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

public import Papers.arxiv_2510_09904.ForwardGrowth
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Stability of Transformers under Layer Normalization: Wasserstein Stability

This module formalizes the pairwise rollout sensitivity, entrywise `ℓ_p` matrix norm equivalences,
and pushforward `p`-Wasserstein uncertainty-quantification bounds for Peri-LN Transformers from
Kelvin Kan et al., *Stability of Transformers under Layer Normalization* (`arXiv:2510.09904v2`),
under standard Lean axioms:

1. **Peri-LN sublayer difference and rollout sensitivity (`norm_toLp_layerNorm_unit_le_sqrt`,
   `norm_toLp_layerNorm_sub_le`, `layerNormMat_sub_frobenius_le`, `periLNAttn_sub_frobenius_le`,
   `periLNFFN_sub_frobenius_le`, `periLNRolloutScaled_sub_frobenius_le`,
   `periLNRollout_sub_frobenius_le`)**: cancellation of output LayerNorm biases in pairwise
   differences and linear-in-depth Frobenius sensitivity with additive term
   `4 * dt * D * √(n * d) * periGammaMax blocks` for all `0 ≤ dt` and `0 ≤ eps`.
2. **Entrywise `ℓ_p` matrix carrier and sharp Frobenius equivalences (`EntryLpMat`, `toEntryLp`,
   `ofEntryLp`, `norm_toEntryLp_le_frobenius_of_two_le`,
   `frobenius_le_norm_toEntryLp_of_two_le`, `frobenius_le_norm_toEntryLp_of_le_two`,
   `norm_toEntryLp_le_frobenius_of_le_two`, `frobenius_le_norm_toEntryLp_one`,
   `norm_toEntryLp_one_le_frobenius`)**: canonical `PiLp p (Fin d × Fin n → ℝ)` carrier and sharp
   dimensional constants `(n * d) ^ (1 / 2 - 1 / p)` (`2 ≤ p`) and
   `(n * d) ^ (1 / p - 1 / 2)` (`1 ≤ p ≤ 2`).
3. **Pushforward `p`-Wasserstein stability for Peri-LN
   (`periLNRolloutScaled_wassersteinEDist_frobenius_le`,
   `periLNRolloutScaled_wassersteinEDist_frobenius_le_paper`,
   `periLNRollout_wassersteinEDist_frobenius_le`,
   `periLNRollout_wassersteinEDist_frobenius_le_paper`,
   `periLNRolloutScaled_wasserstein_toReal_frobenius_le`,
   `periLNRollout_wasserstein_toReal_frobenius_le`,
   `periLNRolloutEntryLp_wassersteinEDist_le_of_two_le`,
   `periLNRolloutEntryLp_wassersteinEDist_le_paper_of_two_le`,
   `periLNRolloutEntryLp_wassersteinEDist_le_of_le_two`,
   `periLNRolloutEntryLp_wassersteinEDist_le_paper_of_le_two`,
   `periLNRolloutEntryLp_wassersteinEDist_one_le`)**: coupling-pushforward bounds on both the
   Frobenius carrier (`p ≥ 1`) and the entrywise `ℓ_p` carrier (`p ≥ 2` exact paper constant, plus
   the repaired `(n * d) ^ (1 / p)` additive term for `1 ≤ p ≤ 2`).

Pre-LN Wasserstein unboundedness, deterministic `W_1` DRO generalization bounds, non-degenerate
witnesses, and `p = 1` entrywise `ℓ_1` counterexamples are proved in
`Papers.«arxiv-2510.09904».WassersteinDRO`.

## Main declarations

- `Papers.«arxiv-2510.09904».norm_toLp_layerNorm_unit_le_sqrt`,
  `Papers.«arxiv-2510.09904».norm_toLp_layerNorm_sub_le`,
  `Papers.«arxiv-2510.09904».layerNormMat_sub_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNAttn_sub_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNFFN_sub_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNRolloutScaled_sub_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNRollout_sub_frobenius_le`.
- `Papers.«arxiv-2510.09904».EntryLpMat`, `Papers.«arxiv-2510.09904».toEntryLp`,
  `Papers.«arxiv-2510.09904».ofEntryLp`,
  `Papers.«arxiv-2510.09904».norm_toEntryLp_le_frobenius_of_two_le`,
  `Papers.«arxiv-2510.09904».frobenius_le_norm_toEntryLp_of_two_le`,
  `Papers.«arxiv-2510.09904».frobenius_le_norm_toEntryLp_of_le_two`,
  `Papers.«arxiv-2510.09904».norm_toEntryLp_le_frobenius_of_le_two`,
  `Papers.«arxiv-2510.09904».frobenius_le_norm_toEntryLp_one`,
  `Papers.«arxiv-2510.09904».norm_toEntryLp_one_le_frobenius`.
- `Papers.«arxiv-2510.09904».opensMeasurable_matrix`,
  `Papers.«arxiv-2510.09904».secondCountable_matrix`,
  `Papers.«arxiv-2510.09904».periLNRolloutEntryLp`,
  `Papers.«arxiv-2510.09904».measurable_periLNRolloutEntryLp`,
  `Papers.«arxiv-2510.09904».periLNRolloutScaled_wassersteinEDist_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNRolloutScaled_wassersteinEDist_frobenius_le_paper`,
  `Papers.«arxiv-2510.09904».periLNRollout_wassersteinEDist_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNRollout_wassersteinEDist_frobenius_le_paper`,
  `Papers.«arxiv-2510.09904».periLNRolloutScaled_wasserstein_toReal_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNRollout_wasserstein_toReal_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNRolloutEntryLp_wassersteinEDist_le_of_two_le`,
  `Papers.«arxiv-2510.09904».periLNRolloutEntryLp_wassersteinEDist_le_paper_of_two_le`,
  `Papers.«arxiv-2510.09904».periLNRolloutEntryLp_wassersteinEDist_le_of_le_two`,
  `Papers.«arxiv-2510.09904».periLNRolloutEntryLp_wassersteinEDist_le_paper_of_le_two`,
  `Papers.«arxiv-2510.09904».periLNRolloutEntryLp_wassersteinEDist_one_le`.

## Source correspondence

- Section 3.4 `thm:uq` (`\label{eq:stable_forward_propagation_discrete}`), Section 5
  `\label{eq:forward_stable_improved}`, and Appendix I (`\label{eq:col_f_bound}` through
  `\label{eq:datawise_sensitivity}`): `norm_toLp_layerNorm_unit_le_sqrt`,
  `norm_toLp_layerNorm_sub_le`, `periLNRolloutScaled_sub_frobenius_le`,
  `periLNRolloutScaled_wassersteinEDist_frobenius_le_paper`,
  `periLNRolloutEntryLp_wassersteinEDist_le_paper_of_two_le`,
  `periLNRolloutEntryLp_wassersteinEDist_le_of_le_two`,
  `periLNRolloutEntryLp_wassersteinEDist_one_le`.

-/

@[expose] public section

namespace Papers.arxiv_2510_09904

open MeasureTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius

/-! ### Peri-LN Sublayer Difference and Rollout Sensitivity -/

section Sensitivity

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

/-- Euclidean `ℓ_2` norm bound `‖layerNorm eps 1 0 x‖₂ ≤ √d` for standardized LayerNorm outputs
at every stabilizer `0 ≤ eps` (including `eps = 0`). -/
theorem norm_toLp_layerNorm_unit_le_sqrt {d : ℕ} {eps : ℝ} (heps : 0 ≤ eps) (x : Fin d → ℝ) :
    ‖WithLp.toLp 2 (NeuralNetwork.layerNorm eps 1 0 x)‖ ≤ Real.sqrt d := by
  have hunit_sq : ∑ l : Fin d, (NeuralNetwork.layerNorm eps 1 0 x l) ^ 2 ≤ (d : ℝ) := by
    simpa only [Pi.zero_apply, sub_zero, Pi.one_apply, one_pow, div_one] using
      closedEllipsoid_mem_of_layerNorm_reg heps (γ := (1 : Fin d → ℝ)) (β := 0) (x := x)
        (fun _ ↦ one_ne_zero)
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt ((le_of_eq ?_).trans hunit_sq)
  exact Finset.sum_congr rfl fun l _ ↦ by rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_layerNorm_zero_bias_le {d : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (γ x : Fin d → ℝ) {γ_max : ℝ} (hγ_nn : 0 ≤ γ_max) (hγ : ∀ l : Fin d, |γ l| ≤ γ_max) :
    ‖WithLp.toLp 2 (NeuralNetwork.layerNorm eps γ 0 x)‖ ≤ Real.sqrt d * γ_max := by
  have hunit_sq : ∑ l : Fin d, (NeuralNetwork.layerNorm eps 1 0 x l) ^ 2 ≤ (d : ℝ) := by
    simpa only [Pi.zero_apply, sub_zero, Pi.one_apply, one_pow, div_one] using
      closedEllipsoid_mem_of_layerNorm_reg heps (γ := (1 : Fin d → ℝ)) (β := 0) (x := x)
        (fun _ ↦ one_ne_zero)
  have hsum : ∑ l : Fin d, ‖WithLp.toLp 2 (NeuralNetwork.layerNorm eps γ 0 x) l‖ ^ 2 ≤
      (Real.sqrt d * γ_max) ^ 2 := calc
    ∑ l : Fin d, ‖WithLp.toLp 2 (NeuralNetwork.layerNorm eps γ 0 x) l‖ ^ 2
      = ∑ l : Fin d, γ l ^ 2 * (NeuralNetwork.layerNorm eps 1 0 x l) ^ 2 :=
        Finset.sum_congr rfl fun l _ ↦ by
          rw [PiLp.toLp_apply, NeuralNetwork.layerNorm_apply, NeuralNetwork.layerNorm_apply,
            Pi.one_apply, Pi.zero_apply, one_mul, add_zero, add_zero, Real.norm_eq_abs,
            sq_abs, mul_pow]
    _ ≤ ∑ l : Fin d, γ_max ^ 2 * (NeuralNetwork.layerNorm eps 1 0 x l) ^ 2 :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
          (sq_le_sq' (abs_le.mp (hγ l)).1 (abs_le.mp (hγ l)).2) (sq_nonneg _)
    _ = γ_max ^ 2 * ∑ l : Fin d, (NeuralNetwork.layerNorm eps 1 0 x l) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ γ_max ^ 2 * (d : ℝ) := mul_le_mul_of_nonneg_left hunit_sq (sq_nonneg _)
    _ = (Real.sqrt d * γ_max) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_comm]
  rw [PiLp.norm_eq_of_L2]
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg d) hγ_nn))

private lemma norm_toLp_layerNorm_sub_le_of_le {d : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (γ β x₁ x₂ : Fin d → ℝ) {γ_max : ℝ} (hγ_nn : 0 ≤ γ_max)
    (hγ : ∀ l : Fin d, |γ l| ≤ γ_max) :
    ‖WithLp.toLp 2 (NeuralNetwork.layerNorm eps γ β x₁ - NeuralNetwork.layerNorm eps γ β x₂)‖ ≤
      2 * Real.sqrt d * γ_max := by
  let u₁ : PiLp 2 (fun _ : Fin d ↦ ℝ) := WithLp.toLp 2 (NeuralNetwork.layerNorm eps γ 0 x₁)
  let u₂ : PiLp 2 (fun _ : Fin d ↦ ℝ) := WithLp.toLp 2 (NeuralNetwork.layerNorm eps γ 0 x₂)
  have heq : WithLp.toLp 2
      (NeuralNetwork.layerNorm eps γ β x₁ - NeuralNetwork.layerNorm eps γ β x₂) = u₁ - u₂ := by
    ext l
    change NeuralNetwork.layerNorm eps γ β x₁ l - NeuralNetwork.layerNorm eps γ β x₂ l =
      NeuralNetwork.layerNorm eps γ 0 x₁ l - NeuralNetwork.layerNorm eps γ 0 x₂ l
    rw [NeuralNetwork.layerNorm_apply, NeuralNetwork.layerNorm_apply,
      NeuralNetwork.layerNorm_apply, NeuralNetwork.layerNorm_apply, Pi.zero_apply, add_zero,
      add_zero]
    ring
  rw [heq]
  exact (norm_sub_le u₁ u₂).trans (by
    linarith [norm_toLp_layerNorm_zero_bias_le heps γ x₁ hγ_nn hγ,
      norm_toLp_layerNorm_zero_bias_le heps γ x₂ hγ_nn hγ])

/-- Pairwise Euclidean `ℓ_2` difference bound for vector LayerNorm outputs when `0 ≤ eps`:
additive shift `β` cancels, leaving `2 * √d * vecMaxAbs γ`. -/
theorem norm_toLp_layerNorm_sub_le {d : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (γ β x₁ x₂ : Fin d → ℝ) :
    ‖WithLp.toLp 2 (NeuralNetwork.layerNorm eps γ β x₁ - NeuralNetwork.layerNorm eps γ β x₂)‖ ≤
      2 * Real.sqrt d * vecMaxAbs γ :=
  norm_toLp_layerNorm_sub_le_of_le heps γ β x₁ x₂ (vecMaxAbs_nonneg γ) (vecMaxAbs_apply_le γ)

private lemma layerNormMat_sub_frobenius_le_of_le {d n : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (γ β : Fin d → ℝ) (X₁ X₂ : Matrix (Fin d) (Fin n) ℝ) {γ_max : ℝ}
    (hγ_nn : 0 ≤ γ_max) (hγ : ∀ l : Fin d, |γ l| ≤ γ_max) :
    ‖layerNormMat eps γ β X₁ - layerNormMat eps γ β X₂‖ ≤ 2 * Real.sqrt (n * d) * γ_max := by
  have hC : 0 ≤ 2 * Real.sqrt d * γ_max :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg d)) hγ_nn
  have hcol (j : Fin n) :
      ∑ r : Fin d, colVec (layerNormMat eps γ β X₁ - layerNormMat eps γ β X₂) j r ^ 2 ≤
        (2 * Real.sqrt d * γ_max) ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_toLp_layerNorm_sub_le_of_le heps γ β (colVec X₁ j) (colVec X₂ j) hγ_nn hγ) 2
    rwa [PiLp.norm_sq_eq_of_L2, show (∑ i : Fin d,
        ‖WithLp.toLp 2 (NeuralNetwork.layerNorm eps γ β (colVec X₁ j) -
          NeuralNetwork.layerNorm eps γ β (colVec X₂ j)) i‖ ^ 2) =
        ∑ r : Fin d, colVec (layerNormMat eps γ β X₁ - layerNormMat eps γ β X₂) j r ^ 2 from
      Finset.sum_congr rfl fun r _ ↦ by
        rw [PiLp.toLp_apply, Pi.sub_apply, colVec_sub, Pi.sub_apply, colVec_layerNormMat,
          colVec_layerNormMat, Real.norm_eq_abs, sq_abs]] at hsq
  calc
    ‖layerNormMat eps γ β X₁ - layerNormMat eps γ β X₂‖
      ≤ Real.sqrt n * (2 * Real.sqrt d * γ_max) := frobenius_norm_le_of_colVec_sq_le _ hC hcol
    _ = 2 * (Real.sqrt n * Real.sqrt d) * γ_max := by ring
    _ = 2 * Real.sqrt (n * d) * γ_max := by rw [← Real.sqrt_mul (Nat.cast_nonneg n)]

/-- Frobenius difference bound `‖layerNormMat eps γ β X₁ - layerNormMat eps γ β X₂‖ ≤
2 * √(n * d) * vecMaxAbs γ` for `0 ≤ eps`. -/
theorem layerNormMat_sub_frobenius_le {d n : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (γ β : Fin d → ℝ) (X₁ X₂ : Matrix (Fin d) (Fin n) ℝ) :
    ‖layerNormMat eps γ β X₁ - layerNormMat eps γ β X₂‖ ≤
      2 * Real.sqrt (n * d) * vecMaxAbs γ :=
  layerNormMat_sub_frobenius_le_of_le heps γ β X₁ X₂ (vecMaxAbs_nonneg γ) (vecMaxAbs_apply_le γ)

/-- Pairwise Frobenius difference bound for a Peri-LN self-attention sublayer when `0 ≤ eps`. -/
theorem periLNAttn_sub_frobenius_le {d k H d_ff n : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (blk : PeriLNBlock d k H d_ff) (X₁ X₂ : Matrix (Fin d) (Fin n) ℝ) :
    ‖periLNAttn eps blk X₁ - periLNAttn eps blk X₂‖ ≤
      2 * Real.sqrt (n * d) * vecMaxAbs blk.lnAttnOut.gain := by
  rw [periLNAttn_def, periLNAttn_def, layerNormAffineMat_def, layerNormAffineMat_def]
  exact layerNormMat_sub_frobenius_le heps blk.lnAttnOut.gain blk.lnAttnOut.bias _ _

/-- Pairwise Frobenius difference bound for a Peri-LN feed-forward sublayer when `0 ≤ eps`. -/
theorem periLNFFN_sub_frobenius_le {d k H d_ff n : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (blk : PeriLNBlock d k H d_ff) (X₁ X₂ : Matrix (Fin d) (Fin n) ℝ) :
    ‖periLNFFN eps blk X₁ - periLNFFN eps blk X₂‖ ≤
      2 * Real.sqrt (n * d) * vecMaxAbs blk.lnFFNOut.gain := by
  rw [periLNFFN_def, periLNFFN_def, layerNormAffineMat_def, layerNormAffineMat_def]
  exact layerNormMat_sub_frobenius_le heps blk.lnFFNOut.gain blk.lnFFNOut.bias _ _

/-- Stack-uniform Frobenius difference bound for the `i`-th Peri-LN self-attention sublayer. -/
theorem periLNAttn_sub_frobenius_le_periGammaMax {d k H d_ff n D : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (i : Fin D)
    (X₁ X₂ : Matrix (Fin d) (Fin n) ℝ) :
    ‖periLNAttn eps (blocks i) X₁ - periLNAttn eps (blocks i) X₂‖ ≤
      2 * Real.sqrt (n * d) * periGammaMax blocks := by
  rw [periLNAttn_def, periLNAttn_def, layerNormAffineMat_def, layerNormAffineMat_def]
  exact layerNormMat_sub_frobenius_le_of_le heps (blocks i).lnAttnOut.gain
    (blocks i).lnAttnOut.bias _ _ (periGammaMax_nonneg blocks)
    (fun l ↦ by simpa only [Real.norm_eq_abs] using periGammaMax_attn_apply_le blocks i l)

/-- Stack-uniform Frobenius difference bound for the `i`-th Peri-LN feed-forward sublayer. -/
theorem periLNFFN_sub_frobenius_le_periGammaMax {d k H d_ff n D : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (i : Fin D)
    (X₁ X₂ : Matrix (Fin d) (Fin n) ℝ) :
    ‖periLNFFN eps (blocks i) X₁ - periLNFFN eps (blocks i) X₂‖ ≤
      2 * Real.sqrt (n * d) * periGammaMax blocks := by
  rw [periLNFFN_def, periLNFFN_def, layerNormAffineMat_def, layerNormAffineMat_def]
  exact layerNormMat_sub_frobenius_le_of_le heps (blocks i).lnFFNOut.gain
    (blocks i).lnFFNOut.bias _ _ (periGammaMax_nonneg blocks)
    (fun l ↦ by simpa only [Real.norm_eq_abs] using periGammaMax_ffn_apply_le blocks i l)

/-- Pairwise Frobenius sensitivity bound for `Δt`-scaled depth-`D` Peri-LN rollouts when
`0 ≤ dt` and `0 ≤ eps`. -/
theorem periLNRolloutScaled_sub_frobenius_le {d k H d_ff n D : ℕ} {dt eps : ℝ}
    (hdt : 0 ≤ dt) (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (X₁ X₂ : Matrix (Fin d) (Fin n) ℝ) :
    ‖periLNRolloutScaled dt eps blocks X₁ - periLNRolloutScaled dt eps blocks X₂‖ ≤
      ‖X₁ - X₂‖ + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks := by
  induction D with
  | zero => rw [periLNRolloutScaled_zero_eq, periLNRolloutScaled_zero_eq]; simp
  | succ D ih =>
      let blocks' : Fin D → PeriLNBlock d k H d_ff := fun i ↦ blocks i.castSucc
      let blk := blocks (Fin.last D)
      let Y₁ := periLNRolloutScaled dt eps blocks' X₁
      let Y₂ := periLNRolloutScaled dt eps blocks' X₂
      let U₁ := Y₁ + dt • periLNAttn eps blk Y₁
      let U₂ := Y₂ + dt • periLNAttn eps blk Y₂
      have ha := periLNAttn_sub_frobenius_le_periGammaMax heps blocks (Fin.last D) Y₁ Y₂
      have hf := periLNFFN_sub_frobenius_le_periGammaMax heps blocks (Fin.last D) U₁ U₂
      have hcoeff : 0 ≤ 4 * dt * (D : ℝ) * Real.sqrt (n * d) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hdt) (Nat.cast_nonneg D))
          (Real.sqrt_nonneg _)
      have hih := (ih blocks').trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (periGammaMax_castSucc_le blocks) hcoeff))
      have hdecomp : (U₁ + dt • periLNFFN eps blk U₁) - (U₂ + dt • periLNFFN eps blk U₂) =
          (Y₁ - Y₂) + dt • (periLNAttn eps blk Y₁ - periLNAttn eps blk Y₂) +
            dt • (periLNFFN eps blk U₁ - periLNFFN eps blk U₂) := by
        simp only [U₁, U₂, smul_sub]; abel
      rw [periLNRolloutScaled_succ_eq, periLNRolloutScaled_succ_eq,
        periLNBlockStepScaled_eq, periLNBlockStepScaled_eq, hdecomp]
      calc
        ‖(Y₁ - Y₂) + dt • (periLNAttn eps blk Y₁ - periLNAttn eps blk Y₂) +
            dt • (periLNFFN eps blk U₁ - periLNFFN eps blk U₂)‖
          ≤ ‖Y₁ - Y₂‖ + ‖dt • (periLNAttn eps blk Y₁ - periLNAttn eps blk Y₂)‖ +
              ‖dt • (periLNFFN eps blk U₁ - periLNFFN eps blk U₂)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = ‖Y₁ - Y₂‖ + dt * ‖periLNAttn eps blk Y₁ - periLNAttn eps blk Y₂‖ +
              dt * ‖periLNFFN eps blk U₁ - periLNFFN eps blk U₂‖ := by
            simp only [norm_smul, Real.norm_of_nonneg hdt]
        _ ≤ (‖X₁ - X₂‖ + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) +
              dt * (2 * Real.sqrt (n * d) * periGammaMax blocks) +
              dt * (2 * Real.sqrt (n * d) * periGammaMax blocks) :=
            add_le_add (add_le_add hih (mul_le_mul_of_nonneg_left ha hdt))
              (mul_le_mul_of_nonneg_left hf hdt)
        _ = ‖X₁ - X₂‖ +
              4 * dt * ((D + 1 : ℕ) : ℝ) * Real.sqrt (n * d) * periGammaMax blocks := by
            push_cast; ring

/-- Pairwise Frobenius sensitivity bound for standard (`Δt = 1`) depth-`D` Peri-LN rollouts
when `0 ≤ eps`. -/
theorem periLNRollout_sub_frobenius_le {d k H d_ff n D : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (X₁ X₂ : Matrix (Fin d) (Fin n) ℝ) :
    ‖periLNRollout eps blocks X₁ - periLNRollout eps blocks X₂‖ ≤
      ‖X₁ - X₂‖ + 4 * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks := by
  simpa only [periLNRolloutScaled_one, mul_one, one_mul] using
    periLNRolloutScaled_sub_frobenius_le zero_le_one heps blocks X₁ X₂

end Sensitivity

/-! ### Canonical Entrywise `ℓ_p` Matrix Carrier and Frobenius Norm Equivalences -/

section EntryLpCarrier

/-- Canonical entrywise `ℓ_p` space on `d × n` real matrices, modeled as
`PiLp p (fun _ : Fin d × Fin n ↦ ℝ)`. -/
abbrev EntryLpMat (p : ℝ≥0∞) (d n : ℕ) : Type :=
  PiLp p (fun _ : Fin d × Fin n ↦ ℝ)

/-- Embed `X : Matrix (Fin d) (Fin n) ℝ` into the entrywise `ℓ_p` space `EntryLpMat p d n`. -/
def toEntryLp (p : ℝ≥0∞) {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : EntryLpMat p d n :=
  WithLp.toLp p (fun q : Fin d × Fin n ↦ X q.1 q.2)

lemma toEntryLp_def (p : ℝ≥0∞) {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    toEntryLp p X = WithLp.toLp p (fun q : Fin d × Fin n ↦ X q.1 q.2) := rfl

@[simp, grind =]
lemma toEntryLp_apply (p : ℝ≥0∞) {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (q : Fin d × Fin n) :
    toEntryLp p X q = X q.1 q.2 := rfl

/-- Reconstruct `Matrix (Fin d) (Fin n) ℝ` from `x : EntryLpMat p d n`. -/
def ofEntryLp {p : ℝ≥0∞} {d n : ℕ} (x : EntryLpMat p d n) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun r j ↦ x (r, j)

lemma ofEntryLp_def {p : ℝ≥0∞} {d n : ℕ} (x : EntryLpMat p d n) :
    ofEntryLp x = Matrix.of fun r j ↦ x (r, j) := rfl

@[simp, grind =]
lemma ofEntryLp_apply {p : ℝ≥0∞} {d n : ℕ} (x : EntryLpMat p d n) (r : Fin d) (j : Fin n) :
    ofEntryLp x r j = x (r, j) := rfl

@[simp, grind =]
lemma ofEntryLp_toEntryLp (p : ℝ≥0∞) {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ofEntryLp (toEntryLp p X) = X := rfl

@[simp, grind =]
lemma toEntryLp_ofEntryLp {p : ℝ≥0∞} {d n : ℕ} (x : EntryLpMat p d n) :
    toEntryLp p (ofEntryLp x) = x := rfl

@[simp] lemma toEntryLp_zero (p : ℝ≥0∞) (d n : ℕ) :
    toEntryLp p (0 : Matrix (Fin d) (Fin n) ℝ) = 0 := rfl

@[simp] lemma toEntryLp_add (p : ℝ≥0∞) {d n : ℕ} (X Y : Matrix (Fin d) (Fin n) ℝ) :
    toEntryLp p (X + Y) = toEntryLp p X + toEntryLp p Y := rfl

@[simp] lemma toEntryLp_sub (p : ℝ≥0∞) {d n : ℕ} (X Y : Matrix (Fin d) (Fin n) ℝ) :
    toEntryLp p (X - Y) = toEntryLp p X - toEntryLp p Y := rfl

@[simp] lemma toEntryLp_neg (p : ℝ≥0∞) {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    toEntryLp p (-X) = -toEntryLp p X := rfl

@[simp] lemma toEntryLp_smul (p : ℝ≥0∞) {d n : ℕ} (c : ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    toEntryLp p (c • X) = c • toEntryLp p X := rfl

@[simp] lemma ofEntryLp_sub {p : ℝ≥0∞} {d n : ℕ} (x y : EntryLpMat p d n) :
    ofEntryLp (x - y) = ofEntryLp x - ofEntryLp y := rfl

/-- Measurability of the matrix-to-`EntryLpMat` embedding `toEntryLp p`. -/
theorem measurable_toEntryLp (p : ℝ≥0∞) {d n : ℕ} :
    Measurable (toEntryLp p (d := d) (n := n)) :=
  (WithLp.measurable_toLp p _).comp
    (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)

/-- Measurability of the `EntryLpMat`-to-matrix map `ofEntryLp`. -/
theorem measurable_ofEntryLp (p : ℝ≥0∞) {d n : ℕ} :
    Measurable (ofEntryLp (p := p) (d := d) (n := n)) :=
  Matrix.measurable_iff.mpr fun r j ↦
    (measurable_pi_apply (r, j)).comp (WithLp.measurable_ofLp p _)

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ s, b i ^ r ≤ (∑ i ∈ s, b i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (zero_lt_one.trans_le hr).ne']
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hbt : ∀ i ∈ t, 0 ≤ b i := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
      exact (add_le_add le_rfl (ih hbt)).trans
        (Real.add_rpow_le_rpow_add (hb a (Finset.mem_insert_self a t)) (Finset.sum_nonneg hbt) hr)

private lemma lp_sum_le_of_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, a i ^ q) ^ (1 / q) ≤ (∑ i ∈ s, a i ^ p) ^ (1 / p) := by
  have hq : 0 < q := hp.trans_le hpq
  have hstep : ∑ i ∈ s, a i ^ q ≤ (∑ i ∈ s, a i ^ p) ^ (q / p) := calc
    ∑ i ∈ s, a i ^ q = ∑ i ∈ s, (a i ^ p) ^ (q / p) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [← Real.rpow_mul (ha i hi), mul_div_cancel₀ _ hp.ne']
    _ ≤ (∑ i ∈ s, a i ^ p) ^ (q / p) :=
      sum_rpow_le_rpow_sum s _ (fun i hi ↦ Real.rpow_nonneg (ha i hi) p) ((one_le_div hp).mpr hpq)
  calc
    (∑ i ∈ s, a i ^ q) ^ (1 / q)
      ≤ ((∑ i ∈ s, a i ^ p) ^ (q / p)) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) q)
          hstep (one_div_nonneg.mpr hq.le)
    _ = (∑ i ∈ s, a i ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) p)]
        congr 1; field_simp [hp.ne', hq.ne']

private lemma lp_sum_le_card_mul_of_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, a i ^ p) ^ (1 / p) ≤
      (s.card : ℝ) ^ (1 / p - 1 / q) * (∑ i ∈ s, a i ^ q) ^ (1 / q) := by
  have hq : 0 < q := hp.trans_le hpq
  by_cases hs : s.Nonempty
  · have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have hholder := Real.rpow_sum_le_const_mul_sum_rpow s (fun i ↦ a i ^ p)
      ((one_le_div hp).mpr hpq)
    have h1 : ∑ i ∈ s, |a i ^ p| = ∑ i ∈ s, a i ^ p :=
      Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (Real.rpow_nonneg (ha i hi) p)
    have h2 : ∑ i ∈ s, |a i ^ p| ^ (q / p) = ∑ i ∈ s, a i ^ q :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (ha i hi) p), ← Real.rpow_mul (ha i hi),
          mul_div_cancel₀ _ hp.ne']
    rw [h1, h2] at hholder
    have hsum_p_nn : 0 ≤ ∑ i ∈ s, a i ^ p :=
      Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) p
    have hsum_q_nn : 0 ≤ ∑ i ∈ s, a i ^ q :=
      Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) q
    calc
      (∑ i ∈ s, a i ^ p) ^ (1 / p)
        = ((∑ i ∈ s, a i ^ p) ^ (q / p)) ^ (1 / q) := by
          rw [← Real.rpow_mul hsum_p_nn]; congr 1; field_simp [hp.ne', hq.ne']
      _ ≤ ((s.card : ℝ) ^ (q / p - 1) * ∑ i ∈ s, a i ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hsum_p_nn _) hholder (one_div_nonneg.mpr hq.le)
      _ = ((s.card : ℝ) ^ (q / p - 1)) ^ (1 / q) * (∑ i ∈ s, a i ^ q) ^ (1 / q) :=
          Real.mul_rpow (Real.rpow_nonneg hcard_pos.le _) hsum_q_nn
      _ = (s.card : ℝ) ^ (1 / p - 1 / q) * (∑ i ∈ s, a i ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul hcard_pos.le]; congr 2; field_simp [hp.ne', hq.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty, Finset.sum_empty,
      Real.zero_rpow (one_div_pos.mpr hp).ne', Real.zero_rpow (one_div_pos.mpr hq).ne', mul_zero]

private lemma frobenius_eq_lp_two {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X‖ = (∑ q : Fin d × Fin n, |X q.1 q.2| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  have hsq : ∑ q : Fin d × Fin n, |X q.1 q.2| ^ (2 : ℝ) = ‖X‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.rpow_two, sq_abs]
  rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg X)]

private lemma norm_toEntryLp_eq_sum {d n : ℕ} {p : ℝ} (hp : 0 < p)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖toEntryLp (ENNReal.ofReal p) X‖ =
      (∑ q : Fin d × Fin n, |X q.1 q.2| ^ p) ^ (1 / p) := by
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hp), htoReal]
  congr 1

private lemma card_prod_fin_eq (d n : ℕ) :
    ((Finset.univ : Finset (Fin d × Fin n)).card : ℝ) = (n * d : ℝ) := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
    mul_comm]

/-- For `2 ≤ p`, the entrywise `ℓ_p` norm is bounded above by the Frobenius norm:
`‖toEntryLp (ENNReal.ofReal p) X‖ ≤ ‖X‖`. -/
theorem norm_toEntryLp_le_frobenius_of_two_le {d n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖toEntryLp (ENNReal.ofReal p) X‖ ≤ ‖X‖ := by
  rw [norm_toEntryLp_eq_sum (by linarith), frobenius_eq_lp_two]
  have h := lp_sum_le_of_le (Finset.univ : Finset (Fin d × Fin n))
    (fun q : Fin d × Fin n ↦ |X q.1 q.2|) (fun _ _ ↦ abs_nonneg _) zero_lt_two hp
  exact h

/-- Sharp reverse Hölder bound for `2 ≤ p`:
`‖X‖ ≤ (n * d : ℝ) ^ (1 / 2 - 1 / p) * ‖toEntryLp (ENNReal.ofReal p) X‖`. -/
theorem frobenius_le_norm_toEntryLp_of_two_le {d n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X‖ ≤ (n * d : ℝ) ^ (1 / 2 - 1 / p) * ‖toEntryLp (ENNReal.ofReal p) X‖ := by
  rw [frobenius_eq_lp_two, norm_toEntryLp_eq_sum (by linarith), ← card_prod_fin_eq d n]
  have h := lp_sum_le_card_mul_of_le (Finset.univ : Finset (Fin d × Fin n))
    (fun q : Fin d × Fin n ↦ |X q.1 q.2|) (fun _ _ ↦ abs_nonneg _) zero_lt_two hp
  exact h

/-- For `1 ≤ p` and `p ≤ 2`, the Frobenius norm is bounded above by the entrywise `ℓ_p` norm:
`‖X‖ ≤ ‖toEntryLp (ENNReal.ofReal p) X‖`. -/
theorem frobenius_le_norm_toEntryLp_of_le_two {d n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X‖ ≤ ‖toEntryLp (ENNReal.ofReal p) X‖ := by
  rw [frobenius_eq_lp_two, norm_toEntryLp_eq_sum (zero_lt_one.trans_le hp1)]
  have h := lp_sum_le_of_le (Finset.univ : Finset (Fin d × Fin n))
    (fun q : Fin d × Fin n ↦ |X q.1 q.2|) (fun _ _ ↦ abs_nonneg _)
    (zero_lt_one.trans_le hp1) hp2
  exact h

/-- Sharp Hölder bound for `1 ≤ p` and `p ≤ 2`:
`‖toEntryLp (ENNReal.ofReal p) X‖ ≤ (n * d : ℝ) ^ (1 / p - 1 / 2) * ‖X‖`. -/
theorem norm_toEntryLp_le_frobenius_of_le_two {d n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖toEntryLp (ENNReal.ofReal p) X‖ ≤ (n * d : ℝ) ^ (1 / p - 1 / 2) * ‖X‖ := by
  rw [norm_toEntryLp_eq_sum (zero_lt_one.trans_le hp1), frobenius_eq_lp_two,
    ← card_prod_fin_eq d n]
  have h := lp_sum_le_card_mul_of_le (Finset.univ : Finset (Fin d × Fin n))
    (fun q : Fin d × Fin n ↦ |X q.1 q.2|) (fun _ _ ↦ abs_nonneg _)
    (zero_lt_one.trans_le hp1) hp2
  exact h

/-- Specialization at `p = 1`: `‖X‖ ≤ ‖toEntryLp 1 X‖`. -/
theorem frobenius_le_norm_toEntryLp_one {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X‖ ≤ ‖toEntryLp 1 X‖ := by
  have h := frobenius_le_norm_toEntryLp_of_le_two le_rfl one_le_two X
  rwa [ENNReal.ofReal_one] at h

/-- Specialization at `p = 1`: `‖toEntryLp 1 X‖ ≤ √(n * d) * ‖X‖`. -/
theorem norm_toEntryLp_one_le_frobenius {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖toEntryLp 1 X‖ ≤ Real.sqrt (n * d) * ‖X‖ := by
  have h := norm_toEntryLp_le_frobenius_of_le_two le_rfl one_le_two X
  rwa [ENNReal.ofReal_one, show (1 : ℝ) / 1 - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h

end EntryLpCarrier

/-! ### Pushforward `p`-Wasserstein Stability for Peri-LN -/

section WassersteinStability

private lemma norm_toEntryLp_two {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖toEntryLp 2 X‖ = ‖X‖ := by
  have h := le_antisymm (norm_toEntryLp_le_frobenius_of_two_le le_rfl X)
    (by simpa using frobenius_le_norm_toEntryLp_of_two_le le_rfl X)
  rwa [ENNReal.ofReal_ofNat] at h

private lemma isometry_toEntryLp_two (d n : ℕ) :
    Isometry (toEntryLp 2 (d := d) (n := n)) :=
  Isometry.of_dist_eq fun X Y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← toEntryLp_sub, norm_toEntryLp_two]

private lemma isometry_ofEntryLp_two (d n : ℕ) :
    Isometry (ofEntryLp (p := 2) (d := d) (n := n)) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← ofEntryLp_sub, ← norm_toEntryLp_two, toEntryLp_ofEntryLp]

/-- Borel measurability of open sets on `Matrix (Fin d) (Fin n) ℝ` equipped with the Frobenius
metric and product measurable space. -/
theorem opensMeasurable_matrix (d n : ℕ) :
    OpensMeasurableSpace (Matrix (Fin d) (Fin n) ℝ) :=
  ⟨MeasurableSpace.generateFrom_le fun U hU ↦ by
    have heq : U = toEntryLp 2 ⁻¹' (ofEntryLp (p := 2) ⁻¹' U) := rfl
    rw [heq]
    exact (measurable_toEntryLp 2)
      (hU.preimage (isometry_ofEntryLp_two d n).continuous).measurableSet⟩

/-- Second-countability of `Matrix (Fin d) (Fin n) ℝ` equipped with the Frobenius metric. -/
theorem secondCountable_matrix (d n : ℕ) :
    SecondCountableTopology (Matrix (Fin d) (Fin n) ℝ) :=
  ({ toFun := toEntryLp 2
     invFun := ofEntryLp
     left_inv := ofEntryLp_toEntryLp 2
     right_inv := toEntryLp_ofEntryLp
     continuous_toFun := (isometry_toEntryLp_two d n).continuous
     continuous_invFun := (isometry_ofEntryLp_two d n).continuous } :
    Matrix (Fin d) (Fin n) ℝ ≃ₜ EntryLpMat 2 d n).secondCountableTopology

local instance instOpensMeasurableSpaceMatrix (d n : ℕ) :
    OpensMeasurableSpace (Matrix (Fin d) (Fin n) ℝ) :=
  opensMeasurable_matrix d n

local instance instOpensMeasurableSpaceMatrixMetric (d n : ℕ) :
    @OpensMeasurableSpace (Matrix (Fin d) (Fin n) ℝ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace inferInstance :=
  opensMeasurable_matrix d n

local instance instSecondCountableTopologyMatrix (d n : ℕ) :
    SecondCountableTopology (Matrix (Fin d) (Fin n) ℝ) :=
  secondCountable_matrix d n

local instance instSecondCountableTopologyMatrixMetric (d n : ℕ) :
    @SecondCountableTopology (Matrix (Fin d) (Fin n) ℝ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
  secondCountable_matrix d n

private lemma wassersteinEDist_map_le_of_dist_le
    {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [MeasurableSpace Y] [PseudoMetricSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    {T : X → Y} (hT : Measurable T) {q : ℝ≥0∞} (hq : 1 ≤ q) {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hdist : ∀ x₁ x₂ : X, dist (T x₁) (T x₂) ≤ C * dist x₁ x₂ + B)
    (μ₀ ν₀ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] :
    TauCeti.wassersteinEDist q (μ₀.map T) (ν₀.map T) ≤
      ENNReal.ofReal C * TauCeti.wassersteinEDist q μ₀ ν₀ + ENNReal.ofReal B := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hcoup : ∀ π : Measure (X × X), TauCeti.IsCoupling π μ₀ ν₀ →
      TauCeti.wassersteinEDist q (μ₀.map T) (ν₀.map T) ≤
        ENNReal.ofReal C * eLpNorm (fun z : X × X ↦ edist z.1 z.2) q π + ENNReal.ofReal B := by
    intro π hπ
    have hprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hmeas : AEStronglyMeasurable (fun z : X × X ↦ edist (T z.1) (T z.2)) π :=
      (measurable_edist.comp (hT.prodMap hT)).aestronglyMeasurable
    have hpt : ∀ z : X × X, edist (T z.1) (T z.2) ≤
        ENNReal.ofReal C * edist z.1 z.2 + ENNReal.ofReal B := fun z ↦ by
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hC,
        ← ENNReal.ofReal_add (mul_nonneg hC dist_nonneg) hB]
      exact ENNReal.ofReal_le_ofReal (hdist z.1 z.2)
    calc
      TauCeti.wassersteinEDist q (μ₀.map T) (ν₀.map T)
        ≤ eLpNorm (fun z : X × X ↦ edist (T z.1) (T z.2)) q π :=
          TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist hπ measurable_edist
            hT.aemeasurable hT.aemeasurable
      _ ≤ eLpNorm ((fun z : X × X ↦ ENNReal.ofReal C * edist z.1 z.2) +
            fun _ : X × X ↦ ENNReal.ofReal B) q π :=
          eLpNorm_mono_eNorm hmeas fun z ↦ by simpa only [Pi.add_apply, eNorm_eq_self] using hpt z
      _ ≤ eLpNorm (fun z : X × X ↦ ENNReal.ofReal C * edist z.1 z.2) q π +
            eLpNorm (fun _ : X × X ↦ ENNReal.ofReal B) q π := eLpNorm_add_le hq
      _ = ENNReal.ofReal C * eLpNorm (fun z : X × X ↦ edist z.1 z.2) q π +
            ENNReal.ofReal B := by
          rw [eLpNorm_const_mul_ennreal_of_pos hq_pos,
            eLpNorm_const _ hq0 (IsProbabilityMeasure.ne_zero π)]
          simp
  rcases hC.eq_or_lt with rfl | hC_pos
  · simpa using hcoup (μ₀.prod ν₀) (TauCeti.isCoupling_prod μ₀ ν₀)
  · by_cases hW : TauCeti.wassersteinEDist q μ₀ ν₀ = ⊤
    · rw [hW, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne', top_add]
      exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
      let δ : ℝ≥0∞ := ENNReal.ofReal ((ε : ℝ) / C)
      have hδ_ne : δ ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hε_pos hC_pos)).ne'
      have hlt : TauCeti.wassersteinEDist q μ₀ ν₀ <
          TauCeti.wassersteinEDist q μ₀ ν₀ + δ :=
        ENNReal.lt_add_right hW hδ_ne
      obtain ⟨π, hπ, hπlt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt
      have hCδ : ENNReal.ofReal C * δ = (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_mul hC, mul_div_cancel₀ _ hC_pos.ne', ENNReal.ofReal_coe_nnreal]
      calc
        TauCeti.wassersteinEDist q (μ₀.map T) (ν₀.map T)
          ≤ ENNReal.ofReal C * eLpNorm (fun z : X × X ↦ edist z.1 z.2) q π +
              ENNReal.ofReal B := hcoup π hπ
        _ ≤ ENNReal.ofReal C * (TauCeti.wassersteinEDist q μ₀ ν₀ + δ) +
              ENNReal.ofReal B := by gcongr
        _ = ENNReal.ofReal C * TauCeti.wassersteinEDist q μ₀ ν₀ + ENNReal.ofReal B +
              (ε : ℝ≥0∞) := by
            rw [mul_add, hCδ]; ac_rfl

private lemma ennreal_le_two_rpow_mul {p : ℝ} (hp : 1 ≤ p) (A : ℝ≥0∞) :
    A ≤ ENNReal.ofReal ((2 : ℝ) ^ ((p - 1) / p)) * A := by
  have hexp : 0 ≤ (p - 1) / p := div_nonneg (sub_nonneg.mpr hp) (zero_lt_one.trans_le hp).le
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((p - 1) / p)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp)
  calc A = 1 * A := (one_mul A).symm
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((p - 1) / p)) * A := by gcongr

/-- Sharp `p`-Wasserstein pushforward stability bound on the Frobenius matrix carrier for
`Δt`-scaled Peri-LN Transformer rollouts (`1 ≤ p`, `0 ≤ dt`, `0 ≤ eps`). -/
theorem periLNRolloutScaled_wassersteinEDist_frobenius_le {d k H d_ff n D : ℕ}
    {dt eps p : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps) (hp : 1 ≤ p)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ₀ ν₀ : Measure (Matrix (Fin d) (Fin n) ℝ))
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (periLNRolloutScaled dt eps blocks))
        (ν₀.map (periLNRolloutScaled dt eps blocks)) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₀ ν₀ +
        ENNReal.ofReal (4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) := by
  have hB : 0 ≤ 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hdt) (Nat.cast_nonneg D))
      (Real.sqrt_nonneg _)) (periGammaMax_nonneg blocks)
  simpa only [ENNReal.ofReal_one, one_mul] using wassersteinEDist_map_le_of_dist_le
    (measurable_periLNRolloutScaled dt eps blocks hact)
    (ENNReal.one_le_ofReal.mpr hp) zero_le_one hB
    (fun X₁ X₂ ↦ by
      simpa only [dist_eq_norm, one_mul] using
        periLNRolloutScaled_sub_frobenius_le hdt heps blocks X₁ X₂) μ₀ ν₀

/-- Scaled-residual `p`-Wasserstein stability bound in the `2 ^ ((p - 1) / p)` form with
`C_hat(p) = 1` on the Frobenius matrix carrier (`1 ≤ p`, `0 ≤ dt`, `0 ≤ eps`). -/
theorem periLNRolloutScaled_wassersteinEDist_frobenius_le_paper {d k H d_ff n D : ℕ}
    {dt eps p : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps) (hp : 1 ≤ p)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ₀ ν₀ : Measure (Matrix (Fin d) (Fin n) ℝ))
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (periLNRolloutScaled dt eps blocks))
        (ν₀.map (periLNRolloutScaled dt eps blocks)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((p - 1) / p)) *
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₀ ν₀ +
          ENNReal.ofReal (4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks)) :=
  (periLNRolloutScaled_wassersteinEDist_frobenius_le hdt heps hp blocks hact μ₀ ν₀).trans
    (ennreal_le_two_rpow_mul hp _)

/-- Sharp `p`-Wasserstein pushforward stability bound for standard (`Δt = 1`) Peri-LN rollouts on
the Frobenius matrix carrier (`1 ≤ p`, `0 ≤ eps`). -/
theorem periLNRollout_wassersteinEDist_frobenius_le {d k H d_ff n D : ℕ}
    {eps p : ℝ} (heps : 0 ≤ eps) (hp : 1 ≤ p)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ₀ ν₀ : Measure (Matrix (Fin d) (Fin n) ℝ))
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (periLNRollout eps blocks))
        (ν₀.map (periLNRollout eps blocks)) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₀ ν₀ +
        ENNReal.ofReal (4 * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) := by
  have heq : periLNRolloutScaled 1 eps blocks (n := n) = periLNRollout eps blocks :=
    funext fun X0 ↦ periLNRolloutScaled_one eps blocks X0
  simpa only [heq, mul_one, one_mul] using
    periLNRolloutScaled_wassersteinEDist_frobenius_le zero_le_one heps hp blocks hact μ₀ ν₀

/-- Standard (`Δt = 1`) `p`-Wasserstein stability bound in the `2 ^ ((p - 1) / p)` form with
`C_hat(p) = 1` on the Frobenius matrix carrier (`1 ≤ p`, `0 ≤ eps`). -/
theorem periLNRollout_wassersteinEDist_frobenius_le_paper {d k H d_ff n D : ℕ}
    {eps p : ℝ} (heps : 0 ≤ eps) (hp : 1 ≤ p)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ₀ ν₀ : Measure (Matrix (Fin d) (Fin n) ℝ))
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (periLNRollout eps blocks))
        (ν₀.map (periLNRollout eps blocks)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((p - 1) / p)) *
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₀ ν₀ +
          ENNReal.ofReal (4 * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks)) :=
  (periLNRollout_wassersteinEDist_frobenius_le heps hp blocks hact μ₀ ν₀).trans
    (ennreal_le_two_rpow_mul hp _)

/-- Real-valued `.toReal` `p`-Wasserstein stability bound on the Frobenius matrix carrier under
finite `p`-moments (`TauCeti.HasFiniteMoment`). -/
theorem periLNRolloutScaled_wasserstein_toReal_frobenius_le {d k H d_ff n D : ℕ}
    {dt eps p : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps) (hp : 1 ≤ p)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ₀ ν₀ : Measure (Matrix (Fin d) (Fin n) ℝ))
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    (hμ₀ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ₀)
    (hν₀ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν₀) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (periLNRolloutScaled dt eps blocks))
        (ν₀.map (periLNRolloutScaled dt eps blocks))).toReal ≤
      (2 : ℝ) ^ ((p - 1) / p) *
        ((TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₀ ν₀).toReal +
          4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) := by
  have hW_ne_top : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₀ ν₀ ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ₀).mp hν₀
  set B : ℝ := 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hdt) (Nat.cast_nonneg D))
      (Real.sqrt_nonneg _)) (periGammaMax_nonneg blocks)
  have hrhs_ne_top : ENNReal.ofReal ((2 : ℝ) ^ ((p - 1) / p)) *
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₀ ν₀ + ENNReal.ofReal B) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hW_ne_top, ENNReal.ofReal_ne_top⟩)
  have hle := ENNReal.toReal_mono hrhs_ne_top
    (periLNRolloutScaled_wassersteinEDist_frobenius_le_paper hdt heps hp blocks hact μ₀ ν₀)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_two _),
    ENNReal.toReal_add hW_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hB] at hle

/-- Real-valued `.toReal` `p`-Wasserstein stability bound for standard (`Δt = 1`) Peri-LN rollouts
on the Frobenius matrix carrier under finite `p`-moments. -/
theorem periLNRollout_wasserstein_toReal_frobenius_le {d k H d_ff n D : ℕ}
    {eps p : ℝ} (heps : 0 ≤ eps) (hp : 1 ≤ p)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ₀ ν₀ : Measure (Matrix (Fin d) (Fin n) ℝ))
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    (hμ₀ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ₀)
    (hν₀ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν₀) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (periLNRollout eps blocks))
        (ν₀.map (periLNRollout eps blocks))).toReal ≤
      (2 : ℝ) ^ ((p - 1) / p) *
        ((TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₀ ν₀).toReal +
          4 * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) := by
  have heq : periLNRolloutScaled 1 eps blocks (n := n) = periLNRollout eps blocks :=
    funext fun X0 ↦ periLNRolloutScaled_one eps blocks X0
  simpa only [heq, mul_one, one_mul] using
    periLNRolloutScaled_wasserstein_toReal_frobenius_le zero_le_one heps hp blocks hact
      μ₀ ν₀ hμ₀ hν₀

/-- Transport the `Δt`-scaled depth-`D` Peri-LN rollout to the entrywise `ℓ_p` carrier
`EntryLpMat p d n`. -/
noncomputable def periLNRolloutEntryLp (p : ℝ≥0∞) {d k H d_ff n D : ℕ} (dt eps : ℝ)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (x : EntryLpMat p d n) : EntryLpMat p d n :=
  toEntryLp p (periLNRolloutScaled dt eps blocks (ofEntryLp x))

lemma periLNRolloutEntryLp_def (p : ℝ≥0∞) {d k H d_ff n D : ℕ} (dt eps : ℝ)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (x : EntryLpMat p d n) :
    periLNRolloutEntryLp p dt eps blocks x =
      toEntryLp p (periLNRolloutScaled dt eps blocks (ofEntryLp x)) := rfl

@[simp, grind =]
lemma periLNRolloutEntryLp_apply (p : ℝ≥0∞) {d k H d_ff n D : ℕ} (dt eps : ℝ)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (x : EntryLpMat p d n)
    (q : Fin d × Fin n) :
    periLNRolloutEntryLp p dt eps blocks x q =
      periLNRolloutScaled dt eps blocks (ofEntryLp x) q.1 q.2 := rfl

/-- Borel measurability of `periLNRolloutEntryLp` for measurable block activations. -/
theorem measurable_periLNRolloutEntryLp (p : ℝ≥0∞) {d k H d_ff n D : ℕ} (dt eps : ℝ)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act) :
    Measurable (periLNRolloutEntryLp p dt eps blocks (n := n)) :=
  (measurable_toEntryLp p).comp
    ((measurable_periLNRolloutScaled dt eps blocks hact).comp (measurable_ofEntryLp p))

/-- Sharp entrywise `ℓ_p` `p`-Wasserstein pushforward bound for `2 ≤ p` with sharp constant
`C_hat(p) = (n * d : ℝ) ^ (1 / 2 - 1 / p)` and additive term
`4 * dt * D * √(n * d) * periGammaMax blocks`. -/
theorem periLNRolloutEntryLp_wassersteinEDist_le_of_two_le {d k H d_ff n D : ℕ}
    {dt eps p : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps) (hp : 2 ≤ p)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ₀ ν₀ : Measure (EntryLpMat (ENNReal.ofReal p) d n))
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (periLNRolloutEntryLp (ENNReal.ofReal p) dt eps blocks))
        (ν₀.map (periLNRolloutEntryLp (ENNReal.ofReal p) dt eps blocks)) ≤
      ENNReal.ofReal ((n * d : ℝ) ^ (1 / 2 - 1 / p)) *
          TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₀ ν₀ +
        ENNReal.ofReal (4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) := by
  have hp1 : 1 ≤ p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have hC : 0 ≤ (n * d : ℝ) ^ (1 / 2 - 1 / p) :=
    Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d)) _
  have hB : 0 ≤ 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hdt) (Nat.cast_nonneg D))
      (Real.sqrt_nonneg _)) (periGammaMax_nonneg blocks)
  refine wassersteinEDist_map_le_of_dist_le
    (measurable_periLNRolloutEntryLp (ENNReal.ofReal p) dt eps blocks hact)
    (ENNReal.one_le_ofReal.mpr hp1) hC hB (fun x₁ x₂ ↦ ?_) μ₀ ν₀
  rw [dist_eq_norm, dist_eq_norm, periLNRolloutEntryLp_def, periLNRolloutEntryLp_def,
    ← toEntryLp_sub]
  refine (norm_toEntryLp_le_frobenius_of_two_le hp _).trans
    ((periLNRolloutScaled_sub_frobenius_le hdt heps blocks _ _).trans (add_le_add ?_ le_rfl))
  rw [← ofEntryLp_sub]
  simpa only [toEntryLp_ofEntryLp] using
    frobenius_le_norm_toEntryLp_of_two_le hp (ofEntryLp (x₁ - x₂))

/-- Entrywise `ℓ_p` `p`-Wasserstein stability bound for `2 ≤ p` in the `2 ^ ((p - 1) / p)` form
with `C_hat(p) = (n * d : ℝ) ^ (1 / 2 - 1 / p)`. -/
theorem periLNRolloutEntryLp_wassersteinEDist_le_paper_of_two_le {d k H d_ff n D : ℕ}
    {dt eps p : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps) (hp : 2 ≤ p)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ₀ ν₀ : Measure (EntryLpMat (ENNReal.ofReal p) d n))
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (periLNRolloutEntryLp (ENNReal.ofReal p) dt eps blocks))
        (ν₀.map (periLNRolloutEntryLp (ENNReal.ofReal p) dt eps blocks)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((p - 1) / p)) *
        (ENNReal.ofReal ((n * d : ℝ) ^ (1 / 2 - 1 / p)) *
            TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₀ ν₀ +
          ENNReal.ofReal (4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks)) :=
  (periLNRolloutEntryLp_wassersteinEDist_le_of_two_le hdt heps hp blocks hact μ₀ ν₀).trans
    (ennreal_le_two_rpow_mul (by linarith) _)

private lemma rpow_sub_half_mul_sqrt (n d : ℕ) {p : ℝ} (hp1 : 1 ≤ p) :
    (n * d : ℝ) ^ (1 / p - 1 / 2) * Real.sqrt (n * d) = (n * d : ℝ) ^ (1 / p) := by
  have hnd_nn : 0 ≤ (n * d : ℝ) := mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d)
  rcases hnd_nn.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero, mul_zero,
      Real.zero_rpow (one_div_pos.mpr (zero_lt_one.trans_le hp1)).ne']
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos, sub_add_cancel]

/-- Repaired sharp entrywise `ℓ_p` `p`-Wasserstein pushforward bound for `1 ≤ p` and `p ≤ 2`,
with constant `C_hat(p) = (n * d : ℝ) ^ (1 / p - 1 / 2)` and repaired additive term
`4 * dt * D * (n * d : ℝ) ^ (1 / p) * periGammaMax blocks`. -/
theorem periLNRolloutEntryLp_wassersteinEDist_le_of_le_two {d k H d_ff n D : ℕ}
    {dt eps p : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ₀ ν₀ : Measure (EntryLpMat (ENNReal.ofReal p) d n))
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (periLNRolloutEntryLp (ENNReal.ofReal p) dt eps blocks))
        (ν₀.map (periLNRolloutEntryLp (ENNReal.ofReal p) dt eps blocks)) ≤
      ENNReal.ofReal ((n * d : ℝ) ^ (1 / p - 1 / 2)) *
          TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₀ ν₀ +
        ENNReal.ofReal (4 * dt * (D : ℝ) * (n * d : ℝ) ^ (1 / p) * periGammaMax blocks) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have hnd_nn : 0 ≤ (n * d : ℝ) := mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d)
  have hC : 0 ≤ (n * d : ℝ) ^ (1 / p - 1 / 2) := Real.rpow_nonneg hnd_nn _
  have hB : 0 ≤ 4 * dt * (D : ℝ) * (n * d : ℝ) ^ (1 / p) * periGammaMax blocks :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hdt) (Nat.cast_nonneg D))
      (Real.rpow_nonneg hnd_nn _)) (periGammaMax_nonneg blocks)
  refine wassersteinEDist_map_le_of_dist_le
    (measurable_periLNRolloutEntryLp (ENNReal.ofReal p) dt eps blocks hact)
    (ENNReal.one_le_ofReal.mpr hp1) hC hB (fun x₁ x₂ ↦ ?_) μ₀ ν₀
  rw [dist_eq_norm, dist_eq_norm, periLNRolloutEntryLp_def, periLNRolloutEntryLp_def,
    ← toEntryLp_sub]
  have hx : ‖ofEntryLp x₁ - ofEntryLp x₂‖ ≤ ‖x₁ - x₂‖ := by
    rw [← ofEntryLp_sub]
    simpa only [toEntryLp_ofEntryLp] using
      frobenius_le_norm_toEntryLp_of_le_two hp1 hp2 (ofEntryLp (x₁ - x₂))
  calc
    ‖toEntryLp (ENNReal.ofReal p)
        (periLNRolloutScaled dt eps blocks (ofEntryLp x₁) -
          periLNRolloutScaled dt eps blocks (ofEntryLp x₂))‖
      ≤ (n * d : ℝ) ^ (1 / p - 1 / 2) *
          (‖x₁ - x₂‖ + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) :=
        (norm_toEntryLp_le_frobenius_of_le_two hp1 hp2 _).trans
          (mul_le_mul_of_nonneg_left
            ((periLNRolloutScaled_sub_frobenius_le hdt heps blocks _ _).trans
              (add_le_add hx le_rfl)) hC)
    _ = (n * d : ℝ) ^ (1 / p - 1 / 2) * ‖x₁ - x₂‖ +
          4 * dt * (D : ℝ) * (n * d : ℝ) ^ (1 / p) * periGammaMax blocks := by
        rw [← rpow_sub_half_mul_sqrt n d hp1]; ring

/-- Repaired entrywise `ℓ_p` `p`-Wasserstein stability bound for `1 ≤ p ≤ 2` in the
`2 ^ ((p - 1) / p)` form. -/
theorem periLNRolloutEntryLp_wassersteinEDist_le_paper_of_le_two {d k H d_ff n D : ℕ}
    {dt eps p : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ₀ ν₀ : Measure (EntryLpMat (ENNReal.ofReal p) d n))
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ₀.map (periLNRolloutEntryLp (ENNReal.ofReal p) dt eps blocks))
        (ν₀.map (periLNRolloutEntryLp (ENNReal.ofReal p) dt eps blocks)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((p - 1) / p)) *
        (ENNReal.ofReal ((n * d : ℝ) ^ (1 / p - 1 / 2)) *
            TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₀ ν₀ +
          ENNReal.ofReal (4 * dt * (D : ℝ) * (n * d : ℝ) ^ (1 / p) * periGammaMax blocks)) :=
  (periLNRolloutEntryLp_wassersteinEDist_le_of_le_two hdt heps hp1 hp2 blocks hact μ₀ ν₀).trans
    (ennreal_le_two_rpow_mul hp1 _)

/-- Repaired entrywise `ℓ_1` `1`-Wasserstein pushforward bound on `EntryLpMat 1 d n`:
`C_hat(1) = √(n * d)` and additive term `4 * dt * D * (n * d) * periGammaMax blocks`. -/
theorem periLNRolloutEntryLp_wassersteinEDist_one_le {d k H d_ff n D : ℕ}
    {dt eps : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (μ₀ ν₀ : Measure (EntryLpMat 1 d n))
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] :
    TauCeti.wassersteinEDist 1
        (μ₀.map (periLNRolloutEntryLp 1 dt eps blocks))
        (ν₀.map (periLNRolloutEntryLp 1 dt eps blocks)) ≤
      ENNReal.ofReal (Real.sqrt (n * d)) * TauCeti.wassersteinEDist 1 μ₀ ν₀ +
        ENNReal.ofReal (4 * dt * (D : ℝ) * (n * d : ℝ) * periGammaMax blocks) := by
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  revert μ₀ ν₀
  rw [h1]
  intro μ₀ ν₀ _ _
  have h := periLNRolloutEntryLp_wassersteinEDist_le_of_le_two hdt heps le_rfl one_le_two
    blocks hact μ₀ ν₀
  simpa only [div_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow,
    Real.rpow_one] using h

end WassersteinStability

end Papers.arxiv_2510_09904
