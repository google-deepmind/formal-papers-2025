module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Krishna Kumar, Markos A. Katsoulakis, "Stability of Transformers
   under Layer Normalization", arXiv:2510.09904 (v2), https://arxiv.org/abs/2510.09904. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09904.WassersteinStability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Stability of Transformers under Layer Normalization: Pre-LN Unboundedness, DRO, and Witnesses

This module formalizes the Pre-LN `p`-Wasserstein unboundedness contrast, deterministic
Wasserstein-1 distributionally robust optimization (DRO) generalization bounds, non-degenerate
Peri-LN witnesses, and `p = 1` entrywise `ℓ_1` counterexamples from Kelvin Kan et al., *Stability
of Transformers under Layer Normalization* (`arXiv:2510.09904v2`), under standard Lean axioms:

1. **Pre-LN rollout measurability and Wasserstein unboundedness (`measurable_preLNRollout`,
   `exists_preLN_wasserstein_unbounded`)**: Borel measurability of depth-`D` Pre-LN rollouts and
   unboundedness of Pre-LN terminal `W_p` distance for fixed finite-distance input laws under unit
   LayerNorm gains and `Real.tanh` activation (`2 ≤ d`, `0 < n`, `0 < d_ff`, `0 ≤ eps`, `1 ≤ p`).
2. **Deterministic Wasserstein-1 DRO bounds (`periLNRolloutScaled_dro_frobenius_le`,
   `periLNRollout_dro_frobenius_le`, `periLNRolloutEntryLp_dro_one_le`,
   `periLNRolloutEntryLp_one_dro_one_le`)**: Kantorovich-Rubinstein expected-loss generalization
   bounds over `W_1` balls on both the Frobenius matrix carrier and the entrywise `ℓ_1` carrier
   `EntryLpMat 1 d n`.
3. **Non-degenerate witness and `p = 1` entrywise `ℓ_1` counterexamples
   (`exists_nondegenerate_periLN_wasserstein_stability`, `exists_counterexample_uq_entryLp_one`,
   `exists_counterexample_dro_entryLp_one`)**: concrete `d = 3, n = 2, D = 2` Peri-LN witness with
   `0 < W_2(μ₀, ν₀) < ⊤`, and explicit `d = 4, n = 2, D = 1` Peri-LN counterexamples refuting the
   unadjusted `4 * D * √(n * d) * γ_max` additive constant on entrywise `ℓ_1` for every prefactor
   `C_hat : ℝ`.

## Main declarations

- `Papers.«arxiv-2510.09904».measurable_preLNRollout`,
  `Papers.«arxiv-2510.09904».exists_preLN_wasserstein_unbounded`.
- `Papers.«arxiv-2510.09904».periLNRolloutScaled_dro_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNRollout_dro_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNRolloutEntryLp_dro_one_le`,
  `Papers.«arxiv-2510.09904».periLNRolloutEntryLp_one_dro_one_le`.
- `Papers.«arxiv-2510.09904».exists_nondegenerate_periLN_wasserstein_stability`,
  `Papers.«arxiv-2510.09904».exists_counterexample_uq_entryLp_one`,
  `Papers.«arxiv-2510.09904».exists_counterexample_dro_entryLp_one`.

## Source correspondence

- Section 3.4 `thm:uq` (`\label{eq:stable_forward_propagation_discrete}`) and Section 5
  `\label{eq:forward_stable_improved}`: `exists_preLN_wasserstein_unbounded`,
  `exists_nondegenerate_periLN_wasserstein_stability`.
- Appendix I (`\label{eq:DRO_deter_bound}`): `periLNRolloutScaled_dro_frobenius_le`,
  `periLNRollout_dro_frobenius_le`, `periLNRolloutEntryLp_dro_one_le`,
  `periLNRolloutEntryLp_one_dro_one_le`.

## Formalization notes

- In `arXiv:2510.09904v2` Section 3.4 (`thm:uq`, `\label{eq:stable_forward_propagation_discrete}`),
  Section 5 (`\label{eq:forward_stable_improved}`), and Appendix I (`main.tex:1299-1333`,
  `\label{eq:DRO_deter_bound}`), the Wasserstein ground norm is defined entrywise as
  `‖X‖_p = (∑_{i,j} |X_{ij}|^p)^{1/p}` (`main.tex:1301`). For `1 ≤ p < 2`, converting the
  Frobenius sensitivity bound `(eq:datawise_sensitivity)` to `‖·‖_p` incurs the factor
  `(n d)^{1/p - 1/2}`, making the sharp additive term `4 Δt D (n d)^{1/p} γ_max`
  (`4 Δt D n d γ_max` at `p = 1`). Both `exists_counterexample_uq_entryLp_one` and
  `exists_counterexample_dro_entryLp_one` refute the unadjusted `p = 1` entrywise `ℓ_1` UQ and DRO
  bounds for every `C_hat : ℝ` on `d = 4, n = 2, D = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2510_09904

open MeasureTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius

local instance instOpensMeasurableSpaceMatrixDRO (d n : ℕ) :
    OpensMeasurableSpace (Matrix (Fin d) (Fin n) ℝ) :=
  opensMeasurable_matrix d n

local instance instOpensMeasurableSpaceMatrixMetricDRO (d n : ℕ) :
    @OpensMeasurableSpace (Matrix (Fin d) (Fin n) ℝ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace inferInstance :=
  opensMeasurable_matrix d n

local instance instSecondCountableTopologyMatrixDRO (d n : ℕ) :
    SecondCountableTopology (Matrix (Fin d) (Fin n) ℝ) :=
  secondCountable_matrix d n

local instance instSecondCountableTopologyMatrixMetricDRO (d n : ℕ) :
    @SecondCountableTopology (Matrix (Fin d) (Fin n) ℝ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
  secondCountable_matrix d n

/-! ### Pre-LN Rollout Measurability and Wasserstein Unboundedness -/

section PreLNUnbounded

private lemma measurable_tanh : Measurable Real.tanh := by
  rw [show Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x from
    funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable

private lemma measurable_preLNBlockStep {d k H d_ff n : ℕ} (eps : ℝ)
    (blk : PreLNBlock d k H d_ff) (hact : Measurable blk.ffn.act) :
    Measurable (preLNBlockStep eps blk (n := n)) := by
  have hln (ln : NeuralNetwork.LayerNormAffine d) :
      Measurable (layerNormAffineMat eps ln (n := n)) :=
    Matrix.measurable_iff.mpr fun r j ↦ by
      simp only [layerNormAffineMat_apply, NeuralNetwork.layerNorm_apply]
      have hcm : Measurable (fun X : Matrix (Fin d) (Fin n) ℝ ↦
          NeuralNetwork.coordMean (colVec X j)) := by
        simp only [NeuralNetwork.coordMean_def, colVec_apply]
        exact (Finset.measurable_sum Finset.univ fun s _ ↦
          Matrix.measurable_apply (i := s) (j := j)).div_const _
      have hcv : Measurable (fun X : Matrix (Fin d) (Fin n) ℝ ↦
          NeuralNetwork.coordVar (colVec X j)) := by
        simp only [NeuralNetwork.coordVar_def, colVec_apply]
        exact (Finset.measurable_sum Finset.univ fun s _ ↦
          ((Matrix.measurable_apply (i := s) (j := j)).sub hcm).pow_const 2).div_const _
      exact (measurable_const.mul
        (((Matrix.measurable_apply (i := r) (j := j)).sub hcm).div
          (Real.continuous_sqrt.measurable.comp (hcv.add measurable_const)))).add measurable_const
  have hmul {l m : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) :
      Measurable (fun X : Matrix (Fin m) (Fin n) ℝ ↦ A * X) :=
    Matrix.measurable_iff.mpr fun r j ↦ by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun s _ ↦
        measurable_const.mul (Matrix.measurable_apply (i := s) (j := j))
  have hsa : Measurable (selfAttnMat blk.attn (n := n)) :=
    Matrix.measurable_iff.mpr fun r j ↦ by
      have heq : (fun Z : Matrix (Fin d) (Fin n) ℝ ↦ selfAttnMat blk.attn Z r j) =
          fun Z ↦ ∑ h : Fin H, ∑ l : Fin n,
            (((blk.attn.heads h).W * (blk.attn.heads h).V) * Z) r l *
              attnWeightsMat (blk.attn.heads h) Z l j := by
        ext Z
        rw [selfAttnMat_def, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [selfAttnHead_def, Matrix.mul_apply]
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun h _ ↦
        Finset.measurable_sum Finset.univ fun l _ ↦
          (((Matrix.measurable_apply (i := r) (j := l)).comp
            (hmul ((blk.attn.heads h).W * (blk.attn.heads h).V))).mul ?_)
      simp only [attnWeightsMat_apply, Finset.softmax_apply]
      have hexp (l' : Fin n) : Measurable (fun Z : Matrix (Fin d) (Fin n) ℝ ↦
          Real.exp (attnScoreMat (blk.attn.heads h) Z l' j)) := by
        refine Real.continuous_exp.measurable.comp ?_
        simp only [attnScoreMat_apply, Matrix.mul_apply, Matrix.transpose_apply]
        exact (Finset.measurable_sum Finset.univ fun _ _ ↦
          (Finset.measurable_sum Finset.univ fun s _ ↦
              measurable_const.mul (Matrix.measurable_apply (i := s) (j := l'))).mul
            (Finset.measurable_sum Finset.univ fun s _ ↦
              measurable_const.mul (Matrix.measurable_apply (i := s) (j := j)))).div_const _
      exact (hexp l).div (Finset.measurable_sum Finset.univ fun l' _ ↦ hexp l')
  have hfm : Measurable (ffnMat blk.ffn (n := n)) :=
    Matrix.measurable_iff.mpr fun r j ↦ by
      have heq : (fun Z : Matrix (Fin d) (Fin n) ℝ ↦ ffnMat blk.ffn Z r j) =
          fun Z ↦ ∑ a : Fin d_ff, blk.ffn.W2 r a *
            blk.ffn.act ((blk.ffn.W1 * Z) a j) := by
        ext Z; rw [ffnMat_eq_mul_act, Matrix.mul_apply]; simp only [Matrix.of_apply]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun a _ ↦
        measurable_const.mul
          (hact.comp ((Matrix.measurable_apply (i := a) (j := j)).comp (hmul blk.ffn.W1)))
  have hattn : Measurable (preLNAttn eps blk (n := n)) := by
    rw [show preLNAttn eps blk (n := n) =
        fun X ↦ selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttn X)
      from funext fun X ↦ preLNAttn_def eps blk X]
    exact hsa.comp (hln blk.lnAttn)
  have hffn : Measurable (preLNFFN eps blk (n := n)) := by
    rw [show preLNFFN eps blk (n := n) = fun X ↦ ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFN X)
      from funext fun X ↦ preLNFFN_def eps blk X]
    exact hfm.comp (hln blk.lnFFN)
  have hmid : Measurable (preLNBlockMid eps blk (n := n)) := by
    rw [show preLNBlockMid eps blk (n := n) = fun X ↦ X + preLNAttn eps blk X
      from funext fun X ↦ preLNBlockMid_def eps blk X]
    exact Matrix.measurable_iff.mpr fun r j ↦
      (Matrix.measurable_apply (i := r) (j := j)).add
        ((Matrix.measurable_apply (i := r) (j := j)).comp hattn)
  rw [show preLNBlockStep eps blk (n := n) =
      fun X ↦ preLNBlockMid eps blk X + preLNFFN eps blk (preLNBlockMid eps blk X)
    from funext fun X ↦ preLNBlockStep_def eps blk X]
  exact Matrix.measurable_iff.mpr fun r j ↦
    ((Matrix.measurable_apply (i := r) (j := j)).comp hmid).add
      ((Matrix.measurable_apply (i := r) (j := j)).comp (hffn.comp hmid))

/-- Borel measurability of `preLNRollout` for measurable block activations. -/
theorem measurable_preLNRollout {d k H d_ff n D : ℕ} (eps : ℝ)
    (blocks : Fin D → PreLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act) :
    Measurable (preLNRollout eps blocks (n := n)) := by
  induction D with
  | zero =>
      rw [show preLNRollout eps blocks (n := n) = id from funext fun _ ↦ rfl]
      exact measurable_id
  | succ D ih =>
      rw [show preLNRollout eps blocks (n := n) =
          fun X0 ↦ preLNBlockStep eps (blocks (Fin.last D))
            (preLNRollout eps (fun i : Fin D ↦ blocks i.castSucc) X0)
        from funext fun X0 ↦ preLNRollout_succ eps blocks X0]
      exact (measurable_preLNBlockStep eps (blocks (Fin.last D)) (hact (Fin.last D))).comp
        (ih _ fun i ↦ hact i.castSucc)

/-- Unboundedness of Pre-LN terminal `p`-Wasserstein distance (`2 ≤ d`, `0 < n`, `0 < d_ff`,
`0 ≤ eps`, `1 ≤ p`): there exist fixed probability laws `μ₀, ν₀` with finite `W_p(μ₀, ν₀) < ⊤`
such that for every threshold `R : ℝ`, a single Pre-LN block with unit LayerNorm gains and
`Real.tanh` activation produces pushforward distance strictly exceeding `ENNReal.ofReal R`. -/
theorem exists_preLN_wasserstein_unbounded {d n k H d_ff : ℕ}
    (hd : 2 ≤ d) (hn : 0 < n) (hd_ff : 0 < d_ff) {eps p : ℝ}
    (heps : 0 ≤ eps) (hp : 1 ≤ p) :
    ∃ μ₀ ν₀ : Measure (Matrix (Fin d) (Fin n) ℝ),
      IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure ν₀ ∧
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₀ ν₀ < ⊤ ∧
      ∀ R : ℝ, ∃ blocks : Fin 1 → PreLNBlock d k H d_ff,
        (blocks 0).lnAttn.gain = 1 ∧ (blocks 0).lnFFN.gain = 1 ∧
        (blocks 0).ffn.act = Real.tanh ∧
        ENNReal.ofReal R <
          TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (μ₀.map (preLNRollout eps blocks))
            (ν₀.map (preLNRollout eps blocks)) := by
  let r0 : Fin d := ⟨0, by omega⟩
  let r1 : Fin d := ⟨1, by omega⟩
  let j0 : Fin n := ⟨0, hn⟩
  let a0 : Fin d_ff := ⟨0, hd_ff⟩
  have hr_ne : r1 ≠ r0 := by simp [r0, r1, Fin.ext_iff]
  let X₀ : Matrix (Fin d) (Fin n) ℝ := 0
  let X₁ : Matrix (Fin d) (Fin n) ℝ :=
    Matrix.of fun r j ↦ if j = j0 then (if r = r0 then 1 else if r = r1 then -1 else 0) else 0
  have hp0 : ENNReal.ofReal p ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne'
  refine ⟨Measure.dirac X₀, Measure.dirac X₁, inferInstance, inferInstance, ?_, fun R ↦ ?_⟩
  · rw [TauCeti.wassersteinEDist_dirac_dirac hp0, edist_dist]
    exact ENNReal.ofReal_lt_top
  · let ln : NeuralNetwork.LayerNormAffine d := ⟨1, 0⟩
    have hmean1 : NeuralNetwork.coordMean (colVec X₁ j0) = 0 := by
      rw [NeuralNetwork.coordMean_def]
      have hsum : ∑ i : Fin d, colVec X₁ j0 i = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({r0, r1} : Finset (Fin d))) (fun x _ hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [X₁, hx.1, hx.2]), Finset.sum_pair hr_ne.symm]
        simp [X₁, hr_ne]
      rw [hsum, zero_div]
    have hvar1 : 0 < NeuralNetwork.coordVar (colVec X₁ j0) := by
      rw [NeuralNetwork.coordVar_def]
      refine div_pos (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨r0, Finset.mem_univ r0, ?_⟩)
        (Nat.cast_pos.mpr (by omega))
      rw [hmean1, sub_zero]; simp [X₁]
    let z0 : ℝ := layerNormAffineMat eps ln X₁ r0 j0
    have hz0_pos : 0 < z0 := by
      simp only [z0, layerNormAffineMat_apply, NeuralNetwork.layerNorm_apply, ln,
        Pi.one_apply, Pi.zero_apply, one_mul, add_zero, hmean1, sub_zero]
      have hx : colVec X₁ j0 r0 = 1 := by simp [X₁]
      rw [hx]
      exact div_pos one_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hvar1 heps))
    have htanh_pos : 0 < Real.tanh z0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hz0_pos) (Real.cosh_pos z0)
    let W1 : Matrix (Fin d_ff) (Fin d) ℝ :=
      Matrix.of fun a r ↦ if a = a0 ∧ r = r0 then 1 else 0
    let c : ℝ := (max R 0 + 1) / Real.tanh z0
    let W2 : Matrix (Fin d) (Fin d_ff) ℝ :=
      Matrix.of fun r a ↦ if r = r0 ∧ a = a0 then c else 0
    let blk : PreLNBlock d k H d_ff :=
      ⟨ln, ⟨fun _ ↦ ⟨0, 0, 0, 0⟩⟩, ln, ⟨W1, W2, Real.tanh⟩⟩
    let blocks : Fin 1 → PreLNBlock d k H d_ff := fun _ ↦ blk
    refine ⟨blocks, rfl, rfl, rfl, ?_⟩
    have hmeas := measurable_preLNRollout eps blocks (n := n) fun _ ↦ measurable_tanh
    rw [Measure.map_dirac' hmeas, Measure.map_dirac' hmeas,
      TauCeti.wassersteinEDist_dirac_dirac hp0, edist_dist, dist_eq_norm]
    have hattn_zero (X : Matrix (Fin d) (Fin n) ℝ) : preLNAttn eps blk X = 0 := by
      ext r j; rw [preLNAttn_def, selfAttnMat_apply]; simp [blk, selfAttnHead_apply]
    have hT0 : preLNRollout eps blocks X₀ = 0 := by
      rw [preLNRollout_succ, preLNRollout_zero, preLNBlockStep_def, preLNBlockMid_def]
      simp only [blocks, X₀, hattn_zero, add_zero, zero_add]
      ext r j
      have hln0 (r' : Fin d) :
          layerNormAffineMat eps ln (0 : Matrix (Fin d) (Fin n) ℝ) r' j = 0 := by
        rw [layerNormAffineMat_apply, NeuralNetwork.layerNorm_apply]
        simp [ln, NeuralNetwork.coordMean_def]
      rw [preLNFFN_def, ffnMat_apply, ffnVec_apply]
      simp only [blk, Matrix.mulVec, dotProduct, NeuralNetwork.multidimAct_apply,
        colVec_apply, hln0, mul_zero, Finset.sum_const_zero, Real.tanh_zero, Matrix.zero_apply]
    have hTX1 : preLNRollout eps blocks X₁ r0 j0 = 1 + c * Real.tanh z0 := by
      rw [preLNRollout_succ, preLNRollout_zero, preLNBlockStep_def, preLNBlockMid_def]
      simp only [blocks, hattn_zero, add_zero, Matrix.add_apply]
      have hx1 : X₁ r0 j0 = 1 := by simp [X₁]
      have hffn : preLNFFN eps blk X₁ r0 j0 = c * Real.tanh z0 := by
        rw [preLNFFN_def, ffnMat_apply, ffnVec_apply]
        simp only [blk, Matrix.mulVec, dotProduct, NeuralNetwork.multidimAct_apply]
        rw [Finset.sum_eq_single a0 (fun b _ hb ↦ by simp [W2, hb]) (by simp)]
        have hw1 : ∑ x : Fin d, W1 a0 x * colVec (layerNormAffineMat eps ln X₁) j0 x = z0 := by
          rw [Finset.sum_eq_single r0 (fun x _ hx ↦ by simp [W1, hx]) (by simp)]
          simp [W1, z0]
        rw [hw1]
        simp [W2]
      rw [hx1, hffn]
    have hc_val : c * Real.tanh z0 = max R 0 + 1 := div_mul_cancel₀ _ htanh_pos.ne'
    have hgt : max R 0 < ‖preLNRollout eps blocks X₀ - preLNRollout eps blocks X₁‖ := by
      rw [hT0, zero_sub, norm_neg]
      have hle := Matrix.norm_apply_le_frobenius_norm (preLNRollout eps blocks X₁) r0 j0
      rw [hTX1, hc_val, Real.norm_eq_abs] at hle
      linarith [le_max_right R 0, le_abs_self (1 + (max R 0 + 1))]
    exact (ENNReal.ofReal_le_ofReal (le_max_left R 0)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff ((le_max_right R 0).trans_lt hgt)).mpr hgt)

end PreLNUnbounded

/-! ### Deterministic Wasserstein-1 DRO Generalization Bounds -/

section DeterministicDRO

private lemma integral_sub_le_of_wassersteinEDist_one_le
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [OpensMeasurableSpace X]
    {T : X → X} (hT : Measurable T) {f : X → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {ν μ_hat : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_hat]
    (hν : Integrable (fun x ↦ f (T x)) ν) (hμ : Integrable (fun x ↦ f (T x)) μ_hat)
    {B : ℝ} (hB : 0 ≤ B)
    (hW : TauCeti.wassersteinEDist 1 (ν.map T) (μ_hat.map T) ≤ ENNReal.ofReal B) :
    ∫ x, f (T x) ∂ν ≤ ∫ x, f (T x) ∂μ_hat + (L : ℝ) * B := by
  rcases eq_or_ne L 0 with rfl | hL
  · obtain ⟨x₀⟩ : Nonempty X := ν.nonempty_of_neZero
    have hconst : ∀ x : X, f (T x) = f (T x₀) := fun x ↦ by
      have hd := hf.dist_le_mul (T x) (T x₀)
      simp only [NNReal.coe_zero, zero_mul] at hd
      exact dist_le_zero.mp hd
    simp [show (fun x ↦ f (T x)) = fun _ ↦ f (T x₀) from funext hconst]
  · have hf_asm_ν : AEStronglyMeasurable f (ν.map T) := hf.continuous.aestronglyMeasurable
    have hf_asm_μ : AEStronglyMeasurable f (μ_hat.map T) := hf.continuous.aestronglyMeasurable
    have hint_ν : Integrable f (ν.map T) :=
      (integrable_map_measure hf_asm_ν hT.aemeasurable).mpr hν
    have hint_μ : Integrable f (μ_hat.map T) :=
      (integrable_map_measure hf_asm_μ hT.aemeasurable).mpr hμ
    rw [← integral_map hT.aemeasurable hf_asm_ν, ← integral_map hT.aemeasurable hf_asm_μ]
    have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL)
    let g : X → ℝ := fun x ↦ (L : ℝ)⁻¹ * f x
    have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [g, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hL_pos),
        NNReal.coe_one, one_mul]
      exact (mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (inv_nonneg.mpr hL_pos.le)).trans_eq
        (inv_mul_cancel_left₀ hL_pos.ne' _)
    have hkr := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip
      (hint_ν.const_mul (L : ℝ)⁻¹) (hint_μ.const_mul (L : ℝ)⁻¹)).trans hW
    simp only [g, integral_const_mul, ← mul_sub] at hkr
    by_cases hdiff : ∫ x, f x ∂ν.map T - ∫ x, f x ∂μ_hat.map T ≤ 0
    · linarith [mul_nonneg hL_pos.le hB]
    · have hmul := mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff hB).mp hkr) hL_pos.le
      rw [mul_inv_cancel_left₀ hL_pos.ne'] at hmul
      linarith

/-- Deterministic `W_1` DRO generalization bound on the Frobenius matrix carrier for
`Δt`-scaled Peri-LN Transformer rollouts (`0 ≤ dt`, `0 ≤ eps`, `0 ≤ r`). -/
theorem periLNRolloutScaled_dro_frobenius_le {d k H d_ff n D : ℕ} {Y : Type*}
    {dt eps r : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps) (hr : 0 ≤ r)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (y : Y) {L : ℝ≥0}
    (hLip : LipschitzWith L (fun X ↦ G X y))
    (ν μ_hat : Measure (Matrix (Fin d) (Fin n) ℝ))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_hat]
    (hν : Integrable (fun X₀ ↦ G (periLNRolloutScaled dt eps blocks X₀) y) ν)
    (hμ : Integrable (fun X₀ ↦ G (periLNRolloutScaled dt eps blocks X₀) y) μ_hat)
    (hball : TauCeti.wassersteinEDist 1 ν μ_hat ≤ ENNReal.ofReal r) :
    ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y ∂ν ≤
      ∫ X₀, G (periLNRolloutScaled dt eps blocks X₀) y ∂μ_hat +
        (L : ℝ) * (r + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) := by
  have hB0 : 0 ≤ 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hdt) (Nat.cast_nonneg D))
      (Real.sqrt_nonneg _)) (periGammaMax_nonneg blocks)
  have hW : TauCeti.wassersteinEDist 1
      (ν.map (periLNRolloutScaled dt eps blocks))
      (μ_hat.map (periLNRolloutScaled dt eps blocks)) ≤
      ENNReal.ofReal (r + 4 * dt * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) := by
    have h1 := periLNRolloutScaled_wassersteinEDist_frobenius_le hdt heps le_rfl blocks hact
      ν μ_hat
    rw [ENNReal.ofReal_one] at h1
    exact h1.trans ((add_le_add hball le_rfl).trans_eq (ENNReal.ofReal_add hr hB0).symm)
  exact integral_sub_le_of_wassersteinEDist_one_le
    (measurable_periLNRolloutScaled dt eps blocks hact) hLip hν hμ (add_nonneg hr hB0) hW

/-- Deterministic `W_1` DRO generalization bound on the Frobenius matrix carrier for standard
(`Δt = 1`) Peri-LN Transformer rollouts (`0 ≤ eps`, `0 ≤ r`). -/
theorem periLNRollout_dro_frobenius_le {d k H d_ff n D : ℕ} {Y : Type*}
    {eps r : ℝ} (heps : 0 ≤ eps) (hr : 0 ≤ r)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (y : Y) {L : ℝ≥0}
    (hLip : LipschitzWith L (fun X ↦ G X y))
    (ν μ_hat : Measure (Matrix (Fin d) (Fin n) ℝ))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_hat]
    (hν : Integrable (fun X₀ ↦ G (periLNRollout eps blocks X₀) y) ν)
    (hμ : Integrable (fun X₀ ↦ G (periLNRollout eps blocks X₀) y) μ_hat)
    (hball : TauCeti.wassersteinEDist 1 ν μ_hat ≤ ENNReal.ofReal r) :
    ∫ X₀, G (periLNRollout eps blocks X₀) y ∂ν ≤
      ∫ X₀, G (periLNRollout eps blocks X₀) y ∂μ_hat +
        (L : ℝ) * (r + 4 * (D : ℝ) * Real.sqrt (n * d) * periGammaMax blocks) := by
  have heq : periLNRolloutScaled 1 eps blocks (n := n) = periLNRollout eps blocks :=
    funext fun X0 ↦ periLNRolloutScaled_one eps blocks X0
  simpa only [heq, mul_one, one_mul] using
    periLNRolloutScaled_dro_frobenius_le zero_le_one heps hr blocks hact G y hLip ν μ_hat
      (by simpa only [heq] using hν) (by simpa only [heq] using hμ) hball

/-- Repaired deterministic `W_1` DRO generalization bound on the entrywise `ℓ_1` carrier
`EntryLpMat 1 d n` (`0 ≤ dt`, `0 ≤ eps`, `0 ≤ r`): `r` is scaled by `√(n * d)` and the additive
term is `4 * dt * D * (n * d) * periGammaMax blocks`. -/
theorem periLNRolloutEntryLp_dro_one_le {d k H d_ff n D : ℕ} {Y : Type*}
    {dt eps r : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps) (hr : 0 ≤ r)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (G : EntryLpMat 1 d n → Y → ℝ) (y : Y) {L : ℝ≥0}
    (hLip : LipschitzWith L (fun x ↦ G x y))
    (ν μ_hat : Measure (EntryLpMat 1 d n))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_hat]
    (hν : Integrable (fun x₀ ↦ G (periLNRolloutEntryLp 1 dt eps blocks x₀) y) ν)
    (hμ : Integrable (fun x₀ ↦ G (periLNRolloutEntryLp 1 dt eps blocks x₀) y) μ_hat)
    (hball : TauCeti.wassersteinEDist 1 ν μ_hat ≤ ENNReal.ofReal r) :
    ∫ x₀, G (periLNRolloutEntryLp 1 dt eps blocks x₀) y ∂ν ≤
      ∫ x₀, G (periLNRolloutEntryLp 1 dt eps blocks x₀) y ∂μ_hat +
        (L : ℝ) * (Real.sqrt (n * d) * r +
          4 * dt * (D : ℝ) * (n * d : ℝ) * periGammaMax blocks) := by
  have hB0 : 0 ≤ 4 * dt * (D : ℝ) * (n * d : ℝ) * periGammaMax blocks :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hdt) (Nat.cast_nonneg D))
      (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d))) (periGammaMax_nonneg blocks)
  have hCr : 0 ≤ Real.sqrt (n * d) * r := mul_nonneg (Real.sqrt_nonneg _) hr
  have hW : TauCeti.wassersteinEDist 1
      (ν.map (periLNRolloutEntryLp 1 dt eps blocks))
      (μ_hat.map (periLNRolloutEntryLp 1 dt eps blocks)) ≤
      ENNReal.ofReal (Real.sqrt (n * d) * r +
        4 * dt * (D : ℝ) * (n * d : ℝ) * periGammaMax blocks) := by
    refine (periLNRolloutEntryLp_wassersteinEDist_one_le hdt heps blocks hact ν μ_hat).trans ?_
    rw [ENNReal.ofReal_add hCr hB0, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    gcongr
  exact integral_sub_le_of_wassersteinEDist_one_le
    (measurable_periLNRolloutEntryLp 1 dt eps blocks hact) hLip hν hμ (add_nonneg hCr hB0) hW

/-- Repaired deterministic `W_1` DRO generalization bound on `EntryLpMat 1 d n` at `Δt = 1`. -/
theorem periLNRolloutEntryLp_one_dro_one_le {d k H d_ff n D : ℕ} {Y : Type*}
    {eps r : ℝ} (heps : 0 ≤ eps) (hr : 0 ≤ r)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (G : EntryLpMat 1 d n → Y → ℝ) (y : Y) {L : ℝ≥0}
    (hLip : LipschitzWith L (fun x ↦ G x y))
    (ν μ_hat : Measure (EntryLpMat 1 d n))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_hat]
    (hν : Integrable (fun x₀ ↦ G (periLNRolloutEntryLp 1 1 eps blocks x₀) y) ν)
    (hμ : Integrable (fun x₀ ↦ G (periLNRolloutEntryLp 1 1 eps blocks x₀) y) μ_hat)
    (hball : TauCeti.wassersteinEDist 1 ν μ_hat ≤ ENNReal.ofReal r) :
    ∫ x₀, G (periLNRolloutEntryLp 1 1 eps blocks x₀) y ∂ν ≤
      ∫ x₀, G (periLNRolloutEntryLp 1 1 eps blocks x₀) y ∂μ_hat +
        (L : ℝ) * (Real.sqrt (n * d) * r +
          4 * (D : ℝ) * (n * d : ℝ) * periGammaMax blocks) := by
  simpa only [one_mul, mul_one] using
    periLNRolloutEntryLp_dro_one_le zero_le_one heps hr blocks hact G y hLip ν μ_hat hν hμ hball

end DeterministicDRO

/-! ### Non-Degenerate Witness and `p = 1` Entrywise `ℓ_1` Counterexamples -/

section WitnessAndCounterexamples

/-- Concrete non-degenerate Peri-LN witness (`d = 3, n = 2, k = 2, H = 2, d_ff = 4, D = 2`)
with two distinct probability laws (`0 < W_2(μ₀, ν₀) < ⊤`, finite second moments) and `Real.tanh`
activations satisfying the finite real `W_2` stability bound. -/
theorem exists_nondegenerate_periLN_wasserstein_stability :
    ∃ (blocks : Fin 2 → PeriLNBlock 3 2 2 4)
      (μ₀ ν₀ : Measure (Matrix (Fin 3) (Fin 2) ℝ)),
      IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure ν₀ ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal 2) μ₀ ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal 2) ν₀ ∧
      (∀ i : Fin 2, (blocks i).ffn.act = Real.tanh) ∧
      0 < periGammaMax blocks ∧
      0 < (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ₀ ν₀).toReal ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal 2)
          (μ₀.map (periLNRollout 1 blocks))
          (ν₀.map (periLNRollout 1 blocks))).toReal ≤
        (2 : ℝ) ^ (((2 : ℝ) - 1) / 2) *
          ((TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ₀ ν₀).toReal +
            4 * (2 : ℝ) * Real.sqrt (2 * 3) * periGammaMax blocks) := by
  obtain ⟨blocks, X0, _, hln, _, hffn, _, _, _⟩ := exists_nondegenerate_periLN_rollout
  let X1 : Matrix (Fin 3) (Fin 2) ℝ := X0 + Matrix.of (fun _ _ ↦ (1 : ℝ))
  let μ₀ : Measure (Matrix (Fin 3) (Fin 2) ℝ) := Measure.dirac X0
  let ν₀ : Measure (Matrix (Fin 3) (Fin 2) ℝ) := Measure.dirac X1
  have hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) μ₀ :=
    TauCeti.hasFiniteMoment_dirac _ X0
  have hν_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) ν₀ :=
    TauCeti.hasFiniteMoment_dirac _ X1
  have hact_eq : ∀ i : Fin 2, (blocks i).ffn.act = Real.tanh := fun i ↦ (hffn i).2.2
  have hact_meas : ∀ i : Fin 2, Measurable (blocks i).ffn.act := fun i ↦ by
    rw [hact_eq i]; exact measurable_tanh
  have hγ_pos : 0 < periGammaMax blocks :=
    lt_of_lt_of_le (norm_pos_iff.mpr ((hln 0).1 0)) (periGammaMax_attn_apply_le blocks 0 0)
  have hW_pos : 0 < (TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ₀ ν₀).toReal := by
    rw [TauCeti.wassersteinEDist_dirac_dirac (by norm_num), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg, dist_pos]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [X1] at h00
  exact ⟨blocks, μ₀, ν₀, inferInstance, inferInstance, hμ_mom, hν_mom, hact_eq, hγ_pos, hW_pos,
    periLNRollout_wasserstein_toReal_frobenius_le zero_le_one one_le_two blocks hact_meas
      μ₀ ν₀ hμ_mom hν_mom⟩

private def ceVec : Fin 4 → ℝ := fun r ↦ if r.val < 2 then 1 else -1

private def ceMat : Matrix (Fin 4) (Fin 2) ℝ := ofColVecs fun _ ↦ ceVec

private lemma ceVec_coordMean : NeuralNetwork.coordMean ceVec = 0 := by
  rw [NeuralNetwork.coordMean_def, Fin.sum_univ_four]
  norm_num [ceVec]

private lemma ceVec_coordVar : NeuralNetwork.coordVar ceVec = 1 := by
  rw [NeuralNetwork.coordVar_def, ceVec_coordMean, Fin.sum_univ_four]
  norm_num [ceVec]

private lemma layerNorm_ceVec_sign {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c) :
    NeuralNetwork.layerNorm 0 1 0 ((σ * c) • ceVec) = σ • ceVec := by
  have heq : (σ * c) • ceVec = c • (σ • ceVec) := by
    ext r; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, layerNorm_zero_smul hc]
  ext r
  have hsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [NeuralNetwork.layerNorm_apply, coordMean_smul, ceVec_coordMean, mul_zero,
    coordVar_smul, ceVec_coordVar, mul_one, hsq]
  simp

private noncomputable def ceHead : AttnHead 4 1 where
  Q := Matrix.of fun _ r ↦ if r = 0 then 1 else 0
  K := Matrix.of fun _ r ↦ if r = 0 then 1 else 0
  V := Matrix.of fun _ r ↦ ceVec r
  W := Matrix.of fun r _ ↦ ceVec r

private noncomputable def ceBlock : PeriLNBlock 4 1 1 4 where
  lnAttnIn := ⟨1, 0⟩
  lnAttnOut := ⟨1, 0⟩
  attn := ⟨fun _ ↦ ceHead⟩
  lnFFNIn := ⟨1, 0⟩
  lnFFNOut := ⟨1, 0⟩
  ffn := ⟨1, 1, Real.tanh⟩

private noncomputable def ceBlocks : Fin 1 → PeriLNBlock 4 1 1 4 := fun _ ↦ ceBlock

private lemma ceBlocks_periGammaMax : periGammaMax ceBlocks = 1 := by
  apply le_antisymm
  · rw [periGammaMax_def]
    exact_mod_cast (Finset.sup_le fun i _ ↦ sup_le
      (Finset.sup_le fun r _ ↦ by simp [ceBlocks, ceBlock])
      (Finset.sup_le fun r _ ↦ by simp [ceBlocks, ceBlock]))
  · simpa [ceBlocks, ceBlock] using periGammaMax_attn_apply_le ceBlocks 0 0

private lemma selfAttnMat_ceMat_smul (a : ℝ) :
    selfAttnMat ceBlock.attn (a • ceMat) = (4 * a) • ceMat := by
  have hWV (r : Fin 4) (l : Fin 2) :
      (ceHead.W * ceHead.V * (a • ceMat)) r l = (4 * a) * ceVec r := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_one]
    have hV : (ceHead.V * (a • ceMat)) 0 l = 4 * a := by
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      norm_num [ceHead, ceMat, ceVec]; ring
    rw [hV]; simp only [ceHead, Matrix.of_apply]; ring
  ext r j
  rw [selfAttnMat_def, Matrix.sum_apply, Fin.sum_univ_one]
  change (selfAttnHead ceHead (a • ceMat)) r j = ((4 * a) • ceMat) r j
  rw [selfAttnHead_def, Matrix.mul_apply]
  simp_rw [hWV r, ← Finset.mul_sum, sum_attnWeightsMat_col (by decide) ceHead (a • ceMat) j,
    mul_one, Matrix.smul_apply, smul_eq_mul, ceMat, ofColVecs_apply]

private lemma ffnMat_ceMat_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ffnMat ceBlock.ffn (σ • ceMat) = (σ * Real.tanh 1) • ceMat := by
  ext r j
  rw [ffnMat_apply, ffnVec_apply]
  simp only [ceBlock, Matrix.one_mulVec, NeuralNetwork.multidimAct_apply, Matrix.smul_apply,
    smul_eq_mul, colVec_smul, Pi.smul_apply, ceMat, colVec_ofColVecs, ofColVecs_apply]
  have hneg : Real.tanh (-1) = -Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg,
      neg_div]
  rcases hσ with rfl | rfl <;> (fin_cases r <;> simp [ceVec, hneg])

private lemma tanh_one_pos : 0 < Real.tanh 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)

private lemma periLNRollout_ceBlocks_sign {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s) :
    periLNRolloutScaled 1 0 ceBlocks ((σ * s) • ceMat) = (σ * (s + 2)) • ceMat := by
  rw [periLNRolloutScaled_one, periLNRollout_succ, periLNRollout_zero, periLNBlockStep_def,
    periLNBlockMid_def]
  simp only [ceBlocks]
  have hln_eval {c : ℝ} (hc : 0 < c) :
      layerNormAffineMat 0 (⟨1, 0⟩ : NeuralNetwork.LayerNormAffine 4) ((σ * c) • ceMat) =
        σ • ceMat := by
    ext r j; rw [layerNormAffineMat_apply, colVec_smul]
    simpa [ceMat] using congrFun (layerNorm_ceVec_sign hσ hc) r
  have hInA : ceBlock.lnAttnIn = ⟨1, 0⟩ := rfl
  have hOutA : ceBlock.lnAttnOut = ⟨1, 0⟩ := rfl
  have hInF : ceBlock.lnFFNIn = ⟨1, 0⟩ := rfl
  have hOutF : ceBlock.lnFFNOut = ⟨1, 0⟩ := rfl
  have hattn : periLNAttn 0 ceBlock ((σ * s) • ceMat) = σ • ceMat := by
    rw [periLNAttn_def, hInA, hOutA, hln_eval hs, selfAttnMat_ceMat_smul σ,
      show (4 * σ) • ceMat = (σ * 4) • ceMat by rw [mul_comm]]
    exact hln_eval (by norm_num)
  have hmid : (σ * s) • ceMat + σ • ceMat = (σ * (s + 1)) • ceMat := by
    ext r j; simp; ring
  have hffn : periLNFFN 0 ceBlock ((σ * (s + 1)) • ceMat) = σ • ceMat := by
    rw [periLNFFN_def, hInF, hOutF, hln_eval (by linarith), ffnMat_ceMat_sign hσ]
    exact hln_eval tanh_one_pos
  rw [hattn, hmid, hffn]
  ext r j; simp; ring

private lemma norm_toEntryLp_one_ceMat : ‖toEntryLp 1 ceMat‖ = 8 := by
  rw [PiLp.norm_eq_of_L1, Fintype.sum_prod_type, Fin.sum_univ_four]
  norm_num [toEntryLp_apply, ceMat, ceVec, Fin.sum_univ_two]

private lemma four_sqrt_eight_lt_twelve :
    4 * (1 : ℝ) * Real.sqrt ((2 : ℕ) * (4 : ℕ)) * 1 < 12 := by
  have hsqrt : Real.sqrt 8 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have heq : ((2 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) = 8 := by norm_num
  rw [heq]; linarith

private lemma ce_chat_mul_le (C_hat : ℝ) : C_hat * (16 * (1 / max |C_hat| 1)) ≤ 16 := by
  have hmax_pos : 0 < max |C_hat| 1 := lt_of_lt_of_le zero_lt_one (le_max_right |C_hat| 1)
  calc
    C_hat * (16 * (1 / max |C_hat| 1)) ≤ |C_hat| * (16 * (1 / max |C_hat| 1)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C_hat) (by positivity)
    _ ≤ max |C_hat| 1 * (16 * (1 / max |C_hat| 1)) :=
      mul_le_mul_of_nonneg_right (le_max_left |C_hat| 1) (by positivity)
    _ = 16 := by field_simp [hmax_pos.ne']

/-- Explicit compiling counterexample on `EntryLpMat 1 4 2` (`d = 4, n = 2, D = 1, eps = 0`)
refuting the unadjusted `p = 1` entrywise `ℓ_1` Wasserstein bound
`W_1(μ_D, ν_D) ≤ C_hat * W_1(μ₀, ν₀) + 4 * D * √(n * d) * γ_max` for **every** constant
`C_hat : ℝ`, with nonconstant tokens (`0 < coordVar`) at all four LayerNorm evaluations. -/
theorem exists_counterexample_uq_entryLp_one :
    ∃ blocks : Fin 1 → PeriLNBlock 4 1 1 4,
      (blocks 0).ffn.act = Real.tanh ∧
      ((blocks 0).attn.heads 0).Q ≠ 0 ∧ ((blocks 0).attn.heads 0).K ≠ 0 ∧
      ((blocks 0).attn.heads 0).V ≠ 0 ∧ ((blocks 0).attn.heads 0).W ≠ 0 ∧
      (blocks 0).ffn.W1 ≠ 0 ∧ (blocks 0).ffn.W2 ≠ 0 ∧
      ∀ C_hat : ℝ, ∃ x₁ x₂ : EntryLpMat 1 4 2,
        (∀ j : Fin 2,
          0 < NeuralNetwork.coordVar (colVec (ofEntryLp x₁) j) ∧
          0 < NeuralNetwork.coordVar (colVec (ofEntryLp x₂) j) ∧
          0 < NeuralNetwork.coordVar
            (colVec (selfAttnMat (blocks 0).attn
              (layerNormAffineMat 0 (blocks 0).lnAttnIn (ofEntryLp x₁))) j) ∧
          0 < NeuralNetwork.coordVar
            (colVec (periLNBlockMid 0 (blocks 0) (ofEntryLp x₁)) j) ∧
          0 < NeuralNetwork.coordVar
            (colVec (ffnMat (blocks 0).ffn
              (layerNormAffineMat 0 (blocks 0).lnFFNIn
                (periLNBlockMid 0 (blocks 0) (ofEntryLp x₁)))) j)) ∧
        C_hat * (TauCeti.wassersteinEDist 1 (Measure.dirac x₁) (Measure.dirac x₂)).toReal +
            4 * (1 : ℝ) * Real.sqrt ((2 : ℕ) * (4 : ℕ)) * periGammaMax blocks <
          (TauCeti.wassersteinEDist 1
            ((Measure.dirac x₁).map (periLNRolloutEntryLp 1 1 0 blocks))
            ((Measure.dirac x₂).map (periLNRolloutEntryLp 1 1 0 blocks))).toReal := by
  refine ⟨ceBlocks, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun C_hat ↦ ?_⟩
  · intro h; have := congrFun (congrFun h 0) 0; norm_num [ceBlocks, ceBlock, ceHead] at this
  · intro h; have := congrFun (congrFun h 0) 0; norm_num [ceBlocks, ceBlock, ceHead] at this
  · intro h; have := congrFun (congrFun h 0) 0; norm_num [ceBlocks, ceBlock, ceHead, ceVec] at this
  · intro h; have := congrFun (congrFun h 0) 0; norm_num [ceBlocks, ceBlock, ceHead, ceVec] at this
  · intro h; have := congrFun (congrFun h 0) 0; norm_num [ceBlocks, ceBlock] at this
  · intro h; have := congrFun (congrFun h 0) 0; norm_num [ceBlocks, ceBlock] at this
  · let s : ℝ := 1 / max |C_hat| 1
    have hs : 0 < s := div_pos one_pos (lt_of_lt_of_le zero_lt_one (le_max_right |C_hat| 1))
    let x₁ : EntryLpMat 1 4 2 := toEntryLp 1 ((1 * s) • ceMat)
    let x₂ : EntryLpMat 1 4 2 := toEntryLp 1 ((-1 * s) • ceMat)
    have hmeas := measurable_periLNRolloutEntryLp 1 (n := 2) 1 0 ceBlocks fun _ ↦ measurable_tanh
    refine ⟨x₁, x₂, fun j ↦ ?_, ?_⟩
    · simp only [x₁, x₂, ofEntryLp_toEntryLp, ceBlocks, one_mul, neg_one_mul]
      have hvar_smul {c : ℝ} (hc : c ≠ 0) :
          0 < NeuralNetwork.coordVar (colVec (c • ceMat) j) := by
        rw [colVec_smul, ceMat, colVec_ofColVecs, coordVar_smul, ceVec_coordVar, mul_one]
        exact sq_pos_of_ne_zero hc
      have hln1 : layerNormAffineMat 0 ceBlock.lnAttnIn (s • ceMat) = ceMat := by
        ext r j'; rw [layerNormAffineMat_apply, colVec_smul]
        simpa [ceBlock, ceMat] using congrFun (layerNorm_ceVec_sign (Or.inl rfl) hs) r
      have hsa : selfAttnMat ceBlock.attn ceMat = (4 : ℝ) • ceMat := by
        simpa using selfAttnMat_ceMat_smul 1
      have hmid_eq : periLNBlockMid 0 ceBlock (s • ceMat) = (s + 1) • ceMat := by
        rw [periLNBlockMid_def, periLNAttn_def, hln1, hsa]
        have hout : layerNormAffineMat 0 ceBlock.lnAttnOut ((4 : ℝ) • ceMat) = ceMat := by
          ext r j'; rw [layerNormAffineMat_apply, colVec_smul]
          simpa [ceBlock, ceMat] using
            congrFun (layerNorm_ceVec_sign (Or.inl rfl) (by norm_num : (0 : ℝ) < 4)) r
        rw [hout, add_smul, one_smul]
      have hln2 : layerNormAffineMat 0 ceBlock.lnFFNIn ((s + 1) • ceMat) = ceMat := by
        ext r j'; rw [layerNormAffineMat_apply, colVec_smul]
        simpa [ceBlock, ceMat] using congrFun (layerNorm_ceVec_sign (Or.inl rfl) (by linarith)) r
      have hffn_eq : ffnMat ceBlock.ffn ceMat = Real.tanh 1 • ceMat := by
        simpa using ffnMat_ceMat_sign (Or.inl rfl)
      refine ⟨hvar_smul hs.ne', hvar_smul (neg_ne_zero.mpr hs.ne'), ?_, ?_, ?_⟩
      · rw [hln1, hsa]; exact hvar_smul (by norm_num)
      · rw [hmid_eq]; exact hvar_smul (by linarith)
      · rw [hmid_eq, hln2, hffn_eq]; exact hvar_smul tanh_one_pos.ne'
    · have hWin : (TauCeti.wassersteinEDist 1 (Measure.dirac x₁) (Measure.dirac x₂)).toReal =
          16 * s := by
        rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist,
          ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm]
        have hdiff : x₁ - x₂ = (2 * s) • toEntryLp 1 ceMat := by
          dsimp only [x₁, x₂]
          rw [← toEntryLp_sub, ← toEntryLp_smul]
          congr 1; ext r j; simp; ring
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), norm_toEntryLp_one_ceMat]; ring
      have hWout : (TauCeti.wassersteinEDist 1
          ((Measure.dirac x₁).map (periLNRolloutEntryLp 1 1 0 ceBlocks))
          ((Measure.dirac x₂).map (periLNRolloutEntryLp 1 1 0 ceBlocks))).toReal =
          16 * s + 32 := by
        rw [Measure.map_dirac' hmeas, Measure.map_dirac' hmeas,
          TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist,
          ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm, periLNRolloutEntryLp_def,
          periLNRolloutEntryLp_def, ofEntryLp_toEntryLp, ofEntryLp_toEntryLp,
          periLNRollout_ceBlocks_sign (Or.inl rfl) hs,
          periLNRollout_ceBlocks_sign (Or.inr rfl) hs]
        have hdiff : toEntryLp 1 ((1 * (s + 2)) • ceMat) - toEntryLp 1 ((-1 * (s + 2)) • ceMat) =
            (2 * (s + 2)) • toEntryLp 1 ceMat := by
          rw [← toEntryLp_sub, ← toEntryLp_smul]
          congr 1; ext r j; simp; ring
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), norm_toEntryLp_one_ceMat]; ring
      rw [hWin, hWout, ceBlocks_periGammaMax]
      linarith [ce_chat_mul_le C_hat, four_sqrt_eight_lt_twelve]

private def ceLoss (z : EntryLpMat 1 4 2) (_ : Unit) : ℝ :=
  ∑ q : Fin 4 × Fin 2, ceVec q.1 * z q

private lemma lipschitzWith_ceLoss : LipschitzWith 1 (fun z : EntryLpMat 1 4 2 ↦ ceLoss z ()) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, PiLp.dist_eq_of_L1]
  simp only [ceLoss, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  have hce : |ceVec q.1| = 1 := by rcases q with ⟨r, _⟩; fin_cases r <;> norm_num [ceVec]
  rw [abs_mul, hce, one_mul, Real.dist_eq]

/-- Explicit compiling counterexample on `EntryLpMat 1 4 2` (`d = 4, n = 2, D = 1, eps = 0`)
with an explicit `1`-Lipschitz loss `G` refuting the unadjusted entrywise `ℓ_1` deterministic DRO
bound `∫ G(T x₀) dν ≤ ∫ G(T x₀) dμ_hat + L * (C_hat * r + 4 * D * √(n * d) * γ_max)` for **every**
constant `C_hat : ℝ`. -/
theorem exists_counterexample_dro_entryLp_one :
    ∃ (blocks : Fin 1 → PeriLNBlock 4 1 1 4) (G : EntryLpMat 1 4 2 → Unit → ℝ),
      (blocks 0).ffn.act = Real.tanh ∧
      LipschitzWith 1 (fun x ↦ G x ()) ∧
      ∀ C_hat : ℝ, ∃ (ν μ_hat : Measure (EntryLpMat 1 4 2)) (r : ℝ),
        IsProbabilityMeasure ν ∧ IsProbabilityMeasure μ_hat ∧ 0 < r ∧
        TauCeti.wassersteinEDist 1 ν μ_hat ≤ ENNReal.ofReal r ∧
        ∫ x₀, G (periLNRolloutEntryLp 1 1 0 blocks x₀) () ∂μ_hat +
            (1 : ℝ) * (C_hat * r +
              4 * (1 : ℝ) * Real.sqrt ((2 : ℕ) * (4 : ℕ)) * periGammaMax blocks) <
          ∫ x₀, G (periLNRolloutEntryLp 1 1 0 blocks x₀) () ∂ν := by
  refine ⟨ceBlocks, ceLoss, rfl, lipschitzWith_ceLoss, fun C_hat ↦ ?_⟩
  let s : ℝ := 1 / max |C_hat| 1
  have hs : 0 < s := div_pos one_pos (lt_of_lt_of_le zero_lt_one (le_max_right |C_hat| 1))
  let x₁ : EntryLpMat 1 4 2 := toEntryLp 1 ((1 * s) • ceMat)
  let x₂ : EntryLpMat 1 4 2 := toEntryLp 1 ((-1 * s) • ceMat)
  let r : ℝ := 16 * s
  have hball : TauCeti.wassersteinEDist 1 (Measure.dirac x₁) (Measure.dirac x₂) ≤
      ENNReal.ofReal r := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, dist_eq_norm]
    have hdiff : x₁ - x₂ = (2 * s) • toEntryLp 1 ceMat := by
      dsimp only [x₁, x₂]
      rw [← toEntryLp_sub, ← toEntryLp_smul]
      congr 1; ext r j; simp; ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), norm_toEntryLp_one_ceMat]
    exact le_of_eq (by congr 1; ring)
  refine ⟨Measure.dirac x₁, Measure.dirac x₂, r, inferInstance, inferInstance, by positivity,
    hball, ?_⟩
  simp only [integral_dirac, x₁, x₂, periLNRolloutEntryLp_def, ofEntryLp_toEntryLp,
    periLNRollout_ceBlocks_sign (Or.inl rfl) hs, periLNRollout_ceBlocks_sign (Or.inr rfl) hs]
  have hsum_ce : ∑ q : Fin 4 × Fin 2, ceVec q.1 * ceVec q.1 = 8 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    norm_num [ceVec, Fin.sum_univ_two]
  have hG (a : ℝ) : ceLoss (toEntryLp 1 (a • ceMat)) () = 8 * a := by
    simp only [ceLoss, toEntryLp_apply, Matrix.smul_apply, smul_eq_mul, ceMat, ofColVecs_apply]
    calc
      ∑ q : Fin 4 × Fin 2, ceVec q.1 * (a * ceVec q.1)
        = a * ∑ q : Fin 4 × Fin 2, ceVec q.1 * ceVec q.1 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 8 * a := by rw [hsum_ce]; ring
  rw [hG, hG, ceBlocks_periGammaMax]
  linarith [ce_chat_mul_le C_hat, four_sqrt_eight_lt_twelve]

end WitnessAndCounterexamples

end Papers.arxiv_2510_09904
