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

public import Papers.arxiv_2510_09904.Gradients

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Stability of Transformers under Layer Normalization: Pre-LN Explosion and Peri-LN Stability

This module formalizes the Pre-LN gradient explosion analysis and Peri-LN gradient stability
theorems from Kelvin Kan et al., *Stability of Transformers under Layer Normalization*
(`arXiv:2510.09904v2`, Section 4, Section 5, and Appendix J):

1. **Pre-LN gradient explosion**: linear scaling of Pre-LN attention and FFN sensitivities,
   weight-growth forcing from large sublayer activations on normalized inputs, `Δt`-attenuation,
   and a concrete non-degenerate Pre-LN witness whose block sensitivity exceeds any threshold.
2. **Peri-LN gradient stability**: exact scaling invariance of Peri-LN self-attention sensitivity
   under positive rescaling of `(W^h, V^h)`, unconditional invariance of Peri-LN FFN sensitivity
   under positive rescaling of `W^(2)` for any differentiable activation, joint `(W^(1), W^(2))`
   invariance for positively 1-homogeneous activations (`PosHomog₁`), and full `Δt`-scaled block
   Jacobian invariance.
3. **Full Pre-LN forward growth bounds**: extension of the Pre-LN hidden-state growth bounds from
   the simplified single-head RMSNorm rollout to the full multi-head LayerNorm and FFN Pre-LN
   Transformer rollout (`preLNBlockResidualBound`, `preLNMaxResidualBound`,
   `preLNRolloutScaled_frobenius_le_add`, `preLNRolloutScaled_frobenius_le_exp`,
   `preLNRollout_meanAbs_le_exp`).

## Main declarations

- `Papers.«arxiv-2510.09904».exists_head_norm_mul_ge_of_preLNAttn_ge`,
  `Papers.«arxiv-2510.09904».exists_ffn_weight_norm_ge_of_preLNFFN_ge`,
  `Papers.«arxiv-2510.09904».exists_preLN_sensitivity_ge`,
  `Papers.«arxiv-2510.09904».PosHomog₁`,
  `Papers.«arxiv-2510.09904».matrixTransposeJacobian_periLNAttn_scaleWV`,
  `Papers.«arxiv-2510.09904».matrixTransposeJacobian_periLNFFN_scaleW2`,
  `Papers.«arxiv-2510.09904».matrixTransposeJacobian_periLNFFN_scaleW12`,
  `Papers.«arxiv-2510.09904».matrixTransposeJacobian_periLNBlockStepScaled_scale`,
  `Papers.«arxiv-2510.09904».preLNBlockResidualBound`,
  `Papers.«arxiv-2510.09904».preLNMaxResidualBound`,
  `Papers.«arxiv-2510.09904».preLNRolloutScaled_frobenius_le_add`,
  `Papers.«arxiv-2510.09904».preLNRolloutScaled_frobenius_le_exp`,
  `Papers.«arxiv-2510.09904».preLNRollout_meanAbs_le_exp`.

## Source correspondence

- Section 4 & Appendix J (`\label{thm:gradient_explosion}`): `PreLNBlock.scaleAttnW`,
  `PreLNBlock.scaleAttnV`, `PreLNBlock.scaleFFNW2`, `frobenius_norm_preLNAttn_le`,
  `exists_head_norm_mul_ge_of_preLNAttn_ge`, `frobenius_norm_preLNFFN_le`,
  `exists_ffn_weight_norm_ge_of_preLNFFN_ge`, `exists_preLN_sensitivity_ge`.
- Section 4 & Appendix J (`\label{thm:gradient_stability}`): `PosHomog₁`, `posHomog₁_def`,
  `matrixTransposeJacobian_periLNAttn_scaleWV`, `matrixTransposeJacobian_periLNFFN_scaleW2`,
  `matrixTransposeJacobian_periLNFFN_scaleW12`,
  `matrixTransposeJacobian_periLNBlockStepScaled_scale`.
- Section 3.2 & Appendix G (`\label{thm:PreLN_expo_growth}`): `preLNBlockResidualBound`,
  `preLNMaxResidualBound`, `preLNRolloutScaled_frobenius_le_add`,
  `preLNRolloutScaled_frobenius_le_exp`, `preLNRollout_meanAbs_le_exp`.

-/

@[expose] public section

namespace Papers.arxiv_2510_09904

open scoped Matrix NNReal Matrix.Norms.Frobenius

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have hfun : Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hsq : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    simpa [sq] using Real.cosh_sq_sub_sinh_sq x
  convert hdiv using 1
  rw [hsq, inv_pow, one_div]

private lemma deriv_tanh_pos (x : ℝ) : 0 < deriv Real.tanh x := by
  rw [(hasDerivAt_tanh x).deriv]; exact sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos x))

private lemma frobenius_norm_mul_le' {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have hsq : ‖A * B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum, mul_pow, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
    calc
      ∑ i : ι, ∑ j : μ, (A * B) i j ^ 2
        ≤ ∑ i : ι, ∑ j : μ, (∑ k : κ, A i k ^ 2) * ∑ k : κ, B k j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [Matrix.mul_apply]
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ A i k) (fun k ↦ B k j)
      _ = (∑ i : ι, ∑ k : κ, A i k ^ 2) * ∑ j : μ, ∑ k : κ, B k j ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i : ι, ∑ k : κ, A i k ^ 2) * ∑ k : κ, ∑ j : μ, B k j ^ 2 := by
          congr 1; exact Finset.sum_comm
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg A) (norm_nonneg B))

/-! ### Pre-LN Gradient Explosion (`thm:gradient_explosion`, Section 4 & Appendix J) -/

section PreLNGradientExplosion

/-- Rescale `W^h ↦ c • W^h` in a Pre-LN block. -/
def PreLNBlock.scaleAttnW {d k H d_ff : ℕ} (c : ℝ)
    (blk : PreLNBlock d k H d_ff) : PreLNBlock d k H d_ff :=
  { blk with attn := blk.attn.scaleW c }

/-- Rescale `V^h ↦ c • V^h` in a Pre-LN block. -/
def PreLNBlock.scaleAttnV {d k H d_ff : ℕ} (c : ℝ)
    (blk : PreLNBlock d k H d_ff) : PreLNBlock d k H d_ff :=
  { blk with attn := blk.attn.scaleV c }

/-- Rescale `W^(2) ↦ c • W^(2)` in a Pre-LN block. -/
def PreLNBlock.scaleFFNW2 {d k H d_ff : ℕ} (c : ℝ)
    (blk : PreLNBlock d k H d_ff) : PreLNBlock d k H d_ff :=
  { blk with ffn := blk.ffn.scaleW2 c }

@[simp] theorem preLNAttn_scaleAttnW {d k H d_ff n : ℕ} (eps c : ℝ)
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ) :
    preLNAttn eps (blk.scaleAttnW c) X = c • preLNAttn eps blk X :=
  selfAttnMat_scaleW c blk.attn (layerNormAffineMat eps blk.lnAttn X)

@[simp] theorem preLNAttn_scaleAttnV {d k H d_ff n : ℕ} (eps c : ℝ)
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ) :
    preLNAttn eps (blk.scaleAttnV c) X = c • preLNAttn eps blk X :=
  selfAttnMat_scaleV c blk.attn (layerNormAffineMat eps blk.lnAttn X)

@[simp] theorem preLNFFN_scaleFFNW2 {d k H d_ff n : ℕ} (eps c : ℝ)
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ) :
    preLNFFN eps (blk.scaleFFNW2 c) X = c • preLNFFN eps blk X :=
  ffnMat_scaleW2 c blk.ffn (layerNormAffineMat eps blk.lnFFN X)

/-- Linear scaling of Pre-LN attention sensitivity under `W^h ↦ c • W^h`. -/
theorem matrixTransposeJacobian_preLNAttn_scaleAttnW {d k H d_ff n : ℕ} (hd : 0 < d)
    {eps : ℝ} (c : ℝ) (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps) :
    matrixTransposeJacobian (preLNAttn eps (blk.scaleAttnW c)) X =
      c • matrixTransposeJacobian (preLNAttn eps blk) X := by
  rw [matrixTransposeJacobian_preLNAttn hd _ X hpos, matrixTransposeJacobian_preLNAttn hd _ X hpos]
  simp only [PreLNBlock.scaleAttnW, attnColJac_smul_W]
  ext ⟨l, r⟩ ⟨j, s⟩
  simp only [Matrix.mul_apply, blockDiagMat_apply, blockMat_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Linear scaling of Pre-LN attention sensitivity under `V^h ↦ c • V^h`. -/
theorem matrixTransposeJacobian_preLNAttn_scaleAttnV {d k H d_ff n : ℕ} (hd : 0 < d)
    {eps : ℝ} (c : ℝ) (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps) :
    matrixTransposeJacobian (preLNAttn eps (blk.scaleAttnV c)) X =
      c • matrixTransposeJacobian (preLNAttn eps blk) X := by
  rw [matrixTransposeJacobian_preLNAttn hd _ X hpos, matrixTransposeJacobian_preLNAttn hd _ X hpos]
  simp only [PreLNBlock.scaleAttnV, attnColJac_smul_V]
  ext ⟨l, r⟩ ⟨j, s⟩
  simp only [Matrix.mul_apply, blockDiagMat_apply, blockMat_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Linear scaling of Pre-LN FFN sensitivity under `W^(2) ↦ c • W^(2)`. -/
theorem matrixTransposeJacobian_preLNFFN_scaleFFNW2 {d k H d_ff n : ℕ} (hd : 0 < d)
    {eps : ℝ} (c : ℝ) (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFN X) j) a)) :
    matrixTransposeJacobian (preLNFFN eps (blk.scaleFFNW2 c)) X =
      c • matrixTransposeJacobian (preLNFFN eps blk) X := by
  rw [matrixTransposeJacobian_preLNFFN hd (blk.scaleFFNW2 c) X hpos hact,
    matrixTransposeJacobian_preLNFFN hd blk X hpos hact]
  simp only [PreLNBlock.scaleFFNW2, MatrixFFN.scaleW2_W1, MatrixFFN.scaleW2_W2,
    MatrixFFN.scaleW2_act, Matrix.transpose_smul, ← blockDiagMat_smul, Matrix.mul_smul]

/-- Frobenius upper bound on Pre-LN attention activation from normalized input and weights. -/
theorem preLNAttn_frobenius_le_of_weights {d k H d_ff n : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖preLNAttn eps blk X‖ ≤
      Real.sqrt n * (Real.sqrt (n * d) *
        (vecMaxAbs blk.lnAttn.gain + vecMaxAbs blk.lnAttn.bias)) *
          ∑ h : Fin H, ‖(blk.attn.heads h).W * (blk.attn.heads h).V‖ := by
  let Z := layerNormAffineMat eps blk.lnAttn X
  have hZ : ‖Z‖ ≤ Real.sqrt (n * d) * (vecMaxAbs blk.lnAttn.gain + vecMaxAbs blk.lnAttn.bias) :=
    layerNormMat_frobenius_le heps blk.lnAttn.gain blk.lnAttn.bias
      (vecMaxAbs_apply_le _) (vecMaxAbs_apply_le _) X
  have hhead (h : Fin H) : ‖selfAttnHead (blk.attn.heads h) Z‖ ≤
      ‖(blk.attn.heads h).W * (blk.attn.heads h).V‖ * ‖Z‖ * Real.sqrt n := by
    rw [selfAttnHead_def]
    calc
      ‖(blk.attn.heads h).W * (blk.attn.heads h).V * Z * attnWeightsMat (blk.attn.heads h) Z‖
        ≤ ‖(blk.attn.heads h).W * (blk.attn.heads h).V * Z‖ *
            ‖attnWeightsMat (blk.attn.heads h) Z‖ := frobenius_norm_mul_le _ _
      _ ≤ (‖(blk.attn.heads h).W * (blk.attn.heads h).V‖ * ‖Z‖) * Real.sqrt n :=
          mul_le_mul (frobenius_norm_mul_le _ _) (attnWeightsMat_frobenius_le _ _)
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [preLNAttn_def, selfAttnMat_def]
  calc
    ‖∑ h : Fin H, selfAttnHead (blk.attn.heads h) Z‖
      ≤ ∑ h : Fin H, ‖selfAttnHead (blk.attn.heads h) Z‖ := norm_sum_le _ _
    _ ≤ ∑ h : Fin H, ‖(blk.attn.heads h).W * (blk.attn.heads h).V‖ * ‖Z‖ * Real.sqrt n :=
        Finset.sum_le_sum fun h _ ↦ hhead h
    _ = Real.sqrt n * ‖Z‖ * ∑ h : Fin H, ‖(blk.attn.heads h).W * (blk.attn.heads h).V‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    _ ≤ Real.sqrt n * (Real.sqrt (n * d) *
          (vecMaxAbs blk.lnAttn.gain + vecMaxAbs blk.lnAttn.bias)) *
          ∑ h : Fin H, ‖(blk.attn.heads h).W * (blk.attn.heads h).V‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ (Real.sqrt_nonneg n))
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Large Pre-LN attention activation forces large `‖W^h * V^h‖`. -/
theorem exists_head_norm_mul_ge_of_preLNAttn_ge {d k H d_ff n : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (hH : 0 < H) (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    {M : ℝ}
    (hact_large : Real.sqrt n * (Real.sqrt (n * d) *
      (vecMaxAbs blk.lnAttn.gain + vecMaxAbs blk.lnAttn.bias)) * (H : ℝ) * M <
      ‖preLNAttn eps blk X‖) :
    ∃ h : Fin H, M ≤ ‖(blk.attn.heads h).W * (blk.attn.heads h).V‖ := by
  let C := Real.sqrt n * (Real.sqrt (n * d) *
    (vecMaxAbs blk.lnAttn.gain + vecMaxAbs blk.lnAttn.bias))
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg n) (mul_nonneg (Real.sqrt_nonneg (n * d))
    (add_nonneg (vecMaxAbs_nonneg _) (vecMaxAbs_nonneg _)))
  by_contra hlt; push Not at hlt
  have hsum_lt : ∑ h : Fin H, ‖(blk.attn.heads h).W * (blk.attn.heads h).V‖ < (H : ℝ) * M := by
    calc
      ∑ h : Fin H, ‖(blk.attn.heads h).W * (blk.attn.heads h).V‖
        < ∑ _h : Fin H, M := Finset.sum_lt_sum (fun h _ ↦ (hlt h).le)
          ⟨⟨0, hH⟩, Finset.mem_univ _, hlt ⟨0, hH⟩⟩
      _ = (H : ℝ) * M := by simp
  have hbound : ‖preLNAttn eps blk X‖ ≤ C * ((H : ℝ) * M) :=
    (preLNAttn_frobenius_le_of_weights heps blk X).trans (mul_le_mul_of_nonneg_left hsum_lt.le hC)
  have hact_large' : C * ((H : ℝ) * M) < ‖preLNAttn eps blk X‖ := by
    simpa [C, mul_assoc] using hact_large
  linarith

/-- Frobenius upper bound on Pre-LN FFN activation under linear-growth activation
`|φ(t)| ≤ C₁ |t| + C₀`. -/
theorem preLNFFN_frobenius_le_of_linear_growth {d k H d_ff n : ℕ} {eps C₁ C₀ : ℝ}
    (heps : 0 ≤ eps) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀)
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hact_growth : ∀ t : ℝ, |blk.ffn.act t| ≤ C₁ * |t| + C₀) :
    ‖preLNFFN eps blk X‖ ≤ ‖blk.ffn.W2‖ *
      (C₁ * ‖blk.ffn.W1‖ * (Real.sqrt (n * d) *
        (vecMaxAbs blk.lnFFN.gain + vecMaxAbs blk.lnFFN.bias)) +
        Real.sqrt (n * d_ff) * C₀) := by
  let Z := layerNormAffineMat eps blk.lnFFN X
  let A : Matrix (Fin d_ff) (Fin n) ℝ := Matrix.of fun a j ↦ blk.ffn.act ((blk.ffn.W1 * Z) a j)
  have hZ : ‖Z‖ ≤ Real.sqrt (n * d) * (vecMaxAbs blk.lnFFN.gain + vecMaxAbs blk.lnFFN.bias) :=
    layerNormMat_frobenius_le heps blk.lnFFN.gain blk.lnFFN.bias
      (vecMaxAbs_apply_le _) (vecMaxAbs_apply_le _) X
  have hA : ‖A‖ ≤ C₁ * ‖blk.ffn.W1‖ * ‖Z‖ + Real.sqrt (n * d_ff) * C₀ := by
    let B : Matrix (Fin d_ff) (Fin n) ℝ := Matrix.of fun a j ↦ C₁ * |(blk.ffn.W1 * Z) a j|
    let K : Matrix (Fin d_ff) (Fin n) ℝ := Matrix.of fun _ _ ↦ C₀
    have hA_le : ‖A‖ ≤ ‖B + K‖ := by
      have hsq : ‖A‖ ^ 2 ≤ ‖B + K‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have h1 : |A a j| ≤ (B + K) a j := by
          simpa [A, B, K] using hact_growth ((blk.ffn.W1 * Z) a j)
        exact sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hB : ‖B‖ = C₁ * ‖blk.ffn.W1 * Z‖ := by
      have hsq : ‖B‖ ^ 2 = (C₁ * ‖blk.ffn.W1 * Z‖) ^ 2 := by
        rw [mul_pow, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [B, mul_pow, sq_abs]
      exact le_antisymm (le_of_sq_le_sq hsq.le (mul_nonneg hC₁ (norm_nonneg _)))
        (le_of_sq_le_sq hsq.ge (norm_nonneg _))
    have hK : ‖K‖ = Real.sqrt (n * d_ff) * C₀ := by
      have hsq : ‖K‖ ^ 2 = (Real.sqrt (n * d_ff) * C₀) ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_sq, mul_pow,
          Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d_ff))]
        simp [K, Finset.sum_const, nsmul_eq_mul]; ring
      exact le_antisymm (le_of_sq_le_sq hsq.le (mul_nonneg (Real.sqrt_nonneg _) hC₀))
        (le_of_sq_le_sq hsq.ge (norm_nonneg _))
    calc
      ‖A‖ ≤ ‖B + K‖ := hA_le
      _ ≤ ‖B‖ + ‖K‖ := norm_add_le B K
      _ = C₁ * ‖blk.ffn.W1 * Z‖ + Real.sqrt (n * d_ff) * C₀ := by rw [hB, hK]
      _ ≤ C₁ * (‖blk.ffn.W1‖ * ‖Z‖) + Real.sqrt (n * d_ff) * C₀ := by
          gcongr; exact frobenius_norm_mul_le _ _
      _ = C₁ * ‖blk.ffn.W1‖ * ‖Z‖ + Real.sqrt (n * d_ff) * C₀ := by ring
  rw [show preLNFFN eps blk X = blk.ffn.W2 * A from by rw [preLNFFN_def, ffnMat_eq_mul_act]]
  refine (frobenius_norm_mul_le blk.ffn.W2 A).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact hA.trans (by gcongr)

/-- Large Pre-LN FFN activation forces large `max ‖W^(1)‖ ‖W^(2)‖`. -/
theorem exists_ffn_weight_norm_ge_of_preLNFFN_ge {d k H d_ff n : ℕ} {eps C₁ C₀ : ℝ}
    (heps : 0 ≤ eps) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀)
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hact_growth : ∀ t : ℝ, |blk.ffn.act t| ≤ C₁ * |t| + C₀)
    {M : ℝ} (hM : 0 ≤ M)
    (hact_large : M * (C₁ * M * (Real.sqrt (n * d) *
      (vecMaxAbs blk.lnFFN.gain + vecMaxAbs blk.lnFFN.bias)) + Real.sqrt (n * d_ff) * C₀) <
      ‖preLNFFN eps blk X‖) :
    M ≤ ‖blk.ffn.W1‖ ∨ M ≤ ‖blk.ffn.W2‖ := by
  by_contra hlt; push Not at hlt
  have hB : ‖preLNFFN eps blk X‖ ≤ M * (C₁ * M * (Real.sqrt (n * d) *
      (vecMaxAbs blk.lnFFN.gain + vecMaxAbs blk.lnFFN.bias)) + Real.sqrt (n * d_ff) * C₀) := by
    refine (preLNFFN_frobenius_le_of_linear_growth heps hC₁ hC₀ blk X hact_growth).trans ?_
    have hZnn : 0 ≤ Real.sqrt (n * d) *
        (vecMaxAbs blk.lnFFN.gain + vecMaxAbs blk.lnFFN.bias) :=
      mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (vecMaxAbs_nonneg _) (vecMaxAbs_nonneg _))
    refine mul_le_mul hlt.2.le ?_ (add_nonneg (mul_nonneg (mul_nonneg hC₁ (norm_nonneg _)) hZnn)
      (mul_nonneg (Real.sqrt_nonneg _) hC₀)) hM
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlt.1.le hC₁) hZnn)
      le_rfl
  linarith

/-- Frobenius bound on Pre-LN attention sensitivity. -/
theorem frobenius_norm_preLNAttn_le {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps) :
    ‖matrixTransposeJacobian (preLNAttn eps blk) X‖ ≤
      ‖blockDiagMat (fun j ↦ layerNormJac eps blk.lnAttn.gain (colVec X j))‖ *
        ‖blockMat (fun l j ↦ attnColJac blk.attn (layerNormAffineMat eps blk.lnAttn X) l j)‖ := by
  rw [matrixTransposeJacobian_preLNAttn hd blk X hpos]; exact frobenius_norm_mul_le' _ _

/-- Frobenius bound on Pre-LN FFN sensitivity `‖∇ preLNFFN‖` (`eq:ffn_pre_activation`). -/
theorem frobenius_norm_preLNFFN_le {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFN X) j) a))
    {M_d : ℝ} (hM_d : 0 ≤ M_d)
    (hderiv_bd : ∀ j : Fin n, ∀ a : Fin d_ff,
      |deriv blk.ffn.act ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFN X) j) a)| ≤ M_d) :
    ‖matrixTransposeJacobian (preLNFFN eps blk) X‖ ≤
      ‖blockDiagMat (fun j ↦ layerNormJac eps blk.lnFFN.gain (colVec X j))‖ *
        (Real.sqrt n * ‖blk.ffn.W1‖) * (Real.sqrt (n * d_ff) * M_d) *
        (Real.sqrt n * ‖blk.ffn.W2‖) := by
  rw [matrixTransposeJacobian_preLNFFN hd blk X hpos hact]
  let LN := blockDiagMat (fun j ↦ layerNormJac eps blk.lnFFN.gain (colVec X j))
  let B1 := blockDiagMat (fun _ : Fin n ↦ blk.ffn.W1ᵀ)
  let BD := blockDiagMat (fun j : Fin n ↦ Matrix.diagonal fun a : Fin d_ff ↦
    deriv blk.ffn.act ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFN X) j) a))
  let B2 := blockDiagMat (fun _ : Fin n ↦ blk.ffn.W2ᵀ)
  have hB1 : ‖B1‖ = Real.sqrt n * ‖blk.ffn.W1‖ := by
    rw [frobenius_norm_blockDiagMat_const, Matrix.frobenius_norm_transpose]
  have hB2 : ‖B2‖ = Real.sqrt n * ‖blk.ffn.W2‖ := by
    rw [frobenius_norm_blockDiagMat_const, Matrix.frobenius_norm_transpose]
  have hBD : ‖BD‖ ≤ Real.sqrt (n * d_ff) * M_d := by
    have hsq : ‖BD‖ ^ 2 ≤ (Real.sqrt (n * d_ff) * M_d) ^ 2 := by
      rw [frobenius_norm_sq_blockDiagMat]
      calc
        ∑ j : Fin n, ‖Matrix.diagonal fun a : Fin d_ff ↦
            deriv blk.ffn.act ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFN X) j) a)‖ ^ 2
          = ∑ j : Fin n, ∑ a : Fin d_ff,
              (deriv blk.ffn.act
                ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFN X) j) a)) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [frobenius_norm_sq_eq_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm])
                (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp
        _ ≤ ∑ _j : Fin n, ∑ _a : Fin d_ff, M_d ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun a _ ↦
                sq_le_sq' (abs_le.mp (hderiv_bd j a)).1 (abs_le.mp (hderiv_bd j a)).2
        _ = (Real.sqrt (n * d_ff) * M_d) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d_ff))]
              simp [Finset.sum_const, nsmul_eq_mul]; ring
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hM_d)
  have h12 : ‖LN * B1‖ ≤ ‖LN‖ * (Real.sqrt n * ‖blk.ffn.W1‖) :=
    (frobenius_norm_mul_le' LN B1).trans (by rw [hB1])
  have h123 : ‖LN * B1 * BD‖ ≤ ‖LN‖ * (Real.sqrt n * ‖blk.ffn.W1‖) * (Real.sqrt (n * d_ff) * M_d) :=
    (frobenius_norm_mul_le' (LN * B1) BD).trans
      (mul_le_mul h12 hBD (norm_nonneg _) (mul_nonneg (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))))
  exact (frobenius_norm_mul_le' (LN * B1 * BD) B2).trans
    (mul_le_mul h123 hB2.le (norm_nonneg _) (mul_nonneg (mul_nonneg (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) hM_d)))

/-- `Δt`-attenuation bound: scaling residual steps by `dt` scales `‖J_scaled - 1‖` by `|dt|`
(Section 5). -/
theorem frobenius_norm_preLNBlockStepScaled_sub_one_le {d k H d_ff n : ℕ} (hd : 0 < d)
    {dt eps : ℝ} (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposX : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hposU : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (X + dt • preLNAttn eps blk X) j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ
          colVec (layerNormAffineMat eps blk.lnFFN (X + dt • preLNAttn eps blk X)) j) a)) :
    let J_attn := matrixTransposeJacobian (preLNAttn eps blk) X
    let J_ffn := matrixTransposeJacobian (preLNFFN eps blk) (X + dt • preLNAttn eps blk X)
    ‖matrixTransposeJacobian (preLNBlockStepScaled dt eps blk) X - 1‖ ≤
      |dt| * (‖J_attn‖ + ‖J_ffn‖ + |dt| * ‖J_attn‖ * ‖J_ffn‖) := by
  intro J_attn J_ffn
  rw [matrixTransposeJacobian_preLNBlockStepScaled hd blk X hposX hposU hact]
  have hrew : (1 + dt • J_attn) * (1 + dt • J_ffn) - 1 =
      dt • J_attn + dt • J_ffn + (dt * dt) • (J_attn * J_ffn) := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    abel
  rw [hrew]
  have h1 : ‖dt • J_attn‖ = |dt| * ‖J_attn‖ := by simp [norm_smul, Real.norm_eq_abs]
  have h2 : ‖dt • J_ffn‖ = |dt| * ‖J_ffn‖ := by simp [norm_smul, Real.norm_eq_abs]
  have h3 : ‖(dt * dt) • (J_attn * J_ffn)‖ ≤ |dt| * (|dt| * ‖J_attn‖ * ‖J_ffn‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc
      |dt| * |dt| * ‖J_attn * J_ffn‖
        ≤ |dt| * |dt| * (‖J_attn‖ * ‖J_ffn‖) :=
          mul_le_mul_of_nonneg_left (frobenius_norm_mul_le' J_attn J_ffn)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = |dt| * (|dt| * ‖J_attn‖ * ‖J_ffn‖) := by ring
  calc
    ‖dt • J_attn + dt • J_ffn + (dt * dt) • (J_attn * J_ffn)‖
      ≤ ‖dt • J_attn + dt • J_ffn‖ + ‖(dt * dt) • (J_attn * J_ffn)‖ := norm_add_le _ _
    _ ≤ ‖dt • J_attn‖ + ‖dt • J_ffn‖ + ‖(dt * dt) • (J_attn * J_ffn)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ |dt| * ‖J_attn‖ + |dt| * ‖J_ffn‖ + |dt| * (|dt| * ‖J_attn‖ * ‖J_ffn‖) := by
        rw [h1, h2]; exact add_le_add le_rfl h3
    _ = |dt| * (‖J_attn‖ + ‖J_ffn‖ + |dt| * ‖J_attn‖ * ‖J_ffn‖) := by ring

/-- Non-degenerate Pre-LN explosion witness (`thm:gradient_explosion`): for any threshold
`B : ℝ`, there exist non-degenerate Pre-LN parameters `blk` (`Q, K, V, W, W1, W2 ≠ 0`,
`act = Real.tanh`, `γ, β ≠ 0`) and nonconstant `X : Matrix (Fin 2) (Fin 2) ℝ` such that
`B ≤ ‖matrixTransposeJacobian (preLNBlockStep 1 blk) X‖`. -/
theorem exists_preLN_sensitivity_ge (B : ℝ) :
    ∃ (blk : PreLNBlock 2 1 1 2) (X : Matrix (Fin 2) (Fin 2) ℝ),
      blk.ffn.act = Real.tanh ∧ blk.ffn.W1 ≠ 0 ∧ blk.ffn.W2 ≠ 0 ∧
      (∀ h : Fin 1, (blk.attn.heads h).Q ≠ 0 ∧ (blk.attn.heads h).K ≠ 0 ∧
        (blk.attn.heads h).V ≠ 0 ∧ (blk.attn.heads h).W ≠ 0) ∧
      B ≤ ‖matrixTransposeJacobian (preLNBlockStep 1 blk) X‖ := by
  let X0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![2, 2]]
  let γ1 : Fin 2 → ℝ := fun _ ↦ 1
  let β1 : Fin 2 → ℝ := fun r ↦ (r : ℝ) + 1
  let Q0 : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let K0 : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let V0 : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let W0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let W1_0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 1]]
  let W2_0 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let blkBase : PreLNBlock 2 1 1 2 :=
    { lnAttn := ⟨γ1, β1⟩
      attn := ⟨fun _ ↦ ⟨Q0, K0, V0, W0⟩⟩
      lnFFN := ⟨γ1, fun _ ↦ 0⟩
      ffn := ⟨W1_0, W2_0, Real.tanh⟩ }
  have hposX : ∀ j : Fin 2, 0 < NeuralNetwork.coordVar (colVec X0 j) + 1 := fun j ↦
    NeuralNetwork.coordVar_add_pos (colVec X0 j) zero_lt_one
  let M_base := matrixTransposeJacobian (preLNAttn 1 blkBase) X0
  let δ : ℝ := 1 / (2 * (‖M_base‖ + 1))
  have hδ_pos : 0 < δ := by positivity
  let blk0 : PreLNBlock 2 1 1 2 := blkBase.scaleAttnW δ
  let U0 := preLNBlockMid 1 blk0 X0
  have hposU : ∀ j : Fin 2, 0 < NeuralNetwork.coordVar (colVec U0 j) + 1 := fun j ↦
    NeuralNetwork.coordVar_add_pos (colVec U0 j) zero_lt_one
  have hact0 : ∀ j : Fin 2, ∀ a : Fin 2,
      DifferentiableAt ℝ blk0.ffn.act
        ((blk0.ffn.W1 *ᵥ colVec (layerNormAffineMat 1 blk0.lnFFN U0) j) a) :=
    fun _ _ ↦ (hasDerivAt_tanh _).differentiableAt
  let A := 1 + matrixTransposeJacobian (preLNAttn 1 blk0) X0
  let F0 := matrixTransposeJacobian (preLNFFN 1 blk0) U0
  have hM_norm : ‖matrixTransposeJacobian (preLNAttn 1 blk0) X0‖ ≤ 1 / 2 := by
    rw [matrixTransposeJacobian_preLNAttn_scaleAttnW (by norm_num) δ blkBase X0 hposX,
      norm_smul, Real.norm_of_nonneg hδ_pos.le]
    calc
      δ * ‖M_base‖ = ‖M_base‖ / (2 * (‖M_base‖ + 1)) := by dsimp [δ]; ring
      _ ≤ (‖M_base‖ + 1) / (2 * (‖M_base‖ + 1)) :=
          div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = 1 / 2 := by field_simp [show ‖M_base‖ + 1 ≠ 0 by positivity]
  have hF0_entry : 0 < F0 (0, 0) (0, 0) := by
    dsimp [F0]
    rw [matrixTransposeJacobian_preLNFFN (by norm_num) blk0 U0 hposU hact0]
    have hdiag_mul : ∀ (A0 B0 C0 D0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
        (blockDiagMat A0 * blockDiagMat B0 * blockDiagMat C0 * blockDiagMat D0) (0, 0) (0, 0) =
          (A0 0 * B0 0 * C0 0 * D0 0) 0 0 := by
      intro A0 B0 C0 D0; simp only [blockDiagMat_mul, blockDiagMat_apply, ite_true]
    rw [hdiag_mul]
    set u : Fin 2 → ℝ := colVec U0 0
    set μ : ℝ := NeuralNetwork.coordMean u
    set σ : ℝ := Real.sqrt (NeuralNetwork.coordVar u + 1)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (NeuralNetwork.coordVar_add_pos u zero_lt_one)
    have hmean : u 0 - μ = -(u 1 - μ) := by
      have hz : ∑ i : Fin 2, (u i - μ) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        dsimp [μ]; rw [NeuralNetwork.coordMean_def]; norm_num; ring
      rw [Fin.sum_univ_two] at hz; linarith
    have hvar : NeuralNetwork.coordVar u = (u 0 - μ) ^ 2 := by
      rw [NeuralNetwork.coordVar_def, Fin.sum_univ_two]
      change ((u 0 - μ) ^ 2 + (u 1 - μ) ^ 2) / 2 = (u 0 - μ) ^ 2
      rw [show u 1 - μ = -(u 0 - μ) by linarith]; ring
    have hσ_sq : σ ^ 2 = (u 0 - μ) ^ 2 + 1 := by
      rw [← hvar]; exact Real.sq_sqrt (NeuralNetwork.coordVar_add_pos u zero_lt_one).le
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hln00 : layerNormJac 1 γ1 u 0 0 = 1 / (2 * σ ^ 3) := by
      have hμ_eq : NeuralNetwork.coordMean u = μ := rfl
      have hσ_eq : Real.sqrt (NeuralNetwork.coordVar u + 1) = σ := rfl
      simp only [layerNormJac_apply, γ1, ite_true, mul_one, one_mul, Nat.cast_ofNat,
        hμ_eq, hσ_eq]
      have hsq' : (u 0 - μ) * (u 0 - μ) = σ ^ 2 - 1 := by linarith [hσ_sq]
      rw [hsq']; field_simp [hσ_pos.ne']; ring
    have hln01 : layerNormJac 1 γ1 u 0 1 = -(1 / (2 * σ ^ 3)) := by
      have hμ_eq : NeuralNetwork.coordMean u = μ := rfl
      have hσ_eq : Real.sqrt (NeuralNetwork.coordVar u + 1) = σ := rfl
      simp only [layerNormJac_apply, γ1, h01, ite_false, mul_zero, zero_sub, mul_one,
        one_mul, Nat.cast_ofNat, hμ_eq, hσ_eq]
      have hprod : (u 0 - μ) * (u 1 - μ) = -(σ ^ 2 - 1) := by
        have : u 1 - μ = -(u 0 - μ) := by linarith [hmean]
        rw [this]; linarith [hσ_sq]
      rw [hprod]; field_simp [hσ_pos.ne']; ring
    let z0 := (blk0.ffn.W1 *ᵥ colVec (layerNormAffineMat 1 blk0.lnFFN U0) 0) 0
    have hd0_pos : 0 < deriv blk0.ffn.act z0 := deriv_tanh_pos z0
    have hgain : blk0.lnFFN.gain = γ1 := rfl
    have hmat_val :
        (layerNormJac 1 blk0.lnFFN.gain u * blk0.ffn.W1ᵀ *
            (Matrix.diagonal fun a ↦
              deriv blk0.ffn.act
                ((blk0.ffn.W1 *ᵥ colVec (layerNormAffineMat 1 blk0.lnFFN U0) 0) a)) *
            blk0.ffn.W2ᵀ) 0 0 =
          2 * (1 / (2 * σ ^ 3)) * deriv blk0.ffn.act z0 := by
      rw [hgain]
      have hln : layerNormAffineMat 1 blk0.lnFFN U0 = layerNormAffineMat 1 blkBase.lnFFN U0 := rfl
      have hW1 : blk0.ffn.W1 = W1_0 := rfl
      have hW2 : blk0.ffn.W2 = W2_0 := rfl
      have hact_eq : blk0.ffn.act = Real.tanh := rfl
      rw [hW1, hW2, hln, hact_eq]
      have hW100 : W1_0 0 0 = 1 := rfl
      have hW101 : W1_0 0 1 = -1 := rfl
      have hW110 : W1_0 1 0 = 0 := rfl
      have hW111 : W1_0 1 1 = 1 := rfl
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.diagonal_apply, W2_0, Matrix.one_apply, ite_true, ite_false, h01, h10,
        hln00, hln01, hW100, hW101, hW110, hW111]
      have hz0_eq : z0 = (W1_0 *ᵥ colVec (layerNormAffineMat 1 blkBase.lnFFN U0) 0) 0 := rfl
      rw [← hz0_eq]
      ring
    rw [hmat_val]
    exact mul_pos (mul_pos zero_lt_two (div_pos one_pos (mul_pos zero_lt_two (pow_pos hσ_pos 3))))
      hd0_pos
  have hF0_pos : 0 < ‖F0‖ := by
    have habs : |F0 (0, 0) (0, 0)| ≤ ‖F0‖ :=
      (Real.norm_eq_abs _).symm ▸ Matrix.norm_apply_le_frobenius_norm F0 (0, 0) (0, 0)
    linarith [abs_pos.mpr hF0_entry.ne']
  have hAF0_pos : 0 < ‖A * F0‖ := by
    let M := matrixTransposeJacobian (preLNAttn 1 blk0) X0
    have hF0_eq : F0 = A * F0 - M * F0 := by
      dsimp [A, M]; rw [add_mul, one_mul, add_sub_cancel_right]
    have hle : ‖F0‖ ≤ ‖A * F0‖ + (1 / 2) * ‖F0‖ := by
      calc
        ‖F0‖ = ‖A * F0 - M * F0‖ := by rw [← hF0_eq]
        _ ≤ ‖A * F0‖ + ‖M * F0‖ := norm_sub_le _ _
        _ ≤ ‖A * F0‖ + ‖M‖ * ‖F0‖ := add_le_add le_rfl (frobenius_norm_mul_le' M F0)
        _ ≤ ‖A * F0‖ + (1 / 2) * ‖F0‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hM_norm (norm_nonneg F0))
    linarith
  let c : ℝ := (max B 0 + ‖A‖ + 1) / ‖A * F0‖
  have hc_pos : 0 < c := div_pos (by positivity) hAF0_pos
  let blk := blk0.scaleFFNW2 c
  refine ⟨blk, X0, rfl, ?_, ?_, ?_, ?_⟩
  · intro h0; have := congrFun (congrFun h0 0) 0
    simp [blk, blk0, blkBase, PreLNBlock.scaleFFNW2, PreLNBlock.scaleAttnW, W1_0]
      at this
  · intro h0; have := congrFun (congrFun h0 0) 0
    simp [blk, blk0, blkBase, PreLNBlock.scaleFFNW2, PreLNBlock.scaleAttnW, W2_0,
      hc_pos.ne'] at this
  · intro h; refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0; have := congrFun (congrFun h0 0) 0
      simp [blk, blk0, blkBase, PreLNBlock.scaleFFNW2, PreLNBlock.scaleAttnW, Q0]
        at this
    · intro h0; have := congrFun (congrFun h0 0) 0
      simp [blk, blk0, blkBase, PreLNBlock.scaleFFNW2, PreLNBlock.scaleAttnW, K0]
        at this
    · intro h0; have := congrFun (congrFun h0 0) 0
      simp [blk, blk0, blkBase, PreLNBlock.scaleFFNW2, PreLNBlock.scaleAttnW, V0]
        at this
    · intro h0; have := congrFun (congrFun h0 0) 0
      simp [blk, blk0, blkBase, PreLNBlock.scaleFFNW2, PreLNBlock.scaleAttnW, W0,
        hδ_pos.ne'] at this
  · have hstep_eq : matrixTransposeJacobian (preLNBlockStep 1 blk) X0 = A + c • (A * F0) := by
      have hmid_eq : preLNBlockMid 1 blk X0 = U0 := rfl
      rw [matrixTransposeJacobian_preLNBlockStep (by norm_num) blk X0 hposX hposU hact0, hmid_eq]
      change A * (1 + matrixTransposeJacobian (preLNFFN 1 (blk0.scaleFFNW2 c)) U0) =
        A + c • (A * F0)
      rw [matrixTransposeJacobian_preLNFFN_scaleFFNW2 (by norm_num) c blk0 U0 hposU hact0]
      change A * (1 + c • F0) = A + c • (A * F0)
      rw [mul_add, mul_one, Matrix.mul_smul]
    rw [hstep_eq]
    have htri : ‖c • (A * F0)‖ ≤ ‖A + c • (A * F0)‖ + ‖A‖ := by
      calc
        ‖c • (A * F0)‖ = ‖(A + c • (A * F0)) - A‖ := by simp
        _ ≤ ‖A + c • (A * F0)‖ + ‖A‖ := norm_sub_le _ _
    have hc_norm : ‖c • (A * F0)‖ = max B 0 + ‖A‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]; dsimp [c]; field_simp [hAF0_pos.ne']
    linarith [le_max_left B 0]

end PreLNGradientExplosion

/-! ### Peri-LN Gradient Stability (`thm:gradient_stability`, Section 4 & Appendix J) -/

section PeriLNGradientStability

/-- Positive 1-homogeneity of an activation function `φ : ℝ → ℝ`. -/
def PosHomog₁ (φ : ℝ → ℝ) : Prop := ∀ {c : ℝ}, 0 < c → ∀ t : ℝ, φ (c * t) = c * φ t

lemma posHomog₁_def (φ : ℝ → ℝ) :
    PosHomog₁ φ ↔ ∀ {c : ℝ}, 0 < c → ∀ t : ℝ, φ (c * t) = c * φ t := Iff.rfl

theorem posHomog₁_relu : PosHomog₁ (fun t : ℝ ↦ max t 0) := fun hc t ↦ by
  rw [mul_max_of_nonneg _ _ hc.le, mul_zero]

theorem posHomog₁_id : PosHomog₁ id := fun _ _ ↦ rfl

theorem deriv_posHomog₁_smul {φ : ℝ → ℝ} (hφ : PosHomog₁ φ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    deriv φ (c * t) = deriv φ t := by
  have hfun1 : (fun u : ℝ ↦ φ (c * u)) = fun u ↦ c * φ u := funext fun u ↦ hφ hc u
  have hfun2 : (fun u : ℝ ↦ φ u) = fun u ↦ c * φ (c⁻¹ * u) := by
    ext u; rw [← hφ hc, mul_inv_cancel_left₀ hc.ne']
  by_cases hd : DifferentiableAt ℝ φ t
  · have hL : HasDerivAt (fun u : ℝ ↦ c * φ u) (c * deriv φ t) t := hd.hasDerivAt.const_mul c
    have hd_c : DifferentiableAt ℝ φ (c * t) := by
      change DifferentiableAt ℝ (fun u : ℝ ↦ φ u) (c * t)
      rw [hfun2]
      have hcinv : DifferentiableAt ℝ (fun y : ℝ ↦ c⁻¹ * y) (c * t) :=
        differentiableAt_id.const_mul c⁻¹
      have hφ' : DifferentiableAt ℝ φ ((fun y : ℝ ↦ c⁻¹ * y) (c * t)) := by
        simpa [inv_mul_cancel_left₀ hc.ne'] using hd
      exact (DifferentiableAt.comp (c * t) hφ' hcinv).const_mul c
    have hR : HasDerivAt (fun u : ℝ ↦ φ (c * u)) (deriv φ (c * t) * c) t :=
      hd_c.hasDerivAt.comp t (by simpa using (hasDerivAt_id t).const_mul c)
    rw [hfun1] at hR
    exact (mul_right_cancel₀ hc.ne' (by linarith [hL.unique hR])).symm
  · have hnd_c : ¬DifferentiableAt ℝ φ (c * t) := by
      intro hd_c
      have hcomp : DifferentiableAt ℝ (fun u : ℝ ↦ c⁻¹ * φ (c * u)) t :=
        (hd_c.comp t (differentiableAt_id.const_mul c)).const_mul c⁻¹
      have hsame : (fun u : ℝ ↦ c⁻¹ * φ (c * u)) = φ := by
        ext u; rw [hφ hc u, inv_mul_cancel_left₀ hc.ne']
      rw [hsame] at hcomp; exact hd hcomp
    rw [deriv_zero_of_not_differentiableAt hnd_c, deriv_zero_of_not_differentiableAt hd]

/-- Rescale attention output and value weights in a Peri-LN block. -/
def PeriLNBlock.scaleAttnWV {d k H d_ff : ℕ} (c₁ c₂ : ℝ)
    (blk : PeriLNBlock d k H d_ff) : PeriLNBlock d k H d_ff :=
  { blk with attn := blk.attn.scaleWV c₁ c₂ }

/-- Rescale `W^(1)` in a Peri-LN block. -/
def PeriLNBlock.scaleFFNW1 {d k H d_ff : ℕ} (c : ℝ)
    (blk : PeriLNBlock d k H d_ff) : PeriLNBlock d k H d_ff :=
  { blk with ffn := blk.ffn.scaleW1 c }

/-- Rescale `W^(2)` in a Peri-LN block. -/
def PeriLNBlock.scaleFFNW2 {d k H d_ff : ℕ} (c : ℝ)
    (blk : PeriLNBlock d k H d_ff) : PeriLNBlock d k H d_ff :=
  { blk with ffn := blk.ffn.scaleW2 c }

/-- Rescale both `W^(1)` and `W^(2)` in a Peri-LN block. -/
def PeriLNBlock.scaleFFNW12 {d k H d_ff : ℕ} (c₁ c₂ : ℝ)
    (blk : PeriLNBlock d k H d_ff) : PeriLNBlock d k H d_ff :=
  { blk with ffn := (blk.ffn.scaleW1 c₁).scaleW2 c₂ }

@[simp] lemma PeriLNBlock.scaleFFNW12_lnAttnIn {d k H d_ff : ℕ} (c₁ c₂ : ℝ)
    (blk : PeriLNBlock d k H d_ff) : (blk.scaleFFNW12 c₁ c₂).lnAttnIn = blk.lnAttnIn := rfl

@[simp] lemma PeriLNBlock.scaleFFNW12_lnAttnOut {d k H d_ff : ℕ} (c₁ c₂ : ℝ)
    (blk : PeriLNBlock d k H d_ff) : (blk.scaleFFNW12 c₁ c₂).lnAttnOut = blk.lnAttnOut := rfl

@[simp] lemma PeriLNBlock.scaleFFNW12_attn {d k H d_ff : ℕ} (c₁ c₂ : ℝ)
    (blk : PeriLNBlock d k H d_ff) : (blk.scaleFFNW12 c₁ c₂).attn = blk.attn := rfl

@[simp] lemma PeriLNBlock.scaleFFNW12_lnFFNIn {d k H d_ff : ℕ} (c₁ c₂ : ℝ)
    (blk : PeriLNBlock d k H d_ff) : (blk.scaleFFNW12 c₁ c₂).lnFFNIn = blk.lnFFNIn := rfl

@[simp] lemma PeriLNBlock.scaleFFNW12_lnFFNOut {d k H d_ff : ℕ} (c₁ c₂ : ℝ)
    (blk : PeriLNBlock d k H d_ff) : (blk.scaleFFNW12 c₁ c₂).lnFFNOut = blk.lnFFNOut := rfl

@[simp] lemma PeriLNBlock.scaleFFNW12_ffn {d k H d_ff : ℕ} (c₁ c₂ : ℝ)
    (blk : PeriLNBlock d k H d_ff) :
    (blk.scaleFFNW12 c₁ c₂).ffn = (blk.ffn.scaleW1 c₁).scaleW2 c₂ := rfl

private lemma ffnMat_scaleW12 {d d_ff n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (ffn : MatrixFFN d d_ff) (hhom : PosHomog₁ ffn.act) (Y : Matrix (Fin d) (Fin n) ℝ) :
    ffnMat ((ffn.scaleW1 c₁).scaleW2 c₂) Y = (c₁ * c₂) • ffnMat ffn Y := by
  ext r j
  simp only [ffnMat_apply, ffnVec_apply, MatrixFFN.scaleW2_W1, MatrixFFN.scaleW2_W2,
    MatrixFFN.scaleW2_act, MatrixFFN.scaleW1_W1, MatrixFFN.scaleW1_act, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  have hact : (fun a ↦ ffn.act (c₁ * (ffn.W1 *ᵥ colVec Y j) a)) =
      c₁ • (fun a ↦ ffn.act ((ffn.W1 *ᵥ colVec Y j) a)) := by
    ext a; simp [hhom hc₁]
  change c₂ * (ffn.W2 *ᵥ (fun a ↦ ffn.act (c₁ * (ffn.W1 *ᵥ colVec Y j) a))) r =
    (c₁ * c₂) * (ffn.W2 *ᵥ (fun a ↦ ffn.act ((ffn.W1 *ᵥ colVec Y j) a))) r
  rw [hact, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma diffAt_act_scaleW1 {d d_ff : ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (ffn : MatrixFFN d d_ff) (hhom : PosHomog₁ ffn.act) (x : Fin d → ℝ)
    (hact : ∀ a : Fin d_ff, DifferentiableAt ℝ ffn.act ((ffn.W1 *ᵥ x) a)) :
    ∀ a : Fin d_ff, DifferentiableAt ℝ ffn.act (((c₁ • ffn.W1) *ᵥ x) a) := by
  intro a
  have hfun : (fun t : ℝ ↦ ffn.act t) = fun t ↦ c₁ * ffn.act (c₁⁻¹ * t) := by
    ext t; rw [← hhom hc₁, mul_inv_cancel_left₀ hc₁.ne']
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  change DifferentiableAt ℝ (fun t : ℝ ↦ ffn.act t) (c₁ * (ffn.W1 *ᵥ x) a)
  rw [hfun]
  have hc : DifferentiableAt ℝ (fun y : ℝ ↦ c₁⁻¹ * y) (c₁ * (ffn.W1 *ᵥ x) a) :=
    differentiableAt_id.const_mul c₁⁻¹
  have hact' : DifferentiableAt ℝ ffn.act ((fun y : ℝ ↦ c₁⁻¹ * y) (c₁ * (ffn.W1 *ᵥ x) a)) := by
    simpa [inv_mul_cancel_left₀ hc₁.ne'] using hact a
  exact (DifferentiableAt.comp (c₁ * (ffn.W1 *ᵥ x) a) hact' hc).const_mul c₁

theorem matrixTransposeJacobian_periLNAttn_scaleWV {d k H d_ff n : ℕ} (hd : 0 < d)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposIn : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j))
    (hposOut : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (selfAttnMat blk.attn (layerNormAffineMat 0 blk.lnAttnIn X)) j)) :
    matrixTransposeJacobian (periLNAttn 0 (blk.scaleAttnWV c₁ c₂)) X =
      matrixTransposeJacobian (periLNAttn 0 blk) X := by
  have hc : 0 < c₁ * c₂ := mul_pos hc₁ hc₂
  let Z := selfAttnMat blk.attn (layerNormAffineMat 0 blk.lnAttnIn X)
  have hZ_scale : selfAttnMat (blk.scaleAttnWV c₁ c₂).attn (layerNormAffineMat 0 blk.lnAttnIn X) =
      (c₁ * c₂) • Z := selfAttnMat_scaleWV c₁ c₂ blk.attn _
  have hposOut' : ∀ j : Fin n, 0 < NeuralNetwork.coordVar
      (colVec (selfAttnMat (blk.scaleAttnWV c₁ c₂).attn
        (layerNormAffineMat 0 blk.lnAttnIn X)) j) + 0 := by
    intro j; rw [add_zero, hZ_scale, colVec_smul, coordVar_smul]
    exact mul_pos (sq_pos_of_pos hc) (hposOut j)
  have hposIn0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + 0 := fun j ↦ by
    simpa using hposIn j
  have hposOut0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec Z j) + 0 := fun j ↦ by
    simpa [Z] using hposOut j
  rw [matrixTransposeJacobian_periLNAttn hd (blk.scaleAttnWV c₁ c₂) X hposIn0 hposOut',
    matrixTransposeJacobian_periLNAttn hd blk X hposIn0 hposOut0]
  dsimp only [PeriLNBlock.scaleAttnWV]
  have hcol : ∀ j : Fin n,
      layerNormJac 0 blk.lnAttnOut.gain
          (colVec (selfAttnMat (blk.attn.scaleWV c₁ c₂) (layerNormAffineMat 0 blk.lnAttnIn X)) j) =
        (c₁ * c₂)⁻¹ • layerNormJac 0 blk.lnAttnOut.gain (colVec Z j) := by
    intro j
    have hzs : selfAttnMat (blk.attn.scaleWV c₁ c₂) (layerNormAffineMat 0 blk.lnAttnIn X) =
        (c₁ * c₂) • Z :=
      selfAttnMat_scaleWV c₁ c₂ blk.attn _
    rw [hzs, colVec_smul]; exact layerNormJac_zero_smul hd hc _ _ (hposOut j)
  simp_rw [hcol, attnColJac_smul_WV, ← blockDiagMat_smul]
  have hM : blockMat
        (fun l j ↦ (c₁ * c₂) • attnColJac blk.attn (layerNormAffineMat 0 blk.lnAttnIn X) l j) =
      (c₁ * c₂) • blockMat
        (fun l j ↦ attnColJac blk.attn (layerNormAffineMat 0 blk.lnAttnIn X) l j) := rfl
  simp only [hM, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rfl

theorem matrixTransposeJacobian_periLNBlockMid_scaleWV {d k H d_ff n : ℕ} (hd : 0 < d)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposIn : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j))
    (hposOut : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (selfAttnMat blk.attn (layerNormAffineMat 0 blk.lnAttnIn X)) j)) :
    matrixTransposeJacobian (periLNBlockMid 0 (blk.scaleAttnWV c₁ c₂)) X =
      matrixTransposeJacobian (periLNBlockMid 0 blk) X := by
  have hc : 0 < c₁ * c₂ := mul_pos hc₁ hc₂
  have hZ_scale : selfAttnMat (blk.scaleAttnWV c₁ c₂).attn (layerNormAffineMat 0 blk.lnAttnIn X) =
      (c₁ * c₂) • selfAttnMat blk.attn (layerNormAffineMat 0 blk.lnAttnIn X) :=
    selfAttnMat_scaleWV c₁ c₂ blk.attn _
  have hposOut' : ∀ j : Fin n, 0 < NeuralNetwork.coordVar
      (colVec (selfAttnMat (blk.scaleAttnWV c₁ c₂).attn
        (layerNormAffineMat 0 blk.lnAttnIn X)) j) + 0 := by
    intro j; rw [add_zero, hZ_scale, colVec_smul, coordVar_smul]
    exact mul_pos (sq_pos_of_pos hc) (hposOut j)
  have hposIn0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + 0 := fun j ↦ by
    simpa using hposIn j
  have hposOut0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar
      (colVec (selfAttnMat blk.attn (layerNormAffineMat 0 blk.lnAttnIn X)) j) + 0 := fun j ↦ by
    simpa using hposOut j
  rw [matrixTransposeJacobian_periLNBlockMid hd _ X hposIn0 hposOut',
    matrixTransposeJacobian_periLNBlockMid hd _ X hposIn0 hposOut0,
    matrixTransposeJacobian_periLNAttn_scaleWV hd hc₁ hc₂ blk X hposIn hposOut]

/-- Unconditional Peri-LN FFN sensitivity invariance under `W^(2) ↦ c₂ • W^(2)` (`c₂ > 0`)
for any differentiable activation. -/
theorem matrixTransposeJacobian_periLNFFN_scaleW2 {d k H d_ff n : ℕ} (hd : 0 < d)
    {c₂ : ℝ} (hc₂ : 0 < c₂) (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposIn : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j))
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat 0 blk.lnFFNIn X) j) a))
    (hposOut : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (ffnMat blk.ffn (layerNormAffineMat 0 blk.lnFFNIn X)) j)) :
    matrixTransposeJacobian (periLNFFN 0 (blk.scaleFFNW2 c₂)) X =
      matrixTransposeJacobian (periLNFFN 0 blk) X := by
  let Z := ffnMat blk.ffn (layerNormAffineMat 0 blk.lnFFNIn X)
  have hZ_scale : ffnMat (blk.scaleFFNW2 c₂).ffn (layerNormAffineMat 0 blk.lnFFNIn X) = c₂ • Z :=
    ffnMat_scaleW2 c₂ blk.ffn _
  have hposOut' : ∀ j : Fin n, 0 < NeuralNetwork.coordVar
      (colVec (ffnMat (blk.scaleFFNW2 c₂).ffn (layerNormAffineMat 0 blk.lnFFNIn X)) j) + 0 := by
    intro j; rw [add_zero, hZ_scale, colVec_smul, coordVar_smul]
    exact mul_pos (sq_pos_of_pos hc₂) (hposOut j)
  have hposIn0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + 0 := fun j ↦ by
    simpa using hposIn j
  have hposOut0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec Z j) + 0 := fun j ↦ by
    simpa [Z] using hposOut j
  rw [matrixTransposeJacobian_periLNFFN hd (blk.scaleFFNW2 c₂) X hposIn0 hact hposOut',
    matrixTransposeJacobian_periLNFFN hd blk X hposIn0 hact hposOut0]
  dsimp only [PeriLNBlock.scaleFFNW2]
  simp only [MatrixFFN.scaleW2_W1, MatrixFFN.scaleW2_W2, MatrixFFN.scaleW2_act]
  have hcol : ∀ j : Fin n,
      layerNormJac 0 blk.lnFFNOut.gain
          (colVec (ffnMat (blk.ffn.scaleW2 c₂) (layerNormAffineMat 0 blk.lnFFNIn X)) j) =
        c₂⁻¹ • layerNormJac 0 blk.lnFFNOut.gain (colVec Z j) := by
    intro j
    rw [ffnMat_scaleW2, colVec_smul]; exact layerNormJac_zero_smul hd hc₂ _ _ (hposOut j)
  simp_rw [hcol, Matrix.transpose_smul, ← blockDiagMat_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, inv_mul_cancel₀ hc₂.ne', one_smul]
  rfl

/-- Joint `(W^(1), W^(2))` rescaling invariance of Peri-LN FFN sensitivity for positively
1-homogeneous activations `PosHomog₁ blk.ffn.act`. -/
theorem matrixTransposeJacobian_periLNFFN_scaleW12 {d k H d_ff n : ℕ} (hd : 0 < d)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (blk : PeriLNBlock d k H d_ff) (hhom : PosHomog₁ blk.ffn.act)
    (X : Matrix (Fin d) (Fin n) ℝ)
    (hposIn : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j))
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat 0 blk.lnFFNIn X) j) a))
    (hposOut : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (ffnMat blk.ffn (layerNormAffineMat 0 blk.lnFFNIn X)) j)) :
    matrixTransposeJacobian (periLNFFN 0 (blk.scaleFFNW12 c₁ c₂)) X =
      matrixTransposeJacobian (periLNFFN 0 blk) X := by
  let Z := ffnMat blk.ffn (layerNormAffineMat 0 blk.lnFFNIn X)
  have hc : 0 < c₁ * c₂ := mul_pos hc₁ hc₂
  have hZ_scale : ffnMat (blk.scaleFFNW12 c₁ c₂).ffn (layerNormAffineMat 0 blk.lnFFNIn X) =
      (c₁ * c₂) • Z :=
    ffnMat_scaleW12 hc₁ blk.ffn hhom _
  have hposOut' : ∀ j : Fin n, 0 < NeuralNetwork.coordVar
      (colVec (ffnMat (blk.scaleFFNW12 c₁ c₂).ffn (layerNormAffineMat 0 blk.lnFFNIn X)) j) + 0 := by
    intro j; rw [add_zero, hZ_scale, colVec_smul, coordVar_smul]
    exact mul_pos (sq_pos_of_pos hc) (hposOut j)
  have hposIn0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + 0 := fun j ↦ by
    simpa using hposIn j
  have hposOut0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec Z j) + 0 := fun j ↦ by
    simpa [Z] using hposOut j
  have hact' : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ (blk.scaleFFNW12 c₁ c₂).ffn.act
        (((blk.scaleFFNW12 c₁ c₂).ffn.W1 *ᵥ
          colVec (layerNormAffineMat 0 (blk.scaleFFNW12 c₁ c₂).lnFFNIn X) j) a) :=
    fun j ↦ diffAt_act_scaleW1 hc₁ blk.ffn hhom _ (hact j)
  rw [matrixTransposeJacobian_periLNFFN hd (blk.scaleFFNW12 c₁ c₂) X hposIn0 hact' hposOut',
    matrixTransposeJacobian_periLNFFN hd blk X hposIn0 hact hposOut0]
  dsimp only [PeriLNBlock.scaleFFNW12]
  simp only [MatrixFFN.scaleW2_W1, MatrixFFN.scaleW2_W2, MatrixFFN.scaleW2_act,
    MatrixFFN.scaleW1_W1, MatrixFFN.scaleW1_W2, MatrixFFN.scaleW1_act]
  have hderiv : ∀ j : Fin n, ∀ a : Fin d_ff,
      deriv blk.ffn.act (((c₁ • blk.ffn.W1) *ᵥ colVec (layerNormAffineMat 0 blk.lnFFNIn X) j) a) =
        deriv blk.ffn.act
          ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat 0 blk.lnFFNIn X) j) a) := fun j a ↦ by
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; exact deriv_posHomog₁_smul hhom hc₁ _
  have hcol : ∀ j : Fin n,
      layerNormJac 0 blk.lnFFNOut.gain
          (colVec (ffnMat ((blk.ffn.scaleW1 c₁).scaleW2 c₂)
            (layerNormAffineMat 0 blk.lnFFNIn X)) j) =
        (c₁ * c₂)⁻¹ • layerNormJac 0 blk.lnFFNOut.gain (colVec Z j) := by
    intro j
    rw [ffnMat_scaleW12 hc₁ blk.ffn hhom, colVec_smul]
    exact layerNormJac_zero_smul hd hc _ _ (hposOut j)
  simp only [hderiv, hcol, Matrix.transpose_smul, ← blockDiagMat_smul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  rw [mul_comm c₂ c₁, inv_mul_cancel₀ hc.ne', one_smul]

/-- Full `Δt`-scaled Peri-LN block sensitivity invariance under simultaneous rescaling of
attention `(W^h, V^h)` and FFN `(W^(1), W^(2))` weights (`thm:gradient_stability`). -/
theorem matrixTransposeJacobian_periLNBlockStepScaled_scale {d k H d_ff n : ℕ} (hd : 0 < d)
    {dt c₁ c₂ a₁ a₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hhom : PosHomog₁ blk.ffn.act)
    (hposInX : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j))
    (hposOutX : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (selfAttnMat blk.attn (layerNormAffineMat 0 blk.lnAttnIn X)) j))
    (hposInU : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (X + dt • periLNAttn 0 blk X) j))
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act ((blk.ffn.W1 *ᵥ colVec
        (layerNormAffineMat 0 blk.lnFFNIn (X + dt • periLNAttn 0 blk X)) j) a))
    (hposOutU : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (ffnMat blk.ffn
        (layerNormAffineMat 0 blk.lnFFNIn (X + dt • periLNAttn 0 blk X))) j)) :
    let blk' := (blk.scaleAttnWV c₁ c₂).scaleFFNW12 a₁ a₂
    matrixTransposeJacobian (periLNBlockStepScaled dt 0 blk') X =
      matrixTransposeJacobian (periLNBlockStepScaled dt 0 blk) X := by
  intro blk'
  have hc : 0 < c₁ * c₂ := mul_pos hc₁ hc₂
  have ha : 0 < a₁ * a₂ := mul_pos ha₁ ha₂
  have hU_eq : periLNAttn 0 blk' X = periLNAttn 0 blk X := by
    rw [periLNAttn_def, periLNAttn_def]
    change layerNormAffineMat 0 blk.lnAttnOut
        (selfAttnMat (blk.attn.scaleWV c₁ c₂) (layerNormAffineMat 0 blk.lnAttnIn X)) =
      layerNormAffineMat 0 blk.lnAttnOut
        (selfAttnMat blk.attn (layerNormAffineMat 0 blk.lnAttnIn X))
    rw [selfAttnMat_scaleWV]
    simp only [layerNormAffineMat_def]
    exact layerNormMat_zero_smul hc _ _ _
  have hposInX0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + 0 := fun j ↦ by
    simpa using hposInX j
  have hposOutX0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar
      (colVec (selfAttnMat blk.attn (layerNormAffineMat 0 blk.lnAttnIn X)) j) + 0 := fun j ↦ by
    simpa using hposOutX j
  have hposInU0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar
      (colVec (X + dt • periLNAttn 0 blk X) j) + 0 := fun j ↦ by
    simpa using hposInU j
  have hposOutU0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec (ffnMat blk.ffn
      (layerNormAffineMat 0 blk.lnFFNIn (X + dt • periLNAttn 0 blk X))) j) + 0 := fun j ↦ by
    simpa using hposOutU j
  have hposOutX' : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (selfAttnMat blk'.attn (layerNormAffineMat 0 blk'.lnAttnIn X)) j) + 0 := by
    intro j
    have hsm : selfAttnMat blk'.attn (layerNormAffineMat 0 blk'.lnAttnIn X) =
        (c₁ * c₂) • selfAttnMat blk.attn (layerNormAffineMat 0 blk.lnAttnIn X) :=
      selfAttnMat_scaleWV c₁ c₂ blk.attn _
    rw [add_zero, hsm, colVec_smul, coordVar_smul]
    exact mul_pos (sq_pos_of_pos hc) (hposOutX j)
  have hposInU' : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (X + dt • periLNAttn 0 blk' X) j) + 0 := by
    simpa [hU_eq] using hposInU0
  have hact' : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk'.ffn.act ((blk'.ffn.W1 *ᵥ colVec
        (layerNormAffineMat 0 blk'.lnFFNIn (X + dt • periLNAttn 0 blk' X)) j) a) := by
    intro j; rw [hU_eq]; exact diffAt_act_scaleW1 ha₁ blk.ffn hhom _ (hact j)
  have hposOutU' : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (ffnMat blk'.ffn
        (layerNormAffineMat 0 blk'.lnFFNIn (X + dt • periLNAttn 0 blk' X))) j) + 0 := by
    intro j; rw [add_zero, hU_eq]
    have hsm : ffnMat blk'.ffn (layerNormAffineMat 0 blk'.lnFFNIn (X + dt • periLNAttn 0 blk X)) =
        (a₁ * a₂) •
          ffnMat blk.ffn (layerNormAffineMat 0 blk.lnFFNIn (X + dt • periLNAttn 0 blk X)) :=
      ffnMat_scaleW12 ha₁ blk.ffn hhom _
    rw [hsm, colVec_smul, coordVar_smul]; exact mul_pos (sq_pos_of_pos ha) (hposOutU j)
  rw [matrixTransposeJacobian_periLNBlockStepScaled hd blk' X hposInX0 hposOutX' hposInU' hact'
    hposOutU', matrixTransposeJacobian_periLNBlockStepScaled hd blk X hposInX0 hposOutX0 hposInU0
    hact hposOutU0, hU_eq]
  have hA : matrixTransposeJacobian (periLNAttn 0 blk') X =
      matrixTransposeJacobian (periLNAttn 0 blk) X :=
    matrixTransposeJacobian_periLNAttn_scaleWV hd hc₁ hc₂ (blk.scaleFFNW12 a₁ a₂) X
      hposInX hposOutX
  have hF : matrixTransposeJacobian (periLNFFN 0 blk') (X + dt • periLNAttn 0 blk X) =
      matrixTransposeJacobian (periLNFFN 0 blk) (X + dt • periLNAttn 0 blk X) :=
    matrixTransposeJacobian_periLNFFN_scaleW12 hd ha₁ ha₂ (blk.scaleAttnWV c₁ c₂) hhom
      (X + dt • periLNAttn 0 blk X) hposInU hact hposOutU
  rw [hA, hF]

/-- Unconditional full `Δt`-scaled Peri-LN block sensitivity invariance under simultaneous
positive rescaling of attention `(W^h, V^h)` and FFN `W^(2)` weights for any differentiable
activation (`thm:gradient_stability`). -/
theorem matrixTransposeJacobian_periLNBlockStepScaled_scaleWV_W2 {d k H d_ff n : ℕ} (hd : 0 < d)
    {dt c₁ c₂ a₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ha₂ : 0 < a₂)
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposInX : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j))
    (hposOutX : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (selfAttnMat blk.attn (layerNormAffineMat 0 blk.lnAttnIn X)) j))
    (hposInU : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (X + dt • periLNAttn 0 blk X) j))
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act ((blk.ffn.W1 *ᵥ colVec
        (layerNormAffineMat 0 blk.lnFFNIn (X + dt • periLNAttn 0 blk X)) j) a))
    (hposOutU : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (ffnMat blk.ffn
        (layerNormAffineMat 0 blk.lnFFNIn (X + dt • periLNAttn 0 blk X))) j)) :
    let blk' := (blk.scaleAttnWV c₁ c₂).scaleFFNW2 a₂
    matrixTransposeJacobian (periLNBlockStepScaled dt 0 blk') X =
      matrixTransposeJacobian (periLNBlockStepScaled dt 0 blk) X := by
  intro blk'
  have hc : 0 < c₁ * c₂ := mul_pos hc₁ hc₂
  have hU_eq : periLNAttn 0 blk' X = periLNAttn 0 blk X := by
    rw [periLNAttn_def, periLNAttn_def]
    change layerNormAffineMat 0 blk.lnAttnOut
        (selfAttnMat (blk.attn.scaleWV c₁ c₂) (layerNormAffineMat 0 blk.lnAttnIn X)) =
      layerNormAffineMat 0 blk.lnAttnOut
        (selfAttnMat blk.attn (layerNormAffineMat 0 blk.lnAttnIn X))
    rw [selfAttnMat_scaleWV]
    simp only [layerNormAffineMat_def]
    exact layerNormMat_zero_smul hc _ _ _
  have hposInX0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + 0 := fun j ↦ by
    simpa using hposInX j
  have hposOutX0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar
      (colVec (selfAttnMat blk.attn (layerNormAffineMat 0 blk.lnAttnIn X)) j) + 0 := fun j ↦ by
    simpa using hposOutX j
  have hposInU0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar
      (colVec (X + dt • periLNAttn 0 blk X) j) + 0 := fun j ↦ by
    simpa using hposInU j
  have hposOutU0 : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec (ffnMat blk.ffn
      (layerNormAffineMat 0 blk.lnFFNIn (X + dt • periLNAttn 0 blk X))) j) + 0 := fun j ↦ by
    simpa using hposOutU j
  have hposOutX' : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (selfAttnMat blk'.attn (layerNormAffineMat 0 blk'.lnAttnIn X)) j) + 0 := by
    intro j
    have hsm : selfAttnMat blk'.attn (layerNormAffineMat 0 blk'.lnAttnIn X) =
        (c₁ * c₂) • selfAttnMat blk.attn (layerNormAffineMat 0 blk.lnAttnIn X) :=
      selfAttnMat_scaleWV c₁ c₂ blk.attn _
    rw [add_zero, hsm, colVec_smul, coordVar_smul]
    exact mul_pos (sq_pos_of_pos hc) (hposOutX j)
  have hposInU' : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (X + dt • periLNAttn 0 blk' X) j) + 0 := by
    simpa [hU_eq] using hposInU0
  have hact' : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk'.ffn.act ((blk'.ffn.W1 *ᵥ colVec
        (layerNormAffineMat 0 blk'.lnFFNIn (X + dt • periLNAttn 0 blk' X)) j) a) := by
    intro j a; rw [hU_eq]; exact hact j a
  have hposOutU' : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (ffnMat blk'.ffn
        (layerNormAffineMat 0 blk'.lnFFNIn (X + dt • periLNAttn 0 blk' X))) j) + 0 := by
    intro j; rw [add_zero, hU_eq]
    have hsm : ffnMat blk'.ffn (layerNormAffineMat 0 blk'.lnFFNIn (X + dt • periLNAttn 0 blk X)) =
        a₂ • ffnMat blk.ffn (layerNormAffineMat 0 blk.lnFFNIn (X + dt • periLNAttn 0 blk X)) :=
      ffnMat_scaleW2 a₂ blk.ffn _
    rw [hsm, colVec_smul, coordVar_smul]
    exact mul_pos (sq_pos_of_pos ha₂) (hposOutU j)
  rw [matrixTransposeJacobian_periLNBlockStepScaled hd blk' X hposInX0 hposOutX' hposInU' hact'
    hposOutU', matrixTransposeJacobian_periLNBlockStepScaled hd blk X hposInX0 hposOutX0 hposInU0
    hact hposOutU0, hU_eq]
  have hA : matrixTransposeJacobian (periLNAttn 0 blk') X =
      matrixTransposeJacobian (periLNAttn 0 blk) X :=
    matrixTransposeJacobian_periLNAttn_scaleWV hd hc₁ hc₂ (blk.scaleFFNW2 a₂) X
      hposInX hposOutX
  have hF : matrixTransposeJacobian (periLNFFN 0 blk') (X + dt • periLNAttn 0 blk X) =
      matrixTransposeJacobian (periLNFFN 0 blk) (X + dt • periLNAttn 0 blk X) :=
    matrixTransposeJacobian_periLNFFN_scaleW2 hd ha₂ (blk.scaleAttnWV c₁ c₂)
      (X + dt • periLNAttn 0 blk X) hposInU hact hposOutU
  rw [hA, hF]

/-- Concrete non-degenerate joint-hypothesis witness (`d = 3, k = 1, H = 1, d_ff = 3, n = 2`,
`eps = 0`, `dt = 1`) instantiating both `matrixTransposeJacobian_periLNBlockStepScaled_scaleWV_W2`
(with `Real.tanh`) and `matrixTransposeJacobian_periLNBlockStepScaled_scale` (with `id` and
`PosHomog₁ id`) with nonzero weights, strictly positive gains, nonconstant token columns, and all
four unregularized LayerNorm variance positivity hypotheses holding simultaneously. -/
theorem exists_nondegenerate_periLN_sensitivity_invariance :
    ∃ (blkTanh blkId : PeriLNBlock 3 1 1 3) (X : Matrix (Fin 3) (Fin 2) ℝ),
      blkTanh.ffn.act = Real.tanh ∧
      blkId.ffn.act = id ∧
      PosHomog₁ blkId.ffn.act ∧
      colVec X 0 ≠ colVec X 1 ∧
      (∀ j : Fin 2, 0 < NeuralNetwork.coordVar (colVec X j)) ∧
      (∀ blk : PeriLNBlock 3 1 1 3, blk = blkTanh ∨ blk = blkId →
        blk.ffn.W1 ≠ 0 ∧ blk.ffn.W2 ≠ 0 ∧
        (∀ h : Fin 1, (blk.attn.heads h).Q ≠ 0 ∧ (blk.attn.heads h).K ≠ 0 ∧
          (blk.attn.heads h).V ≠ 0 ∧ (blk.attn.heads h).W ≠ 0) ∧
        (∀ r : Fin 3, 0 < blk.lnAttnIn.gain r ∧ 0 < blk.lnAttnOut.gain r ∧
          0 < blk.lnFFNIn.gain r ∧ 0 < blk.lnFFNOut.gain r) ∧
        (∀ j : Fin 2,
          0 < NeuralNetwork.coordVar
            (colVec (selfAttnMat blk.attn (layerNormAffineMat 0 blk.lnAttnIn X)) j)) ∧
        (∀ j : Fin 2,
          0 < NeuralNetwork.coordVar (colVec (X + (1 : ℝ) • periLNAttn 0 blk X) j)) ∧
        (∀ j : Fin 2,
          0 < NeuralNetwork.coordVar (colVec (ffnMat blk.ffn
            (layerNormAffineMat 0 blk.lnFFNIn (X + (1 : ℝ) • periLNAttn 0 blk X))) j))) ∧
      matrixTransposeJacobian
          (periLNBlockStepScaled 1 0 ((blkTanh.scaleAttnWV 3 5).scaleFFNW2 7)) X =
        matrixTransposeJacobian (periLNBlockStepScaled 1 0 blkTanh) X ∧
      matrixTransposeJacobian
          (periLNBlockStepScaled 1 0 ((blkId.scaleAttnWV 3 5).scaleFFNW12 2 7)) X =
        matrixTransposeJacobian (periLNBlockStepScaled 1 0 blkId) X := by
  let x₀ : Fin 3 → ℝ := ![-1, 0, 1]
  let v₀ : Fin 2 → ℝ := fun j ↦ (j.val : ℝ) + 1
  let X : Matrix (Fin 3) (Fin 2) ℝ := ofColVecs fun j ↦ v₀ j • x₀
  let ln₀ : NeuralNetwork.LayerNormAffine 3 := ⟨![2, 3, 2], ![0, 0, 0]⟩
  let head₀ : AttnHead 3 1 :=
    ⟨Matrix.of ![![1, 0, 0]], Matrix.of ![![1, 0, 0]],
      Matrix.of ![![1, 0, 0]], Matrix.of ![![1], ![0], ![-1]]⟩
  let mha₀ : MultiHeadAttn 3 1 1 := ⟨fun _ ↦ head₀⟩
  let W1_0 : Matrix (Fin 3) (Fin 3) ℝ := 1
  let W2_0 : Matrix (Fin 3) (Fin 3) ℝ := 1
  let blkTanh : PeriLNBlock 3 1 1 3 := ⟨ln₀, ln₀, mha₀, ln₀, ln₀, ⟨W1_0, W2_0, Real.tanh⟩⟩
  let blkId : PeriLNBlock 3 1 1 3 := ⟨ln₀, ln₀, mha₀, ln₀, ln₀, ⟨W1_0, W2_0, id⟩⟩
  have hx₀_mean : NeuralNetwork.coordMean x₀ = 0 := by
    rw [NeuralNetwork.coordMean_def, Fin.sum_univ_three]; norm_num [x₀]
  have hx₀_var : NeuralNetwork.coordVar x₀ = 2 / 3 := by
    rw [NeuralNetwork.coordVar_def, hx₀_mean, Fin.sum_univ_three]; norm_num [x₀]
  have hx₀_pos : 0 < NeuralNetwork.coordVar x₀ := by rw [hx₀_var]; norm_num
  have hvar_smul : ∀ {c : ℝ}, c ≠ 0 → 0 < NeuralNetwork.coordVar (c • x₀) := fun {c} hc ↦ by
    rw [coordVar_smul]; exact mul_pos (sq_pos_of_ne_zero hc) hx₀_pos
  set s : ℝ := Real.sqrt (2 / 3) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  let u : ℝ := 2 / s
  have hu_pos : 0 < u := div_pos zero_lt_two hs_pos
  have hv₀ : ∀ j : Fin 2, 0 < v₀ j := fun j ↦ by positivity
  have hln : ∀ (v : Fin 2 → ℝ), (∀ j, 0 < v j) →
      layerNormAffineMat 0 ln₀ (ofColVecs fun j ↦ v j • x₀) =
        ofColVecs fun _ ↦ u • x₀ := by
    intro v hv
    ext r j
    rw [layerNormAffineMat_apply, colVec_ofColVecs, NeuralNetwork.layerNorm_apply,
      coordMean_smul, coordVar_smul, hx₀_mean, hx₀_var, mul_zero, sub_zero, add_zero,
      Real.sqrt_mul (sq_nonneg (v j)), Real.sqrt_sq (hv j).le, ← hs_def]
    have hvne : v j ≠ 0 := (hv j).ne'
    fin_cases r <;> simp [ln₀, x₀, u] <;> field_simp [hvne, hs_pos.ne']
  have hattn : selfAttnMat mha₀ (ofColVecs fun _ : Fin 2 ↦ u • x₀) =
      ofColVecs fun _ : Fin 2 ↦ u • x₀ := by
    let Y : Matrix (Fin 3) (Fin 2) ℝ := ofColVecs fun _ ↦ u • x₀
    change selfAttnMat mha₀ Y = Y
    ext r j
    rw [selfAttnMat_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      selfAttnHead_apply]
    dsimp only [mha₀]
    rw [Matrix.mul_assoc head₀.W head₀.V Y,
      Matrix.mul_assoc head₀.W (head₀.V * Y) (attnWeightsMat head₀ Y)]
    have hVY : ∀ l : Fin 2, (head₀.V * Y) 0 l = -u := fun l ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp [head₀, Y, x₀]
    have hVYA : (head₀.V * Y * attnWeightsMat head₀ Y) 0 j = -u := by
      rw [Matrix.mul_apply]
      simp_rw [hVY, ← Finset.mul_sum, sum_attnWeightsMat_col (by norm_num : 0 < 2) head₀ Y j,
        mul_one]
    rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hVYA]
    fin_cases r <;> simp [head₀, Y, x₀]
  have hX_eq : X = ofColVecs fun j ↦ v₀ j • x₀ := rfl
  have hLNX : layerNormAffineMat 0 ln₀ X = ofColVecs fun _ : Fin 2 ↦ u • x₀ := hln v₀ hv₀
  have hAttnX : selfAttnMat mha₀ (layerNormAffineMat 0 ln₀ X) =
      ofColVecs fun _ : Fin 2 ↦ u • x₀ := by
    rw [hLNX, hattn]
  have hPeriAttn : layerNormAffineMat 0 ln₀ (selfAttnMat mha₀ (layerNormAffineMat 0 ln₀ X)) =
      ofColVecs fun _ : Fin 2 ↦ u • x₀ := by
    rw [hAttnX]; exact hln (fun _ ↦ u) (fun _ ↦ hu_pos)
  let v₁ : Fin 2 → ℝ := fun j ↦ v₀ j + u
  have hv₁ : ∀ j : Fin 2, 0 < v₁ j := fun j ↦ add_pos (hv₀ j) hu_pos
  have hU_eq :
      X + (1 : ℝ) • layerNormAffineMat 0 ln₀ (selfAttnMat mha₀ (layerNormAffineMat 0 ln₀ X)) =
        ofColVecs fun j ↦ v₁ j • x₀ := by
    rw [hPeriAttn]
    ext r j
    simp [X, v₀, v₁]
    ring
  have hLNU :
      layerNormAffineMat 0 ln₀
          (X + (1 : ℝ) • layerNormAffineMat 0 ln₀ (selfAttnMat mha₀ (layerNormAffineMat 0 ln₀ X))) =
        ofColVecs fun _ : Fin 2 ↦ u • x₀ := by
    rw [hU_eq]; exact hln v₁ hv₁
  have htanh_pos : 0 < Real.tanh u := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hu_pos) (Real.cosh_pos _)
  have hFFN_tanh : ffnMat blkTanh.ffn (ofColVecs fun _ : Fin 2 ↦ u • x₀) =
      ofColVecs fun _ : Fin 2 ↦ Real.tanh u • x₀ := by
    ext r j
    rw [ffnMat_apply, colVec_ofColVecs, ffnVec_apply]
    fin_cases r <;> simp [blkTanh, W1_0, W2_0, NeuralNetwork.multidimAct_apply, x₀, Real.tanh_neg]
  have hFFN_id : ffnMat blkId.ffn (ofColVecs fun _ : Fin 2 ↦ u • x₀) =
      ofColVecs fun _ : Fin 2 ↦ u • x₀ := by
    ext r j
    rw [ffnMat_apply, colVec_ofColVecs, ffnVec_apply]
    fin_cases r <;> simp [blkId, W1_0, W2_0, x₀]
  have hposInX : ∀ j : Fin 2, 0 < NeuralNetwork.coordVar (colVec X j) := fun j ↦ by
    rw [hX_eq, colVec_ofColVecs]; exact hvar_smul (hv₀ j).ne'
  have hposOutX : ∀ j : Fin 2,
      0 < NeuralNetwork.coordVar
        (colVec (selfAttnMat mha₀ (layerNormAffineMat 0 ln₀ X)) j) := fun j ↦ by
    rw [hAttnX, colVec_ofColVecs]; exact hvar_smul hu_pos.ne'
  have hposInU : ∀ j : Fin 2,
      0 < NeuralNetwork.coordVar
        (colVec (X + (1 : ℝ) •
          layerNormAffineMat 0 ln₀ (selfAttnMat mha₀ (layerNormAffineMat 0 ln₀ X))) j) :=
    fun j ↦ by rw [hU_eq, colVec_ofColVecs]; exact hvar_smul (hv₁ j).ne'
  have hposOutU_tanh : ∀ j : Fin 2,
      0 < NeuralNetwork.coordVar (colVec (ffnMat blkTanh.ffn (layerNormAffineMat 0 ln₀
        (X + (1 : ℝ) •
          layerNormAffineMat 0 ln₀ (selfAttnMat mha₀ (layerNormAffineMat 0 ln₀ X))))) j) :=
    fun j ↦ by rw [hLNU, hFFN_tanh, colVec_ofColVecs]; exact hvar_smul htanh_pos.ne'
  have hposOutU_id : ∀ j : Fin 2,
      0 < NeuralNetwork.coordVar (colVec (ffnMat blkId.ffn (layerNormAffineMat 0 ln₀
        (X + (1 : ℝ) •
          layerNormAffineMat 0 ln₀ (selfAttnMat mha₀ (layerNormAffineMat 0 ln₀ X))))) j) :=
    fun j ↦ by rw [hLNU, hFFN_id, colVec_ofColVecs]; exact hvar_smul hu_pos.ne'
  have hcol_ne : colVec X 0 ≠ colVec X 1 := by
    intro h
    have h0 := congrFun h 0
    simp [X, v₀, x₀] at h0
  have hW1_ne : W1_0 ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0
    simp [W1_0] at this
  have hW2_ne : W2_0 ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0
    simp [W2_0] at this
  have hheads_ne : ∀ h : Fin 1, (mha₀.heads h).Q ≠ 0 ∧ (mha₀.heads h).K ≠ 0 ∧
      (mha₀.heads h).V ≠ 0 ∧ (mha₀.heads h).W ≠ 0 := fun _ ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0; have := congrFun (congrFun h0 0) 0; simp [mha₀, head₀] at this
    · intro h0; have := congrFun (congrFun h0 0) 0; simp [mha₀, head₀] at this
    · intro h0; have := congrFun (congrFun h0 0) 0; simp [mha₀, head₀] at this
    · intro h0; have := congrFun (congrFun h0 0) 0; simp [mha₀, head₀] at this
  have hgain_pos : ∀ r : Fin 3, 0 < ln₀.gain r := fun r ↦ by
    fin_cases r <;> norm_num [ln₀]
  have hact_tanh : ∀ j : Fin 2, ∀ a : Fin 3,
      DifferentiableAt ℝ blkTanh.ffn.act ((blkTanh.ffn.W1 *ᵥ colVec
        (layerNormAffineMat 0 blkTanh.lnFFNIn (X + (1 : ℝ) • periLNAttn 0 blkTanh X)) j) a) :=
    fun _ _ ↦ (hasDerivAt_tanh _).differentiableAt
  have hact_id : ∀ j : Fin 2, ∀ a : Fin 3,
      DifferentiableAt ℝ blkId.ffn.act ((blkId.ffn.W1 *ᵥ colVec
        (layerNormAffineMat 0 blkId.lnFFNIn (X + (1 : ℝ) • periLNAttn 0 blkId X)) j) a) :=
    fun _ _ ↦ differentiableAt_id
  refine ⟨blkTanh, blkId, X, rfl, rfl, posHomog₁_id, hcol_ne, hposInX, ?_, ?_, ?_⟩
  · intro blk hblk
    rcases hblk with rfl | rfl
    · exact ⟨hW1_ne, hW2_ne, hheads_ne, fun r ↦ ⟨hgain_pos r, hgain_pos r, hgain_pos r,
      hgain_pos r⟩,
        hposOutX, hposInU, hposOutU_tanh⟩
    · exact ⟨hW1_ne, hW2_ne, hheads_ne, fun r ↦ ⟨hgain_pos r, hgain_pos r, hgain_pos r,
      hgain_pos r⟩,
        hposOutX, hposInU, hposOutU_id⟩
  · exact matrixTransposeJacobian_periLNBlockStepScaled_scaleWV_W2 (by norm_num)
      (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 7)
      blkTanh X hposInX hposOutX hposInU hact_tanh hposOutU_tanh
  · exact matrixTransposeJacobian_periLNBlockStepScaled_scale (by norm_num)
      (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 7) blkId X posHomog₁_id hposInX hposOutX hposInU
      hact_id hposOutU_id

end PeriLNGradientStability

/-! ### Full Pre-LN Transformer Rollout Growth Bounds (`thm:PreLN_expo_growth`) -/

section FullPreLNGrowth

private lemma preLNBlockStepScaled_eq {d k H d_ff n : ℕ} (dt eps : ℝ)
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ) :
    preLNBlockStepScaled dt eps blk X =
      (X + dt • preLNAttn eps blk X) +
        dt • preLNFFN eps blk (X + dt • preLNAttn eps blk X) := rfl

private lemma preLNRolloutScaled_zero_eq {d k H d_ff n : ℕ} (dt eps : ℝ)
    (blocks : Fin 0 → PreLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    preLNRolloutScaled dt eps blocks X0 = X0 := rfl

private lemma preLNRolloutScaled_succ_eq {d k H d_ff n D : ℕ} (dt eps : ℝ)
    (blocks : Fin (D + 1) → PreLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    preLNRolloutScaled dt eps blocks X0 =
      preLNBlockStepScaled dt eps (blocks (Fin.last D))
        (preLNRolloutScaled dt eps (fun i : Fin D ↦ blocks i.castSucc) X0) := rfl

/-- Concrete Frobenius upper bound on the residual update of a full Pre-LN Transformer block
under linear-growth activation `|φ(t)| ≤ C₁ * |t| + C₀`. -/
noncomputable def preLNBlockResidualBound {d k H d_ff : ℕ} (n : ℕ) (C₁ C₀ : ℝ)
    (blk : PreLNBlock d k H d_ff) : ℝ :=
  Real.sqrt n * (Real.sqrt (n * d) * (vecMaxAbs blk.lnAttn.gain + vecMaxAbs blk.lnAttn.bias)) *
      (∑ h : Fin H, ‖(blk.attn.heads h).W * (blk.attn.heads h).V‖) +
    ‖blk.ffn.W2‖ * (C₁ * ‖blk.ffn.W1‖ * (Real.sqrt (n * d) *
      (vecMaxAbs blk.lnFFN.gain + vecMaxAbs blk.lnFFN.bias)) + Real.sqrt (n * d_ff) * C₀)

/-- Definitional expansion of `preLNBlockResidualBound`. -/
lemma preLNBlockResidualBound_def {d k H d_ff : ℕ} (n : ℕ) (C₁ C₀ : ℝ)
    (blk : PreLNBlock d k H d_ff) :
    preLNBlockResidualBound n C₁ C₀ blk =
      Real.sqrt n * (Real.sqrt (n * d) *
        (vecMaxAbs blk.lnAttn.gain + vecMaxAbs blk.lnAttn.bias)) *
          (∑ h : Fin H, ‖(blk.attn.heads h).W * (blk.attn.heads h).V‖) +
        ‖blk.ffn.W2‖ * (C₁ * ‖blk.ffn.W1‖ * (Real.sqrt (n * d) *
          (vecMaxAbs blk.lnFFN.gain + vecMaxAbs blk.lnFFN.bias)) +
          Real.sqrt (n * d_ff) * C₀) := rfl

/-- Nonnegativity of `preLNBlockResidualBound` when `0 ≤ C₁` and `0 ≤ C₀`. -/
theorem preLNBlockResidualBound_nonneg {d k H d_ff : ℕ} (n : ℕ) {C₁ C₀ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (blk : PreLNBlock d k H d_ff) :
    0 ≤ preLNBlockResidualBound n C₁ C₀ blk := by
  rw [preLNBlockResidualBound_def]
  have h1 : 0 ≤ Real.sqrt n * (Real.sqrt (n * d) *
      (vecMaxAbs blk.lnAttn.gain + vecMaxAbs blk.lnAttn.bias)) *
        ∑ h : Fin H, ‖(blk.attn.heads h).W * (blk.attn.heads h).V‖ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (vecMaxAbs_nonneg _) (vecMaxAbs_nonneg _))))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have h2 : 0 ≤ ‖blk.ffn.W2‖ * (C₁ * ‖blk.ffn.W1‖ * (Real.sqrt (n * d) *
      (vecMaxAbs blk.lnFFN.gain + vecMaxAbs blk.lnFFN.bias)) + Real.sqrt (n * d_ff) * C₀) :=
    mul_nonneg (norm_nonneg _) (add_nonneg
      (mul_nonneg (mul_nonneg hC₁ (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (vecMaxAbs_nonneg _) (vecMaxAbs_nonneg _))))
      (mul_nonneg (Real.sqrt_nonneg _) hC₀))
  exact add_nonneg h1 h2

private lemma preLNBlockStepScaled_frobenius_le_add {d k H d_ff n : ℕ} {dt eps C₁ C₀ : ℝ}
    (hdt : 0 ≤ dt) (heps : 0 ≤ eps) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀)
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hact : ∀ t : ℝ, |blk.ffn.act t| ≤ C₁ * |t| + C₀) :
    ‖preLNBlockStepScaled dt eps blk X‖ ≤ ‖X‖ + dt * preLNBlockResidualBound n C₁ C₀ blk := by
  let U := X + dt • preLNAttn eps blk X
  have hA := preLNAttn_frobenius_le_of_weights heps blk X
  have hF := preLNFFN_frobenius_le_of_linear_growth heps hC₁ hC₀ blk U hact
  rw [preLNBlockStepScaled_eq, preLNBlockResidualBound_def]
  calc
    ‖U + dt • preLNFFN eps blk U‖
      ≤ ‖X + dt • preLNAttn eps blk X‖ + ‖dt • preLNFFN eps blk U‖ := norm_add_le _ _
    _ ≤ ‖X‖ + ‖dt • preLNAttn eps blk X‖ + ‖dt • preLNFFN eps blk U‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = ‖X‖ + dt * ‖preLNAttn eps blk X‖ + dt * ‖preLNFFN eps blk U‖ := by
        simp only [norm_smul, Real.norm_of_nonneg hdt]
    _ ≤ ‖X‖ + dt * (Real.sqrt n * (Real.sqrt (n * d) *
          (vecMaxAbs blk.lnAttn.gain + vecMaxAbs blk.lnAttn.bias)) *
            ∑ h : Fin H, ‖(blk.attn.heads h).W * (blk.attn.heads h).V‖) +
          dt * (‖blk.ffn.W2‖ * (C₁ * ‖blk.ffn.W1‖ * (Real.sqrt (n * d) *
            (vecMaxAbs blk.lnFFN.gain + vecMaxAbs blk.lnFFN.bias)) +
            Real.sqrt (n * d_ff) * C₀)) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA hdt))
          (mul_le_mul_of_nonneg_left hF hdt)
    _ = ‖X‖ + dt * (Real.sqrt n * (Real.sqrt (n * d) *
          (vecMaxAbs blk.lnAttn.gain + vecMaxAbs blk.lnAttn.bias)) *
            (∑ h : Fin H, ‖(blk.attn.heads h).W * (blk.attn.heads h).V‖) +
          ‖blk.ffn.W2‖ * (C₁ * ‖blk.ffn.W1‖ * (Real.sqrt (n * d) *
            (vecMaxAbs blk.lnFFN.gain + vecMaxAbs blk.lnFFN.bias)) +
            Real.sqrt (n * d_ff) * C₀)) := by ring

/-- Unconditional additive Frobenius upper bound for a depth-`D` `Δt`-scaled full Pre-LN
Transformer rollout under linear-growth feed-forward activations. -/
theorem preLNRolloutScaled_frobenius_le_add {d k H d_ff n D : ℕ} {dt eps C₁ C₀ : ℝ}
    (hdt : 0 ≤ dt) (heps : 0 ≤ eps) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀)
    (blocks : Fin D → PreLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ)
    (hact : ∀ (i : Fin D) (t : ℝ), |(blocks i).ffn.act t| ≤ C₁ * |t| + C₀) :
    ‖preLNRolloutScaled dt eps blocks X0‖ ≤
      ‖X0‖ + dt * ∑ i : Fin D, preLNBlockResidualBound n C₁ C₀ (blocks i) := by
  induction D with
  | zero =>
      rw [preLNRolloutScaled_zero_eq]; simp
  | succ D ih =>
      rw [preLNRolloutScaled_succ_eq, Fin.sum_univ_castSucc, mul_add]
      have hstep := preLNBlockStepScaled_frobenius_le_add hdt heps hC₁ hC₀
        (blocks (Fin.last D))
        (preLNRolloutScaled dt eps (fun i : Fin D ↦ blocks i.castSucc) X0)
        (hact (Fin.last D))
      have hih := ih (fun i : Fin D ↦ blocks i.castSucc) (fun i ↦ hact i.castSucc)
      linarith

/-- Maximum per-block Frobenius residual upper bound across a depth-`D` Pre-LN stack. -/
noncomputable def preLNMaxResidualBound {d k H d_ff D : ℕ} (n : ℕ) (C₁ C₀ : ℝ)
    (blocks : Fin D → PreLNBlock d k H d_ff) : ℝ :=
  ((Finset.univ.sup fun i : Fin D ↦
    Real.toNNReal (preLNBlockResidualBound n C₁ C₀ (blocks i)) : ℝ≥0) : ℝ)

/-- Definitional expansion of `preLNMaxResidualBound`. -/
lemma preLNMaxResidualBound_def {d k H d_ff D : ℕ} (n : ℕ) (C₁ C₀ : ℝ)
    (blocks : Fin D → PreLNBlock d k H d_ff) :
    preLNMaxResidualBound n C₁ C₀ blocks =
      ((Finset.univ.sup fun i : Fin D ↦
        Real.toNNReal (preLNBlockResidualBound n C₁ C₀ (blocks i)) : ℝ≥0) : ℝ) := rfl

/-- Nonnegativity of `preLNMaxResidualBound`. -/
theorem preLNMaxResidualBound_nonneg {d k H d_ff D : ℕ} (n : ℕ) (C₁ C₀ : ℝ)
    (blocks : Fin D → PreLNBlock d k H d_ff) :
    0 ≤ preLNMaxResidualBound n C₁ C₀ blocks :=
  NNReal.coe_nonneg _

/-- Each block's residual bound is bounded above by `preLNMaxResidualBound`. -/
theorem preLNBlockResidualBound_le_max {d k H d_ff D : ℕ} (n : ℕ) (C₁ C₀ : ℝ)
    (blocks : Fin D → PreLNBlock d k H d_ff) (i : Fin D) :
    preLNBlockResidualBound n C₁ C₀ (blocks i) ≤ preLNMaxResidualBound n C₁ C₀ blocks :=
  (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun j : Fin D ↦ Real.toNNReal (preLNBlockResidualBound n C₁ C₀ (blocks j)))
    (Finset.mem_univ i)))

/-- Multiplicative exponential Frobenius upper bound for a depth-`D` `Δt`-scaled full Pre-LN
Transformer rollout when `0 < c_min ≤ ‖X0‖`. -/
theorem preLNRolloutScaled_frobenius_le_exp {d k H d_ff n D : ℕ} {dt eps C₁ C₀ c_min : ℝ}
    (hdt : 0 ≤ dt) (heps : 0 ≤ eps) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀)
    (hc_pos : 0 < c_min) (blocks : Fin D → PreLNBlock d k H d_ff)
    (X0 : Matrix (Fin d) (Fin n) ℝ) (hX0 : c_min ≤ ‖X0‖)
    (hact : ∀ (i : Fin D) (t : ℝ), |(blocks i).ffn.act t| ≤ C₁ * |t| + C₀) :
    ‖preLNRolloutScaled dt eps blocks X0‖ ≤
      (1 + dt * preLNMaxResidualBound n C₁ C₀ blocks / c_min) ^ D * ‖X0‖ := by
  set M : ℝ := preLNMaxResidualBound n C₁ C₀ blocks
  set c : ℝ := dt * M / c_min
  have hM_nn : 0 ≤ M := preLNMaxResidualBound_nonneg n C₁ C₀ blocks
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg hdt hM_nn) hc_pos.le
  have hsum : ∑ i : Fin D, preLNBlockResidualBound n C₁ C₀ (blocks i) ≤ (D : ℝ) * M := by
    calc
      ∑ i : Fin D, preLNBlockResidualBound n C₁ C₀ (blocks i)
        ≤ ∑ _i : Fin D, M := Finset.sum_le_sum fun i _ ↦
          preLNBlockResidualBound_le_max n C₁ C₀ blocks i
      _ = (D : ℝ) * M := by simp
  have hbern : 1 + (D : ℝ) * c ≤ (1 + c) ^ D := one_add_mul_le_pow (by linarith) D
  calc
    ‖preLNRolloutScaled dt eps blocks X0‖
      ≤ ‖X0‖ + dt * ∑ i : Fin D, preLNBlockResidualBound n C₁ C₀ (blocks i) :=
        preLNRolloutScaled_frobenius_le_add hdt heps hC₁ hC₀ blocks X0 hact
    _ ≤ ‖X0‖ + dt * ((D : ℝ) * M) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hdt)
    _ = ‖X0‖ + ((D : ℝ) * c) * c_min := by
        dsimp [c]; field_simp [hc_pos.ne']
    _ ≤ ‖X0‖ + ((D : ℝ) * c) * ‖X0‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hX0 (mul_nonneg (Nat.cast_nonneg D) hc_nn))
    _ = (1 + (D : ℝ) * c) * ‖X0‖ := by ring
    _ ≤ (1 + c) ^ D * ‖X0‖ := mul_le_mul_of_nonneg_right hbern (norm_nonneg X0)

/-- Repaired multiplicative exponential `meanAbs` upper bound for the full Pre-LN Transformer
rollout when `0 < n`, `0 < d`, and `0 < c_min ≤ ‖X0‖`. -/
theorem preLNRollout_meanAbs_le_exp {d k H d_ff n D : ℕ} (hn : 0 < n) (hd : 0 < d)
    {eps C₁ C₀ c_min : ℝ} (heps : 0 ≤ eps) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀)
    (hc_pos : 0 < c_min) (blocks : Fin D → PreLNBlock d k H d_ff)
    (X0 : Matrix (Fin d) (Fin n) ℝ) (hX0 : c_min ≤ ‖X0‖)
    (hact : ∀ (i : Fin D) (t : ℝ), |(blocks i).ffn.act t| ≤ C₁ * |t| + C₀) :
    meanAbs (preLNRollout eps blocks X0) ≤
      (1 + preLNMaxResidualBound n C₁ C₀ blocks / c_min) ^ D / Real.sqrt (n * d) * ‖X0‖ := by
  have hF := preLNRolloutScaled_frobenius_le_exp zero_le_one heps hC₁ hC₀ hc_pos blocks X0
    hX0 hact
  rw [preLNRolloutScaled_one, one_mul] at hF
  calc
    meanAbs (preLNRollout eps blocks X0)
      ≤ ‖preLNRollout eps blocks X0‖ / Real.sqrt (n * d) :=
        meanAbs_le_frobenius_div_sqrt hd hn _
    _ ≤ ((1 + preLNMaxResidualBound n C₁ C₀ blocks / c_min) ^ D * ‖X0‖) / Real.sqrt (n * d) :=
        div_le_div_of_nonneg_right hF (Real.sqrt_nonneg _)
    _ = (1 + preLNMaxResidualBound n C₁ C₀ blocks / c_min) ^ D / Real.sqrt (n * d) * ‖X0‖ := by
        rw [mul_div_right_comm]

end FullPreLNGrowth

end Papers.arxiv_2510_09904
