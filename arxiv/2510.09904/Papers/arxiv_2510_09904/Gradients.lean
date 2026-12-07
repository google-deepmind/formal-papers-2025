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

public import Papers.arxiv_2510_09904.JacobianCalculus
public import Papers.arxiv_2510_09904.ForwardGrowth

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Stability of Transformers under Layer Normalization: Sublayer Jacobians and Backpropagation

This module formalizes the block-Jacobian decompositions and backpropagation products from
Kelvin Kan et al., *Stability of Transformers under Layer Normalization* (`arXiv:2510.09904v2`):

1. **FFN and sublayer block Jacobians**: exact block-Jacobian decompositions for FFN sublayers
   and Pre-LN / Peri-LN Transformer blocks (`Δt = 1` and general `Δt`).
2. **Backpropagation products**: exact chain-rule backpropagation factorizations for arbitrary
   parameterized residual rollouts and Pre-LN / Peri-LN Transformer rollouts.

## Main declarations

- `Papers.«arxiv-2510.09904».ffnVecJac`, `Papers.«arxiv-2510.09904».hasFDerivAt_ffnVec`,
  `Papers.«arxiv-2510.09904».matrixTransposeJacobian_ffnMat`,
  `Papers.«arxiv-2510.09904».matrixTransposeJacobian_preLNAttn`,
  `Papers.«arxiv-2510.09904».matrixTransposeJacobian_preLNFFN`,
  `Papers.«arxiv-2510.09904».matrixTransposeJacobian_preLNBlockStepScaled`,
  `Papers.«arxiv-2510.09904».matrixTransposeJacobian_periLNAttn`,
  `Papers.«arxiv-2510.09904».matrixTransposeJacobian_periLNFFN`,
  `Papers.«arxiv-2510.09904».matrixTransposeJacobian_periLNBlockStepScaled`.
- `Papers.«arxiv-2510.09904».genRollout`, `Papers.«arxiv-2510.09904».genPrefix`,
  `Papers.«arxiv-2510.09904».backpropProduct`, `Papers.«arxiv-2510.09904».gradVec_genRollout`,
  `Papers.«arxiv-2510.09904».gradVec_residualRollout`,
  `Papers.«arxiv-2510.09904».gradVec_preLNRolloutScaled`,
  `Papers.«arxiv-2510.09904».gradVec_periLNRolloutScaled`.

## Source correspondence

- Section 4 (`\label{eq:backprop_grad}`, `\label{eq:gradient_product_theorem}`), Section 5
  (`\label{eq:gradient_product_improved}`), and Appendix J (`\label{eq:gradient_product_appendix}`):
  `backpropProduct`, `gradVec_genRollout`, `gradVec_residualRollout`,
  `gradVec_preLNRolloutScaled`, `gradVec_periLNRolloutScaled`, and the block-Jacobian formulas
  (following the 0-indexed product range `j = l + 1, …, D - 1` of
  `\label{eq:gradient_product_appendix}` rather than the 1-indexed lower limit `j = i + 1` in
  `\label{eq:gradient_product_theorem}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_09904

open scoped Matrix NNReal Matrix.Norms.Frobenius

private noncomputable def linMapCLM {d k : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun c ↦ ∑ r : Fin d, A c r • ContinuousLinearMap.proj r

@[simp] private lemma linMapCLM_apply {d k : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    (v : Fin d → ℝ) (c : Fin k) : linMapCLM A v c = (A *ᵥ v) c := by
  simp [linMapCLM, Matrix.mulVec, dotProduct]

/-! ### FFN Jacobian -/

section FFNJacobian

/-- Transpose-Jacobian matrix `W1ᵀ * diag(φ'(W1 *ᵥ x)) * W2ᵀ` of `ffnVec ffn` at `x`. -/
noncomputable def ffnVecJac {d d_ff : ℕ} (ffn : MatrixFFN d d_ff) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ffn.W1ᵀ * Matrix.diagonal (fun a ↦ deriv ffn.act ((ffn.W1 *ᵥ x) a)) * ffn.W2ᵀ

lemma ffnVecJac_def {d d_ff : ℕ} (ffn : MatrixFFN d d_ff) (x : Fin d → ℝ) :
    ffnVecJac ffn x =
      ffn.W1ᵀ * Matrix.diagonal (fun a ↦ deriv ffn.act ((ffn.W1 *ᵥ x) a)) * ffn.W2ᵀ := rfl

/-- Rescale `W1 ↦ c • W1` in `MatrixFFN`. -/
def MatrixFFN.scaleW1 {d d_ff : ℕ} (c : ℝ) (ffn : MatrixFFN d d_ff) : MatrixFFN d d_ff :=
  { ffn with W1 := c • ffn.W1 }

@[simp] lemma MatrixFFN.scaleW1_W1 {d d_ff : ℕ} (c : ℝ) (ffn : MatrixFFN d d_ff) :
    (ffn.scaleW1 c).W1 = c • ffn.W1 := rfl
@[simp] lemma MatrixFFN.scaleW1_W2 {d d_ff : ℕ} (c : ℝ) (ffn : MatrixFFN d d_ff) :
    (ffn.scaleW1 c).W2 = ffn.W2 := rfl
@[simp] lemma MatrixFFN.scaleW1_act {d d_ff : ℕ} (c : ℝ) (ffn : MatrixFFN d d_ff) :
    (ffn.scaleW1 c).act = ffn.act := rfl

/-- Rescale `W2 ↦ c • W2` in `MatrixFFN`. -/
def MatrixFFN.scaleW2 {d d_ff : ℕ} (c : ℝ) (ffn : MatrixFFN d d_ff) : MatrixFFN d d_ff :=
  { ffn with W2 := c • ffn.W2 }

@[simp] lemma MatrixFFN.scaleW2_W1 {d d_ff : ℕ} (c : ℝ) (ffn : MatrixFFN d d_ff) :
    (ffn.scaleW2 c).W1 = ffn.W1 := rfl
@[simp] lemma MatrixFFN.scaleW2_W2 {d d_ff : ℕ} (c : ℝ) (ffn : MatrixFFN d d_ff) :
    (ffn.scaleW2 c).W2 = c • ffn.W2 := rfl
@[simp] lemma MatrixFFN.scaleW2_act {d d_ff : ℕ} (c : ℝ) (ffn : MatrixFFN d d_ff) :
    (ffn.scaleW2 c).act = ffn.act := rfl

@[simp] theorem ffnVec_scaleW2 {d d_ff : ℕ} (c : ℝ) (ffn : MatrixFFN d d_ff) (x : Fin d → ℝ) :
    ffnVec (ffn.scaleW2 c) x = c • ffnVec ffn x := by
  ext r; simp [ffnVec_def, Matrix.smul_mulVec]

@[simp] theorem ffnMat_scaleW2 {d d_ff n : ℕ} (c : ℝ) (ffn : MatrixFFN d d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) : ffnMat (ffn.scaleW2 c) X = c • ffnMat ffn X := by
  ext r j; simp [ffnMat_def, ffnVec_apply, Matrix.smul_mulVec]

theorem hasFDerivAt_ffnVec {d d_ff : ℕ} (ffn : MatrixFFN d d_ff) (x : Fin d → ℝ)
    (hact : ∀ a : Fin d_ff, DifferentiableAt ℝ ffn.act ((ffn.W1 *ᵥ x) a)) :
    HasFDerivAt (ffnVec ffn) (transposeJacCLM (ffnVecJac ffn x)) x := by
  let L1 : (Fin d → ℝ) →L[ℝ] (Fin d_ff → ℝ) := linMapCLM ffn.W1
  let L2 : (Fin d_ff → ℝ) →L[ℝ] (Fin d → ℝ) := linMapCLM ffn.W2
  have h1 : HasFDerivAt (fun y : Fin d → ℝ ↦ ffn.W1 *ᵥ y) L1 x := by
    have hfun : (fun y : Fin d → ℝ ↦ ffn.W1 *ᵥ y) = L1 := by ext y a; simp [L1]
    rw [hfun]; exact L1.hasFDerivAt
  have hact_pi : HasFDerivAt (NeuralNetwork.multidimAct ffn.act)
      (ContinuousLinearMap.pi fun a : Fin d_ff ↦
        (deriv ffn.act ((ffn.W1 *ᵥ x) a)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d_ff ↦ ℝ) a)
      (ffn.W1 *ᵥ x) :=
    hasFDerivAt_pi.mpr fun a ↦ (hact a).hasDerivAt.comp_hasFDerivAt (ffn.W1 *ᵥ x)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d_ff ↦ ℝ) a).hasFDerivAt
  have hact_f : HasFDerivAt (NeuralNetwork.multidimAct ffn.act)
      (transposeJacCLM (Matrix.diagonal fun a ↦ deriv ffn.act ((ffn.W1 *ᵥ x) a)))
      (ffn.W1 *ᵥ x) := by
    refine hact_pi.congr_fderiv ?_
    refine (clm_eq_transposeJacCLM _).trans (congrArg transposeJacCLM ?_)
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [Pi.single_apply, hab, Ne.symm hab]
  have h2 := L2.hasFDerivAt.comp x (hact_f.comp x h1)
  have hfun : (L2 ∘ NeuralNetwork.multidimAct ffn.act ∘ ffn.W1.mulVec) = ffnVec ffn := by
    ext y r; simp [L2, ffnVec_apply]
  rw [hfun] at h2
  refine h2.congr_fderiv ?_
  refine (clm_eq_transposeJacCLM _).trans (congrArg transposeJacCLM ?_)
  ext r s
  simp only [Matrix.of_apply, ContinuousLinearMap.comp_apply, transposeJacCLM_apply,
    Matrix.diagonal_apply, L1, L2, linMapCLM_apply, Matrix.mulVec, dotProduct, ffnVecJac_def,
    Matrix.mul_apply, Matrix.transpose_apply, Pi.single_apply]
  have hL1 : ∀ b : Fin d_ff,
      (∑ i : Fin d, ffn.W1 b i * (if i = r then (1 : ℝ) else 0)) = ffn.W1 b r := fun b ↦ by simp
  simp_rw [hL1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc
    ffn.W2 s a * ∑ b : Fin d_ff, (if b = a then deriv ffn.act ((ffn.W1 *ᵥ x) b) else 0) *
        ffn.W1 b r
      = ffn.W2 s a * (deriv ffn.act ((ffn.W1 *ᵥ x) a) * ffn.W1 a r) := by simp
    _ = (∑ x_1 : Fin d_ff, ffn.W1 x_1 r *
          (if x_1 = a then deriv ffn.act ((ffn.W1 *ᵥ x) x_1) else 0)) * ffn.W2 s a := by
        simp; ring

theorem differentiableAt_ffnVec {d d_ff : ℕ} (ffn : MatrixFFN d d_ff) (x : Fin d → ℝ)
    (hact : ∀ a : Fin d_ff, DifferentiableAt ℝ ffn.act ((ffn.W1 *ᵥ x) a)) :
    DifferentiableAt ℝ (ffnVec ffn) x := (hasFDerivAt_ffnVec ffn x hact).differentiableAt

theorem transposeJacobian_ffnVec {d d_ff : ℕ} (ffn : MatrixFFN d d_ff) (x : Fin d → ℝ)
    (hact : ∀ a : Fin d_ff, DifferentiableAt ℝ ffn.act ((ffn.W1 *ᵥ x) a)) :
    transposeJacobian (ffnVec ffn) x = ffnVecJac ffn x :=
  hasFDerivAt_transposeJacobian_eq (hasFDerivAt_ffnVec ffn x hact)

theorem hasFDerivAt_vecMat_ffnMat {d d_ff n : ℕ} (ffn : MatrixFFN d d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff, DifferentiableAt ℝ ffn.act ((ffn.W1 *ᵥ colVec X j) a)) :
    HasFDerivAt (fun v ↦ vecMat (ffnMat ffn (unvecMat v)))
      (transposeJacCLM (blockDiagMat fun j ↦ ffnVecJac ffn (colVec X j))) (vecMat X) :=
  hasFDerivAt_vecMat_colWise (fun Y ↦ by ext r j; exact ffnMat_apply ffn Y r j)
    (fun j ↦ hasFDerivAt_ffnVec ffn (colVec X j) (hact j))

theorem differentiableAt_vecMat_ffnMat {d d_ff n : ℕ} (ffn : MatrixFFN d d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff, DifferentiableAt ℝ ffn.act ((ffn.W1 *ᵥ colVec X j) a)) :
    DifferentiableAt ℝ (fun v ↦ vecMat (ffnMat ffn (unvecMat v))) (vecMat X) :=
  (hasFDerivAt_vecMat_ffnMat ffn X hact).differentiableAt

theorem matrixTransposeJacobian_ffnMat {d d_ff n : ℕ} (ffn : MatrixFFN d d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff, DifferentiableAt ℝ ffn.act ((ffn.W1 *ᵥ colVec X j) a)) :
    matrixTransposeJacobian (ffnMat ffn) X =
      blockDiagMat (fun _ : Fin n ↦ ffn.W1ᵀ) *
        blockDiagMat (fun j ↦ Matrix.diagonal fun a ↦ deriv ffn.act ((ffn.W1 *ᵥ colVec X j) a)) *
        blockDiagMat (fun _ : Fin n ↦ ffn.W2ᵀ) := by
  rw [matrixTransposeJacobian_def, hasFDerivAt_transposeJacobianOf_eq
    (hasFDerivAt_vecMat_ffnMat ffn X hact)]
  simp only [blockDiagMat_mul, ffnVecJac_def]

end FFNJacobian

/-! ### Pre-LN and Peri-LN Sublayer Block Jacobians -/

section SublayerBlockJacobians

theorem hasFDerivAt_vecMat_preLNAttn {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps) :
    HasFDerivAt (fun v ↦ vecMat (preLNAttn eps blk (unvecMat v)))
      (transposeJacCLM
        (blockDiagMat (fun j ↦ layerNormJac eps blk.lnAttn.gain (colVec X j)) *
          blockMat (fun l j ↦ attnColJac blk.attn (layerNormAffineMat eps blk.lnAttn X) l j)))
      (vecMat X) := by
  have hcomp := (hasFDerivAt_vecMat_selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttn X)).comp
    (vecMat X) (hasFDerivAt_vecMat_layerNormMat hd blk.lnAttn X hpos)
  rw [← transposeJacCLM_mul] at hcomp; exact hcomp

theorem differentiableAt_vecMat_preLNAttn {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps) :
    DifferentiableAt ℝ (fun v ↦ vecMat (preLNAttn eps blk (unvecMat v))) (vecMat X) :=
  (hasFDerivAt_vecMat_preLNAttn hd blk X hpos).differentiableAt

theorem matrixTransposeJacobian_preLNAttn {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps) :
    matrixTransposeJacobian (preLNAttn eps blk) X =
      blockDiagMat (fun j ↦ layerNormJac eps blk.lnAttn.gain (colVec X j)) *
        blockMat (fun l j ↦ attnColJac blk.attn (layerNormAffineMat eps blk.lnAttn X) l j) := by
  rw [matrixTransposeJacobian_def, hasFDerivAt_transposeJacobianOf_eq
    (hasFDerivAt_vecMat_preLNAttn hd blk X hpos)]

theorem matrixTransposeJacobian_preLNBlockMidScaled {d k H d_ff n : ℕ} (hd : 0 < d)
    {dt eps : ℝ} (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps) :
    matrixTransposeJacobian (fun Y ↦ Y + dt • preLNAttn eps blk Y) X =
      1 + dt • matrixTransposeJacobian (preLNAttn eps blk) X := by
  have hfun : (fun Y : Matrix (Fin d) (Fin n) ℝ ↦ Y + dt • preLNAttn eps blk Y) =
      fun Y ↦ id Y + dt • preLNAttn eps blk Y := rfl
  rw [hfun, matrixTransposeJacobian_add differentiableAt_id
    ((differentiableAt_vecMat_preLNAttn hd blk X hpos).const_smul dt),
    matrixTransposeJacobian_id, matrixTransposeJacobian_const_smul]

theorem matrixTransposeJacobian_preLNBlockMid {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps) :
    matrixTransposeJacobian (preLNBlockMid eps blk) X =
      1 + matrixTransposeJacobian (preLNAttn eps blk) X := by
  have hfun : preLNBlockMid eps blk = fun Y : Matrix (Fin d) (Fin n) ℝ ↦
      id Y + preLNAttn eps blk Y := rfl
  rw [hfun, matrixTransposeJacobian_add differentiableAt_id
    (differentiableAt_vecMat_preLNAttn hd blk X hpos), matrixTransposeJacobian_id]

theorem hasFDerivAt_vecMat_preLNFFN {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFN X) j) a)) :
    HasFDerivAt (fun v ↦ vecMat (preLNFFN eps blk (unvecMat v)))
      (transposeJacCLM
        (blockDiagMat (fun j ↦ layerNormJac eps blk.lnFFN.gain (colVec X j)) *
          blockDiagMat (fun j ↦ ffnVecJac blk.ffn (colVec (layerNormAffineMat eps blk.lnFFN X) j))))
      (vecMat X) := by
  have hcomp := (hasFDerivAt_vecMat_ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFN X) hact).comp
    (vecMat X) (hasFDerivAt_vecMat_layerNormMat hd blk.lnFFN X hpos)
  rw [← transposeJacCLM_mul] at hcomp; exact hcomp

theorem differentiableAt_vecMat_preLNFFN {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFN X) j) a)) :
    DifferentiableAt ℝ (fun v ↦ vecMat (preLNFFN eps blk (unvecMat v))) (vecMat X) :=
  (hasFDerivAt_vecMat_preLNFFN hd blk X hpos hact).differentiableAt

theorem matrixTransposeJacobian_preLNFFN {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFN X) j) a)) :
    matrixTransposeJacobian (preLNFFN eps blk) X =
      blockDiagMat (fun j ↦ layerNormJac eps blk.lnFFN.gain (colVec X j)) *
        blockDiagMat (fun _ : Fin n ↦ blk.ffn.W1ᵀ) *
        blockDiagMat (fun j ↦ Matrix.diagonal fun a ↦
          deriv blk.ffn.act ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFN X) j) a)) *
        blockDiagMat (fun _ : Fin n ↦ blk.ffn.W2ᵀ) := by
  rw [matrixTransposeJacobian_def, hasFDerivAt_transposeJacobianOf_eq
    (hasFDerivAt_vecMat_preLNFFN hd blk X hpos hact)]
  simp only [blockDiagMat_mul, ffnVecJac_def, Matrix.mul_assoc]

theorem differentiableAt_vecMat_preLNBlockStepScaled {d k H d_ff n : ℕ} (hd : 0 < d)
    {dt eps : ℝ} (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposX : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hposU : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (X + dt • preLNAttn eps blk X) j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ
          colVec (layerNormAffineMat eps blk.lnFFN (X + dt • preLNAttn eps blk X)) j) a)) :
    DifferentiableAt ℝ (fun v ↦ vecMat (preLNBlockStepScaled dt eps blk (unvecMat v)))
      (vecMat X) := by
  have h1 : DifferentiableAt ℝ
      (fun v ↦ vecMat (unvecMat v + dt • preLNAttn eps blk (unvecMat v))) (vecMat X) :=
    differentiableAt_id.add ((differentiableAt_vecMat_preLNAttn hd blk X hposX).const_smul dt)
  have h2 : DifferentiableAt ℝ
      (fun w ↦ vecMat (unvecMat w + dt • preLNFFN eps blk (unvecMat w)))
      (vecMat (X + dt • preLNAttn eps blk X)) :=
    differentiableAt_id.add ((differentiableAt_vecMat_preLNFFN hd blk _ hposU hact).const_smul dt)
  exact h2.comp (vecMat X) h1

theorem matrixTransposeJacobian_preLNBlockStepScaled {d k H d_ff n : ℕ} (hd : 0 < d)
    {dt eps : ℝ} (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposX : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hposU : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (X + dt • preLNAttn eps blk X) j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ
          colVec (layerNormAffineMat eps blk.lnFFN (X + dt • preLNAttn eps blk X)) j) a)) :
    matrixTransposeJacobian (preLNBlockStepScaled dt eps blk) X =
      (1 + dt • matrixTransposeJacobian (preLNAttn eps blk) X) *
        (1 + dt • matrixTransposeJacobian (preLNFFN eps blk) (X + dt • preLNAttn eps blk X)) := by
  let g1 : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ :=
    fun Y ↦ Y + dt • preLNAttn eps blk Y
  let g2 : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ :=
    fun U ↦ U + dt • preLNFFN eps blk U
  have hg1 : DifferentiableAt ℝ (fun v ↦ vecMat (g1 (unvecMat v))) (vecMat X) :=
    differentiableAt_id.add ((differentiableAt_vecMat_preLNAttn hd blk X hposX).const_smul dt)
  have hffn := differentiableAt_vecMat_preLNFFN hd blk (g1 X) hposU hact
  have hg2 : DifferentiableAt ℝ (fun w ↦ vecMat (g2 (unvecMat w))) (vecMat (g1 X)) :=
    differentiableAt_id.add (hffn.const_smul dt)
  have hg2_fun : g2 = fun U ↦ id U + dt • preLNFFN eps blk U := rfl
  rw [show preLNBlockStepScaled dt eps blk = g2 ∘ g1 from rfl,
    matrixTransposeJacobian_comp hg2 hg1,
    matrixTransposeJacobian_preLNBlockMidScaled hd blk X hposX]
  congr 1
  rw [hg2_fun, matrixTransposeJacobian_add differentiableAt_id (hffn.const_smul dt),
    matrixTransposeJacobian_id, matrixTransposeJacobian_const_smul]

theorem matrixTransposeJacobian_preLNBlockStep {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposX : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hposU : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (preLNBlockMid eps blk X) j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFN (preLNBlockMid eps blk X)) j) a)) :
    matrixTransposeJacobian (preLNBlockStep eps blk) X =
      (1 + matrixTransposeJacobian (preLNAttn eps blk) X) *
        (1 + matrixTransposeJacobian (preLNFFN eps blk) (preLNBlockMid eps blk X)) := by
  have hmid : ∀ Y : Matrix (Fin d) (Fin n) ℝ,
      Y + (1 : ℝ) • preLNAttn eps blk Y = preLNBlockMid eps blk Y := fun Y ↦ by
    rw [one_smul, preLNBlockMid_def]
  have hstep : preLNBlockStep (n := n) eps blk = preLNBlockStepScaled (n := n) 1 eps blk := by
    funext Y
    change preLNBlockStep eps blk Y =
      (Y + (1 : ℝ) • preLNAttn eps blk Y) +
        (1 : ℝ) • preLNFFN eps blk (Y + (1 : ℝ) • preLNAttn eps blk Y)
    rw [preLNBlockStep_def, hmid Y, one_smul]
  rw [hstep, matrixTransposeJacobian_preLNBlockStepScaled hd blk X hposX (hmid X ▸ hposU)
    (hmid X ▸ hact), hmid X, one_smul, one_smul]

theorem hasFDerivAt_vecMat_periLNAttn {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposIn : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hposOut : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X)) j) + eps) :
    HasFDerivAt (fun v ↦ vecMat (periLNAttn eps blk (unvecMat v)))
      (transposeJacCLM
        (blockDiagMat (fun j ↦ layerNormJac eps blk.lnAttnIn.gain (colVec X j)) *
          blockMat (fun l j ↦ attnColJac blk.attn (layerNormAffineMat eps blk.lnAttnIn X) l j) *
          blockDiagMat (fun j ↦ layerNormJac eps blk.lnAttnOut.gain
            (colVec (selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X)) j))))
      (vecMat X) := by
  let Z := selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X)
  have h1 := hasFDerivAt_vecMat_layerNormMat hd blk.lnAttnIn X hposIn
  have h2 := hasFDerivAt_vecMat_selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X)
  have h3 := hasFDerivAt_vecMat_layerNormMat hd blk.lnAttnOut Z hposOut
  have h12 := h2.comp (vecMat X) h1
  rw [← transposeJacCLM_mul] at h12
  have h123 := h3.comp (vecMat X) h12
  rw [← transposeJacCLM_mul] at h123
  exact h123

theorem differentiableAt_vecMat_periLNAttn {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposIn : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hposOut : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X)) j) + eps) :
    DifferentiableAt ℝ (fun v ↦ vecMat (periLNAttn eps blk (unvecMat v))) (vecMat X) :=
  (hasFDerivAt_vecMat_periLNAttn hd blk X hposIn hposOut).differentiableAt

theorem matrixTransposeJacobian_periLNAttn {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposIn : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hposOut : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X)) j) + eps) :
    matrixTransposeJacobian (periLNAttn eps blk) X =
      blockDiagMat (fun j ↦ layerNormJac eps blk.lnAttnIn.gain (colVec X j)) *
        blockMat (fun l j ↦ attnColJac blk.attn (layerNormAffineMat eps blk.lnAttnIn X) l j) *
        blockDiagMat (fun j ↦ layerNormJac eps blk.lnAttnOut.gain
          (colVec (selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X)) j)) := by
  rw [matrixTransposeJacobian_def, hasFDerivAt_transposeJacobianOf_eq
    (hasFDerivAt_vecMat_periLNAttn hd blk X hposIn hposOut)]

theorem matrixTransposeJacobian_periLNBlockMid {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposIn : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hposOut : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X)) j) + eps) :
    matrixTransposeJacobian (periLNBlockMid eps blk) X =
      1 + matrixTransposeJacobian (periLNAttn eps blk) X := by
  have hfun : periLNBlockMid eps blk = fun Y : Matrix (Fin d) (Fin n) ℝ ↦
      id Y + periLNAttn eps blk Y := rfl
  rw [hfun, matrixTransposeJacobian_add differentiableAt_id
    (differentiableAt_vecMat_periLNAttn hd blk X hposIn hposOut), matrixTransposeJacobian_id]

theorem hasFDerivAt_vecMat_periLNFFN {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposIn : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFNIn X) j) a))
    (hposOut : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFNIn X)) j) + eps) :
    HasFDerivAt (fun v ↦ vecMat (periLNFFN eps blk (unvecMat v)))
      (transposeJacCLM
        (blockDiagMat (fun j ↦ layerNormJac eps blk.lnFFNIn.gain (colVec X j)) *
          blockDiagMat
            (fun j ↦ ffnVecJac blk.ffn (colVec (layerNormAffineMat eps blk.lnFFNIn X) j)) *
          blockDiagMat (fun j ↦ layerNormJac eps blk.lnFFNOut.gain
            (colVec (ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFNIn X)) j))))
      (vecMat X) := by
  let Z := ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFNIn X)
  have h1 := hasFDerivAt_vecMat_layerNormMat hd blk.lnFFNIn X hposIn
  have h2 := hasFDerivAt_vecMat_ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFNIn X) hact
  have h3 := hasFDerivAt_vecMat_layerNormMat hd blk.lnFFNOut Z hposOut
  have h12 := h2.comp (vecMat X) h1
  rw [← transposeJacCLM_mul] at h12
  have h123 := h3.comp (vecMat X) h12
  rw [← transposeJacCLM_mul] at h123
  exact h123

theorem differentiableAt_vecMat_periLNFFN {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposIn : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFNIn X) j) a))
    (hposOut : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFNIn X)) j) + eps) :
    DifferentiableAt ℝ (fun v ↦ vecMat (periLNFFN eps blk (unvecMat v))) (vecMat X) :=
  (hasFDerivAt_vecMat_periLNFFN hd blk X hposIn hact hposOut).differentiableAt

theorem matrixTransposeJacobian_periLNFFN {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposIn : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFNIn X) j) a))
    (hposOut : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFNIn X)) j) + eps) :
    matrixTransposeJacobian (periLNFFN eps blk) X =
      blockDiagMat (fun j ↦ layerNormJac eps blk.lnFFNIn.gain (colVec X j)) *
        blockDiagMat (fun _ : Fin n ↦ blk.ffn.W1ᵀ) *
        blockDiagMat (fun j ↦ Matrix.diagonal fun a ↦
          deriv blk.ffn.act ((blk.ffn.W1 *ᵥ colVec (layerNormAffineMat eps blk.lnFFNIn X) j) a)) *
        blockDiagMat (fun _ : Fin n ↦ blk.ffn.W2ᵀ) *
        blockDiagMat (fun j ↦ layerNormJac eps blk.lnFFNOut.gain
          (colVec (ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFNIn X)) j)) := by
  rw [matrixTransposeJacobian_def, hasFDerivAt_transposeJacobianOf_eq
    (hasFDerivAt_vecMat_periLNFFN hd blk X hposIn hact hposOut)]
  simp only [blockDiagMat_mul, ffnVecJac_def, Matrix.mul_assoc]

theorem differentiableAt_vecMat_periLNBlockStepScaled {d k H d_ff n : ℕ} (hd : 0 < d)
    {dt eps : ℝ} (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposInX : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hposOutX : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X)) j) + eps)
    (hposInU : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (X + dt • periLNAttn eps blk X) j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ
          colVec (layerNormAffineMat eps blk.lnFFNIn (X + dt • periLNAttn eps blk X)) j) a))
    (hposOutU : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (ffnMat blk.ffn
          (layerNormAffineMat eps blk.lnFFNIn (X + dt • periLNAttn eps blk X))) j) +
        eps) :
    DifferentiableAt ℝ (fun v ↦ vecMat (periLNBlockStepScaled dt eps blk (unvecMat v)))
      (vecMat X) := by
  have h1 : DifferentiableAt ℝ
      (fun v ↦ vecMat (unvecMat v + dt • periLNAttn eps blk (unvecMat v))) (vecMat X) :=
    differentiableAt_id.add
      ((differentiableAt_vecMat_periLNAttn hd blk X hposInX hposOutX).const_smul dt)
  have h2 : DifferentiableAt ℝ
      (fun w ↦ vecMat (unvecMat w + dt • periLNFFN eps blk (unvecMat w)))
      (vecMat (X + dt • periLNAttn eps blk X)) :=
    differentiableAt_id.add
      ((differentiableAt_vecMat_periLNFFN hd blk _ hposInU hact hposOutU).const_smul dt)
  exact h2.comp (vecMat X) h1

theorem matrixTransposeJacobian_periLNBlockStepScaled {d k H d_ff n : ℕ} (hd : 0 < d)
    {dt eps : ℝ} (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposInX : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hposOutX : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X)) j) + eps)
    (hposInU : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (X + dt • periLNAttn eps blk X) j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ
          colVec (layerNormAffineMat eps blk.lnFFNIn (X + dt • periLNAttn eps blk X)) j) a))
    (hposOutU : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (ffnMat blk.ffn
          (layerNormAffineMat eps blk.lnFFNIn (X + dt • periLNAttn eps blk X))) j) +
        eps) :
    matrixTransposeJacobian (periLNBlockStepScaled dt eps blk) X =
      (1 + dt • matrixTransposeJacobian (periLNAttn eps blk) X) *
        (1 + dt • matrixTransposeJacobian (periLNFFN eps blk)
          (X + dt • periLNAttn eps blk X)) := by
  let g1 : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ :=
    fun Y ↦ Y + dt • periLNAttn eps blk Y
  let g2 : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ :=
    fun U ↦ U + dt • periLNFFN eps blk U
  have h1d := differentiableAt_vecMat_periLNAttn hd blk X hposInX hposOutX
  have hffn := differentiableAt_vecMat_periLNFFN hd blk (g1 X) hposInU hact hposOutU
  have hg1 : DifferentiableAt ℝ (fun v ↦ vecMat (g1 (unvecMat v))) (vecMat X) :=
    differentiableAt_id.add (h1d.const_smul dt)
  have hg2 : DifferentiableAt ℝ (fun w ↦ vecMat (g2 (unvecMat w))) (vecMat (g1 X)) :=
    differentiableAt_id.add (hffn.const_smul dt)
  have hg1_fun : g1 = fun Y ↦ id Y + dt • periLNAttn eps blk Y := rfl
  have hg2_fun : g2 = fun U ↦ id U + dt • periLNFFN eps blk U := rfl
  rw [show periLNBlockStepScaled dt eps blk = g2 ∘ g1 from rfl,
    matrixTransposeJacobian_comp hg2 hg1]
  have h1 : matrixTransposeJacobian g1 X =
      1 + dt • matrixTransposeJacobian (periLNAttn eps blk) X := by
    rw [hg1_fun, matrixTransposeJacobian_add differentiableAt_id (h1d.const_smul dt),
      matrixTransposeJacobian_id, matrixTransposeJacobian_const_smul]
  have h2 : matrixTransposeJacobian g2 (g1 X) =
      1 + dt • matrixTransposeJacobian (periLNFFN eps blk) (g1 X) := by
    rw [hg2_fun, matrixTransposeJacobian_add differentiableAt_id (hffn.const_smul dt),
      matrixTransposeJacobian_id, matrixTransposeJacobian_const_smul]
  rw [h1, h2]

theorem matrixTransposeJacobian_periLNBlockStep {d k H d_ff n : ℕ} (hd : 0 < d) {eps : ℝ}
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ)
    (hposInX : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps)
    (hposOutX : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X)) j) + eps)
    (hposInU : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar (colVec (periLNBlockMid eps blk X) j) + eps)
    (hact : ∀ j : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ blk.ffn.act
        ((blk.ffn.W1 *ᵥ
          colVec (layerNormAffineMat eps blk.lnFFNIn (periLNBlockMid eps blk X)) j) a))
    (hposOutU : ∀ j : Fin n,
      0 < NeuralNetwork.coordVar
        (colVec (ffnMat blk.ffn
          (layerNormAffineMat eps blk.lnFFNIn (periLNBlockMid eps blk X))) j) + eps) :
    matrixTransposeJacobian (periLNBlockStep eps blk) X =
      (1 + matrixTransposeJacobian (periLNAttn eps blk) X) *
        (1 + matrixTransposeJacobian (periLNFFN eps blk) (periLNBlockMid eps blk X)) := by
  have hmid : ∀ Y : Matrix (Fin d) (Fin n) ℝ,
      Y + (1 : ℝ) • periLNAttn eps blk Y = periLNBlockMid eps blk Y := fun Y ↦ by
    rw [one_smul, periLNBlockMid_def]
  have hstep : periLNBlockStep (n := n) eps blk = periLNBlockStepScaled (n := n) 1 eps blk := by
    funext Y
    change periLNBlockStep eps blk Y =
      (Y + (1 : ℝ) • periLNAttn eps blk Y) +
        (1 : ℝ) • periLNFFN eps blk (Y + (1 : ℝ) • periLNAttn eps blk Y)
    rw [periLNBlockStep_def, hmid Y, one_smul]
  rw [hstep, matrixTransposeJacobian_periLNBlockStepScaled hd blk X hposInX hposOutX
    (hmid X ▸ hposInU) (hmid X ▸ hact) (hmid X ▸ hposOutU), hmid X, one_smul, one_smul]

end SublayerBlockJacobians

/-! ### Backpropagation Product `(eq:backprop_grad)` & `(eq:gradient_product_improved)` -/

section BackpropProduct

/-- Forward composition of parameterized transition steps `step (blocks j) : α → α`. -/
def genRollout {α β : Type*} (step : β → α → α) : ∀ {D : ℕ}, (Fin D → β) → α → α
  | 0, _, x0 => x0
  | D + 1, blocks, x0 =>
      step (blocks (Fin.last D)) (genRollout step (fun i : Fin D ↦ blocks i.castSucc) x0)

/-- Suffix rollout starting from step index `k ≤ D` up to `D`. -/
def genSuffix {α β : Type*} (step : β → α → α) {D : ℕ} (blocks : Fin D → β) : ℕ → α → α
  | k, x => if hk : k < D then genSuffix step blocks (k + 1) (step (blocks ⟨k, hk⟩) x) else x
termination_by k => D - k

/-- Prefix state at depth `k ≤ D` of `genRollout step blocks x0`. -/
def genPrefix {α β : Type*} (step : β → α → α) {D : ℕ} (blocks : Fin D → β) (x0 : α) :
    ℕ → α
  | 0 => x0
  | k + 1 =>
      if hk : k < D then step (blocks ⟨k, hk⟩) (genPrefix step blocks x0 k)
      else genPrefix step blocks x0 k

private lemma genSuffix_ge {α β : Type*} (step : β → α → α) {D : ℕ}
    (blocks : Fin D → β) {k : ℕ} (hk : D ≤ k) (x : α) :
    genSuffix step blocks k x = x := by rw [genSuffix]; simp [Nat.not_lt.mpr hk]

private lemma genSuffix_lt {α β : Type*} (step : β → α → α) {D : ℕ}
    (blocks : Fin D → β) {k : ℕ} (hk : k < D) (x : α) :
    genSuffix step blocks k x = genSuffix step blocks (k + 1) (step (blocks ⟨k, hk⟩) x) := by
  rw [genSuffix]; simp [hk]

private lemma genRollout_eq_genPrefix {α β : Type*} (step : β → α → α) :
    ∀ {D : ℕ} (blocks : Fin D → β) (x0 : α), genRollout step blocks x0 = genPrefix step blocks x0 D
  | 0, _, _ => rfl
  | D + 1, blocks, x0 => by
      have ih := genRollout_eq_genPrefix step (fun i : Fin D ↦ blocks i.castSucc) x0
      have hpre : ∀ k ≤ D, genPrefix step (fun i : Fin D ↦ blocks i.castSucc) x0 k =
          genPrefix step blocks x0 k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          have hk' : k < D := hk
          have hk1 : k < D + 1 := Nat.lt_succ_of_lt hk'
          simp only [genPrefix, hk', hk1, ↓reduceDIte, ihk hk'.le]; rfl
      rw [genRollout, ih, hpre D le_rfl]; simp [genPrefix, Nat.lt_succ_self D, Fin.last]

private lemma genPrefix_update_lt {α β : Type*} (step : β → α → α)
    {D : ℕ} (blocks : Fin D → β) (l : Fin D) (b : β) (x0 : α) :
    ∀ k ≤ l.val, genPrefix step (Function.update blocks l b) x0 k = genPrefix step blocks x0 k
  | 0, _ => rfl
  | k + 1, hk => by
      have hkD : k < D := lt_trans (Nat.lt_of_succ_le hk) l.isLt
      have hne : (⟨k, hkD⟩ : Fin D) ≠ l := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [genPrefix, hkD, hne, genPrefix_update_lt step blocks l b x0 k (Nat.le_of_lt hk)]

private lemma genSuffix_eq_of_eq_ge {α β : Type*} (step : β → α → α) {D : ℕ}
    (blocks₁ blocks₂ : Fin D → β)
    (k : ℕ) (heq : ∀ j : Fin D, k ≤ j.val → blocks₁ j = blocks₂ j) (x : α) :
    genSuffix step blocks₁ k x = genSuffix step blocks₂ k x := by
  by_cases hk : k < D
  · rw [genSuffix_lt step blocks₁ hk, genSuffix_lt step blocks₂ hk, heq ⟨k, hk⟩ le_rfl,
      genSuffix_eq_of_eq_ge step blocks₁ blocks₂ (k + 1)
        (fun j hj ↦ heq j (Nat.le_trans (Nat.le_succ k) hj))]
  · rw [genSuffix_ge step blocks₁ (Nat.not_lt.mp hk),
      genSuffix_ge step blocks₂ (Nat.not_lt.mp hk)]
termination_by D - k

private lemma genSuffix_genPrefix {α β : Type*} (step : β → α → α) {D : ℕ}
    (blocks : Fin D → β) (x0 : α) (k : ℕ) (hk : k ≤ D) :
    genSuffix step blocks k (genPrefix step blocks x0 k) = genRollout step blocks x0 := by
  by_cases hlt : k < D
  · rw [genSuffix_lt step blocks hlt,
      show step (blocks ⟨k, hlt⟩) (genPrefix step blocks x0 k) =
        genPrefix step blocks x0 (k + 1) by simp [genPrefix, hlt]]
    exact genSuffix_genPrefix step blocks x0 (k + 1) hlt
  · have hEq : k = D := Nat.le_antisymm hk (Nat.not_lt.mp hlt)
    subst hEq; rw [genSuffix_ge step blocks le_rfl, genRollout_eq_genPrefix]
termination_by D - k

theorem genRollout_update {α β : Type*} (step : β → α → α) {D : ℕ}
    (blocks : Fin D → β) (l : Fin D) (b : β) (x0 : α) :
    genRollout step (Function.update blocks l b) x0 =
      genSuffix step blocks (l.val + 1) (step b (genPrefix step blocks x0 l.val)) := by
  have h1 := (genSuffix_genPrefix step (Function.update blocks l b) x0 (l.val + 1) l.isLt).symm
  have hp : genPrefix step (Function.update blocks l b) x0 (l.val + 1) =
      step b (genPrefix step blocks x0 l.val) := by
    simp [genPrefix, l.isLt, genPrefix_update_lt step blocks l b x0 l.val le_rfl]
  have hs : genSuffix step (Function.update blocks l b) (l.val + 1) =
      genSuffix step blocks (l.val + 1) := by
    funext x
    refine genSuffix_eq_of_eq_ge step (Function.update blocks l b) blocks (l.val + 1)
      (fun j hj ↦ ?_) x
    have hne : j ≠ l := fun h ↦ by subst h; omega
    simp [hne]
  rw [h1, hp, hs]

/-- Backpropagation product `J_{l:D} = ∏_{j = l+1}^{D-1} J_j` in forward layer order. -/
noncomputable def backpropProduct {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}
    (J : Fin D → Matrix ι ι ℝ) (l : ℕ) : Matrix ι ι ℝ :=
  (List.ofFn fun t : Fin (D - (l + 1)) ↦ J ⟨l + 1 + t.val, by omega⟩).prod

private lemma list_ofFn_congr {α : Type*} {n m : ℕ} (h : n = m)
    (f : Fin n → α) (g : Fin m → α) (hfg : ∀ (i : ℕ) (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) :
    List.ofFn f = List.ofFn g := by
  subst h; exact congrArg List.ofFn (funext fun i ↦ hfg i.val i.isLt)

private lemma backpropProduct_eq_mul_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}
    (J : Fin D → Matrix ι ι ℝ) {k : ℕ} (hk : k < D) :
    (List.ofFn fun t : Fin (D - k) ↦ J ⟨k + t.val, by omega⟩).prod =
      J ⟨k, hk⟩ *
        (List.ofFn fun t : Fin (D - (k + 1)) ↦ J ⟨k + 1 + t.val, by omega⟩).prod := by
  have h1 : (List.ofFn fun t : Fin (D - k) ↦ J ⟨k + t.val, by omega⟩) =
      List.ofFn fun t : Fin ((D - (k + 1)) + 1) ↦ J ⟨k + t.val, by omega⟩ :=
    list_ofFn_congr (by omega) _ _ fun i hi ↦ rfl
  rw [h1, List.ofFn_succ, List.prod_cons]
  congr 1; congr 1
  exact list_ofFn_congr rfl _ _ fun i hi ↦ congrArg J (Fin.ext (by dsimp; omega))

private theorem transposeJacobian_genSuffix {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}
    {β : Type*} (step : β → (ι → ℝ) → (ι → ℝ)) (blocks : Fin D → β) (x0 : ι → ℝ)
    (hdiff : ∀ j : Fin D, DifferentiableAt ℝ (step (blocks j)) (genPrefix step blocks x0 j.val))
    (k : ℕ) (hk : k ≤ D) :
    DifferentiableAt ℝ (genSuffix step blocks k) (genPrefix step blocks x0 k) ∧
      transposeJacobianOf (genSuffix step blocks k) (genPrefix step blocks x0 k) =
        (List.ofFn fun t : Fin (D - k) ↦
          transposeJacobianOf (step (blocks ⟨k + t.val, by omega⟩))
            (genPrefix step blocks x0 (k + t.val))).prod := by
  by_cases hlt : k < D
  · have hstep_diff := hdiff ⟨k, hlt⟩
    have hpre_eq : step (blocks ⟨k, hlt⟩) (genPrefix step blocks x0 k) =
        genPrefix step blocks x0 (k + 1) := by simp [genPrefix, hlt]
    have ih := transposeJacobian_genSuffix step blocks x0 hdiff (k + 1) hlt
    have hsuf_eq : genSuffix step blocks k =
        (genSuffix step blocks (k + 1)) ∘ step (blocks ⟨k, hlt⟩) := by
      funext y; exact genSuffix_lt step blocks hlt y
    rw [hsuf_eq]
    have ih1 : DifferentiableAt ℝ (genSuffix step blocks (k + 1))
        (step (blocks ⟨k, hlt⟩) (genPrefix step blocks x0 k)) := hpre_eq ▸ ih.1
    refine ⟨ih1.comp _ hstep_diff, ?_⟩
    rw [transposeJacobianOf_comp ih1 hstep_diff, hpre_eq, ih.2]
    exact (backpropProduct_eq_mul_of_lt
      (fun j ↦ transposeJacobianOf (step (blocks j)) (genPrefix step blocks x0 j.val)) hlt).symm
  · have hEq : k = D := Nat.le_antisymm hk (Nat.not_lt.mp hlt)
    subst k
    have hsuf_eq : genSuffix step blocks D = id := by
      funext y; exact genSuffix_ge step blocks le_rfl y
    rw [hsuf_eq]; refine ⟨differentiableAt_id, ?_⟩
    rw [transposeJacobianOf_id]; simp
termination_by D - k

/-- Exact chain-rule backpropagation factorization `(eq:backprop_grad)` /
`(eq:gradient_product_appendix)` for any parameterized transition rollout `genRollout`. -/
theorem gradVec_genRollout {ι : Type*} [Fintype ι] [DecidableEq ι] {D p : ℕ} {β : Type*}
    (step : β → (ι → ℝ) → (ι → ℝ)) (blocks : Fin D → β) (l : Fin D)
    (bParam : (Fin p → ℝ) → β) (G : (ι → ℝ) → ℝ) (x0 : ι → ℝ) (θ0 : Fin p → ℝ)
    (hb : bParam θ0 = blocks l)
    (hstep_l : DifferentiableAt ℝ (fun θ ↦ step (bParam θ) (genPrefix step blocks x0 l.val)) θ0)
    (hdiff : ∀ j : Fin D, DifferentiableAt ℝ (step (blocks j)) (genPrefix step blocks x0 j.val))
    (hG : DifferentiableAt ℝ G (genRollout step blocks x0)) :
    gradVec (fun θ ↦ G (genRollout step (Function.update blocks l (bParam θ)) x0)) θ0 =
      transposeJacobianOf (fun θ ↦ step (bParam θ) (genPrefix step blocks x0 l.val)) θ0 *ᵥ
        (backpropProduct
          (fun j ↦ transposeJacobianOf (step (blocks j)) (genPrefix step blocks x0 j.val)) l.val *ᵥ
          gradVecOf G (genRollout step blocks x0)) := by
  let x_l1 := genPrefix step blocks x0 (l.val + 1)
  have hx_l1 : step (bParam θ0) (genPrefix step blocks x0 l.val) = x_l1 := by
    rw [hb]; simp [x_l1, genPrefix, l.isLt]
  have hsuf := transposeJacobian_genSuffix step blocks x0 hdiff (l.val + 1) l.isLt
  have hsuf_at : genSuffix step blocks (l.val + 1) x_l1 = genRollout step blocks x0 :=
    genSuffix_genPrefix step blocks x0 (l.val + 1) l.isLt
  have hcomp_fun :
      (fun θ ↦ G (genRollout step (Function.update blocks l (bParam θ)) x0)) =
        (G ∘ genSuffix step blocks (l.val + 1)) ∘
          fun θ ↦ step (bParam θ) (genPrefix step blocks x0 l.val) := by
    ext θ; simp [genRollout_update]
  have hG_at : DifferentiableAt ℝ G (genSuffix step blocks (l.val + 1) x_l1) := hsuf_at ▸ hG
  have hGsuf_diff : DifferentiableAt ℝ (G ∘ genSuffix step blocks (l.val + 1))
      (step (bParam θ0) (genPrefix step blocks x0 l.val)) :=
    hx_l1 ▸ (hG_at.comp x_l1 hsuf.1)
  change gradVecOf (fun θ ↦ G (genRollout step (Function.update blocks l (bParam θ)) x0)) θ0 = _
  rw [hcomp_fun,
    gradVecOf_comp (f := fun θ ↦ step (bParam θ) (genPrefix step blocks x0 l.val))
      (g := G ∘ genSuffix step blocks (l.val + 1)) hGsuf_diff hstep_l,
    hx_l1, gradVecOf_comp (f := genSuffix step blocks (l.val + 1)) (g := G) hG_at hsuf.1,
    hsuf_at, hsuf.2]
  rfl

/-- Exact backpropagation factorization `(eq:gradient_product_improved)` for residual rollouts
`x_{j+1} = x_j + dt • f_j(x_j)`. -/
theorem gradVec_residualRollout {m D p : ℕ} (dt : ℝ)
    (f : Fin D → (Fin m → ℝ) → (Fin m → ℝ)) (l : Fin D)
    (f_l : (Fin p → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (G : (Fin m → ℝ) → ℝ) (x0 : Fin m → ℝ) (θ0 : Fin p → ℝ)
    (hf_l : f_l θ0 = f l)
    (hstep_l : DifferentiableAt ℝ
      (fun θ ↦ genPrefix (fun g x ↦ x + dt • g x) f x0 l.val +
        dt • f_l θ (genPrefix (fun g x ↦ x + dt • g x) f x0 l.val)) θ0)
    (hdiff : ∀ j : Fin D,
      DifferentiableAt ℝ (f j) (genPrefix (fun g x ↦ x + dt • g x) f x0 j.val))
    (hG : DifferentiableAt ℝ G (genRollout (fun g x ↦ x + dt • g x) f x0)) :
    let step : ((Fin m → ℝ) → (Fin m → ℝ)) → (Fin m → ℝ) → (Fin m → ℝ) :=
      fun g x ↦ x + dt • g x
    let x_seq := genPrefix step f x0
    gradVec (fun θ ↦ G (genRollout step (Function.update f l (f_l θ)) x0)) θ0 =
      transposeJacobian (fun θ ↦ step (f_l θ) (x_seq l.val)) θ0 *ᵥ
        (backpropProduct
          (fun j ↦ 1 + dt • transposeJacobian (f j) (x_seq j.val)) l.val *ᵥ
          gradVec G (genRollout step f x0)) := by
  intro step x_seq
  have hstep_diff : ∀ j : Fin D, DifferentiableAt ℝ (step (f j)) (x_seq j.val) := fun j ↦
    differentiableAt_id.add ((hdiff j).const_smul dt)
  have hjac : ∀ j : Fin D,
      transposeJacobian (step (f j)) (x_seq j.val) =
        1 + dt • transposeJacobian (f j) (x_seq j.val) := by
    intro j
    have hfun : step (f j) = fun y ↦ id y + (fun z ↦ dt • f j z) y := rfl
    rw [hfun, transposeJacobian_add (f := id) (g := fun z ↦ dt • f j z)
      differentiableAt_id ((hdiff j).const_smul dt),
      transposeJacobian_id, transposeJacobian_const_smul]
  have hres := gradVec_genRollout step f l f_l G x0 θ0 hf_l hstep_l hstep_diff hG
  change gradVec (fun θ ↦ G (genRollout step (Function.update f l (f_l θ)) x0)) θ0 =
    transposeJacobian (fun θ ↦ step (f_l θ) (x_seq l.val)) θ0 *ᵥ
      (backpropProduct
        (fun j ↦ transposeJacobian (step (f j)) (x_seq j.val)) l.val *ᵥ
        gradVec G (genRollout step f x0)) at hres
  simp_rw [hjac] at hres
  exact hres

/-- Matrix-state prefix for `Δt`-scaled Pre-LN rollouts. -/
noncomputable def preLNPrefixScaled {d k H d_ff n D : ℕ} (dt eps : ℝ)
    (blocks : Fin D → PreLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ)
    (j : ℕ) : Matrix (Fin d) (Fin n) ℝ :=
  unvecMat (genPrefix (fun blk v ↦ vecMat (preLNBlockStepScaled dt eps blk (unvecMat v)))
    blocks (vecMat X0) j)

/-- Matrix-state prefix for `Δt`-scaled Peri-LN rollouts. -/
noncomputable def periLNPrefixScaled {d k H d_ff n D : ℕ} (dt eps : ℝ)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ)
    (j : ℕ) : Matrix (Fin d) (Fin n) ℝ :=
  unvecMat (genPrefix (fun blk v ↦ vecMat (periLNBlockStepScaled dt eps blk (unvecMat v)))
    blocks (vecMat X0) j)

private lemma genRollout_vecMat_preLN {d k H d_ff n : ℕ} (dt eps : ℝ) :
    ∀ {D : ℕ} (blocks : Fin D → PreLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ),
      genRollout (fun blk v ↦ vecMat (preLNBlockStepScaled dt eps blk (unvecMat v)))
        blocks (vecMat X0) = vecMat (preLNRolloutScaled dt eps blocks X0)
  | 0, _, _ => rfl
  | D + 1, blocks, X0 => by
      simp [genRollout, preLNRolloutScaled,
        genRollout_vecMat_preLN dt eps (fun i : Fin D ↦ blocks i.castSucc) X0]

private lemma genRollout_vecMat_periLN {d k H d_ff n : ℕ} (dt eps : ℝ) :
    ∀ {D : ℕ} (blocks : Fin D → PeriLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ),
      genRollout (fun blk v ↦ vecMat (periLNBlockStepScaled dt eps blk (unvecMat v)))
        blocks (vecMat X0) = vecMat (periLNRolloutScaled dt eps blocks X0)
  | 0, _, _ => rfl
  | D + 1, blocks, X0 => by
      simp [genRollout, periLNRolloutScaled,
        genRollout_vecMat_periLN dt eps (fun i : Fin D ↦ blocks i.castSucc) X0]

/-- Exact backpropagation factorization for `Δt`-scaled Pre-LN Transformer rollouts. -/
theorem gradVec_preLNRolloutScaled {d k H d_ff n D p : ℕ} (hd : 0 < d) (dt eps : ℝ)
    (blocks : Fin D → PreLNBlock d k H d_ff) (l : Fin D)
    (blkParam : (Fin p → ℝ) → PreLNBlock d k H d_ff)
    (G : Matrix (Fin d) (Fin n) ℝ → ℝ) (X0 : Matrix (Fin d) (Fin n) ℝ) (θ0 : Fin p → ℝ)
    (hblk : blkParam θ0 = blocks l)
    (hstep_l : DifferentiableAt ℝ (fun θ ↦
      vecMat (preLNBlockStepScaled dt eps (blkParam θ)
        (preLNPrefixScaled dt eps blocks X0 l.val))) θ0)
    (hposX : ∀ j : Fin D, ∀ c : Fin n,
      0 < NeuralNetwork.coordVar (colVec (preLNPrefixScaled dt eps blocks X0 j.val) c) + eps)
    (hposU : ∀ j : Fin D, ∀ c : Fin n,
      0 < NeuralNetwork.coordVar (colVec (preLNPrefixScaled dt eps blocks X0 j.val +
        dt • preLNAttn eps (blocks j) (preLNPrefixScaled dt eps blocks X0 j.val)) c) + eps)
    (hact : ∀ j : Fin D, ∀ c : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ (blocks j).ffn.act (((blocks j).ffn.W1 *ᵥ colVec
        (layerNormAffineMat eps (blocks j).lnFFN (preLNPrefixScaled dt eps blocks X0 j.val +
          dt • preLNAttn eps (blocks j) (preLNPrefixScaled dt eps blocks X0 j.val))) c) a))
    (hG : DifferentiableAt ℝ (fun w ↦ G (unvecMat w))
      (vecMat (preLNRolloutScaled dt eps blocks X0))) :
    let J := fun j : Fin D ↦
      let Xj := preLNPrefixScaled dt eps blocks X0 j.val
      (1 + dt • matrixTransposeJacobian (preLNAttn eps (blocks j)) Xj) *
        (1 + dt • matrixTransposeJacobian (preLNFFN eps (blocks j))
          (Xj + dt • preLNAttn eps (blocks j) Xj))
    gradVec (fun θ ↦ G (preLNRolloutScaled dt eps (Function.update blocks l (blkParam θ)) X0))
        θ0 =
      transposeJacobianOf (fun θ ↦ vecMat (preLNBlockStepScaled dt eps (blkParam θ)
        (preLNPrefixScaled dt eps blocks X0 l.val))) θ0 *ᵥ
        (backpropProduct J l.val *ᵥ matrixGradVec G (preLNRolloutScaled dt eps blocks X0)) := by
  intro J
  let step : PreLNBlock d k H d_ff → (Fin n × Fin d → ℝ) → (Fin n × Fin d → ℝ) :=
    fun blk v ↦ vecMat (preLNBlockStepScaled dt eps blk (unvecMat v))
  have hfun : (fun θ ↦ G (preLNRolloutScaled dt eps (Function.update blocks l (blkParam θ)) X0)) =
      fun θ ↦ G (unvecMat (genRollout step (Function.update blocks l (blkParam θ))
        (vecMat X0))) := by ext θ; simp [step, genRollout_vecMat_preLN]
  have hdiff : ∀ j : Fin D, DifferentiableAt ℝ (step (blocks j))
      (genPrefix step blocks (vecMat X0) j.val) := fun j ↦
    differentiableAt_vecMat_preLNBlockStepScaled hd (blocks j) _ (hposX j) (hposU j) (hact j)
  have hjac : ∀ j : Fin D,
      transposeJacobianOf (step (blocks j)) (genPrefix step blocks (vecMat X0) j.val) = J j :=
    fun j ↦ matrixTransposeJacobian_preLNBlockStepScaled hd (blocks j)
      (preLNPrefixScaled dt eps blocks X0 j.val) (hposX j) (hposU j) (hact j)
  rw [hfun]
  have hstep_l' : DifferentiableAt ℝ
      (fun θ ↦ step (blkParam θ) (genPrefix step blocks (vecMat X0) l.val)) θ0 := by
    simpa [step, preLNPrefixScaled] using hstep_l
  have hG' : DifferentiableAt ℝ (fun w ↦ G (unvecMat w))
      (genRollout step blocks (vecMat X0)) := by
    simpa [step, genRollout_vecMat_preLN] using hG
  have hres := gradVec_genRollout step blocks l blkParam (fun w ↦ G (unvecMat w)) (vecMat X0) θ0
    hblk hstep_l' hdiff hG'
  simpa [step, preLNPrefixScaled, genRollout_vecMat_preLN, matrixGradVec_def, hjac] using hres

/-- Exact backpropagation factorization for `Δt`-scaled Peri-LN Transformer rollouts. -/
theorem gradVec_periLNRolloutScaled {d k H d_ff n D p : ℕ} (hd : 0 < d) (dt eps : ℝ)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (l : Fin D)
    (blkParam : (Fin p → ℝ) → PeriLNBlock d k H d_ff)
    (G : Matrix (Fin d) (Fin n) ℝ → ℝ) (X0 : Matrix (Fin d) (Fin n) ℝ) (θ0 : Fin p → ℝ)
    (hblk : blkParam θ0 = blocks l)
    (hstep_l : DifferentiableAt ℝ (fun θ ↦
      vecMat (periLNBlockStepScaled dt eps (blkParam θ)
        (periLNPrefixScaled dt eps blocks X0 l.val))) θ0)
    (hposInX : ∀ j : Fin D, ∀ c : Fin n,
      0 < NeuralNetwork.coordVar (colVec (periLNPrefixScaled dt eps blocks X0 j.val) c) + eps)
    (hposOutX : ∀ j : Fin D, ∀ c : Fin n,
      0 < NeuralNetwork.coordVar (colVec (selfAttnMat (blocks j).attn
        (layerNormAffineMat eps (blocks j).lnAttnIn
          (periLNPrefixScaled dt eps blocks X0 j.val))) c) + eps)
    (hposInU : ∀ j : Fin D, ∀ c : Fin n,
      0 < NeuralNetwork.coordVar (colVec (periLNPrefixScaled dt eps blocks X0 j.val +
        dt • periLNAttn eps (blocks j) (periLNPrefixScaled dt eps blocks X0 j.val)) c) + eps)
    (hact : ∀ j : Fin D, ∀ c : Fin n, ∀ a : Fin d_ff,
      DifferentiableAt ℝ (blocks j).ffn.act (((blocks j).ffn.W1 *ᵥ colVec
        (layerNormAffineMat eps (blocks j).lnFFNIn (periLNPrefixScaled dt eps blocks X0 j.val +
          dt • periLNAttn eps (blocks j) (periLNPrefixScaled dt eps blocks X0 j.val))) c) a))
    (hposOutU : ∀ j : Fin D, ∀ c : Fin n,
      0 < NeuralNetwork.coordVar (colVec (ffnMat (blocks j).ffn
        (layerNormAffineMat eps (blocks j).lnFFNIn (periLNPrefixScaled dt eps blocks X0 j.val +
          dt • periLNAttn eps (blocks j) (periLNPrefixScaled dt eps blocks X0 j.val)))) c) +
        eps)
    (hG : DifferentiableAt ℝ (fun w ↦ G (unvecMat w))
      (vecMat (periLNRolloutScaled dt eps blocks X0))) :
    let J := fun j : Fin D ↦
      let Xj := periLNPrefixScaled dt eps blocks X0 j.val
      (1 + dt • matrixTransposeJacobian (periLNAttn eps (blocks j)) Xj) *
        (1 + dt • matrixTransposeJacobian (periLNFFN eps (blocks j))
          (Xj + dt • periLNAttn eps (blocks j) Xj))
    gradVec (fun θ ↦ G (periLNRolloutScaled dt eps (Function.update blocks l (blkParam θ)) X0))
        θ0 =
      transposeJacobianOf (fun θ ↦ vecMat (periLNBlockStepScaled dt eps (blkParam θ)
        (periLNPrefixScaled dt eps blocks X0 l.val))) θ0 *ᵥ
        (backpropProduct J l.val *ᵥ matrixGradVec G (periLNRolloutScaled dt eps blocks X0)) := by
  intro J
  let step : PeriLNBlock d k H d_ff → (Fin n × Fin d → ℝ) → (Fin n × Fin d → ℝ) :=
    fun blk v ↦ vecMat (periLNBlockStepScaled dt eps blk (unvecMat v))
  have hfun : (fun θ ↦ G (periLNRolloutScaled dt eps (Function.update blocks l (blkParam θ)) X0)) =
      fun θ ↦ G (unvecMat (genRollout step (Function.update blocks l (blkParam θ))
        (vecMat X0))) := by ext θ; simp [step, genRollout_vecMat_periLN]
  have hdiff : ∀ j : Fin D, DifferentiableAt ℝ (step (blocks j))
      (genPrefix step blocks (vecMat X0) j.val) := fun j ↦
    differentiableAt_vecMat_periLNBlockStepScaled hd (blocks j) _
      (hposInX j) (hposOutX j) (hposInU j) (hact j) (hposOutU j)
  have hjac : ∀ j : Fin D,
      transposeJacobianOf (step (blocks j)) (genPrefix step blocks (vecMat X0) j.val) = J j :=
    fun j ↦ matrixTransposeJacobian_periLNBlockStepScaled hd (blocks j)
      (periLNPrefixScaled dt eps blocks X0 j.val)
      (hposInX j) (hposOutX j) (hposInU j) (hact j) (hposOutU j)
  rw [hfun]
  have hstep_l' : DifferentiableAt ℝ
      (fun θ ↦ step (blkParam θ) (genPrefix step blocks (vecMat X0) l.val)) θ0 := by
    simpa [step, periLNPrefixScaled] using hstep_l
  have hG' : DifferentiableAt ℝ (fun w ↦ G (unvecMat w))
      (genRollout step blocks (vecMat X0)) := by
    simpa [step, genRollout_vecMat_periLN] using hG
  have hres := gradVec_genRollout step blocks l blkParam (fun w ↦ G (unvecMat w)) (vecMat X0) θ0
    hblk hstep_l' hdiff hG'
  simpa [step, periLNPrefixScaled, genRollout_vecMat_periLN, matrixGradVec_def, hjac] using hres

end BackpropProduct

end Papers.arxiv_2510_09904
