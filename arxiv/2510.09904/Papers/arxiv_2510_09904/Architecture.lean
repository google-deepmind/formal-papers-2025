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

public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Stability of Transformers under Layer Normalization: Architecture and Ellipsoids

This module formalizes the Transformer building blocks, normalization operators, Pre-LN and Peri-LN
block compositions and multi-layer rollouts, entrywise moment functionals, and exact geometric
ellipsoid characterizations for LayerNorm and RMSNorm from Kelvin Kan et al., *Stability of
Transformers under Layer Normalization* (`arXiv:2510.09904v2`):

1. **Matrix column helpers and entrywise statistics (`colVec`, `ofColVecs`, `meanAbs`, `entryMean`,
   `entryVar`)**: conversions between hidden-state matrices `Matrix (Fin d) (Fin n) ℝ` and token
   columns `Fin d → ℝ`, together with entrywise mean absolute value `meanAbs`, sample mean
   `entryMean`, sample variance `entryVar`, and Frobenius bounds `meanAbs_le_frobenius_div_sqrt`
   and `entryVar_le_frobenius_sq_div`.
2. **Column-wise LayerNorm, RMSNorm, and scale invariance (`layerNormMat`, `rmsNormDenom`,
   `rmsNormVec`, `rmsNormMat`)**: matrix-lifted `NeuralNetwork.layerNorm`, root-mean-square
   normalization `rmsNormVec` and its matrix lift, and positive-scaling invariance for unregularized
   LayerNorm and RMSNorm (`layerNorm_zero_smul`, `rmsNormVec_zero_smul`).
3. **Transformer layer structures and maps (`layerNormAffineMat`, `AttnHead`, `MultiHeadAttn`,
   `MatrixFFN`, `PreLNBlock`, `PeriLNBlock`)**: column-wise `NeuralNetwork.LayerNormAffine`
   evaluation `layerNormAffineMat`, scaled dot-product attention
   `attnScoreMat`, column-wise `Finset.softmax` weights `attnWeightsMat`, multi-head self-attention
   `selfAttnMat`, positionwise feed-forward network `ffnMat`, Pre-LN and Peri-LN sublayer maps,
   depth-`D` rollouts (`preLNRollout`, `periLNRollout`) and `Δt`-scaled variants, and parameter
   infinity-norm maxima (`vecMaxAbs`, `periGammaMax`, `periBetaMax`).
4. **Geometric ellipsoid theorems (`ellipsoid_mem_of_layerNorm`,
   `closedEllipsoid_mem_of_layerNorm_reg`, `ellipsoid_mem_of_rmsNorm`)**: exact membership of
   unregularized LayerNorm and RMSNorm outputs on their centered and origin-centered quadratic
   ellipsoids, closed-ellipsoid containment under regularization `0 ≤ eps`, and coordinate bounds.
5. **Non-degenerate witness (`exists_nondegenerate_periLN_rollout`)**: concrete instantiation of a
   2-layer Peri-LN Transformer (`D = 2, d = 3, n = 2, H = 2, k = 2, d_ff = 4`) with `Real.tanh`,
   nonconstant tokens, distinct nonzero gains, nonzero biases, nonzero projection matrices,
   ellipsoid membership, and nontrivial forward rollout.

## Main declarations

- `Papers.«arxiv-2510.09904».colVec`, `Papers.«arxiv-2510.09904».ofColVecs`,
  `Papers.«arxiv-2510.09904».meanAbs`, `Papers.«arxiv-2510.09904».entryMean`,
  `Papers.«arxiv-2510.09904».entryVar`, `Papers.«arxiv-2510.09904».meanAbs_nonneg`,
  `Papers.«arxiv-2510.09904».meanAbs_le_frobenius_div_sqrt`,
  `Papers.«arxiv-2510.09904».entryVar_le_frobenius_sq_div`.
- `Papers.«arxiv-2510.09904».layerNormMat`, `Papers.«arxiv-2510.09904».layerNormAffineMat`,
  `Papers.«arxiv-2510.09904».rmsNormDenom`,
  `Papers.«arxiv-2510.09904».rmsNormVec`, `Papers.«arxiv-2510.09904».rmsNormMat`,
  `Papers.«arxiv-2510.09904».layerNorm_zero_smul`,
  `Papers.«arxiv-2510.09904».rmsNormVec_zero_smul`.
- `Papers.«arxiv-2510.09904».AttnHead`, `Papers.«arxiv-2510.09904».MultiHeadAttn`,
  `Papers.«arxiv-2510.09904».MatrixFFN`, `Papers.«arxiv-2510.09904».PreLNBlock`,
  `Papers.«arxiv-2510.09904».PeriLNBlock`.
- `Papers.«arxiv-2510.09904».attnScoreMat`, `Papers.«arxiv-2510.09904».attnWeightsMat`,
  `Papers.«arxiv-2510.09904».selfAttnHead`, `Papers.«arxiv-2510.09904».selfAttnMat`,
  `Papers.«arxiv-2510.09904».ffnVec`, `Papers.«arxiv-2510.09904».ffnMat`,
  `Papers.«arxiv-2510.09904».preLNAttn`, `Papers.«arxiv-2510.09904».preLNFFN`,
  `Papers.«arxiv-2510.09904».preLNBlockMid`, `Papers.«arxiv-2510.09904».preLNBlockStep`,
  `Papers.«arxiv-2510.09904».preLNRollout`, `Papers.«arxiv-2510.09904».periLNAttn`,
  `Papers.«arxiv-2510.09904».periLNFFN`, `Papers.«arxiv-2510.09904».periLNBlockMid`,
  `Papers.«arxiv-2510.09904».periLNBlockStep`, `Papers.«arxiv-2510.09904».periLNRollout`,
  `Papers.«arxiv-2510.09904».vecMaxAbsNN`, `Papers.«arxiv-2510.09904».vecMaxAbs`,
  `Papers.«arxiv-2510.09904».periGammaMax`, `Papers.«arxiv-2510.09904».periBetaMax`.
- `Papers.«arxiv-2510.09904».ellipsoid_mem_of_layerNorm`,
  `Papers.«arxiv-2510.09904».closedEllipsoid_mem_of_layerNorm_reg`,
  `Papers.«arxiv-2510.09904».ellipsoid_mem_of_rmsNorm`.
- `Papers.«arxiv-2510.09904».exists_nondegenerate_periLN_rollout`.

## Source correspondence

- Equations `(eq:self-attention)`--`(eq:Peri-LN)` (`\label{eq:self-attention}` through
  `\label{eq:Peri-LN}`) and Appendix J (`\label{eq:attn_pre_activation}` through
  `\label{eq:Peri_6_appendix}`): `attnScoreMat`, `attnWeightsMat`, `selfAttnHead`,
  `selfAttnMat`, `ffnVec`, `ffnMat`, `preLNAttn`, `preLNFFN`, `preLNBlockMid`, `preLNBlockStep`,
  `preLNRollout`, `periLNAttn`, `periLNFFN`, `periLNBlockMid`, `periLNBlockStep`, `periLNRollout`.
- Section 2 Lemma `lemma:ellipsoid` (`\label{lemma:ellipsoid}`) and Appendix C:
  `ellipsoid_mem_of_layerNorm`, `closedEllipsoid_mem_of_layerNorm_reg`.
- Appendix C RMSNorm definitions `(eq:RMSNorm)`--`(eq:standardized_RMS)` and Appendix C RMSNorm
  ellipsoid lemma (`\label{eq:Sigma_diag_RMS}`): `rmsNormDenom`, `rmsNormVec`, `rmsNormMat`,
  `ellipsoid_mem_of_rmsNorm`.

-/

@[expose] public section

namespace Papers.arxiv_2510_09904

open scoped Matrix NNReal

/-! ### Matrix Column Helpers and Entrywise Statistics -/

section MatrixHelpers

/-- Extract the `j`-th token column `Fin d → ℝ` from `X : Matrix (Fin d) (Fin n) ℝ`. -/
def colVec {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) : Fin d → ℝ := fun r ↦ X r j

lemma colVec_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    colVec X j = fun r ↦ X r j := rfl

@[simp, grind =]
lemma colVec_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) (r : Fin d) :
    colVec X j r = X r j := rfl

@[simp] lemma colVec_zero {d n : ℕ} (j : Fin n) :
    colVec (0 : Matrix (Fin d) (Fin n) ℝ) j = 0 := rfl

@[simp] lemma colVec_add {d n : ℕ} (X Y : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    colVec (X + Y) j = colVec X j + colVec Y j := rfl

@[simp] lemma colVec_sub {d n : ℕ} (X Y : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    colVec (X - Y) j = colVec X j - colVec Y j := rfl

@[simp] lemma colVec_smul {d n : ℕ} (c : ℝ) (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    colVec (c • X) j = c • colVec X j := rfl

/-- Assemble `Matrix (Fin d) (Fin n) ℝ` from token columns `cols : Fin n → Fin d → ℝ`. -/
def ofColVecs {d n : ℕ} (cols : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun r j ↦ cols j r

lemma ofColVecs_def {d n : ℕ} (cols : Fin n → Fin d → ℝ) :
    ofColVecs cols = Matrix.of fun r j ↦ cols j r := rfl

@[simp, grind =]
lemma ofColVecs_apply {d n : ℕ} (cols : Fin n → Fin d → ℝ) (r : Fin d) (j : Fin n) :
    ofColVecs cols r j = cols j r := rfl

@[simp, grind =]
lemma colVec_ofColVecs {d n : ℕ} (cols : Fin n → Fin d → ℝ) (j : Fin n) :
    colVec (ofColVecs cols) j = cols j := rfl

@[simp, grind =]
lemma ofColVecs_colVec {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ofColVecs (colVec X) = X := rfl

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm as the double sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X‖ ^ 2 = ∑ r : Fin d, ∑ j : Fin n, X r j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Squared Frobenius norm as the column-wise sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_colVec {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X‖ ^ 2 = ∑ j : Fin n, ∑ r : Fin d, colVec X j r ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]; rfl

/-- Bound the Frobenius norm from a uniform column `ℓ²` bound. -/
theorem frobenius_norm_le_of_colVec_sq_le {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hcol : ∀ j : Fin n, ∑ r : Fin d, colVec X j r ^ 2 ≤ C ^ 2) :
    ‖X‖ ≤ Real.sqrt n * C := by
  have hsq : ‖X‖ ^ 2 ≤ (Real.sqrt n * C) ^ 2 := calc
    ‖X‖ ^ 2 = ∑ j : Fin n, ∑ r : Fin d, colVec X j r ^ 2 := frobenius_norm_sq_eq_sum_colVec X
    _ ≤ ∑ _j : Fin n, C ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (n : ℝ) * C ^ 2 := by simp
    _ = (Real.sqrt n * C) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg n) hC)

end Frobenius

/-- Mean absolute value `(∑ r, ∑ j, |X r j|) / (n * d)` of matrix entries. -/
noncomputable def meanAbs {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  (∑ r : Fin d, ∑ j : Fin n, |X r j|) / ((n * d : ℕ) : ℝ)

lemma meanAbs_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    meanAbs X = (∑ r : Fin d, ∑ j : Fin n, |X r j|) / ((n * d : ℕ) : ℝ) := rfl

/-- `meanAbs X` is always nonnegative. -/
theorem meanAbs_nonneg {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : 0 ≤ meanAbs X :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Nat.cast_nonneg _)

/-- Entrywise arithmetic mean `(∑ r, ∑ j, X r j) / (n * d)`. -/
noncomputable def entryMean {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  (∑ r : Fin d, ∑ j : Fin n, X r j) / ((n * d : ℕ) : ℝ)

lemma entryMean_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    entryMean X = (∑ r : Fin d, ∑ j : Fin n, X r j) / ((n * d : ℕ) : ℝ) := rfl

/-- Sample entrywise variance `(∑ r, ∑ j, (X r j - entryMean X) ^ 2) / (n * d - 1)`. -/
noncomputable def entryVar {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  (∑ r : Fin d, ∑ j : Fin n, (X r j - entryMean X) ^ 2) / (((n * d : ℕ) : ℝ) - 1)

lemma entryVar_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    entryVar X =
      (∑ r : Fin d, ∑ j : Fin n, (X r j - entryMean X) ^ 2) / (((n * d : ℕ) : ℝ) - 1) := rfl

section MomentBounds

open scoped Matrix.Norms.Frobenius

/-- Cauchy-Schwarz upper bound `meanAbs X ≤ ‖X‖ / √(n * d)` when `0 < d` and `0 < n`. -/
theorem meanAbs_le_frobenius_div_sqrt {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (X : Matrix (Fin d) (Fin n) ℝ) : meanAbs X ≤ ‖X‖ / Real.sqrt (n * d) := by
  have hnd : (0 : ℝ) < ((n * d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hn hd)
  have hnd' : (0 : ℝ) < (n : ℝ) * (d : ℝ) := by exact_mod_cast (Nat.mul_pos hn hd)
  have hsqrt_pos : 0 < Real.sqrt (n * d) := Real.sqrt_pos.mpr hnd'
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin d × Fin n ↦ |X p.1 p.2|) (fun _ : Fin d × Fin n ↦ (1 : ℝ))
  have h1 : ∑ p : Fin d × Fin n, |X p.1 p.2| * 1 = ∑ r : Fin d, ∑ j : Fin n, |X r j| := by
    simp [Fintype.sum_prod_type]
  have h2 : ∑ p : Fin d × Fin n, |X p.1 p.2| ^ 2 = ‖X‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type]; simp [sq_abs]
  have h3 : ∑ _p : Fin d × Fin n, (1 : ℝ) ^ 2 = (n : ℝ) * (d : ℝ) := by simp [mul_comm]
  rw [h1, h2, h3] at hcs
  have hsum_le : ∑ r : Fin d, ∑ j : Fin n, |X r j| ≤ ‖X‖ * Real.sqrt (n * d) := by
    rw [← (by rw [mul_pow, Real.sq_sqrt hnd'.le] :
      (‖X‖ * Real.sqrt (n * d)) ^ 2 = ‖X‖ ^ 2 * ((n : ℝ) * (d : ℝ)))] at hcs
    exact le_of_sq_le_sq hcs (mul_nonneg (norm_nonneg X) hsqrt_pos.le)
  calc
    meanAbs X ≤ (‖X‖ * Real.sqrt (n * d)) / ((n * d : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hsum_le hnd.le
    _ = (‖X‖ * Real.sqrt (n * d)) / ((n : ℝ) * (d : ℝ)) := by push_cast; rfl
    _ = (‖X‖ * Real.sqrt (n * d)) / (Real.sqrt (n * d) * Real.sqrt (n * d)) := by
      rw [Real.mul_self_sqrt hnd'.le]
    _ = ‖X‖ / Real.sqrt (n * d) := mul_div_mul_right _ _ hsqrt_pos.ne'

/-- Sample variance bound `entryVar X ≤ ‖X‖ ^ 2 / (n * d - 1)` when `1 < n * d`. -/
theorem entryVar_le_frobenius_sq_div {d n : ℕ} (hnd : 1 < n * d)
    (X : Matrix (Fin d) (Fin n) ℝ) : entryVar X ≤ ‖X‖ ^ 2 / (((n * d : ℕ) : ℝ) - 1) := by
  have hnd_pos : (0 : ℝ) < ((n * d : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hnd)
  have hden_pos : (0 : ℝ) < ((n * d : ℕ) : ℝ) - 1 := by
    have h1 : (1 : ℝ) < ((n * d : ℕ) : ℝ) := by exact_mod_cast hnd
    linarith
  have hsum_eq : ∑ r : Fin d, ∑ j : Fin n, X r j = ((n * d : ℕ) : ℝ) * entryMean X := by
    rw [entryMean_def, mul_div_cancel₀ _ hnd_pos.ne']
  have hcard :
      ∑ _r : Fin d, ∑ _j : Fin n, (entryMean X) ^ 2 = ((n * d : ℕ) : ℝ) * (entryMean X) ^ 2 := by
    simp [Nat.cast_mul]; ring
  have hident : ∑ r : Fin d, ∑ j : Fin n, (X r j - entryMean X) ^ 2 =
      (∑ r : Fin d, ∑ j : Fin n, X r j ^ 2) - ((n * d : ℕ) : ℝ) * (entryMean X) ^ 2 := by
    calc
      ∑ r : Fin d, ∑ j : Fin n, (X r j - entryMean X) ^ 2
        = ∑ r : Fin d, ∑ j : Fin n, (X r j ^ 2 - 2 * entryMean X * X r j + (entryMean X) ^ 2) :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ r : Fin d, ∑ j : Fin n, X r j ^ 2) -
            2 * entryMean X * (∑ r : Fin d, ∑ j : Fin n, X r j) +
            (∑ _r : Fin d, ∑ _j : Fin n, (entryMean X) ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ r : Fin d, ∑ j : Fin n, X r j ^ 2) - ((n * d : ℕ) : ℝ) * (entryMean X) ^ 2 := by
          rw [hsum_eq, hcard]; ring
  have hnum_le : ∑ r : Fin d, ∑ j : Fin n, (X r j - entryMean X) ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [hident, frobenius_norm_sq_eq_sum_sq]
    exact sub_le_self _ (mul_nonneg hnd_pos.le (sq_nonneg _))
  exact div_le_div_of_nonneg_right hnum_le hden_pos.le

end MomentBounds

end MatrixHelpers

/-! ### Layer Normalization, RMSNorm, and Positive-Scale Invariance -/

section Normalization

/-- Apply `NeuralNetwork.layerNorm` column-wise to `X : Matrix (Fin d) (Fin n) ℝ`. -/
noncomputable def layerNormMat {d n : ℕ} (eps : ℝ) (γ β : Fin d → ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun r j ↦ NeuralNetwork.layerNorm eps γ β (colVec X j) r

lemma layerNormMat_def {d n : ℕ} (eps : ℝ) (γ β : Fin d → ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    layerNormMat eps γ β X =
      Matrix.of fun r j ↦ NeuralNetwork.layerNorm eps γ β (colVec X j) r := rfl

@[simp, grind =]
lemma layerNormMat_apply {d n : ℕ} (eps : ℝ) (γ β : Fin d → ℝ) (X : Matrix (Fin d) (Fin n) ℝ)
    (r : Fin d) (j : Fin n) :
    layerNormMat eps γ β X r j = NeuralNetwork.layerNorm eps γ β (colVec X j) r := rfl

@[simp, grind =]
lemma colVec_layerNormMat {d n : ℕ} (eps : ℝ) (γ β : Fin d → ℝ) (X : Matrix (Fin d) (Fin n) ℝ)
    (j : Fin n) :
    colVec (layerNormMat eps γ β X) j = NeuralNetwork.layerNorm eps γ β (colVec X j) := rfl

/-- Regularized root-mean-square denominator `√((∑ r, x r ^ 2) / d + eps)` for RMSNorm. -/
noncomputable def rmsNormDenom (eps : ℝ) {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt ((∑ r : Fin d, x r ^ 2) / d + eps)

lemma rmsNormDenom_def (eps : ℝ) {d : ℕ} (x : Fin d → ℝ) :
    rmsNormDenom eps x = Real.sqrt ((∑ r : Fin d, x r ^ 2) / d + eps) := rfl

theorem rmsNormDenom_nonneg (eps : ℝ) {d : ℕ} (x : Fin d → ℝ) : 0 ≤ rmsNormDenom eps x :=
  Real.sqrt_nonneg _

theorem sq_rmsNormDenom {eps : ℝ} (heps : 0 ≤ eps) {d : ℕ} (x : Fin d → ℝ) :
    rmsNormDenom eps x ^ 2 = (∑ r : Fin d, x r ^ 2) / d + eps :=
  Real.sq_sqrt (add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg d)) heps)

theorem rmsNormDenom_zero_pos {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < rmsNormDenom 0 x := by
  rw [rmsNormDenom_def, add_zero]
  have ⟨r₀, hr₀⟩ : ∃ r : Fin d, x r ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  exact Real.sqrt_pos.mpr (div_pos (Finset.sum_pos' (fun r _ ↦ sq_nonneg (x r))
    ⟨r₀, Finset.mem_univ r₀, sq_pos_iff.mpr hr₀⟩) (Nat.cast_pos.mpr hd))

/-- Vector RMSNorm `r ↦ γ r * (x r / rmsNormDenom eps x)`. -/
noncomputable def rmsNormVec (eps : ℝ) {d : ℕ} (γ x : Fin d → ℝ) : Fin d → ℝ :=
  fun r ↦ γ r * (x r / rmsNormDenom eps x)

lemma rmsNormVec_def (eps : ℝ) {d : ℕ} (γ x : Fin d → ℝ) :
    rmsNormVec eps γ x = fun r ↦ γ r * (x r / rmsNormDenom eps x) := rfl

@[simp, grind =]
lemma rmsNormVec_apply (eps : ℝ) {d : ℕ} (γ x : Fin d → ℝ) (r : Fin d) :
    rmsNormVec eps γ x r = γ r * (x r / rmsNormDenom eps x) := rfl

/-- Column-wise matrix lift of `rmsNormVec`. -/
noncomputable def rmsNormMat (eps : ℝ) {d n : ℕ} (γ : Fin d → ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun r j ↦ rmsNormVec eps γ (colVec X j) r

lemma rmsNormMat_def (eps : ℝ) {d n : ℕ} (γ : Fin d → ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    rmsNormMat eps γ X = Matrix.of fun r j ↦ rmsNormVec eps γ (colVec X j) r := rfl

@[simp, grind =]
lemma rmsNormMat_apply (eps : ℝ) {d n : ℕ} (γ : Fin d → ℝ) (X : Matrix (Fin d) (Fin n) ℝ)
    (r : Fin d) (j : Fin n) :
    rmsNormMat eps γ X r j = rmsNormVec eps γ (colVec X j) r := rfl

@[simp, grind =]
lemma colVec_rmsNormMat (eps : ℝ) {d n : ℕ} (γ : Fin d → ℝ) (X : Matrix (Fin d) (Fin n) ℝ)
    (j : Fin n) : colVec (rmsNormMat eps γ X) j = rmsNormVec eps γ (colVec X j) := rfl

theorem coordMean_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    NeuralNetwork.coordMean (c • x) = c * NeuralNetwork.coordMean x := by
  simp only [NeuralNetwork.coordMean_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    mul_div_assoc]

theorem coordVar_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    NeuralNetwork.coordVar (c • x) = c ^ 2 * NeuralNetwork.coordVar x := by
  simp only [NeuralNetwork.coordVar_def, coordMean_smul, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin d, (c * x i - c * NeuralNetwork.coordMean x) ^ 2 =
      c ^ 2 * ∑ i : Fin d, (x i - NeuralNetwork.coordMean x) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, mul_div_assoc]

/-- Positive-scale invariance of unregularized `NeuralNetwork.layerNorm`. -/
theorem layerNorm_zero_smul {d : ℕ} {c : ℝ} (hc : 0 < c) (γ β x : Fin d → ℝ) :
    NeuralNetwork.layerNorm 0 γ β (c • x) = NeuralNetwork.layerNorm 0 γ β x := by
  ext i
  rw [NeuralNetwork.layerNorm_apply, NeuralNetwork.layerNorm_apply, add_zero, add_zero,
    coordMean_smul, coordVar_smul, Pi.smul_apply, smul_eq_mul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, ← mul_sub, mul_div_mul_left _ _ hc.ne']

theorem layerNormMat_zero_smul {d n : ℕ} {c : ℝ} (hc : 0 < c) (γ β : Fin d → ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) : layerNormMat 0 γ β (c • X) = layerNormMat 0 γ β X := by
  ext r j; simp only [layerNormMat_apply, colVec_smul]; rw [layerNorm_zero_smul hc]

theorem rmsNormDenom_zero_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : Fin d → ℝ) :
    rmsNormDenom 0 (c • x) = c * rmsNormDenom 0 x := by
  rw [rmsNormDenom_def, rmsNormDenom_def, add_zero, add_zero]
  have hsum : ∑ r : Fin d, (c • x) r ^ 2 = c ^ 2 * ∑ r : Fin d, x r ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_pow]
  rw [hsum, mul_div_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Positive-scale invariance of unregularized `rmsNormVec`. -/
theorem rmsNormVec_zero_smul {d : ℕ} {c : ℝ} (hc : 0 < c) (γ x : Fin d → ℝ) :
    rmsNormVec 0 γ (c • x) = rmsNormVec 0 γ x := by
  ext r
  rw [rmsNormVec_apply, rmsNormVec_apply, rmsNormDenom_zero_smul hc.le, Pi.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ hc.ne']

theorem rmsNormMat_zero_smul {d n : ℕ} {c : ℝ} (hc : 0 < c) (γ : Fin d → ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) : rmsNormMat 0 γ (c • X) = rmsNormMat 0 γ X := by
  ext r j; simp only [rmsNormMat_apply, colVec_smul]; rw [rmsNormVec_zero_smul hc]

end Normalization

/-! ### Transformer Layer Structures, Sublayers, and Rollouts -/

section ParametersAndArchitecture

/-- Evaluate `NeuralNetwork.LayerNormAffine d` column-wise on `X : Matrix (Fin d) (Fin n) ℝ`. -/
noncomputable def layerNormAffineMat {d n : ℕ} (eps : ℝ) (ln : NeuralNetwork.LayerNormAffine d)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  layerNormMat eps ln.gain ln.bias X

lemma layerNormAffineMat_def {d n : ℕ} (eps : ℝ) (ln : NeuralNetwork.LayerNormAffine d)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    layerNormAffineMat eps ln X = layerNormMat eps ln.gain ln.bias X := rfl

@[simp, grind =] lemma layerNormAffineMat_apply {d n : ℕ} (eps : ℝ)
    (ln : NeuralNetwork.LayerNormAffine d) (X : Matrix (Fin d) (Fin n) ℝ)
    (r : Fin d) (j : Fin n) :
    layerNormAffineMat eps ln X r j =
      NeuralNetwork.layerNorm eps ln.gain ln.bias (colVec X j) r := rfl

@[simp, grind =] lemma colVec_layerNormAffineMat {d n : ℕ} (eps : ℝ)
    (ln : NeuralNetwork.LayerNormAffine d) (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    colVec (layerNormAffineMat eps ln X) j = ln.eval eps (colVec X j) := by
  ext r; simp [layerNormAffineMat]

/-- Biasless single self-attention head `(Q, K, V, W)` in matrix form. -/
@[ext] structure AttnHead (d k : ℕ) where
  /-- Query projection matrix `Q ∈ ℝ^{k × d}`. -/
  Q : Matrix (Fin k) (Fin d) ℝ
  /-- Key projection matrix `K ∈ ℝ^{k × d}`. -/
  K : Matrix (Fin k) (Fin d) ℝ
  /-- Value projection matrix `V ∈ ℝ^{k × d}`. -/
  V : Matrix (Fin k) (Fin d) ℝ
  /-- Output projection matrix `W ∈ ℝ^{d × k}`. -/
  W : Matrix (Fin d) (Fin k) ℝ

/-- Multi-head self-attention layer indexing `H` heads of dimension `k` on `ℝ^d`. -/
@[ext] structure MultiHeadAttn (d k H : ℕ) where
  /-- Family of `H` attention heads. -/
  heads : Fin H → AttnHead d k

/-- Biasless two-layer positionwise feed-forward network `(W1, W2, act)`. -/
@[ext] structure MatrixFFN (d d_ff : ℕ) where
  /-- First linear weight matrix `W^(1) ∈ ℝ^{d_ff × d}`. -/
  W1 : Matrix (Fin d_ff) (Fin d) ℝ
  /-- Second linear weight matrix `W^(2) ∈ ℝ^{d × d_ff}`. -/
  W2 : Matrix (Fin d) (Fin d_ff) ℝ
  /-- Scalar pointwise activation function `φ : ℝ → ℝ`. -/
  act : ℝ → ℝ

/-- Pre-LN Transformer block with input LayerNorms on attention and feed-forward sublayers. -/
@[ext] structure PreLNBlock (d k H d_ff : ℕ) where
  /-- Input LayerNorm module for the self-attention sublayer. -/
  lnAttn : NeuralNetwork.LayerNormAffine d
  /-- Multi-head self-attention sublayer. -/
  attn : MultiHeadAttn d k H
  /-- Input LayerNorm module for the feed-forward sublayer. -/
  lnFFN : NeuralNetwork.LayerNormAffine d
  /-- Positionwise feed-forward network sublayer. -/
  ffn : MatrixFFN d d_ff

/-- Peri-LN Transformer block with both input and output LayerNorms on each sublayer. -/
@[ext] structure PeriLNBlock (d k H d_ff : ℕ) where
  /-- Input LayerNorm module for the self-attention sublayer. -/
  lnAttnIn : NeuralNetwork.LayerNormAffine d
  /-- Output LayerNorm module for the self-attention sublayer. -/
  lnAttnOut : NeuralNetwork.LayerNormAffine d
  /-- Multi-head self-attention sublayer. -/
  attn : MultiHeadAttn d k H
  /-- Input LayerNorm module for the feed-forward sublayer. -/
  lnFFNIn : NeuralNetwork.LayerNormAffine d
  /-- Output LayerNorm module for the feed-forward sublayer. -/
  lnFFNOut : NeuralNetwork.LayerNormAffine d
  /-- Positionwise feed-forward network sublayer. -/
  ffn : MatrixFFN d d_ff

/-- Scaled dot-product attention logit matrix `((K * X)ᵀ * (Q * X)) / √k`. -/
noncomputable def attnScoreMat {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / Real.sqrt k) • ((head.K * X)ᵀ * (head.Q * X))

lemma attnScoreMat_def {d k n : ℕ} (head : AttnHead d k) (X : Matrix (Fin d) (Fin n) ℝ) :
    attnScoreMat head X = (1 / Real.sqrt k) • ((head.K * X)ᵀ * (head.Q * X)) := rfl

@[simp, grind =] lemma attnScoreMat_apply {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (l j : Fin n) :
    attnScoreMat head X l j = ((head.K * X)ᵀ * (head.Q * X)) l j / Real.sqrt k := by
  rw [attnScoreMat_def, Matrix.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div]

theorem attnScoreMat_eq_attentionScore {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (l j : Fin n) :
    attnScoreMat head X l j =
      NeuralNetwork.attentionScore k (head.Q *ᵥ colVec X j) (head.K *ᵥ colVec X l) := by
  rw [attnScoreMat_apply, NeuralNetwork.attentionScore_def]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, colVec_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_comm]

/-- Column-wise softmax attention weight matrix for one attention head. -/
noncomputable def attnWeightsMat {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l j ↦
    (Finset.univ : Finset (Fin n)).softmax (fun l' ↦ attnScoreMat head X l' j) l

lemma attnWeightsMat_def {d k n : ℕ} (head : AttnHead d k) (X : Matrix (Fin d) (Fin n) ℝ) :
    attnWeightsMat head X =
      Matrix.of fun l j ↦
        (Finset.univ : Finset (Fin n)).softmax (fun l' ↦ attnScoreMat head X l' j) l := rfl

@[simp, grind =] lemma attnWeightsMat_apply {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (l j : Fin n) :
    attnWeightsMat head X l j =
      (Finset.univ : Finset (Fin n)).softmax (fun l' ↦ attnScoreMat head X l' j) l := rfl

theorem attnWeightsMat_eq_attentionWeights {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (l j : Fin n) :
    attnWeightsMat head X l j =
      NeuralNetwork.attentionWeights (NeuralNetwork.fullMask n n)
        (fun j' ↦ head.Q *ᵥ colVec X j') (fun l' ↦ head.K *ᵥ colVec X l') j l := by
  rw [attnWeightsMat_apply,
    NeuralNetwork.attentionWeights_of_mem _ _ _ j (NeuralNetwork.mem_fullMask j l)]
  congr 1; ext l'; exact attnScoreMat_eq_attentionScore head X l' j

theorem attnWeightsMat_nonneg {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (l j : Fin n) : 0 ≤ attnWeightsMat head X l j := by
  rw [attnWeightsMat_apply]; exact Finset.softmax_nonneg _ _ _

theorem attnWeightsMat_pos {d k n : ℕ} (hn : 0 < n) (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (l j : Fin n) : 0 < attnWeightsMat head X l j := by
  rw [attnWeightsMat_apply]; exact Finset.softmax_pos ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _ _

theorem attnWeightsMat_le_one {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (l j : Fin n) : attnWeightsMat head X l j ≤ 1 := by
  rw [attnWeightsMat_apply]; exact Finset.softmax_le_one _ (Finset.mem_univ l)

theorem sum_attnWeightsMat_col {d k n : ℕ} (hn : 0 < n) (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) : ∑ l : Fin n, attnWeightsMat head X l j = 1 := by
  simp_rw [attnWeightsMat_apply]; exact Finset.sum_softmax ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _

/-- Single-head self-attention map `W * V * X * attnWeightsMat head X`. -/
noncomputable def selfAttnHead {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  head.W * head.V * X * attnWeightsMat head X

lemma selfAttnHead_def {d k n : ℕ} (head : AttnHead d k) (X : Matrix (Fin d) (Fin n) ℝ) :
    selfAttnHead head X = head.W * head.V * X * attnWeightsMat head X := rfl

@[simp, grind =] lemma selfAttnHead_apply {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (r : Fin d) (j : Fin n) :
    selfAttnHead head X r j = (head.W * head.V * X * attnWeightsMat head X) r j := rfl

/-- Evaluate single-head self-attention `selfAttnHead head X`. -/
noncomputable def AttnHead.eval {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ := selfAttnHead head X

lemma AttnHead.eval_def {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) : head.eval X = selfAttnHead head X := rfl

@[simp, grind =] lemma AttnHead.eval_apply {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (r : Fin d) (j : Fin n) :
    head.eval X r j = selfAttnHead head X r j := rfl

theorem colVec_selfAttnHead_eq_scaledDotProductAttention {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    colVec (selfAttnHead head X) j =
      head.W *ᵥ
        NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask n n)
          (fun j' ↦ head.Q *ᵥ colVec X j') (fun l' ↦ head.K *ᵥ colVec X l')
          (fun l' ↦ head.V *ᵥ colVec X l') j := by
  ext r
  rw [colVec_apply, selfAttnHead_apply, Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct, NeuralNetwork.scaledDotProductAttention_apply,
    NeuralNetwork.fullMask_def, ← attnWeightsMat_eq_attentionWeights]
  calc
    ∑ l : Fin n, (head.W * head.V * X) r l * attnWeightsMat head X l j
      = ∑ l : Fin n, (∑ s : Fin k, head.W r s * (head.V * X) s l) * attnWeightsMat head X l j :=
        Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mul_assoc, Matrix.mul_apply]
    _ = ∑ s : Fin k, head.W r s * ∑ l : Fin n, attnWeightsMat head X l j * (head.V * X) s l := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ s : Fin k, head.W r s *
          ∑ l : Fin n, attnWeightsMat head X l j * (∑ t : Fin d, head.V s t * X t l) :=
        Finset.sum_congr rfl fun s _ ↦ congrArg (head.W r s * ·)
          (Finset.sum_congr rfl fun l _ ↦ congrArg (attnWeightsMat head X l j * ·) rfl)

/-- Multi-head self-attention map `∑ h : Fin H, selfAttnHead (mha.heads h) X`. -/
noncomputable def selfAttnMat {d k H n : ℕ} (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  ∑ h : Fin H, selfAttnHead (mha.heads h) X

lemma selfAttnMat_def {d k H n : ℕ} (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    selfAttnMat mha X = ∑ h : Fin H, selfAttnHead (mha.heads h) X := rfl

@[simp, grind =] lemma selfAttnMat_apply {d k H n : ℕ} (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) (r : Fin d) (j : Fin n) :
    selfAttnMat mha X r j = ∑ h : Fin H, selfAttnHead (mha.heads h) X r j := by
  rw [selfAttnMat_def, Matrix.sum_apply]

/-- Evaluate multi-head self-attention `selfAttnMat mha X`. -/
noncomputable def MultiHeadAttn.eval {d k H n : ℕ} (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ := selfAttnMat mha X

lemma MultiHeadAttn.eval_def {d k H n : ℕ} (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) : mha.eval X = selfAttnMat mha X := rfl

@[simp, grind =] lemma MultiHeadAttn.eval_apply {d k H n : ℕ}
    (mha : MultiHeadAttn d k H) (X : Matrix (Fin d) (Fin n) ℝ) (r : Fin d) (j : Fin n) :
    mha.eval X r j = selfAttnMat mha X r j := rfl

/-- Positionwise feed-forward network on a token vector `x ↦ W2 *ᵥ act(W1 *ᵥ x)`. -/
def ffnVec {d d_ff : ℕ} (ffn : MatrixFFN d d_ff) (x : Fin d → ℝ) : Fin d → ℝ :=
  ffn.W2 *ᵥ NeuralNetwork.multidimAct ffn.act (ffn.W1 *ᵥ x)

lemma ffnVec_def {d d_ff : ℕ} (ffn : MatrixFFN d d_ff) (x : Fin d → ℝ) :
    ffnVec ffn x = ffn.W2 *ᵥ NeuralNetwork.multidimAct ffn.act (ffn.W1 *ᵥ x) := rfl

@[simp, grind =] lemma ffnVec_apply {d d_ff : ℕ} (ffn : MatrixFFN d d_ff) (x : Fin d → ℝ)
    (r : Fin d) : ffnVec ffn x r = (ffn.W2 *ᵥ NeuralNetwork.multidimAct ffn.act (ffn.W1 *ᵥ x)) r :=
  rfl

/-- Convert `MatrixFFN d d_ff` to `NeuralNetwork.FeedForwardSublayer d d_ff`. -/
def MatrixFFN.toFeedForwardSublayer {d d_ff : ℕ} (ffn : MatrixFFN d d_ff) :
    NeuralNetwork.FeedForwardSublayer d d_ff := ⟨⟨ffn.W1, 0⟩, ⟨ffn.W2, 0⟩⟩

theorem ffnVec_eq_feedForwardSublayer {d d_ff : ℕ} (ffn : MatrixFFN d d_ff) (x : Fin d → ℝ) :
    ffnVec ffn x = ffn.toFeedForwardSublayer.eval ffn.act x := by
  ext r
  rw [NeuralNetwork.FeedForwardSublayer.eval_def, NeuralNetwork.AffineLayer.eval_def,
    NeuralNetwork.AffineLayer.eval_def]
  simp [MatrixFFN.toFeedForwardSublayer]

/-- Matrix lift of `ffnVec` applied column-wise to `X : Matrix (Fin d) (Fin n) ℝ`. -/
def ffnMat {d d_ff n : ℕ} (ffn : MatrixFFN d d_ff) (X : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ := Matrix.of fun r j ↦ ffnVec ffn (colVec X j) r

lemma ffnMat_def {d d_ff n : ℕ} (ffn : MatrixFFN d d_ff) (X : Matrix (Fin d) (Fin n) ℝ) :
    ffnMat ffn X = Matrix.of fun r j ↦ ffnVec ffn (colVec X j) r := rfl

@[simp, grind =] lemma ffnMat_apply {d d_ff n : ℕ} (ffn : MatrixFFN d d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) (r : Fin d) (j : Fin n) :
    ffnMat ffn X r j = ffnVec ffn (colVec X j) r := rfl

@[simp, grind =] lemma colVec_ffnMat {d d_ff n : ℕ} (ffn : MatrixFFN d d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    colVec (ffnMat ffn X) j = ffnVec ffn (colVec X j) := rfl

/-- Evaluate `MatrixFFN` on a token vector `ffnVec ffn x`. -/
def MatrixFFN.eval {d d_ff : ℕ} (ffn : MatrixFFN d d_ff) (x : Fin d → ℝ) : Fin d → ℝ := ffnVec ffn x

lemma MatrixFFN.eval_def {d d_ff : ℕ} (ffn : MatrixFFN d d_ff) (x : Fin d → ℝ) :
    ffn.eval x = ffnVec ffn x := rfl

@[simp, grind =] lemma MatrixFFN.eval_apply {d d_ff : ℕ} (ffn : MatrixFFN d d_ff) (x : Fin d → ℝ)
    (r : Fin d) : ffn.eval x r = ffnVec ffn x r := rfl

/-- Matrix-product identity `ffnMat ffn X = W2 * act(W1 * X)`. -/
theorem ffnMat_eq_mul_act {d d_ff n : ℕ} (ffn : MatrixFFN d d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    ffnMat ffn X = ffn.W2 * Matrix.of (fun a j ↦ ffn.act ((ffn.W1 * X) a j)) := by
  ext r j
  rw [ffnMat_apply, ffnVec_apply, Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (ffn.W2 r a * ffn.act ·) ?_
  rw [Matrix.mul_apply]; rfl

/-- Pre-LN self-attention residual update `f_attn(LN(X))`. -/
noncomputable def preLNAttn {d k H d_ff n : ℕ} (eps : ℝ) (blk : PreLNBlock d k H d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttn X)

lemma preLNAttn_def {d k H d_ff n : ℕ} (eps : ℝ) (blk : PreLNBlock d k H d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    preLNAttn eps blk X = selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttn X) := rfl

/-- Pre-LN feed-forward residual update `f_ffn(LN(X))`. -/
noncomputable def preLNFFN {d k H d_ff n : ℕ} (eps : ℝ) (blk : PreLNBlock d k H d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFN X)

lemma preLNFFN_def {d k H d_ff n : ℕ} (eps : ℝ) (blk : PreLNBlock d k H d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    preLNFFN eps blk X = ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFN X) := rfl

/-- Pre-LN intermediate state `X + preLNAttn eps blk X`. -/
noncomputable def preLNBlockMid {d k H d_ff n : ℕ} (eps : ℝ)
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ := X + preLNAttn eps blk X

lemma preLNBlockMid_def {d k H d_ff n : ℕ} (eps : ℝ) (blk : PreLNBlock d k H d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) : preLNBlockMid eps blk X = X + preLNAttn eps blk X := rfl

/-- Single Pre-LN block transition. -/
noncomputable def preLNBlockStep {d k H d_ff n : ℕ} (eps : ℝ)
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ :=
  let U := preLNBlockMid eps blk X
  U + preLNFFN eps blk U

lemma preLNBlockStep_def {d k H d_ff n : ℕ} (eps : ℝ) (blk : PreLNBlock d k H d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    preLNBlockStep eps blk X =
      preLNBlockMid eps blk X + preLNFFN eps blk (preLNBlockMid eps blk X) := rfl

/-- Evaluate a Pre-LN Transformer block `preLNBlockStep eps blk X`. -/
noncomputable def PreLNBlock.eval {d k H d_ff n : ℕ} (blk : PreLNBlock d k H d_ff)
    (eps : ℝ) (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  preLNBlockStep eps blk X

lemma PreLNBlock.eval_def {d k H d_ff n : ℕ} (blk : PreLNBlock d k H d_ff)
    (eps : ℝ) (X : Matrix (Fin d) (Fin n) ℝ) : blk.eval eps X = preLNBlockStep eps blk X := rfl

@[simp, grind =] lemma PreLNBlock.eval_apply {d k H d_ff n : ℕ}
    (blk : PreLNBlock d k H d_ff) (eps : ℝ) (X : Matrix (Fin d) (Fin n) ℝ)
    (r : Fin d) (j : Fin n) : blk.eval eps X r j = preLNBlockStep eps blk X r j := rfl

/-- Depth-`D` Pre-LN Transformer rollout. -/
noncomputable def preLNRollout {d k H d_ff n : ℕ} (eps : ℝ) :
    ∀ {D : ℕ}, (Fin D → PreLNBlock d k H d_ff) →
      Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ
  | 0, _, X0 => X0
  | D + 1, blocks, X0 => preLNBlockStep eps (blocks (Fin.last D))
      (preLNRollout eps (fun i : Fin D ↦ blocks i.castSucc) X0)

@[simp, grind =] lemma preLNRollout_zero {d k H d_ff n : ℕ} (eps : ℝ)
    (blocks : Fin 0 → PreLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    preLNRollout eps blocks X0 = X0 := rfl

lemma preLNRollout_succ {d k H d_ff n D : ℕ} (eps : ℝ)
    (blocks : Fin (D + 1) → PreLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    preLNRollout eps blocks X0 = preLNBlockStep eps (blocks (Fin.last D))
      (preLNRollout eps (fun i : Fin D ↦ blocks i.castSucc) X0) := rfl

/-- Scaled single Pre-LN block transition and depth-`D` rollout with step `dt`. -/
noncomputable def preLNBlockStepScaled {d k H d_ff n : ℕ} (dt eps : ℝ)
    (blk : PreLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ :=
  let U := X + dt • preLNAttn eps blk X
  U + dt • preLNFFN eps blk U

/-- Depth-`D` scaled Pre-LN Transformer rollout with residual step size `dt`. -/
noncomputable def preLNRolloutScaled {d k H d_ff n : ℕ} (dt eps : ℝ) :
    ∀ {D : ℕ}, (Fin D → PreLNBlock d k H d_ff) →
      Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ
  | 0, _, X0 => X0
  | D + 1, blocks, X0 => preLNBlockStepScaled dt eps (blocks (Fin.last D))
      (preLNRolloutScaled dt eps (fun i : Fin D ↦ blocks i.castSucc) X0)

@[simp, grind =] theorem preLNRolloutScaled_one {d k H d_ff n D : ℕ} (eps : ℝ)
    (blocks : Fin D → PreLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    preLNRolloutScaled 1 eps blocks X0 = preLNRollout eps blocks X0 := by
  induction D with
  | zero => rfl
  | succ D ih => simp only [preLNRolloutScaled, preLNRollout_succ, ih, preLNBlockStepScaled,
      one_smul, preLNBlockStep, preLNBlockMid]

/-- Peri-LN self-attention residual update `LN_out(f_attn(LN_in(X)))`. -/
noncomputable def periLNAttn {d k H d_ff n : ℕ} (eps : ℝ) (blk : PeriLNBlock d k H d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  layerNormAffineMat eps blk.lnAttnOut
    (selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X))

lemma periLNAttn_def {d k H d_ff n : ℕ} (eps : ℝ) (blk : PeriLNBlock d k H d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    periLNAttn eps blk X =
      layerNormAffineMat eps blk.lnAttnOut
        (selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X)) := rfl

/-- Peri-LN feed-forward residual update `LN_out(f_ffn(LN_in(X)))`. -/
noncomputable def periLNFFN {d k H d_ff n : ℕ} (eps : ℝ) (blk : PeriLNBlock d k H d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  layerNormAffineMat eps blk.lnFFNOut (ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFNIn X))

lemma periLNFFN_def {d k H d_ff n : ℕ} (eps : ℝ) (blk : PeriLNBlock d k H d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    periLNFFN eps blk X =
      layerNormAffineMat eps blk.lnFFNOut
        (ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFNIn X)) := rfl

/-- Peri-LN intermediate state `X + periLNAttn eps blk X`. -/
noncomputable def periLNBlockMid {d k H d_ff n : ℕ} (eps : ℝ)
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ := X + periLNAttn eps blk X

lemma periLNBlockMid_def {d k H d_ff n : ℕ} (eps : ℝ) (blk : PeriLNBlock d k H d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) : periLNBlockMid eps blk X = X + periLNAttn eps blk X := rfl

/-- Single Peri-LN block transition. -/
noncomputable def periLNBlockStep {d k H d_ff n : ℕ} (eps : ℝ)
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ :=
  let U := periLNBlockMid eps blk X
  U + periLNFFN eps blk U

lemma periLNBlockStep_def {d k H d_ff n : ℕ} (eps : ℝ) (blk : PeriLNBlock d k H d_ff)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    periLNBlockStep eps blk X =
      periLNBlockMid eps blk X + periLNFFN eps blk (periLNBlockMid eps blk X) := rfl

/-- Evaluate a Peri-LN Transformer block `periLNBlockStep eps blk X`. -/
noncomputable def PeriLNBlock.eval {d k H d_ff n : ℕ} (blk : PeriLNBlock d k H d_ff)
    (eps : ℝ) (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  periLNBlockStep eps blk X

lemma PeriLNBlock.eval_def {d k H d_ff n : ℕ} (blk : PeriLNBlock d k H d_ff)
    (eps : ℝ) (X : Matrix (Fin d) (Fin n) ℝ) : blk.eval eps X = periLNBlockStep eps blk X := rfl

@[simp, grind =] lemma PeriLNBlock.eval_apply {d k H d_ff n : ℕ}
    (blk : PeriLNBlock d k H d_ff) (eps : ℝ) (X : Matrix (Fin d) (Fin n) ℝ)
    (r : Fin d) (j : Fin n) : blk.eval eps X r j = periLNBlockStep eps blk X r j := rfl

/-- Depth-`D` Peri-LN Transformer rollout. -/
noncomputable def periLNRollout {d k H d_ff n : ℕ} (eps : ℝ) :
    ∀ {D : ℕ}, (Fin D → PeriLNBlock d k H d_ff) →
      Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ
  | 0, _, X0 => X0
  | D + 1, blocks, X0 => periLNBlockStep eps (blocks (Fin.last D))
      (periLNRollout eps (fun i : Fin D ↦ blocks i.castSucc) X0)

@[simp, grind =] lemma periLNRollout_zero {d k H d_ff n : ℕ} (eps : ℝ)
    (blocks : Fin 0 → PeriLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    periLNRollout eps blocks X0 = X0 := rfl

lemma periLNRollout_succ {d k H d_ff n D : ℕ} (eps : ℝ)
    (blocks : Fin (D + 1) → PeriLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    periLNRollout eps blocks X0 = periLNBlockStep eps (blocks (Fin.last D))
      (periLNRollout eps (fun i : Fin D ↦ blocks i.castSucc) X0) := rfl

/-- Scaled single Peri-LN block transition and depth-`D` rollout with step `dt`. -/
noncomputable def periLNBlockStepScaled {d k H d_ff n : ℕ} (dt eps : ℝ)
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ :=
  let U := X + dt • periLNAttn eps blk X
  U + dt • periLNFFN eps blk U

/-- Depth-`D` scaled Peri-LN Transformer rollout with residual step size `dt`. -/
noncomputable def periLNRolloutScaled {d k H d_ff n : ℕ} (dt eps : ℝ) :
    ∀ {D : ℕ}, (Fin D → PeriLNBlock d k H d_ff) →
      Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ
  | 0, _, X0 => X0
  | D + 1, blocks, X0 => periLNBlockStepScaled dt eps (blocks (Fin.last D))
      (periLNRolloutScaled dt eps (fun i : Fin D ↦ blocks i.castSucc) X0)

@[simp, grind =] theorem periLNRolloutScaled_one {d k H d_ff n D : ℕ} (eps : ℝ)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    periLNRolloutScaled 1 eps blocks X0 = periLNRollout eps blocks X0 := by
  induction D with
  | zero => rfl
  | succ D ih => simp only [periLNRolloutScaled, periLNRollout_succ, ih, periLNBlockStepScaled,
      one_smul, periLNBlockStep, periLNBlockMid]

/-- Nonnegative-real `ℓ^∞` norm `sup_l ‖v l‖₊` of `v : Fin d → ℝ`. -/
noncomputable def vecMaxAbsNN {d : ℕ} (v : Fin d → ℝ) : ℝ≥0 :=
  Finset.univ.sup (fun l ↦ ‖v l‖₊)

/-- Real-valued `ℓ^∞` norm of `v : Fin d → ℝ`. -/
noncomputable def vecMaxAbs {d : ℕ} (v : Fin d → ℝ) : ℝ := (vecMaxAbsNN v : ℝ)

lemma vecMaxAbs_def {d : ℕ} (v : Fin d → ℝ) : vecMaxAbs v = (vecMaxAbsNN v : ℝ) := rfl

theorem vecMaxAbs_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecMaxAbs v := NNReal.coe_nonneg _

theorem vecMaxAbs_apply_le {d : ℕ} (v : Fin d → ℝ) (l : Fin d) : |v l| ≤ vecMaxAbs v := by
  have h : ‖v l‖₊ ≤ vecMaxAbsNN v :=
    Finset.le_sup (f := fun j ↦ ‖v j‖₊) (Finset.mem_univ l)
  simpa [vecMaxAbs_def, Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr h)

theorem norm_apply_le_vecMaxAbs {d : ℕ} (v : Fin d → ℝ) (l : Fin d) : ‖v l‖ ≤ vecMaxAbs v := by
  simpa [Real.norm_eq_abs] using vecMaxAbs_apply_le v l

private lemma nnnorm_apply_le_sup_pair_left {D d : ℕ} (f g : Fin D → Fin d → ℝ)
    (i : Fin D) (l : Fin d) :
    ‖f i l‖₊ ≤ Finset.univ.sup fun j ↦ vecMaxAbsNN (f j) ⊔ vecMaxAbsNN (g j) :=
  ((Finset.le_sup (f := fun r ↦ ‖f i r‖₊) (Finset.mem_univ l)).trans le_sup_left).trans
    (Finset.le_sup (f := fun j ↦ vecMaxAbsNN (f j) ⊔ vecMaxAbsNN (g j)) (Finset.mem_univ i))

private lemma nnnorm_apply_le_sup_pair_right {D d : ℕ} (f g : Fin D → Fin d → ℝ)
    (i : Fin D) (l : Fin d) :
    ‖g i l‖₊ ≤ Finset.univ.sup fun j ↦ vecMaxAbsNN (f j) ⊔ vecMaxAbsNN (g j) :=
  ((Finset.le_sup (f := fun r ↦ ‖g i r‖₊) (Finset.mem_univ l)).trans le_sup_right).trans
    (Finset.le_sup (f := fun j ↦ vecMaxAbsNN (f j) ⊔ vecMaxAbsNN (g j)) (Finset.mem_univ i))

/-- Maximum `ℓ^∞` norm over all output LayerNorm gains in a Peri-LN stack (`ℝ≥0`). -/
noncomputable def periGammaMaxNN {D d k H d_ff : ℕ}
    (blocks : Fin D → PeriLNBlock d k H d_ff) : ℝ≥0 :=
  Finset.univ.sup fun i ↦
    vecMaxAbsNN (blocks i).lnAttnOut.gain ⊔ vecMaxAbsNN (blocks i).lnFFNOut.gain

/-- Maximum `ℓ^∞` norm `γ_max` over all output LayerNorm gains in a Peri-LN stack. -/
noncomputable def periGammaMax {D d k H d_ff : ℕ}
    (blocks : Fin D → PeriLNBlock d k H d_ff) : ℝ := (periGammaMaxNN blocks : ℝ)

lemma periGammaMax_def {D d k H d_ff : ℕ} (blocks : Fin D → PeriLNBlock d k H d_ff) :
    periGammaMax blocks = (periGammaMaxNN blocks : ℝ) := rfl

theorem periGammaMax_nonneg {D d k H d_ff : ℕ}
    (blocks : Fin D → PeriLNBlock d k H d_ff) : 0 ≤ periGammaMax blocks :=
  NNReal.coe_nonneg _

theorem periGammaMax_attn_apply_le {D d k H d_ff : ℕ}
    (blocks : Fin D → PeriLNBlock d k H d_ff) (i : Fin D) (l : Fin d) :
    ‖(blocks i).lnAttnOut.gain l‖ ≤ periGammaMax blocks :=
  NNReal.coe_le_coe.mpr (nnnorm_apply_le_sup_pair_left
    (fun j ↦ (blocks j).lnAttnOut.gain) (fun j ↦ (blocks j).lnFFNOut.gain) i l)

theorem periGammaMax_ffn_apply_le {D d k H d_ff : ℕ}
    (blocks : Fin D → PeriLNBlock d k H d_ff) (i : Fin D) (l : Fin d) :
    ‖(blocks i).lnFFNOut.gain l‖ ≤ periGammaMax blocks :=
  NNReal.coe_le_coe.mpr (nnnorm_apply_le_sup_pair_right
    (fun j ↦ (blocks j).lnAttnOut.gain) (fun j ↦ (blocks j).lnFFNOut.gain) i l)

theorem periGammaMax_castSucc_le {D d k H d_ff : ℕ}
    (blocks : Fin (D + 1) → PeriLNBlock d k H d_ff) :
    periGammaMax (fun i : Fin D ↦ blocks i.castSucc) ≤ periGammaMax blocks :=
  NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ Finset.le_sup (f := fun j ↦
    vecMaxAbsNN (blocks j).lnAttnOut.gain ⊔ vecMaxAbsNN (blocks j).lnFFNOut.gain)
    (Finset.mem_univ i.castSucc))

/-- Maximum `ℓ^∞` norm over all output LayerNorm biases in a Peri-LN stack (`ℝ≥0`). -/
noncomputable def periBetaMaxNN {D d k H d_ff : ℕ}
    (blocks : Fin D → PeriLNBlock d k H d_ff) : ℝ≥0 :=
  Finset.univ.sup fun i ↦
    vecMaxAbsNN (blocks i).lnAttnOut.bias ⊔ vecMaxAbsNN (blocks i).lnFFNOut.bias

/-- Maximum `ℓ^∞` norm `β_max` over all output LayerNorm biases in a Peri-LN stack. -/
noncomputable def periBetaMax {D d k H d_ff : ℕ}
    (blocks : Fin D → PeriLNBlock d k H d_ff) : ℝ := (periBetaMaxNN blocks : ℝ)

lemma periBetaMax_def {D d k H d_ff : ℕ} (blocks : Fin D → PeriLNBlock d k H d_ff) :
    periBetaMax blocks = (periBetaMaxNN blocks : ℝ) := rfl

theorem periBetaMax_nonneg {D d k H d_ff : ℕ}
    (blocks : Fin D → PeriLNBlock d k H d_ff) : 0 ≤ periBetaMax blocks :=
  NNReal.coe_nonneg _

theorem periBetaMax_attn_apply_le {D d k H d_ff : ℕ}
    (blocks : Fin D → PeriLNBlock d k H d_ff) (i : Fin D) (l : Fin d) :
    ‖(blocks i).lnAttnOut.bias l‖ ≤ periBetaMax blocks :=
  NNReal.coe_le_coe.mpr (nnnorm_apply_le_sup_pair_left
    (fun j ↦ (blocks j).lnAttnOut.bias) (fun j ↦ (blocks j).lnFFNOut.bias) i l)

theorem periBetaMax_ffn_apply_le {D d k H d_ff : ℕ}
    (blocks : Fin D → PeriLNBlock d k H d_ff) (i : Fin D) (l : Fin d) :
    ‖(blocks i).lnFFNOut.bias l‖ ≤ periBetaMax blocks :=
  NNReal.coe_le_coe.mpr (nnnorm_apply_le_sup_pair_right
    (fun j ↦ (blocks j).lnAttnOut.bias) (fun j ↦ (blocks j).lnFFNOut.bias) i l)

theorem periBetaMax_castSucc_le {D d k H d_ff : ℕ}
    (blocks : Fin (D + 1) → PeriLNBlock d k H d_ff) :
    periBetaMax (fun i : Fin D ↦ blocks i.castSucc) ≤ periBetaMax blocks :=
  NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ Finset.le_sup (f := fun j ↦
    vecMaxAbsNN (blocks j).lnAttnOut.bias ⊔ vecMaxAbsNN (blocks j).lnFFNOut.bias)
    (Finset.mem_univ i.castSucc))

end ParametersAndArchitecture

/-! ### Geometric Ellipsoid Theorems for LayerNorm and RMSNorm -/

section Ellipsoids

/-- LayerNorm ellipsoid `{z : Fin d → ℝ | (z - β) ⬝ᵥ (diag(γ⁻¹^2) *ᵥ (z - β)) = d}`. -/
def lnEllipsoid {d : ℕ} (γ β : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {z | (z - β) ⬝ᵥ (Matrix.diagonal (fun l ↦ (γ l)⁻¹ ^ 2) *ᵥ (z - β)) = (d : ℝ)}

theorem quad_diagonal_inv_sq_eq_sum {d : ℕ} (γ u : Fin d → ℝ) :
    u ⬝ᵥ (Matrix.diagonal (fun l ↦ (γ l)⁻¹ ^ 2) *ᵥ u) = ∑ l : Fin d, u l ^ 2 / γ l ^ 2 := by
  rw [dotProduct]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mulVec_diagonal, inv_pow]; ring

theorem mem_lnEllipsoid_iff {d : ℕ} {γ β z : Fin d → ℝ} :
    z ∈ lnEllipsoid γ β ↔ ∑ l : Fin d, (z l - β l) ^ 2 / γ l ^ 2 = (d : ℝ) := by
  simp only [lnEllipsoid, Set.mem_ofPred_eq, quad_diagonal_inv_sq_eq_sum, Pi.sub_apply]

/-- Unregularized LayerNorm ellipsoid membership in sum-of-squares and matrix quadratic forms. -/
theorem ellipsoid_mem_of_layerNorm {d : ℕ} (hd : 0 < d) {γ β x : Fin d → ℝ}
    (hvar : 0 < NeuralNetwork.coordVar x) (hγ : ∀ l : Fin d, γ l ≠ 0) :
    let z := NeuralNetwork.layerNorm 0 γ β x
    (∑ l : Fin d, (z l - β l) ^ 2 / (γ l) ^ 2 = (d : ℝ)) ∧
      ((z - β) ⬝ᵥ (Matrix.diagonal (fun l ↦ (γ l)⁻¹ ^ 2) *ᵥ (z - β)) = (d : ℝ)) := by
  dsimp only
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsum_eq :
      ∑ l : Fin d, (NeuralNetwork.layerNorm 0 γ β x l - β l) ^ 2 / (γ l) ^ 2 = (d : ℝ) := by
    have hterm (l : Fin d) :
        (NeuralNetwork.layerNorm 0 γ β x l - β l) ^ 2 / (γ l) ^ 2 =
          (x l - NeuralNetwork.coordMean x) ^ 2 / NeuralNetwork.coordVar x := by
      rw [NeuralNetwork.layerNorm_apply, add_sub_cancel_right, add_zero, mul_pow,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 (hγ l)), div_pow, Real.sq_sqrt hvar.le]
    calc
      ∑ l : Fin d, (NeuralNetwork.layerNorm 0 γ β x l - β l) ^ 2 / (γ l) ^ 2
        = (∑ l : Fin d, (x l - NeuralNetwork.coordMean x) ^ 2) / NeuralNetwork.coordVar x := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ ↦ hterm l
      _ = ((d : ℝ) * NeuralNetwork.coordVar x) / NeuralNetwork.coordVar x := by
          rw [NeuralNetwork.coordVar_def, mul_div_cancel₀ _ hd0]
      _ = (d : ℝ) := mul_div_cancel_right₀ _ hvar.ne'
  refine ⟨hsum_eq, ?_⟩
  rw [quad_diagonal_inv_sq_eq_sum]
  simpa [Pi.sub_apply] using hsum_eq

theorem layerNorm_mem_lnEllipsoid {d : ℕ} (hd : 0 < d) {γ β x : Fin d → ℝ}
    (hvar : 0 < NeuralNetwork.coordVar x) (hγ : ∀ l : Fin d, γ l ≠ 0) :
    NeuralNetwork.layerNorm 0 γ β x ∈ lnEllipsoid γ β :=
  mem_lnEllipsoid_iff.mpr (ellipsoid_mem_of_layerNorm hd hvar hγ).1

/-- Closed-ellipsoid bound for regularized LayerNorm when `0 ≤ eps` and `∀ l, γ l ≠ 0`. -/
theorem closedEllipsoid_mem_of_layerNorm_reg {d : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    {γ β x : Fin d → ℝ} (hγ : ∀ l : Fin d, γ l ≠ 0) :
    ∑ l : Fin d, (NeuralNetwork.layerNorm eps γ β x l - β l) ^ 2 / (γ l) ^ 2 ≤ (d : ℝ) := by
  by_cases hpos : 0 < NeuralNetwork.coordVar x + eps
  · have hterm (l : Fin d) :
        (NeuralNetwork.layerNorm eps γ β x l - β l) ^ 2 / (γ l) ^ 2 =
          (x l - NeuralNetwork.coordMean x) ^ 2 / (NeuralNetwork.coordVar x + eps) := by
      rw [NeuralNetwork.layerNorm_apply, add_sub_cancel_right, mul_pow,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 (hγ l)), div_pow, Real.sq_sqrt hpos.le]
    calc
      ∑ l : Fin d, (NeuralNetwork.layerNorm eps γ β x l - β l) ^ 2 / (γ l) ^ 2
        = (∑ l : Fin d, (x l - NeuralNetwork.coordMean x) ^ 2) /
            (NeuralNetwork.coordVar x + eps) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ ↦ hterm l
      _ = ((d : ℝ) * NeuralNetwork.coordVar x) / (NeuralNetwork.coordVar x + eps) := by
          rw [NeuralNetwork.sum_sq_sub_coordMean_eq]
      _ ≤ ((d : ℝ) * (NeuralNetwork.coordVar x + eps)) / (NeuralNetwork.coordVar x + eps) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right heps) (Nat.cast_nonneg d)) hpos.le
      _ = (d : ℝ) := mul_div_cancel_right₀ _ hpos.ne'
  · have hzero : NeuralNetwork.coordVar x + eps = 0 :=
      le_antisymm (not_lt.mp hpos) (add_nonneg (NeuralNetwork.coordVar_nonneg x) heps)
    have hsum_zero :
        ∑ l : Fin d, (NeuralNetwork.layerNorm eps γ β x l - β l) ^ 2 / (γ l) ^ 2 = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [NeuralNetwork.layerNorm_apply, hzero]
    rw [hsum_zero]; exact Nat.cast_nonneg d

/-- Entrywise coordinate bound `|layerNorm eps γ β x l - β l| ≤ |γ l| * √d` for `0 ≤ eps`. -/
theorem abs_layerNorm_sub_bias_le {d : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (γ β x : Fin d → ℝ) (l : Fin d) :
    |NeuralNetwork.layerNorm eps γ β x l - β l| ≤ |γ l| * Real.sqrt d := by
  have hunit_sq : ((x l - NeuralNetwork.coordMean x) /
      Real.sqrt (NeuralNetwork.coordVar x + eps)) ^ 2 ≤ (d : ℝ) := by
    by_cases hpos : 0 < NeuralNetwork.coordVar x + eps
    · rw [div_pow, Real.sq_sqrt hpos.le]
      have hle : (x l - NeuralNetwork.coordMean x) ^ 2 ≤ (d : ℝ) * NeuralNetwork.coordVar x := by
        rw [← NeuralNetwork.sum_sq_sub_coordMean_eq]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i - NeuralNetwork.coordMean x))
          (Finset.mem_univ l)
      calc
        (x l - NeuralNetwork.coordMean x) ^ 2 / (NeuralNetwork.coordVar x + eps)
          ≤ ((d : ℝ) * NeuralNetwork.coordVar x) / (NeuralNetwork.coordVar x + eps) :=
            div_le_div_of_nonneg_right hle hpos.le
        _ ≤ ((d : ℝ) * (NeuralNetwork.coordVar x + eps)) / (NeuralNetwork.coordVar x + eps) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right heps) (Nat.cast_nonneg d)) hpos.le
        _ = (d : ℝ) := mul_div_cancel_right₀ _ hpos.ne'
    · have hzero : NeuralNetwork.coordVar x + eps = 0 :=
        le_antisymm (not_lt.mp hpos) (add_nonneg (NeuralNetwork.coordVar_nonneg x) heps)
      simp [hzero]
  have hunit_abs :
      |(x l - NeuralNetwork.coordMean x) / Real.sqrt (NeuralNetwork.coordVar x + eps)| ≤
        Real.sqrt d := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hunit_sq
  rw [NeuralNetwork.layerNorm_apply, add_sub_cancel_right, abs_mul]
  exact mul_le_mul_of_nonneg_left hunit_abs (abs_nonneg (γ l))

/-- RMSNorm ellipsoid `{z : Fin d → ℝ | z ⬝ᵥ (diag(γ⁻¹^2) *ᵥ z) = d}`. -/
def rmsEllipsoid {d : ℕ} (γ : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {z | z ⬝ᵥ (Matrix.diagonal (fun l ↦ (γ l)⁻¹ ^ 2) *ᵥ z) = (d : ℝ)}

theorem mem_rmsEllipsoid_iff {d : ℕ} {γ z : Fin d → ℝ} :
    z ∈ rmsEllipsoid γ ↔ ∑ l : Fin d, z l ^ 2 / γ l ^ 2 = (d : ℝ) := by
  simp only [rmsEllipsoid, Set.mem_ofPred_eq, quad_diagonal_inv_sq_eq_sum]

/-- Unregularized RMSNorm ellipsoid membership in sum-of-squares and matrix quadratic forms. -/
theorem ellipsoid_mem_of_rmsNorm {d : ℕ} (hd : 0 < d) {γ x : Fin d → ℝ} (hx : x ≠ 0)
    (hγ : ∀ l : Fin d, γ l ≠ 0) :
    let z := rmsNormVec 0 γ x
    (∑ l : Fin d, (z l) ^ 2 / (γ l) ^ 2 = (d : ℝ)) ∧
      (z ⬝ᵥ (Matrix.diagonal (fun l ↦ (γ l)⁻¹ ^ 2) *ᵥ z) = (d : ℝ)) := by
  dsimp only
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have ⟨r₀, hr₀⟩ : ∃ r : Fin d, x r ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  have hsum_pos : 0 < ∑ r : Fin d, x r ^ 2 :=
    Finset.sum_pos' (fun r _ ↦ sq_nonneg (x r)) ⟨r₀, Finset.mem_univ r₀, sq_pos_iff.mpr hr₀⟩
  have hdenom_sq : rmsNormDenom 0 x ^ 2 = (∑ r : Fin d, x r ^ 2) / (d : ℝ) := by
    rw [rmsNormDenom_def, add_zero]; exact Real.sq_sqrt (div_nonneg hsum_pos.le hd_pos.le)
  have hsum_eq : ∑ l : Fin d, (rmsNormVec 0 γ x l) ^ 2 / (γ l) ^ 2 = (d : ℝ) := by
    have hterm (l : Fin d) : (rmsNormVec 0 γ x l) ^ 2 / (γ l) ^ 2 =
        x l ^ 2 / ((∑ r : Fin d, x r ^ 2) / (d : ℝ)) := by
      rw [rmsNormVec_apply, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 (hγ l)), div_pow,
        hdenom_sq]
    calc
      ∑ l : Fin d, (rmsNormVec 0 γ x l) ^ 2 / (γ l) ^ 2
        = (∑ l : Fin d, x l ^ 2) / ((∑ r : Fin d, x r ^ 2) / (d : ℝ)) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ ↦ hterm l
      _ = (d : ℝ) := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hsum_pos.ne']
  refine ⟨hsum_eq, ?_⟩
  rw [quad_diagonal_inv_sq_eq_sum]; exact hsum_eq

theorem rmsNormVec_mem_rmsEllipsoid {d : ℕ} (hd : 0 < d) {γ x : Fin d → ℝ} (hx : x ≠ 0)
    (hγ : ∀ l : Fin d, γ l ≠ 0) : rmsNormVec 0 γ x ∈ rmsEllipsoid γ :=
  mem_rmsEllipsoid_iff.mpr (ellipsoid_mem_of_rmsNorm hd hx hγ).1

/-- Closed-ellipsoid bound for regularized RMSNorm when `0 ≤ eps` and `∀ l, γ l ≠ 0`. -/
theorem closedEllipsoid_mem_of_rmsNorm_reg {d : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    {γ x : Fin d → ℝ} (hγ : ∀ l : Fin d, γ l ≠ 0) :
    ∑ l : Fin d, (rmsNormVec eps γ x l) ^ 2 / (γ l) ^ 2 ≤ (d : ℝ) := by
  by_cases hpos : 0 < (∑ r : Fin d, x r ^ 2) / d + eps
  · have hterm (l : Fin d) :
        (rmsNormVec eps γ x l) ^ 2 / (γ l) ^ 2 =
          x l ^ 2 / ((∑ r : Fin d, x r ^ 2) / d + eps) := by
      rw [rmsNormVec_apply, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 (hγ l)), div_pow,
        sq_rmsNormDenom heps]
    calc
      ∑ l : Fin d, (rmsNormVec eps γ x l) ^ 2 / (γ l) ^ 2
        = (∑ l : Fin d, x l ^ 2) / ((∑ r : Fin d, x r ^ 2) / d + eps) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ ↦ hterm l
      _ ≤ (∑ l : Fin d, x l ^ 2) / ((∑ r : Fin d, x r ^ 2) / d) := by
          by_cases h0 : ∑ r : Fin d, x r ^ 2 = 0
          · simp [h0]
          · have hsum_pos : 0 < ∑ r : Fin d, x r ^ 2 :=
              lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)
            by_cases hd0 : d = 0
            · subst hd0; simp at h0
            · have hden : 0 < (∑ r : Fin d, x r ^ 2) / d :=
                div_pos hsum_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0))
              exact div_le_div_of_nonneg_left hsum_pos.le hden (le_add_of_nonneg_right heps)
      _ ≤ (d : ℝ) := by
          by_cases h0 : ∑ r : Fin d, x r ^ 2 = 0
          · simp [h0]
          · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ h0]
  · have hzero : (∑ r : Fin d, x r ^ 2) / d + eps = 0 := le_antisymm (not_lt.mp hpos)
      (add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg d)) heps)
    have hsum_zero : ∑ l : Fin d, (rmsNormVec eps γ x l) ^ 2 / (γ l) ^ 2 = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [rmsNormVec_apply, rmsNormDenom_def, hzero]
    rw [hsum_zero]; exact Nat.cast_nonneg d

end Ellipsoids

/-! ### Non-Degenerate Concrete Peri-LN Witness -/

section Witness

private noncomputable def witnessX0 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun r j ↦ if j = 0 then (r : ℝ) else 2 * (r : ℝ) + 1

private noncomputable def witnessGammaIn : Fin 3 → ℝ := fun r ↦ (r : ℝ) + 1
private noncomputable def witnessBetaIn : Fin 3 → ℝ := fun r ↦ (r : ℝ) + (1 / 2 : ℝ)
private noncomputable def witnessGammaOut : Fin 3 → ℝ := fun r ↦ (r : ℝ) + 1
private noncomputable def witnessBetaOut : Fin 3 → ℝ := fun r ↦ 10 + (r : ℝ)

private noncomputable def witnessQ : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun a r ↦ if a.val = r.val then 1 else 0

private noncomputable def witnessK : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun a r ↦ if a.val = r.val then 2 else 1

private noncomputable def witnessV : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun a r ↦ (a : ℝ) + (r : ℝ) + 1

private noncomputable def witnessW : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun r a ↦ if r.val = a.val then 1 else (1 / 2 : ℝ)

private noncomputable def witnessMHA : MultiHeadAttn 3 2 2 :=
  ⟨fun h ↦ if h = 0 then ⟨witnessQ, witnessK, witnessV, witnessW⟩
    else ⟨(2 : ℝ) • witnessQ, witnessK, witnessV, (2 : ℝ) • witnessW⟩⟩

private noncomputable def witnessW1 : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun a r ↦ if a.val = r.val then 1 else (1 / 4 : ℝ)

private noncomputable def witnessW2 : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun r a ↦ if r.val = a.val then 1 else -(1 / 4 : ℝ)

private noncomputable def witnessBlock : PeriLNBlock 3 2 2 4 :=
  ⟨⟨witnessGammaIn, witnessBetaIn⟩, ⟨witnessGammaOut, witnessBetaOut⟩, witnessMHA,
    ⟨witnessGammaIn, witnessBetaIn⟩, ⟨witnessGammaOut, witnessBetaOut⟩,
    ⟨witnessW1, witnessW2, Real.tanh⟩⟩

private noncomputable def witnessBlocks : Fin 2 → PeriLNBlock 3 2 2 4 :=
  fun _ ↦ witnessBlock

private lemma witness_layerNorm_pos (Y : Matrix (Fin 3) (Fin 2) ℝ) (r : Fin 3) (j : Fin 2) :
    4 ≤ layerNormMat 1 witnessGammaOut witnessBetaOut Y r j := by
  have hsqrt3 : Real.sqrt (3 : ℕ) ≤ 2 := by
    have h4 : ((3 : ℕ) : ℝ) ≤ 2 ^ 2 := by norm_num
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt h4
  have hbound := abs_layerNorm_sub_bias_le zero_le_one witnessGammaOut witnessBetaOut (colVec Y j) r
  have hγ_le : |witnessGammaOut r| ≤ 3 := by fin_cases r <;> norm_num [witnessGammaOut]
  have hβ_ge : 10 ≤ witnessBetaOut r := by fin_cases r <;> norm_num [witnessBetaOut]
  have hdev_le : |layerNormMat 1 witnessGammaOut witnessBetaOut Y r j - witnessBetaOut r| ≤ 6 :=
    hbound.trans (by
      calc
        |witnessGammaOut r| * Real.sqrt (3 : ℕ) ≤ 3 * 2 :=
          mul_le_mul hγ_le hsqrt3 (Real.sqrt_nonneg _) (by norm_num)
        _ = 6 := by norm_num)
  linarith [(abs_le.mp hdev_le).1]

private lemma witness_rollout_00_ge :
    witnessX0 0 0 + 16 ≤ periLNRollout 1 witnessBlocks witnessX0 0 0 := by
  have hstep (Y : Matrix (Fin 3) (Fin 2) ℝ) :
      Y 0 0 + 8 ≤ periLNBlockStep 1 witnessBlock Y 0 0 := by
    rw [periLNBlockStep_def, periLNBlockMid_def, Matrix.add_apply, Matrix.add_apply]
    have ha : 4 ≤ periLNAttn 1 witnessBlock Y 0 0 := witness_layerNorm_pos _ 0 0
    have hf : 4 ≤ periLNFFN 1 witnessBlock (Y + periLNAttn 1 witnessBlock Y) 0 0 :=
      witness_layerNorm_pos _ 0 0
    linarith
  have hX1 := hstep witnessX0
  have hX2 := hstep (periLNBlockStep 1 witnessBlock witnessX0)
  rw [periLNRollout_succ, periLNRollout_succ, periLNRollout_zero]
  simp only [witnessBlocks]
  linarith

private lemma witnessX0_coordVar_pos (j : Fin 2) :
    0 < NeuralNetwork.coordVar (colVec witnessX0 j) := by
  fin_cases j
  · rw [NeuralNetwork.coordVar_def, Fin.sum_univ_three]
    norm_num [witnessX0, NeuralNetwork.coordMean_def, Fin.sum_univ_three]
  · rw [NeuralNetwork.coordVar_def, Fin.sum_univ_three]
    norm_num [witnessX0, NeuralNetwork.coordMean_def, Fin.sum_univ_three]

/-- Concrete non-degenerate Peri-LN witness (`D = 2, d = 3, n = 2, H = 2, k = 2, d_ff = 4`)
with nonconstant tokens, distinct nonzero gains, nonzero biases, nonzero weights, `Real.tanh`
activation, unregularized LayerNorm ellipsoid membership on `X0`, and nontrivial depth-2 rollout. -/
theorem exists_nondegenerate_periLN_rollout :
    ∃ (blocks : Fin 2 → PeriLNBlock 3 2 2 4) (X0 : Matrix (Fin 3) (Fin 2) ℝ),
      (∀ j : Fin 2, NeuralNetwork.coordVar (colVec X0 j) ≠ 0) ∧
      (∀ i : Fin 2,
        (∀ l : Fin 3, (blocks i).lnAttnOut.gain l ≠ 0) ∧
        Function.Injective (blocks i).lnAttnOut.gain ∧
        (blocks i).lnAttnOut.bias ≠ 0 ∧
        (∀ l : Fin 3, (blocks i).lnFFNOut.gain l ≠ 0) ∧
        Function.Injective (blocks i).lnFFNOut.gain ∧
        (blocks i).lnFFNOut.bias ≠ 0) ∧
      (∀ i : Fin 2, ∀ h : Fin 2,
        ((blocks i).attn.heads h).Q ≠ 0 ∧
        ((blocks i).attn.heads h).K ≠ 0 ∧
        ((blocks i).attn.heads h).V ≠ 0 ∧
        ((blocks i).attn.heads h).W ≠ 0) ∧
      (∀ i : Fin 2,
        (blocks i).ffn.W1 ≠ 0 ∧ (blocks i).ffn.W2 ≠ 0 ∧ (blocks i).ffn.act = Real.tanh) ∧
      (∀ j : Fin 2,
        colVec (layerNormMat 0 (blocks 0).lnAttnOut.gain (blocks 0).lnAttnOut.bias X0) j ∈
          lnEllipsoid (blocks 0).lnAttnOut.gain (blocks 0).lnAttnOut.bias) ∧
      periLNRollout 1 blocks X0 ≠ X0 ∧
      periLNRollout 1 blocks X0 ≠ 0 := by
  refine ⟨witnessBlocks, witnessX0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j ↦ (witnessX0_coordVar_pos j).ne'
  · intro i
    have hγ_ne : ∀ l : Fin 3, witnessGammaOut l ≠ 0 := fun l ↦ by
      fin_cases l <;> norm_num [witnessGammaOut]
    have hγ_inj : Function.Injective witnessGammaOut := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [witnessGammaOut] at hab ⊢
    have hβ_ne : witnessBetaOut ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0; norm_num [witnessBetaOut] at h0
    exact ⟨hγ_ne, hγ_inj, hβ_ne, hγ_ne, hγ_inj, hβ_ne⟩
  · intro i h
    have hQ0 : witnessQ ≠ 0 := fun h0 ↦ by
      have := congrFun (congrFun h0 0) 0; norm_num [witnessQ] at this
    have hK0 : witnessK ≠ 0 := fun h0 ↦ by
      have := congrFun (congrFun h0 0) 0; norm_num [witnessK] at this
    have hV0 : witnessV ≠ 0 := fun h0 ↦ by
      have := congrFun (congrFun h0 0) 0; norm_num [witnessV] at this
    have hW0 : witnessW ≠ 0 := fun h0 ↦ by
      have := congrFun (congrFun h0 0) 0; norm_num [witnessW] at this
    fin_cases h
    · exact ⟨hQ0, hK0, hV0, hW0⟩
    · refine ⟨?_, hK0, hV0, ?_⟩
      · intro h0; have := congrFun (congrFun h0 0) 0
        norm_num [witnessBlocks, witnessBlock, witnessMHA, witnessQ] at this
      · intro h0; have := congrFun (congrFun h0 0) 0
        norm_num [witnessBlocks, witnessBlock, witnessMHA, witnessW] at this
  · intro i
    refine ⟨?_, ?_, rfl⟩
    · intro h0; have := congrFun (congrFun h0 0) 0
      norm_num [witnessBlocks, witnessBlock, witnessW1] at this
    · intro h0; have := congrFun (congrFun h0 0) 0
      norm_num [witnessBlocks, witnessBlock, witnessW2] at this
  · intro j
    have hγ_ne : ∀ l : Fin 3, witnessGammaOut l ≠ 0 := fun l ↦ by
      fin_cases l <;> norm_num [witnessGammaOut]
    rw [colVec_layerNormMat]
    exact layerNorm_mem_lnEllipsoid (by norm_num) (witnessX0_coordVar_pos j) hγ_ne
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    linarith [witness_rollout_00_ge]
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [Matrix.zero_apply] at h00
    have hX0_00 : witnessX0 0 0 = 0 := by norm_num [witnessX0]
    linarith [witness_rollout_00_ge]

end Witness

end Papers.arxiv_2510_09904
