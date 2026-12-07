module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke He, Le He, Lisheng Fan, Xianfu Lei,
   Thang X. Vu, George K. Karagiannidis, Symeon Chatzinotas, "SCA-LLM: Spectral-Attentive
   LLM-Based Wireless World Modeling for Agentic Communications", arXiv:2509.08139 (v2),
   https://arxiv.org/abs/2509.08139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import Papers.arxiv_2509_08139.SpectralDCT

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spectral-Attentive Adapter, Selective GPT-2 Backbone, and Output Head of SCA-LLM

This module formalizes the sequential operator components of the SCA-LLM wireless channel
prediction architecture (`arXiv:2509.08139v2`) under standard Lean axioms, complementing the
two-dimensional Discrete Cosine Transform and Multi-Spectral Channel Attention foundations in
`Papers.arxiv_2509_08139.SpectralDCT`.

We formalize global 3-D tensor normalization and de-normalization (`tensorMean`, `tensorVar`,
`tensorStd`, `normalizeTensor`, `denormalizeTensor`), proving nonnegativity, the exact
non-constancy characterization of positive standard deviation, standardization to zero mean and
unit variance/standard deviation, exact round-trip invertibility, positive affine scale-shift
invariance, and regularity (`ContinuousAt` and `ContDiff`). We then construct the spectral-attentive
adapter (`reshapeFeatureEquiv`, `flattenFeatureEquiv`, `CSIEmbeddingLayer`, `zeroPad2DRadius1`,
`Conv2D3x3Same`, `SCAModule`), the LLM embedding and selectively fine-tuned causal GPT-2 decoder
backbone (`LLMEmbeddingLayer`, `GPT2FrozenBlockCore`, `GPT2TrainableBlockLN`, `GPT2DecoderBlock`,
`GPT2Backbone`, `evalGPT2Stack`), and the two-stage feature-and-temporal output head
(`permuteTimeFeatEquiv`, `OutputHead`), establishing smoothness, causal autoregressive invariance,
width-`1` 1-D convolution realizations, and strict trainable-versus-frozen parameter bounds across
both general hyperparameters and the experimental `4 × 4` MIMO-OFDM GPT-2 configuration.

## Main declarations

- `Papers.arxiv_2509_08139.tensorMean`, `Papers.arxiv_2509_08139.tensorVar`,
  `Papers.arxiv_2509_08139.tensorStd`, `Papers.arxiv_2509_08139.normalizeTensor`,
  `Papers.arxiv_2509_08139.denormalizeTensor`: global 3-D CSI tensor statistics, normalization,
  and de-normalization with non-constancy, standardization, invertibility, scale-shift invariance,
  and regularity theorems.
- `Papers.arxiv_2509_08139.reshapeFeatureEquiv`, `Papers.arxiv_2509_08139.flattenFeatureEquiv`,
  `Papers.arxiv_2509_08139.twoAffineSeq_eq_conv1D_kSize_one`,
  `Papers.arxiv_2509_08139.CSIEmbeddingLayer`: feature-map reshaping linear equivalences,
  pointwise CSI embedding layer, `C^∞` smoothness, and `kSize = 1` `Conv1DLayer` realization.
- `Papers.arxiv_2509_08139.zeroPad2DRadius1`, `Papers.arxiv_2509_08139.Conv2D3x3Same`,
  `Papers.arxiv_2509_08139.SCAModule`: radius-`1` zero-padded `3 × 3` 2-D convolution (with
  spatial preservation, zero-bias linearity, `3 × 3` receptive-field locality, and `C^∞`
  smoothness) and complete Spectral Channel Adaptation module.
- `Papers.arxiv_2509_08139.LLMEmbeddingLayer`, `Papers.arxiv_2509_08139.GPT2FrozenBlockCore`,
  `Papers.arxiv_2509_08139.GPT2TrainableBlockLN`, `Papers.arxiv_2509_08139.GPT2DecoderBlock`,
  `Papers.arxiv_2509_08139.GPT2Backbone`, `Papers.arxiv_2509_08139.evalGPT2Stack`: LLM feature
  and positional embedding, frozen MHSA/FFN vs trainable LN decoder blocks, causal autoregressive
  invariance, `ContDiff` smoothness, and selective fine-tuning parameter bounds.
- `Papers.arxiv_2509_08139.permuteTimeFeatEquiv`, `Papers.arxiv_2509_08139.OutputHead`:
  involutive time-feature tensor permutation and dual-projection output head with `C^∞` smoothness
  and `kSize = 1` `Conv1DLayer` correspondence.

## Source correspondence

From `manuscript.tex` and `figs/proposed_method.pdf`:

- Section IV-A Eq. (9) (lines 265–274): `tensorMean`, `tensorVar`,
  `tensorStd`, `normalizeTensor`, `tensorStd_pos_iff_exists_ne`, `normalizeTensor_standardization`,
  `normalizeTensor_affine`, `continuousAt_normalizeTensor`.
- Section IV-B-1 Eq. (10) (lines 277–290): `reshapeFeatureEquiv`,
  `CSIEmbeddingLayer`, `CSIEmbeddingLayer.eval`, `CSIEmbeddingLayer.linearProj_eq_conv1D_kSize_one`.
- Section IV-B-2 Eqs. (11)–(13) (lines 291–333):
  `zeroPad2DRadius1`, `Conv2D3x3Same`,
  `Conv2D3x3Same.eval_eq_of_nbhd_eq`, `SCAModule`, `SCAModule.eval`.
- Section IV-C-1 Eqs. (14)–(15) (lines 337–356): `flattenFeatureEquiv`, `LLMEmbeddingLayer`,
  `LLMEmbeddingLayer.evalProj`, `LLMEmbeddingLayer.eval`.
- Section IV-C-2 Eq. (16) (lines 358–375), Section V-B (line 443),
  Section V-C (line 455), and `figs/proposed_method.pdf`: `GPT2FrozenBlockCore`,
  `GPT2TrainableBlockLN`, `GPT2DecoderBlock`, `GPT2Backbone`, `evalGPT2Stack`,
  `evalGPT2Stack_causal_congr`, `gpt2StackTrainableLNParamCount_lt_gpt2StackFrozenParamCount`.
- Section IV-D Eqs. (17)–(18) (lines 377–399): `permuteTimeFeatEquiv`, `OutputHead`,
  `OutputHead.featureProj`, `OutputHead.temporalProj`, `OutputHead.eval`.
- Section IV-E Eq. (19) (lines 400–409): `denormalizeTensor`,
  `denormalizeTensor_div_sub`, `denormalizeTensor_normalizeTensor`, `div_sub_denormalizeTensor`.

## Formalization Notes

- In `exists_sca_llm_experimental_parameter_budget`, three choices specialize the Section V-B–C
  parameter audit: (1) MSCA bottleneck reduction factor $R = 16$ (`L_red = 8` at `L_c = 128`),
  since $R$ is unspecified in `manuscript.tex` (whereas `SpectralDCT` uses `L_red = 16` for its
  separation witness); (2) `LLMEmbeddingLayer.posEmb` counts the $L \times E_g = 24 \times 768$
  positional matrix $\mathbf{P}$ of Eq. (15) rather than GPT-2's full `1024`-position table; and
  (3) `GPT2Backbone` omits GPT-2's standalone post-block final LayerNorm `ln_f` (not mentioned in
  Section IV-C-2; including it would add $2 E_g = 1{,}536$ trainable parameters).
-/

public section

namespace Papers.arxiv_2509_08139

open scoped BigOperators Matrix.Norms.Frobenius

/-- Valid-padded 1-D convolution output length `T - kSize + 1` (or `0` when degenerate). -/
def validOutLen (T kSize : ℕ) : ℕ :=
  if 0 < kSize ∧ kSize ≤ T then T - kSize + 1 else 0

lemma validOutLen_one (T : ℕ) : validOutLen T 1 = T := by
  unfold validOutLen; split_ifs <;> omega

/-- 1-D convolutional layer mapping `inCh` channels to `outCh` channels with kernel width `kSize`.
-/
structure Conv1DLayer (inCh outCh kSize : ℕ) where
  /-- Convolutional filter kernel weights `K ∈ ℝ^{outCh × inCh × kSize}`. -/
  kernel : Fin outCh → Fin inCh → Fin kSize → ℝ
  /-- Per-output-channel bias vector `b ∈ ℝ^{outCh}`. -/
  bias : Fin outCh → ℝ

namespace Conv1DLayer

/-- Construct a width-`1` `Conv1DLayer` from an `AffineLayer`. -/
def ofAffineLayer {inCh outCh : ℕ} (A : NeuralNetwork.AffineLayer inCh outCh) :
    Conv1DLayer inCh outCh 1 where
  kernel c_out c_in _ := A.weight c_out c_in
  bias := A.bias

/-- Valid-padded 1-D convolution evaluation along a sequence of length `T`. -/
def validEval {inCh outCh kSize T : ℕ} (C : Conv1DLayer inCh outCh kSize)
    (x : Fin T → Fin inCh → ℝ) : Fin (validOutLen T kSize) → Fin outCh → ℝ :=
  fun t c_out ↦
    (∑ c_in : Fin inCh, ∑ k : Fin kSize,
      C.kernel c_out c_in k * x ⟨t.val + k.val, by
        have ht := t.isLt; have hk := k.isLt; unfold validOutLen at ht; split_ifs at ht <;> omega⟩
        c_in) + C.bias c_out

/-- Extract the underlying pointwise `AffineLayer` of a width-`1` `Conv1DLayer`. -/
def toAffineLayer {inCh outCh : ℕ} (C : Conv1DLayer inCh outCh 1) :
    NeuralNetwork.AffineLayer inCh outCh where
  weight := Matrix.of fun c_out c_in ↦ C.kernel c_out c_in 0
  bias := C.bias

lemma toAffineLayer_ofAffineLayer {inCh outCh : ℕ} (A : NeuralNetwork.AffineLayer inCh outCh) :
    (ofAffineLayer A).toAffineLayer = A := by cases A; rfl

lemma validEval_kSize_one_eq_affineLayer {inCh outCh T : ℕ} (C : Conv1DLayer inCh outCh 1)
    (x : Fin T → Fin inCh → ℝ) (t : Fin (validOutLen T 1)) :
    C.validEval x t = C.toAffineLayer.eval (x (t.cast (validOutLen_one T))) := by
  ext c_out; cases C
  simp only [validEval, Fin.sum_univ_one, Fin.val_zero, add_zero,
    NeuralNetwork.AffineLayer.eval_apply, toAffineLayer, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rfl

end Conv1DLayer

/-! ### Private Smoothness Combinator and 1-D Convolution Pointwise Helper -/

private lemma contDiff_map2 {α β : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] {B L : ℕ} {f : α → β} {r : WithTop ℕ∞}
    (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (fun (X : Fin B → Fin L → α) (b : Fin B) (l : Fin L) ↦ f (X b l)) :=
  contDiff_pi.mpr fun b ↦ contDiff_pi.mpr fun l ↦
    hf.comp ((contDiff_apply ℝ (fun _ : Fin L ↦ α) l).comp
      (contDiff_apply ℝ (fun _ : Fin B ↦ Fin L → α) b))

private lemma contDiff_proj3 {B T N : ℕ} (b : Fin B) (t : Fin T) (i : Fin N) {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun H : Fin B → Fin T → Fin N → ℝ ↦ H b t i) :=
  (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) i).comp
    ((contDiff_apply ℝ (fun _ : Fin T ↦ Fin N → ℝ) t).comp
      (contDiff_apply ℝ (fun _ : Fin B ↦ Fin T → Fin N → ℝ) b))

/-- Two sequential pointwise `AffineLayer` projections along a sequence of length `T` agree at
every step with two sequential width-`1` `Conv1DLayer`s constructed via `ofAffineLayer`. -/
theorem twoAffineSeq_eq_conv1D_kSize_one {d₁ d₂ d₃ T : ℕ}
    (A₁ : NeuralNetwork.AffineLayer d₁ d₂) (A₂ : NeuralNetwork.AffineLayer d₂ d₃)
    (x : Fin T → Fin d₁ → ℝ) (t : Fin T) :
    let c1 := Conv1DLayer.ofAffineLayer A₁
    let c2 := Conv1DLayer.ofAffineLayer A₂
    let hlen : T = validOutLen (validOutLen T 1) 1 := by
      rw [validOutLen_one, validOutLen_one]
    A₂.eval (A₁.eval (x t)) = c2.validEval (c1.validEval x) (t.cast hlen) := by
  dsimp only
  rw [Conv1DLayer.validEval_kSize_one_eq_affineLayer, Conv1DLayer.toAffineLayer_ofAffineLayer,
    Conv1DLayer.validEval_kSize_one_eq_affineLayer, Conv1DLayer.toAffineLayer_ofAffineLayer]; rfl

/-! ### Global 3-D Tensor Normalization and De-Normalization -/

/-- Global arithmetic mean across all batch, time, and feature entries of a 3-D real tensor
`H : Fin B → Fin T → Fin N → ℝ` (totalized to `0` if `B = 0`, `T = 0`, or `N = 0`). -/
noncomputable def tensorMean {B T N : ℕ} (H : Fin B → Fin T → Fin N → ℝ) : ℝ :=
  (∑ b : Fin B, ∑ t : Fin T, ∑ i : Fin N, H b t i) / ((B : ℝ) * (T : ℝ) * (N : ℝ))

lemma tensorMean_def {B T N : ℕ} (H : Fin B → Fin T → Fin N → ℝ) :
    tensorMean H =
      (∑ b : Fin B, ∑ t : Fin T, ∑ i : Fin N, H b t i) / ((B : ℝ) * (T : ℝ) * (N : ℝ)) := by rfl

/-- Global empirical variance across all batch, time, and feature entries of `H` (totalized to `0`
if `B = 0`, `T = 0`, or `N = 0`). -/
noncomputable def tensorVar {B T N : ℕ} (H : Fin B → Fin T → Fin N → ℝ) : ℝ :=
  (∑ b : Fin B, ∑ t : Fin T, ∑ i : Fin N, (H b t i - tensorMean H) ^ 2) /
    ((B : ℝ) * (T : ℝ) * (N : ℝ))

lemma tensorVar_def {B T N : ℕ} (H : Fin B → Fin T → Fin N → ℝ) :
    tensorVar H =
      (∑ b : Fin B, ∑ t : Fin T, ∑ i : Fin N, (H b t i - tensorMean H) ^ 2) /
        ((B : ℝ) * (T : ℝ) * (N : ℝ)) := by rfl

/-- Global empirical standard deviation $\sigma_{\mathbf{H}} = \sqrt{\mathrm{Var}(\mathbf{H})}$
across all entries of `H`. -/
noncomputable def tensorStd {B T N : ℕ} (H : Fin B → Fin T → Fin N → ℝ) : ℝ :=
  Real.sqrt (tensorVar H)

lemma tensorStd_def {B T N : ℕ} (H : Fin B → Fin T → Fin N → ℝ) :
    tensorStd H = Real.sqrt (tensorVar H) := by rfl

/-- Element-wise global standardization $\mathbf{H}_{\mathrm{norm}} = (\mathbf{H} -
\mu_{\mathbf{H}}) / \sigma_{\mathbf{H}}$ of a 3-D tensor `H` (`0 < tensorStd H` guards division). -/
noncomputable def normalizeTensor {B T N : ℕ}
    (H : Fin B → Fin T → Fin N → ℝ) : Fin B → Fin T → Fin N → ℝ :=
  fun b t i ↦ (H b t i - tensorMean H) / tensorStd H

lemma normalizeTensor_def {B T N : ℕ} (H : Fin B → Fin T → Fin N → ℝ) :
    normalizeTensor H = fun b t i ↦ (H b t i - tensorMean H) / tensorStd H := by rfl

@[simp, grind =]
lemma normalizeTensor_apply {B T N : ℕ} (H : Fin B → Fin T → Fin N → ℝ)
    (b : Fin B) (t : Fin T) (i : Fin N) :
    normalizeTensor H b t i = (H b t i - tensorMean H) / tensorStd H := by rfl

/-- Element-wise de-normalization $\hat{\mathbf{H}}_{\mathrm{pred}} =
\hat{\mathbf{H}}_{\mathrm{norm}} \cdot \sigma + \mu$ back to the original CSI scale. -/
def denormalizeTensor {B P N : ℕ} (mu sigma : ℝ)
    (H_norm : Fin B → Fin P → Fin N → ℝ) : Fin B → Fin P → Fin N → ℝ :=
  fun b p i ↦ H_norm b p i * sigma + mu

lemma denormalizeTensor_def {B P N : ℕ} (mu sigma : ℝ) (H_norm : Fin B → Fin P → Fin N → ℝ) :
    denormalizeTensor mu sigma H_norm = fun b p i ↦ H_norm b p i * sigma + mu := by rfl

@[simp, grind =]
lemma denormalizeTensor_apply {B P N : ℕ} (mu sigma : ℝ)
    (H_norm : Fin B → Fin P → Fin N → ℝ) (b : Fin B) (p : Fin P) (i : Fin N) :
    denormalizeTensor mu sigma H_norm b p i = H_norm b p i * sigma + mu := by rfl

/-- Global tensor variance `tensorVar H` is always nonnegative. -/
theorem tensorVar_nonneg {B T N : ℕ} (H : Fin B → Fin T → Fin N → ℝ) : 0 ≤ tensorVar H := by
  rw [tensorVar_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

/-- Global tensor standard deviation `tensorStd H` is always nonnegative. -/
theorem tensorStd_nonneg {B T N : ℕ} (H : Fin B → Fin T → Fin N → ℝ) : 0 ≤ tensorStd H :=
  Real.sqrt_nonneg _

@[simp, grind =]
lemma sq_tensorStd {B T N : ℕ} (H : Fin B → Fin T → Fin N → ℝ) :
    tensorStd H ^ 2 = tensorVar H :=
  Real.sq_sqrt (tensorVar_nonneg H)

/-- On nonempty dimensions, the global mean of a constant 3-D tensor `fun _ _ _ ↦ c` is `c`. -/
theorem tensorMean_const {B T N : ℕ} (hB : 0 < B) (hT : 0 < T) (hN : 0 < N) (c : ℝ) :
    tensorMean (fun (_ : Fin B) (_ : Fin T) (_ : Fin N) ↦ c) = c := by
  have : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [tensorMean_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- On nonempty dimensions, the centered deviations `H b t i - tensorMean H` sum to `0`. -/
theorem sum_sub_tensorMean_eq_zero {B T N : ℕ} (hB : 0 < B) (hT : 0 < T) (hN : 0 < N)
    (H : Fin B → Fin T → Fin N → ℝ) :
    (∑ b : Fin B, ∑ t : Fin T, ∑ i : Fin N, (H b t i - tensorMean H)) = 0 := by
  have : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, tensorMean_def]; field_simp; ring

/-- Exact non-constancy characterization of positive standard deviation: for `0 < B`, `0 < T`, and
`0 < N`, `0 < tensorStd H` holds if and only if `H` takes at least two distinct entry values. -/
theorem tensorStd_pos_iff_exists_ne {B T N : ℕ} (hB : 0 < B) (hT : 0 < T) (hN : 0 < N)
    (H : Fin B → Fin T → Fin N → ℝ) :
    0 < tensorStd H ↔
      ∃ (b₁ : Fin B) (t₁ : Fin T) (i₁ : Fin N)
        (b₂ : Fin B) (t₂ : Fin T) (i₂ : Fin N), H b₁ t₁ i₁ ≠ H b₂ t₂ i₂ := by
  have hdenom : 0 < (B : ℝ) * (T : ℝ) * (N : ℝ) := by positivity
  rw [tensorStd_def, Real.sqrt_pos, tensorVar_def, div_pos_iff_of_pos_right hdenom]
  constructor
  · intro hsum
    obtain ⟨b₁, t₁, i₁, hne⟩ : ∃ b₁ t₁ i₁, H b₁ t₁ i₁ ≠ tensorMean H := by
      by_contra! hall; simp [hall] at hsum
    by_contra! hconst
    have hfun : H = fun _ _ _ ↦ H b₁ t₁ i₁ :=
      funext fun b₂ ↦ funext fun t₂ ↦ funext fun i₂ ↦ (hconst b₁ t₁ i₁ b₂ t₂ i₂).symm
    exact hne ((congrArg tensorMean hfun).trans (tensorMean_const hB hT hN _)).symm
  · rintro ⟨b₁, t₁, i₁, b₂, t₂, i₂, hne⟩
    obtain ⟨b₀, t₀, i₀, h₀⟩ : ∃ b t i, H b t i ≠ tensorMean H := by
      by_cases h1 : H b₁ t₁ i₁ = tensorMean H
      · exact ⟨b₂, t₂, i₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
      · exact ⟨b₁, t₁, i₁, h1⟩
    have hsq : 0 < (H b₀ t₀ i₀ - tensorMean H) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h₀)
    have hle := Finset.single_le_sum (f := fun b : Fin B ↦ ∑ t : Fin T, ∑ i : Fin N,
      (H b t i - tensorMean H) ^ 2) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b₀)
    have hle' := Finset.single_le_sum (f := fun t : Fin T ↦ ∑ i : Fin N,
      (H b₀ t i - tensorMean H) ^ 2) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ t₀)
    have hle'' := Finset.single_le_sum (f := fun i : Fin N ↦ (H b₀ t₀ i - tensorMean H) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    linarith

/-- On nonempty dimensions, `normalizeTensor H` always has zero global mean. -/
theorem tensorMean_normalizeTensor {B T N : ℕ} (hB : 0 < B) (hT : 0 < T) (hN : 0 < N)
    (H : Fin B → Fin T → Fin N → ℝ) :
    tensorMean (normalizeTensor H) = 0 := by
  rw [tensorMean_def]; simp only [normalizeTensor_apply, ← Finset.sum_div]
  rw [sum_sub_tensorMean_eq_zero hB hT hN H, zero_div, zero_div]

/-- Standardization of variance (`0 < B`, `0 < T`, `0 < N`, `0 < tensorStd H`). -/
theorem tensorVar_normalizeTensor {B T N : ℕ} (hB : 0 < B) (hT : 0 < T) (hN : 0 < N)
    {H : Fin B → Fin T → Fin N → ℝ} (hstd : 0 < tensorStd H) :
    tensorVar (normalizeTensor H) = 1 := by
  have hvar_ne : tensorVar H ≠ 0 := fun h0 ↦ by
    rw [tensorStd_def, h0, Real.sqrt_zero] at hstd; exact lt_irrefl 0 hstd
  rw [tensorVar_def, tensorMean_normalizeTensor hB hT hN H]
  simp only [normalizeTensor_apply, sub_zero, div_pow, sq_tensorStd, ← Finset.sum_div]
  rw [div_right_comm, ← tensorVar_def, div_self hvar_ne]

/-- Standardization of standard deviation (`0 < B`, `0 < T`, `0 < N`, `0 < tensorStd H`). -/
theorem tensorStd_normalizeTensor {B T N : ℕ} (hB : 0 < B) (hT : 0 < T) (hN : 0 < N)
    {H : Fin B → Fin T → Fin N → ℝ} (hstd : 0 < tensorStd H) :
    tensorStd (normalizeTensor H) = 1 := by
  rw [tensorStd_def, tensorVar_normalizeTensor hB hT hN hstd, Real.sqrt_one]

/-- Combined standardization theorem: `normalizeTensor H` has mean `0`, variance `1`, and standard
deviation `1` whenever `0 < B`, `0 < T`, `0 < N`, and `0 < tensorStd H`. -/
theorem normalizeTensor_standardization {B T N : ℕ} (hB : 0 < B) (hT : 0 < T) (hN : 0 < N)
    {H : Fin B → Fin T → Fin N → ℝ} (hstd : 0 < tensorStd H) :
    tensorMean (normalizeTensor H) = 0 ∧
      tensorVar (normalizeTensor H) = 1 ∧
      tensorStd (normalizeTensor H) = 1 :=
  ⟨tensorMean_normalizeTensor hB hT hN H,
    tensorVar_normalizeTensor hB hT hN hstd,
    tensorStd_normalizeTensor hB hT hN hstd⟩

/-- De-normalizing `(H - mu) / sigma` with `(mu, sigma)` recovers `H` whenever `sigma ≠ 0`. -/
theorem denormalizeTensor_div_sub {B P N : ℕ} (mu : ℝ) {sigma : ℝ} (hsigma : sigma ≠ 0)
    (H : Fin B → Fin P → Fin N → ℝ) :
    denormalizeTensor mu sigma (fun b p i ↦ (H b p i - mu) / sigma) = H := by
  ext b p i; simp only [denormalizeTensor_apply, div_mul_cancel₀ _ hsigma, sub_add_cancel]

/-- Exact round-trip recovery of `normalizeTensor` by `denormalizeTensor` (`0 < tensorStd H`). -/
@[simp, grind =]
theorem denormalizeTensor_normalizeTensor {B T N : ℕ} {H : Fin B → Fin T → Fin N → ℝ}
    (hstd : 0 < tensorStd H) :
    denormalizeTensor (tensorMean H) (tensorStd H) (normalizeTensor H) = H :=
  denormalizeTensor_div_sub (tensorMean H) hstd.ne' H

/-- Left-inverse round-trip identity for `denormalizeTensor mu sigma` (`sigma ≠ 0`). -/
theorem div_sub_denormalizeTensor {B P N : ℕ} (mu : ℝ) {sigma : ℝ} (hsigma : sigma ≠ 0)
    (H_norm : Fin B → Fin P → Fin N → ℝ) :
    (fun b p i ↦ (denormalizeTensor mu sigma H_norm b p i - mu) / sigma) = H_norm := by
  ext b p i
  simp only [denormalizeTensor_apply, add_sub_cancel_right, mul_div_cancel_right₀ _ hsigma]

/-- Affine equivariance of `tensorMean` on nonempty dimensions (`0 < B`, `0 < T`, `0 < N`). -/
theorem tensorMean_affine {B T N : ℕ} (hB : 0 < B) (hT : 0 < T) (hN : 0 < N)
    (a c : ℝ) (H : Fin B → Fin T → Fin N → ℝ) :
    tensorMean (fun b t i ↦ a * H b t i + c) = a * tensorMean H + c := by
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [tensorMean_def, tensorMean_def]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Quadratic scale equivariance and shift invariance of `tensorVar` on nonempty dimensions. -/
theorem tensorVar_affine {B T N : ℕ} (hB : 0 < B) (hT : 0 < T) (hN : 0 < N)
    (a c : ℝ) (H : Fin B → Fin T → Fin N → ℝ) :
    tensorVar (fun b t i ↦ a * H b t i + c) = a ^ 2 * tensorVar H := by
  rw [tensorVar_def, tensorMean_affine hB hT hN a c H, tensorVar_def]
  have hterm : ∀ (b : Fin B) (t : Fin T) (i : Fin N),
      (a * H b t i + c - (a * tensorMean H + c)) ^ 2 = a ^ 2 * (H b t i - tensorMean H) ^ 2 :=
    fun _ _ _ ↦ by ring
  simp only [hterm, ← Finset.mul_sum, mul_div_assoc]

/-- Positive affine scale equivariance and shift invariance of `tensorStd` (`0 < a`). -/
theorem tensorStd_affine {B T N : ℕ} (hB : 0 < B) (hT : 0 < T) (hN : 0 < N)
    {a : ℝ} (ha : 0 < a) (c : ℝ) (H : Fin B → Fin T → Fin N → ℝ) :
    tensorStd (fun b t i ↦ a * H b t i + c) = a * tensorStd H := by
  rw [tensorStd_def, tensorVar_affine hB hT hN a c H, Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq ha.le, tensorStd_def]

/-- Positive affine scale-shift invariance of `normalizeTensor` (`0 < B, T, N`, `0 < a`). -/
theorem normalizeTensor_affine {B T N : ℕ} (hB : 0 < B) (hT : 0 < T) (hN : 0 < N)
    {a : ℝ} (ha : 0 < a) (c : ℝ) (H : Fin B → Fin T → Fin N → ℝ) :
    normalizeTensor (fun b t i ↦ a * H b t i + c) = normalizeTensor H := by
  ext b t i
  rw [normalizeTensor_apply, normalizeTensor_apply, tensorMean_affine hB hT hN a c H,
    tensorStd_affine hB hT hN ha c H]
  have hnum : a * H b t i + c - (a * tensorMean H + c) = a * (H b t i - tensorMean H) := by ring
  rw [hnum, mul_div_mul_left _ _ ha.ne']

/-- `tensorMean` is `ContDiff ℝ r` on `Fin B → Fin T → Fin N → ℝ` for every regularity order `r`. -/
theorem contDiff_tensorMean {B T N : ℕ} {r : WithTop ℕ∞} :
    ContDiff ℝ r (tensorMean (B := B) (T := T) (N := N)) := by
  change ContDiff ℝ r fun H : Fin B → Fin T → Fin N → ℝ ↦
    (∑ b : Fin B, ∑ t : Fin T, ∑ i : Fin N, H b t i) / ((B : ℝ) * (T : ℝ) * (N : ℝ))
  exact (ContDiff.sum fun b _ ↦ ContDiff.sum fun t _ ↦ ContDiff.sum fun i _ ↦
    contDiff_proj3 b t i).div_const _

/-- `tensorVar` is `ContDiff ℝ r` on `Fin B → Fin T → Fin N → ℝ` for every regularity order `r`. -/
theorem contDiff_tensorVar {B T N : ℕ} {r : WithTop ℕ∞} :
    ContDiff ℝ r (tensorVar (B := B) (T := T) (N := N)) := by
  change ContDiff ℝ r fun H : Fin B → Fin T → Fin N → ℝ ↦
    (∑ b : Fin B, ∑ t : Fin T, ∑ i : Fin N, (H b t i - tensorMean H) ^ 2) /
      ((B : ℝ) * (T : ℝ) * (N : ℝ))
  exact (ContDiff.sum fun b _ ↦ ContDiff.sum fun t _ ↦ ContDiff.sum fun i _ ↦
    ((contDiff_proj3 b t i).sub contDiff_tensorMean).pow 2).div_const _

/-- `tensorStd` is continuous on `Fin B → Fin T → Fin N → ℝ`. -/
theorem continuous_tensorStd {B T N : ℕ} :
    Continuous (tensorStd (B := B) (T := T) (N := N)) :=
  Real.continuous_sqrt.comp (contDiff_tensorVar (r := 0)).continuous

/-- `normalizeTensor` is continuous at every 3-D tensor `H` satisfying `0 < tensorStd H`. -/
theorem continuousAt_normalizeTensor {B T N : ℕ} {H : Fin B → Fin T → Fin N → ℝ}
    (hstd : 0 < tensorStd H) :
    ContinuousAt normalizeTensor H := by
  refine continuousAt_pi.mpr fun b ↦ continuousAt_pi.mpr fun t ↦ continuousAt_pi.mpr fun i ↦ ?_
  change ContinuousAt (fun H' : Fin B → Fin T → Fin N → ℝ ↦
    (H' b t i - tensorMean H') / tensorStd H') H
  have hnum : Continuous (fun H' : Fin B → Fin T → Fin N → ℝ ↦ H' b t i - tensorMean H') :=
    ((contDiff_proj3 b t i (r := 0)).continuous).sub (contDiff_tensorMean (r := 0)).continuous
  exact hnum.continuousAt.div continuous_tensorStd.continuousAt hstd.ne'

/-- `denormalizeTensor mu sigma` is `ContDiff ℝ r` for every regularity order `r`. -/
theorem contDiff_denormalizeTensor {B P N : ℕ} (mu sigma : ℝ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (denormalizeTensor (B := B) (P := P) (N := N) mu sigma) :=
  contDiff_pi.mpr fun b ↦ contDiff_pi.mpr fun p ↦ contDiff_pi.mpr fun i ↦
    ((contDiff_proj3 b p i).mul contDiff_const).add contDiff_const

/-- `denormalizeTensor mu sigma` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_top_denormalizeTensor {B P N : ℕ} (mu sigma : ℝ) :
    ContDiff ℝ ⊤ (denormalizeTensor (B := B) (P := P) (N := N) mu sigma) :=
  contDiff_denormalizeTensor mu sigma

/-- `denormalizeTensor mu sigma` is continuous. -/
theorem continuous_denormalizeTensor {B P N : ℕ} (mu sigma : ℝ) :
    Continuous (denormalizeTensor (B := B) (P := P) (N := N) mu sigma) :=
  (contDiff_denormalizeTensor mu sigma (r := 0)).continuous

/-! ### CSI Embedding Layer -/

/-- Linear isomorphism rearranging a flat feature vector in `Fin (N * E_c) → ℝ` into a spatial
feature matrix in `Matrix (Fin N) (Fin E_c) ℝ` via `finProdFinEquiv`. -/
def reshapeFeatureEquiv (N E_c : ℕ) :
    (Fin (N * E_c) → ℝ) ≃ₗ[ℝ] Matrix (Fin N) (Fin E_c) ℝ where
  toFun v h w := v (finProdFinEquiv (h, w))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Q idx := Q (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  left_inv v := by ext idx; exact congrArg v (finProdFinEquiv.apply_symm_apply idx)
  right_inv Q := by ext h w; simp [finProdFinEquiv.symm_apply_apply]

@[simp, grind =]
lemma reshapeFeatureEquiv_apply (N E_c : ℕ) (v : Fin (N * E_c) → ℝ) (h : Fin N) (w : Fin E_c) :
    reshapeFeatureEquiv N E_c v h w = v (finProdFinEquiv (h, w)) := by rfl

@[simp, grind =]
lemma reshapeFeatureEquiv_symm_apply (N E_c : ℕ) (Q : Matrix (Fin N) (Fin E_c) ℝ)
    (idx : Fin (N * E_c)) :
    (reshapeFeatureEquiv N E_c).symm Q idx =
      Q (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl

/-- Inverse linear isomorphism flattening `Matrix (Fin N) (Fin E_c) ℝ` to `Fin (N * E_c) → ℝ`. -/
def flattenFeatureEquiv (N E_c : ℕ) :
    Matrix (Fin N) (Fin E_c) ℝ ≃ₗ[ℝ] (Fin (N * E_c) → ℝ) :=
  (reshapeFeatureEquiv N E_c).symm

lemma flattenFeatureEquiv_def (N E_c : ℕ) :
    flattenFeatureEquiv N E_c = (reshapeFeatureEquiv N E_c).symm := by rfl

@[simp, grind =]
lemma flattenFeatureEquiv_apply (N E_c : ℕ) (Q : Matrix (Fin N) (Fin E_c) ℝ)
    (idx : Fin (N * E_c)) :
    flattenFeatureEquiv N E_c Q idx =
      Q (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl

@[grind =]
lemma flattenFeatureEquiv_finProdFinEquiv (N E_c : ℕ) (Q : Matrix (Fin N) (Fin E_c) ℝ)
    (h : Fin N) (w : Fin E_c) :
    flattenFeatureEquiv N E_c Q (finProdFinEquiv (h, w)) = Q h w := by
  simp [flattenFeatureEquiv_def]

/-- `reshapeFeatureEquiv N E_c` is `ContDiff ℝ r` for every regularity order `r`. -/
theorem contDiff_reshapeFeatureEquiv (N E_c : ℕ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (reshapeFeatureEquiv N E_c : (Fin (N * E_c) → ℝ) → Matrix (Fin N) (Fin E_c) ℝ) :=
  (reshapeFeatureEquiv N E_c).toContinuousLinearMap.contDiff

/-- `flattenFeatureEquiv N E_c` is `ContDiff ℝ r` for every regularity order `r`. -/
theorem contDiff_flattenFeatureEquiv (N E_c : ℕ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (flattenFeatureEquiv N E_c : Matrix (Fin N) (Fin E_c) ℝ → (Fin (N * E_c) → ℝ)) :=
  (flattenFeatureEquiv N E_c).toContinuousLinearMap.contDiff

/-- CSI embedding layer mapping each normalized `N`-dimensional CSI vector through two sequential
pointwise affine projections (`N → N_hs → N * E_c`) before reshaping into `N × E_c`. -/
@[ext]
structure CSIEmbeddingLayer (N N_hs E_c : ℕ) where
  /-- First pointwise linear projection mapping `N` features to `N_hs`. -/
  linear1 : NeuralNetwork.AffineLayer N N_hs
  /-- Second pointwise linear projection mapping `N_hs` features to `N * E_c`. -/
  linear2 : NeuralNetwork.AffineLayer N_hs (N * E_c)

namespace CSIEmbeddingLayer

/-- Evaluate a `CSIEmbeddingLayer` on `H_norm : Fin B → Fin L → Fin N → ℝ`. -/
def eval {N N_hs E_c B L : ℕ} (E : CSIEmbeddingLayer N N_hs E_c)
    (H_norm : Fin B → Fin L → Fin N → ℝ) : Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ :=
  fun b l ↦ reshapeFeatureEquiv N E_c (E.linear2.eval (E.linear1.eval (H_norm b l)))

lemma eval_def {N N_hs E_c B L : ℕ} (E : CSIEmbeddingLayer N N_hs E_c)
    (H_norm : Fin B → Fin L → Fin N → ℝ) :
    E.eval H_norm =
      fun b l ↦ reshapeFeatureEquiv N E_c (E.linear2.eval (E.linear1.eval (H_norm b l))) := by rfl

@[simp, grind =]
lemma eval_apply {N N_hs E_c B L : ℕ} (E : CSIEmbeddingLayer N N_hs E_c)
    (H_norm : Fin B → Fin L → Fin N → ℝ) (b : Fin B) (l : Fin L) :
    E.eval H_norm b l =
      reshapeFeatureEquiv N E_c (E.linear2.eval (E.linear1.eval (H_norm b l))) := by rfl

/-- Total trainable scalar parameters `E.linear1.paramCount + E.linear2.paramCount`. -/
def paramCount {N N_hs E_c : ℕ} (E : CSIEmbeddingLayer N N_hs E_c) : ℕ :=
  E.linear1.paramCount + E.linear2.paramCount

lemma paramCount_def {N N_hs E_c : ℕ} (E : CSIEmbeddingLayer N N_hs E_c) :
    E.paramCount = E.linear1.paramCount + E.linear2.paramCount := by rfl

@[simp, grind =]
theorem paramCount_eq {N N_hs E_c : ℕ} (E : CSIEmbeddingLayer N N_hs E_c) :
    E.paramCount = N_hs * (N + 1) + (N * E_c) * (N_hs + 1) := by
  rw [E.paramCount_def, NeuralNetwork.AffineLayer.paramCount_eq,
    NeuralNetwork.AffineLayer.paramCount_eq]

/-- `E.eval` is `ContDiff ℝ r` for every regularity order `r` (including `r = ⊤`). -/
theorem contDiff_eval {N N_hs E_c B L : ℕ} (E : CSIEmbeddingLayer N N_hs E_c) {r : WithTop ℕ∞} :
    ContDiff ℝ r (E.eval (B := B) (L := L)) :=
  contDiff_map2 ((contDiff_reshapeFeatureEquiv N E_c).comp
    (E.linear2.contDiff_eval.comp E.linear1.contDiff_eval))

/-- `E.eval` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_top_eval {N N_hs E_c B L : ℕ} (E : CSIEmbeddingLayer N N_hs E_c) :
    ContDiff ℝ ⊤ (E.eval (B := B) (L := L)) :=
  E.contDiff_eval

/-- `E.eval` is continuous on `Fin B → Fin L → Fin N → ℝ`. -/
theorem continuous_eval {N N_hs E_c B L : ℕ} (E : CSIEmbeddingLayer N N_hs E_c) :
    Continuous (E.eval (B := B) (L := L)) :=
  (E.contDiff_eval (r := 0)).continuous

/-- Each per-batch CSI embedding projection sequence coincides with two width-`1` `Conv1DLayer`s. -/
theorem linearProj_eq_conv1D_kSize_one {N N_hs E_c B L : ℕ}
    (E : CSIEmbeddingLayer N N_hs E_c) (H_norm : Fin B → Fin L → Fin N → ℝ)
    (b : Fin B) (l : Fin L) :
    let c1 := Conv1DLayer.ofAffineLayer E.linear1
    let c2 := Conv1DLayer.ofAffineLayer E.linear2
    let hlen : L = validOutLen (validOutLen L 1) 1 := by rw [validOutLen_one, validOutLen_one]
    E.linear2.eval (E.linear1.eval (H_norm b l)) =
      c2.validEval (c1.validEval (H_norm b)) (l.cast hlen) :=
  twoAffineSeq_eq_conv1D_kSize_one E.linear1 E.linear2 (H_norm b) l

/-- Full `CSIEmbeddingLayer.eval` realized via two width-`1` `Conv1DLayer`s and
`reshapeFeatureEquiv`. -/
theorem eval_eq_conv1D_kSize_one {N N_hs E_c B L : ℕ}
    (E : CSIEmbeddingLayer N N_hs E_c) (H_norm : Fin B → Fin L → Fin N → ℝ)
    (b : Fin B) (l : Fin L) :
    let c1 := Conv1DLayer.ofAffineLayer E.linear1
    let c2 := Conv1DLayer.ofAffineLayer E.linear2
    let hlen : L = validOutLen (validOutLen L 1) 1 := by rw [validOutLen_one, validOutLen_one]
    E.eval H_norm b l =
      reshapeFeatureEquiv N E_c (c2.validEval (c1.validEval (H_norm b)) (l.cast hlen)) := by
  dsimp only; rw [eval_apply, E.linearProj_eq_conv1D_kSize_one H_norm b l]

end CSIEmbeddingLayer

/-! ### Same-Padded `3 × 3` 2-D Convolution and Spectral Channel Adaptation Module -/

/-- Radius-`1` spatial zero-padding of `Q : Matrix (Fin N) (Fin E_c) ℝ` onto `(h, w : ℤ)`. -/
def zeroPad2DRadius1 {N E_c : ℕ} (Q : Matrix (Fin N) (Fin E_c) ℝ) (h w : ℤ) : ℝ :=
  if hbounds : 0 ≤ h ∧ h < (N : ℤ) ∧ 0 ≤ w ∧ w < (E_c : ℤ) then
    Q ⟨h.toNat, by omega⟩ ⟨w.toNat, by omega⟩
  else 0

lemma zeroPad2DRadius1_def {N E_c : ℕ} (Q : Matrix (Fin N) (Fin E_c) ℝ) (h w : ℤ) :
    zeroPad2DRadius1 Q h w =
      if hbounds : 0 ≤ h ∧ h < (N : ℤ) ∧ 0 ≤ w ∧ w < (E_c : ℤ) then
        Q ⟨h.toNat, by omega⟩ ⟨w.toNat, by omega⟩
      else 0 := by rfl

@[simp, grind =]
lemma zeroPad2DRadius1_coe {N E_c : ℕ} (Q : Matrix (Fin N) (Fin E_c) ℝ)
    (h : Fin N) (w : Fin E_c) :
    zeroPad2DRadius1 Q (h : ℤ) (w : ℤ) = Q h w := by
  have hb : 0 ≤ (h : ℤ) ∧ (h : ℤ) < (N : ℤ) ∧ 0 ≤ (w : ℤ) ∧ (w : ℤ) < (E_c : ℤ) :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr h.isLt, Int.natCast_nonneg _, Int.ofNat_lt.mpr w.isLt⟩
  rw [zeroPad2DRadius1_def]; split_ifs; rfl

lemma zeroPad2DRadius1_of_out {N E_c : ℕ} (Q : Matrix (Fin N) (Fin E_c) ℝ) {h w : ℤ}
    (hout : ¬(0 ≤ h ∧ h < (N : ℤ) ∧ 0 ≤ w ∧ w < (E_c : ℤ))) :
    zeroPad2DRadius1 Q h w = 0 := by simp [zeroPad2DRadius1_def, hout]

@[simp, grind =]
lemma zeroPad2DRadius1_zero {N E_c : ℕ} (h w : ℤ) :
    zeroPad2DRadius1 (0 : Matrix (Fin N) (Fin E_c) ℝ) h w = 0 := by
  rw [zeroPad2DRadius1_def]; split_ifs <;> rfl

lemma zeroPad2DRadius1_add {N E_c : ℕ} (Q₁ Q₂ : Matrix (Fin N) (Fin E_c) ℝ) (h w : ℤ) :
    zeroPad2DRadius1 (Q₁ + Q₂) h w = zeroPad2DRadius1 Q₁ h w + zeroPad2DRadius1 Q₂ h w := by
  rw [zeroPad2DRadius1_def, zeroPad2DRadius1_def, zeroPad2DRadius1_def]; split_ifs <;> simp

lemma zeroPad2DRadius1_smul {N E_c : ℕ} (r : ℝ) (Q : Matrix (Fin N) (Fin E_c) ℝ) (h w : ℤ) :
    zeroPad2DRadius1 (r • Q) h w = r * zeroPad2DRadius1 Q h w := by
  rw [zeroPad2DRadius1_def, zeroPad2DRadius1_def]; split_ifs <;> simp

/-- Linear functional `Q ↦ zeroPad2DRadius1 Q h w` on `Matrix (Fin N) (Fin E_c) ℝ`. -/
def zeroPad2DRadius1Linear {N E_c : ℕ} (h w : ℤ) :
    Matrix (Fin N) (Fin E_c) ℝ →ₗ[ℝ] ℝ where
  toFun Q := zeroPad2DRadius1 Q h w
  map_add' Q₁ Q₂ := zeroPad2DRadius1_add Q₁ Q₂ h w
  map_smul' r Q := zeroPad2DRadius1_smul r Q h w

/-- For fixed integer coordinates `(h, w)`, `Q ↦ zeroPad2DRadius1 Q h w` is `ContDiff ℝ r`. -/
theorem contDiff_zeroPad2DRadius1 {N E_c : ℕ} (h w : ℤ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun Q : Matrix (Fin N) (Fin E_c) ℝ ↦ zeroPad2DRadius1 Q h w) :=
  (zeroPad2DRadius1Linear (N := N) (E_c := E_c) h w).toContinuousLinearMap.contDiff

/-- Two-dimensional convolutional layer with kernel size `(3, 3)` and radius-`1` zero-padding
preserving arbitrary spatial feature-map dimensions `(N, E_c)` while mapping `inCh` input feature
maps to `outCh` output feature maps. -/
@[ext]
structure Conv2D3x3Same (inCh outCh : ℕ) where
  /-- Four-dimensional filter tensor `K ∈ ℝ^{outCh × inCh × 3 × 3}`. -/
  kernel : Fin outCh → Fin inCh → Fin 3 → Fin 3 → ℝ
  /-- Per-output-channel bias vector `b ∈ ℝ^{outCh}`. -/
  bias : Fin outCh → ℝ

namespace Conv2D3x3Same

/-- Number of trainable scalar parameters `outCh * (9 * inCh + 1)` in a `Conv2D3x3Same` layer. -/
def paramCount {inCh outCh : ℕ} : Conv2D3x3Same inCh outCh → ℕ
  | _ => outCh * (9 * inCh + 1)

@[simp, grind =]
lemma paramCount_eq {inCh outCh : ℕ} (C : Conv2D3x3Same inCh outCh) :
    C.paramCount = outCh * (9 * inCh + 1) := by rfl

/-- Evaluate a same-padded `3 × 3` 2-D convolutional layer on a batch of multichannel `(N, E_c)`
feature maps, preserving the spatial shape `Matrix (Fin N) (Fin E_c) ℝ`. -/
def eval {inCh outCh B N E_c : ℕ} (C : Conv2D3x3Same inCh outCh)
    (X : Fin B → Fin inCh → Matrix (Fin N) (Fin E_c) ℝ) :
    Fin B → Fin outCh → Matrix (Fin N) (Fin E_c) ℝ :=
  fun b c_out h w ↦
    (∑ c_in : Fin inCh, ∑ kh : Fin 3, ∑ kw : Fin 3,
      C.kernel c_out c_in kh kw *
        zeroPad2DRadius1 (X b c_in) ((h : ℤ) + (kh : ℤ) - 1) ((w : ℤ) + (kw : ℤ) - 1)) +
      C.bias c_out

lemma eval_def {inCh outCh B N E_c : ℕ} (C : Conv2D3x3Same inCh outCh)
    (X : Fin B → Fin inCh → Matrix (Fin N) (Fin E_c) ℝ) :
    C.eval X = fun b c_out (h : Fin N) (w : Fin E_c) ↦
      (∑ c_in : Fin inCh, ∑ kh : Fin 3, ∑ kw : Fin 3,
        C.kernel c_out c_in kh kw *
          zeroPad2DRadius1 (X b c_in) ((h : ℤ) + (kh : ℤ) - 1) ((w : ℤ) + (kw : ℤ) - 1)) +
        C.bias c_out := by rfl

@[simp, grind =]
lemma eval_apply {inCh outCh B N E_c : ℕ} (C : Conv2D3x3Same inCh outCh)
    (X : Fin B → Fin inCh → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c_out : Fin outCh) (h : Fin N) (w : Fin E_c) :
    C.eval X b c_out h w =
      (∑ c_in : Fin inCh, ∑ kh : Fin 3, ∑ kw : Fin 3,
        C.kernel c_out c_in kh kw *
          zeroPad2DRadius1 (X b c_in) ((h : ℤ) + (kh : ℤ) - 1) ((w : ℤ) + (kw : ℤ) - 1)) +
        C.bias c_out := by rfl

/-- Center-tap Dirac identity `3 × 3` filter witnessing lossless spatial `(N, E_c)` preservation. -/
def idFilter (ch : ℕ) : Conv2D3x3Same ch ch where
  kernel c_out c_in kh kw := if c_out = c_in ∧ kh.val = 1 ∧ kw.val = 1 then 1 else 0
  bias := 0

/-- Evaluating `idFilter ch` reproduces every input tensor `X` identically across arbitrary spatial
dimensions `(N, E_c)`. -/
@[simp, grind =]
theorem idFilter_eval {ch B N E_c : ℕ} (X : Fin B → Fin ch → Matrix (Fin N) (Fin E_c) ℝ) :
    (idFilter ch).eval X = X := by
  ext b c_out h w; rw [eval_apply, idFilter]; simp only [Pi.zero_apply, add_zero]
  rw [Finset.sum_eq_single c_out _ (by simp), Finset.sum_eq_single (1 : Fin 3) _ (by simp),
    Finset.sum_eq_single (1 : Fin 3) _ (by simp)]
  · simp
  · intro kw _ hkw; simp [show kw.val ≠ 1 from fun hv ↦ hkw (Fin.ext hv)]
  · intro kh _ hkh; simp [show kh.val ≠ 1 from fun hv ↦ hkh (Fin.ext hv)]
  · intro c_in _ hc; simp [hc.symm]

/-- A zero-bias `Conv2D3x3Same` maps `0` to `0`. -/
theorem eval_zero {inCh outCh B N E_c : ℕ} {C : Conv2D3x3Same inCh outCh} (hb : C.bias = 0) :
    C.eval (0 : Fin B → Fin inCh → Matrix (Fin N) (Fin E_c) ℝ) = 0 := by
  ext b c_out h w; simp [hb]

/-- Zero-bias additivity of `Conv2D3x3Same.eval`. -/
theorem eval_add {inCh outCh B N E_c : ℕ} {C : Conv2D3x3Same inCh outCh} (hb : C.bias = 0)
    (X Y : Fin B → Fin inCh → Matrix (Fin N) (Fin E_c) ℝ) :
    C.eval (X + Y) = C.eval X + C.eval Y := by
  ext b c_out h w
  simp only [eval_apply, hb, Pi.zero_apply, add_zero, Pi.add_apply, zeroPad2DRadius1_add, mul_add,
    Finset.sum_add_distrib, Matrix.add_apply]

/-- Zero-bias scalar homogeneity of `Conv2D3x3Same.eval`. -/
theorem eval_smul {inCh outCh B N E_c : ℕ} {C : Conv2D3x3Same inCh outCh} (hb : C.bias = 0)
    (r : ℝ) (X : Fin B → Fin inCh → Matrix (Fin N) (Fin E_c) ℝ) :
    C.eval (r • X) = r • C.eval X := by
  ext b c_out h w
  simp only [eval_apply, hb, Pi.zero_apply, add_zero, Pi.smul_apply, Matrix.smul_apply,
    zeroPad2DRadius1_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c_in _ ↦ Finset.sum_congr rfl fun kh _ ↦
    Finset.sum_congr rfl fun kw _ ↦ ?_
  ring

/-- Local `3 × 3` receptive-field property: `C.eval X b c_out h w` depends solely on
`X b c_in h' w'` for spatial neighbors `(h', w')` satisfying `|h' - h| ≤ 1` and `|w' - w| ≤ 1`. -/
theorem eval_eq_of_nbhd_eq {inCh outCh B N E_c : ℕ} (C : Conv2D3x3Same inCh outCh)
    {X₁ X₂ : Fin B → Fin inCh → Matrix (Fin N) (Fin E_c) ℝ}
    {b : Fin B} (c_out : Fin outCh) {h : Fin N} {w : Fin E_c}
    (hnbhd : ∀ (c_in : Fin inCh) (h' : Fin N) (w' : Fin E_c),
      |(h' : ℤ) - (h : ℤ)| ≤ 1 → |(w' : ℤ) - (w : ℤ)| ≤ 1 →
        X₁ b c_in h' w' = X₂ b c_in h' w') :
    C.eval X₁ b c_out h w = C.eval X₂ b c_out h w := by
  simp only [eval_apply]
  congr 1
  refine Finset.sum_congr rfl fun c_in _ ↦ Finset.sum_congr rfl fun kh _ ↦
    Finset.sum_congr rfl fun kw _ ↦ ?_
  congr 1
  rw [zeroPad2DRadius1_def, zeroPad2DRadius1_def]
  split_ifs with hbounds
  · have hkh := kh.isLt
    have hkw := kw.isLt
    refine hnbhd c_in ⟨((h : ℤ) + (kh : ℤ) - 1).toNat, by omega⟩
      ⟨((w : ℤ) + (kw : ℤ) - 1).toNat, by omega⟩ ?_ ?_
    · rw [abs_le]; dsimp; omega
    · rw [abs_le]; dsimp; omega
  · rfl

/-- Linear zero-bias core of `Conv2D3x3Same` on batch-channel-spatial tensors. -/
private def zeroBiasLinear {inCh outCh B N E_c : ℕ} (C : Conv2D3x3Same inCh outCh) :
    (Fin B → Fin inCh → Matrix (Fin N) (Fin E_c) ℝ) →ₗ[ℝ]
      (Fin B → Fin outCh → Matrix (Fin N) (Fin E_c) ℝ) where
  toFun X := ({ kernel := C.kernel, bias := 0 } : Conv2D3x3Same inCh outCh).eval X
  map_add' := eval_add rfl
  map_smul' := eval_smul rfl

/-- `C.eval` is `ContDiff ℝ r` for every regularity order `r` (including `r = ⊤`). -/
theorem contDiff_eval {inCh outCh B N E_c : ℕ} (C : Conv2D3x3Same inCh outCh) {r : WithTop ℕ∞} :
    ContDiff ℝ r (C.eval (B := B) (N := N) (E_c := E_c)) := by
  have hfun : C.eval (B := B) (N := N) (E_c := E_c) =
      fun X ↦ C.zeroBiasLinear X + fun _ c_out ↦ Matrix.of fun _ _ ↦ C.bias c_out := by
    ext X b c_out h w
    simp [zeroBiasLinear, eval_apply]
  rw [hfun]
  exact C.zeroBiasLinear.toContinuousLinearMap.contDiff.add contDiff_const

/-- `C.eval` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_top_eval {inCh outCh B N E_c : ℕ} (C : Conv2D3x3Same inCh outCh) :
    ContDiff ℝ ⊤ (C.eval (B := B) (N := N) (E_c := E_c)) :=
  C.contDiff_eval

/-- `C.eval` is continuous on batch-channel-spatial feature tensors. -/
theorem continuous_eval {inCh outCh B N E_c : ℕ} (C : Conv2D3x3Same inCh outCh) :
    Continuous (C.eval (B := B) (N := N) (E_c := E_c)) :=
  (C.contDiff_eval (r := 0)).continuous

end Conv2D3x3Same

/-- Complete Spectral Channel Adaptation (`SCAModule`) combining an input `3 × 3` 2-D convolutional
projection `L → n * chPerGroup`, a stack of `MSCALayer` modules, and an output `3 × 3` 2-D
convolutional projection `n * chPerGroup → L`. -/
@[ext]
structure SCAModule (L n chPerGroup H_dct W_dct L_red : ℕ) where
  /-- Input `3 × 3` same-padded 2-D convolutional projection mapping `L` steps to `n * chPerGroup`
  intermediate channels. -/
  inputProj : Conv2D3x3Same L (n * chPerGroup)
  /-- Sequential stack of `N_ca` multi-spectral channel attention layers. -/
  mscaLayers : List (MSCALayer n chPerGroup H_dct W_dct L_red)
  /-- Output `3 × 3` same-padded 2-D convolutional projection mapping `n * chPerGroup` channels
  back to `L` temporal feature maps. -/
  outputProj : Conv2D3x3Same (n * chPerGroup) L

namespace SCAModule

/-- Evaluate an `SCAModule` on embedded CSI feature maps
`H_emb : Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ`. -/
noncomputable def eval {L n chPerGroup H_dct W_dct L_red B N E_c : ℕ}
    (S : SCAModule L n chPerGroup H_dct W_dct L_red)
    (H_emb : Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ) :
    Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ :=
  S.outputProj.eval (MSCALayer.evalStack S.mscaLayers (S.inputProj.eval H_emb))

lemma eval_def {L n chPerGroup H_dct W_dct L_red B N E_c : ℕ}
    (S : SCAModule L n chPerGroup H_dct W_dct L_red)
    (H_emb : Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ) :
    S.eval H_emb =
      S.outputProj.eval (MSCALayer.evalStack S.mscaLayers (S.inputProj.eval H_emb)) := by rfl

@[simp, grind =]
lemma eval_apply {L n chPerGroup H_dct W_dct L_red B N E_c : ℕ}
    (S : SCAModule L n chPerGroup H_dct W_dct L_red)
    (H_emb : Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (l : Fin L) (h : Fin N) (w : Fin E_c) :
    S.eval H_emb b l h w =
      S.outputProj.eval (MSCALayer.evalStack S.mscaLayers (S.inputProj.eval H_emb)) b l h w :=
  by rfl

/-- Total trainable scalar parameters across `inputProj`, `mscaLayers`, and `outputProj`. -/
def trainableParamCount {L n chPerGroup H_dct W_dct L_red : ℕ}
    (S : SCAModule L n chPerGroup H_dct W_dct L_red) : ℕ :=
  S.inputProj.paramCount + MSCALayer.stackTrainableParamCount S.mscaLayers +
    S.outputProj.paramCount

lemma trainableParamCount_def {L n chPerGroup H_dct W_dct L_red : ℕ}
    (S : SCAModule L n chPerGroup H_dct W_dct L_red) :
    S.trainableParamCount =
      S.inputProj.paramCount + MSCALayer.stackTrainableParamCount S.mscaLayers +
        S.outputProj.paramCount := by rfl

@[simp, grind =]
theorem trainableParamCount_eq {L n chPerGroup H_dct W_dct L_red : ℕ}
    (S : SCAModule L n chPerGroup H_dct W_dct L_red) :
    S.trainableParamCount =
      (n * chPerGroup) * (9 * L + 1) +
        MSCALayer.stackTrainableParamCount S.mscaLayers +
        L * (9 * (n * chPerGroup) + 1) := by rfl

/-- Zero-bias origin preservation of `SCAModule.eval`. -/
theorem eval_zero {L n chPerGroup H_dct W_dct L_red B N E_c : ℕ}
    {S : SCAModule L n chPerGroup H_dct W_dct L_red}
    (hin : S.inputProj.bias = 0) (hout : S.outputProj.bias = 0) :
    S.eval (0 : Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ) = 0 := by
  rw [eval_def, S.inputProj.eval_zero hin,
    (MSCALayer.evalStack_eq_zero_iff S.mscaLayers _).mpr rfl,
    S.outputProj.eval_zero hout]

/-- `S.eval` is continuous on `Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ`. -/
theorem continuous_eval {L n chPerGroup H_dct W_dct L_red B N E_c : ℕ}
    (S : SCAModule L n chPerGroup H_dct W_dct L_red) :
    Continuous (S.eval (B := B) (N := N) (E_c := E_c)) :=
  S.outputProj.continuous_eval.comp
    ((MSCALayer.continuous_evalStack S.mscaLayers).comp S.inputProj.continuous_eval)

end SCAModule

/-! ### LLM Embedding, Positional Encoding, and Selectively Fine-Tuned GPT-2 Backbone -/

/-- LLM embedding layer projecting flattened `(N * E_c)` adapted CSI features to the LLM hidden
dimension `E_g` and adding broadcast positional embeddings `posEmb : Fin L → Fin E_g → ℝ`. -/
@[ext]
structure LLMEmbeddingLayer (N E_c L E_g : ℕ) where
  /-- Pointwise affine projection mapping `N * E_c` flattened features to `E_g`. -/
  proj : NeuralNetwork.AffineLayer (N * E_c) E_g
  /-- Positional embedding table `P ∈ ℝ^{L × E_g}` broadcast across batch dimension `B`. -/
  posEmb : Fin L → Fin E_g → ℝ

namespace LLMEmbeddingLayer

/-- Linear feature-projection stage $\mathbf{H}_{\mathrm{LLM\_emb}} =
\mathrm{Linear}_{\mathrm{Emb}}(\mathrm{Flatten}_{N, E_c}(\mathbf{H}_{\mathrm{sca}}))$. -/
def evalProj {N E_c L E_g B : ℕ} (E : LLMEmbeddingLayer N E_c L E_g)
    (H_sca : Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ) : Fin B → Fin L → Fin E_g → ℝ :=
  fun b l ↦ E.proj.eval ((reshapeFeatureEquiv N E_c).symm (H_sca b l))

lemma evalProj_def {N E_c L E_g B : ℕ} (E : LLMEmbeddingLayer N E_c L E_g)
    (H_sca : Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ) :
    E.evalProj H_sca = fun b l ↦ E.proj.eval ((reshapeFeatureEquiv N E_c).symm (H_sca b l)) :=
  by rfl

@[simp, grind =]
lemma evalProj_apply {N E_c L E_g B : ℕ} (E : LLMEmbeddingLayer N E_c L E_g)
    (H_sca : Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ) (b : Fin B) (l : Fin L) :
    E.evalProj H_sca b l = E.proj.eval ((reshapeFeatureEquiv N E_c).symm (H_sca b l)) := by rfl

/-- Complete LLM embedding evaluation $\mathbf{X}_{\mathrm{in}} = \mathbf{H}_{\mathrm{LLM\_emb}} +
\mathbf{P}$ adding broadcast positional embeddings `E.posEmb`. -/
def eval {N E_c L E_g B : ℕ} (E : LLMEmbeddingLayer N E_c L E_g)
    (H_sca : Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ) : Fin B → Fin L → Fin E_g → ℝ :=
  fun b l g ↦ E.evalProj H_sca b l g + E.posEmb l g

lemma eval_def {N E_c L E_g B : ℕ} (E : LLMEmbeddingLayer N E_c L E_g)
    (H_sca : Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ) :
    E.eval H_sca = fun b l g ↦ E.evalProj H_sca b l g + E.posEmb l g := by rfl

@[simp, grind =]
lemma eval_apply {N E_c L E_g B : ℕ} (E : LLMEmbeddingLayer N E_c L E_g)
    (H_sca : Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ) (b : Fin B) (l : Fin L) (g : Fin E_g) :
    E.eval H_sca b l g = E.evalProj H_sca b l g + E.posEmb l g := by rfl

/-- Scalar parameter count `E_g * (N * E_c + 1)` of `E.proj`. -/
def projParamCount {N E_c L E_g : ℕ} (E : LLMEmbeddingLayer N E_c L E_g) : ℕ := E.proj.paramCount

@[simp, grind =]
lemma projParamCount_eq {N E_c L E_g : ℕ} (E : LLMEmbeddingLayer N E_c L E_g) :
    E.projParamCount = E_g * (N * E_c + 1) := by
  rw [projParamCount, NeuralNetwork.AffineLayer.paramCount_eq]

/-- Scalar parameter count `L * E_g` of `E.posEmb`. -/
def posEmbParamCount {N E_c L E_g : ℕ} : LLMEmbeddingLayer N E_c L E_g → ℕ | _ => L * E_g

@[simp, grind =]
lemma posEmbParamCount_eq {N E_c L E_g : ℕ} (E : LLMEmbeddingLayer N E_c L E_g) :
    E.posEmbParamCount = L * E_g := by rfl

/-- Total trainable scalar parameters `E.projParamCount + E.posEmbParamCount`. -/
def totalParamCount {N E_c L E_g : ℕ} (E : LLMEmbeddingLayer N E_c L E_g) : ℕ :=
  E.projParamCount + E.posEmbParamCount

@[simp, grind =]
lemma totalParamCount_eq {N E_c L E_g : ℕ} (E : LLMEmbeddingLayer N E_c L E_g) :
    E.totalParamCount = E_g * (N * E_c + 1) + L * E_g := by
  rw [totalParamCount, projParamCount_eq, posEmbParamCount_eq]

/-- Width-`1` `Conv1DLayer` realization of `E.evalProj` along the sequence axis `Fin L`. -/
theorem evalProj_eq_conv1D_kSize_one {N E_c L E_g B : ℕ}
    (E : LLMEmbeddingLayer N E_c L E_g)
    (H_sca : Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ) (b : Fin B) (l : Fin L) :
    let conv := Conv1DLayer.ofAffineLayer E.proj
    let hlen : L = validOutLen L 1 := (validOutLen_one L).symm
    E.evalProj H_sca b l =
      conv.validEval (fun l' ↦ flattenFeatureEquiv N E_c (H_sca b l')) (l.cast hlen) := by
  dsimp only
  rw [Conv1DLayer.validEval_kSize_one_eq_affineLayer, Conv1DLayer.toAffineLayer_ofAffineLayer]; rfl

/-- `E.evalProj` is `ContDiff ℝ r` for every regularity order `r`. -/
theorem contDiff_evalProj {N E_c L E_g B : ℕ} (E : LLMEmbeddingLayer N E_c L E_g)
    {r : WithTop ℕ∞} : ContDiff ℝ r (E.evalProj (B := B)) :=
  contDiff_map2 (E.proj.contDiff_eval.comp (contDiff_flattenFeatureEquiv N E_c))

/-- `E.eval` is `ContDiff ℝ r` for every regularity order `r` (including `r = ⊤`). -/
theorem contDiff_eval {N E_c L E_g B : ℕ} (E : LLMEmbeddingLayer N E_c L E_g) {r : WithTop ℕ∞} :
    ContDiff ℝ r (E.eval (B := B)) := by
  refine contDiff_pi.mpr fun b ↦ contDiff_pi.mpr fun l ↦ contDiff_pi.mpr fun g ↦ ?_
  exact ((contDiff_proj3 b l g).comp E.contDiff_evalProj).add contDiff_const

/-- `E.eval` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_top_eval {N E_c L E_g B : ℕ} (E : LLMEmbeddingLayer N E_c L E_g) :
    ContDiff ℝ ⊤ (E.eval (B := B)) := E.contDiff_eval

/-- `E.eval` is continuous on `Fin B → Fin L → Matrix (Fin N) (Fin E_c) ℝ`. -/
theorem continuous_eval {N E_c L E_g B : ℕ} (E : LLMEmbeddingLayer N E_c L E_g) :
    Continuous (E.eval (B := B)) := (E.contDiff_eval (r := 0)).continuous

end LLMEmbeddingLayer

/-- Frozen pre-trained core of a GPT-2 decoder block (`MHSA` + `FFN`), kept fixed during selective
fine-tuning. -/
@[ext]
structure GPT2FrozenBlockCore (h E_g d_k d_v d_ff : ℕ) where
  /-- Frozen causal multi-head self-attention sublayer. -/
  selfAttn : NeuralNetwork.MultiHeadAttention h E_g d_k d_v
  /-- Frozen two-layer positionwise feed-forward sublayer. -/
  ffn : NeuralNetwork.FeedForwardSublayer E_g d_ff

namespace GPT2FrozenBlockCore

/-- Exact scalar parameter count of the frozen MHSA and FFN sublayers in a `GPT2FrozenBlockCore`. -/
def frozenParamCount {h E_g d_k d_v d_ff : ℕ} : GPT2FrozenBlockCore h E_g d_k d_v d_ff → ℕ
  | _ =>
      h * (d_k * (E_g + 1) + d_k * (E_g + 1) + d_v * (E_g + 1)) +
        E_g * (h * d_v + 1) + (d_ff * (E_g + 1) + E_g * (d_ff + 1))

@[simp, grind =]
lemma frozenParamCount_eq {h E_g d_k d_v d_ff : ℕ} (F : GPT2FrozenBlockCore h E_g d_k d_v d_ff) :
    F.frozenParamCount =
      h * (d_k * (E_g + 1) + d_k * (E_g + 1) + d_v * (E_g + 1)) +
        E_g * (h * d_v + 1) + (d_ff * (E_g + 1) + E_g * (d_ff + 1)) := by rfl

/-- Decomposition of `frozenParamCount` into the exact `AffineLayer.paramCount` sum of sublayers. -/
theorem frozenParamCount_eq_sum_sublayers {h E_g d_k d_v d_ff : ℕ}
    (F : GPT2FrozenBlockCore h E_g d_k d_v d_ff) :
    F.frozenParamCount =
      (∑ k : Fin h, ((F.selfAttn.heads k).wq.paramCount + (F.selfAttn.heads k).wk.paramCount +
        (F.selfAttn.heads k).wv.paramCount)) +
        F.selfAttn.wo.paramCount + (F.ffn.fc1.paramCount + F.ffn.fc2.paramCount) := by
  simp only [F.frozenParamCount_eq, NeuralNetwork.AffineLayer.paramCount_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end GPT2FrozenBlockCore

/-- Trainable layer-normalization parameter pair of a GPT-2 decoder block (`norm1` and `norm2`). -/
@[ext]
structure GPT2TrainableBlockLN (E_g : ℕ) where
  /-- First trainable affine layer normalization (scale `γ₁` and shift `β₁`). -/
  norm1 : NeuralNetwork.LayerNormAffine E_g
  /-- Second trainable affine layer normalization (scale `γ₂` and shift `β₂`). -/
  norm2 : NeuralNetwork.LayerNormAffine E_g

namespace GPT2TrainableBlockLN

/-- Exact scalar parameter count `4 * E_g` of the two trainable LN modules in a GPT-2 block. -/
def trainableParamCount {E_g : ℕ} : GPT2TrainableBlockLN E_g → ℕ | _ => 4 * E_g

@[simp, grind =]
lemma trainableParamCount_eq {E_g : ℕ} (T : GPT2TrainableBlockLN E_g) :
    T.trainableParamCount = 4 * E_g := by rfl

end GPT2TrainableBlockLN

/-- Single Pre-LN GPT-2 decoder-only Transformer block
(`LN₁ → causal MHSA → residual ⊕ → LN₂ → FFN → residual ⊕`) bundling `frozen` (`MHSA` + `FFN`) and
`trainable` (`norm1` + `norm2`), matching Figure 1 (`figs/proposed_method.pdf`). -/
@[ext]
structure GPT2DecoderBlock (h E_g d_k d_v d_ff : ℕ) where
  /-- Frozen pre-trained MHSA and FFN sublayers. -/
  frozen : GPT2FrozenBlockCore h E_g d_k d_v d_ff
  /-- Fine-tuned layer-normalization modules. -/
  trainable : GPT2TrainableBlockLN E_g

namespace GPT2DecoderBlock

/-- Total scalar parameters `frozen.frozenParamCount + trainable.trainableParamCount`. -/
def totalParamCount {h E_g d_k d_v d_ff : ℕ} (blk : GPT2DecoderBlock h E_g d_k d_v d_ff) : ℕ :=
  blk.frozen.frozenParamCount + blk.trainable.trainableParamCount

@[simp, grind =]
lemma totalParamCount_eq {h E_g d_k d_v d_ff : ℕ} (blk : GPT2DecoderBlock h E_g d_k d_v d_ff) :
    blk.totalParamCount = blk.frozen.frozenParamCount + blk.trainable.trainableParamCount := by rfl

/-- Evaluate a Pre-LN `GPT2DecoderBlock` on `X : Fin L → Fin E_g → ℝ` with activation `act` and
stabilizer `eps`: `h₁ = X + MHSA(causalMask L, LN₁(X), LN₁(X))` followed by
`h₂ = h₁ + FFN(LN₂(h₁))`. -/
noncomputable def evalSeq {h E_g d_k d_v d_ff : ℕ}
    (blk : GPT2DecoderBlock h E_g d_k d_v d_ff) (act : ℝ → ℝ) (eps : ℝ) {L : ℕ}
    (X : Fin L → Fin E_g → ℝ) : Fin L → Fin E_g → ℝ :=
  let xNorm : Fin L → Fin E_g → ℝ := fun l ↦ blk.trainable.norm1.eval eps (X l)
  let h1 : Fin L → Fin E_g → ℝ :=
    X + blk.frozen.selfAttn.eval (NeuralNetwork.causalMask L) xNorm xNorm
  let h1Norm : Fin L → Fin E_g → ℝ := fun l ↦ blk.trainable.norm2.eval eps (h1 l)
  h1 + blk.frozen.ffn.evalSeq act h1Norm

lemma evalSeq_def {h E_g d_k d_v d_ff : ℕ}
    (blk : GPT2DecoderBlock h E_g d_k d_v d_ff) (act : ℝ → ℝ) (eps : ℝ) {L : ℕ}
    (X : Fin L → Fin E_g → ℝ) :
    blk.evalSeq act eps X =
      let xNorm : Fin L → Fin E_g → ℝ := fun l ↦ blk.trainable.norm1.eval eps (X l)
      let h1 : Fin L → Fin E_g → ℝ :=
        X + blk.frozen.selfAttn.eval (NeuralNetwork.causalMask L) xNorm xNorm
      let h1Norm : Fin L → Fin E_g → ℝ := fun l ↦ blk.trainable.norm2.eval eps (h1 l)
      h1 + blk.frozen.ffn.evalSeq act h1Norm := by rfl

@[simp, grind =]
lemma evalSeq_apply {h E_g d_k d_v d_ff : ℕ}
    (blk : GPT2DecoderBlock h E_g d_k d_v d_ff) (act : ℝ → ℝ) (eps : ℝ) {L : ℕ}
    (X : Fin L → Fin E_g → ℝ) (l : Fin L) :
    blk.evalSeq act eps X l =
      let xNorm : Fin L → Fin E_g → ℝ := fun l' ↦ blk.trainable.norm1.eval eps (X l')
      let h1l : Fin E_g → ℝ :=
        X l + blk.frozen.selfAttn.eval (NeuralNetwork.causalMask L) xNorm xNorm l
      h1l + blk.frozen.ffn.eval act (blk.trainable.norm2.eval eps h1l) := by
  rw [evalSeq_def]
  simp

/-- Pre-LN clean residual stream identity: when the MHSA and FFN output projections are zero,
`blk.evalSeq act eps X = X` identically regardless of the layer-normalization parameters `norm1`
and `norm2`. -/
theorem evalSeq_of_zero_proj {h E_g d_k d_v d_ff L : ℕ}
    (blk : GPT2DecoderBlock h E_g d_k d_v d_ff)
    (hwo : blk.frozen.selfAttn.wo = ⟨0, 0⟩) (hfc2 : blk.frozen.ffn.fc2 = ⟨0, 0⟩)
    (act : ℝ → ℝ) (eps : ℝ) (X : Fin L → Fin E_g → ℝ) :
    blk.evalSeq act eps X = X := by
  ext l a; rw [blk.evalSeq_apply]; dsimp only
  simp [NeuralNetwork.MultiHeadAttention.eval_apply, NeuralNetwork.FeedForwardSublayer.eval_apply,
    hwo, hfc2, NeuralNetwork.AffineLayer.eval_apply]

/-- Autoregressive causal invariance of `blk.evalSeq`: row `l` depends only on `X l'` for `l' ≤ l`.
-/
theorem evalSeq_causal_congr {h E_g d_k d_v d_ff L : ℕ}
    (blk : GPT2DecoderBlock h E_g d_k d_v d_ff) (act : ℝ → ℝ) (eps : ℝ)
    {X₁ X₂ : Fin L → Fin E_g → ℝ} {l : Fin L}
    (hX : ∀ l' : Fin L, l'.val ≤ l.val → X₁ l' = X₂ l') :
    blk.evalSeq act eps X₁ l = blk.evalSeq act eps X₂ l := by
  rw [evalSeq_apply, evalSeq_apply]
  have hxNorm : ∀ l' : Fin L, l'.val ≤ l.val →
      blk.trainable.norm1.eval eps (X₁ l') = blk.trainable.norm1.eval eps (X₂ l') :=
    fun l' hl' ↦ congrArg (blk.trainable.norm1.eval eps) (hX l' hl')
  have hattn := blk.frozen.selfAttn.causalMask_congr_self hxNorm
  dsimp only
  rw [hX l le_rfl, hattn]

/-- `blk.evalSeq act eps` is `ContDiff ℝ r` whenever `ContDiff ℝ r act` and `0 < eps`. -/
theorem contDiff_evalSeq {h E_g d_k d_v d_ff L : ℕ}
    (blk : GPT2DecoderBlock h E_g d_k d_v d_ff) {act : ℝ → ℝ} {r : WithTop ℕ∞}
    (ha : ContDiff ℝ r act) {eps : ℝ} (heps : 0 < eps) :
    ContDiff ℝ r (blk.evalSeq act eps (L := L)) := by
  have hxNorm : ContDiff ℝ r (fun X : Fin L → Fin E_g → ℝ ↦
      fun l ↦ blk.trainable.norm1.eval eps (X l)) :=
    contDiff_pi.mpr fun l ↦ (blk.trainable.norm1.contDiff_eval heps).comp
      (contDiff_apply ℝ (fun _ : Fin L ↦ Fin E_g → ℝ) l)
  have hh1 : ContDiff ℝ r (fun X : Fin L → Fin E_g → ℝ ↦
      X + blk.frozen.selfAttn.eval (NeuralNetwork.causalMask L)
        (fun l ↦ blk.trainable.norm1.eval eps (X l))
        (fun l ↦ blk.trainable.norm1.eval eps (X l))) :=
    contDiff_id.add ((blk.frozen.selfAttn.contDiff_eval_self
      (fun i ↦ NeuralNetwork.causalMask_nonempty i)).comp hxNorm)
  have hh1Norm : ContDiff ℝ r (fun X : Fin L → Fin E_g → ℝ ↦ fun l ↦
      blk.trainable.norm2.eval eps ((X + blk.frozen.selfAttn.eval (NeuralNetwork.causalMask L)
        (fun l' ↦ blk.trainable.norm1.eval eps (X l'))
        (fun l' ↦ blk.trainable.norm1.eval eps (X l'))) l)) :=
    contDiff_pi.mpr fun l ↦ (blk.trainable.norm2.contDiff_eval heps).comp
      ((contDiff_apply ℝ (fun _ : Fin L ↦ Fin E_g → ℝ) l).comp hh1)
  exact hh1.add ((blk.frozen.ffn.contDiff_evalSeq ha).comp hh1Norm)

/-- Selective fine-tuning parameter bound (`0 < E_g`, `2 ≤ d_ff`): `4 * E_g < frozenParamCount`. -/
theorem trainableParamCount_lt_frozenParamCount {h E_g d_k d_v d_ff : ℕ}
    (blk : GPT2DecoderBlock h E_g d_k d_v d_ff) (hEg : 0 < E_g) (hdff : 2 ≤ d_ff) :
    blk.trainable.trainableParamCount < blk.frozen.frozenParamCount := by
  rw [GPT2TrainableBlockLN.trainableParamCount_eq, GPT2FrozenBlockCore.frozenParamCount_eq]
  have : 4 * E_g < d_ff * (E_g + 1) + E_g * (d_ff + 1) := by nlinarith
  omega

end GPT2DecoderBlock

/-- Stack of `N_LLM` pre-trained GPT-2 decoder blocks forming the SCA-LLM sequence backbone. -/
abbrev GPT2Backbone (h E_g d_k d_v d_ff : ℕ) : Type := List (GPT2DecoderBlock h E_g d_k d_v d_ff)

/-- Sequentially evaluate a `GPT2Backbone` stack across batch elements of `X`. -/
noncomputable def evalGPT2Stack {h E_g d_k d_v d_ff B L : ℕ} :
    GPT2Backbone h E_g d_k d_v d_ff → (ℝ → ℝ) → ℝ →
      (Fin B → Fin L → Fin E_g → ℝ) → (Fin B → Fin L → Fin E_g → ℝ)
  | [], _, _, X => X
  | blk :: rest, act, eps, X => evalGPT2Stack rest act eps (fun b ↦ blk.evalSeq act eps (X b))

@[simp, grind =]
lemma evalGPT2Stack_nil {h E_g d_k d_v d_ff B L : ℕ} (act : ℝ → ℝ) (eps : ℝ)
    (X : Fin B → Fin L → Fin E_g → ℝ) :
    evalGPT2Stack ([] : GPT2Backbone h E_g d_k d_v d_ff) act eps X = X := by rfl

@[simp, grind =]
lemma evalGPT2Stack_cons {h E_g d_k d_v d_ff B L : ℕ}
    (blk : GPT2DecoderBlock h E_g d_k d_v d_ff) (rest : GPT2Backbone h E_g d_k d_v d_ff)
    (act : ℝ → ℝ) (eps : ℝ) (X : Fin B → Fin L → Fin E_g → ℝ) :
    evalGPT2Stack (blk :: rest) act eps X =
      evalGPT2Stack rest act eps (fun b ↦ blk.evalSeq act eps (X b)) := by rfl

@[simp, grind =]
theorem evalGPT2Stack_append {h E_g d_k d_v d_ff B L : ℕ}
    (b₁ b₂ : GPT2Backbone h E_g d_k d_v d_ff) (act : ℝ → ℝ) (eps : ℝ)
    (X : Fin B → Fin L → Fin E_g → ℝ) :
    evalGPT2Stack (b₁ ++ b₂) act eps X = evalGPT2Stack b₂ act eps (evalGPT2Stack b₁ act eps X) := by
  induction b₁ generalizing X with
  | nil => rfl
  | cons blk rest ih => exact ih (fun b ↦ blk.evalSeq act eps (X b))

/-- Total frozen MHSA + FFN scalar parameters across a `GPT2Backbone` stack. -/
def gpt2StackFrozenParamCount {h E_g d_k d_v d_ff : ℕ}
    (blocks : GPT2Backbone h E_g d_k d_v d_ff) : ℕ :=
  (blocks.map fun blk ↦ blk.frozen.frozenParamCount).sum

@[simp, grind =]
lemma gpt2StackFrozenParamCount_nil {h E_g d_k d_v d_ff : ℕ} :
    gpt2StackFrozenParamCount ([] : GPT2Backbone h E_g d_k d_v d_ff) = 0 := by rfl

@[simp, grind =]
lemma gpt2StackFrozenParamCount_cons {h E_g d_k d_v d_ff : ℕ}
    (blk : GPT2DecoderBlock h E_g d_k d_v d_ff) (rest : GPT2Backbone h E_g d_k d_v d_ff) :
    gpt2StackFrozenParamCount (blk :: rest) =
      blk.frozen.frozenParamCount + gpt2StackFrozenParamCount rest := by rfl

/-- Total trainable layer-normalization scalar parameters across a `GPT2Backbone` stack. -/
def gpt2StackTrainableLNParamCount {h E_g d_k d_v d_ff : ℕ}
    (blocks : GPT2Backbone h E_g d_k d_v d_ff) : ℕ :=
  (blocks.map fun blk ↦ blk.trainable.trainableParamCount).sum

@[simp, grind =]
lemma gpt2StackTrainableLNParamCount_nil {h E_g d_k d_v d_ff : ℕ} :
    gpt2StackTrainableLNParamCount ([] : GPT2Backbone h E_g d_k d_v d_ff) = 0 := by rfl

@[simp, grind =]
lemma gpt2StackTrainableLNParamCount_cons {h E_g d_k d_v d_ff : ℕ}
    (blk : GPT2DecoderBlock h E_g d_k d_v d_ff) (rest : GPT2Backbone h E_g d_k d_v d_ff) :
    gpt2StackTrainableLNParamCount (blk :: rest) =
      blk.trainable.trainableParamCount + gpt2StackTrainableLNParamCount rest := by rfl

/-- Closed-form trainable LN parameter count `blocks.length * (4 * E_g)` of a `GPT2Backbone`. -/
theorem gpt2StackTrainableLNParamCount_eq_length_mul {h E_g d_k d_v d_ff : ℕ}
    (blocks : GPT2Backbone h E_g d_k d_v d_ff) :
    gpt2StackTrainableLNParamCount blocks = blocks.length * (4 * E_g) := by
  induction blocks with
  | nil => simp
  | cons blk rest ih =>
    rw [gpt2StackTrainableLNParamCount_cons, GPT2TrainableBlockLN.trainableParamCount_eq, ih,
      List.length_cons]; ring

/-- Total scalar parameters (frozen + trainable LN) across a `GPT2Backbone` stack. -/
def gpt2StackTotalParamCount {h E_g d_k d_v d_ff : ℕ}
    (blocks : GPT2Backbone h E_g d_k d_v d_ff) : ℕ :=
  (blocks.map GPT2DecoderBlock.totalParamCount).sum

@[simp, grind =]
lemma gpt2StackTotalParamCount_nil {h E_g d_k d_v d_ff : ℕ} :
    gpt2StackTotalParamCount ([] : GPT2Backbone h E_g d_k d_v d_ff) = 0 := by rfl

@[simp, grind =]
lemma gpt2StackTotalParamCount_cons {h E_g d_k d_v d_ff : ℕ}
    (blk : GPT2DecoderBlock h E_g d_k d_v d_ff) (rest : GPT2Backbone h E_g d_k d_v d_ff) :
    gpt2StackTotalParamCount (blk :: rest) =
      blk.totalParamCount + gpt2StackTotalParamCount rest := by rfl

/-- Exact additive decomposition of `gpt2StackTotalParamCount` into frozen + trainable LN counts. -/
theorem gpt2StackTotalParamCount_eq {h E_g d_k d_v d_ff : ℕ}
    (blocks : GPT2Backbone h E_g d_k d_v d_ff) :
    gpt2StackTotalParamCount blocks =
      gpt2StackFrozenParamCount blocks + gpt2StackTrainableLNParamCount blocks := by
  induction blocks with
  | nil => rfl
  | cons blk rest ih =>
    rw [gpt2StackTotalParamCount_cons, gpt2StackFrozenParamCount_cons,
      gpt2StackTrainableLNParamCount_cons, GPT2DecoderBlock.totalParamCount_eq, ih]; omega

/-- Exact autoregressive causal invariance across any stack of GPT-2 decoder blocks: row `l` of
`evalGPT2Stack blocks act eps X b` depends solely on `X b l'` for `l'.val ≤ l.val`. -/
theorem evalGPT2Stack_causal_congr {h E_g d_k d_v d_ff B L : ℕ}
    (blocks : GPT2Backbone h E_g d_k d_v d_ff) (act : ℝ → ℝ) (eps : ℝ)
    {X₁ X₂ : Fin B → Fin L → Fin E_g → ℝ} {b : Fin B} {l : Fin L}
    (hX : ∀ l' : Fin L, l'.val ≤ l.val → X₁ b l' = X₂ b l') :
    evalGPT2Stack blocks act eps X₁ b l = evalGPT2Stack blocks act eps X₂ b l := by
  induction blocks generalizing X₁ X₂ with
  | nil => exact hX l le_rfl
  | cons blk rest ih =>
    exact ih fun k hk ↦ blk.evalSeq_causal_congr act eps fun j hj ↦ hX j (hj.trans hk)

/-- `evalGPT2Stack blocks act eps` is `ContDiff ℝ r` whenever `ContDiff ℝ r act` and `0 < eps`. -/
theorem contDiff_evalGPT2Stack {h E_g d_k d_v d_ff B L : ℕ}
    (blocks : GPT2Backbone h E_g d_k d_v d_ff) {act : ℝ → ℝ} {r : WithTop ℕ∞}
    (ha : ContDiff ℝ r act) {eps : ℝ} (heps : 0 < eps) :
    ContDiff ℝ r (evalGPT2Stack blocks act eps (B := B) (L := L)) := by
  induction blocks with
  | nil => exact contDiff_id
  | cons blk rest ih =>
    exact ih.comp (contDiff_pi.mpr fun b ↦
      (blk.contDiff_evalSeq ha heps).comp
        (contDiff_apply ℝ (fun _ : Fin B ↦ Fin L → Fin E_g → ℝ) b))

/-- `evalGPT2Stack blocks act eps` is continuous whenever `Continuous act` and `0 < eps`. -/
theorem continuous_evalGPT2Stack {h E_g d_k d_v d_ff B L : ℕ}
    (blocks : GPT2Backbone h E_g d_k d_v d_ff) {act : ℝ → ℝ} (ha : Continuous act)
    {eps : ℝ} (heps : 0 < eps) :
    Continuous (evalGPT2Stack blocks act eps (B := B) (L := L)) :=
  (contDiff_evalGPT2Stack blocks (contDiff_zero.mpr ha) heps).continuous

/-- Selective fine-tuning parameter bound across any nonempty `GPT2Backbone` (`0 < E_g`,
`2 ≤ d_ff`). -/
theorem gpt2StackTrainableLNParamCount_lt_gpt2StackFrozenParamCount
    {h E_g d_k d_v d_ff : ℕ} {blocks : GPT2Backbone h E_g d_k d_v d_ff}
    (hblocks : blocks ≠ []) (hEg : 0 < E_g) (hdff : 2 ≤ d_ff) :
    gpt2StackTrainableLNParamCount blocks < gpt2StackFrozenParamCount blocks := by
  induction blocks with
  | nil => exact absurd rfl hblocks
  | cons blk rest ih =>
    rw [gpt2StackTrainableLNParamCount_cons, gpt2StackFrozenParamCount_cons]
    have hhead := blk.trainableParamCount_lt_frozenParamCount hEg hdff
    cases rest with
    | nil => simpa using hhead
    | cons blk' rest' => have htail := ih (List.cons_ne_nil blk' rest'); omega

/-! ### Output Head -/

/-- Linear isomorphism permuting the time/sequence dimension `Fin T` and feature dimension `Fin N`
of a 3-D tensor `Fin B → Fin T → Fin N → ℝ`. -/
def permuteTimeFeatEquiv (B T N : ℕ) :
    (Fin B → Fin T → Fin N → ℝ) ≃ₗ[ℝ] (Fin B → Fin N → Fin T → ℝ) where
  toFun H b i t := H b t i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun H_perm b t i := H_perm b i t
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma permuteTimeFeatEquiv_apply (B T N : ℕ) (H : Fin B → Fin T → Fin N → ℝ)
    (b : Fin B) (i : Fin N) (t : Fin T) :
    permuteTimeFeatEquiv B T N H b i t = H b t i := by rfl

/-- Exact involutive symmetry of `permuteTimeFeatEquiv`: its inverse equals
`permuteTimeFeatEquiv B N T`. -/
@[simp, grind =]
lemma permuteTimeFeatEquiv_symm (B T N : ℕ) :
    (permuteTimeFeatEquiv B T N).symm = permuteTimeFeatEquiv B N T := by rfl

/-- `permuteTimeFeatEquiv B T N` is `ContDiff ℝ r` for every regularity order `r`. -/
theorem contDiff_permuteTimeFeatEquiv (B T N : ℕ) {r : WithTop ℕ∞} :
    ContDiff ℝ r
      (permuteTimeFeatEquiv B T N :
        (Fin B → Fin T → Fin N → ℝ) → (Fin B → Fin N → Fin T → ℝ)) :=
  (permuteTimeFeatEquiv B T N).toContinuousLinearMap.contDiff

/-- Two-stage SCA-LLM output head mapping LLM hidden states `Fin B → Fin L → Fin E_g → ℝ` to
normalized future CSI predictions `Fin B → Fin P → Fin N → ℝ` via feature projection
(`E_g → N_hs' → N`), time-feature permutation, temporal projection (`L → N_hs'' → P`), and inverse
permutation. -/
@[ext]
structure OutputHead (E_g N_hs' N L N_hs'' P : ℕ) where
  /-- First feature-dimension affine layer mapping `E_g` to `N_hs'`. -/
  linear3 : NeuralNetwork.AffineLayer E_g N_hs'
  /-- Second feature-dimension affine layer mapping `N_hs'` to `N`. -/
  linear4 : NeuralNetwork.AffineLayer N_hs' N
  /-- First sequence-length affine layer mapping `L` to `N_hs''`. -/
  linear5 : NeuralNetwork.AffineLayer L N_hs''
  /-- Second sequence-length affine layer mapping `N_hs''` to `P`. -/
  linear6 : NeuralNetwork.AffineLayer N_hs'' P

namespace OutputHead

/-- Feature-dimension projection $\mathbf{H}' = \mathrm{Linear}_4(\mathrm{Linear}_3(
\mathbf{H}_{\mathrm{LLM}}))$ mapping `E_g → N` independently at each `(b, l)`. -/
def featureProj {E_g N_hs' N L N_hs'' P B : ℕ} (O : OutputHead E_g N_hs' N L N_hs'' P)
    (H_llm : Fin B → Fin L → Fin E_g → ℝ) : Fin B → Fin L → Fin N → ℝ :=
  fun b l ↦ O.linear4.eval (O.linear3.eval (H_llm b l))

lemma featureProj_def {E_g N_hs' N L N_hs'' P B : ℕ} (O : OutputHead E_g N_hs' N L N_hs'' P)
    (H_llm : Fin B → Fin L → Fin E_g → ℝ) :
    O.featureProj H_llm = fun b l ↦ O.linear4.eval (O.linear3.eval (H_llm b l)) := by rfl

@[simp, grind =]
lemma featureProj_apply {E_g N_hs' N L N_hs'' P B : ℕ} (O : OutputHead E_g N_hs' N L N_hs'' P)
    (H_llm : Fin B → Fin L → Fin E_g → ℝ) (b : Fin B) (l : Fin L) :
    O.featureProj H_llm b l = O.linear4.eval (O.linear3.eval (H_llm b l)) := by rfl

/-- Temporal-dimension projection $\hat{\mathbf{H}}_{\mathrm{permuted}} =
\mathrm{Linear}_6(\mathrm{Linear}_5(\mathbf{H}'_{\mathrm{permuted}}))$ mapping `L → P`
independently for each feature index `(b, i)`. -/
def temporalProj {E_g N_hs' N L N_hs'' P B : ℕ} (O : OutputHead E_g N_hs' N L N_hs'' P)
    (H_perm : Fin B → Fin N → Fin L → ℝ) : Fin B → Fin N → Fin P → ℝ :=
  fun b i ↦ O.linear6.eval (O.linear5.eval (H_perm b i))

lemma temporalProj_def {E_g N_hs' N L N_hs'' P B : ℕ} (O : OutputHead E_g N_hs' N L N_hs'' P)
    (H_perm : Fin B → Fin N → Fin L → ℝ) :
    O.temporalProj H_perm = fun b i ↦ O.linear6.eval (O.linear5.eval (H_perm b i)) := by rfl

@[simp, grind =]
lemma temporalProj_apply {E_g N_hs' N L N_hs'' P B : ℕ} (O : OutputHead E_g N_hs' N L N_hs'' P)
    (H_perm : Fin B → Fin N → Fin L → ℝ) (b : Fin B) (i : Fin N) :
    O.temporalProj H_perm b i = O.linear6.eval (O.linear5.eval (H_perm b i)) := by rfl

/-- Complete `OutputHead` evaluation mapping `Fin B → Fin L → Fin E_g → ℝ` to normalized future CSI
predictions `Fin B → Fin P → Fin N → ℝ`. -/
def eval {E_g N_hs' N L N_hs'' P B : ℕ} (O : OutputHead E_g N_hs' N L N_hs'' P)
    (H_llm : Fin B → Fin L → Fin E_g → ℝ) : Fin B → Fin P → Fin N → ℝ :=
  (permuteTimeFeatEquiv B P N).symm
    (O.temporalProj (permuteTimeFeatEquiv B L N (O.featureProj H_llm)))

lemma eval_def {E_g N_hs' N L N_hs'' P B : ℕ} (O : OutputHead E_g N_hs' N L N_hs'' P)
    (H_llm : Fin B → Fin L → Fin E_g → ℝ) :
    O.eval H_llm =
      (permuteTimeFeatEquiv B P N).symm
        (O.temporalProj (permuteTimeFeatEquiv B L N (O.featureProj H_llm))) := by rfl

@[simp, grind =]
lemma eval_apply {E_g N_hs' N L N_hs'' P B : ℕ} (O : OutputHead E_g N_hs' N L N_hs'' P)
    (H_llm : Fin B → Fin L → Fin E_g → ℝ) (b : Fin B) (p : Fin P) (i : Fin N) :
    O.eval H_llm b p i =
      O.linear6.eval (O.linear5.eval (fun l ↦ O.linear4.eval (O.linear3.eval (H_llm b l)) i)) p :=
  by rfl

/-- Total trainable scalar parameters across `linear3`, `linear4`, `linear5`, and `linear6`. -/
def paramCount {E_g N_hs' N L N_hs'' P : ℕ} (O : OutputHead E_g N_hs' N L N_hs'' P) : ℕ :=
  O.linear3.paramCount + O.linear4.paramCount + O.linear5.paramCount + O.linear6.paramCount

lemma paramCount_def {E_g N_hs' N L N_hs'' P : ℕ} (O : OutputHead E_g N_hs' N L N_hs'' P) :
    O.paramCount =
      O.linear3.paramCount + O.linear4.paramCount + O.linear5.paramCount + O.linear6.paramCount :=
  by rfl

@[simp, grind =]
theorem paramCount_eq {E_g N_hs' N L N_hs'' P : ℕ} (O : OutputHead E_g N_hs' N L N_hs'' P) :
    O.paramCount =
      N_hs' * (E_g + 1) + N * (N_hs' + 1) + N_hs'' * (L + 1) + P * (N_hs'' + 1) := by
  simp only [O.paramCount_def, NeuralNetwork.AffineLayer.paramCount_eq]

/-- `O.featureProj` is `ContDiff ℝ r` for every regularity order `r`. -/
theorem contDiff_featureProj {E_g N_hs' N L N_hs'' P B : ℕ}
    (O : OutputHead E_g N_hs' N L N_hs'' P) {r : WithTop ℕ∞} :
    ContDiff ℝ r (O.featureProj (B := B)) :=
  contDiff_map2 (O.linear4.contDiff_eval.comp O.linear3.contDiff_eval)

/-- `O.temporalProj` is `ContDiff ℝ r` for every regularity order `r`. -/
theorem contDiff_temporalProj {E_g N_hs' N L N_hs'' P B : ℕ}
    (O : OutputHead E_g N_hs' N L N_hs'' P) {r : WithTop ℕ∞} :
    ContDiff ℝ r (O.temporalProj (B := B)) :=
  contDiff_map2 (O.linear6.contDiff_eval.comp O.linear5.contDiff_eval)

/-- `O.eval` is `ContDiff ℝ r` for every regularity order `r` (including `r = ⊤`). -/
theorem contDiff_eval {E_g N_hs' N L N_hs'' P B : ℕ}
    (O : OutputHead E_g N_hs' N L N_hs'' P) {r : WithTop ℕ∞} :
    ContDiff ℝ r (O.eval (B := B)) :=
  (contDiff_permuteTimeFeatEquiv B N P).comp
    (O.contDiff_temporalProj.comp
      ((contDiff_permuteTimeFeatEquiv B L N).comp O.contDiff_featureProj))

/-- `O.eval` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_top_eval {E_g N_hs' N L N_hs'' P B : ℕ}
    (O : OutputHead E_g N_hs' N L N_hs'' P) :
    ContDiff ℝ ⊤ (O.eval (B := B)) :=
  O.contDiff_eval

/-- `O.eval` is continuous on `Fin B → Fin L → Fin E_g → ℝ`. -/
theorem continuous_eval {E_g N_hs' N L N_hs'' P B : ℕ}
    (O : OutputHead E_g N_hs' N L N_hs'' P) :
    Continuous (O.eval (B := B)) :=
  (O.contDiff_eval (r := 0)).continuous

/-- Width-`1` `Conv1DLayer` realization of `O.featureProj` along the time dimension `Fin L`. -/
theorem featureProj_eq_conv1D_kSize_one {E_g N_hs' N L N_hs'' P B : ℕ}
    (O : OutputHead E_g N_hs' N L N_hs'' P) (H_llm : Fin B → Fin L → Fin E_g → ℝ)
    (b : Fin B) (l : Fin L) :
    let c3 := Conv1DLayer.ofAffineLayer O.linear3
    let c4 := Conv1DLayer.ofAffineLayer O.linear4
    let hlen : L = validOutLen (validOutLen L 1) 1 := by rw [validOutLen_one, validOutLen_one]
    O.featureProj H_llm b l = c4.validEval (c3.validEval (H_llm b)) (l.cast hlen) :=
  twoAffineSeq_eq_conv1D_kSize_one O.linear3 O.linear4 (H_llm b) l

/-- Width-`1` `Conv1DLayer` realization of `O.temporalProj` along the feature dimension `Fin N`. -/
theorem temporalProj_eq_conv1D_kSize_one {E_g N_hs' N L N_hs'' P B : ℕ}
    (O : OutputHead E_g N_hs' N L N_hs'' P) (H_perm : Fin B → Fin N → Fin L → ℝ)
    (b : Fin B) (i : Fin N) :
    let c5 := Conv1DLayer.ofAffineLayer O.linear5
    let c6 := Conv1DLayer.ofAffineLayer O.linear6
    let hlen : N = validOutLen (validOutLen N 1) 1 := by rw [validOutLen_one, validOutLen_one]
    O.temporalProj H_perm b i = c6.validEval (c5.validEval (H_perm b)) (i.cast hlen) :=
  twoAffineSeq_eq_conv1D_kSize_one O.linear5 O.linear6 (H_perm b) i

end OutputHead

/-! ### Experimental Hyperparameter Parameter-Budget Witness (`4 × 4` MIMO-OFDM + 6-Layer GPT-2) -/

/-- Concrete selective fine-tuning parameter audit at the Section V-B–C `4 × 4` MIMO-OFDM GPT-2
configuration (`N = 32`, `L = 24`, `P = 6`, `E_c = 64`, `N_hs = N_hs' = N_hs'' = 128`, `N_ca = 4`,
`n = 32`, `chPerGroup = 4`, `H_dct = W_dct = 7`, `L_red = 8` fixing unspecified $R = 16$, and
`N_LLM = 6` GPT-2 layers with `h = 12`, `E_g = 768`, `d_k = d_v = 64`, `d_ff = 3072`, counting the
$24 \times 768$ positional table of Eq. (15) and omitting standalone final `ln_f`): trainable
parameters sum to `2,049,630` (including `18,432` LN parameters), strictly below the `42,508,800`
frozen MHSA + FFN parameters. -/
theorem exists_sca_llm_experimental_parameter_budget :
    ∃ (csiEmb : CSIEmbeddingLayer 32 128 64)
      (sca : SCAModule 24 32 4 7 7 8)
      (llmEmb : LLMEmbeddingLayer 32 64 24 768)
      (blocks : GPT2Backbone 12 768 64 64 3072)
      (head : OutputHead 768 128 32 24 128 6),
      sca.mscaLayers.length = 4 ∧
      blocks.length = 6 ∧
      gpt2StackTrainableLNParamCount blocks = 18432 ∧
      gpt2StackFrozenParamCount blocks = 42508800 ∧
      csiEmb.paramCount + sca.trainableParamCount + llmEmb.totalParamCount +
        gpt2StackTrainableLNParamCount blocks + head.paramCount = 2049630 ∧
      csiEmb.paramCount + sca.trainableParamCount + llmEmb.totalParamCount +
        gpt2StackTrainableLNParamCount blocks + head.paramCount <
        gpt2StackFrozenParamCount blocks := by
  let zAff (m k : ℕ) : NeuralNetwork.AffineLayer m k := ⟨0, 0⟩
  let csiEmb : CSIEmbeddingLayer 32 128 64 := ⟨zAff 32 128, zAff 128 (32 * 64)⟩
  let msca : MSCALayer 32 4 7 7 8 := ⟨scaDefaultFreqs32x7x7, zAff (32 * 4) 8, zAff 8 (32 * 4)⟩
  let sca : SCAModule 24 32 4 7 7 8 := ⟨⟨0, 0⟩, List.replicate 4 msca, ⟨0, 0⟩⟩
  let llmEmb : LLMEmbeddingLayer 32 64 24 768 := ⟨zAff (32 * 64) 768, 0⟩
  let zHead : NeuralNetwork.AttentionHead 768 64 64 := ⟨zAff 768 64, zAff 768 64, zAff 768 64⟩
  let blk : GPT2DecoderBlock 12 768 64 64 3072 :=
    ⟨⟨⟨fun _ ↦ zHead, zAff (12 * 64) 768⟩, ⟨zAff 768 3072, zAff 3072 768⟩⟩, ⟨⟨1, 0⟩, ⟨1, 0⟩⟩⟩
  let blocks : GPT2Backbone 12 768 64 64 3072 := List.replicate 6 blk
  let head : OutputHead 768 128 32 24 128 6 :=
    ⟨zAff 768 128, zAff 128 32, zAff 24 128, zAff 128 6⟩
  have hln : gpt2StackTrainableLNParamCount blocks = 18432 := by
    rw [gpt2StackTrainableLNParamCount_eq_length_mul]; simp [blocks]
  have hfrz : gpt2StackFrozenParamCount blocks = 42508800 := by
    simp only [blocks, gpt2StackFrozenParamCount, List.map_replicate, List.sum_replicate,
      smul_eq_mul, GPT2FrozenBlockCore.frozenParamCount_eq]
  have hmsca : MSCALayer.stackTrainableParamCount (List.replicate 4 msca) = 8736 := by
    simp only [List.replicate_succ, List.replicate_zero, MSCALayer.stackTrainableParamCount_cons,
      MSCALayer.stackTrainableParamCount_nil, MSCALayer.trainableParamCount_eq]
  have htot : csiEmb.paramCount + sca.trainableParamCount + llmEmb.totalParamCount +
      gpt2StackTrainableLNParamCount blocks + head.paramCount = 2049630 := by
    rw [hln, CSIEmbeddingLayer.paramCount_eq, SCAModule.trainableParamCount_eq,
      LLMEmbeddingLayer.totalParamCount_eq, OutputHead.paramCount_eq]
    dsimp only [sca]; rw [hmsca]
  refine ⟨csiEmb, sca, llmEmb, blocks, head, by simp [sca], by simp [blocks], hln, hfrz, htot, ?_⟩
  rw [htot, hfrz]; norm_num

end Papers.arxiv_2509_08139
