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

public import Papers.arxiv_2509_08139.ChannelModel
public import Papers.arxiv_2509_08139.AdapterAndLLM

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# End-to-End SCA-LLM Framework, NMSE Evaluation, and Ablation Analysis

This module assembles the end-to-end `SCALLMFramework` for `arXiv:2509.08139v2` in Lean with
standard axioms, formalizing its forward real-valued and complex MIMO-OFDM uplink/downlink/
subcarrier-batched predictors, positive affine scale-shift equivariance, continuity, parameter-count
decompositions, normalized mean squared error (NMSE) evaluation metrics, ablation architectures,
and a joint non-vacuity witness on the $4 \times 4$ GSCM MIMO-OFDM benchmark channel.

## Main declarations

- `Papers.arxiv_2509_08139.SCALLMFramework`: end-to-end SCA-LLM model bundling `csiEmb`, `sca`,
  `llmEmb`, `backbone`, and `head`, together with `forwardNormalized`, `forwardReal`,
  `predictULBatch`, `predictDLBatch`, `predictULSubcarriers`, `trainableParamCount`,
  `frozenParamCount`, `totalParamCount`, `trainableParamCount_lt_totalParamCount`,
  `forwardReal_affine`, `continuous_forwardNormalized`, and `continuousAt_forwardReal`.
- `Papers.arxiv_2509_08139.tensorEnergySq`, `Papers.arxiv_2509_08139.nmseReal`,
  `Papers.arxiv_2509_08139.nmseComplexUL`, `Papers.arxiv_2509_08139.stepEnergySq`,
  `Papers.arxiv_2509_08139.nmseStep`, `Papers.arxiv_2509_08139.nmseDB`: tensor energy, real
  and complex NMSE loss, exact three-way real / complex UL / reciprocal DL NMSE equivalence
  (including `SCALLMFramework.nmseComplexUL_predictULSubcarriers_eq_nmseReal`), end-to-end scale
  invariance, power-weighted step-wise NMSE convex decomposition and sandwich bounds, and decibel
  NMSE monotonicity and ratio laws.
- `Papers.arxiv_2509_08139.AdapterOnlyPredictor`, `Papers.arxiv_2509_08139.DirectGPT2Predictor`:
  ablation variants (`w/o GPT-2` and full fine-tuning `GPT-2`) with exact `SCALLMFramework`
  specialization theorems and the experimental `4 × 4` MIMO-OFDM parameter-budget comparison.
- Section 4 joint intended-domain non-vacuity: `benchmarkGSCMSampleSeq`, `benchmarkGSCMPastUL`,
  `benchmarkGSCMTrueUL`, `benchmarkGSCMPastReal`, `benchmarkGSCMTrueReal`, and
  `exists_sca_llm_nonvacuous_gscm_4x4`.

## Source correspondence

From `manuscript.tex` and `figs/proposed_method.pdf`:

- Section III-A/B Eq. (2), Eq. (7), and Section IV Eq. (8) (lines 254–263):
  `SCALLMFramework.predictULBatch`, `SCALLMFramework.predictDLBatch`,
  `SCALLMFramework.predictULSubcarriers`.
- Section IV Eqs. (9)–(19) (lines 240–410) and `figs/proposed_method.pdf`: `SCALLMFramework`,
  `SCALLMFramework.forwardNormalized`, `SCALLMFramework.forwardReal`,
  `SCALLMFramework.trainableParamCount`, `SCALLMFramework.frozenParamCount`,
  `SCALLMFramework.totalParamCount`, `SCALLMFramework.forwardReal_affine`.
- Section V-A/B (lines 415–444) and Section V-C Eq. (20) (lines 448–460):
  `tensorEnergySq`, `nmseReal`, `nmseComplexUL`, `exists_sca_llm_experimental_budget_vs_fft`,
  `exists_sca_llm_nonvacuous_gscm_4x4`.
- Section V-D (lines 461–598): `stepEnergySq`, `nmseStep`,
  `nmseReal_eq_sum_stepEnergySq_mul_nmseStep`, `nmseReal_mem_Icc_of_nmseStep_mem_Icc`, `nmseDB`.
- Section V-E (lines 600–605): `AdapterOnlyPredictor`, `DirectGPT2Predictor`,
  `AdapterOnlyPredictor.toSCALLMFramework_forwardReal`,
  `DirectGPT2Predictor.toSCALLMFramework_forwardReal`.

## Formalization Notes

- The experimental parameter-budget witness `exists_sca_llm_experimental_budget_vs_fft` fixes
  the unspecified MSCA reduction ratio at $R = 16$ (`L_red = 8`, vs. `L_red = 16` in
  `SpectralDCT.exists_msca_32_4_7_7_separates_gap_blind_mode`), counts the $L \times E_g =
  24 \times 768$ positional embedding table $\mathbf{P}$ of Eq. (15) rather than GPT-2's full
  `1024`-position table, and omits GPT-2's standalone final LayerNorm `ln_f`.
- The analytic non-vacuity witness `exists_sca_llm_nonvacuous_gscm_4x4` uses `benchmarkOFDMGrid`
  with subcarrier-0 frequency `fBase = 2.4 GHz` (rather than band center `2.4 GHz`) and
  `benchmarkGSCMSampleSeq` with sampling step $\Delta t = 1/100\;\mathrm{s} = 10\;\mathrm{ms}$
  (rather than Section V-A's `0.625 ms` SRS periodicity) for closed-form rational phase evaluation.
  All general framework, NMSE, and ablation theorems hold over arbitrary dimensions and grids.
-/

public section

namespace Papers.arxiv_2509_08139

open scoped BigOperators Matrix.Norms.Frobenius

/-! ### Helper Transport for `Conv2D3x3Same` -/

/-- Transport a `Conv2D3x3Same` filter along channel-dimension equalities `hi : inCh = inCh'` and
`ho : outCh = outCh'`. -/
def Conv2D3x3Same.cast {inCh outCh inCh' outCh' : ℕ}
    (hi : inCh = inCh') (ho : outCh = outCh') (C : Conv2D3x3Same inCh outCh) :
    Conv2D3x3Same inCh' outCh' :=
  hi ▸ ho ▸ C

lemma Conv2D3x3Same.cast_eval {inCh outCh inCh' outCh' B N E_c : ℕ}
    (hi : inCh = inCh') (ho : outCh = outCh') (C : Conv2D3x3Same inCh outCh)
    (X : Fin B → Fin inCh' → Matrix (Fin N) (Fin E_c) ℝ) :
    (C.cast hi ho).eval X =
      fun b c_out ↦ C.eval (fun b' c_in ↦ X b' (c_in.cast hi)) b (c_out.cast ho.symm) := by
  cases C
  subst hi
  subst ho
  rfl

/-! ### End-to-End SCA-LLM Framework (Section IV & `figs/proposed_method.pdf`) -/

/-- End-to-end SCA-LLM wireless channel prediction framework bundling the CSI embedding layer,
Spectral Channel Adaptation (SCA) module, LLM embedding and positional encoding layer, selectively
fine-tuned GPT-2 backbone, and two-stage output head. -/
@[ext]
structure SCALLMFramework
    (N N_hs E_c L n chPerGroup H_dct W_dct L_red h E_g d_k d_v d_ff N_hs' N_hs'' P : ℕ) where
  /-- Pointwise CSI embedding layer lifting `N`-D real vectors to `(N, E_c)` feature maps. -/
  csiEmb : CSIEmbeddingLayer N N_hs E_c
  /-- Spectral Channel Adaptation (SCA) module with 2-D convolutions and MSCA layers. -/
  sca : SCAModule L n chPerGroup H_dct W_dct L_red
  /-- LLM linear projection and broadcast positional embedding layer (`N * E_c → E_g`). -/
  llmEmb : LLMEmbeddingLayer N E_c L E_g
  /-- Pre-trained GPT-2 causal decoder backbone (`N_LLM` blocks). -/
  backbone : GPT2Backbone h E_g d_k d_v d_ff
  /-- Two-stage feature and temporal output head projecting `(L, E_g) → (P, N)`. -/
  head : OutputHead E_g N_hs' N L N_hs'' P

namespace SCALLMFramework

section ForwardAndParams

variable {N N_hs E_c L n chPerGroup H_dct W_dct L_red h E_g d_k d_v d_ff N_hs' N_hs'' P : ℕ}
  (M : SCALLMFramework N N_hs E_c L n chPerGroup H_dct W_dct L_red h E_g d_k d_v d_ff N_hs'
    N_hs'' P)

/-- Normalized-domain forward pass of `SCALLMFramework`:
`csiEmb → sca → llmEmb → evalGPT2Stack backbone → head`. -/
noncomputable def forwardNormalized (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H_norm : Fin B → Fin L → Fin N → ℝ) : Fin B → Fin P → Fin N → ℝ :=
  M.head.eval
    (evalGPT2Stack M.backbone act eps (M.llmEmb.eval (M.sca.eval (M.csiEmb.eval H_norm))))

lemma forwardNormalized_def (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H_norm : Fin B → Fin L → Fin N → ℝ) :
    M.forwardNormalized act eps H_norm = M.head.eval
      (evalGPT2Stack M.backbone act eps (M.llmEmb.eval (M.sca.eval (M.csiEmb.eval H_norm)))) := by
  rfl

@[simp, grind =]
lemma forwardNormalized_apply (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H_norm : Fin B → Fin L → Fin N → ℝ) (b : Fin B) (p : Fin P) (i : Fin N) :
    M.forwardNormalized act eps H_norm b p i =
      M.head.eval
        (evalGPT2Stack M.backbone act eps (M.llmEmb.eval (M.sca.eval (M.csiEmb.eval H_norm))))
        b p i := by
  rfl

/-- End-to-end real-valued forward pass of `SCALLMFramework` wrapping `forwardNormalized` with
global tensor standardization (`normalizeTensor`) and scale/mean restoration
(`denormalizeTensor`). -/
noncomputable def forwardReal (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H : Fin B → Fin L → Fin N → ℝ) : Fin B → Fin P → Fin N → ℝ :=
  denormalizeTensor (tensorMean H) (tensorStd H)
    (M.forwardNormalized act eps (normalizeTensor H))

lemma forwardReal_def (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H : Fin B → Fin L → Fin N → ℝ) :
    M.forwardReal act eps H =
      denormalizeTensor (tensorMean H) (tensorStd H)
        (M.forwardNormalized act eps (normalizeTensor H)) := by
  rfl

@[simp, grind =]
lemma forwardReal_apply (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H : Fin B → Fin L → Fin N → ℝ) (b : Fin B) (p : Fin P) (i : Fin N) :
    M.forwardReal act eps H b p i =
      M.forwardNormalized act eps (normalizeTensor H) b p i * tensorStd H + tensorMean H := by
  rw [forwardReal_def, denormalizeTensor_apply]

/-- Total trainable scalar parameters under selective fine-tuning: adapter (`csiEmb + sca`),
LLM embedding (`proj + posEmb`), GPT-2 layer normalizations, and output head. -/
def trainableParamCount : ℕ :=
  M.csiEmb.paramCount + M.sca.trainableParamCount + M.llmEmb.totalParamCount +
    gpt2StackTrainableLNParamCount M.backbone + M.head.paramCount

lemma trainableParamCount_def :
    M.trainableParamCount =
      M.csiEmb.paramCount + M.sca.trainableParamCount + M.llmEmb.totalParamCount +
        gpt2StackTrainableLNParamCount M.backbone + M.head.paramCount := by
  rfl

/-- Total frozen pre-trained parameters in the GPT-2 MHSA and FFN sublayers. -/
def frozenParamCount : ℕ :=
  gpt2StackFrozenParamCount M.backbone

lemma frozenParamCount_def :
    M.frozenParamCount = gpt2StackFrozenParamCount M.backbone := by
  rfl

/-- Total scalar parameters (`trainableParamCount + frozenParamCount`) in `M`. -/
def totalParamCount : ℕ :=
  M.trainableParamCount + M.frozenParamCount

lemma totalParamCount_def :
    M.totalParamCount = M.trainableParamCount + M.frozenParamCount := by
  rfl

/-- Selective fine-tuning strictly reduces the trainable parameter count below the total parameter
count whenever the GPT-2 backbone is nonempty and either `0 < E_g` or `0 < d_ff`. -/
theorem trainableParamCount_lt_totalParamCount
    (hbb : M.backbone ≠ []) (hdim : 0 < E_g ∨ 0 < d_ff) :
    M.trainableParamCount < M.totalParamCount := by
  have hfrz : 0 < M.frozenParamCount := by
    rw [frozenParamCount_def]
    rcases M with ⟨_, _, _, backbone, _⟩
    cases backbone with
    | nil => exact absurd rfl hbb
    | cons blk rest =>
      rw [gpt2StackFrozenParamCount_cons, GPT2FrozenBlockCore.frozenParamCount_eq]
      rcases hdim with hEg | hdff
      · have hpos : 0 < E_g * (h * d_v + 1) := mul_pos hEg (Nat.succ_pos _)
        omega
      · have hpos : 0 < d_ff * (E_g + 1) := mul_pos hdff (Nat.succ_pos _)
        omega
  rw [totalParamCount_def]
  omega

/-- End-to-end positive affine scale-shift equivariance of `SCALLMFramework.forwardReal`:
for `0 < B`, `0 < L`, `0 < N`, `0 < a`, and arbitrary shift `c : ℝ`, scaling and shifting the
input tensor by `x ↦ a * x + c` yields the identically scaled and shifted prediction. -/
theorem forwardReal_affine (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (hB : 0 < B) (hL : 0 < L) (hN : 0 < N) {a : ℝ} (ha : 0 < a) (c : ℝ)
    (H : Fin B → Fin L → Fin N → ℝ) :
    M.forwardReal act eps (fun b l i ↦ a * H b l i + c) =
      fun b p i ↦ a * M.forwardReal act eps H b p i + c := by
  ext b p i
  rw [forwardReal_apply, forwardReal_apply, normalizeTensor_affine hB hL hN ha c H,
    tensorStd_affine hB hL hN ha c H, tensorMean_affine hB hL hN a c H]
  ring

/-- End-to-end positive scalar scaling equivariance of `SCALLMFramework.forwardReal`. -/
theorem forwardReal_smul_pos (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (hB : 0 < B) (hL : 0 < L) (hN : 0 < N) {a : ℝ} (ha : 0 < a)
    (H : Fin B → Fin L → Fin N → ℝ) :
    M.forwardReal act eps (a • H) = a • M.forwardReal act eps H := by
  have haff := M.forwardReal_affine act eps hB hL hN ha 0 H
  simpa only [add_zero, Pi.smul_def, smul_eq_mul] using haff

/-- End-to-end additive shift equivariance of `SCALLMFramework.forwardReal`. -/
theorem forwardReal_add_const (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (hB : 0 < B) (hL : 0 < L) (hN : 0 < N) (c : ℝ)
    (H : Fin B → Fin L → Fin N → ℝ) :
    M.forwardReal act eps (fun b l i ↦ H b l i + c) =
      fun b p i ↦ M.forwardReal act eps H b p i + c := by
  simpa only [one_mul] using M.forwardReal_affine act eps hB hL hN zero_lt_one c H

/-- `M.forwardNormalized act eps` is continuous whenever `act` is continuous and `0 < eps`. -/
theorem continuous_forwardNormalized {act : ℝ → ℝ} (ha : Continuous act)
    {eps : ℝ} (heps : 0 < eps) {B : ℕ} :
    Continuous (M.forwardNormalized act eps (B := B)) := by
  have hdef :
      (M.forwardNormalized act eps (B := B)) =
        fun H_norm ↦ M.head.eval (evalGPT2Stack M.backbone act eps
          (M.llmEmb.eval (M.sca.eval (M.csiEmb.eval H_norm)))) := by
    ext H_norm b p i
    rw [forwardNormalized_apply]
  rw [hdef]
  exact M.head.continuous_eval.comp
    ((continuous_evalGPT2Stack M.backbone ha heps).comp
      (M.llmEmb.continuous_eval.comp (M.sca.continuous_eval.comp M.csiEmb.continuous_eval)))

/-- `M.forwardReal act eps` is continuous at every non-constant tensor `H` (`0 < tensorStd H`)
whenever `act` is continuous and `0 < eps`. -/
theorem continuousAt_forwardReal {act : ℝ → ℝ} (ha : Continuous act)
    {eps : ℝ} (heps : 0 < eps) {B : ℕ} {H : Fin B → Fin L → Fin N → ℝ}
    (hstd : 0 < tensorStd H) :
    ContinuousAt (M.forwardReal act eps (B := B)) H := by
  refine continuousAt_pi.mpr fun b ↦ continuousAt_pi.mpr fun p ↦ continuousAt_pi.mpr fun i ↦ ?_
  have hfun :
      (fun H' : Fin B → Fin L → Fin N → ℝ ↦ M.forwardReal act eps H' b p i) =
        fun H' ↦ M.forwardNormalized act eps (normalizeTensor H') b p i * tensorStd H' +
          tensorMean H' := by
    ext H'
    rw [forwardReal_apply]
  rw [hfun]
  have hnorm_cont : ContinuousAt
      (fun H' : Fin B → Fin L → Fin N → ℝ ↦
        M.forwardNormalized act eps (normalizeTensor H') b p i) H := by
    have hcoord : Continuous
        (fun Y : Fin B → Fin L → Fin N → ℝ ↦ M.forwardNormalized act eps Y b p i) :=
      (continuous_apply i).comp ((continuous_apply p).comp ((continuous_apply b).comp
        (M.continuous_forwardNormalized ha heps)))
    exact hcoord.continuousAt.comp (continuousAt_normalizeTensor hstd)
  exact (hnorm_cont.mul continuous_tensorStd.continuousAt).add
    (contDiff_tensorMean (r := 0)).continuous.continuousAt

end ForwardAndParams

section ComplexPredictors

variable {nBS nUE N_hs E_c L n chPerGroup H_dct W_dct L_red h E_g d_k d_v d_ff N_hs' N_hs'' P : ℕ}
  (M : SCALLMFramework (csiRealDim nBS nUE) N_hs E_c L n chPerGroup H_dct W_dct L_red
    h E_g d_k d_v d_ff N_hs' N_hs'' P)

/-- End-to-end complex MIMO-OFDM uplink predictor mapping batched historical complex CSI
sequences `H_past : Fin B → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ` to predicted future uplink CSI
sequences via stacked real/imaginary vectorization `csiToRealEquiv nBS nUE`. -/
noncomputable def predictULBatch (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H_past : Fin B → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ) :
    Fin B → Fin P → Matrix (Fin nBS) (Fin nUE) ℂ :=
  fun b p ↦ (csiToRealEquiv nBS nUE).symm
    (M.forwardReal act eps (fun b' l' ↦ csiToRealEquiv nBS nUE (H_past b' l')) b p)

lemma predictULBatch_def (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H_past : Fin B → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ) :
    M.predictULBatch act eps H_past = fun b p ↦ (csiToRealEquiv nBS nUE).symm
      (M.forwardReal act eps (fun b' l' ↦ csiToRealEquiv nBS nUE (H_past b' l')) b p) := by
  rfl

@[simp, grind =]
lemma predictULBatch_apply (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H_past : Fin B → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ) (b : Fin B) (p : Fin P) :
    M.predictULBatch act eps H_past b p = (csiToRealEquiv nBS nUE).symm
      (M.forwardReal act eps (fun b' l' ↦ csiToRealEquiv nBS nUE (H_past b' l')) b p) := by
  rfl

/-- Vectorizing the output of `predictULBatch` recovers `forwardReal` on the vectorized input. -/
theorem csiToRealEquiv_predictULBatch (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H_past : Fin B → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ) (b : Fin B) (p : Fin P) :
    csiToRealEquiv nBS nUE (M.predictULBatch act eps H_past b p) =
      M.forwardReal act eps (fun b' l' ↦ csiToRealEquiv nBS nUE (H_past b' l')) b p := by
  rw [predictULBatch_apply, LinearEquiv.apply_symm_apply]

/-- End-to-end complex MIMO-OFDM reciprocal downlink predictor `predictDLBatch` mapping batched
past uplink CSI histories to predicted future downlink CSI matrices
$\hat{\mathbf{H}}_{\mathrm{DL}}(t_0 + p) = (\hat{\mathbf{H}}_{\mathrm{UL}}(t_0 + p))^T$. -/
noncomputable def predictDLBatch (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H_past : Fin B → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ) :
    Fin B → Fin P → Matrix (Fin nUE) (Fin nBS) ℂ :=
  fun b ↦ predictDLSeq (M.predictULBatch act eps H_past b)

lemma predictDLBatch_def (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H_past : Fin B → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ) :
    M.predictDLBatch act eps H_past =
      fun b ↦ predictDLSeq (M.predictULBatch act eps H_past b) := by
  rfl

@[simp, grind =]
lemma predictDLBatch_apply (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H_past : Fin B → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ) (b : Fin B) (p : Fin P) :
    M.predictDLBatch act eps H_past b p = downlinkCSI (M.predictULBatch act eps H_past b p) := by
  rw [predictDLBatch_def]
  dsimp only
  rw [predictDLSeq_apply]

/-- Positive real scaling equivariance of `predictULBatch` on nonempty MIMO-OFDM dimensions. -/
theorem predictULBatch_smul_pos (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (hB : 0 < B) (hL : 0 < L) (hnBS : 0 < nBS) (hnUE : 0 < nUE)
    {a : ℝ} (ha : 0 < a) (H_past : Fin B → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ) :
    M.predictULBatch act eps (a • H_past) = a • M.predictULBatch act eps H_past := by
  have hN : 0 < csiRealDim nBS nUE := by
    change 0 < 2 * (nBS * nUE)
    exact mul_pos (by decide) (mul_pos hnBS hnUE)
  have hmap :
      (fun b' l' ↦ csiToRealEquiv nBS nUE ((a • H_past) b' l')) =
        a • (fun b' l' ↦ csiToRealEquiv nBS nUE (H_past b' l')) := by
    ext b' l' i
    change csiToRealEquiv nBS nUE (a • H_past b' l') i = _
    rw [(csiToRealEquiv nBS nUE).map_smul]
    rfl
  ext b p r c
  rw [predictULBatch_apply, hmap, M.forwardReal_smul_pos act eps hB hL hN ha]
  change ((csiToRealEquiv nBS nUE).symm
      (a • M.forwardReal act eps (fun b' l' ↦ csiToRealEquiv nBS nUE (H_past b' l')) b p)) r c = _
  rw [(csiToRealEquiv nBS nUE).symm.map_smul]
  rfl

/-- Positive real scaling equivariance of `predictDLBatch` on nonempty MIMO-OFDM dimensions. -/
theorem predictDLBatch_smul_pos (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (hB : 0 < B) (hL : 0 < L) (hnBS : 0 < nBS) (hnUE : 0 < nUE)
    {a : ℝ} (ha : 0 < a) (H_past : Fin B → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ) :
    M.predictDLBatch act eps (a • H_past) = a • M.predictDLBatch act eps H_past := by
  ext b p j i
  simp only [Pi.smul_apply, Matrix.smul_apply, predictDLBatch_apply,
    M.predictULBatch_smul_pos act eps hB hL hnBS hnUE ha H_past, downlinkCSI_apply]

/-- Subcarrier-merged multi-carrier uplink predictor merging `(B₀, K)` into the batch dimension
`B₀ * K` via `mergeSubcarrierBatchEquiv` before running `M.forwardReal` in parallel across
orthogonal OFDM subcarriers, then unmerging back to `(B₀, K, P)` complex CSI matrices. -/
noncomputable def predictULSubcarriers (act : ℝ → ℝ) (eps : ℝ) {B₀ K : ℕ}
    (H_past : Fin B₀ → Fin K → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ) :
    Fin B₀ → Fin K → Fin P → Matrix (Fin nBS) (Fin nUE) ℂ :=
  let H_real : Fin B₀ → Fin K → Fin L → Fin (csiRealDim nBS nUE) → ℝ :=
    fun b k l ↦ csiToRealEquiv nBS nUE (H_past b k l)
  let H_merged := mergeSubcarrierBatchEquiv B₀ K L (csiRealDim nBS nUE) H_real
  let H_pred := (mergeSubcarrierBatchEquiv B₀ K P (csiRealDim nBS nUE)).symm
    (M.forwardReal act eps H_merged)
  fun b k p ↦ (csiToRealEquiv nBS nUE).symm (H_pred b k p)

lemma predictULSubcarriers_def (act : ℝ → ℝ) (eps : ℝ) {B₀ K : ℕ}
    (H_past : Fin B₀ → Fin K → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ) :
    M.predictULSubcarriers act eps H_past =
      fun b k p ↦ (csiToRealEquiv nBS nUE).symm
        (((mergeSubcarrierBatchEquiv B₀ K P (csiRealDim nBS nUE)).symm
          (M.forwardReal act eps (mergeSubcarrierBatchEquiv B₀ K L (csiRealDim nBS nUE)
            fun b' k' l' ↦ csiToRealEquiv nBS nUE (H_past b' k' l')))) b k p) := by
  rfl

/-- Merging subcarriers of the vectorized `predictULSubcarriers` output matches `M.forwardReal`
applied to the subcarrier-merged input tensor. -/
theorem mergeSubcarrierBatchEquiv_predictULSubcarriers (act : ℝ → ℝ) (eps : ℝ) {B₀ K : ℕ}
    (H_past : Fin B₀ → Fin K → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ) :
    mergeSubcarrierBatchEquiv B₀ K P (csiRealDim nBS nUE)
        (fun b k p ↦ csiToRealEquiv nBS nUE (M.predictULSubcarriers act eps H_past b k p)) =
      M.forwardReal act eps (mergeSubcarrierBatchEquiv B₀ K L (csiRealDim nBS nUE)
        (fun b k l ↦ csiToRealEquiv nBS nUE (H_past b k l))) := by
  have hreal :
      (fun b k p ↦ csiToRealEquiv nBS nUE (M.predictULSubcarriers act eps H_past b k p)) =
        (mergeSubcarrierBatchEquiv B₀ K P (csiRealDim nBS nUE)).symm
          (M.forwardReal act eps (mergeSubcarrierBatchEquiv B₀ K L (csiRealDim nBS nUE)
            fun b' k' l' ↦ csiToRealEquiv nBS nUE (H_past b' k' l'))) := by
    ext b k p i
    rw [predictULSubcarriers_def]
    dsimp only
    rw [LinearEquiv.apply_symm_apply]
  rw [hreal, LinearEquiv.apply_symm_apply]

end ComplexPredictors

end SCALLMFramework

/-! ### NMSE Loss, Complex/Reciprocal Equivalence, Step-Wise Convex Decomposition, and dB Metric -/

section NMSEAndDB

/-- Squared Frobenius / Euclidean energy
$\|\mathbf{H}\|_F^2 = \sum_{b, p, i} \mathbf{H}[b, p, i]^2$ of a 3-D real tensor. -/
noncomputable def tensorEnergySq {B P N : ℕ} (H : Fin B → Fin P → Fin N → ℝ) : ℝ :=
  ∑ b : Fin B, ∑ p : Fin P, ∑ i : Fin N, (H b p i) ^ 2

lemma tensorEnergySq_def {B P N : ℕ} (H : Fin B → Fin P → Fin N → ℝ) :
    tensorEnergySq H = ∑ b : Fin B, ∑ p : Fin P, ∑ i : Fin N, (H b p i) ^ 2 := by
  rfl

@[simp, grind =]
lemma tensorEnergySq_zero {B P N : ℕ} :
    tensorEnergySq (0 : Fin B → Fin P → Fin N → ℝ) = 0 := by
  simp [tensorEnergySq_def]

@[simp, grind =]
lemma tensorEnergySq_neg {B P N : ℕ} (H : Fin B → Fin P → Fin N → ℝ) :
    tensorEnergySq (-H) = tensorEnergySq H := by
  simp [tensorEnergySq_def]

lemma tensorEnergySq_smul {B P N : ℕ} (c : ℝ) (H : Fin B → Fin P → Fin N → ℝ) :
    tensorEnergySq (c • H) = c ^ 2 * tensorEnergySq H := by
  simp only [tensorEnergySq_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

theorem tensorEnergySq_nonneg {B P N : ℕ} (H : Fin B → Fin P → Fin N → ℝ) :
    0 ≤ tensorEnergySq H :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem tensorEnergySq_eq_zero_iff {B P N : ℕ} (H : Fin B → Fin P → Fin N → ℝ) :
    tensorEnergySq H = 0 ↔ H = 0 := by
  rw [tensorEnergySq_def]
  constructor
  · intro h0
    have hb : ∀ b ∈ (Finset.univ : Finset (Fin B)),
        ∑ p : Fin P, ∑ i : Fin N, (H b p i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h0
    ext b p i
    have hp : ∀ p' ∈ (Finset.univ : Finset (Fin P)), ∑ i' : Fin N, (H b p' i') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp (hb b (Finset.mem_univ b))
    have hi : ∀ i' ∈ (Finset.univ : Finset (Fin N)), (H b p i') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (hp p (Finset.mem_univ p))
    exact sq_eq_zero_iff.mp (hi i (Finset.mem_univ i))
  · intro h0
    subst h0
    simp

theorem tensorEnergySq_pos_iff {B P N : ℕ} (H : Fin B → Fin P → Fin N → ℝ) :
    0 < tensorEnergySq H ↔ H ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp [tensorEnergySq_nonneg, tensorEnergySq_eq_zero_iff]

/-- Real-valued Normalized Mean Squared Error (NMSE) loss
$\|\mathbf{H}_{\mathrm{pred}} - \mathbf{H}_{\mathrm{true}}\|_F^2 /
\|\mathbf{H}_{\mathrm{true}}\|_F^2$ (`0` when `H_true = 0`). -/
noncomputable def nmseReal {B P N : ℕ} (H_pred H_true : Fin B → Fin P → Fin N → ℝ) : ℝ :=
  tensorEnergySq (H_pred - H_true) / tensorEnergySq H_true

lemma nmseReal_def {B P N : ℕ} (H_pred H_true : Fin B → Fin P → Fin N → ℝ) :
    nmseReal H_pred H_true = tensorEnergySq (H_pred - H_true) / tensorEnergySq H_true := by
  rfl

theorem nmseReal_nonneg {B P N : ℕ} (H_pred H_true : Fin B → Fin P → Fin N → ℝ) :
    0 ≤ nmseReal H_pred H_true :=
  div_nonneg (tensorEnergySq_nonneg _) (tensorEnergySq_nonneg _)

@[simp, grind =]
theorem nmseReal_self {B P N : ℕ} (H : Fin B → Fin P → Fin N → ℝ) :
    nmseReal H H = 0 := by
  rw [nmseReal_def, sub_self, tensorEnergySq_zero, zero_div]

theorem nmseReal_eq_zero_iff {B P N : ℕ} (H_pred : Fin B → Fin P → Fin N → ℝ)
    {H_true : Fin B → Fin P → Fin N → ℝ} (htrue : H_true ≠ 0) :
    nmseReal H_pred H_true = 0 ↔ H_pred = H_true := by
  have hpos : tensorEnergySq H_true ≠ 0 := ((tensorEnergySq_pos_iff H_true).mpr htrue).ne'
  rw [nmseReal_def, div_eq_zero_iff, or_iff_left hpos, tensorEnergySq_eq_zero_iff, sub_eq_zero]

theorem nmseReal_smul {B P N : ℕ} {c : ℝ} (hc : c ≠ 0)
    (H_pred H_true : Fin B → Fin P → Fin N → ℝ) :
    nmseReal (c • H_pred) (c • H_true) = nmseReal H_pred H_true := by
  rw [nmseReal_def, ← smul_sub, tensorEnergySq_smul, tensorEnergySq_smul,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc), ← nmseReal_def]

/-- End-to-end channel power invariance of SCA-LLM NMSE: scaling both the historical input
tensor `H` and the ground-truth future tensor `H_true` by any positive factor `a > 0` leaves the
real NMSE invariant (`0 < B`, `0 < L`, `0 < N`). -/
theorem SCALLMFramework.nmseReal_smul_pos
    {N N_hs E_c L n chPerGroup H_dct W_dct L_red h E_g d_k d_v d_ff N_hs' N_hs'' P B : ℕ}
    (M : SCALLMFramework N N_hs E_c L n chPerGroup H_dct W_dct L_red h E_g d_k d_v d_ff N_hs'
      N_hs'' P)
    (act : ℝ → ℝ) (eps : ℝ) (hB : 0 < B) (hL : 0 < L) (hN : 0 < N)
    {a : ℝ} (ha : 0 < a)
    (H : Fin B → Fin L → Fin N → ℝ) (H_true : Fin B → Fin P → Fin N → ℝ) :
    nmseReal (M.forwardReal act eps (a • H)) (a • H_true) =
      nmseReal (M.forwardReal act eps H) H_true := by
  rw [M.forwardReal_smul_pos act eps hB hL hN ha H, nmseReal_smul ha.ne']

/-- Complex-valued MIMO-OFDM NMSE across batched prediction horizons
$\sum_{b,p} \|\hat{\mathbf{H}}[b,p] - \mathbf{H}[b,p]\|_F^2 /
\sum_{b,p} \|\mathbf{H}[b,p]\|_F^2$. -/
noncomputable def nmseComplexUL {B P m n : ℕ}
    (H_pred H_true : Fin B → Fin P → Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  (∑ b : Fin B, ∑ p : Fin P, ‖H_pred b p - H_true b p‖ ^ 2) /
    (∑ b : Fin B, ∑ p : Fin P, ‖H_true b p‖ ^ 2)

lemma nmseComplexUL_def {B P m n : ℕ}
    (H_pred H_true : Fin B → Fin P → Matrix (Fin m) (Fin n) ℂ) :
    nmseComplexUL H_pred H_true =
      (∑ b : Fin B, ∑ p : Fin P, ‖H_pred b p - H_true b p‖ ^ 2) /
        (∑ b : Fin B, ∑ p : Fin P, ‖H_true b p‖ ^ 2) := by
  rfl

theorem nmseComplexUL_nonneg {B P m n : ℕ}
    (H_pred H_true : Fin B → Fin P → Matrix (Fin m) (Fin n) ℂ) :
    0 ≤ nmseComplexUL H_pred H_true :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =]
theorem nmseComplexUL_self {B P m n : ℕ}
    (H : Fin B → Fin P → Matrix (Fin m) (Fin n) ℂ) :
    nmseComplexUL H H = 0 := by
  simp [nmseComplexUL_def]

theorem nmseComplexUL_eq_zero_iff {B P m n : ℕ}
    (H_pred : Fin B → Fin P → Matrix (Fin m) (Fin n) ℂ)
    {H_true : Fin B → Fin P → Matrix (Fin m) (Fin n) ℂ} (htrue : H_true ≠ 0) :
    nmseComplexUL H_pred H_true = 0 ↔ H_pred = H_true := by
  have hden_ne : (∑ b : Fin B, ∑ p : Fin P, ‖H_true b p‖ ^ 2) ≠ 0 := by
    intro h0
    apply htrue
    have hb := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h0
    ext b p r c
    have hp := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hb b (Finset.mem_univ b))
    have hnorm0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hp p (Finset.mem_univ p)))
    simp [hnorm0]
  rw [nmseComplexUL_def, div_eq_zero_iff, or_iff_left hden_ne]
  constructor
  · intro h0
    have hb := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h0
    ext b p r c
    have hp := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hb b (Finset.mem_univ b))
    have hdiff := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hp p (Finset.mem_univ p))))
    exact congrArg (fun M : Matrix (Fin m) (Fin n) ℂ ↦ M r c) hdiff
  · intro heq
    subst heq
    simp

/-- Exact equivalence between real vectorized NMSE under `csiToRealEquiv nBS nUE` and complex
MIMO-OFDM NMSE. -/
theorem nmseReal_csiToRealEquiv {B P nBS nUE : ℕ}
    (H_pred H_true : Fin B → Fin P → Matrix (Fin nBS) (Fin nUE) ℂ) :
    nmseReal (fun b p ↦ csiToRealEquiv nBS nUE (H_pred b p))
        (fun b p ↦ csiToRealEquiv nBS nUE (H_true b p)) =
      nmseComplexUL H_pred H_true := by
  rw [nmseReal_def, nmseComplexUL_def, tensorEnergySq_def, tensorEnergySq_def]
  congr 1
  · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    exact sum_sq_csiToRealEquiv_sub nBS nUE (H_pred b p) (H_true b p)
  · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    exact sum_sq_csiToRealEquiv nBS nUE (H_true b p)

/-- TDD channel reciprocity preserves NMSE identically between uplink prediction and reciprocal
downlink prediction. -/
theorem nmseComplexUL_predictDLSeq {B P nBS nUE : ℕ}
    (H_pred H_true : Fin B → Fin P → Matrix (Fin nBS) (Fin nUE) ℂ) :
    nmseComplexUL (fun b ↦ predictDLSeq (H_pred b)) (fun b ↦ predictDLSeq (H_true b)) =
      nmseComplexUL H_pred H_true := by
  rw [nmseComplexUL_def, nmseComplexUL_def]
  congr 1
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact sum_frobenius_norm_sq_predictDLSeq_sub (H_pred b) (H_true b)
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact sum_frobenius_norm_sq_predictDLSeq (H_true b)

/-- End-to-end equivalence between complex uplink prediction NMSE of `M.predictULBatch` and
real-tensor NMSE of `M.forwardReal`. -/
theorem SCALLMFramework.nmseComplexUL_predictULBatch_eq_nmseReal
    {nBS nUE N_hs E_c L n chPerGroup H_dct W_dct L_red h E_g d_k d_v d_ff N_hs' N_hs'' P B : ℕ}
    (M : SCALLMFramework (csiRealDim nBS nUE) N_hs E_c L n chPerGroup H_dct W_dct L_red
      h E_g d_k d_v d_ff N_hs' N_hs'' P)
    (act : ℝ → ℝ) (eps : ℝ)
    (H_past : Fin B → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ)
    (H_true : Fin B → Fin P → Matrix (Fin nBS) (Fin nUE) ℂ) :
    nmseComplexUL (M.predictULBatch act eps H_past) H_true =
      nmseReal (M.forwardReal act eps (fun b l ↦ csiToRealEquiv nBS nUE (H_past b l)))
        (fun b p ↦ csiToRealEquiv nBS nUE (H_true b p)) := by
  rw [← nmseReal_csiToRealEquiv]
  congr 1
  ext b p i
  rw [M.csiToRealEquiv_predictULBatch act eps H_past b p]

/-- End-to-end equivalence between reciprocal downlink prediction NMSE of `M.predictDLBatch` and
uplink prediction NMSE of `M.predictULBatch`. -/
theorem SCALLMFramework.nmseComplexUL_predictDLBatch_eq_predictULBatch
    {nBS nUE N_hs E_c L n chPerGroup H_dct W_dct L_red h E_g d_k d_v d_ff N_hs' N_hs'' P B : ℕ}
    (M : SCALLMFramework (csiRealDim nBS nUE) N_hs E_c L n chPerGroup H_dct W_dct L_red
      h E_g d_k d_v d_ff N_hs' N_hs'' P)
    (act : ℝ → ℝ) (eps : ℝ)
    (H_past : Fin B → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ)
    (H_true : Fin B → Fin P → Matrix (Fin nBS) (Fin nUE) ℂ) :
    nmseComplexUL (M.predictDLBatch act eps H_past) (fun b ↦ predictDLSeq (H_true b)) =
      nmseComplexUL (M.predictULBatch act eps H_past) H_true := by
  have hdl : M.predictDLBatch act eps H_past =
      fun b ↦ predictDLSeq (M.predictULBatch act eps H_past b) :=
    rfl
  rw [hdl, nmseComplexUL_predictDLSeq]

/-- Three-way end-to-end NMSE equivalence equating reciprocal downlink complex NMSE of
`M.predictDLBatch` directly with real-valued NMSE of `M.forwardReal`. -/
theorem SCALLMFramework.nmseComplexUL_predictDLBatch_eq_nmseReal
    {nBS nUE N_hs E_c L n chPerGroup H_dct W_dct L_red h E_g d_k d_v d_ff N_hs' N_hs'' P B : ℕ}
    (M : SCALLMFramework (csiRealDim nBS nUE) N_hs E_c L n chPerGroup H_dct W_dct L_red
      h E_g d_k d_v d_ff N_hs' N_hs'' P)
    (act : ℝ → ℝ) (eps : ℝ)
    (H_past : Fin B → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ)
    (H_true : Fin B → Fin P → Matrix (Fin nBS) (Fin nUE) ℂ) :
    nmseComplexUL (M.predictDLBatch act eps H_past) (fun b ↦ predictDLSeq (H_true b)) =
      nmseReal (M.forwardReal act eps (fun b l ↦ csiToRealEquiv nBS nUE (H_past b l)))
        (fun b p ↦ csiToRealEquiv nBS nUE (H_true b p)) :=
  (M.nmseComplexUL_predictDLBatch_eq_predictULBatch act eps H_past H_true).trans
    (M.nmseComplexUL_predictULBatch_eq_nmseReal act eps H_past H_true)

/-- Merging subcarriers into the batch dimension via `mergeSubcarrierBatchEquiv` preserves real
NMSE identically. -/
theorem nmseReal_mergeSubcarrierBatchEquiv {B₀ K P N : ℕ}
    (H_pred H_true : Fin B₀ → Fin K → Fin P → Fin N → ℝ) :
    nmseReal (mergeSubcarrierBatchEquiv B₀ K P N H_pred)
        (mergeSubcarrierBatchEquiv B₀ K P N H_true) =
      (∑ b : Fin B₀, ∑ k : Fin K, ∑ p : Fin P, ∑ i : Fin N,
          (H_pred b k p i - H_true b k p i) ^ 2) /
        (∑ b : Fin B₀, ∑ k : Fin K, ∑ p : Fin P, ∑ i : Fin N, (H_true b k p i) ^ 2) := by
  rw [nmseReal_def, tensorEnergySq_def, tensorEnergySq_def, ← map_sub]
  rw [sum_sq_mergeSubcarrierBatchEquiv B₀ K P N (H_pred - H_true),
    sum_sq_mergeSubcarrierBatchEquiv B₀ K P N H_true]
  rfl

/-- For single-item batch `B₀ = 1` over `K` OFDM subcarriers, complex uplink NMSE of
`M.predictULSubcarriers act eps H_past 0` equals the real NMSE of `M.forwardReal act eps` on
the subcarrier-merged real input tensor. -/
theorem SCALLMFramework.nmseComplexUL_predictULSubcarriers_eq_nmseReal
    {nBS nUE N_hs E_c L n chPerGroup H_dct W_dct L_red h E_g d_k d_v d_ff N_hs' N_hs'' P K : ℕ}
    (M : SCALLMFramework (csiRealDim nBS nUE) N_hs E_c L n chPerGroup H_dct W_dct L_red
      h E_g d_k d_v d_ff N_hs' N_hs'' P)
    (act : ℝ → ℝ) (eps : ℝ)
    (H_past : Fin 1 → Fin K → Fin L → Matrix (Fin nBS) (Fin nUE) ℂ)
    (H_true : Fin 1 → Fin K → Fin P → Matrix (Fin nBS) (Fin nUE) ℂ) :
    nmseComplexUL (M.predictULSubcarriers act eps H_past 0) (H_true 0) =
      nmseReal
        (M.forwardReal act eps (mergeSubcarrierBatchEquiv 1 K L (csiRealDim nBS nUE)
          (fun b k l ↦ csiToRealEquiv nBS nUE (H_past b k l))))
        (mergeSubcarrierBatchEquiv 1 K P (csiRealDim nBS nUE)
          (fun b k p ↦ csiToRealEquiv nBS nUE (H_true b k p))) := by
  rw [← M.mergeSubcarrierBatchEquiv_predictULSubcarriers act eps H_past,
    nmseReal_mergeSubcarrierBatchEquiv]
  simp only [Fin.sum_univ_one]
  rw [← nmseReal_csiToRealEquiv, nmseReal_def, tensorEnergySq_def, tensorEnergySq_def]
  rfl

/-- Squared Frobenius energy at prediction step `p : Fin P`. -/
noncomputable def stepEnergySq {B P N : ℕ} (H : Fin B → Fin P → Fin N → ℝ) (p : Fin P) : ℝ :=
  ∑ b : Fin B, ∑ i : Fin N, (H b p i) ^ 2

lemma stepEnergySq_def {B P N : ℕ} (H : Fin B → Fin P → Fin N → ℝ) (p : Fin P) :
    stepEnergySq H p = ∑ b : Fin B, ∑ i : Fin N, (H b p i) ^ 2 := by
  rfl

@[simp, grind =]
lemma stepEnergySq_zero {B P N : ℕ} (p : Fin P) :
    stepEnergySq (0 : Fin B → Fin P → Fin N → ℝ) p = 0 := by
  simp [stepEnergySq_def]

theorem stepEnergySq_nonneg {B P N : ℕ} (H : Fin B → Fin P → Fin N → ℝ) (p : Fin P) :
    0 ≤ stepEnergySq H p :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem stepEnergySq_smul {B P N : ℕ} (c : ℝ) (H : Fin B → Fin P → Fin N → ℝ) (p : Fin P) :
    stepEnergySq (c • H) p = c ^ 2 * stepEnergySq H p := by
  simp only [stepEnergySq_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- Total tensor energy equals the sum of per-step energies across the prediction horizon `Fin P`.
-/
theorem tensorEnergySq_eq_sum_stepEnergySq {B P N : ℕ} (H : Fin B → Fin P → Fin N → ℝ) :
    tensorEnergySq H = ∑ p : Fin P, stepEnergySq H p := by
  rw [tensorEnergySq_def, Finset.sum_comm]
  rfl

/-- Per-step NMSE at horizon step `p : Fin P`. -/
noncomputable def nmseStep {B P N : ℕ} (H_pred H_true : Fin B → Fin P → Fin N → ℝ)
    (p : Fin P) : ℝ :=
  stepEnergySq (H_pred - H_true) p / stepEnergySq H_true p

lemma nmseStep_def {B P N : ℕ} (H_pred H_true : Fin B → Fin P → Fin N → ℝ) (p : Fin P) :
    nmseStep H_pred H_true p = stepEnergySq (H_pred - H_true) p / stepEnergySq H_true p := by
  rfl

theorem nmseStep_nonneg {B P N : ℕ} (H_pred H_true : Fin B → Fin P → Fin N → ℝ) (p : Fin P) :
    0 ≤ nmseStep H_pred H_true p :=
  div_nonneg (stepEnergySq_nonneg _ p) (stepEnergySq_nonneg _ p)

@[simp, grind =]
theorem nmseStep_self {B P N : ℕ} (H : Fin B → Fin P → Fin N → ℝ) (p : Fin P) :
    nmseStep H H p = 0 := by
  rw [nmseStep_def, sub_self, stepEnergySq_zero, zero_div]

theorem nmseStep_smul {B P N : ℕ} {c : ℝ} (hc : c ≠ 0)
    (H_pred H_true : Fin B → Fin P → Fin N → ℝ) (p : Fin P) :
    nmseStep (c • H_pred) (c • H_true) p = nmseStep H_pred H_true p := by
  rw [nmseStep_def, ← smul_sub, stepEnergySq_smul, stepEnergySq_smul,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc), ← nmseStep_def]

/-- Power-weighted convex combination identity: when every future step has strictly positive true
energy, the overall NMSE equals the energy-weighted combination of step-wise NMSEs. -/
theorem nmseReal_eq_sum_stepEnergySq_mul_nmseStep {B P N : ℕ}
    (H_pred H_true : Fin B → Fin P → Fin N → ℝ)
    (hstep : ∀ p : Fin P, 0 < stepEnergySq H_true p) :
    nmseReal H_pred H_true =
      ∑ p : Fin P, (stepEnergySq H_true p / tensorEnergySq H_true) * nmseStep H_pred H_true p := by
  rw [nmseReal_def, tensorEnergySq_eq_sum_stepEnergySq (H_pred - H_true), Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hne : stepEnergySq H_true p ≠ 0 := (hstep p).ne'
  rw [nmseStep_def]
  field_simp [hne]

/-- On any nonempty prediction horizon with positive per-step energies, the convex weights
`stepEnergySq H_true p / tensorEnergySq H_true` sum to `1`. -/
theorem sum_stepEnergySq_div_tensorEnergySq {B P N : ℕ} (hP : 0 < P)
    (H_true : Fin B → Fin P → Fin N → ℝ) (hstep : ∀ p : Fin P, 0 < stepEnergySq H_true p) :
    ∑ p : Fin P, (stepEnergySq H_true p / tensorEnergySq H_true) = 1 := by
  have hp0 : 0 < stepEnergySq H_true (⟨0, hP⟩ : Fin P) := hstep ⟨0, hP⟩
  have htot_pos : 0 < tensorEnergySq H_true := by
    rw [tensorEnergySq_eq_sum_stepEnergySq]
    exact lt_of_lt_of_le hp0 (Finset.single_le_sum (fun p _ ↦ (hstep p).le)
      (Finset.mem_univ (⟨0, hP⟩ : Fin P)))
  rw [← Finset.sum_div, ← tensorEnergySq_eq_sum_stepEnergySq, div_self htot_pos.ne']

/-- Equal-step-power corollary: if every prediction step carries equal positive signal power `E`,
the overall NMSE equals the arithmetic mean of the per-step NMSEs. -/
theorem nmseReal_eq_avg_nmseStep_of_const_energy {B P N : ℕ} (hP : 0 < P)
    {E : ℝ} (hE : 0 < E) (H_pred H_true : Fin B → Fin P → Fin N → ℝ)
    (hconst : ∀ p : Fin P, stepEnergySq H_true p = E) :
    nmseReal H_pred H_true = (∑ p : Fin P, nmseStep H_pred H_true p) / (P : ℝ) := by
  have hstep : ∀ p : Fin P, 0 < stepEnergySq H_true p := fun p ↦ (hconst p).symm ▸ hE
  have htot : tensorEnergySq H_true = (P : ℝ) * E := by
    rw [tensorEnergySq_eq_sum_stepEnergySq]
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [nmseReal_eq_sum_stepEnergySq_mul_nmseStep H_pred H_true hstep, htot]
  have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hEne : E ≠ 0 := hE.ne'
  have hwt : ∀ p : Fin P, stepEnergySq H_true p / ((P : ℝ) * E) = ((P : ℝ))⁻¹ := fun p ↦ by
    rw [hconst p]
    field_simp [hPne, hEne]
  simp_rw [hwt, ← Finset.mul_sum, inv_mul_eq_div]

/-- Step-wise NMSE sandwich bound: if all per-step NMSEs lie in `[m, U]` on a nonempty horizon with
positive step energies, then the overall NMSE also lies in `[m, U]`. -/
theorem nmseReal_mem_Icc_of_nmseStep_mem_Icc {B P N : ℕ} (hP : 0 < P)
    (H_pred H_true : Fin B → Fin P → Fin N → ℝ)
    (hstep : ∀ p : Fin P, 0 < stepEnergySq H_true p)
    {m U : ℝ} (hbounds : ∀ p : Fin P, m ≤ nmseStep H_pred H_true p ∧ nmseStep H_pred H_true p ≤ U) :
    m ≤ nmseReal H_pred H_true ∧ nmseReal H_pred H_true ≤ U := by
  have htot : 0 ≤ tensorEnergySq H_true := tensorEnergySq_nonneg H_true
  have hw_nonneg : ∀ p : Fin P, 0 ≤ stepEnergySq H_true p / tensorEnergySq H_true := fun p ↦
    div_nonneg (hstep p).le htot
  have hsum_w := sum_stepEnergySq_div_tensorEnergySq hP H_true hstep
  rw [nmseReal_eq_sum_stepEnergySq_mul_nmseStep H_pred H_true hstep]
  constructor
  · calc
      m = ∑ p : Fin P, (stepEnergySq H_true p / tensorEnergySq H_true) * m := by
          rw [← Finset.sum_mul, hsum_w, one_mul]
      _ ≤ ∑ p : Fin P, (stepEnergySq H_true p / tensorEnergySq H_true) * nmseStep H_pred H_true p :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hbounds p).1 (hw_nonneg p)
  · calc
      ∑ p : Fin P, (stepEnergySq H_true p / tensorEnergySq H_true) * nmseStep H_pred H_true p
        ≤ ∑ p : Fin P, (stepEnergySq H_true p / tensorEnergySq H_true) * U :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hbounds p).2 (hw_nonneg p)
      _ = U := by rw [← Finset.sum_mul, hsum_w, one_mul]

/-- Decibel NMSE transformation $10 \log_{10}(x) = 10 \cdot \ln(x) / \ln(10)$ (valid for `0 < x`).
-/
noncomputable def nmseDB (x : ℝ) : ℝ :=
  10 * (Real.log x / Real.log 10)

lemma nmseDB_def (x : ℝ) : nmseDB x = 10 * (Real.log x / Real.log 10) := by
  rfl

private lemma log_ten_pos : 0 < Real.log (10 : ℝ) :=
  Real.log_pos (by norm_num)

@[simp, grind =]
theorem nmseDB_one : nmseDB 1 = 0 := by
  simp [nmseDB_def]

theorem nmseDB_strictMono {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    nmseDB x < nmseDB y := by
  rw [nmseDB_def, nmseDB_def]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_ten_pos)
    (by norm_num)

theorem nmseDB_lt_zero_iff {x : ℝ} (hx : 0 < x) :
    nmseDB x < 0 ↔ x < 1 := by
  rw [nmseDB_def, mul_neg_iff, div_neg_iff]
  have h10 : ¬ Real.log 10 < 0 := not_lt.mpr log_ten_pos.le
  simp [Real.log_neg_iff hx, log_ten_pos, h10]

theorem nmseDB_le_zero_iff {x : ℝ} (hx : 0 < x) :
    nmseDB x ≤ 0 ↔ x ≤ 1 := by
  rw [nmseDB_def, ← Real.log_nonpos_iff hx.le]
  have h10 : 0 < Real.log 10 := log_ten_pos
  constructor <;> intro h
  · have hdiv : Real.log x / Real.log 10 ≤ 0 := by linarith
    exact (div_nonpos_iff.mp hdiv).elim (fun h' ↦ absurd h'.2 (not_le.mpr h10)) (fun h' ↦ h'.1)
  · exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg h h10.le)

theorem nmseDB_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    nmseDB (x / y) = nmseDB x - nmseDB y := by
  rw [nmseDB_def, nmseDB_def, nmseDB_def, Real.log_div hx.ne' hy.ne']
  ring

theorem nmseDB_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    nmseDB (x * y) = nmseDB x + nmseDB y := by
  rw [nmseDB_def, nmseDB_def, nmseDB_def, Real.log_mul hx.ne' hy.ne']
  ring

theorem nmseDB_ten_zpow (k : ℤ) : nmseDB ((10 : ℝ) ^ k) = 10 * (k : ℝ) := by
  rw [nmseDB_def, Real.log_zpow, mul_div_cancel_right₀ _ log_ten_pos.ne']

end NMSEAndDB

/-! ### Section V-E Ablation Models and Experimental Parameter Budget -/

section Ablations

/-- Ablation variant `w/o GPT-2` removing the pre-trained GPT-2 backbone and LLM embedding
projection, passing flattened `N * E_c` adapter features directly into the output head. -/
@[ext]
structure AdapterOnlyPredictor
    (N N_hs E_c L n chPerGroup H_dct W_dct L_red N_hs' N_hs'' P : ℕ) where
  /-- Pointwise CSI embedding layer lifting `N`-D real vectors to `(N, E_c)` feature maps. -/
  csiEmb : CSIEmbeddingLayer N N_hs E_c
  /-- Spectral Channel Adaptation (SCA) module. -/
  sca : SCAModule L n chPerGroup H_dct W_dct L_red
  /-- Output head operating directly on flattened `(N * E_c)` adapter features. -/
  head : OutputHead (N * E_c) N_hs' N L N_hs'' P

namespace AdapterOnlyPredictor

variable {N N_hs E_c L n chPerGroup H_dct W_dct L_red N_hs' N_hs'' P : ℕ}
  (A : AdapterOnlyPredictor N N_hs E_c L n chPerGroup H_dct W_dct L_red N_hs' N_hs'' P)

/-- Normalized-domain forward pass of `AdapterOnlyPredictor` (`w/o GPT-2`). -/
noncomputable def forwardNormalized {B : ℕ}
    (H_norm : Fin B → Fin L → Fin N → ℝ) : Fin B → Fin P → Fin N → ℝ :=
  A.head.eval (fun b l ↦ flattenFeatureEquiv N E_c (A.sca.eval (A.csiEmb.eval H_norm) b l))

lemma forwardNormalized_def {B : ℕ} (H_norm : Fin B → Fin L → Fin N → ℝ) :
    A.forwardNormalized H_norm =
      A.head.eval (fun b l ↦ flattenFeatureEquiv N E_c (A.sca.eval (A.csiEmb.eval H_norm) b l)) :=
  by rfl

/-- Real-domain forward pass of `AdapterOnlyPredictor` (`w/o GPT-2`) with global normalization and
de-normalization. -/
noncomputable def forwardReal {B : ℕ}
    (H : Fin B → Fin L → Fin N → ℝ) : Fin B → Fin P → Fin N → ℝ :=
  denormalizeTensor (tensorMean H) (tensorStd H) (A.forwardNormalized (normalizeTensor H))

lemma forwardReal_def {B : ℕ} (H : Fin B → Fin L → Fin N → ℝ) :
    A.forwardReal H =
      denormalizeTensor (tensorMean H) (tensorStd H) (A.forwardNormalized (normalizeTensor H)) := by
  rfl

/-- Total trainable scalar parameters in `AdapterOnlyPredictor`. -/
def paramCount : ℕ :=
  A.csiEmb.paramCount + A.sca.trainableParamCount + A.head.paramCount

lemma paramCount_def :
    A.paramCount = A.csiEmb.paramCount + A.sca.trainableParamCount + A.head.paramCount := by
  rfl

/-- Realize `AdapterOnlyPredictor` as an exact special case of `SCALLMFramework` with
`E_g = N * E_c`, identity LLM projection, zero positional embeddings, and empty GPT-2 backbone. -/
def toSCALLMFramework (h d_k d_v d_ff : ℕ) :
    SCALLMFramework N N_hs E_c L n chPerGroup H_dct W_dct L_red h (N * E_c) d_k d_v d_ff
      N_hs' N_hs'' P where
  csiEmb := A.csiEmb
  sca := A.sca
  llmEmb := ⟨⟨1, 0⟩, 0⟩
  backbone := []
  head := A.head

/-- Exact normalized-domain specialization of `AdapterOnlyPredictor` inside `SCALLMFramework`. -/
theorem toSCALLMFramework_forwardNormalized (h d_k d_v d_ff : ℕ) (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H_norm : Fin B → Fin L → Fin N → ℝ) :
    (A.toSCALLMFramework h d_k d_v d_ff).forwardNormalized act eps H_norm =
      A.forwardNormalized H_norm := by
  rw [SCALLMFramework.forwardNormalized_def, forwardNormalized_def]
  change A.head.eval (evalGPT2Stack [] act eps
      ((⟨⟨1, 0⟩, 0⟩ : LLMEmbeddingLayer N E_c L (N * E_c)).eval
        (A.sca.eval (A.csiEmb.eval H_norm)))) =
    A.head.eval (fun b l ↦ flattenFeatureEquiv N E_c (A.sca.eval (A.csiEmb.eval H_norm) b l))
  rw [evalGPT2Stack_nil]
  congr 1
  ext b l g
  rw [LLMEmbeddingLayer.eval_apply, LLMEmbeddingLayer.evalProj_apply]
  change (⟨(1 : Matrix (Fin (N * E_c)) (Fin (N * E_c)) ℝ), 0⟩ :
      NeuralNetwork.AffineLayer (N * E_c) (N * E_c)).eval
      ((reshapeFeatureEquiv N E_c).symm (A.sca.eval (A.csiEmb.eval H_norm) b l)) g +
      (0 : Fin L → Fin (N * E_c) → ℝ) l g = _
  rw [NeuralNetwork.AffineLayer.eval_apply]
  dsimp only
  rw [Matrix.one_mulVec, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, add_zero, add_zero,
    ← flattenFeatureEquiv_def]

/-- Exact real-domain specialization of `AdapterOnlyPredictor` inside `SCALLMFramework`. -/
theorem toSCALLMFramework_forwardReal (h d_k d_v d_ff : ℕ) (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H : Fin B → Fin L → Fin N → ℝ) :
    (A.toSCALLMFramework h d_k d_v d_ff).forwardReal act eps H = A.forwardReal H := by
  rw [SCALLMFramework.forwardReal_def, forwardReal_def,
    A.toSCALLMFramework_forwardNormalized h d_k d_v d_ff act eps (normalizeTensor H)]

/-- Positive affine scale-shift equivariance of `AdapterOnlyPredictor.forwardReal`. -/
theorem forwardReal_affine {B : ℕ} (hB : 0 < B) (hL : 0 < L) (hN : 0 < N)
    {a : ℝ} (ha : 0 < a) (c : ℝ) (H : Fin B → Fin L → Fin N → ℝ) :
    A.forwardReal (fun b l i ↦ a * H b l i + c) = fun b p i ↦ a * A.forwardReal H b p i + c := by
  rw [← A.toSCALLMFramework_forwardReal 1 1 1 1 id 1,
    ← A.toSCALLMFramework_forwardReal 1 1 1 1 id 1 H]
  exact (A.toSCALLMFramework 1 1 1 1).forwardReal_affine id 1 hB hL hN ha c H

/-- Continuity of `AdapterOnlyPredictor.forwardNormalized`. -/
theorem continuous_forwardNormalized {B : ℕ} :
    Continuous (A.forwardNormalized (B := B)) := by
  have hfun : A.forwardNormalized (B := B) =
      (A.toSCALLMFramework 1 1 1 1).forwardNormalized id 1 := by
    ext H_norm b p i
    exact (A.toSCALLMFramework_forwardNormalized 1 1 1 1 id 1 H_norm).symm ▸ rfl
  rw [hfun]
  exact (A.toSCALLMFramework 1 1 1 1).continuous_forwardNormalized continuous_id zero_lt_one

/-- Continuity of `AdapterOnlyPredictor.forwardReal` at non-constant inputs `0 < tensorStd H`. -/
theorem continuousAt_forwardReal {B : ℕ} {H : Fin B → Fin L → Fin N → ℝ}
    (hstd : 0 < tensorStd H) :
    ContinuousAt (A.forwardReal (B := B)) H := by
  have hfun : A.forwardReal (B := B) =
      (A.toSCALLMFramework 1 1 1 1).forwardReal id 1 := by
    ext H' b p i
    exact (A.toSCALLMFramework_forwardReal 1 1 1 1 id 1 H').symm ▸ rfl
  rw [hfun]
  exact (A.toSCALLMFramework 1 1 1 1).continuousAt_forwardReal continuous_id zero_lt_one hstd

end AdapterOnlyPredictor

/-- Ablation variant `GPT-2` (full fine-tuning without the spectral-attentive adapter), feeding
directly projected CSI vectors plus positional embeddings into the GPT-2 backbone and output head.
-/
@[ext]
structure DirectGPT2Predictor (N L h E_g d_k d_v d_ff N_hs' N_hs'' P : ℕ) where
  /-- Direct affine input projection mapping normalized `N`-D CSI vectors into `E_g`. -/
  inputProj : NeuralNetwork.AffineLayer N E_g
  /-- Positional embedding table `Fin L → Fin E_g → ℝ` added prior to GPT-2 blocks. -/
  posEmb : Fin L → Fin E_g → ℝ
  /-- Full-fine-tuned GPT-2 decoder backbone (`N_LLM` layers). -/
  backbone : GPT2Backbone h E_g d_k d_v d_ff
  /-- Output head mapping `(L, E_g) → (P, N)`. -/
  head : OutputHead E_g N_hs' N L N_hs'' P

namespace DirectGPT2Predictor

variable {N L h E_g d_k d_v d_ff N_hs' N_hs'' P : ℕ}
  (D : DirectGPT2Predictor N L h E_g d_k d_v d_ff N_hs' N_hs'' P)

/-- Normalized-domain forward pass of `DirectGPT2Predictor` (`GPT-2` without adapter). -/
noncomputable def forwardNormalized (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H_norm : Fin B → Fin L → Fin N → ℝ) : Fin B → Fin P → Fin N → ℝ :=
  D.head.eval
    (evalGPT2Stack D.backbone act eps (fun b l g ↦ D.inputProj.eval (H_norm b l) g + D.posEmb l g))

lemma forwardNormalized_def (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H_norm : Fin B → Fin L → Fin N → ℝ) :
    D.forwardNormalized act eps H_norm =
      D.head.eval
        (evalGPT2Stack D.backbone act eps
          (fun b l g ↦ D.inputProj.eval (H_norm b l) g + D.posEmb l g)) := by
  rfl

/-- Real-domain forward pass of `DirectGPT2Predictor` (`GPT-2` without adapter) with global
normalization and de-normalization. -/
noncomputable def forwardReal (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H : Fin B → Fin L → Fin N → ℝ) : Fin B → Fin P → Fin N → ℝ :=
  denormalizeTensor (tensorMean H) (tensorStd H)
    (D.forwardNormalized act eps (normalizeTensor H))

lemma forwardReal_def (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (H : Fin B → Fin L → Fin N → ℝ) :
    D.forwardReal act eps H =
      denormalizeTensor (tensorMean H) (tensorStd H)
        (D.forwardNormalized act eps (normalizeTensor H)) := by
  rfl

/-- Total trainable parameters under full fine-tuning (FFT) of `DirectGPT2Predictor`:
`inputProj + posEmb + full GPT-2 backbone + head`. -/
def fullFineTuneParamCount : ℕ :=
  D.inputProj.paramCount + L * E_g + gpt2StackTotalParamCount D.backbone + D.head.paramCount

lemma fullFineTuneParamCount_def :
    D.fullFineTuneParamCount =
      D.inputProj.paramCount + L * E_g + gpt2StackTotalParamCount D.backbone + D.head.paramCount :=
  by rfl

/-- Realize `DirectGPT2Predictor` as an exact specialization of `SCALLMFramework` with `E_c = 1`,
`N_hs = N`, `n = L`, `chPerGroup = 1`, identity `CSIEmbeddingLayer`, and identity `SCAModule`
(`Conv2D3x3Same.idFilter L`, `mscaLayers = []`, `Conv2D3x3Same.idFilter L`). -/
def toSCALLMFramework (H_dct W_dct L_red : ℕ) :
    SCALLMFramework N N 1 L L 1 H_dct W_dct L_red h E_g d_k d_v d_ff N_hs' N_hs'' P where
  csiEmb :=
    { linear1 := ⟨1, 0⟩
      linear2 := NeuralNetwork.AffineLayer.cast rfl (Nat.mul_one N).symm ⟨1, 0⟩ }
  sca :=
    { inputProj := (Conv2D3x3Same.idFilter L).cast rfl (Nat.mul_one L).symm
      mscaLayers := []
      outputProj := (Conv2D3x3Same.idFilter L).cast (Nat.mul_one L).symm rfl }
  llmEmb :=
    { proj := D.inputProj.cast (Nat.mul_one N).symm rfl
      posEmb := D.posEmb }
  backbone := D.backbone
  head := D.head

/-- Exact normalized-domain specialization of `DirectGPT2Predictor` inside `SCALLMFramework`. -/
theorem toSCALLMFramework_forwardNormalized (H_dct W_dct L_red : ℕ) (act : ℝ → ℝ) (eps : ℝ)
    {B : ℕ} (H_norm : Fin B → Fin L → Fin N → ℝ) :
    (D.toSCALLMFramework H_dct W_dct L_red).forwardNormalized act eps H_norm =
      D.forwardNormalized act eps H_norm := by
  rw [SCALLMFramework.forwardNormalized_def, forwardNormalized_def]
  have hid : ∀ x : Fin N → ℝ,
      (⟨(1 : Matrix (Fin N) (Fin N) ℝ), 0⟩ : NeuralNetwork.AffineLayer N N).eval x = x :=
    fun x ↦ by rw [NeuralNetwork.AffineLayer.eval_def, Matrix.one_mulVec, add_zero]
  have hcsi :
      (D.toSCALLMFramework H_dct W_dct L_red).csiEmb.eval H_norm =
        fun b l ↦ reshapeFeatureEquiv N 1 (NeuralNetwork.castVec (Nat.mul_one N) (H_norm b l)) := by
    ext b l
    rw [CSIEmbeddingLayer.eval_apply]
    dsimp only [toSCALLMFramework]
    rw [NeuralNetwork.AffineLayer.eval_cast, NeuralNetwork.castVec_rfl, hid, hid]
  have hsca :
      (D.toSCALLMFramework H_dct W_dct L_red).sca.eval
          ((D.toSCALLMFramework H_dct W_dct L_red).csiEmb.eval H_norm) =
        (D.toSCALLMFramework H_dct W_dct L_red).csiEmb.eval H_norm := by
    rw [SCAModule.eval_def]
    dsimp only [toSCALLMFramework]
    rw [MSCALayer.evalStack_nil, Conv2D3x3Same.cast_eval, Conv2D3x3Same.idFilter_eval]
    ext b l r c
    rw [Conv2D3x3Same.cast_eval, Conv2D3x3Same.idFilter_eval]
    simp
  have hllm :
      (D.toSCALLMFramework H_dct W_dct L_red).llmEmb.eval
          ((D.toSCALLMFramework H_dct W_dct L_red).sca.eval
            ((D.toSCALLMFramework H_dct W_dct L_red).csiEmb.eval H_norm)) =
        fun b l g ↦ D.inputProj.eval (H_norm b l) g + D.posEmb l g := by
    rw [hsca, hcsi]
    ext b l g
    rw [LLMEmbeddingLayer.eval_apply, LLMEmbeddingLayer.evalProj_apply]
    dsimp only [toSCALLMFramework]
    rw [LinearEquiv.symm_apply_apply, NeuralNetwork.AffineLayer.eval_cast]
    simp
  rw [hllm]
  rfl

/-- Exact real-domain specialization of `DirectGPT2Predictor` inside `SCALLMFramework`. -/
theorem toSCALLMFramework_forwardReal (H_dct W_dct L_red : ℕ) (act : ℝ → ℝ) (eps : ℝ)
    {B : ℕ} (H : Fin B → Fin L → Fin N → ℝ) :
    (D.toSCALLMFramework H_dct W_dct L_red).forwardReal act eps H =
      D.forwardReal act eps H := by
  rw [SCALLMFramework.forwardReal_def, forwardReal_def,
    D.toSCALLMFramework_forwardNormalized H_dct W_dct L_red act eps (normalizeTensor H)]

/-- Positive affine scale-shift equivariance of `DirectGPT2Predictor.forwardReal`. -/
theorem forwardReal_affine (act : ℝ → ℝ) (eps : ℝ) {B : ℕ}
    (hB : 0 < B) (hL : 0 < L) (hN : 0 < N) {a : ℝ} (ha : 0 < a) (c : ℝ)
    (H : Fin B → Fin L → Fin N → ℝ) :
    D.forwardReal act eps (fun b l i ↦ a * H b l i + c) =
      fun b p i ↦ a * D.forwardReal act eps H b p i + c := by
  rw [← D.toSCALLMFramework_forwardReal 1 1 1 act eps,
    ← D.toSCALLMFramework_forwardReal 1 1 1 act eps H]
  exact (D.toSCALLMFramework 1 1 1).forwardReal_affine act eps hB hL hN ha c H

/-- Continuity of `DirectGPT2Predictor.forwardNormalized` (`Continuous act`, `0 < eps`). -/
theorem continuous_forwardNormalized {act : ℝ → ℝ} (ha : Continuous act)
    {eps : ℝ} (heps : 0 < eps) {B : ℕ} :
    Continuous (D.forwardNormalized act eps (B := B)) := by
  have hfun : D.forwardNormalized act eps (B := B) =
      (D.toSCALLMFramework 1 1 1).forwardNormalized act eps := by
    ext H_norm b p i
    exact (D.toSCALLMFramework_forwardNormalized 1 1 1 act eps H_norm).symm ▸ rfl
  rw [hfun]
  exact (D.toSCALLMFramework 1 1 1).continuous_forwardNormalized ha heps

/-- Continuity of `DirectGPT2Predictor.forwardReal` at non-constant inputs `0 < tensorStd H`
(`Continuous act`, `0 < eps`). -/
theorem continuousAt_forwardReal {act : ℝ → ℝ} (ha : Continuous act)
    {eps : ℝ} (heps : 0 < eps) {B : ℕ} {H : Fin B → Fin L → Fin N → ℝ}
    (hstd : 0 < tensorStd H) :
    ContinuousAt (D.forwardReal act eps (B := B)) H := by
  have hfun : D.forwardReal act eps (B := B) =
      (D.toSCALLMFramework 1 1 1).forwardReal act eps := by
    ext H' b p i
    exact (D.toSCALLMFramework_forwardReal 1 1 1 act eps H').symm ▸ rfl
  rw [hfun]
  exact (D.toSCALLMFramework 1 1 1).continuousAt_forwardReal ha heps hstd

end DirectGPT2Predictor

private lemma gpt2StackFrozenParamCount_replicate {h E_g d_k d_v d_ff : ℕ} (k : ℕ)
    (blk : GPT2DecoderBlock h E_g d_k d_v d_ff) :
    gpt2StackFrozenParamCount (List.replicate k blk) = k * blk.frozen.frozenParamCount := by
  induction k with
  | zero => rw [List.replicate_zero, gpt2StackFrozenParamCount_nil, zero_mul]
  | succ k ih =>
    rw [List.replicate_succ, gpt2StackFrozenParamCount_cons, ih]
    ring

private lemma stackTrainableParamCount_replicate {n chPerGroup H_dct W_dct L_red : ℕ} (k : ℕ)
    (msca : MSCALayer n chPerGroup H_dct W_dct L_red) :
    MSCALayer.stackTrainableParamCount (List.replicate k msca) = k * msca.trainableParamCount := by
  induction k with
  | zero => rw [List.replicate_zero, MSCALayer.stackTrainableParamCount_nil, zero_mul]
  | succ k ih =>
    rw [List.replicate_succ, MSCALayer.stackTrainableParamCount_cons, ih]
    ring

/-- Section V-B parameter efficiency comparison at the `4 × 4` MIMO-OFDM GPT-2 configuration
(fixing unspecified MSCA reduction ratio $R = 16$, i.e., `L_red = 8`, counting the $24 \times 768$
positional table of Eq. (15), and omitting standalone final `ln_f`): selective fine-tuning
(`SCALLMFramework`) uses `2,049,630` trainable parameters (plus `42,508,800` frozen backbone
parameters), over `20×` fewer trainable parameters than full fine-tuning (`DirectGPT2Predictor`,
`42,677,542` trainable parameters). -/
theorem exists_sca_llm_experimental_budget_vs_fft :
    ∃ (M : SCALLMFramework 32 128 64 24 32 4 7 7 8 12 768 64 64 3072 128 128 6)
      (D : DirectGPT2Predictor 32 24 12 768 64 64 3072 128 128 6),
      M.sca.mscaLayers.length = 4 ∧
      M.backbone.length = 6 ∧
      D.backbone.length = 6 ∧
      M.trainableParamCount = 2049630 ∧
      M.frozenParamCount = 42508800 ∧
      D.fullFineTuneParamCount = 42677542 ∧
      20 * M.trainableParamCount < D.fullFineTuneParamCount := by
  let dAff (m k : ℕ) : NeuralNetwork.AffineLayer m k :=
    ⟨Matrix.of fun i j ↦ if i.val = j.val then 1 else 0, 0⟩
  let dConv (c₁ c₂ : ℕ) : Conv2D3x3Same c₁ c₂ :=
    ⟨fun co ci kh kw ↦ if co.val = ci.val ∧ kh.val = 1 ∧ kw.val = 1 then 1 else 0, 0⟩
  let msca : MSCALayer 32 4 7 7 8 := ⟨scaDefaultFreqs32x7x7, dAff (32 * 4) 8, dAff 8 (32 * 4)⟩
  let zHead : NeuralNetwork.AttentionHead 768 64 64 := ⟨dAff 768 64, dAff 768 64, dAff 768 64⟩
  let blk : GPT2DecoderBlock 12 768 64 64 3072 :=
    ⟨⟨⟨fun _ ↦ zHead, dAff (12 * 64) 768⟩, ⟨dAff 768 3072, dAff 3072 768⟩⟩, ⟨⟨1, 0⟩, ⟨1, 0⟩⟩⟩
  let M : SCALLMFramework 32 128 64 24 32 4 7 7 8 12 768 64 64 3072 128 128 6 :=
    { csiEmb := ⟨dAff 32 128, dAff 128 (32 * 64)⟩
      sca := ⟨dConv 24 128, List.replicate 4 msca, dConv 128 24⟩
      llmEmb := ⟨dAff (32 * 64) 768, 0⟩
      backbone := List.replicate 6 blk
      head := ⟨dAff 768 128, dAff 128 32, dAff 24 128, dAff 128 6⟩ }
  let D : DirectGPT2Predictor 32 24 12 768 64 64 3072 128 128 6 :=
    { inputProj := dAff 32 768
      posEmb := 0
      backbone := List.replicate 6 blk
      head := ⟨dAff 768 128, dAff 128 32, dAff 24 128, dAff 128 6⟩ }
  have hm_sca_len : M.sca.mscaLayers.length = 4 := List.length_replicate
  have hm_bb_len : M.backbone.length = 6 := List.length_replicate
  have hd_bb_len : D.backbone.length = 6 := List.length_replicate
  have hln : gpt2StackTrainableLNParamCount M.backbone = 18432 := by
    rw [gpt2StackTrainableLNParamCount_eq_length_mul, hm_bb_len]
  have hfrz : M.frozenParamCount = 42508800 := by
    rw [SCALLMFramework.frozenParamCount_def]
    change gpt2StackFrozenParamCount (List.replicate 6 blk) = 42508800
    rw [gpt2StackFrozenParamCount_replicate, GPT2FrozenBlockCore.frozenParamCount_eq]
  have hmsca : MSCALayer.stackTrainableParamCount M.sca.mscaLayers = 8736 := by
    change MSCALayer.stackTrainableParamCount (List.replicate 4 msca) = 8736
    rw [stackTrainableParamCount_replicate, MSCALayer.trainableParamCount_eq]
  have hm_train : M.trainableParamCount = 2049630 := by
    rw [SCALLMFramework.trainableParamCount_def, hln, CSIEmbeddingLayer.paramCount_eq,
      SCAModule.trainableParamCount_eq, hmsca, LLMEmbeddingLayer.totalParamCount_eq,
      OutputHead.paramCount_eq]
  have hd_tot : gpt2StackTotalParamCount D.backbone = 42527232 := by
    rw [gpt2StackTotalParamCount_eq, gpt2StackTrainableLNParamCount_eq_length_mul, hd_bb_len]
    change gpt2StackFrozenParamCount (List.replicate 6 blk) + 6 * (4 * 768) = 42527232
    rw [gpt2StackFrozenParamCount_replicate, GPT2FrozenBlockCore.frozenParamCount_eq]
  have hd_fft : D.fullFineTuneParamCount = 42677542 := by
    rw [DirectGPT2Predictor.fullFineTuneParamCount_def, NeuralNetwork.AffineLayer.paramCount_eq,
      hd_tot, OutputHead.paramCount_eq]
  refine ⟨M, D, hm_sca_len, hm_bb_len, hd_bb_len, hm_train, hfrz, hd_fft, ?_⟩
  rw [hm_train, hd_fft]
  norm_num

end Ablations

/-! ### Joint Intended-Domain Non-Vacuity on `4 × 4` GSCM MIMO-OFDM Channel -/

section NonVacuity

/-- Physical $4 \times 4$ MIMO-OFDM uplink CSI sequence obtained by sampling
`benchmarkGSCMChannel4x4` across the $K = 12$ subcarriers of `benchmarkOFDMGrid` at analytic
witness step $\Delta t = 1/100\;\mathrm{s} = 10\;\mathrm{ms}$ (chosen for exact half-period
Doppler phase reversal, vs. Section V-A's `0.625 ms` SRS periodicity). -/
noncomputable def benchmarkGSCMSampleSeq (k : Fin 12) (t : ℤ) : Matrix (Fin 4) (Fin 4) ℂ :=
  benchmarkGSCMChannel4x4.uplinkCSI ((t : ℝ) * (1 / 100 : ℝ))
    (benchmarkOFDMGrid.subcarrierFreq (k.cast benchmarkOFDMGrid_numSubcarriers.symm))

lemma benchmarkGSCMSampleSeq_apply (k : Fin 12) (t : ℤ) :
    benchmarkGSCMSampleSeq k t =
      benchmarkGSCMChannel4x4.uplinkCSI ((t : ℝ) * (1 / 100 : ℝ))
        (benchmarkOFDMGrid.subcarrierFreq (k.cast benchmarkOFDMGrid_numSubcarriers.symm)) := by
  rfl

/-- Past historical uplink CSI tensor (`B₀ = 1, K = 12, L = 24`) sampled on `t = 0, ..., 23`. -/
noncomputable def benchmarkGSCMPastUL : Fin 1 → Fin 12 → Fin 24 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun _ k ↦ pastCSIWindow 24 23 (benchmarkGSCMSampleSeq k)

lemma benchmarkGSCMPastUL_apply (b : Fin 1) (k : Fin 12) (l : Fin 24) :
    benchmarkGSCMPastUL b k l = pastCSIWindow 24 23 (benchmarkGSCMSampleSeq k) l := by
  rfl

/-- Ground-truth future uplink CSI tensor (`B₀ = 1, K = 12, P = 6`) sampled on `t = 24, ..., 29`.
-/
noncomputable def benchmarkGSCMTrueUL : Fin 1 → Fin 12 → Fin 6 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun _ k ↦ futureCSIWindow 6 23 (benchmarkGSCMSampleSeq k)

lemma benchmarkGSCMTrueUL_apply (b : Fin 1) (k : Fin 12) (p : Fin 6) :
    benchmarkGSCMTrueUL b k p = futureCSIWindow 6 23 (benchmarkGSCMSampleSeq k) p := by
  rfl

/-- Subcarrier-merged real historical CSI tensor `Fin (1 * 12) → Fin 24 → Fin 32 → ℝ` for the
$4 \times 4$ MIMO-OFDM benchmark trajectory. -/
noncomputable def benchmarkGSCMPastReal : Fin (1 * 12) → Fin 24 → Fin 32 → ℝ :=
  mergeSubcarrierBatchEquiv 1 12 24 32 fun b k l ↦ csiToRealEquiv 4 4 (benchmarkGSCMPastUL b k l)

lemma benchmarkGSCMPastReal_def :
    benchmarkGSCMPastReal =
      mergeSubcarrierBatchEquiv 1 12 24 32
        fun b k l ↦ csiToRealEquiv 4 4 (benchmarkGSCMPastUL b k l) := by
  rfl

private lemma benchmarkGSCMPastReal_eq_csiRealDim :
    benchmarkGSCMPastReal =
      mergeSubcarrierBatchEquiv 1 12 24 (csiRealDim 4 4)
        (fun b k l ↦ csiToRealEquiv 4 4 (benchmarkGSCMPastUL b k l)) := by
  rfl

/-- Subcarrier-merged real future target CSI tensor `Fin (1 * 12) → Fin 6 → Fin 32 → ℝ` for the
$4 \times 4$ MIMO-OFDM benchmark trajectory. -/
noncomputable def benchmarkGSCMTrueReal : Fin (1 * 12) → Fin 6 → Fin 32 → ℝ :=
  mergeSubcarrierBatchEquiv 1 12 6 32 fun b k p ↦ csiToRealEquiv 4 4 (benchmarkGSCMTrueUL b k p)

lemma benchmarkGSCMTrueReal_def :
    benchmarkGSCMTrueReal =
      mergeSubcarrierBatchEquiv 1 12 6 32
        fun b k p ↦ csiToRealEquiv 4 4 (benchmarkGSCMTrueUL b k p) := by
  rfl

private lemma benchmarkGSCMTrueReal_eq_csiRealDim :
    benchmarkGSCMTrueReal =
      mergeSubcarrierBatchEquiv 1 12 6 (csiRealDim 4 4)
        (fun b k p ↦ csiToRealEquiv 4 4 (benchmarkGSCMTrueUL b k p)) := by
  rfl

private lemma benchmarkGSCMPastReal_zero_entry (l : Fin 24) :
    benchmarkGSCMPastReal 0 l 0 = (benchmarkGSCMPastUL 0 0 l 0 0).re := by
  rw [benchmarkGSCMPastReal_def]
  have hmul : (0 : Fin (1 * 12)) = ⟨(0 : Fin 1).val * 12 + (0 : Fin 12).val, by decide⟩ := by
    ext; simp
  have hidx : (0 : Fin 32) = ⟨(0 : Fin 16).val, by decide⟩ := by ext; simp
  have hrc : (0 : Fin (4 * 4)) = ⟨(0 : Fin 4).val * 4 + (0 : Fin 4).val, by decide⟩ := by
    ext; simp
  rw [hmul, mergeSubcarrierBatchEquiv_apply_mul_add, hidx, csiToRealEquiv_apply_re, hrc,
    vecColMajorEquiv_apply_mul_add]
  rfl

private lemma gscm_4x4_nmse_equiv_gen
    {N : ℕ} (hN : N = csiRealDim 4 4)
    (M : SCALLMFramework N 128 64 24 32 4 7 7 8 12 768 64 64 3072 128 128 6)
    (U_past : Fin 1 → Fin 12 → Fin 24 → Matrix (Fin 4) (Fin 4) ℂ)
    (U_true : Fin 1 → Fin 12 → Fin 6 → Matrix (Fin 4) (Fin 4) ℂ)
    (H_past : Fin (1 * 12) → Fin 24 → Fin N → ℝ)
    (H_true : Fin (1 * 12) → Fin 6 → Fin N → ℝ)
    (hp : H_past = hN ▸ mergeSubcarrierBatchEquiv 1 12 24 (csiRealDim 4 4)
      (fun b k l ↦ csiToRealEquiv 4 4 (U_past b k l)))
    (ht : H_true = hN ▸ mergeSubcarrierBatchEquiv 1 12 6 (csiRealDim 4 4)
      (fun b k p ↦ csiToRealEquiv 4 4 (U_true b k p))) :
    nmseReal (M.forwardReal Real.tanh 1 H_past) H_true =
      nmseComplexUL ((hN ▸ M).predictULSubcarriers Real.tanh 1 U_past 0) (U_true 0) := by
  subst hN
  subst hp
  subst ht
  exact (M.nmseComplexUL_predictULSubcarriers_eq_nmseReal Real.tanh 1 U_past U_true).symm

private lemma gscm_4x4_nmse_equiv
    (M : SCALLMFramework 32 128 64 24 32 4 7 7 8 12 768 64 64 3072 128 128 6) :
    nmseReal (M.forwardReal Real.tanh 1 benchmarkGSCMPastReal) benchmarkGSCMTrueReal =
      nmseComplexUL (M.predictULSubcarriers Real.tanh 1 benchmarkGSCMPastUL 0)
        (benchmarkGSCMTrueUL 0) :=
  gscm_4x4_nmse_equiv_gen (rfl : (32 : ℕ) = csiRealDim 4 4) M benchmarkGSCMPastUL
    benchmarkGSCMTrueUL benchmarkGSCMPastReal benchmarkGSCMTrueReal
    benchmarkGSCMPastReal_eq_csiRealDim benchmarkGSCMTrueReal_eq_csiRealDim

/-- Joint intended-domain non-vacuity witness on the $4 \times 4$ MIMO-OFDM benchmark channel
`benchmarkGSCMChannel4x4` and `benchmarkOFDMGrid` (`K = 12` subcarriers merged into the batch
dimension, `L = 24`, `P = 6`, `N = 32`) paired with a 6-layer GPT-2 `SCALLMFramework`:
establishes experimental parameter counts, genuine temporal variation and strictly positive
standard deviation on the historical tensor (`0 < tensorStd`), continuity (`ContinuousAt`) at
the physical sample, strictly positive future target and per-step energies past `/ 0` guards,
exact three-way real / complex UL / reciprocal DL NMSE equivalence, and positive affine
equivariance on the physical GSCM trajectory. -/
theorem exists_sca_llm_nonvacuous_gscm_4x4 :
    ∃ M : SCALLMFramework 32 128 64 24 32 4 7 7 8 12 768 64 64 3072 128 128 6,
      M.sca.mscaLayers.length = 4 ∧
      M.backbone.length = 6 ∧
      M.trainableParamCount = 2049630 ∧
      M.frozenParamCount = 42508800 ∧
      M.trainableParamCount < M.totalParamCount ∧
      benchmarkGSCMPastUL 0 0 0 ≠ benchmarkGSCMPastUL 0 0 1 ∧
      0 < tensorStd benchmarkGSCMPastReal ∧
      ContinuousAt (M.forwardReal Real.tanh 1 (B := 1 * 12)) benchmarkGSCMPastReal ∧
      0 < tensorEnergySq benchmarkGSCMTrueReal ∧
      0 < ∑ p : Fin 6, ‖benchmarkGSCMTrueUL 0 0 p‖ ^ 2 ∧
      (∀ p : Fin 6, 0 < stepEnergySq benchmarkGSCMTrueReal p) ∧
      (∑ p : Fin 6, stepEnergySq benchmarkGSCMTrueReal p / tensorEnergySq benchmarkGSCMTrueReal) =
        1 ∧
      nmseReal (M.forwardReal Real.tanh 1 benchmarkGSCMPastReal) benchmarkGSCMTrueReal =
        nmseComplexUL (M.predictULSubcarriers Real.tanh 1 benchmarkGSCMPastUL 0)
          (benchmarkGSCMTrueUL 0) ∧
      nmseComplexUL (M.predictULSubcarriers Real.tanh 1 benchmarkGSCMPastUL 0)
          (benchmarkGSCMTrueUL 0) =
        nmseComplexUL
          (fun k ↦ predictDLSeq (M.predictULSubcarriers Real.tanh 1 benchmarkGSCMPastUL 0 k))
          (fun k ↦ predictDLSeq (benchmarkGSCMTrueUL 0 k)) ∧
      (∀ {a : ℝ}, 0 < a → ∀ c : ℝ,
        M.forwardReal Real.tanh 1 (fun b l i ↦ a * benchmarkGSCMPastReal b l i + c) =
          fun b p i ↦ a * M.forwardReal Real.tanh 1 benchmarkGSCMPastReal b p i + c) := by
  let dAff (m k : ℕ) : NeuralNetwork.AffineLayer m k :=
    ⟨Matrix.of fun i j ↦ if i.val = j.val then 1 else 0, 0⟩
  let dConv (c₁ c₂ : ℕ) : Conv2D3x3Same c₁ c₂ :=
    ⟨fun co ci kh kw ↦ if co.val = ci.val ∧ kh.val = 1 ∧ kw.val = 1 then 1 else 0, 0⟩
  let msca : MSCALayer 32 4 7 7 8 := ⟨scaDefaultFreqs32x7x7, dAff (32 * 4) 8, dAff 8 (32 * 4)⟩
  let zHead : NeuralNetwork.AttentionHead 768 64 64 := ⟨dAff 768 64, dAff 768 64, dAff 768 64⟩
  let blk : GPT2DecoderBlock 12 768 64 64 3072 :=
    ⟨⟨⟨fun _ ↦ zHead, dAff (12 * 64) 768⟩, ⟨dAff 768 3072, dAff 3072 768⟩⟩, ⟨⟨1, 0⟩, ⟨1, 0⟩⟩⟩
  let M : SCALLMFramework 32 128 64 24 32 4 7 7 8 12 768 64 64 3072 128 128 6 :=
    { csiEmb := ⟨dAff 32 128, dAff 128 (32 * 64)⟩
      sca := ⟨dConv 24 128, List.replicate 4 msca, dConv 128 24⟩
      llmEmb := ⟨dAff (32 * 64) 768, 0⟩
      backbone := List.replicate 6 blk
      head := ⟨dAff 768 128, dAff 128 32, dAff 24 128, dAff 128 6⟩ }
  have hm_sca_len : M.sca.mscaLayers.length = 4 := List.length_replicate
  have hm_bb_len : M.backbone.length = 6 := List.length_replicate
  have hln : gpt2StackTrainableLNParamCount M.backbone = 18432 := by
    rw [gpt2StackTrainableLNParamCount_eq_length_mul, hm_bb_len]
  have hfrz : M.frozenParamCount = 42508800 := by
    rw [SCALLMFramework.frozenParamCount_def]
    change gpt2StackFrozenParamCount (List.replicate 6 blk) = 42508800
    rw [gpt2StackFrozenParamCount_replicate, GPT2FrozenBlockCore.frozenParamCount_eq]
  have hmsca : MSCALayer.stackTrainableParamCount M.sca.mscaLayers = 8736 := by
    change MSCALayer.stackTrainableParamCount (List.replicate 4 msca) = 8736
    rw [stackTrainableParamCount_replicate, MSCALayer.trainableParamCount_eq]
  have hm_train : M.trainableParamCount = 2049630 := by
    rw [SCALLMFramework.trainableParamCount_def, hln, CSIEmbeddingLayer.paramCount_eq,
      SCAModule.trainableParamCount_eq, hmsca, LLMEmbeddingLayer.totalParamCount_eq,
      OutputHead.paramCount_eq]
  have hm_lt : M.trainableParamCount < M.totalParamCount :=
    M.trainableParamCount_lt_totalParamCount
      (List.ne_nil_of_length_pos (by rw [hm_bb_len]; decide)) (Or.inl (by decide))
  have hk0 :
      (0 : Fin 12).cast benchmarkOFDMGrid_numSubcarriers.symm =
        (⟨0, by decide⟩ : Fin benchmarkOFDMGrid.numSubcarriers) := by
    ext; simp
  have hpast0 : benchmarkGSCMPastUL 0 0 0 0 0 = (5 / 2 : ℂ) := by
    rw [benchmarkGSCMPastUL_apply, pastCSIWindow_apply]
    have harg : (23 - ((24 : ℕ) : ℤ) + 1 + ((0 : Fin 24) : ℤ) : ℤ) = 0 := by decide
    rw [harg, benchmarkGSCMSampleSeq_apply, hk0]
    have ht0 : ((0 : ℤ) : ℝ) * (1 / 100 : ℝ) = 0 := by norm_num
    rw [ht0]
    exact benchmarkGSCMChannel4x4_uplinkCSI_zero_fBase
  have hpast1 : benchmarkGSCMPastUL 0 0 1 0 0 = (-1 / 2 : ℂ) := by
    rw [benchmarkGSCMPastUL_apply, pastCSIWindow_apply]
    have harg : (23 - ((24 : ℕ) : ℤ) + 1 + ((1 : Fin 24) : ℤ) : ℤ) = 1 := by decide
    rw [harg, benchmarkGSCMSampleSeq_apply, hk0]
    have ht1 : ((1 : ℤ) : ℝ) * (1 / 100 : ℝ) = 1 / 100 := by norm_num
    rw [ht1]
    exact benchmarkGSCMChannel4x4_uplinkCSI_centisec_fBase
  have htime_ne : benchmarkGSCMPastUL 0 0 0 ≠ benchmarkGSCMPastUL 0 0 1 := by
    intro heq
    have hent := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ ↦ A 0 0) heq
    rw [hpast0, hpast1] at hent
    norm_num at hent
  have hstd : 0 < tensorStd benchmarkGSCMPastReal := by
    refine (tensorStd_pos_iff_exists_ne (by decide) (by decide) (by decide)
      benchmarkGSCMPastReal).mpr ⟨0, 0, 0, 0, 1, 0, ?_⟩
    rw [benchmarkGSCMPastReal_zero_entry 0, benchmarkGSCMPastReal_zero_entry 1, hpast0, hpast1]
    norm_num
  have hcont : ContinuousAt (M.forwardReal Real.tanh 1 (B := 1 * 12)) benchmarkGSCMPastReal :=
    M.continuousAt_forwardReal (NeuralNetwork.contDiff_tanh (k := 0)).continuous zero_lt_one hstd
  have hfuture_norm : ∀ p : Fin 6, (1 / 2 : ℝ) ≤ ‖benchmarkGSCMTrueUL 0 0 p‖ := fun p ↦ by
    rw [benchmarkGSCMTrueUL_apply, futureCSIWindow_apply, benchmarkGSCMSampleSeq_apply, hk0]
    exact one_half_le_norm_benchmarkGSCMChannel4x4_uplinkCSI_fBase _
  have hstep_pos : ∀ p : Fin 6, 0 < stepEnergySq benchmarkGSCMTrueReal p := fun p ↦ by
    have hsq_pos : 0 < ‖benchmarkGSCMTrueUL 0 0 p‖ ^ 2 :=
      sq_pos_of_pos (by linarith [hfuture_norm p])
    have hentry : ∀ i : Fin 32,
        benchmarkGSCMTrueReal 0 p i = csiToRealEquiv 4 4 (benchmarkGSCMTrueUL 0 0 p) i := by
      intro i
      rw [benchmarkGSCMTrueReal_def]
      have hmul : (0 : Fin (1 * 12)) = ⟨(0 : Fin 1).val * 12 + (0 : Fin 12).val, by decide⟩ := by
        ext; simp
      rw [hmul, mergeSubcarrierBatchEquiv_apply_mul_add]
      rfl
    have hsum_eq :
        ∑ i : Fin 32, (benchmarkGSCMTrueReal 0 p i) ^ 2 = ‖benchmarkGSCMTrueUL 0 0 p‖ ^ 2 := by
      simp_rw [hentry]
      exact sum_sq_csiToRealEquiv 4 4 (benchmarkGSCMTrueUL 0 0 p)
    have hle :
        (∑ i : Fin 32, (benchmarkGSCMTrueReal 0 p i) ^ 2) ≤ stepEnergySq benchmarkGSCMTrueReal p :=
      Finset.single_le_sum (f := fun bk : Fin (1 * 12) ↦
        ∑ i : Fin 32, (benchmarkGSCMTrueReal bk p i) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (0 : Fin (1 * 12)))
    linarith
  have htot_pos : 0 < tensorEnergySq benchmarkGSCMTrueReal := by
    rw [tensorEnergySq_eq_sum_stepEnergySq]
    exact Finset.sum_pos (fun p _ ↦ hstep_pos p) ⟨0, Finset.mem_univ 0⟩
  have hsub0_pos : 0 < ∑ p : Fin 6, ‖benchmarkGSCMTrueUL 0 0 p‖ ^ 2 :=
    Finset.sum_pos (fun p _ ↦ sq_pos_of_pos (by linarith [hfuture_norm p])) ⟨0, Finset.mem_univ 0⟩
  have hw_sum :
      (∑ p : Fin 6, stepEnergySq benchmarkGSCMTrueReal p / tensorEnergySq benchmarkGSCMTrueReal) =
        1 :=
    sum_stepEnergySq_div_tensorEnergySq (by decide) benchmarkGSCMTrueReal hstep_pos
  exact ⟨M, hm_sca_len, hm_bb_len, hm_train, hfrz, hm_lt, htime_ne, hstd, hcont, htot_pos,
    hsub0_pos, hstep_pos, hw_sum, gscm_4x4_nmse_equiv M, (nmseComplexUL_predictDLSeq _ _).symm,
    fun ha c ↦ M.forwardReal_affine Real.tanh 1 (by decide) (by decide) (by decide) ha c
      benchmarkGSCMPastReal⟩

end NonVacuity

end Papers.arxiv_2509_08139
