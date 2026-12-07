module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunpu Tang, Yuanyuan Jia, Qianqian Yang,
   Ruichen Zhang, Jihong Park, and Dusit Niyato, "Enabling Training-Free Semantic Communication
   Systems with Generative Diffusion Models", arXiv:2505.01209 (v3),
   https://arxiv.org/abs/2505.01209v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2505_01209.DiffusionPreliminaries

/-!
# Proposed Two-Stage Split GenSemCom Encoding and Decoding Pipeline

This module formalizes Sections III-A, III-B, and Algorithm 1 of
Shunpu Tang, Yuanyuan Jia, Qianqian Yang, Ruichen Zhang, Jihong Park, and Dusit Niyato,
*"Enabling Training-Free Semantic Communication Systems with Generative Diffusion Models"*
(`arXiv:2505.01209v3`), covering:

1. **Iterated DDIM Inversion and Sampling (Sections III-A & III-B)**:
   - Multi-step deterministic DDIM forward inversion `ddimInversionSteps` (iterating Eq. (10)) and
     the two-stage splitting identity `ddimInversionSteps_add`.
   - Multi-step deterministic DDIM reverse sampling `ddimSamplingSteps` (iterating Eq. (9)).
2. **Transmitter Power Normalization (Section III-A, item 3 & Footnote 1)**:
   - Power normalization factor $\gamma = 1 / \sqrt{\frac{1}{2k}\|\bm{z}_{T_{F,1}}\|_2^2}$
     (`powerNormalizationFactor`), normalized latent signal `normalizeLatent`, and proofs of the
     unit average power constraint in both real and complex channel symbol representations
     (`norm_sq_normalizeLatent`, `average_real_power_normalizeLatent_eq_one`,
     `average_complex_power_normalizeLatent_eq_one`).
3. **Training-Free Generative SemCom Architecture and Algorithm 1**:
   - Pretrained system components `PretrainedDiffusionSemCom` (`clip`, `imageEncoder`, `unet`,
     `imageDecoder`, Section III line 224 and Fig. 1 `\label{fig:overview}`).
   - Transmitter stage `transmitterStage`, receiver forward stage `receiverForwardStage`, receiver
     denoising stage `receiverDenoiseStage`, receiver stage `receiverStage`, end-to-end procedure
     `proposedGenSemCom` / `proposedGenSemComWithPrompt`, and noiseless forward-split equivalence
     `receiverForwardStage_transmitterStage_noiseless`.

## Main declarations

- `Papers.arxiv_2505_01209.ddimInversionSteps`,
  `Papers.arxiv_2505_01209.ddimInversionSteps_add`,
  `Papers.arxiv_2505_01209.ddimSamplingSteps`
- `Papers.arxiv_2505_01209.powerNormalizationFactor`,
  `Papers.arxiv_2505_01209.normalizeLatent`,
  `Papers.arxiv_2505_01209.norm_sq_normalizeLatent`,
  `Papers.arxiv_2505_01209.average_real_power_normalizeLatent_eq_one`,
  `Papers.arxiv_2505_01209.average_complex_power_normalizeLatent_eq_one`
- `Papers.arxiv_2505_01209.PretrainedDiffusionSemCom`,
  `Papers.arxiv_2505_01209.transmitterStage`,
  `Papers.arxiv_2505_01209.receiverForwardStage`,
  `Papers.arxiv_2505_01209.receiverDenoiseStage`,
  `Papers.arxiv_2505_01209.receiverStage`,
  `Papers.arxiv_2505_01209.proposedGenSemCom`,
  `Papers.arxiv_2505_01209.proposedGenSemComWithPrompt`,
  `Papers.arxiv_2505_01209.receiverForwardStage_transmitterStage_noiseless`

## Source correspondence

- Section III-A, item 3 and Footnote 1 (line 261): `powerNormalizationFactor`, `normalizeLatent`,
  `powerNormalizationFactor_pos`, `norm_sq_normalizeLatent`,
  `average_real_power_normalizeLatent_eq_one`, `average_complex_power_normalizeLatent_eq_one`.
- Section III (line 224), Fig. 1, Sections III-A & III-B, and
  Algorithm 1 (`\label{alg:proposed}`, lines 225–247): `ddimInversionSteps`,
  `ddimInversionSteps_add`, `ddimSamplingSteps`, `PretrainedDiffusionSemCom`,
  `transmitterStage`, `receiverForwardStage`, `receiverDenoiseStage`, `receiverStage`,
  `proposedGenSemCom`, `proposedGenSemComWithPrompt`,
  `receiverForwardStage_transmitterStage_noiseless`.

## Formalization Notes

None.
-/

@[expose] public section

open WithLp

namespace Papers.arxiv_2505_01209

/-! ### Sections III-A & III-B: Iterated DDIM Inversion and Sampling -/

section DDIMIteration

variable {E S : Type*} [AddCommGroup E] [Module ℝ E]

/-- Iterated deterministic DDIM forward inversion over `k` steps starting at step `t₀`
(Section III-A, iterating Eq. (10) `\label{eq:ddim_inversion}` conditioned on text embedding
`s`). -/
noncomputable def ddimInversionSteps (α : ℕ → ℝ) (unet : E → ℕ → S → E) (s : S) (t₀ : ℕ) :
    ℕ → E → E
  | 0, z => z
  | k + 1, z =>
    let z_curr := ddimInversionSteps α unet s t₀ k z
    ddimInversionStep (α (t₀ + k)) (α (t₀ + k + 1)) z_curr (unet z_curr (t₀ + k) s)

@[simp]
lemma ddimInversionSteps_zero (α : ℕ → ℝ) (unet : E → ℕ → S → E) (s : S) (t₀ : ℕ) (z : E) :
    ddimInversionSteps α unet s t₀ 0 z = z := rfl

@[simp]
lemma ddimInversionSteps_succ (α : ℕ → ℝ) (unet : E → ℕ → S → E) (s : S) (t₀ k : ℕ) (z : E) :
    ddimInversionSteps α unet s t₀ (k + 1) z =
      let z_curr := ddimInversionSteps α unet s t₀ k z
      ddimInversionStep (α (t₀ + k)) (α (t₀ + k + 1)) z_curr (unet z_curr (t₀ + k) s) := rfl

/-- Two-stage splitting property of DDIM inversion: performing $T_1$ DDIM inversion steps from
$t_0$ followed by $T_2$ DDIM inversion steps from $t_0 + T_1$ coincides with performing
$T_1 + T_2$ DDIM inversion steps from $t_0$. -/
theorem ddimInversionSteps_add (α : ℕ → ℝ) (unet : E → ℕ → S → E) (s : S) (t₀ T₁ T₂ : ℕ)
    (z : E) :
    ddimInversionSteps α unet s t₀ (T₁ + T₂) z =
      ddimInversionSteps α unet s (t₀ + T₁) T₂ (ddimInversionSteps α unet s t₀ T₁ z) := by
  induction T₂ with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, ddimInversionSteps_succ, ddimInversionSteps_succ, ih]
    simp only [add_assoc]

/-- Iterated deterministic DDIM reverse sampling over `T_B` steps from step `T_B` down to `0`
(Section III-B, iterating Eq. (9) `\label{eq:ddim}` conditioned on text embedding `s`). -/
noncomputable def ddimSamplingSteps (α : ℕ → ℝ) (unet : E → ℕ → S → E) (s : S) :
    ℕ → E → E
  | 0, z => z
  | k + 1, z =>
    let z_prev := ddimSamplingStep (α k) (α (k + 1)) z (unet z (k + 1) s)
    ddimSamplingSteps α unet s k z_prev

@[simp]
lemma ddimSamplingSteps_zero (α : ℕ → ℝ) (unet : E → ℕ → S → E) (s : S) (z : E) :
    ddimSamplingSteps α unet s 0 z = z := rfl

@[simp]
lemma ddimSamplingSteps_succ (α : ℕ → ℝ) (unet : E → ℕ → S → E) (s : S) (k : ℕ) (z : E) :
    ddimSamplingSteps α unet s (k + 1) z =
      ddimSamplingSteps α unet s k
        (ddimSamplingStep (α k) (α (k + 1)) z (unet z (k + 1) s)) := rfl

end DDIMIteration

/-! ### Section III-A: Transmitter Unit Average Power Normalization -/

section PowerNormalization

variable {ι : Type*} [Fintype ι]

/-- Transmitter power normalization factor (Section III-A, item 3, line 261):
$$\gamma = \frac{1}{\sqrt{\frac{1}{2k}\|\bm{z}_{T_{F,1}}\|_2^2}}.$$ -/
noncomputable def powerNormalizationFactor (k : ℕ) (z : EuclideanSpace ℝ ι) : ℝ :=
  1 / √((1 / (2 * (k : ℝ))) * ‖z‖ ^ 2)

lemma powerNormalizationFactor_def (k : ℕ) (z : EuclideanSpace ℝ ι) :
    powerNormalizationFactor k z = 1 / √((1 / (2 * (k : ℝ))) * ‖z‖ ^ 2) := rfl

/-- Normalized transmitter latent vector $\bm{z} = \gamma \bm{z}_{T_{F,1}}$ (Section III-A,
line 261 and Algorithm 1, line 4). -/
noncomputable def normalizeLatent (k : ℕ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  powerNormalizationFactor k z • z

lemma normalizeLatent_def (k : ℕ) (z : EuclideanSpace ℝ ι) :
    normalizeLatent k z = powerNormalizationFactor k z • z := rfl

/-- For any positive channel dimension $k > 0$ and nonzero latent $\bm{z}_{T_{F,1}} \ne 0$, the
power normalization factor $\gamma$ is strictly positive. -/
theorem powerNormalizationFactor_pos {k : ℕ} (hk : 0 < k) {z : EuclideanSpace ℝ ι}
    (hz : z ≠ 0) :
    0 < powerNormalizationFactor k z := by
  rw [powerNormalizationFactor_def]
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  positivity

/-- The squared Euclidean norm of the normalized latent $\bm{z} = \gamma \bm{z}_{T_{F,1}}$ equals
$2k$ whenever $k > 0$ and $\bm{z}_{T_{F,1}} \ne 0$. -/
theorem norm_sq_normalizeLatent {k : ℕ} (hk : 0 < k) {z : EuclideanSpace ℝ ι} (hz : z ≠ 0) :
    ‖normalizeLatent k z‖ ^ 2 = 2 * (k : ℝ) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have harg_pos : 0 < (1 / (2 * (k : ℝ))) * ‖z‖ ^ 2 := by positivity
  have hγ_nonneg : 0 ≤ powerNormalizationFactor k z :=
    (powerNormalizationFactor_pos hk hz).le
  rw [normalizeLatent_def, norm_smul, Real.norm_of_nonneg hγ_nonneg, mul_pow,
    powerNormalizationFactor_def, div_pow, one_pow, Real.sq_sqrt harg_pos.le]
  have h2k : (2 * (k : ℝ)) ≠ 0 := by positivity
  have hnorm_ne : ‖z‖ ^ 2 ≠ 0 := hnorm_pos.ne'
  field_simp

/-- Unit average power constraint (Section III-A, item 3, line 261): for any $k > 0$ and nonzero
latent $\bm{z}_{T_{F,1}} \ne 0$, the normalized signal $\bm{z} = \gamma \bm{z}_{T_{F,1}}$ satisfies
$\frac{1}{2k}\|\bm{z}\|_2^2 = 1$. -/
theorem average_real_power_normalizeLatent_eq_one {k : ℕ} (hk : 0 < k)
    {z : EuclideanSpace ℝ ι} (hz : z ≠ 0) :
    (1 / (2 * (k : ℝ))) * ‖normalizeLatent k z‖ ^ 2 = 1 := by
  rw [norm_sq_normalizeLatent hk hz]
  have h2k : (2 * (k : ℝ)) ≠ 0 := by
    have : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  field_simp

/-- Complex symbol form of the unit average power constraint (Section III-A, Footnote 1,
line 261): when the normalized latent $\bm{z} = \gamma \bm{z}_{T_{F,1}} \in \mathbb{R}^{2k}$ is
mapped into $k$ complex channel symbols via `realToComplexSignal`, its half-scaled average
complex symbol energy equals $1$. -/
theorem average_complex_power_normalizeLatent_eq_one {k : ℕ} (hk : 0 < k)
    {z : EuclideanSpace ℝ (Fin (2 * k))} (hz : z ≠ 0) :
    (1 / (2 * (k : ℝ))) * ∑ i : Fin k, ‖realToComplexSignal k (normalizeLatent k z) i‖ ^ 2 =
      1 := by
  rw [sum_norm_sq_realToComplexSignal, average_real_power_normalizeLatent_eq_one hk hz]

end PowerNormalization

/-! ### Algorithm 1: End-to-End Training-Free Generative SemCom Pipeline -/

section ProposedAlgorithm

/-- Pretrained components of the training-free generative SemCom system based on Stable Diffusion
(Section III, line 224 and Fig. 1 `\label{fig:overview}`):
- `clip`: CLIP text encoder $\mathrm{CLIP}(\cdot)$ mapping text prompts to text embeddings,
- `imageEncoder`: Stable Diffusion image encoder $\mathcal{E}_{\mathrm{SD}}(\cdot)$,
- `unet`: conditional U-Net noise predictor $\epsilon_\omega(\bm{z}_t, t, \bm{s})$,
- `imageDecoder`: Stable Diffusion image decoder $\mathcal{D}_{\mathrm{SD}}(\cdot)$. -/
@[ext]
structure PretrainedDiffusionSemCom (Prompt X S E : Type*) where
  /-- Pretrained CLIP text encoder $\mathrm{CLIP}(\cdot)$. -/
  clip : Prompt → S
  /-- Pretrained Stable Diffusion image encoder $\mathcal{E}_{\mathrm{SD}}(\cdot)$. -/
  imageEncoder : X → E
  /-- Pretrained conditional U-Net noise predictor $\epsilon_\omega(\bm{z}_t, t, \bm{s})$. -/
  unet : E → ℕ → S → E
  /-- Pretrained Stable Diffusion image decoder $\mathcal{D}_{\mathrm{SD}}(\cdot)$. -/
  imageDecoder : E → X

variable {Prompt X S E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Transmitter semantic encoding procedure in Algorithm 1 (`\label{alg:proposed}`, lines 2–4):
extract latent $\bm{z}_0 = \mathcal{E}_{\mathrm{SD}}(\bm{x})$, perform $T_{F,1}$ steps of DDIM
inversion conditioned on $\bm{s}$, and scale by $\gamma$ to obtain
$\bm{z} = \gamma \bm{z}_{T_{F,1}}$. -/
noncomputable def transmitterStage (sys : PretrainedDiffusionSemCom Prompt X S E)
    (α : ℕ → ℝ) (T_F1 : ℕ) (γ : ℝ) (s : S) (x : X) : E :=
  γ • ddimInversionSteps α sys.unet s 0 T_F1 (sys.imageEncoder x)

lemma transmitterStage_def (sys : PretrainedDiffusionSemCom Prompt X S E)
    (α : ℕ → ℝ) (T_F1 : ℕ) (γ : ℝ) (s : S) (x : X) :
    transmitterStage sys α T_F1 γ s x =
      γ • ddimInversionSteps α sys.unet s 0 T_F1 (sys.imageEncoder x) := rfl

/-- Receiver-side forward diffusion stage in Algorithm 1 (`\label{alg:proposed}`, lines 6–7):
set $\hat{\bm{z}}_{T_{F,1}} = \bm{y}$ and perform $T_{F,2}$ additional DDIM forward steps from
$T_{F,1}$ to $T_F = T_{F,1} + T_{F,2}$ using Eq. (10). -/
noncomputable def receiverForwardStage (sys : PretrainedDiffusionSemCom Prompt X S E)
    (α : ℕ → ℝ) (T_F1 T_F2 : ℕ) (s : S) (y : E) : E :=
  ddimInversionSteps α sys.unet s T_F1 T_F2 y

lemma receiverForwardStage_def (sys : PretrainedDiffusionSemCom Prompt X S E)
    (α : ℕ → ℝ) (T_F1 T_F2 : ℕ) (s : S) (y : E) :
    receiverForwardStage sys α T_F1 T_F2 s y =
      ddimInversionSteps α sys.unet s T_F1 T_F2 y := rfl

/-- Receiver-side reverse DDIM sampling stage in Algorithm 1 (`\label{alg:proposed}`, lines 8–9):
initialize $\tilde{\bm{z}}_{T_B} = \hat{\bm{z}}_{T_F}$ and perform $T_B$ DDIM sampling steps
conditioned on $\bm{s}$ using Eq. (9) to obtain $\tilde{\bm{z}}_0$. -/
noncomputable def receiverDenoiseStage (sys : PretrainedDiffusionSemCom Prompt X S E)
    (α : ℕ → ℝ) (T_B : ℕ) (s : S) (z_TF : E) : E :=
  ddimSamplingSteps α sys.unet s T_B z_TF

lemma receiverDenoiseStage_def (sys : PretrainedDiffusionSemCom Prompt X S E)
    (α : ℕ → ℝ) (T_B : ℕ) (s : S) (z_TF : E) :
    receiverDenoiseStage sys α T_B s z_TF =
      ddimSamplingSteps α sys.unet s T_B z_TF := rfl

/-- Full receiver semantic decoding procedure in Algorithm 1 (`\label{alg:proposed}`, lines 6–10):
continue forward DDIM inversion for $T_{F,2}$ steps, denoise via $T_B$ DDIM sampling steps, and
decode the reconstructed image $\hat{\bm{x}} = \mathcal{D}_{\mathrm{SD}}(\tilde{\bm{z}}_0)$. -/
noncomputable def receiverStage (sys : PretrainedDiffusionSemCom Prompt X S E)
    (α : ℕ → ℝ) (T_F1 T_F2 T_B : ℕ) (s : S) (y : E) : X :=
  sys.imageDecoder (receiverDenoiseStage sys α T_B s (receiverForwardStage sys α T_F1 T_F2 s y))

lemma receiverStage_def (sys : PretrainedDiffusionSemCom Prompt X S E)
    (α : ℕ → ℝ) (T_F1 T_F2 T_B : ℕ) (s : S) (y : E) :
    receiverStage sys α T_F1 T_F2 T_B s y =
      sys.imageDecoder
        (receiverDenoiseStage sys α T_B s (receiverForwardStage sys α T_F1 T_F2 s y)) := rfl

/-- End-to-end procedure of the proposed training-free generative SemCom system
(Algorithm 1, lines 225–247), transmitting input image `x` with text
embedding `s`, transmitter forward steps `T_F1`, receiver forward steps `T_F2`, denoising steps
`T_B`, scaling factor `γ`, and additive channel noise `n`. -/
noncomputable def proposedGenSemCom (sys : PretrainedDiffusionSemCom Prompt X S E)
    (α : ℕ → ℝ) (T_F1 T_F2 T_B : ℕ) (γ : ℝ) (s : S) (x : X) (n : E) : X :=
  receiverStage sys α T_F1 T_F2 T_B s
    (awgnChannelTransmit (transmitterStage sys α T_F1 γ s x) n)

lemma proposedGenSemCom_def (sys : PretrainedDiffusionSemCom Prompt X S E)
    (α : ℕ → ℝ) (T_F1 T_F2 T_B : ℕ) (γ : ℝ) (s : S) (x : X) (n : E) :
    proposedGenSemCom sys α T_F1 T_F2 T_B γ s x n =
      receiverStage sys α T_F1 T_F2 T_B s
        (awgnChannelTransmit (transmitterStage sys α T_F1 γ s x) n) := rfl

/-- End-to-end procedure of Algorithm 1 parameterized directly by the
predefined text prompt `c`, extracting its CLIP embedding `s = sys.clip c` (Section III-A item 3
and Fig. 1 `\label{fig:overview}`). -/
noncomputable def proposedGenSemComWithPrompt (sys : PretrainedDiffusionSemCom Prompt X S E)
    (α : ℕ → ℝ) (T_F1 T_F2 T_B : ℕ) (γ : ℝ) (c : Prompt) (x : X) (n : E) : X :=
  proposedGenSemCom sys α T_F1 T_F2 T_B γ (sys.clip c) x n

lemma proposedGenSemComWithPrompt_def (sys : PretrainedDiffusionSemCom Prompt X S E)
    (α : ℕ → ℝ) (T_F1 T_F2 T_B : ℕ) (γ : ℝ) (c : Prompt) (x : X) (n : E) :
    proposedGenSemComWithPrompt sys α T_F1 T_F2 T_B γ c x n =
      proposedGenSemCom sys α T_F1 T_F2 T_B γ (sys.clip c) x n := rfl

/-- In the absence of channel noise ($\bm{n} = 0$) and under unit normalization ($\gamma = 1$),
the split forward stages across transmitter ($T_{F,1}$ steps) and receiver ($T_{F,2}$ steps)
produce the exact $T_F$-step DDIM inversion latent $\bm{z}_{T_{F,1} + T_{F,2}}$. -/
theorem receiverForwardStage_transmitterStage_noiseless
    (sys : PretrainedDiffusionSemCom Prompt X S E)
    (α : ℕ → ℝ) (T_F1 T_F2 : ℕ) (s : S) (x : X) :
    receiverForwardStage sys α T_F1 T_F2 s
        (awgnChannelTransmit (transmitterStage sys α T_F1 1 s x) 0) =
      ddimInversionSteps α sys.unet s 0 (T_F1 + T_F2) (sys.imageEncoder x) := by
  rw [receiverForwardStage_def, transmitterStage_def, awgnChannelTransmit_apply,
    one_smul, add_zero]
  simpa using (ddimInversionSteps_add α sys.unet s 0 T_F1 T_F2 (sys.imageEncoder x)).symm

end ProposedAlgorithm

end Papers.arxiv_2505_01209
