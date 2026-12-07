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

public import Papers.arxiv_2505_01209.ProposedSystem

/-!
# Latent Distribution Analysis, Remarks, and Simulation Verification

This module formalizes Section III-C (Analysis: Proposition 1 and Remarks 1–3) and the
theoretical simulation and ablation comparisons in Section IV of Shunpu Tang, Yuanyuan Jia,
Qianqian Yang, Ruichen Zhang, Jihong Park, and Dusit Niyato, *"Enabling Training-Free Semantic
Communication Systems with Generative Diffusion Models"* (`arXiv:2505.01209v3`), covering:

1. **Latent Distribution Analysis (Section III-C, Proposition 1 `\label{prop:1}`)**:
   - Diffusion and channel noise variance components $\sigma_\epsilon^2$ (`sigmaEpsSq`, Eq. (12a)),
     $\sigma_n^2$ (`sigmaNSq`, Eq. (12b)), and total noise variance $\sigma_{\mathrm{tot}}^2 =
     \sigma_\epsilon^2 + \sigma_n^2$ (`sigmaTotSq`), together with the product representation
     $\sigma_n^2 = (\prod_{i=T_{F,1}+1}^{T_{F,1}+T_{F,2}} \alpha_i)\sigma_{\mathrm{ch}}^2$
     (`sigmaNSq_eq_prod`) and nonnegativity proofs.
   - Intermediate latent distributions in the proof of Proposition 1: transmitter latent law after
     $T_{F,1}$ steps (Eq. (13), `transmitterForwardLaw_eq`), received AWGN channel output law after
     normalization by $\gamma$ (Eq. (14), `receivedChannelLaw_eq`), and one-step / two-step
     receiver forward diffusion expansions (Eqs. (15)–(16),
     `splitForwardDiffusionLaw_one_step`, `splitForwardDiffusionLaw_two_steps`).
   - **Proposition 1 (`\label{prop:1}`, `proposition_one`)**: after $T_{F,1}$ transmitter forward
     diffusion steps, scaling by $\gamma$, AWGN corruption with variance $\sigma_{\mathrm{ch}}^2$,
     and $T_{F,2}$ receiver forward diffusion steps ($T_F = T_{F,1} + T_{F,2}$), the resulting
     latent $\hat{\bm{z}}_{T_F}$ has distribution
     $$\mathcal{N}\Bigl(\gamma \sqrt{\bar{\alpha}_{T_F}}\,\bm{z}_0,\;
     (\sigma_\epsilon^2 + \sigma_n^2)\bm{I}\Bigr),$$
     with mean vector $\gamma \sqrt{\bar{\alpha}_{T_F}}\,\bm{z}_0$
     (`integral_id_splitForwardDiffusionLaw`) and covariance bilinear form
     $(\sigma_\epsilon^2 + \sigma_n^2)\langle \cdot, \cdot \rangle$
     (`covarianceBilin_splitForwardDiffusionLaw`).
2. **Design Insights and Ablation Analysis (Remarks 1–3 and Section IV)**:
   - **Remark 1 (`sigmaEpsSq_unit_gamma`, `sigmaEpsSq_sub_ideal_var`,
     `remark_one_alphaBar_ratio_lt_one`, `remark_one_alphaBar_ratio_strictAnti`,
     `remark_one_sigmaEpsSq_ideal_gap_strictAnti`, `remark_one_sigmaEpsSq_gap_strictAnti`)**:
     when $\gamma = 1$, $\sigma_\epsilon^2 = 1 - \bar{\alpha}_{T_F}$, and continuing forward steps
     at the receiver ($T_F > T_{F,1}$) strictly decreases
     $\bar{\alpha}_{T_F} / \bar{\alpha}_{T_{F,1}}$ and the variance gap
     $|\sigma_\epsilon^2 - (1 - \bar{\alpha}_{T_F})|$.
   - **Remark 2 (`remark_two_sigmaNSq_lt_channel_var`, `remark_two_sigmaNSq_strictAnti`,
     `ablation_split_five_five_lt_ten_zero`)**: continuing forward diffusion for $T_{F,2} > 0$
     steps at the receiver strictly attenuates the channel noise variance $\sigma_n^2 <
     \sigma_{\mathrm{ch}}^2$, explaining why the $(T_{F,1}, T_{F,2}) = (5, 5)$ split configuration
     in Table II strictly reduces channel noise relative to $(10, 0)$.
   - **Remark 3 (`sigmaTotSq_sub_ideal_var`, `remark_three_sigmaTotSq_ge_ideal_var_iff`,
     `remark_three_sigmaTotSq_ge_ideal_var_of_one_le_gamma_sq`,
     `remark_three_sigmaTotSq_gt_ideal_var`, `remark_three_denoising_steps_gt_forward_steps`)**:
     characterization of Eq. (17) ($\sigma_{\mathrm{tot}}^2 \ge 1 - \bar{\alpha}_{T_F}$) and proof
     that matching $1 - \bar{\alpha}_{T_B} \ge \sigma_{\mathrm{tot}}^2 > 1 - \bar{\alpha}_{T_F}$
     requires $T_B > T_F$.
   - **Concrete Intended-Domain Benchmark (`benchmarkNoiseSchedule`,
     `isMonotoneNoiseSchedule_benchmarkNoiseSchedule`, `benchmarkSemComSystem`,
     `benchmark_system_verification`)**: joint verification of Proposition 1, Remarks 1–3,
     Algorithm 1 execution, and the Section IV simulation parameters ($\mathrm{BCR} = 1/96$,
     $T_{F,1} = 5$, $T_{F,2} = 5$, $T_F = 10$, $T_B = 15$).

## Main declarations

- `Papers.arxiv_2505_01209.sigmaEpsSq`, `Papers.arxiv_2505_01209.sigmaNSq`,
  `Papers.arxiv_2505_01209.sigmaTotSq`, `Papers.arxiv_2505_01209.sigmaNSq_eq_prod`,
  `Papers.arxiv_2505_01209.sigmaEpsSq_nonneg`, `Papers.arxiv_2505_01209.sigmaNSq_nonneg`,
  `Papers.arxiv_2505_01209.sigmaTotSq_nonneg`
- `Papers.arxiv_2505_01209.transmitterForwardLaw`,
  `Papers.arxiv_2505_01209.transmitterForwardLaw_eq`,
  `Papers.arxiv_2505_01209.receivedChannelLaw`,
  `Papers.arxiv_2505_01209.receivedChannelLaw_eq`,
  `Papers.arxiv_2505_01209.splitForwardDiffusionLaw`,
  `Papers.arxiv_2505_01209.splitForwardDiffusionLaw_one_step`,
  `Papers.arxiv_2505_01209.splitForwardDiffusionLaw_two_steps`,
  `Papers.arxiv_2505_01209.proposition_one`,
  `Papers.arxiv_2505_01209.integral_id_splitForwardDiffusionLaw`,
  `Papers.arxiv_2505_01209.covarianceBilin_splitForwardDiffusionLaw`
- `Papers.arxiv_2505_01209.sigmaEpsSq_unit_gamma`,
  `Papers.arxiv_2505_01209.sigmaEpsSq_sub_ideal_var`,
  `Papers.arxiv_2505_01209.remark_one_alphaBar_ratio_lt_one`,
  `Papers.arxiv_2505_01209.remark_one_alphaBar_ratio_strictAnti`,
  `Papers.arxiv_2505_01209.remark_one_sigmaEpsSq_ideal_gap_strictAnti`,
  `Papers.arxiv_2505_01209.remark_one_sigmaEpsSq_gap_strictAnti`,
  `Papers.arxiv_2505_01209.remark_two_sigmaNSq_lt_channel_var`,
  `Papers.arxiv_2505_01209.remark_two_sigmaNSq_strictAnti`,
  `Papers.arxiv_2505_01209.ablation_split_five_five_lt_ten_zero`,
  `Papers.arxiv_2505_01209.remark_three_sigmaTotSq_ge_ideal_var_of_one_le_gamma_sq`,
  `Papers.arxiv_2505_01209.remark_three_denoising_steps_gt_forward_steps`
- `Papers.arxiv_2505_01209.benchmarkNoiseSchedule`,
  `Papers.arxiv_2505_01209.isMonotoneNoiseSchedule_benchmarkNoiseSchedule`,
  `Papers.arxiv_2505_01209.benchmarkSemComSystem`,
  `Papers.arxiv_2505_01209.benchmark_system_verification`

## Source correspondence

- `\label{prop:1}` (Proposition 1, Eqs. (11)–(15)) and `\label{eq:z_T1+2}` (Eq. (16)):
  `sigmaEpsSq`, `sigmaNSq`, `sigmaTotSq`, `sigmaNSq_eq_prod`, `transmitterForwardLaw_eq`,
  `receivedChannelLaw_eq`, `splitForwardDiffusionLaw_one_step`,
  `splitForwardDiffusionLaw_two_steps`, `proposition_one`.
- Section III-C, Remarks 1–3 (including Eq. (17)) and Section IV, Table II:
  `sigmaEpsSq_unit_gamma`, `sigmaEpsSq_sub_ideal_var`, `remark_one_alphaBar_ratio_lt_one`,
  `remark_one_alphaBar_ratio_strictAnti`, `remark_one_sigmaEpsSq_ideal_gap_strictAnti`,
  `remark_one_sigmaEpsSq_gap_strictAnti`, `remark_two_sigmaNSq_lt_channel_var`,
  `remark_two_sigmaNSq_strictAnti`, `ablation_split_five_five_lt_ten_zero`,
  `sigmaTotSq_sub_ideal_var`, `remark_three_sigmaTotSq_ge_ideal_var_iff`,
  `remark_three_sigmaTotSq_ge_ideal_var_of_one_le_gamma_sq`,
  `remark_three_sigmaTotSq_gt_ideal_var`, `remark_three_denoising_steps_gt_forward_steps`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace

namespace Papers.arxiv_2505_01209

/-! ### Section III-C: Latent Distribution Analysis and Proposition 1 -/

section PropositionOne

/-- Accumulated diffusion noise variance component $\sigma_\epsilon^2$ in Proposition 1
(Section III-C, Eq. (12a), line 292):
$$\sigma_\epsilon^2 = 1 - \frac{\bar{\alpha}_{T_F}}{\bar{\alpha}_{T_{F,1}}}(1 - \gamma^2) -
\gamma^2 \bar{\alpha}_{T_F}.$$ -/
noncomputable def sigmaEpsSq (α : ℕ → ℝ) (T_F1 T_F : ℕ) (γ : ℝ) : ℝ :=
  1 - (alphaBar α T_F / alphaBar α T_F1) * (1 - γ ^ 2) - γ ^ 2 * alphaBar α T_F

lemma sigmaEpsSq_def (α : ℕ → ℝ) (T_F1 T_F : ℕ) (γ : ℝ) :
    sigmaEpsSq α T_F1 T_F γ =
      1 - (alphaBar α T_F / alphaBar α T_F1) * (1 - γ ^ 2) - γ ^ 2 * alphaBar α T_F := rfl

/-- Effective channel noise variance component $\sigma_n^2$ in Proposition 1
(Section III-C, Eq. (12b), line 294):
$$\sigma_n^2 = \frac{\bar{\alpha}_{T_F}}{\bar{\alpha}_{T_{F,1}}}\,\sigma_{\mathrm{ch}}^2.$$ -/
noncomputable def sigmaNSq (α : ℕ → ℝ) (T_F1 T_F : ℕ) (σ_ch : ℝ) : ℝ :=
  (alphaBar α T_F / alphaBar α T_F1) * σ_ch ^ 2

lemma sigmaNSq_def (α : ℕ → ℝ) (T_F1 T_F : ℕ) (σ_ch : ℝ) :
    sigmaNSq α T_F1 T_F σ_ch = (alphaBar α T_F / alphaBar α T_F1) * σ_ch ^ 2 := rfl

/-- Total accumulated noise variance $\sigma_{\mathrm{tot}}^2 = \sigma_\epsilon^2 + \sigma_n^2$ in
the receiver latent $\hat{\bm{z}}_{T_F}$ (Section III-C, Proposition 1 Eq. (11) and Remark 3,
line 393). -/
noncomputable def sigmaTotSq (α : ℕ → ℝ) (T_F1 T_F : ℕ) (γ σ_ch : ℝ) : ℝ :=
  sigmaEpsSq α T_F1 T_F γ + sigmaNSq α T_F1 T_F σ_ch

lemma sigmaTotSq_def (α : ℕ → ℝ) (T_F1 T_F : ℕ) (γ σ_ch : ℝ) :
    sigmaTotSq α T_F1 T_F γ σ_ch = sigmaEpsSq α T_F1 T_F γ + sigmaNSq α T_F1 T_F σ_ch := rfl

/-- Product expansion of the channel noise variance $\sigma_n^2$ in Proposition 1
(second equality of Eq. (12b), line 295): for $T_F = T_{F,1} + T_{F,2}$,
$$\sigma_n^2 = \left(\prod_{i = T_{F,1} + 1}^{T_{F,1} + T_{F,2}} \alpha_i\right)
\sigma_{\mathrm{ch}}^2.$$ -/
theorem sigmaNSq_eq_prod {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T_F1 T_F2 : ℕ) (σ_ch : ℝ) :
    sigmaNSq α T_F1 (T_F1 + T_F2) σ_ch =
      alphaProdRange α T_F1 T_F2 * σ_ch ^ 2 := by
  rw [sigmaNSq_def, alphaBar_add_div_alphaBar hα T_F1 T_F2]

/-- Sum-of-nonnegative-terms decomposition of $\sigma_\epsilon^2$ across the two forward stages
$T_F = T_{F,1} + T_{F,2}$:
$$\sigma_\epsilon^2 = \left(\prod_{i=T_{F,1}+1}^{T_F} \alpha_i\right)\gamma^2
(1 - \bar{\alpha}_{T_{F,1}}) + \left(1 - \prod_{i=T_{F,1}+1}^{T_F} \alpha_i\right).$$ -/
theorem sigmaEpsSq_eq_two_stage {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T_F1 T_F2 : ℕ) (γ : ℝ) :
    sigmaEpsSq α T_F1 (T_F1 + T_F2) γ =
      alphaProdRange α T_F1 T_F2 * (γ ^ 2 * (1 - alphaBar α T_F1)) +
        (1 - alphaProdRange α T_F1 T_F2) := by
  rw [sigmaEpsSq_def, alphaBar_add_div_alphaBar hα T_F1 T_F2, alphaBar_add]
  ring

/-- Under a valid noise schedule $\alpha_t \in (0, 1)$, the diffusion variance component
$\sigma_\epsilon^2$ is nonnegative for all $T_{F,1}, T_{F,2} \in \mathbb{N}$ and
$\gamma \in \mathbb{R}$. -/
theorem sigmaEpsSq_nonneg {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T_F1 T_F2 : ℕ) (γ : ℝ) :
    0 ≤ sigmaEpsSq α T_F1 (T_F1 + T_F2) γ := by
  rw [sigmaEpsSq_eq_two_stage hα T_F1 T_F2 γ]
  have h1 : 0 ≤ alphaProdRange α T_F1 T_F2 := (alphaProdRange_pos hα T_F1 T_F2).le
  have h2 : 0 ≤ 1 - alphaBar α T_F1 := one_sub_alphaBar_nonneg hα T_F1
  have h3 : 0 ≤ 1 - alphaProdRange α T_F1 T_F2 :=
    sub_nonneg.mpr (alphaProdRange_le_one hα T_F1 T_F2)
  positivity

/-- Under a valid noise schedule $\alpha_t \in (0, 1)$, the channel variance component
$\sigma_n^2$ is nonnegative. -/
theorem sigmaNSq_nonneg {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T_F1 T_F : ℕ) (σ_ch : ℝ) :
    0 ≤ sigmaNSq α T_F1 T_F σ_ch := by
  rw [sigmaNSq_def]
  have h1 : 0 ≤ alphaBar α T_F := alphaBar_nonneg hα T_F
  have h2 : 0 ≤ alphaBar α T_F1 := alphaBar_nonneg hα T_F1
  positivity

/-- Under a valid noise schedule $\alpha_t \in (0, 1)$, the total receiver latent variance
$\sigma_{\mathrm{tot}}^2 = \sigma_\epsilon^2 + \sigma_n^2$ is nonnegative. -/
theorem sigmaTotSq_nonneg {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T_F1 T_F2 : ℕ) (γ σ_ch : ℝ) :
    0 ≤ sigmaTotSq α T_F1 (T_F1 + T_F2) γ σ_ch :=
  add_nonneg (sigmaEpsSq_nonneg hα T_F1 T_F2 γ) (sigmaNSq_nonneg hα T_F1 (T_F1 + T_F2) σ_ch)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Distribution of the transmitter latent $\bm{z}_{T_{F,1}}$ after $T_{F,1}$ steps of the forward
diffusion process starting from $\bm{z}_0$ (Proof of Proposition 1, Eq. (13), line 303). -/
noncomputable def transmitterForwardLaw (α : ℕ → ℝ) (T_F1 : ℕ) (z₀ : EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  forwardDiffusionSteps α 0 T_F1 (Measure.dirac z₀)

lemma transmitterForwardLaw_def (α : ℕ → ℝ) (T_F1 : ℕ) (z₀ : EuclideanSpace ℝ ι) :
    transmitterForwardLaw α T_F1 z₀ = forwardDiffusionSteps α 0 T_F1 (Measure.dirac z₀) := rfl

/-- Closed-form Gaussian distribution of the transmitter latent after $T_{F,1}$ forward diffusion
steps (Proof of Proposition 1, Eq. (13), line 303):
$$\bm{z}_{T_{F,1}} \sim \mathcal{N}\bigl(\sqrt{\bar{\alpha}_{T_{F,1}}}\,\bm{z}_0,\;
(1 - \bar{\alpha}_{T_{F,1}})\bm{I}\bigr).$$ -/
theorem transmitterForwardLaw_eq {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T_F1 : ℕ)
    (z₀ : EuclideanSpace ℝ ι) :
    transmitterForwardLaw α T_F1 z₀ =
      isotropicGaussian (√(alphaBar α T_F1) • z₀) (1 - alphaBar α T_F1) :=
  ddpm_forward_law hα T_F1 z₀

/-- Distribution of the received signal $\bm{y} = \gamma \bm{z}_{T_{F,1}} + \bm{n}$ after power
normalization by $\gamma$ and corruption by independent AWGN $\bm{n} \sim
\mathcal{N}(0, \sigma_{\mathrm{ch}}^2 \bm{I})$ (Proof of Proposition 1, Eq. (14), line 307). -/
noncomputable def receivedChannelLaw (α : ℕ → ℝ) (T_F1 : ℕ) (γ σ_ch : ℝ)
    (z₀ : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  ((transmitterForwardLaw α T_F1 z₀).map (γ • ·)) ∗ isotropicGaussian 0 (σ_ch ^ 2)

lemma receivedChannelLaw_def (α : ℕ → ℝ) (T_F1 : ℕ) (γ σ_ch : ℝ)
    (z₀ : EuclideanSpace ℝ ι) :
    receivedChannelLaw α T_F1 γ σ_ch z₀ =
      ((transmitterForwardLaw α T_F1 z₀).map (γ • ·)) ∗ isotropicGaussian 0 (σ_ch ^ 2) := rfl

/-- Closed-form Gaussian distribution of the received signal $\bm{y} = \gamma \bm{z}_{T_{F,1}} +
\bm{n}$ prior to receiver-side diffusion (Proof of Proposition 1, Eq. (14), line 307):
$$\bm{y} \sim \mathcal{N}\Bigl(\gamma \sqrt{\bar{\alpha}_{T_{F,1}}}\,\bm{z}_0,\;
\bigl(\gamma^2 (1 - \bar{\alpha}_{T_{F,1}}) + \sigma_{\mathrm{ch}}^2\bigr)\bm{I}\Bigr).$$ -/
theorem receivedChannelLaw_eq {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T_F1 : ℕ) (γ σ_ch : ℝ)
    (z₀ : EuclideanSpace ℝ ι) :
    receivedChannelLaw α T_F1 γ σ_ch z₀ =
      isotropicGaussian ((γ * √(alphaBar α T_F1)) • z₀)
        (γ ^ 2 * (1 - alphaBar α T_F1) + σ_ch ^ 2) := by
  have hv1 : 0 ≤ 1 - alphaBar α T_F1 := one_sub_alphaBar_nonneg hα T_F1
  rw [receivedChannelLaw_def, transmitterForwardLaw_eq hα,
    isotropicGaussian_map_smul _ hv1 γ, smul_smul,
    isotropicGaussian_conv _ _ (mul_nonneg (sq_nonneg γ) hv1) (sq_nonneg σ_ch), add_zero]

/-- Distribution of the final noisy latent $\hat{\bm{z}}_{T_F}$ after $T_{F,1}$ transmitter
forward diffusion steps, scaling by $\gamma$, AWGN corruption with variance
$\sigma_{\mathrm{ch}}^2$, and $T_{F,2}$ additional receiver forward diffusion steps from
$T_{F,1} + 1$ to $T_F = T_{F,1} + T_{F,2}$ (Section III-C, Proposition 1). -/
noncomputable def splitForwardDiffusionLaw (α : ℕ → ℝ) (T_F1 T_F2 : ℕ) (γ σ_ch : ℝ)
    (z₀ : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  forwardDiffusionSteps α T_F1 T_F2 (receivedChannelLaw α T_F1 γ σ_ch z₀)

lemma splitForwardDiffusionLaw_def (α : ℕ → ℝ) (T_F1 T_F2 : ℕ) (γ σ_ch : ℝ)
    (z₀ : EuclideanSpace ℝ ι) :
    splitForwardDiffusionLaw α T_F1 T_F2 γ σ_ch z₀ =
      forwardDiffusionSteps α T_F1 T_F2 (receivedChannelLaw α T_F1 γ σ_ch z₀) := rfl

/-- One-step receiver forward expansion $\hat{\bm{z}}_{T_{F,1}+1} =
\sqrt{\alpha_{T_{F,1}+1}}\,\bm{y} + \sqrt{1 - \alpha_{T_{F,1}+1}}\,\bm{\epsilon}$ in the proof of
Proposition 1 (Section III-C, Eq. (15), line 311). -/
theorem splitForwardDiffusionLaw_one_step {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T_F1 : ℕ)
    (γ σ_ch : ℝ) (z₀ : EuclideanSpace ℝ ι) :
    splitForwardDiffusionLaw α T_F1 1 γ σ_ch z₀ =
      isotropicGaussian ((γ * √(alphaBar α (T_F1 + 1))) • z₀)
        (α (T_F1 + 1) * (γ ^ 2 * (1 - alphaBar α T_F1) + σ_ch ^ 2) +
          (1 - α (T_F1 + 1))) := by
  have hv : 0 ≤ γ ^ 2 * (1 - alphaBar α T_F1) + σ_ch ^ 2 :=
    add_nonneg (mul_nonneg (sq_nonneg γ) (one_sub_alphaBar_nonneg hα T_F1)) (sq_nonneg σ_ch)
  have hα_nonneg : 0 ≤ α (T_F1 + 1) := hα.nonneg (by omega)
  have hα_le : α (T_F1 + 1) ≤ 1 := hα.le_one (by omega)
  rw [splitForwardDiffusionLaw_def, forwardDiffusionSteps_succ, forwardDiffusionSteps_zero,
    receivedChannelLaw_eq hα, add_zero,
    forwardDiffusionStep_isotropicGaussian hα_nonneg hα_le _ hv]
  congr 1
  rw [smul_smul, alphaBar_succ, Real.sqrt_mul (alphaBar_nonneg hα T_F1)]
  ring_nf

/-- Two-step receiver forward expansion $\hat{\bm{z}}_{T_{F,1}+2} =
\sqrt{\alpha_{T_{F,1}+2}}\,\hat{\bm{z}}_{T_{F,1}+1} +
\sqrt{1 - \alpha_{T_{F,1}+2}}\,\bm{\epsilon}$ in the proof of Proposition 1 (Section III-C,
Eq. (16), line 318). -/
theorem splitForwardDiffusionLaw_two_steps (α : ℕ → ℝ) (T_F1 : ℕ) (γ σ_ch : ℝ)
    (z₀ : EuclideanSpace ℝ ι) :
    splitForwardDiffusionLaw α T_F1 2 γ σ_ch z₀ =
      forwardDiffusionStep (α (T_F1 + 2)) (splitForwardDiffusionLaw α T_F1 1 γ σ_ch z₀) := by
  rfl

/-- **Proposition 1** (`\label{prop:1}`, Section III-C, Eqs. (11)–(12), lines 279–298):
Consider a latent feature $\bm{z}_0$ undergoing $T_{F,1}$ steps of the forward diffusion process,
followed by normalization with scaling factor $\gamma$, corruption by AWGN with variance
$\sigma_{\mathrm{ch}}^2$, and $T_{F,2}$ additional forward diffusion steps at the receiver
(with $T_F = T_{F,1} + T_{F,2}$). Then the resulting latent $\hat{\bm{z}}_{T_F}$ follows the
isotropic multivariate Gaussian distribution
$$\hat{\bm{z}}_{T_F} \sim \mathcal{N}\Bigl(\gamma \sqrt{\bar{\alpha}_{T_F}}\,\bm{z}_0,\;
(\sigma_\epsilon^2 + \sigma_n^2)\bm{I}\Bigr),$$
where $\sigma_\epsilon^2 = 1 - \frac{\bar{\alpha}_{T_F}}{\bar{\alpha}_{T_{F,1}}}(1 - \gamma^2) -
\gamma^2 \bar{\alpha}_{T_F}$ and $\sigma_n^2 = \frac{\bar{\alpha}_{T_F}}{\bar{\alpha}_{T_{F,1}}}
\sigma_{\mathrm{ch}}^2 = (\prod_{i=T_{F,1}+1}^{T_{F,1}+T_{F,2}} \alpha_i)\sigma_{\mathrm{ch}}^2$. -/
theorem proposition_one {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T_F1 T_F2 : ℕ) (γ σ_ch : ℝ)
    (z₀ : EuclideanSpace ℝ ι) :
    splitForwardDiffusionLaw α T_F1 T_F2 γ σ_ch z₀ =
      isotropicGaussian ((γ * √(alphaBar α (T_F1 + T_F2))) • z₀)
        (sigmaEpsSq α T_F1 (T_F1 + T_F2) γ + sigmaNSq α T_F1 (T_F1 + T_F2) σ_ch) := by
  have hv_y : 0 ≤ γ ^ 2 * (1 - alphaBar α T_F1) + σ_ch ^ 2 :=
    add_nonneg (mul_nonneg (sq_nonneg γ) (one_sub_alphaBar_nonneg hα T_F1)) (sq_nonneg σ_ch)
  rw [splitForwardDiffusionLaw_def, receivedChannelLaw_eq hα,
    forwardDiffusionSteps_isotropicGaussian hα T_F1 T_F2 _ hv_y]
  congr 1
  · rw [smul_smul, alphaBar_add, Real.sqrt_mul (alphaBar_nonneg hα T_F1)]
    ring_nf
  · rw [sigmaEpsSq_eq_two_stage hα T_F1 T_F2 γ, sigmaNSq_eq_prod hα T_F1 T_F2 σ_ch]
    ring

/-- The mean vector of the receiver latent distribution in Proposition 1 is
$\mathbb{E}[\hat{\bm{z}}_{T_F}] = \gamma \sqrt{\bar{\alpha}_{T_F}}\,\bm{z}_0$. -/
theorem integral_id_splitForwardDiffusionLaw {α : ℕ → ℝ} (hα : IsNoiseSchedule α)
    (T_F1 T_F2 : ℕ) (γ σ_ch : ℝ) (z₀ : EuclideanSpace ℝ ι) :
    ∫ x, x ∂(splitForwardDiffusionLaw α T_F1 T_F2 γ σ_ch z₀) =
      (γ * √(alphaBar α (T_F1 + T_F2))) • z₀ := by
  rw [proposition_one hα, integral_id_isotropicGaussian]

/-- The covariance bilinear form of the receiver latent distribution in Proposition 1 is
$(\sigma_\epsilon^2 + \sigma_n^2)\langle x, y \rangle$, corresponding to
the covariance matrix $(\sigma_\epsilon^2 + \sigma_n^2)\bm{I}$. -/
theorem covarianceBilin_splitForwardDiffusionLaw {α : ℕ → ℝ} (hα : IsNoiseSchedule α)
    (T_F1 T_F2 : ℕ) (γ σ_ch : ℝ) (z₀ x y : EuclideanSpace ℝ ι) :
    covarianceBilin (splitForwardDiffusionLaw α T_F1 T_F2 γ σ_ch z₀) x y =
      (sigmaEpsSq α T_F1 (T_F1 + T_F2) γ + sigmaNSq α T_F1 (T_F1 + T_F2) σ_ch) * ⟪x, y⟫ := by
  rw [proposition_one hα]
  exact covarianceBilin_isotropicGaussian (sigmaTotSq_nonneg hα T_F1 T_F2 γ σ_ch) x y

end PropositionOne

/-! ### Section III-C: Remarks 1, 2, 3 and Section IV Ablation Analysis -/

section RemarksAndAblation

/-- **Remark 1 (Unit-gain specialization)** (Section III-C, lines 324–328): when the normalization
factor reaches unity ($\gamma = 1$), the diffusion noise variance component $\sigma_\epsilon^2$
equals the ideal $T_F$-step forward diffusion variance $1 - \bar{\alpha}_{T_F}$ of Eq. (5). -/
@[simp]
theorem sigmaEpsSq_unit_gamma (α : ℕ → ℝ) (T_F1 T_F : ℕ) :
    sigmaEpsSq α T_F1 T_F 1 = 1 - alphaBar α T_F := by
  rw [sigmaEpsSq_def]
  ring

/-- Exact signed deviation between $\sigma_\epsilon^2$ and the ideal $T_F$-step forward diffusion
variance $1 - \bar{\alpha}_{T_F}$ in Remark 1 (Section III-C, line 325):
$$\sigma_\epsilon^2 - (1 - \bar{\alpha}_{T_F}) =
\frac{\bar{\alpha}_{T_F}}{\bar{\alpha}_{T_{F,1}}}(\gamma^2 - 1)(1 - \bar{\alpha}_{T_{F,1}}).$$ -/
theorem sigmaEpsSq_sub_ideal_var {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T_F1 T_F : ℕ) (γ : ℝ) :
    sigmaEpsSq α T_F1 T_F γ - (1 - alphaBar α T_F) =
      (alphaBar α T_F / alphaBar α T_F1) * ((γ ^ 2 - 1) * (1 - alphaBar α T_F1)) := by
  have hne : alphaBar α T_F1 ≠ 0 := alphaBar_ne_zero hα T_F1
  rw [sigmaEpsSq_def]
  field_simp
  ring

/-- Exact formula for the deviation between $\sigma_\epsilon^2$ and the scaled-signal complement
$1 - \gamma^2 \bar{\alpha}_{T_F}$ in Remark 1:
$$(1 - \gamma^2 \bar{\alpha}_{T_F}) - \sigma_\epsilon^2 =
\frac{\bar{\alpha}_{T_F}}{\bar{\alpha}_{T_{F,1}}}(1 - \gamma^2).$$ -/
theorem one_sub_gamma_sq_alphaBar_sub_sigmaEpsSq (α : ℕ → ℝ) (T_F1 T_F : ℕ) (γ : ℝ) :
    (1 - γ ^ 2 * alphaBar α T_F) - sigmaEpsSq α T_F1 T_F γ =
      (alphaBar α T_F / alphaBar α T_F1) * (1 - γ ^ 2) := by
  rw [sigmaEpsSq_def]
  ring

/-- **Remark 1 (Strict reduction of the schedule ratio)** (Section III-C, line 325): under a valid
noise schedule $\alpha_i \in (0, 1)$, setting $T_F > T_{F,1}$ (i.e., $T_{F,2} > 0$) multiplies
additional $\alpha_i \in (0, 1)$ factors and strictly reduces the ratio
$\bar{\alpha}_{T_F} / \bar{\alpha}_{T_{F,1}} < 1$. -/
theorem remark_one_alphaBar_ratio_lt_one {α : ℕ → ℝ} (hα : IsNoiseSchedule α)
    (T_F1 : ℕ) {T_F2 : ℕ} (hT_F2 : 0 < T_F2) :
    alphaBar α (T_F1 + T_F2) / alphaBar α T_F1 < 1 := by
  rw [alphaBar_add_div_alphaBar hα T_F1 T_F2]
  exact alphaProdRange_lt_one hα T_F1 hT_F2

/-- **Remark 1 (Strict antitonicity of the schedule ratio)** (Section III-C, line 325): under a
valid noise schedule $\alpha_i \in (0, 1)$, the ratio
$T_{F,2} \mapsto \bar{\alpha}_{T_{F,1} + T_{F,2}} / \bar{\alpha}_{T_{F,1}}$ strictly decreases as
the number of receiver forward steps $T_{F,2}$ increases. -/
theorem remark_one_alphaBar_ratio_strictAnti {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T_F1 : ℕ) :
    StrictAnti (fun T_F2 ↦ alphaBar α (T_F1 + T_F2) / alphaBar α T_F1) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [alphaBar_add_div_alphaBar hα T_F1 (k + 1), alphaBar_add_div_alphaBar hα T_F1 k,
    alphaProdRange_succ]
  exact mul_lt_of_lt_one_right (alphaProdRange_pos hα T_F1 k) (hα.lt_one (by omega))

/-- **Remark 1 (Monotonic reduction of the gap to ideal noise variance)** (Section III-C,
line 325): for $T_{F,1} \ge 1$ and $\gamma^2 \ne 1$, the gap
$|\sigma_\epsilon^2 - (1 - \bar{\alpha}_{T_F})|$ between $\sigma_\epsilon^2$ and the ideal
forward variance $1 - \bar{\alpha}_{T_F}$ of Eq. (5) strictly decreases as $T_{F,2}$ increases. -/
theorem remark_one_sigmaEpsSq_ideal_gap_strictAnti {α : ℕ → ℝ} (hα : IsNoiseSchedule α)
    {T_F1 : ℕ} (hT_F1 : 1 ≤ T_F1) {γ : ℝ} (hγ : γ ^ 2 ≠ 1) :
    StrictAnti (fun T_F2 ↦
      |sigmaEpsSq α T_F1 (T_F1 + T_F2) γ - (1 - alphaBar α (T_F1 + T_F2))|) := by
  intro a b hab
  dsimp
  rw [sigmaEpsSq_sub_ideal_var hα, sigmaEpsSq_sub_ideal_var hα]
  simp only [abs_mul,
    abs_of_pos (div_pos (alphaBar_pos hα (T_F1 + b)) (alphaBar_pos hα T_F1)),
    abs_of_pos (div_pos (alphaBar_pos hα (T_F1 + a)) (alphaBar_pos hα T_F1))]
  have h1 : γ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have h2 : 1 - alphaBar α T_F1 ≠ 0 := (one_sub_alphaBar_pos hα hT_F1).ne'
  have hfactor : 0 < |γ ^ 2 - 1| * |1 - alphaBar α T_F1| :=
    mul_pos (abs_pos.mpr h1) (abs_pos.mpr h2)
  exact mul_lt_mul_of_pos_right (remark_one_alphaBar_ratio_strictAnti hα T_F1 hab) hfactor

/-- **Remark 1 (Monotonic reduction of the $\sigma_\epsilon^2$ mismatch term)** (Section III-C,
line 325): whenever $\gamma^2 \ne 1$, the magnitude of
$\frac{\bar{\alpha}_{T_F}}{\bar{\alpha}_{T_{F,1}}}|1 - \gamma^2| =
|(1 - \gamma^2 \bar{\alpha}_{T_F}) - \sigma_\epsilon^2|$ strictly decreases as $T_{F,2}$
increases. -/
theorem remark_one_sigmaEpsSq_gap_strictAnti {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T_F1 : ℕ)
    {γ : ℝ} (hγ : γ ^ 2 ≠ 1) :
    StrictAnti (fun T_F2 ↦
      |(1 - γ ^ 2 * alphaBar α (T_F1 + T_F2)) - sigmaEpsSq α T_F1 (T_F1 + T_F2) γ|) := by
  intro a b hab
  dsimp
  rw [one_sub_gamma_sq_alphaBar_sub_sigmaEpsSq, one_sub_gamma_sq_alphaBar_sub_sigmaEpsSq,
    abs_mul, abs_mul,
    abs_of_pos (div_pos (alphaBar_pos hα (T_F1 + b)) (alphaBar_pos hα T_F1)),
    abs_of_pos (div_pos (alphaBar_pos hα (T_F1 + a)) (alphaBar_pos hα T_F1))]
  have hdiff : 0 < |1 - γ ^ 2| := abs_pos.mpr (sub_ne_zero.mpr hγ.symm)
  exact mul_lt_mul_of_pos_right (remark_one_alphaBar_ratio_strictAnti hα T_F1 hab) hdiff

/-- When no forward diffusion steps are performed at the receiver ($T_{F,2} = 0$), the channel
noise contribution is unattenuated: $\sigma_n^2 = \sigma_{\mathrm{ch}}^2$. -/
theorem remark_two_sigmaNSq_zero_steps {α : ℕ → ℝ} (hα : IsNoiseSchedule α)
    (T_F1 : ℕ) (σ_ch : ℝ) :
    sigmaNSq α T_F1 T_F1 σ_ch = σ_ch ^ 2 := by
  rw [sigmaNSq_def, div_self (alphaBar_ne_zero hα T_F1), one_mul]

/-- **Remark 2 (Strict attenuation of channel noise at the receiver)** (Section III-C,
lines 388–390): continuing the forward diffusion process for $T_{F,2} > 0$ steps at the receiver
strictly reduces the effective channel noise variance $\sigma_n^2 < \sigma_{\mathrm{ch}}^2$
whenever $\sigma_{\mathrm{ch}} \ne 0$. -/
theorem remark_two_sigmaNSq_lt_channel_var {α : ℕ → ℝ} (hα : IsNoiseSchedule α)
    (T_F1 : ℕ) {T_F2 : ℕ} (hT_F2 : 0 < T_F2) {σ_ch : ℝ} (hσ : σ_ch ≠ 0) :
    sigmaNSq α T_F1 (T_F1 + T_F2) σ_ch < σ_ch ^ 2 := by
  rw [sigmaNSq_def]
  exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero hσ)
    (remark_one_alphaBar_ratio_lt_one hα T_F1 hT_F2)

/-- **Remark 2 (Strict antitonicity of channel noise contribution)** (Section III-C,
lines 388–390): for any nonzero channel noise $\sigma_{\mathrm{ch}} \ne 0$, the effective channel
noise variance $\sigma_n^2(T_{F,1}, T_{F,1} + T_{F,2})$ strictly decreases as the number of
receiver forward diffusion steps $T_{F,2}$ increases. -/
theorem remark_two_sigmaNSq_strictAnti {α : ℕ → ℝ} (hα : IsNoiseSchedule α)
    (T_F1 : ℕ) {σ_ch : ℝ} (hσ : σ_ch ≠ 0) :
    StrictAnti (fun T_F2 ↦ sigmaNSq α T_F1 (T_F1 + T_F2) σ_ch) := by
  intro a b hab
  dsimp [sigmaNSq]
  exact mul_lt_mul_of_pos_right (remark_one_alphaBar_ratio_strictAnti hα T_F1 hab)
    (sq_pos_of_ne_zero hσ)

/-- **Section IV-C Ablation Comparison (Table II, lines 444 & 457–461)**: for a total forward
budget of $T_F = 10$ steps under nonzero channel noise $\sigma_{\mathrm{ch}} \ne 0$, splitting the
forward process evenly between transmitter and receiver ($T_{F,1} = 5, T_{F,2} = 5$) yields a
strictly smaller effective channel noise variance than performing all $10$ forward steps at the
transmitter ($T_{F,1} = 10, T_{F,2} = 0$). -/
theorem ablation_split_five_five_lt_ten_zero {α : ℕ → ℝ} (hα : IsNoiseSchedule α)
    {σ_ch : ℝ} (hσ : σ_ch ≠ 0) :
    sigmaNSq α 5 (5 + 5) σ_ch < sigmaNSq α 10 (10 + 0) σ_ch := by
  rw [add_zero, remark_two_sigmaNSq_zero_steps hα 10 σ_ch]
  exact remark_two_sigmaNSq_lt_channel_var hα 5 (by decide) hσ

/-- Exact difference between the total receiver latent variance $\sigma_{\mathrm{tot}}^2 =
\sigma_\epsilon^2 + \sigma_n^2$ and the ideal $T_F$-step diffusion variance
$1 - \bar{\alpha}_{T_F}$ (Section III-C, Remark 3, line 395):
$$\sigma_{\mathrm{tot}}^2 - (1 - \bar{\alpha}_{T_F}) =
\frac{\bar{\alpha}_{T_F}}{\bar{\alpha}_{T_{F,1}}}\Bigl(\sigma_{\mathrm{ch}}^2 -
(1 - \gamma^2)(1 - \bar{\alpha}_{T_{F,1}})\Bigr).$$ -/
theorem sigmaTotSq_sub_ideal_var {α : ℕ → ℝ} (hα : IsNoiseSchedule α)
    (T_F1 T_F : ℕ) (γ σ_ch : ℝ) :
    sigmaTotSq α T_F1 T_F γ σ_ch - (1 - alphaBar α T_F) =
      (alphaBar α T_F / alphaBar α T_F1) *
        (σ_ch ^ 2 - (1 - γ ^ 2) * (1 - alphaBar α T_F1)) := by
  have hne : alphaBar α T_F1 ≠ 0 := alphaBar_ne_zero hα T_F1
  rw [sigmaTotSq_def, sigmaEpsSq_def, sigmaNSq_def]
  field_simp
  ring

/-- Necessary and sufficient condition for the inequality $\sigma_{\mathrm{tot}}^2 \ge
1 - \bar{\alpha}_{T_F}$ in Eq. (17) (Section III-C, Remark 3, line 395). -/
theorem remark_three_sigmaTotSq_ge_ideal_var_iff {α : ℕ → ℝ} (hα : IsNoiseSchedule α)
    (T_F1 T_F : ℕ) (γ σ_ch : ℝ) :
    1 - alphaBar α T_F ≤ sigmaTotSq α T_F1 T_F γ σ_ch ↔
      (1 - γ ^ 2) * (1 - alphaBar α T_F1) ≤ σ_ch ^ 2 := by
  have hratio_pos : 0 < alphaBar α T_F / alphaBar α T_F1 :=
    div_pos (alphaBar_pos hα T_F) (alphaBar_pos hα T_F1)
  rw [← sub_nonneg, sigmaTotSq_sub_ideal_var hα, mul_nonneg_iff_of_pos_left hratio_pos,
    sub_nonneg]

/-- **Remark 3 (Inequality in Eq. (17))** (Section III-C, line 395): whenever $\gamma^2 \ge 1$
(in particular in the unit-gain regime $\gamma = 1$ of Remark 1), the total noise variance in
$\hat{\bm{z}}_{T_F}$ satisfies $\sigma_{\mathrm{tot}}^2 \ge 1 - \bar{\alpha}_{T_F}$ for every
channel noise standard deviation $\sigma_{\mathrm{ch}} \in \mathbb{R}$. -/
theorem remark_three_sigmaTotSq_ge_ideal_var_of_one_le_gamma_sq {α : ℕ → ℝ}
    (hα : IsNoiseSchedule α) (T_F1 T_F : ℕ) {γ : ℝ} (hγ : 1 ≤ γ ^ 2) (σ_ch : ℝ) :
    1 - alphaBar α T_F ≤ sigmaTotSq α T_F1 T_F γ σ_ch := by
  rw [remark_three_sigmaTotSq_ge_ideal_var_iff hα]
  have h1 : 1 - γ ^ 2 ≤ 0 := sub_nonpos.mpr hγ
  have h2 : 0 ≤ 1 - alphaBar α T_F1 := one_sub_alphaBar_nonneg hα T_F1
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg h1 h2) (sq_nonneg σ_ch)

/-- **Remark 3 (Strict excess noise variance under channel noise)** (Section III-C,
lines 393–396): when $\gamma^2 \ge 1$ and $\sigma_{\mathrm{ch}} \ne 0$, the total noise variance
strictly exceeds the noise variance of $T_F$ pure diffusion steps:
$\sigma_{\mathrm{tot}}^2 > 1 - \bar{\alpha}_{T_F}$. -/
theorem remark_three_sigmaTotSq_gt_ideal_var {α : ℕ → ℝ} (hα : IsNoiseSchedule α)
    (T_F1 T_F : ℕ) {γ : ℝ} (hγ : 1 ≤ γ ^ 2) {σ_ch : ℝ} (hσ : σ_ch ≠ 0) :
    1 - alphaBar α T_F < sigmaTotSq α T_F1 T_F γ σ_ch := by
  have hratio_pos : 0 < alphaBar α T_F / alphaBar α T_F1 :=
    div_pos (alphaBar_pos hα T_F) (alphaBar_pos hα T_F1)
  rw [← sub_pos, sigmaTotSq_sub_ideal_var hα]
  refine mul_pos hratio_pos ?_
  have h1 : (1 - γ ^ 2) * (1 - alphaBar α T_F1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hγ) (one_sub_alphaBar_nonneg hα T_F1)
  have h2 : 0 < σ_ch ^ 2 := sq_pos_of_ne_zero hσ
  linarith

/-- **Remark 3 (Necessity of $T_B > T_F$ additional denoising steps)** (Section III-C,
lines 393–398, Eq. (17)): whenever the accumulated total variance satisfies
$\sigma_{\mathrm{tot}}^2 > 1 - \bar{\alpha}_{T_F}$ and the number of reverse denoising steps $T_B$
is selected so that its noise schedule level $1 - \bar{\alpha}_{T_B}$ covers
$\sigma_{\mathrm{tot}}^2$ ($1 - \bar{\alpha}_{T_B} \ge \sigma_{\mathrm{tot}}^2$), the number of
denoising steps necessarily satisfies $T_B > T_F$. -/
theorem remark_three_denoising_steps_gt_forward_steps {α : ℕ → ℝ} (hα : IsNoiseSchedule α)
    {T_F1 T_F T_B : ℕ} {γ σ_ch : ℝ}
    (hexcess : 1 - alphaBar α T_F < sigmaTotSq α T_F1 T_F γ σ_ch)
    (hmatch : sigmaTotSq α T_F1 T_F γ σ_ch ≤ 1 - alphaBar α T_B) :
    T_F < T_B :=
  (strictMono_one_sub_alphaBar hα).lt_iff_lt.mp (lt_of_lt_of_le hexcess hmatch)

end RemarksAndAblation

/-! ### Section IV: Concrete Intended-Domain Non-Vacuity Benchmark -/

section Benchmark

/-- Concrete monotone diffusion noise schedule $\alpha_t = \frac{1}{t + 2} \in (0, 1)$ used to
instantiate and verify all hypotheses of Section II, Section III, Proposition 1, Remarks 1–3,
and the Section IV simulation parameters ($T_{F,1} = 5$, $T_{F,2} = 5$, $T_F = 10$, $T_B = 15$,
$\mathrm{BCR} = 1/96$). -/
noncomputable def benchmarkNoiseSchedule (t : ℕ) : ℝ :=
  1 / ((t : ℝ) + 2)

lemma benchmarkNoiseSchedule_def (t : ℕ) :
    benchmarkNoiseSchedule t = 1 / ((t : ℝ) + 2) := rfl

/-- `benchmarkNoiseSchedule` satisfies `IsNoiseSchedule` ($\alpha_t \in (0, 1)$ for all
$t \ge 1$). -/
theorem isNoiseSchedule_benchmarkNoiseSchedule :
    IsNoiseSchedule benchmarkNoiseSchedule := by
  intro t ht
  rw [benchmarkNoiseSchedule_def]
  have ht' : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  constructor
  · positivity
  · rw [div_lt_iff₀ (by linarith)]
    linarith

/-- `benchmarkNoiseSchedule` satisfies `IsMonotoneNoiseSchedule` ($\alpha_t \in (0, 1)$ and
$\alpha_0 > \alpha_1 > \alpha_2 > \cdots$). -/
theorem isMonotoneNoiseSchedule_benchmarkNoiseSchedule :
    IsMonotoneNoiseSchedule benchmarkNoiseSchedule := by
  refine ⟨isNoiseSchedule_benchmarkNoiseSchedule, ?_⟩
  intro a b hab
  rw [benchmarkNoiseSchedule_def, benchmarkNoiseSchedule_def]
  have ha : 0 < (a : ℝ) + 2 := by positivity
  have hab' : (a : ℝ) + 2 < (b : ℝ) + 2 := by
    have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    linarith
  exact one_div_lt_one_div_of_lt ha hab'

/-- Concrete non-degenerate latent vector $\bm{z}_0 \in \mathbb{R}^{2 \times 2}$
(`EuclideanSpace ℝ (Fin (2 * 2))`) with all coordinates equal to $1$, satisfying
$\bm{z}_0 \ne 0$. -/
noncomputable def benchmarkLatent : EuclideanSpace ℝ (Fin (2 * 2)) :=
  toLp 2 (fun _ : Fin (2 * 2) ↦ (1 : ℝ))

theorem benchmarkLatent_ne_zero : benchmarkLatent ≠ 0 := by
  intro h
  have h0 : (benchmarkLatent : Fin (2 * 2) → ℝ) 0 = 0 := by
    rw [h]
    rfl
  change (1 : ℝ) = 0 at h0
  norm_num at h0

/-- Concrete non-degenerate instantiation of `PretrainedDiffusionSemCom` on $8 \times 8$ RGB
images (`RGBImage 8 8`) and $4$-dimensional real latent vectors (`EuclideanSpace ℝ (Fin (2 * 2))`)
used to verify end-to-end execution of Algorithm 1 with the predefined
prompt `"High quality, High res, 8K"`. -/
noncomputable def benchmarkSemComSystem :
    PretrainedDiffusionSemCom String (RGBImage 8 8)
      (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin (2 * 2))) where
  clip c := toLp 2 (fun _ : Fin 4 ↦ (c.length : ℝ))
  imageEncoder x := toLp 2 (fun j : Fin (2 * 2) ↦ x 0 ⟨j.1, by omega⟩ 0)
  unet z t s := ((1 / ((t : ℝ) + 1)) • z) + ((1 / ((t : ℝ) + 2)) • s)
  imageDecoder z := fun _ i _ ↦ if h : i.1 < 4 then z ⟨i.1, h⟩ else 0

/-- Joint verification of the paper's simulation setting (Section IV-A, lines 412–415, and
Section IV-C, Table II):
1. With $k = 2$ complex symbols and an $8 \times 8$ RGB image ($N = 3 \times 8 \times 8 = 192$),
   the bandwidth compression ratio is $\mathrm{BCR} = 1 / 96$.
2. The normalized latent `normalizeLatent 2 benchmarkLatent` satisfies the unit average power
   constraint in both real and complex channel symbol representations.
3. Proposition 1 holds on `EuclideanSpace ℝ (Fin (2 * 2))` for $T_{F,1} = 5$, $T_{F,2} = 5$
   ($T_F = 10$), $\gamma = 1$, and $\sigma_{\mathrm{ch}} = 1/2$.
4. The split $(5, 5)$ configuration strictly reduces channel noise variance compared to $(10, 0)$,
   and under unit gain $\gamma = 1$ the total variance strictly exceeds $1 - \bar{\alpha}_{10}$.
5. End-to-end Algorithm 1 execution `proposedGenSemComWithPrompt benchmarkSemComSystem` with prompt
   `"High quality, High res, 8K"` satisfies noiseless split forward consistency. -/
theorem benchmark_system_verification :
    bandwidthCompressionRatio 2 8 8 = 1 / 96 ∧
    (1 / (2 * (2 : ℝ))) * ‖normalizeLatent 2 benchmarkLatent‖ ^ 2 = 1 ∧
    splitForwardDiffusionLaw benchmarkNoiseSchedule 5 5 1 (1 / 2) benchmarkLatent =
      isotropicGaussian
        ((1 * √(alphaBar benchmarkNoiseSchedule (5 + 5))) • benchmarkLatent)
        (sigmaEpsSq benchmarkNoiseSchedule 5 (5 + 5) 1 +
          sigmaNSq benchmarkNoiseSchedule 5 (5 + 5) (1 / 2)) ∧
    sigmaNSq benchmarkNoiseSchedule 5 (5 + 5) (1 / 2) <
      sigmaNSq benchmarkNoiseSchedule 10 (10 + 0) (1 / 2) ∧
    1 - alphaBar benchmarkNoiseSchedule (5 + 5) <
      sigmaTotSq benchmarkNoiseSchedule 5 (5 + 5) 1 (1 / 2) ∧
    ∀ x : RGBImage 8 8,
      receiverForwardStage benchmarkSemComSystem benchmarkNoiseSchedule 5 5
          (benchmarkSemComSystem.clip "High quality, High res, 8K")
          (awgnChannelTransmit
            (transmitterStage benchmarkSemComSystem benchmarkNoiseSchedule 5 1
              (benchmarkSemComSystem.clip "High quality, High res, 8K") x) 0) =
        ddimInversionSteps benchmarkNoiseSchedule benchmarkSemComSystem.unet
          (benchmarkSemComSystem.clip "High quality, High res, 8K") 0 (5 + 5)
          (benchmarkSemComSystem.imageEncoder x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bandwidthCompressionRatio_eq_one_div_ninety_six (by decide) rfl
  · exact average_real_power_normalizeLatent_eq_one (by decide) benchmarkLatent_ne_zero
  · exact proposition_one isNoiseSchedule_benchmarkNoiseSchedule 5 5 1 (1 / 2) benchmarkLatent
  · exact ablation_split_five_five_lt_ten_zero isNoiseSchedule_benchmarkNoiseSchedule (by norm_num)
  · exact remark_three_sigmaTotSq_gt_ideal_var isNoiseSchedule_benchmarkNoiseSchedule 5 (5 + 5)
      (by norm_num) (by norm_num)
  · intro x
    exact receiverForwardStage_transmitterStage_noiseless benchmarkSemComSystem
      benchmarkNoiseSchedule 5 5 (benchmarkSemComSystem.clip "High quality, High res, 8K") x

end Benchmark

end Papers.arxiv_2505_01209
