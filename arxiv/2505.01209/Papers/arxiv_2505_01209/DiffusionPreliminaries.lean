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

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2505_01209.SystemModel

/-!
# Generative Diffusion Models: Forward, Reverse, and DDIM Dynamics

This module formalizes the probabilistic and deterministic diffusion dynamics in Section II-B of
Shunpu Tang, Yuanyuan Jia, Qianqian Yang, Ruichen Zhang, Jihong Park, and Dusit Niyato,
*"Enabling Training-Free Semantic Communication Systems with Generative Diffusion Models"*
(`arXiv:2505.01209v3`), covering:

1. **Isotropic Multivariate Gaussian Measures**:
   - `isotropicGaussian μ v = multivariateGaussian μ (v • 1)` on `EuclideanSpace ℝ ι`, together
     with Dirac degeneration at zero variance (`isotropicGaussian_zero`), characteristic function
     (`charFun_isotropicGaussian`), scalar multiplication pushforward
     (`isotropicGaussian_map_smul`), convolution closure (`isotropicGaussian_conv`), and AWGN
     channel law (`awgnChannelLaw`).
2. **Forward Diffusion Process (Eqs. (4)–(5))**:
   - Single-step forward diffusion transition kernel Eq. (4) (`forwardDiffusionKernel`) and
     Markov transition operator (`forwardDiffusionStep`), multi-step forward diffusion
     `forwardDiffusionSteps`, and the closed-form $T_F$-step marginal distribution Eq. (5)
     (`\label{eq:ddpm_forward}`, `ddpm_forward_law`).
3. **Reverse Denoising Process and Training Loss (Eqs. (6)–(8))**:
   - Reverse denoising Gaussian transition Eq. (6) (`\label{eq:reverse_denoising}`,
     `reverseDenoisingKernel`) with predicted mean Eq. (7) (`reverseDenoisingMean`) and noise
     prediction training objective Eq. (8) (`denoisingLossPointwise`, `denoisingLoss`).
4. **DDIM Sampling and Inversion Updates (Eqs. (9)–(10))**:
   - Deterministic DDIM reverse sampling update Eq. (9) (`\label{eq:ddim}`, `ddimSamplingStep`),
     deterministic DDIM forward inversion update Eq. (10) (`\label{eq:ddim_inversion}`,
     `ddimInversionStep`), and their exact algebraic mutual inversion theorems
     (`ddimSamplingStep_ddimInversionStep` and `ddimInversionStep_ddimSamplingStep`).

## Main declarations

- `Papers.arxiv_2505_01209.isotropicGaussian`,
  `Papers.arxiv_2505_01209.isotropicGaussian_map_smul`,
  `Papers.arxiv_2505_01209.isotropicGaussian_conv`,
  `Papers.arxiv_2505_01209.awgnChannelLaw`
- `Papers.arxiv_2505_01209.forwardDiffusionKernel`,
  `Papers.arxiv_2505_01209.forwardDiffusionStep`,
  `Papers.arxiv_2505_01209.forwardDiffusionSteps`,
  `Papers.arxiv_2505_01209.ddpm_forward_law`
- `Papers.arxiv_2505_01209.reverseDenoisingMean`,
  `Papers.arxiv_2505_01209.reverseDenoisingKernel`,
  `Papers.arxiv_2505_01209.denoisingLossPointwise`,
  `Papers.arxiv_2505_01209.denoisingLoss`
- `Papers.arxiv_2505_01209.ddimSamplingStep`,
  `Papers.arxiv_2505_01209.ddimInversionStep`,
  `Papers.arxiv_2505_01209.ddimSamplingStep_ddimInversionStep`,
  `Papers.arxiv_2505_01209.ddimInversionStep_ddimSamplingStep`

## Source correspondence

- Section II-A, Eq. (2) Gaussian channel law: `awgnChannelLaw`, `dirac_conv_awgn`.
- Section II-B, Eq. (4) and `\label{eq:ddpm_forward}` (Eq. (5)): `forwardDiffusionKernel`,
  `forwardDiffusionStep`, `forwardDiffusionSteps`, `ddpm_forward_law`.
- Section II-B, `\label{eq:reverse_denoising}` (Eqs. (6)–(8)): `reverseDenoisingMean`,
  `reverseDenoisingKernel`, `denoisingLossPointwise`, `denoisingLoss`.
- Section II-B, `\label{eq:ddim}` (Eq. (9)) and `\label{eq:ddim_inversion}` (Eq. (10)):
  `ddimSamplingStep`, `ddimInversionStep`, `ddimSamplingStep_ddimInversionStep`,
  `ddimInversionStep_ddimSamplingStep`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp Complex
open scoped RealInnerProductSpace MatrixOrder ENNReal NNReal

namespace Papers.arxiv_2505_01209

/-! ### Isotropic Multivariate Gaussian Measures on `EuclideanSpace ℝ ι` -/

section IsotropicGaussian

private lemma posSemidef_smul_one {ι : Type*} [DecidableEq ι] {v : ℝ} (hv : 0 ≤ v) :
    (v • (1 : Matrix ι ι ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul hv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Isotropic multivariate Gaussian distribution $\mathcal{N}(\bm{\mu}, v \bm{I})$ on
`EuclideanSpace ℝ ι` with mean vector $\bm{\mu}$ and scalar variance $v \ge 0$. -/
noncomputable def isotropicGaussian (μ : EuclideanSpace ℝ ι) (v : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian μ (v • (1 : Matrix ι ι ℝ))

lemma isotropicGaussian_def (μ : EuclideanSpace ℝ ι) (v : ℝ) :
    isotropicGaussian μ v = multivariateGaussian μ (v • (1 : Matrix ι ι ℝ)) := rfl

instance isGaussian_isotropicGaussian (μ : EuclideanSpace ℝ ι) (v : ℝ) :
    IsGaussian (isotropicGaussian μ v) := by
  rw [isotropicGaussian_def]
  infer_instance

instance isProbabilityMeasure_isotropicGaussian (μ : EuclideanSpace ℝ ι) (v : ℝ) :
    IsProbabilityMeasure (isotropicGaussian μ v) :=
  IsGaussian.toIsProbabilityMeasure (isotropicGaussian μ v)

@[simp]
lemma integral_id_isotropicGaussian (μ : EuclideanSpace ℝ ι) (v : ℝ) :
    ∫ x, x ∂(isotropicGaussian μ v) = μ := by
  simp [isotropicGaussian_def]

lemma covarianceBilin_isotropicGaussian {μ : EuclideanSpace ℝ ι} {v : ℝ} (hv : 0 ≤ v)
    (x y : EuclideanSpace ℝ ι) :
    covarianceBilin (isotropicGaussian μ v) x y = v * ⟪x, y⟫ := by
  rw [isotropicGaussian_def, covarianceBilin_multivariateGaussian (posSemidef_smul_one hv),
    smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, PiLp.inner_apply, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- At zero variance $v = 0$, the isotropic Gaussian distribution $\mathcal{N}(\bm{\mu}, 0)$
coincides with the Dirac point mass $\delta_{\bm{\mu}}$. -/
@[simp]
theorem isotropicGaussian_zero (μ : EuclideanSpace ℝ ι) :
    isotropicGaussian μ 0 = Measure.dirac μ := by
  apply Measure.ext_of_charFun
  ext t
  rw [isotropicGaussian_def, zero_smul,
    charFun_multivariateGaussian Matrix.PosSemidef.zero, charFun_dirac]
  simp [real_inner_comm]

/-- Characteristic function of the isotropic Gaussian distribution
$\mathcal{N}(\bm{\mu}, v \bm{I})$ for $v \ge 0$. -/
theorem charFun_isotropicGaussian {μ : EuclideanSpace ℝ ι} {v : ℝ} (hv : 0 ≤ v)
    (t : EuclideanSpace ℝ ι) :
    charFun (isotropicGaussian μ v) t =
      cexp (⟪t, μ⟫ * I - (v * (t.ofLp ⬝ᵥ t.ofLp) : ℝ) / 2) := by
  rw [isotropicGaussian_def, charFun_multivariateGaussian (posSemidef_smul_one hv),
    smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

/-- Pushing forward an isotropic Gaussian measure $\mathcal{N}(\bm{\mu}, v \bm{I})$ ($v \ge 0$)
by scalar multiplication $x \mapsto c \cdot x$ produces
$\mathcal{N}(c \bm{\mu}, c^2 v \bm{I})$. -/
theorem isotropicGaussian_map_smul (μ : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 ≤ v) (c : ℝ) :
    (isotropicGaussian μ v).map (c • ·) = isotropicGaussian (c • μ) (c ^ 2 * v) := by
  have hcv : 0 ≤ c ^ 2 * v := mul_nonneg (sq_nonneg c) hv
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_smul, charFun_isotropicGaussian hv, charFun_isotropicGaussian hcv]
  congr 1
  have hinner : ⟪c • t, μ⟫ = ⟪t, c • μ⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]
  have hdot : (c • t).ofLp ⬝ᵥ (c • t).ofLp = c ^ 2 * (t.ofLp ⬝ᵥ t.ofLp) := by
    change (c • t.ofLp) ⬝ᵥ (c • t.ofLp) = c ^ 2 * (t.ofLp ⬝ᵥ t.ofLp)
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hinner, hdot]
  push_cast
  ring

/-- The convolution of two isotropic Gaussian distributions
$\mathcal{N}(\bm{\mu}_1, v_1 \bm{I})$ and $\mathcal{N}(\bm{\mu}_2, v_2 \bm{I})$ ($v_1, v_2 \ge 0$)
is the isotropic Gaussian distribution
$\mathcal{N}(\bm{\mu}_1 + \bm{\mu}_2, (v_1 + v_2)\bm{I})$. -/
theorem isotropicGaussian_conv (μ₁ μ₂ : EuclideanSpace ℝ ι) {v₁ v₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    isotropicGaussian μ₁ v₁ ∗ isotropicGaussian μ₂ v₂ =
      isotropicGaussian (μ₁ + μ₂) (v₁ + v₂) := by
  have hv : 0 ≤ v₁ + v₂ := add_nonneg hv₁ hv₂
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_conv, charFun_isotropicGaussian hv₁, charFun_isotropicGaussian hv₂,
    charFun_isotropicGaussian hv, ← Complex.exp_add]
  congr 1
  rw [inner_add_right]
  push_cast
  ring

/-- Pushing forward an isotropic Gaussian measure $\mathcal{N}(\bm{\mu}, v \bm{I})$ by translation
$x \mapsto x + a$ produces $\mathcal{N}(\bm{\mu} + a, v \bm{I})$. -/
theorem isotropicGaussian_map_add_const (μ a : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 ≤ v) :
    (isotropicGaussian μ v).map (· + a) = isotropicGaussian (μ + a) v := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_add_const, charFun_isotropicGaussian hv, charFun_isotropicGaussian hv,
    ← Complex.exp_add]
  congr 1
  rw [inner_add_right, real_inner_comm a t]
  push_cast
  ring

/-- Law of the AWGN channel output $\bm{y} = \bm{z} + \bm{n}$ (Eq. (2)) for a deterministic
transmitted signal $\bm{z}$ and channel noise variance $\sigma_{\mathrm{ch}}^2$:
$\bm{y} \sim \mathcal{N}(\bm{z}, \sigma_{\mathrm{ch}}^2 \bm{I})$. -/
noncomputable def awgnChannelLaw (z : EuclideanSpace ℝ ι) (σ_ch : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  isotropicGaussian z (σ_ch ^ 2)

lemma awgnChannelLaw_def (z : EuclideanSpace ℝ ι) (σ_ch : ℝ) :
    awgnChannelLaw z σ_ch = isotropicGaussian z (σ_ch ^ 2) := rfl

/-- Convolving a point mass $\delta_{\bm{z}}$ with zero-mean AWGN
$\mathcal{N}(0, \sigma_{\mathrm{ch}}^2 \bm{I})$ yields `awgnChannelLaw z σ_ch`. -/
theorem dirac_conv_awgn (z : EuclideanSpace ℝ ι) (σ_ch : ℝ) :
    Measure.dirac z ∗ isotropicGaussian 0 (σ_ch ^ 2) = awgnChannelLaw z σ_ch := by
  rw [← isotropicGaussian_zero z,
    isotropicGaussian_conv z 0 le_rfl (sq_nonneg σ_ch), add_zero, zero_add, awgnChannelLaw_def]

end IsotropicGaussian

/-! ### Section II-B: Forward Diffusion Process (Eqs. (4)–(5)) -/

section ForwardDiffusion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-step forward diffusion transition distribution (Eq. (4)):
$q(\bm{z}_t \mid \bm{z}_{t-1}) =
\mathcal{N}(\sqrt{\alpha_t}\,\bm{z}_{t-1}, (1 - \alpha_t)\bm{I})$. -/
noncomputable def forwardDiffusionKernel (α_t : ℝ) (z : EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  isotropicGaussian (√α_t • z) (1 - α_t)

lemma forwardDiffusionKernel_def (α_t : ℝ) (z : EuclideanSpace ℝ ι) :
    forwardDiffusionKernel α_t z = isotropicGaussian (√α_t • z) (1 - α_t) := rfl

/-- Single-step forward diffusion Markov transition operator on a latent distribution $\nu$,
scaling the state by $\sqrt{\alpha_t}$ and convolving with independent Gaussian noise
$\mathcal{N}(0, (1 - \alpha_t)\bm{I})$ according to Eq. (4). -/
noncomputable def forwardDiffusionStep (α_t : ℝ) (ν : Measure (EuclideanSpace ℝ ι)) :
    Measure (EuclideanSpace ℝ ι) :=
  (ν.map (√α_t • ·)) ∗ isotropicGaussian 0 (1 - α_t)

lemma forwardDiffusionStep_def (α_t : ℝ) (ν : Measure (EuclideanSpace ℝ ι)) :
    forwardDiffusionStep α_t ν = (ν.map (√α_t • ·)) ∗ isotropicGaussian 0 (1 - α_t) := rfl

/-- Applying `forwardDiffusionStep` to a Dirac measure $\delta_{\bm{z}}$ recovers the single-step
transition kernel $q(\bm{z}_t \mid \bm{z}_{t-1} = \bm{z})$ of Eq. (4). -/
theorem forwardDiffusionStep_dirac {α_t : ℝ} (hα₁ : α_t ≤ 1)
    (z : EuclideanSpace ℝ ι) :
    forwardDiffusionStep α_t (Measure.dirac z) = forwardDiffusionKernel α_t z := by
  rw [forwardDiffusionStep_def, ← isotropicGaussian_zero z,
    isotropicGaussian_map_smul z le_rfl (√α_t), mul_zero,
    isotropicGaussian_conv _ _ le_rfl (sub_nonneg.mpr hα₁),
    add_zero, zero_add, forwardDiffusionKernel_def]

/-- Action of a single forward diffusion step (Eq. (4)) with parameter $\alpha_t \in [0, 1]$ on an
isotropic Gaussian distribution $\mathcal{N}(\bm{\mu}, v \bm{I})$ ($v \ge 0$): the resulting
distribution is $\mathcal{N}(\sqrt{\alpha_t}\,\bm{\mu}, (\alpha_t v + (1 - \alpha_t))\bm{I})$. -/
theorem forwardDiffusionStep_isotropicGaussian {α_t : ℝ} (hα₀ : 0 ≤ α_t) (hα₁ : α_t ≤ 1)
    (μ : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 ≤ v) :
    forwardDiffusionStep α_t (isotropicGaussian μ v) =
      isotropicGaussian (√α_t • μ) (α_t * v + (1 - α_t)) := by
  rw [forwardDiffusionStep_def, isotropicGaussian_map_smul μ hv (√α_t),
    Real.sq_sqrt hα₀,
    isotropicGaussian_conv _ _ (mul_nonneg hα₀ hv) (sub_nonneg.mpr hα₁), add_zero]

/-- Multi-step forward diffusion operator applying $k$ consecutive steps of
`forwardDiffusionStep` with schedule parameters $\alpha_{t_0 + 1}, \dots, \alpha_{t_0 + k}$. -/
noncomputable def forwardDiffusionSteps (α : ℕ → ℝ) (t₀ : ℕ) :
    ℕ → Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι)
  | 0, ν => ν
  | k + 1, ν => forwardDiffusionStep (α (t₀ + k + 1)) (forwardDiffusionSteps α t₀ k ν)

@[simp]
lemma forwardDiffusionSteps_zero (α : ℕ → ℝ) (t₀ : ℕ) (ν : Measure (EuclideanSpace ℝ ι)) :
    forwardDiffusionSteps α t₀ 0 ν = ν := rfl

@[simp]
lemma forwardDiffusionSteps_succ (α : ℕ → ℝ) (t₀ k : ℕ) (ν : Measure (EuclideanSpace ℝ ι)) :
    forwardDiffusionSteps α t₀ (k + 1) ν =
      forwardDiffusionStep (α (t₀ + k + 1)) (forwardDiffusionSteps α t₀ k ν) := rfl

/-- Closed-form action of $k$ consecutive forward diffusion steps (starting after step $t_0$) on
any isotropic Gaussian measure $\mathcal{N}(\bm{\mu}, v \bm{I})$ ($v \ge 0$):
with $\beta = \prod_{i = t_0 + 1}^{t_0 + k} \alpha_i$, the resulting distribution is
$\mathcal{N}(\sqrt{\beta}\,\bm{\mu}, (\beta v + (1 - \beta))\bm{I})$. -/
theorem forwardDiffusionSteps_isotropicGaussian {α : ℕ → ℝ} (hα : IsNoiseSchedule α)
    (t₀ k : ℕ) (μ : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 ≤ v) :
    forwardDiffusionSteps α t₀ k (isotropicGaussian μ v) =
      isotropicGaussian (√(alphaProdRange α t₀ k) • μ)
        (alphaProdRange α t₀ k * v + (1 - alphaProdRange α t₀ k)) := by
  induction k with
  | zero =>
    simp
  | succ n ih =>
    have hβ_nonneg : 0 ≤ alphaProdRange α t₀ n := (alphaProdRange_pos hα t₀ n).le
    have hβ_le : alphaProdRange α t₀ n ≤ 1 := alphaProdRange_le_one hα t₀ n
    have hvar_nonneg : 0 ≤ alphaProdRange α t₀ n * v + (1 - alphaProdRange α t₀ n) :=
      add_nonneg (mul_nonneg hβ_nonneg hv) (sub_nonneg.mpr hβ_le)
    have hα_step_nonneg : 0 ≤ α (t₀ + n + 1) := hα.nonneg (by omega)
    have hα_step_le : α (t₀ + n + 1) ≤ 1 := hα.le_one (by omega)
    rw [forwardDiffusionSteps_succ, ih,
      forwardDiffusionStep_isotropicGaussian hα_step_nonneg hα_step_le _ hvar_nonneg]
    congr 1
    · rw [smul_smul, ← Real.sqrt_mul hα_step_nonneg, mul_comm, alphaProdRange_succ]
    · rw [alphaProdRange_succ]
      ring

/-- Closed-form marginal distribution after $T_F$ forward diffusion steps starting from a clean
latent $\bm{z}_0$ (Section II-B, Eq. (5)):
$$\bm{z}_{T_F} \sim \mathcal{N}\bigl(\sqrt{\bar{\alpha}_{T_F}}\,\bm{z}_0,\;
(1 - \bar{\alpha}_{T_F})\bm{I}\bigr).$$ -/
theorem ddpm_forward_law {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T_F : ℕ)
    (z₀ : EuclideanSpace ℝ ι) :
    forwardDiffusionSteps α 0 T_F (Measure.dirac z₀) =
      isotropicGaussian (√(alphaBar α T_F) • z₀) (1 - alphaBar α T_F) := by
  rw [← isotropicGaussian_zero z₀,
    forwardDiffusionSteps_isotropicGaussian hα 0 T_F z₀ le_rfl,
    alphaProdRange_zero_left, mul_zero, zero_add]

end ForwardDiffusion

/-! ### Section II-B: Reverse Denoising Process and Training Loss (Eqs. (6)–(8)) -/

section ReverseDenoisingMean

variable {ι : Type*}

/-- Predicted reverse denoising mean (Section II-B, Eq. (7)):
$$\mu_\omega(\bm{z}_t, t) = \frac{1}{\sqrt{\alpha_t}}\left(\bm{z}_t -
\frac{1 - \alpha_t}{\sqrt{1 - \bar{\alpha}_t}}\,\epsilon_\omega(\bm{z}_t, t)\right).$$ -/
noncomputable def reverseDenoisingMean (α : ℕ → ℝ)
    (ε_ω : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (z_t : EuclideanSpace ℝ ι) (t : ℕ) : EuclideanSpace ℝ ι :=
  (1 / √(α t)) • (z_t - ((1 - α t) / √(1 - alphaBar α t)) • ε_ω z_t t)

lemma reverseDenoisingMean_def (α : ℕ → ℝ)
    (ε_ω : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (z_t : EuclideanSpace ℝ ι) (t : ℕ) :
    reverseDenoisingMean α ε_ω z_t t =
      (1 / √(α t)) • (z_t - ((1 - α t) / √(1 - alphaBar α t)) • ε_ω z_t t) := rfl

end ReverseDenoisingMean

section ReverseDenoisingKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reverse denoising Gaussian transition distribution (Section II-B, Eq. (6)):
$$p_\omega(\bm{z}_{t-1} \mid \bm{z}_t) =
\mathcal{N}\bigl(\mu_\omega(\bm{z}_t, t),\; \Sigma_\omega(\bm{z}_t, t)\bigr).$$ -/
noncomputable def reverseDenoisingKernel (α : ℕ → ℝ)
    (ε_ω : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (covMat : EuclideanSpace ℝ ι → ℕ → Matrix ι ι ℝ)
    (z_t : EuclideanSpace ℝ ι) (t : ℕ) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (reverseDenoisingMean α ε_ω z_t t) (covMat z_t t)

lemma reverseDenoisingKernel_def (α : ℕ → ℝ)
    (ε_ω : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (covMat : EuclideanSpace ℝ ι → ℕ → Matrix ι ι ℝ)
    (z_t : EuclideanSpace ℝ ι) (t : ℕ) :
    reverseDenoisingKernel α ε_ω covMat z_t t =
      multivariateGaussian (reverseDenoisingMean α ε_ω z_t t) (covMat z_t t) := rfl

/-- The mean of the reverse denoising Gaussian distribution $p_\omega(\bm{z}_{t-1} \mid \bm{z}_t)$
(Eq. (6)) equals $\mu_\omega(\bm{z}_t, t)$ (Eq. (7)). -/
@[simp]
theorem integral_id_reverseDenoisingKernel (α : ℕ → ℝ)
    (ε_ω : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (covMat : EuclideanSpace ℝ ι → ℕ → Matrix ι ι ℝ)
    (z_t : EuclideanSpace ℝ ι) (t : ℕ) :
    ∫ x, x ∂(reverseDenoisingKernel α ε_ω covMat z_t t) = reverseDenoisingMean α ε_ω z_t t := by
  simp [reverseDenoisingKernel_def]

end ReverseDenoisingKernel

section DenoisingLoss

variable {ι : Type*} [Fintype ι]

/-- Pointwise squared noise-prediction error $\|\bm{\epsilon} - \epsilon_\omega(\bm{z}_t, t)\|^2$
inside the diffusion training objective (Eq. (8)). -/
noncomputable def denoisingLossPointwise
    (ε_ω : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (z_t ε : EuclideanSpace ℝ ι) (t : ℕ) : ℝ :=
  ‖ε - ε_ω z_t t‖ ^ 2

lemma denoisingLossPointwise_def
    (ε_ω : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (z_t ε : EuclideanSpace ℝ ι) (t : ℕ) :
    denoisingLossPointwise ε_ω z_t ε t = ‖ε - ε_ω z_t t‖ ^ 2 := rfl

theorem denoisingLossPointwise_nonneg
    (ε_ω : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (z_t ε : EuclideanSpace ℝ ι) (t : ℕ) :
    0 ≤ denoisingLossPointwise ε_ω z_t ε t :=
  sq_nonneg _

@[simp]
theorem denoisingLossPointwise_eq_zero_iff
    (ε_ω : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (z_t ε : EuclideanSpace ℝ ι) (t : ℕ) :
    denoisingLossPointwise ε_ω z_t ε t = 0 ↔ ε_ω z_t t = ε := by
  rw [denoisingLossPointwise_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- Expected diffusion noise-prediction loss (Section II-B, Eq. (8)):
$$\mathcal{L}(\omega) = \mathbb{E}_{\bm{z}_0, \bm{\epsilon}, t}\left[
\|\bm{\epsilon} - \epsilon_\omega(\bm{z}_t, t)\|^2\right],$$
where $\bm{z}_t = \sqrt{\bar{\alpha}_t}\bm{z}_0 + \sqrt{1 - \bar{\alpha}_t}\bm{\epsilon}$ under
a joint distribution $\rho$ over $(\bm{z}_0, \bm{\epsilon}, t)$. -/
noncomputable def denoisingLoss (α : ℕ → ℝ)
    (ε_ω : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (ρ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × ℕ)) : ℝ :=
  ∫ sample,
    denoisingLossPointwise ε_ω
      (√(alphaBar α sample.2.2) • sample.1 + √(1 - alphaBar α sample.2.2) • sample.2.1)
      sample.2.1 sample.2.2 ∂ρ

lemma denoisingLoss_def (α : ℕ → ℝ)
    (ε_ω : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (ρ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × ℕ)) :
    denoisingLoss α ε_ω ρ =
      ∫ sample,
        denoisingLossPointwise ε_ω
          (√(alphaBar α sample.2.2) • sample.1 + √(1 - alphaBar α sample.2.2) • sample.2.1)
          sample.2.1 sample.2.2 ∂ρ := rfl

theorem denoisingLoss_nonneg (α : ℕ → ℝ)
    (ε_ω : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (ρ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × ℕ)) :
    0 ≤ denoisingLoss α ε_ω ρ :=
  integral_nonneg fun _ ↦ denoisingLossPointwise_nonneg _ _ _ _

end DenoisingLoss

/-! ### Section II-B: DDIM Sampling and Inversion Updates (Eqs. (9)–(10)) -/

section DDIM

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Deterministic DDIM reverse sampling update step from time $t$ to $t - 1$ (Section II-B,
Eq. (9)):
$$\bm{z}_{t-1} = \sqrt{\alpha_{t-1}}\left(\frac{\bm{z}_t -
\sqrt{1 - \alpha_t}\,\bm{e}}{\sqrt{\alpha_t}}\right) + \sqrt{1 - \alpha_{t-1}}\,\bm{e},$$
where $\bm{e} = \epsilon_\omega(\bm{z}_t, t)$ is the predicted noise. -/
noncomputable def ddimSamplingStep (α_prev α_curr : ℝ) (z_t e : E) : E :=
  (√α_prev / √α_curr) • (z_t - √(1 - α_curr) • e) + √(1 - α_prev) • e

lemma ddimSamplingStep_def (α_prev α_curr : ℝ) (z_t e : E) :
    ddimSamplingStep α_prev α_curr z_t e =
      (√α_prev / √α_curr) • (z_t - √(1 - α_curr) • e) + √(1 - α_prev) • e := rfl

/-- Deterministic DDIM forward inversion update step from time $t$ to $t + 1$ (Section II-B,
Eq. (10)):
$$\bm{z}_{t+1} = \frac{\sqrt{\alpha_{t+1}}}{\sqrt{\alpha_t}}\left(\bm{z}_t -
\sqrt{1 - \alpha_t}\,\bm{e}\right) + \sqrt{1 - \alpha_{t+1}}\,\bm{e},$$
where $\bm{e} = \epsilon_\omega(\bm{z}_t, t, \bm{s})$ is the text-conditioned predicted noise. -/
noncomputable def ddimInversionStep (α_curr α_next : ℝ) (z_t e : E) : E :=
  (√α_next / √α_curr) • (z_t - √(1 - α_curr) • e) + √(1 - α_next) • e

lemma ddimInversionStep_def (α_curr α_next : ℝ) (z_t e : E) :
    ddimInversionStep α_curr α_next z_t e =
      (√α_next / √α_curr) • (z_t - √(1 - α_curr) • e) + √(1 - α_next) • e := rfl

/-- As stated in Section III-A (line 257), the DDIM inversion step (Eq. (10)) is the exact
algebraic inverse of the DDIM sampling step (Eq. (9)): applying `ddimInversionStep α_t α_{t+1}`
followed by `ddimSamplingStep α_t α_{t+1}` with the same noise vector $\bm{e}$ recovers
$\bm{z}_t$ exactly whenever $\alpha_t > 0$ and $\alpha_{t+1} > 0$. -/
theorem ddimSamplingStep_ddimInversionStep {α_t α_next : ℝ}
    (hα_t : 0 < α_t) (hα_next : 0 < α_next) (z_t e : E) :
    ddimSamplingStep α_t α_next (ddimInversionStep α_t α_next z_t e) e = z_t := by
  have hs_t : √α_t ≠ 0 := (Real.sqrt_pos.mpr hα_t).ne'
  have hs_next : √α_next ≠ 0 := (Real.sqrt_pos.mpr hα_next).ne'
  have hmul : (√α_t / √α_next) * (√α_next / √α_t) = 1 := by
    field_simp
  rw [ddimSamplingStep_def, ddimInversionStep_def, add_sub_cancel_right, smul_smul, hmul,
    one_smul, sub_add_cancel]

/-- Conversely, applying `ddimSamplingStep α_t α_{t+1}` followed by
`ddimInversionStep α_t α_{t+1}` with the same noise vector $\bm{e}$ recovers
$\bm{z}_{t+1}$ exactly whenever $\alpha_t > 0$ and $\alpha_{t+1} > 0$. -/
theorem ddimInversionStep_ddimSamplingStep {α_t α_next : ℝ}
    (hα_t : 0 < α_t) (hα_next : 0 < α_next) (z_next e : E) :
    ddimInversionStep α_t α_next (ddimSamplingStep α_t α_next z_next e) e = z_next := by
  have hs_t : √α_t ≠ 0 := (Real.sqrt_pos.mpr hα_t).ne'
  have hs_next : √α_next ≠ 0 := (Real.sqrt_pos.mpr hα_next).ne'
  have hmul : (√α_next / √α_t) * (√α_t / √α_next) = 1 := by
    field_simp
  rw [ddimInversionStep_def, ddimSamplingStep_def, add_sub_cancel_right, smul_smul, hmul,
    one_smul, sub_add_cancel]

end DDIM

end Papers.arxiv_2505_01209
