module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Luo, "PDESpectralRefiner: Achieving More
   Accurate Long Rollouts with Spectral Adjustment", arXiv:2506.10711 (v2),
   https://arxiv.org/abs/2506.10711. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Spectral Schedules, Blurring Forward Process, and Rollout Objectives

Formalizes the foundational PDE forward-modeling rollout definitions, variance-preserving DDPM
noise schedules, blurring diffusion schedules, spectral amplitude scaling, elliptic radius, and
frequency-dependent signal-to-noise ratio (SNR) analysis from Sections 3–5 of Li Luo,
*PDESpectralRefiner: Achieving More Accurate Long Rollouts with Spectral Adjustment*
(`arXiv:2506.10711v2`).

## Main declarations

* `Papers.arxiv_2506_10711.rolloutIterate`, `Papers.arxiv_2506_10711.oneStepMseLoss`,
  `Papers.arxiv_2506_10711.unrolledMseLoss`: autoregressive PDE forward rollout and one-step /
  unrolled mean-squared error objectives.
* `Papers.arxiv_2506_10711.IsVariancePreserving`: variance-preserving condition
  $\alpha^2 + \sigma^2 = 1$.
* `Papers.arxiv_2506_10711.expNoiseSigma`, `Papers.arxiv_2506_10711.expNoiseAlpha`:
  exponential noise schedule $\sigma_t = \sigma_0^{1-t}$ and $\alpha_t = \sqrt{1 - \sigma_t^2}$.
* `Papers.arxiv_2506_10711.blurTauSin4`, `Papers.arxiv_2506_10711.blurTauCos2`,
  `Papers.arxiv_2506_10711.blurTauSin2`: polynomial-trigonometric blurring schedules $\tau_t$.
* `Papers.arxiv_2506_10711.downwardScale`, `Papers.arxiv_2506_10711.upwardScale`,
  `Papers.arxiv_2506_10711.dampedDownwardScale`: per-mode spectral scaling factors $d_t(k)$.
* `Papers.arxiv_2506_10711.spectralForward`, `Papers.arxiv_2506_10711.ellipticRadius`,
  `Papers.arxiv_2506_10711.spectralSnr`: spectral forward corruption, modewise elliptic
  radius $r_t(k) = \sqrt{\alpha_t^2 e^{-2\Lambda_k \tau_t} + \sigma_t^2}$, and signal-to-noise
  amplitude ratio.
* `Papers.arxiv_2506_10711.ddpmPosteriorVar`, `Papers.arxiv_2506_10711.ddpmPosteriorMean`:
  exact DDPM reverse posterior variance and mean.

## Source correspondence

* `aaai25.tex` (Section 3.1, lines 346–361, and Table 1,
  line 645): `rolloutIterate`, `oneStepMseLoss`, `unrolledMseLoss`, `unrolledMseLoss_succ`.
* `aaai25.tex` (Section 3.2, lines 363–409):
  `IsVariancePreserving`, `isVariancePreserving_cos_sin`, `ddpmPosteriorVar`,
  `ddpmPosteriorMean`.
* `aaai25.tex` (Sections 3.3 & 4, lines 417–491,
  507–516, 547–604, 797): `expNoiseSigma`, `expNoiseAlpha`, `blurTauSin4`, `blurTauCos2`,
  `blurTauSin2`, `downwardScale`, `upwardScale`, `dampedDownwardScale`, `spectralForward`,
  `ellipticRadius`, `ellipticRadius_zero_lambda`, `spectralSnr`,
  `spectralSnr_downward_lt_ddpm`, `spectralSnr_upward_gt_ddpm`, `spectralSnr_downward_anti`,
  `spectralSnr_upward_mono`, `norm_smul_spectralScale`, `arg_smul_spectralScale`.
-/

public section

namespace Papers.arxiv_2506_10711

open Real

/-! ### Autoregressive PDE Forward Rollout & MSE Objectives -/

section Rollout

variable {U : Type*}

/-- Multi-step autoregressive PDE forward rollout: starting from `u₀` at step `0`, repeatedly
applies the one-step surrogate `stepModel k` for `k = 0, 1, ..., n - 1`. -/
def rolloutIterate (stepModel : ℕ → U → U) (u₀ : U) : ℕ → U
  | 0 => u₀
  | n + 1 => stepModel n (rolloutIterate stepModel u₀ n)

/-- Definitional unfolding of `rolloutIterate`. -/
theorem rolloutIterate_def (stepModel : ℕ → U → U) (u₀ : U) :
    rolloutIterate stepModel u₀ = fun
      | 0 => u₀
      | n + 1 => stepModel n (rolloutIterate stepModel u₀ n) := by
  ext n; cases n <;> rfl

@[simp]
theorem rolloutIterate_zero (stepModel : ℕ → U → U) (u₀ : U) :
    rolloutIterate stepModel u₀ 0 = u₀ := by rfl

@[simp]
theorem rolloutIterate_succ (stepModel : ℕ → U → U) (u₀ : U) (n : ℕ) :
    rolloutIterate stepModel u₀ (n + 1) = stepModel n (rolloutIterate stepModel u₀ n) := by rfl

/-- Autonomous rollout when the forward surrogate `Φ : U → U` is time-independent. -/
theorem rolloutIterate_autonomous (Φ : U → U) (u₀ : U) (n : ℕ) :
    rolloutIterate (fun _ ↦ Φ) u₀ n = Φ^[n] u₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rolloutIterate_succ, ih, Function.iterate_succ_apply']

/-- Exact trajectory recovery when `stepModel` agrees with the ground-truth trajectory `uTrue`
at every step. -/
theorem rolloutIterate_eq_of_exact {stepModel : ℕ → U → U} {uTrue : ℕ → U}
    (hstep : ∀ k, stepModel k (uTrue k) = uTrue (k + 1)) (n : ℕ) :
    rolloutIterate stepModel (uTrue 0) n = uTrue n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rolloutIterate_succ, ih, hstep n]

/-- One-step mean-squared error loss between predicted state `uPred` and reference state `uRef`
in a normed state space. -/
def oneStepMseLoss {E : Type*} [NormedAddCommGroup E] (uPred uRef : E) : ℝ :=
  ‖uPred - uRef‖ ^ 2

theorem oneStepMseLoss_def {E : Type*} [NormedAddCommGroup E] (uPred uRef : E) :
    oneStepMseLoss uPred uRef = ‖uPred - uRef‖ ^ 2 := by rfl

@[simp]
theorem oneStepMseLoss_self {E : Type*} [NormedAddCommGroup E] (u : E) :
    oneStepMseLoss u u = 0 := by
  simp [oneStepMseLoss]

theorem oneStepMseLoss_nonneg {E : Type*} [NormedAddCommGroup E] (uPred uRef : E) :
    0 ≤ oneStepMseLoss uPred uRef := sq_nonneg _

theorem oneStepMseLoss_eq_zero_iff {E : Type*} [NormedAddCommGroup E] (uPred uRef : E) :
    oneStepMseLoss uPred uRef = 0 ↔ uPred = uRef := by
  simp [oneStepMseLoss, sub_eq_zero]

/-- Unrolled multi-step mean-squared error loss accumulated over horizon `T` steps
`k = 1, ..., T` of an autoregressive rollout starting from `uTrue 0`. -/
noncomputable def unrolledMseLoss {E : Type*} [NormedAddCommGroup E]
    (stepModel : ℕ → E → E) (uTrue : ℕ → E) (T : ℕ) : ℝ :=
  ∑ k ∈ Finset.range T, oneStepMseLoss (rolloutIterate stepModel (uTrue 0) (k + 1)) (uTrue (k + 1))

theorem unrolledMseLoss_def {E : Type*} [NormedAddCommGroup E]
    (stepModel : ℕ → E → E) (uTrue : ℕ → E) (T : ℕ) :
    unrolledMseLoss stepModel uTrue T =
      ∑ k ∈ Finset.range T,
        oneStepMseLoss (rolloutIterate stepModel (uTrue 0) (k + 1)) (uTrue (k + 1)) := by rfl

@[simp]
theorem unrolledMseLoss_zero {E : Type*} [NormedAddCommGroup E]
    (stepModel : ℕ → E → E) (uTrue : ℕ → E) :
    unrolledMseLoss stepModel uTrue 0 = 0 := by
  simp [unrolledMseLoss]

theorem unrolledMseLoss_succ {E : Type*} [NormedAddCommGroup E]
    (stepModel : ℕ → E → E) (uTrue : ℕ → E) (T : ℕ) :
    unrolledMseLoss stepModel uTrue (T + 1) =
      unrolledMseLoss stepModel uTrue T +
        oneStepMseLoss (rolloutIterate stepModel (uTrue 0) (T + 1)) (uTrue (T + 1)) := by
  simp [unrolledMseLoss, Finset.sum_range_succ]

theorem unrolledMseLoss_nonneg {E : Type*} [NormedAddCommGroup E]
    (stepModel : ℕ → E → E) (uTrue : ℕ → E) (T : ℕ) :
    0 ≤ unrolledMseLoss stepModel uTrue T :=
  Finset.sum_nonneg fun _ _ ↦ oneStepMseLoss_nonneg _ _

end Rollout

/-! ### Variance-Preserving Schedules & Blurring Schedules -/

/-- Variance-preserving diffusion schedule condition $\alpha^2 + \sigma^2 = 1$. -/
@[expose]
def IsVariancePreserving (α σ : ℝ) : Prop :=
  α ^ 2 + σ ^ 2 = 1

theorem isVariancePreserving_def (α σ : ℝ) :
    IsVariancePreserving α σ ↔ α ^ 2 + σ ^ 2 = 1 := Iff.rfl

/-- Trigonometric parameterization $\alpha = \cos \phi$, $\sigma = \sin \phi$ is variance-preserving
for every angle $\phi \in \mathbb{R}$. -/
@[simp]
theorem isVariancePreserving_cos_sin (φ : ℝ) :
    IsVariancePreserving (Real.cos φ) (Real.sin φ) :=
  Real.cos_sq_add_sin_sq φ

theorem isVariancePreserving_arctan {α σ : ℝ} (hvp : IsVariancePreserving α σ) (hα : 0 < α) :
    Real.cos (Real.arctan (σ / α)) = α ∧ Real.sin (Real.arctan (σ / α)) = σ := by
  have hvp' : α ^ 2 + σ ^ 2 = 1 := hvp
  have h1 : 1 + (σ / α) ^ 2 = 1 / α ^ 2 := by
    field_simp [hα.ne']
    linarith
  have hsqrt : Real.sqrt (1 + (σ / α) ^ 2) = 1 / α := by
    rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq hα.le]
  refine ⟨?_, ?_⟩
  · rw [Real.cos_arctan, hsqrt]
    field_simp [hα.ne']
  · rw [Real.sin_arctan, hsqrt]
    field_simp [hα.ne']

/-- Exponential noise schedule $\sigma_t = \sigma_0^{1 - t}$ (where $\sigma_0 \in (0, 1)$ is the
minimum noise standard deviation at $t = 0$ and $\sigma_1 = 1$). -/
noncomputable def expNoiseSigma (σ₀ t : ℝ) : ℝ :=
  σ₀ ^ (1 - t)

theorem expNoiseSigma_def (σ₀ t : ℝ) : expNoiseSigma σ₀ t = σ₀ ^ (1 - t) := by rfl

@[simp]
theorem expNoiseSigma_zero (σ₀ : ℝ) : expNoiseSigma σ₀ 0 = σ₀ := by
  simp [expNoiseSigma]

@[simp]
theorem expNoiseSigma_one (σ₀ : ℝ) : expNoiseSigma σ₀ 1 = 1 := by
  simp [expNoiseSigma]

theorem expNoiseSigma_pos {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (t : ℝ) : 0 < expNoiseSigma σ₀ t :=
  Real.rpow_pos_of_pos hσ₀ (1 - t)

theorem expNoiseSigma_lt_one {σ₀ t : ℝ} (hσ₀ : 0 < σ₀) (hσ₀1 : σ₀ < 1) (ht : t < 1) :
    expNoiseSigma σ₀ t < 1 :=
  Real.rpow_lt_one hσ₀.le hσ₀1 (sub_pos.mpr ht)

/-- Complementary signal coefficient $\alpha_t = \sqrt{1 - \sigma_t^2}$ paired with the
exponential noise schedule $\sigma_t = \sigma_0^{1 - t}$. -/
noncomputable def expNoiseAlpha (σ₀ t : ℝ) : ℝ :=
  Real.sqrt (1 - expNoiseSigma σ₀ t ^ 2)

theorem expNoiseAlpha_def (σ₀ t : ℝ) :
    expNoiseAlpha σ₀ t = Real.sqrt (1 - expNoiseSigma σ₀ t ^ 2) := by rfl

@[simp]
theorem expNoiseAlpha_one (σ₀ : ℝ) : expNoiseAlpha σ₀ 1 = 0 := by
  simp [expNoiseAlpha]

theorem expNoiseAlpha_pos {σ₀ t : ℝ} (hσ₀ : 0 < σ₀) (hσ₀1 : σ₀ < 1) (ht : t < 1) :
    0 < expNoiseAlpha σ₀ t := by
  rw [expNoiseAlpha_def, Real.sqrt_pos]
  have hs0 : 0 < expNoiseSigma σ₀ t := expNoiseSigma_pos hσ₀ t
  have hs1 : expNoiseSigma σ₀ t < 1 := expNoiseSigma_lt_one hσ₀ hσ₀1 ht
  nlinarith

theorem isVariancePreserving_expNoise {σ₀ t : ℝ} (hσ₀ : 0 < σ₀) (hσ₀1 : σ₀ ≤ 1) (ht : t ≤ 1) :
    IsVariancePreserving (expNoiseAlpha σ₀ t) (expNoiseSigma σ₀ t) := by
  rw [IsVariancePreserving, expNoiseAlpha_def, Real.sq_sqrt]
  · ring
  · have hs0 : 0 ≤ expNoiseSigma σ₀ t := (expNoiseSigma_pos hσ₀ t).le
    have hs1 : expNoiseSigma σ₀ t ≤ 1 := Real.rpow_le_one hσ₀.le hσ₀1 (sub_nonneg.mpr ht)
    nlinarith

/-- Default quartic-sine blurring schedule $\tau_t = \frac{\sigma_B^2}{2} \sin^4(\frac{\pi t}{2})$
(Equations in Sections 3.3 and 4 of `arXiv:2506.10711v2`). -/
noncomputable def blurTauSin4 (σB t : ℝ) : ℝ :=
  σB ^ 2 / 2 * Real.sin (Real.pi * t / 2) ^ 4

theorem blurTauSin4_def (σB t : ℝ) :
    blurTauSin4 σB t = σB ^ 2 / 2 * Real.sin (Real.pi * t / 2) ^ 4 := by rfl

@[simp]
theorem blurTauSin4_zero (σB : ℝ) : blurTauSin4 σB 0 = 0 := by
  simp [blurTauSin4]

@[simp]
theorem blurTauSin4_one (σB : ℝ) : blurTauSin4 σB 1 = σB ^ 2 / 2 := by
  simp [blurTauSin4]

theorem blurTauSin4_nonneg (σB t : ℝ) : 0 ≤ blurTauSin4 σB t := by
  rw [blurTauSin4_def]
  positivity

/-- Cosine-squared blurring schedule $\tau_t = \frac{\sigma_B^2}{2} \cos^2(\frac{\pi t}{2})$,
vanishing at $t = 1$ so the initial refinement step recovers the standard MSE objective. -/
noncomputable def blurTauCos2 (σB t : ℝ) : ℝ :=
  σB ^ 2 / 2 * Real.cos (Real.pi * t / 2) ^ 2

theorem blurTauCos2_def (σB t : ℝ) :
    blurTauCos2 σB t = σB ^ 2 / 2 * Real.cos (Real.pi * t / 2) ^ 2 := by rfl

@[simp]
theorem blurTauCos2_zero (σB : ℝ) : blurTauCos2 σB 0 = σB ^ 2 / 2 := by
  simp [blurTauCos2]

@[simp]
theorem blurTauCos2_one (σB : ℝ) : blurTauCos2 σB 1 = 0 := by
  simp [blurTauCos2]

theorem blurTauCos2_nonneg (σB t : ℝ) : 0 ≤ blurTauCos2 σB t := by
  rw [blurTauCos2_def]
  positivity

/-- Sine-squared blurring schedule $\tau_t = \frac{\sigma_B^2}{2} \sin^2(\frac{\pi t}{2})$
(Section 4.1 of `arXiv:2506.10711v2`). -/
noncomputable def blurTauSin2 (σB t : ℝ) : ℝ :=
  σB ^ 2 / 2 * Real.sin (Real.pi * t / 2) ^ 2

theorem blurTauSin2_def (σB t : ℝ) :
    blurTauSin2 σB t = σB ^ 2 / 2 * Real.sin (Real.pi * t / 2) ^ 2 := by rfl

@[simp]
theorem blurTauSin2_zero (σB : ℝ) : blurTauSin2 σB 0 = 0 := by
  simp [blurTauSin2]

@[simp]
theorem blurTauSin2_one (σB : ℝ) : blurTauSin2 σB 1 = σB ^ 2 / 2 := by
  simp [blurTauSin2]

theorem blurTauSin2_nonneg (σB t : ℝ) : 0 ≤ blurTauSin2 σB t := by
  rw [blurTauSin2_def]
  positivity

/-! ### Per-Mode Spectral Scaling, Forward Corruption & Elliptic Radius -/

/-- Downward spectral scaling factor $d_t^{\downarrow}(\Lambda, \tau) = \exp(-\Lambda \tau)$, which
attenuates high frequencies more rapidly during the forward diffusion process. -/
noncomputable def downwardScale (Λ τ : ℝ) : ℝ :=
  Real.exp (-Λ * τ)

theorem downwardScale_def (Λ τ : ℝ) : downwardScale Λ τ = Real.exp (-Λ * τ) := by rfl

@[simp]
theorem downwardScale_zero_lambda (τ : ℝ) : downwardScale 0 τ = 1 := by
  simp [downwardScale]

@[simp]
theorem downwardScale_zero_tau (Λ : ℝ) : downwardScale Λ 0 = 1 := by
  simp [downwardScale]

theorem downwardScale_pos (Λ τ : ℝ) : 0 < downwardScale Λ τ :=
  Real.exp_pos _

theorem downwardScale_le_one {Λ τ : ℝ} (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ) :
    downwardScale Λ τ ≤ 1 := by
  rw [downwardScale_def, Real.exp_le_one_iff]
  nlinarith

theorem downwardScale_lt_one {Λ τ : ℝ} (hΛ : 0 < Λ) (hτ : 0 < τ) :
    downwardScale Λ τ < 1 := by
  rw [downwardScale_def, Real.exp_lt_one_iff]
  nlinarith

/-- Upward spectral scaling factor $d_t^{\uparrow}(\Lambda, \tau) = \exp(\Lambda \tau)$, which
preserves high-frequency components when fewer refinement steps are used. -/
noncomputable def upwardScale (Λ τ : ℝ) : ℝ :=
  Real.exp (Λ * τ)

theorem upwardScale_def (Λ τ : ℝ) : upwardScale Λ τ = Real.exp (Λ * τ) := by rfl

@[simp]
theorem upwardScale_zero_lambda (τ : ℝ) : upwardScale 0 τ = 1 := by
  simp [upwardScale]

@[simp]
theorem upwardScale_zero_tau (Λ : ℝ) : upwardScale Λ 0 = 1 := by
  simp [upwardScale]

theorem upwardScale_pos (Λ τ : ℝ) : 0 < upwardScale Λ τ :=
  Real.exp_pos _

theorem one_lt_upwardScale {Λ τ : ℝ} (hΛ : 0 < Λ) (hτ : 0 < τ) :
    1 < upwardScale Λ τ := by
  rw [upwardScale_def, Real.one_lt_exp_iff]
  nlinarith

theorem downwardScale_mul_upwardScale (Λ τ : ℝ) :
    downwardScale Λ τ * upwardScale Λ τ = 1 := by
  rw [downwardScale_def, upwardScale_def, ← Real.exp_add]
  simp

/-- Damped blurring factor $d_t = (1 - d_{\min}) \exp(-\Lambda \tau) + d_{\min}$ from Section 3.3
of `arXiv:2506.10711v2`. -/
noncomputable def dampedDownwardScale (dmin Λ τ : ℝ) : ℝ :=
  (1 - dmin) * Real.exp (-Λ * τ) + dmin

theorem dampedDownwardScale_def (dmin Λ τ : ℝ) :
    dampedDownwardScale dmin Λ τ = (1 - dmin) * Real.exp (-Λ * τ) + dmin := by rfl

@[simp]
theorem dampedDownwardScale_zero (Λ τ : ℝ) :
    dampedDownwardScale 0 Λ τ = downwardScale Λ τ := by
  simp [dampedDownwardScale, downwardScale]

@[simp]
theorem dampedDownwardScale_zero_lambda (dmin τ : ℝ) :
    dampedDownwardScale dmin 0 τ = 1 := by
  simp [dampedDownwardScale]

/-- Spectral forward diffusion step
$\mathbf{u}_{\mathbf{z}}(k) =
\alpha d(k) \mathbf{u}_{\mathbf{x}}(k) +
\sigma \mathbf{u}_{\boldsymbol{\epsilon}}(k)$
across frequency modes `k : ι`. -/
def spectralForward {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α σ : ℝ) (d : ι → ℝ) (ux uε : ι → V) (k : ι) : V :=
  (α * d k) • ux k + σ • uε k

theorem spectralForward_def {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α σ : ℝ) (d : ι → ℝ) (ux uε : ι → V) :
    spectralForward α σ d ux uε = fun k ↦ (α * d k) • ux k + σ • uε k := by rfl

@[simp]
theorem spectralForward_apply {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α σ : ℝ) (d : ι → ℝ) (ux uε : ι → V) (k : ι) :
    spectralForward α σ d ux uε k = (α * d k) • ux k + σ • uε k := by rfl

/-- Standard DDPM specialization when $d(k) = 1$ for all modes $k$ ($\Lambda = 0$). -/
theorem spectralForward_ddpm {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α σ : ℝ) (ux uε : ι → V) (k : ι) :
    spectralForward α σ (fun _ ↦ 1) ux uε k = α • ux k + σ • uε k := by
  simp [spectralForward]

/-- Elliptic trajectory radius
$r_t(\Lambda, \tau) = \sqrt{\alpha^2 \exp(-2\Lambda \tau) + \sigma^2}$
for a frequency mode with scaling $\Lambda$ (Section 4.1, `arXiv:2506.10711v2`). -/
noncomputable def ellipticRadius (α σ Λ τ : ℝ) : ℝ :=
  Real.sqrt (α ^ 2 * Real.exp (-2 * Λ * τ) + σ ^ 2)

theorem ellipticRadius_def (α σ Λ τ : ℝ) :
    ellipticRadius α σ Λ τ = Real.sqrt (α ^ 2 * Real.exp (-2 * Λ * τ) + σ ^ 2) := by rfl

theorem ellipticRadius_sq (α σ Λ τ : ℝ) :
    ellipticRadius α σ Λ τ ^ 2 = α ^ 2 * Real.exp (-2 * Λ * τ) + σ ^ 2 := by
  rw [ellipticRadius_def, Real.sq_sqrt]
  positivity

theorem ellipticRadius_eq_sqrt_downwardScale (α σ Λ τ : ℝ) :
    ellipticRadius α σ Λ τ = Real.sqrt ((α * downwardScale Λ τ) ^ 2 + σ ^ 2) := by
  rw [ellipticRadius_def, downwardScale_def]
  congr 1
  have hexp : Real.exp (-Λ * τ) ^ 2 = Real.exp (-2 * Λ * τ) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  calc
    α ^ 2 * Real.exp (-2 * Λ * τ) + σ ^ 2
        = α ^ 2 * (Real.exp (-Λ * τ) ^ 2) + σ ^ 2 := by rw [hexp]
    _ = (α * Real.exp (-Λ * τ)) ^ 2 + σ ^ 2 := by ring

theorem ellipticRadius_pos {α σ : ℝ} (hvp : IsVariancePreserving α σ) (Λ τ : ℝ) :
    0 < ellipticRadius α σ Λ τ := by
  rw [ellipticRadius_def, Real.sqrt_pos]
  have h1 : α ^ 2 + σ ^ 2 = 1 := hvp
  have hexp : 0 < Real.exp (-2 * Λ * τ) := Real.exp_pos _
  by_cases hα : α = 0
  · subst hα
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
    linarith
  · have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    nlinarith [mul_pos hα2 hexp, sq_nonneg σ]

/-- Generality check: when $\Lambda = 0$ (or $\tau = 0$), the elliptic radius reduces to the
constant unit radius $r_t = 1$ of standard variance-preserving DDPM. -/
@[simp]
theorem ellipticRadius_zero_lambda {α σ : ℝ} (hvp : IsVariancePreserving α σ) (τ : ℝ) :
    ellipticRadius α σ 0 τ = 1 := by
  have h1 : α ^ 2 + σ ^ 2 = 1 := hvp
  rw [ellipticRadius_def]
  simp [h1]

@[simp]
theorem ellipticRadius_zero_tau {α σ : ℝ} (hvp : IsVariancePreserving α σ) (Λ : ℝ) :
    ellipticRadius α σ Λ 0 = 1 := by
  have h1 : α ^ 2 + σ ^ 2 = 1 := hvp
  rw [ellipticRadius_def]
  simp [h1]

/-! ### Frequency-Dependent Signal-to-Noise Ratio & Phase-Preserving Amplitude Scaling -/

/-- Spectral signal-to-noise amplitude ratio
$\mathrm{SNR}(\alpha, \sigma, d) = \frac{\alpha d}{\sigma}$
for a mode with scaling factor $d$ (Section 4.1 Fourier analysis of `arXiv:2506.10711v2`). -/
noncomputable def spectralSnr (α σ d : ℝ) : ℝ :=
  α * d / σ

theorem spectralSnr_def (α σ d : ℝ) : spectralSnr α σ d = α * d / σ := by rfl

@[simp]
theorem spectralSnr_one (α σ : ℝ) : spectralSnr α σ 1 = α / σ := by
  simp [spectralSnr]

/-- Under downward scaling $d = \exp(-\Lambda \tau)$ with $\Lambda > 0$ and $\tau > 0$, the
signal-to-noise ratio is strictly smaller than the DDPM ratio $\alpha / \sigma$, accelerating
high-frequency destruction during forward diffusion. -/
theorem spectralSnr_downward_lt_ddpm {α σ Λ τ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hΛ : 0 < Λ) (hτ : 0 < τ) :
    spectralSnr α σ (downwardScale Λ τ) < spectralSnr α σ 1 := by
  simp only [spectralSnr_def, mul_one]
  exact div_lt_div_of_pos_right (mul_lt_of_lt_one_right hα (downwardScale_lt_one hΛ hτ)) hσ

/-- Under upward scaling $d = \exp(\Lambda \tau)$ with $\Lambda > 0$ and $\tau > 0$, the
signal-to-noise ratio is strictly larger than the DDPM ratio $\alpha / \sigma$, preserving
high-frequency signal relative to noise. -/
theorem spectralSnr_upward_gt_ddpm {α σ Λ τ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hΛ : 0 < Λ) (hτ : 0 < τ) :
    spectralSnr α σ 1 < spectralSnr α σ (upwardScale Λ τ) := by
  simp only [spectralSnr_def, mul_one]
  exact div_lt_div_of_pos_right (lt_mul_of_one_lt_right hα (one_lt_upwardScale hΛ hτ)) hσ

/-- Monotonicity across frequency modes: for $\Lambda_1 < \Lambda_2$ and $\tau > 0$, downward
blurring assigns strictly lower SNR to higher-frequency mode $\Lambda_2$. -/
theorem spectralSnr_downward_anti {α σ Λ₁ Λ₂ τ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hτ : 0 < τ) (hΛ : Λ₁ < Λ₂) :
    spectralSnr α σ (downwardScale Λ₂ τ) < spectralSnr α σ (downwardScale Λ₁ τ) := by
  simp only [spectralSnr_def, downwardScale_def]
  refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ hα) hσ
  rw [Real.exp_lt_exp]
  nlinarith

/-- Monotonicity across frequency modes: for $\Lambda_1 < \Lambda_2$ and $\tau > 0$, upward
blurring assigns strictly higher SNR to higher-frequency mode $\Lambda_2$. -/
theorem spectralSnr_upward_mono {α σ Λ₁ Λ₂ τ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hτ : 0 < τ) (hΛ : Λ₁ < Λ₂) :
    spectralSnr α σ (upwardScale Λ₁ τ) < spectralSnr α σ (upwardScale Λ₂ τ) := by
  simp only [spectralSnr_def, upwardScale_def]
  refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ hα) hσ
  rw [Real.exp_lt_exp]
  nlinarith

/-- Multiplying a complex Fourier coefficient $z \in \mathbb{C}$ by a positive spectral weight
$d > 0$ scales its modulus by $d$ while leaving its phase $\arg(z)$ unchanged (Section 5.1,
`aaai25.tex:797`). -/
theorem norm_smul_spectralScale {d : ℝ} (hd : 0 < d) (z : ℂ) :
    ‖(d : ℂ) * z‖ = d * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]

theorem arg_smul_spectralScale {d : ℝ} (hd : 0 < d) (z : ℂ) :
    Complex.arg ((d : ℂ) * z) = Complex.arg z :=
  Complex.arg_real_mul z hd

/-! ### Exact DDPM Reverse Posterior Variance and Mean -/

/-- Exact DDPM reverse posterior variance
$\sigma_{t \to s}^2 =
\left(\frac{1}{\sigma_s^2} + \frac{\alpha_{t|s}^2}{\sigma_{t|s}^2}\right)^{-1}$
(inline after Equation (5) in `aaai25.tex:393`). -/
noncomputable def ddpmPosteriorVar (αts σts σs : ℝ) : ℝ :=
  (1 / σs ^ 2 + αts ^ 2 / σts ^ 2)⁻¹

theorem ddpmPosteriorVar_def (αts σts σs : ℝ) :
    ddpmPosteriorVar αts σts σs = (1 / σs ^ 2 + αts ^ 2 / σts ^ 2)⁻¹ := by rfl

theorem ddpmPosteriorVar_eq_div {αts σts σs : ℝ} (hσts : σts ≠ 0) (hσs : σs ≠ 0) :
    ddpmPosteriorVar αts σts σs = σts ^ 2 * σs ^ 2 / (σts ^ 2 + αts ^ 2 * σs ^ 2) := by
  rw [ddpmPosteriorVar_def]
  field_simp [hσts, hσs]

/-- Exact Gaussian Bayesian reverse posterior mean
$\bm{\mu}_{t \to s}(\mathbf{z}_t, \mathbf{x}) =
\sigma_{t \to s}^2 \left(\frac{\alpha_{t|s}}{\sigma_{t|s}^2} \mathbf{z}_t +
\frac{\alpha_s}{\sigma_s^2} \mathbf{x}\right)$
for the Markov transition $q(\mathbf{z}_t \mid \mathbf{z}_s) =
\mathcal{N}(\alpha_{t|s} \mathbf{z}_s, \sigma_{t|s}^2 I)$
and $q(\mathbf{z}_s \mid \mathbf{x}) = \mathcal{N}(\alpha_s \mathbf{x}, \sigma_s^2 I)$. -/
noncomputable def ddpmPosteriorMean {V : Type*} [AddCommGroup V] [Module ℝ V]
    (αts σts αs σs : ℝ) (zt x : V) : V :=
  ddpmPosteriorVar αts σts σs • ((αts / σts ^ 2) • zt + (αs / σs ^ 2) • x)

theorem ddpmPosteriorMean_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (αts σts αs σs : ℝ) (zt x : V) :
    ddpmPosteriorMean αts σts αs σs zt x =
      ddpmPosteriorVar αts σts σs • ((αts / σts ^ 2) • zt + (αs / σs ^ 2) • x) := by rfl

/-- Unbiasedness of the Bayesian posterior mean when
$\mathbf{z}_t = \alpha_{t|s} \alpha_s \mathbf{x}$
and $\sigma_t^2 = \sigma_{t|s}^2 + \alpha_{t|s}^2 \sigma_s^2$:
$\bm{\mu}_{t \to s}(\alpha_{t|s}\alpha_s \mathbf{x}, \mathbf{x}) = \alpha_s \mathbf{x}$. -/
theorem ddpmPosteriorMean_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    {αts σts αs σs : ℝ} (hσts : σts ≠ 0) (hσs : σs ≠ 0) (x : V) :
    ddpmPosteriorMean αts σts αs σs ((αts * αs) • x) x = αs • x := by
  rw [ddpmPosteriorMean_def, ddpmPosteriorVar_eq_div hσts hσs, smul_smul, ← add_smul, smul_smul]
  congr 1
  field_simp [hσts, hσs]
  ring

end Papers.arxiv_2506_10711
