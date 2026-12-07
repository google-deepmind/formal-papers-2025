module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlos Kazakopoulos, Aris L. Moustakas,
   "Spectral Efficiency Expression for the Non-Linear Schrödinger Channel in the Low Noise Limit
   Using Scattering Data", arXiv:2502.17702 (v1), https://arxiv.org/abs/2502.17702, DOI:
   https://doi.org/10.1103/f58x-rkmh. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm

/-!
# Optical Fiber Channel Model, Rescaling, Sinc Kernel, and Localization Length

Focusing NLSE optical fiber channel model, dimensionless rescaling, algebraic scaling relations,
bandlimited sinc kernel, asymptotic inverse localization length, and Table 1 parameters under
standard Lean axioms.

## Main declarations

* `nlseResidual`, `rescaledNlseResidual`, `rescaledField`, `nlseResidual_rescaledField`,
  `nlseResidual_rescaledField_eq_zero_iff`: dimensional/dimensionless NLSE PDE rescaling.
* `rescaledNoiseVar`, `signalDiffusivity`, `canonicalTimeScale`, `canonicalAmpScale`,
  `canonicalLengthScaleInv`, `canonicalRescaledAmpDist`, `complexDof`, `noiseVarianceFromLoss`,
  `noiseVarianceExp`, and scaling identities.
* `bandlimitedDelta`, `bandlimitedDelta_pos_of_abs_lt`, `bandlimitedDelta_bound_inv_abs`: sinc
  kernel and decay bounds.
* `invLocLength`, `invLocLength_pos`, `invLocLength_eq_of_ne_zero`,
  `tendsto_invLocLength_sub_atTop`: inverse localization length and high-`η` asymptotic.
* `table1Beta2`–`table1Attenuation` and positivity lemmas for Table 1 parameters.

## Source correspondence

Formalized from `nlse_cap_sub_18_02_25.tex` (`arXiv:2502.17702v1`):
Eq. (1), Eq. (3), Eq. (4), Eq. (6), Eq. (47), Section 5, Table 1, lines 159, 166, 175, 178,
194, 531, 569, 595–621.
-/

public section

namespace Papers.arxiv_2502_17702

open Filter
open scoped Topology

/-! ### Dimensional and Rescaled NLSE Operators -/

/-- Dimensional focusing NLSE differential operator `i ∂_z A + (β₂ / 2) ∂_t^2 A + γ |A|^2 A`. -/
noncomputable def nlseResidual (β₂ γ : ℝ) (A : ℝ → ℝ → ℂ) (z t : ℝ) : ℂ :=
  Complex.I * deriv (fun s ↦ A s t) z +
    ((β₂ / 2 : ℝ) : ℂ) * deriv (fun τ ↦ deriv (fun s ↦ A z s) τ) t +
    (γ : ℂ) * (Complex.normSq (A z t) : ℂ) * A z t

/-- Definitional unfolding of `nlseResidual`. -/
theorem nlseResidual_def (β₂ γ : ℝ) (A : ℝ → ℝ → ℂ) (z t : ℝ) :
    nlseResidual β₂ γ A z t = Complex.I * deriv (fun s ↦ A s t) z +
      ((β₂ / 2 : ℝ) : ℂ) * deriv (fun τ ↦ deriv (fun s ↦ A z s) τ) t +
      (γ : ℂ) * (Complex.normSq (A z t) : ℂ) * A z t := by rfl

/-- Reformulation of `nlseResidual` using `‖A z t‖ ^ 2`. -/
theorem nlseResidual_eq_norm_sq (β₂ γ : ℝ) (A : ℝ → ℝ → ℂ) (z t : ℝ) :
    nlseResidual β₂ γ A z t = Complex.I * deriv (fun s ↦ A s t) z +
      ((β₂ / 2 : ℝ) : ℂ) * deriv (fun τ ↦ deriv (fun s ↦ A z s) τ) t +
      (γ : ℂ) * ((‖A z t‖ ^ 2 : ℝ) : ℂ) * A z t := by
  rw [nlseResidual_def, Complex.normSq_eq_norm_sq]

/-- Dimensionless rescaled focusing NLSE operator `i ∂_x u + ∂_τ^2 u + 2 |u|^2 u`. -/
noncomputable def rescaledNlseResidual (u : ℝ → ℝ → ℂ) (x τ : ℝ) : ℂ :=
  Complex.I * deriv (fun s ↦ u s τ) x +
    deriv (fun σ ↦ deriv (fun s ↦ u x s) σ) τ + 2 * (Complex.normSq (u x τ) : ℂ) * u x τ

/-- Definitional unfolding of `rescaledNlseResidual`. -/
theorem rescaledNlseResidual_def (u : ℝ → ℝ → ℂ) (x τ : ℝ) :
    rescaledNlseResidual u x τ = Complex.I * deriv (fun s ↦ u s τ) x +
      deriv (fun σ ↦ deriv (fun s ↦ u x s) σ) τ +
      2 * (Complex.normSq (u x τ) : ℂ) * u x τ := by rfl

/-- Reformulation of `rescaledNlseResidual` using `‖u x τ‖ ^ 2`. -/
theorem rescaledNlseResidual_eq_norm_sq (u : ℝ → ℝ → ℂ) (x τ : ℝ) :
    rescaledNlseResidual u x τ = Complex.I * deriv (fun s ↦ u s τ) x +
      deriv (fun σ ↦ deriv (fun s ↦ u x s) σ) τ +
      2 * ((‖u x τ‖ ^ 2 : ℝ) : ℂ) * u x τ := by
  rw [rescaledNlseResidual_def, Complex.normSq_eq_norm_sq]

/-- Rescaled optical field `A(z, t) = √R * u(z / ℓ, t / t_s)`. -/
noncomputable def rescaledField (R ell ts : ℝ) (u : ℝ → ℝ → ℂ) (z t : ℝ) : ℂ :=
  (√R : ℂ) * u (z / ell) (t / ts)

/-- Definitional unfolding of `rescaledField` as a function. -/
theorem rescaledField_def (R ell ts : ℝ) (u : ℝ → ℝ → ℂ) :
    rescaledField R ell ts u = fun z t ↦ (√R : ℂ) * u (z / ell) (t / ts) := by rfl

/-- Pointwise evaluation of `rescaledField`. -/
@[simp]
theorem rescaledField_apply (R ell ts : ℝ) (u : ℝ → ℝ → ℂ) (z t : ℝ) :
    rescaledField R ell ts u z t = (√R : ℂ) * u (z / ell) (t / ts) := by rfl

private lemma deriv_const_mul_comp_div (c : ℂ) (a x : ℝ) {g : ℝ → ℂ}
    (hg : DifferentiableAt ℝ g (x / a)) :
    deriv (fun s ↦ c * g (s / a)) x = c * ((a⁻¹ : ℂ) * deriv g (x / a)) := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / a) a⁻¹ x := by
    simpa [one_div] using (hasDerivAt_id x).div_const a
  have hcomp := HasDerivAt.scomp x hg.hasDerivAt hdiv
  have hmul : HasDerivAt (fun s ↦ c * g (s / a)) (c * ((a⁻¹ : ℂ) * deriv g (x / a))) x := by
    simpa [Complex.real_smul] using hcomp.const_mul c
  exact hmul.deriv

/-- Exact PDE rescaling identity: under `0 ≤ R`, `ℓ⁻¹ = β₂ / (2 t_s^2)`, `ℓ⁻¹ = γ R / 2`, and
slice differentiability of `u`, the dimensional NLSE residual of `rescaledField R ell ts u`
equals `(ℓ⁻¹ √R)` times `rescaledNlseResidual u (z / ℓ) (t / t_s)`. -/
theorem nlseResidual_rescaledField {β₂ γ R ell ts z t : ℝ} {u : ℝ → ℝ → ℂ}
    (hR : 0 ≤ R) (h_disp : ell⁻¹ = β₂ / (2 * ts ^ 2)) (h_nonlin : ell⁻¹ = γ * R / 2)
    (huz : DifferentiableAt ℝ (fun ξ ↦ u ξ (t / ts)) (z / ell))
    (hut1 : ∀ᶠ τ in 𝓝 (t / ts), DifferentiableAt ℝ (u (z / ell)) τ)
    (hut2 : DifferentiableAt ℝ (deriv (u (z / ell))) (t / ts)) :
    nlseResidual β₂ γ (rescaledField R ell ts u) z t =
      ((ell⁻¹ * √R : ℝ) : ℂ) * rescaledNlseResidual u (z / ell) (t / ts) := by
  have hz : deriv (fun s ↦ rescaledField R ell ts u s t) z =
      (√R : ℂ) * ((ell⁻¹ : ℂ) * deriv (fun ξ ↦ u ξ (t / ts)) (z / ell)) := by
    simpa [rescaledField_apply] using
      deriv_const_mul_comp_div (√R : ℂ) ell z (g := fun ξ ↦ u ξ (t / ts)) huz
  have hev_deriv : (fun s ↦ deriv (fun r ↦ rescaledField R ell ts u z r) s) =ᶠ[𝓝 t]
      fun s ↦ ((√R : ℂ) * (ts⁻¹ : ℂ)) * deriv (u (z / ell)) (s / ts) := by
    filter_upwards [(continuous_id.div_const ts).continuousAt.eventually hut1] with s hs
    simpa [rescaledField_apply, mul_assoc] using
      deriv_const_mul_comp_div (√R : ℂ) ts s (g := u (z / ell)) hs
  have htt : deriv (fun τ ↦ deriv (fun r ↦ rescaledField R ell ts u z r) τ) t =
      ((√R : ℂ) * (ts⁻¹ : ℂ)) * ((ts⁻¹ : ℂ) * deriv (deriv (u (z / ell))) (t / ts)) := by
    rw [hev_deriv.deriv_eq]; exact deriv_const_mul_comp_div ((√R : ℂ) * (ts⁻¹ : ℂ)) ts t hut2
  have hnsq : (Complex.normSq (rescaledField R ell ts u z t) : ℂ) =
      (R : ℂ) * (Complex.normSq (u (z / ell) (t / ts)) : ℂ) := by
    rw [rescaledField_apply, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hR]
    push_cast; ring
  have hdispC : ((β₂ / 2 : ℝ) : ℂ) * (ts⁻¹ : ℂ) * (ts⁻¹ : ℂ) = (ell⁻¹ : ℂ) := by
    exact_mod_cast (show (β₂ / 2) * ts⁻¹ * ts⁻¹ = ell⁻¹ by rw [h_disp]; ring)
  have hnonlinC : 2 * (ell⁻¹ : ℂ) = (γ : ℂ) * (R : ℂ) := by
    exact_mod_cast (show 2 * ell⁻¹ = γ * R by rw [h_nonlin]; ring)
  rw [nlseResidual_def, rescaledNlseResidual_def, hz, htt, hnsq, rescaledField_apply]
  have h2 : ((β₂ / 2 : ℝ) : ℂ) * ((√R : ℂ) * (ts⁻¹ : ℂ) *
      ((ts⁻¹ : ℂ) * deriv (deriv (u (z / ell))) (t / ts))) =
      (ell⁻¹ : ℂ) * (√R : ℂ) * deriv (deriv (u (z / ell))) (t / ts) := by rw [← hdispC]; ring
  have h3 : (γ : ℂ) * ((R : ℂ) * (Complex.normSq (u (z / ell) (t / ts)) : ℂ)) *
      ((√R : ℂ) * u (z / ell) (t / ts)) = (ell⁻¹ : ℂ) * (√R : ℂ) *
      (2 * (Complex.normSq (u (z / ell) (t / ts)) : ℂ) * u (z / ell) (t / ts)) := by
    rw [← mul_assoc (γ : ℂ) (R : ℂ), ← hnonlinC]; ring
  rw [h2, h3]; push_cast; ring

/-- Exact PDE rescaling identity specialized to `C^2` time-slice regularity `ContDiff ℝ 2`. -/
theorem nlseResidual_rescaledField_of_contDiff {β₂ γ R ell ts z t : ℝ} {u : ℝ → ℝ → ℂ}
    (hR : 0 ≤ R) (h_disp : ell⁻¹ = β₂ / (2 * ts ^ 2)) (h_nonlin : ell⁻¹ = γ * R / 2)
    (huz : DifferentiableAt ℝ (fun ξ ↦ u ξ (t / ts)) (z / ell))
    (hut : ContDiff ℝ 2 (u (z / ell))) :
    nlseResidual β₂ γ (rescaledField R ell ts u) z t =
      ((ell⁻¹ * √R : ℝ) : ℂ) * rescaledNlseResidual u (z / ell) (t / ts) :=
  nlseResidual_rescaledField hR h_disp h_nonlin huz
    (Filter.Eventually.of_forall (hut.differentiable (by norm_num)))
    (hut.differentiable_deriv_two (t / ts))

/-- Equivalence of the dimensional and dimensionless homogeneous NLSE equations for positive
amplitude and length scales `0 < R` and `0 < ℓ`. -/
theorem nlseResidual_rescaledField_eq_zero_iff {β₂ γ R ell ts z t : ℝ} {u : ℝ → ℝ → ℂ}
    (hR : 0 < R) (hell : 0 < ell)
    (h_disp : ell⁻¹ = β₂ / (2 * ts ^ 2)) (h_nonlin : ell⁻¹ = γ * R / 2)
    (huz : DifferentiableAt ℝ (fun ξ ↦ u ξ (t / ts)) (z / ell))
    (hut1 : ∀ᶠ τ in 𝓝 (t / ts), DifferentiableAt ℝ (u (z / ell)) τ)
    (hut2 : DifferentiableAt ℝ (deriv (u (z / ell))) (t / ts)) :
    nlseResidual β₂ γ (rescaledField R ell ts u) z t = 0 ↔
      rescaledNlseResidual u (z / ell) (t / ts) = 0 := by
  rw [nlseResidual_rescaledField hR.le h_disp h_nonlin huz hut1 hut2]
  exact mul_eq_zero_iff_left (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (inv_ne_zero hell.ne') (Real.sqrt_pos.mpr hR).ne'))

/-! ### Channel Scaling, Degrees of Freedom, and Noise Variance -/

/-- Rescaled amplifier noise variance `ε^2 = σ^2 / (R * t_s)`. -/
noncomputable def rescaledNoiseVar (σSq R ts : ℝ) : ℝ := σSq / (R * ts)

/-- Definitional unfolding of `rescaledNoiseVar`. -/
theorem rescaledNoiseVar_def (σSq R ts : ℝ) : rescaledNoiseVar σSq R ts = σSq / (R * ts) := by rfl

/-- Normalized signal spectral variance `D = P / (R * B * t_s)` per complex d.o.f. -/
noncomputable def signalDiffusivity (P R B ts : ℝ) : ℝ := P / (R * B * ts)

/-- Definitional unfolding of `signalDiffusivity`. -/
theorem signalDiffusivity_def (P R B ts : ℝ) :
    signalDiffusivity P R B ts = P / (R * B * ts) := by rfl

/-- Canonical rescaling time unit `t_s = β₂ B / (γ P)`. -/
noncomputable def canonicalTimeScale (β₂ γ P B : ℝ) : ℝ := β₂ * B / (γ * P)

/-- Definitional unfolding of `canonicalTimeScale`. -/
theorem canonicalTimeScale_def (β₂ γ P B : ℝ) :
    canonicalTimeScale β₂ γ P B = β₂ * B / (γ * P) := by rfl

/-- Positivity of `canonicalTimeScale` for positive physical parameters. -/
theorem canonicalTimeScale_pos {β₂ γ P B : ℝ}
    (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hP : 0 < P) (hB : 0 < B) :
    0 < canonicalTimeScale β₂ γ P B := by rw [canonicalTimeScale_def]; positivity

/-- Canonical amplitude scale `R = γ P^2 / (β₂ B^2)`. -/
noncomputable def canonicalAmpScale (β₂ γ P B : ℝ) : ℝ := γ * P ^ 2 / (β₂ * B ^ 2)

/-- Definitional unfolding of `canonicalAmpScale`. -/
theorem canonicalAmpScale_def (β₂ γ P B : ℝ) :
    canonicalAmpScale β₂ γ P B = γ * P ^ 2 / (β₂ * B ^ 2) := by rfl

/-- Positivity of `canonicalAmpScale` for positive physical parameters. -/
theorem canonicalAmpScale_pos {β₂ γ P B : ℝ}
    (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hP : 0 < P) (hB : 0 < B) :
    0 < canonicalAmpScale β₂ γ P B := by rw [canonicalAmpScale_def]; positivity

/-- Canonical inverse length scale `ℓ⁻¹ = (γ P)^2 / (2 β₂ B^2)`. -/
noncomputable def canonicalLengthScaleInv (β₂ γ P B : ℝ) : ℝ := (γ * P) ^ 2 / (2 * β₂ * B ^ 2)

/-- Definitional unfolding of `canonicalLengthScaleInv`. -/
theorem canonicalLengthScaleInv_def (β₂ γ P B : ℝ) :
    canonicalLengthScaleInv β₂ γ P B = (γ * P) ^ 2 / (2 * β₂ * B ^ 2) := by rfl

/-- Positivity of `canonicalLengthScaleInv` for positive physical parameters. -/
theorem canonicalLengthScaleInv_pos {β₂ γ P B : ℝ}
    (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hP : 0 < P) (hB : 0 < B) :
    0 < canonicalLengthScaleInv β₂ γ P B := by rw [canonicalLengthScaleInv_def]; positivity

/-- Dimensionless inter-amplifier span length `L_s = L * ℓ⁻¹ = L (γ P)^2 / (2 β₂ B^2)`. -/
noncomputable def canonicalRescaledAmpDist (L β₂ γ P B : ℝ) : ℝ :=
  L * canonicalLengthScaleInv β₂ γ P B

/-- Definitional unfolding of `canonicalRescaledAmpDist`. -/
theorem canonicalRescaledAmpDist_def (L β₂ γ P B : ℝ) :
    canonicalRescaledAmpDist L β₂ γ P B = L * canonicalLengthScaleInv β₂ γ P B := by rfl

/-- Positivity of `canonicalRescaledAmpDist` for positive physical parameters. -/
theorem canonicalRescaledAmpDist_pos {L β₂ γ P B : ℝ}
    (hL : 0 < L) (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hP : 0 < P) (hB : 0 < B) :
    0 < canonicalRescaledAmpDist L β₂ γ P B :=
  mul_pos hL (canonicalLengthScaleInv_pos hβ₂ hγ hP hB)

/-- Number of complex Nyquist degrees of freedom `M = B * T`. -/
def complexDof (B T : ℝ) : ℝ := B * T

/-- Definitional unfolding of `complexDof`. -/
theorem complexDof_def (B T : ℝ) : complexDof B T = B * T := by rfl

/-- Positivity of `complexDof` for positive bandwidth and duration. -/
theorem complexDof_pos {B T : ℝ} (hB : 0 < B) (hT : 0 < T) : 0 < complexDof B T := mul_pos hB hT

/-- Per-amplifier ASE noise variance `σ^2 = n_sp E_ph (10^(0.1 α_loss L) - 1)` in dB/length
attenuation units. -/
noncomputable def noiseVarianceFromLoss (n_sp E_ph α_loss L : ℝ) : ℝ :=
  n_sp * E_ph * ((10 : ℝ) ^ (0.1 * α_loss * L) - 1)

/-- Definitional unfolding of `noiseVarianceFromLoss`. -/
theorem noiseVarianceFromLoss_def (n_sp E_ph α_loss L : ℝ) :
    noiseVarianceFromLoss n_sp E_ph α_loss L =
      n_sp * E_ph * ((10 : ℝ) ^ (0.1 * α_loss * L) - 1) := by rfl

/-- Positivity of `noiseVarianceFromLoss` for positive physical parameters. -/
theorem noiseVarianceFromLoss_pos {n_sp E_ph α_loss L : ℝ}
    (hn : 0 < n_sp) (hE : 0 < E_ph) (hα : 0 < α_loss) (hL : 0 < L) :
    0 < noiseVarianceFromLoss n_sp E_ph α_loss L := by
  rw [noiseVarianceFromLoss_def]
  exact mul_pos (mul_pos hn hE) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity)))

/-- Per-amplifier ASE noise variance `σ^2 = n_sp E_ph (exp(α_loss L) - 1)`. -/
noncomputable def noiseVarianceExp (n_sp E_ph α_loss L : ℝ) : ℝ :=
  n_sp * E_ph * (Real.exp (α_loss * L) - 1)

/-- Definitional unfolding of `noiseVarianceExp`. -/
theorem noiseVarianceExp_def (n_sp E_ph α_loss L : ℝ) :
    noiseVarianceExp n_sp E_ph α_loss L = n_sp * E_ph * (Real.exp (α_loss * L) - 1) := by rfl

/-- Positivity of `noiseVarianceExp` for positive physical parameters. -/
theorem noiseVarianceExp_pos {n_sp E_ph α_loss L : ℝ}
    (hn : 0 < n_sp) (hE : 0 < E_ph) (hα : 0 < α_loss) (hL : 0 < L) :
    0 < noiseVarianceExp n_sp E_ph α_loss L := by
  rw [noiseVarianceExp_def]
  exact mul_pos (mul_pos hn hE) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hα hL)))

private lemma scaling_balances {β₂ γ P B R ts : ℝ}
    (hγ : 0 < γ) (hB : 0 < B) (hR : 0 < R) (hts : 0 < ts)
    (h_scale : β₂ / (2 * ts ^ 2) = γ * R / 2) (h_diff : signalDiffusivity P R B ts = 1) :
    P = R * B * ts ∧ β₂ = γ * R * ts ^ 2 ∧ 0 < P ∧ 0 < β₂ := by
  rw [signalDiffusivity_def] at h_diff
  have hden : R * B * ts ≠ 0 := mul_ne_zero (mul_ne_zero hR.ne' hB.ne') hts.ne'
  have hP_eq : P = R * B * ts := (div_eq_one_iff_eq hden).mp h_diff
  have h_bal : β₂ = γ * R * ts ^ 2 := by
    have hts2 : 2 * ts ^ 2 ≠ 0 := by positivity
    have h1 := congrArg (· * (2 * ts ^ 2)) h_scale
    field_simp [hts2] at h1; linarith
  exact ⟨hP_eq, h_bal, hP_eq ▸ mul_pos (mul_pos hR hB) hts,
    h_bal ▸ mul_pos (mul_pos hγ hR) (sq_pos_of_pos hts)⟩

/-- Under unit signal diffusivity `D = P / (R B t_s) = 1`, `ε^2 = σ^2 B / P`. -/
theorem rescaledNoiseVar_eq_of_signalDiffusivity_eq_one {σSq P R B ts : ℝ}
    (hB : 0 < B) (hR : 0 < R) (hts : 0 < ts) (h_diff : signalDiffusivity P R B ts = 1) :
    rescaledNoiseVar σSq R ts = σSq * B / P := by
  rw [signalDiffusivity_def] at h_diff
  have hden : R * B * ts ≠ 0 := mul_ne_zero (mul_ne_zero hR.ne' hB.ne') hts.ne'
  rw [rescaledNoiseVar_def, (div_eq_one_iff_eq hden).mp h_diff]
  field_simp [hB.ne', hR.ne', hts.ne']

/-- Solving `β₂ / (2 t_s^2) = γ R / 2` and `D = 1` gives `t_s = canonicalTimeScale β₂ γ P B`. -/
theorem canonicalTimeScale_eq_of_scaling {β₂ γ P B R ts : ℝ}
    (hγ : 0 < γ) (hB : 0 < B) (hR : 0 < R) (hts : 0 < ts)
    (h_scale : β₂ / (2 * ts ^ 2) = γ * R / 2) (h_diff : signalDiffusivity P R B ts = 1) :
    ts = canonicalTimeScale β₂ γ P B := by
  obtain ⟨hP_eq, h_bal, _, _⟩ := scaling_balances hγ hB hR hts h_scale h_diff
  rw [canonicalTimeScale_def, hP_eq, h_bal]; field_simp [hγ.ne', hB.ne', hR.ne', hts.ne']

/-- Solving `β₂ / (2 t_s^2) = γ R / 2` and `D = 1` gives `R = canonicalAmpScale β₂ γ P B`. -/
theorem canonicalAmpScale_eq_of_scaling {β₂ γ P B R ts : ℝ}
    (hγ : 0 < γ) (hB : 0 < B) (hR : 0 < R) (hts : 0 < ts)
    (h_scale : β₂ / (2 * ts ^ 2) = γ * R / 2) (h_diff : signalDiffusivity P R B ts = 1) :
    R = canonicalAmpScale β₂ γ P B := by
  have hts_eq := canonicalTimeScale_eq_of_scaling hγ hB hR hts h_scale h_diff
  obtain ⟨hP_eq, _, hP_pos, hβ₂_pos⟩ := scaling_balances hγ hB hR hts h_scale h_diff
  have hR_eq : R = P / (B * ts) := by rw [hP_eq]; field_simp [hB.ne', hts.ne']
  rw [hR_eq, hts_eq, canonicalTimeScale_def, canonicalAmpScale_def]
  field_simp [hβ₂_pos.ne', hγ.ne', hP_pos.ne', hB.ne']

/-- Solving `β₂ / (2 t_s^2) = γ R / 2` and `D = 1` gives
`γ R / 2 = canonicalLengthScaleInv β₂ γ P B`. -/
theorem canonicalLengthScaleInv_eq_of_scaling {β₂ γ P B R ts : ℝ}
    (hγ : 0 < γ) (hB : 0 < B) (hR : 0 < R) (hts : 0 < ts)
    (h_scale : β₂ / (2 * ts ^ 2) = γ * R / 2) (h_diff : signalDiffusivity P R B ts = 1) :
    γ * R / 2 = canonicalLengthScaleInv β₂ γ P B := by
  rw [canonicalAmpScale_eq_of_scaling hγ hB hR hts h_scale h_diff,
    canonicalAmpScale_def, canonicalLengthScaleInv_def]; ring

/-- Total rescaled propagation distance `K L (γ R / 2)` equals `K * canonicalRescaledAmpDist`. -/
theorem rescaledAmpDist_mul_eq_canonical {K L β₂ γ P B R ts : ℝ}
    (hγ : 0 < γ) (hB : 0 < B) (hR : 0 < R) (hts : 0 < ts)
    (h_scale : β₂ / (2 * ts ^ 2) = γ * R / 2) (h_diff : signalDiffusivity P R B ts = 1) :
    K * L * (γ * R / 2) = K * canonicalRescaledAmpDist L β₂ γ P B := by
  rw [canonicalRescaledAmpDist_def,
    ← canonicalLengthScaleInv_eq_of_scaling hγ hB hR hts h_scale h_diff]; ring

/-- Explicit algebraic expansion `K * L_s = K * L * (γ * P)^2 / (2 * β₂ * B^2)`. -/
theorem mul_canonicalRescaledAmpDist_eq (K L β₂ γ P B : ℝ) :
    K * canonicalRescaledAmpDist L β₂ γ P B = K * L * (γ * P) ^ 2 / (2 * β₂ * B ^ 2) := by
  rw [canonicalRescaledAmpDist_def, canonicalLengthScaleInv_def]; ring

/-- Factor-2 witness: for positive parameters, `K * L_s ≠ K * L * (γ * P)^2 / (β₂ * B^2)`. -/
theorem canonicalRescaledAmpDist_factor_two_ne {K L β₂ γ P B : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hP : 0 < P) (hB : 0 < B) :
    K * canonicalRescaledAmpDist L β₂ γ P B ≠ K * L * (γ * P) ^ 2 / (β₂ * B ^ 2) := by
  rw [mul_canonicalRescaledAmpDist_eq]
  have hpos : 0 < K * L * (γ * P) ^ 2 / (2 * β₂ * B ^ 2) := by positivity
  have hdouble :
      K * L * (γ * P) ^ 2 / (β₂ * B ^ 2) = 2 * (K * L * (γ * P) ^ 2 / (2 * β₂ * B ^ 2)) := by
    ring
  rw [hdouble]; linarith

/-- Joint satisfiability of the channel rescaling equations for arbitrary positive
`(β₂, γ, P, B)`. -/
theorem canonical_scaling_satisfies {β₂ γ P B : ℝ}
    (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hP : 0 < P) (hB : 0 < B) :
    let ts := canonicalTimeScale β₂ γ P B
    let R := canonicalAmpScale β₂ γ P B
    let ell := (canonicalLengthScaleInv β₂ γ P B)⁻¹
    0 < ts ∧ 0 < R ∧ 0 < ell ∧
      ell⁻¹ = β₂ / (2 * ts ^ 2) ∧ ell⁻¹ = γ * R / 2 ∧ signalDiffusivity P R B ts = 1 := by
  intro ts R ell
  refine ⟨canonicalTimeScale_pos hβ₂ hγ hP hB, canonicalAmpScale_pos hβ₂ hγ hP hB,
    inv_pos.mpr (canonicalLengthScaleInv_pos hβ₂ hγ hP hB), ?_, ?_, ?_⟩
  · dsimp [ell, ts]; rw [inv_inv, canonicalLengthScaleInv_def, canonicalTimeScale_def]
    field_simp [hβ₂.ne', hγ.ne', hP.ne', hB.ne']
  · dsimp [ell, R]; rw [inv_inv, canonicalLengthScaleInv_def, canonicalAmpScale_def]; ring
  · dsimp [R, ts]; rw [signalDiffusivity_def, canonicalAmpScale_def, canonicalTimeScale_def]
    field_simp [hβ₂.ne', hγ.ne', hP.ne', hB.ne']

/-! ### Bandlimited Sinc Kernel -/

/-- Bandlimited Dirac-delta approximation `δ_Q(t) = Q * sinc(Q * t)`. -/
noncomputable def bandlimitedDelta (Q t : ℝ) : ℝ := Q * Real.sinc (Q * t)

/-- Definitional unfolding of `bandlimitedDelta` as a function of time `t`. -/
theorem bandlimitedDelta_def (Q : ℝ) : bandlimitedDelta Q = fun t ↦ Q * Real.sinc (Q * t) := by rfl

/-- Pointwise evaluation of `bandlimitedDelta`. -/
theorem bandlimitedDelta_apply (Q t : ℝ) : bandlimitedDelta Q t = Q * Real.sinc (Q * t) := by rfl

/-- Origin value `δ_Q(0) = Q`. -/
@[simp, grind =]
theorem bandlimitedDelta_zero (Q : ℝ) : bandlimitedDelta Q 0 = Q := by simp [bandlimitedDelta_apply]

/-- Even symmetry `δ_Q(-t) = δ_Q(t)`. -/
@[simp, grind =]
theorem bandlimitedDelta_neg (Q t : ℝ) : bandlimitedDelta Q (-t) = bandlimitedDelta Q t := by
  simp [bandlimitedDelta_apply, mul_neg]

/-- Continuity of `bandlimitedDelta Q` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_bandlimitedDelta (Q : ℝ) : Continuous (bandlimitedDelta Q) := by
  rw [bandlimitedDelta_def]
  exact continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))

/-- Peak upper bound `δ_Q(t) ≤ Q` for `0 ≤ Q`. -/
theorem bandlimitedDelta_le_self {Q : ℝ} (hQ : 0 ≤ Q) (t : ℝ) : bandlimitedDelta Q t ≤ Q := by
  rw [bandlimitedDelta_apply]
  simpa using mul_le_mul_of_nonneg_left (Real.sinc_le_one (Q * t)) hQ

/-- Envelope bound `|δ_Q(t)| ≤ |Q|` for all `Q, t ∈ ℝ`. -/
theorem abs_bandlimitedDelta_le (Q t : ℝ) : |bandlimitedDelta Q t| ≤ |Q| := by
  rw [bandlimitedDelta_apply, abs_mul]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one (Q * t)) (abs_nonneg Q)

/-- Envelope bound `|δ_Q(t)| ≤ Q` for `0 ≤ Q`. -/
theorem abs_bandlimitedDelta_le_of_nonneg {Q : ℝ} (hQ : 0 ≤ Q) (t : ℝ) :
    |bandlimitedDelta Q t| ≤ Q :=
  (abs_bandlimitedDelta_le Q t).trans_eq (abs_of_nonneg hQ)

/-- Strict positivity `0 < δ_Q(t)` on the main lobe `|t| < π / Q` when `0 < Q`. -/
theorem bandlimitedDelta_pos_of_abs_lt {Q t : ℝ} (hQ : 0 < Q) (ht : |t| < Real.pi / Q) :
    0 < bandlimitedDelta Q t := by
  rw [bandlimitedDelta_apply]
  exact mul_pos hQ (Real.sinc_pos (by rw [abs_mul, abs_of_pos hQ]; exact (lt_div_iff₀' hQ).mp ht))

/-- Pointwise decay bound `|δ_Q(t)| ≤ |t|⁻¹` for every `t ≠ 0` and `Q ∈ ℝ`. -/
theorem bandlimitedDelta_bound_inv_abs (Q : ℝ) {t : ℝ} (ht : t ≠ 0) :
    |bandlimitedDelta Q t| ≤ |t|⁻¹ := by
  rw [bandlimitedDelta_apply]
  by_cases hQ : Q = 0
  · subst hQ; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hQ ht),
      show Q * (Real.sin (Q * t) / (Q * t)) = Real.sin (Q * t) / t by field_simp [hQ],
      abs_div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg t)) (Real.abs_sin_le_one (Q * t))

/-! ### Inverse Localization Length -/

/-- Inverse localization length `κ(ξ + i η) = (D / 2) * ((2 η / D) coth(2 η / D) - 1)`,
regularized at `η = 0` via `Real.mulCoth`. -/
noncomputable def invLocLength (D η : ℝ) : ℝ := (D / 2) * (Real.mulCoth (2 * η / D) - 1)

/-- Definitional unfolding of `invLocLength`. -/
theorem invLocLength_def (D η : ℝ) :
    invLocLength D η = (D / 2) * (Real.mulCoth (2 * η / D) - 1) := by rfl

/-- Vanishing on the real axis `κ(ξ + i · 0) = 0`. -/
@[simp, grind =]
theorem invLocLength_zero (D : ℝ) : invLocLength D 0 = 0 := by simp [invLocLength_def]

/-- Even symmetry `invLocLength D (-η) = invLocLength D η`. -/
@[simp, grind =]
theorem invLocLength_neg (D η : ℝ) : invLocLength D (-η) = invLocLength D η := by
  rw [invLocLength_def, invLocLength_def, mul_neg, neg_div, Real.mulCoth_neg]

/-- Strict positivity `0 < invLocLength D η` for `0 < D` and `η ≠ 0`. -/
theorem invLocLength_pos {D η : ℝ} (hD : 0 < D) (hη : η ≠ 0) : 0 < invLocLength D η := by
  rw [invLocLength_def]
  exact mul_pos (half_pos hD)
    (sub_pos.mpr (Real.one_lt_mulCoth_of_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hη) hD.ne')))

/-- Nonnegativity `0 ≤ invLocLength D η` when `0 ≤ D`. -/
theorem invLocLength_nonneg {D : ℝ} (hD : 0 ≤ D) (η : ℝ) : 0 ≤ invLocLength D η := by
  rw [invLocLength_def]
  exact mul_nonneg (div_nonneg hD zero_le_two) (sub_nonneg.mpr (Real.one_le_mulCoth (2 * η / D)))

/-- Explicit `Real.coth` formula `invLocLength D η = (D / 2) * ((2 η / D) coth(2 η / D) - 1)`
away from `D = 0` and `η = 0`. -/
theorem invLocLength_eq_of_ne_zero {D η : ℝ} (hD : D ≠ 0) (hη : η ≠ 0) :
    invLocLength D η = (D / 2) * ((2 * η / D) * Real.coth (2 * η / D) - 1) := by
  rw [invLocLength_def, Real.mulCoth_of_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hη) hD)]

/-- Simplified `Real.coth` formula `invLocLength D η = η * Real.coth (2 * η / D) - D / 2`
for `D ≠ 0` and `η ≠ 0`. -/
theorem invLocLength_eq_mul_coth_sub {D η : ℝ} (hD : D ≠ 0) (hη : η ≠ 0) :
    invLocLength D η = η * Real.coth (2 * η / D) - D / 2 := by
  rw [invLocLength_eq_of_ne_zero hD hη]; field_simp [hD]

/-- Strict asymptotic lower excess `|η| - D / 2 < invLocLength D η` for `0 < D`. -/
theorem invLocLength_sub_abs_pos {D : ℝ} (hD : 0 < D) (η : ℝ) :
    0 < invLocLength D η - (|η| - D / 2) := by
  have heq : invLocLength D η - (|η| - D / 2) =
      (D / 2) * (Real.mulCoth (2 * η / D) - |2 * η / D|) := by
    rw [invLocLength_def, abs_div, abs_mul, abs_two, abs_of_pos hD]; field_simp [hD.ne']; ring
  rw [heq]; exact mul_pos (half_pos hD) (Real.mulCoth_sub_abs_pos (2 * η / D))

/-- High-`η` asymptotic `invLocLength D η - (η - D / 2) → 0` as `η → +∞` for `0 < D`. -/
theorem tendsto_invLocLength_sub_atTop {D : ℝ} (hD : 0 < D) :
    Tendsto (fun η : ℝ ↦ invLocLength D η - (η - D / 2)) atTop (𝓝 0) := by
  have harg := (Tendsto.const_mul_atTop two_pos tendsto_id).atTop_div_const hD
  have hscaled :
      Tendsto (fun η : ℝ ↦ (D / 2) * (Real.mulCoth (2 * η / D) - |2 * η / D|)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_mulCoth_sub_abs_atTop.comp harg).const_mul (D / 2)
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
  rw [invLocLength_def, abs_of_pos (div_pos (mul_pos two_pos hη) hD)]
  field_simp [hD.ne']; ring

/-! ### Table 1 Concrete Physical Parameters -/

/-- Table 1 group-velocity dispersion parameter `β₂ = 21.67` (`ps^2 / km`). -/
def table1Beta2 : ℝ := 21.67

/-- Definitional unfolding of `table1Beta2`. -/
theorem table1Beta2_def : table1Beta2 = 21.67 := by rfl

/-- Table 1 Kerr nonlinearity parameter `γ = 1.27` (`W⁻¹ km⁻¹`). -/
def table1Gamma : ℝ := 1.27

/-- Definitional unfolding of `table1Gamma`. -/
theorem table1Gamma_def : table1Gamma = 1.27 := by rfl

/-- Table 1 signal and noise bandwidth `B = 100` (`GHz`). -/
def table1Bandwidth : ℝ := 100

/-- Definitional unfolding of `table1Bandwidth`. -/
theorem table1Bandwidth_def : table1Bandwidth = 100 := by rfl

/-- Table 1 amplifier spacing `L = 100` (`km`). -/
def table1AmpDist : ℝ := 100

/-- Definitional unfolding of `table1AmpDist`. -/
theorem table1AmpDist_def : table1AmpDist = 100 := by rfl

/-- Table 1 maximum number of amplifier spans `K_max = 20` (total distance `2000 km`). -/
def table1MaxSpans : ℕ := 20

/-- Definitional unfolding of `table1MaxSpans`. -/
theorem table1MaxSpans_def : table1MaxSpans = 20 := by rfl

/-- Table 1 photon energy `E_ph = 13.2 × 10⁻²⁰` J. -/
def table1PhotonEnergy : ℝ := 13.2e-20

/-- Definitional unfolding of `table1PhotonEnergy`. -/
theorem table1PhotonEnergy_def : table1PhotonEnergy = 13.2e-20 := by rfl

/-- Table 1 spontaneous emission factor `n_sp = 1`. -/
def table1EmissionFactor : ℝ := 1

/-- Definitional unfolding of `table1EmissionFactor`. -/
theorem table1EmissionFactor_def : table1EmissionFactor = 1 := by rfl

/-- Table 1 fiber attenuation coefficient `α_loss = 0.2` (`dB / km`). -/
def table1Attenuation : ℝ := 0.2

/-- Definitional unfolding of `table1Attenuation`. -/
theorem table1Attenuation_def : table1Attenuation = 0.2 := by rfl

/-- Positivity of `table1Beta2`. -/
theorem table1Beta2_pos : 0 < table1Beta2 := by dsimp [table1Beta2]; norm_num

/-- Positivity of `table1Gamma`. -/
theorem table1Gamma_pos : 0 < table1Gamma := by dsimp [table1Gamma]; norm_num

/-- Positivity of `table1Bandwidth`. -/
theorem table1Bandwidth_pos : 0 < table1Bandwidth := by dsimp [table1Bandwidth]; norm_num

/-- Positivity of `table1AmpDist`. -/
theorem table1AmpDist_pos : 0 < table1AmpDist := by dsimp [table1AmpDist]; norm_num

/-- Positivity of `table1MaxSpans`. -/
theorem table1MaxSpans_pos : 0 < table1MaxSpans := by dsimp [table1MaxSpans]; norm_num

/-- Positivity of `table1PhotonEnergy`. -/
theorem table1PhotonEnergy_pos : 0 < table1PhotonEnergy := by dsimp [table1PhotonEnergy]; norm_num

/-- Positivity of `table1EmissionFactor`. -/
theorem table1EmissionFactor_pos : 0 < table1EmissionFactor := by norm_num [table1EmissionFactor]

/-- Positivity of `table1Attenuation`. -/
theorem table1Attenuation_pos : 0 < table1Attenuation := by norm_num [table1Attenuation]

/-- Total maximum transmission distance `K_max * L = 2000` km for Table 1. -/
theorem table1MaxDist_eq : (table1MaxSpans : ℝ) * table1AmpDist = 2000 := by
  norm_num [table1MaxSpans, table1AmpDist]

/-- Positivity of `canonicalTimeScale` on Table 1 parameters for any `0 < P`. -/
theorem table1_canonicalTimeScale_pos {P : ℝ} (hP : 0 < P) :
    0 < canonicalTimeScale table1Beta2 table1Gamma P table1Bandwidth :=
  canonicalTimeScale_pos table1Beta2_pos table1Gamma_pos hP table1Bandwidth_pos

/-- Positivity of `canonicalAmpScale` on Table 1 parameters for any `0 < P`. -/
theorem table1_canonicalAmpScale_pos {P : ℝ} (hP : 0 < P) :
    0 < canonicalAmpScale table1Beta2 table1Gamma P table1Bandwidth :=
  canonicalAmpScale_pos table1Beta2_pos table1Gamma_pos hP table1Bandwidth_pos

/-- Positivity of `canonicalRescaledAmpDist` on Table 1 parameters for any `0 < P`. -/
theorem table1_canonicalRescaledAmpDist_pos {P : ℝ} (hP : 0 < P) :
    0 < canonicalRescaledAmpDist table1AmpDist table1Beta2 table1Gamma P table1Bandwidth :=
  canonicalRescaledAmpDist_pos table1AmpDist_pos table1Beta2_pos table1Gamma_pos hP
    table1Bandwidth_pos

/-- Positivity of `noiseVarianceExp` on Table 1 parameters. -/
theorem table1_noiseVarianceExp_pos :
    0 < noiseVarianceExp table1EmissionFactor table1PhotonEnergy table1Attenuation
      table1AmpDist :=
  noiseVarianceExp_pos table1EmissionFactor_pos table1PhotonEnergy_pos table1Attenuation_pos
    table1AmpDist_pos

/-- Positivity of `noiseVarianceFromLoss` on Table 1 parameters. -/
theorem table1_noiseVarianceFromLoss_pos :
    0 < noiseVarianceFromLoss table1EmissionFactor table1PhotonEnergy table1Attenuation
      table1AmpDist :=
  noiseVarianceFromLoss_pos table1EmissionFactor_pos table1PhotonEnergy_pos
    table1Attenuation_pos table1AmpDist_pos

end Papers.arxiv_2502_17702
