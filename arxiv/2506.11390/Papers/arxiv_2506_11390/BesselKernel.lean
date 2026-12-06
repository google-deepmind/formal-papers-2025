module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fadil Santosa, Tong Shi, "Analysis and
   Simulation of Plasmons in Graphene with Time- and Space-dependent Drude Weight",
   arXiv:2506.11390 (v1), https://arxiv.org/abs/2506.11390v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselIntegral
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import TauCeti.Analysis.Complex.LaplaceTransform

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral Transforms and Bessel Memory Kernel

This module formalizes the Laplace–Fourier integral transforms, causal temporal convolution,
principal dispersion root, and Bessel memory kernel $k_1$ from Section 3.1 of Fadil Santosa and
Tong Shi, *Analysis and Simulation of Plasmons in Graphene with Time- and Space-dependent Drude
Weight*, `arXiv:2506.11390v1`, under standard Lean axioms:

* **Laplace, spatial Fourier, and causal convolution operators**: one-sided temporal Laplace
  transforms `scalarLaplace` and `timeLaplace`, spatial Fourier and inverse Fourier transforms
  `spaceFourier` and `invSpaceFourier` bridged to Mathlib's `𝓕` and `𝓕⁻` with spatial Fourier
  inversion, causal temporal convolutions `causalConv` and `causalConvReal` with the Laplace
  convolution theorem, and the principal right-half-plane dispersion root `dispersionGamma`.
* **Bessel memory kernel `k₁` and Laplace transform identities**: dimensional and nondimensional
  memory kernels `besselKernelK1` and `nondimBesselKernelK1`, removable-singularity smooth
  representation in terms of `Real.besselJRadial`, global `C^∞` smoothness, parity, derivatives,
  and exact Laplace transforms of `J₀(a t)` and `k₁(ξ, t)` yielding `(1/c) L{k₁} + 1/c = γ / s`.

## Main declarations

* `Papers.arxiv_2506_11390.scalarLaplace`, `Papers.arxiv_2506_11390.timeLaplace`,
  `Papers.arxiv_2506_11390.spaceFourier`, `Papers.arxiv_2506_11390.invSpaceFourier`,
  `Papers.arxiv_2506_11390.causalConv`, `Papers.arxiv_2506_11390.causalConvReal`,
  `Papers.arxiv_2506_11390.invSpaceFourier_spaceFourier_eq`,
  `Papers.arxiv_2506_11390.scalarLaplace_causalConv`
* `Papers.arxiv_2506_11390.dispersionGamma`,
  `Papers.arxiv_2506_11390.dispersionRadicand_mem_slitPlane`,
  `Papers.arxiv_2506_11390.dispersionGamma_re_pos`,
  `Papers.arxiv_2506_11390.dispersionGamma_sq`,
  `Papers.arxiv_2506_11390.analyticOnNhd_dispersionGamma`
* `Papers.arxiv_2506_11390.besselKernelK1`,
  `Papers.arxiv_2506_11390.nondimBesselKernelK1`,
  `Papers.arxiv_2506_11390.besselJRadial_neg`,
  `Papers.arxiv_2506_11390.besselKernelK1_eq_integral_besselJRadial`,
  `Papers.arxiv_2506_11390.contDiff_besselKernelK1`,
  `Papers.arxiv_2506_11390.scalarLaplace_besselJ_zero`,
  `Papers.arxiv_2506_11390.inv_c_mul_scalarLaplace_besselKernelK1_add_inv_c`

## Source correspondence

* `paper2.tex`, Section 3 (`\label{Section 3}`, lines 357–373):
  `scalarLaplace`, `timeLaplace`, `spaceFourier`, `invSpaceFourier`, `dispersionGamma`.
* `paper2.tex`, Section 3.1 (`\label{gamma over s}`, lines 408–423): `besselKernelK1`,
  `scalarLaplace_besselJ_zero`,
  `inv_c_mul_scalarLaplace_besselKernelK1_add_inv_c`.
* `paper2.tex`, Section 4.0 (lines 638–645):
  `nondimBesselKernelK1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real ContDiff FourierTransform Interval RealInnerProductSpace

namespace Papers.arxiv_2506_11390

/-! ### 1. Laplace, Fourier, Causal Convolution & Principal Dispersion Branch -/

/-- One-sided scalar Laplace transform $\mathcal{L}\{f\}(s) = \int_0^\infty f(t) e^{-s t}\,dt$. -/
def scalarLaplace (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ici (0 : ℝ), f t * Complex.exp (-s * t)

/-- Definitional unfolding of `scalarLaplace`. -/
lemma scalarLaplace_def (f : ℝ → ℂ) (s : ℂ) :
    scalarLaplace f s = ∫ t in Set.Ici (0 : ℝ), f t * Complex.exp (-s * t) := rfl

/-- Evaluation of `scalarLaplace` on the zero function. -/
@[simp, grind =]
theorem scalarLaplace_zero (s : ℂ) : scalarLaplace 0 s = 0 := by
  simp [scalarLaplace_def]

/-- One-sided time-Laplace transform $\widehat{u}(x, s) = \int_0^\infty u(x, t) e^{-s t}\,dt$. -/
def timeLaplace (u : ℝ → ℝ → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ici (0 : ℝ), u x t * Complex.exp (-s * t)

/-- Definitional unfolding of `timeLaplace`. -/
lemma timeLaplace_def (u : ℝ → ℝ → ℂ) (x : ℝ) (s : ℂ) :
    timeLaplace u x s = ∫ t in Set.Ici (0 : ℝ), u x t * Complex.exp (-s * t) := rfl

/-- Pointwise bridge `timeLaplace u x s = scalarLaplace (u x) s`. -/
@[simp, grind =]
theorem timeLaplace_eq_scalarLaplace (u : ℝ → ℝ → ℂ) (x : ℝ) (s : ℂ) :
    timeLaplace u x s = scalarLaplace (u x) s := rfl

/-- Spatial Fourier transform
$\widetilde{u}(\xi, t) = \int_{-\infty}^\infty u(x, t) e^{-i \xi x}\,dx$. -/
def spaceFourier (u : ℝ → ℝ → ℂ) (ξ t : ℝ) : ℂ :=
  ∫ x : ℝ, u x t * Complex.exp (-Complex.I * ξ * x)

/-- Definitional unfolding of `spaceFourier`. -/
lemma spaceFourier_def (u : ℝ → ℝ → ℂ) (ξ t : ℝ) :
    spaceFourier u ξ t = ∫ x : ℝ, u x t * Complex.exp (-Complex.I * ξ * x) := rfl

/-- Evaluation of `spaceFourier` on the zero field. -/
@[simp, grind =]
theorem spaceFourier_zero (ξ t : ℝ) : spaceFourier 0 ξ t = 0 := by
  simp [spaceFourier_def]

/-- Inverse spatial Fourier transform
$\mathcal{F}_x^{-1}\{U\}(x, t) =
\frac{1}{2\pi} \int_{-\infty}^\infty U(\xi, t) e^{i \xi x}\,d\xi$. -/
def invSpaceFourier (U : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) * ∫ ξ : ℝ, U ξ t * Complex.exp (Complex.I * ξ * x)

/-- Definitional unfolding of `invSpaceFourier`. -/
lemma invSpaceFourier_def (U : ℝ → ℝ → ℂ) (x t : ℝ) :
    invSpaceFourier U x t =
      (1 / (2 * Real.pi : ℂ)) * ∫ ξ : ℝ, U ξ t * Complex.exp (Complex.I * ξ * x) := rfl

/-- Evaluation of `invSpaceFourier` on the zero spectrum. -/
@[simp, grind =]
theorem invSpaceFourier_zero (x t : ℝ) : invSpaceFourier 0 x t = 0 := by
  simp [invSpaceFourier_def]

/-- Complex causal temporal convolution $(k *_t g)(t) = \int_0^t k(\tau) g(t - \tau)\,d\tau$. -/
def causalConv (k g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ τ in (0 : ℝ)..t, k τ * g (t - τ)

/-- Definitional unfolding of `causalConv`. -/
lemma causalConv_def (k g : ℝ → ℂ) (t : ℝ) :
    causalConv k g t = ∫ τ in (0 : ℝ)..t, k τ * g (t - τ) := rfl

/-- Vanishing of `causalConv` at `t = 0`. -/
@[simp, grind =]
theorem causalConv_zero_time (k g : ℝ → ℂ) : causalConv k g 0 = 0 := by
  simp [causalConv_def]

/-- Vanishing of `causalConv` when the left factor is zero. -/
@[simp, grind =]
theorem causalConv_zero_left (g : ℝ → ℂ) (t : ℝ) : causalConv 0 g t = 0 := by
  simp [causalConv_def]

/-- Vanishing of `causalConv` when the right factor is zero. -/
@[simp, grind =]
theorem causalConv_zero_right (k : ℝ → ℂ) (t : ℝ) : causalConv k 0 t = 0 := by
  simp [causalConv_def]

/-- Real causal temporal convolution $(k *_t g)(t) = \int_0^t k(\tau) g(t - \tau)\,d\tau$. -/
def causalConvReal (k g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, k τ * g (t - τ)

/-- Definitional unfolding of `causalConvReal`. -/
lemma causalConvReal_def (k g : ℝ → ℝ) (t : ℝ) :
    causalConvReal k g t = ∫ τ in (0 : ℝ)..t, k τ * g (t - τ) := rfl

/-- Vanishing of `causalConvReal` at `t = 0`. -/
@[simp, grind =]
theorem causalConvReal_zero_time (k g : ℝ → ℝ) : causalConvReal k g 0 = 0 := by
  simp [causalConvReal_def]

/-- Vanishing of `causalConvReal` when the left factor is zero. -/
@[simp, grind =]
theorem causalConvReal_zero_left (g : ℝ → ℝ) (t : ℝ) : causalConvReal 0 g t = 0 := by
  simp [causalConvReal_def]

/-- Vanishing of `causalConvReal` when the right factor is zero. -/
@[simp, grind =]
theorem causalConvReal_zero_right (k : ℝ → ℝ) (t : ℝ) : causalConvReal k 0 t = 0 := by
  simp [causalConvReal_def]

/-- Coercion bridge between `causalConvReal` and `causalConv`. -/
@[simp, grind =]
theorem ofReal_causalConvReal (k g : ℝ → ℝ) (t : ℝ) :
    (causalConvReal k g t : ℂ) =
      causalConv (fun τ ↦ (k τ : ℂ)) (fun τ ↦ (g τ : ℂ)) t := by
  rw [causalConvReal_def, causalConv_def, ← intervalIntegral.integral_ofReal]
  simp

/-- Commutativity of `causalConv`: `(k *_t g)(t) = (g *_t k)(t)`. -/
theorem causalConv_comm (k g : ℝ → ℂ) (t : ℝ) :
    causalConv k g t = causalConv g k t := by
  rw [causalConv_def, causalConv_def]
  have h := intervalIntegral.integral_comp_sub_left (fun τ ↦ g τ * k (t - τ)) t (a := 0) (b := t)
  rw [sub_zero, sub_self] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [sub_sub_cancel, mul_comm]

/-- Commutativity of `causalConvReal`: `(k *_t g)(t) = (g *_t k)(t)`. -/
theorem causalConvReal_comm (k g : ℝ → ℝ) (t : ℝ) :
    causalConvReal k g t = causalConvReal g k t := by
  rw [causalConvReal_def, causalConvReal_def]
  have h := intervalIntegral.integral_comp_sub_left (fun τ ↦ g τ * k (t - τ)) t (a := 0) (b := t)
  rw [sub_zero, sub_self] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [sub_sub_cancel, mul_comm]

/-- Bridge from `spaceFourier` to Mathlib's unitary Fourier transform `𝓕`:
`spaceFourier u ξ t = 𝓕 (fun x ↦ u x t) (ξ / (2 * π))`. -/
theorem spaceFourier_eq_fourier (u : ℝ → ℝ → ℂ) (ξ t : ℝ) :
    spaceFourier u ξ t = 𝓕 (fun x ↦ u x t) (ξ / (2 * Real.pi)) := by
  rw [spaceFourier_def, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  have harg : ((-2 * Real.pi * x * (ξ / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I =
      -Complex.I * (ξ : ℂ) * (x : ℂ) := by
    have hre : -2 * Real.pi * x * (ξ / (2 * Real.pi)) = -(ξ * x) := by
      field_simp [Real.pi_ne_zero]
    rw [hre]; push_cast; ring
  rw [harg, mul_comm]

/-- Bridge from Mathlib's `𝓕` to `spaceFourier`:
`𝓕 (fun x ↦ u x t) w = spaceFourier u (2 * π * w) t`. -/
theorem fourier_eq_spaceFourier (u : ℝ → ℝ → ℂ) (w t : ℝ) :
    𝓕 (fun x ↦ u x t) w = spaceFourier u (2 * Real.pi * w) t := by
  rw [spaceFourier_eq_fourier, mul_div_cancel_left₀ w Real.two_pi_pos.ne']

/-- Bridge from `invSpaceFourier` to Mathlib's inverse Fourier transform `𝓕⁻`:
`invSpaceFourier U x t = 𝓕⁻ (fun w ↦ U (2 * π * w) t) x`. -/
theorem invSpaceFourier_eq_fourierInv (U : ℝ → ℝ → ℂ) (x t : ℝ) :
    invSpaceFourier U x t = 𝓕⁻ (fun w ↦ U (2 * Real.pi * w) t) x := by
  rw [invSpaceFourier_def, Real.fourierInv_eq']
  have hscale := Measure.integral_comp_mul_left
    (fun ξ : ℝ ↦ U ξ t * Complex.exp (Complex.I * ξ * x)) (2 * Real.pi)
  rw [abs_inv, abs_of_pos Real.two_pi_pos] at hscale
  have hcongr : (∫ w : ℝ, Complex.exp (((2 * Real.pi * ⟪w, x⟫ : ℝ) : ℂ) * Complex.I) •
        U (2 * Real.pi * w) t) =
      ∫ w : ℝ, U (2 * Real.pi * w) t *
        Complex.exp (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (x : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only [smul_eq_mul]
    rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    push_cast; ring_nf
  rw [hcongr, hscale, Complex.real_smul]
  push_cast; ring

/-- Spatial Fourier inversion at a continuity point: if `x ↦ u x t` and `ξ ↦ spaceFourier u ξ t`
are integrable on `ℝ` and `x ↦ u x t` is continuous at `x`, then
`invSpaceFourier (spaceFourier u) x t = u x t`. -/
theorem invSpaceFourier_spaceFourier_eq_of_continuousAt {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (hu_int : Integrable (fun y ↦ u y t))
    (hFu_int : Integrable (fun ξ ↦ spaceFourier u ξ t))
    (hu_cont : ContinuousAt (fun y ↦ u y t) x) :
    invSpaceFourier (spaceFourier u) x t = u x t := by
  rw [invSpaceFourier_eq_fourierInv]
  have hF_eq : (fun w ↦ spaceFourier u (2 * Real.pi * w) t) = 𝓕 (fun y ↦ u y t) := by
    ext w; exact (fourier_eq_spaceFourier u w t).symm
  rw [hF_eq]
  have hF_int' : Integrable (𝓕 (fun y ↦ u y t)) := by
    rw [← hF_eq]
    exact hFu_int.comp_mul_left' Real.two_pi_pos.ne'
  exact hu_int.fourierInv_fourier_eq hF_int' hu_cont

/-- Global spatial Fourier inversion for continuous `L¹` profiles with `L¹` spatial spectrum. -/
theorem invSpaceFourier_spaceFourier_eq {u : ℝ → ℝ → ℂ} {t : ℝ}
    (hu_cont : Continuous (fun y ↦ u y t))
    (hu_int : Integrable (fun y ↦ u y t))
    (hFu_int : Integrable (fun ξ ↦ spaceFourier u ξ t)) (x : ℝ) :
    invSpaceFourier (spaceFourier u) x t = u x t :=
  invSpaceFourier_spaceFourier_eq_of_continuousAt hu_int hFu_int hu_cont.continuousAt

/-- **Laplace convolution theorem**: if `t ↦ f t * exp (-s * t)` and `t ↦ g t * exp (-s * t)` are
integrable on `[0, ∞)`, then
`scalarLaplace (causalConv f g) s = scalarLaplace f s * scalarLaplace g s`. -/
theorem scalarLaplace_causalConv {f g : ℝ → ℂ} {s : ℂ}
    (hf : IntegrableOn (fun t ↦ f t * Complex.exp (-s * t)) (Ici 0))
    (hg : IntegrableOn (fun t ↦ g t * Complex.exp (-s * t)) (Ici 0)) :
    scalarLaplace (causalConv f g) s = scalarLaplace f s * scalarLaplace g s := by
  let F : ℝ → ℂ := fun t ↦ f t * Complex.exp (-s * t)
  let G : ℝ → ℂ := fun t ↦ g t * Complex.exp (-s * t)
  have hf_ioi : IntegrableOn F (Ioi 0) := (integrableOn_Ici_iff_integrableOn_Ioi).mp hf
  have hg_ioi : IntegrableOn G (Ioi 0) := (integrableOn_Ici_iff_integrableOn_Ioi).mp hg
  have hpos := MeasureTheory.integral_posConvolution (μ := volume) (ν := volume)
    hf_ioi hg_ioi (ContinuousLinearMap.mul ℝ ℂ)
  simp only [ContinuousLinearMap.mul_apply'] at hpos
  rw [scalarLaplace_def, scalarLaplace_def, scalarLaplace_def,
    integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  rw [← hpos]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (_ : 0 < t) ↦ ?_
  dsimp only [F, G]
  rw [causalConv_def, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hexp : Complex.exp (-s * (t : ℂ)) =
      Complex.exp (-s * (τ : ℂ)) * Complex.exp (-s * ((t - τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Principal dispersion branch $\gamma(\xi, s) = (\mu \epsilon s^2 + \xi^2)^{1/2}$. -/
def dispersionGamma (μ ε ξ : ℝ) (s : ℂ) : ℂ :=
  ((μ * ε : ℂ) * s ^ 2 + (ξ : ℂ) ^ 2) ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `dispersionGamma`. -/
lemma dispersionGamma_def (μ ε ξ : ℝ) (s : ℂ) :
    dispersionGamma μ ε ξ s = ((μ * ε : ℂ) * s ^ 2 + (ξ : ℂ) ^ 2) ^ (1 / 2 : ℂ) := rfl

/-- For `0 < μ`, `0 < ε`, `ξ : ℝ`, and `0 < s.re`, the dispersion radicand
`μ ε s^2 + ξ^2` lies in `Complex.slitPlane`. -/
theorem dispersionRadicand_mem_slitPlane {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (ξ : ℝ)
    {s : ℂ} (hs : 0 < s.re) :
    (μ * ε : ℂ) * s ^ 2 + (ξ : ℂ) ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : ((μ * ε : ℂ) * s ^ 2 + (ξ : ℂ) ^ 2).im = 0
  · left
    have hsim : s.im = 0 := by
      have him_eq : ((μ * ε : ℂ) * s ^ 2 + (ξ : ℂ) ^ 2).im = 2 * (μ * ε) * s.re * s.im := by
        simp [sq]; ring
      rw [him_eq] at him
      have hne : 2 * (μ * ε) * s.re ≠ 0 := by positivity
      exact (mul_eq_zero.mp him).resolve_left hne
    have hsre : ((μ * ε : ℂ) * s ^ 2 + (ξ : ℂ) ^ 2).re = μ * ε * s.re ^ 2 + ξ ^ 2 := by
      simp [sq, hsim]
    rw [hsre]
    positivity
  · exact Or.inr him

/-- Strict positivity of the real part of `dispersionGamma μ ε ξ s` on `{s : ℂ | 0 < s.re}`. -/
theorem dispersionGamma_re_pos {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (ξ : ℝ)
    {s : ℂ} (hs : 0 < s.re) :
    0 < (dispersionGamma μ ε ξ s).re := by
  set w : ℂ := (μ * ε : ℂ) * s ^ 2 + (ξ : ℂ) ^ 2
  have hslit : w ∈ Complex.slitPlane := dispersionRadicand_mem_slitPlane hμ hε ξ hs
  have hne : w ≠ 0 := Complex.slitPlane_ne_zero hslit
  have harg_ne : w.arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.mp hslit).1
  have harg_lt : w.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi w) harg_ne
  have harg_gt : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
  rw [dispersionGamma_def, Complex.cpow_def_of_ne_zero hne, Complex.exp_re]
  have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    rw [Complex.mul_im, Complex.log_re, Complex.log_im]
    norm_num; ring
  rw [him]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · linarith
  · linarith

/-- Algebraic dispersion relation `(dispersionGamma μ ε ξ s) ^ 2 = μ ε s^2 + ξ^2`. -/
@[simp, grind =]
theorem dispersionGamma_sq (μ ε ξ : ℝ) (s : ℂ) :
    (dispersionGamma μ ε ξ s) ^ 2 = (μ * ε : ℂ) * s ^ 2 + (ξ : ℂ) ^ 2 := by
  rw [dispersionGamma_def, one_div]
  exact Complex.cpow_ofNat_inv_pow _ 2

/-- Holomorphic analyticity of `dispersionGamma μ ε ξ` on the open right half-plane
`{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_dispersionGamma {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (ξ : ℝ) :
    AnalyticOnNhd ℂ (dispersionGamma μ ε ξ) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hslit := dispersionRadicand_mem_slitPlane hμ hε ξ hs
  have hquad : AnalyticAt ℂ (fun z : ℂ ↦ (μ * ε : ℂ) * z ^ 2 + (ξ : ℂ) ^ 2) s := by fun_prop
  exact hquad.cpow analyticAt_const hslit

/-! ### 2. Bessel Memory Kernel `k₁` & Exact Laplace Transform Identities -/

/-- Dimensional Bessel memory kernel
$k_1(\xi, t) = \int_0^t \frac{c \xi}{t'} J_1(c \xi t')\,dt'$. -/
def besselKernelK1 (c ξ t : ℝ) : ℝ :=
  ∫ t' in (0 : ℝ)..t, (c * ξ / t') * Real.besselJ 1 (c * ξ * t')

/-- Definitional unfolding of `besselKernelK1`. -/
lemma besselKernelK1_def (c ξ t : ℝ) :
    besselKernelK1 c ξ t =
      ∫ t' in (0 : ℝ)..t, (c * ξ / t') * Real.besselJ 1 (c * ξ * t') := rfl

/-- Nondimensional Bessel memory kernel
$k_1(\xi, t) = \int_0^t \frac{\xi}{t'} J_1(\xi t')\,dt'$. -/
def nondimBesselKernelK1 (ξ t : ℝ) : ℝ :=
  ∫ t' in (0 : ℝ)..t, (ξ / t') * Real.besselJ 1 (ξ * t')

/-- Definitional unfolding of `nondimBesselKernelK1`. -/
lemma nondimBesselKernelK1_def (ξ t : ℝ) :
    nondimBesselKernelK1 ξ t = ∫ t' in (0 : ℝ)..t, (ξ / t') * Real.besselJ 1 (ξ * t') := rfl

/-- Reduction of `nondimBesselKernelK1` to `besselKernelK1 1`. -/
@[simp, grind =]
theorem nondimBesselKernelK1_eq (ξ t : ℝ) :
    nondimBesselKernelK1 ξ t = besselKernelK1 1 ξ t := by
  simp [nondimBesselKernelK1_def, besselKernelK1_def]

/-- Evenness of `Real.besselJRadial ν` on `ℝ`: `besselJRadial ν (-z) = besselJRadial ν z`. -/
theorem besselJRadial_neg (ν z : ℝ) :
    Real.besselJRadial ν (-z) = Real.besselJRadial ν z := by
  rw [Real.besselJRadial_def, Real.besselJRadial_def, neg_sq]

/-- Evenness of `Real.besselJ 0` on `ℝ`: `Real.besselJ 0 (-z) = Real.besselJ 0 z`. -/
theorem besselJ_zero_neg (z : ℝ) : Real.besselJ 0 (-z) = Real.besselJ 0 z := by
  simpa using Real.besselJ_int_neg 0 z

/-- Global identity `z * Real.besselJRadial 1 z = Real.besselJ 1 z` for every `z : ℝ`. -/
theorem mul_besselJRadial_one_eq_besselJ_one (z : ℝ) :
    z * Real.besselJRadial 1 z = Real.besselJ 1 z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hpos : 0 < -z := neg_pos.mpr hz
    have h := Real.besselJRadial_eq_rpow_neg_mul_besselJ 1 hpos
    rw [Real.rpow_neg_one, besselJRadial_neg, Real.odd_besselJ_one z] at h
    have hzne : z ≠ 0 := hz.ne
    field_simp [hzne] at h ⊢
    linarith
  · simp
  · have h := Real.besselJRadial_eq_rpow_neg_mul_besselJ 1 hz
    rw [Real.rpow_neg_one] at h
    have hzne : z ≠ 0 := hz.ne'
    rw [h]; field_simp [hzne]

/-- Removable-singularity identity: for all `t' ≠ 0` and all `c, ξ : ℝ`,
`(c * ξ / t') * Real.besselJ 1 (c * ξ * t') = (c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t')`. -/
theorem besselKernelK1_integrand_eq_besselJRadial (c ξ : ℝ) {t' : ℝ} (ht' : t' ≠ 0) :
    (c * ξ / t') * Real.besselJ 1 (c * ξ * t') =
      (c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') := by
  rw [← mul_besselJRadial_one_eq_besselJ_one (c * ξ * t')]
  field_simp [ht']

/-- Smooth removable-singularity integral representation of `besselKernelK1`: for all `c, ξ, t : ℝ`,
`besselKernelK1 c ξ t = ∫ t' in 0..t, (c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t')`. -/
theorem besselKernelK1_eq_integral_besselJRadial (c ξ t : ℝ) :
    besselKernelK1 c ξ t =
      ∫ t' in (0 : ℝ)..t, (c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') := by
  rw [besselKernelK1_def]
  refine intervalIntegral.integral_congr_ae ?_
  have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
    mem_ae_iff.mpr (by simp)
  filter_upwards [hzero] with t' ht' _
  exact besselKernelK1_integrand_eq_besselJRadial c ξ ht'

/-- Vanishing of `besselKernelK1` at `t = 0`. -/
@[simp, grind =]
theorem besselKernelK1_zero_time (c ξ : ℝ) : besselKernelK1 c ξ 0 = 0 := by
  simp [besselKernelK1_def]

/-- Vanishing of `besselKernelK1` at spatial frequency `ξ = 0`. -/
@[simp, grind =]
theorem besselKernelK1_zero_freq (c t : ℝ) : besselKernelK1 c 0 t = 0 := by
  simp [besselKernelK1_def]

/-- Evenness of `besselKernelK1` in the spatial wavenumber `ξ`. -/
@[simp, grind =]
theorem besselKernelK1_neg_freq (c ξ t : ℝ) :
    besselKernelK1 c (-ξ) t = besselKernelK1 c ξ t := by
  rw [besselKernelK1_eq_integral_besselJRadial, besselKernelK1_eq_integral_besselJRadial]
  refine intervalIntegral.integral_congr fun t' _ ↦ ?_
  rw [show c * -ξ * t' = -(c * ξ * t') by ring, besselJRadial_neg]
  ring

/-- Oddness of `besselKernelK1` in time `t`. -/
theorem besselKernelK1_neg_time (c ξ t : ℝ) :
    besselKernelK1 c ξ (-t) = -besselKernelK1 c ξ t := by
  rw [besselKernelK1_eq_integral_besselJRadial, besselKernelK1_eq_integral_besselJRadial]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t)
    (fun u ↦ (c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * u))
  rw [neg_zero] at h
  have hcongr : ∫ u in (0 : ℝ)..t, (c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * -u) =
      ∫ u in (0 : ℝ)..t, (c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * u) :=
    intervalIntegral.integral_congr fun u _ ↦ by
      rw [show c * ξ * -u = -(c * ξ * u) by ring, besselJRadial_neg]
  rw [hcongr] at h
  rw [h, intervalIntegral.integral_symm (-t) 0]

/-- Derivative of `t ↦ besselKernelK1 c ξ t` at every `t : ℝ` in smooth radial form. -/
theorem hasDerivAt_besselKernelK1 (c ξ t : ℝ) :
    HasDerivAt (besselKernelK1 c ξ) ((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t)) t := by
  have heq : besselKernelK1 c ξ =
      fun u ↦ ∫ t' in (0 : ℝ)..u, (c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') :=
    funext (besselKernelK1_eq_integral_besselJRadial c ξ)
  rw [heq]
  have hcont : Continuous (fun t' : ℝ ↦ (c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t')) :=
    continuous_const.mul ((Real.contDiff_besselJRadial 1).continuous.comp (by fun_prop))
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

/-- Derivative of `t ↦ besselKernelK1 c ξ t` for `t ≠ 0` in classical Bessel form. -/
theorem hasDerivAt_besselKernelK1_of_ne_zero (c ξ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (besselKernelK1 c ξ) ((c * ξ / t) * Real.besselJ 1 (c * ξ * t)) t := by
  rw [besselKernelK1_integrand_eq_besselJRadial c ξ ht]
  exact hasDerivAt_besselKernelK1 c ξ t

/-- Global `C^∞` smoothness of `t ↦ besselKernelK1 c ξ t` on `ℝ`. -/
@[fun_prop]
theorem contDiff_besselKernelK1 (c ξ : ℝ) : ContDiff ℝ ∞ (besselKernelK1 c ξ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_besselKernelK1 c ξ t).differentiableAt, ?_⟩
  have hderiv : deriv (besselKernelK1 c ξ) =
      fun t ↦ (c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t) :=
    funext fun t ↦ (hasDerivAt_besselKernelK1 c ξ t).deriv
  rw [hderiv]
  exact contDiff_const.mul ((Real.contDiff_besselJRadial 1).comp (by fun_prop))

/-- Continuity of `t ↦ besselKernelK1 c ξ t` on `ℝ`. -/
@[fun_prop]
theorem continuous_besselKernelK1 (c ξ : ℝ) : Continuous (besselKernelK1 c ξ) :=
  (contDiff_besselKernelK1 c ξ).continuous

/-- Bessel chain-rule derivative `d/dt' J_0(c ξ t') = -c ξ J_1(c ξ t')`. -/
theorem hasDerivAt_besselJ_zero_mul (c ξ t' : ℝ) :
    HasDerivAt (fun u ↦ Real.besselJ 0 (c * ξ * u))
      (-(c * ξ * Real.besselJ 1 (c * ξ * t'))) t' := by
  have hlin : HasDerivAt (fun u : ℝ ↦ c * ξ * u) (c * ξ) t' := by
    simpa using (hasDerivAt_id t').const_mul (c * ξ)
  exact ((Real.hasDerivAt_besselJ_zero (c * ξ * t')).comp t' hlin).congr_deriv (by ring)

/-- Pointwise bound `|Real.besselJRadial 1 z| ≤ 1 / 2` for every `z : ℝ`. -/
theorem abs_besselJRadial_one_le_half (z : ℝ) :
    |Real.besselJRadial 1 z| ≤ 1 / 2 := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hpos : 0 < -z := neg_pos.mpr hz
    rw [← besselJRadial_neg 1 z, Real.besselJRadial_eq_rpow_neg_mul_besselJ 1 hpos,
      Real.rpow_neg_one, abs_mul, abs_inv, abs_of_pos hpos]
    have hb := Real.abs_besselJ_le_div_Gamma (ν := 1) (x := -z) (by norm_num) hpos
    rw [Real.rpow_one, show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      Nat.factorial_one, Nat.cast_one, div_one] at hb
    have hzne : z ≠ 0 := hz.ne
    calc (-z)⁻¹ * |Real.besselJ 1 (-z)| ≤ (-z)⁻¹ * (-z / 2) :=
          mul_le_mul_of_nonneg_left hb (inv_pos.mpr hpos).le
      _ = 1 / 2 := by field_simp [hzne]
  · rw [Real.besselJRadial_zero, Real.rpow_neg_one,
      show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      Nat.factorial_one, Nat.cast_one, inv_one, mul_one]
    norm_num
  · rw [Real.besselJRadial_eq_rpow_neg_mul_besselJ 1 hz, Real.rpow_neg_one, abs_mul, abs_inv,
      abs_of_pos hz]
    have hb := Real.abs_besselJ_le_div_Gamma (ν := 1) (x := z) (by norm_num) hz
    rw [Real.rpow_one, show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      Nat.factorial_one, Nat.cast_one, div_one] at hb
    calc z⁻¹ * |Real.besselJ 1 z| ≤ z⁻¹ * (z / 2) :=
          mul_le_mul_of_nonneg_left hb (inv_pos.mpr hz).le
      _ = 1 / 2 := by field_simp [hz.ne']

/-- Linear growth bound `|besselKernelK1 c ξ t| ≤ (c * ξ) ^ 2 / 2 * |t|` for all `c, ξ, t : ℝ`. -/
theorem abs_besselKernelK1_le (c ξ t : ℝ) :
    |besselKernelK1 c ξ t| ≤ (c * ξ) ^ 2 / 2 * |t| := by
  rw [besselKernelK1_eq_integral_besselJRadial, ← Real.norm_eq_abs]
  have hb : ∀ t' ∈ Ι (0 : ℝ) t,
      ‖(c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t')‖ ≤ (c * ξ) ^ 2 / 2 := by
    intro t' _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hrad := abs_besselJRadial_one_le_half (c * ξ * t')
    nlinarith [sq_nonneg (c * ξ)]
  simpa [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hb

private lemma real_laplace_cos {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.cos (b * t) * Real.exp (-σ * t) = σ / (σ ^ 2 + b ^ 2) := by
  have hc : ((-σ : ℂ) + Complex.I * b).re < 0 := by simp [hσ]
  have hc_ne : (-σ : ℂ) + Complex.I * b ≠ 0 := fun h ↦ hc.ne (by rw [h, Complex.zero_re])
  have hint := integrableOn_exp_mul_complex_Ioi hc 0
  have heval := integral_exp_mul_complex_Ioi hc 0
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at heval
  have hre := congrArg Complex.re heval
  have hlhs : (∫ x in Ioi (0 : ℝ), Complex.exp (((-σ : ℂ) + Complex.I * b) * x)).re =
      ∫ x in Ioi (0 : ℝ), Real.cos (b * x) * Real.exp (-σ * x) := by
    rw [← RCLike.re_to_complex, ← integral_re hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [RCLike.re_to_complex]
    have hexp : ((-σ : ℂ) + Complex.I * b) * (x : ℂ) =
        ((-σ * x : ℝ) : ℂ) + ((b * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, mul_comm]
  have hrhs : (-1 / ((-σ : ℂ) + Complex.I * b)).re = σ / (σ ^ 2 + b ^ 2) := by
    have hdiv : (-1 : ℂ) / ((-σ : ℂ) + Complex.I * b) =
        ((σ : ℂ) + Complex.I * b) / (((σ ^ 2 + b ^ 2 : ℝ) : ℂ)) := by
      have hdenom : (((σ ^ 2 + b ^ 2 : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast (by positivity : σ ^ 2 + b ^ 2 ≠ 0)
      field_simp [hc_ne, hdenom]
      push_cast; linear_combination -((b : ℂ) ^ 2) * Complex.I_sq
    rw [hdiv, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  exact hlhs.symm.trans (hre.trans hrhs)

private lemma integral_zero_pi_div_sq_add_sin_sq {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, σ / (σ ^ 2 + a ^ 2 * Real.sin θ ^ 2) =
      Real.pi / Real.sqrt (σ ^ 2 + a ^ 2) := by
  let r : ℝ := Real.sqrt (σ ^ 2 + a ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = σ ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  let f : ℝ → ℝ := fun θ ↦ σ / (σ ^ 2 + a ^ 2 * Real.sin θ ^ 2)
  have hf_cont : Continuous f := by
    refine continuous_const.div (by fun_prop) fun θ ↦ ?_
    have : 0 < σ ^ 2 + a ^ 2 * Real.sin θ ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (by positivity)
    exact this.ne'
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, f θ =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) + ∫ θ in (Real.pi / 2)..Real.pi, f θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 (Real.pi / 2))
      (hf_cont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hsym : ∫ θ in (Real.pi / 2)..Real.pi, f θ = ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
    have hsub := intervalIntegral.integral_comp_sub_left f Real.pi
      (a := 0) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [f]
    rw [Real.sin_pi_sub]
  let F : ℝ → ℝ := fun θ ↦ r⁻¹ * Real.arctan (r * Real.tan θ / σ)
  have hF_deriv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt F (f θ) θ := by
    intro θ hθ
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    have htan : HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ :=
      Real.hasDerivAt_tan hcos_pos.ne'
    have hinner : HasDerivAt (fun u ↦ r * Real.tan u / σ)
        (r / σ * (1 / Real.cos θ ^ 2)) θ := by
      convert (htan.const_mul r).div_const σ using 1; ring
    have hd := hinner.arctan.const_mul r⁻¹
    refine hd.congr_deriv ?_
    dsimp only [f]
    rw [Real.tan_eq_sin_div_cos]
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hden1 : σ ^ 2 * Real.cos θ ^ 2 + r ^ 2 * Real.sin θ ^ 2 =
        σ ^ 2 + a ^ 2 * Real.sin θ ^ 2 := by
      rw [hr_sq]; linear_combination σ ^ 2 * hsc
    have hden2 : 1 + (r * (Real.sin θ / Real.cos θ) / σ) ^ 2 =
        (σ ^ 2 + a ^ 2 * Real.sin θ ^ 2) / (σ ^ 2 * Real.cos θ ^ 2) := by
      rw [← hden1]; field_simp [hσ.ne', hcos_pos.ne']
    have hden_pos : 0 < σ ^ 2 + a ^ 2 * Real.sin θ ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (by positivity)
    rw [hden2]
    field_simp [hr.ne', hσ.ne', hcos_pos.ne', hden_pos.ne']
  let G : ℝ → ℝ := Function.update F (Real.pi / 2) (r⁻¹ * (Real.pi / 2))
  have hG_deriv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt G (f θ) θ := by
    intro θ hθ
    refine (hF_deriv θ hθ).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hθ.2.ne] with u hu
    exact Function.update_of_ne hu _ _
  have hG_cont : ContinuousOn G (Icc 0 (Real.pi / 2)) := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · rw [ContinuousWithinAt]
      have hGpi2_eq : G (Real.pi / 2) = r⁻¹ * (Real.pi / 2) := Function.update_self _ _ _
      rw [hGpi2_eq]
      have htend : Tendsto F (𝓝[<] (Real.pi / 2)) (𝓝 (r⁻¹ * (Real.pi / 2))) := by
        have hmul : Tendsto (fun u ↦ (r / σ) * Real.tan u) (𝓝[<] (Real.pi / 2)) atTop :=
          tendsto_const_nhds.pos_mul_atTop (div_pos hr hσ) Real.tendsto_tan_pi_div_two
        have hmul' : Tendsto (fun u ↦ r * Real.tan u / σ) (𝓝[<] (Real.pi / 2)) atTop :=
          hmul.congr fun u ↦ by ring
        exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
          hmul').const_mul r⁻¹
      rw [Metric.tendsto_nhdsWithin_nhds] at htend ⊢
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := htend ε hε
      refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hu.2 with rfl | hult
      · simpa [hGpi2_eq] using hε
      · simpa [G, Function.update_of_ne hult.ne] using hball hult hdist
    · have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hlt⟩
      have hF_at : ContinuousAt F θ := by
        refine continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp ?_)
        exact ((Real.continuousAt_tan.mpr hcos_pos.ne').const_mul r).div_const σ
      refine hF_at.continuousWithinAt.congr_of_eventuallyEq ?_ (Function.update_of_ne hlt.ne _ _)
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hlt.ne)] with u hu
      exact Function.update_of_ne hu _ _
  have hhalf_le : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hhalf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hhalf_le hG_cont hG_deriv
    (hf_cont.intervalIntegrable 0 (Real.pi / 2))
  have hG0 : G 0 = 0 := by
    have hne : (0 : ℝ) ≠ Real.pi / 2 := (div_pos Real.pi_pos two_pos).ne
    simp [G, F, Function.update_of_ne hne]
  have hGpi2 : G (Real.pi / 2) = r⁻¹ * (Real.pi / 2) := Function.update_self _ _ _
  rw [hGpi2, hG0, sub_zero] at hhalf
  change ∫ θ in (0 : ℝ)..Real.pi, f θ = Real.pi / r
  rw [hsplit, hsym, hhalf]
  field_simp [hr.ne']; ring

private lemma real_laplace_besselJ_zero (a : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in Ioi (0 : ℝ), Real.besselJ 0 (a * t) * Real.exp (-σ * t) =
      (Real.sqrt (σ ^ 2 + a ^ 2))⁻¹ := by
  let μ_t : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ν_θ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Real.pi)
  let H : ℝ → ℝ → ℝ := fun t θ ↦ Real.cos (a * t * Real.sin θ) * Real.exp (-σ * t)
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) (μ_t.prod ν_θ) :=
    (by fun_prop : Continuous (Function.uncurry H)).aestronglyMeasurable
  have hH_int : Integrable (Function.uncurry H) (μ_t.prod ν_θ) := by
    refine Integrable.mono'
      ((exp_neg_integrableOn_Ioi 0 hσ).mul_prod
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))))
      hH_meas (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, H]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one, mul_comm]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hlhs : ∫ t in Ioi (0 : ℝ), Real.besselJ 0 (a * t) * Real.exp (-σ * t) =
      Real.pi⁻¹ * ∫ t, ∫ θ, H t θ ∂ν_θ ∂μ_t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [H, ν_θ]
    have hb0 := Real.besselJ_int_eq_integral 0 (a * t)
    simp only [Int.cast_zero, zero_mul, sub_zero] at hb0
    rw [hb0, mul_assoc, ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le Real.pi_pos.le]
  have hswap : ∫ t, ∫ θ, H t θ ∂ν_θ ∂μ_t = ∫ θ, ∫ t, H t θ ∂μ_t ∂ν_θ :=
    integral_integral_swap hH_int
  have hrhs : ∫ θ, ∫ t, H t θ ∂μ_t ∂ν_θ =
      ∫ θ in (0 : ℝ)..Real.pi, σ / (σ ^ 2 + a ^ 2 * Real.sin θ ^ 2) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    dsimp only [H, μ_t]
    have heq : (fun t : ℝ ↦ Real.cos (a * t * Real.sin θ) * Real.exp (-σ * t)) =
        fun t : ℝ ↦ Real.cos ((a * Real.sin θ) * t) * Real.exp (-σ * t) := by
      ext t; ring_nf
    rw [heq, real_laplace_cos hσ (a * Real.sin θ), mul_pow]
  rw [hlhs, hswap, hrhs, integral_zero_pi_div_sq_add_sin_sq hσ a]
  field_simp [Real.pi_ne_zero]

/-- Integrability of the Laplace integrand of `Real.besselJ 0 (a * t)` for `0 < s.re`. -/
theorem integrableOn_besselJ_zero_laplace (a : ℝ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (Real.besselJ 0 (a * t) : ℂ) * Complex.exp (-s * t)) (Ici 0) := by
  have hb0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_int 0
  have hcont : Continuous (fun t : ℝ ↦ (Real.besselJ 0 (a * t) : ℂ)) :=
    Complex.continuous_ofReal.comp (hb0.comp (continuous_const.mul continuous_id))
  refine TauCeti.integrableOn_mul_cexp_neg_mul (M := 1) hcont.aestronglyMeasurable
    (fun t _ ↦ ?_) hs
  simpa [Complex.norm_real, Real.norm_eq_abs] using Real.abs_besselJ_int_le_one 0 (a * t)

/-- **Laplace transform of `J₀(a t)`**: for all `a : ℝ` and `0 < s.re`,
`scalarLaplace (fun t ↦ (Real.besselJ 0 (a * t) : ℂ)) s = ((s ^ 2 + a ^ 2) ^ (1 / 2 : ℂ))⁻¹`. -/
theorem scalarLaplace_besselJ_zero (a : ℝ) {s : ℂ} (hs : 0 < s.re) :
    scalarLaplace (fun t ↦ (Real.besselJ 0 (a * t) : ℂ)) s =
      ((s ^ 2 + (a : ℂ) ^ 2) ^ (1 / 2 : ℂ))⁻¹ := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U :=
    (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  let L : ℂ → ℂ := scalarLaplace (fun t ↦ (Real.besselJ 0 (a * t) : ℂ))
  let R : ℂ → ℂ := fun z ↦ ((z ^ 2 + (a : ℂ) ^ 2) ^ (1 / 2 : ℂ))⁻¹
  have hL_diff : DifferentiableOn ℂ L U := by
    refine TauCeti.differentiableOn_integral_mul_cexp_neg_mul (M := 1) fun t _ ↦ ?_
    simpa [Complex.norm_real, Real.norm_eq_abs] using Real.abs_besselJ_int_le_one 0 (a * t)
  have hL_an : AnalyticOnNhd ℂ L U := hL_diff.analyticOnNhd hU_open
  have hR_an : AnalyticOnNhd ℂ R U := by
    intro z hz
    have hslit : z ^ 2 + (a : ℂ) ^ 2 ∈ Complex.slitPlane := by
      simpa using dispersionRadicand_mem_slitPlane zero_lt_one zero_lt_one a hz
    have hcpow : AnalyticAt ℂ (fun w : ℂ ↦ (w ^ 2 + (a : ℂ) ^ 2) ^ (1 / 2 : ℂ)) z :=
      (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2 + (a : ℂ) ^ 2) z).cpow
        analyticAt_const hslit
    have hne : (z ^ 2 + (a : ℂ) ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := by
      intro h0
      have hre := dispersionGamma_re_pos zero_lt_one zero_lt_one a hz
      rw [dispersionGamma_def] at hre
      simp only [Complex.ofReal_one, one_mul] at hre
      rw [h0, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    exact hcpow.inv hne
  have hreal_eq : ∀ σ : ℝ, 0 < σ → L (σ : ℂ) = R (σ : ℂ) := by
    intro σ hσ
    dsimp only [L, R, scalarLaplace]
    rw [integral_Ici_eq_integral_Ioi]
    have hcongr : (fun t : ℝ ↦ (Real.besselJ 0 (a * t) : ℂ) * Complex.exp (-(σ : ℂ) * t)) =
        fun t : ℝ ↦ ((Real.besselJ 0 (a * t) * Real.exp (-σ * t) : ℝ) : ℂ) := by
      ext t
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2; push_cast; ring
    rw [hcongr, integral_complex_ofReal, real_laplace_besselJ_zero a hσ]
    have hpow : (((σ : ℂ) ^ 2 + (a : ℂ) ^ 2) ^ (1 / 2 : ℂ)) =
        (Real.sqrt (σ ^ 2 + a ^ 2) : ℂ) := by
      have hsum : (σ : ℂ) ^ 2 + (a : ℂ) ^ 2 = ((σ ^ 2 + a ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsum, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast; rfl
    rw [hpow, Complex.ofReal_inv]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), L z = R z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, h1W, hWV⟩ := hV
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open 1 h1W
    let σ : ℝ := 1 + δ / 2
    have hσ_pos : 0 < σ := by dsimp [σ]; linarith
    have hmemW : (σ : ℂ) ∈ W := by
      apply hball
      rw [Metric.mem_ball, Complex.dist_eq,
        show (σ : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) by dsimp [σ]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    have hne1 : (σ : ℂ) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp [σ] at this
      linarith
    exact ⟨(σ : ℂ), hWV ⟨hmemW, hne1⟩, hreal_eq σ hσ_pos⟩
  exact hL_an.eqOn_of_preconnected_of_frequently_eq hR_an hU_conn (by simp [U]) hfreq hs

/-- Integrability of the Laplace integrand of `(c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t)`
for `0 < s.re`. -/
theorem integrableOn_besselJRadial_one_laplace (c ξ : ℝ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
      (fun t : ℝ ↦ (((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t) : ℝ) : ℂ) *
        Complex.exp (-s * t)) (Ici 0) := by
  have hcont : Continuous
      (fun t : ℝ ↦ (((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.mul ((Real.contDiff_besselJRadial 1).continuous.comp (by fun_prop)))
  refine TauCeti.integrableOn_mul_cexp_neg_mul (M := (c * ξ) ^ 2 / 2)
    hcont.aestronglyMeasurable (fun t _ ↦ ?_) hs
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hrad := abs_besselJRadial_one_le_half (c * ξ * t)
  nlinarith [sq_nonneg (c * ξ)]

/-- Integrability of the Laplace integrand of `besselKernelK1 c ξ` on `[0, ∞)` for `0 < s.re`. -/
theorem integrableOn_besselKernelK1_laplace (c ξ : ℝ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (besselKernelK1 c ξ t : ℂ) * Complex.exp (-s * t)) (Ici 0) := by
  have hdom : IntegrableOn
      (fun t : ℝ ↦ ((c * ξ) ^ 2 / s.re) * Real.exp (-(s.re / 2) * t)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (exp_neg_integrableOn_Ioi 0 (half_pos hs)).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (besselKernelK1 c ξ t : ℂ) * Complex.exp (-s * t))
      (volume.restrict (Ici 0)) :=
    ((Complex.continuous_ofReal.comp (continuous_besselKernelK1 c ξ)).mul
      (by fun_prop)).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    Complex.re_mul_ofReal, Complex.neg_re]
  have ht_exp : t * Real.exp (-s.re * t) ≤ (2 / s.re) * Real.exp (-(s.re / 2) * t) := by
    have hle : (s.re / 2) * t ≤ Real.exp ((s.re / 2) * t) :=
      (Real.add_one_le_exp ((s.re / 2) * t)).trans' (by linarith)
    have ht_le : t ≤ (2 / s.re) * Real.exp ((s.re / 2) * t) := by
      have hpos : 0 < s.re / 2 := half_pos hs
      calc t = (2 / s.re) * ((s.re / 2) * t) := by field_simp [hs.ne']
        _ ≤ (2 / s.re) * Real.exp ((s.re / 2) * t) := by gcongr
    calc t * Real.exp (-s.re * t)
        ≤ ((2 / s.re) * Real.exp ((s.re / 2) * t)) * Real.exp (-s.re * t) := by gcongr
      _ = (2 / s.re) * Real.exp (-(s.re / 2) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hk1 := abs_besselKernelK1_le c ξ t
  rw [abs_of_nonneg ht] at hk1
  calc |besselKernelK1 c ξ t| * Real.exp (-s.re * t)
      ≤ ((c * ξ) ^ 2 / 2 * t) * Real.exp (-s.re * t) := by gcongr
    _ = ((c * ξ) ^ 2 / 2) * (t * Real.exp (-s.re * t)) := by ring
    _ ≤ ((c * ξ) ^ 2 / 2) * ((2 / s.re) * Real.exp (-(s.re / 2) * t)) := by gcongr
    _ = ((c * ξ) ^ 2 / s.re) * Real.exp (-(s.re / 2) * t) := by field_simp [hs.ne']

/-- Laplace transform of the Bessel memory kernel `besselKernelK1 c ξ`: for `0 < s.re`,
`scalarLaplace (k₁(c, ξ, ·)) s = ((s ^ 2 + (c * ξ) ^ 2) ^ (1 / 2) - s) / s`. -/
theorem scalarLaplace_besselKernelK1 (c ξ : ℝ) {s : ℂ} (hs : 0 < s.re) :
    scalarLaplace (fun t ↦ (besselKernelK1 c ξ t : ℂ)) s =
      ((s ^ 2 + ((c * ξ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ) - s) / s := by
  have hs_ne : s ≠ 0 := fun h ↦ hs.ne (by rw [h, Complex.zero_re])
  have hconv : (fun t : ℝ ↦ (besselKernelK1 c ξ t : ℂ)) =
      causalConv (fun τ ↦ (((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * τ) : ℝ) : ℂ))
        (fun _ ↦ (1 : ℂ)) := by
    ext t
    rw [besselKernelK1_eq_integral_besselJRadial, causalConv_def,
      ← intervalIntegral.integral_ofReal]
    simp
  have h1_int : IntegrableOn (fun t : ℝ ↦ (1 : ℂ) * Complex.exp (-s * t)) (Ici 0) :=
    TauCeti.integrableOn_mul_cexp_neg_mul (M := 1) measurable_const.aestronglyMeasurable
      (fun _ _ ↦ by simp) hs
  have h1_lap : scalarLaplace (fun _ ↦ (1 : ℂ)) s = s⁻¹ := by
    rw [scalarLaplace_def, integral_Ici_eq_integral_Ioi]
    simp only [one_mul]
    rw [integral_exp_mul_complex_Ioi (by simp [hs]) 0, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    field_simp [hs_ne]
  have hrad_int := integrableOn_besselJRadial_one_laplace c ξ hs
  rw [hconv, scalarLaplace_causalConv hrad_int h1_int, h1_lap]
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U :=
    (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  let L : ℂ → ℂ := scalarLaplace
    (fun τ ↦ (((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * τ) : ℝ) : ℂ))
  let R : ℂ → ℂ := fun z ↦ (z ^ 2 + ((c * ξ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ) - z
  suffices hLR : L s = R s by
    change L s * s⁻¹ = R s / s
    rw [hLR, div_eq_mul_inv]
  have hL_diff : DifferentiableOn ℂ L U := by
    refine TauCeti.differentiableOn_integral_mul_cexp_neg_mul (M := (c * ξ) ^ 2 / 2) fun t _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hrad := abs_besselJRadial_one_le_half (c * ξ * t)
    nlinarith [sq_nonneg (c * ξ)]
  have hL_an : AnalyticOnNhd ℂ L U := hL_diff.analyticOnNhd hU_open
  have hR_an : AnalyticOnNhd ℂ R U := by
    intro z hz
    have hslit : z ^ 2 + ((c * ξ : ℝ) : ℂ) ^ 2 ∈ Complex.slitPlane := by
      simpa using dispersionRadicand_mem_slitPlane zero_lt_one zero_lt_one (c * ξ) hz
    have hcpow : AnalyticAt ℂ (fun w : ℂ ↦ (w ^ 2 + ((c * ξ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ)) z :=
      (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2 + ((c * ξ : ℝ) : ℂ) ^ 2) z).cpow
        analyticAt_const hslit
    exact hcpow.sub analyticAt_id
  have hreal_eq : ∀ σ : ℝ, 0 < σ → L (σ : ℂ) = R (σ : ℂ) := by
    intro σ hσ
    let g_r : ℝ → ℝ := fun τ ↦ (c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * τ)
    have hg_cont : Continuous g_r :=
      continuous_const.mul ((Real.contDiff_besselJRadial 1).continuous.comp (by fun_prop))
    let LR_real : ℝ → ℝ := fun x ↦
      (∫ τ in Ioi (0 : ℝ), g_r τ * Real.exp (-x * τ)) - (Real.sqrt (x ^ 2 + (c * ξ) ^ 2) - x)
    have hderiv_zero : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt LR_real 0 x := by
      intro x (hx : 0 < x)
      let δ : ℝ := x / 2
      have hδ : 0 < δ := half_pos hx
      have hball : Metric.ball x δ ∈ 𝓝 x := Metric.ball_mem_nhds x hδ
      let μ_ioi : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
      have hb_int : Integrable (fun τ : ℝ ↦ ((c * ξ) ^ 2 / 2 * τ) * Real.exp (-δ * τ)) μ_ioi := by
        have hdom_exp : IntegrableOn (fun τ : ℝ ↦ ((c * ξ) ^ 2 / δ) * Real.exp (-(δ / 2) * τ))
            (Ioi 0) := (exp_neg_integrableOn_Ioi 0 (half_pos hδ)).const_mul _
        refine hdom_exp.mono' (by fun_prop)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_pos hτ, abs_of_pos (Real.exp_pos _)]
        have hle : (δ / 2) * τ ≤ Real.exp ((δ / 2) * τ) :=
          (Real.add_one_le_exp ((δ / 2) * τ)).trans' (by linarith)
        have hτ_le : τ ≤ (2 / δ) * Real.exp ((δ / 2) * τ) := by
          calc τ = (2 / δ) * ((δ / 2) * τ) := by field_simp [hδ.ne']
            _ ≤ (2 / δ) * Real.exp ((δ / 2) * τ) := by gcongr
        calc (c * ξ) ^ 2 / 2 * τ * Real.exp (-δ * τ)
            = ((c * ξ) ^ 2 / 2) * (τ * Real.exp (-δ * τ)) := by ring
          _ ≤ ((c * ξ) ^ 2 / 2) * (((2 / δ) * Real.exp ((δ / 2) * τ)) * Real.exp (-δ * τ)) := by
              gcongr
          _ = ((c * ξ) ^ 2 / δ) * Real.exp (-(δ / 2) * τ) := by
              rw [mul_assoc (2 / δ), ← Real.exp_add]
              have hexp : δ / 2 * τ + -δ * τ = -(δ / 2) * τ := by ring
              rw [hexp]; field_simp [hδ.ne']
      have h_int_x : Integrable (fun τ : ℝ ↦ g_r τ * Real.exp (-x * τ)) μ_ioi := by
        refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hx).const_mul ((c * ξ) ^ 2 / 2))
          (hg_cont.mul (by fun_prop)).aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        dsimp [g_r]
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        nlinarith [abs_besselJRadial_one_le_half (c * ξ * τ), sq_nonneg (c * ξ)]
      have hd_int : HasDerivAt (fun y : ℝ ↦ ∫ τ, g_r τ * Real.exp (-y * τ) ∂μ_ioi)
          (∫ τ, -(τ * g_r τ) * Real.exp (-x * τ) ∂μ_ioi) x := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ_ioi)
          (F := fun y τ ↦ g_r τ * Real.exp (-y * τ))
          (F' := fun y τ ↦ -(τ * g_r τ) * Real.exp (-y * τ))
          (bound := fun τ ↦ ((c * ξ) ^ 2 / 2 * τ) * Real.exp (-δ * τ))
          hball
          (Eventually.of_forall fun y ↦ (hg_cont.mul (by fun_prop)).aestronglyMeasurable)
          h_int_x
          (((continuous_id.mul hg_cont).neg.mul (by fun_prop)).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun τ (hτ : 0 < τ) y hy ↦ ?_)
          hb_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ y _ ↦ ?_)).2
        · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
          have hy_gt : δ < y := by dsimp [δ] at hy ⊢; linarith
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_pos hτ,
            abs_of_pos (Real.exp_pos _)]
          have hg_le : |g_r τ| ≤ (c * ξ) ^ 2 / 2 := by
            dsimp [g_r]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            nlinarith [abs_besselJRadial_one_le_half (c * ξ * τ), sq_nonneg (c * ξ)]
          have hexp_le : Real.exp (-y * τ) ≤ Real.exp (-δ * τ) :=
            Real.exp_le_exp.mpr (by nlinarith)
          calc τ * |g_r τ| * Real.exp (-y * τ)
              ≤ τ * ((c * ξ) ^ 2 / 2) * Real.exp (-δ * τ) := by gcongr
            _ = (c * ξ) ^ 2 / 2 * τ * Real.exp (-δ * τ) := by ring
        · have hlin : HasDerivAt (fun z : ℝ ↦ -z * τ) (-τ) y := by
            simpa using ((hasDerivAt_id y).neg.mul_const τ)
          exact (hlin.exp.const_mul (g_r τ)).congr_deriv (by ring)
      have hibp_val : ∫ τ, -(τ * g_r τ) * Real.exp (-x * τ) ∂μ_ioi =
          x / Real.sqrt (x ^ 2 + (c * ξ) ^ 2) - 1 := by
        let H_ibp : ℝ → ℝ := fun τ ↦ Real.besselJ 0 (c * ξ * τ) * Real.exp (-x * τ)
        let H_ibp' : ℝ → ℝ := fun τ ↦
          (-(τ * g_r τ) - x * Real.besselJ 0 (c * ξ * τ)) * Real.exp (-x * τ)
        have hH_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivAt H_ibp (H_ibp' τ) τ := by
          intro τ _
          have hd1 := hasDerivAt_besselJ_zero_mul c ξ τ
          have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-x * u)) (-x * Real.exp (-x * τ)) τ := by
            have hlin : HasDerivAt (fun u : ℝ ↦ -x * u) (-x) τ := by
              simpa using (hasDerivAt_id τ).const_mul (-x)
            exact hlin.exp.congr_deriv (by ring)
          refine (hd1.mul hd2).congr_deriv ?_
          have hrad_eq : τ * g_r τ = c * ξ * Real.besselJ 1 (c * ξ * τ) := by
            dsimp [g_r]
            calc τ * ((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * τ))
                = (c * ξ) * ((c * ξ * τ) * Real.besselJRadial 1 (c * ξ * τ)) := by ring
              _ = c * ξ * Real.besselJ 1 (c * ξ * τ) := by
                  rw [mul_besselJRadial_one_eq_besselJ_one]
          dsimp [H_ibp']; rw [hrad_eq]; ring
        have h1_ioi : IntegrableOn (fun τ : ℝ ↦ -(τ * g_r τ) * Real.exp (-x * τ)) (Ioi 0) := by
          refine hb_int.mono'
            (((continuous_id.mul hg_cont).neg.mul (by fun_prop)).aestronglyMeasurable)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_pos hτ,
            abs_of_pos (Real.exp_pos _)]
          have hg_le : |g_r τ| ≤ (c * ξ) ^ 2 / 2 := by
            dsimp [g_r]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            nlinarith [abs_besselJRadial_one_le_half (c * ξ * τ), sq_nonneg (c * ξ)]
          have hexp_le : Real.exp (-x * τ) ≤ Real.exp (-δ * τ) :=
            Real.exp_le_exp.mpr (by dsimp [δ]; nlinarith)
          calc τ * |g_r τ| * Real.exp (-x * τ)
              ≤ τ * ((c * ξ) ^ 2 / 2) * Real.exp (-δ * τ) := by gcongr
            _ = (c * ξ) ^ 2 / 2 * τ * Real.exp (-δ * τ) := by ring
        have h2_ioi : IntegrableOn
            (fun τ : ℝ ↦ (x * Real.besselJ 0 (c * ξ * τ)) * Real.exp (-x * τ)) (Ioi 0) := by
          have hb0_c : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_int 0
          have hb0_cont : Continuous
              (fun τ : ℝ ↦ (x * Real.besselJ 0 (c * ξ * τ)) * Real.exp (-x * τ)) :=
            (continuous_const.mul (hb0_c.comp (continuous_const.mul continuous_id))).mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_id))
          refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hx).const_mul x)
            hb0_cont.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (Real.exp_pos _)]
          have hb0 : |Real.besselJ 0 (c * ξ * τ)| ≤ 1 := by
            simpa using Real.abs_besselJ_int_le_one 0 (c * ξ * τ)
          calc x * |Real.besselJ 0 (c * ξ * τ)| * Real.exp (-x * τ)
              ≤ x * 1 * Real.exp (-x * τ) := by gcongr
            _ = x * Real.exp (-x * τ) := by ring
        have hH'_int : IntegrableOn H_ibp' (Ioi 0) := by
          have heq : H_ibp' = fun τ ↦ -(τ * g_r τ) * Real.exp (-x * τ) -
              (x * Real.besselJ 0 (c * ξ * τ)) * Real.exp (-x * τ) := by
            ext τ; dsimp [H_ibp']; ring
          rw [heq]; exact h1_ioi.sub h2_ioi
        have hH_tend : Tendsto H_ibp atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun τ ↦ ?_)
            (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hx)))
          rw [Real.norm_eq_abs]
          dsimp [H_ibp]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hb0 : |Real.besselJ 0 (c * ξ * τ)| ≤ 1 := by
            simpa using Real.abs_besselJ_int_le_one 0 (c * ξ * τ)
          exact mul_le_of_le_one_left (Real.exp_pos _).le hb0
        have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv hH'_int hH_tend
        have hH0 : H_ibp 0 = 1 := by simp [H_ibp]
        rw [hH0, zero_sub] at hftc
        have hsplit_int : ∫ τ in Ioi (0 : ℝ), H_ibp' τ =
            (∫ τ in Ioi (0 : ℝ), -(τ * g_r τ) * Real.exp (-x * τ)) -
              x * ∫ τ in Ioi (0 : ℝ), Real.besselJ 0 (c * ξ * τ) * Real.exp (-x * τ) := by
          have heq : H_ibp' = fun τ ↦ -(τ * g_r τ) * Real.exp (-x * τ) -
              x * (Real.besselJ 0 (c * ξ * τ) * Real.exp (-x * τ)) := by
            ext τ; dsimp [H_ibp']; ring
          have h2' : IntegrableOn
              (fun τ : ℝ ↦ x * (Real.besselJ 0 (c * ξ * τ) * Real.exp (-x * τ))) (Ioi 0) :=
            h2_ioi.congr_fun (fun τ _ ↦ by ring) measurableSet_Ioi
          rw [heq, integral_sub h1_ioi h2', integral_const_mul]
        rw [hsplit_int, real_laplace_besselJ_zero (c * ξ) hx] at hftc
        change ∫ τ in Ioi (0 : ℝ), -(τ * g_r τ) * Real.exp (-x * τ) = _
        linarith [show x * (Real.sqrt (x ^ 2 + (c * ξ) ^ 2))⁻¹ =
          x / Real.sqrt (x ^ 2 + (c * ξ) ^ 2) from (div_eq_mul_inv _ _).symm]
      have hd_rhs : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 + (c * ξ) ^ 2) - y)
          (x / Real.sqrt (x ^ 2 + (c * ξ) ^ 2) - 1) x := by
        have hpos_sq : 0 < x ^ 2 + (c * ξ) ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx)
          (sq_nonneg _)
        have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 + (c * ξ) ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).add_const ((c * ξ) ^ 2)
        have hsqrt := (hsq.sqrt hpos_sq.ne').sub (hasDerivAt_id x)
        refine hsqrt.congr_deriv ?_
        field_simp [Real.sqrt_ne_zero'.mpr hpos_sq]
      exact (hd_int.sub hd_rhs).congr_deriv (by rw [hibp_val]; ring)
    have hconst : ∀ x > 0, LR_real x = LR_real σ := fun x hx ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun y hy ↦ (hderiv_zero y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hderiv_zero y hy).deriv) hx hσ
    have htend0 : Tendsto LR_real atTop (𝓝 0) := by
      have ht1 : Tendsto (fun x : ℝ ↦ ∫ τ in Ioi (0 : ℝ), g_r τ * Real.exp (-x * τ)) atTop
          (𝓝 0) := by
        have hbound_zero : Tendsto (fun x : ℝ ↦ ((c * ξ) ^ 2 / 2) * x⁻¹) atTop (𝓝 0) := by
          have h := tendsto_inv_atTop_zero.const_mul ((c * ξ) ^ 2 / 2)
          rwa [mul_zero] at h
        refine squeeze_zero_norm' ?_ hbound_zero
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x (hx : 0 < x)
        have hdom_x : IntegrableOn (fun τ : ℝ ↦ ((c * ξ) ^ 2 / 2) * Real.exp (-x * τ))
            (Ioi 0) := (exp_neg_integrableOn_Ioi 0 hx).const_mul _
        have h_bound : ∀ τ ∈ Ioi (0 : ℝ),
            ‖g_r τ * Real.exp (-x * τ)‖ ≤ ((c * ξ) ^ 2 / 2) * Real.exp (-x * τ) := by
          intro τ _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          dsimp only [g_r]
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          nlinarith [abs_besselJRadial_one_le_half (c * ξ * τ), sq_nonneg (c * ξ)]
        have h_int_x : IntegrableOn (fun τ : ℝ ↦ g_r τ * Real.exp (-x * τ)) (Ioi 0) :=
          hdom_x.mono' (hg_cont.mul (by fun_prop)).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioi h_bound)
        have hle : ‖∫ τ in Ioi (0 : ℝ), g_r τ * Real.exp (-x * τ)‖ ≤
            ∫ τ in Ioi (0 : ℝ), ((c * ξ) ^ 2 / 2) * Real.exp (-x * τ) :=
          (norm_integral_le_integral_norm _).trans
            (integral_mono_ae (h_int_x.norm) hdom_x
              (ae_restrict_of_forall_mem measurableSet_Ioi h_bound))
        have heval : ∫ τ in Ioi (0 : ℝ), ((c * ξ) ^ 2 / 2) * Real.exp (-x * τ) =
            ((c * ξ) ^ 2 / 2) * x⁻¹ := by
          rw [integral_const_mul,
            show (fun τ : ℝ ↦ Real.exp (-x * τ)) = fun τ : ℝ ↦ Real.exp ((-x) * τ) from rfl,
            integral_exp_mul_Ioi (neg_lt_zero.mpr hx) 0, mul_zero, Real.exp_zero]
          field_simp [hx.ne']
        exact hle.trans_eq heval
      have ht2 : Tendsto (fun x : ℝ ↦ Real.sqrt (x ^ 2 + (c * ξ) ^ 2) - x) atTop (𝓝 0) := by
        have hbound_zero : Tendsto (fun x : ℝ ↦ (c * ξ) ^ 2 * x⁻¹) atTop (𝓝 0) := by
          have h := tendsto_inv_atTop_zero.const_mul ((c * ξ) ^ 2)
          rwa [mul_zero] at h
        refine squeeze_zero_norm' ?_ hbound_zero
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x (hx : 0 < x)
        have hpos_sum : 0 < Real.sqrt (x ^ 2 + (c * ξ) ^ 2) + x := by positivity
        have hsq_eq : Real.sqrt (x ^ 2 + (c * ξ) ^ 2) ^ 2 = x ^ 2 + (c * ξ) ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hdiff : Real.sqrt (x ^ 2 + (c * ξ) ^ 2) - x =
            (c * ξ) ^ 2 / (Real.sqrt (x ^ 2 + (c * ξ) ^ 2) + x) := by
          rw [eq_div_iff hpos_sum.ne']
          linear_combination hsq_eq
        have hge : x ≤ Real.sqrt (x ^ 2 + (c * ξ) ^ 2) + x :=
          le_add_of_nonneg_left (Real.sqrt_nonneg _)
        rw [Real.norm_eq_abs, hdiff, abs_of_nonneg (by positivity)]
        calc (c * ξ) ^ 2 / (Real.sqrt (x ^ 2 + (c * ξ) ^ 2) + x)
            ≤ (c * ξ) ^ 2 / x := by gcongr
          _ = (c * ξ) ^ 2 * x⁻¹ := div_eq_mul_inv _ _
      simpa [LR_real] using ht1.sub ht2
    have hLR_zero : LR_real σ = 0 := by
      have hev : LR_real =ᶠ[atTop] fun _ ↦ LR_real σ := by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx using hconst x hx
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) htend0
    have hreal_int : ∫ τ in Ioi (0 : ℝ), g_r τ * Real.exp (-σ * τ) =
        Real.sqrt (σ ^ 2 + (c * ξ) ^ 2) - σ := sub_eq_zero.mp hLR_zero
    dsimp only [L, R, scalarLaplace]
    rw [integral_Ici_eq_integral_Ioi]
    have hcongr : (fun t : ℝ ↦ (((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t) : ℝ) : ℂ) *
          Complex.exp (-(σ : ℂ) * t)) =
        fun t : ℝ ↦ ((g_r t * Real.exp (-σ * t) : ℝ) : ℂ) := by
      ext t
      have hexp_eq : Complex.exp (-(σ : ℂ) * t) = (Real.exp (-σ * t) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexp_eq, ← Complex.ofReal_mul]
    rw [hcongr, integral_complex_ofReal, hreal_int]
    have hpow : (((σ : ℂ) ^ 2 + ((c * ξ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ)) =
        (Real.sqrt (σ ^ 2 + (c * ξ) ^ 2) : ℂ) := by
      have hsum : (σ : ℂ) ^ 2 + ((c * ξ : ℝ) : ℂ) ^ 2 =
          ((σ ^ 2 + (c * ξ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsum, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast; rfl
    rw [hpow]; push_cast; ring
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), L z = R z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, h1W, hWV⟩ := hV
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open 1 h1W
    let σ : ℝ := 1 + δ / 2
    have hσ_pos : 0 < σ := by dsimp [σ]; linarith
    have hmemW : (σ : ℂ) ∈ W := by
      apply hball
      rw [Metric.mem_ball, Complex.dist_eq,
        show (σ : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) by dsimp [σ]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    have hne1 : (σ : ℂ) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp [σ] at this
      linarith
    exact ⟨(σ : ℂ), hWV ⟨hmemW, hne1⟩, hreal_eq σ hσ_pos⟩
  exact hL_an.eqOn_of_preconnected_of_frequently_eq hR_an hU_conn (by simp [U]) hfreq hs

/-- **Exact Laplace dispersion identity**: for `0 < μ`, `0 < ε`, `ξ : ℝ`,
`0 < s.re`, and wave speed `c = 1 / √(μ ε)`,
`(1 / c) * scalarLaplace (k₁(c, ξ, ·)) s + 1 / c = dispersionGamma μ ε ξ s / s`. -/
theorem inv_c_mul_scalarLaplace_besselKernelK1_add_inv_c {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (ξ : ℝ) {s : ℂ} (hs : 0 < s.re) :
    let c := 1 / Real.sqrt (μ * ε)
    ((1 / c : ℝ) : ℂ) * scalarLaplace (fun t ↦ (besselKernelK1 c ξ t : ℂ)) s +
      ((1 / c : ℝ) : ℂ) = dispersionGamma μ ε ξ s / s := by
  intro c
  have hme_pos : 0 < μ * ε := mul_pos hμ hε
  have hs_ne : s ≠ 0 := fun h ↦ hs.ne (by rw [h, Complex.zero_re])
  have hinvc : (1 / c : ℝ) = Real.sqrt (μ * ε) := by
    dsimp [c]; rw [one_div_one_div]
  have hc_sq : c ^ 2 = (μ * ε)⁻¹ := by
    dsimp [c]
    rw [div_pow, one_pow, Real.sq_sqrt hme_pos.le, one_div]
  rw [scalarLaplace_besselKernelK1 c ξ hs, hinvc]
  have hprod : ((Real.sqrt (μ * ε) : ℂ) *
      ((s ^ 2 + ((c * ξ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ))) = dispersionGamma μ ε ξ s := by
    set b_rad : ℂ := s ^ 2 + ((c * ξ : ℝ) : ℂ) ^ 2
    have hslit : b_rad ∈ Complex.slitPlane := by
      simpa [b_rad] using dispersionRadicand_mem_slitPlane zero_lt_one zero_lt_one (c * ξ) hs
    have hb_ne : b_rad ≠ 0 := Complex.slitPlane_ne_zero hslit
    have ha_ne : ((μ * ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hme_pos.ne'
    have hmul_cpow : ((μ * ε : ℝ) : ℂ) ^ (1 / 2 : ℂ) * b_rad ^ (1 / 2 : ℂ) =
        (((μ * ε : ℝ) : ℂ) * b_rad) ^ (1 / 2 : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero ha_ne, Complex.cpow_def_of_ne_zero hb_ne,
        Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne hb_ne),
        Complex.log_ofReal_mul hme_pos hb_ne, Complex.ofReal_log hme_pos.le,
        add_mul, Complex.exp_add]
    have hsqrt_c : ((μ * ε : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (μ * ε) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hme_pos.le]
      push_cast; rfl
    have hrad_eq : ((μ * ε : ℝ) : ℂ) * b_rad = (μ * ε : ℂ) * s ^ 2 + (ξ : ℂ) ^ 2 := by
      dsimp [b_rad]
      have hcx : ((c * ξ : ℝ) : ℂ) ^ 2 = (((c ^ 2 * ξ ^ 2 : ℝ)) : ℂ) := by push_cast; ring
      rw [hcx, hc_sq]
      have hcancel : (μ * ε) * ((μ * ε)⁻¹ * ξ ^ 2) = ξ ^ 2 := by field_simp [hme_pos.ne']
      calc ((μ * ε : ℝ) : ℂ) * (s ^ 2 + (((μ * ε)⁻¹ * ξ ^ 2 : ℝ) : ℂ))
          = (μ * ε : ℂ) * s ^ 2 + (((μ * ε) * ((μ * ε)⁻¹ * ξ ^ 2) : ℝ) : ℂ) := by
              push_cast; ring
        _ = (μ * ε : ℂ) * s ^ 2 + (ξ : ℂ) ^ 2 := by rw [hcancel]; push_cast; rfl
    rw [← hsqrt_c, hmul_cpow, hrad_eq, dispersionGamma_def]
  calc ((Real.sqrt (μ * ε) : ℂ) *
        (((s ^ 2 + ((c * ξ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ) - s) / s)) +
        (Real.sqrt (μ * ε) : ℂ)
      = ((Real.sqrt (μ * ε) : ℂ) * ((s ^ 2 + ((c * ξ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ))) / s := by
          field_simp [hs_ne]; ring
    _ = dispersionGamma μ ε ξ s / s := by rw [hprod]


end Papers.arxiv_2506_11390
