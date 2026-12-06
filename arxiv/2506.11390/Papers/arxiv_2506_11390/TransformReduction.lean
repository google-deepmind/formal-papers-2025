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

public import Papers.arxiv_2506_11390.BackgroundPlasmon
public import Papers.arxiv_2506_11390.LightConeInversion

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laplace–Fourier Bulk Maxwell Reduction and Sheet Transform Identities

This module formalizes the first half of Section 3 (bulk Laplace–Fourier Helmholtz reduction,
vertical Green's integration by parts, and Term 1–3 inverse Laplace–Fourier identities) of Fadil
Santosa and Tong Shi, *Analysis and Simulation of Plasmons in Graphene with Time- and
Space-dependent Drude Weight*, `arXiv:2506.11390v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_11390.laplaceFourier3`, `laplaceFourierForcing`,
  `laplaceFourier_Ex_Ey_Hz_helmholtz`, `vertical_greens_ibp_identity`,
  `vertical_greens_dHzdy_eq`, `vertical_greens_sheet_Ex_eq`: Laplace–Fourier bulk Helmholtz
  reduction and vertical Green's integration-by-parts sheet representation.
- `Papers.arxiv_2506_11390.waveImpedance_eq_inv_eps_mul_inv_waveSpeed`,
  `integrableOn_causalConv_laplace`, `scalarLaplace_term1_current`, `modalInitForcing`,
  `modalInitForcing_eq_laplaceFourierForcing`, `modalInitForcing_vertical_integral_eq`,
  `term2_partial_fraction_first`, `term2_partial_fraction_second`, `scalarLaplace_cexp_neg_mul`,
  `scalarLaplace_term2_bgMode`, `scalarLaplace_term3_bgEx_zero`: inverse transform identities for
  all three sheet electric-field terms.

## Source correspondence

- Transformed Maxwell ODE and sheet representation: `paper2.tex`,
  Section 3 (`\label{Section 3}`, lines 351–401).
- Inverse Laplace–Fourier transform identities: Section 3.1 (`\label{Ex term 1}`, lines 404–488).

## Formalization Notes

None. Note two minor typographical conventions in intermediate Section 3.1 displays of
`arXiv:2506.11390v1`: on p. 6, l. 432 the inline text prints
`-\frac{2}{(\gamma + \gamma_0)}` for $\int_{-\infty}^\infty e^{-(\gamma + \gamma_0)|y|}\,\mathrm{d}y
= \frac{2}{\gamma + \gamma_0}$, while the immediately following Equation `\label{LF inverse}` uses
the positive sign $+\frac{2}{\gamma + \gamma_0}$ (canceling $-\frac{1}{2\varepsilon s}$ against
$-\mu\varepsilon(s - s_0)$ to obtain $+\frac{\mu(s - s_0)}{s(\gamma + \gamma_0)}$); and on p. 6,
l. 446 the prose writes $(\gamma^2 - \gamma_0^2) + (\xi^2 - \xi_0^2)$ whereas the partial-fraction
display on l. 448 uses the exact dispersion difference $\mu\varepsilon(s^2 - s_0^2) =
(\gamma^2 - \gamma_0^2) - (\xi^2 - \xi_0^2)$. All numbered equations are mathematically exact.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Topology Real ContDiff FourierTransform Interval

namespace Papers.arxiv_2506_11390

/-! ### 1. Laplace–Fourier Bulk Maxwell Reduction & Vertical Green's Integration by Parts -/

/-- Joint Laplace–Fourier transform $\widetilde{\widehat{F}}(\xi, y, s) =
\mathcal{L}_t\{\mathcal{F}_x\{F(\cdot, y, \cdot)\}(\xi, \cdot)\}(s)$ of a bulk field
$F(x, y, t)$ at horizontal wavenumber $\xi$, vertical coordinate $y$, and Laplace frequency $s$. -/
def laplaceFourier3 (F : ℝ → ℝ → ℝ → ℂ) (ξ y : ℝ) (s : ℂ) : ℂ :=
  scalarLaplace (spaceFourier (fun x t ↦ F x y t) ξ) s

theorem laplaceFourier3_def (F : ℝ → ℝ → ℝ → ℂ) (ξ y : ℝ) (s : ℂ) :
    laplaceFourier3 F ξ y s = scalarLaplace (spaceFourier (fun x t ↦ F x y t) ξ) s := rfl

@[simp, grind =]
theorem laplaceFourier3_apply (F : ℝ → ℝ → ℝ → ℂ) (ξ y : ℝ) (s : ℂ) :
    laplaceFourier3 F ξ y s = scalarLaplace (spaceFourier (fun x t ↦ F x y t) ξ) s := rfl

/-- Fubini symmetry $\mathcal{L}_t\{\mathcal{F}_x u\}(\xi, s) =
\mathcal{F}_x\{\mathcal{L}_t u\}(\xi, s)$ for any field $u(x, t)$ whose joint Laplace–Fourier
integrand is product-integrable on $\mathbb{R} \times [0, \infty)$. -/
theorem scalarLaplace_spaceFourier_eq_spaceFourier_timeLaplace
    {u : ℝ → ℝ → ℂ} {ξ : ℝ} {s : ℂ}
    (hInt : Integrable
      (fun p : ℝ × ℝ ↦ u p.1 p.2 * Complex.exp (-Complex.I * ξ * p.1) * Complex.exp (-s * p.2))
      (volume.prod (volume.restrict (Ici (0 : ℝ))))) :
    scalarLaplace (spaceFourier u ξ) s =
      spaceFourier (fun x _ ↦ timeLaplace u x s) ξ 0 := by
  rw [scalarLaplace_def, spaceFourier_def]
  let G : ℝ → ℝ → ℂ := fun t x ↦
    u x t * Complex.exp (-Complex.I * ξ * x) * Complex.exp (-s * t)
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict (Ici (0 : ℝ))).prod volume) := hInt.swap
  have hlhs : (∫ t in Ici (0 : ℝ), spaceFourier u ξ t * Complex.exp (-s * t)) =
      ∫ t in Ici (0 : ℝ), ∫ x : ℝ, G t x := by
    refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
    dsimp only [G]
    rw [spaceFourier_def, ← integral_mul_const]
  have hrhs : (∫ x : ℝ, timeLaplace u x s * Complex.exp (-Complex.I * ξ * x)) =
      ∫ x : ℝ, ∫ t in Ici (0 : ℝ), G t x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [G]
    rw [timeLaplace_def, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ici fun t _ ↦ by ring
  rw [hlhs, hrhs, ← integral_integral_swap hG_int]

/-- Initial-data forcing term $f(\xi, y, s) = -\mu \varepsilon s \widetilde{H_z}(\xi, y, 0)
- \varepsilon \partial_y \widetilde{E_x}(\xi, y, 0) + i \xi \varepsilon \widetilde{E_y}(\xi, y, 0)$
in the Laplace–Fourier transformed vertical Helmholtz equation for $\widetilde{\widehat{H_z}}$. -/
def laplaceFourierForcing (μ ε : ℝ) (HzInit dExdyInit EyInit : ℝ → ℝ → ℂ)
    (ξ y : ℝ) (s : ℂ) : ℂ :=
  -((μ * ε : ℂ) * s) * HzInit ξ y - (ε : ℂ) * dExdyInit ξ y +
    Complex.I * (ξ : ℂ) * (ε : ℂ) * EyInit ξ y

theorem laplaceFourierForcing_def (μ ε : ℝ) (HzInit dExdyInit EyInit : ℝ → ℝ → ℂ)
    (ξ y : ℝ) (s : ℂ) :
    laplaceFourierForcing μ ε HzInit dExdyInit EyInit ξ y s =
      -((μ * ε : ℂ) * s) * HzInit ξ y - (ε : ℂ) * dExdyInit ξ y +
        Complex.I * (ξ : ℂ) * (ε : ℂ) * EyInit ξ y := rfl

@[simp, grind =]
theorem laplaceFourierForcing_apply (μ ε : ℝ) (HzInit dExdyInit EyInit : ℝ → ℝ → ℂ)
    (ξ y : ℝ) (s : ℂ) :
    laplaceFourierForcing μ ε HzInit dExdyInit EyInit ξ y s =
      -((μ * ε : ℂ) * s) * HzInit ξ y - (ε : ℂ) * dExdyInit ξ y +
        Complex.I * (ξ : ℂ) * (ε : ℂ) * EyInit ξ y := rfl

/-- One-sided temporal Laplace integration-by-parts identity
$\mathcal{L}\{g'\}(s) = s\,\mathcal{L}\{g\}(s) - g(0)$ for differentiable $g : \mathbb{R} \to
\mathbb{C}$ on $[0, \infty)$ with $g(t) e^{-s t} \to 0$ as $t \to \infty$. -/
theorem scalarLaplace_deriv {g : ℝ → ℂ} {s : ℂ}
    (hg_diff : ∀ t ∈ Ici (0 : ℝ), DifferentiableAt ℝ g t)
    (hg_int : IntegrableOn (fun t ↦ g t * Complex.exp (-s * t)) (Ici 0))
    (hdg_int : IntegrableOn (fun t ↦ deriv g t * Complex.exp (-s * t)) (Ici 0))
    (hg_tendsto : Tendsto (fun t : ℝ ↦ g t * Complex.exp (-s * t)) atTop (𝓝 0)) :
    scalarLaplace (deriv g) s = s * scalarLaplace g s - g 0 := by
  let H : ℝ → ℂ := fun t ↦ g t * Complex.exp (-s * t)
  let H' : ℝ → ℂ := fun t ↦ deriv g t * Complex.exp (-s * t) - s * (g t * Complex.exp (-s * t))
  have hH_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt H (H' t) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-s * τ)) (-s * Complex.exp (-s * t)) t := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -s * (τ : ℂ)) (-s) t := by
        simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (-s)
      exact hlin.cexp.congr_deriv (by ring)
    exact ((hg_diff t ht).hasDerivAt.mul hexp).congr_deriv (by dsimp [H']; ring)
  have hg_ioi : IntegrableOn (fun t ↦ g t * Complex.exp (-s * t)) (Ioi 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hg_int
  have hdg_ioi : IntegrableOn (fun t ↦ deriv g t * Complex.exp (-s * t)) (Ioi 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hdg_int
  have hH'_ioi : IntegrableOn H' (Ioi 0) := hdg_ioi.sub (hg_ioi.const_mul s)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv hH'_ioi hg_tendsto
  have hH0 : H 0 = g 0 := by simp [H]
  rw [hH0, zero_sub] at hftc
  have hsplit : ∫ t in Ioi (0 : ℝ), H' t =
      (∫ t in Ioi (0 : ℝ), deriv g t * Complex.exp (-s * t)) -
        s * ∫ t in Ioi (0 : ℝ), g t * Complex.exp (-s * t) := by
    dsimp [H']
    rw [integral_sub hdg_ioi (hg_ioi.const_mul s), integral_const_mul]
  rw [hsplit] at hftc
  rw [scalarLaplace_def, scalarLaplace_def, integral_Ici_eq_integral_Ioi,
    integral_Ici_eq_integral_Ioi]
  linear_combination hftc

/-- Spatial Fourier transform of a spatial derivative:
$\mathcal{F}_x\{\partial_x u\}(\xi, t) = i \xi\,\mathcal{F}_x\{u\}(\xi, t)$ for $C^1$ integrable
spatial profiles with integrable derivative. -/
theorem spaceFourier_deriv_x {u : ℝ → ℝ → ℂ} {t : ℝ}
    (hu_c1 : ContDiff ℝ 1 (fun x ↦ u x t))
    (hu_int : Integrable (fun x ↦ u x t))
    (hdu_int : Integrable (deriv (fun x ↦ u x t))) (ξ : ℝ) :
    spaceFourier (fun x t' ↦ deriv (fun x' ↦ u x' t') x) ξ t =
      Complex.I * (ξ : ℂ) * spaceFourier u ξ t := by
  rw [spaceFourier_def, spaceFourier_def]
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * ξ * x)
  let e' : ℝ → ℂ := fun x ↦ (-Complex.I * ξ) * Complex.exp (-Complex.I * ξ * x)
  have he : ∀ x ∈ tsupport (fun x ↦ u x t), HasDerivAt e (e' x) x := fun x _ ↦ by
    have hinner : HasDerivAt (fun z : ℝ ↦ -Complex.I * (ξ : ℂ) * z) (-Complex.I * ξ) x := by
      simpa using (hasDerivAt_id' x).ofReal_comp.const_mul (-Complex.I * ξ)
    exact hinner.cexp.congr_deriv (by ring)
  have hv : ∀ x ∈ tsupport e, HasDerivAt (fun x' ↦ u x' t) (deriv (fun x' ↦ u x' t) x) x :=
    fun x _ ↦ (hu_c1.differentiable one_ne_zero x).hasDerivAt
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x ↦ by
    dsimp [e]
    have harg : -Complex.I * (ξ : ℂ) * x = ((-ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hev_int : Integrable (e * fun x ↦ u x t) := by
    refine hu_int.norm.mono'
      (((by fun_prop : Continuous e).mul hu_c1.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    simp [Pi.mul_apply, he_norm]
  have hev'_int : Integrable (e * deriv (fun x ↦ u x t)) := by
    refine hdu_int.norm.mono'
      (((by fun_prop : Continuous e).mul (hu_c1.continuous_deriv le_rfl)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    simp [Pi.mul_apply, he_norm]
  have he'v_int : Integrable (e' * fun x ↦ u x t) := by
    refine (hu_int.norm.const_mul |ξ|).mono'
      (((by fun_prop : Continuous e').mul hu_c1.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp [Pi.mul_apply, e']
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, show Complex.exp (-Complex.I * (ξ : ℂ) * x) = e x from rfl,
      he_norm, mul_one]
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    he hv hev'_int he'v_int hev_int
  have hlhs : (∫ x : ℝ, deriv (fun x' ↦ u x' t) x * e x) =
      ∫ x : ℝ, (e * deriv (fun x' ↦ u x' t)) x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hrhs : -∫ x : ℝ, (e' * fun x' ↦ u x' t) x =
      Complex.I * (ξ : ℂ) * ∫ x : ℝ, u x t * e x := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp [e', e]; ring
  exact hlhs.trans (hibp.trans hrhs)

/-- Continuity of `t ↦ spaceFourier (fun x τ ↦ F x τ) ξ t` under spatial-$L^1$ and local-in-time
exponential domination. -/
theorem continuous_spaceFourier_t {F : ℝ → ℝ → ℂ} {B : ℝ → ℝ} {σ₀ : ℝ}
    (hB_int : Integrable B)
    (hF_cont : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2)
    (hBound : ∀ x t : ℝ, ‖F x t‖ ≤ B x * Real.exp (σ₀ * |t|)) (ξ : ℝ) :
    Continuous (spaceFourier F ξ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt]
  let C_loc : ℝ := Real.exp (|σ₀| * (|t₀| + 1))
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ = 1 := fun x ↦ by
    have harg : -Complex.I * (ξ : ℂ) * x = ((-ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun t x ↦ F x t * Complex.exp (-Complex.I * ξ * x))
    (bound := fun x ↦ B x * C_loc)
    (Eventually.of_forall fun t ↦
      ((hF_cont.comp (continuous_id.prodMk continuous_const)).mul
        (by fun_prop)).aestronglyMeasurable)
    ?_ (hB_int.mul_const C_loc)
    (Eventually.of_forall fun x ↦
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).mul
        continuous_const).continuousAt.tendsto)
  filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
  refine Eventually.of_forall fun x ↦ ?_
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have ht_abs : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
  have hB_nn : 0 ≤ B x := by
    have h0 := (norm_nonneg (F x 0)).trans (hBound x 0)
    simpa using h0
  have hexp_le : Real.exp (σ₀ * |t|) ≤ C_loc := by
    refine Real.exp_le_exp.mpr ?_
    calc σ₀ * |t| ≤ |σ₀| * |t| := mul_le_mul_of_nonneg_right (le_abs_self σ₀) (abs_nonneg t)
      _ ≤ |σ₀| * (|t₀| + 1) := mul_le_mul_of_nonneg_left ht_abs (abs_nonneg σ₀)
  rw [norm_mul, hexp_norm, mul_one]
  exact (hBound x t).trans (mul_le_mul_of_nonneg_left hexp_le hB_nn)

/-- Commuting temporal differentiation $\partial_t$ with `spaceFourier` and integrating by parts in
`scalarLaplace` for $\max(0, \sigma_0) < \mathrm{Re}(s)$. -/
private lemma scalarLaplace_spaceFourier_deriv_t {F : ℝ → ℝ → ℂ} {B : ℝ → ℝ} {σ₀ ξ : ℝ} {s : ℂ}
    (hB_int : Integrable B) (hσ : max 0 σ₀ < s.re)
    (hF_cont : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2)
    (hdF_cont : Continuous fun p : ℝ × ℝ ↦ deriv (fun τ ↦ F p.1 τ) p.2)
    (hDiff_t : ∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ F x τ) t)
    (hBound_F : ∀ x t : ℝ, ‖F x t‖ ≤ B x * Real.exp (σ₀ * |t|))
    (hBound_dF : ∀ x t : ℝ, ‖deriv (fun τ ↦ F x τ) t‖ ≤ B x * Real.exp (σ₀ * |t|)) :
    scalarLaplace (spaceFourier (fun x t ↦ deriv (fun τ ↦ F x τ) t) ξ) s =
      s * scalarLaplace (spaceFourier F ξ) s - spaceFourier (fun x _ ↦ F x 0) ξ 0 := by
  let M_B : ℝ := ∫ x : ℝ, B x
  have hB_nn : ∀ x : ℝ, 0 ≤ B x := fun x ↦ by
    have h0 := (norm_nonneg (F x 0)).trans (hBound_F x 0)
    simpa using h0
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ = 1 := fun x ↦ by
    have harg : -Complex.I * (ξ : ℂ) * x = ((-ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hd_sf : ∀ t : ℝ, HasDerivAt (spaceFourier F ξ)
      (spaceFourier (fun x τ ↦ deriv (fun r ↦ F x r) τ) ξ t) t := fun t ↦ by
    let C_loc : ℝ := Real.exp (|σ₀| * (|t| + 1))
    have hexp_cont : Continuous (fun x : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * x)) := by
      fun_prop
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun τ x ↦ F x τ * Complex.exp (-Complex.I * ξ * x))
      (F' := fun τ x ↦ deriv (fun r ↦ F x r) τ * Complex.exp (-Complex.I * ξ * x))
      (bound := fun x ↦ B x * C_loc) (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun τ ↦
        ((hF_cont.comp (continuous_id.prodMk continuous_const)).mul
          hexp_cont).aestronglyMeasurable)
      ((hB_int.mul_const (Real.exp (σ₀ * |t|))).mono'
        (((hF_cont.comp (continuous_id.prodMk continuous_const)).mul
          hexp_cont).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          change ‖F x t * Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ ≤ B x * Real.exp (σ₀ * |t|)
          rw [norm_mul, hexp_norm, mul_one]; exact hBound_F x t))
      (((hdF_cont.comp (continuous_id.prodMk continuous_const)).mul
        hexp_cont).aestronglyMeasurable)
      (Eventually.of_forall fun x τ hτ ↦ ?_)
      (hB_int.mul_const C_loc)
      (Eventually.of_forall fun x τ _ ↦ (hDiff_t x τ).hasDerivAt.mul_const _)).2
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have hτ_abs : |τ| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub τ t]
    have hexp_le : Real.exp (σ₀ * |τ|) ≤ C_loc := by
      refine Real.exp_le_exp.mpr ?_
      calc σ₀ * |τ| ≤ |σ₀| * |τ| := mul_le_mul_of_nonneg_right (le_abs_self σ₀) (abs_nonneg τ)
        _ ≤ |σ₀| * (|t| + 1) := mul_le_mul_of_nonneg_left hτ_abs (abs_nonneg σ₀)
    change ‖deriv (fun r ↦ F x r) τ * Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ ≤ B x * C_loc
    rw [norm_mul, hexp_norm, mul_one]
    exact (hBound_dF x τ).trans (mul_le_mul_of_nonneg_left hexp_le (hB_nn x))
  have hderiv_eq : deriv (spaceFourier F ξ) =
      spaceFourier (fun x τ ↦ deriv (fun r ↦ F x r) τ) ξ :=
    funext fun t ↦ (hd_sf t).deriv
  have hσ_lt : σ₀ < s.re := (le_max_right 0 σ₀).trans_lt hσ
  have hSF_bound : ∀ t ∈ Ici (0 : ℝ), ‖spaceFourier F ξ t‖ ≤ M_B * Real.exp (σ₀ * t) := by
    intro t (ht : 0 ≤ t)
    rw [spaceFourier_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : (∫ x : ℝ, ‖F x t * Complex.exp (-Complex.I * ξ * x)‖) ≤
        ∫ x : ℝ, B x * Real.exp (σ₀ * t) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hB_int.mul_const _) (Eventually.of_forall fun x ↦ ?_)
      change ‖F x t * Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ ≤ B x * Real.exp (σ₀ * t)
      rw [norm_mul, hexp_norm, mul_one]
      have hbf := hBound_F x t
      rwa [abs_of_nonneg ht] at hbf
    exact hle.trans_eq (integral_mul_const _ B)
  have hdSF_bound : ∀ t ∈ Ici (0 : ℝ),
      ‖spaceFourier (fun x τ ↦ deriv (fun r ↦ F x r) τ) ξ t‖ ≤ M_B * Real.exp (σ₀ * t) := by
    intro t (ht : 0 ≤ t)
    rw [spaceFourier_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : (∫ x : ℝ, ‖deriv (fun r ↦ F x r) t * Complex.exp (-Complex.I * ξ * x)‖) ≤
        ∫ x : ℝ, B x * Real.exp (σ₀ * t) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hB_int.mul_const _) (Eventually.of_forall fun x ↦ ?_)
      change ‖deriv (fun r ↦ F x r) t * Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ ≤
        B x * Real.exp (σ₀ * t)
      rw [norm_mul, hexp_norm, mul_one]
      have hbdf := hBound_dF x t
      rwa [abs_of_nonneg ht] at hbdf
    exact hle.trans_eq (integral_mul_const _ B)
  have hdom : IntegrableOn (fun t : ℝ ↦ M_B * Real.exp (-(s.re - σ₀) * t)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hσ_lt)).const_mul M_B
  have hSF_cont : Continuous (spaceFourier F ξ) :=
    continuous_spaceFourier_t hB_int hF_cont hBound_F ξ
  have hdSF_cont : Continuous (spaceFourier (fun x τ ↦ deriv (fun r ↦ F x r) τ) ξ) :=
    continuous_spaceFourier_t hB_int hdF_cont hBound_dF ξ
  have hg_int : IntegrableOn (fun t ↦ spaceFourier F ξ t * Complex.exp (-s * t)) (Ici 0) := by
    refine hdom.mono' ((hSF_cont.mul (by fun_prop)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ ?_)
    change ‖spaceFourier F ξ t * Complex.exp (-s * t)‖ ≤ M_B * Real.exp (-(s.re - σ₀) * t)
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    calc ‖spaceFourier F ξ t‖ * Real.exp (-s.re * t)
        ≤ (M_B * Real.exp (σ₀ * t)) * Real.exp (-s.re * t) :=
          mul_le_mul_of_nonneg_right (hSF_bound t ht) (Real.exp_pos _).le
      _ = M_B * Real.exp (-(s.re - σ₀) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hdg_int : IntegrableOn
      (fun t ↦ deriv (spaceFourier F ξ) t * Complex.exp (-s * t)) (Ici 0) := by
    rw [hderiv_eq]
    refine hdom.mono' ((hdSF_cont.mul (by fun_prop)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ ?_)
    change ‖spaceFourier (fun x τ ↦ deriv (fun r ↦ F x r) τ) ξ t * Complex.exp (-s * t)‖ ≤
      M_B * Real.exp (-(s.re - σ₀) * t)
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    calc ‖spaceFourier (fun x τ ↦ deriv (fun r ↦ F x r) τ) ξ t‖ * Real.exp (-s.re * t)
        ≤ (M_B * Real.exp (σ₀ * t)) * Real.exp (-s.re * t) :=
          mul_le_mul_of_nonneg_right (hdSF_bound t ht) (Real.exp_pos _).le
      _ = M_B * Real.exp (-(s.re - σ₀) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hg_tend : Tendsto (fun t : ℝ ↦ spaceFourier F ξ t * Complex.exp (-s * t)) atTop (𝓝 0) := by
    have hzero : Tendsto (fun t : ℝ ↦ M_B * Real.exp (-(s.re - σ₀) * t)) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr hσ_lt)))).const_mul M_B
      rwa [mul_zero] at h1
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    calc ‖spaceFourier F ξ t‖ * Real.exp (-s.re * t)
        ≤ (M_B * Real.exp (σ₀ * t)) * Real.exp (-s.re * t) :=
          mul_le_mul_of_nonneg_right (hSF_bound t ht) (Real.exp_pos _).le
      _ = M_B * Real.exp (-(s.re - σ₀) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hibp := scalarLaplace_deriv (fun t _ ↦ (hd_sf t).differentiableAt) hg_int hdg_int hg_tend
  rw [← hderiv_eq, hibp]
  rfl

/-- Commuting vertical differentiation $\partial_y$ with `spaceFourier` on `{y' | y' ≠ 0}` under an
$L^1(\mathbb{R})$ spatial bound. -/
private lemma hasDerivAt_spaceFourier_y {F : ℝ → ℝ → ℂ} {y ξ : ℝ} (hy : y ≠ 0)
    {B : ℝ → ℝ} (hB_int : Integrable B)
    (hF_cont : ∀ y' ≠ 0, Continuous (fun x ↦ F x y'))
    (hdF_cont : Continuous (fun x ↦ deriv (fun z ↦ F x z) y))
    (hDiff_y : ∀ x, ∀ y' ≠ 0, DifferentiableAt ℝ (fun z ↦ F x z) y')
    (hBound_F : ∀ x, ‖F x y‖ ≤ B x)
    (hBound_dF : ∀ x, ∀ y' ≠ 0, ‖deriv (fun z ↦ F x z) y'‖ ≤ B x) :
    HasDerivAt (fun y' ↦ spaceFourier (fun x _ ↦ F x y') ξ 0)
      (spaceFourier (fun x _ ↦ deriv (fun z ↦ F x z) y) ξ 0) y := by
  have hU : {y' : ℝ | y' ≠ 0} ∈ 𝓝 y := eventually_ne_nhds hy
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ = 1 := fun x ↦ by
    have harg : -Complex.I * (ξ : ℂ) * x = ((-ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hexp_cont : Continuous (fun x : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * x)) := by fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y' x ↦ F x y' * Complex.exp (-Complex.I * ξ * x))
    (F' := fun y' x ↦ deriv (fun z ↦ F x z) y' * Complex.exp (-Complex.I * ξ * x))
    (bound := B) hU
    (by filter_upwards [hU] with y' hy'
        exact ((hF_cont y' hy').mul hexp_cont).aestronglyMeasurable)
    (hB_int.mono' (((hF_cont y hy).mul hexp_cont).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        change ‖F x y * Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ ≤ B x
        rw [norm_mul, hexp_norm, mul_one]; exact hBound_F x))
    ((hdF_cont.mul hexp_cont).aestronglyMeasurable)
    (Eventually.of_forall fun x y' hy' ↦ by
      change ‖deriv (fun z ↦ F x z) y' * Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ ≤ B x
      rw [norm_mul, hexp_norm, mul_one]; exact hBound_dF x y' hy')
    hB_int
    (Eventually.of_forall fun x y' hy' ↦ (hDiff_y x y' hy').hasDerivAt.mul_const _)).2

/-- Commuting vertical differentiation $\partial_y$ with `laplaceFourier3` away from $y = 0$. -/
theorem hasDerivAt_laplaceFourier3_y {F : ℝ → ℝ → ℝ → ℂ} {y ξ σ₀ : ℝ} {s : ℂ}
    (hy : y ≠ 0) (hσ : max 0 σ₀ < s.re) {B : ℝ → ℝ} (hB_int : Integrable B)
    (hF_cont : ∀ y' ≠ 0, Continuous (fun p : ℝ × ℝ ↦ F p.1 y' p.2))
    (hdF_cont : ∀ y' ≠ 0, Continuous (fun p : ℝ × ℝ ↦ deriv (fun z ↦ F p.1 z p.2) y'))
    (hDiff_y : ∀ x t : ℝ, ∀ y' ≠ 0, DifferentiableAt ℝ (fun z ↦ F x z t) y')
    (hBound_F : ∀ x, ∀ y' ≠ 0, ∀ t : ℝ, ‖F x y' t‖ ≤ B x * Real.exp (σ₀ * |t|))
    (hBound_dF : ∀ x, ∀ y' ≠ 0, ∀ t : ℝ,
      ‖deriv (fun z ↦ F x z t) y'‖ ≤ B x * Real.exp (σ₀ * |t|)) :
    HasDerivAt (fun y' ↦ laplaceFourier3 F ξ y' s)
      (laplaceFourier3 (fun x y'' t ↦ deriv (fun z ↦ F x z t) y'') ξ y s) y := by
  let μ_t : Measure ℝ := volume.restrict (Ici (0 : ℝ))
  let M_B : ℝ := ∫ x : ℝ, B x
  have hσ_lt : σ₀ < s.re := (le_max_right 0 σ₀).trans_lt hσ
  have hU : {y' : ℝ | y' ≠ 0} ∈ 𝓝 y := eventually_ne_nhds hy
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ = 1 := fun x ↦ by
    have harg : -Complex.I * (ξ : ℂ) * x = ((-ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hSF_bound : ∀ y' ≠ 0, ∀ t ∈ Ici (0 : ℝ),
      ‖spaceFourier (fun x τ ↦ F x y' τ) ξ t‖ ≤ M_B * Real.exp (σ₀ * t) := by
    intro y' hy' t (ht : 0 ≤ t)
    rw [spaceFourier_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : (∫ x : ℝ, ‖F x y' t * Complex.exp (-Complex.I * ξ * x)‖) ≤
        ∫ x : ℝ, B x * Real.exp (σ₀ * t) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hB_int.mul_const _) (Eventually.of_forall fun x ↦ ?_)
      change ‖F x y' t * Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ ≤ B x * Real.exp (σ₀ * t)
      rw [norm_mul, hexp_norm, mul_one]
      have hbf := hBound_F x y' hy' t
      rwa [abs_of_nonneg ht] at hbf
    exact hle.trans_eq (integral_mul_const _ B)
  have hdSF_bound : ∀ y' ≠ 0, ∀ t ∈ Ici (0 : ℝ),
      ‖spaceFourier (fun x τ ↦ deriv (fun z ↦ F x z τ) y') ξ t‖ ≤ M_B * Real.exp (σ₀ * t) := by
    intro y' hy' t (ht : 0 ≤ t)
    rw [spaceFourier_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : (∫ x : ℝ, ‖deriv (fun z ↦ F x z t) y' * Complex.exp (-Complex.I * ξ * x)‖) ≤
        ∫ x : ℝ, B x * Real.exp (σ₀ * t) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hB_int.mul_const _) (Eventually.of_forall fun x ↦ ?_)
      change ‖deriv (fun z ↦ F x z t) y' * Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ ≤
        B x * Real.exp (σ₀ * t)
      rw [norm_mul, hexp_norm, mul_one]
      have hbdf := hBound_dF x y' hy' t
      rwa [abs_of_nonneg ht] at hbdf
    exact hle.trans_eq (integral_mul_const _ B)
  have hdom_t : Integrable (fun t : ℝ ↦ M_B * Real.exp (-(s.re - σ₀) * t)) μ_t := by
    have hioi : IntegrableOn (fun t : ℝ ↦ M_B * Real.exp (-(s.re - σ₀) * t)) (Ioi (0 : ℝ)) :=
      (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hσ_lt)).const_mul M_B
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hioi
  have hSF_cont : ∀ y' ≠ 0, Continuous (spaceFourier (fun x τ ↦ F x y' τ) ξ) := fun y' hy' ↦
    continuous_spaceFourier_t hB_int (hF_cont y' hy') (hBound_F · y' hy') ξ
  have hdSF_cont : Continuous (spaceFourier (fun x τ ↦ deriv (fun z ↦ F x z τ) y) ξ) :=
    continuous_spaceFourier_t hB_int (hdF_cont y hy) (hBound_dF · y hy) ξ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ_t)
    (F := fun y' t ↦ spaceFourier (fun x τ ↦ F x y' τ) ξ t * Complex.exp (-s * t))
    (F' := fun y' t ↦
      spaceFourier (fun x τ ↦ deriv (fun z ↦ F x z τ) y') ξ t * Complex.exp (-s * t))
    (bound := fun t ↦ M_B * Real.exp (-(s.re - σ₀) * t)) hU
    (by filter_upwards [hU] with y' hy'
        exact ((hSF_cont y' hy').mul (by fun_prop)).aestronglyMeasurable)
    (hdom_t.mono' (((hSF_cont y hy).mul (by fun_prop)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ by
        change ‖spaceFourier (fun x τ ↦ F x y τ) ξ t * Complex.exp (-s * t)‖ ≤
          M_B * Real.exp (-(s.re - σ₀) * t)
        rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
        calc ‖spaceFourier (fun x τ ↦ F x y τ) ξ t‖ * Real.exp (-s.re * t)
            ≤ (M_B * Real.exp (σ₀ * t)) * Real.exp (-s.re * t) :=
              mul_le_mul_of_nonneg_right (hSF_bound y hy t ht) (Real.exp_pos _).le
          _ = M_B * Real.exp (-(s.re - σ₀) * t) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring))
    ((hdSF_cont.mul (by fun_prop)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ici fun t ht y' hy' ↦ by
      change ‖spaceFourier (fun x τ ↦ deriv (fun z ↦ F x z τ) y') ξ t * Complex.exp (-s * t)‖ ≤
        M_B * Real.exp (-(s.re - σ₀) * t)
      rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
      calc ‖spaceFourier (fun x τ ↦ deriv (fun z ↦ F x z τ) y') ξ t‖ * Real.exp (-s.re * t)
          ≤ (M_B * Real.exp (σ₀ * t)) * Real.exp (-s.re * t) :=
            mul_le_mul_of_nonneg_right (hdSF_bound y' hy' t ht) (Real.exp_pos _).le
        _ = M_B * Real.exp (-(s.re - σ₀) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    hdom_t
    (ae_restrict_of_forall_mem measurableSet_Ici fun t _ y' hy' ↦ ?_)).2
  have hd_inner : HasDerivAt (fun z ↦ spaceFourier (fun x τ ↦ F x z τ) ξ t)
      (spaceFourier (fun x τ ↦ deriv (fun w ↦ F x w τ) y') ξ t) y' := by
    simpa only [spaceFourier_def] using hasDerivAt_spaceFourier_y (F := fun x z ↦ F x z t) hy'
      (hB_int.mul_const (Real.exp (σ₀ * |t|)))
      (fun z hz ↦ (hF_cont z hz).comp (continuous_id.prodMk continuous_const))
      ((hdF_cont y' hy').comp (continuous_id.prodMk continuous_const))
      (fun x z hz ↦ hDiff_y x t z hz)
      (fun x ↦ hBound_F x y' hy' t)
      (fun x z hz ↦ hBound_dF x z hz t)
  exact hd_inner.mul_const (Complex.exp (-s * t))

/-- Regularity bundle for a bulk electromagnetic field `(Ex, Ey, Hz)` away from $y = 0$ with
spatial-$L^1$ dominant `B` and temporal exponential growth rate `σ₀`, ensuring that the spatial
Fourier and temporal Laplace transforms exist and commute with bulk partial derivatives. -/
structure HasBulkLaplaceFourierRegularity
    (Ex Ey Hz : ℝ → ℝ → ℝ → ℂ) (B : ℝ → ℝ) (σ₀ : ℝ) : Prop where
  integrable_bound : Integrable B
  cont_Ex : ∀ y ≠ 0, Continuous (fun p : ℝ × ℝ ↦ Ex p.1 y p.2)
  cont_Ey : ∀ y ≠ 0, Continuous (fun p : ℝ × ℝ ↦ Ey p.1 y p.2)
  cont_Hz : ∀ y ≠ 0, Continuous (fun p : ℝ × ℝ ↦ Hz p.1 y p.2)
  cont_dt_Ex : ∀ y ≠ 0, Continuous (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ Ex p.1 y τ) p.2)
  cont_dt_Ey : ∀ y ≠ 0, Continuous (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ Ey p.1 y τ) p.2)
  cont_dt_Hz : ∀ y ≠ 0, Continuous (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ Hz p.1 y τ) p.2)
  cont_dy_Ex : ∀ y ≠ 0, Continuous (fun p : ℝ × ℝ ↦ deriv (fun z ↦ Ex p.1 z p.2) y)
  cont_dy_Hz : ∀ y ≠ 0, Continuous (fun p : ℝ × ℝ ↦ deriv (fun z ↦ Hz p.1 z p.2) y)
  cont_dyy_Hz : ∀ y ≠ 0,
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y' ↦ deriv (fun z ↦ Hz p.1 z p.2) y') y)
  c1_x_Ey : ∀ y ≠ 0, ∀ t : ℝ, ContDiff ℝ 1 (fun x ↦ Ey x y t)
  c1_x_Hz : ∀ y ≠ 0, ∀ t : ℝ, ContDiff ℝ 1 (fun x ↦ Hz x y t)
  diff_t : ∀ x y t : ℝ, y ≠ 0 →
    DifferentiableAt ℝ (fun τ ↦ Ex x y τ) t ∧
      DifferentiableAt ℝ (fun τ ↦ Ey x y τ) t ∧
      DifferentiableAt ℝ (fun τ ↦ Hz x y τ) t
  diff_y : ∀ x y t : ℝ, y ≠ 0 →
    DifferentiableAt ℝ (fun z ↦ Ex x z t) y ∧
      DifferentiableAt ℝ (fun z ↦ Hz x z t) y ∧
      DifferentiableAt ℝ (fun y' ↦ deriv (fun z ↦ Hz x z t) y') y
  bound_fields : ∀ x y t : ℝ, y ≠ 0 →
    ‖Ex x y t‖ ≤ B x * Real.exp (σ₀ * |t|) ∧
      ‖Ey x y t‖ ≤ B x * Real.exp (σ₀ * |t|) ∧
      ‖Hz x y t‖ ≤ B x * Real.exp (σ₀ * |t|)
  bound_dt : ∀ x y t : ℝ, y ≠ 0 →
    ‖deriv (fun τ ↦ Ex x y τ) t‖ ≤ B x * Real.exp (σ₀ * |t|) ∧
      ‖deriv (fun τ ↦ Ey x y τ) t‖ ≤ B x * Real.exp (σ₀ * |t|) ∧
      ‖deriv (fun τ ↦ Hz x y τ) t‖ ≤ B x * Real.exp (σ₀ * |t|)
  bound_dx : ∀ x y t : ℝ, y ≠ 0 →
    ‖deriv (fun x' ↦ Ey x' y t) x‖ ≤ B x * Real.exp (σ₀ * |t|) ∧
      ‖deriv (fun x' ↦ Hz x' y t) x‖ ≤ B x * Real.exp (σ₀ * |t|)
  bound_dy : ∀ x y t : ℝ, y ≠ 0 →
    ‖deriv (fun z ↦ Ex x z t) y‖ ≤ B x * Real.exp (σ₀ * |t|) ∧
      ‖deriv (fun z ↦ Hz x z t) y‖ ≤ B x * Real.exp (σ₀ * |t|) ∧
      ‖deriv (fun y' ↦ deriv (fun z ↦ Hz x z t) y') y‖ ≤ B x * Real.exp (σ₀ * |t|)

/-- **Transformed Maxwell Helmholtz reduction**: for any bulk TM Maxwell solution `(Ex, Ey, Hz)`
away from $y = 0$ satisfying `HasBulkLaplaceFourierRegularity Ex Ey Hz B σ₀`, for $\varepsilon > 0$,
$y \ne 0$, and $\max(0, \sigma_0) < \mathrm{Re}(s)$:
1. $\widetilde{\widehat{E_x}}(\xi, y, s) = \frac{1}{\varepsilon s}
   \partial_y \widetilde{\widehat{H_z}}(\xi, y, s) + \frac{1}{s}\widetilde{E_x}(\xi, y, 0)$;
2. $\widetilde{\widehat{E_y}}(\xi, y, s) = -\frac{i \xi}{\varepsilon s}
   \widetilde{\widehat{H_z}}(\xi, y, s) + \frac{1}{s}\widetilde{E_y}(\xi, y, 0)$;
3. $\partial_y^2 \widetilde{\widehat{H_z}}(\xi, y, s) - \gamma(\xi, s)^2
   \widetilde{\widehat{H_z}}(\xi, y, s) = f(\xi, y, s)$. -/
theorem laplaceFourier_Ex_Ey_Hz_helmholtz
    {μ ε : ℝ} (hε : 0 < ε) {Ex Ey Hz : ℝ → ℝ → ℝ → ℂ} {B : ℝ → ℝ} {σ₀ : ℝ}
    (hMax : SatisfiesTMMaxwellComplex μ ε Ex Ey Hz)
    (hReg : HasBulkLaplaceFourierRegularity Ex Ey Hz B σ₀)
    (ξ : ℝ) {y : ℝ} (hy : y ≠ 0) {s : ℂ} (hs : max 0 σ₀ < s.re) :
    laplaceFourier3 Ex ξ y s =
        (1 / ((ε : ℂ) * s)) * deriv (fun y' ↦ laplaceFourier3 Hz ξ y' s) y +
          (1 / s) * spaceFourier (fun x' _ ↦ Ex x' y 0) ξ 0 ∧
      laplaceFourier3 Ey ξ y s =
        -(Complex.I * (ξ : ℂ) / ((ε : ℂ) * s)) * laplaceFourier3 Hz ξ y s +
          (1 / s) * spaceFourier (fun x' _ ↦ Ey x' y 0) ξ 0 ∧
      deriv (deriv (fun y' ↦ laplaceFourier3 Hz ξ y' s)) y -
          dispersionGamma μ ε ξ s ^ 2 * laplaceFourier3 Hz ξ y s =
        laplaceFourierForcing μ ε
          (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ Hz x' y' 0) ξ' 0)
          (fun ξ' y' ↦ deriv (fun y'' ↦ spaceFourier (fun x' _ ↦ Ex x' y'' 0) ξ' 0) y')
          (fun ξ' y' ↦ spaceFourier (fun x' _ ↦ Ey x' y' 0) ξ' 0)
          ξ y s := by
  rw [satisfiesTMMaxwellComplex_def] at hMax
  have hs_pos : 0 < s.re := (le_max_left 0 σ₀).trans_lt hs
  have hs_ne : s ≠ 0 := fun h0 ↦ hs_pos.ne (by rw [h0, Complex.zero_re])
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hComm_Hz_y : ∀ y' ≠ 0,
      deriv (fun y'' ↦ laplaceFourier3 Hz ξ y'' s) y' =
        laplaceFourier3 (fun x y'' t ↦ deriv (fun z ↦ Hz x z t) y'') ξ y' s := fun y' hy' ↦
    (hasDerivAt_laplaceFourier3_y hy' hs hReg.integrable_bound hReg.cont_Hz hReg.cont_dy_Hz
      (fun x t z hz ↦ (hReg.diff_y x z t hz).2.1)
      (fun x z hz t ↦ (hReg.bound_fields x z t hz).2.2)
      (fun x z hz t ↦ (hReg.bound_dy x z t hz).2.1)).deriv
  have hComm_dHz_y :
      HasDerivAt (fun y' ↦ laplaceFourier3 (fun x y'' t ↦ deriv (fun z ↦ Hz x z t) y'') ξ y' s)
        (laplaceFourier3
          (fun x y'' t ↦ deriv (fun w ↦ deriv (fun z ↦ Hz x z t) w) y'') ξ y s) y :=
    hasDerivAt_laplaceFourier3_y hy hs hReg.integrable_bound hReg.cont_dy_Hz hReg.cont_dyy_Hz
      (fun x t z hz ↦ (hReg.diff_y x z t hz).2.2)
      (fun x z hz t ↦ (hReg.bound_dy x z t hz).2.1)
      (fun x z hz t ↦ (hReg.bound_dy x z t hz).2.2)
  have hDiff_Hz_y2 : DifferentiableAt ℝ (deriv (fun y'' ↦ laplaceFourier3 Hz ξ y'' s)) y := by
    have hev : deriv (fun y'' ↦ laplaceFourier3 Hz ξ y'' s) =ᶠ[𝓝 y]
        fun y' ↦ laplaceFourier3 (fun x y'' t ↦ deriv (fun z ↦ Hz x z t) y'') ξ y' s := by
      filter_upwards [eventually_ne_nhds hy] with y' hy' using hComm_Hz_y y' hy'
    exact (hComm_dHz_y.congr_of_eventuallyEq hev).differentiableAt
  have hComm_Ex_y :
      deriv (fun y'' ↦ laplaceFourier3 Ex ξ y'' s) y =
        laplaceFourier3 (fun x y'' t ↦ deriv (fun z ↦ Ex x z t) y'') ξ y s :=
    (hasDerivAt_laplaceFourier3_y hy hs hReg.integrable_bound hReg.cont_Ex hReg.cont_dy_Ex
      (fun x t z hz ↦ (hReg.diff_y x z t hz).1)
      (fun x z hz t ↦ (hReg.bound_fields x z t hz).1)
      (fun x z hz t ↦ (hReg.bound_dy x z t hz).1)).deriv
  have hDiff_Ex0_y : DifferentiableAt ℝ
      (fun y'' ↦ spaceFourier (fun x _ ↦ Ex x y'' 0) ξ 0) y := by
    refine (hasDerivAt_spaceFourier_y (F := fun x z ↦ Ex x z 0) hy
      (by simpa using hReg.integrable_bound)
      (fun z hz ↦ (hReg.cont_Ex z hz).comp (continuous_id.prodMk continuous_const))
      ((hReg.cont_dy_Ex y hy).comp (continuous_id.prodMk continuous_const))
      (fun x z hz ↦ (hReg.diff_y x z 0 hz).1)
      (fun x ↦ by simpa using (hReg.bound_fields x y 0 hy).1)
      (fun x z hz ↦ by simpa using (hReg.bound_dy x z 0 hz).1)).differentiableAt
  -- 1. Formula for `Ex_hat_tilde` away from `0`
  have hEx_ne : ∀ y' ≠ 0,
      laplaceFourier3 Ex ξ y' s =
        (1 / ((ε : ℂ) * s)) * deriv (fun y'' ↦ laplaceFourier3 Hz ξ y'' s) y' +
          (1 / s) * spaceFourier (fun x' _ ↦ Ex x' y' 0) ξ 0 := by
    intro y' hy'
    have hLap := scalarLaplace_spaceFourier_deriv_t (F := fun x t ↦ Ex x y' t)
      hReg.integrable_bound hs (hReg.cont_Ex y' hy') (hReg.cont_dt_Ex y' hy')
      (fun x t ↦ (hReg.diff_t x y' t hy').1)
      (fun x t ↦ (hReg.bound_fields x y' t hy').1)
      (fun x t ↦ (hReg.bound_dt x y' t hy').1) (ξ := ξ)
    have hm2 : laplaceFourier3 (fun x y'' t ↦ deriv (fun z ↦ Hz x z t) y'') ξ y' s =
        (ε : ℂ) * scalarLaplace (spaceFourier (fun x t ↦ deriv (fun τ ↦ Ex x y' τ) t) ξ) s := by
      rw [laplaceFourier3_def, scalarLaplace_def, scalarLaplace_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
      rw [spaceFourier_def, spaceFourier_def, ← mul_assoc, ← integral_const_mul]
      refine congrArg (· * Complex.exp (-s * t))
        (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
      dsimp only
      rw [← mul_assoc, (hMax x y' t hy').2.1]
    have h1 := (hComm_Hz_y y' hy').trans (hm2.trans (congrArg ((ε : ℂ) * ·) hLap))
    rw [← laplaceFourier3_def] at h1
    field_simp [hεC, hs_ne] at h1 ⊢
    linear_combination -h1
  -- 2. Formula for `Ey_hat_tilde` at `y`
  have hFour_Hz_x : ∀ t : ℝ,
      spaceFourier (fun x t' ↦ deriv (fun x' ↦ Hz x' y t') x) ξ t =
        Complex.I * (ξ : ℂ) * spaceFourier (fun x t' ↦ Hz x y t') ξ t := fun t ↦
    spaceFourier_deriv_x (u := fun x t' ↦ Hz x y t') (hReg.c1_x_Hz y hy t)
      ((hReg.integrable_bound.mul_const (Real.exp (σ₀ * |t|))).mono'
        ((hReg.c1_x_Hz y hy t).continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ (hReg.bound_fields x y t hy).2.2))
      ((hReg.integrable_bound.mul_const (Real.exp (σ₀ * |t|))).mono'
        (((hReg.c1_x_Hz y hy t).continuous_deriv le_rfl).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ (hReg.bound_dx x y t hy).2)) ξ
  have hFour_Ey_x : ∀ t : ℝ,
      spaceFourier (fun x t' ↦ deriv (fun x' ↦ Ey x' y t') x) ξ t =
        Complex.I * (ξ : ℂ) * spaceFourier (fun x t' ↦ Ey x y t') ξ t := fun t ↦
    spaceFourier_deriv_x (u := fun x t' ↦ Ey x y t') (hReg.c1_x_Ey y hy t)
      ((hReg.integrable_bound.mul_const (Real.exp (σ₀ * |t|))).mono'
        ((hReg.c1_x_Ey y hy t).continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ (hReg.bound_fields x y t hy).2.1))
      ((hReg.integrable_bound.mul_const (Real.exp (σ₀ * |t|))).mono'
        (((hReg.c1_x_Ey y hy t).continuous_deriv le_rfl).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ (hReg.bound_dx x y t hy).1)) ξ
  have hLap_Ey := scalarLaplace_spaceFourier_deriv_t (F := fun x t ↦ Ey x y t)
    hReg.integrable_bound hs (hReg.cont_Ey y hy) (hReg.cont_dt_Ey y hy)
    (fun x t ↦ (hReg.diff_t x y t hy).2.1)
    (fun x t ↦ (hReg.bound_fields x y t hy).2.1)
    (fun x t ↦ (hReg.bound_dt x y t hy).2.1) (ξ := ξ)
  have hm3 : (ε : ℂ) * scalarLaplace (spaceFourier (fun x t ↦ deriv (fun τ ↦ Ey x y τ) t) ξ) s =
      -(Complex.I * (ξ : ℂ)) * laplaceFourier3 Hz ξ y s := by
    rw [laplaceFourier3_def, scalarLaplace_def, scalarLaplace_def, ← integral_const_mul,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
    have hsf : (ε : ℂ) * spaceFourier (fun x t' ↦ deriv (fun τ ↦ Ey x y τ) t') ξ t =
        -(Complex.I * (ξ : ℂ)) * spaceFourier (fun x t' ↦ Hz x y t') ξ t := by
      have hcongr : (ε : ℂ) * spaceFourier (fun x t' ↦ deriv (fun τ ↦ Ey x y τ) t') ξ t =
          -spaceFourier (fun x t' ↦ deriv (fun x' ↦ Hz x' y t') x) ξ t := by
        rw [spaceFourier_def, spaceFourier_def, ← integral_const_mul, ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← mul_assoc, (hMax x y t hy).2.2, neg_mul]
      rw [hcongr, hFour_Hz_x t]; ring
    calc (ε : ℂ) * (spaceFourier (fun x t' ↦ deriv (fun τ ↦ Ey x y τ) t') ξ t *
            Complex.exp (-s * t))
        = ((ε : ℂ) * spaceFourier (fun x t' ↦ deriv (fun τ ↦ Ey x y τ) t') ξ t) *
            Complex.exp (-s * t) := by ring
      _ = -(Complex.I * (ξ : ℂ)) * (spaceFourier (fun x t' ↦ Hz x y t') ξ t *
            Complex.exp (-s * t)) := by rw [hsf]; ring
  have hEy_y : laplaceFourier3 Ey ξ y s =
      -(Complex.I * (ξ : ℂ) / ((ε : ℂ) * s)) * laplaceFourier3 Hz ξ y s +
        (1 / s) * spaceFourier (fun x' _ ↦ Ey x' y 0) ξ 0 := by
    rw [hLap_Ey, ← laplaceFourier3_def] at hm3
    field_simp [hεC, hs_ne] at hm3 ⊢
    linear_combination hm3
  -- 3. Vertical Helmholtz ODE for `Hz_hat_tilde`
  have hdEx_y_eq : deriv (fun y'' ↦ laplaceFourier3 Ex ξ y'' s) y =
      (1 / ((ε : ℂ) * s)) * deriv (deriv (fun y' ↦ laplaceFourier3 Hz ξ y' s)) y +
        (1 / s) * deriv (fun y'' ↦ spaceFourier (fun x' _ ↦ Ex x' y'' 0) ξ 0) y := by
    have hd_rhs : HasDerivAt
        (fun y' ↦ (1 / ((ε : ℂ) * s)) * deriv (fun y'' ↦ laplaceFourier3 Hz ξ y'' s) y' +
          (1 / s) * spaceFourier (fun x' _ ↦ Ex x' y' 0) ξ 0)
        ((1 / ((ε : ℂ) * s)) * deriv (deriv (fun y' ↦ laplaceFourier3 Hz ξ y' s)) y +
          (1 / s) * deriv (fun y'' ↦ spaceFourier (fun x' _ ↦ Ex x' y'' 0) ξ 0) y) y :=
      (hDiff_Hz_y2.hasDerivAt.const_mul (1 / ((ε : ℂ) * s))).add
        (hDiff_Ex0_y.hasDerivAt.const_mul (1 / s))
    have hev : (fun y'' ↦ laplaceFourier3 Ex ξ y'' s) =ᶠ[𝓝 y]
        fun y' ↦ (1 / ((ε : ℂ) * s)) * deriv (fun y'' ↦ laplaceFourier3 Hz ξ y'' s) y' +
          (1 / s) * spaceFourier (fun x' _ ↦ Ex x' y' 0) ξ 0 := by
      filter_upwards [eventually_ne_nhds hy] with y' hy' using hEx_ne y' hy'
    exact (hd_rhs.congr_of_eventuallyEq hev).deriv
  have hLap_Hz := scalarLaplace_spaceFourier_deriv_t (F := fun x t ↦ Hz x y t)
    hReg.integrable_bound hs (hReg.cont_Hz y hy) (hReg.cont_dt_Hz y hy)
    (fun x t ↦ (hReg.diff_t x y t hy).2.2)
    (fun x t ↦ (hReg.bound_fields x y t hy).2.2)
    (fun x t ↦ (hReg.bound_dt x y t hy).2.2) (ξ := ξ)
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ = 1 := fun x ↦ by
    have harg : -Complex.I * (ξ : ℂ) * x = ((-ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  let M_B : ℝ := ∫ x : ℝ, B x
  have hσ_lt : σ₀ < s.re := (le_max_right 0 σ₀).trans_lt hs
  have hdom_t : IntegrableOn (fun t : ℝ ↦ M_B * Real.exp (-(s.re - σ₀) * t)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hσ_lt)).const_mul M_B
  have hInt_dEx_y : IntegrableOn
      (fun t ↦ spaceFourier (fun x t' ↦ deriv (fun z ↦ Ex x z t') y) ξ t * Complex.exp (-s * t))
      (Ici 0) := by
    have hc_sf := continuous_spaceFourier_t hReg.integrable_bound (hReg.cont_dy_Ex y hy)
      (fun x t ↦ (hReg.bound_dy x y t hy).1) ξ
    refine hdom_t.mono' ((hc_sf.mul (by fun_prop)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_)
    change ‖spaceFourier (fun x t' ↦ deriv (fun z ↦ Ex x z t') y) ξ t * Complex.exp (-s * t)‖ ≤
      M_B * Real.exp (-(s.re - σ₀) * t)
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    have hsf_b : ‖spaceFourier (fun x t' ↦ deriv (fun z ↦ Ex x z t') y) ξ t‖ ≤
        M_B * Real.exp (σ₀ * t) := by
      rw [spaceFourier_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hReg.integrable_bound.mul_const _) (Eventually.of_forall fun x ↦ ?_)).trans_eq
        (integral_mul_const _ B)
      change ‖deriv (fun z ↦ Ex x z t) y * Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ ≤
        B x * Real.exp (σ₀ * t)
      rw [norm_mul, hexp_norm, mul_one]
      have hbd := (hReg.bound_dy x y t hy).1
      rwa [abs_of_nonneg ht] at hbd
    calc ‖spaceFourier (fun x t' ↦ deriv (fun z ↦ Ex x z t') y) ξ t‖ * Real.exp (-s.re * t)
        ≤ (M_B * Real.exp (σ₀ * t)) * Real.exp (-s.re * t) :=
          mul_le_mul_of_nonneg_right hsf_b (Real.exp_pos _).le
      _ = M_B * Real.exp (-(s.re - σ₀) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hInt_Ey : IntegrableOn
      (fun t ↦ spaceFourier (fun x t' ↦ Ey x y t') ξ t * Complex.exp (-s * t)) (Ici 0) := by
    have hc_sf := continuous_spaceFourier_t hReg.integrable_bound (hReg.cont_Ey y hy)
      (fun x t ↦ (hReg.bound_fields x y t hy).2.1) ξ
    refine hdom_t.mono' ((hc_sf.mul (by fun_prop)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_)
    change ‖spaceFourier (fun x t' ↦ Ey x y t') ξ t * Complex.exp (-s * t)‖ ≤
      M_B * Real.exp (-(s.re - σ₀) * t)
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    have hsf_b : ‖spaceFourier (fun x t' ↦ Ey x y t') ξ t‖ ≤ M_B * Real.exp (σ₀ * t) := by
      rw [spaceFourier_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hReg.integrable_bound.mul_const _) (Eventually.of_forall fun x ↦ ?_)).trans_eq
        (integral_mul_const _ B)
      change ‖Ey x y t * Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ ≤ B x * Real.exp (σ₀ * t)
      rw [norm_mul, hexp_norm, mul_one]
      have hbf := (hReg.bound_fields x y t hy).2.1
      rwa [abs_of_nonneg ht] at hbf
    calc ‖spaceFourier (fun x t' ↦ Ey x y t') ξ t‖ * Real.exp (-s.re * t)
        ≤ (M_B * Real.exp (σ₀ * t)) * Real.exp (-s.re * t) :=
          mul_le_mul_of_nonneg_right hsf_b (Real.exp_pos _).le
      _ = M_B * Real.exp (-(s.re - σ₀) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hm1 : (μ : ℂ) * scalarLaplace (spaceFourier (fun x t ↦ deriv (fun τ ↦ Hz x y τ) t) ξ) s =
      laplaceFourier3 (fun x y'' t ↦ deriv (fun z ↦ Ex x z t) y'') ξ y s -
        Complex.I * (ξ : ℂ) * laplaceFourier3 Ey ξ y s := by
    rw [laplaceFourier3_def, laplaceFourier3_def, scalarLaplace_def, scalarLaplace_def,
      scalarLaplace_def, ← integral_const_mul, ← integral_const_mul]
    rw [← integral_sub hInt_dEx_y (hInt_Ey.const_mul (Complex.I * (ξ : ℂ)))]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
    have hexp_c : Continuous (fun x : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * x)) := by fun_prop
    have hint1 : Integrable (fun x : ℝ ↦
        deriv (fun z ↦ Ex x z t) y * Complex.exp (-Complex.I * ξ * x)) := by
      refine (hReg.integrable_bound.mul_const (Real.exp (σ₀ * |t|))).mono'
        ((((hReg.cont_dy_Ex y hy).comp (continuous_id.prodMk continuous_const)).mul
          hexp_c).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      change ‖deriv (fun z ↦ Ex x z t) y * Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ ≤
        B x * Real.exp (σ₀ * |t|)
      rw [norm_mul, hexp_norm, mul_one]
      exact (hReg.bound_dy x y t hy).1
    have hint2 : Integrable (fun x : ℝ ↦
        deriv (fun x' ↦ Ey x' y t) x * Complex.exp (-Complex.I * ξ * x)) := by
      refine (hReg.integrable_bound.mul_const (Real.exp (σ₀ * |t|))).mono'
        ((((hReg.c1_x_Ey y hy t).continuous_deriv le_rfl).mul hexp_c).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      change ‖deriv (fun x' ↦ Ey x' y t) x * Complex.exp (-Complex.I * (ξ : ℂ) * x)‖ ≤
        B x * Real.exp (σ₀ * |t|)
      rw [norm_mul, hexp_norm, mul_one]
      exact (hReg.bound_dx x y t hy).1
    have hsf : (μ : ℂ) * spaceFourier (fun x t' ↦ deriv (fun τ ↦ Hz x y τ) t') ξ t =
        spaceFourier (fun x t' ↦ deriv (fun z ↦ Ex x z t') y) ξ t -
          Complex.I * (ξ : ℂ) * spaceFourier (fun x t' ↦ Ey x y t') ξ t := by
      rw [← hFour_Ey_x t, spaceFourier_def, spaceFourier_def, spaceFourier_def,
        ← integral_const_mul, ← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← mul_assoc, (hMax x y t hy).1, sub_mul]
    calc (μ : ℂ) * (spaceFourier (fun x t' ↦ deriv (fun τ ↦ Hz x y τ) t') ξ t *
            Complex.exp (-s * t))
        = ((μ : ℂ) * spaceFourier (fun x t' ↦ deriv (fun τ ↦ Hz x y τ) t') ξ t) *
            Complex.exp (-s * t) := by ring
      _ = (spaceFourier (fun x t' ↦ deriv (fun z ↦ Ex x z t') y) ξ t * Complex.exp (-s * t)) -
            Complex.I * (ξ : ℂ) *
              (spaceFourier (fun x t' ↦ Ey x y t') ξ t * Complex.exp (-s * t)) := by
            rw [hsf]; ring
  refine ⟨hEx_ne y hy, hEy_y, ?_⟩
  rw [hLap_Hz, ← laplaceFourier3_def, ← hComm_Ex_y, hdEx_y_eq, hEy_y] at hm1
  rw [dispersionGamma_sq, laplaceFourierForcing_def]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hm1' := congrArg (((ε : ℂ) * s) * ·) hm1
  have hclear : ((ε : ℂ) * s) *
      ((1 / ((ε : ℂ) * s)) * deriv (deriv (fun y' ↦ laplaceFourier3 Hz ξ y' s)) y +
        (1 / s) * deriv (fun y'' ↦ spaceFourier (fun x' _ ↦ Ex x' y'' 0) ξ 0) y -
        Complex.I * (ξ : ℂ) *
          (-(Complex.I * (ξ : ℂ) / ((ε : ℂ) * s)) * laplaceFourier3 Hz ξ y s +
            (1 / s) * spaceFourier (fun x' _ ↦ Ey x' y 0) ξ 0)) =
      deriv (deriv (fun y' ↦ laplaceFourier3 Hz ξ y' s)) y +
        (ε : ℂ) * deriv (fun y'' ↦ spaceFourier (fun x' _ ↦ Ex x' y'' 0) ξ 0) y +
        Complex.I ^ 2 * (ξ : ℂ) ^ 2 * laplaceFourier3 Hz ξ y s -
        Complex.I * (ξ : ℂ) * (ε : ℂ) * spaceFourier (fun x' _ ↦ Ey x' y 0) ξ 0 := by
    field_simp [hεC, hs_ne]; ring
  rw [hclear, hI2] at hm1'
  linear_combination -hm1'

/-- **Vertical Green's integration-by-parts identity**: for any piecewise-$C^2$ vertical profile
$H : \mathbb{R} \to \mathbb{C}$ and integrable-weighted forcing $f : \mathbb{R} \to \mathbb{C}$
satisfying $H''(y) - \gamma^2 H(y) = f(y)$ for all $y \ne 0$, one-sided jump
$H(0^+) - H(0^-) = J$, continuous vertical derivative $H'(0^+) = H'(0^-) = H'_0$, and asymptotic
decay $(H'(y) \pm \gamma H(y)) e^{-\gamma |y|} \to 0$ as $y \to \pm\infty$,
$$2 H'_0 + \gamma J = -\int_{-\infty}^\infty f(y) \,\mathrm{sgn}(y)\,e^{-\gamma |y|}\,\mathrm{d}y.$$
-/
theorem vertical_greens_ibp_identity
    {H f : ℝ → ℂ} {γ J H'₀ Hplus Hminus : ℂ}
    (hODE : ∀ y : ℝ, y ≠ 0 → deriv (deriv H) y - γ ^ 2 * H y = f y)
    (hDiff1 : ∀ y : ℝ, y ≠ 0 → DifferentiableAt ℝ H y)
    (hDiff2 : ∀ y : ℝ, y ≠ 0 → DifferentiableAt ℝ (deriv H) y)
    (hH_plus : Tendsto H (nhdsWithin 0 (Ioi 0)) (𝓝 Hplus))
    (hH_minus : Tendsto H (nhdsWithin 0 (Iio 0)) (𝓝 Hminus))
    (hJump : Hplus - Hminus = J)
    (hdH_plus : Tendsto (deriv H) (nhdsWithin 0 (Ioi 0)) (𝓝 H'₀))
    (hdH_minus : Tendsto (deriv H) (nhdsWithin 0 (Iio 0)) (𝓝 H'₀))
    (hDecay_top : Tendsto (fun y : ℝ ↦ (deriv H y + γ * H y) * Complex.exp (-γ * |y|))
      atTop (𝓝 0))
    (hDecay_bot : Tendsto (fun y : ℝ ↦ (deriv H y - γ * H y) * Complex.exp (-γ * |y|))
      atBot (𝓝 0))
    (hf_int : Integrable (fun y : ℝ ↦ f y * (realSgn y : ℂ) * Complex.exp (-γ * |y|))) :
    2 * H'₀ + γ * J = -∫ y : ℝ, f y * (realSgn y : ℂ) * Complex.exp (-γ * |y|) := by
  let g : ℝ → ℂ := fun y ↦ f y * (realSgn y : ℂ) * Complex.exp (-γ * |y|)
  -- Upper half-line `(0, ∞)` via exact antiderivative `(H' + γ H) exp(-γ y)`
  let Gp : ℝ → ℂ := fun y ↦
    if y = 0 then H'₀ + γ * Hplus else (deriv H y + γ * H y) * Complex.exp (-γ * y)
  have hGp_cont : ContinuousWithinAt Gp (Ici 0) 0 := by
    rw [ContinuousWithinAt, ← insert_Ioi, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds Gp 0, ?_⟩
    simp only [Gp, ↓reduceIte]
    have hexp0 : Tendsto (fun y : ℝ ↦ Complex.exp (-γ * (y : ℂ)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
      have hc : Continuous (fun y : ℝ ↦ Complex.exp (-γ * (y : ℂ))) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine ((hdH_plus.add (hH_plus.const_mul γ)).mul hexp0 |>.congr' ?_).trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    simp [hy.ne']
  have hGp_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt Gp (g y) y := fun y (hy : 0 < y) ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ deriv H z + γ * H z)
        (deriv (deriv H) y + γ * deriv H y) y :=
      (hDiff2 y hy.ne').hasDerivAt.add ((hDiff1 y hy.ne').hasDerivAt.const_mul γ)
    have hd2 : HasDerivAt (fun z : ℝ ↦ Complex.exp (-γ * (z : ℂ)))
        (-γ * Complex.exp (-γ * (y : ℂ))) y := by
      have hlin : HasDerivAt (fun z : ℝ ↦ -γ * (z : ℂ)) (-γ) y := by
        simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (-γ)
      exact hlin.cexp.congr_deriv (by ring)
    refine ((hd1.mul hd2).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hy] with z (hz : 0 < z)
      simp [Gp, hz.ne']
    · dsimp [g]
      rw [realSgn_of_pos hy, abs_of_pos hy, ← hODE y hy.ne']
      push_cast; ring
  have hGp_top : Tendsto Gp atTop (𝓝 0) := by
    refine hDecay_top.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y (hy : 0 < y)
    simp [Gp, hy.ne', abs_of_pos hy]
  have hInt_Ioi := integral_Ioi_of_hasDerivAt_of_tendsto hGp_cont hGp_deriv
    hf_int.integrableOn hGp_top
  simp only [Gp, ↓reduceIte, zero_sub] at hInt_Ioi
  -- Lower half-line `(-∞, 0)` via exact antiderivative `(-H' + γ H) exp(γ y)`
  let Gm : ℝ → ℂ := fun y ↦
    if y = 0 then -H'₀ + γ * Hminus else (-deriv H y + γ * H y) * Complex.exp (γ * y)
  have hGm_cont : ContinuousWithinAt Gm (Iic 0) 0 := by
    rw [ContinuousWithinAt, ← insert_Iio, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds Gm 0, ?_⟩
    simp only [Gm, ↓reduceIte]
    have hexp0 : Tendsto (fun y : ℝ ↦ Complex.exp (γ * (y : ℂ)))
        (nhdsWithin 0 (Iio 0)) (𝓝 1) := by
      have hc : Continuous (fun y : ℝ ↦ Complex.exp (γ * (y : ℂ))) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine (((hdH_minus.neg).add (hH_minus.const_mul γ)).mul hexp0 |>.congr' ?_).trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
    simp [hy.ne]
  have hGm_deriv : ∀ y ∈ Iio (0 : ℝ), HasDerivAt Gm (g y) y := fun y (hy : y < 0) ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ -deriv H z + γ * H z)
        (-deriv (deriv H) y + γ * deriv H y) y :=
      (hDiff2 y hy.ne).hasDerivAt.neg.add ((hDiff1 y hy.ne).hasDerivAt.const_mul γ)
    have hd2 : HasDerivAt (fun z : ℝ ↦ Complex.exp (γ * (z : ℂ)))
        (γ * Complex.exp (γ * (y : ℂ))) y := by
      have hlin : HasDerivAt (fun z : ℝ ↦ γ * (z : ℂ)) γ y := by
        simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul γ
      exact hlin.cexp.congr_deriv (by ring)
    refine ((hd1.mul hd2).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hy] with z (hz : z < 0)
      simp [Gm, hz.ne]
    · dsimp [g]
      rw [realSgn_of_neg hy, abs_of_neg hy, ← hODE y hy.ne]
      have hexp_eq : Complex.exp (-γ * ((-y : ℝ) : ℂ)) = Complex.exp (γ * (y : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp_eq]; push_cast; ring
  have hGm_bot : Tendsto Gm atBot (𝓝 0) := by
    have hneg := hDecay_bot.neg
    rw [neg_zero] at hneg
    refine hneg.congr' ?_
    filter_upwards [Iio_mem_atBot (0 : ℝ)] with y (hy : y < 0)
    simp only [Gm, hy.ne, ↓reduceIte, abs_of_neg hy]
    have hexp_eq : Complex.exp (-γ * ((-y : ℝ) : ℂ)) = Complex.exp (γ * (y : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp_eq]; ring
  have hInt_Iic := integral_Iic_of_hasDerivAt_of_tendsto hGm_cont hGm_deriv
    hf_int.integrableOn hGm_bot
  simp only [Gm, ↓reduceIte, sub_zero] at hInt_Iic
  have hSplit : ∫ y : ℝ, g y = (∫ y in Iic (0 : ℝ), g y) + ∫ y in Ioi (0 : ℝ), g y := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
  change 2 * H'₀ + γ * J = -∫ y : ℝ, g y
  rw [hSplit, hInt_Iic, hInt_Ioi, ← hJump]
  ring

/-- Solved sheet normal-derivative formula:
$$\partial_y \widetilde{\widehat{H_z}}(\xi, 0, s) =
-\frac{\gamma}{2} J - \frac{1}{2} \int_{-\infty}^\infty f(y)\,\mathrm{sgn}(y)\,e^{-\gamma |y|}
\,\mathrm{d}y.$$ -/
theorem vertical_greens_dHzdy_eq
    {H f : ℝ → ℂ} {γ J H'₀ Hplus Hminus : ℂ}
    (hODE : ∀ y : ℝ, y ≠ 0 → deriv (deriv H) y - γ ^ 2 * H y = f y)
    (hDiff1 : ∀ y : ℝ, y ≠ 0 → DifferentiableAt ℝ H y)
    (hDiff2 : ∀ y : ℝ, y ≠ 0 → DifferentiableAt ℝ (deriv H) y)
    (hH_plus : Tendsto H (nhdsWithin 0 (Ioi 0)) (𝓝 Hplus))
    (hH_minus : Tendsto H (nhdsWithin 0 (Iio 0)) (𝓝 Hminus))
    (hJump : Hplus - Hminus = J)
    (hdH_plus : Tendsto (deriv H) (nhdsWithin 0 (Ioi 0)) (𝓝 H'₀))
    (hdH_minus : Tendsto (deriv H) (nhdsWithin 0 (Iio 0)) (𝓝 H'₀))
    (hDecay_top : Tendsto (fun y : ℝ ↦ (deriv H y + γ * H y) * Complex.exp (-γ * |y|))
      atTop (𝓝 0))
    (hDecay_bot : Tendsto (fun y : ℝ ↦ (deriv H y - γ * H y) * Complex.exp (-γ * |y|))
      atBot (𝓝 0))
    (hf_int : Integrable (fun y : ℝ ↦ f y * (realSgn y : ℂ) * Complex.exp (-γ * |y|))) :
    H'₀ = -(γ / 2) * J - (1 / 2 : ℂ) * ∫ y : ℝ, f y * (realSgn y : ℂ) * Complex.exp (-γ * |y|) := by
  have hibp := vertical_greens_ibp_identity hODE hDiff1 hDiff2 hH_plus hH_minus hJump
    hdH_plus hdH_minus hDecay_top hDecay_bot hf_int
  linear_combination (1 / 2 : ℂ) * hibp

/-- Sheet tangential electric-field representation in the Laplace–Fourier domain:
combining $E_0 = \frac{1}{\varepsilon s} H'_0 + \frac{1}{s} E_{\mathrm{init}}$ with
`vertical_greens_dHzdy_eq` yields
$$E_0 = -\frac{\gamma}{2\varepsilon s} J
- \frac{1}{2\varepsilon s} \int_{-\infty}^\infty \mathrm{sgn}(y)\,e^{-\gamma |y|} f(y)\,\mathrm{d}y
+ \frac{1}{s} E_{\mathrm{init}}.$$ -/
theorem vertical_greens_sheet_Ex_eq
    {ε : ℝ} (hε : ε ≠ 0) {s : ℂ} (hs : s ≠ 0)
    {H f : ℝ → ℂ} {γ J H'₀ Hplus Hminus E₀ E_init : ℂ}
    (hE₀ : E₀ = (1 / ((ε : ℂ) * s)) * H'₀ + (1 / s) * E_init)
    (hODE : ∀ y : ℝ, y ≠ 0 → deriv (deriv H) y - γ ^ 2 * H y = f y)
    (hDiff1 : ∀ y : ℝ, y ≠ 0 → DifferentiableAt ℝ H y)
    (hDiff2 : ∀ y : ℝ, y ≠ 0 → DifferentiableAt ℝ (deriv H) y)
    (hH_plus : Tendsto H (nhdsWithin 0 (Ioi 0)) (𝓝 Hplus))
    (hH_minus : Tendsto H (nhdsWithin 0 (Iio 0)) (𝓝 Hminus))
    (hJump : Hplus - Hminus = J)
    (hdH_plus : Tendsto (deriv H) (nhdsWithin 0 (Ioi 0)) (𝓝 H'₀))
    (hdH_minus : Tendsto (deriv H) (nhdsWithin 0 (Iio 0)) (𝓝 H'₀))
    (hDecay_top : Tendsto (fun y : ℝ ↦ (deriv H y + γ * H y) * Complex.exp (-γ * |y|))
      atTop (𝓝 0))
    (hDecay_bot : Tendsto (fun y : ℝ ↦ (deriv H y - γ * H y) * Complex.exp (-γ * |y|))
      atBot (𝓝 0))
    (hf_int : Integrable (fun y : ℝ ↦ f y * (realSgn y : ℂ) * Complex.exp (-γ * |y|))) :
    E₀ = -(γ / (2 * (ε : ℂ) * s)) * J -
        (1 / (2 * (ε : ℂ) * s)) * (∫ y : ℝ, (realSgn y : ℂ) * Complex.exp (-γ * |y|) * f y) +
        (1 / s) * E_init := by
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hdH := vertical_greens_dHzdy_eq hODE hDiff1 hDiff2 hH_plus hH_minus hJump
    hdH_plus hdH_minus hDecay_top hDecay_bot hf_int
  have hcomm : (∫ y : ℝ, (realSgn y : ℂ) * Complex.exp (-γ * |y|) * f y) =
      ∫ y : ℝ, f y * (realSgn y : ℂ) * Complex.exp (-γ * |y|) :=
    integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  rw [hE₀, hdH, hcomm]
  field_simp [hεC, hs]

/-! ### 2. Inverse Transform Identities for All Three Sheet Electric-Field Terms -/

/-- Algebraic relation $\eta = \frac{1}{\varepsilon c}$ between the bulk wave impedance
`waveImpedance μ ε` and wave speed `waveSpeed μ ε` for $\mu > 0, \varepsilon > 0$. -/
theorem waveImpedance_eq_inv_eps_mul_inv_waveSpeed {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    waveImpedance μ ε = (1 / ε) * (1 / waveSpeed μ ε) := by
  rw [waveImpedance_def, waveSpeed_def, one_div_one_div, Real.sqrt_div hμ.le ε,
    Real.sqrt_mul hμ.le ε]
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hε_ne : ε ≠ 0 := hε.ne'
  have hsq_ne : Real.sqrt ε ≠ 0 := Real.sqrt_ne_zero'.mpr hε
  field_simp [hε_ne, hsq_ne]
  rw [hsq]

/-- Positive convolution Laplace integrability: if $f(t) e^{-s t}$ and $g(t) e^{-s t}$ are
integrable on $[0, \infty)$, then `(causalConv f g t) * exp(-s * t)` is integrable on $[0, \infty)$.
-/
theorem integrableOn_causalConv_laplace {f g : ℝ → ℂ} {s : ℂ}
    (hf : IntegrableOn (fun t ↦ f t * Complex.exp (-s * t)) (Ici 0))
    (hg : IntegrableOn (fun t ↦ g t * Complex.exp (-s * t)) (Ici 0)) :
    IntegrableOn (fun t ↦ causalConv f g t * Complex.exp (-s * t)) (Ici 0) := by
  let F : ℝ → ℂ := fun t ↦ f t * Complex.exp (-s * t)
  let G : ℝ → ℂ := fun t ↦ g t * Complex.exp (-s * t)
  have hf_ioi : IntegrableOn F (Ioi 0) := (integrableOn_Ici_iff_integrableOn_Ioi).mp hf
  have hg_ioi : IntegrableOn G (Ioi 0) := (integrableOn_Ici_iff_integrableOn_Ioi).mp hg
  have hpos : IntegrableOn (MeasureTheory.posConvolution F G (ContinuousLinearMap.mul ℝ ℂ) volume)
      (Ioi 0) :=
    (MeasureTheory.integrable_posConvolution
      hf_ioi hg_ioi (ContinuousLinearMap.mul ℝ ℂ)).integrableOn
  refine (integrableOn_Ici_iff_integrableOn_Ioi).mpr ?_
  refine hpos.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [MeasureTheory.posConvolution, Set.indicator_of_mem ht]
  simp only [ContinuousLinearMap.mul_apply', F, G]
  rw [causalConv_def, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hexp : Complex.exp (-s * (t : ℂ)) =
      Complex.exp (-s * (τ : ℂ)) * Complex.exp (-s * ((t - τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- **Term 1 Laplace identity**: for $\mu > 0$, $\varepsilon > 0$, $\xi \in \mathbb{R}$, and
$\mathrm{Re}(s) > 0$, the Laplace transform of
$-\frac{\eta}{2}\bigl(\widetilde{j}(t) + (k_1(c, \xi, \cdot) *_t \widetilde{j})(t)\bigr)$ equals
$-\frac{\gamma(\xi, s)}{2\varepsilon s}\,\mathcal{L}\{\widetilde{j}\}(s)$. -/
theorem scalarLaplace_term1_current {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (ξ : ℝ)
    {j_tilde : ℝ → ℂ} {s : ℂ} (hs : 0 < s.re)
    (hj : IntegrableOn (fun t ↦ j_tilde t * Complex.exp (-s * t)) (Ici 0)) :
    scalarLaplace
      (fun t ↦ -((waveImpedance μ ε : ℂ) / 2) *
        (j_tilde t + causalConv (fun τ ↦ (besselKernelK1 (waveSpeed μ ε) ξ τ : ℂ)) j_tilde t)) s =
      -(dispersionGamma μ ε ξ s / (2 * (ε : ℂ) * s)) * scalarLaplace j_tilde s := by
  let c : ℝ := waveSpeed μ ε
  have hk_int := integrableOn_besselKernelK1_laplace c ξ hs
  have hconv_int := integrableOn_causalConv_laplace hk_int hj
  have hconv_eq := scalarLaplace_causalConv hk_int hj
  have hlin : scalarLaplace
      (fun t ↦ -((waveImpedance μ ε : ℂ) / 2) *
        (j_tilde t + causalConv (fun τ ↦ (besselKernelK1 c ξ τ : ℂ)) j_tilde t)) s =
      -((waveImpedance μ ε : ℂ) / 2) *
        (scalarLaplace j_tilde s +
          scalarLaplace (causalConv (fun τ ↦ (besselKernelK1 c ξ τ : ℂ)) j_tilde) s) := by
    rw [scalarLaplace_def, scalarLaplace_def, scalarLaplace_def, ← integral_add hj hconv_int,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ici fun t _ ↦ by ring
  change scalarLaplace
      (fun t ↦ -((waveImpedance μ ε : ℂ) / 2) *
        (j_tilde t + causalConv (fun τ ↦ (besselKernelK1 c ξ τ : ℂ)) j_tilde t)) s = _
  rw [hlin, hconv_eq]
  have hdisp := inv_c_mul_scalarLaplace_besselKernelK1_add_inv_c hμ hε ξ hs
  have hc_def : c = 1 / Real.sqrt (μ * ε) := waveSpeed_def μ ε
  rw [← hc_def] at hdisp
  have hη := waveImpedance_eq_inv_eps_mul_inv_waveSpeed hμ hε
  have hηC : (waveImpedance μ ε : ℂ) = (1 / (ε : ℂ)) * ((1 / c : ℝ) : ℂ) := by
    rw [hη]; push_cast; rfl
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hs_ne : s ≠ 0 := fun h0 ↦ hs.ne (by rw [h0, Complex.zero_re])
  rw [hηC]
  calc -(1 / (ε : ℂ) * ((1 / c : ℝ) : ℂ) / 2) *
          (scalarLaplace j_tilde s +
            scalarLaplace (fun τ ↦ (besselKernelK1 c ξ τ : ℂ)) s * scalarLaplace j_tilde s)
      = -(1 / (2 * (ε : ℂ))) *
          (((1 / c : ℝ) : ℂ) * scalarLaplace (fun τ ↦ (besselKernelK1 c ξ τ : ℂ)) s +
            ((1 / c : ℝ) : ℂ)) * scalarLaplace j_tilde s := by ring
    _ = -(1 / (2 * (ε : ℂ))) * (dispersionGamma μ ε ξ s / s) * scalarLaplace j_tilde s := by
          rw [hdisp]
    _ = -(dispersionGamma μ ε ξ s / (2 * (ε : ℂ) * s)) * scalarLaplace j_tilde s := by
          field_simp [hεC, hs_ne]

/-- Modal initial-data forcing profile
$f_{\mathrm{mode}}(\xi_0, y, s) = -\mu \varepsilon (s - s_0)\,\mathrm{sgn}(y)\,e^{-\gamma_0 |y|}$
evaluated at the background plasmon wavenumber $\xi = \xi_0$. -/
def modalInitForcing (μ ε : ℝ) (s₀ γ₀ : ℂ) (_ξ₀ y : ℝ) (s : ℂ) : ℂ :=
  -(μ * ε : ℂ) * (s - s₀) * (realSgn y : ℂ) * Complex.exp (-γ₀ * |y|)

theorem modalInitForcing_def (μ ε : ℝ) (s₀ γ₀ : ℂ) (ξ₀ y : ℝ) (s : ℂ) :
    modalInitForcing μ ε s₀ γ₀ ξ₀ y s =
      -(μ * ε : ℂ) * (s - s₀) * (realSgn y : ℂ) * Complex.exp (-γ₀ * |y|) := rfl

@[simp, grind =]
theorem modalInitForcing_apply (μ ε : ℝ) (s₀ γ₀ : ℂ) (ξ₀ y : ℝ) (s : ℂ) :
    modalInitForcing μ ε s₀ γ₀ ξ₀ y s =
      -(μ * ε : ℂ) * (s - s₀) * (realSgn y : ℂ) * Complex.exp (-γ₀ * |y|) := rfl

/-- At $t = 0$ and $y \ne 0$, inserting the background plasmon initial fields
`(bgHz, ∂_y bgEx, bgEy)` into `laplaceFourierForcing` at $\xi = \xi_0$ reproduces
`modalInitForcing μ ε s₀ γ₀ ξ₀ y s * exp(i ξ₀ x)` whenever `(ξ₀, s₀, γ₀)` satisfies the bulk
dispersion relation `SatisfiesDispersion μ ε ξ₀ s₀ γ₀`. -/
theorem modalInitForcing_eq_laplaceFourierForcing
    {μ ε ξ₀ : ℝ} {s₀ γ₀ : ℂ} (hε : ε ≠ 0) (hs₀ : s₀ ≠ 0)
    (hDisp : SatisfiesDispersion μ ε ξ₀ s₀ γ₀)
    (x : ℝ) {y : ℝ} (hy : y ≠ 0) (s : ℂ) :
    laplaceFourierForcing μ ε
      (fun _ y' ↦ bgHz ξ₀ s₀ γ₀ x y' 0)
      (fun _ y' ↦ deriv (fun z ↦ bgEx ε ξ₀ s₀ γ₀ x z 0) y')
      (fun _ y' ↦ bgEy ε ξ₀ s₀ γ₀ x y' 0)
      ξ₀ y s =
      modalInitForcing μ ε s₀ γ₀ ξ₀ y s * Complex.exp (Complex.I * ξ₀ * x) := by
  have hd_abs : HasDerivAt (fun z : ℝ ↦ ((_root_.abs z : ℝ) : ℂ))
      ((realSgn y : ℝ) : ℂ) y := (hasDerivAt_abs_of_ne_zero hy).ofReal_comp
  have hd_exp : HasDerivAt (fun z : ℝ ↦ Complex.exp (-γ₀ * ((_root_.abs z : ℝ) : ℂ)))
      (-γ₀ * (realSgn y : ℂ) * Complex.exp (-γ₀ * |y|)) y :=
    (hd_abs.const_mul (-γ₀)).cexp.congr_deriv (by ring)
  have hd_bgEx : HasDerivAt (fun z : ℝ ↦ bgEx ε ξ₀ s₀ γ₀ x z 0)
      (-γ₀ * (realSgn y : ℂ) * bgEx ε ξ₀ s₀ γ₀ x y 0) y := by
    have hmul := (hd_exp.const_mul ((γ₀ / ((ε : ℂ) * s₀)) *
      Complex.exp (Complex.I * ξ₀ * x))).mul_const (Complex.exp (-s₀ * (0 : ℝ)))
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ rfl) |>.congr_deriv ?_
    rw [bgEx_def]; ring
  have hdEx := hd_bgEx.deriv
  rw [satisfiesDispersion_def] at hDisp
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [laplaceFourierForcing_def, modalInitForcing_def, hdEx, bgEx_def, bgHz_def, bgEy_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have h1 : (ε : ℂ) * (-γ₀ * (realSgn y : ℂ) * (γ₀ / ((ε : ℂ) * s₀) *
      Complex.exp (Complex.I * ↑ξ₀ * ↑x) * Complex.exp (-γ₀ * ↑|y|))) =
      -((γ₀ ^ 2 / s₀) * (realSgn y : ℂ) * Complex.exp (Complex.I * ↑ξ₀ * ↑x) *
        Complex.exp (-γ₀ * ↑|y|)) := by
    field_simp [hεC, hs₀]
  have h2 : Complex.I * ↑ξ₀ * (ε : ℂ) * (Complex.I * ↑ξ₀ / ((ε : ℂ) * s₀) *
      (realSgn y : ℂ) * Complex.exp (Complex.I * ↑ξ₀ * ↑x) * Complex.exp (-γ₀ * ↑|y|)) =
      ((Complex.I ^ 2 * (ξ₀ : ℂ) ^ 2 / s₀) * (realSgn y : ℂ) *
        Complex.exp (Complex.I * ↑ξ₀ * ↑x) * Complex.exp (-γ₀ * ↑|y|)) := by
    field_simp [hεC, hs₀]
  rw [h1, h2]
  have hnum : (γ₀ ^ 2 + Complex.I ^ 2 * (ξ₀ : ℂ) ^ 2) / s₀ = (μ * ε : ℂ) * s₀ := by
    rw [hDisp, hI2]
    field_simp [hs₀]; ring
  calc -((μ * ε : ℂ) * s) * ((realSgn y : ℂ) * Complex.exp (Complex.I * ↑ξ₀ * ↑x) *
          Complex.exp (-γ₀ * ↑|y|)) -
        -((γ₀ ^ 2 / s₀) * (realSgn y : ℂ) * Complex.exp (Complex.I * ↑ξ₀ * ↑x) *
          Complex.exp (-γ₀ * ↑|y|)) +
        (Complex.I ^ 2 * (ξ₀ : ℂ) ^ 2 / s₀) * (realSgn y : ℂ) *
          Complex.exp (Complex.I * ↑ξ₀ * ↑x) * Complex.exp (-γ₀ * ↑|y|)
      = (-(μ * ε : ℂ) * s + (γ₀ ^ 2 + Complex.I ^ 2 * (ξ₀ : ℂ) ^ 2) / s₀) *
          (realSgn y : ℂ) * Complex.exp (Complex.I * ↑ξ₀ * ↑x) * Complex.exp (-γ₀ * ↑|y|) := by ring
    _ = (-(μ * ε : ℂ) * s + (μ * ε : ℂ) * s₀) *
          (realSgn y : ℂ) * Complex.exp (Complex.I * ↑ξ₀ * ↑x) * Complex.exp (-γ₀ * ↑|y|) := by
          rw [hnum]
    _ = -(μ * ε : ℂ) * (s - s₀) * (realSgn y : ℂ) * Complex.exp (-γ₀ * |y|) *
          Complex.exp (Complex.I * ↑ξ₀ * ↑x) := by ring

/-- Vertical integral of $\mathrm{sgn}(y)\,e^{-\gamma |y|}$ against `modalInitForcing`: for $\mu
> 0$, $\varepsilon > 0$, $\mathrm{Re}(s) > 0$, and
$\mathrm{Re}(\gamma_0) > 0$,
$$-\frac{1}{2\varepsilon s} \int_{-\infty}^\infty \mathrm{sgn}(y)\,e^{-\gamma(\xi_0, s)|y|}
f_{\mathrm{mode}}(\xi_0, y, s)\,\mathrm{d}y =
\frac{\mu (s - s_0)}{s\bigl(\gamma(\xi_0, s) + \gamma_0\bigr)}.$$ -/
theorem modalInitForcing_vertical_integral_eq
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (ξ₀ : ℝ) {s₀ γ₀ s : ℂ}
    (hs : 0 < s.re) (hγ₀ : 0 < γ₀.re) :
    -(1 / (2 * (ε : ℂ) * s)) *
        (∫ y : ℝ, (realSgn y : ℂ) * Complex.exp (-dispersionGamma μ ε ξ₀ s * |y|) *
          modalInitForcing μ ε s₀ γ₀ ξ₀ y s) =
      (μ : ℂ) * (s - s₀) / (s * (dispersionGamma μ ε ξ₀ s + γ₀)) := by
  let α : ℂ := dispersionGamma μ ε ξ₀ s + γ₀
  have hα_re : 0 < α.re := add_pos (dispersionGamma_re_pos hμ hε ξ₀ hs) hγ₀
  have hα_ne : α ≠ 0 := fun h0 ↦ hα_re.ne (by rw [h0, Complex.zero_re])
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hs_ne : s ≠ 0 := fun h0 ↦ hs.ne (by rw [h0, Complex.zero_re])
  -- Bilateral integral `∫ y : ℝ, exp(-α * |y|) = 2 / α`
  have hexp_ioi_int : IntegrableOn (fun y : ℝ ↦ Complex.exp ((-α) * y)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simp [hα_re]) 0
  have hexp_ioi_val : ∫ y in Ioi (0 : ℝ), Complex.exp (-α * |y|) = 1 / α := by
    have hcongr : EqOn (fun y : ℝ ↦ Complex.exp (-α * |y|))
        (fun y : ℝ ↦ Complex.exp ((-α) * y)) (Ioi 0) := fun y (hy : 0 < y) ↦ by
      dsimp only
      rw [abs_of_pos hy, neg_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_exp_mul_complex_Ioi (by simp [hα_re]) 0,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [hα_ne]
  have hexp_abs_int : Integrable (fun y : ℝ ↦ Complex.exp (-α * |y|)) := by
    have hpos : IntegrableOn (fun y : ℝ ↦ Complex.exp (-α * |y|)) (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact hexp_ioi_int.congr_fun (fun y (hy : 0 < y) ↦ by
        dsimp only; rw [abs_of_pos hy, neg_mul]) measurableSet_Ioi
    have hneg : IntegrableOn (fun y : ℝ ↦ Complex.exp (-α * |y|)) (Iic 0) := by
      have hcomp := integrableOn_exp_mul_complex_Iic (a := α) hα_re 0
      exact hcomp.congr_fun (fun y (hy : y ≤ 0) ↦ by
        dsimp only; rw [abs_of_nonpos hy]; push_cast; ring_nf) measurableSet_Iic
    rw [← integrableOn_univ, ← Iic_union_Ioi]
    exact hneg.union (hpos.mono_set Ioi_subset_Ici_self)
  have hexp_abs_val : ∫ y : ℝ, Complex.exp (-α * |y|) = 2 / α := by
    have hsplit : ∫ y : ℝ, Complex.exp (-α * |y|) =
        (∫ y in Iic (0 : ℝ), Complex.exp (-α * |y|)) +
          ∫ y in Ioi (0 : ℝ), Complex.exp (-α * |y|) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hexp_abs_int.integrableOn hexp_abs_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have hiic : ∫ y in Iic (0 : ℝ), Complex.exp (-α * |y|) = 1 / α := by
      have hcongr : EqOn (fun y : ℝ ↦ Complex.exp (-α * |y|))
          (fun y : ℝ ↦ Complex.exp (α * y)) (Iic 0) := fun y (hy : y ≤ 0) ↦ by
        dsimp only; rw [abs_of_nonpos hy]; push_cast; ring_nf
      rw [setIntegral_congr_fun measurableSet_Iic hcongr,
        integral_exp_mul_complex_Iic hα_re 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [hsplit, hiic, hexp_ioi_val]
    ring
  -- Evaluate the weighted integral using `realSgn y ^ 2 = 1` for `y ≠ 0`
  have hae : (fun y : ℝ ↦ (realSgn y : ℂ) * Complex.exp (-dispersionGamma μ ε ξ₀ s * |y|) *
        modalInitForcing μ ε s₀ γ₀ ξ₀ y s) =ᶠ[ae volume]
      fun y : ℝ ↦ (-(μ * ε : ℂ) * (s - s₀)) * Complex.exp (-α * |y|) := by
    have h0_null : ({0} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
      mem_ae_iff.mpr (by simp)
    filter_upwards [h0_null] with y (hy : y ≠ 0)
    dsimp only [modalInitForcing, α]
    have hsgn2 : (realSgn y : ℂ) * (realSgn y : ℂ) = 1 := by
      exact_mod_cast realSgn_mul_self_of_ne_zero hy
    calc (realSgn y : ℂ) * Complex.exp (-dispersionGamma μ ε ξ₀ s * |y|) *
          (-(μ * ε : ℂ) * (s - s₀) * (realSgn y : ℂ) * Complex.exp (-γ₀ * |y|))
        = (-(μ * ε : ℂ) * (s - s₀)) * ((realSgn y : ℂ) * (realSgn y : ℂ)) *
            (Complex.exp (-dispersionGamma μ ε ξ₀ s * |y|) * Complex.exp (-γ₀ * |y|)) := by ring
      _ = (-(μ * ε : ℂ) * (s - s₀)) *
            Complex.exp (-(dispersionGamma μ ε ξ₀ s + γ₀) * |y|) := by
          rw [hsgn2, mul_one, ← Complex.exp_add]
          congr 2; ring
  rw [integral_congr_ae hae, integral_const_mul, hexp_abs_val]
  change -(1 / (2 * (ε : ℂ) * s)) * ((-(μ * ε : ℂ) * (s - s₀)) * (2 / α)) =
    (μ : ℂ) * (s - s₀) / (s * α)
  field_simp [hεC, hs_ne, hα_ne]

/-- First partial-fraction identity for Term 2 at $\xi = \xi_0$: if
$\gamma^2 = \mu \varepsilon s^2 + \xi_0^2$ and $\gamma_0^2 = \mu \varepsilon s_0^2 + \xi_0^2$,
then for $\varepsilon \ne 0$, $s \ne 0$, $s + s_0 \ne 0$, and $\gamma + \gamma_0 \ne 0$,
$$\frac{\mu (s - s_0)}{s(\gamma + \gamma_0)} =
\frac{\gamma - \gamma_0}{\varepsilon s (s + s_0)}.$$ -/
theorem term2_partial_fraction_first
    {μ ε ξ₀ : ℝ} {s s₀ γ γ₀ : ℂ} (hε : ε ≠ 0) (hs : s ≠ 0) (hss₀ : s + s₀ ≠ 0)
    (hγγ₀ : γ + γ₀ ≠ 0)
    (hγ : γ ^ 2 = (μ * ε : ℂ) * s ^ 2 + (ξ₀ : ℂ) ^ 2)
    (hγ₀ : γ₀ ^ 2 = (μ * ε : ℂ) * s₀ ^ 2 + (ξ₀ : ℂ) ^ 2) :
    (μ : ℂ) * (s - s₀) / (s * (γ + γ₀)) = (γ - γ₀) / ((ε : ℂ) * s * (s + s₀)) := by
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hdiff : γ ^ 2 - γ₀ ^ 2 = (μ * ε : ℂ) * (s - s₀) * (s + s₀) := by
    linear_combination hγ - hγ₀
  rw [div_eq_div_iff (mul_ne_zero hs hγγ₀) (mul_ne_zero (mul_ne_zero hεC hs) hss₀)]
  calc (μ : ℂ) * (s - s₀) * ((ε : ℂ) * s * (s + s₀))
      = s * ((μ * ε : ℂ) * (s - s₀) * (s + s₀)) := by ring
    _ = s * (γ ^ 2 - γ₀ ^ 2) := by rw [← hdiff]
    _ = (γ - γ₀) * (s * (γ + γ₀)) := by ring

/-- Second partial-fraction decomposition for Term 2: for $\varepsilon \ne 0$, $s \ne 0$,
$s_0 \ne 0$, and $s + s_0 \ne 0$,
$$\frac{\gamma - \gamma_0}{\varepsilon s (s + s_0)} =
\frac{\gamma_0}{\varepsilon s_0}\left(\frac{1}{s + s_0} - \frac{1}{s}\right) +
\frac{1}{\varepsilon}\frac{\gamma}{s}\frac{1}{s + s_0}.$$ -/
theorem term2_partial_fraction_second
    {ε : ℝ} {s s₀ γ γ₀ : ℂ} (hε : ε ≠ 0) (hs : s ≠ 0) (hs₀ : s₀ ≠ 0) (hss₀ : s + s₀ ≠ 0) :
    (γ - γ₀) / ((ε : ℂ) * s * (s + s₀)) =
      (γ₀ / ((ε : ℂ) * s₀)) * (1 / (s + s₀) - 1 / s) +
        (1 / (ε : ℂ)) * (γ / s) * (1 / (s + s₀)) := by
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  field_simp [hεC, hs, hs₀, hss₀]
  ring

/-- Laplace transform of a complex exponential $t \mapsto e^{-a t}$ on $[0, \infty)$ for
$\mathrm{Re}(s + a) > 0$. -/
theorem scalarLaplace_cexp_neg_mul {a s : ℂ} (hsa : 0 < (s + a).re) :
    scalarLaplace (fun t ↦ Complex.exp (-a * t)) s = 1 / (s + a) := by
  have hsa_ne : s + a ≠ 0 := fun h0 ↦ hsa.ne (by rw [h0, Complex.zero_re])
  rw [scalarLaplace_def, integral_Ici_eq_integral_Ioi]
  have hcongr : (fun t : ℝ ↦ Complex.exp (-a * t) * Complex.exp (-s * t)) =
      fun t : ℝ ↦ Complex.exp (-(s + a) * t) := by
    ext t; rw [← Complex.exp_add]; congr 1; ring
  have hre : (-(s + a)).re < 0 := by rw [Complex.neg_re, neg_lt_zero]; exact hsa
  rw [hcongr, integral_exp_mul_complex_Ioi hre 0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]
  field_simp [hsa_ne]

/-- **Term 2 Laplace identity**: for $\mu > 0$, $\varepsilon > 0$,
$s_0 \ne 0$, $\mathrm{Re}(\gamma_0) > 0$, and `SatisfiesDispersion μ ε ξ₀ s₀ γ₀`, at any Laplace
frequency $s$ with $\mathrm{Re}(s) > 0$ and $\mathrm{Re}(s + s_0) > 0$,
$$\mathcal{L}\left\{\frac{\eta}{2}\bigl(j_0(x, \cdot) +
  k_1(c, \xi_0, \cdot) *_t j_0(x, \cdot)\bigr)
+ E_{x0}(x, 0, \cdot) - E_{x0}(x, 0, 0)\right\}(s) =
\frac{\mu (s - s_0)}{s\bigl(\gamma(\xi_0, s) + \gamma_0\bigr)} e^{i\xi_0 x}.$$ -/
theorem scalarLaplace_term2_bgMode
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (ξ₀ : ℝ) {s₀ γ₀ : ℂ}
    (hs₀ : s₀ ≠ 0) (hγ₀ : 0 < γ₀.re) (hDisp : SatisfiesDispersion μ ε ξ₀ s₀ γ₀)
    (x : ℝ) {s : ℂ} (hs : 0 < s.re) (hss₀ : 0 < (s + s₀).re) :
    scalarLaplace
      (fun t ↦ ((waveImpedance μ ε : ℂ) / 2) *
          (bgCurrent ξ₀ s₀ x t +
            causalConv (fun τ ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ : ℂ))
              (fun τ ↦ bgCurrent ξ₀ s₀ x τ) t) +
        bgEx ε ξ₀ s₀ γ₀ x 0 t - bgEx ε ξ₀ s₀ γ₀ x 0 0) s =
      ((μ : ℂ) * (s - s₀) / (s * (dispersionGamma μ ε ξ₀ s + γ₀))) *
        Complex.exp (Complex.I * ξ₀ * x) := by
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hs_ne : s ≠ 0 := fun h0 ↦ hs.ne (by rw [h0, Complex.zero_re])
  have hss₀_ne : s + s₀ ≠ 0 := fun h0 ↦ hss₀.ne (by rw [h0, Complex.zero_re])
  let γ : ℂ := dispersionGamma μ ε ξ₀ s
  have hγγ₀_pos : 0 < (γ + γ₀).re := add_pos (dispersionGamma_re_pos hμ hε ξ₀ hs) hγ₀
  have hγγ₀_ne : γ + γ₀ ≠ 0 := fun h0 ↦ hγγ₀_pos.ne (by rw [h0, Complex.zero_re])
  let E_x : ℂ := Complex.exp (Complex.I * ξ₀ * x)
  have hexp_int :
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s₀ * t) * Complex.exp (-s * t)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hre : (-(s + s₀)).re < 0 := by rw [Complex.neg_re, neg_lt_zero]; exact hss₀
    refine (integrableOn_exp_mul_complex_Ioi (a := -(s + s₀)) hre 0).congr_fun
      (fun t _ ↦ by dsimp only; rw [← Complex.exp_add]; congr 1; ring) measurableSet_Ioi
  have h1_int : IntegrableOn (fun t : ℝ ↦ (1 : ℂ) * Complex.exp (-s * t)) (Ici 0) :=
    TauCeti.integrableOn_mul_cexp_neg_mul (M := 1) measurable_const.aestronglyMeasurable
      (fun _ _ ↦ by simp) hs
  have hj0_int :
      IntegrableOn (fun t : ℝ ↦ bgCurrent ξ₀ s₀ x t * Complex.exp (-s * t)) (Ici 0) := by
    have hcongr : (fun t : ℝ ↦ bgCurrent ξ₀ s₀ x t * Complex.exp (-s * t)) =
        fun t : ℝ ↦ (2 * E_x) * (Complex.exp (-s₀ * t) * Complex.exp (-s * t)) := by
      ext t; rw [bgCurrent_def]; dsimp [E_x]; ring
    rw [hcongr]; exact hexp_int.const_mul (2 * E_x)
  have hj0_lap : scalarLaplace (fun t ↦ bgCurrent ξ₀ s₀ x t) s = (2 * E_x) / (s + s₀) := by
    have hcongr : (fun t : ℝ ↦ bgCurrent ξ₀ s₀ x t * Complex.exp (-s * t)) =
        fun t : ℝ ↦ (2 * E_x) * (Complex.exp (-s₀ * t) * Complex.exp (-s * t)) := by
      ext t; rw [bgCurrent_def]; dsimp [E_x]; ring
    rw [scalarLaplace_def, hcongr, integral_const_mul, ← scalarLaplace_def,
      scalarLaplace_cexp_neg_mul hss₀]
    ring
  -- Term-by-term Laplace evaluation using `scalarLaplace_term1_current`
  have ht1 := scalarLaplace_term1_current hμ hε ξ₀ hs hj0_int
  let f1 : ℝ → ℂ := fun t ↦ ((waveImpedance μ ε : ℂ) / 2) *
    (bgCurrent ξ₀ s₀ x t +
      causalConv (fun τ ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ : ℂ))
        (fun τ ↦ bgCurrent ξ₀ s₀ x τ) t)
  have hf1_int : IntegrableOn (fun t ↦ f1 t * Complex.exp (-s * t)) (Ici 0) := by
    have hk_int := integrableOn_besselKernelK1_laplace (waveSpeed μ ε) ξ₀ hs
    have hsum : IntegrableOn
        (fun t ↦ bgCurrent ξ₀ s₀ x t * Complex.exp (-s * t) +
          causalConv (fun τ ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ : ℂ))
            (fun τ ↦ bgCurrent ξ₀ s₀ x τ) t * Complex.exp (-s * t)) (Ici 0) :=
      hj0_int.add (integrableOn_causalConv_laplace hk_int hj0_int)
    have hcm : IntegrableOn
        (fun t ↦ ((waveImpedance μ ε : ℂ) / 2) *
          (bgCurrent ξ₀ s₀ x t * Complex.exp (-s * t) +
            causalConv (fun τ ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ : ℂ))
              (fun τ ↦ bgCurrent ξ₀ s₀ x τ) t * Complex.exp (-s * t))) (Ici 0) :=
      hsum.const_mul ((waveImpedance μ ε : ℂ) / 2)
    exact hcm.congr_fun
      (fun t _ ↦ by dsimp [f1]; ring) measurableSet_Ici
  have hf1_lap : scalarLaplace f1 s = (γ / ((ε : ℂ) * s)) * (1 / (s + s₀)) * E_x := by
    have hneg : scalarLaplace (fun t ↦ -f1 t) s = -(γ / (2 * (ε : ℂ) * s)) * scalarLaplace
        (fun t ↦ bgCurrent ξ₀ s₀ x t) s := by
      convert ht1 using 2; ext t; dsimp [f1]; ring
    have hpull : scalarLaplace (fun t ↦ -f1 t) s = -scalarLaplace f1 s := by
      rw [scalarLaplace_def, scalarLaplace_def, ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ici fun t _ ↦ by ring
    rw [hpull, hj0_lap] at hneg
    have hf1_eq : scalarLaplace f1 s = (γ / (2 * (ε : ℂ) * s)) * ((2 * E_x) / (s + s₀)) := by
      linear_combination -hneg
    rw [hf1_eq]
    field_simp [hεC, hs_ne, hss₀_ne]
  let f2 : ℝ → ℂ := fun t ↦ bgEx ε ξ₀ s₀ γ₀ x 0 t - bgEx ε ξ₀ s₀ γ₀ x 0 0
  have hf2_eq : ∀ t : ℝ, f2 t =
      ((γ₀ / ((ε : ℂ) * s₀)) * E_x) * (Complex.exp (-s₀ * t) - 1) := fun t ↦ by
    dsimp [f2, E_x]
    rw [bgEx_def, bgEx_def]
    simp only [abs_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    ring
  have hf2_int : IntegrableOn (fun t ↦ f2 t * Complex.exp (-s * t)) (Ici 0) := by
    have hsub : IntegrableOn
        (fun t : ℝ ↦ ((γ₀ / ((ε : ℂ) * s₀)) * E_x) *
          (Complex.exp (-s₀ * t) * Complex.exp (-s * t) - (1 : ℂ) * Complex.exp (-s * t)))
        (Ici 0) := (hexp_int.sub h1_int).const_mul ((γ₀ / ((ε : ℂ) * s₀)) * E_x)
    exact hsub.congr_fun (fun t _ ↦ by
      dsimp only; rw [hf2_eq t]; ring) measurableSet_Ici
  have hf2_lap : scalarLaplace f2 s =
      (γ₀ / ((ε : ℂ) * s₀)) * (1 / (s + s₀) - 1 / s) * E_x := by
    have hcongr : (fun t : ℝ ↦ f2 t * Complex.exp (-s * t)) =
        fun t : ℝ ↦ ((γ₀ / ((ε : ℂ) * s₀)) * E_x) *
          (Complex.exp (-s₀ * t) * Complex.exp (-s * t) - (1 : ℂ) * Complex.exp (-s * t)) := by
      ext t; rw [hf2_eq t]; ring
    have h1_lap : scalarLaplace (fun _ ↦ (1 : ℂ)) s = 1 / s := by
      simpa using scalarLaplace_cexp_neg_mul (a := 0) (by simpa using hs)
    rw [scalarLaplace_def, hcongr, integral_const_mul, integral_sub hexp_int h1_int,
      ← scalarLaplace_def, ← scalarLaplace_def, scalarLaplace_cexp_neg_mul hss₀, h1_lap]
    ring
  have htotal :
      scalarLaplace (fun t ↦ f1 t + f2 t) s = scalarLaplace f1 s + scalarLaplace f2 s := by
    rw [scalarLaplace_def, scalarLaplace_def, scalarLaplace_def, ← integral_add hf1_int hf2_int]
    exact setIntegral_congr_fun measurableSet_Ici fun t _ ↦ by ring
  have hgoal_fn : (fun t ↦ ((waveImpedance μ ε : ℂ) / 2) *
        (bgCurrent ξ₀ s₀ x t +
          causalConv (fun τ ↦ (besselKernelK1 (waveSpeed μ ε) ξ₀ τ : ℂ))
            (fun τ ↦ bgCurrent ξ₀ s₀ x τ) t) +
      bgEx ε ξ₀ s₀ γ₀ x 0 t - bgEx ε ξ₀ s₀ γ₀ x 0 0) = fun t ↦ f1 t + f2 t := by
    ext t; dsimp [f1, f2]; ring
  rw [hgoal_fn, htotal, hf1_lap, hf2_lap]
  have hpf1 := term2_partial_fraction_first hε.ne' hs_ne hss₀_ne hγγ₀_ne
    (dispersionGamma_sq μ ε ξ₀ s) (satisfiesDispersion_def μ ε ξ₀ s₀ γ₀ |>.mp hDisp)
  have hpf2 := term2_partial_fraction_second (γ := γ) (γ₀ := γ₀) hε.ne' hs_ne hs₀ hss₀_ne
  change (γ / ((ε : ℂ) * s)) * (1 / (s + s₀)) * E_x +
      (γ₀ / ((ε : ℂ) * s₀)) * (1 / (s + s₀) - 1 / s) * E_x =
    ((μ : ℂ) * (s - s₀) / (s * (γ + γ₀))) * E_x
  rw [hpf1, hpf2]
  ring

/-- **Term 3 Laplace identity**: for $\mathrm{Re}(s) > 0$, the Laplace
transform of the constant initial sheet field $t \mapsto E_{x0}(x, 0, 0)$ equals
$\frac{1}{s} E_{x0}(x, 0, 0)$. -/
theorem scalarLaplace_term3_bgEx_zero
    (ε ξ₀ : ℝ) (s₀ γ₀ : ℂ) (x : ℝ) {s : ℂ} (hs : 0 < s.re) :
    scalarLaplace (fun _ ↦ bgEx ε ξ₀ s₀ γ₀ x 0 0) s =
      (1 / s) * bgEx ε ξ₀ s₀ γ₀ x 0 0 := by
  have hcongr : (fun t : ℝ ↦ bgEx ε ξ₀ s₀ γ₀ x 0 0 * Complex.exp (-s * t)) =
      fun t : ℝ ↦ bgEx ε ξ₀ s₀ γ₀ x 0 0 * (Complex.exp (-0 * t) * Complex.exp (-s * t)) := by
    ext t; simp
  rw [scalarLaplace_def, hcongr, integral_const_mul, ← scalarLaplace_def,
    scalarLaplace_cexp_neg_mul (a := 0) (by simpa using hs), add_zero, mul_comm]

end Papers.arxiv_2506_11390

