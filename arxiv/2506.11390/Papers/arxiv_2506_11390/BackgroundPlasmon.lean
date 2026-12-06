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

public import Papers.arxiv_2506_11390.MaxwellSheet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Constant-Drude-Weight Background Plasmon Mode and Dispersion Asymptotics

This module formalizes Section 2.2 (and the Section 4.4 benchmark frequency) of Fadil Santosa and
Tong Shi, *Analysis and Simulation of Plasmons in Graphene with Time- and Space-dependent Drude
Weight*, `arXiv:2506.11390v1`, under standard Lean axioms.

## Mathematical overview

When the graphene sheet has constant Drude weight $D(x, t) \equiv D_0 > 0$ and relaxation time
$\tau \in (0, \infty]$, separating variables with spatial wavenumber $\xi_0 \in \mathbb{R}$,
temporal exponent $s_0 \in \mathbb{C}$, and vertical decay rate $\gamma_0 \in \mathbb{C}$ produces
an exact mode $(E_{x0}, E_{y0}, H_{z0}, j_0)$ solving the coupled TM Maxwell–Drude sheet system
whenever $(\xi_0, s_0, \gamma_0)$ satisfies the bulk dispersion relation
$\gamma_0^2 = \mu\varepsilon s_0^2 + \xi_0^2$ and the modal Drude boundary condition
$-2 s_0 = -2/\tau + D_0 \gamma_0 / (\varepsilon s_0)$.

## Main declarations

- `Papers.arxiv_2506_11390.bgEx`, `bgEy`, `bgHz`, `bgCurrent`, `bgCurrentReal`: background
  plasmon field profiles and real oscillatory sheet current $2\cos(\xi_0 x - \omega_0 t)$.
- `Papers.arxiv_2506_11390.SatisfiesDispersion`, `SatisfiesDrudeModalRelation`,
  `SatisfiesDrudeQuartic`: bulk dispersion equation, modal Drude relation, and quartic dispersion
  equation for $s_0$.
- `Papers.arxiv_2506_11390.undampedOmega0`, `undampedGamma0`, `undamped_root_classification`,
  `undampedOmega0_benchmark_bounds`: explicit undamped ($\tau = \infty$) plasmon frequency and
  decay rate, complete classification of roots (including $\mathrm{Re}\,\gamma_0 < 0$ exclusion of
  nonzero real roots and exact real/complex PDE verification), and the benchmark enclosure
  $1.1376 < \omega_0 < 1.1377$ for $\mu = \varepsilon = 1$, $D_0 = 0.675$, $\xi_0 = 4$.
- `Papers.arxiv_2506_11390.exists_asymptotic_background_plasmon_root`: large-wavenumber existence
  of a localized surface plasmon root with $\mathrm{Re}\,\gamma_0 > 0$, $\mathrm{Im}\,s_0 > 0$, and
  $O(\xi_0^{-1/2})$ asymptotic approximation $s_0 = i\sqrt{\xi_0 D_0/(2\varepsilon)} + \frac{1}
  {2\tau} + O(\xi_0^{-1/2})$ proved by Banach contraction.

## Source correspondence

- Background mode ansatz, dispersion relation, and Drude quartic: `\label{Ex0 defi}`,
  `\label{s0 equa}` (Section 2.2, Equations (2.9)–(2.14)).
- Large-$\xi_0$ asymptotic expansion: `\label{s0 approx}` (Section 2.2, Equation (2.15)).
- Benchmark simulation frequency: Section 4.4, p. 18, ll. 1007–1009 ($\xi_0 = 4$, $D_0 = 0.675$).

## Formalization Notes

None in Section 2.2.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_11390

/-- Horizontal electric field component $E_{x0}(x, y, t) =
\frac{\gamma_0}{\varepsilon s_0} e^{i\xi_0 x} e^{-\gamma_0 |y|} e^{-s_0 t}$ of the
constant-Drude-weight background plasmon mode. -/
def bgEx (ε ξ₀ : ℝ) (s₀ γ₀ : ℂ) (x y t : ℝ) : ℂ :=
  (γ₀ / ((ε : ℂ) * s₀)) * Complex.exp (Complex.I * ξ₀ * x) *
    Complex.exp (-γ₀ * |y|) * Complex.exp (-s₀ * t)

theorem bgEx_def (ε ξ₀ : ℝ) (s₀ γ₀ : ℂ) (x y t : ℝ) :
    bgEx ε ξ₀ s₀ γ₀ x y t =
      (γ₀ / ((ε : ℂ) * s₀)) * Complex.exp (Complex.I * ξ₀ * x) *
        Complex.exp (-γ₀ * |y|) * Complex.exp (-s₀ * t) := rfl

/-- Vertical electric field component $E_{y0}(x, y, t) =
\frac{i \xi_0}{\varepsilon s_0} \mathrm{sgn}(y) e^{i\xi_0 x} e^{-\gamma_0 |y|} e^{-s_0 t}$ of
the constant-Drude-weight background plasmon mode. -/
def bgEy (ε ξ₀ : ℝ) (s₀ γ₀ : ℂ) (x y t : ℝ) : ℂ :=
  (Complex.I * ξ₀ / ((ε : ℂ) * s₀)) * (realSgn y : ℂ) * Complex.exp (Complex.I * ξ₀ * x) *
    Complex.exp (-γ₀ * |y|) * Complex.exp (-s₀ * t)

theorem bgEy_def (ε ξ₀ : ℝ) (s₀ γ₀ : ℂ) (x y t : ℝ) :
    bgEy ε ξ₀ s₀ γ₀ x y t =
      (Complex.I * ξ₀ / ((ε : ℂ) * s₀)) * (realSgn y : ℂ) * Complex.exp (Complex.I * ξ₀ * x) *
        Complex.exp (-γ₀ * |y|) * Complex.exp (-s₀ * t) := rfl

/-- Transverse magnetic field component $H_{z0}(x, y, t) =
\mathrm{sgn}(y) e^{i\xi_0 x} e^{-\gamma_0 |y|} e^{-s_0 t}$ of the constant-Drude-weight
background plasmon mode. -/
def bgHz (ξ₀ : ℝ) (s₀ γ₀ : ℂ) (x y t : ℝ) : ℂ :=
  (realSgn y : ℂ) * Complex.exp (Complex.I * ξ₀ * x) *
    Complex.exp (-γ₀ * |y|) * Complex.exp (-s₀ * t)

theorem bgHz_def (ξ₀ : ℝ) (s₀ γ₀ : ℂ) (x y t : ℝ) :
    bgHz ξ₀ s₀ γ₀ x y t =
      (realSgn y : ℂ) * Complex.exp (Complex.I * ξ₀ * x) *
        Complex.exp (-γ₀ * |y|) * Complex.exp (-s₀ * t) := rfl

/-- Graphene surface current density $j_0(x, t) = 2 e^{i\xi_0 x} e^{-s_0 t}$ of the
constant-Drude-weight background plasmon mode. -/
def bgCurrent (ξ₀ : ℝ) (s₀ : ℂ) (x t : ℝ) : ℂ :=
  2 * Complex.exp (Complex.I * ξ₀ * x) * Complex.exp (-s₀ * t)

theorem bgCurrent_def (ξ₀ : ℝ) (s₀ : ℂ) (x t : ℝ) :
    bgCurrent ξ₀ s₀ x t = 2 * Complex.exp (Complex.I * ξ₀ * x) * Complex.exp (-s₀ * t) := rfl

/-- Real-valued oscillatory background current density $2 \cos(\xi_0 x - \omega_0 t)$ used in the
numerical convergence study when $s_0 = i\omega_0$. -/
def bgCurrentReal (ξ₀ ω₀ x t : ℝ) : ℝ :=
  2 * Real.cos (ξ₀ * x - ω₀ * t)

theorem bgCurrentReal_def (ξ₀ ω₀ x t : ℝ) :
    bgCurrentReal ξ₀ ω₀ x t = 2 * Real.cos (ξ₀ * x - ω₀ * t) := rfl

@[simp, grind =]
theorem bgCurrent_re_of_pure_imag (ξ₀ ω₀ x t : ℝ) :
    (bgCurrent ξ₀ (Complex.I * ω₀) x t).re = bgCurrentReal ξ₀ ω₀ x t := by
  rw [bgCurrent, bgCurrentReal, mul_assoc (2 : ℂ), ← Complex.exp_add]
  have heq : Complex.I * (ξ₀ : ℂ) * (x : ℂ) + -(Complex.I * (ω₀ : ℂ)) * (t : ℂ) =
      ((ξ₀ * x - ω₀ * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

/-- Bulk TM dispersion relation $\gamma_0^2 = \mu \varepsilon s_0^2 + \xi_0^2$. -/
def SatisfiesDispersion (μ ε ξ₀ : ℝ) (s₀ γ₀ : ℂ) : Prop :=
  γ₀ ^ 2 = (μ * ε : ℂ) * s₀ ^ 2 + (ξ₀ : ℂ) ^ 2

theorem satisfiesDispersion_def (μ ε ξ₀ : ℝ) (s₀ γ₀ : ℂ) :
    SatisfiesDispersion μ ε ξ₀ s₀ γ₀ ↔ γ₀ ^ 2 = (μ * ε : ℂ) * s₀ ^ 2 + (ξ₀ : ℂ) ^ 2 := Iff.rfl

/-- Modal Drude boundary relation $-2 s_0 = -\frac{2}{\tau} + \frac{D_0 \gamma_0}{\varepsilon s_0}$
connecting the vertical decay exponent $\gamma_0$ and temporal exponent $s_0$. -/
def SatisfiesDrudeModalRelation (ε : ℝ) (τ : ℝ≥0∞) (D₀ : ℝ) (s₀ γ₀ : ℂ) : Prop :=
  -2 * s₀ = -2 * (dampingRate τ : ℂ) + (D₀ : ℂ) * γ₀ / ((ε : ℂ) * s₀)

theorem satisfiesDrudeModalRelation_def (ε : ℝ) (τ : ℝ≥0∞) (D₀ : ℝ) (s₀ γ₀ : ℂ) :
    SatisfiesDrudeModalRelation ε τ D₀ s₀ γ₀ ↔
      -2 * s₀ = -2 * (dampingRate τ : ℂ) + (D₀ : ℂ) * γ₀ / ((ε : ℂ) * s₀) := Iff.rfl

/-- Quartic dispersion equation for the background temporal exponent $s_0$:
$$s_0^4 - \frac{2}{\tau} s_0^3 + \left(\frac{1}{\tau^2} - \frac{\eta^2 D_0^2}{4}\right) s_0^2 -
\frac{D_0^2 \xi_0^2}{4\varepsilon^2} = 0.$$ -/
def SatisfiesDrudeQuartic (μ ε : ℝ) (τ : ℝ≥0∞) (D₀ ξ₀ : ℝ) (s₀ : ℂ) : Prop :=
  s₀ ^ 4 - (2 * dampingRate τ : ℂ) * s₀ ^ 3 +
      ((dampingRate τ ^ 2 - waveImpedance μ ε ^ 2 * D₀ ^ 2 / 4 : ℝ) : ℂ) * s₀ ^ 2 -
      ((D₀ ^ 2 * ξ₀ ^ 2 / (4 * ε ^ 2) : ℝ) : ℂ) = 0

theorem satisfiesDrudeQuartic_def (μ ε : ℝ) (τ : ℝ≥0∞) (D₀ ξ₀ : ℝ) (s₀ : ℂ) :
    SatisfiesDrudeQuartic μ ε τ D₀ ξ₀ s₀ ↔
      s₀ ^ 4 - (2 * dampingRate τ : ℂ) * s₀ ^ 3 +
          ((dampingRate τ ^ 2 - waveImpedance μ ε ^ 2 * D₀ ^ 2 / 4 : ℝ) : ℂ) * s₀ ^ 2 -
          ((D₀ ^ 2 * ξ₀ ^ 2 / (4 * ε ^ 2) : ℝ) : ℂ) = 0 := Iff.rfl

/-- Undamped surface plasmon angular frequency $\omega_0 > 0$ associated with $\tau = \infty$
and constant Drude weight $D_0 > 0$. -/
def undampedOmega0 (μ ε D₀ ξ₀ : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt ((μ / ε) ^ 2 * D₀ ^ 4 / 16 + D₀ ^ 2 * ξ₀ ^ 2 / ε ^ 2) -
    (μ / ε) * D₀ ^ 2 / 4) / 2)

theorem undampedOmega0_def (μ ε D₀ ξ₀ : ℝ) :
    undampedOmega0 μ ε D₀ ξ₀ =
      Real.sqrt ((Real.sqrt ((μ / ε) ^ 2 * D₀ ^ 4 / 16 + D₀ ^ 2 * ξ₀ ^ 2 / ε ^ 2) -
        (μ / ε) * D₀ ^ 2 / 4) / 2) := rfl

/-- Undamped vertical decay rate $\gamma_0 = \frac{2 \varepsilon \omega_0^2}{D_0} > 0$. -/
def undampedGamma0 (μ ε D₀ ξ₀ : ℝ) : ℝ :=
  2 * ε * undampedOmega0 μ ε D₀ ξ₀ ^ 2 / D₀

theorem undampedGamma0_def (μ ε D₀ ξ₀ : ℝ) :
    undampedGamma0 μ ε D₀ ξ₀ = 2 * ε * undampedOmega0 μ ε D₀ ξ₀ ^ 2 / D₀ := rfl

/-- Eliminating $\gamma_0$ between `SatisfiesDispersion` and `SatisfiesDrudeModalRelation` yields
`SatisfiesDrudeQuartic` whenever $\mu > 0$, $\varepsilon > 0$, $D_0 \ne 0$, and $s_0 \ne 0$. -/
theorem satisfiesDrudeQuartic_of_dispersion_modal {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    {τ : ℝ≥0∞} {D₀ ξ₀ : ℝ} (_hD₀ : D₀ ≠ 0) {s₀ γ₀ : ℂ} (hs₀ : s₀ ≠ 0)
    (hDisp : SatisfiesDispersion μ ε ξ₀ s₀ γ₀)
    (hModal : SatisfiesDrudeModalRelation ε τ D₀ s₀ γ₀) :
    SatisfiesDrudeQuartic μ ε τ D₀ ξ₀ s₀ := by
  rw [satisfiesDrudeQuartic_def]
  rw [satisfiesDispersion_def] at hDisp
  rw [satisfiesDrudeModalRelation_def] at hModal
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hGamma : (D₀ : ℂ) * γ₀ = 2 * (ε : ℂ) * s₀ * ((dampingRate τ : ℂ) - s₀) := by
    field_simp [hεC, hs₀] at hModal
    linear_combination -hModal
  have hSq := congrArg (· ^ 2) hGamma
  rw [mul_pow, hDisp] at hSq
  have hZ : ((waveImpedance μ ε : ℝ) : ℂ) ^ 2 = (μ : ℂ) / (ε : ℂ) := by
    have hz : ((waveImpedance μ ε ^ 2 : ℝ) : ℂ) = ((μ / ε : ℝ) : ℂ) :=
      congrArg Complex.ofReal (waveImpedance_sq hμ hε.le)
    simpa using hz
  push_cast
  rw [hZ]
  field_simp [hεC]
  linear_combination -hSq

private lemma hasDerivAt_cexp_linear_c (a : ℂ) (c : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (a * (s : ℂ))) (a * Complex.exp (a * (c : ℂ))) c := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * (s : ℂ)) a c := by
    simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul a
  simpa [mul_comm] using hlin.cexp

private lemma hasDerivAt_cexp_neg_mul_abs (γ₀ : ℂ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun y' : ℝ ↦ Complex.exp (-γ₀ * ((_root_.abs y' : ℝ) : ℂ)))
      (-γ₀ * ((realSgn y : ℝ) : ℂ) * Complex.exp (-γ₀ * ((_root_.abs y : ℝ) : ℂ))) y := by
  have hAbs : HasDerivAt (fun y' : ℝ ↦ ((_root_.abs y' : ℝ) : ℂ)) ((realSgn y : ℝ) : ℂ) y :=
    (hasDerivAt_abs_of_ne_zero hy).ofReal_comp
  have hIn : HasDerivAt (fun y' : ℝ ↦ -γ₀ * ((_root_.abs y' : ℝ) : ℂ))
      (-γ₀ * ((realSgn y : ℝ) : ℂ)) y :=
    hAbs.const_mul (-γ₀)
  refine hIn.cexp.congr_deriv ?_
  ring

/-- Whenever $\varepsilon \ne 0$, $s_0 \ne 0$, and $(\xi_0, s_0, \gamma_0)$ satisfy both
`SatisfiesDispersion` and `SatisfiesDrudeModalRelation`, the background mode
`(bgEx, bgEy, bgHz, bgCurrent)` satisfies `SatisfiesGrapheneSheetSystemComplex`. -/
theorem bgField_satisfiesGrapheneSheetSystemComplex {μ ε : ℝ} (hε : ε ≠ 0)
    (τ : ℝ≥0∞) {D₀ ξ₀ : ℝ} {s₀ γ₀ : ℂ} (hs₀ : s₀ ≠ 0)
    (hDisp : SatisfiesDispersion μ ε ξ₀ s₀ γ₀)
    (hModal : SatisfiesDrudeModalRelation ε τ D₀ s₀ γ₀) :
    SatisfiesGrapheneSheetSystemComplex μ ε τ (fun _ _ ↦ D₀)
      (bgEx ε ξ₀ s₀ γ₀) (bgEy ε ξ₀ s₀ γ₀) (bgHz ξ₀ s₀ γ₀) (bgCurrent ξ₀ s₀) := by
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y t hy
    have hSgnDeriv : HasDerivAt (fun y' : ℝ ↦ (realSgn y' : ℂ)) (0 : ℂ) y := by
      simpa using (hasDerivAt_realSgn_of_ne_zero hy).ofReal_comp
    have hdEx_t : HasDerivAt (fun t' ↦ bgEx ε ξ₀ s₀ γ₀ x y t')
        (-s₀ * bgEx ε ξ₀ s₀ γ₀ x y t) t := by
      have h1 := (hasDerivAt_cexp_linear_c (-s₀) t).const_mul
        ((γ₀ / ((ε : ℂ) * s₀)) * Complex.exp (Complex.I * ξ₀ * x) * Complex.exp (-γ₀ * |y|))
      refine h1.congr_deriv ?_
      dsimp [bgEx]; ring
    have hdEy_t : HasDerivAt (fun t' ↦ bgEy ε ξ₀ s₀ γ₀ x y t')
        (-s₀ * bgEy ε ξ₀ s₀ γ₀ x y t) t := by
      have h1 := (hasDerivAt_cexp_linear_c (-s₀) t).const_mul
        ((Complex.I * ξ₀ / ((ε : ℂ) * s₀)) * (realSgn y : ℂ) *
          Complex.exp (Complex.I * ξ₀ * x) * Complex.exp (-γ₀ * |y|))
      refine h1.congr_deriv ?_
      dsimp [bgEy]; ring
    have hdHz_t : HasDerivAt (fun t' ↦ bgHz ξ₀ s₀ γ₀ x y t')
        (-s₀ * bgHz ξ₀ s₀ γ₀ x y t) t := by
      have h1 := (hasDerivAt_cexp_linear_c (-s₀) t).const_mul
        ((realSgn y : ℂ) * Complex.exp (Complex.I * ξ₀ * x) * Complex.exp (-γ₀ * |y|))
      refine h1.congr_deriv ?_
      dsimp [bgHz]; ring
    have hdEx_y : HasDerivAt (fun y' ↦ bgEx ε ξ₀ s₀ γ₀ x y' t)
        (-γ₀ * (realSgn y : ℂ) * bgEx ε ξ₀ s₀ γ₀ x y t) y := by
      have h1 := ((hasDerivAt_cexp_neg_mul_abs γ₀ hy).const_mul
        ((γ₀ / ((ε : ℂ) * s₀)) * Complex.exp (Complex.I * ξ₀ * x))).mul_const
        (Complex.exp (-s₀ * t))
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y' ↦ rfl)
        |>.congr_deriv ?_
      dsimp [bgEx]; ring
    have hdEy_x : HasDerivAt (fun x' ↦ bgEy ε ξ₀ s₀ γ₀ x' y t)
        (Complex.I * (ξ₀ : ℂ) * bgEy ε ξ₀ s₀ γ₀ x y t) x := by
      have h1 := ((hasDerivAt_cexp_linear_c (Complex.I * (ξ₀ : ℂ)) x).const_mul
        ((Complex.I * ξ₀ / ((ε : ℂ) * s₀)) * (realSgn y : ℂ))).mul_const
        (Complex.exp (-γ₀ * |y|) * Complex.exp (-s₀ * t))
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ by dsimp [bgEy]; ring)
        |>.congr_deriv ?_
      dsimp [bgEy]; ring
    have hdHz_y : HasDerivAt (fun y' ↦ bgHz ξ₀ s₀ γ₀ x y' t)
        (-γ₀ * (realSgn y : ℂ) * bgHz ξ₀ s₀ γ₀ x y t) y := by
      have h2 := hSgnDeriv.mul (hasDerivAt_cexp_neg_mul_abs γ₀ hy)
      have h1 := (h2.const_mul (Complex.exp (Complex.I * ξ₀ * x))).mul_const
        (Complex.exp (-s₀ * t))
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y' ↦ by dsimp [bgHz]; ring)
        |>.congr_deriv ?_
      dsimp [bgHz]; ring
    have hdHz_x : HasDerivAt (fun x' ↦ bgHz ξ₀ s₀ γ₀ x' y t)
        (Complex.I * (ξ₀ : ℂ) * bgHz ξ₀ s₀ γ₀ x y t) x := by
      have h1 := ((hasDerivAt_cexp_linear_c (Complex.I * (ξ₀ : ℂ)) x).const_mul
        (realSgn y : ℂ)).mul_const (Complex.exp (-γ₀ * |y|) * Complex.exp (-s₀ * t))
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ by dsimp [bgHz]; ring)
        |>.congr_deriv ?_
      dsimp [bgHz]; ring
    have hSgnSq : ((realSgn y : ℂ) ^ 2) = 1 := by exact_mod_cast realSgn_sq_of_ne_zero hy
    refine ⟨?_, ?_, ?_⟩
    · rw [hdHz_t.deriv, hdEx_y.deriv, hdEy_x.deriv]
      dsimp [bgEx, bgEy, bgHz]
      have hDisp' : γ₀ ^ 2 = (μ : ℂ) * (ε : ℂ) * s₀ ^ 2 + (ξ₀ : ℂ) ^ 2 := by
        rw [satisfiesDispersion_def] at hDisp
        simpa [Complex.ofReal_mul] using hDisp
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc
        (μ : ℂ) * (-s₀ * ((realSgn y : ℂ) * Complex.exp (Complex.I * ↑ξ₀ * ↑x) *
            Complex.exp (-γ₀ * ↑|y|) * Complex.exp (-s₀ * ↑t)))
          = (realSgn y : ℂ) * Complex.exp (Complex.I * ↑ξ₀ * ↑x) *
              Complex.exp (-γ₀ * ↑|y|) * Complex.exp (-s₀ * ↑t) *
              (-((μ : ℂ) * (ε : ℂ) * s₀ ^ 2) / ((ε : ℂ) * s₀)) := by
            field_simp [hεC, hs₀]
        _ = (realSgn y : ℂ) * Complex.exp (Complex.I * ↑ξ₀ * ↑x) *
              Complex.exp (-γ₀ * ↑|y|) * Complex.exp (-s₀ * ↑t) *
              ((-(γ₀ ^ 2) + (ξ₀ : ℂ) ^ 2) / ((ε : ℂ) * s₀)) := by
            rw [hDisp']; ring
        _ = -γ₀ * ↑(realSgn y) * ((γ₀ / (↑ε * s₀)) * Complex.exp (Complex.I * ↑ξ₀ * ↑x) *
              Complex.exp (-γ₀ * ↑|y|) * Complex.exp (-s₀ * ↑t)) -
            Complex.I * ↑ξ₀ * ((Complex.I * ↑ξ₀ / (↑ε * s₀)) * ↑(realSgn y) *
              Complex.exp (Complex.I * ↑ξ₀ * ↑x) * Complex.exp (-γ₀ * ↑|y|) *
              Complex.exp (-s₀ * ↑t)) := by
            field_simp [hεC, hs₀]
            rw [hI2]
            ring
    · rw [hdEx_t.deriv, hdHz_y.deriv]
      dsimp [bgEx, bgHz]
      calc
        (ε : ℂ) * (-s₀ * ((γ₀ / ((ε : ℂ) * s₀)) * Complex.exp (Complex.I * ↑ξ₀ * ↑x) *
            Complex.exp (-γ₀ * ↑|y|) * Complex.exp (-s₀ * ↑t)))
          = -γ₀ * Complex.exp (Complex.I * ↑ξ₀ * ↑x) *
              Complex.exp (-γ₀ * ↑|y|) * Complex.exp (-s₀ * ↑t) := by
            field_simp [hεC, hs₀]
        _ = -γ₀ * (realSgn y : ℂ) * ((realSgn y : ℂ) * Complex.exp (Complex.I * ↑ξ₀ * ↑x) *
              Complex.exp (-γ₀ * ↑|y|) * Complex.exp (-s₀ * ↑t)) := by
            calc
              -γ₀ * Complex.exp (Complex.I * ↑ξ₀ * ↑x) *
                  Complex.exp (-γ₀ * ↑|y|) * Complex.exp (-s₀ * ↑t)
                = -γ₀ * ((realSgn y : ℂ) ^ 2) * Complex.exp (Complex.I * ↑ξ₀ * ↑x) *
                    Complex.exp (-γ₀ * ↑|y|) * Complex.exp (-s₀ * ↑t) := by rw [hSgnSq, mul_one]
              _ = _ := by ring
    · rw [hdEy_t.deriv, hdHz_x.deriv]
      dsimp [bgEy, bgHz]
      field_simp [hεC, hs₀]
  · intro x t
    let H0 : ℂ := Complex.exp (Complex.I * ξ₀ * x) * Complex.exp (-s₀ * t)
    have hExpCont : Continuous (fun y : ℝ ↦
        Complex.exp (Complex.I * ξ₀ * x) * Complex.exp (-γ₀ * |y|) * Complex.exp (-s₀ * t)) := by
      fun_prop
    have hExpTend : Tendsto (fun y : ℝ ↦
        Complex.exp (Complex.I * ξ₀ * x) * Complex.exp (-γ₀ * |y|) * Complex.exp (-s₀ * t))
        (𝓝 0) (𝓝 H0) := by
      have h0 := hExpCont.continuousAt (x := (0 : ℝ)) |>.tendsto
      have hval : Complex.exp (Complex.I * ξ₀ * x) * Complex.exp (-γ₀ * |(0 : ℝ)|) *
          Complex.exp (-s₀ * t) = H0 := by
        simp [H0]
      rwa [hval] at h0
    refine ⟨H0, -H0, ?_, ?_, ?_⟩
    · refine (hExpTend.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      simp [bgHz, realSgn_of_pos hy]
    · refine ((hExpTend.neg).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
      simp [bgHz, realSgn_of_neg hy]
    · dsimp [bgCurrent, H0]; ring
  · intro x t
    have hCont : Continuous (fun y : ℝ ↦ bgEx ε ξ₀ s₀ γ₀ x y t) := by unfold bgEx; fun_prop
    have h0 := hCont.continuousAt (x := (0 : ℝ)) |>.tendsto
    exact ⟨h0.mono_left nhdsWithin_le_nhds, h0.mono_left nhdsWithin_le_nhds⟩
  · intro x t
    have hdJ : HasDerivAt (fun t' ↦ bgCurrent ξ₀ s₀ x t') (-s₀ * bgCurrent ξ₀ s₀ x t) t := by
      have h1 := (hasDerivAt_cexp_linear_c (-s₀) t).const_mul
        (2 * Complex.exp (Complex.I * ξ₀ * x))
      refine h1.congr_deriv ?_
      dsimp [bgCurrent]; ring
    rw [hdJ.deriv]
    dsimp [bgCurrent, bgEx]
    have hMod' : -2 * s₀ = -2 * (dampingRate τ : ℂ) + (D₀ : ℂ) * γ₀ / ((ε : ℂ) * s₀) := hModal
    have h0 : Complex.exp (-γ₀ * |(0 : ℝ)|) = 1 := by simp
    rw [h0]
    linear_combination (Complex.exp (Complex.I * ξ₀ * x) * Complex.exp (-s₀ * t)) * hMod'

/-- Strictly positive undamped frequency $\omega_0 > 0$ when $\mu, \varepsilon, D_0 > 0$ and
$\xi_0 \ne 0$. -/
theorem undampedOmega0_pos {μ ε D₀ ξ₀ : ℝ}
    (_hμ : 0 < μ) (hε : 0 < ε) (hD₀ : 0 < D₀) (hξ₀ : ξ₀ ≠ 0) :
    0 < undampedOmega0 μ ε D₀ ξ₀ := by
  rw [undampedOmega0]
  refine Real.sqrt_pos.mpr (half_pos (sub_pos.mpr (Real.lt_sqrt_of_sq_lt ?_)))
  have hextra : 0 < D₀ ^ 2 * ξ₀ ^ 2 / ε ^ 2 := by positivity
  linarith [show ((μ / ε) * D₀ ^ 2 / 4) ^ 2 = (μ / ε) ^ 2 * D₀ ^ 4 / 16 by ring]

/-- Strictly positive undamped decay exponent $\gamma_0 > 0$ when $\mu, \varepsilon, D_0 > 0$ and
$\xi_0 \ne 0$. -/
theorem undampedGamma0_pos {μ ε D₀ ξ₀ : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hD₀ : 0 < D₀) (hξ₀ : ξ₀ ≠ 0) :
    0 < undampedGamma0 μ ε D₀ ξ₀ := by
  rw [undampedGamma0]
  have hω := undampedOmega0_pos hμ hε hD₀ hξ₀
  positivity

/-- Identity for $\omega_0^2$: $(2 \omega_0^2 + \frac{\mu D_0^2}{4\varepsilon})^2 =
\frac{\mu^2 D_0^4}{16\varepsilon^2} + \frac{D_0^2 \xi_0^2}{\varepsilon^2}$. -/
theorem undampedOmega0_sq_eq {μ ε D₀ ξ₀ : ℝ}
    (_hμ : 0 < μ) (_hε : 0 < ε) :
    (2 * undampedOmega0 μ ε D₀ ξ₀ ^ 2 + (μ / ε) * D₀ ^ 2 / 4) ^ 2 =
      (μ / ε) ^ 2 * D₀ ^ 4 / 16 + D₀ ^ 2 * ξ₀ ^ 2 / ε ^ 2 := by
  rw [undampedOmega0]
  have hle : (μ / ε) * D₀ ^ 2 / 4 ≤
      Real.sqrt ((μ / ε) ^ 2 * D₀ ^ 4 / 16 + D₀ ^ 2 * ξ₀ ^ 2 / ε ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hnonneg : 0 ≤ D₀ ^ 2 * ξ₀ ^ 2 / ε ^ 2 := by positivity
    linarith [show ((μ / ε) * D₀ ^ 2 / 4) ^ 2 = (μ / ε) ^ 2 * D₀ ^ 4 / 16 by ring]
  have hsq : Real.sqrt ((Real.sqrt ((μ / ε) ^ 2 * D₀ ^ 4 / 16 + D₀ ^ 2 * ξ₀ ^ 2 / ε ^ 2) -
      (μ / ε) * D₀ ^ 2 / 4) / 2) ^ 2 =
      (Real.sqrt ((μ / ε) ^ 2 * D₀ ^ 4 / 16 + D₀ ^ 2 * ξ₀ ^ 2 / ε ^ 2) -
        (μ / ε) * D₀ ^ 2 / 4) / 2 :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hle) (by norm_num))
  rw [hsq]
  have hcancel : 2 * ((Real.sqrt ((μ / ε) ^ 2 * D₀ ^ 4 / 16 + D₀ ^ 2 * ξ₀ ^ 2 / ε ^ 2) -
      (μ / ε) * D₀ ^ 2 / 4) / 2) + (μ / ε) * D₀ ^ 2 / 4 =
      Real.sqrt ((μ / ε) ^ 2 * D₀ ^ 4 / 16 + D₀ ^ 2 * ξ₀ ^ 2 / ε ^ 2) := by ring
  rw [hcancel, Real.sq_sqrt (by positivity)]

/-- Complete undamped ($\tau = \infty$) root classification for the background plasmon system:
1. The quadratic in $u = s_0^2$ has one strictly positive root $u_+ > 0$ and one strictly
   negative root $u_- = -\omega_0^2 < 0$.
2. Both purely imaginary frequencies $s_0 = \pm i \omega_0$ paired with $\gamma_0 > 0$ satisfy
   `SatisfiesDispersion`, `SatisfiesDrudeModalRelation`, `SatisfiesDrudeQuartic`,
   `SatisfiesGrapheneSheetSystemComplex`, and their real parts satisfy
   `SatisfiesGrapheneSheetSystemReal`.
3. Every nonzero real root $s_0 \in \mathbb{R} \setminus \{0\}$ of the undamped Drude quartic
   forces $\mathrm{Re}\,\gamma_0 < 0$ in `SatisfiesDrudeModalRelation`, yielding exponential
   growth away from the graphene sheet rather than localization. -/
theorem undamped_root_classification {μ ε D₀ ξ₀ : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hD₀ : 0 < D₀) (hξ₀ : ξ₀ ≠ 0) :
    let ω₀ := undampedOmega0 μ ε D₀ ξ₀
    let γ₀ := undampedGamma0 μ ε D₀ ξ₀
    let uPlus := (Real.sqrt ((μ / ε) ^ 2 * D₀ ^ 4 / 16 + D₀ ^ 2 * ξ₀ ^ 2 / ε ^ 2) +
      (μ / ε) * D₀ ^ 2 / 4) / 2
    let uMinus := -(ω₀ ^ 2)
    (0 < ω₀ ∧ 0 < γ₀) ∧
      (0 < uPlus ∧ uMinus < 0 ∧
        (∀ u : ℝ, u ^ 2 - (waveImpedance μ ε ^ 2 * D₀ ^ 2 / 4) * u -
            D₀ ^ 2 * ξ₀ ^ 2 / (4 * ε ^ 2) = 0 ↔ u = uPlus ∨ u = uMinus)) ∧
      (∀ sign : ℝ, sign = 1 ∨ sign = -1 →
        let s₀ : ℂ := ((sign * ω₀ : ℝ) : ℂ) * Complex.I
        SatisfiesDispersion μ ε ξ₀ s₀ (γ₀ : ℂ) ∧
          SatisfiesDrudeModalRelation ε ⊤ D₀ s₀ (γ₀ : ℂ) ∧
          SatisfiesDrudeQuartic μ ε ⊤ D₀ ξ₀ s₀ ∧
          SatisfiesGrapheneSheetSystemComplex μ ε ⊤ (fun _ _ ↦ D₀)
            (bgEx ε ξ₀ s₀ γ₀) (bgEy ε ξ₀ s₀ γ₀) (bgHz ξ₀ s₀ γ₀) (bgCurrent ξ₀ s₀) ∧
          SatisfiesGrapheneSheetSystemReal μ ε ⊤ (fun _ _ ↦ D₀)
            (fun x y t ↦ (bgEx ε ξ₀ s₀ γ₀ x y t).re)
            (fun x y t ↦ (bgEy ε ξ₀ s₀ γ₀ x y t).re)
            (fun x y t ↦ (bgHz ξ₀ s₀ γ₀ x y t).re)
            (fun x t ↦ (bgCurrent ξ₀ s₀ x t).re)) ∧
      (∀ (s₀ : ℝ) (γ₀c : ℂ), s₀ ≠ 0 →
        SatisfiesDrudeQuartic μ ε ⊤ D₀ ξ₀ (s₀ : ℂ) →
        SatisfiesDrudeModalRelation ε ⊤ D₀ (s₀ : ℂ) γ₀c →
        γ₀c.re < 0) := by
  dsimp only
  set ω₀ := undampedOmega0 μ ε D₀ ξ₀
  set γ₀ := undampedGamma0 μ ε D₀ ξ₀
  set Δ := (μ / ε) ^ 2 * D₀ ^ 4 / 16 + D₀ ^ 2 * ξ₀ ^ 2 / ε ^ 2
  set uPlus := (Real.sqrt Δ + (μ / ε) * D₀ ^ 2 / 4) / 2
  set uMinus := -(ω₀ ^ 2)
  have hω₀ : 0 < ω₀ := undampedOmega0_pos hμ hε hD₀ hξ₀
  have hγ₀ : 0 < γ₀ := undampedGamma0_pos hμ hε hD₀ hξ₀
  have hΔ : 0 < Δ := by positivity
  have huPlus_pos : 0 < uPlus := by
    have : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg _
    have : 0 < (μ / ε) * D₀ ^ 2 / 4 := by positivity
    dsimp [uPlus]; linarith
  have huMinus_neg : uMinus < 0 := by
    dsimp [uMinus]
    exact neg_lt_zero.mpr (sq_pos_of_pos hω₀)
  have hω_sq := undampedOmega0_sq_eq hμ hε (D₀ := D₀) (ξ₀ := ξ₀)
  have hSqrt : 2 * ω₀ ^ 2 + (μ / ε) * D₀ ^ 2 / 4 = Real.sqrt Δ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ω₀ ^ 2 + (μ / ε) * D₀ ^ 2 / 4), hω_sq]
  have hSum : uPlus + uMinus = (μ / ε) * D₀ ^ 2 / 4 := by
    dsimp [uPlus, uMinus]; linarith
  have hProd : uPlus * uMinus = -(D₀ ^ 2 * ξ₀ ^ 2 / (4 * ε ^ 2)) := by
    have h2 : uPlus = ω₀ ^ 2 + (μ / ε) * D₀ ^ 2 / 4 := by dsimp [uPlus]; linarith
    rw [h2]
    dsimp [uMinus]
    have hΔ' : (2 * ω₀ ^ 2 + (μ / ε) * D₀ ^ 2 / 4) ^ 2 = Δ := hω_sq
    dsimp [Δ] at hΔ'
    have h4 : 4 * (ω₀ ^ 2 + μ / ε * D₀ ^ 2 / 4) * -(ω₀ ^ 2) =
        -((2 * ω₀ ^ 2 + μ / ε * D₀ ^ 2 / 4) ^ 2 - (μ / ε) ^ 2 * D₀ ^ 4 / 16) := by ring
    have hsub : 4 * (ω₀ ^ 2 + μ / ε * D₀ ^ 2 / 4) * -(ω₀ ^ 2) =
        -(D₀ ^ 2 * ξ₀ ^ 2 / ε ^ 2) := by
      rw [h4, hΔ']; ring
    have hdiv : (ω₀ ^ 2 + μ / ε * D₀ ^ 2 / 4) * -(ω₀ ^ 2) =
        (4 * (ω₀ ^ 2 + μ / ε * D₀ ^ 2 / 4) * -(ω₀ ^ 2)) / 4 := by ring
    rw [hdiv, hsub]
    ring
  have hQuad : ∀ u : ℝ, u ^ 2 - (waveImpedance μ ε ^ 2 * D₀ ^ 2 / 4) * u -
      D₀ ^ 2 * ξ₀ ^ 2 / (4 * ε ^ 2) = 0 ↔ u = uPlus ∨ u = uMinus := by
    intro u
    rw [waveImpedance_sq hμ hε.le]
    have hfac : u ^ 2 - ((μ / ε) * D₀ ^ 2 / 4) * u - D₀ ^ 2 * ξ₀ ^ 2 / (4 * ε ^ 2) =
        (u - uPlus) * (u - uMinus) := by
      calc
        u ^ 2 - ((μ / ε) * D₀ ^ 2 / 4) * u - D₀ ^ 2 * ξ₀ ^ 2 / (4 * ε ^ 2)
          = u ^ 2 - (uPlus + uMinus) * u + uPlus * uMinus := by rw [hSum, hProd]; ring
        _ = (u - uPlus) * (u - uMinus) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  refine ⟨⟨hω₀, hγ₀⟩, ⟨huPlus_pos, huMinus_neg, hQuad⟩, ?_, ?_⟩
  · intro sign hsign
    let s₀ : ℂ := ((sign * ω₀ : ℝ) : ℂ) * Complex.I
    have hsign2 : sign ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
    have hs₀_ne : s₀ ≠ 0 := by
      dsimp [s₀]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero ?_ hω₀.ne')) Complex.I_ne_zero
      rcases hsign with rfl | rfl <;> norm_num
    have hs₀_sq : s₀ ^ 2 = -((ω₀ ^ 2 : ℝ) : ℂ) := by
      dsimp [s₀]
      calc
        (((sign * ω₀ : ℝ) : ℂ) * Complex.I) ^ 2
          = ((sign ^ 2 * ω₀ ^ 2 : ℝ) : ℂ) * Complex.I ^ 2 := by push_cast; ring
        _ = -((ω₀ ^ 2 : ℝ) : ℂ) := by rw [hsign2, Complex.I_sq]; push_cast; ring
    have hRoot : (-(ω₀ ^ 2)) ^ 2 - (μ / ε * D₀ ^ 2 / 4) * (-(ω₀ ^ 2)) -
        D₀ ^ 2 * ξ₀ ^ 2 / (4 * ε ^ 2) = 0 := by
      have h := (hQuad uMinus).mpr (Or.inr rfl)
      rwa [waveImpedance_sq hμ hε.le] at h
    have hDispR : γ₀ ^ 2 = -(μ * ε * ω₀ ^ 2) + ξ₀ ^ 2 := by
      have hR' : 4 * ε ^ 2 * ω₀ ^ 4 + μ * ε * D₀ ^ 2 * ω₀ ^ 2 - D₀ ^ 2 * ξ₀ ^ 2 = 0 := by
        field_simp [hε.ne'] at hRoot
        linarith
      have hγ₀_sq : γ₀ ^ 2 = 4 * ε ^ 2 * ω₀ ^ 4 / D₀ ^ 2 := by
        rw [show γ₀ = 2 * ε * ω₀ ^ 2 / D₀ from rfl]; ring
      rw [hγ₀_sq]
      field_simp [hD₀.ne']
      linarith only [hR']
    have hDisp : SatisfiesDispersion μ ε ξ₀ s₀ (γ₀ : ℂ) := by
      rw [satisfiesDispersion_def, hs₀_sq]
      exact_mod_cast (by linarith [hDispR] : γ₀ ^ 2 = μ * ε * (-ω₀ ^ 2) + ξ₀ ^ 2)
    have hModal : SatisfiesDrudeModalRelation ε ⊤ D₀ s₀ (γ₀ : ℂ) := by
      rw [satisfiesDrudeModalRelation_def, dampingRate_top]
      have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      have hD₀C : (D₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD₀.ne'
      have hγ₀_eq : (γ₀ : ℂ) = 2 * (ε : ℂ) * (ω₀ : ℂ) ^ 2 / (D₀ : ℂ) := by
        rw [show γ₀ = 2 * ε * ω₀ ^ 2 / D₀ from rfl]; push_cast; rfl
      rw [hγ₀_eq]
      field_simp [hεC, hD₀C, hs₀_ne]
      rw [hs₀_sq]
      simp
    have hQuart : SatisfiesDrudeQuartic μ ε ⊤ D₀ ξ₀ s₀ :=
      satisfiesDrudeQuartic_of_dispersion_modal hμ hε hD₀.ne' hs₀_ne hDisp hModal
    have hSysC := bgField_satisfiesGrapheneSheetSystemComplex hε.ne' ⊤ hs₀_ne hDisp hModal
    have hSysR : SatisfiesGrapheneSheetSystemReal μ ε ⊤ (fun _ _ ↦ D₀)
        (fun x y t ↦ (bgEx ε ξ₀ s₀ γ₀ x y t).re)
        (fun x y t ↦ (bgEy ε ξ₀ s₀ γ₀ x y t).re)
        (fun x y t ↦ (bgHz ξ₀ s₀ γ₀ x y t).re)
        (fun x t ↦ (bgCurrent ξ₀ s₀ x t).re) := by
      refine hSysC.re ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro x y t _; unfold bgHz; fun_prop
      · intro x y t hy
        unfold bgEx
        exact ((hasDerivAt_cexp_neg_mul_abs γ₀ hy).differentiableAt.const_mul
          ((γ₀ / ((ε : ℂ) * s₀)) * Complex.exp (Complex.I * ξ₀ * x))).mul_const _
      · intro x y t _; unfold bgEy; fun_prop
      · intro x y t _; unfold bgEx; fun_prop
      · intro x y t hy
        have hSgn : DifferentiableAt ℝ (fun y' : ℝ ↦ (realSgn y' : ℂ)) y :=
          (hasDerivAt_realSgn_of_ne_zero hy).ofReal_comp.differentiableAt
        unfold bgHz
        exact ((hSgn.mul_const (Complex.exp (Complex.I * ξ₀ * x))).mul
          (hasDerivAt_cexp_neg_mul_abs (γ₀ : ℂ) hy).differentiableAt).mul_const _
      · intro x y t _; unfold bgEy; fun_prop
      · intro x y t _; unfold bgHz; fun_prop
      · intro x t; unfold bgCurrent; fun_prop
    exact ⟨hDisp, hModal, hQuart, hSysC, hSysR⟩
  · intro s₀ γ₀c hs₀ _ hModal
    rw [satisfiesDrudeModalRelation_def, dampingRate_top] at hModal
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hD₀C : (D₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD₀.ne'
    have hs₀C : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₀
    have hEq : γ₀c = ((-2 * ε * s₀ ^ 2 / D₀ : ℝ) : ℂ) := by
      field_simp [hεC, hD₀C, hs₀C] at hModal
      push_cast
      field_simp [hD₀C]
      have hModal' : -(2 * (s₀ : ℂ) ^ 2 * (ε : ℂ)) = (D₀ : ℂ) * γ₀c := by
        simpa using hModal
      linear_combination -hModal'
    rw [hEq, Complex.ofReal_re]
    have hs2 : 0 < s₀ ^ 2 := sq_pos_of_ne_zero hs₀
    have hnum : -2 * ε * s₀ ^ 2 < 0 := by nlinarith
    exact div_neg_of_neg_of_pos hnum hD₀

/-- Benchmark frequency enclosure for the Section 4.4 simulation parameters $\mu = 1$,
$\varepsilon = 1$, $\tau = \infty$, $D_0 = 0.675$, $\xi_0 = 4$:
$1.1376 < \omega_0 < 1.1377$. -/
theorem undampedOmega0_benchmark_bounds :
    (1.1376 : ℝ) < undampedOmega0 1 1 (675 / 1000) 4 ∧
      undampedOmega0 1 1 (675 / 1000) 4 < (1.1377 : ℝ) := by
  have hsq := undampedOmega0_sq_eq (μ := (1 : ℝ)) (ε := 1) (D₀ := 675 / 1000) (ξ₀ := 4)
    zero_lt_one zero_lt_one
  set ω := undampedOmega0 1 1 (675 / 1000) 4
  have hω_nonneg : 0 ≤ ω := Real.sqrt_nonneg _
  constructor
  · by_contra hle
    push Not at hle
    have h1 : 2 * ω ^ 2 + (1 / 1) * (675 / 1000 : ℝ) ^ 2 / 4 ≤
        2 * (1.1376 : ℝ) ^ 2 + (1 / 1) * (675 / 1000 : ℝ) ^ 2 / 4 := by nlinarith
    have h2 : (2 * ω ^ 2 + (1 / 1) * (675 / 1000 : ℝ) ^ 2 / 4) ^ 2 ≤
        (2 * (1.1376 : ℝ) ^ 2 + (1 / 1) * (675 / 1000 : ℝ) ^ 2 / 4) ^ 2 := by
      nlinarith [show 0 ≤ 2 * ω ^ 2 + (1 / 1) * (675 / 1000 : ℝ) ^ 2 / 4 by positivity]
    rw [hsq] at h2
    norm_num at h2
  · by_contra hle
    push Not at hle
    have h1 : 2 * (1.1377 : ℝ) ^ 2 + (1 / 1) * (675 / 1000 : ℝ) ^ 2 / 4 ≤
        2 * ω ^ 2 + (1 / 1) * (675 / 1000 : ℝ) ^ 2 / 4 := by nlinarith
    have h2 : (2 * (1.1377 : ℝ) ^ 2 + (1 / 1) * (675 / 1000 : ℝ) ^ 2 / 4) ^ 2 ≤
        (2 * ω ^ 2 + (1 / 1) * (675 / 1000 : ℝ) ^ 2 / 4) ^ 2 := by nlinarith
    rw [hsq] at h2
    norm_num at h2

private noncomputable def asympDenom (Ω : ℝ) : ℂ :=
  4 * Complex.I * ((Ω : ℂ) ^ 3)

private noncomputable def asympN (Ω c₁ c₂ c₃ : ℝ) (w : ℂ) : ℂ :=
  -6 * (Ω : ℂ) ^ 2 * w ^ 2 + 4 * Complex.I * (Ω : ℂ) * w ^ 3 + w ^ 4 +
    2 * (c₁ : ℂ) * ((Ω : ℂ) ^ 2 - 2 * Complex.I * (Ω : ℂ) * w - w ^ 2) +
    (c₁ : ℂ) ^ 2 -
    (c₂ : ℂ) * (-(Ω : ℂ) ^ 2 + 2 * Complex.I * (Ω : ℂ) * ((c₃ : ℂ) + w) +
      ((c₃ : ℂ) + w) ^ 2)

private noncomputable def asympPhi (Ω c₁ c₂ c₃ : ℝ) (w : ℂ) : ℂ :=
  asympN Ω c₁ c₂ c₃ w / asympDenom Ω

private lemma asympDenom_ne_zero {Ω : ℝ} (hΩ : 0 < Ω) : asympDenom Ω ≠ 0 := by
  dsimp [asympDenom]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hΩ.ne'))

private lemma asympDenom_norm {Ω : ℝ} (hΩ : 0 < Ω) : ‖asympDenom Ω‖ = 4 * Ω ^ 3 := by
  dsimp [asympDenom]
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΩ]

private lemma asymp_norm_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]

private lemma asymp_alg {Ω : ℝ} (hΩ : 0 < Ω) (c₁ c₂ c₃ : ℝ) (w : ℂ) :
    ((Complex.I * (Ω : ℂ) + w) ^ 2 - (c₁ : ℂ)) ^ 2 - (Ω : ℂ) ^ 4 -
        (c₂ : ℂ) * (Complex.I * (Ω : ℂ) + (c₃ : ℂ) + w) ^ 2 =
      asympDenom Ω * (asympPhi Ω c₁ c₂ c₃ w - w) := by
  have hmul : asympDenom Ω * (asympPhi Ω c₁ c₂ c₃ w - w) =
      asympN Ω c₁ c₂ c₃ w - asympDenom Ω * w := by
    rw [asympPhi, mul_sub, mul_div_cancel₀ _ (asympDenom_ne_zero hΩ)]
  rw [hmul]
  dsimp [asympN, asympDenom]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h1 : (Complex.I * (Ω : ℂ) + w) ^ 2 =
      -(Ω : ℂ) ^ 2 + 2 * Complex.I * (Ω : ℂ) * w + w ^ 2 := by
    linear_combination (Ω : ℂ) ^ 2 * hI2
  have h2 : (Complex.I * (Ω : ℂ) + (c₃ : ℂ) + w) ^ 2 =
      -(Ω : ℂ) ^ 2 + 2 * Complex.I * (Ω : ℂ) * ((c₃ : ℂ) + w) + ((c₃ : ℂ) + w) ^ 2 := by
    linear_combination (Ω : ℂ) ^ 2 * hI2
  have h3 : (-(Ω : ℂ) ^ 2 + 2 * Complex.I * (Ω : ℂ) * w + w ^ 2 - (c₁ : ℂ)) ^ 2 =
      (Ω : ℂ) ^ 4 - 4 * Complex.I * (Ω : ℂ) ^ 3 * w - 6 * (Ω : ℂ) ^ 2 * w ^ 2 +
        4 * Complex.I * (Ω : ℂ) * w ^ 3 + w ^ 4 +
        2 * (c₁ : ℂ) * ((Ω : ℂ) ^ 2 - 2 * Complex.I * (Ω : ℂ) * w - w ^ 2) + (c₁ : ℂ) ^ 2 := by
    linear_combination (4 * (Ω : ℂ) ^ 2 * w ^ 2) * hI2
  rw [h1, h2, h3]
  ring

private lemma asymp_mapsTo {Ω c₁ c₂ c₃ M B : ℝ}
    (hc₁_nn : 0 ≤ c₁) (hc₂_pos : 0 < c₂) (hc₃_nn : 0 ≤ c₃)
    (hM_eq : M = c₁ + c₂ * (1 + c₃) ^ 2 + 1)
    (hM_ge1 : 1 ≤ M) (hB_ge1 : 1 ≤ B)
    (hc₁_le_B : c₁ ≤ B) (hc₃_le_B : c₃ ≤ B) (hM_le_B : M ≤ B)
    (h16B3_le_Ω : 16 * B ^ 3 ≤ Ω) (hΩ_ge10 : 10 ≤ Ω) :
    MapsTo (asympPhi Ω c₁ c₂ c₃) (Metric.closedBall (0 : ℂ) (M / Ω))
      (Metric.closedBall (0 : ℂ) (M / Ω)) := by
  have hΩ_pos : 0 < Ω := by linarith only [hΩ_ge10]
  have hBnn : 0 ≤ B := le_trans zero_le_one hB_ge1
  have hB2_ge1 : (1 : ℝ) ≤ B ^ 2 := by nlinarith only [hB_ge1]
  have hB_le_B2 : B ≤ B ^ 2 := by nlinarith only [hB_ge1]
  have hB2_le_B3 : B ^ 2 ≤ B ^ 3 := by nlinarith only [hB_ge1, hB2_ge1]
  have hB_le_B3 : B ≤ B ^ 3 := hB_le_B2.trans hB2_le_B3
  have hM_le_Ω : M ≤ Ω := by
    have : B ≤ 16 * B ^ 3 := by nlinarith only [hB_le_B3, hB_ge1]
    exact hM_le_B.trans (this.trans h16B3_le_Ω)
  have hΩ_inv_le_one : M / Ω ≤ 1 := (div_le_one hΩ_pos).mpr hM_le_Ω
  have hc₂_le_B : c₂ ≤ B := by
    have hsq : 1 ≤ (1 + c₃) ^ 2 := by nlinarith only [hc₃_nn]
    have hmul : c₂ ≤ c₂ * (1 + c₃) ^ 2 := le_mul_of_one_le_right hc₂_pos.le hsq
    linarith only [hM_eq, hM_le_B, hc₁_nn, hmul]
  intro w hw
  have hw_norm : ‖w‖ ≤ M / Ω := by simpa [dist_zero_right] using hw
  have hw_le1 : ‖w‖ ≤ 1 := hw_norm.trans hΩ_inv_le_one
  have h6 : ‖-6 * (Ω : ℂ) ^ 2 * w ^ 2‖ ≤ 6 * M ^ 2 := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, norm_pow,
      asymp_norm_ofReal_nonneg hΩ_pos.le]
    calc 6 * Ω ^ 2 * ‖w‖ ^ 2 ≤ 6 * Ω ^ 2 * (M / Ω) ^ 2 := by gcongr
      _ = 6 * M ^ 2 := by field_simp [hΩ_pos.ne']
  have h4w3 : ‖4 * Complex.I * (Ω : ℂ) * w ^ 3‖ ≤ 4 * Ω := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      asymp_norm_ofReal_nonneg hΩ_pos.le, norm_pow]
    have hw3 : ‖w‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw_le1
    nlinarith only [hw3, hΩ_pos]
  have hw4 : ‖w ^ 4‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw_le1
  have hc1_term : ‖2 * (c₁ : ℂ) * ((Ω : ℂ) ^ 2 - 2 * Complex.I * (Ω : ℂ) * w - w ^ 2)‖ ≤
      2 * c₁ * (Ω ^ 2 + 2 * Ω + 1) := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, asymp_norm_ofReal_nonneg hc₁_nn]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ‖(Ω : ℂ) ^ 2 - 2 * Complex.I * (Ω : ℂ) * w - w ^ 2‖
        ≤ ‖(Ω : ℂ) ^ 2‖ + ‖2 * Complex.I * (Ω : ℂ) * w‖ + ‖w ^ 2‖ := by
          grw [norm_sub_le, norm_sub_le]
      _ ≤ Ω ^ 2 + 2 * Ω + 1 := by
          rw [norm_pow, asymp_norm_ofReal_nonneg hΩ_pos.le, norm_mul, norm_mul, norm_mul,
            Complex.norm_ofNat, Complex.norm_I, mul_one, asymp_norm_ofReal_nonneg hΩ_pos.le,
            norm_pow]
          have hw2 : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw_le1
          nlinarith only [hw_le1, hw2, hΩ_pos]
  have hc1_sq : ‖(c₁ : ℂ) ^ 2‖ = c₁ ^ 2 := by
    rw [norm_pow, asymp_norm_ofReal_nonneg hc₁_nn]
  have hc2_term : ‖(c₂ : ℂ) * (-(Ω : ℂ) ^ 2 + 2 * Complex.I * (Ω : ℂ) * ((c₃ : ℂ) + w) +
      ((c₃ : ℂ) + w) ^ 2)‖ ≤ c₂ * (Ω ^ 2 + 2 * Ω * (c₃ + 1) + (c₃ + 1) ^ 2) := by
    rw [norm_mul, asymp_norm_ofReal_nonneg hc₂_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ hc₂_pos.le
    have hcw : ‖(c₃ : ℂ) + w‖ ≤ c₃ + 1 := by
      calc ‖(c₃ : ℂ) + w‖ ≤ ‖(c₃ : ℂ)‖ + ‖w‖ := norm_add_le _ _
        _ ≤ c₃ + 1 := by rw [asymp_norm_ofReal_nonneg hc₃_nn]; linarith only [hw_le1]
    calc
      ‖-(Ω : ℂ) ^ 2 + 2 * Complex.I * (Ω : ℂ) * ((c₃ : ℂ) + w) + ((c₃ : ℂ) + w) ^ 2‖
        ≤ ‖-(Ω : ℂ) ^ 2‖ + ‖2 * Complex.I * (Ω : ℂ) * ((c₃ : ℂ) + w)‖ +
            ‖((c₃ : ℂ) + w) ^ 2‖ := by
          grw [norm_add_le, norm_add_le]
      _ ≤ Ω ^ 2 + 2 * Ω * (c₃ + 1) + (c₃ + 1) ^ 2 := by
          rw [norm_neg, norm_pow, asymp_norm_ofReal_nonneg hΩ_pos.le, norm_mul, norm_mul, norm_mul,
            Complex.norm_ofNat, Complex.norm_I, mul_one, asymp_norm_ofReal_nonneg hΩ_pos.le,
            norm_pow]
          gcongr
  have hNw : ‖asympN Ω c₁ c₂ c₃ w‖ ≤
      6 * M ^ 2 + 4 * Ω + 1 + 2 * c₁ * (Ω ^ 2 + 2 * Ω + 1) + c₁ ^ 2 +
        c₂ * (Ω ^ 2 + 2 * Ω * (c₃ + 1) + (c₃ + 1) ^ 2) := by
    dsimp [asympN]
    calc
      ‖-6 * (Ω : ℂ) ^ 2 * w ^ 2 + 4 * Complex.I * (Ω : ℂ) * w ^ 3 + w ^ 4 +
          2 * (c₁ : ℂ) * ((Ω : ℂ) ^ 2 - 2 * Complex.I * (Ω : ℂ) * w - w ^ 2) +
          (c₁ : ℂ) ^ 2 -
          (c₂ : ℂ) * (-(Ω : ℂ) ^ 2 + 2 * Complex.I * (Ω : ℂ) * ((c₃ : ℂ) + w) +
            ((c₃ : ℂ) + w) ^ 2)‖
        ≤ ‖-6 * (Ω : ℂ) ^ 2 * w ^ 2‖ + ‖4 * Complex.I * (Ω : ℂ) * w ^ 3‖ + ‖w ^ 4‖ +
            ‖2 * (c₁ : ℂ) * ((Ω : ℂ) ^ 2 - 2 * Complex.I * (Ω : ℂ) * w - w ^ 2)‖ +
            ‖(c₁ : ℂ) ^ 2‖ +
            ‖(c₂ : ℂ) * (-(Ω : ℂ) ^ 2 + 2 * Complex.I * (Ω : ℂ) * ((c₃ : ℂ) + w) +
              ((c₃ : ℂ) + w) ^ 2)‖ := by
            grw [norm_sub_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le]
      _ ≤ 6 * M ^ 2 + 4 * Ω + 1 + 2 * c₁ * (Ω ^ 2 + 2 * Ω + 1) + c₁ ^ 2 +
            c₂ * (Ω ^ 2 + 2 * Ω * (c₃ + 1) + (c₃ + 1) ^ 2) := by
            grw [h6, h4w3, hw4, hc1_term, hc1_sq, hc2_term]
  have hQuad_part : (2 * c₁ + c₂) * Ω ^ 2 ≤ 2 * (M - 1) * Ω ^ 2 := by
    have hsq : 1 ≤ (1 + c₃) ^ 2 := by nlinarith only [hc₃_nn]
    have hmul : c₂ ≤ c₂ * (1 + c₃) ^ 2 := le_mul_of_one_le_right hc₂_pos.le hsq
    have hc2_nn : 0 ≤ c₂ * (1 + c₃) ^ 2 := mul_nonneg hc₂_pos.le (sq_nonneg _)
    have h1 : 2 * c₁ + c₂ ≤ 2 * (M - 1) := by linarith only [hM_eq, hc₁_nn, hc2_nn, hmul]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg Ω)
  have hLin_coeff : 4 + 4 * c₁ + 2 * c₂ * (c₃ + 1) ≤ 12 * B ^ 2 := by
    have hc1_B2 : c₁ ≤ B ^ 2 := hc₁_le_B.trans hB_le_B2
    have hsum : c₃ + 1 ≤ 2 * B := by linarith only [hc₃_le_B, hB_ge1]
    have hmul : 2 * c₂ * (c₃ + 1) ≤ 4 * B ^ 2 := by
      nlinarith only [hc₂_le_B, hsum, hc₂_pos, hB_ge1]
    linarith only [hB2_ge1, hc1_B2, hmul]
  have hConst_part : 6 * M ^ 2 + 1 + 2 * c₁ + c₁ ^ 2 + c₂ * (c₃ + 1) ^ 2 ≤ 16 * B ^ 3 := by
    have hM2 : M ^ 2 ≤ B ^ 3 :=
      (pow_le_pow_left₀ (by linarith only [hM_ge1]) hM_le_B 2).trans hB2_le_B3
    have h1 : (1 : ℝ) ≤ B ^ 3 := by nlinarith only [hB_ge1, hB2_ge1, hB2_le_B3]
    have hc1 : c₁ ≤ B ^ 3 := hc₁_le_B.trans hB_le_B3
    have hc12 : c₁ ^ 2 ≤ B ^ 3 := (pow_le_pow_left₀ hc₁_nn hc₁_le_B 2).trans hB2_le_B3
    have hc2_3 : c₂ * (c₃ + 1) ^ 2 ≤ 4 * B ^ 3 := by
      have hcs : (c₃ + 1) ^ 2 ≤ (2 * B) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hc₃_nn]) (by linarith only [hc₃_le_B, hB_ge1]) 2
      have hmul : c₂ * (c₃ + 1) ^ 2 ≤ B * (4 * B ^ 2) :=
        mul_le_mul hc₂_le_B (by linarith only [hcs]) (sq_nonneg _) hBnn
      linarith only [hmul]
    linarith only [hM2, h1, hc1, hc12, hc2_3]
  have h12B2 : 12 * B ^ 2 ≤ Ω := by
    have hB3nn : 0 ≤ B ^ 3 := pow_nonneg hBnn 3
    exact (by linarith only [hB2_le_B3, hB3nn] : 12 * B ^ 2 ≤ 16 * B ^ 3).trans h16B3_le_Ω
  have hTail : (4 + 4 * c₁ + 2 * c₂ * (c₃ + 1)) * Ω +
      (6 * M ^ 2 + 1 + 2 * c₁ + c₁ ^ 2 + c₂ * (c₃ + 1) ^ 2) ≤ 2 * Ω ^ 2 := by
    have hL1 : (4 + 4 * c₁ + 2 * c₂ * (c₃ + 1)) * Ω ≤ Ω * Ω :=
      mul_le_mul_of_nonneg_right (hLin_coeff.trans h12B2) hΩ_pos.le
    have hL2 : 6 * M ^ 2 + 1 + 2 * c₁ + c₁ ^ 2 + c₂ * (c₃ + 1) ^ 2 ≤ Ω ^ 2 := by
      have hΩ1 : Ω ≤ Ω ^ 2 := by nlinarith only [hΩ_ge10]
      exact (hConst_part.trans h16B3_le_Ω).trans hΩ1
    have hΩsq : Ω * Ω = Ω ^ 2 := (sq Ω).symm
    linarith only [hL1, hL2, hΩsq]
  have hBig : ‖asympN Ω c₁ c₂ c₃ w‖ ≤ 4 * M * Ω ^ 2 := by
    have hExp : 6 * M ^ 2 + 4 * Ω + 1 + 2 * c₁ * (Ω ^ 2 + 2 * Ω + 1) + c₁ ^ 2 +
        c₂ * (Ω ^ 2 + 2 * Ω * (c₃ + 1) + (c₃ + 1) ^ 2) =
        (2 * c₁ + c₂) * Ω ^ 2 + (4 + 4 * c₁ + 2 * c₂ * (c₃ + 1)) * Ω +
          (6 * M ^ 2 + 1 + 2 * c₁ + c₁ ^ 2 + c₂ * (c₃ + 1) ^ 2) := by ring
    have hpos : 0 ≤ M * Ω ^ 2 := mul_nonneg (by linarith only [hM_ge1]) (sq_nonneg Ω)
    rw [hExp] at hNw
    linarith only [hNw, hQuad_part, hTail, hpos]
  simp only [Metric.mem_closedBall, dist_zero_right, asympPhi, norm_div, asympDenom_norm hΩ_pos]
  rw [div_le_div_iff₀ (by positivity) hΩ_pos]
  calc ‖asympN Ω c₁ c₂ c₃ w‖ * Ω ≤ (4 * M * Ω ^ 2) * Ω := mul_le_mul_of_nonneg_right hBig hΩ_pos.le
    _ = M * (4 * Ω ^ 3) := by ring

private lemma asymp_contracting {Ω c₁ c₂ c₃ M B : ℝ}
    (hc₁_nn : 0 ≤ c₁) (hc₂_pos : 0 < c₂) (hc₃_nn : 0 ≤ c₃)
    (hM_eq : M = c₁ + c₂ * (1 + c₃) ^ 2 + 1)
    (hB_eq : B = 1 + c₁ + c₂ + c₃ + M)
    (hB_ge1 : 1 ≤ B) (hc₁_le_B : c₁ ≤ B) (hc₃_le_B : c₃ ≤ B) (hM_le_B : M ≤ B)
    (h16B3_le_Ω : 16 * B ^ 3 ≤ Ω) (hΩ_ge10 : 10 ≤ Ω)
    (hMaps : MapsTo (asympPhi Ω c₁ c₂ c₃) (Metric.closedBall (0 : ℂ) (M / Ω))
      (Metric.closedBall (0 : ℂ) (M / Ω))) :
    ContractingWith (1 / 2 : ℝ≥0) hMaps.restrict := by
  have hΩ_pos : 0 < Ω := by linarith only [hΩ_ge10]
  have hBnn : 0 ≤ B := le_trans zero_le_one hB_ge1
  have hB2_ge1 : (1 : ℝ) ≤ B ^ 2 := by nlinarith only [hB_ge1]
  have hB_le_B2 : B ≤ B ^ 2 := by nlinarith only [hB_ge1]
  have hB2_le_B3 : B ^ 2 ≤ B ^ 3 := by nlinarith only [hB_ge1, hB2_ge1]
  have hB_le_B3 : B ≤ B ^ 3 := hB_le_B2.trans hB2_le_B3
  have hM_le_Ω : M ≤ Ω := by
    have : B ≤ 16 * B ^ 3 := by nlinarith only [hB_le_B3, hB_ge1]
    exact hM_le_B.trans (this.trans h16B3_le_Ω)
  have hΩ_inv_le_one : M / Ω ≤ 1 := (div_le_one hΩ_pos).mpr hM_le_Ω
  have hc₂_le_B : c₂ ≤ B := by
    have hsq : 1 ≤ (1 + c₃) ^ 2 := by nlinarith only [hc₃_nn]
    have hmul : c₂ ≤ c₂ * (1 + c₃) ^ 2 := le_mul_of_one_le_right hc₂_pos.le hsq
    linarith only [hM_eq, hM_le_B, hc₁_nn, hmul]
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hx_norm : ‖(x : ℂ)‖ ≤ M / Ω := by
    simpa [dist_zero_right] using Metric.mem_closedBall.mp x.2
  have hy_norm : ‖(y : ℂ)‖ ≤ M / Ω := by
    simpa [dist_zero_right] using Metric.mem_closedBall.mp y.2
  have hx_le1 : ‖(x : ℂ)‖ ≤ 1 := hx_norm.trans hΩ_inv_le_one
  have hy_le1 : ‖(y : ℂ)‖ ≤ 1 := hy_norm.trans hΩ_inv_le_one
  have hDiffEq : asympN Ω c₁ c₂ c₃ (x : ℂ) - asympN Ω c₁ c₂ c₃ (y : ℂ) =
      ((x : ℂ) - (y : ℂ)) *
        (-6 * (Ω : ℂ) ^ 2 * ((x : ℂ) + (y : ℂ)) +
          4 * Complex.I * (Ω : ℂ) * ((x : ℂ) ^ 2 + (x : ℂ) * (y : ℂ) + (y : ℂ) ^ 2) +
          ((x : ℂ) ^ 3 + (x : ℂ) ^ 2 * (y : ℂ) + (x : ℂ) * (y : ℂ) ^ 2 + (y : ℂ) ^ 3) +
          2 * (c₁ : ℂ) * (-2 * Complex.I * (Ω : ℂ) - ((x : ℂ) + (y : ℂ))) -
          (c₂ : ℂ) * (2 * Complex.I * (Ω : ℂ) + (2 * (c₃ : ℂ) + (x : ℂ) + (y : ℂ)))) := by
    dsimp [asympN]; ring
  have hxy_sum : ‖(x : ℂ) + (y : ℂ)‖ ≤ 2 * (M / Ω) := by
    calc ‖(x : ℂ) + (y : ℂ)‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ)‖ := norm_add_le _ _
      _ ≤ M / Ω + M / Ω := add_le_add hx_norm hy_norm
      _ = 2 * (M / Ω) := by ring
  have hxy_sum1 : ‖(x : ℂ) + (y : ℂ)‖ ≤ 2 := by
    calc ‖(x : ℂ) + (y : ℂ)‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hx_le1 hy_le1
      _ = 2 := by norm_num
  have hxy2 : ‖(x : ℂ) ^ 2 + (x : ℂ) * (y : ℂ) + (y : ℂ) ^ 2‖ ≤ 3 := by
    calc ‖(x : ℂ) ^ 2 + (x : ℂ) * (y : ℂ) + (y : ℂ) ^ 2‖
        ≤ ‖(x : ℂ) ^ 2‖ + ‖(x : ℂ) * (y : ℂ)‖ + ‖(y : ℂ) ^ 2‖ := by
          grw [norm_add_le, norm_add_le]
      _ ≤ 1 + 1 + 1 := by
          rw [norm_pow, norm_mul, norm_pow]
          have h1 : ‖(x : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg (x : ℂ)) hx_le1
          have h2 : ‖(x : ℂ)‖ * ‖(y : ℂ)‖ ≤ 1 :=
            (mul_le_mul hx_le1 hy_le1 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
          have h3 : ‖(y : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg (y : ℂ)) hy_le1
          linarith only [h1, h2, h3]
      _ = 3 := by norm_num
  have hxy3 : ‖(x : ℂ) ^ 3 + (x : ℂ) ^ 2 * (y : ℂ) + (x : ℂ) * (y : ℂ) ^ 2 + (y : ℂ) ^ 3‖ ≤ 4 := by
    calc ‖(x : ℂ) ^ 3 + (x : ℂ) ^ 2 * (y : ℂ) + (x : ℂ) * (y : ℂ) ^ 2 + (y : ℂ) ^ 3‖
        ≤ ‖(x : ℂ) ^ 3‖ + ‖(x : ℂ) ^ 2 * (y : ℂ)‖ + ‖(x : ℂ) * (y : ℂ) ^ 2‖ +
            ‖(y : ℂ) ^ 3‖ := by
          grw [norm_add_le, norm_add_le, norm_add_le]
      _ ≤ 1 + 1 + 1 + 1 := by
          rw [norm_pow, norm_mul, norm_pow, norm_mul, norm_pow, norm_pow]
          have hx2 : ‖(x : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg (x : ℂ)) hx_le1
          have hy2 : ‖(y : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg (y : ℂ)) hy_le1
          have hx3 : ‖(x : ℂ)‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg (x : ℂ)) hx_le1
          have hy3 : ‖(y : ℂ)‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg (y : ℂ)) hy_le1
          have hxy12 : ‖(x : ℂ)‖ ^ 2 * ‖(y : ℂ)‖ ≤ 1 :=
            (mul_le_mul hx2 hy_le1 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
          have hxy21 : ‖(x : ℂ)‖ * ‖(y : ℂ)‖ ^ 2 ≤ 1 :=
            (mul_le_mul hx_le1 hy2 (sq_nonneg _) zero_le_one).trans_eq (mul_one 1)
          linarith only [hx3, hxy12, hxy21, hy3]
      _ = 4 := by norm_num
  have hT1 : ‖-6 * (Ω : ℂ) ^ 2 * ((x : ℂ) + (y : ℂ))‖ ≤ 12 * M * Ω := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow,
      asymp_norm_ofReal_nonneg hΩ_pos.le]
    calc 6 * Ω ^ 2 * ‖(x : ℂ) + (y : ℂ)‖ ≤ 6 * Ω ^ 2 * (2 * (M / Ω)) :=
          mul_le_mul_of_nonneg_left hxy_sum (by positivity)
      _ = 12 * M * Ω := by field_simp [hΩ_pos.ne']; ring
  have hT2 : ‖4 * Complex.I * (Ω : ℂ) * ((x : ℂ) ^ 2 + (x : ℂ) * (y : ℂ) + (y : ℂ) ^ 2)‖ ≤
      12 * Ω := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      asymp_norm_ofReal_nonneg hΩ_pos.le]
    have hm := mul_le_mul_of_nonneg_left hxy2 (by positivity : 0 ≤ 4 * Ω)
    linarith only [hm]
  have hT4 : ‖2 * (c₁ : ℂ) * (-2 * Complex.I * (Ω : ℂ) - ((x : ℂ) + (y : ℂ)))‖ ≤
      2 * c₁ * (2 * Ω + 2) := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, asymp_norm_ofReal_nonneg hc₁_nn]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖-2 * Complex.I * (Ω : ℂ) - ((x : ℂ) + (y : ℂ))‖
        ≤ ‖-2 * Complex.I * (Ω : ℂ)‖ + ‖(x : ℂ) + (y : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * Ω + 2 := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
            asymp_norm_ofReal_nonneg hΩ_pos.le]
          linarith only [hxy_sum1]
  have hT5 : ‖(c₂ : ℂ) * (2 * Complex.I * (Ω : ℂ) + (2 * (c₃ : ℂ) + (x : ℂ) + (y : ℂ)))‖ ≤
      c₂ * (2 * Ω + 2 * c₃ + 2) := by
    rw [norm_mul, asymp_norm_ofReal_nonneg hc₂_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ hc₂_pos.le
    have h2c3 : ‖2 * (c₃ : ℂ) + (x : ℂ) + (y : ℂ)‖ ≤ 2 * c₃ + 2 := by
      calc ‖2 * (c₃ : ℂ) + (x : ℂ) + (y : ℂ)‖
          ≤ ‖2 * (c₃ : ℂ)‖ + ‖(x : ℂ) + (y : ℂ)‖ := by
            rw [add_assoc]; exact norm_add_le _ _
        _ ≤ 2 * c₃ + 2 := by
            rw [norm_mul, Complex.norm_ofNat, asymp_norm_ofReal_nonneg hc₃_nn]
            linarith only [hxy_sum1]
    calc ‖2 * Complex.I * (Ω : ℂ) + (2 * (c₃ : ℂ) + (x : ℂ) + (y : ℂ))‖
        ≤ ‖2 * Complex.I * (Ω : ℂ)‖ + ‖2 * (c₃ : ℂ) + (x : ℂ) + (y : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ 2 * Ω + 2 * c₃ + 2 := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            asymp_norm_ofReal_nonneg hΩ_pos.le]
          linarith only [h2c3]
  have hSum1 : 12 * M + 12 + 4 * c₁ + 2 * c₂ ≤ 16 * B := by
    have hM_nn : 0 ≤ M := by
      have hc2nn : 0 ≤ c₂ * (1 + c₃) ^ 2 := mul_nonneg hc₂_pos.le (sq_nonneg _)
      linarith only [hM_eq, hc₁_nn, hc2nn]
    linarith only [hB_eq, hc₁_nn, hc₂_pos, hc₃_nn, hM_nn]
  have hSum2 : 4 + 4 * c₁ + 2 * c₂ * c₃ + 2 * c₂ ≤ 16 * B ^ 2 := by
    have hc2c3 : c₂ * c₃ ≤ B ^ 2 := by
      calc c₂ * c₃ ≤ B * B := mul_le_mul hc₂_le_B hc₃_le_B hc₃_nn hBnn
        _ = B ^ 2 := (sq B).symm
    have h4 : (4 : ℝ) ≤ 4 * B ^ 2 := by linarith only [hB2_ge1]
    have h4c1 : 4 * c₁ ≤ 4 * B ^ 2 := by
      have hc1_B2 : c₁ ≤ B ^ 2 := hc₁_le_B.trans hB_le_B2
      linarith only [hc1_B2]
    have h2c2 : 2 * c₂ ≤ 2 * B ^ 2 := by
      have hc2_B2 : c₂ ≤ B ^ 2 := hc₂_le_B.trans hB_le_B2
      linarith only [hc2_B2]
    linarith only [hc2c3, h4, h4c1, h2c2]
  have hB3nn : 0 ≤ B ^ 3 := pow_nonneg hBnn 3
  have h16B : 16 * B ≤ Ω := (by linarith only [hB_le_B3, hB3nn] : 16 * B ≤ 16 * B ^ 3).trans
    h16B3_le_Ω
  have h16B2 : 16 * B ^ 2 ≤ Ω :=
    (by linarith only [hB2_le_B3, hB3nn] : 16 * B ^ 2 ≤ 16 * B ^ 3).trans h16B3_le_Ω
  have hBoundR : 12 * M * Ω + 12 * Ω + 4 + 2 * c₁ * (2 * Ω + 2) +
      c₂ * (2 * Ω + 2 * c₃ + 2) ≤ 2 * Ω ^ 3 := by
    have hEq : 12 * M * Ω + 12 * Ω + 4 + 2 * c₁ * (2 * Ω + 2) +
        c₂ * (2 * Ω + 2 * c₃ + 2) =
        (12 * M + 12 + 4 * c₁ + 2 * c₂) * Ω + (4 + 4 * c₁ + 2 * c₂ * c₃ + 2 * c₂) := by ring
    rw [hEq]
    have hL1 : (12 * M + 12 + 4 * c₁ + 2 * c₂) * Ω ≤ Ω ^ 2 := by
      calc (12 * M + 12 + 4 * c₁ + 2 * c₂) * Ω ≤ Ω * Ω :=
            mul_le_mul_of_nonneg_right (hSum1.trans h16B) hΩ_pos.le
        _ = Ω ^ 2 := (sq Ω).symm
    have hL2 : 4 + 4 * c₁ + 2 * c₂ * c₃ + 2 * c₂ ≤ Ω := hSum2.trans h16B2
    have hΩ1 : Ω ≤ Ω ^ 2 := by nlinarith only [hΩ_ge10]
    have hΩ23 : Ω ^ 2 ≤ Ω ^ 3 := by nlinarith only [hΩ_ge10]
    linarith only [hL1, hL2, hΩ1, hΩ23]
  have hFactorNorm : ‖-6 * (Ω : ℂ) ^ 2 * ((x : ℂ) + (y : ℂ)) +
      4 * Complex.I * (Ω : ℂ) * ((x : ℂ) ^ 2 + (x : ℂ) * (y : ℂ) + (y : ℂ) ^ 2) +
      ((x : ℂ) ^ 3 + (x : ℂ) ^ 2 * (y : ℂ) + (x : ℂ) * (y : ℂ) ^ 2 + (y : ℂ) ^ 3) +
      2 * (c₁ : ℂ) * (-2 * Complex.I * (Ω : ℂ) - ((x : ℂ) + (y : ℂ))) -
      (c₂ : ℂ) * (2 * Complex.I * (Ω : ℂ) + (2 * (c₃ : ℂ) + (x : ℂ) + (y : ℂ)))‖ ≤
      2 * Ω ^ 3 := by
    calc ‖-6 * (Ω : ℂ) ^ 2 * ((x : ℂ) + (y : ℂ)) +
          4 * Complex.I * (Ω : ℂ) * ((x : ℂ) ^ 2 + (x : ℂ) * (y : ℂ) + (y : ℂ) ^ 2) +
          ((x : ℂ) ^ 3 + (x : ℂ) ^ 2 * (y : ℂ) + (x : ℂ) * (y : ℂ) ^ 2 + (y : ℂ) ^ 3) +
          2 * (c₁ : ℂ) * (-2 * Complex.I * (Ω : ℂ) - ((x : ℂ) + (y : ℂ))) -
          (c₂ : ℂ) * (2 * Complex.I * (Ω : ℂ) + (2 * (c₃ : ℂ) + (x : ℂ) + (y : ℂ)))‖
        ≤ 12 * M * Ω + 12 * Ω + 4 + 2 * c₁ * (2 * Ω + 2) + c₂ * (2 * Ω + 2 * c₃ + 2) := by
          grw [norm_sub_le, norm_add_le, norm_add_le, norm_add_le, hT1, hT2, hxy3, hT4, hT5]
      _ ≤ 2 * Ω ^ 3 := hBoundR
  simp only [MapsTo.restrict, dist_eq_norm, Subtype.dist_eq]
  calc ‖asympPhi Ω c₁ c₂ c₃ (x : ℂ) - asympPhi Ω c₁ c₂ c₃ (y : ℂ)‖
      = ‖asympN Ω c₁ c₂ c₃ (x : ℂ) - asympN Ω c₁ c₂ c₃ (y : ℂ)‖ / ‖asympDenom Ω‖ := by
        rw [asympPhi, asympPhi, ← sub_div, norm_div]
    _ = ‖(x : ℂ) - (y : ℂ)‖ * ‖-6 * (Ω : ℂ) ^ 2 * ((x : ℂ) + (y : ℂ)) +
          4 * Complex.I * (Ω : ℂ) * ((x : ℂ) ^ 2 + (x : ℂ) * (y : ℂ) + (y : ℂ) ^ 2) +
          ((x : ℂ) ^ 3 + (x : ℂ) ^ 2 * (y : ℂ) + (x : ℂ) * (y : ℂ) ^ 2 + (y : ℂ) ^ 3) +
          2 * (c₁ : ℂ) * (-2 * Complex.I * (Ω : ℂ) - ((x : ℂ) + (y : ℂ))) -
          (c₂ : ℂ) * (2 * Complex.I * (Ω : ℂ) + (2 * (c₃ : ℂ) + (x : ℂ) + (y : ℂ)))‖ /
          (4 * Ω ^ 3) := by rw [hDiffEq, norm_mul, asympDenom_norm hΩ_pos]
    _ ≤ ‖(x : ℂ) - (y : ℂ)‖ * (2 * Ω ^ 3) / (4 * Ω ^ 3) := by gcongr
    _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖(x : ℂ) - (y : ℂ)‖ := by
        norm_num; field_simp [hΩ_pos.ne']; ring

/-- Large-wavenumber asymptotic root existence and $O(\xi_0^{-1/2})$ error estimate for the
background plasmon mode: for $\mu > 0$, $\varepsilon > 0$, $D_0 > 0$, and any nonzero relaxation
time $\tau \in (0, \infty]$ (including $\tau = \infty$), there exist $C > 0$ and $\Xi_0 > 0$ such
that for every $\xi_0 \ge \Xi_0$, there exist $s_0, \gamma_0 \in \mathbb{C}$ with
$\mathrm{Re}\,\gamma_0 > 0$, $\mathrm{Im}\,s_0 > 0$, satisfying `SatisfiesDispersion`,
`SatisfiesDrudeModalRelation`, `SatisfiesDrudeQuartic`, and
$$\|s_0 - (i \sqrt{\xi_0 D_0 / (2\varepsilon)} + \tfrac{1}{2\tau})\| \le C \xi_0^{-1/2}.$$ -/
theorem exists_asymptotic_background_plasmon_root {μ ε D₀ : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hD₀ : 0 < D₀) {τ : ℝ≥0∞} (_hτ : τ ≠ 0) :
    ∃ C > (0 : ℝ), ∃ Ξ₀ > (0 : ℝ), ∀ ξ₀ : ℝ, Ξ₀ ≤ ξ₀ →
      ∃ s₀ γ₀ : ℂ, 0 < γ₀.re ∧ 0 < s₀.im ∧
        SatisfiesDispersion μ ε ξ₀ s₀ γ₀ ∧
        SatisfiesDrudeModalRelation ε τ D₀ s₀ γ₀ ∧
        SatisfiesDrudeQuartic μ ε τ D₀ ξ₀ s₀ ∧
        ‖s₀ - (Complex.I * (Real.sqrt (ξ₀ * D₀ / (2 * ε)) : ℂ) +
          ((dampingRate τ / 2 : ℝ) : ℂ))‖ ≤ C * ξ₀ ^ (-1 / 2 : ℝ) := by
  let r : ℝ := dampingRate τ
  let c₁ : ℝ := r ^ 2 / 4
  let c₂ : ℝ := (μ / ε) * D₀ ^ 2 / 4
  let c₃ : ℝ := r / 2
  have hr_nn : 0 ≤ r := dampingRate_nonneg τ
  have hc₁_nn : 0 ≤ c₁ := div_nonneg (sq_nonneg r) (by norm_num)
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  have hc₃_nn : 0 ≤ c₃ := div_nonneg hr_nn (by norm_num)
  let M : ℝ := c₁ + c₂ * (1 + c₃) ^ 2 + 1
  let B : ℝ := 1 + c₁ + c₂ + c₃ + M
  let A : ℝ := max 10 (16 * B ^ 3)
  let Ξ₀ : ℝ := (2 * ε / D₀) * A ^ 2
  let C : ℝ := M * Real.sqrt (2 * ε / D₀)
  have hA_ge10 : 10 ≤ A := le_max_left _ _
  have hM_ge1 : 1 ≤ M := by
    have h1 : 0 ≤ c₂ * (1 + c₃) ^ 2 := mul_nonneg hc₂_pos.le (sq_nonneg _)
    change 1 ≤ c₁ + c₂ * (1 + c₃) ^ 2 + 1
    linarith only [hc₁_nn, h1]
  have hB_ge1 : 1 ≤ B := by
    change 1 ≤ 1 + c₁ + c₂ + c₃ + M
    linarith only [hc₁_nn, hc₂_pos, hc₃_nn, hM_ge1]
  have hA_ge_16B3 : 16 * B ^ 3 ≤ A := le_max_right _ _
  have hΞ₀ : 0 < Ξ₀ := by
    have hA_pos : 0 < A := by linarith only [hA_ge10]
    dsimp [Ξ₀]; positivity
  have hC : 0 < C := by
    have hM_pos : 0 < M := by linarith only [hM_ge1]
    dsimp [C]; positivity
  refine ⟨C, hC, Ξ₀, hΞ₀, fun ξ₀ hξ₀ ↦ ?_⟩
  let Ω : ℝ := Real.sqrt (ξ₀ * D₀ / (2 * ε))
  have hA_le_Ω : A ≤ Ω := by
    have hA_nn : 0 ≤ A := by linarith only [hA_ge10]
    have hξ₀_pos : 0 < ξ₀ := lt_of_lt_of_le hΞ₀ hξ₀
    rw [Real.le_sqrt hA_nn (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right hξ₀ hD₀.le
    dsimp [Ξ₀] at h2
    field_simp [hε.ne', hD₀.ne'] at h2 ⊢
    linarith only [h2]
  have hΩ_ge10 : 10 ≤ Ω := hA_ge10.trans hA_le_Ω
  have hΩ_pos : 0 < Ω := by linarith only [hΩ_ge10]
  have h16B3_le_Ω : 16 * B ^ 3 ≤ Ω := hA_ge_16B3.trans hA_le_Ω
  have hc₁_le_B : c₁ ≤ B := by
    change c₁ ≤ 1 + c₁ + c₂ + c₃ + M; linarith only [hc₂_pos, hc₃_nn, hM_ge1]
  have hc₃_le_B : c₃ ≤ B := by
    change c₃ ≤ 1 + c₁ + c₂ + c₃ + M; linarith only [hc₁_nn, hc₂_pos, hM_ge1]
  have hM_le_B : M ≤ B := by
    change M ≤ 1 + c₁ + c₂ + c₃ + M; linarith only [hc₁_nn, hc₂_pos, hc₃_nn]
  have hM_le_Ω : M ≤ Ω := by
    have hB3_ge_B : B ≤ B ^ 3 := by
      calc B = B * 1 * 1 := by ring
        _ ≤ B * B * B := by gcongr
        _ = B ^ 3 := by ring
    have hB_le_16B3 : B ≤ 16 * B ^ 3 := by
      have hB_nn : 0 ≤ B := le_trans zero_le_one hB_ge1
      linarith only [hB3_ge_B, hB_nn]
    exact hM_le_B.trans (hB_le_16B3.trans h16B3_le_Ω)
  have hΩ_inv_le_one : M / Ω ≤ 1 := (div_le_one hΩ_pos).mpr hM_le_Ω
  let S : Set ℂ := Metric.closedBall (0 : ℂ) (M / Ω)
  have hS_complete : IsComplete S := Metric.isClosed_closedBall.isComplete
  have h0S : (0 : ℂ) ∈ S :=
    Metric.mem_closedBall_self (div_nonneg (by linarith only [hM_ge1]) hΩ_pos.le)
  have hMaps : MapsTo (asympPhi Ω c₁ c₂ c₃) S S :=
    asymp_mapsTo hc₁_nn hc₂_pos hc₃_nn rfl hM_ge1 hB_ge1 hc₁_le_B hc₃_le_B hM_le_B
      h16B3_le_Ω hΩ_ge10
  have hLip : ContractingWith (1 / 2 : ℝ≥0) hMaps.restrict :=
    asymp_contracting hc₁_nn hc₂_pos hc₃_nn rfl rfl hB_ge1 hc₁_le_B hc₃_le_B hM_le_B
      h16B3_le_Ω hΩ_ge10 hMaps
  obtain ⟨w, hwS, hFix, _, _⟩ :=
    hLip.exists_fixedPoint' hS_complete hMaps h0S (edist_ne_top _ _)
  have hw_norm : ‖w‖ ≤ M / Ω := by simpa [S, dist_zero_right] using hwS
  have hw_le1 : ‖w‖ ≤ 1 := hw_norm.trans hΩ_inv_le_one
  have hFixEq : ((Complex.I * (Ω : ℂ) + w) ^ 2 - (c₁ : ℂ)) ^ 2 - (Ω : ℂ) ^ 4 -
      (c₂ : ℂ) * (Complex.I * (Ω : ℂ) + (c₃ : ℂ) + w) ^ 2 = 0 := by
    rw [asymp_alg hΩ_pos c₁ c₂ c₃ w, hFix.eq, sub_self, mul_zero]
  let z : ℂ := Complex.I * (Ω : ℂ) + w
  let s₀ : ℂ := z + (c₃ : ℂ)
  let γ₀ : ℂ := -(2 * (ε : ℂ) / (D₀ : ℂ)) * (z ^ 2 - (c₁ : ℂ))
  have hs₀_im : 0 < s₀.im := by
    have him : s₀.im = Ω + w.im := by simp [s₀, z]
    have hwim : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have hwim2 : -1 ≤ w.im := by linarith only [abs_le.mp (hwim.trans hw_le1)]
    linarith only [him, hwim2, hΩ_ge10]
  have hs₀_ne : s₀ ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.zero_im] at this
    linarith only [this, hs₀_im]
  have hγ₀_re : 0 < γ₀.re := by
    have hw2 : ‖w ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw_le1
    have hDiff_re : (-(z ^ 2 - (c₁ : ℂ))).re = Ω ^ 2 - (2 * Complex.I * (Ω : ℂ) * w).re -
        (w ^ 2).re + c₁ := by
      have hz2 : z ^ 2 = -((Ω ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (Ω : ℂ) * w + w ^ 2 := by
        dsimp [z]; push_cast; linear_combination (Ω : ℂ) ^ 2 * Complex.I_sq
      rw [hz2]; simp [-Complex.ofReal_pow]; ring
    have h2iw : |(2 * Complex.I * (Ω : ℂ) * w).re| ≤ 2 * Ω := by
      calc |(2 * Complex.I * (Ω : ℂ) * w).re| ≤ ‖2 * Complex.I * (Ω : ℂ) * w‖ :=
            Complex.abs_re_le_norm _
        _ ≤ 2 * Ω := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
              asymp_norm_ofReal_nonneg hΩ_pos.le]
            nlinarith only [hw_le1, hΩ_pos]
    have hw2_re : |(w ^ 2).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hw2
    have hpos_neg : 0 < (-(z ^ 2 - (c₁ : ℂ))).re := by
      have hΩsq : 10 * Ω ≤ Ω ^ 2 := by nlinarith only [hΩ_ge10]
      rw [hDiff_re]
      linarith only [hΩsq, (abs_le.mp h2iw).2, (abs_le.mp hw2_re).2, hc₁_nn, hΩ_ge10]
    have hγ₀_eq : γ₀ = ((2 * ε / D₀ : ℝ) : ℂ) * (-(z ^ 2 - (c₁ : ℂ))) := by
      dsimp [γ₀]; push_cast; ring
    rw [hγ₀_eq, Complex.re_ofReal_mul]
    exact mul_pos (by positivity) hpos_neg
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hD₀C : (D₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD₀.ne'
  have hModal : SatisfiesDrudeModalRelation ε τ D₀ s₀ γ₀ := by
    rw [satisfiesDrudeModalRelation_def]
    have hc1_eq : (c₁ : ℂ) = ((r : ℂ) / 2) ^ 2 := by dsimp [c₁]; push_cast; ring
    have hc3_eq : (c₃ : ℂ) = (r : ℂ) / 2 := by dsimp [c₃]; push_cast; rfl
    have hr_eq : (dampingRate τ : ℂ) = (r : ℂ) := rfl
    have h2z_ne : 2 * z + (r : ℂ) ≠ 0 := by
      intro h0
      apply hs₀_ne
      dsimp [s₀]
      rw [hc3_eq]
      linear_combination h0 / 2
    dsimp [γ₀, s₀]
    rw [hc1_eq, hc3_eq, hr_eq]
    field_simp [hD₀C, hεC, hs₀_ne, h2z_ne]
    ring
  have hDisp : SatisfiesDispersion μ ε ξ₀ s₀ γ₀ := by
    rw [satisfiesDispersion_def]
    have hZ2 : (c₂ : ℂ) = ((μ : ℂ) / (ε : ℂ)) * (D₀ : ℂ) ^ 2 / 4 := by
      dsimp [c₂]; push_cast; ring
    have hOmega4 : (Ω : ℂ) ^ 4 = ((ξ₀ : ℂ) ^ 2 * (D₀ : ℂ) ^ 2) / (4 * (ε : ℂ) ^ 2) := by
      have hξ₀_nn : 0 ≤ ξ₀ := (lt_of_lt_of_le hΞ₀ hξ₀).le
      have hsq : Ω ^ 2 = ξ₀ * D₀ / (2 * ε) := by
        rw [Real.sq_sqrt]; exact div_nonneg (mul_nonneg hξ₀_nn hD₀.le) (by positivity)
      have h4 : Ω ^ 4 = ξ₀ ^ 2 * D₀ ^ 2 / (4 * ε ^ 2) := by
        calc Ω ^ 4 = (Ω ^ 2) ^ 2 := by ring
          _ = (ξ₀ * D₀ / (2 * ε)) ^ 2 := by rw [hsq]
          _ = ξ₀ ^ 2 * D₀ ^ 2 / (4 * ε ^ 2) := by ring
      exact_mod_cast h4
    have hMain : (z ^ 2 - (c₁ : ℂ)) ^ 2 = (Ω : ℂ) ^ 4 + (c₂ : ℂ) * s₀ ^ 2 := by
      have heq := hFixEq
      dsimp [z, s₀]
      linear_combination heq
    dsimp [γ₀]
    rw [mul_pow, neg_sq, hMain, hOmega4, hZ2]
    field_simp [hD₀C, hεC]
    ring
  have hQuart : SatisfiesDrudeQuartic μ ε τ D₀ ξ₀ s₀ :=
    satisfiesDrudeQuartic_of_dispersion_modal hμ hε hD₀.ne' hs₀_ne hDisp hModal
  have hErr : ‖s₀ - (Complex.I * (Real.sqrt (ξ₀ * D₀ / (2 * ε)) : ℂ) +
      ((dampingRate τ / 2 : ℝ) : ℂ))‖ ≤ C * ξ₀ ^ (-1 / 2 : ℝ) := by
    have hs_diff : s₀ - (Complex.I * (Real.sqrt (ξ₀ * D₀ / (2 * ε)) : ℂ) +
        ((dampingRate τ / 2 : ℝ) : ℂ)) = w := by
      dsimp [s₀, z, Ω, c₃, r]; ring
    rw [hs_diff]
    have hξ₀_pos : 0 < ξ₀ := lt_of_lt_of_le hΞ₀ hξ₀
    have hRpow : M / Ω = C * ξ₀ ^ (-1 / 2 : ℝ) := by
      dsimp [C, Ω]
      have hr : ξ₀ ^ (-1 / 2 : ℝ) = (Real.sqrt ξ₀)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hξ₀_pos.le]; norm_num
      have hΩ_eq : Real.sqrt (ξ₀ * D₀ / (2 * ε)) = Real.sqrt ξ₀ / Real.sqrt (2 * ε / D₀) := by
        rw [← Real.sqrt_div hξ₀_pos.le]
        congr 1
        field_simp [hε.ne', hD₀.ne']
      rw [hr, hΩ_eq, div_div_eq_mul_div]
      ring
    rw [← hRpow]
    exact hw_norm
  exact ⟨s₀, γ₀, hγ₀_re, hs₀_im, hDisp, hModal, hQuart, hErr⟩

end Papers.arxiv_2506_11390
