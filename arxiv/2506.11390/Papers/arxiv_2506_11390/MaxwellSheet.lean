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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.NhdsWithin

/-!
# Transverse Magnetic Maxwell Model and System Energy Balance on a Graphene Sheet

This module formalizes Section 2 and Section 2.1 of Fadil Santosa and Tong Shi, *Analysis and
Simulation of Plasmons in Graphene with Time- and Space-dependent Drude Weight*,
`arXiv:2506.11390v1`, under standard Lean axioms.

## Mathematical overview

A flat conductive graphene sheet occupies the line $y = 0$ in two-dimensional space $(x, y) \in
\mathbb{R}^2$, separating two homogeneous dielectric half-spaces $\{y > 0\}$ and $\{y < 0\}$ with
constant permeability $\mu > 0$ and permittivity $\varepsilon > 0$. A transverse magnetic (TM)
electromagnetic field $\mathbf{E} = (E_x, E_y, 0)$, $\mathbf{H} = (0, 0, H_z)$ evolves according
to Maxwell's equations away from $y = 0$, coupled across $y = 0$ by the magnetic jump condition
$\llbracket H_z \rrbracket_{y=0} = j$, tangential electric field continuity
$\llbracket E_x \rrbracket_{y=0} = 0$, and Drude's law $\partial_t j = -\tau^{-1} j + D(x, t)
E_x(x, 0, t)$ with relaxation time $\tau \in [0, \infty]$ and space-time-dependent Drude weight
$D(x, t)$.

## Main declarations

- `Papers.arxiv_2506_11390.dampingRate`, `waveSpeed`, `waveImpedance`, `realSgn`: physical
  damping rate $\tau^{-1}$ (mapping $\tau = \top$ to $0$), bulk wave speed
  $1/\sqrt{\mu\varepsilon}$, bulk wave impedance $\eta = \sqrt{\mu/\varepsilon}$, and real sign
  function $\mathrm{sgn}(y)$.
- `Papers.arxiv_2506_11390.SatisfiesTMMaxwellReal`, `SatisfiesTMMaxwellComplex`: bulk TM Maxwell
  equations away from $y = 0$.
- `Papers.arxiv_2506_11390.HasSheetJumpAt`, `HasContinuousSheetTraceAt`,
  `SatisfiesDrudeReal`, `SatisfiesDrudeComplex`, `SatisfiesGrapheneSheetSystemReal`,
  `SatisfiesGrapheneSheetSystemComplex`: one-sided trace/jump conditions across $y = 0$, Drude's
  constitutive law, full coupled conductive-sheet PDE system, and continuity of $\partial_y H_z$
  across $y = 0$.
- `Papers.arxiv_2506_11390.upperHalfBulkEnergy`, `lowerHalfBulkEnergy`, `bulkEnergy`,
  `sheetEnergy`, `systemEnergy`: electromagnetic half-space/full-plane energies, graphene sheet
  kinetic energy, and total system energy $\mathcal{E}(t)$, together with half-space integration by
  parts, instantaneous and time-integrated energy balance, undamped conservation, damped
  dissipation, and a smooth Gaussian-localized non-vacuity witness.

## Source correspondence

- Schematic geometry and jump conditions: `\label{C2 Problem Setup}` (Figure 1, Section 2).
- Bulk TM Maxwell system for $y \ne 0$: `\label{Maxwell 1}`,
  `\label{Maxwell 3}` (Equations (2.1)–(2.3)).
- Sheet jump conditions, Drude's law, and continuity of $\partial_y H_z$: `\label{Hz jump}`,
  `\label{Drude}` (Equations (2.4)–(2.6) and p. 3, l. 237).
- System energy definition, half-space integration by parts, energy balance, conservation, and
  damping: `\label{Energy Definition}`, `\label{Energy Equation}` (Section 2.1, Equations
  (2.7)–(2.8)).

## Formalization Notes

None in Section 2.1. Note a minor typographical slip in the penultimate display of Section 2.1
(`\label{Energy Equation}`, p. 4, l. 300), where the differential in the second double integral is
printed as `dx` rather than `dxdt`; `systemEnergy_sub_eq` writes the explicit iterated time-space
integral $\int_0^T \int_{\mathbb{R}} \dots \,dx\,dt$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval

namespace Papers.arxiv_2506_11390

/-! ### Physical parameters and sign function -/

/-- Damping rate $\tau^{-1} \ge 0$ associated with a Drude relaxation time $\tau \in [0, \infty]$.
Both $\tau = \top$ (the undamped regime $\tau = \infty$) and $\tau = 0$ map cleanly to $0$. -/
def dampingRate (τ : ℝ≥0∞) : ℝ := (τ⁻¹).toReal

theorem dampingRate_def (τ : ℝ≥0∞) : dampingRate τ = (τ⁻¹).toReal := rfl

@[simp, grind =] theorem dampingRate_top : dampingRate ⊤ = 0 := by simp [dampingRate]

@[simp, grind =] theorem dampingRate_zero : dampingRate 0 = 0 := by simp [dampingRate]

/-- Damping rate is always nonnegative. -/
theorem dampingRate_nonneg (τ : ℝ≥0∞) : 0 ≤ dampingRate τ := ENNReal.toReal_nonneg

@[simp, grind =]
theorem dampingRate_ofReal {t : ℝ} (ht : 0 < t) :
    dampingRate (ENNReal.ofReal t) = 1 / t := by
  rw [dampingRate, ENNReal.toReal_inv, ENNReal.toReal_ofReal ht.le, one_div]

/-- Strict positivity of `dampingRate τ` when $0 < \tau < \infty$. -/
theorem dampingRate_pos {τ : ℝ≥0∞} (hτ0 : τ ≠ 0) (hτtop : τ ≠ ⊤) : 0 < dampingRate τ :=
  ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hτtop) (ENNReal.inv_ne_top.mpr hτ0)

/-- Bulk electromagnetic wave speed $c = 1 / \sqrt{\mu \varepsilon}$. -/
def waveSpeed (μ ε : ℝ) : ℝ := 1 / Real.sqrt (μ * ε)

theorem waveSpeed_def (μ ε : ℝ) : waveSpeed μ ε = 1 / Real.sqrt (μ * ε) := rfl

@[simp, grind =] theorem waveSpeed_one_one : waveSpeed 1 1 = 1 := by simp [waveSpeed]

/-- Positivity of the bulk wave speed for $\mu > 0$ and $\varepsilon > 0$. -/
theorem waveSpeed_pos {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) : 0 < waveSpeed μ ε :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hμ hε))

/-- Bulk electromagnetic wave impedance $\eta = \sqrt{\mu / \varepsilon}$. -/
def waveImpedance (μ ε : ℝ) : ℝ := Real.sqrt (μ / ε)

theorem waveImpedance_def (μ ε : ℝ) : waveImpedance μ ε = Real.sqrt (μ / ε) := rfl

@[simp, grind =] theorem waveImpedance_one_one : waveImpedance 1 1 = 1 := by simp [waveImpedance]

/-- Positivity of the bulk wave impedance for $\mu > 0$ and $\varepsilon > 0$. -/
theorem waveImpedance_pos {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) : 0 < waveImpedance μ ε :=
  Real.sqrt_pos.mpr (div_pos hμ hε)

@[simp, grind =]
theorem waveImpedance_sq {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε) :
    waveImpedance μ ε ^ 2 = μ / ε :=
  Real.sq_sqrt (div_nonneg hμ.le hε)

/-- Real sign function $\mathrm{sgn}(y) \in \{-1, 0, 1\}$ describing the odd vertical profile of
$E_y$ and $H_z$ across the graphene sheet $y = 0$. -/
def realSgn (y : ℝ) : ℝ := if 0 < y then 1 else if y < 0 then -1 else 0

theorem realSgn_def (y : ℝ) : realSgn y = if 0 < y then 1 else if y < 0 then -1 else 0 := rfl

@[simp, grind =]
theorem realSgn_of_pos {y : ℝ} (hy : 0 < y) : realSgn y = 1 := by simp [realSgn, hy]

@[simp, grind =]
theorem realSgn_of_neg {y : ℝ} (hy : y < 0) : realSgn y = -1 := by
  simp [realSgn, not_lt.mpr hy.le, hy]

@[simp, grind =] theorem realSgn_zero : realSgn 0 = 0 := by simp [realSgn]

@[simp, grind =]
theorem realSgn_neg (y : ℝ) : realSgn (-y) = -realSgn y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp [realSgn_of_pos (neg_pos.mpr hy), realSgn_of_neg hy]
  · simp
  · simp [realSgn_of_neg (neg_lt_zero.mpr hy), realSgn_of_pos hy]

@[simp, grind =]
theorem realSgn_sq_of_ne_zero {y : ℝ} (hy : y ≠ 0) : realSgn y ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · simp [realSgn_of_neg hlt]
  · simp [realSgn_of_pos hgt]

@[simp, grind =]
theorem realSgn_mul_self_of_ne_zero {y : ℝ} (hy : y ≠ 0) : realSgn y * realSgn y = 1 := by
  simpa [sq] using realSgn_sq_of_ne_zero hy

/-- Away from $y = 0$, `realSgn` is locally constant and therefore has derivative $0$. -/
theorem hasDerivAt_realSgn_of_ne_zero {y : ℝ} (hy : y ≠ 0) : HasDerivAt realSgn 0 y := by
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · refine (hasDerivAt_const y (-1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with z hz using realSgn_of_neg hz
  · refine (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with z hz using realSgn_of_pos hz

/-- Away from $y = 0$, $|y|$ has derivative `realSgn y`. -/
theorem hasDerivAt_abs_of_ne_zero {y : ℝ} (hy : y ≠ 0) : HasDerivAt abs (realSgn y) y := by
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · rw [realSgn_of_neg hlt]
    refine (hasDerivAt_neg y).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with z hz using abs_of_neg hz
  · rw [realSgn_of_pos hgt]
    refine (hasDerivAt_id y).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with z hz using abs_of_pos hz

/-! ### Bulk TM Maxwell equations, interface jump conditions, and Drude's law -/

/-- Real-valued transverse magnetic (TM) Maxwell equations away from the graphene sheet ($y \ne 0$):
$\mu \partial_t H_z = \partial_y E_x - \partial_x E_y$,
$\varepsilon \partial_t E_x = \partial_y H_z$, and
$\varepsilon \partial_t E_y = -\partial_x H_z$. -/
def SatisfiesTMMaxwellReal (μ ε : ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ, y ≠ 0 →
    μ * deriv (fun t' ↦ Hz x y t') t =
        deriv (fun y' ↦ Ex x y' t) y - deriv (fun x' ↦ Ey x' y t) x ∧
      ε * deriv (fun t' ↦ Ex x y t') t = deriv (fun y' ↦ Hz x y' t) y ∧
      ε * deriv (fun t' ↦ Ey x y t') t = -deriv (fun x' ↦ Hz x' y t) x

theorem satisfiesTMMaxwellReal_def (μ ε : ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesTMMaxwellReal μ ε Ex Ey Hz ↔
      ∀ x y t : ℝ, y ≠ 0 →
        μ * deriv (fun t' ↦ Hz x y t') t =
            deriv (fun y' ↦ Ex x y' t) y - deriv (fun x' ↦ Ey x' y t) x ∧
          ε * deriv (fun t' ↦ Ex x y t') t = deriv (fun y' ↦ Hz x y' t) y ∧
          ε * deriv (fun t' ↦ Ey x y t') t = -deriv (fun x' ↦ Hz x' y t) x := Iff.rfl

/-- Complex-valued transverse magnetic (TM) Maxwell equations away from the graphene sheet
($y \ne 0$). -/
def SatisfiesTMMaxwellComplex (μ ε : ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∀ x y t : ℝ, y ≠ 0 →
    (μ : ℂ) * deriv (fun t' ↦ Hz x y t') t =
        deriv (fun y' ↦ Ex x y' t) y - deriv (fun x' ↦ Ey x' y t) x ∧
      (ε : ℂ) * deriv (fun t' ↦ Ex x y t') t = deriv (fun y' ↦ Hz x y' t) y ∧
      (ε : ℂ) * deriv (fun t' ↦ Ey x y t') t = -deriv (fun x' ↦ Hz x' y t) x

theorem satisfiesTMMaxwellComplex_def (μ ε : ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℂ) :
    SatisfiesTMMaxwellComplex μ ε Ex Ey Hz ↔
      ∀ x y t : ℝ, y ≠ 0 →
        (μ : ℂ) * deriv (fun t' ↦ Hz x y t') t =
            deriv (fun y' ↦ Ex x y' t) y - deriv (fun x' ↦ Ey x' y t) x ∧
          (ε : ℂ) * deriv (fun t' ↦ Ex x y t') t = deriv (fun y' ↦ Hz x y' t) y ∧
          (ε : ℂ) * deriv (fun t' ↦ Ey x y t') t = -deriv (fun x' ↦ Hz x' y t) x := Iff.rfl

/-- One-sided jump condition $\llbracket F \rrbracket_{y=0}(x, t) = F(x, 0^+, t) - F(x, 0^-, t) =
\mathrm{jumpVal}$ across the conductive sheet $y = 0$. -/
def HasSheetJumpAt {α : Type*} [TopologicalSpace α] [Sub α]
    (F : ℝ → ℝ → ℝ → α) (x t : ℝ) (jumpVal : α) : Prop :=
  ∃ Fplus Fminus : α,
    Tendsto (fun y ↦ F x y t) (nhdsWithin 0 (Ioi 0)) (𝓝 Fplus) ∧
      Tendsto (fun y ↦ F x y t) (nhdsWithin 0 (Iio 0)) (𝓝 Fminus) ∧
      Fplus - Fminus = jumpVal

theorem hasSheetJumpAt_def {α : Type*} [TopologicalSpace α] [Sub α]
    (F : ℝ → ℝ → ℝ → α) (x t : ℝ) (jumpVal : α) :
    HasSheetJumpAt F x t jumpVal ↔
      ∃ Fplus Fminus : α,
        Tendsto (fun y ↦ F x y t) (nhdsWithin 0 (Ioi 0)) (𝓝 Fplus) ∧
          Tendsto (fun y ↦ F x y t) (nhdsWithin 0 (Iio 0)) (𝓝 Fminus) ∧
          Fplus - Fminus = jumpVal := Iff.rfl

/-- Two-sided trace continuity across the graphene sheet $y = 0$, asserting that both one-sided
limits $y \to 0^+$ and $y \to 0^-$ exist and equal `traceVal`. -/
def HasContinuousSheetTraceAt {α : Type*} [TopologicalSpace α]
    (F : ℝ → ℝ → ℝ → α) (x t : ℝ) (traceVal : α) : Prop :=
  Tendsto (fun y ↦ F x y t) (nhdsWithin 0 (Ioi 0)) (𝓝 traceVal) ∧
    Tendsto (fun y ↦ F x y t) (nhdsWithin 0 (Iio 0)) (𝓝 traceVal)

theorem hasContinuousSheetTraceAt_def {α : Type*} [TopologicalSpace α]
    (F : ℝ → ℝ → ℝ → α) (x t : ℝ) (traceVal : α) :
    HasContinuousSheetTraceAt F x t traceVal ↔
      Tendsto (fun y ↦ F x y t) (nhdsWithin 0 (Ioi 0)) (𝓝 traceVal) ∧
        Tendsto (fun y ↦ F x y t) (nhdsWithin 0 (Iio 0)) (𝓝 traceVal) := Iff.rfl

/-- Any field with a continuous sheet trace at $(x, t)$ has zero jump across $y = 0$. -/
theorem hasSheetJumpAt_zero_of_hasContinuousSheetTraceAt {α : Type*} [TopologicalSpace α]
    [AddGroup α] {F : ℝ → ℝ → ℝ → α} {x t : ℝ} {traceVal : α}
    (h : HasContinuousSheetTraceAt F x t traceVal) :
    HasSheetJumpAt F x t 0 :=
  ⟨traceVal, traceVal, h.1, h.2, sub_self traceVal⟩

/-- Real-valued Drude constitutive law on the graphene sheet:
$\partial_t j(x, t) = -\tau^{-1} j(x, t) + D(x, t) E_x(x, 0, t)$. -/
def SatisfiesDrudeReal (τ : ℝ≥0∞) (D ExSheet j : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, deriv (fun t' ↦ j x t') t = -dampingRate τ * j x t + D x t * ExSheet x t

theorem satisfiesDrudeReal_def (τ : ℝ≥0∞) (D ExSheet j : ℝ → ℝ → ℝ) :
    SatisfiesDrudeReal τ D ExSheet j ↔
      ∀ x t : ℝ, deriv (fun t' ↦ j x t') t = -dampingRate τ * j x t + D x t * ExSheet x t :=
  Iff.rfl

/-- Complex-valued Drude constitutive law on the graphene sheet with real relaxation time $\tau$
and real Drude weight $D(x, t)$. -/
def SatisfiesDrudeComplex (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ) (ExSheet j : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, deriv (fun t' ↦ j x t') t = -(dampingRate τ : ℂ) * j x t + (D x t : ℂ) * ExSheet x t

theorem satisfiesDrudeComplex_def (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ) (ExSheet j : ℝ → ℝ → ℂ) :
    SatisfiesDrudeComplex τ D ExSheet j ↔
      ∀ x t : ℝ,
        deriv (fun t' ↦ j x t') t = -(dampingRate τ : ℂ) * j x t + (D x t : ℂ) * ExSheet x t :=
  Iff.rfl

/-- Complete real-valued TM Maxwell–Drude conductive-sheet system. -/
def SatisfiesGrapheneSheetSystemReal (μ ε : ℝ) (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ)
    (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) (j : ℝ → ℝ → ℝ) : Prop :=
  SatisfiesTMMaxwellReal μ ε Ex Ey Hz ∧
    (∀ x t : ℝ, HasSheetJumpAt Hz x t (j x t)) ∧
    (∀ x t : ℝ, HasContinuousSheetTraceAt Ex x t (Ex x 0 t)) ∧
    SatisfiesDrudeReal τ D (fun x t ↦ Ex x 0 t) j

theorem satisfiesGrapheneSheetSystemReal_def (μ ε : ℝ) (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ)
    (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) (j : ℝ → ℝ → ℝ) :
    SatisfiesGrapheneSheetSystemReal μ ε τ D Ex Ey Hz j ↔
      SatisfiesTMMaxwellReal μ ε Ex Ey Hz ∧
        (∀ x t : ℝ, HasSheetJumpAt Hz x t (j x t)) ∧
        (∀ x t : ℝ, HasContinuousSheetTraceAt Ex x t (Ex x 0 t)) ∧
        SatisfiesDrudeReal τ D (fun x t ↦ Ex x 0 t) j := Iff.rfl

/-- Complete complex-valued TM Maxwell–Drude conductive-sheet system. -/
def SatisfiesGrapheneSheetSystemComplex (μ ε : ℝ) (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ)
    (Ex Ey Hz : ℝ → ℝ → ℝ → ℂ) (j : ℝ → ℝ → ℂ) : Prop :=
  SatisfiesTMMaxwellComplex μ ε Ex Ey Hz ∧
    (∀ x t : ℝ, HasSheetJumpAt Hz x t (j x t)) ∧
    (∀ x t : ℝ, HasContinuousSheetTraceAt Ex x t (Ex x 0 t)) ∧
    SatisfiesDrudeComplex τ D (fun x t ↦ Ex x 0 t) j

theorem satisfiesGrapheneSheetSystemComplex_def (μ ε : ℝ) (τ : ℝ≥0∞) (D : ℝ → ℝ → ℝ)
    (Ex Ey Hz : ℝ → ℝ → ℝ → ℂ) (j : ℝ → ℝ → ℂ) :
    SatisfiesGrapheneSheetSystemComplex μ ε τ D Ex Ey Hz j ↔
      SatisfiesTMMaxwellComplex μ ε Ex Ey Hz ∧
        (∀ x t : ℝ, HasSheetJumpAt Hz x t (j x t)) ∧
        (∀ x t : ℝ, HasContinuousSheetTraceAt Ex x t (Ex x 0 t)) ∧
        SatisfiesDrudeComplex τ D (fun x t ↦ Ex x 0 t) j := Iff.rfl

/-- Continuity of $\partial_y H_z$ across $y = 0$ (real fields): since $\partial_y H_z =
\varepsilon \partial_t E_x$ for $y \ne 0$, continuity of the one-sided traces of $\partial_t E_x$
across $y = 0$ implies $\partial_y H_z(x, 0^\pm, t) = \varepsilon \partial_t E_x(x, 0, t)$. -/
theorem hasContinuousSheetTraceAt_deriv_Hz_real {μ ε : ℝ} {Ex Ey Hz : ℝ → ℝ → ℝ → ℝ}
    (hMax : SatisfiesTMMaxwellReal μ ε Ex Ey Hz) {x t : ℝ}
    (hEx_dt : HasContinuousSheetTraceAt (fun x' y' t' ↦ deriv (fun s ↦ Ex x' y' s) t')
      x t (deriv (fun s ↦ Ex x 0 s) t)) :
    HasContinuousSheetTraceAt (fun x' y' t' ↦ deriv (fun y'' ↦ Hz x' y'' t') y')
      x t (ε * deriv (fun s ↦ Ex x 0 s) t) := by
  refine ⟨(hEx_dt.1.const_mul ε).congr' ?_, (hEx_dt.2.const_mul ε).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy using (hMax x y t (ne_of_gt hy)).2.1
  · filter_upwards [self_mem_nhdsWithin] with y hy using (hMax x y t (ne_of_lt hy)).2.1

/-- Zero jump $\llbracket \partial_y H_z \rrbracket_{y=0} = 0$ for real TM Maxwell solutions whose
tangential electric time derivative is continuous across $y = 0$. -/
theorem hasSheetJumpAt_deriv_Hz_zero_real {μ ε : ℝ} {Ex Ey Hz : ℝ → ℝ → ℝ → ℝ}
    (hMax : SatisfiesTMMaxwellReal μ ε Ex Ey Hz) {x t : ℝ}
    (hEx_dt : HasContinuousSheetTraceAt (fun x' y' t' ↦ deriv (fun s ↦ Ex x' y' s) t')
      x t (deriv (fun s ↦ Ex x 0 s) t)) :
    HasSheetJumpAt (fun x' y' t' ↦ deriv (fun y'' ↦ Hz x' y'' t') y') x t 0 :=
  hasSheetJumpAt_zero_of_hasContinuousSheetTraceAt
    (hasContinuousSheetTraceAt_deriv_Hz_real hMax hEx_dt)

/-- Continuity of $\partial_y H_z$ across $y = 0$ (complex fields). -/
theorem hasContinuousSheetTraceAt_deriv_Hz_complex {μ ε : ℝ} {Ex Ey Hz : ℝ → ℝ → ℝ → ℂ}
    (hMax : SatisfiesTMMaxwellComplex μ ε Ex Ey Hz) {x t : ℝ}
    (hEx_dt : HasContinuousSheetTraceAt (fun x' y' t' ↦ deriv (fun s ↦ Ex x' y' s) t')
      x t (deriv (fun s ↦ Ex x 0 s) t)) :
    HasContinuousSheetTraceAt (fun x' y' t' ↦ deriv (fun y'' ↦ Hz x' y'' t') y')
      x t ((ε : ℂ) * deriv (fun s ↦ Ex x 0 s) t) := by
  refine ⟨(hEx_dt.1.const_mul (ε : ℂ)).congr' ?_, (hEx_dt.2.const_mul (ε : ℂ)).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy using (hMax x y t (ne_of_gt hy)).2.1
  · filter_upwards [self_mem_nhdsWithin] with y hy using (hMax x y t (ne_of_lt hy)).2.1

/-- Taking real parts of a differentiable complex solution of the graphene sheet system produces a
real solution of `SatisfiesGrapheneSheetSystemReal`. -/
theorem SatisfiesGrapheneSheetSystemComplex.re {μ ε : ℝ} {τ : ℝ≥0∞} {D : ℝ → ℝ → ℝ}
    {Ex Ey Hz : ℝ → ℝ → ℝ → ℂ} {j : ℝ → ℝ → ℂ}
    (hSys : SatisfiesGrapheneSheetSystemComplex μ ε τ D Ex Ey Hz j)
    (hDiffHz_t : ∀ x y t, y ≠ 0 → DifferentiableAt ℝ (fun t' ↦ Hz x y t') t)
    (hDiffEx_y : ∀ x y t, y ≠ 0 → DifferentiableAt ℝ (fun y' ↦ Ex x y' t) y)
    (hDiffEy_x : ∀ x y t, y ≠ 0 → DifferentiableAt ℝ (fun x' ↦ Ey x' y t) x)
    (hDiffEx_t : ∀ x y t, y ≠ 0 → DifferentiableAt ℝ (fun t' ↦ Ex x y t') t)
    (hDiffHz_y : ∀ x y t, y ≠ 0 → DifferentiableAt ℝ (fun y' ↦ Hz x y' t) y)
    (hDiffEy_t : ∀ x y t, y ≠ 0 → DifferentiableAt ℝ (fun t' ↦ Ey x y t') t)
    (hDiffHz_x : ∀ x y t, y ≠ 0 → DifferentiableAt ℝ (fun x' ↦ Hz x' y t) x)
    (hDiffJ_t : ∀ x t, DifferentiableAt ℝ (fun t' ↦ j x t') t) :
    SatisfiesGrapheneSheetSystemReal μ ε τ D
      (fun x y t ↦ (Ex x y t).re) (fun x y t ↦ (Ey x y t).re)
      (fun x y t ↦ (Hz x y t).re) (fun x t ↦ (j x t).re) := by
  have re_deriv : ∀ {f : ℝ → ℂ} {s : ℝ}, DifferentiableAt ℝ f s →
      deriv (fun s' ↦ (f s').re) s = (deriv f s).re := fun hf ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hf.hasDerivAt).deriv
  rcases hSys with ⟨hMax, hJump, hTrace, hDrude⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y t hy
    obtain ⟨h1, h2, h3⟩ := hMax x y t hy
    refine ⟨?_, ?_, ?_⟩
    · rw [re_deriv (hDiffHz_t x y t hy), re_deriv (hDiffEx_y x y t hy),
        re_deriv (hDiffEy_x x y t hy)]
      simpa [Complex.mul_re, Complex.sub_re] using congrArg Complex.re h1
    · rw [re_deriv (hDiffEx_t x y t hy), re_deriv (hDiffHz_y x y t hy)]
      simpa [Complex.mul_re] using congrArg Complex.re h2
    · rw [re_deriv (hDiffEy_t x y t hy), re_deriv (hDiffHz_x x y t hy)]
      simpa [Complex.mul_re, Complex.neg_re] using congrArg Complex.re h3
  · intro x t
    obtain ⟨Hzp, Hzm, hp, hm, hsub⟩ := hJump x t
    refine ⟨Hzp.re, Hzm.re, (Complex.continuous_re.tendsto _).comp hp,
      (Complex.continuous_re.tendsto _).comp hm, ?_⟩
    simpa [Complex.sub_re] using congrArg Complex.re hsub
  · intro x t
    obtain ⟨hp, hm⟩ := hTrace x t
    exact ⟨(Complex.continuous_re.tendsto _).comp hp, (Complex.continuous_re.tendsto _).comp hm⟩
  · intro x t
    rw [re_deriv (hDiffJ_t x t)]
    simpa [Complex.add_re, Complex.mul_re, Complex.neg_re] using congrArg Complex.re (hDrude x t)

/-! ### Section 2.1: Electromagnetic and Drude sheet energy balance -/

/-- Pointwise bulk electromagnetic energy density
$\frac{1}{2}\mu H_z^2 + \frac{1}{2}\varepsilon E_x^2 + \frac{1}{2}\varepsilon E_y^2$. -/
def bulkEnergyDensity (μ ε : ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (1 / 2) * μ * (Hz x y t) ^ 2 + (1 / 2) * ε * (Ex x y t) ^ 2 + (1 / 2) * ε * (Ey x y t) ^ 2

theorem bulkEnergyDensity_def (μ ε : ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    bulkEnergyDensity μ ε Ex Ey Hz x y t =
      (1 / 2) * μ * (Hz x y t) ^ 2 + (1 / 2) * ε * (Ex x y t) ^ 2 +
        (1 / 2) * ε * (Ey x y t) ^ 2 := rfl

/-- Electromagnetic energy in the upper half-space $\{y > 0\}$ at time $t$. -/
def upperHalfBulkEnergy (μ ε : ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, ∫ y in Ioi (0 : ℝ),
    ((1 / 2) * μ * (Hz x y t) ^ 2 + (1 / 2) * ε * (Ex x y t) ^ 2 + (1 / 2) * ε * (Ey x y t) ^ 2)

theorem upperHalfBulkEnergy_def (μ ε : ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    upperHalfBulkEnergy μ ε Ex Ey Hz t =
      ∫ x : ℝ, ∫ y in Ioi (0 : ℝ),
        ((1 / 2) * μ * (Hz x y t) ^ 2 + (1 / 2) * ε * (Ex x y t) ^ 2 +
          (1 / 2) * ε * (Ey x y t) ^ 2) := rfl

/-- Electromagnetic energy in the lower half-space $\{y < 0\}$ at time $t$. -/
def lowerHalfBulkEnergy (μ ε : ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, ∫ y in Iio (0 : ℝ),
    ((1 / 2) * μ * (Hz x y t) ^ 2 + (1 / 2) * ε * (Ex x y t) ^ 2 + (1 / 2) * ε * (Ey x y t) ^ 2)

theorem lowerHalfBulkEnergy_def (μ ε : ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    lowerHalfBulkEnergy μ ε Ex Ey Hz t =
      ∫ x : ℝ, ∫ y in Iio (0 : ℝ),
        ((1 / 2) * μ * (Hz x y t) ^ 2 + (1 / 2) * ε * (Ex x y t) ^ 2 +
          (1 / 2) * ε * (Ey x y t) ^ 2) := rfl

/-- Total bulk electromagnetic energy away from the graphene sheet. -/
def bulkEnergy (μ ε : ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  upperHalfBulkEnergy μ ε Ex Ey Hz t + lowerHalfBulkEnergy μ ε Ex Ey Hz t

theorem bulkEnergy_def (μ ε : ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    bulkEnergy μ ε Ex Ey Hz t =
      upperHalfBulkEnergy μ ε Ex Ey Hz t + lowerHalfBulkEnergy μ ε Ex Ey Hz t := rfl

/-- Energy stored in the charge carriers on the graphene sheet at time $t$:
$\int_{\mathbb{R}} \frac{1}{2 D(x, t)} j(x, t)^2 \, dx$. -/
def sheetEnergy (D j : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, (1 / (2 * D x t)) * (j x t) ^ 2

theorem sheetEnergy_def (D j : ℝ → ℝ → ℝ) (t : ℝ) :
    sheetEnergy D j t = ∫ x : ℝ, (1 / (2 * D x t)) * (j x t) ^ 2 := rfl

/-- Total energy $\mathcal{E}(t)$ of the coupled Maxwell–graphene system at time $t$. -/
def systemEnergy (μ ε : ℝ) (D : ℝ → ℝ → ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ)
    (j : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  bulkEnergy μ ε Ex Ey Hz t + sheetEnergy D j t

theorem systemEnergy_def (μ ε : ℝ) (D : ℝ → ℝ → ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ)
    (j : ℝ → ℝ → ℝ) (t : ℝ) :
    systemEnergy μ ε D Ex Ey Hz j t = bulkEnergy μ ε Ex Ey Hz t + sheetEnergy D j t := rfl

/-- Since $\{y = 0\}$ has one-dimensional Lebesgue measure zero in vertical slices, `bulkEnergy`
equals the iterated full-plane integral whenever the slices are integrable. -/
theorem bulkEnergy_eq_iteratedIntegral (μ ε : ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (hSlice : ∀ x : ℝ, Integrable (fun y ↦ bulkEnergyDensity μ ε Ex Ey Hz x y t))
    (hUpper : Integrable (fun x ↦ ∫ y in Ioi (0 : ℝ), bulkEnergyDensity μ ε Ex Ey Hz x y t))
    (hLower : Integrable (fun x ↦ ∫ y in Iio (0 : ℝ), bulkEnergyDensity μ ε Ex Ey Hz x y t)) :
    bulkEnergy μ ε Ex Ey Hz t =
      ∫ x : ℝ, ∫ y : ℝ,
        ((1 / 2) * μ * (Hz x y t) ^ 2 + (1 / 2) * ε * (Ex x y t) ^ 2 +
          (1 / 2) * ε * (Ey x y t) ^ 2) := by
  rw [bulkEnergy, upperHalfBulkEnergy, lowerHalfBulkEnergy]
  change (∫ x : ℝ, ∫ y in Ioi (0 : ℝ), bulkEnergyDensity μ ε Ex Ey Hz x y t) +
      (∫ x : ℝ, ∫ y in Iio (0 : ℝ), bulkEnergyDensity μ ε Ex Ey Hz x y t) =
    ∫ x : ℝ, ∫ y : ℝ, bulkEnergyDensity μ ε Ex Ey Hz x y t
  rw [← integral_add hUpper hLower]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change (∫ y in Ioi (0 : ℝ), bulkEnergyDensity μ ε Ex Ey Hz x y t) +
      (∫ y in Iio (0 : ℝ), bulkEnergyDensity μ ε Ex Ey Hz x y t) =
    ∫ y : ℝ, bulkEnergyDensity μ ε Ex Ey Hz x y t
  rw [add_comm, ← integral_Iic_eq_integral_Iio,
    ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hSlice x).integrableOn (hSlice x).integrableOn,
    Iic_union_Ioi, setIntegral_univ]

/-- Product-measure form $\int_{\mathbb{R}^2} \dots \, d(x, y)$ of `bulkEnergy` under product
integrability on $\mathbb{R} \times \mathbb{R}$. -/
theorem bulkEnergy_eq_integral_prod (μ ε : ℝ) (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (hInt : Integrable (fun p : ℝ × ℝ ↦ bulkEnergyDensity μ ε Ex Ey Hz p.1 p.2 t)
      (volume.prod volume)) :
    bulkEnergy μ ε Ex Ey Hz t =
      ∫ p : ℝ × ℝ, bulkEnergyDensity μ ε Ex Ey Hz p.1 p.2 t ∂(volume.prod volume) := by
  have hUpper : Integrable (fun x ↦ ∫ y in Ioi (0 : ℝ), bulkEnergyDensity μ ε Ex Ey Hz x y t) := by
    have hI : Integrable (fun p : ℝ × ℝ ↦
        (Ioi (0 : ℝ)).indicator (fun y ↦ bulkEnergyDensity μ ε Ex Ey Hz p.1 y t) p.2)
        (volume.prod volume) := by
      refine (hInt.indicator (MeasurableSet.univ.prod (measurableSet_Ioi (a := (0 : ℝ))))).congr ?_
      filter_upwards with p
      by_cases hp : p.2 ∈ Ioi (0 : ℝ) <;> simp [Set.indicator, hp]
    simpa [integral_indicator measurableSet_Ioi] using hI.integral_prod_left
  have hLower : Integrable (fun x ↦ ∫ y in Iio (0 : ℝ), bulkEnergyDensity μ ε Ex Ey Hz x y t) := by
    have hI : Integrable (fun p : ℝ × ℝ ↦
        (Iio (0 : ℝ)).indicator (fun y ↦ bulkEnergyDensity μ ε Ex Ey Hz p.1 y t) p.2)
        (volume.prod volume) := by
      refine (hInt.indicator (MeasurableSet.univ.prod (measurableSet_Iio (a := (0 : ℝ))))).congr ?_
      filter_upwards with p
      by_cases hp : p.2 ∈ Iio (0 : ℝ) <;> simp [Set.indicator, hp]
    simpa [integral_indicator measurableSet_Iio] using hI.integral_prod_left
  have hAE : ∀ᵐ x : ℝ, Integrable (fun y ↦ bulkEnergyDensity μ ε Ex Ey Hz x y t) :=
    hInt.prod_right_ae
  rw [integral_prod _ hInt, bulkEnergy, upperHalfBulkEnergy, lowerHalfBulkEnergy]
  change (∫ x : ℝ, ∫ y in Ioi (0 : ℝ), bulkEnergyDensity μ ε Ex Ey Hz x y t) +
      (∫ x : ℝ, ∫ y in Iio (0 : ℝ), bulkEnergyDensity μ ε Ex Ey Hz x y t) =
    ∫ x : ℝ, ∫ y : ℝ, bulkEnergyDensity μ ε Ex Ey Hz x y t
  rw [← integral_add hUpper hLower]
  refine integral_congr_ae (hAE.mono fun x hx ↦ ?_)
  change (∫ y in Ioi (0 : ℝ), bulkEnergyDensity μ ε Ex Ey Hz x y t) +
      (∫ y in Iio (0 : ℝ), bulkEnergyDensity μ ε Ex Ey Hz x y t) =
    ∫ y : ℝ, bulkEnergyDensity μ ε Ex Ey Hz x y t
  rw [add_comm, ← integral_Iic_eq_integral_Iio,
    ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hx.integrableOn hx.integrableOn,
    Iic_union_Ioi, setIntegral_univ]

/-- Nonnegativity of `bulkEnergy` when $\mu \ge 0$ and $\varepsilon \ge 0$. -/
theorem bulkEnergy_nonneg {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 ≤ ε)
    (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ bulkEnergy μ ε Ex Ey Hz t := by
  rw [bulkEnergy, upperHalfBulkEnergy, lowerHalfBulkEnergy]
  refine add_nonneg (integral_nonneg fun x ↦ setIntegral_nonneg measurableSet_Ioi fun y _ ↦ ?_)
    (integral_nonneg fun x ↦ setIntegral_nonneg measurableSet_Iio fun y _ ↦ ?_) <;> positivity

private lemma tendsto_zero_atTop_of_hasDerivAt_Ioi {g g' : ℝ → ℝ}
    (hderiv : ∀ y > 0, HasDerivAt g (g' y) y)
    (hg : IntegrableOn g (Ioi 0)) (hg' : IntegrableOn g' (Ioi 0)) :
    Tendsto g atTop (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := 1) (fun y (hy : 1 < y) ↦ hderiv y (lt_trans zero_lt_one hy))
    (hg'.mono_set (Ioi_subset_Ioi zero_le_one)) (hg.mono_set (Ioi_subset_Ioi zero_le_one))

private lemma tendsto_zero_atBot_of_hasDerivAt_Iio {g g' : ℝ → ℝ}
    (hderiv : ∀ y < 0, HasDerivAt g (g' y) y)
    (hg : IntegrableOn g (Iio 0)) (hg' : IntegrableOn g' (Iio 0)) :
    Tendsto g atBot (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (a := -1) (fun y (hy : y ≤ -1) ↦ hderiv y (lt_of_le_of_lt hy (by norm_num)))
    (hg'.mono_set fun y (hy : y ≤ -1) ↦ lt_of_le_of_lt hy (by norm_num))
    (hg.mono_set fun y (hy : y ≤ -1) ↦ lt_of_le_of_lt hy (by norm_num))

private lemma hasDerivAt_sq_real {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun s ↦ (f s) ^ 2) (2 * f t * deriv f t) t := by
  have hp : HasDerivAt (fun s ↦ f s * f s) (deriv f t * f t + f t * deriv f t) t :=
    hf.hasDerivAt.mul hf.hasDerivAt
  have heq : (fun s ↦ (f s) ^ 2) = fun s ↦ f s * f s := funext fun s ↦ sq (f s)
  rw [heq]
  exact hp.congr_deriv (by ring)

/-- One-dimensional integration by parts on $(0, \infty)$ with a right-hand trace at $0^+$. -/
theorem integral_Ioi_deriv_mul_eq_neg_trace_sub {f h : ℝ → ℝ} {f0 h0 : ℝ}
    (hf0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (𝓝 f0))
    (hh0 : Tendsto h (nhdsWithin 0 (Ioi 0)) (𝓝 h0))
    (hf : ∀ y > 0, DifferentiableAt ℝ f y) (hh : ∀ y > 0, DifferentiableAt ℝ h y)
    (hfh_int : IntegrableOn (fun y ↦ f y * h y) (Ioi 0))
    (hf'h_int : IntegrableOn (fun y ↦ deriv f y * h y) (Ioi 0))
    (hfh'_int : IntegrableOn (fun y ↦ f y * deriv h y) (Ioi 0)) :
    ∫ y in Ioi (0 : ℝ), deriv f y * h y =
      -f0 * h0 - ∫ y in Ioi (0 : ℝ), f y * deriv h y := by
  let g : ℝ → ℝ := fun y ↦ if y = 0 then f0 * h0 else f y * h y
  let g' : ℝ → ℝ := fun y ↦ deriv f y * h y + f y * deriv h y
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
    rw [ContinuousWithinAt, ← insert_Ioi, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds g 0, ?_⟩
    simp only [g, ↓reduceIte]
    refine (hf0.mul hh0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [ne_of_gt hy]
  have hg_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt g (g' y) y := fun y hy ↦ by
    refine ((hf y hy).hasDerivAt.mul (hh y hy).hasDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz
    simp [g, ne_of_gt hz]
  have hg'_int : IntegrableOn g' (Ioi 0) := hf'h_int.add hfh'_int
  have hg_int : IntegrableOn g (Ioi 0) :=
    hfh_int.congr_fun (fun y hy ↦ by simp [g, ne_of_gt hy]) measurableSet_Ioi
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int
    (tendsto_zero_atTop_of_hasDerivAt_Ioi hg_deriv hg_int hg'_int)
  simp only [g, ↓reduceIte, zero_sub] at hFTC
  rw [integral_add hf'h_int hfh'_int] at hFTC
  linarith

/-- One-dimensional integration by parts on $(-\infty, 0)$ with a left-hand trace at $0^-$. -/
theorem integral_Iio_deriv_mul_eq_trace_sub {f h : ℝ → ℝ} {f0 h0 : ℝ}
    (hf0 : Tendsto f (nhdsWithin 0 (Iio 0)) (𝓝 f0))
    (hh0 : Tendsto h (nhdsWithin 0 (Iio 0)) (𝓝 h0))
    (hf : ∀ y < 0, DifferentiableAt ℝ f y) (hh : ∀ y < 0, DifferentiableAt ℝ h y)
    (hfh_int : IntegrableOn (fun y ↦ f y * h y) (Iio 0))
    (hf'h_int : IntegrableOn (fun y ↦ deriv f y * h y) (Iio 0))
    (hfh'_int : IntegrableOn (fun y ↦ f y * deriv h y) (Iio 0)) :
    ∫ y in Iio (0 : ℝ), deriv f y * h y =
      f0 * h0 - ∫ y in Iio (0 : ℝ), f y * deriv h y := by
  let g : ℝ → ℝ := fun y ↦ if y = 0 then f0 * h0 else f y * h y
  let g' : ℝ → ℝ := fun y ↦ deriv f y * h y + f y * deriv h y
  have hg_cont : ContinuousWithinAt g (Iic 0) 0 := by
    rw [ContinuousWithinAt, ← insert_Iio, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds g 0, ?_⟩
    simp only [g, ↓reduceIte]
    refine (hf0.mul hh0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [ne_of_lt hy]
  have hg_deriv : ∀ y ∈ Iio (0 : ℝ), HasDerivAt g (g' y) y := fun y hy ↦ by
    refine ((hf y hy).hasDerivAt.mul (hh y hy).hasDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy] with z hz
    simp [g, ne_of_lt hz]
  have hg'_int_io : IntegrableOn g' (Iio 0) := hf'h_int.add hfh'_int
  have hg'_int_ic : IntegrableOn g' (Iic 0) :=
    (integrableOn_Iic_iff_integrableOn_Iio (by simp)).mpr hg'_int_io
  have hg_int_io : IntegrableOn g (Iio 0) :=
    hfh_int.congr_fun (fun y hy ↦ by simp [g, ne_of_lt hy]) measurableSet_Iio
  have hFTC := integral_Iic_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int_ic
    (tendsto_zero_atBot_of_hasDerivAt_Iio hg_deriv hg_int_io hg'_int_io)
  rw [integral_Iic_eq_integral_Iio] at hFTC
  simp only [g, ↓reduceIte, sub_zero] at hFTC
  rw [integral_add hf'h_int hfh'_int] at hFTC
  linarith

/-- Upper half-space magnetic power identity obtained by multiplying the first TM Maxwell equation
by $H_z$ and integrating by parts in $y$ over $(0, \infty)$. -/
theorem upperHalf_magnetic_power_identity {μ ε : ℝ} {Ex Ey Hz : ℝ → ℝ → ℝ → ℝ}
    (hMax : SatisfiesTMMaxwellReal μ ε Ex Ey Hz) {t : ℝ} (Hzplus : ℝ → ℝ)
    (hHz_plus : ∀ x : ℝ, Tendsto (fun y ↦ Hz x y t) (nhdsWithin 0 (Ioi 0)) (𝓝 (Hzplus x)))
    (hEx_trace : ∀ x : ℝ, HasContinuousSheetTraceAt Ex x t (Ex x 0 t))
    (hDiffEx_y : ∀ x y : ℝ, 0 < y → DifferentiableAt ℝ (fun y' ↦ Ex x y' t) y)
    (hDiffHz_y : ∀ x y : ℝ, 0 < y → DifferentiableAt ℝ (fun y' ↦ Hz x y' t) y)
    (hExHz_y : ∀ x : ℝ, IntegrableOn (fun y ↦ Ex x y t * Hz x y t) (Ioi 0))
    (hdExHz_y : ∀ x : ℝ, IntegrableOn (fun y ↦ deriv (fun y' ↦ Ex x y' t) y * Hz x y t) (Ioi 0))
    (hExdHz_y : ∀ x : ℝ, IntegrableOn (fun y ↦ Ex x y t * deriv (fun y' ↦ Hz x y' t) y) (Ioi 0))
    (hdEyHz_y : ∀ x : ℝ, IntegrableOn (fun y ↦ deriv (fun x' ↦ Ey x' y t) x * Hz x y t) (Ioi 0))
    (hTrace_int : Integrable (fun x ↦ Ex x 0 t * Hzplus x))
    (hExdHz_int : Integrable (fun x ↦ ∫ y in Ioi (0 : ℝ), Ex x y t * deriv (fun y' ↦ Hz x y' t) y))
    (hdEyHz_int : Integrable
      (fun x ↦ ∫ y in Ioi (0 : ℝ), deriv (fun x' ↦ Ey x' y t) x * Hz x y t)) :
    (∫ x : ℝ, ∫ y in Ioi (0 : ℝ), μ * deriv (fun t' ↦ Hz x y t') t * Hz x y t) =
      -(∫ x : ℝ, Ex x 0 t * Hzplus x) -
        (∫ x : ℝ, ∫ y in Ioi (0 : ℝ), Ex x y t * deriv (fun y' ↦ Hz x y' t) y) -
        (∫ x : ℝ, ∫ y in Ioi (0 : ℝ), deriv (fun x' ↦ Ey x' y t) x * Hz x y t) := by
  have hSlice : ∀ x : ℝ,
      (∫ y in Ioi (0 : ℝ), μ * deriv (fun t' ↦ Hz x y t') t * Hz x y t) =
        (-Ex x 0 t * Hzplus x -
          ∫ y in Ioi (0 : ℝ), Ex x y t * deriv (fun y' ↦ Hz x y' t) y) -
          ∫ y in Ioi (0 : ℝ), deriv (fun x' ↦ Ey x' y t) x * Hz x y t := fun x ↦ by
    have hcongr : (∫ y in Ioi (0 : ℝ), μ * deriv (fun t' ↦ Hz x y t') t * Hz x y t) =
        ∫ y in Ioi (0 : ℝ),
          (deriv (fun y' ↦ Ex x y' t) y * Hz x y t -
            deriv (fun x' ↦ Ey x' y t) x * Hz x y t) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        rw [(hMax x y t (ne_of_gt hy)).1, sub_mul]
    rw [hcongr, integral_sub (hdExHz_y x) (hdEyHz_y x),
      integral_Ioi_deriv_mul_eq_neg_trace_sub (hEx_trace x).1 (hHz_plus x)
        (hDiffEx_y x) (hDiffHz_y x) (hExHz_y x) (hdExHz_y x) (hExdHz_y x)]
  simp_rw [hSlice]
  have h1 : Integrable (fun x ↦ -Ex x 0 t * Hzplus x) := by simpa [neg_mul] using hTrace_int.neg
  have h12 : Integrable (fun x ↦
      -Ex x 0 t * Hzplus x - ∫ y in Ioi (0 : ℝ), Ex x y t * deriv (fun y' ↦ Hz x y' t) y) :=
    h1.sub hExdHz_int
  rw [integral_sub h12 hdEyHz_int, integral_sub h1 hExdHz_int]
  have hneg : (∫ x : ℝ, -Ex x 0 t * Hzplus x) = -(∫ x : ℝ, Ex x 0 t * Hzplus x) := by
    simp_rw [neg_mul]; exact integral_neg _
  rw [hneg]

/-- Lower half-space magnetic power identity obtained by multiplying the first TM Maxwell equation
by $H_z$ and integrating by parts in $y$ over $(-\infty, 0)$. -/
theorem lowerHalf_magnetic_power_identity {μ ε : ℝ} {Ex Ey Hz : ℝ → ℝ → ℝ → ℝ}
    (hMax : SatisfiesTMMaxwellReal μ ε Ex Ey Hz) {t : ℝ} (Hzminus : ℝ → ℝ)
    (hHz_minus : ∀ x : ℝ, Tendsto (fun y ↦ Hz x y t) (nhdsWithin 0 (Iio 0)) (𝓝 (Hzminus x)))
    (hEx_trace : ∀ x : ℝ, HasContinuousSheetTraceAt Ex x t (Ex x 0 t))
    (hDiffEx_y : ∀ x y : ℝ, y < 0 → DifferentiableAt ℝ (fun y' ↦ Ex x y' t) y)
    (hDiffHz_y : ∀ x y : ℝ, y < 0 → DifferentiableAt ℝ (fun y' ↦ Hz x y' t) y)
    (hExHz_y : ∀ x : ℝ, IntegrableOn (fun y ↦ Ex x y t * Hz x y t) (Iio 0))
    (hdExHz_y : ∀ x : ℝ, IntegrableOn (fun y ↦ deriv (fun y' ↦ Ex x y' t) y * Hz x y t) (Iio 0))
    (hExdHz_y : ∀ x : ℝ, IntegrableOn (fun y ↦ Ex x y t * deriv (fun y' ↦ Hz x y' t) y) (Iio 0))
    (hdEyHz_y : ∀ x : ℝ, IntegrableOn (fun y ↦ deriv (fun x' ↦ Ey x' y t) x * Hz x y t) (Iio 0))
    (hTrace_int : Integrable (fun x ↦ Ex x 0 t * Hzminus x))
    (hExdHz_int : Integrable (fun x ↦ ∫ y in Iio (0 : ℝ), Ex x y t * deriv (fun y' ↦ Hz x y' t) y))
    (hdEyHz_int : Integrable
      (fun x ↦ ∫ y in Iio (0 : ℝ), deriv (fun x' ↦ Ey x' y t) x * Hz x y t)) :
    (∫ x : ℝ, ∫ y in Iio (0 : ℝ), μ * deriv (fun t' ↦ Hz x y t') t * Hz x y t) =
      (∫ x : ℝ, Ex x 0 t * Hzminus x) -
        (∫ x : ℝ, ∫ y in Iio (0 : ℝ), Ex x y t * deriv (fun y' ↦ Hz x y' t) y) -
        (∫ x : ℝ, ∫ y in Iio (0 : ℝ), deriv (fun x' ↦ Ey x' y t) x * Hz x y t) := by
  have hSlice : ∀ x : ℝ,
      (∫ y in Iio (0 : ℝ), μ * deriv (fun t' ↦ Hz x y t') t * Hz x y t) =
        (Ex x 0 t * Hzminus x -
          ∫ y in Iio (0 : ℝ), Ex x y t * deriv (fun y' ↦ Hz x y' t) y) -
          ∫ y in Iio (0 : ℝ), deriv (fun x' ↦ Ey x' y t) x * Hz x y t := fun x ↦ by
    have hcongr : (∫ y in Iio (0 : ℝ), μ * deriv (fun t' ↦ Hz x y t') t * Hz x y t) =
        ∫ y in Iio (0 : ℝ),
          (deriv (fun y' ↦ Ex x y' t) y * Hz x y t -
            deriv (fun x' ↦ Ey x' y t) x * Hz x y t) :=
      setIntegral_congr_fun measurableSet_Iio fun y hy ↦ by
        rw [(hMax x y t (ne_of_lt hy)).1, sub_mul]
    rw [hcongr, integral_sub (hdExHz_y x) (hdEyHz_y x),
      integral_Iio_deriv_mul_eq_trace_sub (hEx_trace x).2 (hHz_minus x)
        (hDiffEx_y x) (hDiffHz_y x) (hExHz_y x) (hdExHz_y x) (hExdHz_y x)]
  simp_rw [hSlice]
  have h12 : Integrable (fun x ↦
      Ex x 0 t * Hzminus x - ∫ y in Iio (0 : ℝ), Ex x y t * deriv (fun y' ↦ Hz x y' t) y) :=
    hTrace_int.sub hExdHz_int
  rw [integral_sub h12 hdEyHz_int, integral_sub hTrace_int hExdHz_int]

/-- Pointwise Poynting divergence identity away from $y = 0$: for any solution of the bulk TM
Maxwell equations, $\partial_t (\frac{1}{2}\mu H_z^2 + \frac{1}{2}\varepsilon E_x^2 +
\frac{1}{2}\varepsilon E_y^2) = \partial_y (E_x H_z) - \partial_x (E_y H_z)$. -/
theorem hasDerivAt_bulkEnergyDensity_eq_poynting {μ ε : ℝ} {Ex Ey Hz : ℝ → ℝ → ℝ → ℝ}
    (hMax : SatisfiesTMMaxwellReal μ ε Ex Ey Hz) {x y t : ℝ} (hy : y ≠ 0)
    (hDiffEx_t : DifferentiableAt ℝ (fun t' ↦ Ex x y t') t)
    (hDiffEy_t : DifferentiableAt ℝ (fun t' ↦ Ey x y t') t)
    (hDiffHz_t : DifferentiableAt ℝ (fun t' ↦ Hz x y t') t) :
    HasDerivAt (fun t' ↦ bulkEnergyDensity μ ε Ex Ey Hz x y t')
      ((deriv (fun y' ↦ Ex x y' t) y * Hz x y t + Ex x y t * deriv (fun y' ↦ Hz x y' t) y) -
        (deriv (fun x' ↦ Ey x' y t) x * Hz x y t + Ey x y t * deriv (fun x' ↦ Hz x' y t) x))
      t := by
  obtain ⟨hm1, hm2, hm3⟩ := hMax x y t hy
  have hdHz := (hasDerivAt_sq_real hDiffHz_t).const_mul ((1 / 2) * μ)
  have hdEx := (hasDerivAt_sq_real hDiffEx_t).const_mul ((1 / 2) * ε)
  have hdEy := (hasDerivAt_sq_real hDiffEy_t).const_mul ((1 / 2) * ε)
  refine ((hdHz.add hdEx).add hdEy).congr_deriv ?_
  calc
    (1 / 2) * μ * (2 * Hz x y t * deriv (fun t' ↦ Hz x y t') t) +
        (1 / 2) * ε * (2 * Ex x y t * deriv (fun t' ↦ Ex x y t') t) +
        (1 / 2) * ε * (2 * Ey x y t * deriv (fun t' ↦ Ey x y t') t)
      = Hz x y t * (μ * deriv (fun t' ↦ Hz x y t') t) +
          Ex x y t * (ε * deriv (fun t' ↦ Ex x y t') t) +
          Ey x y t * (ε * deriv (fun t' ↦ Ey x y t') t) := by ring
    _ = Hz x y t * (deriv (fun y' ↦ Ex x y' t) y - deriv (fun x' ↦ Ey x' y t) x) +
          Ex x y t * deriv (fun y' ↦ Hz x y' t) y +
          Ey x y t * (-deriv (fun x' ↦ Hz x' y t) x) := by rw [hm1, hm2, hm3]
    _ = (deriv (fun y' ↦ Ex x y' t) y * Hz x y t + Ex x y t * deriv (fun y' ↦ Hz x y' t) y) -
          (deriv (fun x' ↦ Ey x' y t) x * Hz x y t + Ey x y t * deriv (fun x' ↦ Hz x' y t) x) := by
      ring

/-- Bulk electromagnetic energy rate identity: for any regular integrable solution of the TM
Maxwell equations with continuous tangential electric trace $\llbracket E_x \rrbracket_{y=0} = 0$
and magnetic jump $\llbracket H_z \rrbracket_{y=0} = j$,
$$\frac{d}{dt}\,\mathrm{bulkEnergy}(t) = -\int_{\mathbb{R}} E_x(x, 0, t) j(x, t)\,dx.$$ -/
theorem hasDerivAt_bulkEnergy {μ ε : ℝ} {Ex Ey Hz : ℝ → ℝ → ℝ → ℝ} {j : ℝ → ℝ → ℝ}
    (hMax : SatisfiesTMMaxwellReal μ ε Ex Ey Hz)
    (hJump : ∀ x t : ℝ, HasSheetJumpAt Hz x t (j x t))
    (hTrace : ∀ x t : ℝ, HasContinuousSheetTraceAt Ex x t (Ex x 0 t))
    {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hBulk_int : ∀ᶠ t' in 𝓝 t, Integrable
      (fun p : ℝ × ℝ ↦ bulkEnergyDensity μ ε Ex Ey Hz p.1 p.2 t') (volume.prod volume))
    (hDiff_t : ∀ t' ∈ s, ∀ x y : ℝ, y ≠ 0 →
      DifferentiableAt ℝ (fun τ ↦ Ex x y τ) t' ∧
        DifferentiableAt ℝ (fun τ ↦ Ey x y τ) t' ∧
        DifferentiableAt ℝ (fun τ ↦ Hz x y τ) t')
    {bound : ℝ × ℝ → ℝ} (hBound_int : Integrable bound (volume.prod volume))
    (hBound : ∀ p : ℝ × ℝ, p.2 ≠ 0 → ∀ t' ∈ s,
      ‖(deriv (fun y' ↦ Ex p.1 y' t') p.2 * Hz p.1 p.2 t' +
          Ex p.1 p.2 t' * deriv (fun y' ↦ Hz p.1 y' t') p.2) -
        (deriv (fun x' ↦ Ey x' p.2 t') p.1 * Hz p.1 p.2 t' +
          Ey p.1 p.2 t' * deriv (fun x' ↦ Hz x' p.2 t') p.1)‖ ≤ bound p)
    (hDiff_xy : ∀ x y : ℝ, y ≠ 0 →
      DifferentiableAt ℝ (fun y' ↦ Ex x y' t) y ∧
        DifferentiableAt ℝ (fun y' ↦ Hz x y' t) y ∧
        DifferentiableAt ℝ (fun x' ↦ Ey x' y t) x ∧
        DifferentiableAt ℝ (fun x' ↦ Hz x' y t) x)
    (hExHz_int : Integrable (fun p : ℝ × ℝ ↦ Ex p.1 p.2 t * Hz p.1 p.2 t) (volume.prod volume))
    (hEyHz_int : Integrable (fun p : ℝ × ℝ ↦ Ey p.1 p.2 t * Hz p.1 p.2 t) (volume.prod volume))
    (hdY_int : Integrable
      (fun p : ℝ × ℝ ↦ deriv (fun y' ↦ Ex p.1 y' t) p.2 * Hz p.1 p.2 t +
        Ex p.1 p.2 t * deriv (fun y' ↦ Hz p.1 y' t) p.2) (volume.prod volume))
    (hdX_int : Integrable
      (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ Ey x' p.2 t) p.1 * Hz p.1 p.2 t +
        Ey p.1 p.2 t * deriv (fun x' ↦ Hz x' p.2 t) p.1) (volume.prod volume)) :
    HasDerivAt (bulkEnergy μ ε Ex Ey Hz) (-(∫ x : ℝ, Ex x 0 t * j x t)) t := by
  let F : ℝ → ℝ × ℝ → ℝ := fun t' p ↦ bulkEnergyDensity μ ε Ex Ey Hz p.1 p.2 t'
  let dyP : ℝ × ℝ → ℝ := fun p ↦
    deriv (fun y' ↦ Ex p.1 y' t) p.2 * Hz p.1 p.2 t +
      Ex p.1 p.2 t * deriv (fun y' ↦ Hz p.1 y' t) p.2
  let dxP : ℝ × ℝ → ℝ := fun p ↦
    deriv (fun x' ↦ Ey x' p.2 t) p.1 * Hz p.1 p.2 t +
      Ey p.1 p.2 t * deriv (fun x' ↦ Hz x' p.2 t) p.1
  let F' : ℝ → ℝ × ℝ → ℝ := fun t' p ↦
    (deriv (fun y' ↦ Ex p.1 y' t') p.2 * Hz p.1 p.2 t' +
        Ex p.1 p.2 t' * deriv (fun y' ↦ Hz p.1 y' t') p.2) -
      (deriv (fun x' ↦ Ey x' p.2 t') p.1 * Hz p.1 p.2 t' +
        Ey p.1 p.2 t' * deriv (fun x' ↦ Hz x' p.2 t') p.1)
  have hNull : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 ≠ 0 := by
    rw [ae_iff]
    have hsub : {p : ℝ × ℝ | ¬ p.2 ≠ 0} = univ ×ˢ ({0} : Set ℝ) := by ext p; simp
    rw [hsub, Measure.prod_prod, measure_singleton, mul_zero]
  have hDom := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (hBulk_int.mono fun _ ht' ↦ ht'.aestronglyMeasurable) hBulk_int.self_of_nhds
    (hdY_int.sub hdX_int).aestronglyMeasurable
    (hNull.mono fun p hp t' ht' ↦ hBound p hp t' ht') hBound_int
    (hNull.mono fun p hp t' ht' ↦ by
      obtain ⟨h1, h2, h3⟩ := hDiff_t t' ht' p.1 p.2 hp
      exact hasDerivAt_bulkEnergyDensity_eq_poynting hMax hp h1 h2 h3)
  have hBulkEq : bulkEnergy μ ε Ex Ey Hz =ᶠ[𝓝 t]
      fun t' ↦ ∫ p : ℝ × ℝ, F t' p ∂(volume.prod volume) :=
    hBulk_int.mono fun t' ht' ↦ bulkEnergy_eq_integral_prod μ ε Ex Ey Hz t' ht'
  refine (hDom.2.congr_of_eventuallyEq hBulkEq).congr_deriv ?_
  change (∫ p : ℝ × ℝ, (dyP p - dxP p) ∂(volume.prod volume)) = -(∫ x : ℝ, Ex x 0 t * j x t)
  rw [integral_sub hdY_int hdX_int]
  have hdx_zero : (∫ p : ℝ × ℝ, dxP p ∂(volume.prod volume)) = 0 := by
    rw [integral_prod_symm _ hdX_int]
    have hAE_y : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff]; simp
    refine integral_eq_zero_of_ae
      ((hAE_y.and (hEyHz_int.prod_left_ae.and hdX_int.prod_left_ae)).mono ?_)
    rintro y ⟨hy, hInt1, hInt2⟩
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x ↦ Ey x y t * Hz x y t)
      (fun x ↦ ?_) hInt2 hInt1
    obtain ⟨_, _, hdEy, hdHz⟩ := hDiff_xy x y hy
    exact hdEy.hasDerivAt.mul hdHz.hasDerivAt
  have hdy_eq : (∫ p : ℝ × ℝ, dyP p ∂(volume.prod volume)) = -(∫ x : ℝ, Ex x 0 t * j x t) := by
    rw [integral_prod _ hdY_int, ← integral_neg]
    refine integral_congr_ae
      ((hExHz_int.prod_right_ae.and hdY_int.prod_right_ae).mono fun x ⟨hInt1, hInt2⟩ ↦ ?_)
    obtain ⟨Hzp, Hzm, hp, hm, hj⟩ := hJump x t
    obtain ⟨hExp, hExm⟩ := hTrace x t
    change (∫ y : ℝ, dyP (x, y)) = -(Ex x 0 t * j x t)
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hInt2.integrableOn hInt2.integrableOn]
    let gp : ℝ → ℝ := fun y ↦ if y = 0 then Ex x 0 t * Hzp else Ex x y t * Hz x y t
    have hgp_cont : ContinuousWithinAt gp (Ici 0) 0 := by
      rw [ContinuousWithinAt, ← insert_Ioi, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_nhds gp 0, ?_⟩
      simp only [gp, ↓reduceIte]
      refine (hExp.mul hp).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [ne_of_gt hy]
    have hgp_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt gp (dyP (x, y)) y := fun y hy ↦ by
      obtain ⟨hdEx, hdHz, _, _⟩ := hDiff_xy x y (ne_of_gt hy)
      refine (hdEx.hasDerivAt.mul hdHz.hasDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hy] with z hz
      simp [gp, ne_of_gt hz]
    have hgp_int : IntegrableOn gp (Ioi 0) :=
      hInt1.integrableOn.congr_fun (fun y hy ↦ by simp [gp, ne_of_gt hy]) measurableSet_Ioi
    have hUpperFTC := integral_Ioi_of_hasDerivAt_of_tendsto hgp_cont hgp_deriv hInt2.integrableOn
      (tendsto_zero_atTop_of_hasDerivAt_Ioi hgp_deriv hgp_int hInt2.integrableOn)
    simp only [gp, ↓reduceIte, zero_sub] at hUpperFTC
    let gm : ℝ → ℝ := fun y ↦ if y = 0 then Ex x 0 t * Hzm else Ex x y t * Hz x y t
    have hgm_cont : ContinuousWithinAt gm (Iic 0) 0 := by
      rw [ContinuousWithinAt, ← insert_Iio, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_nhds gm 0, ?_⟩
      simp only [gm, ↓reduceIte]
      refine (hExm.mul hm).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [ne_of_lt hy]
    have hgm_deriv : ∀ y ∈ Iio (0 : ℝ), HasDerivAt gm (dyP (x, y)) y := fun y hy ↦ by
      obtain ⟨hdEx, hdHz, _, _⟩ := hDiff_xy x y (ne_of_lt hy)
      refine (hdEx.hasDerivAt.mul hdHz.hasDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hy] with z hz
      simp [gm, ne_of_lt hz]
    have hgm_int : IntegrableOn gm (Iio 0) :=
      hInt1.integrableOn.congr_fun (fun y hy ↦ by simp [gm, ne_of_lt hy]) measurableSet_Iio
    have hLowerFTC := integral_Iic_of_hasDerivAt_of_tendsto hgm_cont hgm_deriv hInt2.integrableOn
      (tendsto_zero_atBot_of_hasDerivAt_Iio hgm_deriv hgm_int hInt2.integrableOn)
    simp only [gm, ↓reduceIte, sub_zero] at hLowerFTC
    rw [hLowerFTC, hUpperFTC, ← hj]; ring
  rw [hdy_eq, hdx_zero, sub_zero]

/-- Pointwise Drude sheet power identity for $D(x, t) \ne 0$. -/
theorem drude_sheet_power_pointwise {τ : ℝ≥0∞} {D ExSheet j : ℝ → ℝ → ℝ}
    (hDrude : SatisfiesDrudeReal τ D ExSheet j) {x t : ℝ} (hD : D x t ≠ 0)
    (hDiffD : DifferentiableAt ℝ (fun t' ↦ D x t') t)
    (hDiffJ : DifferentiableAt ℝ (fun t' ↦ j x t') t) :
    HasDerivAt (fun t' ↦ (1 / (2 * D x t')) * (j x t') ^ 2)
      ((1 / 2) * deriv (fun t' ↦ 1 / D x t') t * (j x t) ^ 2 -
        dampingRate τ * ((1 / D x t) * (j x t) ^ 2) + ExSheet x t * j x t) t := by
  have hInvD : DifferentiableAt ℝ (fun t' ↦ 1 / D x t') t :=
    (differentiableAt_const (1 : ℝ)).div hDiffD hD
  have hHalfInvD : HasDerivAt (fun t' ↦ 1 / (2 * D x t'))
      ((1 / 2) * deriv (fun t' ↦ 1 / D x t') t) t := by
    refine (hInvD.hasDerivAt.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards with t'; ring
  have hSqJ := hasDerivAt_sq_real hDiffJ
  refine (hHalfInvD.mul hSqJ).congr_deriv ?_
  have hd := hDrude x t
  have hEx : ExSheet x t = (1 / D x t) * (deriv (fun t' ↦ j x t') t + dampingRate τ * j x t) := by
    field_simp [hD]; linarith
  rw [hEx]; field_simp [hD]; ring

/-- Time derivative of the Drude sheet energy functional under dominated differentiability. -/
theorem hasDerivAt_sheetEnergy {τ : ℝ≥0∞} {D ExSheet j : ℝ → ℝ → ℝ}
    (hDrude : SatisfiesDrudeReal τ D ExSheet j) {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hSheet_int : ∀ᶠ t' in 𝓝 t, Integrable (fun x ↦ (1 / (2 * D x t')) * (j x t') ^ 2))
    (hD_ne : ∀ t' ∈ s, ∀ x : ℝ, D x t' ≠ 0)
    (hDiffDJ : ∀ t' ∈ s, ∀ x : ℝ,
      DifferentiableAt ℝ (fun s' ↦ D x s') t' ∧ DifferentiableAt ℝ (fun s' ↦ j x s') t')
    {bound : ℝ → ℝ} (hBound_int : Integrable bound)
    (hBound : ∀ x : ℝ, ∀ t' ∈ s,
      ‖(1 / 2) * deriv (fun s' ↦ 1 / D x s') t' * (j x t') ^ 2 -
        dampingRate τ * ((1 / D x t') * (j x t') ^ 2) + ExSheet x t' * j x t'‖ ≤ bound x)
    (hMod_int : Integrable (fun x ↦ deriv (fun s' ↦ 1 / D x s') t * (j x t) ^ 2))
    (hDamp_int : Integrable (fun x ↦ (1 / D x t) * (j x t) ^ 2))
    (hPower_int : Integrable (fun x ↦ ExSheet x t * j x t)) :
    HasDerivAt (sheetEnergy D j)
      ((1 / 2) * (∫ x : ℝ, deriv (fun s' ↦ 1 / D x s') t * (j x t) ^ 2) -
        dampingRate τ * (∫ x : ℝ, (1 / D x t) * (j x t) ^ 2) +
        (∫ x : ℝ, ExSheet x t * j x t)) t := by
  let G : ℝ → ℝ → ℝ := fun t' x ↦ (1 / (2 * D x t')) * (j x t') ^ 2
  let G' : ℝ → ℝ → ℝ := fun t' x ↦
    (1 / 2) * deriv (fun s' ↦ 1 / D x s') t' * (j x t') ^ 2 -
      dampingRate τ * ((1 / D x t') * (j x t') ^ 2) + ExSheet x t' * j x t'
  have h1 : Integrable (fun x ↦ (1 / 2) * (deriv (fun s' ↦ 1 / D x s') t * (j x t) ^ 2)) :=
    hMod_int.const_mul (1 / 2)
  have h2 : Integrable (fun x ↦ dampingRate τ * ((1 / D x t) * (j x t) ^ 2)) :=
    hDamp_int.const_mul (dampingRate τ)
  have h12 : Integrable (fun x ↦ (1 / 2) * (deriv (fun s' ↦ 1 / D x s') t * (j x t) ^ 2) -
      dampingRate τ * ((1 / D x t) * (j x t) ^ 2)) := h1.sub h2
  have hG't_int : Integrable (G' t) :=
    (h12.add hPower_int).congr (Eventually.of_forall fun x ↦ by simp [G', mul_assoc])
  have hDom := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (hSheet_int.mono fun _ ht' ↦ ht'.aestronglyMeasurable) hSheet_int.self_of_nhds
    hG't_int.aestronglyMeasurable
    (Eventually.of_forall fun x t' ht' ↦ hBound x t' ht') hBound_int
    (Eventually.of_forall fun x t' ht' ↦
      drude_sheet_power_pointwise hDrude (hD_ne t' ht' x) (hDiffDJ t' ht' x).1 (hDiffDJ t' ht' x).2)
  refine hDom.2.congr_deriv ?_
  have hcongr : (∫ x : ℝ, G' t x) =
      ∫ x : ℝ, (((1 / 2) * (deriv (fun s' ↦ 1 / D x s') t * (j x t) ^ 2) -
        dampingRate τ * ((1 / D x t) * (j x t) ^ 2)) + ExSheet x t * j x t) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by simp [G', mul_assoc])
  rw [hcongr, integral_add h12 hPower_int, integral_sub h1 h2,
    integral_const_mul, integral_const_mul]

/-- Instantaneous energy balance ODE for the coupled TM Maxwell–Drude graphene sheet system:
$$\frac{d\mathcal{E}}{dt}(t) = \frac{1}{2}\int_{\mathbb{R}}
\partial_t\!\left(\frac{1}{D(x, t)}\right) j(x, t)^2\,dx -
\frac{1}{\tau}\int_{\mathbb{R}} \frac{1}{D(x, t)} j(x, t)^2\,dx.$$ -/
theorem hasDerivAt_systemEnergy {μ ε : ℝ} {τ : ℝ≥0∞} {D : ℝ → ℝ → ℝ}
    {Ex Ey Hz : ℝ → ℝ → ℝ → ℝ} {j : ℝ → ℝ → ℝ}
    (hSys : SatisfiesGrapheneSheetSystemReal μ ε τ D Ex Ey Hz j)
    {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hBulk_int : ∀ᶠ t' in 𝓝 t, Integrable
      (fun p : ℝ × ℝ ↦ bulkEnergyDensity μ ε Ex Ey Hz p.1 p.2 t') (volume.prod volume))
    (hDiff_t : ∀ t' ∈ s, ∀ x y : ℝ, y ≠ 0 →
      DifferentiableAt ℝ (fun τ' ↦ Ex x y τ') t' ∧
        DifferentiableAt ℝ (fun τ' ↦ Ey x y τ') t' ∧
        DifferentiableAt ℝ (fun τ' ↦ Hz x y τ') t')
    {boundBulk : ℝ × ℝ → ℝ} (hBoundBulk_int : Integrable boundBulk (volume.prod volume))
    (hBoundBulk : ∀ p : ℝ × ℝ, p.2 ≠ 0 → ∀ t' ∈ s,
      ‖(deriv (fun y' ↦ Ex p.1 y' t') p.2 * Hz p.1 p.2 t' +
          Ex p.1 p.2 t' * deriv (fun y' ↦ Hz p.1 y' t') p.2) -
        (deriv (fun x' ↦ Ey x' p.2 t') p.1 * Hz p.1 p.2 t' +
          Ey p.1 p.2 t' * deriv (fun x' ↦ Hz x' p.2 t') p.1)‖ ≤ boundBulk p)
    (hDiff_xy : ∀ x y : ℝ, y ≠ 0 →
      DifferentiableAt ℝ (fun y' ↦ Ex x y' t) y ∧
        DifferentiableAt ℝ (fun y' ↦ Hz x y' t) y ∧
        DifferentiableAt ℝ (fun x' ↦ Ey x' y t) x ∧
        DifferentiableAt ℝ (fun x' ↦ Hz x' y t) x)
    (hExHz_int : Integrable (fun p : ℝ × ℝ ↦ Ex p.1 p.2 t * Hz p.1 p.2 t) (volume.prod volume))
    (hEyHz_int : Integrable (fun p : ℝ × ℝ ↦ Ey p.1 p.2 t * Hz p.1 p.2 t) (volume.prod volume))
    (hdY_int : Integrable
      (fun p : ℝ × ℝ ↦ deriv (fun y' ↦ Ex p.1 y' t) p.2 * Hz p.1 p.2 t +
        Ex p.1 p.2 t * deriv (fun y' ↦ Hz p.1 y' t) p.2) (volume.prod volume))
    (hdX_int : Integrable
      (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ Ey x' p.2 t) p.1 * Hz p.1 p.2 t +
        Ey p.1 p.2 t * deriv (fun x' ↦ Hz x' p.2 t) p.1) (volume.prod volume))
    (hSheet_int : ∀ᶠ t' in 𝓝 t, Integrable (fun x ↦ (1 / (2 * D x t')) * (j x t') ^ 2))
    (hD_ne : ∀ t' ∈ s, ∀ x : ℝ, D x t' ≠ 0)
    (hDiffDJ : ∀ t' ∈ s, ∀ x : ℝ,
      DifferentiableAt ℝ (fun s' ↦ D x s') t' ∧ DifferentiableAt ℝ (fun s' ↦ j x s') t')
    {boundSheet : ℝ → ℝ} (hBoundSheet_int : Integrable boundSheet)
    (hBoundSheet : ∀ x : ℝ, ∀ t' ∈ s,
      ‖(1 / 2) * deriv (fun s' ↦ 1 / D x s') t' * (j x t') ^ 2 -
        dampingRate τ * ((1 / D x t') * (j x t') ^ 2) + Ex x 0 t' * j x t'‖ ≤ boundSheet x)
    (hMod_int : Integrable (fun x ↦ deriv (fun s' ↦ 1 / D x s') t * (j x t) ^ 2))
    (hDamp_int : Integrable (fun x ↦ (1 / D x t) * (j x t) ^ 2))
    (hPower_int : Integrable (fun x ↦ Ex x 0 t * j x t)) :
    HasDerivAt (systemEnergy μ ε D Ex Ey Hz j)
      ((1 / 2) * (∫ x : ℝ, deriv (fun s' ↦ 1 / D x s') t * (j x t) ^ 2) -
        dampingRate τ * (∫ x : ℝ, (1 / D x t) * (j x t) ^ 2)) t := by
  rcases hSys with ⟨hMax, hJump, hTrace, hDrude⟩
  have hB := hasDerivAt_bulkEnergy hMax hJump hTrace hs hBulk_int hDiff_t hBoundBulk_int
    hBoundBulk hDiff_xy hExHz_int hEyHz_int hdY_int hdX_int
  have hS := hasDerivAt_sheetEnergy hDrude hs hSheet_int hD_ne hDiffDJ hBoundSheet_int
    hBoundSheet hMod_int hDamp_int hPower_int
  exact (hB.add hS).congr_deriv (by ring)

/-- Time-integrated energy balance law on $[0, T]$:
$$\mathcal{E}(T) - \mathcal{E}(0) =
\frac{1}{2}\int_0^T \int_{\mathbb{R}} \partial_t\!\left(\frac{1}{D(x, t)}\right) j(x, t)^2\,dx\,dt -
\frac{1}{\tau}\int_0^T \int_{\mathbb{R}} \frac{1}{D(x, t)} j(x, t)^2\,dx\,dt.$$ -/
theorem systemEnergy_sub_eq {μ ε : ℝ} {τ : ℝ≥0∞} {D : ℝ → ℝ → ℝ}
    {Ex Ey Hz : ℝ → ℝ → ℝ → ℝ} {j : ℝ → ℝ → ℝ} {T : ℝ}
    (hDeriv : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T),
      HasDerivAt (systemEnergy μ ε D Ex Ey Hz j)
        ((1 / 2) * (∫ x : ℝ, deriv (fun s' ↦ 1 / D x s') t * (j x t) ^ 2) -
          dampingRate τ * (∫ x : ℝ, (1 / D x t) * (j x t) ^ 2)) t)
    (hCont : ContinuousOn (systemEnergy μ ε D Ex Ey Hz j) [[(0 : ℝ), T]])
    (hMod_int : IntervalIntegrable
      (fun t ↦ ∫ x : ℝ, deriv (fun s' ↦ 1 / D x s') t * (j x t) ^ 2) volume 0 T)
    (hDamp_int : IntervalIntegrable
      (fun t ↦ ∫ x : ℝ, (1 / D x t) * (j x t) ^ 2) volume 0 T) :
    systemEnergy μ ε D Ex Ey Hz j T - systemEnergy μ ε D Ex Ey Hz j 0 =
      (1 / 2) * (∫ t in (0 : ℝ)..T, ∫ x : ℝ, deriv (fun t' ↦ 1 / D x t') t * (j x t) ^ 2) -
        dampingRate τ * (∫ t in (0 : ℝ)..T, ∫ x : ℝ, (1 / D x t) * (j x t) ^ 2) := by
  have h1 : IntervalIntegrable
      (fun t ↦ (1 / 2) * (∫ x : ℝ, deriv (fun s' ↦ 1 / D x s') t * (j x t) ^ 2)) volume 0 T :=
    hMod_int.const_mul (1 / 2)
  have h2 : IntervalIntegrable
      (fun t ↦ dampingRate τ * (∫ x : ℝ, (1 / D x t) * (j x t) ^ 2)) volume 0 T :=
    hDamp_int.const_mul (dampingRate τ)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right hCont
    (fun t ht ↦ (hDeriv t ht).hasDerivWithinAt) (h1.sub h2)
  rw [← hFTC, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Undamped energy conservation for time-independent Drude weight ($\tau = \top$, $D = D_0(x)$):
$\mathcal{E}(T) = \mathcal{E}(0)$. -/
theorem systemEnergy_conserved_of_timeIndependent_undamped {μ ε : ℝ} {D : ℝ → ℝ → ℝ}
    {D₀ : ℝ → ℝ} (hD : ∀ x t : ℝ, D x t = D₀ x)
    {Ex Ey Hz : ℝ → ℝ → ℝ → ℝ} {j : ℝ → ℝ → ℝ} {T : ℝ}
    (hDeriv : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T),
      HasDerivAt (systemEnergy μ ε D Ex Ey Hz j)
        ((1 / 2) * (∫ x : ℝ, deriv (fun s' ↦ 1 / D x s') t * (j x t) ^ 2) -
          dampingRate ⊤ * (∫ x : ℝ, (1 / D x t) * (j x t) ^ 2)) t)
    (hCont : ContinuousOn (systemEnergy μ ε D Ex Ey Hz j) [[(0 : ℝ), T]]) :
    systemEnergy μ ε D Ex Ey Hz j T = systemEnergy μ ε D Ex Ey Hz j 0 := by
  have hModZero : ∀ x t : ℝ, deriv (fun s' ↦ 1 / D x s') t = 0 := fun x t ↦ by
    have heq : (fun s' ↦ 1 / D x s') = fun _ ↦ 1 / D₀ x := funext fun _ ↦ by rw [hD]
    rw [heq, deriv_const]
  have hDeriv0 : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T),
      HasDerivAt (systemEnergy μ ε D Ex Ey Hz j) 0 t := fun t ht ↦
    (hDeriv t ht).congr_deriv (by
      simp_rw [hModZero, zero_mul, integral_zero, dampingRate_top, zero_mul, mul_zero, sub_zero])
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right hCont
    (fun t ht ↦ (hDeriv0 t ht).hasDerivWithinAt) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hFTC
  linarith

/-- Damped energy dissipation for positive time-independent Drude weight $D(x, t) = D_0(x) > 0$:
for every $T \ge 0$ and any $\tau \in [0, \infty]$, $\mathcal{E}(T) \le \mathcal{E}(0)$. -/
theorem systemEnergy_le_initial_of_timeIndependent {μ ε : ℝ} {τ : ℝ≥0∞} {D : ℝ → ℝ → ℝ}
    {D₀ : ℝ → ℝ} (hD : ∀ x t : ℝ, D x t = D₀ x) (hD₀ : ∀ x : ℝ, 0 < D₀ x)
    {Ex Ey Hz : ℝ → ℝ → ℝ → ℝ} {j : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hDeriv : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T),
      HasDerivAt (systemEnergy μ ε D Ex Ey Hz j)
        ((1 / 2) * (∫ x : ℝ, deriv (fun s' ↦ 1 / D x s') t * (j x t) ^ 2) -
          dampingRate τ * (∫ x : ℝ, (1 / D x t) * (j x t) ^ 2)) t)
    (hCont : ContinuousOn (systemEnergy μ ε D Ex Ey Hz j) [[(0 : ℝ), T]])
    (hDamp_int : IntervalIntegrable
      (fun t ↦ ∫ x : ℝ, (1 / D x t) * (j x t) ^ 2) volume 0 T) :
    systemEnergy μ ε D Ex Ey Hz j T ≤ systemEnergy μ ε D Ex Ey Hz j 0 := by
  have hModZero : ∀ x t : ℝ, deriv (fun s' ↦ 1 / D x s') t = 0 := fun x t ↦ by
    have heq : (fun s' ↦ 1 / D x s') = fun _ ↦ 1 / D₀ x := funext fun _ ↦ by rw [hD]
    rw [heq, deriv_const]
  have hMod_int : IntervalIntegrable
      (fun t ↦ ∫ x : ℝ, deriv (fun s' ↦ 1 / D x s') t * (j x t) ^ 2) volume 0 T := by
    simp_rw [hModZero, zero_mul, integral_zero]; exact intervalIntegrable_const
  have hBal := systemEnergy_sub_eq hDeriv hCont hMod_int hDamp_int
  simp_rw [hModZero, zero_mul, integral_zero, intervalIntegral.integral_zero, mul_zero,
    zero_sub] at hBal
  have hIntNonneg : 0 ≤ ∫ t in (0 : ℝ)..T, ∫ x : ℝ, (1 / D x t) * (j x t) ^ 2 := by
    refine intervalIntegral.integral_nonneg hT fun t _ ↦ integral_nonneg fun x ↦ ?_
    rw [hD]; have := hD₀ x; positivity
  have hDampNonneg : 0 ≤ dampingRate τ *
      (∫ t in (0 : ℝ)..T, ∫ x : ℝ, (1 / D x t) * (j x t) ^ 2) :=
    mul_nonneg (dampingRate_nonneg τ) hIntNonneg
  linarith

/-- Concrete non-degenerate Gaussian-localized electromagnetic test field showing that every
hypothesis of `hasDerivAt_systemEnergy`, `systemEnergy_sub_eq`, and
`systemEnergy_conserved_of_timeIndependent_undamped` is jointly inhabited on smooth fields with
strictly positive initial energy $\mathcal{E}(0) > 0$. -/
theorem exists_gaussian_localized_energy_witness {μ ε D₀ : ℝ}
    (_hμ : 0 < μ) (hε : 0 < ε) (hD₀ : 0 < D₀) :
    ∃ (Ex Ey Hz : ℝ → ℝ → ℝ → ℝ) (j : ℝ → ℝ → ℝ),
      SatisfiesGrapheneSheetSystemReal μ ε ⊤ (fun _ _ ↦ D₀) Ex Ey Hz j ∧
        0 < systemEnergy μ ε (fun _ _ ↦ D₀) Ex Ey Hz j 0 ∧
        (∀ t : ℝ, HasDerivAt (systemEnergy μ ε (fun _ _ ↦ D₀) Ex Ey Hz j)
          ((1 / 2) * (∫ x : ℝ, deriv (fun _ ↦ 1 / D₀) t * (j x t) ^ 2) -
            dampingRate ⊤ * (∫ x : ℝ, (1 / D₀) * (j x t) ^ 2)) t) ∧
        (∀ T : ℝ, systemEnergy μ ε (fun _ _ ↦ D₀) Ex Ey Hz j T =
          systemEnergy μ ε (fun _ _ ↦ D₀) Ex Ey Hz j 0) := by
  let gx : ℝ → ℝ := fun x ↦ Real.exp (-1 * x ^ 2)
  let Ex : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ -2 * x * y * gx x * gx y
  let Ey : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ (1 - 2 * y ^ 2) * gx x * gx y
  let Hz : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let j : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hgx_deriv : ∀ z : ℝ, HasDerivAt gx (-2 * z * gx z) z := fun z ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ -1 * s ^ 2) (-2 * z) z := by
      have hp := (hasDerivAt_id z).mul (hasDerivAt_id z)
      have heq : (fun s : ℝ ↦ -1 * s ^ 2) = fun s ↦ -1 * (id s * id s) :=
        funext fun s ↦ by simp [sq]
      rw [heq]
      exact (hp.const_mul (-1 : ℝ)).congr_deriv (by simp; ring)
    simpa [gx, mul_comm, mul_left_comm, mul_assoc] using hsq.exp
  have hSys : SatisfiesGrapheneSheetSystemReal μ ε ⊤ (fun _ _ ↦ D₀) Ex Ey Hz j := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y t _
      have hdEx_y : HasDerivAt (fun y' ↦ Ex x y' t)
          ((-2 * x * gx x) * (1 * gx y + y * (-2 * y * gx y))) y := by
        have h1 : HasDerivAt (fun y' ↦ y' * gx y') (1 * gx y + y * (-2 * y * gx y)) y :=
          (hasDerivAt_id y).mul (hgx_deriv y)
        exact (h1.const_mul (-2 * x * gx x)).congr_of_eventuallyEq
          (Eventually.of_forall fun y' ↦ by dsimp [Ex]; ring)
      have hdEy_x : HasDerivAt (fun x' ↦ Ey x' y t)
          (((1 - 2 * y ^ 2) * gx y) * (-2 * x * gx x)) x :=
        ((hgx_deriv x).const_mul ((1 - 2 * y ^ 2) * gx y)).congr_of_eventuallyEq
          (Eventually.of_forall fun x' ↦ by dsimp [Ey]; ring)
      refine ⟨?_, ?_, ?_⟩
      · simp only [Hz, deriv_const, mul_zero, hdEx_y.deriv, hdEy_x.deriv]; ring
      · simp [Ex, Hz]
      · simp [Ey, Hz]
    · intro x t
      exact ⟨0, 0, tendsto_const_nhds, tendsto_const_nhds, by simp [j]⟩
    · intro x t
      have hcont : Continuous (fun y ↦ Ex x y t) := by unfold Ex gx; fun_prop
      exact ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    · intro x t
      simp [j, Ex]
  have hgx2_int : Integrable (fun z : ℝ ↦ (gx z) ^ 2) := by
    refine (integrable_exp_neg_mul_sq (b := 2) (by norm_num)).congr
      (Eventually.of_forall fun z ↦ ?_)
    simp only [gx, ← Real.exp_nat_mul]; congr 1; ring
  have hz2gx2_int : Integrable (fun z : ℝ ↦ z ^ 2 * (gx z) ^ 2) := by
    have hdom : Integrable (fun z : ℝ ↦ Real.exp (-1 * z ^ 2)) :=
      integrable_exp_neg_mul_sq zero_lt_one
    refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold gx; fun_prop))
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hz : z ^ 2 ≤ Real.exp (z ^ 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (z ^ 2))
    have hexp : (gx z) ^ 2 = Real.exp (-2 * z ^ 2) := by
      simp only [gx, ← Real.exp_nat_mul]; congr 1; ring
    have hrew : Real.exp (-1 * z ^ 2) = Real.exp (z ^ 2) * Real.exp (-2 * z ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, hrew]
    exact mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
  have hz4gx2_int : Integrable (fun z : ℝ ↦ z ^ 4 * (gx z) ^ 2) := by
    have hdom : Integrable (fun z : ℝ ↦ 4 * Real.exp (-1 * z ^ 2)) :=
      (integrable_exp_neg_mul_sq zero_lt_one).const_mul 4
    refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold gx; fun_prop))
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hhalf : (1 / 2 : ℝ) * z ^ 2 ≤ Real.exp ((1 / 2 : ℝ) * z ^ 2) :=
      (le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp ((1 / 2 : ℝ) * z ^ 2))
    have hsq : ((1 / 2 : ℝ) * z ^ 2) ^ 2 ≤ (Real.exp ((1 / 2 : ℝ) * z ^ 2)) ^ 2 := by
      nlinarith [sq_nonneg z]
    have hz4 : z ^ 4 ≤ 4 * Real.exp (z ^ 2) := by
      have he2 : (Real.exp ((1 / 2 : ℝ) * z ^ 2)) ^ 2 = Real.exp (z ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [he2] at hsq; linarith
    have hexp : (gx z) ^ 2 = Real.exp (-2 * z ^ 2) := by
      simp only [gx, ← Real.exp_nat_mul]; congr 1; ring
    have hrew : 4 * Real.exp (-1 * z ^ 2) = 4 * Real.exp (z ^ 2) * Real.exp (-2 * z ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hexp, hrew]
    exact mul_le_mul_of_nonneg_right hz4 (Real.exp_pos _).le
  have hEx2_int : Integrable (fun p : ℝ × ℝ ↦ (Ex p.1 p.2 0) ^ 2) (volume.prod volume) := by
    have h4 : Integrable (fun x : ℝ ↦ 4 * x ^ 2 * (gx x) ^ 2) :=
      (hz2gx2_int.const_mul 4).congr (Eventually.of_forall fun x ↦ by dsimp; ring)
    refine (h4.mul_prod hz2gx2_int).congr (Eventually.of_forall fun p ↦ ?_)
    dsimp [Ex]; ring
  have hEy2_int : Integrable (fun p : ℝ × ℝ ↦ (Ey p.1 p.2 0) ^ 2) (volume.prod volume) := by
    have h2 : Integrable (fun y : ℝ ↦ (1 - 2 * y ^ 2) ^ 2 * (gx y) ^ 2) :=
      ((hgx2_int.sub (hz2gx2_int.const_mul 4)).add (hz4gx2_int.const_mul 4)).congr
        (Eventually.of_forall fun y ↦ by dsimp; ring)
    refine (hgx2_int.mul_prod h2).congr (Eventually.of_forall fun p ↦ ?_)
    dsimp [Ey]; ring
  have hBulk_int : ∀ t' : ℝ, Integrable
      (fun p : ℝ × ℝ ↦ bulkEnergyDensity μ ε Ex Ey Hz p.1 p.2 t') (volume.prod volume) := by
    intro t'
    have heq : (fun p : ℝ × ℝ ↦ bulkEnergyDensity μ ε Ex Ey Hz p.1 p.2 t') =
        fun p : ℝ × ℝ ↦ (1 / 2) * ε * (Ex p.1 p.2 0) ^ 2 +
          (1 / 2) * ε * (Ey p.1 p.2 0) ^ 2 := by
      ext p; simp [bulkEnergyDensity, Ex, Ey, Hz]
    rw [heq]
    exact (hEx2_int.const_mul ((1 / 2) * ε)).add (hEy2_int.const_mul ((1 / 2) * ε))
  have hdY_zero : ∀ p : ℝ × ℝ, ∀ t' : ℝ,
      deriv (fun y' ↦ Ex p.1 y' t') p.2 * Hz p.1 p.2 t' +
        Ex p.1 p.2 t' * deriv (fun y' ↦ Hz p.1 y' t') p.2 = 0 := fun _ _ ↦ by simp [Hz]
  have hdX_zero : ∀ p : ℝ × ℝ, ∀ t' : ℝ,
      deriv (fun x' ↦ Ey x' p.2 t') p.1 * Hz p.1 p.2 t' +
        Ey p.1 p.2 t' * deriv (fun x' ↦ Hz x' p.2 t') p.1 = 0 := fun _ _ ↦ by simp [Hz]
  have hdY_int : Integrable (fun p : ℝ × ℝ ↦
      deriv (fun y' ↦ Ex p.1 y' 0) p.2 * Hz p.1 p.2 0 +
        Ex p.1 p.2 0 * deriv (fun y' ↦ Hz p.1 y' 0) p.2) (volume.prod volume) := by
    simp [Hz]
  have hdX_int : Integrable (fun p : ℝ × ℝ ↦
      deriv (fun x' ↦ Ey x' p.2 0) p.1 * Hz p.1 p.2 0 +
        Ey p.1 p.2 0 * deriv (fun x' ↦ Hz x' p.2 0) p.1) (volume.prod volume) := by
    simp [Hz]
  have hDerivSys : ∀ t : ℝ, HasDerivAt (systemEnergy μ ε (fun _ _ ↦ D₀) Ex Ey Hz j)
      ((1 / 2) * (∫ x : ℝ, deriv (fun _ ↦ 1 / D₀) t * (j x t) ^ 2) -
        dampingRate ⊤ * (∫ x : ℝ, (1 / D₀) * (j x t) ^ 2)) t := by
    intro t
    refine hasDerivAt_systemEnergy hSys (univ_mem : (univ : Set ℝ) ∈ 𝓝 t)
      (Eventually.of_forall hBulk_int)
      (fun t' _ x y _ ↦ ⟨differentiableAt_const _, differentiableAt_const _,
        differentiableAt_const _⟩)
      (boundBulk := fun _ ↦ 0) (integrable_zero _ _ _)
      (fun p _ t' _ ↦ by simp [hdY_zero p t', hdX_zero p t'])
      (fun x y _ ↦ ?_)
      (by simp [Hz]) (by simp [Hz]) (by simpa using hdY_int) (by simpa using hdX_int)
      (Eventually.of_forall fun t' ↦ by simp [j])
      (fun _ _ _ ↦ hD₀.ne')
      (fun _ _ _ ↦ ⟨differentiableAt_const _, differentiableAt_const _⟩)
      (boundSheet := fun _ ↦ 0) (integrable_zero _ _ _)
      (fun x t' _ ↦ by simp [j]) (by simp [j]) (by simp [j]) (by simp [j])
    · refine ⟨?_, differentiableAt_const _, ?_, differentiableAt_const _⟩
      · have h1 : Differentiable ℝ (fun y' : ℝ ↦ y' * gx y') := by unfold gx; fun_prop
        exact (h1 y).const_mul (-2 * x * gx x) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun y' ↦ by dsimp [Ex]; ring)
      · have h1 : Differentiable ℝ gx := by unfold gx; fun_prop
        exact (h1 x).const_mul ((1 - 2 * y ^ 2) * gx y) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun x' ↦ by dsimp [Ey]; ring)
  have hE0_pos : 0 < systemEnergy μ ε (fun _ _ ↦ D₀) Ex Ey Hz j 0 := by
    have hBulkProd := bulkEnergy_eq_integral_prod μ ε Ex Ey Hz 0 (hBulk_int 0)
    have hSheet0 : sheetEnergy (fun _ _ ↦ D₀) j 0 = 0 := by simp [sheetEnergy, j]
    rw [systemEnergy, hBulkProd, hSheet0, add_zero]
    have hCont : Continuous (fun p : ℝ × ℝ ↦ bulkEnergyDensity μ ε Ex Ey Hz p.1 p.2 0) := by
      unfold bulkEnergyDensity Ex Ey Hz gx; fun_prop
    have hNonneg : ∀ p : ℝ × ℝ, 0 ≤ bulkEnergyDensity μ ε Ex Ey Hz p.1 p.2 0 := fun p ↦ by
      unfold bulkEnergyDensity; positivity
    have hAt0 : bulkEnergyDensity μ ε Ex Ey Hz (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2 0 = (1 / 2) * ε := by
      simp [bulkEnergyDensity, Ex, Ey, Hz, gx]
    have hPosAt0 : 0 < bulkEnergyDensity μ ε Ex Ey Hz (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2 0 := by
      rw [hAt0]; positivity
    exact (integral_pos_iff_support_of_nonneg hNonneg (hBulk_int 0)).mpr
      (IsOpen.measure_pos (volume.prod volume) hCont.isOpen_support ⟨(0, 0), hPosAt0.ne'⟩)
  have hConserved : ∀ T : ℝ, systemEnergy μ ε (fun _ _ ↦ D₀) Ex Ey Hz j T =
      systemEnergy μ ε (fun _ _ ↦ D₀) Ex Ey Hz j 0 := fun T ↦ by
    refine systemEnergy_conserved_of_timeIndependent_undamped (D₀ := fun _ ↦ D₀)
      (fun _ _ ↦ rfl) (fun t _ ↦ hDerivSys t) ?_
    have hConst : systemEnergy μ ε (fun _ _ ↦ D₀) Ex Ey Hz j =
        fun _ ↦ systemEnergy μ ε (fun _ _ ↦ D₀) Ex Ey Hz j 0 := funext fun t ↦ by
      simp [systemEnergy, bulkEnergy, upperHalfBulkEnergy, lowerHalfBulkEnergy, sheetEnergy,
        Ex, Ey, Hz, j]
    rw [hConst]
    exact continuousOn_const
  exact ⟨Ex, Ey, Hz, j, hSys, hE0_pos, hDerivSys, hConserved⟩

end Papers.arxiv_2506_11390
