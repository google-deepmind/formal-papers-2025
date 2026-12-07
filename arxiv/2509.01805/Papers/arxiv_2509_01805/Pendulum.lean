module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen E. Read, Giada Risso, Adel Djellouli,
   Katia Bertoldi, Arnaud Lazarus, "Wave-number lock-in in buckled elastic structures: an
   analogue to parametric instabilities", arXiv:2509.01805, https://arxiv.org/abs/2509.01805,
   DOI: https://doi.org/10.1103/56q8-bjw2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HillHarmonicBalance.Companion
public import PaperLib.Analysis.ODE.HillHarmonicBalance.HarmonicBalance

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Inverted Parametric Pendulum and Hill Fourier Expansion

This module formalizes the vertically driven inverted pendulum model of `arXiv:2509.01805` under
standard Lean axioms: its physical parameters (`InvertedPendulum`), natural frequency
`ω₀` and nondimensional parameters `(Ω̄, Ā, C̄)`, the dimensional nonlinear equation of motion,
the upright equilibrium `θ = 0`, the time-rescaled nonlinear equation under `τ = ω₀ t`, the
linearized and nondimensionalized Mathieu-type equations of motion, the `2 × 2` companion matrix
system `J(τ)`, its Liouville monodromy determinant `exp (-C̄ T)`, its exact three-mode Hill Fourier
expansion `J₀ + J₁ e^{i Ω̄ τ} + J₋₁ e^{-i Ω̄ τ}`, and concrete physical pendulum instantiations.

## Main declarations

* `InvertedPendulum`, `InvertedPendulum.IsPhysical`, `InvertedPendulum.uApplied`,
  `InvertedPendulum.omega0`, `InvertedPendulum.omegaBar`, `InvertedPendulum.aBar`,
  `InvertedPendulum.cBar`, `InvertedPendulum.drivingPeriod`: physical pendulum parameters,
  harmonic base displacement, natural frequency, and nondimensional parameters.
* `IsNonlinearPendulumSol`, `isNonlinearPendulumSol_zero`, `isNonlinearPendulumSol_iff_rescaled`,
  `IsLinearizedPendulumSol`, `IsNondimPendulumSol`, `pendulumCoeff`,
  `isNondimPendulumSol_iff_isScalarLinearODE`,
  `isLinearizedPendulumSol_iff_isNondimPendulumSol`: nonlinear, time-rescaled, linearized, and
  nondimensional equations of motion.
* `pendulumJ`, `continuous_pendulumJ`, `periodic_pendulumJ`, `trace_pendulumJ`,
  `det_monodromy_pendulum`, `pendulumJ0`, `pendulumJ1`, `pendulumJNeg1`, `pendulumJMode`,
  `pendulumJ1_eq_pendulumJNeg1`, `pendulumJ_eq_hillFourierEval`: `2 × 2` companion system,
  Liouville monodromy determinant, and exact trigonometric Fourier decomposition.
* `paperDampedPendulum`, `lockInCounterexamplePendulum`: concrete physical pendulum instances.

## Source correspondence

- Source file: `mainPRL.tex` (`arXiv:2509.01805`).
- Appendix Section A: `InvertedPendulum`,
  `IsNonlinearPendulumSol`, `isNonlinearPendulumSol_zero`, `isNonlinearPendulumSol_iff_rescaled`,
  `IsLinearizedPendulumSol`, `IsNondimPendulumSol`,
  `isLinearizedPendulumSol_iff_isNondimPendulumSol`, `pendulumJ`.
- Appendix Section C.1: `pendulumJ0`, `pendulumJ1`,
  `pendulumJNeg1`, `pendulumJMode`, `pendulumJ1_eq_pendulumJNeg1`, `pendulumJ_eq_hillFourierEval`,
  `paperDampedPendulum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_01805

open scoped Matrix Matrix.Norms.Operator

/-! ### 1. Inverted Pendulum Carrier and Nondimensional Parameters -/

/-- Physical parameters of a vertically driven inverted pendulum attached to a rigid base via a
rotational spring and rotational dashpot. -/
@[ext]
structure InvertedPendulum where
  /-- Pendulum mass `M`. -/
  M : ℝ
  /-- Pendulum length `L`. -/
  L : ℝ
  /-- Rotational spring stiffness `k`. -/
  k : ℝ
  /-- Rotational dashpot damping coefficient `c`. -/
  c : ℝ
  /-- Gravitational acceleration `g`. -/
  g : ℝ
  /-- Vertical harmonic base-shaking amplitude `A`. -/
  A : ℝ
  /-- Vertical harmonic base-shaking angular frequency `Ω`. -/
  Ω : ℝ

namespace InvertedPendulum

/-- Applied vertical harmonic displacement `u_{applied}(t) = A cos (Ω t)` of the pendulum
base. -/
@[expose]
noncomputable def uApplied (p : InvertedPendulum) (t : ℝ) : ℝ :=
  p.A * Real.cos (p.Ω * t)

/-- Unfolded function formula for `InvertedPendulum.uApplied`. -/
theorem uApplied_def (p : InvertedPendulum) :
    p.uApplied = fun t : ℝ ↦ p.A * Real.cos (p.Ω * t) := rfl

/-- Pointwise evaluation formula for `InvertedPendulum.uApplied`. -/
@[simp, grind =] theorem uApplied_apply (p : InvertedPendulum) (t : ℝ) :
    p.uApplied t = p.A * Real.cos (p.Ω * t) := rfl

/-- Undamped unforced natural frequency `ω₀ = √(k / (M L²) - g / L)` for small oscillations
about the upright equilibrium. -/
@[expose]
noncomputable def omega0 (p : InvertedPendulum) : ℝ :=
  Real.sqrt (p.k / (p.M * p.L ^ 2) - p.g / p.L)

/-- Unfolded square-root formula for `InvertedPendulum.omega0`. -/
theorem omega0_def (p : InvertedPendulum) :
    p.omega0 = Real.sqrt (p.k / (p.M * p.L ^ 2) - p.g / p.L) := rfl

/-- Squared natural frequency identity `ω₀² = k / (M L²) - g / L` when `g / L ≤ k / (M L²)`. -/
theorem omega0_sq (p : InvertedPendulum) (h : p.g / p.L ≤ p.k / (p.M * p.L ^ 2)) :
    p.omega0 ^ 2 = p.k / (p.M * p.L ^ 2) - p.g / p.L :=
  Real.sq_sqrt (sub_nonneg.mpr h)

/-- Strict positivity of the natural frequency `ω₀` when `g / L < k / (M L²)`. -/
theorem omega0_pos (p : InvertedPendulum) (h : p.g / p.L < p.k / (p.M * p.L ^ 2)) :
    0 < p.omega0 := by
  rw [p.omega0_def]
  exact Real.sqrt_pos.mpr (sub_pos.mpr h)

/-- Normalized driving frequency `Ω̄ = Ω / ω₀`. -/
@[expose]
noncomputable def omegaBar (p : InvertedPendulum) : ℝ :=
  p.Ω / p.omega0

/-- Unfolded formula for `InvertedPendulum.omegaBar`. -/
theorem omegaBar_def (p : InvertedPendulum) :
    p.omegaBar = p.Ω / p.omega0 := rfl

/-- Normalized driving amplitude `Ā = A Ω² / (L ω₀²)`. -/
@[expose]
noncomputable def aBar (p : InvertedPendulum) : ℝ :=
  p.A * p.Ω ^ 2 / (p.L * p.omega0 ^ 2)

/-- Unfolded formula for `InvertedPendulum.aBar`. -/
theorem aBar_def (p : InvertedPendulum) :
    p.aBar = p.A * p.Ω ^ 2 / (p.L * p.omega0 ^ 2) := rfl

/-- Normalized damping factor `C̄ = c / (ω₀ M L²)`. -/
@[expose]
noncomputable def cBar (p : InvertedPendulum) : ℝ :=
  p.c / (p.omega0 * p.M * p.L ^ 2)

/-- Unfolded formula for `InvertedPendulum.cBar`. -/
theorem cBar_def (p : InvertedPendulum) :
    p.cBar = p.c / (p.omega0 * p.M * p.L ^ 2) := rfl

/-- Dimensionless driving period `T̄ = 2π / Ω̄`. -/
@[expose]
noncomputable def drivingPeriod (p : InvertedPendulum) : ℝ :=
  2 * Real.pi / p.omegaBar

/-- Unfolded formula for `InvertedPendulum.drivingPeriod`. -/
theorem drivingPeriod_def (p : InvertedPendulum) :
    p.drivingPeriod = 2 * Real.pi / p.omegaBar := rfl

/-- Physical well-posedness conditions for an inverted pendulum with positive natural
frequency: positive mass, length, gravity, and driving frequency, nonnegative damping, and
spring stiffness dominating gravitational destabilization `g / L < k / (M L²)`. -/
@[expose]
def IsPhysical (p : InvertedPendulum) : Prop :=
  0 < p.M ∧ 0 < p.L ∧ 0 ≤ p.c ∧ 0 < p.g ∧ 0 < p.Ω ∧ p.g / p.L < p.k / (p.M * p.L ^ 2)

/-- Unfolded conjunction defining `InvertedPendulum.IsPhysical`. -/
theorem isPhysical_def (p : InvertedPendulum) :
    p.IsPhysical = (0 < p.M ∧ 0 < p.L ∧ 0 ≤ p.c ∧ 0 < p.g ∧ 0 < p.Ω ∧
      p.g / p.L < p.k / (p.M * p.L ^ 2)) := rfl

/-- Characterization of `InvertedPendulum.IsPhysical`. -/
@[grind =] theorem isPhysical_iff (p : InvertedPendulum) :
    p.IsPhysical ↔ 0 < p.M ∧ 0 < p.L ∧ 0 ≤ p.c ∧ 0 < p.g ∧ 0 < p.Ω ∧
      p.g / p.L < p.k / (p.M * p.L ^ 2) := Iff.rfl

/-- A physical inverted pendulum has strictly positive natural frequency `ω₀`. -/
theorem IsPhysical.omega0_pos {p : InvertedPendulum} (hp : p.IsPhysical) : 0 < p.omega0 :=
  p.omega0_pos hp.2.2.2.2.2

/-- Squared natural frequency identity for a physical inverted pendulum. -/
theorem IsPhysical.omega0_sq {p : InvertedPendulum} (hp : p.IsPhysical) :
    p.omega0 ^ 2 = p.k / (p.M * p.L ^ 2) - p.g / p.L :=
  p.omega0_sq hp.2.2.2.2.2.le

/-- A physical inverted pendulum has strictly positive normalized driving frequency `Ω̄`. -/
theorem IsPhysical.omegaBar_pos {p : InvertedPendulum} (hp : p.IsPhysical) : 0 < p.omegaBar :=
  div_pos hp.2.2.2.2.1 hp.omega0_pos

/-- A physical inverted pendulum has nonnegative normalized damping factor `C̄`. -/
theorem IsPhysical.cBar_nonneg {p : InvertedPendulum} (hp : p.IsPhysical) : 0 ≤ p.cBar := by
  rw [cBar_def]
  exact div_nonneg hp.2.2.1
    (mul_nonneg (mul_nonneg hp.omega0_pos.le hp.1.le) (sq_nonneg p.L))

/-- A physical inverted pendulum has strictly positive dimensionless driving period `T̄`. -/
theorem IsPhysical.drivingPeriod_pos {p : InvertedPendulum} (hp : p.IsPhysical) :
    0 < p.drivingPeriod :=
  div_pos Real.two_pi_pos hp.omegaBar_pos

end InvertedPendulum

/-! ### 2. Nonlinear, Time-Rescaled, Linearized, and Nondimensional Equations of Motion -/

/-- `IsNonlinearPendulumSol p θ` asserts that `θ : ℝ → ℝ` is `C²` on `ℝ` and solves the
dimensional nonlinear equation of motion
`θ'' + (c / (M L²)) θ' + (k / (M L²)) θ + ((A Ω² / L) cos (Ω t) - g / L) sin θ = 0`. -/
@[expose]
def IsNonlinearPendulumSol (p : InvertedPendulum) (θ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 θ ∧
    ∀ t : ℝ, iteratedDeriv 2 θ t + (p.c / (p.M * p.L ^ 2)) * deriv θ t +
      (p.k / (p.M * p.L ^ 2)) * θ t +
      (p.A * p.Ω ^ 2 / p.L * Real.cos (p.Ω * t) - p.g / p.L) * Real.sin (θ t) = 0

/-- Unfolded conjunction defining `IsNonlinearPendulumSol`. -/
theorem isNonlinearPendulumSol_def (p : InvertedPendulum) (θ : ℝ → ℝ) :
    IsNonlinearPendulumSol p θ = (ContDiff ℝ 2 θ ∧
      ∀ t : ℝ, iteratedDeriv 2 θ t + (p.c / (p.M * p.L ^ 2)) * deriv θ t +
        (p.k / (p.M * p.L ^ 2)) * θ t +
        (p.A * p.Ω ^ 2 / p.L * Real.cos (p.Ω * t) - p.g / p.L) * Real.sin (θ t) = 0) := rfl

/-- Characterization of `IsNonlinearPendulumSol`. -/
@[grind =] theorem isNonlinearPendulumSol_iff (p : InvertedPendulum) (θ : ℝ → ℝ) :
    IsNonlinearPendulumSol p θ ↔ ContDiff ℝ 2 θ ∧
      ∀ t : ℝ, iteratedDeriv 2 θ t + (p.c / (p.M * p.L ^ 2)) * deriv θ t +
        (p.k / (p.M * p.L ^ 2)) * θ t +
        (p.A * p.Ω ^ 2 / p.L * Real.cos (p.Ω * t) - p.g / p.L) * Real.sin (θ t) = 0 :=
  Iff.rfl

/-- The upright equilibrium `θ = 0` is an exact solution of the nonlinear inverted pendulum
equation of motion for every parameter tuple `p`. -/
theorem isNonlinearPendulumSol_zero (p : InvertedPendulum) : IsNonlinearPendulumSol p 0 := by
  refine ⟨contDiff_const, fun t ↦ ?_⟩
  change iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) t +
    (p.c / (p.M * p.L ^ 2)) * deriv (fun _ : ℝ ↦ (0 : ℝ)) t +
    (p.k / (p.M * p.L ^ 2)) * 0 +
    (p.A * p.Ω ^ 2 / p.L * Real.cos (p.Ω * t) - p.g / p.L) * Real.sin 0 = 0
  simp

private theorem contDiff_two_iff_div_const {ω : ℝ} (hω : ω ≠ 0) (θ : ℝ → ℝ) :
    ContDiff ℝ 2 θ ↔ ContDiff ℝ 2 (fun τ : ℝ ↦ θ (τ / ω)) := by
  constructor
  · intro hθ
    exact hθ.comp (contDiff_id.div_const ω)
  · intro hϑ
    have hcomp : θ = fun t : ℝ ↦ (fun τ : ℝ ↦ θ (τ / ω)) (ω * t) := by
      ext t; simp [mul_div_cancel_left₀ t hω]
    rw [hcomp]
    exact hϑ.comp (contDiff_const.mul contDiff_id)

private theorem deriv_comp_const_mul_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : ℝ) :
    deriv (fun s : ℝ ↦ f (c * s)) x = c * deriv f (c * x) := by
  have hf1 : ContDiff ℝ (1 : ℕ) f := hf.of_le (by norm_num)
  have h := congrFun (iteratedDeriv_comp_const_mul hf1 c) x
  simpa [iteratedDeriv_one] using h

private theorem iteratedDeriv_two_comp_const_mul_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ)
    (x : ℝ) : iteratedDeriv 2 (fun s : ℝ ↦ f (c * s)) x = c ^ 2 * iteratedDeriv 2 f (c * x) :=
  congrFun (iteratedDeriv_comp_const_mul hf c) x

private theorem deriv_div_omega0 {ω : ℝ} (hω : ω ≠ 0) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 2 θ) (t : ℝ) :
    ω * deriv (fun τ : ℝ ↦ θ (τ / ω)) (ω * t) = deriv θ t := by
  have hfn : (fun τ : ℝ ↦ θ (τ / ω)) = fun τ : ℝ ↦ θ (ω⁻¹ * τ) := by
    ext τ; rw [div_eq_inv_mul]
  rw [hfn, deriv_comp_const_mul_eq hθ ω⁻¹ (ω * t)]
  rw [← mul_assoc, mul_inv_cancel₀ hω, one_mul, inv_mul_cancel_left₀ hω]

private theorem iteratedDeriv_two_div_omega0 {ω : ℝ} (hω : ω ≠ 0) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ 2 θ) (t : ℝ) :
    ω ^ 2 * iteratedDeriv 2 (fun τ : ℝ ↦ θ (τ / ω)) (ω * t) = iteratedDeriv 2 θ t := by
  have hfn : (fun τ : ℝ ↦ θ (τ / ω)) = fun τ : ℝ ↦ θ (ω⁻¹ * τ) := by
    ext τ; rw [div_eq_inv_mul]
  rw [hfn, iteratedDeriv_two_comp_const_mul_eq hθ ω⁻¹ (ω * t)]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω, one_pow, one_mul, inv_mul_cancel_left₀ hω]

private theorem deriv_of_div_omega0 {ω : ℝ} (hω : ω ≠ 0) {θ : ℝ → ℝ}
    (hϑ : ContDiff ℝ 2 (fun τ : ℝ ↦ θ (τ / ω))) (τ : ℝ) :
    deriv θ (τ / ω) = ω * deriv (fun s : ℝ ↦ θ (s / ω)) τ := by
  have hcomp : θ = fun t : ℝ ↦ (fun s : ℝ ↦ θ (s / ω)) (ω * t) := by
    ext t; simp [mul_div_cancel_left₀ t hω]
  conv_lhs => rw [hcomp]
  rw [deriv_comp_const_mul_eq hϑ ω (τ / ω), mul_div_cancel₀ τ hω]

private theorem iteratedDeriv_two_of_div_omega0 {ω : ℝ} (hω : ω ≠ 0) {θ : ℝ → ℝ}
    (hϑ : ContDiff ℝ 2 (fun τ : ℝ ↦ θ (τ / ω))) (τ : ℝ) :
    iteratedDeriv 2 θ (τ / ω) = ω ^ 2 * iteratedDeriv 2 (fun s : ℝ ↦ θ (s / ω)) τ := by
  have hcomp : θ = fun t : ℝ ↦ (fun s : ℝ ↦ θ (s / ω)) (ω * t) := by
    ext t; simp [mul_div_cancel_left₀ t hω]
  conv_lhs => rw [hcomp]
  rw [iteratedDeriv_two_comp_const_mul_eq hϑ ω (τ / ω), mul_div_cancel₀ τ hω]

/-- **Time-rescaling equivalence for the nonlinear pendulum equation.** Under `0 < p.omega0`,
`θ` solves `IsNonlinearPendulumSol p θ` if and only if `ϑ(τ) := θ (τ / ω₀)` solves the
`τ = ω₀ t` rescaled nonlinear equation of motion everywhere on `ℝ`. -/
theorem isNonlinearPendulumSol_iff_rescaled (p : InvertedPendulum) (hω : 0 < p.omega0)
    (θ : ℝ → ℝ) :
    IsNonlinearPendulumSol p θ ↔
      ContDiff ℝ 2 (fun τ : ℝ ↦ θ (τ / p.omega0)) ∧
        ∀ τ : ℝ, p.omega0 ^ 2 * iteratedDeriv 2 (fun s : ℝ ↦ θ (s / p.omega0)) τ +
          (p.c / (p.M * p.L ^ 2)) * p.omega0 * deriv (fun s : ℝ ↦ θ (s / p.omega0)) τ +
          (p.k / (p.M * p.L ^ 2)) * θ (τ / p.omega0) +
          (p.A * p.Ω ^ 2 / p.L * Real.cos (p.omegaBar * τ) - p.g / p.L) *
            Real.sin (θ (τ / p.omega0)) = 0 := by
  have hω_ne : p.omega0 ≠ 0 := hω.ne'
  constructor
  · rintro ⟨hθ, heq⟩
    have hϑ : ContDiff ℝ 2 (fun τ : ℝ ↦ θ (τ / p.omega0)) :=
      (contDiff_two_iff_div_const hω_ne θ).mp hθ
    refine ⟨hϑ, fun τ ↦ ?_⟩
    have hcos : p.omegaBar * τ = p.Ω * (τ / p.omega0) := by
      rw [InvertedPendulum.omegaBar_def]; ring
    rw [← iteratedDeriv_two_of_div_omega0 hω_ne hϑ τ,
      mul_assoc (p.c / (p.M * p.L ^ 2)), ← deriv_of_div_omega0 hω_ne hϑ τ, hcos]
    exact heq (τ / p.omega0)
  · rintro ⟨hϑ, heq⟩
    have hθ : ContDiff ℝ 2 θ := (contDiff_two_iff_div_const hω_ne θ).mpr hϑ
    refine ⟨hθ, fun t ↦ ?_⟩
    have hcos : p.omegaBar * (p.omega0 * t) = p.Ω * t := by
      rw [InvertedPendulum.omegaBar_def]; field_simp [hω_ne]
    have harg : θ (p.omega0 * t / p.omega0) = θ t :=
      congrArg θ (mul_div_cancel_left₀ t hω_ne)
    have hres := heq (p.omega0 * t)
    rw [harg, hcos] at hres
    simpa only [← iteratedDeriv_two_div_omega0 hω_ne hθ t, ← deriv_div_omega0 hω_ne hθ t,
      mul_assoc] using hres

/-- `IsLinearizedPendulumSol p θ` asserts that `θ : ℝ → ℝ` is `C²` on `ℝ` and solves the
dimensional equation of motion linearized about the upright equilibrium `θ = 0`. -/
@[expose]
def IsLinearizedPendulumSol (p : InvertedPendulum) (θ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 θ ∧
    ∀ t : ℝ, iteratedDeriv 2 θ t + (p.c / (p.M * p.L ^ 2)) * deriv θ t +
      (p.k / (p.M * p.L ^ 2) + p.A * p.Ω ^ 2 / p.L * Real.cos (p.Ω * t) -
        p.g / p.L) * θ t = 0

/-- Unfolded conjunction defining `IsLinearizedPendulumSol`. -/
theorem isLinearizedPendulumSol_def (p : InvertedPendulum) (θ : ℝ → ℝ) :
    IsLinearizedPendulumSol p θ = (ContDiff ℝ 2 θ ∧
      ∀ t : ℝ, iteratedDeriv 2 θ t + (p.c / (p.M * p.L ^ 2)) * deriv θ t +
        (p.k / (p.M * p.L ^ 2) + p.A * p.Ω ^ 2 / p.L * Real.cos (p.Ω * t) -
          p.g / p.L) * θ t = 0) := rfl

/-- Characterization of `IsLinearizedPendulumSol`. -/
@[grind =] theorem isLinearizedPendulumSol_iff (p : InvertedPendulum) (θ : ℝ → ℝ) :
    IsLinearizedPendulumSol p θ ↔ ContDiff ℝ 2 θ ∧
      ∀ t : ℝ, iteratedDeriv 2 θ t + (p.c / (p.M * p.L ^ 2)) * deriv θ t +
        (p.k / (p.M * p.L ^ 2) + p.A * p.Ω ^ 2 / p.L * Real.cos (p.Ω * t) -
          p.g / p.L) * θ t = 0 := Iff.rfl

/-- `IsNondimPendulumSol p ϑ` asserts that `ϑ : ℝ → ℝ` is `C²` on `ℝ` and solves the
nondimensionalized damped Mathieu equation
`ϑ'' + C̄ ϑ' + (1 + Ā cos (Ω̄ τ)) ϑ = 0`. -/
@[expose]
def IsNondimPendulumSol (p : InvertedPendulum) (ϑ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 ϑ ∧
    ∀ τ : ℝ, iteratedDeriv 2 ϑ τ + p.cBar * deriv ϑ τ +
      (1 + p.aBar * Real.cos (p.omegaBar * τ)) * ϑ τ = 0

/-- Unfolded conjunction defining `IsNondimPendulumSol`. -/
theorem isNondimPendulumSol_def (p : InvertedPendulum) (ϑ : ℝ → ℝ) :
    IsNondimPendulumSol p ϑ = (ContDiff ℝ 2 ϑ ∧
      ∀ τ : ℝ, iteratedDeriv 2 ϑ τ + p.cBar * deriv ϑ τ +
        (1 + p.aBar * Real.cos (p.omegaBar * τ)) * ϑ τ = 0) := rfl

/-- Characterization of `IsNondimPendulumSol`. -/
@[grind =] theorem isNondimPendulumSol_iff (p : InvertedPendulum) (ϑ : ℝ → ℝ) :
    IsNondimPendulumSol p ϑ ↔ ContDiff ℝ 2 ϑ ∧
      ∀ τ : ℝ, iteratedDeriv 2 ϑ τ + p.cBar * deriv ϑ τ +
        (1 + p.aBar * Real.cos (p.omegaBar * τ)) * ϑ τ = 0 := Iff.rfl

/-- Scalar second-order ODE coefficient vector `![τ ↦ 1 + Ā cos (Ω̄ τ), _ ↦ C̄]` for the
nondimensionalized inverted pendulum. -/
@[expose]
noncomputable def pendulumCoeff (p : InvertedPendulum) : Fin 2 → ℝ → ℝ :=
  ![fun τ ↦ 1 + p.aBar * Real.cos (p.omegaBar * τ), fun _ ↦ p.cBar]

/-- Unfolded vector formula for `pendulumCoeff`. -/
theorem pendulumCoeff_def (p : InvertedPendulum) :
    pendulumCoeff p = ![fun τ ↦ 1 + p.aBar * Real.cos (p.omegaBar * τ), fun _ ↦ p.cBar] := rfl

/-- Entrywise evaluation of `pendulumCoeff`. -/
@[simp, grind =] theorem pendulumCoeff_apply (p : InvertedPendulum) (j : Fin 2) (τ : ℝ) :
    pendulumCoeff p j τ =
      if j = 0 then 1 + p.aBar * Real.cos (p.omegaBar * τ) else p.cBar := by
  fin_cases j <;> rfl

/-- Equivalence between `IsNondimPendulumSol p ϑ` and the second-order scalar linear ODE
predicate `ODE.IsScalarLinearODE 2 (pendulumCoeff p) ϑ`. -/
theorem isNondimPendulumSol_iff_isScalarLinearODE (p : InvertedPendulum) (ϑ : ℝ → ℝ) :
    IsNondimPendulumSol p ϑ ↔ ODE.IsScalarLinearODE 2 (pendulumCoeff p) ϑ := by
  rw [isNondimPendulumSol_iff, ODE.isScalarLinearODE_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun τ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [pendulumCoeff_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.val_zero,
    Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one]
  constructor <;> intro h <;> linarith

/-- **Equivalence of dimensional linearized and nondimensionalized pendulum equations.** Under
`0 < p.omega0`, `θ` solves `IsLinearizedPendulumSol p θ` if and only if
`ϑ(τ) := θ (τ / ω₀)` solves `IsNondimPendulumSol p ϑ`. -/
theorem isLinearizedPendulumSol_iff_isNondimPendulumSol (p : InvertedPendulum)
    (hω : 0 < p.omega0) (θ : ℝ → ℝ) :
    IsLinearizedPendulumSol p θ ↔ IsNondimPendulumSol p (fun τ : ℝ ↦ θ (τ / p.omega0)) := by
  have hω_ne : p.omega0 ≠ 0 := hω.ne'
  have hω_sq_pos : 0 < p.omega0 ^ 2 := sq_pos_of_pos hω
  have hω_sq_ne : p.omega0 ^ 2 ≠ 0 := hω_sq_pos.ne'
  have hsq : p.omega0 ^ 2 = p.k / (p.M * p.L ^ 2) - p.g / p.L :=
    p.omega0_sq (sub_pos.mp (Real.sqrt_pos.mp (p.omega0_def ▸ hω))).le
  have hc_id : p.c / (p.M * p.L ^ 2) * p.omega0 = p.omega0 ^ 2 * p.cBar := by
    rw [InvertedPendulum.cBar_def]
    by_cases hD : p.M * p.L ^ 2 = 0
    · simp [mul_assoc, hD]
    · have hM : p.M ≠ 0 := left_ne_zero_of_mul hD
      have hL : p.L ≠ 0 := fun h ↦ right_ne_zero_of_mul hD (by simp [h])
      field_simp [hω_ne, hM, hL]
  have ha_id : p.A * p.Ω ^ 2 / p.L = p.omega0 ^ 2 * p.aBar := by
    rw [InvertedPendulum.aBar_def]
    by_cases hL : p.L = 0
    · simp [hL]
    · field_simp [hL, hω_sq_ne]
  have hk_id : p.k / (p.M * p.L ^ 2) - p.g / p.L = p.omega0 ^ 2 := hsq.symm
  constructor
  · rintro ⟨hθ, heq⟩
    have hϑ : ContDiff ℝ 2 (fun τ : ℝ ↦ θ (τ / p.omega0)) :=
      (contDiff_two_iff_div_const hω_ne θ).mp hθ
    refine ⟨hϑ, fun τ ↦ ?_⟩
    have hcos : p.omegaBar * τ = p.Ω * (τ / p.omega0) := by
      rw [InvertedPendulum.omegaBar_def]; ring
    have hscaled : p.omega0 ^ 2 *
        (iteratedDeriv 2 (fun s : ℝ ↦ θ (s / p.omega0)) τ +
          p.cBar * deriv (fun s : ℝ ↦ θ (s / p.omega0)) τ +
          (1 + p.aBar * Real.cos (p.omegaBar * τ)) * θ (τ / p.omega0)) = 0 := by
      have hdim := heq (τ / p.omega0)
      rw [iteratedDeriv_two_of_div_omega0 hω_ne hϑ τ,
        deriv_of_div_omega0 hω_ne hϑ τ] at hdim
      calc p.omega0 ^ 2 *
            (iteratedDeriv 2 (fun s : ℝ ↦ θ (s / p.omega0)) τ +
              p.cBar * deriv (fun s : ℝ ↦ θ (s / p.omega0)) τ +
              (1 + p.aBar * Real.cos (p.omegaBar * τ)) * θ (τ / p.omega0))
          = p.omega0 ^ 2 * iteratedDeriv 2 (fun s : ℝ ↦ θ (s / p.omega0)) τ +
              (p.omega0 ^ 2 * p.cBar) * deriv (fun s : ℝ ↦ θ (s / p.omega0)) τ +
              (p.omega0 ^ 2 + (p.omega0 ^ 2 * p.aBar) * Real.cos (p.omegaBar * τ)) *
                θ (τ / p.omega0) := by ring
        _ = p.omega0 ^ 2 * iteratedDeriv 2 (fun s : ℝ ↦ θ (s / p.omega0)) τ +
              (p.c / (p.M * p.L ^ 2)) * (p.omega0 * deriv (fun s : ℝ ↦ θ (s / p.omega0)) τ) +
              (p.k / (p.M * p.L ^ 2) + p.A * p.Ω ^ 2 / p.L * Real.cos (p.Ω * (τ / p.omega0)) -
                p.g / p.L) * θ (τ / p.omega0) := by
            rw [← hc_id, ← ha_id, ← hk_id, hcos]; ring
        _ = 0 := hdim
    exact (mul_eq_zero.mp hscaled).resolve_left hω_sq_ne
  · rintro ⟨hϑ, heq⟩
    have hθ : ContDiff ℝ 2 θ := (contDiff_two_iff_div_const hω_ne θ).mpr hϑ
    refine ⟨hθ, fun t ↦ ?_⟩
    have hcos : p.omegaBar * (p.omega0 * t) = p.Ω * t := by
      rw [InvertedPendulum.omegaBar_def]; field_simp [hω_ne]
    have harg : θ (p.omega0 * t / p.omega0) = θ t :=
      congrArg θ (mul_div_cancel_left₀ t hω_ne)
    have hnondim := heq (p.omega0 * t)
    have hmul : p.omega0 ^ 2 *
        (iteratedDeriv 2 (fun s : ℝ ↦ θ (s / p.omega0)) (p.omega0 * t) +
          p.cBar * deriv (fun s : ℝ ↦ θ (s / p.omega0)) (p.omega0 * t) +
          (1 + p.aBar * Real.cos (p.omegaBar * (p.omega0 * t))) *
            θ (p.omega0 * t / p.omega0)) = 0 := by
      rw [hnondim, mul_zero]
    rw [harg, hcos] at hmul
    calc iteratedDeriv 2 θ t + (p.c / (p.M * p.L ^ 2)) * deriv θ t +
          (p.k / (p.M * p.L ^ 2) + p.A * p.Ω ^ 2 / p.L * Real.cos (p.Ω * t) - p.g / p.L) * θ t
        = p.omega0 ^ 2 * iteratedDeriv 2 (fun s : ℝ ↦ θ (s / p.omega0)) (p.omega0 * t) +
            (p.c / (p.M * p.L ^ 2)) *
              (p.omega0 * deriv (fun s : ℝ ↦ θ (s / p.omega0)) (p.omega0 * t)) +
            (p.omega0 ^ 2 + (p.omega0 ^ 2 * p.aBar) * Real.cos (p.Ω * t)) * θ t := by
          rw [iteratedDeriv_two_div_omega0 hω_ne hθ t, deriv_div_omega0 hω_ne hθ t,
            ← ha_id, ← hk_id]
          ring
      _ = p.omega0 ^ 2 *
            (iteratedDeriv 2 (fun s : ℝ ↦ θ (s / p.omega0)) (p.omega0 * t) +
              p.cBar * deriv (fun s : ℝ ↦ θ (s / p.omega0)) (p.omega0 * t) +
              (1 + p.aBar * Real.cos (p.Ω * t)) * θ t) := by
          rw [← mul_assoc (p.c / (p.M * p.L ^ 2)), hc_id]; ring
      _ = 0 := hmul

/-! ### 3. 2×2 Companion System, Monodromy Determinant, and Hill Fourier Expansion -/

/-- The `2 × 2` real companion matrix `J(τ)` associated with the nondimensionalized inverted
pendulum equation of motion. -/
@[expose]
noncomputable def pendulumJ (p : InvertedPendulum) (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ODE.realCompanionMatrix 2 (pendulumCoeff p) τ

/-- Unfolded companion-matrix definition of `pendulumJ`. -/
theorem pendulumJ_def (p : InvertedPendulum) (τ : ℝ) :
    pendulumJ p τ = ODE.realCompanionMatrix 2 (pendulumCoeff p) τ := rfl

/-- Explicit `2 × 2` matrix formula for `pendulumJ p τ`. -/
theorem pendulumJ_eq (p : InvertedPendulum) (τ : ℝ) :
    pendulumJ p τ = !![0, 1; -1 - p.aBar * Real.cos (p.omegaBar * τ), -p.cBar] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pendulumJ_def, ODE.realCompanionMatrix_apply, pendulumCoeff_apply]; ring

/-- Entrywise evaluation of `pendulumJ p τ`. -/
@[simp, grind =] theorem pendulumJ_apply (p : InvertedPendulum) (τ : ℝ) (i j : Fin 2) :
    pendulumJ p τ i j =
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -1 - p.aBar * Real.cos (p.omegaBar * τ) else -p.cBar) := by
  fin_cases i <;> fin_cases j <;>
    simp [pendulumJ_def, ODE.realCompanionMatrix_apply, pendulumCoeff_apply]; ring

/-- First-order `2 × 2` companion-system characterization of `IsNondimPendulumSol`. -/
theorem isNondimPendulumSol_iff_hasDerivAt_jet (p : InvertedPendulum) (ϑ : ℝ → ℝ) :
    IsNondimPendulumSol p ϑ ↔
      ∃ v : ℝ → Fin 2 → ℝ, (∀ τ, v τ 0 = ϑ τ) ∧
        ∀ τ, HasDerivAt v (pendulumJ p τ *ᵥ v τ) τ := by
  rw [isNondimPendulumSol_iff_isScalarLinearODE]
  simpa only [pendulumJ_def, Fin.zero_eta] using
    ODE.isScalarLinearODE_iff_hasDerivAt_jet (by decide : 1 ≤ 2)
      (fun j ↦ by
        fin_cases j
        · change Continuous fun τ ↦ 1 + p.aBar * Real.cos (p.omegaBar * τ); fun_prop
        · change Continuous fun _ ↦ p.cBar; fun_prop) ϑ

/-- Continuity of the pendulum companion matrix path `τ ↦ pendulumJ p τ`. -/
theorem continuous_pendulumJ (p : InvertedPendulum) : Continuous (pendulumJ p) := by
  rw [show pendulumJ p = ODE.realCompanionMatrix 2 (pendulumCoeff p) from rfl]
  refine ODE.continuous_realCompanionMatrix fun j ↦ ?_
  fin_cases j
  · change Continuous fun τ ↦ 1 + p.aBar * Real.cos (p.omegaBar * τ); fun_prop
  · change Continuous fun _ ↦ p.cBar; fun_prop

/-- Periodicity of `pendulumJ p` with dimensionless driving period `T̄ = 2π / Ω̄` whenever
`Ω̄ ≠ 0`. -/
theorem periodic_pendulumJ (p : InvertedPendulum) (hω : p.omegaBar ≠ 0) :
    Function.Periodic (pendulumJ p) p.drivingPeriod := by
  rw [show pendulumJ p = ODE.realCompanionMatrix 2 (pendulumCoeff p) from rfl]
  refine ODE.periodic_realCompanionMatrix fun j τ ↦ ?_
  fin_cases j
  · simp only [pendulumCoeff_apply, Fin.isValue, InvertedPendulum.drivingPeriod_def]
    rw [mul_add, mul_div_cancel₀ _ hω, Real.cos_add_two_pi]
  · simp [pendulumCoeff_apply]

/-- Constant trace `(pendulumJ p τ).trace = -C̄` of the pendulum companion matrix. -/
@[simp, grind =] theorem trace_pendulumJ (p : InvertedPendulum) (τ : ℝ) :
    (pendulumJ p τ).trace = -p.cBar := by
  rw [pendulumJ_def, ODE.trace_realCompanionMatrix (by decide : 1 ≤ 2) (pendulumCoeff p) τ]
  simp [pendulumCoeff_apply]

/-- **Liouville monodromy determinant for the inverted pendulum.** For any interval length
`T : ℝ` and basepoint `t₀ : ℝ`, the determinant of `TauCeti.monodromyOp (pendulumJ p) T t₀`
equals `Real.exp (-p.cBar * T)`. -/
theorem det_monodromy_pendulum (p : InvertedPendulum) (T t₀ : ℝ) :
    (TauCeti.monodromyOp (pendulumJ p) T t₀).det = Real.exp (-p.cBar * T) := by
  rw [TauCeti.monodromyOp_def, TauCeti.det_linearPropagator_matrix (continuous_pendulumJ p)]
  simp_rw [trace_pendulumJ]
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm]

/-- Zeroth complex Fourier matrix coefficient `J₀` of the pendulum companion matrix. -/
@[expose]
noncomputable def pendulumJ0 (p : InvertedPendulum) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 1; -1, -(p.cBar : ℂ)]

/-- Unfolded matrix formula for `pendulumJ0`. -/
theorem pendulumJ0_def (p : InvertedPendulum) :
    pendulumJ0 p = !![(0 : ℂ), 1; -1, -(p.cBar : ℂ)] := rfl

/-- Entrywise evaluation of `pendulumJ0`. -/
@[simp, grind =] theorem pendulumJ0_apply (p : InvertedPendulum) (i j : Fin 2) :
    pendulumJ0 p i j =
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else -(p.cBar : ℂ)) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- First complex Fourier matrix coefficient `J₁` of the pendulum companion matrix. -/
@[expose]
noncomputable def pendulumJ1 (p : InvertedPendulum) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 0; -(p.aBar : ℂ) / 2, 0]

/-- Unfolded matrix formula for `pendulumJ1`. -/
theorem pendulumJ1_def (p : InvertedPendulum) :
    pendulumJ1 p = !![(0 : ℂ), 0; -(p.aBar : ℂ) / 2, 0] := rfl

/-- Entrywise evaluation of `pendulumJ1`. -/
@[simp, grind =] theorem pendulumJ1_apply (p : InvertedPendulum) (i j : Fin 2) :
    pendulumJ1 p i j =
      if i = 1 ∧ j = 0 then -(p.aBar : ℂ) / 2 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Negative-first complex Fourier matrix coefficient `J₋₁` of the pendulum companion
matrix. -/
@[expose]
noncomputable def pendulumJNeg1 (p : InvertedPendulum) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 0; -(p.aBar : ℂ) / 2, 0]

/-- Unfolded matrix formula for `pendulumJNeg1`. -/
theorem pendulumJNeg1_def (p : InvertedPendulum) :
    pendulumJNeg1 p = !![(0 : ℂ), 0; -(p.aBar : ℂ) / 2, 0] := rfl

/-- Entrywise evaluation of `pendulumJNeg1`. -/
@[simp, grind =] theorem pendulumJNeg1_apply (p : InvertedPendulum) (i j : Fin 2) :
    pendulumJNeg1 p i j =
      if i = 1 ∧ j = 0 then -(p.aBar : ℂ) / 2 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Equality `J₁ = J₋₁` of the harmonic Fourier modes of the cosine-driven pendulum. -/
theorem pendulumJ1_eq_pendulumJNeg1 (p : InvertedPendulum) :
    pendulumJ1 p = pendulumJNeg1 p := rfl

/-- Full `ℤ`-indexed Fourier coefficient sequence `k ↦ J_k` for the inverted pendulum
companion matrix, supported on `{-1, 0, 1}`. -/
@[expose]
noncomputable def pendulumJMode (p : InvertedPendulum) (k : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 then pendulumJ0 p
  else if k = 1 then pendulumJ1 p
  else if k = -1 then pendulumJNeg1 p
  else 0

/-- Unfolded definition of `pendulumJMode`. -/
theorem pendulumJMode_def (p : InvertedPendulum) (k : ℤ) :
    pendulumJMode p k =
      if k = 0 then pendulumJ0 p
      else if k = 1 then pendulumJ1 p
      else if k = -1 then pendulumJNeg1 p
      else 0 := rfl

/-- Evaluation of `pendulumJMode p` at mode `0`. -/
@[simp, grind =] theorem pendulumJMode_zero (p : InvertedPendulum) :
    pendulumJMode p 0 = pendulumJ0 p := by
  simp [pendulumJMode_def]

/-- Evaluation of `pendulumJMode p` at mode `1`. -/
@[simp, grind =] theorem pendulumJMode_one (p : InvertedPendulum) :
    pendulumJMode p 1 = pendulumJ1 p := by
  simp [pendulumJMode_def]

/-- Evaluation of `pendulumJMode p` at mode `-1`. -/
@[simp, grind =] theorem pendulumJMode_neg_one (p : InvertedPendulum) :
    pendulumJMode p (-1) = pendulumJNeg1 p := by
  simp [pendulumJMode_def]

/-- Vanishing of `pendulumJMode p k` for every harmonic `k ∉ ({-1, 0, 1} : Finset ℤ)`. -/
theorem pendulumJMode_eq_zero_of_not_mem (p : InvertedPendulum) {k : ℤ}
    (hk : k ∉ ({-1, 0, 1} : Finset ℤ)) : pendulumJMode p k = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [pendulumJMode_def, hk.1, hk.2.1, hk.2.2]

/-- **Exact Hill Fourier expansion of the inverted pendulum companion matrix.**
For every `p : InvertedPendulum` and `τ : ℝ`,
`(pendulumJ p τ).map Complex.ofReal =`
`ODE.hillFourierEval {-1, 0, 1} (pendulumJMode p) p.omegaBar τ`. -/
theorem pendulumJ_eq_hillFourierEval (p : InvertedPendulum) (τ : ℝ) :
    (pendulumJ p τ).map Complex.ofReal =
      ODE.hillFourierEval {-1, 0, 1} (pendulumJMode p) p.omegaBar τ := by
  ext i j
  rw [Matrix.map_apply, ODE.hillFourierEval_apply,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  fin_cases i <;> fin_cases j
  · simp [pendulumJ_apply]
  · simp [pendulumJ_apply]
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, pendulumJ_apply, one_ne_zero, ↓reduceIte,
      Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_cos, Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_mul,
      pendulumJMode_neg_one, pendulumJNeg1_apply, and_self, Int.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, pendulumJMode_zero, pendulumJ0_apply, pendulumJMode_one, pendulumJ1_apply]
    change -1 - (p.aBar : ℂ) * ((Complex.exp (((p.omegaBar : ℂ) * (τ : ℂ)) * Complex.I) +
        Complex.exp (-((p.omegaBar : ℂ) * (τ : ℂ)) * Complex.I)) / 2) = _
    have hexp_neg : Complex.exp (-(Complex.I * (p.omegaBar : ℂ) * (τ : ℂ))) =
        Complex.exp (-((p.omegaBar : ℂ) * (τ : ℂ)) * Complex.I) := by
      congr 1; ring
    have hexp_pos : Complex.exp (Complex.I * (p.omegaBar : ℂ) * (τ : ℂ)) =
        Complex.exp (((p.omegaBar : ℂ) * (τ : ℂ)) * Complex.I) := by
      congr 1; ring
    rw [hexp_neg, hexp_pos]; ring
  · simp [pendulumJ_apply]

/-! ### 4. Concrete Physical Pendulum Instantiations -/

/-- Concrete physical inverted pendulum family realizing normalized damping `C̄ = 0.001`,
natural frequency `ω₀ = 1`, normalized driving frequency `Ω̄ = 2`, and arbitrary normalized
amplitude `aBar`. -/
@[expose]
noncomputable def paperDampedPendulum (aBar : ℝ) : InvertedPendulum :=
  { M := 1, L := 1, k := 2, c := 1 / 1000, g := 1, A := aBar / 4, Ω := 2 }

/-- Field `M` of `paperDampedPendulum aBar`. -/
@[simp, grind =] theorem paperDampedPendulum_M (aBar : ℝ) :
    (paperDampedPendulum aBar).M = 1 := rfl

/-- Field `L` of `paperDampedPendulum aBar`. -/
@[simp, grind =] theorem paperDampedPendulum_L (aBar : ℝ) :
    (paperDampedPendulum aBar).L = 1 := rfl

/-- Field `k` of `paperDampedPendulum aBar`. -/
@[simp, grind =] theorem paperDampedPendulum_k (aBar : ℝ) :
    (paperDampedPendulum aBar).k = 2 := rfl

/-- Field `c` of `paperDampedPendulum aBar`. -/
@[simp, grind =] theorem paperDampedPendulum_c (aBar : ℝ) :
    (paperDampedPendulum aBar).c = 1 / 1000 := rfl

/-- Field `g` of `paperDampedPendulum aBar`. -/
@[simp, grind =] theorem paperDampedPendulum_g (aBar : ℝ) :
    (paperDampedPendulum aBar).g = 1 := rfl

/-- Field `A` of `paperDampedPendulum aBar`. -/
@[simp, grind =] theorem paperDampedPendulum_A (aBar : ℝ) :
    (paperDampedPendulum aBar).A = aBar / 4 := rfl

/-- Field `Ω` of `paperDampedPendulum aBar`. -/
@[simp, grind =] theorem paperDampedPendulum_Ω (aBar : ℝ) :
    (paperDampedPendulum aBar).Ω = 2 := rfl

/-- Physical well-posedness of `paperDampedPendulum aBar` for every real `aBar`. -/
theorem isPhysical_paperDampedPendulum (aBar : ℝ) :
    (paperDampedPendulum aBar).IsPhysical := by
  rw [InvertedPendulum.isPhysical_iff]
  norm_num [paperDampedPendulum]

/-- Natural frequency `ω₀ = 1` of `paperDampedPendulum aBar`. -/
@[simp, grind =] theorem paperDampedPendulum_omega0 (aBar : ℝ) :
    (paperDampedPendulum aBar).omega0 = 1 := by
  rw [InvertedPendulum.omega0_def]; norm_num

/-- Normalized damping factor `C̄ = 0.001` of `paperDampedPendulum aBar`. -/
@[simp, grind =] theorem paperDampedPendulum_cBar (aBar : ℝ) :
    (paperDampedPendulum aBar).cBar = 1 / 1000 := by
  rw [InvertedPendulum.cBar_def, paperDampedPendulum_omega0]; norm_num

/-- Normalized driving frequency `Ω̄ = 2` of `paperDampedPendulum aBar`. -/
@[simp, grind =] theorem paperDampedPendulum_omegaBar (aBar : ℝ) :
    (paperDampedPendulum aBar).omegaBar = 2 := by
  rw [InvertedPendulum.omegaBar_def, paperDampedPendulum_omega0]; norm_num

/-- Normalized driving amplitude `Ā = aBar` of `paperDampedPendulum aBar`. -/
@[simp, grind =] theorem paperDampedPendulum_aBar (aBar : ℝ) :
    (paperDampedPendulum aBar).aBar = aBar := by
  rw [InvertedPendulum.aBar_def, paperDampedPendulum_omega0]
  simp only [paperDampedPendulum_A, paperDampedPendulum_Ω, paperDampedPendulum_L]
  ring

/-- Dimensionless driving period `T̄ = π` of `paperDampedPendulum aBar`. -/
@[simp, grind =] theorem paperDampedPendulum_drivingPeriod (aBar : ℝ) :
    (paperDampedPendulum aBar).drivingPeriod = Real.pi := by
  rw [InvertedPendulum.drivingPeriod_def, paperDampedPendulum_omegaBar]
  ring

/-- Concrete physical inverted pendulum witnessing subharmonic lock-in with `C̄ = 1 / 80`,
`Ā = 1 / 20`, and `Ω̄ = 2` (`T̄ = π`). -/
@[expose]
noncomputable def lockInCounterexamplePendulum : InvertedPendulum :=
  { M := 1, L := 1, k := 2, c := 1 / 80, g := 1, A := 1 / 80, Ω := 2 }

/-- Field `M` of `lockInCounterexamplePendulum`. -/
@[simp, grind =] theorem lockInCounterexamplePendulum_M :
    lockInCounterexamplePendulum.M = 1 := rfl

/-- Field `L` of `lockInCounterexamplePendulum`. -/
@[simp, grind =] theorem lockInCounterexamplePendulum_L :
    lockInCounterexamplePendulum.L = 1 := rfl

/-- Field `k` of `lockInCounterexamplePendulum`. -/
@[simp, grind =] theorem lockInCounterexamplePendulum_k :
    lockInCounterexamplePendulum.k = 2 := rfl

/-- Field `c` of `lockInCounterexamplePendulum`. -/
@[simp, grind =] theorem lockInCounterexamplePendulum_c :
    lockInCounterexamplePendulum.c = 1 / 80 := rfl

/-- Field `g` of `lockInCounterexamplePendulum`. -/
@[simp, grind =] theorem lockInCounterexamplePendulum_g :
    lockInCounterexamplePendulum.g = 1 := rfl

/-- Field `A` of `lockInCounterexamplePendulum`. -/
@[simp, grind =] theorem lockInCounterexamplePendulum_A :
    lockInCounterexamplePendulum.A = 1 / 80 := rfl

/-- Field `Ω` of `lockInCounterexamplePendulum`. -/
@[simp, grind =] theorem lockInCounterexamplePendulum_Ω :
    lockInCounterexamplePendulum.Ω = 2 := rfl

/-- Physical well-posedness of `lockInCounterexamplePendulum`. -/
theorem isPhysical_lockInCounterexamplePendulum :
    lockInCounterexamplePendulum.IsPhysical := by
  rw [InvertedPendulum.isPhysical_iff]
  norm_num [lockInCounterexamplePendulum]

/-- Natural frequency `ω₀ = 1` of `lockInCounterexamplePendulum`. -/
@[simp, grind =] theorem lockInCounterexamplePendulum_omega0 :
    lockInCounterexamplePendulum.omega0 = 1 := by
  rw [InvertedPendulum.omega0_def]; norm_num

/-- Normalized damping factor `C̄ = 1 / 80` of `lockInCounterexamplePendulum`. -/
@[simp, grind =] theorem lockInCounterexamplePendulum_cBar :
    lockInCounterexamplePendulum.cBar = 1 / 80 := by
  rw [InvertedPendulum.cBar_def, lockInCounterexamplePendulum_omega0]; norm_num

/-- Normalized driving amplitude `Ā = 1 / 20` of `lockInCounterexamplePendulum`. -/
@[simp, grind =] theorem lockInCounterexamplePendulum_aBar :
    lockInCounterexamplePendulum.aBar = 1 / 20 := by
  rw [InvertedPendulum.aBar_def, lockInCounterexamplePendulum_omega0]; norm_num

/-- Normalized driving frequency `Ω̄ = 2` of `lockInCounterexamplePendulum`. -/
@[simp, grind =] theorem lockInCounterexamplePendulum_omegaBar :
    lockInCounterexamplePendulum.omegaBar = 2 := by
  rw [InvertedPendulum.omegaBar_def, lockInCounterexamplePendulum_omega0]; norm_num

/-- Dimensionless driving period `T̄ = π` of `lockInCounterexamplePendulum`. -/
@[simp, grind =] theorem lockInCounterexamplePendulum_drivingPeriod :
    lockInCounterexamplePendulum.drivingPeriod = Real.pi := by
  rw [InvertedPendulum.drivingPeriod_def, lockInCounterexamplePendulum_omegaBar]
  ring

end Papers.arxiv_2509_01805
