module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zepeng Wang and Juan Peypouquet, "Fast convex optimization via inertial systems with
asymptotically vanishing viscosity and Hessian-driven damping", arXiv:2506.21730v2 (2025-07-17),
https://arxiv.org/abs/2506.21730. Original paper copyright (c) 2025 Zepeng Wang and Juan
Peypouquet, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, definitions, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Inertial Dynamics Definitions and Lyapunov Energy Derivative

Definitions, trajectory API, parameterized Lyapunov energy, exact energy-derivative identity
(Proposition 2.1), and strong-convexity turning-time and energy-constant definitions for
second-order inertial differential equations combining asymptotically vanishing viscous damping
`(α / t) • ẋ(t)` and geometric Hessian-driven damping `β • ∇²f(x(t)) ẋ(t)` on an arbitrary real
Hilbert space `H` (`arXiv:2506.21730v2`, Sections 1 and 2).

## Main declarations

* `Papers.arxiv_2506_21730.IsAVDHTrajectoryOnIoi`,
  `Papers.arxiv_2506_21730.IsAVDTrajectoryOnIoi`,
  `Papers.arxiv_2506_21730.IsAVDHBasicTrajectoryOnIoi`,
  `Papers.arxiv_2506_21730.IsAVDHNesterovTrajectoryOnIoi`,
  `Papers.arxiv_2506_21730.IsAVDHIVPSolution`: continuous-time inertial ODE trajectories on
  `(0, ∞)` and initial-value problem solutions on `[0, ∞)` with initial data `(x₀, v₀)`.
* `Papers.arxiv_2506_21730.avdhEnergy`,
  `Papers.arxiv_2506_21730.sub_le_avdhEnergy_div`,
  `Papers.arxiv_2506_21730.hasDerivAt_avdhEnergy`,
  `Papers.arxiv_2506_21730.deriv_avdhEnergy`: parameterized Lyapunov energy `ε(t)` and its
  exact time-derivative identity along `(AVD-H)` trajectories.
* `Papers.arxiv_2506_21730.avdhStrongTurnTime`,
  `Papers.arxiv_2506_21730.avdhStrongTurnTime_pos`,
  `Papers.arxiv_2506_21730.avdhStrongConst`,
  `Papers.arxiv_2506_21730.avdhStrongConst_eq_avdhEnergy`: turning time and Lyapunov energy
  constant entering the strong-convexity convergence analysis under standard Lean axioms.

## Source correspondence

Read against `main.tex` (`arXiv:2506.21730v2`, Sections 1–2):

* Section 1, Eqs. (1.2), (1.3), (1.4), and `(AVD-H)` (`main.tex:88-104`):
  `Papers.arxiv_2506_21730.IsAVDHTrajectoryOnIoi`,
  `Papers.arxiv_2506_21730.IsAVDTrajectoryOnIoi`,
  `Papers.arxiv_2506_21730.IsAVDHBasicTrajectoryOnIoi`,
  `Papers.arxiv_2506_21730.IsAVDHNesterovTrajectoryOnIoi`,
  `Papers.arxiv_2506_21730.IsAVDHIVPSolution`,
  `Papers.arxiv_2506_21730.IsAVDHIVPSolution.of_contDiff`.
* Section 2, Eq. (2.1) and Proposition 2.1 (`main.tex:118-134`):
  `Papers.arxiv_2506_21730.avdhEnergy`,
  `Papers.arxiv_2506_21730.sub_le_avdhEnergy_div`,
  `Papers.arxiv_2506_21730.hasDerivAt_avdhEnergy`,
  `Papers.arxiv_2506_21730.deriv_avdhEnergy`.
* Section 2.2 (strong convexity, `main.tex:261-267`):
  `Papers.arxiv_2506_21730.avdhStrongTurnTime`,
  `Papers.arxiv_2506_21730.avdhStrongTurnTime_pos`,
  `Papers.arxiv_2506_21730.avdhStrongConst`,
  `Papers.arxiv_2506_21730.avdhStrongConst_eq_avdhEnergy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21730

open Filter InnerProductSpace Set
open scoped RealInnerProductSpace Topology

/-! ### Private inner-product calculus helpers -/

section InnerProductHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasDerivAt_half_norm_sq {u : ℝ → H} {u' : H} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖u s‖ ^ 2) ⟪u t, u'⟫_ℝ t := by
  have hin : HasDerivAt (fun s : ℝ ↦ ⟪u s, u s⟫_ℝ) (⟪u t, u'⟫_ℝ + ⟪u', u t⟫_ℝ) t := hu.inner ℝ hu
  have heq : (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖u s‖ ^ 2) = fun s : ℝ ↦ (1 / 2 : ℝ) * ⟪u s, u s⟫_ℝ :=
    funext fun _ ↦ by rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact (hin.const_mul (1 / 2 : ℝ)).congr_deriv (by rw [real_inner_comm u' (u t)]; ring)

end InnerProductHelpers

/-! ### Section 1: Continuous-time inertial ODE systems -/

section Trajectories

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Trajectory of the general inertial system with asymptotically vanishing viscosity and
Hessian-driven damping on `(0, ∞)`:
`ẍ(t) + (α / t) • ẋ(t) + β • ∇²f(x(t))(ẋ(t)) + (γ + r / t) • ∇f(x(t)) = 0` for all `t > 0`. -/
def IsAVDHTrajectoryOnIoi (α β γ r : ℝ) (f : H → ℝ) (x : ℝ → H) : Prop :=
  (∀ t > 0, DifferentiableAt ℝ x t) ∧
    (∀ t > 0, DifferentiableAt ℝ (deriv x) t) ∧
    ∀ t > 0, deriv (deriv x) t + (α / t) • deriv x t +
      β • fderiv ℝ (gradient f) (x t) (deriv x t) + (γ + r / t) • gradient f (x t) = 0

/-- Defining formula for `IsAVDHTrajectoryOnIoi`. -/
theorem isAVDHTrajectoryOnIoi_def (α β γ r : ℝ) (f : H → ℝ) (x : ℝ → H) :
    IsAVDHTrajectoryOnIoi α β γ r f x =
      ((∀ t > 0, DifferentiableAt ℝ x t) ∧
        (∀ t > 0, DifferentiableAt ℝ (deriv x) t) ∧
        ∀ t > 0, deriv (deriv x) t + (α / t) • deriv x t +
          β • fderiv ℝ (gradient f) (x t) (deriv x t) + (γ + r / t) • gradient f (x t) = 0) := by
  rfl

@[simp, grind =]
theorem isAVDHTrajectoryOnIoi_iff {α β γ r : ℝ} {f : H → ℝ} {x : ℝ → H} :
    IsAVDHTrajectoryOnIoi α β γ r f x ↔
      (∀ t > 0, DifferentiableAt ℝ x t) ∧
        (∀ t > 0, DifferentiableAt ℝ (deriv x) t) ∧
        ∀ t > 0, deriv (deriv x) t + (α / t) • deriv x t +
          β • fderiv ℝ (gradient f) (x t) (deriv x t) + (γ + r / t) • gradient f (x t) = 0 := by
  rfl

namespace IsAVDHTrajectoryOnIoi

/-- First-order differentiability of an `(AVD-H)` trajectory at `t > 0`. -/
theorem differentiableAt {α β γ r : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hx : IsAVDHTrajectoryOnIoi α β γ r f x) {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ x t :=
  hx.1 t ht

/-- Differentiability of the velocity `deriv x` of an `(AVD-H)` trajectory at `t > 0`. -/
theorem differentiableAt_deriv {α β γ r : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hx : IsAVDHTrajectoryOnIoi α β γ r f x) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (deriv x) t := hx.2.1 t ht

/-- Pointwise `(AVD-H)` differential equation at `t > 0`. -/
theorem ode_eq_zero {α β γ r : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hx : IsAVDHTrajectoryOnIoi α β γ r f x) {t : ℝ} (ht : 0 < t) :
    deriv (deriv x) t + (α / t) • deriv x t +
      β • fderiv ℝ (gradient f) (x t) (deriv x t) + (γ + r / t) • gradient f (x t) = 0 :=
  hx.2.2 t ht

/-- Explicit expression for the acceleration `deriv (deriv x) t` along an `(AVD-H)` trajectory
for `t > 0`. -/
theorem deriv_deriv_eq {α β γ r : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hx : IsAVDHTrajectoryOnIoi α β γ r f x) {t : ℝ} (ht : 0 < t) :
    deriv (deriv x) t = -((α / t) • deriv x t) -
      β • fderiv ℝ (gradient f) (x t) (deriv x t) - (γ + r / t) • gradient f (x t) := by
  have h := hx.ode_eq_zero ht
  calc
    deriv (deriv x) t = (deriv (deriv x) t + (α / t) • deriv x t +
        β • fderiv ℝ (gradient f) (x t) (deriv x t) + (γ + r / t) • gradient f (x t)) -
        (α / t) • deriv x t - β • fderiv ℝ (gradient f) (x t) (deriv x t) -
        (γ + r / t) • gradient f (x t) := by abel
    _ = _ := by rw [h]; abel

end IsAVDHTrajectoryOnIoi

/-- Su–Boyd–Candès inertial system with asymptotically vanishing viscous damping (`β = 0`,
`γ = 1`, `r = 0`): `ẍ(t) + (α / t) • ẋ(t) + ∇f(x(t)) = 0` for `t > 0`. -/
def IsAVDTrajectoryOnIoi (α : ℝ) (f : H → ℝ) (x : ℝ → H) : Prop :=
  IsAVDHTrajectoryOnIoi α 0 1 0 f x

/-- Defining formula for `IsAVDTrajectoryOnIoi`. -/
theorem isAVDTrajectoryOnIoi_def (α : ℝ) (f : H → ℝ) (x : ℝ → H) :
    IsAVDTrajectoryOnIoi α f x = IsAVDHTrajectoryOnIoi α 0 1 0 f x := by rfl

@[simp, grind =]
theorem isAVDTrajectoryOnIoi_iff {α : ℝ} {f : H → ℝ} {x : ℝ → H} :
    IsAVDTrajectoryOnIoi α f x ↔ (∀ t > 0, DifferentiableAt ℝ x t) ∧
      (∀ t > 0, DifferentiableAt ℝ (deriv x) t) ∧
      ∀ t > 0, deriv (deriv x) t + (α / t) • deriv x t + gradient f (x t) = 0 := by
  simp [isAVDTrajectoryOnIoi_def]

/-- Attouch–Peypouquet–Redont inertial system with Hessian-driven damping (`γ = 1`, `r = 0`):
`ẍ(t) + (α / t) • ẋ(t) + β • ∇²f(x(t))(ẋ(t)) + ∇f(x(t)) = 0` for `t > 0`. -/
def IsAVDHBasicTrajectoryOnIoi (α β : ℝ) (f : H → ℝ) (x : ℝ → H) : Prop :=
  IsAVDHTrajectoryOnIoi α β 1 0 f x

/-- Defining formula for `IsAVDHBasicTrajectoryOnIoi`. -/
theorem isAVDHBasicTrajectoryOnIoi_def (α β : ℝ) (f : H → ℝ) (x : ℝ → H) :
    IsAVDHBasicTrajectoryOnIoi α β f x = IsAVDHTrajectoryOnIoi α β 1 0 f x := by rfl

@[simp, grind =]
theorem isAVDHBasicTrajectoryOnIoi_iff {α β : ℝ} {f : H → ℝ} {x : ℝ → H} :
    IsAVDHBasicTrajectoryOnIoi α β f x ↔ (∀ t > 0, DifferentiableAt ℝ x t) ∧
      (∀ t > 0, DifferentiableAt ℝ (deriv x) t) ∧
      ∀ t > 0, deriv (deriv x) t + (α / t) • deriv x t +
        β • fderiv ℝ (gradient f) (x t) (deriv x t) + gradient f (x t) = 0 := by
  simp [isAVDHBasicTrajectoryOnIoi_def]

/-- Shi–Du–Jordan–Su high-resolution limiting ODE for Nesterov's accelerated gradient method
(`α = 3`, `β = √s`, `γ = 1`, `r = 3 * √s / 2`):
`ẍ(t) + (3 / t) • ẋ(t) + √s • ∇²f(x(t))(ẋ(t)) + (1 + 3 * √s / (2 * t)) • ∇f(x(t)) = 0`. -/
def IsAVDHNesterovTrajectoryOnIoi (s : ℝ) (f : H → ℝ) (x : ℝ → H) : Prop :=
  IsAVDHTrajectoryOnIoi 3 (Real.sqrt s) 1 (3 * Real.sqrt s / 2) f x

/-- Defining formula for `IsAVDHNesterovTrajectoryOnIoi`. -/
theorem isAVDHNesterovTrajectoryOnIoi_def (s : ℝ) (f : H → ℝ) (x : ℝ → H) :
    IsAVDHNesterovTrajectoryOnIoi s f x =
      IsAVDHTrajectoryOnIoi 3 (Real.sqrt s) 1 (3 * Real.sqrt s / 2) f x := by rfl

@[simp, grind =]
theorem isAVDHNesterovTrajectoryOnIoi_iff {s : ℝ} {f : H → ℝ} {x : ℝ → H} :
    IsAVDHNesterovTrajectoryOnIoi s f x ↔ (∀ t > 0, DifferentiableAt ℝ x t) ∧
      (∀ t > 0, DifferentiableAt ℝ (deriv x) t) ∧
      ∀ t > 0, deriv (deriv x) t + (3 / t) • deriv x t +
        Real.sqrt s • fderiv ℝ (gradient f) (x t) (deriv x t) +
        (1 + 3 * Real.sqrt s / 2 / t) • gradient f (x t) = 0 := by
  simp [isAVDHNesterovTrajectoryOnIoi_def]

/-- Initial-value problem solution for `(AVD-H)` on `[0, ∞)` with initial position `x 0 = x₀`,
right-continuity of `x` at `0`, and right-hand initial velocity `lim_{t → 0⁺} ẋ(t) = v₀`. -/
def IsAVDHIVPSolution (α β γ r : ℝ) (f : H → ℝ) (x₀ v₀ : H) (x : ℝ → H) : Prop :=
  IsAVDHTrajectoryOnIoi α β γ r f x ∧ x 0 = x₀ ∧
    ContinuousWithinAt x (Ici 0) 0 ∧ Tendsto (deriv x) (𝓝[>] 0) (𝓝 v₀)

/-- Defining formula for `IsAVDHIVPSolution`. -/
theorem isAVDHIVPSolution_def (α β γ r : ℝ) (f : H → ℝ) (x₀ v₀ : H) (x : ℝ → H) :
    IsAVDHIVPSolution α β γ r f x₀ v₀ x = (IsAVDHTrajectoryOnIoi α β γ r f x ∧ x 0 = x₀ ∧
      ContinuousWithinAt x (Ici 0) 0 ∧ Tendsto (deriv x) (𝓝[>] 0) (𝓝 v₀)) := by rfl

@[simp, grind =]
theorem isAVDHIVPSolution_iff {α β γ r : ℝ} {f : H → ℝ} {x₀ v₀ : H} {x : ℝ → H} :
    IsAVDHIVPSolution α β γ r f x₀ v₀ x ↔ IsAVDHTrajectoryOnIoi α β γ r f x ∧ x 0 = x₀ ∧
      ContinuousWithinAt x (Ici 0) 0 ∧ Tendsto (deriv x) (𝓝[>] 0) (𝓝 v₀) := by rfl

namespace IsAVDHIVPSolution

/-- Underlying `(AVD-H)` trajectory on `(0, ∞)` of an initial-value problem solution. -/
theorem trajectory {α β γ r : ℝ} {f : H → ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hx : IsAVDHIVPSolution α β γ r f x₀ v₀ x) : IsAVDHTrajectoryOnIoi α β γ r f x := hx.1

/-- Initial position `x 0 = x₀` of an `(AVD-H)` initial-value problem solution. -/
theorem apply_zero {α β γ r : ℝ} {f : H → ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hx : IsAVDHIVPSolution α β γ r f x₀ v₀ x) : x 0 = x₀ := hx.2.1

/-- Right-continuity of `x` at `0` for an `(AVD-H)` initial-value problem solution. -/
theorem continuousWithinAt_zero {α β γ r : ℝ} {f : H → ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hx : IsAVDHIVPSolution α β γ r f x₀ v₀ x) : ContinuousWithinAt x (Ici 0) 0 := hx.2.2.1

/-- Right-hand initial velocity `Tendsto (deriv x) (𝓝[>] 0) (𝓝 v₀)` of an `(AVD-H)` initial-value
problem solution. -/
theorem tendsto_deriv_zero {α β γ r : ℝ} {f : H → ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hx : IsAVDHIVPSolution α β γ r f x₀ v₀ x) : Tendsto (deriv x) (𝓝[>] 0) (𝓝 v₀) := hx.2.2.2

/-- Constructor for `IsAVDHIVPSolution` from a globally `C²` curve `x : ℝ → H` satisfying
`x 0 = x₀`, `deriv x 0 = v₀`, and the `(AVD-H)` differential equation on `(0, ∞)`. -/
theorem of_contDiff {α β γ r : ℝ} {f : H → ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hsmooth : ContDiff ℝ 2 x) (hx₀ : x 0 = x₀) (hv₀ : deriv x 0 = v₀)
    (hode : ∀ t > 0, deriv (deriv x) t + (α / t) • deriv x t +
      β • fderiv ℝ (gradient f) (x t) (deriv x t) + (γ + r / t) • gradient f (x t) = 0) :
    IsAVDHIVPSolution α β γ r f x₀ v₀ x := by
  have hx_diff : Differentiable ℝ x := hsmooth.differentiable (by decide)
  have hderiv_eq : deriv x = fun t : ℝ ↦ (fderiv ℝ x t) 1 := rfl
  have hderiv_cd : ContDiff ℝ 1 (deriv x) := by
    rw [hderiv_eq]
    exact (hsmooth.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hderiv_diff : Differentiable ℝ (deriv x) := hderiv_cd.differentiable one_ne_zero
  refine ⟨⟨fun t _ ↦ hx_diff t, fun t _ ↦ hderiv_diff t, hode⟩,
    hx₀, hsmooth.continuous.continuousWithinAt, ?_⟩
  rw [← hv₀]
  exact (hderiv_cd.continuous.tendsto 0).mono_left nhdsWithin_le_nhds

end IsAVDHIVPSolution

end Trajectories

/-! ### Section 2: Lyapunov energy and its exact time derivative -/

section Energy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Parameterized Lyapunov energy function along a trajectory `x : ℝ → H`:
`ε(t) = (1 / 2) * ‖ẋ(t) + β • ∇f(x(t))‖ ^ 2 + (ω / 2) * ‖ẋ(t)‖ ^ 2 + θ * (f(x(t)) - fStar)`. -/
def avdhEnergy (β ω θ fStar : ℝ) (f : H → ℝ) (x : ℝ → H) (t : ℝ) : ℝ :=
  (1 / 2) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 + (ω / 2) * ‖deriv x t‖ ^ 2 +
    θ * (f (x t) - fStar)

/-- Defining formula for `avdhEnergy`. -/
theorem avdhEnergy_def (β ω θ fStar : ℝ) (f : H → ℝ) (x : ℝ → H) (t : ℝ) :
    avdhEnergy β ω θ fStar f x t = (1 / 2) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 +
      (ω / 2) * ‖deriv x t‖ ^ 2 + θ * (f (x t) - fStar) := by rfl

@[simp, grind =]
theorem avdhEnergy_apply (β ω θ fStar : ℝ) (f : H → ℝ) (x : ℝ → H) (t : ℝ) :
    avdhEnergy β ω θ fStar f x t = (1 / 2) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 +
      (ω / 2) * ‖deriv x t‖ ^ 2 + θ * (f (x t) - fStar) := by rfl

/-- Objective suboptimality upper bound `f (x t) - fStar ≤ avdhEnergy β ω θ fStar f x t / θ` when
`0 < θ` and `0 ≤ ω`. -/
theorem sub_le_avdhEnergy_div {β ω θ fStar : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hθ : 0 < θ) (hω : 0 ≤ ω) (t : ℝ) :
    f (x t) - fStar ≤ avdhEnergy β ω θ fStar f x t / θ := by
  rw [le_div_iff₀' hθ, avdhEnergy_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 := by positivity
  have h2 : 0 ≤ (ω / 2) * ‖deriv x t‖ ^ 2 :=
    mul_nonneg (div_nonneg hω zero_le_two) (sq_nonneg _)
  linarith

private lemma hasDerivAt_comp_gradient {f : H → ℝ} {x : ℝ → H} {x' : H} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x t)) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s : ℝ ↦ f (x s)) ⟪gradient f (x t), x'⟫_ℝ t := by
  simpa [Function.comp_def, toDual_apply_apply] using
    (hf.hasGradientAt.hasFDerivAt).comp_hasDerivAt t hx

/-- **Exact Lyapunov energy derivative along `(AVD-H)` trajectories (`HasDerivAt` form).**
When `1 + ω ≠ 0`, `r = α * β / (1 + ω)`, and `θ = (1 + ω) * γ - ω * η * β ^ 2 / (1 + ω)`, the
energy `avdhEnergy β ω θ fStar f x` is differentiable at every `t > 0` with explicit derivative
decomposing the kinetic, gradient-norm, and Hessian-damping dissipation terms. -/
theorem hasDerivAt_avdhEnergy {α β γ r ω η θ fStar : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (gradient f))
    (hx : IsAVDHTrajectoryOnIoi α β γ r f x) (hω : 1 + ω ≠ 0)
    (hr : r = α * β / (1 + ω)) (hθ : θ = (1 + ω) * γ - ω * η * β ^ 2 / (1 + ω))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (avdhEnergy β ω θ fStar f x)
      (-(2 * α / t) *
          ((1 / 2) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 + (ω / 2) * ‖deriv x t‖ ^ 2) -
        (ω * η * β / (1 + ω)) *
          ((1 / 2) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 + (ω / 2) * ‖deriv x t‖ ^ 2) -
        (β / (1 + ω)) *
          (θ + ω * (1 - ω) / (2 * (1 + ω)) * η * β ^ 2 - ω * α * β / t) *
          ‖gradient f (x t)‖ ^ 2 -
        ω * β * ⟪fderiv ℝ (gradient f) (x t) (deriv x t), deriv x t⟫_ℝ +
        (ω * η * β / 2) * ‖deriv x t‖ ^ 2) t := by
  set v : H := deriv x t
  set g : H := gradient f (x t)
  set Hv : H := fderiv ℝ (gradient f) (x t) v
  set a : H := deriv (deriv x) t
  have hxt : HasDerivAt x v t := (hx.differentiableAt ht).hasDerivAt
  have hvt : HasDerivAt (deriv x) a t := (hx.differentiableAt_deriv ht).hasDerivAt
  have hgt : HasDerivAt (fun s : ℝ ↦ gradient f (x s)) Hv t :=
    ((hgrad (x t)).hasFDerivAt).comp_hasDerivAt t hxt
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖deriv x s + β • gradient f (x s)‖ ^ 2)
      ⟪v + β • g, a + β • Hv⟫_ℝ t :=
    hasDerivAt_half_norm_sq (hvt.add (hgt.const_smul β))
  have h2 : HasDerivAt (fun s : ℝ ↦ (ω / 2) * ‖deriv x s‖ ^ 2) (ω * ⟪v, a⟫_ℝ) t := by
    have hns := (hasDerivAt_half_norm_sq hvt).const_mul ω
    have hfun : (fun s : ℝ ↦ ω * ((1 / 2 : ℝ) * ‖deriv x s‖ ^ 2)) =
        fun s : ℝ ↦ (ω / 2) * ‖deriv x s‖ ^ 2 := funext fun _ ↦ by ring
    rwa [hfun] at hns
  have h3 : HasDerivAt (fun s : ℝ ↦ θ * (f (x s) - fStar)) (θ * ⟪g, v⟫_ℝ) t :=
    ((hasDerivAt_comp_gradient (hf (x t)) hxt).sub_const fStar).const_mul θ
  refine ((h1.add h2).add h3).congr_deriv ?_
  have ha_eq : a = -((α / t) • v) - β • Hv - (γ + r / t) • g := hx.deriv_deriv_eq ht
  have ha_Hv : a + β • Hv = -((α / t) • v) - (γ + r / t) • g := by rw [ha_eq]; abel
  have hin1 : ⟪v + β • g, a + β • Hv⟫_ℝ =
      -(α / t) * ‖v‖ ^ 2 - (γ + r / t + α * β / t) * ⟪g, v⟫_ℝ - β * (γ + r / t) * ‖g‖ ^ 2 := by
    rw [ha_Hv, inner_add_left, inner_sub_right, inner_sub_right, inner_neg_right, inner_neg_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm g v]
    ring
  have hin2 : ⟪v, a⟫_ℝ = -(α / t) * ‖v‖ ^ 2 - β * ⟪Hv, v⟫_ℝ - (γ + r / t) * ⟪g, v⟫_ℝ := by
    rw [ha_eq, inner_sub_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm Hv v, real_inner_comm g v]
    ring
  have hnsq : ‖v + β • g‖ ^ 2 = ‖v‖ ^ 2 + 2 * β * ⟪g, v⟫_ℝ + β ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm g v]
    ring
  change ⟪v + β • g, a + β • Hv⟫_ℝ + ω * ⟪v, a⟫_ℝ + θ * ⟪g, v⟫_ℝ =
    -(2 * α / t) * ((1 / 2) * ‖v + β • g‖ ^ 2 + (ω / 2) * ‖v‖ ^ 2) -
      (ω * η * β / (1 + ω)) * ((1 / 2) * ‖v + β • g‖ ^ 2 + (ω / 2) * ‖v‖ ^ 2) -
      (β / (1 + ω)) * (θ + ω * (1 - ω) / (2 * (1 + ω)) * η * β ^ 2 - ω * α * β / t) * ‖g‖ ^ 2 -
      ω * β * ⟪Hv, v⟫_ℝ + (ω * η * β / 2) * ‖v‖ ^ 2
  rw [hin1, hin2, hnsq, hr, hθ]
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp
  ring

/-- **Exact Lyapunov energy derivative along `(AVD-H)` trajectories (`deriv` form).** -/
theorem deriv_avdhEnergy {α β γ r ω η θ fStar : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (gradient f))
    (hx : IsAVDHTrajectoryOnIoi α β γ r f x) (hω : 1 + ω ≠ 0)
    (hr : r = α * β / (1 + ω)) (hθ : θ = (1 + ω) * γ - ω * η * β ^ 2 / (1 + ω))
    {t : ℝ} (ht : 0 < t) :
    deriv (avdhEnergy β ω θ fStar f x) t =
      -(2 * α / t) *
          ((1 / 2) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 + (ω / 2) * ‖deriv x t‖ ^ 2) -
        (ω * η * β / (1 + ω)) *
          ((1 / 2) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 + (ω / 2) * ‖deriv x t‖ ^ 2) -
        (β / (1 + ω)) *
          (θ + ω * (1 - ω) / (2 * (1 + ω)) * η * β ^ 2 - ω * α * β / t) *
          ‖gradient f (x t)‖ ^ 2 -
        ω * β * ⟪fderiv ℝ (gradient f) (x t) (deriv x t), deriv x t⟫_ℝ +
        (ω * η * β / 2) * ‖deriv x t‖ ^ 2 :=
  (hasDerivAt_avdhEnergy hf hgrad hx hω hr hθ ht).deriv

end Energy

/-! ### Section 2.2: Strong-convexity turning time and energy constant -/

section StrongConvexityDefs

/-- Turning time `T = 4 * α / (μ * β) + 4 * α * β / (4 * γ - μ * β ^ 2)` entering the
strong-convexity convergence estimate for `(AVD-H)`. -/
def avdhStrongTurnTime (α β γ μ : ℝ) : ℝ :=
  4 * α / (μ * β) + 4 * α * β / (4 * γ - μ * β ^ 2)

/-- Defining formula for `avdhStrongTurnTime`. -/
theorem avdhStrongTurnTime_def (α β γ μ : ℝ) :
    avdhStrongTurnTime α β γ μ = 4 * α / (μ * β) + 4 * α * β / (4 * γ - μ * β ^ 2) := by rfl

@[simp, grind =]
theorem avdhStrongTurnTime_apply (α β γ μ : ℝ) :
    avdhStrongTurnTime α β γ μ = 4 * α / (μ * β) + 4 * α * β / (4 * γ - μ * β ^ 2) := by rfl

/-- Positivity of `avdhStrongTurnTime α β γ μ` when `0 < α`, `0 < β`, `0 < μ`, and
`(1 / 4) * μ * β ^ 2 < γ`. -/
theorem avdhStrongTurnTime_pos {α β γ μ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμ : 0 < μ) (hγ : (1 / 4) * μ * β ^ 2 < γ) :
    0 < avdhStrongTurnTime α β γ μ := by
  rw [avdhStrongTurnTime_def]
  have hden : 0 < 4 * γ - μ * β ^ 2 := by linarith
  positivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Energy constant `C_T = ε(T)` at time `T` for the `ω = 1` strong-convexity Lyapunov function:
`(1 / 2) * ‖ẋ(T) + β • ∇f(x(T))‖ ^ 2 + (1 / 2) * ‖ẋ(T)‖ ^ 2 +
  (2 * γ - (1 / 2) * μ * β ^ 2) * (f(x(T)) - fStar)`. -/
def avdhStrongConst (β γ μ fStar : ℝ) (f : H → ℝ) (x : ℝ → H) (T : ℝ) : ℝ :=
  (1 / 2) * ‖deriv x T + β • gradient f (x T)‖ ^ 2 + (1 / 2) * ‖deriv x T‖ ^ 2 +
    (2 * γ - (1 / 2) * μ * β ^ 2) * (f (x T) - fStar)

/-- Defining formula for `avdhStrongConst`. -/
theorem avdhStrongConst_def (β γ μ fStar : ℝ) (f : H → ℝ) (x : ℝ → H) (T : ℝ) :
    avdhStrongConst β γ μ fStar f x T =
      (1 / 2) * ‖deriv x T + β • gradient f (x T)‖ ^ 2 + (1 / 2) * ‖deriv x T‖ ^ 2 +
        (2 * γ - (1 / 2) * μ * β ^ 2) * (f (x T) - fStar) := by rfl

@[simp, grind =]
theorem avdhStrongConst_apply (β γ μ fStar : ℝ) (f : H → ℝ) (x : ℝ → H) (T : ℝ) :
    avdhStrongConst β γ μ fStar f x T =
      (1 / 2) * ‖deriv x T + β • gradient f (x T)‖ ^ 2 + (1 / 2) * ‖deriv x T‖ ^ 2 +
        (2 * γ - (1 / 2) * μ * β ^ 2) * (f (x T) - fStar) := by rfl

/-- Identification of `avdhStrongConst` with `avdhEnergy` at `ω = 1` and
`θ = 2 * γ - (1 / 2) * μ * β ^ 2`. -/
theorem avdhStrongConst_eq_avdhEnergy (β γ μ fStar : ℝ) (f : H → ℝ) (x : ℝ → H) (T : ℝ) :
    avdhStrongConst β γ μ fStar f x T =
      avdhEnergy β 1 (2 * γ - (1 / 2) * μ * β ^ 2) fStar f x T := by simp

end StrongConvexityDefs

end Papers.arxiv_2506_21730

end
