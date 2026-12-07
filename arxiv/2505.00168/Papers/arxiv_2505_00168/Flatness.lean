module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïck Degorre, Emmanuel Delaleau, Cédric
   Join, Michel Fliess, "Guidance and Control of Unmanned Surface Vehicles via HEOL",
   arXiv:2505.00168 (v1), https://arxiv.org/abs/2505.00168. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00168.VehicleModels
public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Differential Flatness of the Circular-Hull Hovercraft Model

This module formalizes the differential flatness of the circular-hull hovercraft maneuvering
model with flat output `(x, y)` from Section 3.1–3.2 (`sect:demo_flat`, equations
`eq:psi_flat`–`eq:tauu_flat`) and Remark 1 of Loïck Degorre, Emmanuel Delaleau, Cédric Join,
and Michel Fliess, *Guidance and Control of Unmanned Surface Vehicles via HEOL*
(`arXiv:2505.00168v1`).

All definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main Definitions & Results

- `PlanarFlatTrajectory` & `PlanarFlatTrajectory.IsC2`: Twice-differentiable planar flat output
  trajectory carrier `(x, \dot{x}, \ddot{x}, y, \dot{y}, \ddot{y})`.
- `flatPsiArctan`, `flatSurgeVel`, `flatSwayVel`, `flatSurgeForce`, `flatYawMoment`: The
  differential flatness parameterization expressing heading `ψ`, surge/sway velocities `(u, v)`,
  surge force `F_u`, and yaw moment `Γ_r` in terms of the flat output `(x, y)` and its time
  derivatives (`eq:psi_flat`–`eq:tauu_flat`).
- `hovercraft_implies_flatness`: Forward flatness theorem showing that every `C^2` hovercraft
  solution satisfies all flatness algebraic and differential relations.
- `flatness_reconstruction_implies_hovercraft` & `flatness_arctan_implies_hovercraft`: Converse
  flatness theorems reconstructing a complete hovercraft solution `(traj, ctrl)` from a `C^2`
  planar flat trajectory away from the `arctan` denominator singularity
  `\ddot{x} + \beta \dot{x} = 0`.
- `flatPsiArctan2`, `flatPsiArctan2_eq_flatPsiArctan_of_pos`, `flatSurgeForce_arctan2_cos_sin`,
  and `flatness_arctan2_implies_hovercraft`: Singularity-free four-quadrant `Real.arctan2`
  heading reconstruction (Remark 1 of `arXiv:2505.00168v1`), valid even across points where
  `\ddot{x} + \beta \dot{x} = 0`.
-/

public section

namespace Papers.arxiv_2505_00168

/-! ### 1. Planar Flat Output Trajectory Carrier -/

/-- Planar flat output trajectory `(x, \dot{x}, \ddot{x}, y, \dot{y}, \ddot{y})` for the
circular-hull hovercraft model (Section 3.1–3.2 `sect:demo_flat` of `arXiv:2505.00168v1`). -/
@[ext]
structure PlanarFlatTrajectory where
  /-- Inertial longitudinal coordinate `x(t)`. -/
  x : ℝ → ℝ
  /-- First time derivative `\dot{x}(t)`. -/
  dx : ℝ → ℝ
  /-- Second time derivative `\ddot{x}(t)`. -/
  ddx : ℝ → ℝ
  /-- Inertial transverse coordinate `y(t)`. -/
  y : ℝ → ℝ
  /-- First time derivative `\dot{y}(t)`. -/
  dy : ℝ → ℝ
  /-- Second time derivative `\ddot{y}(t)`. -/
  ddy : ℝ → ℝ

/-- Twice-differentiability predicate for a `PlanarFlatTrajectory`: `dx = \dot{x}`,
`ddx = \ddot{x}`, `dy = \dot{y}`, and `ddy = \ddot{y}` everywhere on `ℝ`. -/
def PlanarFlatTrajectory.IsC2 (z : PlanarFlatTrajectory) : Prop :=
  ∀ t : ℝ,
    HasDerivAt z.x (z.dx t) t ∧
    HasDerivAt z.dx (z.ddx t) t ∧
    HasDerivAt z.y (z.dy t) t ∧
    HasDerivAt z.dy (z.ddy t) t

/-- Definitional equality for `PlanarFlatTrajectory.IsC2`. -/
theorem PlanarFlatTrajectory.isC2_def :
    PlanarFlatTrajectory.IsC2 = fun z ↦
      ∀ t : ℝ,
        HasDerivAt z.x (z.dx t) t ∧
        HasDerivAt z.dx (z.ddx t) t ∧
        HasDerivAt z.y (z.dy t) t ∧
        HasDerivAt z.dy (z.ddy t) t := by
  rfl

/-- Characterization of `PlanarFlatTrajectory.IsC2`. -/
@[simp]
theorem PlanarFlatTrajectory.isC2_iff (z : PlanarFlatTrajectory) :
    z.IsC2 ↔
      ∀ t : ℝ,
        HasDerivAt z.x (z.dx t) t ∧
        HasDerivAt z.dx (z.ddx t) t ∧
        HasDerivAt z.y (z.dy t) t ∧
        HasDerivAt z.dy (z.ddy t) t := by
  rfl

/-- First derivative `\dot{x} = dx` along a `C^2` planar flat trajectory. -/
theorem PlanarFlatTrajectory.IsC2.hasDerivAt_x
    {z : PlanarFlatTrajectory} (hz : z.IsC2) (t : ℝ) :
    HasDerivAt z.x (z.dx t) t :=
  (hz t).1

/-- Second derivative `\ddot{x} = ddx` along a `C^2` planar flat trajectory. -/
theorem PlanarFlatTrajectory.IsC2.hasDerivAt_dx
    {z : PlanarFlatTrajectory} (hz : z.IsC2) (t : ℝ) :
    HasDerivAt z.dx (z.ddx t) t :=
  (hz t).2.1

/-- First derivative `\dot{y} = dy` along a `C^2` planar flat trajectory. -/
theorem PlanarFlatTrajectory.IsC2.hasDerivAt_y
    {z : PlanarFlatTrajectory} (hz : z.IsC2) (t : ℝ) :
    HasDerivAt z.y (z.dy t) t :=
  (hz t).2.2.1

/-- Second derivative `\ddot{y} = ddy` along a `C^2` planar flat trajectory. -/
theorem PlanarFlatTrajectory.IsC2.hasDerivAt_dy
    {z : PlanarFlatTrajectory} (hz : z.IsC2) (t : ℝ) :
    HasDerivAt z.dy (z.ddy t) t :=
  (hz t).2.2.2

/-! ### 2. Differential Flatness Parameterization (`eq:psi_flat`–`eq:tauu_flat`) -/

/-- Principal-branch arctangent heading angle `ψ = \arctan((\ddot{y} + \beta \dot{y}) /
(\ddot{x} + \beta \dot{x}))` (`eq:psi_flat` in Section 3.2 of `arXiv:2505.00168v1`). -/
noncomputable def flatPsiArctan (β : ℝ) (z : PlanarFlatTrajectory) (t : ℝ) : ℝ :=
  Real.arctan ((z.ddy t + β * z.dy t) / (z.ddx t + β * z.dx t))

/-- Definitional equality for `flatPsiArctan`. -/
theorem flatPsiArctan_def :
    flatPsiArctan = fun β z t ↦
      Real.arctan ((z.ddy t + β * z.dy t) / (z.ddx t + β * z.dx t)) := by
  rfl

/-- Evaluation formula for `flatPsiArctan`. -/
@[simp]
theorem flatPsiArctan_apply (β : ℝ) (z : PlanarFlatTrajectory) (t : ℝ) :
    flatPsiArctan β z t = Real.arctan ((z.ddy t + β * z.dy t) / (z.ddx t + β * z.dx t)) := by
  rfl

/-- Body-fixed surge velocity `u = \dot{x} \cos ψ + \dot{y} \sin ψ` expressed via the flat
output and heading angle (Section 3.2 of `arXiv:2505.00168v1`). -/
noncomputable def flatSurgeVel (z : PlanarFlatTrajectory) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  z.dx t * Real.cos (ψ t) + z.dy t * Real.sin (ψ t)

/-- Definitional equality for `flatSurgeVel`. -/
theorem flatSurgeVel_def :
    flatSurgeVel = fun z ψ t ↦ z.dx t * Real.cos (ψ t) + z.dy t * Real.sin (ψ t) := by
  rfl

/-- Evaluation formula for `flatSurgeVel`. -/
@[simp]
theorem flatSurgeVel_apply (z : PlanarFlatTrajectory) (ψ : ℝ → ℝ) (t : ℝ) :
    flatSurgeVel z ψ t = z.dx t * Real.cos (ψ t) + z.dy t * Real.sin (ψ t) := by
  rfl

/-- Body-fixed sway velocity `v = -\dot{x} \sin ψ + \dot{y} \cos ψ` expressed via the flat
output and heading angle (Section 3.2 of `arXiv:2505.00168v1`). -/
noncomputable def flatSwayVel (z : PlanarFlatTrajectory) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -z.dx t * Real.sin (ψ t) + z.dy t * Real.cos (ψ t)

/-- Definitional equality for `flatSwayVel`. -/
theorem flatSwayVel_def :
    flatSwayVel = fun z ψ t ↦ -z.dx t * Real.sin (ψ t) + z.dy t * Real.cos (ψ t) := by
  rfl

/-- Evaluation formula for `flatSwayVel`. -/
@[simp]
theorem flatSwayVel_apply (z : PlanarFlatTrajectory) (ψ : ℝ → ℝ) (t : ℝ) :
    flatSwayVel z ψ t = -z.dx t * Real.sin (ψ t) + z.dy t * Real.cos (ψ t) := by
  rfl

/-- Mass-normalized surge thruster force `F_u = (\ddot{x} + \beta \dot{x}) \cos ψ +
(\ddot{y} + \beta \dot{y}) \sin ψ` (`eq:tauu_flat` in Section 3.2 of `arXiv:2505.00168v1`). -/
noncomputable def flatSurgeForce
    (β : ℝ) (z : PlanarFlatTrajectory) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (z.ddx t + β * z.dx t) * Real.cos (ψ t) + (z.ddy t + β * z.dy t) * Real.sin (ψ t)

/-- Definitional equality for `flatSurgeForce`. -/
theorem flatSurgeForce_def :
    flatSurgeForce = fun β z ψ t ↦
      (z.ddx t + β * z.dx t) * Real.cos (ψ t) + (z.ddy t + β * z.dy t) * Real.sin (ψ t) := by
  rfl

/-- Evaluation formula for `flatSurgeForce`. -/
@[simp]
theorem flatSurgeForce_apply (β : ℝ) (z : PlanarFlatTrajectory) (ψ : ℝ → ℝ) (t : ℝ) :
    flatSurgeForce β z ψ t =
      (z.ddx t + β * z.dx t) * Real.cos (ψ t) + (z.ddy t + β * z.dy t) * Real.sin (ψ t) := by
  rfl

/-- Inertia-normalized yaw thruster moment `Γ_r = \ddot{ψ} + \gamma \dot{ψ}` expressed in
terms of the yaw rate `r = \dot{ψ}` and yaw angular acceleration `dr = \ddot{ψ}`
(Section 3.2 of `arXiv:2505.00168v1`). -/
def flatYawMoment (γ : ℝ) (r dr : ℝ → ℝ) (t : ℝ) : ℝ :=
  dr t + γ * r t

/-- Definitional equality for `flatYawMoment`. -/
theorem flatYawMoment_def :
    flatYawMoment = fun γ r dr t ↦ dr t + γ * r t := by
  rfl

/-- Evaluation formula for `flatYawMoment`. -/
@[simp]
theorem flatYawMoment_apply (γ : ℝ) (r dr : ℝ → ℝ) (t : ℝ) :
    flatYawMoment γ r dr t = dr t + γ * r t := by
  rfl

/-! ### 3. Forward Flatness Theorem along Hovercraft Solutions -/

/-- Canonical planar flat output trajectory induced by a hovercraft trajectory and control. -/
noncomputable def hovercraftFlatTrajectory (p : HovercraftCoefficients)
    (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl) : PlanarFlatTrajectory where
  x := traj.x
  dx := fun t ↦ traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)
  ddx := fun t ↦ ctrl.fu t * Real.cos (traj.ψ t) -
    p.β * (traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t))
  y := traj.y
  dy := fun t ↦ traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)
  ddy := fun t ↦ ctrl.fu t * Real.sin (traj.ψ t) -
    p.β * (traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t))

/-- Definitional equality for `hovercraftFlatTrajectory`. -/
theorem hovercraftFlatTrajectory_def :
    hovercraftFlatTrajectory = fun p traj ctrl ↦
      { x := traj.x
        dx := fun t ↦ traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)
        ddx := fun t ↦ ctrl.fu t * Real.cos (traj.ψ t) -
          p.β * (traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t))
        y := traj.y
        dy := fun t ↦ traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)
        ddy := fun t ↦ ctrl.fu t * Real.sin (traj.ψ t) -
          p.β * (traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)) } := by
  rfl

/-- Projection `x` of `hovercraftFlatTrajectory`. -/
@[simp]
theorem hovercraftFlatTrajectory_x (p : HovercraftCoefficients)
    (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl) :
    (hovercraftFlatTrajectory p traj ctrl).x = traj.x := by
  rfl

/-- Projection `dx` of `hovercraftFlatTrajectory`. -/
@[simp]
theorem hovercraftFlatTrajectory_dx (p : HovercraftCoefficients)
    (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl) (t : ℝ) :
    (hovercraftFlatTrajectory p traj ctrl).dx t =
      traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t) := by
  rfl

/-- Projection `ddx` of `hovercraftFlatTrajectory`. -/
@[simp]
theorem hovercraftFlatTrajectory_ddx (p : HovercraftCoefficients)
    (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl) (t : ℝ) :
    (hovercraftFlatTrajectory p traj ctrl).ddx t =
      ctrl.fu t * Real.cos (traj.ψ t) -
        p.β * (traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)) := by
  rfl

/-- Projection `y` of `hovercraftFlatTrajectory`. -/
@[simp]
theorem hovercraftFlatTrajectory_y (p : HovercraftCoefficients)
    (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl) :
    (hovercraftFlatTrajectory p traj ctrl).y = traj.y := by
  rfl

/-- Projection `dy` of `hovercraftFlatTrajectory`. -/
@[simp]
theorem hovercraftFlatTrajectory_dy (p : HovercraftCoefficients)
    (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl) (t : ℝ) :
    (hovercraftFlatTrajectory p traj ctrl).dy t =
      traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t) := by
  rfl

/-- Projection `ddy` of `hovercraftFlatTrajectory`. -/
@[simp]
theorem hovercraftFlatTrajectory_ddy (p : HovercraftCoefficients)
    (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl) (t : ℝ) :
    (hovercraftFlatTrajectory p traj ctrl).ddy t =
      ctrl.fu t * Real.sin (traj.ψ t) -
        p.β * (traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)) := by
  rfl

/-- Every solution of the circular-hull hovercraft equations induces a twice-differentiable
`PlanarFlatTrajectory` whose inertial accelerations satisfy `\ddot{x} + \beta \dot{x} =
F_u \cos ψ` and `\ddot{y} + \beta \dot{y} = F_u \sin ψ`. -/
theorem hovercraftFlatTrajectory_isC2
    {p : HovercraftCoefficients} {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (hsol : IsHovercraftSolution p traj ctrl) :
    (hovercraftFlatTrajectory p traj ctrl).IsC2 := by
  rw [PlanarFlatTrajectory.isC2_iff]
  intro t
  have hx := hsol.hasDerivAt_x t
  have hy := hsol.hasDerivAt_y t
  have hψ := hsol.hasDerivAt_ψ t
  have hu := hsol.hasDerivAt_u t
  have hv := hsol.hasDerivAt_v t
  have hcos : HasDerivAt (fun s ↦ Real.cos (traj.ψ s)) (-Real.sin (traj.ψ t) * traj.r t) t :=
    (Real.hasDerivAt_cos (traj.ψ t)).comp t hψ
  have hsin : HasDerivAt (fun s ↦ Real.sin (traj.ψ s)) (Real.cos (traj.ψ t) * traj.r t) t :=
    (Real.hasDerivAt_sin (traj.ψ t)).comp t hψ
  refine ⟨hx, ?_, hy, ?_⟩
  · have hdx := (hu.mul hcos).sub (hv.mul hsin)
    convert hdx using 1
    · ext s
      simp
    · simp only [hovercraftFlatTrajectory_ddx]
      ring
  · have hdy := (hu.mul hsin).add (hv.mul hcos)
    convert hdy using 1
    · ext s
      simp
    · simp only [hovercraftFlatTrajectory_ddy]
      ring

/-- Forward differential flatness theorem for the circular-hull hovercraft model (Section 3.2
`sect:demo_flat`, equations `eq:psi_flat`–`eq:tauu_flat` of `arXiv:2505.00168v1`): along any
hovercraft solution with `C^2` flat coordinates `(x, y)`, the inertial accelerations satisfy
`\ddot{x} + \beta \dot{x} = F_u \cos ψ` and `\ddot{y} + \beta \dot{y} = F_u \sin ψ`, the
body velocities `(u, v)` and controls `(F_u, Γ_r)` are recovered by the flatness formulas,
and on the open principal-branch locus `ψ(t) ∈ (-π/2, π/2)` with `\ddot{x} + \beta \dot{x} ≠ 0`,
`ψ(t)` equals `flatPsiArctan p.β z t`. -/
theorem hovercraft_implies_flatness
    {p : HovercraftCoefficients} {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    {z : PlanarFlatTrajectory}
    (hsol : IsHovercraftSolution p traj ctrl)
    (hx : z.x = traj.x) (hy : z.y = traj.y) (hz : z.IsC2) (t : ℝ) :
    (z.ddx t + p.β * z.dx t = ctrl.fu t * Real.cos (traj.ψ t)) ∧
    (z.ddy t + p.β * z.dy t = ctrl.fu t * Real.sin (traj.ψ t)) ∧
    (traj.u t = flatSurgeVel z traj.ψ t) ∧
    (traj.v t = flatSwayVel z traj.ψ t) ∧
    (ctrl.fu t = flatSurgeForce p.β z traj.ψ t) ∧
    (HasDerivAt traj.ψ (traj.r t) t ∧
      ctrl.γr t = flatYawMoment p.γ traj.r (fun s ↦ ctrl.γr s - p.γ * traj.r s) t) ∧
    (z.ddx t + p.β * z.dx t ≠ 0 →
      Real.tan (traj.ψ t) = (z.ddy t + p.β * z.dy t) / (z.ddx t + p.β * z.dx t)) ∧
    (traj.ψ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      z.ddx t + p.β * z.dx t ≠ 0 →
      traj.ψ t = flatPsiArctan p.β z t) := by
  have hc2 := hovercraftFlatTrajectory_isC2 hsol
  have hdx_eq : z.dx = (hovercraftFlatTrajectory p traj ctrl).dx := by
    ext s
    have h1 : HasDerivAt traj.x (z.dx s) s := hx ▸ hz.hasDerivAt_x s
    exact h1.unique (hsol.hasDerivAt_x s)
  have hdy_eq : z.dy = (hovercraftFlatTrajectory p traj ctrl).dy := by
    ext s
    have h1 : HasDerivAt traj.y (z.dy s) s := hy ▸ hz.hasDerivAt_y s
    exact h1.unique (hsol.hasDerivAt_y s)
  have hddx_val : z.ddx t = (hovercraftFlatTrajectory p traj ctrl).ddx t := by
    have h1 : HasDerivAt (hovercraftFlatTrajectory p traj ctrl).dx (z.ddx t) t :=
      hdx_eq ▸ hz.hasDerivAt_dx t
    exact h1.unique (hc2.hasDerivAt_dx t)
  have hddy_val : z.ddy t = (hovercraftFlatTrajectory p traj ctrl).ddy t := by
    have h1 : HasDerivAt (hovercraftFlatTrajectory p traj ctrl).dy (z.ddy t) t :=
      hdy_eq ▸ hz.hasDerivAt_dy t
    exact h1.unique (hc2.hasDerivAt_dy t)
  have hdx_t : z.dx t = traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t) := by
    rw [hdx_eq, hovercraftFlatTrajectory_dx]
  have hdy_t : z.dy t = traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t) := by
    rw [hdy_eq, hovercraftFlatTrajectory_dy]
  have hAx : z.ddx t + p.β * z.dx t = ctrl.fu t * Real.cos (traj.ψ t) := by
    rw [hddx_val, hdx_t, hovercraftFlatTrajectory_ddx]
    ring
  have hAy : z.ddy t + p.β * z.dy t = ctrl.fu t * Real.sin (traj.ψ t) := by
    rw [hddy_val, hdy_t, hovercraftFlatTrajectory_ddy]
    ring
  have hu : traj.u t = flatSurgeVel z traj.ψ t := by
    rw [flatSurgeVel_apply, hdx_t, hdy_t]
    have hsc := Real.sin_sq_add_cos_sq (traj.ψ t)
    calc
      traj.u t = traj.u t * (Real.sin (traj.ψ t) ^ 2 + Real.cos (traj.ψ t) ^ 2) := by
        rw [hsc, mul_one]
      _ = (traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)) *
            Real.cos (traj.ψ t) +
          (traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)) *
            Real.sin (traj.ψ t) := by
        ring
  have hv : traj.v t = flatSwayVel z traj.ψ t := by
    rw [flatSwayVel_apply, hdx_t, hdy_t]
    have hsc := Real.sin_sq_add_cos_sq (traj.ψ t)
    calc
      traj.v t = traj.v t * (Real.sin (traj.ψ t) ^ 2 + Real.cos (traj.ψ t) ^ 2) := by
        rw [hsc, mul_one]
      _ = -(traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)) *
            Real.sin (traj.ψ t) +
          (traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)) *
            Real.cos (traj.ψ t) := by
        ring
  have hFu : ctrl.fu t = flatSurgeForce p.β z traj.ψ t := by
    rw [flatSurgeForce_apply, hAx, hAy]
    have hsc := Real.sin_sq_add_cos_sq (traj.ψ t)
    calc
      ctrl.fu t = ctrl.fu t * (Real.sin (traj.ψ t) ^ 2 + Real.cos (traj.ψ t) ^ 2) := by
        rw [hsc, mul_one]
      _ = ctrl.fu t * Real.cos (traj.ψ t) * Real.cos (traj.ψ t) +
          ctrl.fu t * Real.sin (traj.ψ t) * Real.sin (traj.ψ t) := by
        ring
  have hΓ : HasDerivAt traj.ψ (traj.r t) t ∧
      ctrl.γr t = flatYawMoment p.γ traj.r (fun s ↦ ctrl.γr s - p.γ * traj.r s) t := by
    refine ⟨hsol.hasDerivAt_ψ t, ?_⟩
    rw [flatYawMoment_apply]
    ring
  have htan : z.ddx t + p.β * z.dx t ≠ 0 →
      Real.tan (traj.ψ t) = (z.ddy t + p.β * z.dy t) / (z.ddx t + p.β * z.dx t) := by
    intro hne
    rw [hAx] at hne
    have hF : ctrl.fu t ≠ 0 := left_ne_zero_of_mul hne
    rw [hAx, hAy, Real.tan_eq_sin_div_cos, mul_div_mul_left _ _ hF]
  have harctan : traj.ψ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      z.ddx t + p.β * z.dx t ≠ 0 →
      traj.ψ t = flatPsiArctan p.β z t := by
    intro hmem hne
    rw [flatPsiArctan_apply, ← htan hne, Real.arctan_tan hmem.1 hmem.2]
  exact ⟨hAx, hAy, hu, hv, hFu, hΓ, htan, harctan⟩

/-! ### 4. Converse Flatness Reconstruction (`eq:psi_flat`–`eq:tauu_flat`) -/

private lemma flatSurgeForce_cos_of_cross {A B θ : ℝ}
    (hcross : A * Real.sin θ = B * Real.cos θ) :
    (A * Real.cos θ + B * Real.sin θ) * Real.cos θ = A := by
  have hsc := Real.sin_sq_add_cos_sq θ
  calc
    (A * Real.cos θ + B * Real.sin θ) * Real.cos θ
        = A * Real.cos θ ^ 2 + (B * Real.cos θ) * Real.sin θ := by ring
    _ = A * Real.cos θ ^ 2 + (A * Real.sin θ) * Real.sin θ := by rw [← hcross]
    _ = A * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = A := by rw [hsc, mul_one]

private lemma flatSurgeForce_sin_of_cross {A B θ : ℝ}
    (hcross : A * Real.sin θ = B * Real.cos θ) :
    (A * Real.cos θ + B * Real.sin θ) * Real.sin θ = B := by
  have hsc := Real.sin_sq_add_cos_sq θ
  calc
    (A * Real.cos θ + B * Real.sin θ) * Real.sin θ
        = (A * Real.sin θ) * Real.cos θ + B * Real.sin θ ^ 2 := by ring
    _ = (B * Real.cos θ) * Real.cos θ + B * Real.sin θ ^ 2 := by rw [hcross]
    _ = B * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = B := by rw [hsc, mul_one]

/-- General converse flatness reconstruction: given a `C^2` planar flat trajectory `z` and any
twice-differentiable heading angle `ψ` (`\dot{ψ} = r`, `\dot{r} = dr`) satisfying the
collinearity relation `(\ddot{x} + \beta \dot{x}) \sin ψ = (\ddot{y} + \beta \dot{y}) \cos ψ`,
the reconstructed trajectory `(x, y, ψ, flatSurgeVel, flatSwayVel, r)` and control
`(flatSurgeForce, flatYawMoment)` form an exact solution of the circular-hull hovercraft
equations (`eq:mod_hov`). -/
theorem flatness_reconstruction_implies_hovercraft
    (p : HovercraftCoefficients) (z : PlanarFlatTrajectory) (hz : z.IsC2)
    (ψ r dr : ℝ → ℝ)
    (hψ : ∀ t : ℝ, HasDerivAt ψ (r t) t ∧ HasDerivAt r (dr t) t)
    (hcross : ∀ t : ℝ,
      (z.ddx t + p.β * z.dx t) * Real.sin (ψ t) = (z.ddy t + p.β * z.dy t) * Real.cos (ψ t)) :
    IsHovercraftSolution p
      { x := z.x
        y := z.y
        ψ := ψ
        u := flatSurgeVel z ψ
        v := flatSwayVel z ψ
        r := r }
      { fu := flatSurgeForce p.β z ψ
        γr := flatYawMoment p.γ r dr } := by
  rw [isHovercraftSolution_iff]
  intro t
  have hx := hz.hasDerivAt_x t
  have hdx := hz.hasDerivAt_dx t
  have hy := hz.hasDerivAt_y t
  have hdy := hz.hasDerivAt_dy t
  have hr := (hψ t).1
  have hdr := (hψ t).2
  have hcos : HasDerivAt (fun s ↦ Real.cos (ψ s)) (-Real.sin (ψ t) * r t) t :=
    (Real.hasDerivAt_cos (ψ t)).comp t hr
  have hsin : HasDerivAt (fun s ↦ Real.sin (ψ s)) (Real.cos (ψ t) * r t) t :=
    (Real.hasDerivAt_sin (ψ t)).comp t hr
  have hsc := Real.sin_sq_add_cos_sq (ψ t)
  refine ⟨?_, ?_, hr, ?_, ?_, ?_⟩
  · convert hx using 1
    simp only [flatSurgeVel_apply, flatSwayVel_apply]
    calc
      (z.dx t * Real.cos (ψ t) + z.dy t * Real.sin (ψ t)) * Real.cos (ψ t) -
          (-z.dx t * Real.sin (ψ t) + z.dy t * Real.cos (ψ t)) * Real.sin (ψ t)
          = z.dx t * (Real.sin (ψ t) ^ 2 + Real.cos (ψ t) ^ 2) := by ring
      _ = z.dx t := by rw [hsc, mul_one]
  · convert hy using 1
    simp only [flatSurgeVel_apply, flatSwayVel_apply]
    calc
      (z.dx t * Real.cos (ψ t) + z.dy t * Real.sin (ψ t)) * Real.sin (ψ t) +
          (-z.dx t * Real.sin (ψ t) + z.dy t * Real.cos (ψ t)) * Real.cos (ψ t)
          = z.dy t * (Real.sin (ψ t) ^ 2 + Real.cos (ψ t) ^ 2) := by ring
      _ = z.dy t := by rw [hsc, mul_one]
  · have hu : HasDerivAt (flatSurgeVel z ψ)
        (z.ddx t * Real.cos (ψ t) + z.dx t * (-Real.sin (ψ t) * r t) +
          (z.ddy t * Real.sin (ψ t) + z.dy t * (Real.cos (ψ t) * r t))) t := by
      convert (hdx.mul hcos).add (hdy.mul hsin) using 1
      ext s
      simp [flatSurgeVel_apply]
    convert hu using 1
    simp only [flatSurgeForce_apply, flatSurgeVel_apply, flatSwayVel_apply]
    ring
  · have hv : HasDerivAt (flatSwayVel z ψ)
        (-z.ddx t * Real.sin (ψ t) + -z.dx t * (Real.cos (ψ t) * r t) +
          (z.ddy t * Real.cos (ψ t) + z.dy t * (-Real.sin (ψ t) * r t))) t := by
      convert (hdx.neg.mul hsin).add (hdy.mul hcos) using 1
      ext s
      simp [flatSwayVel_apply]
    convert hv using 1
    simp only [flatSurgeVel_apply, flatSwayVel_apply]
    have hc := hcross t
    linear_combination hc
  · convert hdr using 1
    simp only [flatYawMoment_apply]
    ring

/-- Converse differential flatness theorem using the principal-branch `Real.arctan` formula
`eq:psi_flat` (Section 3.2 `sect:demo_flat` of `arXiv:2505.00168v1`): away from the
singularity `\ddot{x} + \beta \dot{x} = 0`, any `C^2` planar flat trajectory `z` with
twice-differentiable heading `flatPsiArctan p.β z` lifts to a complete hovercraft solution. -/
theorem flatness_arctan_implies_hovercraft
    (p : HovercraftCoefficients) (z : PlanarFlatTrajectory) (hz : z.IsC2)
    (r dr : ℝ → ℝ)
    (hnondeg : ∀ t : ℝ, z.ddx t + p.β * z.dx t ≠ 0)
    (hψ : ∀ t : ℝ, HasDerivAt (flatPsiArctan p.β z) (r t) t ∧ HasDerivAt r (dr t) t) :
    IsHovercraftSolution p
      { x := z.x
        y := z.y
        ψ := flatPsiArctan p.β z
        u := flatSurgeVel z (flatPsiArctan p.β z)
        v := flatSwayVel z (flatPsiArctan p.β z)
        r := r }
      { fu := flatSurgeForce p.β z (flatPsiArctan p.β z)
        γr := flatYawMoment p.γ r dr } := by
  refine flatness_reconstruction_implies_hovercraft p z hz (flatPsiArctan p.β z) r dr hψ ?_
  intro t
  set A : ℝ := z.ddx t + p.β * z.dx t
  set B : ℝ := z.ddy t + p.β * z.dy t
  have hA : A ≠ 0 := hnondeg t
  have hmem := Real.arctan_mem_Ioo (B / A)
  have hcos : Real.cos (Real.arctan (B / A)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo hmem).ne'
  have htan : Real.sin (Real.arctan (B / A)) / Real.cos (Real.arctan (B / A)) = B / A := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  rw [flatPsiArctan_apply]
  have hmul := (div_eq_div_iff hcos hA).mp htan
  linarith [mul_comm A (Real.sin (Real.arctan (B / A)))]

/-! ### 5. Singularity-Free `Real.arctan2` Flatness Reconstruction (Remark 1) -/

/-- Four-quadrant arctangent heading angle `ψ = \mathrm{arctan2}(\ddot{y} + \beta \dot{y},
\ddot{x} + \beta \dot{x}) \in (-π, π]` avoiding the `\ddot{x} + \beta \dot{x} = 0` division
singularity (Remark 1, L402–404 of `arXiv:2505.00168v1`). -/
noncomputable def flatPsiArctan2 (β : ℝ) (z : PlanarFlatTrajectory) (t : ℝ) : ℝ :=
  Real.arctan2 (z.ddy t + β * z.dy t) (z.ddx t + β * z.dx t)

/-- Definitional equality for `flatPsiArctan2`. -/
theorem flatPsiArctan2_def :
    flatPsiArctan2 = fun β z t ↦
      Real.arctan2 (z.ddy t + β * z.dy t) (z.ddx t + β * z.dx t) := by
  rfl

/-- Evaluation formula for `flatPsiArctan2`. -/
@[simp]
theorem flatPsiArctan2_apply (β : ℝ) (z : PlanarFlatTrajectory) (t : ℝ) :
    flatPsiArctan2 β z t = Real.arctan2 (z.ddy t + β * z.dy t) (z.ddx t + β * z.dx t) := by
  rfl

/-- On the open right half-plane `0 < \ddot{x} + \beta \dot{x}`, `flatPsiArctan2` agrees
with the principal-branch `flatPsiArctan`. -/
theorem flatPsiArctan2_eq_flatPsiArctan_of_pos
    {β : ℝ} {z : PlanarFlatTrajectory} {t : ℝ}
    (hpos : 0 < z.ddx t + β * z.dx t) :
    flatPsiArctan2 β z t = flatPsiArctan β z t := by
  rw [flatPsiArctan2_apply, flatPsiArctan_apply]
  exact Real.arctan2_of_pos hpos

private lemma arctan2_cross_product (A B : ℝ) :
    A * Real.sin (Real.arctan2 B A) = B * Real.cos (Real.arctan2 B A) := by
  have hcos := Real.norm_mul_cos_arctan2 B A
  have hsin := Real.norm_mul_sin_arctan2 B A
  calc
    A * Real.sin (Real.arctan2 B A)
        = (Real.sqrt (A ^ 2 + B ^ 2) * Real.cos (Real.arctan2 B A)) *
            Real.sin (Real.arctan2 B A) := by rw [hcos]
    _ = (Real.sqrt (A ^ 2 + B ^ 2) * Real.sin (Real.arctan2 B A)) *
            Real.cos (Real.arctan2 B A) := by ring
    _ = B * Real.cos (Real.arctan2 B A) := by rw [hsin]

/-- Unconditional surge-force projection identities for `flatPsiArctan2` (Remark 1 of
`arXiv:2505.00168v1`): for all `t : ℝ`, including points where `\ddot{x} + \beta \dot{x} = 0`,
`F_u \cos ψ = \ddot{x} + \beta \dot{x}` and `F_u \sin ψ = \ddot{y} + \beta \dot{y}`. -/
theorem flatSurgeForce_arctan2_cos_sin
    (β : ℝ) (z : PlanarFlatTrajectory) (t : ℝ) :
    flatSurgeForce β z (flatPsiArctan2 β z) t * Real.cos (flatPsiArctan2 β z t) =
      z.ddx t + β * z.dx t ∧
    flatSurgeForce β z (flatPsiArctan2 β z) t * Real.sin (flatPsiArctan2 β z t) =
      z.ddy t + β * z.dy t := by
  rw [flatSurgeForce_apply, flatPsiArctan2_apply]
  have hcross := arctan2_cross_product (z.ddx t + β * z.dx t) (z.ddy t + β * z.dy t)
  exact ⟨flatSurgeForce_cos_of_cross hcross, flatSurgeForce_sin_of_cross hcross⟩

/-- Singularity-free converse differential flatness theorem using `Real.arctan2` (Remark 1,
L402–404 of `arXiv:2505.00168v1`): for any `C^2` planar flat trajectory `z` whose
four-quadrant heading `flatPsiArctan2 p.β z` is twice differentiable, the reconstructed
trajectory and thruster controls satisfy `IsHovercraftSolution p traj ctrl` everywhere,
without requiring `\ddot{x} + \beta \dot{x} ≠ 0`. -/
theorem flatness_arctan2_implies_hovercraft
    (p : HovercraftCoefficients) (z : PlanarFlatTrajectory) (hz : z.IsC2)
    (r dr : ℝ → ℝ)
    (hψ : ∀ t : ℝ, HasDerivAt (flatPsiArctan2 p.β z) (r t) t ∧ HasDerivAt r (dr t) t) :
    IsHovercraftSolution p
      { x := z.x
        y := z.y
        ψ := flatPsiArctan2 p.β z
        u := flatSurgeVel z (flatPsiArctan2 p.β z)
        v := flatSwayVel z (flatPsiArctan2 p.β z)
        r := r }
      { fu := flatSurgeForce p.β z (flatPsiArctan2 p.β z)
        γr := flatYawMoment p.γ r dr } := by
  refine flatness_reconstruction_implies_hovercraft p z hz (flatPsiArctan2 p.β z) r dr hψ ?_
  intro t
  rw [flatPsiArctan2_apply]
  exact arctan2_cross_product (z.ddx t + p.β * z.dx t) (z.ddy t + p.β * z.dy t)

/-! ### 6. Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `flatness_arctan_implies_hovercraft`: a constant-speed longitudinal
flat trajectory `x(t) = 2 t, y(t) = 0` with `β = 10, γ = 1` reconstructs a valid hovercraft
solution with `ψ(t) = 0`, `u(t) = 2`, `v(t) = 0`, `F_u(t) = 20`, and `Γ_r(t) = 0`. -/
theorem exists_flatness_arctan_hovercraft_solution :
    ∃ (z : PlanarFlatTrajectory) (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl),
      z.IsC2 ∧
      (∀ t : ℝ, z.ddx t + (hovercraftBenchmarkCoefficients 1).β * z.dx t ≠ 0) ∧
      IsHovercraftSolution (hovercraftBenchmarkCoefficients 1) traj ctrl ∧
      traj.x = z.x ∧
      traj.y = z.y ∧
      traj.ψ = flatPsiArctan (hovercraftBenchmarkCoefficients 1).β z ∧
      ctrl.fu = flatSurgeForce (hovercraftBenchmarkCoefficients 1).β z traj.ψ := by
  let p := hovercraftBenchmarkCoefficients 1
  let z : PlanarFlatTrajectory :=
    { x := fun t ↦ 2 * t
      dx := fun _ ↦ 2
      ddx := fun _ ↦ 0
      y := fun _ ↦ 0
      dy := fun _ ↦ 0
      ddy := fun _ ↦ 0 }
  have hz : z.IsC2 := by
    rw [PlanarFlatTrajectory.isC2_iff]
    intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [z] using (hasDerivAt_id t).const_mul (2 : ℝ)
    · simpa [z] using hasDerivAt_const t (2 : ℝ)
    · simpa [z] using hasDerivAt_const t (0 : ℝ)
    · simpa [z] using hasDerivAt_const t (0 : ℝ)
  have hnondeg : ∀ t : ℝ, z.ddx t + p.β * z.dx t ≠ 0 := by
    intro t
    simp [z, p]
  have hψ : ∀ t : ℝ,
      HasDerivAt (flatPsiArctan p.β z) 0 t ∧ HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := by
    intro t
    have hconst : flatPsiArctan p.β z = fun _ ↦ Real.arctan 0 := by
      ext s
      simp [flatPsiArctan_apply, z, p]
    refine ⟨?_, hasDerivAt_const t (0 : ℝ)⟩
    rw [hconst]
    exact hasDerivAt_const t (Real.arctan 0)
  refine ⟨z, _, _, hz, hnondeg,
    flatness_arctan_implies_hovercraft p z hz (fun _ ↦ 0) (fun _ ↦ 0) hnondeg hψ,
    rfl, rfl, rfl, rfl⟩

/-- Non-vacuity witness for `flatness_arctan2_implies_hovercraft` across the `arctan`
singularity locus: for a purely transverse trajectory `x(t) = 0, y(t) = 2 t` where
`\ddot{x}(t) + \beta \dot{x}(t) = 0` identically and `\ddot{y}(t) + \beta \dot{y}(t) ≠ 0`,
`flatPsiArctan2` yields `ψ(t) = π / 2` and reconstructs an exact hovercraft solution. -/
theorem exists_flatness_arctan2_transverse_solution :
    ∃ (z : PlanarFlatTrajectory) (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl),
      z.IsC2 ∧
      (∀ t : ℝ, z.ddx t + (hovercraftBenchmarkCoefficients 1).β * z.dx t = 0) ∧
      (∀ t : ℝ, z.ddy t + (hovercraftBenchmarkCoefficients 1).β * z.dy t ≠ 0) ∧
      IsHovercraftSolution (hovercraftBenchmarkCoefficients 1) traj ctrl ∧
      traj.x = z.x ∧
      traj.y = z.y ∧
      traj.ψ = (fun _ ↦ Real.pi / 2) ∧
      traj.ψ = flatPsiArctan2 (hovercraftBenchmarkCoefficients 1).β z ∧
      ctrl.fu = flatSurgeForce (hovercraftBenchmarkCoefficients 1).β z traj.ψ := by
  let p := hovercraftBenchmarkCoefficients 1
  let z : PlanarFlatTrajectory :=
    { x := fun _ ↦ 0
      dx := fun _ ↦ 0
      ddx := fun _ ↦ 0
      y := fun t ↦ 2 * t
      dy := fun _ ↦ 2
      ddy := fun _ ↦ 0 }
  have hz : z.IsC2 := by
    rw [PlanarFlatTrajectory.isC2_iff]
    intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [z] using hasDerivAt_const t (0 : ℝ)
    · simpa [z] using hasDerivAt_const t (0 : ℝ)
    · simpa [z] using (hasDerivAt_id t).const_mul (2 : ℝ)
    · simpa [z] using hasDerivAt_const t (2 : ℝ)
  have hsing : ∀ t : ℝ, z.ddx t + p.β * z.dx t = 0 := by
    intro t
    simp [z, p]
  have hnondeg : ∀ t : ℝ, z.ddy t + p.β * z.dy t ≠ 0 := by
    intro t
    norm_num [z, p]
  have hψ_const : flatPsiArctan2 p.β z = fun _ ↦ Real.pi / 2 := by
    ext s
    have h1 : z.ddy s + p.β * z.dy s = 20 := by norm_num [z, p]
    have h2 : z.ddx s + p.β * z.dx s = 0 := by norm_num [z, p]
    rw [flatPsiArctan2_apply, h1, h2]
    have hpi : Real.pi / 2 ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    simpa using Real.arctan2_mul_sin_cos (by norm_num : (0 : ℝ) < 20) hpi
  have hψ : ∀ t : ℝ,
      HasDerivAt (flatPsiArctan2 p.β z) 0 t ∧ HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := by
    intro t
    refine ⟨?_, hasDerivAt_const t (0 : ℝ)⟩
    rw [hψ_const]
    exact hasDerivAt_const t (Real.pi / 2)
  refine ⟨z, _, _, hz, hsing, hnondeg,
    flatness_arctan2_implies_hovercraft p z hz (fun _ ↦ 0) (fun _ ↦ 0) hψ,
    rfl, rfl, hψ_const, rfl, rfl⟩

end Papers.arxiv_2505_00168
