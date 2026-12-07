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
import Mathlib.Tactic.Ring

/-!
# Brunovský Double-Integrator Representation and Input Reconstruction

This module formalizes the Brunovský-like representation of the circular-hull hovercraft
maneuvering equations from Section 3.3 (`Brunovský representation`, equations `eq:mod_bruno`
and `eq:reconstruct`, Remark 1) of Loïck Degorre, Emmanuel Delaleau, Cédric Join, and Michel
Fliess, *Guidance and Control of Unmanned Surface Vehicles via HEOL* (`arXiv:2505.00168v1`).

All definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main Definitions & Results

- `BrunovskyTrajectory`, `BrunovskyControl`, and `IsBrunovskySolution`: Carriers and
  differential-equation solution predicate for the decoupled planar double-integrator chains
  `\dot{x} = v_x`, `\dot{v}_x = w_x`, `\dot{y} = v_y`, `\dot{v}_y = w_y` (`eq:mod_bruno`).
- `PlanarVesselTrajectory.toBrunovskyTrajectory` and `toBrunovskyControl`: Exact feedback
  linearization change of coordinates `(x, y, ψ, u, v, r) ↦ (x, v_x, y, v_y)` and virtual
  acceleration inputs `(w_x, w_y)` (`eq:mod_bruno`).
- `reconstructHeadingArctan`, `reconstructHeadingArctan2`, and `reconstructSurgeForce`:
  Inverse input reconstruction (`eq:reconstruct`) together with its four-quadrant `Real.arctan2`
  extension across the `w_x + β v_x = 0` singularity (Remark 1).
- `hovercraft_toBrunovskySolution` and `brunovskySolution_toHovercraft`: Exact bidirectional
  equivalence between solutions of the circular-hull hovercraft dynamics (`IsHovercraftSolution`)
  and solutions of the Brunovský double-integrator representation (`IsBrunovskySolution`).
- `reconstruct_arctan_right_inv`, `reconstruct_arctan2_right_inv`, and
  `reconstructHeadingArctan2_eq_arctan_of_pos`: Right-inverse theorems for the virtual input
  transformation and agreement of `Real.arctan2` with `Real.arctan` on the open right half-plane.
-/

public section

namespace Papers.arxiv_2505_00168

/-! ### 1. Brunovský Double-Integrator Carriers & Solution Predicate -/

/-- State trajectory `(x, v_x, y, v_y)` of the planar Brunovský double-integrator form
(`eq:mod_bruno` in Section 3.3 of `arXiv:2505.00168v1`). -/
@[ext]
structure BrunovskyTrajectory where
  /-- Inertial longitudinal position `x(t)`. -/
  x : ℝ → ℝ
  /-- Inertial longitudinal velocity `v_x(t)`. -/
  vx : ℝ → ℝ
  /-- Inertial transverse position `y(t)`. -/
  y : ℝ → ℝ
  /-- Inertial transverse velocity `v_y(t)`. -/
  vy : ℝ → ℝ

/-- Virtual acceleration control inputs `(w_x, w_y)` of the planar Brunovský double-integrator
form (`eq:mod_bruno` in Section 3.3 of `arXiv:2505.00168v1`). -/
@[ext]
structure BrunovskyControl where
  /-- Virtual longitudinal acceleration input `w_x(t)`. -/
  wx : ℝ → ℝ
  /-- Virtual transverse acceleration input `w_y(t)`. -/
  wy : ℝ → ℝ

/-- Solution predicate for the decoupled planar double-integrator Brunovský representation
(`eq:mod_bruno` in Section 3.3 of `arXiv:2505.00168v1`):
- `\dot{x} = v_x`,
- `\dot{v}_x = w_x`,
- `\dot{y} = v_y`,
- `\dot{v}_y = w_y`. -/
def IsBrunovskySolution (traj : BrunovskyTrajectory) (ctrl : BrunovskyControl) : Prop :=
  ∀ t : ℝ,
    HasDerivAt traj.x (traj.vx t) t ∧
    HasDerivAt traj.vx (ctrl.wx t) t ∧
    HasDerivAt traj.y (traj.vy t) t ∧
    HasDerivAt traj.vy (ctrl.wy t) t

/-- Definitional equality for `IsBrunovskySolution`. -/
theorem isBrunovskySolution_def :
    IsBrunovskySolution = fun traj ctrl ↦
      ∀ t : ℝ,
        HasDerivAt traj.x (traj.vx t) t ∧
        HasDerivAt traj.vx (ctrl.wx t) t ∧
        HasDerivAt traj.y (traj.vy t) t ∧
        HasDerivAt traj.vy (ctrl.wy t) t := by
  rfl

/-- Characterization of `IsBrunovskySolution`. -/
@[simp]
theorem isBrunovskySolution_iff (traj : BrunovskyTrajectory) (ctrl : BrunovskyControl) :
    IsBrunovskySolution traj ctrl ↔
      ∀ t : ℝ,
        HasDerivAt traj.x (traj.vx t) t ∧
        HasDerivAt traj.vx (ctrl.wx t) t ∧
        HasDerivAt traj.y (traj.vy t) t ∧
        HasDerivAt traj.vy (ctrl.wy t) t := by rfl

/-- Longitudinal position derivative `\dot{x} = v_x` along a Brunovský solution. -/
theorem IsBrunovskySolution.hasDerivAt_x {traj : BrunovskyTrajectory} {ctrl : BrunovskyControl}
    (h : IsBrunovskySolution traj ctrl) (t : ℝ) :
    HasDerivAt traj.x (traj.vx t) t :=
  (h t).1

/-- Longitudinal velocity derivative `\dot{v}_x = w_x` along a Brunovský solution. -/
theorem IsBrunovskySolution.hasDerivAt_v_x {traj : BrunovskyTrajectory} {ctrl : BrunovskyControl}
    (h : IsBrunovskySolution traj ctrl) (t : ℝ) :
    HasDerivAt traj.vx (ctrl.wx t) t :=
  (h t).2.1

/-- Transverse position derivative `\dot{y} = v_y` along a Brunovský solution. -/
theorem IsBrunovskySolution.hasDerivAt_y {traj : BrunovskyTrajectory} {ctrl : BrunovskyControl}
    (h : IsBrunovskySolution traj ctrl) (t : ℝ) :
    HasDerivAt traj.y (traj.vy t) t :=
  (h t).2.2.1

/-- Transverse velocity derivative `\dot{v}_y = w_y` along a Brunovský solution. -/
theorem IsBrunovskySolution.hasDerivAt_v_y {traj : BrunovskyTrajectory} {ctrl : BrunovskyControl}
    (h : IsBrunovskySolution traj ctrl) (t : ℝ) :
    HasDerivAt traj.vy (ctrl.wy t) t :=
  (h t).2.2.2

/-! ### 2. Forward State & Input Transformations -/

/-- Maps a six-dimensional planar vessel trajectory `(x, y, ψ, u, v, r)` to its inertial
position-velocity Brunovský trajectory `(x, v_x, y, v_y)` (`eq:mod_bruno` in Section 3.3 of
`arXiv:2505.00168v1`). -/
noncomputable def PlanarVesselTrajectory.toBrunovskyTrajectory
    (traj : PlanarVesselTrajectory) : BrunovskyTrajectory where
  x := traj.x
  vx := fun t ↦ traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)
  y := traj.y
  vy := fun t ↦ traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)

/-- Definitional equality for `PlanarVesselTrajectory.toBrunovskyTrajectory`. -/
theorem PlanarVesselTrajectory.toBrunovskyTrajectory_def :
    PlanarVesselTrajectory.toBrunovskyTrajectory = fun traj ↦
      { x := traj.x
        vx := fun t ↦ traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)
        y := traj.y
        vy := fun t ↦ traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t) } := by
  rfl

/-- Longitudinal position of `PlanarVesselTrajectory.toBrunovskyTrajectory`. -/
@[simp]
theorem PlanarVesselTrajectory.toBrunovskyTrajectory_x (traj : PlanarVesselTrajectory) :
    traj.toBrunovskyTrajectory.x = traj.x := by
  rfl

/-- Longitudinal inertial velocity `v_x = u \cos ψ - v \sin ψ` of
`PlanarVesselTrajectory.toBrunovskyTrajectory`. -/
@[simp]
theorem PlanarVesselTrajectory.toBrunovskyTrajectory_v_x
    (traj : PlanarVesselTrajectory) (t : ℝ) :
    traj.toBrunovskyTrajectory.vx t =
      traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t) := by
  rfl

/-- Transverse position of `PlanarVesselTrajectory.toBrunovskyTrajectory`. -/
@[simp]
theorem PlanarVesselTrajectory.toBrunovskyTrajectory_y (traj : PlanarVesselTrajectory) :
    traj.toBrunovskyTrajectory.y = traj.y := by
  rfl

/-- Transverse inertial velocity `v_y = u \sin ψ + v \cos ψ` of
`PlanarVesselTrajectory.toBrunovskyTrajectory`. -/
@[simp]
theorem PlanarVesselTrajectory.toBrunovskyTrajectory_v_y
    (traj : PlanarVesselTrajectory) (t : ℝ) :
    traj.toBrunovskyTrajectory.vy t =
      traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t) := by
  rfl

/-- Virtual Brunovský acceleration control `(w_x, w_y)` induced by surge force `F_u` and
heading `ψ` (`eq:mod_bruno` in Section 3.3 of `arXiv:2505.00168v1`):
- `w_x(t) = F_u(t) \cos ψ(t) - β v_x(t)`,
- `w_y(t) = F_u(t) \sin ψ(t) - β v_y(t)`. -/
noncomputable def toBrunovskyControl (β : ℝ) (traj : PlanarVesselTrajectory)
    (ctrl : ThrusterControl) : BrunovskyControl where
  wx := fun t ↦ ctrl.fu t * Real.cos (traj.ψ t) - β * traj.toBrunovskyTrajectory.vx t
  wy := fun t ↦ ctrl.fu t * Real.sin (traj.ψ t) - β * traj.toBrunovskyTrajectory.vy t

/-- Definitional equality for `toBrunovskyControl`. -/
theorem toBrunovskyControl_def :
    toBrunovskyControl = fun β traj ctrl ↦
      { wx := fun t ↦
          ctrl.fu t * Real.cos (traj.ψ t) - β * traj.toBrunovskyTrajectory.vx t
        wy := fun t ↦
          ctrl.fu t * Real.sin (traj.ψ t) - β * traj.toBrunovskyTrajectory.vy t } := by
  rfl

/-- Longitudinal virtual acceleration `w_x` of `toBrunovskyControl`. -/
@[simp]
theorem toBrunovskyControl_w_x (β : ℝ) (traj : PlanarVesselTrajectory)
    (ctrl : ThrusterControl) (t : ℝ) :
    (toBrunovskyControl β traj ctrl).wx t =
      ctrl.fu t * Real.cos (traj.ψ t) - β * traj.toBrunovskyTrajectory.vx t := by
  rfl

/-- Transverse virtual acceleration `w_y` of `toBrunovskyControl`. -/
@[simp]
theorem toBrunovskyControl_w_y (β : ℝ) (traj : PlanarVesselTrajectory)
    (ctrl : ThrusterControl) (t : ℝ) :
    (toBrunovskyControl β traj ctrl).wy t =
      ctrl.fu t * Real.sin (traj.ψ t) - β * traj.toBrunovskyTrajectory.vy t := by
  rfl

/-! ### 3. Inverse Input & State Reconstruction -/

/-- Reconstructs the heading angle `ψ(t) = \arctan((w_y(t) + β v_y(t)) / (w_x(t) + β v_x(t)))`
from Brunovský variables (`eq:reconstruct` in Section 3.3 of `arXiv:2505.00168v1`). -/
noncomputable def reconstructHeadingArctan (β : ℝ)
    (traj : BrunovskyTrajectory) (ctrl : BrunovskyControl) (t : ℝ) : ℝ :=
  Real.arctan ((ctrl.wy t + β * traj.vy t) / (ctrl.wx t + β * traj.vx t))

/-- Definitional equality for `reconstructHeadingArctan`. -/
theorem reconstructHeadingArctan_def :
    reconstructHeadingArctan = fun β traj ctrl t ↦
      Real.arctan ((ctrl.wy t + β * traj.vy t) / (ctrl.wx t + β * traj.vx t)) := by
  rfl

/-- Evaluation formula for `reconstructHeadingArctan`. -/
@[simp]
theorem reconstructHeadingArctan_apply (β : ℝ)
    (traj : BrunovskyTrajectory) (ctrl : BrunovskyControl) (t : ℝ) :
    reconstructHeadingArctan β traj ctrl t =
      Real.arctan ((ctrl.wy t + β * traj.vy t) / (ctrl.wx t + β * traj.vx t)) := by rfl

/-- Reconstructs the normalized surge force
`F_u(t) = (w_x(t) + β v_x(t)) \cos ψ(t) + (w_y(t) + β v_y(t)) \sin ψ(t)`
from Brunovský variables and heading `ψ` (`eq:reconstruct` in Section 3.3 of
`arXiv:2505.00168v1`). -/
noncomputable def reconstructSurgeForce (β : ℝ)
    (traj : BrunovskyTrajectory) (ctrl : BrunovskyControl) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (ctrl.wx t + β * traj.vx t) * Real.cos (ψ t) +
    (ctrl.wy t + β * traj.vy t) * Real.sin (ψ t)

/-- Definitional equality for `reconstructSurgeForce`. -/
theorem reconstructSurgeForce_def :
    reconstructSurgeForce = fun β traj ctrl ψ t ↦
      (ctrl.wx t + β * traj.vx t) * Real.cos (ψ t) +
        (ctrl.wy t + β * traj.vy t) * Real.sin (ψ t) := by
  rfl

/-- Evaluation formula for `reconstructSurgeForce`. -/
@[simp]
theorem reconstructSurgeForce_apply (β : ℝ)
    (traj : BrunovskyTrajectory) (ctrl : BrunovskyControl) (ψ : ℝ → ℝ) (t : ℝ) :
    reconstructSurgeForce β traj ctrl ψ t =
      (ctrl.wx t + β * traj.vx t) * Real.cos (ψ t) +
        (ctrl.wy t + β * traj.vy t) * Real.sin (ψ t) := by rfl

/-- Singularity-free four-quadrant heading reconstruction
`ψ(t) = \mathrm{arctan2}(w_y(t) + β v_y(t), w_x(t) + β v_x(t))`
(Remark 1 in Section 3.3 of `arXiv:2505.00168v1`). -/
noncomputable def reconstructHeadingArctan2 (β : ℝ)
    (traj : BrunovskyTrajectory) (ctrl : BrunovskyControl) (t : ℝ) : ℝ :=
  Real.arctan2 (ctrl.wy t + β * traj.vy t) (ctrl.wx t + β * traj.vx t)

/-- Definitional equality for `reconstructHeadingArctan2`. -/
theorem reconstructHeadingArctan2_def :
    reconstructHeadingArctan2 = fun β traj ctrl t ↦
      Real.arctan2 (ctrl.wy t + β * traj.vy t) (ctrl.wx t + β * traj.vx t) := by
  rfl

/-- Evaluation formula for `reconstructHeadingArctan2`. -/
@[simp]
theorem reconstructHeadingArctan2_apply (β : ℝ)
    (traj : BrunovskyTrajectory) (ctrl : BrunovskyControl) (t : ℝ) :
    reconstructHeadingArctan2 β traj ctrl t =
      Real.arctan2 (ctrl.wy t + β * traj.vy t) (ctrl.wx t + β * traj.vx t) := by rfl

/-- Reconstructs a planar vessel trajectory `(x, y, ψ, u, v, r)` from a Brunovský trajectory
`(x, v_x, y, v_y)`, heading `ψ`, and yaw rate `r` by rotating `(v_x, v_y)` into the body frame:
`u = v_x \cos ψ + v_y \sin ψ` and `v = -v_x \sin ψ + v_y \cos ψ`. -/
noncomputable def BrunovskyTrajectory.toPlanarVesselTrajectory
    (btraj : BrunovskyTrajectory) (ψ r : ℝ → ℝ) : PlanarVesselTrajectory where
  x := btraj.x
  y := btraj.y
  ψ := ψ
  u := fun t ↦ btraj.vx t * Real.cos (ψ t) + btraj.vy t * Real.sin (ψ t)
  v := fun t ↦ -btraj.vx t * Real.sin (ψ t) + btraj.vy t * Real.cos (ψ t)
  r := r

/-- Definitional equality for `BrunovskyTrajectory.toPlanarVesselTrajectory`. -/
theorem BrunovskyTrajectory.toPlanarVesselTrajectory_def :
    BrunovskyTrajectory.toPlanarVesselTrajectory = fun btraj ψ r ↦
      { x := btraj.x
        y := btraj.y
        ψ := ψ
        u := fun t ↦ btraj.vx t * Real.cos (ψ t) + btraj.vy t * Real.sin (ψ t)
        v := fun t ↦ -btraj.vx t * Real.sin (ψ t) + btraj.vy t * Real.cos (ψ t)
        r := r } := by
  rfl

/-- Longitudinal position `x` of `BrunovskyTrajectory.toPlanarVesselTrajectory`. -/
@[simp]
theorem BrunovskyTrajectory.toPlanarVesselTrajectory_x
    (btraj : BrunovskyTrajectory) (ψ r : ℝ → ℝ) :
    (btraj.toPlanarVesselTrajectory ψ r).x = btraj.x := by
  rfl

/-- Transverse position `y` of `BrunovskyTrajectory.toPlanarVesselTrajectory`. -/
@[simp]
theorem BrunovskyTrajectory.toPlanarVesselTrajectory_y
    (btraj : BrunovskyTrajectory) (ψ r : ℝ → ℝ) :
    (btraj.toPlanarVesselTrajectory ψ r).y = btraj.y := by
  rfl

/-- Heading angle `ψ` of `BrunovskyTrajectory.toPlanarVesselTrajectory`. -/
@[simp]
theorem BrunovskyTrajectory.toPlanarVesselTrajectory_ψ
    (btraj : BrunovskyTrajectory) (ψ r : ℝ → ℝ) :
    (btraj.toPlanarVesselTrajectory ψ r).ψ = ψ := by
  rfl

/-- Body-fixed surge velocity `u` of `BrunovskyTrajectory.toPlanarVesselTrajectory`. -/
@[simp]
theorem BrunovskyTrajectory.toPlanarVesselTrajectory_u
    (btraj : BrunovskyTrajectory) (ψ r : ℝ → ℝ) (t : ℝ) :
    (btraj.toPlanarVesselTrajectory ψ r).u t =
      btraj.vx t * Real.cos (ψ t) + btraj.vy t * Real.sin (ψ t) := by
  rfl

/-- Body-fixed sway velocity `v` of `BrunovskyTrajectory.toPlanarVesselTrajectory`. -/
@[simp]
theorem BrunovskyTrajectory.toPlanarVesselTrajectory_v
    (btraj : BrunovskyTrajectory) (ψ r : ℝ → ℝ) (t : ℝ) :
    (btraj.toPlanarVesselTrajectory ψ r).v t =
      -btraj.vx t * Real.sin (ψ t) + btraj.vy t * Real.cos (ψ t) := by
  rfl

/-- Yaw rate `r` of `BrunovskyTrajectory.toPlanarVesselTrajectory`. -/
@[simp]
theorem BrunovskyTrajectory.toPlanarVesselTrajectory_r
    (btraj : BrunovskyTrajectory) (ψ r : ℝ → ℝ) :
    (btraj.toPlanarVesselTrajectory ψ r).r = r := by
  rfl

/-- Reconstructs a normalized thruster control `(F_u, Γ_r)` from Brunovský variables,
heading `ψ`, and yaw moment `Γ_r`. -/
noncomputable def BrunovskyControl.toThrusterControl
    (β : ℝ) (btraj : BrunovskyTrajectory) (bctrl : BrunovskyControl)
    (ψ Γ_r : ℝ → ℝ) : ThrusterControl where
  fu := reconstructSurgeForce β btraj bctrl ψ
  γr := Γ_r

/-- Definitional equality for `BrunovskyControl.toThrusterControl`. -/
theorem BrunovskyControl.toThrusterControl_def :
    BrunovskyControl.toThrusterControl = fun β btraj bctrl ψ Γ_r ↦
      { fu := reconstructSurgeForce β btraj bctrl ψ
        γr := Γ_r } := by
  rfl

/-- Surge propulsion force `F_u` of `BrunovskyControl.toThrusterControl`. -/
@[simp]
theorem BrunovskyControl.toThrusterControl_F_u
    (β : ℝ) (btraj : BrunovskyTrajectory) (bctrl : BrunovskyControl) (ψ Γ_r : ℝ → ℝ) :
    (bctrl.toThrusterControl β btraj ψ Γ_r).fu = reconstructSurgeForce β btraj bctrl ψ := by rfl

/-- Yaw rotating moment `Γ_r` of `BrunovskyControl.toThrusterControl`. -/
@[simp]
theorem BrunovskyControl.toThrusterControl_Γ_r
    (β : ℝ) (btraj : BrunovskyTrajectory) (bctrl : BrunovskyControl) (ψ Γ_r : ℝ → ℝ) :
    (bctrl.toThrusterControl β btraj ψ Γ_r).γr = Γ_r := by rfl

/-! ### 4. Bidirectional Equivalence of Hovercraft and Brunovský Models -/

/-- Inverse kinematics round-trip: mapping a planar vessel trajectory to Brunovský coordinates
and rotating back by `(ψ, r)` recovers the original trajectory identically. -/
theorem toPlanarVesselTrajectory_toBrunovskyTrajectory (traj : PlanarVesselTrajectory) :
    traj.toBrunovskyTrajectory.toPlanarVesselTrajectory traj.ψ traj.r = traj := by
  ext t <;> simp only [BrunovskyTrajectory.toPlanarVesselTrajectory_x,
    BrunovskyTrajectory.toPlanarVesselTrajectory_y,
    BrunovskyTrajectory.toPlanarVesselTrajectory_ψ,
    BrunovskyTrajectory.toPlanarVesselTrajectory_u,
    BrunovskyTrajectory.toPlanarVesselTrajectory_v,
    BrunovskyTrajectory.toPlanarVesselTrajectory_r,
    PlanarVesselTrajectory.toBrunovskyTrajectory_x,
    PlanarVesselTrajectory.toBrunovskyTrajectory_y,
    PlanarVesselTrajectory.toBrunovskyTrajectory_v_x,
    PlanarVesselTrajectory.toBrunovskyTrajectory_v_y]
  · have htrig := Real.cos_sq_add_sin_sq (traj.ψ t)
    linear_combination traj.u t * htrig
  · have htrig := Real.cos_sq_add_sin_sq (traj.ψ t)
    linear_combination traj.v t * htrig

/-- Forward kinematics round-trip: lifting a Brunovský trajectory to a planar vessel trajectory
with any `(ψ, r)` and projecting back to Brunovský coordinates recovers the original
Brunovský trajectory identically. -/
theorem toBrunovskyTrajectory_toPlanarVesselTrajectory
    (btraj : BrunovskyTrajectory) (ψ r : ℝ → ℝ) :
    (btraj.toPlanarVesselTrajectory ψ r).toBrunovskyTrajectory = btraj := by
  ext t <;> simp only [PlanarVesselTrajectory.toBrunovskyTrajectory_x,
    PlanarVesselTrajectory.toBrunovskyTrajectory_y,
    PlanarVesselTrajectory.toBrunovskyTrajectory_v_x,
    PlanarVesselTrajectory.toBrunovskyTrajectory_v_y,
    BrunovskyTrajectory.toPlanarVesselTrajectory_x,
    BrunovskyTrajectory.toPlanarVesselTrajectory_y,
    BrunovskyTrajectory.toPlanarVesselTrajectory_ψ,
    BrunovskyTrajectory.toPlanarVesselTrajectory_u,
    BrunovskyTrajectory.toPlanarVesselTrajectory_v]
  · have htrig := Real.cos_sq_add_sin_sq (ψ t)
    linear_combination btraj.vx t * htrig
  · have htrig := Real.cos_sq_add_sin_sq (ψ t)
    linear_combination btraj.vy t * htrig

/-- Forward equivalence (`eq:mod_bruno` in Section 3.3 of `arXiv:2505.00168v1`): every solution
`(traj, ctrl)` of the circular-hull hovercraft equations transforms to a solution of the
decoupled planar Brunovský double-integrator equations. -/
theorem hovercraft_toBrunovskySolution
    {p : HovercraftCoefficients} {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (hsol : IsHovercraftSolution p traj ctrl) :
    IsBrunovskySolution traj.toBrunovskyTrajectory (toBrunovskyControl p.β traj ctrl) := by
  rw [isBrunovskySolution_iff]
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [PlanarVesselTrajectory.toBrunovskyTrajectory_x,
      PlanarVesselTrajectory.toBrunovskyTrajectory_v_x] using hx
  · have hvx : HasDerivAt
        (fun s ↦ traj.u s * Real.cos (traj.ψ s) - traj.v s * Real.sin (traj.ψ s))
        (((ctrl.fu t + traj.v t * traj.r t - p.β * traj.u t) * Real.cos (traj.ψ t) +
            traj.u t * (-Real.sin (traj.ψ t) * traj.r t)) -
          ((-traj.u t * traj.r t - p.β * traj.v t) * Real.sin (traj.ψ t) +
            traj.v t * (Real.cos (traj.ψ t) * traj.r t))) t :=
      (hu.mul hcos).sub (hv.mul hsin)
    have heq :
        ((ctrl.fu t + traj.v t * traj.r t - p.β * traj.u t) * Real.cos (traj.ψ t) +
            traj.u t * (-Real.sin (traj.ψ t) * traj.r t)) -
          ((-traj.u t * traj.r t - p.β * traj.v t) * Real.sin (traj.ψ t) +
            traj.v t * (Real.cos (traj.ψ t) * traj.r t)) =
          (toBrunovskyControl p.β traj ctrl).wx t := by
      simp only [toBrunovskyControl_w_x, PlanarVesselTrajectory.toBrunovskyTrajectory_v_x]
      ring
    rwa [heq] at hvx
  · simpa [PlanarVesselTrajectory.toBrunovskyTrajectory_y,
      PlanarVesselTrajectory.toBrunovskyTrajectory_v_y] using hy
  · have hvy : HasDerivAt
        (fun s ↦ traj.u s * Real.sin (traj.ψ s) + traj.v s * Real.cos (traj.ψ s))
        (((ctrl.fu t + traj.v t * traj.r t - p.β * traj.u t) * Real.sin (traj.ψ t) +
            traj.u t * (Real.cos (traj.ψ t) * traj.r t)) +
          ((-traj.u t * traj.r t - p.β * traj.v t) * Real.cos (traj.ψ t) +
            traj.v t * (-Real.sin (traj.ψ t) * traj.r t))) t :=
      (hu.mul hsin).add (hv.mul hcos)
    have heq :
        ((ctrl.fu t + traj.v t * traj.r t - p.β * traj.u t) * Real.sin (traj.ψ t) +
            traj.u t * (Real.cos (traj.ψ t) * traj.r t)) +
          ((-traj.u t * traj.r t - p.β * traj.v t) * Real.cos (traj.ψ t) +
            traj.v t * (-Real.sin (traj.ψ t) * traj.r t)) =
          (toBrunovskyControl p.β traj ctrl).wy t := by
      simp only [toBrunovskyControl_w_y, PlanarVesselTrajectory.toBrunovskyTrajectory_v_y]
      ring
    rwa [heq] at hvy

/-- Converse equivalence (`eq:mod_bruno` and `eq:reconstruct` in Section 3.3 of
`arXiv:2505.00168v1`): given any Brunovský solution `(btraj, bctrl)` and compatible heading,
yaw-rate, and yaw-moment functions `(ψ, r, Γ_r)` such that `F_u = reconstructSurgeForce`
inverts `(w_x + β v_x, w_y + β v_y)` along `(cos ψ, sin ψ)`, the reconstructed planar vessel
trajectory and thruster control solve the circular-hull hovercraft equations. -/
theorem brunovskySolution_toHovercraft
    {p : HovercraftCoefficients} {btraj : BrunovskyTrajectory} {bctrl : BrunovskyControl}
    (hsol : IsBrunovskySolution btraj bctrl)
    {ψ r Γ_r : ℝ → ℝ}
    (hψ : ∀ t : ℝ, HasDerivAt ψ (r t) t)
    (hr : ∀ t : ℝ, HasDerivAt r (Γ_r t - p.γ * r t) t)
    (hwx : ∀ t : ℝ,
      reconstructSurgeForce p.β btraj bctrl ψ t * Real.cos (ψ t) =
        bctrl.wx t + p.β * btraj.vx t)
    (hwy : ∀ t : ℝ,
      reconstructSurgeForce p.β btraj bctrl ψ t * Real.sin (ψ t) =
        bctrl.wy t + p.β * btraj.vy t) :
    IsHovercraftSolution p
      (btraj.toPlanarVesselTrajectory ψ r)
      (bctrl.toThrusterControl p.β btraj ψ Γ_r) := by
  rw [isHovercraftSolution_iff]
  intro t
  have hbx := hsol.hasDerivAt_x t
  have hbvx := hsol.hasDerivAt_v_x t
  have hby := hsol.hasDerivAt_y t
  have hbvy := hsol.hasDerivAt_v_y t
  have hψt := hψ t
  have hrt := hr t
  have hcos : HasDerivAt (fun s ↦ Real.cos (ψ s)) (-Real.sin (ψ t) * r t) t :=
    (Real.hasDerivAt_cos (ψ t)).comp t hψt
  have hsin : HasDerivAt (fun s ↦ Real.sin (ψ s)) (Real.cos (ψ t) * r t) t :=
    (Real.hasDerivAt_sin (ψ t)).comp t hψt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hkin_x : btraj.vx t =
        (btraj.toPlanarVesselTrajectory ψ r).u t * Real.cos (ψ t) -
          (btraj.toPlanarVesselTrajectory ψ r).v t * Real.sin (ψ t) := by
      simp only [BrunovskyTrajectory.toPlanarVesselTrajectory_u,
        BrunovskyTrajectory.toPlanarVesselTrajectory_v]
      have htrig := Real.cos_sq_add_sin_sq (ψ t)
      linear_combination -btraj.vx t * htrig
    simpa only [BrunovskyTrajectory.toPlanarVesselTrajectory_x,
      BrunovskyTrajectory.toPlanarVesselTrajectory_ψ, hkin_x] using hbx
  · have hkin_y : btraj.vy t =
        (btraj.toPlanarVesselTrajectory ψ r).u t * Real.sin (ψ t) +
          (btraj.toPlanarVesselTrajectory ψ r).v t * Real.cos (ψ t) := by
      simp only [BrunovskyTrajectory.toPlanarVesselTrajectory_u,
        BrunovskyTrajectory.toPlanarVesselTrajectory_v]
      have htrig := Real.cos_sq_add_sin_sq (ψ t)
      linear_combination -btraj.vy t * htrig
    simpa only [BrunovskyTrajectory.toPlanarVesselTrajectory_y,
      BrunovskyTrajectory.toPlanarVesselTrajectory_ψ, hkin_y] using hby
  · simpa only [BrunovskyTrajectory.toPlanarVesselTrajectory_ψ,
      BrunovskyTrajectory.toPlanarVesselTrajectory_r] using hψt
  · have hu_deriv : HasDerivAt
        (fun s ↦ btraj.vx s * Real.cos (ψ s) + btraj.vy s * Real.sin (ψ s))
        ((bctrl.wx t * Real.cos (ψ t) + btraj.vx t * (-Real.sin (ψ t) * r t)) +
          (bctrl.wy t * Real.sin (ψ t) + btraj.vy t * (Real.cos (ψ t) * r t))) t :=
      (hbvx.mul hcos).add (hbvy.mul hsin)
    have htrig := Real.cos_sq_add_sin_sq (ψ t)
    have hwxt := hwx t
    have hwyt := hwy t
    simp only [reconstructSurgeForce_apply] at hwxt hwyt
    have heq :
        (bctrl.wx t * Real.cos (ψ t) + btraj.vx t * (-Real.sin (ψ t) * r t)) +
          (bctrl.wy t * Real.sin (ψ t) + btraj.vy t * (Real.cos (ψ t) * r t)) =
          (bctrl.toThrusterControl p.β btraj ψ Γ_r).fu t +
            (btraj.toPlanarVesselTrajectory ψ r).v t *
              (btraj.toPlanarVesselTrajectory ψ r).r t -
            p.β * (btraj.toPlanarVesselTrajectory ψ r).u t := by
      simp only [BrunovskyControl.toThrusterControl_F_u, reconstructSurgeForce_apply,
        BrunovskyTrajectory.toPlanarVesselTrajectory_u,
        BrunovskyTrajectory.toPlanarVesselTrajectory_v,
        BrunovskyTrajectory.toPlanarVesselTrajectory_r]
      linear_combination
        Real.cos (ψ t) * hwxt + Real.sin (ψ t) * hwyt -
          ((bctrl.wx t + p.β * btraj.vx t) * Real.cos (ψ t) +
            (bctrl.wy t + p.β * btraj.vy t) * Real.sin (ψ t)) * htrig
    rwa [heq] at hu_deriv
  · have hv_deriv : HasDerivAt
        (fun s ↦ -btraj.vx s * Real.sin (ψ s) + btraj.vy s * Real.cos (ψ s))
        ((-bctrl.wx t * Real.sin (ψ t) + -btraj.vx t * (Real.cos (ψ t) * r t)) +
          (bctrl.wy t * Real.cos (ψ t) + btraj.vy t * (-Real.sin (ψ t) * r t))) t :=
      ((hbvx.neg).mul hsin).add (hbvy.mul hcos)
    have hwxt := hwx t
    have hwyt := hwy t
    simp only [reconstructSurgeForce_apply] at hwxt hwyt
    have heq :
        (-bctrl.wx t * Real.sin (ψ t) + -btraj.vx t * (Real.cos (ψ t) * r t)) +
          (bctrl.wy t * Real.cos (ψ t) + btraj.vy t * (-Real.sin (ψ t) * r t)) =
          -(btraj.toPlanarVesselTrajectory ψ r).u t *
              (btraj.toPlanarVesselTrajectory ψ r).r t -
            p.β * (btraj.toPlanarVesselTrajectory ψ r).v t := by
      simp only [BrunovskyTrajectory.toPlanarVesselTrajectory_u,
        BrunovskyTrajectory.toPlanarVesselTrajectory_v,
        BrunovskyTrajectory.toPlanarVesselTrajectory_r]
      linear_combination Real.sin (ψ t) * hwxt - Real.cos (ψ t) * hwyt
    rwa [heq] at hv_deriv
  · simpa only [BrunovskyTrajectory.toPlanarVesselTrajectory_r,
      BrunovskyControl.toThrusterControl_Γ_r] using hrt

/-! ### 5. Exact Input Inversion & Four-Quadrant Regularization -/

/-- Exact right-inverse property of the `Real.arctan` input reconstruction (`eq:reconstruct` in
Section 3.3 of `arXiv:2505.00168v1`) away from the `w_x(t) + β v_x(t) = 0` singularity. -/
theorem reconstruct_arctan_right_inv
    (β : ℝ) (btraj : BrunovskyTrajectory) (bctrl : BrunovskyControl) {t : ℝ}
    (hx : bctrl.wx t + β * btraj.vx t ≠ 0) :
    let ψ := reconstructHeadingArctan β btraj bctrl
    let F_u := reconstructSurgeForce β btraj bctrl ψ
    F_u t * Real.cos (ψ t) - β * btraj.vx t = bctrl.wx t ∧
      F_u t * Real.sin (ψ t) - β * btraj.vy t = bctrl.wy t := by
  dsimp only
  set X : ℝ := bctrl.wx t + β * btraj.vx t
  set Y : ℝ := bctrl.wy t + β * btraj.vy t
  set s : ℝ := Real.sqrt (1 + (Y / X) ^ 2)
  have hs_pos : 0 < 1 + (Y / X) ^ 2 := by positivity
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hs_sq : s ^ 2 = 1 + (Y / X) ^ 2 := Real.sq_sqrt hs_pos.le
  have hcos : Real.cos (reconstructHeadingArctan β btraj bctrl t) = 1 / s := by
    rw [reconstructHeadingArctan_apply]
    exact Real.cos_arctan (Y / X)
  have hsin : Real.sin (reconstructHeadingArctan β btraj bctrl t) = (Y / X) / s := by
    rw [reconstructHeadingArctan_apply]
    exact Real.sin_arctan (Y / X)
  have hFu_cos :
      reconstructSurgeForce β btraj bctrl (reconstructHeadingArctan β btraj bctrl) t *
        Real.cos (reconstructHeadingArctan β btraj bctrl t) = X := by
    rw [reconstructSurgeForce_apply, hcos, hsin]
    calc
      (X * (1 / s) + Y * ((Y / X) / s)) * (1 / s) =
          X * (1 + (Y / X) ^ 2) / s ^ 2 := by
        field_simp
      _ = X * s ^ 2 / s ^ 2 := by rw [hs_sq]
      _ = X := mul_div_cancel_right₀ X (pow_ne_zero 2 hs_ne)
  have hFu_sin :
      reconstructSurgeForce β btraj bctrl (reconstructHeadingArctan β btraj bctrl) t *
        Real.sin (reconstructHeadingArctan β btraj bctrl t) = Y := by
    rw [reconstructSurgeForce_apply, hcos, hsin]
    calc
      (X * (1 / s) + Y * ((Y / X) / s)) * ((Y / X) / s) =
          Y * (1 + (Y / X) ^ 2) / s ^ 2 := by
        field_simp
      _ = Y * s ^ 2 / s ^ 2 := by rw [hs_sq]
      _ = Y := mul_div_cancel_right₀ Y (pow_ne_zero 2 hs_ne)
  refine ⟨?_, ?_⟩
  · dsimp only [X] at hFu_cos
    linarith
  · dsimp only [Y] at hFu_sin
    linarith

/-- Unconditional right-inverse property of the four-quadrant `Real.arctan2` input
reconstruction (`Remark 1` in Section 3.3 of `arXiv:2505.00168v1`), valid for all `t : ℝ`
including across the `w_x(t) + β v_x(t) = 0` singularity and at `(0, 0)`. -/
theorem reconstruct_arctan2_right_inv
    (β : ℝ) (btraj : BrunovskyTrajectory) (bctrl : BrunovskyControl) (t : ℝ) :
    let ψ := reconstructHeadingArctan2 β btraj bctrl
    let F_u := reconstructSurgeForce β btraj bctrl ψ
    F_u t * Real.cos (ψ t) - β * btraj.vx t = bctrl.wx t ∧
      F_u t * Real.sin (ψ t) - β * btraj.vy t = bctrl.wy t := by
  dsimp only
  set X : ℝ := bctrl.wx t + β * btraj.vx t
  set Y : ℝ := bctrl.wy t + β * btraj.vy t
  set R : ℝ := Real.sqrt (X ^ 2 + Y ^ 2)
  set θ : ℝ := reconstructHeadingArctan2 β btraj bctrl t
  have hcos : R * Real.cos θ = X := Real.norm_mul_cos_arctan2 Y X
  have hsin : R * Real.sin θ = Y := Real.norm_mul_sin_arctan2 Y X
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hFu :
      reconstructSurgeForce β btraj bctrl (reconstructHeadingArctan2 β btraj bctrl) t = R := by
    rw [reconstructSurgeForce_apply]
    change X * Real.cos θ + Y * Real.sin θ = R
    calc
      X * Real.cos θ + Y * Real.sin θ =
          (R * Real.cos θ) * Real.cos θ + (R * Real.sin θ) * Real.sin θ := by
        rw [hcos, hsin]
      _ = R * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = R := by rw [htrig, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hFu, hcos]
    dsimp only [X]
    ring
  · rw [hFu, hsin]
    dsimp only [Y]
    ring

/-- On the open right half-plane `0 < w_x(t) + β v_x(t)`, the four-quadrant heading
reconstruction `reconstructHeadingArctan2` agrees with `reconstructHeadingArctan`. -/
theorem reconstructHeadingArctan2_eq_arctan_of_pos
    (β : ℝ) (btraj : BrunovskyTrajectory) (bctrl : BrunovskyControl) {t : ℝ}
    (hx : 0 < bctrl.wx t + β * btraj.vx t) :
    reconstructHeadingArctan2 β btraj bctrl t =
      reconstructHeadingArctan β btraj bctrl t := by
  rw [reconstructHeadingArctan2_apply, reconstructHeadingArctan_apply]
  exact Real.arctan2_of_pos (y := bctrl.wy t + β * btraj.vy t) hx

/-- Applying the forward Brunovský control transformation `toBrunovskyControl` to the
reconstructed trajectory and `Real.arctan2`-based thruster control recovers `bctrl`
unconditionally. -/
theorem toBrunovskyControl_reconstruct_arctan2
    (β : ℝ) (btraj : BrunovskyTrajectory) (bctrl : BrunovskyControl) (r Γ_r : ℝ → ℝ) :
    let ψ := reconstructHeadingArctan2 β btraj bctrl
    toBrunovskyControl β (btraj.toPlanarVesselTrajectory ψ r)
      (bctrl.toThrusterControl β btraj ψ Γ_r) = bctrl := by
  dsimp only
  ext t
  · rw [toBrunovskyControl_w_x, toBrunovskyTrajectory_toPlanarVesselTrajectory,
      BrunovskyTrajectory.toPlanarVesselTrajectory_ψ, BrunovskyControl.toThrusterControl_F_u]
    exact (reconstruct_arctan2_right_inv β btraj bctrl t).1
  · rw [toBrunovskyControl_w_y, toBrunovskyTrajectory_toPlanarVesselTrajectory,
      BrunovskyTrajectory.toPlanarVesselTrajectory_ψ, BrunovskyControl.toThrusterControl_F_u]
    exact (reconstruct_arctan2_right_inv β btraj bctrl t).2

/-- Unconditional hovercraft realization via four-quadrant `Real.arctan2` heading
reconstruction: for any Brunovský solution `(btraj, bctrl)` whose `Real.arctan2`-reconstructed
heading `ψ = reconstructHeadingArctan2 p.β btraj bctrl` has yaw rate `r` and yaw moment `Γ_r`,
the reconstructed trajectory and thruster control solve the hovercraft equations. -/
theorem brunovskySolution_toHovercraft_of_arctan2
    {p : HovercraftCoefficients} {btraj : BrunovskyTrajectory} {bctrl : BrunovskyControl}
    (hsol : IsBrunovskySolution btraj bctrl)
    {r Γ_r : ℝ → ℝ}
    (hψ : ∀ t : ℝ, HasDerivAt (reconstructHeadingArctan2 p.β btraj bctrl) (r t) t)
    (hr : ∀ t : ℝ, HasDerivAt r (Γ_r t - p.γ * r t) t) :
    IsHovercraftSolution p
      (btraj.toPlanarVesselTrajectory (reconstructHeadingArctan2 p.β btraj bctrl) r)
      (bctrl.toThrusterControl p.β btraj (reconstructHeadingArctan2 p.β btraj bctrl) Γ_r) := by
  refine brunovskySolution_toHovercraft hsol hψ hr ?_ ?_
  · intro t
    have hinv := (reconstruct_arctan2_right_inv p.β btraj bctrl t).1
    linarith
  · intro t
    have hinv := (reconstruct_arctan2_right_inv p.β btraj bctrl t).2
    linarith

end Papers.arxiv_2505_00168
