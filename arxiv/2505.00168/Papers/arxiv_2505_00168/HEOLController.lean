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

public import Papers.arxiv_2505_00168.BrunovskyForm
public import Papers.arxiv_2505_00168.Flatness
public import PaperLib.Optimization.ModelFreeControl.SecondOrder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# HEOL Guidance and Control for Surface Vessels

This module formalizes the Homeostat / Flatness-based Model-Free Control (HEOL) guidance and
control design from Section 4 (`sec:controller`, equations `eq:ctrl_nom`, `homeo`, `estimat`,
`ipd`, `ipd2`, and `eq:reconstruct_final`) and the cascade architecture (`fig:schema_bloc`) of
Loïck Degorre, Emmanuel Delaleau, Cédric Join, and Michel Fliess, *Guidance and Control of
Unmanned Surface Vehicles via HEOL* (`arXiv:2505.00168v1`).

All definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main Definitions & Results

- `nominalControl`, `trackingError`, `trackingErrorVel`, and `trackingError_closedLoop_split`:
  Nominal feedforward Brunovský control (`w_x^* = \ddot{x}^*`, `w_y^* = \ddot{y}^*`) and exact
  closed-loop tracking-error differentiation split.
- `HomeostatRemainder`, `surfaceVesselMismatchX`, `surfaceVesselMismatchY`,
  `surfaceVesselMismatch_hovercraft_eq_zero`, `surfaceVessel_brunovsky_hasDerivAt`,
  `surfaceVesselHomeostat`, `perturbedBrunovsky_homeostat_eq`, and `surfaceVessel_homeostat_eq`:
  Exact inertial-frame mismatch acceleration between a generic surface vessel and the
  circular-hull hovercraft surrogate, vanishing identically for circular-hull hovercraft
  coefficients, and the resulting decoupled second-order homeostats.
- `heolAlgebraicEst`, `heolAlgebraicEst_eq_kernel_integral`, `heolAlgebraicEst_eq_const`, and
  `abs_heolAlgebraicEst_sub_le`: Repaired second-order sliding-window algebraic remainder
  estimator instantiated from `Dynamics.secondOrderAlgebraicEst`.
- `IPDGains`, `IPDGains.IsHurwitz`, `ipdFeedbackTerm`, `heolBrunovskyControl`,
  `heolBrunovskyControl_eq_nominal_sub_ipd`, and `heol_closedLoop_exponential_convergence`:
  Intelligent PD feedback stabilization with Hurwitz gains, Lyapunov exponential decay bounds,
  and asymptotic convergence to zero.
- `riachySignal` and `riachy_homeostat_reduction`: Riachy's derivative-free integral auxiliary
  output reformulating the second-order iPD homeostat without differentiating the tracking error.
- `HEOLGuidanceOutput`, `heolGuidanceArctan`, `heolGuidanceArctan2`,
  `heolGuidanceArctan2_eq_arctan_of_pos`, `heolGuidanceArctan2_exact_feedforward`, and
  `heol_nominal_feedforward_tracking`: Repaired cascade thruster guidance reconstruction and
  nominal hovercraft tracking verification.
-/

public section

open scoped Topology

namespace Papers.arxiv_2505_00168

/-! ### 1. Nominal Feedforward Controls and Tracking Error -/

/-- Nominal feedforward Brunovský control `(w_x^*, w_y^*) = (\ddot{x}^*, \ddot{y}^*)`
along a desired planar flat trajectory. -/
def nominalControl (z_ref : PlanarFlatTrajectory) : BrunovskyControl where
  wx := z_ref.ddx
  wy := z_ref.ddy

/-- Definitional equality for `nominalControl`. -/
theorem nominalControl_def :
    nominalControl = fun z_ref ↦ { wx := z_ref.ddx, wy := z_ref.ddy } := by
  rfl

/-- Longitudinal virtual acceleration `w_x` of `nominalControl`. -/
@[simp]
theorem nominalControl_w_x (z_ref : PlanarFlatTrajectory) :
    (nominalControl z_ref).wx = z_ref.ddx := by
  rfl

/-- Transverse virtual acceleration `w_y` of `nominalControl`. -/
@[simp]
theorem nominalControl_w_y (z_ref : PlanarFlatTrajectory) :
    (nominalControl z_ref).wy = z_ref.ddy := by
  rfl

/-- Position tracking error `e(t) = ref(t) - actual(t)`. -/
def trackingError (ref actual : ℝ → ℝ) (t : ℝ) : ℝ :=
  ref t - actual t

/-- Definitional equality for `trackingError`. -/
theorem trackingError_def :
    trackingError = fun ref actual t ↦ ref t - actual t := by
  rfl

/-- Pointwise evaluation of `trackingError`. -/
@[simp]
theorem trackingError_apply (ref actual : ℝ → ℝ) (t : ℝ) :
    trackingError ref actual t = ref t - actual t := by
  rfl

/-- Velocity tracking error `de(t) = dref(t) - dactual(t)`. -/
def trackingErrorVel (dref dactual : ℝ → ℝ) (t : ℝ) : ℝ :=
  dref t - dactual t

/-- Definitional equality for `trackingErrorVel`. -/
theorem trackingErrorVel_def :
    trackingErrorVel = fun dref dactual t ↦ dref t - dactual t := by
  rfl

/-- Pointwise evaluation of `trackingErrorVel`. -/
@[simp]
theorem trackingErrorVel_apply (dref dactual : ℝ → ℝ) (t : ℝ) :
    trackingErrorVel dref dactual t = dref t - dactual t := by
  rfl

/-- Exact closed-loop differentiation split: when `w_x = \ddot{x}^* - \Delta w_x`, the position
error `trackingError x_ref x` has first derivative `trackingErrorVel dx_ref dx` and second
derivative `\Delta w_x`. -/
theorem trackingError_closedLoop_split
    {x dx x_ref dx_ref ddx_ref Δw_x : ℝ → ℝ} {w_x t : ℝ}
    (hx : HasDerivAt x (dx t) t)
    (hdx : HasDerivAt dx w_x t)
    (hx_ref : HasDerivAt x_ref (dx_ref t) t)
    (hdx_ref : HasDerivAt dx_ref (ddx_ref t) t)
    (hw : w_x = ddx_ref t - Δw_x t) :
    HasDerivAt (trackingError x_ref x) (trackingErrorVel dx_ref dx t) t ∧
      HasDerivAt (trackingErrorVel dx_ref dx) (Δw_x t) t := by
  have hfun_e : trackingError x_ref x = fun s ↦ x_ref s - x s :=
    funext (trackingError_apply x_ref x)
  have hfun_de : trackingErrorVel dx_ref dx = fun s ↦ dx_ref s - dx s :=
    funext (trackingErrorVel_apply dx_ref dx)
  refine ⟨?_, ?_⟩
  · rw [hfun_e, trackingErrorVel_apply]
    exact hx_ref.sub hx
  · rw [hfun_de]
    refine (hdx_ref.sub hdx).congr_deriv ?_
    rw [hw]
    ring

/-! ### 2. Surface Vessel Inertial-Frame Mismatch and Homeostat -/

/-- Decoupled homeostat remainder `(F_x, F_y)` aggregating external inertial-frame disturbances
and unmodeled surface-vessel mismatch accelerations. -/
@[ext]
structure HomeostatRemainder where
  /-- Longitudinal homeostat remainder `F_x(t)`. -/
  fx : ℝ → ℝ
  /-- Transverse homeostat remainder `F_y(t)`. -/
  fy : ℝ → ℝ

/-- Longitudinal inertial-frame acceleration mismatch between a surface vessel with coefficients
`p` and the hovercraft Brunovský surrogate with damping `β`:
`(a - 1) v r \cos ψ - (b + 1) u r \sin ψ - (β_u - β) u \cos ψ + (β_v - β) v \sin ψ`. -/
noncomputable def surfaceVesselMismatchX
    (p : SurfaceVesselCoefficients) (β : ℝ) (traj : PlanarVesselTrajectory) (t : ℝ) : ℝ :=
  (p.a - 1) * traj.v t * traj.r t * Real.cos (traj.ψ t) -
    (p.b + 1) * traj.u t * traj.r t * Real.sin (traj.ψ t) -
    (p.βu - β) * traj.u t * Real.cos (traj.ψ t) +
    (p.βv - β) * traj.v t * Real.sin (traj.ψ t)

/-- Definitional equality for `surfaceVesselMismatchX`. -/
theorem surfaceVesselMismatchX_def :
    surfaceVesselMismatchX = fun p β traj t ↦
      (p.a - 1) * traj.v t * traj.r t * Real.cos (traj.ψ t) -
        (p.b + 1) * traj.u t * traj.r t * Real.sin (traj.ψ t) -
        (p.βu - β) * traj.u t * Real.cos (traj.ψ t) +
        (p.βv - β) * traj.v t * Real.sin (traj.ψ t) := by
  rfl

/-- Pointwise evaluation of `surfaceVesselMismatchX`. -/
@[simp]
theorem surfaceVesselMismatchX_apply
    (p : SurfaceVesselCoefficients) (β : ℝ) (traj : PlanarVesselTrajectory) (t : ℝ) :
    surfaceVesselMismatchX p β traj t =
      (p.a - 1) * traj.v t * traj.r t * Real.cos (traj.ψ t) -
        (p.b + 1) * traj.u t * traj.r t * Real.sin (traj.ψ t) -
        (p.βu - β) * traj.u t * Real.cos (traj.ψ t) +
        (p.βv - β) * traj.v t * Real.sin (traj.ψ t) := by
  rfl

/-- Transverse inertial-frame acceleration mismatch between a surface vessel with coefficients
`p` and the hovercraft Brunovský surrogate with damping `β`:
`(a - 1) v r \sin ψ + (b + 1) u r \cos ψ - (β_u - β) u \sin ψ - (β_v - β) v \cos ψ`. -/
noncomputable def surfaceVesselMismatchY
    (p : SurfaceVesselCoefficients) (β : ℝ) (traj : PlanarVesselTrajectory) (t : ℝ) : ℝ :=
  (p.a - 1) * traj.v t * traj.r t * Real.sin (traj.ψ t) +
    (p.b + 1) * traj.u t * traj.r t * Real.cos (traj.ψ t) -
    (p.βu - β) * traj.u t * Real.sin (traj.ψ t) -
    (p.βv - β) * traj.v t * Real.cos (traj.ψ t)

/-- Definitional equality for `surfaceVesselMismatchY`. -/
theorem surfaceVesselMismatchY_def :
    surfaceVesselMismatchY = fun p β traj t ↦
      (p.a - 1) * traj.v t * traj.r t * Real.sin (traj.ψ t) +
        (p.b + 1) * traj.u t * traj.r t * Real.cos (traj.ψ t) -
        (p.βu - β) * traj.u t * Real.sin (traj.ψ t) -
        (p.βv - β) * traj.v t * Real.cos (traj.ψ t) := by
  rfl

/-- Pointwise evaluation of `surfaceVesselMismatchY`. -/
@[simp]
theorem surfaceVesselMismatchY_apply
    (p : SurfaceVesselCoefficients) (β : ℝ) (traj : PlanarVesselTrajectory) (t : ℝ) :
    surfaceVesselMismatchY p β traj t =
      (p.a - 1) * traj.v t * traj.r t * Real.sin (traj.ψ t) +
        (p.b + 1) * traj.u t * traj.r t * Real.cos (traj.ψ t) -
        (p.βu - β) * traj.u t * Real.sin (traj.ψ t) -
        (p.βv - β) * traj.v t * Real.cos (traj.ψ t) := by
  rfl

/-- For any circular-hull hovercraft parameters `ph`, both inertial-frame model mismatch terms
vanish identically. -/
theorem surfaceVesselMismatch_hovercraft_eq_zero
    (ph : HovercraftCoefficients) (traj : PlanarVesselTrajectory) (t : ℝ) :
    surfaceVesselMismatchX ph.toSurfaceVesselCoefficients ph.β traj t = 0 ∧
      surfaceVesselMismatchY ph.toSurfaceVesselCoefficients ph.β traj t = 0 := by
  simp only [surfaceVesselMismatchX_apply, surfaceVesselMismatchY_apply,
    HovercraftCoefficients.toSurfaceVesselCoefficients_a,
    HovercraftCoefficients.toSurfaceVesselCoefficients_b,
    HovercraftCoefficients.toSurfaceVesselCoefficients_β_u,
    HovercraftCoefficients.toSurfaceVesselCoefficients_β_v]
  constructor <;> ring

/-- Inertial-frame Brunovský derivatives along an exact surface vessel solution:
`\dot{v}_x = w_x + surfaceVesselMismatchX` and `\dot{v}_y = w_y + surfaceVesselMismatchY`. -/
theorem surfaceVessel_brunovsky_hasDerivAt
    {p : SurfaceVesselCoefficients} {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (hsol : IsSurfaceVesselSolution p traj ctrl) (β t : ℝ) :
    HasDerivAt traj.toBrunovskyTrajectory.x (traj.toBrunovskyTrajectory.vx t) t ∧
      HasDerivAt traj.toBrunovskyTrajectory.vx
        ((toBrunovskyControl β traj ctrl).wx t + surfaceVesselMismatchX p β traj t) t ∧
      HasDerivAt traj.toBrunovskyTrajectory.y (traj.toBrunovskyTrajectory.vy t) t ∧
      HasDerivAt traj.toBrunovskyTrajectory.vy
        ((toBrunovskyControl β traj ctrl).wy t + surfaceVesselMismatchY p β traj t) t := by
  have hx := hsol.hasDerivAt_x t
  have hy := hsol.hasDerivAt_y t
  have hψ := hsol.hasDerivAt_ψ t
  have hu := hsol.hasDerivAt_u t
  have hv := hsol.hasDerivAt_v t
  have hcos : HasDerivAt (fun s ↦ Real.cos (traj.ψ s)) (-Real.sin (traj.ψ t) * traj.r t) t :=
    (Real.hasDerivAt_cos (traj.ψ t)).comp t hψ
  have hsin : HasDerivAt (fun s ↦ Real.sin (traj.ψ s)) (Real.cos (traj.ψ t) * traj.r t) t :=
    (Real.hasDerivAt_sin (traj.ψ t)).comp t hψ
  have hfun_vx : traj.toBrunovskyTrajectory.vx =
      fun s ↦ traj.u s * Real.cos (traj.ψ s) - traj.v s * Real.sin (traj.ψ s) :=
    funext (PlanarVesselTrajectory.toBrunovskyTrajectory_v_x traj)
  have hfun_vy : traj.toBrunovskyTrajectory.vy =
      fun s ↦ traj.u s * Real.sin (traj.ψ s) + traj.v s * Real.cos (traj.ψ s) :=
    funext (PlanarVesselTrajectory.toBrunovskyTrajectory_v_y traj)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [PlanarVesselTrajectory.toBrunovskyTrajectory_x,
      PlanarVesselTrajectory.toBrunovskyTrajectory_v_x] using hx
  · rw [hfun_vx]
    refine ((hu.mul hcos).sub (hv.mul hsin)).congr_deriv ?_
    simp only [toBrunovskyControl_w_x, PlanarVesselTrajectory.toBrunovskyTrajectory_v_x,
      surfaceVesselMismatchX_apply]
    ring
  · simpa only [PlanarVesselTrajectory.toBrunovskyTrajectory_y,
      PlanarVesselTrajectory.toBrunovskyTrajectory_v_y] using hy
  · rw [hfun_vy]
    refine ((hu.mul hsin).add (hv.mul hcos)).congr_deriv ?_
    simp only [toBrunovskyControl_w_y, PlanarVesselTrajectory.toBrunovskyTrajectory_v_y,
      surfaceVesselMismatchY_apply]
    ring

/-- Canonical homeostat remainder `F_x = -(d_x + mismatch_x)`, `F_y = -(d_y + mismatch_y)`
induced by external inertial disturbances `(d_x, d_y)` and surface-vessel mismatch. -/
noncomputable def surfaceVesselHomeostat
    (p : SurfaceVesselCoefficients) (β : ℝ) (traj : PlanarVesselTrajectory)
    (d_x d_y : ℝ → ℝ) : HomeostatRemainder where
  fx := fun t ↦ -(d_x t + surfaceVesselMismatchX p β traj t)
  fy := fun t ↦ -(d_y t + surfaceVesselMismatchY p β traj t)

/-- Definitional equality for `surfaceVesselHomeostat`. -/
theorem surfaceVesselHomeostat_def :
    surfaceVesselHomeostat = fun p β traj d_x d_y ↦
      { fx := fun t ↦ -(d_x t + surfaceVesselMismatchX p β traj t)
        fy := fun t ↦ -(d_y t + surfaceVesselMismatchY p β traj t) } := by
  rfl

/-- Longitudinal remainder `F_x` of `surfaceVesselHomeostat`. -/
@[simp]
theorem surfaceVesselHomeostat_F_x
    (p : SurfaceVesselCoefficients) (β : ℝ) (traj : PlanarVesselTrajectory)
    (d_x d_y : ℝ → ℝ) (t : ℝ) :
    (surfaceVesselHomeostat p β traj d_x d_y).fx t =
      -(d_x t + surfaceVesselMismatchX p β traj t) := by
  rfl

/-- Transverse remainder `F_y` of `surfaceVesselHomeostat`. -/
@[simp]
theorem surfaceVesselHomeostat_F_y
    (p : SurfaceVesselCoefficients) (β : ℝ) (traj : PlanarVesselTrajectory)
    (d_x d_y : ℝ → ℝ) (t : ℝ) :
    (surfaceVesselHomeostat p β traj d_x d_y).fy t =
      -(d_y t + surfaceVesselMismatchY p β traj t) := by
  rfl

/-- For a circular-hull hovercraft, `surfaceVesselHomeostat` reduces solely to the negated
external inertial disturbances `(-d_x, -d_y)`. -/
theorem hovercraftHomeostat_eq
    (ph : HovercraftCoefficients) (traj : PlanarVesselTrajectory) (d_x d_y : ℝ → ℝ) :
    surfaceVesselHomeostat ph.toSurfaceVesselCoefficients ph.β traj d_x d_y =
      { fx := fun t ↦ -d_x t, fy := fun t ↦ -d_y t } := by
  ext t
  · rw [surfaceVesselHomeostat_F_x, (surfaceVesselMismatch_hovercraft_eq_zero ph traj t).1,
      add_zero]
  · rw [surfaceVesselHomeostat_F_y, (surfaceVesselMismatch_hovercraft_eq_zero ph traj t).2,
      add_zero]

/-- Perturbed Brunovský tracking-error homeostat: for a disturbed Brunovský plant with
accelerations `w_x + mismatch_x + d_x` and `w_y + mismatch_y + d_y` driven by
`w_x = \ddot{x}^* - \Delta w_x` and `w_y = \ddot{y}^* - \Delta w_y`, the tracking errors
`(e_x, de_x)` and `(e_y, de_y)` obey second-order ultra-local homeostats with
`F_x = -(d_x + mismatch_x)` and `F_y = -(d_y + mismatch_y)`. -/
theorem perturbedBrunovsky_homeostat_eq
    {btraj : BrunovskyTrajectory} {z_ref : PlanarFlatTrajectory} (hz : z_ref.IsC2)
    {Δw_x Δw_y d_x d_y mismatch_x mismatch_y : ℝ → ℝ}
    (hx : ∀ t : ℝ, HasDerivAt btraj.x (btraj.vx t) t)
    (hvx : ∀ t : ℝ, HasDerivAt btraj.vx
      ((nominalControl z_ref).wx t - Δw_x t + mismatch_x t + d_x t) t)
    (hy : ∀ t : ℝ, HasDerivAt btraj.y (btraj.vy t) t)
    (hvy : ∀ t : ℝ, HasDerivAt btraj.vy
      ((nominalControl z_ref).wy t - Δw_y t + mismatch_y t + d_y t) t) :
    let F : HomeostatRemainder :=
      { fx := fun t ↦ -(d_x t + mismatch_x t)
        fy := fun t ↦ -(d_y t + mismatch_y t) }
    Dynamics.IsSecondOrderUltraLocal F.fx 1 Δw_x
      (trackingError z_ref.x btraj.x) (trackingErrorVel z_ref.dx btraj.vx) ∧
    Dynamics.IsSecondOrderUltraLocal F.fy 1 Δw_y
      (trackingError z_ref.y btraj.y) (trackingErrorVel z_ref.dy btraj.vy) := by
  dsimp only
  rw [Dynamics.isSecondOrderUltraLocal_iff, Dynamics.isSecondOrderUltraLocal_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hsplit := trackingError_closedLoop_split (hx t) (hvx t)
      (hz.hasDerivAt_x t) (hz.hasDerivAt_dx t)
      (w_x := (nominalControl z_ref).wx t - Δw_x t + mismatch_x t + d_x t)
      (Δw_x := fun s ↦ -(d_x s + mismatch_x s) + Δw_x s)
      (by simp only [nominalControl_w_x]; ring)
    refine ⟨hsplit.1, ?_⟩
    simpa only [one_mul] using hsplit.2
  · have hsplit := trackingError_closedLoop_split (hy t) (hvy t)
      (hz.hasDerivAt_y t) (hz.hasDerivAt_dy t)
      (w_x := (nominalControl z_ref).wy t - Δw_y t + mismatch_y t + d_y t)
      (Δw_x := fun s ↦ -(d_y s + mismatch_y s) + Δw_y s)
      (by simp only [nominalControl_w_y]; ring)
    refine ⟨hsplit.1, ?_⟩
    simpa only [one_mul] using hsplit.2

/-- Exact homeostat along a surface vessel solution: when the hovercraft-surrogate virtual
control satisfies `(toBrunovskyControl β traj ctrl).w_x t = (nominalControl z_ref).w_x t - Δw_x t`
(and similarly for `y`), the inertial tracking errors obey `IsSecondOrderUltraLocal` with
homeostat remainder `surfaceVesselHomeostat p β traj 0 0`. -/
theorem surfaceVessel_homeostat_eq
    {p : SurfaceVesselCoefficients} {β : ℝ}
    {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (hsol : IsSurfaceVesselSolution p traj ctrl)
    {z_ref : PlanarFlatTrajectory} (hz : z_ref.IsC2)
    {Δw_x Δw_y : ℝ → ℝ}
    (hw_x : ∀ t : ℝ,
      (toBrunovskyControl β traj ctrl).wx t = (nominalControl z_ref).wx t - Δw_x t)
    (hw_y : ∀ t : ℝ,
      (toBrunovskyControl β traj ctrl).wy t = (nominalControl z_ref).wy t - Δw_y t) :
    let F := surfaceVesselHomeostat p β traj (fun _ ↦ 0) (fun _ ↦ 0)
    Dynamics.IsSecondOrderUltraLocal F.fx 1 Δw_x
      (trackingError z_ref.x traj.toBrunovskyTrajectory.x)
      (trackingErrorVel z_ref.dx traj.toBrunovskyTrajectory.vx) ∧
    Dynamics.IsSecondOrderUltraLocal F.fy 1 Δw_y
      (trackingError z_ref.y traj.toBrunovskyTrajectory.y)
      (trackingErrorVel z_ref.dy traj.toBrunovskyTrajectory.vy) := by
  dsimp only
  have hpert := perturbedBrunovsky_homeostat_eq (btraj := traj.toBrunovskyTrajectory) hz
    (d_x := fun _ ↦ 0) (d_y := fun _ ↦ 0)
    (mismatch_x := surfaceVesselMismatchX p β traj)
    (mismatch_y := surfaceVesselMismatchY p β traj)
    (Δw_x := Δw_x) (Δw_y := Δw_y)
    (fun t ↦ (surfaceVessel_brunovsky_hasDerivAt hsol β t).1)
    (fun t ↦ by
      have hvx := (surfaceVessel_brunovsky_hasDerivAt hsol β t).2.1
      rw [hw_x t] at hvx
      simpa only [add_zero] using hvx)
    (fun t ↦ (surfaceVessel_brunovsky_hasDerivAt hsol β t).2.2.1)
    (fun t ↦ by
      have hvy := (surfaceVessel_brunovsky_hasDerivAt hsol β t).2.2.2
      rw [hw_y t] at hvy
      simpa only [add_zero] using hvy)
  have hFx : (surfaceVesselHomeostat p β traj (fun _ ↦ 0) (fun _ ↦ 0)).fx =
      fun t ↦ -(0 + surfaceVesselMismatchX p β traj t) :=
    funext (surfaceVesselHomeostat_F_x p β traj _ _)
  have hFy : (surfaceVesselHomeostat p β traj (fun _ ↦ 0) (fun _ ↦ 0)).fy =
      fun t ↦ -(0 + surfaceVesselMismatchY p β traj t) :=
    funext (surfaceVesselHomeostat_F_y p β traj _ _)
  rwa [hFx, hFy]

/-! ### 3. Second-Order Algebraic Disturbance Estimator -/

/-- Repaired second-order sliding-window algebraic remainder estimator over `[t - T, t]` for a
unit-gain homeostat (`α = 1`). This instantiates `Dynamics.secondOrderAlgebraicEst 1 T e Δw t`,
correcting the weight power and integral-kernel sign in the paper. -/
noncomputable def heolAlgebraicEst (T : ℝ) (e Δw : ℝ → ℝ) (t : ℝ) : ℝ :=
  Dynamics.secondOrderAlgebraicEst 1 T e Δw t

/-- Definitional equality for `heolAlgebraicEst`. -/
theorem heolAlgebraicEst_def :
    heolAlgebraicEst = fun T e Δw t ↦ Dynamics.secondOrderAlgebraicEst 1 T e Δw t := by
  rfl

/-- Pointwise evaluation of `heolAlgebraicEst`. -/
@[simp]
theorem heolAlgebraicEst_apply (T : ℝ) (e Δw : ℝ → ℝ) (t : ℝ) :
    heolAlgebraicEst T e Δw t = Dynamics.secondOrderAlgebraicEst 1 T e Δw t := by
  rfl

/-- Kernel integral representation of `heolAlgebraicEst` along a unit-gain second-order
homeostat on `(t - T, t)`. -/
theorem heolAlgebraicEst_eq_kernel_integral
    {F Δw e de : ℝ → ℝ} {T t : ℝ} (hT : 0 < T)
    (he_cont : ContinuousOn e (Set.Icc (t - T) t))
    (hde_cont : ContinuousOn de (Set.Icc (t - T) t))
    (he_sol : Dynamics.IsSecondOrderUltraLocalOn F 1 Δw e de (Set.Ioo (t - T) t))
    (hF_int : IntervalIntegrable F MeasureTheory.volume (t - T) t)
    (hΔw_int : IntervalIntegrable Δw MeasureTheory.volume (t - T) t) :
    heolAlgebraicEst T e Δw t =
      ∫ σ in (0 : ℝ)..T, Dynamics.secondOrderAlgebraicKernel T σ * F (σ + t - T) := by
  rw [heolAlgebraicEst_apply]
  exact Dynamics.secondOrderAlgebraicEst_eq_kernel_integral
    hT he_cont hde_cont he_sol hF_int hΔw_int

/-- Exact recovery of a constant homeostat remainder `Φ` by `heolAlgebraicEst` over `[t - T, t]`.
-/
theorem heolAlgebraicEst_eq_const
    {Δw e de : ℝ → ℝ} {Φ T t : ℝ} (hT : 0 < T)
    (he_cont : ContinuousOn e (Set.Icc (t - T) t))
    (hde_cont : ContinuousOn de (Set.Icc (t - T) t))
    (he_sol :
      Dynamics.IsSecondOrderUltraLocalOn (fun _ ↦ Φ) 1 Δw e de (Set.Ioo (t - T) t))
    (hΔw_int : IntervalIntegrable Δw MeasureTheory.volume (t - T) t) :
    heolAlgebraicEst T e Δw t = Φ := by
  rw [heolAlgebraicEst_apply]
  exact Dynamics.secondOrderAlgebraicEst_eq_const hT he_cont hde_cont he_sol hΔw_int

/-- Uniform estimation error bound `|heolAlgebraicEst T e Δw t - Φ| ≤ M` whenever
`|F s - Φ| ≤ M` on `[t - T, t]`. -/
theorem abs_heolAlgebraicEst_sub_le
    {F Δw e de : ℝ → ℝ} {Φ T t M : ℝ} (hT : 0 < T)
    (he_cont : ContinuousOn e (Set.Icc (t - T) t))
    (hde_cont : ContinuousOn de (Set.Icc (t - T) t))
    (he_sol : Dynamics.IsSecondOrderUltraLocalOn F 1 Δw e de (Set.Ioo (t - T) t))
    (hF_int : IntervalIntegrable F MeasureTheory.volume (t - T) t)
    (hΔw_int : IntervalIntegrable Δw MeasureTheory.volume (t - T) t)
    (hM : ∀ s ∈ Set.Icc (t - T) t, |F s - Φ| ≤ M) :
    |heolAlgebraicEst T e Δw t - Φ| ≤ M := by
  rw [heolAlgebraicEst_apply]
  exact Dynamics.abs_secondOrderAlgebraicEst_sub_le
    hT he_cont hde_cont he_sol hF_int hΔw_int hM

/-! ### 4. Intelligent PD Regulators, Hurwitz Stabilization & Riachy's Trick -/

/-- Proportional and derivative tuning gains `(K_p, K_d)` shared by both longitudinal and
transverse iPD channels. -/
@[ext]
structure IPDGains where
  /-- Proportional gain `K_p`. -/
  kp : ℝ
  /-- Derivative gain `K_d`. -/
  kd : ℝ

/-- Hurwitz stability condition for the iPD characteristic polynomial `s^2 + K_d s + K_p`. -/
def IPDGains.IsHurwitz (g : IPDGains) : Prop :=
  Dynamics.IsQuadraticHurwitz g.kd g.kp

/-- Definitional equality for `IPDGains.IsHurwitz`. -/
theorem IPDGains.isHurwitz_def :
    IPDGains.IsHurwitz = fun g ↦ Dynamics.IsQuadraticHurwitz g.kd g.kp := by
  rfl

/-- Exact Routh–Hurwitz characterization: `g.IsHurwitz ↔ 0 < g.K_d ∧ 0 < g.K_p`. -/
@[simp]
theorem IPDGains.isHurwitz_iff_pos (g : IPDGains) :
    g.IsHurwitz ↔ 0 < g.kd ∧ 0 < g.kp := by
  rw [IPDGains.IsHurwitz]
  exact Dynamics.isQuadraticHurwitz_iff_pos (K_d := g.kd) (K_p := g.kp)

/-- Scalar iPD error feedback increment `\Delta w(t) = -(K_p e(t) + K_d de(t) + \widehat{F}(t))`
for the unit-gain homeostat. -/
noncomputable def ipdFeedbackTerm
    (g : IPDGains) (Fhat e de : ℝ → ℝ) (t : ℝ) : ℝ :=
  Dynamics.ipdErrorControl 1 g.kp g.kd Fhat e de t

/-- Definitional equality for `ipdFeedbackTerm`. -/
theorem ipdFeedbackTerm_def :
    ipdFeedbackTerm = fun g Fhat e de t ↦ Dynamics.ipdErrorControl 1 g.kp g.kd Fhat e de t := by
  rfl

/-- Pointwise evaluation of `ipdFeedbackTerm`. -/
@[simp]
theorem ipdFeedbackTerm_apply (g : IPDGains) (Fhat e de : ℝ → ℝ) (t : ℝ) :
    ipdFeedbackTerm g Fhat e de t = -(g.kp * e t + g.kd * de t + Fhat t) := by
  rw [ipdFeedbackTerm, Dynamics.ipdErrorControl_apply]
  exact div_one (-(g.kp * e t + g.kd * de t + Fhat t))

/-- Composite HEOL virtual Brunovský control combining nominal feedforward acceleration with
the iPD feedback compensation terms (with corrected `+ \widehat{F}_\zeta` sign). -/
noncomputable def heolBrunovskyControl
    (g : IPDGains) (z_ref : PlanarFlatTrajectory)
    (e_x de_x e_y de_y Fhat_x Fhat_y : ℝ → ℝ) : BrunovskyControl where
  wx := fun t ↦ z_ref.ddx t + g.kd * de_x t + g.kp * e_x t + Fhat_x t
  wy := fun t ↦ z_ref.ddy t + g.kd * de_y t + g.kp * e_y t + Fhat_y t

/-- Definitional equality for `heolBrunovskyControl`. -/
theorem heolBrunovskyControl_def :
    heolBrunovskyControl = fun g z_ref e_x de_x e_y de_y Fhat_x Fhat_y ↦
      { wx := fun t ↦ z_ref.ddx t + g.kd * de_x t + g.kp * e_x t + Fhat_x t
        wy := fun t ↦ z_ref.ddy t + g.kd * de_y t + g.kp * e_y t + Fhat_y t } := by
  rfl

/-- Longitudinal virtual acceleration `w_x` of `heolBrunovskyControl`. -/
@[simp]
theorem heolBrunovskyControl_w_x
    (g : IPDGains) (z_ref : PlanarFlatTrajectory)
    (e_x de_x e_y de_y Fhat_x Fhat_y : ℝ → ℝ) (t : ℝ) :
    (heolBrunovskyControl g z_ref e_x de_x e_y de_y Fhat_x Fhat_y).wx t =
      z_ref.ddx t + g.kd * de_x t + g.kp * e_x t + Fhat_x t := by rfl

/-- Transverse virtual acceleration `w_y` of `heolBrunovskyControl`. -/
@[simp]
theorem heolBrunovskyControl_w_y
    (g : IPDGains) (z_ref : PlanarFlatTrajectory)
    (e_x de_x e_y de_y Fhat_x Fhat_y : ℝ → ℝ) (t : ℝ) :
    (heolBrunovskyControl g z_ref e_x de_x e_y de_y Fhat_x Fhat_y).wy t =
      z_ref.ddy t + g.kd * de_y t + g.kp * e_y t + Fhat_y t := by rfl

/-- Exact decomposition `w = w^* - \Delta w` equating `heolBrunovskyControl` with the difference
between `nominalControl z_ref` and `ipdFeedbackTerm`. -/
theorem heolBrunovskyControl_eq_nominal_sub_ipd
    (g : IPDGains) (z_ref : PlanarFlatTrajectory)
    (e_x de_x e_y de_y Fhat_x Fhat_y : ℝ → ℝ) (t : ℝ) :
    (heolBrunovskyControl g z_ref e_x de_x e_y de_y Fhat_x Fhat_y).wx t =
      (nominalControl z_ref).wx t - ipdFeedbackTerm g Fhat_x e_x de_x t ∧
    (heolBrunovskyControl g z_ref e_x de_x e_y de_y Fhat_x Fhat_y).wy t =
      (nominalControl z_ref).wy t - ipdFeedbackTerm g Fhat_y e_y de_y t := by
  obtain ⟨Kp, Kd⟩ := g
  simp only [heolBrunovskyControl_w_x, heolBrunovskyControl_w_y, nominalControl_w_x,
    nominalControl_w_y, ipdFeedbackTerm_apply]
  constructor <;> ring

/-- Closed-loop exponential stabilization of both planar HEOL error channels: for Hurwitz gains
`g.IsHurwitz` along decoupled homeostats with exact remainder cancellation `Fhat_x = F_x` and
`Fhat_y = F_y`, both `(e_x, de_x)` and `(e_y, de_y)` satisfy explicit Lyapunov exponential decay
bounds and converge to `0` as `t → ∞`. -/
theorem heol_closedLoop_exponential_convergence
    {g : IPDGains} (hg : g.IsHurwitz)
    {e_x de_x e_y de_y F_x F_y Fhat_x Fhat_y Δw_x Δw_y : ℝ → ℝ}
    (he_x : ∀ t : ℝ, HasDerivAt e_x (de_x t) t)
    (hde_x : ∀ t : ℝ, HasDerivAt de_x (F_x t + Δw_x t) t)
    (he_y : ∀ t : ℝ, HasDerivAt e_y (de_y t) t)
    (hde_y : ∀ t : ℝ, HasDerivAt de_y (F_y t + Δw_y t) t)
    (hΔw_x : ∀ t : ℝ, Δw_x t = ipdFeedbackTerm g Fhat_x e_x de_x t)
    (hΔw_y : ∀ t : ℝ, Δw_y t = ipdFeedbackTerm g Fhat_y e_y de_y t)
    (hF_x : Fhat_x = F_x) (hF_y : Fhat_y = F_y) :
    (∀ t₀ t : ℝ, t₀ ≤ t →
      Dynamics.ipdLyapunovEnergy g.kd g.kp (e_x t) (de_x t) ≤
        Dynamics.ipdLyapunovEnergy g.kd g.kp (e_x t₀) (de_x t₀) *
          Real.exp (-(4 * g.kd * g.kp / (8 * g.kp + 3 * g.kd ^ 2)) * (t - t₀))) ∧
    (∀ t₀ t : ℝ, t₀ ≤ t →
      Dynamics.ipdLyapunovEnergy g.kd g.kp (e_y t) (de_y t) ≤
        Dynamics.ipdLyapunovEnergy g.kd g.kp (e_y t₀) (de_y t₀) *
          Real.exp (-(4 * g.kd * g.kp / (8 * g.kp + 3 * g.kd ^ 2)) * (t - t₀))) ∧
    (Filter.Tendsto e_x Filter.atTop (𝓝 0) ∧ Filter.Tendsto de_x Filter.atTop (𝓝 0)) ∧
    (Filter.Tendsto e_y Filter.atTop (𝓝 0) ∧ Filter.Tendsto de_y Filter.atTop (𝓝 0)) := by
  obtain ⟨hKd, hKp⟩ := (IPDGains.isHurwitz_iff_pos g).mp hg
  have hcl_x : ∀ t : ℝ, HasDerivAt de_x (-g.kd * de_x t - g.kp * e_x t) t := fun t ↦ by
    have hraw : HasDerivAt de_x
        (F_x t + 1 * Dynamics.ipdErrorControl 1 g.kp g.kd Fhat_x e_x de_x t) t := by
      refine (hde_x t).congr_deriv ?_
      rw [hΔw_x t, one_mul, ipdFeedbackTerm_def]
    have hcl := Dynamics.hasDerivAt_ipd_error_closedLoop one_ne_zero hraw
    rw [hF_x, sub_self, add_zero] at hcl
    exact hcl
  have hcl_y : ∀ t : ℝ, HasDerivAt de_y (-g.kd * de_y t - g.kp * e_y t) t := fun t ↦ by
    have hraw : HasDerivAt de_y
        (F_y t + 1 * Dynamics.ipdErrorControl 1 g.kp g.kd Fhat_y e_y de_y t) t := by
      refine (hde_y t).congr_deriv ?_
      rw [hΔw_y t, one_mul, ipdFeedbackTerm_def]
    have hcl := Dynamics.hasDerivAt_ipd_error_closedLoop one_ne_zero hraw
    rw [hF_y, sub_self, add_zero] at hcl
    exact hcl
  refine ⟨fun t₀ t ht ↦ Dynamics.ipdLyapunovEnergy_le_exp hKd hKp he_x hcl_x ht,
    fun t₀ t ht ↦ Dynamics.ipdLyapunovEnergy_le_exp hKd hKp he_y hcl_y ht,
    Dynamics.tendsto_zero_of_secondOrder_ipd hKd hKp he_x hcl_x,
    Dynamics.tendsto_zero_of_secondOrder_ipd hKd hKp he_y hcl_y⟩

/-- Riachy's derivative-free integral auxiliary output `Y(t) = e(t) + K_d ∫_c^t e(σ) dσ`
for eliminating explicit error differentiation from the iPD controller. -/
noncomputable def riachySignal (g : IPDGains) (c : ℝ) (e : ℝ → ℝ) (t : ℝ) : ℝ :=
  Dynamics.riachyAuxOutput g.kd c e t

/-- Definitional equality for `riachySignal`. -/
theorem riachySignal_def :
    riachySignal = fun g c e t ↦ Dynamics.riachyAuxOutput g.kd c e t := by
  rfl

/-- Pointwise evaluation of `riachySignal`. -/
@[simp]
theorem riachySignal_apply (g : IPDGains) (c : ℝ) (e : ℝ → ℝ) (t : ℝ) :
    riachySignal g c e t = Dynamics.riachyAuxOutput g.kd c e t := by rfl

/-- Riachy's derivative-free homeostat reduction: along any continuous error trajectory `e`
solving the second-order homeostat `\ddot{e} = F + \Delta w`, the auxiliary integral signal
`Y = riachySignal g c e` solves the second-order homeostat with effective remainder
`\mathcal{F}(s) = F(s) + K_d de(s)` and derivative `de + K_d e`, and the derivative-free
control law `-( \mathcal{F}(t) + K_p e(t) )` coincides identically with `ipdFeedbackTerm`. -/
theorem riachy_homeostat_reduction
    (g : IPDGains) (c : ℝ) {F Δw e de : ℝ → ℝ}
    (he_cont : Continuous e)
    (he_deriv : ∀ s : ℝ, HasDerivAt e (de s) s)
    (hde_deriv : ∀ s : ℝ, HasDerivAt de (F s + Δw s) s) :
    Dynamics.IsSecondOrderUltraLocal (fun s ↦ F s + g.kd * de s) 1 Δw
      (riachySignal g c e) (fun s ↦ de s + g.kd * e s) ∧
    (∀ t : ℝ, -(F t + g.kd * de t + g.kp * e t) = ipdFeedbackTerm g F e de t) := by
  have hY_fun : riachySignal g c e = Dynamics.riachyAuxOutput g.kd c e :=
    funext (riachySignal_apply g c e)
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [Dynamics.isSecondOrderUltraLocal_iff]
    intro s
    have hY1 : HasDerivAt (riachySignal g c e) (de s + g.kd * e s) s := by
      rw [hY_fun]
      exact Dynamics.hasDerivAt_riachyAuxOutput he_cont (he_deriv s)
    have hde1 : HasDerivAt de (F s + 1 * Δw s) s := by
      simpa only [one_mul] using hde_deriv s
    have hY2 : HasDerivAt (fun r ↦ de r + g.kd * e r) ((F s + g.kd * de s) + 1 * Δw s) s :=
      Dynamics.hasDerivAt_deriv_riachyAuxOutput he_deriv hde1
    exact ⟨hY1, hY2⟩
  · rw [ipdFeedbackTerm_apply]
    ring

/-! ### 5. Cascade HEOL Thruster Guidance -/

/-- Guidance commands `(ψ_ref, F_u_ref)` generated by the outer HEOL loop for the inner
heading autopilot and main surge thruster. -/
@[ext]
structure HEOLGuidanceOutput where
  /-- Reference heading angle `ψ^*(t)` sent to the heading autopilot. -/
  ψRef : ℝ → ℝ
  /-- Feedforward-linearized normalized surge force command `F_u^*(t)`. -/
  fuRef : ℝ → ℝ

/-- Principal-branch `Real.arctan` cascade HEOL thruster guidance with the swapped reference
derivatives corrected (`\dot{y}^*` in numerator, `\dot{x}^*` in denominator). -/
noncomputable def heolGuidanceArctan
    (β : ℝ) (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) : HEOLGuidanceOutput where
  ψRef := fun t ↦ Real.arctan ((w.wy t + β * z_ref.dy t) / (w.wx t + β * z_ref.dx t))
  fuRef := fun t ↦
    (w.wx t + β * z_ref.dx t) *
        Real.cos (Real.arctan ((w.wy t + β * z_ref.dy t) / (w.wx t + β * z_ref.dx t))) +
      (w.wy t + β * z_ref.dy t) *
        Real.sin (Real.arctan ((w.wy t + β * z_ref.dy t) / (w.wx t + β * z_ref.dx t)))

/-- Definitional equality for `heolGuidanceArctan`. -/
theorem heolGuidanceArctan_def :
    heolGuidanceArctan = fun β z_ref w ↦
      { ψRef := fun t ↦ Real.arctan ((w.wy t + β * z_ref.dy t) / (w.wx t + β * z_ref.dx t))
        fuRef := fun t ↦
          (w.wx t + β * z_ref.dx t) *
              Real.cos (Real.arctan ((w.wy t + β * z_ref.dy t) / (w.wx t + β * z_ref.dx t))) +
            (w.wy t + β * z_ref.dy t) *
              Real.sin
                (Real.arctan ((w.wy t + β * z_ref.dy t) / (w.wx t + β * z_ref.dx t))) } := by
  rfl

/-- Reference heading `ψ_ref` of `heolGuidanceArctan`. -/
@[simp]
theorem heolGuidanceArctan_ψ_ref
    (β : ℝ) (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) (t : ℝ) :
    (heolGuidanceArctan β z_ref w).ψRef t =
      Real.arctan ((w.wy t + β * z_ref.dy t) / (w.wx t + β * z_ref.dx t)) := by rfl

/-- Surge thrust command `F_u_ref` of `heolGuidanceArctan`. -/
@[simp]
theorem heolGuidanceArctan_F_u_ref
    (β : ℝ) (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) (t : ℝ) :
    (heolGuidanceArctan β z_ref w).fuRef t =
      (w.wx t + β * z_ref.dx t) *
          Real.cos (Real.arctan ((w.wy t + β * z_ref.dy t) / (w.wx t + β * z_ref.dx t))) +
        (w.wy t + β * z_ref.dy t) *
          Real.sin
            (Real.arctan ((w.wy t + β * z_ref.dy t) / (w.wx t + β * z_ref.dx t))) := by rfl

/-- Expresses `(heolGuidanceArctan β z_ref w).F_u_ref` in terms of `ψ_ref`. -/
theorem heolGuidanceArctan_F_u_ref_eq
    (β : ℝ) (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) (t : ℝ) :
    (heolGuidanceArctan β z_ref w).fuRef t =
      (w.wx t + β * z_ref.dx t) * Real.cos ((heolGuidanceArctan β z_ref w).ψRef t) +
        (w.wy t + β * z_ref.dy t) * Real.sin ((heolGuidanceArctan β z_ref w).ψRef t) := by rfl

/-- Singularity-free four-quadrant `Real.arctan2` cascade HEOL thruster guidance. -/
noncomputable def heolGuidanceArctan2
    (β : ℝ) (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) : HEOLGuidanceOutput where
  ψRef := fun t ↦ Real.arctan2 (w.wy t + β * z_ref.dy t) (w.wx t + β * z_ref.dx t)
  fuRef := fun t ↦
    (w.wx t + β * z_ref.dx t) *
        Real.cos (Real.arctan2 (w.wy t + β * z_ref.dy t) (w.wx t + β * z_ref.dx t)) +
      (w.wy t + β * z_ref.dy t) *
        Real.sin (Real.arctan2 (w.wy t + β * z_ref.dy t) (w.wx t + β * z_ref.dx t))

/-- Definitional equality for `heolGuidanceArctan2`. -/
theorem heolGuidanceArctan2_def :
    heolGuidanceArctan2 = fun β z_ref w ↦
      { ψRef := fun t ↦ Real.arctan2 (w.wy t + β * z_ref.dy t) (w.wx t + β * z_ref.dx t)
        fuRef := fun t ↦
          (w.wx t + β * z_ref.dx t) *
              Real.cos (Real.arctan2 (w.wy t + β * z_ref.dy t) (w.wx t + β * z_ref.dx t)) +
            (w.wy t + β * z_ref.dy t) *
              Real.sin
                (Real.arctan2 (w.wy t + β * z_ref.dy t) (w.wx t + β * z_ref.dx t)) } := by
  rfl

/-- Reference heading `ψ_ref` of `heolGuidanceArctan2`. -/
@[simp]
theorem heolGuidanceArctan2_ψ_ref
    (β : ℝ) (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) (t : ℝ) :
    (heolGuidanceArctan2 β z_ref w).ψRef t =
      Real.arctan2 (w.wy t + β * z_ref.dy t) (w.wx t + β * z_ref.dx t) := by rfl

/-- Surge thrust command `F_u_ref` of `heolGuidanceArctan2`. -/
@[simp]
theorem heolGuidanceArctan2_F_u_ref
    (β : ℝ) (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) (t : ℝ) :
    (heolGuidanceArctan2 β z_ref w).fuRef t =
      (w.wx t + β * z_ref.dx t) *
          Real.cos (Real.arctan2 (w.wy t + β * z_ref.dy t) (w.wx t + β * z_ref.dx t)) +
        (w.wy t + β * z_ref.dy t) *
          Real.sin
            (Real.arctan2 (w.wy t + β * z_ref.dy t) (w.wx t + β * z_ref.dx t)) := by rfl

/-- Expresses `(heolGuidanceArctan2 β z_ref w).F_u_ref` in terms of `ψ_ref`. -/
theorem heolGuidanceArctan2_F_u_ref_eq
    (β : ℝ) (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) (t : ℝ) :
    (heolGuidanceArctan2 β z_ref w).fuRef t =
      (w.wx t + β * z_ref.dx t) * Real.cos ((heolGuidanceArctan2 β z_ref w).ψRef t) +
        (w.wy t + β * z_ref.dy t) * Real.sin ((heolGuidanceArctan2 β z_ref w).ψRef t) := by rfl

/-- On the open right half-plane `0 < w_x(t) + β \dot{x}^*(t)`, `heolGuidanceArctan2` agrees
with `heolGuidanceArctan` in both heading and surge force. -/
theorem heolGuidanceArctan2_eq_arctan_of_pos
    (β : ℝ) (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) {t : ℝ}
    (hx : 0 < w.wx t + β * z_ref.dx t) :
    (heolGuidanceArctan2 β z_ref w).ψRef t = (heolGuidanceArctan β z_ref w).ψRef t ∧
      (heolGuidanceArctan2 β z_ref w).fuRef t = (heolGuidanceArctan β z_ref w).fuRef t := by
  have hψ :
      Real.arctan2 (w.wy t + β * z_ref.dy t) (w.wx t + β * z_ref.dx t) =
        Real.arctan ((w.wy t + β * z_ref.dy t) / (w.wx t + β * z_ref.dx t)) :=
    Real.arctan2_of_pos hx
  refine ⟨?_, ?_⟩
  · simp only [heolGuidanceArctan2_ψ_ref, heolGuidanceArctan_ψ_ref, hψ]
  · simp only [heolGuidanceArctan2_F_u_ref, heolGuidanceArctan_F_u_ref, hψ]

/-- Unconditional feedforward inversion identity for `heolGuidanceArctan2`: for all `t : ℝ`,
the thrust projections `F_u^* \cos ψ^* - β \dot{x}^*` and `F_u^* \sin ψ^* - β \dot{y}^*`
recover `(w_x(t), w_y(t))` identically without denominator restrictions. -/
theorem heolGuidanceArctan2_exact_feedforward
    (β : ℝ) (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) (t : ℝ) :
    (heolGuidanceArctan2 β z_ref w).fuRef t *
        Real.cos ((heolGuidanceArctan2 β z_ref w).ψRef t) - β * z_ref.dx t = w.wx t ∧
      (heolGuidanceArctan2 β z_ref w).fuRef t *
        Real.sin ((heolGuidanceArctan2 β z_ref w).ψRef t) - β * z_ref.dy t = w.wy t := by
  let btraj : BrunovskyTrajectory :=
    { x := z_ref.x, vx := z_ref.dx, y := z_ref.y, vy := z_ref.dy }
  have hinv := reconstruct_arctan2_right_inv β btraj w t
  simpa only [btraj, reconstructHeadingArctan2_apply, reconstructSurgeForce_apply,
    heolGuidanceArctan2_ψ_ref, heolGuidanceArctan2_F_u_ref] using hinv

/-- Nominal feedforward hovercraft tracking: under zero tracking error and zero remainder
estimate, `heolBrunovskyControl` collapses to `nominalControl z_ref`, `heolGuidanceArctan2`
matches the differential-flatness reconstruction `(flatPsiArctan2, flatSurgeForce)`, and
assuming fast heading tracking (`ψ = ψ_ref`) yields an exact solution of the circular-hull
hovercraft model `IsHovercraftSolution`. -/
theorem heol_nominal_feedforward_tracking
    (p : HovercraftCoefficients) (g : IPDGains)
    (z_ref : PlanarFlatTrajectory) (hz : z_ref.IsC2)
    (r dr : ℝ → ℝ)
    (hψ : ∀ t : ℝ,
      HasDerivAt (flatPsiArctan2 p.β z_ref) (r t) t ∧ HasDerivAt r (dr t) t) :
    let e₀ : ℝ → ℝ := fun _ ↦ 0
    let w := heolBrunovskyControl g z_ref e₀ e₀ e₀ e₀ e₀ e₀
    let guid := heolGuidanceArctan2 p.β z_ref w
    w = nominalControl z_ref ∧
      guid.ψRef = flatPsiArctan2 p.β z_ref ∧
      guid.fuRef = flatSurgeForce p.β z_ref guid.ψRef ∧
      IsHovercraftSolution p
        { x := z_ref.x
          y := z_ref.y
          ψ := guid.ψRef
          u := flatSurgeVel z_ref guid.ψRef
          v := flatSwayVel z_ref guid.ψRef
          r := r }
        { fu := guid.fuRef
          γr := flatYawMoment p.γ r dr } := by
  dsimp only
  have hw :
      heolBrunovskyControl g z_ref (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) = nominalControl z_ref := by
    ext t <;> simp only [heolBrunovskyControl_w_x, heolBrunovskyControl_w_y, nominalControl_w_x,
      nominalControl_w_y] <;> ring
  have hψ_eq :
      (heolGuidanceArctan2 p.β z_ref
        (heolBrunovskyControl g z_ref (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) (fun _ ↦ 0))).ψRef = flatPsiArctan2 p.β z_ref := by
    ext t
    rw [hw]
    simp only [heolGuidanceArctan2_ψ_ref, nominalControl_w_y, nominalControl_w_x,
      flatPsiArctan2_apply]
  have hFu_eq :
      (heolGuidanceArctan2 p.β z_ref
        (heolBrunovskyControl g z_ref (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) (fun _ ↦ 0))).fuRef =
        flatSurgeForce p.β z_ref
          (heolGuidanceArctan2 p.β z_ref
            (heolBrunovskyControl g z_ref (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
              (fun _ ↦ 0) (fun _ ↦ 0))).ψRef := by
    ext t
    rw [hψ_eq, hw]
    simp only [heolGuidanceArctan2_F_u_ref, nominalControl_w_x, nominalControl_w_y,
      flatPsiArctan2_apply, flatSurgeForce_apply]
  refine ⟨hw, hψ_eq, hFu_eq, ?_⟩
  rw [hFu_eq, hψ_eq]
  exact flatness_arctan2_implies_hovercraft p z_ref hz r dr hψ

/-! ### 6. Non-Vacuity Benchmark Witness -/

/-- Non-vacuity witness for the hovercraft straight-line wind-disturbance benchmark:
with `β = 10`, reference `x^*(t) = 2t, y^*(t) = 0`, constant `y`-axis wind `d_y = -50` (giving
homeostat remainder `F = surfaceVesselHomeostat ... = (0, 50)`), Hurwitz gains `K_p = 2, K_d = 3`,
and initial error `e_y(0) = 10`, `btraj` satisfies the wind-perturbed closed-loop Brunovský ODE,
the tracking errors satisfy the decoupled homeostats with the iPD feedback law
`Δw = ipdFeedbackTerm g F e de`, the cascade guidance law `heolGuidanceArctan2 p.β` recovers the
closed-loop virtual control exactly, `heolAlgebraicEst` recovers `(0, 50)` over any positive
window `T > 0`, and the closed-loop tracking errors converge exponentially to `0`. -/
theorem exists_heol_hovercraft_wind_stabilization :
    ∃ (p : HovercraftCoefficients) (g : IPDGains)
      (z_ref : PlanarFlatTrajectory) (btraj : BrunovskyTrajectory)
      (F : HomeostatRemainder) (Δw_x Δw_y : ℝ → ℝ),
      p = hovercraftBenchmarkCoefficients 1 ∧
      g.IsHurwitz ∧
      z_ref.IsC2 ∧
      z_ref.x = (fun t ↦ 2 * t) ∧
      z_ref.y = (fun _ ↦ 0) ∧
      trackingError z_ref.y btraj.y 0 = 10 ∧
      F = surfaceVesselHomeostat p.toSurfaceVesselCoefficients p.β
        (btraj.toPlanarVesselTrajectory (fun _ ↦ 0) (fun _ ↦ 0))
        (fun _ ↦ 0) (fun _ ↦ -50) ∧
      F.fx = (fun _ ↦ 0) ∧
      F.fy = (fun _ ↦ 50) ∧
      (∀ t : ℝ,
        HasDerivAt btraj.x (btraj.vx t) t ∧
        HasDerivAt btraj.vx ((nominalControl z_ref).wx t - Δw_x t) t ∧
        HasDerivAt btraj.y (btraj.vy t) t ∧
        HasDerivAt btraj.vy ((nominalControl z_ref).wy t - Δw_y t + (-50)) t) ∧
      Dynamics.IsSecondOrderUltraLocal F.fx 1 Δw_x
        (trackingError z_ref.x btraj.x) (trackingErrorVel z_ref.dx btraj.vx) ∧
      Dynamics.IsSecondOrderUltraLocal F.fy 1 Δw_y
        (trackingError z_ref.y btraj.y) (trackingErrorVel z_ref.dy btraj.vy) ∧
      (∀ t : ℝ,
        Δw_x t = ipdFeedbackTerm g F.fx
          (trackingError z_ref.x btraj.x) (trackingErrorVel z_ref.dx btraj.vx) t ∧
        Δw_y t = ipdFeedbackTerm g F.fy
          (trackingError z_ref.y btraj.y) (trackingErrorVel z_ref.dy btraj.vy) t) ∧
      (let w_ctrl := heolBrunovskyControl g z_ref
        (trackingError z_ref.x btraj.x) (trackingErrorVel z_ref.dx btraj.vx)
        (trackingError z_ref.y btraj.y) (trackingErrorVel z_ref.dy btraj.vy)
        F.fx F.fy
       let guid := heolGuidanceArctan2 p.β z_ref w_ctrl
       ∀ t : ℝ,
        guid.fuRef t * Real.cos (guid.ψRef t) - p.β * z_ref.dx t =
          (nominalControl z_ref).wx t - Δw_x t ∧
        guid.fuRef t * Real.sin (guid.ψRef t) - p.β * z_ref.dy t =
          (nominalControl z_ref).wy t - Δw_y t) ∧
      (∀ T t : ℝ, 0 < T →
        heolAlgebraicEst T (trackingError z_ref.x btraj.x) Δw_x t = 0 ∧
        heolAlgebraicEst T (trackingError z_ref.y btraj.y) Δw_y t = 50) ∧
      Filter.Tendsto (trackingError z_ref.x btraj.x) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (trackingError z_ref.y btraj.y) Filter.atTop (𝓝 0) := by
  let p := hovercraftBenchmarkCoefficients 1
  let g : IPDGains := { kp := 2, kd := 3 }
  let z_ref : PlanarFlatTrajectory :=
    { x := fun t ↦ 2 * t, dx := fun _ ↦ 2, ddx := fun _ ↦ 0
      y := fun _ ↦ 0, dy := fun _ ↦ 0, ddy := fun _ ↦ 0 }
  let btraj : BrunovskyTrajectory :=
    { x := fun t ↦ 2 * t, vx := fun _ ↦ 2
      y := fun t ↦ -10 * Real.exp (-t), vy := fun t ↦ 10 * Real.exp (-t) }
  let d_x : ℝ → ℝ := fun _ ↦ 0
  let d_y : ℝ → ℝ := fun _ ↦ -50
  let F : HomeostatRemainder :=
    surfaceVesselHomeostat p.toSurfaceVesselCoefficients p.β
      (btraj.toPlanarVesselTrajectory (fun _ ↦ 0) (fun _ ↦ 0)) d_x d_y
  let e_x := trackingError z_ref.x btraj.x
  let de_x := trackingErrorVel z_ref.dx btraj.vx
  let e_y := trackingError z_ref.y btraj.y
  let de_y := trackingErrorVel z_ref.dy btraj.vy
  let Δw_x : ℝ → ℝ := ipdFeedbackTerm g F.fx e_x de_x
  let Δw_y : ℝ → ℝ := ipdFeedbackTerm g F.fy e_y de_y
  have hg : g.IsHurwitz := (IPDGains.isHurwitz_iff_pos g).mpr ⟨by norm_num [g], by norm_num [g]⟩
  have hz : z_ref.IsC2 := by
    rw [PlanarFlatTrajectory.isC2_iff]
    intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [z_ref] using (hasDerivAt_id t).const_mul (2 : ℝ)
    · simpa [z_ref] using hasDerivAt_const t (2 : ℝ)
    · simpa [z_ref] using hasDerivAt_const t (0 : ℝ)
    · simpa [z_ref] using hasDerivAt_const t (0 : ℝ)
  have hF_eq : F = { fx := fun _ ↦ 0, fy := fun _ ↦ 50 } := by
    dsimp only [F]
    rw [hovercraftHomeostat_eq]
    ext t <;> norm_num [d_x, d_y]
  have hFx : F.fx = fun _ ↦ 0 := congrArg HomeostatRemainder.fx hF_eq
  have hFy : F.fy = fun _ ↦ 50 := congrArg HomeostatRemainder.fy hF_eq
  have he_x_eq : e_x = fun _ ↦ 0 := by ext t; simp [e_x, z_ref, btraj]
  have hde_x_eq : de_x = fun _ ↦ 0 := by ext t; simp [de_x, z_ref, btraj]
  have he_y_eq : e_y = fun t ↦ 10 * Real.exp (-t) := by ext t; simp [e_y, z_ref, btraj]
  have hde_y_eq : de_y = fun t ↦ -10 * Real.exp (-t) := by ext t; simp [de_y, z_ref, btraj]
  have he_y0 : trackingError z_ref.y btraj.y 0 = 10 := by
    change e_y 0 = 10
    rw [he_y_eq]
    norm_num
  have hcl_ode : ∀ t : ℝ,
      HasDerivAt btraj.x (btraj.vx t) t ∧
      HasDerivAt btraj.vx ((nominalControl z_ref).wx t - Δw_x t) t ∧
      HasDerivAt btraj.y (btraj.vy t) t ∧
      HasDerivAt btraj.vy ((nominalControl z_ref).wy t - Δw_y t + (-50)) t := by
    intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [btraj] using (hasDerivAt_id t).const_mul (2 : ℝ)
    · have h0 : (nominalControl z_ref).wx t - Δw_x t = 0 := by
        simp [nominalControl, z_ref, Δw_x, g, hFx, he_x_eq, hde_x_eq]
      rw [h0]
      simpa [btraj] using hasDerivAt_const t (2 : ℝ)
    · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using ((hasDerivAt_id t).neg).exp
      simpa [btraj, mul_comm] using (hexp.const_mul (-10 : ℝ)).congr_deriv (by ring)
    · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using ((hasDerivAt_id t).neg).exp
      refine (hexp.const_mul (10 : ℝ)).congr_deriv ?_
      simp [nominalControl, z_ref, Δw_y, g, hFy, he_y_eq, hde_y_eq]
      ring
  have he_x : ∀ t : ℝ, HasDerivAt e_x (de_x t) t := fun t ↦ by
    rw [he_x_eq, hde_x_eq]; exact hasDerivAt_const t 0
  have hde_x : ∀ t : ℝ, HasDerivAt de_x (F.fx t + Δw_x t) t := fun t ↦ by
    have h0 : F.fx t + Δw_x t = 0 := by
      simp [Δw_x, g, hFx, he_x_eq, hde_x_eq]
    rw [h0, hde_x_eq]; exact hasDerivAt_const t 0
  have he_y : ∀ t : ℝ, HasDerivAt e_y (de_y t) t := fun t ↦ by
    rw [he_y_eq, hde_y_eq]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg).exp
    simpa [mul_comm] using (hexp.const_mul (10 : ℝ)).congr_deriv (by ring)
  have hde_y : ∀ t : ℝ, HasDerivAt de_y (F.fy t + Δw_y t) t := fun t ↦ by
    rw [hde_y_eq]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg).exp
    have hd : HasDerivAt (fun s : ℝ ↦ -10 * Real.exp (-s)) (10 * Real.exp (-t)) t :=
      (hexp.const_mul (-10 : ℝ)).congr_deriv (by ring)
    refine hd.congr_deriv ?_
    simp [Δw_y, g, hFy, he_y_eq, hde_y_eq]
    ring
  have hul_x : Dynamics.IsSecondOrderUltraLocal F.fx 1 Δw_x e_x de_x := by
    rw [Dynamics.isSecondOrderUltraLocal_iff]
    intro t
    refine ⟨he_x t, ?_⟩
    simpa only [one_mul] using hde_x t
  have hul_y : Dynamics.IsSecondOrderUltraLocal F.fy 1 Δw_y e_y de_y := by
    rw [Dynamics.isSecondOrderUltraLocal_iff]
    intro t
    refine ⟨he_y t, ?_⟩
    simpa only [one_mul] using hde_y t
  have hguid :
      let w_ctrl := heolBrunovskyControl g z_ref e_x de_x e_y de_y F.fx F.fy
      let guid := heolGuidanceArctan2 p.β z_ref w_ctrl
      ∀ t : ℝ,
        guid.fuRef t * Real.cos (guid.ψRef t) - p.β * z_ref.dx t =
          (nominalControl z_ref).wx t - Δw_x t ∧
        guid.fuRef t * Real.sin (guid.ψRef t) - p.β * z_ref.dy t =
          (nominalControl z_ref).wy t - Δw_y t := by
    intro w_ctrl guid t
    have hff := heolGuidanceArctan2_exact_feedforward p.β z_ref w_ctrl t
    have hsub := heolBrunovskyControl_eq_nominal_sub_ipd g z_ref e_x de_x e_y de_y F.fx F.fy t
    exact ⟨hff.1.trans hsub.1, hff.2.trans hsub.2⟩
  have hconv := heol_closedLoop_exponential_convergence hg he_x hde_x he_y hde_y
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
  refine ⟨p, g, z_ref, btraj, F, Δw_x, Δw_y, rfl, hg, hz, rfl, rfl, he_y0, rfl, hFx, hFy,
    hcl_ode, hul_x, hul_y, fun _ ↦ ⟨rfl, rfl⟩, hguid, ?_, hconv.2.2.1.1, hconv.2.2.2.1⟩
  intro T t hT
  have he_x_cont : Continuous e_x := by rw [he_x_eq]; exact continuous_const
  have hde_x_cont : Continuous de_x := by rw [hde_x_eq]; exact continuous_const
  have hΔw_x_cont : Continuous Δw_x := by
    have hfun : Δw_x = fun _ ↦ 0 := by ext s; simp [Δw_x, g, hFx, he_x_eq, hde_x_eq]
    rw [hfun]; exact continuous_const
  have he_y_cont : Continuous e_y := by
    rw [he_y_eq]; exact continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have hde_y_cont : Continuous de_y := by
    rw [hde_y_eq]; exact continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have hΔw_y_cont : Continuous Δw_y := by
    have hfun : Δw_y = fun s ↦ -(2 * (10 * Real.exp (-s)) + 3 * (-10 * Real.exp (-s)) + 50) := by
      ext s; simp [Δw_y, g, hFy, he_y_eq, hde_y_eq]
    rw [hfun]
    exact ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).const_mul 2 |>.add
      ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).const_mul 3) |>.add
      continuous_const).neg
  refine ⟨?_, ?_⟩
  · refine heolAlgebraicEst_eq_const hT he_x_cont.continuousOn hde_x_cont.continuousOn ?_
      (hΔw_x_cont.intervalIntegrable (t - T) t)
    rw [Dynamics.isSecondOrderUltraLocalOn_iff]
    intro s _
    refine ⟨he_x s, ?_⟩
    have h := hde_x s
    rw [hFx] at h
    simpa only [one_mul] using h
  · refine heolAlgebraicEst_eq_const hT he_y_cont.continuousOn hde_y_cont.continuousOn ?_
      (hΔw_y_cont.intervalIntegrable (t - T) t)
    rw [Dynamics.isSecondOrderUltraLocalOn_iff]
    intro s _
    refine ⟨he_y s, ?_⟩
    have h := hde_y s
    rw [hFy] at h
    simpa only [one_mul] using h

end Papers.arxiv_2505_00168
