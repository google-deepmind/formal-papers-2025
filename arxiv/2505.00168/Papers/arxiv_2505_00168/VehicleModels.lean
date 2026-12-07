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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Surface Vessel and Hovercraft Vehicle Models

This module formalizes the three-degree-of-freedom horizontal-plane maneuvering models for
an underactuated unmanned surface vessel (USV) and its circular-hull hovercraft simplification
from Section 2 (`sec:models`), Section 5, and the Appendix (`sec:coefficients`) of Loïck
Degorre, Emmanuel Delaleau, Cédric Join, and Michel Fliess,
*Guidance and Control of Unmanned Surface Vehicles via HEOL* (`arXiv:2505.00168v1`).

All definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main Definitions & Results

- `HydrodynamicCoefficients`: Physical rigid-body mass, yaw moment of inertia, added masses,
  and linear decoupled hydrodynamic damping coefficients, together with `IsNonDegenerate`
  and `HasCircularHull`.
- `SurfaceVesselCoefficients` & `HydrodynamicCoefficients.toSurfaceVesselCoefficients`:
  Normalized dynamic coefficients `(a, b, c, β_u, β_v, γ)` and normalized thruster inputs
  `normalizedSurgeForce` and `normalizedYawMoment`, with `toSurfaceVesselCoefficients_a_mul_b`
  (`a * b = -1`), `toSurfaceVesselCoefficients_of_circularHull` (`a = 1`, `b = -1`, `c = 0`,
  `β_u = β_v`), and `toSurfaceVesselCoefficients_c_ne_zero_of_a_ne_one` (`a ≠ 1 → c ≠ 0`).
- `HovercraftCoefficients`, `PlanarVesselTrajectory`, `ThrusterControl`: Carriers for the
  circular-hull hovercraft parameters, six-dimensional state trajectory `(x, y, ψ, u, v, r)`,
  and normalized thruster control `(F_u, Γ_r)`.
- `IsSurfaceVesselSolution` & `IsHovercraftSolution`: Differential-equation solution
  predicates, equivalence `isSurfaceVesselSolution_hovercraftCoefficients_iff`, and yaw
  decoupling `hovercraft_yaw_decoupled`.
- `hovercraftBenchmarkCoefficients`, `otterUsvBenchmarkCoefficients`,
  `otterUsvBenchmark_c_ne_zero_of_physical`, `exists_physical_otterUsv_coefficients`,
  `otterUsvBenchmark_ne_hovercraft`, and `exists_nondegenerate_hovercraft_solution`: Benchmark
  configurations and non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2505_00168

/-! ### 1. Physical Hydrodynamic Coefficients & Non-Degeneracy -/

/-- Physical hydrodynamic parameters of a three-degree-of-freedom planar marine vessel
with decoupled linear damping (Appendix `sec:coefficients` of `arXiv:2505.00168v1`). -/
@[ext]
structure HydrodynamicCoefficients where
  /-- Rigid-body mass `m`. -/
  m : ℝ
  /-- Yaw moment of inertia `I_z` about the body vertical axis. -/
  iz : ℝ
  /-- Surge added mass coefficient `X_{\dot{u}}`. -/
  xUdot : ℝ
  /-- Sway added mass coefficient `Y_{\dot{v}}`. -/
  yVdot : ℝ
  /-- Yaw added moment of inertia `N_{\dot{r}}`. -/
  nRdot : ℝ
  /-- Linear surge damping coefficient `d_u`. -/
  du : ℝ
  /-- Linear sway damping coefficient `d_v`. -/
  dv : ℝ
  /-- Linear yaw damping coefficient `d_r`. -/
  dr : ℝ

/-- Non-degeneracy of the effective surge mass `m - X_{\dot{u}}`, effective sway mass
`m - Y_{\dot{v}}`, and effective yaw inertia `I_z - N_{\dot{r}}`. -/
def HydrodynamicCoefficients.IsNonDegenerate (h : HydrodynamicCoefficients) : Prop :=
  h.m - h.xUdot ≠ 0 ∧ h.m - h.yVdot ≠ 0 ∧ h.iz - h.nRdot ≠ 0

/-- Definitional equality for `HydrodynamicCoefficients.IsNonDegenerate`. -/
theorem HydrodynamicCoefficients.isNonDegenerate_def :
    HydrodynamicCoefficients.IsNonDegenerate =
      fun h ↦ h.m - h.xUdot ≠ 0 ∧ h.m - h.yVdot ≠ 0 ∧ h.iz - h.nRdot ≠ 0 := by
  rfl

/-- Characterization of `HydrodynamicCoefficients.IsNonDegenerate`. -/
@[simp]
theorem HydrodynamicCoefficients.isNonDegenerate_iff (h : HydrodynamicCoefficients) :
    h.IsNonDegenerate ↔ h.m - h.xUdot ≠ 0 ∧ h.m - h.yVdot ≠ 0 ∧ h.iz - h.nRdot ≠ 0 := by rfl

/-- Effective surge mass `m - X_{\dot{u}}` is nonzero for non-degenerate coefficients. -/
theorem HydrodynamicCoefficients.IsNonDegenerate.surge_mass_ne_zero
    {h : HydrodynamicCoefficients} (hd : h.IsNonDegenerate) : h.m - h.xUdot ≠ 0 :=
  hd.1

/-- Effective sway mass `m - Y_{\dot{v}}` is nonzero for non-degenerate coefficients. -/
theorem HydrodynamicCoefficients.IsNonDegenerate.sway_mass_ne_zero
    {h : HydrodynamicCoefficients} (hd : h.IsNonDegenerate) : h.m - h.yVdot ≠ 0 :=
  hd.2.1

/-- Effective yaw moment of inertia `I_z - N_{\dot{r}}` is nonzero for non-degenerate
coefficients. -/
theorem HydrodynamicCoefficients.IsNonDegenerate.yaw_inertia_ne_zero
    {h : HydrodynamicCoefficients} (hd : h.IsNonDegenerate) : h.iz - h.nRdot ≠ 0 :=
  hd.2.2

/-- Circular hull shape and homogeneous mass distribution hypothesis (`X_{\dot{u}} = Y_{\dot{v}}`
and `d_u = d_v`) from Section 2 (`sec:models`) and Appendix (`sec:coefficients`). -/
def HydrodynamicCoefficients.HasCircularHull (h : HydrodynamicCoefficients) : Prop :=
  h.xUdot = h.yVdot ∧ h.du = h.dv

/-- Definitional equality for `HydrodynamicCoefficients.HasCircularHull`. -/
theorem HydrodynamicCoefficients.hasCircularHull_def :
    HydrodynamicCoefficients.HasCircularHull =
      fun h ↦ h.xUdot = h.yVdot ∧ h.du = h.dv := by
  rfl

/-- Characterization of `HydrodynamicCoefficients.HasCircularHull`. -/
@[simp]
theorem HydrodynamicCoefficients.hasCircularHull_iff (h : HydrodynamicCoefficients) :
    h.HasCircularHull ↔ h.xUdot = h.yVdot ∧ h.du = h.dv := by rfl

/-! ### 2. Reduced Surface Vessel Coefficients & Thruster Normalization -/

/-- Reduced dimensionless and normalized dynamic coefficients `(a, b, c, β_u, β_v, γ)` of the
surface vessel maneuvering model (Section 2.1 `sect:mod_SV` and Appendix `sec:coefficients`). -/
@[ext]
structure SurfaceVesselCoefficients where
  /-- Surge Coriolis-centripetal mass ratio `a`. -/
  a : ℝ
  /-- Sway Coriolis-centripetal mass ratio `b`. -/
  b : ℝ
  /-- Yaw Coriolis-centripetal Munk moment coefficient `c`. -/
  c : ℝ
  /-- Normalized linear surge damping coefficient `β_u`. -/
  βu : ℝ
  /-- Normalized linear sway damping coefficient `β_v`. -/
  βv : ℝ
  /-- Normalized linear yaw damping coefficient `γ`. -/
  γ : ℝ

/-- Reduction of physical hydrodynamic coefficients to normalized surface vessel coefficients
(Appendix `sec:coefficients` of `arXiv:2505.00168v1`). -/
noncomputable def HydrodynamicCoefficients.toSurfaceVesselCoefficients
    (h : HydrodynamicCoefficients) : SurfaceVesselCoefficients where
  a := (h.m - h.yVdot) / (h.m - h.xUdot)
  b := -1 / ((h.m - h.yVdot) / (h.m - h.xUdot))
  c := (h.xUdot - h.yVdot) / (h.iz - h.nRdot)
  βu := h.du / (h.m - h.xUdot)
  βv := h.dv / (h.m - h.yVdot)
  γ := h.dr / (h.iz - h.nRdot)

/-- Definitional equality for `HydrodynamicCoefficients.toSurfaceVesselCoefficients`. -/
theorem HydrodynamicCoefficients.toSurfaceVesselCoefficients_def :
    HydrodynamicCoefficients.toSurfaceVesselCoefficients = fun h ↦
      { a := (h.m - h.yVdot) / (h.m - h.xUdot)
        b := -1 / ((h.m - h.yVdot) / (h.m - h.xUdot))
        c := (h.xUdot - h.yVdot) / (h.iz - h.nRdot)
        βu := h.du / (h.m - h.xUdot)
        βv := h.dv / (h.m - h.yVdot)
        γ := h.dr / (h.iz - h.nRdot) } := by
  rfl

/-- Projection `a` of `HydrodynamicCoefficients.toSurfaceVesselCoefficients`. -/
@[simp]
theorem HydrodynamicCoefficients.toSurfaceVesselCoefficients_a (h : HydrodynamicCoefficients) :
    h.toSurfaceVesselCoefficients.a = (h.m - h.yVdot) / (h.m - h.xUdot) := by rfl

/-- Projection `b` of `HydrodynamicCoefficients.toSurfaceVesselCoefficients`. -/
@[simp]
theorem HydrodynamicCoefficients.toSurfaceVesselCoefficients_b (h : HydrodynamicCoefficients) :
    h.toSurfaceVesselCoefficients.b = -1 / ((h.m - h.yVdot) / (h.m - h.xUdot)) := by rfl

/-- Projection `c` of `HydrodynamicCoefficients.toSurfaceVesselCoefficients`. -/
@[simp]
theorem HydrodynamicCoefficients.toSurfaceVesselCoefficients_c (h : HydrodynamicCoefficients) :
    h.toSurfaceVesselCoefficients.c = (h.xUdot - h.yVdot) / (h.iz - h.nRdot) := by rfl

/-- Projection `β_u` of `HydrodynamicCoefficients.toSurfaceVesselCoefficients`. -/
@[simp]
theorem HydrodynamicCoefficients.toSurfaceVesselCoefficients_β_u (h : HydrodynamicCoefficients) :
    h.toSurfaceVesselCoefficients.βu = h.du / (h.m - h.xUdot) := by rfl

/-- Projection `β_v` of `HydrodynamicCoefficients.toSurfaceVesselCoefficients`. -/
@[simp]
theorem HydrodynamicCoefficients.toSurfaceVesselCoefficients_β_v (h : HydrodynamicCoefficients) :
    h.toSurfaceVesselCoefficients.βv = h.dv / (h.m - h.yVdot) := by rfl

/-- Projection `γ` of `HydrodynamicCoefficients.toSurfaceVesselCoefficients`. -/
@[simp]
theorem HydrodynamicCoefficients.toSurfaceVesselCoefficients_γ (h : HydrodynamicCoefficients) :
    h.toSurfaceVesselCoefficients.γ = h.dr / (h.iz - h.nRdot) := by rfl

/-- Mass-normalized surge thruster force `F_u = τ_u / (m - X_{\dot{u}})`. -/
noncomputable def normalizedSurgeForce (h : HydrodynamicCoefficients) (τ_u : ℝ) : ℝ :=
  τ_u / (h.m - h.xUdot)

/-- Definitional equality for `normalizedSurgeForce`. -/
theorem normalizedSurgeForce_def :
    normalizedSurgeForce = fun h τ_u ↦ τ_u / (h.m - h.xUdot) := by
  rfl

/-- Evaluation formula for `normalizedSurgeForce`. -/
@[simp]
theorem normalizedSurgeForce_apply (h : HydrodynamicCoefficients) (τ_u : ℝ) :
    normalizedSurgeForce h τ_u = τ_u / (h.m - h.xUdot) := by rfl

/-- Inertia-normalized yaw thruster moment `Γ_r = τ_r / (I_z - N_{\dot{r}})`. -/
noncomputable def normalizedYawMoment (h : HydrodynamicCoefficients) (τ_r : ℝ) : ℝ :=
  τ_r / (h.iz - h.nRdot)

/-- Definitional equality for `normalizedYawMoment`. -/
theorem normalizedYawMoment_def :
    normalizedYawMoment = fun h τ_r ↦ τ_r / (h.iz - h.nRdot) := by
  rfl

/-- Evaluation formula for `normalizedYawMoment`. -/
@[simp]
theorem normalizedYawMoment_apply (h : HydrodynamicCoefficients) (τ_r : ℝ) :
    normalizedYawMoment h τ_r = τ_r / (h.iz - h.nRdot) := by rfl

/-- For non-degenerate physical hydrodynamic coefficients, the reduced surge and sway mass
ratios satisfy `a * b = -1`. -/
theorem toSurfaceVesselCoefficients_a_mul_b
    {h : HydrodynamicCoefficients} (hd : h.IsNonDegenerate) :
    h.toSurfaceVesselCoefficients.a * h.toSurfaceVesselCoefficients.b = -1 := by
  rcases hd with ⟨h₁, h₂, _⟩
  have ha : h.toSurfaceVesselCoefficients.a ≠ 0 := div_ne_zero h₂ h₁
  simp only [HydrodynamicCoefficients.toSurfaceVesselCoefficients_a,
    HydrodynamicCoefficients.toSurfaceVesselCoefficients_b] at ha ⊢
  exact mul_div_cancel₀ (-1 : ℝ) ha

/-- Under the circular hull hypothesis (`X_{\dot{u}} = Y_{\dot{v}}` and `d_u = d_v`) and
non-degeneracy, the reduced surface vessel coefficients simplify to `a = 1`, `b = -1`, `c = 0`,
and `β_u = β_v` (Section 2.2 `sect:mod_hov` of `arXiv:2505.00168v1`). -/
theorem toSurfaceVesselCoefficients_of_circularHull
    {h : HydrodynamicCoefficients} (hd : h.IsNonDegenerate) (hc : h.HasCircularHull) :
    h.toSurfaceVesselCoefficients.a = 1 ∧
      h.toSurfaceVesselCoefficients.b = -1 ∧
      h.toSurfaceVesselCoefficients.c = 0 ∧
      h.toSurfaceVesselCoefficients.βu = h.toSurfaceVesselCoefficients.βv := by
  rcases hd with ⟨_, h₂, _⟩
  rcases hc with ⟨hXY, hd_uv⟩
  simp only [HydrodynamicCoefficients.toSurfaceVesselCoefficients_a,
    HydrodynamicCoefficients.toSurfaceVesselCoefficients_b,
    HydrodynamicCoefficients.toSurfaceVesselCoefficients_c,
    HydrodynamicCoefficients.toSurfaceVesselCoefficients_β_u,
    HydrodynamicCoefficients.toSurfaceVesselCoefficients_β_v,
    hXY, hd_uv, div_self h₂, div_one, sub_self, zero_div, and_self]

/-- Under the Appendix coefficient formulas, any non-degenerate surface vessel with `a ≠ 1`
necessarily has `X_{\dot{u}} ≠ Y_{\dot{v}}` and hence nonzero yaw Munk coupling `c ≠ 0`. -/
theorem toSurfaceVesselCoefficients_c_ne_zero_of_a_ne_one
    {h : HydrodynamicCoefficients} (hd : h.IsNonDegenerate)
    (ha : h.toSurfaceVesselCoefficients.a ≠ 1) :
    h.toSurfaceVesselCoefficients.c ≠ 0 := by
  rcases hd with ⟨h₁, _, h₃⟩
  simp only [HydrodynamicCoefficients.toSurfaceVesselCoefficients_a] at ha
  simp only [HydrodynamicCoefficients.toSurfaceVesselCoefficients_c]
  refine div_ne_zero ?_ h₃
  intro hXY
  apply ha
  rw [div_eq_one_iff_eq h₁]
  linarith

/-! ### 3. Hovercraft Coefficients & Trajectory/Control Carriers -/

/-- Reduced dynamic coefficients `(β, γ)` of the circular-hull hovercraft model
(Section 2.2 `sect:mod_hov` of `arXiv:2505.00168v1`). -/
@[ext]
structure HovercraftCoefficients where
  /-- Common normalized linear surge and sway damping coefficient `β`. -/
  β : ℝ
  /-- Normalized linear yaw damping coefficient `γ`. -/
  γ : ℝ

/-- Embedding of hovercraft coefficients `(β, γ)` into surface vessel coefficients
`(1, -1, 0, β, β, γ)`. -/
def HovercraftCoefficients.toSurfaceVesselCoefficients
    (p : HovercraftCoefficients) : SurfaceVesselCoefficients where
  a := 1
  b := -1
  c := 0
  βu := p.β
  βv := p.β
  γ := p.γ

/-- Definitional equality for `HovercraftCoefficients.toSurfaceVesselCoefficients`. -/
theorem HovercraftCoefficients.toSurfaceVesselCoefficients_def :
    HovercraftCoefficients.toSurfaceVesselCoefficients = fun p ↦
      { a := 1, b := -1, c := 0, βu := p.β, βv := p.β, γ := p.γ } := by
  rfl

/-- Projection `a` of `HovercraftCoefficients.toSurfaceVesselCoefficients`. -/
@[simp]
theorem HovercraftCoefficients.toSurfaceVesselCoefficients_a (p : HovercraftCoefficients) :
    p.toSurfaceVesselCoefficients.a = 1 := by
  rfl

/-- Projection `b` of `HovercraftCoefficients.toSurfaceVesselCoefficients`. -/
@[simp]
theorem HovercraftCoefficients.toSurfaceVesselCoefficients_b (p : HovercraftCoefficients) :
    p.toSurfaceVesselCoefficients.b = -1 := by
  rfl

/-- Projection `c` of `HovercraftCoefficients.toSurfaceVesselCoefficients`. -/
@[simp]
theorem HovercraftCoefficients.toSurfaceVesselCoefficients_c (p : HovercraftCoefficients) :
    p.toSurfaceVesselCoefficients.c = 0 := by
  rfl

/-- Projection `β_u` of `HovercraftCoefficients.toSurfaceVesselCoefficients`. -/
@[simp]
theorem HovercraftCoefficients.toSurfaceVesselCoefficients_β_u (p : HovercraftCoefficients) :
    p.toSurfaceVesselCoefficients.βu = p.β := by
  rfl

/-- Projection `β_v` of `HovercraftCoefficients.toSurfaceVesselCoefficients`. -/
@[simp]
theorem HovercraftCoefficients.toSurfaceVesselCoefficients_β_v (p : HovercraftCoefficients) :
    p.toSurfaceVesselCoefficients.βv = p.β := by
  rfl

/-- Projection `γ` of `HovercraftCoefficients.toSurfaceVesselCoefficients`. -/
@[simp]
theorem HovercraftCoefficients.toSurfaceVesselCoefficients_γ (p : HovercraftCoefficients) :
    p.toSurfaceVesselCoefficients.γ = p.γ := by
  rfl

/-- Time-parameterized horizontal-plane trajectory of a surface vehicle with inertial
position `(x, y)`, heading angle `ψ`, body-fixed surge and sway velocities `(u, v)`, and
yaw rate `r` (Section 2.1 `sect:mod_SV` of `arXiv:2505.00168v1`). -/
@[ext]
structure PlanarVesselTrajectory where
  /-- Inertial longitudinal coordinate `x(t)`. -/
  x : ℝ → ℝ
  /-- Inertial transverse coordinate `y(t)`. -/
  y : ℝ → ℝ
  /-- Heading angle `ψ(t)` of the body-fixed frame relative to the inertial frame. -/
  ψ : ℝ → ℝ
  /-- Body-fixed surge velocity `u(t)`. -/
  u : ℝ → ℝ
  /-- Body-fixed sway velocity `v(t)`. -/
  v : ℝ → ℝ
  /-- Angular yaw rate `r(t) = \dot{ψ}(t)`. -/
  r : ℝ → ℝ

/-- Time-parameterized normalized thruster control inputs `(F_u, Γ_r)` consisting of the
mass-normalized surge force `F_u` and inertia-normalized yaw moment `Γ_r`. -/
@[ext]
structure ThrusterControl where
  /-- Mass-normalized surge propulsion force `F_u(t)`. -/
  fu : ℝ → ℝ
  /-- Inertia-normalized yaw rotating moment `Γ_r(t)`. -/
  γr : ℝ → ℝ

/-! ### 4. Surface Vessel & Hovercraft Differential Equations -/

/-- Solution predicate for the underactuated planar surface vessel equations (`eq:mod_SV`
in Section 2.1 of `arXiv:2505.00168v1`):
- `\dot{x} = u \cos ψ - v \sin ψ`,
- `\dot{y} = u \sin ψ + v \cos ψ`,
- `\dot{ψ} = r`,
- `\dot{u} = F_u + a v r - β_u u`,
- `\dot{v} = b u r - β_v v`,
- `\dot{r} = Γ_r + c u v - γ r`. -/
def IsSurfaceVesselSolution (p : SurfaceVesselCoefficients)
    (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl) : Prop :=
  ∀ t : ℝ,
    HasDerivAt traj.x (traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)) t ∧
    HasDerivAt traj.y (traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)) t ∧
    HasDerivAt traj.ψ (traj.r t) t ∧
    HasDerivAt traj.u (ctrl.fu t + p.a * traj.v t * traj.r t - p.βu * traj.u t) t ∧
    HasDerivAt traj.v (p.b * traj.u t * traj.r t - p.βv * traj.v t) t ∧
    HasDerivAt traj.r (ctrl.γr t + p.c * traj.u t * traj.v t - p.γ * traj.r t) t

/-- Definitional equality for `IsSurfaceVesselSolution`. -/
theorem isSurfaceVesselSolution_def :
    IsSurfaceVesselSolution = fun p traj ctrl ↦
      ∀ t : ℝ,
        HasDerivAt traj.x (traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)) t ∧
        HasDerivAt traj.y (traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)) t ∧
        HasDerivAt traj.ψ (traj.r t) t ∧
        HasDerivAt traj.u (ctrl.fu t + p.a * traj.v t * traj.r t - p.βu * traj.u t) t ∧
        HasDerivAt traj.v (p.b * traj.u t * traj.r t - p.βv * traj.v t) t ∧
        HasDerivAt traj.r (ctrl.γr t + p.c * traj.u t * traj.v t - p.γ * traj.r t) t := by
  rfl

/-- Characterization of `IsSurfaceVesselSolution`. -/
@[simp]
theorem isSurfaceVesselSolution_iff (p : SurfaceVesselCoefficients)
    (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl) :
    IsSurfaceVesselSolution p traj ctrl ↔
      ∀ t : ℝ,
        HasDerivAt traj.x (traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)) t ∧
        HasDerivAt traj.y (traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)) t ∧
        HasDerivAt traj.ψ (traj.r t) t ∧
        HasDerivAt traj.u (ctrl.fu t + p.a * traj.v t * traj.r t - p.βu * traj.u t) t ∧
        HasDerivAt traj.v (p.b * traj.u t * traj.r t - p.βv * traj.v t) t ∧
        HasDerivAt traj.r (ctrl.γr t + p.c * traj.u t * traj.v t - p.γ * traj.r t) t := by
  rfl

/-- Kinematic `x`-derivative along a surface vessel solution. -/
theorem IsSurfaceVesselSolution.hasDerivAt_x {p : SurfaceVesselCoefficients}
    {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (h : IsSurfaceVesselSolution p traj ctrl) (t : ℝ) :
    HasDerivAt traj.x (traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)) t :=
  (h t).1

/-- Kinematic `y`-derivative along a surface vessel solution. -/
theorem IsSurfaceVesselSolution.hasDerivAt_y {p : SurfaceVesselCoefficients}
    {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (h : IsSurfaceVesselSolution p traj ctrl) (t : ℝ) :
    HasDerivAt traj.y (traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)) t :=
  (h t).2.1

/-- Kinematic heading derivative `\dot{ψ} = r` along a surface vessel solution. -/
theorem IsSurfaceVesselSolution.hasDerivAt_ψ {p : SurfaceVesselCoefficients}
    {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (h : IsSurfaceVesselSolution p traj ctrl) (t : ℝ) :
    HasDerivAt traj.ψ (traj.r t) t :=
  (h t).2.2.1

/-- Dynamic surge velocity derivative along a surface vessel solution. -/
theorem IsSurfaceVesselSolution.hasDerivAt_u {p : SurfaceVesselCoefficients}
    {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (h : IsSurfaceVesselSolution p traj ctrl) (t : ℝ) :
    HasDerivAt traj.u (ctrl.fu t + p.a * traj.v t * traj.r t - p.βu * traj.u t) t :=
  (h t).2.2.2.1

/-- Dynamic sway velocity derivative along a surface vessel solution. -/
theorem IsSurfaceVesselSolution.hasDerivAt_v {p : SurfaceVesselCoefficients}
    {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (h : IsSurfaceVesselSolution p traj ctrl) (t : ℝ) :
    HasDerivAt traj.v (p.b * traj.u t * traj.r t - p.βv * traj.v t) t :=
  (h t).2.2.2.2.1

/-- Dynamic yaw rate derivative along a surface vessel solution. -/
theorem IsSurfaceVesselSolution.hasDerivAt_r {p : SurfaceVesselCoefficients}
    {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (h : IsSurfaceVesselSolution p traj ctrl) (t : ℝ) :
    HasDerivAt traj.r (ctrl.γr t + p.c * traj.u t * traj.v t - p.γ * traj.r t) t :=
  (h t).2.2.2.2.2

/-- Solution predicate for the circular-hull hovercraft differential equations (`eq:mod_hov`
in Section 2.2 of `arXiv:2505.00168v1`):
- `\dot{x} = u \cos ψ - v \sin ψ`,
- `\dot{y} = u \sin ψ + v \cos ψ`,
- `\dot{ψ} = r`,
- `\dot{u} = F_u + v r - β u`,
- `\dot{v} = -u r - β v`,
- `\dot{r} = Γ_r - γ r`. -/
def IsHovercraftSolution (p : HovercraftCoefficients)
    (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl) : Prop :=
  ∀ t : ℝ,
    HasDerivAt traj.x (traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)) t ∧
    HasDerivAt traj.y (traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)) t ∧
    HasDerivAt traj.ψ (traj.r t) t ∧
    HasDerivAt traj.u (ctrl.fu t + traj.v t * traj.r t - p.β * traj.u t) t ∧
    HasDerivAt traj.v (-traj.u t * traj.r t - p.β * traj.v t) t ∧
    HasDerivAt traj.r (ctrl.γr t - p.γ * traj.r t) t

/-- Definitional equality for `IsHovercraftSolution`. -/
theorem isHovercraftSolution_def :
    IsHovercraftSolution = fun p traj ctrl ↦
      ∀ t : ℝ,
        HasDerivAt traj.x (traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)) t ∧
        HasDerivAt traj.y (traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)) t ∧
        HasDerivAt traj.ψ (traj.r t) t ∧
        HasDerivAt traj.u (ctrl.fu t + traj.v t * traj.r t - p.β * traj.u t) t ∧
        HasDerivAt traj.v (-traj.u t * traj.r t - p.β * traj.v t) t ∧
        HasDerivAt traj.r (ctrl.γr t - p.γ * traj.r t) t := by
  rfl

/-- Characterization of `IsHovercraftSolution`. -/
@[simp]
theorem isHovercraftSolution_iff (p : HovercraftCoefficients)
    (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl) :
    IsHovercraftSolution p traj ctrl ↔
      ∀ t : ℝ,
        HasDerivAt traj.x (traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)) t ∧
        HasDerivAt traj.y (traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)) t ∧
        HasDerivAt traj.ψ (traj.r t) t ∧
        HasDerivAt traj.u (ctrl.fu t + traj.v t * traj.r t - p.β * traj.u t) t ∧
        HasDerivAt traj.v (-traj.u t * traj.r t - p.β * traj.v t) t ∧
        HasDerivAt traj.r (ctrl.γr t - p.γ * traj.r t) t := by
  rfl

/-- Kinematic `x`-derivative along a hovercraft solution. -/
theorem IsHovercraftSolution.hasDerivAt_x {p : HovercraftCoefficients}
    {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (h : IsHovercraftSolution p traj ctrl) (t : ℝ) :
    HasDerivAt traj.x (traj.u t * Real.cos (traj.ψ t) - traj.v t * Real.sin (traj.ψ t)) t :=
  (h t).1

/-- Kinematic `y`-derivative along a hovercraft solution. -/
theorem IsHovercraftSolution.hasDerivAt_y {p : HovercraftCoefficients}
    {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (h : IsHovercraftSolution p traj ctrl) (t : ℝ) :
    HasDerivAt traj.y (traj.u t * Real.sin (traj.ψ t) + traj.v t * Real.cos (traj.ψ t)) t :=
  (h t).2.1

/-- Kinematic heading derivative `\dot{ψ} = r` along a hovercraft solution. -/
theorem IsHovercraftSolution.hasDerivAt_ψ {p : HovercraftCoefficients}
    {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (h : IsHovercraftSolution p traj ctrl) (t : ℝ) :
    HasDerivAt traj.ψ (traj.r t) t :=
  (h t).2.2.1

/-- Dynamic surge velocity derivative along a hovercraft solution. -/
theorem IsHovercraftSolution.hasDerivAt_u {p : HovercraftCoefficients}
    {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (h : IsHovercraftSolution p traj ctrl) (t : ℝ) :
    HasDerivAt traj.u (ctrl.fu t + traj.v t * traj.r t - p.β * traj.u t) t :=
  (h t).2.2.2.1

/-- Dynamic sway velocity derivative along a hovercraft solution. -/
theorem IsHovercraftSolution.hasDerivAt_v {p : HovercraftCoefficients}
    {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (h : IsHovercraftSolution p traj ctrl) (t : ℝ) :
    HasDerivAt traj.v (-traj.u t * traj.r t - p.β * traj.v t) t :=
  (h t).2.2.2.2.1

/-- Dynamic yaw rate derivative along a hovercraft solution. -/
theorem IsHovercraftSolution.hasDerivAt_r {p : HovercraftCoefficients}
    {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (h : IsHovercraftSolution p traj ctrl) (t : ℝ) :
    HasDerivAt traj.r (ctrl.γr t - p.γ * traj.r t) t :=
  (h t).2.2.2.2.2

/-- A trajectory and thruster control solve the surface vessel model with embedded hovercraft
coefficients `(1, -1, 0, β, β, γ)` if and only if they solve the hovercraft model with `(β, γ)`. -/
theorem isSurfaceVesselSolution_hovercraftCoefficients_iff
    (p : HovercraftCoefficients) (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl) :
    IsSurfaceVesselSolution p.toSurfaceVesselCoefficients traj ctrl ↔
      IsHovercraftSolution p traj ctrl := by
  simp only [isSurfaceVesselSolution_iff, isHovercraftSolution_iff,
    HovercraftCoefficients.toSurfaceVesselCoefficients_a,
    HovercraftCoefficients.toSurfaceVesselCoefficients_b,
    HovercraftCoefficients.toSurfaceVesselCoefficients_c,
    HovercraftCoefficients.toSurfaceVesselCoefficients_β_u,
    HovercraftCoefficients.toSurfaceVesselCoefficients_β_v,
    HovercraftCoefficients.toSurfaceVesselCoefficients_γ,
    one_mul, neg_one_mul, zero_mul, add_zero]

/-- Yaw decoupling of the hovercraft model (Section 2.2 `sect:mod_hov` of `arXiv:2505.00168v1`):
the yaw subsystem `(\dot{ψ} = r, \dot{r} = Γ_r - γ r)` depends neither on `(u, v)` nor on
`F_u`, and under zero yaw torque `Γ_r = 0` the yaw rate decays exponentially as
`r(t) = r(t_0) \exp(-γ (t - t_0))`. -/
theorem hovercraft_yaw_decoupled
    {p : HovercraftCoefficients} {traj : PlanarVesselTrajectory} {ctrl : ThrusterControl}
    (hsol : IsHovercraftSolution p traj ctrl) :
    (∀ t : ℝ, HasDerivAt traj.ψ (traj.r t) t ∧ HasDerivAt traj.r (ctrl.γr t - p.γ * traj.r t) t) ∧
      ((ctrl.γr = fun _ ↦ 0) → ∀ t₀ t : ℝ, traj.r t = traj.r t₀ * Real.exp (-p.γ * (t - t₀))) := by
  refine ⟨fun t ↦ ⟨hsol.hasDerivAt_ψ t, hsol.hasDerivAt_r t⟩, ?_⟩
  intro hΓ t₀ t
  let g : ℝ → ℝ := fun s ↦ traj.r s * Real.exp (p.γ * s)
  have hg : ∀ s : ℝ, HasDerivAt g (0 : ℝ) s := by
    intro s
    have hr0 : HasDerivAt traj.r (-p.γ * traj.r s) s := by
      have hr := hsol.hasDerivAt_r s
      rw [hΓ, zero_sub, ← neg_mul] at hr
      exact hr
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (p.γ * s))
        (Real.exp (p.γ * s) * (p.γ * 1)) s :=
      (Real.hasDerivAt_exp (p.γ * s)).comp s ((hasDerivAt_id s).const_mul p.γ)
    convert hr0.mul hexp using 1
    ring
  have hmono : Monotone g := monotone_of_hasDerivAt_nonneg hg (fun _ ↦ le_rfl)
  have hanti : Antitone g := antitone_of_hasDerivAt_nonpos hg (fun _ ↦ le_rfl)
  have hconst : g t = g t₀ := by
    rcases le_total t₀ t with h | h
    · exact le_antisymm (hanti h) (hmono h)
    · exact le_antisymm (hmono h) (hanti h)
  have hmul : traj.r t * Real.exp (p.γ * t) * Real.exp (-p.γ * t) =
      traj.r t₀ * Real.exp (p.γ * t₀) * Real.exp (-p.γ * t) :=
    congrArg (fun z ↦ z * Real.exp (-p.γ * t)) hconst
  calc
    traj.r t = traj.r t * (Real.exp (p.γ * t) * Real.exp (-p.γ * t)) := by
      rw [← Real.exp_add]
      have h0 : p.γ * t + -p.γ * t = 0 := by ring
      rw [h0, Real.exp_zero, mul_one]
    _ = traj.r t * Real.exp (p.γ * t) * Real.exp (-p.γ * t) := by ring
    _ = traj.r t₀ * Real.exp (p.γ * t₀) * Real.exp (-p.γ * t) := hmul
    _ = traj.r t₀ * (Real.exp (p.γ * t₀) * Real.exp (-p.γ * t)) := by ring
    _ = traj.r t₀ * Real.exp (-p.γ * (t - t₀)) := by
      rw [← Real.exp_add]
      have hdiff : p.γ * t₀ + -p.γ * t = -p.γ * (t - t₀) := by ring
      rw [hdiff]

/-! ### 5. Section 5 Benchmark Configurations & Non-Vacuity Witnesses -/

/-- Hovercraft benchmark coefficients from Section 5.1 (`β = 10`, with yaw damping `γ : ℝ`). -/
def hovercraftBenchmarkCoefficients (γ : ℝ) : HovercraftCoefficients where
  β := 10
  γ := γ

/-- Definitional equality for `hovercraftBenchmarkCoefficients`. -/
theorem hovercraftBenchmarkCoefficients_def :
    hovercraftBenchmarkCoefficients = fun γ ↦ { β := 10, γ := γ } := by
  rfl

/-- Surge/sway damping `β = 10` of `hovercraftBenchmarkCoefficients`. -/
@[simp]
theorem hovercraftBenchmarkCoefficients_β (γ : ℝ) :
    (hovercraftBenchmarkCoefficients γ).β = 10 := by
  rfl

/-- Yaw damping `γ` of `hovercraftBenchmarkCoefficients`. -/
@[simp]
theorem hovercraftBenchmarkCoefficients_γ (γ : ℝ) :
    (hovercraftBenchmarkCoefficients γ).γ = γ := by
  rfl

/-- Otter-like USV benchmark coefficients from Section 5.2 (`a = 0.58`, `b = -1.72`,
`β_u = 10`, `β_v = 1.5 * 10 = 15`, with unspecified yaw Munk coupling `c : ℝ` and yaw damping
`γ : ℝ`). Under the Appendix formulas, any physical non-degenerate realization of `a = 58 / 100`
necessarily has `c ≠ 0` (`otterUsvBenchmark_c_ne_zero_of_physical`). -/
noncomputable def otterUsvBenchmarkCoefficients (c γ : ℝ) : SurfaceVesselCoefficients where
  a := 58 / 100
  b := -172 / 100
  c := c
  βu := 10
  βv := 15
  γ := γ

/-- Definitional equality for `otterUsvBenchmarkCoefficients`. -/
theorem otterUsvBenchmarkCoefficients_def :
    otterUsvBenchmarkCoefficients = fun c γ ↦
      { a := 58 / 100, b := -172 / 100, c := c, βu := 10, βv := 15, γ := γ } := by
  rfl

/-- Parameter `a = 58 / 100` of `otterUsvBenchmarkCoefficients`. -/
@[simp]
theorem otterUsvBenchmarkCoefficients_a (c γ : ℝ) :
    (otterUsvBenchmarkCoefficients c γ).a = 58 / 100 := by
  rfl

/-- Parameter `b = -172 / 100` of `otterUsvBenchmarkCoefficients`. -/
@[simp]
theorem otterUsvBenchmarkCoefficients_b (c γ : ℝ) :
    (otterUsvBenchmarkCoefficients c γ).b = -172 / 100 := by
  rfl

/-- Parameter `c` of `otterUsvBenchmarkCoefficients`. -/
@[simp]
theorem otterUsvBenchmarkCoefficients_c (c γ : ℝ) :
    (otterUsvBenchmarkCoefficients c γ).c = c := by
  rfl

/-- Parameter `β_u = 10` of `otterUsvBenchmarkCoefficients`. -/
@[simp]
theorem otterUsvBenchmarkCoefficients_β_u (c γ : ℝ) :
    (otterUsvBenchmarkCoefficients c γ).βu = 10 := by
  rfl

/-- Parameter `β_v = 15` of `otterUsvBenchmarkCoefficients`. -/
@[simp]
theorem otterUsvBenchmarkCoefficients_β_v (c γ : ℝ) :
    (otterUsvBenchmarkCoefficients c γ).βv = 15 := by
  rfl

/-- Parameter `γ` of `otterUsvBenchmarkCoefficients`. -/
@[simp]
theorem otterUsvBenchmarkCoefficients_γ (c γ : ℝ) :
    (otterUsvBenchmarkCoefficients c γ).γ = γ := by
  rfl

/-- Any non-degenerate physical USV (`HydrodynamicCoefficients`) realizing the Section 5.2
parameter `a = 58 / 100` has `X_{\dot{u}} ≠ Y_{\dot{v}}` and hence nonzero yaw Munk coupling
`c ≠ 0` under the Appendix coefficient formulas. -/
theorem otterUsvBenchmark_c_ne_zero_of_physical
    {h : HydrodynamicCoefficients} (hd : h.IsNonDegenerate)
    (ha : h.toSurfaceVesselCoefficients.a = 58 / 100) :
    h.toSurfaceVesselCoefficients.c ≠ 0 := by
  apply toSurfaceVesselCoefficients_c_ne_zero_of_a_ne_one hd
  rw [ha]
  norm_num

/-- Physical realization witness: there exist non-degenerate hydrodynamic coefficients realizing
the Section 5.2 values `a = 58 / 100`, `β_u = 10`, `β_v = 15` with `c ≠ 0`. -/
theorem exists_physical_otterUsv_coefficients :
    ∃ h : HydrodynamicCoefficients,
      h.IsNonDegenerate ∧
      h.toSurfaceVesselCoefficients.a = 58 / 100 ∧
      h.toSurfaceVesselCoefficients.βu = 10 ∧
      h.toSurfaceVesselCoefficients.βv = 15 ∧
      h.toSurfaceVesselCoefficients.c ≠ 0 := by
  refine ⟨
    { m := 100
      iz := 1
      xUdot := 0
      yVdot := 42
      nRdot := 0
      du := 1000
      dv := 870
      dr := 1 }, ?_, ?_, ?_, ?_, ?_⟩
  · simp [HydrodynamicCoefficients.IsNonDegenerate]; norm_num
  · simp; norm_num
  · simp; norm_num
  · simp; norm_num
  · simp

/-- The Otter-like USV benchmark model does not satisfy the circular-hull hovercraft
parameter specialization (Section 5.2 of `arXiv:2505.00168v1`). -/
theorem otterUsvBenchmark_ne_hovercraft (c γ : ℝ) :
    otterUsvBenchmarkCoefficients c γ ≠
      (hovercraftBenchmarkCoefficients γ).toSurfaceVesselCoefficients := by
  intro h
  have ha := congrArg SurfaceVesselCoefficients.a h
  simp only [otterUsvBenchmarkCoefficients_a,
    HovercraftCoefficients.toSurfaceVesselCoefficients_a] at ha
  norm_num at ha

/-- Non-vacuity witness: the constant-speed straight-line reference trajectory
`x(t) = 2 t, y(t) = 0, ψ(t) = 0, u(t) = 2, v(t) = 0, r(t) = 0` under constant thrust
`F_u(t) = 20, Γ_r(t) = 0` is an exact solution of the Section 5.1 hovercraft model. -/
theorem exists_nondegenerate_hovercraft_solution :
    ∃ (traj : PlanarVesselTrajectory) (ctrl : ThrusterControl),
      IsHovercraftSolution (hovercraftBenchmarkCoefficients 1) traj ctrl ∧
      traj.x = (fun t ↦ 2 * t) ∧
      traj.y = (fun _ ↦ 0) ∧
      traj.ψ = (fun _ ↦ 0) ∧
      traj.u = (fun _ ↦ 2) ∧
      traj.v = (fun _ ↦ 0) ∧
      traj.r = (fun _ ↦ 0) ∧
      ctrl.fu = (fun _ ↦ 20) ∧
      ctrl.γr = (fun _ ↦ 0) := by
  refine ⟨
    { x := fun t ↦ 2 * t
      y := fun _ ↦ 0
      ψ := fun _ ↦ 0
      u := fun _ ↦ 2
      v := fun _ ↦ 0
      r := fun _ ↦ 0 },
    { fu := fun _ ↦ 20
      γr := fun _ ↦ 0 },
    ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [isHovercraftSolution_iff]
  intro t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · convert hasDerivAt_const t (2 : ℝ) using 1
    norm_num
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)

end Papers.arxiv_2505_00168
