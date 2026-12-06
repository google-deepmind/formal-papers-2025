module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Qifan Chen, Zhongshu Xu, Jinjin Zhang, Dongbin Xiu, "Targeted Digital Twin via Flow
Map Learning and Its Application to Fluid Dynamics", arXiv:2510.07549 (v1),
https://arxiv.org/abs/2510.07549v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2510_07549.Defs
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Flow Past a Circular Cylinder: Governing Equations and Case 1 QoIs (`arXiv:2510.07549v1`)

Formalization of Sections 4.1 and 4.2.1 of Qifan Chen, Zhongshu Xu, Jinjin Zhang, and Dongbin Xiu,
*Targeted Digital Twin via Flow Map Learning and Its Application to Fluid Dynamics*
(`arXiv:2510.07549v1`, `main.tex` lines 539–569 and 626–650,
strictly before `\end{document}` and excluding commented draft lines 572–619, together with Fig. 3
in `Diagram_drawio.pdf`).

## Main declarations

* `Papers.arxiv_2510_07549.CylinderFlowParameters`, `Papers.arxiv_2510_07549.reynoldsNumber`,
  `Papers.arxiv_2510_07549.reynoldsNumber_pos`,
  `Papers.arxiv_2510_07549.inv_reynoldsNumber_eq`,
  `Papers.arxiv_2510_07549.nonDimCylinderFlow`: physical flow scales $(U_\infty, L, \nu) > 0$,
  Reynolds number $Re = U_\infty L / \nu$, and non-dimensional unit-stream normalization
  ($U_\infty = 1$, $L = 1$, $Re = 1 / \nu$).
* `Papers.arxiv_2510_07549.cylinderRadius`, `Papers.arxiv_2510_07549.cylinderClosedDisk`,
  `Papers.arxiv_2510_07549.channelRectangle`, `Papers.arxiv_2510_07549.cylinderFluidDomain`,
  `Papers.arxiv_2510_07549.isOpen_cylinderFluidDomain`,
  `Papers.arxiv_2510_07549.nonempty_cylinderFluidDomain`,
  `Papers.arxiv_2510_07549.origin_notMem_cylinderFluidDomain`,
  `Papers.arxiv_2510_07549.inletBoundary`, `Papers.arxiv_2510_07549.outletBoundary`,
  `Papers.arxiv_2510_07549.topBoundary`, `Papers.arxiv_2510_07549.bottomBoundary`,
  `Papers.arxiv_2510_07549.cylinderSurface`: two-dimensional channel domain
  $(-10, 20) \times (-10, 10) \setminus \overline{B}(0, 1/2)$ around a circular cylinder of
  diameter $D = L = 1$ centered at the origin, together with its five boundary segments.
* `Papers.arxiv_2510_07549.IsCylinderNavierStokesSolution`,
  `Papers.arxiv_2510_07549.uniformStream_isClassicalNavierStokesOn`,
  `Papers.arxiv_2510_07549.uniformStream_outlet_neumann`,
  `Papers.arxiv_2510_07549.not_isCylinderNavierStokesSolution_uniformStream`: non-dimensional
  incompressible Navier–Stokes equations at viscosity $1 / Re$ coupled with far-field Dirichlet
  $\mathbf{u} = (1, 0)^T$ on the inlet, top, and bottom boundaries, no-slip
  $\mathbf{u} = \mathbf{0}$ on the cylinder surface, and outflow Neumann
  $\partial_x \mathbf{u} = \mathbf{0}$ at the outlet.
* `Papers.arxiv_2510_07549.spectralElementCount`,
  `Papers.arxiv_2510_07549.spectralPolyOrder`, `Papers.arxiv_2510_07549.spectralFullDim`,
  `Papers.arxiv_2510_07549.spectralTimeStep`: high-order $hp$-spectral element discretization
  constants ($3{,}613$ elements, polynomial degree $6$, $N_U = 143{,}880$ degrees of freedom, and
  time step $\delta t = 0.002$).
* `Papers.arxiv_2510_07549.cauchyStressMatrix`,
  `Papers.arxiv_2510_07549.cauchyStressMatrix_transpose`,
  `Papers.arxiv_2510_07549.cauchyStressMatrix_trace`,
  `Papers.arxiv_2510_07549.cauchyStressMatrix_trace_of_div_free`,
  `Papers.arxiv_2510_07549.outwardCircleNormal`,
  `Papers.arxiv_2510_07549.fluidOutwardNormal`,
  `Papers.arxiv_2510_07549.hydrodynamicForce`,
  `Papers.arxiv_2510_07549.hydrodynamicForce_const_pressure_eq_zero`,
  `Papers.arxiv_2510_07549.dragCoefficient`, `Papers.arxiv_2510_07549.liftCoefficient`,
  `Papers.arxiv_2510_07549.case1QoIVector`, `Papers.arxiv_2510_07549.case1QoIVector_eq`:
  Case 1 QoIs given by the Cauchy stress tensor
  $\boldsymbol{\sigma} = -p \mathbf{I} + \nu(\nabla \mathbf{u} + \nabla \mathbf{u}^T)$,
  total hydrodynamic force $\mathbf{f} = (f_x, f_y)^T$, and normalized drag and lift vector
  $V = (C_D, C_L)^T = (2 f_x, 2 f_y)^T \in \mathbb{R}^2$.
* `Papers.arxiv_2510_07549.cylinderNavierStokesVelocityRHS`,
  `Papers.arxiv_2510_07549.cylinderNavierStokesContinuousTwin`,
  `Papers.arxiv_2510_07549.IsCylinderNavierStokesSolution.hasDerivAt_velocity`,
  `Papers.arxiv_2510_07549.cylinderCase1ContinuousQoI`,
  `Papers.arxiv_2510_07549.uniformStream_cylinderCase1ContinuousQoI_eq_zero`: bridge connecting the
  infinite-dimensional 2D incompressible Navier–Stokes PDE and Case 1 force functional to the
  abstract `ContinuousFullTwin` and `ContinuousQoIMap` interfaces.

## Source correspondence

* Section 4.1 (`main.tex` lines 539–569) and Fig. 3 (`Diagram_drawio.pdf`):
  `Papers.arxiv_2510_07549.CylinderFlowParameters`, `Papers.arxiv_2510_07549.reynoldsNumber`,
  `Papers.arxiv_2510_07549.nonDimCylinderFlow`, `Papers.arxiv_2510_07549.cylinderRadius`,
  `Papers.arxiv_2510_07549.cylinderClosedDisk`, `Papers.arxiv_2510_07549.channelRectangle`,
  `Papers.arxiv_2510_07549.cylinderFluidDomain`, `Papers.arxiv_2510_07549.inletBoundary`,
  `Papers.arxiv_2510_07549.outletBoundary`, `Papers.arxiv_2510_07549.topBoundary`,
  `Papers.arxiv_2510_07549.bottomBoundary`, `Papers.arxiv_2510_07549.cylinderSurface`,
  `Papers.arxiv_2510_07549.IsCylinderNavierStokesSolution`,
  `Papers.arxiv_2510_07549.uniformStream_isClassicalNavierStokesOn`,
  `Papers.arxiv_2510_07549.uniformStream_outlet_neumann`,
  `Papers.arxiv_2510_07549.spectralElementCount`,
  `Papers.arxiv_2510_07549.spectralPolyOrder`, `Papers.arxiv_2510_07549.spectralFullDim`,
  `Papers.arxiv_2510_07549.spectralTimeStep`,
  `Papers.arxiv_2510_07549.cylinderNavierStokesContinuousTwin`,
  `Papers.arxiv_2510_07549.IsCylinderNavierStokesSolution.hasDerivAt_velocity`.
* Section 4.2.1 (`main.tex` lines 626–650):
  `Papers.arxiv_2510_07549.cauchyStressMatrix`,
  `Papers.arxiv_2510_07549.cauchyStressMatrix_transpose`,
  `Papers.arxiv_2510_07549.cauchyStressMatrix_trace`,
  `Papers.arxiv_2510_07549.cauchyStressMatrix_trace_of_div_free`,
  `Papers.arxiv_2510_07549.outwardCircleNormal`,
  `Papers.arxiv_2510_07549.fluidOutwardNormal`,
  `Papers.arxiv_2510_07549.hydrodynamicForce`,
  `Papers.arxiv_2510_07549.hydrodynamicForce_const_pressure_eq_zero`,
  `Papers.arxiv_2510_07549.dragCoefficient`, `Papers.arxiv_2510_07549.liftCoefficient`,
  `Papers.arxiv_2510_07549.case1QoIVector`, `Papers.arxiv_2510_07549.case1QoIVector_eq`,
  `Papers.arxiv_2510_07549.cylinderCase1ContinuousQoI`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07549

open scoped Matrix

/-! ### 1. Flow Parameters and Reynolds Number -/

/-- Physical flow scales for two-dimensional incompressible flow past a circular cylinder:
characteristic velocity $U_\infty > 0$, characteristic length $L > 0$, and kinematic viscosity
$\nu > 0$. -/
@[ext]
structure CylinderFlowParameters where
  /-- Characteristic free-stream velocity $U_\infty > 0$. -/
  uInf : ℝ
  /-- Characteristic length scale $L > 0$ (cylinder diameter $D$). -/
  L : ℝ
  /-- Kinematic viscosity $\nu > 0$. -/
  ν : ℝ
  /-- Strict positivity of the characteristic free-stream velocity $U_\infty$. -/
  uInfPos : 0 < uInf
  /-- Strict positivity of the characteristic length scale $L$. -/
  L_pos : 0 < L
  /-- Strict positivity of the kinematic viscosity $\nu$. -/
  ν_pos : 0 < ν

/-- Reynolds number $Re = U_\infty L / \nu$ associated with `P : CylinderFlowParameters`. -/
@[expose] def reynoldsNumber (P : CylinderFlowParameters) : ℝ :=
  P.uInf * P.L / P.ν

/-- Definitional formula for the Reynolds number $Re = U_\infty L / \nu$. -/
theorem reynoldsNumber_def (P : CylinderFlowParameters) :
    reynoldsNumber P = P.uInf * P.L / P.ν := rfl

/-- Evaluation formula for `reynoldsNumber`. -/
@[simp, grind =]
theorem reynoldsNumber_apply (P : CylinderFlowParameters) :
    reynoldsNumber P = P.uInf * P.L / P.ν := rfl

/-- The Reynolds number of any physical `CylinderFlowParameters` is strictly positive. -/
theorem reynoldsNumber_pos (P : CylinderFlowParameters) : 0 < reynoldsNumber P :=
  div_pos (mul_pos P.uInfPos P.L_pos) P.ν_pos

/-- Reciprocal Reynolds number identity $1 / Re = \nu / (U_\infty L)$. -/
theorem inv_reynoldsNumber_eq (P : CylinderFlowParameters) :
    1 / reynoldsNumber P = P.ν / (P.uInf * P.L) := by
  rw [reynoldsNumber_apply P, one_div_div]

/-- Non-dimensional cylinder flow parameterization with unit characteristic velocity $U_\infty = 1$,
unit characteristic length $L = 1$, and kinematic viscosity $\nu > 0$. -/
@[expose] def nonDimCylinderFlow (ν : ℝ) (hν : 0 < ν) : CylinderFlowParameters where
  uInf := 1
  L := 1
  ν := ν
  uInfPos := one_pos
  L_pos := one_pos
  ν_pos := hν

/-- Definitional expansion of `nonDimCylinderFlow`. -/
theorem nonDimCylinderFlow_def (ν : ℝ) (hν : 0 < ν) :
    nonDimCylinderFlow ν hν = ⟨1, 1, ν, one_pos, one_pos, hν⟩ := rfl

@[simp, grind =]
theorem nonDimCylinderFlow_uInf (ν : ℝ) (hν : 0 < ν) :
    (nonDimCylinderFlow ν hν).uInf = 1 := rfl

@[simp, grind =]
theorem nonDimCylinderFlow_L (ν : ℝ) (hν : 0 < ν) :
    (nonDimCylinderFlow ν hν).L = 1 := rfl

@[simp, grind =]
theorem nonDimCylinderFlow_ν (ν : ℝ) (hν : 0 < ν) :
    (nonDimCylinderFlow ν hν).ν = ν := rfl

/-- For unit characteristic scales $U_\infty = 1$ and $L = 1$, the Reynolds number equals
$1 / \nu$. -/
@[grind =]
theorem reynoldsNumber_nonDimCylinderFlow (ν : ℝ) (hν : 0 < ν) :
    reynoldsNumber (nonDimCylinderFlow ν hν) = 1 / ν := by
  simp [reynoldsNumber_apply]

/-- Concrete non-dimensional cylinder flow parameters at $Re = 100$ ($\nu = 1 / 100$). -/
@[expose] def benchmarkCylinderFlow100 : CylinderFlowParameters :=
  nonDimCylinderFlow (1 / 100) (by norm_num)

theorem benchmarkCylinderFlow100_def :
    benchmarkCylinderFlow100 = nonDimCylinderFlow (1 / 100) (by norm_num) := rfl

@[grind =]
theorem reynoldsNumber_benchmarkCylinderFlow100 :
    reynoldsNumber benchmarkCylinderFlow100 = 100 := by
  rw [benchmarkCylinderFlow100_def, reynoldsNumber_nonDimCylinderFlow]
  norm_num

/-! ### 2. Channel-with-Cylinder Domain and Boundary Components -/

/-- Radius $R = D / 2 = 1 / 2$ of the circular cylinder of diameter $D = L = 1$ centered at the
origin (`main.tex` line 555, Fig. 3). -/
@[expose] def cylinderRadius : ℝ := 1 / 2

theorem cylinderRadius_def : cylinderRadius = 1 / 2 := rfl

@[simp, grind =]
theorem cylinderRadius_eq : cylinderRadius = 1 / 2 := rfl

/-- Closed solid cylinder disk $\overline{B}(0, 1/2) \subset \mathbb{R}^2$ centered at the
origin. -/
@[expose] def cylinderClosedDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 (1 / 2)

theorem cylinderClosedDisk_def : cylinderClosedDisk = Metric.closedBall 0 (1 / 2) := rfl

@[simp, grind =]
theorem mem_cylinderClosedDisk_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ cylinderClosedDisk ↔ ‖x‖ ≤ 1 / 2 := by
  simp [cylinderClosedDisk_def, dist_zero_right]

/-- Open rectangular channel region $(-10, 20) \times (-10, 10) \subset \mathbb{R}^2$
(`main.tex` line 555, Fig. 3). -/
@[expose] def channelRectangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -10 < x 0 ∧ x 0 < 20 ∧ -10 < x 1 ∧ x 1 < 10}

theorem channelRectangle_def :
    channelRectangle = {x | -10 < x 0 ∧ x 0 < 20 ∧ -10 < x 1 ∧ x 1 < 10} := rfl

@[grind =]
theorem mem_channelRectangle_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ channelRectangle ↔ -10 < x 0 ∧ x 0 < 20 ∧ -10 < x 1 ∧ x 1 < 10 := Iff.rfl

/-- Two-dimensional exterior fluid domain
$\Omega = ((-10, 20) \times (-10, 10)) \setminus \overline{B}(0, 1/2)$ past the circular cylinder
(`main.tex` line 555, Fig. 3). -/
@[expose] def cylinderFluidDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  channelRectangle \ cylinderClosedDisk

theorem cylinderFluidDomain_def :
    cylinderFluidDomain = channelRectangle \ cylinderClosedDisk := rfl

@[simp, grind =]
theorem mem_cylinderFluidDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ cylinderFluidDomain ↔ x ∈ channelRectangle ∧ x ∉ cylinderClosedDisk := Iff.rfl

/-- The rectangular channel $(-10, 20) \times (-10, 10)$ is open in $\mathbb{R}^2$. -/
theorem isOpen_channelRectangle : IsOpen channelRectangle := by
  let p0 : EuclideanSpace ℝ (Fin 2) → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 : Continuous p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hset : channelRectangle =
      (p0 ⁻¹' Set.Ioi (-10)) ∩ (p0 ⁻¹' Set.Iio 20) ∩
      ((p1 ⁻¹' Set.Ioi (-10)) ∩ (p1 ⁻¹' Set.Iio 10)) := by
    ext x
    simp [channelRectangle_def, p0, p1, and_assoc]
  rw [hset]
  exact ((isOpen_Ioi.preimage h0).inter (isOpen_Iio.preimage h0)).inter
    ((isOpen_Ioi.preimage h1).inter (isOpen_Iio.preimage h1))

/-- The closed cylinder disk $\overline{B}(0, 1/2)$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_cylinderClosedDisk : IsClosed cylinderClosedDisk :=
  Metric.isClosed_closedBall

/-- The closed cylinder disk $\overline{B}(0, 1/2)$ lies strictly inside the open channel
rectangle $(-10, 20) \times (-10, 10)$. -/
theorem cylinderClosedDisk_subset_channelRectangle : cylinderClosedDisk ⊆ channelRectangle := by
  intro x hx
  rw [mem_cylinderClosedDisk_iff] at hx
  have hx0 : |x 0| ≤ 1 / 2 := (PiLp.norm_apply_le x 0).trans hx
  have hx1 : |x 1| ≤ 1 / 2 := (PiLp.norm_apply_le x 1).trans hx
  obtain ⟨h0l, h0u⟩ := abs_le.mp hx0
  obtain ⟨h1l, h1u⟩ := abs_le.mp hx1
  rw [mem_channelRectangle_iff]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The channel-with-cylinder fluid domain $\Omega$ is open in $\mathbb{R}^2$. -/
theorem isOpen_cylinderFluidDomain : IsOpen cylinderFluidDomain :=
  isOpen_channelRectangle.sdiff isClosed_cylinderClosedDisk

/-- The origin $(0, 0)$ lies inside the solid cylinder and therefore outside
`cylinderFluidDomain`. -/
theorem origin_notMem_cylinderFluidDomain :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ cylinderFluidDomain := by
  simp [norm_zero]

/-- The channel-with-cylinder fluid domain `cylinderFluidDomain` is nonempty (witnessed by
$(1, 0)^T \in \Omega$). -/
theorem nonempty_cylinderFluidDomain : cylinderFluidDomain.Nonempty := by
  refine ⟨!₂[1, 0], ?_⟩
  have hsq : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hnorm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    nlinarith [norm_nonneg (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))]
  rw [mem_cylinderFluidDomain_iff, mem_channelRectangle_iff, mem_cylinderClosedDisk_iff, hnorm]
  norm_num

/-- Upstream inlet boundary $\{(-10, y) : -10 \le y \le 10\}$ on the left edge of the channel
(`main.tex` line 555, Fig. 3). -/
@[expose] def inletBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = -10 ∧ -10 ≤ x 1 ∧ x 1 ≤ 10}

theorem inletBoundary_def :
    inletBoundary = {x | x 0 = -10 ∧ -10 ≤ x 1 ∧ x 1 ≤ 10} := rfl

@[grind =]
theorem mem_inletBoundary_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ inletBoundary ↔ x 0 = -10 ∧ -10 ≤ x 1 ∧ x 1 ≤ 10 := Iff.rfl

/-- Downstream outlet boundary $\{(20, y) : -10 \le y \le 10\}$ on the right edge of the channel
(`main.tex` line 555, Fig. 3). -/
@[expose] def outletBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = 20 ∧ -10 ≤ x 1 ∧ x 1 ≤ 10}

theorem outletBoundary_def :
    outletBoundary = {x | x 0 = 20 ∧ -10 ≤ x 1 ∧ x 1 ≤ 10} := rfl

@[grind =]
theorem mem_outletBoundary_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ outletBoundary ↔ x 0 = 20 ∧ -10 ≤ x 1 ∧ x 1 ≤ 10 := Iff.rfl

/-- Upper channel boundary $\{(x, 10) : -10 \le x \le 20\}$ (`main.tex` line 555, Fig. 3). -/
@[expose] def topBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -10 ≤ x 0 ∧ x 0 ≤ 20 ∧ x 1 = 10}

theorem topBoundary_def :
    topBoundary = {x | -10 ≤ x 0 ∧ x 0 ≤ 20 ∧ x 1 = 10} := rfl

@[grind =]
theorem mem_topBoundary_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ topBoundary ↔ -10 ≤ x 0 ∧ x 0 ≤ 20 ∧ x 1 = 10 := Iff.rfl

/-- Lower channel boundary $\{(x, -10) : -10 \le x \le 20\}$ (`main.tex` line 555, Fig. 3). -/
@[expose] def bottomBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -10 ≤ x 0 ∧ x 0 ≤ 20 ∧ x 1 = -10}

theorem bottomBoundary_def :
    bottomBoundary = {x | -10 ≤ x 0 ∧ x 0 ≤ 20 ∧ x 1 = -10} := rfl

@[grind =]
theorem mem_bottomBoundary_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ bottomBoundary ↔ -10 ≤ x 0 ∧ x 0 ≤ 20 ∧ x 1 = -10 := Iff.rfl

/-- Circular cylinder surface $S = \{x \in \mathbb{R}^2 : \|x\| = 1/2\}$ of diameter $D = 1$
centered at the origin (`main.tex` lines 555, 633, Fig. 3). -/
@[expose] def cylinderSurface : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 (1 / 2)

theorem cylinderSurface_def : cylinderSurface = Metric.sphere 0 (1 / 2) := rfl

@[simp, grind =]
theorem mem_cylinderSurface_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ cylinderSurface ↔ ‖x‖ = 1 / 2 := by
  simp [cylinderSurface_def]

/-- Coordinate characterization $x_0^2 + x_1^2 = (1/2)^2$ of points on the cylinder surface $S$. -/
theorem mem_cylinderSurface_iff_sq (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ cylinderSurface ↔ x 0 ^ 2 + x 1 ^ 2 = (1 / 2) ^ 2 := by
  rw [mem_cylinderSurface_iff, ← sq_eq_sq₀ (norm_nonneg x) (by norm_num),
    EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

/-- The cylinder surface $S$ is disjoint from the open fluid domain $\Omega$. -/
theorem cylinderSurface_disjoint_cylinderFluidDomain :
    Disjoint cylinderSurface cylinderFluidDomain := by
  rw [Set.disjoint_left]
  intro x hxS hxΩ
  rw [mem_cylinderSurface_iff] at hxS
  rw [mem_cylinderFluidDomain_iff, mem_cylinderClosedDisk_iff] at hxΩ
  exact hxΩ.2 (le_of_eq hxS)

/-! ### 3. Incompressible Navier–Stokes System and Spectral Element Discretization -/

/-- Classical solution $(\mathbf{u}, p)$ of the non-dimensional incompressible Navier–Stokes
equations at Reynolds number $Re > 0$ on time interval $I$ and channel-with-cylinder domain
$\Omega$:
* Strict positivity $Re > 0$;
* Incompressibility $\nabla \cdot \mathbf{u} = 0$ and momentum balance
  $\mathbf{u}_t + (\mathbf{u} \cdot \nabla)\mathbf{u} = -\nabla p + \frac{1}{Re}\nabla^2\mathbf{u}$
  on $I \times \Omega$;
* Spatial continuity of $\mathbf{u}(t, \cdot)$ up to the boundary $\overline{\Omega}$ for each
  $t \in I$;
* Far-field Dirichlet condition $\mathbf{u} = (1, 0)^T$ on the inlet, top, and bottom boundaries;
* No-slip Dirichlet condition $\mathbf{u} = \mathbf{0}$ on the cylinder surface $S$;
* Outflow Neumann condition $\partial_x \mathbf{u} = \mathbf{0}$ (left-sided derivative from inside
  the channel) on the outlet boundary. -/
@[expose] def IsCylinderNavierStokesSolution (Re : ℝ) (I : Set ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < Re ∧
  TauCeti.PDE.IsClassicalNavierStokesOn (1 / Re) 0 I cylinderFluidDomain u p ∧
  ∀ t ∈ I,
    ContinuousOn (fun x ↦ u (t, x)) (closure cylinderFluidDomain) ∧
    (∀ x ∈ inletBoundary ∪ topBoundary ∪ bottomBoundary, u (t, x) = !₂[1, 0]) ∧
    (∀ x ∈ cylinderSurface, u (t, x) = 0) ∧
    (∀ x ∈ outletBoundary,
      HasDerivWithinAt (fun s : ℝ ↦ u (t, x + s • EuclideanSpace.single 0 1)) 0 (Set.Iic 0) 0)

theorem isCylinderNavierStokesSolution_def (Re : ℝ) (I : Set ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsCylinderNavierStokesSolution Re I u p ↔
      0 < Re ∧
      TauCeti.PDE.IsClassicalNavierStokesOn (1 / Re) 0 I cylinderFluidDomain u p ∧
      ∀ t ∈ I,
        ContinuousOn (fun x ↦ u (t, x)) (closure cylinderFluidDomain) ∧
        (∀ x ∈ inletBoundary ∪ topBoundary ∪ bottomBoundary, u (t, x) = !₂[1, 0]) ∧
        (∀ x ∈ cylinderSurface, u (t, x) = 0) ∧
        (∀ x ∈ outletBoundary,
          HasDerivWithinAt
            (fun s : ℝ ↦ u (t, x + s • EuclideanSpace.single 0 1)) 0 (Set.Iic 0) 0) :=
  Iff.rfl

@[grind =]
theorem isCylinderNavierStokesSolution_iff (Re : ℝ) (I : Set ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsCylinderNavierStokesSolution Re I u p ↔
      0 < Re ∧
      TauCeti.PDE.IsClassicalNavierStokesOn (1 / Re) 0 I cylinderFluidDomain u p ∧
      ∀ t ∈ I,
        ContinuousOn (fun x ↦ u (t, x)) (closure cylinderFluidDomain) ∧
        (∀ x ∈ inletBoundary ∪ topBoundary ∪ bottomBoundary, u (t, x) = !₂[1, 0]) ∧
        (∀ x ∈ cylinderSurface, u (t, x) = 0) ∧
        (∀ x ∈ outletBoundary,
          HasDerivWithinAt
            (fun s : ℝ ↦ u (t, x + s • EuclideanSpace.single 0 1)) 0 (Set.Iic 0) 0) :=
  Iff.rfl

theorem IsCylinderNavierStokesSolution.re_pos {Re : ℝ} {I : Set ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCylinderNavierStokesSolution Re I u p) :
    0 < Re :=
  h.1

theorem IsCylinderNavierStokesSolution.isClassicalNavierStokesOn {Re : ℝ} {I : Set ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCylinderNavierStokesSolution Re I u p) :
    TauCeti.PDE.IsClassicalNavierStokesOn (1 / Re) 0 I cylinderFluidDomain u p :=
  h.2.1

theorem IsCylinderNavierStokesSolution.continuousOn_closure {Re : ℝ} {I : Set ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCylinderNavierStokesSolution Re I u p) {t : ℝ} (ht : t ∈ I) :
    ContinuousOn (fun x ↦ u (t, x)) (closure cylinderFluidDomain) :=
  (h.2.2 t ht).1

theorem IsCylinderNavierStokesSolution.dirichlet_farField {Re : ℝ} {I : Set ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCylinderNavierStokesSolution Re I u p) {t : ℝ} (ht : t ∈ I)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ inletBoundary ∪ topBoundary ∪ bottomBoundary) :
    u (t, x) = !₂[1, 0] :=
  (h.2.2 t ht).2.1 x hx

theorem IsCylinderNavierStokesSolution.noSlip_cylinder {Re : ℝ} {I : Set ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCylinderNavierStokesSolution Re I u p) {t : ℝ} (ht : t ∈ I)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cylinderSurface) :
    u (t, x) = 0 :=
  (h.2.2 t ht).2.2.1 x hx

theorem IsCylinderNavierStokesSolution.neumann_outlet {Re : ℝ} {I : Set ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCylinderNavierStokesSolution Re I u p) {t : ℝ} (ht : t ∈ I)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ outletBoundary) :
    HasDerivWithinAt (fun s : ℝ ↦ u (t, x + s • EuclideanSpace.single 0 1)) 0 (Set.Iic 0) 0 :=
  (h.2.2 t ht).2.2.2 x hx

/-- For any Reynolds number $Re \in \mathbb{R}$, time set $I \subseteq \mathbb{R}$, and constant
pressure $p_0 \in \mathbb{R}$, the steady uniform free-stream flow $\mathbf{u}(t, x) = (1, 0)^T$
satisfies the classical incompressible Navier–Stokes equations on $I \times \Omega$. -/
theorem uniformStream_constPressure_isClassicalNavierStokesOn
    (Re : ℝ) (I : Set ℝ) (p₀ : ℝ) :
    TauCeti.PDE.IsClassicalNavierStokesOn (1 / Re) 0 I cylinderFluidDomain
      (fun _ ↦ !₂[1, 0]) (fun _ ↦ p₀) := by
  rw [TauCeti.PDE.isClassicalNavierStokesOn_iff]
  intro t _
  refine ⟨contDiffOn_const,
    TauCeti.PDE.isClassicalDivergenceFreeOn_const cylinderFluidDomain !₂[1, 0],
    differentiableOn_const p₀, fun x _ ↦ ⟨differentiableAt_const !₂[1, 0], ?_⟩⟩
  have hdt : deriv (fun _ : ℝ ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) t = 0 :=
    deriv_const t !₂[1, 0]
  have hconv :
      TauCeti.PDE.directionalConvection (fun _ ↦ !₂[1, 0]) (fun _ ↦ !₂[1, 0]) x = 0 :=
    TauCeti.PDE.directionalConvection_const_right _ _ _
  have hlap :
      Laplacian.laplacian
        (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) x = 0 := by
    simp
  have hgrad : gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ p₀) x = 0 :=
    gradient_fun_const x p₀
  change deriv (fun _ : ℝ ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) t +
      TauCeti.PDE.directionalConvection (fun _ ↦ !₂[1, 0]) (fun _ ↦ !₂[1, 0]) x -
      (1 / Re) • Laplacian.laplacian
        (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) x +
      gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ p₀) x = 0
  rw [hdt, hconv, hlap, smul_zero, hgrad]
  simp

/-- The steady uniform free-stream flow $\mathbf{u}(t, x) = (1, 0)^T$ with zero pressure solves
the classical incompressible Navier–Stokes equations on $I \times \Omega$ for every
$Re \in \mathbb{R}$. -/
theorem uniformStream_isClassicalNavierStokesOn (Re : ℝ) (I : Set ℝ) :
    TauCeti.PDE.IsClassicalNavierStokesOn (1 / Re) 0 I cylinderFluidDomain
      (fun _ ↦ !₂[1, 0]) 0 :=
  uniformStream_constPressure_isClassicalNavierStokesOn Re I 0

/-- The steady uniform free-stream flow $\mathbf{u}(t, x) = (1, 0)^T$ satisfies the left-sided
outflow Neumann condition $\partial_x \mathbf{u} = \mathbf{0}$ on `outletBoundary`. -/
theorem uniformStream_outlet_neumann (t : ℝ) :
    ∀ x ∈ outletBoundary,
      HasDerivWithinAt
        (fun s : ℝ ↦
          (fun _ : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
            (t, x + s • EuclideanSpace.single 0 1))
        0 (Set.Iic 0) 0 :=
  fun _ _ ↦ hasDerivWithinAt_const 0 (Set.Iic 0) !₂[1, 0]

/-- The steady uniform stream $\mathbf{u}(t, x) = (1, 0)^T$ satisfies the far-field Dirichlet
condition on the inlet, top, and bottom boundaries as well as the outlet Neumann condition,
but violates the no-slip boundary condition on the cylinder surface $S$ whenever $I$ is nonempty. -/
theorem not_isCylinderNavierStokesSolution_uniformStream
    (Re : ℝ) (I : Set ℝ) (ht : I.Nonempty) :
    ¬ IsCylinderNavierStokesSolution Re I (fun _ ↦ !₂[1, 0]) 0 := by
  intro hsol
  obtain ⟨t, htI⟩ := ht
  have hxS : (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ cylinderSurface := by
    rw [mem_cylinderSurface_iff_sq]
    simp
  have h0 := hsol.noSlip_cylinder htI hxS
  have hcoord :
      (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp at hcoord

/-- Number of unstructured elements ($3{,}613$) in the Nektar++ $hp$-spectral element mesh
(`main.tex` line 568). -/
@[expose] def spectralElementCount : ℕ := 3613

theorem spectralElementCount_def : spectralElementCount = 3613 := rfl

@[simp, grind =]
theorem spectralElementCount_eq : spectralElementCount = 3613 := rfl

/-- Polynomial degree ($6$) of the spectral element basis (`main.tex` line 568). -/
@[expose] def spectralPolyOrder : ℕ := 6

theorem spectralPolyOrder_def : spectralPolyOrder = 6 := rfl

@[simp, grind =]
theorem spectralPolyOrder_eq : spectralPolyOrder = 6 := rfl

/-- Total number of discrete state degrees of freedom $N_U = 143{,}880$ in the full digital twin
(`main.tex` line 568). -/
@[expose] def spectralFullDim : ℕ := 143880

theorem spectralFullDim_def : spectralFullDim = 143880 := rfl

@[simp, grind =]
theorem spectralFullDim_eq : spectralFullDim = 143880 := rfl

/-- Constant integration time step $\delta t = 0.002 = 2 / 1000$ of the second-order
implicit–explicit spectral element solver (`main.tex` line 569). -/
@[expose] def spectralTimeStep : ℝ := 2 / 1000

theorem spectralTimeStep_def : spectralTimeStep = 2 / 1000 := rfl

@[simp, grind =]
theorem spectralTimeStep_eq : spectralTimeStep = 2 / 1000 := rfl

/-- Strict positivity $\delta t > 0$ of the spectral element integration time step. -/
theorem spectralTimeStep_pos : 0 < spectralTimeStep := by
  rw [spectralTimeStep_def]
  norm_num

/-- Real vector space dimension of the discrete state space
`EuclideanSpace ℝ (Fin spectralFullDim)` is $143{,}880$. -/
theorem finrank_spectralFullDim :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin spectralFullDim)) = 143880 := by
  rw [spectralFullDim_def, finrank_euclideanSpace_fin]

/-! ### 4. Case 1 QoIs: Cauchy Stress, Drag & Lift -/

/-- Cauchy stress tensor
$\boldsymbol{\sigma} = -p \mathbf{I} + \nu (\nabla \mathbf{u} + \nabla \mathbf{u}^T)$
represented as a $2 \times 2$ real matrix for kinematic viscosity $\nu$, pressure $p$, and spatial
velocity Jacobian `du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)`
(`main.tex` line 635). -/
@[expose] def cauchyStressMatrix (ν p : ℝ)
    (du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  -p • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    ν • Matrix.of fun i j : Fin 2 ↦
      du (EuclideanSpace.single j 1) i + du (EuclideanSpace.single i 1) j

theorem cauchyStressMatrix_def (ν p : ℝ)
    (du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    cauchyStressMatrix ν p du =
      -p • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ν • Matrix.of fun i j : Fin 2 ↦
          du (EuclideanSpace.single j 1) i + du (EuclideanSpace.single i 1) j := rfl

@[simp, grind =]
theorem cauchyStressMatrix_apply (ν p : ℝ)
    (du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    cauchyStressMatrix ν p du i j =
      (if i = j then -p else 0) +
        ν * (du (EuclideanSpace.single j 1) i + du (EuclideanSpace.single i 1) j) := by
  simp only [cauchyStressMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Matrix.of_apply]
  split_ifs <;> ring

/-- Symmetry $\boldsymbol{\sigma}^T = \boldsymbol{\sigma}$ of the Cauchy stress tensor. -/
theorem cauchyStressMatrix_transpose (ν p : ℝ)
    (du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (cauchyStressMatrix ν p du)ᵀ = cauchyStressMatrix ν p du := by
  ext i j
  simp only [Matrix.transpose_apply, cauchyStressMatrix_apply]
  by_cases hij : i = j
  · subst hij
    ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, ↓reduceIte, hji]
    ring

private lemma linearMap_trace_euclideanFinTwo
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) f =
      f (EuclideanSpace.single 0 1) 0 + f (EuclideanSpace.single 1 1) 1 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  simp [Matrix.trace, Fin.sum_univ_two, LinearMap.toMatrix_apply]

/-- Trace identity $\mathrm{tr}(\boldsymbol{\sigma}) = -2 p + 2 \nu\,\mathrm{tr}(D\mathbf{u})$
for the 2D Cauchy stress tensor. -/
theorem cauchyStressMatrix_trace (ν p : ℝ)
    (du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Matrix.trace (cauchyStressMatrix ν p du) =
      -2 * p + 2 * ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (du : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [linearMap_trace_euclideanFinTwo]
  simp [Matrix.trace, Fin.sum_univ_two, cauchyStressMatrix_apply]
  ring

section
open TauCeti.PDE

/-- For a pointwise divergence-free velocity field ($\nabla \cdot \mathbf{u}(x) = 0$), the trace of
the Cauchy stress tensor reduces to $\mathrm{tr}(\boldsymbol{\sigma}) = -2 p$. -/
theorem cauchyStressMatrix_trace_of_div_free (ν p : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hdiv : TauCeti.PDE.pointwiseDiv u x = 0) :
    Matrix.trace (cauchyStressMatrix ν p (fderiv ℝ u x)) = -2 * p := by
  rw [cauchyStressMatrix_trace, ← pointwiseDiv_apply, hdiv, mul_zero, add_zero]

end

/-- For a classically divergence-free velocity field on $\Omega$,
$\mathrm{tr}(\boldsymbol{\sigma}) = -2 p$ at every point $x \in \Omega$. -/
theorem cauchyStressMatrix_trace_of_isClassicalDivergenceFreeOn (ν p : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hdiv : TauCeti.PDE.IsClassicalDivergenceFreeOn Ω u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    Matrix.trace (cauchyStressMatrix ν p (fderiv ℝ u x)) = -2 * p :=
  cauchyStressMatrix_trace_of_div_free ν p (hdiv.pointwiseDiv_eq_zero hx)

/-- Outward unit normal vector $\hat{\mathbf{n}}(\theta) = (\cos \theta, \sin \theta)^T$ on the
circular cylinder boundary parameterized by polar angle $\theta \in \mathbb{R}$ (`main.tex` line
638). -/
@[expose] def outwardCircleNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ, Real.sin θ]

theorem outwardCircleNormal_def (θ : ℝ) :
    outwardCircleNormal θ = !₂[Real.cos θ, Real.sin θ] := rfl

@[simp, grind =]
theorem outwardCircleNormal_apply_zero (θ : ℝ) :
    outwardCircleNormal θ 0 = Real.cos θ := rfl

@[simp, grind =]
theorem outwardCircleNormal_apply_one (θ : ℝ) :
    outwardCircleNormal θ 1 = Real.sin θ := rfl

/-- The outward circle normal $\hat{\mathbf{n}}(\theta)$ has unit Euclidean norm for all
$\theta \in \mathbb{R}$. -/
theorem norm_outwardCircleNormal (θ : ℝ) : ‖outwardCircleNormal θ‖ = 1 := by
  have hsq : ‖outwardCircleNormal θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (outwardCircleNormal θ)]

/-- Outward unit normal vector $\hat{\mathbf{n}}(\theta) = -(\cos \theta, \sin \theta)^T$ of
`cylinderFluidDomain` on the cylinder surface $S$, pointing radially inward into the cylinder
(`main.tex` lines 631, 638). -/
@[expose] def fluidOutwardNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  -outwardCircleNormal θ

theorem fluidOutwardNormal_def (θ : ℝ) :
    fluidOutwardNormal θ = -outwardCircleNormal θ := rfl

@[simp, grind =]
theorem fluidOutwardNormal_apply_zero (θ : ℝ) :
    fluidOutwardNormal θ 0 = -Real.cos θ := by
  simp [fluidOutwardNormal_def]

@[simp, grind =]
theorem fluidOutwardNormal_apply_one (θ : ℝ) :
    fluidOutwardNormal θ 1 = -Real.sin θ := by
  simp [fluidOutwardNormal_def]

/-- The fluid-domain outward normal `fluidOutwardNormal θ` has unit Euclidean norm for all
$\theta \in \mathbb{R}$. -/
theorem norm_fluidOutwardNormal (θ : ℝ) : ‖fluidOutwardNormal θ‖ = 1 := by
  rw [fluidOutwardNormal_def, norm_neg, norm_outwardCircleNormal]

/-- Point $(R \cos \theta, R \sin \theta)^T$ at polar angle $\theta \in \mathbb{R}$ on the
cylinder surface $S$ of radius $R = 1 / 2$. -/
@[expose] def cylinderCirclePoint (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  cylinderRadius • outwardCircleNormal θ

theorem cylinderCirclePoint_def (θ : ℝ) :
    cylinderCirclePoint θ = cylinderRadius • outwardCircleNormal θ := rfl

@[simp, grind =]
theorem cylinderCirclePoint_apply_zero (θ : ℝ) :
    cylinderCirclePoint θ 0 = (1 / 2) * Real.cos θ := by
  simp [cylinderCirclePoint_def]

@[simp, grind =]
theorem cylinderCirclePoint_apply_one (θ : ℝ) :
    cylinderCirclePoint θ 1 = (1 / 2) * Real.sin θ := by
  simp [cylinderCirclePoint_def]

/-- Every point `cylinderCirclePoint θ` lies on the cylinder surface $S$ of radius $1 / 2$. -/
theorem cylinderCirclePoint_mem_cylinderSurface (θ : ℝ) :
    cylinderCirclePoint θ ∈ cylinderSurface := by
  rw [cylinderCirclePoint_def, mem_cylinderSurface_iff, norm_smul, norm_outwardCircleNormal,
    mul_one, cylinderRadius_def, Real.norm_of_nonneg (by norm_num)]

/-- Total hydrodynamic force
$\mathbf{f} = (f_x, f_y)^T = -\oint_S (\boldsymbol{\sigma} \cdot \hat{\mathbf{n}})\,ds$
exerted on the circular cylinder of radius $R = 1/2$ (`main.tex` line 631), where
$\hat{\mathbf{n}}$ is the outward unit normal `fluidOutwardNormal` of `cylinderFluidDomain` on $S$
pointing into the cylinder, parameterized over $\theta \in [-\pi, \pi]$ with arc-length element
$ds = \frac{1}{2}\,d\theta$. -/
@[expose] def hydrodynamicForce
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  - ∫ θ in (-Real.pi)..Real.pi,
    cylinderRadius •
      WithLp.toLp 2 (σ (cylinderCirclePoint θ) *ᵥ (fluidOutwardNormal θ).ofLp)

theorem hydrodynamicForce_def
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    hydrodynamicForce σ =
      - ∫ θ in (-Real.pi)..Real.pi,
        cylinderRadius •
          WithLp.toLp 2 (σ (cylinderCirclePoint θ) *ᵥ (fluidOutwardNormal θ).ofLp) := rfl

private lemma hydrodynamicForce_apply_of_integrable
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (hint : IntervalIntegrable
      (fun θ ↦ cylinderRadius •
        WithLp.toLp 2 (σ (cylinderCirclePoint θ) *ᵥ (fluidOutwardNormal θ).ofLp))
      MeasureTheory.volume (-Real.pi) Real.pi) (i : Fin 2) :
    hydrodynamicForce σ i =
      ∫ θ in (-Real.pi)..Real.pi,
        (1 / 2) * (σ (cylinderCirclePoint θ) i 0 * Real.cos θ +
          σ (cylinderCirclePoint θ) i 1 * Real.sin θ) := by
  rw [hydrodynamicForce_def, PiLp.neg_apply]
  have hproj :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hint
  change -(EuclideanSpace.proj (𝕜 := ℝ) i
    (∫ θ in (-Real.pi)..Real.pi,
      cylinderRadius •
        WithLp.toLp 2 (σ (cylinderCirclePoint θ) *ᵥ (fluidOutwardNormal θ).ofLp))) = _
  rw [← hproj, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  change -(cylinderRadius •
      WithLp.toLp 2 (σ (cylinderCirclePoint θ) *ᵥ (fluidOutwardNormal θ).ofLp)).ofLp i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- First component (drag force $f_x$) of `hydrodynamicForce σ` when the surface traction is
interval-integrable on $[-\pi, \pi]$. -/
theorem hydrodynamicForce_apply_zero
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (hint : IntervalIntegrable
      (fun θ ↦ cylinderRadius •
        WithLp.toLp 2 (σ (cylinderCirclePoint θ) *ᵥ (fluidOutwardNormal θ).ofLp))
      MeasureTheory.volume (-Real.pi) Real.pi) :
    hydrodynamicForce σ 0 =
      ∫ θ in (-Real.pi)..Real.pi,
        (1 / 2) * (σ (cylinderCirclePoint θ) 0 0 * Real.cos θ +
          σ (cylinderCirclePoint θ) 0 1 * Real.sin θ) :=
  hydrodynamicForce_apply_of_integrable σ hint 0

/-- Second component (lift force $f_y$) of `hydrodynamicForce σ` when the surface traction is
interval-integrable on $[-\pi, \pi]$. -/
theorem hydrodynamicForce_apply_one
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (hint : IntervalIntegrable
      (fun θ ↦ cylinderRadius •
        WithLp.toLp 2 (σ (cylinderCirclePoint θ) *ᵥ (fluidOutwardNormal θ).ofLp))
      MeasureTheory.volume (-Real.pi) Real.pi) :
    hydrodynamicForce σ 1 =
      ∫ θ in (-Real.pi)..Real.pi,
        (1 / 2) * (σ (cylinderCirclePoint θ) 1 0 * Real.cos θ +
          σ (cylinderCirclePoint θ) 1 1 * Real.sin θ) :=
  hydrodynamicForce_apply_of_integrable σ hint 1

/-- A spatially uniform pressure $p_0$ and zero velocity gradient exert zero net hydrodynamic
force $\mathbf{f} = \mathbf{0}$ on the circular cylinder. -/
theorem hydrodynamicForce_const_pressure_eq_zero (ν p₀ : ℝ) :
    hydrodynamicForce (fun _ ↦ cauchyStressMatrix ν p₀ 0) = 0 := by
  let σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ cauchyStressMatrix ν p₀ 0
  have hpi_cont : Continuous (fun θ : ℝ ↦
      (cauchyStressMatrix ν p₀ 0 *ᵥ (fluidOutwardNormal θ).ofLp : Fin 2 → ℝ)) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · have hc : Continuous (fun θ ↦ p₀ * Real.cos θ) :=
        continuous_const.mul Real.continuous_cos
      refine hc.congr fun θ ↦ ?_
      simp [Matrix.mulVec, dotProduct, cauchyStressMatrix_apply]
    · have hs : Continuous (fun θ ↦ p₀ * Real.sin θ) :=
        continuous_const.mul Real.continuous_sin
      refine hs.congr fun θ ↦ ?_
      simp [Matrix.mulVec, dotProduct, cauchyStressMatrix_apply]
  have hint : IntervalIntegrable
      (fun θ ↦ cylinderRadius •
        WithLp.toLp 2 (σ (cylinderCirclePoint θ) *ᵥ (fluidOutwardNormal θ).ofLp))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    ((continuous_const (y := cylinderRadius)).smul
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi_cont)).intervalIntegrable _ _
  ext i
  fin_cases i
  · change hydrodynamicForce σ 0 = 0
    rw [hydrodynamicForce_apply_zero σ hint, show
        ∫ θ in (-Real.pi)..Real.pi,
          (1 / 2) * (σ (cylinderCirclePoint θ) 0 0 * Real.cos θ +
            σ (cylinderCirclePoint θ) 0 1 * Real.sin θ) =
        ∫ θ in (-Real.pi)..Real.pi, (-(1 / 2) * p₀) * Real.cos θ from
      intervalIntegral.integral_congr fun θ _ ↦ by simp [σ, cauchyStressMatrix_apply]; ring,
      intervalIntegral.integral_const_mul]
    simp [integral_cos]
  · change hydrodynamicForce σ 1 = 0
    rw [hydrodynamicForce_apply_one σ hint, show
        ∫ θ in (-Real.pi)..Real.pi,
          (1 / 2) * (σ (cylinderCirclePoint θ) 1 0 * Real.cos θ +
            σ (cylinderCirclePoint θ) 1 1 * Real.sin θ) =
        ∫ θ in (-Real.pi)..Real.pi, (-(1 / 2) * p₀) * Real.sin θ from
      intervalIntegral.integral_congr fun θ _ ↦ by simp [σ, cauchyStressMatrix_apply]; ring,
      intervalIntegral.integral_const_mul]
    simp [integral_sin]

/-- Normalized drag coefficient $C_D = \frac{f_x}{\frac{1}{2} U_\infty^2 L}$ (`main.tex` line
642). -/
@[expose] def dragCoefficient (P : CylinderFlowParameters) (f : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  f 0 / ((1 / 2) * P.uInf ^ 2 * P.L)

theorem dragCoefficient_def (P : CylinderFlowParameters) (f : EuclideanSpace ℝ (Fin 2)) :
    dragCoefficient P f = f 0 / ((1 / 2) * P.uInf ^ 2 * P.L) := rfl

@[simp, grind =]
theorem dragCoefficient_apply (P : CylinderFlowParameters) (f : EuclideanSpace ℝ (Fin 2)) :
    dragCoefficient P f = f 0 / ((1 / 2) * P.uInf ^ 2 * P.L) := rfl

/-- Normalized lift coefficient $C_L = \frac{f_y}{\frac{1}{2} U_\infty^2 L}$ (`main.tex` line
644). -/
@[expose] def liftCoefficient (P : CylinderFlowParameters) (f : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  f 1 / ((1 / 2) * P.uInf ^ 2 * P.L)

theorem liftCoefficient_def (P : CylinderFlowParameters) (f : EuclideanSpace ℝ (Fin 2)) :
    liftCoefficient P f = f 1 / ((1 / 2) * P.uInf ^ 2 * P.L) := rfl

@[simp, grind =]
theorem liftCoefficient_apply (P : CylinderFlowParameters) (f : EuclideanSpace ℝ (Fin 2)) :
    liftCoefficient P f = f 1 / ((1 / 2) * P.uInf ^ 2 * P.L) := rfl

/-- Case 1 quantity-of-interest vector $V = (C_D, C_L)^T \in \mathbb{R}^2$ (`Eq. (28)`,
`main.tex` line 648). -/
@[expose] def case1QoIVector (P : CylinderFlowParameters) (f : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[dragCoefficient P f, liftCoefficient P f]

theorem case1QoIVector_def (P : CylinderFlowParameters) (f : EuclideanSpace ℝ (Fin 2)) :
    case1QoIVector P f = !₂[dragCoefficient P f, liftCoefficient P f] := rfl

@[simp, grind =]
theorem case1QoIVector_apply (P : CylinderFlowParameters) (f : EuclideanSpace ℝ (Fin 2)) :
    case1QoIVector P f = !₂[dragCoefficient P f, liftCoefficient P f] := rfl

/-- Under non-dimensional scales $U_\infty = 1$ and $L = 1$, the Case 1 QoI vector simplifies to
$V = (C_D, C_L)^T = (2 f_x, 2 f_y)^T$ (`Eq. (28)`, `main.tex` line 648). -/
theorem case1QoIVector_eq (ν : ℝ) (hν : 0 < ν) (f : EuclideanSpace ℝ (Fin 2)) :
    case1QoIVector (nonDimCylinderFlow ν hν) f = !₂[2 * f 0, 2 * f 1] := by
  ext i
  fin_cases i <;> simp <;> ring

/-! ### 5. Infinite-Dimensional `ContinuousFullTwin` and `ContinuousQoIMap` Bridge -/

/-- Spatial right-hand-side evolution operator
$-(\mathbf{u} \cdot \nabla)\mathbf{u} + \frac{1}{Re}\nabla^2\mathbf{u} - \nabla p$
for the non-dimensional 2D incompressible Navier–Stokes PDE (`Eq. (26)`, `main.tex:546`). -/
@[expose] def cylinderNavierStokesVelocityRHS (Re : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦
    -TauCeti.PDE.directionalConvection u u x + (1 / Re) • Laplacian.laplacian u x - gradient p x

theorem cylinderNavierStokesVelocityRHS_def (Re : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) :
    cylinderNavierStokesVelocityRHS Re u p =
      fun x ↦
        -TauCeti.PDE.directionalConvection u u x +
          (1 / Re) • Laplacian.laplacian u x - gradient p x := rfl

@[simp, grind =]
theorem cylinderNavierStokesVelocityRHS_apply (Re : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cylinderNavierStokesVelocityRHS Re u p x =
      -TauCeti.PDE.directionalConvection u u x +
        (1 / Re) • Laplacian.laplacian u x - gradient p x := rfl

/-- Infinite-dimensional `ContinuousFullTwin` representation (`Eq. (1)`, `main.tex:188`) of the
2D incompressible Navier–Stokes momentum operator on velocity fields
`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` with parameters `(Re, p)`. -/
@[expose] def cylinderNavierStokesContinuousTwin :
    ContinuousFullTwin
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ℝ × (EuclideanSpace ℝ (Fin 2) → ℝ)) where
  rhs u param := cylinderNavierStokesVelocityRHS param.1 u param.2

theorem cylinderNavierStokesContinuousTwin_def :
    cylinderNavierStokesContinuousTwin =
      ⟨fun u param ↦ cylinderNavierStokesVelocityRHS param.1 u param.2⟩ := rfl

@[simp, grind =]
theorem cylinderNavierStokesContinuousTwin_rhs (Re : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) :
    cylinderNavierStokesContinuousTwin.rhs u (Re, p) =
      cylinderNavierStokesVelocityRHS Re u p := rfl

/-- Every classical cylinder Navier–Stokes solution `(u, p)` evolves pointwise on
`I × cylinderFluidDomain` according to `cylinderNavierStokesContinuousTwin.rhs`. -/
theorem IsCylinderNavierStokesSolution.hasDerivAt_velocity {Re : ℝ} {I : Set ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCylinderNavierStokesSolution Re I u p)
    {t : ℝ} (ht : t ∈ I) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cylinderFluidDomain) :
    HasDerivAt (fun s ↦ u (s, x))
      (cylinderNavierStokesContinuousTwin.rhs (fun y ↦ u (t, y)) (Re, fun y ↦ p (t, y)) x) t := by
  have hns := (TauCeti.PDE.isClassicalNavierStokesOn_iff.mp h.isClassicalNavierStokesOn) t ht
  rcases hns.2.2.2 x hx with ⟨hdiff, heq⟩
  have hderiv :
      deriv (fun s ↦ u (s, x)) t =
        cylinderNavierStokesContinuousTwin.rhs
          (fun y ↦ u (t, y)) (Re, fun y ↦ p (t, y)) x := by
    have hzero :
        deriv (fun s ↦ u (s, x)) t +
          TauCeti.PDE.directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
          (1 / Re) • Laplacian.laplacian (fun y ↦ u (t, y)) x +
          gradient (fun y ↦ p (t, y)) x = 0 := heq
    rw [cylinderNavierStokesContinuousTwin_rhs, cylinderNavierStokesVelocityRHS_apply]
    calc
      deriv (fun s ↦ u (s, x)) t
          = deriv (fun s ↦ u (s, x)) t -
              (deriv (fun s ↦ u (s, x)) t +
                TauCeti.PDE.directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
                (1 / Re) • Laplacian.laplacian (fun y ↦ u (t, y)) x +
                gradient (fun y ↦ p (t, y)) x) := by rw [hzero, sub_zero]
      _ = -TauCeti.PDE.directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x +
            (1 / Re) • Laplacian.laplacian (fun y ↦ u (t, y)) x -
            gradient (fun y ↦ p (t, y)) x := by abel
  rw [← hderiv]
  exact hdiff.hasDerivAt

/-- Infinite-dimensional `ContinuousQoIMap` (`Eq. (3)`, `main.tex:216`) mapping a fluid
velocity–pressure state `(u, p)` and physical flow scales `P` to the Case 1 drag and lift
coefficient vector `(C_D, C_L) ∈ ℝ^2` (`Eq. (28)`, `main.tex:648`). -/
@[expose] def cylinderCase1ContinuousQoI :
    ContinuousQoIMap
      ((EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ×
        (EuclideanSpace ℝ (Fin 2) → ℝ))
      (EuclideanSpace ℝ (Fin 2))
      CylinderFlowParameters where
  eval up P :=
    case1QoIVector P
      (hydrodynamicForce fun x ↦ cauchyStressMatrix P.ν (up.2 x) (fderiv ℝ up.1 x))

theorem cylinderCase1ContinuousQoI_def :
    cylinderCase1ContinuousQoI =
      ⟨fun up P ↦
        case1QoIVector P
          (hydrodynamicForce fun x ↦ cauchyStressMatrix P.ν (up.2 x) (fderiv ℝ up.1 x))⟩ :=
  rfl

@[simp, grind =]
theorem cylinderCase1ContinuousQoI_eval
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) (P : CylinderFlowParameters) :
    cylinderCase1ContinuousQoI.eval (u, p) P =
      case1QoIVector P
        (hydrodynamicForce fun x ↦ cauchyStressMatrix P.ν (p x) (fderiv ℝ u x)) :=
  rfl

/-- On any steady uniform free-stream `(u, p) = ((1, 0)^T, p₀)`, the infinite-dimensional Case 1
continuous QoI map evaluates to zero drag and zero lift `(0, 0)^T`. -/
theorem uniformStream_cylinderCase1ContinuousQoI_eq_zero
    (P : CylinderFlowParameters) (p₀ : ℝ) :
    cylinderCase1ContinuousQoI.eval (fun _ ↦ !₂[1, 0], fun _ ↦ p₀) P = 0 := by
  ext i
  rw [cylinderCase1ContinuousQoI_eval _ _ P]
  fin_cases i <;> simp [hydrodynamicForce_const_pressure_eq_zero]

attribute [nolint defsWithUnderscore]
  CylinderFlowParameters.uInf CylinderFlowParameters.L CylinderFlowParameters.ν
  reynoldsNumber nonDimCylinderFlow benchmarkCylinderFlow100
  cylinderRadius cylinderClosedDisk channelRectangle cylinderFluidDomain
  inletBoundary outletBoundary topBoundary bottomBoundary cylinderSurface
  IsCylinderNavierStokesSolution
  spectralElementCount spectralPolyOrder spectralFullDim spectralTimeStep
  cauchyStressMatrix outwardCircleNormal fluidOutwardNormal cylinderCirclePoint
  hydrodynamicForce dragCoefficient liftCoefficient case1QoIVector
  cylinderNavierStokesVelocityRHS cylinderNavierStokesContinuousTwin cylinderCase1ContinuousQoI

end Papers.arxiv_2510_07549

end
