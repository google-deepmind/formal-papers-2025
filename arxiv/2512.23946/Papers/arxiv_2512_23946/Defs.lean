module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.NavierSlip.Defs
public import Papers.arxiv_2512_23946.SobolevSpaces
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Definitions, Boundary Conditions, and Normal Modes

Core definitions and foundational equivalences for the 2D incompressible Navier–Stokes equations
on the horizontal periodic slab $\Omega = 2\pi L \mathbb{T} \times (-1, 1)$ with Navier-slip
boundary conditions, the linearized normal-mode system, and the fourth-order Orr–Sommerfeld-type
eigenvalue ODE (re-exporting the canonical 1D Sobolev spaces from
`Papers.arxiv_2512_23946.SobolevSpaces`).

## Main declarations

* `Papers.arxiv_2512_23946.slabStrip`, `Papers.arxiv_2512_23946.IsHorizontallyPeriodic`,
  `Papers.arxiv_2512_23946.IsNonlinearNavierSlipSlab`,
  `Papers.arxiv_2512_23946.isNonlinearNavierSlipSlab_zero`,
  `Papers.arxiv_2512_23946.IsLinearizedNavierSlipSlab`,
  `Papers.arxiv_2512_23946.not_isNonlinearNavierSlipSlab_discontinuousVertical`,
  `Papers.arxiv_2512_23946.not_isLinearizedNavierSlipSlab_discontinuousVertical`.
* `Papers.arxiv_2512_23946.IsNormalModeSystemSol`,
  `Papers.arxiv_2512_23946.IsFourthOrderEigenSol`,
  `Papers.arxiv_2512_23946.isNormalModeSystemSol_of_isFourthOrderEigenSol`,
  `Papers.arxiv_2512_23946.isFourthOrderEigenSol_of_isNormalModeSystemSol`,
  `Papers.arxiv_2512_23946.isLinearizedNavierSlipSlab_normalMode`.
* `Papers.arxiv_2512_23946.IsPrintedNormalModeSystemSol`,
  `Papers.arxiv_2512_23946.not_isPrintedNormalModeSystemSol_of_fourthOrder_ne_zero`,
  `Papers.arxiv_2512_23946.counterexample_printedNormalModeSystem`.

## Source correspondence

- Formulation (`Navier-revision.tex`, Eqs. `\eqref{EqMain}`,
  `\eqref{NavierBound}`, `\eqref{EqLinearized}`, `\eqref{NormalMode}`, `\eqref{SystemMode}`,
  `\eqref{BoundMode}`, `\eqref{4thOrderEqPhi}`, `\eqref{BoundOde}`): geometry, PDEs, normal-mode
  reductions, and 2D linearized PDE verification.

## Formalization notes

- In `Navier-revision.tex` (`arXiv:2512.23946v2`, Section 2,
  Eq. `\eqref{SystemMode}`, lines 202–208, and Section 4.1, line 518), the viscous terms are
  printed with minus signs $-\mu(k^2\psi - \psi'')$ and $-\mu(k^2\phi - \phi'')$. Substituting
  `\eqref{NormalMode}` into $\partial_t u + \nabla q - \mu \Delta u = 0$ (`\eqref{EqLinearized}`)
  yields $+\mu(k^2\psi - \psi'')$ and $+\mu(k^2\phi - \phi'')$, proved in
  `IsNormalModeSystemSol`, `pressureProfileOfVertical`,
  `not_isPrintedNormalModeSystemSol_of_fourthOrder_ne_zero`, and
  `counterexample_printedNormalModeSystem`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23946

open MeasureTheory Set InnerProductSpace Laplacian TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Interval Topology

/-! ### 2D slab geometry, Navier-slip boundary conditions, and PDE systems -/

/-- Two-dimensional Euclidean velocity space $\mathbb{R}^2$. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Construct a point $(x_1, x_2) \in \mathbb{R}^2$ in `Vec2`. -/
def mkVec2 (x₁ x₂ : ℝ) : Vec2 := WithLp.toLp 2 ![x₁, x₂]

theorem mkVec2_def (x₁ x₂ : ℝ) : mkVec2 x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := by rfl

@[simp, grind =]
theorem mkVec2_apply_zero (x₁ x₂ : ℝ) : (mkVec2 x₁ x₂) 0 = x₁ := by simp [mkVec2]

@[simp, grind =]
theorem mkVec2_apply_one (x₁ x₂ : ℝ) : (mkVec2 x₁ x₂) 1 = x₂ := by simp [mkVec2]

@[simp]
theorem mkVec2_eta (x : Vec2) : mkVec2 (x 0) (x 1) = x := by ext i; fin_cases i <;> simp

/-- The lifted horizontal slab strip $\mathbb{R} \times (-1, 1) \subset \mathbb{R}^2$. -/
def slabStrip : Set Vec2 := {x : Vec2 | x 1 ∈ Ioo (-1 : ℝ) 1}

@[simp, grind =]
theorem mem_slabStrip_iff {x : Vec2} : x ∈ slabStrip ↔ x 1 ∈ Ioo (-1 : ℝ) 1 := by rfl

theorem isOpen_slabStrip : IsOpen slabStrip :=
  isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

/-- Horizontal $2\pi L$-periodicity in $x_1$. -/
def IsHorizontallyPeriodic {α : Type*} (L : ℝ) (f : Vec2 → α) : Prop :=
  ∀ x₁ x₂ : ℝ, f (mkVec2 (x₁ + 2 * Real.pi * L) x₂) = f (mkVec2 x₁ x₂)

@[simp, grind =]
theorem isHorizontallyPeriodic_iff {α : Type*} {L : ℝ} {f : Vec2 → α} :
    IsHorizontallyPeriodic L f ↔
      ∀ x₁ x₂ : ℝ, f (mkVec2 (x₁ + 2 * Real.pi * L) x₂) = f (mkVec2 x₁ x₂) := by rfl

theorem isHorizontallyPeriodic_const {α : Type*} (L : ℝ) (c : α) :
    IsHorizontallyPeriodic L (fun _ : Vec2 ↦ c) := fun _ _ ↦ rfl

/-- Classical solutions $(u, q)$ to the nonlinear incompressible Navier–Stokes equations on the
horizontal periodic slab with viscosity $\mu$ and slip parameters $\Xi = (\xi_-, \xi_+)$. -/
def IsNonlinearNavierSlipSlab (L μ : ℝ) (Ξ : ℝ × ℝ) (I : Set ℝ)
    (u : ℝ × Vec2 → Vec2) (q : ℝ × Vec2 → ℝ) : Prop :=
  TauCeti.PDE.IsClassicalNavierStokesOn μ 0 I slabStrip u q ∧
  ∀ t ∈ I, ContinuousOn (fun x ↦ u (t, x)) NavierSlip.closedChannelStrip ∧
    NavierSlip.IsNavierSlipVelocity L μ Ξ (fun x ↦ u (t, x)) ∧
    IsHorizontallyPeriodic L (fun x ↦ q (t, x))

@[grind =]
theorem isNonlinearNavierSlipSlab_iff {L μ : ℝ} {Ξ : ℝ × ℝ} {I : Set ℝ}
    {u : ℝ × Vec2 → Vec2} {q : ℝ × Vec2 → ℝ} :
    IsNonlinearNavierSlipSlab L μ Ξ I u q ↔
      TauCeti.PDE.IsClassicalNavierStokesOn μ 0 I slabStrip u q ∧
      ∀ t ∈ I, ContinuousOn (fun x ↦ u (t, x)) NavierSlip.closedChannelStrip ∧
        NavierSlip.IsNavierSlipVelocity L μ Ξ (fun x ↦ u (t, x)) ∧
        IsHorizontallyPeriodic L (fun x ↦ q (t, x)) := by rfl

/-- The trivial equilibrium $(0, 0)$ solves the nonlinear incompressible Navier–Stokes system with
Navier-slip boundary conditions on $\mathbb{R} \times \Omega$. -/
theorem isNonlinearNavierSlipSlab_zero (L μ : ℝ) (Ξ : ℝ × ℝ) :
    IsNonlinearNavierSlipSlab L μ Ξ Set.univ 0 0 := by
  refine ⟨fun t _ ↦ ⟨contDiffOn_const, TauCeti.PDE.isClassicalDivergenceFreeOn_zero slabStrip,
    differentiableOn_const 0, fun x _ ↦ ⟨differentiableAt_const 0, ?_⟩⟩,
    fun _ _ ↦ ⟨continuousOn_const, NavierSlip.isNavierSlipVelocity_iff.2
      ⟨NavierSlip.isHorizPeriodic_iff.2 fun _ _ ↦ rfl, fun _ ↦ ⟨rfl, rfl,
        differentiableAt_const 0, differentiableAt_const 0, by simp, by simp⟩⟩,
      isHorizontallyPeriodic_const L 0⟩⟩
  have hlap : Δ (fun _ : Vec2 ↦ (0 : Vec2)) x = 0 := by simp [TauCeti.laplacian_eq_traceL]
  change deriv (fun _ : ℝ ↦ (0 : Vec2)) t +
      TauCeti.PDE.directionalConvection (0 : Vec2 → Vec2) 0 x -
      μ • Δ (fun _ : Vec2 ↦ (0 : Vec2)) x + ∇ (fun _ : Vec2 ↦ (0 : ℝ)) x = 0
  rw [deriv_const, hlap, smul_zero]; simp [gradient]

/-- Classical solutions $(u, q)$ to the linearized incompressible Navier–Stokes equations around
the trivial steady state on $I \times \Omega$. -/
def IsLinearizedNavierSlipSlab (L μ : ℝ) (Ξ : ℝ × ℝ) (I : Set ℝ)
    (u : ℝ × Vec2 → Vec2) (q : ℝ × Vec2 → ℝ) : Prop :=
  ∀ t ∈ I,
    ContDiffOn ℝ 2 (fun x ↦ u (t, x)) slabStrip ∧
    TauCeti.PDE.IsClassicalDivergenceFreeOn slabStrip (fun x ↦ u (t, x)) ∧
    DifferentiableOn ℝ (fun x ↦ q (t, x)) slabStrip ∧
    (ContinuousOn (fun x ↦ u (t, x)) NavierSlip.closedChannelStrip ∧
      NavierSlip.IsNavierSlipVelocity L μ Ξ (fun x ↦ u (t, x))) ∧
    IsHorizontallyPeriodic L (fun x ↦ q (t, x)) ∧
    ∀ x ∈ slabStrip,
      DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
      deriv (fun s ↦ u (s, x)) t + ∇ (fun y ↦ q (t, y)) x - μ • laplacian (fun y ↦ u (t, y)) x = 0

@[grind =]
theorem isLinearizedNavierSlipSlab_iff {L μ : ℝ} {Ξ : ℝ × ℝ} {I : Set ℝ}
    {u : ℝ × Vec2 → Vec2} {q : ℝ × Vec2 → ℝ} :
    IsLinearizedNavierSlipSlab L μ Ξ I u q ↔ ∀ t ∈ I,
      ContDiffOn ℝ 2 (fun x ↦ u (t, x)) slabStrip ∧
      TauCeti.PDE.IsClassicalDivergenceFreeOn slabStrip (fun x ↦ u (t, x)) ∧
      DifferentiableOn ℝ (fun x ↦ q (t, x)) slabStrip ∧
      (ContinuousOn (fun x ↦ u (t, x)) NavierSlip.closedChannelStrip ∧
        NavierSlip.IsNavierSlipVelocity L μ Ξ (fun x ↦ u (t, x))) ∧
      IsHorizontallyPeriodic L (fun x ↦ q (t, x)) ∧ ∀ x ∈ slabStrip,
        DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
        deriv (fun s ↦ u (s, x)) t + ∇ (fun y ↦ q (t, y)) x -
          μ • laplacian (fun y ↦ u (t, y)) x = 0 := by rfl

private lemma not_continuousOn_discontinuousVertical :
    ¬ ContinuousOn (Set.indicator slabStrip fun _ : Vec2 ↦ mkVec2 0 1)
      NavierSlip.closedChannelStrip := by
  intro hc
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousOn_iff.1 hc (mkVec2 0 1)
    (NavierSlip.mem_closedChannelStrip_iff.2 (by simp)) (1 / 2) (by norm_num)
  let y : ℝ := 1 - min (δ / 2) 1
  have hy : y ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [min_le_right (δ / 2) 1], by linarith [lt_min (half_pos hδ) zero_lt_one]⟩
  have hval := hb (mkVec2 0 y)
    (NavierSlip.mem_closedChannelStrip_iff.2 (by simpa using ⟨hy.1.le, hy.2.le⟩))
    (by rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        simpa [y, Real.sqrt_sq (le_min (half_pos hδ).le zero_le_one)] using Or.inl hδ)
  have h1 : mkVec2 0 y ∈ slabStrip := by simp [mem_slabStrip_iff, hy]
  simp [h1, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hval; norm_num at hval

/-- Discontinuous vertical flow failing `IsNonlinearNavierSlipSlab` at `mkVec2 0 1`. -/
theorem not_isNonlinearNavierSlipSlab_discontinuousVertical (L μ : ℝ) (Ξ : ℝ × ℝ) :
    ¬ IsNonlinearNavierSlipSlab L μ Ξ Set.univ
      (fun p : ℝ × Vec2 ↦ Set.indicator slabStrip (fun _ ↦ mkVec2 0 (Real.exp p.1)) p.2)
      (fun p : ℝ × Vec2 ↦ -(Real.exp p.1 * p.2 1)) := fun h ↦
  not_continuousOn_discontinuousVertical (by simpa using (h.2 0 (mem_univ 0)).1)

/-- Discontinuous vertical flow failing `IsLinearizedNavierSlipSlab` at `mkVec2 0 1`. -/
theorem not_isLinearizedNavierSlipSlab_discontinuousVertical (L μ : ℝ) (Ξ : ℝ × ℝ) :
    ¬ IsLinearizedNavierSlipSlab L μ Ξ Set.univ
      (fun p : ℝ × Vec2 ↦ Set.indicator slabStrip (fun _ ↦ mkVec2 0 (Real.exp p.1)) p.2)
      (fun p : ℝ × Vec2 ↦ -(Real.exp p.1 * p.2 1)) := fun h ↦
  not_continuousOn_discontinuousVertical (by simpa using (h 0 (mem_univ 0)).2.2.2.1.1)

/-! ### Normal-mode ansatz, fourth-order eigenvalue ODE, and 2D PDE verification -/

/-- Normal-mode velocity field $(u_1, u_2)(t, x_1, x_2) = e^{\lambda t}(\sin(k x_1)\psi(x_2),
\cos(k x_1)\phi(x_2))$. -/
def normalModeVelocity (k lam : ℝ) (ϕ ψ : ℝ → ℝ) (t : ℝ) (x : Vec2) : Vec2 :=
  mkVec2 (Real.exp (lam * t) * Real.sin (k * x 0) * ψ (x 1))
    (Real.exp (lam * t) * Real.cos (k * x 0) * ϕ (x 1))

@[simp, grind =]
theorem normalModeVelocity_apply_zero (k lam : ℝ) (ϕ ψ : ℝ → ℝ) (t : ℝ) (x : Vec2) :
    normalModeVelocity k lam ϕ ψ t x 0 = Real.exp (lam * t) * Real.sin (k * x 0) * ψ (x 1) := by
  simp [normalModeVelocity]

@[simp, grind =]
theorem normalModeVelocity_apply_one (k lam : ℝ) (ϕ ψ : ℝ → ℝ) (t : ℝ) (x : Vec2) :
    normalModeVelocity k lam ϕ ψ t x 1 = Real.exp (lam * t) * Real.cos (k * x 0) * ϕ (x 1) := by
  simp [normalModeVelocity]

/-- Normal-mode pressure field $q(t, x_1, x_2) = e^{\lambda t}\cos(k x_1)\pi(x_2)$. -/
def normalModePressure (k lam : ℝ) (piProf : ℝ → ℝ) (t : ℝ) (x : Vec2) : ℝ :=
  Real.exp (lam * t) * Real.cos (k * x 0) * piProf (x 1)

@[simp, grind =]
theorem normalModePressure_apply (k lam : ℝ) (piProf : ℝ → ℝ) (t : ℝ) (x : Vec2) :
    normalModePressure k lam piProf t x =
      Real.exp (lam * t) * Real.cos (k * x 0) * piProf (x 1) := by rfl

/-- Coupled ODE system for normal-mode profiles $(\phi, \psi, \pi)$ on $[-1, 1]$ with Navier-slip
boundary conditions. -/
def IsNormalModeSystemSol (k μ lam : ℝ) (Ξ : ℝ × ℝ) (ϕ ψ piProf : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 ϕ ∧ ContDiff ℝ 2 ψ ∧ ContDiff ℝ 1 piProf ∧
  (∀ y ∈ Icc (-1 : ℝ) 1,
    lam * ψ y - k * piProf y + μ * (k ^ 2 * ψ y - deriv (deriv ψ) y) = 0 ∧
    lam * ϕ y + deriv piProf y + μ * (k ^ 2 * ϕ y - deriv (deriv ϕ) y) = 0 ∧
    k * ψ y + deriv ϕ y = 0) ∧
  ϕ 1 = 0 ∧ ϕ (-1) = 0 ∧ μ * deriv ψ 1 = Ξ.2 * ψ 1 ∧ μ * deriv ψ (-1) = -Ξ.1 * ψ (-1)

@[grind =]
theorem isNormalModeSystemSol_iff {k μ lam : ℝ} {Ξ : ℝ × ℝ} {ϕ ψ piProf : ℝ → ℝ} :
    IsNormalModeSystemSol k μ lam Ξ ϕ ψ piProf ↔
      ContDiff ℝ 3 ϕ ∧ ContDiff ℝ 2 ψ ∧ ContDiff ℝ 1 piProf ∧
      (∀ y ∈ Icc (-1 : ℝ) 1,
        lam * ψ y - k * piProf y + μ * (k ^ 2 * ψ y - deriv (deriv ψ) y) = 0 ∧
        lam * ϕ y + deriv piProf y + μ * (k ^ 2 * ϕ y - deriv (deriv ϕ) y) = 0 ∧
        k * ψ y + deriv ϕ y = 0) ∧
      ϕ 1 = 0 ∧ ϕ (-1) = 0 ∧ μ * deriv ψ 1 = Ξ.2 * ψ 1 ∧ μ * deriv ψ (-1) = -Ξ.1 * ψ (-1) := by
  rfl

/-- Fourth-order eigenvalue ODE for the vertical velocity profile $\phi$ on $[-1, 1]$ with
Navier-slip boundary conditions. -/
def IsFourthOrderEigenSol (k μ lam : ℝ) (Ξ : ℝ × ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 4 ϕ ∧
  (∀ y ∈ Icc (-1 : ℝ) 1,
    lam * (k ^ 2 * ϕ y - deriv (deriv ϕ) y) +
      μ * (deriv (deriv (deriv (deriv ϕ))) y - 2 * k ^ 2 * deriv (deriv ϕ) y + k ^ 4 * ϕ y) = 0) ∧
  ϕ 1 = 0 ∧ ϕ (-1) = 0 ∧
  μ * deriv (deriv ϕ) 1 = Ξ.2 * deriv ϕ 1 ∧ μ * deriv (deriv ϕ) (-1) = -Ξ.1 * deriv ϕ (-1)

@[grind =]
theorem isFourthOrderEigenSol_iff {k μ lam : ℝ} {Ξ : ℝ × ℝ} {ϕ : ℝ → ℝ} :
    IsFourthOrderEigenSol k μ lam Ξ ϕ ↔
      ContDiff ℝ 4 ϕ ∧
      (∀ y ∈ Icc (-1 : ℝ) 1,
        lam * (k ^ 2 * ϕ y - deriv (deriv ϕ) y) +
          μ * (deriv (deriv (deriv (deriv ϕ))) y - 2 * k ^ 2 * deriv (deriv ϕ) y +
            k ^ 4 * ϕ y) = 0) ∧
      ϕ 1 = 0 ∧ ϕ (-1) = 0 ∧
      μ * deriv (deriv ϕ) 1 = Ξ.2 * deriv ϕ 1 ∧ μ * deriv (deriv ϕ) (-1) = -Ξ.1 * deriv ϕ (-1) := by
  rfl

/-- Horizontal velocity profile $\psi = -\phi'/k$ induced by a vertical mode $\phi$ ($k \ne 0$). -/
def horizontalProfileOfVertical (k : ℝ) (ϕ : ℝ → ℝ) (y : ℝ) : ℝ := -deriv ϕ y / k

@[simp, grind =]
theorem horizontalProfileOfVertical_apply (k : ℝ) (ϕ : ℝ → ℝ) (y : ℝ) :
    horizontalProfileOfVertical k ϕ y = -deriv ϕ y / k := by rfl

/-- Pressure profile $\pi = \frac{1}{k}(\lambda\psi + \mu(k^2\psi - \psi''))$ induced by $\phi$. -/
def pressureProfileOfVertical (k μ lam : ℝ) (ϕ : ℝ → ℝ) (y : ℝ) : ℝ :=
  let ψ := horizontalProfileOfVertical k ϕ
  (lam * ψ y + μ * (k ^ 2 * ψ y - deriv (deriv ψ) y)) / k

@[simp, grind =]
theorem pressureProfileOfVertical_apply (k μ lam : ℝ) (ϕ : ℝ → ℝ) (y : ℝ) :
    pressureProfileOfVertical k μ lam ϕ y =
      (lam * horizontalProfileOfVertical k ϕ y +
        μ * (k ^ 2 * horizontalProfileOfVertical k ϕ y -
          deriv (deriv (horizontalProfileOfVertical k ϕ)) y)) / k := by rfl

/-- Reduction from the fourth-order eigenvalue ODE for $\phi$ to the coupled normal-mode ODE
system when $k \ne 0$. -/
theorem isNormalModeSystemSol_of_isFourthOrderEigenSol {k μ lam : ℝ} {Ξ : ℝ × ℝ} {ϕ : ℝ → ℝ}
    (hk : k ≠ 0) (hϕ : IsFourthOrderEigenSol k μ lam Ξ ϕ) :
    IsNormalModeSystemSol k μ lam Ξ ϕ
      (horizontalProfileOfVertical k ϕ) (pressureProfileOfVertical k μ lam ϕ) := by
  rcases hϕ with ⟨hC4, hODE, h1, hm1, hbc1, hbcm1⟩
  have hC3_d1 : ContDiff ℝ 3 (deriv ϕ) := hC4.deriv' (n := 3)
  have hC2_d2 : ContDiff ℝ 2 (deriv (deriv ϕ)) := hC3_d1.deriv' (n := 2)
  have hC1_d3 : ContDiff ℝ 1 (deriv (deriv (deriv ϕ))) := hC2_d2.deriv' (n := 1)
  have hψ_eq : horizontalProfileOfVertical k ϕ = fun y ↦ (-k⁻¹) * deriv ϕ y := by
    ext y; simp [horizontalProfileOfVertical, div_eq_mul_inv]; ring
  have hC3_ψ : ContDiff ℝ 3 (horizontalProfileOfVertical k ϕ) := by
    rw [hψ_eq]; exact contDiff_const.mul hC3_d1
  have hC2_ψ : ContDiff ℝ 2 (horizontalProfileOfVertical k ϕ) := hC3_ψ.of_le (by decide)
  have hdψ : deriv (horizontalProfileOfVertical k ϕ) = fun y ↦ (-k⁻¹) * deriv (deriv ϕ) y := by
    ext y; rw [hψ_eq]; exact deriv_const_mul (-k⁻¹) (hC3_d1.differentiable (by decide) y)
  have hd2ψ : deriv (deriv (horizontalProfileOfVertical k ϕ)) =
      fun y ↦ (-k⁻¹) * deriv (deriv (deriv ϕ)) y := by
    ext y; rw [hdψ]; exact deriv_const_mul (-k⁻¹) (hC2_d2.differentiable (by decide) y)
  have hd3ψ : deriv (deriv (deriv (horizontalProfileOfVertical k ϕ))) =
      fun y ↦ (-k⁻¹) * deriv (deriv (deriv (deriv ϕ))) y := by
    ext y; rw [hd2ψ]; exact deriv_const_mul (-k⁻¹) (hC1_d3.differentiable (by decide) y)
  have hπ_eq : pressureProfileOfVertical k μ lam ϕ =
      fun y ↦ k⁻¹ * (lam * horizontalProfileOfVertical k ϕ y +
        μ * (k ^ 2 * horizontalProfileOfVertical k ϕ y -
          deriv (deriv (horizontalProfileOfVertical k ϕ)) y)) := by
    ext y; simp [pressureProfileOfVertical, div_eq_mul_inv, mul_comm]
  have hC1_π : ContDiff ℝ 1 (pressureProfileOfVertical k μ lam ϕ) := by
    rw [hπ_eq]
    refine contDiff_const.mul ((contDiff_const.mul (hC3_ψ.of_le (by decide))).add ?_)
    refine contDiff_const.mul ((contDiff_const.mul (hC3_ψ.of_le (by decide))).sub ?_)
    rw [hd2ψ]; exact contDiff_const.mul hC1_d3
  refine ⟨hC4.of_le (by decide), hC2_ψ, hC1_π, ?_, h1, hm1, ?_, ?_⟩
  · intro y hy
    refine ⟨by simp only [pressureProfileOfVertical]; field_simp [hk]; ring, ?_,
      by simp only [horizontalProfileOfVertical]; field_simp [hk]; ring⟩
    have hd_ψy := (hC2_ψ.differentiable (by decide) y).hasDerivAt
    have hd_d2ψy : HasDerivAt (deriv (deriv (horizontalProfileOfVertical k ϕ)))
        (deriv (deriv (deriv (horizontalProfileOfVertical k ϕ))) y) y := by
      have hdiff : DifferentiableAt ℝ (deriv (deriv (horizontalProfileOfVertical k ϕ))) y := by
        rw [hd2ψ]; exact (hC1_d3.differentiable (by decide) y).const_mul (-k⁻¹)
      exact hdiff.hasDerivAt
    have hdπ : deriv (pressureProfileOfVertical k μ lam ϕ) y =
        k⁻¹ * (lam * deriv (horizontalProfileOfVertical k ϕ) y +
          μ * (k ^ 2 * deriv (horizontalProfileOfVertical k ϕ) y -
            deriv (deriv (deriv (horizontalProfileOfVertical k ϕ))) y)) := by
      rw [hπ_eq]
      exact (((hd_ψy.const_mul lam).add
        (((hd_ψy.const_mul (k ^ 2)).sub hd_d2ψy).const_mul μ)).const_mul k⁻¹).deriv
    rw [hdπ, congrFun hdψ y, congrFun hd3ψ y]
    have hode_y := hODE y hy
    calc lam * ϕ y + k⁻¹ * (lam * (-k⁻¹ * deriv (deriv ϕ) y) +
            μ * (k ^ 2 * (-k⁻¹ * deriv (deriv ϕ) y) - -k⁻¹ * deriv (deriv (deriv (deriv ϕ))) y)) +
          μ * (k ^ 2 * ϕ y - deriv (deriv ϕ) y)
      _ = (k ^ 2)⁻¹ * (lam * (k ^ 2 * ϕ y - deriv (deriv ϕ) y) +
            μ * (deriv (deriv (deriv (deriv ϕ))) y -
              2 * k ^ 2 * deriv (deriv ϕ) y + k ^ 4 * ϕ y)) := by field_simp [hk]; ring
      _ = 0 := by rw [hode_y, mul_zero]
  · rw [hdψ]; simp only [horizontalProfileOfVertical]
    calc μ * (-k⁻¹ * deriv (deriv ϕ) 1) = -k⁻¹ * (μ * deriv (deriv ϕ) 1) := by ring
      _ = -k⁻¹ * (Ξ.2 * deriv ϕ 1) := by rw [hbc1]
      _ = Ξ.2 * (-deriv ϕ 1 / k) := by field_simp [hk]
  · rw [hdψ]; simp only [horizontalProfileOfVertical]
    calc μ * (-k⁻¹ * deriv (deriv ϕ) (-1)) = -k⁻¹ * (μ * deriv (deriv ϕ) (-1)) := by ring
      _ = -k⁻¹ * (-Ξ.1 * deriv ϕ (-1)) := by rw [hbcm1]
      _ = -Ξ.1 * (-deriv ϕ (-1) / k) := by field_simp [hk]

private lemma deriv_eq_zero_on_Icc_of_eq_zero {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (h0 : ∀ y ∈ Icc (-1 : ℝ) 1, f y = 0) :
    ∀ y ∈ Icc (-1 : ℝ) 1, deriv f y = 0 := by
  have hopen : EqOn (deriv f) (fun _ ↦ 0) (Ioo (-1 : ℝ) 1) := fun y hy ↦ by
    have hev : f =ᶠ[𝓝 y] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦ h0 z (Ioo_subset_Icc_self hz)
    rw [hev.deriv_eq, deriv_const]
  have hclos := hopen.of_subset_closure (hf.continuous_deriv le_rfl).continuousOn
    continuousOn_const subset_closure subset_rfl
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hclos
  exact fun y hy ↦ hclos hy

private lemma fourthOrder_ode_of_normalMode_odes (k μ lam : ℝ) {ϕ ψ piProf : ℝ → ℝ}
    (hϕ : ContDiff ℝ 4 ϕ) (hψ : ContDiff ℝ 3 ψ) (hπ : ContDiff ℝ 1 piProf)
    (hODE : ∀ y ∈ Icc (-1 : ℝ) 1,
      lam * ψ y - k * piProf y + μ * (k ^ 2 * ψ y - deriv (deriv ψ) y) = 0 ∧
      lam * ϕ y + deriv piProf y + μ * (k ^ 2 * ϕ y - deriv (deriv ϕ) y) = 0 ∧
      k * ψ y + deriv ϕ y = 0) :
    (∀ y ∈ Icc (-1 : ℝ) 1, k * deriv ψ y + deriv (deriv ϕ) y = 0) ∧
    (∀ y ∈ Icc (-1 : ℝ) 1,
      lam * (k ^ 2 * ϕ y - deriv (deriv ϕ) y) +
        μ * (deriv (deriv (deriv (deriv ϕ))) y - 2 * k ^ 2 * deriv (deriv ϕ) y + k ^ 4 * ϕ y) =
          0) := by
  have hd1ϕ : ContDiff ℝ 3 (deriv ϕ) := hϕ.deriv' (n := 3)
  have hd2ϕ : ContDiff ℝ 2 (deriv (deriv ϕ)) := hd1ϕ.deriv' (n := 2)
  have hd3ϕ : ContDiff ℝ 1 (deriv (deriv (deriv ϕ))) := hd2ϕ.deriv' (n := 1)
  have hd1ψ : ContDiff ℝ 2 (deriv ψ) := hψ.deriv' (n := 2)
  have hd2ψ : ContDiff ℝ 1 (deriv (deriv ψ)) := hd1ψ.deriv' (n := 1)
  have hdiv1 : ∀ y ∈ Icc (-1 : ℝ) 1, k * deriv ψ y + deriv (deriv ϕ) y = 0 := fun y hy ↦ by
    have hz := deriv_eq_zero_on_Icc_of_eq_zero
      (((contDiff_const.mul hψ).add hd1ϕ).of_le (by decide)) (fun z hz ↦ (hODE z hz).2.2) y hy
    have hd := (((hψ.differentiable (by decide) y).hasDerivAt.const_mul k).add
      (hd1ϕ.differentiable (by decide) y).hasDerivAt).deriv
    change deriv (fun x ↦ k * ψ x + deriv ϕ x) y = _ at hd
    rwa [hd] at hz
  have hdiv2 : ∀ y ∈ Icc (-1 : ℝ) 1, k * deriv (deriv ψ) y + deriv (deriv (deriv ϕ)) y = 0 :=
    fun y hy ↦ by
      have hz := deriv_eq_zero_on_Icc_of_eq_zero
        (((contDiff_const.mul hd1ψ).add hd2ϕ).of_le (by decide)) hdiv1 y hy
      have hd := (((hd1ψ.differentiable (by decide) y).hasDerivAt.const_mul k).add
        (hd2ϕ.differentiable (by decide) y).hasDerivAt).deriv
      change deriv (fun x ↦ k * deriv ψ x + deriv (deriv ϕ) x) y = _ at hd
      rwa [hd] at hz
  have hdiv3 : ∀ y ∈ Icc (-1 : ℝ) 1,
      k * deriv (deriv (deriv ψ)) y + deriv (deriv (deriv (deriv ϕ))) y = 0 := fun y hy ↦ by
    have hz := deriv_eq_zero_on_Icc_of_eq_zero ((contDiff_const.mul hd2ψ).add hd3ϕ) hdiv2 y hy
    have hd := (((hd2ψ.differentiable one_ne_zero y).hasDerivAt.const_mul k).add
      (hd3ϕ.differentiable one_ne_zero y).hasDerivAt).deriv
    change deriv (fun x ↦ k * deriv (deriv ψ) x + deriv (deriv (deriv ϕ)) x) y = _ at hd
    rwa [hd] at hz
  refine ⟨hdiv1, fun y hy ↦ ?_⟩
  have hg1_cd : ContDiff ℝ 1
      (fun z ↦ lam * ψ z - k * piProf z + μ * (k ^ 2 * ψ z - deriv (deriv ψ) z)) :=
    (((contDiff_const.mul (hψ.of_le (by decide))).sub (contDiff_const.mul hπ)).add
      (contDiff_const.mul ((contDiff_const.mul (hψ.of_le (by decide))).sub hd2ψ)))
  have hz1 := deriv_eq_zero_on_Icc_of_eq_zero hg1_cd (fun z hz ↦ (hODE z hz).1) y hy
  have hd_ψ := (hψ.differentiable (by decide) y).hasDerivAt
  have hd_π := (hπ.differentiable one_ne_zero y).hasDerivAt
  have hd_d2ψ := (hd2ψ.differentiable one_ne_zero y).hasDerivAt
  have hd1_eq := (((hd_ψ.const_mul lam).sub (hd_π.const_mul k)).add
    (((hd_ψ.const_mul (k ^ 2)).sub hd_d2ψ).const_mul μ)).deriv
  change deriv (fun z ↦ lam * ψ z - k * piProf z + μ * (k ^ 2 * ψ z - deriv (deriv ψ) z)) y = _
    at hd1_eq
  rw [hd1_eq] at hz1
  linear_combination k * hz1 + k ^ 2 * (hODE y hy).2.1 - (lam + μ * k ^ 2) * hdiv1 y hy +
    μ * hdiv3 y hy

/-- Converse reduction: any smooth solution $(\phi, \psi, \pi)$ of the normal-mode ODE system with
$\phi \in C^4$ and $\psi \in C^3$ satisfies `IsFourthOrderEigenSol`. -/
theorem isFourthOrderEigenSol_of_isNormalModeSystemSol {k μ lam : ℝ} {Ξ : ℝ × ℝ}
    {ϕ ψ piProf : ℝ → ℝ} (hϕ : ContDiff ℝ 4 ϕ) (hψ : ContDiff ℝ 3 ψ)
    (hSys : IsNormalModeSystemSol k μ lam Ξ ϕ ψ piProf) :
    IsFourthOrderEigenSol k μ lam Ξ ϕ := by
  rcases hSys with ⟨_, _, hC1π, hODE, h1, hm1, hbc1, hbcm1⟩
  rcases fourthOrder_ode_of_normalMode_odes k μ lam hϕ hψ hC1π hODE with ⟨hdiv1, h4⟩
  refine ⟨hϕ, h4, h1, hm1, ?_, ?_⟩
  · linear_combination μ * hdiv1 1 (by norm_num) - Ξ.2 * (hODE 1 (by norm_num)).2.2 - k * hbc1
  · linear_combination μ * hdiv1 (-1) (by norm_num) + Ξ.1 * (hODE (-1) (by norm_num)).2.2 -
      k * hbcm1

private lemma hasFDerivAt_separable_scalar {a b : ℝ → ℝ} {a' b' : ℝ} (x : Vec2)
    (ha : HasDerivAt a a' (x 0)) (hb : HasDerivAt b b' (x 1)) :
    HasFDerivAt (fun y : Vec2 ↦ a (y 0) * b (y 1))
      ((a' * b (x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (a (x 0) * b') • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have ha' : HasFDerivAt (fun y : Vec2 ↦ a (y 0))
      (a' • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    ha.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hb' : HasFDerivAt (fun y : Vec2 ↦ b (y 1))
      (b' • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    hb.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  refine (ha'.mul hb').congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, smul_eq_mul]
  change a (x 0) * (b' * v 1) + b (x 1) * (a' * v 0) = a' * b (x 1) * v 0 + a (x 0) * b' * v 1
  ring

private lemma gradient_separable_scalar {a b : ℝ → ℝ} {a' b' : ℝ} (x : Vec2)
    (ha : HasDerivAt a a' (x 0)) (hb : HasDerivAt b b' (x 1)) :
    ∇ (fun y : Vec2 ↦ a (y 0) * b (y 1)) x = mkVec2 (a' * b (x 1)) (a (x 0) * b') := by
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, (hasFDerivAt_separable_scalar x ha hb).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two, star_trivial, mkVec2_apply_zero, mkVec2_apply_one]
  change a' * b (x 1) * v 0 + a (x 0) * b' * v 1 = v 0 * (a' * b (x 1)) + v 1 * (a (x 0) * b')
  ring

private lemma laplacian_separable_scalar {a b : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (x : Vec2) :
    Δ (fun y : Vec2 ↦ a (y 0) * b (y 1)) x =
      deriv (deriv a) (x 0) * b (x 1) + a (x 0) * deriv (deriv b) (x 1) := by
  let p₀ : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp0_grad : ∀ z : Vec2, ∇ (⇑p₀) z = mkVec2 1 0 := fun z ↦ by
    apply ext_inner_right ℝ; intro v; rw [inner_gradient_left, p₀.fderiv]
    simp [p₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hp1_grad : ∀ z : Vec2, ∇ (⇑p₁) z = mkVec2 0 1 := fun z ↦ by
    apply ext_inner_right ℝ; intro v; rw [inner_gradient_left, p₁.fderiv]
    simp [p₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hp0_lap : Δ (⇑p₀) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (⇑p₀) = fun _ ↦ p₀ from funext fun _ ↦ p₀.fderiv,
      fderiv_const_apply, map_zero]
  have hp1_lap : Δ (⇑p₁) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (⇑p₁) = fun _ ↦ p₁ from funext fun _ ↦ p₁.fderiv,
      fderiv_const_apply, map_zero]
  have ha_lap : Δ (a ∘ ⇑p₀) x = deriv (deriv a) (x 0) := by
    rw [ContDiffAt.laplacian_comp ha.contDiffAt p₀.contDiff.contDiffAt, hp0_grad, hp0_lap,
      show ‖mkVec2 1 0‖ ^ 2 = 1 by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp]
    simp [p₀]
  have hb_lap : Δ (b ∘ ⇑p₁) x = deriv (deriv b) (x 1) := by
    rw [ContDiffAt.laplacian_comp hb.contDiffAt p₁.contDiff.contDiffAt, hp1_grad, hp1_lap,
      show ‖mkVec2 0 1‖ ^ 2 = 1 by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp]
    simp [p₁]
  have hga : ∇ (a ∘ ⇑p₀) x = mkVec2 (deriv a (x 0)) 0 := by
    have h1 := gradient_separable_scalar (b := fun _ ↦ 1) x
      (ha.differentiable (by decide) (x 0)).hasDerivAt (hasDerivAt_const (x 1) 1)
    simp only [mul_one, mul_zero] at h1; exact h1
  have hgb : ∇ (b ∘ ⇑p₁) x = mkVec2 0 (deriv b (x 1)) := by
    have h1 := gradient_separable_scalar (a := fun _ ↦ 1) x
      (hasDerivAt_const (x 0) 1) (hb.differentiable (by decide) (x 1)).hasDerivAt
    simp only [zero_mul, one_mul] at h1; exact h1
  have horth : ⟪∇ (a ∘ ⇑p₀) x, ∇ (b ∘ ⇑p₁) x⟫_ℝ = 0 := by
    rw [hga, hgb]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hmul := ContDiffAt.laplacian_fun_mul (x := x)
    (ha.comp p₀.contDiff).contDiffAt (hb.comp p₁.contDiff).contDiffAt
  change Δ (fun y : Vec2 ↦ (a ∘ ⇑p₀) y * (b ∘ ⇑p₁) y) x = _
  rw [hmul, ha_lap, hb_lap, horth]; simp [p₀, p₁]; ring

private lemma mkVec2_eq_smul_add (x₁ x₂ : ℝ) :
    mkVec2 x₁ x₂ = x₁ • EuclideanSpace.single 0 1 + x₂ • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

private lemma laplacian_mkVec2 {f₀ f₁ : Vec2 → ℝ} (hf₀ : ContDiff ℝ 2 f₀) (hf₁ : ContDiff ℝ 2 f₁)
    (x : Vec2) :
    Δ (fun y : Vec2 ↦ mkVec2 (f₀ y) (f₁ y)) x = mkVec2 (Δ f₀ x) (Δ f₁ x) := by
  let e₀ : Vec2 := EuclideanSpace.single 0 1
  let e₁ : Vec2 := EuclideanSpace.single 1 1
  have hfun : (fun y : Vec2 ↦ mkVec2 (f₀ y) (f₁ y)) =
      (fun y : Vec2 ↦ f₀ y • e₀) + (fun y : Vec2 ↦ f₁ y • e₁) := by
    ext y i; rw [mkVec2_eq_smul_add]; rfl
  have hsmul : ∀ (f : Vec2 → ℝ) (hf : ContDiff ℝ 2 f) (c : Vec2),
      Δ (fun y : Vec2 ↦ f y • c) x = Δ f x • c := fun f hf c ↦ by
    rw [ContDiffAt.laplacian_fun_smul hf.contDiffAt contDiffAt_const]
    have hf0 : fderiv ℝ (fun _ : Vec2 ↦ c) = fun _ ↦ 0 := funext fun _ ↦ fderiv_const_apply c
    have hlap_c : Δ (fun _ : Vec2 ↦ c) x = 0 := by
      rw [TauCeti.laplacian_eq_traceL, hf0, fderiv_const_apply, map_zero]
    rw [hlap_c, fderiv_const_apply, zero_apply]; simp
  have hd1_0 : ContDiff ℝ 1 (fderiv ℝ (fun y : Vec2 ↦ f₀ y • e₀)) :=
    (hf₀.smul contDiff_const).fderiv_right le_rfl
  have hd1_1 : ContDiff ℝ 1 (fderiv ℝ (fun y : Vec2 ↦ f₁ y • e₁)) :=
    (hf₁.smul contDiff_const).fderiv_right le_rfl
  have hfderiv_sum : fderiv ℝ ((fun y : Vec2 ↦ f₀ y • e₀) + (fun y : Vec2 ↦ f₁ y • e₁)) =
      fderiv ℝ (fun y : Vec2 ↦ f₀ y • e₀) + fderiv ℝ (fun y : Vec2 ↦ f₁ y • e₁) :=
    funext fun y ↦ fderiv_add
      ((hf₀.smul contDiff_const).differentiable (by decide) y)
      ((hf₁.smul contDiff_const).differentiable (by decide) y)
  rw [hfun, TauCeti.laplacian_eq_traceL, hfderiv_sum,
    fderiv_add (hd1_0.differentiable one_ne_zero x) (hd1_1.differentiable one_ne_zero x),
    map_add, ← TauCeti.laplacian_eq_traceL, ← TauCeti.laplacian_eq_traceL,
    hsmul f₀ hf₀ e₀, hsmul f₁ hf₁ e₁, ← mkVec2_eq_smul_add]

private lemma mkVec2_lin_eq_zero {a₁ a₂ b₁ b₂ c₁ c₂ s c : ℝ}
    (h0 : s * a₁ + b₁ - c * c₁ = 0) (h1 : s * a₂ + b₂ - c * c₂ = 0) :
    s • mkVec2 a₁ a₂ + mkVec2 b₁ b₂ - c • mkVec2 c₁ c₂ = 0 := by
  ext i; fin_cases i
  · simpa [mkVec2] using h0
  · simpa [mkVec2] using h1

/-- Every solution $(\phi, \psi, \pi)$ of `IsNormalModeSystemSol` at wavenumber $k = n / L$
($L > 0$, $n \in \mathbb{Z}$) generates a classical solution `(normalModeVelocity,
normalModePressure)` of the 2D linearized Navier–Stokes equations with Navier-slip boundary
conditions on $\mathbb{R} \times \Omega$. -/
theorem isLinearizedNavierSlipSlab_normalMode {L μ lam : ℝ} {Ξ : ℝ × ℝ} {ϕ ψ piProf : ℝ → ℝ}
    (hL : 0 < L) (n : ℤ) (hSys : IsNormalModeSystemSol ((n : ℝ) / L) μ lam Ξ ϕ ψ piProf) :
    IsLinearizedNavierSlipSlab L μ Ξ Set.univ
      (fun p : ℝ × Vec2 ↦ normalModeVelocity ((n : ℝ) / L) lam ϕ ψ p.1 p.2)
      (fun p : ℝ × Vec2 ↦ normalModePressure ((n : ℝ) / L) lam piProf p.1 p.2) := by
  set k : ℝ := (n : ℝ) / L
  rcases hSys with ⟨hC3ϕ, hC2ψ, hC1π, hODE, hϕ1, hϕm1, hbc1, hbcm1⟩
  have hC2ϕ : ContDiff ℝ 2 ϕ := hC3ϕ.of_le (by decide)
  let p₀ : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hper_sin : ∀ x₁ : ℝ, Real.sin (k * (x₁ + 2 * Real.pi * L)) = Real.sin (k * x₁) := fun x₁ ↦ by
    rw [show k * (x₁ + 2 * Real.pi * L) = k * x₁ + n * (2 * Real.pi) by dsimp [k]; field_simp]
    exact Real.sin_add_int_mul_two_pi (k * x₁) n
  have hper_cos : ∀ x₁ : ℝ, Real.cos (k * (x₁ + 2 * Real.pi * L)) = Real.cos (k * x₁) := fun x₁ ↦ by
    rw [show k * (x₁ + 2 * Real.pi * L) = k * x₁ + n * (2 * Real.pi) by dsimp [k]; field_simp]
    exact Real.cos_add_int_mul_two_pi (k * x₁) n
  clear_value k
  intro t _
  set E := Real.exp (lam * t)
  let a₀ : ℝ → ℝ := fun s ↦ E * Real.sin (k * s)
  let a₁ : ℝ → ℝ := fun s ↦ E * Real.cos (k * s)
  have ha₀_cd : ContDiff ℝ 2 a₀ :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have ha₁_cd : ContDiff ℝ 2 a₁ :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have ha₀_d1 : ∀ s, HasDerivAt a₀ (E * k * Real.cos (k * s)) s := fun s ↦
    ((((hasDerivAt_id s).const_mul k).sin).const_mul E).congr_deriv (by dsimp; ring)
  have ha₁_d1 : ∀ s, HasDerivAt a₁ (-(E * k * Real.sin (k * s))) s := fun s ↦
    ((((hasDerivAt_id s).const_mul k).cos).const_mul E).congr_deriv (by dsimp; ring)
  have ha₀_d2 : ∀ s, deriv (deriv a₀) s = -(k ^ 2 * a₀ s) := fun s ↦ by
    rw [show deriv a₀ = fun r ↦ E * k * Real.cos (k * r) from funext fun r ↦ (ha₀_d1 r).deriv]
    exact ((((hasDerivAt_id s).const_mul k).cos).const_mul (E * k)).congr_deriv
      (by dsimp [a₀]; ring) |>.deriv
  have ha₁_d2 : ∀ s, deriv (deriv a₁) s = -(k ^ 2 * a₁ s) := fun s ↦ by
    rw [show deriv a₁ = fun r ↦ -(E * k * Real.sin (k * r)) from funext fun r ↦ (ha₁_d1 r).deriv]
    exact (((((hasDerivAt_id s).const_mul k).sin).const_mul (E * k)).neg).congr_deriv
      (by dsimp [a₁]; ring) |>.deriv
  have hu_eq : (fun x : Vec2 ↦ normalModeVelocity k lam ϕ ψ t x) =
      fun x : Vec2 ↦ (a₀ (p₀ x) * ψ (p₁ x)) • EuclideanSpace.single 0 1 +
        (a₁ (p₀ x) * ϕ (p₁ x)) • EuclideanSpace.single 1 1 := by
    ext x i; fin_cases i <;> simp [normalModeVelocity, a₀, a₁, E, p₀, p₁]
  have hu_cd : ContDiff ℝ 2 (fun x : Vec2 ↦ normalModeVelocity k lam ϕ ψ t x) := by
    rw [hu_eq]
    exact (((ha₀_cd.comp p₀.contDiff).mul (hC2ψ.comp p₁.contDiff)).smul contDiff_const).add
      (((ha₁_cd.comp p₀.contDiff).mul (hC2ϕ.comp p₁.contDiff)).smul contDiff_const)
  have hq_cd : ContDiff ℝ 1 (fun x : Vec2 ↦ normalModePressure k lam piProf t x) :=
    ((ha₁_cd.of_le (by decide)).comp p₀.contDiff).mul (hC1π.comp p₁.contDiff)
  refine ⟨hu_cd.contDiffOn, ⟨(hu_cd.differentiable (by decide)).differentiableOn, ?_⟩,
    (hq_cd.differentiable one_ne_zero).differentiableOn, ?_, fun x₁ x₂ ↦ ?_, ?_⟩
  · intro x hx
    have hxIcc : x 1 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hf0 := (hasFDerivAt_separable_scalar x (ha₀_d1 (x 0))
      (hC2ψ.differentiable (by decide) (x 1)).hasDerivAt).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hf1 := (hasFDerivAt_separable_scalar x (ha₁_d1 (x 0))
      (hC2ϕ.differentiable (by decide) (x 1)).hasDerivAt).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hsum : (fun y : Vec2 ↦ normalModeVelocity k lam ϕ ψ t y) =
        (fun y : Vec2 ↦ (a₀ (y 0) * ψ (y 1)) • EuclideanSpace.single 0 1) +
          fun y : Vec2 ↦ (a₁ (y 0) * ϕ (y 1)) • EuclideanSpace.single 1 1 := hu_eq
    rw [TauCeti.PDE.pointwiseDiv_apply, hsum, (hf0.add hf1).fderiv,
      ContinuousLinearMap.toLinearMap_add, map_add,
      ContinuousLinearMap.coe_smulRight, ContinuousLinearMap.coe_smulRight,
      LinearMap.trace_smulRight, LinearMap.trace_smulRight]
    simp [a₁]
    linear_combination E * Real.cos (k * x 0) * (hODE (x 1) hxIcc).2.2
  · refine ⟨hu_cd.continuous.continuousOn, NavierSlip.isNavierSlipVelocity_iff.2
      ⟨NavierSlip.isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
        ext i; fin_cases i <;> simp [normalModeVelocity, hper_sin, hper_cos], fun x₁ ↦ ?_⟩⟩
    have hd1 : HasDerivAt (fun y ↦ Real.exp (lam * t) * Real.sin (k * x₁) * ψ y)
        (E * Real.sin (k * x₁) * deriv ψ 1) 1 :=
      (hC2ψ.differentiable (by decide) 1).hasDerivAt.const_mul (E * Real.sin (k * x₁))
    have hdm1 : HasDerivAt (fun y ↦ Real.exp (lam * t) * Real.sin (k * x₁) * ψ y)
        (E * Real.sin (k * x₁) * deriv ψ (-1)) (-1) :=
      (hC2ψ.differentiable (by decide) (-1)).hasDerivAt.const_mul (E * Real.sin (k * x₁))
    refine ⟨by simp [normalModeVelocity, hϕ1], by simp [normalModeVelocity, hϕm1],
      by simpa [normalModeVelocity] using hd1.differentiableAt,
      by simpa [normalModeVelocity] using hdm1.differentiableAt, ?_, ?_⟩
    · simp only [normalModeVelocity_apply_zero, NavierSlip.pt2_apply_zero, NavierSlip.pt2_apply_one]
      rw [hd1.deriv]; linear_combination E * Real.sin (k * x₁) * hbc1
    · simp only [normalModeVelocity_apply_zero, NavierSlip.pt2_apply_zero, NavierSlip.pt2_apply_one]
      rw [hdm1.deriv]; linear_combination E * Real.sin (k * x₁) * hbcm1
  · simp [normalModePressure, hper_cos]
  · intro x hx
    have hxIcc : x 1 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx
    let vBase : Vec2 := mkVec2 (Real.sin (k * x 0) * ψ (x 1)) (Real.cos (k * x 0) * ϕ (x 1))
    have ht_eq : (fun s : ℝ ↦ normalModeVelocity k lam ϕ ψ s x) =
        fun s : ℝ ↦ Real.exp (lam * s) • vBase := by
      ext s i; fin_cases i <;> simp [normalModeVelocity, vBase, mul_assoc]
    have ht_hd : HasDerivAt (fun s : ℝ ↦ normalModeVelocity k lam ϕ ψ s x)
        ((E * lam) • vBase) t := by
      rw [ht_eq]
      exact (((hasDerivAt_id t).const_mul lam).exp.congr_deriv (by simp [E])).smul_const vBase
    refine ⟨ht_hd.differentiableAt, ?_⟩
    rw [ht_hd.deriv]
    have hgrad_q : ∇ (fun y : Vec2 ↦ normalModePressure k lam piProf t y) x =
        mkVec2 (-(E * k * Real.sin (k * x 0)) * piProf (x 1))
          (a₁ (x 0) * deriv piProf (x 1)) :=
      gradient_separable_scalar x (ha₁_d1 (x 0)) (hC1π.differentiable one_ne_zero (x 1)).hasDerivAt
    have hlap_u : Δ (fun y : Vec2 ↦ normalModeVelocity k lam ϕ ψ t y) x =
        mkVec2 (-(k ^ 2 * a₀ (x 0)) * ψ (x 1) + a₀ (x 0) * deriv (deriv ψ) (x 1))
          (-(k ^ 2 * a₁ (x 0)) * ϕ (x 1) + a₁ (x 0) * deriv (deriv ϕ) (x 1)) := by
      have hvec : (fun y : Vec2 ↦ normalModeVelocity k lam ϕ ψ t y) =
          fun y : Vec2 ↦ mkVec2 (a₀ (y 0) * ψ (y 1)) (a₁ (y 0) * ϕ (y 1)) := by
        ext y i; fin_cases i <;> simp [normalModeVelocity, a₀, a₁, E]
      have hf0_cd : ContDiff ℝ 2 (fun y : Vec2 ↦ a₀ (y 0) * ψ (y 1)) :=
        (ha₀_cd.comp p₀.contDiff).mul (hC2ψ.comp p₁.contDiff)
      have hf1_cd : ContDiff ℝ 2 (fun y : Vec2 ↦ a₁ (y 0) * ϕ (y 1)) :=
        (ha₁_cd.comp p₀.contDiff).mul (hC2ϕ.comp p₁.contDiff)
      rw [hvec, laplacian_mkVec2 hf0_cd hf1_cd, laplacian_separable_scalar ha₀_cd hC2ψ x,
        laplacian_separable_scalar ha₁_cd hC2ϕ x, ha₀_d2 (x 0), ha₁_d2 (x 0)]
    change (E * lam) • vBase + ∇ (fun y : Vec2 ↦ normalModePressure k lam piProf t y) x -
      μ • Δ (fun y : Vec2 ↦ normalModeVelocity k lam ϕ ψ t y) x = 0
    rw [hgrad_q, hlap_u]
    refine mkVec2_lin_eq_zero ?_ ?_
    · dsimp [a₀]; linear_combination E * Real.sin (k * x 0) * (hODE (x 1) hxIcc).1
    · dsimp [a₁]; linear_combination E * Real.cos (k * x 0) * (hODE (x 1) hxIcc).2.1

/-- Direct corollary: every solution $\phi$ of `IsFourthOrderEigenSol` at nonzero wavenumber
$k = n / L$ ($L > 0$, $n \in \mathbb{Z} \setminus \{0\}$) generates a classical solution of
`IsLinearizedNavierSlipSlab`. -/
theorem isLinearizedNavierSlipSlab_of_isFourthOrderEigenSol {L μ lam : ℝ} {Ξ : ℝ × ℝ} {ϕ : ℝ → ℝ}
    (hL : 0 < L) {n : ℤ} (hn : n ≠ 0) (hϕ : IsFourthOrderEigenSol ((n : ℝ) / L) μ lam Ξ ϕ) :
    IsLinearizedNavierSlipSlab L μ Ξ Set.univ
      (fun p : ℝ × Vec2 ↦ normalModeVelocity ((n : ℝ) / L) lam ϕ
        (horizontalProfileOfVertical ((n : ℝ) / L) ϕ) p.1 p.2)
      (fun p : ℝ × Vec2 ↦ normalModePressure ((n : ℝ) / L) lam
        (pressureProfileOfVertical ((n : ℝ) / L) μ lam ϕ) p.1 p.2) :=
  isLinearizedNavierSlipSlab_normalMode hL n
    (isNormalModeSystemSol_of_isFourthOrderEigenSol
      (div_ne_zero (Int.cast_ne_zero.mpr hn) hL.ne') hϕ)

/-! ### Source discrepancy analysis: viscosity sign in the normal-mode ODE system -/

/-- The literal printed normal-mode ODE system with minus signs on the viscous terms
$-\mu(k^2\psi - \psi'')$ and $-\mu(k^2\phi - \phi'')$. -/
def IsPrintedNormalModeSystemSol (k μ lam : ℝ) (Ξ : ℝ × ℝ) (ϕ ψ piProf : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 ϕ ∧ ContDiff ℝ 2 ψ ∧ ContDiff ℝ 1 piProf ∧
  (∀ y ∈ Icc (-1 : ℝ) 1,
    lam * ψ y - k * piProf y - μ * (k ^ 2 * ψ y - deriv (deriv ψ) y) = 0 ∧
    lam * ϕ y + deriv piProf y - μ * (k ^ 2 * ϕ y - deriv (deriv ϕ) y) = 0 ∧
    k * ψ y + deriv ϕ y = 0) ∧
  ϕ 1 = 0 ∧ ϕ (-1) = 0 ∧ μ * deriv ψ 1 = Ξ.2 * ψ 1 ∧ μ * deriv ψ (-1) = -Ξ.1 * ψ (-1)

/-- Obstruction against `IsPrintedNormalModeSystemSol`: whenever $\phi$ solves
`IsFourthOrderEigenSol k μ lam Ξ ϕ` with $\mu \ne 0$ and non-biharmonic profile
$\phi^{(4)}(y) - 2k^2\phi''(y) + k^4\phi(y) \ne 0$ at some $y \in [-1, 1]$, no profiles
$\psi \in C^3(\mathbb{R})$ and $\pi \in C^1(\mathbb{R})$ can satisfy
`IsPrintedNormalModeSystemSol k μ lam Ξ ϕ ψ piProf`. -/
theorem not_isPrintedNormalModeSystemSol_of_fourthOrder_ne_zero {k μ lam : ℝ} {Ξ : ℝ × ℝ}
    {ϕ ψ piProf : ℝ → ℝ} (hμ : μ ≠ 0) (hϕ : IsFourthOrderEigenSol k μ lam Ξ ϕ)
    (hψ : ContDiff ℝ 3 ψ)
    (hne : ∃ y ∈ Icc (-1 : ℝ) 1,
      deriv (deriv (deriv (deriv ϕ))) y - 2 * k ^ 2 * deriv (deriv ϕ) y + k ^ 4 * ϕ y ≠ 0) :
    ¬ IsPrintedNormalModeSystemSol k μ lam Ξ ϕ ψ piProf := by
  intro hPrint
  rcases hϕ with ⟨hC4, hODE_pos, _, _, _, _⟩
  rcases hPrint with ⟨_, _, hC1π, hODE_neg, _, _, _, _⟩
  have h4_neg := (fourthOrder_ode_of_normalMode_odes k (-μ) lam hC4 hψ hC1π fun y hy ↦ by
    rcases hODE_neg y hy with ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩).2
  rcases hne with ⟨y, hy, hy_ne⟩
  have hsum : 2 * μ *
      (deriv (deriv (deriv (deriv ϕ))) y - 2 * k ^ 2 * deriv (deriv ϕ) y + k ^ 4 * ϕ y) = 0 := by
    linarith [hODE_pos y hy, h4_neg y hy]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hμ) hy_ne hsum

/-- Explicit smooth vertical velocity profile $\phi(y) = \cosh(1)\cosh(2y) - \cosh(2)\cosh(y)$
witnessing an unstable ($k = 1$, $\mu = 1$, $\lambda = 3 > 0$) eigenmode on $[-1, 1]$. -/
def erratumModeProfile (y : ℝ) : ℝ :=
  Real.cosh 1 * Real.cosh (2 * y) - Real.cosh 2 * Real.cosh y

/-- Positive Navier-slip parameter $\xi = \phi''(1) / \phi'(1) > 0$ associated with
`erratumModeProfile` at $\mu = 1$. -/
def erratumSlipParam : ℝ :=
  (3 * Real.cosh 1 * Real.cosh 2) / (2 * Real.cosh 1 * Real.sinh 2 - Real.cosh 2 * Real.sinh 1)

/-- Explicit counterexample in the unstable physical regime ($L = 1 > 0$, $k = 1 > 0$,
$\mu = 1 > 0$, $\lambda = 3 > 0$, $\xi_- = \xi_+ > 0$): `erratumModeProfile` solves
`IsFourthOrderEigenSol`, `IsNormalModeSystemSol`, and `IsLinearizedNavierSlipSlab`, yet fails
`IsPrintedNormalModeSystemSol`. -/
theorem counterexample_printedNormalModeSystem :
    let Ξ := (erratumSlipParam, erratumSlipParam)
    let ϕ := erratumModeProfile
    let ψ := horizontalProfileOfVertical 1 ϕ
    let piProf := pressureProfileOfVertical 1 1 3 ϕ
    0 < erratumSlipParam ∧
    IsFourthOrderEigenSol 1 1 3 Ξ ϕ ∧
    IsNormalModeSystemSol 1 1 3 Ξ ϕ ψ piProf ∧
    IsLinearizedNavierSlipSlab 1 1 Ξ Set.univ
      (fun p : ℝ × Vec2 ↦ normalModeVelocity 1 3 ϕ ψ p.1 p.2)
      (fun p : ℝ × Vec2 ↦ normalModePressure 1 3 piProf p.1 p.2) ∧
    ¬ IsPrintedNormalModeSystemSol 1 1 3 Ξ ϕ ψ piProf := by
  dsimp only
  let d1 : ℝ → ℝ := fun y ↦ 2 * Real.cosh 1 * Real.sinh (2 * y) - Real.cosh 2 * Real.sinh y
  let d2 : ℝ → ℝ := fun y ↦ 4 * Real.cosh 1 * Real.cosh (2 * y) - Real.cosh 2 * Real.cosh y
  let d3 : ℝ → ℝ := fun y ↦ 8 * Real.cosh 1 * Real.sinh (2 * y) - Real.cosh 2 * Real.sinh y
  let d4 : ℝ → ℝ := fun y ↦ 16 * Real.cosh 1 * Real.cosh (2 * y) - Real.cosh 2 * Real.cosh y
  have hdc (a b : ℝ) : deriv (fun y ↦ a * Real.cosh (2 * y) - b * Real.cosh y) =
      fun y ↦ 2 * a * Real.sinh (2 * y) - b * Real.sinh y := funext fun y ↦
    (((((hasDerivAt_id y).const_mul 2).cosh.const_mul a).sub
      ((Real.hasDerivAt_cosh y).const_mul b)).congr_deriv (by dsimp; ring)).deriv
  have hds (a b : ℝ) : deriv (fun y ↦ a * Real.sinh (2 * y) - b * Real.sinh y) =
      fun y ↦ 2 * a * Real.cosh (2 * y) - b * Real.cosh y := funext fun y ↦
    (((((hasDerivAt_id y).const_mul 2).sinh.const_mul a).sub
      ((Real.hasDerivAt_sinh y).const_mul b)).congr_deriv (by dsimp; ring)).deriv
  have hd0 : deriv erratumModeProfile = d1 := hdc (Real.cosh 1) (Real.cosh 2)
  have hd1 : deriv d1 = d2 := (hds _ _).trans (by ext y; dsimp [d2]; ring)
  have hd2 : deriv d2 = d3 := (hdc _ _).trans (by ext y; dsimp [d3]; ring)
  have hd3 : deriv d3 = d4 := (hds _ _).trans (by ext y; dsimp [d4]; ring)
  have hden_pos : 0 < 2 * Real.cosh 1 * Real.sinh 2 - Real.cosh 2 * Real.sinh 1 := by
    rw [show Real.sinh 2 = 2 * Real.sinh 1 * Real.cosh 1 by
          simpa [two_mul] using Real.sinh_two_mul 1,
      show Real.cosh 2 = Real.cosh 1 ^ 2 + Real.sinh 1 ^ 2 by
          simpa [two_mul] using Real.cosh_two_mul 1]
    nlinarith [Real.cosh_sq_sub_sinh_sq 1, Real.sinh_pos_iff.mpr zero_lt_one, Real.cosh_pos 1]
  have hξ_pos : 0 < erratumSlipParam := div_pos (by positivity) hden_pos
  have hC4 : ContDiff ℝ 4 erratumModeProfile := by unfold erratumModeProfile; fun_prop
  have h4Sol : IsFourthOrderEigenSol 1 1 3
      (erratumSlipParam, erratumSlipParam) erratumModeProfile := by
    refine ⟨hC4, fun y _ ↦ by rw [hd0, hd1, hd2, hd3]; dsimp [erratumModeProfile, d2, d4]; ring,
      by simp [erratumModeProfile]; ring,
      by simp [erratumModeProfile, Real.cosh_neg]; ring, ?_, ?_⟩
    · rw [hd0, hd1]; dsimp [d1, d2, erratumSlipParam]
      rw [one_mul, div_mul_eq_mul_div, eq_div_iff hden_pos.ne', show (2 : ℝ) * 1 = 2 by norm_num]
      ring
    · rw [hd0, hd1]; dsimp [d1, d2, erratumSlipParam]
      rw [show (2 : ℝ) * (-1) = -2 by norm_num, Real.cosh_neg, Real.cosh_neg, Real.sinh_neg,
        Real.sinh_neg, one_mul, neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hden_pos.ne']
      ring
  have hSys := isNormalModeSystemSol_of_isFourthOrderEigenSol one_ne_zero h4Sol
  have hk1 : ((1 : ℤ) : ℝ) / (1 : ℝ) = 1 := by norm_num
  have hPDE : IsLinearizedNavierSlipSlab 1 1 (erratumSlipParam, erratumSlipParam) Set.univ
      (fun p : ℝ × Vec2 ↦ normalModeVelocity 1 3 erratumModeProfile
        (horizontalProfileOfVertical 1 erratumModeProfile) p.1 p.2)
      (fun p : ℝ × Vec2 ↦ normalModePressure 1 3
        (pressureProfileOfVertical 1 1 3 erratumModeProfile) p.1 p.2) := by
    simpa only [hk1] using
      isLinearizedNavierSlipSlab_normalMode zero_lt_one (1 : ℤ) (by simpa only [hk1] using hSys)
  have hC3ψ : ContDiff ℝ 3 (horizontalProfileOfVertical 1 erratumModeProfile) := by
    have hψ_eq : horizontalProfileOfVertical 1 erratumModeProfile = fun y ↦ -d1 y := by
      ext y; simp [horizontalProfileOfVertical, hd0]
    rw [hψ_eq]; exact (by dsimp [d1]; fun_prop : ContDiff ℝ 3 d1).neg
  have hne : ∃ y ∈ Icc (-1 : ℝ) 1,
      deriv (deriv (deriv (deriv erratumModeProfile))) y -
        2 * (1 : ℝ) ^ 2 * deriv (deriv erratumModeProfile) y +
        (1 : ℝ) ^ 4 * erratumModeProfile y ≠ 0 := by
    refine ⟨1, by norm_num, ?_⟩
    rw [hd0, hd1, hd2, hd3]; dsimp [erratumModeProfile, d2, d4]
    rw [show (2 : ℝ) * 1 = 2 by norm_num]
    linarith [show (0 : ℝ) < 9 * Real.cosh 1 * Real.cosh 2 by positivity]
  exact ⟨hξ_pos, h4Sol, hSys, hPDE,
    not_isPrintedNormalModeSystemSol_of_fourthOrder_ne_zero one_ne_zero h4Sol hC3ψ hne⟩


end Papers.arxiv_2512_23946
