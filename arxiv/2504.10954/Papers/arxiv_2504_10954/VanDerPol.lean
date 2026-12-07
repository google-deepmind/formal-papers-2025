module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irene Schimperna, Lea Bold, Karl Worthmann,
   "Offset-free Nonlinear MPC with Koopman-based Surrogate Models", arXiv:2504.10954 (v2),
   https://arxiv.org/abs/2504.10954. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2504_10954.ControlRK4
public import Papers.arxiv_2504_10954.OffsetFreeMPC

import Mathlib.Tactic

/-!
# Section 5.1 Benchmark: Controlled Van-der-Pol Oscillator

Formalization of the controlled van-der-Pol oscillator benchmark (Section 5.1, eqs. `(9)`–`(10)`,
lines 385–416) from Irene Schimperna, Lea Bold, and Karl Worthmann, *"Offset-free Nonlinear MPC
with Koopman-based Surrogate Models"* (`arXiv:2504.10954v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2504_10954.vanDerPolDrift`, `Papers.arxiv_2504_10954.vanDerPolInputVec`,
  `Papers.arxiv_2504_10954.vanDerPolVectorField`,
  `Papers.arxiv_2504_10954.isControlAffine_vanDerPolVectorField`,
  `Papers.arxiv_2504_10954.continuous_vanDerPolVectorField`
* `Papers.arxiv_2504_10954.vanDerPolRK4Step`, `Papers.arxiv_2504_10954.vanDerPolNu`,
  `Papers.arxiv_2504_10954.vanDerPolDt`,
  `Papers.arxiv_2504_10954.continuous_vanDerPolRK4Step`,
  `Papers.arxiv_2504_10954.isSystemEquilibrium_origin_vanDerPolRK4Step`,
  `Papers.arxiv_2504_10954.not_isControlAffineOn_vanDerPolRK4Step_of_ne_zero`,
  `Papers.arxiv_2504_10954.not_isControlAffine_vanDerPolRK4Step_of_ne_zero`,
  `Papers.arxiv_2504_10954.not_isControlAffineOn_vanDerPolRK4Step`,
  `Papers.arxiv_2504_10954.not_isControlAffine_vanDerPolRK4Step`
* `Papers.arxiv_2504_10954.vanDerPolDomain`, `Papers.arxiv_2504_10954.vanDerPolInitState`,
  `Papers.arxiv_2504_10954.vanDerPolInputSet`,
  `Papers.arxiv_2504_10954.vanDerPolCubicDictionary`,
  `Papers.arxiv_2504_10954.vanDerPolCubicObsBounded`,
  `Papers.arxiv_2504_10954.vanDerPolMonomialExps`
* `Papers.arxiv_2504_10954.vanDerPolStageCost`,
  `Papers.arxiv_2504_10954.vanDerPol_exists_isOptimalMPCSeq`,
  `Papers.arxiv_2504_10954.vanDerPol_safEDMD_offsetFree_benchmark`

## Source correspondence

* Section 5.1, eq. `(9)` (`\label{eq:vdP}`, lines 387–389): `vanDerPolDrift`, `vanDerPolInputVec`,
  `vanDerPolVectorField`, `isControlAffine_vanDerPolVectorField`, `vanDerPolNu`.
* Section 5.1, eq. `(10)` (`\label{eq:vdP:discretized}`, lines 390–396): `vanDerPolRK4Step`,
  `vanDerPolDt`, `not_isControlAffineOn_vanDerPolRK4Step_of_ne_zero`,
  `not_isControlAffine_vanDerPolRK4Step`.
* Section 5.1, domain, dictionary & OCP (lines 397–416): `vanDerPolDomain`, `vanDerPolInitState`,
  `vanDerPolInputSet`, `vanDerPolCubicDictionary`, `vanDerPolCubicObsBounded`,
  `vanDerPolMonomialExps`, `vanDerPolStageCost`, `vanDerPol_exists_isOptimalMPCSeq`,
  `vanDerPol_safEDMD_offsetFree_benchmark`.

## Formalization Notes

* None in Section 5.1. In particular, the statement on lines 395–396 that the RK4 discretization
  of eq. `(9)` is not control-affine is proved rigorously on the benchmark domain
  $\Omega \times \mathbb{U} = [-2, 2]^2 \times [-2, 2]$ in
  `not_isControlAffineOn_vanDerPolRK4Step_of_ne_zero`.
-/

public section

namespace Papers.arxiv_2504_10954

open Filter Matrix Topology WithLp
open scoped BoundedContinuousFunction

/-! ### Continuous-Time Van-der-Pol ODE and RK4 Sampled-Data System (Eqs. (9)–(10)) -/

section VanDerPolDynamics

/-- Autonomous drift vector field
$G_0(x) = \begin{pmatrix} x_2 \\ \nu (1 - x_1)^2 x_2 - x_1 \end{pmatrix}$
of the continuous-time controlled van-der-Pol oscillator (Section 5.1, eq. `(9)`). -/
def vanDerPolDrift (ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 1, ν * (1 - x 0) ^ 2 * x 1 - x 0]

/-- Unfolding definition of `vanDerPolDrift`. -/
theorem vanDerPolDrift_def (ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolDrift ν x = !₂[x 1, ν * (1 - x 0) ^ 2 * x 1 - x 0] := by
  rfl

/-- Input vector field $G_1(x) = (0, 1)^\top$ of the controlled van-der-Pol oscillator. -/
def vanDerPolInputVec :
    Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ ↦ !₂[0, 1]

/-- Unfolding definition of `vanDerPolInputVec`. -/
theorem vanDerPolInputVec_def :
    vanDerPolInputVec = fun _ _ ↦ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
  rfl

/-- Continuous-time controlled van-der-Pol oscillator vector field
$\dot{x} = \begin{pmatrix} x_2 \\ \nu (1 - x_1)^2 x_2 - x_1 + u \end{pmatrix}$
on $\mathbb{R}^2$ with scalar control $u \in \mathbb{R}^1$ and parameter $\nu \in \mathbb{R}$
(Section 5.1, eq. `(9)`, line 388). -/
def vanDerPolVectorField (ν : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 1, ν * (1 - x 0) ^ 2 * x 1 - x 0 + u 0]

/-- Unfolding definition of `vanDerPolVectorField`. -/
theorem vanDerPolVectorField_def (ν : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    vanDerPolVectorField ν x u = !₂[x 1, ν * (1 - x 0) ^ 2 * x 1 - x 0 + u 0] := by
  rfl

/-- First coordinate of `vanDerPolVectorField`: $\dot{x}_1 = x_2$. -/
@[simp, grind =]
theorem vanDerPolVectorField_apply_zero (ν : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    vanDerPolVectorField ν x u 0 = x 1 := by
  rfl

/-- Second coordinate of `vanDerPolVectorField`:
$\dot{x}_2 = \nu (1 - x_1)^2 x_2 - x_1 + u_0$. -/
@[simp, grind =]
theorem vanDerPolVectorField_apply_one (ν : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    vanDerPolVectorField ν x u 1 = ν * (1 - x 0) ^ 2 * x 1 - x 0 + u 0 := by
  rfl

/-- Decomposition `vanDerPolVectorField ν =
controlAffineMap (vanDerPolDrift ν) vanDerPolInputVec`. -/
theorem vanDerPolVectorField_eq_controlAffineMap (ν : ℝ) :
    vanDerPolVectorField ν = controlAffineMap (vanDerPolDrift ν) vanDerPolInputVec := by
  funext x u
  refine PiLp.ext fun j ↦ ?_
  rw [controlAffineMap_apply]
  fin_cases j <;> simp [vanDerPolVectorField_def, vanDerPolDrift_def, vanDerPolInputVec_def]

/-- The continuous-time van-der-Pol ODE vector field is control-affine (`IsControlAffine`). -/
theorem isControlAffine_vanDerPolVectorField (ν : ℝ) :
    IsControlAffine (vanDerPolVectorField ν) := by
  rw [isControlAffine_iff]
  exact ⟨vanDerPolDrift ν, vanDerPolInputVec, vanDerPolVectorField_eq_controlAffineMap ν⟩

/-- At $(0, 0)$, the continuous-time van-der-Pol vector field vanishes for every $\nu$. -/
@[simp, grind =]
theorem vanDerPolVectorField_origin (ν : ℝ) : vanDerPolVectorField ν 0 0 = 0 := by
  refine PiLp.ext fun j ↦ ?_
  fin_cases j <;> simp [vanDerPolVectorField_def]

/-- Joint continuity of `vanDerPolVectorField ν` on $\mathbb{R}^2 \times \mathbb{R}^1$. -/
theorem continuous_vanDerPolVectorField (ν : ℝ) :
    Continuous (Function.uncurry (vanDerPolVectorField ν)) := by
  have hcoord : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      fun j : Fin 2 ↦
        if j = 0 then p.1 1 else ν * (1 - p.1 0) ^ 2 * p.1 1 - p.1 0 + p.2 0) := by
    refine continuous_pi fun j ↦ ?_
    have hx0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
        p.1 0) := (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    have hx1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
        p.1 1) := (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    have hu0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
        p.2 0) := (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    fin_cases j
    · simpa using hx1
    · simpa using by fun_prop
  have hvec : Function.uncurry (vanDerPolVectorField ν) = fun p ↦
      WithLp.toLp 2 (fun j : Fin 2 ↦
        if j = 0 then p.1 1 else ν * (1 - p.1 0) ^ 2 * p.1 1 - p.1 0 + p.2 0) := by
    funext p
    refine PiLp.ext fun j ↦ ?_
    fin_cases j <;> rfl
  rw [hvec]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hcoord

/-- Discrete-time RK4-discretized van-der-Pol transition map $F(x, u)$ (eq. `(10)`,
lines 390–393), defined via `controlRK4Step`. -/
noncomputable def vanDerPolRK4Step (ν dt : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  controlRK4Step (vanDerPolVectorField ν) dt x u

/-- Unfolding definition of `vanDerPolRK4Step`. -/
theorem vanDerPolRK4Step_def (ν dt : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    vanDerPolRK4Step ν dt x u = controlRK4Step (vanDerPolVectorField ν) dt x u := by
  rfl

/-- Benchmark damping parameter $\nu = 0.1$ (Section 5.1, line 390). -/
noncomputable def vanDerPolNu : ℝ := 1 / 10

/-- Unfolding definition of `vanDerPolNu`. -/
theorem vanDerPolNu_def : vanDerPolNu = 1 / 10 := by
  rfl

/-- Benchmark RK4 sampling time step $\Delta t = 0.05$ (Section 5.1, line 390). -/
noncomputable def vanDerPolDt : ℝ := 1 / 20

/-- Unfolding definition of `vanDerPolDt`. -/
theorem vanDerPolDt_def : vanDerPolDt = 1 / 20 := by
  rfl

/-- Joint continuity of `vanDerPolRK4Step ν dt` on $\mathbb{R}^2 \times \mathbb{R}^1$. -/
theorem continuous_vanDerPolRK4Step (ν dt : ℝ) :
    Continuous (Function.uncurry (vanDerPolRK4Step ν dt)) :=
  continuous_controlRK4Step (continuous_vanDerPolVectorField ν) dt

/-- For all $\nu, \Delta t \in \mathbb{R}$, the origin $(0, 0)$ is an exact equilibrium of
`vanDerPolRK4Step ν dt`. -/
theorem isSystemEquilibrium_origin_vanDerPolRK4Step (ν dt : ℝ) :
    IsSystemEquilibrium (vanDerPolRK4Step ν dt) 0 0 :=
  isSystemEquilibrium_controlRK4Step_of_vectorField_zero (vanDerPolVectorField_origin ν) dt

/-- Evaluating `vanDerPolRK4Step ν dt` at $(0, 0)$ returns $0$. -/
@[simp, grind =]
theorem vanDerPolRK4Step_origin (ν dt : ℝ) : vanDerPolRK4Step ν dt 0 0 = 0 :=
  (isSystemEquilibrium_iff _ _ _).mp (isSystemEquilibrium_origin_vanDerPolRK4Step ν dt)

end VanDerPolDynamics

/-! ### Sampling Domain, Input Set, and Non-Control-Affineness on $\Omega \times \mathbb{U}$ -/

section DomainAndNonControlAffineness

/-- Compact convex sampling domain $\Omega = [-2, 2]^2 \subset \mathbb{R}^2$ for the van-der-Pol
benchmark (Section 5.1, line 397). -/
def vanDerPolDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, -2 ≤ x i ∧ x i ≤ 2}

/-- Membership characterization for `vanDerPolDomain`. -/
@[simp, grind =]
theorem mem_vanDerPolDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ vanDerPolDomain ↔ ∀ i : Fin 2, -2 ≤ x i ∧ x i ≤ 2 := by
  rfl

/-- The origin $0$ lies in `vanDerPolDomain`. -/
theorem zero_mem_vanDerPolDomain : (0 : EuclideanSpace ℝ (Fin 2)) ∈ vanDerPolDomain := by
  intro i
  simp

/-- `vanDerPolDomain` is compact in $\mathbb{R}^2$. -/
theorem isCompact_vanDerPolDomain : IsCompact vanDerPolDomain := by
  have hclosed : IsClosed vanDerPolDomain := by
    have h_eq : vanDerPolDomain = ⋂ i : Fin 2, {x : EuclideanSpace ℝ (Fin 2) |
        x i ∈ Set.Icc (-2 : ℝ) 2} := by
      ext x
      simp [mem_vanDerPolDomain_iff, Set.mem_Icc]
    rw [h_eq]
    refine isClosed_iInter fun i ↦ ?_
    exact isClosed_Icc.preimage ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
  have hsub : vanDerPolDomain ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : (x 0) ^ 2 ≤ 2 ^ 2 := sq_le_sq' (hx 0).1 (hx 0).2
      have h1 : (x 1) ^ 2 ≤ 2 ^ 2 := sq_le_sq' (hx 1).1 (hx 1).2
      nlinarith
    nlinarith [norm_nonneg x]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).of_isClosed_subset hclosed hsub

/-- `vanDerPolDomain` is convex in $\mathbb{R}^2$. -/
theorem convex_vanDerPolDomain : Convex ℝ vanDerPolDomain := by
  intro x hx y hy a b ha hb hab i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  constructor <;> nlinarith [hx i, hy i]

/-- Closed-loop initial state $x^0 = (1.0, 1.0)^\top \in \Omega$ (Section 5.1, line 409). -/
def vanDerPolInitState : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]

/-- Unfolding definition of `vanDerPolInitState`. -/
theorem vanDerPolInitState_def : vanDerPolInitState = !₂[1, 1] := by
  rfl

/-- `vanDerPolInitState` belongs to `vanDerPolDomain`. -/
theorem vanDerPolInitState_mem_domain : vanDerPolInitState ∈ vanDerPolDomain := by
  intro i
  fin_cases i <;> norm_num [vanDerPolInitState_def]

/-- Input constraint set $\mathbb{U} = [-2, 2] \subset \mathbb{R}^1$ (line 401). -/
def vanDerPolInputSet : Set (EuclideanSpace ℝ (Fin 1)) := counterexampleInputSet

/-- Membership characterization for `vanDerPolInputSet`. -/
@[simp, grind =]
theorem mem_vanDerPolInputSet_iff (u : EuclideanSpace ℝ (Fin 1)) :
    u ∈ vanDerPolInputSet ↔ -2 ≤ u 0 ∧ u 0 ≤ 2 :=
  mem_counterexampleInputSet_iff u

/-- Zero control $0 \in \mathbb{U}$. -/
theorem zero_mem_vanDerPolInputSet : (0 : EuclideanSpace ℝ (Fin 1)) ∈ vanDerPolInputSet := by
  rw [mem_vanDerPolInputSet_iff]
  norm_num

/-- Zero control lies strictly in $\mathrm{interior}(\mathbb{U})$. -/
theorem zero_mem_interior_vanDerPolInputSet :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior vanDerPolInputSet :=
  counterexample_zero_mem_interior_inputSet

/-- `vanDerPolInputSet` is compact. -/
theorem isCompact_vanDerPolInputSet : IsCompact vanDerPolInputSet :=
  isCompact_counterexampleInputSet

/-- `vanDerPolInputSet` is convex. -/
theorem convex_vanDerPolInputSet : Convex ℝ vanDerPolInputSet :=
  convex_counterexampleInputSet

/-- Explicit cubic polynomial formula in $c - 1$ for the first state coordinate of
`vanDerPolRK4Step ν dt !₂[1, 0] !₂[c]`. -/
theorem vanDerPolRK4Step_one_zero_apply_zero (ν dt c : ℝ) :
    vanDerPolRK4Step ν dt !₂[1, 0] (!₂[c]) 0 =
      1 + (dt ^ 2 / 6) * (3 - dt ^ 2 / 4) * (c - 1) +
        (ν * dt ^ 7 / 192) * (c - 1) ^ 3 := by
  rw [vanDerPolRK4Step_def, controlRK4Step_eq_add_div_six_smul,
    _root_.rk4Stage4_apply, _root_.rk4Stage3_apply, _root_.rk4Stage2_apply,
    _root_.rk4Stage1_apply]
  simp only [zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    vanDerPolVectorField_apply_zero, vanDerPolVectorField_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem vanDerPolRK4Step_second_diff_control (ν dt : ℝ) :
    vanDerPolRK4Step ν dt !₂[1, 0] (!₂[1]) 0 -
      2 * vanDerPolRK4Step ν dt !₂[1, 0] (!₂[0]) 0 +
      vanDerPolRK4Step ν dt !₂[1, 0] (!₂[-1]) 0 =
    -(ν * dt ^ 7 / 32) := by
  rw [vanDerPolRK4Step_one_zero_apply_zero ν dt 1,
    vanDerPolRK4Step_one_zero_apply_zero ν dt 0,
    vanDerPolRK4Step_one_zero_apply_zero ν dt (-1)]
  ring

/-- **Non-Control-Affineness of RK4 Van-der-Pol on $\Omega \times \mathbb{U}$ (Section 5.1,
lines 395–396)**: for every $\nu \neq 0$ and $\Delta t \neq 0$, `vanDerPolRK4Step ν dt` is not
control-affine even when restricted to $\Omega \times \mathbb{U} = [-2, 2]^2 \times [-2, 2]$. -/
theorem not_isControlAffineOn_vanDerPolRK4Step_of_ne_zero {ν dt : ℝ}
    (hν : ν ≠ 0) (hdt : dt ≠ 0) :
    ¬ IsControlAffineOn (vanDerPolRK4Step ν dt) vanDerPolDomain vanDerPolInputSet := by
  rw [isControlAffineOn_iff]
  rintro ⟨G₀, G, hF⟩
  have hx : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ vanDerPolDomain := by
    intro i; fin_cases i <;> norm_num
  have hu1 : (!₂[1] : EuclideanSpace ℝ (Fin 1)) ∈ vanDerPolInputSet := by norm_num
  have hu0 : (!₂[0] : EuclideanSpace ℝ (Fin 1)) ∈ vanDerPolInputSet := by norm_num
  have hum1 : (!₂[-1] : EuclideanSpace ℝ (Fin 1)) ∈ vanDerPolInputSet := by norm_num
  have hval (c : ℝ) (hc : (!₂[c] : EuclideanSpace ℝ (Fin 1)) ∈ vanDerPolInputSet) :
      vanDerPolRK4Step ν dt !₂[1, 0] (!₂[c]) 0 = G₀ !₂[1, 0] 0 + c * G 0 !₂[1, 0] 0 := by
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (hF _ hx _ hc)
    simpa [controlAffineMap_apply] using h0
  have hdiff_zero :
      vanDerPolRK4Step ν dt !₂[1, 0] (!₂[1]) 0 -
        2 * vanDerPolRK4Step ν dt !₂[1, 0] (!₂[0]) 0 +
        vanDerPolRK4Step ν dt !₂[1, 0] (!₂[-1]) 0 = 0 := by
    rw [hval 1 hu1, hval 0 hu0, hval (-1) hum1]
    ring
  rw [vanDerPolRK4Step_second_diff_control] at hdiff_zero
  have hne : -(ν * dt ^ 7 / 32) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hν (pow_ne_zero 7 hdt)) (by norm_num))
  exact hne hdiff_zero

/-- Global non-control-affineness of `vanDerPolRK4Step ν dt` for every $\nu \neq 0$,
$\Delta t \neq 0$. -/
theorem not_isControlAffine_vanDerPolRK4Step_of_ne_zero {ν dt : ℝ}
    (hν : ν ≠ 0) (hdt : dt ≠ 0) :
    ¬ IsControlAffine (vanDerPolRK4Step ν dt) :=
  fun h ↦ not_isControlAffineOn_vanDerPolRK4Step_of_ne_zero hν hdt
    (h.to_isControlAffineOn vanDerPolDomain vanDerPolInputSet)

/-- At the benchmark parameters $\nu = 0.1$ and $\Delta t = 0.05$, `vanDerPolRK4Step` is not
control-affine on `vanDerPolDomain × vanDerPolInputSet`. -/
theorem not_isControlAffineOn_vanDerPolRK4Step :
    ¬ IsControlAffineOn (vanDerPolRK4Step vanDerPolNu vanDerPolDt)
      vanDerPolDomain vanDerPolInputSet :=
  not_isControlAffineOn_vanDerPolRK4Step_of_ne_zero
    (by norm_num [vanDerPolNu_def]) (by norm_num [vanDerPolDt_def])

/-- At the benchmark parameters $\nu = 0.1$ and $\Delta t = 0.05$, `vanDerPolRK4Step` is not
globally control-affine. -/
theorem not_isControlAffine_vanDerPolRK4Step :
    ¬ IsControlAffine (vanDerPolRK4Step vanDerPolNu vanDerPolDt) :=
  fun h ↦ not_isControlAffineOn_vanDerPolRK4Step
    (h.to_isControlAffineOn vanDerPolDomain vanDerPolInputSet)

end DomainAndNonControlAffineness

/-! ### Cubic Monomial Dictionary, Stage Cost, and SafEDMD Benchmark (Lines 398–416) -/

section DictionaryAndBenchmark

/-- The 10-element planar cubic monomial observable dictionary ($M = 9, M + 1 = 10$,
Section 5.1, line 398) containing all monomials $x_1^p x_2^q$ with $p + q \le 3$. -/
def vanDerPolCubicDictionary (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 10) :=
  !₂[1, x 0, x 1, (x 0) ^ 2, x 0 * x 1, (x 1) ^ 2,
    (x 0) ^ 3, (x 0) ^ 2 * x 1, x 0 * (x 1) ^ 2, (x 1) ^ 3]

/-- Unfolding definition of `vanDerPolCubicDictionary`. -/
theorem vanDerPolCubicDictionary_def (x : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolCubicDictionary x =
      !₂[1, x 0, x 1, (x 0) ^ 2, x 0 * x 1, (x 1) ^ 2,
        (x 0) ^ 3, (x 0) ^ 2 * x 1, x 0 * (x 1) ^ 2, (x 1) ^ 3] := by
  rfl

/-- Constant observable $\psi_0(x) = 1$ in `vanDerPolCubicDictionary`. -/
@[simp, grind =]
theorem vanDerPolCubicDictionary_zero (x : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolCubicDictionary x 0 = 1 := by
  rfl

/-- `vanDerPolCubicDictionary` satisfies `IsStandardDictionary` ($2 \le 9$). -/
theorem isStandardDictionary_vanDerPolCubicDictionary :
    IsStandardDictionary vanDerPolCubicDictionary (by decide : 2 ≤ 9) where
  zero_eq_one _ := rfl
  coord_eq x j := by fin_cases j <;> rfl

/-- All 9 non-constant observables in `vanDerPolCubicDictionary` vanish at $x = 0$. -/
@[simp, grind =]
theorem vanDerPolCubicDictionary_origin_succ (j : Fin 9) :
    vanDerPolCubicDictionary 0 j.succ = 0 := by
  fin_cases j <;> simp [vanDerPolCubicDictionary_def]

/-- Global continuity of `vanDerPolCubicDictionary`. -/
theorem continuous_vanDerPolCubicDictionary : Continuous vanDerPolCubicDictionary := by
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ fun k : Fin 10 ↦
      ![(1 : ℝ), x 0, x 1, (x 0) ^ 2, x 0 * x 1, (x 1) ^ 2,
        (x 0) ^ 3, (x 0) ^ 2 * x 1, x 0 * (x 1) ^ 2, (x 1) ^ 3] k) := by
    refine continuous_pi fun k ↦ ?_
    have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have hx1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    fin_cases k <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val] <;> fun_prop
  have hvec : vanDerPolCubicDictionary = fun x ↦ WithLp.toLp 2 (fun k : Fin 10 ↦
      ![(1 : ℝ), x 0, x 1, (x 0) ^ 2, x 0 * x 1, (x 1) ^ 2,
        (x 0) ^ 3, (x 0) ^ 2 * x 1, x 0 * (x 1) ^ 2, (x 1) ^ 3] k) := by
    funext x
    refine PiLp.ext fun k ↦ ?_
    rfl
  rw [hvec]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 10 ↦ ℝ)).comp hcoord

/-- The 10 observables of `vanDerPolCubicDictionary` realized as bounded continuous functions
$\psi_j \in C_b(\Omega)$ on the compact domain $\Omega = [-2, 2]^2$. -/
noncomputable def vanDerPolCubicObsBounded (j : Fin 10) : ↥vanDerPolDomain →ᵇ ℝ :=
  @BoundedContinuousFunction.mkOfCompact (↥vanDerPolDomain) ℝ _ _
    (isCompact_iff_compactSpace.mp isCompact_vanDerPolDomain)
    ⟨fun x ↦ vanDerPolCubicDictionary x.1 j,
      ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp
        continuous_vanDerPolCubicDictionary)).comp continuous_subtype_val⟩

/-- Pointwise evaluation of `vanDerPolCubicObsBounded`. -/
@[simp, grind =]
theorem vanDerPolCubicObsBounded_apply (j : Fin 10) (x : ↥vanDerPolDomain) :
    vanDerPolCubicObsBounded j x = vanDerPolCubicDictionary x.1 j := by
  rfl

private def vanDerPolExpTuple (k : Fin 10) : Fin 4 × Fin 4 :=
  ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3)] k

private def vanDerPolExpIndex (p q : Fin 4) : Fin 10 :=
  if p = 0 ∧ q = 0 then 0
  else if p = 1 ∧ q = 0 then 1
  else if p = 0 ∧ q = 1 then 2
  else if p = 2 ∧ q = 0 then 3
  else if p = 1 ∧ q = 1 then 4
  else if p = 0 ∧ q = 2 then 5
  else if p = 3 ∧ q = 0 then 6
  else if p = 2 ∧ q = 1 then 7
  else if p = 1 ∧ q = 2 then 8
  else 9

/-- Explicit bijection between `Fin 10` and the degree-`≤ 3` bivariate exponent pairs
$\{(p, q) \in [0:3]^2 \mid p + q \le 3\}$ (Section 5.1, line 398). -/
def vanDerPolMonomialExps :
    Fin 10 ≃ {e : Fin 4 × Fin 4 // e.1.1 + e.2.1 ≤ 3} where
  toFun k := ⟨vanDerPolExpTuple k, by fin_cases k <;> decide⟩
  invFun e := vanDerPolExpIndex e.1.1 e.1.2
  left_inv k := by fin_cases k <;> decide
  right_inv e := by
    rcases e with ⟨⟨p, q⟩, hpq⟩
    apply Subtype.ext
    fin_cases p <;> fin_cases q <;> first | exact False.elim (by revert hpq; decide) | rfl

/-- Every entry of `vanDerPolCubicDictionary x` equals the monomial $x_0^p x_1^q$ indexed by
`vanDerPolMonomialExps`. -/
theorem vanDerPolCubicDictionary_eq_monomial (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 10) :
    vanDerPolCubicDictionary x k =
      (x 0) ^ (vanDerPolMonomialExps k).1.1.1 * (x 1) ^ (vanDerPolMonomialExps k).1.2.1 := by
  fin_cases k <;>
    simp [vanDerPolCubicDictionary_def, vanDerPolMonomialExps, vanDerPolExpTuple, pow_two,
      pow_three]

/-- The set $\{(p, q) \in [0:3]^2 \mid p + q \le 3\}$ has cardinality exactly $10$ ($M = 9$). -/
theorem card_vanDerPol_monomial_exps :
    Fintype.card {e : Fin 4 × Fin 4 // e.1.1 + e.2.1 ≤ 3} = 10 := by
  simpa using (Fintype.card_congr vanDerPolMonomialExps).symm

/-- Quadratic MPC stage cost $\ell(x, u) = \|x\|_{I_2}^2 + \|u\|_{10^{-2} I_1}^2$ for the
van-der-Pol benchmark (Section 5.1, line 401). -/
noncomputable def vanDerPolStageCost (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  weightedQuadForm (1 : Matrix (Fin 2) (Fin 2) ℝ) x +
    weightedQuadForm ((1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) u

/-- Unfolding definition of `vanDerPolStageCost`. -/
theorem vanDerPolStageCost_def (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    vanDerPolStageCost x u =
      weightedQuadForm (1 : Matrix (Fin 2) (Fin 2) ℝ) x +
        weightedQuadForm ((1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) u := by
  rfl

/-- Coordinate expansion of `vanDerPolStageCost`:
$\ell(x, u) = x_1^2 + x_2^2 + \frac{1}{100} u_1^2$. -/
theorem vanDerPolStageCost_eq (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    vanDerPolStageCost x u = (x 0) ^ 2 + (x 1) ^ 2 + (1 / 100 : ℝ) * (u 0) ^ 2 := by
  rw [vanDerPolStageCost_def, weightedQuadForm_one, weightedQuadForm_smul_one,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_one]

/-- `vanDerPolStageCost` vanishes at $(0, 0)$. -/
@[simp, grind =]
theorem vanDerPolStageCost_zero : vanDerPolStageCost 0 0 = 0 := by
  simp [vanDerPolStageCost_eq]

/-- `vanDerPolStageCost` is nonnegative everywhere. -/
theorem vanDerPolStageCost_nonneg (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) : 0 ≤ vanDerPolStageCost x u := by
  rw [vanDerPolStageCost_eq]
  positivity

/-- `vanDerPolStageCost` is strictly positive definite: $\ell(x, u) = 0 \iff x = 0 \land u = 0$. -/
theorem vanDerPolStageCost_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    vanDerPolStageCost x u = 0 ↔ x = 0 ∧ u = 0 := by
  rw [vanDerPolStageCost_eq]
  constructor
  · intro h
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (u 0)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (u 0)]
    have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (u 0)]
    exact ⟨PiLp.ext fun i ↦ by fin_cases i <;> assumption,
      PiLp.ext fun i ↦ by fin_cases i; exact hu0⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Continuity of `vanDerPolStageCost` on $\mathbb{R}^2 \times \mathbb{R}^1$. -/
theorem continuous_vanDerPolStageCost : Continuous (Function.uncurry vanDerPolStageCost) := by
  have h_eq : Function.uncurry vanDerPolStageCost = fun p : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 1) ↦ (p.1 0) ^ 2 + (p.1 1) ^ 2 + (1 / 100 : ℝ) * (p.2 0) ^ 2 := by
    funext p
    exact vanDerPolStageCost_eq p.1 p.2
  rw [h_eq]
  have hx0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  have hx1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ p.1 1) :=
    (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  have hu0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  fun_prop

/-- Existence of an optimal finite-horizon MPC control sequence for the van-der-Pol benchmark
(via `exists_isOptimalMPCSeq` and compactness of `vanDerPolInputSet`). -/
theorem vanDerPol_exists_isOptimalMPCSeq
    (F_hat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
    (hF_cont : ContinuousOn (Function.uncurry F_hat) (Set.univ ×ˢ vanDerPolInputSet))
    (N : ℕ) (x_init d_hat x_bar : EuclideanSpace ℝ (Fin 2))
    (u_bar : EuclideanSpace ℝ (Fin 1)) :
    ∃ u_star : ℕ → EuclideanSpace ℝ (Fin 1),
      IsOptimalMPCSeq vanDerPolStageCost F_hat vanDerPolInputSet N
        x_init d_hat x_bar u_bar u_star :=
  exists_isOptimalMPCSeq ⟨0, zero_mem_vanDerPolInputSet⟩ isCompact_vanDerPolInputSet
    hF_cont continuous_vanDerPolStageCost N x_init d_hat x_bar u_bar

/-- **Joint Intended-Domain Benchmark Verification for the Van-der-Pol Oscillator (Section 5.1)**:
On the RK4-discretized van-der-Pol system `F = vanDerPolRK4Step vanDerPolNu vanDerPolDt`
($\nu = 0.1, \Delta t = 0.05$) with compact convex $\Omega = [-2, 2]^2$, initial state
$x^0 = (1, 1)^\top \in \Omega$, compact convex $\mathbb{U} = [-2, 2]$
($0 \in \mathrm{int}(\mathbb{U})$), 10-monomial cubic dictionary `vanDerPolCubicDictionary`
($M = 9$), quadratic stage cost `vanDerPolStageCost`, horizon $N = 50$, and arbitrary SafEDMD
matrices $(A, b, B)$:
1. $F$ is genuinely non-control-affine even when restricted to $\Omega \times \mathbb{U}$,
2. $(0, 0)$ is a joint equilibrium of $F$ and the SafEDMD surrogate $\widehat{F}$,
3. Algorithm 1 (`IsOffsetFreeMPCClosedLoop` at $N = 50$ for the origin setpoint) is witnessed
   with identically zero modeling error $w(k) \equiv 0$, zero disturbance estimate
   $\hat{d}(k) \equiv 0$, and observer convergence. -/
theorem vanDerPol_safEDMD_offsetFree_benchmark
    (A : Matrix (Fin 9) (Fin 9) ℝ) (b : Fin 1 → Fin 9 → ℝ)
    (B : Fin 1 → Matrix (Fin 9) (Fin 9) ℝ) :
    let hn : 2 ≤ 9 := by decide
    let F := vanDerPolRK4Step vanDerPolNu vanDerPolDt
    let F_hat := bilinearEDMDSurrogate hn (safEDMDMatrix0 A)
      (fun i ↦ safEDMDMatrixCtrl (b i) (B i)) vanDerPolCubicDictionary
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let x_tilde := observerPrediction F_hat 0 x u
    let x_hat := observerMemoryState x
    let d_hat := observerDisturbance F_hat 0 x u
    ¬ IsControlAffineOn F vanDerPolDomain vanDerPolInputSet ∧
      ¬ IsControlAffine F ∧
      IsCompact vanDerPolDomain ∧
      Convex ℝ vanDerPolDomain ∧
      vanDerPolInitState ∈ vanDerPolDomain ∧
      IsCompact vanDerPolInputSet ∧
      Convex ℝ vanDerPolInputSet ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior vanDerPolInputSet ∧
      IsStandardDictionary vanDerPolCubicDictionary hn ∧
      IsSystemEquilibrium F 0 0 ∧
      IsSystemEquilibrium F_hat 0 0 ∧
      IsReferenceFeasible F_hat id vanDerPolInputSet 0 0 0 0 ∧
      IsOptimalReference vanDerPolStageCost F_hat id vanDerPolInputSet 0 0 0 0 ∧
      IsOptimalMPCSeq vanDerPolStageCost F_hat vanDerPolInputSet 50 0 0 0 0 (fun _ ↦ 0) ∧
      IsOffsetFreeMPCClosedLoop F F_hat vanDerPolStageCost vanDerPolStageCost id
        vanDerPolInputSet 50 0 x u x_tilde x_hat d_hat (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) ∧
      Bornology.IsBounded (Set.range (modelingError F F_hat x u)) ∧
      Tendsto (fun k ↦ x k - x_tilde k) atTop (𝓝 0) ∧
      Tendsto d_hat atTop (𝓝 0) ∧
      id (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  dsimp only
  let hn : 2 ≤ 9 := by decide
  let F := vanDerPolRK4Step vanDerPolNu vanDerPolDt
  let F_hat := bilinearEDMDSurrogate hn (safEDMDMatrix0 A)
    (fun i ↦ safEDMDMatrixCtrl (b i) (B i)) vanDerPolCubicDictionary
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hF0 : IsSystemEquilibrium F 0 0 :=
    isSystemEquilibrium_origin_vanDerPolRK4Step vanDerPolNu vanDerPolDt
  rcases safEDMD_zero_modelingError_at_origin hn A b B vanDerPolCubicDictionary
    hF0 vanDerPolCubicDictionary_origin_succ zero_mem_vanDerPolInputSet
    vanDerPolStageCost_zero vanDerPolStageCost_nonneg 50 with
    ⟨hFhat0, hmod, hd, hmpc, _⟩
  have hFhat0_eq : F_hat 0 0 = 0 := (isSystemEquilibrium_iff F_hat 0 0).mp hFhat0
  have htraj : IsSystemTrajectory F x u :=
    (isSystemTrajectory_const_iff F 0 0).mpr hF0
  have hobs : IsObserverSequence F_hat x u
      (observerPrediction F_hat 0 x u) (observerMemoryState x)
      (observerDisturbance F_hat 0 x u) :=
    isObserverSequence_observerRollout F_hat 0 x u
  have hw : Tendsto (modelingError F F_hat x u) atTop (𝓝 0) := by
    have h_eq : modelingError F F_hat x u = fun _ ↦ 0 := funext hmod
    rw [h_eq]
    exact tendsto_const_nhds
  have href : IsReferenceFeasible F_hat id vanDerPolInputSet 0 0 0 0 :=
    ⟨by rw [hFhat0_eq, add_zero], rfl, zero_mem_vanDerPolInputSet⟩
  have href_opt (d : EuclideanSpace ℝ (Fin 2)) (hd0 : d = 0) :
      IsOptimalReference vanDerPolStageCost F_hat id vanDerPolInputSet 0 d 0 0 := by
    subst hd0
    rw [isOptimalReference_iff]
    refine ⟨href, fun x' u' _ ↦ ?_⟩
    rw [vanDerPolStageCost_zero]
    exact vanDerPolStageCost_nonneg x' u'
  have hmpc_d (k : ℕ) :
      IsOptimalMPCSeq vanDerPolStageCost F_hat vanDerPolInputSet 50
        (x k) (observerDisturbance F_hat 0 x u k) 0 0 (fun _ ↦ 0) := by
    rw [show x k = 0 from rfl, show observerDisturbance F_hat 0 x u k = 0 from hd k]
    exact hmpc
  have hcl : IsOffsetFreeMPCClosedLoop F F_hat vanDerPolStageCost vanDerPolStageCost id
      vanDerPolInputSet 50 0 x u (observerPrediction F_hat 0 x u)
      (observerMemoryState x) (observerDisturbance F_hat 0 x u)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) :=
    ⟨by decide, observerDisturbance_zero F_hat 0 x u, htraj,
      fun k ↦ href_opt _ (hd k), hmpc_d, fun _ ↦ rfl, hobs⟩
  rcases theorem1_observer_convergence_rollout 0 htraj hw with ⟨hb, herr, hdt⟩
  exact ⟨not_isControlAffineOn_vanDerPolRK4Step, not_isControlAffine_vanDerPolRK4Step,
    isCompact_vanDerPolDomain, convex_vanDerPolDomain, vanDerPolInitState_mem_domain,
    isCompact_vanDerPolInputSet, convex_vanDerPolInputSet, zero_mem_interior_vanDerPolInputSet,
    isStandardDictionary_vanDerPolCubicDictionary, hF0, hFhat0, href, href_opt 0 rfl, hmpc,
    hcl, hb, herr, hdt, rfl⟩

end DictionaryAndBenchmark

end Papers.arxiv_2504_10954

end
