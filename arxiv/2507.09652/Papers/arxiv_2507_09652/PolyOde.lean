module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Niklas Boers,
   "Machine-Precision Prediction of Low-Dimensional Chaotic Systems from Noise-Free Data",
   arXiv:2507.09652 (v1), https://arxiv.org/abs/2507.09652. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2507_09652.DynamicalSystems

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Polynomial ODE Solution for RK4 Lorenz-63

Formalization of the autonomous fourth-order Runge--Kutta ($\mathsf{RK4}$) discrete-time solver,
temporal subsampling, symbolic polynomial representation of the $\mathsf{RK4}$ Lorenz-63
propagator, explicit one-step leading polynomial terms, and exact Fibonacci degree growth
$(F_{4k+1}, F_{4k+2}, F_{4k+2})$ for `arXiv:2507.09652v2` (*"Machine-Precision Prediction of
Low-Dimensional Chaotic Systems from Noise-Free Data"* by Christof Schötz and Niklas Boers),
proved under standard Lean axioms.

## Main declarations

- **Autonomous fourth-order Runge--Kutta procedure and temporal subsampling**:
  - `Papers.arxiv_2507_09652.rk4Step`,
    `Papers.arxiv_2507_09652.rk4`,
    `Papers.arxiv_2507_09652.rk4_of_eq_zero`,
    `Papers.arxiv_2507_09652.rk4_add`,
    `Papers.arxiv_2507_09652.rk4_mul`,
    `Papers.arxiv_2507_09652.map_rk4Step`,
    `Papers.arxiv_2507_09652.map_rk4`.
- **Symbolic Lorenz-63 RK4 polynomial tuple and evaluation bridges**:
  - `Papers.arxiv_2507_09652.lorenz63PolyMap`,
    `Papers.arxiv_2507_09652.rk4Lorenz63Poly`,
    `Papers.arxiv_2507_09652.eval_rk4Lorenz63Poly`,
    `Papers.arxiv_2507_09652.aeval_rk4Lorenz63Poly`,
    `Papers.arxiv_2507_09652.eq_rk4Lorenz63Poly_of_eval`.
- **One-step RK4 Lorenz-63 leading polynomial decomposition**:
  - `Papers.arxiv_2507_09652.rk4Lorenz63Poly_one_mul_form`,
    `Papers.arxiv_2507_09652.rk4Lorenz63Poly_one`.
- **Exact Fibonacci polynomial degree growth and subsampling corollaries**:
  - `Papers.arxiv_2507_09652.rk4Lorenz63Poly_totalDegree`,
    `Papers.arxiv_2507_09652.totalDegree_rk4Lorenz63Poly_zero`,
    `Papers.arxiv_2507_09652.totalDegree_rk4Lorenz63Poly_one`,
    `Papers.arxiv_2507_09652.totalDegree_rk4Lorenz63Poly_two`,
    `Papers.arxiv_2507_09652.sup_totalDegree_rk4Lorenz63Poly`,
    `Papers.arxiv_2507_09652.sup_totalDegree_rk4Lorenz63Poly_one`,
    `Papers.arxiv_2507_09652.sup_totalDegree_rk4Lorenz63Poly_two`,
    `Papers.arxiv_2507_09652.sup_totalDegree_rk4Lorenz63Poly_standard`,
    `Papers.arxiv_2507_09652.not_exists_mvPolynomial_le_of_lt_fib`,
    `Papers.arxiv_2507_09652.not_exists_mvPolynomial_le_sixteen_rk4_standardLorenz63`.

## Source correspondence

- Autonomous $\mathsf{RK4}$ definition (`sec_app_polyode.tex`) and
  temporal subsampling (`sec_setup.tex`, and `sec_intro.tex`):
  `rk4Step`, `rk4`, `rk4_add`, `rk4_mul`.
- Symbolic $\mathsf{RK4}$ Lorenz-63 polynomial propagator (`sec_app_polyode.tex`):
  `lorenz63PolyMap`, `rk4Lorenz63Poly`, `eval_rk4Lorenz63Poly`.
- One-step $\mathsf{RK4}$ Lorenz-63 leading-term theorem (`sec_app_polyode.tex`):
  `rk4Lorenz63Poly_one_mul_form`, `rk4Lorenz63Poly_one`.
- $k$-step Fibonacci degree theorem (`sec_app_polyode.tex`, `sec_intro.tex`, `sec_results.tex`):
  `rk4Lorenz63Poly_totalDegree`, `sup_totalDegree_rk4Lorenz63Poly`,
  `sup_totalDegree_rk4Lorenz63Poly_one`, `sup_totalDegree_rk4Lorenz63Poly_two`,
  `not_exists_mvPolynomial_le_of_lt_fib`,
  `not_exists_mvPolynomial_le_sixteen_rk4_standardLorenz63`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_09652

/-! ### Autonomous Fourth-Order Runge--Kutta Procedure -/

/-- Single step of the classical autonomous fourth-order Runge--Kutta ($\mathsf{RK4}$) scheme
for $\dot u = f(u)$ from initial state `u₀` with step size `h`. -/
public noncomputable abbrev rk4Step {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E)
    (u₀ : E) (h : ℝ) : E :=
  _root_.rk4Step (fun _ ↦ f) h 0 u₀

/-- Pointwise defining equation for `rk4Step`. -/
theorem rk4Step_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (u₀ : E) (h : ℝ) :
    rk4Step f u₀ h =
      let w₁ := f u₀
      let w₂ := f (u₀ + (h / 2) • w₁)
      let w₃ := f (u₀ + (h / 2) • w₂)
      let w₄ := f (u₀ + h • w₃)
      u₀ + (h / 6) • (w₁ + (2 : ℝ) • w₂ + (2 : ℝ) • w₃ + w₄) := by
  simpa only [rk4Step, _root_.rk4Stage1_apply, _root_.rk4Stage2_apply, _root_.rk4Stage3_apply,
    _root_.rk4Stage4_apply] using
    _root_.rk4Step_eq_add_div_six_smul (fun _ ↦ f) h 0 u₀

/-- Unapplied defining equation for `rk4Step`. -/
theorem rk4Step_def {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) :
    rk4Step f = fun u₀ h ↦
      let w₁ := f u₀
      let w₂ := f (u₀ + (h / 2) • w₁)
      let w₃ := f (u₀ + (h / 2) • w₂)
      let w₄ := f (u₀ + h • w₃)
      u₀ + (h / 6) • (w₁ + (2 : ℝ) • w₂ + (2 : ℝ) • w₃ + w₄) := by
  funext u₀ h
  exact rk4Step_apply f u₀ h

/-- At zero time step `h = 0`, one `rk4Step` leaves the initial state unchanged. -/
theorem rk4Step_zero_step {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (u₀ : E) :
    rk4Step f u₀ 0 = u₀ :=
  _root_.rk4Step_zero (fun _ ↦ f) 0 u₀

/-- An equilibrium `f u₀ = 0` is a fixed point of `rk4Step` for every step size `h`. -/
theorem rk4Step_of_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → E} {u₀ : E}
    (hf : f u₀ = 0) (h : ℝ) :
    rk4Step f u₀ h = u₀ :=
  _root_.rk4Step_eq_self_of_equilibrium (fun _ ↦ hf) h 0

/-- Recursive $k$-step autonomous fourth-order Runge--Kutta ($\mathsf{RK4}$) trajectory:
`rk4 f u₀ h 0 = u₀` and `rk4 f u₀ h (k + 1) = rk4Step f (rk4 f u₀ h k) h`. -/
public noncomputable abbrev rk4 {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (u₀ : E)
    (h : ℝ) : ℕ → E :=
  _root_.rk4Trajectory (fun _ ↦ f) h 0 u₀

/-- Value of `rk4` at step `0`. -/
theorem rk4_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (u₀ : E) (h : ℝ) :
    rk4 f u₀ h 0 = u₀ :=
  _root_.rk4Trajectory_zero (fun _ ↦ f) h 0 u₀

/-- One-step recurrence for `rk4`. -/
theorem rk4_succ {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (u₀ : E) (h : ℝ)
    (k : ℕ) :
    rk4 f u₀ h (k + 1) = rk4Step f (rk4 f u₀ h k) h := by
  rw [rk4, _root_.rk4Trajectory_succ, _root_.rk4Step_autonomous_eq (x₂ := 0)]

/-- An equilibrium `f u₀ = 0` is a fixed point of `rk4` at every step count `k`. -/
theorem rk4_of_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → E} {u₀ : E}
    (hf : f u₀ = 0) (h : ℝ) (k : ℕ) :
    rk4 f u₀ h k = u₀ :=
  _root_.rk4Trajectory_eq_self_of_equilibrium (fun _ ↦ hf) h 0 k

/-- Unapplied defining equation for `rk4` as iteration of `rk4Step`. -/
theorem rk4_def {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (u₀ : E) (h : ℝ) :
    rk4 f u₀ h = fun k ↦ (fun u ↦ rk4Step f u h)^[k] u₀ := by
  funext k
  induction k with
  | zero => exact rk4_zero f u₀ h
  | succ k ih =>
    rw [rk4_succ, ih, Function.iterate_succ_apply']

/-- One step of `rk4` equals `rk4Step`. -/
theorem rk4_one {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (u₀ : E) (h : ℝ) :
    rk4 f u₀ h 1 = rk4Step f u₀ h := by
  rw [rk4_succ, rk4_zero]

/-- Recursive formulation `rk4 f u₀ h (k + 1) = rk4 f (rk4 f u₀ h k) h 1`. -/
theorem rk4_succ_eq_rk4_one {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (u₀ : E)
    (h : ℝ) (k : ℕ) :
    rk4 f u₀ h (k + 1) = rk4 f (rk4 f u₀ h k) h 1 := by
  rw [rk4_succ, rk4_one]

/-- `rk4` after `k` steps agrees with the `k`-fold iterate of `fun u ↦ rk4Step f u h`. -/
theorem rk4_eq_iterate {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (u₀ : E) (h : ℝ)
    (k : ℕ) :
    rk4 f u₀ h k = (fun u ↦ rk4Step f u h)^[k] u₀ :=
  congrFun (rk4_def f u₀ h) k

/-- Semigroup property of `rk4`: advancing `j + k` steps equals advancing `j` steps followed by
`k` steps. -/
theorem rk4_add {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (u₀ : E) (h : ℝ)
    (j k : ℕ) :
    rk4 f u₀ h (j + k) = rk4 f (rk4 f u₀ h j) h k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, rk4_succ, ih, rk4_succ]

/-- Temporal subsampling identity: taking every `k`-th state of an `rk4` trajectory (`j * k`
solver steps) equals `j` iterations of the `k`-step `rk4` propagator. -/
theorem rk4_mul {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (u₀ : E) (h : ℝ)
    (j k : ℕ) :
    rk4 f u₀ h (j * k) = (fun u ↦ rk4 f u h k)^[j] u₀ := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul, rk4_add, ih, Function.iterate_succ_apply']

/-- Any `ℝ`-linear map `Φ` intertwining vector fields `fE` and `fF` commutes with `rk4Step`. -/
theorem map_rk4Step {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (Φ : E →ₗ[ℝ] F) {fE : E → E} {fF : F → F} (hΦ : ∀ u, Φ (fE u) = fF (Φ u))
    (u₀ : E) (h : ℝ) :
    Φ (rk4Step fE u₀ h) = rk4Step fF (Φ u₀) h := by
  simp only [rk4Step_apply, map_add, map_smul, hΦ]

/-- Any `ℝ`-linear map `Φ` intertwining vector fields `fE` and `fF` commutes with `k`-step
`rk4` integration for every `k : ℕ`. -/
theorem map_rk4 {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (Φ : E →ₗ[ℝ] F) {fE : E → E} {fF : F → F} (hΦ : ∀ u, Φ (fE u) = fF (Φ u))
    (u₀ : E) (h : ℝ) (k : ℕ) :
    Φ (rk4 fE u₀ h k) = rk4 fF (Φ u₀) h k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rk4_succ, map_rk4Step Φ hΦ, ih, rk4_succ]

/-! ### Symbolic Lorenz-63 RK4 Polynomial Propagator and Evaluation Bridges -/

/-- Symbolic Lorenz-63 vector field acting on 3-tuples of multivariate polynomials
`Fin 3 → MvPolynomial (Fin 3) ℝ`. -/
noncomputable def lorenz63PolyMap (a b c : ℝ)
    (u : Fin 3 → MvPolynomial (Fin 3) ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![MvPolynomial.C a * (u 1 - u 0),
    u 0 * (MvPolynomial.C b - u 2) - u 1,
    u 0 * u 1 - MvPolynomial.C c * u 2]

/-- Defining equation for `lorenz63PolyMap`. -/
theorem lorenz63PolyMap_def (a b c : ℝ) :
    lorenz63PolyMap a b c = fun u ↦
      ![MvPolynomial.C a * (u 1 - u 0),
        u 0 * (MvPolynomial.C b - u 2) - u 1,
        u 0 * u 1 - MvPolynomial.C c * u 2] := by
  rfl

@[simp, grind =]
theorem lorenz63PolyMap_zero (a b c : ℝ) (u : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    lorenz63PolyMap a b c u 0 = MvPolynomial.C a * (u 1 - u 0) := by
  rfl

@[simp, grind =]
theorem lorenz63PolyMap_one (a b c : ℝ) (u : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    lorenz63PolyMap a b c u 1 = u 0 * (MvPolynomial.C b - u 2) - u 1 := by
  rfl

@[simp, grind =]
theorem lorenz63PolyMap_two (a b c : ℝ) (u : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    lorenz63PolyMap a b c u 2 = u 0 * u 1 - MvPolynomial.C c * u 2 := by
  rfl

/-- Applying `lorenz63PolyMap` to `![X 0, X 1, X 2]` recovers `lorenz63MvPoly`. -/
@[simp]
theorem lorenz63PolyMap_X (a b c : ℝ) :
    lorenz63PolyMap a b c ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] =
      lorenz63MvPoly a b c := by
  ext i
  fin_cases i <;> simp

/-- Symbolic multivariate polynomial tuple in `(X 0, X 1, X 2)` representing `k` steps of
autonomous `rk4` with step size `h` applied to the parameterized Lorenz-63 system. -/
noncomputable def rk4Lorenz63Poly (a b c h : ℝ) (k : ℕ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  rk4 (lorenz63PolyMap a b c) ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] h k

/-- Defining equation for `rk4Lorenz63Poly`. -/
theorem rk4Lorenz63Poly_def (a b c h : ℝ) (k : ℕ) :
    rk4Lorenz63Poly a b c h k =
      rk4 (lorenz63PolyMap a b c)
        ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] h k := by
  rfl

@[simp, grind =]
theorem rk4Lorenz63Poly_zero (a b c h : ℝ) :
    rk4Lorenz63Poly a b c h 0 = ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] := by
  rfl

theorem rk4Lorenz63Poly_succ (a b c h : ℝ) (k : ℕ) :
    rk4Lorenz63Poly a b c h (k + 1) =
      rk4Step (lorenz63PolyMap a b c) (rk4Lorenz63Poly a b c h k) h := by
  rfl

/-- Evaluating `rk4Lorenz63Poly a b c h k` at any initial state `u₀ : EuclideanSpace ℝ (Fin 3)`
recovers the numerical `k`-step `rk4` state `rk4 (lorenz63Field a b c) u₀ h k`. -/
theorem eval_rk4Lorenz63Poly (a b c h : ℝ) (k : ℕ) (u₀ : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (fun i ↦ MvPolynomial.eval u₀.ofLp (rk4Lorenz63Poly a b c h k i)) =
      rk4 (lorenz63Field a b c) u₀ h k := by
  let Φ : (Fin 3 → MvPolynomial (Fin 3) ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun P ↦ WithLp.toLp 2 (fun i ↦ MvPolynomial.eval u₀.ofLp (P i))
      map_add' := fun P Q ↦ by ext i; simp
      map_smul' := fun r P ↦ by ext i; simp [Algebra.smul_def] }
  have hΦ : ∀ P, Φ (lorenz63PolyMap a b c P) = lorenz63Field a b c (Φ P) := fun P ↦ by
    ext i; fin_cases i <;> simp [Φ]
  have hinit : Φ ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] = u₀ := by
    ext i; fin_cases i <;> simp [Φ]
  simpa only [Φ, LinearMap.coe_mk, AddHom.coe_mk, rk4Lorenz63Poly_def, hinit] using
    map_rk4 Φ hΦ ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] h k

@[simp]
theorem eval_rk4Lorenz63Poly_apply (a b c h : ℝ) (k : ℕ) (u₀ : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    MvPolynomial.eval u₀.ofLp (rk4Lorenz63Poly a b c h k i) =
      rk4 (lorenz63Field a b c) u₀ h k i :=
  congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (eval_rk4Lorenz63Poly a b c h k u₀)

/-- Evaluating `rk4Lorenz63Poly 10 28 (8 / 3) h k` at `u₀` recovers the `k`-step `rk4`
propagator of `standardLorenz63Field`. -/
theorem eval_rk4Lorenz63Poly_standard (h : ℝ) (k : ℕ) (u₀ : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (fun i ↦ MvPolynomial.eval u₀.ofLp (rk4Lorenz63Poly 10 28 (8 / 3) h k i)) =
      rk4 standardLorenz63Field u₀ h k := by
  rw [standardLorenz63Field_def, eval_rk4Lorenz63Poly]

/-- Substituting any polynomial tuple `V : Fin 3 → MvPolynomial (Fin 3) ℝ` into
`rk4Lorenz63Poly a b c h k` via `MvPolynomial.aeval V` yields
`rk4 (lorenz63PolyMap a b c) V h k`. -/
theorem aeval_rk4Lorenz63Poly (a b c h : ℝ) (k : ℕ)
    (V : Fin 3 → MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    MvPolynomial.aeval V (rk4Lorenz63Poly a b c h k i) =
      rk4 (lorenz63PolyMap a b c) V h k i := by
  let Φ : (Fin 3 → MvPolynomial (Fin 3) ℝ) →ₗ[ℝ] (Fin 3 → MvPolynomial (Fin 3) ℝ) :=
    { toFun := fun P j ↦ MvPolynomial.aeval V (P j)
      map_add' := fun P Q ↦ by ext j; simp
      map_smul' := fun r P ↦ by ext j; simp }
  have hΦ : ∀ P, Φ (lorenz63PolyMap a b c P) = lorenz63PolyMap a b c (Φ P) := fun P ↦ by
    ext j; fin_cases j <;> simp [Φ]
  have hinit : Φ ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] = V := by
    ext j; fin_cases j <;> simp [Φ]
  have hmap :=
    congrFun (map_rk4 Φ hΦ ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] h k) i
  simpa only [Φ, LinearMap.coe_mk, AddHom.coe_mk, rk4Lorenz63Poly_def, hinit] using hmap

/-- Any polynomial tuple `P` whose evaluation on `EuclideanSpace ℝ (Fin 3)` agrees everywhere with
the `k`-step `rk4` Lorenz-63 propagator coincides identically with `rk4Lorenz63Poly a b c h k`. -/
theorem eq_rk4Lorenz63Poly_of_eval {a b c h : ℝ} {k : ℕ}
    {P : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hP : ∀ u₀ : EuclideanSpace ℝ (Fin 3),
      WithLp.toLp 2 (fun i ↦ MvPolynomial.eval u₀.ofLp (P i)) =
        rk4 (lorenz63Field a b c) u₀ h k) :
    P = rk4Lorenz63Poly a b c h k := by
  funext i
  apply MvPolynomial.funext
  intro x
  have hx : MvPolynomial.eval x (P i) = rk4 (lorenz63Field a b c) (WithLp.toLp 2 x) h k i :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (hP (WithLp.toLp 2 x))
  exact hx.trans (eval_rk4Lorenz63Poly_apply a b c h k (WithLp.toLp 2 x) i).symm

/-! ### Polynomial Total-Degree and Remainder Helpers -/

private lemma totalDegree_C_mul_le {σ : Type*} (r : ℝ) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.C r * p).totalDegree ≤ p.totalDegree := by
  calc
    (MvPolynomial.C r * p).totalDegree
        ≤ (MvPolynomial.C r : MvPolynomial σ ℝ).totalDegree + p.totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ = p.totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]

private lemma totalDegree_neg_eq {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree = p.totalDegree := by
  have hle : ∀ q : MvPolynomial σ ℝ, (-q).totalDegree ≤ q.totalDegree := fun q ↦ by
    have hrew : -q = MvPolynomial.C (-1) * q := by rw [map_neg, map_one, neg_one_mul]
    rw [hrew]
    exact totalDegree_C_mul_le (-1) q
  exact le_antisymm (hle p) (by simpa only [neg_neg] using hle (-p))

private lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (by rw [totalDegree_neg_eq])

private lemma totalDegree_C_mul_eq {σ : Type*} {r : ℝ} (hr : r ≠ 0) {p : MvPolynomial σ ℝ}
    (hp : p ≠ 0) :
    (MvPolynomial.C r * p).totalDegree = p.totalDegree := by
  have hCr : (MvPolynomial.C r : MvPolynomial σ ℝ) ≠ 0 := by
    intro h0
    exact hr (by simpa using congrArg (MvPolynomial.eval (0 : σ → ℝ)) h0)
  rw [MvPolynomial.totalDegree_mul_of_isDomain hCr hp, MvPolynomial.totalDegree_C, zero_add]

private lemma totalDegree_smul_eq {σ : Type*} {r : ℝ} (hr : r ≠ 0) {p : MvPolynomial σ ℝ}
    (hp : p ≠ 0) :
    (r • p).totalDegree = p.totalDegree := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact totalDegree_C_mul_eq hr hp

private lemma totalDegree_pow_of_ne_zero {σ : Type*} {p : MvPolynomial σ ℝ} (hp : p ≠ 0)
    (n : ℕ) :
    (p ^ n).totalDegree = n * p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero n hp) hp, ih]
    ring

private lemma ne_zero_of_totalDegree_pos {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : 0 < p.totalDegree) : p ≠ 0 := by
  rintro rfl
  simp at hp

/-- `HasLeadC p r m d` decomposes `p = C r * m + q` with `q.totalDegree ≤ d`. -/
private def HasLeadC (p : MvPolynomial (Fin 3) ℝ) (r : ℝ) (m : MvPolynomial (Fin 3) ℝ)
    (d : ℕ) : Prop :=
  ∃ q : MvPolynomial (Fin 3) ℝ, q.totalDegree ≤ d ∧ p = MvPolynomial.C r * m + q

private lemma HasLeadC.congr_term {p : MvPolynomial (Fin 3) ℝ} {r₁ r₂ : ℝ}
    {m₁ m₂ : MvPolynomial (Fin 3) ℝ} {d : ℕ} (h : HasLeadC p r₁ m₁ d) (hr : r₁ = r₂)
    (hm : m₁ = m₂) : HasLeadC p r₂ m₂ d :=
  hr ▸ hm ▸ h

private lemma HasLeadC.totalDegree_le {p : MvPolynomial (Fin 3) ℝ} {r : ℝ}
    {m : MvPolynomial (Fin 3) ℝ} {d e : ℕ} (h : HasLeadC p r m d) (hm : m.totalDegree ≤ e)
    (hd : d ≤ e) : p.totalDegree ≤ e := by
  rcases h with ⟨q, hq, rfl⟩
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((totalDegree_C_mul_le r m).trans hm) (hq.trans hd))

private lemma HasLeadC.C_mul (s : ℝ) {p : MvPolynomial (Fin 3) ℝ} {r : ℝ}
    {m : MvPolynomial (Fin 3) ℝ} {d : ℕ} (h : HasLeadC p r m d) :
    HasLeadC (MvPolynomial.C s * p) (s * r) m d := by
  rcases h with ⟨q, hq, rfl⟩
  refine ⟨MvPolynomial.C s * q, (totalDegree_C_mul_le s q).trans hq, ?_⟩
  rw [map_mul]
  ring

private lemma HasLeadC.smul (s : ℝ) {p : MvPolynomial (Fin 3) ℝ} {r : ℝ}
    {m : MvPolynomial (Fin 3) ℝ} {d : ℕ} (h : HasLeadC p r m d) :
    HasLeadC (s • p) (s * r) m d := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact h.C_mul s

private lemma HasLeadC.add_left_le {p q : MvPolynomial (Fin 3) ℝ} {r : ℝ}
    {m : MvPolynomial (Fin 3) ℝ} {d : ℕ} (hp : p.totalDegree ≤ d) (hq : HasLeadC q r m d) :
    HasLeadC (p + q) r m d := by
  rcases hq with ⟨q', hq', rfl⟩
  exact ⟨p + q', (MvPolynomial.totalDegree_add p q').trans (max_le hp hq'), by ring⟩

private lemma HasLeadC.sub_right_le {p q : MvPolynomial (Fin 3) ℝ} {r : ℝ}
    {m : MvPolynomial (Fin 3) ℝ} {d : ℕ} (hp : HasLeadC p r m d) (hq : q.totalDegree ≤ d) :
    HasLeadC (p - q) r m d := by
  rcases hp with ⟨p', hp', rfl⟩
  refine ⟨p' - q, ?_, by ring⟩
  exact (totalDegree_sub_le p' q).trans (max_le hp' hq)

private lemma HasLeadC.sub_left_le {p q : MvPolynomial (Fin 3) ℝ} {r : ℝ}
    {m : MvPolynomial (Fin 3) ℝ} {d : ℕ} (hp : p.totalDegree ≤ d) (hq : HasLeadC q r m d) :
    HasLeadC (p - q) (-r) m d := by
  rcases hq with ⟨q', hq', rfl⟩
  refine ⟨p - q', (totalDegree_sub_le p q').trans (max_le hp hq'), ?_⟩
  rw [map_neg]
  ring

private lemma HasLeadC.mul (d : ℕ) {p₁ p₂ : MvPolynomial (Fin 3) ℝ} {r₁ r₂ : ℝ}
    {m₁ m₂ : MvPolynomial (Fin 3) ℝ} {d₁ e₁ d₂ e₂ : ℕ}
    (h₁ : HasLeadC p₁ r₁ m₁ d₁) (hm₁ : m₁.totalDegree ≤ e₁)
    (h₂ : HasLeadC p₂ r₂ m₂ d₂) (hm₂ : m₂.totalDegree ≤ e₂)
    (h12 : e₁ + d₂ ≤ d) (h21 : d₁ + e₂ ≤ d) (hrr : d₁ + d₂ ≤ d) :
    HasLeadC (p₁ * p₂) (r₁ * r₂) (m₁ * m₂) d := by
  rcases h₁ with ⟨q₁, hq₁, rfl⟩
  rcases h₂ with ⟨q₂, hq₂, rfl⟩
  refine ⟨MvPolynomial.C r₁ * m₁ * q₂ + q₁ * (MvPolynomial.C r₂ * m₂) + q₁ * q₂, ?_, ?_⟩
  · have ha : (MvPolynomial.C r₁ * m₁ * q₂).totalDegree ≤ d :=
      (MvPolynomial.totalDegree_mul _ _).trans
        ((Nat.add_le_add ((totalDegree_C_mul_le r₁ m₁).trans hm₁) hq₂).trans h12)
    have hb : (q₁ * (MvPolynomial.C r₂ * m₂)).totalDegree ≤ d :=
      (MvPolynomial.totalDegree_mul _ _).trans
        ((Nat.add_le_add hq₁ ((totalDegree_C_mul_le r₂ m₂).trans hm₂)).trans h21)
    have hc : (q₁ * q₂).totalDegree ≤ d :=
      (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add hq₁ hq₂).trans hrr)
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ha hb)) hc)
  · rw [map_mul]
    ring

/-! ### Theorem G.1: Explicit Leading Polynomials of One RK4 Lorenz-63 Step -/

private lemma totalDegree_monomial_prod_le {i j k : ℕ} {L : MvPolynomial (Fin 3) ℝ}
    (hL : L.totalDegree ≤ 1) (m : ℕ) :
    (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j *
      MvPolynomial.X 2 ^ k * L ^ m).totalDegree ≤ i + j + k + m := by
  have hX0 : (MvPolynomial.X 0 ^ i : MvPolynomial (Fin 3) ℝ).totalDegree ≤ i := by
    rw [MvPolynomial.totalDegree_X_pow]
  have hX1 : (MvPolynomial.X 1 ^ j : MvPolynomial (Fin 3) ℝ).totalDegree ≤ j := by
    rw [MvPolynomial.totalDegree_X_pow]
  have hX2 : (MvPolynomial.X 2 ^ k : MvPolynomial (Fin 3) ℝ).totalDegree ≤ k := by
    rw [MvPolynomial.totalDegree_X_pow]
  have hLm : (L ^ m).totalDegree ≤ m := by
    calc
      (L ^ m).totalDegree ≤ m * L.totalDegree := MvPolynomial.totalDegree_pow L m
      _ ≤ m * 1 := Nat.mul_le_mul_left m hL
      _ = m := Nat.mul_one m
  have h2 : (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j :
      MvPolynomial (Fin 3) ℝ).totalDegree ≤ i + j :=
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hX0 hX1)
  have h3 : (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j *
      MvPolynomial.X 2 ^ k : MvPolynomial (Fin 3) ℝ).totalDegree ≤ i + j + k :=
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h2 hX2)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h3 hLm)

/-- Division-free one-step $\mathsf{RK4}$ Lorenz-63 leading-polynomial decomposition valid for all
parameters `a b c h : ℝ`: setting `L := C (h * a) * X 1 + C (2 - h * a) * X 0`, the coordinates of
`ζ := rk4Lorenz63Poly a b c h 1` decompose into explicit degree-5 / degree-8 leading polynomials
plus remainders of total degree at most `4`, `7`, and `7`. -/
theorem rk4Lorenz63Poly_one_mul_form (a b c h : ℝ) :
    let L : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.C (h * a) * MvPolynomial.X 1 + MvPolynomial.C (2 - h * a) * MvPolynomial.X 0
    let ζ := rk4Lorenz63Poly a b c h 1
    ∃ q₁ q₂ q₃ : MvPolynomial (Fin 3) ℝ,
      q₁.totalDegree ≤ 4 ∧ q₂.totalDegree ≤ 7 ∧ q₃.totalDegree ≤ 7 ∧
      ζ 0 = MvPolynomial.C (-(h ^ 6 * a ^ 2 / 192)) * MvPolynomial.X 0 ^ 2 *
        MvPolynomial.X 2 ^ 2 * L + q₁ ∧
      ζ 1 = MvPolynomial.C (h ^ 9 * a ^ 2 / 1536) * MvPolynomial.X 0 ^ 3 *
        MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 * L ^ 2 + q₂ ∧
      ζ 2 = MvPolynomial.C (h ^ 9 * a ^ 2 / 1536) * MvPolynomial.X 0 ^ 3 *
        MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 * L ^ 2 + q₃ := by
  intro L ζ
  let x : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1
  let z : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
  let u₀ : Fin 3 → MvPolynomial (Fin 3) ℝ := ![x, y, z]
  let w₁ := lorenz63PolyMap a b c u₀
  let u₁ := u₀ + (h / 2) • w₁
  let w₂ := lorenz63PolyMap a b c u₁
  let u₂ := u₀ + (h / 2) • w₂
  let w₃ := lorenz63PolyMap a b c u₂
  let u₃ := u₀ + h • w₃
  let w₄ := lorenz63PolyMap a b c u₃
  have hx : x.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X 0).le
  have hy : y.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X 1).le
  have hz : z.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X 2).le
  have hL : L.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((totalDegree_C_mul_le _ _).trans hy) ((totalDegree_C_mul_le _ _).trans hx))
  have hm_xz : (x * z).totalDegree ≤ 2 := by
    simpa [x, z] using totalDegree_monomial_prod_le hL 0 (i := 1) (j := 0) (k := 1)
  have hm_xy : (x * y).totalDegree ≤ 2 := by
    simpa [x, y] using totalDegree_monomial_prod_le hL 0 (i := 1) (j := 1) (k := 0)
  have hm_xyL : (x * y * L).totalDegree ≤ 3 := by
    simpa [x, y] using totalDegree_monomial_prod_le hL 1 (i := 1) (j := 1) (k := 0)
  have hm_xzL : (x * z * L).totalDegree ≤ 3 := by
    simpa [x, z] using totalDegree_monomial_prod_le hL 1 (i := 1) (j := 0) (k := 1)
  have hm_x2z2L : (x ^ 2 * z ^ 2 * L).totalDegree ≤ 5 := by
    simpa [x, z] using totalDegree_monomial_prod_le hL 1 (i := 2) (j := 0) (k := 2)
  have hm_x2yzL : (x ^ 2 * y * z * L).totalDegree ≤ 5 := by
    simpa [x, y, z] using totalDegree_monomial_prod_le hL 1 (i := 2) (j := 1) (k := 1)
  -- Stage 1: w₁ and u₁ = u₀ + (h / 2) • w₁
  have hw₁0_deg : (w₁ 0).totalDegree ≤ 1 :=
    (totalDegree_C_mul_le a _).trans ((totalDegree_sub_le y x).trans (max_le hy hx))
  have hw₁1 : HasLeadC (w₁ 1) (-1) (x * z) 1 :=
    ⟨MvPolynomial.C b * x - y,
      (totalDegree_sub_le _ _).trans (max_le ((totalDegree_C_mul_le b x).trans hx) hy),
      by change x * (MvPolynomial.C b - z) - y = _; rw [map_neg, map_one]; ring⟩
  have hw₁2 : HasLeadC (w₁ 2) 1 (x * y) 1 :=
    ⟨-(MvPolynomial.C c * z),
      by rw [totalDegree_neg_eq]; exact (totalDegree_C_mul_le c z).trans hz,
      by change x * y - MvPolynomial.C c * z = _; rw [map_one]; ring⟩
  have hu₁0_eq : u₁ 0 = MvPolynomial.C (1 / 2 : ℝ) * L := by
    change x + (h / 2) • (MvPolynomial.C a * (y - x)) = MvPolynomial.C (1 / 2 : ℝ) * L
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hc1 : (1 / 2 : ℝ) * (h * a) = h / 2 * a := by ring
    have hc2 : (1 / 2 : ℝ) * (2 - h * a) = 1 - h / 2 * a := by ring
    calc
      x + MvPolynomial.C (h / 2) * (MvPolynomial.C a * (y - x))
          = MvPolynomial.C (h / 2 * a) * y +
              (1 - MvPolynomial.C (h / 2) * MvPolynomial.C a) * x := by
          simp only [map_mul]; ring
      _ = MvPolynomial.C ((1 / 2 : ℝ) * (h * a)) * y +
            MvPolynomial.C ((1 / 2 : ℝ) * (2 - h * a)) * x := by
          rw [hc1, hc2, map_sub, map_one, map_mul]
      _ = MvPolynomial.C (1 / 2 : ℝ) * L := by simp only [L, map_mul]; ring
  have hu₁0 : HasLeadC (u₁ 0) (1 / 2) L 0 := ⟨0, by simp, by rw [hu₁0_eq, add_zero]⟩
  have hu₁0_deg : (u₁ 0).totalDegree ≤ 1 := hu₁0.totalDegree_le hL (by omega)
  have hu₁1 : HasLeadC (u₁ 1) (-(h / 2)) (x * z) 1 :=
    ((hw₁1.smul (h / 2)).add_left_le hy).congr_term (by ring) rfl
  have hu₁2 : HasLeadC (u₁ 2) (h / 2) (x * y) 1 :=
    ((hw₁2.smul (h / 2)).add_left_le hz).congr_term (by ring) rfl
  have hu₁1_deg : (u₁ 1).totalDegree ≤ 2 := hu₁1.totalDegree_le hm_xz (by omega)
  have hu₁2_deg : (u₁ 2).totalDegree ≤ 2 := hu₁2.totalDegree_le hm_xy (by omega)
  -- Stage 2: w₂ and u₂ = u₀ + (h / 2) • w₂
  have hw₂0 : HasLeadC (w₂ 0) (-(h * a / 2)) (x * z) 1 :=
    ((hu₁1.sub_right_le hu₁0_deg).C_mul a).congr_term (by ring) rfl
  have hw₂1 : HasLeadC (w₂ 1) (-(h / 4)) (x * y * L) 2 :=
    ((hu₁0.mul 2 hL (HasLeadC.sub_left_le (by simp) hu₁2) hm_xy (by omega) (by omega) (by omega)
      ).sub_right_le hu₁1_deg).congr_term (by ring) (by ring)
  have hw₂2 : HasLeadC (w₂ 2) (-(h / 4)) (x * z * L) 2 :=
    ((hu₁0.mul 2 hL hu₁1 hm_xz (by omega) (by omega) (by omega)).sub_right_le
      ((totalDegree_C_mul_le c _).trans hu₁2_deg)).congr_term (by ring) (by ring)
  have hu₂0 : HasLeadC (u₂ 0) (-(h ^ 2 * a / 4)) (x * z) 1 :=
    ((hw₂0.smul (h / 2)).add_left_le hx).congr_term (by ring) rfl
  have hu₂1 : HasLeadC (u₂ 1) (-(h ^ 2 / 8)) (x * y * L) 2 :=
    ((hw₂1.smul (h / 2)).add_left_le (hy.trans (by omega))).congr_term (by ring) rfl
  have hu₂2 : HasLeadC (u₂ 2) (-(h ^ 2 / 8)) (x * z * L) 2 :=
    ((hw₂2.smul (h / 2)).add_left_le (hz.trans (by omega))).congr_term (by ring) rfl
  have hu₂0_deg : (u₂ 0).totalDegree ≤ 2 := hu₂0.totalDegree_le hm_xz (by omega)
  have hu₂1_deg : (u₂ 1).totalDegree ≤ 3 := hu₂1.totalDegree_le hm_xyL (by omega)
  have hu₂2_deg : (u₂ 2).totalDegree ≤ 3 := hu₂2.totalDegree_le hm_xzL (by omega)
  -- Stage 3: w₃ and u₃ = u₀ + h • w₃
  have hw₃0 : HasLeadC (w₃ 0) (-(h ^ 2 * a / 8)) (x * y * L) 2 :=
    ((hu₂1.sub_right_le hu₂0_deg).C_mul a).congr_term (by ring) rfl
  have hw₃1 : HasLeadC (w₃ 1) (-(h ^ 4 * a / 32)) (x ^ 2 * z ^ 2 * L) 4 :=
    ((hu₂0.mul 4 hm_xz (HasLeadC.sub_left_le (by simp) hu₂2) hm_xzL
      (by omega) (by omega) (by omega)).sub_right_le
      (hu₂1_deg.trans (by omega))).congr_term (by ring) (by ring)
  have hw₃2 : HasLeadC (w₃ 2) (h ^ 4 * a / 32) (x ^ 2 * y * z * L) 4 :=
    ((hu₂0.mul 4 hm_xz hu₂1 hm_xyL (by omega) (by omega) (by omega)).sub_right_le
      (((totalDegree_C_mul_le c _).trans hu₂2_deg).trans (by omega))).congr_term (by ring)
      (by ring)
  have hu₃0 : HasLeadC (u₃ 0) (-(h ^ 3 * a / 8)) (x * y * L) 2 :=
    ((hw₃0.smul h).add_left_le (hx.trans (by omega))).congr_term (by ring) rfl
  have hu₃1 : HasLeadC (u₃ 1) (-(h ^ 5 * a / 32)) (x ^ 2 * z ^ 2 * L) 4 :=
    ((hw₃1.smul h).add_left_le (hy.trans (by omega))).congr_term (by ring) rfl
  have hu₃2 : HasLeadC (u₃ 2) (h ^ 5 * a / 32) (x ^ 2 * y * z * L) 4 :=
    ((hw₃2.smul h).add_left_le (hz.trans (by omega))).congr_term (by ring) rfl
  have hu₃0_deg : (u₃ 0).totalDegree ≤ 3 := hu₃0.totalDegree_le hm_xyL (by omega)
  have hu₃1_deg : (u₃ 1).totalDegree ≤ 5 := hu₃1.totalDegree_le hm_x2z2L (by omega)
  have hu₃2_deg : (u₃ 2).totalDegree ≤ 5 := hu₃2.totalDegree_le hm_x2yzL (by omega)
  -- Stage 4: w₄ = lorenz63PolyMap a b c u₃
  have hw₄0 : HasLeadC (w₄ 0) (-(h ^ 5 * a ^ 2 / 32)) (x ^ 2 * z ^ 2 * L) 4 :=
    ((hu₃1.sub_right_le (hu₃0_deg.trans (by omega))).C_mul a).congr_term (by ring) rfl
  have hw₄1 : HasLeadC (w₄ 1) (h ^ 8 * a ^ 2 / 256) (x ^ 3 * y ^ 2 * z * L ^ 2) 7 :=
    ((hu₃0.mul 7 hm_xyL (HasLeadC.sub_left_le (by simp) hu₃2) hm_x2yzL
      (by omega) (by omega) (by omega)).sub_right_le
      (hu₃1_deg.trans (by omega))).congr_term (by ring) (by ring)
  have hw₄2 : HasLeadC (w₄ 2) (h ^ 8 * a ^ 2 / 256) (x ^ 3 * y * z ^ 2 * L ^ 2) 7 :=
    ((hu₃0.mul 7 hm_xyL hu₃1 hm_x2z2L (by omega) (by omega) (by omega)).sub_right_le
      (((totalDegree_C_mul_le c _).trans hu₃2_deg).trans (by omega))).congr_term (by ring)
      (by ring)
  -- Combine RK4 weights: ζ = u₀ + (h / 6) • (w₁ + 2 • w₂ + 2 • w₃ + w₄)
  have hlow : ∀ (i : Fin 3) (e : ℕ),
      (w₁ i).totalDegree ≤ e → (w₂ i).totalDegree ≤ e → (w₃ i).totalDegree ≤ e →
      (w₁ i + (2 : ℝ) • w₂ i + (2 : ℝ) • w₃ i).totalDegree ≤ e := by
    intro i e h1 h2 h3
    have ha12 : (w₁ i + (2 : ℝ) • w₂ i).totalDegree ≤ e :=
      (MvPolynomial.totalDegree_add _ _).trans
        (max_le h1 ((MvPolynomial.totalDegree_smul_le _ _).trans h2))
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ha12 ((MvPolynomial.totalDegree_smul_le _ _).trans h3))
  have hlow0 : (w₁ 0 + (2 : ℝ) • w₂ 0 + (2 : ℝ) • w₃ 0).totalDegree ≤ 4 :=
    hlow 0 4 (hw₁0_deg.trans (by omega))
      ((hw₂0.totalDegree_le hm_xz (by omega)).trans (by omega))
      ((hw₃0.totalDegree_le hm_xyL (by omega)).trans (by omega))
  have hlow1 : (w₁ 1 + (2 : ℝ) • w₂ 1 + (2 : ℝ) • w₃ 1).totalDegree ≤ 7 :=
    hlow 1 7 ((hw₁1.totalDegree_le hm_xz (by omega)).trans (by omega))
      ((hw₂1.totalDegree_le hm_xyL (by omega)).trans (by omega))
      ((hw₃1.totalDegree_le hm_x2z2L (by omega)).trans (by omega))
  have hlow2 : (w₁ 2 + (2 : ℝ) • w₂ 2 + (2 : ℝ) • w₃ 2).totalDegree ≤ 7 :=
    hlow 2 7 ((hw₁2.totalDegree_le hm_xy (by omega)).trans (by omega))
      ((hw₂2.totalDegree_le hm_xzL (by omega)).trans (by omega))
      ((hw₃2.totalDegree_le hm_x2yzL (by omega)).trans (by omega))
  rcases ((((hw₄0.add_left_le hlow0).smul (h / 6)).add_left_le (hx.trans (by omega))).congr_term
    (show h / 6 * -(h ^ 5 * a ^ 2 / 32) = -(h ^ 6 * a ^ 2 / 192) by ring) rfl) with
    ⟨q₁, hq₁, hζ₀⟩
  rcases ((((hw₄1.add_left_le hlow1).smul (h / 6)).add_left_le (hy.trans (by omega))).congr_term
    (show h / 6 * (h ^ 8 * a ^ 2 / 256) = h ^ 9 * a ^ 2 / 1536 by ring) rfl) with
    ⟨q₂, hq₂, hζ₁⟩
  rcases ((((hw₄2.add_left_le hlow2).smul (h / 6)).add_left_le (hz.trans (by omega))).congr_term
    (show h / 6 * (h ^ 8 * a ^ 2 / 256) = h ^ 9 * a ^ 2 / 1536 by ring) rfl) with
    ⟨q₃, hq₃, hζ₂⟩
  have hζ_eq : ζ = u₀ + (h / 6) • (w₁ + (2 : ℝ) • w₂ + (2 : ℝ) • w₃ + w₄) := by
    dsimp only [ζ, rk4Lorenz63Poly]
    rw [rk4_one, rk4Step_apply]
  exact ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃,
    (congrFun hζ_eq 0).trans (hζ₀.trans (by ring)),
    (congrFun hζ_eq 1).trans (hζ₁.trans (by ring)),
    (congrFun hζ_eq 2).trans (hζ₂.trans (by ring))⟩

/-- Explicit leading polynomial expressions for one $\mathsf{RK4}$ step applied to the Lorenz-63
system with `a ≠ 0` and `h ≠ 0`: setting `α := 2 * h⁻¹ * a⁻¹ - 1` and
`ζ := rk4Lorenz63Poly a b c h 1`, the coordinates decompose into degree-5, degree-8, and degree-8
leading polynomials plus remainders `q₁, q₂, q₃` of total degree at most `4`, `7`, and `7`. -/
theorem rk4Lorenz63Poly_one {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) (b c : ℝ) :
    let α : ℝ := 2 * h⁻¹ * a⁻¹ - 1
    let ζ := rk4Lorenz63Poly a b c h 1
    ∃ q₁ q₂ q₃ : MvPolynomial (Fin 3) ℝ,
      q₁.totalDegree ≤ 4 ∧ q₂.totalDegree ≤ 7 ∧ q₃.totalDegree ≤ 7 ∧
      ζ 0 = MvPolynomial.C (-(h ^ 7 * a ^ 3 / 192)) * MvPolynomial.X 0 ^ 2 *
        MvPolynomial.X 2 ^ 2 * (MvPolynomial.X 1 + MvPolynomial.C α * MvPolynomial.X 0) + q₁ ∧
      ζ 1 = MvPolynomial.C (h ^ 11 * a ^ 4 / 1536) * MvPolynomial.X 0 ^ 3 *
        MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 *
        (MvPolynomial.X 1 + MvPolynomial.C α * MvPolynomial.X 0) ^ 2 + q₂ ∧
      ζ 2 = MvPolynomial.C (h ^ 11 * a ^ 4 / 1536) * MvPolynomial.X 0 ^ 3 *
        MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 *
        (MvPolynomial.X 1 + MvPolynomial.C α * MvPolynomial.X 0) ^ 2 + q₃ := by
  intro α ζ
  dsimp only [ζ]
  rcases rk4Lorenz63Poly_one_mul_form a b c h with ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, h0, h1, h2⟩
  have hα : h * a * α = 2 - h * a := by
    dsimp only [α]
    calc
      h * a * (2 * h⁻¹ * a⁻¹ - 1) = 2 * (h * h⁻¹) * (a * a⁻¹) - h * a := by ring
      _ = 2 - h * a := by rw [mul_inv_cancel₀ hh, mul_inv_cancel₀ ha]; ring
  have hL : MvPolynomial.C (h * a) * MvPolynomial.X 1 +
      MvPolynomial.C (2 - h * a) * MvPolynomial.X 0 =
      MvPolynomial.C (h * a) *
        (MvPolynomial.X 1 + MvPolynomial.C α * MvPolynomial.X 0 :
          MvPolynomial (Fin 3) ℝ) := by
    rw [← hα]
    simp only [map_mul]
    ring
  have hc0 : (MvPolynomial.C (-(h ^ 7 * a ^ 3 / 192)) : MvPolynomial (Fin 3) ℝ) =
      MvPolynomial.C (-(h ^ 6 * a ^ 2 / 192)) * MvPolynomial.C (h * a) := by
    rw [← map_mul]
    congr 1
    ring
  have hc1 : (MvPolynomial.C (h ^ 11 * a ^ 4 / 1536) : MvPolynomial (Fin 3) ℝ) =
      MvPolynomial.C (h ^ 9 * a ^ 2 / 1536) * MvPolynomial.C (h * a) ^ 2 := by
    rw [← map_pow, ← map_mul]
    congr 1
    ring
  refine ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, ?_, ?_, ?_⟩
  · rw [h0, hL, hc0]; ring
  · rw [h1, hL, hc1]; ring
  · rw [h2, hL, hc1]; ring

/-! ### Theorem G.2: Exact Fibonacci Polynomial Degree Growth -/

/-- Exact total degree of the base-case `k = 1` coordinates of `rk4Lorenz63Poly`, proved directly
from `rk4Lorenz63Poly_one`. -/
private lemma rk4Lorenz63Poly_one_totalDegree_aux {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0)
    (b c : ℝ) :
    (rk4Lorenz63Poly a b c h 1 0).totalDegree = 5 ∧
      (rk4Lorenz63Poly a b c h 1 1).totalDegree = 8 ∧
      (rk4Lorenz63Poly a b c h 1 2).totalDegree = 8 := by
  let α : ℝ := 2 * h⁻¹ * a⁻¹ - 1
  let M : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1 + MvPolynomial.C α * MvPolynomial.X 0
  rcases rk4Lorenz63Poly_one ha hh b c with ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, h0, h1, h2⟩
  have hM_ne : M ≠ 0 := by
    intro hM0
    have hev := congrArg (MvPolynomial.eval ![0, (1 : ℝ), 0]) hM0
    simp [M] at hev
  have hM_deg : M.totalDegree = 1 := by
    apply le_antisymm
    · refine (MvPolynomial.totalDegree_add _ _).trans ?_
      exact max_le (MvPolynomial.totalDegree_X 1).le
        ((totalDegree_C_mul_le α _).trans (MvPolynomial.totalDegree_X 0).le)
    · by_contra hlt
      have hdeg0 : M.totalDegree = 0 := by omega
      have hMC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hev1 := congrArg (MvPolynomial.eval ![0, (1 : ℝ), 0]) hMC
      have hev0 := congrArg (MvPolynomial.eval ![0, (0 : ℝ), 0]) hMC
      simp [M] at hev1 hev0
  have hX0_ne : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX1_ne : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hX2_ne : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ) ≠ 0 := MvPolynomial.X_ne_zero 2
  have hc0 : -(h ^ 7 * a ^ 3 / 192) ≠ 0 :=
    neg_ne_zero.mpr
      (div_ne_zero (mul_ne_zero (pow_ne_zero 7 hh) (pow_ne_zero 3 ha)) (by norm_num))
  have hc1 : h ^ 11 * a ^ 4 / 1536 ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 11 hh) (pow_ne_zero 4 ha)) (by norm_num)
  have hlead0 :
      (MvPolynomial.C (-(h ^ 7 * a ^ 3 / 192)) * MvPolynomial.X 0 ^ 2 *
        MvPolynomial.X 2 ^ 2 * M).totalDegree = 5 := by
    have hp1 : MvPolynomial.C (-(h ^ 7 * a ^ 3 / 192)) *
        (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
      refine mul_ne_zero ?_ (pow_ne_zero 2 hX0_ne)
      intro h0'; exact hc0 (by simpa using congrArg (MvPolynomial.eval 0) h0')
    have hp2 := mul_ne_zero hp1 (pow_ne_zero 2 hX2_ne)
    rw [MvPolynomial.totalDegree_mul_of_isDomain hp2 hM_ne,
      MvPolynomial.totalDegree_mul_of_isDomain hp1 (pow_ne_zero 2 hX2_ne),
      totalDegree_C_mul_eq hc0 (pow_ne_zero 2 hX0_ne),
      MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow, hM_deg]
  have hlead1 :
      (MvPolynomial.C (h ^ 11 * a ^ 4 / 1536) * MvPolynomial.X 0 ^ 3 *
        MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 * M ^ 2).totalDegree = 8 := by
    have hp1 : MvPolynomial.C (h ^ 11 * a ^ 4 / 1536) *
        (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
      refine mul_ne_zero ?_ (pow_ne_zero 3 hX0_ne)
      intro h0'; exact hc1 (by simpa using congrArg (MvPolynomial.eval 0) h0')
    have hp2 := mul_ne_zero hp1 (pow_ne_zero 2 hX1_ne)
    have hp3 := mul_ne_zero hp2 hX2_ne
    rw [MvPolynomial.totalDegree_mul_of_isDomain hp3 (pow_ne_zero 2 hM_ne),
      MvPolynomial.totalDegree_mul_of_isDomain hp2 hX2_ne,
      MvPolynomial.totalDegree_mul_of_isDomain hp1 (pow_ne_zero 2 hX1_ne),
      totalDegree_C_mul_eq hc1 (pow_ne_zero 3 hX0_ne),
      MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow,
      MvPolynomial.totalDegree_X, totalDegree_pow_of_ne_zero hM_ne 2, hM_deg]
  have hlead2 :
      (MvPolynomial.C (h ^ 11 * a ^ 4 / 1536) * MvPolynomial.X 0 ^ 3 *
        MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 * M ^ 2).totalDegree = 8 := by
    have hp1 : MvPolynomial.C (h ^ 11 * a ^ 4 / 1536) *
        (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
      refine mul_ne_zero ?_ (pow_ne_zero 3 hX0_ne)
      intro h0'; exact hc1 (by simpa using congrArg (MvPolynomial.eval 0) h0')
    have hp2 := mul_ne_zero hp1 hX1_ne
    have hp3 := mul_ne_zero hp2 (pow_ne_zero 2 hX2_ne)
    rw [MvPolynomial.totalDegree_mul_of_isDomain hp3 (pow_ne_zero 2 hM_ne),
      MvPolynomial.totalDegree_mul_of_isDomain hp2 (pow_ne_zero 2 hX2_ne),
      MvPolynomial.totalDegree_mul_of_isDomain hp1 hX1_ne,
      totalDegree_C_mul_eq hc1 (pow_ne_zero 3 hX0_ne),
      MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X,
      MvPolynomial.totalDegree_X_pow, totalDegree_pow_of_ne_zero hM_ne 2, hM_deg]
  dsimp only [M, α] at hlead0 hlead1 hlead2
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by rw [hlead0]; omega),
      hlead0]
  · rw [h1, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by rw [hlead1]; omega),
      hlead1]
  · rw [h2, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by rw [hlead2]; omega),
      hlead2]

/-- Single `lorenz63PolyMap` evaluation advances exact coordinate degrees `(d₀, d₁, d₁)` with
`0 < d₀ < d₁` and `a ≠ 0` to `(d₁, d₀ + d₁, d₀ + d₁)`. -/
private lemma totalDegree_lorenz63PolyMap_step {a : ℝ} (ha : a ≠ 0) (b c : ℝ)
    {V : Fin 3 → MvPolynomial (Fin 3) ℝ} {d₀ d₁ : ℕ}
    (hd₀ : 0 < d₀) (hd₀₁ : d₀ < d₁)
    (hV0 : (V 0).totalDegree = d₀) (hV1 : (V 1).totalDegree = d₁)
    (hV2 : (V 2).totalDegree = d₁) :
    (lorenz63PolyMap a b c V 0).totalDegree = d₁ ∧
      (lorenz63PolyMap a b c V 1).totalDegree = d₀ + d₁ ∧
      (lorenz63PolyMap a b c V 2).totalDegree = d₀ + d₁ := by
  have hV0_ne : V 0 ≠ 0 := ne_zero_of_totalDegree_pos (hV0 ▸ hd₀)
  have hV1_ne : V 1 ≠ 0 := ne_zero_of_totalDegree_pos (hV1 ▸ Nat.lt_trans hd₀ hd₀₁)
  have hV2_ne : V 2 ≠ 0 := ne_zero_of_totalDegree_pos (hV2 ▸ Nat.lt_trans hd₀ hd₀₁)
  refine ⟨?_, ?_, ?_⟩
  · rw [lorenz63PolyMap_zero]
    have hsub_deg : (V 1 - V 0).totalDegree = d₁ := by
      rw [sub_eq_add_neg,
        MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
          (by rw [totalDegree_neg_eq, hV0, hV1]; exact hd₀₁),
        hV1]
    have hsub_ne : V 1 - V 0 ≠ 0 :=
      ne_zero_of_totalDegree_pos (hsub_deg ▸ Nat.lt_trans hd₀ hd₀₁)
    rw [totalDegree_C_mul_eq ha hsub_ne, hsub_deg]
  · have hrew : lorenz63PolyMap a b c V 1 = -(V 0 * V 2) + (MvPolynomial.C b * V 0 - V 1) := by
      rw [lorenz63PolyMap_one]; ring
    have hlead : (-(V 0 * V 2)).totalDegree = d₀ + d₁ := by
      rw [totalDegree_neg_eq, MvPolynomial.totalDegree_mul_of_isDomain hV0_ne hV2_ne, hV0, hV2]
    have hrem : (MvPolynomial.C b * V 0 - V 1).totalDegree ≤ d₁ :=
      (totalDegree_sub_le _ _).trans
        (max_le (((totalDegree_C_mul_le b _).trans hV0.le).trans hd₀₁.le) hV1.le)
    rw [hrew, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by omega), hlead]
  · have hrew : lorenz63PolyMap a b c V 2 = V 0 * V 1 + -(MvPolynomial.C c * V 2) := by
      rw [lorenz63PolyMap_two]; ring
    have hlead : (V 0 * V 1).totalDegree = d₀ + d₁ := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain hV0_ne hV1_ne, hV0, hV1]
    have hrem : (-(MvPolynomial.C c * V 2)).totalDegree ≤ d₁ := by
      rw [totalDegree_neg_eq]; exact (totalDegree_C_mul_le c _).trans hV2.le
    rw [hrew, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by omega), hlead]

/-- Adding a scaled higher-degree vector `s • W` with `s ≠ 0` to `U` preserves the degrees of
`W` whenever each coordinate of `U` has strictly smaller total degree. -/
private lemma totalDegree_add_smul_eq (U W : Fin 3 → MvPolynomial (Fin 3) ℝ)
    {s : ℝ} (hs : s ≠ 0) (e₀ e₁ : ℕ)
    (hW0 : (W 0).totalDegree = e₀) (hW1 : (W 1).totalDegree = e₁) (hW2 : (W 2).totalDegree = e₁)
    (he₀ : 0 < e₀) (he₁ : 0 < e₁)
    (hU0 : (U 0).totalDegree < e₀) (hU1 : (U 1).totalDegree < e₁) (hU2 : (U 2).totalDegree < e₁) :
    ((U + s • W) 0).totalDegree = e₀ ∧
      ((U + s • W) 1).totalDegree = e₁ ∧
      ((U + s • W) 2).totalDegree = e₁ := by
  have h0 : (s • W 0).totalDegree = e₀ :=
    (totalDegree_smul_eq hs (ne_zero_of_totalDegree_pos (hW0 ▸ he₀))).trans hW0
  have h1 : (s • W 1).totalDegree = e₁ :=
    (totalDegree_smul_eq hs (ne_zero_of_totalDegree_pos (hW1 ▸ he₁))).trans hW1
  have h2 : (s • W 2).totalDegree = e₁ :=
    (totalDegree_smul_eq hs (ne_zero_of_totalDegree_pos (hW2 ▸ he₁))).trans hW2
  have hlt0 : (U 0).totalDegree < (s • W 0).totalDegree := h0.symm ▸ hU0
  have hlt1 : (U 1).totalDegree < (s • W 1).totalDegree := h1.symm ▸ hU1
  have hlt2 : (U 2).totalDegree < (s • W 2).totalDegree := h2.symm ▸ hU2
  exact ⟨(MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt hlt0).trans h0,
    (MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt hlt1).trans h1,
    (MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt hlt2).trans h2⟩

private lemma totalDegree_rk4Step_of_step
    (f : (Fin 3 → MvPolynomial (Fin 3) ℝ) → Fin 3 → MvPolynomial (Fin 3) ℝ)
    (hf : ∀ (W : Fin 3 → MvPolynomial (Fin 3) ℝ) (e₀ e₁ : ℕ),
      0 < e₀ → e₀ < e₁ →
      (W 0).totalDegree = e₀ → (W 1).totalDegree = e₁ → (W 2).totalDegree = e₁ →
      (f W 0).totalDegree = e₁ ∧
        (f W 1).totalDegree = e₀ + e₁ ∧
        (f W 2).totalDegree = e₀ + e₁)
    {h : ℝ} (hh : h ≠ 0) (V : Fin 3 → MvPolynomial (Fin 3) ℝ) (d₀ d₁ : ℕ)
    (hd₀ : 0 < d₀) (hd₀₁ : d₀ < d₁)
    (hV0 : (V 0).totalDegree = d₀) (hV1 : (V 1).totalDegree = d₁)
    (hV2 : (V 2).totalDegree = d₁) :
    (rk4Step f V h 0).totalDegree = 2 * d₀ + 3 * d₁ ∧
      (rk4Step f V h 1).totalDegree = 3 * d₀ + 5 * d₁ ∧
      (rk4Step f V h 2).totalDegree = 3 * d₀ + 5 * d₁ := by
  have hh2 : h / 2 ≠ 0 := div_ne_zero hh (by norm_num)
  have hh6 : h / 6 ≠ 0 := div_ne_zero hh (by norm_num)
  have hd₁ : 0 < d₁ := Nat.lt_trans hd₀ hd₀₁
  have hp1 : 0 < d₀ + d₁ := Nat.add_pos_left hd₀ d₁
  have hp2 : 0 < d₀ + 2 * d₁ := by positivity
  have hp3 : 0 < 2 * d₀ + 3 * d₁ := by positivity
  have hp4 : 0 < 3 * d₀ + 5 * d₁ := by positivity
  have hlt1 : d₁ < d₀ + d₁ := Nat.lt_add_of_pos_left hd₀
  have hlt2 : d₀ + d₁ < d₀ + 2 * d₁ := by linarith
  have hlt3 : d₀ + 2 * d₁ < 2 * d₀ + 3 * d₁ := by linarith
  have heq2 : d₁ + (d₀ + d₁) = d₀ + 2 * d₁ := by ring
  have heq3 : d₀ + d₁ + (d₀ + 2 * d₁) = 2 * d₀ + 3 * d₁ := by ring
  have heq4 : d₀ + 2 * d₁ + (2 * d₀ + 3 * d₁) = 3 * d₀ + 5 * d₁ := by ring
  obtain ⟨hw₁0, hw₁1, hw₁2⟩ := hf V d₀ d₁ hd₀ hd₀₁ hV0 hV1 hV2
  obtain ⟨hu₁0, hu₁1, hu₁2⟩ := totalDegree_add_smul_eq V (f V) hh2 d₁ (d₀ + d₁) hw₁0 hw₁1 hw₁2
    hd₁ hp1 (hV0.trans_lt hd₀₁) (hV1.trans_lt hlt1) (hV2.trans_lt hlt1)
  obtain ⟨hw₂0, hw₂1, hw₂2⟩ := hf (V + (h / 2) • f V) d₁ (d₀ + d₁) hd₁ hlt1 hu₁0 hu₁1 hu₁2
  have hw₂1' : (f (V + (h / 2) • f V) 1).totalDegree = d₀ + 2 * d₁ := hw₂1.trans heq2
  have hw₂2' : (f (V + (h / 2) • f V) 2).totalDegree = d₀ + 2 * d₁ := hw₂2.trans heq2
  obtain ⟨hu₂0, hu₂1, hu₂2⟩ :=
    totalDegree_add_smul_eq V (f (V + (h / 2) • f V)) hh2 (d₀ + d₁) (d₀ + 2 * d₁)
      hw₂0 hw₂1' hw₂2' hp1 hp2
      (hV0.trans_lt (by linarith)) (hV1.trans_lt (by linarith)) (hV2.trans_lt (by linarith))
  obtain ⟨hw₃0, hw₃1, hw₃2⟩ :=
    hf (V + (h / 2) • f (V + (h / 2) • f V)) (d₀ + d₁) (d₀ + 2 * d₁)
      hp1 hlt2 hu₂0 hu₂1 hu₂2
  have hw₃1' : (f (V + (h / 2) • f (V + (h / 2) • f V)) 1).totalDegree = 2 * d₀ + 3 * d₁ :=
    hw₃1.trans heq3
  have hw₃2' : (f (V + (h / 2) • f (V + (h / 2) • f V)) 2).totalDegree = 2 * d₀ + 3 * d₁ :=
    hw₃2.trans heq3
  obtain ⟨hu₃0, hu₃1, hu₃2⟩ :=
    totalDegree_add_smul_eq V (f (V + (h / 2) • f (V + (h / 2) • f V))) hh
      (d₀ + 2 * d₁) (2 * d₀ + 3 * d₁) hw₃0 hw₃1' hw₃2' hp2 hp3
      (hV0.trans_lt (by linarith)) (hV1.trans_lt (by linarith)) (hV2.trans_lt (by linarith))
  obtain ⟨hw₄0, hw₄1, hw₄2⟩ :=
    hf (V + h • f (V + (h / 2) • f (V + (h / 2) • f V))) (d₀ + 2 * d₁) (2 * d₀ + 3 * d₁)
      hp2 hlt3 hu₃0 hu₃1 hu₃2
  have hw₄1' :
      (f (V + h • f (V + (h / 2) • f (V + (h / 2) • f V))) 1).totalDegree = 3 * d₀ + 5 * d₁ :=
    hw₄1.trans heq4
  have hw₄2' :
      (f (V + h • f (V + (h / 2) • f (V + (h / 2) • f V))) 2).totalDegree = 3 * d₀ + 5 * d₁ :=
    hw₄2.trans heq4
  have hsum_deg : ∀ (i : Fin 3) (e : ℕ),
      (f V i).totalDegree < e →
      (f (V + (h / 2) • f V) i).totalDegree < e →
      (f (V + (h / 2) • f (V + (h / 2) • f V)) i).totalDegree < e →
      (f (V + h • f (V + (h / 2) • f (V + (h / 2) • f V))) i).totalDegree = e →
      0 < e → (V i).totalDegree < e →
      (rk4Step f V h i).totalDegree = e := by
    intro i e h1 h2 h3 h4 he hVi
    simp only [rk4Step_apply, Pi.add_apply, Pi.smul_apply]
    have hlow :
        (f V i + (2 : ℝ) • f (V + (h / 2) • f V) i +
          (2 : ℝ) • f (V + (h / 2) • f (V + (h / 2) • f V)) i).totalDegree < e := by
      have ha12 : (f V i + (2 : ℝ) • f (V + (h / 2) • f V) i).totalDegree < e :=
        Nat.lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _)
          (max_lt h1 (Nat.lt_of_le_of_lt (MvPolynomial.totalDegree_smul_le _ _) h2))
      exact Nat.lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _)
        (max_lt ha12 (Nat.lt_of_le_of_lt (MvPolynomial.totalDegree_smul_le _ _) h3))
    have htot :
        (f V i + (2 : ℝ) • f (V + (h / 2) • f V) i +
          (2 : ℝ) • f (V + (h / 2) • f (V + (h / 2) • f V)) i +
          f (V + h • f (V + (h / 2) • f (V + (h / 2) • f V))) i).totalDegree = e :=
      (MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt (h4.symm ▸ hlow)).trans h4
    have hsm := (totalDegree_smul_eq hh6 (ne_zero_of_totalDegree_pos (htot ▸ he))).trans htot
    exact (MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt (hsm.symm ▸ hVi)).trans hsm
  exact ⟨hsum_deg 0 (2 * d₀ + 3 * d₁) (hw₁0.trans_lt (by linarith)) (hw₂0.trans_lt (by linarith))
      (hw₃0.trans_lt (by linarith)) hw₄0 hp3 (hV0.trans_lt (by linarith)),
    hsum_deg 1 (3 * d₀ + 5 * d₁) (hw₁1.trans_lt (by linarith)) (hw₂1'.trans_lt (by linarith))
      (hw₃1'.trans_lt (by linarith)) hw₄1' hp4 (hV1.trans_lt (by linarith)),
    hsum_deg 2 (3 * d₀ + 5 * d₁) (hw₁2.trans_lt (by linarith)) (hw₂2'.trans_lt (by linarith))
      (hw₃2'.trans_lt (by linarith)) hw₄2' hp4 (hV2.trans_lt (by linarith))⟩

/-- One full `rk4Step (lorenz63PolyMap a b c)` on any polynomial tuple `V` of degrees
`(d₀, d₁, d₁)` with `0 < d₀ < d₁`, `a ≠ 0`, and `h ≠ 0` produces exact coordinate degrees
`(2 * d₀ + 3 * d₁, 3 * d₀ + 5 * d₁, 3 * d₀ + 5 * d₁)`. -/
private lemma totalDegree_rk4Step_lorenz63PolyMap {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) (b c : ℝ)
    {V : Fin 3 → MvPolynomial (Fin 3) ℝ} {d₀ d₁ : ℕ}
    (hd₀ : 0 < d₀) (hd₀₁ : d₀ < d₁)
    (hV0 : (V 0).totalDegree = d₀) (hV1 : (V 1).totalDegree = d₁)
    (hV2 : (V 2).totalDegree = d₁) :
    (rk4Step (lorenz63PolyMap a b c) V h 0).totalDegree = 2 * d₀ + 3 * d₁ ∧
      (rk4Step (lorenz63PolyMap a b c) V h 1).totalDegree = 3 * d₀ + 5 * d₁ ∧
      (rk4Step (lorenz63PolyMap a b c) V h 2).totalDegree = 3 * d₀ + 5 * d₁ :=
  totalDegree_rk4Step_of_step (lorenz63PolyMap a b c)
    (fun _ _ _ ↦ totalDegree_lorenz63PolyMap_step ha b c) hh V d₀ d₁ hd₀ hd₀₁ hV0 hV1 hV2

private lemma fib_four_step_one (n : ℕ) :
    2 * Nat.fib (4 * n + 1) + 3 * Nat.fib (4 * n + 2) = Nat.fib (4 * (n + 1) + 1) := by
  have h1 : Nat.fib (4 * n + 3) = Nat.fib (4 * n + 1) + Nat.fib (4 * n + 2) := Nat.fib_add_two
  have h2 : Nat.fib (4 * n + 4) = Nat.fib (4 * n + 2) + Nat.fib (4 * n + 3) := Nat.fib_add_two
  have h3 : Nat.fib (4 * n + 5) = Nat.fib (4 * n + 3) + Nat.fib (4 * n + 4) := Nat.fib_add_two
  have hidx : 4 * (n + 1) + 1 = 4 * n + 5 := by omega
  rw [hidx]
  omega

private lemma fib_four_step_two (n : ℕ) :
    3 * Nat.fib (4 * n + 1) + 5 * Nat.fib (4 * n + 2) = Nat.fib (4 * (n + 1) + 2) := by
  have h1 : Nat.fib (4 * n + 3) = Nat.fib (4 * n + 1) + Nat.fib (4 * n + 2) := Nat.fib_add_two
  have h2 : Nat.fib (4 * n + 4) = Nat.fib (4 * n + 2) + Nat.fib (4 * n + 3) := Nat.fib_add_two
  have h3 : Nat.fib (4 * n + 5) = Nat.fib (4 * n + 3) + Nat.fib (4 * n + 4) := Nat.fib_add_two
  have h4 : Nat.fib (4 * n + 6) = Nat.fib (4 * n + 4) + Nat.fib (4 * n + 5) := Nat.fib_add_two
  have hidx : 4 * (n + 1) + 2 = 4 * n + 6 := by omega
  rw [hidx]
  omega

/-- Exact Fibonacci polynomial total degrees of the `k`-step $\mathsf{RK4}$ Lorenz-63 propagator
when `a ≠ 0` and `h ≠ 0`:
`(rk4Lorenz63Poly a b c h k 0).totalDegree = F_{4k+1}` and
`(rk4Lorenz63Poly a b c h k 1).totalDegree = (rk4Lorenz63Poly a b c h k 2).totalDegree = F_{4k+2}`
for every `k : ℕ`. -/
theorem rk4Lorenz63Poly_totalDegree {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) (b c : ℝ) (k : ℕ) :
    (rk4Lorenz63Poly a b c h k 0).totalDegree = Nat.fib (4 * k + 1) ∧
      (rk4Lorenz63Poly a b c h k 1).totalDegree = Nat.fib (4 * k + 2) ∧
      (rk4Lorenz63Poly a b c h k 2).totalDegree = Nat.fib (4 * k + 2) := by
  cases k with
  | zero =>
    simp [MvPolynomial.totalDegree_X]
  | succ m =>
    induction m with
    | zero =>
      rcases rk4Lorenz63Poly_one_totalDegree_aux ha hh b c with ⟨h0, h1, h2⟩
      have hf5 : Nat.fib 5 = 5 := by decide
      have hf6 : Nat.fib 6 = 8 := by decide
      exact ⟨h0.trans hf5.symm, h1.trans hf6.symm, h2.trans hf6.symm⟩
    | succ n ih =>
      rcases ih with ⟨ih0, ih1, ih2⟩
      have hd₀ : 0 < Nat.fib (4 * (n + 1) + 1) := Nat.fib_pos.mpr (by omega)
      have hd₀₁ : Nat.fib (4 * (n + 1) + 1) < Nat.fib (4 * (n + 1) + 2) :=
        Nat.fib_lt_fib_succ (by omega)
      rw [rk4Lorenz63Poly_succ]
      rcases totalDegree_rk4Step_lorenz63PolyMap ha hh b c hd₀ hd₀₁ ih0 ih1 ih2 with
        ⟨hs0, hs1, hs2⟩
      exact ⟨hs0.trans (fib_four_step_one (n + 1)),
        hs1.trans (fib_four_step_two (n + 1)),
        hs2.trans (fib_four_step_two (n + 1))⟩

/-- First coordinate of `rk4Lorenz63Poly` has total degree `Nat.fib (4 * k + 1)` when `a ≠ 0` and
`h ≠ 0`. -/
theorem totalDegree_rk4Lorenz63Poly_zero {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) (b c : ℝ) (k : ℕ) :
    (rk4Lorenz63Poly a b c h k 0).totalDegree = Nat.fib (4 * k + 1) :=
  (rk4Lorenz63Poly_totalDegree ha hh b c k).1

/-- Second coordinate of `rk4Lorenz63Poly` has total degree `Nat.fib (4 * k + 2)` when `a ≠ 0` and
`h ≠ 0`. -/
theorem totalDegree_rk4Lorenz63Poly_one {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) (b c : ℝ) (k : ℕ) :
    (rk4Lorenz63Poly a b c h k 1).totalDegree = Nat.fib (4 * k + 2) :=
  (rk4Lorenz63Poly_totalDegree ha hh b c k).2.1

/-- Third coordinate of `rk4Lorenz63Poly` has total degree `Nat.fib (4 * k + 2)` when `a ≠ 0` and
`h ≠ 0`. -/
theorem totalDegree_rk4Lorenz63Poly_two {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) (b c : ℝ) (k : ℕ) :
    (rk4Lorenz63Poly a b c h k 2).totalDegree = Nat.fib (4 * k + 2) :=
  (rk4Lorenz63Poly_totalDegree ha hh b c k).2.2

/-- The maximum coordinate total degree of the `k`-step $\mathsf{RK4}$ Lorenz-63 polynomial
propagator is `Nat.fib (4 * k + 2)` for every `k : ℕ` whenever `a ≠ 0` and `h ≠ 0`. -/
theorem sup_totalDegree_rk4Lorenz63Poly {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) (b c : ℝ) (k : ℕ) :
    Finset.univ.sup (fun i : Fin 3 ↦ (rk4Lorenz63Poly a b c h k i).totalDegree) =
      Nat.fib (4 * k + 2) := by
  rcases rk4Lorenz63Poly_totalDegree ha hh b c k with ⟨h0, h1, h2⟩
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, h0]
      exact Nat.fib_le_fib_succ
    · simp only [Fin.mk_one, Fin.isValue, h1, le_rfl]
    · simp only [Fin.reduceFinMk, Fin.isValue, h2, le_rfl]
  · have hle := Finset.le_sup
      (f := fun i : Fin 3 ↦ (rk4Lorenz63Poly a b c h k i).totalDegree)
      (Finset.mem_univ (1 : Fin 3))
    rwa [h1] at hle

/-- One $\mathsf{RK4}$ step of Lorenz-63 has maximum coordinate degree `Nat.fib 6`. -/
theorem sup_totalDegree_rk4Lorenz63Poly_one_eq_fib {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0)
    (b c : ℝ) :
    Finset.univ.sup (fun i : Fin 3 ↦ (rk4Lorenz63Poly a b c h 1 i).totalDegree) =
      Nat.fib 6 :=
  sup_totalDegree_rk4Lorenz63Poly ha hh b c 1

/-- One $\mathsf{RK4}$ step of Lorenz-63 is a polynomial map of exact degree `8` (`F_6 = 8`). -/
theorem sup_totalDegree_rk4Lorenz63Poly_one {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) (b c : ℝ) :
    Finset.univ.sup (fun i : Fin 3 ↦ (rk4Lorenz63Poly a b c h 1 i).totalDegree) = 8 := by
  rw [sup_totalDegree_rk4Lorenz63Poly_one_eq_fib ha hh b c]
  decide

/-- Two $\mathsf{RK4}$ steps of Lorenz-63 have maximum coordinate degree `Nat.fib 10`. -/
theorem sup_totalDegree_rk4Lorenz63Poly_two_eq_fib {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0)
    (b c : ℝ) :
    Finset.univ.sup (fun i : Fin 3 ↦ (rk4Lorenz63Poly a b c h 2 i).totalDegree) =
      Nat.fib 10 :=
  sup_totalDegree_rk4Lorenz63Poly ha hh b c 2

/-- Two $\mathsf{RK4}$ steps of Lorenz-63 yield a polynomial propagator of exact degree `55`
(`F_{10} = 55`). -/
theorem sup_totalDegree_rk4Lorenz63Poly_two {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) (b c : ℝ) :
    Finset.univ.sup (fun i : Fin 3 ↦ (rk4Lorenz63Poly a b c h 2 i).totalDegree) = 55 := by
  rw [sup_totalDegree_rk4Lorenz63Poly_two_eq_fib ha hh b c]
  decide

private lemma totalDegree_lorenz63PolyMap_le (a b c : ℝ)
    (V : Fin 3 → MvPolynomial (Fin 3) ℝ) (d₀ d₁ : ℕ) (hd₀₁ : d₀ ≤ d₁)
    (hV0 : (V 0).totalDegree ≤ d₀) (hV1 : (V 1).totalDegree ≤ d₁)
    (hV2 : (V 2).totalDegree ≤ d₁) :
    (lorenz63PolyMap a b c V 0).totalDegree ≤ d₁ ∧
      (lorenz63PolyMap a b c V 1).totalDegree ≤ d₀ + d₁ ∧
      (lorenz63PolyMap a b c V 2).totalDegree ≤ d₀ + d₁ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lorenz63PolyMap_zero]
    exact (totalDegree_C_mul_le a _).trans
      ((totalDegree_sub_le _ _).trans (max_le hV1 (hV0.trans hd₀₁)))
  · rw [lorenz63PolyMap_one]
    have hb2 : (MvPolynomial.C b - V 2).totalDegree ≤ d₁ :=
      (totalDegree_sub_le _ _).trans (max_le (by simp) hV2)
    exact (totalDegree_sub_le _ _).trans
      (max_le ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hV0 hb2)) (by omega))
  · rw [lorenz63PolyMap_two]
    exact (totalDegree_sub_le _ _).trans
      (max_le ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hV0 hV1))
        (((totalDegree_C_mul_le c _).trans hV2).trans (by omega)))

private lemma totalDegree_add_smul_le (s : ℝ) (U W : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (e₀ e₁ : ℕ)
    (hU0 : (U 0).totalDegree ≤ e₀) (hU1 : (U 1).totalDegree ≤ e₁) (hU2 : (U 2).totalDegree ≤ e₁)
    (hW0 : (W 0).totalDegree ≤ e₀) (hW1 : (W 1).totalDegree ≤ e₁)
    (hW2 : (W 2).totalDegree ≤ e₁) :
    ((U + s • W) 0).totalDegree ≤ e₀ ∧
      ((U + s • W) 1).totalDegree ≤ e₁ ∧
      ((U + s • W) 2).totalDegree ≤ e₁ :=
  ⟨(MvPolynomial.totalDegree_add _ _).trans
      (max_le hU0 ((MvPolynomial.totalDegree_smul_le _ _).trans hW0)),
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le hU1 ((MvPolynomial.totalDegree_smul_le _ _).trans hW1)),
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le hU2 ((MvPolynomial.totalDegree_smul_le _ _).trans hW2))⟩

/-- Unconditional upper bound: for arbitrary parameters `a b c h : ℝ`, every coordinate of
`rk4Lorenz63Poly a b c h k` lies in `MvPolynomial.restrictTotalDegree (Fin 3) ℝ (F_{4k+2})`. -/
theorem rk4Lorenz63Poly_mem_restrictTotalDegree (a b c h : ℝ) (k : ℕ) (i : Fin 3) :
    rk4Lorenz63Poly a b c h k i ∈
      MvPolynomial.restrictTotalDegree (Fin 3) ℝ (Nat.fib (4 * k + 2)) := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  have hrk4 : ∀ m : ℕ,
      (rk4Lorenz63Poly a b c h m 0).totalDegree ≤ Nat.fib (4 * m + 1) ∧
        (rk4Lorenz63Poly a b c h m 1).totalDegree ≤ Nat.fib (4 * m + 2) ∧
        (rk4Lorenz63Poly a b c h m 2).totalDegree ≤ Nat.fib (4 * m + 2) := by
    intro m
    induction m with
    | zero => simp [MvPolynomial.totalDegree_X]
    | succ m ih =>
      rcases ih with ⟨ih0, ih1, ih2⟩
      rw [rk4Lorenz63Poly_succ]
      generalize rk4Lorenz63Poly a b c h m = V at ih0 ih1 ih2 ⊢
      let d₀ := Nat.fib (4 * m + 1)
      let d₁ := Nat.fib (4 * m + 2)
      have hd₀₁ : d₀ ≤ d₁ := Nat.fib_le_fib_succ
      simp only [rk4Step_apply]
      obtain ⟨hw₁0, hw₁1, hw₁2⟩ :=
        totalDegree_lorenz63PolyMap_le a b c V d₀ d₁ hd₀₁ ih0 ih1 ih2
      generalize lorenz63PolyMap a b c V = w₁ at hw₁0 hw₁1 hw₁2 ⊢
      obtain ⟨hu₁0, hu₁1, hu₁2⟩ := totalDegree_add_smul_le (h / 2) V w₁ d₁ (d₀ + d₁)
        (ih0.trans hd₀₁) (ih1.trans (by omega)) (ih2.trans (by omega)) hw₁0 hw₁1 hw₁2
      generalize V + (h / 2) • w₁ = u₁ at hu₁0 hu₁1 hu₁2 ⊢
      obtain ⟨hw₂0, hw₂1, hw₂2⟩ :=
        totalDegree_lorenz63PolyMap_le a b c u₁ d₁ (d₀ + d₁) (by omega) hu₁0 hu₁1 hu₁2
      generalize lorenz63PolyMap a b c u₁ = w₂ at hw₂0 hw₂1 hw₂2 ⊢
      obtain ⟨hu₂0, hu₂1, hu₂2⟩ := totalDegree_add_smul_le (h / 2) V w₂ (d₀ + d₁) (d₀ + 2 * d₁)
        (ih0.trans (by omega)) (ih1.trans (by omega)) (ih2.trans (by omega))
        hw₂0 (hw₂1.trans (by omega)) (hw₂2.trans (by omega))
      generalize V + (h / 2) • w₂ = u₂ at hu₂0 hu₂1 hu₂2 ⊢
      obtain ⟨hw₃0, hw₃1, hw₃2⟩ := totalDegree_lorenz63PolyMap_le a b c u₂
        (d₀ + d₁) (d₀ + 2 * d₁) (by omega) hu₂0 hu₂1 hu₂2
      generalize lorenz63PolyMap a b c u₂ = w₃ at hw₃0 hw₃1 hw₃2 ⊢
      obtain ⟨hu₃0, hu₃1, hu₃2⟩ := totalDegree_add_smul_le h V w₃ (d₀ + 2 * d₁) (2 * d₀ + 3 * d₁)
        (ih0.trans (by omega)) (ih1.trans (by omega)) (ih2.trans (by omega))
        hw₃0 (hw₃1.trans (by omega)) (hw₃2.trans (by omega))
      generalize V + h • w₃ = u₃ at hu₃0 hu₃1 hu₃2 ⊢
      obtain ⟨hw₄0, hw₄1, hw₄2⟩ := totalDegree_lorenz63PolyMap_le a b c u₃
        (d₀ + 2 * d₁) (2 * d₀ + 3 * d₁) (by omega) hu₃0 hu₃1 hu₃2
      generalize lorenz63PolyMap a b c u₃ = w₄ at hw₄0 hw₄1 hw₄2 ⊢
      have hcomb : ∀ (j : Fin 3) (e : ℕ),
          (V j).totalDegree ≤ e → (w₁ j).totalDegree ≤ e → (w₂ j).totalDegree ≤ e →
          (w₃ j).totalDegree ≤ e → (w₄ j).totalDegree ≤ e →
          ((V + (h / 6) • (w₁ + (2 : ℝ) • w₂ + (2 : ℝ) • w₃ + w₄)) j).totalDegree ≤ e := by
        intro j e hVj h1 h2 h3 h4
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le hVj ?_)
        refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ h4)
        refine (MvPolynomial.totalDegree_add _ _).trans
          (max_le ?_ ((MvPolynomial.totalDegree_smul_le _ _).trans h3))
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le h1 ((MvPolynomial.totalDegree_smul_le _ _).trans h2))
      rw [← fib_four_step_one m, ← fib_four_step_two m]
      exact ⟨hcomb 0 _ (ih0.trans (by omega)) (hw₁0.trans (by omega))
          (hw₂0.trans (by omega)) (hw₃0.trans (by omega)) (hw₄0.trans (by omega)),
        hcomb 1 _ (ih1.trans (by omega)) (hw₁1.trans (by omega))
          (hw₂1.trans (by omega)) (hw₃1.trans (by omega)) (hw₄1.trans (by omega)),
        hcomb 2 _ (ih2.trans (by omega)) (hw₁2.trans (by omega))
          (hw₂2.trans (by omega)) (hw₃2.trans (by omega)) (hw₄2.trans (by omega))⟩
  rcases hrk4 k with ⟨h0, h1, h2⟩
  fin_cases i
  · exact h0.trans Nat.fib_le_fib_succ
  · exact h1
  · exact h2

/-- Every coordinate of the one-step $\mathsf{RK4}$ Lorenz-63 polynomial propagator has total
degree at most `8` (`∈ restrictTotalDegree (Fin 3) ℝ 8`). -/
theorem rk4Lorenz63Poly_one_mem_restrictTotalDegree (a b c h : ℝ) (i : Fin 3) :
    rk4Lorenz63Poly a b c h 1 i ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ 8 :=
  rk4Lorenz63Poly_mem_restrictTotalDegree a b c h 1 i

/-- No polynomial map of degree `p < Nat.fib (4 * k + 2)` can replicate the `k`-step
$\mathsf{RK4}$ Lorenz-63 propagator everywhere on `EuclideanSpace ℝ (Fin 3)` when `a ≠ 0` and
`h ≠ 0`. -/
theorem not_exists_mvPolynomial_le_of_lt_fib {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) (b c : ℝ)
    {k p : ℕ} (hp : p < Nat.fib (4 * k + 2)) :
    ¬ ∃ P : Fin 3 → MvPolynomial (Fin 3) ℝ,
      (∀ i, P i ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ p) ∧
      ∀ u₀ : EuclideanSpace ℝ (Fin 3),
        WithLp.toLp 2 (fun i ↦ MvPolynomial.eval u₀.ofLp (P i)) =
          rk4 (lorenz63Field a b c) u₀ h k := by
  rintro ⟨P, hPdeg, hPeval⟩
  have hPeq := eq_rk4Lorenz63Poly_of_eval hPeval
  have h1 := hPdeg 1
  rw [hPeq, MvPolynomial.mem_restrictTotalDegree,
    totalDegree_rk4Lorenz63Poly_one ha hh b c k] at h1
  omega

/-! ### Specializations to the Standard Lorenz-63 Parameters `(10, 28, 8 / 3)` -/

/-- Exact Fibonacci coordinate total degrees `(F_{4k+1}, F_{4k+2}, F_{4k+2})` for the standard
Lorenz-63 system `(a, b, c) = (10, 28, 8 / 3)` at any nonzero step size `h ≠ 0`. -/
theorem rk4Lorenz63Poly_standard_totalDegree {h : ℝ} (hh : h ≠ 0) (k : ℕ) :
    (rk4Lorenz63Poly 10 28 (8 / 3) h k 0).totalDegree = Nat.fib (4 * k + 1) ∧
      (rk4Lorenz63Poly 10 28 (8 / 3) h k 1).totalDegree = Nat.fib (4 * k + 2) ∧
      (rk4Lorenz63Poly 10 28 (8 / 3) h k 2).totalDegree = Nat.fib (4 * k + 2) :=
  rk4Lorenz63Poly_totalDegree (by norm_num) hh 28 (8 / 3) k

/-- Maximum coordinate total degree `F_{4k+2}` for the `k`-step $\mathsf{RK4}$ standard Lorenz-63
propagator at any nonzero step size `h ≠ 0`. -/
theorem sup_totalDegree_rk4Lorenz63Poly_standard {h : ℝ} (hh : h ≠ 0) (k : ℕ) :
    Finset.univ.sup (fun i : Fin 3 ↦ (rk4Lorenz63Poly 10 28 (8 / 3) h k i).totalDegree) =
      Nat.fib (4 * k + 2) :=
  sup_totalDegree_rk4Lorenz63Poly (by norm_num) hh 28 (8 / 3) k

/-- For any subsampling factor `k ≥ 2` and nonzero solver step `h ≠ 0`, no polynomial propagator
of degree `p ≤ 16` can exactly replicate `k`-subsampled $\mathsf{RK4}$ trajectories of
`standardLorenz63Field` (since `F_{4k+2} ≥ F_{10} = 55 > 16`). -/
theorem not_exists_mvPolynomial_le_sixteen_rk4_standardLorenz63 {h : ℝ} (hh : h ≠ 0)
    {k p : ℕ} (hk : 2 ≤ k) (hp : p ≤ 16) :
    ¬ ∃ P : Fin 3 → MvPolynomial (Fin 3) ℝ,
      (∀ i, P i ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ p) ∧
      ∀ u₀ : EuclideanSpace ℝ (Fin 3),
        WithLp.toLp 2 (fun i ↦ MvPolynomial.eval u₀.ofLp (P i)) =
          rk4 standardLorenz63Field u₀ h k := by
  rw [standardLorenz63Field_def]
  have hf10 : 55 ≤ Nat.fib (4 * k + 2) := by
    have hmono : Nat.fib 10 ≤ Nat.fib (4 * k + 2) := Nat.fib_mono (by omega)
    have h55 : Nat.fib 10 = 55 := by decide
    omega
  exact not_exists_mvPolynomial_le_of_lt_fib (by norm_num) hh 28 (8 / 3) (by omega)

end Papers.arxiv_2507_09652

end
