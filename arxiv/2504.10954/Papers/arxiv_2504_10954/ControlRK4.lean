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

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Papers.arxiv_2504_10954.Defs

import Mathlib.Tactic

/-!
# Sampled-Data Fourth-Order Runge–Kutta Discretization (`controlRK4Step`)

API for the fourth-order Runge–Kutta zero-order-hold sampled-data discretization
`controlRK4Step` (Sections 2 and 5 of `arXiv:2504.10954v2`), backed by PaperLib's
`_root_.rk4Step` (`PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour`).

## Main declarations

* `Papers.arxiv_2504_10954.controlRK4Step_eq_add_div_six_smul`
* `Papers.arxiv_2504_10954.controlRK4Step_zero_dt`
* `Papers.arxiv_2504_10954.isSystemEquilibrium_controlRK4Step_of_vectorField_zero`
* `Papers.arxiv_2504_10954.continuous_controlRK4Step`
* `Papers.arxiv_2504_10954.controlRK4Step_hasDerivAt_zero`

## Source correspondence

* Section 2 (line 164): `controlRK4Step_hasDerivAt_zero` (first-order sampled-data consistency).
* Section 5.1 (lines 390–394) & Section 5.2 (line 428):
  `isSystemEquilibrium_controlRK4Step_of_vectorField_zero`, `continuous_controlRK4Step`.
-/

public section

namespace Papers.arxiv_2504_10954

open Filter
open scoped Topology

section ControlRK4Step

/-- Explicit weighted-stage expansion of `controlRK4Step`. -/
theorem controlRK4Step_eq_add_div_six_smul {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (dt : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    controlRK4Step f dt x u =
      x + (dt / 6 : ℝ) •
        (_root_.rk4Stage1 (fun _ z ↦ f z u) 0 x +
          (2 : ℝ) • _root_.rk4Stage2 (fun _ z ↦ f z u) dt 0 x +
          (2 : ℝ) • _root_.rk4Stage3 (fun _ z ↦ f z u) dt 0 x +
          _root_.rk4Stage4 (fun _ z ↦ f z u) dt 0 x) := by
  rw [controlRK4Step_def]
  exact _root_.rk4Step_eq_add_div_six_smul (fun _ z ↦ f z u) dt 0 x

/-- At step size $\Delta t = 0$, `controlRK4Step` reduces to the state identity. -/
@[simp, grind =]
theorem controlRK4Step_zero_dt {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    controlRK4Step f 0 x u = x := by
  rw [controlRK4Step_def]
  exact _root_.rk4Step_zero (fun _ z ↦ f z u) 0 x

/-- Any continuous-time equilibrium $f(\bar{x}, \bar{u}) = 0$ is an exact discrete-time equilibrium
of `controlRK4Step f dt` for every $\Delta t \in \mathbb{R}$. -/
theorem isSystemEquilibrium_controlRK4Step_of_vectorField_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x_bar : EuclideanSpace ℝ (Fin n)} {u_bar : EuclideanSpace ℝ (Fin m)}
    (hf : f x_bar u_bar = 0) (dt : ℝ) :
    IsSystemEquilibrium (controlRK4Step f dt) x_bar u_bar := by
  rw [isSystemEquilibrium_iff, controlRK4Step_def]
  exact _root_.rk4Step_eq_self_of_equilibrium (fun _ ↦ hf) dt 0

/-- Joint continuity of `controlRK4Step f dt` on $\mathbb{R}^n \times \mathbb{R}^m$ whenever
`f` is continuous on $\mathbb{R}^n \times \mathbb{R}^m$. -/
theorem continuous_controlRK4Step {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous (Function.uncurry f)) (dt : ℝ) :
    Continuous (Function.uncurry (controlRK4Step f dt)) := by
  have hk1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      f p.1 p.2) := hf
  have hk2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      f (p.1 + (dt / 2) • f p.1 p.2) p.2) :=
    hf.comp (Continuous.prodMk (by fun_prop) continuous_snd)
  have hk3 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      f (p.1 + (dt / 2) • f (p.1 + (dt / 2) • f p.1 p.2) p.2) p.2) :=
    hf.comp (Continuous.prodMk (by fun_prop) continuous_snd)
  have hk4 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      f (p.1 + dt • f (p.1 + (dt / 2) • f (p.1 + (dt / 2) • f p.1 p.2) p.2) p.2) p.2) :=
    hf.comp (Continuous.prodMk (by fun_prop) continuous_snd)
  have h_eq : Function.uncurry (controlRK4Step f dt) = fun p ↦
      p.1 + (dt / 6 : ℝ) •
        (f p.1 p.2 + (2 : ℝ) • f (p.1 + (dt / 2) • f p.1 p.2) p.2 +
          (2 : ℝ) • f (p.1 + (dt / 2) • f (p.1 + (dt / 2) • f p.1 p.2) p.2) p.2 +
          f (p.1 + dt • f (p.1 + (dt / 2) • f (p.1 + (dt / 2) • f p.1 p.2) p.2) p.2) p.2) := by
    funext p
    rw [Function.uncurry_apply_pair, controlRK4Step_eq_add_div_six_smul]
    rfl
  rw [h_eq]
  fun_prop

/-- **First-Order Sampled-Data Consistency of RK4 (Section 2, line 164)**:
at $\Delta t = 0$, the derivative of `dt ↦ controlRK4Step f dt x u` equals $f(x, u)$ whenever
$z \mapsto f(z, u)$ is continuous at $x$. -/
theorem controlRK4Step_hasDerivAt_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (hf : ContinuousAt (fun z ↦ f z u) x) :
    HasDerivAt (fun dt ↦ controlRK4Step f dt x u) (f x u) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hhalf : Filter.Tendsto (fun dt : ℝ ↦ dt / 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := (continuous_id.div_const (2 : ℝ)).continuousAt (x := (0 : ℝ)) |>.tendsto
    simpa using h
  have hk1 : Filter.Tendsto (fun dt : ℝ ↦ _root_.rk4Stage1 (fun _ z ↦ f z u) 0 x)
      (𝓝 (0 : ℝ)) (𝓝 (f x u)) := tendsto_const_nhds
  have hk2 : Filter.Tendsto (fun dt : ℝ ↦ _root_.rk4Stage2 (fun _ z ↦ f z u) dt 0 x)
      (𝓝 (0 : ℝ)) (𝓝 (f x u)) := by
    have harg : Filter.Tendsto (fun dt : ℝ ↦ x + (dt / 2) • f x u) (𝓝 (0 : ℝ)) (𝓝 x) := by
      have h := (tendsto_const_nhds (x := x)).add (hhalf.smul hk1)
      simpa using h
    exact hf.tendsto.comp harg
  have hk3 : Filter.Tendsto (fun dt : ℝ ↦ _root_.rk4Stage3 (fun _ z ↦ f z u) dt 0 x)
      (𝓝 (0 : ℝ)) (𝓝 (f x u)) := by
    have harg : Filter.Tendsto (fun dt : ℝ ↦ x + (dt / 2) •
        _root_.rk4Stage2 (fun _ z ↦ f z u) dt 0 x) (𝓝 (0 : ℝ)) (𝓝 x) := by
      have h := (tendsto_const_nhds (x := x)).add (hhalf.smul hk2)
      simpa using h
    exact hf.tendsto.comp harg
  have hk4 : Filter.Tendsto (fun dt : ℝ ↦ _root_.rk4Stage4 (fun _ z ↦ f z u) dt 0 x)
      (𝓝 (0 : ℝ)) (𝓝 (f x u)) := by
    have harg : Filter.Tendsto (fun dt : ℝ ↦ x + dt •
        _root_.rk4Stage3 (fun _ z ↦ f z u) dt 0 x) (𝓝 (0 : ℝ)) (𝓝 x) := by
      have h := (tendsto_const_nhds (x := x)).add
        ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.smul hk3)
      simpa using h
    exact hf.tendsto.comp harg
  have hinc : Filter.Tendsto (fun dt : ℝ ↦ _root_.rk4Increment (fun _ z ↦ f z u) dt 0 x)
      (𝓝 (0 : ℝ)) (𝓝 (f x u)) := by
    have hsum : Filter.Tendsto (fun dt : ℝ ↦
        (1 / 6 : ℝ) • (_root_.rk4Stage1 (fun _ z ↦ f z u) 0 x +
          (2 : ℝ) • _root_.rk4Stage2 (fun _ z ↦ f z u) dt 0 x +
          (2 : ℝ) • _root_.rk4Stage3 (fun _ z ↦ f z u) dt 0 x +
          _root_.rk4Stage4 (fun _ z ↦ f z u) dt 0 x))
        (𝓝 (0 : ℝ)) (𝓝 ((1 / 6 : ℝ) • (f x u + (2 : ℝ) • f x u + (2 : ℝ) • f x u + f x u))) :=
      (tendsto_const_nhds (x := (1 / 6 : ℝ))).smul
        (((hk1.add ((tendsto_const_nhds (x := (2 : ℝ))).smul hk2)).add
          ((tendsto_const_nhds (x := (2 : ℝ))).smul hk3)).add hk4)
    have hcoef : (1 / 6 : ℝ) • (f x u + (2 : ℝ) • f x u + (2 : ℝ) • f x u + f x u) = f x u := by
      module
    simpa only [_root_.rk4Increment_apply, hcoef] using hsum
  refine (hinc.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt (hdt : dt ≠ 0)
  rw [zero_add, controlRK4Step_zero_dt, controlRK4Step_def, _root_.rk4Step_apply,
    add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hdt, one_smul]

end ControlRK4Step

end Papers.arxiv_2504_10954

end
