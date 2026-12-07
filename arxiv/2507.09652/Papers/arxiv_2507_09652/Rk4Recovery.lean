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

public import Papers.arxiv_2507_09652.Normalization
public import Papers.arxiv_2507_09652.PolyOde

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact OLS Recovery and Subsampling Degree Obstructions for RK4 Lorenz-63

Synthesis module connecting the symbolic fourth-order Runge--Kutta ($\mathsf{RK4}$) Lorenz-63
polynomial propagator and Fibonacci degree theorems (`PolyOde.lean`) with the ordinary least
squares (OLS) polynomial propagator estimator (`Propagator.lean`), full/diagonal data
normalizations (`Normalization.lean`), benchmark vector fields (`DynamicalSystems.lean`), and Valid
Prediction Time ($\mathsf{VPT}_\varepsilon$, `Setup.lean`) for `arXiv:2507.09652v2`
(*"Machine-Precision Prediction of Low-Dimensional Chaotic Systems from Noise-Free Data"* by
Christof Schötz and Niklas Boers), proved under standard Lean axioms.

## Main declarations

- **Polynomial evaluation bridges for benchmark vector fields and $\mathsf{RK4}$ propagators**:
  - `Papers.arxiv_2507_09652.evalPolyMap_lorenz63MvPoly`,
    `Papers.arxiv_2507_09652.evalPolyMap_lorenz96MvPoly`,
    `Papers.arxiv_2507_09652.estimatedPropagator_ne_thomasField`,
    `Papers.arxiv_2507_09652.evalPolyMap_rk4Lorenz63Poly`,
    `Papers.arxiv_2507_09652.evalPolyMap_rk4Lorenz63Poly_standard`,
    `Papers.arxiv_2507_09652.subsampled_rk4_succ`.
- **Exact OLS recovery of $k$-subsampled and one-step ($\Delta t = \Delta t_0$, degree $8$)
  $\mathsf{RK4}$ Lorenz-63 propagators**:
  - `Papers.arxiv_2507_09652.olsCoefficients_rk4Lorenz63_eq_coeff`,
    `Papers.arxiv_2507_09652.estimatedPropagator_olsCoefficients_rk4Lorenz63`,
    `Papers.arxiv_2507_09652.propagatorForecast_olsCoefficients_rk4Lorenz63`,
    `Papers.arxiv_2507_09652.seqValidPredictionTime_olsCoefficients_rk4Lorenz63`,
    `Papers.arxiv_2507_09652.estimatedPropagator_olsCoefficients_rk4Step_standardLorenz63`,
    `Papers.arxiv_2507_09652.fullUnnormalize_ols_rk4Step_standardLorenz63`,
    `Papers.arxiv_2507_09652.seqValidPredictionTime_rk4Step_standardLorenz63`.
- **Subsampling degree obstructions ($p < F_{4k+2}$ and $k \ge 2, p \le 16$)**:
  - `Papers.arxiv_2507_09652.estimatedPropagator_ne_rk4_lorenz63_of_lt_fib`,
    `Papers.arxiv_2507_09652.estimatedPropagator_olsCoefficients_ne_rk4_standardLorenz63`.
- **Non-degenerate ODE trajectory variance witness**:
  - `Papers.arxiv_2507_09652.exists_nonconstant_odeSolution_hasTrajectoryVariance`.

## Source correspondence

- `arXiv:2507.09652v2` (`sec_results.tex`, Section 3.2, and `sec_app_polyode.tex`):
  - When the observation step equals the solver step ($\Delta t = \Delta t_0$, $k = 1$), one
    $\mathsf{RK4}$ step of Lorenz-63 is an exact degree-$8$ polynomial propagator ($F_6 = 8$), so
    OLS polynomial regression of degree $p \ge 8$ (in particular $p = 8$) with invertible design
    Gram matrix recovers the $\mathsf{RK4}$ propagator and multi-step trajectories identically:
    `estimatedPropagator_olsCoefficients_rk4Lorenz63`,
    `estimatedPropagator_olsCoefficients_rk4Step_standardLorenz63`,
    `fullUnnormalize_ols_rk4Step_standardLorenz63`,
    `seqValidPredictionTime_rk4Step_standardLorenz63`.
  - For $k$-subsampled $\mathsf{RK4}$ Lorenz-63 trajectories with $k \ge 2$ ($F_{4k+2} \ge F_{10} =
    55$), no polynomial propagator of degree $p \le 16$ can replicate the $k$-step $\mathsf{RK4}$
    map across $\mathbb{R}^3$: `estimatedPropagator_ne_rk4_lorenz63_of_lt_fib`,
    `estimatedPropagator_olsCoefficients_ne_rk4_standardLorenz63`.
- `arXiv:2507.09652v2` (`sec_setup.tex`, `\label{sec:setup}` and `sec_conclusion.tex`):
  - Polynomial representation of Lorenz-63 and Lorenz-96 dynamics versus non-polynomiality of
    Thomas' cyclically symmetric attractor across all polynomial feature degrees:
    `evalPolyMap_lorenz63MvPoly`, `evalPolyMap_lorenz96MvPoly`,
    `estimatedPropagator_ne_thomasField`.
  - Non-constant global Lipschitz ODE trajectory possessing exact asymptotic mean and positive
    asymptotic variance: `exists_nonconstant_odeSolution_hasTrajectoryVariance`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_09652

open Filter MeasureTheory Topology
open scoped Matrix

/-! ### Polynomial Evaluation Bridges for Vector Fields and RK4 Propagators -/

/-- Evaluating `lorenz63MvPoly a b c` via `evalPolyMap` recovers `lorenz63Field a b c`. -/
@[simp]
theorem evalPolyMap_lorenz63MvPoly (a b c : ℝ) :
    evalPolyMap (lorenz63MvPoly a b c) = lorenz63Field a b c := by
  funext u
  ext i
  simp [evalPolyMap_apply]

/-- Evaluating `lorenz96MvPoly m F` via `evalPolyMap` recovers `lorenz96Field m F`. -/
@[simp]
theorem evalPolyMap_lorenz96MvPoly (m : ℕ) (F : ℝ) :
    evalPolyMap (lorenz96MvPoly m F) = lorenz96Field m F := by
  funext u
  ext i
  simp [evalPolyMap_apply]

/-- Multivariate polynomial tuple associated to a monomial regression coefficient matrix
`β : Matrix (MonomialIdx d p) (Fin d) ℝ`. -/
private noncomputable def coeffMatrixToMvPoly {d p : ℕ}
    (β : Matrix (MonomialIdx d p) (Fin d) ℝ) (i : Fin d) : MvPolynomial (Fin d) ℝ :=
  ∑ α : MonomialIdx d p, MvPolynomial.monomial α.1 (β α i)

private theorem coeffMatrixToMvPoly_mem_restrictTotalDegree {d p : ℕ}
    (β : Matrix (MonomialIdx d p) (Fin d) ℝ) (i : Fin d) :
    coeffMatrixToMvPoly β i ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p :=
  Submodule.sum_mem _ fun α _ ↦ MvPolynomial.monomial_mem_restrictTotalDegree α.2 (β α i)

private theorem eval_coeffMatrixToMvPoly {d p : ℕ}
    (β : Matrix (MonomialIdx d p) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    MvPolynomial.eval s.ofLp (coeffMatrixToMvPoly β i) = estimatedPropagator β s i := by
  rw [coeffMatrixToMvPoly, map_sum, estimatedPropagator_coord]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [polyFeature_eq_eval_monomial, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]

/-- No polynomial regression model `estimatedPropagator β` of any degree `p` can represent the
non-polynomial vector field `thomasField b` of Thomas' cyclically symmetric attractor. -/
theorem estimatedPropagator_ne_thomasField (b : ℝ) (p : ℕ)
    (β : Matrix (MonomialIdx 3 p) (Fin 3) ℝ) :
    estimatedPropagator β ≠ thomasField b := by
  intro heq
  refine not_exists_mvPolynomial_thomasField b ⟨coeffMatrixToMvPoly β, fun u i ↦ ?_⟩
  rw [eval_coeffMatrixToMvPoly, heq]

/-- Evaluating the symbolic `k`-step $\mathsf{RK4}$ Lorenz-63 polynomial tuple
`rk4Lorenz63Poly a b c h k` via `evalPolyMap` equals the `k`-step numerical $\mathsf{RK4}$
propagator `fun u₀ ↦ rk4 (lorenz63Field a b c) u₀ h k`. -/
@[simp]
theorem evalPolyMap_rk4Lorenz63Poly (a b c h : ℝ) (k : ℕ) :
    evalPolyMap (rk4Lorenz63Poly a b c h k) = fun u₀ ↦ rk4 (lorenz63Field a b c) u₀ h k := by
  funext u₀
  rw [evalPolyMap_apply]
  exact eval_rk4Lorenz63Poly a b c h k u₀

/-- Specialization of `evalPolyMap_rk4Lorenz63Poly` to `standardLorenz63Field`. -/
theorem evalPolyMap_rk4Lorenz63Poly_standard (h : ℝ) (k : ℕ) :
    evalPolyMap (rk4Lorenz63Poly 10 28 (8 / 3) h k) =
      fun u₀ ↦ rk4 standardLorenz63Field u₀ h k := by
  rw [standardLorenz63Field_def, evalPolyMap_rk4Lorenz63Poly]

/-- Temporal subsampling step relation: taking every `k`-th sample `y i = rk4 f u₀ h (i * k)` of an
$\mathsf{RK4}$ trajectory produces consecutive observations evolving under the `k`-step propagator
`fun u ↦ rk4 f u h k`. -/
theorem subsampled_rk4_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (u₀ : E) (h : ℝ) (k : ℕ) (i : ℕ) :
    rk4 f u₀ h ((i + 1) * k) = rk4 f (rk4 f u₀ h (i * k)) h k := by
  rw [Nat.add_mul, one_mul, rk4_add]

/-! ### Exact OLS Recovery of RK4 Lorenz-63 Propagators -/

private theorem totalDegree_rk4Lorenz63Poly_le_of_fib_le {p k : ℕ}
    (hp : Nat.fib (4 * k + 2) ≤ p) (a b c h : ℝ) (i : Fin 3) :
    (rk4Lorenz63Poly a b c h k i).totalDegree ≤ p := by
  have hmem := rk4Lorenz63Poly_mem_restrictTotalDegree a b c h k i
  rw [MvPolynomial.mem_restrictTotalDegree] at hmem
  exact hmem.trans hp

/-- Exact OLS coefficient recovery for `k`-subsampled $\mathsf{RK4}$ Lorenz-63: whenever
`Nat.fib (4 * k + 2) ≤ p` and the degree-`p` monomial design Gram matrix is invertible,
`olsCoefficients p y` recovers the exact monomial coefficients of `rk4Lorenz63Poly a b c h k`. -/
theorem olsCoefficients_rk4Lorenz63_eq_coeff {m k p : ℕ}
    (hp : Nat.fib (4 * k + 2) ≤ p) {a b c h : ℝ}
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hy : ∀ i : Fin m, y i.succ = rk4 (lorenz63Field a b c) (y i.castSucc) h k)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y)) :
    olsCoefficients p y =
      Matrix.of fun (α : MonomialIdx 3 p) (j : Fin 3) ↦
        (rk4Lorenz63Poly a b c h k j).coeff α.1 := by
  refine olsCoefficients_eq_coeff (totalDegree_rk4Lorenz63Poly_le_of_fib_le hp a b c h)
    (fun i ↦ ?_) hX
  rw [evalPolyMap_rk4Lorenz63Poly, hy i]

/-- Exact OLS propagator recovery for `k`-subsampled $\mathsf{RK4}$ Lorenz-63: whenever
`Nat.fib (4 * k + 2) ≤ p` and the design Gram matrix is invertible, the learned OLS propagator
coincides identically on all of $\mathbb{R}^3$ with the `k`-step $\mathsf{RK4}$ propagator. -/
theorem estimatedPropagator_olsCoefficients_rk4Lorenz63 {m k p : ℕ}
    (hp : Nat.fib (4 * k + 2) ≤ p) {a b c h : ℝ}
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hy : ∀ i : Fin m, y i.succ = rk4 (lorenz63Field a b c) (y i.castSucc) h k)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y)) :
    estimatedPropagator (olsCoefficients p y) =
      fun s ↦ rk4 (lorenz63Field a b c) s h k := by
  have heq := estimatedPropagator_olsCoefficients_eq_evalPolyMap
    (totalDegree_rk4Lorenz63Poly_le_of_fib_le hp a b c h)
    (fun i ↦ by rw [evalPolyMap_rk4Lorenz63Poly, hy i]) hX
  rwa [evalPolyMap_rk4Lorenz63Poly] at heq

/-- Exact multi-step forecast recovery for `k`-subsampled $\mathsf{RK4}$ Lorenz-63 from any initial
state `z₀` (covering both sequential and random test modes). -/
theorem propagatorForecast_olsCoefficients_rk4Lorenz63 {m k p : ℕ}
    (hp : Nat.fib (4 * k + 2) ≤ p) {a b c h : ℝ}
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hy : ∀ i : Fin m, y i.succ = rk4 (lorenz63Field a b c) (y i.castSucc) h k)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (z₀ : EuclideanSpace ℝ (Fin 3)) (j : ℕ) :
    propagatorForecast (estimatedPropagator (olsCoefficients p y)) z₀ j =
      rk4 (lorenz63Field a b c) z₀ h (j * k) := by
  rw [estimatedPropagator_olsCoefficients_rk4Lorenz63 hp hy hX,
    propagatorForecast_eq_iterate, rk4_mul]

/-- Exact horizon-maximal Valid Prediction Time (`dt * H`) for `k`-subsampled $\mathsf{RK4}$
Lorenz-63 whenever `Nat.fib (4 * k + 2) ≤ p` and the Gram matrix is invertible. -/
theorem seqValidPredictionTime_olsCoefficients_rk4Lorenz63 {m k p : ℕ}
    (hp : Nat.fib (4 * k + 2) ≤ p) {a b c h : ℝ}
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hy : ∀ i : Fin m, y i.succ = rk4 (lorenz63Field a b c) (y i.castSucc) h k)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (z₀ : EuclideanSpace ℝ (Fin 3)) (dt σ ε : ℝ) (hε : 0 ≤ ε) (hσ : 0 ≤ σ) (H : ℕ) :
    seqValidPredictionTime dt σ ε H
      (fun j ↦ rk4 (lorenz63Field a b c) z₀ h (j * k))
      (propagatorForecast (estimatedPropagator (olsCoefficients p y)) z₀) = dt * H := by
  have hforecast :
      propagatorForecast (estimatedPropagator (olsCoefficients p y)) z₀ =
        fun j ↦ rk4 (lorenz63Field a b c) z₀ h (j * k) := by
    funext j
    exact propagatorForecast_olsCoefficients_rk4Lorenz63 hp hy hX z₀ j
  rw [hforecast, seqValidPredictionTime_def, validPredictionTime_self dt σ ε hε hσ]

/-- When the observation time step equals the solver step ($\Delta t = \Delta t_0$, $k = 1$), any
polynomial degree $p \ge 8$ (in particular $p = 8$, since $F_6 = 8$) with invertible design Gram
matrix recovers the one-step $\mathsf{RK4}$ propagator of `standardLorenz63Field` identically on all
of $\mathbb{R}^3$. -/
theorem estimatedPropagator_olsCoefficients_rk4Step_standardLorenz63 {m p : ℕ} (hp : 8 ≤ p)
    {h : ℝ} {y : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hy : ∀ i : Fin m, y i.succ = rk4Step standardLorenz63Field (y i.castSucc) h)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y)) :
    estimatedPropagator (olsCoefficients p y) =
      fun s ↦ rk4Step standardLorenz63Field s h := by
  have hfib : Nat.fib (4 * 1 + 2) ≤ p := by
    have hf6 : Nat.fib (4 * 1 + 2) = 8 := by decide
    omega
  have hy' : ∀ i : Fin m, y i.succ = rk4 (lorenz63Field 10 28 (8 / 3)) (y i.castSucc) h 1 := by
    intro i
    rw [← standardLorenz63Field_def, rk4_one, hy i]
  simpa only [standardLorenz63Field_def, rk4_one] using
    estimatedPropagator_olsCoefficients_rk4Lorenz63 hfib hy' hX

/-- Full-normalization (`fullNormalize`) counterpart of exact degree-$\ge 8$ OLS recovery for one
$\mathsf{RK4}$ step of `standardLorenz63Field`. -/
theorem fullUnnormalize_ols_rk4Step_standardLorenz63 {m p : ℕ} (hp : 8 ≤ p)
    {h : ℝ} {y : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hy : ∀ i : Fin m, y i.succ = rk4Step standardLorenz63Field (y i.castSucc) h)
    (hS : (unbiasedSampleCov y).PosDef)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (s : EuclideanSpace ℝ (Fin 3)) :
    affineUnnormalize (Matrix.covSqrt (unbiasedSampleCov y)) (empiricalMean y)
        (estimatedPropagator (olsCoefficients p (fullNormalize y))
          (affineNormalize (Matrix.posDefInvSqrt (unbiasedSampleCov y)) (empiricalMean y) s)) =
      rk4Step standardLorenz63Field s h := by
  rw [fullUnnormalize_estimatedPropagator_olsCoefficients_fullNormalize p hS hX s,
    estimatedPropagator_olsCoefficients_rk4Step_standardLorenz63 hp hy hX]

/-- Under degree-$\ge 8$ exact OLS recovery of one-step $\mathsf{RK4}$ `standardLorenz63Field`,
`seqValidPredictionTime` attains the full forecast horizon `h * H` for every `H : ℕ`. -/
theorem seqValidPredictionTime_rk4Step_standardLorenz63 {m p : ℕ} (hp : 8 ≤ p)
    {h : ℝ} {y : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hy : ∀ i : Fin m, y i.succ = rk4Step standardLorenz63Field (y i.castSucc) h)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (z₀ : EuclideanSpace ℝ (Fin 3)) (σ ε : ℝ) (hε : 0 ≤ ε) (hσ : 0 ≤ σ) (H : ℕ) :
    seqValidPredictionTime h σ ε H
      (rk4 standardLorenz63Field z₀ h)
      (propagatorForecast (estimatedPropagator (olsCoefficients p y)) z₀) = h * H := by
  have hfib : Nat.fib (4 * 1 + 2) ≤ p := by
    have hf6 : Nat.fib (4 * 1 + 2) = 8 := by decide
    omega
  have hy' : ∀ i : Fin m, y i.succ = rk4 (lorenz63Field 10 28 (8 / 3)) (y i.castSucc) h 1 := by
    intro i
    rw [← standardLorenz63Field_def, rk4_one, hy i]
  have hvpt := seqValidPredictionTime_olsCoefficients_rk4Lorenz63 hfib hy' hX
    z₀ h σ ε hε hσ H
  simpa only [standardLorenz63Field_def, mul_one] using hvpt

/-! ### Subsampling Degree Obstructions (`p < F_{4k+2}` and `2 ≤ k, p ≤ 16`) -/

/-- When `a ≠ 0`, `h ≠ 0`, and `p < Nat.fib (4 * k + 2)`, no polynomial propagator
`estimatedPropagator β` of degree `p` agrees everywhere on $\mathbb{R}^3$ with the `k`-step
$\mathsf{RK4}$ Lorenz-63 propagator. -/
theorem estimatedPropagator_ne_rk4_lorenz63_of_lt_fib {a h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0)
    (b c : ℝ) {k p : ℕ} (hp : p < Nat.fib (4 * k + 2))
    (β : Matrix (MonomialIdx 3 p) (Fin 3) ℝ) :
    estimatedPropagator β ≠ fun u₀ ↦ rk4 (lorenz63Field a b c) u₀ h k := by
  intro heq
  refine not_exists_mvPolynomial_le_of_lt_fib ha hh b c hp
    ⟨coeffMatrixToMvPoly β, coeffMatrixToMvPoly_mem_restrictTotalDegree β, fun u₀ ↦ ?_⟩
  ext i
  change MvPolynomial.eval u₀.ofLp (coeffMatrixToMvPoly β i) = rk4 (lorenz63Field a b c) u₀ h k i
  rw [eval_coeffMatrixToMvPoly, heq]

/-- For any subsampling factor `k ≥ 2`, nonzero solver step `h ≠ 0`, polynomial degree `p ≤ 16`, and
training sample `y`, the OLS polynomial propagator `estimatedPropagator (olsCoefficients p y)`
cannot equal the `k`-step $\mathsf{RK4}$ `standardLorenz63Field` propagator everywhere on
$\mathbb{R}^3$ (since $F_{4k+2} \ge F_{10} = 55 > 16$). -/
theorem estimatedPropagator_olsCoefficients_ne_rk4_standardLorenz63 {m k p : ℕ}
    {h : ℝ} (hh : h ≠ 0) (hk : 2 ≤ k) (hp : p ≤ 16)
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) :
    estimatedPropagator (olsCoefficients p y) ≠
      fun u₀ ↦ rk4 standardLorenz63Field u₀ h k := by
  rw [standardLorenz63Field_def]
  have hf10 : 55 ≤ Nat.fib (4 * k + 2) := by
    have hmono : Nat.fib 10 ≤ Nat.fib (4 * k + 2) := Nat.fib_mono (by omega)
    have h55 : Nat.fib 10 = 55 := by decide
    omega
  exact estimatedPropagator_ne_rk4_lorenz63_of_lt_fib (by norm_num) hh 28 (8 / 3) (by omega)
    (olsCoefficients p y)

/-! ### Non-Degenerate ODE Solution Inhabiting `HasTrajectoryVariance` -/

/-- Genuine non-constant autonomous Lipschitz ODE witness in dimension `d = 3`: there exist a
globally `1`-Lipschitz vector field `f` on `EuclideanSpace ℝ (Fin 3)` and a non-constant global
solution `u` (`IsOdeSolution f u`) possessing exact asymptotic trajectory mean `0` and strictly
positive asymptotic trajectory variance `v = 1` ($\sigma = 1 > 0$). -/
theorem exists_nonconstant_odeSolution_hasTrajectoryVariance :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (u : ℝ → EuclideanSpace ℝ (Fin 3)),
      LipschitzWith 1 f ∧
      IsOdeSolution f u ∧
      u 0 ≠ u Real.pi ∧
      HasTrajectoryVariance u 0 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun w ↦ (-w 1) • e₀ + (w 0) • e₁
  let u : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ (Real.cos t) • e₀ + (Real.sin t) • e₁
  have hlip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [f, e₀, e₁, Fin.sum_univ_three, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [sq_nonneg (x 2 - y 2)]
  have hode : IsOdeSolution f u := by
    rw [isOdeSolution_iff]
    intro t
    have hc : HasDerivAt (fun s : ℝ ↦ (Real.cos s) • e₀) ((-Real.sin t) • e₀) t :=
      (Real.hasDerivAt_cos t).smul_const e₀
    have hs : HasDerivAt (fun s : ℝ ↦ (Real.sin s) • e₁) ((Real.cos t) • e₁) t :=
      (Real.hasDerivAt_sin t).smul_const e₁
    have hfu : f (u t) = (-Real.sin t) • e₀ + (Real.cos t) • e₁ := by
      ext i; fin_cases i <;> simp [f, u, e₀, e₁]
    rw [hfu]
    exact hc.add hs
  have hne : u 0 ≠ u Real.pi := by
    intro heq
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) heq
    simp [u, e₀, e₁] at h0
    linarith
  have hnorm_sq : ∀ t : ℝ, ‖u t - 0‖ ^ 2 = 1 := fun t ↦ by
    rw [sub_zero, EuclideanSpace.real_norm_sq_eq]
    simp only [u, e₀, e₁, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hmean : HasTrajectoryMean u 0 := by
    rw [hasTrajectoryMean_iff]
    refine ⟨fun T _ ↦ hode.continuous.intervalIntegrable (-T) T, ?_⟩
    have hint : ∀ T : ℝ, ∫ t in (-T)..T, u t = (2 * Real.sin T) • e₀ := fun T ↦ by
      have hc_int : IntervalIntegrable (fun t ↦ (Real.cos t) • e₀) volume (-T) T :=
        (Real.continuous_cos.smul continuous_const).intervalIntegrable (-T) T
      have hs_int : IntervalIntegrable (fun t ↦ (Real.sin t) • e₁) volume (-T) T :=
        (Real.continuous_sin.smul continuous_const).intervalIntegrable (-T) T
      rw [show u = fun t ↦ (Real.cos t) • e₀ + (Real.sin t) • e₁ from rfl,
        intervalIntegral.integral_add hc_int hs_int,
        intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
      have hcos : ∫ t in (-T)..T, Real.cos t = 2 * Real.sin T := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.sin)
          (fun x _ ↦ Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable (-T) T),
          Real.sin_neg]
        ring
      have hsin : ∫ t in (-T)..T, Real.sin t = 0 := by
        have hderiv : ∀ x ∈ Set.uIcc (-T) T, HasDerivAt (-Real.cos) (Real.sin x) x :=
          fun x _ ↦ by simpa using (Real.hasDerivAt_cos x).neg
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Real.continuous_sin.intervalIntegrable (-T) T)]
        simp [Real.cos_neg]
      rw [hcos, hsin, zero_smul, add_zero]
    have hscalar : Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * (2 * Real.sin T)) atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hT]
      calc
        (2 * T)⁻¹ * (2 * |Real.sin T|) = |Real.sin T| / T := by field_simp [hT.ne']
        _ ≤ 1 / T := div_le_div_of_nonneg_right (Real.abs_sin_le_one T) hT.le
        _ = T⁻¹ := one_div T
    have hscalar' : Tendsto (fun T : ℝ ↦ ((2 * T)⁻¹ * (2 * Real.sin T)) • e₀) atTop (𝓝 0) := by
      simpa using hscalar.smul_const e₀
    refine hscalar'.congr fun T ↦ ?_
    rw [hint T, smul_smul]
  have hvar : HasTrajectoryVariance u 0 1 := by
    rw [hasTrajectoryVariance_iff]
    refine ⟨hmean, fun T _ ↦ ?_, ?_⟩
    · simp_rw [hnorm_sq]
      exact intervalIntegrable_const
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      simp_rw [hnorm_sq, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        sub_neg_eq_add, ← two_mul]
      exact (inv_mul_cancel₀ (mul_pos two_pos hT).ne').symm
  exact ⟨f, u, hlip, hode, hne, hvar⟩

end Papers.arxiv_2507_09652

end
