module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingye Li, Alex Bespalov, Jinglai Li,
   "Nemytskii neural operator: a nonlinear model reduction method for parametrized partial
   differential equations", arXiv:2511.07684v2, https://arxiv.org/abs/2511.07684. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Parametrized PDE Numerical Benchmarks: 1D Burgers' Equation and 3D Nonlinear Heat Conduction

This module formalizes the analytical structure of the two parametrized PDE benchmarks in
Section 4 (`sec:examples`, `chapter_Numerical.tex`) of Li, Bespalov, and Li
(`arXiv:2511.07684v2`):

1. **One-dimensional steady-state Burgers' equation** on `Ω = (-1, 1)` (`sec:burgers`,
   Eqs. `Ex1 eq` and `1d exact`):
   `u ∂_x u - ∂_x^2 u = s(x, μ)`, `u(-1) = u(1) = 0`,
   with exact manufactured solution `u_ex(x, μ) = (1 + μ₁ x) sin(-κ μ₂ x / 3) (x^2 - 1)`. We verify
   the homogeneous Dirichlet boundary conditions at `x = ±1`, compute the exact first and second
   spatial derivatives of `u_ex`, prove the exact PDE identity
   `u_ex ∂_x u_ex - ∂_x^2 u_ex = burgersExactSource`, and record the discrepancy at `x = 0`
   (with `μ₁ = μ₂ = 5, κ = 1`) relative to the printed display formula `burgersPrintedSource`
   (`chapter_Numerical.tex`, lines 17–27).
2. **Three-dimensional steady-state nonlinear heat conduction** on `Ω = (0, L)^3`
   (`lid nobc sec`, Eqs. `eq:example_gov`–`eq:source`):
   `∇ · (k(u) ∇u) + S(x; μ) = 0`, `u|_{∂Ω} = 0`,
   with temperature-dependent conductivity `k(u) = k₀ (1 + β u)` and sine-series volumetric heat
   source `S(x; μ)`. We prove homogeneous boundary vanishing of `S` on all six faces of `(0, L)^3`,
   reduction to linear Poisson diffusion when `β = 0`, and uniform ellipticity (`k(u) > 0`) when
   `k₀ > 0`, `β ≥ 0`, `|u| ≤ M`, and `β M < 1`.

## Main declarations

* `Papers.«arxiv-2511.07684».burgersExactSol`: exact manufactured solution `u_ex(x, μ₁, μ₂, κ)`
  of the 1D steady Burgers' equation (`1d exact`).
* `Papers.«arxiv-2511.07684».burgersExactSol_neg_one`, `burgersExactSol_one`: verification of
  `u_ex(-1) = u_ex(1) = 0`.
* `Papers.«arxiv-2511.07684».burgersExact_satisfies_pde`: exact identity
  `u_ex ∂_x u_ex - ∂_x^2 u_ex = burgersExactSource` for all `x, μ₁, μ₂, κ ∈ ℝ`.
* `Papers.«arxiv-2511.07684».burgersPrintedSource_discrepancy_at_zero`: discrepancy witness at
  `(x, μ₁, μ₂, κ) = (0, 5, 5, 1)` for the printed source expression in
  `chapter_Numerical.tex` (lines 17–27).
* `Papers.«arxiv-2511.07684».heatConductivity`, `heatVolumetricSource`: 3D nonlinear heat
  conduction constitutive law (`eq:k`) and volumetric source (`eq:source`).
* `Papers.«arxiv-2511.07684».heatVolumetricSource_eq_zero_of_face`: vanishing of `S(x; μ)` on
  each coordinate boundary face `x_k ∈ {0, L}`.
* `Papers.«arxiv-2511.07684».heatConductivity_pos_of_bound`: uniform positivity of `k(u)` under
  `|u| ≤ M` with `β M < 1`.

## Source correspondence

* `chapter_Numerical.tex`, Section 4.1 (`sec:burgers`), Eqs. `(4.1)`–`(4.2)` (lines 6–31).
* `chapter_Numerical.tex`, Section 4.2 (`lid nobc sec`), Eqs. `(4.3)`–`(4.6)` (lines 128–177).

## Formalization notes

* In `chapter_Numerical.tex`, lines 17–27, the printed source term `s(x, μ)` does not match the
  true Burgers' residual `u_ex ∂_x u_ex - ∂_x^2 u_ex` (for example, omitting the linear diffusion
  oscillatory terms and carrying `(6 x^2 - 2)(1 + μ₁ x)^2` instead of `(6 μ₁ x + 2)`); see
  `burgersPrintedSource_discrepancy_at_zero` and `Papers/arxiv-2511.07684/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2511_07684

open scoped BigOperators

section Burgers1D

/-- Exact manufactured solution `u_ex(x, μ) = (1 + μ₁ x) sin(-κ μ₂ x / 3) (x^2 - 1)` of the
1D steady Burgers' equation on `[-1, 1]` (`chapter_Numerical.tex`, Eq. `1d exact`). -/
noncomputable def burgersExactSol (x μ₁ μ₂ κ : ℝ) : ℝ :=
  (1 + μ₁ * x) * Real.sin (-κ * μ₂ * x / 3) * (x ^ 2 - 1)

theorem burgersExactSol_def (x μ₁ μ₂ κ : ℝ) :
    burgersExactSol x μ₁ μ₂ κ =
      (1 + μ₁ * x) * Real.sin (-κ * μ₂ * x / 3) * (x ^ 2 - 1) := by
  unfold burgersExactSol
  rfl

@[simp]
theorem burgersExactSol_neg_one (μ₁ μ₂ κ : ℝ) :
    burgersExactSol (-1) μ₁ μ₂ κ = 0 := by
  unfold burgersExactSol
  ring

@[simp]
theorem burgersExactSol_one (μ₁ μ₂ κ : ℝ) :
    burgersExactSol 1 μ₁ μ₂ κ = 0 := by
  unfold burgersExactSol
  ring

/-- Exact source term `s_ex(x, μ) = u_ex ∂_x u_ex - ∂_x^2 u_ex` corresponding to the manufactured
Burgers' solution `u_ex(x, μ) = (1 + μ₁ x) sin(-κ μ₂ x / 3) (x^2 - 1)`. -/
noncomputable def burgersExactSource (x μ₁ μ₂ κ : ℝ) : ℝ :=
  let α := κ * μ₂ / 3
  let P := (1 + μ₁ * x) * (x ^ 2 - 1)
  let P' := μ₁ * (x ^ 2 - 1) + 2 * x * (1 + μ₁ * x)
  let P'' := 6 * μ₁ * x + 2
  (1 / 2) * P * P' * (1 - Real.cos (2 * α * x)) +
    (α / 2) * P ^ 2 * Real.sin (2 * α * x) +
    (P'' - α ^ 2 * P) * Real.sin (α * x) +
    2 * α * P' * Real.cos (α * x)

/-- Printed source term formula displayed in `chapter_Numerical.tex`, lines 17–27. -/
noncomputable def burgersPrintedSource (x μ₁ μ₂ κ : ℝ) : ℝ :=
  (1 + μ₁ * x) ^ 2 * (6 * x ^ 2 - 2 - 2 * κ ^ 2 * μ₂ ^ 2 / 9 * (x ^ 2 - 1) ^ 2) *
    Real.cos (2 * κ * μ₂ * x / 3) +
  2 * κ * μ₂ / 3 * (1 + μ₁ * x) * (x ^ 2 - 1) *
    (μ₁ * (x ^ 2 - 1) + 2 * x * (1 + μ₁ * x)) * Real.sin (2 * κ * μ₂ * x / 3) -
  (6 * x ^ 2 - 2) * (1 + μ₁ * x) ^ 2

private lemma hasDerivAt_burgers_P (x μ₁ : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + μ₁ * t) * (t ^ 2 - 1))
      (μ₁ * (x ^ 2 - 1) + 2 * x * (1 + μ₁ * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + μ₁ * t) μ₁ x := by
    simpa using ((hasDerivAt_id x).const_mul μ₁).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const (1 : ℝ))
  have hm := h1.fun_mul h2
  convert hm using 1
  ring

private lemma hasDerivAt_burgers_P' (x μ₁ : ℝ) :
    HasDerivAt (fun t : ℝ => μ₁ * (t ^ 2 - 1) + 2 * t * (1 + μ₁ * t))
      (6 * μ₁ * x + 2) x := by
  have h2sq : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const (1 : ℝ))
  have h1 : HasDerivAt (fun t : ℝ => μ₁ * (t ^ 2 - 1)) (μ₁ * (2 * x)) x :=
    h2sq.const_mul μ₁
  have h2a : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2b : HasDerivAt (fun t : ℝ => 1 + μ₁ * t) μ₁ x := by
    simpa using ((hasDerivAt_id x).const_mul μ₁).const_add (1 : ℝ)
  have hm := h1.fun_add (h2a.fun_mul h2b)
  convert hm using 1
  ring

private lemma hasDerivAt_neg_sin_mul (x α : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (-α * t)) (-α * Real.cos (α * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => -α * t) (-α) x := by
    simpa using (hasDerivAt_id x).const_mul (-α)
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (-α * t)) (Real.cos (-α * x) * -α) x :=
    (Real.hasDerivAt_sin (-α * x)).comp x h1
  convert h2 using 1
  have hcos : Real.cos (-α * x) = Real.cos (α * x) := by
    rw [neg_mul, Real.cos_neg]
  rw [hcos]
  ring

private lemma hasDerivAt_cos_mul (x α : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (α * t)) (-α * Real.sin (α * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => α * t) α x := by
    simpa using (hasDerivAt_id x).const_mul α
  have h2 : HasDerivAt (fun t : ℝ => Real.cos (α * t)) (-Real.sin (α * x) * α) x :=
    (Real.hasDerivAt_cos (α * x)).comp x h1
  convert h2 using 1
  ring

private lemma deriv_burgersExactSol_eq (x μ₁ μ₂ κ : ℝ) :
    deriv (fun t => burgersExactSol t μ₁ μ₂ κ) x =
      (μ₁ * (x ^ 2 - 1) + 2 * x * (1 + μ₁ * x)) * Real.sin (-(κ * μ₂ / 3) * x) -
        (κ * μ₂ / 3) * ((1 + μ₁ * x) * (x ^ 2 - 1)) * Real.cos ((κ * μ₂ / 3) * x) := by
  set α := κ * μ₂ / 3
  have heq : (fun t => burgersExactSol t μ₁ μ₂ κ) =
      fun t => ((1 + μ₁ * t) * (t ^ 2 - 1)) * Real.sin (-α * t) := by
    ext t
    rw [burgersExactSol_def]
    have harg : -κ * μ₂ * t / 3 = -α * t := by
      dsimp [α]
      ring
    rw [harg]
    ring
  rw [heq]
  have hd := (hasDerivAt_burgers_P x μ₁).fun_mul (hasDerivAt_neg_sin_mul x α)
  rw [hd.deriv]
  ring

private lemma deriv2_burgersExactSol_eq (x μ₁ μ₂ κ : ℝ) :
    deriv (fun t => deriv (fun s => burgersExactSol s μ₁ μ₂ κ) t) x =
      ((6 * μ₁ * x + 2) - (κ * μ₂ / 3) ^ 2 * ((1 + μ₁ * x) * (x ^ 2 - 1))) *
          Real.sin (-(κ * μ₂ / 3) * x) -
        2 * (κ * μ₂ / 3) * (μ₁ * (x ^ 2 - 1) + 2 * x * (1 + μ₁ * x)) *
          Real.cos ((κ * μ₂ / 3) * x) := by
  set α := κ * μ₂ / 3
  have heq : (fun t => deriv (fun s => burgersExactSol s μ₁ μ₂ κ) t) =
      fun t => (μ₁ * (t ^ 2 - 1) + 2 * t * (1 + μ₁ * t)) * Real.sin (-α * t) -
        α * ((1 + μ₁ * t) * (t ^ 2 - 1)) * Real.cos (α * t) := by
    ext t
    exact deriv_burgersExactSol_eq t μ₁ μ₂ κ
  rw [heq]
  have hd1 := (hasDerivAt_burgers_P' x μ₁).fun_mul (hasDerivAt_neg_sin_mul x α)
  have hd2 := ((hasDerivAt_burgers_P x μ₁).const_mul α).fun_mul (hasDerivAt_cos_mul x α)
  have hsub : HasDerivAt
      (fun t => (μ₁ * (t ^ 2 - 1) + 2 * t * (1 + μ₁ * t)) * Real.sin (-α * t) -
        α * ((1 + μ₁ * t) * (t ^ 2 - 1)) * Real.cos (α * t)) _ x :=
    hd1.fun_sub hd2
  rw [hsub.deriv]
  have hsin : Real.sin (-α * x) = -Real.sin (α * x) := by
    rw [neg_mul, Real.sin_neg]
  rw [hsin]
  ring

/-- The manufactured profile `u_ex(x, μ)` satisfies the 1D steady-state Burgers' PDE
`u_ex ∂_x u_ex - ∂_x^2 u_ex = burgersExactSource(x, μ)` identically for all `x, μ₁, μ₂, κ ∈ ℝ`. -/
theorem burgersExact_satisfies_pde (x μ₁ μ₂ κ : ℝ) :
    burgersExactSol x μ₁ μ₂ κ * deriv (fun t => burgersExactSol t μ₁ μ₂ κ) x -
      deriv (fun t => deriv (fun s => burgersExactSol s μ₁ μ₂ κ) t) x =
    burgersExactSource x μ₁ μ₂ κ := by
  rw [burgersExactSol_def, deriv_burgersExactSol_eq, deriv2_burgersExactSol_eq]
  unfold burgersExactSource
  dsimp only
  set α := κ * μ₂ / 3
  have harg : -κ * μ₂ * x / 3 = -α * x := by
    dsimp [α]
    ring
  have hsin_neg : Real.sin (-α * x) = -Real.sin (α * x) := by
    rw [neg_mul, Real.sin_neg]
  have hcos_2 : Real.cos (2 * α * x) = 1 - 2 * Real.sin (α * x) ^ 2 := by
    have h2 : 2 * α * x = 2 * (α * x) := by ring
    rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (α * x)]
  have hsin_2 : Real.sin (2 * α * x) = 2 * Real.sin (α * x) * Real.cos (α * x) := by
    have h2 : 2 * α * x = 2 * (α * x) := by ring
    rw [h2, Real.sin_two_mul]
  rw [harg, hsin_neg, hcos_2, hsin_2]
  ring

/-- At the in-domain point `(x, μ₁, μ₂, κ) = (0, 5, 5, 1)` (`x = 0 ∈ (-1, 1)`,
`μ₁ = μ₂ = 5 ∈ [1, 10]`, `κ = 1`), the printed source formula in `chapter_Numerical.tex`
(lines 17–27) evaluates to `-50 / 9`, whereas the true Burgers' residual
`(u_ex ∂_x u_ex - ∂_x^2 u_ex)(0)` equals `-50 / 3`. -/
theorem burgersPrintedSource_discrepancy_at_zero :
    burgersPrintedSource 0 5 5 1 = -50 / 9 ∧
      burgersExactSol 0 5 5 1 *
          deriv (fun t => burgersExactSol t 5 5 1) 0 -
        deriv (fun t => deriv (fun s => burgersExactSol s 5 5 1) t) 0 = -50 / 3 ∧
      burgersPrintedSource 0 5 5 1 ≠
        burgersExactSol 0 5 5 1 *
            deriv (fun t => burgersExactSol t 5 5 1) 0 -
          deriv (fun t => deriv (fun s => burgersExactSol s 5 5 1) t) 0 := by
  have h1 : burgersPrintedSource 0 5 5 1 = -50 / 9 := by
    unfold burgersPrintedSource
    simp only [mul_zero, zero_div, Real.cos_zero, Real.sin_zero]
    norm_num
  have h2 : burgersExactSol 0 5 5 1 *
      deriv (fun t => burgersExactSol t 5 5 1) 0 -
      deriv (fun t => deriv (fun s => burgersExactSol s 5 5 1) t) 0 = -50 / 3 := by
    rw [burgersExact_satisfies_pde]
    unfold burgersExactSource
    dsimp only
    simp only [mul_zero, Real.cos_zero, Real.sin_zero]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end Burgers1D

section NonlinearHeat3D

/-- Temperature-dependent thermal conductivity `k(u) = k₀ (1 + β u)` (`chapter_Numerical.tex`,
Eq. `eq:k`). -/
def heatConductivity (k₀ β u : ℝ) : ℝ :=
  k₀ * (1 + β * u)

theorem heatConductivity_def (k₀ β u : ℝ) :
    heatConductivity k₀ β u = k₀ * (1 + β * u) := by
  unfold heatConductivity
  rfl

/-- At `β = 0`, the nonlinear conductivity reduces to the constant reference conductivity `k₀`
(linear Poisson regime, `chapter_Numerical.tex`, line 160). -/
@[simp]
theorem heatConductivity_zero_beta (k₀ u : ℝ) :
    heatConductivity k₀ 0 u = k₀ := by
  unfold heatConductivity
  ring

/-- Uniform ellipticity lower bound: when `k₀ > 0`, `β ≥ 0`, `|u| ≤ M`, and `β M < 1`, the
thermal conductivity satisfies `k(u) ≥ k₀ (1 - β M) > 0`. -/
theorem heatConductivity_pos_of_bound {k₀ β M u : ℝ} (hk₀ : 0 < k₀) (hβ : 0 ≤ β)
    (hu : |u| ≤ M) (hsmall : β * M < 1) :
    0 < k₀ * (1 - β * M) ∧ k₀ * (1 - β * M) ≤ heatConductivity k₀ β u := by
  have hu_ge : -M ≤ u := (abs_le.mp hu).1
  constructor
  · exact mul_pos hk₀ (sub_pos.mpr hsmall)
  · unfold heatConductivity
    have hmul : -(β * M) ≤ β * u := by
      have := mul_le_mul_of_nonneg_left hu_ge hβ
      linarith
    have h1 : 1 - β * M ≤ 1 + β * u := by linarith
    exact mul_le_mul_of_nonneg_left h1 hk₀.le

/-- Volumetric heat source
`S(x; μ) = ∑_{i=1}^{N_S} μ_i sin(i π x₁ / L) sin(i π x₂ / L) sin(i π x₃ / L)`
on `Ω = (0, L)^3` (`chapter_Numerical.tex`, Eq. `eq:source`). -/
noncomputable def heatVolumetricSource {N_S : ℕ} (L : ℝ) (μ : Fin N_S → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin N_S,
    μ i *
      Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * x 0 / L) *
      Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * x 1 / L) *
      Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * x 2 / L)

theorem heatVolumetricSource_def {N_S : ℕ} (L : ℝ) (μ : Fin N_S → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    heatVolumetricSource L μ x =
      ∑ i : Fin N_S,
        μ i *
          Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * x 0 / L) *
          Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * x 1 / L) *
          Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * x 2 / L) := by
  unfold heatVolumetricSource
  rfl

/-- Each Fourier sine mode vanishes at `0` and `L` (`L ≠ 0`), so `S(x; μ) = 0` on all six
coordinate faces of `(0, L)^3`. -/
theorem heatVolumetricSource_eq_zero_of_face {N_S : ℕ} {L : ℝ} (hL : L ≠ 0)
    (μ : Fin N_S → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hface : x 0 = 0 ∨ x 0 = L ∨ x 1 = 0 ∨ x 1 = L ∨ x 2 = 0 ∨ x 2 = L) :
    heatVolumetricSource L μ x = 0 := by
  unfold heatVolumetricSource
  refine Finset.sum_eq_zero fun i _ => ?_
  have hsin_zero : ∀ k : ℕ, Real.sin ((k : ℝ) * Real.pi * 0 / L) = 0 := by
    intro k
    simp
  have hsin_L : ∀ k : ℕ, Real.sin ((k : ℝ) * Real.pi * L / L) = 0 := by
    intro k
    have harg : (k : ℝ) * Real.pi * L / L = (k : ℝ) * Real.pi := by
      field_simp [hL]
    rw [harg]
    exact Real.sin_nat_mul_pi k
  rcases hface with hx0 | hx0 | hx1 | hx1 | hx2 | hx2
  · rw [hx0, hsin_zero]
    ring
  · rw [hx0, hsin_L]
    ring
  · rw [hx1, hsin_zero]
    ring
  · rw [hx1, hsin_L]
    ring
  · rw [hx2, hsin_zero]
    ring
  · rw [hx2, hsin_L]
    ring

/-- Strong-form differential operator `∇ · (k(u) ∇u) + S(x; μ)` for the 3D steady-state
nonlinear heat conduction problem (`chapter_Numerical.tex`, Eq. `eq:example_gov`). -/
noncomputable def heatDivergenceResidual {N_S : ℕ} (k₀ β L : ℝ) (μ : Fin N_S → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ j : Fin 3,
    fderiv ℝ (fun y => heatConductivity k₀ β (u y) *
      fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1)) +
    heatVolumetricSource L μ x

/-- When `β = 0`, the nonlinear conductivity `k(u) = k₀` is constant and the governing operator
reduces to the linear Poisson operator `k₀ Δu + S(x; μ)` (`chapter_Numerical.tex`, line 160). -/
theorem heatLinearPoisson_eq {N_S : ℕ} (k₀ L : ℝ) (μ : Fin N_S → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    heatDivergenceResidual k₀ 0 L μ u x =
      (∑ j : Fin 3,
        fderiv ℝ (fun y => k₀ * fderiv ℝ u y (EuclideanSpace.single j 1))
          x (EuclideanSpace.single j 1)) +
        heatVolumetricSource L μ x := by
  unfold heatDivergenceResidual
  simp only [heatConductivity_zero_beta]

/-- Joint non-vacuity witness for the 3D nonlinear heat conduction benchmark
(`chapter_Numerical.tex`, Section 4.2, lines 176–177) with `k₀ = 1`, `β = 2`, `L = 2`, `N_S = 12`,
temperature bound `M = 1 / 4`, and boundary vanishing on `(0, 2)^3`. -/
theorem heatBenchmark_nonvacuous (μ : Fin 12 → ℝ) :
    (0 < (1 : ℝ) * (1 - 2 * (1 / 4 : ℝ)) ∧
      (1 : ℝ) * (1 - 2 * (1 / 4 : ℝ)) ≤ heatConductivity 1 2 (1 / 8)) ∧
    heatVolumetricSource 2 μ (WithLp.toLp 2 ![2, 1, 1]) = 0 := by
  refine ⟨heatConductivity_pos_of_bound (k₀ := 1) (β := 2) (M := 1 / 4) (u := 1 / 8)
    zero_lt_one (by norm_num) (by norm_num) (by norm_num), ?_⟩
  exact heatVolumetricSource_eq_zero_of_face (L := 2) (by norm_num) μ _
    (Or.inr (Or.inl rfl))

end NonlinearHeat3D

end Papers.arxiv_2511_07684
