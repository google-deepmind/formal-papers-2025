module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Chok, Domenic Petzinna, "Constrained
   Dikin-Langevin diffusion for polyhedra", arXiv:2510.04582 (v3),
   https://arxiv.org/abs/2510.04582v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow
public import Papers.arxiv_2510_04582.DikinLangevinSDE

import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.Process.TimeIntegral

/-!
# Explicit Dikin–Langevin Strong Solutions and Non-Vacuity on Axis-Aligned Box Polyhedra

This module computes the closed-form diagonal Dikin geometry of the `d`-dimensional axis-aligned
box polyhedron `boxPolyhedron b` (`U = ∏_{i=1}^d [-b_i, b_i] ⊂ ℝ^d`, `b_i > 0`), constructs the
one-dimensional Lamperti coordinate diffeomorphism mapping `ℝ` onto `(-b_i, b_i)`, builds an
explicit global strong solution `boxDikinLangevinProcess b f_coord x₀` of the overdamped
Dikin–Langevin stochastic differential equation for any separable `C²` objective potential
`f(x) = ∑_{i=1}^d f_i(x_i)` and any interior initial state `x₀ ∈ U°`, and instantiates the main
boundary inaccessibility theorem on the concrete `d`-dimensional box benchmarks (including the
10-dimensional anisotropic Gaussian target and the 10-dimensional nonconvex multimodal objective)
from *Constrained Dikin–Langevin diffusion for polyhedra* (`arXiv:2510.04582v3`) in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2510_04582.boxHessian1D`,
  `Papers.arxiv_2510_04582.boxCov1D`,
  `Papers.arxiv_2510_04582.boxSqrt1D`,
  `Papers.arxiv_2510_04582.boxSigma1D`,
  `Papers.arxiv_2510_04582.boxDiv1D`, and
  `Papers.arxiv_2510_04582.boxSigmaDeriv1D`: one-dimensional box barrier Hessian, Dikin
  covariance, square-root factor, diffusion volatility, covariance derivative, and volatility
  derivative.
* `Papers.arxiv_2510_04582.boxPolyhedron_barrierHessian`,
  `Papers.arxiv_2510_04582.boxPolyhedron_dikinCovariance`,
  `Papers.arxiv_2510_04582.boxPolyhedron_dikinSqrt`,
  `Papers.arxiv_2510_04582.boxPolyhedron_dikinLangevinDiffusion`,
  `Papers.arxiv_2510_04582.boxPolyhedron_dikinDivergence_apply`, and
  `Papers.arxiv_2510_04582.boxPolyhedron_dikinLangevinDrift_separable_apply`: closed-form
  diagonal matrix and vector evaluations of the Dikin–Langevin coefficients on `boxPolyhedron b`.
* `Papers.arxiv_2510_04582.unitLamperti`,
  `Papers.arxiv_2510_04582.unitLampertiInv`,
  `Papers.arxiv_2510_04582.boxLamperti`, and
  `Papers.arxiv_2510_04582.boxLampertiInv`: the 1D Lamperti coordinate diffeomorphism
  `(-b, b) ≃ ℝ` and its `C²` inverse `ψ_b : ℝ → (-b, b)` with `ψ_b' = σ_b ∘ ψ_b` and
  `ψ_b'' = C_b' ∘ ψ_b`.
* `Papers.arxiv_2510_04582.boxTransformedDrift1D`,
  `Papers.arxiv_2510_04582.isMultiLocalItoProcess_pathwiseFlow_multiWienerCoord`,
  `Papers.arxiv_2510_04582.boxDikinLangevinProcess`, and
  `Papers.arxiv_2510_04582.isDikinLangevinSolution_boxDikinLangevinProcess`: globally Lipschitz
  Lamperti-transformed drift, Brownian-driven `pathwiseFlow` Itô process theorem, and explicit
  coordinatewise strong solution of `(boxPolyhedron b).IsDikinLangevinSolution`.
* `Papers.arxiv_2510_04582.exists_isDikinLangevinSolution_boxPolyhedron`,
  `Papers.arxiv_2510_04582.exists_isDikinLangevinSolution_anisotropicGaussian10D`, and
  `Papers.arxiv_2510_04582.exists_isDikinLangevinSolution_multimodal10D`: joint non-vacuity and
  probability-one strict interior invariance theorems for general `d`-dimensional boxes and the
  10-dimensional numerical benchmarks.

## Source correspondence

* Section 3.1, Equation `\label{eq:dikin_langevin_sde}` and Theorem 1
  `\label{theorem:invariant_subspace}` (lines 165–193):
  `boxDikinLangevinProcess`, `isDikinLangevinSolution_boxDikinLangevinProcess`,
  `exists_isDikinLangevinSolution_boxPolyhedron`.
* Section 4.2, Metropolis-Adjusted Samplers on the 10D anisotropic box (lines 493–505):
  `boxPolyhedron_barrierHessian`, `boxPolyhedron_dikinCovariance`,
  `boxPolyhedron_dikinLangevinDiffusion`, `boxPolyhedron_dikinDivergence_apply`,
  `anisotropicGaussianCoord10D`, `anisotropicGaussianPotential10D`,
  `exists_isDikinLangevinSolution_anisotropicGaussian10D`.
* Section 4.3, Nonconvex Optimization on `[-1, 1]^{10}`, Equation
  `\label{eq:nonconvex_optimization_problem}` (lines 546–570):
  `multimodalCoord1D`, `multimodalPotential10D`,
  `exists_isDikinLangevinSolution_multimodal10D`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped RealInnerProductSpace MatrixOrder Gradient NNReal ENNReal

namespace Papers.arxiv_2510_04582

/-! ### Section 1: Closed-Form Diagonal Dikin Geometry of the `d`-Dimensional Box Polyhedron -/

/-- One-dimensional box logarithmic barrier Hessian entry
`H_b(u) = (b - u)⁻² + (b + u)⁻²` on `(-b, b)`. -/
noncomputable def boxHessian1D (b u : ℝ) : ℝ := 1 / (b - u) ^ 2 + 1 / (b + u) ^ 2

/-- Definitional unfolding of `boxHessian1D`. -/
theorem boxHessian1D_def (b : ℝ) :
    boxHessian1D b = fun u ↦ 1 / (b - u) ^ 2 + 1 / (b + u) ^ 2 := rfl

/-- Pointwise evaluation of `boxHessian1D`. -/
@[simp, grind =]
theorem boxHessian1D_apply (b u : ℝ) :
    boxHessian1D b u = 1 / (b - u) ^ 2 + 1 / (b + u) ^ 2 := rfl

/-- Rational-function form `boxHessian1D b u = 2 (b² + u²) / (b² - u²)²` inside `(-b, b)`. -/
theorem boxHessian1D_eq {b u : ℝ} (hlo : -b < u) (hhi : u < b) :
    boxHessian1D b u = 2 * (b ^ 2 + u ^ 2) / (b ^ 2 - u ^ 2) ^ 2 := by
  have h1 : b - u ≠ 0 := by linarith
  have h2 : b + u ≠ 0 := by linarith
  have h3 : b ^ 2 - u ^ 2 = (b - u) * (b + u) := by ring
  rw [boxHessian1D_apply, h3]; field_simp [h1, h2]; ring

/-- Inside `(-b, b)`, the 1D box barrier Hessian `boxHessian1D b u` is strictly positive. -/
theorem boxHessian1D_pos {b u : ℝ} (hlo : -b < u) (hhi : u < b) : 0 < boxHessian1D b u := by
  have h1 : 0 < b - u := by linarith
  have h2 : 0 < b + u := by linarith
  rw [boxHessian1D_apply]; positivity

/-- One-dimensional box Dikin covariance entry
`C_b(u) = H_b(u)⁻¹ = (b² - u²)² / (2 (b² + u²))`. -/
noncomputable def boxCov1D (b u : ℝ) : ℝ := (b ^ 2 - u ^ 2) ^ 2 / (2 * (b ^ 2 + u ^ 2))

/-- Definitional unfolding of `boxCov1D`. -/
theorem boxCov1D_def (b : ℝ) :
    boxCov1D b = fun u ↦ (b ^ 2 - u ^ 2) ^ 2 / (2 * (b ^ 2 + u ^ 2)) := rfl

/-- Pointwise evaluation of `boxCov1D`. -/
@[simp, grind =]
theorem boxCov1D_apply (b u : ℝ) :
    boxCov1D b u = (b ^ 2 - u ^ 2) ^ 2 / (2 * (b ^ 2 + u ^ 2)) := rfl

/-- Inside `(-b, b)`, `boxCov1D b u` is strictly positive. -/
theorem boxCov1D_pos {b u : ℝ} (hlo : -b < u) (hhi : u < b) : 0 < boxCov1D b u := by
  have hb : 0 < b := by linarith
  have hdiff : 0 < b ^ 2 - u ^ 2 := by
    rw [show b ^ 2 - u ^ 2 = (b - u) * (b + u) by ring]
    exact mul_pos (by linarith) (by linarith)
  rw [boxCov1D_apply]; positivity

/-- Inside `(-b, b)`, `boxHessian1D b u * boxCov1D b u = 1`. -/
theorem boxHessian1D_mul_boxCov1D {b u : ℝ} (hlo : -b < u) (hhi : u < b) :
    boxHessian1D b u * boxCov1D b u = 1 := by
  have hb : 0 < b := by linarith
  have hdiff : b ^ 2 - u ^ 2 ≠ 0 := by
    rw [show b ^ 2 - u ^ 2 = (b - u) * (b + u) by ring]
    exact mul_ne_zero (by linarith) (by linarith)
  have hsum : b ^ 2 + u ^ 2 ≠ 0 := by positivity
  rw [boxHessian1D_eq hlo hhi, boxCov1D_apply]; field_simp [hdiff, hsum]

/-- One-dimensional box Dikin square-root entry
`C_b(u)^{1/2} = (b² - u²) / √(2 (b² + u²))`. -/
noncomputable def boxSqrt1D (b u : ℝ) : ℝ :=
  (b ^ 2 - u ^ 2) / Real.sqrt (2 * (b ^ 2 + u ^ 2))

/-- Definitional unfolding of `boxSqrt1D`. -/
theorem boxSqrt1D_def (b : ℝ) :
    boxSqrt1D b = fun u ↦ (b ^ 2 - u ^ 2) / Real.sqrt (2 * (b ^ 2 + u ^ 2)) := rfl

/-- Pointwise evaluation of `boxSqrt1D`. -/
@[simp, grind =]
theorem boxSqrt1D_apply (b u : ℝ) :
    boxSqrt1D b u = (b ^ 2 - u ^ 2) / Real.sqrt (2 * (b ^ 2 + u ^ 2)) := rfl

/-- Inside `[-b, b]`, `boxSqrt1D b u` is nonnegative. -/
theorem boxSqrt1D_nonneg {b u : ℝ} (hlo : -b ≤ u) (hhi : u ≤ b) : 0 ≤ boxSqrt1D b u := by
  have hdiff : 0 ≤ b ^ 2 - u ^ 2 := by
    rw [show b ^ 2 - u ^ 2 = (b - u) * (b + u) by ring]
    exact mul_nonneg (by linarith) (by linarith)
  rw [boxSqrt1D_apply]; exact div_nonneg hdiff (Real.sqrt_nonneg _)

/-- Squaring `boxSqrt1D b u` recovers `boxCov1D b u` for all `b, u ∈ ℝ`. -/
theorem boxSqrt1D_mul_self (b u : ℝ) : boxSqrt1D b u * boxSqrt1D b u = boxCov1D b u := by
  have hnn : 0 ≤ 2 * (b ^ 2 + u ^ 2) := by positivity
  rw [boxSqrt1D_apply, boxCov1D_apply, div_mul_div_comm, Real.mul_self_sqrt hnn]; ring

/-- One-dimensional box Dikin–Langevin diffusion volatility
`σ_b(u) = √2 C_b(u)^{1/2} = (b² - u²) / √(b² + u²)`. -/
noncomputable def boxSigma1D (b u : ℝ) : ℝ := (b ^ 2 - u ^ 2) / Real.sqrt (b ^ 2 + u ^ 2)

/-- Definitional unfolding of `boxSigma1D`. -/
theorem boxSigma1D_def (b : ℝ) :
    boxSigma1D b = fun u ↦ (b ^ 2 - u ^ 2) / Real.sqrt (b ^ 2 + u ^ 2) := rfl

/-- Pointwise evaluation of `boxSigma1D`. -/
@[simp, grind =]
theorem boxSigma1D_apply (b u : ℝ) :
    boxSigma1D b u = (b ^ 2 - u ^ 2) / Real.sqrt (b ^ 2 + u ^ 2) := rfl

/-- Multiplying `boxSqrt1D b u` by `√2` yields `boxSigma1D b u`. -/
theorem sqrt_two_mul_boxSqrt1D (b u : ℝ) :
    Real.sqrt 2 * boxSqrt1D b u = boxSigma1D b u := by
  rw [boxSqrt1D_apply, boxSigma1D_apply, Real.sqrt_mul zero_le_two, mul_div_assoc',
    mul_div_mul_left _ _ (Real.sqrt_pos.mpr zero_lt_two).ne']

/-- Squaring `boxSigma1D b u` yields `2 * boxCov1D b u`. -/
theorem boxSigma1D_sq (b u : ℝ) : (boxSigma1D b u) ^ 2 = 2 * boxCov1D b u := by
  have hnn : 0 ≤ b ^ 2 + u ^ 2 := by positivity
  rw [boxSigma1D_apply, boxCov1D_apply, div_pow, Real.sq_sqrt hnn, mul_div_assoc',
    mul_div_mul_left _ _ two_ne_zero]

/-- One-dimensional box Dikin divergence (derivative of `boxCov1D b`):
`C_b'(u) = -u (b² - u²) (3 b² + u²) / (b² + u²)²`. -/
noncomputable def boxDiv1D (b u : ℝ) : ℝ :=
  -u * (b ^ 2 - u ^ 2) * (3 * b ^ 2 + u ^ 2) / (b ^ 2 + u ^ 2) ^ 2

/-- Definitional unfolding of `boxDiv1D`. -/
theorem boxDiv1D_def (b : ℝ) :
    boxDiv1D b = fun u ↦ -u * (b ^ 2 - u ^ 2) * (3 * b ^ 2 + u ^ 2) / (b ^ 2 + u ^ 2) ^ 2 := rfl

/-- Pointwise evaluation of `boxDiv1D`. -/
@[simp, grind =]
theorem boxDiv1D_apply (b u : ℝ) :
    boxDiv1D b u = -u * (b ^ 2 - u ^ 2) * (3 * b ^ 2 + u ^ 2) / (b ^ 2 + u ^ 2) ^ 2 := rfl

/-- For `b ≠ 0`, `boxCov1D b` has derivative `boxDiv1D b u` at every `u ∈ ℝ`. -/
theorem hasDerivAt_boxCov1D {b : ℝ} (hb : b ≠ 0) (u : ℝ) :
    HasDerivAt (boxCov1D b) (boxDiv1D b u) u := by
  have hsum_pos : 0 < b ^ 2 + u ^ 2 := by positivity
  have hnum1 : HasDerivAt (fun s : ℝ ↦ b ^ 2 - s ^ 2) (-2 * u) u := by
    simpa [show -(2 * u ^ (2 - 1) * 1) = -2 * u by ring] using
      (hasDerivAt_pow 2 u).const_sub (b ^ 2)
  have hnum : HasDerivAt (fun s : ℝ ↦ (b ^ 2 - s ^ 2) ^ 2)
      ((2 : ℕ) * (b ^ 2 - u ^ 2) ^ (2 - 1) * (-2 * u)) u := hnum1.pow 2
  have hden : HasDerivAt (fun s : ℝ ↦ 2 * (b ^ 2 + s ^ 2)) (4 * u) u := by
    have h1 : HasDerivAt (fun s : ℝ ↦ b ^ 2 + s ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add (b ^ 2)
    simpa [show 2 * (2 * u) = 4 * u by ring] using h1.const_mul 2
  refine (hnum.div hden (by positivity)).congr_deriv ?_
  rw [boxDiv1D_apply]; push_cast; field_simp [hsum_pos.ne']; ring

/-- Derivative of `boxCov1D b` for `b ≠ 0`. -/
theorem deriv_boxCov1D {b : ℝ} (hb : b ≠ 0) (u : ℝ) : deriv (boxCov1D b) u = boxDiv1D b u :=
  (hasDerivAt_boxCov1D hb u).deriv

/-- Derivative of the 1D box diffusion volatility `boxSigma1D b`:
`σ_b'(u) = -u (3 b² + u²) / ((b² + u²) √(b² + u²))`. -/
noncomputable def boxSigmaDeriv1D (b u : ℝ) : ℝ :=
  -u * (3 * b ^ 2 + u ^ 2) / ((b ^ 2 + u ^ 2) * Real.sqrt (b ^ 2 + u ^ 2))

/-- Definitional unfolding of `boxSigmaDeriv1D`. -/
theorem boxSigmaDeriv1D_def (b : ℝ) :
    boxSigmaDeriv1D b =
      fun u ↦ -u * (3 * b ^ 2 + u ^ 2) / ((b ^ 2 + u ^ 2) * Real.sqrt (b ^ 2 + u ^ 2)) := rfl

/-- Pointwise evaluation of `boxSigmaDeriv1D`. -/
@[simp, grind =]
theorem boxSigmaDeriv1D_apply (b u : ℝ) :
    boxSigmaDeriv1D b u =
      -u * (3 * b ^ 2 + u ^ 2) / ((b ^ 2 + u ^ 2) * Real.sqrt (b ^ 2 + u ^ 2)) := rfl

/-- For `b ≠ 0`, `boxSigma1D b` has derivative `boxSigmaDeriv1D b u` at every `u ∈ ℝ`. -/
theorem hasDerivAt_boxSigma1D {b : ℝ} (hb : b ≠ 0) (u : ℝ) :
    HasDerivAt (boxSigma1D b) (boxSigmaDeriv1D b u) u := by
  have hsum_pos : 0 < b ^ 2 + u ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (b ^ 2 + u ^ 2) := Real.sqrt_pos.mpr hsum_pos
  have hnum : HasDerivAt (fun s : ℝ ↦ b ^ 2 - s ^ 2) (-2 * u) u := by
    simpa [show -(2 * u ^ (2 - 1) * 1) = -2 * u by ring] using
      (hasDerivAt_pow 2 u).const_sub (b ^ 2)
  have hden_inner : HasDerivAt (fun s : ℝ ↦ b ^ 2 + s ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add (b ^ 2)
  refine (hnum.div (hden_inner.sqrt hsum_pos.ne') hsqrt_pos.ne').congr_deriv ?_
  rw [boxSigmaDeriv1D_apply]
  have hsq : Real.sqrt (b ^ 2 + u ^ 2) ^ 2 = b ^ 2 + u ^ 2 := Real.sq_sqrt hsum_pos.le
  field_simp [hsum_pos.ne', hsqrt_pos.ne']; rw [hsq]; ring

/-- Product identity `boxSigma1D b u * boxSigmaDeriv1D b u = boxDiv1D b u`. -/
theorem boxSigma1D_mul_boxSigmaDeriv1D (b u : ℝ) :
    boxSigma1D b u * boxSigmaDeriv1D b u = boxDiv1D b u := by
  have hnn : 0 ≤ b ^ 2 + u ^ 2 := by positivity
  have hden : Real.sqrt (b ^ 2 + u ^ 2) * ((b ^ 2 + u ^ 2) * Real.sqrt (b ^ 2 + u ^ 2)) =
      (b ^ 2 + u ^ 2) ^ 2 := by
    calc Real.sqrt (b ^ 2 + u ^ 2) * ((b ^ 2 + u ^ 2) * Real.sqrt (b ^ 2 + u ^ 2))
        = (b ^ 2 + u ^ 2) * (Real.sqrt (b ^ 2 + u ^ 2) * Real.sqrt (b ^ 2 + u ^ 2)) := by ring
      _ = (b ^ 2 + u ^ 2) ^ 2 := by rw [Real.mul_self_sqrt hnn]; ring
  rw [boxSigma1D_apply, boxSigmaDeriv1D_apply, boxDiv1D_apply, div_mul_div_comm, hden]; ring

/-- Helper equivalence splitting the `2 * d` faces of `boxPolyhedron` into the upper (`< d`) and
lower (`≥ d`) coordinate faces. -/
private def boxFaceEquiv (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (2 * d) where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr i => ⟨d + i.val, by omega⟩
  invFun k :=
    if h : k.val < d then Sum.inl ⟨k.val, h⟩
    else Sum.inr ⟨k.val - d, by omega⟩
  left_inv
    | Sum.inl i => by dsimp; split_ifs with h <;> [rfl; omega]
    | Sum.inr i => by
      have h : ¬ (d + i.val < d) := by omega
      dsimp; split_ifs; congr 1; apply Fin.ext; dsimp; omega
  right_inv k := by
    dsimp; split_ifs with h
    · rfl
    · apply Fin.ext; dsimp; omega

/-- Sum decomposition over `Fin (2 * d)` into two sums over `Fin d`. -/
private theorem sum_fin_two_mul {d : ℕ} {α : Type*} [AddCommMonoid α] (g : Fin (2 * d) → α) :
    ∑ k : Fin (2 * d), g k =
      (∑ i : Fin d, g ⟨i.val, by omega⟩) + (∑ i : Fin d, g ⟨d + i.val, by omega⟩) := by
  rw [← (boxFaceEquiv d).sum_comp, Fintype.sum_sum_type]; rfl

/-- Coordinate projection of the `i`-th upper face `< d` of `boxPolyhedron b`. -/
private theorem boxCoord_inl {d : ℕ} (i : Fin d) :
    boxCoord (⟨i.val, by omega⟩ : Fin (2 * d)) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- Coordinate projection of the `i`-th lower face `d + i` of `boxPolyhedron b`. -/
private theorem boxCoord_inr {d : ℕ} (i : Fin d) :
    boxCoord (⟨d + i.val, by omega⟩ : Fin (2 * d)) = i :=
  Fin.ext ((Nat.add_mod_left d i.val).trans (Nat.mod_eq_of_lt i.isLt))

/-- Outward normal vector of the `i`-th upper face `< d` of `boxPolyhedron b`. -/
private theorem boxPolyhedron_a_inl {d : ℕ} (b : Fin d → ℝ) (i : Fin d) :
    (boxPolyhedron b).a ⟨i.val, by omega⟩ = EuclideanSpace.single i (1 : ℝ) := by
  have hlt : (⟨i.val, by omega⟩ : Fin (2 * d)).val < d := i.isLt
  rw [boxPolyhedron_def]; simp [hlt, boxCoord_inl]

/-- Outward normal vector of the `i`-th lower face `d + i` of `boxPolyhedron b`. -/
private theorem boxPolyhedron_a_inr {d : ℕ} (b : Fin d → ℝ) (i : Fin d) :
    (boxPolyhedron b).a ⟨d + i.val, by omega⟩ = -EuclideanSpace.single i (1 : ℝ) := by
  have hlt : ¬ (⟨d + i.val, by omega⟩ : Fin (2 * d)).val < d := by dsimp; omega
  rw [boxPolyhedron_def]; simp [hlt, boxCoord_inr]

/-- Face slack of the `i`-th upper face `< d` of `boxPolyhedron b`. -/
private theorem boxPolyhedron_slack_inl {d : ℕ} (b : Fin d → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (boxPolyhedron b).slack ⟨i.val, by omega⟩ x = b i - x i := by
  rw [boxPolyhedron_slack_apply]
  have hlt : (⟨i.val, by omega⟩ : Fin (2 * d)).val < d := i.isLt
  simp [hlt, boxCoord_inl]

/-- Face slack of the `i`-th lower face `d + i` of `boxPolyhedron b`. -/
private theorem boxPolyhedron_slack_inr {d : ℕ} (b : Fin d → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (boxPolyhedron b).slack ⟨d + i.val, by omega⟩ x = b i + x i := by
  rw [boxPolyhedron_slack_apply]
  have hlt : ¬ (⟨d + i.val, by omega⟩ : Fin (2 * d)).val < d := by dsimp; omega
  simp [hlt, boxCoord_inr]

/-- The barrier Hessian of `boxPolyhedron b` is diagonal with `p`-th diagonal entry
`boxHessian1D (b p) (x p)`. -/
theorem boxPolyhedron_barrierHessian {d : ℕ} (b : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (boxPolyhedron b).barrierHessian x =
      Matrix.diagonal (fun p ↦ boxHessian1D (b p) (x p)) := by
  ext p q
  have hs1 :
      (∑ i : Fin d,
        (((boxPolyhedron b).a ⟨i.val, by omega⟩).ofLp p *
          ((boxPolyhedron b).a ⟨i.val, by omega⟩).ofLp q) /
          ((boxPolyhedron b).slack ⟨i.val, by omega⟩ x) ^ 2) =
      ∑ i : Fin d,
        ((EuclideanSpace.single i (1 : ℝ)).ofLp p *
          (EuclideanSpace.single i (1 : ℝ)).ofLp q) / (b i - x i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [boxPolyhedron_a_inl, boxPolyhedron_slack_inl]
  have hs2 :
      (∑ i : Fin d,
        (((boxPolyhedron b).a ⟨d + i.val, by omega⟩).ofLp p *
          ((boxPolyhedron b).a ⟨d + i.val, by omega⟩).ofLp q) /
          ((boxPolyhedron b).slack ⟨d + i.val, by omega⟩ x) ^ 2) =
      ∑ i : Fin d,
        ((EuclideanSpace.single i (1 : ℝ)).ofLp p *
          (EuclideanSpace.single i (1 : ℝ)).ofLp q) / (b i + x i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [boxPolyhedron_a_inr, boxPolyhedron_slack_inr]
      simp only [WithLp.ofLp_neg, Pi.neg_apply, neg_mul_neg]
  rw [Polyhedron.barrierHessian_apply, sum_fin_two_mul, hs1, hs2]
  by_cases hpq : p = q
  · subst hpq
    rw [Matrix.diagonal_apply_eq, boxHessian1D_apply,
      Finset.sum_eq_single p (fun i _ hip ↦ by simp [hip])
        (fun hp ↦ absurd (Finset.mem_univ p) hp),
      Finset.sum_eq_single p (fun i _ hip ↦ by simp [hip])
        (fun hp ↦ absurd (Finset.mem_univ p) hp)]
    simp
  · rw [Matrix.diagonal_apply_ne _ hpq]
    have hzero : ∀ i : Fin d,
        (EuclideanSpace.single i (1 : ℝ)).ofLp p *
          (EuclideanSpace.single i (1 : ℝ)).ofLp q = 0 := fun i ↦ by
      by_cases hip : i = p
      · subst hip; simp [Ne.symm hpq]
      · simp [hip]
    simp_rw [hzero, zero_div, Finset.sum_const_zero, add_zero]

/-- On the strict interior `(boxPolyhedron b).strictInterior`, the Dikin covariance matrix
`(boxPolyhedron b).dikinCovariance x` is diagonal with `p`-th diagonal entry
`boxCov1D (b p) (x p)`. -/
theorem boxPolyhedron_dikinCovariance {d : ℕ} (b : Fin d → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (boxPolyhedron b).strictInterior) :
    (boxPolyhedron b).dikinCovariance x =
      Matrix.diagonal (fun p ↦ boxCov1D (b p) (x p)) := by
  rw [mem_boxPolyhedron_strictInterior_iff] at hx
  rw [Polyhedron.dikinCovariance_def, boxPolyhedron_barrierHessian]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext p; exact boxHessian1D_mul_boxCov1D (hx p).1 (hx p).2

/-- On the strict interior `(boxPolyhedron b).strictInterior`, the Dikin square-root matrix
`(boxPolyhedron b).dikinSqrt x` is diagonal with `p`-th diagonal entry
`boxSqrt1D (b p) (x p)`. -/
theorem boxPolyhedron_dikinSqrt {d : ℕ} (b : Fin d → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (boxPolyhedron b).strictInterior) :
    (boxPolyhedron b).dikinSqrt x =
      Matrix.diagonal (fun p ↦ boxSqrt1D (b p) (x p)) := by
  have hx' := (mem_boxPolyhedron_strictInterior_iff b x).mp hx
  have hD_psd : (Matrix.diagonal (fun p ↦ boxSqrt1D (b p) (x p))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun p ↦ boxSqrt1D_nonneg (hx' p).1.le (hx' p).2.le
  rw [Polyhedron.dikinSqrt_def,
    CFC.sqrt_eq_iff _ _ ((boxPolyhedron b).posSemidef_dikinCovariance x).nonneg hD_psd.nonneg,
    boxPolyhedron_dikinCovariance b hx, Matrix.diagonal_mul_diagonal]
  congr 1; ext p; exact boxSqrt1D_mul_self (b p) (x p)

/-- On the strict interior `(boxPolyhedron b).strictInterior`, the Dikin–Langevin diffusion matrix
`(boxPolyhedron b).dikinLangevinDiffusion x` is diagonal with `p`-th diagonal entry
`boxSigma1D (b p) (x p)`. -/
theorem boxPolyhedron_dikinLangevinDiffusion {d : ℕ} (b : Fin d → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (boxPolyhedron b).strictInterior) :
    (boxPolyhedron b).dikinLangevinDiffusion x =
      Matrix.diagonal (fun p ↦ boxSigma1D (b p) (x p)) := by
  rw [Polyhedron.dikinLangevinDiffusion_def, boxPolyhedron_dikinSqrt b hx]
  ext p q
  by_cases hpq : p = q
  · subst hpq
    change Real.sqrt 2 * Matrix.diagonal (fun p ↦ boxSqrt1D (b p) (x p)) p p =
      Matrix.diagonal (fun p ↦ boxSigma1D (b p) (x p)) p p
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, sqrt_two_mul_boxSqrt1D]
  · simp [Matrix.diagonal_apply_ne _ hpq]

/-- On the strict interior `(boxPolyhedron b).strictInterior`, the `p`-th component of the Dikin
divergence `(boxPolyhedron b).dikinDivergence x` equals `boxDiv1D (b p) (x p)`. -/
theorem boxPolyhedron_dikinDivergence_apply {d : ℕ} (b : Fin d → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (boxPolyhedron b).strictInterior) (p : Fin d) :
    (boxPolyhedron b).dikinDivergence x p = boxDiv1D (b p) (x p) := by
  have hx' := (mem_boxPolyhedron_strictInterior_iff b x).mp hx
  rw [Polyhedron.dikinDivergence_apply, boxPolyhedron_dikinCovariance b hx,
    Matrix.mulVec_diagonal, Finset.sum_apply, sum_fin_two_mul]
  simp_rw [Pi.smul_apply, smul_eq_mul, boxPolyhedron_a_inl, boxPolyhedron_a_inr,
    boxPolyhedron_slack_inl, boxPolyhedron_slack_inr]
  rw [Finset.sum_eq_single p (fun i _ hip ↦ by simp [hip])
      (fun hp ↦ absurd (Finset.mem_univ p) hp),
    Finset.sum_eq_single p (fun i _ hip ↦ by simp [hip])
      (fun hp ↦ absurd (Finset.mem_univ p) hp)]
  have hdot1 : dotProduct (EuclideanSpace.single p (1 : ℝ)).ofLp
      (Matrix.diagonal (fun q ↦ boxCov1D (b q) (x q)) *ᵥ
        (EuclideanSpace.single p (1 : ℝ)).ofLp) = boxCov1D (b p) (x p) := by
    simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
  have hdot2 : dotProduct (-EuclideanSpace.single p (1 : ℝ)).ofLp
      (Matrix.diagonal (fun q ↦ boxCov1D (b q) (x q)) *ᵥ
        (-EuclideanSpace.single p (1 : ℝ)).ofLp) = boxCov1D (b p) (x p) := by
    simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
  have hsingle : (EuclideanSpace.single p (1 : ℝ)).ofLp p = 1 := by simp
  have hnsingle : (-EuclideanSpace.single p (1 : ℝ)).ofLp p = -1 := by simp
  rw [hdot1, hdot2, hsingle, hnsingle]
  rcases hx' p with ⟨hlo, hhi⟩
  have hb : 0 < b p := by linarith
  have hsub : b p - x p ≠ 0 := by linarith
  have hadd : b p + x p ≠ 0 := by linarith
  have hsum : b p ^ 2 + x p ^ 2 ≠ 0 := by positivity
  have hdiff : b p ^ 2 - x p ^ 2 = (b p - x p) * (b p + x p) := by ring
  rw [boxCov1D_apply, boxDiv1D_apply, hdiff]; field_simp [hsub, hadd, hsum]; ring

/-- Coordinate evaluation of the gradient of a separable function
`f(x) = ∑ i : Fin d, f_coord i (x i)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem gradient_separable_apply {d : ℕ} (f_coord : Fin d → ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hf : ∀ i : Fin d, DifferentiableAt ℝ (f_coord i) (x i))
    (p : Fin d) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, f_coord i (y i)) x p =
      deriv (f_coord p) (x p) := by
  have hcoord : ∀ i : Fin d,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x := fun i ↦ by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) =
        ⇑(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) := by
      ext y; simp [EuclideanSpace.inner_single_left]
    rw [heq]; exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, f_coord i (y i))
      (∑ i : Fin d, deriv (f_coord i) (x i) • innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hf i).hasDerivAt.comp_hasFDerivAt x (hcoord i)
  have hlin :
      (∑ i : Fin d, deriv (f_coord i) (x i) • innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) =
      innerSL ℝ (∑ i : Fin d, deriv (f_coord i) (x i) • EuclideanSpace.single i (1 : ℝ)) := by
    ext v; simp
  rw [hlin] at hsum
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, f_coord i (y i)) x =
      ∑ i : Fin d, deriv (f_coord i) (x i) • EuclideanSpace.single i (1 : ℝ) :=
    (hasGradientAt_iff_hasFDerivAt.mpr hsum).gradient
  rw [hgrad]; simp [Pi.single_apply]

/-- On `(boxPolyhedron b).strictInterior`, the `p`-th component of the Dikin–Langevin drift for a
separable differentiable potential `f(x) = ∑ i, f_coord i (x i)` equals
`-boxCov1D (b p) (x p) * deriv (f_coord p) (x p) + boxDiv1D (b p) (x p)`. -/
theorem boxPolyhedron_dikinLangevinDrift_separable_apply {d : ℕ} (b : Fin d → ℝ)
    (f_coord : Fin d → ℝ → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (boxPolyhedron b).strictInterior)
    (hf : ∀ i : Fin d, DifferentiableAt ℝ (f_coord i) (x i)) (p : Fin d) :
    (boxPolyhedron b).dikinLangevinDrift (fun y ↦ ∑ i : Fin d, f_coord i (y i)) x p =
      -boxCov1D (b p) (x p) * deriv (f_coord p) (x p) + boxDiv1D (b p) (x p) := by
  rw [Polyhedron.dikinLangevinDrift_apply, boxPolyhedron_dikinCovariance b hx,
    Matrix.mulVec_diagonal, gradient_separable_apply f_coord hf p,
    boxPolyhedron_dikinDivergence_apply b hx p, neg_mul]

/-! ### Section 2: One-Dimensional Lamperti Coordinate Diffeomorphism -/

/-- The unit-interval Lamperti transform `Φ₁(u) = ∫₀ᵘ √(1 + s²) / (1 - s²) ds` mapping
`(-1, 1)` onto `ℝ`. -/
noncomputable def unitLamperti (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, Real.sqrt (1 + s ^ 2) / (1 - s ^ 2)

/-- Definitional unfolding of `unitLamperti`. -/
theorem unitLamperti_def :
    unitLamperti = fun u ↦ ∫ s in (0 : ℝ)..u, Real.sqrt (1 + s ^ 2) / (1 - s ^ 2) := rfl

/-- Pointwise evaluation of `unitLamperti`. -/
@[simp, grind =]
theorem unitLamperti_apply (u : ℝ) :
    unitLamperti u = ∫ s in (0 : ℝ)..u, Real.sqrt (1 + s ^ 2) / (1 - s ^ 2) := rfl

/-- At `u = 0`, `unitLamperti 0 = 0`. -/
theorem unitLamperti_zero : unitLamperti 0 = 0 := by simp [unitLamperti_apply]

/-- For `s ∈ (-1, 1)`, `0 < 1 - s²`. -/
private theorem one_sub_sq_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    0 < 1 - s ^ 2 := by
  rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
  exact mul_pos (by linarith [hs.2]) (by linarith [hs.1])

/-- Continuity of the unit Lamperti integrand `s ↦ √(1 + s²) / (1 - s²)` on `(-1, 1)`. -/
private theorem continuousOn_unitLampertiIntegrand :
    ContinuousOn (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2) / (1 - s ^ 2)) (Ioo (-1 : ℝ) 1) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hs ↦ (one_sub_sq_pos_of_mem_Ioo hs).ne'

/-- On `(-1, 1)`, `unitLamperti` has strict derivative `√(1 + u²) / (1 - u²)`. -/
theorem hasStrictDerivAt_unitLamperti {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasStrictDerivAt unitLamperti (Real.sqrt (1 + u ^ 2) / (1 - u ^ 2)) u := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsub : uIcc 0 u ⊆ Ioo (-1 : ℝ) 1 :=
    (convex_Ioo (-1 : ℝ) 1).ordConnected.uIcc_subset h0 hu
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2) / (1 - s ^ 2)) volume 0 u :=
    (continuousOn_unitLampertiIntegrand.mono hsub).intervalIntegrable
  have hcontAt : ContinuousAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2) / (1 - s ^ 2)) u :=
    continuousOn_unitLampertiIntegrand.continuousAt (isOpen_Ioo.mem_nhds hu)
  exact intervalIntegral.integral_hasStrictDerivAt_right hint
    (continuousOn_unitLampertiIntegrand.stronglyMeasurableAtFilter isOpen_Ioo u hu) hcontAt

/-- On `(-1, 1)`, `unitLamperti` has derivative `√(1 + u²) / (1 - u²)`. -/
theorem hasDerivAt_unitLamperti {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt unitLamperti (Real.sqrt (1 + u ^ 2) / (1 - u ^ 2)) u :=
  (hasStrictDerivAt_unitLamperti hu).hasDerivAt

/-- `unitLamperti` is continuous on `(-1, 1)`. -/
theorem continuousOn_unitLamperti : ContinuousOn unitLamperti (Ioo (-1 : ℝ) 1) :=
  fun _ hu ↦ (hasDerivAt_unitLamperti hu).continuousAt.continuousWithinAt

/-- `unitLamperti` is strictly monotone on `(-1, 1)`. -/
theorem strictMonoOn_unitLamperti : StrictMonoOn unitLamperti (Ioo (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1) continuousOn_unitLamperti fun u hu ↦ ?_
  rw [interior_Ioo] at hu
  rw [(hasDerivAt_unitLamperti hu).deriv]
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) (one_sub_sq_pos_of_mem_Ioo hu)

/-- For `u₁ ≤ u₂` in `(-1, 1)`, `u₂ - u₁ ≤ unitLamperti u₂ - unitLamperti u₁`. -/
private theorem sub_le_unitLamperti_sub {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Ioo (-1 : ℝ) 1) (hu₂ : u₂ ∈ Ioo (-1 : ℝ) 1) (hle : u₁ ≤ u₂) :
    u₂ - u₁ ≤ unitLamperti u₂ - unitLamperti u₁ := by
  have hmono : MonotoneOn (fun s : ℝ ↦ unitLamperti s - s) (Ioo (-1 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (-1 : ℝ) 1)
      (continuousOn_unitLamperti.sub continuousOn_id)
      (fun s hs ↦ by
        rw [interior_Ioo] at hs
        exact ((hasDerivAt_unitLamperti hs).sub
          (hasDerivAt_id' s)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Ioo] at hs
    have hd : HasDerivAt (fun r ↦ unitLamperti r - r)
        (Real.sqrt (1 + s ^ 2) / (1 - s ^ 2) - 1) s :=
      (hasDerivAt_unitLamperti hs).sub (hasDerivAt_id' s)
    rw [hd.deriv, sub_nonneg, le_div_iff₀ (one_sub_sq_pos_of_mem_Ioo hs), one_mul]
    have h1 : 1 - s ^ 2 ≤ 1 := by linarith [sq_nonneg s]
    have h2 : (1 : ℝ) ≤ Real.sqrt (1 + s ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
    exact h1.trans h2
  have h := hmono hu₁ hu₂ hle; linarith

/-- Odd symmetry `unitLamperti (-u) = -unitLamperti u`. -/
theorem unitLamperti_neg (u : ℝ) : unitLamperti (-u) = -unitLamperti u := by
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (1 + s ^ 2) / (1 - s ^ 2)
  have hcomp := intervalIntegral.integral_comp_neg g (a := 0) (b := u)
  simp only [neg_zero, g, neg_sq] at hcomp
  rw [unitLamperti_apply, unitLamperti_apply, intervalIntegral.integral_symm (-u) 0, hcomp]

/-- Logarithmic lower bound `-(1 / 2) * log (1 - u²) ≤ unitLamperti u` for `u ∈ [0, 1)`. -/
private theorem neg_half_log_le_unitLamperti {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -(1 / 2 : ℝ) * Real.log (1 - u ^ 2) ≤ unitLamperti u := by
  let g : ℝ → ℝ := fun s ↦ -(1 / 2 : ℝ) * Real.log (1 - s ^ 2)
  have hg_deriv : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (s / (1 - s ^ 2)) s := fun s hs ↦ by
    have hpos := one_sub_sq_pos_of_mem_Ioo hs
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2 * s) s := by
      simpa [show -(2 * s ^ (2 - 1) * 1) = -2 * s by ring] using
        (hasDerivAt_pow 2 s).const_sub (1 : ℝ)
    refine ((h1.log hpos.ne').const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    field_simp [hpos.ne']
  have hmono : MonotoneOn (fun s : ℝ ↦ unitLamperti s - g s) (Ico (0 : ℝ) 1) := by
    have hsub : Ico (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
    refine monotoneOn_of_deriv_nonneg (convex_Ico (0 : ℝ) 1)
      ((continuousOn_unitLamperti.mono hsub).sub
        (fun s hs ↦ (hg_deriv s (hsub hs)).continuousAt.continuousWithinAt))
      (fun s hs ↦ by
        rw [interior_Ico] at hs
        exact ((hasDerivAt_unitLamperti (hsub ⟨hs.1.le, hs.2⟩)).sub
          (hg_deriv s (hsub ⟨hs.1.le, hs.2⟩))).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Ico] at hs
    have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have hd : HasDerivAt (fun r ↦ unitLamperti r - g r)
        (Real.sqrt (1 + s ^ 2) / (1 - s ^ 2) - s / (1 - s ^ 2)) s :=
      (hasDerivAt_unitLamperti hs').sub (hg_deriv s hs')
    rw [hd.deriv, sub_nonneg]
    refine div_le_div_of_nonneg_right ?_ (one_sub_sq_pos_of_mem_Ioo hs').le
    calc s ≤ |s| := le_abs_self s
      _ = Real.sqrt (s ^ 2) := (Real.sqrt_sq_eq_abs s).symm
      _ ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have h := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  have hg0 : g 0 = 0 := by simp [g]
  dsimp only at h; rw [unitLamperti_zero, hg0, sub_zero] at h
  dsimp only [g] at h; linarith

/-- Surjectivity of `unitLamperti` from `(-1, 1)` onto `ℝ`. -/
theorem exists_unitLamperti_eq (y : ℝ) : ∃ u ∈ Ioo (-1 : ℝ) 1, unitLamperti u = y := by
  let u₀ : ℝ := Real.sqrt (1 - Real.exp (-2 * |y|))
  have hexp_pos : 0 < Real.exp (-2 * |y|) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * |y|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg y])
  have hu₀_nonneg : 0 ≤ u₀ := Real.sqrt_nonneg _
  have hu₀_lt_one : u₀ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hu₀_sq : 1 - u₀ ^ 2 = Real.exp (-2 * |y|) := by
    dsimp [u₀]; rw [Real.sq_sqrt (by linarith)]; ring
  have hhi : |y| ≤ unitLamperti u₀ := by
    have hlog := neg_half_log_le_unitLamperti hu₀_nonneg hu₀_lt_one
    rw [hu₀_sq, Real.log_exp] at hlog; linarith
  have hlo : unitLamperti (-u₀) ≤ -|y| := by rw [unitLamperti_neg]; linarith
  have hy_mem : y ∈ Icc (unitLamperti (-u₀)) (unitLamperti u₀) :=
    ⟨hlo.trans (neg_abs_le y), (le_abs_self y).trans hhi⟩
  have hsub : Icc (-u₀) u₀ ⊆ Ioo (-1 : ℝ) 1 :=
    fun s hs ↦ ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hu₀_lt_one⟩
  rcases intermediate_value_Icc (by linarith : -u₀ ≤ u₀)
      (continuousOn_unitLamperti.mono hsub) hy_mem with ⟨u, huIcc, huy⟩
  exact ⟨u, hsub huIcc, huy⟩

/-- The inverse unit-interval Lamperti map `ψ₁ : ℝ → (-1, 1)` satisfying
`unitLamperti (unitLampertiInv y) = y`. -/
noncomputable def unitLampertiInv (y : ℝ) : ℝ := (exists_unitLamperti_eq y).choose

/-- For every `y ∈ ℝ`, `unitLampertiInv y ∈ (-1, 1)`. -/
theorem unitLampertiInv_mem_Ioo (y : ℝ) : unitLampertiInv y ∈ Ioo (-1 : ℝ) 1 :=
  (exists_unitLamperti_eq y).choose_spec.1

/-- Right-inverse identity `unitLamperti (unitLampertiInv y) = y` for all `y ∈ ℝ`. -/
theorem unitLamperti_unitLampertiInv (y : ℝ) : unitLamperti (unitLampertiInv y) = y :=
  (exists_unitLamperti_eq y).choose_spec.2

/-- Left-inverse identity `unitLampertiInv (unitLamperti u) = u` for all `u ∈ (-1, 1)`. -/
theorem unitLampertiInv_unitLamperti {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    unitLampertiInv (unitLamperti u) = u :=
  strictMonoOn_unitLamperti.injOn (unitLampertiInv_mem_Ioo (unitLamperti u)) hu
    (unitLamperti_unitLampertiInv (unitLamperti u))

/-- `unitLampertiInv` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_unitLampertiInv : LipschitzWith 1 unitLampertiInv := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total (unitLampertiInv y₁) (unitLampertiInv y₂) with hle | hle
  · have h := sub_le_unitLamperti_sub
      (unitLampertiInv_mem_Ioo y₁) (unitLampertiInv_mem_Ioo y₂) hle
    rw [unitLamperti_unitLampertiInv, unitLamperti_unitLampertiInv] at h
    rw [abs_of_nonpos (by linarith), neg_sub]
    exact h.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · have h := sub_le_unitLamperti_sub
      (unitLampertiInv_mem_Ioo y₂) (unitLampertiInv_mem_Ioo y₁) hle
    rw [unitLamperti_unitLampertiInv, unitLamperti_unitLampertiInv] at h
    rw [abs_of_nonneg (by linarith)]
    exact h.trans (le_abs_self _)

/-- `unitLampertiInv` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_unitLampertiInv : Continuous unitLampertiInv :=
  lipschitzWith_unitLampertiInv.continuous

/-- Derivative of `unitLampertiInv` at every `y ∈ ℝ`:
`ψ₁'(y) = (1 - ψ₁(y)²) / √(1 + ψ₁(y)²)`. -/
theorem hasDerivAt_unitLampertiInv (y : ℝ) :
    HasDerivAt unitLampertiInv
      ((1 - (unitLampertiInv y) ^ 2) / Real.sqrt (1 + (unitLampertiInv y) ^ 2)) y := by
  have hu := unitLampertiInv_mem_Ioo y
  have hf := hasDerivAt_unitLamperti hu
  have hf'_pos : 0 < Real.sqrt (1 + (unitLampertiInv y) ^ 2) / (1 - (unitLampertiInv y) ^ 2) :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) (one_sub_sq_pos_of_mem_Ioo hu)
  have hinv := hf.of_local_left_inverse continuous_unitLampertiInv.continuousAt hf'_pos.ne'
    (Eventually.of_forall unitLamperti_unitLampertiInv)
  simpa only [inv_div] using hinv

/-- The box Lamperti coordinate transform `Φ_b(u) = unitLamperti (u / b)` on `(-b, b)`. -/
noncomputable def boxLamperti (b u : ℝ) : ℝ := unitLamperti (u / b)

/-- Definitional unfolding of `boxLamperti`. -/
theorem boxLamperti_def (b : ℝ) : boxLamperti b = fun u ↦ unitLamperti (u / b) := rfl

/-- Pointwise evaluation of `boxLamperti`. -/
@[simp, grind =]
theorem boxLamperti_apply (b u : ℝ) : boxLamperti b u = unitLamperti (u / b) := rfl

/-- The inverse box Lamperti diffeomorphism `ψ_b(y) = b * unitLampertiInv y` mapping `ℝ` onto
`(-b, b)`. -/
noncomputable def boxLampertiInv (b y : ℝ) : ℝ := b * unitLampertiInv y

/-- Definitional unfolding of `boxLampertiInv`. -/
theorem boxLampertiInv_def (b : ℝ) : boxLampertiInv b = fun y ↦ b * unitLampertiInv y := rfl

/-- Pointwise evaluation of `boxLampertiInv`. -/
@[simp, grind =]
theorem boxLampertiInv_apply (b y : ℝ) : boxLampertiInv b y = b * unitLampertiInv y := rfl

/-- For `0 < b` and every `y ∈ ℝ`, `boxLampertiInv b y ∈ (-b, b)`. -/
theorem boxLampertiInv_mem_Ioo {b : ℝ} (hb : 0 < b) (y : ℝ) :
    boxLampertiInv b y ∈ Ioo (-b) b := by
  rcases unitLampertiInv_mem_Ioo y with ⟨hlo, hhi⟩
  rw [boxLampertiInv_apply]; exact ⟨by nlinarith, by nlinarith⟩

/-- Right-inverse identity `boxLamperti b (boxLampertiInv b y) = y` for `b ≠ 0`. -/
theorem boxLamperti_boxLampertiInv {b : ℝ} (hb : b ≠ 0) (y : ℝ) :
    boxLamperti b (boxLampertiInv b y) = y := by
  rw [boxLamperti_apply, boxLampertiInv_apply, mul_div_cancel_left₀ _ hb,
    unitLamperti_unitLampertiInv]

/-- Left-inverse identity `boxLampertiInv b (boxLamperti b u) = u` for `u ∈ (-b, b)` (`0 < b`). -/
theorem boxLampertiInv_boxLamperti {b u : ℝ} (hlo : -b < u) (hhi : u < b) :
    boxLampertiInv b (boxLamperti b u) = u := by
  have hb : 0 < b := by linarith
  have hub : u / b ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(lt_div_iff₀ hb).mpr (by linarith), (div_lt_iff₀ hb).mpr (by linarith)⟩
  rw [boxLamperti_apply, boxLampertiInv_apply, unitLampertiInv_unitLamperti hub,
    mul_div_cancel₀ _ hb.ne']

/-- Fundamental Lamperti ODE identity: for `0 < b` and every `y ∈ ℝ`,
`HasDerivAt (boxLampertiInv b) (boxSigma1D b (boxLampertiInv b y)) y`. -/
theorem hasDerivAt_boxLampertiInv {b : ℝ} (hb : 0 < b) (y : ℝ) :
    HasDerivAt (boxLampertiInv b) (boxSigma1D b (boxLampertiInv b y)) y := by
  refine ((hasDerivAt_unitLampertiInv y).const_mul b).congr_deriv ?_
  let w := unitLampertiInv y
  change b * ((1 - w ^ 2) / Real.sqrt (1 + w ^ 2)) = boxSigma1D b (b * w)
  rw [boxSigma1D_apply]
  have hnum : b ^ 2 - (b * w) ^ 2 = b ^ 2 * (1 - w ^ 2) := by ring
  have hden : Real.sqrt (b ^ 2 + (b * w) ^ 2) = b * Real.sqrt (1 + w ^ 2) := by
    rw [show b ^ 2 + (b * w) ^ 2 = b ^ 2 * (1 + w ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
  rw [hnum, hden]
  have hsqrt_ne : Real.sqrt (1 + w ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hb.ne', hsqrt_ne]

/-- First derivative formula `deriv (boxLampertiInv b) y = boxSigma1D b (boxLampertiInv b y)`
for `0 < b`. -/
theorem deriv_boxLampertiInv {b : ℝ} (hb : 0 < b) (y : ℝ) :
    deriv (boxLampertiInv b) y = boxSigma1D b (boxLampertiInv b y) :=
  (hasDerivAt_boxLampertiInv hb y).deriv

/-- Second derivative `HasDerivAt` for `boxLampertiInv b` (`0 < b`):
`HasDerivAt (deriv (boxLampertiInv b)) (boxDiv1D b (boxLampertiInv b y)) y`. -/
theorem hasDerivAt_deriv_boxLampertiInv {b : ℝ} (hb : 0 < b) (y : ℝ) :
    HasDerivAt (deriv (boxLampertiInv b)) (boxDiv1D b (boxLampertiInv b y)) y := by
  rw [show deriv (boxLampertiInv b) = fun z ↦ boxSigma1D b (boxLampertiInv b z) from
    funext (deriv_boxLampertiInv hb)]
  refine ((hasDerivAt_boxSigma1D hb.ne' (boxLampertiInv b y)).comp y
    (hasDerivAt_boxLampertiInv hb y)).congr_deriv ?_
  rw [mul_comm, boxSigma1D_mul_boxSigmaDeriv1D]

/-- Second derivative formula
`deriv (deriv (boxLampertiInv b)) y = boxDiv1D b (boxLampertiInv b y)` for `0 < b`. -/
theorem deriv_deriv_boxLampertiInv {b : ℝ} (hb : 0 < b) (y : ℝ) :
    deriv (deriv (boxLampertiInv b)) y = boxDiv1D b (boxLampertiInv b y) :=
  (hasDerivAt_deriv_boxLampertiInv hb y).deriv

/-- For `0 < b`, the inverse Lamperti map `boxLampertiInv b` is `C²` on `ℝ`. -/
theorem contDiff_two_boxLampertiInv {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ 2 (boxLampertiInv b) := by
  have hcont_psi : Continuous (boxLampertiInv b) :=
    continuous_const.mul continuous_unitLampertiInv
  have hC1_deriv : ContDiff ℝ 1 (deriv (boxLampertiInv b)) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y ↦ (hasDerivAt_deriv_boxLampertiInv hb y).differentiableAt, ?_⟩
    rw [show deriv (deriv (boxLampertiInv b)) = fun y ↦ boxDiv1D b (boxLampertiInv b y) from
      funext (deriv_deriv_boxLampertiInv hb)]
    have hcont_div : Continuous (boxDiv1D b) := by
      unfold boxDiv1D
      exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
    exact hcont_div.comp hcont_psi
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  exact ⟨fun y ↦ (hasDerivAt_boxLampertiInv hb y).differentiableAt, by simp, hC1_deriv⟩

/-! ### Section 3: Transformed Global Lipschitz Drift and Strong Solution Construction -/

/-- The Lamperti-transformed 1D drift on `ℝ` for a coordinate potential `f_p : ℝ → ℝ`:
`φ_p(y) = -(1 / 2) σ_b(ψ_b(y)) f_p'(ψ_b(y)) + (1 / 2) σ_b'(ψ_b(y))`. -/
noncomputable def boxTransformedDrift1D (b : ℝ) (f_p : ℝ → ℝ) (y : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * boxSigma1D b (boxLampertiInv b y) * deriv f_p (boxLampertiInv b y) +
    (1 / 2 : ℝ) * boxSigmaDeriv1D b (boxLampertiInv b y)

/-- Definitional unfolding of `boxTransformedDrift1D`. -/
theorem boxTransformedDrift1D_def (b : ℝ) (f_p : ℝ → ℝ) :
    boxTransformedDrift1D b f_p =
      fun y ↦ -(1 / 2 : ℝ) * boxSigma1D b (boxLampertiInv b y) * deriv f_p (boxLampertiInv b y) +
        (1 / 2 : ℝ) * boxSigmaDeriv1D b (boxLampertiInv b y) := rfl

/-- Pointwise evaluation of `boxTransformedDrift1D`. -/
@[simp, grind =]
theorem boxTransformedDrift1D_apply (b : ℝ) (f_p : ℝ → ℝ) (y : ℝ) :
    boxTransformedDrift1D b f_p y =
      -(1 / 2 : ℝ) * boxSigma1D b (boxLampertiInv b y) * deriv f_p (boxLampertiInv b y) +
        (1 / 2 : ℝ) * boxSigmaDeriv1D b (boxLampertiInv b y) := rfl

/-- Explicit power-`(3 / 2)` expression for `boxTransformedDrift1D`:
`boxTransformedDrift1D b f_p y = -(1 / 2) σ_b(ψ_b(y)) f_p'(ψ_b(y)) -
  ψ_b(y) (3 b² + ψ_b(y)²) / (2 (b² + ψ_b(y)²)^{3/2})`. -/
theorem boxTransformedDrift1D_eq_rpow (b : ℝ) (f_p : ℝ → ℝ) (y : ℝ) :
    boxTransformedDrift1D b f_p y =
      -(1 / 2 : ℝ) * boxSigma1D b (boxLampertiInv b y) * deriv f_p (boxLampertiInv b y) -
        (boxLampertiInv b y * (3 * b ^ 2 + (boxLampertiInv b y) ^ 2)) /
          (2 * (b ^ 2 + (boxLampertiInv b y) ^ 2) ^ (3 / 2 : ℝ)) := by
  have hnn : 0 ≤ b ^ 2 + (boxLampertiInv b y) ^ 2 := by positivity
  have hrpow : (b ^ 2 + (boxLampertiInv b y) ^ 2) ^ (3 / 2 : ℝ) =
      (b ^ 2 + (boxLampertiInv b y) ^ 2) * Real.sqrt (b ^ 2 + (boxLampertiInv b y) ^ 2) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hnn (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [boxTransformedDrift1D_apply, boxSigmaDeriv1D_apply, hrpow]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Key Itô drift reconstruction identity: for any `b, y : ℝ` and `f_p : ℝ → ℝ`,
`boxSigma1D b (boxLampertiInv b y) * boxTransformedDrift1D b f_p y +
  (1 / 2) * boxDiv1D b (boxLampertiInv b y) =
  -boxCov1D b (boxLampertiInv b y) * deriv f_p (boxLampertiInv b y) +
  boxDiv1D b (boxLampertiInv b y)`. -/
theorem boxSigma1D_mul_boxTransformedDrift1D_add_half_boxDiv1D (b : ℝ) (f_p : ℝ → ℝ) (y : ℝ) :
    boxSigma1D b (boxLampertiInv b y) * boxTransformedDrift1D b f_p y +
      (1 / 2 : ℝ) * boxDiv1D b (boxLampertiInv b y) =
      -boxCov1D b (boxLampertiInv b y) * deriv f_p (boxLampertiInv b y) +
        boxDiv1D b (boxLampertiInv b y) := by
  let u := boxLampertiInv b y
  have hsq := boxSigma1D_sq b u
  have hprod := boxSigma1D_mul_boxSigmaDeriv1D b u
  rw [boxTransformedDrift1D_apply]
  change boxSigma1D b u *
      (-(1 / 2 : ℝ) * boxSigma1D b u * deriv f_p u + (1 / 2 : ℝ) * boxSigmaDeriv1D b u) +
      (1 / 2 : ℝ) * boxDiv1D b u =
    -boxCov1D b u * deriv f_p u + boxDiv1D b u
  linear_combination (-(1 / 2 : ℝ) * deriv f_p u) * hsq + (1 / 2 : ℝ) * hprod

/-- The uncomposed 1D drift `u ↦ -(1 / 2) σ_b(u) f_p'(u) + (1 / 2) σ_b'(u)` is `C¹` on `ℝ`
whenever `0 < b` and `f_p` is `C²`. -/
private theorem contDiff_one_boxDriftPrecomp {b : ℝ} (hb : 0 < b) {f_p : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f_p) :
    ContDiff ℝ 1 (fun u : ℝ ↦
      -(1 / 2 : ℝ) * boxSigma1D b u * deriv f_p u + (1 / 2 : ℝ) * boxSigmaDeriv1D b u) := by
  have hsum_ne : ∀ u : ℝ, b ^ 2 + u ^ 2 ≠ 0 := fun _ ↦ by positivity
  have hsqrt : ContDiff ℝ 1 (fun u : ℝ ↦ Real.sqrt (b ^ 2 + u ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt hsum_ne
  have hsqrt_ne : ∀ u : ℝ, Real.sqrt (b ^ 2 + u ^ 2) ≠ 0 :=
    fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsigma : ContDiff ℝ 1 (boxSigma1D b) :=
    (contDiff_const.sub (contDiff_id.pow 2)).div hsqrt hsqrt_ne
  have hsigma' : ContDiff ℝ 1 (boxSigmaDeriv1D b) :=
    ((contDiff_id.neg).mul (contDiff_const.add (contDiff_id.pow 2))).div
      ((contDiff_const.add (contDiff_id.pow 2)).mul hsqrt)
      (fun u ↦ mul_ne_zero (hsum_ne u) (hsqrt_ne u))
  exact ((contDiff_const.mul hsigma).mul (hf.deriv' (n := 1))).add (contDiff_const.mul hsigma')

/-- For `0 < b` and `C²` potential `f_p : ℝ → ℝ`, `boxTransformedDrift1D b f_p` is uniformly
bounded on `ℝ`. -/
theorem exists_bound_boxTransformedDrift1D {b : ℝ} (hb : 0 < b) {f_p : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f_p) :
    ∃ M : ℝ, ∀ y : ℝ, |boxTransformedDrift1D b f_p y| ≤ M := by
  let g : ℝ → ℝ := fun u ↦
    -(1 / 2 : ℝ) * boxSigma1D b u * deriv f_p u + (1 / 2 : ℝ) * boxSigmaDeriv1D b u
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn
    (contDiff_one_boxDriftPrecomp hb hf).continuous.continuousOn
  refine ⟨M, fun y ↦ ?_⟩
  have hmem : boxLampertiInv b y ∈ Icc (-b) b :=
    Ioo_subset_Icc_self (boxLampertiInv_mem_Ioo hb y)
  simpa only [boxTransformedDrift1D_apply, g, Real.norm_eq_abs] using hM (boxLampertiInv b y) hmem

/-- For `0 < b` and `C²` potential `f_p : ℝ → ℝ`, `boxTransformedDrift1D b f_p` is globally
Lipschitz on `ℝ`. -/
theorem exists_lipschitzWith_boxTransformedDrift1D {b : ℝ} (hb : 0 < b) {f_p : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f_p) :
    ∃ K : ℝ≥0, LipschitzWith K (boxTransformedDrift1D b f_p) := by
  let g : ℝ → ℝ := fun u ↦
    -(1 / 2 : ℝ) * boxSigma1D b u * deriv f_p u + (1 / 2 : ℝ) * boxSigmaDeriv1D b u
  have hg_c1 : ContDiff ℝ 1 g := contDiff_one_boxDriftPrecomp hb hf
  have hpsi_c1 : ContDiff ℝ 1 (boxLampertiInv b) :=
    (contDiff_two_boxLampertiInv hb).of_le one_le_two
  have hcomp_c1 : ContDiff ℝ 1 (boxTransformedDrift1D b f_p) := hg_c1.comp hpsi_c1
  have hcont_sigma : Continuous (boxSigma1D b) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_boxSigma1D hb.ne' u).continuousAt
  have hcont_deriv : Continuous (fun u : ℝ ↦ deriv g u * boxSigma1D b u) :=
    (hg_c1.continuous_deriv le_rfl).mul hcont_sigma
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn
    hcont_deriv.continuousOn
  let K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ⟨K, lipschitzWith_of_nnNorm_deriv_le hcomp_c1.differentiable_one fun y ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  have hd : deriv (boxTransformedDrift1D b f_p) y =
      deriv g (boxLampertiInv b y) * boxSigma1D b (boxLampertiInv b y) :=
    (((hg_c1.differentiable_one (boxLampertiInv b y)).hasDerivAt).comp y
      (hasDerivAt_boxLampertiInv hb y)).deriv
  rw [hd]
  have hbd := hM (boxLampertiInv b y) (Ioo_subset_Icc_self (boxLampertiInv_mem_Ioo hb y))
  rw [Real.norm_eq_abs] at hbd
  exact hbd.trans (le_max_left M 0)

/-- Equality between a Bochner integral over `Set.Ioc (0 : ℝ≥0) t` with respect to `nnvolume` and
the interval integral `∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal` for any continuous function
`f : ℝ≥0 → ℝ`. -/
private theorem integral_Ioc_nnvolume_eq_intervalIntegral (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (t : ℝ≥0) :
    ∫ s in Ioc 0 t, f s ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal := by
  let g : ℝ → ℝ := fun r ↦ f r.toNNReal
  have hg : Continuous g := hf.comp continuous_real_toNNReal
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have h1 : ∫ r in Ioc (0 : ℝ) (t : ℝ), g r =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), g r ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]
  change ∫ s in Ioc 0 t, f s ∂nnvolume = ∫ r in Ioc (0 : ℝ) (t : ℝ), g r
  rw [h1, setIntegral_map measurableSet_Ioc hg.aestronglyMeasurable
    NNReal.continuous_coe.aemeasurable]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc 0 t := by ext s; simp
  rw [hpre]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [g]

/-- Picard iterates on `MultiWienerSpace (Fin d)` approximating the Brownian-driven
`pathwiseFlow`. -/
private noncomputable def picardFlow {d : ℕ} (φ : ℝ → ℝ) (p : Fin d) (y₀ : ℝ) :
    ℕ → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ
  | 0, _, _ => y₀
  | n + 1, t, ω =>
      y₀ + (∫ s in Ioc 0 t, φ (picardFlow φ p y₀ n s ω) ∂nnvolume) +
        multiWienerCoord p t ω

/-- Sample-path continuity of each Picard iterate `picardFlow φ p y₀ n`. -/
private theorem continuous_picardFlow {d : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (p : Fin d)
    (y₀ : ℝ) (n : ℕ) (ω : MultiWienerSpace (Fin d)) :
    Continuous (fun t : ℝ≥0 ↦ picardFlow φ p y₀ n t ω) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hcomp : Continuous (fun r : ℝ ↦ φ (picardFlow φ p y₀ n r.toNNReal ω)) :=
      hφ.comp (ih.comp continuous_real_toNNReal)
    have hprim : Continuous (fun t : ℝ≥0 ↦
        ∫ r in (0 : ℝ)..(t : ℝ), φ (picardFlow φ p y₀ n r.toNNReal ω)) :=
      (intervalIntegral.continuous_primitive (fun a b ↦ hcomp.intervalIntegrable a b) 0).comp
        NNReal.continuous_coe
    have heq : (fun t : ℝ≥0 ↦ picardFlow φ p y₀ (n + 1) t ω) =
        fun t : ℝ≥0 ↦ y₀ +
          (∫ r in (0 : ℝ)..(t : ℝ), φ (picardFlow φ p y₀ n r.toNNReal ω)) +
          multiWienerCoord p t ω := by
      ext t; dsimp [picardFlow]
      rw [integral_Ioc_nnvolume_eq_intervalIntegral
        (fun s ↦ φ (picardFlow φ p y₀ n s ω)) (hφ.comp ih) t]
    rw [heq]
    exact (continuous_const.add hprim).add (continuous_multiWienerCoord p ω)

/-- Strong predictability of each Picard iterate `picardFlow φ p y₀ n` relative to
`multiWienerFiltration (Fin d)`. -/
private theorem isStronglyPredictable_picardFlow {d : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (p : Fin d) (y₀ : ℝ) (n : ℕ) :
    IsStronglyPredictable (multiWienerFiltration (Fin d)) (picardFlow φ p y₀ n) := by
  let ℱ := multiWienerFiltration (Fin d)
  induction n with
  | zero =>
    exact StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
  | succ n ih =>
    refine StronglyAdapted.isStronglyPredictable_of_continuous (fun t ↦ ?_)
      (continuous_picardFlow hφ p y₀ (n + 1))
    have hpred_φ : IsStronglyPredictable ℱ (fun s ω ↦ φ (picardFlow φ p y₀ n s ω)) :=
      hφ.comp_stronglyMeasurable ih
    have hprog_int : IsStronglyProgressive ℱ
        (fun s ω ↦ ∫ r in Ioc 0 s, φ (picardFlow φ p y₀ n r ω) ∂nnvolume) :=
      hpred_φ.isStronglyProgressive.integral_Ioc nnvolume 0
    exact (stronglyMeasurable_const.add (hprog_int.stronglyAdapted t)).add
      ((adapted_multiWienerCoord p).stronglyAdapted t)

/-- Exponentially weighted contraction bound for `picardFlow φ p y₀ n` against `pathwiseFlow`. -/
private theorem abs_picardFlow_sub_pathwiseFlow_le {d : ℕ} {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (p : Fin d) (y₀ : ℝ) (ω : MultiWienerSpace (Fin d))
    (T : ℝ≥0) :
    let w : ℝ → ℝ := fun s ↦ multiWienerCoord p s.toNNReal ω
    ∃ C ≥ 0, ∀ (n : ℕ) (t : ℝ≥0), t ≤ T →
      |picardFlow φ p y₀ n t ω - pathwiseFlow φ w y₀ (t : ℝ)| ≤
        C * (1 / 2 : ℝ) ^ n * Real.exp (2 * ((K : ℝ) + 1) * (t : ℝ)) := by
  intro w
  have hw : Continuous w := (continuous_multiWienerCoord p ω).comp continuous_real_toNNReal
  have hY_cont : Continuous (fun t : ℝ≥0 ↦ pathwiseFlow φ w y₀ (t : ℝ)) :=
    (continuous_pathwiseFlow φ hw y₀).comp NNReal.continuous_coe
  have hdiff0_cont : Continuous (fun t : ℝ≥0 ↦ y₀ - pathwiseFlow φ w y₀ (t : ℝ)) :=
    continuous_const.sub hY_cont
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hdiff0_cont.continuousOn
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  let k : ℝ := (K : ℝ) + 1
  have hk_pos : 0 < k := by positivity
  have hφ_lip : ∀ u v : ℝ, |φ u - φ v| ≤ k * |u - v| := fun u v ↦ by
    have h1 := hφ.norm_sub_le u v
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [k]; linarith) (abs_nonneg _))
  refine ⟨C, hC_nn, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro t ht
    have h0 : |y₀ - pathwiseFlow φ w y₀ (t : ℝ)| ≤ C := by
      have hbd := hC₀ t ⟨zero_le, ht⟩
      rw [Real.norm_eq_abs] at hbd; exact hbd.trans (le_max_left _ _)
    have hexp : 1 ≤ Real.exp (2 * k * (t : ℝ)) := Real.one_le_exp (by positivity)
    simpa [picardFlow, pow_zero, one_mul] using h0.trans (le_mul_of_one_le_right hC_nn hexp)
  | succ n ih =>
    intro t ht
    have hpic_eq : picardFlow φ p y₀ (n + 1) t ω =
        y₀ + (∫ r in (0 : ℝ)..(t : ℝ), φ (picardFlow φ p y₀ n r.toNNReal ω)) +
          (w (t : ℝ) - w 0) := by
      dsimp [picardFlow, w]
      rw [integral_Ioc_nnvolume_eq_intervalIntegral
        (fun s ↦ φ (picardFlow φ p y₀ n s ω))
        (hφ.continuous.comp (continuous_picardFlow hφ.continuous p y₀ n ω)) t,
        Real.toNNReal_coe, Real.toNNReal_zero, multiWienerCoord_zero, sub_zero]
    have hflow_eq := pathwiseFlow_eq_integral hφ hw y₀ (t : ℝ)
    have hdiff : picardFlow φ p y₀ (n + 1) t ω - pathwiseFlow φ w y₀ (t : ℝ) =
        ∫ r in (0 : ℝ)..(t : ℝ),
          (φ (picardFlow φ p y₀ n r.toNNReal ω) - φ (pathwiseFlow φ w y₀ r)) := by
      have hi1 : IntervalIntegrable
          (fun r : ℝ ↦ φ (picardFlow φ p y₀ n r.toNNReal ω)) volume 0 (t : ℝ) :=
        ((hφ.continuous.comp (continuous_picardFlow hφ.continuous p y₀ n ω)).comp
          continuous_real_toNNReal).intervalIntegrable 0 (t : ℝ)
      have hi2 : IntervalIntegrable
          (fun r : ℝ ↦ φ (pathwiseFlow φ w y₀ r)) volume 0 (t : ℝ) :=
        (hφ.continuous.comp (continuous_pathwiseFlow φ hw y₀)).intervalIntegrable 0 (t : ℝ)
      rw [hpic_eq, hflow_eq]
      have hsub_eq :
          (y₀ + (∫ r in (0 : ℝ)..(t : ℝ), φ (picardFlow φ p y₀ n r.toNNReal ω)) +
            (w (t : ℝ) - w 0)) -
          (y₀ + (∫ s in (0 : ℝ)..(t : ℝ), φ (pathwiseFlow φ w y₀ s)) + (w (t : ℝ) - w 0)) =
          (∫ r in (0 : ℝ)..(t : ℝ), φ (picardFlow φ p y₀ n r.toNNReal ω)) -
            (∫ s in (0 : ℝ)..(t : ℝ), φ (pathwiseFlow φ w y₀ s)) := by ring
      rw [hsub_eq, ← intervalIntegral.integral_sub hi1 hi2]
    rw [hdiff]
    have hprim_deriv : ∀ r : ℝ,
        HasDerivAt (fun s : ℝ ↦ C * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (2 * k * s))
          (k * (C * (1 / 2 : ℝ) ^ n * Real.exp (2 * k * r))) r := fun r ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * k * s) (2 * k) r := by
        simpa using (hasDerivAt_id r).const_mul (2 * k)
      refine (h1.exp.const_mul (C * (1 / 2 : ℝ) ^ (n + 1))).congr_deriv ?_
      rw [pow_succ]; ring
    have hMaj_cont : Continuous (fun r : ℝ ↦ k * (C * (1 / 2 : ℝ) ^ n * Real.exp (2 * k * r))) :=
      by fun_prop
    have hint_bound :
        |∫ r in (0 : ℝ)..(t : ℝ),
          (φ (picardFlow φ p y₀ n r.toNNReal ω) - φ (pathwiseFlow φ w y₀ r))| ≤
        ∫ r in (0 : ℝ)..(t : ℝ), k * (C * (1 / 2 : ℝ) ^ n * Real.exp (2 * k * r)) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun r : ℝ ↦ φ (picardFlow φ p y₀ n r.toNNReal ω) - φ (pathwiseFlow φ w y₀ r))
        (g := fun r : ℝ ↦ k * (C * (1 / 2 : ℝ) ^ n * Real.exp (2 * k * r)))
        t.coe_nonneg
        (Eventually.of_forall fun r hr ↦ by
          have hr0 : 0 ≤ r := hr.1.le
          have hrt : r.toNNReal ≤ T := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]
            exact hr.2.trans (NNReal.coe_le_coe.mpr ht)
          have hih := ih r.toNNReal hrt
          rw [Real.coe_toNNReal r hr0] at hih
          rw [Real.norm_eq_abs]
          exact (hφ_lip _ _).trans (mul_le_mul_of_nonneg_left hih hk_pos.le))
        (hMaj_cont.intervalIntegrable 0 (t : ℝ))
      simpa only [Real.norm_eq_abs] using hnorm
    have hint_eval :
        ∫ r in (0 : ℝ)..(t : ℝ), k * (C * (1 / 2 : ℝ) ^ n * Real.exp (2 * k * r)) =
        C * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (2 * k * (t : ℝ)) -
          C * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (2 * k * 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hprim_deriv r)
        (hMaj_cont.intervalIntegrable 0 (t : ℝ))
    have hnn_term : 0 ≤ C * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (2 * k * 0) := by positivity
    linarith

/-- For any globally Lipschitz drift `φ : ℝ → ℝ`, coordinate `p : Fin d`, and initial value
`y₀ : ℝ`, the Brownian-driven pathwise flow
`Y t ω = pathwiseFlow φ (fun s ↦ multiWienerCoord p s.toNNReal ω) y₀ (t : ℝ)`
is a localized multi-Brownian Itô process on `MultiWienerSpace (Fin d)` with initial value `y₀`,
drift `φ (Y t ω)`, and diffusion `k ↦ if k = p then 1 else 0`. -/
theorem isMultiLocalItoProcess_pathwiseFlow_multiWienerCoord {d : ℕ} {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (p : Fin d) (y₀ : ℝ) :
    let Y : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ := fun t ω ↦
      pathwiseFlow φ (fun s ↦ multiWienerCoord p s.toNNReal ω) y₀ (t : ℝ)
    IsMultiLocalItoProcess Y (fun _ ↦ y₀) (fun t ω ↦ φ (Y t ω))
      (fun k _ _ ↦ if k = p then 1 else 0) := by
  intro Y
  let ℱ := multiWienerFiltration (Fin d)
  let P := multiWienerMeasure (Fin d)
  have hw_cont : ∀ ω : MultiWienerSpace (Fin d),
      Continuous (fun s : ℝ ↦ multiWienerCoord p s.toNNReal ω) :=
    fun ω ↦ (continuous_multiWienerCoord p ω).comp continuous_real_toNNReal
  have hY_cont : ∀ ω : MultiWienerSpace (Fin d), Continuous (fun t : ℝ≥0 ↦ Y t ω) :=
    fun ω ↦ (continuous_pathwiseFlow φ (hw_cont ω) y₀).comp NNReal.continuous_coe
  have hY_adapted : StronglyAdapted ℱ Y := fun T ↦ by
    refine stronglyMeasurable_of_tendsto atTop
      (fun n ↦ (isStronglyPredictable_picardFlow hφ.continuous p y₀ n).stronglyAdapted T)
      (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    obtain ⟨C, _, hbd⟩ := abs_picardFlow_sub_pathwiseFlow_le hφ p y₀ ω T
    have hlim0 : Tendsto (fun n : ℕ ↦
        C * (1 / 2 : ℝ) ^ n * Real.exp (2 * ((K : ℝ) + 1) * (T : ℝ))) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (hpow.const_mul C).mul_const (Real.exp (2 * ((K : ℝ) + 1) * (T : ℝ)))
    rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm' (Eventually.of_forall fun n ↦ by
      rw [Real.norm_eq_abs]; exact hbd n T le_rfl) hlim0
  have hY_pred : IsStronglyPredictable ℱ Y :=
    hY_adapted.isStronglyPredictable_of_continuous hY_cont
  have ha_pred : IsStronglyPredictable ℱ (fun t ω ↦ φ (Y t ω)) :=
    hφ.continuous.comp_stronglyMeasurable hY_pred
  have ha_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ φ (Y s ω)) (Ioc 0 T) nnvolume :=
    Eventually.of_forall fun ω T ↦
      ((hφ.continuous.comp (hY_cont ω)).continuousOn.integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
  have hW_ito := IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin d) p
  have hdiff_eq :
      (fun (j : Fin d) (_ : ℝ≥0) (_ : MultiWienerSpace (Fin d)) ↦
        @ite ℝ (j = p) (Classical.propDecidable (j = p)) 1 0) =
      (fun k _ _ ↦ if k = p then 1 else 0) := by
    ext j; by_cases h : j = p <;> simp [h]
  rw [hdiff_eq] at hW_ito
  refine ⟨hY_pred, Eventually.of_forall hY_cont, ha_pred, ha_int,
    hW_ito.locallyBrownianIntegrable_diff, ?_⟩
  filter_upwards [hW_ito.eq_indist] with ω hWω t
  have hWt : multiWienerCoord p t ω =
      multiWienerLocalItoIntegral (fun k _ _ ↦ if k = p then 1 else 0) t ω := by
    simpa using hWω t
  have hflow := pathwiseFlow_eq_integral hφ (hw_cont ω) y₀ (t : ℝ)
  change Y t ω = y₀ + (∫ s in Ioc 0 t, φ (Y s ω) ∂nnvolume) + _
  rw [← hWt, integral_Ioc_nnvolume_eq_intervalIntegral
    (fun s ↦ φ (Y s ω)) (hφ.continuous.comp (hY_cont ω)) t]
  have hint_congr :
      (∫ r in (0 : ℝ)..(t : ℝ), φ (Y r.toNNReal ω)) =
      (∫ s in (0 : ℝ)..(t : ℝ),
        φ (pathwiseFlow φ (fun s ↦ multiWienerCoord p s.toNNReal ω) y₀ s)) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hr
      dsimp [Y]
      rw [max_eq_left hr.1]
  rw [hint_congr]
  simpa [Y, Real.toNNReal_coe, Real.toNNReal_zero, multiWienerCoord_zero, sub_zero] using hflow

/-- The explicit coordinatewise Dikin–Langevin strong solution process on `boxPolyhedron b`
constructed by applying the inverse Lamperti diffeomorphism `boxLampertiInv (b p)` to the
Brownian-driven pathwise flow with drift `boxTransformedDrift1D (b p) (f_coord p)` started at
`boxLamperti (b p) (x₀ p)`. -/
noncomputable def boxDikinLangevinProcess {d : ℕ} (b : Fin d → ℝ)
    (f_coord : Fin d → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun p : Fin d ↦
    boxLampertiInv (b p)
      (pathwiseFlow (boxTransformedDrift1D (b p) (f_coord p))
        (fun s ↦ multiWienerCoord p s.toNNReal ω)
        (boxLamperti (b p) (x₀ p)) (t : ℝ))

/-- Definitional unfolding of `boxDikinLangevinProcess`. -/
theorem boxDikinLangevinProcess_def {d : ℕ} (b : Fin d → ℝ)
    (f_coord : Fin d → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) :
    boxDikinLangevinProcess b f_coord x₀ t ω =
      WithLp.toLp 2 fun p : Fin d ↦
        boxLampertiInv (b p)
          (pathwiseFlow (boxTransformedDrift1D (b p) (f_coord p))
            (fun s ↦ multiWienerCoord p s.toNNReal ω)
            (boxLamperti (b p) (x₀ p)) (t : ℝ)) := rfl

/-- Coordinatewise evaluation of `boxDikinLangevinProcess`. -/
@[simp, grind =]
theorem boxDikinLangevinProcess_apply {d : ℕ} (b : Fin d → ℝ)
    (f_coord : Fin d → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) (p : Fin d) :
    boxDikinLangevinProcess b f_coord x₀ t ω p =
      boxLampertiInv (b p)
        (pathwiseFlow (boxTransformedDrift1D (b p) (f_coord p))
          (fun s ↦ multiWienerCoord p s.toNNReal ω)
          (boxLamperti (b p) (x₀ p)) (t : ℝ)) := rfl

/-- Every trajectory of `boxDikinLangevinProcess b f_coord x₀` lies in the strict interior
`(boxPolyhedron b).strictInterior` at all times `t ≥ 0` whenever `∀ p, 0 < b p`. -/
theorem boxDikinLangevinProcess_mem_strictInterior {d : ℕ} {b : Fin d → ℝ}
    (hb : ∀ p : Fin d, 0 < b p) (f_coord : Fin d → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) :
    boxDikinLangevinProcess b f_coord x₀ t ω ∈ (boxPolyhedron b).strictInterior := by
  rw [mem_boxPolyhedron_strictInterior_iff]; exact fun p ↦ boxLampertiInv_mem_Ioo (hb p) _

/-- At `t = 0`, `boxDikinLangevinProcess b f_coord x₀ 0 ω = x₀` for any
`x₀ ∈ (boxPolyhedron b).strictInterior`. -/
theorem boxDikinLangevinProcess_zero {d : ℕ} {b : Fin d → ℝ}
    (f_coord : Fin d → ℝ → ℝ) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ (boxPolyhedron b).strictInterior) (ω : MultiWienerSpace (Fin d)) :
    boxDikinLangevinProcess b f_coord x₀ 0 ω = x₀ := by
  rw [mem_boxPolyhedron_strictInterior_iff] at hx₀
  ext p
  rw [boxDikinLangevinProcess_apply, NNReal.coe_zero, pathwiseFlow_zero,
    boxLampertiInv_boxLamperti (hx₀ p).1 (hx₀ p).2]

/-- Every sample path `t ↦ boxDikinLangevinProcess b f_coord x₀ t ω` is continuous on `ℝ≥0`. -/
theorem continuous_boxDikinLangevinProcess {d : ℕ} (b : Fin d → ℝ)
    (f_coord : Fin d → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : MultiWienerSpace (Fin d)) :
    Continuous (fun t : ℝ≥0 ↦ boxDikinLangevinProcess b f_coord x₀ t ω) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun p ↦ ?_)
  have hw : Continuous (fun s : ℝ ↦ multiWienerCoord p s.toNNReal ω) :=
    (continuous_multiWienerCoord p ω).comp continuous_real_toNNReal
  exact (continuous_const.mul continuous_unitLampertiInv).comp
    ((continuous_pathwiseFlow (boxTransformedDrift1D (b p) (f_coord p)) hw
      (boxLamperti (b p) (x₀ p))).comp NNReal.continuous_coe)

/-- **Explicit strong solution theorem for the Dikin–Langevin SDE on `boxPolyhedron b`**:
for any positive half-widths `b : Fin d → ℝ` (`∀ p, 0 < b p`), `C²` coordinate potentials
`f_coord : Fin d → ℝ → ℝ`, and initial state `x₀ ∈ (boxPolyhedron b).strictInterior`,
`boxDikinLangevinProcess b f_coord x₀` satisfies
`(boxPolyhedron b).IsDikinLangevinSolution (fun x ↦ ∑ p, f_coord p (x p)) x₀`. -/
theorem isDikinLangevinSolution_boxDikinLangevinProcess {d : ℕ} {b : Fin d → ℝ}
    (hb : ∀ p : Fin d, 0 < b p) {f_coord : Fin d → ℝ → ℝ}
    (hf : ∀ p : Fin d, ContDiff ℝ 2 (f_coord p)) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ (boxPolyhedron b).strictInterior) :
    (boxPolyhedron b).IsDikinLangevinSolution
      (fun x ↦ ∑ p : Fin d, f_coord p (x p)) x₀
      (boxDikinLangevinProcess b f_coord x₀) := by
  have hx₀' := (mem_boxPolyhedron_strictInterior_iff b x₀).mp hx₀
  refine Polyhedron.IsDikinLangevinSolution.of_global_ito
    (boxDikinLangevinProcess_zero f_coord hx₀)
    (continuous_boxDikinLangevinProcess b f_coord x₀) fun p ↦ ?_
  obtain ⟨K, hK⟩ := exists_lipschitzWith_boxTransformedDrift1D (hb p) (hf p)
  have hY := isMultiLocalItoProcess_pathwiseFlow_multiWienerCoord hK p
    (boxLamperti (b p) (x₀ p))
  have hito := hY.comp_contDiff (contDiff_two_boxLampertiInv (hb p))
  have hinit : (fun _ : MultiWienerSpace (Fin d) ↦
      boxLampertiInv (b p) (boxLamperti (b p) (x₀ p))) = fun _ ↦ x₀ p := by
    ext _; exact boxLampertiInv_boxLamperti (hx₀' p).1 (hx₀' p).2
  have hdrift :
      (fun (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) ↦
        deriv (boxLampertiInv (b p))
          (pathwiseFlow (boxTransformedDrift1D (b p) (f_coord p))
            (fun s ↦ multiWienerCoord p s.toNNReal ω)
            (boxLamperti (b p) (x₀ p)) (t : ℝ)) *
          boxTransformedDrift1D (b p) (f_coord p)
            (pathwiseFlow (boxTransformedDrift1D (b p) (f_coord p))
              (fun s ↦ multiWienerCoord p s.toNNReal ω)
              (boxLamperti (b p) (x₀ p)) (t : ℝ)) +
        (1 / 2 : ℝ) * deriv (deriv (boxLampertiInv (b p)))
          (pathwiseFlow (boxTransformedDrift1D (b p) (f_coord p))
            (fun s ↦ multiWienerCoord p s.toNNReal ω)
            (boxLamperti (b p) (x₀ p)) (t : ℝ)) *
          ∑ k : Fin d, (if k = p then (1 : ℝ) else 0) ^ 2) =
      fun t ω ↦ (boxPolyhedron b).dikinLangevinDrift
        (fun x ↦ ∑ q : Fin d, f_coord q (x q))
        (boxDikinLangevinProcess b f_coord x₀ t ω) p := by
    ext t ω
    have hsum_one : (∑ k : Fin d, (if k = p then (1 : ℝ) else 0) ^ 2) = 1 := by
      rw [Finset.sum_eq_single p (fun k _ hkp ↦ by simp [hkp])
        (fun hp ↦ absurd (Finset.mem_univ p) hp)]; simp
    rw [hsum_one, mul_one, deriv_boxLampertiInv (hb p), deriv_deriv_boxLampertiInv (hb p),
      boxSigma1D_mul_boxTransformedDrift1D_add_half_boxDiv1D,
      boxPolyhedron_dikinLangevinDrift_separable_apply b f_coord
        (boxDikinLangevinProcess_mem_strictInterior hb f_coord x₀ t ω)
        (fun q ↦ (hf q).differentiable (by norm_num) _)]; rfl
  have hdiff :
      (fun (k : Fin d) (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) ↦
        deriv (boxLampertiInv (b p))
          (pathwiseFlow (boxTransformedDrift1D (b p) (f_coord p))
            (fun s ↦ multiWienerCoord p s.toNNReal ω)
            (boxLamperti (b p) (x₀ p)) (t : ℝ)) *
          (if k = p then (1 : ℝ) else 0)) =
      fun k t ω ↦ (boxPolyhedron b).dikinLangevinDiffusion
        (boxDikinLangevinProcess b f_coord x₀ t ω) p k := by
    ext k t ω
    rw [deriv_boxLampertiInv (hb p),
      boxPolyhedron_dikinLangevinDiffusion b
        (boxDikinLangevinProcess_mem_strictInterior hb f_coord x₀ t ω)]
    by_cases hkp : k = p
    · subst hkp; simp
    · simp [hkp, Matrix.diagonal_apply_ne _ (Ne.symm hkp)]
  rwa [hinit, hdrift, hdiff] at hito

/-! ### Section 4: Concrete Intended-Domain Non-Vacuity and Existence Theorems -/

/-- Continuity of the gradient of a separable `C²` potential
`f(x) = ∑ i : Fin d, f_coord i (x i)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_gradient_separable {d : ℕ} {f_coord : Fin d → ℝ → ℝ}
    (hf : ∀ i : Fin d, ContDiff ℝ 2 (f_coord i)) :
    Continuous (gradient (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, f_coord i (x i))) := by
  have heq : gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, f_coord i (z i)) =
      fun y : EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 (fun p : Fin d ↦ deriv (f_coord p) (y p)) := by
    ext y p
    exact gradient_separable_apply f_coord
      (fun i ↦ (hf i).differentiable (by norm_num) (y i)) p
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun p ↦
    ((hf p).continuous_deriv (by norm_num)).comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) p))

/-- **Joint existence and probability-one boundary inaccessibility on `boxPolyhedron b`**:
for any dimension `d : ℕ`, positive half-widths `b : Fin d → ℝ` (`∀ p, 0 < b p`), `C²` coordinate
potentials `f_coord : Fin d → ℝ → ℝ`, and interior starting point
`x₀ ∈ (boxPolyhedron b).strictInterior`, there exists a continuous strong Dikin–Langevin solution
`X` such that `ℙ(∀ t ≥ 0, X_t ∈ U°) = 1` and `ℙ(T = ∞) = 1`. -/
theorem exists_isDikinLangevinSolution_boxPolyhedron {d : ℕ} {b : Fin d → ℝ}
    (hb : ∀ p : Fin d, 0 < b p) {f_coord : Fin d → ℝ → ℝ}
    (hf : ∀ p : Fin d, ContDiff ℝ 2 (f_coord p)) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ (boxPolyhedron b).strictInterior) :
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d),
      (boxPolyhedron b).IsDikinLangevinSolution
        (fun x ↦ ∑ p : Fin d, f_coord p (x p)) x₀ X ∧
      multiWienerMeasure (Fin d)
        {ω | ∀ t : ℝ≥0, X t ω ∈ (boxPolyhedron b).strictInterior} = 1 ∧
      multiWienerMeasure (Fin d)
        {ω | (boxPolyhedron b).boundaryHittingTime X ω = ⊤} = 1 := by
  let X := boxDikinLangevinProcess b f_coord x₀
  have hsol := isDikinLangevinSolution_boxDikinLangevinProcess hb hf hx₀
  have hcomp := isCompact_boxPolyhedron_carrier b
  have hgrad : ContinuousOn
      (gradient (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ p : Fin d, f_coord p (x p)))
      (boxPolyhedron b).carrier :=
    (continuous_gradient_separable hf).continuousOn
  exact ⟨X, hsol,
    hsol.measure_forall_mem_strictInterior_eq_one hcomp hgrad hx₀,
    hsol.measure_boundaryHittingTime_eq_top hcomp hgrad hx₀⟩

/-- Coordinate potential `(u - 0.5 b_i)² / (2 (0.5 b_i^{3/2})²)` of the 10-dimensional anisotropic
box-constrained Gaussian target from Section 4.2. -/
noncomputable def anisotropicGaussianCoord10D (b : Fin 10 → ℝ) (i : Fin 10) (u : ℝ) : ℝ :=
  (u - (1 / 2 : ℝ) * b i) ^ 2 / (2 * ((1 / 2 : ℝ) * (b i) ^ (3 / 2 : ℝ)) ^ 2)

/-- Definitional unfolding of `anisotropicGaussianCoord10D`. -/
theorem anisotropicGaussianCoord10D_def (b : Fin 10 → ℝ) (i : Fin 10) :
    anisotropicGaussianCoord10D b i =
      fun u ↦ (u - (1 / 2 : ℝ) * b i) ^ 2 /
        (2 * ((1 / 2 : ℝ) * (b i) ^ (3 / 2 : ℝ)) ^ 2) := rfl

/-- Pointwise evaluation of `anisotropicGaussianCoord10D`. -/
@[simp, grind =]
theorem anisotropicGaussianCoord10D_apply (b : Fin 10 → ℝ) (i : Fin 10) (u : ℝ) :
    anisotropicGaussianCoord10D b i u =
      (u - (1 / 2 : ℝ) * b i) ^ 2 / (2 * ((1 / 2 : ℝ) * (b i) ^ (3 / 2 : ℝ)) ^ 2) := rfl

/-- The 10-dimensional anisotropic Gaussian potential
`f(x) = ∑_{i=1}^{10} (x_i - μ_i)² / (2 σ_i²)` with `μ_i = 0.5 b_i` and `σ_i = 0.5 b_i^{3/2}` on
the 10D box `∏_{i=1}^{10} [-b_i, b_i]`. -/
noncomputable def anisotropicGaussianPotential10D (b : Fin 10 → ℝ)
    (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  ∑ i : Fin 10, anisotropicGaussianCoord10D b i (x i)

/-- Definitional unfolding of `anisotropicGaussianPotential10D`. -/
theorem anisotropicGaussianPotential10D_def (b : Fin 10 → ℝ) :
    anisotropicGaussianPotential10D b =
      fun x ↦ ∑ i : Fin 10, anisotropicGaussianCoord10D b i (x i) := rfl

/-- Pointwise evaluation of `anisotropicGaussianPotential10D`. -/
@[simp, grind =]
theorem anisotropicGaussianPotential10D_apply (b : Fin 10 → ℝ)
    (x : EuclideanSpace ℝ (Fin 10)) :
    anisotropicGaussianPotential10D b x =
      ∑ i : Fin 10, anisotropicGaussianCoord10D b i (x i) := rfl

/-- **Intended-domain 10D anisotropic Gaussian box existence and invariance theorem**:
for any 10D box `boxPolyhedron b` with `∀ i : Fin 10, 0 < b i`, there exists a strong
Dikin–Langevin solution `X` for `anisotropicGaussianPotential10D b` started at the origin `0`
whose trajectories remain in `(boxPolyhedron b).strictInterior` for all `t ≥ 0` with probability
`1`. -/
theorem exists_isDikinLangevinSolution_anisotropicGaussian10D {b : Fin 10 → ℝ}
    (hb : ∀ i : Fin 10, 0 < b i) :
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 10) → EuclideanSpace ℝ (Fin 10),
      (boxPolyhedron b).IsDikinLangevinSolution
        (anisotropicGaussianPotential10D b) 0 X ∧
      multiWienerMeasure (Fin 10)
        {ω | ∀ t : ℝ≥0, X t ω ∈ (boxPolyhedron b).strictInterior} = 1 ∧
      multiWienerMeasure (Fin 10)
        {ω | (boxPolyhedron b).boundaryHittingTime X ω = ⊤} = 1 := by
  have hf : ∀ i : Fin 10, ContDiff ℝ 2 (anisotropicGaussianCoord10D b i) := fun _ ↦ by
    unfold anisotropicGaussianCoord10D
    exact ((contDiff_id.sub contDiff_const).pow 2).div_const _
  exact exists_isDikinLangevinSolution_boxPolyhedron hb hf
    (zero_mem_boxPolyhedron_strictInterior hb)

/-- The 1D nonconvex multimodal coordinate function `g(t) = t² - cos(6π t²)` from Section 4.3. -/
noncomputable def multimodalCoord1D (u : ℝ) : ℝ := u ^ 2 - Real.cos (6 * Real.pi * u ^ 2)

/-- Definitional unfolding of `multimodalCoord1D`. -/
theorem multimodalCoord1D_def :
    multimodalCoord1D = fun u ↦ u ^ 2 - Real.cos (6 * Real.pi * u ^ 2) := rfl

/-- Pointwise evaluation of `multimodalCoord1D`. -/
@[simp, grind =]
theorem multimodalCoord1D_apply (u : ℝ) :
    multimodalCoord1D u = u ^ 2 - Real.cos (6 * Real.pi * u ^ 2) := rfl

/-- The 10-dimensional nonconvex multimodal objective
`f(x) = ∑_{i=1}^{10} (x_i² - cos(6π x_i²))` on the 10D unit hypercube `[-1, 1]^{10}` from
Section 4.3. -/
noncomputable def multimodalPotential10D (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  ∑ i : Fin 10, multimodalCoord1D (x i)

/-- Definitional unfolding of `multimodalPotential10D`. -/
theorem multimodalPotential10D_def :
    multimodalPotential10D = fun x ↦ ∑ i : Fin 10, multimodalCoord1D (x i) := rfl

/-- Pointwise evaluation of `multimodalPotential10D`. -/
@[simp, grind =]
theorem multimodalPotential10D_apply (x : EuclideanSpace ℝ (Fin 10)) :
    multimodalPotential10D x = ∑ i : Fin 10, multimodalCoord1D (x i) := rfl

/-- At the global minimizer `x = 0`, `multimodalPotential10D 0 = -10`. -/
theorem multimodalPotential10D_zero : multimodalPotential10D 0 = -10 := by
  simp [multimodalPotential10D_apply, multimodalCoord1D_apply]

/-- **Intended-domain 10D nonconvex multimodal box existence and invariance theorem**:
on the 10-dimensional unit hypercube `[-1, 1]^{10} = boxPolyhedron (fun _ : Fin 10 ↦ 1)`, there
exists a strong Dikin–Langevin solution `X` for the nonconvex multimodal objective
`multimodalPotential10D` started at `x₀ = 0 ∈ (-1, 1)^{10}` such that
`ℙ(∀ t ≥ 0, X_t ∈ (-1, 1)^{10}) = 1` and `ℙ(T = ∞) = 1`. -/
theorem exists_isDikinLangevinSolution_multimodal10D :
    let P10 := boxPolyhedron (fun _ : Fin 10 ↦ (1 : ℝ))
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 10) → EuclideanSpace ℝ (Fin 10),
      P10.IsDikinLangevinSolution multimodalPotential10D 0 X ∧
      multiWienerMeasure (Fin 10) {ω | ∀ t : ℝ≥0, X t ω ∈ P10.strictInterior} = 1 ∧
      multiWienerMeasure (Fin 10) {ω | P10.boundaryHittingTime X ω = ⊤} = 1 := by
  have hb : ∀ _ : Fin 10, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hf : ∀ _ : Fin 10, ContDiff ℝ 2 multimodalCoord1D := fun _ ↦ by
    unfold multimodalCoord1D
    exact (contDiff_id.pow 2).sub
      (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.pow 2)))
  exact exists_isDikinLangevinSolution_boxPolyhedron hb hf
    (zero_mem_boxPolyhedron_strictInterior hb)

end Papers.arxiv_2510_04582
