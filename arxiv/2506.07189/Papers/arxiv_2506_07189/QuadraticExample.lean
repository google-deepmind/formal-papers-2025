module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Gaeta, Sebastian Walcher, "On
   gauge transforms of autonomous ordinary differential equations", arXiv:2506.07189,
   https://arxiv.org/abs/2506.07189, DOI: https://doi.org/10.1007/s12346-025-01416-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2506_07189.GenericUniqueness

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Planar Homogeneous Quadratic Gauge-Transform Benchmark (`Example 3`)

This module formalizes Section 4.2, Example 3 (lines 461–504) of Giuseppe Gaeta and Sebastian
Walcher, *On gauge transforms of autonomous ordinary differential equations* (`arXiv:2506.07189`),
analyzing the planar homogeneous quadratic family
`q(t, x) = ((1 + t a₁(t)) x₁² - (1 + t a₂(t)) x₂², 2(1 + t a₃(t)) x₁ x₂)` (`\eqref{quadex}`):

* Exact calculation of the adjoint Lie bracket `[B, p₂]` on `HomogPolyField (Fin 2) 2`, its range
  characterization `2 c₁ - c₅ = 0` and `2 c₄ + c₂ = 0`, the unique preimage matrix `B`, and
  membership `p₂ ∈ Q₁` (`genericUniqueHomogSet (Fin 2) (by decide : 1 ≤ 2)`).
* Complete characterization of gauge transforms among `\eqref{quadex}`: solvability of
  `[B, p₂] = r₂` iff `a₁(0) = a₃(0)` with diagonal generator `B = diag(λ, μ)` where `λ = a₁(0)`
  and `μ = (a₁(0) + a₂(0)) / 2`, yielding the normal form
  `q₂(t, x) = (e^{λ t} x₁² - e^{(2μ - λ) t} x₂², 2 e^{λ t} x₁ x₂)`.
* Explicit closed-form solutions of `x' = p₂(x)` (`w' = w²` in real coordinates), its gauge
  transform `y' = (A' A⁻¹) y + A p₂(A⁻¹ y) = -diag(λ, μ) y + q₂(t, y)` from any initial condition
  `v ∈ ℝ²`, and the sharp repaired closed-form solution `quadExNormalFormDiagSol` for the
  isotropic normal form `y' = quadExNormalForm lam lam t y`.
* Unique determination of `B` and `q` from the quadratic part `q₂` in higher-order perturbations
  `q(t, x) = q₂(t, x) + O(|x|³)` (`Remark 6`), together with a concrete non-degenerate higher-order
  benchmark witness (`joint_nonvacuity_example3`) witnessing all hypotheses of
  `quadEx_higherOrder_unique`.
* Compiling counterexamples to the four errors in the printed formulas of Example 3 (lines 478,
  480, 485, and 492–495).

## Main declarations

* `quadExSystem`, `quadPoly2`, `quadFieldOfCoeffs`, `quadExP2`, `quadExR2`, `quadExNormalForm`:
  the planar quadratic system `\eqref{quadex}`, general quadratic polynomial vector fields,
  initial field `p₂`, derivative field `r₂`, and gauge normal form.
* `evalHomogField_lieBracketHomog_quadExP2`, `lieBracketHomog_quadExP2_eq`,
  `lieBracketHomog_quadExP2_eq_quadFieldOfCoeffs_iff`, `quadExP2_mem_genericUniqueHomogSet`,
  `lieBracketHomog_quadExP2_eq_quadExR2_iff`: exact `[B, p₂]` computation, range/preimage
  characterization, `p₂ ∈ Q₁`, and `a₁(0) = a₃(0)` solvability criterion.
* `quadExNormalForm_eq_gaugeTransform`, `isGaugeTransform_quadExNormalForm`,
  `quadExSystem_isGaugeTransform_iff`: full gauge-transform classification for `\eqref{quadex}`.
* `quadExP2Sol`, `hasDerivAt_quadExP2Sol`, `quadExGaugeSol`, `hasDerivAt_quadExGaugeSol`,
  `gaugeTransform_diagExpNegMat_quadExP2`, `hasDerivAt_quadExGaugeSol_normalForm_iff`,
  `quadExNormalFormDiagSol`, `quadExNormalFormDiagSol_zero`, `hasDerivAt_quadExNormalFormDiagSol`:
  explicit solutions of `x' = p₂(x)` and its gauge transform, exact characterization of when
  `quadExGaugeSol` solves `y' = quadExNormalForm lam mu t y`, and sharp repaired closed-form
  solution for the isotropic case `λ = μ`.
* `quadEx_higherOrder_unique`, `quadExHigherOrderWitness`, `joint_nonvacuity_example3`:
  higher-order uniqueness from `q₂` and joint non-vacuity witness with non-vanishing cubic term.
* `not_lieBracketHomog_quadExP2_implies_printedRangeCond`,
  `lieBracketHomog_quadExP2_eq_not_printedMatrix`,
  `lieBracketHomog_quadExP2_eq_quadExR2_not_printedMu`,
  `not_hasDerivAt_quadExGaugeSol_normalForm`: counterexamples to the four printed errors in lines
  478, 480, 485, and 492–495.

## Source correspondence

* Section 4.2, Example 3, `\eqref{quadex}` and `[B, p₂]` (lines 461–482): `quadExSystem`,
  `quadFieldOfCoeffs`, `quadExP2`, `quadExR2`, `evalHomogField_lieBracketHomog_quadExP2`,
  `lieBracketHomog_quadExP2_eq`, `lieBracketHomog_quadExP2_eq_quadFieldOfCoeffs_iff`,
  `quadExP2_mem_genericUniqueHomogSet`.
* Section 4.2, Example 3, first bullet (lines 483–491): `lieBracketHomog_quadExP2_eq_quadExR2_iff`,
  `quadExNormalForm`, `quadExNormalForm_eq_gaugeTransform`, `isGaugeTransform_quadExNormalForm`,
  `quadExSystem_isGaugeTransform_iff`.
* Section 4.2, Example 3, second bullet (lines 492–495): `quadExP2Sol`, `quadExP2Sol_zero`,
  `hasDerivAt_quadExP2Sol`, `quadExGaugeSol`, `quadExGaugeSol_zero`, `hasDerivAt_quadExGaugeSol`,
  `gaugeTransform_diagExpNegMat_quadExP2`, `hasDerivAt_quadExGaugeSol_normalForm_iff`,
  `not_hasDerivAt_quadExGaugeSol_normalForm`, `quadExNormalFormDiagSol`,
  `quadExNormalFormDiagSol_zero`, `hasDerivAt_quadExNormalFormDiagSol`.
* Section 4.2, Example 3, third bullet (lines 496–501): `quadEx_higherOrder_unique`,
  `quadExHigherOrderWitness`, `joint_nonvacuity_example3`.

## Source discrepancies

* Section 4.2, Example 3, line 478: the range condition on the second component of `[B, p₂]` is
  printed as `2c₂ + c₂ = 0` (`3c₂ = 0`) instead of `2c₄ + c₂ = 0`. For `B = mat2 0 0 1 0`
  (`c₂ = -2`, `c₄ = 1`), `[B, p₂]` lies in `[P₁, p₂]` while `2c₂ + c₂ = -6 ≠ 0`
  (`not_lieBracketHomog_quadExP2_implies_printedRangeCond`).
* Section 4.2, Example 3, line 480: the `(2, 2)` entry of the preimage matrix `B` is printed as
  `½(c₁ + c₃)` instead of `½(c₁ - c₃)` (since `c₃ = b₁ - 2b₄` and `c₁ = b₁`). For
  `B = mat2 0 0 0 1` (`c₃ = -2`, all other `cᵢ = 0`), the printed formula gives `B₂₂ = -1 ≠ 1`
  (`lieBracketHomog_quadExP2_eq_not_printedMatrix`).
* Section 4.2, Example 3, line 485: for `r₂(x) = (a₁(0) x₁² - a₂(0) x₂², 2 a₃(0) x₁ x₂)`
  (`c₁ = a₁(0)`, `c₃ = -a₂(0)`), `μ = B₂₂ = ½(c₁ - c₃) = ½(a₁(0) + a₂(0))`, whereas line 485
  prints `μ = a₁(0) + a₂(0)`. For `(λ, μ) = (0, 1)`, `a₁(0) = 0` and `a₂(0) = 2`, giving
  `a₁(0) + a₂(0) = 2 ≠ 1` (`lieBracketHomog_quadExP2_eq_quadExR2_not_printedMu`).
* Section 4.2, Example 3, second bullet, lines 492–495: the paper claims that multiplying the
  explicit solution `quadExP2Sol` of `x' = p₂(x)` by `A(t) = diag(e^{-λ t}, e^{-μ t})` yields an
  explicit solution `quadExGaugeSol` "for the gauge transform found above"
  (`q₂(t, x) = quadExNormalForm lam mu t x`, line 489). In fact, `quadExGaugeSol` solves
  `gaugeTransform A p₂(t, y) = -diag(λ, μ) y + quadExNormalForm lam mu t y`
  (`gaugeTransform_diagExpNegMat_quadExP2`, `hasDerivAt_quadExGaugeSol`), which agrees with
  `y' = quadExNormalForm lam mu t y` iff `diag(λ, μ) y = 0`
  (`hasDerivAt_quadExGaugeSol_normalForm_iff`). For `(λ, μ) = (1, 2)`, `v = (1, 1)`, and `t = 0`,
  `quadExGaugeSol` fails to satisfy `y' = quadExNormalForm 1 2 t y`
  (`not_hasDerivAt_quadExGaugeSol_normalForm`). In the isotropic case `λ = μ`, reparameterizing
  time via `τ(t) = (e^{λ t} - 1) / λ` (`τ(t) = t` for `λ = 0`) yields the exact closed-form
  solution `quadExNormalFormDiagSol` of `y' = quadExNormalForm lam lam t y`
  (`hasDerivAt_quadExNormalFormDiagSol`).
-/

@[expose] public section

open Set Filter
open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2506_07189

section PrivateHelpers

private noncomputable def mulVecCLM2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mkContinuous (Matrix.mulVecLin M) ‖M‖ fun x ↦ Matrix.linfty_opNorm_mulVec M x

@[simp]
private theorem mulVecCLM2_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    mulVecCLM2 M x = M *ᵥ x := rfl

private theorem fderiv_mulVec2 (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    fderiv ℝ (fun y ↦ M *ᵥ y) x = mulVecCLM2 M := (mulVecCLM2 M).hasFDerivAt.fderiv

private theorem matrix_eq_of_forall_mulVec_eq2 {M N : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ x, M *ᵥ x = N *ᵥ x) : M = N := by
  ext i j
  simpa [Matrix.mulVec_single] using congrFun (h (Pi.single j 1)) i

private theorem hasDerivAt_diagExpNeg (lam mu t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Matrix.diagonal ![Real.exp (-lam * s), Real.exp (-mu * s)])
      (Matrix.diagonal ![-lam * Real.exp (-lam * t), -mu * Real.exp (-mu * t)]) t := by
  have hd0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
    have h0 : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    exact h0.exp.congr_deriv (by ring)
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-mu * s)) (-mu * Real.exp (-mu * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -mu * s) (-mu) t := by
      simpa using (hasDerivAt_id t).const_mul (-mu)
    exact h1.exp.congr_deriv (by ring)
  have heq : (fun s : ℝ ↦ Matrix.diagonal ![Real.exp (-lam * s), Real.exp (-mu * s)]) =
      fun s : ℝ ↦ Real.exp (-lam * s) • Matrix.diagonal ![(1 : ℝ), 0] +
        Real.exp (-mu * s) • Matrix.diagonal ![(0 : ℝ), 1] := by
    ext s i j
    fin_cases i <;> fin_cases j <;> simp
  rw [heq]
  exact ((hd0.smul_const (Matrix.diagonal ![(1 : ℝ), 0])).add
    (hd1.smul_const (Matrix.diagonal ![(0 : ℝ), 1]))).congr_deriv (by
      ext i j; fin_cases i <;> fin_cases j <;> simp)

private theorem isUnit_diagExpNeg (lam mu t : ℝ) :
    IsUnit (Matrix.diagonal ![Real.exp (-lam * t), Real.exp (-mu * t)]) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  simp [Matrix.det_diagonal, Real.exp_ne_zero]

private noncomputable def diagExpNegMat (lam mu t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![Real.exp (-lam * t), Real.exp (-mu * t)]

private noncomputable def diagExpPosMat (lam mu t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![Real.exp (lam * t), Real.exp (mu * t)]

private def diagMat (lam mu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![lam, mu]

private theorem isGaugeCurve_diagExpNeg (lam mu : ℝ) :
    IsGaugeCurve (fun s : ℝ ↦ Matrix.diagonal ![Real.exp (-lam * s), Real.exp (-mu * s)]) :=
  ⟨fun t ↦ (hasDerivAt_diagExpNeg lam mu t).differentiableAt, isUnit_diagExpNeg lam mu⟩

private theorem isGaugeCurve_diagExpNegMat (lam mu : ℝ) :
    IsGaugeCurve (diagExpNegMat lam mu) :=
  isGaugeCurve_diagExpNeg lam mu

private theorem inv_diagExpNeg (lam mu t : ℝ) :
    (Matrix.diagonal ![Real.exp (-lam * t), Real.exp (-mu * t)])⁻¹ =
      Matrix.diagonal ![Real.exp (lam * t), Real.exp (mu * t)] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, ← Real.exp_add]

private theorem inv_diagExpNegMat (lam mu t : ℝ) :
    (diagExpNegMat lam mu t)⁻¹ = diagExpPosMat lam mu t :=
  inv_diagExpNeg lam mu t

private theorem gaugeTransform_diagExpNegMat_apply (lam mu : ℝ) (g : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (t : ℝ) (x : Fin 2 → ℝ) :
    gaugeTransform (diagExpNegMat lam mu) (fun y ↦ diagMat lam mu *ᵥ y + g y) t x =
      diagExpNegMat lam mu t *ᵥ g (diagExpPosMat lam mu t *ᵥ x) := by
  change gaugeTransform (fun s : ℝ ↦ Matrix.diagonal ![Real.exp (-lam * s), Real.exp (-mu * s)])
    (fun y ↦ Matrix.diagonal ![lam, mu] *ᵥ y + g y) t x = _
  rw [gaugeTransform_eq_of_hasDerivAt _ (hasDerivAt_diagExpNeg lam mu t), inv_diagExpNeg]
  ext i
  fin_cases i <;>
    simp [diagExpNegMat, diagExpPosMat, Matrix.mulVec_diagonal] <;>
    ring

end PrivateHelpers

/-! ### Quadratic Example Definitions and Basic Properties (`\eqref{quadex}`) -/

section QuadExDefinitions

/-- Explicit `2 × 2` real matrix constructor avoiding nested `!![...]` literals. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases a (fun _ ↦ b) j) (fun _ ↦ Fin.cases c (fun _ ↦ d) j) i

@[simp]
theorem mat2_00 (a b c d : ℝ) : mat2 a b c d 0 0 = a := rfl

@[simp]
theorem mat2_01 (a b c d : ℝ) : mat2 a b c d 0 1 = b := rfl

@[simp]
theorem mat2_10 (a b c d : ℝ) : mat2 a b c d 1 0 = c := rfl

@[simp]
theorem mat2_11 (a b c d : ℝ) : mat2 a b c d 1 1 = d := rfl

/-- The planar homogeneous quadratic nonautonomous system `\eqref{quadex}` of Example 3:
`q(t, x) = ((1 + t a₁(t)) x₁² - (1 + t a₂(t)) x₂², 2(1 + t a₃(t)) x₁ x₂)`. -/
def quadExSystem (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(1 + t * a₁ t) * x 0 ^ 2 - (1 + t * a₂ t) * x 1 ^ 2, 2 * (1 + t * a₃ t) * x 0 * x 1]

/-- Coordinatewise unfolding of `quadExSystem`. -/
@[simp, grind =]
theorem quadExSystem_apply (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    quadExSystem a₁ a₂ a₃ t x =
      ![(1 + t * a₁ t) * x 0 ^ 2 - (1 + t * a₂ t) * x 1 ^ 2, 2 * (1 + t * a₃ t) * x 0 * x 1] :=
  rfl

/-- At `t = 0`, `quadExSystem a₁ a₂ a₃ 0 x = (x₁² - x₂², 2 x₁ x₂)`. -/
theorem quadExSystem_zero (a₁ a₂ a₃ : ℝ → ℝ) (x : Fin 2 → ℝ) :
    quadExSystem a₁ a₂ a₃ 0 x = ![x 0 ^ 2 - x 1 ^ 2, 2 * x 0 * x 1] := by
  simp [quadExSystem]

/-- A binary homogeneous quadratic polynomial `c₁ X₀² + c₂ X₀ X₁ + c₃ X₁²`. -/
noncomputable def quadPoly2 (c₁ c₂ c₃ : ℝ) :
    MvPolynomial.homogeneousSubmodule (Fin 2) ℝ 2 :=
  ⟨MvPolynomial.C c₁ * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C c₂ * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C c₃ * MvPolynomial.X 1 ^ 2, by
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c₁).mul
        ((MvPolynomial.isHomogeneous_X (R := ℝ) (σ := Fin 2) 0).pow 2)
    · simpa using ((MvPolynomial.isHomogeneous_C (Fin 2) c₂).mul
        (MvPolynomial.isHomogeneous_X (R := ℝ) (σ := Fin 2) 0)).mul
        (MvPolynomial.isHomogeneous_X (R := ℝ) (σ := Fin 2) 1)
    · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c₃).mul
        ((MvPolynomial.isHomogeneous_X (R := ℝ) (σ := Fin 2) 1).pow 2)⟩

/-- General planar homogeneous quadratic polynomial vector field in `HomogPolyField (Fin 2) 2`:
`x ↦ (c₁ x₁² + c₂ x₁ x₂ + c₃ x₂², c₄ x₁² + c₅ x₁ x₂ + c₆ x₂²)`. -/
noncomputable def quadFieldOfCoeffs (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) : HomogPolyField (Fin 2) 2 :=
  ![quadPoly2 c₁ c₂ c₃, quadPoly2 c₄ c₅ c₆]

/-- Evaluation of `quadFieldOfCoeffs c₁ c₂ c₃ c₄ c₅ c₆` at `x : Fin 2 → ℝ`. -/
@[simp]
theorem evalHomogField_quadFieldOfCoeffs (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) (x : Fin 2 → ℝ) :
    evalHomogField (quadFieldOfCoeffs c₁ c₂ c₃ c₄ c₅ c₆) x =
      ![c₁ * x 0 ^ 2 + c₂ * x 0 * x 1 + c₃ * x 1 ^ 2,
        c₄ * x 0 ^ 2 + c₅ * x 0 * x 1 + c₆ * x 1 ^ 2] := by
  ext i
  fin_cases i <;> simp [quadFieldOfCoeffs, quadPoly2]

/-- Equality of two `quadFieldOfCoeffs` elements is equivalent to equality of all six
coefficients. -/
theorem quadFieldOfCoeffs_eq_iff (c₁ c₂ c₃ c₄ c₅ c₆ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ) :
    quadFieldOfCoeffs c₁ c₂ c₃ c₄ c₅ c₆ = quadFieldOfCoeffs d₁ d₂ d₃ d₄ d₅ d₆ ↔
      c₁ = d₁ ∧ c₂ = d₂ ∧ c₃ = d₃ ∧ c₄ = d₄ ∧ c₅ = d₅ ∧ c₆ = d₆ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ by subst h1 h2 h3 h4 h5 h6; rfl⟩
  have he10 := congrFun (congrArg evalHomogField h) ![1, 0]
  have he01 := congrFun (congrArg evalHomogField h) ![0, 1]
  have he11 := congrFun (congrArg evalHomogField h) ![1, 1]
  simp only [evalHomogField_quadFieldOfCoeffs, Matrix.cons_val_zero,
    Matrix.cons_val_one] at he10 he01 he11
  have h1 : c₁ = d₁ := by simpa using congrFun he10 0
  have h4 : c₄ = d₄ := by simpa using congrFun he10 1
  have h3 : c₃ = d₃ := by simpa using congrFun he01 0
  have h6 : c₆ = d₆ := by simpa using congrFun he01 1
  have h11_0 : c₁ + c₂ + c₃ = d₁ + d₂ + d₃ := by simpa using congrFun he11 0
  have h11_1 : c₄ + c₅ + c₆ = d₄ + d₅ + d₆ := by simpa using congrFun he11 1
  exact ⟨h1, by linarith, h3, h4, by linarith, h6⟩

/-- The initial quadratic vector field `p₂(x) = (x₁² - x₂², 2 x₁ x₂)` of Example 3. -/
noncomputable def quadExP2 : HomogPolyField (Fin 2) 2 :=
  quadFieldOfCoeffs 1 0 (-1) 0 2 0

/-- Evaluation of `quadExP2` at `x : Fin 2 → ℝ`. -/
@[simp]
theorem evalHomogField_quadExP2 (x : Fin 2 → ℝ) :
    evalHomogField quadExP2 x = ![x 0 ^ 2 - x 1 ^ 2, 2 * x 0 * x 1] := by
  simp [quadExP2]; ring

/-- The time-derivative quadratic vector field `r₂(x) = (a₁(0) x₁² - a₂(0) x₂², 2 a₃(0) x₁ x₂)`
of Example 3. -/
noncomputable def quadExR2 (a₁₀ a₂₀ a₃₀ : ℝ) : HomogPolyField (Fin 2) 2 :=
  quadFieldOfCoeffs a₁₀ 0 (-a₂₀) 0 (2 * a₃₀) 0

/-- Evaluation of `quadExR2 a₁₀ a₂₀ a₃₀` at `x : Fin 2 → ℝ`. -/
@[simp]
theorem evalHomogField_quadExR2 (a₁₀ a₂₀ a₃₀ : ℝ) (x : Fin 2 → ℝ) :
    evalHomogField (quadExR2 a₁₀ a₂₀ a₃₀) x =
      ![a₁₀ * x 0 ^ 2 - a₂₀ * x 1 ^ 2, 2 * a₃₀ * x 0 * x 1] := by
  simp [quadExR2]; ring

/-- `quadExSystem a₁ a₂ a₃ t` equals `evalHomogField` of a `quadFieldOfCoeffs` element. -/
theorem quadExSystem_eq_evalHomogField (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    quadExSystem a₁ a₂ a₃ t x =
      evalHomogField
        (quadFieldOfCoeffs (1 + t * a₁ t) 0 (-(1 + t * a₂ t)) 0 (2 * (1 + t * a₃ t)) 0) x := by
  simp [quadExSystem]; ring

/-- `quadExSystem a₁ a₂ a₃ t` is globally real-analytic on `ℝ²` for every `t`. -/
theorem analyticOnNhd_quadExSystem (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) :
    AnalyticOnNhd ℝ (quadExSystem a₁ a₂ a₃ t) Set.univ := by
  have heq : quadExSystem a₁ a₂ a₃ t =
      evalHomogField
        (quadFieldOfCoeffs (1 + t * a₁ t) 0 (-(1 + t * a₂ t)) 0 (2 * (1 + t * a₃ t)) 0) :=
    funext (quadExSystem_eq_evalHomogField a₁ a₂ a₃ t)
  rw [heq]
  exact analyticOnNhd_evalHomogField _

/-- The linear part matrix `C(t) = D_x q(t, 0)` of `quadExSystem` vanishes identically. -/
@[simp]
theorem linearPartMatrix_quadExSystem (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) :
    linearPartMatrix (quadExSystem a₁ a₂ a₃ t) = 0 := by
  have heq : quadExSystem a₁ a₂ a₃ t =
      evalHomogField
        (quadFieldOfCoeffs (1 + t * a₁ t) 0 (-(1 + t * a₂ t)) 0 (2 * (1 + t * a₃ t)) 0) :=
    funext (quadExSystem_eq_evalHomogField a₁ a₂ a₃ t)
  refine matrix_eq_of_forall_mulVec_eq2 fun x ↦ ?_
  rw [← homogTerm_one_eq_linearPartMatrix, heq, homogTerm_evalHomogField]
  simp

/-- The homogeneous Taylor components `homogTerm (quadExSystem a₁ a₂ a₃ t) j` are concentrated in
degree `j = 2`. -/
theorem homogTerm_quadExSystem (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) (j : ℕ) (x : Fin 2 → ℝ) :
    homogTerm (quadExSystem a₁ a₂ a₃ t) j x =
      if j = 2 then quadExSystem a₁ a₂ a₃ t x else 0 := by
  have heq : quadExSystem a₁ a₂ a₃ t =
      evalHomogField
        (quadFieldOfCoeffs (1 + t * a₁ t) 0 (-(1 + t * a₂ t)) 0 (2 * (1 + t * a₃ t)) 0) :=
    funext (quadExSystem_eq_evalHomogField a₁ a₂ a₃ t)
  rw [heq, homogTerm_evalHomogField]

/-- At `t = 0`, the time derivative of `quadExSystem a₁ a₂ a₃ · x` equals `r₂(x)`. -/
theorem hasDerivAt_quadExSystem_zero {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : DifferentiableAt ℝ a₁ 0) (ha₂ : DifferentiableAt ℝ a₂ 0)
    (ha₃ : DifferentiableAt ℝ a₃ 0) (x : Fin 2 → ℝ) :
    HasDerivAt (fun s : ℝ ↦ quadExSystem a₁ a₂ a₃ s x)
      (evalHomogField (quadExR2 (a₁ 0) (a₂ 0) (a₃ 0)) x) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s * a₁ s) (a₁ 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul ha₁.hasDerivAt).const_add 1
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 + s * a₂ s) (a₂ 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul ha₂.hasDerivAt).const_add 1
  have h3 : HasDerivAt (fun s : ℝ ↦ 1 + s * a₃ s) (a₃ 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul ha₃.hasDerivAt).const_add 1
  have heq : (fun s : ℝ ↦ quadExSystem a₁ a₂ a₃ s x) =
      fun s : ℝ ↦ ((1 + s * a₁ s) * x 0 ^ 2 - (1 + s * a₂ s) * x 1 ^ 2) • ![(1 : ℝ), 0] +
        (2 * (1 + s * a₃ s) * x 0 * x 1) • ![(0 : ℝ), 1] := by
    ext s i; fin_cases i <;> simp [quadExSystem]
  rw [heq]
  exact ((((h1.mul_const (x 0 ^ 2)).sub (h2.mul_const (x 1 ^ 2))).smul_const ![(1 : ℝ), 0]).add
    ((((h3.const_mul 2).mul_const (x 0)).mul_const (x 1)).smul_const ![(0 : ℝ), 1])).congr_deriv
      (by ext i; fin_cases i <;> simp [quadExR2, quadFieldOfCoeffs, quadPoly2]; ring)

end QuadExDefinitions

/-! ### Adjoint Bracket `[B, p₂]`, Range Conditions, and `p₂ ∈ Q₁` -/

section QuadExLieBracket

private theorem hasFDerivAt_evalHomogField_quadExP2 (x : Fin 2 → ℝ) :
    HasFDerivAt (evalHomogField quadExP2)
      (mulVecCLM2 (mat2 (2 * x 0) (-2 * x 1) (2 * x 1) (2 * x 0))) x := by
  have heq : evalHomogField quadExP2 = fun y : Fin 2 → ℝ ↦ ![y 0 ^ 2 - y 1 ^ 2, 2 * y 0 * y 1] :=
    funext evalHomogField_quadExP2
  rw [heq]
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hd0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 - y 1 ^ 2)
      ((2 • x 0 ^ 1) • p0 - (2 • x 1 ^ 1) • p1) x :=
    ((p0.hasFDerivAt (x := x)).pow 2).sub ((p1.hasFDerivAt (x := x)).pow 2)
  have hd1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 2 * y 0 * y 1)
      ((2 * x 0) • p1 + x 1 • ((2 : ℝ) • p0)) x :=
    ((p0.hasFDerivAt (x := x)).const_mul 2).mul (p1.hasFDerivAt (x := x))
  have hpi : HasFDerivAt (fun y : Fin 2 → ℝ ↦ ![y 0 ^ 2 - y 1 ^ 2, 2 * y 0 * y 1])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        Fin.cases ((2 • x 0 ^ 1) • p0 - (2 • x 1 ^ 1) • p1)
          (fun _ ↦ (2 * x 0) • p1 + x 1 • ((2 : ℝ) • p0)) i) x :=
    hasFDerivAt_pi.2 fun i ↦ by
      fin_cases i
      · exact hd0
      · exact hd1
  refine hpi.congr_fderiv ?_
  ext v i
  fin_cases i
  · simp [Matrix.mulVec, p0, p1]; ring
  · change ((2 * x 0) • p1 + x 1 • ((2 : ℝ) • p0)) v = _
    simp [Matrix.mulVec, p0, p1]; ring

/-- **Explicit formula for `[B, p₂](x)`** in Example 3 (line 472):
`[B, p₂](x) = (b₁ x₁² - 2 b₃ x₁ x₂ + (b₁ - 2 b₄) x₂², b₃ x₁² + 2 b₁ x₁ x₂ + (2 b₂ + b₃) x₂²)`. -/
theorem evalHomogField_lieBracketHomog_quadExP2 (B : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    evalHomogField (lieBracketHomog (by decide : 1 ≤ 2) B quadExP2) x =
      ![B 0 0 * x 0 ^ 2 - 2 * B 1 0 * x 0 * x 1 + (B 0 0 - 2 * B 1 1) * x 1 ^ 2,
        B 1 0 * x 0 ^ 2 + 2 * B 0 0 * x 0 * x 1 + (2 * B 0 1 + B 1 0) * x 1 ^ 2] := by
  rw [evalHomogField_lieBracketHomog, VectorField.lieBracket, fderiv_mulVec2,
    (hasFDerivAt_evalHomogField_quadExP2 x).fderiv]
  ext i
  fin_cases i <;>
    simp only [mulVecCLM2_apply, evalHomogField_quadExP2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, mat2_00, mat2_01, mat2_10, mat2_11,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply] <;>
    ring

/-- Polynomial form of `[B, p₂]` in `HomogPolyField (Fin 2) 2`. -/
theorem lieBracketHomog_quadExP2_eq (B : Matrix (Fin 2) (Fin 2) ℝ) :
    lieBracketHomog (by decide : 1 ≤ 2) B quadExP2 =
      quadFieldOfCoeffs (B 0 0) (-2 * B 1 0) (B 0 0 - 2 * B 1 1)
        (B 1 0) (2 * B 0 0) (2 * B 0 1 + B 1 0) := by
  apply evalHomogField_injective
  ext x
  rw [evalHomogField_lieBracketHomog_quadExP2, evalHomogField_quadFieldOfCoeffs]
  ring_nf

/-- **Solvability and unique inversion of `[B, p₂] = r`** (repaired lines 478–480):
a homogeneous quadratic field `r` with coefficients `(c₁, c₂, c₃, c₄, c₅, c₆)` lies in `[P₁, p₂]`
iff `2 c₁ - c₅ = 0` and `2 c₄ + c₂ = 0`, in which case the unique solution matrix is
`B = mat2 c₁ ((c₆ - c₄) / 2) c₄ ((c₁ - c₃) / 2)`. -/
theorem lieBracketHomog_quadExP2_eq_quadFieldOfCoeffs_iff
    (B : Matrix (Fin 2) (Fin 2) ℝ) (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    lieBracketHomog (by decide : 1 ≤ 2) B quadExP2 = quadFieldOfCoeffs c₁ c₂ c₃ c₄ c₅ c₆ ↔
      (2 * c₁ - c₅ = 0 ∧ 2 * c₄ + c₂ = 0) ∧
        B = mat2 c₁ ((c₆ - c₄) / 2) c₄ ((c₁ - c₃) / 2) := by
  rw [lieBracketHomog_quadExP2_eq, quadFieldOfCoeffs_eq_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ?_, fun ⟨⟨hc15, hc42⟩, hB⟩ ↦ ?_⟩
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · subst hB
    simp only [mat2_00, mat2_01, mat2_10, mat2_11]
    exact ⟨trivial, by linarith, by linarith, trivial, by linarith, by linarith⟩

/-- Membership `p₂ ∈ Q₁`: the adjoint map `B ↦ [B, p₂]` is injective on `2 × 2` real matrices
(Example 3, line 482). -/
theorem quadExP2_mem_genericUniqueHomogSet :
    quadExP2 ∈ genericUniqueHomogSet (Fin 2) (by decide : 1 ≤ 2) := by
  rw [mem_genericUniqueHomogSet_iff]
  intro B hB
  have h0 : (0 : HomogPolyField (Fin 2) 2) = quadFieldOfCoeffs 0 0 0 0 0 0 := by
    apply evalHomogField_injective
    ext x i
    fin_cases i <;> simp [quadFieldOfCoeffs, quadPoly2]
  rw [h0, lieBracketHomog_quadExP2_eq_quadFieldOfCoeffs_iff] at hB
  rw [hB.2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Specialization to `r₂` of Example 3** (repaired lines 483–485):
`[B, p₂] = r₂` iff `a₁(0) = a₃(0)`, with unique generator
`B = Matrix.diagonal ![a₁(0), (a₁(0) + a₂(0)) / 2]`. -/
theorem lieBracketHomog_quadExP2_eq_quadExR2_iff
    (B : Matrix (Fin 2) (Fin 2) ℝ) (a₁₀ a₂₀ a₃₀ : ℝ) :
    lieBracketHomog (by decide : 1 ≤ 2) B quadExP2 = quadExR2 a₁₀ a₂₀ a₃₀ ↔
      a₁₀ = a₃₀ ∧ B = Matrix.diagonal ![a₁₀, (a₁₀ + a₂₀) / 2] := by
  unfold quadExR2
  rw [lieBracketHomog_quadExP2_eq_quadFieldOfCoeffs_iff]
  refine ⟨fun ⟨⟨h15, _⟩, hB⟩ ↦ ?_, fun ⟨ha, hB⟩ ↦ ?_⟩
  · have ha : a₁₀ = a₃₀ := by linarith
    refine ⟨ha, ?_⟩
    rw [hB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · refine ⟨⟨by linarith, by ring⟩, ?_⟩
    rw [hB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end QuadExLieBracket

/-! ### Normal Form and Complete Classification of Gauge Transforms Among `\eqref{quadex}` -/

section QuadExClassification

/-- The gauge-transformed normal form of `B x + p₂(x)` for `B = diag(λ, μ)` (line 489):
`q₂(t, x) = (e^{λ t} x₁² - e^{(2μ - λ) t} x₂², 2 e^{λ t} x₁ x₂)`. -/
noncomputable def quadExNormalForm (lam mu t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.exp (lam * t) * x 0 ^ 2 - Real.exp ((2 * mu - lam) * t) * x 1 ^ 2,
    2 * Real.exp (lam * t) * x 0 * x 1]

/-- **Gauge transformation of `x ↦ diag(λ, μ) x + p₂(x)` by `A(t) = diag(e^{-λ t}, e^{-μ t})`**
(line 489): the linear part `(A'(t) A(t)⁻¹) x = -diag(λ, μ) x` cancels `A(t) diag(λ, μ) A(t)⁻¹ x`,
leaving `quadExNormalForm lam mu`. -/
theorem quadExNormalForm_eq_gaugeTransform (lam mu : ℝ) :
    gaugeTransform (fun t : ℝ ↦ Matrix.diagonal ![Real.exp (-lam * t), Real.exp (-mu * t)])
      (fun x : Fin 2 → ℝ ↦ Matrix.diagonal ![lam, mu] *ᵥ x + evalHomogField quadExP2 x) =
        quadExNormalForm lam mu := by
  ext t x i
  change gaugeTransform (diagExpNegMat lam mu)
    (fun y ↦ diagMat lam mu *ᵥ y + evalHomogField quadExP2 y) t x i = _
  rw [gaugeTransform_diagExpNegMat_apply]
  fin_cases i
  · simp only [quadExNormalForm, diagExpNegMat, diagExpPosMat, evalHomogField_quadExP2,
      Matrix.mulVec_diagonal, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
    have he1 : Real.exp (-lam * t) * (Real.exp (lam * t) * x 0) ^ 2 =
        Real.exp (lam * t) * x 0 ^ 2 := by
      calc Real.exp (-lam * t) * (Real.exp (lam * t) * x 0) ^ 2
          = (Real.exp (-lam * t) * Real.exp (lam * t) * Real.exp (lam * t)) * x 0 ^ 2 := by ring
        _ = Real.exp (-lam * t + lam * t + lam * t) * x 0 ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_add]
        _ = Real.exp (lam * t) * x 0 ^ 2 := by
          exact congrArg (fun u ↦ Real.exp u * x 0 ^ 2) (by ring)
    have he2 : Real.exp (-lam * t) * (Real.exp (mu * t) * x 1) ^ 2 =
        Real.exp ((2 * mu - lam) * t) * x 1 ^ 2 := by
      calc Real.exp (-lam * t) * (Real.exp (mu * t) * x 1) ^ 2
          = (Real.exp (-lam * t) * Real.exp (mu * t) * Real.exp (mu * t)) * x 1 ^ 2 := by ring
        _ = Real.exp (-lam * t + mu * t + mu * t) * x 1 ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_add]
        _ = Real.exp ((2 * mu - lam) * t) * x 1 ^ 2 := by
          exact congrArg (fun u ↦ Real.exp u * x 1 ^ 2) (by ring)
    rw [mul_sub, he1, he2]
  · simp only [quadExNormalForm, diagExpNegMat, diagExpPosMat, evalHomogField_quadExP2,
      Matrix.mulVec_diagonal, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc Real.exp (-mu * t) * (2 * (Real.exp (lam * t) * x 0) * (Real.exp (mu * t) * x 1))
        = 2 * (Real.exp (-mu * t) * Real.exp (lam * t) * Real.exp (mu * t)) * x 0 * x 1 := by ring
      _ = 2 * Real.exp (-mu * t + lam * t + mu * t) * x 0 * x 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
      _ = 2 * Real.exp (lam * t) * x 0 * x 1 := by
        exact congrArg (fun u ↦ 2 * Real.exp u * x 0 * x 1) (by ring)

/-- Every `quadExNormalForm lam mu` is a global gauge transform. -/
theorem isGaugeTransform_quadExNormalForm (lam mu : ℝ) :
    IsGaugeTransform (quadExNormalForm lam mu) :=
  ⟨fun t ↦ Matrix.diagonal ![Real.exp (-lam * t), Real.exp (-mu * t)],
    fun x ↦ Matrix.diagonal ![lam, mu] *ᵥ x + evalHomogField quadExP2 x,
    isGaugeCurve_diagExpNeg lam mu, (quadExNormalForm_eq_gaugeTransform lam mu).symm⟩

/-- **Complete classification of gauge transforms in the family `\eqref{quadex}`** (lines 483–491):
for coefficient functions `a₁, a₂, a₃` differentiable at `0`, the quadratic system
`quadExSystem a₁ a₂ a₃` is a gauge transform if and only if `a₁(0) = a₃(0)` and `q` coincides with
the normal form `quadExNormalForm (a₁ 0) ((a₁ 0 + a₂ 0) / 2)`. -/
theorem quadExSystem_isGaugeTransform_iff {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : DifferentiableAt ℝ a₁ 0) (ha₂ : DifferentiableAt ℝ a₂ 0)
    (ha₃ : DifferentiableAt ℝ a₃ 0) :
    IsGaugeTransform (quadExSystem a₁ a₂ a₃) ↔
      a₁ 0 = a₃ 0 ∧ quadExSystem a₁ a₂ a₃ = quadExNormalForm (a₁ 0) ((a₁ 0 + a₂ 0) / 2) := by
  refine ⟨fun hgt ↦ ?_, fun ⟨_, hq⟩ ↦ hq ▸ isGaugeTransform_quadExNormalForm _ _⟩
  obtain ⟨B, _, hhom⟩ := (isGaugeTransform_iff_of_linearPartMatrix_eq_zero
    (linearPartMatrix_quadExSystem a₁ a₂ a₃) (analyticOnNhd_quadExSystem a₁ a₂ a₃)).1 hgt
  have hd0 : ∀ x, HasDerivAt (fun s : ℝ ↦ homogTerm (quadExSystem a₁ a₂ a₃ s) 2 x)
      (evalHomogField (quadExR2 (a₁ 0) (a₂ 0) (a₃ 0)) x) 0 := by
    intro x
    have hfun : (fun s : ℝ ↦ homogTerm (quadExSystem a₁ a₂ a₃ s) 2 x) =
        fun s : ℝ ↦ quadExSystem a₁ a₂ a₃ s x := funext fun s ↦ by
      rw [homogTerm_quadExSystem]; simp
    rw [hfun]
    exact hasDerivAt_quadExSystem_zero ha₁ ha₂ ha₃ x
  have hlie := hasDerivAt_homogTerm_zero_of_exp_conj (by decide : 1 ≤ 2) (hhom 2 le_rfl)
  have hpoly : lieBracketHomog (by decide : 1 ≤ 2) B quadExP2 = quadExR2 (a₁ 0) (a₂ 0) (a₃ 0) := by
    have h0 : homogPolyField (quadExSystem a₁ a₂ a₃ 0) 2 = quadExP2 := by
      apply evalHomogField_injective
      ext x i
      rw [evalHomogField_homogPolyField, homogTerm_quadExSystem]
      fin_cases i <;> simp [quadExP2, quadFieldOfCoeffs, quadPoly2]; ring
    rw [← h0]
    apply evalHomogField_injective
    ext x i
    exact congrFun ((hd0 x).unique (hlie x)).symm i
  obtain ⟨ha13, hB⟩ := (lieBracketHomog_quadExP2_eq_quadExR2_iff B (a₁ 0) (a₂ 0) (a₃ 0)).1 hpoly
  refine ⟨ha13, ?_⟩
  let lam := a₁ 0
  let mu := (a₁ 0 + a₂ 0) / 2
  have hexpNeg : ∀ t : ℝ, NormedSpace.exp (-t • B) =
      Matrix.diagonal ![Real.exp (-lam * t), Real.exp (-mu * t)] := by
    intro t
    have hdiag : -t • B = Matrix.diagonal ![-lam * t, -mu * t] := by
      rw [hB]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lam, mu] <;> ring
    rw [hdiag, Matrix.exp_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← Real.exp_eq_exp_ℝ]
  have hexpPos : ∀ t : ℝ, NormedSpace.exp (t • B) =
      Matrix.diagonal ![Real.exp (lam * t), Real.exp (mu * t)] := by
    intro t
    simpa [neg_neg, neg_mul] using hexpNeg (-t)
  have hq_gt : quadExSystem a₁ a₂ a₃ =
      gaugeTransform (diagExpNegMat lam mu)
        (fun x : Fin 2 → ℝ ↦ diagMat lam mu *ᵥ x + evalHomogField quadExP2 x) := by
    ext t x i
    have ht : quadExSystem a₁ a₂ a₃ t x =
        NormedSpace.exp (-t • B) *ᵥ evalHomogField quadExP2 (NormedSpace.exp (t • B) *ᵥ x) := by
      have h2 := hhom 2 le_rfl t x
      rw [homogTerm_quadExSystem, homogTerm_quadExSystem] at h2
      simpa only [↓reduceIte, quadExSystem_zero, evalHomogField_quadExP2] using h2
    rw [ht, hexpNeg t, hexpPos t]
    exact congrFun (gaugeTransform_diagExpNegMat_apply lam mu (evalHomogField quadExP2) t x).symm i
  rw [hq_gt]
  exact quadExNormalForm_eq_gaugeTransform lam mu

end QuadExClassification

/-! ### Explicit Closed-Form Solutions (Second Bullet, Lines 492–495) -/

section QuadExSolutions

/-- Explicit solution of `x' = p₂(x)` (`w' = w²` in real coordinates) with `x(0) = v`
(line 492): `x(t) = ((1 - t v₁)² + (t v₂)²)⁻¹ (v₁ - t(v₁² + v₂²), v₂)`. -/
noncomputable def quadExP2Sol (v : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ((1 - t * v 0) ^ 2 + (t * v 1) ^ 2)⁻¹ • ![v 0 - t * (v 0 ^ 2 + v 1 ^ 2), v 1]

/-- Initial condition `quadExP2Sol v 0 = v`. -/
@[simp]
theorem quadExP2Sol_zero (v : Fin 2 → ℝ) : quadExP2Sol v 0 = v := by
  ext i; fin_cases i <;> simp [quadExP2Sol]

/-- **Verification that `quadExP2Sol v` solves `x' = p₂(x)`** away from blow-up
`(1 - t v₁)² + (t v₂)² ≠ 0`. -/
theorem hasDerivAt_quadExP2Sol {v : Fin 2 → ℝ} {t : ℝ}
    (hden : (1 - t * v 0) ^ 2 + (t * v 1) ^ 2 ≠ 0) :
    HasDerivAt (quadExP2Sol v) (evalHomogField quadExP2 (quadExP2Sol v t)) t := by
  set D : ℝ → ℝ := fun s ↦ (1 - s * v 0) ^ 2 + (s * v 1) ^ 2
  have hD : HasDerivAt D (2 * (1 - t * v 0) * (-v 0) + 2 * (t * v 1) * v 1) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s * v 0) (-v 0) t := by
      simpa using ((hasDerivAt_id t).mul_const (v 0)).const_sub 1
    have h2 : HasDerivAt (fun s : ℝ ↦ s * v 1) (v 1) t := by
      simpa using (hasDerivAt_id t).mul_const (v 1)
    exact ((h1.pow 2).add (h2.pow 2)).congr_deriv (by ring)
  have hDinv : HasDerivAt (fun s : ℝ ↦ (D s)⁻¹)
      (-(2 * (1 - t * v 0) * (-v 0) + 2 * (t * v 1) * v 1) / (D t) ^ 2) t :=
    hD.inv hden
  have hvec : HasDerivAt (fun s : ℝ ↦ ![v 0 - s * (v 0 ^ 2 + v 1 ^ 2), v 1])
      ![-(v 0 ^ 2 + v 1 ^ 2), 0] t := by
    have hvec_eq : (fun s : ℝ ↦ ![v 0 - s * (v 0 ^ 2 + v 1 ^ 2), v 1]) =
        fun s : ℝ ↦ (v 0 - s * (v 0 ^ 2 + v 1 ^ 2)) • ![(1 : ℝ), 0] + v 1 • ![(0 : ℝ), 1] := by
      ext s i; fin_cases i <;> simp
    rw [hvec_eq]
    have h0 : HasDerivAt (fun s : ℝ ↦ v 0 - s * (v 0 ^ 2 + v 1 ^ 2)) (-(v 0 ^ 2 + v 1 ^ 2)) t :=
      (((hasDerivAt_id t).mul_const (v 0 ^ 2 + v 1 ^ 2)).const_sub (v 0)).congr_deriv (by ring)
    exact ((h0.smul_const (![(1 : ℝ), 0])).add_const (v 1 • ![(0 : ℝ), 1])).congr_deriv
      (by ext i; fin_cases i <;> simp)
  refine (hDinv.smul hvec).congr_deriv ?_
  ext i
  fin_cases i
  · simp only [quadExP2Sol, evalHomogField_quadExP2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, D]
    generalize hd_def : (1 - t * v 0) ^ 2 + (t * v 1) ^ 2 = d at hden ⊢
    field_simp [hden]
    rw [← hd_def]
    ring
  · simp only [quadExP2Sol, evalHomogField_quadExP2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, D]
    generalize hd_def : (1 - t * v 0) ^ 2 + (t * v 1) ^ 2 = d at hden ⊢
    field_simp [hden]
    rw [← hd_def]
    ring

/-- Explicit gauge-transformed solution `y(t) = diag(e^{-λ t}, e^{-μ t}) x(t)` with `y(0) = v`
(line 494):
`y(t) = ((1 - t v₁)² + (t v₂)²)⁻¹ (e^{-λ t} (v₁ - t(v₁² + v₂²)), e^{-μ t} v₂)`. -/
noncomputable def quadExGaugeSol (lam mu : ℝ) (v : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ((1 - t * v 0) ^ 2 + (t * v 1) ^ 2)⁻¹ •
    ![Real.exp (-lam * t) * (v 0 - t * (v 0 ^ 2 + v 1 ^ 2)), Real.exp (-mu * t) * v 1]

/-- Initial condition `quadExGaugeSol lam mu v 0 = v`. -/
@[simp]
theorem quadExGaugeSol_zero (lam mu : ℝ) (v : Fin 2 → ℝ) :
    quadExGaugeSol lam mu v 0 = v := by
  ext i; fin_cases i <;> simp [quadExGaugeSol]

/-- `quadExGaugeSol lam mu v t` equals `diag(e^{-λ t}, e^{-μ t}) *ᵥ quadExP2Sol v t`. -/
theorem quadExGaugeSol_eq_mulVec (lam mu : ℝ) (v : Fin 2 → ℝ) (t : ℝ) :
    quadExGaugeSol lam mu v t =
      Matrix.diagonal ![Real.exp (-lam * t), Real.exp (-mu * t)] *ᵥ quadExP2Sol v t := by
  ext i
  fin_cases i <;>
    simp [quadExGaugeSol, quadExP2Sol, Matrix.mulVec_diagonal] <;>
    ring

/-- **Verification that `quadExGaugeSol lam mu v` solves the gauge-transformed ODE**
`y' = gaugeTransform A p₂(t, y) = -diag(λ, μ) y + quadExNormalForm lam mu t y` (line 494). -/
theorem hasDerivAt_quadExGaugeSol (lam mu : ℝ) {v : Fin 2 → ℝ} {t : ℝ}
    (hden : (1 - t * v 0) ^ 2 + (t * v 1) ^ 2 ≠ 0) :
    HasDerivAt (quadExGaugeSol lam mu v)
      (gaugeTransform (fun s : ℝ ↦ Matrix.diagonal ![Real.exp (-lam * s), Real.exp (-mu * s)])
        (evalHomogField quadExP2) t (quadExGaugeSol lam mu v t)) t := by
  have heq : quadExGaugeSol lam mu v =
      fun s ↦ Matrix.diagonal ![Real.exp (-lam * s), Real.exp (-mu * s)] *ᵥ quadExP2Sol v s :=
    funext (quadExGaugeSol_eq_mulVec lam mu v)
  rw [heq]
  exact hasDerivAt_mulVec_gaugeTransform ((isGaugeCurve_diagExpNeg lam mu).differentiable t)
    (isUnit_diagExpNeg lam mu t) (hasDerivAt_quadExP2Sol hden)

/-- Explicit decomposition of the gauge transform of `p₂` (without the linear term `B x`) by
`A(t) = diag(e^{-λ t}, e^{-μ t})`:
`gaugeTransform A p₂(t, y) = -diag(λ, μ) y + quadExNormalForm lam mu t y`. -/
theorem gaugeTransform_diagExpNegMat_quadExP2 (lam mu t : ℝ) (y : Fin 2 → ℝ) :
    gaugeTransform (fun s : ℝ ↦ Matrix.diagonal ![Real.exp (-lam * s), Real.exp (-mu * s)])
      (evalHomogField quadExP2) t y =
      -(Matrix.diagonal ![lam, mu] *ᵥ y) + quadExNormalForm lam mu t y := by
  have hnf : diagExpNegMat lam mu t *ᵥ evalHomogField quadExP2 (diagExpPosMat lam mu t *ᵥ y) =
      quadExNormalForm lam mu t y := by
    rw [← gaugeTransform_diagExpNegMat_apply]
    exact congrFun (congrFun (quadExNormalForm_eq_gaugeTransform lam mu) t) y
  rw [gaugeTransform_eq_of_hasDerivAt _ (hasDerivAt_diagExpNeg lam mu t), inv_diagExpNeg]
  change _ + diagExpNegMat lam mu t *ᵥ evalHomogField quadExP2 (diagExpPosMat lam mu t *ᵥ y) = _
  rw [hnf]
  congr 1
  ext i
  fin_cases i
  · simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.neg_apply, Fin.zero_eta,
      Matrix.cons_val_zero]
    calc -lam * Real.exp (-lam * t) * (Real.exp (lam * t) * y 0)
        = -(lam * (Real.exp (-lam * t) * Real.exp (lam * t)) * y 0) := by ring
      _ = -(lam * y 0) := by rw [← Real.exp_add]; simp
  · simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.neg_apply, Fin.mk_one,
      Matrix.cons_val_one]
    calc -mu * Real.exp (-mu * t) * (Real.exp (mu * t) * y 1)
        = -(mu * (Real.exp (-mu * t) * Real.exp (mu * t)) * y 1) := by ring
      _ = -(mu * y 1) := by rw [← Real.exp_add]; simp

/-- **Exact characterization of when `quadExGaugeSol` solves `y' = quadExNormalForm lam mu t y`**:
away from blow-up `(1 - t v₁)² + (t v₂)² ≠ 0`, `quadExGaugeSol lam mu v` satisfies the normal-form
ODE at time `t` if and only if `diag(λ, μ) *ᵥ quadExGaugeSol lam mu v t = 0`. -/
theorem hasDerivAt_quadExGaugeSol_normalForm_iff (lam mu : ℝ) {v : Fin 2 → ℝ} {t : ℝ}
    (hden : (1 - t * v 0) ^ 2 + (t * v 1) ^ 2 ≠ 0) :
    HasDerivAt (quadExGaugeSol lam mu v)
      (quadExNormalForm lam mu t (quadExGaugeSol lam mu v t)) t ↔
      Matrix.diagonal ![lam, mu] *ᵥ quadExGaugeSol lam mu v t = 0 := by
  have h := hasDerivAt_quadExGaugeSol lam mu hden
  rw [gaugeTransform_diagExpNegMat_quadExP2] at h
  refine ⟨fun h' ↦ ?_, fun hz ↦ ?_⟩
  · have heq := h.unique h'
    have hneg : -(Matrix.diagonal ![lam, mu] *ᵥ quadExGaugeSol lam mu v t) = 0 := by
      simpa using congrArg (fun u ↦ u - quadExNormalForm lam mu t (quadExGaugeSol lam mu v t)) heq
    exact neg_eq_zero.mp hneg
  · simpa [hz] using h

/-- **Sharp repaired closed-form solution for the isotropic normal form** `λ = μ`:
`y(t) = quadExP2Sol v (τ(t))` where `τ(t) = t` if `λ = 0` and `τ(t) = (e^{λ t} - 1) / λ`
otherwise. -/
noncomputable def quadExNormalFormDiagSol (lam : ℝ) (v : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  quadExP2Sol v (if lam = 0 then t else (Real.exp (lam * t) - 1) / lam)

/-- Initial condition `quadExNormalFormDiagSol lam v 0 = v`. -/
@[simp]
theorem quadExNormalFormDiagSol_zero (lam : ℝ) (v : Fin 2 → ℝ) :
    quadExNormalFormDiagSol lam v 0 = v := by
  unfold quadExNormalFormDiagSol
  split_ifs <;> simp

/-- **Verification that `quadExNormalFormDiagSol lam v` solves the isotropic normal-form ODE**
`y' = quadExNormalForm lam lam t y` away from blow-up `(1 - τ v₁)² + (τ v₂)² ≠ 0`, where
`τ = t` if `λ = 0` and `τ = (e^{λ t} - 1) / λ` otherwise. -/
theorem hasDerivAt_quadExNormalFormDiagSol (lam : ℝ) {v : Fin 2 → ℝ} {t : ℝ}
    (hden : let τ := if lam = 0 then t else (Real.exp (lam * t) - 1) / lam
      (1 - τ * v 0) ^ 2 + (τ * v 1) ^ 2 ≠ 0) :
    HasDerivAt (quadExNormalFormDiagSol lam v)
      (quadExNormalForm lam lam t (quadExNormalFormDiagSol lam v t)) t := by
  let τFun : ℝ → ℝ := fun s ↦ if lam = 0 then s else (Real.exp (lam * s) - 1) / lam
  have hτ : HasDerivAt τFun (Real.exp (lam * t)) t := by
    by_cases hlam : lam = 0
    · subst hlam
      simpa [τFun] using hasDerivAt_id' t
    · have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
        simpa using (hasDerivAt_id t).const_mul lam
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s) - 1) (lam * Real.exp (lam * t)) t :=
        (hlin.exp.sub_const 1).congr_deriv (by ring)
      have hdiv : HasDerivAt (fun s : ℝ ↦ (Real.exp (lam * s) - 1) / lam)
          (Real.exp (lam * t)) t :=
        (hexp.div_const lam).congr_deriv (by field_simp [hlam])
      simpa [τFun, hlam] using hdiv
  have hcomp : HasDerivAt (quadExP2Sol v ∘ τFun)
      (Real.exp (lam * t) • evalHomogField quadExP2 (quadExP2Sol v (τFun t))) t :=
    (hasDerivAt_quadExP2Sol hden).scomp t hτ
  refine hcomp.congr_deriv ?_
  ext i
  fin_cases i
  · simp only [quadExNormalFormDiagSol, quadExNormalForm, evalHomogField_quadExP2,
      Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero, τFun]
    have h2lam : 2 * lam - lam = lam := by ring
    rw [h2lam]
    ring
  · simp only [quadExNormalFormDiagSol, quadExNormalForm, evalHomogField_quadExP2,
      Pi.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, τFun]
    ring

end QuadExSolutions

/-! ### Higher-Order Uniqueness and Joint Non-Vacuity Witness (Third Bullet, Lines 496–501) -/

section QuadExHigherOrder

private theorem homogTerm_add_apply {g₁ g₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {j : ℕ}
    (hg₁ : ContDiffAt ℝ j g₁ 0) (hg₂ : ContDiffAt ℝ j g₂ 0) (x : Fin 2 → ℝ) :
    homogTerm (fun y ↦ g₁ y + g₂ y) j x = homogTerm g₁ j x + homogTerm g₂ j x := by
  change homogTerm (g₁ + g₂) j x = homogTerm g₁ j x + homogTerm g₂ j x
  simp only [homogTerm_def, iteratedFDeriv_add_apply hg₁ hg₂, add_apply, smul_add]

private theorem homogTerm_mulVec_two_eq_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    homogTerm (fun y : Fin 2 → ℝ ↦ M *ᵥ y) 2 x = 0 := by
  change homogTerm (mulVecCLM2 M) 2 x = 0
  have hiter : iteratedFDeriv ℝ 2 (mulVecCLM2 M) 0 = 0 := by
    ext m i
    rw [iteratedFDeriv_two_apply]
    have hfd : fderiv ℝ (mulVecCLM2 M) = Function.const (Fin 2 → ℝ) (mulVecCLM2 M) :=
      funext fun y ↦ (mulVecCLM2 M).hasFDerivAt.fderiv
    rw [hfd, fderiv_const]
    simp
  simp [homogTerm_def, hiter]

private theorem linearPartMatrix_add_apply {g₁ g₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hg₁ : ContDiffAt ℝ 1 g₁ 0) (hg₂ : ContDiffAt ℝ 1 g₂ 0) :
    linearPartMatrix (fun y ↦ g₁ y + g₂ y) = linearPartMatrix g₁ + linearPartMatrix g₂ := by
  refine matrix_eq_of_forall_mulVec_eq2 fun x ↦ ?_
  rw [Matrix.add_mulVec, ← homogTerm_one_eq_linearPartMatrix,
    ← homogTerm_one_eq_linearPartMatrix, ← homogTerm_one_eq_linearPartMatrix]
  exact homogTerm_add_apply hg₁ hg₂ x

private theorem linearPartMatrix_gaugeTransform_diagExpNegMat (lam mu : ℝ)
    {g : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hg : AnalyticAt ℝ g 0) (t : ℝ) :
    linearPartMatrix
      (gaugeTransform (diagExpNegMat lam mu) (fun y ↦ diagMat lam mu *ᵥ y + g y) t) =
      diagExpNegMat lam mu t * linearPartMatrix g * diagExpPosMat lam mu t := by
  have hdiag_cd : ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ diagMat lam mu *ᵥ y) 0 :=
    (mulVecCLM2 (diagMat lam mu)).contDiff.contDiffAt
  have hlin_f : linearPartMatrix (fun y ↦ diagMat lam mu *ᵥ y + g y) =
      diagMat lam mu + linearPartMatrix g := by
    rw [linearPartMatrix_add_apply hdiag_cd hg.contDiffAt, linearPartMatrix_mulVec_self]
  have hf_an : AnalyticAt ℝ (fun y ↦ diagMat lam mu *ᵥ y + g y) 0 :=
    ((mulVecCLM2 _).analyticAt 0).add hg
  have hd_eq : deriv (diagExpNegMat lam mu) t =
      Matrix.diagonal ![-lam * Real.exp (-lam * t), -mu * Real.exp (-mu * t)] :=
    (hasDerivAt_diagExpNeg lam mu t).deriv
  rw [linearPartMatrix_gaugeTransform _ hf_an t, hd_eq, inv_diagExpNegMat, hlin_f]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagExpNegMat, diagExpPosMat, diagMat, Matrix.mul_apply, Matrix.add_apply,
      Matrix.diagonal_apply] <;>
    ring

private theorem homogTerm_gaugeTransform_diagExpNegMat_two (lam mu : ℝ)
    {g : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hg : AnalyticAt ℝ g 0) (t : ℝ) (x : Fin 2 → ℝ) :
    homogTerm
      (gaugeTransform (diagExpNegMat lam mu) (fun y ↦ diagMat lam mu *ᵥ y + g y) t) 2 x =
      diagExpNegMat lam mu t *ᵥ homogTerm g 2 (diagExpPosMat lam mu t *ᵥ x) := by
  have hdiag_cd : ContDiffAt ℝ 2 (fun y : Fin 2 → ℝ ↦ diagMat lam mu *ᵥ y) 0 :=
    (mulVecCLM2 (diagMat lam mu)).contDiff.contDiffAt
  have hf_an : AnalyticAt ℝ (fun y ↦ diagMat lam mu *ᵥ y + g y) 0 :=
    ((mulVecCLM2 _).analyticAt 0).add hg
  rw [homogTerm_gaugeTransform_of_two_le _ hf_an le_rfl t x, inv_diagExpNegMat,
    homogTerm_add_apply hdiag_cd hg.contDiffAt, homogTerm_mulVec_two_eq_zero, zero_add]

/-- **Higher-order determination from `q₂` (`Example 3`, third bullet, lines 496–501)**:
if `q` is a real-analytic gauge transform on `ℝ²` with vanishing linear part and quadratic part
`homogTerm (q t) 2 = quadExNormalForm lam mu t`, then `q` is uniquely determined at all orders by
`q 0` and `(lam, mu)`:
`q(t, x) = diag(e^{-λ t}, e^{-μ t}) q(0, diag(e^{λ t}, e^{μ t}) x)`. -/
theorem quadEx_higherOrder_unique {q : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {lam mu : ℝ}
    (hC : ∀ t, linearPartMatrix (q t) = 0) (hq : ∀ t, AnalyticOnNhd ℝ (q t) Set.univ)
    (hq2 : ∀ t x, homogTerm (q t) 2 x = quadExNormalForm lam mu t x)
    (hgt : IsGaugeTransform q) :
    ∀ t x, q t x =
      Matrix.diagonal ![Real.exp (-lam * t), Real.exp (-mu * t)] *ᵥ
        q 0 (Matrix.diagonal ![Real.exp (lam * t), Real.exp (mu * t)] *ᵥ x) := by
  have hq0_hom2 : homogPolyField (q 0) 2 = quadExP2 := by
    apply evalHomogField_injective
    ext x i
    rw [evalHomogField_homogPolyField, hq2 0 x]
    fin_cases i <;> simp [quadExNormalForm, quadExP2, quadFieldOfCoeffs, quadPoly2]; ring
  have hp2_gen : homogPolyField (q 0) 2 ∈ genericUniqueHomogSet (Fin 2) (by decide : 1 ≤ 2) := by
    rw [hq0_hom2]; exact quadExP2_mem_genericUniqueHomogSet
  have h0_eq : gaugeTransform (diagExpNegMat lam mu) (fun x ↦ diagMat lam mu *ᵥ x + q 0 x) 0 =
      q 0 := by
    ext x i
    rw [gaugeTransform_diagExpNegMat_apply]
    have hid : diagExpPosMat lam mu 0 *ᵥ x = x := by
      ext j; fin_cases j <;> simp [diagExpPosMat, Matrix.mulVec_diagonal]
    rw [hid]
    fin_cases i <;> simp [diagExpNegMat, Matrix.mulVec_diagonal]
  have hq_gf : q = gaugeTransform (diagExpNegMat lam mu) (fun x ↦ diagMat lam mu *ᵥ x + q 0 x) := by
    refine eq_of_isGaugeTransform_of_homogTerm_eq_generic (by decide : 2 ≤ 2) hC hq
      (fun t ↦ ?_) (fun t ↦ ?_) h0_eq.symm hp2_gen (fun t x ↦ ?_) hgt
      ⟨diagExpNegMat lam mu, fun x ↦ diagMat lam mu *ᵥ x + q 0 x,
        isGaugeCurve_diagExpNegMat lam mu, rfl⟩
    · rw [linearPartMatrix_gaugeTransform_diagExpNegMat lam mu (hq 0 0 (mem_univ 0)) t, hC 0,
        Matrix.mul_zero, Matrix.zero_mul]
    · exact analyticOnNhd_gaugeTransform_univ (diagExpNegMat lam mu)
        (((mulVecCLM2 (diagMat lam mu)).analyticOnNhd Set.univ).add (hq 0)) t
    · rw [hq2 t x, homogTerm_gaugeTransform_diagExpNegMat_two lam mu (hq 0 0 (mem_univ 0)) t x]
      have hq02 : homogTerm (q 0) 2 (diagExpPosMat lam mu t *ᵥ x) =
          evalHomogField quadExP2 (diagExpPosMat lam mu t *ᵥ x) := by
        rw [← evalHomogField_homogPolyField, hq0_hom2]
      rw [hq02]
      have hnf := congrFun (congrFun (quadExNormalForm_eq_gaugeTransform lam mu) t) x
      change gaugeTransform (diagExpNegMat lam mu)
        (fun y ↦ diagMat lam mu *ᵥ y + evalHomogField quadExP2 y) t x = _ at hnf
      rw [gaugeTransform_diagExpNegMat_apply] at hnf
      exact hnf.symm
  intro t x
  rw [hq_gf, gaugeTransform_diagExpNegMat_apply, h0_eq]
  rfl

/-- Concrete non-degenerate higher-order gauge transform for `(λ, μ) = (1, 2)`:
`q(t, x) = (e^t x₁² - e^{3t} x₂² + e^{2t} x₁³, 2 e^t x₁ x₂ + e^{4t} x₂³)`. -/
noncomputable def quadExHigherOrderWitness (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.exp t * x 0 ^ 2 - Real.exp (3 * t) * x 1 ^ 2 + Real.exp (2 * t) * x 0 ^ 3,
    2 * Real.exp t * x 0 * x 1 + Real.exp (4 * t) * x 1 ^ 3]

private noncomputable def cubicPoly3 : HomogPolyField (Fin 2) 3 :=
  ![⟨MvPolynomial.X 0 ^ 3, by
      simpa using (MvPolynomial.isHomogeneous_X (R := ℝ) (σ := Fin 2) 0).pow 3⟩,
    ⟨MvPolynomial.X 1 ^ 3, by
      simpa using (MvPolynomial.isHomogeneous_X (R := ℝ) (σ := Fin 2) 1).pow 3⟩]

@[simp]
private theorem evalHomogField_cubicPoly3 (x : Fin 2 → ℝ) :
    evalHomogField cubicPoly3 x = ![x 0 ^ 3, x 1 ^ 3] := by
  ext i; fin_cases i <;> simp [cubicPoly3]

/-- **Joint intended-domain non-vacuity witness for Example 3 (`Proposition 5` & `Remark 6`)**:
`quadExHigherOrderWitness` is globally real-analytic with vanishing linear part, quadratic part
`quadExNormalForm 1 2` (`p₂ ∈ Q₁`), non-vanishing cubic term at `(1, 0)`, and is realized by the
unique generator `B = diag(1, 2)` and gauge curve `A(t) = diag(e^{-t}, e^{-2t})`, witnessing all
four hypotheses of `quadEx_higherOrder_unique`. -/
theorem joint_nonvacuity_example3 :
    (∀ t, linearPartMatrix (quadExHigherOrderWitness t) = 0) ∧
      (∀ t, AnalyticOnNhd ℝ (quadExHigherOrderWitness t) Set.univ) ∧
      (∀ t x, homogTerm (quadExHigherOrderWitness t) 2 x = quadExNormalForm 1 2 t x) ∧
      homogPolyField (quadExHigherOrderWitness 0) 2 ∈
        genericUniqueHomogSet (Fin 2) (by decide : 1 ≤ 2) ∧
      IsGaugeTransform quadExHigherOrderWitness ∧
      homogTerm (quadExHigherOrderWitness 0) 3 ![1, 0] ≠ 0 := by
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun x ↦ evalHomogField quadExP2 x + evalHomogField cubicPoly3 x
  have hg_an : AnalyticOnNhd ℝ g Set.univ :=
    (analyticOnNhd_evalHomogField quadExP2).add (analyticOnNhd_evalHomogField cubicPoly3)
  have hf_an : AnalyticOnNhd ℝ (fun x ↦ diagMat 1 2 *ᵥ x + g x) Set.univ :=
    ((mulVecCLM2 (diagMat 1 2)).analyticOnNhd Set.univ).add hg_an
  have hq_eq : quadExHigherOrderWitness =
      gaugeTransform (diagExpNegMat 1 2) (fun x ↦ diagMat 1 2 *ᵥ x + g x) := by
    ext t x i
    rw [gaugeTransform_diagExpNegMat_apply]
    fin_cases i
    · simp only [quadExHigherOrderWitness, diagExpNegMat, diagExpPosMat, g,
        evalHomogField_quadExP2, evalHomogField_cubicPoly3, Matrix.mulVec_diagonal,
        Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply]
      have he1 : Real.exp (-1 * t) * (Real.exp (1 * t) * x 0) ^ 2 = Real.exp t * x 0 ^ 2 := by
        calc Real.exp (-1 * t) * (Real.exp (1 * t) * x 0) ^ 2
            = (Real.exp (-1 * t) * Real.exp (1 * t) * Real.exp (1 * t)) * x 0 ^ 2 := by ring
          _ = Real.exp (-1 * t + 1 * t + 1 * t) * x 0 ^ 2 := by
            rw [← Real.exp_add, ← Real.exp_add]
          _ = Real.exp t * x 0 ^ 2 := by
            exact congrArg (fun u ↦ Real.exp u * x 0 ^ 2) (by ring)
      have he2 : Real.exp (-1 * t) * (Real.exp (2 * t) * x 1) ^ 2 =
          Real.exp (3 * t) * x 1 ^ 2 := by
        calc Real.exp (-1 * t) * (Real.exp (2 * t) * x 1) ^ 2
            = (Real.exp (-1 * t) * Real.exp (2 * t) * Real.exp (2 * t)) * x 1 ^ 2 := by ring
          _ = Real.exp (-1 * t + 2 * t + 2 * t) * x 1 ^ 2 := by
            rw [← Real.exp_add, ← Real.exp_add]
          _ = Real.exp (3 * t) * x 1 ^ 2 := by
            exact congrArg (fun u ↦ Real.exp u * x 1 ^ 2) (by ring)
      have he3 : Real.exp (-1 * t) * (Real.exp (1 * t) * x 0) ^ 3 =
          Real.exp (2 * t) * x 0 ^ 3 := by
        calc Real.exp (-1 * t) * (Real.exp (1 * t) * x 0) ^ 3
            = (Real.exp (-1 * t) * Real.exp (1 * t) * Real.exp (1 * t) * Real.exp (1 * t)) *
                x 0 ^ 3 := by ring
          _ = Real.exp (-1 * t + 1 * t + 1 * t + 1 * t) * x 0 ^ 3 := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          _ = Real.exp (2 * t) * x 0 ^ 3 := by
            exact congrArg (fun u ↦ Real.exp u * x 0 ^ 3) (by ring)
      rw [mul_add, mul_sub, he1, he2, he3]
    · simp only [quadExHigherOrderWitness, diagExpNegMat, diagExpPosMat, g,
        evalHomogField_quadExP2, evalHomogField_cubicPoly3, Matrix.mulVec_diagonal,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply]
      have he1 : Real.exp (-2 * t) * (2 * (Real.exp (1 * t) * x 0) * (Real.exp (2 * t) * x 1)) =
          2 * Real.exp t * x 0 * x 1 := by
        calc Real.exp (-2 * t) * (2 * (Real.exp (1 * t) * x 0) * (Real.exp (2 * t) * x 1))
            = 2 * (Real.exp (-2 * t) * Real.exp (1 * t) * Real.exp (2 * t)) * x 0 * x 1 := by
              ring
          _ = 2 * Real.exp (-2 * t + 1 * t + 2 * t) * x 0 * x 1 := by
            rw [← Real.exp_add, ← Real.exp_add]
          _ = 2 * Real.exp t * x 0 * x 1 := by
            exact congrArg (fun u ↦ 2 * Real.exp u * x 0 * x 1) (by ring)
      have he2 : Real.exp (-2 * t) * (Real.exp (2 * t) * x 1) ^ 3 =
          Real.exp (4 * t) * x 1 ^ 3 := by
        calc Real.exp (-2 * t) * (Real.exp (2 * t) * x 1) ^ 3
            = (Real.exp (-2 * t) * Real.exp (2 * t) * Real.exp (2 * t) * Real.exp (2 * t)) *
                x 1 ^ 3 := by ring
          _ = Real.exp (-2 * t + 2 * t + 2 * t + 2 * t) * x 1 ^ 3 := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          _ = Real.exp (4 * t) * x 1 ^ 3 := by
            exact congrArg (fun u ↦ Real.exp u * x 1 ^ 3) (by ring)
      rw [mul_add, he1, he2]
  have hglin : linearPartMatrix g = 0 := by
    rw [linearPartMatrix_add_apply (analyticOnNhd_evalHomogField quadExP2).contDiff.contDiffAt
      (analyticOnNhd_evalHomogField cubicPoly3).contDiff.contDiffAt]
    refine matrix_eq_of_forall_mulVec_eq2 fun x ↦ ?_
    rw [Matrix.add_mulVec, ← homogTerm_one_eq_linearPartMatrix,
      ← homogTerm_one_eq_linearPartMatrix, homogTerm_evalHomogField, homogTerm_evalHomogField]
    simp
  have hC : ∀ t, linearPartMatrix (quadExHigherOrderWitness t) = 0 := fun t ↦ by
    rw [hq_eq, linearPartMatrix_gaugeTransform_diagExpNegMat 1 2 (hg_an 0 (mem_univ 0)) t, hglin,
      Matrix.mul_zero, Matrix.zero_mul]
  have hq0_eq_g : quadExHigherOrderWitness 0 = g := by
    ext x i
    rw [hq_eq, gaugeTransform_diagExpNegMat_apply]
    have hid : diagExpPosMat 1 2 0 *ᵥ x = x := by
      ext j; fin_cases j <;> simp [diagExpPosMat, Matrix.mulVec_diagonal]
    rw [hid]
    fin_cases i <;> simp [diagExpNegMat, Matrix.mulVec_diagonal]
  have hg2 : ∀ y, homogTerm g 2 y = evalHomogField quadExP2 y := fun y ↦ by
    rw [homogTerm_add_apply (analyticOnNhd_evalHomogField quadExP2).contDiff.contDiffAt
      (analyticOnNhd_evalHomogField cubicPoly3).contDiff.contDiffAt,
      homogTerm_evalHomogField, homogTerm_evalHomogField]
    simp
  have hq2 : ∀ t x, homogTerm (quadExHigherOrderWitness t) 2 x = quadExNormalForm 1 2 t x := by
    intro t x
    rw [hq_eq, homogTerm_gaugeTransform_diagExpNegMat_two 1 2 (hg_an 0 (mem_univ 0)) t x, hg2]
    have hnf := congrFun (congrFun (quadExNormalForm_eq_gaugeTransform 1 2) t) x
    change gaugeTransform (diagExpNegMat 1 2)
      (fun y ↦ diagMat 1 2 *ᵥ y + evalHomogField quadExP2 y) t x = _ at hnf
    rw [gaugeTransform_diagExpNegMat_apply] at hnf
    exact hnf
  have hp2 : homogPolyField (quadExHigherOrderWitness 0) 2 ∈
      genericUniqueHomogSet (Fin 2) (by decide : 1 ≤ 2) := by
    have hpoly : homogPolyField (quadExHigherOrderWitness 0) 2 = quadExP2 := by
      apply evalHomogField_injective
      ext x i
      rw [evalHomogField_homogPolyField, hq0_eq_g, hg2]
    rw [hpoly]
    exact quadExP2_mem_genericUniqueHomogSet
  have hcubic_ne : homogTerm (quadExHigherOrderWitness 0) 3 ![1, 0] ≠ 0 := by
    rw [hq0_eq_g, homogTerm_add_apply (analyticOnNhd_evalHomogField quadExP2).contDiff.contDiffAt
      (analyticOnNhd_evalHomogField cubicPoly3).contDiff.contDiffAt,
      homogTerm_evalHomogField, homogTerm_evalHomogField]
    simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, evalHomogField_cubicPoly3]
    intro hzero
    have h00 := congrFun hzero 0
    simp at h00
  have hq_an : ∀ t, AnalyticOnNhd ℝ (quadExHigherOrderWitness t) Set.univ := fun t ↦ by
    rw [hq_eq]
    exact analyticOnNhd_gaugeTransform_univ (diagExpNegMat 1 2) hf_an t
  exact ⟨hC, hq_an, hq2, hp2, ⟨diagExpNegMat 1 2, _, isGaugeCurve_diagExpNegMat 1 2, hq_eq⟩,
    hcubic_ne⟩

end QuadExHigherOrder

/-! ### Counterexamples to the Four Printed Errors in Example 3 (Lines 478, 480, 485, 492–495) -/

section QuadExErrata

/-- The range condition `2 c₂ + c₂ = 0` printed on line 478 of Example 3 (in place of
`2 c₄ + c₂ = 0`). -/
def quadExPrintedRangeCond (c₂ : ℝ) : Prop :=
  2 * c₂ + c₂ = 0

/-- **Counterexample to line 478 of Example 3**: for `B = mat2 0 0 1 0`, `[B, p₂]` has
coefficients `(0, -2, 0, 1, 0, 1)`, so `[B, p₂]` lies in `[P₁, p₂]` yet `2 c₂ + c₂ = -6 ≠ 0`. -/
theorem not_lieBracketHomog_quadExP2_implies_printedRangeCond :
    let B : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 0 1 0
    lieBracketHomog (by decide : 1 ≤ 2) B quadExP2 = quadFieldOfCoeffs 0 (-2) 0 1 0 1 ∧
      ¬ quadExPrintedRangeCond (-2) := by
  refine ⟨?_, ?_⟩
  · rw [lieBracketHomog_quadExP2_eq_quadFieldOfCoeffs_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · unfold quadExPrintedRangeCond; norm_num

/-- The preimage matrix formula `mat2 c₁ ((c₆ - c₄) / 2) c₄ ((c₁ + c₃) / 2)` printed on line 480
of Example 3 (with `(c₁ + c₃) / 2` in place of `(c₁ - c₃) / 2`). -/
noncomputable def quadExPrintedMatrix (c₁ c₃ c₄ c₆ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 c₁ ((c₆ - c₄) / 2) c₄ ((c₁ + c₃) / 2)

/-- **Counterexample to line 480 of Example 3**: for `B = mat2 0 0 0 1`, `[B, p₂]` has
coefficients `(0, 0, -2, 0, 0, 0)`, yet `quadExPrintedMatrix 0 (-2) 0 0` has `(2, 2)` entry
`-1 ≠ 1`. -/
theorem lieBracketHomog_quadExP2_eq_not_printedMatrix :
    let B : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 0 0 1
    lieBracketHomog (by decide : 1 ≤ 2) B quadExP2 = quadFieldOfCoeffs 0 0 (-2) 0 0 0 ∧
      B ≠ quadExPrintedMatrix 0 (-2) 0 0 := by
  refine ⟨?_, ?_⟩
  · rw [lieBracketHomog_quadExP2_eq_quadFieldOfCoeffs_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [quadExPrintedMatrix] at h11
    norm_num at h11

/-- The eigenvalue formula `μ = a₁(0) + a₂(0)` printed on line 485 of Example 3 (missing the
factor `1 / 2` in `μ = (a₁(0) + a₂(0)) / 2`). -/
def quadExPrintedMu (a₁₀ a₂₀ : ℝ) : ℝ :=
  a₁₀ + a₂₀

/-- **Counterexample to line 485 of Example 3**: for `B = diag(0, 1)`, `[B, p₂] = r₂` holds with
`a₁(0) = 0, a₂(0) = 2, a₃(0) = 0`, yet `B 1 1 = 1 ≠ 2 = a₁(0) + a₂(0)`. -/
theorem lieBracketHomog_quadExP2_eq_quadExR2_not_printedMu :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    lieBracketHomog (by decide : 1 ≤ 2) B quadExP2 = quadExR2 0 2 0 ∧
      B 1 1 ≠ quadExPrintedMu 0 2 := by
  refine ⟨?_, ?_⟩
  · rw [lieBracketHomog_quadExP2_eq_quadExR2_iff]
    refine ⟨rfl, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp [quadExPrintedMu]

/-- **Counterexample to lines 492–495 of Example 3**: for `(λ, μ) = (1, 2)`, `v = (1, 1)`, and
`t = 0`, the denominator `(1 - t v₁)² + (t v₂)²` is nonzero and `quadExGaugeSol 1 2 v 0 = v`,
yet `quadExGaugeSol 1 2 v` does not solve `y' = quadExNormalForm 1 2 t y` at `t = 0` because
`diag(1, 2) *ᵥ (1, 1) = (1, 2) ≠ 0`. -/
theorem not_hasDerivAt_quadExGaugeSol_normalForm :
    let v : Fin 2 → ℝ := ![1, 1]
    (1 - 0 * v 0) ^ 2 + (0 * v 1) ^ 2 ≠ 0 ∧
      quadExGaugeSol 1 2 ![1, 1] 0 = ![1, 1] ∧
      ¬ HasDerivAt (quadExGaugeSol 1 2 ![1, 1])
        (quadExNormalForm 1 2 0 (quadExGaugeSol 1 2 ![1, 1] 0)) 0 := by
  intro v
  have hden : (1 - (0 : ℝ) * v 0) ^ 2 + ((0 : ℝ) * v 1) ^ 2 ≠ 0 := by
    simp [v]
  refine ⟨hden, quadExGaugeSol_zero 1 2 ![1, 1], ?_⟩
  rw [hasDerivAt_quadExGaugeSol_normalForm_iff 1 2 hden, quadExGaugeSol_zero]
  intro hzero
  have h0 := congrFun hzero 0
  simp [v, Matrix.mulVec_diagonal] at h0

end QuadExErrata

end Papers.arxiv_2506_07189
