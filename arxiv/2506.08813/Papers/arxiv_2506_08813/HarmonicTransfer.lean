module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Schäfers, Jacob Finkenrath, Michael
   Günther, Francesco Knechtli, "Numerical stability of force-gradient integrators and their
   Hessian-free variants in lattice QCD simulations", arXiv:2506.08813 (v2),
   https://arxiv.org/abs/2506.08813v2, DOI: https://doi.org/10.1016/j.cpc.2026.110034. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ForceGradient
public import PaperLib.NumericalAnalysis.TimeIntegration.LinearStabilityThreshold.RootMultiplicity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Harmonic Oscillator Transfer Matrix and Stability Polynomial

This module formalizes the harmonic oscillator test problem, transfer-matrix representation,
stability polynomial structure, and explicit `BACAB`/`BADAB` transfer matrices from Section 3 of
Schäfers, Finkenrath, Günther, and Knechtli, *Numerical stability of force-gradient integrators
and their Hessian-free variants in lattice QCD simulations* (`arXiv:2506.08813v2`), under
standard Lean axioms.

## Main declarations

- `IsSecondOrderHarmonicSol`, `IsFirstOrderHarmonicSol`, `exactOscillatorFlow`,
  `eq_exactOscillatorFlow_of_isFirstOrderHarmonicSol`,
  `forceGradientVectorField_harmonicOscillator`.
- `oscStabilityMatrixPoly`, `oscStabilityMatrix`, `oscStabilityMatrix_eq_prod`,
  `forceGradientIntegrator_harmonicOscillator`, `hessianFreeIntegrator_harmonicOscillator`.
- `oscStabilityPoly`, `oscStabilityPoly_eval_eq_half_trace`, `oscStabilityMatrix_diag_eq`,
  `oscStabilityPoly_eq_one_add_sum_even`, `oscStabilityPoly_sub_quadratic_isBigO`,
  `deriv_deriv_oscStabilityPoly_zero`.
- `bacabStages`, `oscStabilityMatrixPoly_bacabStages`, `oscStabilityMatrix_bacabStages`,
  `oscStabilityPoly_bacabStages`, `bacab_and_badab_harmonicOscillator`.

## Source correspondence

- `linear_stability_analysis.tex` (`arXiv:2506.08813v2`, Section 3):
  - Eqs. (15a)–(15b), lines 8–36 & 42–52:
    `IsSecondOrderHarmonicSol`, `oscKineticMatrix`, `oscPotentialMatrix`, `oscSystemMatrix`,
    `IsFirstOrderHarmonicSol`, `isSecondOrderHarmonicSol_iff_firstOrder`, `exactOscillatorFlow`,
    `eq_exactOscillatorFlow_of_isFirstOrderHarmonicSol`,
    `forceGradientVectorField_harmonicOscillator`.
  - Eq. (16), lines 54–76: `oscStabilityMatrixPoly`,
    `oscStabilityMatrix`, `oscStabilityMatrix_eq_prod`, `oscStabilityMatrix_eq_ofFn_prod`,
    `forceGradientIntegrator_harmonicOscillator`, `hessianFreeIntegrator_harmonicOscillator`,
    `hessianFreeIntegrator_eq_forceGradientIntegrator_harmonicOscillator`.
  - Eqs. (17)–(18c), lines 79–119 & 182: `oscStabilityPoly`, `oscStabilityPoly_eval_eq_half_trace`,
    `oscStabilityMatrix_diag_eq`, `oscStabilityMatrix_eq_of_selfAdjoint`,
    `oscStabilityPoly_eq_one_add_sum_even`, `oscStabilityMatrixPoly_zero_one_eq_sum_odd`,
    `oscStabilityMatrixPoly_one_zero_eq_sum_odd`, `scaleForceGradientStage`,
    `coeff_oscStabilityMatrixPoly_zero_one_top_two_odd`,
    `coeff_oscStabilityMatrixPoly_one_zero_top_two_odd`, `oscStabilityPoly_consistent_coeffs`,
    `oscStabilityPoly_sub_quadratic_isBigO`, `deriv_deriv_oscStabilityPoly_zero`,
    `eventually_oscStabilityPoly_sq_sub_one_nonpos`.
  - Example 1, Eqs. (19a)–(19b), lines 120–141: `bacabStages`,
    `forceGradientIntegrator_bacabStages_eq`,
    `hessianFreeIntegrator_bacabStages_eq`, `oscStabilityMatrixPoly_bacabStages`,
    `oscStabilityMatrix_bacabStages`, `oscStabilityPoly_bacabStages`,
    `bacab_and_badab_harmonicOscillator`.

## Formalization Notes

None.
-/

@[expose] public section
open scoped Topology Matrix
namespace Papers.arxiv_2506_08813
open NumericalAnalysis

private lemma vec_ext_fin_two {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
private lemma matrix_ext_fin_two {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := Matrix.ext (Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩)

/-! ### 1. Harmonic Oscillator ODE, Exact Flow, and Force-Gradient Vector Field -/

section HarmonicOscillator

/-- Second-order scalar harmonic oscillator differential equation $\ddot{y} + \omega^2 y = 0$. -/
def IsSecondOrderHarmonicSol (ω : ℝ) (y : ℝ → ℝ) : Prop :=
  Differentiable ℝ y ∧ ∀ t : ℝ, HasDerivAt (deriv y) (-ω ^ 2 * y t) t
lemma isSecondOrderHarmonicSol_def (ω : ℝ) (y : ℝ → ℝ) : IsSecondOrderHarmonicSol ω y =
    (Differentiable ℝ y ∧ ∀ t : ℝ, HasDerivAt (deriv y) (-ω ^ 2 * y t) t) := rfl
@[simp, grind =] lemma isSecondOrderHarmonicSol_iff {ω : ℝ} {y : ℝ → ℝ} :
    IsSecondOrderHarmonicSol ω y ↔
      Differentiable ℝ y ∧ ∀ t : ℝ, HasDerivAt (deriv y) (-ω ^ 2 * y t) t := Iff.rfl

/-- Pointwise differential equation $\ddot{y}(t) + \omega^2 y(t) = 0$ of a harmonic solution. -/
theorem deriv_deriv_add_sq_mul_eq_zero_of_isSecondOrderHarmonicSol {ω : ℝ} {y : ℝ → ℝ}
    (hy : IsSecondOrderHarmonicSol ω y) (t : ℝ) : deriv (deriv y) t + ω ^ 2 * y t = 0 := by
  rw [(hy.2 t).deriv]; ring

/-- Kinetic $2 \times 2$ drift matrix $\begin{pmatrix} 0 & \omega \\ 0 & 0 \end{pmatrix}$. -/
def oscKineticMatrix (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then ω else 0
lemma oscKineticMatrix_def (ω : ℝ) :
    oscKineticMatrix ω = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then ω else 0 := rfl
@[simp, grind =] lemma oscKineticMatrix_apply (ω : ℝ) (i j : Fin 2) :
    oscKineticMatrix ω i j = if i = 0 ∧ j = 1 then ω else 0 := rfl
/-- Action of `oscKineticMatrix` on `![q, p]`. -/
theorem oscKineticMatrix_mulVec (ω q p : ℝ) : oscKineticMatrix ω *ᵥ ![q, p] = ![ω * p, 0] :=
  vec_ext_fin_two (by simp [Matrix.mulVec, dotProduct]) (by simp [Matrix.mulVec, dotProduct])

/-- Potential $2 \times 2$ kick matrix $\begin{pmatrix} 0 & 0 \\ -\omega & 0 \end{pmatrix}$. -/
def oscPotentialMatrix (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -ω else 0
lemma oscPotentialMatrix_def (ω : ℝ) :
    oscPotentialMatrix ω = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -ω else 0 := rfl
@[simp, grind =] lemma oscPotentialMatrix_apply (ω : ℝ) (i j : Fin 2) :
    oscPotentialMatrix ω i j = if i = 1 ∧ j = 0 then -ω else 0 := rfl
/-- Action of `oscPotentialMatrix` on `![q, p]`. -/
theorem oscPotentialMatrix_mulVec (ω q p : ℝ) : oscPotentialMatrix ω *ᵥ ![q, p] = ![0, -ω * q] :=
  vec_ext_fin_two (by simp [Matrix.mulVec, dotProduct]) (by simp [Matrix.mulVec, dotProduct])

/-- Split harmonic oscillator matrix $\begin{pmatrix} 0 & \omega \\ -\omega & 0 \end{pmatrix}$. -/
def oscSystemMatrix (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := oscKineticMatrix ω + oscPotentialMatrix ω
lemma oscSystemMatrix_def (ω : ℝ) :
    oscSystemMatrix ω = oscKineticMatrix ω + oscPotentialMatrix ω := rfl
/-- Splitting action of `oscSystemMatrix` on `![q, p]`. -/
theorem oscSystemMatrix_mulVec (ω q p : ℝ) :
    oscSystemMatrix ω *ᵥ ![q, p] = ![ω * p, 0] + ![0, -ω * q] := by
  rw [oscSystemMatrix_def, Matrix.add_mulVec, oscKineticMatrix_mulVec, oscPotentialMatrix_mulVec]

/-- First-order harmonic oscillator ODE $(\dot{q}, \dot{p}) = (\omega p, -\omega q)$. -/
def IsFirstOrderHarmonicSol (ω : ℝ) (qp : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt qp (kineticVectorField (ω • ContinuousLinearMap.id ℝ ℝ) (qp t) +
    potentialVectorField (fun q ↦ ω * q) (qp t)) t
lemma isFirstOrderHarmonicSol_def (ω : ℝ) (qp : ℝ → ℝ × ℝ) : IsFirstOrderHarmonicSol ω qp =
    (∀ t : ℝ, HasDerivAt qp (kineticVectorField (ω • ContinuousLinearMap.id ℝ ℝ) (qp t) +
      potentialVectorField (fun q ↦ ω * q) (qp t)) t) := rfl

/-- Componentwise derivative characterization of `IsFirstOrderHarmonicSol`. -/
theorem isFirstOrderHarmonicSol_iff {ω : ℝ} {qp : ℝ → ℝ × ℝ} :
    IsFirstOrderHarmonicSol ω qp ↔ ∀ t : ℝ, HasDerivAt (fun s ↦ (qp s).1) (ω * (qp t).2) t ∧
      HasDerivAt (fun s ↦ (qp s).2) (-ω * (qp t).1) t := by
  refine forall_congr' fun t ↦ ?_
  rw [show kineticVectorField (ω • ContinuousLinearMap.id ℝ ℝ) (qp t) +
      potentialVectorField (fun q ↦ ω * q) (qp t) = (ω * (qp t).2, -ω * (qp t).1) by
    ext <;> simp [kineticVectorField_def, potentialVectorField_def, neg_mul]]
  exact ⟨fun ht ↦ ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ht,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ht⟩,
    fun ⟨h1, h2⟩ ↦ h1.prodMk h2⟩

/-- Matrix-vector ODE characterization of `IsFirstOrderHarmonicSol` via `oscSystemMatrix`. -/
theorem isFirstOrderHarmonicSol_iff_matrix {ω : ℝ} {qp : ℝ → ℝ × ℝ} :
    IsFirstOrderHarmonicSol ω qp ↔ ∀ t : ℝ,
      HasDerivAt (fun s ↦ (qp s).1) ((oscSystemMatrix ω *ᵥ ![(qp t).1, (qp t).2]) 0) t ∧
      HasDerivAt (fun s ↦ (qp s).2) ((oscSystemMatrix ω *ᵥ ![(qp t).1, (qp t).2]) 1) t := by
  rw [isFirstOrderHarmonicSol_iff]; exact forall_congr' fun _ ↦ by rw [oscSystemMatrix_mulVec]; simp

/-- A second-order harmonic oscillator solution $y$ induces $(\omega y, \dot{y})$. -/
theorem isFirstOrderHarmonicSol_of_secondOrder {ω : ℝ} {y : ℝ → ℝ}
    (hy : IsSecondOrderHarmonicSol ω y) :
    IsFirstOrderHarmonicSol ω (fun t ↦ (ω * y t, deriv y t)) := by
  refine isFirstOrderHarmonicSol_iff.mpr fun t ↦
    ⟨by simpa using (hy.1 t).hasDerivAt.const_mul ω, ?_⟩
  convert hy.2 t using 1; ring

/-- When $\omega \ne 0$, a first-order solution $(\omega y, p)$ gives $y$ with $\dot{y} = p$. -/
theorem isSecondOrderHarmonicSol_of_firstOrder {ω : ℝ} (hω : ω ≠ 0) {y p : ℝ → ℝ}
    (hqp : IsFirstOrderHarmonicSol ω (fun t ↦ (ω * y t, p t))) :
    IsSecondOrderHarmonicSol ω y ∧ ∀ t : ℝ, p t = deriv y t := by
  rw [isFirstOrderHarmonicSol_iff] at hqp
  have hderiv : ∀ t : ℝ, HasDerivAt y (p t) t := fun t ↦ by
    have h1 := ((hqp t).1).const_mul ω⁻¹
    rwa [show (fun s ↦ ω⁻¹ * (ω * y s)) = y from funext fun _ ↦ by field_simp,
      show ω⁻¹ * (ω * p t) = p t by field_simp] at h1
  have hp_eq : p = deriv y := funext fun t ↦ (hderiv t).deriv.symm
  refine ⟨⟨fun t ↦ (hderiv t).differentiableAt, fun t ↦ ?_⟩, fun t ↦ congrFun hp_eq t⟩
  rw [← hp_eq]; convert (hqp t).2 using 1; ring

/-- Equivalence between second-order and first-order solutions for $\omega \ne 0$. -/
theorem isSecondOrderHarmonicSol_iff_firstOrder {ω : ℝ} (hω : ω ≠ 0) (y : ℝ → ℝ) :
    IsSecondOrderHarmonicSol ω y ↔ IsFirstOrderHarmonicSol ω (fun t ↦ (ω * y t, deriv y t)) :=
  ⟨isFirstOrderHarmonicSol_of_secondOrder, fun h ↦ (isSecondOrderHarmonicSol_of_firstOrder hω h).1⟩

/-- Equivalence between second-order and first-order solutions for $\omega > 0$. -/
theorem isSecondOrderHarmonicSol_iff_firstOrder_of_pos {ω : ℝ} (hω : 0 < ω) (y : ℝ → ℝ) :
    IsSecondOrderHarmonicSol ω y ↔ IsFirstOrderHarmonicSol ω (fun t ↦ (ω * y t, deriv y t)) :=
  isSecondOrderHarmonicSol_iff_firstOrder hω.ne' y

/-- Exact planar rotation flow matrix $\mathbf{O}(z)$ of the harmonic oscillator. -/
noncomputable def exactOscillatorFlow (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := rotationMatrix2 z
lemma exactOscillatorFlow_def (z : ℝ) : exactOscillatorFlow z = rotationMatrix2 z := rfl
@[simp, grind =] lemma exactOscillatorFlow_apply_zero_zero (z : ℝ) :
    exactOscillatorFlow z 0 0 = Real.cos z := rfl
@[simp, grind =] lemma exactOscillatorFlow_apply_zero_one (z : ℝ) :
    exactOscillatorFlow z 0 1 = Real.sin z := rfl
@[simp, grind =] lemma exactOscillatorFlow_apply_one_zero (z : ℝ) :
    exactOscillatorFlow z 1 0 = -Real.sin z := rfl
@[simp, grind =] lemma exactOscillatorFlow_apply_one_one (z : ℝ) :
    exactOscillatorFlow z 1 1 = Real.cos z := rfl

/-- Unit determinant of `exactOscillatorFlow`. -/
@[simp, grind =] theorem det_exactOscillatorFlow (z : ℝ) : (exactOscillatorFlow z).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [exactOscillatorFlow_apply_zero_zero, exactOscillatorFlow_apply_zero_one,
    exactOscillatorFlow_apply_one_zero, exactOscillatorFlow_apply_one_one, mul_neg,
    sub_neg_eq_add, ← sq]
  exact Real.cos_sq_add_sin_sq z

/-- Identity value $\mathbf{O}(0) = I_2$ of `exactOscillatorFlow`. -/
@[simp, grind =] theorem exactOscillatorFlow_zero : exactOscillatorFlow 0 = 1 :=
  matrix_ext_fin_two (by simp) (by simp) (by simp) (by simp)

/-- Group composition law $\mathbf{O}(z_1 + z_2) = \mathbf{O}(z_1)\mathbf{O}(z_2)$. -/
theorem exactOscillatorFlow_add (z₁ z₂ : ℝ) :
    exactOscillatorFlow (z₁ + z₂) = exactOscillatorFlow z₁ * exactOscillatorFlow z₂ := by
  refine matrix_ext_fin_two ?_ ?_ ?_ ?_ <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      exactOscillatorFlow_apply_zero_zero, exactOscillatorFlow_apply_zero_one,
      exactOscillatorFlow_apply_one_zero, exactOscillatorFlow_apply_one_one,
      Real.cos_add, Real.sin_add]; ring

/-- Exact trajectory $\mathbf{O}(\omega t)(q_0, p_0)^\top$ solves `IsFirstOrderHarmonicSol`. -/
theorem isFirstOrderHarmonicSol_exactOscillatorFlow (ω q₀ p₀ : ℝ) :
    let sol := fun t : ℝ ↦ ((exactOscillatorFlow (ω * t) *ᵥ ![q₀, p₀]) 0,
      (exactOscillatorFlow (ω * t) *ᵥ ![q₀, p₀]) 1)
    IsFirstOrderHarmonicSol ω sol ∧ sol 0 = (q₀, p₀) := by
  intro sol
  have hsol : ∀ t : ℝ, sol t = (Real.cos (ω * t) * q₀ + Real.sin (ω * t) * p₀,
      -Real.sin (ω * t) * q₀ + Real.cos (ω * t) * p₀) := fun t ↦ by
    ext <;> simp [sol, Matrix.mulVec, dotProduct]
  refine ⟨isFirstOrderHarmonicSol_iff.mpr fun t ↦ ?_, by simp [hsol]⟩
  have hωt : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hωt
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hωt
  refine ⟨?_, ?_⟩
  · rw [show (fun s ↦ (sol s).1) = fun s ↦ Real.cos (ω * s) * q₀ + Real.sin (ω * s) * p₀ from
      funext fun s ↦ by rw [hsol s], hsol t]
    convert (hcos.mul_const q₀).add (hsin.mul_const p₀) using 1; ring
  · rw [show (fun s ↦ (sol s).2) = fun s ↦ -Real.sin (ω * s) * q₀ + Real.cos (ω * s) * p₀ from
      funext fun s ↦ by rw [hsol s], hsol t]
    convert (hsin.neg.mul_const q₀).add (hcos.mul_const p₀) using 1; ring

/-- Uniqueness of solutions to the first-order harmonic oscillator initial-value problem. -/
theorem eq_exactOscillatorFlow_of_isFirstOrderHarmonicSol {ω q₀ p₀ : ℝ} {qp : ℝ → ℝ × ℝ}
    (hqp : IsFirstOrderHarmonicSol ω qp) (h0 : qp 0 = (q₀, p₀)) (t : ℝ) :
    qp t = ((exactOscillatorFlow (ω * t) *ᵥ ![q₀, p₀]) 0,
            (exactOscillatorFlow (ω * t) *ᵥ ![q₀, p₀]) 1) := by
  obtain ⟨hex, hex0⟩ := isFirstOrderHarmonicSol_exactOscillatorFlow ω q₀ p₀
  rw [isFirstOrderHarmonicSol_iff] at hqp hex
  let sol : ℝ → ℝ × ℝ := fun s ↦
    ((exactOscillatorFlow (ω * s) *ᵥ ![q₀, p₀]) 0, (exactOscillatorFlow (ω * s) *ᵥ ![q₀, p₀]) 1)
  let dq : ℝ → ℝ := fun s ↦ (qp s).1 - (sol s).1
  let dp : ℝ → ℝ := fun s ↦ (qp s).2 - (sol s).2
  have hdq : ∀ s, HasDerivAt dq (ω * dp s) s := fun s ↦ by
    convert (hqp s).1.sub (hex s).1 using 1; dsimp [dp]; ring
  have hdp : ∀ s, HasDerivAt dp (-ω * dq s) s := fun s ↦ by
    convert (hqp s).2.sub (hex s).2 using 1; dsimp [dq]; ring
  have hE : ∀ s, HasDerivAt (fun r ↦ dq r ^ 2 + dp r ^ 2) 0 s := fun s ↦ by
    convert ((hdq s).pow 2).add ((hdp s).pow 2) using 1; ring
  have hEt : dq t ^ 2 + dp t ^ 2 = 0 :=
    (is_const_of_deriv_eq_zero (fun s ↦ (hE s).differentiableAt) (fun s ↦ (hE s).deriv) t 0).trans
      (by simp [dq, dp, h0, show sol 0 = (q₀, p₀) from hex0])
  have h1 : dq t ^ 2 = 0 := by nlinarith [sq_nonneg (dq t), sq_nonneg (dp t)]
  have h2 : dp t ^ 2 = 0 := by nlinarith [sq_nonneg (dq t), sq_nonneg (dp t)]
  exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)) (sub_eq_zero.mp (sq_eq_zero_iff.mp h2))

/-- Column-vector form of exact harmonic oscillator solution uniqueness at step size $h$. -/
theorem mulVec_eq_exactOscillatorFlow_of_isFirstOrderHarmonicSol {ω q₀ p₀ : ℝ}
    {qp : ℝ → ℝ × ℝ} (hqp : IsFirstOrderHarmonicSol ω qp) (h0 : qp 0 = (q₀, p₀)) (h : ℝ) :
    ![(qp h).1, (qp h).2] = exactOscillatorFlow (ω * h) *ᵥ ![q₀, p₀] := by
  have heq := eq_exactOscillatorFlow_of_isFirstOrderHarmonicSol hqp h0 h
  exact vec_ext_fin_two (by simp [heq]) (by simp [heq])

/-- Exact evaluation $[P, [K, P]](q, p) = (0, 2 \omega^3 q)$ on the harmonic oscillator. -/
theorem forceGradientVectorField_harmonicOscillator (ω q p : ℝ) :
    forceGradientVectorField (ω • ContinuousLinearMap.id ℝ ℝ) (fun x ↦ ω * x) (q, p) =
      (0, 2 * ω ^ 3 * q) := by
  have hgrad : ContDiff ℝ 2 (fun x : ℝ ↦ ω * x) := contDiff_const.mul contDiff_id
  have hfd : fderiv ℝ (fun x : ℝ ↦ ω * x) q = ω • ContinuousLinearMap.id ℝ ℝ := by
    have hd : HasDerivAt (fun x : ℝ ↦ ω * x) ω q := by simpa using (hasDerivAt_id q).const_mul ω
    ext; simp [hd.hasFDerivAt.fderiv]
  rw [forceGradientVectorField_eq _ hgrad (q, p), hfd]
  ext <;> simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring

end HarmonicOscillator

/-! ### 2. Bridge from Force-Gradient and Hessian-Free Integrators to $\mathbf{K}(z)$ -/

section IntegratorBridge

/-- Polynomial stability matrix $\mathbf{K}(X)$ for a list of `ForceGradientStage`s. -/
noncomputable def oscStabilityMatrixPoly (stages : List ForceGradientStage) :
    Matrix (Fin 2) (Fin 2) (Polynomial ℝ) :=
  stabilityMatrixPoly (stages.map ForceGradientStage.toTriple)
lemma oscStabilityMatrixPoly_def (stages : List ForceGradientStage) :
    oscStabilityMatrixPoly stages = stabilityMatrixPoly (stages.map ForceGradientStage.toTriple) :=
  rfl
@[simp, grind =] lemma oscStabilityMatrixPoly_nil : oscStabilityMatrixPoly [] = 1 := by
  rw [oscStabilityMatrixPoly_def, List.map_nil, stabilityMatrixPoly_nil]
@[simp, grind =] lemma oscStabilityMatrixPoly_cons (st : ForceGradientStage)
    (stages : List ForceGradientStage) : oscStabilityMatrixPoly (st :: stages) =
      oscStabilityMatrixPoly stages * stabilityStageMatPoly st.toTriple := by
  rw [oscStabilityMatrixPoly_def, List.map_cons, stabilityMatrixPoly_cons,
    oscStabilityMatrixPoly_def]
lemma oscStabilityMatrixPoly_append (s₁ s₂ : List ForceGradientStage) :
    oscStabilityMatrixPoly (s₁ ++ s₂) = oscStabilityMatrixPoly s₂ * oscStabilityMatrixPoly s₁ := by
  rw [oscStabilityMatrixPoly_def, List.map_append, stabilityMatrixPoly_append,
    oscStabilityMatrixPoly_def, oscStabilityMatrixPoly_def]

/-- Evaluated real stability matrix $\mathbf{K}(z)$ of `stages` at $z = \omega h$. -/
noncomputable def oscStabilityMatrix (stages : List ForceGradientStage) (z : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := stabilityMatrix (stages.map ForceGradientStage.toTriple) z
lemma oscStabilityMatrix_def (stages : List ForceGradientStage) (z : ℝ) :
    oscStabilityMatrix stages z = stabilityMatrix (stages.map ForceGradientStage.toTriple) z := rfl
@[simp, grind =] lemma oscStabilityMatrix_apply (stages : List ForceGradientStage) (z : ℝ)
    (i j : Fin 2) : oscStabilityMatrix stages z i j = (oscStabilityMatrixPoly stages i j).eval z :=
  by rw [oscStabilityMatrix_def, stabilityMatrix_apply, oscStabilityMatrixPoly_def]

/-- Stage-product formula $\mathbf{K}(z) = \prod_{\ell=1}^s B_{s+1-\ell}(z)A_{s+1-\ell}(z)$. -/
theorem oscStabilityMatrix_eq_prod (stages : List ForceGradientStage) (z : ℝ) :
    oscStabilityMatrix stages z = (stages.reverse.map fun st ↦
      (stabilityFGMatPoly st.b st.c).map (Polynomial.eval z) *
        (stabilityPosMatPoly st.a).map (Polynomial.eval z)).prod := by
  have hpoly : oscStabilityMatrixPoly stages = (stages.reverse.map fun st ↦
      stabilityFGMatPoly st.b st.c * stabilityPosMatPoly st.a).prod := by
    induction stages with
    | nil => simp
    | cons st rest ih =>
      rw [oscStabilityMatrixPoly_cons, ih, List.reverse_cons, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton, stabilityStageMatPoly_def]; rfl
  have hev : ∀ l : List (Matrix (Fin 2) (Fin 2) (Polynomial ℝ)),
      l.prod.map (Polynomial.eval z) = (l.map fun M ↦ M.map (Polynomial.eval z)).prod := by
    intro l; induction l with
    | nil => exact matrix_ext_fin_two (by simp) (by simp) (by simp) (by simp)
    | cons A l ih =>
      simp only [List.prod_cons, List.map_cons, ← ih]
      exact Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [oscStabilityMatrix_def, stabilityMatrix_def, ← oscStabilityMatrixPoly_def, hpoly, hev,
    List.map_map]
  exact congrArg List.prod (List.map_congr_left fun st _ ↦
    Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- Indexed `Fin stages.length` product formula for $\mathbf{K}(z)$. -/
theorem oscStabilityMatrix_eq_ofFn_prod (stages : List ForceGradientStage) (z : ℝ) :
    oscStabilityMatrix stages z = (List.ofFn fun l : Fin stages.length ↦
      let st := stages[stages.length - 1 - l.1]
      (stabilityFGMatPoly st.b st.c).map (Polynomial.eval z) *
        (stabilityPosMatPoly st.a).map (Polynomial.eval z)).prod := by
  rw [oscStabilityMatrix_eq_prod]
  exact congrArg List.prod (List.ext_getElem (by simp) fun i _ _ ↦ by simp [List.getElem_reverse])

/-- Action of `positionUpdate` on the harmonic oscillator matches `stabilityPosMatPoly a`. -/
theorem positionUpdate_harmonicOscillator (ω a h q p : ℝ) :
    let res := positionUpdate (ω • ContinuousLinearMap.id ℝ ℝ) (a * h) (q, p)
    ![res.1, res.2] = (stabilityPosMatPoly a).map (Polynomial.eval (ω * h)) *ᵥ ![q, p] := by
  refine vec_ext_fin_two ?_ ?_ <;>
  · simp only [positionUpdate_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.map_apply,
      stabilityPosMatPoly_apply_zero_zero, stabilityPosMatPoly_apply_zero_one,
      stabilityPosMatPoly_apply_one_zero, stabilityPosMatPoly_apply_one_one, Polynomial.eval_zero,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]; ring

/-- Action of `forceGradientStep` on the harmonic oscillator matches `stabilityFGMatPoly b c`. -/
theorem forceGradientStep_harmonicOscillator (ω b c h q p : ℝ) :
    let res := forceGradientStep (ω • ContinuousLinearMap.id ℝ ℝ) (fun x ↦ ω * x) b c h (q, p)
    ![res.1, res.2] = (stabilityFGMatPoly b c).map (Polynomial.eval (ω * h)) *ᵥ ![q, p] := by
  have hfd : fderiv ℝ (fun x : ℝ ↦ ω * x) q = ω • ContinuousLinearMap.id ℝ ℝ := by
    have hd : HasDerivAt (fun x : ℝ ↦ ω * x) ω q := by simpa using (hasDerivAt_id q).const_mul ω
    ext; simp [hd.hasFDerivAt.fderiv]
  refine vec_ext_fin_two ?_ ?_ <;>
  · simp only [forceGradientStep_def, hfd, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.map_apply,
      stabilityFGMatPoly_apply_zero_zero, stabilityFGMatPoly_apply_zero_one,
      stabilityFGMatPoly_apply_one_zero, stabilityFGMatPoly_apply_one_one, Polynomial.eval_zero,
      Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring

/-- Applying `forceGradientIntegrator` to the harmonic oscillator yields $\mathbf{K}(\omega h)$. -/
theorem forceGradientIntegrator_harmonicOscillator (ω : ℝ) (stages : List ForceGradientStage)
    (h q₀ p₀ : ℝ) :
    let res := forceGradientIntegrator (ω • ContinuousLinearMap.id ℝ ℝ) (fun q ↦ ω * q)
      stages h (q₀, p₀)
    ![res.1, res.2] = oscStabilityMatrix stages (ω * h) *ᵥ ![q₀, p₀] := by
  induction stages generalizing q₀ p₀ with
  | nil => simp [oscStabilityMatrix_def, stabilityMatrix_def]
  | cons st rest ih =>
    rw [forceGradientIntegrator_cons]
    let z₁ := positionUpdate (ω • ContinuousLinearMap.id ℝ ℝ) (st.a * h) (q₀, p₀)
    let z₂ := forceGradientStep (ω • ContinuousLinearMap.id ℝ ℝ) (fun q ↦ ω * q) st.b st.c h z₁
    change ![ (forceGradientIntegrator (ω • ContinuousLinearMap.id ℝ ℝ) (fun q ↦ ω * q)
      rest h z₂).1, (forceGradientIntegrator (ω • ContinuousLinearMap.id ℝ ℝ) (fun q ↦ ω * q)
      rest h z₂).2 ] = _
    rw [ih z₂.1 z₂.2, forceGradientStep_harmonicOscillator ω st.b st.c h z₁.1 z₁.2,
      positionUpdate_harmonicOscillator ω st.a h q₀ p₀, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1; symm
    rw [oscStabilityMatrix_def, stabilityMatrix_def, List.map_cons, stabilityMatrixPoly_cons,
      stabilityStageMatPoly_def, oscStabilityMatrix_def, stabilityMatrix_def]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Polynomial.eval_add,
      Polynomial.eval_mul, ForceGradientStage.toTriple_def]; ring

/-- Applying `hessianFreeIntegrator` to the harmonic oscillator yields $\mathbf{K}(\omega h)$. -/
theorem hessianFreeIntegrator_harmonicOscillator (ω : ℝ) {stages : List ForceGradientStage}
    (hstages : ∀ st ∈ stages, st.b ≠ 0 ∨ st.c = 0) (h q₀ p₀ : ℝ) :
    let res := hessianFreeIntegrator (ω • ContinuousLinearMap.id ℝ ℝ) (fun q ↦ ω * q)
      stages h (q₀, p₀)
    ![res.1, res.2] = oscStabilityMatrix stages (ω * h) *ᵥ ![q₀, p₀] := by
  have heq := hessianFreeIntegrator_eq_forceGradientIntegrator_of_linear
    (ω • ContinuousLinearMap.id ℝ ℝ) (ω • ContinuousLinearMap.id ℝ ℝ) hstages h (q₀, p₀)
  have hfn : (fun q : ℝ ↦ (ω • ContinuousLinearMap.id ℝ ℝ) q) = fun q ↦ ω * q :=
    funext fun _ ↦ by simp
  dsimp only; rw [← hfn, heq]
  simpa [hfn] using forceGradientIntegrator_harmonicOscillator ω stages h q₀ p₀

/-- Agreement of `hessianFreeIntegrator` and `forceGradientIntegrator` on the oscillator. -/
theorem hessianFreeIntegrator_eq_forceGradientIntegrator_harmonicOscillator (ω : ℝ)
    {stages : List ForceGradientStage} (hstages : ∀ st ∈ stages, st.b ≠ 0 ∨ st.c = 0)
    (h : ℝ) (z : ℝ × ℝ) :
    hessianFreeIntegrator (ω • ContinuousLinearMap.id ℝ ℝ) (fun q ↦ ω * q) stages h z =
      forceGradientIntegrator (ω • ContinuousLinearMap.id ℝ ℝ) (fun q ↦ ω * q) stages h z := by
  have hvec := (hessianFreeIntegrator_harmonicOscillator ω hstages h z.1 z.2).trans
    (forceGradientIntegrator_harmonicOscillator ω stages h z.1 z.2).symm
  exact Prod.ext (congrFun hvec 0) (congrFun hvec 1)

end IntegratorBridge

/-! ### 3. Stability Polynomial, Self-Adjoint Parity, Homogeneity, and Consistency -/

section StabilityPolynomialStructure

/-- Stability polynomial $\mathfrak{p}(X) = \frac{1}{2}\mathrm{tr}(\mathbf{K}(X))$ of `stages`. -/
noncomputable def oscStabilityPoly (stages : List ForceGradientStage) : Polynomial ℝ :=
  stabilityPoly (stages.map ForceGradientStage.toTriple)
lemma oscStabilityPoly_def (stages : List ForceGradientStage) :
    oscStabilityPoly stages = stabilityPoly (stages.map ForceGradientStage.toTriple) := rfl

/-- Evaluation of `oscStabilityPoly` equals half the matrix trace of `oscStabilityMatrix`. -/
theorem oscStabilityPoly_eval_eq_half_trace (stages : List ForceGradientStage) (z : ℝ) :
    (oscStabilityPoly stages).eval z =
      (1 / 2 : ℝ) * Matrix.trace (oscStabilityMatrix stages z) := by
  rw [oscStabilityPoly_def, stabilityPoly_def, oscStabilityMatrix_def]
  simp only [Polynomial.eval_smul, Polynomial.eval_add, smul_eq_mul, stabilityMatrix_apply,
    Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

/-- Every stability matrix $\mathbf{K}(z)$ has determinant $1$. -/
@[simp, grind =] theorem det_oscStabilityMatrix (stages : List ForceGradientStage) (z : ℝ) :
    (oscStabilityMatrix stages z).det = 1 :=
  det_stabilityMatrix (stages.map ForceGradientStage.toTriple) z

/-- Reflection identity $\mathrm{diag}(1,-1)\mathbf{K}(z)\mathrm{diag}(1,-1) = \mathbf{K}(-z)$. -/
theorem conj_oscStabilityMatrix_neg (stages : List ForceGradientStage) (z : ℝ) :
    reflectSignMatrix * oscStabilityMatrix stages z * reflectSignMatrix =
      oscStabilityMatrix stages (-z) :=
  conj_stabilityMatrix_neg (stages.map ForceGradientStage.toTriple) z

/-- Identity value $\mathbf{K}(0) = I_2$ of the stability matrix. -/
@[simp, grind =] theorem oscStabilityMatrix_zero (stages : List ForceGradientStage) :
    oscStabilityMatrix stages 0 = 1 := stabilityMatrix_zero (stages.map ForceGradientStage.toTriple)

/-- Equivalence between `IsConsistentStages` and `IsConsistentStageTriples`. -/
theorem isConsistentStages_iff_triples {stages : List ForceGradientStage} :
    IsConsistentStages stages ↔ IsConsistentStageTriples (stages.map ForceGradientStage.toTriple) :=
  by rw [isConsistentStages_iff, isConsistentStageTriples_iff, List.map_map, List.map_map]; rfl

private lemma getElem_congr_idx {α : Type*} (l : List α) {j k : ℕ}
    (hj : j < l.length) (hk : k < l.length) (heq : j = k) : l[j] = l[k] :=
  Option.some.inj (by rw [← List.getElem?_eq_getElem hj, ← List.getElem?_eq_getElem hk, heq])

private lemma list_reverse_map_eq_iff {α β : Type*} (L : List α) (f : α → β) :
    (L.map f).reverse = L.map f ↔
      ∀ (i : ℕ) (hi : i < L.length), f L[i] = f (L[L.length - 1 - i]'(by omega)) := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ List.ext_getElem (by simp) fun i _ h2 ↦ ?_⟩
  · have hget := congrArg (·[i]?) h
    rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem (by simpa using hi),
      Option.some.injEq, List.getElem_reverse] at hget
    simpa using hget.symm
  · simpa using (h i (by simpa using h2)).symm

/-- Equivalence between `IsVelocitySymmetric` and `IsVelocitySymmetricTriples` ($s \ge 1$). -/
theorem isVelocitySymmetric_iff_triples {stages : List ForceGradientStage}
    (hs : 1 ≤ stages.length) : IsVelocitySymmetric stages ↔
      IsVelocitySymmetricTriples (stages.map ForceGradientStage.toTriple) := by
  cases stages with
  | nil => simp at hs
  | cons st₀ rest =>
    rw [isVelocitySymmetric_iff, List.map_cons, isVelocitySymmetricTriples_cons,
      ← List.map_cons, List.map_map, List.map_map]
    have ha0 : (∀ h0 : 0 < (st₀ :: rest).length, (st₀ :: rest)[0].a = 0) ↔ st₀.toTriple.1 = 0 :=
      ⟨fun h ↦ h (by simp), fun h _ ↦ h⟩
    have ha : (∀ (i : ℕ) (hi : i + 1 < (st₀ :: rest).length),
        (st₀ :: rest)[i + 1].a = (st₀ :: rest)[(st₀ :: rest).length - 1 - i].a) ↔
        (rest.map ((·.1) ∘ ForceGradientStage.toTriple)).reverse =
          rest.map ((·.1) ∘ ForceGradientStage.toTriple) := by
      rw [list_reverse_map_eq_iff]
      have hstep : ∀ (i : ℕ) (hi : i < rest.length),
          (st₀ :: rest)[(st₀ :: rest).length - 1 - i]'(by
            simp only [List.length_cons]; omega) = rest[rest.length - 1 - i]'(by omega) :=
        fun i hi ↦ (getElem_congr_idx (st₀ :: rest) (k := (rest.length - 1 - i) + 1)
          (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega)).trans (List.getElem_cons_succ ..)
      exact ⟨fun h i hi ↦ by
          have heq := h i (by simp only [List.length_cons]; omega)
          rwa [List.getElem_cons_succ, hstep i hi] at heq,
        fun h i hi ↦ by
          have hi' : i < rest.length := by simp only [List.length_cons] at hi; omega
          rw [List.getElem_cons_succ, hstep i hi']; exact h i hi'⟩
    have hbc : (∀ i : Fin (st₀ :: rest).length,
        (st₀ :: rest)[i].b = (st₀ :: rest)[(st₀ :: rest).length - 1 - i.1].b ∧
        (st₀ :: rest)[i].c = (st₀ :: rest)[(st₀ :: rest).length - 1 - i.1].c) ↔
        ((st₀ :: rest).map ((·.2) ∘ ForceGradientStage.toTriple)).reverse =
          (st₀ :: rest).map ((·.2) ∘ ForceGradientStage.toTriple) := by
      rw [list_reverse_map_eq_iff]
      exact ⟨fun h i hi ↦ Prod.ext (h ⟨i, hi⟩).1 (h ⟨i, hi⟩).2,
        fun h i ↦ ⟨congrArg Prod.fst (h i.1 i.2), congrArg Prod.snd (h i.1 i.2)⟩⟩
    rw [ha0, ha, hbc]; exact and_congr_right fun _ ↦ and_comm

/-- Equivalence between `IsPositionSymmetric` and `IsPositionSymmetricTriples` ($s \ge 1$). -/
theorem isPositionSymmetric_iff_triples {stages : List ForceGradientStage}
    (hs : 1 ≤ stages.length) : IsPositionSymmetric stages ↔
      IsPositionSymmetricTriples (stages.map ForceGradientStage.toTriple) := by
  rcases List.eq_nil_or_concat stages with rfl | ⟨init, stLast, rfl⟩
  · simp at hs
  · rw [List.concat_eq_append, isPositionSymmetric_iff, List.map_append, List.map_singleton,
      isPositionSymmetricTriples_append_singleton,
      ← @List.map_singleton _ _ ForceGradientStage.toTriple stLast, ← List.map_append,
      List.map_map, List.map_map]
    have hlast : (∀ h0 : 0 < (init ++ [stLast]).length,
        (init ++ [stLast])[(init ++ [stLast]).length - 1].b = 0 ∧
        (init ++ [stLast])[(init ++ [stLast]).length - 1].c = 0) ↔ stLast.toTriple.2 = (0, 0) := by
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
        List.getElem_append_right (le_refl init.length), Nat.sub_self, List.getElem_singleton]
      exact ⟨fun h ↦ Prod.ext (h (by simp)).1 (h (by simp)).2,
        fun h _ ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
    have ha : (∀ i : Fin (init ++ [stLast]).length,
        (init ++ [stLast])[i].a = (init ++ [stLast])[(init ++ [stLast]).length - 1 - i.1].a) ↔
        ((init ++ [stLast]).map ((·.1) ∘ ForceGradientStage.toTriple)).reverse =
          (init ++ [stLast]).map ((·.1) ∘ ForceGradientStage.toTriple) := by
      rw [list_reverse_map_eq_iff]; exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩
    have hbc : (∀ (i : ℕ) (hi : i + 1 < (init ++ [stLast]).length),
        (init ++ [stLast])[i].b = (init ++ [stLast])[(init ++ [stLast]).length - 2 - i].b ∧
        (init ++ [stLast])[i].c = (init ++ [stLast])[(init ++ [stLast]).length - 2 - i].c) ↔
        (init.map ((·.2) ∘ ForceGradientStage.toTriple)).reverse =
          init.map ((·.2) ∘ ForceGradientStage.toTriple) := by
      rw [list_reverse_map_eq_iff]
      have hstep : ∀ (i : ℕ) (hi : i < init.length),
          (init ++ [stLast])[i]'(by
            simp only [List.length_append, List.length_singleton]; omega) = init[i] ∧
          (init ++ [stLast])[(init ++ [stLast]).length - 2 - i]'(by
            simp only [List.length_append, List.length_singleton]; omega) =
            init[init.length - 1 - i]'(by omega) := fun i hi ↦
        ⟨List.getElem_append_left hi, (List.getElem_append_left (by
          simp only [List.length_append, List.length_singleton]; omega)).trans
          (getElem_congr_idx init
            (by simp only [List.length_append, List.length_singleton]; omega) (by omega)
            (by simp only [List.length_append, List.length_singleton]; omega))⟩
      exact ⟨fun h i hi ↦ by
          obtain ⟨hb, hc⟩ := h i (by simp only [List.length_append, List.length_singleton]; omega)
          rw [(hstep i hi).1, (hstep i hi).2] at hb hc; exact Prod.ext hb hc,
        fun h i hi ↦ by
          have hi' : i < init.length := by
            simp only [List.length_append, List.length_singleton] at hi; omega
          rw [(hstep i hi').1, (hstep i hi').2]
          exact ⟨congrArg Prod.fst (h i hi'), congrArg Prod.snd (h i hi')⟩⟩
    rw [hlast, ha, hbc]

/-- Equivalence between `IsSelfAdjointStages` and `IsSelfAdjointStageTriples` ($s \ge 1$). -/
theorem isSelfAdjointStages_iff_triples {stages : List ForceGradientStage}
    (hs : 1 ≤ stages.length) : IsSelfAdjointStages stages ↔
      IsSelfAdjointStageTriples (stages.map ForceGradientStage.toTriple) := by
  rw [isSelfAdjointStages_iff, isSelfAdjointStageTriples_iff,
    isVelocitySymmetric_iff_triples hs, isPositionSymmetric_iff_triples hs]

private lemma oscStabilityPoly_nil : oscStabilityPoly [] = 1 := by
  rw [oscStabilityPoly_def, List.map_nil, stabilityPoly_def, stabilityMatrixPoly_nil]
  simp only [Matrix.one_apply_eq]; rw [← two_smul ℝ (1 : Polynomial ℝ), smul_smul]; norm_num

/-- Diagonal entries of `oscStabilityMatrixPoly` equal `oscStabilityPoly` when self-adjoint. -/
theorem oscStabilityMatrixPoly_diag_eq {stages : List ForceGradientStage}
    (hsym : IsSelfAdjointStages stages) :
    oscStabilityMatrixPoly stages 0 0 = oscStabilityPoly stages ∧
      oscStabilityMatrixPoly stages 1 1 = oscStabilityPoly stages := by
  cases stages with
  | nil => simp [oscStabilityPoly_nil]
  | cons _ _ =>
    exact stabilityMatrixPoly_diag_eq ((isSelfAdjointStages_iff_triples (by simp)).mp hsym)

/-- Real diagonal equality $K_{0,0}(z) = K_{1,1}(z) = \mathfrak{p}(z)$ for self-adjoint stages. -/
theorem oscStabilityMatrix_diag_eq {stages : List ForceGradientStage}
    (hsym : IsSelfAdjointStages stages) (z : ℝ) :
    oscStabilityMatrix stages z 0 0 = (oscStabilityPoly stages).eval z ∧
      oscStabilityMatrix stages z 1 1 = (oscStabilityPoly stages).eval z := by
  obtain ⟨h00, h11⟩ := oscStabilityMatrixPoly_diag_eq hsym
  simp [oscStabilityMatrix_apply, h00, h11]

/-- Self-adjoint matrix form of $\mathbf{K}(z)$. -/
theorem oscStabilityMatrix_eq_of_selfAdjoint {stages : List ForceGradientStage}
    (hsym : IsSelfAdjointStages stages) (z : ℝ) :
    oscStabilityMatrix stages z = Matrix.of fun i j ↦
      if i = j then (oscStabilityPoly stages).eval z
      else if i = 0 then oscStabilityMatrix stages z 0 1
      else oscStabilityMatrix stages z 1 0 := by
  obtain ⟨h00, h11⟩ := oscStabilityMatrix_diag_eq hsym z
  exact matrix_ext_fin_two (by simp [← h00]) (by simp) (by simp) (by simp [← h11])

/-- Evenness $\mathfrak{p}(-X) = \mathfrak{p}(X)$ for self-adjoint stages. -/
theorem oscStabilityPoly_comp_neg_X {stages : List ForceGradientStage}
    (hsym : IsSelfAdjointStages stages) :
    (oscStabilityPoly stages).comp (-Polynomial.X) = oscStabilityPoly stages := by
  cases stages with
  | nil => simp [oscStabilityPoly_nil]
  | cons _ _ =>
    exact stabilityPoly_comp_neg_X ((isSelfAdjointStages_iff_triples (by simp)).mp hsym)

/-- Real evenness $\mathfrak{p}(-z) = \mathfrak{p}(z)$ for self-adjoint stages. -/
theorem oscStabilityPoly_eval_neg {stages : List ForceGradientStage}
    (hsym : IsSelfAdjointStages stages) (z : ℝ) :
    (oscStabilityPoly stages).eval (-z) = (oscStabilityPoly stages).eval z := by
  simpa [Polynomial.eval_comp] using congrArg (Polynomial.eval z) (oscStabilityPoly_comp_neg_X hsym)

/-- Vanishing of all odd-degree coefficients of `oscStabilityPoly` for self-adjoint stages. -/
theorem oscStabilityPoly_coeff_odd {stages : List ForceGradientStage}
    (hsym : IsSelfAdjointStages stages) (k : ℕ) :
    (oscStabilityPoly stages).coeff (2 * k + 1) = 0 := by
  cases stages with
  | nil => simp [oscStabilityPoly_nil, Polynomial.coeff_one]
  | cons _ _ =>
    exact stabilityPoly_coeff_odd ((isSelfAdjointStages_iff_triples (by simp)).mp hsym) k

/-- Constant term $\mathfrak{p}(0) = 1$ of `oscStabilityPoly`. -/
theorem oscStabilityPoly_coeff_zero (stages : List ForceGradientStage) :
    (oscStabilityPoly stages).coeff 0 = 1 := by
  have hev := oscStabilityPoly_eval_eq_half_trace stages 0
  rw [oscStabilityMatrix_zero, Matrix.trace_one, Fintype.card_fin] at hev
  rw [Polynomial.coeff_zero_eq_eval_zero, hev]; norm_num

/-- Degree bound $\deg \mathfrak{p} \le 4(s - 1)$ for self-adjoint $s$-stage schemes ($s \ge 1$). -/
theorem natDegree_oscStabilityPoly_le {stages : List ForceGradientStage}
    (hsym : IsSelfAdjointStages stages) (hs : 1 ≤ stages.length) :
    (oscStabilityPoly stages).natDegree ≤ 4 * (stages.length - 1) := by
  simpa [oscStabilityPoly_def] using natDegree_stabilityPoly_le
    ((isSelfAdjointStages_iff_triples hs).mp hsym) (by simpa using hs)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := map_sum (Polynomial.lcoeff ℝ n) f s
private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (z : ℝ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := map_sum (Polynomial.evalRingHom z) f s

/-- Even expansion $\mathfrak{p}(X) = 1 + \sum_{i=1}^{2(s-1)} \bar{p}_i X^{2i}$ ($s \ge 1$). -/
theorem oscStabilityPoly_eq_one_add_sum_even {stages : List ForceGradientStage}
    (hsym : IsSelfAdjointStages stages) (hs : 1 ≤ stages.length) :
    oscStabilityPoly stages = 1 + ∑ i ∈ Finset.Icc 1 (2 * (stages.length - 1)),
      Polynomial.C ((oscStabilityPoly stages).coeff (2 * i)) * Polynomial.X ^ (2 * i) := by
  have hdeg := natDegree_oscStabilityPoly_le hsym hs
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, coeff_finset_sum,
    Polynomial.coeff_C_mul_X_pow]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · by_cases hk0 : k = 0
    · subst hk0; simp only [add_zero, ↓reduceIte]
      rw [Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (by have := (Finset.mem_Icc.mp hx).1; omega),
        add_zero, oscStabilityPoly_coeff_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add]
      by_cases hk_le : k ≤ 2 * (stages.length - 1)
      · rw [Finset.sum_eq_single k (fun _ _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))
          (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hk_le⟩) hmem)]
        simp [two_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero fun b hb ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (by have := (Finset.mem_Icc.mp hb).2; omega)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add,
      oscStabilityPoly_coeff_odd hsym k]
    exact (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm

/-- Evaluated even-degree expansion $\mathfrak{p}(z) = 1 + \sum_{i=1}^{2(s-1)} \bar{p}_i z^{2i}$. -/
theorem oscStabilityPoly_eval_eq_one_add_sum_even {stages : List ForceGradientStage}
    (hsym : IsSelfAdjointStages stages) (hs : 1 ≤ stages.length) (z : ℝ) :
    (oscStabilityPoly stages).eval z = 1 + ∑ i ∈ Finset.Icc 1 (2 * (stages.length - 1)),
      (oscStabilityPoly stages).coeff (2 * i) * z ^ (2 * i) := by
  conv_lhs => rw [oscStabilityPoly_eq_one_add_sum_even hsym hs]
  simp [eval_finset_sum]

/-- Odd parity $K_{0,1}(-X) = -K_{0,1}(X)$ of the upper-right stability matrix entry. -/
theorem oscStabilityMatrixPoly_zero_one_comp_neg_X (stages : List ForceGradientStage) :
    (oscStabilityMatrixPoly stages 0 1).comp (-Polynomial.X) = -(oscStabilityMatrixPoly stages 0 1)
  := stabilityMatrixPoly_zero_one_comp_neg_X (stages.map ForceGradientStage.toTriple)

/-- Odd parity $K_{1,0}(-X) = -K_{1,0}(X)$ of the lower-left stability matrix entry. -/
theorem oscStabilityMatrixPoly_one_zero_comp_neg_X (stages : List ForceGradientStage) :
    (oscStabilityMatrixPoly stages 1 0).comp (-Polynomial.X) = -(oscStabilityMatrixPoly stages 1 0)
  := stabilityMatrixPoly_one_zero_comp_neg_X (stages.map ForceGradientStage.toTriple)

/-- Real odd parity $K_{0,1}(-z) = -K_{0,1}(z)$. -/
theorem oscStabilityMatrix_zero_one_neg (stages : List ForceGradientStage) (z : ℝ) :
    oscStabilityMatrix stages (-z) 0 1 = -oscStabilityMatrix stages z 0 1 := by
  simpa [oscStabilityMatrix_apply, Polynomial.eval_comp] using
    congrArg (Polynomial.eval z) (oscStabilityMatrixPoly_zero_one_comp_neg_X stages)

/-- Real odd parity $K_{1,0}(-z) = -K_{1,0}(z)$. -/
theorem oscStabilityMatrix_one_zero_neg (stages : List ForceGradientStage) (z : ℝ) :
    oscStabilityMatrix stages (-z) 1 0 = -oscStabilityMatrix stages z 1 0 := by
  simpa [oscStabilityMatrix_apply, Polynomial.eval_comp] using
    congrArg (Polynomial.eval z) (oscStabilityMatrixPoly_one_zero_comp_neg_X stages)

/-- All even-degree coefficients of $K_{0,1}(X)$ vanish. -/
theorem oscStabilityMatrixPoly_zero_one_coeff_even (stages : List ForceGradientStage) (k : ℕ) :
    (oscStabilityMatrixPoly stages 0 1).coeff (2 * k) = 0 :=
  stabilityMatrixPoly_zero_one_coeff_even (stages.map ForceGradientStage.toTriple) k

/-- All even-degree coefficients of $K_{1,0}(X)$ vanish. -/
theorem oscStabilityMatrixPoly_one_zero_coeff_even (stages : List ForceGradientStage) (k : ℕ) :
    (oscStabilityMatrixPoly stages 1 0).coeff (2 * k) = 0 :=
  stabilityMatrixPoly_one_zero_coeff_even (stages.map ForceGradientStage.toTriple) k

/-- Degree bound $\deg K_{0,1} \le 4s - 3$ ($s \ge 1$). -/
theorem natDegree_oscStabilityMatrixPoly_zero_one_le (stages : List ForceGradientStage)
    (hs : 1 ≤ stages.length) :
    (oscStabilityMatrixPoly stages 0 1).natDegree ≤ 4 * stages.length - 3 := by
  simpa [oscStabilityMatrixPoly_def] using
    natDegree_stabilityMatrixPoly_zero_one_le (stages.map ForceGradientStage.toTriple)
      (by simpa using hs)

/-- Degree bound $\deg K_{1,0} \le 4s - 1$ ($s \ge 1$). -/
theorem natDegree_oscStabilityMatrixPoly_one_zero_le (stages : List ForceGradientStage)
    (hs : 1 ≤ stages.length) :
    (oscStabilityMatrixPoly stages 1 0).natDegree ≤ 4 * stages.length - 1 := by
  simpa [oscStabilityMatrixPoly_def] using
    natDegree_stabilityMatrixPoly_one_zero_le (stages.map ForceGradientStage.toTriple)
      (by simpa using hs)

private lemma odd_poly_eq_sum_Icc {p : Polynomial ℝ} {N : ℕ}
    (heven : ∀ k : ℕ, p.coeff (2 * k) = 0) (hdeg : p.natDegree ≤ 2 * N) :
    p = ∑ i ∈ Finset.Icc 1 N, Polynomial.C (p.coeff (2 * i - 1)) * Polynomial.X ^ (2 * i - 1) := by
  ext n
  simp only [coeff_finset_sum, Polynomial.coeff_C_mul_X_pow]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, heven k]
    exact (Finset.sum_eq_zero fun i hi ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (by have := (Finset.mem_Icc.mp hi).1; omega)).symm
  · by_cases hk_le : k + 1 ≤ N
    · rw [Finset.sum_eq_single (k + 1)
        (fun _ _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))
        (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, hk_le⟩) hmem)]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h).symm
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (by have := (Finset.mem_Icc.mp hi).2; omega)]

/-- Odd polynomial expansion $K_{0,1}(X) = \sum_{i=1}^{2s-1} k_i X^{2i-1}$ ($s \ge 1$). -/
theorem oscStabilityMatrixPoly_zero_one_eq_sum_odd (stages : List ForceGradientStage)
    (hs : 1 ≤ stages.length) : oscStabilityMatrixPoly stages 0 1 =
      ∑ i ∈ Finset.Icc 1 (2 * stages.length - 1),
        Polynomial.C ((oscStabilityMatrixPoly stages 0 1).coeff (2 * i - 1)) *
          Polynomial.X ^ (2 * i - 1) :=
  odd_poly_eq_sum_Icc (oscStabilityMatrixPoly_zero_one_coeff_even stages)
    (le_trans (natDegree_oscStabilityMatrixPoly_zero_one_le stages hs) (by omega))

/-- Evaluated odd expansion $K_{0,1}(z) = \sum_{i=1}^{2s-1} k_i z^{2i-1}$ ($s \ge 1$). -/
theorem oscStabilityMatrix_zero_one_eq_sum_odd (stages : List ForceGradientStage)
    (hs : 1 ≤ stages.length) (z : ℝ) : oscStabilityMatrix stages z 0 1 =
      ∑ i ∈ Finset.Icc 1 (2 * stages.length - 1),
        (oscStabilityMatrixPoly stages 0 1).coeff (2 * i - 1) * z ^ (2 * i - 1) := by
  conv_lhs => rw [oscStabilityMatrix_apply, oscStabilityMatrixPoly_zero_one_eq_sum_odd stages hs]
  simp [eval_finset_sum]

/-- Odd polynomial expansion $K_{1,0}(X) = \sum_{i=1}^{2s} \bar{k}_i X^{2i-1}$ ($s \ge 1$). -/
theorem oscStabilityMatrixPoly_one_zero_eq_sum_odd (stages : List ForceGradientStage)
    (hs : 1 ≤ stages.length) : oscStabilityMatrixPoly stages 1 0 =
      ∑ i ∈ Finset.Icc 1 (2 * stages.length),
        Polynomial.C ((oscStabilityMatrixPoly stages 1 0).coeff (2 * i - 1)) *
          Polynomial.X ^ (2 * i - 1) :=
  odd_poly_eq_sum_Icc (oscStabilityMatrixPoly_one_zero_coeff_even stages)
    (le_trans (natDegree_oscStabilityMatrixPoly_one_zero_le stages hs) (by omega))

/-- Evaluated odd expansion $K_{1,0}(z) = \sum_{i=1}^{2s} \bar{k}_i z^{2i-1}$ ($s \ge 1$). -/
theorem oscStabilityMatrix_one_zero_eq_sum_odd (stages : List ForceGradientStage)
    (hs : 1 ≤ stages.length) (z : ℝ) : oscStabilityMatrix stages z 1 0 =
      ∑ i ∈ Finset.Icc 1 (2 * stages.length),
        (oscStabilityMatrixPoly stages 1 0).coeff (2 * i - 1) * z ^ (2 * i - 1) := by
  conv_lhs => rw [oscStabilityMatrix_apply, oscStabilityMatrixPoly_one_zero_eq_sum_odd stages hs]
  simp [eval_finset_sum]

/-- Weighted stage-coefficient scaling $(a, b, c) \mapsto (\mu a, \mu b, \mu^3 c)$. -/
def scaleForceGradientStage (μ : ℝ) (st : ForceGradientStage) : ForceGradientStage :=
  ⟨μ * st.a, μ * st.b, μ ^ 3 * st.c⟩
lemma scaleForceGradientStage_def (μ : ℝ) (st : ForceGradientStage) :
    scaleForceGradientStage μ st = ⟨μ * st.a, μ * st.b, μ ^ 3 * st.c⟩ := rfl

private lemma coeff_comp_C_mul_X (p : Polynomial ℝ) (μ : ℝ) (n : ℕ) :
    (p.comp (Polynomial.C μ * Polynomial.X)).coeff n = μ ^ n * p.coeff n := by
  refine Polynomial.induction_on' p (fun p q hp hq ↦ ?_) (fun k a ↦ ?_)
  · rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  · rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h <;> [subst h; skip] <;> ring

/-- Rescaling all stage weights via `scaleForceGradientStage μ` composes $\mathbf{K}(X)$ with
$\mu X$. -/
theorem oscStabilityMatrixPoly_map_scaleForceGradientStage (μ : ℝ)
    (stages : List ForceGradientStage) (i j : Fin 2) :
    oscStabilityMatrixPoly (stages.map (scaleForceGradientStage μ)) i j =
      (oscStabilityMatrixPoly stages i j).comp (Polynomial.C μ * Polynomial.X) := by
  induction stages generalizing i j with
  | nil =>
    revert i j; exact Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
  | cons st rest ih =>
    rw [List.map_cons, oscStabilityMatrixPoly_cons, oscStabilityMatrixPoly_cons]
    have eval_eq (p q : Polynomial ℝ) (h : ∀ x, p.eval x = q.eval x) : p = q := Polynomial.funext h
    have hstage : ∀ r s : Fin 2,
        stabilityStageMatPoly (scaleForceGradientStage μ st).toTriple r s =
          (stabilityStageMatPoly st.toTriple r s).comp (Polynomial.C μ * Polynomial.X) := by
      refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by simp, eval_eq _ _ fun x ↦ ?_⟩,
        Fin.forall_fin_two.mpr ⟨eval_eq _ _ fun x ↦ ?_, eval_eq _ _ fun x ↦ ?_⟩⟩ <;>
      · simp only [scaleForceGradientStage_def, ForceGradientStage.toTriple_def,
          stabilityStageMatPoly_apply_zero_one, stabilityStageMatPoly_apply_one_zero,
          stabilityStageMatPoly_apply_one_one, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_C,
          Polynomial.eval_X]; ring
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ih, hstage, Polynomial.add_comp,
      Polynomial.mul_comp]

/-- Weighted homogeneity of all coefficients of `oscStabilityPoly` under stage scaling. -/
theorem coeff_oscStabilityPoly_map_scaleForceGradientStage (μ : ℝ)
    (stages : List ForceGradientStage) (n : ℕ) :
    (oscStabilityPoly (stages.map (scaleForceGradientStage μ))).coeff n =
      μ ^ n * (oscStabilityPoly stages).coeff n := by
  rw [show oscStabilityPoly (stages.map (scaleForceGradientStage μ)) =
      (oscStabilityPoly stages).comp (Polynomial.C μ * Polynomial.X) by
    rw [oscStabilityPoly_def, stabilityPoly_def, ← oscStabilityMatrixPoly_def,
      oscStabilityMatrixPoly_map_scaleForceGradientStage,
      oscStabilityMatrixPoly_map_scaleForceGradientStage, ← Polynomial.add_comp,
      ← Polynomial.smul_comp, oscStabilityPoly_def, stabilityPoly_def, oscStabilityMatrixPoly_def],
    coeff_comp_C_mul_X]

/-- Weighted homogeneity of the coefficients of $K_{0,1}(X)$ and $K_{1,0}(X)$ under scaling. -/
theorem coeff_oscStabilityMatrixPoly_offDiag_map_scaleForceGradientStage (μ : ℝ)
    (stages : List ForceGradientStage) (n : ℕ) :
    (oscStabilityMatrixPoly (stages.map (scaleForceGradientStage μ)) 0 1).coeff n =
        μ ^ n * (oscStabilityMatrixPoly stages 0 1).coeff n ∧
      (oscStabilityMatrixPoly (stages.map (scaleForceGradientStage μ)) 1 0).coeff n =
        μ ^ n * (oscStabilityMatrixPoly stages 1 0).coeff n := by
  rw [oscStabilityMatrixPoly_map_scaleForceGradientStage,
    oscStabilityMatrixPoly_map_scaleForceGradientStage, coeff_comp_C_mul_X, coeff_comp_C_mul_X]
  exact ⟨rfl, rfl⟩

/-- Top two odd coefficients $k_{2s-2}, k_{2s-1}$ of $K_{0,1}(X)$ vanish for velocity-symmetric
schemes ($s \ge 2$). -/
theorem coeff_oscStabilityMatrixPoly_zero_one_top_two_odd {stages : List ForceGradientStage}
    (hvel : IsVelocitySymmetric stages) (hs : 2 ≤ stages.length) :
    (oscStabilityMatrixPoly stages 0 1).coeff (4 * stages.length - 5) = 0 ∧
      (oscStabilityMatrixPoly stages 0 1).coeff (4 * stages.length - 3) = 0 := by
  simpa [oscStabilityMatrixPoly_def] using coeff_stabilityMatrixPoly_zero_one_top_two_odd
    ((isVelocitySymmetric_iff_triples (by omega)).mp hvel) (by simpa using hs)

/-- Top two odd coefficients $\bar{k}_{2s-1}, \bar{k}_{2s}$ of $K_{1,0}(X)$ vanish for
position-symmetric schemes ($s \ge 2$). -/
theorem coeff_oscStabilityMatrixPoly_one_zero_top_two_odd {stages : List ForceGradientStage}
    (hpos : IsPositionSymmetric stages) (hs : 2 ≤ stages.length) :
    (oscStabilityMatrixPoly stages 1 0).coeff (4 * stages.length - 3) = 0 ∧
      (oscStabilityMatrixPoly stages 1 0).coeff (4 * stages.length - 1) = 0 := by
  simpa [oscStabilityMatrixPoly_def] using coeff_stabilityMatrixPoly_one_zero_top_two_odd
    ((isPositionSymmetric_iff_triples (by omega)).mp hpos) (by simpa using hs)

private lemma poly_mul_low (p q : Polynomial ℝ) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 ∧
      (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 ∧
      (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  simp only [Polynomial.coeff_mul]
  rw [show Finset.antidiagonal 0 = {(0, 0)} by decide,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
    Finset.sum_singleton, Finset.sum_pair (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  exact ⟨rfl, rfl, by ring⟩

private lemma oscStabilityMatrixPoly_low_coeffs (stages : List ForceGradientStage) :
    (oscStabilityMatrixPoly stages 0 0).coeff 0 = 1 ∧
    (oscStabilityMatrixPoly stages 0 0).coeff 1 = 0 ∧
    (oscStabilityMatrixPoly stages 0 1).coeff 0 = 0 ∧
    (oscStabilityMatrixPoly stages 0 1).coeff 1 = (stages.map (·.a)).sum ∧
    (oscStabilityMatrixPoly stages 1 0).coeff 0 = 0 ∧
    (oscStabilityMatrixPoly stages 1 0).coeff 1 = -(stages.map (·.b)).sum ∧
    (oscStabilityMatrixPoly stages 1 1).coeff 0 = 1 ∧
    (oscStabilityMatrixPoly stages 1 1).coeff 1 = 0 := by
  induction stages using List.reverseRecOn with
  | nil => simp [Polynomial.coeff_one]
  | append_singleton stages st ih =>
    rcases ih with ⟨h00_0, h00_1, h01_0, h01_1, h10_0, h10_1, h11_0, h11_1⟩
    rw [oscStabilityMatrixPoly_append, oscStabilityMatrixPoly_cons, oscStabilityMatrixPoly_nil,
      one_mul, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hS00 := stabilityStageMatPoly_apply_zero_zero st.toTriple
    have hS01 := stabilityStageMatPoly_apply_zero_one st.toTriple
    have hS10 := stabilityStageMatPoly_apply_one_zero st.toTriple
    have hS11 : stabilityStageMatPoly st.toTriple 1 1 =
        stabilityStageMatPoly st.toTriple 1 0 * stabilityStageMatPoly st.toTriple 0 1 + 1 := by
      rw [stabilityStageMatPoly_apply_one_one, hS10, hS01]
    have cS01_0 : (stabilityStageMatPoly st.toTriple 0 1).coeff 0 = 0 := by simp
    have cS01_1 : (stabilityStageMatPoly st.toTriple 0 1).coeff 1 = st.a := by
      simp [ForceGradientStage.toTriple_def]
    have cS10_0 : (stabilityStageMatPoly st.toTriple 1 0).coeff 0 = 0 := by
      rw [hS10, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
        zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
    have cS10_1 : (stabilityStageMatPoly st.toTriple 1 0).coeff 1 = -st.b := by
      rw [hS10, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ForceGradientStage.toTriple_def]; norm_num
    have cS11_0 : (stabilityStageMatPoly st.toTriple 1 1).coeff 0 = 1 := by
      rw [hS11, Polynomial.coeff_add, (poly_mul_low ..).1, cS10_0, cS01_0, Polynomial.coeff_one]
      norm_num
    have cS11_1 : (stabilityStageMatPoly st.toTriple 1 1).coeff 1 = 0 := by
      rw [hS11, Polynomial.coeff_add, (poly_mul_low ..).2.1, cS10_0, cS01_0, Polynomial.coeff_one]
      norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hS00, one_mul, Polynomial.coeff_add,
        (poly_mul_low ..).1, (poly_mul_low ..).2.1, h00_0, h00_1, h01_0, h01_1, h10_0, h10_1,
        h11_0, h11_1, cS01_0, cS01_1, cS10_0, cS10_1, cS11_0, cS11_1] <;> ring

/-- Low-degree Taylor coefficients of $\mathfrak{p}$, $K_{0,1}$, and $K_{1,0}$ for any consistent
scheme. -/
theorem oscStabilityPoly_consistent_low_coeffs {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) :
    (oscStabilityPoly stages).coeff 0 = 1 ∧ (oscStabilityPoly stages).coeff 1 = 0 ∧
      (oscStabilityPoly stages).coeff 2 = -(1 / 2 : ℝ) ∧
      (oscStabilityMatrixPoly stages 0 1).coeff 1 = 1 ∧
      (oscStabilityMatrixPoly stages 1 0).coeff 1 = -1 := by
  obtain ⟨h00_0, h00_1, h01_0, h01_1, h10_0, h10_1, h11_0, h11_1⟩ :=
    oscStabilityMatrixPoly_low_coeffs stages
  rw [isConsistentStages_iff] at hcons; rw [hcons.1] at h01_1; rw [hcons.2] at h10_1
  have hdet := det_stabilityMatrixPoly (stages.map ForceGradientStage.toTriple)
  rw [← oscStabilityMatrixPoly_def, Matrix.det_fin_two] at hdet
  have hc2 := congrArg (fun q : Polynomial ℝ ↦ q.coeff 2) hdet
  rw [Polynomial.coeff_sub, (poly_mul_low ..).2.2, (poly_mul_low ..).2.2, h00_0, h00_1, h11_0,
    h11_1, h01_0, h01_1, h10_0, h10_1, Polynomial.coeff_one] at hc2
  norm_num at hc2
  refine ⟨oscStabilityPoly_coeff_zero stages, ?_, ?_, h01_1, by simpa using h10_1⟩
  · rw [oscStabilityPoly_def, stabilityPoly_def, ← oscStabilityMatrixPoly_def]; simp [h00_1, h11_1]
  · rw [oscStabilityPoly_def, stabilityPoly_def, ← oscStabilityMatrixPoly_def]
    simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_add, smul_eq_mul]; linarith

/-- Any consistent stage list has length at least $1$. -/
theorem stages_length_pos_of_consistent {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) : 1 ≤ stages.length := by
  cases stages with
  | nil => rw [isConsistentStages_iff] at hcons; norm_num at hcons
  | cons _ _ => simp

/-- Leading Taylor coefficients $\bar{p}_1 = -1/2$, $k_1 = 1$, and $\bar{k}_1 = -1$ for consistent
self-adjoint schemes. -/
theorem oscStabilityPoly_consistent_coeffs {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) (hsym : IsSelfAdjointStages stages) :
    (oscStabilityPoly stages).coeff 0 = 1 ∧ (oscStabilityPoly stages).coeff 2 = -(1 / 2 : ℝ) ∧
      (oscStabilityMatrixPoly stages 0 1).coeff 1 = 1 ∧
      (oscStabilityMatrixPoly stages 1 0).coeff 1 = -1 :=
  stabilityPoly_consistent_coeffs (isConsistentStages_iff_triples.mp hcons)
    ((isSelfAdjointStages_iff_triples (stages_length_pos_of_consistent hcons)).mp hsym)

/-- Fourth-order asymptotics $\mathfrak{p}(z) - (1 - z^2/2) = \mathcal{O}(z^4)$ as $z \to 0$. -/
theorem oscStabilityPoly_sub_quadratic_isBigO {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) (hsym : IsSelfAdjointStages stages) :
    (fun z ↦ (oscStabilityPoly stages).eval z - (1 - z ^ 2 / 2)) =O[𝓝 0] (fun z ↦ z ^ 4) :=
  stabilityPoly_sub_quadratic_isBigO (isConsistentStages_iff_triples.mp hcons)
    ((isSelfAdjointStages_iff_triples (stages_length_pos_of_consistent hcons)).mp hsym)

/-- Second derivative $\mathfrak{p}''(0) = -1$ at $z = 0$ for any consistent scheme. -/
theorem deriv_deriv_oscStabilityPoly_zero {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) :
    deriv (deriv (fun z ↦ (oscStabilityPoly stages).eval z)) 0 = -1 := by
  set p := oscStabilityPoly stages
  rw [show deriv (fun z ↦ p.eval z) = fun z ↦ p.derivative.eval z from funext fun _ ↦ p.deriv,
    p.derivative.deriv, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
    Polynomial.coeff_derivative, (oscStabilityPoly_consistent_low_coeffs hcons).2.2.1]; norm_num

/-- Strict negativity $\mathfrak{p}''(0) < 0$ at $z = 0$ for any consistent scheme. -/
theorem deriv_deriv_oscStabilityPoly_zero_lt_zero {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) :
    deriv (deriv (fun z ↦ (oscStabilityPoly stages).eval z)) 0 < 0 := by
  rw [deriv_deriv_oscStabilityPoly_zero hcons]; norm_num

/-- Local nonpositivity $\mathfrak{p}(z)^2 - 1 \le 0$ near $z = 0$ for any consistent scheme. -/
theorem eventually_oscStabilityPoly_sq_sub_one_nonpos {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) :
    ∀ᶠ z : ℝ in 𝓝 0, (oscStabilityPoly stages).eval z ^ 2 - 1 ≤ 0 := by
  obtain ⟨hp0, hp1, hp2, _, _⟩ := oscStabilityPoly_consistent_low_coeffs hcons
  let r : Polynomial ℝ := (oscStabilityPoly stages) ^ 2 - 1
  have hdvd : Polynomial.X ^ 2 ∣ r := by
    rw [Polynomial.X_pow_dvd_iff]; intro d hd
    simp only [r, pow_two, Polynomial.coeff_sub, Polynomial.coeff_one]
    interval_cases d <;> [rw [(poly_mul_low ..).1, hp0]; rw [(poly_mul_low ..).2.1, hp0, hp1]] <;>
      norm_num
  rcases hdvd with ⟨g, hg⟩
  have hg0 : g.eval 0 = -1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have hrc2 := congrArg (fun q : Polynomial ℝ ↦ q.coeff 2) hg
    rw [Polynomial.coeff_X_pow_mul'] at hrc2
    simp only [r, pow_two, Polynomial.coeff_sub, (poly_mul_low ..).2.2, hp0, hp1, hp2,
      Polynomial.coeff_one] at hrc2; norm_num at hrc2; exact hrc2.symm
  refine ((g.continuous.tendsto 0).eventually
    (Iio_mem_nhds (show g.eval 0 < 0 by linarith))).mono fun z hz ↦ ?_
  have hev := congrArg (Polynomial.eval z) hg
  simp only [r, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_X] at hev
  rw [hev]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) hz.le

end StabilityPolynomialStructure

/-! ### 4. Explicit `BACAB` and `BADAB` Stability Matrix and Polynomial -/

section BacabExample

/-- Stage list of the three-stage velocity-symmetric fourth-order scheme `BACAB` / `BADAB`. -/
noncomputable def bacabStages : List ForceGradientStage :=
  [⟨0, 1 / 6, 0⟩, ⟨1 / 2, 2 / 3, 1 / 72⟩, ⟨1 / 2, 1 / 6, 0⟩]
lemma bacabStages_def :
    bacabStages = [⟨0, 1 / 6, 0⟩, ⟨1 / 2, 2 / 3, 1 / 72⟩, ⟨1 / 2, 1 / 6, 0⟩] := rfl

/-- `bacabStages` satisfies the first-order consistency condition. -/
theorem bacabStages_consistent : IsConsistentStages bacabStages := by
  rw [bacabStages_def, isConsistentStages_iff]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  constructor <;> norm_num

/-- `bacabStages` is velocity-symmetric. -/
theorem bacabStages_velocitySymmetric : IsVelocitySymmetric bacabStages := by
  rw [isVelocitySymmetric_iff_triples (by simp [bacabStages_def])]
  simp [bacabStages_def, ForceGradientStage.toTriple_def, isVelocitySymmetricTriples_cons]

/-- `bacabStages` is self-adjoint. -/
theorem bacabStages_selfAdjoint : IsSelfAdjointStages bacabStages :=
  bacabStages_velocitySymmetric.isSelfAdjointStages

/-- Every stage of `bacabStages` has $b_\ell \ne 0$, ensuring `BADAB` is everywhere defined. -/
theorem bacabStages_hessianFree_valid : ∀ st ∈ bacabStages, st.b ≠ 0 ∨ st.c = 0 := by
  intro st hst; rw [bacabStages_def] at hst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> left <;> norm_num

/-- Five-step operator composition identity for `BACAB` on any real normed space `E`. -/
theorem forceGradientIntegrator_bacabStages_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ) (z : E × E) :
    forceGradientIntegrator M gradV bacabStages h z =
      momentumUpdate gradV ((1 / 6 : ℝ) * h) (positionUpdate M ((1 / 2 : ℝ) * h)
        (forceGradientStep M gradV (2 / 3) (1 / 72) h
          (positionUpdate M ((1 / 2 : ℝ) * h) (momentumUpdate gradV ((1 / 6 : ℝ) * h) z)))) := by
  simp [bacabStages_def, forceGradientIntegrator_cons, forceGradientIntegrator_nil,
    zero_mul, positionUpdate_zero, forceGradientStep_c_zero]

/-- Five-step operator composition identity for `BADAB` on any real normed space `E`. -/
theorem hessianFreeIntegrator_bacabStages_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ) (z : E × E) :
    hessianFreeIntegrator M gradV bacabStages h z =
      momentumUpdate gradV ((1 / 6 : ℝ) * h) (positionUpdate M ((1 / 2 : ℝ) * h)
        (hessianFreeStep M gradV (2 / 3) (1 / 72) h
          (positionUpdate M ((1 / 2 : ℝ) * h) (momentumUpdate gradV ((1 / 6 : ℝ) * h) z)))) := by
  simp [bacabStages_def, hessianFreeIntegrator_cons, hessianFreeIntegrator_nil,
    zero_mul, positionUpdate_zero, hessianFreeStep_c_zero]

/-- Closed-form polynomial stability matrix of `BACAB` and `BADAB`. -/
theorem oscStabilityMatrixPoly_bacabStages :
    oscStabilityMatrixPoly bacabStages = Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 + (1 / 24 : ℝ) • Polynomial.X ^ 4 -
            (1 / 864 : ℝ) • Polynomial.X ^ 6
         else Polynomial.X - (1 / 6 : ℝ) • Polynomial.X ^ 3 + (1 / 144 : ℝ) • Polynomial.X ^ 5)
      else
        (if j = 0 then -Polynomial.X + (1 / 6 : ℝ) • Polynomial.X ^ 3 -
            (1 / 108 : ℝ) • Polynomial.X ^ 5 + (1 / 5184 : ℝ) • Polynomial.X ^ 7
         else 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 + (1 / 24 : ℝ) • Polynomial.X ^ 4 -
            (1 / 864 : ℝ) • Polynomial.X ^ 6) := by
  rw [show oscStabilityMatrixPoly bacabStages = stabilityStageMatPoly (1 / 2, 1 / 6, 0) *
      (stabilityStageMatPoly (1 / 2, 2 / 3, 1 / 72) * stabilityStageMatPoly (0, 1 / 6, 0)) by
    simp [bacabStages_def, ForceGradientStage.toTriple_def, mul_assoc]]
  refine matrix_ext_fin_two ?_ ?_ ?_ ?_ <;>
  · refine Polynomial.funext fun x ↦ ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, one_ne_zero,
      ↓reduceIte, stabilityStageMatPoly_apply_zero_zero, stabilityStageMatPoly_apply_zero_one,
      stabilityStageMatPoly_apply_one_zero, stabilityStageMatPoly_apply_one_one,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_smul, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, smul_eq_mul]; ring

/-- Closed-form real stability matrix $\mathbf{K}(z)$ of `BACAB` and `BADAB`. -/
theorem oscStabilityMatrix_bacabStages (z : ℝ) :
    oscStabilityMatrix bacabStages z = Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 864
         else z - z ^ 3 / 6 + z ^ 5 / 144)
      else
        (if j = 0 then -z + z ^ 3 / 6 - z ^ 5 / 108 + z ^ 7 / 5184
         else 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 864) := by
  refine matrix_ext_fin_two ?_ ?_ ?_ ?_ <;>
  · rw [oscStabilityMatrix_apply, oscStabilityMatrixPoly_bacabStages]
    simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_smul, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_X, smul_eq_mul]; ring

/-- Closed-form stability polynomial of `BACAB` and `BADAB`. -/
theorem oscStabilityPoly_bacabStages : oscStabilityPoly bacabStages =
    1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 + (1 / 24 : ℝ) • Polynomial.X ^ 4 -
      (1 / 864 : ℝ) • Polynomial.X ^ 6 := by
  rw [← (oscStabilityMatrixPoly_diag_eq bacabStages_selfAdjoint).1,
    oscStabilityMatrixPoly_bacabStages]; simp

/-- Both `BACAB` and `BADAB` realize `oscStabilityMatrix bacabStages (ω * h)` on the oscillator. -/
theorem bacab_and_badab_harmonicOscillator (ω h q₀ p₀ : ℝ) :
    let resFG := forceGradientIntegrator (ω • ContinuousLinearMap.id ℝ ℝ) (fun q ↦ ω * q)
      bacabStages h (q₀, p₀)
    let resHF := hessianFreeIntegrator (ω • ContinuousLinearMap.id ℝ ℝ) (fun q ↦ ω * q)
      bacabStages h (q₀, p₀)
    ![resFG.1, resFG.2] = oscStabilityMatrix bacabStages (ω * h) *ᵥ ![q₀, p₀] ∧
      ![resHF.1, resHF.2] = oscStabilityMatrix bacabStages (ω * h) *ᵥ ![q₀, p₀] :=
  ⟨forceGradientIntegrator_harmonicOscillator ω bacabStages h q₀ p₀,
   hessianFreeIntegrator_harmonicOscillator ω bacabStages_hessianFree_valid h q₀ p₀⟩

end BacabExample

end Papers.arxiv_2506_08813
