module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Suarez, Maria K. Cameron, William F.
   Fagan, Doron Levy, "A predator-prey model with age-structured role reversal",
   arXiv:2502.19748 (v2), https://arxiv.org/abs/2502.19748. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Age-Structured Predator-Prey Model with Role Reversal: Core Definitions

This module formalizes the foundational definitions and analytical building blocks from
Sections 2.1–2.3 and 3.1 of Luis Suarez, Maria K. Cameron, William F. Fagan, and Doron Levy,
*A predator-prey model with age-structured role reversal* (`arXiv:2502.19748v2`), using
standard Lean axioms:

* **Section 2.1 (Eq. (2.1))**: Li–Liu–Wei stage-structured ODE vector field `llwField`,
  equilibria `llwExtinctionEq` and `llwPredatorFreeEq`, Fréchet Jacobian `llwJacobian`, prey-axis
  eigenvector, and factored characteristic polynomial at `E₀ = (0, 0, 0)`.
* **Section 2.2 (Eqs. (2.2)–(2.3))**: Cohort age derivative `hasDerivAt_cohortAge`, directional
  chain rules along characteristics, `cumulativeMortality`, implicit initial and renewal
  characteristic survival formulas (`kmre_characteristic_survival`,
  `kmre_initial_characteristic_formula`, `kmre_renewal_characteristic_survival`), and the
  renewal argument-order counterexample `kmre_renewal_compiled_counterexample`.
* **Section 2.3 (Eqs. (2.4a)–(2.4g))**: Smooth logistic indicators `smoothAdultIndicator` and
  `smoothJuvenileIndicator`, `birthRate`, `deathRate`, subpopulations `juvenilePop`, `adultPop`,
  `totalPredatorPop`, and prey ODE `preyGrowthRate` and `preyRhs`.
* **Section 3.1 (Eqs. (3.2a)–(3.2h), including Eq. (3.2c))**: Bounded piecewise `C¹` regularity
  `IsPiecewiseSmoothOn`, characteristic IVP predicate `IsCharacteristicSolution`, and
  age-parametrized renewal form equivalence `hasDerivWithinAt_renewalCohort_age_iff`.
-/

public section

namespace Papers.arxiv_2502_19748

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ## Section 2.1: Li–Liu–Wei Stage-Structured Predator-Prey ODE (Eq. (2.1)) -/

/-- Vector field of the three-component stage-structured predator-prey ODE for `(x, y₁, y₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def llwField (r a s b k g D m₁ m₂ : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![z 0 * (r - a * z 0 + s * z 1 - b * z 2),
    k * z 0 * z 2 - z 1 * (g * z 0 + D + m₁),
    D * z 1 - m₂ * z 2]

/-- Function-level unfolding of `llwField`. -/
theorem llwField_def (r a s b k g D m₁ m₂ : ℝ) :
    llwField r a s b k g D m₁ m₂ = fun z ↦
      ![z 0 * (r - a * z 0 + s * z 1 - b * z 2),
        k * z 0 * z 2 - z 1 * (g * z 0 + D + m₁),
        D * z 1 - m₂ * z 2] := by rfl

/-- Prey component of `llwField`. -/
@[simp] theorem llwField_apply_zero (r a s b k g D m₁ m₂ : ℝ) (z : Fin 3 → ℝ) :
    llwField r a s b k g D m₁ m₂ z 0 = z 0 * (r - a * z 0 + s * z 1 - b * z 2) := by rfl

/-- Juvenile predator component of `llwField`. -/
@[simp] theorem llwField_apply_one (r a s b k g D m₁ m₂ : ℝ) (z : Fin 3 → ℝ) :
    llwField r a s b k g D m₁ m₂ z 1 = k * z 0 * z 2 - z 1 * (g * z 0 + D + m₁) := by rfl

/-- Adult predator component of `llwField`. -/
@[simp] theorem llwField_apply_two (r a s b k g D m₁ m₂ : ℝ) (z : Fin 3 → ℝ) :
    llwField r a s b k g D m₁ m₂ z 2 = D * z 1 - m₂ * z 2 := by rfl

/-- Trivial all-species extinction equilibrium `(0, 0, 0)` of `llwField`. -/
@[nolint defsWithUnderscore]
def llwExtinctionEq : Fin 3 → ℝ := 0
/-- Unapplied definition of `llwExtinctionEq`. -/
theorem llwExtinctionEq_def : llwExtinctionEq = 0 := by rfl
/-- Coordinate evaluation of `llwExtinctionEq`. -/
@[simp] theorem llwExtinctionEq_apply (i : Fin 3) : llwExtinctionEq i = 0 := by rfl

/-- `llwExtinctionEq` is an equilibrium of `llwField`. -/
@[simp] theorem llwField_extinctionEq (r a s b k g D m₁ m₂ : ℝ) :
    llwField r a s b k g D m₁ m₂ llwExtinctionEq = 0 := by
  ext i; fin_cases i <;> simp

/-- Predator-free equilibrium `(r / a, 0, 0)` of `llwField`. -/
@[nolint defsWithUnderscore]
noncomputable def llwPredatorFreeEq (r a : ℝ) : Fin 3 → ℝ := ![r / a, 0, 0]
/-- Unapplied definition of `llwPredatorFreeEq`. -/
theorem llwPredatorFreeEq_def (r a : ℝ) : llwPredatorFreeEq r a = ![r / a, 0, 0] := by rfl
/-- Prey coordinate of `llwPredatorFreeEq`. -/
@[simp] theorem llwPredatorFreeEq_apply_zero (r a : ℝ) : llwPredatorFreeEq r a 0 = r / a := by rfl
/-- Juvenile predator coordinate of `llwPredatorFreeEq`. -/
@[simp] theorem llwPredatorFreeEq_apply_one (r a : ℝ) : llwPredatorFreeEq r a 1 = 0 := by rfl
/-- Adult predator coordinate of `llwPredatorFreeEq`. -/
@[simp] theorem llwPredatorFreeEq_apply_two (r a : ℝ) : llwPredatorFreeEq r a 2 = 0 := by rfl

/-- For `a ≠ 0`, `llwPredatorFreeEq r a` is an equilibrium of `llwField`. -/
theorem llwField_predatorFreeEq (r a s b k g D m₁ m₂ : ℝ) (ha : a ≠ 0) :
    llwField r a s b k g D m₁ m₂ (llwPredatorFreeEq r a) = 0 := by
  ext i; fin_cases i <;> simp [mul_div_cancel₀ r ha]

/-- Explicit `3 × 3` Jacobian matrix of `llwField` at `z`. -/
@[nolint defsWithUnderscore]
def llwJacobian (r a s b k g D m₁ m₂ : ℝ) (z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![r - 2 * a * z 0 + s * z 1 - b * z 2, s * z 0, -b * z 0],
    ![k * z 2 - g * z 1, -(g * z 0 + D + m₁), k * z 0], ![0, D, -m₂]]

/-- Function-level unfolding of `llwJacobian`. -/
theorem llwJacobian_def (r a s b k g D m₁ m₂ : ℝ) :
    llwJacobian r a s b k g D m₁ m₂ = fun z ↦
      Matrix.of ![![r - 2 * a * z 0 + s * z 1 - b * z 2, s * z 0, -b * z 0],
        ![k * z 2 - g * z 1, -(g * z 0 + D + m₁), k * z 0], ![0, D, -m₂]] := by rfl

/-- Entrywise evaluation of `llwJacobian`. -/
@[simp] theorem llwJacobian_apply (r a s b k g D m₁ m₂ : ℝ) (z : Fin 3 → ℝ) (i j : Fin 3) :
    llwJacobian r a s b k g D m₁ m₂ z i j =
      ![![r - 2 * a * z 0 + s * z 1 - b * z 2, s * z 0, -b * z 0],
        ![k * z 2 - g * z 1, -(g * z 0 + D + m₁), k * z 0], ![0, D, -m₂]] i j := by rfl

/-- `llwJacobian` represents the Fréchet derivative of `llwField` at every `z : Fin 3 → ℝ`. -/
theorem hasFDerivAt_llwField (r a s b k g D m₁ m₂ : ℝ) (z : Fin 3 → ℝ) :
    HasFDerivAt (llwField r a s b k g D m₁ m₂)
      (Matrix.toLin' (llwJacobian r a s b k g D m₁ m₂ z)).toContinuousLinearMap z := by
  set L := (Matrix.toLin' (llwJacobian r a s b k g D m₁ m₂ z)).toContinuousLinearMap
  have hp : ∀ j : Fin 3, HasFDerivAt (fun x : Fin 3 → ℝ ↦ x j) (ContinuousLinearMap.proj j) z :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
  have hpi : HasFDerivAt (fun x i ↦ llwField r a s b k g D m₁ m₂ x i)
      (ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj i).comp L) z := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · refine (((hp 0).mul ((((hasFDerivAt_const r z).sub ((hp 0).const_mul a)).add
        ((hp 1).const_mul s)).sub ((hp 2).const_mul b))).congr_fderiv ?_)
      ext v; simp [L, Fin.sum_univ_three, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]; ring
    · refine (((((hp 0).const_mul k).mul (hp 2)).sub ((hp 1).mul ((((hp 0).const_mul g).add
        (hasFDerivAt_const D z)).add (hasFDerivAt_const m₁ z)))).congr_fderiv ?_)
      ext v; simp [L, Fin.sum_univ_three, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]; ring
    · refine ((((hp 1).const_mul D).sub ((hp 2).const_mul m₂)).congr_fderiv ?_)
      ext v; simp [L, Fin.sum_univ_three, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]; ring
  exact hpi.congr_fderiv (by ext v i; rfl)

/-- Jacobian matrix of `llwField` evaluated at `0`. -/
theorem llwJacobian_zero (r a s b k g D m₁ m₂ : ℝ) :
    llwJacobian r a s b k g D m₁ m₂ 0 =
      Matrix.of ![![r, 0, 0], ![0, -(D + m₁), 0], ![0, D, -m₂]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Jacobian matrix of `llwField` evaluated at `llwExtinctionEq`. -/
theorem llwJacobian_extinctionEq (r a s b k g D m₁ m₂ : ℝ) :
    llwJacobian r a s b k g D m₁ m₂ llwExtinctionEq =
      Matrix.of ![![r, 0, 0], ![0, -(D + m₁), 0], ![0, D, -m₂]] := by
  rw [llwExtinctionEq_def, llwJacobian_zero]

/-- Prey-axis basis vector `(1, 0, 0)` is an eigenvector of `llwJacobian` at `0` for `r`. -/
theorem llwJacobian_extinctionEq_mulVec_e0 (r a s b k g D m₁ m₂ : ℝ) :
    llwJacobian r a s b k g D m₁ m₂ 0 *ᵥ ![1, 0, 0] = r • ![1, 0, 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Factored characteristic polynomial of `llwJacobian` at the extinction equilibrium `0`. -/
theorem charpoly_llwJacobian_extinctionEq (r a s b k g D m₁ m₂ : ℝ) :
    (llwJacobian r a s b k g D m₁ m₂ 0).charpoly =
      (Polynomial.X - Polynomial.C r) * (Polynomial.X + Polynomial.C (D + m₁)) *
        (Polynomial.X + Polynomial.C m₂) := by
  rw [llwJacobian_zero, Matrix.charpoly, Matrix.charmatrix, RingHom.mapMatrix_apply,
    Matrix.det_fin_three]
  dsimp [Matrix.diagonal, Matrix.map, Matrix.vecHead, Matrix.vecTail]
  simp only [Fin.isValue, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    map_neg, map_add, map_zero]
  ring

/-! ## Section 2.2: Kermack–McKendrick Renewal Equation (Eqs. (2.2)–(2.3)) -/

/-- The age `t - t₀` of a cohort born at time `t₀` increases at unit rate with respect to `t`. -/
theorem hasDerivAt_cohortAge (t₀ t : ℝ) : HasDerivAt (fun s ↦ s - t₀) 1 t := by
  simpa using (hasDerivAt_id t).sub_const t₀

/-- Directional derivative of `u : ℝ × ℝ → ℝ` along `s ↦ (s, s - t₀)`. -/
theorem hasDerivAt_along_birthCharacteristic {u : ℝ × ℝ → ℝ} {t₀ t : ℝ}
    (hu : DifferentiableAt ℝ u (t, t - t₀)) :
    HasDerivAt (fun s ↦ u (s, s - t₀)) (fderiv ℝ u (t, t - t₀) (1, 1)) t :=
  hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_cohortAge t₀ t))

/-- Partial-derivative form of the total derivative along `s ↦ (s, s - t₀)`. -/
theorem hasDerivAt_along_birthCharacteristic_partials {u : ℝ × ℝ → ℝ} {t₀ t : ℝ}
    (hu : DifferentiableAt ℝ u (t, t - t₀)) :
    HasDerivAt (fun s ↦ u (s, s - t₀))
      (deriv (fun s ↦ u (s, t - t₀)) t + deriv (fun a ↦ u (t, a)) (t - t₀)) t := by
  have ht : HasDerivAt (fun s ↦ u (s, t - t₀)) (fderiv ℝ u (t, t - t₀) (1, 0)) t :=
    hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (t - t₀)))
  have ha : HasDerivAt (fun a ↦ u (t, a)) (fderiv ℝ u (t, t - t₀) (0, 1)) (t - t₀) :=
    hu.hasFDerivAt.comp_hasDerivAt (t - t₀)
      ((hasDerivAt_const (t - t₀) t).prodMk (hasDerivAt_id (t - t₀)))
  have h11 : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
  rw [ht.deriv, ha.deriv, ← ContinuousLinearMap.map_add, ← h11]
  exact hasDerivAt_along_birthCharacteristic hu

/-- Directional derivative of `u : ℝ × ℝ → ℝ` along `s ↦ (s, s + τ₀)`. -/
theorem hasDerivAt_along_initialCharacteristic {u : ℝ × ℝ → ℝ} {τ₀ t : ℝ}
    (hu : DifferentiableAt ℝ u (t, t + τ₀)) :
    HasDerivAt (fun s ↦ u (s, s + τ₀)) (fderiv ℝ u (t, t + τ₀) (1, 1)) t := by
  have hadd : HasDerivAt (fun s : ℝ ↦ s + τ₀) 1 t := by simpa using (hasDerivAt_id t).add_const τ₀
  exact hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hadd)

/-- Partial-derivative form of the total derivative along `s ↦ (s, s + τ₀)`. -/
theorem hasDerivAt_along_initialCharacteristic_partials {u : ℝ × ℝ → ℝ} {τ₀ t : ℝ}
    (hu : DifferentiableAt ℝ u (t, t + τ₀)) :
    HasDerivAt (fun s ↦ u (s, s + τ₀))
      (deriv (fun s ↦ u (s, t + τ₀)) t + deriv (fun a ↦ u (t, a)) (t + τ₀)) t := by
  have ht : HasDerivAt (fun s ↦ u (s, t + τ₀)) (fderiv ℝ u (t, t + τ₀) (1, 0)) t :=
    hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (t + τ₀)))
  have ha : HasDerivAt (fun a ↦ u (t, a)) (fderiv ℝ u (t, t + τ₀) (0, 1)) (t + τ₀) :=
    hu.hasFDerivAt.comp_hasDerivAt (t + τ₀)
      ((hasDerivAt_const (t + τ₀) t).prodMk (hasDerivAt_id (t + τ₀)))
  have h11 : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
  rw [ht.deriv, ha.deriv, ← ContinuousLinearMap.map_add, ← h11]
  exact hasDerivAt_along_initialCharacteristic hu

/-- Cumulative age-specific mortality integral `M(τ) = ∫ s in 0..τ, μ s`. -/
@[nolint defsWithUnderscore]
noncomputable def cumulativeMortality (μ : ℝ → ℝ) (τ : ℝ) : ℝ := ∫ s in 0..τ, μ s
/-- Function-level unfolding of `cumulativeMortality`. -/
theorem cumulativeMortality_def :
    cumulativeMortality = fun (μ : ℝ → ℝ) (τ : ℝ) ↦ ∫ s in 0..τ, μ s := by rfl
/-- Pointwise evaluation of `cumulativeMortality`. -/
@[simp] theorem cumulativeMortality_apply (μ : ℝ → ℝ) (τ : ℝ) :
    cumulativeMortality μ τ = ∫ s in 0..τ, μ s := by rfl

/-- Analytical survival formula along an initial-cohort characteristic of the Kermack–McKendrick
renewal equation for continuous mortality rate `μ`. -/
theorem kmre_characteristic_survival {μ : ℝ → ℝ} (hμ : Continuous μ) (u₀ : ℝ → ℝ) (τ₀ : ℝ) :
    (∀ s : ℝ, HasDerivAt
      (fun t ↦ u₀ τ₀ * Real.exp (-(cumulativeMortality μ (t + τ₀) - cumulativeMortality μ τ₀)))
      (-μ (s + τ₀) *
        (u₀ τ₀ * Real.exp (-(cumulativeMortality μ (s + τ₀) - cumulativeMortality μ τ₀)))) s) ∧
      u₀ τ₀ * Real.exp (-(cumulativeMortality μ (0 + τ₀) - cumulativeMortality μ τ₀)) = u₀ τ₀ := by
  refine ⟨fun s ↦ ?_, by simp⟩
  have hftc : HasDerivAt (cumulativeMortality μ) (μ (s + τ₀)) (s + τ₀) := by
    rw [cumulativeMortality_def]
    exact intervalIntegral.integral_hasDerivAt_right (hμ.intervalIntegrable 0 (s + τ₀))
      (hμ.stronglyMeasurableAtFilter volume (𝓝 (s + τ₀))) hμ.continuousAt
  have hshift : HasDerivAt (fun t ↦ t + τ₀) 1 s := by simpa using (hasDerivAt_id s).add_const τ₀
  have hM : HasDerivAt (fun t ↦ cumulativeMortality μ (t + τ₀)) (μ (s + τ₀) * 1) s :=
    HasDerivAt.comp (h₂ := cumulativeMortality μ) s hftc hshift
  have hexp : HasDerivAt
      (fun t ↦ u₀ τ₀ * Real.exp (-(cumulativeMortality μ (t + τ₀) - cumulativeMortality μ τ₀)))
      (u₀ τ₀ * (Real.exp (-(cumulativeMortality μ (s + τ₀) - cumulativeMortality μ τ₀)) *
        -(μ (s + τ₀) * 1))) s :=
    (((hM.sub_const (cumulativeMortality μ τ₀)).neg).exp).const_mul (u₀ τ₀)
  exact hexp.congr_deriv (by ring)

/-- Time-shifted mortality integral over `[0, t]` expressed via `cumulativeMortality`. -/
theorem integral_comp_add_right_eq_cumulativeMortality_sub {μ : ℝ → ℝ} (hμ : Continuous μ)
    (t τ₀ : ℝ) :
    (∫ t' in (0 : ℝ)..t, μ (t' + τ₀)) =
      cumulativeMortality μ (t + τ₀) - cumulativeMortality μ τ₀ := by
  rw [intervalIntegral.integral_comp_add_right μ τ₀, zero_add, cumulativeMortality_apply,
    cumulativeMortality_apply]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hμ.intervalIntegrable (μ := volume) 0 τ₀) (hμ.intervalIntegrable (μ := volume) τ₀ (t + τ₀))]

/-- Implicit characteristic survival formula along an initial-cohort characteristic
for continuous mortality rate `μ`. -/
theorem kmre_initial_characteristic_formula {μ : ℝ → ℝ} (hμ : Continuous μ) (u₀ : ℝ → ℝ)
    (τ₀ : ℝ) :
    (∀ s : ℝ, HasDerivAt
      (fun t ↦ u₀ τ₀ * Real.exp (-∫ t' in (0 : ℝ)..t, μ (t' + τ₀)))
      (-μ (s + τ₀) * (u₀ τ₀ * Real.exp (-∫ t' in (0 : ℝ)..s, μ (t' + τ₀)))) s) ∧
      u₀ τ₀ * Real.exp (-∫ t' in (0 : ℝ)..(0 : ℝ), μ (t' + τ₀)) = u₀ τ₀ := by
  have heq :
      (fun t ↦ u₀ τ₀ * Real.exp (-∫ t' in (0 : ℝ)..t, μ (t' + τ₀))) = fun t ↦
        u₀ τ₀ * Real.exp (-(cumulativeMortality μ (t + τ₀) - cumulativeMortality μ τ₀)) :=
    funext fun t ↦ by rw [integral_comp_add_right_eq_cumulativeMortality_sub hμ t τ₀]
  refine ⟨fun s ↦ ?_, by simp⟩
  rw [heq, integral_comp_add_right_eq_cumulativeMortality_sub hμ s τ₀]
  exact (kmre_characteristic_survival hμ u₀ τ₀).1 s

/-- Implicit characteristic survival formula along a renewal cohort born at `t₀` for
continuous mortality rate `μ`. -/
theorem kmre_renewal_characteristic_survival {μ : ℝ → ℝ} (hμ : Continuous μ) (B : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (t₀ : ℝ) :
    (∀ s : ℝ, HasDerivAt
      (fun τ ↦ (∫ τ' in Ici (0 : ℝ), B τ' * u t₀ τ') *
        Real.exp (-∫ τ' in (0 : ℝ)..τ, μ τ'))
      (-μ s * ((∫ τ' in Ici (0 : ℝ), B τ' * u t₀ τ') *
        Real.exp (-∫ τ' in (0 : ℝ)..s, μ τ'))) s) ∧
      (∫ τ' in Ici (0 : ℝ), B τ' * u t₀ τ') *
        Real.exp (-∫ τ' in (0 : ℝ)..(0 : ℝ), μ τ') =
        ∫ τ' in Ici (0 : ℝ), B τ' * u t₀ τ' := by
  simpa only [add_zero] using
    kmre_initial_characteristic_formula hμ (fun _ ↦ ∫ τ' in Ici (0 : ℝ), B τ' * u t₀ τ') 0

/-- Genuine-carrier counterexample showing that the literal renewal argument order
`u t₀ (t₀ + τ)` fails at `(t₀, τ) = (0, 1)` for a smooth KMRE solution satisfying all
standing integrability, boundedness, and net-reproduction conditions, while the repaired
argument order `u (t₀ + τ) τ` holds identically. -/
theorem kmre_renewal_compiled_counterexample :
    let μ : ℝ → ℝ := fun _ ↦ 1
    let B : ℝ → ℝ := fun _ ↦ 2
    let u₀ : ℝ → ℝ := fun τ ↦ Real.exp (-2 * τ)
    let u : ℝ → ℝ → ℝ := fun t τ ↦ Real.exp (t - 2 * τ)
    Continuous μ ∧ Continuous B ∧ IntegrableOn u₀ (Ici 0) volume ∧
      (∀ τ ≥ 0, |u₀ τ| ≤ 1) ∧
      IntegrableOn (fun τ ↦ B τ * Real.exp (-cumulativeMortality μ τ)) (Ici 0) volume ∧
      1 < ∫ τ in Ici (0 : ℝ), B τ * Real.exp (-cumulativeMortality μ τ) ∧
      (∀ t τ, deriv (fun s ↦ u s τ) t + deriv (fun a ↦ u t a) τ = -μ τ * u t τ) ∧
      (∀ t, u t 0 = ∫ τ' in Ici (0 : ℝ), B τ' * u t τ') ∧
      (∀ τ, u 0 τ = u₀ τ) ∧
      (∀ t₀ τ, u (t₀ + τ) τ =
        (∫ τ' in Ici (0 : ℝ), B τ' * u t₀ τ') * Real.exp (-∫ τ' in (0 : ℝ)..τ, μ τ')) ∧
      u 0 (0 + 1) ≠
        (∫ τ' in Ici (0 : ℝ), B τ' * u 0 τ') * Real.exp (-∫ τ' in (0 : ℝ)..(1 : ℝ), μ τ') := by
  intro μ B u₀ u
  have hM : ∀ τ : ℝ, cumulativeMortality μ τ = τ := fun τ ↦ by
    rw [cumulativeMortality_apply, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hint_u₀ : IntegrableOn u₀ (Ici 0) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have hcond_fun :
      (fun τ ↦ B τ * Real.exp (-cumulativeMortality μ τ)) = fun τ ↦ 2 * Real.exp (-τ) :=
    funext fun τ ↦ by rw [hM τ]
  have hint_cond :
      IntegrableOn (fun τ ↦ B τ * Real.exp (-cumulativeMortality μ τ)) (Ici 0) volume := by
    rw [hcond_fun]
    exact IntegrableOn.congr_set_ae ((integrableOn_exp_neg_Ioi 0).const_mul 2)
      Ioi_ae_eq_Ici.symm
  have hval_cond : (∫ τ in Ici (0 : ℝ), B τ * Real.exp (-cumulativeMortality μ τ)) = 2 := by
    rw [hcond_fun, integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_neg_Ioi_zero,
      mul_one]
  have hpde : ∀ t τ, deriv (fun s ↦ u s τ) t + deriv (fun a ↦ u t a) τ = -μ τ * u t τ := by
    intro t τ
    have h1 : HasDerivAt (fun s ↦ u s τ) (u t τ) t := by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (s - 2 * τ)) (Real.exp (t - 2 * τ) * 1) t :=
        ((hasDerivAt_id t).sub_const (2 * τ)).exp
      simpa [u] using hd
    have h2 : HasDerivAt (fun a ↦ u t a) (-2 * u t τ) τ := by
      have hd : HasDerivAt (fun a : ℝ ↦ Real.exp (t - 2 * a))
          (Real.exp (t - 2 * τ) * (0 - 2 * 1)) τ :=
        ((hasDerivAt_const τ t).sub ((hasDerivAt_id τ).const_mul 2)).exp
      simpa [u, mul_comm] using hd.congr_deriv (by ring)
    rw [h1.deriv, h2.deriv]
    dsimp [μ]
    ring
  have hbc : ∀ t, (∫ τ' in Ici (0 : ℝ), B τ' * u t τ') = u t 0 := by
    intro t
    have hfun :
        (fun τ' ↦ B τ' * u t τ') = fun τ' ↦ (2 * Real.exp t) * Real.exp ((-2 : ℝ) * τ') :=
      funext fun τ' ↦ by dsimp [B, u]; rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [hfun, integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
    simp [u]
    ring
  refine ⟨continuous_const, continuous_const, hint_u₀, fun τ hτ ↦ ?_, hint_cond, ?_, hpde,
    fun t ↦ (hbc t).symm, fun τ ↦ by simp [u, u₀], fun t₀ τ ↦ ?_, ?_⟩
  · dsimp [u₀]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith
  · linarith [hval_cond]
  · rw [hbc t₀]
    dsimp [μ, u]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, ← Real.exp_add]
    ring_nf
  · rw [hbc 0]
    dsimp [μ, u]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    simp [Real.exp_injective.ne]

/-! ## Section 2.3: Smooth Indicators, Birth/Death Rates & Predator Subpopulations
(Eqs. (2.4a)–(2.4g)) -/

/-- Smooth logistic indicator approximating the adult age interval `[τ_star, ∞)`. -/
@[nolint defsWithUnderscore]
noncomputable def smoothAdultIndicator (ν τ_star τ : ℝ) : ℝ :=
  1 / (1 + Real.exp (-ν * (τ - τ_star)))
/-- Function-level unfolding of `smoothAdultIndicator`. -/
theorem smoothAdultIndicator_def :
    smoothAdultIndicator = fun ν τ_star τ ↦ 1 / (1 + Real.exp (-ν * (τ - τ_star))) := by rfl
/-- Explicit formula for `smoothAdultIndicator ν τ_star τ`. -/
theorem smoothAdultIndicator_apply (ν τ_star τ : ℝ) :
    smoothAdultIndicator ν τ_star τ = 1 / (1 + Real.exp (-ν * (τ - τ_star))) := by rfl

/-- Smooth logistic indicator approximating the juvenile age interval `(-∞, τ_star)`. -/
@[nolint defsWithUnderscore]
noncomputable def smoothJuvenileIndicator (ν τ_star τ : ℝ) : ℝ :=
  1 / (1 + Real.exp (-ν * (τ_star - τ)))
/-- Function-level unfolding of `smoothJuvenileIndicator`. -/
theorem smoothJuvenileIndicator_def :
    smoothJuvenileIndicator = fun ν τ_star τ ↦ 1 / (1 + Real.exp (-ν * (τ_star - τ))) := by rfl
/-- Explicit formula for `smoothJuvenileIndicator ν τ_star τ`. -/
theorem smoothJuvenileIndicator_apply (ν τ_star τ : ℝ) :
    smoothJuvenileIndicator ν τ_star τ = 1 / (1 + Real.exp (-ν * (τ_star - τ))) := by rfl

private lemma smoothJuvenileIndicator_eq_neg (ν τ_star τ : ℝ) :
    smoothJuvenileIndicator ν τ_star τ = smoothAdultIndicator (-ν) τ_star τ := by
  rw [smoothJuvenileIndicator_apply, smoothAdultIndicator_apply]; congr 3; ring

/-- `smoothAdultIndicator` is strictly positive everywhere. -/
theorem smoothAdultIndicator_pos (ν τ_star τ : ℝ) : 0 < smoothAdultIndicator ν τ_star τ := by
  rw [smoothAdultIndicator_apply]; positivity

/-- `smoothJuvenileIndicator` is strictly positive everywhere. -/
theorem smoothJuvenileIndicator_pos (ν τ_star τ : ℝ) : 0 < smoothJuvenileIndicator ν τ_star τ := by
  rw [smoothJuvenileIndicator_eq_neg]; exact smoothAdultIndicator_pos (-ν) τ_star τ

/-- `smoothAdultIndicator` is strictly bounded above by `1`. -/
theorem smoothAdultIndicator_lt_one (ν τ_star τ : ℝ) : smoothAdultIndicator ν τ_star τ < 1 := by
  rw [smoothAdultIndicator_apply, div_lt_one (by positivity)]
  linarith [Real.exp_pos (-ν * (τ - τ_star))]

/-- `smoothJuvenileIndicator` is strictly bounded above by `1`. -/
theorem smoothJuvenileIndicator_lt_one (ν τ_star τ : ℝ) :
    smoothJuvenileIndicator ν τ_star τ < 1 := by
  rw [smoothJuvenileIndicator_eq_neg]; exact smoothAdultIndicator_lt_one (-ν) τ_star τ

/-- `smoothAdultIndicator` is nonnegative everywhere. -/
theorem smoothAdultIndicator_nonneg (ν τ_star τ : ℝ) : 0 ≤ smoothAdultIndicator ν τ_star τ :=
  (smoothAdultIndicator_pos ν τ_star τ).le

/-- `smoothJuvenileIndicator` is nonnegative everywhere. -/
theorem smoothJuvenileIndicator_nonneg (ν τ_star τ : ℝ) : 0 ≤ smoothJuvenileIndicator ν τ_star τ :=
  (smoothJuvenileIndicator_pos ν τ_star τ).le

/-- `smoothAdultIndicator` is bounded above by `1`. -/
theorem smoothAdultIndicator_le_one (ν τ_star τ : ℝ) : smoothAdultIndicator ν τ_star τ ≤ 1 :=
  (smoothAdultIndicator_lt_one ν τ_star τ).le

/-- `smoothJuvenileIndicator` is bounded above by `1`. -/
theorem smoothJuvenileIndicator_le_one (ν τ_star τ : ℝ) : smoothJuvenileIndicator ν τ_star τ ≤ 1 :=
  (smoothJuvenileIndicator_lt_one ν τ_star τ).le

/-- At the maturation threshold `τ_star`, `smoothAdultIndicator` equals `1 / 2`. -/
@[simp] theorem smoothAdultIndicator_self (ν τ_star : ℝ) :
    smoothAdultIndicator ν τ_star τ_star = 1 / 2 := by rw [smoothAdultIndicator_apply]; norm_num

/-- At the maturation threshold `τ_star`, `smoothJuvenileIndicator` equals `1 / 2`. -/
@[simp] theorem smoothJuvenileIndicator_self (ν τ_star : ℝ) :
    smoothJuvenileIndicator ν τ_star τ_star = 1 / 2 := by
  rw [smoothJuvenileIndicator_apply]; norm_num

/-- Partition-of-unity identity: the smooth adult and juvenile indicators sum to `1`. -/
theorem smoothAdultIndicator_add_smoothJuvenileIndicator (ν τ_star τ : ℝ) :
    smoothAdultIndicator ν τ_star τ + smoothJuvenileIndicator ν τ_star τ = 1 := by
  rw [smoothAdultIndicator_apply, smoothJuvenileIndicator_apply]
  have hexp : -ν * (τ_star - τ) = -(-ν * (τ - τ_star)) := by ring
  rw [hexp, Real.exp_neg]
  set E := Real.exp (-ν * (τ - τ_star))
  have hE : 0 < E := Real.exp_pos _
  field_simp [hE.ne', (by positivity : 1 + E ≠ 0), (by positivity : 1 + E⁻¹ ≠ 0)]; ring

private lemma smoothJuvenileIndicator_eq_one_sub (ν τ_star τ : ℝ) :
    smoothJuvenileIndicator ν τ_star τ = 1 - smoothAdultIndicator ν τ_star τ := by
  linarith [smoothAdultIndicator_add_smoothJuvenileIndicator ν τ_star τ]

/-- `smoothAdultIndicator ν τ_star` is `C^n` as a function of age `τ`. -/
theorem contDiff_smoothAdultIndicator (ν τ_star : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (smoothAdultIndicator ν τ_star) := by
  rw [smoothAdultIndicator_def]
  exact contDiff_const.div (contDiff_const.add
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp)) (fun _ ↦ by positivity)

/-- `smoothJuvenileIndicator ν τ_star` is `C^n` as a function of age `τ`. -/
theorem contDiff_smoothJuvenileIndicator (ν τ_star : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (smoothJuvenileIndicator ν τ_star) := by
  have h : smoothJuvenileIndicator ν τ_star = smoothAdultIndicator (-ν) τ_star := by
    ext τ; exact smoothJuvenileIndicator_eq_neg ν τ_star τ
  rw [h]; exact contDiff_smoothAdultIndicator (-ν) τ_star

/-- Above maturation age (`τ_star < τ`), `smoothAdultIndicator ν τ_star τ → 1` as `ν → ∞`. -/
theorem tendsto_smoothAdultIndicator_atTop_of_gt {τ_star τ : ℝ} (h : τ_star < τ) :
    Tendsto (fun ν ↦ smoothAdultIndicator ν τ_star τ) atTop (𝓝 1) := by
  have hlin : Tendsto (fun ν : ℝ ↦ -ν * (τ - τ_star)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const (sub_pos.mpr h) tendsto_id)).congr
      fun ν ↦ by dsimp; ring
  have hdiv : Tendsto (fun ν : ℝ ↦ (1 : ℝ) / (1 + Real.exp (-ν * (τ - τ_star))))
      atTop (𝓝 ((1 : ℝ) / (1 + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp hlin)) (by norm_num)
  rw [add_zero, div_one] at hdiv
  exact hdiv.congr fun ν ↦ (smoothAdultIndicator_apply ν τ_star τ).symm

/-- Below maturation age (`τ < τ_star`), `smoothAdultIndicator ν τ_star τ → 0` as `ν → ∞`. -/
theorem tendsto_smoothAdultIndicator_atTop_of_lt {τ_star τ : ℝ} (h : τ < τ_star) :
    Tendsto (fun ν ↦ smoothAdultIndicator ν τ_star τ) atTop (𝓝 0) := by
  have hlin : Tendsto (fun ν : ℝ ↦ -ν * (τ - τ_star)) atTop atTop :=
    (Tendsto.atTop_mul_const (sub_pos.mpr h) tendsto_id).congr fun ν ↦ by dsimp; ring
  have hinv := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left atTop 1 (Real.tendsto_exp_atTop.comp hlin))
  exact hinv.congr fun ν ↦ by dsimp; rw [smoothAdultIndicator_apply, one_div]

/-- Below maturation age (`τ < τ_star`), `smoothJuvenileIndicator ν τ_star τ → 1` as `ν → ∞`. -/
theorem tendsto_smoothJuvenileIndicator_atTop_of_lt {τ_star τ : ℝ} (h : τ < τ_star) :
    Tendsto (fun ν ↦ smoothJuvenileIndicator ν τ_star τ) atTop (𝓝 1) := by
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_smoothAdultIndicator_atTop_of_lt h)
  rw [sub_zero] at hsub
  exact hsub.congr fun ν ↦ (smoothJuvenileIndicator_eq_one_sub ν τ_star τ).symm

/-- Above maturation age (`τ_star < τ`), `smoothJuvenileIndicator ν τ_star τ → 0` as `ν → ∞`. -/
theorem tendsto_smoothJuvenileIndicator_atTop_of_gt {τ_star τ : ℝ} (h : τ_star < τ) :
    Tendsto (fun ν ↦ smoothJuvenileIndicator ν τ_star τ) atTop (𝓝 0) := by
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_smoothAdultIndicator_atTop_of_gt h)
  rw [sub_self] at hsub
  exact hsub.congr fun ν ↦ (smoothJuvenileIndicator_eq_one_sub ν τ_star τ).symm

/-- As steepness `ν → 0`, `smoothAdultIndicator ν τ_star τ → 1 / 2` for every age `τ`. -/
theorem tendsto_smoothAdultIndicator_nhds_zero (τ_star τ : ℝ) :
    Tendsto (fun ν ↦ smoothAdultIndicator ν τ_star τ) (𝓝 0) (𝓝 (1 / 2)) := by
  have hcont : Continuous (fun ν : ℝ ↦ (1 : ℝ) / (1 + Real.exp (-ν * (τ - τ_star)))) :=
    continuous_const.div (continuous_const.add (Real.continuous_exp.comp
      (continuous_id.neg.mul continuous_const))) (fun _ ↦ by positivity)
  have htend := (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have h0 : (1 : ℝ) / (1 + Real.exp (-(0 : ℝ) * (τ - τ_star))) = 1 / 2 := by norm_num
  rw [h0] at htend
  exact htend.congr fun ν ↦ (smoothAdultIndicator_apply ν τ_star τ).symm

/-- As steepness `ν → 0`, `smoothJuvenileIndicator ν τ_star τ → 1 / 2` for every age `τ`. -/
theorem tendsto_smoothJuvenileIndicator_nhds_zero (τ_star τ : ℝ) :
    Tendsto (fun ν ↦ smoothJuvenileIndicator ν τ_star τ) (𝓝 0) (𝓝 (1 / 2)) := by
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_smoothAdultIndicator_nhds_zero τ_star τ)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
  exact hsub.congr fun ν ↦ (smoothJuvenileIndicator_eq_one_sub ν τ_star τ).symm

/-- Prey- and age-dependent predator birth rate `B(x, τ)`. -/
@[nolint defsWithUnderscore]
noncomputable def birthRate (k ζ ν τ_star : ℝ) (B_tilde : ℝ → ℝ) (x τ : ℝ) : ℝ :=
  k * x * smoothAdultIndicator ν τ_star τ + B_tilde τ * (1 - Real.exp (-ζ * x))
/-- Function-level unfolding of `birthRate`. -/
theorem birthRate_def (k ζ ν τ_star : ℝ) (B_tilde : ℝ → ℝ) :
    birthRate k ζ ν τ_star B_tilde = fun x τ ↦
      k * x * smoothAdultIndicator ν τ_star τ + B_tilde τ * (1 - Real.exp (-ζ * x)) := by rfl
/-- Explicit formula for `birthRate`. -/
theorem birthRate_apply (k ζ ν τ_star : ℝ) (B_tilde : ℝ → ℝ) (x τ : ℝ) :
    birthRate k ζ ν τ_star B_tilde x τ =
      k * x * smoothAdultIndicator ν τ_star τ + B_tilde τ * (1 - Real.exp (-ζ * x)) := by rfl

/-- Without prey (`x = 0`), the predator birth rate vanishes at every age `τ`. -/
@[simp] theorem birthRate_zero_left (k ζ ν τ_star : ℝ) (B_tilde : ℝ → ℝ) (τ : ℝ) :
    birthRate k ζ ν τ_star B_tilde 0 τ = 0 := by simp [birthRate_apply]

/-- Nonnegativity of `birthRate` for nonnegative parameters and nonnegative prey `x`. -/
theorem birthRate_nonneg {k ζ x : ℝ} (ν τ_star : ℝ) {B_tilde : ℝ → ℝ} {τ : ℝ}
    (hk : 0 ≤ k) (hζ : 0 ≤ ζ) (hx : 0 ≤ x) (hB : 0 ≤ B_tilde τ) :
    0 ≤ birthRate k ζ ν τ_star B_tilde x τ := by
  rw [birthRate_apply]
  exact add_nonneg (mul_nonneg (mul_nonneg hk hx) (smoothAdultIndicator_nonneg ν τ_star τ))
    (mul_nonneg hB (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))))

/-- Strict positivity of `birthRate` when `0 < ζ`, `0 < x`, and `0 < B_tilde τ`. -/
theorem birthRate_pos_of_B_tilde_pos {k ζ x : ℝ} (ν τ_star : ℝ) {B_tilde : ℝ → ℝ} {τ : ℝ}
    (hk : 0 ≤ k) (hζ : 0 < ζ) (hx : 0 < x) (hB : 0 < B_tilde τ) :
    0 < birthRate k ζ ν τ_star B_tilde x τ := by
  rw [birthRate_apply]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg hk hx.le) (smoothAdultIndicator_nonneg ν τ_star τ))
    (mul_pos hB (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))))

/-- Strict positivity of `birthRate` when `0 < k` and `0 < x`. -/
theorem birthRate_pos_of_k_pos {k ζ x : ℝ} (ν τ_star : ℝ) {B_tilde : ℝ → ℝ} {τ : ℝ}
    (hk : 0 < k) (hζ : 0 ≤ ζ) (hx : 0 < x) (hB : 0 ≤ B_tilde τ) :
    0 < birthRate k ζ ν τ_star B_tilde x τ := by
  rw [birthRate_apply]
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hk hx) (smoothAdultIndicator_pos ν τ_star τ))
    (mul_nonneg hB (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))))

/-- Prey- and age-dependent predator mortality rate `μ(x, τ)`. -/
@[nolint defsWithUnderscore]
noncomputable def deathRate (g μ_M ρ ν τ_star : ℝ) (μ_B : ℝ → ℝ) (x τ : ℝ) : ℝ :=
  g * x * smoothJuvenileIndicator ν τ_star τ + μ_B τ + μ_M * Real.exp (-ρ * x)
/-- Function-level unfolding of `deathRate`. -/
theorem deathRate_def (g μ_M ρ ν τ_star : ℝ) (μ_B : ℝ → ℝ) :
    deathRate g μ_M ρ ν τ_star μ_B = fun x τ ↦
      g * x * smoothJuvenileIndicator ν τ_star τ + μ_B τ + μ_M * Real.exp (-ρ * x) := by rfl
/-- Explicit formula for `deathRate`. -/
theorem deathRate_apply (g μ_M ρ ν τ_star : ℝ) (μ_B : ℝ → ℝ) (x τ : ℝ) :
    deathRate g μ_M ρ ν τ_star μ_B x τ =
      g * x * smoothJuvenileIndicator ν τ_star τ + μ_B τ + μ_M * Real.exp (-ρ * x) := by rfl

/-- Nonnegativity of `deathRate` for nonnegative parameters and nonnegative prey `x`. -/
theorem deathRate_nonneg {g μ_M x : ℝ} (ρ ν τ_star : ℝ) {μ_B : ℝ → ℝ} {τ : ℝ}
    (hg : 0 ≤ g) (hμM : 0 ≤ μ_M) (hx : 0 ≤ x) (hμB : 0 ≤ μ_B τ) :
    0 ≤ deathRate g μ_M ρ ν τ_star μ_B x τ := by
  rw [deathRate_apply]
  exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hg hx)
    (smoothJuvenileIndicator_nonneg ν τ_star τ)) hμB) (mul_nonneg hμM (Real.exp_pos _).le)

/-- Strict positivity of `deathRate` when starvation mortality `μ_M > 0`. -/
theorem deathRate_pos {g μ_M x : ℝ} (ρ ν τ_star : ℝ) {μ_B : ℝ → ℝ} {τ : ℝ}
    (hg : 0 ≤ g) (hμM : 0 < μ_M) (hx : 0 ≤ x) (hμB : 0 ≤ μ_B τ) :
    0 < deathRate g μ_M ρ ν τ_star μ_B x τ := by
  rw [deathRate_apply]
  exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (mul_nonneg hg hx)
    (smoothJuvenileIndicator_nonneg ν τ_star τ)) hμB) (mul_pos hμM (Real.exp_pos _))

/-- Juvenile predator subpopulation `y₁ = ∫ τ in [0, τ_star), u τ`. -/
@[nolint defsWithUnderscore]
noncomputable def juvenilePop (τ_star : ℝ) (u : ℝ → ℝ) : ℝ := ∫ τ in Ico 0 τ_star, u τ
/-- Function-level unfolding of `juvenilePop`. -/
theorem juvenilePop_def (τ_star : ℝ) :
    juvenilePop τ_star = fun u ↦ ∫ τ in Ico 0 τ_star, u τ := by rfl
/-- Explicit integral formula for `juvenilePop`. -/
theorem juvenilePop_apply (τ_star : ℝ) (u : ℝ → ℝ) :
    juvenilePop τ_star u = ∫ τ in Ico 0 τ_star, u τ := by rfl

/-- `juvenilePop` agrees with the integral over the closed interval `Icc 0 τ_star`. -/
theorem juvenilePop_eq_integral_Icc (τ_star : ℝ) (u : ℝ → ℝ) :
    juvenilePop τ_star u = ∫ τ in Icc 0 τ_star, u τ := by
  rw [juvenilePop_apply, setIntegral_congr_set Ico_ae_eq_Icc]

/-- Adult predator subpopulation `y₂ = ∫ τ in [τ_star, ∞), u τ`. -/
@[nolint defsWithUnderscore]
noncomputable def adultPop (τ_star : ℝ) (u : ℝ → ℝ) : ℝ := ∫ τ in Ici τ_star, u τ
/-- Function-level unfolding of `adultPop`. -/
theorem adultPop_def (τ_star : ℝ) : adultPop τ_star = fun u ↦ ∫ τ in Ici τ_star, u τ := by rfl
/-- Explicit integral formula for `adultPop`. -/
theorem adultPop_apply (τ_star : ℝ) (u : ℝ → ℝ) :
    adultPop τ_star u = ∫ τ in Ici τ_star, u τ := by rfl

/-- Total predator population `y = y₁ + y₂`. -/
@[nolint defsWithUnderscore]
noncomputable def totalPredatorPop (τ_star : ℝ) (u : ℝ → ℝ) : ℝ :=
  juvenilePop τ_star u + adultPop τ_star u
/-- Function-level unfolding of `totalPredatorPop`. -/
theorem totalPredatorPop_def (τ_star : ℝ) :
    totalPredatorPop τ_star = fun u ↦ juvenilePop τ_star u + adultPop τ_star u := by rfl
/-- Explicit sum formula for `totalPredatorPop`. -/
theorem totalPredatorPop_apply (τ_star : ℝ) (u : ℝ → ℝ) :
    totalPredatorPop τ_star u = juvenilePop τ_star u + adultPop τ_star u := by rfl

/-- For `0 ≤ τ_star` and `u` integrable on `[0, ∞)`, `totalPredatorPop` equals `∫_[0, ∞) u`. -/
theorem totalPredatorPop_eq_integral_Ici {τ_star : ℝ} {u : ℝ → ℝ}
    (hτ : 0 ≤ τ_star) (hu : IntegrableOn u (Ici 0) volume) :
    totalPredatorPop τ_star u = ∫ τ in Ici 0, u τ := by
  rw [totalPredatorPop_apply, juvenilePop_apply, adultPop_apply]
  have hdisj : Disjoint (Ico 0 τ_star) (Ici τ_star) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2 hx1.2
  rw [← setIntegral_union hdisj measurableSet_Ici (hu.mono_set fun _ hx ↦ hx.1)
    (hu.mono_set (Ici_subset_Ici.mpr hτ)), Ico_union_Ici_eq_Ici hτ]

/-- Per-capita prey net growth rate `r - a x + s y₁ - b y₂`. -/
@[nolint defsWithUnderscore]
noncomputable def preyGrowthRate (r a s b τ_star : ℝ) (x : ℝ) (u : ℝ → ℝ) : ℝ :=
  r - a * x + s * juvenilePop τ_star u - b * adultPop τ_star u
/-- Function-level unfolding of `preyGrowthRate`. -/
theorem preyGrowthRate_def (r a s b τ_star : ℝ) : preyGrowthRate r a s b τ_star =
    fun x u ↦ r - a * x + s * juvenilePop τ_star u - b * adultPop τ_star u := by rfl
/-- Explicit formula for `preyGrowthRate`. -/
theorem preyGrowthRate_apply (r a s b τ_star : ℝ) (x : ℝ) (u : ℝ → ℝ) :
    preyGrowthRate r a s b τ_star x u =
      r - a * x + s * juvenilePop τ_star u - b * adultPop τ_star u := by rfl

/-- Prey ODE right-hand side `x * (r - a x + s y₁ - b y₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def preyRhs (r a s b τ_star : ℝ) (x : ℝ) (u : ℝ → ℝ) : ℝ :=
  x * preyGrowthRate r a s b τ_star x u
/-- Function-level unfolding of `preyRhs`. -/
theorem preyRhs_def (r a s b τ_star : ℝ) :
    preyRhs r a s b τ_star = fun x u ↦ x * preyGrowthRate r a s b τ_star x u := by rfl
/-- Explicit formula for `preyRhs`. -/
theorem preyRhs_apply (r a s b τ_star : ℝ) (x : ℝ) (u : ℝ → ℝ) :
    preyRhs r a s b τ_star x u = x * preyGrowthRate r a s b τ_star x u := by rfl

/-- Zero prey population is invariant under `preyRhs`. -/
@[simp] theorem preyRhs_zero_left (r a s b τ_star : ℝ) (u : ℝ → ℝ) :
    preyRhs r a s b τ_star 0 u = 0 := by simp [preyRhs_apply]

/-! ## Section 3.1: Piecewise Smoothness & Characteristic IVP Solution
(Eqs. (3.2a)–(3.2h)) -/

/-- Bounded piecewise `C¹` regularity on a compact interval `[a, b]`. -/
@[nolint defsWithUnderscore]
def IsPiecewiseSmoothOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b → (∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) ∧
    ∃ P : Finset ℝ, a ∈ P ∧ b ∈ P ∧ (∀ p ∈ P, p ∈ Icc a b) ∧
      ∀ u ∈ P, ∀ v ∈ P, u < v → (∀ w ∈ P, ¬ (u < w ∧ w < v)) →
        ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Icc u v) ∧ EqOn f g (Ioo u v)

/-- Unapplied definition of `IsPiecewiseSmoothOn`. -/
theorem isPiecewiseSmoothOn_def : IsPiecewiseSmoothOn = fun (f : ℝ → ℝ) (a b : ℝ) ↦
    a ≤ b → (∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) ∧
      ∃ P : Finset ℝ, a ∈ P ∧ b ∈ P ∧ (∀ p ∈ P, p ∈ Icc a b) ∧
        ∀ u ∈ P, ∀ v ∈ P, u < v → (∀ w ∈ P, ¬ (u < w ∧ w < v)) →
          ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Icc u v) ∧ EqOn f g (Ioo u v) := by rfl

/-- Logical equivalence unfolding `IsPiecewiseSmoothOn f a b`. -/
@[simp] theorem isPiecewiseSmoothOn_iff (f : ℝ → ℝ) (a b : ℝ) :
    IsPiecewiseSmoothOn f a b ↔
      (a ≤ b → (∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) ∧
        ∃ P : Finset ℝ, a ∈ P ∧ b ∈ P ∧ (∀ p ∈ P, p ∈ Icc a b) ∧
          ∀ u ∈ P, ∀ v ∈ P, u < v → (∀ w ∈ P, ¬ (u < w ∧ w < v)) →
            ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Icc u v) ∧ EqOn f g (Ioo u v)) := by rfl

/-- Every `C¹` function on `[a, b]` is piecewise smooth on `[a, b]`. -/
theorem IsPiecewiseSmoothOn.of_contDiffOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) : IsPiecewiseSmoothOn f a b := by
  classical
  rw [isPiecewiseSmoothOn_iff]; intro hab
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨⟨M, fun x hx ↦ by simpa [Real.norm_eq_abs] using hM x hx⟩,
    {a, b}, by simp, by simp, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨le_rfl, hab⟩
    · rcases Finset.mem_singleton.mp hp with rfl; exact ⟨hab, le_rfl⟩
  · intro u hu v hv huv _
    have hu' : u = a ∨ u = b := by simpa using hu
    have hv' : v = a ∨ v = b := by simpa using hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact absurd huv (lt_irrefl _)
    · exact ⟨f, hf, eqOn_refl f _⟩
    · exact absurd (lt_of_le_of_lt hab huv) (lt_irrefl _)
    · exact absurd huv (lt_irrefl _)

/-- Constant functions are piecewise smooth on any interval `[a, b]`. -/
theorem IsPiecewiseSmoothOn.const (c a b : ℝ) : IsPiecewiseSmoothOn (fun _ ↦ c) a b :=
  IsPiecewiseSmoothOn.of_contDiffOn contDiffOn_const

/-- Every bounded piecewise `C¹` function on `[a, b]` (`a ≤ b`) is Bochner integrable on `[a, b]`
with respect to Lebesgue measure. -/
theorem IsPiecewiseSmoothOn.integrableOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : IsPiecewiseSmoothOn f a b) : IntegrableOn f (Icc a b) volume := by
  classical
  obtain ⟨⟨M, hM⟩, P, haP, hbP, _, hPadj⟩ := (isPiecewiseSmoothOn_iff f a b).mp hf hab
  have hcont : ContinuousOn f (Icc a b \ (P : Set ℝ)) := by
    intro x ⟨hxIcc, hxP⟩
    have hxP' : x ∉ P := by simpa using hxP
    have hLne : (P.filter (· < x)).Nonempty :=
      ⟨a, Finset.mem_filter.mpr ⟨haP, lt_of_le_of_ne hxIcc.1 (fun h ↦ hxP' (h ▸ haP))⟩⟩
    have hRne : (P.filter (x < ·)).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨hbP, lt_of_le_of_ne hxIcc.2 (fun h ↦ hxP' (h.symm ▸ hbP))⟩⟩
    let u := (P.filter (· < x)).max' hLne
    let v := (P.filter (x < ·)).min' hRne
    obtain ⟨huP, hux⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hLne)
    obtain ⟨hvP, hxv⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hRne)
    have hadj : ∀ w ∈ P, ¬ (u < w ∧ w < v) := by
      intro w hwP ⟨huw, hwv⟩
      rcases lt_trichotomy w x with hwx | rfl | hxw
      · exact not_le_of_gt huw (Finset.le_max' _ w (Finset.mem_filter.mpr ⟨hwP, hwx⟩))
      · exact hxP' hwP
      · exact not_lt_of_ge (Finset.min'_le _ w (Finset.mem_filter.mpr ⟨hwP, hxw⟩)) hwv
    obtain ⟨g, hgC1, hfg⟩ := hPadj u huP v hvP (hux.trans hxv) hadj
    exact ((hgC1.continuousOn.continuousAt (Icc_mem_nhds hux hxv)).congr
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hux hxv) hfg).symm).continuousWithinAt
  have haesm_diff : AEStronglyMeasurable f (volume.restrict (Icc a b \ (P : Set ℝ))) :=
    hcont.aestronglyMeasurable (measurableSet_Icc.diff P.finite_toSet.measurableSet)
  have hae_eq : (Icc a b \ (P : Set ℝ) : Set ℝ) =ᵐ[volume] Icc a b :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (P.finite_toSet.measure_zero volume))
  have haesm : AEStronglyMeasurable f (volume.restrict (Icc a b)) := by
    rwa [Measure.restrict_congr_set hae_eq] at haesm_diff
  refine Integrable.mono' (integrable_const M) haesm ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun x hx ↦ by simpa [Real.norm_eq_abs] using hM x hx

/-- Solution predicate on `[0, T_star]` for the coupled prey ODE and characteristic-renewal
predator initial-value problem. -/
@[nolint defsWithUnderscore]
def IsCharacteristicSolution (r a s b k g ζ μ_M ρ ν τ_star x₀ T_star : ℝ)
    (B_tilde μ_B u₀ : ℝ → ℝ) (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T_star, IntegrableOn (u t) (Ici 0) volume) ∧
    (∀ t ∈ Icc 0 T_star,
      HasDerivWithinAt x (preyRhs r a s b τ_star (x t) (u t)) (Icc 0 T_star) t) ∧
    (∀ τ₀ : ℝ, 0 ≤ τ₀ → ∀ t ∈ Icc 0 T_star,
      HasDerivWithinAt (fun s ↦ u s (s + τ₀))
        (-deathRate g μ_M ρ ν τ_star μ_B (x t) (t + τ₀) * u t (t + τ₀)) (Icc 0 T_star) t) ∧
    (∀ t₀ ∈ Ioc 0 T_star, ∀ t ∈ Icc t₀ T_star,
      HasDerivWithinAt (fun s ↦ u s (s - t₀))
        (-deathRate g μ_M ρ ν τ_star μ_B (x t) (t - t₀) * u t (t - t₀)) (Icc t₀ T_star) t) ∧
    (∀ t ∈ Ioc 0 T_star,
      u t 0 = ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde (x t) τ * u t τ) ∧
    x 0 = x₀ ∧ (∀ τ : ℝ, 0 ≤ τ → u 0 τ = u₀ τ)

/-- Unapplied definition of `IsCharacteristicSolution`. -/
theorem isCharacteristicSolution_def
    (r a s b k g ζ μ_M ρ ν τ_star x₀ T_star : ℝ) (B_tilde μ_B u₀ : ℝ → ℝ) :
    IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ = fun x u ↦
      (∀ t ∈ Icc 0 T_star, IntegrableOn (u t) (Ici 0) volume) ∧
        (∀ t ∈ Icc 0 T_star,
          HasDerivWithinAt x (preyRhs r a s b τ_star (x t) (u t)) (Icc 0 T_star) t) ∧
        (∀ τ₀ : ℝ, 0 ≤ τ₀ → ∀ t ∈ Icc 0 T_star,
          HasDerivWithinAt (fun s ↦ u s (s + τ₀))
            (-deathRate g μ_M ρ ν τ_star μ_B (x t) (t + τ₀) * u t (t + τ₀)) (Icc 0 T_star) t) ∧
        (∀ t₀ ∈ Ioc 0 T_star, ∀ t ∈ Icc t₀ T_star,
          HasDerivWithinAt (fun s ↦ u s (s - t₀))
            (-deathRate g μ_M ρ ν τ_star μ_B (x t) (t - t₀) * u t (t - t₀)) (Icc t₀ T_star) t) ∧
        (∀ t ∈ Ioc 0 T_star,
          u t 0 = ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde (x t) τ * u t τ) ∧
        x 0 = x₀ ∧ (∀ τ : ℝ, 0 ≤ τ → u 0 τ = u₀ τ) := by rfl

/-- Logical equivalence unfolding `IsCharacteristicSolution`. -/
@[simp] theorem isCharacteristicSolution_iff (r a s b k g ζ μ_M ρ ν τ_star x₀ T_star : ℝ)
    (B_tilde μ_B u₀ : ℝ → ℝ) (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u ↔
      (∀ t ∈ Icc 0 T_star, IntegrableOn (u t) (Ici 0) volume) ∧
        (∀ t ∈ Icc 0 T_star,
          HasDerivWithinAt x (preyRhs r a s b τ_star (x t) (u t)) (Icc 0 T_star) t) ∧
        (∀ τ₀ : ℝ, 0 ≤ τ₀ → ∀ t ∈ Icc 0 T_star,
          HasDerivWithinAt (fun s ↦ u s (s + τ₀))
            (-deathRate g μ_M ρ ν τ_star μ_B (x t) (t + τ₀) * u t (t + τ₀)) (Icc 0 T_star) t) ∧
        (∀ t₀ ∈ Ioc 0 T_star, ∀ t ∈ Icc t₀ T_star,
          HasDerivWithinAt (fun s ↦ u s (s - t₀))
            (-deathRate g μ_M ρ ν τ_star μ_B (x t) (t - t₀) * u t (t - t₀)) (Icc t₀ T_star) t) ∧
        (∀ t ∈ Ioc 0 T_star,
          u t 0 = ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde (x t) τ * u t τ) ∧
        x 0 = x₀ ∧ (∀ τ : ℝ, 0 ≤ τ → u 0 τ = u₀ τ) := by rfl

section CharacteristicProjections

variable {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star : ℝ}
  {B_tilde μ_B u₀ : ℝ → ℝ} {x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

/-- Age integrability of `u t` on `[0, ∞)` for a characteristic solution. -/
theorem IsCharacteristicSolution.integrableOn
    (h : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    {t : ℝ} (ht : t ∈ Icc 0 T_star) : IntegrableOn (u t) (Ici 0) volume := by exact h.1 t ht

/-- Prey ODE evolution on `[0, T_star]` for a characteristic solution. -/
theorem IsCharacteristicSolution.hasDerivWithinAt_prey
    (h : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    {t : ℝ} (ht : t ∈ Icc 0 T_star) :
    HasDerivWithinAt x (preyRhs r a s b τ_star (x t) (u t)) (Icc 0 T_star) t := by exact h.2.1 t ht

/-- Initial-cohort characteristic ODE `s ↦ u s (s + τ₀)` on `[0, T_star]`. -/
theorem IsCharacteristicSolution.hasDerivWithinAt_initialCohort
    (h : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) {t : ℝ} (ht : t ∈ Icc 0 T_star) :
    HasDerivWithinAt (fun s ↦ u s (s + τ₀))
      (-deathRate g μ_M ρ ν τ_star μ_B (x t) (t + τ₀) * u t (t + τ₀)) (Icc 0 T_star) t := by
  exact h.2.2.1 τ₀ hτ₀ t ht

/-- Renewal-cohort characteristic ODE `s ↦ u s (s - t₀)` on `[t₀, T_star]`. -/
theorem IsCharacteristicSolution.hasDerivWithinAt_renewalCohort
    (h : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T_star) {t : ℝ} (ht : t ∈ Icc t₀ T_star) :
    HasDerivWithinAt (fun s ↦ u s (s - t₀))
      (-deathRate g μ_M ρ ν τ_star μ_B (x t) (t - t₀) * u t (t - t₀)) (Icc t₀ T_star) t := by
  exact h.2.2.2.1 t₀ ht₀ t ht

/-- Renewal boundary law for `u t 0` at positive times `t ∈ (0, T_star]`. -/
theorem IsCharacteristicSolution.renewal_boundary
    (h : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    {t : ℝ} (ht : t ∈ Ioc 0 T_star) :
    u t 0 = ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde (x t) τ * u t τ := by
  exact h.2.2.2.2.1 t ht

/-- Initial prey population `x 0 = x₀` for a characteristic solution. -/
theorem IsCharacteristicSolution.prey_init
    (h : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u) :
    x 0 = x₀ := by exact h.2.2.2.2.2.1

/-- Initial predator age density `u 0 τ = u₀ τ` (`0 ≤ τ`) for a characteristic solution. -/
theorem IsCharacteristicSolution.predator_init
    (h : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    {τ : ℝ} (hτ : 0 ≤ τ) : u 0 τ = u₀ τ := by exact h.2.2.2.2.2.2 τ hτ

/-- Equivalence between the time-parametrized renewal-cohort ODE `s ↦ u s (s - t₀)` on
`[t₀, T_star]` and its age-parametrized form `σ ↦ u (σ + t₀) σ` on `[0, T_star - t₀]`. -/
theorem hasDerivWithinAt_renewalCohort_age_iff {g μ_M ρ ν τ_star T_star t₀ : ℝ}
    {μ_B x : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    (∀ t ∈ Icc t₀ T_star, HasDerivWithinAt (fun s ↦ u s (s - t₀))
      (-deathRate g μ_M ρ ν τ_star μ_B (x t) (t - t₀) * u t (t - t₀)) (Icc t₀ T_star) t) ↔
      (∀ τ ∈ Icc 0 (T_star - t₀), HasDerivWithinAt (fun σ ↦ u (σ + t₀) σ)
        (-deathRate g μ_M ρ ν τ_star μ_B (x (τ + t₀)) τ * u (τ + t₀) τ)
        (Icc 0 (T_star - t₀)) τ) := by
  refine ⟨fun h τ hτ ↦ ?_, fun h t ht ↦ ?_⟩
  · have ht_mem : τ + t₀ ∈ Icc t₀ T_star := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hshift : HasDerivWithinAt (fun σ : ℝ ↦ σ + t₀) 1 (Icc 0 (T_star - t₀)) τ :=
      ((hasDerivAt_id τ).add_const t₀).hasDerivWithinAt
    have hmaps : MapsTo (fun σ : ℝ ↦ σ + t₀) (Icc 0 (T_star - t₀)) (Icc t₀ T_star) :=
      fun σ hσ ↦ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    simpa only [Function.comp_def, add_sub_cancel_right, mul_one] using
      (h (τ + t₀) ht_mem).comp τ hshift hmaps
  · have hτ_mem : t - t₀ ∈ Icc 0 (T_star - t₀) :=
      ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₀⟩
    have hshift : HasDerivWithinAt (fun s : ℝ ↦ s - t₀) 1 (Icc t₀ T_star) t :=
      (hasDerivAt_cohortAge t₀ t).hasDerivWithinAt
    have hmaps : MapsTo (fun s : ℝ ↦ s - t₀) (Icc t₀ T_star) (Icc 0 (T_star - t₀)) :=
      fun s hs ↦ ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 t₀⟩
    simpa only [Function.comp_def, sub_add_cancel, mul_one] using
      (h (t - t₀) hτ_mem).comp t hshift hmaps

/-- Age-parametrized renewal-cohort characteristic ODE `σ ↦ u (σ + t₀) σ` on `[0, T_star - t₀]`. -/
theorem IsCharacteristicSolution.hasDerivWithinAt_renewalCohort_age
    (h : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T_star) {τ : ℝ} (hτ : τ ∈ Icc 0 (T_star - t₀)) :
    HasDerivWithinAt (fun σ ↦ u (σ + t₀) σ)
      (-deathRate g μ_M ρ ν τ_star μ_B (x (τ + t₀)) τ * u (τ + t₀) τ)
      (Icc 0 (T_star - t₀)) τ :=
  hasDerivWithinAt_renewalCohort_age_iff.mp
    (fun _ ht ↦ h.hasDerivWithinAt_renewalCohort ht₀ ht) τ hτ

end CharacteristicProjections

end Papers.arxiv_2502_19748
