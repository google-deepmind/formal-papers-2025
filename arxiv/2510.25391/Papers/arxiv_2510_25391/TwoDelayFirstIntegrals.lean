module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Dorodnitsyn, Roman Kozlov, Sergey
   Meleshko, "Symmetry Approach to Integration of Ordinary Differential Equations with Retarded
   Argument", arXiv:2510.25391 (v3), https://arxiv.org/abs/2510.25391, DOI:
   https://doi.org/10.46298/ocnmp.16819. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Order Delay Differential Equations with Two Delays and First Integrals

This module formalizes Section 3 of Dorodnitsyn, Kozlov, and Meleshko, *Symmetry Approach to
Integration of Ordinary Differential Equations with Retarded Argument* (`arXiv:2510.25391v3`),
under standard Lean axioms, together with multivariable uncurrying and chain-rule helpers shared
across downstream modules.

## Main declarations

* Multivariable chain-rule adapters: `uncurry2`, `uncurry3`, `uncurry6`, `uncurry9`, `uncurry10`,
  `deriv_update_eq_fderiv_single`, `hasDerivAt_comp_fin`.
* Subsection 3.1 (Two-delay second-order DODEs): `shiftPlus`, `shiftMinus`, `shiftPlusPoint`,
  `shiftMinusPoint`, `deriv_shiftPlus`, `deriv_shiftMinus`, `iteratedDeriv_shiftPlus`,
  `iteratedDeriv_shiftMinus`, `IsTwoDelaySecondOrderSolution`, `IsNondegenerateTwoDelayRHS`,
  `MatchesTwoDelayInitialValue`.
* Subsection 3.2 (Differential and difference first integrals): `evalFirstOrderJet`,
  `totalDerivFirstOrderJet`, `evalTotalDerivFirstOrderJet`, `hasDerivAt_evalFirstOrderJet`,
  `IsDifferentialFirstIntegral`, `deriv_evalFirstOrderJet_eq_zero_of_isDifferentialFirstIntegral`,
  `evalFirstOrderJet_eq_const_on_of_isDifferentialFirstIntegral`, `evalSecondOrderLagJet`,
  `shiftDiffOp`, `shiftDiffOp_eq_zero_iff_periodic`, `shiftSumOp`,
  `periodic_two_mul_of_shiftSumOp_eq_zero`, `IsDifferenceFirstIntegral`,
  `periodic_evalSecondOrderLagJet_of_isDifferenceFirstIntegral`, plus the $\ddot{u}^+ = \ddot{u}^-$
  example (`exampleSymmetricTwoDelayRHS`, `exampleDiffIntegralJet`,
  `exampleSumDifferenceIntegralJet`, `examplePaperDifferenceIntegralJet`,
  `exampleCounterexampleSol`).

## Source correspondence

* Subsection 3.1: `shiftPlus`, `shiftMinus`,
  `shiftPlusPoint`, `shiftMinusPoint`, `IsTwoDelaySecondOrderSolution`,
  `IsNondegenerateTwoDelayRHS`, `MatchesTwoDelayInitialValue`.
* Subsection 3.2: `evalFirstOrderJet`,
  `totalDerivFirstOrderJet`, `evalTotalDerivFirstOrderJet`, `IsDifferentialFirstIntegral`,
  `evalFirstOrderJet_eq_const_on_of_isDifferentialFirstIntegral`, `evalSecondOrderLagJet`,
  `shiftDiffOp`, `IsDifferenceFirstIntegral`,
  `isDifferentialFirstIntegral_exampleDiffIntegralJet`,
  `isDifferenceFirstIntegral_exampleSumDifferenceIntegralJet`.

## Formalization Notes

* In Subsection 3.2 (Example following `\label{deference_first_integral_L}` in
  `arXiv:2510.25391v3`, lines 968–981), for the two-delay DODE $\ddot{u}^+ = \ddot{u}^-$, the
  displayed quantity $J_- = \ddot{u} - \ddot{u}^-$ satisfies the anti-periodic shift relation
  $(S_+ + 1) J_- = 0$ (making $J_-$ periodic with period $2\tau$), rather than $(S_+ - 1) J_- = 0$.
  For $\tau = \pi > 0$ and the smooth solution $u(t) = -\cos t$, $(S_+ - 1) J_-(0) = -4 \neq 0$
  (`shiftDiffOp_examplePaperDifferenceIntegralJet_counterexample`,
  `not_isDifferenceFirstIntegral_examplePaperDifferenceIntegralJet`), whereas the symmetric sum
  $J_+ = \ddot{u} + \ddot{u}^-$ satisfies $(S_+ - 1) J_+ = \ddot{u}^+ - \ddot{u}^- = 0$ on all
  solutions (`isDifferenceFirstIntegral_exampleSumDifferenceIntegralJet`).
-/

public section

namespace Papers.arxiv_2510_25391

/-! ### Multivariable Uncurrying Adapters and Chain Rule -/

/-- Uncurrying adapter turning a two-argument real function into a function on `Fin 2 → ℝ`. -/
@[expose] def uncurry2 (f : ℝ → ℝ → ℝ) (x : Fin 2 → ℝ) : ℝ := f (x 0) (x 1)
theorem uncurry2_def (f : ℝ → ℝ → ℝ) : uncurry2 f = fun x ↦ f (x 0) (x 1) := rfl
@[simp, grind =] theorem uncurry2_apply (f : ℝ → ℝ → ℝ) (x : Fin 2 → ℝ) :
    uncurry2 f x = f (x 0) (x 1) := rfl

/-- Uncurrying adapter turning a three-argument real function into a function on `Fin 3 → ℝ`. -/
@[expose] def uncurry3 (f : ℝ → ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) : ℝ := f (x 0) (x 1) (x 2)
theorem uncurry3_def (f : ℝ → ℝ → ℝ → ℝ) : uncurry3 f = fun x ↦ f (x 0) (x 1) (x 2) := rfl
@[simp, grind =] theorem uncurry3_apply (f : ℝ → ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) :
    uncurry3 f x = f (x 0) (x 1) (x 2) := rfl

/-- Uncurrying adapter turning a six-argument real function into a function on `Fin 6 → ℝ`. -/
@[expose] def uncurry6 (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : Fin 6 → ℝ) : ℝ :=
  f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
theorem uncurry6_def (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    uncurry6 f = fun x ↦ f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := rfl
@[simp, grind =] theorem uncurry6_apply (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : Fin 6 → ℝ) :
    uncurry6 f x = f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := rfl

/-- Uncurrying adapter turning a nine-argument real function into a function on `Fin 9 → ℝ`. -/
@[expose] def uncurry9 (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : Fin 9 → ℝ) : ℝ :=
  f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)
theorem uncurry9_def (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    uncurry9 f = fun x ↦ f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) := rfl
@[simp, grind =]
theorem uncurry9_apply (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : Fin 9 → ℝ) :
    uncurry9 f x = f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) := rfl

/-- Uncurrying adapter turning a ten-argument real function into a function on `Fin 10 → ℝ`. -/
@[expose] def uncurry10 (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : Fin 10 → ℝ) : ℝ :=
  f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9)
theorem uncurry10_def (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    uncurry10 f = fun x ↦ f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) := rfl
@[simp, grind =]
theorem uncurry10_apply (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : Fin 10 → ℝ) :
    uncurry10 f x = f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) := rfl

/-- Coordinate partial derivative of a differentiable map `Φ : (Fin n → ℝ) → ℝ` as the directional
Fréchet derivative along `Pi.single i 1`. -/
theorem deriv_update_eq_fderiv_single {n : ℕ} {Φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) (i : Fin n) :
    deriv (fun r ↦ Φ (Function.update x i r)) (x i) = fderiv ℝ Φ x (Pi.single i 1) := by
  have hupd : Function.update x i (x i) = x := Function.update_eq_self i x
  have hcomp : HasDerivAt (fun r ↦ Φ (Function.update x i r))
      (fderiv ℝ Φ (Function.update x i (x i)) (Pi.single i 1)) (x i) :=
    (hupd.symm ▸ hΦ).hasFDerivAt.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
  rw [hcomp.deriv, hupd]

/-- Multivariable chain rule for a map `Φ : (Fin n → ℝ) → ℝ` composed with coordinate curves
`γ : Fin n → ℝ → ℝ`. -/
theorem hasDerivAt_comp_fin {n : ℕ} {Φ : (Fin n → ℝ) → ℝ} {γ : Fin n → ℝ → ℝ}
    {γ' : Fin n → ℝ} {s₀ : ℝ} (hΦ : DifferentiableAt ℝ Φ (fun i ↦ γ i s₀))
    (hγ : ∀ i, HasDerivAt (γ i) (γ' i) s₀) :
    HasDerivAt (fun s ↦ Φ (fun i ↦ γ i s))
      (∑ i : Fin n, deriv (fun s ↦ Φ (Function.update (fun j ↦ γ j s₀) i s)) (γ i s₀) * γ' i)
      s₀ := by
  have hcurve : HasDerivAt (fun s i ↦ γ i s) γ' s₀ := by
    simpa using (hasFDerivAt_pi.mpr fun i ↦ (hγ i).hasFDerivAt).hasDerivAt
  refine (hΦ.hasFDerivAt.comp_hasDerivAt s₀ hcurve).congr_deriv ?_
  have hsum : γ' = ∑ i : Fin n, γ' i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hsum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_eq_mul, deriv_update_eq_fderiv_single hΦ i, mul_comm]

/-! ### Subsection 3.1: Shift Operators and Second-Order DODEs with Two Delays -/

/-- The right shift operator $S_+(f)(t) = f(t + \tau)$ with shift parameter $\tau \in \mathbb{R}$.
-/
def shiftPlus (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t + τ)
theorem shiftPlus_def (τ : ℝ) (f : ℝ → ℝ) : shiftPlus τ f = fun t ↦ f (t + τ) := by rfl
@[simp, grind =] theorem shiftPlus_apply (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftPlus τ f t = f (t + τ) := by rfl

/-- The left shift operator $S_-(f)(t) = f(t - \tau)$ with shift parameter $\tau \in \mathbb{R}$. -/
def shiftMinus (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t - τ)
theorem shiftMinus_def (τ : ℝ) (f : ℝ → ℝ) : shiftMinus τ f = fun t ↦ f (t - τ) := by rfl
@[simp, grind =] theorem shiftMinus_apply (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftMinus τ f t = f (t - τ) := by rfl

/-- Right shift of a point function $f(t, u)$ along $u$, giving $f(t + \tau, u(t + \tau))$. -/
def shiftPlusPoint (τ : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := f (t + τ) (u (t + τ))
theorem shiftPlusPoint_def (τ : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    shiftPlusPoint τ f u = fun t ↦ f (t + τ) (u (t + τ)) := by rfl
@[simp, grind =] theorem shiftPlusPoint_apply (τ : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    shiftPlusPoint τ f u t = f (t + τ) (u (t + τ)) := by rfl

/-- Left shift of a point function $f(t, u)$ along $u$, giving $f(t - \tau, u(t - \tau))$. -/
def shiftMinusPoint (τ : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := f (t - τ) (u (t - τ))
theorem shiftMinusPoint_def (τ : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    shiftMinusPoint τ f u = fun t ↦ f (t - τ) (u (t - τ)) := by rfl
@[simp, grind =] theorem shiftMinusPoint_apply (τ : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    shiftMinusPoint τ f u t = f (t - τ) (u (t - τ)) := by rfl

theorem shiftPlusPoint_eq_shiftPlus (τ : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    shiftPlusPoint τ f u = shiftPlus τ (fun t ↦ f t (u t)) := by rfl

theorem shiftMinusPoint_eq_shiftMinus (τ : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    shiftMinusPoint τ f u = shiftMinus τ (fun t ↦ f t (u t)) := by rfl

@[simp] theorem shiftPlus_shiftMinus (τ : ℝ) (f : ℝ → ℝ) : shiftPlus τ (shiftMinus τ f) = f := by
  ext t; simp

@[simp] theorem shiftMinus_shiftPlus (τ : ℝ) (f : ℝ → ℝ) : shiftMinus τ (shiftPlus τ f) = f := by
  ext t; simp

@[simp] theorem shiftPlus_zero (f : ℝ → ℝ) : shiftPlus 0 f = f := by ext t; simp

@[simp] theorem shiftMinus_zero (f : ℝ → ℝ) : shiftMinus 0 f = f := by ext t; simp

theorem shiftPlus_add (τ₁ τ₂ : ℝ) (f : ℝ → ℝ) :
    shiftPlus (τ₁ + τ₂) f = shiftPlus τ₂ (shiftPlus τ₁ f) := by
  ext t; simp only [shiftPlus_apply]; congr 1; ring

theorem shiftMinus_eq_shiftPlus_neg (τ : ℝ) (f : ℝ → ℝ) :
    shiftMinus τ f = shiftPlus (-τ) f := by ext t; simp [sub_eq_add_neg]

/-- The right shift operator $S_+$ commutes with differentiation. -/
theorem deriv_shiftPlus (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (shiftPlus τ f) t = shiftPlus τ (deriv f) t := by
  rw [shiftPlus_def, shiftPlus_apply]; exact deriv_comp_add_const f τ t

/-- The left shift operator $S_-$ commutes with differentiation. -/
theorem deriv_shiftMinus (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (shiftMinus τ f) t = shiftMinus τ (deriv f) t := by
  rw [shiftMinus_def, shiftMinus_apply]; simpa [sub_eq_add_neg] using deriv_comp_add_const f (-τ) t

/-- The right shift operator $S_+$ commutes with higher-order derivatives $u^{(k)}$. -/
theorem iteratedDeriv_shiftPlus (k : ℕ) (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv k (shiftPlus τ f) t = shiftPlus τ (iteratedDeriv k f) t := by
  rw [shiftPlus_def, shiftPlus_apply]; exact congr_fun (iteratedDeriv_comp_add_const k f τ) t

/-- The left shift operator $S_-$ commutes with higher-order derivatives $u^{(k)}$. -/
theorem iteratedDeriv_shiftMinus (k : ℕ) (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv k (shiftMinus τ f) t = shiftMinus τ (iteratedDeriv k f) t := by
  rw [shiftMinus_def, shiftMinus_apply]
  simpa [sub_eq_add_neg] using congr_fun (iteratedDeriv_comp_add_const k f (-τ)) t

/-- A trajectory $u : \mathbb{R} \to \mathbb{R}$ solves the second-order DODE with two constant
shifts $\ddot{u}(t + \tau) = F(t^+, t, t^-, u^+, u, u^-, \dot{u}^+, \dot{u}, \dot{u}^-, \ddot{u},
\ddot{u}^-)$ on $I \subseteq \mathbb{R}$. -/
def IsTwoDelaySecondOrderSolution (τ : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (I : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    deriv (deriv u) (t + τ) =
      F (t + τ) t (t - τ) (u (t + τ)) (u t) (u (t - τ))
        (deriv u (t + τ)) (deriv u t) (deriv u (t - τ))
        (deriv (deriv u) t) (deriv (deriv u) (t - τ))

theorem isTwoDelaySecondOrderSolution_def (τ : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (I : Set ℝ) (u : ℝ → ℝ) :
    IsTwoDelaySecondOrderSolution τ F I u =
      ∀ t ∈ I,
        deriv (deriv u) (t + τ) =
          F (t + τ) t (t - τ) (u (t + τ)) (u t) (u (t - τ))
            (deriv u (t + τ)) (deriv u t) (deriv u (t - τ))
            (deriv (deriv u) t) (deriv (deriv u) (t - τ)) := by rfl

@[simp, grind =]
theorem isTwoDelaySecondOrderSolution_iff (τ : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (I : Set ℝ) (u : ℝ → ℝ) :
    IsTwoDelaySecondOrderSolution τ F I u ↔
      ∀ t ∈ I,
        deriv (deriv u) (t + τ) =
          F (t + τ) t (t - τ) (u (t + τ)) (u t) (u (t - τ))
            (deriv u (t + τ)) (deriv u t) (deriv u (t - τ))
            (deriv (deriv u) t) (deriv (deriv u) (t - τ)) := by rfl

/-- Nondegeneracy condition $(\partial F / \partial u^-)^2 + (\partial F / \partial \dot{u}^-)^2 +
(\partial F / \partial \ddot{u}^-)^2 \not\equiv 0$ ensuring genuine dependence on the retarded
point $t^- = t - \tau$. -/
def IsNondegenerateTwoDelayRHS
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ tp t tm up u um dup du dum ddu ddum : ℝ,
    (deriv (fun s ↦ F tp t tm up u s dup du dum ddu ddum) um) ^ 2 +
      (deriv (fun s ↦ F tp t tm up u um dup du s ddu ddum) dum) ^ 2 +
      (deriv (fun s ↦ F tp t tm up u um dup du dum ddu s) ddum) ^ 2 ≠ 0

theorem isNondegenerateTwoDelayRHS_def
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsNondegenerateTwoDelayRHS F =
      ∃ tp t tm up u um dup du dum ddu ddum : ℝ,
        (deriv (fun s ↦ F tp t tm up u s dup du dum ddu ddum) um) ^ 2 +
          (deriv (fun s ↦ F tp t tm up u um dup du s ddu ddum) dum) ^ 2 +
          (deriv (fun s ↦ F tp t tm up u um dup du dum ddu s) ddum) ^ 2 ≠ 0 := by rfl

@[simp, grind =]
theorem isNondegenerateTwoDelayRHS_iff
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsNondegenerateTwoDelayRHS F ↔
      ∃ tp t tm up u um dup du dum ddu ddum : ℝ,
        (deriv (fun s ↦ F tp t tm up u s dup du dum ddu ddum) um) ^ 2 +
          (deriv (fun s ↦ F tp t tm up u um dup du s ddu ddum) dum) ^ 2 +
          (deriv (fun s ↦ F tp t tm up u um dup du dum ddu s) ddum) ^ 2 ≠ 0 := by rfl

/-- Initial condition agreement $u(t) = \varphi(t)$, $\dot{u}(t) = \dot{\varphi}(t)$,
$\ddot{u}(t) = \ddot{\varphi}(t)$ on the interval $[t_0 - \tau, t_0 + \tau]$ of length $2\tau$. -/
def MatchesTwoDelayInitialValue (τ t₀ : ℝ) (φ u : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (t₀ - τ) (t₀ + τ),
    u t = φ t ∧ deriv u t = deriv φ t ∧ deriv (deriv u) t = deriv (deriv φ) t

theorem matchesTwoDelayInitialValue_def (τ t₀ : ℝ) (φ u : ℝ → ℝ) :
    MatchesTwoDelayInitialValue τ t₀ φ u =
      ∀ t ∈ Set.Icc (t₀ - τ) (t₀ + τ),
        u t = φ t ∧ deriv u t = deriv φ t ∧ deriv (deriv u) t = deriv (deriv φ) t := by rfl

@[simp, grind =]
theorem matchesTwoDelayInitialValue_iff (τ t₀ : ℝ) (φ u : ℝ → ℝ) :
    MatchesTwoDelayInitialValue τ t₀ φ u ↔
      ∀ t ∈ Set.Icc (t₀ - τ) (t₀ + τ),
        u t = φ t ∧ deriv u t = deriv φ t ∧ deriv (deriv u) t = deriv (deriv φ) t := by rfl

/-! ### Subsection 3.2: Differential and Difference First Integrals -/

/-- Evaluation of a nine-argument first-order three-point shifted jet function
$K(t^+, t, t^-, u^+, u, u^-, \dot{u}^+, \dot{u}, \dot{u}^-)$ along $u$ with shift $\tau$. -/
noncomputable def evalFirstOrderJet (τ : ℝ) (u : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  K (t + τ) t (t - τ) (u (t + τ)) (u t) (u (t - τ))
    (deriv u (t + τ)) (deriv u t) (deriv u (t - τ))

theorem evalFirstOrderJet_def (τ : ℝ) (u : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    evalFirstOrderJet τ u K t =
      K (t + τ) t (t - τ) (u (t + τ)) (u t) (u (t - τ))
        (deriv u (t + τ)) (deriv u t) (deriv u (t - τ)) := by rfl

@[simp, grind =]
theorem evalFirstOrderJet_apply (τ : ℝ) (u : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    evalFirstOrderJet τ u K t =
      K (t + τ) t (t - τ) (u (t + τ)) (u t) (u (t - τ))
        (deriv u (t + τ)) (deriv u t) (deriv u (t - τ)) := by rfl

/-- Formal total derivative
$D(K) = K_{t^+} + K_t + K_{t^-} + K_{u^+}\dot{u}^+ + K_u\dot{u} + K_{u^-}\dot{u}^- +
K_{\dot{u}^+}\ddot{u}^+ + K_{\dot{u}}\ddot{u} + K_{\dot{u}^-}\ddot{u}^-$ of a nine-argument
first-order three-point jet quantity $K$. -/
noncomputable def totalDerivFirstOrderJet (K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (tp t tm up u um dup du dum ddup ddu ddum : ℝ) : ℝ :=
  deriv (fun s ↦ K s t tm up u um dup du dum) tp +
    deriv (fun s ↦ K tp s tm up u um dup du dum) t +
    deriv (fun s ↦ K tp t s up u um dup du dum) tm +
    deriv (fun s ↦ K tp t tm s u um dup du dum) up * dup +
    deriv (fun s ↦ K tp t tm up s um dup du dum) u * du +
    deriv (fun s ↦ K tp t tm up u s dup du dum) um * dum +
    deriv (fun s ↦ K tp t tm up u um s du dum) dup * ddup +
    deriv (fun s ↦ K tp t tm up u um dup s dum) du * ddu +
    deriv (fun s ↦ K tp t tm up u um dup du s) dum * ddum

theorem totalDerivFirstOrderJet_def (K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (tp t tm up u um dup du dum ddup ddu ddum : ℝ) :
    totalDerivFirstOrderJet K tp t tm up u um dup du dum ddup ddu ddum =
      deriv (fun s ↦ K s t tm up u um dup du dum) tp +
        deriv (fun s ↦ K tp s tm up u um dup du dum) t +
        deriv (fun s ↦ K tp t s up u um dup du dum) tm +
        deriv (fun s ↦ K tp t tm s u um dup du dum) up * dup +
        deriv (fun s ↦ K tp t tm up s um dup du dum) u * du +
        deriv (fun s ↦ K tp t tm up u s dup du dum) um * dum +
        deriv (fun s ↦ K tp t tm up u um s du dum) dup * ddup +
        deriv (fun s ↦ K tp t tm up u um dup s dum) du * ddu +
        deriv (fun s ↦ K tp t tm up u um dup du s) dum * ddum := by rfl

/-- Evaluation of the formal total derivative $D(K)$ along $u$ with shift $\tau$. -/
noncomputable def evalTotalDerivFirstOrderJet (τ : ℝ) (u : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  totalDerivFirstOrderJet K (t + τ) t (t - τ) (u (t + τ)) (u t) (u (t - τ))
    (deriv u (t + τ)) (deriv u t) (deriv u (t - τ))
    (deriv (deriv u) (t + τ)) (deriv (deriv u) t) (deriv (deriv u) (t - τ))

theorem evalTotalDerivFirstOrderJet_def (τ : ℝ) (u : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    evalTotalDerivFirstOrderJet τ u K t =
      totalDerivFirstOrderJet K (t + τ) t (t - τ) (u (t + τ)) (u t) (u (t - τ))
        (deriv u (t + τ)) (deriv u t) (deriv u (t - τ))
        (deriv (deriv u) (t + τ)) (deriv (deriv u) t) (deriv (deriv u) (t - τ)) := by rfl

@[simp, grind =]
theorem evalTotalDerivFirstOrderJet_apply (τ : ℝ) (u : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    evalTotalDerivFirstOrderJet τ u K t =
      totalDerivFirstOrderJet K (t + τ) t (t - τ) (u (t + τ)) (u t) (u (t - τ))
        (deriv u (t + τ)) (deriv u t) (deriv u (t - τ))
        (deriv (deriv u) (t + τ)) (deriv (deriv u) t) (deriv (deriv u) (t - τ)) := by rfl

/-- Multivariable chain rule for `evalFirstOrderJet`: for a jointly differentiable nine-argument jet
function $K$ and a trajectory $u$ differentiable with differentiable first derivative at $t + \tau$,
$t$, and $t - \tau$, the time derivative of `evalFirstOrderJet τ u K` equals
`evalTotalDerivFirstOrderJet τ u K t`. -/
theorem hasDerivAt_evalFirstOrderJet (τ : ℝ) (u : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (hK : DifferentiableAt ℝ (uncurry9 K)
      ![t + τ, t, t - τ, u (t + τ), u t, u (t - τ),
        deriv u (t + τ), deriv u t, deriv u (t - τ)])
    (hup : DifferentiableAt ℝ u (t + τ)) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ))
    (hdup : DifferentiableAt ℝ (deriv u) (t + τ)) (hdu : DifferentiableAt ℝ (deriv u) t)
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) :
    HasDerivAt (evalFirstOrderJet τ u K) (evalTotalDerivFirstOrderJet τ u K t) t := by
  let x₀ : Fin 9 → ℝ := ![t + τ, t, t - τ, u (t + τ), u t, u (t - τ),
    deriv u (t + τ), deriv u t, deriv u (t - τ)]
  let γ : Fin 9 → ℝ → ℝ := fun i s ↦
    ![s + τ, s, s - τ, u (s + τ), u s, u (s - τ),
      deriv u (s + τ), deriv u s, deriv u (s - τ)] i
  let γ' : Fin 9 → ℝ :=
    ![1, 1, 1, deriv u (t + τ), deriv u t, deriv u (t - τ),
      deriv (deriv u) (t + τ), deriv (deriv u) t, deriv (deriv u) (t - τ)]
  have hx0 : (fun i ↦ γ i t) = x₀ := by ext i; fin_cases i <;> rfl
  have hcomp_add : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' (t + τ) →
      HasDerivAt (fun s ↦ g (s + τ)) g' t := fun hg ↦ by
    simpa only [Function.comp_def, id_eq, mul_one] using
      HasDerivAt.comp t hg ((hasDerivAt_id t).add_const τ)
  have hcomp_sub : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' (t - τ) →
      HasDerivAt (fun s ↦ g (s - τ)) g' t := fun hg ↦ by
    simpa only [Function.comp_def, id_eq, mul_one] using
      HasDerivAt.comp t hg ((hasDerivAt_id t).sub_const τ)
  have hγ : ∀ i : Fin 9, HasDerivAt (γ i) (γ' i) t := fun i ↦ by
    fin_cases i
    · exact (hasDerivAt_id t).add_const τ
    · exact hasDerivAt_id t
    · exact (hasDerivAt_id t).sub_const τ
    · exact hcomp_add hup.hasDerivAt
    · exact hu.hasDerivAt
    · exact hcomp_sub hum.hasDerivAt
    · exact hcomp_add hdup.hasDerivAt
    · exact hdu.hasDerivAt
    · exact hcomp_sub hdum.hasDerivAt
  have hK' : DifferentiableAt ℝ (uncurry9 K) (fun i ↦ γ i t) := by rwa [hx0]
  refine (hasDerivAt_comp_fin hK' hγ).congr_deriv ?_
  have hx0' : ∀ i, γ i t = x₀ i := congr_fun hx0
  simp_rw [hx0, hx0']
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  have h0 : (fun s ↦ uncurry9 K (Function.update x₀ 0 s)) =
      fun s ↦ K s t (t - τ) (u (t + τ)) (u t) (u (t - τ))
        (deriv u (t + τ)) (deriv u t) (deriv u (t - τ)) := by ext s; simp [x₀, uncurry9]
  have h1 : (fun s ↦ uncurry9 K (Function.update x₀ 1 s)) =
      fun s ↦ K (t + τ) s (t - τ) (u (t + τ)) (u t) (u (t - τ))
        (deriv u (t + τ)) (deriv u t) (deriv u (t - τ)) := by ext s; simp [x₀, uncurry9]
  have h2 : (fun s ↦ uncurry9 K (Function.update x₀ 2 s)) =
      fun s ↦ K (t + τ) t s (u (t + τ)) (u t) (u (t - τ))
        (deriv u (t + τ)) (deriv u t) (deriv u (t - τ)) := by ext s; simp [x₀, uncurry9]
  have h3 : (fun s ↦ uncurry9 K (Function.update x₀ 3 s)) =
      fun s ↦ K (t + τ) t (t - τ) s (u t) (u (t - τ))
        (deriv u (t + τ)) (deriv u t) (deriv u (t - τ)) := by ext s; simp [x₀, uncurry9]
  have h4 : (fun s ↦ uncurry9 K (Function.update x₀ 4 s)) =
      fun s ↦ K (t + τ) t (t - τ) (u (t + τ)) s (u (t - τ))
        (deriv u (t + τ)) (deriv u t) (deriv u (t - τ)) := by ext s; simp [x₀, uncurry9]
  have h5 : (fun s ↦ uncurry9 K (Function.update x₀ 5 s)) =
      fun s ↦ K (t + τ) t (t - τ) (u (t + τ)) (u t) s
        (deriv u (t + τ)) (deriv u t) (deriv u (t - τ)) := by ext s; simp [x₀, uncurry9]
  have h6 : (fun s ↦ uncurry9 K (Function.update x₀ 6 s)) =
      fun s ↦ K (t + τ) t (t - τ) (u (t + τ)) (u t) (u (t - τ))
        s (deriv u t) (deriv u (t - τ)) := by ext s; simp [x₀, uncurry9]
  have h7 : (fun s ↦ uncurry9 K (Function.update x₀ 7 s)) =
      fun s ↦ K (t + τ) t (t - τ) (u (t + τ)) (u t) (u (t - τ))
        (deriv u (t + τ)) s (deriv u (t - τ)) := by ext s; simp [x₀, uncurry9]
  have h8 : (fun s ↦ uncurry9 K (Function.update x₀ 8 s)) =
      fun s ↦ K (t + τ) t (t - τ) (u (t + τ)) (u t) (u (t - τ))
        (deriv u (t + τ)) (deriv u t) s := by ext s; simp [x₀, uncurry9]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  change deriv (fun s ↦ uncurry9 K (Function.update x₀ 0 s)) (x₀ 0) * γ' 0 +
    (deriv (fun s ↦ uncurry9 K (Function.update x₀ 1 s)) (x₀ 1) * γ' 1 +
     deriv (fun s ↦ uncurry9 K (Function.update x₀ 2 s)) (x₀ 2) * γ' 2 +
     deriv (fun s ↦ uncurry9 K (Function.update x₀ 3 s)) (x₀ 3) * γ' 3 +
     deriv (fun s ↦ uncurry9 K (Function.update x₀ 4 s)) (x₀ 4) * γ' 4 +
     deriv (fun s ↦ uncurry9 K (Function.update x₀ 5 s)) (x₀ 5) * γ' 5 +
     deriv (fun s ↦ uncurry9 K (Function.update x₀ 6 s)) (x₀ 6) * γ' 6 +
     deriv (fun s ↦ uncurry9 K (Function.update x₀ 7 s)) (x₀ 7) * γ' 7 +
     deriv (fun s ↦ uncurry9 K (Function.update x₀ 8 s)) (x₀ 8) * γ' 8) =
    evalTotalDerivFirstOrderJet τ u K t
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, evalTotalDerivFirstOrderJet_def,
    totalDerivFirstOrderJet_def]
  simp only [x₀, γ', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- A nine-argument first-order three-point jet quantity $K$ is a differential first integral of the
two-delay DODE $\ddot{u}^+ = F$ on $I$ if its total derivative $D(K)$ vanishes on $I$ along every
solution $u$ of the DODE. -/
def IsDifferentialFirstIntegral (τ : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (I : Set ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ u : ℝ → ℝ, IsTwoDelaySecondOrderSolution τ F I u →
    ∀ t ∈ I, evalTotalDerivFirstOrderJet τ u K t = 0

theorem isDifferentialFirstIntegral_def (τ : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (I : Set ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsDifferentialFirstIntegral τ F I K =
      ∀ u : ℝ → ℝ, IsTwoDelaySecondOrderSolution τ F I u →
        ∀ t ∈ I, evalTotalDerivFirstOrderJet τ u K t = 0 := by rfl

@[simp, grind =]
theorem isDifferentialFirstIntegral_iff (τ : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (I : Set ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsDifferentialFirstIntegral τ F I K ↔
      ∀ u : ℝ → ℝ, IsTwoDelaySecondOrderSolution τ F I u →
        ∀ t ∈ I, evalTotalDerivFirstOrderJet τ u K t = 0 := by rfl

/-- A differential first integral $K$ has vanishing time derivative along any twice-differentiable
solution $u$ of the two-delay DODE. -/
theorem deriv_evalFirstOrderJet_eq_zero_of_isDifferentialFirstIntegral {τ : ℝ}
    {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {I : Set ℝ}
    {K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hInt : IsDifferentialFirstIntegral τ F I K)
    (hSol : IsTwoDelaySecondOrderSolution τ F I u) (ht : t ∈ I)
    (hK : DifferentiableAt ℝ (uncurry9 K)
      ![t + τ, t, t - τ, u (t + τ), u t, u (t - τ),
        deriv u (t + τ), deriv u t, deriv u (t - τ)])
    (hup : DifferentiableAt ℝ u (t + τ)) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ))
    (hdup : DifferentiableAt ℝ (deriv u) (t + τ)) (hdu : DifferentiableAt ℝ (deriv u) t)
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) :
    deriv (evalFirstOrderJet τ u K) t = 0 := by
  rw [(hasDerivAt_evalFirstOrderJet τ u K t hK hup hu hum hdup hdu hdum).deriv]
  exact hInt u hSol t ht

/-- On any convex interval $I \subseteq \mathbb{R}$, a jointly differentiable differential first
integral $K$ is constant along every twice-differentiable solution $u$ of the two-delay DODE on
$I$. -/
theorem evalFirstOrderJet_eq_const_on_of_isDifferentialFirstIntegral {τ : ℝ}
    {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {I : Set ℝ}
    {K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hConv : Convex ℝ I)
    (hInt : IsDifferentialFirstIntegral τ F I K)
    (hSol : IsTwoDelaySecondOrderSolution τ F I u)
    (hK : Differentiable ℝ (uncurry9 K))
    (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u)) :
    ∀ t₁ ∈ I, ∀ t₂ ∈ I, evalFirstOrderJet τ u K t₁ = evalFirstOrderJet τ u K t₂ := by
  have hd : ∀ t ∈ I, HasDerivAt (evalFirstOrderJet τ u K) 0 t := fun t ht ↦ by
    have h0 := hasDerivAt_evalFirstOrderJet τ u K t (hK _)
      (hu (t + τ)) (hu t) (hu (t - τ)) (hdu (t + τ)) (hdu t) (hdu (t - τ))
    rwa [hInt u hSol t ht] at h0
  have hlt_eq : ∀ {a b : ℝ}, a < b → a ∈ I → b ∈ I →
      evalFirstOrderJet τ u K a = evalFirstOrderJet τ u K b := fun {a b} hab ha hb ↦ by
    have hsub : Set.Icc a b ⊆ I := hConv.ordConnected.out ha hb
    refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hd t (hsub ht)).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
      (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
    have hf0 : HasFDerivWithinAt (evalFirstOrderJet τ u K) (0 : ℝ →L[ℝ] ℝ) (Set.Icc a b) t := by
      simpa using (hd t (hsub ht)).hasFDerivAt.hasFDerivWithinAt
    exact hf0.fderivWithin (uniqueDiffOn_Icc hab t ht)
  intro t₁ ht₁ t₂ ht₂
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact hlt_eq hlt ht₁ ht₂
  · rfl
  · exact (hlt_eq hgt ht₂ ht₁).symm

/-- Evaluation of an eight-argument second-order two-point lag jet function
$J(t, t^-, u, u^-, \dot{u}, \dot{u}^-, \ddot{u}, \ddot{u}^-)$ along $u$ with shift $\tau$. -/
noncomputable def evalSecondOrderLagJet (τ : ℝ) (u : ℝ → ℝ)
    (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  J t (t - τ) (u t) (u (t - τ)) (deriv u t) (deriv u (t - τ))
    (deriv (deriv u) t) (deriv (deriv u) (t - τ))

theorem evalSecondOrderLagJet_def (τ : ℝ) (u : ℝ → ℝ)
    (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    evalSecondOrderLagJet τ u J t =
      J t (t - τ) (u t) (u (t - τ)) (deriv u t) (deriv u (t - τ))
        (deriv (deriv u) t) (deriv (deriv u) (t - τ)) := by rfl

@[simp, grind =]
theorem evalSecondOrderLagJet_apply (τ : ℝ) (u : ℝ → ℝ)
    (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    evalSecondOrderLagJet τ u J t =
      J t (t - τ) (u t) (u (t - τ)) (deriv u t) (deriv u (t - τ))
        (deriv (deriv u) t) (deriv (deriv u) (t - τ)) := by rfl

/-- The forward shift-difference operator $(S_+ - 1)(f)(t) = f(t + \tau) - f(t)$. -/
def shiftDiffOp (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := shiftPlus τ f t - f t
theorem shiftDiffOp_def (τ : ℝ) (f : ℝ → ℝ) :
    shiftDiffOp τ f = fun t ↦ shiftPlus τ f t - f t := by rfl
@[simp, grind =] theorem shiftDiffOp_apply (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftDiffOp τ f t = f (t + τ) - f t := by rfl

/-- Global vanishing of $(S_+ - 1) f$ on $\mathbb{R}$ is equivalent to $\tau$-periodicity of $f$. -/
theorem shiftDiffOp_eq_zero_iff_periodic (τ : ℝ) (f : ℝ → ℝ) :
    (∀ t : ℝ, shiftDiffOp τ f t = 0) ↔ Function.Periodic f τ := by
  simp only [shiftDiffOp_apply, sub_eq_zero, Function.Periodic]

/-- The forward shift-sum operator $(S_+ + 1)(f)(t) = f(t + \tau) + f(t)$. -/
def shiftSumOp (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := shiftPlus τ f t + f t
theorem shiftSumOp_def (τ : ℝ) (f : ℝ → ℝ) :
    shiftSumOp τ f = fun t ↦ shiftPlus τ f t + f t := by rfl
@[simp, grind =] theorem shiftSumOp_apply (τ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftSumOp τ f t = f (t + τ) + f t := by rfl

/-- Any function $f : \mathbb{R} \to \mathbb{R}$ satisfying $(S_+ + 1) f = 0$ is $2\tau$-periodic.
-/
theorem periodic_two_mul_of_shiftSumOp_eq_zero {τ : ℝ} {f : ℝ → ℝ}
    (hSum : ∀ t : ℝ, shiftSumOp τ f t = 0) : Function.Periodic f (2 * τ) := by
  intro t
  have h1 := hSum t; have h2 := hSum (t + τ)
  simp only [shiftSumOp_apply] at h1 h2
  have hArg : t + 2 * τ = t + τ + τ := by ring
  rw [hArg]; linarith

/-- An eight-argument second-order lag jet quantity $J$ is a difference first integral of the
two-delay DODE $\ddot{u}^+ = F$ on $I$ if $(S_+ - 1) J = 0$ holds on $I$ along every solution. -/
def IsDifferenceFirstIntegral (τ : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (I : Set ℝ)
    (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ u : ℝ → ℝ, IsTwoDelaySecondOrderSolution τ F I u →
    ∀ t ∈ I, shiftDiffOp τ (evalSecondOrderLagJet τ u J) t = 0

theorem isDifferenceFirstIntegral_def (τ : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (I : Set ℝ)
    (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsDifferenceFirstIntegral τ F I J =
      ∀ u : ℝ → ℝ, IsTwoDelaySecondOrderSolution τ F I u →
        ∀ t ∈ I, shiftDiffOp τ (evalSecondOrderLagJet τ u J) t = 0 := by rfl

@[simp, grind =]
theorem isDifferenceFirstIntegral_iff (τ : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (I : Set ℝ)
    (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsDifferenceFirstIntegral τ F I J ↔
      ∀ u : ℝ → ℝ, IsTwoDelaySecondOrderSolution τ F I u →
        ∀ t ∈ I, shiftDiffOp τ (evalSecondOrderLagJet τ u J) t = 0 := by rfl

/-- On $\mathbb{R}$, a difference first integral $J$ evaluated along any global solution $u$ of the
two-delay DODE is $\tau$-periodic. -/
theorem periodic_evalSecondOrderLagJet_of_isDifferenceFirstIntegral {τ : ℝ}
    {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    {J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hInt : IsDifferenceFirstIntegral τ F Set.univ J)
    (hSol : IsTwoDelaySecondOrderSolution τ F Set.univ u) :
    Function.Periodic (evalSecondOrderLagJet τ u J) τ := by
  rw [← shiftDiffOp_eq_zero_iff_periodic]
  exact fun t ↦ hInt u hSol t trivial

/-! ### Subsection 3.2 Example: $\ddot{u}^+ = \ddot{u}^-$ and First Integrals -/

/-- Right-hand side $F = \ddot{u}^-$ defining the two-delay DODE $\ddot{u}^+ = \ddot{u}^-$. -/
def exampleSymmetricTwoDelayRHS : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ _ _ _ _ _ _ _ _ _ ddum ↦ ddum
theorem exampleSymmetricTwoDelayRHS_def :
    exampleSymmetricTwoDelayRHS = fun _ _ _ _ _ _ _ _ _ _ ddum ↦ ddum := by rfl
@[simp, grind =]
theorem exampleSymmetricTwoDelayRHS_apply (tp t tm up u um dup du dum ddu ddum : ℝ) :
    exampleSymmetricTwoDelayRHS tp t tm up u um dup du dum ddu ddum = ddum := by rfl

/-- The equation $\ddot{u}^+ = \ddot{u}^-$ satisfies `IsNondegenerateTwoDelayRHS`. -/
theorem isNondegenerateTwoDelayRHS_exampleSymmetricTwoDelayRHS :
    IsNondegenerateTwoDelayRHS exampleSymmetricTwoDelayRHS := by
  refine ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ?_⟩; simp

/-- The first-order jet quantity $I = \dot{u}^+ - \dot{u}^-$ for $\ddot{u}^+ = \ddot{u}^-$. -/
def exampleDiffIntegralJet : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ _ _ _ _ _ dup _ dum ↦ dup - dum
theorem exampleDiffIntegralJet_def :
    exampleDiffIntegralJet = fun _ _ _ _ _ _ dup _ dum ↦ dup - dum := by rfl
@[simp, grind =] theorem exampleDiffIntegralJet_apply (tp t tm up u um dup du dum : ℝ) :
    exampleDiffIntegralJet tp t tm up u um dup du dum = dup - dum := by rfl

theorem evalFirstOrderJet_exampleDiffIntegralJet (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    evalFirstOrderJet τ u exampleDiffIntegralJet t = deriv u (t + τ) - deriv u (t - τ) := by rfl

/-- Formal total derivative of $I = \dot{u}^+ - \dot{u}^-$ equals $\ddot{u}^+ - \ddot{u}^-$. -/
@[simp, grind =]
theorem totalDerivFirstOrderJet_exampleDiffIntegralJet
    (tp t tm up u um dup du dum ddup ddu ddum : ℝ) :
    totalDerivFirstOrderJet exampleDiffIntegralJet tp t tm up u um dup du dum ddup ddu ddum =
      ddup - ddum := by
  have hSub : deriv (fun s : ℝ ↦ s - dum) dup = 1 := by simp
  have hNeg : deriv (fun s : ℝ ↦ dup - s) dum = -1 := by simp
  simp [totalDerivFirstOrderJet, hSub, hNeg]; ring

/-- The quantity $I = \dot{u}^+ - \dot{u}^-$ is a differential first integral of
$\ddot{u}^+ = \ddot{u}^-$ on any domain $I \subseteq \mathbb{R}$. -/
theorem isDifferentialFirstIntegral_exampleDiffIntegralJet (τ : ℝ) (I : Set ℝ) :
    IsDifferentialFirstIntegral τ exampleSymmetricTwoDelayRHS I exampleDiffIntegralJet := by
  intro u hSol t ht
  have hEq := hSol t ht
  simp only [exampleSymmetricTwoDelayRHS_apply] at hEq
  simp [evalTotalDerivFirstOrderJet, hEq]

/-- Along any global solution $u$ of $\ddot{u}^+ = \ddot{u}^-$ with differentiable $u$ and
$\dot{u}$, $I(t) = \dot{u}(t + \tau) - \dot{u}(t - \tau)$ has zero derivative everywhere. -/
theorem deriv_evalFirstOrderJet_exampleDiffIntegralJet_eq_zero {τ : ℝ} {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u))
    (hSol : IsTwoDelaySecondOrderSolution τ exampleSymmetricTwoDelayRHS Set.univ u) (t : ℝ) :
    deriv (evalFirstOrderJet τ u exampleDiffIntegralJet) t = 0 := by
  have hK : Differentiable ℝ (uncurry9 exampleDiffIntegralJet) :=
    (differentiable_apply 6).sub (differentiable_apply 8)
  exact deriv_evalFirstOrderJet_eq_zero_of_isDifferentialFirstIntegral
    (isDifferentialFirstIntegral_exampleDiffIntegralJet τ Set.univ) hSol trivial (hK _)
    (hu (t + τ)) (hu t) (hu (t - τ)) (hdu (t + τ)) (hdu t) (hdu (t - τ))

/-- Symmetric second-order lag jet $J_+ = \ddot{u} + \ddot{u}^-$. -/
def exampleSumDifferenceIntegralJet : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ _ _ _ _ _ ddu ddum ↦ ddu + ddum
theorem exampleSumDifferenceIntegralJet_def :
    exampleSumDifferenceIntegralJet = fun _ _ _ _ _ _ ddu ddum ↦ ddu + ddum := by rfl
@[simp, grind =] theorem exampleSumDifferenceIntegralJet_apply (t tm u um du dum ddu ddum : ℝ) :
    exampleSumDifferenceIntegralJet t tm u um du dum ddu ddum = ddu + ddum := by rfl

/-- The symmetric sum $J_+ = \ddot{u} + \ddot{u}^-$ satisfies $(S_+ - 1) J_+ = 0$ on all solutions
of $\ddot{u}^+ = \ddot{u}^-$, so it is a genuine difference first integral. -/
theorem isDifferenceFirstIntegral_exampleSumDifferenceIntegralJet (τ : ℝ) (I : Set ℝ) :
    IsDifferenceFirstIntegral τ exampleSymmetricTwoDelayRHS I exampleSumDifferenceIntegralJet := by
  intro u hSol t ht
  have hEq := hSol t ht
  simp only [exampleSymmetricTwoDelayRHS_apply] at hEq
  simp only [shiftDiffOp_apply, evalSecondOrderLagJet_apply,
    exampleSumDifferenceIntegralJet_apply, add_sub_cancel_right]
  linarith

/-- Alternating second-order lag jet $J_- = \ddot{u} - \ddot{u}^-$ displayed in Subsection 3.2. -/
def examplePaperDifferenceIntegralJet : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ _ _ _ _ _ ddu ddum ↦ ddu - ddum
theorem examplePaperDifferenceIntegralJet_def :
    examplePaperDifferenceIntegralJet = fun _ _ _ _ _ _ ddu ddum ↦ ddu - ddum := by rfl
@[simp, grind =] theorem examplePaperDifferenceIntegralJet_apply (t tm u um du dum ddu ddum : ℝ) :
    examplePaperDifferenceIntegralJet t tm u um du dum ddu ddum = ddu - ddum := by rfl

/-- Along any solution of $\ddot{u}^+ = \ddot{u}^-$, $J_- = \ddot{u} - \ddot{u}^-$ satisfies the
anti-periodic shift relation $(S_+ + 1) J_- = 0$. -/
theorem shiftSumOp_examplePaperDifferenceIntegralJet_eq_zero {τ : ℝ} {I : Set ℝ} {u : ℝ → ℝ}
    (hSol : IsTwoDelaySecondOrderSolution τ exampleSymmetricTwoDelayRHS I u) (t : ℝ) (ht : t ∈ I) :
    shiftSumOp τ (evalSecondOrderLagJet τ u examplePaperDifferenceIntegralJet) t = 0 := by
  have hEq := hSol t ht
  simp only [exampleSymmetricTwoDelayRHS_apply] at hEq
  simp only [shiftSumOp_apply, evalSecondOrderLagJet_apply,
    examplePaperDifferenceIntegralJet_apply, add_sub_cancel_right]
  linarith

/-- Along any global solution of $\ddot{u}^+ = \ddot{u}^-$, $J_- = \ddot{u} - \ddot{u}^-$ is
periodic with period $2\tau$. -/
theorem periodic_two_mul_examplePaperDifferenceIntegralJet {τ : ℝ} {u : ℝ → ℝ}
    (hSol : IsTwoDelaySecondOrderSolution τ exampleSymmetricTwoDelayRHS Set.univ u) :
    Function.Periodic (evalSecondOrderLagJet τ u examplePaperDifferenceIntegralJet) (2 * τ) :=
  periodic_two_mul_of_shiftSumOp_eq_zero fun t ↦
    shiftSumOp_examplePaperDifferenceIntegralJet_eq_zero hSol t trivial

/-- Smooth trajectory $u(t) = -\cos t$ serving as a counterexample solution for $J_-$ at
$\tau = \pi > 0$. -/
noncomputable def exampleCounterexampleSol (t : ℝ) : ℝ := -Real.cos t
theorem exampleCounterexampleSol_def : exampleCounterexampleSol = fun t ↦ -Real.cos t := by rfl
@[simp, grind =] theorem exampleCounterexampleSol_apply (t : ℝ) :
    exampleCounterexampleSol t = -Real.cos t := by rfl

/-- Smoothness ($C^\infty$) of `exampleCounterexampleSol`. -/
theorem contDiff_exampleCounterexampleSol :
    ContDiff ℝ (⊤ : ℕ∞) exampleCounterexampleSol := Real.contDiff_cos.neg

@[simp] theorem deriv_exampleCounterexampleSol : deriv exampleCounterexampleSol = Real.sin := by
  ext t
  rw [exampleCounterexampleSol_def]
  have hd := (Real.hasDerivAt_cos t).neg; rw [neg_neg] at hd; exact hd.deriv

theorem deriv_deriv_exampleCounterexampleSol (t : ℝ) :
    deriv (deriv exampleCounterexampleSol) t = Real.cos t := by
  rw [deriv_exampleCounterexampleSol, Real.deriv_sin]

/-- At shift $\tau = \pi > 0$, $u(t) = -\cos t$ solves $\ddot{u}^+ = \ddot{u}^-$ on $\mathbb{R}$.
-/
theorem isTwoDelaySecondOrderSolution_exampleCounterexampleSol :
    IsTwoDelaySecondOrderSolution Real.pi exampleSymmetricTwoDelayRHS Set.univ
      exampleCounterexampleSol := by
  intro t _
  simp only [deriv_deriv_exampleCounterexampleSol, exampleSymmetricTwoDelayRHS_apply,
    Real.cos_add_pi, Real.cos_sub_pi]

/-- On the smooth solution $u(t) = -\cos t$ with $\tau = \pi > 0$, $(S_+ - 1)(\ddot{u} -
\ddot{u}^-)(0) = -4$. -/
theorem shiftDiffOp_examplePaperDifferenceIntegralJet_counterexample :
    shiftDiffOp Real.pi
      (evalSecondOrderLagJet Real.pi exampleCounterexampleSol
        examplePaperDifferenceIntegralJet) 0 = -4 := by
  simp only [shiftDiffOp_apply, evalSecondOrderLagJet_apply,
    examplePaperDifferenceIntegralJet_apply, deriv_deriv_exampleCounterexampleSol, zero_add,
    zero_sub, Real.cos_pi, Real.cos_zero, Real.cos_neg]
  norm_num

/-- At shift $\tau = \pi > 0$, $J_- = \ddot{u} - \ddot{u}^-$ is not a difference first integral of
$\ddot{u}^+ = \ddot{u}^-$. -/
theorem not_isDifferenceFirstIntegral_examplePaperDifferenceIntegralJet :
    ¬ IsDifferenceFirstIntegral Real.pi exampleSymmetricTwoDelayRHS Set.univ
        examplePaperDifferenceIntegralJet := by
  intro hInt
  have hZero := hInt exampleCounterexampleSol
    isTwoDelaySecondOrderSolution_exampleCounterexampleSol 0 trivial
  rw [shiftDiffOp_examplePaperDifferenceIntegralJet_counterexample] at hZero
  norm_num at hZero

end Papers.arxiv_2510_25391
end
