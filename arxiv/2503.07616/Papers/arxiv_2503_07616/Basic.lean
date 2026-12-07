module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashot Djrbashian, Milena Safaryan, "An
   Alternate Method for Finding Particular Solutions of Nonhomegeneous Differential Equations",
   arXiv:2503.07616 (v2), https://arxiv.org/abs/2503.07616. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differential Operator Approach for Linear Constant-Coefficient ODEs

Formalizes Sections 1 and 2 of Ashot Djrbashian and Milena Safaryan,
*An Alternate Method for Finding Particular Solutions of Nonhomegeneous Differential Equations*
(`arXiv:2503.07616v2`), developing the Differential Operator Approach (DOA) over any `RCLike`
scalar field `𝕜` (covering both `ℝ` and `ℂ`).

## Main declarations

- `diffOp`: first-order differentiation operator `D f = deriv f`.
- `shiftOp`: shifted first-order linear differential operator `(D - r I) f = deriv f - r * f`.
- `secondOrderOp`: second-order constant-coefficient operator `(D^2 + a D + b I) y`.
- `charPoly`: characteristic polynomial `X^2 + C a * X + C b`.
- `shiftOp_comp_eq_secondOrderOp`: operator factorization
  `(D - r₁ I)((D - r₂ I) y) = (D^2 + a D + b I) y` when `r₁ + r₂ = -a` and `r₁ * r₂ = b`.
- `firstOrderAntiderivSol` & `firstOrderParticular`: first-order integrating-factor particular
  solutions in both antiderivative and definite-integral form.
- `secondOrderAntiderivSol` & `secondOrderParticular`: sequential double-integral particular
  solution for second-order constant-coefficient linear ODEs.
- `iterShiftOp` & `iterShiftParticular`: inductive $n$-th order DOA factorization and particular
  solution for arbitrary root lists `rs : List 𝕜`.

## Source correspondence

- `Nonhomogeneous_equations.tex`, Section 1, eq. `(1)` (lines 46–50): linear superposition and
  $n$-th order constant-coefficient nonhomogeneous ODEs.
- `Nonhomogeneous_equations.tex`, Section 2, eqs. `(2)–(4)` (lines 53–76): characteristic
  polynomial factoring `p(r) = r^2 + a r + b = (r - r₁)(r - r₂)` and operator composition
  `(D - r₁ I)(D - r₂ I) y = q`.
- `Nonhomogeneous_equations.tex`, Section 2, eqs. `(5)–(7)` (lines 78–96): reduction to two
  sequential first-order equations and the nested integrating-factor formula
  `y_p(t) = exp(r₂ t) ∫ exp((r₁ - r₂) t) (∫ exp(-r₁ t) q(t) dt) dt`, plus $n$-th order extension.
-/

public section

namespace Papers.arxiv_2503_07616

open Polynomial MeasureTheory intervalIntegral

section Operators

variable {𝕜 : Type*} [RCLike 𝕜]

/-- First-order differentiation operator `D f = deriv f` on `ℝ → 𝕜`. -/
@[expose] noncomputable def diffOp (f : ℝ → 𝕜) (t : ℝ) : 𝕜 :=
  deriv f t

/-- Unfolded definition of `diffOp`. -/
theorem diffOp_def (f : ℝ → 𝕜) : diffOp f = deriv f :=
  rfl

@[simp]
theorem diffOp_apply (f : ℝ → 𝕜) (t : ℝ) : diffOp f t = deriv f t :=
  rfl

/-- Shifted first-order differential operator `(D - r I) f = f' - r f`. -/
@[expose] noncomputable def shiftOp (r : 𝕜) (f : ℝ → 𝕜) (t : ℝ) : 𝕜 :=
  diffOp f t - r * f t

/-- Unfolded definition of `shiftOp`. -/
theorem shiftOp_def (r : 𝕜) (f : ℝ → 𝕜) : shiftOp r f = fun t ↦ deriv f t - r * f t :=
  rfl

@[simp]
theorem shiftOp_apply (r : 𝕜) (f : ℝ → 𝕜) (t : ℝ) : shiftOp r f t = deriv f t - r * f t :=
  rfl

/-- Second-order constant-coefficient differential operator `(D^2 + a D + b I) y`. -/
@[expose] noncomputable def secondOrderOp (a b : 𝕜) (y : ℝ → 𝕜) (t : ℝ) : 𝕜 :=
  diffOp (diffOp y) t + a * diffOp y t + b * y t

/-- Unfolded definition of `secondOrderOp`. -/
theorem secondOrderOp_def (a b : 𝕜) (y : ℝ → 𝕜) :
    secondOrderOp a b y = fun t ↦ deriv (deriv y) t + a * deriv y t + b * y t :=
  rfl

@[simp]
theorem secondOrderOp_apply (a b : 𝕜) (y : ℝ → 𝕜) (t : ℝ) :
    secondOrderOp a b y t = deriv (deriv y) t + a * deriv y t + b * y t :=
  rfl

/-- Characteristic polynomial `p(r) = r^2 + a r + b` associated to `y'' + a y' + b y = q(t)`. -/
@[expose] noncomputable def charPoly (a b : 𝕜) : 𝕜[X] :=
  X ^ 2 + C a * X + C b

/-- Unfolded definition of `charPoly`. -/
theorem charPoly_def (a b : 𝕜) : charPoly a b = X ^ 2 + C a * X + C b :=
  rfl

@[simp]
theorem charPoly_eval (a b r : 𝕜) : (charPoly a b).eval r = r ^ 2 + a * r + b := by
  simp [charPoly]

/-- Factorization of the characteristic polynomial `p(r) = (r - r₁)(r - r₂)` via Vieta's
relations `r₁ + r₂ = -a` and `r₁ * r₂ = b`. -/
theorem charPoly_eq_mul_of_roots {a b r₁ r₂ : 𝕜} (hsum : r₁ + r₂ = -a) (hprod : r₁ * r₂ = b) :
    charPoly a b = (X - C r₁) * (X - C r₂) := by
  have ha : a = -(r₁ + r₂) := by
    calc
      a = -(-a) := (neg_neg a).symm
      _ = -(r₁ + r₂) := by rw [hsum]
  have hb : b = r₁ * r₂ := hprod.symm
  rw [ha, hb]
  simp only [charPoly, map_neg, map_add, map_mul]
  ring

/-- Additivity of `shiftOp r` at a point `t` where both functions are differentiable. -/
theorem shiftOp_add {r : 𝕜} {f g : ℝ → 𝕜} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    shiftOp r (f + g) t = shiftOp r f t + shiftOp r g t := by
  simp only [shiftOp_apply, Pi.add_apply, deriv_add hf hg]
  ring

/-- Homogeneity of `shiftOp r` at a point `t` where `f` is differentiable. -/
theorem shiftOp_smul {r c : 𝕜} {f : ℝ → 𝕜} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    shiftOp r (fun s ↦ c * f s) t = c * shiftOp r f t := by
  have hd : deriv (fun s ↦ c * f s) t = c * deriv f t :=
    (hf.hasDerivAt.const_mul c).deriv
  simp only [shiftOp_apply, hd]
  ring

/-- Superposition principle for `secondOrderOp`: adding a homogeneous solution `y_h` to a
particular solution `y_p` yields a solution to the same nonhomogeneous equation. -/
theorem secondOrderOp_add_homog {a b : 𝕜} {y_h y_p q : ℝ → 𝕜} {t : ℝ}
    (hyh₁ : ∀ᶠ s in nhds t, DifferentiableAt ℝ y_h s)
    (hyh₂ : DifferentiableAt ℝ (deriv y_h) t)
    (hyp₁ : ∀ᶠ s in nhds t, DifferentiableAt ℝ y_p s)
    (hyp₂ : DifferentiableAt ℝ (deriv y_p) t)
    (hhom : secondOrderOp a b y_h t = 0) (hpart : secondOrderOp a b y_p t = q t) :
    secondOrderOp a b (y_h + y_p) t = q t := by
  have hsum : deriv (y_h + y_p) =ᶠ[nhds t] deriv y_h + deriv y_p := by
    filter_upwards [hyh₁, hyp₁] with s hs₁ hs₂
    exact deriv_add hs₁ hs₂
  have hd2 : deriv (deriv (y_h + y_p)) t = deriv (deriv y_h) t + deriv (deriv y_p) t := by
    rw [hsum.deriv_eq, deriv_add hyh₂ hyp₂]
  have hd1 : deriv (y_h + y_p) t = deriv y_h t + deriv y_p t :=
    deriv_add hyh₁.self_of_nhds hyp₁.self_of_nhds
  simp only [secondOrderOp_apply, Pi.add_apply, hd1, hd2] at hhom hpart ⊢
  linear_combination hhom + hpart

/-- Composition `(D - r₁ I)((D - r₂ I) y)` expands to `y'' - (r₁ + r₂) y' + (r₁ r₂) y`. -/
theorem shiftOp_comp_apply {r₁ r₂ : 𝕜} {y : ℝ → 𝕜} {t : ℝ}
    (hy₁ : ∀ᶠ s in nhds t, DifferentiableAt ℝ y s)
    (hy₂ : DifferentiableAt ℝ (deriv y) t) :
    shiftOp r₁ (shiftOp r₂ y) t =
      deriv (deriv y) t - (r₁ + r₂) * deriv y t + r₁ * r₂ * y t := by
  have hsub : HasDerivAt (fun s ↦ deriv y s - r₂ * y s) (deriv (deriv y) t - r₂ * deriv y t) t :=
    hy₂.hasDerivAt.sub (hy₁.self_of_nhds.hasDerivAt.const_mul r₂)
  have hd : deriv (shiftOp r₂ y) t = deriv (deriv y) t - r₂ * deriv y t := hsub.deriv
  simp only [shiftOp_apply, hd]
  ring

/-- Operator factorization `(D - r₁ I)((D - r₂ I) y) = (D^2 + a D + b I) y` when `r₁` and `r₂`
satisfy `r₁ + r₂ = -a` and `r₁ * r₂ = b`. -/
theorem shiftOp_comp_eq_secondOrderOp {a b r₁ r₂ : 𝕜} {y : ℝ → 𝕜} {t : ℝ}
    (hsum : r₁ + r₂ = -a) (hprod : r₁ * r₂ = b)
    (hy₁ : ∀ᶠ s in nhds t, DifferentiableAt ℝ y s)
    (hy₂ : DifferentiableAt ℝ (deriv y) t) :
    shiftOp r₁ (shiftOp r₂ y) t = secondOrderOp a b y t := by
  rw [shiftOp_comp_apply hy₁ hy₂, secondOrderOp_apply]
  have ha : a = -(r₁ + r₂) := by
    calc
      a = -(-a) := (neg_neg a).symm
      _ = -(r₁ + r₂) := by rw [hsum]
  have hb : b = r₁ * r₂ := hprod.symm
  rw [ha, hb]
  ring

/-- Commutativity of constant-coefficient first-order factors `(D - r₁ I)` and `(D - r₂ I)`
acting on twice-differentiable functions. -/
theorem shiftOp_comm {r₁ r₂ : 𝕜} {y : ℝ → 𝕜} {t : ℝ}
    (hy₁ : ∀ᶠ s in nhds t, DifferentiableAt ℝ y s)
    (hy₂ : DifferentiableAt ℝ (deriv y) t) :
    shiftOp r₁ (shiftOp r₂ y) t = shiftOp r₂ (shiftOp r₁ y) t := by
  rw [shiftOp_comp_apply hy₁ hy₂, shiftOp_comp_apply hy₁ hy₂]
  ring

end Operators

section IntegratingFactor

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma hasDerivAt_exp_smul (r : 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • r)) (NormedSpace.exp (t • r) * r) t :=
  hasDerivAt_exp_smul_const r t

private lemma exp_smul_add_cancel (r : 𝕜) (t : ℝ) :
    NormedSpace.exp (t • r) * NormedSpace.exp (t • (-r)) = 1 := by
  rw [← NormedSpace.exp_add_of_commute (Commute.all _ _), ← smul_add, add_neg_cancel,
    smul_zero, NormedSpace.exp_zero]

/-- Antiderivative form of the first-order particular solution `y(t) = exp(r t) Φ(t)` where
`Φ'(t) = exp(-r t) q(t)` (`Nonhomogeneous_equations.tex`, eqs. `(5)–(6)`). -/
@[expose] noncomputable def firstOrderAntiderivSol (r : 𝕜) (Φ : ℝ → 𝕜) (t : ℝ) : 𝕜 :=
  NormedSpace.exp (t • r) * Φ t

/-- Unfolded definition of `firstOrderAntiderivSol`. -/
theorem firstOrderAntiderivSol_def (r : 𝕜) (Φ : ℝ → 𝕜) :
    firstOrderAntiderivSol r Φ = fun t ↦ NormedSpace.exp (t • r) * Φ t :=
  rfl

@[simp]
theorem firstOrderAntiderivSol_apply (r : 𝕜) (Φ : ℝ → 𝕜) (t : ℝ) :
    firstOrderAntiderivSol r Φ t = NormedSpace.exp (t • r) * Φ t :=
  rfl

/-- Derivative formula for `firstOrderAntiderivSol`: if `Φ'(t) = exp(-r t) * q(t)`, then
`(exp(r t) Φ(t))' = r * exp(r t) Φ(t) + q(t)`. -/
theorem hasDerivAt_firstOrderAntiderivSol {r : 𝕜} {Φ q : ℝ → 𝕜} {t : ℝ}
    (hΦ : HasDerivAt Φ (NormedSpace.exp (t • (-r)) * q t) t) :
    HasDerivAt (firstOrderAntiderivSol r Φ) (r * firstOrderAntiderivSol r Φ t + q t) t := by
  have hprod := (hasDerivAt_exp_smul r t).mul hΦ
  have hval : NormedSpace.exp (t • r) * r * Φ t +
      NormedSpace.exp (t • r) * (NormedSpace.exp (t • (-r)) * q t) =
      r * firstOrderAntiderivSol r Φ t + q t := by
    calc
      NormedSpace.exp (t • r) * r * Φ t +
          NormedSpace.exp (t • r) * (NormedSpace.exp (t • (-r)) * q t)
        = r * (NormedSpace.exp (t • r) * Φ t) +
            (NormedSpace.exp (t • r) * NormedSpace.exp (t • (-r))) * q t := by ring
      _ = r * firstOrderAntiderivSol r Φ t + 1 * q t := by
            rw [exp_smul_add_cancel r t, firstOrderAntiderivSol_apply]
      _ = r * firstOrderAntiderivSol r Φ t + q t := by ring
  simpa only [firstOrderAntiderivSol_def, Pi.mul_def, hval] using hprod

/-- `firstOrderAntiderivSol r Φ` solves `(D - r I) y = q` whenever `Φ'(t) = exp(-r t) q(t)`. -/
theorem shiftOp_firstOrderAntiderivSol {r : 𝕜} {Φ q : ℝ → 𝕜} {t : ℝ}
    (hΦ : HasDerivAt Φ (NormedSpace.exp (t • (-r)) * q t) t) :
    shiftOp r (firstOrderAntiderivSol r Φ) t = q t := by
  rw [shiftOp_apply, (hasDerivAt_firstOrderAntiderivSol hΦ).deriv]
  ring

/-- Canonical definite-integral particular solution to `(D - r I) y = q` anchored at `t₀`:
`y(t) = exp(r t) ∫ s in t₀..t, exp(-r s) q(s)` (`Nonhomogeneous_equations.tex`, eqs. `(5)–(6)`). -/
@[expose] noncomputable def firstOrderParticular (r : 𝕜) (q : ℝ → 𝕜) (t₀ t : ℝ) : 𝕜 :=
  firstOrderAntiderivSol r (fun u ↦ ∫ s in t₀..u, NormedSpace.exp (s • (-r)) * q s) t

/-- Unfolded definition of `firstOrderParticular`. -/
theorem firstOrderParticular_def (r : 𝕜) (q : ℝ → 𝕜) (t₀ : ℝ) :
    firstOrderParticular r q t₀ =
      fun t ↦ NormedSpace.exp (t • r) * ∫ s in t₀..t, NormedSpace.exp (s • (-r)) * q s :=
  rfl

@[simp]
theorem firstOrderParticular_apply (r : 𝕜) (q : ℝ → 𝕜) (t₀ t : ℝ) :
    firstOrderParticular r q t₀ t =
      NormedSpace.exp (t • r) * ∫ s in t₀..t, NormedSpace.exp (s • (-r)) * q s :=
  rfl

theorem firstOrderParticular_self (r : 𝕜) (q : ℝ → 𝕜) (t₀ : ℝ) :
    firstOrderParticular r q t₀ t₀ = 0 := by
  simp [firstOrderParticular_apply]

/-- Derivative of `firstOrderParticular r q t₀` when `q` is continuous. -/
theorem hasDerivAt_firstOrderParticular (r : 𝕜) {q : ℝ → 𝕜} (hq : Continuous q) (t₀ t : ℝ) :
    HasDerivAt (firstOrderParticular r q t₀) (r * firstOrderParticular r q t₀ t + q t) t := by
  have hint : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • (-r)) * q s) :=
    ((Differentiable.continuous fun s ↦ differentiableAt_exp_smul_const (-r) s).mul hq)
  exact hasDerivAt_firstOrderAntiderivSol (hint.integral_hasStrictDerivAt t₀ t).hasDerivAt

/-- `firstOrderParticular r q t₀` is globally differentiable when `q` is continuous. -/
theorem differentiable_firstOrderParticular (r : 𝕜) {q : ℝ → 𝕜} (hq : Continuous q) (t₀ : ℝ) :
    Differentiable ℝ (firstOrderParticular r q t₀) :=
  fun t ↦ (hasDerivAt_firstOrderParticular r hq t₀ t).differentiableAt

/-- `firstOrderParticular r q t₀` solves `(D - r I) y = q` everywhere on `ℝ`. -/
theorem shiftOp_firstOrderParticular (r : 𝕜) {q : ℝ → 𝕜} (hq : Continuous q) (t₀ t : ℝ) :
    shiftOp r (firstOrderParticular r q t₀) t = q t := by
  rw [shiftOp_apply, (hasDerivAt_firstOrderParticular r hq t₀ t).deriv]
  ring

/-- Continuity of `firstOrderParticular r q t₀` when `q` is continuous. -/
theorem continuous_firstOrderParticular (r : 𝕜) {q : ℝ → 𝕜} (hq : Continuous q) (t₀ : ℝ) :
    Continuous (firstOrderParticular r q t₀) :=
  (differentiable_firstOrderParticular r hq t₀).continuous

/-- Antiderivative form of the second-order DOA particular solution
`y_p(t) = exp(r₂ t) Φ₂(t)` where `Φ₁'(t) = exp(-r₁ t) q(t)` and
`Φ₂'(t) = exp((r₁ - r₂) t) Φ₁(t)` (`Nonhomogeneous_equations.tex`, eq. `(7)`). -/
@[expose] noncomputable def secondOrderAntiderivSol (r₂ : 𝕜) (Φ₂ : ℝ → 𝕜) (t : ℝ) : 𝕜 :=
  firstOrderAntiderivSol r₂ Φ₂ t

/-- Unfolded definition of `secondOrderAntiderivSol`. -/
theorem secondOrderAntiderivSol_def (r₂ : 𝕜) (Φ₂ : ℝ → 𝕜) :
    secondOrderAntiderivSol r₂ Φ₂ = fun t ↦ NormedSpace.exp (t • r₂) * Φ₂ t :=
  rfl

@[simp]
theorem secondOrderAntiderivSol_apply (r₂ : 𝕜) (Φ₂ : ℝ → 𝕜) (t : ℝ) :
    secondOrderAntiderivSol r₂ Φ₂ t = NormedSpace.exp (t • r₂) * Φ₂ t :=
  rfl

/-- Antiderivative DOA theorem (`Nonhomogeneous_equations.tex`, eqs. `(4)–(7)`):
if `Φ₁'(s) = exp(-r₁ s) q(s)` and `Φ₂'(s) = exp((r₁ - r₂) s) Φ₁(s)` near `t`, then
`y_p(t) = exp(r₂ t) Φ₂(t)` satisfies `y_p'' + a y_p' + b y_p = q(t)`. -/
theorem secondOrderOp_secondOrderAntiderivSol {a b r₁ r₂ : 𝕜} {Φ₁ Φ₂ q : ℝ → 𝕜} {t : ℝ}
    (hsum : r₁ + r₂ = -a) (hprod : r₁ * r₂ = b)
    (hΦ₁ : ∀ᶠ s in nhds t, HasDerivAt Φ₁ (NormedSpace.exp (s • (-r₁)) * q s) s)
    (hΦ₂ : ∀ᶠ s in nhds t, HasDerivAt Φ₂ (NormedSpace.exp (s • (r₁ - r₂)) * Φ₁ s) s) :
    secondOrderOp a b (secondOrderAntiderivSol r₂ Φ₂) t = q t := by
  have hΦ₂' : ∀ᶠ s in nhds t,
      HasDerivAt Φ₂ (NormedSpace.exp (s • (-r₂)) * firstOrderAntiderivSol r₁ Φ₁ s) s := by
    filter_upwards [hΦ₂] with s hs
    have hsplit : NormedSpace.exp (s • (r₁ - r₂)) * Φ₁ s =
        NormedSpace.exp (s • (-r₂)) * firstOrderAntiderivSol r₁ Φ₁ s := by
      calc
        NormedSpace.exp (s • (r₁ - r₂)) * Φ₁ s
          = (NormedSpace.exp (s • (-r₂)) * NormedSpace.exp (s • r₁)) * Φ₁ s := by
              rw [← NormedSpace.exp_add_of_commute (Commute.all _ _), ← smul_add]
              congr 3
              ring
        _ = NormedSpace.exp (s • (-r₂)) * firstOrderAntiderivSol r₁ Φ₁ s := by
              rw [firstOrderAntiderivSol_apply]
              ring
    rwa [hsplit] at hs
  have hy_loc : ∀ᶠ s in nhds t,
      HasDerivAt (secondOrderAntiderivSol r₂ Φ₂)
        (r₂ * secondOrderAntiderivSol r₂ Φ₂ s + firstOrderAntiderivSol r₁ Φ₁ s) s := by
    filter_upwards [hΦ₂'] with s hs
    exact hasDerivAt_firstOrderAntiderivSol hs
  have hy₁ : ∀ᶠ s in nhds t, DifferentiableAt ℝ (secondOrderAntiderivSol r₂ Φ₂) s :=
    hy_loc.mono fun _ h ↦ h.differentiableAt
  have hshift : shiftOp r₂ (secondOrderAntiderivSol r₂ Φ₂) =ᶠ[nhds t]
      firstOrderAntiderivSol r₁ Φ₁ := by
    filter_upwards [hy_loc] with s hs
    rw [shiftOp_apply, hs.deriv]
    ring
  have hy₂ : DifferentiableAt ℝ (deriv (secondOrderAntiderivSol r₂ Φ₂)) t := by
    have h1 : DifferentiableAt ℝ (firstOrderAntiderivSol r₁ Φ₁) t :=
      (hasDerivAt_firstOrderAntiderivSol hΦ₁.self_of_nhds).differentiableAt
    have h2 : DifferentiableAt ℝ (shiftOp r₂ (secondOrderAntiderivSol r₂ Φ₂)) t :=
      h1.congr_of_eventuallyEq hshift
    have h3 : DifferentiableAt ℝ (fun s ↦ r₂ * secondOrderAntiderivSol r₂ Φ₂ s) t :=
      (hy₁.self_of_nhds.hasDerivAt.const_mul r₂).differentiableAt
    have heq : deriv (secondOrderAntiderivSol r₂ Φ₂) =
        fun s ↦ shiftOp r₂ (secondOrderAntiderivSol r₂ Φ₂) s +
          r₂ * secondOrderAntiderivSol r₂ Φ₂ s := by
      ext s
      simp [shiftOp_apply]
    rw [heq]
    exact h2.add h3
  rw [← shiftOp_comp_eq_secondOrderOp hsum hprod hy₁ hy₂, shiftOp_apply, hshift.deriv_eq,
    hshift.self_of_nhds]
  exact shiftOp_firstOrderAntiderivSol hΦ₁.self_of_nhds

/-- Canonical double-integral particular solution to `(D - r₁ I)(D - r₂ I) y = q` anchored at `t₀`:
`y_p(t) = exp(r₂ t) ∫ s in t₀..t, exp((r₁ - r₂) s) (∫ u in t₀..s, exp(-r₁ u) q(u))`
(`Nonhomogeneous_equations.tex`, eq. `(7)`). -/
@[expose] noncomputable def secondOrderParticular (r₁ r₂ : 𝕜) (q : ℝ → 𝕜) (t₀ t : ℝ) : 𝕜 :=
  NormedSpace.exp (t • r₂) *
    ∫ s in t₀..t, NormedSpace.exp (s • (r₁ - r₂)) *
      ∫ u in t₀..s, NormedSpace.exp (u • (-r₁)) * q u

/-- Unfolded definition of `secondOrderParticular`. -/
theorem secondOrderParticular_def (r₁ r₂ : 𝕜) (q : ℝ → 𝕜) (t₀ : ℝ) :
    secondOrderParticular r₁ r₂ q t₀ =
      fun t ↦ NormedSpace.exp (t • r₂) *
        ∫ s in t₀..t, NormedSpace.exp (s • (r₁ - r₂)) *
          ∫ u in t₀..s, NormedSpace.exp (u • (-r₁)) * q u :=
  rfl

@[simp]
theorem secondOrderParticular_apply (r₁ r₂ : 𝕜) (q : ℝ → 𝕜) (t₀ t : ℝ) :
    secondOrderParticular r₁ r₂ q t₀ t =
      NormedSpace.exp (t • r₂) *
        ∫ s in t₀..t, NormedSpace.exp (s • (r₁ - r₂)) *
          ∫ u in t₀..s, NormedSpace.exp (u • (-r₁)) * q u :=
  rfl

/-- `secondOrderParticular` equals sequential application of `firstOrderParticular`. -/
theorem secondOrderParticular_eq_iter (r₁ r₂ : 𝕜) (q : ℝ → 𝕜) (t₀ : ℝ) :
    secondOrderParticular r₁ r₂ q t₀ =
      firstOrderParticular r₂ (firstOrderParticular r₁ q t₀) t₀ := by
  ext t
  simp only [secondOrderParticular_apply, firstOrderParticular_apply]
  congr 1
  refine integral_congr fun s _ ↦ ?_
  calc
    NormedSpace.exp (s • (r₁ - r₂)) * ∫ u in t₀..s, NormedSpace.exp (u • (-r₁)) * q u
      = (NormedSpace.exp (s • (-r₂)) * NormedSpace.exp (s • r₁)) *
          ∫ u in t₀..s, NormedSpace.exp (u • (-r₁)) * q u := by
          rw [← NormedSpace.exp_add_of_commute (Commute.all _ _), ← smul_add]
          congr 3
          ring
    _ = NormedSpace.exp (s • (-r₂)) *
          (NormedSpace.exp (s • r₁) * ∫ u in t₀..s, NormedSpace.exp (u • (-r₁)) * q u) := by
          ring

theorem secondOrderParticular_self (r₁ r₂ : 𝕜) (q : ℝ → 𝕜) (t₀ : ℝ) :
    secondOrderParticular r₁ r₂ q t₀ t₀ = 0 := by
  simp [secondOrderParticular_apply]

/-- Inner first-order reduction `(D - r₂ I) y_p = φ` (`Nonhomogeneous_equations.tex`, eq. `(6)`). -/
theorem shiftOp_secondOrderParticular (r₁ r₂ : 𝕜) {q : ℝ → 𝕜} (hq : Continuous q) (t₀ t : ℝ) :
    shiftOp r₂ (secondOrderParticular r₁ r₂ q t₀) t = firstOrderParticular r₁ q t₀ t := by
  rw [secondOrderParticular_eq_iter]
  exact shiftOp_firstOrderParticular r₂ (continuous_firstOrderParticular r₁ hq t₀) t₀ t

@[simp]
theorem deriv_secondOrderParticular_self (r₁ r₂ : 𝕜) {q : ℝ → 𝕜} (hq : Continuous q) (t₀ : ℝ) :
    deriv (secondOrderParticular r₁ r₂ q t₀) t₀ = 0 := by
  have h := shiftOp_secondOrderParticular r₁ r₂ hq t₀ t₀
  simp only [shiftOp_apply, secondOrderParticular_self, firstOrderParticular_self, mul_zero,
    sub_zero] at h
  exact h

/-- Main second-order DOA theorem (`Nonhomogeneous_equations.tex`, eqs. `(2)–(7)`):
for any continuous forcing `q : ℝ → 𝕜` and characteristic roots `r₁, r₂` with `r₁ + r₂ = -a`
and `r₁ * r₂ = b`, `secondOrderParticular r₁ r₂ q t₀` solves `y'' + a y' + b y = q(t)`
everywhere on `ℝ`. -/
theorem secondOrderOp_secondOrderParticular {a b r₁ r₂ : 𝕜} {q : ℝ → 𝕜}
    (hsum : r₁ + r₂ = -a) (hprod : r₁ * r₂ = b) (hq : Continuous q) (t₀ t : ℝ) :
    secondOrderOp a b (secondOrderParticular r₁ r₂ q t₀) t = q t := by
  have hφ_diff : Differentiable ℝ (firstOrderParticular r₁ q t₀) :=
    differentiable_firstOrderParticular r₁ hq t₀
  have hφ_cont : Continuous (firstOrderParticular r₁ q t₀) := hφ_diff.continuous
  have hy_diff : Differentiable ℝ (secondOrderParticular r₁ r₂ q t₀) := by
    rw [secondOrderParticular_eq_iter]
    exact differentiable_firstOrderParticular r₂ hφ_cont t₀
  have hshift_eq : shiftOp r₂ (secondOrderParticular r₁ r₂ q t₀) =
      firstOrderParticular r₁ q t₀ := by
    ext s
    exact shiftOp_secondOrderParticular r₁ r₂ hq t₀ s
  have hy₂ : DifferentiableAt ℝ (deriv (secondOrderParticular r₁ r₂ q t₀)) t := by
    have heq : deriv (secondOrderParticular r₁ r₂ q t₀) =
        fun s ↦ firstOrderParticular r₁ q t₀ s + r₂ * secondOrderParticular r₁ r₂ q t₀ s := by
      ext s
      have hs := congr_fun hshift_eq s
      simp only [shiftOp_apply] at hs
      linear_combination hs
    rw [heq]
    exact (hφ_diff t).add ((hy_diff t).hasDerivAt.const_mul r₂).differentiableAt
  rw [← shiftOp_comp_eq_secondOrderOp hsum hprod (Filter.Eventually.of_forall hy_diff) hy₂,
    hshift_eq]
  exact shiftOp_firstOrderParticular r₁ hq t₀ t

/-- Inductive $n$-th order factored differential operator
`(D - r₁ I) ⋯ (D - rₙ I) y` (`Nonhomogeneous_equations.tex`, eq. `(1)` and line 95). -/
@[expose] noncomputable def iterShiftOp : List 𝕜 → (ℝ → 𝕜) → (ℝ → 𝕜)
  | [], y => y
  | r :: rs, y => shiftOp r (iterShiftOp rs y)

@[simp]
theorem iterShiftOp_nil (y : ℝ → 𝕜) : iterShiftOp ([] : List 𝕜) y = y :=
  rfl

@[simp]
theorem iterShiftOp_cons (r : 𝕜) (rs : List 𝕜) (y : ℝ → 𝕜) :
    iterShiftOp (r :: rs) y = shiftOp r (iterShiftOp rs y) :=
  rfl

/-- Inductive $n$-th order DOA particular solution obtained by repeated first-order integration
from left to right along the list of characteristic roots (`Nonhomogeneous_equations.tex`,
line 95). -/
@[expose] noncomputable def iterShiftParticular : List 𝕜 → (ℝ → 𝕜) → ℝ → (ℝ → 𝕜)
  | [], q, _ => q
  | r :: rs, q, t₀ => iterShiftParticular rs (firstOrderParticular r q t₀) t₀

@[simp]
theorem iterShiftParticular_nil (q : ℝ → 𝕜) (t₀ : ℝ) :
    iterShiftParticular ([] : List 𝕜) q t₀ = q :=
  rfl

@[simp]
theorem iterShiftParticular_cons (r : 𝕜) (rs : List 𝕜) (q : ℝ → 𝕜) (t₀ : ℝ) :
    iterShiftParticular (r :: rs) q t₀ =
      iterShiftParticular rs (firstOrderParticular r q t₀) t₀ :=
  rfl

/-- $n$-th order DOA theorem (`Nonhomogeneous_equations.tex`, eq. `(1)` and line 95):
for any list of characteristic roots `rs : List 𝕜` and any continuous forcing `q : ℝ → 𝕜`,
`iterShiftParticular rs q t₀` satisfies `(D - r₁ I) ⋯ (D - rₙ I) y = q` everywhere on `ℝ`. -/
theorem iterShiftOp_iterShiftParticular (rs : List 𝕜) {q : ℝ → 𝕜} (hq : Continuous q)
    (t₀ t : ℝ) :
    iterShiftOp rs (iterShiftParticular rs q t₀) t = q t := by
  induction rs generalizing q t with
  | nil => rfl
  | cons r rs ih =>
    simp only [iterShiftOp_cons, iterShiftParticular_cons]
    have hφ_cont : Continuous (firstOrderParticular r q t₀) :=
      continuous_firstOrderParticular r hq t₀
    have h_eq : iterShiftOp rs (iterShiftParticular rs (firstOrderParticular r q t₀) t₀) =
        firstOrderParticular r q t₀ := by
      ext s
      exact ih hφ_cont s
    rw [h_eq]
    exact shiftOp_firstOrderParticular r hq t₀ t

end IntegratingFactor

end Papers.arxiv_2503_07616
