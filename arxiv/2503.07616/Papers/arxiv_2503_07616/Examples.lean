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

public import Papers.arxiv_2503_07616.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Worked Constant-Coefficient Examples of the Differential Operator Approach

Formalizes Section 3, Examples 1–4 of Ashot Djrbashian and Milena Safaryan,
*An Alternate Method for Finding Particular Solutions of Nonhomegeneous Differential Equations*
(`arXiv:2503.07616v2`), verifying both the intermediate first-order functions `φ(t)` and the
final particular solutions `y_p(t)` for each constant-coefficient second-order equation.

## Main declarations

- **Example 1** (`y'' + 5 y' + 6 y = exp t * cos t`, distinct real roots `-2, -3`):
  `example1Phi`, `example1Particular`, `shiftOp_neg_three_example1Phi`,
  `shiftOp_neg_two_example1Particular`, and `secondOrderOp_example1Particular`.
- **Example 2** (`y'' - 4 y' + 4 y = t^3 * exp (2 t)`, repeated root `2`):
  `example2Phi`, `example2Particular`, `shiftOp_two_example2Phi`,
  `shiftOp_two_example2Particular`, and `secondOrderOp_example2Particular`.
- **Example 3** (`y'' - 2 y' + 5 y = sin t`, complex roots `1 ± 2i`):
  `example3PhiC`, `example3ParticularC`, `example3Particular`, `shiftOp_example3PhiC`,
  `shiftOp_example3ParticularC`, `example3ParticularC_eq`, and
  `secondOrderOp_example3Particular`.
- **Example 4** (`y'' + 4 y' + 4 y = exp (-2 t) * log t`, `t > 0`, repeated root `-2`):
  `example4Phi`, `example4Particular`, `shiftOp_neg_two_example4Phi`,
  `shiftOp_neg_two_example4Particular`, and `secondOrderOp_example4Particular`.

## Source correspondence

- `Nonhomogeneous_equations.tex`, Section 3.1, eq. `(8)` (lines 98–111).
- `Nonhomogeneous_equations.tex`, Section 3.2, eq. `(9)` (lines 122–138).
- `Nonhomogeneous_equations.tex`, Section 3.3, eq. `(10)` (lines 139–160).
- `Nonhomogeneous_equations.tex`, Section 3.4, eq. `(11)` (lines 161–184).
-/

public section

namespace Papers.arxiv_2503_07616

section Example1

/-- Forcing term `q(t) = exp t * cos t` in Example 1 (`Nonhomogeneous_equations.tex`, eq. `(8)`). -/
@[expose] noncomputable def example1Forcing (t : ℝ) : ℝ :=
  Real.exp t * Real.cos t

@[simp]
theorem example1Forcing_apply (t : ℝ) : example1Forcing t = Real.exp t * Real.cos t :=
  rfl

/-- Exact antiderivative `(exp (4 t) / 17) * (sin t + 4 cos t)` of `exp (4 t) * cos t`. -/
@[expose] noncomputable def example1Antideriv (t : ℝ) : ℝ :=
  Real.exp (4 * t) / 17 * (Real.sin t + 4 * Real.cos t)

@[simp]
theorem example1Antideriv_apply (t : ℝ) :
    example1Antideriv t = Real.exp (4 * t) / 17 * (Real.sin t + 4 * Real.cos t) :=
  rfl

/-- Derivative verification `(d/dt)[(exp(4t)/17)(sin t + 4 cos t)] = exp(4t) cos t`. -/
theorem hasDerivAt_example1Antideriv (t : ℝ) :
    HasDerivAt example1Antideriv (Real.exp (4 * t) * Real.cos t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (4 * s) / 17)
      (Real.exp (4 * t) * 4 / 17) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul (4 : ℝ)).exp).div_const 17
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin s + 4 * Real.cos s)
      (Real.cos t + 4 * -Real.sin t) t := by
    simpa only [Pi.add_def] using
      (Real.hasDerivAt_sin t).add ((Real.hasDerivAt_cos t).const_mul 4)
  have hprod := h1.mul h2
  have hval : Real.exp (4 * t) * 4 / 17 * (Real.sin t + 4 * Real.cos t) +
      Real.exp (4 * t) / 17 * (Real.cos t + 4 * -Real.sin t) =
      Real.exp (4 * t) * Real.cos t := by
    ring
  exact (by simpa only [Pi.mul_def, hval] using hprod :
    HasDerivAt (fun s ↦ Real.exp (4 * s) / 17 * (Real.sin s + 4 * Real.cos s))
      (Real.exp (4 * t) * Real.cos t) t)

/-- Intermediate first-order solution `φ(t) = (exp t / 17) * (sin t + 4 cos t)` in Example 1. -/
@[expose] noncomputable def example1Phi (t : ℝ) : ℝ :=
  Real.exp t / 17 * (Real.sin t + 4 * Real.cos t)

@[simp]
theorem example1Phi_apply (t : ℝ) :
    example1Phi t = Real.exp t / 17 * (Real.sin t + 4 * Real.cos t) :=
  rfl

/-- Derivative of `example1Phi`. -/
theorem hasDerivAt_example1Phi (t : ℝ) :
    HasDerivAt example1Phi (Real.exp t / 17 * (5 * Real.cos t - 3 * Real.sin t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp s / 17) (Real.exp t / 17) t :=
    (Real.hasDerivAt_exp t).div_const 17
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin s + 4 * Real.cos s)
      (Real.cos t + 4 * -Real.sin t) t := by
    simpa only [Pi.add_def] using
      (Real.hasDerivAt_sin t).add ((Real.hasDerivAt_cos t).const_mul 4)
  have hprod := h1.mul h2
  have hval : Real.exp t / 17 * (Real.sin t + 4 * Real.cos t) +
      Real.exp t / 17 * (Real.cos t + 4 * -Real.sin t) =
      Real.exp t / 17 * (5 * Real.cos t - 3 * Real.sin t) := by
    ring
  exact (by simpa only [Pi.mul_def, hval] using hprod :
    HasDerivAt (fun s ↦ Real.exp s / 17 * (Real.sin s + 4 * Real.cos s))
      (Real.exp t / 17 * (5 * Real.cos t - 3 * Real.sin t)) t)

/-- Outer first-order equation `(D + 3 I) φ = exp t * cos t` in Example 1. -/
theorem shiftOp_neg_three_example1Phi (t : ℝ) :
    shiftOp (-3 : ℝ) example1Phi t = example1Forcing t := by
  rw [shiftOp_apply, (hasDerivAt_example1Phi t).deriv, example1Phi_apply, example1Forcing_apply]
  ring

/-- Particular solution `y_p(t) = (exp t / 170) * (11 cos t + 7 sin t)` in Example 1
(`Nonhomogeneous_equations.tex`, line 109). -/
@[expose] noncomputable def example1Particular (t : ℝ) : ℝ :=
  Real.exp t / 170 * (11 * Real.cos t + 7 * Real.sin t)

@[simp]
theorem example1Particular_apply (t : ℝ) :
    example1Particular t = Real.exp t / 170 * (11 * Real.cos t + 7 * Real.sin t) :=
  rfl

/-- First derivative of `example1Particular`. -/
theorem hasDerivAt_example1Particular (t : ℝ) :
    HasDerivAt example1Particular
      (Real.exp t / 170 * (18 * Real.cos t - 4 * Real.sin t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp s / 170) (Real.exp t / 170) t :=
    (Real.hasDerivAt_exp t).div_const 170
  have h2 : HasDerivAt (fun s : ℝ ↦ 11 * Real.cos s + 7 * Real.sin s)
      (11 * -Real.sin t + 7 * Real.cos t) t := by
    simpa only [Pi.add_def] using
      ((Real.hasDerivAt_cos t).const_mul 11).add ((Real.hasDerivAt_sin t).const_mul 7)
  have hprod := h1.mul h2
  have hval : Real.exp t / 170 * (11 * Real.cos t + 7 * Real.sin t) +
      Real.exp t / 170 * (11 * -Real.sin t + 7 * Real.cos t) =
      Real.exp t / 170 * (18 * Real.cos t - 4 * Real.sin t) := by
    ring
  exact (by simpa only [Pi.mul_def, hval] using hprod :
    HasDerivAt (fun s ↦ Real.exp s / 170 * (11 * Real.cos s + 7 * Real.sin s))
      (Real.exp t / 170 * (18 * Real.cos t - 4 * Real.sin t)) t)

/-- Inner first-order equation `(D + 2 I) y_p = φ` in Example 1. -/
theorem shiftOp_neg_two_example1Particular (t : ℝ) :
    shiftOp (-2 : ℝ) example1Particular t = example1Phi t := by
  rw [shiftOp_apply, (hasDerivAt_example1Particular t).deriv, example1Particular_apply,
    example1Phi_apply]
  ring

/-- Verification that `example1Particular` solves `y'' + 5 y' + 6 y = exp t * cos t` on `ℝ`
(`Nonhomogeneous_equations.tex`, eq. `(8)`). -/
theorem secondOrderOp_example1Particular (t : ℝ) :
    secondOrderOp (5 : ℝ) 6 example1Particular t = example1Forcing t := by
  have hd : deriv example1Particular =
      fun s ↦ Real.exp s / 170 * (18 * Real.cos s - 4 * Real.sin s) := by
    ext s
    exact (hasDerivAt_example1Particular s).deriv
  have hd2 : deriv (deriv example1Particular) t =
      Real.exp t / 170 * (14 * Real.cos t - 22 * Real.sin t) := by
    rw [hd]
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp s / 170) (Real.exp t / 170) t :=
      (Real.hasDerivAt_exp t).div_const 170
    have h2 : HasDerivAt (fun s : ℝ ↦ 18 * Real.cos s - 4 * Real.sin s)
        (18 * -Real.sin t - 4 * Real.cos t) t := by
      simpa only [Pi.sub_def] using
        ((Real.hasDerivAt_cos t).const_mul 18).sub ((Real.hasDerivAt_sin t).const_mul 4)
    have hprod := h1.mul h2
    have hval : Real.exp t / 170 * (18 * Real.cos t - 4 * Real.sin t) +
        Real.exp t / 170 * (18 * -Real.sin t - 4 * Real.cos t) =
        Real.exp t / 170 * (14 * Real.cos t - 22 * Real.sin t) := by
      ring
    exact (by simpa only [Pi.mul_def, hval] using hprod :
      HasDerivAt (fun s ↦ Real.exp s / 170 * (18 * Real.cos s - 4 * Real.sin s))
        (Real.exp t / 170 * (14 * Real.cos t - 22 * Real.sin t)) t).deriv
  rw [secondOrderOp_apply, hd2, (hasDerivAt_example1Particular t).deriv,
    example1Particular_apply, example1Forcing_apply]
  ring

end Example1

section Example2

/-- Forcing term `q(t) = t^3 * exp (2 t)` in Example 2 (`Nonhomogeneous_equations.tex`,
eq. `(9)`). -/
@[expose] noncomputable def example2Forcing (t : ℝ) : ℝ :=
  t ^ 3 * Real.exp (2 * t)

@[simp]
theorem example2Forcing_apply (t : ℝ) : example2Forcing t = t ^ 3 * Real.exp (2 * t) :=
  rfl

/-- Intermediate first-order solution `φ(t) = exp (2 t) * t^4 / 4` in Example 2
(`Nonhomogeneous_equations.tex`, line 132). -/
@[expose] noncomputable def example2Phi (t : ℝ) : ℝ :=
  Real.exp (2 * t) * t ^ 4 / 4

@[simp]
theorem example2Phi_apply (t : ℝ) : example2Phi t = Real.exp (2 * t) * t ^ 4 / 4 :=
  rfl

/-- Derivative of `example2Phi`. -/
theorem hasDerivAt_example2Phi (t : ℝ) :
    HasDerivAt example2Phi (Real.exp (2 * t) * (t ^ 4 / 2 + t ^ 3)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4) (4 * t ^ 3 / 4) t := by
    simpa using (hasDerivAt_pow 4 t).div_const 4
  have hprod := hexp.mul hpow
  have hval : Real.exp (2 * t) * 2 * (t ^ 4 / 4) + Real.exp (2 * t) * (4 * t ^ 3 / 4) =
      Real.exp (2 * t) * (t ^ 4 / 2 + t ^ 3) := by
    ring
  have heq : (fun s : ℝ ↦ Real.exp (2 * s) * (s ^ 4 / 4)) = example2Phi := by
    ext s
    simp [example2Phi, mul_div_assoc]
  rw [← heq]
  simpa only [Pi.mul_def, hval] using hprod

/-- Outer first-order equation `(D - 2 I) φ = t^3 * exp (2 t)` in Example 2. -/
theorem shiftOp_two_example2Phi (t : ℝ) :
    shiftOp (2 : ℝ) example2Phi t = example2Forcing t := by
  rw [shiftOp_apply, (hasDerivAt_example2Phi t).deriv, example2Phi_apply, example2Forcing_apply]
  ring

/-- Particular solution `y_p(t) = (1 / 20) * t^5 * exp (2 t)` in Example 2
(`Nonhomogeneous_equations.tex`, line 136). -/
@[expose] noncomputable def example2Particular (t : ℝ) : ℝ :=
  1 / 20 * t ^ 5 * Real.exp (2 * t)

@[simp]
theorem example2Particular_apply (t : ℝ) :
    example2Particular t = 1 / 20 * t ^ 5 * Real.exp (2 * t) :=
  rfl

/-- First derivative of `example2Particular`. -/
theorem hasDerivAt_example2Particular (t : ℝ) :
    HasDerivAt example2Particular
      (Real.exp (2 * t) * (t ^ 4 / 4 + t ^ 5 / 10)) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ 1 / 20 * s ^ 5) (1 / 20 * (5 * t ^ 4)) t := by
    simpa using (hasDerivAt_pow 5 t).const_mul (1 / 20 : ℝ)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
  have hprod := hpow.mul hexp
  have hval : 1 / 20 * (5 * t ^ 4) * Real.exp (2 * t) +
      1 / 20 * t ^ 5 * (Real.exp (2 * t) * 2) =
      Real.exp (2 * t) * (t ^ 4 / 4 + t ^ 5 / 10) := by
    ring
  exact (by simpa only [Pi.mul_def, hval] using hprod :
    HasDerivAt (fun s ↦ 1 / 20 * s ^ 5 * Real.exp (2 * s))
      (Real.exp (2 * t) * (t ^ 4 / 4 + t ^ 5 / 10)) t)

/-- Inner first-order equation `(D - 2 I) y_p = φ` in Example 2. -/
theorem shiftOp_two_example2Particular (t : ℝ) :
    shiftOp (2 : ℝ) example2Particular t = example2Phi t := by
  rw [shiftOp_apply, (hasDerivAt_example2Particular t).deriv, example2Particular_apply,
    example2Phi_apply]
  ring

/-- Verification that `example2Particular` solves `y'' - 4 y' + 4 y = t^3 * exp (2 t)` on `ℝ`
(`Nonhomogeneous_equations.tex`, eq. `(9)`). -/
theorem secondOrderOp_example2Particular (t : ℝ) :
    secondOrderOp (-4 : ℝ) 4 example2Particular t = example2Forcing t := by
  have hd : deriv example2Particular =
      fun s ↦ Real.exp (2 * s) * (s ^ 4 / 4 + s ^ 5 / 10) := by
    ext s
    exact (hasDerivAt_example2Particular s).deriv
  have hd2 : deriv (deriv example2Particular) t =
      Real.exp (2 * t) * (t ^ 3 + t ^ 4 + t ^ 5 / 5) := by
    rw [hd]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
    have hpoly : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4 + s ^ 5 / 10)
        (4 * t ^ 3 / 4 + 5 * t ^ 4 / 10) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4) (4 * t ^ 3 / 4) t := by
        simpa using (hasDerivAt_pow 4 t).div_const 4
      have hb : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 10) (5 * t ^ 4 / 10) t := by
        simpa using (hasDerivAt_pow 5 t).div_const 10
      simpa only [Pi.add_def] using ha.add hb
    have hprod := hexp.mul hpoly
    have hval : Real.exp (2 * t) * 2 * (t ^ 4 / 4 + t ^ 5 / 10) +
        Real.exp (2 * t) * (4 * t ^ 3 / 4 + 5 * t ^ 4 / 10) =
        Real.exp (2 * t) * (t ^ 3 + t ^ 4 + t ^ 5 / 5) := by
      ring
    exact (by simpa only [Pi.mul_def, hval] using hprod :
      HasDerivAt (fun s ↦ Real.exp (2 * s) * (s ^ 4 / 4 + s ^ 5 / 10))
        (Real.exp (2 * t) * (t ^ 3 + t ^ 4 + t ^ 5 / 5)) t).deriv
  rw [secondOrderOp_apply, hd2, (hasDerivAt_example2Particular t).deriv,
    example2Particular_apply, example2Forcing_apply]
  ring

end Example2

section Example3

private lemma hasDerivAt_cexp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
      (Complex.exp (c * (t : ℂ)) * c) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  exact h1.cexp

private lemma cexp_mul_I_sub (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (-Complex.I * (t : ℂ)) =
      2 * Complex.I * (Real.sin t : ℂ) := by
  have h1 : Complex.exp ((t : ℂ) * Complex.I) =
      Complex.cos t + Complex.sin t * Complex.I := Complex.exp_mul_I t
  have h2 : Complex.exp (-(t : ℂ) * Complex.I) =
      Complex.cos t - Complex.sin t * Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have he1 : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm _ _
  have he2 : -Complex.I * (t : ℂ) = -(t : ℂ) * Complex.I := by ring
  rw [he1, he2, h1, h2, Complex.ofReal_sin]
  ring

private lemma cexp_mul_I_add (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (-Complex.I * (t : ℂ)) =
      2 * (Real.cos t : ℂ) := by
  have h1 : Complex.exp ((t : ℂ) * Complex.I) =
      Complex.cos t + Complex.sin t * Complex.I := Complex.exp_mul_I t
  have h2 : Complex.exp (-(t : ℂ) * Complex.I) =
      Complex.cos t - Complex.sin t * Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have he1 : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm _ _
  have he2 : -Complex.I * (t : ℂ) = -(t : ℂ) * Complex.I := by ring
  rw [he1, he2, h1, h2, Complex.ofReal_cos]
  ring

/-- Complex intermediate solution `φ(t) = (1 / (2i)) (exp(it)/(-1-i) - exp(-it)/(-1-3i))`
in Example 3 (`Nonhomogeneous_equations.tex`, line 151). -/
@[expose] noncomputable def example3PhiC (t : ℝ) : ℂ :=
  1 / (2 * Complex.I) *
    (Complex.exp (Complex.I * t) / (-1 - Complex.I) -
      Complex.exp (-Complex.I * t) / (-1 - 3 * Complex.I))

@[simp]
theorem example3PhiC_apply (t : ℝ) :
    example3PhiC t = 1 / (2 * Complex.I) *
      (Complex.exp (Complex.I * t) / (-1 - Complex.I) -
        Complex.exp (-Complex.I * t) / (-1 - 3 * Complex.I)) :=
  rfl

/-- Derivative of `example3PhiC`. -/
theorem hasDerivAt_example3PhiC (t : ℝ) :
    HasDerivAt example3PhiC
      (1 / (2 * Complex.I) *
        (Complex.exp (Complex.I * t) * Complex.I / (-1 - Complex.I) -
          Complex.exp (-Complex.I * t) * (-Complex.I) / (-1 - 3 * Complex.I))) t := by
  have h1 := ((hasDerivAt_cexp_mul Complex.I t).div_const (-1 - Complex.I)).sub
    ((hasDerivAt_cexp_mul (-Complex.I) t).div_const (-1 - 3 * Complex.I))
  exact (by simpa only [Pi.sub_def] using h1.const_mul (1 / (2 * Complex.I)) :
    HasDerivAt (fun s : ℝ ↦ 1 / (2 * Complex.I) *
      (Complex.exp (Complex.I * s) / (-1 - Complex.I) -
        Complex.exp (-Complex.I * s) / (-1 - 3 * Complex.I))) _ t)

/-- Outer complex first-order equation `(D - (1 + 2i) I) φ = sin t` in Example 3
(`Nonhomogeneous_equations.tex`, line 148). -/
theorem shiftOp_example3PhiC (t : ℝ) :
    shiftOp (1 + 2 * Complex.I) example3PhiC t = (Real.sin t : ℂ) := by
  rw [shiftOp_apply, (hasDerivAt_example3PhiC t).deriv, example3PhiC_apply]
  have h1 : (-1 : ℂ) - Complex.I ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    norm_num at this
  have h2 : (-1 : ℂ) - Complex.I * 3 ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    norm_num at this
  have h3 : (2 : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congr_arg Complex.im h
    norm_num at this
  have heuler : (Real.sin t : ℂ) =
      (Complex.exp (Complex.I * t) - Complex.exp (-Complex.I * t)) / (2 * Complex.I) := by
    rw [cexp_mul_I_sub, mul_div_cancel_left₀ _ h3]
  have hneg : -(Complex.I * (t : ℂ)) = -Complex.I * (t : ℂ) := by ring
  rw [heuler]
  field_simp [h1, h2, h3]
  rw [hneg]
  apply Complex.ext <;> simp <;> ring

/-- Complex particular solution `y_p(t) = (1 / (2i)) (exp(it)/(4-2i) - exp(-it)/(4+2i))`
in Example 3 (`Nonhomogeneous_equations.tex`, line 157). -/
@[expose] noncomputable def example3ParticularC (t : ℝ) : ℂ :=
  1 / (2 * Complex.I) *
    (Complex.exp (Complex.I * t) / (4 - 2 * Complex.I) -
      Complex.exp (-Complex.I * t) / (4 + 2 * Complex.I))

@[simp]
theorem example3ParticularC_apply (t : ℝ) :
    example3ParticularC t = 1 / (2 * Complex.I) *
      (Complex.exp (Complex.I * t) / (4 - 2 * Complex.I) -
        Complex.exp (-Complex.I * t) / (4 + 2 * Complex.I)) :=
  rfl

/-- Derivative of `example3ParticularC`. -/
theorem hasDerivAt_example3ParticularC (t : ℝ) :
    HasDerivAt example3ParticularC
      (1 / (2 * Complex.I) *
        (Complex.exp (Complex.I * t) * Complex.I / (4 - 2 * Complex.I) -
          Complex.exp (-Complex.I * t) * (-Complex.I) / (4 + 2 * Complex.I))) t := by
  have h1 := ((hasDerivAt_cexp_mul Complex.I t).div_const (4 - 2 * Complex.I)).sub
    ((hasDerivAt_cexp_mul (-Complex.I) t).div_const (4 + 2 * Complex.I))
  exact (by simpa only [Pi.sub_def] using h1.const_mul (1 / (2 * Complex.I)) :
    HasDerivAt (fun s : ℝ ↦ 1 / (2 * Complex.I) *
      (Complex.exp (Complex.I * s) / (4 - 2 * Complex.I) -
        Complex.exp (-Complex.I * s) / (4 + 2 * Complex.I))) _ t)

/-- Inner complex first-order equation `(D - (1 - 2i) I) y_p = φ` in Example 3
(`Nonhomogeneous_equations.tex`, line 153). -/
theorem shiftOp_example3ParticularC (t : ℝ) :
    shiftOp (1 - 2 * Complex.I) example3ParticularC t = example3PhiC t := by
  rw [shiftOp_apply, (hasDerivAt_example3ParticularC t).deriv, example3ParticularC_apply,
    example3PhiC_apply]
  have h1 : (4 : ℂ) - 2 * Complex.I ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    norm_num at this
  have h2 : (4 : ℂ) + 2 * Complex.I ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    norm_num at this
  have h3 : (-1 : ℂ) - Complex.I ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    norm_num at this
  have h4 : (-1 : ℂ) - Complex.I * 3 ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    norm_num at this
  have h5 : (2 : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congr_arg Complex.im h
    norm_num at this
  have hneg : -(Complex.I * (t : ℂ)) = -Complex.I * (t : ℂ) := by ring
  field_simp [h1, h2, h3, h4, h5]
  rw [hneg]
  apply Complex.ext <;> simp <;> ring

/-- Real particular solution `y_p(t) = (1/10) cos t + (1/5) sin t` in Example 3
(`Nonhomogeneous_equations.tex`, line 159). -/
@[expose] noncomputable def example3Particular (t : ℝ) : ℝ :=
  1 / 10 * Real.cos t + 1 / 5 * Real.sin t

@[simp]
theorem example3Particular_apply (t : ℝ) :
    example3Particular t = 1 / 10 * Real.cos t + 1 / 5 * Real.sin t :=
  rfl

/-- Euler-formula simplification showing `example3ParticularC t = (1/10) cos t + (1/5) sin t`
(`Nonhomogeneous_equations.tex`, lines 157–159). -/
theorem example3ParticularC_eq (t : ℝ) :
    example3ParticularC t = (example3Particular t : ℂ) := by
  rw [example3ParticularC_apply, example3Particular_apply]
  push_cast
  have h1 : (4 : ℂ) - 2 * Complex.I ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    norm_num at this
  have h2 : (4 : ℂ) + 2 * Complex.I ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    norm_num at this
  have h3 : (2 : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congr_arg Complex.im h
    norm_num at this
  have hcos : Complex.cos (t : ℂ) =
      (Complex.exp (Complex.I * t) + Complex.exp (-Complex.I * t)) / 2 := by
    rw [← Complex.ofReal_cos, cexp_mul_I_add]
    ring
  have hsin : Complex.sin (t : ℂ) =
      (Complex.exp (Complex.I * t) - Complex.exp (-Complex.I * t)) / (2 * Complex.I) := by
    rw [← Complex.ofReal_sin, cexp_mul_I_sub, mul_div_cancel_left₀ _ h3]
  have hneg : -(Complex.I * (t : ℂ)) = -Complex.I * (t : ℂ) := by ring
  rw [hcos, hsin]
  field_simp [h1, h2, h3]
  rw [hneg]
  apply Complex.ext <;> simp <;> ring

/-- First derivative of `example3Particular`. -/
theorem hasDerivAt_example3Particular (t : ℝ) :
    HasDerivAt example3Particular (-1 / 10 * Real.sin t + 1 / 5 * Real.cos t) t := by
  have h := ((Real.hasDerivAt_cos t).const_mul (1 / 10 : ℝ)).add
    ((Real.hasDerivAt_sin t).const_mul (1 / 5 : ℝ))
  have hval : 1 / 10 * -Real.sin t + 1 / 5 * Real.cos t =
      -1 / 10 * Real.sin t + 1 / 5 * Real.cos t := by
    ring
  exact (by simpa only [Pi.add_def, hval] using h :
    HasDerivAt (fun s ↦ 1 / 10 * Real.cos s + 1 / 5 * Real.sin s)
      (-1 / 10 * Real.sin t + 1 / 5 * Real.cos t) t)

/-- Verification that `example3Particular` solves `y'' - 2 y' + 5 y = sin t` on `ℝ`
(`Nonhomogeneous_equations.tex`, eq. `(10)`). -/
theorem secondOrderOp_example3Particular (t : ℝ) :
    secondOrderOp (-2 : ℝ) 5 example3Particular t = Real.sin t := by
  have hd : deriv example3Particular =
      fun s ↦ -1 / 10 * Real.sin s + 1 / 5 * Real.cos s := by
    ext s
    exact (hasDerivAt_example3Particular s).deriv
  have hd2 : deriv (deriv example3Particular) t =
      -1 / 10 * Real.cos t - 1 / 5 * Real.sin t := by
    rw [hd]
    have h := ((Real.hasDerivAt_sin t).const_mul (-1 / 10 : ℝ)).add
      ((Real.hasDerivAt_cos t).const_mul (1 / 5 : ℝ))
    have hval : -1 / 10 * Real.cos t + 1 / 5 * -Real.sin t =
        -1 / 10 * Real.cos t - 1 / 5 * Real.sin t := by
      ring
    exact (by simpa only [Pi.add_def, hval] using h :
      HasDerivAt (fun s ↦ -1 / 10 * Real.sin s + 1 / 5 * Real.cos s)
        (-1 / 10 * Real.cos t - 1 / 5 * Real.sin t) t).deriv
  rw [secondOrderOp_apply, hd2, (hasDerivAt_example3Particular t).deriv,
    example3Particular_apply]
  ring

end Example3

section Example4

/-- Forcing term `q(t) = exp (-2 t) * log t` in Example 4 (`Nonhomogeneous_equations.tex`,
eq. `(11)`). -/
@[expose] noncomputable def example4Forcing (t : ℝ) : ℝ :=
  Real.exp (-2 * t) * Real.log t

@[simp]
theorem example4Forcing_apply (t : ℝ) : example4Forcing t = Real.exp (-2 * t) * Real.log t :=
  rfl

/-- Intermediate first-order solution `φ(t) = exp (-2 t) * (t * log t - t)` in Example 4
(`Nonhomogeneous_equations.tex`, line 175). -/
@[expose] noncomputable def example4Phi (t : ℝ) : ℝ :=
  Real.exp (-2 * t) * (t * Real.log t - t)

@[simp]
theorem example4Phi_apply (t : ℝ) :
    example4Phi t = Real.exp (-2 * t) * (t * Real.log t - t) :=
  rfl

/-- Derivative of `example4Phi` for `t > 0`. -/
theorem hasDerivAt_example4Phi {t : ℝ} (ht : 0 < t) :
    HasDerivAt example4Phi (Real.exp (-2 * t) * (Real.log t - 2 * (t * Real.log t - t))) t := by
  have ht0 : t ≠ 0 := ht.ne'
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hlog : HasDerivAt (fun s : ℝ ↦ s * Real.log s - s) (Real.log t) t := by
    have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * Real.log s - s) (1 * Real.log t + t * t⁻¹ - 1) t := by
      simpa only [Pi.sub_def, Pi.mul_def, id_eq] using h1.sub (hasDerivAt_id t)
    have hval : 1 * Real.log t + t * t⁻¹ - 1 = Real.log t := by
      field_simp [ht0]
      ring
    rwa [hval] at h2
  have hprod := hexp.mul hlog
  have hval : Real.exp (-2 * t) * (-2) * (t * Real.log t - t) + Real.exp (-2 * t) * Real.log t =
      Real.exp (-2 * t) * (Real.log t - 2 * (t * Real.log t - t)) := by
    ring
  exact (by simpa only [Pi.mul_def, hval] using hprod :
    HasDerivAt (fun s ↦ Real.exp (-2 * s) * (s * Real.log s - s))
      (Real.exp (-2 * t) * (Real.log t - 2 * (t * Real.log t - t))) t)

/-- Outer first-order equation `(D + 2 I) φ = exp (-2 t) * log t` for `t > 0` in Example 4
(`Nonhomogeneous_equations.tex`, line 173). -/
theorem shiftOp_neg_two_example4Phi {t : ℝ} (ht : 0 < t) :
    shiftOp (-2 : ℝ) example4Phi t = example4Forcing t := by
  rw [shiftOp_apply, (hasDerivAt_example4Phi ht).deriv, example4Phi_apply, example4Forcing_apply]
  ring

/-- Particular solution `y_p(t) = (1 / 4) * t^2 * exp (-2 t) * (2 * log t - 3)` in Example 4
(`Nonhomogeneous_equations.tex`, line 181). -/
@[expose] noncomputable def example4Particular (t : ℝ) : ℝ :=
  1 / 4 * t ^ 2 * Real.exp (-2 * t) * (2 * Real.log t - 3)

@[simp]
theorem example4Particular_apply (t : ℝ) :
    example4Particular t = 1 / 4 * t ^ 2 * Real.exp (-2 * t) * (2 * Real.log t - 3) :=
  rfl

/-- First derivative of `example4Particular` for `t > 0`. -/
theorem hasDerivAt_example4Particular {t : ℝ} (ht : 0 < t) :
    HasDerivAt example4Particular
      (Real.exp (-2 * t) * (t * Real.log t - t - t ^ 2 * Real.log t + 3 / 2 * t ^ 2)) t := by
  have ht0 : t ≠ 0 := ht.ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 / 4 * s ^ 2 * Real.exp (-2 * s))
      (1 / 4 * (2 * t) * Real.exp (-2 * t) + 1 / 4 * t ^ 2 * (Real.exp (-2 * t) * (-2))) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ 1 / 4 * s ^ 2) (1 / 4 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ)
    have hb : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
    simpa only [Pi.mul_def] using ha.mul hb
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.log s - 3) (2 * t⁻¹) t := by
    simpa using ((Real.hasDerivAt_log ht0).const_mul (2 : ℝ)).sub_const 3
  have hprod := h1.mul h2
  have hval : (1 / 4 * (2 * t) * Real.exp (-2 * t) + 1 / 4 * t ^ 2 * (Real.exp (-2 * t) * (-2))) *
      (2 * Real.log t - 3) + 1 / 4 * t ^ 2 * Real.exp (-2 * t) * (2 * t⁻¹) =
      Real.exp (-2 * t) * (t * Real.log t - t - t ^ 2 * Real.log t + 3 / 2 * t ^ 2) := by
    field_simp [ht0]
    ring
  exact (by simpa only [Pi.mul_def, hval] using hprod :
    HasDerivAt (fun s ↦ 1 / 4 * s ^ 2 * Real.exp (-2 * s) * (2 * Real.log s - 3))
      (Real.exp (-2 * t) * (t * Real.log t - t - t ^ 2 * Real.log t + 3 / 2 * t ^ 2)) t)

/-- Inner first-order equation `(D + 2 I) y_p = φ` for `t > 0` in Example 4
(`Nonhomogeneous_equations.tex`, line 177). -/
theorem shiftOp_neg_two_example4Particular {t : ℝ} (ht : 0 < t) :
    shiftOp (-2 : ℝ) example4Particular t = example4Phi t := by
  rw [shiftOp_apply, (hasDerivAt_example4Particular ht).deriv, example4Particular_apply,
    example4Phi_apply]
  ring

/-- Verification that `example4Particular` solves `y'' + 4 y' + 4 y = exp (-2 t) * log t` for
all `t > 0` (`Nonhomogeneous_equations.tex`, eq. `(11)`). -/
theorem secondOrderOp_example4Particular {t : ℝ} (ht : 0 < t) :
    secondOrderOp (4 : ℝ) 4 example4Particular t = example4Forcing t := by
  have hy₁ : ∀ᶠ s in nhds t, DifferentiableAt ℝ example4Particular s := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact (hasDerivAt_example4Particular hs).differentiableAt
  have hshift : shiftOp (-2 : ℝ) example4Particular =ᶠ[nhds t] example4Phi := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact shiftOp_neg_two_example4Particular hs
  have hy₂ : DifferentiableAt ℝ (deriv example4Particular) t := by
    have h1 : DifferentiableAt ℝ (shiftOp (-2 : ℝ) example4Particular) t :=
      (hasDerivAt_example4Phi ht).differentiableAt.congr_of_eventuallyEq hshift
    have heq : deriv example4Particular =
        fun s ↦ shiftOp (-2 : ℝ) example4Particular s + (-2 : ℝ) * example4Particular s := by
      ext s
      simp [shiftOp_apply]
    rw [heq]
    exact h1.add ((hy₁.self_of_nhds.hasDerivAt.const_mul (-2 : ℝ)).differentiableAt)
  have hsum : (-2 : ℝ) + (-2 : ℝ) = -(4 : ℝ) := by norm_num
  have hprod : (-2 : ℝ) * (-2 : ℝ) = (4 : ℝ) := by norm_num
  rw [← shiftOp_comp_eq_secondOrderOp hsum hprod hy₁ hy₂, shiftOp_apply, hshift.deriv_eq,
    hshift.self_of_nhds]
  exact shiftOp_neg_two_example4Phi ht

end Example4

end Papers.arxiv_2503_07616
