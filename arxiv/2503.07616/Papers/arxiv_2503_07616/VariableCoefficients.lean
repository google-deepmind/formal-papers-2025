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

public import Papers.arxiv_2503_07616.Examples
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variable-Coefficient Factorization and Source Discrepancy Counterexamples

Formalizes Section 3, Example 5 of Ashot Djrbashian and Milena Safaryan,
*An Alternate Method for Finding Particular Solutions of Nonhomegeneous Differential Equations*
(`arXiv:2503.07616v2`), together with compiling counterexamples documenting the three algebraic and
sign discrepancies in Section 3 of the preprint.

## Main declarations

- `varShiftOp`: variable-coefficient first-order operator `(D + a x^n I) y = y' + a x^n y`.
- `varShiftOp_comp`: exact product-rule expansion of `(D + a x^n I)((D + b x^m I) y)` for `x > 0`.
- `varShiftOp_symm_comp`: symmetric factorization
  `(D + a x^n I)((D - a x^n I) y) = y'' - (a n x^(n-1) + a^2 x^(2n)) y` for `x > 0`.
- `varFirstOrderParticular` & `varSecondOrderParticular`: sequential integrating-factor solver
  for `(D + a x^n I)(D - a x^n I) y = q(x)` when `n ≠ -1` and `x > 0`.
- `erratum_example1_antideriv_ne`, `erratum_example3_factorization_ne`, and
  `erratum_example5_factorization_ne`: compiling counterexamples for the three discrepancies in
  `Nonhomogeneous_equations.tex` (lines 106, 144–147, and 192–194).

## Source correspondence

- `Nonhomogeneous_equations.tex`, Section 3.5, eq. `(12)` (lines 185–210): variable-coefficient
  factorization `(D + a x^n I)(D + b x^m I)` and sequential integrating-factor particular
  solution `y_p(x)`.

## Formalization Notes

- **Example 1 (`Nonhomogeneous_equations.tex:106`)**: `∫ exp(3 t)(exp t * cos t) dt` is printed as
  `exp t / 17 * (sin t + 4 cos t)` instead of `exp(4 t) / 17 * (sin t + 4 cos t)`; disproved in
  `erratum_example1_antideriv_ne`.
- **Example 3 (`Nonhomogeneous_equations.tex:144, 146–147`)**: the complex roots `1 ± 2i` of
  `r^2 - 2 r + 5 = 0` are written as `-1 ± 2i` in `(D - (-1 + 2i)I)(D - (-1 - 2i)I)` and the
  homogeneous formula; disproved in `erratum_example3_factorization_ne`.
- **Example 5 (`Nonhomogeneous_equations.tex:192, 194`)**: expanding `(D + a x^n I)(D + b x^m I)`
  includes a spurious `+ a n x^(n-1)` term, leading to `y'' - a^2 x^(2n) y = q` rather than the
  true factored equation `y'' - (a n x^(n-1) + a^2 x^(2n)) y = q`; disproved in
  `erratum_example5_factorization_ne`.
-/

public section

namespace Papers.arxiv_2503_07616

open MeasureTheory intervalIntegral

section VariableCoefficients

/-- Variable-coefficient first-order differential operator `(D + a x^n I) y = y' + a x^n y`
(`Nonhomogeneous_equations.tex`, eq. `(12)`). -/
@[expose] noncomputable def varShiftOp (a n : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv y x + a * x ^ n * y x

/-- Unfolded definition of `varShiftOp`. -/
theorem varShiftOp_def (a n : ℝ) (y : ℝ → ℝ) :
    varShiftOp a n y = fun x ↦ deriv y x + a * x ^ n * y x :=
  rfl

@[simp]
theorem varShiftOp_apply (a n : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    varShiftOp a n y x = deriv y x + a * x ^ n * y x :=
  rfl

private lemma hasDerivAt_mul_rpow (b m : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℝ ↦ b * s ^ m) (b * (m * x ^ (m - 1))) x :=
  (Real.hasDerivAt_rpow_const (p := m) (Or.inl hx.ne')).const_mul b

private lemma hasDerivAt_exponent_term (a n : ℝ) (hn : n ≠ -1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℝ ↦ a * s ^ (n + 1) / (n + 1)) (a * x ^ n) x := by
  have hn1 : n + 1 ≠ 0 := by
    intro h
    apply hn
    linear_combination h
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s ^ (n + 1) / (n + 1))
      (a * ((n + 1) * x ^ (n + 1 - 1)) / (n + 1)) x :=
    ((Real.hasDerivAt_rpow_const (p := n + 1) (Or.inl hx.ne')).const_mul a).div_const (n + 1)
  have hval : a * ((n + 1) * x ^ (n + 1 - 1)) / (n + 1) = a * x ^ n := by
    have hexp : n + 1 - 1 = n := by ring
    rw [hexp]
    field_simp [hn1]
  simpa only [hval] using h1

/-- Exact product-rule expansion of `(D + a x^n I)((D + b x^m I) y)` for `x > 0`
(`Nonhomogeneous_equations.tex`, eq. `(12)`, corrected for the spurious `a n x^(n-1)` term). -/
theorem varShiftOp_comp (a b n m : ℝ) {y : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hy₁ : ∀ᶠ s in nhds x, DifferentiableAt ℝ y s)
    (hy₂ : DifferentiableAt ℝ (deriv y) x) :
    varShiftOp a n (varShiftOp b m y) x =
      deriv (deriv y) x + (a * x ^ n + b * x ^ m) * deriv y x +
        (b * m * x ^ (m - 1) + a * b * x ^ (n + m)) * y x := by
  have hcoeff : HasDerivAt (fun s : ℝ ↦ b * s ^ m) (b * (m * x ^ (m - 1))) x :=
    hasDerivAt_mul_rpow b m hx
  have hprod : HasDerivAt (fun s : ℝ ↦ b * s ^ m * y s)
      (b * (m * x ^ (m - 1)) * y x + b * x ^ m * deriv y x) x := by
    simpa only [Pi.mul_def] using hcoeff.mul hy₁.self_of_nhds.hasDerivAt
  have hsum : HasDerivAt (fun s : ℝ ↦ deriv y s + b * s ^ m * y s)
      (deriv (deriv y) x + (b * (m * x ^ (m - 1)) * y x + b * x ^ m * deriv y x)) x :=
    hy₂.hasDerivAt.add hprod
  have hd : deriv (varShiftOp b m y) x =
      deriv (deriv y) x + (b * (m * x ^ (m - 1)) * y x + b * x ^ m * deriv y x) := hsum.deriv
  have hrpow : x ^ (n + m) = x ^ n * x ^ m := Real.rpow_add hx n m
  simp only [varShiftOp_apply, hd, hrpow]
  ring

/-- Symmetric variable-coefficient factorization (`m = n`, `b = -a`):
`(D + a x^n I)((D - a x^n I) y) = y'' - (a n x^(n-1) + a^2 x^(2n)) y` for `x > 0`
(`Nonhomogeneous_equations.tex`, lines 194–197). -/
theorem varShiftOp_symm_comp (a n : ℝ) {y : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hy₁ : ∀ᶠ s in nhds x, DifferentiableAt ℝ y s)
    (hy₂ : DifferentiableAt ℝ (deriv y) x) :
    varShiftOp a n (varShiftOp (-a) n y) x =
      deriv (deriv y) x - (a * n * x ^ (n - 1) + a ^ 2 * x ^ (2 * n)) * y x := by
  rw [varShiftOp_comp a (-a) n n hx hy₁ hy₂]
  have h2n : n + n = 2 * n := by ring
  rw [h2n]
  ring

/-- First-order integrating-factor particular solution to `(D + a x^n I) y = q` on `(0, ∞)`
anchored at `x₀ > 0` (`Nonhomogeneous_equations.tex`, eq. `(204)`):
`y(x) = exp(-a x^(n+1)/(n+1)) ∫ s in x₀..x, exp(a s^(n+1)/(n+1)) q(s)`. -/
@[expose] noncomputable def varFirstOrderParticular (a n : ℝ) (q : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  Real.exp (-a * x ^ (n + 1) / (n + 1)) *
    ∫ s in x₀..x, Real.exp (a * s ^ (n + 1) / (n + 1)) * q s

/-- Unfolded definition of `varFirstOrderParticular`. -/
theorem varFirstOrderParticular_def (a n : ℝ) (q : ℝ → ℝ) (x₀ : ℝ) :
    varFirstOrderParticular a n q x₀ =
      fun x ↦ Real.exp (-a * x ^ (n + 1) / (n + 1)) *
        ∫ s in x₀..x, Real.exp (a * s ^ (n + 1) / (n + 1)) * q s :=
  rfl

@[simp]
theorem varFirstOrderParticular_apply (a n : ℝ) (q : ℝ → ℝ) (x₀ x : ℝ) :
    varFirstOrderParticular a n q x₀ x =
      Real.exp (-a * x ^ (n + 1) / (n + 1)) *
        ∫ s in x₀..x, Real.exp (a * s ^ (n + 1) / (n + 1)) * q s :=
  rfl

/-- Derivative of `varFirstOrderParticular a n q x₀` at `x > 0` for `n ≠ -1` and continuous `q`. -/
theorem hasDerivAt_varFirstOrderParticular (a n : ℝ) (hn : n ≠ -1) {q : ℝ → ℝ}
    (hq : Continuous q) {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) :
    HasDerivAt (varFirstOrderParticular a n q x₀)
      (-a * x ^ n * varFirstOrderParticular a n q x₀ x + q x) x := by
  have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s ^ (n + 1) / (n + 1)))
      (Real.exp (-a * x ^ (n + 1) / (n + 1)) * (-a * x ^ n)) x := by
    have h1 := hasDerivAt_exponent_term (-a) n hn hx
    simpa [neg_div] using h1.exp
  have hint_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (a * s ^ (n + 1) / (n + 1)) * q s)
      (Set.uIcc x₀ x) := by
    refine ContinuousOn.mul ?_ hq.continuousOn
    refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.div_const ?_ (n + 1)
    refine continuousOn_const.mul ?_
    refine ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl ?_
    have hpos : ∀ u ∈ Set.uIcc x₀ x, 0 < u := by
      intro u hu
      rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact lt_of_lt_of_le hx₀ h1
      · exact lt_of_lt_of_le hx h1
    exact (hpos s hs).ne'
  have hint_cat : ContinuousAt
      (fun s : ℝ ↦ Real.exp (a * s ^ (n + 1) / (n + 1)) * q s) x :=
    (hasDerivAt_exponent_term a n hn hx).exp.continuousAt.mul hq.continuousAt
  have hint_meas : StronglyMeasurableAtFilter
      (fun s : ℝ ↦ Real.exp (a * s ^ (n + 1) / (n + 1)) * q s) (nhds x) := by
    have hcont_Ioi : ContinuousOn
        (fun s : ℝ ↦ Real.exp (a * s ^ (n + 1) / (n + 1)) * q s) (Set.Ioi 0) := by
      refine ContinuousOn.mul ?_ hq.continuousOn
      refine Real.continuous_exp.comp_continuousOn ?_
      refine ContinuousOn.div_const ?_ (n + 1)
      refine continuousOn_const.mul ?_
      exact ContinuousOn.rpow_const continuousOn_id fun _ hs ↦ Or.inl (Set.mem_Ioi.mp hs).ne'
    exact hcont_Ioi.stronglyMeasurableAtFilter isOpen_Ioi x hx
  have hint_deriv : HasDerivAt
      (fun u : ℝ ↦ ∫ s in x₀..u, Real.exp (a * s ^ (n + 1) / (n + 1)) * q s)
      (Real.exp (a * x ^ (n + 1) / (n + 1)) * q x) x :=
    intervalIntegral.integral_hasDerivAt_right hint_cont.intervalIntegrable
      hint_meas hint_cat
  have hprod := hexp_deriv.mul hint_deriv
  have hexp_cancel : Real.exp (-a * x ^ (n + 1) / (n + 1)) *
      Real.exp (a * x ^ (n + 1) / (n + 1)) = 1 := by
    rw [← Real.exp_add]
    have hzero : -a * x ^ (n + 1) / (n + 1) + a * x ^ (n + 1) / (n + 1) = 0 := by ring
    rw [hzero, Real.exp_zero]
  have hval : Real.exp (-a * x ^ (n + 1) / (n + 1)) * (-a * x ^ n) *
      (∫ s in x₀..x, Real.exp (a * s ^ (n + 1) / (n + 1)) * q s) +
      Real.exp (-a * x ^ (n + 1) / (n + 1)) *
        (Real.exp (a * x ^ (n + 1) / (n + 1)) * q x) =
      -a * x ^ n * varFirstOrderParticular a n q x₀ x + q x := by
    calc
      Real.exp (-a * x ^ (n + 1) / (n + 1)) * (-a * x ^ n) *
          (∫ s in x₀..x, Real.exp (a * s ^ (n + 1) / (n + 1)) * q s) +
          Real.exp (-a * x ^ (n + 1) / (n + 1)) *
            (Real.exp (a * x ^ (n + 1) / (n + 1)) * q x)
        = (-a * x ^ n) * varFirstOrderParticular a n q x₀ x +
            (Real.exp (-a * x ^ (n + 1) / (n + 1)) *
              Real.exp (a * x ^ (n + 1) / (n + 1))) * q x := by
            rw [varFirstOrderParticular_apply]
            ring
      _ = -a * x ^ n * varFirstOrderParticular a n q x₀ x + q x := by
            rw [hexp_cancel, one_mul]
  exact (by simpa only [Pi.mul_def, hval] using hprod :
    HasDerivAt (fun u ↦ Real.exp (-a * u ^ (n + 1) / (n + 1)) *
      ∫ s in x₀..u, Real.exp (a * s ^ (n + 1) / (n + 1)) * q s) _ x)

/-- `varFirstOrderParticular a n q x₀` solves `(D + a x^n I) y = q` for all `x > 0`
(`Nonhomogeneous_equations.tex`, line 204). -/
theorem varShiftOp_varFirstOrderParticular (a n : ℝ) (hn : n ≠ -1) {q : ℝ → ℝ}
    (hq : Continuous q) {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) :
    varShiftOp a n (varFirstOrderParticular a n q x₀) x = q x := by
  rw [varShiftOp_apply, (hasDerivAt_varFirstOrderParticular a n hn hq hx₀ hx).deriv]
  ring

/-- Second-order variable-coefficient DOA particular solution (`Nonhomogeneous_equations.tex`,
line 208): `y_p(x) = varFirstOrderParticular (-a) n (varFirstOrderParticular a n q x₀) x₀ x`. -/
@[expose] noncomputable def varSecondOrderParticular (a n : ℝ) (q : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  varFirstOrderParticular (-a) n (varFirstOrderParticular a n q x₀) x₀ x

/-- Unfolded definition of `varSecondOrderParticular`. -/
theorem varSecondOrderParticular_def (a n : ℝ) (q : ℝ → ℝ) (x₀ : ℝ) :
    varSecondOrderParticular a n q x₀ =
      fun x ↦ Real.exp (a * x ^ (n + 1) / (n + 1)) *
        ∫ s in x₀..x, Real.exp (-a * s ^ (n + 1) / (n + 1)) *
          varFirstOrderParticular a n q x₀ s := by
  ext x
  simp [varSecondOrderParticular, varFirstOrderParticular]

/-- Continuity of `varFirstOrderParticular a n q x₀` on `(0, ∞)` when `q` is continuous. -/
theorem continuousOn_varFirstOrderParticular (a n : ℝ) (hn : n ≠ -1) {q : ℝ → ℝ}
    (hq : Continuous q) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ContinuousOn (varFirstOrderParticular a n q x₀) (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_varFirstOrderParticular a n hn hq hx₀ hx).continuousAt.continuousWithinAt

/-- Derivative of `varSecondOrderParticular a n q x₀` at `x > 0` for `n ≠ -1` and continuous `q`. -/
theorem hasDerivAt_varSecondOrderParticular (a n : ℝ) (hn : n ≠ -1) {q : ℝ → ℝ}
    (hq : Continuous q) {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) :
    HasDerivAt (varSecondOrderParticular a n q x₀)
      (a * x ^ n * varSecondOrderParticular a n q x₀ x +
        varFirstOrderParticular a n q x₀ x) x := by
  set φ := varFirstOrderParticular a n q x₀
  have hφ_contOn : ContinuousOn φ (Set.Ioi 0) :=
    continuousOn_varFirstOrderParticular a n hn hq hx₀
  have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s ^ (n + 1) / (n + 1)))
      (Real.exp (a * x ^ (n + 1) / (n + 1)) * (a * x ^ n)) x :=
    (hasDerivAt_exponent_term a n hn hx).exp
  have hint_contOn_Ioi : ContinuousOn
      (fun s : ℝ ↦ Real.exp (-a * s ^ (n + 1) / (n + 1)) * φ s) (Set.Ioi 0) := by
    refine ContinuousOn.mul ?_ hφ_contOn
    refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.div_const ?_ (n + 1)
    refine continuousOn_const.mul ?_
    exact ContinuousOn.rpow_const continuousOn_id fun _ hs ↦ Or.inl (Set.mem_Ioi.mp hs).ne'
  have hint_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-a * s ^ (n + 1) / (n + 1)) * φ s)
      (Set.uIcc x₀ x) := by
    refine hint_contOn_Ioi.mono fun u hu ↦ ?_
    rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact lt_of_lt_of_le hx₀ h1
    · exact lt_of_lt_of_le hx h1
  have hint_cat : ContinuousAt
      (fun s : ℝ ↦ Real.exp (-a * s ^ (n + 1) / (n + 1)) * φ s) x :=
    hint_contOn_Ioi.continuousAt (Ioi_mem_nhds hx)
  have hint_deriv : HasDerivAt
      (fun u : ℝ ↦ ∫ s in x₀..u, Real.exp (-a * s ^ (n + 1) / (n + 1)) * φ s)
      (Real.exp (-a * x ^ (n + 1) / (n + 1)) * φ x) x :=
    intervalIntegral.integral_hasDerivAt_right hint_cont.intervalIntegrable
      (hint_contOn_Ioi.stronglyMeasurableAtFilter isOpen_Ioi x hx) hint_cat
  have hprod := hexp_deriv.mul hint_deriv
  have hexp_cancel : Real.exp (a * x ^ (n + 1) / (n + 1)) *
      Real.exp (-a * x ^ (n + 1) / (n + 1)) = 1 := by
    rw [← Real.exp_add]
    have hzero : a * x ^ (n + 1) / (n + 1) + -a * x ^ (n + 1) / (n + 1) = 0 := by ring
    rw [hzero, Real.exp_zero]
  have heq : varSecondOrderParticular a n q x₀ =
      fun u ↦ Real.exp (a * u ^ (n + 1) / (n + 1)) *
        ∫ s in x₀..u, Real.exp (-a * s ^ (n + 1) / (n + 1)) * φ s := by
    ext u
    simp [varSecondOrderParticular, varFirstOrderParticular, φ]
  have hval : Real.exp (a * x ^ (n + 1) / (n + 1)) * (a * x ^ n) *
      (∫ s in x₀..x, Real.exp (-a * s ^ (n + 1) / (n + 1)) * φ s) +
      Real.exp (a * x ^ (n + 1) / (n + 1)) *
        (Real.exp (-a * x ^ (n + 1) / (n + 1)) * φ x) =
      a * x ^ n * varSecondOrderParticular a n q x₀ x + φ x := by
    calc
      Real.exp (a * x ^ (n + 1) / (n + 1)) * (a * x ^ n) *
          (∫ s in x₀..x, Real.exp (-a * s ^ (n + 1) / (n + 1)) * φ s) +
          Real.exp (a * x ^ (n + 1) / (n + 1)) *
            (Real.exp (-a * x ^ (n + 1) / (n + 1)) * φ x)
        = (a * x ^ n) * varSecondOrderParticular a n q x₀ x +
            (Real.exp (a * x ^ (n + 1) / (n + 1)) *
              Real.exp (-a * x ^ (n + 1) / (n + 1))) * φ x := by
            rw [heq]
            ring
      _ = a * x ^ n * varSecondOrderParticular a n q x₀ x + φ x := by
            rw [hexp_cancel, one_mul]
  rw [heq] at hval ⊢
  exact (by simpa only [Pi.mul_def, hval] using hprod :
    HasDerivAt (fun u ↦ Real.exp (a * u ^ (n + 1) / (n + 1)) *
      ∫ s in x₀..u, Real.exp (-a * s ^ (n + 1) / (n + 1)) * φ s) _ x)

/-- Verification that `varSecondOrderParticular a n q x₀` solves both the factored equation
`(D + a x^n I)(D - a x^n I) y = q(x)` and the second-order variable-coefficient ODE
`y'' - (a n x^(n-1) + a^2 x^(2n)) y = q(x)` for all `x > 0` when `n ≠ -1` and `q` is
continuous (`Nonhomogeneous_equations.tex`, lines 196–209). -/
theorem varSecondOrderParticular_solves (a n : ℝ) (hn : n ≠ -1) {q : ℝ → ℝ}
    (hq : Continuous q) {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) :
    deriv (deriv (varSecondOrderParticular a n q x₀)) x -
      (a * n * x ^ (n - 1) + a ^ 2 * x ^ (2 * n)) *
        varSecondOrderParticular a n q x₀ x = q x := by
  have hy₁ : ∀ᶠ s in nhds x, DifferentiableAt ℝ (varSecondOrderParticular a n q x₀) s := by
    filter_upwards [eventually_gt_nhds hx] with s hs
    exact (hasDerivAt_varSecondOrderParticular a n hn hq hx₀ hs).differentiableAt
  have hshift : varShiftOp (-a) n (varSecondOrderParticular a n q x₀) =ᶠ[nhds x]
      varFirstOrderParticular a n q x₀ := by
    filter_upwards [eventually_gt_nhds hx] with s hs
    rw [varShiftOp_apply, (hasDerivAt_varSecondOrderParticular a n hn hq hx₀ hs).deriv]
    ring
  have hy₂ : DifferentiableAt ℝ (deriv (varSecondOrderParticular a n q x₀)) x := by
    have h1 : DifferentiableAt ℝ (varShiftOp (-a) n (varSecondOrderParticular a n q x₀)) x :=
      (hasDerivAt_varFirstOrderParticular a n hn hq hx₀ hx).differentiableAt.congr_of_eventuallyEq
        hshift
    have hcoeff : DifferentiableAt ℝ (fun s : ℝ ↦ a * s ^ n) x :=
      (hasDerivAt_mul_rpow a n hx).differentiableAt
    have heq : deriv (varSecondOrderParticular a n q x₀) =
        fun s ↦ varShiftOp (-a) n (varSecondOrderParticular a n q x₀) s +
          (a * s ^ n) * varSecondOrderParticular a n q x₀ s := by
      ext s
      simp [varShiftOp_apply]
    rw [heq]
    exact h1.add (hcoeff.mul hy₁.self_of_nhds)
  rw [← varShiftOp_symm_comp a n hx hy₁ hy₂, varShiftOp_apply, hshift.deriv_eq,
    hshift.self_of_nhds]
  have hφ : deriv (varFirstOrderParticular a n q x₀) x =
      -a * x ^ n * varFirstOrderParticular a n q x₀ x + q x :=
    (hasDerivAt_varFirstOrderParticular a n hn hq hx₀ hx).deriv
  rw [hφ]
  ring

end VariableCoefficients

section ErrataCounterexamples

/-- Counterexample for Section 3, Example 1 (`Nonhomogeneous_equations.tex:106`):
the printed right-hand side `exp t / 17 * (sin t + 4 cos t)` has derivative `5 / 17 ≠ 1` at
`t = 0`, so it is not an antiderivative of `exp (4 t) * cos t`
(it equals `φ(t) = exp(-3 t) ∫ exp(4 t) cos t dt`). -/
theorem erratum_example1_antideriv_ne :
    deriv (fun t : ℝ ↦ Real.exp t / 17 * (Real.sin t + 4 * Real.cos t)) 0 ≠
      Real.exp (4 * 0) * Real.cos 0 := by
  have hd : deriv (fun t : ℝ ↦ Real.exp t / 17 * (Real.sin t + 4 * Real.cos t)) 0 =
      Real.exp 0 / 17 * (5 * Real.cos 0 - 3 * Real.sin 0) :=
    (hasDerivAt_example1Phi 0).deriv
  rw [hd]
  norm_num

/-- Counterexample for Section 3, Example 3 (`Nonhomogeneous_equations.tex:144, 146–147`):
using `-1 ± 2i` instead of `1 ± 2i` annihilates `y(t) = exp ((-1 + 2i) t)` under
`(D - (-1 + 2i)I)(D - (-1 - 2i)I)`, whereas `(D^2 - 2 D + 5 I) y(0) = -4 - 8i ≠ 0`. -/
theorem erratum_example3_factorization_ne :
    let r₁ : ℂ := -1 + 2 * Complex.I
    let r₂ : ℂ := -1 - 2 * Complex.I
    let y : ℝ → ℂ := fun t ↦ Complex.exp (r₁ * (t : ℂ))
    shiftOp r₁ (shiftOp r₂ y) 0 = 0 ∧ secondOrderOp (-2 : ℂ) 5 y 0 ≠ 0 := by
  intro r₁ r₂ y
  have hd : ∀ t : ℝ, HasDerivAt y (y t * r₁) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ r₁ * (s : ℂ)) r₁ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul r₁
    exact h1.cexp
  have hy₁ : ∀ᶠ s in nhds (0 : ℝ), DifferentiableAt ℝ y s :=
    Filter.Eventually.of_forall fun s ↦ (hd s).differentiableAt
  have hd_eq : deriv y = fun s ↦ y s * r₁ := by
    ext s
    exact (hd s).deriv
  have hy₂ : DifferentiableAt ℝ (deriv y) 0 := by
    rw [hd_eq]
    exact ((hd 0).differentiableAt).mul_const r₁
  have hd2 : deriv (deriv y) 0 = y 0 * r₁ * r₁ := by
    rw [hd_eq]
    exact ((hd 0).mul_const r₁).deriv
  constructor
  · rw [shiftOp_comp_apply hy₁ hy₂, hd2, (hd 0).deriv]
    ring
  · rw [secondOrderOp_apply, hd2, (hd 0).deriv]
    have hy0 : y 0 = 1 := by simp [y]
    rw [hy0]
    intro h
    have him := congr_arg Complex.im h
    simp [r₁] at him
    norm_num at him

/-- Counterexample for Section 3, Example 5 (`Nonhomogeneous_equations.tex:192, 194`):
for `a = 1`, `n = 1`, and `y(x) = 1` at `x = 1 > 0`, `(D + x I)((D - x I) y)(1) = -2`, whereas
`y''(1) - a^2 x^(2n) y(1) = -1` (differing by the `-a n x^(n-1) y` term omitted in line 194). -/
theorem erratum_example5_factorization_ne :
    let y : ℝ → ℝ := fun _ ↦ 1
    varShiftOp 1 1 (varShiftOp (-1) 1 y) 1 = -2 ∧
      deriv (deriv y) 1 - 1 ^ 2 * (1 : ℝ) ^ (2 * (1 : ℝ)) * y 1 = -1 ∧
      varShiftOp 1 1 (varShiftOp (-1) 1 y) 1 ≠
        deriv (deriv y) 1 - 1 ^ 2 * (1 : ℝ) ^ (2 * (1 : ℝ)) * y 1 := by
  intro y
  have hy₁ : ∀ᶠ s in nhds (1 : ℝ), DifferentiableAt ℝ y s :=
    Filter.Eventually.of_forall fun _ ↦ differentiableAt_const 1
  have hy₂ : DifferentiableAt ℝ (deriv y) 1 := by
    have hd : deriv y = fun _ ↦ (0 : ℝ) := by
      ext s
      exact deriv_const s (1 : ℝ)
    rw [hd]
    exact differentiableAt_const 0
  have hcomp : varShiftOp 1 1 (varShiftOp (-1) 1 y) 1 = -2 := by
    rw [varShiftOp_symm_comp 1 1 zero_lt_one hy₁ hy₂]
    have hd0 : deriv (deriv y) 1 = 0 := by
      have hd : deriv y = fun _ ↦ (0 : ℝ) := by
        ext s
        exact deriv_const s (1 : ℝ)
      rw [hd]
      exact deriv_const 1 (0 : ℝ)
    rw [hd0]
    norm_num [y]
  have hrhs : deriv (deriv y) 1 - 1 ^ 2 * (1 : ℝ) ^ (2 * (1 : ℝ)) * y 1 = -1 := by
    have hd0 : deriv (deriv y) 1 = 0 := by
      have hd : deriv y = fun _ ↦ (0 : ℝ) := by
        ext s
        exact deriv_const s (1 : ℝ)
      rw [hd]
      exact deriv_const 1 (0 : ℝ)
    rw [hd0]
    norm_num [y]
  refine ⟨hcomp, hrhs, ?_⟩
  rw [hcomp, hrhs]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2503_07616
