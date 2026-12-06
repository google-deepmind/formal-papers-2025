module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stylianos Savva, "Norm-Stabilized
   Imaginary-Time Evolution via Feedback Control", arXiv:2507.11700,
   https://arxiv.org/abs/2507.11700. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Cosh

/-!
# Hyperbolic Secant Soliton Profile and Focusing NLSE Eigenstate Analysis

This module formalizes the analytical properties of the bright hyperbolic secant soliton profile
`ψ(x) = sech(x) = (cosh x)⁻¹` and its amplitude-scaled family `ψ_A(x) = A * (cosh x)⁻¹` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_11700.solitonProfile`, `Papers.arxiv_2507_11700.scaledSolitonProfile`:
  the unit-amplitude and amplitude-scaled hyperbolic secant profiles valued in `ℂ`.
- `Papers.arxiv_2507_11700.focusingHamiltonianAction`,
  `Papers.arxiv_2507_11700.nlseOperator`:
  the focusing and general cubic nonlinear Schrödinger Hamiltonian operators.
- `Papers.arxiv_2507_11700.contDiff_solitonProfile`,
  `Papers.arxiv_2507_11700.hasDerivAt_solitonProfile`,
  `Papers.arxiv_2507_11700.deriv_solitonProfile`,
  `Papers.arxiv_2507_11700.hasDerivAt_deriv_solitonProfile`,
  `Papers.arxiv_2507_11700.iteratedDeriv_two_solitonProfile`:
  smoothness and exact first and second derivatives of `solitonProfile`.
- `Papers.arxiv_2507_11700.nlseOperator_solitonProfile`,
  `Papers.arxiv_2507_11700.nlseOperator_scaledSolitonProfile`,
  `Papers.arxiv_2507_11700.nlseOperator_solitonProfile_eq_neg_half_iff`,
  `Papers.arxiv_2507_11700.not_isEigenstate_nlseOperator_solitonProfile_of_ne_neg_one`,
  `Papers.arxiv_2507_11700.nlseOperator_scaledSolitonProfile_eq_neg_half`,
  `Papers.arxiv_2507_11700.focusingHamiltonianAction_scaledSolitonProfile`:
  exact action of the cubic NLSE Hamiltonian on hyperbolic secant profiles, characterization of
  the focusing coupling `g = -1`, non-eigenstate proof for `g ≠ -1`, and amplitude-scaled repairs.
- `Papers.arxiv_2507_11700.integrable_norm_solitonProfile_sq`,
  `Papers.arxiv_2507_11700.integral_norm_solitonProfile_sq`,
  `Papers.arxiv_2507_11700.intervalIntegral_norm_solitonProfile_sq`:
  whole-line and finite-interval squared `L^2` norms of `solitonProfile`.

## Source correspondence

- `main.tex`, Section 2 (Mathematical Formulation, Domain and
  Boundary Conditions) and Section 4 (Hamiltonian Construction, Initial Condition): definition of
  the NLSE Hamiltonian `H[ψ] = -(1/2) ∂²ψ/∂x² + g |ψ|² ψ` and the initial soliton profile
  `ψ(x, 0) = 1 / cosh(x)` on `[-L/2, L/2]`.

## Formalization Notes

1. **Focusing nonlinearity sign for the bright soliton** (`main.tex`,
   Section 2): The source defines `H[ψ] = -(1/2) ∂²ψ/∂x² + g |ψ|² ψ` and states that
   `ψ(x, 0) = 1 / cosh(x)` corresponds to the known soliton solution for `g > 0`. Because
   `(sech x)'' = sech x - 2 sech³ x`, we have
   `H[sech](x) = -(1/2) sech(x) + (1 + g) sech³(x)`. Thus `sech(x)` is an eigenstate of `H` if and
   only if `g = -1` (and for any `g ≠ -1`, including `g > 0`, no `E ∈ ℂ` satisfies
   `H[sech] = E · sech`). Under the focusing sign convention `H_foc[ψ] = -(1/2) ψ'' - g |ψ|² ψ`
   with `g > 0`, the scaled profile `√(1 / g) sech(x)` (and `sech(x)` when `g = 1`) is an
   eigenstate with eigenvalue `-1/2`; equivalently, for `H` with `g < 0`, `√(-1 / g) sech(x)` is
   an eigenstate with eigenvalue `-1/2`.
2. **`L^2` norm of the unit-amplitude soliton** (`main.tex`,
   Section 4): The source describes `ψ(x, 0) = 1 / cosh(x)` as normalized over the domain. In
   fact, `∫_{-∞}^∞ |sech(x)|² dx = 2`, and on any symmetric finite interval `[-L/2, L/2]`,
   `∫_{-L/2}^{L/2} |sech(x)|² dx = 2 tanh(L / 2)`, which lies strictly in `(0, 2)` for all
   `L > 0`.
-/

@[expose] public section

namespace Papers.arxiv_2507_11700

/-! ### Hyperbolic Secant Profiles and Cubic NLSE Operators -/

/-- The unit-amplitude bright soliton profile `ψ(x) = (cosh x)⁻¹` valued in `ℂ`. -/
noncomputable def solitonProfile (x : ℝ) : ℂ :=
  ((Real.cosh x)⁻¹ : ℂ)

/-- Definitional unfolding of `solitonProfile`. -/
theorem solitonProfile_def :
    solitonProfile = fun x : ℝ ↦ ((Real.cosh x)⁻¹ : ℂ) :=
  rfl

/-- Pointwise evaluation of `solitonProfile`. -/
@[simp, grind =]
theorem solitonProfile_apply (x : ℝ) :
    solitonProfile x = ((Real.cosh x)⁻¹ : ℂ) :=
  rfl

/-- The amplitude-scaled bright soliton profile `ψ_A(x) = A * (cosh x)⁻¹` valued in `ℂ`. -/
noncomputable def scaledSolitonProfile (A x : ℝ) : ℂ :=
  ((A * (Real.cosh x)⁻¹ : ℝ) : ℂ)

/-- Definitional unfolding of `scaledSolitonProfile`. -/
theorem scaledSolitonProfile_def :
    scaledSolitonProfile = fun A x : ℝ ↦ ((A * (Real.cosh x)⁻¹ : ℝ) : ℂ) :=
  rfl

/-- Pointwise evaluation of `scaledSolitonProfile`. -/
@[simp, grind =]
theorem scaledSolitonProfile_apply (A x : ℝ) :
    scaledSolitonProfile A x = ((A * (Real.cosh x)⁻¹ : ℝ) : ℂ) :=
  rfl

/-- Scaling `solitonProfile` by a real amplitude `A` gives `scaledSolitonProfile A`. -/
theorem scaledSolitonProfile_eq_mul (A x : ℝ) :
    scaledSolitonProfile A x = (A : ℂ) * solitonProfile x := by
  simp [Complex.ofReal_mul]

/-- The unit-amplitude `scaledSolitonProfile 1` agrees with `solitonProfile` as functions. -/
theorem scaledSolitonProfile_one_eq :
    scaledSolitonProfile 1 = solitonProfile := by
  ext x
  simp

/-- The unit-amplitude `scaledSolitonProfile 1` agrees with `solitonProfile` pointwise. -/
theorem scaledSolitonProfile_one (x : ℝ) :
    scaledSolitonProfile 1 x = solitonProfile x := by
  simp

/-- The focusing cubic nonlinear Schrödinger Hamiltonian operator
`H_foc[φ](x) = -(1/2) φ''(x) - g |φ(x)|² φ(x)`. -/
noncomputable def focusingHamiltonianAction (g : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(1 / 2 : ℂ) * iteratedDeriv 2 φ x - (g : ℂ) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) * φ x

/-- Definitional unfolding of `focusingHamiltonianAction`. -/
theorem focusingHamiltonianAction_def :
    focusingHamiltonianAction = fun (g : ℝ) (φ : ℝ → ℂ) (x : ℝ) ↦
      -(1 / 2 : ℂ) * iteratedDeriv 2 φ x - (g : ℂ) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) * φ x :=
  rfl

/-- Pointwise evaluation of `focusingHamiltonianAction`. -/
@[simp, grind =]
theorem focusingHamiltonianAction_apply (g : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    focusingHamiltonianAction g φ x =
      -(1 / 2 : ℂ) * iteratedDeriv 2 φ x - (g : ℂ) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) * φ x :=
  rfl

/-- The cubic NLSE Hamiltonian operator `H[φ](x) = -(1/2) φ''(x) + g |φ(x)|² φ(x)`. -/
noncomputable def nlseOperator (g : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(1 / 2 : ℂ) * iteratedDeriv 2 φ x + (g : ℂ) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) * φ x

/-- Definitional unfolding of `nlseOperator`. -/
theorem nlseOperator_def :
    nlseOperator = fun (g : ℝ) (φ : ℝ → ℂ) (x : ℝ) ↦
      -(1 / 2 : ℂ) * iteratedDeriv 2 φ x + (g : ℂ) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) * φ x :=
  rfl

/-- Pointwise evaluation of `nlseOperator`. -/
@[simp, grind =]
theorem nlseOperator_apply (g : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    nlseOperator g φ x =
      -(1 / 2 : ℂ) * iteratedDeriv 2 φ x + (g : ℂ) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) * φ x :=
  rfl

/-- The focusing Hamiltonian with parameter `g` coincides with `nlseOperator (-g)`. -/
theorem focusingHamiltonianAction_eq_nlseOperator_neg (g : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    focusingHamiltonianAction g φ x = nlseOperator (-g) φ x := by
  simp [sub_eq_add_neg]

/-! ### Smoothness and Derivatives of `solitonProfile` -/

/-- The hyperbolic secant profile `solitonProfile` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_solitonProfile : ContDiff ℝ ⊤ solitonProfile := by
  have hreal : ContDiff ℝ ⊤ (fun x : ℝ ↦ (Real.cosh x)⁻¹) :=
    Real.contDiff_cosh.inv fun x ↦ (Real.cosh_pos x).ne'
  have hfun : solitonProfile = Complex.ofRealCLM ∘ (fun x : ℝ ↦ (Real.cosh x)⁻¹) := by
    ext x
    simp
  rw [hfun]
  exact Complex.ofRealCLM.contDiff.comp hreal

/-- The scaled profile `scaledSolitonProfile A` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_scaledSolitonProfile (A : ℝ) :
    ContDiff ℝ ⊤ (scaledSolitonProfile A) := by
  have hreal : ContDiff ℝ ⊤ (fun x : ℝ ↦ A * (Real.cosh x)⁻¹) :=
    contDiff_const.mul (Real.contDiff_cosh.inv fun x ↦ (Real.cosh_pos x).ne')
  have hfun :
      scaledSolitonProfile A = Complex.ofRealCLM ∘ (fun x : ℝ ↦ A * (Real.cosh x)⁻¹) := by
    ext x
    simp
  rw [hfun]
  exact Complex.ofRealCLM.contDiff.comp hreal

/-- Pointwise first derivative of `solitonProfile`:
`HasDerivAt solitonProfile (-((Real.tanh x * (Real.cosh x)⁻¹ : ℝ) : ℂ)) x`. -/
theorem hasDerivAt_solitonProfile (x : ℝ) :
    HasDerivAt solitonProfile (-((Real.tanh x * (Real.cosh x)⁻¹ : ℝ) : ℂ)) x := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_inv_cosh x)
  have hfun : solitonProfile = Complex.ofRealCLM ∘ (fun y : ℝ ↦ (Real.cosh y)⁻¹) := by
    ext y
    simp
  rw [hfun]
  simpa [Complex.ofRealCLM_apply] using h

/-- First derivative of `solitonProfile`:
`deriv solitonProfile x = -((Real.tanh x * (Real.cosh x)⁻¹ : ℝ) : ℂ)`. -/
theorem deriv_solitonProfile (x : ℝ) :
    deriv solitonProfile x = -((Real.tanh x * (Real.cosh x)⁻¹ : ℝ) : ℂ) :=
  (hasDerivAt_solitonProfile x).deriv

private theorem hasDerivAt_neg_tanh_mul_inv_cosh (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -(Real.tanh y * (Real.cosh y)⁻¹))
      ((Real.cosh x)⁻¹ - 2 * (Real.cosh x ^ 3)⁻¹) x := by
  have hprod := (Real.hasDerivAt_tanh x).mul (Real.hasDerivAt_inv_cosh x)
  have hneg := hprod.neg
  convert hneg using 1
  have htanh : Real.tanh x ^ 2 = 1 - (Real.cosh x ^ 2)⁻¹ := by
    have h1 := Real.one_sub_tanh_sq x
    rw [one_div] at h1
    linarith
  have halg :
      -(1 / Real.cosh x ^ 2 * (Real.cosh x)⁻¹ + Real.tanh x * (-Real.tanh x * (Real.cosh x)⁻¹)) =
        (Real.tanh x ^ 2 - (Real.cosh x ^ 2)⁻¹) * (Real.cosh x)⁻¹ := by
    ring
  rw [halg, htanh]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp
  ring

/-- Pointwise second derivative of `solitonProfile` via `HasDerivAt (deriv solitonProfile)`:
`(deriv solitonProfile)'(x) = (((Real.cosh x)⁻¹ - 2 * (Real.cosh x ^ 3)⁻¹ : ℝ) : ℂ)`. -/
theorem hasDerivAt_deriv_solitonProfile (x : ℝ) :
    HasDerivAt (deriv solitonProfile)
      ((((Real.cosh x)⁻¹ - 2 * (Real.cosh x ^ 3)⁻¹ : ℝ) : ℂ)) x := by
  have hfun :
      deriv solitonProfile =
        Complex.ofRealCLM ∘ (fun y : ℝ ↦ -(Real.tanh y * (Real.cosh y)⁻¹)) := by
    ext y
    simp [deriv_solitonProfile]
  rw [hfun]
  simpa [Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_neg_tanh_mul_inv_cosh x)

/-- Second iterated derivative of `solitonProfile`:
`iteratedDeriv 2 solitonProfile x = (((Real.cosh x)⁻¹ - 2 * (Real.cosh x ^ 3)⁻¹ : ℝ) : ℂ)`. -/
theorem iteratedDeriv_two_solitonProfile (x : ℝ) :
    iteratedDeriv 2 solitonProfile x =
      (((Real.cosh x)⁻¹ - 2 * (Real.cosh x ^ 3)⁻¹ : ℝ) : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_solitonProfile x).deriv

/-- Second iterated derivative of `scaledSolitonProfile A`. -/
theorem iteratedDeriv_two_scaledSolitonProfile (A x : ℝ) :
    iteratedDeriv 2 (scaledSolitonProfile A) x =
      (A : ℂ) * (((Real.cosh x)⁻¹ - 2 * (Real.cosh x ^ 3)⁻¹ : ℝ) : ℂ) := by
  have hfun : scaledSolitonProfile A = fun y : ℝ ↦ (A : ℂ) * solitonProfile y := by
    ext y
    exact scaledSolitonProfile_eq_mul A y
  have hd1 : Differentiable ℝ solitonProfile :=
    contDiff_solitonProfile.differentiable (by simp)
  have hderiv : deriv (fun y : ℝ ↦ (A : ℂ) * solitonProfile y) =
      fun y : ℝ ↦ (A : ℂ) * deriv solitonProfile y := by
    ext y
    exact deriv_const_mul (A : ℂ) (hd1 y)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfun, hderiv]
  rw [deriv_const_mul (A : ℂ) (hasDerivAt_deriv_solitonProfile x).differentiableAt]
  rw [(hasDerivAt_deriv_solitonProfile x).deriv]

/-! ### Action of the Cubic NLSE Operator on Hyperbolic Secant Profiles -/

/-- Exact action of `nlseOperator g` on `solitonProfile` for any real coupling `g`:
`nlseOperator g solitonProfile x = -(1 / 2) * solitonProfile x + (1 + g) * (cosh x ^ 3)⁻¹`. -/
theorem nlseOperator_solitonProfile (g x : ℝ) :
    nlseOperator g solitonProfile x =
      -(1 / 2 : ℂ) * solitonProfile x +
        ((1 + g : ℝ) : ℂ) * (((Real.cosh x ^ 3)⁻¹ : ℝ) : ℂ) := by
  have hnorm : ‖solitonProfile x‖ = (Real.cosh x)⁻¹ := by
    rw [solitonProfile_apply, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.cosh_pos x).le]
  rw [nlseOperator_apply, iteratedDeriv_two_solitonProfile, hnorm, solitonProfile_apply]
  push_cast
  have hc : (Real.cosh x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos x).ne'
  field_simp
  ring

/-- Exact action of `nlseOperator g` on `scaledSolitonProfile A` for any real `g` and `A`:
`nlseOperator g (scaledSolitonProfile A) x =`
`-(1 / 2) * scaledSolitonProfile A x + A * (1 + g * A ^ 2) * (cosh x ^ 3)⁻¹`. -/
theorem nlseOperator_scaledSolitonProfile (g A x : ℝ) :
    nlseOperator g (scaledSolitonProfile A) x =
      -(1 / 2 : ℂ) * scaledSolitonProfile A x +
        ((A * (1 + g * A ^ 2) : ℝ) : ℂ) * (((Real.cosh x ^ 3)⁻¹ : ℝ) : ℂ) := by
  have hnorm : ‖scaledSolitonProfile A x‖ = |A * (Real.cosh x)⁻¹| := by
    rw [scaledSolitonProfile_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [nlseOperator_apply, iteratedDeriv_two_scaledSolitonProfile, hnorm, scaledSolitonProfile_apply,
    sq_abs]
  push_cast
  have hc : (Real.cosh x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos x).ne'
  field_simp
  ring

/-- Exact action of `focusingHamiltonianAction g` on `solitonProfile`. -/
theorem focusingHamiltonianAction_solitonProfile (g x : ℝ) :
    focusingHamiltonianAction g solitonProfile x =
      -(1 / 2 : ℂ) * solitonProfile x +
        ((1 - g : ℝ) : ℂ) * (((Real.cosh x ^ 3)⁻¹ : ℝ) : ℂ) := by
  rw [focusingHamiltonianAction_eq_nlseOperator_neg, nlseOperator_solitonProfile, sub_eq_add_neg]

/-- Exact action of `focusingHamiltonianAction g` on `scaledSolitonProfile A`. -/
theorem focusingHamiltonianAction_scaledSolitonProfile_eq (g A x : ℝ) :
    focusingHamiltonianAction g (scaledSolitonProfile A) x =
      -(1 / 2 : ℂ) * scaledSolitonProfile A x +
        ((A * (1 - g * A ^ 2) : ℝ) : ℂ) * (((Real.cosh x ^ 3)⁻¹ : ℝ) : ℂ) := by
  rw [focusingHamiltonianAction_eq_nlseOperator_neg, nlseOperator_scaledSolitonProfile]
  ring_nf

/-! ### Sign Characterization, Non-Eigenstate Proof, and Focusing Repairs -/

/-- The unit-amplitude profile `solitonProfile` is an eigenstate of `nlseOperator g` with
eigenvalue `-(1 / 2 : ℂ)` if and only if `g = -1`. -/
theorem nlseOperator_solitonProfile_eq_neg_half_iff (g : ℝ) :
    (∀ x : ℝ, nlseOperator g solitonProfile x = -(1 / 2 : ℂ) * solitonProfile x) ↔
      g = -1 := by
  constructor
  · intro h
    have h0 := h 0
    rw [nlseOperator_solitonProfile g 0] at h0
    have hcoeff : ((1 + g : ℝ) : ℂ) * (((Real.cosh 0 ^ 3)⁻¹ : ℝ) : ℂ) = 0 := by
      linear_combination h0
    simp only [Real.cosh_zero, one_pow, inv_one, Complex.ofReal_one, mul_one,
      Complex.ofReal_eq_zero] at hcoeff
    linarith
  · rintro rfl x
    rw [nlseOperator_solitonProfile]
    simp

/-- For any coupling `g ≠ -1` (in particular for `g > 0`), `solitonProfile` is not an
eigenstate of `nlseOperator g` for any complex eigenvalue `E`. -/
theorem not_isEigenstate_nlseOperator_solitonProfile_of_ne_neg_one {g : ℝ} (hg : g ≠ -1) :
    ¬ ∃ E : ℂ, ∀ x : ℝ, nlseOperator g solitonProfile x = E * solitonProfile x := by
  rintro ⟨E, hE⟩
  have h0 := hE 0
  rw [nlseOperator_solitonProfile g 0, solitonProfile_apply, Real.cosh_zero, one_pow] at h0
  simp only [inv_one, Complex.ofReal_one, mul_one] at h0
  have h1 := hE 1
  rw [nlseOperator_solitonProfile g 1, ← h0, add_mul, solitonProfile_apply] at h1
  have hcancel :
      ((1 + g : ℝ) : ℂ) * (((Real.cosh 1 ^ 3)⁻¹ : ℝ) : ℂ) =
        ((1 + g : ℝ) : ℂ) * ((Real.cosh 1)⁻¹ : ℂ) := by
    linear_combination h1
  have hg1 : ((1 + g : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by intro h; apply hg; linarith)
  rw [← Complex.ofReal_inv] at hcancel
  have hpow : (Real.cosh 1 ^ 3)⁻¹ = (Real.cosh 1)⁻¹ :=
    Complex.ofReal_inj.mp (mul_left_cancel₀ hg1 hcancel)
  have hcosh_gt_one : 1 < Real.cosh 1 := by
    rw [Real.cosh_eq]
    have hexp1 : 2 < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hexp_neg1 : 0 < Real.exp (-1) := Real.exp_pos (-1)
    linarith
  have hc_ne : Real.cosh 1 ≠ 0 := by linarith
  have hsq : (Real.cosh 1) ^ 2 = 1 := by
    calc
      (Real.cosh 1) ^ 2 = (Real.cosh 1) ^ 3 * (Real.cosh 1)⁻¹ := by field_simp
      _ = (Real.cosh 1) ^ 3 * (Real.cosh 1 ^ 3)⁻¹ := by rw [← hpow]
      _ = 1 := by field_simp
  nlinarith

/-- For any positive coupling `0 < g`, `solitonProfile` is not an eigenstate of
`nlseOperator g` for any complex eigenvalue `E`. -/
theorem not_isEigenstate_nlseOperator_solitonProfile_of_pos {g : ℝ} (hg : 0 < g) :
    ¬ ∃ E : ℂ, ∀ x : ℝ, nlseOperator g solitonProfile x = E * solitonProfile x :=
  not_isEigenstate_nlseOperator_solitonProfile_of_ne_neg_one (by linarith)

/-- For any negative coupling `g < 0`, the scaled profile
`scaledSolitonProfile (Real.sqrt (-1 / g))` is an eigenstate of `nlseOperator g` with
eigenvalue `-(1 / 2 : ℂ)`. -/
theorem nlseOperator_scaledSolitonProfile_eq_neg_half {g : ℝ} (hg : g < 0) (x : ℝ) :
    nlseOperator g (scaledSolitonProfile (Real.sqrt (-1 / g))) x =
      -(1 / 2 : ℂ) * scaledSolitonProfile (Real.sqrt (-1 / g)) x := by
  rw [nlseOperator_scaledSolitonProfile]
  have hnonneg : 0 ≤ -1 / g := div_nonneg_of_nonpos (by norm_num) hg.le
  have hsq : Real.sqrt (-1 / g) ^ 2 = -1 / g := Real.sq_sqrt hnonneg
  have hzero : 1 + g * Real.sqrt (-1 / g) ^ 2 = 0 := by
    rw [hsq]
    have hg_ne : g ≠ 0 := hg.ne
    field_simp
    ring
  rw [hzero, mul_zero, Complex.ofReal_zero, zero_mul, add_zero]

/-- For any positive focusing coupling `0 < g`, the scaled profile
`scaledSolitonProfile (Real.sqrt (1 / g))` is an eigenstate of `focusingHamiltonianAction g`
with eigenvalue `-(1 / 2 : ℂ)`. -/
theorem focusingHamiltonianAction_scaledSolitonProfile {g : ℝ} (hg : 0 < g) (x : ℝ) :
    focusingHamiltonianAction g (scaledSolitonProfile (Real.sqrt (1 / g))) x =
      -(1 / 2 : ℂ) * scaledSolitonProfile (Real.sqrt (1 / g)) x := by
  rw [focusingHamiltonianAction_eq_nlseOperator_neg]
  have hneg : -g < 0 := neg_lt_zero.mpr hg
  have hdiv : (1 : ℝ) / g = -1 / -g := by ring
  rw [hdiv]
  exact nlseOperator_scaledSolitonProfile_eq_neg_half hneg x

/-- At focusing coupling `g = 1`, `solitonProfile` is an eigenstate of
`focusingHamiltonianAction 1` with eigenvalue `-(1 / 2 : ℂ)`. -/
theorem focusingHamiltonianAction_one_solitonProfile (x : ℝ) :
    focusingHamiltonianAction 1 solitonProfile x = -(1 / 2 : ℂ) * solitonProfile x := by
  have h := focusingHamiltonianAction_scaledSolitonProfile one_pos x
  rw [div_one, Real.sqrt_one, scaledSolitonProfile_one_eq] at h
  exact h

/-! ### Whole-Line and Finite-Interval `L^2` Norms -/

/-- Pointwise squared norm of `solitonProfile`:
`‖solitonProfile x‖ ^ 2 = 1 / Real.cosh x ^ 2`. -/
theorem norm_solitonProfile_sq (x : ℝ) :
    ‖solitonProfile x‖ ^ 2 = 1 / Real.cosh x ^ 2 := by
  rw [solitonProfile_apply, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos x).le, inv_pow, one_div]

/-- Pointwise squared norm of `scaledSolitonProfile A`:
`‖scaledSolitonProfile A x‖ ^ 2 = A ^ 2 / Real.cosh x ^ 2`. -/
theorem norm_scaledSolitonProfile_sq (A x : ℝ) :
    ‖scaledSolitonProfile A x‖ ^ 2 = A ^ 2 / Real.cosh x ^ 2 := by
  rw [scaledSolitonProfile_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    div_eq_mul_inv]

/-- The squared modulus `‖solitonProfile x‖ ^ 2` is Lebesgue integrable on `ℝ`. -/
theorem integrable_norm_solitonProfile_sq :
    MeasureTheory.Integrable (fun x : ℝ ↦ ‖solitonProfile x‖ ^ 2) := by
  simpa only [norm_solitonProfile_sq] using TauCeti.integrable_one_div_cosh_sq

/-- The squared modulus `‖scaledSolitonProfile A x‖ ^ 2` is Lebesgue integrable on `ℝ`. -/
theorem integrable_norm_scaledSolitonProfile_sq (A : ℝ) :
    MeasureTheory.Integrable (fun x : ℝ ↦ ‖scaledSolitonProfile A x‖ ^ 2) := by
  have hfun :
      (fun x : ℝ ↦ ‖scaledSolitonProfile A x‖ ^ 2) =
        fun x : ℝ ↦ A ^ 2 * (1 / Real.cosh x ^ 2) := by
    ext x
    rw [norm_scaledSolitonProfile_sq, one_div, div_eq_mul_inv]
  rw [hfun]
  exact TauCeti.integrable_one_div_cosh_sq.const_mul (A ^ 2)

/-- The whole-line `L^2` norm squared of `solitonProfile` equals `2`. -/
theorem integral_norm_solitonProfile_sq :
    ∫ x : ℝ, ‖solitonProfile x‖ ^ 2 = 2 := by
  simpa only [norm_solitonProfile_sq] using TauCeti.integral_one_div_cosh_sq

/-- The whole-line `L^2` norm squared of `scaledSolitonProfile A` equals `2 * A ^ 2`. -/
theorem integral_norm_scaledSolitonProfile_sq (A : ℝ) :
    ∫ x : ℝ, ‖scaledSolitonProfile A x‖ ^ 2 = 2 * A ^ 2 := by
  have hfun :
      (fun x : ℝ ↦ ‖scaledSolitonProfile A x‖ ^ 2) =
        fun x : ℝ ↦ A ^ 2 * (1 / Real.cosh x ^ 2) := by
    ext x
    rw [norm_scaledSolitonProfile_sq, one_div, div_eq_mul_inv]
  rw [hfun, MeasureTheory.integral_const_mul, TauCeti.integral_one_div_cosh_sq, mul_comm]

/-- The finite-interval `L^2` norm squared of `solitonProfile` on `[-L / 2, L / 2]` equals
`2 * Real.tanh (L / 2)`. -/
theorem intervalIntegral_norm_solitonProfile_sq (L : ℝ) :
    ∫ x in (-L / 2)..(L / 2), ‖solitonProfile x‖ ^ 2 = 2 * Real.tanh (L / 2) := by
  simp_rw [norm_solitonProfile_sq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_tanh x)
    TauCeti.integrable_one_div_cosh_sq.intervalIntegrable]
  rw [neg_div, Real.tanh_neg]
  ring

/-- The finite-interval `L^2` norm squared of `scaledSolitonProfile A` on `[-L / 2, L / 2]`
equals `2 * A ^ 2 * Real.tanh (L / 2)`. -/
theorem intervalIntegral_norm_scaledSolitonProfile_sq (A L : ℝ) :
    ∫ x in (-L / 2)..(L / 2), ‖scaledSolitonProfile A x‖ ^ 2 =
      2 * A ^ 2 * Real.tanh (L / 2) := by
  have hfun :
      (fun x : ℝ ↦ ‖scaledSolitonProfile A x‖ ^ 2) =
        fun x : ℝ ↦ A ^ 2 * ‖solitonProfile x‖ ^ 2 := by
    ext x
    rw [norm_scaledSolitonProfile_sq, norm_solitonProfile_sq, one_div, div_eq_mul_inv]
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral_norm_solitonProfile_sq]
  ring

/-- For any positive domain length `0 < L`, the finite-interval `L^2` norm squared of
`solitonProfile` on `[-L / 2, L / 2]` is strictly positive. -/
theorem intervalIntegral_norm_solitonProfile_sq_pos {L : ℝ} (hL : 0 < L) :
    0 < ∫ x in (-L / 2)..(L / 2), ‖solitonProfile x‖ ^ 2 := by
  rw [intervalIntegral_norm_solitonProfile_sq]
  have htanh : 0 < Real.tanh (L / 2) := by
    simpa only [Real.tanh_zero] using Real.tanh_lt_tanh_iff.mpr (half_pos hL)
  linarith

/-- For any domain length `L`, the finite-interval `L^2` norm squared of `solitonProfile` on
`[-L / 2, L / 2]` is strictly less than `2`. -/
theorem intervalIntegral_norm_solitonProfile_sq_lt_two (L : ℝ) :
    ∫ x in (-L / 2)..(L / 2), ‖solitonProfile x‖ ^ 2 < 2 := by
  rw [intervalIntegral_norm_solitonProfile_sq]
  linarith [Real.tanh_lt_one (L / 2)]

/-- For any positive domain length `0 < L`, the finite-interval `L^2` norm squared of
`solitonProfile` on `[-L / 2, L / 2]` lies strictly in `(0, 2)`. -/
theorem intervalIntegral_norm_solitonProfile_sq_mem_Ioo {L : ℝ} (hL : 0 < L) :
    ∫ x in (-L / 2)..(L / 2), ‖solitonProfile x‖ ^ 2 ∈ Set.Ioo 0 2 :=
  ⟨intervalIntegral_norm_solitonProfile_sq_pos hL,
    intervalIntegral_norm_solitonProfile_sq_lt_two L⟩

end Papers.arxiv_2507_11700
