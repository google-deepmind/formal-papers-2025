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

public import Papers.arxiv_2507_11700.ContinuousITE
public import Papers.arxiv_2507_11700.DiscreteRK4
public import Papers.arxiv_2507_11700.SolitonProfile

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cross-Module Bridges, Joint Non-Vacuity Witnesses, and Source Discrepancy Counterexamples

This module connects the continuous imaginary-time evolution (`ContinuousITE`), hyperbolic secant
soliton (`SolitonProfile`), and discrete finite-difference RK4 (`DiscreteRK4`) modules for the
one-dimensional nonlinear Schrödinger equation (NLSE), provides joint non-vacuity witnesses on
non-degenerate periodic wavefunctions and grids, and establishes compiling Lean counterexamples
on genuine carriers for the mathematical discrepancies in `main.tex`
(`arXiv:2507.11700`) under standard Lean axioms.

## Main declarations

* `nlseOperator_eq_nlseHamiltonian`, `nlseOperator_apply_eq_nlseHamiltonian`: definitional
  agreement between `nlseOperator` and `nlseHamiltonian`.
* `l2NormSq_solitonProfile`, `l2NormSq_scaledSolitonProfile`, `l2NormSq_solitonProfile_eq_one_iff`,
  `one_lt_l2NormSq_solitonProfile_of_two_le`, `l2NormSq_normalizedSolitonProfile`: exact periodic
  `L²` norm of `solitonProfile`, characterization of unit norm (`tanh(L / 2) = 1 / 2`), failure of
  unit normalization for `L ≥ 2`, and exact domain normalization via amplitude rescaling.
* `proportionalRealFeedback_nonstationary_witness`, `lagrangeMultiplier_energy_decay_witness`,
  `discreteRK4_fourPointGrid_witness`: joint intended-domain non-vacuity witnesses on
  non-stationary, spatially varying periodic wavefunctions and 4-point periodic grids.
* `nonlinear_feedbackITE_norm_drift_example`, `solitonProfile_defocusing_counterexample`,
  `solitonProfile_norm_not_one_counterexample`,
  `discreteRK4_adaptive_norm_dissipation_counterexample`: compiling counterexamples on genuine
  carriers for the continuous phase-feedback norm-drift claim, the focusing nonlinearity sign
  for `sech(x)`, the domain `L²` normalization of `sech(x)`, and the adaptive RK4 norm
  dissipation on periodic grids.

## Source correspondence

* `main.tex`, Sections 2–5 and Appendix A: end-to-end verification
  of the continuous NLSE ITE model, hyperbolic secant soliton initial data, and periodic
  finite-difference RK4 feedback discretization.

## Formalization Notes

1. **Continuous imaginary phase feedback** (`main.tex`,
   Sections 2–3): `nonlinear_feedbackITE_norm_drift_example` (alongside
   `feedbackITE_norm_drift_example`) exhibits a smooth periodic solution of `IsFeedbackITE` and
   `IsProportionalPhaseFeedback` with nonzero cubic coupling `g = -2` whose `L²` norm strictly
   decays for all feedback gains `α : ℝ`.
2. **Nonlinearity sign for the bright soliton** (`main.tex`,
   Section 2): `solitonProfile_defocusing_counterexample` verifies that for `g > 0`,
   `solitonProfile` is not an eigenstate of `nlseHamiltonian g` for any complex eigenvalue.
3. **`L²` normalization of the bright soliton** (`main.tex`,
   Sections 4–5): `solitonProfile_norm_not_one_counterexample` verifies that `solitonProfile` does
   not have squared `L²` norm `1` on `ℝ` (where it equals `2`) or on `[-L / 2, L / 2]` for `L ≥ 2`
   (including `L = 2π` and `L = 10`).
4. **Adaptive RK4 with outer-level imaginary feedback** (`main.tex`,
   Section 4 and Appendix A.3): `discreteRK4_adaptive_norm_dissipation_counterexample` exhibits a
   periodic 4-point grid state with `g = 1` where one adaptive RK4 step strictly dissipates
   `discreteL2NormSq` relative to baseline (`μ = 0`) RK4.
-/

@[expose] public section

namespace Papers.arxiv_2507_11700

open MeasureTheory

/-! ### 1. Operator Agreement and Soliton Domain Normalization -/

/-- `nlseOperator` and `nlseHamiltonian` are definitionally equal. -/
theorem nlseOperator_eq_nlseHamiltonian :
    nlseOperator = nlseHamiltonian :=
  rfl

/-- Pointwise agreement between `nlseOperator` and `nlseHamiltonian`. -/
theorem nlseOperator_apply_eq_nlseHamiltonian (g : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    nlseOperator g φ x = nlseHamiltonian g φ x :=
  rfl

/-- Periodic `L²` norm squared of `solitonProfile` on `[-L / 2, L / 2]`. -/
theorem l2NormSq_solitonProfile (L : ℝ) :
    l2NormSq L solitonProfile = 2 * Real.tanh (L / 2) := by
  rw [l2NormSq_apply, intervalIntegral_norm_solitonProfile_sq]

/-- Periodic `L²` norm squared of `scaledSolitonProfile A` on `[-L / 2, L / 2]`. -/
theorem l2NormSq_scaledSolitonProfile (A L : ℝ) :
    l2NormSq L (scaledSolitonProfile A) = 2 * A ^ 2 * Real.tanh (L / 2) := by
  rw [l2NormSq_apply, intervalIntegral_norm_scaledSolitonProfile_sq]

/-- On `[-L / 2, L / 2]`, `solitonProfile` has squared `L²` norm `1` if and only if
`Real.tanh (L / 2) = 1 / 2`. -/
theorem l2NormSq_solitonProfile_eq_one_iff (L : ℝ) :
    l2NormSq L solitonProfile = 1 ↔ Real.tanh (L / 2) = 1 / 2 := by
  rw [l2NormSq_solitonProfile]
  constructor <;> intro h <;> linarith

/-- For any domain length `L ≥ 2`, `l2NormSq L solitonProfile` is strictly greater than `1`. -/
theorem one_lt_l2NormSq_solitonProfile_of_two_le {L : ℝ} (hL : 2 ≤ L) :
    1 < l2NormSq L solitonProfile := by
  rw [l2NormSq_solitonProfile]
  have h1 : (1 : ℝ) ≤ L / 2 := by linarith
  have htanh_le : Real.tanh 1 ≤ Real.tanh (L / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      Real.sinh_eq, Real.cosh_eq]
    have hexp_le : Real.exp (-L / 2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hexp_ge : Real.exp 1 ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr h1
    have hp1 : 0 < Real.exp 1 + Real.exp (-1) :=
      add_pos (Real.exp_pos 1) (Real.exp_pos (-1))
    have hp2 : 0 < Real.exp (L / 2) + Real.exp (-L / 2) :=
      add_pos (Real.exp_pos (L / 2)) (Real.exp_pos (-L / 2))
    have hneg_half : -(L / 2) = -L / 2 := by ring
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), hneg_half,
      div_le_div_iff₀ hp1 hp2]
    have hprod1 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hprod2 : Real.exp (L / 2) * Real.exp (-L / 2) = 1 := by
      have hzero : L / 2 + -L / 2 = 0 := by ring
      rw [← Real.exp_add, hzero, Real.exp_zero]
    have hpos1 : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hpos2 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_inv_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr hexp_pos
  have hden_pos : 0 < Real.exp 1 + (Real.exp 1)⁻¹ := add_pos hexp_pos hexp_inv_pos
  have htanh1 : (1 / 2 : ℝ) < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hdiff :
        ((Real.exp 1 - (Real.exp 1)⁻¹) / 2) / ((Real.exp 1 + (Real.exp 1)⁻¹) / 2) - 1 / 2 =
          (Real.exp 1 ^ 2 - 3) / (2 * Real.exp 1 * (Real.exp 1 + (Real.exp 1)⁻¹)) := by
      field_simp
      ring
    have hnum_pos : 0 < Real.exp 1 ^ 2 - 3 := by nlinarith
    have hden2_pos : 0 < 2 * Real.exp 1 * (Real.exp 1 + (Real.exp 1)⁻¹) := by positivity
    have hpos : 0 <
        ((Real.exp 1 - (Real.exp 1)⁻¹) / 2) / ((Real.exp 1 + (Real.exp 1)⁻¹) / 2) - 1 / 2 := by
      rw [hdiff]
      exact div_pos hnum_pos hden2_pos
    linarith
  linarith

/-- Rescaling `solitonProfile` by `(2 * Real.tanh (L / 2))⁻¹/²` yields unit `L²` norm on
`[-L / 2, L / 2]` for any `L > 0`. -/
theorem l2NormSq_normalizedSolitonProfile {L : ℝ} (hL : 0 < L) :
    l2NormSq L (scaledSolitonProfile (1 / Real.sqrt (2 * Real.tanh (L / 2)))) = 1 := by
  rw [l2NormSq_scaledSolitonProfile]
  have hpos : 0 < 2 * Real.tanh (L / 2) := by
    have h := intervalIntegral_norm_solitonProfile_sq_pos hL
    rwa [intervalIntegral_norm_solitonProfile_sq] at h
  have htanh_ne : Real.tanh (L / 2) ≠ 0 := by linarith
  rw [one_div, inv_pow, Real.sq_sqrt hpos.le]
  field_simp [htanh_ne]

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses -/

private theorem hasDerivAt_inv_sqrt {f : ℝ → ℝ} {f' τ : ℝ} (hf : HasDerivAt f f' τ)
    (hpos : 0 < f τ) :
    HasDerivAt (fun s : ℝ ↦ 1 / Real.sqrt (f s))
      (-(f' / (2 * f τ)) * (1 / Real.sqrt (f τ))) τ := by
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (f s)) (f' / (2 * Real.sqrt (f τ))) τ :=
    hf.sqrt hpos.ne'
  have hinv := hsqrt.inv (Real.sqrt_pos.mpr hpos).ne'
  simp only [one_div]
  refine hinv.congr_deriv ?_
  have hs_ne : Real.sqrt (f τ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs_ne]
  rw [Real.sq_sqrt hpos.le]

private theorem continuous_exp_I_mul_ofReal :
    Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ))) :=
  ContDiff.continuous (n := 0) ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)

private theorem intervalIntegral_re_eq {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, (f x).re) = (∫ x in a..b, f x).re := by
  simpa only [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm hf

private theorem deriv_exp_I_mul_ofReal (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := by
  have hy : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ)) Complex.I x := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul
      Complex.I
  simpa [mul_comm] using hy.cexp

private theorem iteratedDeriv_two_exp_I_mul_ofReal (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ))) x =
      -Complex.exp (Complex.I * (x : ℂ)) := by
  have hd1 : deriv (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ))) =
      fun y : ℝ ↦ Complex.I * Complex.exp (Complex.I * (y : ℂ)) := by
    ext y
    exact (deriv_exp_I_mul_ofReal y).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have hd2 := ((deriv_exp_I_mul_ofReal x).const_mul Complex.I).deriv
  rw [hd2, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- Joint intended-domain non-vacuity witness for proportional real chemical-potential feedback
(`IsRealFeedbackITE` and `normError_sq_decay_of_proportionalRealFeedback`) with defocusing cubic
coupling `g = 1`: on `[-π, π]`, the non-stationary, spatially varying wavefunction
`ψ(τ, x) = (2 + exp(-τ))⁻¹/² exp(i x)` solves `IsRealFeedbackITE (2 * π) 1 (fun _ ↦ 1) ψ`,
matches the proportional real feedback law with target `M₀ = π` and gain `κ = 1 / (2 * π)`, and
exhibits strict decay of `(‖ψ(τ)‖² - π)²`. -/
theorem proportionalRealFeedback_nonstationary_witness :
    let L : ℝ := 2 * Real.pi
    let M₀ : ℝ := Real.pi
    let κ : ℝ := 1 / (2 * Real.pi)
    let μ : ℝ → ℝ := fun _ ↦ 1
    let ψ : ℝ → ℝ → ℂ := fun τ x ↦
      ((1 / Real.sqrt (2 + Real.exp (-τ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ))
    ContDiff ℝ 2 (Function.uncurry ψ) ∧
      IsRealFeedbackITE L 1 μ ψ ∧
      (∀ τ : ℝ, 0 ≤ τ → 2 * Real.pi / 3 ≤ l2NormSq L (ψ τ)) ∧
      (∀ τ : ℝ, μ τ = (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (ψ τ x) * nlseHamiltonian 1 (ψ τ) x).re / l2NormSq L (ψ τ) -
        κ * (l2NormSq L (ψ τ) - M₀)) ∧
      (l2NormSq L (ψ 1) - M₀) ^ 2 < (l2NormSq L (ψ 0) - M₀) ^ 2 := by
  intro L M₀ κ μ ψ
  set f : ℝ → ℝ := fun τ ↦ 2 + Real.exp (-τ)
  set r : ℝ → ℝ := fun τ ↦ 1 / Real.sqrt (f τ)
  have hf_pos : ∀ τ : ℝ, 0 < f τ := fun τ ↦ by
    dsimp only [f]
    linarith [Real.exp_pos (-τ)]
  have hf_smooth : ContDiff ℝ ⊤ f :=
    contDiff_const.add (contDiff_id.neg.exp)
  have hr_smooth : ContDiff ℝ ⊤ r := by
    have hsqrt : ContDiff ℝ ⊤ (fun τ : ℝ ↦ Real.sqrt (f τ)) :=
      hf_smooth.sqrt fun τ ↦ (hf_pos τ).ne'
    have hdiv : ContDiff ℝ ⊤ (fun τ : ℝ ↦ (1 : ℝ) / Real.sqrt (f τ)) :=
      contDiff_const.div hsqrt fun τ ↦ (Real.sqrt_pos.mpr (hf_pos τ)).ne'
    exact hdiv
  have hr_deriv : ∀ τ : ℝ, HasDerivAt r ((1 / 2 - (f τ)⁻¹) * r τ) τ := by
    intro τ
    have hf' : HasDerivAt f (-Real.exp (-τ)) τ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-τ) * (-1)) τ :=
        (hasDerivAt_id τ).neg.exp
      simpa [f] using h1.const_add 2
    refine (hasDerivAt_inv_sqrt hf' (hf_pos τ)).congr_deriv ?_
    change -((-Real.exp (-τ)) / (2 * (2 + Real.exp (-τ)))) * (1 / Real.sqrt (2 + Real.exp (-τ))) =
      (1 / 2 - (2 + Real.exp (-τ))⁻¹) * (1 / Real.sqrt (2 + Real.exp (-τ)))
    have hne : (2 + Real.exp (-τ)) ≠ 0 := (hf_pos τ).ne'
    field_simp [hne]
    ring
  have hsmooth : ContDiff ℝ 2 (Function.uncurry ψ) := by
    have hrC : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ((r p.1 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((hr_smooth.of_le le_top).comp contDiff_fst)
    have hxC : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (p.2 : ℂ))) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp
    exact hrC.mul hxC
  have hH : ∀ τ x : ℝ, nlseHamiltonian 1 (ψ τ) x =
      (((1 / 2 + (f τ)⁻¹ : ℝ) : ℂ)) * ψ τ x := by
    intro τ x
    have hid2 : iteratedDeriv 2 (ψ τ) x = -ψ τ x := by
      have hfun : ψ τ = ((r τ : ℝ) : ℂ) • (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ))) := by
        ext y
        simp [ψ, r, f, smul_eq_mul]
      rw [hfun, iteratedDeriv_const_smul_field, iteratedDeriv_two_exp_I_mul_ofReal]
      simp [r, f, smul_eq_mul]
    have hnorm : ‖ψ τ x‖ ^ 2 = (f τ)⁻¹ := by
      have h1 : ‖ψ τ x‖ = r τ := by
        simp only [ψ, r, f, norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
          Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
      rw [h1]
      simp only [r, one_div, inv_pow, Real.sq_sqrt (hf_pos τ).le]
    rw [nlseHamiltonian_apply, hid2, hnorm]
    push_cast
    ring
  have hITE : IsRealFeedbackITE L 1 μ ψ := by
    intro τ
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have harg : Complex.I * ((x + L : ℝ) : ℂ) =
          Complex.I * (x : ℂ) + 2 * Real.pi * Complex.I := by
        simp only [L]
        push_cast
        ring
      dsimp only [ψ]
      rw [harg, Complex.exp_periodic]
    · exact contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    · intro x
      have hs : HasDerivAt (fun s : ℝ ↦ ψ s x)
          ((((1 / 2 - (f τ)⁻¹) * r τ : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ))) τ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (r s : ℂ))
            (((1 / 2 - (f τ)⁻¹) * r τ : ℝ) : ℂ) τ :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hr_deriv τ)
        simpa [ψ, r, f] using h1.mul_const (Complex.exp (Complex.I * (x : ℂ)))
      refine hs.congr_deriv ?_
      rw [hH τ x]
      simp only [ψ, r, f, μ]
      push_cast
      ring
  have hnorm : ∀ τ : ℝ, l2NormSq L (ψ τ) = 2 * Real.pi / (2 + Real.exp (-τ)) := by
    intro τ
    rw [l2NormSq_apply]
    have hpt : ∀ x : ℝ, ‖ψ τ x‖ ^ 2 = (2 + Real.exp (-τ))⁻¹ := fun x ↦ by
      have h1 : ‖ψ τ x‖ = r τ := by
        simp only [ψ, r, f, norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
          Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
      rw [h1]
      simp only [r, f, one_div, inv_pow, Real.sq_sqrt (hf_pos τ).le]
    simp_rw [hpt, intervalIntegral.integral_const, smul_eq_mul, L, div_eq_mul_inv]
    ring
  have hlower : ∀ τ : ℝ, 0 ≤ τ → 2 * Real.pi / 3 ≤ l2NormSq L (ψ τ) := by
    intro τ hτ
    rw [hnorm τ]
    have hexp_le : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hden_le : 2 + Real.exp (-τ) ≤ 3 := by linarith
    have hden_pos : 0 < 2 + Real.exp (-τ) := hf_pos τ
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hfb : ∀ τ : ℝ, μ τ = (∫ x in (-L / 2)..(L / 2),
      starRingEnd ℂ (ψ τ x) * nlseHamiltonian 1 (ψ τ) x).re / l2NormSq L (ψ τ) -
      κ * (l2NormSq L (ψ τ) - M₀) := by
    intro τ
    have hint : (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (ψ τ x) * nlseHamiltonian 1 (ψ τ) x) =
        (((1 / 2 + (f τ)⁻¹) * l2NormSq L (ψ τ) : ℝ) : ℂ) := by
      have hpt : (fun x : ℝ ↦ starRingEnd ℂ (ψ τ x) * nlseHamiltonian 1 (ψ τ) x) =
          fun x : ℝ ↦ (((1 / 2 + (f τ)⁻¹ : ℝ) : ℂ)) * ((‖ψ τ x‖ ^ 2 : ℝ) : ℂ) := by
        ext x
        rw [hH τ x, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        ← l2NormSq_apply]
      push_cast
      ring
    rw [hint, Complex.ofReal_re]
    have hN_ne : l2NormSq L (ψ τ) ≠ 0 := by
      rw [hnorm τ]
      exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (hf_pos τ).ne'
    rw [mul_div_cancel_right₀ _ hN_ne, hnorm τ]
    have hpi_ne : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    simp only [μ, κ, M₀, f]
    field_simp [hpi_ne, (hf_pos τ).ne']
    ring
  refine ⟨hsmooth, hITE, hlower, hfb, ?_⟩
  rw [hnorm 1, hnorm 0, neg_zero, Real.exp_zero]
  have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1 : (2 * Real.pi / (2 + Real.exp (-1)) - M₀) ^ 2 =
      Real.pi ^ 2 * (Real.exp (-1) / (2 + Real.exp (-1))) ^ 2 := by
    simp only [M₀]
    field_simp [(hf_pos 1).ne']
    ring
  have h0 : (2 * Real.pi / (2 + 1) - M₀) ^ 2 = Real.pi ^ 2 * (1 / 3 : ℝ) ^ 2 := by
    simp only [M₀]
    ring
  rw [h1, h0]
  have hfrac_lt : Real.exp (-1 : ℝ) / (2 + Real.exp (-1)) < 1 / 3 := by
    rw [div_lt_div_iff₀ (hf_pos 1) (by norm_num)]
    linarith
  have hfrac_nonneg : 0 ≤ Real.exp (-1 : ℝ) / (2 + Real.exp (-1)) :=
    div_nonneg hexp_pos.le (hf_pos 1).le
  have hsq_lt : (Real.exp (-1 : ℝ) / (2 + Real.exp (-1))) ^ 2 < (1 / 3 : ℝ) ^ 2 :=
    sq_lt_sq' (by linarith) hfrac_lt
  exact mul_lt_mul_of_pos_left hsq_lt (sq_pos_of_pos Real.pi_pos)

/-- Joint intended-domain non-vacuity witness for Lagrange-multiplier energy dissipation
(`deriv_nlseEnergy_nonpos_of_lagrangeMultiplier`): on `[-π, π]`, the two-mode normalized linear
superposition `ψ(τ, x) = (1 + exp(-τ))⁻¹/² (1 + exp(-τ / 2) exp(i x))` solves
`IsRealFeedbackITE (2 * π) 0 μ ψ` with exact Lagrange multiplier `μ(τ)`, preserves
`l2NormSq (2 * π) (ψ τ) = 2 * π`, and exhibits strict energy decay
`nlseEnergy (2 * π) 0 (ψ 1) < nlseEnergy (2 * π) 0 (ψ 0)`. -/
theorem lagrangeMultiplier_energy_decay_witness :
    let L : ℝ := 2 * Real.pi
    let μ : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * Real.exp (-τ) / (1 + Real.exp (-τ))
    let ψ : ℝ → ℝ → ℂ := fun τ x ↦
      ((1 / Real.sqrt (1 + Real.exp (-τ)) : ℝ) : ℂ) *
        (1 + ((Real.exp (-τ / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ)))
    ContDiff ℝ 2 (Function.uncurry ψ) ∧
      IsRealFeedbackITE L 0 μ ψ ∧
      (∀ τ : ℝ, l2NormSq L (ψ τ) = 2 * Real.pi) ∧
      (∀ τ : ℝ, μ τ = (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (ψ τ x) * nlseHamiltonian 0 (ψ τ) x).re / l2NormSq L (ψ τ)) ∧
      nlseEnergy L 0 (ψ 1) < nlseEnergy L 0 (ψ 0) := by
  intro L μ ψ
  set g : ℝ → ℝ := fun τ ↦ 1 + Real.exp (-τ)
  set r : ℝ → ℝ := fun τ ↦ 1 / Real.sqrt (g τ)
  set e : ℝ → ℝ := fun τ ↦ Real.exp (-τ / 2)
  have hg_pos : ∀ τ : ℝ, 0 < g τ := fun τ ↦ by
    dsimp only [g]
    linarith [Real.exp_pos (-τ)]
  have hg_smooth : ContDiff ℝ ⊤ g :=
    contDiff_const.add (contDiff_id.neg.exp)
  have hr_smooth : ContDiff ℝ ⊤ r := by
    have hsqrt : ContDiff ℝ ⊤ (fun τ : ℝ ↦ Real.sqrt (g τ)) :=
      hg_smooth.sqrt fun τ ↦ (hg_pos τ).ne'
    have hdiv : ContDiff ℝ ⊤ (fun τ : ℝ ↦ (1 : ℝ) / Real.sqrt (g τ)) :=
      contDiff_const.div hsqrt fun τ ↦ (Real.sqrt_pos.mpr (hg_pos τ)).ne'
    exact hdiv
  have he_smooth : ContDiff ℝ ⊤ e :=
    (contDiff_id.neg.div_const 2).exp
  have hr_deriv : ∀ τ : ℝ, HasDerivAt r (μ τ * r τ) τ := by
    intro τ
    have hg' : HasDerivAt g (-Real.exp (-τ)) τ := by
      simpa [g] using (hasDerivAt_id τ).neg.exp.const_add 1
    refine (hasDerivAt_inv_sqrt hg' (hg_pos τ)).congr_deriv ?_
    simp only [μ, r, g]
    have hne : (1 + Real.exp (-τ)) ≠ 0 := (hg_pos τ).ne'
    field_simp [hne]
  have he_deriv : ∀ τ : ℝ, HasDerivAt e (-(1 / 2 : ℝ) * e τ) τ := by
    intro τ
    have h1 : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2 : ℝ)) τ := by
      refine ((hasDerivAt_id τ).neg.div_const 2).congr_deriv ?_
      norm_num
    refine h1.exp.congr_deriv ?_
    simp only [e]
    ring
  have hsmooth : ContDiff ℝ 2 (Function.uncurry ψ) := by
    have hrC : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ((r p.1 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((hr_smooth.of_le le_top).comp contDiff_fst)
    have heC : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ((e p.1 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((he_smooth.of_le le_top).comp contDiff_fst)
    have hxC : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (p.2 : ℂ))) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp
    exact hrC.mul (contDiff_const.add (heC.mul hxC))
  have hderiv_x : ∀ τ x : ℝ, HasDerivAt (ψ τ)
      (((r τ * e τ : ℝ) : ℂ) * Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := by
    intro τ x
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + ((e τ : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ)))
        (((e τ : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * (x : ℂ)))) x :=
      ((deriv_exp_I_mul_ofReal x).const_mul ((e τ : ℝ) : ℂ)).const_add 1
    have h2 : HasDerivAt (ψ τ)
        (((r τ : ℝ) : ℂ) * (((e τ : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * (x : ℂ))))) x :=
      h1.const_mul ((r τ : ℝ) : ℂ)
    refine h2.congr_deriv ?_
    push_cast
    ring
  have hid2 : ∀ τ x : ℝ, iteratedDeriv 2 (ψ τ) x =
      -((r τ * e τ : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ)) := by
    intro τ x
    have hd1 : deriv (ψ τ) =
        fun y : ℝ ↦ ((r τ * e τ : ℝ) : ℂ) * Complex.I * Complex.exp (Complex.I * (y : ℂ)) := by
      ext y
      exact (hderiv_x τ y).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hd2 :=
      ((deriv_exp_I_mul_ofReal x).const_mul (((r τ * e τ : ℝ) : ℂ) * Complex.I)).deriv
    rw [hd2]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      ((r τ * e τ : ℝ) : ℂ) * Complex.I * (Complex.I * Complex.exp (Complex.I * (x : ℂ)))
        = ((r τ * e τ : ℝ) : ℂ) * (Complex.I * Complex.I) * Complex.exp (Complex.I * (x : ℂ)) := by
            ring
      _ = -((r τ * e τ : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ)) := by
            rw [hI2]
            ring
  have hH : ∀ τ x : ℝ, nlseHamiltonian 0 (ψ τ) x =
      (1 / 2 : ℂ) * ((r τ * e τ : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ)) := by
    intro τ x
    rw [nlseHamiltonian_apply, hid2 τ x]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    ring
  have hITE : IsRealFeedbackITE L 0 μ ψ := by
    intro τ
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have harg : Complex.I * ((x + L : ℝ) : ℂ) =
          Complex.I * (x : ℂ) + 2 * Real.pi * Complex.I := by
        simp only [L]
        push_cast
        ring
      dsimp only [ψ]
      rw [harg, Complex.exp_periodic]
    · exact contDiff_const.mul
        (contDiff_const.add (contDiff_const.mul
          (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp))
    · intro x
      set u : ℂ := Complex.exp (Complex.I * (x : ℂ))
      have hrC : HasDerivAt (fun s : ℝ ↦ (r s : ℂ)) ((μ τ * r τ : ℝ) : ℂ) τ :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hr_deriv τ)
      have heC : HasDerivAt (fun s : ℝ ↦ 1 + ((e s : ℝ) : ℂ) * u)
          (((-(1 / 2 : ℝ) * e τ : ℝ) : ℂ) * u) τ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (e s : ℂ)) ((-(1 / 2 : ℝ) * e τ : ℝ) : ℂ) τ :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (he_deriv τ)
        exact (h1.mul_const u).const_add 1
      have hprod := hrC.mul heC
      refine hprod.congr_deriv ?_
      rw [hH τ x]
      simp only [ψ, r, e, g, u]
      push_cast
      ring
  have hexp_int : (∫ x in (-L / 2)..(L / 2), Complex.exp (Complex.I * (x : ℂ))) = 0 := by
    have hderiv : ∀ x ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun y : ℝ ↦ -Complex.I * Complex.exp (Complex.I * (y : ℂ)))
          (Complex.exp (Complex.I * (x : ℂ))) x := by
      intro x _
      have h1 := (deriv_exp_I_mul_ofReal x).const_mul (-Complex.I)
      refine h1.congr_deriv ?_
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        -Complex.I * (Complex.I * Complex.exp (Complex.I * (x : ℂ)))
          = -(Complex.I * Complex.I) * Complex.exp (Complex.I * (x : ℂ)) := by ring
        _ = Complex.exp (Complex.I * (x : ℂ)) := by rw [hI2]; ring
    have hint_eq : (∫ x in (-L / 2)..(L / 2), Complex.exp (Complex.I * (x : ℂ))) =
        (-Complex.I * Complex.exp (Complex.I * ((L / 2 : ℝ) : ℂ))) -
          (-Complex.I * Complex.exp (Complex.I * ((-L / 2 : ℝ) : ℂ))) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuous_exp_I_mul_ofReal.intervalIntegrable _ _)
    have htop : Complex.I * ((L / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
      simp only [L]
      push_cast
      ring
    have hbot : Complex.I * ((-L / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) := by
      simp only [L]
      push_cast
      ring
    rw [hint_eq, htop, hbot, Complex.exp_pi_mul_I, Complex.exp_neg, Complex.exp_pi_mul_I,
      inv_neg, inv_one]
    ring
  have hexp_conj_int :
      (∫ x in (-L / 2)..(L / 2), starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ)))) = 0 := by
    have hconj : (fun x : ℝ ↦ starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ)))) =
        fun x : ℝ ↦ (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ))) (-x) := by
      ext x
      rw [← Complex.exp_conj]
      congr 1
      simp
    rw [hconj,
      intervalIntegral.integral_comp_neg (f := fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)))]
    have ha : -(L / 2) = -L / 2 := by ring
    have hb : -(-L / 2) = L / 2 := by ring
    rw [ha, hb, hexp_int]
  have hnorm : ∀ τ : ℝ, l2NormSq L (ψ τ) = 2 * Real.pi := by
    intro τ
    rw [l2NormSq_apply]
    have hpt : ∀ x : ℝ, ‖ψ τ x‖ ^ 2 =
        r τ ^ 2 * (1 + e τ ^ 2) +
          r τ ^ 2 * e τ * (Complex.exp (Complex.I * (x : ℂ)) +
            starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ)))).re := by
      intro x
      set u : ℂ := Complex.exp (Complex.I * (x : ℂ))
      have hu_sq : starRingEnd ℂ u * u = 1 := by
        rw [Complex.conj_mul', Complex.norm_exp_I_mul_ofReal]
        norm_num
      have hsqC : ((‖ψ τ x‖ ^ 2 : ℝ) : ℂ) =
          ((r τ ^ 2 * (1 + e τ ^ 2) : ℝ) : ℂ) +
            ((r τ ^ 2 * e τ : ℝ) : ℂ) * (u + starRingEnd ℂ u) := by
        rw [Complex.ofReal_pow, ← Complex.conj_mul']
        have hψx : ψ τ x = ((r τ : ℝ) : ℂ) * (1 + ((e τ : ℝ) : ℂ) * u) := rfl
        rw [hψx]
        simp only [map_mul, map_add, map_one, Complex.conj_ofReal]
        push_cast
        linear_combination (((r τ : ℝ) : ℂ) ^ 2 * ((e τ : ℝ) : ℂ) ^ 2) * hu_sq
      have hre := congrArg Complex.re hsqC
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
        sub_zero] at hre
      exact hre
    have hint_re : (∫ x in (-L / 2)..(L / 2),
        (Complex.exp (Complex.I * (x : ℂ)) +
          starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ)))).re) = 0 := by
      have hi1 : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
          volume (-L / 2) (L / 2) :=
        continuous_exp_I_mul_ofReal.intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun x : ℝ ↦ starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ))))
          volume (-L / 2) (L / 2) :=
        (Complex.conjCLE.continuous.comp continuous_exp_I_mul_ofReal).intervalIntegrable _ _
      rw [intervalIntegral_re_eq (hi1.add hi2), intervalIntegral.integral_add hi1 hi2,
        hexp_int, hexp_conj_int, add_zero, Complex.zero_re]
    have hfn : (fun x : ℝ ↦ ‖ψ τ x‖ ^ 2) = fun x : ℝ ↦
        r τ ^ 2 * (1 + e τ ^ 2) + r τ ^ 2 * e τ *
          (Complex.exp (Complex.I * (x : ℂ)) +
            starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ)))).re :=
      funext hpt
    have hiA : IntervalIntegrable (fun _ : ℝ ↦ r τ ^ 2 * (1 + e τ ^ 2))
        volume (-L / 2) (L / 2) := intervalIntegrable_const
    have hiB : IntervalIntegrable (fun x : ℝ ↦ r τ ^ 2 * e τ *
        (Complex.exp (Complex.I * (x : ℂ)) +
          starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ)))).re)
        volume (-L / 2) (L / 2) :=
      (continuous_const.mul (Complex.reCLM.continuous.comp
        (continuous_exp_I_mul_ofReal.add
          (Complex.conjCLE.continuous.comp continuous_exp_I_mul_ofReal)))).intervalIntegrable _ _
    rw [hfn, intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, hint_re, mul_zero, add_zero, smul_eq_mul]
    have he2 : e τ ^ 2 = Real.exp (-τ) := by
      simp only [e, sq, ← Real.exp_add]
      congr 1
      ring
    have hr2 : r τ ^ 2 = (1 + Real.exp (-τ))⁻¹ := by
      simp only [r, g, one_div, inv_pow, Real.sq_sqrt (hg_pos τ).le]
    rw [he2, hr2]
    have hL_eq : L / 2 - -L / 2 = 2 * Real.pi := by simp only [L]; ring
    rw [hL_eq, inv_mul_cancel₀ (hg_pos τ).ne', mul_one]
  have hfb : ∀ τ : ℝ, μ τ = (∫ x in (-L / 2)..(L / 2),
      starRingEnd ℂ (ψ τ x) * nlseHamiltonian 0 (ψ τ) x).re / l2NormSq L (ψ τ) := by
    intro τ
    have hpt : ∀ x : ℝ, starRingEnd ℂ (ψ τ x) * nlseHamiltonian 0 (ψ τ) x =
        (((1 / 2 : ℝ) * r τ ^ 2 * e τ ^ 2 : ℝ) : ℂ) +
          (((1 / 2 : ℝ) * r τ ^ 2 * e τ : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ)) := by
      intro x
      set u : ℂ := Complex.exp (Complex.I * (x : ℂ))
      have hu_sq : starRingEnd ℂ u * u = 1 := by
        rw [Complex.conj_mul', Complex.norm_exp_I_mul_ofReal]
        norm_num
      rw [hH τ x]
      have hψx : ψ τ x = ((r τ : ℝ) : ℂ) * (1 + ((e τ : ℝ) : ℂ) * u) := rfl
      have hHu : (1 / 2 : ℂ) * ((r τ * e τ : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ)) =
          (1 / 2 : ℂ) * ((r τ * e τ : ℝ) : ℂ) * u := rfl
      rw [hψx, hHu]
      simp only [map_mul, map_add, map_one, Complex.conj_ofReal]
      push_cast
      linear_combination ((1 / 2 : ℂ) * ((r τ : ℝ) : ℂ) ^ 2 * ((e τ : ℝ) : ℂ) ^ 2) * hu_sq
    have hfn : (fun x : ℝ ↦ starRingEnd ℂ (ψ τ x) * nlseHamiltonian 0 (ψ τ) x) =
        fun x : ℝ ↦ (((1 / 2 : ℝ) * r τ ^ 2 * e τ ^ 2 : ℝ) : ℂ) +
          (((1 / 2 : ℝ) * r τ ^ 2 * e τ : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ)) :=
      funext hpt
    have hiA : IntervalIntegrable
        (fun _ : ℝ ↦ (((1 / 2 : ℝ) * r τ ^ 2 * e τ ^ 2 : ℝ) : ℂ))
        volume (-L / 2) (L / 2) := intervalIntegrable_const
    have hiB : IntervalIntegrable
        (fun x : ℝ ↦ (((1 / 2 : ℝ) * r τ ^ 2 * e τ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x : ℂ)))
        volume (-L / 2) (L / 2) :=
      (continuous_const.mul continuous_exp_I_mul_ofReal).intervalIntegrable _ _
    have hint : (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (ψ τ x) * nlseHamiltonian 0 (ψ τ) x) =
        (((2 * Real.pi * ((1 / 2 : ℝ) * r τ ^ 2 * e τ ^ 2) : ℝ) : ℂ)) := by
      rw [hfn, intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, hexp_int, mul_zero, add_zero, Complex.real_smul]
      have hL_eq : L / 2 - -L / 2 = 2 * Real.pi := by simp only [L]; ring
      rw [hL_eq]
      push_cast
      ring
    rw [hint, Complex.ofReal_re, hnorm τ]
    have he2 : e τ ^ 2 = Real.exp (-τ) := by
      simp only [e, sq, ← Real.exp_add]
      congr 1
      ring
    have hr2 : r τ ^ 2 = (1 + Real.exp (-τ))⁻¹ := by
      simp only [r, g, one_div, inv_pow, Real.sq_sqrt (hg_pos τ).le]
    rw [he2, hr2]
    have hpi_ne : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    simp only [μ]
    field_simp [hpi_ne, (hg_pos τ).ne']
  have henergy : ∀ τ : ℝ, nlseEnergy L 0 (ψ τ) =
      Real.pi * Real.exp (-τ) / (1 + Real.exp (-τ)) := by
    intro τ
    rw [nlseEnergy_apply, zero_div, zero_mul, add_zero]
    have hpt : ∀ x : ℝ, ‖deriv (ψ τ) x‖ ^ 2 = r τ ^ 2 * e τ ^ 2 := fun x ↦ by
      rw [(hderiv_x τ x).deriv, mul_assoc, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_I, Complex.norm_exp_I_mul_ofReal, Real.norm_eq_abs, mul_one, mul_one,
        sq_abs]
      ring
    simp_rw [hpt, intervalIntegral.integral_const, smul_eq_mul]
    have hL_eq : L / 2 - -L / 2 = 2 * Real.pi := by simp only [L]; ring
    have he2 : e τ ^ 2 = Real.exp (-τ) := by
      simp only [e, sq, ← Real.exp_add]
      congr 1
      ring
    have hr2 : r τ ^ 2 = (1 + Real.exp (-τ))⁻¹ := by
      simp only [r, g, one_div, inv_pow, Real.sq_sqrt (hg_pos τ).le]
    rw [hL_eq, he2, hr2]
    ring
  refine ⟨hsmooth, hITE, hnorm, hfb, ?_⟩
  rw [henergy 1, henergy 0, neg_zero, Real.exp_zero]
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1 : Real.pi * Real.exp (-1 : ℝ) / (1 + Real.exp (-1)) =
      Real.pi * (Real.exp (-1) / (1 + Real.exp (-1))) := by ring
  have h0 : Real.pi * (1 : ℝ) / (1 + 1) = Real.pi * (1 / 2) := by ring
  rw [h1, h0]
  have hfrac : Real.exp (-1 : ℝ) / (1 + Real.exp (-1)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (hg_pos 1) (by norm_num)]
    linarith
  exact mul_lt_mul_of_pos_left hfrac Real.pi_pos

/-- Joint intended-domain non-vacuity witness on a non-constant 4-point periodic grid (`ZMod 4`)
with cubic nonlinearity `g = 1`: positivity of `discreteL2NormSq`, positivity of
`discreteNLSEEnergy`, and invariance of the post-step RK4 `L²` norm under `μ ↦ -μ` from a
non-constant real grid state. -/
theorem discreteRK4_fourPointGrid_witness (μ dt : ℝ) :
    let L : ℝ := 2 * Real.pi
    let ψ : ZMod 4 → ℂ := fun j ↦ ((1 + (j.val : ℝ) : ℝ) : ℂ)
    0 < discreteL2NormSq L 4 ψ ∧
      0 < discreteNLSEEnergy L 4 1 ψ ∧
      discreteL2NormSq L 4 (discreteRK4Step L 4 1 (-μ) dt ψ) =
        discreteL2NormSq L 4 (discreteRK4Step L 4 1 μ dt ψ) := by
  intro L ψ
  have hreal : ∀ j : ZMod 4, (ψ j).im = 0 := fun j ↦ by simp [ψ]
  have hnorm_pos : 0 < discreteL2NormSq L 4 ψ := by
    rw [discreteL2NormSq_apply]
    have hdx : 0 < gridSpacing L 4 := gridSpacing_pos (by positivity) (by norm_num)
    have h0 : 0 < ‖ψ 0‖ ^ 2 := by
      simp [ψ]
    have hsum : 0 < ∑ j : ZMod 4, ‖ψ j‖ ^ 2 :=
      Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨0, Finset.mem_univ _, h0⟩
    exact mul_pos hdx hsum
  have henergy_pos : 0 < discreteNLSEEnergy L 4 1 ψ := by
    rw [discreteNLSEEnergy_apply]
    have hdx : 0 < gridSpacing L 4 := gridSpacing_pos (by positivity) (by norm_num)
    have hterm1 : 0 ≤ (gridSpacing L 4 / 2) *
        ∑ j : ZMod 4, ‖(ψ (j + 1) - ψ j) / (gridSpacing L 4 : ℂ)‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h0 : 0 < ‖ψ 0‖ ^ 4 := by
      simp [ψ]
    have hsum2 : 0 < ∑ j : ZMod 4, ‖ψ j‖ ^ 4 :=
      Finset.sum_pos' (fun j _ ↦ pow_nonneg (norm_nonneg _) 4) ⟨0, Finset.mem_univ _, h0⟩
    have hterm2 : 0 < (1 * gridSpacing L 4 / 2) * ∑ j : ZMod 4, ‖ψ j‖ ^ 4 :=
      mul_pos (by positivity) hsum2
    linarith
  exact ⟨hnorm_pos, henergy_pos,
    discreteL2NormSq_discreteRK4Step_neg_mu_of_real L 4 1 μ dt ψ hreal⟩

/-! ### 3. Compiling Counterexamples for Source Discrepancies -/

/-- Counterexample to norm stabilization via imaginary phase feedback with nonzero cubic coupling
(`g = -2`): on `[-π / 2, π / 2]`, the smooth `π`-periodic wavefunction
`ψ(τ, x) = (1 + exp(4τ))⁻¹/² exp(i θ(τ) + 2 i x)` satisfies both `IsFeedbackITE Real.pi (-2) μ ψ`
and `IsProportionalPhaseFeedback Real.pi α μ ψ` for every feedback gain `α : ℝ`, yet
`l2NormSq Real.pi (ψ 1) < l2NormSq Real.pi (ψ 0)`. -/
theorem nonlinear_feedbackITE_norm_drift_example (α : ℝ) :
    let L : ℝ := Real.pi
    let θ : ℝ → ℝ := fun τ ↦ Real.pi * α * (1 / (1 + Real.exp (4 * τ)) - 1 / 2)
    let μ : ℝ → ℝ := fun τ ↦ -4 * Real.pi * α * Real.exp (4 * τ) / (1 + Real.exp (4 * τ)) ^ 2
    let ψ : ℝ → ℝ → ℂ := fun τ x ↦
      ((1 / Real.sqrt (1 + Real.exp (4 * τ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ τ + 2 * x : ℝ) : ℂ))
    IsFeedbackITE L (-2) μ ψ ∧
      IsProportionalPhaseFeedback L α μ ψ ∧
      l2NormSq L (ψ 1) < l2NormSq L (ψ 0) := by
  intro L θ μ ψ
  set f : ℝ → ℝ := fun τ ↦ 1 + Real.exp (4 * τ)
  set r : ℝ → ℝ := fun τ ↦ 1 / Real.sqrt (f τ)
  have hf_pos : ∀ τ : ℝ, 0 < f τ := fun τ ↦ by
    dsimp only [f]
    linarith [Real.exp_pos (4 * τ)]
  have hf_deriv : ∀ τ : ℝ, HasDerivAt f (4 * Real.exp (4 * τ)) τ := fun τ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (4 * s)) (Real.exp (4 * τ) * 4) τ := by
      simpa using ((hasDerivAt_id τ).const_mul 4).exp
    refine (h1.const_add 1).congr_deriv ?_
    ring
  have hr_deriv : ∀ τ : ℝ, HasDerivAt r ((-2 + 2 * (f τ)⁻¹) * r τ) τ := fun τ ↦ by
    refine (hasDerivAt_inv_sqrt (hf_deriv τ) (hf_pos τ)).congr_deriv ?_
    simp only [r, f]
    have hne : (1 + Real.exp (4 * τ)) ≠ 0 := (hf_pos τ).ne'
    field_simp [hne]
    ring
  have hθ_deriv : ∀ τ : ℝ, HasDerivAt θ (μ τ) τ := fun τ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (f s)⁻¹ - (1 / 2 : ℝ))
        (-(4 * Real.exp (4 * τ)) / f τ ^ 2) τ := by
      have hinv := ((hf_deriv τ).inv (hf_pos τ).ne').sub_const (1 / 2 : ℝ)
      refine hinv.congr_deriv ?_
      ring
    have h1' : HasDerivAt (fun s : ℝ ↦ 1 / f s - 1 / 2)
        (-(4 * Real.exp (4 * τ)) / f τ ^ 2) τ := by
      simpa only [one_div] using h1
    refine (h1'.const_mul (Real.pi * α)).congr_deriv ?_
    simp only [μ, f]
    ring
  have hderiv_x : ∀ τ x : ℝ, HasDerivAt (ψ τ) ((2 : ℂ) * Complex.I * ψ τ x) x := by
    intro τ x
    have hy : HasDerivAt (fun y : ℝ ↦ Complex.I * ((θ τ + 2 * y : ℝ) : ℂ))
        ((2 : ℂ) * Complex.I) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ θ τ + 2 * y) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).const_add (θ τ)
      have hC := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hlin).const_mul Complex.I
      refine hC.congr_deriv ?_
      simp [mul_comm]
    have hexp := hy.cexp.const_mul ((r τ : ℝ) : ℂ)
    refine hexp.congr_deriv ?_
    simp only [ψ, r, f]
    ring
  have hITE : IsFeedbackITE L (-2) μ ψ := by
    intro τ
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have harg : Complex.I * ((θ τ + 2 * (x + L) : ℝ) : ℂ) =
          Complex.I * ((θ τ + 2 * x : ℝ) : ℂ) + 2 * Real.pi * Complex.I := by
        simp only [L]
        push_cast
        ring
      dsimp only [ψ]
      rw [harg, Complex.exp_periodic]
    · have harg : ContDiff ℝ 2 (fun y : ℝ ↦ Complex.I * ((θ τ + 2 * y : ℝ) : ℂ)) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (contDiff_const.add (contDiff_const.mul contDiff_id)))
      exact contDiff_const.mul harg.cexp
    · intro x
      have hid2 : iteratedDeriv 2 (ψ τ) x = -(4 : ℂ) * ψ τ x := by
        have hd1 : deriv (ψ τ) = fun y : ℝ ↦ (2 : ℂ) * Complex.I * ψ τ y := by
          ext y
          exact (hderiv_x τ y).deriv
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
        have hd2 := ((hderiv_x τ x).const_mul ((2 : ℂ) * Complex.I)).deriv
        rw [hd2]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc
          (2 : ℂ) * Complex.I * ((2 : ℂ) * Complex.I * ψ τ x)
            = 4 * (Complex.I * Complex.I) * ψ τ x := by ring
          _ = -(4 : ℂ) * ψ τ x := by rw [hI2]; ring
      have hnorm_pt : ‖ψ τ x‖ ^ 2 = (f τ)⁻¹ := by
        have h1 : ‖ψ τ x‖ = r τ := by
          simp only [ψ, r, f, norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
            Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
        rw [h1]
        simp only [r, one_div, inv_pow, Real.sq_sqrt (hf_pos τ).le]
      have hs1 : HasDerivAt (fun s : ℝ ↦ (r s : ℂ))
          (((-2 + 2 * (f τ)⁻¹) * r τ : ℝ) : ℂ) τ :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hr_deriv τ)
      have hs2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((θ s + 2 * x : ℝ) : ℂ)))
          (Complex.exp (Complex.I * ((θ τ + 2 * x : ℝ) : ℂ)) * (Complex.I * (μ τ : ℂ))) τ := by
        have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * ((θ s + 2 * x : ℝ) : ℂ))
            (Complex.I * (μ τ : ℂ)) τ := by
          have hlin : HasDerivAt (fun s : ℝ ↦ θ s + 2 * x) (μ τ) τ :=
            (hθ_deriv τ).add_const (2 * x)
          simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hlin).const_mul Complex.I
        exact harg.cexp
      have hprod := hs1.mul hs2
      refine hprod.congr_deriv ?_
      rw [nlseHamiltonian_apply, hid2, hnorm_pt]
      set u : ℂ := Complex.exp (Complex.I * ((θ τ + 2 * x : ℝ) : ℂ))
      have hψu : ψ τ x = ((r τ : ℝ) : ℂ) * u := rfl
      rw [hψu]
      push_cast
      ring
  have hnorm : ∀ τ : ℝ, l2NormSq L (ψ τ) = Real.pi / (1 + Real.exp (4 * τ)) := fun τ ↦ by
    rw [l2NormSq_apply]
    have hpt : ∀ x : ℝ, ‖ψ τ x‖ ^ 2 = (1 + Real.exp (4 * τ))⁻¹ := fun x ↦ by
      have h1 : ‖ψ τ x‖ = r τ := by
        simp only [ψ, r, f, norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
          Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
      rw [h1]
      simp only [r, f, one_div, inv_pow, Real.sq_sqrt (hf_pos τ).le]
    simp_rw [hpt, intervalIntegral.integral_const, smul_eq_mul, L, div_eq_mul_inv]
    ring
  have hfb : IsProportionalPhaseFeedback L α μ ψ := by
    rw [isProportionalPhaseFeedback_iff]
    intro τ
    have hd : HasDerivAt (fun s : ℝ ↦ l2NormSq L (ψ s))
        (-4 * Real.pi * Real.exp (4 * τ) / (1 + Real.exp (4 * τ)) ^ 2) τ := by
      simp_rw [hnorm]
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * (1 + Real.exp (4 * s))⁻¹)
          (Real.pi * (-(4 * Real.exp (4 * τ)) / (1 + Real.exp (4 * τ)) ^ 2)) τ :=
        ((hf_deriv τ).inv (hf_pos τ).ne').const_mul Real.pi
      refine h1.congr_deriv ?_
      ring
    rw [hd.deriv]
    ring
  refine ⟨hITE, hfb, ?_⟩
  rw [hnorm 1, hnorm 0, mul_zero, Real.exp_zero, mul_one]
  have hexp_gt : (1 : ℝ) < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
  exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)

/-- Counterexample to the focusing-sign claim under `nlseHamiltonian`: for `g = 1 > 0`,
`nlseHamiltonian 1 solitonProfile 0 = 3 / 2 ≠ -(1 / 2) * solitonProfile 0`, and for every `g > 0`,
`solitonProfile` is not an eigenstate of `nlseHamiltonian g` for any eigenvalue `E : ℂ`. -/
theorem solitonProfile_defocusing_counterexample :
    nlseHamiltonian 1 solitonProfile 0 = (3 / 2 : ℂ) ∧
      nlseHamiltonian 1 solitonProfile 0 ≠ -(1 / 2 : ℂ) * solitonProfile 0 ∧
      ∀ g : ℝ, 0 < g →
        ¬ ∃ E : ℂ, ∀ x : ℝ, nlseHamiltonian g solitonProfile x = E * solitonProfile x := by
  have h0 : nlseHamiltonian 1 solitonProfile 0 = (3 / 2 : ℂ) := by
    rw [← nlseOperator_apply_eq_nlseHamiltonian, nlseOperator_solitonProfile 1 0,
      solitonProfile_apply, Real.cosh_zero]
    norm_num
  have hne : nlseHamiltonian 1 solitonProfile 0 ≠ -(1 / 2 : ℂ) * solitonProfile 0 := by
    rw [h0, solitonProfile_apply, Real.cosh_zero]
    norm_num
  refine ⟨h0, hne, fun g hg ↦ ?_⟩
  simpa only [← nlseOperator_apply_eq_nlseHamiltonian] using
    not_isEigenstate_nlseOperator_solitonProfile_of_pos hg

/-- Counterexample to unit `L²` normalization of `solitonProfile`: on `ℝ` the squared `L²` norm
equals `2 ≠ 1`, and on `[-L / 2, L / 2]` for `L = 2 * π` and `L = 10` it is not equal to `1`. -/
theorem solitonProfile_norm_not_one_counterexample :
    (∫ x : ℝ, ‖solitonProfile x‖ ^ 2) ≠ 1 ∧
      l2NormSq (2 * Real.pi) solitonProfile ≠ 1 ∧
      l2NormSq 10 solitonProfile ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_norm_solitonProfile_sq]
    norm_num
  · have hpi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    exact (one_lt_l2NormSq_solitonProfile_of_two_le hpi).ne'
  · exact (one_lt_l2NormSq_solitonProfile_of_two_le (by norm_num)).ne'

private noncomputable def scalarFeedbackRHS (g μ : ℝ) (z : ℂ) : ℂ :=
  -((g : ℂ) * ((Complex.normSq z : ℝ) : ℂ) * z) + Complex.I * (μ : ℂ) * z

private noncomputable def scalarNonlinearRK4 (g μ dt : ℝ) (c : ℂ) : ℂ :=
  let k₁ := scalarFeedbackRHS g μ c
  let k₂ := scalarFeedbackRHS g μ (c + ((dt / 2 : ℝ) : ℂ) * k₁)
  let k₃ := scalarFeedbackRHS g μ (c + ((dt / 2 : ℝ) : ℂ) * k₂)
  let k₄ := scalarFeedbackRHS g μ (c + (dt : ℂ) * k₃)
  c + ((dt / 6 : ℝ) : ℂ) * (k₁ + 2 * k₂ + 2 * k₃ + k₄)

private theorem discreteFeedbackRHS_const (L : ℝ) (N : ℕ) (g μ : ℝ) (c : ℂ) :
    discreteFeedbackRHS L N g μ (fun _ ↦ c) = fun _ ↦ scalarFeedbackRHS g μ c := by
  ext j
  simp only [discreteFeedbackRHS_apply, discreteNLSEHamiltonian_apply, discreteLaplacian_apply,
    Complex.sq_norm, scalarFeedbackRHS]
  ring

private theorem discreteRK4Step_const (L : ℝ) (N : ℕ) (g μ dt : ℝ) (c : ℂ) (j : ZMod N) :
    discreteRK4Step L N g μ dt (fun _ ↦ c) j = scalarNonlinearRK4 g μ dt c := by
  rw [discreteRK4Step_eq_stages]
  have hsmul : ∀ (r : ℝ) (z : ℂ), (r : ℝ) • (fun _ : ZMod N ↦ z) = fun _ ↦ (r : ℂ) * z := by
    intro r z
    ext k
    simp [Complex.real_smul]
  have hadd : ∀ z₁ z₂ : ℂ,
      (fun _ : ZMod N ↦ z₁) + (fun _ : ZMod N ↦ z₂) = fun _ ↦ z₁ + z₂ := fun _ _ ↦ rfl
  simp only [discreteFeedbackRHS_const, hsmul, hadd]
  dsimp only [scalarNonlinearRK4]
  simp only [Complex.ofReal_ofNat]

private theorem discreteL2NormSq_const (L : ℝ) (N : ℕ) [NeZero N] (c : ℂ) :
    discreteL2NormSq L N (fun _ ↦ c) = L * ‖c‖ ^ 2 := by
  rw [discreteL2NormSq_apply, gridSpacing_apply, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hN]

/-- Counterexample to adaptive RK4 norm stabilization on a 4-point periodic grid (`N = 4`, `L = 1`,
`g = 1`, `dt = 1 / 10`, `α = 2 / 3`): starting from the uniform real grid state `ψ₀ ≡ 1` with
prior state `ψ_{-1} ≡ 2` (giving negative feedback `μ₀ = -20`), one adaptive RK4 step produces a
strictly smaller discrete `L²` norm than one baseline (`μ = 0`) RK4 step, which in turn is
strictly less than the initial norm `1`. -/
theorem discreteRK4_adaptive_norm_dissipation_counterexample :
    let L : ℝ := 1
    let N : ℕ := 4
    let g : ℝ := 1
    let α : ℝ := 2 / 3
    let dt : ℝ := 1 / 10
    let ψPrev : ZMod N → ℂ := fun _ ↦ (2 : ℂ)
    let ψCurr : ZMod N → ℂ := fun _ ↦ (1 : ℂ)
    let ψNext := (discreteAdaptiveStepPair L N g α dt (ψPrev, ψCurr)).2
    let ψBase := discreteRK4Step L N g 0 dt ψCurr
    discreteAdaptiveMu L N α dt ψPrev ψCurr = -20 ∧
      discreteL2NormSq L N ψNext < discreteL2NormSq L N ψBase ∧
      discreteL2NormSq L N ψBase < discreteL2NormSq L N ψCurr := by
  intro L N g α dt ψPrev ψCurr ψNext ψBase
  have hnorm_prev : discreteL2NormSq L N ψPrev = 4 := by
    rw [discreteL2NormSq_const]
    norm_num [L, ψPrev]
  have hnorm_curr : discreteL2NormSq L N ψCurr = 1 := by
    rw [discreteL2NormSq_const]
    norm_num [L, ψCurr]
  have hmu : discreteAdaptiveMu L N α dt ψPrev ψCurr = -20 := by
    rw [discreteAdaptiveMu_apply, hnorm_prev, hnorm_curr]
    norm_num [α, dt]
  have hnext_val : discreteL2NormSq L N ψNext = ‖scalarNonlinearRK4 1 (-20) (1 / 10) 1‖ ^ 2 := by
    have hstep : ψNext = discreteRK4Step L N g (-20) dt ψCurr := by
      simp only [ψNext, discreteAdaptiveStepPair_apply, hmu]
    have hfun : discreteRK4Step L N g (-20) dt ψCurr =
        fun _ ↦ scalarNonlinearRK4 g (-20) dt 1 := by
      ext j
      exact discreteRK4Step_const L N g (-20) dt 1 j
    rw [hstep, hfun, discreteL2NormSq_const]
    norm_num [L, g, dt]
  have hbase_val : discreteL2NormSq L N ψBase = ‖scalarNonlinearRK4 1 0 (1 / 10) 1‖ ^ 2 := by
    have hfun : ψBase = fun _ ↦ scalarNonlinearRK4 g 0 dt 1 := by
      ext j
      exact discreteRK4Step_const L N g 0 dt 1 j
    rw [hfun, discreteL2NormSq_const]
    norm_num [L, g, dt]
  have hlt1 : ‖scalarNonlinearRK4 1 (-20) (1 / 10) 1‖ ^ 2 <
      ‖scalarNonlinearRK4 1 0 (1 / 10) 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    dsimp [scalarNonlinearRK4, scalarFeedbackRHS]
    simp only [Complex.normSq_apply]
    norm_num
  have hlt2 : ‖scalarNonlinearRK4 1 0 (1 / 10) 1‖ ^ 2 < 1 := by
    rw [Complex.sq_norm]
    dsimp [scalarNonlinearRK4, scalarFeedbackRHS]
    simp only [Complex.normSq_apply]
    norm_num
  refine ⟨hmu, ?_, ?_⟩
  · rw [hnext_val, hbase_val]
    exact hlt1
  · rw [hbase_val, hnorm_curr]
    exact hlt2

end Papers.arxiv_2507_11700
