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

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Continuous Imaginary-Time Evolution and Norm Stabilization for the 1D NLSE

This module formalizes the continuous imaginary-time evolution (ITE) theory for the
one-dimensional nonlinear Schrödinger equation (NLSE) on a periodic interval `[-L / 2, L / 2]`
under standard Lean axioms.

## Main declarations

* `nlseHamiltonian`, `l2NormSq`, `l2NormSq_nonneg`, `nlseEnergy`: the 1D NLSE Hamiltonian
  operator, squared `L²` norm, nonnegativity, and energy functional on `[-L / 2, L / 2]`.
* `IsBaselineITE`, `IsFeedbackITE`, `IsProportionalPhaseFeedback`, `IsRealFeedbackITE`,
  `gaugeTransform`: baseline ITE, imaginary phase-feedback ITE, proportional phase feedback,
  repaired real chemical-potential feedback ITE, and `U(1)` gauge transformations.
* `hasDerivAt_l2NormSq`, `re_I_mul_ofReal_eq_zero`, `hasDerivAt_l2NormSq_of_isFeedbackITE`,
  `deriv_l2NormSq_of_isFeedbackITE`, `re_integral_conj_mul_nlseHamiltonian`,
  `deriv_l2NormSq_nonpos_of_isFeedbackITE`: continuous norm evolution showing that imaginary
  phase feedback `+ i μ(τ) ψ` drops out of `d/dτ ‖ψ‖²`, leaving the norm non-increasing for
  `0 ≤ g`.
* `norm_gaugeTransform`, `l2NormSq_gaugeTransform`,
  `isBaselineITE_gaugeTransform_of_isFeedbackITE`: `U(1)` gauge equivalence between `IsFeedbackITE`
  and `IsBaselineITE`.
* `hasDerivAt_l2NormSq_of_isRealFeedbackITE`, `l2NormSq_eq_const_of_isRealFeedbackITE`,
  `hasDerivAt_nlseEnergy_of_isRealFeedbackITE`, `deriv_nlseEnergy_nonpos_of_lagrangeMultiplier`,
  `normError_sq_decay_of_proportionalRealFeedback`: exact norm conservation, energy dissipation,
  and exponential norm-error decay under repaired real chemical-potential feedback `+ μ(τ) ψ`.
* `feedbackITE_norm_drift_example`, `realFeedbackITE_stationary_example`: concrete periodic
  solutions witnessing non-vacuity of the imaginary-phase and real-feedback ITE regimes.

## Source correspondence

* `main.tex`, Section 2 (Eqs. 1–3): 1D NLSE Hamiltonian, baseline
  ITE equation, `L²` norm, phase-feedback ITE equation, and `L`-periodic boundary conditions on
  `[-L / 2, L / 2]`.
* `main.tex`, Section 3 (Eqs. 4–10): continuous norm-evolution
  identity `d/dτ ‖ψ‖² = -2 Re ∫ ψ* H[ψ] dx`, vanishing of `Re(i μ(τ) ∫ |ψ|² dx)`, and
  proportional feedback `μ(τ) = α d/dτ ‖ψ‖²`.

## Formalization Notes

In `main.tex` (Section 2, Eq. 2 and Section 3, Eqs. 3–10), the
proposed feedback-modified flow `∂_τ ψ = -H[ψ] + i μ(τ) ψ` adds an imaginary phase term with real
`μ(τ)`. As Eq. 8 of the source itself derives, `Re(i μ(τ) ∫ |ψ|² dx) = 0`, so `d/dτ ‖ψ‖²` is
independent of `μ(τ)` and remains non-positive for `0 ≤ g`; moreover, a `U(1)` gauge rotation
`exp(-i θ(τ)) ψ` with `θ'(τ) = μ(τ)` maps any such solution to a solution of the baseline ITE
with identical pointwise modulus and `L²` norm (witnessed by `feedbackITE_norm_drift_example`).
Replacing `+ i μ(τ) ψ` by real chemical-potential feedback `+ μ(τ) ψ` (`IsRealFeedbackITE`) yields
`d/dτ ‖ψ‖² = -2 Re ∫ ψ* H[ψ] dx + 2 μ(τ) ‖ψ‖²` and energy derivative
`d/dτ E[ψ] = -2 ∫ ‖H[ψ] - μ(τ) ψ‖² dx - 2 μ(τ) Re ∫ ψ* H[ψ] dx + 2 μ(τ)² ‖ψ‖²`, giving exact norm
preservation and energy dissipation for the Lagrange multiplier choice and exponential decay of
`(‖ψ(τ)‖² - M₀)²` under proportional real feedback.
-/

@[expose] public section

namespace Papers.arxiv_2507_11700

noncomputable section

open MeasureTheory

/-! ### 1. 1D NLSE Operators & Functionals -/

/-- The one-dimensional nonlinear Schrödinger Hamiltonian `H[φ] = -(1/2) φ'' + g |φ|² φ`. -/
def nlseHamiltonian (g : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(1 / 2 : ℂ) * iteratedDeriv 2 φ x + (g : ℂ) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) * φ x

/-- Definitional unfolding of `nlseHamiltonian`. -/
theorem nlseHamiltonian_def (g : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    nlseHamiltonian g φ x =
      -(1 / 2 : ℂ) * iteratedDeriv 2 φ x + (g : ℂ) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) * φ x :=
  rfl

/-- Evaluation of `nlseHamiltonian` at a spatial point. -/
@[simp, grind =]
theorem nlseHamiltonian_apply (g : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    nlseHamiltonian g φ x =
      -(1 / 2 : ℂ) * iteratedDeriv 2 φ x + (g : ℂ) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) * φ x :=
  rfl

/-- The squared `L²` norm `∫ x in (-L / 2)..(L / 2), ‖φ x‖ ^ 2` on the periodic cell. -/
def l2NormSq (L : ℝ) (φ : ℝ → ℂ) : ℝ :=
  ∫ x in (-L / 2)..(L / 2), ‖φ x‖ ^ 2

/-- Definitional unfolding of `l2NormSq`. -/
theorem l2NormSq_def (L : ℝ) (φ : ℝ → ℂ) :
    l2NormSq L φ = ∫ x in (-L / 2)..(L / 2), ‖φ x‖ ^ 2 :=
  rfl

/-- Evaluation of `l2NormSq` on a wavefunction. -/
@[simp, grind =]
theorem l2NormSq_apply (L : ℝ) (φ : ℝ → ℂ) :
    l2NormSq L φ = ∫ x in (-L / 2)..(L / 2), ‖φ x‖ ^ 2 :=
  rfl

/-- Nonnegativity of `l2NormSq` when `0 ≤ L`. -/
theorem l2NormSq_nonneg {L : ℝ} (hL : 0 ≤ L) (φ : ℝ → ℂ) : 0 ≤ l2NormSq L φ := by
  rw [l2NormSq_apply]
  refine intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ sq_nonneg _

/-- The 1D NLSE energy functional `(1 / 2) ∫ ‖φ'‖² + (g / 2) ∫ ‖φ‖⁴` on `[-L / 2, L / 2]`. -/
def nlseEnergy (L g : ℝ) (φ : ℝ → ℂ) : ℝ :=
  (1 / 2) * (∫ x in (-L / 2)..(L / 2), ‖deriv φ x‖ ^ 2) +
    (g / 2) * (∫ x in (-L / 2)..(L / 2), ‖φ x‖ ^ 4)

/-- Definitional unfolding of `nlseEnergy`. -/
theorem nlseEnergy_def (L g : ℝ) (φ : ℝ → ℂ) :
    nlseEnergy L g φ =
      (1 / 2) * (∫ x in (-L / 2)..(L / 2), ‖deriv φ x‖ ^ 2) +
        (g / 2) * (∫ x in (-L / 2)..(L / 2), ‖φ x‖ ^ 4) :=
  rfl

/-- Evaluation of `nlseEnergy` on a wavefunction. -/
@[simp, grind =]
theorem nlseEnergy_apply (L g : ℝ) (φ : ℝ → ℂ) :
    nlseEnergy L g φ =
      (1 / 2) * (∫ x in (-L / 2)..(L / 2), ‖deriv φ x‖ ^ 2) +
        (g / 2) * (∫ x in (-L / 2)..(L / 2), ‖φ x‖ ^ 4) :=
  rfl

/-- Baseline imaginary-time evolution `∂_τ ψ = -H[ψ]` with `L`-periodic `C²` spatial slices. -/
def IsBaselineITE (L g : ℝ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  ∀ τ, Function.Periodic (ψ τ) L ∧ ContDiff ℝ 2 (ψ τ) ∧
    ∀ x, HasDerivAt (fun s ↦ ψ s x) (-nlseHamiltonian g (ψ τ) x) τ

/-- Definitional unfolding of `IsBaselineITE`. -/
theorem isBaselineITE_def (L g : ℝ) (ψ : ℝ → ℝ → ℂ) :
    IsBaselineITE L g ψ ↔
      ∀ τ, Function.Periodic (ψ τ) L ∧ ContDiff ℝ 2 (ψ τ) ∧
        ∀ x, HasDerivAt (fun s ↦ ψ s x) (-nlseHamiltonian g (ψ τ) x) τ :=
  Iff.rfl

/-- Characterization of `IsBaselineITE`. -/
@[simp, grind =]
theorem isBaselineITE_iff (L g : ℝ) (ψ : ℝ → ℝ → ℂ) :
    IsBaselineITE L g ψ ↔
      ∀ τ, Function.Periodic (ψ τ) L ∧ ContDiff ℝ 2 (ψ τ) ∧
        ∀ x, HasDerivAt (fun s ↦ ψ s x) (-nlseHamiltonian g (ψ τ) x) τ :=
  Iff.rfl

/-- Imaginary-time evolution with imaginary phase feedback `∂_τ ψ = -H[ψ] + i μ(τ) ψ`. -/
def IsFeedbackITE (L g : ℝ) (μ : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  ∀ τ, Function.Periodic (ψ τ) L ∧ ContDiff ℝ 2 (ψ τ) ∧
    ∀ x, HasDerivAt (fun s ↦ ψ s x) (-nlseHamiltonian g (ψ τ) x + Complex.I * (μ τ : ℂ) * ψ τ x) τ

/-- Definitional unfolding of `IsFeedbackITE`. -/
theorem isFeedbackITE_def (L g : ℝ) (μ : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) :
    IsFeedbackITE L g μ ψ ↔
      ∀ τ, Function.Periodic (ψ τ) L ∧ ContDiff ℝ 2 (ψ τ) ∧
        ∀ x, HasDerivAt (fun s ↦ ψ s x)
          (-nlseHamiltonian g (ψ τ) x + Complex.I * (μ τ : ℂ) * ψ τ x) τ :=
  Iff.rfl

/-- Characterization of `IsFeedbackITE`. -/
@[simp, grind =]
theorem isFeedbackITE_iff (L g : ℝ) (μ : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) :
    IsFeedbackITE L g μ ψ ↔
      ∀ τ, Function.Periodic (ψ τ) L ∧ ContDiff ℝ 2 (ψ τ) ∧
        ∀ x, HasDerivAt (fun s ↦ ψ s x)
          (-nlseHamiltonian g (ψ τ) x + Complex.I * (μ τ : ℂ) * ψ τ x) τ :=
  Iff.rfl

/-- Proportional feedback law `μ(τ) = α d/dτ ‖ψ(τ)‖²`. -/
def IsProportionalPhaseFeedback (L : ℝ) (α : ℝ) (μ : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  ∀ τ, μ τ = α * deriv (fun s ↦ l2NormSq L (ψ s)) τ

/-- Definitional unfolding of `IsProportionalPhaseFeedback`. -/
theorem isProportionalPhaseFeedback_def (L : ℝ) (α : ℝ) (μ : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) :
    IsProportionalPhaseFeedback L α μ ψ ↔
      ∀ τ, μ τ = α * deriv (fun s ↦ l2NormSq L (ψ s)) τ :=
  Iff.rfl

/-- Characterization of `IsProportionalPhaseFeedback`. -/
@[simp, grind =]
theorem isProportionalPhaseFeedback_iff (L : ℝ) (α : ℝ) (μ : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) :
    IsProportionalPhaseFeedback L α μ ψ ↔
      ∀ τ, μ τ = α * deriv (fun s ↦ l2NormSq L (ψ s)) τ :=
  Iff.rfl

/-- Repaired imaginary-time evolution with real chemical-potential feedback
`∂_τ ψ = -H[ψ] + μ(τ) ψ`. -/
def IsRealFeedbackITE (L g : ℝ) (μ : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  ∀ τ, Function.Periodic (ψ τ) L ∧ ContDiff ℝ 2 (ψ τ) ∧
    ∀ x, HasDerivAt (fun s ↦ ψ s x) (-nlseHamiltonian g (ψ τ) x + (μ τ : ℂ) * ψ τ x) τ

/-- Definitional unfolding of `IsRealFeedbackITE`. -/
theorem isRealFeedbackITE_def (L g : ℝ) (μ : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) :
    IsRealFeedbackITE L g μ ψ ↔
      ∀ τ, Function.Periodic (ψ τ) L ∧ ContDiff ℝ 2 (ψ τ) ∧
        ∀ x, HasDerivAt (fun s ↦ ψ s x) (-nlseHamiltonian g (ψ τ) x + (μ τ : ℂ) * ψ τ x) τ :=
  Iff.rfl

/-- Characterization of `IsRealFeedbackITE`. -/
@[simp, grind =]
theorem isRealFeedbackITE_iff (L g : ℝ) (μ : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) :
    IsRealFeedbackITE L g μ ψ ↔
      ∀ τ, Function.Periodic (ψ τ) L ∧ ContDiff ℝ 2 (ψ τ) ∧
        ∀ x, HasDerivAt (fun s ↦ ψ s x) (-nlseHamiltonian g (ψ τ) x + (μ τ : ℂ) * ψ τ x) τ :=
  Iff.rfl

/-- Time-dependent `U(1)` gauge transformation `exp(-i θ(τ)) ψ(τ, x)`. -/
def gaugeTransform (θ : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (τ x : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (θ τ : ℂ))) * ψ τ x

/-- Definitional unfolding of `gaugeTransform`. -/
theorem gaugeTransform_def (θ : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (τ x : ℝ) :
    gaugeTransform θ ψ τ x = Complex.exp (-(Complex.I * (θ τ : ℂ))) * ψ τ x :=
  rfl

/-- Evaluation of `gaugeTransform` at `(τ, x)`. -/
@[simp, grind =]
theorem gaugeTransform_apply (θ : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (τ x : ℝ) :
    gaugeTransform θ ψ τ x = Complex.exp (-(Complex.I * (θ τ : ℂ))) * ψ τ x :=
  rfl

/-! ### 2. Continuous Norm Dynamics -/

private theorem conj_mul_self_eq_normSq (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']
  push_cast
  ring

private theorem intervalIntegral_re_eq {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, (f x).re) = (∫ x in a..b, f x).re := by
  simpa only [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm hf

private theorem intervalIntegral_ofReal_eq {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, (f x : ℂ)) = ((∫ x in a..b, f x : ℝ) : ℂ) := by
  simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.intervalIntegral_comp_comm hf

private theorem contDiff_one_deriv_of_two {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (deriv φ) := by
  simpa using (contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hφ |>.2

private theorem continuous_nlseHamiltonian {g : ℝ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (nlseHamiltonian g φ) := by
  have hdφ := contDiff_one_deriv_of_two hφ
  have hddφ : Continuous (fun x ↦ iteratedDeriv 2 φ x) := by
    have heq : (fun x ↦ iteratedDeriv 2 φ x) = deriv (deriv φ) := by
      ext x
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq]
    exact hdφ.continuous_deriv le_rfl
  refine (continuous_const.mul hddφ).add ?_
  exact (continuous_const.mul (Complex.continuous_ofReal.comp (hφ.continuous.norm.pow 2))).mul
    hφ.continuous

private theorem hasDerivAt_normSq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (starRingEnd ℂ (f t) * f').re) t := by
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsq : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s).re ^ 2 + (f s).im ^ 2 := by
    ext s
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [hsq]
  refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
  simp [Complex.mul_re]
  ring

private theorem contDiff_normSq_of_contDiff {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun z ↦ ‖F z‖ ^ 2) := by
  have hre : ContDiff ℝ 1 (fun z ↦ (F z).re) := Complex.reCLM.contDiff.comp hF
  have him : ContDiff ℝ 1 (fun z ↦ (F z).im) := Complex.imCLM.contDiff.comp hF
  have hsq : (fun z ↦ ‖F z‖ ^ 2) = fun z ↦ (F z).re ^ 2 + (F z).im ^ 2 := by
    ext z
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [hsq]
  exact (hre.pow 2).add (him.pow 2)

private theorem continuous_timeDeriv_of_contDiff {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ 1 F) (τ : ℝ) :
    Continuous (fun x ↦ deriv (fun s ↦ F (s, x)) τ) := by
  have hFdiff : ∀ x, DifferentiableAt ℝ F (τ, x) :=
    fun x ↦ hF.differentiable one_ne_zero (τ, x)
  have heq : (fun x ↦ deriv (fun s ↦ F (s, x)) τ) = fun x ↦ fderiv ℝ F (τ, x) (1, 0) := by
    ext x
    rw [← timeFDeriv_apply]
    exact (hasDerivAt_parameterCurve (hFdiff x)).deriv
  rw [heq]
  exact ((hF.continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const

private theorem hasDerivAt_intervalIntegral_normSq {F : ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) (a b τ : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in a..b, ‖F (s, x)‖ ^ 2)
      (2 * (∫ x in a..b,
        starRingEnd ℂ (F (τ, x)) * deriv (fun s ↦ F (s, x)) τ).re) τ := by
  have hG := contDiff_normSq_of_contDiff hF
  obtain ⟨_, hderiv⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn
    isOpen_univ hG.contDiffOn (x₀ := τ) (a := a) (b := b) (Set.subset_univ _)
  have hFdiff : ∀ x, DifferentiableAt ℝ F (τ, x) :=
    fun x ↦ hF.differentiable one_ne_zero (τ, x)
  have hGdiff : ∀ x, DifferentiableAt ℝ (fun z ↦ ‖F z‖ ^ 2) (τ, x) :=
    fun x ↦ hG.differentiable one_ne_zero (τ, x)
  have hpt : ∀ x, fderiv ℝ (fun z ↦ ‖F z‖ ^ 2) (τ, x) (1, 0) =
      2 * (starRingEnd ℂ (F (τ, x)) * deriv (fun s ↦ F (s, x)) τ).re := by
    intro x
    have h1 : HasDerivAt (fun s ↦ ‖F (s, x)‖ ^ 2)
        (fderiv ℝ (fun z ↦ ‖F z‖ ^ 2) (τ, x) (1, 0)) τ := by
      simpa only [timeFDeriv_apply] using hasDerivAt_parameterCurve (hGdiff x)
    have h2 : HasDerivAt (fun s ↦ F (s, x)) (deriv (fun s ↦ F (s, x)) τ) τ := by
      have h := hasDerivAt_parameterCurve (hFdiff x)
      rwa [h.deriv]
    exact h1.unique (hasDerivAt_normSq_complex h2)
  simp_rw [hpt] at hderiv
  have hint : IntervalIntegrable
      (fun x ↦ starRingEnd ℂ (F (τ, x)) * deriv (fun s ↦ F (s, x)) τ) volume a b :=
    ((Complex.conjCLE.continuous.comp
      (hF.continuous.comp (continuous_const.prodMk continuous_id))).mul
      (continuous_timeDeriv_of_contDiff hF τ)).intervalIntegrable a b
  refine hderiv.congr_deriv ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_re_eq hint]

private theorem hasDerivAt_intervalIntegral_normPow4 {F : ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) (a b τ : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in a..b, ‖F (s, x)‖ ^ 4)
      (4 * (∫ x in a..b, ((‖F (τ, x)‖ ^ 2 : ℝ) : ℂ) *
        starRingEnd ℂ (F (τ, x)) * deriv (fun s ↦ F (s, x)) τ).re) τ := by
  have hG2 := contDiff_normSq_of_contDiff hF
  have hG4 : ContDiff ℝ 1 (fun z ↦ ‖F z‖ ^ 4) := by
    have hpow : (fun z ↦ ‖F z‖ ^ 4) = fun z ↦ (‖F z‖ ^ 2) ^ 2 := by
      ext z
      ring
    rw [hpow]
    exact hG2.pow 2
  obtain ⟨_, hderiv⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn
    isOpen_univ hG4.contDiffOn (x₀ := τ) (a := a) (b := b) (Set.subset_univ _)
  have hFdiff : ∀ x, DifferentiableAt ℝ F (τ, x) :=
    fun x ↦ hF.differentiable one_ne_zero (τ, x)
  have hG4diff : ∀ x, DifferentiableAt ℝ (fun z ↦ ‖F z‖ ^ 4) (τ, x) :=
    fun x ↦ hG4.differentiable one_ne_zero (τ, x)
  have hpt : ∀ x, fderiv ℝ (fun z ↦ ‖F z‖ ^ 4) (τ, x) (1, 0) =
      4 * (((‖F (τ, x)‖ ^ 2 : ℝ) : ℂ) *
        starRingEnd ℂ (F (τ, x)) * deriv (fun s ↦ F (s, x)) τ).re := by
    intro x
    have h1 : HasDerivAt (fun s ↦ ‖F (s, x)‖ ^ 4)
        (fderiv ℝ (fun z ↦ ‖F z‖ ^ 4) (τ, x) (1, 0)) τ := by
      simpa only [timeFDeriv_apply] using hasDerivAt_parameterCurve (hG4diff x)
    have h2 : HasDerivAt (fun s ↦ F (s, x)) (deriv (fun s ↦ F (s, x)) τ) τ := by
      have h := hasDerivAt_parameterCurve (hFdiff x)
      rwa [h.deriv]
    have h3 : HasDerivAt (fun s ↦ (‖F (s, x)‖ ^ 2) ^ 2)
        (2 * (‖F (τ, x)‖ ^ 2) ^ (2 - 1) *
          (2 * (starRingEnd ℂ (F (τ, x)) * deriv (fun s ↦ F (s, x)) τ).re)) τ :=
      (hasDerivAt_normSq_complex h2).pow 2
    have hpow : (fun s ↦ ‖F (s, x)‖ ^ 4) = fun s ↦ (‖F (s, x)‖ ^ 2) ^ 2 := by
      ext s
      ring
    rw [hpow] at h1
    rw [h1.unique h3, mul_assoc (((‖F (τ, x)‖ ^ 2 : ℝ) : ℂ)), Complex.re_ofReal_mul]
    ring
  simp_rw [hpt] at hderiv
  have hint : IntervalIntegrable
      (fun x ↦ ((‖F (τ, x)‖ ^ 2 : ℝ) : ℂ) *
        starRingEnd ℂ (F (τ, x)) * deriv (fun s ↦ F (s, x)) τ) volume a b := by
    have h0 : Continuous fun x ↦ ((‖F (τ, x)‖ ^ 2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((hF.continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2)
    have h1 : Continuous fun x ↦ starRingEnd ℂ (F (τ, x)) :=
      Complex.conjCLE.continuous.comp
        (hF.continuous.comp (continuous_const.prodMk continuous_id))
    exact ((h0.mul h1).mul (continuous_timeDeriv_of_contDiff hF τ)).intervalIntegrable a b
  refine hderiv.congr_deriv ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_re_eq hint]

/-- Time derivative of the squared `L²` norm for a jointly `C¹` family of wavefunctions. -/
theorem hasDerivAt_l2NormSq (L : ℝ) {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (τ : ℝ) :
    HasDerivAt (fun s ↦ l2NormSq L (ψ s))
      (2 * (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (ψ τ x) * deriv (fun s ↦ ψ s x) τ).re) τ := by
  simpa only [l2NormSq_apply, Function.uncurry_apply_pair] using
    hasDerivAt_intervalIntegral_normSq hψ (-L / 2) (L / 2) τ

/-- The real part of `i * r` is zero for any real number `r`. -/
theorem re_I_mul_ofReal_eq_zero (r : ℝ) : (Complex.I * (r : ℂ)).re = 0 := by
  simp

private theorem hasDerivAt_l2NormSq_of_linearFeedback (L g : ℝ)
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (τ : ℝ) (c : ℂ)
    (hφ : ContDiff ℝ 2 (ψ τ))
    (hdt : ∀ x, HasDerivAt (fun s ↦ ψ s x) (-nlseHamiltonian g (ψ τ) x + c * ψ τ x) τ) :
    HasDerivAt (fun s ↦ l2NormSq L (ψ s))
      (-2 * (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x).re +
        2 * c.re * l2NormSq L (ψ τ)) τ := by
  have hbase := hasDerivAt_l2NormSq L hψ τ
  have hconj : Continuous fun x ↦ starRingEnd ℂ (ψ τ x) :=
    Complex.conjCLE.continuous.comp hφ.continuous
  have hint1 : IntervalIntegrable
      (fun x ↦ -(starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x))
      volume (-L / 2) (L / 2) :=
    (hconj.mul (continuous_nlseHamiltonian hφ)).neg.intervalIntegrable (-L / 2) (L / 2)
  have hint2 : IntervalIntegrable
      (fun x ↦ c * ((‖ψ τ x‖ ^ 2 : ℝ) : ℂ)) volume (-L / 2) (L / 2) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (hφ.continuous.norm.pow 2))).intervalIntegrable (-L / 2) (L / 2)
  have hintNorm : IntervalIntegrable (fun x ↦ ‖ψ τ x‖ ^ 2) volume (-L / 2) (L / 2) :=
    (hφ.continuous.norm.pow 2).intervalIntegrable (-L / 2) (L / 2)
  refine hbase.congr_deriv ?_
  have hcongr : (∫ x in (-L / 2)..(L / 2),
      starRingEnd ℂ (ψ τ x) * deriv (fun s ↦ ψ s x) τ) =
      ∫ x in (-L / 2)..(L / 2),
        (-(starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x) +
          c * ((‖ψ τ x‖ ^ 2 : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [(hdt x).deriv]
    calc
      starRingEnd ℂ (ψ τ x) * (-nlseHamiltonian g (ψ τ) x + c * ψ τ x)
        = -(starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x) +
            c * (starRingEnd ℂ (ψ τ x) * ψ τ x) := by ring
      _ = -(starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x) +
            c * ((‖ψ τ x‖ ^ 2 : ℝ) : ℂ) := by
          rw [conj_mul_self_eq_normSq]
  rw [hcongr, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, intervalIntegral_ofReal_eq hintNorm,
    Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, ← l2NormSq_apply]
  ring

/-- Under `IsFeedbackITE`, the time derivative of `l2NormSq` is independent of `μ`. -/
theorem hasDerivAt_l2NormSq_of_isFeedbackITE (L g : ℝ) {μ : ℝ → ℝ}
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hITE : IsFeedbackITE L g μ ψ) (τ : ℝ) :
    HasDerivAt (fun s ↦ l2NormSq L (ψ s))
      (-2 * (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x).re) τ := by
  have hd := hasDerivAt_l2NormSq_of_linearFeedback L g hψ τ (Complex.I * (μ τ : ℂ))
    (hITE τ).2.1 (fun x ↦ by simpa [mul_assoc] using (hITE τ).2.2 x)
  rwa [re_I_mul_ofReal_eq_zero, mul_zero, zero_mul, add_zero] at hd

/-- Derivative identity for `l2NormSq` under `IsFeedbackITE`. -/
theorem deriv_l2NormSq_of_isFeedbackITE (L g : ℝ) {μ : ℝ → ℝ}
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hITE : IsFeedbackITE L g μ ψ) (τ : ℝ) :
    deriv (fun s ↦ l2NormSq L (ψ s)) τ =
      -2 * (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x).re :=
  (hasDerivAt_l2NormSq_of_isFeedbackITE L g hψ hITE τ).deriv

/-- Periodic integration by parts for the NLSE Hamiltonian on `[-L / 2, L / 2]`. -/
theorem re_integral_conj_mul_nlseHamiltonian (L g : ℝ) {φ : ℝ → ℂ}
    (hper : Function.Periodic φ L) (hφ : ContDiff ℝ 2 φ) :
    (∫ x in (-L / 2)..(L / 2),
      starRingEnd ℂ (φ x) * nlseHamiltonian g φ x).re =
      (1 / 2) * (∫ x in (-L / 2)..(L / 2), ‖deriv φ x‖ ^ 2) +
        g * (∫ x in (-L / 2)..(L / 2), ‖φ x‖ ^ 4) := by
  have hdφ := contDiff_one_deriv_of_two hφ
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  have hdφ_diff : Differentiable ℝ (deriv φ) := hdφ.differentiable one_ne_zero
  have hu : ∀ x ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun y ↦ starRingEnd ℂ (φ y)) (starRingEnd ℂ (deriv φ x)) x :=
    fun x _ ↦ Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (hφ_diff x).hasDerivAt
  have hv : ∀ x ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
    fun x _ ↦ (hdφ_diff x).hasDerivAt
  have hu' : IntervalIntegrable (fun x ↦ starRingEnd ℂ (deriv φ x)) volume (-L / 2) (L / 2) :=
    (Complex.conjCLE.continuous.comp hdφ.continuous).intervalIntegrable (-L / 2) (L / 2)
  have hv' : IntervalIntegrable (deriv (deriv φ)) volume (-L / 2) (L / 2) :=
    (hdφ.continuous_deriv le_rfl).intervalIntegrable (-L / 2) (L / 2)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hbd1 : φ (L / 2) = φ (-L / 2) := by
    convert hper (-L / 2) using 2
    ring
  have hbd2 : deriv φ (L / 2) = deriv φ (-L / 2) := by
    convert hper.deriv (-L / 2) using 2
    ring
  rw [hbd1, hbd2, sub_self, zero_sub] at hibp
  have hkin_int : IntervalIntegrable (fun x ↦ ‖deriv φ x‖ ^ 2) volume (-L / 2) (L / 2) :=
    (hdφ.continuous.norm.pow 2).intervalIntegrable (-L / 2) (L / 2)
  have hpot_int : IntervalIntegrable (fun x ↦ ‖φ x‖ ^ 4) volume (-L / 2) (L / 2) :=
    (hφ.continuous.norm.pow 4).intervalIntegrable (-L / 2) (L / 2)
  have hkin : (∫ x in (-L / 2)..(L / 2), starRingEnd ℂ (deriv φ x) * deriv φ x) =
      ((∫ x in (-L / 2)..(L / 2), ‖deriv φ x‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [conj_mul_self_eq_normSq]
    exact intervalIntegral_ofReal_eq hkin_int
  have hintA : IntervalIntegrable
      (fun x ↦ -(1 / 2 : ℂ) * (starRingEnd ℂ (φ x) * deriv (deriv φ) x))
      volume (-L / 2) (L / 2) :=
    (continuous_const.mul ((Complex.conjCLE.continuous.comp hφ.continuous).mul
      (hdφ.continuous_deriv le_rfl))).intervalIntegrable (-L / 2) (L / 2)
  have hintB : IntervalIntegrable
      (fun x ↦ (g : ℂ) * ((‖φ x‖ ^ 4 : ℝ) : ℂ)) volume (-L / 2) (L / 2) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (hφ.continuous.norm.pow 4))).intervalIntegrable (-L / 2) (L / 2)
  have hsplit : (∫ x in (-L / 2)..(L / 2), starRingEnd ℂ (φ x) * nlseHamiltonian g φ x) =
      ∫ x in (-L / 2)..(L / 2),
        (-(1 / 2 : ℂ) * (starRingEnd ℂ (φ x) * deriv (deriv φ) x) +
          (g : ℂ) * ((‖φ x‖ ^ 4 : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [nlseHamiltonian_apply, iteratedDeriv_succ, iteratedDeriv_one]
    calc
      starRingEnd ℂ (φ x) *
          (-(1 / 2 : ℂ) * deriv (deriv φ) x + (g : ℂ) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) * φ x)
        = -(1 / 2 : ℂ) * (starRingEnd ℂ (φ x) * deriv (deriv φ) x) +
            (g : ℂ) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (φ x) * φ x) := by ring
      _ = -(1 / 2 : ℂ) * (starRingEnd ℂ (φ x) * deriv (deriv φ) x) +
            (g : ℂ) * ((‖φ x‖ ^ 4 : ℝ) : ℂ) := by
          rw [conj_mul_self_eq_normSq]
          push_cast
          ring
  rw [hsplit, intervalIntegral.integral_add hintA hintB, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hibp, hkin, intervalIntegral_ofReal_eq hpot_int]
  have hreal : -(1 / 2 : ℂ) * -((∫ x in (-L / 2)..(L / 2), ‖deriv φ x‖ ^ 2 : ℝ) : ℂ) +
      (g : ℂ) * ((∫ x in (-L / 2)..(L / 2), ‖φ x‖ ^ 4 : ℝ) : ℂ) =
      (((1 / 2) * (∫ x in (-L / 2)..(L / 2), ‖deriv φ x‖ ^ 2) +
        g * (∫ x in (-L / 2)..(L / 2), ‖φ x‖ ^ 4) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hreal, Complex.ofReal_re]

/-- For repulsive or linear interactions `0 ≤ g`, `l2NormSq` is non-increasing along
`IsFeedbackITE`. -/
theorem deriv_l2NormSq_nonpos_of_isFeedbackITE {L g : ℝ} (hL : 0 < L) (hg : 0 ≤ g)
    {μ : ℝ → ℝ} {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hITE : IsFeedbackITE L g μ ψ) (τ : ℝ) :
    deriv (fun s ↦ l2NormSq L (ψ s)) τ ≤ 0 := by
  rw [deriv_l2NormSq_of_isFeedbackITE L g hψ hITE τ,
    re_integral_conj_mul_nlseHamiltonian L g (hITE τ).1 (hITE τ).2.1]
  have hle : -L / 2 ≤ L / 2 := by linarith
  have h1 : 0 ≤ ∫ x in (-L / 2)..(L / 2), ‖deriv (ψ τ) x‖ ^ 2 :=
    intervalIntegral.integral_nonneg hle fun x _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x in (-L / 2)..(L / 2), ‖ψ τ x‖ ^ 4 :=
    intervalIntegral.integral_nonneg hle fun x _ ↦ pow_nonneg (norm_nonneg _) 4
  nlinarith

/-! ### 3. U(1)-Gauge Equivalence -/

/-- Pointwise modulus is invariant under `gaugeTransform`. -/
theorem norm_gaugeTransform (θ : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (τ x : ℝ) :
    ‖gaugeTransform θ ψ τ x‖ = ‖ψ τ x‖ := by
  rw [gaugeTransform_apply, norm_mul,
    show -(Complex.I * (θ τ : ℂ)) = ((-θ τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The squared `L²` norm is invariant under `gaugeTransform`. -/
theorem l2NormSq_gaugeTransform (L : ℝ) (θ : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (τ : ℝ) :
    l2NormSq L (gaugeTransform θ ψ τ) = l2NormSq L (ψ τ) := by
  simp only [l2NormSq_apply, norm_gaugeTransform]

/-- Any solution of `IsFeedbackITE` is mapped by `gaugeTransform θ` (with `θ' = μ`) to a
solution of `IsBaselineITE`. -/
theorem isBaselineITE_gaugeTransform_of_isFeedbackITE {L g : ℝ} {θ μ : ℝ → ℝ}
    {ψ : ℝ → ℝ → ℂ} (hθ : ∀ τ, HasDerivAt θ (μ τ) τ)
    (hITE : IsFeedbackITE L g μ ψ) :
    IsBaselineITE L g (gaugeTransform θ ψ) := by
  intro τ
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [gaugeTransform_apply]
    rw [(hITE τ).1 x]
  · change ContDiff ℝ 2 fun x ↦ Complex.exp (-(Complex.I * (θ τ : ℂ))) * ψ τ x
    exact contDiff_const.mul (hITE τ).2.1
  · intro x
    set c : ℂ := Complex.exp (-(Complex.I * (θ τ : ℂ)))
    have hθc : HasDerivAt (fun s ↦ -(Complex.I * (θ s : ℂ))) (-(Complex.I * (μ τ : ℂ))) τ := by
      have h1 : HasDerivAt (fun s ↦ (θ s : ℂ)) (μ τ : ℂ) τ :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hθ τ)
      simpa [neg_mul] using h1.const_mul (-Complex.I)
    have hexp : HasDerivAt (fun s ↦ Complex.exp (-(Complex.I * (θ s : ℂ))))
        (c * -(Complex.I * (μ τ : ℂ))) τ :=
      hθc.cexp
    have hprod := hexp.mul ((hITE τ).2.2 x)
    refine hprod.congr_deriv ?_
    have hid2 : iteratedDeriv 2 (gaugeTransform θ ψ τ) x = c * iteratedDeriv 2 (ψ τ) x := by
      have hfun : gaugeTransform θ ψ τ = c • ψ τ := by
        ext y
        simp [gaugeTransform_apply, c, smul_eq_mul]
      rw [hfun, iteratedDeriv_const_smul_field, smul_eq_mul]
    rw [nlseHamiltonian_apply, nlseHamiltonian_apply, hid2, norm_gaugeTransform,
      gaugeTransform_apply]
    ring

/-! ### 4. Repaired Real Chemical-Potential Feedback -/

/-- Time derivative of `l2NormSq` under `IsRealFeedbackITE`. -/
theorem hasDerivAt_l2NormSq_of_isRealFeedbackITE (L g : ℝ) {μ : ℝ → ℝ}
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hITE : IsRealFeedbackITE L g μ ψ) (τ : ℝ) :
    HasDerivAt (fun s ↦ l2NormSq L (ψ s))
      (-2 * (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x).re +
        2 * μ τ * l2NormSq L (ψ τ)) τ := by
  have hd := hasDerivAt_l2NormSq_of_linearFeedback L g hψ τ (μ τ : ℂ)
    (hITE τ).2.1 (hITE τ).2.2
  rwa [Complex.ofReal_re] at hd

/-- Exact conservation of `l2NormSq` under `IsRealFeedbackITE` with Lagrange multiplier `μ`. -/
theorem l2NormSq_eq_const_of_isRealFeedbackITE (L g : ℝ) {μ : ℝ → ℝ}
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hITE : IsRealFeedbackITE L g μ ψ) {T : ℝ} (hT : 0 ≤ T)
    (hpos : ∀ τ ∈ Set.Icc 0 T, 0 < l2NormSq L (ψ τ))
    (hμ : ∀ τ ∈ Set.Icc 0 T,
      μ τ = (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x).re / l2NormSq L (ψ τ)) :
    l2NormSq L (ψ T) = l2NormSq L (ψ 0) := by
  set N : ℝ → ℝ := fun s ↦ l2NormSq L (ψ s)
  have hderiv : ∀ τ ∈ Set.Icc 0 T, HasDerivAt N 0 τ := by
    intro τ hτ
    have hd := hasDerivAt_l2NormSq_of_isRealFeedbackITE L g hψ hITE τ
    refine hd.congr_deriv ?_
    rw [hμ τ hτ, mul_assoc, div_mul_cancel₀ _ (hpos τ hτ).ne']
    ring
  have hcont : Continuous N :=
    continuous_iff_continuousAt.2 fun τ ↦
      (hasDerivAt_l2NormSq_of_isRealFeedbackITE L g hψ hITE τ).continuousAt
  have hanti1 : AntitoneOn N (Set.Icc (0 : ℝ) T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) T) hcont.continuousOn
      (fun τ hτ ↦ (hderiv τ (Set.Ioo_subset_Icc_self
        (interior_Icc (a := (0 : ℝ)) (b := T) ▸ hτ))).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hanti2 : AntitoneOn (fun s ↦ -N s) (Set.Icc (0 : ℝ) T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) T) hcont.neg.continuousOn
      (fun τ hτ ↦ (hderiv τ (Set.Ioo_subset_Icc_self
        (interior_Icc (a := (0 : ℝ)) (b := T) ▸ hτ))).neg.hasDerivWithinAt)
      (fun _ _ ↦ by norm_num)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hTmem : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  exact le_antisymm (hanti1 h0 hTmem hT) (neg_le_neg_iff.mp (hanti2 h0 hTmem hT))

/-- Time derivative of the NLSE energy `nlseEnergy L g (ψ s)` along `IsRealFeedbackITE`. -/
theorem hasDerivAt_nlseEnergy_of_isRealFeedbackITE (L g : ℝ) {μ : ℝ → ℝ}
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hITE : IsRealFeedbackITE L g μ ψ) (τ : ℝ) :
    HasDerivAt (fun s ↦ nlseEnergy L g (ψ s))
      (-2 * (∫ x in (-L / 2)..(L / 2),
        ‖nlseHamiltonian g (ψ τ) x - (μ τ : ℂ) * ψ τ x‖ ^ 2) -
        2 * μ τ * (∫ x in (-L / 2)..(L / 2),
          starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x).re +
        2 * μ τ ^ 2 * l2NormSq L (ψ τ)) τ := by
  have hψ1 : ContDiff ℝ 1 (Function.uncurry ψ) := hψ.of_le one_le_two
  set F : ℝ × ℝ → ℂ := fun z ↦ fderiv ℝ (Function.uncurry ψ) z (0, 1)
  have hF : ContDiff ℝ 1 F :=
    (hψ.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hF_eq : ∀ s x, F (s, x) = deriv (ψ s) x := fun s x ↦
    (TauCeti.hasDerivAt_timeSlice_uncurry (hψ.differentiable two_ne_zero (s, x))).deriv.symm
  have hkin := hasDerivAt_intervalIntegral_normSq hF (-L / 2) (L / 2) τ
  have hkin_eq : (fun s ↦ ∫ x in (-L / 2)..(L / 2), ‖F (s, x)‖ ^ 2) =
      fun s ↦ ∫ x in (-L / 2)..(L / 2), ‖deriv (ψ s) x‖ ^ 2 := by
    ext s
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hF_eq]
  rw [hkin_eq] at hkin
  have hpot := hasDerivAt_intervalIntegral_normPow4 hψ1 (-L / 2) (L / 2) τ
  have hpot_eq : (fun s ↦ ∫ x in (-L / 2)..(L / 2), ‖Function.uncurry ψ (s, x)‖ ^ 4) =
      fun s ↦ ∫ x in (-L / 2)..(L / 2), ‖ψ s x‖ ^ 4 := rfl
  rw [hpot_eq] at hpot
  have henergy := (hkin.const_mul (1 / 2)).add (hpot.const_mul (g / 2))
  refine henergy.congr_deriv ?_
  set W : ℝ → ℂ := fun x ↦ -nlseHamiltonian g (ψ τ) x + (μ τ : ℂ) * ψ τ x
  have hW_eq : (fun x ↦ deriv (fun s ↦ ψ s x) τ) = W := by
    ext x
    exact ((hITE τ).2.2 x).deriv
  have hW_cd : ContDiff ℝ 1 W := by
    have hcd : ∀ x, ContDiffAt ℝ 1 (fun y ↦ deriv (fun s ↦ Function.uncurry ψ (s, y)) τ) x :=
      fun x ↦ TauCeti.contDiffAt_deriv_slice_left (n := 1) (hψ.contDiffAt (x := (τ, x)))
    rw [contDiff_iff_contDiffAt]
    intro x
    simpa only [Function.uncurry_apply_pair, hW_eq] using hcd x
  have hW_per : Function.Periodic W L := by
    intro x
    have hp := (hITE τ).1
    have hp2 : iteratedDeriv 2 (ψ τ) (x + L) = iteratedDeriv 2 (ψ τ) x :=
      hp.iteratedDeriv 2 x
    simp only [W, nlseHamiltonian_apply, hp x, hp2]
  have hW_diff : Differentiable ℝ W := hW_cd.differentiable one_ne_zero
  have hmix : ∀ x, deriv (fun s ↦ F (s, x)) τ = deriv W x := by
    intro x
    have h1 : deriv (fun s ↦ F (s, x)) τ =
        deriv (fun s ↦ deriv (fun r ↦ Function.uncurry ψ (s, r)) x) τ := by
      congr 1
      ext s
      exact hF_eq s x
    have hcomm := deriv_deriv_comm (g := Function.uncurry ψ) (t := τ) (x := x)
      (by simpa using hψ.contDiffAt (x := (τ, x)))
    have hW_eq' : (fun r ↦ deriv (fun s ↦ Function.uncurry ψ (s, r)) τ) = W := hW_eq
    rw [h1, hcomm, hW_eq']
  have hφ := (hITE τ).2.1
  have hdφ := contDiff_one_deriv_of_two hφ
  have hdφ_diff : Differentiable ℝ (deriv (ψ τ)) := hdφ.differentiable one_ne_zero
  have hu : ∀ x ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun y ↦ starRingEnd ℂ (deriv (ψ τ) y))
        (starRingEnd ℂ (deriv (deriv (ψ τ)) x)) x :=
    fun x _ ↦ Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (hdφ_diff x).hasDerivAt
  have hv : ∀ x ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt W (deriv W x) x :=
    fun x _ ↦ (hW_diff x).hasDerivAt
  have hu' : IntervalIntegrable
      (fun x ↦ starRingEnd ℂ (deriv (deriv (ψ τ)) x)) volume (-L / 2) (L / 2) :=
    (Complex.conjCLE.continuous.comp (hdφ.continuous_deriv le_rfl)).intervalIntegrable
      (-L / 2) (L / 2)
  have hv' : IntervalIntegrable (deriv W) volume (-L / 2) (L / 2) :=
    (hW_cd.continuous_deriv le_rfl).intervalIntegrable (-L / 2) (L / 2)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hbd1 : deriv (ψ τ) (L / 2) = deriv (ψ τ) (-L / 2) := by
    convert (hITE τ).1.deriv (-L / 2) using 2
    ring
  have hbd2 : W (L / 2) = W (-L / 2) := by
    convert hW_per (-L / 2) using 2
    ring
  rw [hbd1, hbd2, sub_self, zero_sub] at hibp
  have hkin_int : (∫ x in (-L / 2)..(L / 2),
      starRingEnd ℂ (F (τ, x)) * deriv (fun s ↦ F (s, x)) τ) =
      -(∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (iteratedDeriv 2 (ψ τ) x) * W x) := by
    have hcongr : (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (F (τ, x)) * deriv (fun s ↦ F (s, x)) τ) =
        ∫ x in (-L / 2)..(L / 2), starRingEnd ℂ (deriv (ψ τ) x) * deriv W x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [hF_eq τ x, hmix x]
    rw [hcongr, hibp]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hpot_int : (∫ x in (-L / 2)..(L / 2),
      ((‖Function.uncurry ψ (τ, x)‖ ^ 2 : ℝ) : ℂ) *
        starRingEnd ℂ (Function.uncurry ψ (τ, x)) *
        deriv (fun s ↦ Function.uncurry ψ (s, x)) τ) =
      ∫ x in (-L / 2)..(L / 2),
        ((‖ψ τ x‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ τ x) * W x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Function.uncurry_apply_pair]
    rw [congr_fun hW_eq x]
  have hW_cont : Continuous W := hW_cd.continuous
  have hint1 : IntervalIntegrable
      (fun x ↦ starRingEnd ℂ (iteratedDeriv 2 (ψ τ) x) * W x) volume (-L / 2) (L / 2) := by
    have hdd : (fun x ↦ starRingEnd ℂ (iteratedDeriv 2 (ψ τ) x) * W x) =
        fun x ↦ starRingEnd ℂ (deriv (deriv (ψ τ)) x) * W x := by
      ext x
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hdd]
    exact hu'.mul_continuousOn hW_cont.continuousOn
  have hint2 : IntervalIntegrable
      (fun x ↦ ((‖ψ τ x‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ τ x) * W x)
      volume (-L / 2) (L / 2) :=
    (((Complex.continuous_ofReal.comp (hφ.continuous.norm.pow 2)).mul
      (Complex.conjCLE.continuous.comp hφ.continuous)).mul hW_cont).intervalIntegrable
      (-L / 2) (L / 2)
  have hintH : IntervalIntegrable
      (fun x ↦ starRingEnd ℂ (nlseHamiltonian g (ψ τ) x) * W x) volume (-L / 2) (L / 2) :=
    ((Complex.conjCLE.continuous.comp (continuous_nlseHamiltonian hφ)).mul
      hW_cont).intervalIntegrable (-L / 2) (L / 2)
  have hcomb : (1 / 2) * (2 * (∫ x in (-L / 2)..(L / 2),
      starRingEnd ℂ (F (τ, x)) * deriv (fun s ↦ F (s, x)) τ).re) +
      (g / 2) * (4 * (∫ x in (-L / 2)..(L / 2),
        ((‖Function.uncurry ψ (τ, x)‖ ^ 2 : ℝ) : ℂ) *
          starRingEnd ℂ (Function.uncurry ψ (τ, x)) *
          deriv (fun s ↦ Function.uncurry ψ (s, x)) τ).re) =
      2 * (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (nlseHamiltonian g (ψ τ) x) * W x).re := by
    rw [hkin_int, hpot_int, Complex.neg_re, ← intervalIntegral_re_eq hint1,
      ← intervalIntegral_re_eq hint2, ← intervalIntegral_re_eq hintH]
    have hint_eq : (∫ x in (-L / 2)..(L / 2),
        (starRingEnd ℂ (nlseHamiltonian g (ψ τ) x) * W x).re) =
        ∫ x in (-L / 2)..(L / 2),
          (-(1 / 2) * (starRingEnd ℂ (iteratedDeriv 2 (ψ τ) x) * W x).re +
            g * (((‖ψ τ x‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ τ x) * W x).re) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [nlseHamiltonian_apply, map_add, map_mul, map_mul, map_mul, map_neg]
      have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
        simp only [map_div₀, map_one, map_ofNat]
      have hgconj : starRingEnd ℂ (g : ℂ) = (g : ℂ) := Complex.conj_ofReal g
      have hnconj : starRingEnd ℂ ((‖ψ τ x‖ ^ 2 : ℝ) : ℂ) = ((‖ψ τ x‖ ^ 2 : ℝ) : ℂ) :=
        Complex.conj_ofReal _
      rw [hhalf, hgconj, hnconj]
      have hid : (-(1 / 2 : ℂ) * starRingEnd ℂ (iteratedDeriv 2 (ψ τ) x) +
          (g : ℂ) * ((‖ψ τ x‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ τ x)) * W x =
          (-(1 / 2 : ℂ)) * (starRingEnd ℂ (iteratedDeriv 2 (ψ τ) x) * W x) +
            (g : ℂ) * (((‖ψ τ x‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ τ x) * W x) := by ring
      rw [hid, Complex.add_re, Complex.re_ofReal_mul,
        show (-(1 / 2 : ℂ)) = ((-1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      ring
    have hint1_re : IntervalIntegrable
        (fun x ↦ -(1 / 2) * (starRingEnd ℂ (iteratedDeriv 2 (ψ τ) x) * W x).re)
        volume (-L / 2) (L / 2) := by
      have hdd : (fun x ↦ -(1 / 2) * (starRingEnd ℂ (iteratedDeriv 2 (ψ τ) x) * W x).re) =
          fun x ↦ -(1 / 2) * (starRingEnd ℂ (deriv (deriv (ψ τ)) x) * W x).re := by
        ext x
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [hdd]
      exact (continuous_const.mul (Complex.reCLM.continuous.comp
        ((Complex.conjCLE.continuous.comp (hdφ.continuous_deriv le_rfl)).mul
          hW_cont))).intervalIntegrable (-L / 2) (L / 2)
    have hint2_re : IntervalIntegrable
        (fun x ↦ g * (((‖ψ τ x‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ τ x) * W x).re)
        volume (-L / 2) (L / 2) :=
      (continuous_const.mul (Complex.reCLM.continuous.comp
        (((Complex.continuous_ofReal.comp (hφ.continuous.norm.pow 2)).mul
          (Complex.conjCLE.continuous.comp hφ.continuous)).mul
          hW_cont))).intervalIntegrable (-L / 2) (L / 2)
    rw [hint_eq, intervalIntegral.integral_add hint1_re hint2_re,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hcomb, ← intervalIntegral_re_eq hintH]
  have hpt_id : ∀ x,
      2 * (starRingEnd ℂ (nlseHamiltonian g (ψ τ) x) * W x).re =
        -2 * ‖nlseHamiltonian g (ψ τ) x - (μ τ : ℂ) * ψ τ x‖ ^ 2 -
          2 * μ τ * (starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x).re +
          2 * μ τ ^ 2 * ‖ψ τ x‖ ^ 2 := by
    intro x
    set H := nlseHamiltonian g (ψ τ) x
    set z := ψ τ x
    set m := μ τ
    have hnorm1 : ((‖H - (m : ℂ) * z‖ ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ (H - (m : ℂ) * z) * (H - (m : ℂ) * z) :=
      (conj_mul_self_eq_normSq _).symm
    have hnormH : ((‖H‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ H * H :=
      (conj_mul_self_eq_normSq H).symm
    have hnormz : ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z :=
      (conj_mul_self_eq_normSq z).symm
    have hre_symm : (starRingEnd ℂ H * z).re = (starRingEnd ℂ z * H).re := by
      simp [Complex.mul_re]
      ring
    have hcalc1 : (starRingEnd ℂ H * (-H + (m : ℂ) * z)).re =
        -‖H‖ ^ 2 + m * (starRingEnd ℂ z * H).re := by
      have h1 : starRingEnd ℂ H * (-H + (m : ℂ) * z) =
          -(starRingEnd ℂ H * H) + (m : ℂ) * (starRingEnd ℂ H * z) := by ring
      rw [h1, Complex.add_re, Complex.neg_re, ← hnormH, Complex.ofReal_re,
        Complex.re_ofReal_mul, hre_symm]
    have hcalc2 : ‖H - (m : ℂ) * z‖ ^ 2 =
        ‖H‖ ^ 2 - 2 * m * (starRingEnd ℂ z * H).re + m ^ 2 * ‖z‖ ^ 2 := by
      have h1 : starRingEnd ℂ (H - (m : ℂ) * z) * (H - (m : ℂ) * z) =
          starRingEnd ℂ H * H - (m : ℂ) * (starRingEnd ℂ H * z) -
            (m : ℂ) * (starRingEnd ℂ z * H) + (m : ℂ) ^ 2 * (starRingEnd ℂ z * z) := by
        simp only [map_sub, map_mul, Complex.conj_ofReal]
        ring
      have hre : (starRingEnd ℂ (H - (m : ℂ) * z) * (H - (m : ℂ) * z)).re =
          ‖H‖ ^ 2 - 2 * m * (starRingEnd ℂ z * H).re + m ^ 2 * ‖z‖ ^ 2 := by
        rw [h1, Complex.add_re, Complex.sub_re, Complex.sub_re, ← hnormH, ← hnormz,
          Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hre_symm,
          show ((m : ℂ) ^ 2) = ((m ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
          Complex.ofReal_re]
        ring
      rwa [← hnorm1, Complex.ofReal_re] at hre
    simp only [W]
    rw [hcalc1, hcalc2]
    ring
  have hintA : IntervalIntegrable
      (fun x ↦ -2 * ‖nlseHamiltonian g (ψ τ) x - (μ τ : ℂ) * ψ τ x‖ ^ 2)
      volume (-L / 2) (L / 2) :=
    (continuous_const.mul (((continuous_nlseHamiltonian hφ).sub
      (continuous_const.mul hφ.continuous)).norm.pow 2)).intervalIntegrable (-L / 2) (L / 2)
  have hconjH : IntervalIntegrable
      (fun x ↦ starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x)
      volume (-L / 2) (L / 2) :=
    ((Complex.conjCLE.continuous.comp hφ.continuous).mul
      (continuous_nlseHamiltonian hφ)).intervalIntegrable (-L / 2) (L / 2)
  have hintB : IntervalIntegrable
      (fun x ↦ 2 * μ τ * (starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x).re)
      volume (-L / 2) (L / 2) :=
    (continuous_const.mul (Complex.reCLM.continuous.comp
      ((Complex.conjCLE.continuous.comp hφ.continuous).mul
        (continuous_nlseHamiltonian hφ)))).intervalIntegrable (-L / 2) (L / 2)
  have hintC : IntervalIntegrable (fun x ↦ 2 * μ τ ^ 2 * ‖ψ τ x‖ ^ 2)
      volume (-L / 2) (L / 2) :=
    (continuous_const.mul (hφ.continuous.norm.pow 2)).intervalIntegrable (-L / 2) (L / 2)
  have hcongr_rhs : (∫ x in (-L / 2)..(L / 2),
      2 * (starRingEnd ℂ (nlseHamiltonian g (ψ τ) x) * W x).re) =
      ∫ x in (-L / 2)..(L / 2),
        ((-2 * ‖nlseHamiltonian g (ψ τ) x - (μ τ : ℂ) * ψ τ x‖ ^ 2 -
          2 * μ τ * (starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x).re) +
          2 * μ τ ^ 2 * ‖ψ τ x‖ ^ 2) := by
    refine intervalIntegral.integral_congr fun x _ ↦ hpt_id x
  rw [← intervalIntegral.integral_const_mul, hcongr_rhs,
    intervalIntegral.integral_add (hintA.sub hintB) hintC,
    intervalIntegral.integral_sub hintA hintB,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_re_eq hconjH, ← l2NormSq_apply L (ψ τ)]

/-- Energy dissipation under `IsRealFeedbackITE` when `μ(τ)` is the Lagrange multiplier. -/
theorem deriv_nlseEnergy_nonpos_of_lagrangeMultiplier {L g : ℝ} (hL : 0 < L) {μ : ℝ → ℝ}
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hITE : IsRealFeedbackITE L g μ ψ) (τ : ℝ) (hne : l2NormSq L (ψ τ) ≠ 0)
    (hμ : μ τ = (∫ x in (-L / 2)..(L / 2),
      starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x).re / l2NormSq L (ψ τ)) :
    deriv (fun s ↦ nlseEnergy L g (ψ s)) τ ≤ 0 := by
  rw [(hasDerivAt_nlseEnergy_of_isRealFeedbackITE L g hψ hITE τ).deriv]
  set A : ℝ := (∫ x in (-L / 2)..(L / 2),
    starRingEnd ℂ (ψ τ x) * nlseHamiltonian g (ψ τ) x).re
  set N : ℝ := l2NormSq L (ψ τ)
  set I : ℝ := ∫ x in (-L / 2)..(L / 2),
    ‖nlseHamiltonian g (ψ τ) x - (μ τ : ℂ) * ψ τ x‖ ^ 2
  have hcancel : -(2 * (A / N) * A) + 2 * (A / N) ^ 2 * N = 0 := by
    field_simp [hne]
    ring
  have hnonneg : 0 ≤ I :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ sq_nonneg _
  rw [hμ, sub_eq_add_neg, add_assoc, hcancel, add_zero]
  linarith

/-- Exponential decay of the squared norm error `(l2NormSq L (ψ τ) - M₀) ^ 2` under proportional
real chemical-potential feedback. -/
theorem normError_sq_decay_of_proportionalRealFeedback {L g c κ M₀ : ℝ}
    (hc : 0 < c) (hκ : 0 < κ) {μ : ℝ → ℝ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (hITE : IsRealFeedbackITE L g μ ψ)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hfb : ∀ s ∈ Set.Icc 0 τ, c ≤ l2NormSq L (ψ s) ∧
      μ s = (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (ψ s x) * nlseHamiltonian g (ψ s) x).re / l2NormSq L (ψ s) -
        κ * (l2NormSq L (ψ s) - M₀)) :
    (l2NormSq L (ψ τ) - M₀) ^ 2 ≤
      Real.exp (-4 * κ * c * τ) * (l2NormSq L (ψ 0) - M₀) ^ 2 := by
  set N : ℝ → ℝ := fun s ↦ l2NormSq L (ψ s)
  set F : ℝ → ℝ := fun s ↦ Real.exp (4 * κ * c * s) * (N s - M₀) ^ 2
  have hN_deriv : ∀ s, HasDerivAt N
      (-2 * (∫ x in (-L / 2)..(L / 2),
        starRingEnd ℂ (ψ s x) * nlseHamiltonian g (ψ s) x).re + 2 * μ s * N s) s :=
    fun s ↦ hasDerivAt_l2NormSq_of_isRealFeedbackITE L g hψ hITE s
  have hF_deriv : ∀ s, HasDerivAt F
      (4 * κ * c * Real.exp (4 * κ * c * s) * (N s - M₀) ^ 2 +
        Real.exp (4 * κ * c * s) * (2 * (N s - M₀) ^ (2 - 1) *
          (-2 * (∫ x in (-L / 2)..(L / 2),
            starRingEnd ℂ (ψ s x) * nlseHamiltonian g (ψ s) x).re + 2 * μ s * N s))) s := by
    intro s
    have hexp : HasDerivAt (fun r ↦ Real.exp (4 * κ * c * r))
        (Real.exp (4 * κ * c * s) * (4 * κ * c)) s := by
      simpa using ((hasDerivAt_id s).const_mul (4 * κ * c)).exp
    have herr : HasDerivAt (fun r ↦ (N r - M₀) ^ 2)
        (2 * (N s - M₀) ^ (2 - 1) *
          (-2 * (∫ x in (-L / 2)..(L / 2),
            starRingEnd ℂ (ψ s x) * nlseHamiltonian g (ψ s) x).re + 2 * μ s * N s)) s :=
      ((hN_deriv s).sub_const M₀).pow 2
    refine (hexp.mul herr).congr_deriv ?_
    ring
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.2 fun s ↦ (hF_deriv s).continuousAt
  have hF_nonpos : ∀ s ∈ Set.Icc 0 τ,
      4 * κ * c * Real.exp (4 * κ * c * s) * (N s - M₀) ^ 2 +
        Real.exp (4 * κ * c * s) * (2 * (N s - M₀) ^ (2 - 1) *
          (-2 * (∫ x in (-L / 2)..(L / 2),
            starRingEnd ℂ (ψ s x) * nlseHamiltonian g (ψ s) x).re + 2 * μ s * N s)) ≤ 0 := by
    intro s hs
    obtain ⟨hcs, hμs⟩ := hfb s hs
    have hNpos : 0 < N s := lt_of_lt_of_le hc hcs
    set A : ℝ := (∫ x in (-L / 2)..(L / 2),
      starRingEnd ℂ (ψ s x) * nlseHamiltonian g (ψ s) x).re
    have hsimp : -2 * A + 2 * μ s * N s = -2 * κ * N s * (N s - M₀) := by
      dsimp only [N, A] at *
      rw [hμs]
      field_simp [hNpos.ne']
      ring
    rw [hsimp]
    have hpow : (N s - M₀) ^ (2 - 1) = N s - M₀ := pow_one _
    rw [hpow]
    have hfac : 4 * κ * c * Real.exp (4 * κ * c * s) * (N s - M₀) ^ 2 +
        Real.exp (4 * κ * c * s) * (2 * (N s - M₀) * (-2 * κ * N s * (N s - M₀))) =
        -(4 * κ * Real.exp (4 * κ * c * s) * (N s - M₀) ^ 2 * (N s - c)) := by
      ring
    rw [hfac]
    have hexp_pos : 0 ≤ Real.exp (4 * κ * c * s) := (Real.exp_pos _).le
    have hsq_nonneg : 0 ≤ (N s - M₀) ^ 2 := sq_nonneg _
    have hdiff_nonneg : 0 ≤ N s - c := sub_nonneg.mpr hcs
    have h1 : 0 ≤ 4 * κ * Real.exp (4 * κ * c * s) * (N s - M₀) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ.le) hexp_pos) hsq_nonneg
    have hprod : 0 ≤ 4 * κ * Real.exp (4 * κ * c * s) * (N s - M₀) ^ 2 * (N s - c) :=
      mul_nonneg h1 hdiff_nonneg
    linarith
  have hanti : AntitoneOn F (Set.Icc (0 : ℝ) τ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) τ) hF_cont.continuousOn
      (fun s hs ↦ (hF_deriv s).hasDerivWithinAt)
      (fun s hs ↦ hF_nonpos s (Set.Ioo_subset_Icc_self (interior_Icc (a := (0 : ℝ)) (b := τ) ▸ hs)))
  have hle : F τ ≤ F 0 := hanti ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
  simp only [F, mul_zero, Real.exp_zero, one_mul] at hle
  have hexp_neg : 0 < Real.exp (-4 * κ * c * τ) := Real.exp_pos _
  calc
    (N τ - M₀) ^ 2
      = Real.exp (-4 * κ * c * τ) * (Real.exp (4 * κ * c * τ) * (N τ - M₀) ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add, show -4 * κ * c * τ + 4 * κ * c * τ = 0 by ring,
            Real.exp_zero, one_mul]
    _ ≤ Real.exp (-4 * κ * c * τ) * (N 0 - M₀) ^ 2 :=
        mul_le_mul_of_nonneg_left hle hexp_neg.le

/-- Concrete non-vacuity and norm-drift witness on the `2π`-periodic cell: a spatially varying
periodic wavefunction solving both `IsFeedbackITE` and `IsProportionalPhaseFeedback` exhibits
strict `L²` norm decay for every feedback gain `α : ℝ`. -/
theorem feedbackITE_norm_drift_example (α : ℝ) :
    let L : ℝ := 2 * Real.pi
    let θ : ℝ → ℝ := fun τ ↦ 2 * Real.pi * α * (Real.exp (-τ) - 1)
    let μ : ℝ → ℝ := fun τ ↦ -2 * Real.pi * α * Real.exp (-τ)
    let ψ : ℝ → ℝ → ℂ := fun τ x ↦
      Complex.exp (Complex.I * (θ τ : ℂ) - (τ : ℂ) / 2 + Complex.I * (x : ℂ))
    IsFeedbackITE L 0 μ ψ ∧ IsProportionalPhaseFeedback L α μ ψ ∧
      l2NormSq L (ψ 1) < l2NormSq L (ψ 0) := by
  intro L θ μ ψ
  have hθ_deriv : ∀ τ, HasDerivAt θ (μ τ) τ := by
    intro τ
    have h1 : HasDerivAt (fun s ↦ Real.exp (-s) - 1) (Real.exp (-τ) * (-1)) τ := by
      simpa using ((hasDerivAt_id τ).neg.exp).sub_const 1
    refine (h1.const_mul (2 * Real.pi * α)).congr_deriv ?_
    simp only [μ]
    ring
  have hψ_x_deriv : ∀ τ x, HasDerivAt (ψ τ) (Complex.I * ψ τ x) x := by
    intro τ x
    have hy : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ)) Complex.I x := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul
        Complex.I
    have harg : HasDerivAt
        (fun y : ℝ ↦ Complex.I * (θ τ : ℂ) - (τ : ℂ) / 2 + Complex.I * (y : ℂ))
        Complex.I x :=
      hy.const_add (Complex.I * (θ τ : ℂ) - (τ : ℂ) / 2)
    simpa [ψ, mul_comm] using harg.cexp
  have hITE : IsFeedbackITE L 0 μ ψ := by
    intro τ
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have harg : Complex.I * (θ τ : ℂ) - (τ : ℂ) / 2 + Complex.I * ((x + L : ℝ) : ℂ) =
          (Complex.I * (θ τ : ℂ) - (τ : ℂ) / 2 + Complex.I * (x : ℂ)) +
            2 * Real.pi * Complex.I := by
        simp only [L]
        push_cast
        ring
      simp only [ψ, harg]
      exact Complex.exp_periodic _
    · have harg : ContDiff ℝ 2
          (fun y : ℝ ↦ Complex.I * (θ τ : ℂ) - (τ : ℂ) / 2 + Complex.I * (y : ℂ)) :=
        (contDiff_const.sub contDiff_const).add (contDiff_const.mul Complex.ofRealCLM.contDiff)
      exact harg.cexp
    · intro x
      have hs1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (θ s : ℂ)) (Complex.I * (μ τ : ℂ)) τ :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hθ_deriv τ)).const_mul Complex.I
      have hs2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) / 2) (1 / 2 : ℂ) τ := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_id τ)).div_const 2
      have harg : HasDerivAt
          (fun s : ℝ ↦ Complex.I * (θ s : ℂ) - (s : ℂ) / 2 + Complex.I * (x : ℂ))
          (Complex.I * (μ τ : ℂ) - (1 / 2 : ℂ)) τ :=
        (hs1.sub hs2).add_const (Complex.I * (x : ℂ))
      have hexp := harg.cexp
      refine hexp.congr_deriv ?_
      have hd1 : deriv (ψ τ) = fun y ↦ Complex.I * ψ τ y := by
        ext y
        exact (hψ_x_deriv τ y).deriv
      have hid2 : iteratedDeriv 2 (ψ τ) x = -ψ τ x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
        have hd2 := ((hψ_x_deriv τ x).const_mul Complex.I).deriv
        rw [hd2, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
      have hexp_eq : Complex.exp (Complex.I * (θ τ : ℂ) - (τ : ℂ) / 2 + Complex.I * (x : ℂ)) =
          ψ τ x := rfl
      rw [nlseHamiltonian_apply, hid2, hexp_eq]
      push_cast
      ring
  have hnorm : ∀ τ, l2NormSq L (ψ τ) = 2 * Real.pi * Real.exp (-τ) := by
    intro τ
    rw [l2NormSq_apply]
    have hpt : ∀ x : ℝ, ‖ψ τ x‖ ^ 2 = Real.exp (-τ) := by
      intro x
      simp only [ψ, Complex.norm_exp]
      have hre : (Complex.I * (θ τ : ℂ) - (τ : ℂ) / 2 + Complex.I * (x : ℂ)).re = -τ / 2 := by
        simp [Complex.mul_re]
        ring
      rw [hre, sq, ← Real.exp_add]
      congr 1
      ring
    simp_rw [hpt, intervalIntegral.integral_const, smul_eq_mul, L]
    ring
  have hfb : IsProportionalPhaseFeedback L α μ ψ := by
    intro τ
    have hd : HasDerivAt (fun s ↦ l2NormSq L (ψ s)) (-2 * Real.pi * Real.exp (-τ)) τ := by
      simp_rw [hnorm]
      have h1 : HasDerivAt (fun s ↦ 2 * Real.pi * Real.exp (-s))
          (2 * Real.pi * (Real.exp (-τ) * (-1))) τ := by
        simpa using ((hasDerivAt_id τ).neg.exp).const_mul (2 * Real.pi)
      refine h1.congr_deriv ?_
      ring
    rw [hd.deriv]
    simp only [μ]
    ring
  refine ⟨hITE, hfb, ?_⟩
  rw [hnorm 1, hnorm 0, neg_zero]
  have hexp : Real.exp (-1 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
  nlinarith [Real.pi_pos]

/-- Concrete non-vacuity witness for repaired real chemical-potential feedback (`IsRealFeedbackITE`)
with cubic nonlinearity `g = 1` on `[-π, π]`: the plane-wave mode `ψ(τ, x) = exp(i x)` with
chemical potential `μ(τ) = 3 / 2` satisfies `IsRealFeedbackITE`, matches the Lagrange
multiplier formula, and preserves `l2NormSq (2 * π) (ψ τ) = 2 * π`. -/
theorem realFeedbackITE_stationary_example :
    let L : ℝ := 2 * Real.pi
    let μ : ℝ → ℝ := fun _ ↦ 3 / 2
    let ψ : ℝ → ℝ → ℂ := fun _ x ↦ Complex.exp (Complex.I * (x : ℂ))
    IsRealFeedbackITE L 1 μ ψ ∧
      ∀ τ, l2NormSq L (ψ τ) = 2 * Real.pi ∧
        μ τ = (∫ x in (-L / 2)..(L / 2),
          starRingEnd ℂ (ψ τ x) * nlseHamiltonian 1 (ψ τ) x).re / l2NormSq L (ψ τ) := by
  intro L μ ψ
  have hnorm_pt : ∀ τ x, ‖ψ τ x‖ = 1 := fun _ x ↦ by
    simp [ψ]
  have hderiv_pt : ∀ τ x, HasDerivAt (ψ τ) (Complex.I * ψ τ x) x := fun _ x ↦ by
    have hy : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ)) Complex.I x := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul
        Complex.I
    simpa [ψ, mul_comm] using hy.cexp
  have hH : ∀ τ x, nlseHamiltonian 1 (ψ τ) x = ((3 / 2 : ℝ) : ℂ) * ψ τ x := by
    intro τ x
    have hd1 : deriv (ψ τ) = fun y ↦ Complex.I * ψ τ y := by
      ext y
      exact (hderiv_pt τ y).deriv
    have hid2 : iteratedDeriv 2 (ψ τ) x = -ψ τ x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      have hd2 := ((hderiv_pt τ x).const_mul Complex.I).deriv
      rw [hd2, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [nlseHamiltonian_apply, hid2, hnorm_pt τ x]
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
      simp only [ψ, harg]
      exact Complex.exp_periodic _
    · exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    · intro x
      have hzero : -nlseHamiltonian 1 (ψ τ) x + (μ τ : ℂ) * ψ τ x = 0 := by
        rw [hH τ x]
        simp only [μ]
        push_cast
        ring
      rw [hzero]
      exact hasDerivAt_const τ (ψ τ x)
  have hnorm : ∀ τ, l2NormSq L (ψ τ) = 2 * Real.pi := by
    intro τ
    simp_rw [l2NormSq_apply, hnorm_pt τ, one_pow, intervalIntegral.integral_const, smul_eq_mul, L]
    ring
  refine ⟨hITE, fun τ ↦ ⟨hnorm τ, ?_⟩⟩
  have hint : (∫ x in (-L / 2)..(L / 2),
      starRingEnd ℂ (ψ τ x) * nlseHamiltonian 1 (ψ τ) x) =
      (((3 / 2 : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    have hpt : (fun x ↦ starRingEnd ℂ (ψ τ x) * nlseHamiltonian 1 (ψ τ) x) =
        fun _ ↦ ((3 / 2 : ℝ) : ℂ) := by
      ext x
      rw [hH τ x, mul_left_comm, conj_mul_self_eq_normSq, hnorm_pt τ x]
      push_cast
      ring
    rw [hpt, intervalIntegral.integral_const, Complex.real_smul]
    dsimp only [L]
    push_cast
    ring
  rw [hint, Complex.ofReal_re, hnorm τ]
  have hpi : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  simp only [μ]
  field_simp [hpi]

end

end Papers.arxiv_2507_11700

end
