module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.InverseGaussian.Moments
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.InverseGaussian.CharFun
import TauCeti.Probability.Moments.ComplexMGF

/-!
# Inverse Gaussian Properties, Exact Sampling, and Quadratic Riccati Approximation

This file formalizes the Inverse Gaussian distribution properties, the Michael-Schucany-Haas
simulation algorithm, and the short-time Riccati Taylor bound and quadratic root characterization
used in the affine Volterra Hawkes simulation scheme.

## Main definitions

* `Papers.«arxiv-2511.13554».igDensity`: the Inverse Gaussian probability density on `(0, ∞)`.
* `Papers.«arxiv-2511.13554».riccatiF`: the exponential Riccati nonlinearity `w + e ^ u - 1`.
* `Papers.«arxiv-2511.13554».igQuadraticRoot`: the nonpositive-real-part root of the quadratic
  approximation.

## Main results

* `Papers.«arxiv-2511.13554».igDensity_eq_inverseGaussianPDFReal`: identification with
  `TauCeti.Probability.inverseGaussianPDFReal`.
* `Papers.«arxiv-2511.13554».integral_id_ig`,
  `Papers.«arxiv-2511.13554».integral_pow_ig_rec`, and
  `Papers.«arxiv-2511.13554».integral_sq_ig`: mean, general moment recursion, and second moment.
* `Papers.«arxiv-2511.13554».complexMGF_id_ig_eq`: complex moment-generating function on the
  closed left half-plane.
* `Papers.«arxiv-2511.13554».hasLaw_michaelSchucanyHaas`: correctness of the
  Michael-Schucany-Haas exact sampler.
* `Papers.«arxiv-2511.13554».riccatiF_taylor_bound` and
  `Papers.«arxiv-2511.13554».igQuadraticRoot_satisfies`: Taylor remainder bound and quadratic
  root match with the Inverse Gaussian Laplace transform.

## Source correspondence

* Appendix B (`eq:IG_density`): `igDensity`, `igDensity_eq_inverseGaussianPDFReal`.
* Appendix B (`eq:IG_moments`): `integral_id_ig`, `integral_pow_ig_rec`, `integral_sq_ig`.
* Appendix B (`eq:IG_charac`): `complexMGF_id_ig_eq`.
* Appendix B (`alg:IG_sampling`): `hasLaw_michaelSchucanyHaas`.
* Section 2.2 (`eq:F_def`, `eq:F_approx`, quadratic equation): `riccatiF`,
  `riccatiF_taylor_bound`, `igQuadraticRoot`, `igQuadraticRoot_satisfies`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_13554

open TauCeti.Probability

/-! ### Density -/

/-- The real-valued Inverse Gaussian probability density on the positive half-line, extended by
zero to nonpositive reals. -/
@[expose, nolint defsWithUnderscore]
def igDensity (μ lam x : ℝ) : ℝ :=
  if 0 < x then
    Real.sqrt (lam / (2 * π * x ^ 3)) * Real.exp (-(lam * (x - μ) ^ 2) / (2 * μ ^ 2 * x))
  else 0

/-- Unfolding lemma for `igDensity`. -/
theorem igDensity_def (μ lam x : ℝ) :
    igDensity μ lam x =
      if 0 < x then
        Real.sqrt (lam / (2 * π * x ^ 3)) * Real.exp (-(lam * (x - μ) ^ 2) / (2 * μ ^ 2 * x))
      else 0 := rfl

/-- Evaluation of `igDensity` at a positive point. -/
@[simp]
theorem igDensity_of_pos (μ lam : ℝ) {x : ℝ} (hx : 0 < x) :
    igDensity μ lam x =
      Real.sqrt (lam / (2 * π * x ^ 3)) * Real.exp (-(lam * (x - μ) ^ 2) / (2 * μ ^ 2 * x)) := by
  rw [igDensity_def, ite_eq_left hx]

/-- `igDensity` vanishes on the nonpositive half-line. -/
@[simp]
theorem igDensity_of_nonpos (μ lam : ℝ) {x : ℝ} (hx : x ≤ 0) :
    igDensity μ lam x = 0 := by
  rw [igDensity_def, ite_eq_right (not_lt.mpr hx)]

/-- For positive mean and shape parameters, `igDensity` agrees everywhere with
`TauCeti.Probability.inverseGaussianPDFReal`. -/
theorem igDensity_eq_inverseGaussianPDFReal {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (x : ℝ) :
    igDensity μ lam x = inverseGaussianPDFReal μ lam x := by
  by_cases hx : 0 < x
  · rw [igDensity_of_pos μ lam hx, inverseGaussianPDFReal_of_pos hμ hlam hx]
  · rw [igDensity_of_nonpos μ lam (not_lt.mp hx),
      inverseGaussianPDFReal_of_nonpos (not_lt.mp hx) μ lam]

/-! ### Moments and recurrence -/

private theorem zero_mem_interior_integrableExpSet_ig {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    0 ∈ interior (integrableExpSet id (inverseGaussianMeasure μ lam)) := by
  rw [integrableExpSet_id_inverseGaussianMeasure hμ hlam, interior_Iic]
  exact div_pos hlam (by positivity)

/-- Every natural power is integrable under a valid Inverse Gaussian law. -/
theorem integrable_pow_ig {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (inverseGaussianMeasure μ lam) :=
  integrable_pow_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_ig hμ hlam) n

private theorem integrable_pow_mul_pdf_ig {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * inverseGaussianPDFReal μ lam x) := by
  have h := (integrable_inverseGaussianMeasure_iff μ lam).mp (integrable_pow_ig hμ hlam n)
  simpa only [smul_eq_mul, mul_comm] using h

/-- The mean of an Inverse Gaussian law with positive mean and shape parameters is `μ`. -/
theorem integral_id_ig {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    ∫ x, x ∂(inverseGaussianMeasure μ lam) = μ :=
  integral_id_inverseGaussianMeasure hμ hlam

private theorem hasDerivAt_inverseGaussianPDFReal {μ lam x : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hx : 0 < x) :
    HasDerivAt (inverseGaussianPDFReal μ lam)
      ((-(3 / (2 * x)) + lam / (2 * x ^ 2) - lam / (2 * μ ^ 2)) *
        inverseGaussianPDFReal μ lam x) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := hasDerivAt_pow 3 x
  have hinv := (hpow.const_mul (2 * π)).inv (by positivity : 2 * π * x ^ 3 ≠ 0)
  have hrad : HasDerivAt (fun y : ℝ ↦ lam / (2 * π * y ^ 3))
      (lam * (-(2 * π * (3 * x ^ 2)) / (2 * π * x ^ 3) ^ 2)) x := by
    convert hinv.const_mul lam using 1
    ext y
    simp only [Pi.inv_apply, div_eq_mul_inv]
  have hrad_pos : 0 < lam / (2 * π * x ^ 3) := by positivity
  have hsqrt : HasDerivAt (fun y : ℝ ↦ √(lam / (2 * π * y ^ 3)))
      (-(3 / (2 * x)) * √(lam / (2 * π * x ^ 3))) x := by
    convert hrad.sqrt hrad_pos.ne' using 1
    set r : ℝ := √(lam / (2 * π * x ^ 3))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad_pos
    have hr2 : r ^ 2 = lam / (2 * π * x ^ 3) := Real.sq_sqrt hrad_pos.le
    calc
      -(3 / (2 * x)) * r = -(3 / (2 * x)) * r ^ 2 / r := by
        field_simp [hr_pos.ne']
      _ = -(3 / (2 * x)) * (lam / (2 * π * x ^ 3)) / r := by rw [hr2]
      _ = lam * (-(2 * π * (3 * x ^ 2)) / (2 * π * x ^ 3) ^ 2) / (2 * r) := by
        field_simp [hr_pos.ne', hlam.ne', hx.ne', Real.pi_ne_zero]
  have hexp_eq : ∀ y ∈ Ioi (0 : ℝ),
      -(lam * (y - μ) ^ 2) / (2 * μ ^ 2 * y) =
        -(lam / (2 * μ ^ 2)) * y + lam / μ - (lam / 2) * y⁻¹ := by
    intro y hy
    have hy0 : y ≠ 0 := ne_of_gt hy
    field_simp [hy0]
    ring
  have hexp_arg0 : HasDerivAt (fun y : ℝ ↦ -(lam / (2 * μ ^ 2)) * y + lam / μ - (lam / 2) * y⁻¹)
      (-(lam / (2 * μ ^ 2)) - (lam / 2) * (-(x ^ 2)⁻¹)) x := by
    have h1 := ((hasDerivAt_id x).const_mul (-(lam / (2 * μ ^ 2)))).add_const (lam / μ)
    have h2 := (hasDerivAt_inv hx.ne').const_mul (lam / 2)
    simpa [Pi.sub_def] using h1.sub h2
  have hexp_arg : HasDerivAt (fun y : ℝ ↦ -(lam * (y - μ) ^ 2) / (2 * μ ^ 2 * y))
      (lam / (2 * x ^ 2) - lam / (2 * μ ^ 2)) x := by
    refine (hexp_arg0.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hexp_eq y hy
    · field_simp [hx.ne']
      ring
  have hprod := hsqrt.mul hexp_arg.exp
  have hderiv : HasDerivAt
      (fun y : ℝ ↦ √(lam / (2 * π * y ^ 3)) * Real.exp (-(lam * (y - μ) ^ 2) / (2 * μ ^ 2 * y)))
      ((-(3 / (2 * x)) + lam / (2 * x ^ 2) - lam / (2 * μ ^ 2)) *
        (√(lam / (2 * π * x ^ 3)) *
          Real.exp (-(lam * (x - μ) ^ 2) / (2 * μ ^ 2 * x)))) x := by
    refine hprod.congr_deriv ?_
    ring
  refine (hderiv.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    exact inverseGaussianPDFReal_of_pos hμ hlam hy
  · rw [inverseGaussianPDFReal_of_pos hμ hlam hx]

private theorem tendsto_pow_mul_pdf_nhdsGT_zero {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun x : ℝ ↦ x ^ n * inverseGaussianPDFReal μ lam x) (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x ^ n * inverseGaussianPDFReal μ lam x ∧
      x ^ n * inverseGaussianPDFReal μ lam x ≤ x ^ (n - 2) * √(lam / (2 * π)) * √x := by
    intro x (hx : 0 < x)
    rw [inverseGaussianPDFReal_of_pos hμ hlam hx]
    have hnonneg : 0 ≤ x ^ n * (√(lam / (2 * π * x ^ 3)) *
        Real.exp (-(lam * (x - μ) ^ 2) / (2 * μ ^ 2 * x))) := by positivity
    refine ⟨hnonneg, ?_⟩
    have hexp_le : Real.exp (-(lam * (x - μ) ^ 2) / (2 * μ ^ 2 * x)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    have hsplit : x ^ n * √(lam / (2 * π * x ^ 3)) = x ^ (n - 2) * √(lam / (2 * π)) * √x := by
      have hpow : x ^ n = x ^ (n - 2) * x ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hn]
      have hx2 : x ^ 2 * √(lam / (2 * π * x ^ 3)) = √(lam / (2 * π)) * √x := by
        have hrad : lam / (2 * π * x ^ 3) = (lam / (2 * π) * x) / (x ^ 2) ^ 2 := by
          field_simp
        rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
          Real.sqrt_mul (by positivity)]
        field_simp
      rw [hpow, mul_assoc, hx2, mul_assoc]
    calc
      x ^ n * (√(lam / (2 * π * x ^ 3)) * Real.exp (-(lam * (x - μ) ^ 2) / (2 * μ ^ 2 * x)))
          ≤ x ^ n * (√(lam / (2 * π * x ^ 3)) * 1) := by gcongr
      _ = x ^ (n - 2) * √(lam / (2 * π)) * √x := by rw [mul_one, hsplit]
  have hlim : Tendsto (fun x : ℝ ↦ x ^ (n - 2) * √(lam / (2 * π)) * √x) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (n - 2) * √(lam / (2 * π)) * √x) 0 := by fun_prop
    simpa only [ContinuousWithinAt, Real.sqrt_zero, mul_zero] using
      hc.continuousWithinAt (s := Ioi 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hbound x hx).1
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hbound x hx).2

/-- **Inverse Gaussian moment recurrence.** For all `n ≥ 2`, the `n`-th raw moment satisfies
`E[X^n] = (2n - 3) (μ^2 / λ) E[X^(n-1)] + μ^2 E[X^(n-2)]`. -/
theorem integral_pow_ig_rec {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    {n : ℕ} (hn : 2 ≤ n) :
    ∫ x, x ^ n ∂(inverseGaussianMeasure μ lam) =
      (2 * (n : ℝ) - 3) * (μ ^ 2 / lam) *
        ∫ x, x ^ (n - 1) ∂(inverseGaussianMeasure μ lam) +
      μ ^ 2 * ∫ x, x ^ (n - 2) ∂(inverseGaussianMeasure μ lam) := by
  let f := inverseGaussianPDFReal μ lam
  let g : ℝ → ℝ := fun x ↦ x ^ n * f x
  let g' : ℝ → ℝ := fun x ↦
    ((n : ℝ) - 3 / 2) * (x ^ (n - 1) * f x) + (lam / 2) * (x ^ (n - 2) * f x) -
      (lam / (2 * μ ^ 2)) * (x ^ n * f x)
  have hg_int : Integrable g := integrable_pow_mul_pdf_ig hμ hlam n
  have hg'_int : Integrable g' := by
    refine (((integrable_pow_mul_pdf_ig hμ hlam (n - 1)).const_mul _).add
      ((integrable_pow_mul_pdf_ig hμ hlam (n - 2)).const_mul _)).sub
      ((integrable_pow_mul_pdf_ig hμ hlam n).const_mul _)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (g' x) x := by
    intro x (hx : 0 < x)
    have hp := (hasDerivAt_pow n x).mul (hasDerivAt_inverseGaussianPDFReal hμ hlam hx)
    refine hp.congr_deriv ?_
    have hn1 : x ^ n = x ^ (n - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hn2 : x ^ n = x ^ (n - 2) * x ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    dsimp only [g']
    calc
      (n : ℝ) * x ^ (n - 1) * f x +
          x ^ n * ((-(3 / (2 * x)) + lam / (2 * x ^ 2) - lam / (2 * μ ^ 2)) * f x)
          = (n : ℝ) * (x ^ (n - 1) * f x) -
              (3 / (2 * x)) * ((x ^ (n - 1) * x) * f x) +
              (lam / (2 * x ^ 2)) * ((x ^ (n - 2) * x ^ 2) * f x) -
              (lam / (2 * μ ^ 2)) * (x ^ n * f x) := by
            rw [← hn1, ← hn2]; ring
      _ = ((n : ℝ) - 3 / 2) * (x ^ (n - 1) * f x) + (lam / 2) * (x ^ (n - 2) * f x) -
            (lam / (2 * μ ^ 2)) * (x ^ n * f x) := by
            field_simp [hx.ne']
  have htop : Tendsto g atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv hg'_int.integrableOn hg_int.integrableOn
  have hcont0 : ContinuousWithinAt g (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    have hg0 : g 0 = 0 := by simp [g, f]
    rw [hg0]
    exact tendsto_pow_mul_pdf_nhdsGT_zero hμ hlam hn
  have hftc : ∫ x in Ioi (0 : ℝ), g' x = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hg'_int.integrableOn htop]
    simp [g, f]
  have hcompl : ∀ x ∉ Ioi (0 : ℝ), g' x = 0 := by
    intro x hx
    have hfx : f x = 0 := inverseGaussianPDFReal_of_nonpos (not_lt.mp hx) μ lam
    simp [g', hfx]
  have hint_zero : ∫ x, g' x = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, hftc]
  have h1 : Integrable (fun x : ℝ ↦ ((n : ℝ) - 3 / 2) * (x ^ (n - 1) * f x)) :=
    (integrable_pow_mul_pdf_ig hμ hlam (n - 1)).const_mul _
  have h2 : Integrable (fun x : ℝ ↦ (lam / 2) * (x ^ (n - 2) * f x)) :=
    (integrable_pow_mul_pdf_ig hμ hlam (n - 2)).const_mul _
  have h3 : Integrable (fun x : ℝ ↦ (lam / (2 * μ ^ 2)) * (x ^ n * f x)) :=
    (integrable_pow_mul_pdf_ig hμ hlam n).const_mul _
  have hsplit : ∫ x, g' x =
      ((n : ℝ) - 3 / 2) * (∫ x, x ^ (n - 1) * f x) +
        (lam / 2) * (∫ x, x ^ (n - 2) * f x) -
        (lam / (2 * μ ^ 2)) * (∫ x, x ^ n * f x) := by
    have h12 : Integrable (fun x : ℝ ↦ ((n : ℝ) - 3 / 2) * (x ^ (n - 1) * f x) +
        (lam / 2) * (x ^ (n - 2) * f x)) := h1.add h2
    calc
      ∫ x, g' x = (∫ x, ((n : ℝ) - 3 / 2) * (x ^ (n - 1) * f x) +
              (lam / 2) * (x ^ (n - 2) * f x)) -
            ∫ x, (lam / (2 * μ ^ 2)) * (x ^ n * f x) :=
          integral_sub h12 h3
      _ = (∫ x, ((n : ℝ) - 3 / 2) * (x ^ (n - 1) * f x)) +
            (∫ x, (lam / 2) * (x ^ (n - 2) * f x)) -
            ∫ x, (lam / (2 * μ ^ 2)) * (x ^ n * f x) := by
          rw [integral_add h1 h2]
      _ = ((n : ℝ) - 3 / 2) * (∫ x, x ^ (n - 1) * f x) +
            (lam / 2) * (∫ x, x ^ (n - 2) * f x) -
            (lam / (2 * μ ^ 2)) * (∫ x, x ^ n * f x) := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hint_zero] at hsplit
  have hmoment : ∀ k : ℕ, ∫ x, x ^ k * f x = ∫ x, x ^ k ∂(inverseGaussianMeasure μ lam) := by
    intro k
    rw [integral_inverseGaussianMeasure_eq]
    simp only [smul_eq_mul, f, mul_comm]
  rw [hmoment n, hmoment (n - 1), hmoment (n - 2)] at hsplit
  have hsolve : (lam / (2 * μ ^ 2)) * ∫ x, x ^ n ∂(inverseGaussianMeasure μ lam) =
      ((n : ℝ) - 3 / 2) * (∫ x, x ^ (n - 1) ∂(inverseGaussianMeasure μ lam)) +
        (lam / 2) * (∫ x, x ^ (n - 2) ∂(inverseGaussianMeasure μ lam)) := by linarith
  have hmul := congrArg (fun t ↦ (2 * μ ^ 2 / lam) * t) hsolve
  calc
    ∫ x, x ^ n ∂(inverseGaussianMeasure μ lam)
        = (2 * μ ^ 2 / lam) * ((lam / (2 * μ ^ 2)) *
            ∫ x, x ^ n ∂(inverseGaussianMeasure μ lam)) := by
          field_simp [hμ.ne', hlam.ne']
    _ = (2 * μ ^ 2 / lam) * (((n : ℝ) - 3 / 2) *
            (∫ x, x ^ (n - 1) ∂(inverseGaussianMeasure μ lam)) +
          (lam / 2) * (∫ x, x ^ (n - 2) ∂(inverseGaussianMeasure μ lam))) := hmul
    _ = (2 * (n : ℝ) - 3) * (μ ^ 2 / lam) *
          (∫ x, x ^ (n - 1) ∂(inverseGaussianMeasure μ lam)) +
        μ ^ 2 * ∫ x, x ^ (n - 2) ∂(inverseGaussianMeasure μ lam) := by
          field_simp [hμ.ne', hlam.ne']

/-- The second raw moment of an Inverse Gaussian law is `μ ^ 2 + μ ^ 3 / lam`. -/
theorem integral_sq_ig {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    ∫ x, x ^ 2 ∂(inverseGaussianMeasure μ lam) = μ ^ 2 + μ ^ 3 / lam := by
  let _ := isProbabilityMeasure_inverseGaussianMeasure hμ hlam
  have hrec := integral_pow_ig_rec hμ hlam (n := 2) (by decide)
  norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat, pow_zero] at hrec
  rw [hrec, integral_id_ig hμ hlam, integral_const, probReal_univ, one_smul]
  ring

/-! ### Complex moment-generating function -/

private def igComplexMGFExpr (μ lam : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (((lam / μ : ℝ) : ℂ) *
    (1 - Complex.sqrt (1 - 2 * ((μ ^ 2 / lam : ℝ) : ℂ) * w)))

private theorem analyticOnNhd_igComplexMGFExpr {μ lam : ℝ} (hlam : 0 < lam) :
    AnalyticOnNhd ℂ (igComplexMGFExpr μ lam) {z : ℂ | z.re ∈ Iio (lam / (2 * μ ^ 2))} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_Iio.preimage Complex.continuous_re)
  intro z hz
  have hre : 0 < (1 - 2 * ((μ ^ 2 / lam : ℝ) : ℂ) * z).re := by
    have hpos := one_sub_two_mul_sq_mul_div_pos hlam hz
    have hcast : 2 * ((μ ^ 2 / lam : ℝ) : ℂ) = ((2 * μ ^ 2 / lam : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul]
    linarith [hpos, show 2 * μ ^ 2 / lam * z.re = 2 * μ ^ 2 * z.re / lam by ring]
  have hslit : 1 - 2 * ((μ ^ 2 / lam : ℝ) : ℂ) * z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  unfold igComplexMGFExpr
  fun_prop (disch := assumption)

/-- **Inverse Gaussian complex moment-generating function.** For every `w : ℂ` with `w.re ≤ 0`,
`E[exp(w X)] = exp((λ / μ) (1 - √(1 - 2 (μ^2 / λ) w)))`. -/
theorem complexMGF_id_ig_eq {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    {w : ℂ} (hw : w.re ≤ 0) :
    ∫ x : ℝ, Complex.exp (w * (x : ℂ)) ∂(inverseGaussianMeasure μ lam) =
      Complex.exp (((lam / μ : ℝ) : ℂ) *
        (1 - Complex.sqrt (1 - 2 * ((μ ^ 2 / lam : ℝ) : ℂ) * w))) := by
  have hsub : Iio (lam / (2 * μ ^ 2)) ⊆ integrableExpSet id (inverseGaussianMeasure μ lam) := by
    intro u hu
    rw [integrableExpSet_id_inverseGaussianMeasure hμ hlam]
    exact hu.le
  have hEq := TauCeti.eqOn_complexMGF_of_eqOn_mgf isOpen_Iio
    (convex_Iio (lam / (2 * μ ^ 2))) hsub (analyticOnNhd_igComplexMGFExpr hlam)
    (fun t ht ↦ by
      have hpos := one_sub_two_mul_sq_mul_div_pos hlam ht
      have harg : 1 - 2 * ((μ ^ 2 / lam : ℝ) : ℂ) * (t : ℂ) =
          ((1 - 2 * μ ^ 2 * t / lam : ℝ) : ℂ) := by
        push_cast
        ring
      rw [mgf_id_inverseGaussianMeasure hμ hlam ht.le, igComplexMGFExpr, harg,
        Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hpos.le), Complex.ofReal_re]
      norm_cast)
  have hwmem : w ∈ {z : ℂ | z.re ∈ Iio (lam / (2 * μ ^ 2))} := by
    simp only [Set.mem_ofPred_eq, mem_Iio]
    exact hw.trans_lt (div_pos hlam (by positivity))
  simpa only [complexMGF, id_eq, igComplexMGFExpr] using hEq hwmem

/-! ### Exact simulation (Michael-Schucany-Haas) -/

private def mshCand (μ lam y : ℝ) : ℝ :=
  μ + μ ^ 2 * y / (2 * lam) - (μ / (2 * lam)) * √(4 * μ * lam * y + μ ^ 2 * y ^ 2)

private def mshDual (μ lam y : ℝ) : ℝ :=
  μ + μ ^ 2 * y / (2 * lam) + (μ / (2 * lam)) * √(4 * μ * lam * y + μ ^ 2 * y ^ 2)

private def mshSample (μ lam z u : ℝ) : ℝ :=
  let y := z ^ 2
  let x := mshCand μ lam y
  if u ≤ μ / (μ + x) then x else μ ^ 2 / x

private lemma mshCand_mul_mshDual {μ lam y : ℝ} (hlam : 0 < lam) (hy : 0 ≤ y)
    (hμ : 0 < μ) :
    mshCand μ lam y * mshDual μ lam y = μ ^ 2 := by
  have hrad : 0 ≤ 4 * μ * lam * y + μ ^ 2 * y ^ 2 := by positivity
  have hdiff : mshCand μ lam y * mshDual μ lam y =
      (μ + μ ^ 2 * y / (2 * lam)) ^ 2 -
        ((μ / (2 * lam)) * √(4 * μ * lam * y + μ ^ 2 * y ^ 2)) ^ 2 := by
    dsimp only [mshCand, mshDual]
    ring
  rw [hdiff, mul_pow, Real.sq_sqrt hrad]
  field_simp [hlam.ne']
  ring

private lemma mshDual_pos {μ lam y : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hy : 0 ≤ y) :
    0 < mshDual μ lam y := by
  dsimp only [mshDual]
  positivity

private lemma mshCand_pos {μ lam y : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hy : 0 ≤ y) :
    0 < mshCand μ lam y := by
  have hmul : 0 < mshCand μ lam y * mshDual μ lam y := by
    rw [mshCand_mul_mshDual hlam hy hμ]
    positivity
  exact pos_of_mul_pos_left hmul (mshDual_pos hμ hlam hy).le

private lemma mshCand_lt_mu {μ lam y : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hy : 0 < y) :
    mshCand μ lam y < μ := by
  have hsq : (μ ^ 2 * y / (2 * lam)) ^ 2 <
      ((μ / (2 * lam)) * √(4 * μ * lam * y + μ ^ 2 * y ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hdiff : ((μ / (2 * lam)) ^ 2 * (4 * μ * lam * y + μ ^ 2 * y ^ 2)) -
        (μ ^ 2 * y / (2 * lam)) ^ 2 = μ ^ 3 * y / lam := by
      field_simp [hlam.ne']
      ring
    linarith [show 0 < μ ^ 3 * y / lam by positivity]
  have hlt := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  dsimp only [mshCand]
  linarith

private lemma mshDual_eq_div {μ lam y : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hy : 0 ≤ y) :
    μ ^ 2 / mshCand μ lam y = mshDual μ lam y := by
  have hx := (mshCand_pos hμ hlam hy).ne'
  rw [div_eq_iff hx, mul_comm, mshCand_mul_mshDual hlam hy hμ]

private lemma mshCand_add_mshDual {μ lam y : ℝ} :
    mshCand μ lam y + mshDual μ lam y = 2 * μ + μ ^ 2 * y / lam := by
  dsimp only [mshCand, mshDual]
  ring

private lemma sq_mshCand_sub_mu {μ lam y : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hy : 0 ≤ y) :
    lam * (mshCand μ lam y - μ) ^ 2 / (μ ^ 2 * mshCand μ lam y) = y := by
  set x₁ := mshCand μ lam y
  set x₂ := mshDual μ lam y
  have hx₁ : 0 < x₁ := mshCand_pos hμ hlam hy
  have hprod : x₁ * x₂ = μ ^ 2 := mshCand_mul_mshDual hlam hy hμ
  have hsum : x₁ + x₂ = 2 * μ + μ ^ 2 * y / lam := mshCand_add_mshDual
  have hsq : (x₁ - μ) ^ 2 = x₁ * (μ ^ 2 * y / lam) := by
    calc
      (x₁ - μ) ^ 2 = x₁ ^ 2 - 2 * μ * x₁ + x₁ * x₂ := by rw [hprod]; ring
      _ = x₁ * ((x₁ + x₂) - 2 * μ) := by ring
      _ = x₁ * (μ ^ 2 * y / lam) := by rw [hsum]; ring
  rw [hsq]
  field_simp [hμ.ne', hlam.ne', hx₁.ne']

private lemma sq_mshDual_sub_mu {μ lam y : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hy : 0 ≤ y) :
    lam * (mshDual μ lam y - μ) ^ 2 / (μ ^ 2 * mshDual μ lam y) = y := by
  set x₁ := mshCand μ lam y
  set x₂ := mshDual μ lam y
  have hx₂ : 0 < x₂ := mshDual_pos hμ hlam hy
  have hprod : x₁ * x₂ = μ ^ 2 := mshCand_mul_mshDual hlam hy hμ
  have hsum : x₁ + x₂ = 2 * μ + μ ^ 2 * y / lam := mshCand_add_mshDual
  have hsq : (x₂ - μ) ^ 2 = x₂ * (μ ^ 2 * y / lam) := by
    calc
      (x₂ - μ) ^ 2 = x₂ ^ 2 - 2 * μ * x₂ + x₁ * x₂ := by rw [hprod]; ring
      _ = x₂ * ((x₁ + x₂) - 2 * μ) := by ring
      _ = x₂ * (μ ^ 2 * y / lam) := by rw [hsum]; ring
  rw [hsq]
  field_simp [hμ.ne', hlam.ne', hx₂.ne']

private def igPsi (μ lam x : ℝ) : ℝ := √(lam / x) * (x / μ - 1)

private def igPsiDeriv (μ lam x : ℝ) : ℝ := √(lam / x ^ 3) * (μ + x) / (2 * μ)

private lemma igPsi_sq {μ lam x : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    igPsi μ lam x ^ 2 = lam * (x - μ) ^ 2 / (μ ^ 2 * x) := by
  rw [igPsi, mul_pow, Real.sq_sqrt (div_pos hlam hx).le]
  field_simp [hμ.ne', hx.ne']

private lemma mshCand_igPsi_sq {μ lam x : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hx : 0 < x) (hxμ : x ≤ μ) :
    mshCand μ lam (igPsi μ lam x ^ 2) = x := by
  rw [igPsi_sq hμ hlam hx, mshCand]
  have hrad : 4 * μ * lam * (lam * (x - μ) ^ 2 / (μ ^ 2 * x)) +
      μ ^ 2 * (lam * (x - μ) ^ 2 / (μ ^ 2 * x)) ^ 2 =
      (lam * (x + μ) * (μ - x) / (μ * x)) ^ 2 := by
    field_simp [hμ.ne', hx.ne']
    ring
  have hnonneg : 0 ≤ lam * (x + μ) * (μ - x) / (μ * x) := by
    have h1 : 0 ≤ μ - x := sub_nonneg.mpr hxμ
    positivity
  rw [hrad, Real.sqrt_sq hnonneg]
  field_simp [hμ.ne', hlam.ne', hx.ne']
  ring

private lemma mshDual_igPsi_sq {μ lam x : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hx : μ ≤ x) :
    μ ^ 2 / mshCand μ lam (igPsi μ lam x ^ 2) = x := by
  have hx0 : 0 < x := hμ.trans_le hx
  rw [mshDual_eq_div hμ hlam (sq_nonneg _), igPsi_sq hμ hlam hx0, mshDual]
  have hrad : 4 * μ * lam * (lam * (x - μ) ^ 2 / (μ ^ 2 * x)) +
      μ ^ 2 * (lam * (x - μ) ^ 2 / (μ ^ 2 * x)) ^ 2 =
      (lam * (x + μ) * (x - μ) / (μ * x)) ^ 2 := by
    field_simp [hμ.ne', hx0.ne']
    ring
  have hnonneg : 0 ≤ lam * (x + μ) * (x - μ) / (μ * x) := by
    have h1 : 0 ≤ x - μ := sub_nonneg.mpr hx
    positivity
  rw [hrad, Real.sqrt_sq hnonneg]
  field_simp [hμ.ne', hlam.ne', hx0.ne']
  ring

private lemma igPsi_mshCand {μ lam z : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hz : z < 0) :
    igPsi μ lam (mshCand μ lam (z ^ 2)) = z := by
  have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz.ne
  set x := mshCand μ lam (z ^ 2)
  have hx0 : 0 < x := mshCand_pos hμ hlam hz2.le
  have hxμ : x < μ := mshCand_lt_mu hμ hlam hz2
  have hneg : igPsi μ lam x < 0 := by
    rw [igPsi]
    refine mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (div_pos hlam hx0)) ?_
    rw [sub_neg, div_lt_one hμ]
    exact hxμ
  have hsq : igPsi μ lam x ^ 2 = z ^ 2 := by
    rw [igPsi_sq hμ hlam hx0, sq_mshCand_sub_mu hμ hlam hz2.le]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · linarith

private lemma igPsi_mshDual {μ lam z : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hz : 0 < z) :
    igPsi μ lam (μ ^ 2 / mshCand μ lam (z ^ 2)) = z := by
  have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz.ne'
  rw [mshDual_eq_div hμ hlam hz2.le]
  set x := mshDual μ lam (z ^ 2)
  have hx0 : 0 < x := mshDual_pos hμ hlam hz2.le
  have hμx : μ < x := by
    have h1 := mshCand_lt_mu hμ hlam hz2
    have h2 : mshCand μ lam (z ^ 2) * x = μ ^ 2 := mshCand_mul_mshDual hlam hz2.le hμ
    have h3 : 0 < mshCand μ lam (z ^ 2) := mshCand_pos hμ hlam hz2.le
    nlinarith
  have hpos : 0 < igPsi μ lam x := by
    rw [igPsi]
    exact mul_pos (Real.sqrt_pos.mpr (div_pos hlam hx0)) (sub_pos.mpr ((one_lt_div hμ).mpr hμx))
  have hsq : igPsi μ lam x ^ 2 = z ^ 2 := by
    rw [igPsi_sq hμ hlam hx0, sq_mshDual_sub_mu hμ hlam hz2.le]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · linarith

private lemma hasDerivAt_igPsi {μ lam x : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    HasDerivAt (igPsi μ lam) (igPsiDeriv μ lam x) x := by
  have hdiv : HasDerivAt (fun y : ℝ ↦ lam / y) (-(lam / x ^ 2)) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hx.ne').const_mul lam
  have hsq := hdiv.sqrt (div_pos hlam hx).ne'
  have hlin : HasDerivAt (fun y : ℝ ↦ y / μ - 1) (1 / μ) x := by
    simpa using ((hasDerivAt_id x).div_const μ).sub_const 1
  refine (hsq.mul hlin).congr_deriv ?_
  have hrad : lam / x ^ 3 = (lam / x) / x ^ 2 := by field_simp [hx.ne']
  have hsqrt3 : √(lam / x ^ 3) = √(lam / x) / x := by
    rw [hrad, Real.sqrt_div (div_pos hlam hx).le, Real.sqrt_sq hx.le]
  have hsq' : √(lam / x) ^ 2 = lam / x := Real.sq_sqrt (div_pos hlam hx).le
  dsimp only [igPsiDeriv]
  rw [hsqrt3]
  field_simp [hμ.ne', hlam.ne', hx.ne']
  rw [hsq']
  field_simp [hμ.ne', hx.ne']
  ring

private lemma two_mul_igPsiDeriv_mul_gaussianPDFReal {μ lam x : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    2 * igPsiDeriv μ lam x * gaussianPDFReal 0 1 (igPsi μ lam x) * (μ / (μ + x)) =
      inverseGaussianPDFReal μ lam x := by
  rw [gaussianPDFReal_zero_one, inverseGaussianPDFReal_of_pos hμ hlam hx, igPsi_sq hμ hlam hx]
  have hsqrt : √(lam / (2 * π * x ^ 3)) = (√(2 * π))⁻¹ * √(lam / x ^ 3) := by
    have hdiv : lam / (2 * π * x ^ 3) = (lam / x ^ 3) / (2 * π) := by ring
    rw [hdiv, Real.sqrt_div (by positivity), div_eq_mul_inv, mul_comm]
  have hexp : -(lam * (x - μ) ^ 2 / (μ ^ 2 * x) / 2) =
      -(lam * (x - μ) ^ 2) / (2 * μ ^ 2 * x) := by ring
  rw [hsqrt, hexp]
  dsimp only [igPsiDeriv]
  have hμx : μ + x ≠ 0 := by positivity
  field_simp [hμ.ne', hμx]

private lemma image_igPsi_Ioo {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    igPsi μ lam '' Ioo 0 μ = Iio 0 := by
  ext z
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [igPsi]
    refine mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (div_pos hlam hx.1)) ?_
    rw [sub_neg, div_lt_one hμ]
    exact hx.2
  · have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero (ne_of_lt hz)
    refine ⟨mshCand μ lam (z ^ 2), ?_, igPsi_mshCand hμ hlam hz⟩
    exact ⟨mshCand_pos hμ hlam hz2.le, mshCand_lt_mu hμ hlam hz2⟩

private lemma image_igPsi_Ioi {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    igPsi μ lam '' Ioi μ = Ioi 0 := by
  ext z
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [igPsi]
    exact mul_pos (Real.sqrt_pos.mpr (div_pos hlam (hμ.trans hx)))
      (sub_pos.mpr ((one_lt_div hμ).mpr hx))
  · have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero (ne_of_gt hz)
    refine ⟨μ ^ 2 / mshCand μ lam (z ^ 2), ?_, igPsi_mshDual hμ hlam hz⟩
    rw [mem_Ioi, mshDual_eq_div hμ hlam hz2.le]
    have h1 := mshCand_lt_mu hμ hlam hz2
    have h2 := mshCand_mul_mshDual hlam hz2.le hμ
    have h3 := mshCand_pos hμ hlam hz2.le
    nlinarith

private lemma injOn_igPsi_Ioo {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    InjOn (igPsi μ lam) (Ioo 0 μ) := by
  intro x₁ hx₁ x₂ hx₂ h
  have h1 := mshCand_igPsi_sq hμ hlam hx₁.1 hx₁.2.le
  have h2 := mshCand_igPsi_sq hμ hlam hx₂.1 hx₂.2.le
  rw [← h1, ← h2, h]

private lemma injOn_igPsi_Ioi {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    InjOn (igPsi μ lam) (Ioi μ) := by
  intro x₁ hx₁ x₂ hx₂ h
  have h1 := mshDual_igPsi_sq hμ hlam (le_of_lt hx₁)
  have h2 := mshDual_igPsi_sq hμ hlam (le_of_lt hx₂)
  rw [← h1, ← h2, h]

private lemma measurable_mshSample (μ lam : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ mshSample μ lam p.1 p.2) := by
  unfold mshSample mshCand
  refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
  exact measurableSet_le measurable_snd (by fun_prop)

private lemma uniformMeasure_zero_one_set_preimage {A : Set ℝ}
    {p x₁ x₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    uniformMeasure 0 1 {u | (if u ≤ p then x₁ else x₂) ∈ A} =
      ENNReal.ofReal p * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x₁ +
        ENNReal.ofReal (1 - p) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x₂ := by
  have hcdf : cdf (uniformMeasure 0 1) p = p := by
    rw [cdf_uniformMeasure zero_lt_one p, ite_eq_right (not_le.mpr hp0),
      ite_eq_right (not_le.mpr hp1)]
    norm_num
  have hIic : uniformMeasure 0 1 (Iic p) = ENNReal.ofReal p := by
    rw [← ofReal_cdf (uniformMeasure 0 1) p, hcdf]
  have hIoi : uniformMeasure 0 1 (Ioi p) = ENNReal.ofReal (1 - p) := by
    rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, hIic,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp0.le]
  by_cases h1 : x₁ ∈ A <;> by_cases h2 : x₂ ∈ A
  · have hs : {u : ℝ | (if u ≤ p then x₁ else x₂) ∈ A} = univ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; split_ifs <;> assumption
    rw [hs, measure_univ, Set.indicator_of_mem h1, Set.indicator_of_mem h2, mul_one, mul_one,
      ← ENNReal.ofReal_add hp0.le (sub_nonneg.mpr hp1.le)]
    simp
  · have hs : {u : ℝ | (if u ≤ p then x₁ else x₂) ∈ A} = Iic p := by
      ext u; by_cases hu : u ≤ p <;> simp [hu, h1, h2]
    rw [hs, hIic, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, mul_one, mul_zero, add_zero]
  · have hs : {u : ℝ | (if u ≤ p then x₁ else x₂) ∈ A} = Ioi p := by
      ext u; by_cases hu : u ≤ p <;> simp [hu, h1, h2, not_le.mp]
    rw [hs, hIoi, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, mul_zero, zero_add, mul_one]
  · have hs : {u : ℝ | (if u ≤ p then x₁ else x₂) ∈ A} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      split_ifs <;> assumption
    rw [hs, measure_empty, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero,
      mul_zero, add_zero]

private lemma lintegral_Iio_add_Ioi {h : ℝ → ℝ≥0∞} (heven : ∀ z, h (-z) = h z) :
    (∫⁻ z, h z = (∫⁻ z in Iio 0, h z) + (∫⁻ z in Ioi 0, h z)) ∧
      (∫⁻ z in Iio 0, h z = ∫⁻ z in Ioi 0, h z) := by
  have h1 : ∫⁻ z, h z = (∫⁻ z in Iio 0, h z) + (∫⁻ z in Ioi 0, h z) := by
    rw [← lintegral_add_compl h measurableSet_Iio, compl_Iio,
      setLIntegral_congr (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm]
  have h2 : ∫⁻ z in Iio 0, h z = ∫⁻ z in Ioi 0, h z := by
    have him : (fun z : ℝ ↦ -z) '' Ioi 0 = Iio (0 : ℝ) := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; exact neg_lt_zero.mpr hw
      · intro hz; exact ⟨-z, neg_pos.mpr hz, neg_neg z⟩
    rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun z _ ↦ (hasDerivAt_neg z).hasDerivWithinAt) neg_injective.injOn h]
    simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
    exact setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ heven z
  exact ⟨h1, h2⟩

private lemma map_prod_mshSample_eq {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    ((gaussianReal 0 1).prod (uniformMeasure 0 1)).map (fun p ↦ mshSample μ lam p.1 p.2) =
      inverseGaussianMeasure μ lam := by
  ext A hA
  have hmeasF : Measurable (fun p : ℝ × ℝ ↦ mshSample μ lam p.1 p.2) := measurable_mshSample μ lam
  rw [Measure.map_apply hmeasF hA]
  have hS : MeasurableSet ((fun p : ℝ × ℝ ↦ mshSample μ lam p.1 p.2) ⁻¹' A) := hmeasF hA
  rw [Measure.prod_apply hS]
  change (∫⁻ z : ℝ, uniformMeasure 0 1 {u | mshSample μ lam z u ∈ A} ∂gaussianReal 0 1) = _
  have hslice : ∀ z : ℝ,
      uniformMeasure 0 1 {u | mshSample μ lam z u ∈ A} =
        ENNReal.ofReal (μ / (μ + mshCand μ lam (z ^ 2))) *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (mshCand μ lam (z ^ 2)) +
        ENNReal.ofReal (μ / (μ + μ ^ 2 / mshCand μ lam (z ^ 2))) *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (μ ^ 2 / mshCand μ lam (z ^ 2)) := by
    intro z
    have hx₁ : 0 < mshCand μ lam (z ^ 2) := mshCand_pos hμ hlam (sq_nonneg z)
    have hp0 : 0 < μ / (μ + mshCand μ lam (z ^ 2)) := by positivity
    have hp1 : μ / (μ + mshCand μ lam (z ^ 2)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h1p : 1 - μ / (μ + mshCand μ lam (z ^ 2)) =
        μ / (μ + μ ^ 2 / mshCand μ lam (z ^ 2)) := by
      field_simp [hμ.ne', hx₁.ne']
      ring
    simpa only [mshSample, h1p] using uniformMeasure_zero_one_set_preimage hp0 hp1
  simp_rw [hslice]
  let w₁ : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (μ / (μ + mshCand μ lam (z ^ 2))) *
    A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (mshCand μ lam (z ^ 2))
  let w₂ : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (μ / (μ + μ ^ 2 / mshCand μ lam (z ^ 2))) *
    A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (μ ^ 2 / mshCand μ lam (z ^ 2))
  have hm_cand : Measurable (fun z : ℝ ↦ mshCand μ lam (z ^ 2)) := by unfold mshCand; fun_prop
  have hm₁ : Measurable w₁ :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      ((measurable_one.indicator hA).comp hm_cand)
  have hm₂ : Measurable w₂ :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      ((measurable_one.indicator hA).comp (measurable_const.div hm_cand))
  rw [lintegral_add_left hm₁, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  have hgpdf : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ z, g z ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x))) =
        ∫⁻ z, ENNReal.ofReal (gaussianPDFReal 0 1 z) * g z := by
    intro g hg
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
    refine lintegral_congr fun z ↦ ?_
    simp only [Pi.mul_apply, mul_comm]
  rw [hgpdf w₁ hm₁, hgpdf w₂ hm₂]
  have heven₁ : ∀ z, ENNReal.ofReal (gaussianPDFReal 0 1 (-z)) * w₁ (-z) =
      ENNReal.ofReal (gaussianPDFReal 0 1 z) * w₁ z := fun z ↦ by
    simp [w₁, gaussianPDFReal_zero_neg]
  have heven₂ : ∀ z, ENNReal.ofReal (gaussianPDFReal 0 1 (-z)) * w₂ (-z) =
      ENNReal.ofReal (gaussianPDFReal 0 1 z) * w₂ z := fun z ↦ by
    simp [w₂, gaussianPDFReal_zero_neg]
  obtain ⟨hs1, heq1⟩ :=
    lintegral_Iio_add_Ioi (h := fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 1 z) * w₁ z) heven₁
  obtain ⟨hs2, heq2⟩ :=
    lintegral_Iio_add_Ioi (h := fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 1 z) * w₂ z) heven₂
  have ht1 : ∫⁻ z, ENNReal.ofReal (gaussianPDFReal 0 1 z) * w₁ z =
      2 * ∫⁻ z in Iio 0, ENNReal.ofReal (gaussianPDFReal 0 1 z) * w₁ z := by
    rw [hs1, ← heq1, two_mul]
  have ht2 : ∫⁻ z, ENNReal.ofReal (gaussianPDFReal 0 1 z) * w₂ z =
      2 * ∫⁻ z in Ioi 0, ENNReal.ofReal (gaussianPDFReal 0 1 z) * w₂ z := by
    rw [hs2, heq2, two_mul]
  have hm_psi : Measurable (igPsi μ lam) := by unfold igPsi; fun_prop
  have hm_deriv : Measurable (igPsiDeriv μ lam) := by unfold igPsiDeriv; fun_prop
  have hm_int₁ : Measurable fun x : ℝ ↦ ENNReal.ofReal |igPsiDeriv μ lam x| *
      (ENNReal.ofReal (gaussianPDFReal 0 1 (igPsi μ lam x)) * w₁ (igPsi μ lam x)) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm_deriv)).mul
      (((ENNReal.measurable_ofReal.comp (by fun_prop)).comp hm_psi).mul (hm₁.comp hm_psi))
  have hm_int₂ : Measurable fun x : ℝ ↦ ENNReal.ofReal |igPsiDeriv μ lam x| *
      (ENNReal.ofReal (gaussianPDFReal 0 1 (igPsi μ lam x)) * w₂ (igPsi μ lam x)) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm_deriv)).mul
      (((ENNReal.measurable_ofReal.comp (by fun_prop)).comp hm_psi).mul (hm₂.comp hm_psi))
  rw [ht1, ht2, ← image_igPsi_Ioo hμ hlam, ← image_igPsi_Ioi hμ hlam,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun x hx ↦ (hasDerivAt_igPsi hμ hlam hx.1).hasDerivWithinAt) (injOn_igPsi_Ioo hμ hlam),
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun x hx ↦ (hasDerivAt_igPsi hμ hlam (hμ.trans hx)).hasDerivWithinAt)
      (injOn_igPsi_Ioi hμ hlam),
    ← lintegral_const_mul _ hm_int₁, ← lintegral_const_mul _ hm_int₂]
  have hL : ∫⁻ x in Ioo 0 μ, 2 * (ENNReal.ofReal |igPsiDeriv μ lam x| *
        (ENNReal.ofReal (gaussianPDFReal 0 1 (igPsi μ lam x)) * w₁ (igPsi μ lam x))) =
      ∫⁻ x in Ioo 0 μ, inverseGaussianPDF μ lam x * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hpsi : mshCand μ lam (igPsi μ lam x ^ 2) = x :=
      mshCand_igPsi_sq hμ hlam hx.1 hx.2.le
    have hderiv_pos : 0 ≤ igPsiDeriv μ lam x := by unfold igPsiDeriv; positivity [hx.1]
    have hpdf_eq := two_mul_igPsiDeriv_mul_gaussianPDFReal hμ hlam hx.1
    rw [abs_of_nonneg hderiv_pos]
    dsimp only [w₁]
    rw [hpsi, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hderiv_pos),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hderiv_pos)
        (gaussianPDFReal_nonneg 0 1 _)),
      hpdf_eq, inverseGaussianPDF_eq_ofReal]
  have hR : ∫⁻ x in Ioi μ, 2 * (ENNReal.ofReal |igPsiDeriv μ lam x| *
        (ENNReal.ofReal (gaussianPDFReal 0 1 (igPsi μ lam x)) * w₂ (igPsi μ lam x))) =
      ∫⁻ x in Ioi μ, inverseGaussianPDF μ lam x * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hμ.trans hx
    have hpsi : μ ^ 2 / mshCand μ lam (igPsi μ lam x ^ 2) = x :=
      mshDual_igPsi_sq hμ hlam hx.le
    have hderiv_pos : 0 ≤ igPsiDeriv μ lam x := by unfold igPsiDeriv; positivity [hx0]
    have hpdf_eq := two_mul_igPsiDeriv_mul_gaussianPDFReal hμ hlam hx0
    rw [abs_of_nonneg hderiv_pos]
    dsimp only [w₂]
    rw [hpsi, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hderiv_pos),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hderiv_pos)
        (gaussianPDFReal_nonneg 0 1 _)),
      hpdf_eq, inverseGaussianPDF_eq_ofReal]
  have hIoc_union : Ioc (0 : ℝ) μ ∪ Ioi μ = Ioi 0 := by
    ext x; simp only [mem_union, mem_Ioc, mem_Ioi]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h1 ↦ hμ.trans h1),
      fun hx ↦ le_or_gt x μ |>.imp (fun hle ↦ ⟨hx, hle⟩) id⟩
  rw [hL, setLIntegral_congr Ioo_ae_eq_Ioc, hR,
    ← lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, hIoc_union]
  have hcompl : ∫⁻ x in (Ioi 0)ᶜ, inverseGaussianPDF μ lam x *
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ ?_
    rw [mem_compl_iff, mem_Ioi, not_lt] at hx
    simp [inverseGaussianPDF_of_nonpos hx]
  have htot := lintegral_add_compl (μ := volume) (fun x ↦ inverseGaussianPDF μ lam x *
    A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) (s := Ioi (0 : ℝ)) measurableSet_Ioi
  rw [hcompl, add_zero] at htot
  rw [htot, inverseGaussianMeasure_eq_withDensity, withDensity_apply _ hA,
    ← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A <;> simp [hx]

/-- **Michael-Schucany-Haas exact sampling theorem.** Given independent `ξ ~ N(0, 1)` and
`η ~ Uniform(0, 1)`, the candidate `X` from `Y = ξ^2` accepted with probability `μ / (μ + X)`
(or `μ^2 / X` otherwise) has law `IG(μ, λ)`. -/
theorem hasLaw_michaelSchucanyHaas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) {ξ η : Ω → ℝ} (hind : ξ ⟂ᵢ[P] η)
    (hξ : HasLaw ξ (gaussianReal 0 1) P) (hη : HasLaw η (uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦
      let y := ξ ω ^ 2
      let x := μ + μ ^ 2 * y / (2 * lam) - (μ / (2 * lam)) * √(4 * μ * lam * y + μ ^ 2 * y ^ 2)
      if η ω ≤ μ / (μ + x) then x else μ ^ 2 / x)
      (inverseGaussianMeasure μ lam) P := by
  have _ : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hpair : AEMeasurable (fun ω ↦ (ξ ω, η ω)) P := hξ.aemeasurable.prodMk hη.aemeasurable
  have hF : Measurable (fun p : ℝ × ℝ ↦ mshSample μ lam p.1 p.2) := measurable_mshSample μ lam
  refine ⟨hF.comp_aemeasurable hpair, ?_⟩
  change P.map ((fun p : ℝ × ℝ ↦ mshSample μ lam p.1 p.2) ∘ fun ω ↦ (ξ ω, η ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hpair,
    hind.map_prod_eq_prod_map_map hξ.aemeasurable hη.aemeasurable, hξ.map_eq, hη.map_eq,
    map_prod_mshSample_eq hμ hlam]

/-- Variant of `hasLaw_michaelSchucanyHaas` when `η` is uniform on `(0, 1)` in the sense of
`MeasureTheory.pdf.IsUniform η (Set.Ioo 0 1) P volume`. -/
theorem hasLaw_michaelSchucanyHaas_of_isUniform_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) {ξ η : Ω → ℝ}
    (hind : ξ ⟂ᵢ[P] η) (hξ : HasLaw ξ (gaussianReal 0 1) P)
    (hη : pdf.IsUniform η (Set.Ioo 0 1) P volume) :
    HasLaw (fun ω ↦
      let y := ξ ω ^ 2
      let x := μ + μ ^ 2 * y / (2 * lam) - (μ / (2 * lam)) * √(4 * μ * lam * y + μ ^ 2 * y ^ 2)
      if η ω ≤ μ / (μ + x) then x else μ ^ 2 / x)
      (inverseGaussianMeasure μ lam) P := by
  have hcond : ProbabilityTheory.cond volume (Ioo (0 : ℝ) 1) = uniformMeasure 0 1 := by
    rw [ProbabilityTheory.cond, Real.volume_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      uniformMeasure_eq_smul]
  have hη' : HasLaw η (ProbabilityTheory.cond volume (Ioo (0 : ℝ) 1)) P := hη
  exact hasLaw_michaelSchucanyHaas hμ hlam hind hξ (hcond ▸ hη')

/-! ### Riccati nonlinearity and quadratic root -/

/-- The affine Volterra Riccati nonlinearity `F(u) = w + e^u - 1`. -/
@[expose, nolint defsWithUnderscore]
def riccatiF (w u : ℂ) : ℂ := w + Complex.exp u - 1

/-- Unfolding lemma for `riccatiF`. -/
theorem riccatiF_def (w u : ℂ) : riccatiF w u = w + Complex.exp u - 1 := rfl

/-- Second-order Taylor approximation bound for `riccatiF` on the closed unit disc. -/
theorem riccatiF_taylor_bound (w : ℂ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖riccatiF w u - (w + u + u ^ 2 / 2)‖ ≤ Real.exp 1 * ‖u‖ ^ 3 := by
  have hsum : (∑ m ∈ Finset.range 3, u ^ m / m.factorial) = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hdiff : riccatiF w u - (w + u + u ^ 2 / 2) =
      Complex.exp u - ∑ m ∈ Finset.range 3, u ^ m / m.factorial := by
    rw [hsum, riccatiF_def]
    ring
  rw [hdiff]
  calc
    ‖Complex.exp u - ∑ m ∈ Finset.range 3, u ^ m / m.factorial‖
        ≤ ‖u‖ ^ 3 * Real.exp ‖u‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp u 3
    _ ≤ ‖u‖ ^ 3 * Real.exp 1 := by gcongr
    _ = Real.exp 1 * ‖u‖ ^ 3 := mul_comm _ _

/-- Tighter second-order Taylor approximation bound for `riccatiF` with factor `(2 / 9)`. -/
theorem riccatiF_taylor_bound_sharp (w : ℂ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖riccatiF w u - (w + u + u ^ 2 / 2)‖ ≤ (2 / 9 : ℝ) * ‖u‖ ^ 3 := by
  have hsum : (∑ m ∈ Finset.range 3, u ^ m / m.factorial) = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hdiff : riccatiF w u - (w + u + u ^ 2 / 2) =
      Complex.exp u - ∑ m ∈ Finset.range 3, u ^ m / m.factorial := by
    rw [hsum, riccatiF_def]
    ring
  rw [hdiff]
  have hb := Complex.exp_bound hu (n := 3) (by decide)
  norm_num [Nat.factorial] at hb
  linarith

/-- Nonpositive-real-part root of the quadratic approximation `(k₀ / 2) z^2 - (1 - k₀) z + w k₀`.
-/
@[expose, nolint defsWithUnderscore]
def igQuadraticRoot (k₀ : ℝ) (w : ℂ) : ℂ :=
  ((1 - k₀) / k₀ : ℂ) * (1 - Complex.sqrt (1 - 2 * ((k₀ / (1 - k₀)) ^ 2 : ℂ) * w))

/-- Unfolding lemma for `igQuadraticRoot`. -/
theorem igQuadraticRoot_def (k₀ : ℝ) (w : ℂ) :
    igQuadraticRoot k₀ w =
      ((1 - k₀) / k₀ : ℂ) * (1 - Complex.sqrt (1 - 2 * ((k₀ / (1 - k₀)) ^ 2 : ℂ) * w)) := rfl

/-- When `0 < k₀ < 1` and `w.re ≤ 0`, `igQuadraticRoot k₀ w` has nonpositive real part. -/
theorem igQuadraticRoot_re_nonpos {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₁ : k₀ < 1)
    {w : ℂ} (hw : w.re ≤ 0) : (igQuadraticRoot k₀ w).re ≤ 0 := by
  set c : ℝ := (k₀ / (1 - k₀)) ^ 2
  have hc : 0 ≤ c := by positivity
  set u : ℂ := 1 - 2 * ((k₀ / (1 - k₀)) ^ 2 : ℂ) * w
  have hu_re : 1 ≤ u.re := by
    have hcast : 2 * ((k₀ / (1 - k₀)) ^ 2 : ℂ) = ((2 * c : ℝ) : ℂ) := by
      dsimp only [c]
      push_cast
      rfl
    have hure : u.re = 1 - 2 * c * w.re := by
      dsimp only [u]
      rw [hcast, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul]
    rw [hure]
    nlinarith
  have hsqrt_re : 1 ≤ (Complex.sqrt u).re := by
    have hre_eq : (Complex.sqrt u).re = √((‖u‖ + u.re) / 2) := by
      rw [Complex.sqrt_eq_real_add_ite]
      split_ifs <;> simp
    rw [hre_eq]
    have hnorm : u.re ≤ ‖u‖ := Complex.re_le_norm u
    exact Real.one_le_sqrt.mpr (by linarith)
  have ha : 0 ≤ (1 - k₀) / k₀ := div_nonneg (sub_nonneg.mpr hk₁.le) hk₀.le
  rw [igQuadraticRoot_def]
  have hrew : (((1 - k₀) / k₀ : ℂ) * (1 - Complex.sqrt u)).re =
      ((1 - k₀) / k₀) * (1 - (Complex.sqrt u).re) := by
    have hcast : ((1 - k₀) / k₀ : ℂ) = (((1 - k₀) / k₀ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
  rw [hrew]
  exact mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hsqrt_re)

/-- When `0 < k₀ < 1`, `igQuadraticRoot k₀ w` solves `(k₀ / 2) z^2 - (1 - k₀) z + w k₀ = 0`. -/
theorem igQuadraticRoot_eq_zero {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₁ : k₀ < 1) (w : ℂ) :
    (k₀ / 2 : ℂ) * (igQuadraticRoot k₀ w) ^ 2 - (1 - k₀ : ℂ) * igQuadraticRoot k₀ w +
      w * k₀ = 0 := by
  have hk0c : (k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₀.ne'
  have h1kc : (1 - (k₀ : ℂ)) ≠ 0 := by
    have : 1 - k₀ ≠ 0 := sub_ne_zero.mpr hk₁.ne'
    exact_mod_cast this
  set u : ℂ := 1 - 2 * ((k₀ / (1 - k₀)) ^ 2 : ℂ) * w
  have hsq : Complex.sqrt u ^ 2 = u := by simp [Complex.sqrt]
  rw [igQuadraticRoot_def]
  calc
    (k₀ / 2 : ℂ) * (((1 - k₀) / k₀ : ℂ) * (1 - Complex.sqrt u)) ^ 2 -
        (1 - k₀ : ℂ) * (((1 - k₀) / k₀ : ℂ) * (1 - Complex.sqrt u)) + w * k₀
        = (1 - (k₀ : ℂ)) ^ 2 / (2 * k₀) * (Complex.sqrt u ^ 2 - 1) + w * k₀ := by
          field_simp [hk0c, h1kc]
          ring
    _ = (1 - (k₀ : ℂ)) ^ 2 / (2 * k₀) * (-2 * ((k₀ / (1 - k₀)) ^ 2 : ℂ) * w) + w * k₀ := by
          rw [hsq]
          dsimp only [u]
          ring
    _ = 0 := by
          field_simp [hk0c, h1kc]
          ring

/-- Complete characterization of `igQuadraticRoot`: nonpositive real part, root of the
quadratic equation, and identification with the Inverse Gaussian complex MGF. -/
theorem igQuadraticRoot_satisfies {k₀ α : ℝ} (hk₀ : 0 < k₀) (hk₁ : k₀ < 1) (hα : 0 < α)
    {w : ℂ} (hw : w.re ≤ 0) :
    let z := ((1 - k₀) / k₀ : ℂ) *
      (1 - Complex.sqrt (1 - 2 * ((k₀ / (1 - k₀)) ^ 2 : ℂ) * w))
    z.re ≤ 0 ∧ (k₀ / 2 : ℂ) * z ^ 2 - (1 - k₀ : ℂ) * z + w * k₀ = 0 ∧
      Complex.exp (z * (α / k₀ : ℂ)) =
        ∫ x : ℝ, Complex.exp (w * (x : ℂ))
          ∂(inverseGaussianMeasure (α / (1 - k₀)) ((α / k₀) ^ 2)) := by
  refine ⟨igQuadraticRoot_re_nonpos hk₀ hk₁ hw, igQuadraticRoot_eq_zero hk₀ hk₁ w, ?_⟩
  have hμ : 0 < α / (1 - k₀) := div_pos hα (sub_pos.mpr hk₁)
  have hlam : 0 < (α / k₀) ^ 2 := pow_pos (div_pos hα hk₀) 2
  rw [complexMGF_id_ig_eq hμ hlam hw]
  congr 1
  have h1k : 1 - k₀ ≠ 0 := sub_ne_zero.mpr hk₁.ne'
  have h1 : (((α / k₀) ^ 2 / (α / (1 - k₀)) : ℝ) : ℂ) =
      ((1 - k₀) / k₀ : ℂ) * (α / k₀ : ℂ) := by
    push_cast
    field_simp [hα.ne', hk₀.ne', h1k]
  have h2 : (((α / (1 - k₀)) ^ 2 / (α / k₀) ^ 2 : ℝ) : ℂ) = ((k₀ / (1 - k₀)) ^ 2 : ℂ) := by
    push_cast
    field_simp [hα.ne', hk₀.ne', h1k]
  rw [h1, h2]
  ring

end Papers.arxiv_2511_13554
