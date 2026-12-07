module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Giacomo Dimarco, Federica
   Ferrarese, Lorenzo Pareschi, "Robust feedback control of collisional plasma dynamics in
   presence of uncertainties", arXiv:2505.19992 (v2), https://arxiv.org/abs/2505.19992. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2505_19992.VlasovBGKModel

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Poisson Field Coupling and Gauss–Legendre Stochastic Collocation

Formalization of the Poisson field relation (`\eqref{eq:Poisson}`), the stochastic collocation
framework in Section 2.2 (`\label{sec:num_methods}`), and the spectral collocation accuracy
diagnostic (`\eqref{eq:error}`) from Albi, Dimarco, Ferrarese, and Pareschi
(`arXiv:2505.19992v2`):

1. **Electrostatic Poisson coupling**: continuous potential/field relation `E = -∇_x φ` and
   `-Δ_x φ = ρ - 1`, proving Gauss's divergence law `div E = ρ - 1`.
2. **Uncertainty moments and stochastic collocation**: continuous expectation `𝔼[φ]` and
   variance `σ²[φ]` bridged to `ProbabilityTheory.variance`, finite collocation sums
   `scExpectation` / `scVariance` (`\ref{alg:MC_2}`) realized via discrete probability measure
   `scMeasure`, and second-moment variance identities.
3. **Gauss–Legendre collocation and spectral convergence**: exact polynomial integration up to
   degree `2 M + 1` (and variance up to degree `M`), geometric Bernstein-ellipse convergence
   `|𝔼[f(Z)] - E_{N_z}[f]| ≤ C * ρ ^ (-2 * N_z)`, and supremum collocation error `err_{N_z}(T)`.

## Main declarations

* `Papers.«arxiv-2505.19992».IsPoissonPotential`,
  `Papers.«arxiv-2505.19992».poisson_divergence_eq`
* `Papers.«arxiv-2505.19992».uncertaintyExpectation`,
  `Papers.«arxiv-2505.19992».uncertaintyVariance`,
  `Papers.«arxiv-2505.19992».uncertaintyVariance_eq_variance`
* `Papers.«arxiv-2505.19992».scExpectation`, `Papers.«arxiv-2505.19992».scVariance`,
  `Papers.«arxiv-2505.19992».scMeasure`,
  `Papers.«arxiv-2505.19992».gaussLegendreCollocationExpectation`,
  `Papers.«arxiv-2505.19992».abs_integral_sub_gaussLegendre_le_bernsteinEllipse`,
  `Papers.«arxiv-2505.19992».abs_expectation_sub_gaussLegendre_le_of_isUniform`,
  `Papers.«arxiv-2505.19992».scCollocationInfError`

## Source correspondence

* `ADFP.tex` (`arXiv:2505.19992v2`):
  `\eqref{eq:Poisson}` (`\label{sec:problem_setting}`), `\label{sec:num_methods}`
  (`\eqref{eq:mean}`–`\eqref{eq:var}`, `\ref{alg:MC_2}`), and `\eqref{eq:error}`
  (`\label{app:gauss_legendre}`).
-/

public section

namespace Papers.arxiv_2505_19992

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Polynomial

local notation "Ed2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Electrostatic Poisson coupling -/

section PoissonCoupling

/-- Continuous 2D electrostatic Poisson system: `φ` is differentiable with differentiable
coordinate partials, `E = -∇_x φ`, and `-Δ_x φ = ρ - 1` (with unit normalized ion background). -/
def IsPoissonPotential (φ : Ed2 → ℝ) (E : Ed2 → Ed2) (ρ : Ed2 → ℝ) : Prop :=
  (∀ x : Ed2, DifferentiableAt ℝ φ x) ∧
    (∀ x : Ed2, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x) ∧
    (∀ x w : Ed2, inner ℝ (E x) w = -fderiv ℝ φ x w) ∧
    (∀ x : Ed2,
      -(∑ i : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)) = ρ x - 1)

lemma isPoissonPotential_def (φ : Ed2 → ℝ) (E : Ed2 → Ed2) (ρ : Ed2 → ℝ) :
    IsPoissonPotential φ E ρ =
      ((∀ x : Ed2, DifferentiableAt ℝ φ x) ∧
        (∀ x : Ed2, ∀ i : Fin 2,
          DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x) ∧
        (∀ x w : Ed2, inner ℝ (E x) w = -fderiv ℝ φ x w) ∧
        (∀ x : Ed2,
          -(∑ i : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1)) = ρ x - 1)) := by rfl

/-- Gauss's divergence law derived from `IsPoissonPotential`: when `E` is differentiable at `x`,
`div E x = ρ x - 1`. -/
theorem poisson_divergence_eq {φ : Ed2 → ℝ} {E : Ed2 → Ed2} {ρ : Ed2 → ℝ}
    (hP : IsPoissonPotential φ E ρ) {x : Ed2} (hE : DifferentiableAt ℝ E x) :
    ∑ i : Fin 2, inner ℝ (fderiv ℝ E x (EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1) = ρ x - 1 := by
  have heq : ∀ i : Fin 2,
      inner ℝ (fderiv ℝ E x (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) =
        -fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) := by
    intro i
    let e : Ed2 := EuclideanSpace.single i 1
    let L : Ed2 →L[ℝ] ℝ := innerSL ℝ e
    have hfun : (fun y : Ed2 ↦ fderiv ℝ φ y e) = fun y ↦ -(L (E y)) := by
      funext y
      have h1 := hP.2.2.1 y e
      have hL : L (E y) = inner ℝ e (E y) := rfl
      rw [hL, real_inner_comm]
      linarith
    have hderiv : HasFDerivAt (fun y : Ed2 ↦ L (E y)) (L.comp (fderiv ℝ E x)) x :=
      L.hasFDerivAt.comp x hE.hasFDerivAt
    have hderiv_neg :
        HasFDerivAt (fun y : Ed2 ↦ -(L (E y))) (-(L.comp (fderiv ℝ E x))) x :=
      hderiv.neg
    rw [← hfun] at hderiv_neg
    have hfd := congrArg (fun T : Ed2 →L[ℝ] ℝ ↦ T e) hderiv_neg.fderiv
    have hLapply : L ((fderiv ℝ E x) e) = inner ℝ e ((fderiv ℝ E x) e) := rfl
    simp only [neg_apply, ContinuousLinearMap.comp_apply, hLapply] at hfd
    rw [real_inner_comm] at hfd
    change inner ℝ ((fderiv ℝ E x) e) e = -(fderiv ℝ (fun y ↦ fderiv ℝ φ y e) x) e
    linarith
  calc
    ∑ i : Fin 2, inner ℝ (fderiv ℝ E x (EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1)
        = ∑ i : Fin 2,
            (-fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
              (EuclideanSpace.single i 1)) := Finset.sum_congr rfl fun i _ ↦ heq i
    _ = -(∑ i : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) := by simp [Finset.sum_neg_distrib]
    _ = ρ x - 1 := hP.2.2.2 x

end PoissonCoupling

/-! ### 2. Uncertainty moments and stochastic collocation -/

section CollocationStatistics

/-- Continuous uncertainty-space expectation `𝔼[φ]` with respect to a measure `μ`. -/
noncomputable def uncertaintyExpectation {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    (φ : Ωz → ℝ) : ℝ :=
  statOperator μ φ

lemma uncertaintyExpectation_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    (φ : Ωz → ℝ) :
    uncertaintyExpectation μ φ = statOperator μ φ := by rfl

/-- Continuous uncertainty-space variance `σ²[φ]` with respect to a measure `μ`. -/
noncomputable def uncertaintyVariance {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    (φ : Ωz → ℝ) : ℝ :=
  ∫ z, (φ z - uncertaintyExpectation μ φ) ^ 2 ∂μ

lemma uncertaintyVariance_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz) (φ : Ωz → ℝ) :
    uncertaintyVariance μ φ = ∫ z, (φ z - uncertaintyExpectation μ φ) ^ 2 ∂μ := by rfl

/-- Nonnegativity of `uncertaintyVariance μ φ`. -/
theorem uncertaintyVariance_nonneg {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    (φ : Ωz → ℝ) : 0 ≤ uncertaintyVariance μ φ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Exact agreement between `uncertaintyVariance μ φ` and Mathlib's `Var[φ; μ]` when `φ` is
`AEMeasurable`. -/
theorem uncertaintyVariance_eq_variance {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {φ : Ωz → ℝ} (hφ : AEMeasurable φ μ) :
    uncertaintyVariance μ φ = Var[φ; μ] := by
  rw [uncertaintyVariance_def, uncertaintyExpectation_def, statOperator_def,
    variance_eq_integral hφ]

/-- Second-moment decomposition `σ²[φ] = 𝔼[φ²] - 𝔼[φ]²` for `L²` observables on a probability
space. -/
theorem uncertaintyVariance_eq_second_moment_sub_sq {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) [IsProbabilityMeasure μ] {φ : Ωz → ℝ} (hφ : MemLp φ 2 μ) :
    uncertaintyVariance μ φ = (∫ z, φ z ^ 2 ∂μ) - (uncertaintyExpectation μ φ) ^ 2 := by
  rw [uncertaintyVariance_eq_variance μ hφ.aemeasurable, variance_eq_sub hφ,
    uncertaintyExpectation_def, statOperator_def]
  rfl

/-- Discrete stochastic collocation expectation `E_{N_z}[q] = ∑ k, w k * q k`. -/
def scExpectation {Nz : ℕ} (w q : Fin Nz → ℝ) : ℝ :=
  ∑ k : Fin Nz, w k * q k

lemma scExpectation_def {Nz : ℕ} (w q : Fin Nz → ℝ) :
    scExpectation w q = ∑ k : Fin Nz, w k * q k := by rfl

/-- Discrete stochastic collocation variance `σ²_{N_z}[q] = ∑ k, w k * (q k - E_{N_z}[q])^2`. -/
def scVariance {Nz : ℕ} (w q : Fin Nz → ℝ) : ℝ :=
  ∑ k : Fin Nz, w k * (q k - scExpectation w q) ^ 2

lemma scVariance_def {Nz : ℕ} (w q : Fin Nz → ℝ) :
    scVariance w q = ∑ k : Fin Nz, w k * (q k - scExpectation w q) ^ 2 := by rfl

@[simp]
lemma scExpectation_add {Nz : ℕ} (w q₁ q₂ : Fin Nz → ℝ) :
    scExpectation w (fun k ↦ q₁ k + q₂ k) = scExpectation w q₁ + scExpectation w q₂ := by
  simp only [scExpectation_def, mul_add, Finset.sum_add_distrib]

@[simp]
lemma scExpectation_const_mul {Nz : ℕ} (w : Fin Nz → ℝ) (c : ℝ) (q : Fin Nz → ℝ) :
    scExpectation w (fun k ↦ c * q k) = c * scExpectation w q := by
  simp only [scExpectation_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

@[simp]
lemma scExpectation_const {Nz : ℕ} {w : Fin Nz → ℝ} (hw : ∑ k : Fin Nz, w k = 1) (c : ℝ) :
    scExpectation w (fun _ ↦ c) = c := by
  simp only [scExpectation_def, ← Finset.sum_mul, hw, one_mul]

lemma scVariance_nonneg {Nz : ℕ} {w : Fin Nz → ℝ} (hw : ∀ k, 0 ≤ w k) (q : Fin Nz → ℝ) :
    0 ≤ scVariance w q :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)

/-- Algebraic expansion of the collocation variance:
`σ²_{N_z}[q] = E_{N_z}[q²] - (E_{N_z}[q])²` whenever `∑ k, w k = 1`. -/
theorem scVariance_eq_sum_sq_sub_sq {Nz : ℕ} {w : Fin Nz → ℝ} (hw : ∑ k : Fin Nz, w k = 1)
    (q : Fin Nz → ℝ) :
    scVariance w q = scExpectation w (fun k ↦ q k ^ 2) - (scExpectation w q) ^ 2 := by
  set m := scExpectation w q
  have h1 : ∀ k : Fin Nz, w k * (q k - m) ^ 2 =
      w k * q k ^ 2 - (2 * m) * (w k * q k) + m ^ 2 * w k := fun k ↦ by ring
  rw [scVariance_def, Finset.sum_congr rfl fun k _ ↦ h1 k,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw]
  have h2 : ∑ k : Fin Nz, w k * q k ^ 2 = scExpectation w (fun k ↦ q k ^ 2) := by rfl
  have h3 : ∑ k : Fin Nz, w k * q k = m := by rfl
  rw [h2, h3]
  ring

/-- Discrete probability measure `Measure.sum (fun k ↦ w k • δ_{z k})` induced by nonnegative
collocation weights `w` on `Ωz`. -/
noncomputable def scMeasure {Ωz : Type*} [MeasurableSpace Ωz] {Nz : ℕ}
    (w : Fin Nz → ℝ) (z : Fin Nz → Ωz) : Measure Ωz :=
  Measure.sum fun k : Fin Nz ↦ ENNReal.ofReal (w k) • Measure.dirac (z k)

lemma scMeasure_def {Ωz : Type*} [MeasurableSpace Ωz] {Nz : ℕ}
    (w : Fin Nz → ℝ) (z : Fin Nz → Ωz) :
    scMeasure w z = Measure.sum fun k : Fin Nz ↦ ENNReal.ofReal (w k) • Measure.dirac (z k) := by
  rfl

/-- When `w k ≥ 0` and `∑ k, w k = 1`, `scMeasure w z` is a probability measure. -/
theorem isProbabilityMeasure_scMeasure {Ωz : Type*} [MeasurableSpace Ωz] {Nz : ℕ}
    {w : Fin Nz → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k : Fin Nz, w k = 1) (z : Fin Nz → Ωz) :
    IsProbabilityMeasure (scMeasure w z) := by
  rw [scMeasure_def]
  exact HasSum.isProbabilityMeasure_sum_dirac hw0 (hw1 ▸ hasSum_fintype w)

/-- Every real observable belongs to `L^p(scMeasure w z)` when singletons in `Ωz` are measurable. -/
theorem memLp_scMeasure {Ωz : Type*} [MeasurableSpace Ωz] [MeasurableSingletonClass Ωz]
    {Nz : ℕ} (w : Fin Nz → ℝ) (z : Fin Nz → Ωz) (p : ℝ≥0∞) (φ : Ωz → ℝ) :
    MemLp φ p (scMeasure w z) := by
  classical
  rw [scMeasure_def, Measure.sum_fintype]
  have hsum : ∀ s : Finset (Fin Nz),
      MemLp φ p (∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac (z k)) := by
    intro s
    refine Finset.induction_on s ?_ fun k s hk ih ↦ ?_
    · simp
    · rw [Finset.sum_insert hk]
      exact ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih
  exact hsum Finset.univ

/-- Every observable is integrable against `scMeasure w z`. -/
theorem integrable_scMeasure {Ωz : Type*} [MeasurableSpace Ωz] [MeasurableSingletonClass Ωz]
    {Nz : ℕ} (w : Fin Nz → ℝ) (z : Fin Nz → Ωz) (φ : Ωz → ℝ) :
    Integrable φ (scMeasure w z) := by
  rw [scMeasure_def]
  exact integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) (hasSum_fintype _).summable

/-- Exact identification of `scExpectation w (fun k ↦ φ (z k))` with
`statOperator (scMeasure w z) φ` for nonnegative weights `w`. -/
theorem scExpectation_eq_statOperator {Ωz : Type*} [MeasurableSpace Ωz]
    [MeasurableSingletonClass Ωz] {Nz : ℕ} {w : Fin Nz → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (z : Fin Nz → Ωz) (φ : Ωz → ℝ) :
    scExpectation w (fun k ↦ φ (z k)) = statOperator (scMeasure w z) φ := by
  rw [statOperator_def, scMeasure_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
    tsum_fintype, scExpectation_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_ofReal (hw0 k), smul_eq_mul]

/-- Exact identification of `scVariance` with `uncertaintyVariance (scMeasure w z)` for
nonnegative weights `w`. -/
theorem scVariance_eq_uncertaintyVariance {Ωz : Type*} [MeasurableSpace Ωz]
    [MeasurableSingletonClass Ωz] {Nz : ℕ} {w : Fin Nz → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (z : Fin Nz → Ωz) (φ : Ωz → ℝ) :
    scVariance w (fun k ↦ φ (z k)) = uncertaintyVariance (scMeasure w z) φ := by
  rw [uncertaintyVariance_def, scVariance_def, ← statOperator_def,
    ← scExpectation_eq_statOperator hw0 z
      (fun x ↦ (φ x - uncertaintyExpectation (scMeasure w z) φ) ^ 2)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [uncertaintyExpectation_def, ← scExpectation_eq_statOperator hw0 z φ]

end CollocationStatistics

/-! ### 3. Gauss–Legendre collocation and spectral convergence -/

section GaussLegendreConvergence

/-- `(M + 1)`-point Gauss–Legendre collocation expectation on `[0, 1]`, instantiated from
`Quadrature.gaussLegendreUnitRule M`. -/
noncomputable def gaussLegendreCollocationExpectation (M : ℕ) (f : ℝ → ℝ) : ℝ :=
  (Quadrature.gaussLegendreUnitRule M).eval f

lemma gaussLegendreCollocationExpectation_def (M : ℕ) (f : ℝ → ℝ) :
    gaussLegendreCollocationExpectation M f = (Quadrature.gaussLegendreUnitRule M).eval f := by rfl

theorem gaussLegendreCollocationExpectation_eq_scExpectation (M : ℕ) (f : ℝ → ℝ) :
    gaussLegendreCollocationExpectation M f =
      scExpectation (Quadrature.gaussLegendreUnitRule M).weights
        (fun k ↦ f ((Quadrature.gaussLegendreUnitRule M).nodes k)) := by
  rw [gaussLegendreCollocationExpectation_def, Quadrature.UnitRule.eval_apply, scExpectation_def]
  simp_rw [smul_eq_mul]

/-- Exactness of `(M + 1)`-point Gauss–Legendre collocation on `[0, 1]` for polynomials of degree
at most `2 * M + 1`. -/
theorem gaussLegendreCollocation_exact_poly (M : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * M + 1) :
    gaussLegendreCollocationExpectation M (fun t ↦ p.eval t) = ∫ t in (0 : ℝ)..1, p.eval t :=
  Quadrature.isExactOfDegree_gaussLegendreUnitRule M p hp

/-- Exactness of `(M + 1)`-point Gauss–Legendre collocation variance on `[0, 1]` for polynomials
of degree at most `M`. -/
theorem gaussLegendreCollocation_exact_variance_poly (M : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ M) :
    scVariance (Quadrature.gaussLegendreUnitRule M).weights
        (fun k ↦ p.eval ((Quadrature.gaussLegendreUnitRule M).nodes k)) =
      (∫ t in (0 : ℝ)..1, p.eval t ^ 2) - (∫ t in (0 : ℝ)..1, p.eval t) ^ 2 := by
  have hw1 : ∑ k : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights k = 1 :=
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).sum_weights
  have hp_sq_deg : (p ^ 2).natDegree ≤ 2 * M + 1 := by
    calc (p ^ 2).natDegree ≤ 2 * p.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 * M := by omega
      _ ≤ 2 * M + 1 := by omega
  have h1 := gaussLegendreCollocation_exact_poly M (hp.trans (by omega))
  have h2 := gaussLegendreCollocation_exact_poly M hp_sq_deg
  rw [gaussLegendreCollocationExpectation_eq_scExpectation] at h1 h2
  simp only [Polynomial.eval_pow] at h2
  rw [scVariance_eq_sum_sq_sub_sq hw1, h2, h1]

private noncomputable def affineUnitToSymm (t : ℝ) : ℝ := 2 * t - 1

private noncomputable def affineSymmToUnit (x : ℝ) : ℝ := (x + 1) / 2

private lemma affineUnitToSymm_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    affineUnitToSymm t ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold affineUnitToSymm
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma affineSymmToUnit_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    affineSymmToUnit x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold affineSymmToUnit
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private noncomputable def liftUnitContinuousMapToSymm (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun x := f ⟨affineSymmToUnit x.1, affineSymmToUnit_mem_Icc x.2⟩
  continuous_toFun :=
    f.continuous.comp (Continuous.subtype_mk (by unfold affineSymmToUnit; fun_prop) _)

/-- **Bernstein-ellipse spectral convergence of Gauss–Legendre stochastic collocation**: if
`f : C(Set.Icc (0 : ℝ) 1, ℝ)` extends via `t ↦ (z + 1) / 2` to a function `F : ℂ → ℂ` holomorphic
on `Complex.bernsteinEllipse ρ` (`ρ > 1`) with `‖F w‖ ≤ B`, then the `(M + 1)`-point
Gauss–Legendre collocation error on `[0, 1]` decays geometrically as
`(4 * B * ρ / (ρ - 1)) * ρ ^ (-(2 * ((M + 1 : ℕ) : ℤ)))` (`N_z = M + 1`). -/
theorem abs_integral_sub_gaussLegendre_le_bernsteinEllipse {ρ B : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f ⟨(x.1 + 1) / 2, by
      refine ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ B) (M : ℕ) :
    |(∫ t in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one t)) -
        gaussLegendreCollocationExpectation M (fun t ↦ f (Set.projIcc 0 1 zero_le_one t))| ≤
      (4 * B * ρ / (ρ - 1)) * ρ ^ (-(2 * ((M + 1 : ℕ) : ℤ))) := by
  let g := liftUnitContinuousMapToSymm f
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  let P : ℝ[X] := Polynomial.Chebyshev.bernsteinChebyshevPartialSum F (2 * M + 1)
  have hP_deg : P.natDegree ≤ 2 * M + 1 :=
    Polynomial.natDegree_le_of_degree_le
      (Polynomial.mem_degreeLE.mp
        (Polynomial.Chebyshev.bernsteinChebyshevPartialSum_mem_degreeLE F (2 * M + 1)))
  let q : ℝ[X] := P.comp (Polynomial.C 2 * Polynomial.X - 1)
  have hlin_deg : (Polynomial.C (2 : ℝ) * Polynomial.X - 1).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by
      simp only [Polynomial.natDegree_one, max_eq_left (Nat.zero_le _)]
      exact (Polynomial.natDegree_C_mul_le 2 Polynomial.X).trans Polynomial.natDegree_X_le)
  have hq_deg : q.natDegree ≤ 2 * M + 1 :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin_deg)).trans
      (by simpa using hP_deg)
  have hq_eval : ∀ t : ℝ, q.eval t = P.eval (2 * t - 1) := fun t ↦ by
    simp [q, Polynomial.eval_comp]
  have hg_bound : ‖g - P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤
      2 * B * ρ ^ (-((2 * M + 1 : ℕ) : ℤ)) / (ρ - 1) :=
    Polynomial.Chebyshev.norm_sub_bernsteinChebyshevPartialSum_le hρ g hF_diff hF_ext hF_bound
      (2 * M + 1)
  set eps : ℝ := 2 * B * ρ ^ (-((2 * M + 1 : ℕ) : ℤ)) / (ρ - 1)
  have hf_sub_q : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |f (Set.projIcc 0 1 zero_le_one t) - q.eval t| ≤ eps := by
    intro t ht
    have hproj : Set.projIcc 0 1 zero_le_one t = ⟨t, ht⟩ :=
      Subtype.ext (by simp [Set.projIcc_of_mem zero_le_one ht])
    have h2t : 2 * t - 1 ∈ Set.Icc (-1 : ℝ) 1 := affineUnitToSymm_mem_Icc ht
    have hgf : g ⟨2 * t - 1, h2t⟩ = f ⟨t, ht⟩ := by
      simp [g, liftUnitContinuousMapToSymm, affineSymmToUnit]
    have hpt := ContinuousMap.norm_coe_le_norm (g - P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
      ⟨2 * t - 1, h2t⟩
    simp only [ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, Real.norm_eq_abs, hgf] at hpt
    rw [hproj, hq_eval]
    exact hpt.trans hg_bound
  let fExt : ℝ → ℝ := fun t ↦ f (Set.projIcc 0 1 zero_le_one t)
  have hcont_f : Continuous fExt := f.continuous.comp continuous_projIcc
  have hcont_q : Continuous (fun t : ℝ ↦ q.eval t) := q.continuous
  have hexact := gaussLegendreCollocation_exact_poly M hq_deg
  have hsplit : (∫ t in (0 : ℝ)..1, fExt t) - gaussLegendreCollocationExpectation M fExt =
      (∫ t in (0 : ℝ)..1, (fExt t - q.eval t)) +
        (gaussLegendreCollocationExpectation M (fun t ↦ q.eval t) -
          gaussLegendreCollocationExpectation M fExt) := by
    rw [hexact, intervalIntegral.integral_sub (hcont_f.intervalIntegrable _ _)
      (hcont_q.intervalIntegrable _ _)]
    ring
  have hint_err : |∫ t in (0 : ℝ)..1, (fExt t - q.eval t)| ≤ eps := by
    rw [← Real.norm_eq_abs]
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖fExt t - q.eval t‖ ≤ eps := fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      simpa [Real.norm_eq_abs] using hf_sub_q t (Set.Ioc_subset_Icc_self ht)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hquad_err :
      |gaussLegendreCollocationExpectation M (fun t ↦ q.eval t) -
          gaussLegendreCollocationExpectation M fExt| ≤ eps := by
    have hpos := Quadrature.isPositive_gaussLegendreUnitRule M
    have hsum1 : ∑ k : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights k = 1 :=
      (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).sum_weights
    have hlin : gaussLegendreCollocationExpectation M (fun t ↦ q.eval t) -
          gaussLegendreCollocationExpectation M fExt =
        ∑ k : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights k *
          (q.eval ((Quadrature.gaussLegendreUnitRule M).nodes k) -
            fExt ((Quadrature.gaussLegendreUnitRule M).nodes k)) := by
      simp only [gaussLegendreCollocationExpectation_eq_scExpectation, scExpectation_def,
        mul_sub, Finset.sum_sub_distrib]
    rw [hlin]
    calc |∑ k : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights k *
            (q.eval ((Quadrature.gaussLegendreUnitRule M).nodes k) -
              fExt ((Quadrature.gaussLegendreUnitRule M).nodes k))|
        ≤ ∑ k : Fin (M + 1), |(Quadrature.gaussLegendreUnitRule M).weights k *
            (q.eval ((Quadrature.gaussLegendreUnitRule M).nodes k) -
              fExt ((Quadrature.gaussLegendreUnitRule M).nodes k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights k *
            |fExt ((Quadrature.gaussLegendreUnitRule M).nodes k) -
              q.eval ((Quadrature.gaussLegendreUnitRule M).nodes k)| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_of_pos (hpos k), abs_sub_comm]
      _ ≤ ∑ k : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights k * eps := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (hf_sub_q ((Quadrature.gaussLegendreUnitRule M).nodes k)
              (Quadrature.isInUnitInterval_gaussLegendreUnitRule M k))
            (hpos k).le
      _ = eps := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hbound2 :
      |(∫ t in (0 : ℝ)..1, fExt t) - gaussLegendreCollocationExpectation M fExt| ≤ 2 * eps := by
    calc |(∫ t in (0 : ℝ)..1, fExt t) - gaussLegendreCollocationExpectation M fExt|
        ≤ |∫ t in (0 : ℝ)..1, (fExt t - q.eval t)| +
            |gaussLegendreCollocationExpectation M (fun t ↦ q.eval t) -
              gaussLegendreCollocationExpectation M fExt| := by
          rw [hsplit]; exact abs_add_le _ _
      _ ≤ eps + eps := add_le_add hint_err hquad_err
      _ = 2 * eps := by ring
  have hρ_ne : ρ ≠ 0 := (zero_lt_one.trans hρ).ne'
  have h2eps : 2 * eps = (4 * B * ρ / (ρ - 1)) * ρ ^ (-(2 * ((M + 1 : ℕ) : ℤ))) := by
    have hexp : ρ ^ (-((2 * M + 1 : ℕ) : ℤ)) =
        ρ * ρ ^ (-(2 * ((M + 1 : ℕ) : ℤ))) := by
      have hsub : (-((2 * M + 1 : ℕ) : ℤ)) = 1 + -(2 * ((M + 1 : ℕ) : ℤ)) := by
        push_cast; ring
      rw [hsub, zpow_add₀ hρ_ne, zpow_one]
    simp only [eps]
    rw [hexp]
    ring
  exact h2eps ▸ hbound2

/-- **Uniform random-input collocation convergence**: if `Z : Ω → ℝ` follows the uniform
distribution on `[0, 1]` under a probability measure `P` (`IsUniform Z (Set.Icc 0 1) P`), then
its expectation matches the `[0, 1]` Lebesgue integral and satisfies the Gauss–Legendre spectral
convergence estimate `O(ρ ^ (-2 * N_z))`. -/
theorem abs_expectation_sub_gaussLegendre_le_of_isUniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : pdf.IsUniform Z (Set.Icc (0 : ℝ) 1) P)
    {ρ B : ℝ} (hρ : 1 < ρ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f ⟨(x.1 + 1) / 2, by
      refine ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ B) (M : ℕ) :
    |(∫ ω, f (Set.projIcc 0 1 zero_le_one (Z ω)) ∂P) -
        gaussLegendreCollocationExpectation M (fun t ↦ f (Set.projIcc 0 1 zero_le_one t))| ≤
      (4 * B * ρ / (ρ - 1)) * ρ ^ (-(2 * ((M + 1 : ℕ) : ℤ))) := by
  let fExt : ℝ → ℝ := fun t ↦ f (Set.projIcc 0 1 zero_le_one t)
  have hcont_f : Continuous fExt := f.continuous.comp continuous_projIcc
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hint_eq : ∫ ω, fExt (Z ω) ∂P = ∫ t in (0 : ℝ)..1, fExt t := by
    have hlaw : HasLaw Z (ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1)) P := hZ
    rw [show (fun ω ↦ fExt (Z ω)) = fExt ∘ Z from rfl,
      hlaw.integral_comp hcont_f.aestronglyMeasurable]
    rw [ProbabilityTheory.cond, hvol, inv_one, one_smul]
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hs : Set.Icc (0 : ℝ) 1 =ᵐ[volume] Set.Ioc (0 : ℝ) 1 := Ioc_ae_eq_Icc.symm
    exact MeasureTheory.setIntegral_congr_set hs
  rw [hint_eq]
  exact abs_integral_sub_gaussLegendre_le_bernsteinEllipse hρ f hF_diff hF_ext hF_bound M

/-- Uniform collocation error diagnostic `‖E_{N_z^ref}[ρ] - E_{N_z}[ρ]‖_∞` on a spatial evaluation
set `S`. -/
noncomputable def scCollocationInfError {α : Type*} (S : Set α) (E_ref E_approx : α → ℝ) : ℝ :=
  sSup ((fun x ↦ |E_ref x - E_approx x|) '' S)

lemma scCollocationInfError_def {α : Type*} (S : Set α) (E_ref E_approx : α → ℝ) :
    scCollocationInfError S E_ref E_approx =
      sSup ((fun x ↦ |E_ref x - E_approx x|) '' S) := by rfl

/-- Pointwise lower bound by `scCollocationInfError` when the discrepancy image on `S` is bounded
above. -/
theorem le_scCollocationInfError {α : Type*} {S : Set α} {E_ref E_approx : α → ℝ}
    {x : α} (hx : x ∈ S) (hbdd : BddAbove ((fun y ↦ |E_ref y - E_approx y|) '' S)) :
    |E_ref x - E_approx x| ≤ scCollocationInfError S E_ref E_approx :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper bound on `scCollocationInfError` from a uniform pointwise bound on a nonempty set `S`. -/
theorem scCollocationInfError_le_of_pointwise {α : Type*} {S : Set α} (hS : S.Nonempty)
    {E_ref E_approx : α → ℝ} {ε : ℝ} (hε : ∀ x ∈ S, |E_ref x - E_approx x| ≤ ε) :
    scCollocationInfError S E_ref E_approx ≤ ε := by
  rw [scCollocationInfError_def]
  apply csSup_le (hS.image _)
  rintro _ ⟨x, hx, rfl⟩
  exact hε x hx

end GaussLegendreConvergence

end Papers.arxiv_2505_19992
