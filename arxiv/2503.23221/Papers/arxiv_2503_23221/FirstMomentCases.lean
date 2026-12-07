module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, "Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets", arXiv:2503.23221 (v1),
https://arxiv.org/abs/2503.23221. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Papers.arxiv_2503_23221.FirstMoment

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# One-State and Two-State First-Moment Models and RK4 Scheme (`arXiv:2503.23221`, §§3.1.1–3.1.2)

Formalizes Sections 3.1.1 and 3.1.2 of Rolando Rubilar-Torrealba, Lisandro Fermin, and
Soledad Torres, *Modeling Maximum drawdown Records with Piecewise Deterministic Markov Processe
in Capital Markets* (`arXiv:2503.23221v1`), reusing the canonical 4-stage Runge–Kutta solver
`PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour`.

## Main declarations

- **One-state specialization (§3.1.1)**: `hasDerivWithinAt_condMean_oneState`,
  `condMean_oneState_eq` (repaired Eq. (17) with `\lambda_{\nu_0}`),
  `tendsto_condMean_oneState_zero`, `tendsto_condMean_oneState_atTop`.
- **Two-state specialization & RK4 scheme (§3.1.2)**: `TwoStateMeanCoeffs`,
  `twoStateMeanCoeffs`, `twoStateMeanRHS`, `hasDerivWithinAt_condMean_twoState`,
  `twoStateMeanRK4Step`, `twoStateMeanRK4Step_eq_affine`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2503_23221

/-! ### 1. One-State First Moment -/

section OneStateFirstMoment

/-- **One-state ODE for the conditional mean** (§3.1.1): on any single-regime state space
`[Unique K]`,
`\partial_t m(t, r, \nu_0) = \lambda_{\nu_0} \mu_{\nu_0} (1 - m(t, r, \nu_0))`
for all `t \ge 0` and `r \in [0, 1]`. -/
theorem hasDerivWithinAt_condMean_oneState {K : Type*} [Unique K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    HasDerivWithinAt (fun u : ℝ ↦ condMean lam hlam Q hQ G hG u r ν₀)
      (lam ν₀ * jumpMean G ν₀ * (1 - condMean lam hlam Q hQ G hG t r ν₀))
      (Set.Ici 0) t := by
  have h := hasDerivWithinAt_condMean_linear lam hlam Q hQ G hG hG_supp ht hr ν₀
  convert h using 1
  rw [Fintype.sum_unique, Subsingleton.elim (default : K) ν₀]
  have hq1 : Q ν₀ ν₀ = 1 := by
    have hs := Matrix.sum_row_of_mem_rowStochastic hQ ν₀
    rwa [Fintype.sum_unique, Subsingleton.elim (default : K) ν₀] at hs
  rw [hq1, one_mul]
  ring

/-- **One-state closed-form mean** (§3.1.1, repaired Eq. (17)):
on `[Unique K]`, for all `t \ge 0` and `r \in [0, 1]`,
`m(t, r, \nu_0) = 1 - (1 - r) e^{-\lambda_{\nu_0} \mu_{\nu_0} t}`. -/
theorem condMean_oneState_eq {K : Type*} [Unique K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    condMean lam hlam Q hQ G hG t r ν₀ =
      1 - (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) := by
  have hvec := condMeanVec_eq_one_sub_exp lam hlam Q hQ G hG hG_supp ht hr
  have hentry := congrFun hvec ν₀
  rw [condMeanVec_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hentry
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_one,
    Fintype.sum_unique, Subsingleton.elim (default : K) ν₀] at hentry
  let B := meanCoeffMatrix lam Q (jumpMean G)
  have hB_diag :
      t • B = Matrix.diagonal (fun _ : K ↦ -(lam ν₀ * jumpMean G ν₀ * t)) := by
    ext i j
    rw [Subsingleton.elim i ν₀, Subsingleton.elim j ν₀]
    have hq1 : Q ν₀ ν₀ = 1 := by
      have hs := Matrix.sum_row_of_mem_rowStochastic hQ ν₀
      rwa [Fintype.sum_unique, Subsingleton.elim (default : K) ν₀] at hs
    simp only [B, Matrix.smul_apply, smul_eq_mul, meanCoeffMatrix_eq_pdmpLinearMatrix,
      pdmpLinearMatrix_apply, hq1, ↓reduceIte, Matrix.diagonal_apply_eq]
    ring
  rw [hentry, hB_diag, Matrix.exp_diagonal, Matrix.diagonal_apply_eq]
  change 1 - (1 - r) *
      NormedSpace.exp ((algebraMap ℝ (K → ℝ)) (-(lam ν₀ * jumpMean G ν₀ * t))) ν₀ =
    1 - (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t))
  rw [← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ]
  rfl

/-- Initial limit `\lim_{t \to 0} m(t, r, \nu_0) = r` for the one-state mean (§3.1.1). -/
theorem tendsto_condMean_oneState_zero {K : Type*} [Unique K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    Tendsto (fun t : ℝ ↦ condMean lam hlam Q hQ G hG t r ν₀) (𝓝 0) (𝓝 r) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ condMean lam hlam Q hQ G hG t r ν₀) 0 :=
    (continuous_condMean_time lam hlam Q hQ G hG hG_supp r ν₀).continuousAt
  rw [ContinuousAt, condMean_zero lam hlam Q hQ G hG hG_supp hr ν₀] at hcont
  exact hcont

/-- Asymptotic limit `\lim_{t \to \infty} m(t, r, \nu_0) = 1` for the one-state mean
(Eq. (18), §3.1.1) whenever `0 < \mu_{\nu_0}`. -/
theorem tendsto_condMean_oneState_atTop {K : Type*} [Unique K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hμ : 0 < jumpMean G default)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    Tendsto (fun t : ℝ ↦ condMean lam hlam Q hQ G hG t r ν₀) atTop (𝓝 1) := by
  have hcongr : (fun t : ℝ ↦ condMean lam hlam Q hQ G hG t r ν₀) =ᶠ[atTop]
      fun t : ℝ ↦ 1 - (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) :=
    eventually_atTop.mpr ⟨0, fun t ht ↦ condMean_oneState_eq lam hlam Q hQ G hG hG_supp ht hr ν₀⟩
  rw [tendsto_congr' hcongr]
  have hrate : 0 < lam ν₀ * jumpMean G ν₀ := by
    rw [← Subsingleton.elim (default : K) ν₀]
    exact mul_pos (hlam default) hμ
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(lam ν₀ * jumpMean G ν₀ * t))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hneg : (fun t : ℝ ↦ -(lam ν₀ * jumpMean G ν₀ * t)) =
        fun t : ℝ ↦ (-(lam ν₀ * jumpMean G ν₀)) * t := funext fun t ↦ by ring
    rw [hneg]
    exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate)
  convert tendsto_const_nhds.sub (hexp.const_mul (1 - r)) using 2
  ring

end OneStateFirstMoment

/-! ### 2. Two-State First-Moment ODE and 4-Stage Runge–Kutta Scheme -/

section TwoStateFirstMoment

/-- Six scalar coefficients `(a, b, c, d, e, f)` of the two-state first-moment ODE system
(Section 3.1.2, Eq. (19), indexed by `0` = state `j` and `1` = state `i`). -/
@[ext]
structure TwoStateMeanCoeffs where
  /-- Coefficient `a = \lambda_j q_{1,1} (1 - \mu_j) - \lambda_j`. -/
  a : ℝ
  /-- Coefficient `b = \lambda_j q_{1,2} (1 - \mu_i)`. -/
  b : ℝ
  /-- Coefficient `c = \lambda_i q_{2,1} (1 - \mu_j)`. -/
  c : ℝ
  /-- Coefficient `d = \lambda_i q_{2,2} (1 - \mu_i) - \lambda_i`. -/
  d : ℝ
  /-- Inhomogeneous drift `e = \lambda_j (q_{1,1} \mu_j + q_{1,2} \mu_i)`. -/
  e : ℝ
  /-- Inhomogeneous drift `f = \lambda_i (q_{2,1} \mu_j + q_{2,2} \mu_i)`. -/
  f : ℝ

/-- Explicit two-state first-moment ODE coefficients from `(λ, Q, G)` (Section 3.1.2,
Eq. (19)). -/
@[expose] noncomputable def twoStateMeanCoeffs (lam : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (G : Fin 2 → Measure ℝ) : TwoStateMeanCoeffs :=
  let μ0 := jumpMean G 0
  let μ1 := jumpMean G 1
  { a := lam 0 * Q 0 0 * (1 - μ0) - lam 0
    b := lam 0 * Q 0 1 * (1 - μ1)
    c := lam 1 * Q 1 0 * (1 - μ0)
    d := lam 1 * Q 1 1 * (1 - μ1) - lam 1
    e := lam 0 * (Q 0 0 * μ0 + Q 0 1 * μ1)
    f := lam 1 * (Q 1 0 * μ0 + Q 1 1 * μ1) }

/-- **Two-state ODE system for the conditional mean** (Section 3.1.2, Eq. (19)):
`\partial_t m(t, r, 0) = a \, m(t, r, 0) + b \, m(t, r, 1) + e` and
`\partial_t m(t, r, 1) = c \, m(t, r, 0) + d \, m(t, r, 1) + f`. -/
theorem hasDerivWithinAt_condMean_twoState
    (lam : Fin 2 → ℝ) (hlam : ∀ k, 0 < lam k)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ (Fin 2))
    (G : Fin 2 → Measure ℝ) (hG : ∀ k, IsProbabilityMeasure (G k))
    (hG_supp : ∀ k, G k (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let K := twoStateMeanCoeffs lam Q G
    HasDerivWithinAt (fun u : ℝ ↦ condMean lam hlam Q hQ G hG u r 0)
      (K.a * condMean lam hlam Q hQ G hG t r 0 +
        K.b * condMean lam hlam Q hQ G hG t r 1 + K.e) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun u : ℝ ↦ condMean lam hlam Q hQ G hG u r 1)
      (K.c * condMean lam hlam Q hQ G hG t r 0 +
        K.d * condMean lam hlam Q hQ G hG t r 1 + K.f) (Set.Ici 0) t := by
  intro K
  have hrow0 : Q 0 0 + Q 0 1 = 1 := by
    simpa [Fin.sum_univ_two] using Matrix.sum_row_of_mem_rowStochastic hQ 0
  have hrow1 : Q 1 0 + Q 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using Matrix.sum_row_of_mem_rowStochastic hQ 1
  refine ⟨?_, ?_⟩
  · have h0 := hasDerivWithinAt_condMean_linear lam hlam Q hQ G hG hG_supp ht hr 0
    convert h0 using 1
    simp only [Fin.sum_univ_two, K, twoStateMeanCoeffs]
    linear_combination lam 0 * condMean lam hlam Q hQ G hG t r 0 * hrow0
  · have h1 := hasDerivWithinAt_condMean_linear lam hlam Q hQ G hG hG_supp ht hr 1
    convert h1 using 1
    simp only [Fin.sum_univ_two, K, twoStateMeanCoeffs]
    linear_combination lam 1 * condMean lam hlam Q hQ G hG t r 1 * hrow1

/-- Linear operator `L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)` of the two-state mean ODE system
(Eq. (19)). -/
def twoStateMeanLinear (K : TwoStateMeanCoeffs) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun y := (K.a * y.1 + K.b * y.2, K.c * y.1 + K.d * y.2)
  map_add' y₁ y₂ := by
    ext <;> simp <;> ring
  map_smul' s y := by
    ext <;> simp <;> ring

/-- Autonomous vector field `f(t, y) = L(y) + (e, f)` of the two-state first-moment ODE
(Section 3.1.2, Eq. (19)). -/
@[expose] def twoStateMeanRHS (K : TwoStateMeanCoeffs) (_ : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (K.a * y.1 + K.b * y.2 + K.e, K.c * y.1 + K.d * y.2 + K.f)

/-- Single 4-stage Runge–Kutta step `_root_.rk4Step`
with step size `Δ` applied to the two-state first-moment ODE system (Eq. (19), §3.1.2). -/
@[expose] noncomputable def twoStateMeanRK4Step (K : TwoStateMeanCoeffs) (Δ t : ℝ) (y : ℝ × ℝ) :
    ℝ × ℝ :=
  _root_.rk4Step (twoStateMeanRHS K) Δ t y

/-- Exact 4th-order Taylor expansion of `twoStateMeanRK4Step` via
`_root_.rk4Step_of_affine` (Section 3.1.2). -/
theorem twoStateMeanRK4Step_eq_affine (K : TwoStateMeanCoeffs) (Δ t : ℝ) (y : ℝ × ℝ) :
    let A := twoStateMeanLinear K
    let c : ℝ × ℝ := (K.e, K.f)
    twoStateMeanRK4Step K Δ t y =
      y + Δ • (A y + c) + (Δ ^ 2 / 2) • A (A y + c) +
        (Δ ^ 3 / 6) • (A ^ 2) (A y + c) + (Δ ^ 4 / 24) • (A ^ 3) (A y + c) := by
  refine _root_.rk4Step_of_affine (twoStateMeanLinear K) (K.e, K.f) Δ t y fun _ z ↦ ?_
  ext <;> rfl

end TwoStateFirstMoment

end Papers.arxiv_2503_23221
