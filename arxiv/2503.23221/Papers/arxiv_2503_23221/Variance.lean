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
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2503_23221.FirstMomentCases
public import Papers.arxiv_2503_23221.SecondMoment

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Variance, One- and Two-State Variance Models, and Chebyshev Convergence (`arXiv:2503.23221`, §3.2)

Formalizes Proposition 2 (Eq. (22), repaired), the one-state
and two-state variance specializations (§§3.2.1–3.2.2), and Chebyshev's inequality with
convergence in probability of `R_t` to `1` as `t \to \infty` (`Remark 2`) from Section 3.2 of
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, *Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets* (`arXiv:2503.23221v1`).

## Main declarations

- **Conditional & unconditional variance and Proposition 2**: `condVariance`,
  `uncondVariance`, `condVariance_eq_probabilityVariance`, `uncondVariance_eq_probabilityVariance`,
  `proposition2_condVariance`, `proposition2_variance` (repaired Eq. (22)).
- **One-state second moment & variance (§3.2.1)**: `hasDerivWithinAt_condSecondMoment_oneState`,
  `condSecondMoment_oneState_eq`, `condVariance_oneState_eq`,
  `tendsto_condSecondMoment_oneState_zero`, `tendsto_condSecondMoment_oneState_atTop`,
  `tendsto_condVariance_oneState_zero`, `tendsto_condVariance_oneState_atTop`,
  `condVariance_oneState_le`.
- **Two-state second-moment ODE & RK4 scheme (§3.2.2)**: `TwoStateSecondMomentCoeffs`,
  `twoStateSecondMomentCoeffs`, `twoStateSecondMomentRHS`,
  `hasDerivWithinAt_condSecondMoment_twoState`, `twoStateSecondMomentRK4Step`.
- **Chebyshev inequality & convergence in probability (`Remark 2`)**: `chebyshev_recordProcess`,
  `chebyshev_recordProcess_oneState_rate`, `tendstoInMeasure_recordProcess_oneState`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2503_23221

/-! ### 1. Conditional & Unconditional Variance and Proposition 2 -/

section Proposition2

/-- **Conditional variance** `\mathrm{Var}_{(r, \nu)}(R_t) = m_2(t, r, \nu) - m(t, r, \nu)^2`
given initial state `(R_0, \nu_0) = (r, \nu)` (Section 3.2). -/
@[expose] noncomputable def condVariance {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (t r : ℝ) (ν : K) : ℝ :=
  condSecondMoment lam hlam Q hQ G hG t r ν -
    condMean lam hlam Q hQ G hG t r ν ^ 2

/-- Definitional unfolding of `Papers.arxiv_2503_23221.condVariance`. -/
theorem condVariance_def {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (t r : ℝ) (ν : K) :
    condVariance lam hlam Q hQ G hG t r ν =
      condSecondMoment lam hlam Q hQ G hG t r ν -
        condMean lam hlam Q hQ G hG t r ν ^ 2 := rfl

/-- **Unconditional variance** `\mathrm{Var}_{(r, \pi)}(R_t) = m_2(t, r) - m(t, r)^2`
given initial record `R_0 = r` and initial regime law `\pi` (Section 3.2). -/
@[expose] noncomputable def uncondVariance {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (pi : K → ℝ) (t r : ℝ) : ℝ :=
  uncondSecondMoment lam hlam Q hQ G hG pi t r -
    uncondMean lam hlam Q hQ G hG pi t r ^ 2

/-- Definitional unfolding of `Papers.arxiv_2503_23221.uncondVariance`. -/
theorem uncondVariance_def {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (pi : K → ℝ) (t r : ℝ) :
    uncondVariance lam hlam Q hQ G hG pi t r =
      uncondSecondMoment lam hlam Q hQ G hG pi t r -
        uncondMean lam hlam Q hQ G hG pi t r ^ 2 := rfl

/-- `L^2`-integrability of `ω ↦ pdmpRecordProcess ω t` under `pdmpPathLaw`. -/
lemma memLp_two_pdmpRecordProcess {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    MemLp (fun ω : ℕ → PDMPStepState K ↦ pdmpRecordProcess ω t) 2
      (pdmpPathLaw lam hlam Q hQ G hG r ν) := by
  refine MemLp.of_bound (measurable_pdmpRecordProcess t).aestronglyMeasurable 1 ?_
  filter_upwards [pdmpPathLaw_ae_path_properties hlam hQ hG hG_supp hr.2 ν] with ω hω
  have h01 := hω.2.2.2.2.2.1 t
  rw [Real.norm_eq_abs, abs_of_nonneg (hr.1.trans h01.1)]
  exact h01.2

/-- Identification of `condVariance` with Mathlib's `ProbabilityTheory.variance` on
`pdmpPathLaw lam hlam Q hQ G hG r ν`. -/
theorem condVariance_eq_probabilityVariance {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    condVariance lam hlam Q hQ G hG t r ν =
      ProbabilityTheory.variance (fun ω ↦ pdmpRecordProcess ω t)
        (pdmpPathLaw lam hlam Q hQ G hG r ν) := by
  have hmem := memLp_two_pdmpRecordProcess lam hlam Q hQ G hG hG_supp t hr ν
  rw [ProbabilityTheory.variance_eq_sub hmem, condVariance_def,
    condSecondMoment_eq_integral_record_sq lam hlam Q hQ G hG hG_supp t hr ν,
    condMean_eq_integral_record lam hlam Q hQ G hG hG_supp t hr ν]
  rfl

/-- Identification of `uncondVariance` with Mathlib's `ProbabilityTheory.variance` on
`pdmpUncondPathLaw lam hlam Q hQ G hG pi r` when `pi` is a probability distribution. -/
theorem uncondVariance_eq_probabilityVariance {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {pi : K → ℝ} (hpi : IsProbabilityDist pi)
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    uncondVariance lam hlam Q hQ G hG pi t r =
      ProbabilityTheory.variance (fun ω ↦ pdmpRecordProcess ω t)
        (pdmpUncondPathLaw lam hlam Q hQ G hG pi r) := by
  have : IsProbabilityMeasure (pdmpUncondPathLaw lam hlam Q hQ G hG pi r) :=
    isProbabilityMeasure_pdmpUncondPathLaw lam hlam Q hQ G hG hpi r
  have hmem : MemLp (fun ω : ℕ → PDMPStepState K ↦ pdmpRecordProcess ω t) 2
      (pdmpUncondPathLaw lam hlam Q hQ G hG pi r) := by
    refine MemLp.of_bound (measurable_pdmpRecordProcess t).aestronglyMeasurable 1 ?_
    refine ae_pdmpUncondPathLaw lam hlam Q hQ G hG pi r fun ν ↦ ?_
    filter_upwards [pdmpPathLaw_ae_path_properties hlam hQ hG hG_supp hr.2 ν] with ω hω
    have h01 := hω.2.2.2.2.2.1 t
    rw [Real.norm_eq_abs, abs_of_nonneg (hr.1.trans h01.1)]
    exact h01.2
  rw [ProbabilityTheory.variance_eq_sub hmem, uncondVariance_def,
    uncondSecondMoment_eq_integral_record_sq lam hlam Q hQ G hG hG_supp hpi.nonneg t hr,
    uncondMean_eq_integral_record lam hlam Q hQ G hG hG_supp hpi.nonneg t hr]
  rfl

/-- **Proposition 2, conditional variance** (repaired Eq. (22)):
for `t \ge 0` and `r \in [0, 1]`, when `B = \Lambda Q (I - M) - \Lambda` and
`H = \Lambda Q (I - 2M + M_2) - \Lambda` are invertible,
`\mathrm{Var}_{(r, \nu)}(R_t) = \bar{m}_2(t, r)_\nu - (\bar{m}(t, r)_\nu)^2`. -/
theorem proposition2_condVariance {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hB : IsUnit (meanCoeffMatrix lam Q (jumpMean G)))
    (hH : IsUnit (secondMomentCoeffMatrix lam Q (jumpMean G) (jumpSecondMoment G)))
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    let B := meanCoeffMatrix lam Q (jumpMean G)
    let H := secondMomentCoeffMatrix lam Q (jumpMean G) (jumpSecondMoment G)
    let Kmat := secondMomentCouplingMatrix lam Q (jumpMean G) (jumpSecondMoment G)
    condVariance lam hlam Q hQ G hG t r ν =
      ((NormedSpace.exp (t • H) *ᵥ (fun _ ↦ r ^ 2)) ν +
        ((NormedSpace.exp (t • H) - 1) *ᵥ
          (H⁻¹ *ᵥ ((Matrix.diagonal lam * Q) *ᵥ jumpSecondMoment G))) ν +
        ∫ s in (0 : ℝ)..t,
          (NormedSpace.exp ((t - s) • H) *ᵥ
            (Kmat *ᵥ condMeanVec lam hlam Q hQ G hG s r)) ν) -
      ((NormedSpace.exp (t • B) *ᵥ (fun _ ↦ r)) ν +
        ((NormedSpace.exp (t • B) - 1) *ᵥ
          (B⁻¹ *ᵥ ((Matrix.diagonal lam * Q) *ᵥ jumpMean G))) ν) ^ 2 := by
  intro B H Kmat
  have hm1 := congrFun (proposition1_condMeanVec lam hlam Q hQ G hG hG_supp hB ht hr) ν
  rw [condVariance_def]
  change condSecondMomentVec lam hlam Q hQ G hG t r ν -
      condMeanVec lam hlam Q hQ G hG t r ν ^ 2 = _
  rw [condSecondMomentVec_eq lam hlam Q hQ G hG hG_supp hH ht hr ν, hm1]
  rfl

/-- **Proposition 2, unconditional variance** (repaired Eq. (22)):
for `t \ge 0` and `r \in [0, 1]`, when `B = \Lambda Q (I - M) - \Lambda` and
`H = \Lambda Q (I - 2M + M_2) - \Lambda` are invertible,
`\mathrm{Var}_{(r, \pi)}(R_t) = \pi \bar{m}_2(t, r) - (\pi \bar{m}(t, r))^2`. -/
theorem proposition2_variance {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hB : IsUnit (meanCoeffMatrix lam Q (jumpMean G)))
    (hH : IsUnit (secondMomentCoeffMatrix lam Q (jumpMean G) (jumpSecondMoment G)))
    (pi : K → ℝ) {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let B := meanCoeffMatrix lam Q (jumpMean G)
    let H := secondMomentCoeffMatrix lam Q (jumpMean G) (jumpSecondMoment G)
    let Kmat := secondMomentCouplingMatrix lam Q (jumpMean G) (jumpSecondMoment G)
    uncondVariance lam hlam Q hQ G hG pi t r =
      (dotProduct pi (NormedSpace.exp (t • H) *ᵥ (fun _ ↦ r ^ 2)) +
        dotProduct pi ((NormedSpace.exp (t • H) - 1) *ᵥ
          (H⁻¹ *ᵥ ((Matrix.diagonal lam * Q) *ᵥ jumpSecondMoment G))) +
        ∑ ν : K, pi ν * ∫ s in (0 : ℝ)..t,
          (NormedSpace.exp ((t - s) • H) *ᵥ
            (Kmat *ᵥ condMeanVec lam hlam Q hQ G hG s r)) ν) -
      (dotProduct pi (NormedSpace.exp (t • B) *ᵥ (fun _ ↦ r)) +
        dotProduct pi ((NormedSpace.exp (t • B) - 1) *ᵥ
          (B⁻¹ *ᵥ ((Matrix.diagonal lam * Q) *ᵥ jumpMean G)))) ^ 2 := by
  intro B H Kmat
  rw [uncondVariance_def,
    proposition1_firstMoment lam hlam Q hQ G hG hG_supp hB pi ht hr,
    uncondSecondMoment_def]
  simp_rw [← condSecondMomentVec_def lam hlam Q hQ G hG t r,
    condSecondMomentVec_eq lam hlam Q hQ G hG hG_supp hH ht hr, mul_add,
    Finset.sum_add_distrib]
  simp only [B, H, Kmat, dotProduct, Matrix.mulVec]

end Proposition2

/-! ### 2. One-State Second Moment, Variance, and Exponential Bound (§3.2.1) -/

section OneStateVariance

/-- **One-state ODE for the conditional second moment** (§3.2.1, Eq. (29)):
`\partial_t m_2(t, r, \nu_0) = \lambda_{\nu_0} \mu_{2,\nu_0} +
2 \lambda_{\nu_0} (\mu_{\nu_0} - \mu_{2,\nu_0}) m(t, r, \nu_0) -
\lambda_{\nu_0} (2 \mu_{\nu_0} - \mu_{2,\nu_0}) m_2(t, r, \nu_0)`. -/
theorem hasDerivWithinAt_condSecondMoment_oneState {K : Type*} [Unique K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    HasDerivWithinAt (fun u : ℝ ↦ condSecondMoment lam hlam Q hQ G hG u r ν₀)
      (lam ν₀ * jumpSecondMoment G ν₀ +
        2 * lam ν₀ * (jumpMean G ν₀ - jumpSecondMoment G ν₀) *
          condMean lam hlam Q hQ G hG t r ν₀ -
        lam ν₀ * (2 * jumpMean G ν₀ - jumpSecondMoment G ν₀) *
          condSecondMoment lam hlam Q hQ G hG t r ν₀)
      (Set.Ici 0) t := by
  have h := hasDerivWithinAt_condSecondMoment_linear lam hlam Q hQ G hG hG_supp ht hr ν₀
  convert h using 1
  rw [Fintype.sum_unique, Subsingleton.elim (default : K) ν₀]
  have hq1 : Q ν₀ ν₀ = 1 := by
    have hs := Matrix.sum_row_of_mem_rowStochastic hQ ν₀
    rwa [Fintype.sum_unique, Subsingleton.elim (default : K) ν₀] at hs
  rw [hq1, one_mul]
  ring

/-- **One-state closed-form second moment** (§3.2.1): on `[Unique K]`, for all `t \ge 0` and
`r \in [0, 1]`,
`m_2(t, r, \nu_0) = 1 - 2(1 - r) e^{-\lambda_{\nu_0} \mu_{\nu_0} t} +
(1 - r)^2 e^{-\lambda_{\nu_0} (2 \mu_{\nu_0} - \mu_{2,\nu_0}) t}`. -/
theorem condSecondMoment_oneState_eq {K : Type*} [Unique K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    condSecondMoment lam hlam Q hQ G hG t r ν₀ =
      1 - 2 * (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) +
        (1 - r) ^ 2 * Real.exp (-(lam ν₀ * (2 * jumpMean G ν₀ - jumpSecondMoment G ν₀) * t)) := by
  set lam0 := lam ν₀
  set μ := jumpMean G ν₀
  set μ₂ := jumpSecondMoment G ν₀
  set α := lam0 * μ
  set c := lam0 * (2 * μ - μ₂)
  let g : ℝ → ℝ := fun s ↦
    1 - 2 * (1 - r) * Real.exp (-(α * s)) + (1 - r) ^ 2 * Real.exp (-(c * s))
  let w : ℝ → ℝ := fun s ↦
    Real.exp (c * s) * (condSecondMoment lam hlam Q hQ G hG s r ν₀ - g s)
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g (lam0 * μ₂ + 2 * lam0 * (μ - μ₂) * (1 - (1 - r) * Real.exp (-(α * s))) -
        c * g s) s := by
    intro s
    have h1 := ((hasDerivAt_id s).const_mul (-α)).exp.const_mul (-(2 * (1 - r)))
    have h2 := ((hasDerivAt_id s).const_mul (-c)).exp.const_mul ((1 - r) ^ 2)
    have hsum := ((hasDerivAt_const s (1 : ℝ)).add h1).add h2
    convert hsum using 1
    · ext u
      simp [g, sub_eq_add_neg, neg_mul]
    · simp only [g, id_eq, neg_mul, mul_comm c s, mul_comm α s]
      ring
  have hw_cont : ContinuousOn w (Set.Icc 0 t) := by
    refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_).continuousOn
    exact (continuous_condSecondMoment_time lam hlam Q hQ G hG hG_supp r ν₀).sub
      ((continuous_const.sub ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)))).add
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)))
  have hw_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt w 0 s := by
    intro s hs
    have hm1 : condMean lam hlam Q hQ G hG s r ν₀ = 1 - (1 - r) * Real.exp (-(α * s)) :=
      condMean_oneState_eq lam hlam Q hQ G hG hG_supp hs.1.le hr ν₀
    have hm2_d : HasDerivAt (fun u ↦ condSecondMoment lam hlam Q hQ G hG u r ν₀)
        (lam0 * μ₂ + 2 * lam0 * (μ - μ₂) * (1 - (1 - r) * Real.exp (-(α * s))) -
          c * condSecondMoment lam hlam Q hQ G hG s r ν₀) s := by
      have h0 := (hasDerivWithinAt_condSecondMoment_oneState lam hlam Q hQ G hG hG_supp
        hs.1.le hr ν₀).hasDerivAt (Ici_mem_nhds hs.1)
      rwa [hm1] at h0
    have hprod := ((hasDerivAt_id s).const_mul c).exp.mul (hm2_d.sub (hg_deriv s))
    convert hprod using 1
    · ext u
      simp [w]
    · simp only [id_eq, Pi.sub_apply]
      ring
  have hftc : (∫ _ in (0 : ℝ)..t, (0 : ℝ)) = w t - w 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hw_cont hw_deriv
      intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hw0 : w 0 = 0 := by
    have hm20 : condSecondMoment lam hlam Q hQ G hG 0 r ν₀ = r ^ 2 :=
      condSecondMoment_zero lam hlam Q hQ G hG hG_supp hr ν₀
    simp only [w, g, hm20, mul_zero, neg_zero, Real.exp_zero]
    ring
  have hwt : w t = 0 := by linarith
  have hexp_ne : Real.exp (c * t) ≠ 0 := Real.exp_ne_zero _
  have hdiff0 : condSecondMoment lam hlam Q hQ G hG t r ν₀ - g t = 0 :=
    (mul_eq_zero.mp hwt).resolve_left hexp_ne
  exact sub_eq_zero.mp hdiff0

/-- **One-state closed-form variance** (§3.2.1): on `[Unique K]`, for all `t \ge 0` and
`r \in [0, 1]`,
`\mathrm{Var}_{(r, \nu_0)}(R_t) =
(1 - r)^2 \left(e^{-\lambda_{\nu_0} (2 \mu_{\nu_0} - \mu_{2,\nu_0}) t} -
e^{-2 \lambda_{\nu_0} \mu_{\nu_0} t}\right)`. -/
theorem condVariance_oneState_eq {K : Type*} [Unique K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    condVariance lam hlam Q hQ G hG t r ν₀ =
      (1 - r) ^ 2 *
        (Real.exp (-(lam ν₀ * (2 * jumpMean G ν₀ - jumpSecondMoment G ν₀) * t)) -
          Real.exp (-(2 * lam ν₀ * jumpMean G ν₀ * t))) := by
  rw [condVariance_def,
    condSecondMoment_oneState_eq lam hlam Q hQ G hG hG_supp ht hr ν₀,
    condMean_oneState_eq lam hlam Q hQ G hG hG_supp ht hr ν₀]
  have hsq : Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) ^ 2 =
      Real.exp (-(2 * lam ν₀ * jumpMean G ν₀ * t)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  linear_combination -(1 - r) ^ 2 * hsq

/-- Initial limit `\lim_{t \to 0} m_2(t, r, \nu_0) = r^2` for the one-state second moment. -/
theorem tendsto_condSecondMoment_oneState_zero {K : Type*} [Unique K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    Tendsto (fun t : ℝ ↦ condSecondMoment lam hlam Q hQ G hG t r ν₀) (𝓝 0) (𝓝 (r ^ 2)) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ condSecondMoment lam hlam Q hQ G hG t r ν₀) 0 :=
    (continuous_condSecondMoment_time lam hlam Q hQ G hG hG_supp r ν₀).continuousAt
  rw [ContinuousAt, condSecondMoment_zero lam hlam Q hQ G hG hG_supp hr ν₀] at hcont
  exact hcont

/-- Asymptotic limit `\lim_{t \to \infty} m_2(t, r, \nu_0) = 1` for the one-state second moment
(§3.2.1) whenever `0 < \mu_{\nu_0}`. -/
theorem tendsto_condSecondMoment_oneState_atTop {K : Type*} [Unique K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hμ : 0 < jumpMean G default)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    Tendsto (fun t : ℝ ↦ condSecondMoment lam hlam Q hQ G hG t r ν₀) atTop (𝓝 1) := by
  have hcongr : (fun t : ℝ ↦ condSecondMoment lam hlam Q hQ G hG t r ν₀) =ᶠ[atTop]
      fun t : ℝ ↦ 1 - 2 * (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) +
        (1 - r) ^ 2 * Real.exp (-(lam ν₀ * (2 * jumpMean G ν₀ - jumpSecondMoment G ν₀) * t)) :=
    eventually_atTop.mpr ⟨0, fun t ht ↦
      condSecondMoment_oneState_eq lam hlam Q hQ G hG hG_supp ht hr ν₀⟩
  rw [tendsto_congr' hcongr]
  have hμ_ν : 0 < jumpMean G ν₀ := by rwa [← Subsingleton.elim (default : K) ν₀]
  have hrate1 : 0 < lam ν₀ * jumpMean G ν₀ := mul_pos (hlam ν₀) hμ_ν
  have hle : jumpSecondMoment G ν₀ ≤ jumpMean G ν₀ := @jumpSecondMoment_le_jumpMean (G ν₀) (hG ν₀)
  have hrate2 : 0 < lam ν₀ * (2 * jumpMean G ν₀ - jumpSecondMoment G ν₀) :=
    mul_pos (hlam ν₀) (by linarith)
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (-(lam ν₀ * jumpMean G ν₀ * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| by
      simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate1)
  have hexp2 : Tendsto
      (fun t : ℝ ↦ Real.exp (-(lam ν₀ * (2 * jumpMean G ν₀ - jumpSecondMoment G ν₀) * t)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| by
      simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate2)
  convert (tendsto_const_nhds.sub (hexp1.const_mul (2 * (1 - r)))).add
    (hexp2.const_mul ((1 - r) ^ 2)) using 2
  ring

/-- Initial limit `\lim_{t \to 0} \mathrm{Var}_{(r, \nu_0)}(R_t) = 0` for the one-state variance. -/
theorem tendsto_condVariance_oneState_zero {K : Type*} [Unique K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    Tendsto (fun t : ℝ ↦ condVariance lam hlam Q hQ G hG t r ν₀) (𝓝 0) (𝓝 0) := by
  have h2 := tendsto_condSecondMoment_oneState_zero lam hlam Q hQ G hG hG_supp hr ν₀
  have h1 := (tendsto_condMean_oneState_zero lam hlam Q hQ G hG hG_supp hr ν₀).pow 2
  simp_rw [condVariance_def]
  simpa only [sub_self] using h2.sub h1

/-- **Exponential variance upper bound in the one-state model** (§3.2.1, repaired Eq. (33)):
for all `t \ge 0` and `r \in [0, 1]`,
`\mathrm{Var}_{(r, \nu_0)}(R_t) \le 2(1 - r) e^{-\lambda_{\nu_0} \mu_{\nu_0} t}`. -/
theorem condVariance_oneState_le {K : Type*} [Unique K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    condVariance lam hlam Q hQ G hG t r ν₀ ≤
      2 * (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) := by
  rw [condVariance_oneState_eq lam hlam Q hQ G hG hG_supp ht hr ν₀]
  have hle : jumpSecondMoment G ν₀ ≤ jumpMean G ν₀ := @jumpSecondMoment_le_jumpMean (G ν₀) (hG ν₀)
  have hexp_le :
      Real.exp (-(lam ν₀ * (2 * jumpMean G ν₀ - jumpSecondMoment G ν₀) * t)) ≤
        Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) := by
    rw [Real.exp_le_exp]
    have hmul : lam ν₀ * jumpMean G ν₀ * t ≤
        lam ν₀ * (2 * jumpMean G ν₀ - jumpSecondMoment G ν₀) * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (hlam ν₀).le) ht
    linarith
  have hdiff_le :
      Real.exp (-(lam ν₀ * (2 * jumpMean G ν₀ - jumpSecondMoment G ν₀) * t)) -
        Real.exp (-(2 * lam ν₀ * jumpMean G ν₀ * t)) ≤
      Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) := by
    linarith [Real.exp_pos (-(2 * lam ν₀ * jumpMean G ν₀ * t))]
  have hsq_le : (1 - r) ^ 2 ≤ 2 * (1 - r) := by
    nlinarith [hr.1, hr.2]
  calc (1 - r) ^ 2 *
        (Real.exp (-(lam ν₀ * (2 * jumpMean G ν₀ - jumpSecondMoment G ν₀) * t)) -
          Real.exp (-(2 * lam ν₀ * jumpMean G ν₀ * t)))
      ≤ (1 - r) ^ 2 * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) :=
        mul_le_mul_of_nonneg_left hdiff_le (sq_nonneg _)
    _ ≤ 2 * (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) :=
        mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos _).le

/-- Asymptotic variance decay `\lim_{t \to \infty} \mathrm{Var}_{(r, \nu_0)}(R_t) = 0` in the
one-state model whenever `0 < \mu_{\nu_0}` (§3.2.1). -/
theorem tendsto_condVariance_oneState_atTop {K : Type*} [Unique K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hμ : 0 < jumpMean G default)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    Tendsto (fun t : ℝ ↦ condVariance lam hlam Q hQ G hG t r ν₀) atTop (𝓝 0) := by
  have h2 := tendsto_condSecondMoment_oneState_atTop lam hlam Q hQ G hG hG_supp hμ hr ν₀
  have h1 := (tendsto_condMean_oneState_atTop lam hlam Q hQ G hG hG_supp hμ hr ν₀).pow 2
  simp_rw [condVariance_def]
  simpa only [one_pow, sub_self] using h2.sub h1

end OneStateVariance

/-! ### 3. Two-State Second-Moment ODE and RK4 Discretization (§3.2.2) -/

section TwoStateSecondMoment

/-- Twelve scalar coefficients of the repaired two-state second-moment ODE system
(Section 3.2.2, indexed by `0` = state `j` and `1` = state `i`). -/
@[ext]
structure TwoStateSecondMomentCoeffs where
  /-- Diagonal transition weight `a = \lambda_j q_{1,1} (1 - 2\mu_j + \mu_{2,j})`. -/
  a : ℝ
  /-- Cross-state weight `b = \lambda_j q_{1,2} (1 - 2\mu_i + \mu_{2,i})`. -/
  b : ℝ
  /-- Exit rate `c = \lambda_j` (appearing with minus sign `-c m_2(t, r, j)`). -/
  c : ℝ
  /-- Inhomogeneous jump-square drift `d = \lambda_j (q_{1,1} \mu_{2,j} + q_{1,2} \mu_{2,i})`. -/
  d : ℝ
  /-- First-moment coupling `e = 2 \lambda_j q_{1,1} (\mu_j - \mu_{2,j})`. -/
  e : ℝ
  /-- First-moment coupling `f = 2 \lambda_j q_{1,2} (\mu_i - \mu_{2,i})`. -/
  f : ℝ
  /-- Cross-state weight `g = \lambda_i q_{2,1} (1 - 2\mu_j + \mu_{2,j})`. -/
  g : ℝ
  /-- Diagonal transition weight `h = \lambda_i q_{2,2} (1 - 2\mu_i + \mu_{2,i})`. -/
  h : ℝ
  /-- Exit rate `k = \lambda_i` (appearing with minus sign `-k m_2(t, r, i)`). -/
  k : ℝ
  /-- Inhomogeneous jump-square drift `l = \lambda_i (q_{2,1} \mu_{2,j} + q_{2,2} \mu_{2,i})`. -/
  l : ℝ
  /-- First-moment coupling `n = 2 \lambda_i q_{2,1} (\mu_j - \mu_{2,j})`. -/
  n : ℝ
  /-- First-moment coupling `p = 2 \lambda_i q_{2,2} (\mu_i - \mu_{2,i})`. -/
  p : ℝ

/-- Explicit two-state second-moment ODE coefficients from `(λ, Q, G)` (Section 3.2.2). -/
@[expose]
noncomputable def twoStateSecondMomentCoeffs (lam : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (G : Fin 2 → Measure ℝ) : TwoStateSecondMomentCoeffs :=
  let μ0 := jumpMean G 0
  let μ1 := jumpMean G 1
  let μ20 := jumpSecondMoment G 0
  let μ21 := jumpSecondMoment G 1
  { a := lam 0 * Q 0 0 * (1 - 2 * μ0 + μ20)
    b := lam 0 * Q 0 1 * (1 - 2 * μ1 + μ21)
    c := lam 0
    d := lam 0 * (Q 0 0 * μ20 + Q 0 1 * μ21)
    e := 2 * lam 0 * Q 0 0 * (μ0 - μ20)
    f := 2 * lam 0 * Q 0 1 * (μ1 - μ21)
    g := lam 1 * Q 1 0 * (1 - 2 * μ0 + μ20)
    h := lam 1 * Q 1 1 * (1 - 2 * μ1 + μ21)
    k := lam 1
    l := lam 1 * (Q 1 0 * μ20 + Q 1 1 * μ21)
    n := 2 * lam 1 * Q 1 0 * (μ0 - μ20)
    p := 2 * lam 1 * Q 1 1 * (μ1 - μ21) }

/-- **Repaired two-state ODE system for the conditional second moment** (Section 3.2.2):
`\partial_t m_2(t, r, 0) = a m_2(t, r, 0) + b m_2(t, r, 1) - c m_2(t, r, 0) + d +`
`e m(t, r, 0) + f m(t, r, 1)` and
`\partial_t m_2(t, r, 1) = g m_2(t, r, 0) + h m_2(t, r, 1) - k m_2(t, r, 1) + l +`
`n m(t, r, 0) + p m(t, r, 1)`. -/
theorem hasDerivWithinAt_condSecondMoment_twoState
    (lam : Fin 2 → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ (Fin 2))
    (G : Fin 2 → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let C := twoStateSecondMomentCoeffs lam Q G
    HasDerivWithinAt (fun u : ℝ ↦ condSecondMoment lam hlam Q hQ G hG u r 0)
      (C.a * condSecondMoment lam hlam Q hQ G hG t r 0 +
        C.b * condSecondMoment lam hlam Q hQ G hG t r 1 -
        C.c * condSecondMoment lam hlam Q hQ G hG t r 0 + C.d +
        C.e * condMean lam hlam Q hQ G hG t r 0 +
        C.f * condMean lam hlam Q hQ G hG t r 1) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun u : ℝ ↦ condSecondMoment lam hlam Q hQ G hG u r 1)
      (C.g * condSecondMoment lam hlam Q hQ G hG t r 0 +
        C.h * condSecondMoment lam hlam Q hQ G hG t r 1 -
        C.k * condSecondMoment lam hlam Q hQ G hG t r 1 + C.l +
        C.n * condMean lam hlam Q hQ G hG t r 0 +
        C.p * condMean lam hlam Q hQ G hG t r 1) (Set.Ici 0) t := by
  intro C
  have hrow0 : Q 0 0 + Q 0 1 = 1 := by
    simpa [Fin.sum_univ_two] using Matrix.sum_row_of_mem_rowStochastic hQ 0
  have hrow1 : Q 1 0 + Q 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using Matrix.sum_row_of_mem_rowStochastic hQ 1
  refine ⟨?_, ?_⟩
  · have h0 := hasDerivWithinAt_condSecondMoment_linear lam hlam Q hQ G hG hG_supp ht hr 0
    convert h0 using 1
    simp only [Fin.sum_univ_two, C, twoStateSecondMomentCoeffs]
    linear_combination lam 0 * condSecondMoment lam hlam Q hQ G hG t r 0 * hrow0
  · have h1 := hasDerivWithinAt_condSecondMoment_linear lam hlam Q hQ G hG hG_supp ht hr 1
    convert h1 using 1
    simp only [Fin.sum_univ_two, C, twoStateSecondMomentCoeffs]
    linear_combination lam 1 * condSecondMoment lam hlam Q hQ G hG t r 1 * hrow1

/-- Coupled 4D vector field
`(m_0, m_1, m_{2,0}, m_{2,1}) \mapsto \partial_t (m_0, m_1, m_{2,0}, m_{2,1})`
for joint RK4 numerical integration of the two-state mean and variance (Section 3.2.2). -/
@[expose] def twoStateSecondMomentRHS (M : TwoStateMeanCoeffs) (C : TwoStateSecondMomentCoeffs)
    (_ : ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((M.a * y.1.1 + M.b * y.1.2 + M.e, M.c * y.1.1 + M.d * y.1.2 + M.f),
   (C.a * y.2.1 + C.b * y.2.2 - C.c * y.2.1 + C.d + C.e * y.1.1 + C.f * y.1.2,
    C.g * y.2.1 + C.h * y.2.2 - C.k * y.2.2 + C.l + C.n * y.1.1 + C.p * y.1.2))

/-- Single 4-stage Runge–Kutta step `_root_.rk4Step`
applied to the coupled two-state first- and second-moment ODE system (Section 3.2.2). -/
@[expose] noncomputable def twoStateSecondMomentRK4Step
    (M : TwoStateMeanCoeffs) (C : TwoStateSecondMomentCoeffs)
    (Δ t : ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  _root_.rk4Step (twoStateSecondMomentRHS M C) Δ t y

end TwoStateSecondMoment

/-! ### 4. Chebyshev Inequality and Convergence in Probability (`Remark 2`) -/

section ChebyshevConvergence

/-- **Chebyshev tail bound for the record process** (`Remark 2`, Section 3.2.2):
for every `t > 0` and `\alpha \in \mathbb{R}`,
`\mathbb{P}_{(r, \nu_0)}(|R_t - m(t, r, \nu_0)| \ge t^{-\alpha}) \le
t^{2\alpha} \mathrm{Var}_{(r, \nu_0)}(R_t)`. -/
theorem chebyshev_recordProcess {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 < t) (α : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    let P := pdmpPathLaw lam hlam Q hQ G hG r ν₀
    P.real {ω | t ^ (-α) ≤ |pdmpRecordProcess ω t - condMean lam hlam Q hQ G hG t r ν₀|} ≤
      t ^ (2 * α) * condVariance lam hlam Q hQ G hG t r ν₀ := by
  intro P
  have hmem := memLp_two_pdmpRecordProcess lam hlam Q hQ G hG hG_supp t hr ν₀
  have hc : 0 < t ^ (-α) := Real.rpow_pos_of_pos ht _
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem hc
  rw [← condMean_eq_integral_record lam hlam Q hQ G hG hG_supp t hr ν₀,
    ← condVariance_eq_probabilityVariance lam hlam Q hQ G hG hG_supp t hr ν₀] at hcheb
  have hpow : (t ^ (-α)) ^ 2 = (t ^ (2 * α))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
    congr 1
    ring
  rw [hpow, div_inv_eq_mul, mul_comm] at hcheb
  have hnonneg : 0 ≤ t ^ (2 * α) * condVariance lam hlam Q hQ G hG t r ν₀ := by
    rw [condVariance_eq_probabilityVariance lam hlam Q hQ G hG hG_supp t hr ν₀]
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (ProbabilityTheory.variance_nonneg _ _)
  have hreal : P.real {ω | t ^ (-α) ≤ |pdmpRecordProcess ω t -
      condMean lam hlam Q hQ G hG t r ν₀|} ≤
      (ENNReal.ofReal (t ^ (2 * α) * condVariance lam hlam Q hQ G hG t r ν₀)).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rwa [ENNReal.toReal_ofReal hnonneg] at hreal

/-- **One-state Chebyshev polynomial-exponential rate** (`Remark 2`, Section 3.2.2):
in the one-state model with `t > 0`, `\alpha \in \mathbb{R}`, and `r \in [0, 1]`, both
`\mathbb{P}_{(r, \nu_0)}(|R_t - m(t, r, \nu_0)| \ge t^{-\alpha})` and
`\mathbb{P}_{(r, \nu_0)}(|R_t - 1| \ge t^{-\alpha})` are bounded above by
`2(1 - r) e^{-\lambda_{\nu_0} \mu_{\nu_0} t} t^{2\alpha}` (Equation (35)), and this upper bound
converges to `0` as `t \to \infty` whenever `0 < \mu_{\nu_0}`. -/
theorem chebyshev_recordProcess_oneState_rate {K : Type*} [Unique K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hμ : 0 < jumpMean G default) (α : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    (∀ {t : ℝ}, 0 < t →
      (pdmpPathLaw lam hlam Q hQ G hG r ν₀).real
        {ω | t ^ (-α) ≤ |pdmpRecordProcess ω t - condMean lam hlam Q hQ G hG t r ν₀|} ≤
        2 * (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) * t ^ (2 * α)) ∧
    (∀ {t : ℝ}, 0 < t →
      (pdmpPathLaw lam hlam Q hQ G hG r ν₀).real
        {ω | t ^ (-α) ≤ |pdmpRecordProcess ω t - 1|} ≤
        2 * (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) * t ^ (2 * α)) ∧
    Tendsto (fun t : ℝ ↦ 2 * (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) * t ^ (2 * α))
      atTop (𝓝 0) := by
  refine ⟨fun {t} ht ↦ ?_, fun {t} ht ↦ ?_, ?_⟩
  · have h1 := chebyshev_recordProcess lam hlam Q hQ G hG hG_supp ht α hr ν₀
    have h2 := condVariance_oneState_le lam hlam Q hQ G hG hG_supp ht.le hr ν₀
    have h3 : t ^ (2 * α) * condVariance lam hlam Q hQ G hG t r ν₀ ≤
        t ^ (2 * α) * (2 * (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t))) :=
      mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht.le _)
    linarith
  · let P := pdmpPathLaw lam hlam Q hQ G hG r ν₀
    have hmem := memLp_two_pdmpRecordProcess lam hlam Q hQ G hG hG_supp t hr ν₀
    have hint1 : Integrable (fun ω ↦ pdmpRecordProcess ω t) P :=
      integrable_pdmpRecordProcess lam hlam Q hQ G hG hG_supp t hr ν₀
    have hint2 : Integrable (fun ω ↦ pdmpRecordProcess ω t ^ 2) P := hmem.integrable_sq
    have hint_sq : Integrable (fun ω ↦ (pdmpRecordProcess ω t - 1) ^ 2) P := by
      have h_eq : (fun ω : ℕ → PDMPStepState K ↦ (pdmpRecordProcess ω t - 1) ^ 2) =
          fun ω ↦ pdmpRecordProcess ω t ^ 2 - 2 * pdmpRecordProcess ω t + 1 := by
        ext ω; ring
      rw [h_eq]
      exact (hint2.sub (hint1.const_mul 2)).add (integrable_const 1)
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun ω ↦ sq_nonneg (pdmpRecordProcess ω t - 1)) hint_sq ((t ^ (-α)) ^ 2)
    have hset : {ω : ℕ → PDMPStepState K | t ^ (-α) ≤ |pdmpRecordProcess ω t - 1|} =
        {ω : ℕ → PDMPStepState K | (t ^ (-α)) ^ 2 ≤ (pdmpRecordProcess ω t - 1) ^ 2} := by
      ext ω
      change (t ^ (-α) ≤ |pdmpRecordProcess ω t - 1|) ↔
        ((t ^ (-α)) ^ 2 ≤ (pdmpRecordProcess ω t - 1) ^ 2)
      have hc : 0 ≤ t ^ (-α) := (Real.rpow_pos_of_pos ht _).le
      rw [← abs_of_nonneg hc, sq_le_sq, abs_abs]
    have hpow : (t ^ (-α)) ^ 2 = (t ^ (2 * α))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
      congr 1; ring
    have hint_eq : (∫ ω, (pdmpRecordProcess ω t - 1) ^ 2 ∂P) =
        (1 - r) ^ 2 * Real.exp (-(lam ν₀ * (2 * jumpMean G ν₀ - jumpSecondMoment G ν₀) * t)) := by
      have h_eq : (fun ω : ℕ → PDMPStepState K ↦ (pdmpRecordProcess ω t - 1) ^ 2) =
          fun ω ↦ (pdmpRecordProcess ω t ^ 2 + (-2) * pdmpRecordProcess ω t) + 1 := by
        ext ω; ring
      have h_int2 : Integrable (fun ω ↦ (-2) * pdmpRecordProcess ω t) P := hint1.const_mul (-2)
      have h_int12 :
          Integrable (fun ω ↦ pdmpRecordProcess ω t ^ 2 + (-2) * pdmpRecordProcess ω t) P :=
        hint2.add h_int2
      rw [h_eq, integral_add h_int12 (integrable_const 1), integral_add hint2 h_int2,
        integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_smul, ← condSecondMoment_eq_integral_record_sq lam hlam Q hQ G hG hG_supp t hr ν₀,
        ← condMean_eq_integral_record lam hlam Q hQ G hG hG_supp t hr ν₀,
        condSecondMoment_oneState_eq lam hlam Q hQ G hG hG_supp ht.le hr ν₀,
        condMean_oneState_eq lam hlam Q hQ G hG hG_supp ht.le hr ν₀]
      ring
    have hexp_le : Real.exp (-(lam ν₀ * (2 * jumpMean G ν₀ - jumpSecondMoment G ν₀) * t)) ≤
        Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have hμ2_le : jumpSecondMoment G ν₀ ≤ jumpMean G ν₀ :=
        @jumpSecondMoment_le_jumpMean (G ν₀) (hG ν₀)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (hlam ν₀).le) ht.le
    have hsq_le : (1 - r) ^ 2 ≤ 2 * (1 - r) := by nlinarith [hr.1, hr.2]
    have hmse_le : (∫ ω, (pdmpRecordProcess ω t - 1) ^ 2 ∂P) ≤
        2 * (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) := by
      rw [hint_eq]
      calc (1 - r) ^ 2 *
            Real.exp (-(lam ν₀ * (2 * jumpMean G ν₀ - jumpSecondMoment G ν₀) * t))
          ≤ (1 - r) ^ 2 * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) :=
            mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
        _ ≤ (2 * (1 - r)) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) :=
            mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos _).le
        _ = 2 * (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) := by ring
    have hpos_rpow : 0 < t ^ (2 * α) := Real.rpow_pos_of_pos ht _
    rw [← hset, hpow] at hmarkov
    have hprob_le : P.real {ω | t ^ (-α) ≤ |pdmpRecordProcess ω t - 1|} ≤
        t ^ (2 * α) * ∫ ω, (pdmpRecordProcess ω t - 1) ^ 2 ∂P := by
      have hmul := mul_le_mul_of_nonneg_left hmarkov hpos_rpow.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos_rpow.ne', one_mul] at hmul
    exact hprob_le.trans (by
      calc t ^ (2 * α) * ∫ ω, (pdmpRecordProcess ω t - 1) ^ 2 ∂P
          ≤ t ^ (2 * α) * (2 * (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t))) :=
            mul_le_mul_of_nonneg_left hmse_le hpos_rpow.le
        _ = 2 * (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) * t ^ (2 * α) := by ring)
  · have hμ_ν : 0 < jumpMean G ν₀ := by rwa [← Subsingleton.elim (default : K) ν₀]
    have hrate : 0 < lam ν₀ * jumpMean G ν₀ := mul_pos (hlam ν₀) hμ_ν
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * α)
    have hpow_exp := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
    have hcomp : Tendsto (fun t : ℝ ↦ (lam ν₀ * jumpMean G ν₀ * t) ^ N *
        Real.exp (-(lam ν₀ * jumpMean G ν₀ * t))) atTop (𝓝 0) :=
      hpow_exp.comp (tendsto_id.const_mul_atTop hrate)
    have hrate_pow : (lam ν₀ * jumpMean G ν₀) ^ N ≠ 0 := (pow_pos hrate N).ne'
    have hdom : Tendsto
        (fun t : ℝ ↦ (2 * (1 - r) / (lam ν₀ * jumpMean G ν₀) ^ N) *
          ((lam ν₀ * jumpMean G ν₀ * t) ^ N * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t))))
        atTop (𝓝 0) := by
      simpa using hcomp.const_mul (2 * (1 - r) / (lam ν₀ * jumpMean G ν₀) ^ N)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
      exact mul_nonneg (mul_nonneg (by linarith [hr.2]) (Real.exp_pos _).le)
        (Real.rpow_nonneg (by linarith) _)
    · refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
      have ht_pos : 0 < t := by linarith
      have hrpow_le : t ^ (2 * α) ≤ t ^ (N : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht hN.le
      rw [Real.rpow_natCast] at hrpow_le
      have hdiv : (2 * (1 - r) / (lam ν₀ * jumpMean G ν₀) ^ N) *
          ((lam ν₀ * jumpMean G ν₀ * t) ^ N * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t))) =
          2 * (1 - r) * Real.exp (-(lam ν₀ * jumpMean G ν₀ * t)) * t ^ N := by
        rw [mul_pow (lam ν₀ * jumpMean G ν₀) t N]
        field_simp
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left hrpow_le
        (mul_nonneg (by linarith [hr.2]) (Real.exp_pos _).le)

/-- **Convergence in probability `R_t \xrightarrow{\mathbb{P}} 1` as `t \to \infty`**
(`Remark 2`, Section 3.2.2) in the one-state model whenever `0 < \mu_{\nu_0}`. -/
theorem tendstoInMeasure_recordProcess_oneState {K : Type*} [Unique K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hμ : 0 < jumpMean G default) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν₀ : K) :
    TendstoInMeasure (pdmpPathLaw lam hlam Q hQ G hG r ν₀)
      (fun t ω ↦ pdmpRecordProcess ω t) atTop (fun _ ↦ (1 : ℝ)) := by
  let P := pdmpPathLaw lam hlam Q hQ G hG r ν₀
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hm_tend : Tendsto (fun t : ℝ ↦ |condMean lam hlam Q hQ G hG t r ν₀ - 1|) atTop (𝓝 0) := by
    have h0 := (tendsto_condMean_oneState_atTop lam hlam Q hQ G hG hG_supp hμ hr ν₀).sub_const 1
    rw [sub_self] at h0
    simpa only [abs_zero] using h0.abs
  have hv_tend : Tendsto (fun t : ℝ ↦ condVariance lam hlam Q hQ G hG t r ν₀ / (ε / 2) ^ 2)
      atTop (𝓝 0) := by
    simpa using
      (tendsto_condVariance_oneState_atTop lam hlam Q hQ G hG hG_supp hμ hr ν₀).div_const
        ((ε / 2) ^ 2)
  have hm_ev : ∀ᶠ t : ℝ in atTop,
      |condMean lam hlam Q hQ G hG t r ν₀ - 1| ≤ ε / 2 :=
    hm_tend.eventually (ge_mem_nhds (half_pos hε))
  refine Tendsto.squeeze' tendsto_const_nhds hv_tend
    (eventually_atTop.mpr ⟨0, fun t _ ↦ by rw [Measure.real_def]; exact ENNReal.toReal_nonneg⟩) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), hm_ev] with t ht hm_le
  have hmem := memLp_two_pdmpRecordProcess lam hlam Q hQ G hG hG_supp t hr ν₀
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem (half_pos hε)
  rw [← condMean_eq_integral_record lam hlam Q hQ G hG hG_supp t hr ν₀,
    ← condVariance_eq_probabilityVariance lam hlam Q hQ G hG hG_supp t hr ν₀] at hcheb
  have hnonneg : 0 ≤ condVariance lam hlam Q hQ G hG t r ν₀ / (ε / 2) ^ 2 := by
    rw [condVariance_eq_probabilityVariance lam hlam Q hQ G hG hG_supp t hr ν₀]
    exact div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _)
  have hcheb_real : P.real {ω | ε / 2 ≤ |pdmpRecordProcess ω t -
      condMean lam hlam Q hQ G hG t r ν₀|} ≤
      condVariance lam hlam Q hQ G hG t r ν₀ / (ε / 2) ^ 2 := by
    have h0 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal hnonneg] at h0
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hcheb_real
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  linarith [abs_sub_le (pdmpRecordProcess ω t) (condMean lam hlam Q hQ G hG t r ν₀) 1]

end ChebyshevConvergence

end Papers.arxiv_2503_23221
