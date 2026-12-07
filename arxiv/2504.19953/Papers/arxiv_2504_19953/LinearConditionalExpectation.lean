module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghui Chen, Edward Furman, X. Sheldon
   Lin, "Static marginal expected shortfall: Systemic risk measurement under dependence
   uncertainty", arXiv:2504.19953 (v2), https://arxiv.org/abs/2504.19953. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19953.Defs
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.LowDimension
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Linear Conditional Expectation and Constrained MES Bounds

This module formalizes Section 4 (`\label{linear condition}`) of Chen, Furman, and Lin,
*Static marginal expected shortfall: Systemic risk measurement under dependence uncertainty*
(`arXiv:2504.19953v2`), under standard Lean axioms.

Specifically, when individual risks satisfy an affine conditional expectation relation
$\mathbb{E}[X_j \mid S] = \alpha + \beta S$ almost surely given the aggregate risk $S$:
1. The Furman–Zitikis Weighted Insurance Pricing Model ($\mathrm{WIPM}$) identity expresses
   weighted allocations $\Pi_w(X_j, S)$ and $\mathrm{MES}_p(X_j, S)$ via $\mathbb{E}[X_j]$,
   $\beta$, and $\mathrm{ES}_p(S) - \mathbb{E}[S]$.
2. For a jointly bivariate normal pair $(X, S) \sim N_2(\boldsymbol{\mu}, \boldsymbol{\Sigma})$
   with correlation $\rho \in [-1, 1]$ and $\sigma_S > 0$, $\mathbb{E}[X \mid S]$ is affine with
   slope $\rho \sigma_X / \sigma_S$, yielding the exact formula and two-sided bounds for
   $\mathrm{MES}_p(X, S)$.
3. For a $d$-risk portfolio with common affine conditional expectation
   $\mathbb{E}[X_i \mid S] = \alpha + \beta S$ and non-constant $S$, summing over coordinates forces
   $\alpha = 0$, $\beta = d^{-1} = \mu_j / \sum_{i=1}^d \mu_i \ge 0$, which yields the lower
   bound $\mu_j \le m_j^l(p)$ and the upper bound
   $M_j^l(p) \le r_j \sum_{i=1}^d \mathrm{ES}_p(X_i)$, with attainment by the comonotonic quantile
   vector in the equal-marginal continuous case.

## Main declarations

* `Papers.«arxiv-2504.19953».wipm_weightedAllocation`,
  `Papers.«arxiv-2504.19953».wipm_weightedAllocation_of_measurable`,
  `Papers.«arxiv-2504.19953».weightedAllocation_indicator_Ioi_varRisk`,
  `Papers.«arxiv-2504.19953».wipm_mesRisk`,
  `Papers.«arxiv-2504.19953».wipm_mesRisk_eq_esRisk`:
  Weighted Insurance Pricing Model ($\mathrm{WIPM}$) identities for weighted allocations and
  $\mathrm{MES}_p(X_j, S)$.
* `Papers.«arxiv-2504.19953».bivariateNormalCov`, `Papers.«arxiv-2504.19953».bivariateNormalMean`,
  `Papers.«arxiv-2504.19953».posSemidef_bivariateNormalCov`,
  `Papers.«arxiv-2504.19953».bivariateNormal_condExp_eq`,
  `Papers.«arxiv-2504.19953».bivariateNormal_mesRisk_eq`,
  `Papers.«arxiv-2504.19953».bivariateNormal_mesRisk_bounds`,
  `Papers.«arxiv-2504.19953».bivariateNormal_mesRisk_explicit`:
  bivariate normal covariance positive semidefiniteness, linear conditional expectation, exact
  $\mathrm{MES}_p(X, S)$ identities, and correlation bounds.
* `Papers.«arxiv-2504.19953».linear_condExp_params_of_nonconst`,
  `Papers.«arxiv-2504.19953».linear_condExp_params_of_cdf_eq`,
  `Papers.«arxiv-2504.19953».linear_condExp_mesRisk_lower`,
  `Papers.«arxiv-2504.19953».linear_condExp_mesRisk_upper_of_cdf_eq`,
  `Papers.«arxiv-2504.19953».esRisk_comonotone_sum`,
  `Papers.«arxiv-2504.19953».mu_le_linearCondLowerBound`,
  `Papers.«arxiv-2504.19953».linearCondUpperBound_le`,
  `Papers.«arxiv-2504.19953».comonotone_mem_linearCondContMesSet`,
  `Papers.«arxiv-2504.19953».linearCondUpperBound_eq_of_continuous`:
  parameter identification, componentwise and supremum/infimum $\mathrm{MES}$ bounds, comonotonic
  additivity, and upper-bound attainment.
* `Papers.«arxiv-2504.19953».exists_bivariateNormal_mesRisk_witness`,
  `Papers.«arxiv-2504.19953».exists_uniform_three_linearCond_witness`:
  intended-domain non-vacuity witnesses for bivariate normal and 3-risk uniform portfolios.

## Source correspondence

* Section 4 (`\label{linear condition}`), Theorem `\label{WIPM}` (Eq. `\eqref{wipm}`),
  Proposition `\label{bivariate normal}` (Eq. `\eqref{risk bounds for normal risk}`),
  Theorem `\label{non-positive or negative}` (Eq. `\eqref{risk bounds for nonnegative risk}`),
  and Example `\label{unif example}` of `MES_under_dependence_uncertainty_v4.tex`
  (`arXiv:2504.19953v2`).

## Formalization notes

* In Theorem `\label{non-positive or negative}`, assuming common constants $\alpha, \beta$ across
  all coordinates in $\mathbb{E}[X_i \mid S] = \alpha + \beta S$ forces $\alpha = 0$ and
  $\beta = 1 / d$ whenever $S$ is not almost surely constant, so all marginal means $\mu_i$
  coincide and comonotonic attainment $X_i = F_i^{-1}(U)$ with common $(\alpha, \beta)$ holds
  when $F_i = F$. Moreover, constant-sum couplings ($S = c$ a.s.) have zero upper-tail probability
  $\mathbb{P}(S > \mathrm{VaR}_p(S)) = 0$ and $F_S(\mathrm{VaR}_p(S)) = 1 \ne p$, so
  `linearCondContMesSet` restricts to non-degenerate couplings with $F_S(\mathrm{VaR}_p(S)) = p$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2504_19953

/-! ### 1. Weighted Insurance Pricing Model (WIPM) -/

section WIPM

private lemma prob_Ioi_varRisk_ne_zero_of_cdf_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ} (hS : Measurable S)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcdf : cdf (P.map S) (varRisk P p S) = p) :
    P (S ⁻¹' Set.Ioi (varRisk P p S)) ≠ 0 := by
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  intro h0
  have hreal : P.real (S ⁻¹' Set.Ioi (varRisk P p S)) = 0 := by
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have h1p : P.real (S ⁻¹' Set.Ioi (varRisk P p S)) = 1 - p := by
    rw [← map_measureReal_apply hS measurableSet_Ioi, Measure.measureReal_Ioi_eq_one_sub_cdf]
    simpa [varRisk_apply] using hcdf
  linarith [hp.2]

/-- **Weighted Insurance Pricing Model ($\mathrm{WIPM}$) identity** for Borel measurable
weights: under affine conditional expectation
`P[X j | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω` and nonzero
expected weight `∫ ω, w (S ω) ∂P ≠ 0`,
`weightedAllocation P w (X j) S` equals
`(∫ ω, X j ω ∂P) + β * (weightedAggregateRisk P w S - ∫ ω, S ω ∂P)`. -/
theorem wipm_weightedAllocation_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {X : Fin d → Ω → ℝ} (j : Fin d) {S : Ω → ℝ}
    (hXj : Integrable (X j) P) (hS : Measurable S)
    {w : ℝ → ℝ} (hw : Measurable w)
    (hwS : Integrable (fun ω ↦ w (S ω)) P)
    (hSwS : Integrable (fun ω ↦ S ω * w (S ω)) P)
    (hXwS : Integrable (fun ω ↦ X j ω * w (S ω)) P)
    (hw_ne : ∫ ω, w (S ω) ∂P ≠ 0)
    {α β : ℝ}
    (hcond : P[X j | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) :
    weightedAllocation P w (X j) S =
      (∫ ω, X j ω ∂P) + β * (weightedAggregateRisk P w S - ∫ ω, S ω ∂P) :=
  weightedAllocation_eq_of_condExp_eq_affine hXj hS hw hwS hSwS hXwS hw_ne hcond

/-- **Weighted Insurance Pricing Model ($\mathrm{WIPM}$) identity** for nondecreasing weights:
derives measurability of `w` from `Monotone w`. -/
theorem wipm_weightedAllocation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {X : Fin d → Ω → ℝ} (j : Fin d) {S : Ω → ℝ}
    (hXj : Integrable (X j) P) (hS : Measurable S)
    {w : ℝ → ℝ} (hw : Monotone w)
    (hwS : Integrable (fun ω ↦ w (S ω)) P)
    (hSwS : Integrable (fun ω ↦ S ω * w (S ω)) P)
    (hXwS : Integrable (fun ω ↦ X j ω * w (S ω)) P)
    (hw_ne : ∫ ω, w (S ω) ∂P ≠ 0)
    {α β : ℝ}
    (hcond : P[X j | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) :
    weightedAllocation P w (X j) S =
      (∫ ω, X j ω ∂P) + β * (weightedAggregateRisk P w S - ∫ ω, S ω ∂P) :=
  weightedAllocation_eq_of_condExp_eq_affine_of_monotone
    hXj hS hw hwS hSwS hXwS hw_ne hcond

/-- Specializing the weight function to the upper-tail indicator
`w = Set.indicator (Set.Ioi (varRisk P p S)) 1` recovers `mesRisk P p X S` whenever the
upper-tail event has positive probability. -/
theorem weightedAllocation_indicator_Ioi_varRisk
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} (hS : Measurable S) (p : ℝ)
    (hpos : P (S ⁻¹' Set.Ioi (varRisk P p S)) ≠ 0) (X : Ω → ℝ) :
    weightedAllocation P (Set.indicator (Set.Ioi (varRisk P p S)) 1) X S = mesRisk P p X S := by
  rw [mesRisk_apply, ← varRisk_def]
  exact weightedAllocation_indicator_Ioi hS (varRisk P p S) hpos

/-- **$\mathrm{WIPM}$ identity for Marginal Expected Shortfall ($\mathrm{MES}$)**:
under affine conditional expectation `P[X j | MeasurableSpace.comap S inferInstance] =ᵐ[P] α + β S`
and positive upper-tail probability `P (S ⁻¹' Set.Ioi (varRisk P p S)) ≠ 0`,
`mesRisk P p (X j) S = (∫ ω, X j ω ∂P) + β * (mesRisk P p S S - ∫ ω, S ω ∂P)`. -/
theorem wipm_mesRisk
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {X : Fin d → Ω → ℝ} (j : Fin d) {S : Ω → ℝ}
    (hXj : Integrable (X j) P) (hS_meas : Measurable S) (hS_int : Integrable S P)
    (p : ℝ) (hpos : P (S ⁻¹' Set.Ioi (varRisk P p S)) ≠ 0)
    {α β : ℝ}
    (hcond : P[X j | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) :
    mesRisk P p (X j) S = (∫ ω, X j ω ∂P) + β * (mesRisk P p S S - ∫ ω, S ω ∂P) := by
  simpa only [mesRisk_apply, varRisk_def] using
    integral_cond_Ioi_eq_of_condExp_eq_affine hXj hS_meas hS_int (varRisk P p S) hpos hcond

/-- **$\mathrm{WIPM}$ identity for $\mathrm{MES}$ in terms of $\mathrm{ES}$**:
when `cdf (P.map S) (varRisk P p S) = p` and `p ∈ Set.Ioo 0 1`,
`mesRisk P p (X j) S = (∫ ω, X j ω ∂P) + β * (esRisk P p S - ∫ ω, S ω ∂P)`. -/
theorem wipm_mesRisk_eq_esRisk
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {X : Fin d → Ω → ℝ} (j : Fin d) {S : Ω → ℝ}
    (hXj : Integrable (X j) P) (hS_meas : Measurable S) (hS_int : Integrable S P)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (P.map S) (varRisk P p S) = p)
    {α β : ℝ}
    (hcond : P[X j | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) :
    mesRisk P p (X j) S = (∫ ω, X j ω ∂P) + β * (esRisk P p S - ∫ ω, S ω ∂P) := by
  have hpos := prob_Ioi_varRisk_ne_zero_of_cdf_eq hS_meas hp hcdf
  rw [wipm_mesRisk j hXj hS_meas hS_int p hpos hcond, mesRisk_def,
    marginalExpectedShortfall_self_eq_rvExpectedShortfall hS_int hp hcdf, esRisk_def]

end WIPM

/-! ### 2. Bivariate Normal Constrained MES Bounds -/

section BivariateNormal

/-- Covariance matrix of a bivariate normal pair `(X, S)` with standard deviations `σX`, `σS`
and correlation `ρ`. -/
def bivariateNormalCov (σX σS ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![σX ^ 2, ρ * σX * σS], ![ρ * σX * σS, σS ^ 2]]

/-- Definitional unfolding of `bivariateNormalCov`. -/
lemma bivariateNormalCov_def (σX σS ρ : ℝ) :
    bivariateNormalCov σX σS ρ =
      Matrix.of ![![σX ^ 2, ρ * σX * σS], ![ρ * σX * σS, σS ^ 2]] :=
  rfl

/-- Entrywise evaluation of `bivariateNormalCov`. -/
@[simp, grind =]
lemma bivariateNormalCov_apply (σX σS ρ : ℝ) (i j : Fin 2) :
    bivariateNormalCov σX σS ρ i j =
      ![![σX ^ 2, ρ * σX * σS], ![ρ * σX * σS, σS ^ 2]] i j :=
  rfl

/-- Mean vector `(μX, μS)` in `EuclideanSpace ℝ (Fin 2)` of a bivariate normal pair `(X, S)`. -/
def bivariateNormalMean (μX μS : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![μX, μS]

/-- Definitional unfolding of `bivariateNormalMean`. -/
lemma bivariateNormalMean_def (μX μS : ℝ) :
    bivariateNormalMean μX μS = WithLp.toLp 2 ![μX, μS] :=
  rfl

/-- Coordinate evaluation of `bivariateNormalMean`. -/
@[simp, grind =]
lemma bivariateNormalMean_apply (μX μS : ℝ) (i : Fin 2) :
    bivariateNormalMean μX μS i = ![μX, μS] i :=
  rfl

/-- Whenever `|ρ| ≤ 1`, the bivariate normal covariance matrix `bivariateNormalCov σX σS ρ` is
positive semidefinite. -/
theorem posSemidef_bivariateNormalCov (σX σS : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivariateNormalCov σX σS ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [bivariateNormalCov_apply]
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, bivariateNormalCov_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    have hid :
        v 0 * (σX ^ 2 * v 0 + ρ * σX * σS * v 1) +
          v 1 * (ρ * σX * σS * v 0 + σS ^ 2 * v 1) =
          (σX * v 0 + ρ * σS * v 1) ^ 2 + (1 - ρ ^ 2) * (σS * v 1) ^ 2 := by
      ring
    have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_le.mp hρ]
    rw [hid]
    positivity

/-- For `(X, S) ~ N_2((μX, μS), bivariateNormalCov σX σS ρ)` with `σS > 0` and `|ρ| ≤ 1`, the
conditional expectation of `X` given `S` is `(μX - (ρ * σX / σS) * μS) + (ρ * σX / σS) * S`
almost surely. -/
theorem bivariateNormal_condExp_eq (μX μS σX : ℝ) {σS ρ : ℝ} (hσS : 0 < σS) (hρ : |ρ| ≤ 1) :
    let P := multivariateGaussian (bivariateNormalMean μX μS) (bivariateNormalCov σX σS ρ)
    let X : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ ω 0
    let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ ω 1
    P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P]
      fun ω ↦ (μX - (ρ * σX / σS) * μS) + (ρ * σX / σS) * S ω := by
  intro P X S
  have hCov : (bivariateNormalCov σX σS ρ).PosSemidef := posSemidef_bivariateNormalCov σX σS hρ
  let idx : Unit ⊕ Unit → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Unit ⊕ Unit) :=
    fun ω ↦ WithLp.toLp 2 fun k ↦ ω (idx k)
  let m' : EuclideanSpace ℝ (Unit ⊕ Unit) :=
    WithLp.toLp 2 fun k ↦ (bivariateNormalMean μX μS) (idx k)
  let cov' : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
    (bivariateNormalCov σX σS ρ).submatrix idx idx
  have hφ_meas : Measurable φ :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun k ↦ by fun_prop)
  have hφ_law : HasLaw φ (multivariateGaussian m' cov') P :=
    ⟨hφ_meas.aemeasurable, TauCeti.Probability.map_comp_multivariateGaussian
      (bivariateNormalMean μX μS) hCov idx⟩
  have hcov' : cov'.PosSemidef := hCov.submatrix idx
  have hind_vec := hφ_law.indepFun_gaussianResidual
  let evalUnit : EuclideanSpace ℝ Unit → ℝ := fun v ↦ v default
  have heval_meas : Measurable evalUnit := by fun_prop
  have hind_raw := hind_vec.comp heval_meas heval_meas
  let β : ℝ := ρ * σX / σS
  let α : ℝ := μX - β * μS
  let R : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ X ω - (α + β * S ω)
  have hR_eq :
      (evalUnit ∘ fun ω ↦ (EuclideanSpace.sumEquivProd (φ ω)).1 -
        (EuclideanSpace.sumEquivProd m').1 -
        (cov'.submatrix Sum.inl Sum.inr *
          (cov'.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
            ((EuclideanSpace.sumEquivProd (φ ω)).2 -
              (EuclideanSpace.sumEquivProd m').2)) = R := by
    funext ω
    simp only [Function.comp_apply, evalUnit]
    have hmean := EuclideanSpace.gaussianCondMean_apply_of_unique m' (hcov'.submatrix Sum.inr)
      (EuclideanSpace.sumEquivProd (φ ω)).2 default
    rw [EuclideanSpace.gaussianCondMean_def] at hmean
    have hsub2 : ((EuclideanSpace.sumEquivProd (φ ω)).1 -
        (EuclideanSpace.sumEquivProd m').1 -
        (cov'.submatrix Sum.inl Sum.inr *
          (cov'.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
            ((EuclideanSpace.sumEquivProd (φ ω)).2 -
              (EuclideanSpace.sumEquivProd m').2)) default =
        (EuclideanSpace.sumEquivProd (φ ω)).1 default -
          (((EuclideanSpace.sumEquivProd m').1 +
            (cov'.submatrix Sum.inl Sum.inr *
              (cov'.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
                ((EuclideanSpace.sumEquivProd (φ ω)).2 -
                  (EuclideanSpace.sumEquivProd m').2)) default) := by
      simp only [PiLp.sub_apply, PiLp.add_apply]
      ring
    rw [hsub2, hmean]
    have h1 : (EuclideanSpace.sumEquivProd (φ ω)).1 default = X ω := rfl
    have h2 : (EuclideanSpace.sumEquivProd (φ ω)).2 default = S ω := rfl
    have hm1 : m' (Sum.inl default) = μX := rfl
    have hm2 : m' (Sum.inr default) = μS := rfl
    have hs12 : cov' (Sum.inl default) (Sum.inr default) = ρ * σX * σS := rfl
    have hs22 : cov' (Sum.inr default) (Sum.inr default) = σS ^ 2 := rfl
    rw [h1, h2, hm1, hm2, hs12, hs22]
    have hslope : ρ * σX * σS / σS ^ 2 = β := by
      dsimp only [β]
      field_simp [hσS.ne']
    rw [hslope]
    dsimp only [R, α]
    ring
  have hS_eq : (evalUnit ∘ fun ω ↦ (EuclideanSpace.sumEquivProd (φ ω)).2) = S := by
    funext ω
    rfl
  rw [hR_eq, hS_eq] at hind_raw
  have hX_int : Integrable X P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integrable_comp IsGaussian.integrable_id
  have hS_int : Integrable S P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integrable_comp IsGaussian.integrable_id
  have haff_int : Integrable (fun ω ↦ α + β * S ω) P :=
    (integrable_const α).add (hS_int.const_mul β)
  have hR_int : Integrable R P := hX_int.sub haff_int
  have hR_meas : Measurable R := by fun_prop
  have hS_meas : Measurable S := by fun_prop
  have hX_mean : ∫ ω, X ω ∂P = μX :=
    TauCeti.Probability.integral_eval_multivariateGaussian
      (bivariateNormalMean μX μS) (bivariateNormalCov σX σS ρ) 0
  have hS_mean : ∫ ω, S ω ∂P = μS :=
    TauCeti.Probability.integral_eval_multivariateGaussian
      (bivariateNormalMean μX μS) (bivariateNormalCov σX σS ρ) 1
  have hR_mean : ∫ ω, R ω ∂P = 0 := by
    rw [integral_sub hX_int haff_int, integral_add (integrable_const α) (hS_int.const_mul β),
      integral_const, integral_const_mul, probReal_univ, smul_eq_mul, one_mul, hX_mean, hS_mean]
    dsimp only [α]
    ring
  have hR_sm : StronglyMeasurable[MeasurableSpace.comap R inferInstance] R :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hcond_R : P[R | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun _ ↦ 0 := by
    have hce := condExp_indep_eq hR_meas.comap_le hS_meas.comap_le hR_sm hind_raw
    exact hce.mono fun ω hω ↦ hω.trans hR_mean
  have haff_sm : StronglyMeasurable[MeasurableSpace.comap S inferInstance]
      (fun ω ↦ α + β * S ω) :=
    (measurable_const.add
      (measurable_const.mul (measurable_iff_comap_le.mpr le_rfl))).stronglyMeasurable
  have hce_aff := condExp_of_stronglyMeasurable hS_meas.comap_le haff_sm haff_int
  have hX_eq : X = R + fun ω ↦ α + β * S ω := by
    ext ω
    simp [R]
  rw [hX_eq]
  filter_upwards [condExp_add hR_int haff_int (MeasurableSpace.comap S inferInstance),
    hcond_R] with ω hadd hR0
  rw [hadd, Pi.add_apply, hR0, hce_aff, zero_add]

private lemma bivariateNormal_snd_law (μX μS σX : ℝ) {σS ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (multivariateGaussian (bivariateNormalMean μX μS) (bivariateNormalCov σX σS ρ)).map
        (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 1) =
      gaussianReal μS (σS ^ 2).toNNReal := by
  let P := multivariateGaussian (bivariateNormalMean μX μS) (bivariateNormalCov σX σS ρ)
  have hCov : (bivariateNormalCov σX σS ρ).PosSemidef := posSemidef_bivariateNormalCov σX σS hρ
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ Unit :=
    fun ω ↦ WithLp.toLp 2 fun _ ↦ ω 1
  have hψ_meas : Measurable ψ :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
  have h1 : P.map ψ =
      multivariateGaussian (WithLp.toLp 2 fun _ : Unit ↦ (bivariateNormalMean μX μS) 1)
        ((bivariateNormalCov σX σS ρ).submatrix (fun _ : Unit ↦ 1) (fun _ : Unit ↦ 1)) :=
    TauCeti.Probability.map_comp_multivariateGaussian (bivariateNormalMean μX μS) hCov
      (fun _ : Unit ↦ (1 : Fin 2))
  rw [EuclideanSpace.multivariateGaussian_eq_map_single] at h1
  let evalUnit : EuclideanSpace ℝ Unit → ℝ := fun v ↦ v default
  have heval_meas : Measurable evalUnit := by fun_prop
  have hsingle_eq : (EuclideanSpace.single (default : Unit) : ℝ → EuclideanSpace ℝ Unit) =
      fun x ↦ WithLp.toLp 2 fun _ ↦ x := by
    ext x i
    simp [Unique.eq_default i]
  have hsingle_meas : Measurable (EuclideanSpace.single (default : Unit) :
      ℝ → EuclideanSpace ℝ Unit) := by
    rw [hsingle_eq]
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have h2 := congrArg (Measure.map evalUnit) h1
  rw [Measure.map_map heval_meas hψ_meas, Measure.map_map heval_meas hsingle_meas] at h2
  have hcomp1 : evalUnit ∘ ψ = fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 1 := rfl
  have hcomp2 : (evalUnit ∘ EuclideanSpace.single (default : Unit)) = id := by
    ext x
    simp [evalUnit]
  rw [hcomp1, hcomp2, Measure.map_id] at h2
  simpa using h2

/-- **Exact $\mathrm{MES}$ formula for bivariate normal risks**:
for `(X, S) ~ N_2((μX, μS), bivariateNormalCov σX σS ρ)` with `σS > 0`, `|ρ| ≤ 1`, and
`p ∈ Set.Ioo 0 1`,
`mesRisk P p X S = μX + ρ * (σX / σS) * (esRisk P p S - μS)`. -/
theorem bivariateNormal_mesRisk_eq (μX μS σX : ℝ) {σS ρ p : ℝ}
    (hσS : 0 < σS) (hρ : |ρ| ≤ 1) (hp : p ∈ Set.Ioo 0 1) :
    let P := multivariateGaussian (bivariateNormalMean μX μS) (bivariateNormalCov σX σS ρ)
    let X : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ ω 0
    let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ ω 1
    mesRisk P p X S = μX + ρ * (σX / σS) * (esRisk P p S - μS) := by
  intro P X S
  have hX_int : Integrable X P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integrable_comp IsGaussian.integrable_id
  have hS_meas : Measurable S := by fun_prop
  have hS_int : Integrable S P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integrable_comp IsGaussian.integrable_id
  have hS_law : P.map S = gaussianReal μS (σS ^ 2).toNNReal :=
    bivariateNormal_snd_law μX μS σX hρ
  have hv_ne : (σS ^ 2).toNNReal ≠ 0 := by
    intro h0
    have h0' : (σS ^ 2).toNNReal.toReal = 0 := congrArg NNReal.toReal h0
    rw [Real.coe_toNNReal _ (sq_nonneg σS)] at h0'
    exact hσS.ne' (sq_eq_zero_iff.mp h0')
  have hnull : NullSingletonClass (P.map S) :=
    hS_law ▸ nullSingletonClass_gaussianReal (μ := μS) hv_ne
  have hcdf : cdf (P.map S) (varRisk P p S) = p :=
    cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_of_nullSingletonClass (P.map S)) hp
  have hcond := bivariateNormal_condExp_eq μX μS σX hσS hρ
  have hpos := prob_Ioi_varRisk_ne_zero_of_cdf_eq hS_meas hp hcdf
  have hwipm := integral_cond_Ioi_eq_of_condExp_eq_affine
    hX_int hS_meas hS_int (varRisk P p S) hpos hcond
  have hmes_S : marginalExpectedShortfall P p S S = esRisk P p S :=
    (marginalExpectedShortfall_self_eq_rvExpectedShortfall hS_int hp hcdf).trans
      (esRisk_def P p S).symm
  have hmes_eq : mesRisk P p X S =
      (∫ ω, X ω ∂P) + (ρ * σX / σS) * (esRisk P p S - ∫ ω, S ω ∂P) := by
    rw [mesRisk_apply, ← varRisk_def, hwipm, varRisk_def,
      ← marginalExpectedShortfall_apply P p S S, hmes_S]
  have hX_mean : ∫ ω, X ω ∂P = μX :=
    TauCeti.Probability.integral_eval_multivariateGaussian
      (bivariateNormalMean μX μS) (bivariateNormalCov σX σS ρ) 0
  have hS_mean : ∫ ω, S ω ∂P = μS :=
    TauCeti.Probability.integral_eval_multivariateGaussian
      (bivariateNormalMean μX μS) (bivariateNormalCov σX σS ρ) 1
  rw [hmes_eq, hX_mean, hS_mean]
  ring

/-- **Constrained $\mathrm{MES}$ bounds for bivariate normal risks**:
for `(X, S) ~ N_2((μX, μS), bivariateNormalCov σX σS ρ)` with `σX ≥ 0`, `σS > 0`, `|ρ| ≤ 1`,
and `p ∈ Set.Ioo 0 1`, `mesRisk P p X S` lies between
`μX - (σX / σS) * (esRisk P p S - μS)` and `μX + (σX / σS) * (esRisk P p S - μS)`. -/
theorem bivariateNormal_mesRisk_bounds (μX μS : ℝ) {σX σS ρ p : ℝ}
    (hσX : 0 ≤ σX) (hσS : 0 < σS) (hρ : |ρ| ≤ 1) (hp : p ∈ Set.Ioo 0 1) :
    let P := multivariateGaussian (bivariateNormalMean μX μS) (bivariateNormalCov σX σS ρ)
    let X : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ ω 0
    let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ ω 1
    μX - (σX / σS) * (esRisk P p S - μS) ≤ mesRisk P p X S ∧
      mesRisk P p X S ≤ μX + (σX / σS) * (esRisk P p S - μS) := by
  intro P X S
  have heq := bivariateNormal_mesRisk_eq μX μS σX hσS hρ hp
  have hS_meas : Measurable S := by fun_prop
  have hS_int : Integrable S P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integrable_comp IsGaussian.integrable_id
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr inferInstance
  have hS_map_int : Integrable id (P.map S) :=
    (integrable_map_measure aestronglyMeasurable_id hS_meas.aemeasurable).mpr hS_int
  have hmean_le : ∫ x, x ∂(P.map S) ≤ expectedShortfall (P.map S) p :=
    integral_le_expectedShortfall hS_map_int ⟨hp.1.le, hp.2⟩
  have hS_mean : ∫ x, x ∂(P.map S) = μS := by
    rw [integral_map (f := fun x : ℝ ↦ x) hS_meas.aemeasurable (by fun_prop)]
    exact TauCeti.Probability.integral_eval_multivariateGaussian
      (bivariateNormalMean μX μS) (bivariateNormalCov σX σS ρ) 1
  have hes_diff_nonneg : 0 ≤ esRisk P p S - μS := by
    rw [esRisk_apply, ← expectedShortfall_apply, ← hS_mean]
    exact sub_nonneg.mpr hmean_le
  have hc_nonneg : 0 ≤ (σX / σS) * (esRisk P p S - μS) :=
    mul_nonneg (div_nonneg hσX hσS.le) hes_diff_nonneg
  obtain ⟨hρ_lo, hρ_hi⟩ := abs_le.mp hρ
  rw [heq]
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hρ_lo hc_nonneg
    linarith
  · have hmul := mul_le_mul_of_nonneg_right hρ_hi hc_nonneg
    linarith

/-- Explicit closed-form normal formula for $\mathrm{MES}_p(X, S)$ in terms of the standard
Gaussian density $\phi$ and quantile $\Phi^{-1}(p)$. -/
theorem bivariateNormal_mesRisk_explicit (μX μS σX : ℝ) {σS ρ p : ℝ}
    (hσS : 0 < σS) (hρ : |ρ| ≤ 1) (hp : p ∈ Set.Ioo 0 1) :
    let P := multivariateGaussian (bivariateNormalMean μX μS) (bivariateNormalCov σX σS ρ)
    let X : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ ω 0
    let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ ω 1
    mesRisk P p X S =
      μX + ρ * σX * gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p) := by
  intro P X S
  have heq := bivariateNormal_mesRisk_eq μX μS σX hσS hρ hp
  have hS_law : P.map S = gaussianReal μS (σS ^ 2).toNNReal :=
    bivariateNormal_snd_law μX μS σX hρ
  have hes : esRisk P p S =
      μS + σS * gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p) := by
    rw [esRisk_def, rvExpectedShortfall_def]
    dsimp only
    rw [hS_law, rvExpectedShortfall_gaussianReal μS _ hp,
      Real.coe_toNNReal _ (sq_nonneg σS), Real.sqrt_sq hσS.le]
  rw [heq, hes]
  field_simp [hσS.ne']
  ring

end BivariateNormal

/-! ### 3. Linear Conditional Expectation Bounds for Nonnegative and Nonpositive Risks -/

section NonnegativeAndNonpositive

private lemma not_exists_ae_eq_const_of_prob_Ioi_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ} (hS : Measurable S)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hpos : P (S ⁻¹' Set.Ioi (varRisk P p S)) ≠ 0) :
    ¬ ∃ c : ℝ, S =ᵐ[P] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  have hmap : P.map S = Measure.dirac c := by
    rw [Measure.map_congr hc, Measure.map_const, measure_univ, one_smul]
  have hvar : varRisk P p S = c := by
    rw [varRisk_apply, hmap, Measure.quantile_dirac c hp.1 hp.2.le]
  have hzero : P (S ⁻¹' Set.Ioi (varRisk P p S)) = 0 := by
    rw [← Measure.map_apply hS measurableSet_Ioi, hmap, hvar,
      Measure.dirac_apply' c measurableSet_Ioi]
    simp
  exact hpos hzero

private lemma not_exists_ae_eq_const_of_cdf_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ} (hS : Measurable S)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (P.map S) (varRisk P p S) = p) :
    ¬ ∃ c : ℝ, S =ᵐ[P] fun _ ↦ c :=
  not_exists_ae_eq_const_of_prob_Ioi_ne_zero hS hp
    (prob_Ioi_varRisk_ne_zero_of_cdf_eq hS hp hcdf)

private lemma integrable_finsetSum' {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a t)
    have ht_int : Integrable (fun ω ↦ ∑ i ∈ t, f i ω) P :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hfn]
    exact ha_int.add ht_int

private lemma condExp_comap_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → ℝ) (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ s, f i ω | MeasurableSpace.comap S inferInstance] =ᵐ[P]
      ∑ i ∈ s, P[f i | MeasurableSpace.comap S inferInstance] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    simp
  | insert a t ha ih =>
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a t)
    have ht_int : Integrable (fun ω ↦ ∑ i ∈ t, f i ω) P :=
      integrable_finsetSum' P t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = f a + fun ω ↦ ∑ i ∈ t, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    filter_upwards [condExp_add ha_int ht_int (MeasurableSpace.comap S inferInstance),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with ω hadd hrest
    simp only [Pi.add_apply] at hadd hrest ⊢
    rw [hadd, hrest]

private lemma ae_sign_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : Fin d → Ω → ℝ} {F : Fin d → Measure ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_map : ∀ i, P.map (X i) = F i)
    (hF_sign : (∀ i, ∀ᵐ x ∂(F i), 0 ≤ x) ∨ (∀ i, ∀ᵐ x ∂(F i), x ≤ 0)) :
    (∀ i, 0 ≤ᵐ[P] X i) ∨ (∀ i, X i ≤ᵐ[P] 0) := by
  rcases hF_sign with hpos | hneg
  · exact Or.inl fun i ↦
      ae_of_ae_map (p := fun x : ℝ ↦ 0 ≤ x) (hX_meas i).aemeasurable (hX_map i ▸ hpos i)
  · exact Or.inr fun i ↦
      ae_of_ae_map (p := fun x : ℝ ↦ x ≤ 0) (hX_meas i).aemeasurable (hX_map i ▸ hneg i)

private lemma sum_integral_ne_zero_of_sign_of_nonconst {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : Fin d → Ω → ℝ}
    (hX_int : ∀ i, Integrable (X i) P)
    (hsign : (∀ i, 0 ≤ᵐ[P] X i) ∨ (∀ i, X i ≤ᵐ[P] 0))
    (hnonconst : ¬ ∃ c : ℝ, aggRisk X =ᵐ[P] fun _ ↦ c) :
    ∑ i : Fin d, ∫ ω, X i ω ∂P ≠ 0 := by
  intro hsum_zero
  have hS_int : Integrable (aggRisk X) P :=
    integrable_finsetSum' P Finset.univ fun i _ ↦ hX_int i
  have hS_mean : ∫ ω, aggRisk X ω ∂P = 0 := by
    rw [aggRisk_def, integral_finsetSum Finset.univ fun i _ ↦ hX_int i, hsum_zero]
  rcases hsign with hpos | hneg
  · have hS_nonneg : 0 ≤ᵐ[P] aggRisk X := by
      filter_upwards [eventually_countable_forall.mpr hpos] with ω hω
      exact Finset.sum_nonneg fun i _ ↦ hω i
    have hS_zero : aggRisk X =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hS_nonneg hS_int).mp hS_mean
    exact hnonconst ⟨0, hS_zero⟩
  · have hS_neg_nonneg : 0 ≤ᵐ[P] fun ω ↦ -aggRisk X ω := by
      filter_upwards [eventually_countable_forall.mpr hneg] with ω hω
      simp only [Pi.zero_apply, aggRisk_apply, neg_nonneg]
      exact Finset.sum_nonpos fun i _ ↦ hω i
    have hS_neg_zero : (fun ω ↦ -aggRisk X ω) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hS_neg_nonneg hS_int.neg).mp
        (by rw [integral_neg, hS_mean, neg_zero])
    exact hnonconst ⟨0, hS_neg_zero.mono fun ω hω ↦ neg_eq_zero.mp hω⟩

/-- **Parameter identification under common linear conditional expectation**:
if `S = aggRisk X` is not almost surely constant, `∑ i, ∫ ω, X i ω ∂P ≠ 0`, and
`P[X i | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω` for all `i`,
then `α = 0`, `β = (d : ℝ)⁻¹`, `β = (∫ ω, X j ω ∂P) / ∑ i, ∫ ω, X i ω ∂P`, and `0 ≤ β`. -/
theorem linear_condExp_params_of_nonconst
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {X : Fin d → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_int : ∀ i, Integrable (X i) P)
    (hsum_ne : ∑ i : Fin d, ∫ ω, X i ω ∂P ≠ 0)
    {α β : ℝ}
    (hlin : ∀ i : Fin d,
      P[X i | MeasurableSpace.comap (aggRisk X) inferInstance] =ᵐ[P]
        fun ω ↦ α + β * aggRisk X ω)
    (hnonconst : ¬ ∃ c : ℝ, aggRisk X =ᵐ[P] fun _ ↦ c) (j : Fin d) :
    α = 0 ∧ β = (d : ℝ)⁻¹ ∧
      β = (∫ ω, X j ω ∂P) / ∑ i : Fin d, ∫ ω, X i ω ∂P ∧ 0 ≤ β := by
  let S := aggRisk X
  have hS_meas : Measurable S := measurable_aggRisk hX_meas
  have hS_int : Integrable S P := integrable_finsetSum' P Finset.univ fun i _ ↦ hX_int i
  have hS_mS : StronglyMeasurable[MeasurableSpace.comap S inferInstance] S :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hce_S := condExp_of_stronglyMeasurable hS_meas.comap_le hS_mS hS_int
  have hae_sum : ∀ᵐ ω ∂P, S ω = (d : ℝ) * α + (d : ℝ) * β * S ω := by
    filter_upwards [condExp_comap_finsetSum P S Finset.univ fun i _ ↦ hX_int i,
      eventually_countable_forall.mpr hlin] with ω h2 h3
    have hsum_ω : (∑ i ∈ Finset.univ,
        P[X i | MeasurableSpace.comap S inferInstance]) ω = ∑ _ : Fin d, (α + β * S ω) := by
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ h3 i
    change P[S | MeasurableSpace.comap S inferInstance] ω =
      (∑ i ∈ Finset.univ, P[X i | MeasurableSpace.comap S inferInstance]) ω at h2
    calc
      S ω = P[S | MeasurableSpace.comap S inferInstance] ω := by rw [hce_S]
      _ = (∑ i ∈ Finset.univ, P[X i | MeasurableSpace.comap S inferInstance]) ω := h2
      _ = ∑ _ : Fin d, (α + β * S ω) := hsum_ω
      _ = (d : ℝ) * α + (d : ℝ) * β * S ω := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hdβ : (d : ℝ) * β = 1 := by
    by_contra hne
    have h1dβ : 1 - (d : ℝ) * β ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    refine hnonconst ⟨((d : ℝ) * α) / (1 - (d : ℝ) * β), ?_⟩
    filter_upwards [hae_sum] with ω hω
    have hmul : (1 - (d : ℝ) * β) * S ω = (d : ℝ) * α := by linarith
    exact (eq_div_iff h1dβ).mpr (by rw [mul_comm]; exact hmul)
  have hd_ne : (d : ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one hdβ
  have hβ_inv : β = (d : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hdβ
  have hβ_nonneg : 0 ≤ β := hβ_inv ▸ inv_nonneg.mpr (Nat.cast_nonneg d)
  have hae_α : ∀ᵐ ω ∂P, (d : ℝ) * α = 0 := by
    filter_upwards [hae_sum] with ω hω
    rw [hdβ, one_mul] at hω
    linarith
  obtain ⟨_, hω_α⟩ := hae_α.exists
  have hα : α = 0 := (mul_eq_zero.mp hω_α).resolve_left hd_ne
  have hmean_j : ∫ ω, X j ω ∂P = α + β * ∫ ω, S ω ∂P :=
    integral_eq_of_condExp_eq_affine (hX_int j) hS_meas (hlin j)
  have hmean_S : ∫ ω, S ω ∂P = ∑ i : Fin d, ∫ ω, X i ω ∂P :=
    integral_finsetSum Finset.univ fun i _ ↦ hX_int i
  rw [hα, zero_add, hmean_S] at hmean_j
  have hβ_ratio : β = (∫ ω, X j ω ∂P) / ∑ i : Fin d, ∫ ω, X i ω ∂P :=
    (eq_div_iff hsum_ne).mpr hmean_j.symm
  exact ⟨hα, hβ_inv, hβ_ratio, hβ_nonneg⟩

/-- Parameter identification under `cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p`
for `p ∈ Set.Ioo 0 1`. -/
theorem linear_condExp_params_of_cdf_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {X : Fin d → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_int : ∀ i, Integrable (X i) P)
    (hsum_ne : ∑ i : Fin d, ∫ ω, X i ω ∂P ≠ 0)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p)
    {α β : ℝ}
    (hlin : ∀ i : Fin d,
      P[X i | MeasurableSpace.comap (aggRisk X) inferInstance] =ᵐ[P]
        fun ω ↦ α + β * aggRisk X ω)
    (j : Fin d) :
    α = 0 ∧ β = (d : ℝ)⁻¹ ∧
      β = (∫ ω, X j ω ∂P) / ∑ i : Fin d, ∫ ω, X i ω ∂P ∧ 0 ≤ β :=
  linear_condExp_params_of_nonconst hX_meas hX_int hsum_ne hlin
    (not_exists_ae_eq_const_of_cdf_eq (measurable_aggRisk hX_meas) hp hcdf) j

private lemma integral_le_integral_cond_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ}
    (hS_meas : Measurable S) (hS_int : Integrable S P) (t : ℝ)
    (hpos : P (S ⁻¹' Set.Ioi t) ≠ 0) :
    ∫ ω, S ω ∂P ≤ ∫ ω, S ω ∂(P[| S ⁻¹' Set.Ioi t]) := by
  let A : Set Ω := S ⁻¹' Set.Ioi t
  have hA : MeasurableSet A := measurableSet_Ioi.preimage hS_meas
  let q : ℝ := P.real A
  have hq_pos : 0 < q := ENNReal.toReal_pos hpos (measure_ne_top P A)
  have hq_le : q ≤ 1 := by
    dsimp only [q]
    rw [measureReal_def]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : P A ≤ 1)
  have hAc_real : P.real Aᶜ = 1 - q := probReal_compl_eq_one_sub hA
  have h1q_nonneg : 0 ≤ 1 - q := sub_nonneg.mpr hq_le
  have hcond_mul : q * ∫ ω, S ω ∂(P[| A]) = ∫ ω in A, S ω ∂P := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def]
    change q * (q⁻¹ * ∫ ω in A, S ω ∂P) = ∫ ω in A, S ω ∂P
    rw [mul_inv_cancel_left₀ hq_pos.ne']
  have ht_le_A : t * q ≤ ∫ ω in A, S ω ∂P := by
    have h1 : ∫ _ in A, t ∂P ≤ ∫ ω in A, S ω ∂P :=
      setIntegral_mono_on (integrableOn_const (by simp)) hS_int.integrableOn hA
        fun ω hω ↦ le_of_lt hω
    simpa [setIntegral_const, smul_eq_mul, mul_comm, q] using h1
  have hAc_le_t : ∫ ω in Aᶜ, S ω ∂P ≤ t * (1 - q) := by
    have h1 : ∫ ω in Aᶜ, S ω ∂P ≤ ∫ _ in Aᶜ, t ∂P :=
      setIntegral_mono_on hS_int.integrableOn (integrableOn_const (by simp)) hA.compl
        fun ω hω ↦ not_lt.mp hω
    simpa [setIntegral_const, smul_eq_mul, hAc_real, mul_comm] using h1
  have ht_le_M : t ≤ ∫ ω, S ω ∂(P[| A]) := by
    rw [← hcond_mul, mul_comm t q] at ht_le_A
    exact le_of_mul_le_mul_left ht_le_A hq_pos
  have hsplit : ∫ ω, S ω ∂P = (∫ ω in A, S ω ∂P) + (∫ ω in Aᶜ, S ω ∂P) :=
    (integral_add_compl hA hS_int).symm
  have hM_mul : t * (1 - q) ≤ (∫ ω, S ω ∂(P[| A])) * (1 - q) :=
    mul_le_mul_of_nonneg_right ht_le_M h1q_nonneg
  linarith

/-- **Lower bound on $\mathrm{MES}_p(X_j, S)$ under common linear conditional expectation**:
for nonnegative or nonpositive integrable risks with non-constant sum `S = aggRisk X`,
`P (S ⁻¹' Set.Ioi (varRisk P p S)) ≠ 0`, and common affine conditional expectation
`P[X i | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω`, we have
`∫ ω, X j ω ∂P ≤ mesRisk P p (X j) S`. -/
theorem linear_condExp_mesRisk_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {X : Fin d → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_int : ∀ i, Integrable (X i) P)
    {p : ℝ}
    (hpos : P (aggRisk X ⁻¹' Set.Ioi (varRisk P p (aggRisk X))) ≠ 0)
    (hsign : (∀ i, 0 ≤ᵐ[P] X i) ∨ (∀ i, X i ≤ᵐ[P] 0))
    (hlin : ∃ α β : ℝ, ∀ i : Fin d,
      P[X i | MeasurableSpace.comap (aggRisk X) inferInstance] =ᵐ[P]
        fun ω ↦ α + β * aggRisk X ω)
    (hnonconst : ¬ ∃ c : ℝ, aggRisk X =ᵐ[P] fun _ ↦ c) (j : Fin d) :
    ∫ ω, X j ω ∂P ≤ mesRisk P p (X j) (aggRisk X) := by
  have hsum_ne := sum_integral_ne_zero_of_sign_of_nonconst hX_int hsign hnonconst
  rcases hlin with ⟨α, β, hlin⟩
  obtain ⟨_, _, _, hβ_nonneg⟩ :=
    linear_condExp_params_of_nonconst hX_meas hX_int hsum_ne hlin hnonconst j
  have hS_meas : Measurable (aggRisk X) := measurable_aggRisk hX_meas
  have hS_int : Integrable (aggRisk X) P :=
    integrable_finsetSum' P Finset.univ fun i _ ↦ hX_int i
  have hwipm := wipm_mesRisk j (hX_int j) hS_meas hS_int p hpos (hlin j)
  have hS_le : ∫ ω, aggRisk X ω ∂P ≤ mesRisk P p (aggRisk X) (aggRisk X) := by
    rw [mesRisk_apply]
    exact integral_le_integral_cond_Ioi hS_meas hS_int (rvValueAtRisk P p (aggRisk X)) hpos
  have hprod : 0 ≤ β * (mesRisk P p (aggRisk X) (aggRisk X) - ∫ ω, aggRisk X ω ∂P) :=
    mul_nonneg hβ_nonneg (sub_nonneg.mpr hS_le)
  linarith

private lemma esRisk_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Fin d → Ω → ℝ}
    (hX_int : ∀ i, Integrable (X i) P) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    esRisk P p (aggRisk X) ≤ ∑ i : Fin d, esRisk P p (X i) := by
  classical
  have hind : ∀ s : Finset (Fin d),
      Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P ∧
        rvExpectedShortfall P p (fun ω ↦ ∑ i ∈ s, X i ω) ≤
          ∑ i ∈ s, rvExpectedShortfall P p (X i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨integrable_zero Ω ℝ P, ?_⟩
      rw [Finset.sum_empty]
      exact (rvExpectedShortfall_zero hp).le
    | insert a t ha ih =>
      have hsum_fn : (fun ω ↦ ∑ i ∈ insert a t, X i ω) =
          X a + fun ω ↦ ∑ i ∈ t, X i ω := by
        ext ω
        exact Finset.sum_insert ha
      rw [hsum_fn, Finset.sum_insert ha]
      exact ⟨(hX_int a).add ih.1,
        (rvExpectedShortfall_add_le hp (hX_int a) ih.1).trans (add_le_add le_rfl ih.2)⟩
  simpa only [esRisk_def, aggRisk_def] using (hind Finset.univ).2

/-- **Proportionality identity and upper bound on $\mathrm{MES}_p(X_j, S)$**:
for nonnegative or nonpositive integrable risks with `cdf (P.map S) (varRisk P p S) = p`
(`p ∈ Set.Ioo 0 1`) and common affine conditional expectation
`P[X i | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω`, we have
`mesRisk P p (X j) S = ((∫ ω, X j ω ∂P) / ∑ i, ∫ ω, X i ω ∂P) * esRisk P p S` and
`mesRisk P p (X j) S ≤ ((∫ ω, X j ω ∂P) / ∑ i, ∫ ω, X i ω ∂P) * ∑ i, esRisk P p (X i)`. -/
theorem linear_condExp_mesRisk_upper_of_cdf_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {X : Fin d → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_int : ∀ i, Integrable (X i) P)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p)
    (hsign : (∀ i, 0 ≤ᵐ[P] X i) ∨ (∀ i, X i ≤ᵐ[P] 0))
    (hlin : ∃ α β : ℝ, ∀ i : Fin d,
      P[X i | MeasurableSpace.comap (aggRisk X) inferInstance] =ᵐ[P]
        fun ω ↦ α + β * aggRisk X ω)
    (j : Fin d) :
    mesRisk P p (X j) (aggRisk X) =
      ((∫ ω, X j ω ∂P) / ∑ i : Fin d, ∫ ω, X i ω ∂P) * esRisk P p (aggRisk X) ∧
    mesRisk P p (X j) (aggRisk X) ≤
      ((∫ ω, X j ω ∂P) / ∑ i : Fin d, ∫ ω, X i ω ∂P) * ∑ i : Fin d, esRisk P p (X i) := by
  have hS_meas : Measurable (aggRisk X) := measurable_aggRisk hX_meas
  have hS_int : Integrable (aggRisk X) P :=
    integrable_finsetSum' P Finset.univ fun i _ ↦ hX_int i
  have hnonconst := not_exists_ae_eq_const_of_cdf_eq hS_meas hp hcdf
  have hsum_ne := sum_integral_ne_zero_of_sign_of_nonconst hX_int hsign hnonconst
  rcases hlin with ⟨α, β, hlin⟩
  obtain ⟨hα, _, hβ_ratio, hβ_nonneg⟩ :=
    linear_condExp_params_of_nonconst hX_meas hX_int hsum_ne hlin hnonconst j
  have hwipm := wipm_mesRisk_eq_esRisk j (hX_int j) hS_meas hS_int hp hcdf (hlin j)
  have hmean_j : ∫ ω, X j ω ∂P = β * ∫ ω, aggRisk X ω ∂P := by
    simpa [hα] using integral_eq_of_condExp_eq_affine (hX_int j) hS_meas (hlin j)
  have heq : mesRisk P p (X j) (aggRisk X) =
      ((∫ ω, X j ω ∂P) / ∑ i : Fin d, ∫ ω, X i ω ∂P) * esRisk P p (aggRisk X) := by
    conv_lhs => rw [hwipm, hmean_j]
    rw [← hβ_ratio]
    ring
  refine ⟨heq, ?_⟩
  have hratio_nonneg : 0 ≤ (∫ ω, X j ω ∂P) / ∑ i : Fin d, ∫ ω, X i ω ∂P :=
    hβ_ratio ▸ hβ_nonneg
  rw [heq]
  exact mul_le_mul_of_nonneg_left (esRisk_sum_le hX_int hp) hratio_nonneg

/-- **Comonotonic additivity of Expected Shortfall**: for any `d`-tuple of integrable real
probability laws `F : Fin d → Measure ℝ` and `p ∈ Set.Ioo 0 1`,
`esRisk unitUniformMeasure p (aggRisk fun i u ↦ (F i).quantile u)` equals
`∑ i, esRisk unitUniformMeasure p (fun u ↦ (F i).quantile u)`. -/
theorem esRisk_comonotone_sum
    {d : ℕ} {F : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)]
    (hF_int : ∀ i, Integrable id (F i)) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    esRisk unitUniformMeasure p (aggRisk fun i u ↦ (F i).quantile u) =
      ∑ i : Fin d, esRisk unitUniformMeasure p (fun u ↦ (F i).quantile u) := by
  let f : ℝ → ℝ := fun u ↦ ∑ i : Fin d, (F i).quantile u
  have hf_mono : MonotoneOn f (Set.Ioo 0 1) := fun u hu v hv huv ↦
    Finset.sum_le_sum fun i _ ↦ Measure.monotoneOn_quantile (F i) hu hv huv
  have hae_Ioo : (unitUniformMeasure.map f).quantile =ᵐ[volume.restrict (Set.Ioo p 1)] f := by
    have hae' : ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 1)),
        (unitUniformMeasure.map f).quantile u = f u := by
      simpa only [Filter.EventuallyEq, unitUniformMeasure_eq_Ioo] using
        Measure.quantile_map_volume_Ioo_ae hf_mono
    change ∀ᵐ u ∂(volume.restrict (Set.Ioo p 1)), (unitUniformMeasure.map f).quantile u = f u
    rw [ae_restrict_iff' measurableSet_Ioo] at hae' ⊢
    exact hae'.mono fun u hu hup ↦ hu ⟨hp.1.trans hup.1, hup.2⟩
  have hq_int : ∀ i : Fin d, IntegrableOn (fun u ↦ (F i).quantile u) (Set.Ioo p 1) volume :=
    fun i ↦ ((Measure.integrableOn_quantile_iff (F i)).mpr (hF_int i)).mono_set
      (Set.Ioo_subset_Ioo hp.1.le le_rfl)
  have hmap_q : ∀ i : Fin d, unitUniformMeasure.map (fun u ↦ (F i).quantile u) = F i := by
    intro i
    rw [unitUniformMeasure_eq_Ioo]
    exact Measure.map_quantile_volume_Ioo (F i)
  rw [esRisk_apply]
  change (1 - p)⁻¹ * ∫ u in Set.Ioo p 1, (unitUniformMeasure.map f).quantile u = _
  rw [integral_congr_ae hae_Ioo,
    integral_finsetSum Finset.univ fun i _ ↦ hq_int i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [esRisk_apply, hmap_q i]

/-- **Constrained lower bound on $\mathrm{MES}_p$**: when `linearCondContMesSet F j p` is
nonempty and the integrable marginals `F i` are all supported on `[0, ∞)` (or all on `(-∞, 0]`),
`∫ x, x ∂(F j) ≤ linearCondLowerBound F j p`. -/
theorem mu_le_linearCondLowerBound
    {d : ℕ} {F : Fin d → Measure ℝ}
    (hF_int : ∀ i, Integrable id (F i))
    (hF_sign : (∀ i, ∀ᵐ x ∂(F i), 0 ≤ x) ∨ (∀ i, ∀ᵐ x ∂(F i), x ≤ 0))
    (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hne : (linearCondContMesSet F j p).Nonempty) :
    ∫ x, x ∂(F j) ≤ linearCondLowerBound F j p := by
  refine le_csInf hne ?_
  rintro r ⟨Ω, _, P, _, X, hX_meas, hX_map, hlin, hcdf, rfl⟩
  have hX_int : ∀ i, Integrable (X i) P := fun i ↦
    (integrable_map_measure aestronglyMeasurable_id (hX_meas i).aemeasurable).mp
      (hX_map i ▸ hF_int i)
  have hsign := ae_sign_of_map hX_meas hX_map hF_sign
  have hS_meas : Measurable (aggRisk X) := measurable_aggRisk hX_meas
  have hcdf' : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p := hcdf
  have hpos := prob_Ioi_varRisk_ne_zero_of_cdf_eq hS_meas hp hcdf'
  have hnonconst := not_exists_ae_eq_const_of_prob_Ioi_ne_zero hS_meas hp hpos
  have hlow := linear_condExp_mesRisk_lower hX_meas hX_int hpos hsign hlin hnonconst j
  have hμ_j : ∫ ω, X j ω ∂P = ∫ x, x ∂(F j) := by
    rw [← hX_map j]
    exact (integral_map (hX_meas j).aemeasurable aestronglyMeasurable_id).symm
  rw [hμ_j] at hlow
  exact hlow

private lemma mem_linearCondContMesSet_le
    {d : ℕ} {F : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)]
    (hF_int : ∀ i, Integrable id (F i))
    (hF_sign : (∀ i, ∀ᵐ x ∂(F i), 0 ≤ x) ∨ (∀ i, ∀ᵐ x ∂(F i), x ≤ 0))
    (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {r : ℝ} (hr : r ∈ linearCondContMesSet F j p) :
    r ≤ ((∫ x, x ∂(F j)) / ∑ i : Fin d, ∫ x, x ∂(F i)) *
      ∑ i : Fin d, esRisk unitUniformMeasure p (fun u ↦ (F i).quantile u) := by
  rcases hr with ⟨Ω, _, P, _, X, hX_meas, hX_map, hlin, hcdf, rfl⟩
  have hX_int : ∀ i, Integrable (X i) P := fun i ↦
    (integrable_map_measure aestronglyMeasurable_id (hX_meas i).aemeasurable).mp
      (hX_map i ▸ hF_int i)
  have hsign := ae_sign_of_map hX_meas hX_map hF_sign
  have hcdf' : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p := hcdf
  have hup := (linear_condExp_mesRisk_upper_of_cdf_eq hX_meas hX_int hp hcdf' hsign hlin j).2
  have hμ_eq : ∀ i, ∫ ω, X i ω ∂P = ∫ x, x ∂(F i) := fun i ↦ by
    rw [← hX_map i]
    exact (integral_map (hX_meas i).aemeasurable aestronglyMeasurable_id).symm
  have hes_eq : ∀ i, esRisk P p (X i) =
      esRisk unitUniformMeasure p (fun u ↦ (F i).quantile u) := fun i ↦ by
    rw [esRisk_def, rvExpectedShortfall_def]
    dsimp only
    rw [hX_map i, esRisk_def, rvExpectedShortfall_def]
    dsimp only
    rw [unitUniformMeasure_eq_Ioo, Measure.map_quantile_volume_Ioo (F i)]
  simpa only [mesRisk_def, hμ_eq, hes_eq] using hup

/-- **Constrained upper bound on $\mathrm{MES}_p$**: when `linearCondContMesSet F j p` is
nonempty and the integrable marginals `F i` are all supported on `[0, ∞)` (or all on `(-∞, 0]`),
`linearCondUpperBound F j p` is bounded above by the proportional sum of marginal expected
shortfalls. -/
theorem linearCondUpperBound_le
    {d : ℕ} {F : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)]
    (hF_int : ∀ i, Integrable id (F i))
    (hF_sign : (∀ i, ∀ᵐ x ∂(F i), 0 ≤ x) ∨ (∀ i, ∀ᵐ x ∂(F i), x ≤ 0))
    (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hne : (linearCondContMesSet F j p).Nonempty) :
    linearCondUpperBound F j p ≤
      ((∫ x, x ∂(F j)) / ∑ i : Fin d, ∫ x, x ∂(F i)) *
        ∑ i : Fin d, esRisk unitUniformMeasure p (fun u ↦ (F i).quantile u) :=
  csSup_le hne fun _ hr ↦ mem_linearCondContMesSet_le hF_int hF_sign j hp hr

private lemma aggRisk_const_eq (d : ℕ) (f : ℝ → ℝ) :
    aggRisk (fun _ : Fin d ↦ f) = fun u ↦ (d : ℝ) * f u := by
  ext u
  simp [aggRisk_apply]

private lemma comonotone_const_cdf_eq
    {d : ℕ} (hd_pos : 0 < d) {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF_cont : Continuous (cdf F)) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    cdf (unitUniformMeasure.map (aggRisk fun _ : Fin d ↦ fun u ↦ F.quantile u))
      (rvValueAtRisk unitUniformMeasure p (aggRisk fun _ : Fin d ↦ fun u ↦ F.quantile u)) = p := by
  let X : Fin d → ℝ → ℝ := fun _ u ↦ F.quantile u
  have hc_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hS_eq : aggRisk X = fun u ↦ (d : ℝ) * F.quantile u := aggRisk_const_eq d F.quantile
  have hS_map : unitUniformMeasure.map (aggRisk X) = F.map (fun x : ℝ ↦ (d : ℝ) * x) := by
    have hcomp : aggRisk X = (fun x : ℝ ↦ (d : ℝ) * x) ∘ F.quantile := hS_eq
    rw [hcomp, ← Measure.map_map (by fun_prop) (Measure.measurable_quantile F),
      unitUniformMeasure_eq_Ioo, Measure.map_quantile_volume_Ioo F]
  have hS_cdf : ∀ t : ℝ, cdf (unitUniformMeasure.map (aggRisk X)) t = cdf F (t / (d : ℝ)) := by
    intro t
    rw [hS_map, Measure.cdf_map F (fun x : ℝ ↦ (d : ℝ) * x) (by fun_prop) t]
    have hpre : (fun x : ℝ ↦ (d : ℝ) * x) ⁻¹' Set.Iic t = Set.Iic (t / (d : ℝ)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic]
      rw [mul_comm]
      exact (le_div_iff₀ hc_pos).symm
    rw [hpre, ← cdf_eq_real]
  have hS_cdf_cont : Continuous (cdf (unitUniformMeasure.map (aggRisk X))) := by
    rw [funext hS_cdf]
    exact hF_cont.comp (continuous_id.div_const (d : ℝ))
  exact cdf_rvValueAtRisk_eq_of_continuous_cdf hS_cdf_cont hp

private lemma comonotone_const_condExp
    {d : ℕ} (hd_pos : 0 < d) {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF_int : Integrable id F) :
    let X : Fin d → ℝ → ℝ := fun _ u ↦ F.quantile u
    ∃ α β : ℝ, ∀ i : Fin d,
      unitUniformMeasure[X i | MeasurableSpace.comap (aggRisk X) inferInstance] =ᵐ[
        unitUniformMeasure] fun u ↦ α + β * aggRisk X u := by
  intro X
  have hc_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hX_meas : ∀ i, Measurable (X i) := fun _ ↦ Measure.measurable_quantile F
  have hX_map : ∀ i, unitUniformMeasure.map (X i) = F := fun _ ↦ by
    rw [unitUniformMeasure_eq_Ioo]
    exact Measure.map_quantile_volume_Ioo F
  have hS_eq : aggRisk X = fun u ↦ (d : ℝ) * F.quantile u := aggRisk_const_eq d F.quantile
  have hS_meas : Measurable (aggRisk X) := measurable_aggRisk hX_meas
  refine ⟨0, (d : ℝ)⁻¹, fun i ↦ ?_⟩
  have hXi_eq : X i = fun u ↦ (d : ℝ)⁻¹ * aggRisk X u := by
    ext u
    rw [hS_eq, inv_mul_cancel_left₀ hc_pos.ne']
  have hXi_mS : StronglyMeasurable[MeasurableSpace.comap (aggRisk X) inferInstance] (X i) := by
    rw [hXi_eq]
    exact (measurable_const.mul (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hXi_int : Integrable (X i) unitUniformMeasure :=
    (integrable_map_measure aestronglyMeasurable_id (hX_meas i).aemeasurable).mp
      (hX_map i ▸ hF_int)
  have hce := condExp_of_stronglyMeasurable hS_meas.comap_le hXi_mS hXi_int
  refine Filter.Eventually.of_forall fun u ↦ ?_
  dsimp only
  rw [hce, zero_add]
  exact congrFun hXi_eq u

/-- For an equal-marginal tuple `fun _ : Fin d ↦ F` with continuous CDF `cdf F`, the comonotonic
quantile vector `fun _ u ↦ F.quantile u` on `(ℝ, unitUniformMeasure)` belongs to
`linearCondContMesSet (fun _ : Fin d ↦ F) j p`. -/
theorem comonotone_mem_linearCondContMesSet
    {d : ℕ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF_cont : Continuous (cdf F)) (hF_int : Integrable id F)
    (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    mesRisk unitUniformMeasure p (fun u ↦ F.quantile u)
        (aggRisk fun _ : Fin d ↦ fun u ↦ F.quantile u) ∈
      linearCondContMesSet (fun _ : Fin d ↦ F) j p := by
  let X : Fin d → ℝ → ℝ := fun _ u ↦ F.quantile u
  have hd_pos : 0 < d := Fin.pos j
  have hX_meas : ∀ i, Measurable (X i) := fun _ ↦ Measure.measurable_quantile F
  have hX_map : ∀ i, unitUniformMeasure.map (X i) = F := fun _ ↦ by
    rw [unitUniformMeasure_eq_Ioo]
    exact Measure.map_quantile_volume_Ioo F
  exact ⟨ℝ, inferInstance, unitUniformMeasure, inferInstance, X, hX_meas, hX_map,
    comonotone_const_condExp hd_pos hF_int, comonotone_const_cdf_eq hd_pos hF_cont hp, rfl⟩

/-- **Attainment of the constrained upper bound by the comonotonic quantile vector**:
when `F` has a continuous CDF, finite first moment, and nonnegative (or nonpositive) support,
`linearCondUpperBound (fun _ : Fin d ↦ F) j p` equals the proportional sum of marginal
expected shortfalls and is attained in `linearCondContMesSet (fun _ : Fin d ↦ F) j p`. -/
theorem linearCondUpperBound_eq_of_continuous
    {d : ℕ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF_cont : Continuous (cdf F)) (hF_int : Integrable id F)
    (hF_sign : (∀ᵐ x ∂F, 0 ≤ x) ∨ (∀ᵐ x ∂F, x ≤ 0))
    (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    linearCondUpperBound (fun _ : Fin d ↦ F) j p =
      ((∫ x, x ∂F) / ∑ _ : Fin d, ∫ x, x ∂F) *
        ∑ _ : Fin d, esRisk unitUniformMeasure p (fun u ↦ F.quantile u) ∧
    linearCondUpperBound (fun _ : Fin d ↦ F) j p ∈
      linearCondContMesSet (fun _ : Fin d ↦ F) j p := by
  let X : Fin d → ℝ → ℝ := fun _ u ↦ F.quantile u
  have hd_pos : 0 < d := Fin.pos j
  have hmem := comonotone_mem_linearCondContMesSet hF_cont hF_int j hp
  have hF_sign' : (∀ i : Fin d, ∀ᵐ x ∂((fun _ : Fin d ↦ F) i), 0 ≤ x) ∨
      (∀ i : Fin d, ∀ᵐ x ∂((fun _ : Fin d ↦ F) i), x ≤ 0) :=
    hF_sign.elim (fun h ↦ Or.inl fun _ ↦ h) (fun h ↦ Or.inr fun _ ↦ h)
  have hup := linearCondUpperBound_le (F := fun _ : Fin d ↦ F) (fun _ ↦ hF_int)
    hF_sign' j hp ⟨_, hmem⟩
  have hX_meas : ∀ i, Measurable (X i) := fun _ ↦ Measure.measurable_quantile F
  have hX_map : ∀ i, unitUniformMeasure.map (X i) = F := fun _ ↦ by
    rw [unitUniformMeasure_eq_Ioo]
    exact Measure.map_quantile_volume_Ioo F
  have hX_int : ∀ i, Integrable (X i) unitUniformMeasure := fun i ↦
    (integrable_map_measure aestronglyMeasurable_id (hX_meas i).aemeasurable).mp
      (hX_map i ▸ hF_int)
  have hsign_U := ae_sign_of_map hX_meas hX_map hF_sign'
  have hcdf : cdf (unitUniformMeasure.map (aggRisk X))
      (varRisk unitUniformMeasure p (aggRisk X)) = p :=
    comonotone_const_cdf_eq hd_pos hF_cont hp
  have hlin := comonotone_const_condExp (d := d) hd_pos hF_int
  have hmes_eq := (linear_condExp_mesRisk_upper_of_cdf_eq
    hX_meas hX_int hp hcdf hsign_U hlin j).1
  have hμ_eq : ∀ i, ∫ u, X i u ∂unitUniformMeasure = ∫ x, x ∂F := fun i ↦ by
    rw [← hX_map i]
    exact (integral_map (hX_meas i).aemeasurable aestronglyMeasurable_id).symm
  have hes_sum : esRisk unitUniformMeasure p (aggRisk X) =
      ∑ _ : Fin d, esRisk unitUniformMeasure p (fun u ↦ F.quantile u) :=
    esRisk_comonotone_sum (F := fun _ : Fin d ↦ F) (fun _ ↦ hF_int) hp
  have hR_eq : mesRisk unitUniformMeasure p (X j) (aggRisk X) =
      ((∫ x, x ∂F) / ∑ _ : Fin d, ∫ x, x ∂F) *
        ∑ _ : Fin d, esRisk unitUniformMeasure p (fun u ↦ F.quantile u) := by
    rw [hmes_eq, hes_sum]
    simp only [hμ_eq]
  have hR_mem : (((∫ x, x ∂F) / ∑ _ : Fin d, ∫ x, x ∂F) *
      ∑ _ : Fin d, esRisk unitUniformMeasure p (fun u ↦ F.quantile u)) ∈
      linearCondContMesSet (fun _ : Fin d ↦ F) j p :=
    hR_eq ▸ hmem
  have hbdd : BddAbove (linearCondContMesSet (fun _ : Fin d ↦ F) j p) :=
    ⟨_, fun _ hr ↦ mem_linearCondContMesSet_le (F := fun _ : Fin d ↦ F)
      (fun _ ↦ hF_int) hF_sign' j hp hr⟩
  have hsup_eq : linearCondUpperBound (fun _ : Fin d ↦ F) j p =
      ((∫ x, x ∂F) / ∑ _ : Fin d, ∫ x, x ∂F) *
        ∑ _ : Fin d, esRisk unitUniformMeasure p (fun u ↦ F.quantile u) :=
    le_antisymm hup (le_csSup hbdd hR_mem)
  exact ⟨hsup_eq, hsup_eq ▸ hR_mem⟩

end NonnegativeAndNonpositive

/-! ### 4. Intended-Domain Witnesses -/

section Witnesses

/-- **Intended-domain witness for bivariate normal constrained $\mathrm{MES}$ bounds**:
for `(X, S) ~ N_2((1, 2), bivariateNormalCov 3 2 (1 / 2))` at confidence level `p = 1 / 2`,
the covariance matrix is positive semidefinite, `P[X | comap S _] =ᵐ[P] -1 / 2 + (3 / 4) * S`,
`mesRisk P (1 / 2) X S = 1 + 3 * (√(2 * Real.pi))⁻¹`, and both correlation bounds hold. -/
theorem exists_bivariateNormal_mesRisk_witness :
    let P := multivariateGaussian (bivariateNormalMean 1 2) (bivariateNormalCov 3 2 (1 / 2))
    let X : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ ω 0
    let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ ω 1
    (bivariateNormalCov 3 2 (1 / 2)).PosSemidef ∧
      (P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ -1 / 2 + (3 / 4) * S ω) ∧
      mesRisk P (1 / 2) X S = 1 + 3 * (√(2 * Real.pi))⁻¹ ∧
      1 - (3 / 2) * (esRisk P (1 / 2) S - 2) ≤ mesRisk P (1 / 2) X S ∧
      mesRisk P (1 / 2) X S ≤ 1 + (3 / 2) * (esRisk P (1 / 2) S - 2) := by
  intro P X S
  have hρ : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hpsd := posSemidef_bivariateNormalCov 3 2 hρ
  have hcond :
      P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ -1 / 2 + (3 / 4) * S ω := by
    have h := bivariateNormal_condExp_eq 1 2 3 (by norm_num : (0 : ℝ) < 2) hρ
    refine h.mono fun ω hω ↦ ?_
    rw [hω]
    ring
  have hexp : mesRisk P (1 / 2) X S = 1 + 3 * (√(2 * Real.pi))⁻¹ := by
    have h := bivariateNormal_mesRisk_explicit 1 2 3 (by norm_num : (0 : ℝ) < 2) hρ hp
    have hq0 : (gaussianReal 0 1).quantile (1 / 2) = 0 := by
      rw [TauCeti.Probability.quantile_gaussianReal_zero_one hp]
      norm_num
    rw [h, hq0, TauCeti.Probability.gaussianPDFReal_zero_one 0]
    norm_num
    ring
  have hbnds := bivariateNormal_mesRisk_bounds 1 2 (by norm_num : (0 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) < 2) hρ hp
  have hb1 : 1 - (3 / 2) * (esRisk P (1 / 2) S - 2) ≤ mesRisk P (1 / 2) X S := by
    simpa [P, X, S] using hbnds.1
  have hb2 : mesRisk P (1 / 2) X S ≤ 1 + (3 / 2) * (esRisk P (1 / 2) S - 2) := by
    simpa [P, X, S] using hbnds.2
  exact ⟨hpsd, hcond, hexp, hb1, hb2⟩

private lemma quantile_unitUniformMeasure_eq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    unitUniformMeasure.quantile u = u := by
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [Measure.quantile_le_iff unitUniformMeasure hu.1 hu.2, cdf_unitUniformMeasure,
    le_max_iff, or_iff_right (not_le.mpr hu.1), le_min_iff, and_iff_left hu.2.le]

/-- **Intended-domain witness for a 3-risk uniform portfolio**:
for `d = 3` standard uniform marginals `unitUniformMeasure` at `p = 3 / 4`,
`linearCondContMesSet` is nonempty, `1 / 2 ≤ linearCondLowerBound`, and
`linearCondUpperBound = 7 / 8` is attained by the comonotonic quantile vector. -/
theorem exists_uniform_three_linearCond_witness (j : Fin 3) :
    let F : Fin 3 → Measure ℝ := fun _ ↦ unitUniformMeasure
    (linearCondContMesSet F j (3 / 4)).Nonempty ∧
      1 / 2 ≤ linearCondLowerBound F j (3 / 4) ∧
      linearCondUpperBound F j (3 / 4) = 7 / 8 ∧
      7 / 8 ∈ linearCondContMesSet F j (3 / 4) := by
  intro F
  have hp : (3 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hcont : Continuous (cdf unitUniformMeasure) :=
    continuous_cdf_of_nullSingletonClass unitUniformMeasure
  have hint : Integrable id unitUniformMeasure := by
    rw [unitUniformMeasure_def]
    exact continuous_id.continuousOn.integrableOn_Icc
  have hsign : ∀ᵐ x ∂unitUniformMeasure, (0 : ℝ) ≤ x :=
    ae_mem_Icc_unitUniformMeasure.mono fun _ hx ↦ hx.1
  have hmean : ∫ x : ℝ, x ∂unitUniformMeasure = 1 / 2 := by
    rw [integral_unitUniformMeasure]
    simp
  have hes : esRisk unitUniformMeasure (3 / 4) (fun u ↦ unitUniformMeasure.quantile u) = 7 / 8 := by
    rw [esRisk_apply]
    have hmap : unitUniformMeasure.map (fun u ↦ unitUniformMeasure.quantile u) =
        unitUniformMeasure := by
      simpa only [unitUniformMeasure_eq_Ioo] using
        Measure.map_quantile_volume_Ioo unitUniformMeasure
    have hcongr : Set.EqOn (fun u ↦ unitUniformMeasure.quantile u) id (Set.Ioo (3 / 4 : ℝ) 1) :=
      fun u hu ↦ quantile_unitUniformMeasure_eq ⟨by linarith [hu.1], hu.2⟩
    rw [hmap, setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    simp
    norm_num
  have hlow := mu_le_linearCondLowerBound (F := F) (fun _ ↦ hint)
    (Or.inl fun _ ↦ hsign) j hp ⟨_, comonotone_mem_linearCondContMesSet hcont hint j hp⟩
  rw [hmean] at hlow
  obtain ⟨hup_eq, hup_mem⟩ :=
    linearCondUpperBound_eq_of_continuous (d := 3) hcont hint (Or.inl hsign) j hp
  change linearCondUpperBound F j (3 / 4) = _ at hup_eq
  change linearCondUpperBound F j (3 / 4) ∈ linearCondContMesSet F j (3 / 4) at hup_mem
  have hrhs : ((∫ x : ℝ, x ∂unitUniformMeasure) / ∑ _ : Fin 3, ∫ x : ℝ, x ∂unitUniformMeasure) *
      ∑ _ : Fin 3, esRisk unitUniformMeasure (3 / 4) (fun u ↦ unitUniformMeasure.quantile u) =
      7 / 8 := by
    rw [hmean, hes]
    norm_num
  rw [hrhs] at hup_eq
  rw [hup_eq] at hup_mem
  exact ⟨⟨_, hup_mem⟩, hlow, hup_eq, hup_mem⟩

end Witnesses

end Papers.arxiv_2504_19953
