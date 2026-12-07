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

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2504_19953.FactorModels
public import Papers.arxiv_2504_19953.LinearConditionalExpectation
public import Papers.arxiv_2504_19953.SharpnessAndErrata
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.LowDimension
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Analytical Worked Examples from Sections 2–4

Formalization of the analytical worked examples from Chen, Furman, and Lin,
*Static marginal expected shortfall: Systemic risk measurement under dependence uncertainty*
(`arXiv:2504.19953v2`), strictly under standard Lean axioms.

## Main declarations

* `lesRisk_unitUniformMeasure`, `esRisk_unitUniformMeasure`,
  `unconstrainedContLowerBound_uniform`, `unconstrainedContUpperBound_uniform`:
  exact $\mathrm{LES}_{1-p}$, $\mathrm{ES}_p$, and unconstrained bounds for standard uniform risks
  (Example 2.3 and Example 4.1).
* `example22_dominant_std_antimonotone_coupling`,
  `exists_normal_dominant_std_mesRisk_lt_esRisk`: general $d$-dimensional Example 2.2
  comonotone-aggregate evaluation showing attainment of $M_j^{\mathrm{cont}}(p)$ and verified
  counterexample proving $m_2^{\mathrm{cont}}(p) < M_2^{\mathrm{cont}}(p)$ strictly.
* `twoNormalAbrmUpperCoeff`, `twoNormalAbrmLowerCoeff`, `twoNormalAbrm_comonotone_mesRisk`,
  `twoNormalAbrm_antimonotone_mesRisk`, `twoNormalAbrm_depUncertaintySpread_eq`,
  `twoNormalAbrmUpperCoeff_diag`, `twoNormalAbrmLowerCoeff_diag`,
  `twoNormalAbrmUpperCoeff_neg`: conditional comonotone/antimonotone normal $\mathrm{ABRM}$
  coefficients and $p$-invariance of $\delta_{j,p}$ (Example `\label{two normal example}`; full
  `abrmRisk` wiring and $Y$-dependent refutations of $m_j^f, M_j^f$ live in
  `GaussianAbrmExamples`).
* `mbbrm_expMeasure_law`, `varRisk_expMeasure`, `esRisk_expMeasure`: exponential
  minimum-based marginal law $\min(\mathrm{Exp}(\lambda_0), \mathrm{Exp}(\lambda)) \sim
  \mathrm{Exp}(\lambda_0 + \lambda)$ and exact $\mathrm{VaR}_p$ / $\mathrm{ES}_p$ formulas
  (Example `\label{exponential example}`; upper bounds and $m_j, m_j^f$ refutations live in
  `ExponentialMbbrmExample`).
* `uniformMixingCopula`, `uniformMixingCopula_map_eq`, `uniformMixingCopula_sum_eq`,
  `isJointlyMixableTupleWith_uniform_three`, `linearCond_uniform_three_bounds`,
  `depUncertaintySpread_uniform_three`, `uniformMixingCopula_degenerate_mesRisk`,
  `exists_heterogeneous_no_common_linear_condExp`: three-risk standard uniform mixing copula with
  joint center $3 / 2$, constrained bounds for all $p \in (0, 1)$, $p$-invariant spread
  $\delta_{j,p} = 1 / 2$ (Example `\label{unif example}`; exact $m_j^l(p) = 1 / 2$ and wired
  spread live in `UniformLinearCondExample`), and counterexamples to Theorem 4.2 edge cases.

## Source correspondence

* Section 2.3 (Examples 2.2 and 2.3), Section 3.1 (Example `\label{two normal example}`),
  Section 3.3 (Example `\label{exponential example}`), and Section 4 (Example
  `\label{unif example}`) of `MES_under_dependence_uncertainty_v4.tex` (`arXiv:2504.19953v2`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19953

/-! ### 1. Standard Uniform Risk Measures and Example 2.3 -/

section UniformExample

private lemma quantile_unitUniform_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    unitUniformMeasure.quantile u = u := by
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [Measure.quantile_le_iff unitUniformMeasure hu.1 hu.2, cdf_unitUniformMeasure,
    le_max_iff, or_iff_right (not_le.mpr hu.1), le_min_iff, and_iff_left hu.2.le]

/-- Exact left expected shortfall for a standard uniform risk:
`LES_{1 - p}(Unif[0, 1]) = (1 - p) / 2` for `p ∈ (0, 1)` (Example 2.3). -/
theorem lesRisk_unitUniformMeasure {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    lesRisk unitUniformMeasure (1 - p) id = (1 - p) / 2 := by
  have hp' : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hint : Integrable id unitUniformMeasure := by
    rw [unitUniformMeasure_def]; exact continuous_id.continuousOn.integrableOn_Icc
  have hcdf : cdf (unitUniformMeasure.map id) (rvValueAtRisk unitUniformMeasure (1 - p) id) =
      1 - p :=
    cdf_rvValueAtRisk_eq_of_continuous_cdf
      (by rw [Measure.map_id]; exact continuous_cdf_of_nullSingletonClass unitUniformMeasure) hp'
  rw [lesRisk_def, leftExpectedShortfall_eq_quantile_integral hint hp' hcdf, Measure.map_id]
  have hcongr : Set.EqOn unitUniformMeasure.quantile id (Set.Ioo (0 : ℝ) (1 - p)) :=
    fun u hu ↦ quantile_unitUniform_of_mem_Ioo ⟨hu.1, hu.2.trans hp'.2⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hp'.1.le]
  simp only [id_eq, integral_id, zero_pow two_ne_zero, sub_zero]
  field_simp [hp'.1.ne']

/-- Exact expected shortfall for a standard uniform risk:
`ES_p(Unif[0, 1]) = (1 + p) / 2` for `p ∈ (0, 1)` (Example 4.1). -/
theorem esRisk_unitUniformMeasure {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    esRisk unitUniformMeasure p id = (1 + p) / 2 := by
  rw [esRisk_apply, Measure.map_id]
  have hcongr : Set.EqOn unitUniformMeasure.quantile id (Set.Ioo p 1) :=
    fun u hu ↦ quantile_unitUniform_of_mem_Ioo ⟨hp.1.trans hu.1, hu.2⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hp.2.le]
  simp only [id_eq, integral_id, one_pow]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.2.ne'
  field_simp [h1p]
  ring

/-- **Example 2.3**: for `d ≥ 3` standard uniform risks `U_i ~ Unif[0, 1]`, the unconstrained
continuous lower bound is `m_j^{cont}(p) = (1 - p) / 2`. -/
theorem unconstrainedContLowerBound_uniform {d : ℕ} (hd : 3 ≤ d) (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    unconstrainedContLowerBound (fun _ : Fin d ↦ unitUniformMeasure) j p = (1 - p) / 2 := by
  have hint : Integrable id unitUniformMeasure := by
    rw [unitUniformMeasure_def]; exact continuous_id.continuousOn.integrableOn_Icc
  have hcont : Continuous (cdf unitUniformMeasure) :=
    continuous_cdf_of_nullSingletonClass unitUniformMeasure
  have hsym : unitUniformMeasure.map (fun x : ℝ ↦ 2 * (1 / 2) - x) = unitUniformMeasure := by
    simpa [show (fun x : ℝ ↦ 2 * (1 / 2 : ℝ) - x) = fun x : ℝ ↦ 1 - x from by ext x; ring] using
      map_unitUniform_one_sub
  rw [unconstrainedContLowerBound_symmetric_eq_lesRisk hd unitUniformMeasure hint hcont (1 / 2)
    hsym j hp, ← lesRisk_def, lesRisk_unitUniformMeasure hp]

/-- **Unconstrained upper bound for standard uniform risks** (Example 4.1):
for `d ≥ 1` standard uniform risks, `M_j^{cont}(p) = (1 + p) / 2`. -/
theorem unconstrainedContUpperBound_uniform {d : ℕ} (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    unconstrainedContUpperBound (fun _ : Fin d ↦ unitUniformMeasure) j p = (1 + p) / 2 := by
  have hint : Integrable id unitUniformMeasure := by
    rw [unitUniformMeasure_def]; exact continuous_id.continuousOn.integrableOn_Icc
  have hcont : Continuous (cdf unitUniformMeasure) :=
    continuous_cdf_of_nullSingletonClass unitUniformMeasure
  rw [unconstrainedContUpperBound_eq_esRisk_of_continuous_cdf (fun _ : Fin d ↦ unitUniformMeasure) j
    hp hint (fun _ ↦ hcont), ← Measure.map_id (μ := unitUniformMeasure), ← esRisk_apply,
    esRisk_unitUniformMeasure hp]

end UniformExample

/-! ### 2. Example 2.2 Counterexample (Dominant Normal Standard Deviation) -/

section DominantNormalCounterexample

private lemma bivariateNormal_coord_law (μX μS σX : ℝ) {σS ρ : ℝ} (hρ : |ρ| ≤ 1) (k : Fin 2) :
    (multivariateGaussian (bivariateNormalMean μX μS) (bivariateNormalCov σX σS ρ)).map
        (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω k) =
      gaussianReal (bivariateNormalMean μX μS k) (bivariateNormalCov σX σS ρ k k).toNNReal := by
  let P := multivariateGaussian (bivariateNormalMean μX μS) (bivariateNormalCov σX σS ρ)
  have hCov : (bivariateNormalCov σX σS ρ).PosSemidef := posSemidef_bivariateNormalCov σX σS hρ
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ Unit :=
    fun ω ↦ WithLp.toLp 2 fun _ ↦ ω k
  have hψ_meas : Measurable ψ :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
  have h1 : P.map ψ =
      multivariateGaussian (WithLp.toLp 2 fun _ : Unit ↦ bivariateNormalMean μX μS k)
        ((bivariateNormalCov σX σS ρ).submatrix (fun _ : Unit ↦ k) (fun _ : Unit ↦ k)) :=
    TauCeti.Probability.map_comp_multivariateGaussian (bivariateNormalMean μX μS) hCov
      (fun _ : Unit ↦ k)
  rw [EuclideanSpace.multivariateGaussian_eq_map_single] at h1
  let evalUnit : EuclideanSpace ℝ Unit → ℝ := fun v ↦ v default
  have heval_meas : Measurable evalUnit := by fun_prop
  have hsingle_eq : (EuclideanSpace.single (default : Unit) : ℝ → EuclideanSpace ℝ Unit) =
      fun x ↦ WithLp.toLp 2 fun _ ↦ x := by
    ext x i; simp [Unique.eq_default i]
  have hsingle_meas : Measurable (EuclideanSpace.single (default : Unit) :
      ℝ → EuclideanSpace ℝ Unit) := by
    rw [hsingle_eq]
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have h2 := congrArg (Measure.map evalUnit) h1
  rw [Measure.map_map heval_meas hψ_meas, Measure.map_map heval_meas hsingle_meas] at h2
  have hcomp1 : evalUnit ∘ ψ = fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω k := rfl
  have hcomp2 : (evalUnit ∘ EuclideanSpace.single (default : Unit)) = id := by
    ext x; simp [evalUnit]
  rw [hcomp1, hcomp2, Measure.map_id] at h2
  simpa using h2

private lemma quantile_gaussianReal_std_one_sub {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).quantile (1 - u) = -(gaussianReal 0 1).quantile u := by
  have hu1 : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hu1,
    TauCeti.Probability.quantile_gaussianReal_zero_one hu,
    show 2 * (1 - u) - 1 = -(2 * u - 1) by ring, Real.erfInv_neg, mul_neg]

/-- **Example 2.2 (general $d$-dimensional dominant standard deviation)**: for
$X_i \sim N(\mu_i, \sigma_i^2)$ ($i \in \mathrm{Fin}\,d$) with $\sigma_i > 0$ and
$\sum_{i \ne j} \sigma_i < \sigma_j$, the antimonotone coupling
$X_j = \mu_j + \sigma_j \Phi^{-1}(1 - U)$ and $X_i = \mu_i + \sigma_i \Phi^{-1}(U)$ ($i \ne j$)
makes $S = \sum_i X_i$ a positive affine function of $X_j$ almost surely, so it attains the
upper bound $M_j^{\mathrm{cont}}(p) = \mathrm{ES}_p(X_j) > \mathrm{LES}_{1-p}(X_j)$ rather than
the lower bound. -/
theorem example22_dominant_std_antimonotone_coupling {d : ℕ} (j : Fin d) (μ σ : Fin d → ℝ)
    (hσ : ∀ i, 0 < σ i) (hdom : ∑ i ∈ Finset.univ.erase j, σ i < σ j)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let F : Fin d → Measure ℝ :=
      fun i ↦ gaussianReal (μ i) (NNReal.mk ((σ i) ^ 2) (sq_nonneg _))
    let X : Fin d → ℝ → ℝ := fun i u ↦
      if i = j then μ j + σ j * (gaussianReal 0 1).quantile (1 - u)
      else μ i + σ i * (gaussianReal 0 1).quantile u
    (∀ i, unitUniformMeasure.map (X i) = F i) ∧
    (aggRisk X =ᵐ[unitUniformMeasure] fun u ↦
      (∑ i : Fin d, μ i) +
        (σ j - ∑ i ∈ Finset.univ.erase j, σ i) * (gaussianReal 0 1).quantile (1 - u)) ∧
    cdf (unitUniformMeasure.map (aggRisk X)) (varRisk unitUniformMeasure p (aggRisk X)) = p ∧
    mesRisk unitUniformMeasure p (X j) (aggRisk X) = esRisk (F j) p id ∧
    mesRisk unitUniformMeasure p (X j) (aggRisk X) =
      μ j + σ j * (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p)) ∧
    unconstrainedContUpperBound F j p = mesRisk unitUniformMeasure p (X j) (aggRisk X) ∧
    leftExpectedShortfall (F j) (1 - p) id < mesRisk unitUniformMeasure p (X j) (aggRisk X) := by
  intro F X
  have _ : ∀ i, IsProbabilityMeasure (F i) := fun i ↦ by dsimp only [F]; infer_instance
  have hq_m : Measurable (gaussianReal 0 1).quantile := Measure.measurable_quantile _
  have haff_map (m s : ℝ) :
      unitUniformMeasure.map (fun u : ℝ ↦ m + s * (gaussianReal 0 1).quantile u) =
        gaussianReal m (NNReal.mk (s ^ 2) (sq_nonneg s)) := by
    rw [show (fun u : ℝ ↦ m + s * (gaussianReal 0 1).quantile u) =
        (fun x : ℝ ↦ m + s * x) ∘ (gaussianReal 0 1).quantile from rfl,
      ← Measure.map_map (by fun_prop) hq_m, map_unitUniform_quantile,
      TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp [mul_zero, add_zero, mul_one]
  have hmap : ∀ i, unitUniformMeasure.map (X i) = F i := fun i ↦ by
    by_cases hij : i = j
    · subst hij
      have hX_eq : X i = (fun u ↦ μ i + σ i * (gaussianReal 0 1).quantile u) ∘ (1 - ·) := by
        ext u; simp [X]
      rw [hX_eq, ← Measure.map_map (by fun_prop) (by fun_prop), map_unitUniform_one_sub, haff_map]
    · have hX_eq : X i = fun u ↦ μ i + σ i * (gaussianReal 0 1).quantile u := by
        ext u; simp [X, hij]
      rw [hX_eq, haff_map]
  set m : ℝ := ∑ i : Fin d, μ i
  set c : ℝ := σ j - ∑ i ∈ Finset.univ.erase j, σ i
  have hc_pos : 0 < c := sub_pos.mpr hdom
  let S' : ℝ → ℝ := fun u ↦ m + c * (gaussianReal 0 1).quantile (1 - u)
  have hae_agg : aggRisk X =ᵐ[unitUniformMeasure] S' := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
    rw [aggRisk_apply, ← Finset.add_sum_erase Finset.univ (fun i ↦ X i u) (Finset.mem_univ j)]
    have hsum_erase : ∑ i ∈ Finset.univ.erase j, X i u =
        (∑ i ∈ Finset.univ.erase j, μ i) -
          (∑ i ∈ Finset.univ.erase j, σ i) * (gaussianReal 0 1).quantile (1 - u) := by
      calc ∑ i ∈ Finset.univ.erase j, X i u
          = ∑ i ∈ Finset.univ.erase j,
              (μ i - σ i * (gaussianReal 0 1).quantile (1 - u)) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hne := (Finset.mem_erase.mp hi).1
            simp only [X, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
            rw [quantile_gaussianReal_std_one_sub hu]; ring
        _ = (∑ i ∈ Finset.univ.erase j, μ i) -
              (∑ i ∈ Finset.univ.erase j, σ i) * (gaussianReal 0 1).quantile (1 - u) := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
    have hm_sum : μ j + ∑ i ∈ Finset.univ.erase j, μ i = m :=
      Finset.add_sum_erase Finset.univ μ (Finset.mem_univ j)
    simp only [X, ↓reduceIte, S', c]
    rw [hsum_erase]
    linarith
  have hS'_map :
      unitUniformMeasure.map S' = gaussianReal m (NNReal.mk (c ^ 2) (sq_nonneg c)) := by
    rw [show S' = (fun u ↦ m + c * (gaussianReal 0 1).quantile u) ∘ (1 - ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), map_unitUniform_one_sub, haff_map]
  have hS_map : unitUniformMeasure.map (aggRisk X) =
      gaussianReal m (NNReal.mk (c ^ 2) (sq_nonneg c)) :=
    (Measure.map_congr hae_agg).trans hS'_map
  have hc_ne : NNReal.mk (c ^ 2) (sq_nonneg c) ≠ 0 := by
    intro h0; exact hc_pos.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h0))
  have hnull_S : NullSingletonClass (unitUniformMeasure.map (aggRisk X)) :=
    hS_map ▸ nullSingletonClass_gaussianReal (μ := m) hc_ne
  have hcdf : cdf (unitUniformMeasure.map (aggRisk X))
      (varRisk unitUniformMeasure p (aggRisk X)) = p := by
    rw [varRisk_def]
    exact cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_of_nullSingletonClass _) hp
  have hX_m : ∀ i, Measurable (X i) := fun i ↦ by
    by_cases hij : i = j <;> simp only [X, hij, ↓reduceIte] <;> fun_prop
  have hS_m : Measurable (aggRisk X) := measurable_aggRisk hX_m
  have hS_int : Integrable (aggRisk X) unitUniformMeasure :=
    integrable_of_map_eq_id hS_m hS_map ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hpos := pos_Ioi_varRisk_of_cdf_eq hS_m hp hcdf
  have hXj_ae : X j =ᵐ[unitUniformMeasure]
      fun u ↦ (σ j / c) * aggRisk X u + (μ j - (σ j / c) * m) := by
    filter_upwards [hae_agg] with u hu
    rw [hu]
    simp only [X, ↓reduceIte, S']
    field_simp [hc_pos.ne']
    ring
  have hmes_eq : mesRisk unitUniformMeasure p (X j) (aggRisk X) =
      μ j + σ j * (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p)) := by
    have hes_S : marginalExpectedShortfall unitUniformMeasure p (aggRisk X) (aggRisk X) =
        m + c * (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p)) := by
      rw [marginalExpectedShortfall_self_eq_rvExpectedShortfall hS_int hp
          (by simpa [varRisk_def] using hcdf),
        rvExpectedShortfall_def]
      dsimp only
      rw [hS_map, rvExpectedShortfall_gaussianReal m (NNReal.mk (c ^ 2) (sq_nonneg c)) hp]
      simp only [NNReal.coe_mk, Real.sqrt_sq hc_pos.le, mul_div_assoc]
    rw [mesRisk_def, marginalExpectedShortfall_congr_ae hXj_ae Filter.EventuallyEq.rfl,
      marginalExpectedShortfall_add_const (hS_int.const_mul _) hpos,
      marginalExpectedShortfall_const_mul, hes_S]
    field_simp [hc_pos.ne']
    ring
  have hes_Fj : esRisk (F j) p id =
      μ j + σ j * (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p)) := by
    dsimp only [F]
    rw [esRisk_def, rvExpectedShortfall_def]
    dsimp only
    rw [Measure.map_id,
      rvExpectedShortfall_gaussianReal (μ j) (NNReal.mk ((σ j) ^ 2) (sq_nonneg _)) hp]
    simp only [NNReal.coe_mk, Real.sqrt_sq (hσ j).le, mul_div_assoc]
  have hcont_F : ∀ i, Continuous (cdf (F i)) := fun i ↦ by
    have hvi : NNReal.mk ((σ i) ^ 2) (sq_nonneg (σ i)) ≠ 0 := by
      intro h0; exact (hσ i).ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h0))
    have _ : NullSingletonClass (F i) := nullSingletonClass_gaussianReal (μ := μ i) hvi
    exact continuous_cdf_of_nullSingletonClass (F i)
  have hup_eq : unconstrainedContUpperBound F j p =
      mesRisk unitUniformMeasure p (X j) (aggRisk X) := by
    rw [unconstrainedContUpperBound_eq_esRisk_of_continuous_cdf F j hp
        (by dsimp only [F]; exact (memLp_id_gaussianReal 1).integrable le_rfl) hcont_F,
      ← Measure.map_id (μ := F j), ← esRisk_apply, hes_Fj, hmes_eq]
  have hles_lt : leftExpectedShortfall (F j) (1 - p) id <
      mesRisk unitUniformMeasure p (X j) (aggRisk X) := by
    dsimp only [F]
    rw [leftExpectedShortfall_gaussianReal (μ j) (NNReal.mk ((σ j) ^ 2) (sq_nonneg _)) hp,
      NNReal.coe_mk, Real.sqrt_sq (hσ j).le, hmes_eq]
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hpdf1 : 0 < gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - p)) :=
      gaussianPDFReal_pos 0 1 _ one_ne_zero
    have hpdf2 : 0 < gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) :=
      gaussianPDFReal_pos 0 1 _ one_ne_zero
    linarith [div_pos (mul_pos (hσ j) hpdf1) h1p, mul_pos (hσ j) (div_pos hpdf2 h1p)]
  exact ⟨hmap, hae_agg, hcdf, hmes_eq.trans hes_Fj.symm, hmes_eq, hup_eq, hles_lt⟩

/-- **Counterexample to $m_j(p) = M_j(p)$ in Example 2.2**: for independent Gaussian risks
$X_1 \sim N(0, 1)$ and $X_2 \sim N(0, 4)$ (satisfying $\sigma_1 = 1 < 2 = \sigma_2$), the joint
pair $(X_2, X_1 + X_2)$ is bivariate normal with correlation $2 / \sqrt{5} < 1$, giving
$\mathrm{MES}_p(X_2, X_1 + X_2) = (4 / \sqrt{5}) \cdot \phi(\Phi^{-1}(p)) / (1 - p)
< 2 \cdot \phi(\Phi^{-1}(p)) / (1 - p) = \mathrm{ES}_p(X_2) = M_2(p)$ for all $p \in (0, 1)$,
so $m_2^{\mathrm{cont}}(p) < M_2^{\mathrm{cont}}(p)$ strictly. -/
theorem exists_normal_dominant_std_mesRisk_lt_esRisk {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let P := multivariateGaussian (bivariateNormalMean 0 0)
      (bivariateNormalCov 2 (√5) (2 / √5))
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun ω ↦ ω 1 - ω 0, fun ω ↦ ω 0]
    let X₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ ω 0
    let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ ω 1
    let F : Fin 2 → Measure ℝ := ![gaussianReal 0 1, gaussianReal 0 (2 ^ 2 : ℝ≥0)]
    (bivariateNormalCov 2 (√5) (2 / √5)).PosSemidef ∧
    P.map (X 0) = gaussianReal 0 1 ∧
    P.map X₂ = gaussianReal 0 (2 ^ 2 : ℝ≥0) ∧
    P.map S = gaussianReal 0 (5 : ℝ≥0) ∧
    aggRisk X = S ∧
    cdf (P.map S) (varRisk P p S) = p ∧
    mesRisk P p X₂ S = (4 / √5) * (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p)) ∧
    mesRisk P p X₂ S < esRisk (gaussianReal 0 (2 ^ 2 : ℝ≥0)) p id ∧
    mesRisk P p (X 1) (aggRisk X) ∈ unconstrainedContMesSet F 1 p ∧
    unconstrainedContLowerBound F 1 p < unconstrainedContUpperBound F 1 p := by
  intro P X X₂ S F
  have _ : ∀ i : Fin 2, IsProbabilityMeasure (F i) := fun i ↦ by
    fin_cases i
    · change IsProbabilityMeasure (gaussianReal 0 1); infer_instance
    · change IsProbabilityMeasure (gaussianReal 0 (2 ^ 2 : ℝ≥0)); infer_instance
  have hsqrt5 : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hρ_nonneg : 0 ≤ (2 / √5 : ℝ) := div_nonneg (by norm_num) hsqrt5.le
  have hρ_le : |(2 / √5 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg hρ_nonneg, div_le_one hsqrt5]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hpsd := posSemidef_bivariateNormalCov 2 (√5) hρ_le
  have hmes := bivariateNormal_mesRisk_explicit 0 0 2 hsqrt5 hρ_le hp
  have hmes_eq : mesRisk P p X₂ S =
      (4 / √5) * (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p)) := by
    simpa [P, X₂, S] using hmes.trans (by ring)
  have hmap_X₀ : P.map (X 0) = gaussianReal 0 1 := by
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![1, 0]]
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ WithLp.toLp 2 ![X 0 ω, X 1 ω]
    have hφ_eq : φ = fun x ↦ (Matrix.toEuclideanLin L) x + 0 := by
      ext ω i; fin_cases i
      · simp [φ, L, X, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [φ, L, X, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hm_eq : (Matrix.toEuclideanLin L) (bivariateNormalMean 0 0) + 0 =
        bivariateNormalMean 0 0 := by
      ext i; fin_cases i <;> simp [L, bivariateNormalMean_def]
    have hcov_eq : L * bivariateNormalCov 2 (√5) (2 / √5) * L.transpose =
        bivariateNormalCov 1 2 0 := by
      have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hprod : (2 / √5) * 2 * √5 = 4 := by field_simp [hsqrt5.ne']; norm_num
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, L, bivariateNormalCov_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, h5, hprod] <;> ring
    have hφ_map : P.map φ = multivariateGaussian (bivariateNormalMean 0 0)
        (bivariateNormalCov 1 2 0) := by
      rw [hφ_eq, TauCeti.Probability.map_affine_multivariateGaussian
        (bivariateNormalMean 0 0) hpsd L 0, hm_eq, hcov_eq]
    have hφ_m : Measurable φ := (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> dsimp [X] <;> fun_prop)
    have hX0_eq : X 0 = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ∘ φ := rfl
    rw [hX0_eq, ← Measure.map_map (by fun_prop) hφ_m, hφ_map]
    have hm := bivariateNormal_coord_law 0 0 1 (σS := 2) (ρ := 0) (by norm_num) 0
    have hdiag : (bivariateNormalCov 1 2 0 0 0).toNNReal = (1 : ℝ≥0) := by
      ext; simp [bivariateNormalCov_apply]
    simpa [bivariateNormalMean_apply, hdiag] using hm
  have hmap_X₂ : P.map X₂ = gaussianReal 0 (2 ^ 2 : ℝ≥0) := by
    have hm := bivariateNormal_coord_law 0 0 2 (σS := √5) (ρ := 2 / √5) hρ_le 0
    have hdiag : (bivariateNormalCov 2 (√5) (2 / √5) 0 0).toNNReal = (2 ^ 2 : ℝ≥0) := by
      ext; simp [bivariateNormalCov_apply]
    rw [hdiag] at hm; simpa [P, X₂, bivariateNormalMean_apply] using hm
  have hmap_S : P.map S = gaussianReal 0 (5 : ℝ≥0) := by
    have hm := bivariateNormal_coord_law 0 0 2 (σS := √5) (ρ := 2 / √5) hρ_le 1
    have hdiag : (bivariateNormalCov 2 (√5) (2 / √5) 1 1).toNNReal = (5 : ℝ≥0) := by
      ext; simp [bivariateNormalCov_apply]
    rw [hdiag] at hm; simpa [P, S, bivariateNormalMean_apply] using hm
  have hagg_eq : aggRisk X = S := by
    ext ω; simp [aggRisk_apply, Fin.sum_univ_two, X, S]
  have hcdf_S : cdf (P.map S) (varRisk P p S) = p := by
    have _ : NullSingletonClass (P.map S) :=
      hmap_S ▸ nullSingletonClass_gaussianReal (μ := 0) (by norm_num)
    rw [varRisk_def]
    exact cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_of_nullSingletonClass _) hp
  have hes_eq : esRisk (gaussianReal 0 (2 ^ 2 : ℝ≥0)) p id =
      2 * (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p)) := by
    rw [esRisk_def, rvExpectedShortfall_def]; dsimp only
    rw [Measure.map_id, rvExpectedShortfall_gaussianReal 0 (2 ^ 2 : ℝ≥0) hp]
    simp only [NNReal.coe_pow, NNReal.coe_ofNat, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
      zero_add]; ring
  have hfac_pos : 0 < gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p) :=
    div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (sub_pos.mpr hp.2)
  have h4lt : 4 / √5 < (2 : ℝ) := by
    rw [div_lt_iff₀ hsqrt5]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hlt_es : mesRisk P p X₂ S < esRisk (gaussianReal 0 (2 ^ 2 : ℝ≥0)) p id := by
    rw [hmes_eq, hes_eq]; exact mul_lt_mul_of_pos_right h4lt hfac_pos
  have hX_m : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    fin_cases i <;> dsimp [X] <;> fun_prop
  have hmem : mesRisk P p (X 1) (aggRisk X) ∈ unconstrainedContMesSet F 1 p := by
    have h := mem_unconstrainedContMesSet_of_law hX_m 1 (by simpa [hagg_eq] using hcdf_S)
    have hmap_F : (fun i : Fin 2 ↦ P.map (X i)) = F := by
      ext1 i; fin_cases i <;> [exact hmap_X₀; exact hmap_X₂]
    rwa [hmap_F] at h
  have hcont_F : ∀ i : Fin 2, Continuous (cdf (F i)) := fun i ↦ by
    fin_cases i
    · change Continuous (cdf (gaussianReal 0 1))
      have _ : NullSingletonClass (gaussianReal 0 1) :=
        nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
      exact continuous_cdf_of_nullSingletonClass _
    · change Continuous (cdf (gaussianReal 0 (2 ^ 2 : ℝ≥0)))
      have _ : NullSingletonClass (gaussianReal 0 (2 ^ 2 : ℝ≥0)) :=
        nullSingletonClass_gaussianReal (μ := 0) (by norm_num)
      exact continuous_cdf_of_nullSingletonClass _
  have hF1_int : Integrable id (F 1) := by
    dsimp only [F]; exact (memLp_id_gaussianReal 1).integrable le_rfl
  have hlow_le : unconstrainedContLowerBound F 1 p ≤ mesRisk P p (X 1) (aggRisk X) :=
    csInf_le (unconstrainedContMesSet_bddBelow F 1 hp hF1_int) hmem
  have hup_eq : unconstrainedContUpperBound F 1 p =
      esRisk (gaussianReal 0 (2 ^ 2 : ℝ≥0)) p id := by
    rw [unconstrainedContUpperBound_eq_esRisk_of_continuous_cdf F 1 hp hF1_int hcont_F,
      ← Measure.map_id (μ := F 1), ← esRisk_apply]
    rfl
  refine ⟨hpsd, hmap_X₀, hmap_X₂, hmap_S, hagg_eq, hcdf_S, hmes_eq, hlt_es, hmem, ?_⟩
  have hX1_eq : X 1 = X₂ := rfl
  have hmes_lt : mesRisk P p (X 1) (aggRisk X) < unconstrainedContUpperBound F 1 p := by
    rw [hX1_eq, hagg_eq, hup_eq]; exact hlt_es
  exact hlow_le.trans_lt hmes_lt

end DominantNormalCounterexample

/-! ### 3. Example 3.1: Two Standard Normal ABRM Risks -/

section TwoNormalABRM

/-- Conditional comonotone normal $\mathrm{ABRM}$ upper-bound coefficient from Example 3.1
(`\label{two normal example}`), i.e. the bivariate normal evaluation under $(Z_1 = Z_2)$:
$$\frac{b_1 (b_1 + b_2) + \sqrt{1 - b_1^2}(\sqrt{1 - b_1^2} + \sqrt{1 - b_2^2})}
{\sqrt{2(1 + b_1 b_2 + \sqrt{(1 - b_1^2)(1 - b_2^2)})}}.$$
Note that allowing $Y$-dependent $(Z_1, Z_2)$ yields strictly larger values in
`factorContUpperBound` (see `GaussianAbrmExamples`). -/
def twoNormalAbrmUpperCoeff (b₁ b₂ : ℝ) : ℝ :=
  (b₁ * (b₁ + b₂) + √(1 - b₁ ^ 2) * (√(1 - b₁ ^ 2) + √(1 - b₂ ^ 2))) /
    √(2 * (1 + b₁ * b₂ + √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))))

/-- Conditional antimonotone normal $\mathrm{ABRM}$ lower-bound coefficient from Example 3.1
(`\label{two normal example}`), i.e. the bivariate normal evaluation under $(Z_2 = -Z_1)$:
$$\frac{b_1 (b_1 + b_2) + \sqrt{1 - b_1^2}(\sqrt{1 - b_1^2} - \sqrt{1 - b_2^2})}
{\sqrt{2(1 + b_1 b_2 - \sqrt{(1 - b_1^2)(1 - b_2^2)})}}.$$
Note that allowing $Y$-dependent $(Z_1, Z_2)$ yields strictly smaller (even negative) values in
`factorContLowerBound` (see `GaussianAbrmExamples`). -/
def twoNormalAbrmLowerCoeff (b₁ b₂ : ℝ) : ℝ :=
  (b₁ * (b₁ + b₂) + √(1 - b₁ ^ 2) * (√(1 - b₁ ^ 2) - √(1 - b₂ ^ 2))) /
    √(2 * (1 + b₁ * b₂ - √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))))

private lemma twoNormalAbrm_var_com_eq {b₁ b₂ : ℝ} (h₁ : |b₁| < 1) (h₂ : |b₂| < 1) :
    (b₁ + b₂) ^ 2 + (√(1 - b₁ ^ 2) + √(1 - b₂ ^ 2)) ^ 2 =
      2 * (1 + b₁ * b₂ + √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))) := by
  have hb₁ : 0 ≤ 1 - b₁ ^ 2 := by nlinarith [abs_lt.mp h₁]
  have hb₂ : 0 ≤ 1 - b₂ ^ 2 := by nlinarith [abs_lt.mp h₂]
  have hsq : (√(1 - b₁ ^ 2) + √(1 - b₂ ^ 2)) ^ 2 =
      (1 - b₁ ^ 2) + 2 * √((1 - b₁ ^ 2) * (1 - b₂ ^ 2)) + (1 - b₂ ^ 2) := by
    rw [add_sq, Real.sq_sqrt hb₁, Real.sq_sqrt hb₂, mul_assoc, ← Real.sqrt_mul hb₁]
  rw [hsq]
  ring

private lemma twoNormalAbrm_var_anti_eq {b₁ b₂ : ℝ} (h₁ : |b₁| < 1) (h₂ : |b₂| < 1) :
    (b₁ + b₂) ^ 2 + (√(1 - b₁ ^ 2) - √(1 - b₂ ^ 2)) ^ 2 =
      2 * (1 + b₁ * b₂ - √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))) := by
  have hb₁ : 0 ≤ 1 - b₁ ^ 2 := by nlinarith [abs_lt.mp h₁]
  have hb₂ : 0 ≤ 1 - b₂ ^ 2 := by nlinarith [abs_lt.mp h₂]
  have hsq : (√(1 - b₁ ^ 2) - √(1 - b₂ ^ 2)) ^ 2 =
      (1 - b₁ ^ 2) - 2 * √((1 - b₁ ^ 2) * (1 - b₂ ^ 2)) + (1 - b₂ ^ 2) := by
    rw [sub_sq, Real.sq_sqrt hb₁, Real.sq_sqrt hb₂, mul_assoc, ← Real.sqrt_mul hb₁]
  rw [hsq]
  ring

private lemma twoNormalAbrm_var_com_pos {b₁ b₂ : ℝ} (h₁ : |b₁| < 1) (h₂ : |b₂| < 1) :
    0 < 2 * (1 + b₁ * b₂ + √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))) := by
  rw [← twoNormalAbrm_var_com_eq h₁ h₂]
  have hs₁ : 0 < √(1 - b₁ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp h₁])
  have hs₂ : 0 < √(1 - b₂ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp h₂])
  positivity

private lemma twoNormalAbrm_var_anti_pos {b₁ b₂ : ℝ} (h₁ : |b₁| < 1) (h₂ : |b₂| < 1)
    (hsum : b₁ + b₂ ≠ 0) :
    0 < 2 * (1 + b₁ * b₂ - √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))) := by
  rw [← twoNormalAbrm_var_anti_eq h₁ h₂]
  have h1 : 0 < (b₁ + b₂) ^ 2 := sq_pos_of_ne_zero hsum
  have h2 : 0 ≤ (√(1 - b₁ ^ 2) - √(1 - b₂ ^ 2)) ^ 2 := sq_nonneg _
  linarith

/-- **Example 3.1 (conditional comonotonic Gaussian $\mathrm{ABRM}$ evaluation)**: for two
standard normal $\mathrm{ABRM}$ risks $X_i = b_i Y + \sqrt{1 - b_i^2} Z_i$ with
$b_i \in (-1, 1)$, under conditional comonotonicity $Z_1 = Z_2$ the bivariate normal law of
$(X_1, S_Y^c)$ yields
`MES_p(X_1, S_Y^c) = twoNormalAbrmUpperCoeff b₁ b₂ * (φ(Φ⁻¹(p)) / (1 - p))`.
(This describes the $Z_1 = Z_2$ benchmark rather than the unconstrained supremum
`factorContUpperBound` over $Y$-dependent $(Z_1, Z_2)$.) -/
theorem twoNormalAbrm_comonotone_mesRisk {b₁ b₂ p : ℝ} (h₁ : |b₁| < 1) (h₂ : |b₂| < 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let σS := √(2 * (1 + b₁ * b₂ + √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))))
    let ρ := twoNormalAbrmUpperCoeff b₁ b₂
    let P := multivariateGaussian (bivariateNormalMean 0 0) (bivariateNormalCov 1 σS ρ)
    (bivariateNormalCov 1 σS ρ).PosSemidef ∧
    mesRisk P p (fun ω ↦ ω 0) (fun ω ↦ ω 1) =
      twoNormalAbrmUpperCoeff b₁ b₂ *
        (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p)) := by
  intro σS ρ P
  have hvpos := twoNormalAbrm_var_com_pos h₁ h₂
  have hσS_pos : 0 < σS := Real.sqrt_pos.mpr hvpos
  have hb₁ : 0 ≤ 1 - b₁ ^ 2 := by nlinarith [abs_lt.mp h₁]
  have hρ_le : |ρ| ≤ 1 := by
    have hnum_sq :
        (b₁ * (b₁ + b₂) + √(1 - b₁ ^ 2) * (√(1 - b₁ ^ 2) + √(1 - b₂ ^ 2))) ^ 2 ≤ σS ^ 2 := by
      have hsq : σS ^ 2 = (b₁ + b₂) ^ 2 + (√(1 - b₁ ^ 2) + √(1 - b₂ ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt hvpos.le, twoNormalAbrm_var_com_eq h₁ h₂]
      rw [hsq]
      nlinarith [sq_nonneg (b₁ * (√(1 - b₁ ^ 2) + √(1 - b₂ ^ 2)) - √(1 - b₁ ^ 2) * (b₁ + b₂)),
        Real.sq_sqrt hb₁]
    rw [show |ρ| = |b₁ * (b₁ + b₂) + √(1 - b₁ ^ 2) * (√(1 - b₁ ^ 2) + √(1 - b₂ ^ 2))| / σS by
      simp only [ρ, twoNormalAbrmUpperCoeff, abs_div, abs_of_pos hσS_pos, σS]]
    rw [div_le_one hσS_pos]
    exact le_of_sq_le_sq (by simpa [sq_abs] using hnum_sq) hσS_pos.le
  refine ⟨posSemidef_bivariateNormalCov 1 σS hρ_le, ?_⟩
  have h := bivariateNormal_mesRisk_explicit 0 0 1 hσS_pos hρ_le hp
  simpa [P, ρ, σS, mul_div_assoc] using h

/-- **Example 3.1 (conditional antimonotonic Gaussian $\mathrm{ABRM}$ evaluation)**: for two
standard normal $\mathrm{ABRM}$ risks with $b_1, b_2 \in (-1, 1)$ and $b_1 + b_2 \ne 0$, under
conditional antimonotonicity $Z_2 = -Z_1$ the bivariate normal law of $(X_1, S_Y^a)$ yields
`MES_p(X_1, S_Y^a) = twoNormalAbrmLowerCoeff b₁ b₂ * (φ(Φ⁻¹(p)) / (1 - p))`.
(This describes the $Z_2 = -Z_1$ benchmark rather than the unconstrained infimum
`factorContLowerBound` over $Y$-dependent $(Z_1, Z_2)$.) -/
theorem twoNormalAbrm_antimonotone_mesRisk {b₁ b₂ p : ℝ} (h₁ : |b₁| < 1) (h₂ : |b₂| < 1)
    (hsum : b₁ + b₂ ≠ 0) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let σS := √(2 * (1 + b₁ * b₂ - √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))))
    let ρ := twoNormalAbrmLowerCoeff b₁ b₂
    let P := multivariateGaussian (bivariateNormalMean 0 0) (bivariateNormalCov 1 σS ρ)
    (bivariateNormalCov 1 σS ρ).PosSemidef ∧
    mesRisk P p (fun ω ↦ ω 0) (fun ω ↦ ω 1) =
      twoNormalAbrmLowerCoeff b₁ b₂ *
        (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p)) := by
  intro σS ρ P
  have hvpos := twoNormalAbrm_var_anti_pos h₁ h₂ hsum
  have hσS_pos : 0 < σS := Real.sqrt_pos.mpr hvpos
  have hb₁ : 0 ≤ 1 - b₁ ^ 2 := by nlinarith [abs_lt.mp h₁]
  have hρ_le : |ρ| ≤ 1 := by
    have hnum_sq :
        (b₁ * (b₁ + b₂) + √(1 - b₁ ^ 2) * (√(1 - b₁ ^ 2) - √(1 - b₂ ^ 2))) ^ 2 ≤ σS ^ 2 := by
      have hsq : σS ^ 2 = (b₁ + b₂) ^ 2 + (√(1 - b₁ ^ 2) - √(1 - b₂ ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt hvpos.le, twoNormalAbrm_var_anti_eq h₁ h₂]
      rw [hsq]
      nlinarith [sq_nonneg (b₁ * (√(1 - b₁ ^ 2) - √(1 - b₂ ^ 2)) - √(1 - b₁ ^ 2) * (b₁ + b₂)),
        Real.sq_sqrt hb₁]
    rw [show |ρ| = |b₁ * (b₁ + b₂) + √(1 - b₁ ^ 2) * (√(1 - b₁ ^ 2) - √(1 - b₂ ^ 2))| / σS by
      simp only [ρ, twoNormalAbrmLowerCoeff, abs_div, abs_of_pos hσS_pos, σS]]
    rw [div_le_one hσS_pos]
    exact le_of_sq_le_sq (by simpa [sq_abs] using hnum_sq) hσS_pos.le
  refine ⟨posSemidef_bivariateNormalCov 1 σS hρ_le, ?_⟩
  have h := bivariateNormal_mesRisk_explicit 0 0 1 hσS_pos hρ_le hp
  simpa [P, ρ, σS, mul_div_assoc] using h

/-- **Prudence-level invariance for the conditional comonotone/antimonotone normal $\mathrm{ABRM}$
spread formula in Example 3.1**: when the lower and upper evaluations scale as $c_L M$ and
$c_U M$ with $M = \mathrm{ES}_p(N(0, 1)) > 0$ against the paper's bivariate-normal benchmark
$[0, M]$, the resulting spread expression equals `1 - cU + cL`, independent of `p ∈ (0, 1)`.
(For the true unconstrained and factor-constrained inf/sup sets `unconstrainedContLowerBound`,
`factorContLowerBound`, and `factorContUpperBound`, see `LomaxExamples` and
`GaussianAbrmExamples`.) -/
theorem twoNormalAbrm_depUncertaintySpread_eq (cL cU : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let M := esRisk (gaussianReal 0 1) p id
    depUncertaintySpread 0 M (cL * M) (cU * M) = 1 - cU + cL := by
  intro M
  have hM_pos : 0 < M := by
    have hM_eq : M = gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p) := by
      dsimp only [M]
      rw [esRisk_def, rvExpectedShortfall_def]
      dsimp only
      rw [Measure.map_id, rvExpectedShortfall_gaussianReal 0 1 hp]
      simp
    rw [hM_eq]
    exact div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (sub_pos.mpr hp.2)
  rw [depUncertaintySpread_of_ne hM_pos.ne', sub_zero, ← sub_mul,
    mul_div_cancel_right₀ _ hM_pos.ne']
  ring

/-- In Example 3.1 Panels A and B (`b₁ = b₂ ∈ (-1, 1)`), the conditional comonotone upper-bound
coefficient equals `1`, matching $M_j^{\mathrm{cont}}(p)$ (`twoNormalAbrmUpperCoeff_diag`). -/
theorem twoNormalAbrmUpperCoeff_diag {b : ℝ} (hb : |b| < 1) :
    twoNormalAbrmUpperCoeff b b = 1 := by
  have hb0 : 0 ≤ 1 - b ^ 2 := by nlinarith [abs_lt.mp hb]
  unfold twoNormalAbrmUpperCoeff
  rw [← sq (1 - b ^ 2), Real.sqrt_sq hb0]
  have hnum : b * (b + b) + √(1 - b ^ 2) * (√(1 - b ^ 2) + √(1 - b ^ 2)) = 2 := by
    nlinarith [Real.sq_sqrt hb0]
  have hden : 2 * (1 + b * b + (1 - b ^ 2)) = 2 ^ 2 := by ring
  rw [hnum, hden, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- In Example 3.1 Panels A and B (`b₁ = b₂ ∈ (0, 1)`), the conditional antimonotone lower-bound
coefficient equals `b`. -/
theorem twoNormalAbrmLowerCoeff_diag {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    twoNormalAbrmLowerCoeff b b = b := by
  have h1b : 0 ≤ 1 - b ^ 2 := by nlinarith
  unfold twoNormalAbrmLowerCoeff
  rw [← sq (1 - b ^ 2), Real.sqrt_sq h1b, sub_self, mul_zero, add_zero]
  have hden : 2 * (1 + b * b - (1 - b ^ 2)) = (2 * b) ^ 2 := by ring
  rw [hden, Real.sqrt_sq (by linarith)]
  field_simp [hb0.ne']
  ring

/-- In Example 3.1 Panels C and D (`b₂ = -b₁` with `b₁ ∈ (-1, 1)`), the conditional comonotone
upper-bound coefficient equals `√(1 - b₁ ^ 2)` (though `factorContUpperBound` exceeds this under
$Y$-dependent $(Z_1, Z_2)$). -/
theorem twoNormalAbrmUpperCoeff_neg {b : ℝ} (hb : |b| < 1) :
    twoNormalAbrmUpperCoeff b (-b) = √(1 - b ^ 2) := by
  have hb0 : 0 < 1 - b ^ 2 := by nlinarith [abs_lt.mp hb]
  have hs_pos : 0 < √(1 - b ^ 2) := Real.sqrt_pos.mpr hb0
  unfold twoNormalAbrmUpperCoeff
  rw [neg_sq, add_neg_cancel, mul_zero, zero_add, ← sq (1 - b ^ 2), Real.sqrt_sq hb0.le]
  have hnum : √(1 - b ^ 2) * (√(1 - b ^ 2) + √(1 - b ^ 2)) = 2 * (1 - b ^ 2) := by
    nlinarith [Real.sq_sqrt hb0.le]
  have hden : 2 * (1 + b * -b + (1 - b ^ 2)) = (2 * √(1 - b ^ 2)) ^ 2 := by
    nlinarith [Real.sq_sqrt hb0.le]
  rw [hnum, hden, Real.sqrt_sq (by linarith)]
  field_simp [hs_pos.ne']
  nlinarith [Real.sq_sqrt hb0.le]

end TwoNormalABRM

/-! ### 4. Example 3.3: Exponential Minimum-Based Background Risk Model -/

section ExponentialMBBRM

/-- **Example 3.3 (exponential marginal law)**: for independent `Y ~ Exp(λ₀)` and `Z ~ Exp(λ)`,
the minimum-based risk `min(Y, Z)` follows `Exp(λ₀ + λ)`. -/
theorem mbbrm_expMeasure_law {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    ((expMeasure r₀).prod (expMeasure r)).map (fun z : ℝ × ℝ ↦ min z.1 z.2) =
      expMeasure (r₀ + r) :=
  TauCeti.Probability.map_min_expMeasure hr₀ hr

/-- **Exact Value-at-Risk of `Exp(r)`**: `VaR_p(Exp(r)) = -log (1 - p) / r` for `r > 0` and
`p ∈ (0, 1)`. -/
theorem varRisk_expMeasure {r p : ℝ} (hr : 0 < r) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    varRisk (expMeasure r) p id = -Real.log (1 - p) / r := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hlog_nonpos : Real.log (1 - p) ≤ 0 := Real.log_nonpos h1p.le (by linarith [hp.1])
  have hx0 : 0 ≤ -Real.log (1 - p) / r := div_nonneg (neg_nonneg.mpr hlog_nonpos) hr.le
  have hcdf_eq : cdf (expMeasure r) (-Real.log (1 - p) / r) = p := by
    rw [cdf_expMeasure_eq hr, ite_eq_left hx0]
    have hmul : -(r * (-Real.log (1 - p) / r)) = Real.log (1 - p) := by
      field_simp [hr.ne']
    rw [hmul, Real.exp_log h1p]
    ring
  rw [varRisk_apply, Measure.map_id]
  refine le_antisymm ((Measure.quantile_le_iff (expMeasure r) hp.1 hp.2).mpr hcdf_eq.ge) ?_
  by_contra! hlt
  have hle : p ≤ cdf (expMeasure r) ((expMeasure r).quantile p) :=
    (Measure.quantile_le_iff (expMeasure r) hp.1 hp.2).mp le_rfl
  rw [cdf_expMeasure_eq hr] at hle
  split_ifs at hle with hq0
  · have hexp : 1 - p < Real.exp (-(r * (expMeasure r).quantile p)) := by
      have harg : Real.log (1 - p) < -(r * (expMeasure r).quantile p) := by
        have hmul : (expMeasure r).quantile p * r < -Real.log (1 - p) :=
          (lt_div_iff₀ hr).mp hlt
        linarith
      simpa [Real.exp_log h1p] using Real.exp_lt_exp.mpr harg
    linarith
  · linarith [hp.1]

/-- **Example 3.3 (exact exponential $\mathrm{ES}_p$)**: for `r > 0` and `p ∈ (0, 1)`,
`ES_p(Exp(r)) = (1 - log (1 - p)) / r`. -/
theorem esRisk_expMeasure {r p : ℝ} (hr : 0 < r) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    esRisk (expMeasure r) p id = (1 - Real.log (1 - p)) / r := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hlog_nonpos : Real.log (1 - p) ≤ 0 := Real.log_nonpos h1p.le (by linarith [hp.1])
  set s := -Real.log (1 - p) / r
  have hs0 : 0 ≤ s := div_nonneg (neg_nonneg.mpr hlog_nonpos) hr.le
  have hvar : rvValueAtRisk (expMeasure r) p id = s := by
    rw [← varRisk_def]; exact varRisk_expMeasure hr hp
  have hcdf : cdf (expMeasure r) s = p := by
    rw [cdf_expMeasure_eq hr, ite_eq_left hs0]
    have hmul : -(r * s) = Real.log (1 - p) := by dsimp only [s]; field_simp [hr.ne']
    rw [hmul, Real.exp_log h1p]; ring
  have hint : Integrable id (expMeasure r) :=
    (TauCeti.Probability.memLp_id_expMeasure hr).integrable one_le_two
  have hpos_r : 0 < (expMeasure r).real (Set.Ioi s) := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf]; exact h1p
  have hne : expMeasure r (Set.Ioi s) ≠ 0 := fun h0 ↦ by
    have : (expMeasure r).real (Set.Ioi s) = 0 := by rw [measureReal_def, h0]; simp
    linarith
  have : IsProbabilityMeasure ((expMeasure r)[|Set.Ioi s]) := cond_isProbabilityMeasure hne
  have hmap_sub := TauCeti.Probability.map_sub_cond_expMeasure hr hs0
  have hint_cond : Integrable id ((expMeasure r)[|Set.Ioi s]) :=
    integrable_cond_of_integrable hne hint
  have hshift : ∫ x, (x - s) ∂((expMeasure r)[|Set.Ioi s]) = r⁻¹ := by
    calc
      ∫ x, (x - s) ∂((expMeasure r)[|Set.Ioi s])
          = ∫ x, id x ∂(((expMeasure r)[|Set.Ioi s]).map (fun x ↦ x - s)) :=
            (integral_map (measurable_id.sub_const s).aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x, x ∂(expMeasure r) := by rw [hmap_sub]; rfl
      _ = r⁻¹ := TauCeti.Probability.integral_id_expMeasure hr
  have hsub : ∫ x, (x - s) ∂((expMeasure r)[|Set.Ioi s]) =
      (∫ x, x ∂((expMeasure r)[|Set.Ioi s])) - s := by
    simpa [integral_const, probReal_univ] using integral_sub hint_cond (integrable_const s)
  have hq : (expMeasure r).quantile p = s := by
    simpa [varRisk_apply, Measure.map_id] using varRisk_expMeasure hr hp
  have hmes_es : esRisk (expMeasure r) p id = ∫ x, x ∂((expMeasure r)[|Set.Ioi s]) := by
    rw [esRisk_def, ← marginalExpectedShortfall_self_eq_rvExpectedShortfall hint hp
      (by simpa [Measure.map_id, hq] using hcdf), marginalExpectedShortfall_apply, hvar]
    rfl
  rw [hmes_es]
  have hval : ∫ x, x ∂((expMeasure r)[|Set.Ioi s]) = s + r⁻¹ := by linarith
  rw [hval]
  dsimp only [s]
  field_simp [hr.ne']
  ring

end ExponentialMBBRM

/-! ### 5. Example 4.1: Three-Risk Standard Uniform Mixing Copula -/

section UniformThreeMixingCopula

/-- **Three-risk standard uniform mixing copula** (Example `\label{unif example}`):
$Y_1 = U$, $Y_2 = -2U + 1$ on $U \le 1/2$ and $-2U + 2$ on $U > 1/2$,
$Y_3 = U + 1/2$ on $U \le 1/2$ and $U - 1/2$ on $U > 1/2$. -/
def uniformMixingCopula : Fin 3 → ℝ → ℝ
  | 0, u => u
  | 1, u => if u ≤ 1 / 2 then -2 * u + 1 else -2 * u + 2
  | 2, u => if u ≤ 1 / 2 then u + 1 / 2 else u - 1 / 2

lemma uniformMixingCopula_measurable (i : Fin 3) : Measurable (uniformMixingCopula i) := by
  fin_cases i
  · exact measurable_id
  · exact Measurable.ite measurableSet_Iic
      ((measurable_const.mul measurable_id).add_const _)
      ((measurable_const.mul measurable_id).add_const _)
  · exact Measurable.ite measurableSet_Iic
      (measurable_id.add_const _) (measurable_id.sub_const _)

/-- Constant-sum identity for the three-risk mixing copula: `Y₁(u) + Y₂(u) + Y₃(u) = 3 / 2`. -/
theorem uniformMixingCopula_sum_eq (u : ℝ) :
    aggRisk uniformMixingCopula u = 3 / 2 := by
  simp only [aggRisk_apply, Fin.sum_univ_three, uniformMixingCopula]
  split_ifs <;> ring

private lemma unitUniform_real_inter_Ioo (A : Set ℝ) :
    unitUniformMeasure.real A = (volume (A ∩ Set.Ioo (0 : ℝ) 1)).toReal := by
  rw [measureReal_def, unitUniformMeasure_eq_Ioo, Measure.restrict_apply' measurableSet_Ioo]

private lemma volume_eq_of_Ioo_subset_Icc {A : Set ℝ} {a b : ℝ}
    (h1 : Set.Ioo a b ⊆ A) (h2 : A ⊆ Set.Icc a b) :
    volume A = volume (Set.Ioo a b) :=
  le_antisymm ((measure_mono h2).trans (by rw [Real.volume_Icc, Real.volume_Ioo])) (measure_mono h1)

/-- Each coordinate of `uniformMixingCopula` has standard uniform marginal law `Unif[0, 1]`. -/
theorem uniformMixingCopula_map_eq (i : Fin 3) :
    unitUniformMeasure.map (uniformMixingCopula i) = unitUniformMeasure := by
  have hm := uniformMixingCopula_measurable i
  have : IsProbabilityMeasure (unitUniformMeasure.map (uniformMixingCopula i)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic, unitUniform_real_inter_Ioo,
    cdf_unitUniformMeasure]
  fin_cases i
  · change (volume (uniformMixingCopula 0 ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1)).toReal =
      max 0 (min x 1)
    rcases le_or_gt x 0 with hx0 | hx0
    · have hemp : uniformMixingCopula 0 ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
          Set.mem_empty_iff_false, iff_false, not_and, uniformMixingCopula]
        intro hle hu; linarith
      rw [hemp, measure_empty, ENNReal.toReal_zero, max_eq_left (min_le_of_left_le hx0)]
    · rcases le_or_gt 1 x with hx1 | hx1
      · have hall : uniformMixingCopula 0 ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
            and_iff_right_iff_imp, uniformMixingCopula]
          intro hu; linarith
        rw [hall, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, min_eq_right hx1,
          max_eq_right zero_le_one]
      · have hvol : volume (uniformMixingCopula 0 ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1) =
            volume (Set.Ioo 0 x) :=
          volume_eq_of_Ioo_subset_Icc
            (fun u hu ↦ ⟨hu.2.le, hu.1, hu.2.trans hx1⟩)
            (fun u hu ↦ ⟨hu.2.1.le, hu.1⟩)
        rw [hvol, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hx0.le, min_eq_left hx1.le,
          max_eq_right hx0.le]
  · change (volume (uniformMixingCopula 1 ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1)).toReal =
      max 0 (min x 1)
    rcases le_or_gt x 0 with hx0 | hx0
    · have hsub : uniformMixingCopula 1 ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 ⊆ {(1 / 2 : ℝ)} := by
        intro u ⟨hle, hu⟩
        simp only [Set.mem_preimage, Set.mem_Iic, uniformMixingCopula] at hle
        simp only [Set.mem_singleton_iff]
        split_ifs at hle <;> linarith [hu.1, hu.2]
      have hvol : volume (uniformMixingCopula 1 ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1) = 0 :=
        measure_mono_null hsub Real.volume_singleton
      rw [hvol, ENNReal.toReal_zero, max_eq_left (min_le_of_left_le hx0)]
    · rcases le_or_gt 1 x with hx1 | hx1
      · have hall : uniformMixingCopula 1 ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
            and_iff_right_iff_imp, uniformMixingCopula]
          intro hu; split_ifs <;> linarith
        rw [hall, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, min_eq_right hx1,
          max_eq_right zero_le_one]
      · have hsplit : uniformMixingCopula 1 ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 =
            Set.Icc ((1 - x) / 2) (1 / 2) ∪ Set.Ico (1 - x / 2) 1 := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
            Set.mem_union, Set.mem_Icc, Set.mem_Ico, uniformMixingCopula]
          split_ifs <;> grind
        have hdisj : Disjoint (Set.Icc ((1 - x) / 2) (1 / 2)) (Set.Ico (1 - x / 2) 1) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
        rw [hsplit, measure_union hdisj measurableSet_Ico, Real.volume_Icc, Real.volume_Ico,
          ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal (by linarith),
          ENNReal.toReal_ofReal (by linarith), min_eq_left hx1.le, max_eq_right hx0.le]
        ring
  · change (volume (uniformMixingCopula 2 ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1)).toReal =
      max 0 (min x 1)
    rcases le_or_gt x 0 with hx0 | hx0
    · have hemp : uniformMixingCopula 2 ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
          Set.mem_empty_iff_false, iff_false, not_and, uniformMixingCopula]
        intro hle hu; split_ifs at hle <;> linarith
      rw [hemp, measure_empty, ENNReal.toReal_zero, max_eq_left (min_le_of_left_le hx0)]
    · rcases le_or_gt 1 x with hx1 | hx1
      · have hall : uniformMixingCopula 2 ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
            and_iff_right_iff_imp, uniformMixingCopula]
          intro hu; split_ifs <;> linarith
        rw [hall, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, min_eq_right hx1,
          max_eq_right zero_le_one]
      · rcases le_or_gt x (1 / 2) with hx12 | hx12
        · have hvol : volume (uniformMixingCopula 2 ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1) =
              volume (Set.Ioo (1 / 2) (x + 1 / 2)) :=
            volume_eq_of_Ioo_subset_Icc
              (fun u hu ↦ by
                refine ⟨?_, by linarith [hu.1], by linarith [hu.2]⟩
                simp only [Set.mem_preimage, Set.mem_Iic, uniformMixingCopula]
                rw [ite_eq_right (by linarith [hu.1])]; linarith [hu.2])
              (fun u ⟨hle, hu⟩ ↦ by
                simp only [Set.mem_preimage, Set.mem_Iic, uniformMixingCopula] at hle
                split_ifs at hle with h <;> constructor <;> linarith [hu.1, hu.2])
          rw [hvol, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), min_eq_left hx1.le,
            max_eq_right hx0.le]
          ring
        · have hsplit : uniformMixingCopula 2 ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 =
              Set.Ioc 0 (x - 1 / 2) ∪ Set.Ioo (1 / 2) 1 := by
            ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
              Set.mem_union, Set.mem_Ioc, uniformMixingCopula]
            split_ifs <;> grind
          have hdisj : Disjoint (Set.Ioc (0 : ℝ) (x - 1 / 2)) (Set.Ioo (1 / 2) 1) :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
          rw [hsplit, measure_union hdisj measurableSet_Ioo, Real.volume_Ioc, Real.volume_Ioo,
            ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal (by linarith),
            ENNReal.toReal_ofReal (by norm_num), min_eq_left hx1.le, max_eq_right hx0.le]
          ring

/-- **Joint mixability of `(Unif[0, 1], Unif[0, 1], Unif[0, 1])` with joint center `3 / 2`**
(Example `\label{unif example}`). -/
theorem isJointlyMixableTupleWith_uniform_three :
    IsJointlyMixableTupleWith (fun _ : Fin 3 ↦ unitUniformMeasure) (3 / 2) := by
  rw [isJointlyMixableTupleWith_def]
  exact ⟨ℝ, inferInstance, unitUniformMeasure, inferInstance, uniformMixingCopula,
    uniformMixingCopula_measurable, uniformMixingCopula_map_eq,
    ae_of_all unitUniformMeasure uniformMixingCopula_sum_eq⟩

/-- **Example 4.1 (linear conditional expectation bounds for all `p ∈ (0, 1)`)**:
for `d = 3` standard uniform risks, `1 / 2 ≤ linearCondLowerBound F j p` and
`linearCondUpperBound F j p = (1 + p) / 2` (attained by the comonotonic vector). -/
theorem linearCond_uniform_three_bounds (j : Fin 3) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let F : Fin 3 → Measure ℝ := fun _ ↦ unitUniformMeasure
    1 / 2 ≤ linearCondLowerBound F j p ∧
    linearCondUpperBound F j p = (1 + p) / 2 ∧
    (1 + p) / 2 ∈ linearCondContMesSet F j p := by
  intro F
  have hcont : Continuous (cdf unitUniformMeasure) :=
    continuous_cdf_of_nullSingletonClass unitUniformMeasure
  have hint : Integrable id unitUniformMeasure := by
    rw [unitUniformMeasure_def]; exact continuous_id.continuousOn.integrableOn_Icc
  have hsign : ∀ᵐ x ∂unitUniformMeasure, (0 : ℝ) ≤ x :=
    ae_mem_Icc_unitUniformMeasure.mono fun _ hx ↦ hx.1
  have hmean : ∫ x : ℝ, x ∂unitUniformMeasure = 1 / 2 := by
    rw [integral_unitUniformMeasure]; simp
  have hlow := mu_le_linearCondLowerBound (F := F) (fun _ ↦ hint)
    (Or.inl fun _ ↦ hsign) j hp ⟨_, comonotone_mem_linearCondContMesSet hcont hint j hp⟩
  rw [hmean] at hlow
  obtain ⟨hup_eq, hup_mem⟩ :=
    linearCondUpperBound_eq_of_continuous (d := 3) hcont hint (Or.inl hsign) j hp
  have hes_q :
      esRisk unitUniformMeasure p (fun u ↦ unitUniformMeasure.quantile u) = (1 + p) / 2 := by
    rw [esRisk_apply, map_unitUniform_quantile, ← Measure.map_id (μ := unitUniformMeasure),
      ← esRisk_apply]
    exact esRisk_unitUniformMeasure hp
  have hrhs : ((∫ x : ℝ, x ∂unitUniformMeasure) / ∑ _ : Fin 3, ∫ x : ℝ, x ∂unitUniformMeasure) *
      ∑ _ : Fin 3, esRisk unitUniformMeasure p (fun u ↦ unitUniformMeasure.quantile u) =
      (1 + p) / 2 := by
    rw [hmean, hes_q]
    norm_num
    ring
  change linearCondUpperBound F j p = _ at hup_eq
  change linearCondUpperBound F j p ∈ linearCondContMesSet F j p at hup_mem
  rw [hrhs] at hup_eq
  rw [hup_eq] at hup_mem
  exact ⟨hlow, hup_eq, hup_mem⟩

/-- **Example 4.1 (50% improvement independent of `p`)**: for three standard uniform risks,
comparing unconstrained bounds `[(1 - p) / 2, (1 + p) / 2]` (`unconstrainedContLowerBound_uniform`,
`unconstrainedContUpperBound_uniform`) with linear-conditional-expectation bounds
`[1 / 2, (1 + p) / 2]` yields `δ_{j,p} = 1 / 2` for every `p ∈ (0, 1)`.
For the full theorem wired directly to `unconstrainedContLowerBound`, `unconstrainedContUpperBound`,
`linearCondLowerBound`, and `linearCondUpperBound`, see `depUncertaintySpread_uniform_three_wired`
in `UniformLinearCondExample`. -/
theorem depUncertaintySpread_uniform_three {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    depUncertaintySpread ((1 - p) / 2) ((1 + p) / 2) (1 / 2) ((1 + p) / 2) = 1 / 2 := by
  have hne : (1 + p) / 2 ≠ (1 - p) / 2 := by intro h; linarith [hp.1]
  rw [depUncertaintySpread_of_ne hne]
  have hp0 : p ≠ 0 := hp.1.ne'
  field_simp [hp0]
  ring

/-- **Constant-sum degeneracy of `uniformMixingCopula` (Theorem 4.2 lower-bound edge case)**:
for the three-risk standard uniform mixing copula with constant sum `S = 3 / 2`, the tail event
`{S > VaR_p(S)}` has probability zero, so `cdf(S)(VaR_p(S)) = 1 ≠ p` and
`mesRisk unitUniformMeasure p (uniformMixingCopula j) S = 0 < 1 / 2 = μ_j`. -/
theorem uniformMixingCopula_degenerate_mesRisk (j : Fin 3) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let S := aggRisk uniformMixingCopula
    cdf (unitUniformMeasure.map S) (varRisk unitUniformMeasure p S) = 1 ∧
    mesRisk unitUniformMeasure p (uniformMixingCopula j) S = 0 := by
  intro S
  have hS_const : S = fun _ ↦ (3 / 2 : ℝ) := funext uniformMixingCopula_sum_eq
  have hmap : unitUniformMeasure.map S = Measure.dirac (3 / 2) := by
    rw [hS_const, Measure.map_const, measure_univ, one_smul]
  have hvar : varRisk unitUniformMeasure p S = 3 / 2 := by
    rw [varRisk_apply, hmap, Measure.quantile_def]
    refine le_antisymm
      (csInf_le (Measure.bddBelow_setOf_le_cdf _ hp.1) (by
        rw [Set.mem_ofPred_eq, cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
        simp [hp.2.le]))
      (le_csInf (Measure.nonempty_setOf_le_cdf _ hp.2) fun x hx ↦ by
        by_contra hlt; push Not at hlt
        have h0 : cdf (Measure.dirac (3 / 2 : ℝ)) x = 0 := by
          rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]; simp [hlt]
        rw [Set.mem_ofPred_eq, h0] at hx; linarith [hp.1])
  refine ⟨?_, ?_⟩
  · rw [hvar, hmap, cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
    simp
  · rw [mesRisk_apply]
    have hvar' : rvValueAtRisk unitUniformMeasure p S = 3 / 2 := by
      rw [← varRisk_def]; exact hvar
    have hemp : S ⁻¹' Set.Ioi (rvValueAtRisk unitUniformMeasure p S) = ∅ := by
      rw [hvar']; ext u; simp [hS_const]
    rw [hemp, cond_empty]
    simp

/-- **Counterexample to heterogeneous means with common linear parameters (Theorem 4.2)**:
for nonnegative continuous risks `X₀(u) = u ~ Unif[0, 1]` (`μ₀ = 1 / 2`) and
`X₁(u) = 2u ~ Unif[0, 2]` (`μ₁ = 1`), no common `α, β ∈ ℝ` can satisfy
`E[X_i | S] = α + β S` a.s. for both `i = 0, 1`. -/
theorem exists_heterogeneous_no_common_linear_condExp :
    let X : Fin 2 → ℝ → ℝ := ![id, fun u ↦ 2 * u]
    (∀ i, Measurable (X i)) ∧
    (∀ i, ∀ᵐ u ∂unitUniformMeasure, 0 ≤ X i u) ∧
    (∫ u, X 0 u ∂unitUniformMeasure = 1 / 2) ∧
    (∫ u, X 1 u ∂unitUniformMeasure = 1) ∧
    ¬ ∃ α β : ℝ, ∀ i : Fin 2,
      unitUniformMeasure[X i | MeasurableSpace.comap (aggRisk X) inferInstance] =ᵐ[
        unitUniformMeasure] fun u ↦ α + β * aggRisk X u := by
  intro X
  have hmeas : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    fin_cases i
    · exact measurable_id
    · exact measurable_const.mul measurable_id
  have hnonneg : ∀ i : Fin 2, ∀ᵐ u ∂unitUniformMeasure, 0 ≤ X i u := fun i ↦ by
    refine ae_mem_Icc_unitUniformMeasure.mono fun u hu ↦ ?_
    fin_cases i
    · exact hu.1
    · dsimp [X]; linarith [hu.1]
  have hmean0 : ∫ u, X 0 u ∂unitUniformMeasure = 1 / 2 := by
    change ∫ u, u ∂unitUniformMeasure = 1 / 2
    rw [integral_unitUniformMeasure]; simp
  have hmean1 : ∫ u, X 1 u ∂unitUniformMeasure = 1 := by
    change ∫ u, 2 * u ∂unitUniformMeasure = 1
    rw [integral_const_mul, integral_unitUniformMeasure]; norm_num
  refine ⟨hmeas, hnonneg, hmean0, hmean1, ?_⟩
  rintro ⟨α, β, hlin⟩
  have hS_eq : aggRisk X = fun u ↦ 3 * u := by
    ext u; simp [aggRisk_apply, Fin.sum_univ_two, X]; ring
  have hS_meas : Measurable (aggRisk X) := by
    rw [hS_eq]; fun_prop
  have hm_le :
      MeasurableSpace.comap (aggRisk X) inferInstance ≤ (inferInstance : MeasurableSpace ℝ) :=
    hS_meas.comap_le
  have heq0 : ∫ u, X 0 u ∂unitUniformMeasure =
      ∫ u, (α + β * aggRisk X u) ∂unitUniformMeasure := by
    rw [← integral_condExp hm_le, integral_congr_ae (hlin 0)]
  have heq1 : ∫ u, X 1 u ∂unitUniformMeasure =
      ∫ u, (α + β * aggRisk X u) ∂unitUniformMeasure := by
    rw [← integral_condExp hm_le, integral_congr_ae (hlin 1)]
  linarith

end UniformThreeMixingCopula

end Papers.arxiv_2504_19953
