module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour Jamoussi, Giuseppe Serra, Photios A.
   Stavrou, Marios Kountouris, "Cost-Free Personalization via Information-Geometric Projection
   in Bayesian Federated Learning", arXiv:2509.10132 (v2), https://arxiv.org/abs/2509.10132v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Moments.Covariance

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Parametric Bayesian Federated Learning and Information-Geometric Personalization Definitions

This module formalizes the foundational statistical, variational-inference, aggregation, and
information-geometric definitions of Jamoussi, Serra, Stavrou, and Kountouris
(`arXiv:2509.10132v2`), stated on canonical `MeasureTheory`, `ProbabilityTheory`, and
`InformationTheory` carriers:

1. **Variational inference and the negative ELBO surrogate**: normalized Bayes posteriors
   `bayesPosterior`, the negative Evidence Lower Bound `negELBO`, the log-evidence identity
   relating relative entropy from the posterior to `negELBO`, and exact equivalence of their
   variational minimizers over any family `Q`.
2. **Mean-field Gaussian variational family**: diagonal covariance matrices `meanFieldCov`,
   multivariate Gaussian laws `meanFieldGaussian`, the mean-field family `meanFieldFamily`,
   positive definiteness, coordinatewise statistical independence, and parameter identifiability.
3. **Posterior aggregation and IVON variance–Hessian parameterization**: Empirical Arithmetic
   Aggregation (`eaaMean`, `eaaCov`, `eaaGaussian`), closed-form squared-Wasserstein-2 barycenter
   parameters (`w2BaryMean`, `w2BaryStd`, `w2BaryCov`, `w2BaryGaussian`), closed-form reverse-KL
   barycenter precision/covariance/mean parameters (`rklBaryPrecision`, `rklBaryCov`,
   `rklBaryMean`, `rklBaryGaussian`), and the IVON variance–Hessian bijection (`ivonVariance`,
   `ivonHessian`).
4. **Information-geometric local spheres, projections, and `D`-barycenters**: normalized weight
   predicate `IsSimplexWeights` and its bridge `toStdSimplexNNReal` to `Convexity.StdSimplex`,
   divergence balls `localSphere` (and `realLocalSphere` on real vector spaces), constrained
   projection optimality `IsProjectionSolution` (`IsRealProjectionSolution`), `N`-point weighted
   `D`-barycenters `barycenterObj` and `IsDBarycenter`, two-point personalization weights
   `globalWeight` and `localWeight`, two-point barycenter optimality `IsTwoPointBarycenter`
   (`IsRealTwoPointBarycenter`), and first-argument convexity `IsFirstArgConvex`.

## Main declarations

* `Papers.arxiv_2509_10132.bayesPosterior`, `Papers.arxiv_2509_10132.negELBO`,
  `Papers.arxiv_2509_10132.toReal_klDiv_bayesPosterior_eq_negELBO_add`,
  `Papers.arxiv_2509_10132.isMinOn_klDiv_bayesPosterior_iff_isMinOn_negELBO`,
  `Papers.arxiv_2509_10132.klDiv_bayesPosterior_ne_top`,
  `Papers.arxiv_2509_10132.isMinOn_klDiv_bayesPosterior_ennreal_iff_isMinOn_negELBO`,
  `Papers.arxiv_2509_10132.exists_bayesPosterior_negELBO_witness`
* `Papers.arxiv_2509_10132.meanFieldCov`, `Papers.arxiv_2509_10132.meanFieldGaussian`,
  `Papers.arxiv_2509_10132.meanFieldFamily`, `Papers.arxiv_2509_10132.meanFieldGaussian_inj`
* `Papers.arxiv_2509_10132.eaaGaussian`, `Papers.arxiv_2509_10132.w2BaryGaussian`,
  `Papers.arxiv_2509_10132.rklBaryGaussian`, `Papers.arxiv_2509_10132.ivonVariance`,
  `Papers.arxiv_2509_10132.ivonHessian`
* `Papers.arxiv_2509_10132.IsSimplexWeights`, `Papers.arxiv_2509_10132.toStdSimplexNNReal`,
  `Papers.arxiv_2509_10132.localSphere`, `Papers.arxiv_2509_10132.IsProjectionSolution`,
  `Papers.arxiv_2509_10132.barycenterObj`, `Papers.arxiv_2509_10132.IsDBarycenter`,
  `Papers.arxiv_2509_10132.globalWeight`, `Papers.arxiv_2509_10132.localWeight`,
  `Papers.arxiv_2509_10132.IsTwoPointBarycenter`, `Papers.arxiv_2509_10132.IsFirstArgConvex`

## Source correspondence

* `main.tex:146-154`: `bayesPosterior`, `negELBO`,
  `toReal_klDiv_bayesPosterior_eq_negELBO_add`,
  `isMinOn_klDiv_bayesPosterior_iff_isMinOn_negELBO`,
  `klDiv_bayesPosterior_ne_top`,
  `isMinOn_klDiv_bayesPosterior_ennreal_iff_isMinOn_negELBO`,
  `exists_bayesPosterior_negELBO_witness`
* `main.tex:160-163`: `meanFieldCov`, `meanFieldGaussian`,
  `meanFieldFamily`, `indepFun_meanFieldGaussian`
* `main.tex:169-192`: `eaaMean`,
  `eaaCov`, `eaaGaussian`, `w2BaryMean`, `w2BaryStd`, `w2BaryCov`, `w2BaryGaussian`,
  `rklBaryPrecision`, `rklBaryCov`, `rklBaryMean`, `rklBaryGaussian`, `ivonVariance`,
  `ivonHessian`
* `main.tex:201-250`: `localSphere`,
  `realLocalSphere`, `IsProjectionSolution`, `IsRealProjectionSolution`, `barycenterObj`,
  `IsDBarycenter`, `globalWeight`, `localWeight`, `IsTwoPointBarycenter`,
  `IsRealTwoPointBarycenter`, `IsFirstArgConvex`

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2509_10132/ProjectionDuality.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_10132

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Variational inference and the negative ELBO surrogate -/

section VariationalInference

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Normalized Bayes posterior `(∫⁻ θ, lik θ ∂prior)⁻¹ • prior.withDensity lik` associated with a
prior measure `prior` and unnormalized likelihood `lik`. -/
@[nolint defsWithUnderscore]
def bayesPosterior (prior : Measure Θ) (lik : Θ → ℝ≥0∞) : Measure Θ :=
  (∫⁻ θ, lik θ ∂prior)⁻¹ • prior.withDensity lik

/-- Defining formula for `bayesPosterior`. -/
theorem bayesPosterior_def (prior : Measure Θ) (lik : Θ → ℝ≥0∞) :
    bayesPosterior prior lik = (∫⁻ θ, lik θ ∂prior)⁻¹ • prior.withDensity lik := by
  rfl

/-- When the marginal evidence `∫⁻ θ, lik θ ∂prior` is finite and nonzero, `bayesPosterior` is a
probability measure. -/
theorem isProbabilityMeasure_bayesPosterior {prior : Measure Θ} {lik : Θ → ℝ≥0∞}
    (h0 : ∫⁻ θ, lik θ ∂prior ≠ 0) (htop : ∫⁻ θ, lik θ ∂prior ≠ ⊤) :
    IsProbabilityMeasure (bayesPosterior prior lik) := by
  refine ⟨?_⟩
  rw [bayesPosterior_def, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]

/-- The negative Evidence Lower Bound `-(∫ θ, logLik θ ∂q) + (klDiv q prior).toReal` for a
candidate variational distribution `q`, prior `prior`, and log-likelihood `logLik`. -/
@[nolint defsWithUnderscore]
def negELBO (prior : Measure Θ) (logLik : Θ → ℝ) (q : Measure Θ) : ℝ :=
  -(∫ θ, logLik θ ∂q) + (klDiv q prior).toReal

/-- Defining formula for `negELBO`. -/
@[simp, grind =]
theorem negELBO_apply (prior : Measure Θ) (logLik : Θ → ℝ) (q : Measure Θ) :
    negELBO prior logLik q = -(∫ θ, logLik θ ∂q) + (klDiv q prior).toReal := by
  rfl

/-- Unapplied unfolding equation for `negELBO`. -/
theorem negELBO_def (prior : Measure Θ) (logLik : Θ → ℝ) :
    negELBO prior logLik = fun q ↦ -(∫ θ, logLik θ ∂q) + (klDiv q prior).toReal := by
  rfl

private lemma bayesPosterior_eq_withDensity_exp {prior : Measure Θ} {logLik : Θ → ℝ}
    (h0 : ∫⁻ θ, ENNReal.ofReal (Real.exp (logLik θ)) ∂prior ≠ 0)
    (htop : ∫⁻ θ, ENNReal.ofReal (Real.exp (logLik θ)) ∂prior ≠ ⊤) :
    bayesPosterior prior (fun θ ↦ ENNReal.ofReal (Real.exp (logLik θ))) =
      prior.withDensity (fun θ ↦
        ENNReal.ofReal (Real.exp (logLik θ -
          Real.log (∫⁻ θ', ENNReal.ofReal (Real.exp (logLik θ')) ∂prior).toReal))) := by
  set Z := ∫⁻ θ, ENNReal.ofReal (Real.exp (logLik θ)) ∂prior
  have hZpos : 0 < Z.toReal := ENNReal.toReal_pos h0 htop
  refine Measure.ext fun s hs ↦ ?_
  rw [bayesPosterior_def, smul_apply, withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr h0)]
  refine lintegral_congr fun θ ↦ ?_
  rw [Real.exp_sub, Real.exp_log hZpos, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le), ENNReal.ofReal_inv_of_pos hZpos,
    ENNReal.ofReal_toReal htop]

private lemma prior_ac_bayesPosterior_exp {prior : Measure Θ} {logLik : Θ → ℝ}
    (hlog : AEMeasurable logLik prior)
    (h0 : ∫⁻ θ, ENNReal.ofReal (Real.exp (logLik θ)) ∂prior ≠ 0)
    (htop : ∫⁻ θ, ENNReal.ofReal (Real.exp (logLik θ)) ∂prior ≠ ⊤) :
    prior ≪ bayesPosterior prior (fun θ ↦ ENNReal.ofReal (Real.exp (logLik θ))) := by
  rw [bayesPosterior_eq_withDensity_exp h0 htop]
  set c := Real.log (∫⁻ θ', ENNReal.ofReal (Real.exp (logLik θ')) ∂prior).toReal
  have hm : AEMeasurable (fun θ ↦ ENNReal.ofReal (Real.exp (logLik θ - c))) prior :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.measurable_exp.comp_aemeasurable (hlog.sub_const c))
  exact withDensity_absolutelyContinuous' hm
    (Filter.Eventually.of_forall fun θ ↦
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')

/-- Relative entropy from a probability measure `q` to the Bayes posterior associated with a
probability prior `prior` equals the negative ELBO plus the log marginal evidence
`Real.log Z.toReal`. -/
theorem toReal_klDiv_bayesPosterior_eq_negELBO_add {prior : Measure Θ}
    [IsProbabilityMeasure prior] {logLik : Θ → ℝ} (hlog : AEMeasurable logLik prior)
    (h0 : ∫⁻ θ, ENNReal.ofReal (Real.exp (logLik θ)) ∂prior ≠ 0)
    (htop : ∫⁻ θ, ENNReal.ofReal (Real.exp (logLik θ)) ∂prior ≠ ⊤)
    {q : Measure Θ} [IsProbabilityMeasure q] (hq_fin : klDiv q prior ≠ ⊤)
    (hq_int : Integrable logLik q) :
    (klDiv q (bayesPosterior prior (fun θ ↦ ENNReal.ofReal (Real.exp (logLik θ))))).toReal =
      negELBO prior logLik q +
        Real.log (∫⁻ θ, ENNReal.ofReal (Real.exp (logLik θ)) ∂prior).toReal := by
  set lik : Θ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (Real.exp (logLik θ))
  set Z := ∫⁻ θ, lik θ ∂prior
  set post := bayesPosterior prior lik
  have : IsProbabilityMeasure post := isProbabilityMeasure_bayesPosterior h0 htop
  obtain ⟨hqp, hq_llr⟩ := klDiv_ne_top_iff.mp hq_fin
  have hp_post : prior ≪ post := prior_ac_bayesPosterior_exp hlog h0 htop
  have hq_post : q ≪ post := hqp.trans hp_post
  have hllr_post : llr post prior =ᵐ[prior] fun θ ↦ logLik θ - Real.log Z.toReal := by
    rw [show post = bayesPosterior prior lik from rfl, bayesPosterior_eq_withDensity_exp h0 htop]
    exact TauCeti.llr_withDensity_exp (hlog.sub_const _)
  have hchain : llr q post + llr post prior =ᵐ[q] llr q prior := TauCeti.llr_add_llr hq_post hqp
  have hllr_q : llr q post =ᵐ[q] fun θ ↦ (llr q prior θ - logLik θ) + Real.log Z.toReal := by
    filter_upwards [hchain, hqp.ae_le hllr_post] with θ h1 h2
    simp only [Pi.add_apply] at h1
    linarith
  have hkl_post : (klDiv q post).toReal = ∫ θ, llr q post θ ∂q :=
    toReal_klDiv_of_measure_eq hq_post (by simp)
  have hkl_prior : (klDiv q prior).toReal = ∫ θ, llr q prior θ ∂q :=
    toReal_klDiv_of_measure_eq hqp (by simp)
  rw [hkl_post, integral_congr_ae hllr_q,
    integral_add (f := fun θ ↦ llr q prior θ - logLik θ) (hq_llr.sub hq_int) (integrable_const _),
    integral_sub hq_llr hq_int, integral_const, probReal_univ, one_smul, ← hkl_prior,
    negELBO_apply]
  ring

/-- Minimizing the relative entropy `q ↦ (klDiv q post).toReal` to the Bayes posterior over a
variational family `Q` of probability measures is equivalent to minimizing `negELBO prior logLik`
over `Q`. -/
theorem isMinOn_klDiv_bayesPosterior_iff_isMinOn_negELBO {prior : Measure Θ}
    [IsProbabilityMeasure prior] {logLik : Θ → ℝ} (hlog : AEMeasurable logLik prior)
    (h0 : ∫⁻ θ, ENNReal.ofReal (Real.exp (logLik θ)) ∂prior ≠ 0)
    (htop : ∫⁻ θ, ENNReal.ofReal (Real.exp (logLik θ)) ∂prior ≠ ⊤)
    {Q : Set (Measure Θ)} (hQ_prob : ∀ q ∈ Q, IsProbabilityMeasure q)
    (hQ_fin : ∀ q ∈ Q, klDiv q prior ≠ ⊤) (hQ_int : ∀ q ∈ Q, Integrable logLik q)
    {qStar : Measure Θ} (hqStar : qStar ∈ Q) :
    IsMinOn (fun q ↦
        (klDiv q (bayesPosterior prior (fun θ ↦ ENNReal.ofReal (Real.exp (logLik θ))))).toReal)
        Q qStar ↔
      IsMinOn (negELBO prior logLik) Q qStar := by
  simp only [isMinOn_iff]
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · have h1 := h q hq
    have := hQ_prob qStar hqStar
    have := hQ_prob q hq
    rw [toReal_klDiv_bayesPosterior_eq_negELBO_add hlog h0 htop (hQ_fin qStar hqStar)
        (hQ_int qStar hqStar),
      toReal_klDiv_bayesPosterior_eq_negELBO_add hlog h0 htop (hQ_fin q hq) (hQ_int q hq)] at h1
    linarith
  · have h1 := h q hq
    have := hQ_prob qStar hqStar
    have := hQ_prob q hq
    rw [toReal_klDiv_bayesPosterior_eq_negELBO_add hlog h0 htop (hQ_fin qStar hqStar)
        (hQ_int qStar hqStar),
      toReal_klDiv_bayesPosterior_eq_negELBO_add hlog h0 htop (hQ_fin q hq) (hQ_int q hq)]
    linarith

/-- Relative entropy from a probability measure `q` to the Bayes posterior associated with a
probability prior `prior` is finite whenever `klDiv q prior ≠ ⊤` and `logLik` is `q`-integrable. -/
theorem klDiv_bayesPosterior_ne_top {prior : Measure Θ}
    [IsProbabilityMeasure prior] {logLik : Θ → ℝ} (hlog : AEMeasurable logLik prior)
    (h0 : ∫⁻ θ, ENNReal.ofReal (Real.exp (logLik θ)) ∂prior ≠ 0)
    (htop : ∫⁻ θ, ENNReal.ofReal (Real.exp (logLik θ)) ∂prior ≠ ⊤)
    {q : Measure Θ} [IsProbabilityMeasure q] (hq_fin : klDiv q prior ≠ ⊤)
    (hq_int : Integrable logLik q) :
    klDiv q (bayesPosterior prior (fun θ ↦ ENNReal.ofReal (Real.exp (logLik θ)))) ≠ ⊤ := by
  set lik : Θ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (Real.exp (logLik θ))
  set Z := ∫⁻ θ, lik θ ∂prior
  set post := bayesPosterior prior lik
  have : IsProbabilityMeasure post := isProbabilityMeasure_bayesPosterior h0 htop
  obtain ⟨hqp, hq_llr⟩ := klDiv_ne_top_iff.mp hq_fin
  have hp_post : prior ≪ post := prior_ac_bayesPosterior_exp hlog h0 htop
  have hq_post : q ≪ post := hqp.trans hp_post
  have hllr_post : llr post prior =ᵐ[prior] fun θ ↦ logLik θ - Real.log Z.toReal := by
    rw [show post = bayesPosterior prior lik from rfl, bayesPosterior_eq_withDensity_exp h0 htop]
    exact TauCeti.llr_withDensity_exp (hlog.sub_const _)
  have hchain : llr q post + llr post prior =ᵐ[q] llr q prior := TauCeti.llr_add_llr hq_post hqp
  have hllr_q : llr q post =ᵐ[q] fun θ ↦ (llr q prior θ - logLik θ) + Real.log Z.toReal := by
    filter_upwards [hchain, hqp.ae_le hllr_post] with θ h1 h2
    simp only [Pi.add_apply] at h1
    linarith
  exact klDiv_ne_top_iff.mpr
    ⟨hq_post, ((hq_llr.sub hq_int).add (integrable_const _)).congr hllr_q.symm⟩

/-- Minimizing the `ℝ≥0∞`-valued relative entropy `q ↦ klDiv q post` to the Bayes posterior over a
variational family `Q` of probability measures is equivalent to minimizing `negELBO prior logLik`
over `Q`. -/
theorem isMinOn_klDiv_bayesPosterior_ennreal_iff_isMinOn_negELBO {prior : Measure Θ}
    [IsProbabilityMeasure prior] {logLik : Θ → ℝ} (hlog : AEMeasurable logLik prior)
    (h0 : ∫⁻ θ, ENNReal.ofReal (Real.exp (logLik θ)) ∂prior ≠ 0)
    (htop : ∫⁻ θ, ENNReal.ofReal (Real.exp (logLik θ)) ∂prior ≠ ⊤)
    {Q : Set (Measure Θ)} (hQ_prob : ∀ q ∈ Q, IsProbabilityMeasure q)
    (hQ_fin : ∀ q ∈ Q, klDiv q prior ≠ ⊤) (hQ_int : ∀ q ∈ Q, Integrable logLik q)
    {qStar : Measure Θ} (hqStar : qStar ∈ Q) :
    IsMinOn (fun q ↦
        klDiv q (bayesPosterior prior (fun θ ↦ ENNReal.ofReal (Real.exp (logLik θ))))) Q qStar ↔
      IsMinOn (negELBO prior logLik) Q qStar := by
  rw [← isMinOn_klDiv_bayesPosterior_iff_isMinOn_negELBO hlog h0 htop hQ_prob hQ_fin hQ_int hqStar]
  simp only [isMinOn_iff]
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · have := hQ_prob qStar hqStar
    have := hQ_prob q hq
    exact (ENNReal.toReal_le_toReal
      (klDiv_bayesPosterior_ne_top hlog h0 htop (hQ_fin qStar hqStar) (hQ_int qStar hqStar))
      (klDiv_bayesPosterior_ne_top hlog h0 htop (hQ_fin q hq) (hQ_int q hq))).mpr (h q hq)
  · have := hQ_prob qStar hqStar
    have := hQ_prob q hq
    exact (ENNReal.toReal_le_toReal
      (klDiv_bayesPosterior_ne_top hlog h0 htop (hQ_fin qStar hqStar) (hQ_int qStar hqStar))
      (klDiv_bayesPosterior_ne_top hlog h0 htop (hQ_fin q hq) (hQ_int q hq))).mp (h q hq)

/-- Non-degenerate concrete witness on `Bool` illustrating
`toReal_klDiv_bayesPosterior_eq_negELBO_add` and
`isMinOn_klDiv_bayesPosterior_ennreal_iff_isMinOn_negELBO` with a nontrivial posterior
`qStar ≠ prior`. -/
theorem exists_bayesPosterior_negELBO_witness :
    ∃ (prior : Measure Bool) (logLik : Bool → ℝ) (Q : Set (Measure Bool))
      (qStar : Measure Bool),
      IsProbabilityMeasure prior ∧
      IsProbabilityMeasure qStar ∧
      qStar ∈ Q ∧
      qStar ≠ prior ∧
      logLik false ≠ logLik true ∧
      (klDiv qStar (bayesPosterior prior
        (fun b ↦ ENNReal.ofReal (Real.exp (logLik b))))).toReal =
        negELBO prior logLik qStar +
          Real.log (∫⁻ b, ENNReal.ofReal (Real.exp (logLik b)) ∂prior).toReal ∧
      negELBO prior logLik qStar =
        -Real.log (∫⁻ b, ENNReal.ofReal (Real.exp (logLik b)) ∂prior).toReal ∧
      IsMinOn (fun q ↦ klDiv q (bayesPosterior prior
        (fun b ↦ ENNReal.ofReal (Real.exp (logLik b))))) Q qStar ∧
      IsMinOn (negELBO prior logLik) Q qStar := by
  let prior : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  let logLik : Bool → ℝ := fun b ↦ if b then 1 else 0
  let Q : Set (Measure Bool) := {q | IsProbabilityMeasure q}
  let lik : Bool → ℝ≥0∞ := fun b ↦ ENNReal.ofReal (Real.exp (logLik b))
  let qStar : Measure Bool := bayesPosterior prior lik
  have hprior_univ : prior Set.univ = 1 := by
    simp [prior, ENNReal.inv_two_add_inv_two]
  have hprior : IsProbabilityMeasure prior := ⟨hprior_univ⟩
  have hZ_eq : ∫⁻ b, lik b ∂prior = 2⁻¹ + 2⁻¹ * ENNReal.ofReal (Real.exp 1) := by
    simp [prior, lik, logLik]
  have h0 : ∫⁻ b, lik b ∂prior ≠ 0 := by
    rw [hZ_eq]
    exact ne_of_gt (lt_of_lt_of_le (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) le_self_add)
  have htop : ∫⁻ b, lik b ∂prior ≠ ⊤ := by
    rw [hZ_eq]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.inv_ne_top.mpr two_ne_zero,
        ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero) ENNReal.ofReal_ne_top⟩
  have hqStar : IsProbabilityMeasure qStar := isProbabilityMeasure_bayesPosterior h0 htop
  have hlog : AEMeasurable logLik prior := Measurable.of_discrete.aemeasurable
  have hQ_fin : ∀ q ∈ Q, klDiv q prior ≠ ⊤ := by
    intro q hq
    have : IsProbabilityMeasure q := hq
    refine klDiv_ne_top_iff.mpr ⟨?_, Integrable.of_finite⟩
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    have hs_empty : s = ∅ := by
      ext b
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hb
      have hpos : (0 : ℝ≥0∞) < prior {b} := by
        cases b <;> simp [prior, ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top]
      exact hpos.ne' (le_antisymm (hs ▸ measure_mono (Set.singleton_subset_iff.mpr hb)) zero_le)
    simp [hs_empty]
  have hQ_int : ∀ q ∈ Q, Integrable logLik q := by
    intro q hq
    have : IsProbabilityMeasure q := hq
    exact Integrable.of_finite
  have hne : qStar ≠ prior := by
    intro h_eq
    have htrue := congrArg (fun μ : Measure Bool ↦ μ {true}) h_eq
    have hprior_true : prior {true} = 2⁻¹ := by
      simp [prior]
    have hqStar_true :
        qStar {true} = (∫⁻ b, lik b ∂prior)⁻¹ * (2⁻¹ * ENNReal.ofReal (Real.exp 1)) := by
      simp [qStar, bayesPosterior_def, withDensity_apply _ (measurableSet_singleton true),
        Measure.restrict_singleton, prior, lik, logLik]
    rw [hqStar_true, hprior_true, hZ_eq] at htrue
    have hreal := congrArg ENNReal.toReal htrue
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_add (ENNReal.inv_ne_top.mpr two_ne_zero)
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero) ENNReal.ofReal_ne_top),
      ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (Real.exp_nonneg 1)] at hreal
    have hden : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ * Real.exp 1 ≠ 0 := by
      linarith [Real.exp_pos 1]
    rw [inv_mul_eq_iff_eq_mul₀ hden] at hreal
    have hexp1 : Real.exp 1 = 1 := by linarith
    have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  have helbo_eq :=
    toReal_klDiv_bayesPosterior_eq_negELBO_add hlog h0 htop (hQ_fin qStar hqStar)
      (hQ_int qStar hqStar)
  have hkl_self : (klDiv qStar qStar).toReal = 0 := by
    simp [klDiv_self]
  have hmin_kl : IsMinOn (fun q ↦ klDiv q qStar) Q qStar := by
    rw [isMinOn_iff]
    intro q _
    rw [klDiv_self]
    exact zero_le
  have hmin_elbo : IsMinOn (negELBO prior logLik) Q qStar :=
    (isMinOn_klDiv_bayesPosterior_ennreal_iff_isMinOn_negELBO hlog h0 htop
      (fun q hq ↦ hq) hQ_fin hQ_int hqStar).mp hmin_kl
  refine ⟨prior, logLik, Q, qStar, hprior, hqStar, hqStar, hne, ?_, helbo_eq, ?_, hmin_kl,
    hmin_elbo⟩
  · simp [logLik]
  · change (klDiv qStar qStar).toReal =
      negELBO prior logLik qStar + Real.log (∫⁻ b, lik b ∂prior).toReal at helbo_eq
    linarith

end VariationalInference

/-! ### 2. Mean-field Gaussian variational family -/

section MeanFieldCov

variable {ι : Type*} [DecidableEq ι]

/-- Diagonal covariance matrix `diag(σ₁², …, σ_d²)` parameterized by per-coordinate scale vector
`σ : ι → ℝ`. -/
@[nolint defsWithUnderscore]
def meanFieldCov (σ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ (σ i) ^ 2

/-- Defining formula for `meanFieldCov`. -/
theorem meanFieldCov_def (σ : ι → ℝ) :
    meanFieldCov σ = Matrix.diagonal fun i ↦ (σ i) ^ 2 := by
  rfl

/-- Entrywise evaluation of `meanFieldCov`. -/
@[simp, grind =]
theorem meanFieldCov_apply (σ : ι → ℝ) (i j : ι) :
    meanFieldCov σ i j = if i = j then (σ i) ^ 2 else 0 := by
  by_cases h : i = j <;> simp [meanFieldCov, h]

/-- Diagonal entry of `meanFieldCov`. -/
theorem meanFieldCov_apply_same (σ : ι → ℝ) (i : ι) :
    meanFieldCov σ i i = (σ i) ^ 2 := by
  simp [meanFieldCov]

/-- Positive semidefiniteness of `meanFieldCov σ` for any `σ : ι → ℝ`. -/
theorem posSemidef_meanFieldCov [Finite ι] (σ : ι → ℝ) : (meanFieldCov σ).PosSemidef := by
  let _ := Fintype.ofFinite ι
  rw [meanFieldCov_def]
  exact PosSemidef.diagonal fun i ↦ sq_nonneg (σ i)

/-- Positive definiteness of `meanFieldCov σ` when every entry of `σ` is nonzero. -/
theorem posDef_meanFieldCov [Finite ι] {σ : ι → ℝ} (hσ : ∀ i, σ i ≠ 0) :
    (meanFieldCov σ).PosDef := by
  let _ := Fintype.ofFinite ι
  rw [meanFieldCov_def]
  exact PosDef.diagonal fun i ↦ sq_pos_of_ne_zero (hσ i)

end MeanFieldCov

section MeanFieldGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mean-field multivariate Gaussian distribution `𝒩(μ, diag(σ²))` on `EuclideanSpace ℝ ι`. -/
@[nolint defsWithUnderscore]
def meanFieldGaussian (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian μ (meanFieldCov σ)

/-- Defining formula for `meanFieldGaussian`. -/
theorem meanFieldGaussian_def (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ) :
    meanFieldGaussian μ σ = multivariateGaussian μ (meanFieldCov σ) := by
  rfl

/-- Every `meanFieldGaussian` is a Borel probability measure. -/
instance instIsProbabilityMeasureMeanFieldGaussian (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ) :
    IsProbabilityMeasure (meanFieldGaussian μ σ) := by
  rw [meanFieldGaussian_def]
  infer_instance

/-- Every `meanFieldGaussian` is a Gaussian measure. -/
instance instIsGaussianMeanFieldGaussian (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ) :
    IsGaussian (meanFieldGaussian μ σ) := by
  rw [meanFieldGaussian_def]
  infer_instance

/-- The mean of `meanFieldGaussian μ σ` is `μ`. -/
@[simp, grind =]
theorem integral_id_meanFieldGaussian (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ) :
    ∫ x, x ∂meanFieldGaussian μ σ = μ := by
  rw [meanFieldGaussian_def, integral_id_multivariateGaussian]

/-- The covariance matrix of `meanFieldGaussian μ σ` is `meanFieldCov σ`. -/
@[simp, grind =]
theorem covMatrix_meanFieldGaussian (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ) :
    TauCeti.covMatrix (meanFieldGaussian μ σ) = meanFieldCov σ := by
  rw [meanFieldGaussian_def,
    TauCeti.Probability.covMatrix_multivariateGaussian μ (posSemidef_meanFieldCov σ)]

/-- Under `meanFieldGaussian μ σ`, each coordinate `x j` is independent of the tuple of remaining
coordinates. -/
theorem indepFun_meanFieldGaussian (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ) (j : ι) :
    IndepFun (fun x : EuclideanSpace ℝ ι ↦ x j)
      (fun x (i : {i : ι // i ≠ j}) ↦ x i.1) (meanFieldGaussian μ σ) := by
  rw [meanFieldGaussian_def,
    InformationTheory.indepFun_eval_rest_multivariateGaussian_iff μ (posSemidef_meanFieldCov σ) j]
  intro i hij
  simp [hij]

/-- Parameter identifiability of `meanFieldGaussian` on strictly positive standard deviations. -/
theorem meanFieldGaussian_inj {μ₁ μ₂ : EuclideanSpace ℝ ι} {σ₁ σ₂ : ι → ℝ}
    (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ i, 0 < σ₂ i) :
    meanFieldGaussian μ₁ σ₁ = meanFieldGaussian μ₂ σ₂ ↔ μ₁ = μ₂ ∧ σ₁ = σ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hμ, hσ⟩ ↦ by rw [hμ, hσ]⟩
  have hμ : μ₁ = μ₂ := by
    rw [← integral_id_meanFieldGaussian μ₁ σ₁, h, integral_id_meanFieldGaussian]
  have hcov : meanFieldCov σ₁ = meanFieldCov σ₂ := by
    rw [← covMatrix_meanFieldGaussian μ₁ σ₁, h, covMatrix_meanFieldGaussian]
  refine ⟨hμ, funext fun i ↦ ?_⟩
  have hi : (σ₁ i) ^ 2 = (σ₂ i) ^ 2 := by
    simpa [meanFieldCov] using congrArg (fun M ↦ M i i) hcov
  nlinarith [hσ₁ i, hσ₂ i]

end MeanFieldGaussian

/-- The mean-field Gaussian variational family consisting of `d`-dimensional Gaussian measures with
strictly positive independent marginal variances. -/
@[nolint defsWithUnderscore]
def meanFieldFamily (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set (Measure (EuclideanSpace ℝ ι)) :=
  {P | ∃ (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ), (∀ i, 0 < σ i) ∧ P = meanFieldGaussian μ σ}

/-- Membership characterization for `meanFieldFamily`. -/
@[simp, grind =]
theorem mem_meanFieldFamily_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (EuclideanSpace ℝ ι)} :
    P ∈ meanFieldFamily ι ↔
      ∃ (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ), (∀ i, 0 < σ i) ∧ P = meanFieldGaussian μ σ := by
  rfl

/-- Unapplied defining equation for `meanFieldFamily`. -/
theorem meanFieldFamily_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    meanFieldFamily ι =
      {P | ∃ (μ : EuclideanSpace ℝ ι) (σ : ι → ℝ),
        (∀ i, 0 < σ i) ∧ P = meanFieldGaussian μ σ} := by
  rfl

/-- `meanFieldGaussian μ σ` belongs to `meanFieldFamily ι` whenever `∀ i, 0 < σ i`. -/
theorem meanFieldGaussian_mem_meanFieldFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) :
    meanFieldGaussian μ σ ∈ meanFieldFamily ι :=
  ⟨μ, σ, hσ, rfl⟩

/-! ### 3. Posterior aggregation operators and IVON variance–Hessian relation -/

section AggregationMeans

variable {κ ι : Type*} [Fintype κ]

/-- Empirical Arithmetic Aggregation (EAA) mean `∑ k, w k • μ k`. -/
@[nolint defsWithUnderscore]
def eaaMean (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∑ k, w k • μ k

/-- Coordinate evaluation of `eaaMean`. -/
@[simp, grind =]
theorem eaaMean_apply (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (i : ι) :
    eaaMean w μ i = ∑ k, w k * μ k i := by
  simp [eaaMean, WithLp.ofLp_sum, Finset.sum_apply]

/-- Unapplied unfolding equation for `eaaMean`. -/
theorem eaaMean_def (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) :
    eaaMean w μ = ∑ k, w k • μ k := by
  rfl

/-- Empirical Arithmetic Aggregation (EAA) covariance `∑ k, w k • S k`. -/
@[nolint defsWithUnderscore]
def eaaCov (w : κ → ℝ) (S : κ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ k, w k • S k

/-- Entrywise formula for `eaaCov`. -/
@[simp, grind =]
theorem eaaCov_apply (w : κ → ℝ) (S : κ → Matrix ι ι ℝ) (i j : ι) :
    eaaCov w S i j = ∑ k, w k * S k i j := by
  simp [eaaCov, Matrix.sum_apply]

/-- Unapplied unfolding equation for `eaaCov`. -/
theorem eaaCov_def (w : κ → ℝ) (S : κ → Matrix ι ι ℝ) :
    eaaCov w S = ∑ k, w k • S k := by
  rfl

/-- Closed-form Wasserstein-2 barycenter mean `∑ k, w k • μ k`. -/
@[nolint defsWithUnderscore]
def w2BaryMean (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∑ k, w k • μ k

/-- Coordinate evaluation of `w2BaryMean`. -/
@[simp, grind =]
theorem w2BaryMean_apply (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (i : ι) :
    w2BaryMean w μ i = ∑ k, w k * μ k i := by
  simp [w2BaryMean, WithLp.ofLp_sum, Finset.sum_apply]

/-- Unapplied unfolding equation for `w2BaryMean`. -/
theorem w2BaryMean_def (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) :
    w2BaryMean w μ = ∑ k, w k • μ k := by
  rfl

/-- Per-coordinate standard-deviation average `∑ k, w k * σ k i` for mean-field Wasserstein-2
aggregation. -/
@[nolint defsWithUnderscore]
def w2BaryStd (w : κ → ℝ) (σ : κ → ι → ℝ) : ι → ℝ :=
  fun i ↦ ∑ k, w k * σ k i

/-- Coordinate evaluation of `w2BaryStd`. -/
@[simp, grind =]
theorem w2BaryStd_apply (w : κ → ℝ) (σ : κ → ι → ℝ) (i : ι) :
    w2BaryStd w σ i = ∑ k, w k * σ k i := by
  rfl

/-- Unapplied unfolding equation for `w2BaryStd`. -/
theorem w2BaryStd_def (w : κ → ℝ) (σ : κ → ι → ℝ) :
    w2BaryStd w σ = fun i ↦ ∑ k, w k * σ k i := by
  rfl

end AggregationMeans

section AggregationMeasures

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- Empirical Arithmetic Aggregation Gaussian posterior `𝒩(μ_EAA, Σ_EAA)`. -/
@[nolint defsWithUnderscore]
def eaaGaussian (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (eaaMean w μ) (eaaCov w S)

/-- Defining formula for `eaaGaussian`. -/
theorem eaaGaussian_def (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    eaaGaussian w μ S = multivariateGaussian (eaaMean w μ) (eaaCov w S) := by
  rfl

/-- Closed-form commuting/diagonal Wasserstein-2 barycenter covariance
`(∑ k, w k • (S k)^(1/2)) ^ 2`. -/
@[nolint defsWithUnderscore]
def w2BaryCov (w : κ → ℝ) (S : κ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (∑ k, w k • CFC.sqrt (S k)) ^ 2

/-- Unapplied unfolding equation for `w2BaryCov`. -/
theorem w2BaryCov_def (w : κ → ℝ) (S : κ → Matrix ι ι ℝ) :
    w2BaryCov w S = (∑ k, w k • CFC.sqrt (S k)) ^ 2 := by
  rfl

/-- Closed-form mean-field Wasserstein-2 barycenter Gaussian `𝒩(μ_{W₂²}, diag(σ_{W₂²}²))`. -/
@[nolint defsWithUnderscore]
def w2BaryGaussian (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (σ : κ → ι → ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  meanFieldGaussian (w2BaryMean w μ) (w2BaryStd w σ)

/-- Defining formula for `w2BaryGaussian`. -/
theorem w2BaryGaussian_def (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (σ : κ → ι → ℝ) :
    w2BaryGaussian w μ σ = meanFieldGaussian (w2BaryMean w μ) (w2BaryStd w σ) := by
  rfl

/-- Reverse-KL barycenter precision matrix `∑ k, w k • (S k)⁻¹`. -/
@[nolint defsWithUnderscore]
def rklBaryPrecision (w : κ → ℝ) (S : κ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ k, w k • (S k)⁻¹

/-- Entrywise evaluation of `rklBaryPrecision`. -/
@[simp, grind =]
theorem rklBaryPrecision_apply (w : κ → ℝ) (S : κ → Matrix ι ι ℝ) (i j : ι) :
    rklBaryPrecision w S i j = ∑ k, w k * (S k)⁻¹ i j := by
  simp [rklBaryPrecision, Matrix.sum_apply]

/-- Unapplied unfolding equation for `rklBaryPrecision`. -/
theorem rklBaryPrecision_def (w : κ → ℝ) (S : κ → Matrix ι ι ℝ) :
    rklBaryPrecision w S = ∑ k, w k • (S k)⁻¹ := by
  rfl

/-- Reverse-KL barycenter covariance matrix `(∑ k, w k • (S k)⁻¹)⁻¹`. -/
@[nolint defsWithUnderscore]
def rklBaryCov (w : κ → ℝ) (S : κ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (rklBaryPrecision w S)⁻¹

/-- Unapplied unfolding equation for `rklBaryCov`. -/
theorem rklBaryCov_def (w : κ → ℝ) (S : κ → Matrix ι ι ℝ) :
    rklBaryCov w S = (∑ k, w k • (S k)⁻¹)⁻¹ := by
  rfl

/-- Reverse-KL barycenter mean `Σ_RKL (∑ k, w k • (S k)⁻¹ μ_k)`. -/
@[nolint defsWithUnderscore]
def rklBaryMean (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι :=
  Matrix.toEuclideanLin (rklBaryCov w S)
    (∑ k, w k • Matrix.toEuclideanLin (S k)⁻¹ (μ k))

/-- Unapplied unfolding equation for `rklBaryMean`. -/
theorem rklBaryMean_def (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    rklBaryMean w μ S =
      Matrix.toEuclideanLin (rklBaryCov w S)
        (∑ k, w k • Matrix.toEuclideanLin (S k)⁻¹ (μ k)) := by
  rfl

/-- Reverse-KL barycenter Gaussian distribution `𝒩(μ_RKL, Σ_RKL)`. -/
@[nolint defsWithUnderscore]
def rklBaryGaussian (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (rklBaryMean w μ S) (rklBaryCov w S)

/-- Defining formula for `rklBaryGaussian`. -/
theorem rklBaryGaussian_def (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    rklBaryGaussian w μ S = multivariateGaussian (rklBaryMean w μ S) (rklBaryCov w S) := by
  rfl

end AggregationMeasures

section IVON

/-- IVON per-parameter posterior variance `σ² = (N * (h + δ))⁻¹` from effective sample size `N`,
diagonal Hessian approximation `h`, and weight decay `δ`. -/
@[nolint defsWithUnderscore]
def ivonVariance (N h δ : ℝ) : ℝ :=
  (N * (h + δ))⁻¹

/-- Defining formula for `ivonVariance`. -/
@[simp, grind =]
theorem ivonVariance_apply (N h δ : ℝ) :
    ivonVariance N h δ = (N * (h + δ))⁻¹ := by
  rfl

/-- Inverse IVON Hessian reconstruction `h = (N * σ²)⁻¹ - δ` from variance `σ²`. -/
@[nolint defsWithUnderscore]
def ivonHessian (N σSq δ : ℝ) : ℝ :=
  (N * σSq)⁻¹ - δ

/-- Defining formula for `ivonHessian`. -/
@[simp, grind =]
theorem ivonHessian_apply (N σSq δ : ℝ) :
    ivonHessian N σSq δ = (N * σSq)⁻¹ - δ := by
  rfl

/-- `ivonVariance N h δ` is strictly positive whenever `0 < N` and `0 < h + δ`. -/
theorem ivonVariance_pos {N h δ : ℝ} (hN : 0 < N) (hhδ : 0 < h + δ) :
    0 < ivonVariance N h δ :=
  inv_pos.mpr (mul_pos hN hhδ)

/-- Exact round-trip reconstruction of the local IVON Hessian from its variance. -/
theorem ivonHessian_ivonVariance {N h δ : ℝ} (hN : N ≠ 0) (hhδ : h + δ ≠ 0) :
    ivonHessian N (ivonVariance N h δ) δ = h := by
  have hne : N * (h + δ) ≠ 0 := mul_ne_zero hN hhδ
  have h1 : N * (N * (h + δ))⁻¹ = (h + δ)⁻¹ := by
    calc
      N * (N * (h + δ))⁻¹ = ((h + δ)⁻¹ * (N * (h + δ))) * (N * (h + δ))⁻¹ := by
        congr 1
        rw [mul_left_comm, inv_mul_cancel₀ hhδ, mul_one]
      _ = (h + δ)⁻¹ * ((N * (h + δ)) * (N * (h + δ))⁻¹) := by rw [mul_assoc]
      _ = (h + δ)⁻¹ := by rw [mul_inv_cancel₀ hne, mul_one]
  rw [ivonVariance_apply, ivonHessian_apply, h1, inv_inv, add_sub_cancel_right]

/-- Exact round-trip reconstruction of the IVON variance from its reconstructed Hessian. -/
theorem ivonVariance_ivonHessian {N σSq δ : ℝ} (hN : N ≠ 0) (hσ : σSq ≠ 0) :
    ivonVariance N (ivonHessian N σSq δ) δ = σSq := by
  simp only [ivonVariance_apply, ivonHessian_apply, sub_add_cancel]
  field_simp

end IVON

/-! ### 4. Information-geometric local spheres, projections, and `D`-barycenters -/

section InformationGeometry

/-- Normalized nonnegative weight predicate `(∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1` on a finite index
type `κ`. -/
@[nolint defsWithUnderscore]
def IsSimplexWeights {κ : Type*} [Fintype κ] (w : κ → ℝ) : Prop :=
  (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1

/-- Equivalence characterization for `IsSimplexWeights`. -/
@[simp, grind =]
theorem isSimplexWeights_iff {κ : Type*} [Fintype κ] {w : κ → ℝ} :
    IsSimplexWeights w ↔ (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 := by
  rfl

/-- Unapplied defining equation for `IsSimplexWeights`. -/
theorem isSimplexWeights_def {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    IsSimplexWeights w ↔ (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 := by
  rfl

/-- Every normalized weight vector `IsSimplexWeights w` has at least one strictly positive
coordinate. -/
theorem IsSimplexWeights.exists_pos {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsSimplexWeights w) : ∃ k, 0 < w k := by
  by_contra! hall
  have h0 : ∑ k, w k = 0 :=
    Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) (hw.1 k)
  linarith [hw.2]

/-- Canonical promotion of `IsSimplexWeights w` into `Convexity.StdSimplex ℝ≥0 κ`. -/
@[nolint defsWithUnderscore]
def toStdSimplexNNReal {κ : Type*} [Fintype κ] {w : κ → ℝ} (hw : IsSimplexWeights w) :
    Convexity.StdSimplex ℝ≥0 κ where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦ Real.toNNReal (w k)
  nonneg := by intro k; exact zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    ext
    push_cast
    calc
      ∑ x, ((Finsupp.equivFunOnFinite.symm fun k ↦ Real.toNNReal (w k)) x : ℝ) = ∑ x, w x :=
        Finset.sum_congr rfl fun x _ ↦ by
          change (Real.toNNReal (w x) : ℝ) = w x
          exact Real.coe_toNNReal (w x) (hw.1 x)
      _ = 1 := hw.2

/-- Coordinate evaluation of `(toStdSimplexNNReal hw).weights` in `ℝ`. -/
@[simp, grind =]
theorem coe_weights_toStdSimplexNNReal {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsSimplexWeights w) (k : κ) :
    ((toStdSimplexNNReal hw).weights k : ℝ) = w k := by
  change (Real.toNNReal (w k) : ℝ) = w k
  exact Real.coe_toNNReal (w k) (hw.1 k)

/-- Coordinate evaluation of `(toStdSimplexNNReal hw).weights` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem ennreal_weights_toStdSimplexNNReal {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsSimplexWeights w) (k : κ) :
    ((toStdSimplexNNReal hw).weights k : ℝ≥0∞) = ENNReal.ofReal (w k) := by
  change (Real.toNNReal (w k) : ℝ≥0∞) = ENNReal.ofReal (w k)
  rfl

/-- Extended-value local divergence sphere `{q ∈ M | D q p ≤ ENNReal.ofReal r}` centered at `p`
with radius `r` in a statistical manifold `M : Set α`. -/
@[nolint defsWithUnderscore]
def localSphere {α : Type*} (D : α → α → ℝ≥0∞) (M : Set α) (p : α) (r : ℝ) : Set α :=
  {q ∈ M | D q p ≤ ENNReal.ofReal r}

/-- Membership characterization for `localSphere`. -/
@[simp, grind =]
theorem mem_localSphere_iff {α : Type*} {D : α → α → ℝ≥0∞} {M : Set α} {p : α} {r : ℝ} {q : α} :
    q ∈ localSphere D M p r ↔ q ∈ M ∧ D q p ≤ ENNReal.ofReal r := by
  rfl

/-- Unapplied defining equation for `localSphere`. -/
theorem localSphere_def {α : Type*} (D : α → α → ℝ≥0∞) (M : Set α) (p : α) (r : ℝ) :
    localSphere D M p r = {q ∈ M | D q p ≤ ENNReal.ofReal r} := by
  rfl

/-- Real-valued local divergence sphere `{q ∈ M | d q p ≤ r}` centered at `p` with radius `r`. -/
@[nolint defsWithUnderscore]
def realLocalSphere {E : Type*} (d : E → E → ℝ) (M : Set E) (p : E) (r : ℝ) : Set E :=
  {q ∈ M | d q p ≤ r}

/-- Membership characterization for `realLocalSphere`. -/
@[simp, grind =]
theorem mem_realLocalSphere_iff {E : Type*} {d : E → E → ℝ} {M : Set E} {p : E} {r : ℝ} {q : E} :
    q ∈ realLocalSphere d M p r ↔ q ∈ M ∧ d q p ≤ r := by
  rfl

/-- Unapplied defining equation for `realLocalSphere`. -/
theorem realLocalSphere_def {E : Type*} (d : E → E → ℝ) (M : Set E) (p : E) (r : ℝ) :
    realLocalSphere d M p r = {q ∈ M | d q p ≤ r} := by
  rfl

/-- `pStar` solves the information-geometric projection problem of global model `p_g` onto the
local sphere `localSphere D M p_k r_k` if `pStar ∈ localSphere D M p_k r_k` and
`D pStar p_g ≤ D q p_g` for all `q ∈ localSphere D M p_k r_k`. -/
@[nolint defsWithUnderscore]
def IsProjectionSolution {α : Type*} (D : α → α → ℝ≥0∞) (M : Set α) (p_g p_k : α) (r_k : ℝ)
    (pStar : α) : Prop :=
  pStar ∈ localSphere D M p_k r_k ∧ ∀ q ∈ localSphere D M p_k r_k, D pStar p_g ≤ D q p_g

/-- Equivalence characterization for `IsProjectionSolution`. -/
@[simp, grind =]
theorem isProjectionSolution_iff {α : Type*} {D : α → α → ℝ≥0∞} {M : Set α} {p_g p_k : α}
    {r_k : ℝ} {pStar : α} :
    IsProjectionSolution D M p_g p_k r_k pStar ↔
      pStar ∈ localSphere D M p_k r_k ∧ ∀ q ∈ localSphere D M p_k r_k, D pStar p_g ≤ D q p_g := by
  rfl

/-- Unapplied defining equation for `IsProjectionSolution`. -/
theorem isProjectionSolution_def {α : Type*} (D : α → α → ℝ≥0∞) (M : Set α) (p_g p_k : α)
    (r_k : ℝ) (pStar : α) :
    IsProjectionSolution D M p_g p_k r_k pStar ↔
      pStar ∈ localSphere D M p_k r_k ∧ ∀ q ∈ localSphere D M p_k r_k, D pStar p_g ≤ D q p_g := by
  rfl

/-- Real-valued projection optimality of `pStar` for minimizing `q ↦ d q p_g` over
`realLocalSphere d M p_k r_k`. -/
@[nolint defsWithUnderscore]
def IsRealProjectionSolution {E : Type*} (d : E → E → ℝ) (M : Set E) (p_g p_k : E) (r_k : ℝ)
    (pStar : E) : Prop :=
  pStar ∈ realLocalSphere d M p_k r_k ∧
    IsMinOn (fun q ↦ d q p_g) (realLocalSphere d M p_k r_k) pStar

/-- Equivalence characterization for `IsRealProjectionSolution`. -/
@[simp, grind =]
theorem isRealProjectionSolution_iff {E : Type*} {d : E → E → ℝ} {M : Set E} {p_g p_k : E}
    {r_k : ℝ} {pStar : E} :
    IsRealProjectionSolution d M p_g p_k r_k pStar ↔
      pStar ∈ realLocalSphere d M p_k r_k ∧
        IsMinOn (fun q ↦ d q p_g) (realLocalSphere d M p_k r_k) pStar := by
  rfl

/-- Unapplied defining equation for `IsRealProjectionSolution`. -/
theorem isRealProjectionSolution_def {E : Type*} (d : E → E → ℝ) (M : Set E) (p_g p_k : E)
    (r_k : ℝ) (pStar : E) :
    IsRealProjectionSolution d M p_g p_k r_k pStar ↔
      pStar ∈ realLocalSphere d M p_k r_k ∧
        IsMinOn (fun q ↦ d q p_g) (realLocalSphere d M p_k r_k) pStar := by
  rfl

/-- Weighted `D`-barycenter objective `∑ k, ENNReal.ofReal (w k) * D q (p k)` for client models
`p : κ → α` and weights `w : κ → ℝ`. -/
@[nolint defsWithUnderscore]
def barycenterObj {α κ : Type*} [Fintype κ] (D : α → α → ℝ≥0∞) (p : κ → α) (w : κ → ℝ)
    (q : α) : ℝ≥0∞ :=
  ∑ k, ENNReal.ofReal (w k) * D q (p k)

/-- Pointwise evaluation of `barycenterObj`. -/
@[simp, grind =]
theorem barycenterObj_apply {α κ : Type*} [Fintype κ] (D : α → α → ℝ≥0∞) (p : κ → α) (w : κ → ℝ)
    (q : α) :
    barycenterObj D p w q = ∑ k, ENNReal.ofReal (w k) * D q (p k) := by
  rfl

/-- Unapplied defining equation for `barycenterObj`. -/
theorem barycenterObj_def {α κ : Type*} [Fintype κ] (D : α → α → ℝ≥0∞) (p : κ → α) (w : κ → ℝ) :
    barycenterObj D p w = fun q ↦ ∑ k, ENNReal.ofReal (w k) * D q (p k) := by
  rfl

/-- `qStar` is a weighted `D`-barycenter of `p : κ → α` with weights `w : κ → ℝ` on `M` if
`qStar ∈ M` and `barycenterObj D p w qStar ≤ barycenterObj D p w q` for all `q ∈ M`. -/
@[nolint defsWithUnderscore]
def IsDBarycenter {α κ : Type*} [Fintype κ] (D : α → α → ℝ≥0∞) (M : Set α) (p : κ → α)
    (w : κ → ℝ) (qStar : α) : Prop :=
  qStar ∈ M ∧ ∀ q ∈ M, barycenterObj D p w qStar ≤ barycenterObj D p w q

/-- Equivalence characterization for `IsDBarycenter`. -/
@[simp, grind =]
theorem isDBarycenter_iff {α κ : Type*} [Fintype κ] {D : α → α → ℝ≥0∞} {M : Set α} {p : κ → α}
    {w : κ → ℝ} {qStar : α} :
    IsDBarycenter D M p w qStar ↔
      qStar ∈ M ∧ ∀ q ∈ M, barycenterObj D p w qStar ≤ barycenterObj D p w q := by
  rfl

/-- Unapplied defining equation for `IsDBarycenter`. -/
theorem isDBarycenter_def {α κ : Type*} [Fintype κ] (D : α → α → ℝ≥0∞) (M : Set α) (p : κ → α)
    (w : κ → ℝ) (qStar : α) :
    IsDBarycenter D M p w qStar ↔
      qStar ∈ M ∧ ∀ q ∈ M, barycenterObj D p w qStar ≤ barycenterObj D p w q := by
  rfl

/-- Global barycentric personalization weight `w_g(λ) = 1 / (λ + 1)` associated with a Lagrange
multiplier `λ`. -/
@[nolint defsWithUnderscore]
def globalWeight (lam : ℝ) : ℝ :=
  (lam + 1)⁻¹

/-- Defining formula for `globalWeight`. -/
@[simp, grind =]
theorem globalWeight_apply (lam : ℝ) :
    globalWeight lam = (lam + 1)⁻¹ := by
  rfl

/-- Local barycentric personalization weight `w_k(λ) = λ / (λ + 1)` associated with a Lagrange
multiplier `λ`. -/
@[nolint defsWithUnderscore]
def localWeight (lam : ℝ) : ℝ :=
  lam / (lam + 1)

/-- Defining formula for `localWeight`. -/
@[simp, grind =]
theorem localWeight_apply (lam : ℝ) :
    localWeight lam = lam / (lam + 1) := by
  rfl

/-- For `0 ≤ lam`, `globalWeight lam` is strictly positive. -/
theorem globalWeight_pos {lam : ℝ} (hlam : 0 ≤ lam) : 0 < globalWeight lam :=
  inv_pos.mpr (by linarith)

/-- For `0 ≤ lam`, `globalWeight lam` is nonnegative. -/
theorem globalWeight_nonneg {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ globalWeight lam :=
  (globalWeight_pos hlam).le

/-- For `0 ≤ lam`, `localWeight lam` is nonnegative. -/
theorem localWeight_nonneg {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ localWeight lam :=
  div_nonneg hlam (by linarith)

/-- For `0 < lam`, `localWeight lam` is strictly positive. -/
theorem localWeight_pos {lam : ℝ} (hlam : 0 < lam) : 0 < localWeight lam :=
  div_pos hlam (by linarith)

/-- Normalization `globalWeight lam + localWeight lam = 1` whenever `lam + 1 ≠ 0`. -/
theorem globalWeight_add_localWeight {lam : ℝ} (hlam : lam + 1 ≠ 0) :
    globalWeight lam + localWeight lam = 1 := by
  simp only [globalWeight_apply, localWeight_apply]
  field_simp
  ring

/-- For `0 ≤ lam`, the two-point weight vector `![globalWeight lam, localWeight lam]` satisfies
`IsSimplexWeights`. -/
theorem isSimplexWeights_twoPointWeights {lam : ℝ} (hlam : 0 ≤ lam) :
    IsSimplexWeights ![globalWeight lam, localWeight lam] := by
  rw [isSimplexWeights_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact globalWeight_nonneg hlam
    · exact localWeight_nonneg hlam
  · rw [Fin.sum_univ_two]
    exact globalWeight_add_localWeight (by linarith)

/-- Two-point weighted `D`-barycenter optimality between global model `p_g` and local model `p_k`
with weights `(w_g, w_k)`. -/
@[nolint defsWithUnderscore]
def IsTwoPointBarycenter {α : Type*} (D : α → α → ℝ≥0∞) (M : Set α) (p_g p_k : α) (w_g w_k : ℝ)
    (qStar : α) : Prop :=
  IsDBarycenter D M ![p_g, p_k] ![w_g, w_k] qStar

/-- Explicit two-term inequality characterization of `IsTwoPointBarycenter`. -/
theorem isTwoPointBarycenter_iff {α : Type*} {D : α → α → ℝ≥0∞} {M : Set α} {p_g p_k : α}
    {w_g w_k : ℝ} {qStar : α} :
    IsTwoPointBarycenter D M p_g p_k w_g w_k qStar ↔
      qStar ∈ M ∧ ∀ q ∈ M,
        ENNReal.ofReal w_g * D qStar p_g + ENNReal.ofReal w_k * D qStar p_k ≤
          ENNReal.ofReal w_g * D q p_g + ENNReal.ofReal w_k * D q p_k := by
  simp [IsTwoPointBarycenter, IsDBarycenter, barycenterObj, Fin.sum_univ_two]

/-- Defining equation linking `IsTwoPointBarycenter` and `IsDBarycenter` on `Fin 2`. -/
theorem isTwoPointBarycenter_def {α : Type*} (D : α → α → ℝ≥0∞) (M : Set α) (p_g p_k : α)
    (w_g w_k : ℝ) (qStar : α) :
    IsTwoPointBarycenter D M p_g p_k w_g w_k qStar ↔
      IsDBarycenter D M ![p_g, p_k] ![w_g, w_k] qStar := by
  rfl

/-- Real-valued two-point weighted `d`-barycenter optimality on `M : Set E`. -/
@[nolint defsWithUnderscore]
def IsRealTwoPointBarycenter {E : Type*} (d : E → E → ℝ) (M : Set E) (p_g p_k : E) (w_g w_k : ℝ)
    (qStar : E) : Prop :=
  qStar ∈ M ∧ IsMinOn (fun q ↦ w_g * d q p_g + w_k * d q p_k) M qStar

/-- Equivalence characterization for `IsRealTwoPointBarycenter`. -/
@[simp, grind =]
theorem isRealTwoPointBarycenter_iff {E : Type*} {d : E → E → ℝ} {M : Set E} {p_g p_k : E}
    {w_g w_k : ℝ} {qStar : E} :
    IsRealTwoPointBarycenter d M p_g p_k w_g w_k qStar ↔
      qStar ∈ M ∧ IsMinOn (fun q ↦ w_g * d q p_g + w_k * d q p_k) M qStar := by
  rfl

/-- Unapplied defining equation for `IsRealTwoPointBarycenter`. -/
theorem isRealTwoPointBarycenter_def {E : Type*} (d : E → E → ℝ) (M : Set E) (p_g p_k : E)
    (w_g w_k : ℝ) (qStar : E) :
    IsRealTwoPointBarycenter d M p_g p_k w_g w_k qStar ↔
      qStar ∈ M ∧ IsMinOn (fun q ↦ w_g * d q p_g + w_k * d q p_k) M qStar := by
  rfl

/-- First-argument convexity of an extended-nonnegative divergence `D : α → α → ℝ≥0∞` on an
`ℝ≥0`-convex subset `M : Set α` (such as `{μ : Measure X | IsProbabilityMeasure μ}`). -/
@[nolint defsWithUnderscore]
def IsFirstArgConvex {α : Type*} [AddCommMonoid α] [Module ℝ≥0 α] (D : α → α → ℝ≥0∞)
    (M : Set α) : Prop :=
  Convex ℝ≥0 M ∧ ∀ p ∈ M, ∀ q₁ ∈ M, ∀ q₂ ∈ M, ∀ a b : ℝ≥0, a + b = 1 →
    D (a • q₁ + b • q₂) p ≤ (a : ℝ≥0∞) * D q₁ p + (b : ℝ≥0∞) * D q₂ p

/-- Equivalence characterization for `IsFirstArgConvex`. -/
@[simp, grind =]
theorem isFirstArgConvex_iff {α : Type*} [AddCommMonoid α] [Module ℝ≥0 α] {D : α → α → ℝ≥0∞}
    {M : Set α} :
    IsFirstArgConvex D M ↔
      Convex ℝ≥0 M ∧ ∀ p ∈ M, ∀ q₁ ∈ M, ∀ q₂ ∈ M, ∀ a b : ℝ≥0, a + b = 1 →
        D (a • q₁ + b • q₂) p ≤ (a : ℝ≥0∞) * D q₁ p + (b : ℝ≥0∞) * D q₂ p := by
  rfl

/-- Unapplied defining equation for `IsFirstArgConvex`. -/
theorem isFirstArgConvex_def {α : Type*} [AddCommMonoid α] [Module ℝ≥0 α] (D : α → α → ℝ≥0∞)
    (M : Set α) :
    IsFirstArgConvex D M ↔
      Convex ℝ≥0 M ∧ ∀ p ∈ M, ∀ q₁ ∈ M, ∀ q₂ ∈ M, ∀ a b : ℝ≥0, a + b = 1 →
        D (a • q₁ + b • q₂) p ≤ (a : ℝ≥0∞) * D q₁ p + (b : ℝ≥0∞) * D q₂ p := by
  rfl

end InformationGeometry

end Papers.arxiv_2509_10132

end
