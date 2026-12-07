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

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2509_10132.KLPersonalization

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Forward/Reverse KL Barycentric Merging, Log-Opinion Pool, and Gaussian Moment Projection

This module formalizes the general measure-theoretic forward-KL (`fklDiv`) mixture-of-experts
barycenter, Markov-kernel predictive marginalization, general reverse-KL log-opinion pool (Product
of Experts) and exponential-family natural-parameter averaging, non-Gaussianity of the exact
forward-KL Gaussian mixture barycenter, moment-matching Gaussian information projection, and loss
of coordinatewise parameter independence from Appendices E.1 and F of Jamoussi, Serra, Stavrou,
and Kountouris (`arXiv:2509.10132v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_10132.fklDiv`, `Papers.arxiv_2509_10132.isProbabilityMeasure_fklMixture`,
  `Papers.arxiv_2509_10132.barycenterObj_fklDiv_mixture_ne_top`,
  `Papers.arxiv_2509_10132.barycenterObj_fklDiv_eq_add_klDiv`,
  `Papers.arxiv_2509_10132.isDBarycenter_fklDiv_prob_iff`,
  `Papers.arxiv_2509_10132.comp_fklMixture`
* `Papers.arxiv_2509_10132.logOpinionDensity`, `Papers.arxiv_2509_10132.logOpinionPool`,
  `Papers.arxiv_2509_10132.isProbabilityMeasure_logOpinionPool`,
  `Papers.arxiv_2509_10132.lintegral_logOpinionDensity_le_one`,
  `Papers.arxiv_2509_10132.lintegral_logOpinionDensity_ne_zero`,
  `Papers.arxiv_2509_10132.isProbabilityMeasure_logOpinionPool_of_prob`,
  `Papers.arxiv_2509_10132.barycenterObj_klDiv_eq_add_logOpinionPool`,
  `Papers.arxiv_2509_10132.isDBarycenter_logOpinionPool_prob_iff`,
  `Papers.arxiv_2509_10132.expFamilyDensity`,
  `Papers.arxiv_2509_10132.logOpinionPool_expFamily`,
  `Papers.arxiv_2509_10132.isDBarycenter_expFamily_prob_iff`
* `Papers.arxiv_2509_10132.fklGaussianMixture_ne_multivariateGaussian`,
  `Papers.arxiv_2509_10132.fklApproxMean`, `Papers.arxiv_2509_10132.fklApproxCov`,
  `Papers.arxiv_2509_10132.posDef_fklApproxCov`,
  `Papers.arxiv_2509_10132.integral_id_fklGaussianMixture`,
  `Papers.arxiv_2509_10132.covMatrix_fklGaussianMixture`,
  `Papers.arxiv_2509_10132.isGaussianIProjection_fklApprox_iff`,
  `Papers.arxiv_2509_10132.isDBarycenter_fklDiv_nondegGaussian_iff`
* `Papers.arxiv_2509_10132.fklApproxCov_meanFieldCov_apply_of_ne`,
  `Papers.arxiv_2509_10132.fklApproxCov_meanFieldCov_ne_zero`,
  `Papers.arxiv_2509_10132.fklApproxGaussian_notMem_meanFieldFamily`,
  `Papers.arxiv_2509_10132.not_indepFun_fklApproxGaussian`,
  `Papers.arxiv_2509_10132.exists_bivariate_rkl_and_fkl_witness`,
  `Papers.arxiv_2509_10132.exists_expFamily_logOpinionPool_witness`

## Source correspondence

* `main.tex:692-696`:
  `fklDiv`, `isProbabilityMeasure_fklMixture`, `barycenterObj_fklDiv_mixture_ne_top`,
  `barycenterObj_fklDiv_eq_add_klDiv`, `isDBarycenter_fklDiv_prob_iff`, `comp_fklMixture`,
  `logOpinionDensity`, `logOpinionPool`, `isProbabilityMeasure_logOpinionPool`,
  `lintegral_logOpinionDensity_le_one`, `lintegral_logOpinionDensity_ne_zero`,
  `isProbabilityMeasure_logOpinionPool_of_prob`, `barycenterObj_klDiv_eq_add_logOpinionPool`,
  `isDBarycenter_logOpinionPool_prob_iff`, `expFamilyDensity`, `logOpinionPool_expFamily`,
  `isDBarycenter_expFamily_prob_iff`
* `main.tex:732-746`:
  `fklGaussianMixture_ne_multivariateGaussian`, `fklApproxMean`, `fklApproxCov`,
  `posDef_fklApproxCov`, `integral_id_fklGaussianMixture`, `covMatrix_fklGaussianMixture`,
  `isGaussianIProjection_fklApprox_iff`, `isDBarycenter_fklDiv_nondegGaussian_iff`,
  `fklApproxCov_meanFieldCov_apply_of_ne`, `fklApproxGaussian_notMem_meanFieldFamily`,
  `not_indepFun_fklApproxGaussian`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_10132

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter

open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Forward KL barycenter (mixture of experts) -/

section ForwardKLMixture

variable {X Y κ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype κ]

/-- Reversed-argument Kullback–Leibler divergence `fklDiv q p = klDiv p q`. -/
@[nolint defsWithUnderscore]
def fklDiv (q p : Measure X) : ℝ≥0∞ :=
  klDiv p q

/-- Pointwise evaluation of `fklDiv`. -/
@[simp, grind =]
theorem fklDiv_apply (q p : Measure X) : fklDiv q p = klDiv p q := by rfl

/-- Unapplied defining equation for `fklDiv`. -/
theorem fklDiv_def : (fklDiv : Measure X → Measure X → ℝ≥0∞) = fun q p ↦ klDiv p q := by rfl

private lemma fklMixture_eq_finiteMixtureMeasure {w : κ → ℝ} (hw : IsSimplexWeights w)
    (p : κ → Measure X) :
    (∑ k, ENNReal.ofReal (w k) • p k) =
      TauCeti.Probability.finiteMixtureMeasure (toStdSimplexNNReal hw) p := by
  rw [TauCeti.Probability.finiteMixtureMeasure_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ennreal_weights_toStdSimplexNNReal]

/-- For normalized weights `w` and probability measures `p k`, the mixture
`∑ k, ENNReal.ofReal (w k) • p k` is a probability measure. -/
theorem isProbabilityMeasure_fklMixture {w : κ → ℝ} (hw : IsSimplexWeights w)
    (p : κ → Measure X) [∀ k, IsProbabilityMeasure (p k)] :
    IsProbabilityMeasure (∑ k, ENNReal.ofReal (w k) • p k) := by
  rw [fklMixture_eq_finiteMixtureMeasure hw p]; infer_instance

private lemma klDiv_fklMixture_ne_top_of_pos {w : κ → ℝ} (hw : IsSimplexWeights w)
    (p : κ → Measure X) [∀ k, IsProbabilityMeasure (p k)] {k : κ} (hwk : 0 < w k) :
    klDiv (p k) (∑ j, ENNReal.ofReal (w j) • p j) ≠ ⊤ := by
  let _ := isProbabilityMeasure_fklMixture hw p
  set c : ℝ≥0 := (toStdSimplexNNReal hw).weights k
  have hc : 0 < c := NNReal.coe_pos.mp (by rwa [coe_weights_toStdSimplexNNReal])
  have hle : (c : ℝ≥0∞) • p k ≤ ∑ j, ENNReal.ofReal (w j) • p j := fun s ↦ by
    rw [smul_apply, smul_eq_mul, ennreal_weights_toStdSimplexNNReal, _root_.sum_apply]
    simpa only [smul_apply, smul_eq_mul] using
      Finset.single_le_sum (f := fun j ↦ ENNReal.ofReal (w j) * p j s)
        (fun _ _ ↦ zero_le) (Finset.mem_univ k)
  exact klDiv_ne_top_of_smul_le_right hc hle (by simp [klDiv_self])

/-- Finiteness of the forward-KL barycenter objective at the mixture of experts. -/
theorem barycenterObj_fklDiv_mixture_ne_top {w : κ → ℝ} (hw : IsSimplexWeights w)
    (p : κ → Measure X) [∀ k, IsProbabilityMeasure (p k)] :
    barycenterObj fklDiv p w (∑ k, ENNReal.ofReal (w k) • p k) ≠ ⊤ := by
  rw [barycenterObj_apply]
  refine (ENNReal.sum_lt_top.mpr fun k _ ↦ ?_).ne
  by_cases hwk : 0 < w k
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (klDiv_fklMixture_ne_top_of_pos hw p hwk).lt_top
  · simp [le_antisymm (not_lt.mp hwk) ((isSimplexWeights_iff.mp hw).1 k)]

/-- Forward-KL mixture-of-experts Pythagorean identity on arbitrary measurable spaces. -/
theorem barycenterObj_fklDiv_eq_add_klDiv {w : κ → ℝ} (hw : IsSimplexWeights w)
    (p : κ → Measure X) [∀ k, IsProbabilityMeasure (p k)] (q : Measure X)
    [IsProbabilityMeasure q] :
    barycenterObj fklDiv p w q =
      barycenterObj fklDiv p w (∑ k, ENNReal.ofReal (w k) • p k) +
        klDiv (∑ k, ENNReal.ofReal (w k) • p k) q := by
  obtain ⟨hw0, _⟩ := isSimplexWeights_iff.mp hw
  set mix := ∑ k, ENNReal.ofReal (w k) • p k
  let _ : IsProbabilityMeasure mix := isProbabilityMeasure_fklMixture hw p
  by_cases hfin : klDiv mix q = ⊤
  · rw [hfin, add_top, barycenterObj_apply]
    set wn : κ → ℝ≥0 := fun k ↦ (toStdSimplexNNReal hw).weights k
    have hwn_sum : ∑ k ∈ Finset.univ, wn k = 1 := (toStdSimplexNNReal hw).total_of_fintype
    have hmix_eq : mix = ∑ k ∈ Finset.univ, wn k • p k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [ENNReal.smul_def (wn k), ennreal_weights_toStdSimplexNNReal]
    have hq_eq : q = ∑ k ∈ Finset.univ, wn k • q := by
      rw [← Finset.sum_smul, hwn_sum, one_smul]
    have hj := klDiv_finset_sum_le (μ := p) (ν := fun _ ↦ q) hwn_sum
    rw [← hmix_eq, ← hq_eq, hfin] at hj
    exact top_unique (hj.trans_eq (Finset.sum_congr rfl fun k _ ↦ by
      rw [ennreal_weights_toStdSimplexNNReal, fklDiv_apply]))
  · obtain ⟨hmix_q, hint_mix_q⟩ := klDiv_ne_top_iff.mp hfin
    have hint_fmm : Integrable (llr mix q)
        (TauCeti.Probability.finiteMixtureMeasure (toStdSimplexNNReal hw) p) := by
      rwa [← fklMixture_eq_finiteMixtureMeasure hw p]
    have hterm : ∀ k, ENNReal.ofReal (w k) * klDiv (p k) q =
        ENNReal.ofReal (w k * (klDiv (p k) q).toReal) ∧
        w k * (klDiv (p k) q).toReal =
          w k * (klDiv (p k) mix).toReal + w k * ∫ x, llr mix q x ∂p k := fun k ↦ by
      by_cases hwk : 0 < w k
      · have hfin_km : klDiv (p k) mix ≠ ⊤ := klDiv_fklMixture_ne_top_of_pos hw p hwk
        obtain ⟨hac_km, hint_km⟩ := klDiv_ne_top_iff.mp hfin_km
        have hac_kq := hac_km.trans hmix_q
        have hint_mq_k := TauCeti.Probability.integrable_finiteMixtureMeasure_iff.mp hint_fmm k
          (NNReal.coe_pos.mp (by rwa [coe_weights_toStdSimplexNNReal]))
        have hint_kq := (integrable_congr (TauCeti.llr_add_llr hac_km hac_kq)).mp
          (hint_km.add hint_mq_k)
        refine ⟨by rw [ENNReal.ofReal_mul (hw0 k), ENNReal.ofReal_toReal
          (klDiv_ne_top hac_kq hint_kq)], ?_⟩
        rw [toReal_klDiv_of_measure_eq hac_kq (by simp),
          toReal_klDiv_of_measure_eq hac_km (by rw [measure_univ, measure_univ]),
          ← integral_congr_ae (TauCeti.llr_add_llr hac_km hac_kq),
          Pi.add_def, integral_add hint_km hint_mq_k, mul_add]
      · have hwz := le_antisymm (not_lt.mp hwk) (hw0 k); simp [hwz]
    have hsum_mq : ∑ k, w k * ∫ x, llr mix q x ∂p k = (klDiv mix q).toReal := by
      have hint_eq : ∫ x, llr mix q x ∂mix =
          ∫ x, llr mix q x ∂TauCeti.Probability.finiteMixtureMeasure (toStdSimplexNNReal hw) p := by
        rw [← fklMixture_eq_finiteMixtureMeasure hw p]
      rw [toReal_klDiv_of_measure_eq hmix_q (by simp), hint_eq,
        TauCeti.Probability.integral_finiteMixtureMeasure hint_fmm]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_eq_mul, coe_weights_toStdSimplexNNReal]
    have hlhs : barycenterObj fklDiv p w q =
        ENNReal.ofReal (∑ k, w k * (klDiv (p k) q).toReal) := by
      rw [barycenterObj_apply,
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hw0 k) ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun k _ ↦ (hterm k).1
    have hmix_obj : barycenterObj fklDiv p w mix =
        ENNReal.ofReal (∑ k, w k * (klDiv (p k) mix).toReal) := by
      rw [barycenterObj_apply,
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hw0 k) ENNReal.toReal_nonneg]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hwk : 0 < w k
      · rw [fklDiv_apply, ENNReal.ofReal_mul (hw0 k),
          ENNReal.ofReal_toReal (klDiv_fklMixture_ne_top_of_pos hw p hwk)]
      · simp [le_antisymm (not_lt.mp hwk) (hw0 k)]
    rw [hlhs, hmix_obj, Finset.sum_congr rfl fun k _ ↦ (hterm k).2, Finset.sum_add_distrib,
      hsum_mq, ENNReal.ofReal_add
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw0 k) ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfin]

/-- Global optimality and uniqueness of the mixture of experts `∑ k, ENNReal.ofReal (w k) • p k`
as the `fklDiv`-barycenter on `{q : Measure X | IsProbabilityMeasure q}`. -/
theorem isDBarycenter_fklDiv_prob_iff {w : κ → ℝ} (hw : IsSimplexWeights w)
    (p : κ → Measure X) [∀ k, IsProbabilityMeasure (p k)] {q : Measure X} :
    IsDBarycenter fklDiv {q' : Measure X | IsProbabilityMeasure q'} p w q ↔
      q = ∑ k, ENNReal.ofReal (w k) • p k := by
  set mix := ∑ k, ENNReal.ofReal (w k) • p k
  let _ : IsProbabilityMeasure mix := isProbabilityMeasure_fklMixture hw p
  have hfin := barycenterObj_fklDiv_mixture_ne_top hw p
  refine ⟨fun h ↦ ?_, fun hq ↦ ?_⟩
  · rw [isDBarycenter_iff] at h
    let _ : IsProbabilityMeasure q := h.1
    have hle := h.2 mix ‹_›
    rw [barycenterObj_fklDiv_eq_add_klDiv hw p q] at hle
    nth_rw 2 [← add_zero (barycenterObj fklDiv p w mix)] at hle
    exact (klDiv_eq_zero_iff.mp (nonpos_iff_eq_zero.mp
      ((ENNReal.add_le_add_iff_left hfin).mp hle))).symm
  · subst hq; rw [isDBarycenter_iff]
    refine ⟨‹_›, fun q' hq' ↦ ?_⟩
    let _ : IsProbabilityMeasure q' := hq'
    rw [barycenterObj_fklDiv_eq_add_klDiv hw p q']
    exact le_self_add

/-- Predictive marginalization of the forward-KL mixture of experts under any kernel `pred`. -/
theorem comp_fklMixture (pred : ProbabilityTheory.Kernel X Y) (w : κ → ℝ) (p : κ → Measure X) :
    pred ∘ₘ (∑ k, ENNReal.ofReal (w k) • p k) =
      ∑ k, ENNReal.ofReal (w k) • (pred ∘ₘ p k) := by
  classical
  have hind : ∀ s : Finset κ,
      pred ∘ₘ (∑ k ∈ s, ENNReal.ofReal (w k) • p k) =
        ∑ k ∈ s, ENNReal.ofReal (w k) • (pred ∘ₘ p k) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [show (0 : Measure X) = (0 : ℝ≥0∞) • (0 : Measure X) from (zero_smul _ _).symm,
        Measure.comp_smul, zero_smul]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Measure.comp_add, Measure.comp_smul, ih, Finset.sum_insert ha]
  exact hind Finset.univ

end ForwardKLMixture

/-! ### 2. General reverse-KL log-opinion pool and exponential families -/

section LogOpinionPool

/-- Weighted unnormalized geometric density `∏ k, f k θ ^ w k` of positive densities `f k` under
simplex weights `w`. -/
@[nolint defsWithUnderscore]
def logOpinionDensity {Θ κ : Type*} [Fintype κ] (w : κ → ℝ) (f : κ → Θ → ℝ) (θ : Θ) : ℝ :=
  ∏ k, (f k θ) ^ (w k)

/-- Pointwise evaluation of `logOpinionDensity`. -/
@[simp, grind =]
theorem logOpinionDensity_apply {Θ κ : Type*} [Fintype κ] (w : κ → ℝ) (f : κ → Θ → ℝ)
    (θ : Θ) : logOpinionDensity w f θ = ∏ k, (f k θ) ^ (w k) := by
  rfl

/-- Unapplied defining equation for `logOpinionDensity`. -/
theorem logOpinionDensity_def {Θ κ : Type*} [Fintype κ] (w : κ → ℝ) (f : κ → Θ → ℝ) :
    logOpinionDensity w f = fun θ ↦ ∏ k, (f k θ) ^ (w k) := by
  rfl

/-- Normalized log-opinion pool (Product of Experts) measure proportional to `∏ k, (f k θ) ^ w k`
with respect to a reference measure `ν`. -/
@[nolint defsWithUnderscore]
def logOpinionPool {Θ κ : Type*} [MeasurableSpace Θ] [Fintype κ] (ν : Measure Θ) (w : κ → ℝ)
    (f : κ → Θ → ℝ) : Measure Θ :=
  (∫⁻ θ, ENNReal.ofReal (logOpinionDensity w f θ) ∂ν)⁻¹ •
    ν.withDensity fun θ ↦ ENNReal.ofReal (logOpinionDensity w f θ)

/-- Defining equation for `logOpinionPool`. -/
theorem logOpinionPool_def {Θ κ : Type*} [MeasurableSpace Θ] [Fintype κ] (ν : Measure Θ)
    (w : κ → ℝ) (f : κ → Θ → ℝ) :
    logOpinionPool ν w f =
      (∫⁻ θ, ENNReal.ofReal (logOpinionDensity w f θ) ∂ν)⁻¹ •
        ν.withDensity fun θ ↦ ENNReal.ofReal (logOpinionDensity w f θ) := by
  rfl

private lemma logOpinionPool_eq_withDensity {Θ κ : Type*} [MeasurableSpace Θ] [Fintype κ]
    {ν : Measure Θ} {w : κ → ℝ} {f : κ → Θ → ℝ} (hfpos : ∀ k θ, 0 < f k θ)
    (hZtop : ∫⁻ θ, ENNReal.ofReal (logOpinionDensity w f θ) ∂ν ≠ ⊤)
    (hZ0 : ∫⁻ θ, ENNReal.ofReal (logOpinionDensity w f θ) ∂ν ≠ 0) :
    let Z := (∫⁻ θ, ENNReal.ofReal (logOpinionDensity w f θ) ∂ν).toReal
    logOpinionPool ν w f = ν.withDensity fun θ ↦
      ENNReal.ofReal (Real.exp ((∑ k, w k * Real.log (f k θ)) - Real.log Z)) := by
  intro Z
  have hZpos : 0 < Z := ENNReal.toReal_pos hZ0 hZtop
  refine Measure.ext fun s hs ↦ ?_
  rw [logOpinionPool_def, smul_apply, withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hZ0)]
  refine lintegral_congr fun θ ↦ ?_
  have hlog : Real.exp (∑ k, w k * Real.log (f k θ)) = logOpinionDensity w f θ := by
    rw [Real.exp_sum, logOpinionDensity_apply]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [mul_comm, Real.rpow_def_of_pos (hfpos k θ)]
  rw [Real.exp_sub, hlog, Real.exp_log hZpos, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le), ENNReal.ofReal_inv_of_pos hZpos,
    ENNReal.ofReal_toReal hZtop]

/-- When the normalizing integral of `logOpinionDensity` is nonzero and finite, `logOpinionPool`
is a probability measure. -/
theorem isProbabilityMeasure_logOpinionPool {Θ κ : Type*} [MeasurableSpace Θ] [Fintype κ]
    {ν : Measure Θ} {w : κ → ℝ} {f : κ → Θ → ℝ}
    (hZ0 : ∫⁻ θ, ENNReal.ofReal (logOpinionDensity w f θ) ∂ν ≠ 0)
    (hZtop : ∫⁻ θ, ENNReal.ofReal (logOpinionDensity w f θ) ∂ν ≠ ⊤) :
    IsProbabilityMeasure (logOpinionPool ν w f) := by
  refine ⟨?_⟩
  rw [logOpinionPool_def, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul, ENNReal.inv_mul_cancel hZ0 hZtop]

/-- For simplex weights `w` and positive probability densities `f k` with respect to `ν`, the
unnormalized geometric density `logOpinionDensity w f` has `ν`-integral at most `1` by weighted
AM–GM. -/
theorem lintegral_logOpinionDensity_le_one {Θ κ : Type*} [MeasurableSpace Θ] [Fintype κ]
    {ν : Measure Θ} {w : κ → ℝ} (hw : IsSimplexWeights w)
    {f : κ → Θ → ℝ} (hfm : ∀ k, Measurable (f k)) (hfpos : ∀ k θ, 0 < f k θ)
    (hp_prob : ∀ k, IsProbabilityMeasure (ν.withDensity fun θ ↦ ENNReal.ofReal (f k θ))) :
    ∫⁻ θ, ENNReal.ofReal (logOpinionDensity w f θ) ∂ν ≤ 1 := by
  obtain ⟨hw0, hw1⟩ := isSimplexWeights_iff.mp hw
  have hle : ∀ θ, ENNReal.ofReal (logOpinionDensity w f θ) ≤
      ∑ k, ENNReal.ofReal (w k) * ENNReal.ofReal (f k θ) := fun θ ↦ by
    have hamgm : logOpinionDensity w f θ ≤ ∑ k, w k * f k θ :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun k ↦ f k θ)
        (fun k _ ↦ hw0 k) hw1 (fun k _ ↦ (hfpos k θ).le)
    calc ENNReal.ofReal (logOpinionDensity w f θ)
        ≤ ENNReal.ofReal (∑ k, w k * f k θ) := ENNReal.ofReal_le_ofReal hamgm
      _ = ∑ k, ENNReal.ofReal (w k * f k θ) :=
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hw0 k) (hfpos k θ).le
      _ = ∑ k, ENNReal.ofReal (w k) * ENNReal.ofReal (f k θ) :=
          Finset.sum_congr rfl fun k _ ↦ ENNReal.ofReal_mul (hw0 k)
  calc ∫⁻ θ, ENNReal.ofReal (logOpinionDensity w f θ) ∂ν
      ≤ ∫⁻ θ, ∑ k, ENNReal.ofReal (w k) * ENNReal.ofReal (f k θ) ∂ν := lintegral_mono hle
    _ = ∑ k, ∫⁻ θ, ENNReal.ofReal (w k) * ENNReal.ofReal (f k θ) ∂ν :=
        lintegral_finsetSum Finset.univ fun k _ ↦
          measurable_const.mul (ENNReal.measurable_ofReal.comp (hfm k))
    _ = ∑ k, ENNReal.ofReal (w k) * ∫⁻ θ, ENNReal.ofReal (f k θ) ∂ν :=
        Finset.sum_congr rfl fun k _ ↦
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hfm k))
    _ = ∑ k, ENNReal.ofReal (w k) * 1 := by
        refine Finset.sum_congr rfl fun k _ ↦ congrArg (ENNReal.ofReal (w k) * ·) ?_
        have h1 := (hp_prob k).measure_univ
        rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    _ = 1 := by
        simp only [mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw0 k, hw1, ENNReal.ofReal_one]

/-- For simplex weights `w` and positive probability densities `f k` with respect to `ν`, the
unnormalized geometric density `logOpinionDensity w f` has nonzero `ν`-integral. -/
theorem lintegral_logOpinionDensity_ne_zero {Θ κ : Type*} [MeasurableSpace Θ] [Fintype κ]
    {ν : Measure Θ} {w : κ → ℝ} (hw : IsSimplexWeights w)
    {f : κ → Θ → ℝ} (hfm : ∀ k, Measurable (f k)) (hfpos : ∀ k θ, 0 < f k θ)
    (hp_prob : ∀ k, IsProbabilityMeasure (ν.withDensity fun θ ↦ ENNReal.ofReal (f k θ))) :
    ∫⁻ θ, ENNReal.ofReal (logOpinionDensity w f θ) ∂ν ≠ 0 := by
  intro hzero
  have hmeas : Measurable fun θ ↦ ENNReal.ofReal (logOpinionDensity w f θ) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod Finset.univ fun k _ ↦ (hfm k).pow_const (w k))
  have hae0 : ∀ᵐ θ ∂ν, ENNReal.ofReal (logOpinionDensity w f θ) = 0 :=
    (lintegral_eq_zero_iff hmeas).mp hzero
  have hae_false : ∀ᵐ θ ∂ν, False := by
    filter_upwards [hae0] with θ hθ
    have hpos : 0 < ENNReal.ofReal (logOpinionDensity w f θ) :=
      ENNReal.ofReal_pos.mpr (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hfpos k θ) (w k))
    exact hpos.ne' hθ
  simp only [ae_iff, not_false_eq_true, Set.ofPred_true] at hae_false
  have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp hae_false
  obtain ⟨k₀, _⟩ := hw.exists_pos
  have h1 := (hp_prob k₀).measure_univ
  simp [hν0] at h1

/-- For simplex weights `w` and positive probability densities `f k` with respect to `ν`,
`logOpinionPool ν w f` is automatically a probability measure. -/
theorem isProbabilityMeasure_logOpinionPool_of_prob {Θ κ : Type*} [MeasurableSpace Θ]
    [Fintype κ] {ν : Measure Θ} {w : κ → ℝ} (hw : IsSimplexWeights w)
    {f : κ → Θ → ℝ} (hfm : ∀ k, Measurable (f k)) (hfpos : ∀ k θ, 0 < f k θ)
    (hp_prob : ∀ k, IsProbabilityMeasure (ν.withDensity fun θ ↦ ENNReal.ofReal (f k θ))) :
    IsProbabilityMeasure (logOpinionPool ν w f) :=
  isProbabilityMeasure_logOpinionPool (lintegral_logOpinionDensity_ne_zero hw hfm hfpos hp_prob)
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      (lintegral_logOpinionDensity_le_one hw hfm hfpos hp_prob))

private lemma klDiv_withDensity_eq_lintegral_klFun {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} [SigmaFinite ν] {r : Θ → ℝ} (hrm : Measurable r) (hrpos : ∀ θ, 0 < r θ)
    (hp : IsProbabilityMeasure (ν.withDensity fun θ ↦ ENNReal.ofReal (r θ)))
    {q : Measure Θ} [IsProbabilityMeasure q] (hqν : q ≪ ν) :
    klDiv q (ν.withDensity fun θ ↦ ENNReal.ofReal (r θ)) =
      ∫⁻ θ, ENNReal.ofReal (r θ * klFun ((q.rnDeriv ν θ).toReal / r θ)) ∂ν := by
  let _ := hp
  set p := ν.withDensity fun θ ↦ ENNReal.ofReal (r θ)
  have hνp : ν ≪ p :=
    withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp hrm).aemeasurable
      (Filter.Eventually.of_forall fun θ ↦ (ENNReal.ofReal_pos.mpr (hrpos θ)).ne')
  have hqp : q ≪ p := hqν.trans hνp
  have hkl_meas : Measurable fun θ ↦ ENNReal.ofReal (klFun (q.rnDeriv p θ).toReal) :=
    ENNReal.measurable_ofReal.comp
      (continuous_klFun.measurable.comp (Measure.measurable_rnDeriv q p).ennreal_toReal)
  have hwd : ∫⁻ θ, ENNReal.ofReal (klFun (q.rnDeriv p θ).toReal) ∂p =
      ∫⁻ θ, (ENNReal.ofReal ∘ r) θ * ENNReal.ofReal (klFun (q.rnDeriv p θ).toReal) ∂ν :=
    lintegral_withDensity_eq_lintegral_mul ν (ENNReal.measurable_ofReal.comp hrm) hkl_meas
  rw [klDiv_eq_lintegral_klFun_of_ac hqp, hwd]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_mul_rnDeriv hqp,
    Measure.rnDeriv_withDensity ν (ENNReal.measurable_ofReal.comp hrm)] with θ hmul hrn
  have hmul' : (q.rnDeriv p θ).toReal * r θ = (q.rnDeriv ν θ).toReal := by
    have ht := congrArg ENNReal.toReal hmul
    change (p.rnDeriv ν) θ = ENNReal.ofReal (r θ) at hrn
    rw [Pi.mul_apply, ENNReal.toReal_mul, hrn, ENNReal.toReal_ofReal (hrpos θ).le] at ht
    exact ht
  have hdiv : (q.rnDeriv p θ).toReal = (q.rnDeriv ν θ).toReal / r θ :=
    eq_div_of_mul_eq (hrpos θ).ne' hmul'
  rw [Function.comp_apply, ← ENNReal.ofReal_mul (hrpos θ).le, hdiv]

private lemma klFun_logOpinion_pointwise {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw1 : ∑ k, w k = 1) {f : κ → ℝ} (hf : ∀ k, 0 < f k) {Z : ℝ} (hZ : 0 < Z) {h : ℝ}
    (hh : 0 ≤ h) :
    let pStar := Z⁻¹ * ∏ k, (f k) ^ (w k)
    (∑ k, w k * (f k * klFun (h / f k))) + pStar =
      pStar * klFun (h / pStar) + (-Real.log Z) * h + ∑ k, w k * f k := by
  intro pStar
  have hpStar : 0 < pStar :=
    mul_pos (inv_pos.mpr hZ) (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hf k) (w k))
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp only [zero_div, klFun_zero, mul_one, mul_zero, add_zero]; ring
  · have hterm : ∀ k, w k * (f k * klFun (h / f k)) =
        w k * (h * Real.log (h / f k)) + w k * f k - w k * h := fun k ↦ by
      rw [klFun_apply]
      have hfk : f k ≠ 0 := (hf k).ne'
      field_simp [hfk]
    have hrhs_kl : pStar * klFun (h / pStar) = h * Real.log (h / pStar) + pStar - h := by
      rw [klFun_apply]
      have hpS : pStar ≠ 0 := hpStar.ne'
      field_simp [hpS]
    have hprod_eq : h / pStar = Z * ∏ k, (h / f k) ^ (w k) := by
      have hpow : ∏ k, (h / f k) ^ (w k) = h * (∏ k, (f k) ^ (w k))⁻¹ := by
        calc ∏ k, (h / f k) ^ (w k)
            = ∏ k, (h ^ (w k) * ((f k) ^ (w k))⁻¹) :=
              Finset.prod_congr rfl fun k _ ↦ by
                rw [Real.div_rpow hh_pos.le (hf k).le, div_eq_mul_inv]
          _ = (∏ k, h ^ (w k)) * (∏ k, (f k) ^ (w k))⁻¹ := by
              rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
          _ = h ^ (∑ k, w k) * (∏ k, (f k) ^ (w k))⁻¹ := by
              rw [Real.rpow_sum_of_pos hh_pos]
          _ = h * (∏ k, (f k) ^ (w k))⁻¹ := by rw [hw1, Real.rpow_one]
      rw [hpow]
      dsimp only [pStar]
      field_simp [hZ.ne', (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hf k) (w k)).ne']
    have hlog_eq : Real.log (h / pStar) = Real.log Z + ∑ k, w k * Real.log (h / f k) := by
      rw [hprod_eq, Real.log_mul hZ.ne'
          (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (div_pos hh_pos (hf k)) (w k)).ne',
        Real.log_prod fun k _ ↦
          (Real.rpow_pos_of_pos (div_pos hh_pos (hf k)) (w k)).ne']
      refine congrArg (Real.log Z + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      exact Real.log_rpow (div_pos hh_pos (hf k)) (w k)
    have hsum_log : ∑ k, w k * (h * Real.log (h / f k)) = h * ∑ k, w k * Real.log (h / f k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hsum_log, ← Finset.sum_mul, hw1, one_mul, hrhs_kl, hlog_eq]
    ring

private lemma barycenterObj_klDiv_eq_add_negLogZ {Θ κ : Type*} [MeasurableSpace Θ] [Fintype κ]
    {ν : Measure Θ} [SigmaFinite ν] {w : κ → ℝ} (hw : IsSimplexWeights w)
    {f : κ → Θ → ℝ} (hfm : ∀ k, Measurable (f k)) (hfpos : ∀ k θ, 0 < f k θ)
    (hp_prob : ∀ k, IsProbabilityMeasure (ν.withDensity fun θ ↦ ENNReal.ofReal (f k θ)))
    {q : Measure Θ} [IsProbabilityMeasure q] :
    barycenterObj klDiv (fun k ↦ ν.withDensity fun θ ↦ ENNReal.ofReal (f k θ)) w q =
      klDiv q (logOpinionPool ν w f) +
        ENNReal.ofReal
          (-Real.log (∫⁻ θ, ENNReal.ofReal (logOpinionDensity w f θ) ∂ν).toReal) := by
  obtain ⟨hw0, hw1⟩ := isSimplexWeights_iff.mp hw
  set p : κ → Measure Θ := fun k ↦ ν.withDensity fun θ ↦ ENNReal.ofReal (f k θ)
  set pStar := logOpinionPool ν w f
  let _ : IsProbabilityMeasure pStar :=
    isProbabilityMeasure_logOpinionPool_of_prob hw hfm hfpos hp_prob
  set Z_enn := ∫⁻ θ, ENNReal.ofReal (logOpinionDensity w f θ) ∂ν
  have hZ0 : Z_enn ≠ 0 := lintegral_logOpinionDensity_ne_zero hw hfm hfpos hp_prob
  have hZ_le_one : Z_enn ≤ 1 := lintegral_logOpinionDensity_le_one hw hfm hfpos hp_prob
  have hZtop : Z_enn ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hZ_le_one
  set Z : ℝ := Z_enn.toReal
  have hZpos : 0 < Z := ENNReal.toReal_pos hZ0 hZtop
  have hZ1 : Z ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hZ_le_one
  have hnegLogZ : 0 ≤ -Real.log Z := neg_nonneg.mpr (Real.log_nonpos hZpos.le hZ1)
  set pStarDens : Θ → ℝ := fun θ ↦ Z⁻¹ * logOpinionDensity w f θ
  have hpStarDens_meas : Measurable pStarDens :=
    measurable_const.mul (Finset.measurable_prod Finset.univ fun k _ ↦ (hfm k).pow_const (w k))
  have hpStarDens_pos : ∀ θ, 0 < pStarDens θ := fun θ ↦
    mul_pos (inv_pos.mpr hZpos) (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hfpos k θ) (w k))
  have hpStar_eq : pStar = ν.withDensity fun θ ↦ ENNReal.ofReal (pStarDens θ) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [show pStar = logOpinionPool ν w f from rfl, logOpinionPool_def, smul_apply,
      withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hZ0)]
    refine lintegral_congr fun θ ↦ ?_
    have hZ_inv : Z_enn⁻¹ = ENNReal.ofReal Z⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hZpos, ENNReal.ofReal_toReal hZtop]
    rw [hZ_inv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le)]
  have hpStarDens_prob : IsProbabilityMeasure (ν.withDensity fun θ ↦ ENNReal.ofReal (pStarDens θ))
    :=
    hpStar_eq ▸ ‹IsProbabilityMeasure pStar›
  have hpStar_ac_ν : pStar ≪ ν := by
    rw [hpStar_eq]; exact withDensity_absolutelyContinuous _ _
  by_cases hqν : q ≪ ν
  · set h : Θ → ℝ := fun θ ↦ (q.rnDeriv ν θ).toReal
    have hm_h : Measurable h := (Measure.measurable_rnDeriv q ν).ennreal_toReal
    have hpt : ∀ θ,
        (∑ k, ENNReal.ofReal (w k * (f k θ * klFun (h θ / f k θ)))) +
          ENNReal.ofReal (pStarDens θ) =
        ENNReal.ofReal (pStarDens θ * klFun (h θ / pStarDens θ)) +
          ENNReal.ofReal ((-Real.log Z) * h θ) +
          ∑ k, ENNReal.ofReal (w k * f k θ) := fun θ ↦ by
      have hid := klFun_logOpinion_pointwise hw1 (fun k ↦ hfpos k θ) hZpos
        (ENNReal.toReal_nonneg (a := q.rnDeriv ν θ))
      have hof := congrArg ENNReal.ofReal hid
      dsimp only [pStarDens, logOpinionDensity_apply]
      rw [ENNReal.ofReal_add
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw0 k)
            (mul_nonneg (hfpos k θ).le
              (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg (hfpos k θ).le))))
          (mul_nonneg (inv_nonneg.mpr hZpos.le)
            (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hfpos k θ).le (w k))),
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hw0 k)
          (mul_nonneg (hfpos k θ).le
            (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg (hfpos k θ).le))),
        ENNReal.ofReal_add
          (add_nonneg
            (mul_nonneg (mul_nonneg (inv_nonneg.mpr hZpos.le)
                (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hfpos k θ).le (w k)))
              (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg (mul_nonneg (inv_nonneg.mpr hZpos.le)
                (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hfpos k θ).le (w k))))))
            (mul_nonneg hnegLogZ ENNReal.toReal_nonneg))
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw0 k) (hfpos k θ).le),
        ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr hZpos.le)
              (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hfpos k θ).le (w k)))
            (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg (mul_nonneg (inv_nonneg.mpr hZpos.le)
              (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hfpos k θ).le (w k))))))
          (mul_nonneg hnegLogZ ENNReal.toReal_nonneg),
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hw0 k) (hfpos k θ).le] at hof
      exact hof
    have hm1 : ∀ k, Measurable fun θ ↦ ENNReal.ofReal (w k * (f k θ * klFun (h θ / f k θ))) :=
      fun k ↦
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((hfm k).mul (continuous_klFun.measurable.comp (hm_h.div (hfm k)))))
    have hm2 : Measurable fun θ ↦ ENNReal.ofReal (pStarDens θ) :=
      ENNReal.measurable_ofReal.comp hpStarDens_meas
    have hm3 : Measurable fun θ ↦ ENNReal.ofReal (pStarDens θ * klFun (h θ / pStarDens θ)) :=
      ENNReal.measurable_ofReal.comp
        (hpStarDens_meas.mul (continuous_klFun.measurable.comp (hm_h.div hpStarDens_meas)))
    have hm4 : Measurable fun θ ↦ ENNReal.ofReal ((-Real.log Z) * h θ) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul hm_h)
    have hm5 : ∀ k, Measurable fun θ ↦ ENNReal.ofReal (w k * f k θ) := fun k ↦
      ENNReal.measurable_ofReal.comp (measurable_const.mul (hfm k))
    have hm34 : Measurable fun θ ↦
        ENNReal.ofReal (pStarDens θ * klFun (h θ / pStarDens θ)) +
          ENNReal.ofReal ((-Real.log Z) * h θ) := hm3.add hm4
    have hint_eq := lintegral_congr (μ := ν) hpt
    rw [lintegral_add_left' (Finset.measurable_sum Finset.univ fun k _ ↦ hm1 k).aemeasurable,
      lintegral_finsetSum Finset.univ fun k _ ↦ hm1 k,
      lintegral_add_left' hm34.aemeasurable, lintegral_add_left' hm3.aemeasurable,
      lintegral_finsetSum Finset.univ fun k _ ↦ hm5 k] at hint_eq
    have hlhs1 : ∑ k, ∫⁻ θ, ENNReal.ofReal (w k * (f k θ * klFun (h θ / f k θ))) ∂ν =
        barycenterObj klDiv p w q := by
      rw [barycenterObj_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul : (fun θ ↦ ENNReal.ofReal (w k * (f k θ * klFun (h θ / f k θ)))) =
          fun θ ↦ ENNReal.ofReal (w k) * ENNReal.ofReal (f k θ * klFun (h θ / f k θ)) :=
        funext fun θ ↦ ENNReal.ofReal_mul (hw0 k)
      have hm_fk : Measurable fun θ ↦ ENNReal.ofReal (f k θ * klFun (h θ / f k θ)) :=
        ENNReal.measurable_ofReal.comp
          ((hfm k).mul (continuous_klFun.measurable.comp (hm_h.div (hfm k))))
      rw [hmul, lintegral_const_mul _ hm_fk,
        klDiv_withDensity_eq_lintegral_klFun (hfm k) (hfpos k) (hp_prob k) hqν]
    have hlhs2 : ∫⁻ θ, ENNReal.ofReal (pStarDens θ) ∂ν = 1 := by
      have h1 := hpStarDens_prob.measure_univ
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    have hrhs1 : ∫⁻ θ, ENNReal.ofReal (pStarDens θ * klFun (h θ / pStarDens θ)) ∂ν =
        klDiv q pStar := by
      rw [hpStar_eq]
      exact (klDiv_withDensity_eq_lintegral_klFun
        hpStarDens_meas hpStarDens_pos hpStarDens_prob hqν).symm
    have hrhs2 : ∫⁻ θ, ENNReal.ofReal ((-Real.log Z) * h θ) ∂ν = ENNReal.ofReal (-Real.log Z) := by
      have hmul : (fun θ ↦ ENNReal.ofReal ((-Real.log Z) * h θ)) =
          fun θ ↦ ENNReal.ofReal (-Real.log Z) * ENNReal.ofReal (h θ) :=
        funext fun θ ↦ ENNReal.ofReal_mul hnegLogZ
      have hm_rh : Measurable fun θ ↦ ENNReal.ofReal (h θ) := ENNReal.measurable_ofReal.comp hm_h
      have hrn_int : ∫⁻ θ, ENNReal.ofReal (h θ) ∂ν = 1 := by
        have hae : (fun θ ↦ ENNReal.ofReal (h θ)) =ᵐ[ν] q.rnDeriv ν := by
          filter_upwards [q.rnDeriv_ne_top ν] with θ hθ
          exact ENNReal.ofReal_toReal hθ
        rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hqν, measure_univ]
      rw [hmul, lintegral_const_mul _ hm_rh, hrn_int, mul_one]
    have hrhs3 : (∑ k, ∫⁻ θ, ENNReal.ofReal (w k * f k θ) ∂ν) = 1 := by
      calc (∑ k, ∫⁻ θ, ENNReal.ofReal (w k * f k θ) ∂ν)
          = ∑ k, ENNReal.ofReal (w k) * ∫⁻ θ, ENNReal.ofReal (f k θ) ∂ν :=
            Finset.sum_congr rfl fun k _ ↦ by
              simp_rw [ENNReal.ofReal_mul (hw0 k)]
              exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hfm k))
        _ = ∑ k, ENNReal.ofReal (w k) * 1 := by
            refine Finset.sum_congr rfl fun k _ ↦ congrArg (ENNReal.ofReal (w k) * ·) ?_
            have h1 := (hp_prob k).measure_univ
            rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
        _ = 1 := by
            simp only [mul_one]
            rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw0 k, hw1, ENNReal.ofReal_one]
    rw [hlhs1, hlhs2, hrhs1, hrhs2, hrhs3] at hint_eq
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp hint_eq
  · have hkl_top : klDiv q pStar = ⊤ := by
      by_contra hne
      exact hqν ((klDiv_ne_top_iff.mp hne).1.trans hpStar_ac_ν)
    obtain ⟨k₀, hk₀⟩ := hw.exists_pos
    have hk₀_top : klDiv q (p k₀) = ⊤ := by
      by_contra hne
      exact hqν ((klDiv_ne_top_iff.mp hne).1.trans (withDensity_absolutelyContinuous _ _))
    have hlhs_top : barycenterObj klDiv p w q = ⊤ := by
      rw [barycenterObj_apply]
      refine top_unique (le_trans ?_
        (Finset.single_le_sum (f := fun k ↦ ENNReal.ofReal (w k) * klDiv q (p k))
          (fun _ _ ↦ zero_le) (Finset.mem_univ k₀)))
      rw [hk₀_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk₀).ne']
    rw [hlhs_top, hkl_top, top_add]

/-- Weighted reverse-KL Pythagorean identity for arbitrary positive probability densities `f k`
with respect to a `SigmaFinite` reference measure `ν`: for every probability measure `q`,
`∑ w_k KL(q ‖ p_k) = KL(q ‖ pStar) + ∑ w_k KL(pStar ‖ p_k)`. -/
theorem barycenterObj_klDiv_eq_add_logOpinionPool {Θ κ : Type*} [MeasurableSpace Θ] [Fintype κ]
    {ν : Measure Θ} [SigmaFinite ν] {w : κ → ℝ} (hw : IsSimplexWeights w)
    {f : κ → Θ → ℝ} (hfm : ∀ k, Measurable (f k)) (hfpos : ∀ k θ, 0 < f k θ)
    (hp_prob : ∀ k, IsProbabilityMeasure (ν.withDensity fun θ ↦ ENNReal.ofReal (f k θ)))
    {q : Measure Θ} [IsProbabilityMeasure q] :
    barycenterObj klDiv (fun k ↦ ν.withDensity fun θ ↦ ENNReal.ofReal (f k θ)) w q =
      klDiv q (logOpinionPool ν w f) +
        barycenterObj klDiv (fun k ↦ ν.withDensity fun θ ↦ ENNReal.ofReal (f k θ)) w
          (logOpinionPool ν w f) := by
  let _ : IsProbabilityMeasure (logOpinionPool ν w f) :=
    isProbabilityMeasure_logOpinionPool_of_prob hw hfm hfpos hp_prob
  have hq := barycenterObj_klDiv_eq_add_negLogZ hw hfm hfpos hp_prob (q := q)
  have hpStar := barycenterObj_klDiv_eq_add_negLogZ hw hfm hfpos hp_prob (q := logOpinionPool ν w f)
  rw [klDiv_self, zero_add] at hpStar
  rwa [← hpStar] at hq

/-- Global optimality and uniqueness of the reverse-KL log-opinion pool `logOpinionPool ν w f`
over all probability measures `q`. -/
theorem isDBarycenter_logOpinionPool_prob_iff {Θ κ : Type*} [MeasurableSpace Θ] [Fintype κ]
    {ν : Measure Θ} [SigmaFinite ν] {w : κ → ℝ} (hw : IsSimplexWeights w)
    {f : κ → Θ → ℝ} (hfm : ∀ k, Measurable (f k)) (hfpos : ∀ k θ, 0 < f k θ)
    (hp_prob : ∀ k, IsProbabilityMeasure (ν.withDensity fun θ ↦ ENNReal.ofReal (f k θ)))
    {q : Measure Θ} :
    IsDBarycenter klDiv {q' : Measure Θ | IsProbabilityMeasure q'}
        (fun k ↦ ν.withDensity fun θ ↦ ENNReal.ofReal (f k θ)) w q ↔
      q = logOpinionPool ν w f := by
  set p := fun k ↦ ν.withDensity fun θ ↦ ENNReal.ofReal (f k θ)
  set pStar := logOpinionPool ν w f
  let _ : IsProbabilityMeasure pStar :=
    isProbabilityMeasure_logOpinionPool_of_prob hw hfm hfpos hp_prob
  have hfin_obj : barycenterObj klDiv p w pStar ≠ ⊤ := by
    have hpStar := barycenterObj_klDiv_eq_add_negLogZ hw hfm hfpos hp_prob (q := pStar)
    rw [klDiv_self, zero_add] at hpStar
    rw [hpStar]
    exact ENNReal.ofReal_ne_top
  refine ⟨fun h ↦ ?_, fun hq ↦ ?_⟩
  · rw [isDBarycenter_iff] at h
    let _ : IsProbabilityMeasure q := h.1
    have hle := h.2 pStar ‹_›
    rw [barycenterObj_klDiv_eq_add_logOpinionPool hw hfm hfpos hp_prob] at hle
    nth_rw 2 [← zero_add (barycenterObj klDiv p w pStar)] at hle
    exact klDiv_eq_zero_iff.mp
      (nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right hfin_obj).mp hle))
  · subst hq; rw [isDBarycenter_iff]
    refine ⟨‹_›, fun q' hq' ↦ ?_⟩
    let _ : IsProbabilityMeasure q' := hq'
    rw [barycenterObj_klDiv_eq_add_logOpinionPool hw hfm hfpos hp_prob (q := q')]
    exact le_add_self

/-- Exponential-family density `h θ * Real.exp (⟪η, T θ⟫ - A η)` in natural parameter `η`,
sufficient statistic `T θ`, base carrier `h θ`, and log-partition `A η`. -/
@[nolint defsWithUnderscore]
def expFamilyDensity {Θ E : Type*} [Inner ℝ E] (h : Θ → ℝ) (T : Θ → E) (A : E → ℝ) (η : E)
    (θ : Θ) : ℝ :=
  h θ * Real.exp (⟪η, T θ⟫ - A η)

/-- Pointwise evaluation of `expFamilyDensity`. -/
@[simp, grind =]
theorem expFamilyDensity_apply {Θ E : Type*} [Inner ℝ E] (h : Θ → ℝ) (T : Θ → E) (A : E → ℝ)
    (η : E) (θ : Θ) : expFamilyDensity h T A η θ = h θ * Real.exp (⟪η, T θ⟫ - A η) := by
  rfl

/-- Unapplied defining equation for `expFamilyDensity`. -/
theorem expFamilyDensity_def {Θ E : Type*} [Inner ℝ E] (h : Θ → ℝ) (T : Θ → E) (A : E → ℝ)
    (η : E) : expFamilyDensity h T A η = fun θ ↦ h θ * Real.exp (⟪η, T θ⟫ - A η) := by
  rfl

private lemma lintegral_logOpinionDensity_expFamily {Θ κ E : Type*} [MeasurableSpace Θ]
    [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ν : Measure Θ) {w : κ → ℝ}
    (hw : IsSimplexWeights w) {h : Θ → ℝ} (hhpos : ∀ θ, 0 < h θ) (T : Θ → E) (A : E → ℝ)
    (η : κ → E) :
    (∀ θ, logOpinionDensity w (fun k ↦ expFamilyDensity h T A (η k)) θ =
      Real.exp (A (∑ k, w k • η k) - ∑ k, w k * A (η k)) *
        expFamilyDensity h T A (∑ k, w k • η k) θ) ∧
    (∫⁻ θ, ENNReal.ofReal (logOpinionDensity w (fun k ↦ expFamilyDensity h T A (η k)) θ) ∂ν =
      ENNReal.ofReal (Real.exp (A (∑ k, w k • η k) - ∑ k, w k * A (η k))) *
        ∫⁻ θ, ENNReal.ofReal (expFamilyDensity h T A (∑ k, w k • η k) θ) ∂ν) := by
  set ηBar : E := ∑ k, w k • η k
  set C : ℝ := Real.exp (A ηBar - ∑ k, w k * A (η k))
  have hCpos : 0 < C := Real.exp_pos _
  have hdens : ∀ θ, logOpinionDensity w (fun k ↦ expFamilyDensity h T A (η k)) θ =
      C * expFamilyDensity h T A ηBar θ := fun θ ↦ by
    have hfpos : ∀ k, 0 < expFamilyDensity h T A (η k) θ := fun k ↦
      mul_pos (hhpos θ) (Real.exp_pos _)
    have hlog : ∑ k, w k * Real.log (expFamilyDensity h T A (η k) θ) =
        Real.log (h θ) + ⟪ηBar, T θ⟫ - ∑ k, w k * A (η k) := by
      have hterm : ∀ k, w k * Real.log (expFamilyDensity h T A (η k) θ) =
          w k * Real.log (h θ) + w k * ⟪η k, T θ⟫ - w k * A (η k) := fun k ↦ by
        rw [expFamilyDensity_apply, Real.log_mul (hhpos θ).ne' (Real.exp_pos _).ne',
          Real.log_exp]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        (isSimplexWeights_iff.mp hw).2, one_mul]
      refine congrArg (· - ∑ k, w k * A (η k)) (congrArg (Real.log (h θ) + ·) ?_)
      rw [sum_inner]
      exact Finset.sum_congr rfl fun k _ ↦ (real_inner_smul_left (η k) (T θ) (w k)).symm
    have hexp : logOpinionDensity w (fun k ↦ expFamilyDensity h T A (η k)) θ =
        Real.exp (∑ k, w k * Real.log (expFamilyDensity h T A (η k) θ)) := by
      rw [logOpinionDensity_apply, Real.exp_sum]
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [mul_comm, Real.rpow_def_of_pos (hfpos k)]
    have h_eq : h θ = Real.exp (Real.log (h θ)) := (Real.exp_log (hhpos θ)).symm
    rw [hexp, hlog, expFamilyDensity_apply]
    conv_rhs => rw [h_eq]
    dsimp only [C]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  refine ⟨hdens, ?_⟩
  calc ∫⁻ θ, ENNReal.ofReal (logOpinionDensity w (fun k ↦ expFamilyDensity h T A (η k)) θ) ∂ν
      = ∫⁻ θ, ENNReal.ofReal C * ENNReal.ofReal (expFamilyDensity h T A ηBar θ) ∂ν :=
        lintegral_congr fun θ ↦ by rw [hdens θ, ENNReal.ofReal_mul hCpos.le]
    _ = ENNReal.ofReal C * ∫⁻ θ, ENNReal.ofReal (expFamilyDensity h T A ηBar θ) ∂ν :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- In any exponential family with natural parameters `η k`, the log-opinion pool density
normalizes to the exponential-family density at the convex-averaged natural parameter
`ηBar = ∑ k, w k • η k`. -/
theorem logOpinionPool_expFamily {Θ κ E : Type*} [MeasurableSpace Θ] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ν : Measure Θ) {w : κ → ℝ}
    (hw : IsSimplexWeights w) {h : Θ → ℝ} (hhpos : ∀ θ, 0 < h θ) (T : Θ → E) (A : E → ℝ)
    (η : κ → E)
    (hZ_exp : ∫⁻ θ,
      ENNReal.ofReal (expFamilyDensity h T A (∑ k, w k • η k) θ) ∂ν = 1) :
    logOpinionPool ν w (fun k ↦ expFamilyDensity h T A (η k)) =
      ν.withDensity fun θ ↦ ENNReal.ofReal (expFamilyDensity h T A (∑ k, w k • η k) θ) := by
  obtain ⟨hdens, hZ⟩ := lintegral_logOpinionDensity_expFamily ν hw hhpos T A η
  set C : ℝ := Real.exp (A (∑ k, w k • η k) - ∑ k, w k * A (η k))
  have hCpos : 0 < C := Real.exp_pos _
  rw [hZ_exp, mul_one] at hZ
  refine Measure.ext fun s hs ↦ ?_
  rw [logOpinionPool_def, hZ, smul_apply, withDensity_apply _ hs, withDensity_apply _ hs,
    smul_eq_mul, ← lintegral_const_mul' _ _
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hCpos).ne')]
  refine lintegral_congr fun θ ↦ ?_
  rw [hdens θ, ENNReal.ofReal_mul hCpos.le, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hCpos).ne' ENNReal.ofReal_ne_top, one_mul]

/-- In exponential families, the unique reverse-KL barycenter over all probability measures is the
exponential-family distribution with averaged natural parameter `∑ k, w k • η k`. -/
theorem isDBarycenter_expFamily_prob_iff {Θ κ E : Type*} [MeasurableSpace Θ] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure Θ} [SigmaFinite ν] {w : κ → ℝ} (hw : IsSimplexWeights w)
    {h : Θ → ℝ} (hm : Measurable h) (hhpos : ∀ θ, 0 < h θ)
    {T : Θ → E} (hTm : Measurable T) (A : E → ℝ) (η : κ → E)
    (hp_prob : ∀ k,
      IsProbabilityMeasure (ν.withDensity fun θ ↦ ENNReal.ofReal (expFamilyDensity h T A (η k) θ)))
    (hZ_exp : ∫⁻ θ, ENNReal.ofReal (expFamilyDensity h T A (∑ k, w k • η k) θ) ∂ν = 1)
    {q : Measure Θ} :
    IsDBarycenter klDiv {q' : Measure Θ | IsProbabilityMeasure q'}
        (fun k ↦ ν.withDensity fun θ ↦ ENNReal.ofReal (expFamilyDensity h T A (η k) θ)) w q ↔
      q = ν.withDensity fun θ ↦ ENNReal.ofReal (expFamilyDensity h T A (∑ k, w k • η k) θ) := by
  have hpool := logOpinionPool_expFamily ν hw hhpos T A η hZ_exp
  have hfm : ∀ k, Measurable (expFamilyDensity h T A (η k)) := fun k ↦ by
    rw [expFamilyDensity_def]
    exact hm.mul (Real.measurable_exp.comp
      (((continuous_const.inner continuous_id).measurable.comp hTm).sub measurable_const))
  rw [← hpool]
  exact isDBarycenter_logOpinionPool_prob_iff hw hfm
    (fun k θ ↦ mul_pos (hhpos θ) (Real.exp_pos _)) hp_prob

end LogOpinionPool

/-! ### 3. Gaussian moment-projection approximation to the Forward KL barycenter -/

section ForwardKLApproxParams

variable {κ ι : Type*} [Fintype κ]

private lemma posDef_finset_sum_smul [Finite ι] {w : κ → ℝ} (hw : IsSimplexWeights w)
    {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).PosDef) :
    (∑ k, w k • A k).PosDef := by
  let _ := Fintype.ofFinite ι
  obtain ⟨hw0, _⟩ := isSimplexWeights_iff.mp hw
  have hHerm : (∑ k, w k • A k).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simpa using congrArg (w k * ·) ((hA k).isHermitian.apply i j)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  simp only [star_trivial, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]
  obtain ⟨k₀, hk₀⟩ := hw.exists_pos
  exact Finset.sum_pos'
    (fun k _ ↦ mul_nonneg (hw0 k) (by simpa using (hA k).posSemidef.dotProduct_mulVec_nonneg x))
    ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (by simpa using (hA k₀).dotProduct_mulVec_pos hx)⟩

/-- Mean `∑ k, w k • μ k` of the Gaussian approximation to the forward-KL barycenter. -/
@[nolint defsWithUnderscore]
def fklApproxMean (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∑ k, w k • μ k

/-- Coordinate evaluation of `fklApproxMean`. -/
@[simp, grind =]
theorem fklApproxMean_apply (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (i : ι) :
    fklApproxMean w μ i = ∑ k, w k * μ k i := by
  simp [fklApproxMean, WithLp.ofLp_sum, Finset.sum_apply]

/-- Unapplied defining equation for `fklApproxMean`. -/
theorem fklApproxMean_def (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) :
    fklApproxMean w μ = ∑ k, w k • μ k := by rfl

/-- `fklApproxMean` coincides with empirical arithmetic mean aggregation `eaaMean`. -/
theorem fklApproxMean_eq_eaaMean (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) :
    fklApproxMean w μ = eaaMean w μ := by rw [fklApproxMean_def, eaaMean_def]

/-- Covariance matrix `∑ k, w k • (S k + vecMulVec (μ k - μ_FKL) (μ k - μ_FKL))` of the
moment-matching Gaussian approximation to the forward-KL barycenter. -/
@[nolint defsWithUnderscore]
def fklApproxCov (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  ∑ k, w k • (S k + Matrix.vecMulVec (μ k - fklApproxMean w μ) (μ k - fklApproxMean w μ))

/-- Entrywise evaluation of `fklApproxCov`. -/
@[simp, grind =]
theorem fklApproxCov_apply (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ)
    (i j : ι) :
    fklApproxCov w μ S i j =
      ∑ k, w k * (S k i j + (μ k i - fklApproxMean w μ i) * (μ k j - fklApproxMean w μ j)) := by
  simp [fklApproxCov, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_add]

/-- Unapplied defining equation for `fklApproxCov`. -/
theorem fklApproxCov_def (w : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    fklApproxCov w μ S =
      ∑ k, w k • (S k + Matrix.vecMulVec (μ k - fklApproxMean w μ) (μ k - fklApproxMean w μ)) := by
  rfl

private lemma posDef_add_vecMulVec_self [Finite ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : ι → ℝ) : (A + Matrix.vecMulVec v v).PosDef := by
  let _ := Fintype.ofFinite ι
  have hHerm : (A + Matrix.vecMulVec v v).IsHermitian := by
    ext i j
    have hAij := hA.isHermitian.apply i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.vecMulVec_apply]
      at hAij ⊢
    rw [hAij, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  simp only [star_trivial, Matrix.add_mulVec, dotProduct_add]
  have hpos : 0 < x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_pos hx
  have heq : x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (x ⬝ᵥ v) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  nlinarith [sq_nonneg (x ⬝ᵥ v)]

/-- Positive definiteness of `fklApproxCov w μ S` for normalized weights `w` and
positive-definite client covariances `S`. -/
theorem posDef_fklApproxCov [Finite ι] {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef) :
    (fklApproxCov w μ S).PosDef := by
  rw [fklApproxCov_def]
  exact posDef_finset_sum_smul hw fun k ↦
    posDef_add_vecMulVec_self (hS k) (μ k - fklApproxMean w μ)

end ForwardKLApproxParams

section ForwardKLOffDiag

variable {ι : Type*} [DecidableEq ι]

/-- Explicit off-diagonal covariance formula for the two-component forward-KL Gaussian
approximation with diagonal client covariances. -/
theorem fklApproxCov_meanFieldCov_apply_of_ne {w : Fin 2 → ℝ} (hw : IsSimplexWeights w)
    (μ : Fin 2 → EuclideanSpace ℝ ι) (σ : Fin 2 → ι → ℝ) {i j : ι} (hij : i ≠ j) :
    fklApproxCov w μ (fun k ↦ meanFieldCov (σ k)) i j =
      w 0 * w 1 * (μ 0 i - μ 1 i) * (μ 0 j - μ 1 j) := by
  have hw_sum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using (isSimplexWeights_iff.mp hw).2
  have hw1_eq : w 1 = 1 - w 0 := by linarith
  rw [fklApproxCov_apply, Fin.sum_univ_two]
  simp only [meanFieldCov_apply, hij, ↓reduceIte, zero_add, fklApproxMean_apply, Fin.sum_univ_two]
  rw [hw1_eq]; ring

/-- Nonvanishing off-diagonal covariance in the two-component forward-KL Gaussian approximation
whenever both weights are strictly positive and the client means differ in coordinates `i ≠ j`. -/
theorem fklApproxCov_meanFieldCov_ne_zero {w : Fin 2 → ℝ} (hw : IsSimplexWeights w)
    (hw0 : 0 < w 0) (hw1 : 0 < w 1) {μ : Fin 2 → EuclideanSpace ℝ ι} (σ : Fin 2 → ι → ℝ)
    {i j : ι} (hij : i ≠ j) (hμi : μ 0 i ≠ μ 1 i) (hμj : μ 0 j ≠ μ 1 j) :
    fklApproxCov w μ (fun k ↦ meanFieldCov (σ k)) i j ≠ 0 := by
  rw [fklApproxCov_meanFieldCov_apply_of_ne hw μ σ hij]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hw0.ne' hw1.ne') (sub_ne_zero.mpr hμi))
    (sub_ne_zero.mpr hμj)

end ForwardKLOffDiag

section ForwardKLGaussianApprox

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

private lemma fklGaussianMixture_eq_tauCeti {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    (∑ k, ENNReal.ofReal (w k) • multivariateGaussian (μ k) (S k)) =
      TauCeti.Probability.multivariateGaussianMixtureMeasure (toStdSimplexNNReal hw) μ S := by
  rw [TauCeti.Probability.multivariateGaussianMixtureMeasure_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ennreal_weights_toStdSimplexNNReal]

/-- Square-integrability of `id` under the Gaussian mixture. -/
theorem memLp_id_fklGaussianMixture {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    MemLp id 2 (∑ k, ENNReal.ofReal (w k) • multivariateGaussian (μ k) (S k)) := by
  rw [fklGaussianMixture_eq_tauCeti hw μ S]
  exact TauCeti.Probability.memLp_id_multivariateGaussianMixtureMeasure
    (toStdSimplexNNReal hw) μ S ENNReal.ofNat_ne_top

/-- Mean of the Gaussian mixture equals `fklApproxMean w μ`. -/
theorem integral_id_fklGaussianMixture {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    ∫ x, x ∂(∑ k, ENNReal.ofReal (w k) • multivariateGaussian (μ k) (S k)) =
      fklApproxMean w μ := by
  rw [fklGaussianMixture_eq_tauCeti hw μ S,
    TauCeti.Probability.integral_id_multivariateGaussianMixtureMeasure, fklApproxMean_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coe_weights_toStdSimplexNNReal]

/-- Covariance matrix of the Gaussian mixture equals `fklApproxCov w μ S`. -/
theorem covMatrix_fklGaussianMixture {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef) :
    TauCeti.covMatrix (∑ k, ENNReal.ofReal (w k) • multivariateGaussian (μ k) (S k)) =
      fklApproxCov w μ S := by
  rw [fklGaussianMixture_eq_tauCeti hw μ S,
    TauCeti.Probability.covMatrix_multivariateGaussianMixtureMeasure
      (fun k _ ↦ (hS k).posSemidef), fklApproxCov_def, fklApproxMean_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hm : (∑ j, ((toStdSimplexNNReal hw).weights j : ℝ) • μ j) = ∑ j, w j • μ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [coe_weights_toStdSimplexNNReal]
  rw [coe_weights_toStdSimplexNNReal, hm]

private lemma klDiv_fklGaussianMixture_ne_top {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    klDiv (∑ k, ENNReal.ofReal (w k) • multivariateGaussian (μ k) (S k))
      (multivariateGaussian m₀ S₀) ≠ ⊤ := by
  have hle := le_add_self.trans_eq (barycenterObj_fklDiv_eq_add_klDiv hw
    (fun k ↦ multivariateGaussian (μ k) (S k)) (multivariateGaussian m₀ S₀)).symm
  refine ne_top_of_le_ne_top ?_ hle
  rw [barycenterObj_apply]
  exact (ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (klDiv_multivariateGaussian_ne_top (hS k) hS₀).lt_top).ne

/-- Unique moment-projection optimality onto nondegenerate multivariate Gaussians:
`multivariateGaussian (fklApproxMean w μ) (fklApproxCov w μ S)` uniquely minimizes
`q ↦ klDiv mix q`. -/
theorem isGaussianIProjection_fklApprox_iff {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef)
    {q : Measure (EuclideanSpace ℝ ι)} :
    let mix := ∑ k, ENNReal.ofReal (w k) • multivariateGaussian (μ k) (S k)
    let G := {P : Measure (EuclideanSpace ℝ ι) |
      ∃ (m : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ), S₀.PosDef ∧ P = multivariateGaussian m S₀}
    (q ∈ G ∧ ∀ P ∈ G, klDiv mix q ≤ klDiv mix P) ↔
      q = multivariateGaussian (fklApproxMean w μ) (fklApproxCov w μ S) := by
  dsimp only
  set mix := ∑ k, ENNReal.ofReal (w k) • multivariateGaussian (μ k) (S k)
  set mStar := fklApproxMean w μ
  set SStar := fklApproxCov w μ S
  have hSStar := posDef_fklApproxCov hw μ hS
  set pApprox := multivariateGaussian mStar SStar
  let _ : IsProbabilityMeasure mix := isProbabilityMeasure_fklMixture hw _
  have hmemLp := memLp_id_fklGaussianMixture hw μ S
  have hmean := integral_id_fklGaussianMixture hw μ S
  have hcov := covMatrix_fklGaussianMixture hw μ hS
  have hfin_approx := klDiv_fklGaussianMixture_ne_top hw μ hS mStar hSStar
  refine ⟨fun h ↦ ?_, fun hq ↦ ?_⟩
  · rcases h with ⟨⟨m₀, S₀, hS₀, rfl⟩, hmin⟩
    have hle := hmin pApprox ⟨mStar, SStar, hSStar, rfl⟩
    rw [klDiv_eq_klDiv_multivariateGaussian_add hmemLp hSStar hmean hcov m₀ hS₀] at hle
    nth_rw 2 [← add_zero (klDiv mix pApprox)] at hle
    exact (klDiv_eq_zero_iff.mp (nonpos_iff_eq_zero.mp
      ((ENNReal.add_le_add_iff_left hfin_approx).mp hle))).symm
  · subst hq
    refine ⟨⟨mStar, SStar, hSStar, rfl⟩, fun P hP ↦ ?_⟩
    rcases hP with ⟨m₀, S₀, hS₀, rfl⟩
    rw [klDiv_eq_klDiv_multivariateGaussian_add hmemLp hSStar hmean hcov m₀ hS₀]
    exact le_self_add

/-- Unique forward-KL barycenter optimality over nondegenerate multivariate Gaussians. -/
theorem isDBarycenter_fklDiv_nondegGaussian_iff {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef)
    {q : Measure (EuclideanSpace ℝ ι)} :
    IsDBarycenter fklDiv
        {P : Measure (EuclideanSpace ℝ ι) |
          ∃ (m : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ),
            S₀.PosDef ∧ P = multivariateGaussian m S₀}
        (fun k ↦ multivariateGaussian (μ k) (S k)) w q ↔
      q = multivariateGaussian (fklApproxMean w μ) (fklApproxCov w μ S) := by
  set G := {P : Measure (EuclideanSpace ℝ ι) |
    ∃ (m : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ), S₀.PosDef ∧ P = multivariateGaussian m S₀}
  set mix := ∑ k, ENNReal.ofReal (w k) • multivariateGaussian (μ k) (S k)
  have hfin_mix := barycenterObj_fklDiv_mixture_ne_top hw
    (fun k ↦ multivariateGaussian (μ k) (S k))
  have hproj : (q ∈ G ∧ ∀ P ∈ G, klDiv mix q ≤ klDiv mix P) ↔
      q = multivariateGaussian (fklApproxMean w μ) (fklApproxCov w μ S) :=
    isGaussianIProjection_fklApprox_iff hw μ hS
  rw [isDBarycenter_iff, ← hproj]
  refine and_congr_right fun hqG ↦ forall₂_congr fun P hPG ↦ ?_
  rcases hqG with ⟨m₁, S₁, _, rfl⟩
  rcases hPG with ⟨m₂, S₂, _, rfl⟩
  rw [barycenterObj_fklDiv_eq_add_klDiv hw _ (multivariateGaussian m₁ S₁),
    barycenterObj_fklDiv_eq_add_klDiv hw _ (multivariateGaussian m₂ S₂),
    ENNReal.add_le_add_iff_left hfin_mix]

/-- Failure of `meanFieldFamily` closure for the Gaussian approximation to the forward-KL
barycenter of two heterogeneous mean-field Gaussians. -/
theorem fklApproxGaussian_notMem_meanFieldFamily {w : Fin 2 → ℝ} (hw : IsSimplexWeights w)
    (hw0 : 0 < w 0) (hw1 : 0 < w 1) {μ : Fin 2 → EuclideanSpace ℝ ι}
    {σ : Fin 2 → ι → ℝ} (hσ : ∀ k l, 0 < σ k l) {i j : ι} (hij : i ≠ j)
    (hμi : μ 0 i ≠ μ 1 i) (hμj : μ 0 j ≠ μ 1 j) :
    multivariateGaussian (fklApproxMean w μ)
        (fklApproxCov w μ (fun k ↦ meanFieldCov (σ k))) ∉ meanFieldFamily ι := by
  intro hmem
  rcases mem_meanFieldFamily_iff.mp hmem with ⟨m', σ', _, heq⟩
  have hcov_pd := posDef_fklApproxCov hw μ fun k ↦ posDef_meanFieldCov fun l ↦ (hσ k l).ne'
  have hcov_eq : fklApproxCov w μ (fun k ↦ meanFieldCov (σ k)) = meanFieldCov σ' := by
    rw [← TauCeti.Probability.covMatrix_multivariateGaussian (fklApproxMean w μ)
        hcov_pd.posSemidef, heq, covMatrix_meanFieldGaussian]
  have hij_eq := congrArg (fun M ↦ M i j) hcov_eq
  simp only [meanFieldCov_apply, hij, ↓reduceIte] at hij_eq
  exact fklApproxCov_meanFieldCov_ne_zero hw hw0 hw1 σ hij hμi hμj hij_eq

/-- Loss of statistical parameter independence in the Gaussian approximation to the forward-KL
barycenter. -/
theorem not_indepFun_fklApproxGaussian {w : Fin 2 → ℝ} (hw : IsSimplexWeights w)
    (hw0 : 0 < w 0) (hw1 : 0 < w 1) {μ : Fin 2 → EuclideanSpace ℝ ι}
    {σ : Fin 2 → ι → ℝ} (hσ : ∀ k l, 0 < σ k l) {i j : ι} (hij : i ≠ j)
    (hμi : μ 0 i ≠ μ 1 i) (hμj : μ 0 j ≠ μ 1 j) :
    ¬ IndepFun (fun x : EuclideanSpace ℝ ι ↦ x j)
        (fun x (l : {l : ι // l ≠ j}) ↦ x l.1)
        (multivariateGaussian (fklApproxMean w μ)
          (fklApproxCov w μ (fun k ↦ meanFieldCov (σ k)))) := by
  have hcov_pd := posDef_fklApproxCov hw μ fun k ↦ posDef_meanFieldCov fun l ↦ (hσ k l).ne'
  rw [indepFun_eval_rest_multivariateGaussian_iff (fklApproxMean w μ) hcov_pd.posSemidef j]
  exact fun hall ↦ fklApproxCov_meanFieldCov_ne_zero hw hw0 hw1 σ hij hμi hμj (hall i hij)

private lemma quad_exp_tendsto_atBot {p q : ℝ} (h : q < 0 ∨ (q = 0 ∧ p < 0)) :
    Tendsto (fun t : ℝ ↦ Real.exp (p * t + q * t ^ 2)) atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun B ↦ ?_)
  rcases h with hq | ⟨rfl, hp⟩
  · filter_upwards [eventually_gt_atTop (max 1 ((|p| + |B| + 1) / (-q)))] with t ht
    have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have htB : (|p| + |B| + 1) / (-q) < t := lt_of_le_of_lt (le_max_right _ _) ht
    have hq_pos : 0 < -q := neg_pos.mpr hq
    have hmul : |p| + |B| + 1 < t * (-q) := (div_lt_iff₀ hq_pos).mp htB
    have hmul_t : t * (|p| + |B| + 1) < t * (t * (-q)) :=
      mul_lt_mul_of_pos_left hmul (by linarith)
    have hp_le : p * t ≤ |p| * t := mul_le_mul_of_nonneg_right (le_abs_self p) (by linarith)
    have hB_le : -|B| * t ≤ B := by
      have h1 : -|B| ≤ B := neg_abs_le B
      have h2 : |B| * 1 ≤ |B| * t := mul_le_mul_of_nonneg_left ht1.le (abs_nonneg B)
      linarith
    have hquad : t * (t * (-q)) = -q * t ^ 2 := by ring
    have hexp_t : t * (|p| + |B| + 1) = |p| * t + |B| * t + t := by ring
    linarith
  · filter_upwards [eventually_gt_atTop (max 1 ((|B| + 1) / (-p)))] with t ht
    have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have htB : (|B| + 1) / (-p) < t := lt_of_le_of_lt (le_max_right _ _) ht
    have hp_pos : 0 < -p := neg_pos.mpr hp
    have hmul : |B| + 1 < t * (-p) := (div_lt_iff₀ hp_pos).mp htB
    have h1 : -|B| ≤ B := neg_abs_le B
    have h2 : |B| * 1 ≤ |B| * t := mul_le_mul_of_nonneg_left ht1.le (abs_nonneg B)
    linarith

private lemma quad_exp_tendsto_atTop {p q : ℝ} (h : 0 < q ∨ (q = 0 ∧ 0 < p)) :
    Tendsto (fun t : ℝ ↦ Real.exp (p * t + q * t ^ 2)) atTop atTop := by
  refine Real.tendsto_exp_atTop.comp (tendsto_atTop.mpr fun B ↦ ?_)
  rcases h with hq | ⟨rfl, hp⟩
  · filter_upwards [eventually_gt_atTop (max 1 ((|p| + |B| + 1) / q))] with t ht
    have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have htB : (|p| + |B| + 1) / q < t := lt_of_le_of_lt (le_max_right _ _) ht
    have hmul : |p| + |B| + 1 < t * q := (div_lt_iff₀ hq).mp htB
    have hmul_t : t * (|p| + |B| + 1) < t * (t * q) :=
      mul_lt_mul_of_pos_left hmul (by linarith)
    have hp_ge : -|p| * t ≤ p * t :=
      mul_le_mul_of_nonneg_right (neg_abs_le p) (by linarith)
    have hB_le : B ≤ |B| * t := by
      have h1 : B ≤ |B| := le_abs_self B
      have h2 : |B| * 1 ≤ |B| * t := mul_le_mul_of_nonneg_left ht1.le (abs_nonneg B)
      linarith
    have hquad : t * (t * q) = q * t ^ 2 := by ring
    have hexp_t : t * (|p| + |B| + 1) = |p| * t + |B| * t + t := by ring
    linarith
  · filter_upwards [eventually_gt_atTop (max 1 ((|B| + 1) / p))] with t ht
    have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have htB : (|B| + 1) / p < t := lt_of_le_of_lt (le_max_right _ _) ht
    have hmul : |B| + 1 < t * p := (div_lt_iff₀ hp).mp htB
    have h1 : B ≤ |B| := le_abs_self B
    have h2 : |B| * 1 ≤ |B| * t := mul_le_mul_of_nonneg_left ht1.le (abs_nonneg B)
    linarith

private lemma two_exp_quad_ne_exp_quad {w₀ w₁ a₀ b₀ a₁ b₁ a b : ℝ}
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw_sum : w₀ + w₁ = 1)
    (hab : a₀ ≠ a₁ ∨ b₀ ≠ b₁)
    (heq : ∀ t : ℝ, w₀ * Real.exp (a₀ * t + b₀ * t ^ 2) +
      w₁ * Real.exp (a₁ * t + b₁ * t ^ 2) = Real.exp (a * t + b * t ^ 2)) : False := by
  have hord : ∀ {u₀ u₁ c₀ d₀ c₁ d₁ : ℝ}, 0 < u₀ → 0 < u₁ → u₀ + u₁ = 1 →
      (d₀ < d₁ ∨ (d₀ = d₁ ∧ c₀ < c₁)) →
      (∀ t : ℝ, u₀ * Real.exp (c₀ * t + d₀ * t ^ 2) +
        u₁ * Real.exp (c₁ * t + d₁ * t ^ 2) = Real.exp (a * t + b * t ^ 2)) → False := by
    intro u₀ u₁ c₀ d₀ c₁ d₁ hu₀ hu₁ hu_sum hlt hfg
    have hdiv : ∀ t : ℝ, u₀ * Real.exp ((c₀ - c₁) * t + (d₀ - d₁) * t ^ 2) + u₁ =
        Real.exp ((a - c₁) * t + (b - d₁) * t ^ 2) := fun t ↦ by
      have hexp_ne : Real.exp (c₁ * t + d₁ * t ^ 2) ≠ 0 := (Real.exp_pos _).ne'
      calc u₀ * Real.exp ((c₀ - c₁) * t + (d₀ - d₁) * t ^ 2) + u₁
          = (u₀ * Real.exp (c₀ * t + d₀ * t ^ 2) + u₁ * Real.exp (c₁ * t + d₁ * t ^ 2)) /
              Real.exp (c₁ * t + d₁ * t ^ 2) := by
            rw [add_div, mul_div_assoc, ← Real.exp_sub, mul_div_cancel_right₀ _ hexp_ne]
            congr 3; ring
        _ = Real.exp (a * t + b * t ^ 2) / Real.exp (c₁ * t + d₁ * t ^ 2) := by rw [hfg t]
        _ = Real.exp ((a - c₁) * t + (b - d₁) * t ^ 2) := by
            rw [← Real.exp_sub]; congr 1; ring
    have hlim0 : Tendsto (fun t : ℝ ↦ Real.exp ((c₀ - c₁) * t + (d₀ - d₁) * t ^ 2))
        atTop (nhds 0) :=
      quad_exp_tendsto_atBot (by
        rcases hlt with hd | ⟨hd, hc⟩
        · exact Or.inl (sub_neg.mpr hd)
        · exact Or.inr ⟨sub_eq_zero.mpr hd, sub_neg.mpr hc⟩)
    have hlhs : Tendsto (fun t : ℝ ↦ u₀ * Real.exp ((c₀ - c₁) * t + (d₀ - d₁) * t ^ 2) + u₁)
        atTop (nhds u₁) := by
      simpa using (hlim0.const_mul u₀).add (tendsto_const_nhds (x := u₁))
    have hrhs_lim : Tendsto (fun t : ℝ ↦ Real.exp ((a - c₁) * t + (b - d₁) * t ^ 2))
        atTop (nhds u₁) := hlhs.congr hdiv
    rcases lt_trichotomy (b - d₁) 0 with hbd_neg | hbd_zero | hbd_pos
    · have h0 := quad_exp_tendsto_atBot (p := a - c₁) (Or.inl hbd_neg)
      linarith [tendsto_nhds_unique hrhs_lim h0]
    · rcases lt_trichotomy (a - c₁) 0 with hac_neg | hac_zero | hac_pos
      · have h0 := quad_exp_tendsto_atBot (Or.inr ⟨hbd_zero, hac_neg⟩)
        linarith [tendsto_nhds_unique hrhs_lim h0]
      · have h1 : Tendsto (fun t : ℝ ↦ Real.exp ((a - c₁) * t + (b - d₁) * t ^ 2))
            atTop (nhds 1) := by
          simp only [hac_zero, hbd_zero, zero_mul, add_zero, Real.exp_zero]
          exact tendsto_const_nhds
        linarith [tendsto_nhds_unique hrhs_lim h1]
      · have htop := quad_exp_tendsto_atTop (Or.inr ⟨hbd_zero, hac_pos⟩)
        obtain ⟨t, ht1, ht2⟩ := ((hrhs_lim.eventually (gt_mem_nhds (by linarith : u₁ < 2))).and
          (htop.eventually (eventually_gt_atTop (2 : ℝ)))).exists
        linarith
    · have htop := quad_exp_tendsto_atTop (p := a - c₁) (Or.inl hbd_pos)
      obtain ⟨t, ht1, ht2⟩ := ((hrhs_lim.eventually (gt_mem_nhds (by linarith : u₁ < 2))).and
        (htop.eventually (eventually_gt_atTop (2 : ℝ)))).exists
      linarith
  rcases lt_trichotomy b₀ b₁ with hb_lt | hb_eq | hb_gt
  · exact hord hw₀ hw₁ hw_sum (Or.inl hb_lt) heq
  · have ha_ne : a₀ ≠ a₁ := by
      rcases hab with ha | hb
      · exact ha
      · exact False.elim (hb hb_eq)
    rcases lt_or_gt_of_ne ha_ne with ha_lt | ha_gt
    · exact hord hw₀ hw₁ hw_sum (Or.inr ⟨hb_eq, ha_lt⟩) heq
    · exact hord hw₁ hw₀ (by linarith) (Or.inr ⟨hb_eq.symm, ha_gt⟩) fun t ↦ by
        rw [add_comm]; exact heq t
  · exact hord hw₁ hw₀ (by linarith) (Or.inl hb_gt) fun t ↦ by rw [add_comm]; exact heq t

/-- Non-Gaussianity of the exact forward-KL barycenter of two distinct multivariate Gaussian
distributions (`main.tex:733`): for strictly positive simplex weights on `Fin 2`,
positive-semidefinite covariances `S k`, and distinct component parameters `μ 0 ≠ μ 1 ∨ S 0 ≠ S 1`,
the mixture `∑ k, ENNReal.ofReal (w k) • multivariateGaussian (μ k) (S k)` is not a Gaussian
measure. -/
theorem not_isGaussian_fklGaussianMixture {w : Fin 2 → ℝ} (hw : IsSimplexWeights w)
    (hw0 : 0 < w 0) (hw1 : 0 < w 1) {μ : Fin 2 → EuclideanSpace ℝ ι}
    {S : Fin 2 → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosSemidef) (hne : μ 0 ≠ μ 1 ∨ S 0 ≠ S 1) :
    ¬ IsGaussian (∑ k, ENNReal.ofReal (w k) • multivariateGaussian (μ k) (S k)) := by
  intro hG
  have hw_sum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using (isSimplexWeights_iff.mp hw).2
  have hdir : ∃ θ : EuclideanSpace ℝ ι,
      ⟪θ, μ 0⟫ ≠ ⟪θ, μ 1⟫ ∨ ⟪θ, (S 0).toEuclideanLin θ⟫ ≠ ⟪θ, (S 1).toEuclideanLin θ⟫ := by
    rcases hne with hμ | hS_ne
    · refine ⟨μ 0 - μ 1, Or.inl fun heq ↦ hμ (sub_eq_zero.mp ?_)⟩
      have h0 : ⟪μ 0 - μ 1, μ 0 - μ 1⟫ = 0 := by rw [inner_sub_right, heq, sub_self]
      exact inner_self_eq_zero.mp h0
    · by_contra! hall
      apply hS_ne
      set D : Matrix ι ι ℝ := S 0 - S 1
      have hquad0 : ∀ θ : EuclideanSpace ℝ ι, ⟪θ, D.toEuclideanLin θ⟫ = 0 := fun θ ↦ by
        rw [show D = S 0 - S 1 from rfl, map_sub, LinearMap.sub_apply, inner_sub_right,
          (hall θ).2, sub_self]
      have hHerm : D.IsHermitian := (hS 0).isHermitian.sub (hS 1).isHermitian
      have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
      have hbilin : ∀ u v : EuclideanSpace ℝ ι, ⟪u, D.toEuclideanLin v⟫ = 0 := fun u v ↦ by
        have hpol := hquad0 (u + v)
        have hcomm : ⟪v, D.toEuclideanLin u⟫ = ⟪u, D.toEuclideanLin v⟫ :=
          (real_inner_comm (D.toEuclideanLin u) v).trans (hsym u v)
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, hquad0 u, hquad0 v,
          hcomm] at hpol
        linarith
      ext i j
      have hij := hbilin (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      have hval : ⟪EuclideanSpace.single i (1 : ℝ),
          D.toEuclideanLin (EuclideanSpace.single j 1)⟫ = D i j := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      rw [hval] at hij
      exact sub_eq_zero.mp hij
  obtain ⟨θ, hθ⟩ := hdir
  set mix := ∑ k, ENNReal.ofReal (w k) • multivariateGaussian (μ k) (S k)
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ θ
  have hmap : mix.map L = gaussianReal (mix[L]) (Var[L; mix]).toNNReal :=
    hG.map_eq_gaussianReal L
  have hmgf_eq : ∀ t : ℝ,
      w 0 * Real.exp (⟪θ, μ 0⟫ * t + (2⁻¹ * ⟪θ, (S 0).toEuclideanLin θ⟫) * t ^ 2) +
        w 1 * Real.exp (⟪θ, μ 1⟫ * t + (2⁻¹ * ⟪θ, (S 1).toEuclideanLin θ⟫) * t ^ 2) =
      Real.exp (mix[L] * t + (2⁻¹ * (Var[L; mix]).toNNReal) * t ^ 2) := fun t ↦ by
    have hlhs : mgf (fun x ↦ ⟪θ, x⟫) mix t =
        w 0 * Real.exp (⟪θ, μ 0⟫ * t + (2⁻¹ * ⟪θ, (S 0).toEuclideanLin θ⟫) * t ^ 2) +
          w 1 * Real.exp (⟪θ, μ 1⟫ * t + (2⁻¹ * ⟪θ, (S 1).toEuclideanLin θ⟫) * t ^ 2) := by
      rw [show mix = _ from fklGaussianMixture_eq_tauCeti hw μ S,
        TauCeti.Probability.mgf_inner_multivariateGaussianMixtureMeasure
          (fun k _ ↦ hS k) θ t,
        Fin.sum_univ_two, coe_weights_toStdSimplexNNReal, coe_weights_toStdSimplexNNReal]
      congr 2 <;> congr 1 <;> ring
    have hrhs : mgf (fun x ↦ ⟪θ, x⟫) mix t =
        Real.exp (mix[L] * t + (2⁻¹ * (Var[L; mix]).toNNReal) * t ^ 2) := by
      have hL : (fun x : EuclideanSpace ℝ ι ↦ ⟪θ, x⟫) = L := by ext x; simp [L]
      rw [hL, ← mgf_id_map L.continuous.measurable.aemeasurable, hmap, mgf_id_gaussianReal]
      dsimp only; congr 1; ring
    exact hlhs.symm.trans hrhs
  exact two_exp_quad_ne_exp_quad hw0 hw1 hw_sum
    (hθ.imp (fun h ↦ h) (fun h hmul ↦ h (by linarith))) hmgf_eq

/-- Under the hypotheses of `not_isGaussian_fklGaussianMixture`, the exact forward-KL mixture
barycenter is not equal to `multivariateGaussian m₀ S₀` for any `m₀` and `S₀`. -/
theorem fklGaussianMixture_ne_multivariateGaussian {w : Fin 2 → ℝ} (hw : IsSimplexWeights w)
    (hw0 : 0 < w 0) (hw1 : 0 < w 1) {μ : Fin 2 → EuclideanSpace ℝ ι}
    {S : Fin 2 → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosSemidef) (hne : μ 0 ≠ μ 1 ∨ S 0 ≠ S 1)
    (m₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) :
    (∑ k, ENNReal.ofReal (w k) • multivariateGaussian (μ k) (S k)) ≠
      multivariateGaussian m₀ S₀ := fun heq ↦
  not_isGaussian_fklGaussianMixture hw hw0 hw1 hS hne (heq ▸ inferInstance)

end ForwardKLGaussianApprox

/-! ### 4. Concrete witnesses -/

section Witness

/-- Concrete bivariate witness on `EuclideanSpace ℝ (Fin 2)` with heterogeneous means and
variances jointly exercising reverse-KL mean-field personalization, non-Gaussianity of the exact
forward-KL mixture barycenter, and forward-KL Gaussian moment-projection correlation. -/
theorem exists_bivariate_rkl_and_fkl_witness :
    ∃ (μ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (σ : Fin 2 → Fin 2 → ℝ),
      let pPers := rklPersonalizeGaussian 1 (μ 0) (μ 1) (meanFieldCov (σ 0)) (meanFieldCov (σ 1))
      let pMix := ∑ k, ENNReal.ofReal (![2⁻¹, 2⁻¹] k) •
        multivariateGaussian (μ k) (meanFieldCov (σ k))
      let pFKL := multivariateGaussian (fklApproxMean ![2⁻¹, 2⁻¹] μ)
        (fklApproxCov ![2⁻¹, 2⁻¹] μ (fun k ↦ meanFieldCov (σ k)))
      (∀ k i, 0 < σ k i) ∧
      μ 0 0 ≠ μ 1 0 ∧ μ 0 1 ≠ μ 1 1 ∧ σ 0 ≠ σ 1 ∧
      (pPers ∈ meanFieldFamily (Fin 2) ∧
        IsTwoPointBarycenter klDiv (meanFieldFamily (Fin 2))
          (meanFieldGaussian (μ 0) (σ 0)) (meanFieldGaussian (μ 1) (σ 1))
          (globalWeight 1) (localWeight 1) pPers ∧
        IsProjectionSolution klDiv
          {q : Measure (EuclideanSpace ℝ (Fin 2)) | IsProbabilityMeasure q}
          (multivariateGaussian (μ 0) (meanFieldCov (σ 0)))
          (multivariateGaussian (μ 1) (meanFieldCov (σ 1)))
          (klDiv pPers (multivariateGaussian (μ 1) (meanFieldCov (σ 1)))).toReal pPers) ∧
      (IsDBarycenter fklDiv {q : Measure (EuclideanSpace ℝ (Fin 2)) | IsProbabilityMeasure q}
          (fun k ↦ multivariateGaussian (μ k) (meanFieldCov (σ k))) ![2⁻¹, 2⁻¹] pMix ∧
        ¬ IsGaussian pMix ∧
        (∀ m₀ S₀, pMix ≠ multivariateGaussian m₀ S₀) ∧
        IsDBarycenter fklDiv
          {P : Measure (EuclideanSpace ℝ (Fin 2)) |
            ∃ m S₀, S₀.PosDef ∧ P = multivariateGaussian m S₀}
          (fun k ↦ multivariateGaussian (μ k) (meanFieldCov (σ k))) ![2⁻¹, 2⁻¹] pFKL ∧
        pFKL ∉ meanFieldFamily (Fin 2) ∧
        ¬ IndepFun (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
          (fun x (l : {l : Fin 2 // l ≠ 1}) ↦ x l.1) pFKL) := by
  let μ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 2]]
  let σ : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![2, 1]]
  have hσ : ∀ k i, 0 < σ k i := fun k i ↦ by fin_cases k <;> fin_cases i <;> norm_num [σ]
  have hμ0 : μ 0 0 ≠ μ 1 0 := by norm_num [μ]
  have hμ1 : μ 0 1 ≠ μ 1 1 := by norm_num [μ]
  have hμ_ne : μ 0 ≠ μ 1 := fun h ↦ hμ0 (congrArg (fun v ↦ v 0) h)
  have hσ_ne : σ 0 ≠ σ 1 := fun h ↦ by have h0 := congrFun h 0; norm_num [σ] at h0
  have hw : IsSimplexWeights (![2⁻¹, 2⁻¹] : Fin 2 → ℝ) := by
    rw [isSimplexWeights_iff]; refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two]; norm_num
  have hS : ∀ k, (meanFieldCov (σ k)).PosDef := fun k ↦ posDef_meanFieldCov fun i ↦ (hσ k i).ne'
  refine ⟨μ, σ, hσ, hμ0, hμ1, hσ_ne, ?_, ?_⟩
  · exact ⟨rklPersonalizeGaussian_mem_meanFieldFamily zero_le_one (μ 0) (μ 1) (hσ 0) (hσ 1),
      (isTwoPointBarycenter_rklPersonalizeGaussian_meanFieldFamily_iff zero_le_one (μ 0) (μ 1)
        (hσ 0) (hσ 1)).mpr rfl,
      (isProjectionSolution_rklPersonalizeGaussian_prob_iff zero_le_one (μ 0) (μ 1)
        (hS 0) (hS 1)).mpr rfl⟩
  · exact ⟨(isDBarycenter_fklDiv_prob_iff hw _).mpr rfl,
      not_isGaussian_fklGaussianMixture hw (by norm_num) (by norm_num)
        (fun k ↦ (hS k).posSemidef) (Or.inl hμ_ne),
      fklGaussianMixture_ne_multivariateGaussian hw (by norm_num) (by norm_num)
        (fun k ↦ (hS k).posSemidef) (Or.inl hμ_ne),
      (isDBarycenter_fklDiv_nondegGaussian_iff hw μ hS).mpr rfl,
      fklApproxGaussian_notMem_meanFieldFamily hw (by norm_num) (by norm_num) hσ
        (by decide : (0 : Fin 2) ≠ 1) hμ0 hμ1,
      not_indepFun_fklApproxGaussian hw (by norm_num) (by norm_num) hσ
        (by decide : (0 : Fin 2) ≠ 1) hμ0 hμ1⟩

/-- Concrete non-degenerate Bernoulli exponential-family witness on `Bool` jointly exercising
`isProbabilityMeasure_logOpinionPool_of_prob`, `logOpinionPool_expFamily`,
`isDBarycenter_expFamily_prob_iff`, `barycenterObj_klDiv_eq_add_logOpinionPool`, and
`isDBarycenter_logOpinionPool_prob_iff`. -/
theorem exists_expFamily_logOpinionPool_witness :
    ∃ (w : Fin 2 → ℝ) (h : Bool → ℝ) (T : Bool → ℝ) (A : ℝ → ℝ) (η : Fin 2 → ℝ),
      let f : Fin 2 → Bool → ℝ := fun k ↦ expFamilyDensity h T A (η k)
      let p : Fin 2 → Measure Bool := fun k ↦
        Measure.count.withDensity fun b ↦ ENNReal.ofReal (f k b)
      let pStar : Measure Bool :=
        Measure.count.withDensity fun b ↦
          ENNReal.ofReal (expFamilyDensity h T A (∑ k, w k • η k) b)
      IsSimplexWeights w ∧ 0 < w 0 ∧ 0 < w 1 ∧ η 0 ≠ η 1 ∧
      (∀ b, 0 < h b) ∧ (∀ k, IsProbabilityMeasure (p k)) ∧
      IsProbabilityMeasure (logOpinionPool Measure.count w f) ∧
      logOpinionPool Measure.count w f = pStar ∧
      IsDBarycenter klDiv {q' : Measure Bool | IsProbabilityMeasure q'} p w pStar ∧
      (∀ (q : Measure Bool) [IsProbabilityMeasure q],
        barycenterObj klDiv p w q = klDiv q pStar + barycenterObj klDiv p w pStar) ∧
      (∀ q : Measure Bool,
        IsDBarycenter klDiv {q' : Measure Bool | IsProbabilityMeasure q'} p w q ↔
          q = pStar) := by
  let w : Fin 2 → ℝ := ![2⁻¹, 2⁻¹]
  let h : Bool → ℝ := fun _ ↦ 1
  let T : Bool → ℝ := fun b ↦ if b then 1 else 0
  let A : ℝ → ℝ := fun c ↦ Real.log (1 + Real.exp c)
  let η : Fin 2 → ℝ := ![0, Real.log 3]
  have hw : IsSimplexWeights w := by
    rw [isSimplexWeights_iff]; refine ⟨fun i ↦ by fin_cases i <;> norm_num [w], ?_⟩
    rw [Fin.sum_univ_two]; norm_num [w]
  have hη_ne : η 0 ≠ η 1 := by
    intro h01
    have hlog : Real.log 3 = 0 := by simpa [η] using h01.symm
    have hexp : Real.exp (Real.log 3) = Real.exp 0 := congrArg Real.exp hlog
    rw [Real.exp_log (by norm_num), Real.exp_zero] at hexp
    norm_num at hexp
  have hhpos : ∀ b, 0 < h b := fun _ ↦ zero_lt_one
  have hnorm : ∀ c : ℝ, ∫⁻ b : Bool, ENNReal.ofReal (expFamilyDensity h T A c b) ∂Measure.count =
      1 := by
    intro c
    have hden : 0 < 1 + Real.exp c := by positivity
    have hsum1 : expFamilyDensity h T A c true + expFamilyDensity h T A c false = 1 := by
      simp only [expFamilyDensity_apply, h, T, A, Bool.false_eq_true, ↓reduceIte,
        RCLike.inner_apply, conj_trivial, one_mul, Real.exp_sub, Real.exp_log hden]
      field_simp [hden.ne']
      simp
      ring
    have hnonneg : ∀ b, 0 ≤ expFamilyDensity h T A c b := fun b ↦
      mul_nonneg zero_le_one (Real.exp_pos _).le
    rw [lintegral_fintype]
    simp only [Measure.count_singleton, mul_one, Fintype.sum_bool]
    rw [← ENNReal.ofReal_add (hnonneg true) (hnonneg false), hsum1, ENNReal.ofReal_one]
  have hp_prob : ∀ k,
      IsProbabilityMeasure (Measure.count.withDensity fun b ↦
        ENNReal.ofReal (expFamilyDensity h T A (η k) b)) := fun k ↦
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hnorm (η k)⟩
  have hZ_exp : ∫⁻ b,
      ENNReal.ofReal (expFamilyDensity h T A (∑ k, w k • η k) b) ∂Measure.count = 1 :=
    hnorm _
  have hfm : ∀ k, Measurable (expFamilyDensity h T A (η k)) := fun _ ↦ Measurable.of_discrete
  have hfpos : ∀ k b, 0 < expFamilyDensity h T A (η k) b := fun _ _ ↦
    mul_pos zero_lt_one (Real.exp_pos _)
  have hpool := logOpinionPool_expFamily Measure.count hw hhpos T A η hZ_exp
  refine ⟨w, h, T, A, η, hw, by norm_num [w], by norm_num [w], hη_ne, hhpos, hp_prob,
    isProbabilityMeasure_logOpinionPool_of_prob hw hfm hfpos hp_prob, hpool,
    (isDBarycenter_expFamily_prob_iff hw Measurable.of_discrete hhpos Measurable.of_discrete
      A η hp_prob hZ_exp).mpr rfl, ?_, ?_⟩
  · intro q _
    rw [← hpool]
    exact barycenterObj_klDiv_eq_add_logOpinionPool hw hfm hfpos hp_prob
  · intro q
    rw [← hpool]
    exact isDBarycenter_logOpinionPool_prob_iff hw hfm hfpos hp_prob

end Witness

end Papers.arxiv_2509_10132

end
