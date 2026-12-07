module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Diaconu, "Moment Inequalities for
   Suprema of Gaussian Random Processes", arXiv:2504.12478, https://arxiv.org/abs/2504.12478.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2504_12478.GaussianCorrelation

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.CovarianceBilin
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Bivariate Gaussian Ratio Integral Bounds

This module formalizes Lemma 3 (`\label{lemmaint2}`, `\eqref{bdint}`, `\eqref{bdint2}`,
`\eqref{cdef1}`) of Subsection 2.2 of Simona Diaconu, *Moment Inequalities for
Suprema of Gaussian Random Processes* (`arXiv:2504.12478v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_12478.bivariateMaxMinConst`,
  `Papers.arxiv_2504_12478.bivariate_gaussian_max_min_bounds`,
  `Papers.arxiv_2504_12478.exists_const_bivariate_gaussian_max_min_bounds`, and
  `Papers.arxiv_2504_12478.bivariate_gaussian_linear_stdGaussian_bounds`: explicit `O(1 / p)` and
  `O(1 / (p (p - 1)))` expectation bounds for powers of `min(|X₁|, |Y₁|) / max(|X₁|, |Y₁|)` of
  non-collinear centered bivariate Gaussian random variables, together with almost-sure positivity
  and distinctness of `|X₁|` and `|Y₁|`.

## Source correspondence

* Subsection 2.2, `\eqref{bdint}`, `\eqref{bdint2}`, and `\eqref{cdef1}`:
  `bivariateMaxMinConst`, `bivariate_gaussian_max_min_bounds`,
  `exists_const_bivariate_gaussian_max_min_bounds`,
  `bivariate_gaussian_linear_stdGaussian_bounds`.

## Formalization Notes

* None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Topology Matrix NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2504_12478

/-! ### 1. Bivariate Gaussian Ratio Integral Bounds -/

/-- Explicit universal positive constant `C(m) = (2 * 8 ^ (m / 2) / π) * Gamma (m / 2)` for the
bivariate Gaussian max/min moment estimates. -/
def bivariateMaxMinConst (m : ℝ) : ℝ :=
  (2 * (8 : ℝ) ^ (m / 2) / Real.pi) * Real.Gamma (m / 2)

/-- Definitional unfolding of `bivariateMaxMinConst`. -/
theorem bivariateMaxMinConst_def (m : ℝ) :
    bivariateMaxMinConst m = (2 * (8 : ℝ) ^ (m / 2) / Real.pi) * Real.Gamma (m / 2) := by rfl

/-- `bivariateMaxMinConst m > 0` for all `m > 0`. -/
theorem bivariateMaxMinConst_pos {m : ℝ} (hm : 0 < m) : 0 < bivariateMaxMinConst m := by
  rw [bivariateMaxMinConst_def]
  have hm2 : 0 < m / 2 := half_pos hm
  exact mul_pos
    (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) Real.pi_pos)
    (Real.Gamma_pos_of_pos hm2)

/-- Core 1D slice integral bound: for `x > 0` and `q ≥ 0`,
`∫ y, indicator {y | |a + y| ≤ x} (fun y ↦ (|a + y| / x) ^ q) y ≤ 2 * x / (q + 1)` and the slice
integrand is Lebesgue integrable. -/
private lemma integral_indicator_abs_add_le_div_rpow
    (a : ℝ) {x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q) :
    Integrable (fun y : ℝ ↦ {y : ℝ | |a + y| ≤ x}.indicator (fun y ↦ (|a + y| / x) ^ q) y)
        volume ∧
      (∫ y : ℝ, {y : ℝ | |a + y| ≤ x}.indicator (fun y ↦ (|a + y| / x) ^ q) y) ≤
        2 * x / (q + 1) := by
  -- Note `{y | |a + y| ≤ x} = Icc (-x - a) (x - a)`!
  have hset : {y : ℝ | |a + y| ≤ x} = Set.Icc (-x - a) (x - a) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]; constructor <;> intro h <;>
      constructor <;> linarith
  have hcont_y : ContinuousOn (fun y : ℝ ↦ (|a + y| / x) ^ q) (Set.Icc (-x - a) (x - a)) :=
    ((continuous_const.add continuous_id).abs.div_const x).continuousOn.rpow_const
      fun _ _ ↦ Or.inr hq
  have hint : Integrable
      (fun y : ℝ ↦ {y : ℝ | |a + y| ≤ x}.indicator (fun y ↦ (|a + y| / x) ^ q) y) volume := by
    rw [hset, integrable_indicator_iff measurableSet_Icc]
    exact hcont_y.integrableOn_Icc
  refine ⟨hint, ?_⟩
  have hshift : (∫ y : ℝ, {y : ℝ | |a + y| ≤ x}.indicator (fun y ↦ (|a + y| / x) ^ q) y) =
      ∫ u : ℝ, (Set.Icc (-x) x).indicator (fun u ↦ (|u| / x) ^ q) u := by
    have h := integral_add_left_eq_self (μ := volume)
      (fun u : ℝ ↦ (Set.Icc (-x) x).indicator (fun u ↦ (|u| / x) ^ q) u) a
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hmem : |a + y| ≤ x ↔ a + y ∈ Set.Icc (-x) x := by rw [Set.mem_Icc, abs_le]
    by_cases hy : |a + y| ≤ x
    · have hy1 : y ∈ {z : ℝ | |a + z| ≤ x} := hy
      rw [Set.indicator_of_mem hy1, Set.indicator_of_mem (hmem.mp hy)]
    · have hy1 : y ∉ {z : ℝ | |a + z| ≤ x} := hy
      rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem (fun h' ↦ hy (hmem.mpr h'))]
  rw [hshift]
  have hscale : (∫ u : ℝ, (Set.Icc (-x) x).indicator (fun u ↦ (|u| / x) ^ q) u) =
      x * ∫ t : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ |t| ^ q) t := by
    have hc := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ |t| ^ q) t) x⁻¹
    rw [inv_inv, abs_of_pos hx, smul_eq_mul] at hc
    rw [← hc]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    have hcond : u ∈ Set.Icc (-x) x ↔ x⁻¹ * u ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, Set.mem_Icc, ← abs_le, ← abs_le, abs_mul, abs_inv, abs_of_pos hx,
        inv_mul_le_iff₀ hx, mul_one]
    by_cases hu : u ∈ Set.Icc (-x) x
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hcond.mp hu), abs_mul, abs_inv,
        abs_of_pos hx, div_eq_inv_mul]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h' ↦ hu (hcond.mpr h'))]
  rw [hscale, integral_indicator measurableSet_Icc]
  have hcont : ContinuousOn (fun t : ℝ ↦ |t| ^ q) (Set.Icc (-1 : ℝ) 1) :=
    continuous_abs.continuousOn.rpow_const fun _ _ ↦ Or.inr hq
  have hint_neg0 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ q) volume (-1) 0 :=
    (hcont.mono (Set.Icc_subset_Icc_right zero_le_one)).intervalIntegrable_of_Icc (by norm_num)
  have hint_01 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ q) volume 0 1 :=
    (hcont.mono (Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc zero_le_one
  have hIcc_eq : ∫ t in Set.Icc (-1 : ℝ) 1, |t| ^ q = ∫ t in (-1 : ℝ)..1, |t| ^ q := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]
  have hsplit : (∫ t in (-1 : ℝ)..1, |t| ^ q) =
      (∫ t in (-1 : ℝ)..0, |t| ^ q) + ∫ t in (0 : ℝ)..1, |t| ^ q :=
    (intervalIntegral.integral_add_adjacent_intervals hint_neg0 hint_01).symm
  have hneg : (∫ t in (-1 : ℝ)..0, |t| ^ q) = ∫ t in (0 : ℝ)..1, |t| ^ q := by
    have hcomp := intervalIntegral.integral_comp_neg (fun t : ℝ ↦ |t| ^ q) (a := (0 : ℝ)) (b := 1)
    simpa only [abs_neg, neg_zero] using hcomp.symm
  have hpos_int : (∫ t in (0 : ℝ)..1, |t| ^ q) = 1 / (q + 1) := by
    have hcongr : ∫ t in (0 : ℝ)..1, |t| ^ q = ∫ t in (0 : ℝ)..1, t ^ q :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [abs_of_nonneg ht.1]
    rw [hcongr, integral_rpow (Or.inl (by linarith)), Real.one_rpow,
      Real.zero_rpow (by positivity), sub_zero]
  rw [hIcc_eq, hsplit, hneg, hpos_int]
  exact le_of_eq (by ring)

/-- Second 1D slice integral bound: for `x > 0` and `p > 1`, the indicator integral of
`(|a + y| / x) ^ (p - 2) * (1 - |a + y| / x)` on `|a + y| ≤ x` is at most `2 * x / (p * (p - 1))`
and the slice integrand is Lebesgue integrable. -/
private lemma integral_indicator_abs_add_le_div_rpow_sub
    (a : ℝ) {x p : ℝ} (hx : 0 < x) (hp : 1 < p) :
    Integrable (fun y : ℝ ↦ {y : ℝ | |a + y| ≤ x}.indicator
        (fun y ↦ (|a + y| / x) ^ (p - 2) * (1 - |a + y| / x)) y) volume ∧
      (∫ y : ℝ, {y : ℝ | |a + y| ≤ x}.indicator
          (fun y ↦ (|a + y| / x) ^ (p - 2) * (1 - |a + y| / x)) y) ≤
        2 * x / (p * (p - 1)) := by
  have hp2 : -1 < p - 2 := by linarith
  have hp1 : -1 < p - 1 := by linarith
  have hint_pos1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (p - 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp2
  have hint_pos2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (p - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp1
  have hae_pos : ∀ᵐ t ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)),
      t ^ (p - 2) - t ^ (p - 1) = |t| ^ (p - 2) * (1 - |t|) := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_pos : 0 < t := ht.1
    rw [abs_of_pos ht_pos, mul_sub, mul_one, ← Real.rpow_add_one ht_pos.ne']
    ring_nf
  have hint_01 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ (p - 2) * (1 - |t|)) volume 0 1 :=
    (hint_pos1.sub hint_pos2).congr_ae hae_pos
  have hint_Icc_t : Integrable
      (fun t : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ |t| ^ (p - 2) * (1 - |t|)) t)
      volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    have hIoc_01 : IntegrableOn (fun t : ℝ ↦ |t| ^ (p - 2) * (1 - |t|)) (Ioc 0 1) volume := by
      rw [← Set.uIoc_of_le zero_le_one]
      exact intervalIntegrable_iff.mp hint_01
    have hIio_0 : IntegrableOn (fun t : ℝ ↦ |t| ^ (p - 2) * (1 - |t|)) (Icc (-1) 0) volume := by
      have hIco : IntegrableOn (fun t : ℝ ↦ |t| ^ (p - 2) * (1 - |t|)) (Ico (-1) 0) volume := by
        have hpre : Neg.neg ⁻¹' Ico (-1 : ℝ) 0 = Ioc 0 1 := by
          ext t; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]; constructor <;>
            intro h <;> constructor <;> linarith
        have hcomp : IntegrableOn
            ((fun t : ℝ ↦ |t| ^ (p - 2) * (1 - |t|)) ∘ Neg.neg) (Neg.neg ⁻¹' Ico (-1 : ℝ) 0)
            volume := by
          rw [hpre]
          exact hIoc_01.congr_fun (fun t _ ↦ by simp) measurableSet_Ioc
        exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
          measurableEmbedding_neg).mp hcomp
      exact hIco.congr_set_ae Ico_ae_eq_Icc.symm
    have hunion : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1) 0 ∪ Set.Ioc 0 1 :=
      (Set.Icc_union_Ioc_eq_Icc (by norm_num) zero_le_one).symm
    rw [hunion]
    exact hIio_0.union hIoc_01
  have hint_y : Integrable (fun y : ℝ ↦ {y : ℝ | |a + y| ≤ x}.indicator
      (fun y ↦ (|a + y| / x) ^ (p - 2) * (1 - |a + y| / x)) y) volume := by
    have hscale_int : Integrable (fun u : ℝ ↦
        (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ |t| ^ (p - 2) * (1 - |t|)) (x⁻¹ * u)) volume :=
      (integrable_comp_smul_iff (μ := volume) _ (inv_ne_zero hx.ne')).mpr hint_Icc_t
    have hshift_int : Integrable (fun y : ℝ ↦
        (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ |t| ^ (p - 2) * (1 - |t|)) (x⁻¹ * (a + y)))
        volume := hscale_int.comp_add_left a
    refine hshift_int.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hcond : |a + y| ≤ x ↔ x⁻¹ * (a + y) ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, ← abs_le, abs_mul, abs_inv, abs_of_pos hx, inv_mul_le_iff₀ hx, mul_one]
    by_cases hy : |a + y| ≤ x
    · have hy1 : y ∈ {z : ℝ | |a + z| ≤ x} := hy
      rw [Set.indicator_of_mem (hcond.mp hy), Set.indicator_of_mem hy1, abs_mul, abs_inv,
        abs_of_pos hx, div_eq_inv_mul]
    · have hy1 : y ∉ {z : ℝ | |a + z| ≤ x} := hy
      rw [Set.indicator_of_notMem (fun h' ↦ hy (hcond.mpr h')), Set.indicator_of_notMem hy1]
  refine ⟨hint_y, ?_⟩
  have hshift : (∫ y : ℝ, {y : ℝ | |a + y| ≤ x}.indicator
        (fun y ↦ (|a + y| / x) ^ (p - 2) * (1 - |a + y| / x)) y) =
      ∫ u : ℝ, (Set.Icc (-x) x).indicator
        (fun u ↦ (|u| / x) ^ (p - 2) * (1 - |u| / x)) u := by
    have h := integral_add_left_eq_self (μ := volume)
      (fun u : ℝ ↦ (Set.Icc (-x) x).indicator
        (fun u ↦ (|u| / x) ^ (p - 2) * (1 - |u| / x)) u) a
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hmem : |a + y| ≤ x ↔ a + y ∈ Set.Icc (-x) x := by rw [Set.mem_Icc, abs_le]
    by_cases hy : |a + y| ≤ x
    · have hy1 : y ∈ {z : ℝ | |a + z| ≤ x} := hy
      rw [Set.indicator_of_mem hy1, Set.indicator_of_mem (hmem.mp hy)]
    · have hy1 : y ∉ {z : ℝ | |a + z| ≤ x} := hy
      rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem (fun h' ↦ hy (hmem.mpr h'))]
  rw [hshift]
  have hscale : (∫ u : ℝ, (Set.Icc (-x) x).indicator
        (fun u ↦ (|u| / x) ^ (p - 2) * (1 - |u| / x)) u) =
      x * ∫ t : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ |t| ^ (p - 2) * (1 - |t|)) t := by
    have hc := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ |t| ^ (p - 2) * (1 - |t|)) t) x⁻¹
    rw [inv_inv, abs_of_pos hx, smul_eq_mul] at hc
    rw [← hc]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    have hcond : u ∈ Set.Icc (-x) x ↔ x⁻¹ * u ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, Set.mem_Icc, ← abs_le, ← abs_le, abs_mul, abs_inv, abs_of_pos hx,
        inv_mul_le_iff₀ hx, mul_one]
    by_cases hu : u ∈ Set.Icc (-x) x
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hcond.mp hu), abs_mul, abs_inv,
        abs_of_pos hx, div_eq_inv_mul]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h' ↦ hu (hcond.mpr h'))]
  rw [hscale, integral_indicator measurableSet_Icc]
  have hint_neg0' : IntervalIntegrable (fun t : ℝ ↦ |t| ^ (p - 2) * (1 - |t|)) volume (-1) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact ((integrable_indicator_iff measurableSet_Icc).mp hint_Icc_t).mono_set
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right zero_le_one))
  have hIcc_eq : (∫ t in Set.Icc (-1 : ℝ) 1, |t| ^ (p - 2) * (1 - |t|)) =
      ∫ t in (-1 : ℝ)..1, |t| ^ (p - 2) * (1 - |t|) := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]
  have hsplit : (∫ t in (-1 : ℝ)..1, |t| ^ (p - 2) * (1 - |t|)) =
      (∫ t in (-1 : ℝ)..0, |t| ^ (p - 2) * (1 - |t|)) +
        ∫ t in (0 : ℝ)..1, |t| ^ (p - 2) * (1 - |t|) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_neg0' hint_01).symm
  have hneg : (∫ t in (-1 : ℝ)..0, |t| ^ (p - 2) * (1 - |t|)) =
      ∫ t in (0 : ℝ)..1, |t| ^ (p - 2) * (1 - |t|) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun t : ℝ ↦ |t| ^ (p - 2) * (1 - |t|)) (a := (0 : ℝ)) (b := 1)
    simpa only [abs_neg, neg_zero] using hcomp.symm
  have h01_val : (∫ t in (0 : ℝ)..1, |t| ^ (p - 2) * (1 - |t|)) = 1 / (p * (p - 1)) := by
    have hae_congr : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        |t| ^ (p - 2) * (1 - |t|) = t ^ (p - 2) - t ^ (p - 1) := by
      filter_upwards with t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_pos : 0 < t := ht.1
      rw [abs_of_pos ht_pos, mul_sub, mul_one, ← Real.rpow_add_one ht_pos.ne']
      ring_nf
    rw [intervalIntegral.integral_congr_ae hae_congr,
      intervalIntegral.integral_sub hint_pos1 hint_pos2,
      integral_rpow (Or.inl hp2), integral_rpow (Or.inl hp1)]
    have h1 : p - 2 + 1 = p - 1 := by ring
    have h2 : p - 1 + 1 = p := by ring
    rw [h1, h2, Real.one_rpow, Real.one_rpow,
      Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    have hp_ne : p ≠ 0 := by linarith
    have hp1_ne : p - 1 ≠ 0 := by linarith
    field_simp [hp_ne, hp1_ne]
    ring
  rw [hIcc_eq, hsplit, hneg, h01_val]
  exact le_of_eq (by ring)

/-- Half-line Gaussian moment identity: for `c > 0` and `m > 0`,
`∫ x in Ioi 0, x ^ (m - 1) * exp (-c * x ^ 2) = (1 / 2) * c ^ (-m / 2) * Gamma (m / 2)`. -/
private lemma integral_Ioi_rpow_sub_one_mul_exp_neg_mul_sq {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    (∫ x in Ioi (0 : ℝ), x ^ (m - 1) * Real.exp (-c * x ^ 2)) =
      (1 / 2) * c ^ (-m / 2) * Real.Gamma (m / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow two_pos (q := m - 1) (by linarith) hc
  have hcongr : (∫ x in Ioi (0 : ℝ), x ^ (m - 1) * Real.exp (-c * x ^ 2)) =
      ∫ x in Ioi (0 : ℝ), x ^ (m - 1) * Real.exp (-c * x ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Real.rpow_two]
  rw [hcongr, h]
  have he1 : -(m - 1 + 1) / 2 = -m / 2 := by ring
  have he2 : (m - 1 + 1) / 2 = m / 2 := by ring
  rw [he1, he2]; ring

/-- Full-line absolute Gaussian moment identity: for `c > 0` and `m > 0`,
`∫ x : ℝ, |x| ^ (m - 1) * exp (-c * x ^ 2) = c ^ (-m / 2) * Gamma (m / 2)`. -/
private lemma integral_abs_rpow_sub_one_mul_exp_neg_mul_sq {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    Integrable (fun x : ℝ ↦ |x| ^ (m - 1) * Real.exp (-c * x ^ 2)) volume ∧
      (∫ x : ℝ, |x| ^ (m - 1) * Real.exp (-c * x ^ 2)) =
        c ^ (-m / 2) * Real.Gamma (m / 2) := by
  let g : ℝ → ℝ := fun x ↦ |x| ^ (m - 1) * Real.exp (-c * x ^ 2)
  have hIoi_eq : (∫ x in Ioi (0 : ℝ), g x) = (1 / 2) * c ^ (-m / 2) * Real.Gamma (m / 2) := by
    rw [← integral_Ioi_rpow_sub_one_mul_exp_neg_mul_sq hc hm]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      dsimp only [g]; rw [abs_of_pos hx]
  have hpos_val : 0 < (1 / 2) * c ^ (-m / 2) * Real.Gamma (m / 2) :=
    mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hc _))
      (Real.Gamma_pos_of_pos (half_pos hm))
  have hint_Ioi : IntegrableOn g (Ioi 0) volume := by
    by_contra hnot
    have hzero : ∫ x in Ioi (0 : ℝ), g x = 0 := integral_undef hnot
    linarith
  have hint_Iic : IntegrableOn g (Iic 0) volume := by
    have hint_Iio : IntegrableOn g (Iio 0) volume := by
      have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
      have hcomp : IntegrableOn (g ∘ Neg.neg) (Neg.neg ⁻¹' Iio (0 : ℝ)) volume := by
        rw [hpre]
        exact hint_Ioi.congr_fun (fun x _ ↦ by simp [g]) measurableSet_Ioi
      exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        measurableEmbedding_neg).mp hcomp
    exact hint_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  have hint : Integrable g volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_Iic.union hint_Ioi
  refine ⟨hint, ?_⟩
  have huniv : ∫ x : ℝ, g x = ∫ x in Set.univ, g x := setIntegral_univ.symm
  rw [huniv, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Iic hint_Ioi]
  have hIic_eq : ∫ x in Iic (0 : ℝ), g x = ∫ x in Ioi (0 : ℝ), g x := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic]
    have hneg := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      measurableEmbedding_neg g (Iio 0)
    have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
    rw [← hneg, hpre]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp [g]
  rw [hIic_eq, hIoi_eq]
  ring

/-- Shear measure-preserving map `(x, y) ↦ (x, c * x + y)` on `ℝ × ℝ` with Lebesgue measure. -/
private lemma measurePreserving_shear_volume (c : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, c * p.1 + p.2))
      (volume.prod volume) (volume.prod volume) := by
  refine MeasurePreserving.skew_product (g := fun x y : ℝ ↦ c * x + y)
    (MeasurePreserving.id (volume : Measure ℝ))
    ((measurable_const.mul measurable_fst).add measurable_snd)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  exact map_add_left_eq_self (volume : Measure ℝ) (c * x)

private lemma measurableEmbedding_shear (c : ℝ) :
    MeasurableEmbedding (fun p : ℝ × ℝ ↦ (p.1, c * p.1 + p.2)) := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.1, c * p.1 + p.2)
      invFun := fun q ↦ (q.1, q.2 - c * q.1)
      left_inv := fun ⟨x, y⟩ ↦ by simp
      right_inv := fun ⟨x, z⟩ ↦ by simp
      measurable_toFun := measurable_fst.prodMk
        ((measurable_const.mul measurable_fst).add measurable_snd)
      measurable_invFun := measurable_fst.prodMk
        (measurable_snd.sub (measurable_const.mul measurable_fst)) }
  exact e.measurableEmbedding

/-- Quadratic exponent lower bound `(c₁ x² + c₂ y²) ≥ c₃ (c x + y)²` for
`c₃ = if c = 0 then c₂ / 4 else (1 / 4) * min (c₁ / c²) c₂`. -/
private lemma exp_quad_lower_bound {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (c x y : ℝ) :
    let c₃ := if c = 0 then c₂ / 4 else (1 / 4) * min (c₁ / c ^ 2) c₂
    0 < c₃ ∧ c₃ * (c * x + y) ^ 2 ≤ c₁ * x ^ 2 + c₂ * y ^ 2 := by
  intro c₃
  by_cases hc : c = 0
  · dsimp only [c₃]
    rw [ite_eq_left hc]
    refine ⟨by positivity, ?_⟩
    subst hc
    have h1 : 0 ≤ c₁ * x ^ 2 := mul_nonneg hc₁.le (sq_nonneg x)
    have h2 : 0 ≤ (3 / 4) * c₂ * y ^ 2 := by positivity
    linarith
  · dsimp only [c₃]
    rw [ite_eq_right hc]
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hm_pos : 0 < min (c₁ / c ^ 2) c₂ := lt_min (div_pos hc₁ hc2_pos) hc₂
    refine ⟨by positivity, ?_⟩
    set μ := min (c₁ / c ^ 2) c₂
    have hμ1 : μ * c ^ 2 ≤ c₁ := by
      have hle : μ ≤ c₁ / c ^ 2 := min_le_left _ _
      rwa [le_div_iff₀ hc2_pos] at hle
    have hμ2 : μ ≤ c₂ := min_le_right _ _
    calc
      (1 / 4) * μ * (c * x + y) ^ 2
          ≤ (1 / 2) * μ * ((c * x) ^ 2 + y ^ 2) := by
            have hsq : 0 ≤ (c * x - y) ^ 2 := sq_nonneg _
            have hmu_nn : 0 ≤ μ := hm_pos.le
            nlinarith
      _ ≤ μ * (c ^ 2 * x ^ 2) + μ * y ^ 2 := by
            have hmu_nn : 0 ≤ μ := hm_pos.le
            have hx2 : 0 ≤ (c * x) ^ 2 := sq_nonneg _
            have hy2 : 0 ≤ y ^ 2 := sq_nonneg _
            nlinarith
      _ = (μ * c ^ 2) * x ^ 2 + μ * y ^ 2 := by ring
      _ ≤ c₁ * x ^ 2 + c₂ * y ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hμ1 (sq_nonneg x))
              (mul_le_mul_of_nonneg_right hμ2 (sq_nonneg y))

/-- Planar Gaussian integral bound for both kernels of `\label{lemmaint2}` via Fubini and the
shear map `(x, y) ↦ (x, c x + y)`. -/
private lemma planar_gaussian_max_min_bounds {c₁ c₂ m p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm : 0 < m) (hp : 1 < p) (c : ℝ) :
    let c₃ := if c = 0 then c₂ / 4 else (1 / 4) * min (c₁ / c ^ 2) c₂
    let K₁ : ℝ × ℝ → ℝ := fun q ↦
      (max |q.1| |c * q.1 + q.2|) ^ (m - 2) *
        (min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|) ^ (p - 1) *
        Real.exp (-c₁ * q.1 ^ 2 - c₂ * q.2 ^ 2)
    let K₂ : ℝ × ℝ → ℝ := fun q ↦
      (max |q.1| |c * q.1 + q.2|) ^ (m - 2) *
        (min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|) ^ (p - 2) *
        (1 - min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|) *
        Real.exp (-c₁ * q.1 ^ 2 - c₂ * q.2 ^ 2)
    Integrable K₁ (volume.prod volume) ∧
      (∫ q, K₁ q ∂(volume.prod volume)) ≤
        (2 * Real.Gamma (m / 2) / p) * (c₁ ^ (-m / 2) + c₃ ^ (-m / 2)) ∧
      Integrable K₂ (volume.prod volume) ∧
      (∫ q, K₂ q ∂(volume.prod volume)) ≤
        (2 * Real.Gamma (m / 2) / (p * (p - 1))) * (c₁ ^ (-m / 2) + c₃ ^ (-m / 2)) := by
  intro c₃ K₁ K₂
  have hc₃ : 0 < c₃ := (exp_quad_lower_bound hc₁ hc₂ c 0 0).1
  obtain ⟨hg₁_int, hg₁_eq⟩ := integral_abs_rpow_sub_one_mul_exp_neg_mul_sq hc₁ hm
  obtain ⟨hg₃_int, hg₃_eq⟩ := integral_abs_rpow_sub_one_mul_exp_neg_mul_sq hc₃ hm
  have hunified (ψ : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
      (hψ_meas : Measurable ψ)
      (hψ_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ t)
      (hψ_slice : ∀ (a x : ℝ), 0 < x →
        Integrable (fun y : ℝ ↦ {y : ℝ | |a + y| ≤ x}.indicator (fun y ↦ ψ (|a + y| / x)) y)
            volume ∧
          (∫ y : ℝ, {y : ℝ | |a + y| ≤ x}.indicator (fun y ↦ ψ (|a + y| / x)) y) ≤ B * x) :
      let K : ℝ × ℝ → ℝ := fun q ↦
        (max |q.1| |c * q.1 + q.2|) ^ (m - 2) *
          ψ (min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|) *
          Real.exp (-c₁ * q.1 ^ 2 - c₂ * q.2 ^ 2)
      Integrable K (volume.prod volume) ∧
        (∫ q, K q ∂(volume.prod volume)) ≤
          B * Real.Gamma (m / 2) * (c₁ ^ (-m / 2) + c₃ ^ (-m / 2)) := by
    intro K
    have hm_x : Measurable fun q : ℝ × ℝ ↦ |q.1| :=
      continuous_abs.measurable.comp measurable_fst
    have hm_y : Measurable fun q : ℝ × ℝ ↦ |q.2| :=
      continuous_abs.measurable.comp measurable_snd
    have hm_z : Measurable fun q : ℝ × ℝ ↦ |c * q.1 + q.2| :=
      continuous_abs.measurable.comp ((measurable_const.mul measurable_fst).add measurable_snd)
    have hm_exp1 : Measurable fun q : ℝ × ℝ ↦ Real.exp (-c₁ * q.1 ^ 2) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_fst.pow_const (2 : ℕ)))
    have hm_exp3 : Measurable fun p : ℝ × ℝ ↦ Real.exp (-c₃ * p.1 ^ 2) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_fst.pow_const (2 : ℕ)))
    have hm_exp12 : Measurable fun q : ℝ × ℝ ↦ Real.exp (-c₁ * q.1 ^ 2 - c₂ * q.2 ^ 2) :=
      Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_fst.pow_const (2 : ℕ))).sub
          (measurable_const.mul (measurable_snd.pow_const (2 : ℕ))))
    let Sx : Set (ℝ × ℝ) := {q | q.1 ≠ 0 ∧ |c * q.1 + q.2| ≤ |q.1|}
    let Sy : Set (ℝ × ℝ) := {q | |q.1| < |c * q.1 + q.2|}
    have hSx_meas : MeasurableSet Sx :=
      (measurable_fst (by measurability : MeasurableSet {(0 : ℝ)}ᶜ)).inter
        (measurableSet_le hm_z hm_x)
    let Fx : ℝ × ℝ → ℝ := Sx.indicator fun q ↦
      (|q.1| ^ (m - 2) * Real.exp (-c₁ * q.1 ^ 2)) * ψ (|c * q.1 + q.2| / |q.1|)
    let Fy_dom : ℝ × ℝ → ℝ := Sy.indicator fun q ↦
      (|c * q.1 + q.2| ^ (m - 2) * Real.exp (-c₃ * (c * q.1 + q.2) ^ 2)) *
        ψ (|q.1| / |c * q.1 + q.2|)
    have hFx_meas : Measurable Fx :=
      (((hm_x.pow_const (m - 2)).mul hm_exp1).mul (hψ_meas.comp (hm_z.div hm_x))).indicator
        hSx_meas
    have hFx_nn (q : ℝ × ℝ) : 0 ≤ Fx q := by
      dsimp only [Fx]
      by_cases hq : q ∈ Sx
      · rw [Set.indicator_of_mem hq]
        have hx_pos : 0 < |q.1| := abs_pos.mpr hq.1
        have hmem_Icc : |c * q.1 + q.2| / |q.1| ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (abs_nonneg _) hx_pos.le, (div_le_one hx_pos).mpr hq.2⟩
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)
          (hψ_nn _ hmem_Icc)
      · rw [Set.indicator_of_notMem hq]
    have hFx_slice_int (x : ℝ) : Integrable (fun y ↦ Fx (x, y)) volume := by
      by_cases hx0 : x = 0
      · subst hx0
        have hzero : (fun y : ℝ ↦ Fx (0, y)) = fun _ ↦ 0 := by
          ext y; simp [Fx, Sx]
        rw [hzero]; exact integrable_zero _ _ _
      · have hx_pos : 0 < |x| := abs_pos.mpr hx0
        have hcongr : (fun y : ℝ ↦ Fx (x, y)) = fun y ↦
            (|x| ^ (m - 2) * Real.exp (-c₁ * x ^ 2)) *
              {y : ℝ | |c * x + y| ≤ |x|}.indicator (fun y ↦ ψ (|c * x + y| / |x|)) y := by
          ext y
          by_cases hy : |c * x + y| ≤ |x|
          · have hmem : (x, y) ∈ Sx := ⟨hx0, hy⟩
            have hy' : y ∈ {z : ℝ | |c * x + z| ≤ |x|} := hy
            simp only [Fx, Set.indicator_of_mem hmem, Set.indicator_of_mem hy']
          · have hmem : (x, y) ∉ Sx := fun h ↦ hy h.2
            have hy' : y ∉ {z : ℝ | |c * x + z| ≤ |x|} := hy
            simp only [Fx, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hy', mul_zero]
        rw [hcongr]
        exact ((hψ_slice (c * x) |x| hx_pos).1).const_mul _
    have hFx_slice_le (x : ℝ) :
        (∫ y : ℝ, Fx (x, y)) ≤ B * (|x| ^ (m - 1) * Real.exp (-c₁ * x ^ 2)) := by
      by_cases hx0 : x = 0
      · subst hx0
        have hzero : (fun y : ℝ ↦ Fx (0, y)) = fun _ ↦ (0 : ℝ) := by ext y; simp [Fx, Sx]
        rw [hzero, integral_zero]
        exact mul_nonneg hB (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)
      · have hx_pos : 0 < |x| := abs_pos.mpr hx0
        have hcongr : (fun y : ℝ ↦ Fx (x, y)) = fun y ↦
            (|x| ^ (m - 2) * Real.exp (-c₁ * x ^ 2)) *
              {y : ℝ | |c * x + y| ≤ |x|}.indicator (fun y ↦ ψ (|c * x + y| / |x|)) y := by
          ext y
          by_cases hy : |c * x + y| ≤ |x|
          · have hmem : (x, y) ∈ Sx := ⟨hx0, hy⟩
            have hy' : y ∈ {z : ℝ | |c * x + z| ≤ |x|} := hy
            simp only [Fx, Set.indicator_of_mem hmem, Set.indicator_of_mem hy']
          · have hmem : (x, y) ∉ Sx := fun h ↦ hy h.2
            have hy' : y ∉ {z : ℝ | |c * x + z| ≤ |x|} := hy
            simp only [Fx, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hy', mul_zero]
        rw [hcongr, integral_const_mul]
        calc
          (|x| ^ (m - 2) * Real.exp (-c₁ * x ^ 2)) *
              ∫ y : ℝ, {y : ℝ | |c * x + y| ≤ |x|}.indicator (fun y ↦ ψ (|c * x + y| / |x|)) y
              ≤ (|x| ^ (m - 2) * Real.exp (-c₁ * x ^ 2)) * (B * |x|) :=
            mul_le_mul_of_nonneg_left ((hψ_slice (c * x) |x| hx_pos).2)
              (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.exp_pos _).le)
          _ = B * ((|x| ^ (m - 2) * |x|) * Real.exp (-c₁ * x ^ 2)) := by ring
          _ = B * (|x| ^ (m - 1) * Real.exp (-c₁ * x ^ 2)) := by
            rw [← Real.rpow_add_one hx_pos.ne']
            ring_nf
    have hFx_int : Integrable Fx (volume.prod volume) := by
      rw [integrable_prod_iff hFx_meas.aestronglyMeasurable]
      refine ⟨ae_of_all _ hFx_slice_int, ?_⟩
      refine (hg₁_int.const_mul B).mono'
        (hFx_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      have hnorm_eq : (∫ y : ℝ, ‖Fx (x, y)‖) = ∫ y : ℝ, Fx (x, y) :=
        integral_congr_ae (ae_of_all _ fun y ↦ Real.norm_of_nonneg (hFx_nn (x, y)))
      rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ norm_nonneg _), hnorm_eq]
      exact hFx_slice_le x
    have hFx_integral_le :
        (∫ q, Fx q ∂(volume.prod volume)) ≤ B * c₁ ^ (-m / 2) * Real.Gamma (m / 2) := by
      rw [integral_prod Fx hFx_int]
      calc
        (∫ x : ℝ, ∫ y : ℝ, Fx (x, y))
            ≤ ∫ x : ℝ, B * (|x| ^ (m - 1) * Real.exp (-c₁ * x ^ 2)) :=
          integral_mono hFx_int.integral_prod_left (hg₁_int.const_mul B) hFx_slice_le
        _ = B * ∫ x : ℝ, |x| ^ (m - 1) * Real.exp (-c₁ * x ^ 2) := integral_const_mul _ _
        _ = B * c₁ ^ (-m / 2) * Real.Gamma (m / 2) := by rw [hg₁_eq]; ring
    let Sz : Set (ℝ × ℝ) := {p | |p.2| < |p.1|}
    have hSz_meas : MeasurableSet Sz := measurableSet_lt hm_y hm_x
    let Gz : ℝ × ℝ → ℝ := Sz.indicator fun p ↦
      (|p.1| ^ (m - 2) * Real.exp (-c₃ * p.1 ^ 2)) * ψ (|p.2| / |p.1|)
    have hGz_meas : Measurable Gz :=
      (((hm_x.pow_const (m - 2)).mul hm_exp3).mul (hψ_meas.comp (hm_y.div hm_x))).indicator
        hSz_meas
    have hGz_nn (p : ℝ × ℝ) : 0 ≤ Gz p := by
      dsimp only [Gz]
      by_cases hp_mem : p ∈ Sz
      · rw [Set.indicator_of_mem hp_mem]
        have hz_pos : 0 < |p.1| := lt_of_le_of_lt (abs_nonneg p.2) hp_mem
        have hmem_Icc : |p.2| / |p.1| ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (abs_nonneg _) hz_pos.le, (div_le_one hz_pos).mpr hp_mem.le⟩
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)
          (hψ_nn _ hmem_Icc)
      · rw [Set.indicator_of_notMem hp_mem]
    let Sz' : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∧ |p.2| ≤ |p.1|}
    have hSz'_meas : MeasurableSet Sz' :=
      (measurable_fst (by measurability : MeasurableSet {(0 : ℝ)}ᶜ)).inter
        (measurableSet_le hm_y hm_x)
    let Hz : ℝ × ℝ → ℝ := Sz'.indicator fun p ↦
      (|p.1| ^ (m - 2) * Real.exp (-c₃ * p.1 ^ 2)) * ψ (|p.2| / |p.1|)
    have hHz_meas : Measurable Hz :=
      (((hm_x.pow_const (m - 2)).mul hm_exp3).mul (hψ_meas.comp (hm_y.div hm_x))).indicator
        hSz'_meas
    have hHz_nn (p : ℝ × ℝ) : 0 ≤ Hz p := by
      dsimp only [Hz]
      by_cases hp_mem : p ∈ Sz'
      · rw [Set.indicator_of_mem hp_mem]
        have hz_pos : 0 < |p.1| := abs_pos.mpr hp_mem.1
        have hmem_Icc : |p.2| / |p.1| ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (abs_nonneg _) hz_pos.le, (div_le_one hz_pos).mpr hp_mem.2⟩
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)
          (hψ_nn _ hmem_Icc)
      · rw [Set.indicator_of_notMem hp_mem]
    have hGz_le_Hz (p : ℝ × ℝ) : Gz p ≤ Hz p := by
      by_cases hp_mem : p ∈ Sz
      · have hp_mem' : p ∈ Sz' := ⟨abs_pos.mp (lt_of_le_of_lt (abs_nonneg p.2) hp_mem), hp_mem.le⟩
        dsimp only [Gz, Hz]
        rw [Set.indicator_of_mem hp_mem, Set.indicator_of_mem hp_mem']
      · have hg0 : Gz p = 0 := Set.indicator_of_notMem hp_mem _
        rw [hg0]; exact hHz_nn p
    have hHz_slice_int (z : ℝ) : Integrable (fun x ↦ Hz (z, x)) volume := by
      by_cases hz0 : z = 0
      · subst hz0
        have hzero : (fun x : ℝ ↦ Hz (0, x)) = fun _ ↦ 0 := by ext x; simp [Hz, Sz']
        rw [hzero]; exact integrable_zero _ _ _
      · have hz_pos : 0 < |z| := abs_pos.mpr hz0
        have hcongr : (fun x : ℝ ↦ Hz (z, x)) = fun x ↦
            (|z| ^ (m - 2) * Real.exp (-c₃ * z ^ 2)) *
              {x : ℝ | |0 + x| ≤ |z|}.indicator (fun x ↦ ψ (|0 + x| / |z|)) x := by
          ext x
          by_cases hx : |x| ≤ |z|
          · have hmem : (z, x) ∈ Sz' := ⟨hz0, hx⟩
            have hx' : x ∈ {w : ℝ | |0 + w| ≤ |z|} := by simpa using hx
            dsimp only [Hz]
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx', zero_add]
          · have hmem : (z, x) ∉ Sz' := fun h ↦ hx h.2
            have hx' : x ∉ {w : ℝ | |0 + w| ≤ |z|} := by simpa using hx
            dsimp only [Hz]
            rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hx', mul_zero]
        rw [hcongr]
        exact ((hψ_slice 0 |z| hz_pos).1).const_mul _
    have hHz_slice_le (z : ℝ) :
        (∫ x : ℝ, Hz (z, x)) ≤ B * (|z| ^ (m - 1) * Real.exp (-c₃ * z ^ 2)) := by
      by_cases hz0 : z = 0
      · subst hz0
        have hzero : (fun x : ℝ ↦ Hz (0, x)) = fun _ ↦ (0 : ℝ) := by ext x; simp [Hz, Sz']
        rw [hzero, integral_zero]
        exact mul_nonneg hB (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)
      · have hz_pos : 0 < |z| := abs_pos.mpr hz0
        have hcongr : (fun x : ℝ ↦ Hz (z, x)) = fun x ↦
            (|z| ^ (m - 2) * Real.exp (-c₃ * z ^ 2)) *
              {x : ℝ | |0 + x| ≤ |z|}.indicator (fun x ↦ ψ (|0 + x| / |z|)) x := by
          ext x
          by_cases hx : |x| ≤ |z|
          · have hmem : (z, x) ∈ Sz' := ⟨hz0, hx⟩
            have hx' : x ∈ {w : ℝ | |0 + w| ≤ |z|} := by simpa using hx
            dsimp only [Hz]
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx', zero_add]
          · have hmem : (z, x) ∉ Sz' := fun h ↦ hx h.2
            have hx' : x ∉ {w : ℝ | |0 + w| ≤ |z|} := by simpa using hx
            dsimp only [Hz]
            rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hx', mul_zero]
        rw [hcongr, integral_const_mul]
        calc
          (|z| ^ (m - 2) * Real.exp (-c₃ * z ^ 2)) *
              ∫ x : ℝ, {x : ℝ | |0 + x| ≤ |z|}.indicator (fun x ↦ ψ (|0 + x| / |z|)) x
              ≤ ((|z| ^ (m - 2) * Real.exp (-c₃ * z ^ 2))) * (B * |z|) :=
            mul_le_mul_of_nonneg_left ((hψ_slice 0 |z| hz_pos).2)
              (mul_nonneg (Real.rpow_nonneg hz_pos.le _) (Real.exp_pos _).le)
          _ = B * ((|z| ^ (m - 2) * |z|) * Real.exp (-c₃ * z ^ 2)) := by ring
          _ = B * (|z| ^ (m - 1) * Real.exp (-c₃ * z ^ 2)) := by
            rw [← Real.rpow_add_one hz_pos.ne']
            ring_nf
    have hHz_int : Integrable Hz (volume.prod volume) := by
      rw [integrable_prod_iff hHz_meas.aestronglyMeasurable]
      refine ⟨ae_of_all _ hHz_slice_int, ?_⟩
      refine (hg₃_int.const_mul B).mono'
        (hHz_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      have hnorm_eq : (∫ x : ℝ, ‖Hz (z, x)‖) = ∫ x : ℝ, Hz (z, x) :=
        integral_congr_ae (ae_of_all _ fun x ↦ Real.norm_of_nonneg (hHz_nn (z, x)))
      rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _), hnorm_eq]
      exact hHz_slice_le z
    have hGz_int : Integrable Gz (volume.prod volume) :=
      hHz_int.mono' hGz_meas.aestronglyMeasurable
        (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (hGz_nn p)]; exact hGz_le_Hz p)
    have hGz_integral_le :
        (∫ p, Gz p ∂(volume.prod volume)) ≤ B * c₃ ^ (-m / 2) * Real.Gamma (m / 2) := by
      calc
        (∫ p, Gz p ∂(volume.prod volume)) ≤ ∫ p, Hz p ∂(volume.prod volume) :=
          integral_mono hGz_int hHz_int hGz_le_Hz
        _ = ∫ z : ℝ, ∫ x : ℝ, Hz (z, x) := integral_prod Hz hHz_int
        _ ≤ ∫ z : ℝ, B * (|z| ^ (m - 1) * Real.exp (-c₃ * z ^ 2)) :=
          integral_mono hHz_int.integral_prod_left (hg₃_int.const_mul B) hHz_slice_le
        _ = B * ∫ z : ℝ, |z| ^ (m - 1) * Real.exp (-c₃ * z ^ 2) := integral_const_mul _ _
        _ = B * c₃ ^ (-m / 2) * Real.Gamma (m / 2) := by rw [hg₃_eq]; ring
    let T : ℝ × ℝ → ℝ × ℝ := Prod.swap ∘ fun q : ℝ × ℝ ↦ (q.1, c * q.1 + q.2)
    have hT_mp : MeasurePreserving T (volume.prod volume) (volume.prod volume) :=
      Measure.measurePreserving_swap.comp (measurePreserving_shear_volume c)
    have hT_emb : MeasurableEmbedding T :=
      MeasurableEquiv.prodComm.measurableEmbedding.comp (measurableEmbedding_shear c)
    have hFy_eq_Gz : Fy_dom = Gz ∘ T := by
      ext ⟨x, y⟩
      by_cases hlt : |x| < |c * x + y|
      · have h1 : (x, y) ∈ Sy := hlt
        have h2 : (c * x + y, x) ∈ Sz := hlt
        dsimp only [Fy_dom, Gz, T, Function.comp_apply, Prod.swap_prod_mk]
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : (x, y) ∉ Sy := hlt
        have h2 : (c * x + y, x) ∉ Sz := hlt
        dsimp only [Fy_dom, Gz, T, Function.comp_apply, Prod.swap_prod_mk]
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hFy_int : Integrable Fy_dom (volume.prod volume) := by
      rw [hFy_eq_Gz]
      exact (hT_mp.integrable_comp_emb hT_emb).mpr hGz_int
    have hFy_integral_eq :
        (∫ q, Fy_dom q ∂(volume.prod volume)) = ∫ p, Gz p ∂(volume.prod volume) := by
      rw [hFy_eq_Gz]
      exact hT_mp.integral_comp hT_emb Gz
    have h00_null : ({(0, 0)} : Set (ℝ × ℝ))ᶜ ∈ ae (volume.prod volume) := by
      rw [compl_mem_ae_iff]
      have hprod : ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) = {(0 : ℝ)} ×ˢ {(0 : ℝ)} := by
        ext ⟨x, y⟩; simp
      rw [hprod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hK_meas : Measurable K :=
      (((hm_x.max hm_z).pow_const (m - 2)).mul
        (hψ_meas.comp ((hm_x.min hm_z).div (hm_x.max hm_z)))).mul hm_exp12
    have hK_ae_nn : ∀ᵐ q ∂(volume.prod volume), 0 ≤ K q := by
      filter_upwards [h00_null] with q hq
      have hmax_pos : 0 < max |q.1| |c * q.1 + q.2| := by
        by_contra! hle
        have hx0 : q.1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle)
          (abs_nonneg _))
        have hz0 : c * q.1 + q.2 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle)
          (abs_nonneg _))
        have hy0 : q.2 = 0 := by rw [hx0, mul_zero, zero_add] at hz0; exact hz0
        exact hq (Prod.ext hx0 hy0)
      have hmem_Icc : min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2| ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) hmax_pos.le,
          (div_le_one hmax_pos).mpr (min_le_max)⟩
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hmax_pos.le _) (hψ_nn _ hmem_Icc))
        (Real.exp_pos _).le
    have hK_ae_le : ∀ᵐ q ∂(volume.prod volume), K q ≤ Fx q + Fy_dom q := by
      filter_upwards [h00_null] with q hq
      by_cases hle : |c * q.1 + q.2| ≤ |q.1|
      · have hx0 : q.1 ≠ 0 := by
          intro h0
          have hz0 : c * q.1 + q.2 = 0 := abs_eq_zero.mp (le_antisymm
            (hle.trans (by simp [h0])) (abs_nonneg _))
          have hy0 : q.2 = 0 := by rw [h0, mul_zero, zero_add] at hz0; exact hz0
          exact hq (Prod.ext h0 hy0)
        have hmem_Sx : q ∈ Sx := ⟨hx0, hle⟩
        have hnot_Sy : q ∉ Sy := not_lt.mpr hle
        have hmax_eq : max |q.1| |c * q.1 + q.2| = |q.1| := max_eq_left hle
        have hmin_eq : min |q.1| |c * q.1 + q.2| = |c * q.1 + q.2| := min_eq_right hle
        have hexp_le : Real.exp (-c₁ * q.1 ^ 2 - c₂ * q.2 ^ 2) ≤ Real.exp (-c₁ * q.1 ^ 2) :=
          Real.exp_le_exp.mpr (by linarith [mul_nonneg hc₂.le (sq_nonneg q.2)])
        have hψ_val_nn : 0 ≤ ψ (|c * q.1 + q.2| / |q.1|) :=
          hψ_nn _ ⟨div_nonneg (abs_nonneg _) (abs_nonneg _),
            (div_le_one (abs_pos.mpr hx0)).mpr hle⟩
        dsimp only [K]
        rw [hmax_eq, hmin_eq]
        calc
          |q.1| ^ (m - 2) * ψ (|c * q.1 + q.2| / |q.1|) *
              Real.exp (-c₁ * q.1 ^ 2 - c₂ * q.2 ^ 2)
              ≤ |q.1| ^ (m - 2) * ψ (|c * q.1 + q.2| / |q.1|) * Real.exp (-c₁ * q.1 ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_le
              (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hψ_val_nn)
          _ = Fx q + Fy_dom q := by
            simp only [Fx, Fy_dom, Set.indicator_of_mem hmem_Sx, Set.indicator_of_notMem hnot_Sy,
              add_zero]
            ring
      · have hlt : |q.1| < |c * q.1 + q.2| := not_le.mp hle
        have hmem_Sy : q ∈ Sy := hlt
        have hnot_Sx : q ∉ Sx := fun h ↦ not_le.mpr hlt h.2
        have hmax_eq : max |q.1| |c * q.1 + q.2| = |c * q.1 + q.2| := max_eq_right hlt.le
        have hmin_eq : min |q.1| |c * q.1 + q.2| = |q.1| := min_eq_left hlt.le
        have hquad := (exp_quad_lower_bound hc₁ hc₂ c q.1 q.2).2
        have hexp_le : Real.exp (-c₁ * q.1 ^ 2 - c₂ * q.2 ^ 2) ≤
            Real.exp (-c₃ * (c * q.1 + q.2) ^ 2) :=
          Real.exp_le_exp.mpr (by linarith)
        have hz_pos : 0 < |c * q.1 + q.2| := lt_of_le_of_lt (abs_nonneg _) hlt
        have hψ_val_nn : 0 ≤ ψ (|q.1| / |c * q.1 + q.2|) :=
          hψ_nn _ ⟨div_nonneg (abs_nonneg _) hz_pos.le, (div_le_one hz_pos).mpr hlt.le⟩
        dsimp only [K]
        rw [hmax_eq, hmin_eq]
        calc
          |c * q.1 + q.2| ^ (m - 2) * ψ (|q.1| / |c * q.1 + q.2|) *
              Real.exp (-c₁ * q.1 ^ 2 - c₂ * q.2 ^ 2)
              ≤ |c * q.1 + q.2| ^ (m - 2) * ψ (|q.1| / |c * q.1 + q.2|) *
                  Real.exp (-c₃ * (c * q.1 + q.2) ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_le
              (mul_nonneg (Real.rpow_nonneg hz_pos.le _) hψ_val_nn)
          _ = Fx q + Fy_dom q := by
            simp only [Fx, Fy_dom, Set.indicator_of_notMem hnot_Sx, Set.indicator_of_mem hmem_Sy,
              zero_add]
            ring
    have hK_int : Integrable K (volume.prod volume) := by
      refine (hFx_int.add hFy_int).mono' hK_meas.aestronglyMeasurable ?_
      filter_upwards [hK_ae_nn, hK_ae_le] with q hnn hle
      rw [Real.norm_of_nonneg hnn]
      exact hle
    refine ⟨hK_int, ?_⟩
    calc
      (∫ q, K q ∂(volume.prod volume)) ≤ ∫ q, Fx q + Fy_dom q ∂(volume.prod volume) :=
        integral_mono_ae hK_int (hFx_int.add hFy_int) hK_ae_le
      _ = (∫ q, Fx q ∂(volume.prod volume)) + ∫ q, Fy_dom q ∂(volume.prod volume) :=
        integral_add hFx_int hFy_int
      _ = (∫ q, Fx q ∂(volume.prod volume)) + ∫ p, Gz p ∂(volume.prod volume) := by
        rw [hFy_integral_eq]
      _ ≤ B * c₁ ^ (-m / 2) * Real.Gamma (m / 2) + B * c₃ ^ (-m / 2) * Real.Gamma (m / 2) :=
        add_le_add hFx_integral_le hGz_integral_le
      _ = B * Real.Gamma (m / 2) * (c₁ ^ (-m / 2) + c₃ ^ (-m / 2)) := by ring
  -- Instantiate `hunified` for `ψ₁(t) = t ^ (p - 1)` and `ψ₂(t) = t ^ (p - 2) * (1 - t)`!
  have h1 := hunified (fun t ↦ t ^ (p - 1)) (2 / p) (by positivity)
    (measurable_id.pow_const (p - 1))
    (fun t ht ↦ Real.rpow_nonneg ht.1 _)
    (fun a x hx ↦ by
      have hs := integral_indicator_abs_add_le_div_rpow a hx (q := p - 1) (by linarith)
      have heq : p - 1 + 1 = p := by ring
      rw [heq] at hs
      exact ⟨hs.1, hs.2.trans_eq (by ring)⟩)
  have h2 := hunified (fun t ↦ t ^ (p - 2) * (1 - t)) (2 / (p * (p - 1))) (by positivity)
    ((measurable_id.pow_const (p - 2)).mul (measurable_const.sub measurable_id))
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg ht.1 _) (sub_nonneg.mpr ht.2))
    (fun a x hx ↦ by
      have hs := integral_indicator_abs_add_le_div_rpow_sub a hx hp
      exact ⟨hs.1, hs.2.trans_eq (by ring)⟩)
  have hK₂_eq : K₂ = fun q ↦
      (max |q.1| |c * q.1 + q.2|) ^ (m - 2) *
        ((min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|) ^ (p - 2) *
          (1 - min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|)) *
        Real.exp (-c₁ * q.1 ^ 2 - c₂ * q.2 ^ 2) := by
    ext q; dsimp only [K₂]; ring
  rw [hK₂_eq]
  refine ⟨h1.1, ?_, h2.1, ?_⟩
  · exact h1.2.trans_eq (by ring)
  · exact h2.2.trans_eq (by ring)

/-- The two bivariate Gaussian max/min ratio moment bounds and almost-sure strict ordering
from Lemma 3. -/
abbrev BivariateMaxMinBoundStmt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₁ Y₁ : Ω → ℝ) (C m p : ℝ) : Prop :=
  let scale := (max Var[X₁; P] Var[Y₁; P]) ^ (m / 2) /
    √(Var[X₁; P] * Var[Y₁; P] * (1 - corr X₁ Y₁ P ^ 2))
  (∀ᵐ ω ∂P, 0 < min |X₁ ω| |Y₁ ω| ∧ min |X₁ ω| |Y₁ ω| < max |X₁ ω| |Y₁ ω|) ∧
    Integrable (fun ω ↦ (max |X₁ ω| |Y₁ ω|) ^ (m - 2) *
      (min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ^ (p - 1)) P ∧
    (∫ ω, (max |X₁ ω| |Y₁ ω|) ^ (m - 2) *
        (min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ^ (p - 1) ∂P) ≤
      C * scale / p ∧
    Integrable (fun ω ↦ (max |X₁ ω| |Y₁ ω|) ^ (m - 2) *
      (min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ^ (p - 2) *
      (1 - min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|)) P ∧
    (∫ ω, (max |X₁ ω| |Y₁ ω|) ^ (m - 2) *
        (min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ^ (p - 2) *
        (1 - min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ∂P) ≤
      C * scale / (p * (p - 1))

/-- Ordered case `Var[Y₁] ≤ Var[X₁]` of the bivariate Gaussian max/min bounds. -/
private lemma bivariate_gaussian_max_min_bounds_of_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ Y₁ : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ (X₁ ω, Y₁ ω)) P)
    (hmeanX : ∫ ω, X₁ ω ∂P = 0) (hmeanY : ∫ ω, Y₁ ω ∂P = 0)
    (hvarX : 0 < Var[X₁; P]) (hvarY : 0 < Var[Y₁; P])
    (hv_le : Var[Y₁; P] ≤ Var[X₁; P])
    (hcorr : |corr X₁ Y₁ P| < 1)
    {m p : ℝ} (hm : 0 < m) (hp : 1 < p) :
    BivariateMaxMinBoundStmt P X₁ Y₁ (bivariateMaxMinConst m) m p := by
  dsimp only [BivariateMaxMinBoundStmt]
  set scale := (max Var[X₁; P] Var[Y₁; P]) ^ (m / 2) /
    √(Var[X₁; P] * Var[Y₁; P] * (1 - corr X₁ Y₁ P ^ 2))
  have : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  set vX := Var[X₁; P]
  set vY := Var[Y₁; P]
  set ρ := corr X₁ Y₁ P
  have hρ2_lt : ρ ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
  have h1mρ2_pos : 0 < 1 - ρ ^ 2 := sub_pos.mpr hρ2_lt
  let c : ℝ := cov[X₁, Y₁; P] / vX
  let U : Ω → ℝ := X₁
  let V : Ω → ℝ := fun ω ↦ Y₁ ω - c * X₁ ω
  -- `(U, V)` is a continuous linear image of `(X₁, Y₁)`, hence jointly Gaussian.
  let L_UV : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - c • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hUV_gauss : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P := hXY.map_fun L_UV
  have hX_mem : MemLp X₁ 2 P := hXY.fst.memLp_two
  have hY_mem : MemLp Y₁ 2 P := hXY.snd.memLp_two
  have hV_mem : MemLp V 2 P := hY_mem.sub (hX_mem.const_mul c)
  have hcov_UV : cov[U, V; P] = 0 := by
    have hV_eq : V = Y₁ - c • X₁ := rfl
    rw [hV_eq, covariance_sub_right hX_mem hY_mem (hX_mem.const_smul c),
      covariance_smul_right, covariance_self hX_mem.aemeasurable]
    dsimp only [c]
    field_simp [hvarX.ne']
    ring
  have hind_UV : IndepFun U V P := hUV_gauss.indepFun_of_covariance_eq_zero hcov_UV
  have hU_gauss : HasGaussianLaw U P := hXY.fst
  have hV_gauss : HasGaussianLaw V P := hUV_gauss.snd
  have hmeanU : ∫ ω, U ω ∂P = 0 := hmeanX
  have hmeanV : ∫ ω, V ω ∂P = 0 := by
    change ∫ ω, Y₁ ω - c * X₁ ω ∂P = 0
    have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    rw [integral_sub (hY_mem.integrable h12) ((hX_mem.integrable h12).const_mul c),
      integral_const_mul, hmeanY, hmeanX, mul_zero, sub_zero]
  have hc_sq : c ^ 2 * vX = ρ ^ 2 * vY := by
    have hcov_eq : cov[X₁, Y₁; P] = ρ * √(vX * vY) := by
      dsimp only [ρ]
      rw [corr_def, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (mul_pos hvarX hvarY)).ne']
    dsimp only [c]
    rw [hcov_eq, div_pow, mul_pow, Real.sq_sqrt (mul_pos hvarX hvarY).le]
    field_simp [hvarX.ne']
  have hvV : Var[V; P] = vY * (1 - ρ ^ 2) := by
    have hY_decomp : Y₁ = c • U + V := by
      ext ω; dsimp only [U, V, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hvY_eq : Var[Y₁; P] = Var[c • U + V; P] := by rw [← hY_decomp]
    rw [variance_add (hX_mem.const_smul c) hV_mem, variance_smul,
      covariance_smul_left, hcov_UV, mul_zero, mul_zero, add_zero] at hvY_eq
    linarith [hc_sq]
  have hvV_pos : 0 < Var[V; P] := by rw [hvV]; exact mul_pos hvarY h1mρ2_pos
  set vU_nn : ℝ≥0 := vX.toNNReal
  set vV_nn : ℝ≥0 := (Var[V; P]).toNNReal
  have hvU_ne : vU_nn ≠ 0 := (Real.toNNReal_pos.mpr hvarX).ne'
  have hvV_ne : vV_nn ≠ 0 := (Real.toNNReal_pos.mpr hvV_pos).ne'
  have hvU_coe : (vU_nn : ℝ) = vX := Real.coe_toNNReal vX hvarX.le
  have hvV_coe : (vV_nn : ℝ) = Var[V; P] := Real.coe_toNNReal _ hvV_pos.le
  have hmapU : P.map U = gaussianReal 0 vU_nn := by
    have h := hU_gauss.map_eq_gaussianReal
    rwa [hmeanU] at h
  have hmapV : P.map V = gaussianReal 0 vV_nn := by
    have h := hV_gauss.map_eq_gaussianReal
    rwa [hmeanV] at h
  have hmapUV : P.map (fun ω ↦ (U ω, V ω)) =
      (volume.prod volume).withDensity
        (fun q : ℝ × ℝ ↦ gaussianPDF 0 vU_nn q.1 * gaussianPDF 0 vV_nn q.2) := by
    have hind := (indepFun_iff_map_prod_eq_prod_map_map hU_gauss.aemeasurable
      hV_gauss.aemeasurable).mp hind_UV
    rw [hind, hmapU, hmapV, gaussianReal_of_var_ne_zero 0 hvU_ne,
      gaussianReal_of_var_ne_zero 0 hvV_ne,
      prod_withDensity (measurable_gaussianPDF 0 vU_nn) (measurable_gaussianPDF 0 vV_nn)]
  -- 1. Prove a.s. `0 < min |X₁| |Y₁| < max |X₁| |Y₁|`.
  have hae_strict : ∀ᵐ ω ∂P, 0 < min |X₁ ω| |Y₁ ω| ∧ min |X₁ ω| |Y₁ ω| < max |X₁ ω| |Y₁ ω| := by
    -- Equivalent to `X₁ ω ≠ 0 ∧ Y₁ ω ≠ 0 ∧ X₁ ω ≠ Y₁ ω ∧ X₁ ω ≠ -Y₁ ω`!
    -- Under `(U, V)` with density > 0 wrt Lebesgue on `ℝ²`, each of the 4 lines `x = 0`,
    -- `c x + y = 0`, `(c - 1) x + y = 0`, `(c + 1) x + y = 0` has Lebesgue measure 0!
    have hline_null (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
        (volume.prod volume) {q : ℝ × ℝ | a * q.1 + b * q.2 = 0} = 0 := by
      rcases eq_or_ne b 0 with rfl | hb0
      · have ha0 : a ≠ 0 := hab.resolve_right (not_not.mpr rfl)
        have hset_eq : {q : ℝ × ℝ | a * q.1 + 0 * q.2 = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by
          ext q; simp [ha0]
        rw [hset_eq, Measure.prod_prod, Real.volume_singleton, zero_mul]
      · have hm : MeasurableSet {q : ℝ × ℝ | a * q.1 + b * q.2 = 0} :=
          measurableSet_eq_fun ((measurable_const.mul measurable_fst).add
            (measurable_const.mul measurable_snd)) measurable_const
        rw [Measure.prod_apply hm]
        refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hm) |>.mpr
          (ae_of_all _ fun x ↦ ?_)
        dsimp only
        have hset_eq : (Prod.mk x ⁻¹' {q : ℝ × ℝ | a * q.1 + b * q.2 = 0}) =
            {-a * x / b} := by
          ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · intro h
            have h1 : b * y = -a * x := by linarith
            exact (eq_div_iff hb0).mpr (by linarith)
          · rintro rfl; field_simp [hb0]; ring
        rw [hset_eq, Real.volume_singleton]; simp
    let Bad : Set (ℝ × ℝ) :=
      {q | 1 * q.1 + 0 * q.2 = 0} ∪ {q | c * q.1 + 1 * q.2 = 0} ∪
        {q | (c - 1) * q.1 + 1 * q.2 = 0} ∪ {q | (c + 1) * q.1 + 1 * q.2 = 0}
    have hBad_meas : MeasurableSet Bad := by
      refine (((?_ : MeasurableSet _).union ?_).union ?_).union ?_ <;>
        exact measurableSet_eq_fun ((measurable_const.mul measurable_fst).add
          (measurable_const.mul measurable_snd)) measurable_const
    have hBad_vol : (volume.prod volume) Bad = 0 :=
      measure_union_null (measure_union_null
        (measure_union_null (hline_null 1 0 (Or.inl one_ne_zero))
          (hline_null c 1 (Or.inr one_ne_zero)))
        (hline_null (c - 1) 1 (Or.inr one_ne_zero)))
        (hline_null (c + 1) 1 (Or.inr one_ne_zero))
    have hBad_P : P ((fun ω ↦ (U ω, V ω)) ⁻¹' Bad) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hUV_gauss.aemeasurable hBad_meas, hmapUV,
        withDensity_apply _ hBad_meas, Measure.restrict_eq_zero.mpr hBad_vol,
        lintegral_zero_measure]
    filter_upwards [compl_mem_ae_iff.mpr hBad_P] with ω hω
    simp only [Set.mem_compl_iff, Set.mem_preimage, Bad, Set.mem_union, Set.mem_ofPred_eq,
      not_or] at hω
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hω
    have hx_ne : X₁ ω ≠ 0 := by
      intro hx0; apply h1; change 1 * X₁ ω + 0 * V ω = 0; simp [hx0]
    have hy_ne : Y₁ ω ≠ 0 := by
      intro hy0; apply h2; dsimp only [U, V] at *; linarith
    have hne_pos : X₁ ω ≠ Y₁ ω := by
      intro heq; apply h3; dsimp only [U] at *; linarith
    have hne_neg : X₁ ω ≠ -Y₁ ω := by
      intro heq; apply h4; dsimp only [U] at *; linarith
    have habs_ne : |X₁ ω| ≠ |Y₁ ω| := by
      intro habs
      rcases abs_eq_abs.mp habs with h | h
      · exact hne_pos h
      · exact hne_neg h
    refine ⟨lt_min (abs_pos.mpr hx_ne) (abs_pos.mpr hy_ne), ?_⟩
    rcases lt_trichotomy |X₁ ω| |Y₁ ω| with hlt | heq | hgt
    · rwa [min_eq_left hlt.le, max_eq_right hlt.le]
    · exact absurd heq habs_ne
    · rwa [min_eq_right hgt.le, max_eq_left hgt.le]
  -- 2. Express expectations under `P` via `hmapUV` and `planar_gaussian_max_min_bounds`!
  let c₁ : ℝ := 1 / (2 * vX)
  let c₂ : ℝ := 1 / (2 * Var[V; P])
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  let c₃ : ℝ := if c = 0 then c₂ / 4 else (1 / 4) * min (c₁ / c ^ 2) c₂
  let norm_const : ℝ := (√(2 * Real.pi * vX))⁻¹ * (√(2 * Real.pi * Var[V; P]))⁻¹
  have hnorm_eq : norm_const = 1 / (2 * Real.pi * √(vX * vY * (1 - ρ ^ 2))) := by
    dsimp only [norm_const]
    rw [hvV, ← mul_inv, ← Real.sqrt_mul (by positivity)]
    have hprod_eq : (2 * Real.pi * vX) * (2 * Real.pi * (vY * (1 - ρ ^ 2))) =
        (2 * Real.pi) ^ 2 * (vX * vY * (1 - ρ ^ 2)) := by ring
    rw [hprod_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), one_div]
  have hpdf_eq (q : ℝ × ℝ) :
      (gaussianPDF 0 vU_nn q.1 * gaussianPDF 0 vV_nn q.2).toReal =
        norm_const * Real.exp (-c₁ * q.1 ^ 2 - c₂ * q.2 ^ 2) := by
    rw [ENNReal.toReal_mul, toReal_gaussianPDF, toReal_gaussianPDF,
      gaussianPDFReal_def, gaussianPDFReal_def, hvU_coe, hvV_coe]
    simp only [sub_zero]
    dsimp only [norm_const, c₁, c₂]
    have hexp : Real.exp (-q.1 ^ 2 / (2 * vX)) * Real.exp (-q.2 ^ 2 / (2 * Var[V; P])) =
        Real.exp (-(1 / (2 * vX)) * q.1 ^ 2 - 1 / (2 * Var[V; P]) * q.2 ^ 2) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc
      (√(2 * Real.pi * vX))⁻¹ * Real.exp (-q.1 ^ 2 / (2 * vX)) *
          ((√(2 * Real.pi * Var[V; P]))⁻¹ * Real.exp (-q.2 ^ 2 / (2 * Var[V; P])))
          = ((√(2 * Real.pi * vX))⁻¹ * (√(2 * Real.pi * Var[V; P]))⁻¹) *
              (Real.exp (-q.1 ^ 2 / (2 * vX)) * Real.exp (-q.2 ^ 2 / (2 * Var[V; P]))) := by ring
      _ = ((√(2 * Real.pi * vX))⁻¹ * (√(2 * Real.pi * Var[V; P]))⁻¹) *
            Real.exp (-(1 / (2 * vX)) * q.1 ^ 2 - 1 / (2 * Var[V; P]) * q.2 ^ 2) := by rw [hexp]
  have hc₃_ge : 1 / (8 * vX) ≤ c₃ := by
    have hc₂_ge : 1 / (2 * vX) ≤ c₂ := by
      dsimp only [c₂]
      rw [hvV]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hle1 : vY * (1 - ρ ^ 2) ≤ vY * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ρ]) hvarY.le
      linarith
    by_cases hc0 : c = 0
    · dsimp only [c₃]
      rw [ite_eq_left hc0]
      calc
        1 / (8 * vX) = (1 / 4) * (1 / (2 * vX)) := by ring
        _ ≤ (1 / 4) * c₂ := mul_le_mul_of_nonneg_left hc₂_ge (by norm_num)
        _ = c₂ / 4 := by ring
    · dsimp only [c₃]
      rw [ite_eq_right hc0]
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
      have hc₁_div_ge : 1 / (2 * vX) ≤ c₁ / c ^ 2 := by
        dsimp only [c₁]
        have h1 : 1 / (2 * vX) / c ^ 2 = 1 / (2 * (c ^ 2 * vX)) := by ring
        rw [h1, hc_sq]
        have hρ2_pos : 0 < ρ ^ 2 := by
          have : 0 < c ^ 2 * vX := mul_pos hc2_pos hvarX
          rw [hc_sq] at this
          exact pos_of_mul_pos_left this hvarY.le
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hle1 : ρ ^ 2 * vY ≤ 1 * vY :=
          mul_le_mul_of_nonneg_right hρ2_lt.le hvarY.le
        linarith
      calc
        1 / (8 * vX) = (1 / 4) * (1 / (2 * vX)) := by ring
        _ ≤ (1 / 4) * min (c₁ / c ^ 2) c₂ :=
          mul_le_mul_of_nonneg_left (le_min hc₁_div_ge hc₂_ge) (by norm_num)
  have hc₁_ge : 1 / (8 * vX) ≤ c₁ := by
    dsimp only [c₁]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsum_pow_le : c₁ ^ (-m / 2) + c₃ ^ (-m / 2) ≤ 2 * (8 : ℝ) ^ (m / 2) * vX ^ (m / 2) := by
    have hinv_pow : (1 / (8 * vX)) ^ (-m / 2) = (8 : ℝ) ^ (m / 2) * vX ^ (m / 2) := by
      have hneg : -m / 2 = -(m / 2) := by ring
      rw [one_div, hneg, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
        Real.mul_rpow (by norm_num) hvarX.le]
    have hle1 : c₁ ^ (-m / 2) ≤ (1 / (8 * vX)) ^ (-m / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hc₁_ge (by linarith)
    have hle3 : c₃ ^ (-m / 2) ≤ (1 / (8 * vX)) ^ (-m / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hc₃_ge (by linarith)
    linarith [hinv_pow]
  obtain ⟨hK₁_int, hK₁_le, hK₂_int, hK₂_le⟩ := planar_gaussian_max_min_bounds hc₁ hc₂ hm hp c
  have hpdf_meas : Measurable
      (fun q : ℝ × ℝ ↦ gaussianPDF 0 vU_nn q.1 * gaussianPDF 0 vV_nn q.2) :=
    ((measurable_gaussianPDF 0 vU_nn).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 vV_nn).comp measurable_snd)
  have hpdf_lt_top : ∀ᵐ q ∂(volume.prod volume),
      gaussianPDF 0 vU_nn q.1 * gaussianPDF 0 vV_nn q.2 < ∞ :=
    ae_of_all _ fun q ↦ ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top
  let φ₁ : ℝ × ℝ → ℝ := fun q ↦
    (max |q.1| |c * q.1 + q.2|) ^ (m - 2) *
      (min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|) ^ (p - 1)
  let φ₂ : ℝ × ℝ → ℝ := fun q ↦
    (max |q.1| |c * q.1 + q.2|) ^ (m - 2) *
      (min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|) ^ (p - 2) *
      (1 - min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|)
  have hm_x : Measurable fun q : ℝ × ℝ ↦ |q.1| :=
    continuous_abs.measurable.comp measurable_fst
  have hm_z : Measurable fun q : ℝ × ℝ ↦ |c * q.1 + q.2| :=
    continuous_abs.measurable.comp ((measurable_const.mul measurable_fst).add measurable_snd)
  have hφ₁_meas : Measurable φ₁ :=
    ((hm_x.max hm_z).pow_const (m - 2)).mul
      (((hm_x.min hm_z).div (hm_x.max hm_z)).pow_const (p - 1))
  have hφ₂_meas : Measurable φ₂ :=
    (((hm_x.max hm_z).pow_const (m - 2)).mul
      (((hm_x.min hm_z).div (hm_x.max hm_z)).pow_const (p - 2))).mul
      (measurable_const.sub ((hm_x.min hm_z).div (hm_x.max hm_z)))
  have hφ₁_wd_int : Integrable φ₁ (P.map (fun ω ↦ (U ω, V ω))) := by
    rw [hmapUV, integrable_withDensity_iff_integrable_smul' hpdf_meas hpdf_lt_top]
    refine (hK₁_int.const_mul norm_const).congr (ae_of_all _ fun q ↦ ?_)
    dsimp only [φ₁]
    rw [smul_eq_mul, hpdf_eq q]
    ring
  have hφ₂_wd_int : Integrable φ₂ (P.map (fun ω ↦ (U ω, V ω))) := by
    rw [hmapUV, integrable_withDensity_iff_integrable_smul' hpdf_meas hpdf_lt_top]
    refine (hK₂_int.const_mul norm_const).congr (ae_of_all _ fun q ↦ ?_)
    dsimp only [φ₂]
    rw [smul_eq_mul, hpdf_eq q]
    ring
  have hcomp₁ : (fun ω ↦ φ₁ (U ω, V ω)) = fun ω ↦
      (max |X₁ ω| |Y₁ ω|) ^ (m - 2) * (min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ^ (p - 1) := by
    ext ω; dsimp only [φ₁, U, V]; have hY : c * X₁ ω + (Y₁ ω - c * X₁ ω) = Y₁ ω := by ring
    rw [hY]
  have hcomp₂ : (fun ω ↦ φ₂ (U ω, V ω)) = fun ω ↦
      (max |X₁ ω| |Y₁ ω|) ^ (m - 2) * (min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ^ (p - 2) *
        (1 - min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) := by
    ext ω; dsimp only [φ₂, U, V]; have hY : c * X₁ ω + (Y₁ ω - c * X₁ ω) = Y₁ ω := by ring
    rw [hY]
  have hint₁_P : Integrable (fun ω ↦ (max |X₁ ω| |Y₁ ω|) ^ (m - 2) *
      (min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ^ (p - 1)) P := by
    rw [← hcomp₁]
    exact (integrable_map_measure hφ₁_meas.aestronglyMeasurable hUV_gauss.aemeasurable).mp
      hφ₁_wd_int
  have hint₂_P : Integrable (fun ω ↦ (max |X₁ ω| |Y₁ ω|) ^ (m - 2) *
      (min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ^ (p - 2) *
      (1 - min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|)) P := by
    rw [← hcomp₂]
    exact (integrable_map_measure hφ₂_meas.aestronglyMeasurable hUV_gauss.aemeasurable).mp
      hφ₂_wd_int
  have hmax_v : max vX vY = vX := max_eq_left hv_le
  have hnorm_nn : 0 ≤ norm_const := by positivity
  have hint₁_eq : (∫ ω, (max |X₁ ω| |Y₁ ω|) ^ (m - 2) *
      (min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ^ (p - 1) ∂P) =
      norm_const * ∫ q, (max |q.1| |c * q.1 + q.2|) ^ (m - 2) *
        (min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|) ^ (p - 1) *
        Real.exp (-c₁ * q.1 ^ 2 - c₂ * q.2 ^ 2) ∂(volume.prod volume) := by
    rw [← hcomp₁, ← integral_map hUV_gauss.aemeasurable hφ₁_meas.aestronglyMeasurable,
      hmapUV, integral_withDensity_eq_integral_toReal_smul hpdf_meas hpdf_lt_top,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only [φ₁]; rw [smul_eq_mul, hpdf_eq q]; ring
  have hint₂_eq : (∫ ω, (max |X₁ ω| |Y₁ ω|) ^ (m - 2) *
      (min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ^ (p - 2) *
      (1 - min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ∂P) =
      norm_const * ∫ q, (max |q.1| |c * q.1 + q.2|) ^ (m - 2) *
        (min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|) ^ (p - 2) *
        (1 - min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|) *
        Real.exp (-c₁ * q.1 ^ 2 - c₂ * q.2 ^ 2) ∂(volume.prod volume) := by
    rw [← hcomp₂, ← integral_map hUV_gauss.aemeasurable hφ₂_meas.aestronglyMeasurable,
      hmapUV, integral_withDensity_eq_integral_toReal_smul hpdf_meas hpdf_lt_top,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only [φ₂]; rw [smul_eq_mul, hpdf_eq q]; ring
  refine ⟨hae_strict, hint₁_P, ?_, hint₂_P, ?_⟩
  · rw [hint₁_eq]
    calc
      norm_const * ∫ q, (max |q.1| |c * q.1 + q.2|) ^ (m - 2) *
          (min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|) ^ (p - 1) *
          Real.exp (-c₁ * q.1 ^ 2 - c₂ * q.2 ^ 2) ∂(volume.prod volume)
          ≤ norm_const * ((2 * Real.Gamma (m / 2) / p) * (c₁ ^ (-m / 2) + c₃ ^ (-m / 2))) :=
        mul_le_mul_of_nonneg_left hK₁_le hnorm_nn
      _ ≤ norm_const * ((2 * Real.Gamma (m / 2) / p) * (2 * (8 : ℝ) ^ (m / 2) * vX ^ (m / 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_pow_le (by positivity)) hnorm_nn
      _ = bivariateMaxMinConst m * scale / p := by
        dsimp only [scale, vX, vY, ρ] at *
        rw [hnorm_eq, bivariateMaxMinConst_def, hmax_v]
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hsq_ne : √(Var[X₁; P] * Var[Y₁; P] * (1 - corr X₁ Y₁ P ^ 2)) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos (mul_pos hvarX hvarY) h1mρ2_pos)).ne'
        have hp_ne : p ≠ 0 := by linarith
        field_simp [hpi_ne, hsq_ne, hp_ne]
  · rw [hint₂_eq]
    calc
      norm_const * ∫ q, (max |q.1| |c * q.1 + q.2|) ^ (m - 2) *
          (min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|) ^ (p - 2) *
          (1 - min |q.1| |c * q.1 + q.2| / max |q.1| |c * q.1 + q.2|) *
          Real.exp (-c₁ * q.1 ^ 2 - c₂ * q.2 ^ 2) ∂(volume.prod volume)
          ≤ norm_const * ((2 * Real.Gamma (m / 2) / (p * (p - 1))) *
              (c₁ ^ (-m / 2) + c₃ ^ (-m / 2))) :=
        mul_le_mul_of_nonneg_left hK₂_le hnorm_nn
      _ ≤ norm_const * ((2 * Real.Gamma (m / 2) / (p * (p - 1))) *
            (2 * (8 : ℝ) ^ (m / 2) * vX ^ (m / 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_pow_le (by positivity)) hnorm_nn
      _ = bivariateMaxMinConst m * scale / (p * (p - 1)) := by
        dsimp only [scale, vX, vY, ρ] at *
        rw [hnorm_eq, bivariateMaxMinConst_def, hmax_v]
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hsq_ne : √(Var[X₁; P] * Var[Y₁; P] * (1 - corr X₁ Y₁ P ^ 2)) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos (mul_pos hvarX hvarY) h1mρ2_pos)).ne'
        have hp_ne : p ≠ 0 := by linarith
        have hp1_ne : p - 1 ≠ 0 := by linarith
        field_simp [hpi_ne, hsq_ne, hp_ne, hp1_ne]

/-- **Bivariate Gaussian max/min ratio moment bounds (general joint-law form).** Suppose
`(X₁, Y₁)` is a centered jointly Gaussian pair with positive variances and `|corr X₁ Y₁ P| < 1`.
Then almost surely `0 < min(|X₁|, |Y₁|) < max(|X₁|, |Y₁|)`, and for all `m > 0` and `p > 1`, both
moment expectations in Lemma 2 are integrable and bounded by `bivariateMaxMinConst m * scale / p`
and `bivariateMaxMinConst m * scale / (p * (p - 1))`, where
`scale = (max Var[X₁] Var[Y₁]) ^ (m / 2) / √(Var[X₁] * Var[Y₁] * (1 - corr X₁ Y₁ ^ 2))`. -/
theorem bivariate_gaussian_max_min_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ Y₁ : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ (X₁ ω, Y₁ ω)) P)
    (hmeanX : ∫ ω, X₁ ω ∂P = 0) (hmeanY : ∫ ω, Y₁ ω ∂P = 0)
    (hvarX : 0 < Var[X₁; P]) (hvarY : 0 < Var[Y₁; P])
    (hcorr : |corr X₁ Y₁ P| < 1)
    {m p : ℝ} (hm : 0 < m) (hp : 1 < p) :
    let scale := (max Var[X₁; P] Var[Y₁; P]) ^ (m / 2) /
      √(Var[X₁; P] * Var[Y₁; P] * (1 - corr X₁ Y₁ P ^ 2))
    (∀ᵐ ω ∂P, 0 < min |X₁ ω| |Y₁ ω| ∧ min |X₁ ω| |Y₁ ω| < max |X₁ ω| |Y₁ ω|) ∧
      Integrable (fun ω ↦ (max |X₁ ω| |Y₁ ω|) ^ (m - 2) *
        (min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ^ (p - 1)) P ∧
      (∫ ω, (max |X₁ ω| |Y₁ ω|) ^ (m - 2) *
          (min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ^ (p - 1) ∂P) ≤
        bivariateMaxMinConst m * scale / p ∧
      Integrable (fun ω ↦ (max |X₁ ω| |Y₁ ω|) ^ (m - 2) *
        (min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ^ (p - 2) *
        (1 - min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|)) P ∧
      (∫ ω, (max |X₁ ω| |Y₁ ω|) ^ (m - 2) *
          (min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ^ (p - 2) *
          (1 - min |X₁ ω| |Y₁ ω| / max |X₁ ω| |Y₁ ω|) ∂P) ≤
        bivariateMaxMinConst m * scale / (p * (p - 1)) := by
  rcases le_total Var[Y₁; P] Var[X₁; P] with hle | hle
  · exact bivariate_gaussian_max_min_bounds_of_le hXY hmeanX hmeanY hvarX hvarY hle hcorr hm hp
  · -- Swap `X₁` and `Y₁`: `max`, `min`, and `scale` are symmetric!
    let L_swap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have hYX : HasGaussianLaw (fun ω ↦ (Y₁ ω, X₁ ω)) P := hXY.map_fun L_swap
    have hcorr' : |corr Y₁ X₁ P| < 1 := by rwa [corr_comm]
    have hres := bivariate_gaussian_max_min_bounds_of_le hYX hmeanY hmeanX hvarY hvarX hle hcorr'
      hm hp
    have hscale_eq : (max Var[Y₁; P] Var[X₁; P]) ^ (m / 2) /
        √(Var[Y₁; P] * Var[X₁; P] * (1 - corr Y₁ X₁ P ^ 2)) =
        (max Var[X₁; P] Var[Y₁; P]) ^ (m / 2) /
          √(Var[X₁; P] * Var[Y₁; P] * (1 - corr X₁ Y₁ P ^ 2)) := by
      rw [max_comm Var[Y₁; P], mul_comm Var[Y₁; P], corr_comm]
    dsimp only [BivariateMaxMinBoundStmt] at hres
    simp_rw [min_comm |Y₁ _|, max_comm |Y₁ _|, hscale_eq] at hres
    exact hres

/-- Existential constant formulation matching the statement of Lemma 2: for every `m > 0`, there
exists `C = bivariateMaxMinConst m > 0` depending only on `m` such that the two bivariate Gaussian
ratio moment bounds hold for all `p > 1`. -/
theorem exists_const_bivariate_gaussian_max_min_bounds {m : ℝ} (hm : 0 < m) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ Y₁ : Ω → ℝ},
      HasGaussianLaw (fun ω ↦ (X₁ ω, Y₁ ω)) P →
      (∫ ω, X₁ ω ∂P = 0) → (∫ ω, Y₁ ω ∂P = 0) →
      0 < Var[X₁; P] → 0 < Var[Y₁; P] → |corr X₁ Y₁ P| < 1 →
      ∀ {p : ℝ}, 1 < p →
        BivariateMaxMinBoundStmt P X₁ Y₁ C m p :=
  ⟨bivariateMaxMinConst m, bivariateMaxMinConst_pos hm,
    fun {_} _ {_ _ _} hXY hmX hmY hvX hvY hc {_} hp ↦
      bivariate_gaussian_max_min_bounds hXY hmX hmY hvX hvY hc hm hp⟩

/-- **Linear standard-Gaussian specialization (`\label{lemmaint2}` verbatim form).** If
`g : Ω → EuclideanSpace ℝ (Fin n)` has standard Gaussian law `multivariateGaussian 0 1` under `P`
and `X₁ ω = ∑ i, M₁ i * g ω i`, `Y₁ ω = ∑ i, M₂ i * g ω i` for nonzero deterministic row vectors
`M₁, M₂ : Fin n → ℝ` with `|corr X₁ Y₁ P| < 1`, then the two ratio moment bounds hold with
`C(m) = bivariateMaxMinConst m`. -/
theorem bivariate_gaussian_linear_stdGaussian_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {g : Ω → EuclideanSpace ℝ (Fin n)} (hg : HasLaw g (multivariateGaussian 0 1) P)
    {M₁ M₂ : Fin n → ℝ} (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0)
    (hcorr : |corr (fun ω ↦ ∑ i : Fin n, M₁ i * g ω i)
      (fun ω ↦ ∑ i : Fin n, M₂ i * g ω i) P| < 1)
    {m p : ℝ} (hm : 0 < m) (hp : 1 < p) :
    let X₁ : Ω → ℝ := fun ω ↦ ∑ i : Fin n, M₁ i * g ω i
    let Y₁ : Ω → ℝ := fun ω ↦ ∑ i : Fin n, M₂ i * g ω i
    BivariateMaxMinBoundStmt P X₁ Y₁ (bivariateMaxMinConst m) m p := by
  intro X₁ Y₁
  have : IsProbabilityMeasure P := hg.isProbabilityMeasure
  let L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i : Fin n, M₁ i • EuclideanSpace.proj (𝕜 := ℝ) i
  let L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i : Fin n, M₂ i • EuclideanSpace.proj (𝕜 := ℝ) i
  have hX₁_eq : X₁ = fun ω ↦ L₁ (g ω) := by
    ext ω; simp [X₁, L₁]
  have hY₁_eq : Y₁ = fun ω ↦ L₂ (g ω) := by
    ext ω; simp [Y₁, L₂]
  have hXY : HasGaussianLaw (fun ω ↦ (X₁ ω, Y₁ ω)) P := by
    rw [hX₁_eq, hY₁_eq]
    exact hg.hasGaussianLaw.map_fun (L₁.prod L₂)
  have hcoord_mem (i : Fin n) : MemLp (fun ω ↦ g ω i) 2 P :=
    memLp_two_coord_of_hasLaw_multivariateGaussian hg i
  have hint_g : Integrable g P := by
    have hm_id : Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (multivariateGaussian 0 1) := IsGaussian.integrable_id
    have hm_map : Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (P.map g) := by rwa [hg.map_eq]
    exact (integrable_map_measure hm_map.aestronglyMeasurable hg.aemeasurable).mp hm_map
  have hmap_int : ∫ ω, g ω ∂P = 0 := by
    change ∫ ω, id (g ω) ∂P = 0
    rw [← integral_map hg.aemeasurable aestronglyMeasurable_id, hg.map_eq]
    exact integral_id_multivariateGaussian'
  have hmeanX : ∫ ω, X₁ ω ∂P = 0 := by
    rw [hX₁_eq, L₁.integral_comp_comm hint_g, hmap_int, map_zero]
  have hmeanY : ∫ ω, Y₁ ω ∂P = 0 := by
    rw [hY₁_eq, L₂.integral_comp_comm hint_g, hmap_int, map_zero]
  have hcov_coord (i j : Fin n) :
      cov[fun ω ↦ g ω i, fun ω ↦ g ω j; P] = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    have hmem_id : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
        (multivariateGaussian 0 1) := IsGaussian.memLp_two_id
    have h1 : cov[fun ω ↦ g ω i, fun ω ↦ g ω j; P] =
        cov[fun x : EuclideanSpace ℝ (Fin n) ↦ x i,
          fun x : EuclideanSpace ℝ (Fin n) ↦ x j; P.map g] := by
      have hm_i : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) (P.map g) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      have hm_j : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) (P.map g) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
      exact (covariance_map hm_i hm_j hg.aemeasurable).symm
    have hbil := TauCeti.covarianceBilin_eq_covMatrix (multivariateGaussian 0 (1 : Matrix _ _ ℝ))
      hmem_id (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [covarianceBilin_multivariateGaussian Matrix.PosSemidef.one,
      EuclideanSpace.inner_single_left] at hbil
    rw [h1, hg.map_eq,
      ← TauCeti.covMatrix_apply (μ := multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) i j]
    simpa [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero] using hbil.symm
  have hvar_lin (M : Fin n → ℝ) (hM : M ≠ 0) :
      0 < Var[fun ω ↦ ∑ i : Fin n, M i * g ω i; P] := by
    let f : Fin n → Ω → ℝ := fun i ω ↦ M i * g ω i
    have hf_mem (i : Fin n) : MemLp (f i) 2 P := (hcoord_mem i).const_mul (M i)
    rw [← covariance_self (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hf_mem i).aemeasurable),
      covariance_fun_sum_fun_sum hf_mem hf_mem]
    simp_rw [f, covariance_const_mul_left, covariance_const_mul_right, hcov_coord, Matrix.one_apply]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← sq]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hM
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (M i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  exact bivariate_gaussian_max_min_bounds hXY hmeanX hmeanY (hvar_lin M₁ hM₁) (hvar_lin M₂ hM₂)
    hcorr hm hp

end Papers.arxiv_2504_12478
