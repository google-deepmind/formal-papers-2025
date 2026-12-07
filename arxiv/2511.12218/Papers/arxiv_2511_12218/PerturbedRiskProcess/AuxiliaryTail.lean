module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lazaros Kanellopoulos, "Some continuity
   estimates for ruin probability and other ruin-related quantities", arXiv:2511.12218,
   https://arxiv.org/abs/2511.12218. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Renewal.CramerLundberg
public import PaperLib.Probability.Renewal.IntegratedTail.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Power

import PaperLib.Probability.Renewal.IntegratedTail.Laplace
import PaperLib.Probability.Renewal.PollaczekKhinchine.Volterra
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Convolution.Density
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Perturbed Risk Process Auxiliary Compound-Geometric Tail and Renewal Operator

This module formalizes the oscillation record law `H_1 = Exp(c / D)`, the claim-oscillation
convolution `A = H_1 * H_2` with density `a`, Tsai's compound-geometric auxiliary survival tail
`\overline{K}(u)` (eq. 23), the total ruin convolution tail `\overline{K * H_1}(u)` (eq. 24),
the defective renewal equation (eq. 25), and the renewal operator `T_d` (eq. 26) from Section 4
and Section 4.1 of Lazaros Kanellopoulos, *"Some continuity estimates for ruin probability and
other ruin-related quantities"* (`arXiv:2511.12218v1`), in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2511.12218».oscillationLaw`, `Papers.«arxiv-2511.12218».oscillationDensity`,
  `Papers.«arxiv-2511.12218».oscillationTail`, `Papers.«arxiv-2511.12218».oscillationClaimDensity`,
  `Papers.«arxiv-2511.12218».oscillationClaimLaw`, `Papers.«arxiv-2511.12218».oscillationClaimTail`.
* `Papers.«arxiv-2511.12218».perturbedAuxTail`,
  `Papers.«arxiv-2511.12218».perturbedConvolutionTail`,
  `Papers.«arxiv-2511.12218».perturbedAuxTail_zero`,
  `Papers.«arxiv-2511.12218».perturbedAuxTail_bounds`,
  `Papers.«arxiv-2511.12218».perturbedAuxTail_eq_renewal`,
  `Papers.«arxiv-2511.12218».perturbedConvolutionTail_eq_tsum`.
* `Papers.«arxiv-2511.12218».perturbedRenewalOp`,
  `Papers.«arxiv-2511.12218».perturbedRenewalOp_mem_unitInterval`.

## Source correspondence

* Section 4, eqs. (23)–(24) (lines 625–634):
  `oscillationLaw`, `oscillationDensity`, `oscillationTail`, `oscillationClaimDensity`,
  `oscillationClaimLaw`, `oscillationClaimTail`, `perturbedAuxTail`,
  `perturbedConvolutionTail`, `perturbedConvolutionTail_eq_tsum`.
* Section 4.1, eqs. (25)–(26) (lines 656–672):
  `perturbedAuxTail_eq_renewal`, `perturbedRenewalOp`, `perturbedRenewalOp_mem_unitInterval`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory.Measure
open scoped Convolution ENNReal NNReal Topology

namespace Papers.arxiv_2511_12218

/-! ### Section 1: Oscillation Record Law and Claim-Oscillation Convolution -/

section OscillationAndClaimLaw

/-- Oscillation record-high law `H_1 = Exp(c / D)` where `D = σ^2 / 2`. -/
def oscillationLaw (c D : ℝ) : Measure ℝ := expMeasure (c / D)

/-- Function-level unfolding of `oscillationLaw`. -/
theorem oscillationLaw_def (c : ℝ) : oscillationLaw c = fun D ↦ expMeasure (c / D) := (rfl)

/-- Pointwise evaluation of `oscillationLaw`. -/
@[simp, grind =]
theorem oscillationLaw_apply (c D : ℝ) : oscillationLaw c D = expMeasure (c / D) := (rfl)

/-- Lebesgue density `h_1(t) = (c / D) e^{-(c / D) t} 1_{t > 0}` of `oscillationLaw c D`. -/
def oscillationDensity (c D t : ℝ) : ℝ :=
  if 0 < t then (c / D) * Real.exp (-(c / D) * t) else 0

/-- Function-level unfolding of `oscillationDensity`. -/
theorem oscillationDensity_def (c D : ℝ) :
    oscillationDensity c D = fun t ↦ if 0 < t then (c / D) * Real.exp (-(c / D) * t) else 0 :=
  (rfl)

/-- Pointwise evaluation of `oscillationDensity`. -/
@[simp, grind =]
theorem oscillationDensity_apply (c D t : ℝ) :
    oscillationDensity c D t = if 0 < t then (c / D) * Real.exp (-(c / D) * t) else 0 := (rfl)

/-- Survival tail `\overline{H}_1(u) = e^{-(c / D) u}` for `u ≥ 0` (`1` for `u < 0`). -/
def oscillationTail (c D u : ℝ) : ℝ :=
  if 0 ≤ u then Real.exp (-(c / D) * u) else 1

/-- Function-level unfolding of `oscillationTail`. -/
theorem oscillationTail_def (c D : ℝ) :
    oscillationTail c D = fun u ↦ if 0 ≤ u then Real.exp (-(c / D) * u) else 1 := (rfl)

/-- Pointwise evaluation of `oscillationTail`. -/
@[simp, grind =]
theorem oscillationTail_apply (c D u : ℝ) :
    oscillationTail c D u = if 0 ≤ u then Real.exp (-(c / D) * u) else 1 := (rfl)

/-- Density `a(t) = \int_0^t (c / D) e^{-(c / D)(t - z)} f_e(z)\,dz` of `A = H_1 * H_2`. -/
def oscillationClaimDensity (c D : ℝ) (μX : Measure ℝ) (t : ℝ) : ℝ :=
  if 0 < t then
    ∫ z in Set.Ioc 0 t, (c / D) * Real.exp (-(c / D) * (t - z)) * integratedTailDensity μX z
  else 0

/-- Function-level unfolding of `oscillationClaimDensity`. -/
theorem oscillationClaimDensity_def (c D : ℝ) (μX : Measure ℝ) :
    oscillationClaimDensity c D μX = fun t ↦ if 0 < t then
      ∫ z in Set.Ioc 0 t, (c / D) * Real.exp (-(c / D) * (t - z)) * integratedTailDensity μX z
    else 0 := (rfl)

/-- Pointwise evaluation of `oscillationClaimDensity`. -/
@[simp, grind =]
theorem oscillationClaimDensity_apply (c D : ℝ) (μX : Measure ℝ) (t : ℝ) :
    oscillationClaimDensity c D μX t = if 0 < t then
      ∫ z in Set.Ioc 0 t, (c / D) * Real.exp (-(c / D) * (t - z)) * integratedTailDensity μX z
    else 0 := (rfl)

/-- Claim-oscillation record law `A = H_1 * H_2` with Lebesgue density `a`. -/
def oscillationClaimLaw (c D : ℝ) (μX : Measure ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (max (oscillationClaimDensity c D μX t) 0))

/-- Structural unfolding of `oscillationClaimLaw`. -/
theorem oscillationClaimLaw_def (c D : ℝ) (μX : Measure ℝ) :
    oscillationClaimLaw c D μX =
      volume.withDensity (fun t ↦ ENNReal.ofReal (max (oscillationClaimDensity c D μX t) 0)) :=
  (rfl)

/-- Pointwise evaluation of `oscillationClaimLaw`. -/
@[simp, grind =]
theorem oscillationClaimLaw_apply (c D : ℝ) (μX : Measure ℝ) :
    oscillationClaimLaw c D μX =
      volume.withDensity (fun t ↦ ENNReal.ofReal (max (oscillationClaimDensity c D μX t) 0)) :=
  (rfl)

/-- Survival tail `\overline{A}(u) = A((u, \infty))` of `oscillationClaimLaw`. -/
def oscillationClaimTail (c D : ℝ) (μX : Measure ℝ) (u : ℝ) : ℝ :=
  (oscillationClaimLaw c D μX).real (Set.Ioi u)

/-- Function-level unfolding of `oscillationClaimTail`. -/
theorem oscillationClaimTail_def (c D : ℝ) (μX : Measure ℝ) :
    oscillationClaimTail c D μX = fun u ↦ (oscillationClaimLaw c D μX).real (Set.Ioi u) := (rfl)

/-- Pointwise evaluation of `oscillationClaimTail`. -/
@[simp, grind =]
theorem oscillationClaimTail_apply (c D : ℝ) (μX : Measure ℝ) (u : ℝ) :
    oscillationClaimTail c D μX u = (oscillationClaimLaw c D μX).real (Set.Ioi u) := (rfl)

/-- `oscillationLaw c D` is a probability measure whenever `0 < c` and `0 < D`. -/
theorem isProbabilityMeasure_oscillationLaw {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    IsProbabilityMeasure (oscillationLaw c D) :=
  isProbabilityMeasure_expMeasure (div_pos hc hD)

/-- Nonnegativity of `oscillationDensity c D t`. -/
theorem oscillationDensity_nonneg {c D : ℝ} (hc : 0 < c) (hD : 0 < D) (t : ℝ) :
    0 ≤ oscillationDensity c D t := by
  rw [oscillationDensity_apply]; split_ifs <;> positivity

/-- Measurability of `oscillationDensity c D`. -/
theorem measurable_oscillationDensity (c D : ℝ) : Measurable (oscillationDensity c D) := by
  rw [oscillationDensity_def]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Density representation of `oscillationLaw c D`. -/
theorem oscillationLaw_eq_withDensity (c D : ℝ) :
    oscillationLaw c D =
      volume.withDensity (fun t ↦ ENNReal.ofReal (oscillationDensity c D t)) := by
  rw [oscillationLaw_apply, TauCeti.Probability.expMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 0 by rw [ae_iff]; simp] with t ht0
  rw [exponentialPDF_eq, oscillationDensity_apply]
  rcases lt_or_gt_of_ne ht0 with ht | ht
  · rw [ite_eq_right (not_le.mpr ht), ite_eq_right (not_lt.mpr ht.le)]
  · rw [ite_eq_left ht.le, ite_eq_left ht, neg_mul]

/-- Survival tail identity `(oscillationLaw c D).real (Set.Ioi u) = oscillationTail c D u`. -/
theorem oscillationLaw_real_Ioi {c D : ℝ} (hc : 0 < c) (hD : 0 < D) (u : ℝ) :
    (oscillationLaw c D).real (Set.Ioi u) = oscillationTail c D u := by
  rw [oscillationLaw_apply, TauCeti.Probability.measureReal_Ioi_expMeasure (div_pos hc hD) u,
    oscillationTail_apply, neg_mul]

/-- Lebesgue integrability of `oscillationDensity c D`. -/
theorem integrable_oscillationDensity {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    Integrable (oscillationDensity c D) volume := by
  let _ : IsProbabilityMeasure (oscillationLaw c D) := isProbabilityMeasure_oscillationLaw hc hD
  exact TauCeti.Probability.integrable_of_eq_withDensity (oscillationLaw_eq_withDensity c D)
    (measurable_oscillationDensity c D).aemeasurable (ae_of_all _ (oscillationDensity_nonneg hc hD))

/-- Survival probability `1 - \int_0^u f(t)\,dt` for a nonnegative density `f` on `(0, \infty)`. -/
theorem prob_withDensity_Ioi_eq_one_sub {f : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hf_nn : ∀ t, 0 ≤ f t) (hf_nonpos : ∀ t ≤ 0, f t = 0) (hf_int : Integrable f volume)
    (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) {u : ℝ} (_hu : 0 ≤ u) :
    μ.real (Set.Ioi u) = 1 - ∫ t in Set.Ioc 0 u, f t := by
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, hμ,
    TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hf_nn) measurableSet_Iic
      hf_int.aemeasurable.restrict,
    ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
  congr 2; ext t
  by_cases ht0 : t ≤ 0
  · simp [hf_nonpos t ht0, not_lt.mpr ht0]
  · have htpos : 0 < t := lt_of_not_ge ht0
    by_cases htu : t ≤ u <;> simp [htpos, htu]

/-- Partition `\int_0^u f + \int_u^\infty f = 1` for a density supported on `(0, \infty)`. -/
theorem prob_withDensity_Ioc_add_Ioi {f : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hf_nn : ∀ t, 0 ≤ f t) (hf_nonpos : ∀ t ≤ 0, f t = 0) (hf_int : Integrable f volume)
    (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) {u : ℝ} (hu : 0 ≤ u) :
    (∫ t in Set.Ioc 0 u, f t) + (∫ t in Set.Ioi u, f t) = 1 := by
  rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn, Set.Ioc_union_Ioi_eq_Ioi hu,
    ← TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hf_nn) measurableSet_Ioi
      hf_int.aemeasurable.restrict, ← hμ, ← Set.compl_Iic, measureReal_compl measurableSet_Iic,
    probReal_univ, hμ, TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hf_nn)
      measurableSet_Iic hf_int.aemeasurable.restrict,
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hf_nonpos t ht, sub_zero]

/-- Nonnegativity of `oscillationClaimDensity c D μX t`. -/
theorem oscillationClaimDensity_nonneg {c D : ℝ} {μX : Measure ℝ}
    (hc : 0 < c) (hD : 0 < D) (_hm : 0 ≤ ∫ x, x ∂μX) (t : ℝ) :
    0 ≤ oscillationClaimDensity c D μX t := by
  rw [oscillationClaimDensity_apply]
  split_ifs
  · exact setIntegral_nonneg measurableSet_Ioc fun z _ ↦
      mul_nonneg (by positivity) (integratedTailDensity_nonneg μX z)
  · exact le_rfl

/-- Measurability of `oscillationClaimDensity c D μX`. -/
theorem measurable_oscillationClaimDensity (c D : ℝ) (μX : Measure ℝ) :
    Measurable (oscillationClaimDensity c D μX) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ if 0 < p.2 ∧ p.2 ≤ p.1 then
    (c / D) * Real.exp (-(c / D) * (p.1 - p.2)) * integratedTailDensity μX p.2 else 0
  have hF_meas : Measurable F :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
      ((((measurable_fst.sub measurable_snd).const_mul (-(c / D))).exp.const_mul (c / D)).mul
        ((measurable_integratedTailDensity μX).comp measurable_snd)) measurable_const
  have h_eq : oscillationClaimDensity c D μX = fun t ↦ if 0 < t then ∫ z, F (t, z) else 0 := by
    ext t; rw [oscillationClaimDensity_apply]
    split_ifs with ht
    · rw [← integral_indicator measurableSet_Ioc]; congr 1; ext z
      by_cases hz : z ∈ Set.Ioc 0 t
      · rw [Set.indicator_of_mem hz]; dsimp only [F]; exact (ite_eq_left hz).symm
      · rw [Set.indicator_of_notMem hz]; dsimp only [F]; exact (ite_eq_right hz).symm
    · rfl
  rw [h_eq]
  exact Measurable.ite measurableSet_Ioi hF_meas.stronglyMeasurable.integral_prod_right'.measurable
    measurable_const

/-- Convolution identity for `oscillationClaimLaw c D μX`. -/
theorem oscillationClaimLaw_eq_conv {c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (hc : 0 < c) (hD : 0 < D) :
    oscillationClaimLaw c D μX = (oscillationLaw c D) ∗ integratedTailMeasure μX := by
  let _ : IsProbabilityMeasure (oscillationLaw c D) := isProbabilityMeasure_oscillationLaw hc hD
  have hm : 0 ≤ ∫ x, x ∂μX :=
    integral_nonneg_of_ae (by simpa [Filter.EventuallyLE, ae_iff, Set.Iio_def] using h_supp)
  have hg_bdd : ∀ᵐ z ∂volume, ‖oscillationDensity c D z‖ ≤ c / D := ae_of_all _ fun z ↦ by
    rw [Real.norm_of_nonneg (oscillationDensity_nonneg hc hD z), oscillationDensity_apply]
    split_ifs with hz
    · exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hz.le))
    · positivity
  have hconv_eq : (integratedTailDensity μX ⋆[mul ℝ ℝ, volume] oscillationDensity c D) =
      oscillationClaimDensity c D μX := by
    ext t; rw [convolution_def, oscillationClaimDensity_apply]; simp only [mul_apply']
    split_ifs with ht
    · rw [integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1; ext z
      by_cases hz : z ∈ Set.Ioo 0 t
      · rw [Set.indicator_of_mem hz, oscillationDensity_apply, ite_eq_left (sub_pos.mpr hz.2)]
        ring
      · rw [Set.indicator_of_notMem hz]
        by_cases hz0 : z ≤ 0
        · simp [integratedTailDensity_of_nonpos μX hz0]
        · have hzpos : 0 < z := lt_of_not_ge hz0
          have htz : t ≤ z := by
            simp only [Set.mem_Ioo, not_and_or, not_lt] at hz
            rcases hz with h1 | h2
            · linarith
            · exact h2
          simp [oscillationDensity_apply, show ¬ 0 < t - z by linarith]
    · refine integral_eq_zero_of_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz0 : z ≤ 0
      · simp [integratedTailDensity_of_nonpos μX hz0]
      · have hzpos : 0 < z := lt_of_not_ge hz0
        have ht0 : t ≤ 0 := le_of_not_gt ht
        simp [oscillationDensity_apply, show ¬ 0 < t - z by linarith]
  have h_ce : ConvolutionExists (integratedTailDensity μX) (oscillationDensity c D)
      (mul ℝ ℝ) volume :=
    convolutionExists_of_integrable_of_ae_norm_le (ContinuousLinearMap.mul ℝ ℝ)
      (integrable_integratedTailDensity h_int)
      (measurable_oscillationDensity c D).aestronglyMeasurable hg_bdd
  rw [Measure.conv_comm, oscillationLaw_eq_withDensity c D, integratedTailMeasure_def,
    conv_withDensity_ofReal_eq_withDensity_convolution
      (measurable_integratedTailDensity μX) (measurable_oscillationDensity c D)
      (integratedTailDensity_nonneg μX)
      (oscillationDensity_nonneg hc hD) (ae_of_all _ h_ce),
    hconv_eq, oscillationClaimLaw_def]
  exact withDensity_congr_ae (ae_of_all _ fun t ↦
    congrArg ENNReal.ofReal (max_eq_left (oscillationClaimDensity_nonneg hc hD hm t)))

/-- `oscillationClaimLaw c D μX` is a probability measure under equilibrium normalization. -/
theorem isProbabilityMeasure_oscillationClaimLaw {c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c) (hD : 0 < D) :
    IsProbabilityMeasure (oscillationClaimLaw c D μX) := by
  let _ : IsProbabilityMeasure (oscillationLaw c D) := isProbabilityMeasure_oscillationLaw hc hD
  let _ : IsProbabilityMeasure (integratedTailMeasure μX) :=
    isProbabilityMeasure_integratedTailMeasure h_supp h_int h_pos
  rw [oscillationClaimLaw_eq_conv h_supp h_int hc hD]; infer_instance

/-- Density representation of `oscillationClaimLaw c D μX` when `0 ≤ ∫ x, x ∂μX`. -/
theorem oscillationClaimLaw_eq_withDensity_of_nonneg {c D : ℝ} {μX : Measure ℝ}
    (hc : 0 < c) (hD : 0 < D) (hm : 0 ≤ ∫ x, x ∂μX) :
    oscillationClaimLaw c D μX =
      volume.withDensity (fun t ↦ ENNReal.ofReal (oscillationClaimDensity c D μX t)) := by
  rw [oscillationClaimLaw_def]
  exact withDensity_congr_ae (ae_of_all _ fun t ↦
    congrArg ENNReal.ofReal (max_eq_left (oscillationClaimDensity_nonneg hc hD hm t)))

/-- Lebesgue integrability of `oscillationClaimDensity c D μX`. -/
theorem integrable_oscillationClaimDensity {c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c) (hD : 0 < D) :
    Integrable (oscillationClaimDensity c D μX) volume := by
  let _ : IsProbabilityMeasure (oscillationClaimLaw c D μX) :=
    isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
  exact TauCeti.Probability.integrable_of_eq_withDensity
    (oscillationClaimLaw_eq_withDensity_of_nonneg hc hD h_pos.le)
    (measurable_oscillationClaimDensity c D μX).aemeasurable
    (ae_of_all _ (oscillationClaimDensity_nonneg hc hD h_pos.le))

/-- Total mass normalization `\int_0^\infty a(t)\,dt = 1` of `oscillationClaimDensity`. -/
theorem integral_oscillationClaimDensity_eq_one {c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c) (hD : 0 < D) :
    ∫ t in Set.Ioi (0 : ℝ), oscillationClaimDensity c D μX t = 1 := by
  let _ : IsProbabilityMeasure (oscillationClaimLaw c D μX) :=
    isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
  simpa using prob_withDensity_Ioc_add_Ioi (oscillationClaimDensity_nonneg hc hD h_pos.le)
    (fun t ht ↦ by rw [oscillationClaimDensity_apply, ite_eq_right (not_lt.mpr ht)])
    (integrable_oscillationClaimDensity h_supp h_int h_pos hc hD)
    (oscillationClaimLaw_eq_withDensity_of_nonneg hc hD h_pos.le) le_rfl

/-- Tail representation `\overline{A}(u) = 1 - \int_0^u a(t)\,dt` for `0 ≤ u`. -/
theorem oscillationClaimTail_eq_one_sub_integral {c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c) (hD : 0 < D) {u : ℝ} (hu : 0 ≤ u) :
    oscillationClaimTail c D μX u = 1 - ∫ t in Set.Ioc 0 u, oscillationClaimDensity c D μX t := by
  let _ : IsProbabilityMeasure (oscillationClaimLaw c D μX) :=
    isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
  exact prob_withDensity_Ioi_eq_one_sub (oscillationClaimDensity_nonneg hc hD h_pos.le)
    (fun t ht ↦ by rw [oscillationClaimDensity_apply, ite_eq_right (not_lt.mpr ht)])
    (integrable_oscillationClaimDensity h_supp h_int h_pos hc hD)
    (oscillationClaimLaw_eq_withDensity_of_nonneg hc hD h_pos.le) hu

end OscillationAndClaimLaw

/-! ### Section 2: Auxiliary Tail `\overline{K}(u)` and Tsai's Renewal Equation -/

section AuxiliaryTailAndRenewal

/-- Tsai's auxiliary compound-geometric tail `\overline{K}(u)` (Section 4, eq. 23). -/
def perturbedAuxTail (lam c D : ℝ) (μX : Measure ℝ) (u : ℝ) : ℝ :=
  if 0 ≤ u then
    (1 - claimLoadRatio lam μX c) * ∑' n : ℕ,
      claimLoadRatio lam μX c ^ (n + 1) *
        ((oscillationClaimLaw c D μX).convolutionPower (n + 1)).real (Set.Ioi u)
  else 1

/-- Function-level unfolding of `perturbedAuxTail`. -/
theorem perturbedAuxTail_def (lam c D : ℝ) (μX : Measure ℝ) :
    perturbedAuxTail lam c D μX = fun u ↦ if 0 ≤ u then
      (1 - claimLoadRatio lam μX c) * ∑' n : ℕ,
        claimLoadRatio lam μX c ^ (n + 1) *
          ((oscillationClaimLaw c D μX).convolutionPower (n + 1)).real (Set.Ioi u)
    else 1 := (rfl)

/-- Pointwise evaluation of `perturbedAuxTail`. -/
@[simp, grind =]
theorem perturbedAuxTail_apply (lam c D : ℝ) (μX : Measure ℝ) (u : ℝ) :
    perturbedAuxTail lam c D μX u = if 0 ≤ u then
      (1 - claimLoadRatio lam μX c) * ∑' n : ℕ,
        claimLoadRatio lam μX c ^ (n + 1) *
          ((oscillationClaimLaw c D μX).convolutionPower (n + 1)).real (Set.Ioi u)
    else 1 := (rfl)

/-- Ruin convolution tail `\overline{K * H_1}(u)` (Section 4, eq. 24). -/
def perturbedConvolutionTail (lam c D : ℝ) (μX : Measure ℝ) (u : ℝ) : ℝ :=
  if 0 ≤ u then
    oscillationTail c D u +
      ∫ t in Set.Ioc 0 u, perturbedAuxTail lam c D μX (u - t) * oscillationDensity c D t
  else 1

/-- Function-level unfolding of `perturbedConvolutionTail`. -/
theorem perturbedConvolutionTail_def (lam c D : ℝ) (μX : Measure ℝ) :
    perturbedConvolutionTail lam c D μX = fun u ↦ if 0 ≤ u then
      oscillationTail c D u +
        ∫ t in Set.Ioc 0 u, perturbedAuxTail lam c D μX (u - t) * oscillationDensity c D t
    else 1 := (rfl)

/-- Pointwise evaluation of `perturbedConvolutionTail`. -/
@[simp, grind =]
theorem perturbedConvolutionTail_apply (lam c D : ℝ) (μX : Measure ℝ) (u : ℝ) :
    perturbedConvolutionTail lam c D μX u = if 0 ≤ u then
      oscillationTail c D u +
        ∫ t in Set.Ioc 0 u, perturbedAuxTail lam c D μX (u - t) * oscillationDensity c D t
    else 1 := (rfl)

/-- Each positive convolution power of `oscillationClaimLaw` gives zero mass to `(-∞, 0]`. -/
theorem convolutionPower_oscillationClaimLaw_Iic_zero {c D : ℝ} {μX : Measure ℝ} (n : ℕ) :
    ((oscillationClaimLaw c D μX).convolutionPower (n + 1)) (Set.Iic 0) = 0 := by
  let A := oscillationClaimLaw c D μX
  let _ : SigmaFinite A := by
    dsimp only [A]; rw [oscillationClaimLaw_def]; exact SigmaFinite.withDensity_ofReal _
  have hA_Iic : A (Set.Iic 0) = 0 := by
    change (oscillationClaimLaw c D μX) (Set.Iic 0) = 0
    rw [oscillationClaimLaw_def, withDensity_apply _ measurableSet_Iic]
    exact (setLIntegral_congr_fun measurableSet_Iic fun t ht ↦ by
      rw [oscillationClaimDensity_apply, ite_eq_right (not_lt.mpr ht), max_self,
        ENNReal.ofReal_zero]).trans lintegral_zero
  have hIio : ∀ k : ℕ, (A.convolutionPower k) (Set.Iio 0) = 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        have hA0 : A (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self hA_Iic
        have hm : Measurable ((Set.Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞)) :=
          measurable_const.indicator measurableSet_Iio
        have hae_k : ∀ᵐ x ∂(A.convolutionPower k), 0 ≤ x := by
          rw [ae_iff]; simpa [Set.Iio_def, not_le] using ih
        have hae_A : ∀ᵐ y ∂A, 0 ≤ y := by
          rw [ae_iff]; simpa [Set.Iio_def, not_le] using hA0
        rw [← lintegral_indicator_one measurableSet_Iio,
          Measure.lintegral_convolutionPower_succ A k _ hm]
        refine (lintegral_eq_zero_iff (by fun_prop)).mpr ?_
        filter_upwards [hae_k] with x hx
        refine (lintegral_eq_zero_iff (hm.comp (measurable_const_add x))).mpr ?_
        filter_upwards [hae_A] with y hy
        simp [not_lt.mpr (add_nonneg hx hy)]
  have h0 : (A.convolutionPower (n + 1)) {0} = 0 :=
    Measure.convolutionPower_succ_absolutelyContinuous
      (withDensity_absolutelyContinuous _ _) n (measure_singleton 0)
  rw [← Set.Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl 0))
    (measurableSet_singleton 0), hIio (n + 1), h0, add_zero]

private lemma conv_withDensity_real_Ioi {f : ℝ → ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hf_meas : Measurable f) (hf_nn : ∀ t, 0 ≤ f t) (hf_nonpos : ∀ t ≤ 0, f t = 0)
    (hf_int : Integrable f volume)
    (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)))
    (hν : ν (Set.Iic 0) = 0) {u : ℝ} (hu : 0 ≤ u) :
    (μ ∗ ν).real (Set.Ioi u) =
      μ.real (Set.Ioi u) + ∫ t in Set.Ioc 0 u, ν.real (Set.Ioi (u - t)) * f t := by
  have hm_tail : Measurable fun t : ℝ ↦ ν.real (Set.Ioi (u - t)) :=
    ((Antitone.measurable fun _ _ h ↦ measure_mono (Set.Ioi_subset_Ioi h)).ennreal_toReal).comp
      (measurable_const.sub measurable_id)
  have h_prod_int : IntegrableOn (fun t ↦ ν.real (Set.Ioi (u - t)) * f t) (Set.Ioc 0 u) :=
    hf_int.integrableOn.mono' ((hm_tail.mul hf_meas).aestronglyMeasurable.restrict)
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (hf_nn t))]
        exact mul_le_of_le_one_left (hf_nn t) measureReal_le_one)
  have hm_set : Measurable ((Set.Ioi u).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Ioi
  have hm_ind : Measurable (Function.uncurry fun t s : ℝ ↦
      (Set.Ioi u).indicator (1 : ℝ → ℝ≥0∞) (t + s)) :=
    hm_set.comp (measurable_fst.add measurable_snd)
  have h_enn : (μ ∗ ν) (Set.Ioi u) =
      ENNReal.ofReal (μ.real (Set.Ioi u) + ∫ t in Set.Ioc 0 u, ν.real (Set.Ioi (u - t)) * f t) := by
    have hm_int : Measurable fun t : ℝ ↦
        ∫⁻ s, (Set.Ioi u).indicator (1 : ℝ → ℝ≥0∞) (t + s) ∂ν :=
      hm_ind.lintegral_prod_right'
    rw [← lintegral_indicator_one measurableSet_Ioi,
      Measure.lintegral_conv hm_set, hμ,
      lintegral_withDensity_eq_lintegral_mul _ hf_meas.ennreal_ofReal hm_int]
    have h_inner : ∀ t : ℝ, (∫⁻ s, (Set.Ioi u).indicator (1 : ℝ → ℝ≥0∞) (t + s) ∂ν) =
        ν (Set.Ioi (u - t)) := fun t ↦ by
      have hs : (fun s : ℝ ↦ (Set.Ioi u).indicator (1 : ℝ → ℝ≥0∞) (t + s)) =
          (Set.Ioi (u - t)).indicator 1 := by
        ext s; by_cases h : u < t + s
        · have : u - t < s := by linarith
          simp [h, this]
        · have : ¬ u - t < s := by linarith
          simp [h, this]
      have h_inner_aux : (∫⁻ s, (Set.Ioi u).indicator (1 : ℝ → ℝ≥0∞) (t + s) ∂ν) =
          ∫⁻ s, (Set.Ioi (u - t)).indicator 1 s ∂ν := by congr 1
      rw [h_inner_aux, lintegral_indicator_one measurableSet_Ioi]
    simp_rw [h_inner]
    simp only [Pi.mul_apply]
    have h_ioi : (∫⁻ t, ENNReal.ofReal (f t) * ν (Set.Ioi (u - t))) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (f t) * ν (Set.Ioi (u - t)) := by
      rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun t ↦ ?_
      by_cases ht : 0 < t
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, hf_nonpos t (not_lt.mp ht), ENNReal.ofReal_zero, zero_mul]
    rw [h_ioi, ← Set.Ioc_union_Ioi_eq_Ioi hu,
      lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
    have h_part1 : (∫⁻ t in Set.Ioc 0 u, ENNReal.ofReal (f t) * ν (Set.Ioi (u - t))) =
        ENNReal.ofReal (∫ t in Set.Ioc 0 u, ν.real (Set.Ioi (u - t)) * f t) := by
      rw [ofReal_integral_eq_lintegral_ofReal h_prod_int
        (ae_of_all _ fun t ↦ mul_nonneg measureReal_nonneg (hf_nn t))]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      rw [mul_comm, measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top ν _)]
    have h_part2 : (∫⁻ t in Set.Ioi u, ENNReal.ofReal (f t) * ν (Set.Ioi (u - t))) =
        ENNReal.ofReal (μ.real (Set.Ioi u)) := by
      have h_eq : (∫⁻ t in Set.Ioi u, ENNReal.ofReal (f t) * ν (Set.Ioi (u - t))) =
          ∫⁻ t in Set.Ioi u, ENNReal.ofReal (f t) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : u < t) ↦ ?_
        have h1 : ν (Set.Ioi (u - t)) = 1 := by
          rw [← Set.compl_Iic, prob_compl_eq_one_iff measurableSet_Iic]
          exact measure_mono_null (fun z hz ↦ hz.trans (by linarith)) hν
        rw [h1, mul_one]
      have h_wd : μ (Set.Ioi u) = ∫⁻ t in Set.Ioi u, ENNReal.ofReal (f t) := by
        rw [hμ, withDensity_apply _ measurableSet_Ioi]
      rw [h_eq, ← h_wd, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [h_part1, h_part2, ← ENNReal.ofReal_add (setIntegral_nonneg measurableSet_Ioc fun t _ ↦
      mul_nonneg measureReal_nonneg (hf_nn t)) measureReal_nonneg, add_comm, ← hμ]
  rw [measureReal_def, h_enn, ENNReal.toReal_ofReal (add_nonneg measureReal_nonneg
    (setIntegral_nonneg measurableSet_Ioc fun t _ ↦ mul_nonneg measureReal_nonneg (hf_nn t)))]

private lemma summable_claimLoad_convPower {lam c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hlam : 0 < lam) (hc : 0 < c) (hD : 0 < D)
    (h_net : claimLoadRatio lam μX c < 1) (w : ℝ) :
    Summable fun n : ℕ ↦
      claimLoadRatio lam μX c ^ (n + 1) *
        ((oscillationClaimLaw c D μX).convolutionPower (n + 1)).real (Set.Ioi w) := by
  let _ : IsProbabilityMeasure (oscillationClaimLaw c D μX) :=
    isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
  have hρ₀ : 0 ≤ claimLoadRatio lam μX c := claimLoadRatio_nonneg hlam.le hc.le h_supp
  have h_geom : Summable fun n : ℕ ↦ claimLoadRatio lam μX c ^ (n + 1) := by
    simpa only [pow_succ'] using
      (summable_geometric_of_lt_one hρ₀ h_net).mul_left (claimLoadRatio lam μX c)
  exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg hρ₀ _) measureReal_nonneg)
    (fun _ ↦ mul_le_of_le_one_right (pow_nonneg hρ₀ _) measureReal_le_one) h_geom

private lemma tsum_conv_withDensity_real_Ioi {lam c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    {f : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hlam : 0 < lam) (hc : 0 < c) (hD : 0 < D)
    (h_net : claimLoadRatio lam μX c < 1)
    (hf_meas : Measurable f) (hf_nn : ∀ t, 0 ≤ f t) (hf_nonpos : ∀ t ≤ 0, f t = 0)
    (hf_int : Integrable f volume)
    (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) {u : ℝ} (hu : 0 ≤ u) :
    (1 - claimLoadRatio lam μX c) * ∑' n : ℕ,
        claimLoadRatio lam μX c ^ (n + 1) *
          (μ ∗ (oscillationClaimLaw c D μX).convolutionPower (n + 1)).real (Set.Ioi u) =
      claimLoadRatio lam μX c * μ.real (Set.Ioi u) +
        ∫ t in Set.Ioc 0 u, perturbedAuxTail lam c D μX (u - t) * f t := by
  let A := oscillationClaimLaw c D μX
  let _ : IsProbabilityMeasure A :=
    isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
  set ρ := claimLoadRatio lam μX c
  have hρ₀ : 0 ≤ ρ := claimLoadRatio_nonneg hlam.le hc.le h_supp
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr h_net.le
  have h_geom1 : Summable fun n : ℕ ↦ (1 - ρ) * ρ ^ (n + 1) := by
    have h := (summable_geometric_of_lt_one hρ₀ h_net).mul_left ((1 - ρ) * ρ)
    exact h.congr fun n ↦ by ring
  have h_step : ∀ n : ℕ, (μ ∗ A.convolutionPower (n + 1)).real (Set.Ioi u) =
      μ.real (Set.Ioi u) +
        ∫ t in Set.Ioc 0 u, (A.convolutionPower (n + 1)).real (Set.Ioi (u - t)) * f t :=
    fun n ↦ conv_withDensity_real_Ioi hf_meas hf_nn hf_nonpos hf_int hμ
      (convolutionPower_oscillationClaimLaw_Iic_zero n) hu
  let F : ℕ → ℝ → ℝ := fun n t ↦
    (1 - ρ) * ρ ^ (n + 1) * ((A.convolutionPower (n + 1)).real (Set.Ioi (u - t)) * f t)
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioc 0 u)) := fun n ↦
    ((((Antitone.measurable fun _ _ h ↦ measure_mono (Set.Ioi_subset_Ioi h)).ennreal_toReal).comp
      (measurable_const.sub measurable_id)).mul hf_meas).const_mul
        _ |>.aestronglyMeasurable.restrict
  have hF_le : ∀ n t, ‖F n t‖ ≤ ((1 - ρ) * ρ ^ (n + 1)) * f t := fun n t ↦ by
    dsimp only [F]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h1ρ (pow_nonneg hρ₀ _))
      (mul_nonneg measureReal_nonneg (hf_nn t)))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hf_nn t) (measureReal_le_one (μ := A.convolutionPower (n + 1))))
      (mul_nonneg h1ρ (pow_nonneg hρ₀ (n + 1)))
  have hF_tsum_ne_top : (∑' n : ℕ, ∫⁻ t in Set.Ioc 0 u, ‖F n t‖ₑ) ≠ ⊤ := by
    have h_each : ∀ n : ℕ, (∫⁻ t in Set.Ioc 0 u, ‖F n t‖ₑ) ≤
        ENNReal.ofReal (((1 - ρ) * ρ ^ (n + 1)) * ∫ t in Set.Ioc 0 u, f t) := fun n ↦ by
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
        (hf_int.integrableOn.const_mul _) (ae_of_all _ fun t ↦
          mul_nonneg (mul_nonneg h1ρ (pow_nonneg hρ₀ _)) (hf_nn t))]
      exact setLIntegral_mono' measurableSet_Ioc fun t _ ↦ by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hF_le n t)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h_each)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (mul_nonneg h1ρ (pow_nonneg hρ₀ _))
      (setIntegral_nonneg measurableSet_Ioc fun t _ ↦ hf_nn t)) (h_geom1.mul_right _)]
    exact ENNReal.ofReal_ne_top
  have h_int_tsum := integral_tsum hF_meas hF_tsum_ne_top
  have h_tsum_eq : (∑' n : ℕ, (1 - ρ) * (ρ ^ (n + 1) *
      (μ ∗ (oscillationClaimLaw c D μX).convolutionPower (n + 1)).real (Set.Ioi u))) =
      ∑' n : ℕ, ((1 - ρ) * ρ ^ (n + 1) * μ.real (Set.Ioi u) +
        (1 - ρ) * ρ ^ (n + 1) *
          ∫ t in Set.Ioc 0 u, (A.convolutionPower (n + 1)).real (Set.Ioi (u - t)) * f t) :=
    tsum_congr fun n ↦ by dsimp only [A]; rw [h_step n]; ring
  rw [← tsum_mul_left, h_tsum_eq]
  have h_s1 : Summable fun n : ℕ ↦ (1 - ρ) * ρ ^ (n + 1) * μ.real (Set.Ioi u) := h_geom1.mul_right _
  have h_s2 : Summable fun n : ℕ ↦ (1 - ρ) * ρ ^ (n + 1) *
      ∫ t in Set.Ioc 0 u, (A.convolutionPower (n + 1)).real (Set.Ioi (u - t)) * f t := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (mul_nonneg h1ρ (pow_nonneg hρ₀ _))
      (setIntegral_nonneg measurableSet_Ioc fun t _ ↦ mul_nonneg measureReal_nonneg (hf_nn t)))
      (fun n ↦ mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ hf_int.integrableOn
        measurableSet_Ioc fun t _ ↦ mul_le_of_le_one_left (hf_nn t) measureReal_le_one)
        (mul_nonneg h1ρ (pow_nonneg hρ₀ _))) (h_geom1.mul_right (∫ t in Set.Ioc 0 u, f t))
    exact hf_int.integrableOn.mono'
      ((((Antitone.measurable fun _ _ h ↦ measure_mono (Set.Ioi_subset_Ioi h)).ennreal_toReal).comp
        (measurable_const.sub measurable_id)).mul hf_meas).aestronglyMeasurable.restrict
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (hf_nn t))]
        exact mul_le_of_le_one_left (hf_nn t) measureReal_le_one)
  rw [h_s1.tsum_add h_s2]
  have h_tsum_μ : (∑' n : ℕ, (1 - ρ) * ρ ^ (n + 1) * μ.real (Set.Ioi u)) =
      ρ * μ.real (Set.Ioi u) := by
    have h1 : (∑' n : ℕ, (1 - ρ) * ρ ^ (n + 1)) = ρ := by
      simp_rw [pow_succ']
      have h_geom_rho : (∑' n : ℕ, ρ * ρ ^ n) = ρ * ∑' n : ℕ, ρ ^ n := tsum_mul_left
      rw [tsum_mul_left, h_geom_rho, tsum_geometric_of_lt_one hρ₀ h_net]
      have h1ρ' : 1 - ρ ≠ 0 := sub_ne_zero.mpr h_net.ne'
      field_simp [h1ρ']
    rw [tsum_mul_right, h1]
  have h_tsum_int : (∑' n : ℕ, (1 - ρ) * ρ ^ (n + 1) *
      ∫ t in Set.Ioc 0 u, (A.convolutionPower (n + 1)).real (Set.Ioi (u - t)) * f t) =
      ∫ t in Set.Ioc 0 u, perturbedAuxTail lam c D μX (u - t) * f t := by
    simp_rw [← integral_const_mul]
    rw [← h_int_tsum]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [perturbedAuxTail_apply, ite_eq_left (sub_nonneg.mpr ht.2)]
    dsimp only [F]
    have h_rew : (fun n : ℕ ↦ (1 - ρ) * ρ ^ (n + 1) *
        ((A.convolutionPower (n + 1)).real (Set.Ioi (u - t)) * f t)) =
        fun n : ℕ ↦ ((1 - ρ) * f t) *
          (ρ ^ (n + 1) * (A.convolutionPower (n + 1)).real (Set.Ioi (u - t))) :=
      funext fun n ↦ by ring
    rw [h_rew, tsum_mul_left]; ring
  rw [h_tsum_μ, h_tsum_int]

private lemma one_sub_mul_tsum_pow_succ_eq {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (1 - ρ) * ∑' n : ℕ, ρ ^ (n + 1) = ρ := by
  simp_rw [pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_lt_one hρ₀ hρ₁]
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ₁.ne'
  field_simp [h1ρ]

/-- Zero-reserve identity `\overline{K}(0) = \lambda \mu / c = 1 / (1 + \theta)`. -/
theorem perturbedAuxTail_zero {lam c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hlam : 0 < lam) (hc : 0 < c) (hD : 0 < D)
    (h_net : claimLoadRatio lam μX c < 1) :
    perturbedAuxTail lam c D μX 0 = claimLoadRatio lam μX c := by
  let _ : IsProbabilityMeasure (oscillationClaimLaw c D μX) :=
    isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
  rw [perturbedAuxTail_apply, ite_eq_left le_rfl]
  have hterm : ∀ n : ℕ, claimLoadRatio lam μX c ^ (n + 1) *
      ((oscillationClaimLaw c D μX).convolutionPower (n + 1)).real (Set.Ioi 0) =
      claimLoadRatio lam μX c ^ (n + 1) := fun n ↦ by
    have h1 : ((oscillationClaimLaw c D μX).convolutionPower (n + 1)).real (Set.Ioi 0) = 1 := by
      rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, measureReal_def,
        convolutionPower_oscillationClaimLaw_Iic_zero n, ENNReal.toReal_zero, sub_zero]
    rw [h1, mul_one]
  simp_rw [hterm]
  exact one_sub_mul_tsum_pow_succ_eq (claimLoadRatio_nonneg hlam.le hc.le h_supp) h_net

/-- Unit-interval bounds `0 ≤ \overline{K}(u) ≤ 1` for all `u : ℝ`. -/
theorem perturbedAuxTail_bounds {lam c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hlam : 0 < lam) (hc : 0 < c) (hD : 0 < D)
    (h_net : claimLoadRatio lam μX c < 1) (u : ℝ) :
    0 ≤ perturbedAuxTail lam c D μX u ∧ perturbedAuxTail lam c D μX u ≤ 1 := by
  let _ : IsProbabilityMeasure (oscillationClaimLaw c D μX) :=
    isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
  set ρ := claimLoadRatio lam μX c
  have hρ₀ : 0 ≤ ρ := claimLoadRatio_nonneg hlam.le hc.le h_supp
  rw [perturbedAuxTail_apply]
  split_ifs with hu
  · have h_geom : Summable fun n : ℕ ↦ ρ ^ (n + 1) := by
      simpa only [pow_succ'] using (summable_geometric_of_lt_one hρ₀ h_net).mul_left ρ
    have h_sum := summable_claimLoad_convPower (D := D) h_supp h_int h_pos hlam hc hD h_net u
    refine ⟨mul_nonneg (sub_nonneg.mpr h_net.le) (tsum_nonneg fun _ ↦
      mul_nonneg (pow_nonneg hρ₀ _) measureReal_nonneg), ?_⟩
    calc (1 - ρ) * ∑' n : ℕ, ρ ^ (n + 1) *
          ((oscillationClaimLaw c D μX).convolutionPower (n + 1)).real (Set.Ioi u)
        ≤ (1 - ρ) * ∑' n : ℕ, ρ ^ (n + 1) := mul_le_mul_of_nonneg_left
            (h_sum.tsum_le_tsum (fun _ ↦ mul_le_of_le_one_right (pow_nonneg hρ₀ _)
              measureReal_le_one) h_geom) (sub_nonneg.mpr h_net.le)
      _ = ρ := one_sub_mul_tsum_pow_succ_eq hρ₀ h_net
      _ ≤ 1 := h_net.le
  · exact ⟨zero_le_one, le_rfl⟩

/-- Measurability of `perturbedAuxTail lam c D μX`. -/
theorem measurable_perturbedAuxTail {lam c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hlam : 0 < lam) (hc : 0 < c) (hD : 0 < D)
    (h_net : claimLoadRatio lam μX c < 1) :
    Measurable (perturbedAuxTail lam c D μX) := by
  let _ : IsProbabilityMeasure (oscillationClaimLaw c D μX) :=
    isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
  have hρ₀ : 0 ≤ claimLoadRatio lam μX c := claimLoadRatio_nonneg hlam.le hc.le h_supp
  have hanti : Antitone fun u : ℝ ↦ (1 - claimLoadRatio lam μX c) * ∑' n : ℕ,
      claimLoadRatio lam μX c ^ (n + 1) *
        ((oscillationClaimLaw c D μX).convolutionPower (n + 1)).real (Set.Ioi u) := by
    intro u v huv
    have hsum := summable_claimLoad_convPower (D := D) h_supp h_int h_pos hlam hc hD h_net
    exact mul_le_mul_of_nonneg_left ((hsum v).tsum_le_tsum (fun n ↦
      mul_le_mul_of_nonneg_left (measureReal_mono (Set.Ioi_subset_Ioi huv)) (pow_nonneg hρ₀ _))
      (hsum u)) (sub_nonneg.mpr h_net.le)
  rw [perturbedAuxTail_def]
  exact Measurable.ite measurableSet_Ici hanti.measurable measurable_const

/-- Tsai's defective renewal equation (Section 4.1, eq. 25):
`\overline{K}(u) = (\lambda \mu / c) (\overline{A}(u) + \int_0^u \overline{K}(u - t) a(t)\,dt)`
for all `0 ≤ u`. -/
theorem perturbedAuxTail_eq_renewal {lam c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hlam : 0 < lam) (hc : 0 < c) (hD : 0 < D)
    (h_net : claimLoadRatio lam μX c < 1) {u : ℝ} (hu : 0 ≤ u) :
    perturbedAuxTail lam c D μX u =
      claimLoadRatio lam μX c *
        (oscillationClaimTail c D μX u +
          ∫ t in Set.Ioc 0 u,
            perturbedAuxTail lam c D μX (u - t) * oscillationClaimDensity c D μX t) := by
  let A := oscillationClaimLaw c D μX
  let _ : IsProbabilityMeasure A :=
    isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
  set ρ := claimLoadRatio lam μX c
  have h_sum := summable_claimLoad_convPower (D := D) h_supp h_int h_pos hlam hc hD h_net u
  have h_tail := tsum_conv_withDensity_real_Ioi (μ := A) h_supp h_int h_pos hlam hc hD h_net
    (measurable_oscillationClaimDensity c D μX) (oscillationClaimDensity_nonneg hc hD h_pos.le)
    (fun t ht ↦ by rw [oscillationClaimDensity_apply, ite_eq_right (not_lt.mpr ht)])
    (integrable_oscillationClaimDensity h_supp h_int h_pos hc hD)
    (oscillationClaimLaw_eq_withDensity_of_nonneg hc hD h_pos.le) hu
  have h_rew : (∑' n : ℕ, ρ ^ (n + 1 + 1) * (A.convolutionPower (n + 1 + 1)).real (Set.Ioi u)) =
      ρ * ∑' n : ℕ, ρ ^ (n + 1) * (A ∗ A.convolutionPower (n + 1)).real (Set.Ioi u) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← Measure.convolutionPower_succ']
    ring
  have h0 : ρ ^ (0 + 1) * (A.convolutionPower (0 + 1)).real (Set.Ioi u) =
      ρ * oscillationClaimTail c D μX u := by
    rw [zero_add, pow_one, Measure.convolutionPower_one]; rfl
  rw [perturbedAuxTail_apply, ite_eq_left hu]
  change (1 - ρ) * ∑' n : ℕ, ρ ^ (n + 1) * (A.convolutionPower (n + 1)).real (Set.Ioi u) = _
  rw [h_sum.tsum_eq_zero_add, mul_add, h0, h_rew,
    show (1 - ρ) * (ρ * ∑' n : ℕ, ρ ^ (n + 1) * (A ∗ A.convolutionPower (n + 1)).real (Set.Ioi u)) =
      ρ * ((1 - ρ) * ∑' n : ℕ, ρ ^ (n + 1) * (A ∗ A.convolutionPower (n + 1)).real (Set.Ioi u)) by
      ring,
    h_tail, ← oscillationClaimTail_apply]
  dsimp only [ρ]; ring

/-- Compound-geometric convolution expansion `\overline{K * H_1}(u)` (Section 4, eq. 24). -/
theorem perturbedConvolutionTail_eq_tsum {lam c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hlam : 0 < lam) (hc : 0 < c) (hD : 0 < D)
    (h_net : claimLoadRatio lam μX c < 1) {u : ℝ} (hu : 0 ≤ u) :
    perturbedConvolutionTail lam c D μX u =
      (1 - claimLoadRatio lam μX c) * ∑' n : ℕ,
        claimLoadRatio lam μX c ^ n *
          (((oscillationClaimLaw c D μX).convolutionPower n).conv (oscillationLaw c D)).real
            (Set.Ioi u) := by
  let A := oscillationClaimLaw c D μX
  let H₁ := oscillationLaw c D
  let _ : IsProbabilityMeasure A :=
    isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
  let _ : IsProbabilityMeasure H₁ := isProbabilityMeasure_oscillationLaw hc hD
  set ρ := claimLoadRatio lam μX c
  have hρ₀ : 0 ≤ ρ := claimLoadRatio_nonneg hlam.le hc.le h_supp
  have h_sum_rhs : Summable fun n : ℕ ↦
      ρ ^ n * ((A.convolutionPower n).conv H₁).real (Set.Ioi u) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg hρ₀ _) measureReal_nonneg)
      (fun _ ↦ mul_le_of_le_one_right (pow_nonneg hρ₀ _) measureReal_le_one)
      (summable_geometric_of_lt_one hρ₀ h_net)
  have h_tail := tsum_conv_withDensity_real_Ioi (μ := H₁) h_supp h_int h_pos hlam hc hD h_net
    (measurable_oscillationDensity c D) (oscillationDensity_nonneg hc hD)
    (fun t ht ↦ by rw [oscillationDensity_apply, ite_eq_right (not_lt.mpr ht)])
    (integrable_oscillationDensity hc hD) (oscillationLaw_eq_withDensity c D) hu
  have h_rew : (∑' n : ℕ, ρ ^ (n + 1) *
      ((A.convolutionPower (n + 1)).conv H₁).real (Set.Ioi u)) =
      ∑' n : ℕ, ρ ^ (n + 1) * (H₁ ∗ A.convolutionPower (n + 1)).real (Set.Ioi u) :=
    tsum_congr fun n ↦ by rw [Measure.conv_comm]
  rw [h_sum_rhs.tsum_eq_zero_add, mul_add]
  have h0_term : (1 - ρ) * (ρ ^ 0 * ((A.convolutionPower 0).conv H₁).real (Set.Ioi u)) =
      (1 - ρ) * oscillationTail c D u := by
    rw [pow_zero, one_mul, Measure.convolutionPower_zero, Measure.dirac_conv,
      show (fun y : ℝ ↦ (0 : ℝ) + y) = id by ext y; exact zero_add y, Measure.map_id]
    exact congrArg ((1 - ρ) * ·) (oscillationLaw_real_Ioi hc hD u)
  rw [h0_term, h_rew, h_tail, oscillationLaw_real_Ioi hc hD u,
    perturbedConvolutionTail_apply, ite_eq_left hu]
  dsimp only [ρ]; ring

/-- Defective renewal operator `T_d` for the perturbed auxiliary tail (Section 4.1, eq. 26). -/
def perturbedRenewalOp (lam c D : ℝ) (μX : Measure ℝ) (x : ℝ → ℝ) (u : ℝ) : ℝ :=
  claimLoadRatio lam μX c *
    (oscillationClaimTail c D μX u +
      ∫ t in Set.Ioc 0 u, x (u - t) * oscillationClaimDensity c D μX t)

/-- Function-level unfolding of `perturbedRenewalOp`. -/
theorem perturbedRenewalOp_def (lam c D : ℝ) (μX : Measure ℝ) (x : ℝ → ℝ) :
    perturbedRenewalOp lam c D μX x = fun u ↦ claimLoadRatio lam μX c *
      (oscillationClaimTail c D μX u +
        ∫ t in Set.Ioc 0 u, x (u - t) * oscillationClaimDensity c D μX t) := (rfl)

/-- Pointwise evaluation of `perturbedRenewalOp`. -/
@[simp, grind =]
theorem perturbedRenewalOp_apply (lam c D : ℝ) (μX : Measure ℝ) (x : ℝ → ℝ) (u : ℝ) :
    perturbedRenewalOp lam c D μX x u = claimLoadRatio lam μX c *
      (oscillationClaimTail c D μX u +
        ∫ t in Set.Ioc 0 u, x (u - t) * oscillationClaimDensity c D μX t) := (rfl)

/-- Invariance of `[0, 1]`-valued functions on `[0, ∞)` under `perturbedRenewalOp`. -/
theorem perturbedRenewalOp_mem_unitInterval {lam c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    {x : ℝ → ℝ} (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun s : ℝ ↦ |s|) μX)
    (h_pos : 0 < ∫ s, s ∂μX) (hlam : 0 ≤ lam) (hc : 0 < c) (hD : 0 < D)
    (h_net : claimLoadRatio lam μX c ≤ 1)
    (hx_meas : Measurable x) (hx : ∀ s ≥ 0, 0 ≤ x s ∧ x s ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ perturbedRenewalOp lam c D μX x u ∧ perturbedRenewalOp lam c D μX x u ≤ 1 := by
  let a := oscillationClaimDensity c D μX
  have ha_nn : ∀ t, 0 ≤ a t := oscillationClaimDensity_nonneg hc hD h_pos.le
  have ha_int : IntegrableOn a (Set.Ioc 0 u) :=
    (integrable_oscillationClaimDensity h_supp h_int h_pos hc hD).integrableOn
  have hxa_int : IntegrableOn (fun t ↦ x (u - t) * a t) (Set.Ioc 0 u) :=
    ha_int.mono' (((hx_meas.comp (measurable_const.sub measurable_id)).mul
      (measurable_oscillationClaimDensity c D μX)).aestronglyMeasurable.restrict)
      (ae_restrict_mem measurableSet_Ioc |>.mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hx _ (sub_nonneg.mpr ht.2)).1 (ha_nn t))]
        exact mul_le_of_le_one_left (ha_nn t) (hx _ (sub_nonneg.mpr ht.2)).2)
  have hρ₀ : 0 ≤ claimLoadRatio lam μX c := claimLoadRatio_nonneg hlam hc.le h_supp
  refine ⟨mul_nonneg hρ₀ (add_nonneg measureReal_nonneg
    (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      mul_nonneg (hx _ (sub_nonneg.mpr ht.2)).1 (ha_nn t))), ?_⟩
  have hle : (∫ t in Set.Ioc 0 u, x (u - t) * a t) ≤ ∫ t in Set.Ioc 0 u, a t :=
    setIntegral_mono_on hxa_int ha_int measurableSet_Ioc fun t ht ↦
      mul_le_of_le_one_left (ha_nn t) (hx _ (sub_nonneg.mpr ht.2)).2
  rw [perturbedRenewalOp_apply]
  calc claimLoadRatio lam μX c *
        (oscillationClaimTail c D μX u + ∫ t in Set.Ioc 0 u, x (u - t) * a t)
      ≤ claimLoadRatio lam μX c *
          (oscillationClaimTail c D μX u + ∫ t in Set.Ioc 0 u, a t) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hle _) hρ₀
    _ = claimLoadRatio lam μX c := by
        rw [oscillationClaimTail_eq_one_sub_integral h_supp h_int h_pos hc hD hu,
          sub_add_cancel, mul_one]
    _ ≤ 1 := h_net

end AuxiliaryTailAndRenewal

end Papers.arxiv_2511_12218

end
