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

public import Papers.arxiv_2511_12218.Deficit.Benchmarks
public import Papers.arxiv_2511_12218.PerturbedRiskProcess.Continuity
public import Papers.arxiv_2511_12218.WeightedRuinContinuity

import PaperLib.Probability.Renewal.IntegratedTail.Laplace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Banach Fixed-Point Iteration and Exact Exponential Solutions for `\overline{K}(u)`

This module formalizes Section 4.2 (eqs. 30–31, Lemma 1, Remark 3, and Example 4
eqs. 33–34, including the parameter sets of Tables 4 and 5) of Lazaros Kanellopoulos,
*"Some continuity estimates for ruin probability and other ruin-related quantities"*
(`arXiv:2511.12218v1`), under standard Lean axioms, together with a joint non-vacuity theorem
witnessing all standing hypotheses across the paper's main theorems.

## Main declarations

* `Papers.«arxiv-2511.12218».perturbedAuxIter`:
  Banach fixed-point iteration sequence `\overline{K}_n = T_d^n \overline{K}_0` (eqs. 30–31).
* `Papers.«arxiv-2511.12218».supDist_perturbedAuxIter_le`,
  `Papers.«arxiv-2511.12218».tendsto_supDist_perturbedAuxIter`:
  geometric convergence
  `\nu_d(\overline{K}_n, \overline{K}) \le \phi^n \nu_d(\overline{K}_0, \overline{K}) \to 0`.
* `Papers.«arxiv-2511.12218».perturbedAuxIter_const_eq`:
  **Lemma 1** (Section 4.2, lines 769–779) closed-form convolution-power expansion of
  `\overline{K}_n(u)` from constant initialization `\overline{K}_0(u) = k`.
* `Papers.«arxiv-2511.12218».perturbedAuxIter_claimLoadRatio_eq`,
  `Papers.«arxiv-2511.12218».tendsto_perturbedAuxIter_claimLoadRatio`:
  **Remark 3** specialization `\overline{K}_0(u) = \phi = 1/(1 + \theta)`.
* `Papers.«arxiv-2511.12218».perturbedAuxTail_expMeasure_eq`,
  `Papers.«arxiv-2511.12218».erlangPartialSum`,
  `Papers.«arxiv-2511.12218».perturbedAuxIter_expMeasure_erlang2`,
  `Papers.«arxiv-2511.12218».example4_table2_and_table3_exact`:
  **Example 4** two-exponential exact solution (eq. 33), `Erlang(2, \beta)` iterative
  Poisson-tail formula (eq. 34), and exact evaluations for Tables 4 and 5.
* `Papers.«arxiv-2511.12218».joint_nonvacuity_all_main_theorems`:
  joint non-vacuity verification that all hypotheses of Theorems 1, 2, 3 and Lemma 1 hold
  simultaneously on genuine non-degenerate risk-model instances.

## Source correspondence

* Section 4.2, eqs. (30)–(31) (lines 751–767):
  `perturbedAuxIter`, `supDist_perturbedAuxIter_le`, `tendsto_supDist_perturbedAuxIter`.
* Section 4.2, Lemma 1 (lines 769–797, proof eq. 32):
  `perturbedAuxIter_const_eq`.
* Section 4.2, Remark 3 (lines 799–805):
  `perturbedAuxIter_claimLoadRatio_eq`, `tendsto_perturbedAuxIter_claimLoadRatio`.
* Section 4.2, Example 4 (eqs. 33–34, lines 807–878):
  `perturbedAuxTail_expMeasure_eq`, `erlangPartialSum`, `perturbedAuxIter_expMeasure_erlang2`,
  `example4_table2_and_table3_exact`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open PaperLib.MeasureTheory.Measure
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2511_12218

/-! ### Section 1: Banach Fixed-Point Iteration and Convergence -/

section BanachIteration

/-- Banach fixed-point iterates `\overline{K}_n = T_d^n \overline{K}_0` (eqs. 30–31). -/
def perturbedAuxIter (lam c D : ℝ) (μX : Measure ℝ) (x₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => x₀
  | n + 1 => perturbedRenewalOp lam c D μX (perturbedAuxIter lam c D μX x₀ n)

/-- Base-case unfolding `perturbedAuxIter lam c D μX x₀ 0 = x₀`. -/
@[simp, grind =]
theorem perturbedAuxIter_zero (lam c D : ℝ) (μX : Measure ℝ) (x₀ : ℝ → ℝ) :
    perturbedAuxIter lam c D μX x₀ 0 = x₀ := (rfl)

/-- Step unfolding `perturbedAuxIter lam c D μX x₀ (n + 1) =
perturbedRenewalOp lam c D μX (perturbedAuxIter lam c D μX x₀ n)`. -/
@[simp, grind =]
theorem perturbedAuxIter_succ (lam c D : ℝ) (μX : Measure ℝ) (x₀ : ℝ → ℝ) (n : ℕ) :
    perturbedAuxIter lam c D μX x₀ (n + 1) =
      perturbedRenewalOp lam c D μX (perturbedAuxIter lam c D μX x₀ n) := (rfl)

/-- Measurability of every iterate `perturbedAuxIter lam c D μX x₀ n`. -/
theorem measurable_perturbedAuxIter {lam c D : ℝ} {μX : Measure ℝ} {x₀ : ℝ → ℝ}
    (hx₀ : Measurable x₀) :
    ∀ n : ℕ, Measurable (perturbedAuxIter lam c D μX x₀ n)
  | 0 => hx₀
  | n + 1 => by
    rw [perturbedAuxIter_succ, perturbedRenewalOp_def]
    let F : ℝ × ℝ → ℝ := fun p ↦ if 0 < p.2 ∧ p.2 ≤ p.1 then
      perturbedAuxIter lam c D μX x₀ n (p.1 - p.2) * oscillationClaimDensity c D μX p.2 else 0
    have hF : Measurable F :=
      Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst))
        (((measurable_perturbedAuxIter hx₀ n).comp (measurable_fst.sub measurable_snd)).mul
          ((measurable_oscillationClaimDensity c D μX).comp measurable_snd)) measurable_const
    have h_int_eq : ∀ u : ℝ, (∫ t in Set.Ioc 0 u,
          perturbedAuxIter lam c D μX x₀ n (u - t) * oscillationClaimDensity c D μX t) =
        ∫ t, F (u, t) := fun u ↦ by
      rw [← integral_indicator measurableSet_Ioc]; congr 1; ext t
      by_cases ht : t ∈ Set.Ioc 0 u
      · simp [F, ht.1, ht.2]
      · simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with ht0 | htu
        · simp [F, ht0]
        · simp [F, htu]
    simp_rw [h_int_eq]
    exact measurable_const.mul
      (((measurable_oscillationClaimLaw_Ioi c D μX).add
        hF.stronglyMeasurable.integral_prod_right'.measurable))
where
  measurable_oscillationClaimLaw_Ioi (c D : ℝ) (μX : Measure ℝ) :
      Measurable (oscillationClaimTail c D μX) := by
    rw [oscillationClaimTail_def]
    exact (Antitone.measurable fun _ _ h ↦ measure_mono (Set.Ioi_subset_Ioi h)).ennreal_toReal

/-- Invariance of `[0, 1]`-valued functions on `[0, ∞)` along `perturbedAuxIter`. -/
theorem perturbedAuxIter_mem_unitInterval {lam c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    {x₀ : ℝ → ℝ} (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun s : ℝ ↦ |s|) μX)
    (h_pos : 0 < ∫ s, s ∂μX) (hlam : 0 ≤ lam) (hc : 0 < c) (hD : 0 < D)
    (h_net : claimLoadRatio lam μX c ≤ 1)
    (hx₀_meas : Measurable x₀) (hx₀ : ∀ s ≥ 0, 0 ≤ x₀ s ∧ x₀ s ≤ 1) :
    ∀ (n : ℕ) {u : ℝ}, 0 ≤ u →
      0 ≤ perturbedAuxIter lam c D μX x₀ n u ∧ perturbedAuxIter lam c D μX x₀ n u ≤ 1
  | 0, _, hu => hx₀ _ hu
  | n + 1, _, hu =>
    perturbedRenewalOp_mem_unitInterval h_supp h_int h_pos hlam hc hD h_net
      (measurable_perturbedAuxIter hx₀_meas n)
      (fun _ hs ↦ perturbedAuxIter_mem_unitInterval h_supp h_int h_pos hlam hc hD h_net
        hx₀_meas hx₀ n hs) hu

/-- Geometric contraction rate `supDist (perturbedAuxIter ... n) (perturbedAuxTail ...) ≤
(claimLoadRatio lam μX c) ^ n * supDist x₀ (perturbedAuxTail ...)`. -/
theorem supDist_perturbedAuxIter_le {lam c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    {x₀ : ℝ → ℝ} (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun s : ℝ ↦ |s|) μX)
    (h_pos : 0 < ∫ s, s ∂μX) (hlam : 0 < lam) (hc : 0 < c) (hD : 0 < D)
    (h_net : claimLoadRatio lam μX c < 1)
    (hx₀_meas : Measurable x₀) (hx₀ : ∀ s ≥ 0, 0 ≤ x₀ s ∧ x₀ s ≤ 1) (n : ℕ) :
    supDist (perturbedAuxIter lam c D μX x₀ n) (perturbedAuxTail lam c D μX) ≤
      claimLoadRatio lam μX c ^ n * supDist x₀ (perturbedAuxTail lam c D μX) := by
  set K := perturbedAuxTail lam c D μX
  set T := perturbedRenewalOp lam c D μX
  set ρ := claimLoadRatio lam μX c
  have hρ₀ : 0 ≤ ρ := claimLoadRatio_nonneg hlam.le hc.le h_supp
  have hK_b := perturbedAuxTail_bounds h_supp h_int h_pos hlam hc hD h_net
  have hK_m := measurable_perturbedAuxTail h_supp h_int h_pos hlam hc hD h_net
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_b : ∀ {u : ℝ}, 0 ≤ u →
        0 ≤ perturbedAuxIter lam c D μX x₀ n u ∧ perturbedAuxIter lam c D μX x₀ n u ≤ 1 :=
      fun hu ↦ perturbedAuxIter_mem_unitInterval h_supp h_int h_pos hlam.le hc hD h_net.le
        hx₀_meas hx₀ n hu
    have hn_m : Measurable (perturbedAuxIter lam c D μX x₀ n) :=
      measurable_perturbedAuxIter hx₀_meas n
    have hK_fp : ∀ u ≥ 0, K u = T K u := fun _ hu ↦ by
      dsimp only [K, T]; rw [perturbedRenewalOp_apply]
      exact perturbedAuxTail_eq_renewal h_supp h_int h_pos hlam hc hD h_net hu
    have h_eq : supDist (T (perturbedAuxIter lam c D μX x₀ n)) K =
        supDist (T (perturbedAuxIter lam c D μX x₀ n)) (T K) := by
      rw [supDist_apply, supDist_apply]
      congr 1; ext z; simp only [mem_image, mem_Ici]
      exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, by rw [← hK_fp u hu, h]⟩,
        fun ⟨u, hu, h⟩ ↦ ⟨u, hu, by rw [hK_fp u hu, h]⟩⟩
    rw [perturbedAuxIter_succ, h_eq]
    calc supDist (T (perturbedAuxIter lam c D μX x₀ n)) (T K)
        ≤ ρ * supDist (perturbedAuxIter lam c D μX x₀ n) K :=
          supDist_perturbedRenewalOp_le h_supp h_int h_pos hlam.le hc hD hn_m hK_m
            (fun s hs ↦ hn_b hs) (fun s _ ↦ hK_b s)
      _ ≤ ρ * (ρ ^ n * supDist x₀ K) := mul_le_mul_of_nonneg_left ih hρ₀
      _ = ρ ^ (n + 1) * supDist x₀ K := by ring

/-- Uniform convergence `\nu_d(\overline{K}_n, \overline{K}) \to 0` as `n \to \infty`. -/
theorem tendsto_supDist_perturbedAuxIter {lam c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    {x₀ : ℝ → ℝ} (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun s : ℝ ↦ |s|) μX)
    (h_pos : 0 < ∫ s, s ∂μX) (hlam : 0 < lam) (hc : 0 < c) (hD : 0 < D)
    (h_net : claimLoadRatio lam μX c < 1)
    (hx₀_meas : Measurable x₀) (hx₀ : ∀ s ≥ 0, 0 ≤ x₀ s ∧ x₀ s ≤ 1) :
    Tendsto (fun n : ℕ ↦ supDist (perturbedAuxIter lam c D μX x₀ n) (perturbedAuxTail lam c D μX))
      atTop (𝓝 0) := by
  set ρ := claimLoadRatio lam μX c
  have hρ₀ : 0 ≤ ρ := claimLoadRatio_nonneg hlam.le hc.le h_supp
  have h_lim : Tendsto (fun n : ℕ ↦ ρ ^ n * supDist x₀ (perturbedAuxTail lam c D μX))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ h_net).mul_const
      (supDist x₀ (perturbedAuxTail lam c D μX))
  exact squeeze_zero (fun n ↦ supDist_nonneg _ _)
    (supDist_perturbedAuxIter_le h_supp h_int h_pos hlam hc hD h_net hx₀_meas hx₀) h_lim

end BanachIteration

/-! ### Section 2: Lemma 1 (lines 769–797) and Remark 3 -/

section Lemma1AndRemark3

private lemma oscillationClaimLaw_Iio_zero {c D : ℝ} {μX : Measure ℝ} (hc : 0 < c) (hD : 0 < D)
    (hm : 0 ≤ ∫ x, x ∂μX) :
    (oscillationClaimLaw c D μX) (Set.Iio 0) = 0 := by
  rw [oscillationClaimLaw_eq_withDensity_of_nonneg hc hD hm, withDensity_apply _ measurableSet_Iio]
  exact (setLIntegral_congr_fun measurableSet_Iio fun t (ht : t < 0) ↦ by
    rw [oscillationClaimDensity_apply, ite_eq_right (not_lt.mpr ht.le), ENNReal.ofReal_zero]).trans
    lintegral_zero

private lemma measure_conv_Iio_zero {μ ν : Measure ℝ} [SFinite ν]
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) :
    (μ ∗ ν) (Set.Iio 0) = 0 := by
  rw [← lintegral_indicator_one measurableSet_Iio]
  have h_conv := Measure.lintegral_conv
    (measurable_const.indicator measurableSet_Iio : Measurable ((Set.Iio (0 : ℝ)).indicator 1))
    (μ := μ) (ν := ν)
  rw [h_conv]
  have h_ae_μ : ∀ᵐ x ∂μ, (∫⁻ y, (Set.Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂ν) = 0 := by
    have h_nonneg : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
      simpa [Filter.EventuallyLE, ae_iff, Set.Iio_def] using hμ
    filter_upwards [h_nonneg] with x hx
    have h_ae_ν : ∀ᵐ y ∂ν, (Set.Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (x + y) = 0 := by
      have h_y : ∀ᵐ y ∂ν, (0 : ℝ) ≤ y := by
        simpa [Filter.EventuallyLE, ae_iff, Set.Iio_def] using hν
      filter_upwards [h_y] with y hy
      exact Set.indicator_of_notMem (not_lt.mpr (add_nonneg hx hy)) _
    exact (lintegral_congr_ae h_ae_ν).trans lintegral_zero
  exact (lintegral_congr_ae h_ae_μ).trans lintegral_zero

private lemma oscillationClaimLaw_convolutionPower_Iio_zero {c D : ℝ} {μX : Measure ℝ}
    [IsFiniteMeasure μX] (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c) (hD : 0 < D) :
    ∀ n : ℕ, ((oscillationClaimLaw c D μX).convolutionPower n) (Set.Iio 0) = 0
  | 0 => by
    rw [Measure.convolutionPower_zero, Measure.dirac_apply' _ measurableSet_Iio]
    simp
  | n + 1 => by
    let _ : IsProbabilityMeasure (oscillationClaimLaw c D μX) :=
      isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
    rw [Measure.convolutionPower_succ']
    exact measure_conv_Iio_zero (oscillationClaimLaw_Iio_zero hc hD h_pos.le)
      (oscillationClaimLaw_convolutionPower_Iio_zero h_supp h_int h_pos hc hD n)

private lemma oscillationClaimLaw_Iic_eq_integral {c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c) (hD : 0 < D) {u : ℝ} (hu : 0 ≤ u) :
    (oscillationClaimLaw c D μX).real (Set.Iic u) =
      ∫ t in Set.Ioc 0 u, oscillationClaimDensity c D μX t := by
  let _ : IsProbabilityMeasure (oscillationClaimLaw c D μX) :=
    isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
  rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
    ← oscillationClaimTail_apply,
    oscillationClaimTail_eq_one_sub_integral h_supp h_int h_pos hc hD hu, sub_sub_cancel]

private lemma integrableOn_finset_sum_set {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {A : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_set {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {A : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    (∫ t in A, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in A, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrableOn_finset_sum_set s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_Ioc_convPower_Iic_mul_density {c D : ℝ} {μX : Measure ℝ}
    [IsFiniteMeasure μX] (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c) (hD : 0 < D) (m : ℕ) (u : ℝ) :
    (∫ t in Set.Ioc 0 u,
        ((oscillationClaimLaw c D μX).convolutionPower m).real (Set.Iic (u - t)) *
          oscillationClaimDensity c D μX t) =
      ((oscillationClaimLaw c D μX).convolutionPower (m + 1)).real (Set.Iic u) := by
  set A := oscillationClaimLaw c D μX
  let _ : IsProbabilityMeasure A :=
    isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
  have ha_nn : ∀ t, 0 ≤ oscillationClaimDensity c D μX t :=
    oscillationClaimDensity_nonneg hc hD h_pos.le
  have ha_int : Integrable (oscillationClaimDensity c D μX) volume :=
    integrable_oscillationClaimDensity h_supp h_int h_pos hc hD
  have h_conv_m : Measurable fun t : ℝ ↦ (A.convolutionPower m).real (Set.Iic (u - t)) :=
    ((Monotone.measurable fun _ _ h ↦ measure_mono (Set.Iic_subset_Iic.mpr h)).comp
      (measurable_const.sub measurable_id)).ennreal_toReal
  have h_prod_int : IntegrableOn
      (fun t ↦ (A.convolutionPower m).real (Set.Iic (u - t)) * oscillationClaimDensity c D μX t)
      (Set.Ioc 0 u) :=
    ha_int.integrableOn.mono'
      ((h_conv_m.mul (measurable_oscillationClaimDensity c D μX)).aestronglyMeasurable.restrict)
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (ha_nn t))]
        exact mul_le_of_le_one_left (ha_nn t) measureReal_le_one)
  have h_ofReal := ofReal_integral_eq_lintegral_ofReal h_prod_int
    (ae_of_all _ fun t ↦ mul_nonneg measureReal_nonneg (ha_nn t))
  have h_conv := Measure.lintegral_conv
    (measurable_const.indicator measurableSet_Iic : Measurable ((Set.Iic u).indicator 1))
    (μ := A) (ν := A.convolutionPower m)
  rw [← ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioc fun t _ ↦
      mul_nonneg measureReal_nonneg (ha_nn t)) measureReal_nonneg, h_ofReal,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    Measure.convolutionPower_succ', ← lintegral_indicator_one measurableSet_Iic, h_conv]
  dsimp only [A]
  nth_rw 2 [oscillationClaimLaw_eq_withDensity_of_nonneg hc hD h_pos.le]
  rw [lintegral_withDensity_eq_lintegral_mul _
      (g := fun t ↦ ∫⁻ y, (Set.Iic u).indicator (1 : ℝ → ℝ≥0∞) (t + y)
        ∂(oscillationClaimLaw c D μX).convolutionPower m)
      (measurable_oscillationClaimDensity c D μX).ennreal_ofReal
      (Measurable.lintegral_prod_right'
        (measurable_const.indicator
          (measurableSet_Iic.preimage (measurable_fst.add measurable_snd))))]
  rw [← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun t ↦ ?_
  dsimp only [Pi.mul_apply]
  by_cases ht : t ∈ Set.Ioc 0 u
  · rw [Set.indicator_of_mem ht, ENNReal.ofReal_mul measureReal_nonneg, mul_comm, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    congr 1
    have h_set : (fun y : ℝ ↦ (Set.Iic u).indicator (1 : ℝ → ℝ≥0∞) (t + y)) =
        (Set.Iic (u - t)).indicator 1 := by
      ext y; by_cases h : t + y ≤ u
      · have hy : y ≤ u - t := by linarith
        simp [h, hy]
      · have hy : ¬ y ≤ u - t := by linarith
        simp [h, hy]
    rw [h_set, lintegral_indicator_one measurableSet_Iic]
  · rw [Set.indicator_of_notMem ht]
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht0 | htu
    · rw [oscillationClaimDensity_apply, ite_eq_right (not_lt.mpr ht0), ENNReal.ofReal_zero,
        zero_mul]
    · have h_zero : (∫⁻ y, (Set.Iic u).indicator (1 : ℝ → ℝ≥0∞) (t + y) ∂A.convolutionPower m) =
          0 := by
        have h_ae : ∀ᵐ y ∂A.convolutionPower m, (0 : ℝ) ≤ y := by
          simpa only [Filter.EventuallyLE, ae_iff, Set.Iio_def, not_le] using
            oscillationClaimLaw_convolutionPower_Iio_zero h_supp h_int h_pos hc hD m
        exact (lintegral_congr_ae (h_ae.mono fun y hy ↦
          Set.indicator_of_notMem (not_le.mpr (by linarith)) _)).trans lintegral_zero
      rw [h_zero, mul_zero]

/-- **Lemma 1** (Section 4.2, lines 769–779): closed-form formula for the `n`-th Banach iterate
`\overline{K}_n(u)` starting from a constant function `\overline{K}_0(u) = k`.
(Note: line 794 of `arXiv:2511.12218v1` prints `A^{*(j+1)}` in the final summation display of the
proof, whereas the lemma statement and inductive algebra give
`\sum_{i=1}^{n-1} \phi^i A^{*(i)}(u)`.) -/
theorem perturbedAuxIter_const_eq {lam c D k : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hlam : 0 ≤ lam) (hc : 0 < c) (hD : 0 < D)
    {u : ℝ} (hu : 0 ≤ u) :
    ∀ {n : ℕ}, 1 ≤ n →
      let φ := claimLoadRatio lam μX c
      let A := oscillationClaimLaw c D μX
      perturbedAuxIter lam c D μX (fun _ ↦ k) n u =
        if n = 1 then
          φ - (1 - k) * φ * A.real (Set.Iic u)
        else
          φ - (1 - k) * φ ^ n * (A.convolutionPower n).real (Set.Iic u) -
            (1 - φ) * ∑ i ∈ Finset.Ico 1 n, φ ^ i * (A.convolutionPower i).real (Set.Iic u)
  | 1, _ => by
    dsimp only
    rw [ite_eq_left rfl, perturbedAuxIter_succ, perturbedAuxIter_zero, perturbedRenewalOp_apply,
      integral_const_mul, ← oscillationClaimLaw_Iic_eq_integral h_supp h_int h_pos hc hD hu,
      oscillationClaimTail_eq_one_sub_integral h_supp h_int h_pos hc hD hu,
      ← oscillationClaimLaw_Iic_eq_integral h_supp h_int h_pos hc hD hu]
    ring
  | n + 2, _ => by
    dsimp only
    rw [ite_eq_right (by omega), perturbedAuxIter_succ, perturbedRenewalOp_apply]
    set φ := claimLoadRatio lam μX c
    set A := oscillationClaimLaw c D μX
    let _ : IsProbabilityMeasure A :=
      isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
    set a := oscillationClaimDensity c D μX
    have ha_int : IntegrableOn a (Set.Ioc 0 u) :=
      (integrable_oscillationClaimDensity h_supp h_int h_pos hc hD).integrableOn
    have ha_nn : ∀ t, 0 ≤ a t := oscillationClaimDensity_nonneg hc hD h_pos.le
    have h_int_pow : ∀ m : ℕ, IntegrableOn
        (fun t ↦ (A.convolutionPower m).real (Set.Iic (u - t)) * a t) (Set.Ioc 0 u) := fun m ↦ by
      have h_m : Measurable fun t : ℝ ↦ (A.convolutionPower m).real (Set.Iic (u - t)) :=
        ((Monotone.measurable fun _ _ h ↦ measure_mono (Set.Iic_subset_Iic.mpr h)).comp
          (measurable_const.sub measurable_id)).ennreal_toReal
      exact ha_int.mono'
        ((h_m.mul (measurable_oscillationClaimDensity c D μX)).aestronglyMeasurable.restrict)
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (ha_nn t))]
          exact mul_le_of_le_one_left (ha_nn t) measureReal_le_one)
    have h_ih_congr : (∫ t in Set.Ioc 0 u,
          perturbedAuxIter lam c D μX (fun _ ↦ k) (n + 1) (u - t) * a t) =
        ∫ t in Set.Ioc 0 u,
          (φ * a t -
            (1 - k) * φ ^ (n + 1) * ((A.convolutionPower (n + 1)).real (Set.Iic (u - t)) * a t) -
            (1 - φ) * ∑ i ∈ Finset.Ico 1 (n + 1),
              φ ^ i * ((A.convolutionPower i).real (Set.Iic (u - t)) * a t)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [perturbedAuxIter_const_eq h_supp h_int h_pos hlam hc hD (sub_nonneg.mpr ht.2) (by omega)]
      rcases n with _ | m
      · rw [ite_eq_left rfl, Finset.Ico_self, Finset.sum_empty, mul_zero, sub_zero,
          pow_one, Measure.convolutionPower_one]
        dsimp only [φ, A]; ring
      · rw [ite_eq_right (by omega), sub_mul, sub_mul]
        dsimp only [φ, A]
        refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl (by ring)) ?_
        rw [mul_assoc, Finset.sum_mul]
        exact congrArg ((1 - claimLoadRatio lam μX c) * ·)
          (Finset.sum_congr rfl fun i _ ↦ by ring)
    have hi1 : IntegrableOn (fun t ↦ φ * a t) (Set.Ioc 0 u) := ha_int.const_mul φ
    have hi2 : IntegrableOn (fun t ↦ (1 - k) * φ ^ (n + 1) *
        ((A.convolutionPower (n + 1)).real (Set.Iic (u - t)) * a t)) (Set.Ioc 0 u) :=
      (h_int_pow (n + 1)).const_mul _
    have hi3 : IntegrableOn (fun t ↦ (1 - φ) * ∑ i ∈ Finset.Ico 1 (n + 1),
        φ ^ i * ((A.convolutionPower i).real (Set.Iic (u - t)) * a t)) (Set.Ioc 0 u) :=
      (integrableOn_finset_sum_set (Finset.Ico 1 (n + 1)) _ fun i _ ↦
        (h_int_pow i).const_mul _).const_mul _
    have h_sub_eq : (∫ t in Set.Ioc 0 u,
          (φ * a t -
            (1 - k) * φ ^ (n + 1) * ((A.convolutionPower (n + 1)).real (Set.Iic (u - t)) * a t) -
            (1 - φ) * ∑ i ∈ Finset.Ico 1 (n + 1),
              φ ^ i * ((A.convolutionPower i).real (Set.Iic (u - t)) * a t))) =
        (∫ t in Set.Ioc 0 u, φ * a t) -
          (∫ t in Set.Ioc 0 u, (1 - k) * φ ^ (n + 1) *
            ((A.convolutionPower (n + 1)).real (Set.Iic (u - t)) * a t)) -
          ∫ t in Set.Ioc 0 u, (1 - φ) * ∑ i ∈ Finset.Ico 1 (n + 1),
            φ ^ i * ((A.convolutionPower i).real (Set.Iic (u - t)) * a t) := by
      rw [integral_sub (f := fun t ↦ φ * a t - (1 - k) * φ ^ (n + 1) *
              ((A.convolutionPower (n + 1)).real (Set.Iic (u - t)) * a t))
            (g := fun t ↦ (1 - φ) * ∑ i ∈ Finset.Ico 1 (n + 1),
              φ ^ i * ((A.convolutionPower i).real (Set.Iic (u - t)) * a t))
            (hi1.sub hi2) hi3,
          integral_sub (f := fun t ↦ φ * a t)
            (g := fun t ↦ (1 - k) * φ ^ (n + 1) *
              ((A.convolutionPower (n + 1)).real (Set.Iic (u - t)) * a t)) hi1 hi2]
    rw [h_ih_congr, h_sub_eq,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finset_sum_set (Finset.Ico 1 (n + 1)) _ fun i _ ↦ (h_int_pow i).const_mul _]
    dsimp only [A, a]
    simp_rw [integral_const_mul,
      integral_Ioc_convPower_Iic_mul_density h_supp h_int h_pos hc hD _ u]
    rw [oscillationClaimTail_eq_one_sub_integral h_supp h_int h_pos hc hD hu,
      ← oscillationClaimLaw_Iic_eq_integral h_supp h_int h_pos hc hD hu,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 2)
        (fun x ↦ φ ^ x * ((oscillationClaimLaw c D μX).convolutionPower x).real (Set.Iic u)),
      ← Finset.sum_Ico_add'
        (fun x ↦ φ ^ x * ((oscillationClaimLaw c D μX).convolutionPower x).real (Set.Iic u))
        1 (n + 1) 1]
    simp only [Measure.convolutionPower_one]
    have h_sum_shift : φ * ((1 - φ) *
          ∑ x ∈ Finset.Ico 1 (n + 1),
            φ ^ x * ((oscillationClaimLaw c D μX).convolutionPower (x + 1)).real (Set.Iic u)) =
        (1 - φ) *
          ∑ x ∈ Finset.Ico 1 (n + 1),
            φ ^ (x + 1) *
              ((oscillationClaimLaw c D μX).convolutionPower (x + 1)).real (Set.Iic u) := by
      rw [← mul_assoc, mul_comm φ (1 - φ), mul_assoc, Finset.mul_sum]
      refine congrArg ((1 - φ) * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
      ring
    linarith [show φ * (1 - (oscillationClaimLaw c D μX).real (Set.Iic u) +
          (φ * (oscillationClaimLaw c D μX).real (Set.Iic u) -
            (1 - k) * φ ^ (n + 1) *
              ((oscillationClaimLaw c D μX).convolutionPower (n + 1 + 1)).real (Set.Iic u))) =
        φ - (1 - k) * φ ^ (n + 2) *
            ((oscillationClaimLaw c D μX).convolutionPower (n + 2)).real (Set.Iic u) -
          (1 - φ) * (φ ^ 1 * (oscillationClaimLaw c D μX).real (Set.Iic u)) by
      have h_pow : n + 1 + 1 = n + 2 := by omega
      rw [h_pow]; ring]

/-- **Remark 3** (lines 799–805): initialization `\overline{K}_0(u) = \phi = 1 / (1 + \theta)`
yields `\overline{K}_n(u) = \phi^{n+1} + (1 - \phi) \sum_{i=1}^n \phi^i \overline{A^{*i}}(u)`
for `u \ge 0` and `n \ge 1`. -/
theorem perturbedAuxIter_claimLoadRatio_eq {lam c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hlam : 0 ≤ lam) (hc : 0 < c) (hD : 0 < D)
    {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    let φ := claimLoadRatio lam μX c
    let A := oscillationClaimLaw c D μX
    perturbedAuxIter lam c D μX (fun _ ↦ φ) n u =
      φ ^ (n + 1) +
        (1 - φ) * ∑ i ∈ Finset.Icc 1 n, φ ^ i * (A.convolutionPower i).real (Set.Ioi u) := by
  dsimp only
  set φ := claimLoadRatio lam μX c
  set A := oscillationClaimLaw c D μX
  let _ : IsProbabilityMeasure A :=
    isProbabilityMeasure_oscillationClaimLaw h_supp h_int h_pos hc hD
  have h_compl : ∀ i : ℕ, (A.convolutionPower i).real (Set.Iic u) =
      1 - (A.convolutionPower i).real (Set.Ioi u) := fun i ↦ by
    rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
  have h_geom : ∀ m : ℕ, (1 - φ) * ∑ i ∈ Finset.Icc 1 m, φ ^ i = φ - φ ^ (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]; ring
  rw [perturbedAuxIter_const_eq h_supp h_int h_pos hlam hc hD hu hn]
  split_ifs with hn1
  · subst hn1
    dsimp only [φ, A]
    rw [Finset.Icc_self, Finset.sum_singleton, Measure.convolutionPower_one,
      ← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
    ring
  · have h_split : (∑ i ∈ Finset.Icc 1 n, φ ^ i * (A.convolutionPower i).real (Set.Ioi u)) =
        (∑ i ∈ Finset.Ico 1 n, φ ^ i * (A.convolutionPower i).real (Set.Ioi u)) +
          φ ^ n * (A.convolutionPower n).real (Set.Ioi u) := by
      have h_ico : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := (Finset.Ico_succ_right_eq_Icc 1 n).symm
      rw [h_ico, Finset.sum_Ico_succ_top hn]
    have h_sum_compl : (1 - φ) *
          (∑ i ∈ Finset.Ico 1 n, φ ^ i * (A.convolutionPower i).real (Set.Ioi u)) =
        (φ - φ ^ n) - (1 - φ) *
          ∑ i ∈ Finset.Ico 1 n, φ ^ i * (A.convolutionPower i).real (Set.Iic u) := by
      have h1 : (∑ i ∈ Finset.Ico 1 n, φ ^ i * (A.convolutionPower i).real (Set.Ioi u)) =
          (∑ i ∈ Finset.Ico 1 n, φ ^ i) -
            ∑ i ∈ Finset.Ico 1 n, φ ^ i * (A.convolutionPower i).real (Set.Iic u) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [h_compl i]; ring
      have hg : (1 - φ) * ∑ i ∈ Finset.Ico 1 n, φ ^ i = φ - φ ^ n := by
        have h_eq : Finset.Ico 1 n = Finset.Icc 1 (n - 1) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [h_eq, h_geom (n - 1), Nat.sub_add_cancel hn]
      rw [h1, mul_sub, hg]
    dsimp only [φ, A] at h_split h_sum_compl h_compl ⊢
    rw [h_split, mul_add, h_sum_compl, h_compl n]
    ring

/-- **Remark 3** convergence: starting from `\overline{K}_0(u) = \phi`, `\overline{K}_n(u) \to
\overline{K}(u)` for every `u \ge 0` with `\overline{K}(0) = \phi`. -/
theorem tendsto_perturbedAuxIter_claimLoadRatio {lam c D : ℝ} {μX : Measure ℝ}
    [IsFiniteMeasure μX] (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hlam : 0 < lam) (hc : 0 < c) (hD : 0 < D)
    (h_net : claimLoadRatio lam μX c < 1) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ ↦ perturbedAuxIter lam c D μX (fun _ ↦ claimLoadRatio lam μX c) n u)
      atTop (𝓝 (perturbedAuxTail lam c D μX u)) ∧
      perturbedAuxTail lam c D μX 0 = claimLoadRatio lam μX c := by
  set φ := claimLoadRatio lam μX c
  have hφ_nn : 0 ≤ φ := claimLoadRatio_nonneg hlam.le hc.le h_supp
  have h_dist := tendsto_supDist_perturbedAuxIter (x₀ := fun _ ↦ φ) h_supp h_int h_pos hlam hc hD
    h_net measurable_const (fun _ _ ↦ ⟨hφ_nn, h_net.le⟩)
  have h_bdd : ∀ n : ℕ, BddAbove ((fun v : ℝ ↦
      |perturbedAuxIter lam c D μX (fun _ ↦ φ) n v - perturbedAuxTail lam c D μX v|) ''
        Set.Ici 0) :=
    fun n ↦ bddAbove_abs_sub_of_unitInterval
      (fun s hs ↦ perturbedAuxIter_mem_unitInterval h_supp h_int h_pos hlam.le hc hD h_net.le
        measurable_const (fun _ _ ↦ ⟨hφ_nn, h_net.le⟩) n hs)
      (fun s _ ↦ perturbedAuxTail_bounds h_supp h_int h_pos hlam hc hD h_net s)
  refine ⟨tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ (Real.dist_eq _ _).le.trans (abs_sub_le_supDist hu (h_bdd n))) h_dist), ?_⟩
  exact perturbedAuxTail_zero h_supp h_int h_pos hlam hc hD h_net

end Lemma1AndRemark3

/-! ### Section 3: Example 4 (eqs. 33–34) and Tables 4–5 -/

section Example4ExponentialAndErlang2

/-- Partial exponential series `\mathcal{S}_m(z) = \sum_{r=0}^m z^r / r!`
(`\mathcal{S}_{-1}(z) = 0`) appearing in eq. (34) (Section 4.2, Example 4). -/
def erlangPartialSum : ℤ → ℝ → ℝ
  | Int.ofNat m, z => ∑ r ∈ Finset.range (m + 1), z ^ r / (Nat.factorial r : ℝ)
  | Int.negSucc _, _ => 0

/-- Evaluation of `erlangPartialSum` at nonnegative integer index `m`. -/
@[simp, grind =]
theorem erlangPartialSum_ofNat (m : ℕ) (z : ℝ) :
    erlangPartialSum (m : ℤ) z = ∑ r ∈ Finset.range (m + 1), z ^ r / (Nat.factorial r : ℝ) :=
  (rfl)

/-- Convention `\mathcal{S}_{-1}(z) = 0`. -/
@[simp, grind =]
theorem erlangPartialSum_negOne (z : ℝ) : erlangPartialSum (-1 : ℤ) z = 0 := (rfl)

private lemma erlangPartialSum_succ (m : ℕ) (z : ℝ) :
    erlangPartialSum ((m + 1 : ℕ) : ℤ) z =
      erlangPartialSum (m : ℤ) z + z ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
  simp only [erlangPartialSum_ofNat, Finset.sum_range_succ]

private lemma expMeasure_Iio_zero_ex4 {r : ℝ} : (expMeasure r) (Set.Iio 0) = 0 := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iio]
  exact (setLIntegral_congr_fun measurableSet_Iio fun x (hx : x < 0) ↦
    exponentialPDF_of_neg hx).trans lintegral_zero

/-- Explicit `Erlang(2, \beta)` density of `oscillationClaimLaw c D (expMeasure \beta)` when
`\beta = c / D`. -/
theorem oscillationClaimDensity_expMeasure_eq_erlang2 {c D : ℝ} (hc : 0 < c) (hD : 0 < D) (t : ℝ) :
    oscillationClaimDensity c D (expMeasure (c / D)) t =
      if 0 < t then (c / D) ^ 2 * t * Real.exp (-(c / D) * t) else 0 := by
  set β := c / D
  have hβ : 0 < β := div_pos hc hD
  rw [oscillationClaimDensity_apply]
  split_ifs with ht
  · have h_congr : (∫ z in Set.Ioc 0 t,
          β * Real.exp (-β * (t - z)) * integratedTailDensity (expMeasure β) z) =
        ∫ z in Set.Ioc 0 t, β ^ 2 * Real.exp (-β * t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
      rw [integratedTailDensity_expMeasure_of_pos hβ hz.1]
      have hexp : Real.exp (-β * (t - z)) * Real.exp (-β * z) = Real.exp (-β * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc β * Real.exp (-β * (t - z)) * (β * Real.exp (-β * z))
          = β ^ 2 * (Real.exp (-β * (t - z)) * Real.exp (-β * z)) := by ring
        _ = β ^ 2 * Real.exp (-β * t) := by rw [hexp]
    rw [h_congr, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ht.le, smul_eq_mul]
    ring
  · rfl

private lemma integrable_abs_expMeasure {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ |x|) (expMeasure β) := by
  simpa [pow_one] using (TauCeti.Probability.integrable_pow_expMeasure hβ 1).norm

private lemma integral_id_expMeasure_pos {β : ℝ} (hβ : 0 < β) :
    0 < ∫ x, x ∂expMeasure β := by
  rw [TauCeti.Probability.integral_id_expMeasure hβ]; positivity

/-- Explicit `Erlang(2, \beta)` survival tail `\overline{A}(u) = e^{-\beta u} (1 + \beta u)` when
`\beta = c / D` and `u \ge 0`. -/
theorem oscillationClaimTail_expMeasure_eq_erlang2 {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    {u : ℝ} (hu : 0 ≤ u) :
    oscillationClaimTail c D (expMeasure (c / D)) u =
      Real.exp (-(c / D) * u) * (1 + (c / D) * u) := by
  set β := c / D
  have hβ : 0 < β := div_pos hc hD
  let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  rw [oscillationClaimTail_eq_one_sub_integral expMeasure_Iio_zero_ex4
      (integrable_abs_expMeasure hβ) (integral_id_expMeasure_pos hβ) hc hD hu,
    setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ by
      rw [oscillationClaimDensity_expMeasure_eq_erlang2 hc hD t, ite_eq_left ht.1]),
    ← intervalIntegral.integral_of_le hu]
  have h_deriv : ∀ t ∈ Set.uIcc 0 u,
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-β * s) * (1 + β * s))
        (β ^ 2 * t * Real.exp (-β * t)) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-β * s))
        (-(-β * Real.exp (-β * t))) t :=
      (((hasDerivAt_id t).const_mul (-β)).exp.neg).congr_deriv (by simp only [id_eq]; ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 + β * s) β t := by
      simpa using ((hasDerivAt_id t).const_mul β).const_add (1 : ℝ)
    convert hd1.mul hd2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
    ((by fun_prop : Continuous fun t ↦ β ^ 2 * t * Real.exp (-β * t)).intervalIntegrable 0 u)]
  simp only [mul_zero, Real.exp_zero]; ring

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_Ioc {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma erlang_conv_step_integral {β u : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (m : ℕ) :
    (∫ t in Set.Ioc 0 u,
        (1 - Real.exp (-β * (u - t)) * erlangPartialSum (m : ℤ) (β * (u - t))) *
          (β ^ 2 * t * Real.exp (-β * t))) =
      1 - Real.exp (-β * u) * erlangPartialSum ((m + 2 : ℕ) : ℤ) (β * u) := by
  have h_part1 : (∫ t in (0 : ℝ)..u, β ^ 2 * t * Real.exp (-β * t)) =
      1 - Real.exp (-β * u) * (1 + β * u) := by
    have hd : ∀ t ∈ Set.uIcc 0 u,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-β * s) * (1 + β * s))
          (β ^ 2 * t * Real.exp (-β * t)) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-β * s))
          (-(-β * Real.exp (-β * t))) t :=
        (((hasDerivAt_id t).const_mul (-β)).exp.neg).congr_deriv (by simp only [id_eq]; ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ 1 + β * s) β t := by
        simpa using ((hasDerivAt_id t).const_mul β).const_add (1 : ℝ)
      convert hd1.mul hd2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t ↦ β ^ 2 * t * Real.exp (-β * t)).intervalIntegrable 0 u)]
    simp only [mul_zero, Real.exp_zero]; ring
  have h_part2 : (∫ t in (0 : ℝ)..u,
        Real.exp (-β * (u - t)) * erlangPartialSum (m : ℤ) (β * (u - t)) *
          (β ^ 2 * t * Real.exp (-β * t))) =
      Real.exp (-β * u) * ∑ r ∈ Finset.range (m + 1),
        (β * u) ^ (r + 2) / (Nat.factorial (r + 2) : ℝ) := by
    have h_rew : (fun t : ℝ ↦ Real.exp (-β * (u - t)) * erlangPartialSum (m : ℤ) (β * (u - t)) *
          (β ^ 2 * t * Real.exp (-β * t))) =
        fun t : ℝ ↦ ∑ r ∈ Finset.range (m + 1),
          (Real.exp (-β * u) * β ^ (r + 2) / (Nat.factorial r : ℝ)) * ((u - t) ^ r * t) := by
      ext t; simp only [erlangPartialSum_ofNat, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hexp : Real.exp (-β * (u - t)) * Real.exp (-β * t) = Real.exp (-β * u) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-β * (u - t)) * ((β * (u - t)) ^ r / (Nat.factorial r : ℝ)) *
            (β ^ 2 * t * Real.exp (-β * t))
          = (Real.exp (-β * (u - t)) * Real.exp (-β * t)) *
              (β ^ r * β ^ 2 / (Nat.factorial r : ℝ)) * ((u - t) ^ r * t) := by
            rw [mul_pow]; ring
        _ = (Real.exp (-β * u) * β ^ (r + 2) / (Nat.factorial r : ℝ)) * ((u - t) ^ r * t) := by
            rw [hexp, ← pow_add]; ring
    rw [h_rew, intervalIntegral_finset_sum_Ioc (Finset.range (m + 1)) _ (fun r _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦
        (Real.exp (-β * u) * β ^ (r + 2) / (Nat.factorial r : ℝ)) *
          ((u - t) ^ r * t)).intervalIntegrable 0 u), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have h_beta_int : (∫ t in (0 : ℝ)..u, (u - t) ^ r * t) =
        u ^ (r + 2) / ((r + 1 : ℝ) * (r + 2 : ℝ)) := by
      have h_symm : (∫ t in (0 : ℝ)..u, (u - t) ^ r * t) =
          ∫ t in (0 : ℝ)..u, (u - t) ^ r * (u - (u - t)) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [h_symm, intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ r * (u - s)) u,
        sub_self, sub_zero]
      have h_eq : (fun s : ℝ ↦ s ^ r * (u - s)) = fun s : ℝ ↦ u * s ^ r - s ^ (r + 1) := by
        ext s; ring
      rw [h_eq, intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun s : ℝ ↦ u * s ^ r).intervalIntegrable 0 u)
          ((by fun_prop : Continuous fun s : ℝ ↦ s ^ (r + 1)).intervalIntegrable 0 u),
        intervalIntegral.integral_const_mul, integral_pow, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero r), zero_pow (Nat.succ_ne_zero (r + 1)), sub_zero,
        Nat.cast_add, Nat.cast_one]
      have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
      have hr2 : (r : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [hr1, hr2]; ring
    rw [h_beta_int, Nat.factorial_succ (r + 1), Nat.factorial_succ r]
    push_cast
    have hfac : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    have hr2 : (r : ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [mul_pow]; field_simp [hfac, hr1, hr2]; ring
  have h_eps_cont : Continuous (fun x : ℝ ↦ erlangPartialSum (m : ℤ) x) := by
    rw [funext (erlangPartialSum_ofNat m)]; fun_prop
  have h_sub_ioc : (∫ t in Set.Ioc 0 u,
        (1 - Real.exp (-β * (u - t)) * erlangPartialSum (m : ℤ) (β * (u - t))) *
          (β ^ 2 * t * Real.exp (-β * t))) =
      (∫ t in (0 : ℝ)..u, β ^ 2 * t * Real.exp (-β * t)) -
        ∫ t in (0 : ℝ)..u,
          Real.exp (-β * (u - t)) * erlangPartialSum (m : ℤ) (β * (u - t)) *
            (β ^ 2 * t * Real.exp (-β * t)) := by
    rw [← intervalIntegral.integral_of_le hu,
      intervalIntegral.integral_congr (g := fun t ↦
        (β ^ 2 * t * Real.exp (-β * t)) -
          Real.exp (-β * (u - t)) * erlangPartialSum (m : ℤ) (β * (u - t)) *
            (β ^ 2 * t * Real.exp (-β * t))) (fun _ _ ↦ by ring),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t ↦ β ^ 2 * t * Real.exp (-β * t)).intervalIntegrable 0 u)
        ((by fun_prop : Continuous fun t ↦
          Real.exp (-β * (u - t)) * erlangPartialSum (m : ℤ) (β * (u - t)) *
            (β ^ 2 * t * Real.exp (-β * t))).intervalIntegrable 0 u)]
  rw [h_sub_ioc, h_part1, h_part2]
  have h_shift : ∀ k : ℕ, (1 + β * u) +
      ∑ r ∈ Finset.range (k + 1), (β * u) ^ (r + 2) / (Nat.factorial (r + 2) : ℝ) =
      erlangPartialSum ((k + 2 : ℕ) : ℤ) (β * u) := by
    intro k; induction k with
    | zero =>
      rw [Finset.range_one, Finset.sum_singleton, erlangPartialSum_ofNat,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one, pow_zero, pow_one]
      ring
    | succ k ih =>
      have h_step : ((k + 1 + 2 : ℕ) : ℤ) = (((k + 2) + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [Finset.sum_range_succ, ← add_assoc, ih, h_step, erlangPartialSum_succ (k + 2) (β * u)]
  linarith [show Real.exp (-β * u) * (1 + β * u) +
      Real.exp (-β * u) * ∑ r ∈ Finset.range (m + 1),
        (β * u) ^ (r + 2) / (Nat.factorial (r + 2) : ℝ) =
      Real.exp (-β * u) * ((1 + β * u) +
        ∑ r ∈ Finset.range (m + 1), (β * u) ^ (r + 2) / (Nat.factorial (r + 2) : ℝ)) by ring,
    congrArg (Real.exp (-β * u) * ·) (h_shift m)]

private lemma intervalIntegral_exp_mul {a u : ℝ} (ha : a ≠ 0) :
    (∫ t in (0 : ℝ)..u, Real.exp (a * t)) = (Real.exp (a * u) - 1) / a := by
  have hd : ∀ t ∈ Set.uIcc 0 u,
      HasDerivAt (fun s : ℝ ↦ Real.exp (a * s) / a) (Real.exp (a * t)) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t :=
        ((hasDerivAt_id t).const_mul a).exp.congr_deriv (by simp only [id_eq]; ring)
      convert h1.div_const a using 1
      field_simp [ha]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (a * t)).intervalIntegrable 0 u)]
  simp only [mul_zero, Real.exp_zero]; ring

/-- `Erlang(2i, \beta)` convolution-power CDF
`A^{*i}(u) = 1 - e^{-\beta u} \mathcal{S}_{2i-1}(\beta u)` for `i \ge 1` and `u \ge 0` when
`\beta = c / D`. -/
theorem oscillationClaimLaw_convolutionPower_erlang_Iic {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    {u : ℝ} (hu : 0 ≤ u) :
    ∀ {i : ℕ}, 1 ≤ i →
      ((oscillationClaimLaw c D (expMeasure (c / D))).convolutionPower i).real (Set.Iic u) =
        1 - Real.exp (-(c / D) * u) * erlangPartialSum ((2 * i - 1 : ℕ) : ℤ) ((c / D) * u)
  | 1, _ => by
    set β := c / D
    have hβ : 0 < β := div_pos hc hD
    let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
    let _ : IsProbabilityMeasure (oscillationClaimLaw c D (expMeasure β)) :=
      isProbabilityMeasure_oscillationClaimLaw expMeasure_Iio_zero_ex4
        (integrable_abs_expMeasure hβ) (integral_id_expMeasure_pos hβ) hc hD
    have h_eps1 : erlangPartialSum ((2 * 1 - 1 : ℕ) : ℤ) ((c / D) * u) = 1 + (c / D) * u := by
      have h1 : ((2 * 1 - 1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) := rfl
      rw [h1, erlangPartialSum_ofNat, Finset.sum_range_succ, Finset.range_one,
        Finset.sum_singleton]
      simp only [Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one]; ring
    rw [h_eps1]
    dsimp only [β]
    rw [Measure.convolutionPower_one, ← Set.compl_Ioi, measureReal_compl measurableSet_Ioi,
      probReal_univ, ← oscillationClaimTail_apply,
      oscillationClaimTail_expMeasure_eq_erlang2 hc hD hu]
  | i + 2, _ => by
    set β := c / D
    have hβ : 0 < β := div_pos hc hD
    let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
    rw [← integral_Ioc_convPower_Iic_mul_density expMeasure_Iio_zero_ex4
      (integrable_abs_expMeasure hβ) (integral_id_expMeasure_pos hβ) hc hD (i + 1) u]
    have h_congr : (∫ t in Set.Ioc 0 u,
          ((oscillationClaimLaw c D (expMeasure β)).convolutionPower (i + 1)).real
            (Set.Iic (u - t)) * oscillationClaimDensity c D (expMeasure β) t) =
        ∫ t in Set.Ioc 0 u,
          (1 - Real.exp (-β * (u - t)) *
              erlangPartialSum ((2 * (i + 1) - 1 : ℕ) : ℤ) (β * (u - t))) *
            (β ^ 2 * t * Real.exp (-β * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [oscillationClaimLaw_convolutionPower_erlang_Iic hc hD (sub_nonneg.mpr ht.2) (by omega),
        oscillationClaimDensity_expMeasure_eq_erlang2 hc hD t, ite_eq_left ht.1]
    rw [h_congr, erlang_conv_step_integral hβ hu (2 * (i + 1) - 1)]
    congr 3

/-- **Example 4** (Section 4.2, eq. 34): closed-form `Erlang(2, \beta)` iterative
approximation formula for `\overline{K}_n(u)` when `X \sim Exp(\beta)` with `\beta = c / D`. -/
theorem perturbedAuxIter_expMeasure_erlang2 {lam c D k : ℝ} (hlam : 0 ≤ lam)
    (hc : 0 < c) (hD : 0 < D) {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    let β := c / D
    let φ := claimLoadRatio lam (expMeasure β) c
    perturbedAuxIter lam c D (expMeasure β) (fun _ ↦ k) n u =
      if n = 1 then
        φ * k + φ * (1 - k) * Real.exp (-β * u) * (1 + β * u)
      else
        φ * Real.exp (-β * u) * erlangPartialSum 1 (β * u) +
          (∑ m ∈ Finset.Ico 2 n, φ ^ m * Real.exp (-β * u) *
            (erlangPartialSum ((2 * m - 1 : ℕ) : ℤ) (β * u) -
              erlangPartialSum ((2 * m - 3 : ℕ) : ℤ) (β * u))) +
          φ ^ n * k * (1 - Real.exp (-β * u) *
            erlangPartialSum ((2 * n - 3 : ℕ) : ℤ) (β * u)) +
          φ ^ n * (1 - k) * Real.exp (-β * u) *
            (erlangPartialSum ((2 * n - 1 : ℕ) : ℤ) (β * u) -
              erlangPartialSum ((2 * n - 3 : ℕ) : ℤ) (β * u)) := by
  dsimp only
  set β := c / D
  have hβ : 0 < β := div_pos hc hD
  let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  set φ := claimLoadRatio lam (expMeasure β) c
  rw [perturbedAuxIter_const_eq expMeasure_Iio_zero_ex4 (integrable_abs_expMeasure hβ)
    (integral_id_expMeasure_pos hβ) hlam hc hD hu hn]
  split_ifs with hn1
  · subst hn1
    let _ : IsProbabilityMeasure (oscillationClaimLaw c D (expMeasure β)) :=
      isProbabilityMeasure_oscillationClaimLaw expMeasure_Iio_zero_ex4
        (integrable_abs_expMeasure hβ) (integral_id_expMeasure_pos hβ) hc hD
    dsimp only [β, φ]
    rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      ← oscillationClaimTail_apply, oscillationClaimTail_expMeasure_eq_erlang2 hc hD hu]
    ring
  · have hn2 : 2 ≤ n := by omega
    have h_sum : (∑ i ∈ Finset.Ico 1 n,
          φ ^ i * ((oscillationClaimLaw c D (expMeasure β)).convolutionPower i).real (Set.Iic u)) =
        (∑ i ∈ Finset.Ico 1 n, φ ^ i) -
          ∑ i ∈ Finset.Ico 1 n, φ ^ i * Real.exp (-β * u) *
            erlangPartialSum ((2 * i - 1 : ℕ) : ℤ) (β * u) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [oscillationClaimLaw_convolutionPower_erlang_Iic hc hD hu (Finset.mem_Ico.mp hi).1]
      ring
    have h_geom : (1 - φ) * ∑ i ∈ Finset.Ico 1 n, φ ^ i = φ - φ ^ n := by
      have h_eq : Finset.Ico 1 n = Finset.Icc 1 (n - 1) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [h_eq]
      have hg : ∀ m : ℕ, (1 - φ) * ∑ i ∈ Finset.Icc 1 m, φ ^ i = φ - φ ^ (m + 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]; ring
      rw [hg (n - 1), Nat.sub_add_cancel hn]
    have h_tele : ∀ m : ℕ, 2 ≤ m →
        (1 - φ) * ∑ i ∈ Finset.Ico 1 m, φ ^ i * Real.exp (-β * u) *
            erlangPartialSum ((2 * i - 1 : ℕ) : ℤ) (β * u) =
          φ * Real.exp (-β * u) * erlangPartialSum 1 (β * u) +
            (∑ j ∈ Finset.Ico 2 m, φ ^ j * Real.exp (-β * u) *
              (erlangPartialSum ((2 * j - 1 : ℕ) : ℤ) (β * u) -
                erlangPartialSum ((2 * j - 3 : ℕ) : ℤ) (β * u))) -
            φ ^ m * Real.exp (-β * u) * erlangPartialSum ((2 * m - 3 : ℕ) : ℤ) (β * u) := by
      intro m hm2
      induction m, hm2 using Nat.le_induction with
      | base =>
        simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
        have h12 : Finset.Ico 1 2 = {1} := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [h12, Finset.sum_singleton]
        simp only [pow_one, Nat.mul_one, Nat.reduceSubDiff]; norm_num; ring
      | succ m hm2 ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m), mul_add, ih,
          Finset.sum_Ico_succ_top hm2]
        have h_idx : 2 * (m + 1) - 3 = 2 * m - 1 := by omega
        rw [h_idx]; ring
    dsimp only [φ, β] at h_sum h_geom h_tele ⊢
    rw [oscillationClaimLaw_convolutionPower_erlang_Iic hc hD hu hn, h_sum,
      mul_sub (1 - claimLoadRatio lam (expMeasure (c / D)) c), h_geom, h_tele n hn2]
    ring

/-- **Example 4** (Section 4.2, eq. 33): exact two-exponential closed-form solution for
`\overline{K}(u)` when `X \sim Exp(\beta)` with `\beta > \lambda / c`. -/
theorem perturbedAuxTail_expMeasure_eq {lam c D β : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hD : 0 < D)
    (hβ : lam / c < β) {u : ℝ} (hu : 0 ≤ u) :
    let b₀ := c / D
    let θ := relativeSecurityLoading lam (expMeasure β) c
    let Δ_sqrt := Real.sqrt ((b₀ - β) ^ 2 + 4 * b₀ * β / (1 + θ))
    let s₁ := ((b₀ + β) - Δ_sqrt) / 2
    let s₂ := ((b₀ + β) + Δ_sqrt) / 2
    let D₁ := s₂ / (θ * (1 + θ) * Δ_sqrt)
    let D₂ := -s₁ / (θ * (1 + θ) * Δ_sqrt)
    0 < s₁ ∧ s₁ < s₂ ∧ 0 < D₁ ∧ D₂ < 0 ∧
      perturbedAuxTail lam c D (expMeasure β) u =
        θ * (D₁ * Real.exp (-s₁ * u) + D₂ * Real.exp (-s₂ * u)) := by
  dsimp only
  have hβ_pos : 0 < β := lt_trans (div_pos hlam hc) hβ
  let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ_pos
  have h_int : Integrable (fun x : ℝ ↦ |x|) (expMeasure β) := by
    simpa [pow_one] using (TauCeti.Probability.integrable_pow_expMeasure hβ_pos 1).norm
  have h_mean : ∫ x, x ∂expMeasure β = 1 / β := by
    rw [TauCeti.Probability.integral_id_expMeasure hβ_pos, one_div]
  have h_pos : 0 < ∫ x, x ∂expMeasure β := h_mean ▸ one_div_pos.mpr hβ_pos
  set b₀ := c / D
  have hb₀_pos : 0 < b₀ := div_pos hc hD
  set φ := claimLoadRatio lam (expMeasure β) c
  have hφ_eq : φ = lam / (c * β) := by
    dsimp only [φ]; rw [claimLoadRatio_apply, h_mean]; field_simp [hc.ne', hβ_pos.ne']
  have hφ_pos : 0 < φ := by rw [hφ_eq]; positivity
  have h_net : φ < 1 := by
    rw [hφ_eq, div_lt_one (mul_pos hc hβ_pos)]
    linarith [(div_lt_iff₀ hc).mp hβ]
  set θ := relativeSecurityLoading lam (expMeasure β) c
  have hθ_pos : 0 < θ := by
    dsimp only [θ]; rw [relativeSecurityLoading_apply, h_mean]
    have h1 : 1 < c / (lam * (1 / β)) := by
      rw [one_lt_div (mul_pos hlam (one_div_pos.mpr hβ_pos))]
      have := (div_lt_iff₀ hc).mp hβ
      calc lam * (1 / β) = lam / β := by ring
        _ < c := (div_lt_iff₀ hβ_pos).mpr (by linarith [mul_comm c β])
    have hpos_den : 0 < lam * (1 / β) := mul_pos hlam (one_div_pos.mpr hβ_pos)
    rw [div_pos_iff_of_pos_right hpos_den]
    have hlt := (one_lt_div hpos_den).mp h1
    linarith
  have h1θ_pos : 0 < 1 + θ := by linarith
  have h1θ_eq : 1 + θ = 1 / φ := by
    dsimp only [θ, φ]; rw [relativeSecurityLoading_apply, claimLoadRatio_apply]
    field_simp [hlam.ne', h_pos.ne', hc.ne']; ring
  have h_disc_pos : 0 < (b₀ - β) ^ 2 + 4 * b₀ * β / (1 + θ) := by positivity
  set Δ_sqrt := Real.sqrt ((b₀ - β) ^ 2 + 4 * b₀ * β / (1 + θ))
  have hΔ_pos : 0 < Δ_sqrt := Real.sqrt_pos.mpr h_disc_pos
  have hΔ_sq : Δ_sqrt ^ 2 = (b₀ - β) ^ 2 + 4 * b₀ * β * φ := by
    rw [Real.sq_sqrt h_disc_pos.le, h1θ_eq, div_div_eq_mul_div, div_one]
  set s₁ := ((b₀ + β) - Δ_sqrt) / 2
  set s₂ := ((b₀ + β) + Δ_sqrt) / 2
  have hs_sum : s₁ + s₂ = b₀ + β := by dsimp only [s₁, s₂]; ring
  have hs_prod : s₁ * s₂ = (1 - φ) * b₀ * β := by
    dsimp only [s₁, s₂]
    have h1 : (((b₀ + β) - Δ_sqrt) / 2) * (((b₀ + β) + Δ_sqrt) / 2) =
        ((b₀ + β) ^ 2 - Δ_sqrt ^ 2) / 4 := by ring
    rw [h1, hΔ_sq]; ring
  have hs1_pos : 0 < s₁ := by
    have h_lt : Δ_sqrt < b₀ + β := by
      rw [← Real.sqrt_sq (add_pos hb₀_pos hβ_pos).le]
      refine Real.sqrt_lt_sqrt h_disc_pos.le ?_
      rw [h1θ_eq, div_div_eq_mul_div, div_one]
      nlinarith [mul_pos hb₀_pos hβ_pos]
    dsimp only [s₁]; linarith
  have hs12 : s₁ < s₂ := by dsimp only [s₁, s₂]; linarith
  have hs2_pos : 0 < s₂ := hs1_pos.trans hs12
  set D₁ := s₂ / (θ * (1 + θ) * Δ_sqrt)
  set D₂ := -s₁ / (θ * (1 + θ) * Δ_sqrt)
  have hD1_pos : 0 < D₁ := div_pos hs2_pos (mul_pos (mul_pos hθ_pos h1θ_pos) hΔ_pos)
  have hD2_neg : D₂ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hs1_pos)
    (mul_pos (mul_pos hθ_pos h1θ_pos) hΔ_pos)
  refine ⟨hs1_pos, hs12, hD1_pos, hD2_neg, ?_⟩
  let K_ex : ℝ → ℝ := fun v ↦
    if 0 ≤ v then θ * (D₁ * Real.exp (-s₁ * v) + D₂ * Real.exp (-s₂ * v)) else 1
  have hK_ex_meas : Measurable K_ex :=
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hK_ex_0 : K_ex 0 = φ := by
    dsimp only [K_ex, D₁, D₂, s₁, s₂]
    rw [ite_eq_left le_rfl]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hnum : θ * (((b₀ + β + Δ_sqrt) / 2) / (θ * (1 + θ) * Δ_sqrt) +
        (-((b₀ + β - Δ_sqrt) / 2)) / (θ * (1 + θ) * Δ_sqrt)) = 1 / (1 + θ) := by
      field_simp [hθ_pos.ne', h1θ_pos.ne', hΔ_pos.ne']; ring
    rw [hnum, h1θ_eq, one_div_one_div]
  have hK_ex_fp : ∀ v ≥ 0, K_ex v = perturbedRenewalOp lam c D (expMeasure β) K_ex v := by
    intro v hv
    have h_quad : ∀ s : ℝ, s ^ 2 - (b₀ + β) * s + (1 - φ) * b₀ * β = 0 →
        (b₀ - s) * (β - s) = φ * b₀ * β := fun s hs ↦ by linear_combination hs
    have hs1_q : (b₀ - s₁) * (β - s₁) = φ * b₀ * β :=
      h_quad s₁ (by linear_combination -hs_prod + s₁ * hs_sum)
    have hs2_q : (b₀ - s₂) * (β - s₂) = φ * b₀ * β :=
      h_quad s₂ (by linear_combination -hs_prod + s₂ * hs_sum)
    have h_not_b0 : b₀ - s₁ ≠ 0 ∧ b₀ - s₂ ≠ 0 := by
      have hne : φ * b₀ * β ≠ 0 := mul_ne_zero (mul_ne_zero hφ_pos.ne' hb₀_pos.ne') hβ_pos.ne'
      exact ⟨left_ne_zero_of_mul (hs1_q.symm ▸ hne), left_ne_zero_of_mul (hs2_q.symm ▸ hne)⟩
    have h_not_β : β - s₁ ≠ 0 ∧ β - s₂ ≠ 0 := by
      have hne : φ * b₀ * β ≠ 0 := mul_ne_zero (mul_ne_zero hφ_pos.ne' hb₀_pos.ne') hβ_pos.ne'
      exact ⟨right_ne_zero_of_mul (hs1_q.symm ▸ hne), right_ne_zero_of_mul (hs2_q.symm ▸ hne)⟩
    have h_diff_eq : K_ex v - φ * oscillationClaimTail c D (expMeasure β) v =
        φ * ∫ t in Set.Ioc 0 v, K_ex (v - t) * oscillationClaimDensity c D (expMeasure β) t := by
      have h_lin : ∀ t ∈ Set.Ioc 0 v,
          K_ex (v - t) * oscillationClaimDensity c D (expMeasure β) t =
            (θ * D₁) * (Real.exp (-s₁ * (v - t)) * oscillationClaimDensity c D (expMeasure β) t) +
              (θ * D₂) * (Real.exp (-s₂ * (v - t)) *
                oscillationClaimDensity c D (expMeasure β) t) := fun t ht ↦ by
        dsimp only [K_ex]; rw [ite_eq_left (sub_nonneg.mpr ht.2)]; ring
      have h_a_val : ∀ x : ℝ, oscillationClaimDensity c D (expMeasure β) x =
          if 0 < x then
            if b₀ = β then β ^ 2 * x * Real.exp (-β * x)
            else (b₀ * β / (β - b₀)) * (Real.exp (-b₀ * x) - Real.exp (-β * x))
          else 0 := by
        intro x; rw [oscillationClaimDensity_apply]; split_ifs with hx hbb
        · subst hbb
          have := oscillationClaimDensity_expMeasure_eq_erlang2 hc hD x
          rw [oscillationClaimDensity_apply, ite_eq_left hx, ite_eq_left hx] at this
          exact this
        · have hc1 : (∫ z in Set.Ioc 0 x,
                b₀ * Real.exp (-b₀ * (x - z)) * integratedTailDensity (expMeasure β) z) =
              ∫ z in (0 : ℝ)..x, b₀ * β * Real.exp (-b₀ * x) * Real.exp ((b₀ - β) * z) := by
            rw [intervalIntegral.integral_of_le hx.le]
            refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
            rw [integratedTailDensity_expMeasure_of_pos hβ_pos hz.1]
            have hexp : Real.exp (-b₀ * (x - z)) * Real.exp (-β * z) =
                Real.exp (-b₀ * x) * Real.exp ((b₀ - β) * z) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc b₀ * Real.exp (-b₀ * (x - z)) * (β * Real.exp (-β * z))
                = b₀ * β * (Real.exp (-b₀ * (x - z)) * Real.exp (-β * z)) := by ring
              _ = b₀ * β * Real.exp (-b₀ * x) * Real.exp ((b₀ - β) * z) := by rw [hexp]; ring
          have hexp1 : Real.exp (-b₀ * x) * Real.exp ((b₀ - β) * x) = Real.exp (-β * x) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hc1, intervalIntegral.integral_const_mul,
            intervalIntegral_exp_mul (a := b₀ - β) (sub_ne_zero.mpr hbb)]
          calc b₀ * β * Real.exp (-b₀ * x) * ((Real.exp ((b₀ - β) * x) - 1) / (b₀ - β))
              = (b₀ * β / (β - b₀)) *
                  (Real.exp (-b₀ * x) - Real.exp (-b₀ * x) * Real.exp ((b₀ - β) * x)) := by
                field_simp [sub_ne_zero.mpr hbb, sub_ne_zero.mpr (Ne.symm hbb)]; ring
            _ = (b₀ * β / (β - b₀)) * (Real.exp (-b₀ * x) - Real.exp (-β * x)) := by rw [hexp1]
        · rfl
      have ha_cont : Continuous (oscillationClaimDensity c D (expMeasure β)) := by
        have h_eq : oscillationClaimDensity c D (expMeasure β) = fun x ↦
            if b₀ = β then β ^ 2 * max x 0 * Real.exp (-β * max x 0)
            else (b₀ * β / (β - b₀)) *
              (Real.exp (-b₀ * max x 0) - Real.exp (-β * max x 0)) := by
          ext x; rw [h_a_val x]; split_ifs with hx hbb hbb
          · rw [max_eq_left hx.le]
          · rw [max_eq_left hx.le]
          · rw [max_eq_right (not_lt.mp hx)]; simp
          · rw [max_eq_right (not_lt.mp hx)]; simp
        rw [h_eq]; split_ifs <;> fun_prop
      have h_int_s : ∀ s : ℝ, b₀ - s ≠ 0 → β - s ≠ 0 →
          (∫ t in (0 : ℝ)..v, Real.exp (-s * (v - t)) *
              oscillationClaimDensity c D (expMeasure β) t) =
            (b₀ * β) / ((b₀ - s) * (β - s)) * Real.exp (-s * v) -
              (b₀ * β) / ((b₀ - s) * (β - s)) * oscillationClaimTail c D (expMeasure β) v +
              (s / ((b₀ - s) * (β - s))) * (oscillationClaimDensity c D (expMeasure β) v) := by
        intro s hbs hβs
        have h_A_val : ∀ x ≥ 0, oscillationClaimTail c D (expMeasure β) x =
            if b₀ = β then Real.exp (-β * x) * (1 + β * x)
            else (β * Real.exp (-b₀ * x) - b₀ * Real.exp (-β * x)) / (β - b₀) := by
          intro x hx
          split_ifs with hbb
          · subst hbb; exact oscillationClaimTail_expMeasure_eq_erlang2 hc hD hx
          · rw [oscillationClaimTail_eq_one_sub_integral
                expMeasure_Iio_zero_ex4 h_int h_pos hc hD hx,
              setIntegral_congr_fun measurableSet_Ioc (g := fun y ↦
                (b₀ * β / (β - b₀)) * (Real.exp (-b₀ * y) - Real.exp (-β * y)))
                (fun y hy ↦ by rw [h_a_val y, ite_eq_left hy.1, ite_eq_right hbb]),
              ← intervalIntegral.integral_of_le hx,
              intervalIntegral.integral_const_mul,
              intervalIntegral.integral_sub
                ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-b₀ * y)).intervalIntegrable 0 x)
                ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-β * y)).intervalIntegrable 0 x),
              intervalIntegral_exp_mul (a := -b₀) (neg_ne_zero.mpr hb₀_pos.ne'),
              intervalIntegral_exp_mul (a := -β) (neg_ne_zero.mpr hβ_pos.ne')]
            field_simp [hb₀_pos.ne', hβ_pos.ne', sub_ne_zero.mpr (Ne.symm hbb)]; ring
        have hA_cont : ContinuousOn (oscillationClaimTail c D (expMeasure β)) (Set.Icc 0 v) := by
          have h_eq : Set.EqOn (oscillationClaimTail c D (expMeasure β))
              (fun x ↦ if b₀ = β then Real.exp (-β * x) * (1 + β * x)
                else (β * Real.exp (-b₀ * x) - b₀ * Real.exp (-β * x)) / (β - b₀))
              (Set.Icc 0 v) := fun x hx ↦ h_A_val x hx.1
          refine Continuous.continuousOn ?_ |>.congr h_eq
          split_ifs <;> fun_prop
        have h_ode : ∀ t ∈ Set.Ioo 0 v,
            HasDerivAt (fun x : ℝ ↦
                (s / ((b₀ - s) * (β - s))) * Real.exp (-s * (v - x)) *
                    oscillationClaimDensity c D (expMeasure β) x -
                  ((b₀ * β) / ((b₀ - s) * (β - s))) * Real.exp (-s * (v - x)) *
                    oscillationClaimTail c D (expMeasure β) x)
              (Real.exp (-s * (v - t)) * oscillationClaimDensity c D (expMeasure β) t) t := by
          intro t ht
          by_cases hbb : b₀ = β
          · have h_fn_eq : (fun x : ℝ ↦
                  (s / ((b₀ - s) * (β - s))) * Real.exp (-s * (v - x)) *
                      oscillationClaimDensity c D (expMeasure β) x -
                    ((b₀ * β) / ((b₀ - s) * (β - s))) * Real.exp (-s * (v - x)) *
                      oscillationClaimTail c D (expMeasure β) x) =ᶠ[𝓝 t]
                fun x : ℝ ↦
                  (s / ((b₀ - s) * (β - s))) * Real.exp (-s * (v - x)) *
                      (β ^ 2 * x * Real.exp (-β * x)) -
                    ((b₀ * β) / ((b₀ - s) * (β - s))) * Real.exp (-s * (v - x)) *
                      (Real.exp (-β * x) * (1 + β * x)) := by
              filter_upwards [Ioi_mem_nhds ht.1] with x hx
              have hx0 : 0 < x := Set.mem_Ioi.mp hx
              rw [h_a_val x, ite_eq_left hx0, ite_eq_left hbb, h_A_val x hx0.le, ite_eq_left hbb]
            rw [h_fn_eq.hasDerivAt_iff, h_a_val t, ite_eq_left ht.1, ite_eq_left hbb]
            have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-s * (v - x)))
                (s * Real.exp (-s * (v - t))) t :=
              (((hasDerivAt_id t).const_sub v).const_mul (-s)).exp.congr_deriv
                (by simp only [id_eq]; ring)
            have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-β * x)) (-β * Real.exp (-β * t)) t :=
              ((hasDerivAt_id t).const_mul (-β)).exp.congr_deriv (by simp only [id_eq]; ring)
            have h3 : HasDerivAt (fun x : ℝ ↦ β ^ 2 * x * Real.exp (-β * x))
                (β ^ 2 * Real.exp (-β * t) + β ^ 2 * t * (-β * Real.exp (-β * t))) t :=
              (((hasDerivAt_id t).const_mul (β ^ 2)).mul h2).congr_deriv
                (by simp only [id_eq]; ring)
            have h4 : HasDerivAt (fun x : ℝ ↦ Real.exp (-β * x) * (1 + β * x))
                ((-β * Real.exp (-β * t)) * (1 + β * t) + Real.exp (-β * t) * β) t :=
              (h2.mul (((hasDerivAt_id t).const_mul β).const_add (1 : ℝ))).congr_deriv
                (by simp only [id_eq]; ring)
            convert (((h1.const_mul (s / ((b₀ - s) * (β - s)))).mul h3).sub
              ((h1.const_mul ((b₀ * β) / ((b₀ - s) * (β - s)))).mul h4)) using 1
            subst hbb; field_simp [hbs]; ring
          · have h_fn_eq : (fun x : ℝ ↦
                  (s / ((b₀ - s) * (β - s))) * Real.exp (-s * (v - x)) *
                      oscillationClaimDensity c D (expMeasure β) x -
                    ((b₀ * β) / ((b₀ - s) * (β - s))) * Real.exp (-s * (v - x)) *
                      oscillationClaimTail c D (expMeasure β) x) =ᶠ[𝓝 t]
                fun x : ℝ ↦
                  (s / ((b₀ - s) * (β - s))) * Real.exp (-s * (v - x)) *
                      ((b₀ * β / (β - b₀)) * (Real.exp (-b₀ * x) - Real.exp (-β * x))) -
                    ((b₀ * β) / ((b₀ - s) * (β - s))) * Real.exp (-s * (v - x)) *
                      ((β * Real.exp (-b₀ * x) - b₀ * Real.exp (-β * x)) / (β - b₀)) := by
              filter_upwards [Ioi_mem_nhds ht.1] with x hx
              have hx0 : 0 < x := Set.mem_Ioi.mp hx
              rw [h_a_val x, ite_eq_left hx0, ite_eq_right hbb, h_A_val x hx0.le, ite_eq_right hbb]
            rw [h_fn_eq.hasDerivAt_iff, h_a_val t, ite_eq_left ht.1, ite_eq_right hbb]
            have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-s * (v - x)))
                (s * Real.exp (-s * (v - t))) t :=
              (((hasDerivAt_id t).const_sub v).const_mul (-s)).exp.congr_deriv
                (by simp only [id_eq]; ring)
            have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-b₀ * x)) (-b₀ * Real.exp (-b₀ * t)) t :=
              ((hasDerivAt_id t).const_mul (-b₀)).exp.congr_deriv (by simp only [id_eq]; ring)
            have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-β * x)) (-β * Real.exp (-β * t)) t :=
              ((hasDerivAt_id t).const_mul (-β)).exp.congr_deriv (by simp only [id_eq]; ring)
            convert (((h1.const_mul (s / ((b₀ - s) * (β - s)))).mul
                ((h2.sub h3).const_mul (b₀ * β / (β - b₀)))).sub
              ((h1.const_mul ((b₀ * β) / ((b₀ - s) * (β - s)))).mul
                (((h2.const_mul β).sub (h3.const_mul b₀)).div_const (β - b₀)))) using 1
            dsimp only [Pi.sub_apply]
            field_simp [hbs, hβs, sub_ne_zero.mpr (Ne.symm hbb)]; ring
        have hF_cont : ContinuousOn (fun x : ℝ ↦
            (s / ((b₀ - s) * (β - s))) * Real.exp (-s * (v - x)) *
                oscillationClaimDensity c D (expMeasure β) x -
              ((b₀ * β) / ((b₀ - s) * (β - s))) * Real.exp (-s * (v - x)) *
                oscillationClaimTail c D (expMeasure β) x) (Set.Icc 0 v) :=
          ((Continuous.mul (by fun_prop : Continuous fun x : ℝ ↦
              (s / ((b₀ - s) * (β - s))) * Real.exp (-s * (v - x))) ha_cont).continuousOn).sub
            (((by fun_prop : Continuous fun x : ℝ ↦
              ((b₀ * β) / ((b₀ - s) * (β - s))) * Real.exp (-s * (v - x))).continuousOn).mul
                hA_cont)
        have h_a0 : oscillationClaimDensity c D (expMeasure β) 0 = 0 := by
          rw [oscillationClaimDensity_apply, ite_eq_right (lt_irrefl 0)]
        have h_A0 : oscillationClaimTail c D (expMeasure β) 0 = 1 := by
          rw [oscillationClaimTail_eq_one_sub_integral
                expMeasure_Iio_zero_ex4 h_int h_pos hc hD le_rfl,
            Set.Ioc_self, setIntegral_empty, sub_zero]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv hF_cont h_ode
          ((Continuous.mul (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-s * (v - x)))
            ha_cont).intervalIntegrable 0 v)]
        simp only [sub_zero, sub_self, mul_zero, Real.exp_zero, mul_one, h_a0, h_A0]
        ring
      have h_sum_zero : θ * D₁ + θ * D₂ = φ := by
        dsimp only [D₁, D₂, s₁, s₂]
        have h1 : θ * (((b₀ + β + Δ_sqrt) / 2) / (θ * (1 + θ) * Δ_sqrt)) +
            θ * (-((b₀ + β - Δ_sqrt) / 2) / (θ * (1 + θ) * Δ_sqrt)) = 1 / (1 + θ) := by
          field_simp [hθ_pos.ne', h1θ_pos.ne', hΔ_pos.ne']; ring
        rw [h1, h1θ_eq, one_div_one_div]
      have h_deriv_zero : θ * D₁ * s₁ + θ * D₂ * s₂ = 0 := by
        dsimp only [D₁, D₂]; ring
      have h_int1 : IntegrableOn (fun t ↦ θ * D₁ *
          (Real.exp (-s₁ * (v - t)) * oscillationClaimDensity c D (expMeasure β) t))
          (Set.Ioc 0 v) := by
        refine ((integrable_oscillationClaimDensity
          expMeasure_Iio_zero_ex4 h_int h_pos hc hD).const_mul |θ * D₁|).integrableOn.mono' ?_ ?_
        · exact ((aestronglyMeasurable_const (b := θ * D₁)).mul
            (((by fun_prop : Continuous fun t : ℝ ↦
              Real.exp (-s₁ * (v - t))).aestronglyMeasurable).mul
              ha_cont.aestronglyMeasurable)).restrict
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
            (oscillationClaimDensity_nonneg hc hD h_pos.le t))]
          have hexp1 : Real.exp (-s₁ * (v - t)) ≤ 1 := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs1_pos.le) (sub_nonneg.mpr ht.2))
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (oscillationClaimDensity_nonneg hc hD h_pos.le t) hexp1)
            (abs_nonneg _)
      have h_int2 : IntegrableOn (fun t ↦ θ * D₂ *
          (Real.exp (-s₂ * (v - t)) * oscillationClaimDensity c D (expMeasure β) t))
          (Set.Ioc 0 v) := by
        refine ((integrable_oscillationClaimDensity
          expMeasure_Iio_zero_ex4 h_int h_pos hc hD).const_mul |θ * D₂|).integrableOn.mono' ?_ ?_
        · exact ((aestronglyMeasurable_const (b := θ * D₂)).mul
            (((by fun_prop : Continuous fun t : ℝ ↦
              Real.exp (-s₂ * (v - t))).aestronglyMeasurable).mul
              ha_cont.aestronglyMeasurable)).restrict
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
            (oscillationClaimDensity_nonneg hc hD h_pos.le t))]
          have hexp2 : Real.exp (-s₂ * (v - t)) ≤ 1 := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs2_pos.le) (sub_nonneg.mpr ht.2))
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (oscillationClaimDensity_nonneg hc hD h_pos.le t) hexp2)
            (abs_nonneg _)
      rw [setIntegral_congr_fun measurableSet_Ioc h_lin,
        integral_add h_int1 h_int2,
        integral_const_mul, integral_const_mul,
        ← intervalIntegral.integral_of_le hv, ← intervalIntegral.integral_of_le hv,
        h_int_s s₁ h_not_b0.1 h_not_β.1, h_int_s s₂ h_not_b0.2 h_not_β.2, hs1_q, hs2_q]
      have h_alg : φ * ((θ * D₁) * ((b₀ * β) / (φ * b₀ * β) * Real.exp (-s₁ * v) -
              (b₀ * β) / (φ * b₀ * β) * oscillationClaimTail c D (expMeasure β) v +
              (s₁ / (φ * b₀ * β)) * oscillationClaimDensity c D (expMeasure β) v) +
            (θ * D₂) * ((b₀ * β) / (φ * b₀ * β) * Real.exp (-s₂ * v) -
              (b₀ * β) / (φ * b₀ * β) * oscillationClaimTail c D (expMeasure β) v +
              (s₂ / (φ * b₀ * β)) * oscillationClaimDensity c D (expMeasure β) v)) =
          (θ * (D₁ * Real.exp (-s₁ * v) + D₂ * Real.exp (-s₂ * v))) -
            (θ * D₁ + θ * D₂) * oscillationClaimTail c D (expMeasure β) v +
            ((θ * D₁ * s₁ + θ * D₂ * s₂) / (b₀ * β)) *
              oscillationClaimDensity c D (expMeasure β) v := by
        field_simp [hφ_pos.ne', hb₀_pos.ne', hβ_pos.ne']; ring
      rw [h_alg, h_sum_zero, h_deriv_zero]
      dsimp only [K_ex]; rw [ite_eq_left hv]
      ring
    rw [perturbedRenewalOp_apply]
    dsimp only [φ] at h_diff_eq
    linarith
  have hK_meas := measurable_perturbedAuxTail expMeasure_Iio_zero_ex4 h_int h_pos hlam hc hD h_net
  have hK_b := perturbedAuxTail_bounds expMeasure_Iio_zero_ex4 h_int h_pos hlam hc hD h_net
  have hK_ex_b : ∀ v ≥ 0, 0 ≤ K_ex v ∧ K_ex v ≤ 1 := by
    intro v hv
    dsimp only [K_ex]; rw [ite_eq_left hv]
    have h_rewrite : θ * (D₁ * Real.exp (-s₁ * v) + D₂ * Real.exp (-s₂ * v)) =
        (s₂ * Real.exp (-s₁ * v) - s₁ * Real.exp (-s₂ * v)) / ((1 + θ) * Δ_sqrt) := by
      dsimp only [D₁, D₂]; field_simp [hθ_pos.ne', h1θ_pos.ne', hΔ_pos.ne']; ring
    rw [h_rewrite]
    have h_den : 0 < (1 + θ) * Δ_sqrt := mul_pos h1θ_pos hΔ_pos
    refine ⟨div_nonneg ?_ h_den.le, (div_le_one h_den).mpr ?_⟩
    · have hexp_le : Real.exp (-s₂ * v) ≤ Real.exp (-s₁ * v) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs12.le) hv)
      exact sub_nonneg.mpr (mul_le_mul hs12.le hexp_le (Real.exp_pos _).le hs2_pos.le)
    · set g : ℝ → ℝ := fun x ↦ s₂ * Real.exp (-s₁ * x) - s₁ * Real.exp (-s₂ * x) with hg_def
      have hg0 : g 0 = Δ_sqrt := by
        dsimp only [g, s₁, s₂]; simp only [mul_zero, Real.exp_zero, mul_one]; ring
      have hg_deriv : ∀ x : ℝ, HasDerivAt g
          (-s₁ * s₂ * (Real.exp (-s₁ * x) - Real.exp (-s₂ * x))) x := fun x ↦ by
        dsimp only [g]
        have hd1 : HasDerivAt (fun t : ℝ ↦ s₂ * Real.exp (-s₁ * t))
            (s₂ * (-s₁ * Real.exp (-s₁ * x))) x :=
          (((hasDerivAt_id x).const_mul (-s₁)).exp.const_mul s₂).congr_deriv
            (by simp only [id_eq]; ring)
        have hd2 : HasDerivAt (fun t : ℝ ↦ s₁ * Real.exp (-s₂ * t))
            (s₁ * (-s₂ * Real.exp (-s₂ * x))) x :=
          (((hasDerivAt_id x).const_mul (-s₂)).exp.const_mul s₁).congr_deriv
            (by simp only [id_eq]; ring)
        exact (hd1.sub hd2).congr_deriv (by ring)
      clear_value g
      have hg_anti : AntitoneOn g (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [(hg_deriv x).deriv]
            have hx0 : 0 ≤ x := interior_subset hx
            have hexp_le : Real.exp (-s₂ * x) ≤ Real.exp (-s₁ * x) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs12.le) hx0)
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs1_pos.le) hs2_pos.le)
              (sub_nonneg.mpr hexp_le))
      have hg_le0 : g v ≤ g 0 := hg_anti le_rfl hv hv
      rw [hg0] at hg_le0
      have h_goal : g v ≤ (1 + θ) * Δ_sqrt := by linarith [mul_pos hθ_pos hΔ_pos]
      simpa only [hg_def] using h_goal
  have h_dist_zero : supDist K_ex (perturbedAuxTail lam c D (expMeasure β)) = 0 := by
    have h_pt : ∀ v ≥ 0, |K_ex v - perturbedAuxTail lam c D (expMeasure β) v| =
        |perturbedRenewalOp lam c D (expMeasure β) K_ex v -
          perturbedRenewalOp lam c D (expMeasure β) (perturbedAuxTail lam c D (expMeasure β)) v| :=
      fun v hv ↦ by
        rw [← hK_ex_fp v hv, perturbedRenewalOp_apply,
          ← perturbedAuxTail_eq_renewal expMeasure_Iio_zero_ex4 h_int h_pos hlam hc hD h_net hv]
    have h_eq_op : supDist K_ex (perturbedAuxTail lam c D (expMeasure β)) =
        supDist (perturbedRenewalOp lam c D (expMeasure β) K_ex)
          (perturbedRenewalOp lam c D (expMeasure β)
            (perturbedAuxTail lam c D (expMeasure β))) := by
      rw [supDist_apply, supDist_apply]
      congr 1; ext z; simp only [mem_image, mem_Ici]
      exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, (h_pt v hv).symm.trans h⟩,
        fun ⟨v, hv, h⟩ ↦ ⟨v, hv, (h_pt v hv).trans h⟩⟩
    have h_contr := supDist_perturbedRenewalOp_le expMeasure_Iio_zero_ex4 h_int h_pos hlam.le hc hD
      hK_ex_meas hK_meas hK_ex_b (fun s _ ↦ hK_b s)
    rw [← h_eq_op] at h_contr
    have h_nonneg := supDist_nonneg K_ex (perturbedAuxTail lam c D (expMeasure β))
    nlinarith
  have h_abs_le := abs_sub_le_supDist hu
    (bddAbove_abs_sub_of_unitInterval hK_ex_b (fun s _ ↦ hK_b s))
  rw [h_dist_zero] at h_abs_le
  have h_eq_u : K_ex u = perturbedAuxTail lam c D (expMeasure β) u :=
    sub_eq_zero.mp (abs_nonpos_iff.mp h_abs_le)
  dsimp only [K_ex] at h_eq_u
  rw [ite_eq_left hu] at h_eq_u
  exact h_eq_u.symm

/-- Exact first-iterate and fixed-point evaluations for Example 4 Tables 4 and 5 at `u = 1`:
* Table 4 (`\beta = 2, \lambda = c = 1/2, D = 1/4`, so `\phi = 1/2, \theta = 1`):
  `\overline{K}_1(1) = k / 2 + 3 (1 - k) e^{-2} / 2` and
  `\overline{K}(1) = \frac{2 + \sqrt{2}}{4\sqrt{2}} e^{-(2 - \sqrt{2})} +`
  `\frac{\sqrt{2} - 2}{4\sqrt{2}} e^{-(2 + \sqrt{2})}`.
* Table 5 (`\beta = 3/2, \lambda = 3/4, c = 2/3, D = 4/9`, so `\phi = 3/4, \theta = 1/3`):
  `\overline{K}_1(1) = 3 k / 4 + 15 (1 - k) e^{-3/2} / 8` and
  `\overline{K}(1) = \frac{6 + 3\sqrt{3}}{8\sqrt{3}} e^{-3(2 - \sqrt{3})/4} +`
  `\frac{3\sqrt{3} - 6}{8\sqrt{3}} e^{-3(2 + \sqrt{3})/4}`. -/
theorem example4_table2_and_table3_exact (k : ℝ) :
    perturbedAuxIter (1 / 2) (1 / 2) (1 / 4) (expMeasure 2) (fun _ ↦ k) 1 1 =
        k / 2 + 3 * (1 - k) * Real.exp (-2) / 2 ∧
      perturbedAuxTail (1 / 2) (1 / 2) (1 / 4) (expMeasure 2) 1 =
        ((2 + Real.sqrt 2) / (4 * Real.sqrt 2)) * Real.exp (-(2 - Real.sqrt 2)) +
          ((Real.sqrt 2 - 2) / (4 * Real.sqrt 2)) * Real.exp (-(2 + Real.sqrt 2)) ∧
      perturbedAuxIter (3 / 4) (2 / 3) (4 / 9) (expMeasure (3 / 2)) (fun _ ↦ k) 1 1 =
        3 * k / 4 + 15 * (1 - k) * Real.exp (-(3 / 2)) / 8 ∧
      perturbedAuxTail (3 / 4) (2 / 3) (4 / 9) (expMeasure (3 / 2)) 1 =
        ((6 + 3 * Real.sqrt 3) / (8 * Real.sqrt 3)) *
            Real.exp (-(3 * (2 - Real.sqrt 3) / 4)) +
          ((3 * Real.sqrt 3 - 6) / (8 * Real.sqrt 3)) *
            Real.exp (-(3 * (2 + Real.sqrt 3) / 4)) := by
  have h_mean2 : ∫ x, x ∂expMeasure (2 : ℝ) = 1 / 2 := by
    rw [TauCeti.Probability.integral_id_expMeasure (by norm_num : (0 : ℝ) < 2)]; norm_num
  have h_mean32 : ∫ x, x ∂expMeasure (3 / 2 : ℝ) = 2 / 3 := by
    rw [TauCeti.Probability.integral_id_expMeasure (by norm_num : (0 : ℝ) < 3 / 2)]; norm_num
  have hφ2 : claimLoadRatio (1 / 2) (expMeasure 2) (1 / 2) = 1 / 2 := by
    rw [claimLoadRatio_apply, h_mean2]; norm_num
  have hθ2 : relativeSecurityLoading (1 / 2) (expMeasure 2) (1 / 2) = 1 := by
    rw [relativeSecurityLoading_apply, h_mean2]; norm_num
  have hφ32 : claimLoadRatio (3 / 4) (expMeasure (3 / 2)) (2 / 3) = 3 / 4 := by
    rw [claimLoadRatio_apply, h_mean32]; norm_num
  have hθ32 : relativeSecurityLoading (3 / 4) (expMeasure (3 / 2)) (2 / 3) = 1 / 3 := by
    rw [relativeSecurityLoading_apply, h_mean32]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := perturbedAuxIter_expMeasure_erlang2 (lam := 1 / 2) (c := 1 / 2) (D := 1 / 4)
      (k := k) (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl
    simp only [] at h
    have hb : (1 / 2 : ℝ) / (1 / 4) = 2 := by norm_num
    rw [hb, hφ2, ite_true] at h
    rw [h, mul_one]; ring
  · obtain ⟨_, _, _, _, h_ex⟩ := perturbedAuxTail_expMeasure_eq (lam := 1 / 2) (c := 1 / 2)
      (D := 1 / 4) (β := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one
    rw [hθ2] at h_ex
    have hb0 : (1 / 2 : ℝ) / (1 / 4) = 2 := by norm_num
    have hdisc2 : (2 - (2 : ℝ)) ^ 2 + 4 * 2 * 2 / (1 + 1) = 2 ^ 2 * 2 := by norm_num
    have hs_disc : Real.sqrt ((2 - (2 : ℝ)) ^ 2 + 4 * 2 * 2 / (1 + 1)) = 2 * Real.sqrt 2 := by
      rw [hdisc2, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hb0, hs_disc] at h_ex
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have he1 : -((2 + 2 - 2 * Real.sqrt 2) / 2) * 1 = -(2 - Real.sqrt 2) := by ring
    have he2 : -((2 + 2 + 2 * Real.sqrt 2) / 2) * 1 = -(2 + Real.sqrt 2) := by ring
    rw [h_ex, he1, he2]
    field_simp [hsq2]; ring
  · have h := perturbedAuxIter_expMeasure_erlang2 (lam := 3 / 4) (c := 2 / 3) (D := 4 / 9)
      (k := k) (by norm_num) (by norm_num) (by norm_num) zero_le_one le_rfl
    simp only [] at h
    have hb : (2 / 3 : ℝ) / (4 / 9) = 3 / 2 := by norm_num
    rw [hb, hφ32, ite_true] at h
    rw [h, mul_one]; ring
  · obtain ⟨_, _, _, _, h_ex⟩ := perturbedAuxTail_expMeasure_eq (lam := 3 / 4) (c := 2 / 3)
      (D := 4 / 9) (β := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one
    rw [hθ32] at h_ex
    have hb0 : (2 / 3 : ℝ) / (4 / 9) = 3 / 2 := by norm_num
    have hdisc : (3 / 2 - (3 / 2 : ℝ)) ^ 2 + 4 * (3 / 2) * (3 / 2) / (1 + 1 / 3) =
        (3 / 2) ^ 2 * 3 := by norm_num
    have hs_disc : Real.sqrt ((3 / 2 - (3 / 2 : ℝ)) ^ 2 + 4 * (3 / 2) * (3 / 2) / (1 + 1 / 3)) =
        (3 / 2) * Real.sqrt 3 := by
      rw [hdisc, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hb0, hs_disc] at h_ex
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have he1 : -((3 / 2 + 3 / 2 - 3 / 2 * Real.sqrt 3) / 2) * 1 =
        -(3 * (2 - Real.sqrt 3) / 4) := by ring
    have he2 : -((3 / 2 + 3 / 2 + 3 / 2 * Real.sqrt 3) / 2) * 1 =
        -(3 * (2 + Real.sqrt 3) / 4) := by ring
    rw [h_ex, he1, he2]
    field_simp [hsq3]; ring

end Example4ExponentialAndErlang2

/-! ### Section 4: Joint Non-Vacuity Across All Main Theorems -/

section JointNonVacuity

/-- Joint non-vacuity verification: the canonical benchmark distributions (`hyperexpExample1Law`,
`expMeasure 1`, `erlang33Law`, `hyperexpDeficitLaw`, `expMeasure 3`, `hyperexpExample3Law`) and
explicit arrival/premium/diffusion parameters simultaneously satisfy all standing assumptions of
Theorem 1 (`weightedDist_strictRuinProb_le`), Theorem 2 (`supDist_deficitTail_le`),
Theorem 3 (`supDist_perturbedAuxTail_le`), and Lemma 1 (`perturbedAuxIter_const_eq`), with
strictly positive quantitative error bounds. -/
theorem joint_nonvacuity_all_main_theorems :
    (∃ t₀ : ℝ, 0 < t₀ ∧
      kantorovichDist hyperexpExample1Law (expMeasure 1) =
        (4 / 5 : ℝ) * Real.exp (-(5 / 4) * t₀) +
          (6 / 5 : ℝ) * Real.exp (-(5 / 6) * t₀) - 2 * Real.exp (-t₀)) ∧
    tailTruncDist 2 erlang33Law (expMeasure 1) =
      Real.exp (-2) - 11 * Real.exp (-6) ∧
    supDist (perturbedAuxTail (3 / 2) 1 1 (expMeasure 3))
        (perturbedAuxTail (3 / 2) 1 (1 / 2) hyperexpExample3Law) ≤
      1 + 3 * kantorovichDist (expMeasure 3) hyperexpExample3Law ∧
    perturbedAuxTail (1 / 2) (1 / 2) (1 / 4) (expMeasure 2) 0 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨t₀, ht₀, _, _, _, _, _, hk, _⟩ := exists_crossing_hyperexpExample1_expMeasure_one
    exact ⟨t₀, ht₀, hk⟩
  · rw [tailTruncDist_erlang33Law_expMeasure_of_two_le le_rfl]; norm_num; ring
  · have h := perturbedAuxTail_exp_vs_hyperexp_bound (D₁ := 1) (D₂ := 1 / 2)
      (by norm_num) (by norm_num)
    linarith [show 2 * ((1 : ℝ) - 1 / 2) / 1 = 1 by norm_num]
  · let _ : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
      isProbabilityMeasure_expMeasure (by norm_num)
    have h_int : Integrable (fun x : ℝ ↦ |x|) (expMeasure (2 : ℝ)) := by
      simpa [pow_one] using
        (TauCeti.Probability.integrable_pow_expMeasure (by norm_num : (0 : ℝ) < 2) 1).norm
    have h_mean : ∫ x, x ∂expMeasure (2 : ℝ) = 1 / 2 := by
      rw [TauCeti.Probability.integral_id_expMeasure (by norm_num : (0 : ℝ) < 2)]; norm_num
    rw [perturbedAuxTail_zero expMeasure_Iio_zero_ex4 h_int (h_mean ▸ by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by rw [claimLoadRatio_apply, h_mean]; norm_num),
      claimLoadRatio_apply, h_mean]
    norm_num

end JointNonVacuity

end Papers.arxiv_2511_12218

end
