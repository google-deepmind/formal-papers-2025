module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Lederer, Anne Sabourin, Mahsa
   Taheri, "Adaptive tail index estimation: minimal assumptions and non-asymptotic guarantees",
   arXiv:2505.22371 (v2), https://arxiv.org/abs/2505.22371. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
public import Papers.arxiv_2505_22371.GammaQuantileMono
public import Papers.arxiv_2505_22371.TailQuantile

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Karamata Decomposition and Non-Asymptotic Guarantees for the Hill Estimator

Formalizes the Karamata decomposition and non-asymptotic adaptive error bounds for the Hill
estimator under standard Lean axioms: monotone commutation with order statistics, the Rényi
`Gamma(k, k)` law of `logSurvivalSpacingStat`, the almost-sure Karamata decomposition and error
bound, high-probability bias-variance bounds, and adaptive EAV Hill guarantees.

## Main declarations

* `hasLaw_logSurvivalSpacingStat_gammaMeasure`, `hillEstimator_eq_karamata_sum_ae`,
  `hillEstimator_error_le_ae`, `hillEstimator_error_intermediate_prob`
* `hillEstimator_error_bound_prob`, `hasBiasVarianceDecompOn_hillEstimator`,
  `exists_hasBiasVarianceDecompOn_hillEstimator_of_regularVariation`
* `eav_hillEstimator_error_bound_on_event`, `eav_hillEstimator_error_bound_prob`,
  `eav_hillEstimator_error_bound_simplified_prob`,
  `counterexample_hillDecomposition_unlogged_prefactor`

## Source correspondence & errata

Corresponds to `arXiv:2505.22371v2` (`SectionHill.tex` and `Proofs.tex`):
`\eqref{eq:identityExposum}`, `\eqref{eq:exposum}`–`\eqref{eq:bias2}`, `\label{lem:decomposHill}`,
`\eqref{eq:upperBoundErrorIntermediate}`, `\label{thm:main}`, and `\label{cor:hatk}`. See
`counterexample_hillDecomposition_unlogged_prefactor` and `README.md#formalization-notes` for
the logarithmic prefactor convention in `\eqref{eq:karamata}` and `\eqref{eq:bias1}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2505_22371

/-! ### 1. Monotone Commutation with Order Statistics and Rényi Gamma Law -/

/-- Applying a monotone function `g` commutes with `TauCeti.orderStatistic`. -/
theorem Monotone.orderStatistic_comp {α β : Type*} [LinearOrder α] [LinearOrder β] {n : ℕ}
    {g : α → β} (hg : Monotone g) (idx : Fin n) (v : Fin n → α) :
    g (TauCeti.orderStatistic idx v) = TauCeti.orderStatistic idx (g ∘ v) :=
  (TauCeti.orderStatistic_comp_of_monotone g hg idx v).symm

/-- Applying `g` monotone on `s` commutes with `TauCeti.orderStatistic` on entries in `s`. -/
theorem MonotoneOn.orderStatistic_comp {α β : Type*} [LinearOrder α] [LinearOrder β] {n : ℕ}
    {s : Set α} {g : α → β} (hg : MonotoneOn g s) {v : Fin n → α} (hv : ∀ i, v i ∈ s)
    (idx : Fin n) : g (TauCeti.orderStatistic idx v) = TauCeti.orderStatistic idx (g ∘ v) :=
  (TauCeti.orderStatistic_comp_of_monotoneOn g hg hv idx).symm

/-- Membership of `thresholdOrderStat X n k ω` in `s` when `k < n` and `∀ j < n, X j ω ∈ s`. -/
theorem thresholdOrderStat_mem_of_forall_mem {Ω : Type*} {s : Set ℝ} {X : ℕ → Ω → ℝ} {n k : ℕ}
    (hkn : k < n) {ω : Ω} (hX : ∀ j < n, X j ω ∈ s) : thresholdOrderStat X n k ω ∈ s := by
  rw [thresholdOrderStat_eq_orderStatistic X hkn ω, TauCeti.orderStatistic_def]
  exact hX _ (Tuple.sort _ _).isLt

/-- Membership of `upperOrderStats X n k ω i` in `s` when `k ≤ n` and `∀ j < n, X j ω ∈ s`. -/
theorem upperOrderStats_mem_of_forall_mem {Ω : Type*} {s : Set ℝ} {X : ℕ → Ω → ℝ} {n k : ℕ}
    (hkn : k ≤ n) {ω : Ω} (hX : ∀ j < n, X j ω ∈ s) (i : Fin k) :
    upperOrderStats X n k ω i ∈ s := by
  rw [upperOrderStats_eq_orderStatistic X hkn ω i, TauCeti.orderStatistic_def]
  exact hX _ (Tuple.sort _ _).isLt

/-- Commutation of an interval-monotone map `g` on `s` with `thresholdOrderStat` for `k < n`. -/
theorem thresholdOrderStat_comp_of_monotoneOn {Ω : Type*} {s : Set ℝ} {g : ℝ → ℝ}
    (hg : MonotoneOn g s) {X : ℕ → Ω → ℝ} {n k : ℕ} (hkn : k < n) {ω : Ω}
    (hX : ∀ j < n, X j ω ∈ s) :
    g (thresholdOrderStat X n k ω) = thresholdOrderStat (fun j ω' ↦ g (X j ω')) n k ω := by
  rw [thresholdOrderStat_eq_orderStatistic X hkn ω,
    thresholdOrderStat_eq_orderStatistic (fun j ω' ↦ g (X j ω')) hkn ω]
  exact MonotoneOn.orderStatistic_comp hg (fun j : Fin n ↦ hX j.1 j.2) _

/-- Commutation of a monotone map `g` with `thresholdOrderStat` for `k < n`. -/
theorem thresholdOrderStat_comp_of_monotone {Ω : Type*} {g : ℝ → ℝ} (hg : Monotone g)
    (X : ℕ → Ω → ℝ) {n k : ℕ} (hkn : k < n) (ω : Ω) :
    g (thresholdOrderStat X n k ω) = thresholdOrderStat (fun j ω' ↦ g (X j ω')) n k ω :=
  thresholdOrderStat_comp_of_monotoneOn (hg.monotoneOn univ) hkn fun _ _ ↦ mem_univ _

/-- Commutation of an interval-monotone map `g` on `s` with `upperOrderStats` for `k ≤ n`. -/
theorem upperOrderStats_comp_of_monotoneOn {Ω : Type*} {s : Set ℝ} {g : ℝ → ℝ}
    (hg : MonotoneOn g s) {X : ℕ → Ω → ℝ} {n k : ℕ} (hkn : k ≤ n) {ω : Ω}
    (hX : ∀ j < n, X j ω ∈ s) (i : Fin k) :
    g (upperOrderStats X n k ω i) = upperOrderStats (fun j ω' ↦ g (X j ω')) n k ω i := by
  rw [upperOrderStats_eq_orderStatistic X hkn ω i,
    upperOrderStats_eq_orderStatistic (fun j ω' ↦ g (X j ω')) hkn ω i]
  exact MonotoneOn.orderStatistic_comp hg (fun j : Fin n ↦ hX j.1 j.2) _

/-- Commutation of a monotone map `g` with `upperOrderStats` for `k ≤ n`. -/
theorem upperOrderStats_comp_of_monotone {Ω : Type*} {g : ℝ → ℝ} (hg : Monotone g)
    (X : ℕ → Ω → ℝ) {n k : ℕ} (hkn : k ≤ n) (ω : Ω) (i : Fin k) :
    g (upperOrderStats X n k ω i) = upperOrderStats (fun j ω' ↦ g (X j ω')) n k ω i :=
  upperOrderStats_comp_of_monotoneOn (hg.monotoneOn univ) hkn (fun _ _ ↦ mem_univ _) i

/-- Monotonicity of `u ↦ tailQuantile μ ((1 - u)⁻¹)` on `(0, 1)`. -/
theorem monotoneOn_tailQuantile_inv_one_sub (μ : Measure ℝ) :
    MonotoneOn (fun u : ℝ ↦ tailQuantile μ ((1 - u)⁻¹)) (Ioo 0 1) := fun _ hu₁ _ hu₂ hle ↦
  monotoneOn_tailQuantile μ ((one_lt_inv₀ (sub_pos.mpr hu₁.2)).mpr (sub_lt_self 1 hu₁.1))
    ((one_lt_inv₀ (sub_pos.mpr hu₂.2)).mpr (sub_lt_self 1 hu₂.1))
    (inv_anti₀ (sub_pos.mpr hu₂.2) (sub_le_sub_left hle 1))

private lemma orderStats_congr_prefix {Ω : Type*} {X Y : ℕ → Ω → ℝ} {n k : ℕ} (hkn : k < n)
    {ω : Ω} (hXY : ∀ j < n, X j ω = Y j ω) : thresholdOrderStat X n k ω = thresholdOrderStat Y n k ω
      ∧ upperOrderStats X n k ω = upperOrderStats Y n k ω := by
  have ht : (fun j : Fin n ↦ X j ω) = fun j : Fin n ↦ Y j ω := funext fun j ↦ hXY j.1 j.2
  exact ⟨by rw [thresholdOrderStat_eq_orderStatistic X hkn,
    thresholdOrderStat_eq_orderStatistic Y hkn, ht], funext fun i ↦ by
      rw [upperOrderStats_eq_orderStatistic X hkn.le ω i,
        upperOrderStats_eq_orderStatistic Y hkn.le ω i, ht]⟩
private lemma hillEstimator_eq_inv_mul_sum_sub {Ω : Type*} (X : ℕ → Ω → ℝ) {n k : ℕ}
    (hk1 : 1 ≤ k) (ω : Ω) : hillEstimator X n k ω = (k : ℝ)⁻¹ * ∑ i : Fin k,
      (Real.log (upperOrderStats X n k ω i) - Real.log (thresholdOrderStat X n k ω)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hillEstimator_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]

/-- Rényi `Gamma(k, k)` law of the mean log-survival spacing statistic `logSurvivalSpacingStat`
for i.i.d. samples from a continuous-CDF distribution `μ`. -/
theorem hasLaw_logSurvivalSpacingStat_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ)) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) :
    HasLaw (logSurvivalSpacingStat (cdf μ) X n k) (gammaMeasure (k : ℝ) (k : ℝ)) P := by
  let X' : ℕ → Ω → ℝ := fun j ↦ (hlaw j).aemeasurable.mk (X j)
  have hX'_ae : ∀ j, X j =ᵐ[P] X' j := fun j ↦ (hlaw j).aemeasurable.ae_eq_mk
  have hlaw' : ∀ j, HasLaw (X' j) μ P := fun j ↦ (hlaw j).congr (hX'_ae j).symm
  have hmap0 : P.map (X' 0) = μ := (hlaw' 0).map_eq
  have hmul := hasLaw_mul_logSurvivalSpacingStat_gammaMeasure ((iIndepFun_congr hX'_ae).mp hindep)
    (fun j ↦ (hlaw' j).identDistrib (hlaw' 0)) (fun j ↦ (hlaw j).aemeasurable.measurable_mk)
    (by rwa [hmap0]) (by omega) hkn
  rw [hmap0] at hmul; have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hscale := (hasLaw_map (measurable_const_mul (k : ℝ)⁻¹).aemeasurable).comp hmul
  have hcomp_eq : ((k : ℝ)⁻¹ * ·) ∘ (fun ω ↦ (k : ℝ) * logSurvivalSpacingStat (cdf μ) X' n k ω) =
      logSurvivalSpacingStat (cdf μ) X' n k :=
    funext fun _ ↦ by simp [Function.comp_apply, inv_mul_cancel_left₀ hk_pos.ne']
  rw [hcomp_eq, TauCeti.Probability.gammaMeasure_map_const_mul (inv_pos.mpr hk_pos),
    div_inv_eq_mul, one_mul] at hscale
  refine hscale.congr ?_; filter_upwards [ae_all_iff.mpr hX'_ae] with ω hω
  obtain ⟨hthr, hupp⟩ := orderStats_congr_prefix hkn fun j _ ↦ hω j
  simp only [logSurvivalSpacingStat_apply, hthr, hupp]

/-! ### 2. Karamata Decomposition of the Hill Estimator (`\label{lem:decomposHill}`) -/

private lemma ae_all_cdf_mem_Ioo_and_tailQuantile_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ)) (n : ℕ) : ∀ᵐ ω ∂P, ∀ j < n,
      cdf μ (X j ω) ∈ Ioo (0 : ℝ) 1 ∧ tailQuantile μ ((1 - cdf μ (X j ω))⁻¹) = X j ω := by
  have hcdf_m : Measurable (cdf μ) := (monotone_cdf μ).measurable
  have hp : Measurable fun x : ℝ ↦ cdf μ x ∈ Ioo (0 : ℝ) 1 ∧ tailQuantile μ ((1 - cdf μ x)⁻¹) = x :=
    measurableSet_setOfPred.mp ((measurableSet_Ioo.preimage hcdf_m).inter (measurableSet_eq_fun
      ((measurable_tailQuantile μ).comp (measurable_const.sub hcdf_m).inv) measurable_id))
  have hall : ∀ i : Fin n, ∀ᵐ ω ∂P,
      cdf μ (X i ω) ∈ Ioo (0 : ℝ) 1 ∧ tailQuantile μ ((1 - cdf μ (X i ω))⁻¹) = X i ω :=
    fun i ↦ (hlaw i).ae_iff hp |>.mpr (ae_cdf_mem_Ioo_and_tailQuantile_eq μ hcont)
  filter_upwards [ae_all_iff.mpr hall] with ω hω j hj using hω ⟨j, hj⟩
private lemma logSurvivalSpacingStat_eq_log_inv_one_sub {Ω : Type*} (μ : Measure ℝ) (X : ℕ → Ω → ℝ)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (ω : Ω) :
    let U : ℕ → Ω → ℝ := fun j ω' ↦ cdf μ (X j ω')
    logSurvivalSpacingStat (cdf μ) X n k ω = (k : ℝ)⁻¹ * ∑ i : Fin k,
      (Real.log ((1 - upperOrderStats U n k ω i)⁻¹) -
        Real.log ((1 - thresholdOrderStat U n k ω)⁻¹)) := by
  rw [logSurvivalSpacingStat_eq_inv_mul_sum (cdf μ) X (by omega) ω]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [thresholdOrderStat_comp_of_monotone (monotone_cdf μ) X hkn ω,
    upperOrderStats_comp_of_monotone (monotone_cdf μ) X hkn.le ω i, Real.log_inv, Real.log_inv]
  ring

/-- Almost-sure Karamata representation decomposition of `hillEstimator X n k` into a centered
Rényi spacing term and two Karamata bias averages. -/
theorem hillEstimator_eq_karamata_sum_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ))
    {γ A : ℝ} {a b : ℝ → ℝ} (hkar : IsLogKaramataTailQuantile μ γ a b A) {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) : ∀ᵐ ω ∂P,
      let U : ℕ → Ω → ℝ := fun j ω' ↦ cdf μ (X j ω')
      let tThr : ℝ := (1 - thresholdOrderStat U n k ω)⁻¹
      let tUpp : Fin k → ℝ := fun i ↦ (1 - upperOrderStats U n k ω i)⁻¹
      1 < tThr ∧ (∀ i : Fin k, tThr ≤ tUpp i) ∧ 0 < logSurvivalSpacingStat (cdf μ) X n k ω ∧
        hillEstimator X n k ω = γ * logSurvivalSpacingStat (cdf μ) X n k ω +
          (k : ℝ)⁻¹ * ∑ i : Fin k, (a (tUpp i) - a tThr) +
          (k : ℝ)⁻¹ * ∑ i : Fin k, ∫ u in tThr..(tUpp i), b u / u := by
  rcases isLogKaramataTailQuantile_iff.mp hkar with ⟨_, hb_meas, _, hb_bdd, _, _, hrep⟩
  have hZ_pos : ∀ᵐ ω ∂P, 0 < logSurvivalSpacingStat (cdf μ) X n k ω :=
    ((hasLaw_logSurvivalSpacingStat_gammaMeasure hindep hlaw hcont hk1 hkn).ae_iff
      (measurableSet_setOfPred.mp measurableSet_Ioi)).mpr
      (TauCeti.Probability.ae_pos_gammaMeasure (k : ℝ) (k : ℝ))
  filter_upwards [ae_all_cdf_mem_Ioo_and_tailQuantile_eq hlaw hcont n, hZ_pos] with ω hω hZp
  let U : ℕ → Ω → ℝ := fun j ω' ↦ cdf μ (X j ω')
  let tThr : ℝ := (1 - thresholdOrderStat U n k ω)⁻¹
  let tUpp : Fin k → ℝ := fun i ↦ (1 - upperOrderStats U n k ω i)⁻¹
  change 1 < tThr ∧ (∀ i : Fin k, tThr ≤ tUpp i) ∧ 0 < _ ∧ hillEstimator X n k ω = _
  have hU_mem : ∀ j < n, U j ω ∈ Ioo (0 : ℝ) 1 := fun j hj ↦ (hω j hj).1
  have hU_thr := thresholdOrderStat_mem_of_forall_mem hkn hU_mem
  have hU_upp := upperOrderStats_mem_of_forall_mem hkn.le hU_mem
  have ht1 : 1 < tThr := (one_lt_inv₀ (sub_pos.mpr hU_thr.2)).mpr (sub_lt_self 1 hU_thr.1)
  have htle : ∀ i : Fin k, tThr ≤ tUpp i := fun i ↦ inv_anti₀ (sub_pos.mpr (hU_upp i).2)
    (sub_le_sub_left (thresholdOrderStat_le_upperOrderStats U hkn ω i) 1)
  have hord := orderStats_congr_prefix (X := fun j ω' ↦ tailQuantile μ ((1 - U j ω')⁻¹)) (Y := X)
    hkn fun j hj ↦ (hω j hj).2
  have hX_thr : thresholdOrderStat X n k ω = tailQuantile μ tThr := by
    rw [← hord.1, thresholdOrderStat_comp_of_monotoneOn (monotoneOn_tailQuantile_inv_one_sub μ)
      hkn hU_mem]
  have hX_upp : ∀ i : Fin k, upperOrderStats X n k ω i = tailQuantile μ (tUpp i) := fun i ↦ by
    rw [← congrFun hord.2 i, upperOrderStats_comp_of_monotoneOn
      (monotoneOn_tailQuantile_inv_one_sub μ) hkn.le hU_mem i]
  have hlogQ : ∀ t > 1, Real.log (tailQuantile μ t) =
      γ * Real.log t + a t + ∫ u in (1 : ℝ)..t, b u / u := fun t ht ↦ by
    rw [hrep t ht, Real.log_mul (Real.rpow_pos_of_pos (zero_lt_one.trans ht) γ).ne'
      (Real.exp_pos _).ne', Real.log_rpow (zero_lt_one.trans ht), Real.log_exp]; ring
  have hdiff : ∀ i : Fin k, Real.log (upperOrderStats X n k ω i) -
      Real.log (thresholdOrderStat X n k ω) = γ * (Real.log (tUpp i) - Real.log tThr) +
        (a (tUpp i) - a tThr) + ∫ u in tThr..(tUpp i), b u / u := fun i ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_div_of_bddAbove zero_lt_one hb_meas hb_bdd le_rfl ht1.le)
      (intervalIntegrable_div_of_bddAbove zero_lt_one hb_meas hb_bdd ht1.le (ht1.le.trans (htle i)))
    rw [hX_upp i, hX_thr, hlogQ (tUpp i) (ht1.trans_le (htle i)), hlogQ tThr ht1, ← hadj]; ring
  refine ⟨ht1, htle, hZp, ?_⟩
  rw [hillEstimator_eq_inv_mul_sum_sub X hk1 ω, Finset.sum_congr rfl fun i _ ↦ hdiff i,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    logSurvivalSpacingStat_eq_log_inv_one_sub μ X hk1 hkn]; ring

/-- Almost-sure upper bound on `|hillEstimator X n k ω - γ|` in terms of `logSurvivalSpacingStat`
and the running Karamata suprema `karamataSupA` and `karamataSupB`. -/
theorem hillEstimator_error_le_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ))
    {γ A : ℝ} {a b : ℝ → ℝ} (hkar : IsLogKaramataTailQuantile μ γ a b A) {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) : ∀ᵐ ω ∂P,
      let U : ℕ → Ω → ℝ := fun j ω' ↦ cdf μ (X j ω')
      let tThr : ℝ := (1 - thresholdOrderStat U n k ω)⁻¹
      |hillEstimator X n k ω - γ| ≤ γ * |logSurvivalSpacingStat (cdf μ) X n k ω - 1| +
        2 * karamataSupA a A tThr +
        karamataSupB b tThr * logSurvivalSpacingStat (cdf μ) X n k ω := by
  rcases isLogKaramataTailQuantile_iff.mp hkar with ⟨hγ, hb_meas, ha_bdd, hb_bdd, _, _, _⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  filter_upwards [hillEstimator_eq_karamata_sum_ae hindep hlaw hcont hkar hk1 hkn] with ω hdec
  rcases hdec with ⟨ht1, htle, _, hhill⟩
  let U : ℕ → Ω → ℝ := fun j ω' ↦ cdf μ (X j ω')
  let tThr : ℝ := (1 - thresholdOrderStat U n k ω)⁻¹
  let tUpp : Fin k → ℝ := fun i ↦ (1 - upperOrderStats U n k ω i)⁻¹
  change |hillEstimator X n k ω - γ| ≤ _
  have hsub : hillEstimator X n k ω - γ = γ * (logSurvivalSpacingStat (cdf μ) X n k ω - 1) +
      (k : ℝ)⁻¹ * ∑ i : Fin k, (a (tUpp i) - a tThr) +
      (k : ℝ)⁻¹ * ∑ i : Fin k, ∫ u in tThr..(tUpp i), b u / u := by linarith [hhill]
  have htermA : |(k : ℝ)⁻¹ * ∑ i : Fin k, (a (tUpp i) - a tThr)| ≤ 2 * karamataSupA a A tThr := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
    have hi_le : ∀ i : Fin k, |a (tUpp i) - a tThr| ≤ 2 * karamataSupA a A tThr := fun i ↦ by
      linarith [show |a (tUpp i) - a tThr| ≤ |a (tUpp i) - A| + |a tThr - A| by
          simpa [sub_sub_sub_cancel_right] using abs_sub (a (tUpp i) - A) (a tThr - A),
        abs_sub_le_karamataSupA ha_bdd (ht1.le.trans (htle i)) (htle i),
        abs_sub_le_karamataSupA ha_bdd ht1.le le_rfl]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hi_le i)) (inv_pos.mpr hk_pos).le).trans_eq ?_
    simp [Finset.sum_const, inv_mul_cancel_left₀ hk_pos.ne']
  have htermB : |(k : ℝ)⁻¹ * ∑ i : Fin k, ∫ u in tThr..(tUpp i), b u / u| ≤
      karamataSupB b tThr * logSurvivalSpacingStat (cdf μ) X n k ω := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
    have hi_int : ∀ i : Fin k, |∫ u in tThr..(tUpp i), b u / u| ≤
        karamataSupB b tThr * (Real.log (tUpp i) - Real.log tThr) := fun i ↦ by
      have ht_pos : 0 < tThr := zero_lt_one.trans ht1
      have hu_pos : 0 < tUpp i := ht_pos.trans_le (htle i)
      have hint_abs := (intervalIntegrable_div_of_bddAbove zero_lt_one hb_meas hb_bdd ht1.le
        (ht1.le.trans (htle i))).norm
      have hint_inv : IntervalIntegrable (fun u ↦ karamataSupB b tThr * u⁻¹) volume tThr (tUpp i) :=
        ((ContinuousOn.inv₀ continuousOn_id fun u hu ↦ by
          rw [uIcc_of_le (htle i)] at hu; exact (ht_pos.trans_le hu.1).ne').const_mul
            _).intervalIntegrable
      refine (intervalIntegral.abs_integral_le_integral_abs (htle i)).trans
        ((intervalIntegral.integral_mono_on (htle i) hint_abs hint_inv fun u hu ↦ ?_).trans_eq ?_)
      · rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht_pos.trans_le hu.1), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (abs_le_karamataSupB hb_bdd (ht1.le.trans hu.1) hu.1)
          (inv_pos.mpr (ht_pos.trans_le hu.1)).le
      · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht_pos hu_pos,
          Real.log_div hu_pos.ne' ht_pos.ne']
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hi_int i)) (inv_pos.mpr hk_pos).le).trans_eq ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (k : ℝ)⁻¹, mul_assoc,
      ← logSurvivalSpacingStat_eq_log_inv_one_sub μ X hk1 hkn ω]
  have htri2 := abs_add_le (γ * (logSurvivalSpacingStat (cdf μ) X n k ω - 1))
    ((k : ℝ)⁻¹ * ∑ i : Fin k, (a (tUpp i) - a tThr))
  rw [abs_mul, abs_of_pos hγ] at htri2; rw [hsub]
  linarith [abs_add_le (γ * (logSurvivalSpacingStat (cdf μ) X n k ω - 1) +
    (k : ℝ)⁻¹ * ∑ i : Fin k, (a (tUpp i) - a tThr))
    ((k : ℝ)⁻¹ * ∑ i : Fin k, ∫ u in tThr..(tUpp i), b u / u)]

/-! ### 3. High-Probability Bias-Variance Upper Bounds (Theorem 2) -/

private lemma probReal_ge_one_sub_of_ae_and_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {P₀ : Ω → Prop} {E₁ E₂ G : Set Ω} {δ₁ δ₂ : ℝ} (hae : ∀ᵐ ω ∂P, P₀ ω)
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hp₁ : 1 - δ₁ ≤ P.real E₁)
    (hp₂ : 1 - δ₂ ≤ P.real E₂) (hsub : ∀ ω, P₀ ω → ω ∈ E₁ → ω ∈ E₂ → ω ∈ G) :
    1 - (δ₁ + δ₂) ≤ P.real G := by
  let N : Set Ω := toMeasurable P {ω | ¬ P₀ ω}; let F : Set Ω := Nᶜ ∩ (E₁ ∩ E₂)
  have hN_null : P.real N = 0 := by
    rw [measureReal_def, measure_toMeasurable, ae_iff.mp hae, ENNReal.toReal_zero]
  have hF_meas : MeasurableSet F := (measurableSet_toMeasurable P _).compl.inter (hE₁.inter hE₂)
  have hFG : F ⊆ G := fun ω ⟨hωN, hω1, hω2⟩ ↦
    hsub ω (by by_contra hnot; exact hωN (subset_toMeasurable P _ hnot)) hω1 hω2
  have hu1 := measureReal_union_le (μ := P) N (E₁ᶜ ∪ E₂ᶜ)
  have hu2 := measureReal_union_le (μ := P) E₁ᶜ E₂ᶜ
  rw [hN_null, zero_add] at hu1
  rw [probReal_compl_eq_one_sub hE₁, probReal_compl_eq_one_sub hE₂] at hu2
  have hFc : P.real Fᶜ ≤ δ₁ + δ₂ := by rw [show Fᶜ = N ∪ (E₁ᶜ ∪ E₂ᶜ) by ext; simp [F]]; linarith
  rw [probReal_compl_eq_one_sub hF_meas] at hFc
  exact (by linarith : 1 - (δ₁ + δ₂) ≤ P.real F).trans (measureReal_mono hFG)

/-- Intermediate high-probability upper bound on `|hillEstimator X n k ω - γ|` before monotonicity
simplification of `orderStatDevR` and `subGammaUpperV` at `k = 1`. -/
theorem hillEstimator_error_intermediate_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ))
    {γ A : ℝ} {a b : ℝ → ℝ} (hkar : IsLogKaramataTailQuantile μ γ a b A) {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    let s := (n : ℝ) / (((k : ℝ) + 1) * (1 + orderStatDevR (k + 1) (δ / 2)))
    P.real {ω | |hillEstimator X n k ω - γ| ≤ γ * hillDevV k δ + 2 * karamataSupA a A s +
      (1 + subGammaUpperV k (δ / 2)) * karamataSupB b s} ≥ 1 - δ := by
  rcases isLogKaramataTailQuantile_iff.mp hkar with ⟨hγ, _, ha_bdd, hb_bdd, _, _, _⟩
  let X' : ℕ → Ω → ℝ := fun j ↦ (hlaw j).aemeasurable.mk (X j)
  have hX'_meas : ∀ j, Measurable (X' j) := fun j ↦ (hlaw j).aemeasurable.measurable_mk
  have hX'_ae : ∀ j, X j =ᵐ[P] X' j := fun j ↦ (hlaw j).aemeasurable.ae_eq_mk
  have hindep' : iIndepFun X' P := (iIndepFun_congr hX'_ae).mp hindep
  have hlaw' : ∀ j, HasLaw (X' j) μ P := fun j ↦ (hlaw j).congr (hX'_ae j).symm
  let U' : ℕ → Ω → ℝ := fun j ω ↦ cdf μ (X' j ω)
  have hU'_meas : ∀ j, Measurable (U' j) := fun j ↦ (monotone_cdf μ).measurable.comp (hX'_meas j)
  have hindepU : iIndepFun U' P := hindep'.comp (fun _ ↦ cdf μ) fun _ ↦ (monotone_cdf μ).measurable
  have hlawU : ∀ j, HasLaw (U' j) (uniformMeasure 0 1) P := fun j ↦
    HasLaw.fun_comp ⟨(monotone_cdf μ).measurable.aemeasurable, map_cdf_eq_uniformMeasure μ hcont⟩
      (hlaw' j)
  have hδ2 : δ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hδ.1, by linarith [hδ.2]⟩
  let rU : ℝ := (((k : ℝ) + 1) / (n : ℝ)) * (1 + orderStatDevR (k + 1) (δ / 2))
  let Z' : Ω → ℝ := logSurvivalSpacingStat (cdf μ) X' n k
  have hE₁_meas : MeasurableSet {ω | 1 - thresholdOrderStat U' n k ω ≤ rU} := measurableSet_le
    (measurable_const.sub (measurable_thresholdOrderStat hU'_meas n k)) measurable_const
  have hE₂_meas : MeasurableSet {ω | |Z' ω - 1| ≤ hillDevV k δ} := measurableSet_le
    (continuous_abs.measurable.comp ((measurable_logSurvivalSpacingStat (monotone_cdf μ).measurable
      hX'_meas n k).sub measurable_const)) measurable_const
  have hp₁ := measureReal_one_sub_thresholdOrderStat_le_mul_one_add_orderStatDevR hindepU hlawU hkn
    hδ2
  have hp₂ := measureReal_abs_sub_one_le_hillDevV hk1 hδ.1
    (hasLaw_logSurvivalSpacingStat_gammaMeasure hindep' hlaw' hcont hk1 hkn)
  have hae := (ae_all_iff.mpr hX'_ae).and ((ae_all_cdf_mem_Ioo_and_tailQuantile_eq hlaw' hcont
    n).and (hillEstimator_error_le_ae hindep' hlaw' hcont hkar hk1 hkn))
  rw [show 1 - δ = 1 - (δ / 2 + δ / 2) by ring]
  refine probReal_ge_one_sub_of_ae_and_two hae hE₁_meas hE₂_meas hp₁ hp₂ ?_
  rintro ω ⟨hXX', hIoo, herr⟩ hω1 hω2
  have hU_thr := thresholdOrderStat_mem_of_forall_mem (X := U') (s := Ioo 0 1) hkn
    fun j hj ↦ (hIoo j hj).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hR_pos : 0 < 1 + orderStatDevR (k + 1) (δ / 2) := by
    linarith [orderStatDevR_nonneg (k := k + 1) hδ2.1 hδ2.2.le]
  have hs_le : (n : ℝ) / (((k : ℝ) + 1) * (1 + orderStatDevR (k + 1) (δ / 2))) ≤
      (1 - thresholdOrderStat U' n k ω)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (sub_pos.mpr hU_thr.2), inv_div]
    exact (show 1 - thresholdOrderStat U' n k ω ≤ rU from hω1).trans_eq (by dsimp [rU]; ring)
  have hZ_le : Z' ω ≤ 1 + subGammaUpperV k (δ / 2) :=
    by linarith [(le_abs_self (Z' ω - 1)).trans hω2, hillDevV_le_subGammaUpperV hk1 hδ]
  have hb_nn := karamataSupB_nonneg hb_bdd ((1 - thresholdOrderStat U' n k ω)⁻¹)
  have hV_nn : 0 ≤ 1 + subGammaUpperV k (δ / 2) := by
    linarith [subGammaUpperV_nonneg (k := k) hδ2.1 (by linarith [hδ2.2])]
  have hprod_le := (mul_le_mul_of_nonneg_left hZ_le hb_nn).trans ((mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_left (antitone_karamataSupB hb_bdd hs_le) hV_nn))
  obtain ⟨hthr, hupp⟩ := orderStats_congr_prefix hkn fun j _ ↦ hXX' j
  have hcongr : hillEstimator X n k ω = hillEstimator X' n k ω := by
    simp only [hillEstimator_apply, hthr, hupp]
  change |hillEstimator X n k ω - γ| ≤ _; rw [hcongr]
  linarith [herr, antitone_karamataSupA ha_bdd hs_le,
    mul_le_mul_of_nonneg_left (show |Z' ω - 1| ≤ hillDevV k δ from hω2) hγ.le]

/-- Pointwise `1 - δ` high-probability bias-variance bound `|hillEstimator X n k - γ| ≤
γ * hillDevV k δ + hillBiasB a b A k n δ` for `1 ≤ k < n`. -/
theorem hillEstimator_error_bound_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ))
    {γ A : ℝ} {a b : ℝ → ℝ} (hkar : IsLogKaramataTailQuantile μ γ a b A) {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    P.real {ω | |hillEstimator X n k ω - γ| ≤
      γ * hillDevV k δ + hillBiasB a b A k n δ} ≥ 1 - δ := by
  rcases isLogKaramataTailQuantile_iff.mp hkar with ⟨_, _, ha_bdd, hb_bdd, _, _, _⟩
  have hδ2 : δ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hδ.1, by linarith [hδ.2]⟩
  have hR_anti := orderStatDevR_antitone_left le_rfl (by omega : 1 ≤ k + 1) hδ2.1 hδ2.2.le
  have hR_pos : 0 < 1 + orderStatDevR (k + 1) (δ / 2) := by
    linarith [orderStatDevR_nonneg (k := k + 1) hδ2.1 hδ2.2.le]
  have hs_le : (n : ℝ) / (((k : ℝ) + 1) * (1 + orderStatDevR 1 (δ / 2))) ≤
      (n : ℝ) / (((k : ℝ) + 1) * (1 + orderStatDevR (k + 1) (δ / 2))) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hV_le : 1 + subGammaUpperV k (δ / 2) ≤ 1 + subGammaUpperV 1 (δ / 2) := by
    linarith [subGammaUpperV_antitone_left le_rfl hk1 hδ2.1 (by linarith [hδ2.2])]
  have hV1_nn : 0 ≤ 1 + subGammaUpperV 1 (δ / 2) := by
    linarith [subGammaUpperV_nonneg (k := 1) hδ2.1 (by linarith [hδ2.2])]
  have hb_nn := karamataSupB_nonneg hb_bdd
    ((n : ℝ) / (((k : ℝ) + 1) * (1 + orderStatDevR (k + 1) (δ / 2))))
  refine (hillEstimator_error_intermediate_prob hindep hlaw hcont hkar hk1 hkn hδ).trans
    (measureReal_mono fun ω hω ↦ ?_)
  change |hillEstimator X n k ω - γ| ≤ γ * hillDevV k δ + hillBiasB a b A k n δ; rw [hillBiasB_def]
  linarith [(mul_le_mul_of_nonneg_right hV_le hb_nn).trans
    (mul_le_mul_of_nonneg_left (antitone_karamataSupB hb_bdd hs_le) hV1_nn),
    antitone_karamataSupA ha_bdd hs_le, show |hillEstimator X n k ω - γ| ≤ _ from hω]

/-- Non-asymptotic bias-variance decomposition `HasBiasVarianceDecompOn` of `hillEstimator` on
`{1, ..., n - 1}` with profiles `hillDevV` and `hillBiasB a b A`. -/
theorem hasBiasVarianceDecompOn_hillEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf μ)) {γ A : ℝ} {a b : ℝ → ℝ}
    (hkar : IsLogKaramataTailQuantile μ γ a b A) (n : ℕ) :
    HasBiasVarianceDecompOn P (fun k ω ↦ hillEstimator X n k ω) γ hillDevV (hillBiasB a b A)
      n (n - 1) := by
  rcases isLogKaramataTailQuantile_iff.mp hkar with ⟨hγ, _, ha_bdd, hb_bdd, ha_lim, hb_lim, _⟩
  rw [hasBiasVarianceDecompOn_iff, hasBiasVarianceBound_iff]
  refine ⟨isVarianceProfile_hillDevV, isBiasProfile_hillBiasB ha_bdd hb_bdd ha_lim hb_lim,
    hγ, fun k _ ↦ measurable_hillEstimator hmeas n k, fun δ hδ k hk ↦ ?_⟩
  rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
  exact hillEstimator_error_bound_prob hindep hlaw hcont hkar hk1 (by omega) hδ

/-- Regular-variation entry point producing a logarithmic Karamata representation `(a, b, A)` and
`HasBiasVarianceDecompOn` for `hillEstimator` whenever `survivalFun μ` is regularly varying of
index `-(1 / γ)`. -/
theorem exists_hasBiasVarianceDecompOn_hillEstimator_of_regularVariation {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) μ P) (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf μ))
    {γ : ℝ} (hγ : 0 < γ) (hm₀ : ∃ m₀ > 0, μ (Iio m₀) = 0)
    (hrv : Asymptotics.IsRegularlyVarying (survivalFun μ) (-(1 / γ))) (n : ℕ) :
    ∃ (a b : ℝ → ℝ) (A : ℝ), IsLogKaramataTailQuantile μ γ a b A ∧ HasBiasVarianceDecompOn P
      (fun k ω ↦ hillEstimator X n k ω) γ hillDevV (hillBiasB a b A) n (n - 1) := by
  obtain ⟨a, b, A, hkar⟩ := exists_isLogKaramataTailQuantile hγ hm₀ hrv
  exact ⟨a, b, A, hkar, hasBiasVarianceDecompOn_hillEstimator hindep hlaw hmeas hcont hkar n⟩

/-! ### 4. Guarantees of the Adaptive (EAV) Hill Estimator (`\label{cor:hatk}`) -/

/-- Event-wise adaptive error bound for `hillEstimator` at the EAV selector `eavK` on
`unifDevEvent`. -/
theorem eav_hillEstimator_error_bound_on_event {Ω : Type*} {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    {γ A : ℝ} {a b : ℝ → ℝ} (hkar : IsLogKaramataTailQuantile μ γ a b A) {δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) {n k₀ : ℕ} {grid : Finset ℕ}
    (hw : IsWideGrid γ hillDevV (hillBiasB a b A) (gridTol δ grid) n grid)
    (hk₀ : minExtremeKInf hillDevV δ grid ≤ k₀)
    (hn₀ : k₀ ≤ oracleK γ hillDevV (hillBiasB a b A) (gridTol δ grid) n grid) {ω : Ω}
    (hω : ω ∈ unifDevEvent (fun k ω' ↦ hillEstimator X n k ω') γ hillDevV (hillBiasB a b A)
      δ n grid) :
    let kHat : ℕ := eavK (fun k ω' ↦ hillEstimator X n k ω') hillDevV δ k₀ grid ω
    let kStar : ℕ := oracleK γ hillDevV (hillBiasB a b A) (gridTol δ grid) n grid
    |hillEstimator X n kHat ω - γ| ≤ (4 * hillEstimator X n kHat ω /
      (1 - 2 * hillDevV kHat (gridTol δ grid)) + 2 * γ) * hillDevV kStar (gridTol δ grid) := by
  rcases isLogKaramataTailQuantile_iff.mp hkar with ⟨hγ, _, ha_bdd, hb_bdd, ha_lim, hb_lim, _⟩
  exact av_error_bound_on_event hγ isVarianceProfile_hillDevV
    (isBiasProfile_hillBiasB ha_bdd hb_bdd ha_lim hb_lim) hδ hw hk₀ hn₀ hω

/-- High-probability (`≥ 1 - δ`) adaptive error bound for `hillEstimator` at `eavK`. -/
theorem eav_hillEstimator_error_bound_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf μ)) {γ A : ℝ} {a b : ℝ → ℝ}
    (hkar : IsLogKaramataTailQuantile μ γ a b A) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {n k₀ : ℕ}
    {grid : Finset ℕ} (hgrid : grid ⊆ Finset.Icc 1 (n - 1))
    (hw : IsWideGrid γ hillDevV (hillBiasB a b A) (gridTol δ grid) n grid)
    (hk₀ : minExtremeKInf hillDevV δ grid ≤ k₀)
    (hn₀ : k₀ ≤ oracleK γ hillDevV (hillBiasB a b A) (gridTol δ grid) n grid) :
    let kHat : Ω → ℕ := eavK (fun k ω' ↦ hillEstimator X n k ω') hillDevV δ k₀ grid
    let kStar : ℕ := oracleK γ hillDevV (hillBiasB a b A) (gridTol δ grid) n grid
    P.real {ω | |hillEstimator X n (kHat ω) ω - γ| ≤ (4 * hillEstimator X n (kHat ω) ω /
      (1 - 2 * hillDevV (kHat ω) (gridTol δ grid)) + 2 * γ) * hillDevV kStar (gridTol δ grid)} ≥
        1 - δ :=
  av_error_bound_prob (hasBiasVarianceDecompOn_hillEstimator hindep hlaw hmeas hcont hkar n) hδ
    hgrid hw hk₀ hn₀

/-- Simplified high-probability (`≥ 1 - δ`) adaptive Hill error bound
`6 * γ * V(k*, δ_G) / (1 - 6 * V(k*, δ_G))` when `hillDevV kStar (gridTol δ grid) < 1 / 6`. -/
theorem eav_hillEstimator_error_bound_simplified_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf μ)) {γ A : ℝ} {a b : ℝ → ℝ}
    (hkar : IsLogKaramataTailQuantile μ γ a b A) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {n k₀ : ℕ}
    {grid : Finset ℕ} (hgrid : grid ⊆ Finset.Icc 1 (n - 1))
    (hw : IsWideGrid γ hillDevV (hillBiasB a b A) (gridTol δ grid) n grid)
    (hk₀ : minExtremeKInf hillDevV δ grid ≤ k₀)
    (hn₀ : k₀ ≤ oracleK γ hillDevV (hillBiasB a b A) (gridTol δ grid) n grid)
    (hV6 : hillDevV (oracleK γ hillDevV (hillBiasB a b A) (gridTol δ grid) n grid)
      (gridTol δ grid) < 1 / 6) :
    let kHat : Ω → ℕ := eavK (fun k ω' ↦ hillEstimator X n k ω') hillDevV δ k₀ grid
    let kStar : ℕ := oracleK γ hillDevV (hillBiasB a b A) (gridTol δ grid) n grid
    P.real {ω | |hillEstimator X n (kHat ω) ω - γ| ≤ (6 * γ /
      (1 - 6 * hillDevV kStar (gridTol δ grid))) * hillDevV kStar (gridTol δ grid)} ≥ 1 - δ :=
  av_error_bound_simplified_prob
    (hasBiasVarianceDecompOn_hillEstimator hindep hlaw hmeas hcont hkar n) hδ hgrid hw hk₀ hn₀ hV6

/-! ### 5. Counterexample to Unlogged Multiplicative Karamata Prefactors -/

private noncomputable def ceQuantileMap (u : ℝ) : ℝ :=
  if u < 1 then (1 / 20000) * ((1 - max u 0)⁻¹ + 200) else 201 / 20000
private noncomputable def ceShiftedPareto : Measure ℝ := (uniformMeasure 0 1).map ceQuantileMap
private noncomputable def ceMultA (t : ℝ) : ℝ := (1 / 20000) * (1 + 200 / t)
private lemma measurable_ceQuantileMap : Measurable ceQuantileMap :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) (measurable_const.mul
    ((measurable_const.sub (measurable_id.max measurable_const)).inv.add measurable_const))
      measurable_const
private lemma ceQuantileMap_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ceQuantileMap u = (1 / 20000) * ((1 - u)⁻¹ + 200) := by
  simp only [ceQuantileMap, ite_eq_left hu.2, max_eq_left hu.1.le]
private lemma uniformMeasure_Ioo (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    uniformMeasure 0 1 (Ioo a b) = ENNReal.ofReal (b - a) := by
  rw [uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    inter_eq_left.mpr (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc ha hb)), Real.volume_Ioo]
private lemma log_le_sub_one_of_pos {y : ℝ} (hy : 0 < y) : Real.log y ≤ y - 1 := by
  linarith [Real.add_one_le_exp (Real.log y), Real.exp_log hy]
private lemma cdf_ceShiftedPareto (x : ℝ) :
    cdf ceShiftedPareto x = 1 - (max 1 (20000 * x - 200))⁻¹ := by
  let _ : IsProbabilityMeasure ceShiftedPareto :=
    (Measure.isProbabilityMeasure_map_iff measurable_ceQuantileMap.aemeasurable).mpr inferInstance
  have hunif_Ioo : ∀ᵐ u ∂uniformMeasure 0 1, u ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; change uniformMeasure 0 1 (Ioo (0 : ℝ) 1)ᶜ = 0
    have hset : (Ioo (0 : ℝ) 1)ᶜ ∩ Ioc 0 1 = {(1 : ℝ)} := by
      ext u; simp only [mem_inter_iff, mem_compl_iff, mem_Ioo, mem_Ioc, mem_singleton_iff]
      exact ⟨fun ⟨hn, h0, h1⟩ ↦ le_antisymm h1 (not_lt.mp fun h ↦ hn ⟨h0, h⟩),
        fun h ↦ by subst h; simp⟩
    rw [uniformMeasure_apply, hset, measure_singleton, mul_zero]
  set m : ℝ := max 1 (20000 * x - 200); set p : ℝ := 1 - m⁻¹
  have hm0 : 0 < m := zero_lt_one.trans_le (le_max_left _ _)
  have hp0 : 0 ≤ p := sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_max_left _ _))
  have hp1 : p < 1 := sub_lt_self 1 (inv_pos.mpr hm0)
  have hae_Iic : (ceQuantileMap ⁻¹' Iic x : Set ℝ) =ᵐ[uniformMeasure 0 1] Iic p := by
    filter_upwards [hunif_Ioo] with u hu
    simp only [mem_preimage, mem_Iic, ceQuantileMap_of_mem_Ioo hu]
    have hu_gt1 : 1 < (1 - u)⁻¹ := (one_lt_inv₀ (sub_pos.mpr hu.2)).mpr (sub_lt_self 1 hu.1)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · linarith [(inv_le_comm₀ (sub_pos.mpr hu.2) hm0).mp (le_max_of_le_right (by linarith))]
    · have hle : (1 - u)⁻¹ ≤ m :=
        (inv_le_comm₀ hm0 (sub_pos.mpr hu.2)).mp (by dsimp [p] at h; linarith)
      rcases le_or_gt (20000 * x - 200) 1 with hx | hx <;>
        [linarith [show m = 1 from max_eq_left hx];
          linarith [show m = 20000 * x - 200 from max_eq_right hx.le]]
  rw [cdf_eq_real, ceShiftedPareto, map_measureReal_apply measurable_ceQuantileMap
    measurableSet_Iic, measureReal_congr hae_Iic, ← cdf_eq_real, cdf_uniformMeasure zero_lt_one p]
  split_ifs <;> linarith
private lemma cdf_ceQuantileMap {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf ceShiftedPareto (ceQuantileMap u) = u := by
  rw [cdf_ceShiftedPareto, ceQuantileMap_of_mem_Ioo hu,
    show 20000 * ((1 / 20000 : ℝ) * ((1 - u)⁻¹ + 200)) - 200 = (1 - u)⁻¹ by ring,
    max_eq_right ((one_lt_inv₀ (sub_pos.mpr hu.2)).mpr (sub_lt_self 1 hu.1)).le,
    inv_inv, sub_sub_cancel]

/-- Counterexample to unlogged multiplicative Karamata prefactors: on a shifted Pareto law `μ`
supported on `[201 / 20000, ∞)` with continuous CDF, `survivalFun μ` regularly varying with index
`-1` (`γ = 1`), and `tailQuantile μ t = a_mult t * t ^ 1 * exp (∫ u in 1..t, 0 / u)` for `t > 1`
(`a_mult t → A_mult = 1 / 20000 > 0`, `b ≡ 0`), plugging unlogged `a_mult` into `karamataSupA` and
`hillBiasB` violates both the almost-sure decomposition bound (`n = 2, k = 1`) and the
high-probability bound (`n = 65, k = 64, δ = 1 / 4`). -/
theorem counterexample_hillDecomposition_unlogged_prefactor :
    ∃ (μ : Measure ℝ) (a_mult : ℝ → ℝ) (A_mult : ℝ),
      let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
      ∃ X : ℕ → (ℕ → ℝ) → ℝ, IsProbabilityMeasure μ ∧ Continuous (cdf μ) ∧
        μ (Iio (201 / 20000 : ℝ)) = 0 ∧ Asymptotics.IsRegularlyVarying (survivalFun μ) (-1) ∧
        0 < A_mult ∧ BddAbove ((fun x ↦ |a_mult x - A_mult|) '' Ici 1) ∧
        Tendsto a_mult atTop (𝓝 A_mult) ∧ (∀ t > 1, 0 < a_mult t ∧
          tailQuantile μ t = a_mult t * t ^ (1 : ℝ) * Real.exp (∫ u in (1 : ℝ)..t, (0 : ℝ) / u)) ∧
        iIndepFun X P ∧ (∀ j, HasLaw (X j) μ P) ∧ (∀ j, Measurable (X j)) ∧
        (¬ ∀ᵐ ω ∂P,
          let U : ℕ → (ℕ → ℝ) → ℝ := fun j ω' ↦ cdf μ (X j ω')
          let tThr : ℝ := (1 - thresholdOrderStat U 2 1 ω)⁻¹
          |hillEstimator X 2 1 ω - 1| ≤ 1 * |logSurvivalSpacingStat (cdf μ) X 2 1 ω - 1| +
            2 * karamataSupA a_mult A_mult tThr +
            karamataSupB (fun _ ↦ 0) tThr * logSurvivalSpacingStat (cdf μ) X 2 1 ω) ∧
        P.real {ω | |hillEstimator X 65 64 ω - 1| ≤
          1 * hillDevV 64 (1 / 4) + hillBiasB a_mult (fun _ ↦ 0) A_mult 64 65 (1 / 4)} <
            1 - 1 / 4 := by
  let hprobμ : IsProbabilityMeasure ceShiftedPareto :=
    (Measure.isProbabilityMeasure_map_iff measurable_ceQuantileMap.aemeasurable).mpr inferInstance
  let μ0 : ℕ → Measure ℝ := fun _ ↦ uniformMeasure 0 1
  let P : Measure (ℕ → ℝ) := Measure.infinitePi μ0; let _ : IsProbabilityMeasure P := inferInstance
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ceQuantileMap (ω j)
  refine ⟨ceShiftedPareto, ceMultA, 1 / 20000, X, hprobμ, ?_⟩
  have hcont : Continuous (cdf ceShiftedPareto) := by
    rw [funext cdf_ceShiftedPareto]; exact continuous_const.sub
      ((continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)).inv₀
        fun x ↦ (zero_lt_one.trans_le (le_max_left 1 (20000 * x - 200))).ne')
  have hsupp : ceShiftedPareto (Iio (201 / 20000 : ℝ)) = 0 := by
    rw [ceShiftedPareto, Measure.map_apply measurable_ceQuantileMap measurableSet_Iio]
    convert measure_empty (μ := uniformMeasure 0 1)
    ext u; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt, ceQuantileMap]
    split_ifs with hu
    · linarith [(one_le_inv₀ (sub_pos.mpr (max_lt hu zero_lt_one))).mpr
        (sub_le_self 1 (le_max_right u 0))]
    · norm_num
  have hrv : Asymptotics.IsRegularlyVarying (survivalFun ceShiftedPareto) (-1) := by
    have hsurv : ∀ x : ℝ, survivalFun ceShiftedPareto x = (max 1 (20000 * x - 200))⁻¹ := fun x ↦ by
      rw [survivalFun_def, cdf_ceShiftedPareto x]; ring
    rw [Asymptotics.isRegularlyVarying_iff]
    refine ⟨Eventually.of_forall fun x ↦ by
      rw [hsurv]; exact inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)), fun r hr ↦ ?_⟩
    have h0 : Tendsto (fun x : ℝ ↦ 1 / (100 * x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
    have hlim : Tendsto (fun x : ℝ ↦ (1 - 1 / (100 * x)) / (r - 1 / (100 * x))) atTop
        (𝓝 (r ^ (-1 : ℝ))) := by
      rw [Real.rpow_neg_one, show r⁻¹ = (1 - 0) / (r - 0) by ring]
      exact Filter.Tendsto.div (tendsto_const_nhds.sub h0) (tendsto_const_nhds.sub h0) (by linarith)
    refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop (max 1 (1 / r))] with x hx
    have hx1 : 1 ≤ x := (le_max_left 1 (1 / r)).trans hx
    have hrx1 : 1 ≤ r * x := by
      have h := mul_le_mul_of_nonneg_left ((le_max_right 1 (1 / r)).trans hx) hr.le
      rwa [mul_one_div_cancel hr.ne'] at h
    rw [hsurv (r * x), hsurv x, max_eq_right (by linarith), max_eq_right (by linarith), inv_div_inv,
      show 20000 * x - 200 = 20000 * x * (1 - 1 / (100 * x)) by
        field_simp [(by positivity : x ≠ 0)]; ring,
      show 20000 * (r * x) - 200 = 20000 * x * (r - 1 / (100 * x)) by
        field_simp [(by positivity : x ≠ 0)]; ring,
      mul_div_mul_left _ _ (by positivity)]
  have hpt_a : ∀ x ≥ (1 : ℝ), |ceMultA x - 1 / 20000| ≤ 1 / 100 := fun x hx ↦ by
    rw [show ceMultA x - 1 / 20000 = (1 / 100) / x by dsimp [ceMultA]; ring,
      abs_of_pos (div_pos (by norm_num) (zero_lt_one.trans_le hx))]
    exact div_le_self (by norm_num) hx
  have ha_sup_le : ∀ s : ℝ, karamataSupA ceMultA (1 / 20000) s ≤ 1 / 100 := fun s ↦ by
    rw [karamataSupA_def]; refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨x, hx, rfl⟩; exact hpt_a x ((le_max_left 1 s).trans hx)
  have ha_bdd : BddAbove ((fun x ↦ |ceMultA x - 1 / 20000|) '' Ici 1) := by
    refine ⟨1 / 100, ?_⟩; rintro _ ⟨x, hx, rfl⟩; exact hpt_a x hx
  have hb_sup_zero : ∀ s : ℝ, karamataSupB (fun _ : ℝ ↦ (0 : ℝ)) s = 0 := fun s ↦ by
    rw [karamataSupB_eq_karamataSupA_zero, karamataSupA_const]
  have ha_lim : Tendsto ceMultA atTop (𝓝 (1 / 20000)) := by
    have hmul := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_id (a := (200 : ℝ)))).const_mul (1 / 20000 : ℝ)
    rwa [add_zero, mul_one] at hmul
  have hQ_rep : ∀ t > 1, 0 < ceMultA t ∧ tailQuantile ceShiftedPareto t =
      ceMultA t * t ^ (1 : ℝ) * Real.exp (∫ u in (1 : ℝ)..t, (0 : ℝ) / u) := fun t ht ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans ht; refine ⟨by dsimp [ceMultA]; positivity, ?_⟩
    have hset : {x : ℝ | 1 - 1 / t ≤ cdf ceShiftedPareto x} = Ici ((1 / 20000) * (t + 200)) := by
      ext x; simp only [mem_ofPred_eq, mem_Ici, cdf_ceShiftedPareto, one_div]
      rw [show (1 - t⁻¹ ≤ 1 - (max 1 (20000 * x - 200))⁻¹ ↔
        (max 1 (20000 * x - 200))⁻¹ ≤ t⁻¹) from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
        inv_le_inv₀ (zero_lt_one.trans_le (le_max_left _ _)) ht_pos, le_max_iff]
      exact ⟨fun h ↦ h.elim (fun _ ↦ by linarith) fun _ ↦ by linarith,
        fun _ ↦ Or.inr (by linarith)⟩
    simp only [tailQuantile_def, Measure.quantile_def, zero_div, intervalIntegral.integral_zero,
      Real.exp_zero, mul_one, Real.rpow_one, hset, csInf_Ici]
    dsimp [ceMultA]; field_simp [ht_pos.ne']
  have hindepX : iIndepFun X P := iIndepFun_infinitePi (P := μ0) fun _ ↦ measurable_ceQuantileMap
  have hmeasX : ∀ j, Measurable (X j) := fun j ↦
    measurable_ceQuantileMap.comp (measurable_pi_apply j)
  have hlawX : ∀ j, HasLaw (X j) ceShiftedPareto P := fun j ↦
    HasLaw.fun_comp ⟨measurable_ceQuantileMap.aemeasurable, rfl⟩
      (measurePreserving_eval_infinitePi μ0 j).hasLaw
  have hfail_lem2 : ¬ ∀ᵐ ω ∂P,
      let U : ℕ → (ℕ → ℝ) → ℝ := fun j ω' ↦ cdf ceShiftedPareto (X j ω')
      let tThr : ℝ := (1 - thresholdOrderStat U 2 1 ω)⁻¹
      |hillEstimator X 2 1 ω - 1| ≤ 1 * |logSurvivalSpacingStat (cdf ceShiftedPareto) X 2 1 ω - 1| +
        2 * karamataSupA ceMultA (1 / 20000) tThr +
        karamataSupB (fun _ ↦ 0) tThr * logSurvivalSpacingStat (cdf ceShiftedPareto) X 2 1 ω := by
    intro hae
    let tSet : ℕ → Set ℝ := fun j ↦ if j = 0 then Ioo 0 (1 / 5) else Ioo (2 / 5) (1 / 2)
    let E₂ : Set (ℕ → ℝ) := Set.pi ({0, 1} : Finset ℕ) tSet
    have hE₂_pos : P E₂ ≠ 0 := by
      dsimp only [P, E₂]
      rw [Measure.infinitePi_pi μ0 fun i _ ↦ by dsimp [tSet]; split_ifs <;> exact measurableSet_Ioo,
        Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
      simp only [μ0, tSet, show ¬ ((1 : ℕ) = 0) by decide, ↓reduceIte, uniformMeasure_Ioo 0 (1 / 5)
        (by norm_num) (by norm_num), uniformMeasure_Ioo (2 / 5) (1 / 2) (by norm_num) (by norm_num)]
      exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    refine hE₂_pos (measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae))
    obtain ⟨h0_gt, h0_lt⟩ : (0 : ℝ) < ω 0 ∧ ω 0 < 1 / 5 := by
      simpa [E₂, tSet] using hω 0 (by decide)
    obtain ⟨h1_gt, h1_lt⟩ : (2 / 5 : ℝ) < ω 1 ∧ ω 1 < 1 / 2 := by
      simpa [E₂, tSet] using hω 1 (by decide)
    have hu0 : ω 0 ∈ Ioo (0 : ℝ) 1 := ⟨h0_gt, by linarith⟩
    have hu1 : ω 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hX0_gt : 201 / 20000 < X 0 ω := by
      have h1 : 1 < (1 - ω 0)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
      dsimp [X]; rw [ceQuantileMap_of_mem_Ioo hu0]; linarith
    have hX1_lt : X 1 ω < 202 / 20000 := by
      have h2 : (1 - ω 1)⁻¹ < 2 := by
        rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num, inv_lt_inv₀ (by linarith) (by norm_num)]; linarith
      dsimp [X]; rw [ceQuantileMap_of_mem_Ioo hu1]; linarith
    have hX_lt : X 0 ω < X 1 ω := by
      have hi : (1 - ω 0)⁻¹ < (1 - ω 1)⁻¹ := by
        rw [inv_lt_inv₀ (by linarith) (by linarith)]; linarith
      dsimp [X]; rw [ceQuantileMap_of_mem_Ioo hu0, ceQuantileMap_of_mem_Ioo hu1]; linarith
    have hthr_X : thresholdOrderStat X 2 1 ω = X 0 ω := by
      rw [thresholdOrderStat_eq_orderStatistic X (by decide : 1 < 2) ω,
        show (⟨2 - 1 - 1, by omega⟩ : Fin 2) = 0 from rfl, TauCeti.orderStatistic_zero]
      exact le_antisymm (Finset.inf'_le (fun j : Fin 2 ↦ X j ω) (Finset.mem_univ (0 : Fin 2)))
        (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> [exact le_rfl; exact hX_lt.le])
    have hupp_X : upperOrderStats X 2 1 ω 0 = X 1 ω := by
      rw [upperOrderStats_eq_orderStatistic X (by decide : 1 ≤ 2) ω 0,
        show (⟨2 - 1 + (0 : Fin 1).val, by omega⟩ : Fin 2) = Fin.last 1 from rfl,
        TauCeti.orderStatistic_last]
      exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
        fin_cases i <;> [exact hX_lt.le; exact le_rfl])
        (Finset.le_sup' (fun j : Fin 2 ↦ X j ω) (Finset.mem_univ (1 : Fin 2)))
    have hZ_val : logSurvivalSpacingStat (cdf ceShiftedPareto) X 2 1 ω =
        Real.log ((1 - ω 0) / (1 - ω 1)) := by
      rw [logSurvivalSpacingStat_apply, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, hthr_X,
        hupp_X, cdf_ceQuantileMap hu0, cdf_ceQuantileMap hu1,
        Real.log_div (by linarith) (by linarith)]
    have hZ_gt : 1 / 4 < logSurvivalSpacingStat (cdf ceShiftedPareto) X 2 1 ω := by
      have h14 : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
        have h := Real.add_one_le_exp (-Real.log (4 / 3))
        rw [Real.exp_neg, Real.exp_log (by norm_num)] at h; linarith
      have hrat : 4 / 3 < (1 - ω 0) / (1 - ω 1) := by
        rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
      rw [hZ_val]; linarith [Real.log_lt_log (by norm_num) hrat]
    have hZ_lt1 : logSurvivalSpacingStat (cdf ceShiftedPareto) X 2 1 ω < 1 := by
      have h2 : (1 - ω 0) / (1 - ω 1) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
      rw [hZ_val]; linarith [log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 - ω 0)
        (by linarith : 0 < 1 - ω 1))]
    have hhill_lt : hillEstimator X 2 1 ω < 1 / 201 := by
      rw [hillEstimator_apply, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, hthr_X, hupp_X,
        ← Real.log_div (by linarith) (by linarith)]
      have hrat : X 1 ω / X 0 ω < 202 / 201 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith [Real.log_lt_log (div_pos (by linarith) (by linarith)) hrat,
        log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 202 / 201)]
    simp only [mem_ofPred_eq, hb_sup_zero, zero_mul, add_zero, one_mul, not_le]
    rw [abs_of_neg (by linarith : logSurvivalSpacingStat (cdf ceShiftedPareto) X 2 1 ω - 1 < 0),
      abs_of_neg (by linarith : hillEstimator X 2 1 ω - 1 < 0)]
    linarith [ha_sup_le ((1 - thresholdOrderStat (fun j ω' ↦ cdf ceShiftedPareto (X j ω')) 2 1
      ω)⁻¹)]
  have hfail_thm2 : P.real {ω | |hillEstimator X 65 64 ω - 1| ≤
      1 * hillDevV 64 (1 / 4) + hillBiasB ceMultA (fun _ ↦ 0) (1 / 20000) 64 65 (1 / 4)} <
        1 - 1 / 4 := by
    let E₆₅ : Set (ℕ → ℝ) := Set.pi (Finset.range 65) fun _ ↦ Ioo (0 : ℝ) (99 / 100)
    have hE₆₅_prob : 35 / 100 ≤ P.real E₆₅ := by
      dsimp only [P, E₆₅, μ0]
      rw [measureReal_def, Measure.infinitePi_pi (fun _ ↦ uniformMeasure 0 1)
        (fun _ _ ↦ measurableSet_Ioo), Finset.prod_const, Finset.card_range, ENNReal.toReal_pow,
        uniformMeasure_Ioo 0 (99 / 100) (by norm_num) (by norm_num), sub_zero,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have hV_lt : hillDevV 64 (1 / 4) < 27 / 64 := by
      have hle := hillDevV_le_sqrt_add_log_four_div (k := 64) (δ := 1 / 4) (by decide)
        ⟨by norm_num, by norm_num⟩
      have hexp3 : (16 : ℝ) < Real.exp 3 := by
        have h1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : (729 / 100 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul, pow_succ]; nlinarith
      have hlog16 : Real.log (4 / (1 / 4 : ℝ)) < 3 := by
        rw [show (4 / (1 / 4 : ℝ)) = 16 by norm_num, ← Real.log_exp 3]
        exact Real.log_lt_log (by norm_num) hexp3
      have hsq : √(2 * Real.log (4 / (1 / 4 : ℝ)) / ((64 : ℕ) : ℝ)) < 3 / 8 :=
        (Real.sqrt_lt_sqrt (by positivity)
          (by push_cast; linarith : 2 * Real.log (4 / (1 / 4 : ℝ)) / ((64 : ℕ) : ℝ) < (3 / 8) ^ 2)
          ).trans_eq (Real.sqrt_sq (by norm_num))
      push_cast at hle; linarith
    have hB_le : hillBiasB ceMultA (fun _ ↦ 0) (1 / 20000) 64 65 (1 / 4) ≤ 1 / 50 := by
      rw [hillBiasB_def, hb_sup_zero, mul_zero, add_zero]
      linarith [ha_sup_le ((65 : ℝ) / (((64 : ℝ) + 1) * (1 + orderStatDevR 1 ((1 / 4) / 2))))]
    have hsub_compl : {ω | |hillEstimator X 65 64 ω - 1| ≤
        1 * hillDevV 64 (1 / 4) + hillBiasB ceMultA (fun _ ↦ 0) (1 / 20000) 64 65 (1 / 4)} ⊆
          E₆₅ᶜ := fun ω hω hmem ↦ by
      have hX_mem : ∀ j < 65, X j ω ∈ Ioo (201 / 20000 : ℝ) (300 / 20000) := fun j hj ↦ by
        obtain ⟨hj0, hj1⟩ : 0 < ω j ∧ ω j < 99 / 100 := hmem j (Finset.mem_range.mpr hj)
        have hgt1 : 1 < (1 - ω j)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
        have hlt100 : (1 - ω j)⁻¹ < 100 := by
          rw [show (100 : ℝ) = (1 / 100)⁻¹ by norm_num, inv_lt_inv₀ (by linarith) (by norm_num)]
          linarith
        dsimp [X]; rw [ceQuantileMap_of_mem_Ioo ⟨hj0, by linarith⟩]
        exact ⟨by linarith, by linarith⟩
      have hthr_mem := thresholdOrderStat_mem_of_forall_mem (k := 64) (by decide) hX_mem
      have hupp_mem := upperOrderStats_mem_of_forall_mem (k := 64) (by decide) hX_mem
      have hi_lt : ∀ i : Fin 64, Real.log (upperOrderStats X 65 64 ω i) -
          Real.log (thresholdOrderStat X 65 64 ω) < 99 / 201 := fun i ↦ by
        rw [← Real.log_div (by linarith [(hupp_mem i).1]) (by linarith [hthr_mem.1])]
        have hrat : upperOrderStats X 65 64 ω i / thresholdOrderStat X 65 64 ω < 300 / 201 := by
          rw [div_lt_div_iff₀ (by linarith [hthr_mem.1]) (by norm_num)]
          linarith [(hupp_mem i).2, hthr_mem.1]
        linarith [Real.log_lt_log (div_pos (by linarith [(hupp_mem i).1])
          (by linarith [hthr_mem.1])) hrat,
          log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 300 / 201)]
      have hhill_lt : hillEstimator X 65 64 ω < 99 / 201 := by
        rw [hillEstimator_eq_inv_mul_sum_sub X (by decide : 1 ≤ 64) ω]
        have hsum := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 64)))
          Finset.univ_nonempty fun i _ ↦ hi_lt i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        push_cast at hsum ⊢; linarith
      simp only [mem_ofPred_eq] at hω
      linarith [le_abs_self (1 - hillEstimator X 65 64 ω), abs_sub_comm (hillEstimator X 65 64 ω) 1]
    have hle_compl := measureReal_mono (μ := P) hsub_compl
    rw [probReal_compl_eq_one_sub (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦
      measurableSet_Ioo)] at hle_compl; linarith
  exact ⟨hcont, hsupp, hrv, by norm_num, ha_bdd, ha_lim, hQ_rep, hindepX, hlawX, hmeasX,
    hfail_lem2, hfail_thm2⟩

end Papers.arxiv_2505_22371
