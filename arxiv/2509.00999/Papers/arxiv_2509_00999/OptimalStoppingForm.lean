module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Paweł Stępniak,
   "Pricing American Options Time-Capped by a Drawdown Event", arXiv:2509.00999 (v1),
   https://arxiv.org/abs/2509.00999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00999.Defs

import Papers.arxiv_2509_00999.VerificationAndMain
import Papers.arxiv_2509_00999.ScaleHJB
import Papers.arxiv_2509_00999.FluctuationIdentities
import PaperLib.Probability.BrownianMotion.LevyCiesielski

/-!
# Optimal Stopping Region Form and Threshold Optimality (`arXiv:2509.00999v1`)

Formalizes Proposition 1 (Eq. (11)) and its supporting monotonicity
and increment estimates (Eqs. (14)–(16), Section 2.1 of `arXiv:2509.00999v1`) under standard Lean
axioms: `drawdownTime_anti_x`, `valueFunction_sub_le_exp_sub`, `mem_stoppingRegion_of_le`,
`thresholdStoppingTime_optimalBoundaryFn_eq_hittingAfter_stoppingRegion`,
`thresholdStoppingTime_optimalBoundaryFn_le_drawdownTime`,
`stoppedPutPayoff_thresholdStoppingTime_optimalBoundaryFn_eq_stoppedValueReal`,
`stoppedPutPayoff_thresholdStoppingTime_eq_optimalStoppingTime_ae`,
`proposition_1_optimal_stopping_form`, `proposition_1_optimal_stopping_form_uncapped`, and
`exists_wiener_space_proposition1_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Real Topology

private lemma hittingAfter_le_of_imp {Ω β₁ β₂ : Type*} {u₁ : ℝ≥0 → Ω → β₁} {u₂ : ℝ≥0 → Ω → β₂}
    {s₁ : Set β₁} {s₂ : Set β₂} {ω : Ω} (himp : ∀ j : ℝ≥0, u₂ j ω ∈ s₂ → u₁ j ω ∈ s₁) :
    hittingAfter u₁ s₁ 0 ω ≤ hittingAfter u₂ s₂ 0 ω := by
  rw [hittingAfter_def, hittingAfter_def]; dsimp only
  split_ifs with h1 h2 h2
  · rw [WithTop.coe_le_coe]
    exact le_csInf h2 fun j hj ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hj.1, himp j hj.2⟩
  · exact le_top
  · obtain ⟨j, hj0, hj⟩ := h2; exact absurd ⟨j, hj0, himp j hj⟩ h1
  · exact le_rfl

private lemma hittingAfter_congr {Ω β₁ β₂ : Type*} {u₁ : ℝ≥0 → Ω → β₁} {u₂ : ℝ≥0 → Ω → β₂}
    {s₁ : Set β₁} {s₂ : Set β₂} {ω : Ω} (hiff : ∀ j : ℝ≥0, u₁ j ω ∈ s₁ ↔ u₂ j ω ∈ s₂) :
    hittingAfter u₁ s₁ 0 ω = hittingAfter u₂ s₂ 0 ω :=
  le_antisymm (hittingAfter_le_of_imp fun j h ↦ (hiff j).mpr h)
    (hittingAfter_le_of_imp fun j h ↦ (hiff j).mp h)

private lemma processRunningMax_logPrice_eq_add {Ω : Type*} (x r σ : ℝ) {B : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hcont : Continuous (B · ω)) (t : ℝ≥0) :
    processRunningMax (logPrice x r σ B) t ω = x + processRunningMax (driftWiener r σ B) t ω := by
  have hlog_c := continuous_logPrice x r σ hcont
  have hW_c := continuous_driftWiener r σ hcont
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := exists_mem_Icc_eq_processRunningMax hlog_c t
  obtain ⟨u₂, hu₂, hu₂_eq⟩ := exists_mem_Icc_eq_processRunningMax hW_c t
  refine le_antisymm ?_ ?_
  · rw [← hu₁_eq, logPrice_eq_add_driftWiener]
    linarith [le_processRunningMax_of_mem_Icc hW_c hu₁]
  · rw [← hu₂_eq, ← logPrice_eq_add_driftWiener]
    exact le_processRunningMax_of_mem_Icc hlog_c hu₂

/-- Monotonicity of the drawdown stopping time in the initial log-price: starting from a lower
log-price under the same historical maximum triggers a drawdown of size `c` no later. -/
theorem drawdownTime_anti_x {Ω : Type*} (x₁ x₂ xbar r σ c : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (B · ω)) (hxy : x₁ ≤ x₂) (ω : Ω) :
    drawdownTime x₁ xbar r σ c B ω ≤ drawdownTime x₂ xbar r σ c B ω := by
  rw [drawdownTime_eq_hittingAfter_sub x₁ xbar r σ c hcont,
    drawdownTime_eq_hittingAfter_sub x₂ xbar r σ c hcont]
  refine hittingAfter_le_of_imp fun t ht ↦ Set.mem_Ici.mpr ((Set.mem_Ici.mp ht).trans ?_)
  rw [runningMaxLogPrice_apply, runningMaxLogPrice_apply,
    processRunningMax_logPrice_eq_add x₁ r σ (hcont ω) t,
    processRunningMax_logPrice_eq_add x₂ r σ (hcont ω) t,
    logPrice_eq_add_driftWiener, logPrice_eq_add_driftWiener]
  rcases le_total xbar (x₂ + processRunningMax (driftWiener r σ B) t ω) with h | h
  · rw [max_eq_right h]
    linarith [le_max_right xbar (x₁ + processRunningMax (driftWiener r σ B) t ω)]
  · rw [max_eq_left h]
    linarith [le_max_left xbar (x₁ + processRunningMax (driftWiener r σ B) t ω)]

private lemma integrable_and_integral_stopped_expPriceMartingale_le_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    (r σ : ℝ) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) :
    Integrable (stoppedValueReal (expPriceMartingale 0 r σ B) ρ) P ∧
      ∫ ω, stoppedValueReal (expPriceMartingale 0 r σ B) ρ ω ∂P ≤ 1 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let M : ℝ≥0 → Ω → ℝ := expPriceMartingale 0 r σ B
  have hM_cont : ∀ ω, Continuous (M · ω) := fun ω ↦ by
    dsimp only [M]; simp_rw [expPriceMartingale_apply]
    exact Real.continuous_exp.comp
      ((continuous_const.mul NNReal.continuous_coe).add (continuous_logPrice 0 r σ (hcont ω)))
  have hstop_nn : ∀ ω, 0 ≤ stoppedValueReal M ρ ω := fun ω ↦ by
    rw [stoppedValueReal_def]
    cases ρ ω with
    | top => exact le_rfl
    | coe u => dsimp only [M]; rw [expPriceMartingale_apply]; exact (Real.exp_pos _).le
  have hM0 : ∫ ω, M 0 ω ∂P = 1 := by
    rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (hB.eval_zero_ae_eq_zero.mono fun ω hB0 ↦ by
      simp [M, expPriceMartingale_apply, logPrice_apply, hB0]),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  let ρn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (ρ ω) ((n : ℝ≥0) : WithTop ℝ≥0)
  let ℱc : Filtration ℝ≥0 mΩ := ⟨fun _ ↦ mΩ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hM_prog : IsStronglyProgressive ℱc M := StronglyAdapted.isStronglyProgressive_of_continuous
    (fun t ↦ by
      dsimp only [M]
      rw [show expPriceMartingale 0 r σ B t =
          fun ω ↦ Real.exp (-r * (t : ℝ) + logPrice 0 r σ B t ω) from
        funext (expPriceMartingale_apply 0 r σ B t)]
      exact (Real.continuous_exp.measurable.comp (measurable_const.add
        ((adapted_logPrice 0 r σ hB.adapted t).mono (ℱ.le t) le_rfl))).stronglyMeasurable)
    hM_cont
  have hρ_st : IsStoppingTime ℱc ρ := fun t ↦ ℱ.le t _ (hρ t)
  have hmeas_n : ∀ n, Measurable (stoppedValue M (ρn n)) := fun n ↦
    let hst := hρ_st.min (isStoppingTime_const ℱc n)
    (measurable_stoppedValue hM_prog hst).mono hst.measurableSpace_le le_rfl
  have hmeas_real : Measurable (stoppedValueReal M ρ) := by
    have hms := (measurable_stoppedValue hM_prog hρ_st).mono hρ_st.measurableSpace_le le_rfl
    have heq : stoppedValueReal M ρ = {ω | ρ ω < ⊤}.indicator (stoppedValue M ρ) := by
      ext ω; by_cases hω : ω ∈ {ω' | ρ ω' < ⊤}
      · rw [indicator_of_mem hω, stoppedValueReal_eq_stoppedValue_of_ne_top M ρ hω.ne]
      · rw [indicator_of_notMem hω, stoppedValueReal_top M ρ (le_antisymm le_top (not_lt.mp hω))]
    exact heq ▸ hms.indicator (measurableSet_lt hρ.measurable' measurable_const)
  have hlint_n : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (stoppedValue M (ρn n) ω) ∂P = 1 := fun n ↦ by
    obtain ⟨Z, hZ_int, hZ_dom⟩ := exists_integrable_bound_exponentialMartingale hB hcont σ n
    have hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ (n : ℝ≥0) → |M t ω| ≤ Z ω :=
      hZ_dom.mono fun ω hω t ht ↦ by
        dsimp only [M]; rw [expPriceMartingale_eq_mul_exponentialMartingale, Real.exp_zero, one_mul]
        exact hω t ht
    obtain ⟨hint_n, hexp_n⟩ := integral_stoppedValue_min_eq_of_dominated
      (martingale_expPriceMartingale hB 0 r σ) hM_cont hρ (n : ℝ≥0) hZ_int hdom
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall (fun ω ↦ by
      dsimp only [stoppedValue, Pi.zero_apply]; rw [expPriceMartingale_apply]
      exact (Real.exp_pos _).le)),
      hexp_n, hM0, ENNReal.ofReal_one]
  have hpt_liminf : ∀ ω, ENNReal.ofReal (stoppedValueReal M ρ ω) ≤
      liminf (fun n : ℕ ↦ ENNReal.ofReal (stoppedValue M (ρn n) ω)) atTop := fun ω ↦ by
    cases hval : ρ ω with
    | top => rw [stoppedValueReal_top M ρ hval, ENNReal.ofReal_zero]; exact zero_le
    | coe u =>
      have hev : ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (stoppedValue M (ρn n) ω) = ENNReal.ofReal (stoppedValueReal M ρ ω) := by
        obtain ⟨N, hN⟩ := exists_nat_ge (u : ℝ)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hmin : ρn n ω = (u : WithTop ℝ≥0) := by
          dsimp only [ρn]
          rw [hval, min_eq_left (WithTop.coe_le_coe.mpr
            (NNReal.coe_le_coe.mp (hN.trans (by exact_mod_cast hn))))]
        rw [← stoppedValueReal_eq_stoppedValue_of_ne_top M (ρn n) (hmin ▸ WithTop.coe_ne_top),
          stoppedValueReal_coe M (ρn n) hmin, stoppedValueReal_coe M ρ hval]
      rw [liminf_congr hev, liminf_const]
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (stoppedValueReal M ρ ω) ∂P ≤ 1 :=
    (lintegral_mono hpt_liminf).trans <|
      (lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp (hmeas_n n)).trans_eq <| by
        simp only [Function.comp_apply, hlint_n, liminf_const]
  refine ⟨⟨hmeas_real.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hstop_nn)]
    exact hlint_le.trans_lt ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hstop_nn)
      hmeas_real.aestronglyMeasurable]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hlint_le

/-- Value-function increment bound in the initial log-price: for $y \le x$,
$V(y, \overline{x}) - V(x, \overline{x}) \le e^x - e^y$. -/
theorem valueFunction_sub_le_exp_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c y x xbar : ℝ} (hr : 0 < r) (hK : 0 < K) (hyx : y ≤ x) :
    valueFunction ℱ B P r σ K c y xbar - valueFunction ℱ B P r σ K c x xbar ≤
      Real.exp x - Real.exp y := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  suffices valueFunction ℱ B P r σ K c y xbar ≤
      valueFunction ℱ B P r σ K c x xbar + (Real.exp x - Real.exp y) by linarith
  refine valueFunction_le_of_forall ℱ B P hr hK σ c y xbar _ fun τ hτ ↦ ?_
  let ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (drawdownTime y xbar r σ c B ω)
  have hρ : IsStoppingTime ℱ ρ :=
    hτ.min (isStoppingTime_drawdownTime y xbar r σ c hB.adapted hcont)
  have hρ_min : ∀ ω, min (ρ ω) (drawdownTime x xbar r σ c B ω) = ρ ω := fun ω ↦ by
    dsimp only [ρ]; rw [min_assoc, min_eq_left (drawdownTime_anti_x y x xbar r σ c hcont hyx ω)]
  have hpt : ∀ ω, stoppedPutPayoff y xbar r σ K c B τ ω ≤
      stoppedPutPayoff x xbar r σ K c B ρ ω +
        (Real.exp x - Real.exp y) * stoppedValueReal (expPriceMartingale 0 r σ B) ρ ω := fun ω ↦ by
    rw [stoppedPutPayoff_def, stoppedPutPayoff_def]
    cases hval : ρ ω with
    | top =>
      rw [stoppedValueReal_top _ ρ hval, stoppedValueReal_top _ ρ hval,
        stoppedValueReal_top _ (fun ω' ↦ min (ρ ω') (drawdownTime x xbar r σ c B ω'))
          ((hρ_min ω).trans hval), mul_zero, add_zero]
    | coe u =>
      rw [stoppedValueReal_coe _ ρ hval, stoppedValueReal_coe _ ρ hval,
        stoppedValueReal_coe _ (fun ω' ↦ min (ρ ω') (drawdownTime x xbar r σ c B ω'))
          ((hρ_min ω).trans hval)]
      rw [discountedPutPayoff_apply, discountedPutPayoff_apply, assetPrice_apply, assetPrice_apply,
        expPriceMartingale_apply]
      rw [logPrice_eq_add_driftWiener y, logPrice_eq_add_driftWiener x,
        logPrice_eq_add_driftWiener 0, zero_add]
      set W := driftWiener r σ B u ω
      have hdiff : Real.exp (y + W) ≤ Real.exp (x + W) := Real.exp_le_exp.mpr (by linarith)
      have hmax : max (K - Real.exp (y + W)) 0 ≤
          max (K - Real.exp (x + W)) 0 + (Real.exp (x + W) - Real.exp (y + W)) :=
        max_le (by linarith [le_max_left (K - Real.exp (x + W)) 0])
          (by linarith [le_max_right (K - Real.exp (x + W)) 0])
      have hexp_id : Real.exp (-r * (u : ℝ)) * (Real.exp (x + W) - Real.exp (y + W)) =
          (Real.exp x - Real.exp y) * Real.exp (-r * (u : ℝ) + W) := by
        rw [Real.exp_add x, Real.exp_add y, Real.exp_add (-r * (u : ℝ))]; ring
      nlinarith [mul_le_mul_of_nonneg_left hmax (Real.exp_pos (-r * (u : ℝ))).le]
  have hBm : ∀ t, Measurable (B t) := fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl
  have hint_y := integrable_stoppedPutPayoff (P := P) y xbar hr hK σ c hBm hcont hτ.measurable'
  have hint_x := integrable_stoppedPutPayoff (P := P) x xbar hr hK σ c hBm hcont hρ.measurable'
  obtain ⟨hint_M, hM_le⟩ :=
    integrable_and_integral_stopped_expPriceMartingale_le_one hB hcont r σ hρ
  have h1 := integral_mono hint_y (hint_x.add (hint_M.const_mul _)) hpt
  dsimp only [Pi.add_apply] at h1
  rw [integral_add hint_x (hint_M.const_mul _), integral_const_mul] at h1
  have h2 := valueFunction_ge_expectation ℱ B P hr hK σ c x xbar hρ
  have hexp_nn : 0 ≤ Real.exp x - Real.exp y := sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)
  nlinarith

/-- Downward closure of the immediate stopping region in the log-price coordinate below $\log K$:
if $(x, \overline{x}) \in D$ with $y \le x \le \log K$, then $(y, \overline{x}) \in D$. -/
theorem mem_stoppingRegion_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c y x xbar : ℝ} (hr : 0 < r) (hK : 0 < K) (hyx : y ≤ x) (hxK : x ≤ Real.log K)
    (hx_mem : (x, xbar) ∈ stoppingRegion ℱ B P r σ K c) :
    (y, xbar) ∈ stoppingRegion ℱ B P r σ K c := by
  simp only [mem_stoppingRegion] at hx_mem ⊢
  have hexp_x : Real.exp x ≤ K := Real.exp_log hK ▸ Real.exp_le_exp.mpr hxK
  have hexp_y : Real.exp y ≤ K := Real.exp_log hK ▸ Real.exp_le_exp.mpr (hyx.trans hxK)
  have hsub := valueFunction_sub_le_exp_sub hB hcont hr hK (σ := σ) (c := c) (xbar := xbar) hyx
  have hge := valueFunction_ge_payoff ℱ hB hr hK σ c y xbar
  rw [max_eq_left (sub_nonneg.mpr hexp_x)] at hx_mem
  rw [max_eq_left (sub_nonneg.mpr hexp_y)] at hge ⊢; linarith

/-- The threshold stopping time associated with `optimalBoundaryFn` coincides pointwise with the
first hitting time of the immediate stopping region by $(X_t, \overline{X}_t)$. -/
theorem thresholdStoppingTime_optimalBoundaryFn_eq_hittingAfter_stoppingRegion
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    thresholdStoppingTime x xbar r σ (optimalBoundaryFn r σ K c) B =
      hittingAfter (fun t ω ↦ (logPrice x r σ B t ω, runningMaxLogPrice x xbar r σ B t ω))
        (stoppingRegion ℱ B P r σ K c) 0 := by
  ext ω; rw [thresholdStoppingTime_def]; refine hittingAfter_congr fun t ↦ ?_
  have hmemD : (logPrice x r σ B t ω, runningMaxLogPrice x xbar r σ B t ω) ∈
      continuationDomain := by
    rw [mem_continuationDomain, runningMaxLogPrice_apply]
    exact le_max_of_le_right (le_processRunningMax_of_mem_Icc
      (continuous_logPrice x r σ (hcont ω)) ⟨(zero_le : (0 : ℝ≥0) ≤ t), le_rfl⟩)
  have hiff := Set.ext_iff.mp (stoppingRegion_inter_continuationDomain hB hcont hr hσ hK hc)
    (logPrice x r σ B t ω, runningMaxLogPrice x xbar r σ B t ω)
  simp only [mem_inter_iff, mem_ofPred_eq, hmemD, and_true, true_and] at hiff
  simp only [mem_Iic, sub_nonpos, hiff]

private lemma le_optimalBoundaryFn_iff {r σ K c y m : ℝ} (hym : y ≤ m) :
    y ≤ optimalBoundaryFn r σ K c m ↔
      y ≤ optimalBarrier r σ K c ∨ c ≤ m - y ∨ Real.log K + c ≤ m := by
  rw [optimalBoundaryFn_def]; split_ifs with hm
  · rw [le_max_iff]
    exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ Or.inr (Or.inl (by linarith)),
      fun h ↦ h.elim Or.inl fun h' ↦ h'.elim (fun h'' ↦ Or.inr (by linarith)) fun _ ↦ by linarith⟩
  · push Not at hm; exact ⟨fun _ ↦ Or.inr (Or.inr hm), fun _ ↦ hym⟩

/-- For continuous paths, the state-dependent threshold stopping time for `optimalBoundaryFn`
triggers no later than the drawdown time $\tau_D$. -/
theorem thresholdStoppingTime_optimalBoundaryFn_le_drawdownTime {Ω : Type*}
    (r σ K c x xbar : ℝ) {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (B · ω)) (ω : Ω) :
    thresholdStoppingTime x xbar r σ (optimalBoundaryFn r σ K c) B ω ≤
      drawdownTime x xbar r σ c B ω := by
  rw [thresholdStoppingTime_def, drawdownTime_eq_hittingAfter_sub x xbar r σ c hcont]
  refine hittingAfter_le_of_imp fun t ht ↦ ?_
  simp only [mem_Ici, mem_Iic, sub_nonpos] at ht ⊢
  have hle_M : logPrice x r σ B t ω ≤ runningMaxLogPrice x xbar r σ B t ω := by
    rw [runningMaxLogPrice_apply]
    exact le_max_of_le_right (le_processRunningMax_of_mem_Icc
      (continuous_logPrice x r σ (hcont ω)) ⟨(zero_le : (0 : ℝ≥0) ≤ t), le_rfl⟩)
  exact (le_optimalBoundaryFn_iff hle_M).mpr (Or.inr (Or.inl ht))

/-- Because the state-dependent threshold stopping time for `optimalBoundaryFn` never exceeds
the drawdown time $\tau_D$, the drawdown-capped stopped put payoff agrees pointwise with the
uncapped `stoppedValueReal` of `discountedPutPayoff`. -/
theorem stoppedPutPayoff_thresholdStoppingTime_optimalBoundaryFn_eq_stoppedValueReal
    {Ω : Type*} (r σ K c x xbar : ℝ) {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (B · ω)) :
    stoppedPutPayoff x xbar r σ K c B
        (thresholdStoppingTime x xbar r σ (optimalBoundaryFn r σ K c) B) =
      stoppedValueReal (discountedPutPayoff x r σ K B)
        (thresholdStoppingTime x xbar r σ (optimalBoundaryFn r σ K c) B) := by
  ext ω
  rw [stoppedPutPayoff_def, stoppedValueReal_def, stoppedValueReal_def,
    min_eq_left (thresholdStoppingTime_optimalBoundaryFn_le_drawdownTime r σ K c x xbar hcont ω)]

private lemma min_thresholdStoppingTime_drawdownTime_eq {Ω : Type*} (r σ K c x xbar : ℝ)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (B · ω)) (hxk : xbar < Real.log K + c) :
    min (thresholdStoppingTime x xbar r σ (optimalBoundaryFn r σ K c) B ω)
        (drawdownTime x xbar r σ c B ω) =
      min (min (optimalStoppingTime x r σ (optimalBarrier r σ K c) B ω)
          (drawdownTime x xbar r σ c B ω))
        (upperHitTime (driftWiener r σ B) x (Real.log K + c) ω) := by
  let τ_th := thresholdStoppingTime x xbar r σ (optimalBoundaryFn r σ K c) B ω
  let τStar := optimalStoppingTime x r σ (optimalBarrier r σ K c) B ω
  let τD := drawdownTime x xbar r σ c B ω
  let τU := upperHitTime (driftWiener r σ B) x (Real.log K + c) ω
  have hle_M : ∀ t : ℝ≥0, logPrice x r σ B t ω ≤ runningMaxLogPrice x xbar r σ B t ω :=
      fun t ↦ by
    rw [runningMaxLogPrice_apply]
    exact le_max_of_le_right (le_processRunningMax_of_mem_Icc
      (continuous_logPrice x r σ hcont) ⟨zero_le, le_rfl⟩)
  have hth_star : τ_th ≤ τStar := by
    dsimp only [τ_th, τStar]; rw [thresholdStoppingTime_def, optimalStoppingTime_def]
    refine hittingAfter_le_of_imp fun t ht ↦ ?_
    simp only [mem_Iic, sub_nonpos] at ht ⊢
    exact (le_optimalBoundaryFn_iff (hle_M t)).mpr (Or.inl ht)
  have hth_U : τ_th ≤ τU := by
    dsimp only [τ_th, τU]; rw [thresholdStoppingTime_def, upperHitTime_def]
    refine hittingAfter_le_of_imp fun t ht ↦ ?_
    simp only [mem_Ici, mem_Iic, sub_nonpos] at ht ⊢
    have hXt : Real.log K + c ≤ logPrice x r σ B t ω := by
      rw [logPrice_eq_add_driftWiener]; linarith
    exact (le_optimalBoundaryFn_iff (hle_M t)).mpr (Or.inr (Or.inr (hXt.trans (hle_M t))))
  have hmin_le : min (min τStar τD) τU ≤ τ_th := by
    dsimp only [τ_th]; rw [thresholdStoppingTime_def, hittingAfter_def]; dsimp only
    split_ifs with hex
    · have hle_t : ∀ t : ℝ≥0, logPrice x r σ B t ω -
          optimalBoundaryFn r σ K c (runningMaxLogPrice x xbar r σ B t ω) ∈ Iic 0 →
          min (min τStar τD) τU ≤ (t : WithTop ℝ≥0) := fun t ht ↦ by
        simp only [mem_Iic, sub_nonpos] at ht
        rcases (le_optimalBoundaryFn_iff (hle_M t)).mp ht with h1 | h2 | h3
        · dsimp only [τStar]; rw [optimalStoppingTime_def]
          exact min_le_of_left_le (min_le_of_left_le (hittingAfter_le_of_mem zero_le h1))
        · dsimp only [τD]; rw [drawdownTime_def]
          refine min_le_of_left_le (min_le_of_right_le (hittingAfter_le_of_mem zero_le ?_))
          simp only [mem_Ici, runningMaxAssetPrice_eq_exp_runningMaxLogPrice x xbar r σ hcont t,
            assetPrice_apply, ← Real.exp_sub, Real.exp_le_exp]; exact h2
        · dsimp only [τU]; rw [upperHitTime_def]
          refine min_le_of_right_le ?_
          rw [runningMaxLogPrice_apply, le_max_iff] at h3
          obtain ⟨s, hs, hs_eq⟩ := exists_mem_Icc_eq_processRunningMax
            (continuous_logPrice x r σ hcont) t
          have hs_ge := hs_eq.symm ▸ h3.resolve_left hxk.not_ge
          refine (hittingAfter_le_of_mem zero_le ?_).trans (WithTop.coe_le_coe.mpr hs.2)
          simp only [mem_Ici]; rw [logPrice_eq_add_driftWiener] at hs_ge; linarith
      cases hmin : min (min τStar τD) τU with
      | top => obtain ⟨t, _, ht⟩ := hex; exact absurd (hmin ▸ hle_t t ht) (WithTop.not_top_le_coe t)
      | coe v => rw [WithTop.coe_le_coe]; exact le_csInf hex fun t ht ↦
          WithTop.coe_le_coe.mp (hmin ▸ hle_t t ht.2)
    · exact le_top
  exact le_antisymm
    (le_min (le_min ((min_le_left _ _).trans hth_star) (min_le_right _ _))
      ((min_le_left _ _).trans hth_U))
    (le_min hmin_le ((min_le_left _ _).trans (min_le_right _ _)))

private lemma stoppedPutPayoff_eq_zero_of_ge_log {Ω : Type*} (r σ K c x xbar : ℝ)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} {τ : Ω → WithTop ℝ≥0}
    (hcont : Continuous (B · ω)) (hB0 : B 0 ω = 0) (hK : 0 < K) (hxx : x ≤ xbar)
    (hxc : xbar - c ≤ x) (hM : ∀ u : ℝ≥0, min (τ ω) (drawdownTime x xbar r σ c B ω) = u →
      Real.log K + c ≤ runningMaxLogPrice x xbar r σ B u ω) :
    stoppedPutPayoff x xbar r σ K c B τ ω = 0 := by
  rw [stoppedPutPayoff_def]
  cases hσ₁ : min (τ ω) (drawdownTime x xbar r σ c B ω) with
  | top => exact stoppedValueReal_top _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) hσ₁
  | coe u =>
    rw [stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) hσ₁]
    rw [discountedPutPayoff_apply, assetPrice_apply]
    have h1 := le_logPrice_of_le_drawdownTime x xbar r σ c hcont hB0 hxx hxc
      (hσ₁ ▸ min_le_right _ _)
    have hKu : K ≤ Real.exp (logPrice x r σ B u ω) := by
      rw [← Real.exp_log hK, Real.exp_le_exp]; linarith [hM u hσ₁]
    rw [max_eq_right (sub_nonpos.mpr hKu), mul_zero]

/-- Almost-sure payoff equivalence between the state-dependent threshold stopping time for
`optimalBoundaryFn` and the downward barrier stopping time for `optimalBarrier`. -/
theorem stoppedPutPayoff_thresholdStoppingTime_eq_optimalStoppingTime_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hK : 0 < K) (hxx : x ≤ xbar) :
    stoppedPutPayoff x xbar r σ K c B
        (thresholdStoppingTime x xbar r σ (optimalBoundaryFn r σ K c) B) =ᵐ[P]
      stoppedPutPayoff x xbar r σ K c B
        (optimalStoppingTime x r σ (optimalBarrier r σ K c) B) := by
  let τ_th := thresholdStoppingTime x xbar r σ (optimalBoundaryFn r σ K c) B
  let τStar := optimalStoppingTime x r σ (optimalBarrier r σ K c) B
  let τD := drawdownTime x xbar r σ c B
  let τU := upperHitTime (driftWiener r σ B) x (Real.log K + c)
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
  have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
  have hpay0 : ∀ τ : Ω → WithTop ℝ≥0, min (τ ω) (τD ω) = 0 →
      stoppedPutPayoff x xbar r σ K c B τ ω = max (K - Real.exp x) 0 := fun τ h0 ↦ by
    rw [stoppedPutPayoff_def, stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (τD ω')) h0]
    simp [discountedPutPayoff_apply, assetPrice_apply, logPrice_apply, hB0]
  by_cases hstop : x ≤ optimalBoundaryFn r σ K c xbar
  · have hth0 : τ_th ω = 0 := by
      dsimp only [τ_th]; rw [thresholdStoppingTime_def]
      exact le_antisymm (hittingAfter_le_of_mem le_rfl (by
        simp only [mem_Iic, sub_nonpos, logPrice_apply, runningMaxLogPrice_apply, hB0,
          NNReal.coe_zero, mul_zero, add_zero, processRunningMax_zero, max_eq_left hxx]
        exact hstop)) bot_le
    rw [hpay0 τ_th (by rw [hth0]; exact min_eq_left bot_le)]
    by_cases h0 : x ≤ optimalBarrier r σ K c ∨ x ≤ xbar - c
    · refine (hpay0 τStar (h0.elim (fun hxa ↦ ?_) (fun hxc ↦ ?_))).symm
      · rw [show τStar ω = 0 by
          dsimp only [τStar]; rw [optimalStoppingTime_eq_lowerHitTime]
          exact lowerHitTime_of_le hW0 hxa]; exact min_eq_left bot_le
      · rw [show τD ω = 0 from drawdownTime_of_le x xbar r σ c hB0 hxx hxc]
        exact min_eq_right bot_le
    · push Not at h0
      have hxbar_ge : Real.log K + c ≤ xbar := by
        rw [optimalBoundaryFn_def] at hstop; split_ifs at hstop with hlt
        · rcases le_max_iff.mp hstop with h1 | h2 <;> linarith
        · linarith
      have hKx : K ≤ Real.exp x := by rw [← Real.exp_log hK, Real.exp_le_exp]; linarith
      rw [max_eq_right (sub_nonpos.mpr hKx)]
      exact (stoppedPutPayoff_eq_zero_of_ge_log r σ K c x xbar (hcont ω) hB0 hK hxx h0.2.le
        fun u _ ↦ by rw [runningMaxLogPrice_apply]; exact hxbar_ge.trans (le_max_left _ _)).symm
  · push Not at hstop
    have hxk_xc : xbar < Real.log K + c ∧ xbar - c < x := by
      rw [optimalBoundaryFn_def] at hstop; split_ifs at hstop with hxk
      · exact ⟨hxk, (max_lt_iff.mp hstop).2⟩
      · linarith
    have hmin_eq := min_thresholdStoppingTime_drawdownTime_eq r σ K c x xbar (hcont ω) hxk_xc.1
    rcases le_or_gt (min (τStar ω) (τD ω)) (τU ω) with hle | hgt
    · rw [stoppedPutPayoff_def, stoppedPutPayoff_def, stoppedValueReal_def, stoppedValueReal_def,
        hmin_eq.trans (min_eq_left hle)]
    · have heq : min (τ_th ω) (τD ω) = τU ω := hmin_eq.trans (min_eq_right hgt.le)
      have hU_fin : τU ω < ⊤ := hgt.trans_le le_top
      cases hU : τU ω with
      | top => exact absurd (hU ▸ hU_fin) (lt_irrefl _)
      | coe u =>
        have hspec := (upperHitTime_spec_of_lt_top (continuous_driftWiener r σ (hcont ω))
          hW0 (hxx.trans hxk_xc.1.le) hU_fin).1
        rw [show (τU ω).untopD 0 = u by rw [hU]; rfl] at hspec
        have hXu : logPrice x r σ B u ω = Real.log K + c := by
          rw [logPrice_eq_add_driftWiener, hspec]
        have hM_ge : ∀ s : ℝ≥0, u ≤ s →
            Real.log K + c ≤ runningMaxLogPrice x xbar r σ B s ω := fun s hus ↦ by
          rw [runningMaxLogPrice_apply]
          exact le_max_of_le_right (hXu ▸ le_processRunningMax_of_mem_Icc
            (continuous_logPrice x r σ (hcont ω)) ⟨zero_le, hus⟩)
        rw [stoppedPutPayoff_eq_zero_of_ge_log r σ K c x xbar (hcont ω) hB0 hK hxx hxk_xc.2.le
            (fun s hs ↦ hM_ge s (WithTop.coe_le_coe.mp ((heq.trans hU).symm.trans hs).le)),
          stoppedPutPayoff_eq_zero_of_ge_log r σ K c x xbar (hcont ω) hB0 hK hxx hxk_xc.2.le
            (fun s hs ↦ hM_ge s (WithTop.coe_le_coe.mp ((hU ▸ hgt.trans_eq hs).le)))]

/-- Optimal stopping rule in state-dependent threshold form: there exists a boundary function
$a_0 : \mathbb{R} \to \mathbb{R}$ such that the threshold stopping time
$\inf\{t \ge 0 : X_t \le a_0(\overline{X}_t)\}$ is an $\mathcal{F}$-stopping time attaining the
value function $V(x, \overline{x})$ on $\mathcal{D}$ and characterizing the stopping region
$D \cap \mathcal{D} = \{(x, \overline{x}) \in \mathcal{D} : x \le a_0(\overline{x})\}$. -/
theorem proposition_1_optimal_stopping_form {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    ∃ a₀ : ℝ → ℝ,
      (∀ x xbar : ℝ, IsStoppingTime ℱ (thresholdStoppingTime x xbar r σ a₀ B)) ∧
      (∀ x xbar : ℝ, x ≤ xbar →
        valueFunction ℱ B P r σ K c x xbar =
          ∫ ω, stoppedPutPayoff x xbar r σ K c B
            (thresholdStoppingTime x xbar r σ a₀ B) ω ∂P) ∧
      (stoppingRegion ℱ B P r σ K c ∩ continuationDomain =
        {p ∈ continuationDomain | p.1 ≤ a₀ p.2}) :=
  ⟨optimalBoundaryFn r σ K c,
    fun x xbar ↦ isStoppingTime_optimalBoundaryFn x xbar r σ K c hc
      (optimalBarrier_lt_log hr hσ hK hc) hB.adapted hcont,
    fun x xbar hxx ↦ by
      rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).2,
        integral_congr_ae (stoppedPutPayoff_thresholdStoppingTime_eq_optimalStoppingTime_ae
          hB hcont hK hxx)],
    stoppingRegion_inter_continuationDomain hB hcont hr hσ hK hc⟩

/-- Uncapped threshold-stopping variant of `proposition_1_optimal_stopping_form`: because the
threshold stopping time $\inf\{t \ge 0 : X_t \le a_0(\overline{X}_t)\}$ never exceeds
$\tau_D$, the value function equals the uncapped stopped expectation
$\mathbb{E}_{x,\overline{x}}[e^{-r\tau_{a_0}}(K - S_{\tau_{a_0}})^+]$. -/
theorem proposition_1_optimal_stopping_form_uncapped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    ∃ a₀ : ℝ → ℝ,
      (∀ x xbar : ℝ, IsStoppingTime ℱ (thresholdStoppingTime x xbar r σ a₀ B)) ∧
      (∀ x xbar : ℝ, x ≤ xbar →
        valueFunction ℱ B P r σ K c x xbar =
          ∫ ω, stoppedValueReal (discountedPutPayoff x r σ K B)
            (thresholdStoppingTime x xbar r σ a₀ B) ω ∂P) ∧
      (stoppingRegion ℱ B P r σ K c ∩ continuationDomain =
        {p ∈ continuationDomain | p.1 ≤ a₀ p.2}) :=
  ⟨optimalBoundaryFn r σ K c,
    fun x xbar ↦ isStoppingTime_optimalBoundaryFn x xbar r σ K c hc
      (optimalBarrier_lt_log hr hσ hK hc) hB.adapted hcont,
    fun x xbar hxx ↦ by
      rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).2,
        ← integral_congr_ae
          (stoppedPutPayoff_thresholdStoppingTime_eq_optimalStoppingTime_ae hB hcont hK hxx)]
      exact congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂P)
        (stoppedPutPayoff_thresholdStoppingTime_optimalBoundaryFn_eq_stoppedValueReal
          r σ K c x xbar hcont),
    stoppingRegion_inter_continuationDomain hB hcont hr hσ hK hc⟩

/-- Non-vacuous canonical Wiener-space instantiation of `proposition_1_optimal_stopping_form`,
`proposition_1_optimal_stopping_form_uncapped`, and `valueFunction_sub_le_exp_sub`. -/
theorem exists_wiener_space_proposition1_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω),
      IsFilteredPreBrownianReal ℱ B P ∧
      (∀ ω, Continuous (B · ω)) ∧
      (∀ {r σ K c : ℝ}, 0 < r → 0 < σ → 0 < K → 0 < c →
        ∃ a₀ : ℝ → ℝ,
          (∀ x xbar : ℝ, IsStoppingTime ℱ (thresholdStoppingTime x xbar r σ a₀ B)) ∧
          (∀ x xbar : ℝ, x ≤ xbar →
            valueFunction ℱ B P r σ K c x xbar =
              ∫ ω, stoppedPutPayoff x xbar r σ K c B
                (thresholdStoppingTime x xbar r σ a₀ B) ω ∂P) ∧
          (stoppingRegion ℱ B P r σ K c ∩ continuationDomain =
            {p ∈ continuationDomain | p.1 ≤ a₀ p.2})) ∧
      (∀ {r σ K c : ℝ}, 0 < r → 0 < σ → 0 < K → 0 < c →
        ∃ a₀ : ℝ → ℝ,
          (∀ x xbar : ℝ, IsStoppingTime ℱ (thresholdStoppingTime x xbar r σ a₀ B)) ∧
          (∀ x xbar : ℝ, x ≤ xbar →
            valueFunction ℱ B P r σ K c x xbar =
              ∫ ω, stoppedValueReal (discountedPutPayoff x r σ K B)
                (thresholdStoppingTime x xbar r σ a₀ B) ω ∂P) ∧
          (stoppingRegion ℱ B P r σ K c ∩ continuationDomain =
            {p ∈ continuationDomain | p.1 ≤ a₀ p.2})) ∧
      (∀ {r σ K c y x xbar : ℝ}, 0 < r → 0 < K → y ≤ x →
        valueFunction ℱ B P r σ K c y xbar - valueFunction ℱ B P r σ K c x xbar ≤
          Real.exp x - Real.exp y) := by
  let hB_meas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let hB :=
    isPreBrownianReal_gluedWienerProcess_levyCiesielski.isFilteredPreBrownianReal_natural
      hB_meas
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance,
    Filtration.natural gluedWienerProcess hB_meas,
    gluedWienerProcess, levyCiesielskiStdMeasure, hB, continuous_gluedWienerProcess,
    fun hr hσ hK hc ↦
      proposition_1_optimal_stopping_form hB continuous_gluedWienerProcess hr hσ hK hc,
    fun hr hσ hK hc ↦
      proposition_1_optimal_stopping_form_uncapped hB continuous_gluedWienerProcess hr hσ hK hc,
    fun hr hK hyx ↦
      valueFunction_sub_le_exp_sub hB continuous_gluedWienerProcess hr hK hyx⟩

end Papers.arxiv_2509_00999
