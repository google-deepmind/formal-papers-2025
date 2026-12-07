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

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2505_22371.SecondOrder
public import Papers.arxiv_2505_22371.ShiftedPareto

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Sharpness Counterexamples and Joint Non-Vacuity under Von Mises Conditions

Establishes sharpness counterexamples for the un-repaired second-order displays in
`arXiv:2505.22371v2` and verifies joint intended-domain satisfiability of all second-order
oracle and adaptive hypotheses on `shiftedParetoMeasure` under standard Lean axioms:

1. `counterexample_vonMises_oracle_unrepaired_sqrt_log`: for every `c₁ ∈ (0, 1]`, `c₂ ∈ (0, 2]`,
   on `shiftedParetoMeasure 1 1` there exist `δ ∈ (0, 1)` and `n ≥ 3` satisfying all hypotheses
   of `\label{theo:errorOracle_vonMises}` where both un-repaired `V(k*, δ)` bounds and the
   un-repaired `1 - δ` oracle bound fail, confirming `√(log (4 / δ) * (1 + log (4 / δ)))`.
2. `counterexample_vonMises_eav_missing_variance_lt_sixth`: on `shiftedParetoMeasure 10 1`,
   explicit `(δ, n, k₀, grid)` satisfy all stated hypotheses of
   `\label{cor:bound_error_kav_secondOrder}` yet `1 / 5 ≤ V(k*, δ_G)`, making the un-guarded
   right-hand side strictly negative and the event probability equal to `0 < 1 - δ`.
3. `eventually_joint_secondOrder_shiftedPareto` and `exists_joint_secondOrder_shiftedPareto`:
   joint satisfiability of all repaired second-order hypotheses and conclusions on
   `shiftedParetoMeasure 1 1` at `δ = 1 / 4` with `hillBiasB > 0`.

## Source correspondence & errata

Corresponds to `arXiv:2505.22371v2`, `SecondOrder.tex` (`\label{prop:lowerBoundKstar}`,
`\label{cor:minsamplesize}`, `\label{theo:errorOracle_vonMises}`,
`\label{cor:bound_error_kav_secondOrder}`) and `README.md#formalization-notes`.
-/

public section
open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal Topology
namespace Papers.arxiv_2505_22371

/-! ### Shared Gamma Right-Tail, Infinite-Product, and Wide-Grid Helpers -/

private lemma iid_infinitePi_facts (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    iIndepFun X P ∧ (∀ j, HasLaw (X j) μ P) ∧ (∀ j, Measurable (X j)) :=
  ⟨iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) fun _ ↦ measurable_id,
    fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).hasLaw,
    fun j ↦ measurable_pi_apply j⟩

private lemma gammaMeasure_kk_one_add_lt_ge {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : 0 < v) :
    Real.exp (-5) * Real.exp (-((k : ℝ) * v ^ 2)) ≤
      (gammaMeasure (k : ℝ) (k : ℝ)).real {z : ℝ | 1 + v < z} := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let _ := isProbabilityMeasure_gammaMeasure hk_pos hk_pos
  have hzz := (le_max_right _ _).trans (gammaMeasure_one_add_lt_ge_max hk (mul_pos hk_pos hv))
  have hsq : ((k : ℝ) * v) ^ 2 / (k : ℝ) = (k : ℝ) * v ^ 2 := by field_simp [hk_pos.ne']
  have hscale : (gammaMeasure (k : ℝ) (k : ℝ)).map (fun z ↦ (k : ℝ) * z) =
      gammaMeasure (k : ℝ) 1 := by
    rw [TauCeti.Probability.gammaMeasure_map_const_mul hk_pos, div_self hk_pos.ne']
  have hpre : ((fun z : ℝ ↦ (k : ℝ) * z) ⁻¹' {t : ℝ | (k : ℝ) + (k : ℝ) * v < t}) =
      {z : ℝ | 1 + v < z} := by
    ext z; simp only [mem_preimage, mem_ofPred_eq]
    exact ⟨fun h ↦ (mul_lt_mul_iff_right₀ hk_pos).mp (by linarith), fun h ↦ by nlinarith⟩
  have hset : {t : ℝ | (k : ℝ) + (k : ℝ) * v < t} = Ioi ((k : ℝ) + (k : ℝ) * v) := rfl
  rw [hsq, ← hscale, hset,
    map_measureReal_apply (measurable_const_mul (k : ℝ)) measurableSet_Ioi] at hzz
  simpa only [← hset, hpre] using hzz

private lemma le_hillDevV_of_lt_exp_tail {k : ℕ} (hk : 1 ≤ k) {δ v : ℝ} (hδ0 : 0 < δ)
    (hv : 0 < v) (hgt : δ / 2 < Real.exp (-5) * Real.exp (-((k : ℝ) * v ^ 2))) :
    v ≤ hillDevV k δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let _ := isProbabilityMeasure_gammaMeasure hk_pos hk_pos
  let _ := isProbabilityMeasure_gammaAbsDevLaw hk
  by_contra hlt; push Not at hlt
  have hcdf_q : 1 - δ / 2 ≤ cdf (gammaAbsDevLaw k) (hillDevV k δ) := by
    rw [hillDevV_def, gammaAbsDevQuantile_def]
    exact Measure.le_cdf_quantile (gammaAbsDevLaw k) (by linarith)
  have hcdf_v := hcdf_q.trans (monotone_cdf (gammaAbsDevLaw k) hlt.le)
  have hmeas_le : MeasurableSet {z : ℝ | |z - 1| ≤ v} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_sub_const 1)) measurable_const
  have hsub : {z : ℝ | 1 + v < z} ⊆ {z : ℝ | |z - 1| ≤ v}ᶜ := fun z hz hle ↦ by
    simp only [mem_ofPred_eq] at hz hle; linarith [(abs_le.mp hle).2]
  have htail_le : (gammaMeasure (k : ℝ) (k : ℝ)).real {z : ℝ | 1 + v < z} ≤ δ / 2 := by
    refine (measureReal_mono hsub).trans ?_
    rw [probReal_compl_eq_one_sub hmeas_le, ← cdf_gammaAbsDevLaw_eq_measureReal hk]; linarith
  linarith [gammaMeasure_kk_one_add_lt_ge hk hv]

private lemma shiftedPareto_hillEstimator_prob_lt_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (shiftedParetoMeasure γ d) P) (hmeas : ∀ j, Measurable (X j))
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {δ u v : ℝ} (hv : 0 < v) (huv : u ≤ v)
    (hgt : δ < Real.exp (-5) * Real.exp (-((k : ℝ) * (v / γ) ^ 2))) :
    P.real {ω | |hillEstimator X n k ω - γ| ≤ u} < 1 - δ := by
  let μ := shiftedParetoMeasure γ d; let _ := isProbabilityMeasure_shiftedParetoMeasure hγ hd
  let Z : Ω → ℝ := logSurvivalSpacingStat (cdf μ) X n k
  have hZ_law := hasLaw_logSurvivalSpacingStat_gammaMeasure hindep hlaw
    (continuous_cdf_shiftedParetoMeasure hγ hd) hk1 hkn
  have hZ_meas := measurable_logSurvivalSpacingStat (monotone_cdf μ).measurable hmeas n k
  have hae := hillEstimator_ge_mul_logSurvivalSpacingStat_shiftedPareto_ae hγ hd hindep hlaw
    hk1 hkn
  let E : Set Ω := Z ⁻¹' Ioi (1 + v / γ)
  let N : Set Ω := toMeasurable P {ω | ¬ (γ * (Z ω - 1) ≤ hillEstimator X n k ω - γ)}
  have hN_null : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hae
  have hPE_eq : P.real E = (gammaMeasure (k : ℝ) (k : ℝ)).real (Ioi (1 + v / γ)) :=
    hZ_law.measureReal_eq measurableSet_Ioi
  have hPE : Real.exp (-5) * Real.exp (-((k : ℝ) * (v / γ) ^ 2)) ≤ P.real (E \ N) := by
    rw [measureReal_def, measure_sdiff_null hN_null, ← measureReal_def, hPE_eq]
    exact gammaMeasure_kk_one_add_lt_ge hk1 (div_pos hv hγ)
  have hsub : {ω | |hillEstimator X n k ω - γ| ≤ u} ⊆ (E \ N)ᶜ := fun ω hω ⟨hωE, hωN⟩ ↦ by
    have hω' : |hillEstimator X n k ω - γ| ≤ u := hω
    have hge : γ * (Z ω - 1) ≤ hillEstimator X n k ω - γ := by
      by_contra hnot; exact hωN (subset_toMeasurable P _ hnot)
    have h1 : v / γ < Z ω - 1 := by simp only [E, mem_preimage, mem_Ioi] at hωE; linarith
    have h2 := mul_lt_mul_of_pos_left h1 hγ; rw [mul_div_cancel₀ v hγ.ne'] at h2
    linarith [le_abs_self (hillEstimator X n k ω - γ), hω']
  have hle_compl : P.real {ω | |hillEstimator X n k ω - γ| ≤ u} ≤ 1 - P.real (E \ N) :=
    (measureReal_mono hsub).trans_eq (probReal_compl_eq_one_sub
      ((measurableSet_Ioi.preimage hZ_meas).diff (measurableSet_toMeasurable P _)))
  linarith

private lemma isWideGrid_shiftedPareto_one_Icc {δ' : ℝ} {n : ℕ}
    (hδ' : δ' ∈ Ioc (0 : ℝ) (1 / 2)) (hn3 : 3 ≤ n)
    (hn_large : 5000 * (Real.log (4 / δ')) ^ 2 ≤ (n : ℝ)) :
    IsWideGrid 1 hillDevV
      (hillBiasB (fun _ ↦ Real.log 1) (shiftedParetoVonMisesB 1 1) (Real.log 1))
      δ' n (Finset.Icc 1 (n - 1)) := by
  set B := hillBiasB (fun _ ↦ Real.log 1) (shiftedParetoVonMisesB 1 1) (Real.log 1)
  set L' : ℝ := Real.log (4 / δ'); have hδ'_ioo : δ' ∈ Ioo (0 : ℝ) 1 := ⟨hδ'.1, by linarith [hδ'.2]⟩
  have he1_lt : Real.exp 1 < 14 / 5 := by linarith [Real.exp_one_lt_d9]
  have hL'_gt2 : 2 < L' := by
    have he2 : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2)
      (he2.trans_le ((le_div_iff₀ hδ'.1).mpr (by linarith [hδ'.2]))))
  have hV1_ge : 1 / 90 ≤ hillDevV 1 δ' := by
    have hsq : (14 / 5 : ℝ) ^ 2 < (2 * √2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hdiv_gt : Real.exp 1 < gammaLowerC2 / δ' := by
      rw [gammaLowerC2_def]
      exact (he1_lt.trans (by nlinarith [Real.sqrt_nonneg 2] : 14 / 5 < 2 * √2)).trans_le
        ((le_div_iff₀ hδ'.1).mpr (by nlinarith [hδ'.2, Real.sqrt_nonneg 2]))
    have hlog_gt1 := (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hdiv_gt)
    have hlb := gammaLowerBound_le_hillDevV (le_rfl : 1 ≤ 1) hδ'.1
    rw [gammaLowerC1_def, Nat.cast_one, div_one, div_one] at hlb
    linarith [Real.sqrt_nonneg (max 0 (Real.log (gammaLowerC2 / δ')))]
  have hV_sub : 1 + subGammaUpperV 1 (δ' / 2) ≤ 4 * L' := by
    rw [subGammaUpperV_def, Nat.cast_one, div_one, div_one,
      show (2 : ℝ) / (δ' / 2) = 4 / δ' by ring]
    have hsq1 : √(2 * L') ≤ 2 * L' := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩; linarith
  have hR_le : 1 + orderStatDevR 1 (δ' / 2) ≤ 6 * L' := by
    rw [orderStatDevR_def, Nat.cast_one, div_one, show (1 : ℝ) / (δ' / 2) = 2 / δ' by ring]
    have hlog2_le : Real.log (2 / δ') ≤ L' := Real.log_le_log (div_pos zero_lt_two hδ'.1)
      (div_le_div_of_nonneg_right (by norm_num) hδ'.1.le)
    have hlog2_nn : 0 ≤ Real.log (2 / δ') :=
      Real.log_nonneg ((one_le_div hδ'.1).mpr (by linarith [hδ'.2]))
    have hsq2 : √(3 * Real.log (2 / δ')) ≤ 2 * L' :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith
  have hR_nn := orderStatDevR_nonneg (k := 1) (half_pos hδ'.1) (by linarith [hδ'.2])
  refine isWideGrid_Icc (by omega : 1 ≤ n - 1) ?_ ?_
  · dsimp [B]; rw [hillBiasB_shiftedPareto_eq zero_lt_one zero_lt_one, one_mul, one_mul]
    set s₁ : ℝ := (n : ℝ) / (((1 : ℕ) + 1 : ℝ) * (1 + orderStatDevR 1 (δ' / 2)))
    have hs₁_ge : 400 * L' ≤ s₁ := by dsimp [s₁]; rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [max_eq_right (by linarith : 1 ≤ s₁), Real.rpow_one]
    have hB1_le : (1 + subGammaUpperV 1 (δ' / 2)) * (1 / ((1 + 1) * s₁ - 1)) ≤
        (4 * L') / (720 * L') := by
      rw [mul_one_div]; exact div_le_div₀ (by linarith) hV_sub (by linarith) (by linarith)
    rw [mul_div_mul_right _ _ (by linarith : L' ≠ 0)] at hB1_le; linarith
  · dsimp [B]; rw [hillBiasB_shiftedPareto_eq zero_lt_one zero_lt_one, one_mul, one_mul]
    have hn1_cast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hs_le1 : (n : ℝ) / ((((n - 1 : ℕ) : ℝ) + 1) * (1 + orderStatDevR 1 (δ' / 2))) ≤ 1 := by
      rw [hn1_cast, div_le_one (mul_pos hn_pos (by linarith))]
      exact le_mul_of_one_le_right hn_pos.le (by linarith)
    rw [max_eq_left hs_le1, Real.rpow_one,
      show (1 + subGammaUpperV 1 (δ' / 2)) * (1 / ((1 + 1) * 1 - 1)) =
        1 + subGammaUpperV 1 (δ' / 2) by ring]
    have hB_gt3 : 3 < 1 + subGammaUpperV 1 (δ' / 2) := by
      rw [subGammaUpperV_def, Nat.cast_one, div_one, div_one,
        show (2 : ℝ) / (δ' / 2) = 4 / δ' by ring]; linarith [Real.sqrt_nonneg (2 * L')]
    have hn1_ge : 10 * L' ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; nlinarith
    have hV_ub := hillDevV_le_sqrt_add_log_four_div (by omega : 1 ≤ n - 1) hδ'_ioo
    have hdiv_le : L' / ((n - 1 : ℕ) : ℝ) ≤ 1 / 10 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith [Real.sqrt_le_one.mpr (by rw [mul_div_assoc]; linarith :
      2 * L' / ((n - 1 : ℕ) : ℝ) ≤ 1)]

/-! ### 1. Universal Counterexample to Un-Repaired `√(1 + log (4 / δ))` Rate
(`SecondOrder.tex` `\label{theo:errorOracle_vonMises}`,
`\label{cor:bound_error_kav_secondOrder}`) -/

/-- Universal counterexample to the un-repaired `√(1 + log (4 / δ))` dependence in the second-order
oracle variance and estimation error displays: for every `c₁ ∈ (0, 1]` and `c₂ ∈ (0, 2]`, on
`shiftedParetoMeasure 1 1` there exist `δ ∈ (0, 1)` and `n ≥ 3` satisfying every hypothesis of the
second-order oracle theorem (with `0 < vonMisesC2 c₁ 1 (-1)`) for which both un-repaired `hillDevV`
upper bounds and the un-repaired `1 - δ` high-probability oracle error bound fail. -/
theorem counterexample_vonMises_oracle_unrepaired_sqrt_log {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioc (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioc (0 : ℝ) 2) :
    let μ : Measure ℝ := shiftedParetoMeasure 1 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    let B := hillBiasB (fun _ ↦ Real.log 1) (shiftedParetoVonMisesB 1 1) (Real.log 1)
    ∃ (δ : ℝ) (n : ℕ),
      let grid : Finset ℕ := Finset.Icc 1 (n - 1)
      let kStar : ℕ := oracleK 1 hillDevV B δ n grid
      IsProbabilityMeasure μ ∧ Continuous (cdf μ) ∧
      iIndepFun X P ∧ (∀ j, HasLaw (X j) μ P) ∧ (∀ j, Measurable (X j)) ∧
      0 < vonMisesC2 c₁ 1 (-1) ∧
      δ ∈ Ioo (0 : ℝ) 1 ∧ δ ≤ c₂ ^ 2 / 4 ∧ 3 ≤ n ∧ grid ⊆ Finset.Icc 1 (n - 1) ∧
      IsFineGrid 2 grid ∧ IsWideGrid 1 hillDevV B δ n grid ∧
      IsVonMisesTailQuantile μ 1 (shiftedParetoVonMisesB 1 1) 1 1 (-1) ∧
      Real.log (4 / δ) ≤ (kStar : ℝ) ∧
      ((1 + √2) * √2 / √(vonMisesC2 c₁ 1 (-1))) * √(1 + Real.log (4 / δ)) *
        (n : ℝ) ^ ((-1 : ℝ) / 3) < hillDevV kStar δ ∧
      ((1 + √2) * √2 / (vonMisesC2 c₁ 1 (-1)) ^ (-1 / 2 : ℝ)) * √(1 + Real.log (4 / δ)) *
        (n : ℝ) ^ ((-1 : ℝ) / 3) < hillDevV kStar δ ∧
      P.real {ω | |hillEstimator X n kStar ω - 1| ≤
        (2 * (1 + √2) * √2 / √(vonMisesC2 c₁ 1 (-1))) * √(1 + Real.log (4 / δ)) *
          ((n : ℝ) / 1 ^ 2) ^ ((-1 : ℝ) / (1 - 2 * (-1)))} < 1 - δ := by
  intro μ P X B
  let hprobμ := isProbabilityMeasure_shiftedParetoMeasure zero_lt_one zero_lt_one
  let _ : IsProbabilityMeasure P := inferInstance
  obtain ⟨hindep, hlaw, hmeas⟩ := iid_infinitePi_facts μ
  have hcont := continuous_cdf_shiftedParetoMeasure zero_lt_one zero_lt_one
  have hvm : IsVonMisesTailQuantile μ 1 (shiftedParetoVonMisesB 1 1) 1 1 (-1) := by
    simpa using isVonMisesTailQuantile_shiftedParetoMeasure zero_lt_one zero_lt_one
  have hc₂_pos : 0 < vonMisesC2 c₁ 1 (-1) := vonMisesC2_pos hc₁.1 zero_lt_one
  set c₂₀ : ℝ := vonMisesC2 gammaLowerC1 1 (-1)
  have hc₂₀_pos : 0 < c₂₀ := vonMisesC2_pos gammaLowerC1_bounds.1 zero_lt_one
  set M₀ : ℝ := max 10 (4 / c₂₀); have hM₀_ge10 : 10 ≤ M₀ := le_max_left _ _
  have hM₀_c₂₀ : 4 ≤ c₂₀ * M₀ := by
    simpa [mul_div_cancel₀ 4 hc₂₀_pos.ne'] using
      mul_le_mul_of_nonneg_left (le_max_right 10 (4 / c₂₀)) hc₂₀_pos.le
  set η : ℝ := min (1 / 2) (c₂ ^ 2 / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by have := hc₂.1; positivity)
  set K₁ : ℝ := (1 + √2) * √2 / √(vonMisesC2 c₁ 1 (-1))
  set K₂ : ℝ := (1 + √2) * √2 / (vonMisesC2 c₁ 1 (-1)) ^ (-1 / 2 : ℝ)
  set K₃ : ℝ := 2 * (1 + √2) * √2 / √(vonMisesC2 c₁ 1 (-1))
  set Kmax : ℝ := max 1 (max K₁ (max K₂ K₃)); have hKmax_ge1 : 1 ≤ Kmax := le_max_left _ _
  set L : ℝ := max 100 (max (4 / η) ((6 * Kmax + 1) ^ 2))
  have hL_ge100 : 100 ≤ L := le_max_left _ _; have hL_pos : 0 < L := by linarith
  set δ : ℝ := 4 * Real.exp (-L); set n : ℕ := ⌈(M₀ * L) ^ 3⌉₊; refine ⟨δ, n, ?_⟩
  set grid : Finset ℕ := Finset.Icc 1 (n - 1); set kStar : ℕ := oracleK 1 hillDevV B δ n grid
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt_η : δ < η := by
    have hL_ge_div : 4 / η ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    dsimp [δ]; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos L), mul_comm]
    exact (div_lt_iff₀ hη_pos).mp (by linarith [Real.add_one_le_exp L] : 4 / η < Real.exp L)
  have hδ_le_half : δ ≤ 1 / 2 := hδ_lt_η.le.trans (min_le_left _ _)
  have hδ_ioo : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ_pos, by linarith⟩
  have hlog4δ : Real.log (4 / δ) = L := by
    dsimp [δ]; rw [show 4 / (4 * Real.exp (-L)) = Real.exp L by
      rw [div_mul_eq_div_div, div_self (by norm_num), one_div, ← Real.exp_neg, neg_neg],
      Real.log_exp]
  have hn_ge_cube : (M₀ * L) ^ 3 ≤ (n : ℝ) := Nat.le_ceil _
  have hn3 : 3 ≤ n := by
    have h1 := (pow_le_pow_left₀ (by positivity) (by nlinarith : 1000 ≤ M₀ * L) 3).trans hn_ge_cube
    exact_mod_cast (show (3 : ℝ) ≤ (n : ℝ) by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hw : IsWideGrid 1 hillDevV B δ n grid := isWideGrid_shiftedPareto_one_Icc
    ⟨hδ_pos, hδ_le_half⟩ hn3 (by
      rw [hlog4δ]; exact (by nlinarith : 5000 * L ^ 2 ≤ (10 * L) ^ 3).trans
        ((pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hM₀_ge10 hL_pos.le) 3
          ).trans hn_ge_cube))
  have hf : IsFineGrid 2 grid := isFineGrid_Icc (n - 1)
  have hkStar_ge : L ≤ (kStar : ℝ) := by
    have horacle := (oracleK_ge_of_vonMises hvm
      ⟨hδ_pos, hδ_le_half.trans_eq gammaLowerC2_sq_div_four.symm⟩ (by omega) hw hf).2
    rw [hlog4δ, show -2 * (-1 : ℝ) / (1 - 2 * (-1 : ℝ)) = 2 / 3 by norm_num,
      Real.one_rpow, mul_one] at horacle
    change 2⁻¹ * (c₂₀ / L * (n : ℝ) ^ (2 / 3 : ℝ) - 1) ≤ (kStar : ℝ) at horacle
    have hn_rpow : (M₀ * L) ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      calc (M₀ * L) ^ 2 = ((M₀ * L) ^ (3 : ℕ)) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_natCast (M₀ * L) 3, ← Real.rpow_mul (by positivity),
              show ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hn_ge_cube (by norm_num)
    have h2 : c₂₀ / L * (M₀ * L) ^ 2 = (c₂₀ * M₀) * M₀ * L := by field_simp [hL_pos.ne']
    have h3 := mul_le_mul_of_nonneg_left hn_rpow (by positivity : 0 ≤ c₂₀ / L)
    linarith [mul_le_mul_of_nonneg_right
      (by nlinarith [hM₀_c₂₀, hM₀_ge10, hc₂₀_pos] : 40 ≤ (c₂₀ * M₀) * M₀) hL_pos.le]
  have hkStar1 : 1 ≤ kStar := hw.one_le kStar (oracleK_mem_grid hw)
  have hkStar_lt_n : kStar < n :=
    Nat.lt_of_le_of_lt (Finset.mem_Icc.mp (oracleK_mem_grid hw)).2 (by omega)
  have hkStar_pos : (0 : ℝ) < (kStar : ℝ) := by exact_mod_cast hkStar1
  have hkStar_ub : (kStar : ℝ) ≤ 3 * (n : ℝ) ^ (2 / 3 : ℝ) / L := by
    have hbias_le := bias_oracleK_le hw
    have hV_ub : hillDevV kStar δ ≤ 3 * √(L / (kStar : ℝ)) := by
      have hsg := hillDevV_le_sqrt_add_log_four_div hkStar1 hδ_ioo
      rw [hlog4δ, show 2 * L / (kStar : ℝ) = 2 * (L / (kStar : ℝ)) by ring,
        Real.sqrt_mul zero_le_two] at hsg
      have hmul_sq := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_one.mpr ((div_le_one hkStar_pos).mpr hkStar_ge))
        (Real.sqrt_nonneg (L / (kStar : ℝ)))
      rw [Real.mul_self_sqrt (by positivity), mul_one] at hmul_sq
      have hsqrt2_lt2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (L / (kStar : ℝ))]
    have hV_le3 : hillDevV kStar δ ≤ 3 := by
      linarith [Real.sqrt_le_one.mpr ((div_le_one hkStar_pos).mpr hkStar_ge)]
    dsimp [B] at hbias_le
    rw [hillBiasB_shiftedPareto_eq zero_lt_one zero_lt_one, one_mul, one_mul] at hbias_le
    have hsub_gtL : L < 1 + subGammaUpperV 1 (δ / 2) := by
      rw [subGammaUpperV_def, Nat.cast_one, div_one, div_one,
        show (2 : ℝ) / (δ / 2) = 4 / δ by ring, hlog4δ]; linarith [Real.sqrt_nonneg (2 * L)]
    set sStar : ℝ := (n : ℝ) / (((kStar : ℝ) + 1) * (1 + orderStatDevR 1 (δ / 2)))
    have hsStar_gt1 : 1 < sStar := by
      by_contra hle1; push Not at hle1
      rw [max_eq_left hle1, Real.rpow_one,
        show (1 : ℝ) / ((1 + 1) * 1 - 1) = 1 by norm_num, mul_one] at hbias_le; linarith
    have hR_ge2L : 2 * L ≤ 1 + orderStatDevR 1 (δ / 2) := by
      have hlog2_lt1 : Real.log 2 < 1 :=
        (Real.log_exp 1).symm ▸ Real.log_lt_log zero_lt_two (by linarith [Real.exp_one_gt_d9])
      have hdiv_eq : 1 / (δ / 2) = Real.exp L / 2 := by
        dsimp [δ]; rw [Real.exp_neg]; field_simp [(Real.exp_pos L).ne']; ring
      rw [orderStatDevR_def, Nat.cast_one, div_one, hdiv_eq,
        Real.log_div (Real.exp_pos L).ne' two_ne_zero, Real.log_exp]
      linarith [Real.sqrt_nonneg (3 * (L - Real.log 2))]
    have hsStar_le : sStar ≤ (n : ℝ) / (2 * (kStar : ℝ) * L) :=
      div_le_div_of_nonneg_left hn_pos.le (by positivity) (by nlinarith)
    have hden_le : (1 + 1) * (max 1 sStar) ^ (1 : ℝ) - 1 ≤ (n : ℝ) / ((kStar : ℝ) * L) := by
      rw [max_eq_right hsStar_gt1.le, Real.rpow_one]
      linarith [(mul_le_mul_of_nonneg_left hsStar_le zero_le_two).trans_eq
        (by field_simp [hkStar_pos.ne', hL_pos.ne'] :
          2 * ((n : ℝ) / (2 * (kStar : ℝ) * L)) = (n : ℝ) / ((kStar : ℝ) * L))]
    have hden_pos : 0 < (1 + 1) * (max 1 sStar) ^ (1 : ℝ) - 1 := by
      rw [max_eq_right hsStar_gt1.le, Real.rpow_one]; linarith
    have hineq : (kStar : ℝ) * L ^ 2 / (n : ℝ) ≤ 3 * √(L / (kStar : ℝ)) := by
      refine (le_trans ?_ hbias_le).trans hV_ub
      rw [show (kStar : ℝ) * L ^ 2 / (n : ℝ) = L / ((n : ℝ) / ((kStar : ℝ) * L)) by
        field_simp [hkStar_pos.ne', hL_pos.ne', hn_pos.ne'], mul_one_div]
      exact div_le_div₀ (by linarith) hsub_gtL.le hden_pos hden_le
    have hsq := pow_le_pow_left₀ (by positivity) hineq 2
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hcube : ((kStar : ℝ) * L) ^ 3 ≤ (3 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
      have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hn_pos)).mp hsq)
        hkStar_pos.le
      rw [show (3 : ℝ) ^ 2 * (L / (kStar : ℝ)) * (n : ℝ) ^ 2 * (kStar : ℝ) =
        9 * L * (n : ℝ) ^ 2 by field_simp [hkStar_pos.ne']; ring] at h2
      have hn2 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le,
          show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      calc ((kStar : ℝ) * L) ^ 3 ≤ 27 * (n : ℝ) ^ 2 := by nlinarith
        _ = (3 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by rw [mul_pow, hn2]; norm_num
    exact (le_div_iff₀ hL_pos).mpr (by
      by_contra hgt; push Not at hgt
      exact not_lt_of_ge hcube (pow_lt_pow_left₀ hgt (by positivity) (by omega)))
  set v : ℝ := √((L - 10) / (kStar : ℝ))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (div_pos (by linarith) hkStar_pos)
  have hexp_tail : δ < Real.exp (-5) * Real.exp (-((kStar : ℝ) * v ^ 2)) := by
    have hkv : (kStar : ℝ) * v ^ 2 = L - 10 := by
      dsimp [v]; rw [Real.sq_sqrt (div_nonneg (by linarith) hkStar_pos.le),
        mul_div_cancel₀ _ hkStar_pos.ne']
    have hp := pow_le_pow_left₀ zero_le_two
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 5
    rw [← Real.exp_nat_mul] at hp; norm_num at hp
    rw [hkv, ← Real.exp_add, show (-5 : ℝ) + -(L - 10) = 5 - L by ring,
      sub_eq_add_neg, Real.exp_add]
    exact mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
  have hv_le_V : v ≤ hillDevV kStar δ :=
    le_hillDevV_of_lt_exp_tail hkStar1 hδ_pos hv_pos (by linarith)
  have hv_ge : (L / 3) * (n : ℝ) ^ ((-1 : ℝ) / 3) ≤ v := by
    refine (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt ?_)
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((-1 : ℝ) / 3)) 2, ← Real.rpow_mul hn_pos.le,
      show ((-1 : ℝ) / 3) * ((2 : ℕ) : ℝ) = -(2 / 3 : ℝ) by norm_num,
      Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
    refine le_trans ?_ ((div_le_div_of_nonneg_left (by linarith : 0 ≤ L / 2) hkStar_pos
      hkStar_ub).trans (div_le_div_of_nonneg_right (by linarith) hkStar_pos.le))
    rw [div_div_eq_mul_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.rpow_pos_of_pos hn_pos (2 / 3)]
  have hKmax_lt : Kmax * √(1 + L) < L / 3 := by
    have hsqrtL_ge : 6 * Kmax + 1 ≤ √L := (Real.sqrt_sq (by positivity)).symm.trans_le
      (Real.sqrt_le_sqrt ((le_max_right _ _).trans (le_max_right _ _)))
    have hsqrt1L : √(1 + L) ≤ 2 * √L :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hL_pos.le]; linarith⟩
    have hprod := mul_le_mul_of_nonneg_left hsqrt1L (zero_le_one.trans hKmax_ge1)
    have hstrict := mul_lt_mul_of_pos_right (by linarith : 6 * Kmax < √L) (Real.sqrt_pos.mpr hL_pos)
    rw [Real.mul_self_sqrt hL_pos.le] at hstrict; linarith
  have hn_pow_pos : 0 < (n : ℝ) ^ ((-1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have hbound_lt : ∀ K ≤ Kmax,
      K * √(1 + Real.log (4 / δ)) * (n : ℝ) ^ ((-1 : ℝ) / 3) <
        (L / 3) * (n : ℝ) ^ ((-1 : ℝ) / 3) := fun K hK ↦ by
    rw [hlog4δ]; exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity))
      hn_pow_pos.le).trans_lt (mul_lt_mul_of_pos_right hKmax_lt hn_pow_pos)
  have hK3_lt_v : K₃ * √(1 + Real.log (4 / δ)) *
      ((n : ℝ) / 1 ^ 2) ^ ((-1 : ℝ) / (1 - 2 * (-1))) ≤ v := by
    rw [one_pow, div_one, show (-1 : ℝ) / (1 - 2 * (-1)) = (-1 : ℝ) / 3 by norm_num]
    exact (hbound_lt K₃ (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _))).le.trans hv_ge
  exact ⟨hprobμ, hcont, hindep, hlaw, hmeas, hc₂_pos, hδ_ioo,
    hδ_lt_η.le.trans (min_le_right _ _), hn3, Subset.rfl, hf, hw, hvm, hlog4δ.trans_le hkStar_ge,
    (hbound_lt K₁ ((le_max_left _ _).trans (le_max_right _ _))).trans_le (hv_ge.trans hv_le_V),
    (hbound_lt K₂ (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _))).trans_le (hv_ge.trans hv_le_V),
    shiftedPareto_hillEstimator_prob_lt_one_sub zero_lt_one zero_lt_one hindep hlaw hmeas
      hkStar1 hkStar_lt_n hv_pos hK3_lt_v (by simpa [div_one] using hexp_tail)⟩

/-! ### 2. Counterexample to Adaptive Von Mises Bound Without `V(k*, δ_G) < 1 / 6`
(`SecondOrder.tex` `\label{cor:bound_error_kav_secondOrder}`) -/

/-- Counterexample showing that omitting the variance threshold `hillDevV k* δ_G < 1 / 6` (or
`vonMisesOracleDevBound ... < 1 / 6`) invalidates the simplified second-order adaptive error bound:
on `shiftedParetoMeasure 10 1`, all stated grid, sample-size, and logarithmic hypotheses hold at
`grid = {600, 1200}` and `k₀ = 600 = k*`, yet `1 / 5 ≤ hillDevV k* δ_G`, making
`6 * 10 * hillDevV k* δ_G / (1 - 6 * hillDevV k* δ_G) < 0` and forcing the event probability to
equal `0 < 1 - δ`. -/
theorem counterexample_vonMises_eav_missing_variance_lt_sixth :
    let μ : Measure ℝ := shiftedParetoMeasure 10 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    let B := hillBiasB (fun _ ↦ Real.log 1) (shiftedParetoVonMisesB 10 1) (Real.log 1)
    ∃ (δ : ℝ) (n k₀ : ℕ) (grid : Finset ℕ),
      let δG : ℝ := gridTol δ grid
      let kStar : ℕ := oracleK 10 hillDevV B δG n grid
      let kHat : (ℕ → ℝ) → ℕ := eavK (fun k ω' ↦ hillEstimator X n k ω') hillDevV δ k₀ grid
      IsProbabilityMeasure μ ∧ Continuous (cdf μ) ∧
      iIndepFun X P ∧ (∀ j, HasLaw (X j) μ P) ∧ (∀ j, Measurable (X j)) ∧
      IsVonMisesTailQuantile μ 10 (shiftedParetoVonMisesB 10 1) 1 10 (-10) ∧
      δ ∈ Ioo (0 : ℝ) 1 ∧ δG ≤ gammaLowerC2 ^ 2 / 4 ∧
      grid ⊆ Finset.Icc 1 (n - 1) ∧ IsFineGrid 2 grid ∧ IsWideGrid 10 hillDevV B δG n grid ∧
      minExtremeKInf hillDevV δ grid ≤ k₀ ∧ k₀ ≤ kStar ∧
      Real.log (4 * (grid.card : ℝ) / δ) ≤ (kStar : ℝ) ∧
      1 / 5 ≤ hillDevV kStar δG ∧
      6 * 10 * hillDevV kStar δG / (1 - 6 * hillDevV kStar δG) < 0 ∧
      P.real {ω | |hillEstimator X n (kHat ω) ω - 10| ≤
        6 * 10 * hillDevV kStar δG / (1 - 6 * hillDevV kStar δG)} = 0 ∧
      P.real {ω | |hillEstimator X n (kHat ω) ω - 10| ≤
        6 * 10 * hillDevV kStar δG / (1 - 6 * hillDevV kStar δG)} < 1 - δ := by
  intro μ P X B; have h10 : (0 : ℝ) < 10 := by norm_num
  let hprobμ := isProbabilityMeasure_shiftedParetoMeasure h10 zero_lt_one
  let _ : IsProbabilityMeasure P := inferInstance
  obtain ⟨hindep, hlaw, hmeas⟩ := iid_infinitePi_facts μ
  have hvm : IsVonMisesTailQuantile μ 10 (shiftedParetoVonMisesB 10 1) 1 10 (-10) := by
    simpa using isVonMisesTailQuantile_shiftedParetoMeasure h10 zero_lt_one
  set δ : ℝ := 8 * Real.exp (-30); set grid : Finset ℕ := {600, 1200}
  set R₁ : ℝ := 1 + orderStatDevR 1 (2 * Real.exp (-30)); set n : ℕ := ⌊1201 * R₁⌋₊
  refine ⟨δ, n, 600, grid, ?_⟩
  set δG : ℝ := gridTol δ grid; set kStar : ℕ := oracleK 10 hillDevV B δG n grid
  set kHat : (ℕ → ℝ) → ℕ := eavK (fun k ω' ↦ hillEstimator X n k ω') hillDevV δ 600 grid
  have hcard : grid.card = 2 := Finset.card_pair (by decide)
  have he30_gt : (16 : ℝ) < Real.exp 30 := by
    have hp := pow_le_pow_left₀ zero_le_two
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 30
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp [δ]; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 30)]; linarith
  have hδG_eq : δG = 4 * Real.exp (-30) := by dsimp [δG, δ]; rw [gridTol_eq, hcard]; push_cast; ring
  have hδG_pos : 0 < δG := by rw [hδG_eq]; positivity
  have hδG_le : δG ≤ gammaLowerC2 ^ 2 / 4 := by
    rw [gammaLowerC2_sq_div_four, hδG_eq]; dsimp [δ] at hδ_lt_half; linarith
  have hlog_grid : Real.log (4 * (grid.card : ℝ) / δ) = 30 := by
    dsimp [δ]; rw [hcard, show 4 * ((2 : ℕ) : ℝ) / (8 * Real.exp (-30)) = Real.exp 30 by
      rw [Real.exp_neg, show 4 * ((2 : ℕ) : ℝ) = 8 by norm_num, div_mul_eq_div_div,
        div_self (by norm_num), one_div, inv_inv], Real.log_exp]
  have hlog_4δG : Real.log (4 / δG) = 30 := by
    rw [hδG_eq, show 4 / (4 * Real.exp (-30)) = Real.exp 30 by
      rw [div_mul_eq_div_div, div_self (by norm_num), one_div, ← Real.exp_neg, neg_neg],
      Real.log_exp]
  have hV600_lt_half : hillDevV 600 δG < 1 / 2 := by
    have hsg := hillDevV_le_sqrt_add_log_four_div (by omega : 1 ≤ 600)
      ⟨hδG_pos, by linarith [gammaLowerC2_sq_div_four, hδG_le]⟩
    rw [hlog_4δG] at hsg
    have hsq : √(2 * (30 : ℝ) / ((600 : ℕ) : ℝ)) < 2 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    push_cast at hsg hsq ⊢; linarith
  have hV600_ge_fifth : 1 / 5 ≤ hillDevV 600 δG := by
    refine le_hillDevV_of_lt_exp_tail (by omega : 1 ≤ 600) hδG_pos (by norm_num) ?_
    rw [hδG_eq, show ((600 : ℕ) : ℝ) * (1 / 5 : ℝ) ^ 2 = 24 by norm_num,
      ← Real.exp_add, show (-5 : ℝ) + -24 = 1 + -30 by norm_num, Real.exp_add]
    linarith [mul_lt_mul_of_pos_right (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
      (Real.exp_pos (-30))]
  have hR₁_gt : 88 < R₁ := by
    have hlog2_lt1 : Real.log 2 < 1 :=
      (Real.log_exp 1).symm ▸ Real.log_lt_log zero_lt_two (by linarith [Real.exp_one_gt_d9])
    have hlog_eq : Real.log (1 / (2 * Real.exp (-30))) = 30 - Real.log 2 := by
      rw [show (1 : ℝ) / (2 * Real.exp (-30)) = Real.exp 30 / 2 by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos 30).ne'],
        Real.log_div (Real.exp_pos 30).ne' two_ne_zero, Real.log_exp]
    dsimp [R₁]; rw [orderStatDevR_def, Nat.cast_one, div_one, hlog_eq]
    linarith [Real.sqrt_nonneg (3 * (30 - Real.log 2))]
  have hn_gt : 1201 * R₁ - 1 < (n : ℝ) := by
    have h := Nat.lt_floor_add_one (1201 * R₁); dsimp [n]; linarith
  have hn_le : (n : ℝ) ≤ 1201 * R₁ := Nat.floor_le (by linarith)
  have hn_ge_1201 : 1201 ≤ n := by exact_mod_cast (show (1201 : ℝ) ≤ (n : ℝ) by linarith)
  have hgrid_sub : grid ⊆ Finset.Icc 1 (n - 1) := fun k hk ↦ by
    simp only [grid, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hf : IsFineGrid 2 grid := isFineGrid_iff.mpr ⟨by norm_num, fun k hk k' hk' hlt _ ↦ by
    simp only [grid, Finset.mem_insert, Finset.mem_singleton] at hk hk'
    rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;> [omega; norm_num; omega; omega]⟩
  have hne_grid : grid.Nonempty := ⟨600, by simp [grid]⟩
  have hmin_grid : grid.min' hne_grid = 600 := le_antisymm
    (Finset.min'_le _ 600 (by simp [grid]))
    (Finset.le_min' _ _ _ fun k hk ↦ by simp [grid] at hk; omega)
  have hmax_grid : grid.max' hne_grid = 1200 := le_antisymm
    (Finset.max'_le _ _ _ fun k hk ↦ by simp [grid] at hk; omega)
    (Finset.le_max' _ 1200 (by simp [grid]))
  have hδG_half : δG / 2 = 2 * Real.exp (-30) := by rw [hδG_eq]; ring
  have hB600_le : B 600 n δG ≤ 10 * hillDevV 600 δG := by
    dsimp [B]; rw [hillBiasB_shiftedPareto_eq h10 zero_lt_one, hδG_half, mul_one]
    have hsub_lt : 1 + subGammaUpperV 1 (2 * Real.exp (-30)) < 39 := by
      rw [subGammaUpperV_def, Nat.cast_one, div_one, div_one,
        show (2 : ℝ) / (2 * Real.exp (-30)) = Real.exp 30 by
          rw [div_mul_eq_div_div, div_self two_ne_zero, one_div, ← Real.exp_neg, neg_neg],
        Real.log_exp]
      have hsq : √(2 * (30 : ℝ)) < 8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    set s600 : ℝ := (n : ℝ) / ((((600 : ℕ) : ℝ) + 1) * R₁)
    have hs600_ge : 9 / 5 ≤ s600 := by
      dsimp [s600]; rw [le_div_iff₀ (by linarith)]; linarith
    have hpow_ge : (350 : ℝ) ≤ s600 ^ (10 : ℝ) := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (by norm_num : (350 : ℝ) ≤ (9 / 5 : ℝ) ^ 10).trans
        (pow_le_pow_left₀ (by norm_num) hs600_ge 10)
    have hden_ge : 699 ≤ (1 + 1) * (max 1 s600) ^ (10 : ℝ) - 1 := by
      rw [max_eq_right (by linarith : 1 ≤ s600)]; linarith
    have h1 : 10 / ((1 + 1) * (max 1 s600) ^ (10 : ℝ) - 1) ≤ 10 / 699 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
    have hsub_nn : 0 ≤ 1 + subGammaUpperV 1 (2 * Real.exp (-30)) := by
      rw [← hδG_half]; linarith [subGammaUpperV_nonneg (k := 1) (half_pos hδG_pos)
        (by linarith [gammaLowerC2_sq_div_four, hδG_le])]
    nlinarith
  have hB1200_gt : 10 * hillDevV 1200 δG < B 1200 n δG := by
    have hV1200_lt := (hillDevV_antitone_left (by omega) (by omega : 600 ≤ 1200)
      ⟨hδG_pos, by linarith [gammaLowerC2_sq_div_four, hδG_le]⟩).trans_lt hV600_lt_half
    dsimp [B]; rw [hillBiasB_shiftedPareto_eq h10 zero_lt_one, hδG_half]
    have hs1200_le1 : (n : ℝ) / ((((1200 : ℕ) : ℝ) + 1) * R₁) ≤ 1 := by
      push_cast; exact (div_le_one (by linarith)).mpr (by linarith)
    rw [max_eq_left hs1200_le1, Real.one_rpow]
    have hsub_gt30 : 30 < 1 + subGammaUpperV 1 (2 * Real.exp (-30)) := by
      rw [subGammaUpperV_def, Nat.cast_one, div_one, div_one,
        show (2 : ℝ) / (2 * Real.exp (-30)) = Real.exp 30 by
          rw [div_mul_eq_div_div, div_self two_ne_zero, one_div, ← Real.exp_neg, neg_neg],
        Real.log_exp]; linarith [Real.sqrt_nonneg (2 * 30)]
    norm_num; linarith
  have hw : IsWideGrid 10 hillDevV B δG n grid := isWideGrid_iff.mpr ⟨hne_grid,
    fun k hk ↦ by simp [grid] at hk; omega, hmin_grid ▸ hB600_le, hmax_grid ▸ hB1200_gt⟩
  have hkStar_eq : kStar = 600 := by
    have hmem : kStar = 600 ∨ kStar = 1200 := by
      simpa only [grid, Finset.mem_insert, Finset.mem_singleton] using oracleK_mem_grid hw
    have hlt : kStar < 1200 := hmax_grid ▸ oracleK_lt_max' hw; omega
  have hV_star : 1 / 5 ≤ hillDevV kStar δG := hkStar_eq ▸ hV600_ge_fifth
  have hrhs_neg : 6 * 10 * hillDevV kStar δG / (1 - 6 * hillDevV kStar δG) < 0 :=
    div_neg_of_pos_of_neg (by linarith) (by linarith)
  have hempty : {ω : ℕ → ℝ | |hillEstimator X n (kHat ω) ω - 10| ≤
      6 * 10 * hillDevV kStar δG / (1 - 6 * hillDevV kStar δG)} = ∅ :=
    eq_empty_of_forall_notMem fun _ hω ↦ not_lt_of_ge ((abs_nonneg _).trans hω) hrhs_neg
  have hprob_zero : P.real {ω : ℕ → ℝ | |hillEstimator X n (kHat ω) ω - 10| ≤
      6 * 10 * hillDevV kStar δG / (1 - 6 * hillDevV kStar δG)} = 0 := by
    rw [hempty, measureReal_empty]
  have hlog_le_kStar : Real.log (4 * (grid.card : ℝ) / δ) ≤ (kStar : ℝ) := by
    rw [hlog_grid, hkStar_eq]; norm_num
  exact ⟨hprobμ, continuous_cdf_shiftedParetoMeasure h10 zero_lt_one, hindep, hlaw, hmeas, hvm,
    ⟨hδ_pos, by linarith⟩, hδG_le, hgrid_sub, hf, hw,
    minExtremeKInf_le_of_lt_half (by omega) hV600_lt_half, by omega, hlog_le_kStar, hV_star,
    hrhs_neg, hprob_zero, by rw [hprob_zero]; linarith⟩

/-! ### 3. Joint Intended-Domain Non-Vacuity on `shiftedParetoMeasure 1 1`
(`SecondOrder.tex` `\label{prop:lowerBoundKstar}`–`\label{cor:bound_error_kav_secondOrder}`) -/

private lemma log_le_nine_mul_rpow_ninth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 9 * x ^ (1 / 9 : ℝ) := by
  have hy : 0 < x ^ (1 / 9 : ℝ) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ (1 / 9 : ℝ)) ≤ x ^ (1 / 9 : ℝ) - 1 := by
    linarith [Real.add_one_le_exp (Real.log (x ^ (1 / 9 : ℝ))), Real.exp_log hy]
  rw [Real.log_rpow hx] at h1; linarith

/-- Joint eventual satisfiability of all second-order hypotheses and conclusions on the canonical
domain carrier `shiftedParetoMeasure 1 1` (`γ = 1, d = 1, ρ = -1`) at confidence `1 - δ = 3 / 4`
across `grid = Finset.Icc 1 (n - 1)` with strictly positive bias `hillBiasB > 0`. -/
theorem eventually_joint_secondOrder_shiftedPareto :
    let μ : Measure ℝ := shiftedParetoMeasure 1 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    let B := hillBiasB (fun _ ↦ Real.log 1) (shiftedParetoVonMisesB 1 1) (Real.log 1)
    let δ : ℝ := 1 / 4
    ∀ᶠ n : ℕ in atTop,
      let grid : Finset ℕ := Finset.Icc 1 (n - 1)
      let δG : ℝ := gridTol δ grid
      let k₀ : ℕ := minExtremeKInf hillDevV δ grid
      let kStar : ℕ := oracleK 1 hillDevV B δ n grid
      let kStarG : ℕ := oracleK 1 hillDevV B δG n grid
      let kHat : (ℕ → ℝ) → ℕ := eavK (fun k ω' ↦ hillEstimator X n k ω') hillDevV δ k₀ grid
      let BStar : ℝ := vonMisesOracleDevBound gammaLowerC1 1 (-1) 2 1 δG n
      3 ≤ n ∧ grid ⊆ Finset.Icc 1 (n - 1) ∧ IsFineGrid 2 grid ∧
      δ ∈ Ioc (0 : ℝ) (gammaLowerC2 ^ 2 / 4) ∧
      IsVonMisesTailQuantile μ 1 (shiftedParetoVonMisesB 1 1) 1 1 (-1) ∧
      (∀ k : ℕ, 0 < B k n δG) ∧
      IsWideGrid 1 hillDevV B δ n grid ∧ IsWideGrid 1 hillDevV B δG n grid ∧
      36 * Real.log (4 * (grid.card : ℝ) / δ) ≤
        (2 : ℝ)⁻¹ * (vonMisesC2 gammaLowerC1 1 (-1) * (1 : ℝ) ^ (2 / (1 - 2 * (-1 : ℝ))) /
          Real.log (4 * (grid.card : ℝ) / δ) *
            (n : ℝ) ^ (-2 * (-1 : ℝ) / (1 - 2 * (-1 : ℝ))) - 1) ∧
      k₀ ≤ kStarG ∧
      Real.log (4 / δ) ≤ (kStar : ℝ) ∧ Real.log (4 * (grid.card : ℝ) / δ) ≤ (kStarG : ℝ) ∧
      BStar < 1 / 6 ∧
      P.real {ω | |hillEstimator X n kStar ω - 1| ≤
        (2 * (1 + √2) * √2 / √(vonMisesC2 gammaLowerC1 1 (-1))) *
          √(Real.log (4 / δ) * (1 + Real.log (4 / δ))) *
          ((n : ℝ) / 1 ^ 2) ^ ((-1 : ℝ) / (1 - 2 * (-1 : ℝ)))} ≥ 3 / 4 ∧
      P.real {ω | |hillEstimator X n (kHat ω) ω - 1| ≤
        6 * 1 * BStar / (1 - 6 * BStar)} ≥ 3 / 4 := by
  intro μ P X B δ
  let _ := isProbabilityMeasure_shiftedParetoMeasure zero_lt_one zero_lt_one
  let _ : IsProbabilityMeasure P := inferInstance
  obtain ⟨hindep, hlaw, hmeas⟩ := iid_infinitePi_facts μ
  have hcont := continuous_cdf_shiftedParetoMeasure zero_lt_one zero_lt_one
  have hvm : IsVonMisesTailQuantile μ 1 (shiftedParetoVonMisesB 1 1) 1 1 (-1) := by
    simpa using isVonMisesTailQuantile_shiftedParetoMeasure zero_lt_one zero_lt_one
  set c₂₀ : ℝ := vonMisesC2 gammaLowerC1 1 (-1)
  have hc₂₀_pos : 0 < c₂₀ := vonMisesC2_pos gammaLowerC1_bounds.1 zero_lt_one
  set K₀ : ℝ := (1 + √2) * √2 / √c₂₀; have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  set U₀ : ℝ := max 100 (100000 / c₂₀ + 1000 * K₀); have hU₀_ge100 : 100 ≤ U₀ := le_max_left _ _
  filter_upwards [eventually_ge_atTop ⌈U₀ ^ (9 : ℕ)⌉₊] with n hn_ceil
  set grid : Finset ℕ := Finset.Icc 1 (n - 1); set δG : ℝ := gridTol δ grid
  set k₀ : ℕ := minExtremeKInf hillDevV δ grid; set kStar : ℕ := oracleK 1 hillDevV B δ n grid
  set kStarG : ℕ := oracleK 1 hillDevV B δG n grid
  set kHat : (ℕ → ℝ) → ℕ := eavK (fun k ω' ↦ hillEstimator X n k ω') hillDevV δ k₀ grid
  set BStar : ℝ := vonMisesOracleDevBound gammaLowerC1 1 (-1) 2 1 δG n
  have hn_ge_pow : U₀ ^ (9 : ℕ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn_ceil)
  have hn16 : 16 ≤ n := by
    have h1 := (pow_le_pow_left₀ (by norm_num) hU₀_ge100 9).trans hn_ge_pow
    exact_mod_cast (by norm_num : (16 : ℝ) ≤ (100 : ℝ) ^ (9 : ℕ)).trans h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set u : ℝ := (n : ℝ) ^ (1 / 9 : ℝ); have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hu_ge_U₀ : U₀ ≤ u := by
    calc U₀ = (U₀ ^ (9 : ℕ)) ^ (1 / 9 : ℝ) := by
          rw [← Real.rpow_natCast U₀ 9, ← Real.rpow_mul (by linarith),
            show ((9 : ℕ) : ℝ) * (1 / 9 : ℝ) = 1 by norm_num, Real.rpow_one]
      _ ≤ u := Real.rpow_le_rpow (by positivity) hn_ge_pow (by norm_num)
  have hu_ge100 : 100 ≤ u := hU₀_ge100.trans hu_ge_U₀
  have hu_max := (le_max_right 100 (100000 / c₂₀ + 1000 * K₀)).trans hu_ge_U₀
  have hu_c₂₀ : 100000 ≤ c₂₀ * u := by
    simpa [mul_div_cancel₀ 100000 hc₂₀_pos.ne'] using mul_le_mul_of_nonneg_left
      (by linarith [show 0 ≤ 1000 * K₀ by positivity] : 100000 / c₂₀ ≤ u) hc₂₀_pos.le
  have hu_K₀ : K₀ ≤ u / 1000 := by linarith [show 0 ≤ 100000 / c₂₀ by positivity]
  have hu9 : u ^ (9 : ℕ) = (n : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul hn_pos.le,
      show (1 / 9 : ℝ) * ((9 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hu6 : (n : ℝ) ^ (2 / 3 : ℝ) = u ^ (6 : ℕ) := by
    dsimp [u]; rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
  have hu3_inv : (n : ℝ) ^ ((-1 : ℝ) / 3) = (u ^ (3 : ℕ))⁻¹ := by
    dsimp [u]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
  have hcard_eq : grid.card = n - 1 := by dsimp [grid]; rw [Nat.card_Icc]; omega
  have hδ_ioo : δ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num [δ], by norm_num [δ]⟩
  have hδ_ioc : δ ∈ Ioc (0 : ℝ) (gammaLowerC2 ^ 2 / 4) := by
    rw [gammaLowerC2_sq_div_four]; exact ⟨by norm_num [δ], by norm_num [δ]⟩
  have hδG_ioo : δG ∈ Ioo (0 : ℝ) 1 := gridTol_mem_Ioo hδ_ioo (Finset.nonempty_Icc.mpr (by omega))
  have hδG_le_half : δG ≤ 1 / 2 := (gridTol_lt_half hδ_ioo (by rw [hcard_eq]; omega)).le
  set LG : ℝ := Real.log (4 * (grid.card : ℝ) / δ)
  have hLG_eq4 : Real.log (4 / δG) = LG := by dsimp [δG, LG]; rw [gridTol_eq, div_div_eq_mul_div]
  have hLG_gt1 : 1 < LG := by
    dsimp [LG, δ]; rw [hcard_eq]
    have hge15 : (15 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 15 ≤ n - 1)
    exact (Real.log_exp 1).symm.trans_lt
      (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hLG_le : LG ≤ 18 * u := by
    dsimp [LG, δ]; rw [hcard_eq]
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn1_le : 4 * ((n - 1 : ℕ) : ℝ) / (1 / 4 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; nlinarith
    calc Real.log (4 * ((n - 1 : ℕ) : ℝ) / (1 / 4))
        ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by positivity) hn1_le
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 18 * u := by linarith [log_le_nine_mul_rpow_ninth hn_pos]
  have hlog4δ_lt3 : Real.log (4 / δ) < 3 := by
    have hp := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (13 / 5 : ℝ) < Real.exp 1)
      (by norm_num) (by omega : 3 ≠ 0)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp
    exact (Real.log_lt_log (by norm_num [δ]) (by dsimp [δ]; linarith)).trans_eq (Real.log_exp 3)
  have hu7 : (2000000 : ℝ) ≤ u ^ (7 : ℕ) :=
    (by norm_num : (2000000 : ℝ) ≤ 100 ^ 7).trans (pow_le_pow_left₀ (by norm_num) hu_ge100 7)
  have hw_δ : IsWideGrid 1 hillDevV B δ n grid := isWideGrid_shiftedPareto_one_Icc
    ⟨by norm_num [δ], by norm_num [δ]⟩ (by omega) (by
      have hlog_nn : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by norm_num [δ])
      have hu9_ge := (by norm_num : (45000 : ℝ) ≤ 100 ^ 9).trans
        (pow_le_pow_left₀ (by norm_num) hu_ge100 9)
      nlinarith [hu9])
  have hw_δG : IsWideGrid 1 hillDevV B δG n grid := isWideGrid_shiftedPareto_one_Icc
    ⟨hδG_ioo.1, hδG_le_half⟩ (by omega) (by
      rw [hLG_eq4, ← hu9, show u ^ (9 : ℕ) = u ^ (7 : ℕ) * u ^ 2 by ring]; nlinarith [hLG_gt1])
  have hf : IsFineGrid 2 grid := isFineGrid_Icc (n - 1)
  have hcor2_ineq : 36 * LG ≤ (2 : ℝ)⁻¹ *
      (c₂₀ * (1 : ℝ) ^ (2 / (1 - 2 * (-1 : ℝ))) / LG *
        (n : ℝ) ^ (-2 * (-1 : ℝ) / (1 - 2 * (-1 : ℝ))) - 1) := by
    rw [Real.one_rpow, mul_one, show -2 * (-1 : ℝ) / (1 - 2 * (-1 : ℝ)) = 2 / 3 by norm_num, hu6]
    have h1 : (72 * LG + 1) * LG ≤ 25000 * u ^ 2 := by nlinarith [hLG_le, hLG_gt1, hu_ge100]
    have h2 : 25000 * u ^ 2 ≤ (c₂₀ * u) * u ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hu_c₂₀]) (sq_nonneg u)
    have h3 : (c₂₀ * u) * u ^ 2 ≤ (c₂₀ * u) * u ^ 2 * u ^ (3 : ℕ) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith : 1 ≤ u))
    have hdiv := (le_div_iff₀ (zero_lt_one.trans hLG_gt1)).mpr
      (by linarith [show (c₂₀ * u) * u ^ 2 * u ^ (3 : ℕ) = c₂₀ * u ^ (6 : ℕ) by ring] :
        (72 * LG + 1) * LG ≤ c₂₀ * u ^ (6 : ℕ))
    rw [div_mul_eq_mul_div]; linarith
  have hk₀_le_kStarG : k₀ ≤ kStarG :=
    (minSampleN_minExtremeKInf_le_of_vonMises hvm hδ_ioo
      (gridFn := fun m ↦ Finset.Icc 1 (m - 1)) (by omega) hw_δG hf hcor2_ineq).1
  have hlog_le_kStarG : LG ≤ (kStarG : ℝ) := by
    have horacleG := (oracleK_ge_of_vonMises hvm
      ⟨hδG_ioo.1, hδG_le_half.trans_eq gammaLowerC2_sq_div_four.symm⟩ (by omega) hw_δG hf).2
    rw [hLG_eq4] at horacleG; linarith [hLG_gt1, hcor2_ineq]
  have hlog_le_kStar : Real.log (4 / δ) ≤ (kStar : ℝ) := by
    have horacle := (oracleK_ge_of_vonMises hvm hδ_ioc (by omega) hw_δ hf).2
    rw [Real.one_rpow, mul_one, show -2 * (-1 : ℝ) / (1 - 2 * (-1 : ℝ)) = 2 / 3 by norm_num,
      hu6] at horacle
    have hdiv_ge : c₂₀ * u ^ (6 : ℕ) / 3 ≤ c₂₀ / Real.log (4 / δ) * u ^ (6 : ℕ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num [δ])) hlog4δ_lt3.le
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 5) (by linarith : 1 ≤ u))
      (by positivity : 0 ≤ c₂₀ * u)
    linarith [show (c₂₀ * u) * u ^ (5 : ℕ) = c₂₀ * u ^ (6 : ℕ) by ring]
  have hBStar_lt : BStar < 1 / 6 := by
    dsimp [BStar]; rw [vonMisesOracleDevBound_def, hLG_eq4, Real.one_rpow, mul_one,
      show (-1 : ℝ) / (1 - 2 * (-1 : ℝ)) = (-1 : ℝ) / 3 by norm_num, hu3_inv]
    have hsq : √(LG * (1 + LG)) ≤ 20 * u :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [hLG_gt1]⟩
    have hprod : K₀ * √(LG * (1 + LG)) ≤ (1 / 50) * u ^ 2 := by
      linarith [mul_le_mul hu_K₀ hsq (Real.sqrt_nonneg _) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr (pow_nonneg hu_pos.le 3))
    rw [show (1 / 50) * u ^ 2 * (u ^ (3 : ℕ))⁻¹ = 1 / (50 * u) by field_simp [hu_pos.ne']] at hmul
    exact hmul.trans_lt ((div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
  have hprob_oracle := oracle_hillEstimator_error_bound_vonMises hindep hlaw hmeas hcont hvm
    hδ_ioc Subset.rfl hw_δ hf hlog_le_kStar
  have hprob_eav := eav_hillEstimator_error_bound_vonMises_explicit hindep hlaw hmeas hcont hvm
    hδ_ioo Subset.rfl hw_δG hf le_rfl hk₀_le_kStarG hlog_le_kStarG hBStar_lt
  rw [show (1 : ℝ) - δ = 3 / 4 by norm_num [δ]] at hprob_oracle hprob_eav
  exact ⟨by omega, Subset.rfl, hf, hδ_ioc, hvm,
    fun k ↦ hillBiasB_shiftedPareto_pos zero_lt_one zero_lt_one k n ⟨hδG_ioo.1, by linarith⟩,
    hw_δ, hw_δG, hcor2_ineq, hk₀_le_kStarG, hlog_le_kStar, hlog_le_kStarG, hBStar_lt,
    hprob_oracle, hprob_eav⟩

/-- Existential witness of joint intended-domain satisfiability of all second-order hypotheses and
conclusions on `shiftedParetoMeasure 1 1` at confidence `3 / 4` with strictly positive bias. -/
theorem exists_joint_secondOrder_shiftedPareto :
    let μ : Measure ℝ := shiftedParetoMeasure 1 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    let B := hillBiasB (fun _ ↦ Real.log 1) (shiftedParetoVonMisesB 1 1) (Real.log 1)
    let δ : ℝ := 1 / 4
    ∃ n : ℕ,
      let grid : Finset ℕ := Finset.Icc 1 (n - 1)
      let δG : ℝ := gridTol δ grid
      let k₀ : ℕ := minExtremeKInf hillDevV δ grid
      let kStar : ℕ := oracleK 1 hillDevV B δ n grid
      let kStarG : ℕ := oracleK 1 hillDevV B δG n grid
      let kHat : (ℕ → ℝ) → ℕ := eavK (fun k ω' ↦ hillEstimator X n k ω') hillDevV δ k₀ grid
      let BStar : ℝ := vonMisesOracleDevBound gammaLowerC1 1 (-1) 2 1 δG n
      3 ≤ n ∧ grid ⊆ Finset.Icc 1 (n - 1) ∧ IsFineGrid 2 grid ∧
      δ ∈ Ioc (0 : ℝ) (gammaLowerC2 ^ 2 / 4) ∧
      IsVonMisesTailQuantile μ 1 (shiftedParetoVonMisesB 1 1) 1 1 (-1) ∧
      (∀ k : ℕ, 0 < B k n δG) ∧
      IsWideGrid 1 hillDevV B δ n grid ∧ IsWideGrid 1 hillDevV B δG n grid ∧
      36 * Real.log (4 * (grid.card : ℝ) / δ) ≤
        (2 : ℝ)⁻¹ * (vonMisesC2 gammaLowerC1 1 (-1) * (1 : ℝ) ^ (2 / (1 - 2 * (-1 : ℝ))) /
          Real.log (4 * (grid.card : ℝ) / δ) *
            (n : ℝ) ^ (-2 * (-1 : ℝ) / (1 - 2 * (-1 : ℝ))) - 1) ∧
      k₀ ≤ kStarG ∧
      Real.log (4 / δ) ≤ (kStar : ℝ) ∧ Real.log (4 * (grid.card : ℝ) / δ) ≤ (kStarG : ℝ) ∧
      BStar < 1 / 6 ∧
      P.real {ω | |hillEstimator X n kStar ω - 1| ≤
        (2 * (1 + √2) * √2 / √(vonMisesC2 gammaLowerC1 1 (-1))) *
          √(Real.log (4 / δ) * (1 + Real.log (4 / δ))) *
          ((n : ℝ) / 1 ^ 2) ^ ((-1 : ℝ) / (1 - 2 * (-1 : ℝ)))} ≥ 3 / 4 ∧
      P.real {ω | |hillEstimator X n (kHat ω) ω - 1| ≤
        6 * 1 * BStar / (1 - 6 * BStar)} ≥ 3 / 4 :=
  Filter.Eventually.exists eventually_joint_secondOrder_shiftedPareto

end Papers.arxiv_2505_22371
