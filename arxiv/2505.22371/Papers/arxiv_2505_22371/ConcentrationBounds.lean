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

public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Disintegration
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.Concentration.SubGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Concentration Bounds and Centered Gamma Deviation Quantiles

Finite-sample concentration inequalities for uniform survival order statistics and centered Gamma
sample means, together with the exact Gamma absolute-deviation quantile profile `hillDevV` and
explicit logarithmic control of the minimal admissible extreme sample size `k₀(δ)`:

1. **Uniform order-statistic concentration**: `orderStatDevR` and upper-tail bounds for
   `1 - U_{(m)}` (`1 ≤ m ≤ n`) and `1 - thresholdOrderStat U n k` (`k < n`).
2. **Sub-gamma upper tail bound**: `subGammaUpperV` and two-sided concentration of `|Z_k - 1|`
   for `Z_k ~ Gamma(k, k)`.
3. **Exact Gamma absolute-deviation quantile**: `gammaAbsDevLaw`, `gammaAbsDevQuantile`, and
   `hillDevV`, with exact quantile coverage, sub-gamma upper bound, convergence to `0`, and
   logarithmic control of `k₀(δ)`.

## Main declarations

* `Papers.«arxiv-2505.22371».orderStatDevR`,
  `Papers.«arxiv-2505.22371».measureReal_one_sub_orderStatistic_le_mul_one_add_orderStatDevR`,
  `Papers.«arxiv-2505.22371».measureReal_one_sub_thresholdOrderStat_le_mul_one_add_orderStatDevR`
* `Papers.«arxiv-2505.22371».subGammaUpperV`,
  `Papers.«arxiv-2505.22371».gammaMeasure_abs_sub_one_le_subGammaUpperV`,
  `Papers.«arxiv-2505.22371».measureReal_abs_sub_one_le_subGammaUpperV`
* `Papers.«arxiv-2505.22371».gammaAbsDevLaw`, `Papers.«arxiv-2505.22371».gammaAbsDevQuantile`,
  `Papers.«arxiv-2505.22371».hillDevV`, `Papers.«arxiv-2505.22371».hillDevV_le_subGammaUpperV`,
  `Papers.«arxiv-2505.22371».tendsto_hillDevV_atTop_zero`,
  `Papers.«arxiv-2505.22371».exists_hillDevV_lt_one_half`,
  `Papers.«arxiv-2505.22371».sInf_hillDevV_lt_one_half_le`

## Source correspondence

Corresponds to `arXiv:2505.22371v2` (`Contents2/SectionHill.tex`
and `Proofs.tex`): `\label{lem:boundUnifOrderStat}` (`\eqref{eq:lowerUk}` and
`\label{sec:prooflem:boundUnifOrderStat}`), `\label{lem:tailBound_abs_Zk_1}`
(`\eqref{eq:tailbound-Zk-delta}`), `\eqref{eq:expressionV}`, and `\label{rem:expression_ko}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_22371

/-! ### 1. Uniform Order-Statistic Concentration -/

/-- Relative deviation function `R(k, δ) = √(3 log(1 / δ) / k) + 3 log(1 / δ) / k` governing upper
tail concentration of uniform survival order statistics. -/
noncomputable def orderStatDevR (k : ℕ) (δ : ℝ) : ℝ :=
  √(3 * Real.log (1 / δ) / (k : ℝ)) + 3 * Real.log (1 / δ) / (k : ℝ)

lemma orderStatDevR_def (k : ℕ) (δ : ℝ) :
    orderStatDevR k δ = √(3 * Real.log (1 / δ) / (k : ℝ)) + 3 * Real.log (1 / δ) / (k : ℝ) := by
  rfl

/-- Nonnegativity of `orderStatDevR k δ` for `0 < δ ≤ 1`. -/
theorem orderStatDevR_nonneg {k : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ orderStatDevR k δ := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  rw [orderStatDevR_def]; positivity

/-- Strict positivity of `orderStatDevR k δ` for `1 ≤ k` and `δ ∈ (0, 1)`. -/
theorem orderStatDevR_pos {k : ℕ} {δ : ℝ} (hk : 1 ≤ k) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < orderStatDevR k δ := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)
  rw [orderStatDevR_def]; positivity

/-- Antitonicity of `orderStatDevR k δ` in `k ≥ 1` for `0 < δ ≤ 1`. -/
theorem orderStatDevR_antitone_left {k₁ k₂ : ℕ} {δ : ℝ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    orderStatDevR k₂ δ ≤ orderStatDevR k₁ δ := by
  have hdiv : 3 * Real.log (1 / δ) / (k₂ : ℝ) ≤ 3 * Real.log (1 / δ) / (k₁ : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num)
      (Real.log_nonneg ((one_le_div hδ0).mpr hδ1))) (by exact_mod_cast hk₁) (by exact_mod_cast hk)
  rw [orderStatDevR_def, orderStatDevR_def]
  exact add_le_add (Real.sqrt_le_sqrt hdiv) hdiv

private lemma betaMeasure_Iic_mul_one_add_orderStatDevR {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (betaMeasure (m : ℝ) ((n : ℝ) - (m : ℝ) + 1)).real
      (Set.Iic (((m : ℝ) / (n : ℝ)) * (1 + orderStatDevR m δ))) := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hm1.trans hmn
  have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  let _ : IsProbabilityMeasure (betaMeasure (m : ℝ) ((n : ℝ) - (m : ℝ) + 1)) :=
    isProbabilityMeasureBeta hm_pos (by linarith)
  set r : ℝ := orderStatDevR m δ
  have hr_pos : 0 < r := orderStatDevR_pos hm1 ⟨hδ0, hδ1⟩
  have h1r_pos : 0 < 1 + r := by linarith
  set p : ℝ := ((m : ℝ) / (n : ℝ)) * (1 + r)
  have hp_pos : 0 < p := by dsimp [p]; positivity
  rcases le_or_gt 1 p with hp1 | hp1
  · have hnull : betaMeasure (m : ℝ) ((n : ℝ) - (m : ℝ) + 1) (Set.Ioi p) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (ae_mem_Icc_betaMeasure _ _))
      simp only [Set.mem_Ioi, Set.mem_Icc, not_and_or, not_le] at hx ⊢
      exact Or.inr (hp1.trans_lt hx)
    rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, measureReal_def, hnull,
      ENNReal.toReal_zero, sub_zero]; linarith
  · let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
    let idx : Fin n := ⟨m - 1, by omega⟩
    have hmap : μ.map (TauCeti.orderStatistic idx) =
        betaMeasure (m : ℝ) ((n : ℝ) - (m : ℝ) + 1) := by
      rw [map_orderStatistic_pi_uniformMeasure idx,
        show ((idx : ℕ) : ℝ) + 1 = (m : ℝ) by
          dsimp [idx]; rw [Nat.cast_sub hm1, Nat.cast_one]; ring,
        show (n : ℝ) - ((idx : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) + 1 by
          dsimp [idx]; rw [Nat.cast_sub hm1, Nat.cast_one]; ring]
    rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, ← hmap,
      map_measureReal_apply (TauCeti.measurable_orderStatistic idx) measurableSet_Ioi]
    suffices htail : μ.real (TauCeti.orderStatistic idx ⁻¹' Set.Ioi p) ≤ δ by linarith
    let X : Fin n → (Fin n → ℝ) → ℝ := fun i u ↦ (Set.Iic p).indicator (1 : ℝ → ℝ) (u i)
    have hindX : iIndepFun X μ :=
      (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ (Set.Iic p).indicator (1 : ℝ → ℝ))
        (fun _ ↦ measurable_const.indicator measurableSet_Iic)
    have hmean_i : ∀ i : Fin n, μ[X i] = p := fun i ↦ by
      have hlaw_i := (measurePreserving_eval (fun _ : Fin n ↦ uniformMeasure 0 1) i).hasLaw
      have hind_eq : X i =
          ((fun f : Fin n → ℝ ↦ f i) ⁻¹' Set.Iic p).indicator (1 : (Fin n → ℝ) → ℝ) :=
        funext fun _ ↦ rfl
      have hmeas_eq : μ.real ((fun f : Fin n → ℝ ↦ f i) ⁻¹' Set.Iic p) =
          (uniformMeasure 0 1).real (Set.Iic p) := hlaw_i.measureReal_eq measurableSet_Iic
      rw [hind_eq, integral_indicator_one (measurableSet_Iic.preimage (measurable_pi_apply i)),
        hmeas_eq, ← cdf_eq_real, cdf_uniformMeasure zero_lt_one p,
        ite_eq_right (not_le.mpr hp_pos), ite_eq_right (not_le.mpr hp1)]; ring
    have hsum_mean : ∑ i ∈ (Finset.univ : Finset (Fin n)), μ[X i] = (m : ℝ) * (1 + r) := by
      simp only [hmean_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [p]; field_simp [hn_pos.ne']
    have hsub : TauCeti.orderStatistic idx ⁻¹' Set.Ioi p ⊆
        {u : Fin n → ℝ | ∑ i ∈ (Finset.univ : Finset (Fin n)), X i u ≤
          (1 - r / (1 + r)) * (∑ i ∈ (Finset.univ : Finset (Fin n)), μ[X i])} := fun u hu ↦ by
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq] at hu ⊢
      have hnot := mt (TauCeti.orderStatistic_le_iff idx u p).mpr (not_le.mpr hu)
      have hcard_le : (Finset.univ.filter fun i : Fin n ↦ u i ≤ p).card ≤ m := by
        dsimp [idx] at hnot; omega
      have hsum_eq : ∑ i ∈ (Finset.univ : Finset (Fin n)), X i u =
          ((Finset.univ.filter fun i : Fin n ↦ u i ≤ p).card : ℝ) := by
        dsimp [X]; simp [Set.indicator_apply, Finset.sum_boole]
      rw [hsum_eq, hsum_mean, show (1 - r / (1 + r)) * ((m : ℝ) * (1 + r)) = (m : ℝ) by
        field_simp [h1r_pos.ne']; ring]
      exact_mod_cast hcard_le
    refine (measureReal_mono hsub).trans ((hindX.measureReal_sum_le_one_sub_mul_le_exp
      (fun i _ ↦ ((measurable_const.indicator measurableSet_Iic).comp
        (measurable_pi_apply i)).aemeasurable)
      (fun i _ ↦ Eventually.of_forall fun u ↦ by dsimp [X]; by_cases hup : u i ≤ p <;> simp [hup])
      (div_nonneg hr_pos.le h1r_pos.le)).trans ?_)
    set s : ℝ := Real.log (1 / δ)
    have hs_pos : 0 < s := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
    set w : ℝ := √(3 * s / (m : ℝ))
    have hw_pos : 0 < w := Real.sqrt_pos.mpr (by positivity)
    have hw_sq : (m : ℝ) * w ^ 2 = 3 * s := by
      dsimp [w]; rw [Real.sq_sqrt (by positivity)]; field_simp [hm_pos.ne']
    have hr_eq : r = w + w ^ 2 := by
      dsimp [r, w]; rw [orderStatDevR_def, Real.sq_sqrt (by positivity)]
    have hexp_le : -((∑ i ∈ (Finset.univ : Finset (Fin n)), μ[X i])) * (r / (1 + r)) ^ 2 / 2 ≤
        -s := by
      rw [hsum_mean, show -((m : ℝ) * (1 + r)) * (r / (1 + r)) ^ 2 / 2 =
        -((m : ℝ) * r ^ 2) / (2 * (1 + r)) by field_simp [h1r_pos.ne'],
        div_le_iff₀ (by positivity : 0 < 2 * (1 + r))]
      have hmr2 : (m : ℝ) * r ^ 2 = 3 * s * (1 + w) ^ 2 := by
        calc (m : ℝ) * r ^ 2 = (m : ℝ) * w ^ 2 * (1 + w) ^ 2 := by rw [hr_eq]; ring
          _ = 3 * s * (1 + w) ^ 2 := by rw [hw_sq]
      nlinarith [hmr2, hr_eq]
    calc Real.exp (-((∑ i ∈ (Finset.univ : Finset (Fin n)), μ[X i])) * (r / (1 + r)) ^ 2 / 2)
        ≤ Real.exp (-s) := Real.exp_le_exp.mpr hexp_le
      _ = δ := by dsimp [s]; rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

/-- Concentration of uniform survival order statistics: for `1 ≤ m ≤ n`, `δ ∈ (0, 1)`, and
independent standard uniform random variables `U`, with probability at least `1 - δ` the `m`-th
largest survival value `1 - U_{(m)}` is at most `(m / n) * (1 + orderStatDevR m δ)`. -/
theorem measureReal_one_sub_orderStatistic_le_mul_one_add_orderStatDevR
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → ℝ}
    (hindep : iIndepFun U P) (hlaw : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ P.real {ω | 1 - TauCeti.orderStatistic ⟨n - m, by omega⟩ (fun i : Fin n ↦ U i ω) ≤
      ((m : ℝ) / (n : ℝ)) * (1 + orderStatDevR m δ)} := by
  have hord := (hasLaw_orderStatistic_iid_uniformMeasure (hindep.precomp Fin.val_injective)
    (fun i : Fin n ↦ hlaw i) ⟨n - m, by omega⟩).one_sub_betaMeasure
  rw [show (n : ℝ) - (((n - m : ℕ) : ℝ)) = (m : ℝ) by rw [Nat.cast_sub hmn]; ring,
    show (((n - m : ℕ) : ℝ) + 1) = (n : ℝ) - (m : ℝ) + 1 by rw [Nat.cast_sub hmn]] at hord
  rw [hord.measureReal_eq measurableSet_Iic]
  exact betaMeasure_Iic_mul_one_add_orderStatDevR hm1 hmn hδ

/-- Threshold form of uniform survival order-statistic concentration: for `k < n`, `δ ∈ (0, 1)`,
and independent standard uniform variables `U`, with probability at least `1 - δ`,
`1 - thresholdOrderStat U n k ω ≤ ((k + 1) / n) * (1 + orderStatDevR (k + 1) δ)`. -/
theorem measureReal_one_sub_thresholdOrderStat_le_mul_one_add_orderStatDevR
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → ℝ}
    (hindep : iIndepFun U P) (hlaw : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    {n k : ℕ} (hkn : k < n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ P.real {ω | 1 - thresholdOrderStat U n k ω ≤
      (((k : ℝ) + 1) / (n : ℝ)) * (1 + orderStatDevR (k + 1) δ)} := by
  have h := measureReal_one_sub_orderStatistic_le_mul_one_add_orderStatDevR hindep hlaw
    (n := n) (m := k + 1) (by omega) (by omega) hδ
  have hfin : (⟨n - k - 1, by omega⟩ : Fin n) = ⟨n - (k + 1), by omega⟩ :=
    Fin.ext (show n - k - 1 = n - (k + 1) by omega)
  convert h using 2; ext ω
  simp only [Set.mem_ofPred_eq, thresholdOrderStat_eq_orderStatistic U hkn ω, hfin, Nat.cast_add,
    Nat.cast_one]

/-! ### 2. Sub-Gamma Upper Tail Bound for Centered Gamma Averages -/

/-- Explicit sub-gamma upper deviation bound
`Ṽ(k, δ) = √(2 log(2 / δ) / k) + log(2 / δ) / k` for `|Z_k - 1|` with `Z_k ~ Gamma(k, k)`. -/
noncomputable def subGammaUpperV (k : ℕ) (δ : ℝ) : ℝ :=
  √(2 * Real.log (2 / δ) / (k : ℝ)) + Real.log (2 / δ) / (k : ℝ)

lemma subGammaUpperV_def (k : ℕ) (δ : ℝ) :
    subGammaUpperV k δ = √(2 * Real.log (2 / δ) / (k : ℝ)) + Real.log (2 / δ) / (k : ℝ) := by
  rfl

/-- Nonnegativity of `subGammaUpperV k δ` for `0 < δ ≤ 2`. -/
theorem subGammaUpperV_nonneg {k : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    0 ≤ subGammaUpperV k δ := by
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  rw [subGammaUpperV_def]; positivity

/-- Antitonicity of `subGammaUpperV k δ` in `k ≥ 1` for `0 < δ ≤ 2`. -/
theorem subGammaUpperV_antitone_left {k₁ k₂ : ℕ} {δ : ℝ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    subGammaUpperV k₂ δ ≤ subGammaUpperV k₁ δ := by
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  rw [subGammaUpperV_def, subGammaUpperV_def]
  exact add_le_add (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast hk₁) (by exact_mod_cast hk)))
    (div_le_div_of_nonneg_left hlog (by exact_mod_cast hk₁) (by exact_mod_cast hk))

/-- Convergence `subGammaUpperV k δ → 0` as `k → ∞` for every fixed `δ : ℝ`. -/
theorem tendsto_subGammaUpperV_atTop_zero (δ : ℝ) :
    Tendsto (fun k : ℕ ↦ subGammaUpperV k δ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ Real.log (2 / δ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ ↦ √(2 * Real.log (2 / δ) / (k : ℝ))) atTop (𝓝 0) :=
    (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  simpa only [subGammaUpperV_def, add_zero] using h2.add h1

/-- Sub-gamma upper tail bound directly on `gammaMeasure k k`: for `1 ≤ k` and `δ ∈ (0, 1)`,
`(gammaMeasure k k).real {z | |z - 1| ≤ subGammaUpperV k δ} ≥ 1 - δ`. -/
theorem gammaMeasure_abs_sub_one_le_subGammaUpperV {k : ℕ} (hk : 1 ≤ k)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (gammaMeasure (k : ℝ) (k : ℝ)).real {z : ℝ | |z - 1| ≤ subGammaUpperV k δ} := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) (k : ℝ)) :=
    isProbabilityMeasure_gammaMeasure hk_pos hk_pos
  let κ : ℝ≥0 := (k : ℝ≥0)
  have hκ : 0 < κ := Nat.cast_pos.mpr (by omega)
  set s : ℝ := Real.log (2 / δ)
  have hs : 0 ≤ s := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have htail := (hasTwoSidedSubGammaMGF_sub_gammaMeasure hκ hκ).measureReal_abs_gt_quantile_le hs
  have hκ_coe : (κ : ℝ) = (k : ℝ) := NNReal.coe_natCast k
  have hv : ((κ / κ ^ 2 : ℝ≥0) : ℝ) = 1 / (k : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_pow, hκ_coe]; field_simp [hk_pos.ne']
  have hc : ((1 / κ : ℝ≥0) : ℝ) = 1 / (k : ℝ) := by rw [NNReal.coe_div, NNReal.coe_one, hκ_coe]
  rw [hκ_coe, div_self hk_pos.ne', hv, hc,
    show √(2 * (1 / (k : ℝ)) * s) + 1 / (k : ℝ) * s = subGammaUpperV k δ by
      rw [subGammaUpperV_def]; congr 1 <;> [congr 1; skip] <;> ring,
    show 2 * Real.exp (-s) = δ by
      dsimp [s]; rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hδ0.ne']] at htail
  have hmeas_gt : MeasurableSet {z : ℝ | subGammaUpperV k δ < |z - 1|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  have hcompl : {z : ℝ | |z - 1| ≤ subGammaUpperV k δ} =
      {z : ℝ | subGammaUpperV k δ < |z - 1|}ᶜ := by ext z; simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub hmeas_gt]; linarith

/-- Sub-gamma upper tail bound for random variables `Z` with law `gammaMeasure k k`: for `1 ≤ k`
and `δ ∈ (0, 1)`, `P.real {ω | |Z ω - 1| ≤ subGammaUpperV k δ} ≥ 1 - δ`. -/
theorem measureReal_abs_sub_one_le_subGammaUpperV
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hZ : HasLaw Z (gammaMeasure (k : ℝ) (k : ℝ)) P) :
    1 - δ ≤ P.real {ω | |Z ω - 1| ≤ subGammaUpperV k δ} := by
  have hmeas : MeasurableSet {z : ℝ | |z - 1| ≤ subGammaUpperV k δ} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
      measurable_const
  rw [hZ.measureReal_eq hmeas]; exact gammaMeasure_abs_sub_one_le_subGammaUpperV hk hδ

/-! ### 3. Exact Gamma Absolute-Deviation Quantile `hillDevV` and Minimal Sample Size `k₀(δ)` -/

/-- Pushforward law of the centered absolute deviation `|Z_k - 1|` for `Z_k ~ Gamma(k, k)`. -/
noncomputable def gammaAbsDevLaw (k : ℕ) : Measure ℝ :=
  (gammaMeasure (k : ℝ) (k : ℝ)).map (fun z : ℝ ↦ |z - 1|)

lemma gammaAbsDevLaw_def (k : ℕ) :
    gammaAbsDevLaw k = (gammaMeasure (k : ℝ) (k : ℝ)).map (fun z : ℝ ↦ |z - 1|) := by rfl

/-- Exact `(1 - δ)`-quantile `V₁(k, δ)` of `|Z_k - 1|` for `Z_k ~ Gamma(k, k)`. -/
noncomputable def gammaAbsDevQuantile (k : ℕ) (δ : ℝ) : ℝ :=
  (gammaAbsDevLaw k).quantile (1 - δ)

lemma gammaAbsDevQuantile_def (k : ℕ) (δ : ℝ) :
    gammaAbsDevQuantile k δ = (gammaAbsDevLaw k).quantile (1 - δ) := by rfl

/-- Exact `(1 - δ / 2)`-quantile `V(k, δ) = V₁(k, δ / 2)` of `|Z_k - 1|` for `Z_k ~ Gamma(k, k)`. -/
noncomputable def hillDevV (k : ℕ) (δ : ℝ) : ℝ :=
  gammaAbsDevQuantile k (δ / 2)

lemma hillDevV_def (k : ℕ) (δ : ℝ) :
    hillDevV k δ = gammaAbsDevQuantile k (δ / 2) := by rfl

/-- For `1 ≤ k`, `gammaAbsDevLaw k` is a probability measure. -/
theorem isProbabilityMeasure_gammaAbsDevLaw {k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (gammaAbsDevLaw k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) (k : ℝ)) :=
    isProbabilityMeasure_gammaMeasure hk_pos hk_pos
  rw [gammaAbsDevLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Cumulative distribution function of `gammaAbsDevLaw k` as a `gammaMeasure k k` probability. -/
theorem cdf_gammaAbsDevLaw_eq_measureReal {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    cdf (gammaAbsDevLaw k) y = (gammaMeasure (k : ℝ) (k : ℝ)).real {z : ℝ | |z - 1| ≤ y} := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) (k : ℝ)) :=
    isProbabilityMeasure_gammaMeasure hk_pos hk_pos
  rw [gammaAbsDevLaw_def, Measure.cdf_map _ _ (by fun_prop)]; rfl

/-- For `1 ≤ k` and `y ≤ 0`, `cdf (gammaAbsDevLaw k) y = 0`. -/
theorem cdf_gammaAbsDevLaw_of_nonpos {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : y ≤ 0) :
    cdf (gammaAbsDevLaw k) y = 0 := by
  rw [cdf_gammaAbsDevLaw_eq_measureReal hk]
  rcases hy.lt_or_eq with hlt | rfl
  · have hempty : {z : ℝ | |z - 1| ≤ y} = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦ not_le_of_gt hlt ((abs_nonneg _).trans hz)
    rw [hempty, measureReal_empty]
  · have hsing : {z : ℝ | |z - 1| ≤ (0 : ℝ)} = {(1 : ℝ)} := by
      ext z; simp [abs_nonpos_iff, sub_eq_zero]
    rw [hsing, measureReal_def, measure_singleton, ENNReal.toReal_zero]

private lemma cdf_gammaAbsDevLaw_lt_one {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    cdf (gammaAbsDevLaw k) y < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) (k : ℝ)) :=
    isProbabilityMeasure_gammaMeasure hk_pos hk_pos
  rw [cdf_gammaAbsDevLaw_eq_measureReal hk]
  have hsub : {z : ℝ | |z - 1| ≤ y} ⊆ Set.Iic (1 + y) := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_Iic] at hz ⊢; linarith [(abs_le.mp hz).2]
  exact (measureReal_mono hsub).trans_lt
    (by rw [← cdf_eq_real]; exact cdf_gammaMeasure_lt_one hk_pos hk_pos (1 + y))

/-- Nonnegativity of `gammaAbsDevQuantile k δ` for `1 ≤ k` and every `δ : ℝ`. -/
theorem gammaAbsDevQuantile_nonneg {k : ℕ} (hk : 1 ≤ k) (δ : ℝ) :
    0 ≤ gammaAbsDevQuantile k δ := by
  rw [gammaAbsDevQuantile_def]
  rcases le_or_gt (1 - δ) 0 with ht0 | ht0
  · rw [Measure.quantile_of_nonpos _ ht0]
  rcases lt_or_ge (1 - δ) 1 with ht1 | ht1
  · by_contra hneg; push Not at hneg
    have hcdf := Measure.le_cdf_quantile (gammaAbsDevLaw k) ht1
    rw [cdf_gammaAbsDevLaw_of_nonpos hk hneg.le] at hcdf; linarith
  · rcases eq_or_lt_of_le ht1 with ht_eq | hgt1
    · have hempty : {x : ℝ | (1 : ℝ) ≤ cdf (gammaAbsDevLaw k) x} = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ not_lt_of_ge hx (cdf_gammaAbsDevLaw_lt_one hk x)
      rw [← ht_eq, Measure.quantile_def, hempty, Real.sInf_empty]
    · rw [Measure.quantile_of_one_lt _ hgt1]

/-- Nonnegativity of `hillDevV k δ` for `1 ≤ k` and every `δ : ℝ`. -/
theorem hillDevV_nonneg {k : ℕ} (hk : 1 ≤ k) (δ : ℝ) : 0 ≤ hillDevV k δ :=
  gammaAbsDevQuantile_nonneg hk (δ / 2)

/-- Exact `(1 - δ)`-quantile coverage of `gammaAbsDevQuantile k δ` for `1 ≤ k` and `0 < δ`. -/
theorem measureReal_abs_sub_one_le_gammaAbsDevQuantile
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (hZ : HasLaw Z (gammaMeasure (k : ℝ) (k : ℝ)) P) :
    1 - δ ≤ P.real {ω | |Z ω - 1| ≤ gammaAbsDevQuantile k δ} := by
  have hmeas : MeasurableSet {z : ℝ | |z - 1| ≤ gammaAbsDevQuantile k δ} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
      measurable_const
  rw [hZ.measureReal_eq hmeas, ← cdf_gammaAbsDevLaw_eq_measureReal hk, gammaAbsDevQuantile_def]
  exact Measure.le_cdf_quantile (gammaAbsDevLaw k) (by linarith)

/-- Exact `(1 - δ / 2)`-quantile coverage of `hillDevV k δ` for `1 ≤ k` and `0 < δ`. -/
theorem measureReal_abs_sub_one_le_hillDevV
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (hZ : HasLaw Z (gammaMeasure (k : ℝ) (k : ℝ)) P) :
    1 - δ / 2 ≤ P.real {ω | |Z ω - 1| ≤ hillDevV k δ} := by
  rw [hillDevV_def]; exact measureReal_abs_sub_one_le_gammaAbsDevQuantile hk (half_pos hδ) hZ

/-- Sub-gamma upper bound on `gammaAbsDevQuantile k δ`: for `1 ≤ k` and `δ ∈ (0, 1)`,
`gammaAbsDevQuantile k δ ≤ subGammaUpperV k δ`. -/
theorem gammaAbsDevQuantile_le_subGammaUpperV {k : ℕ} (hk : 1 ≤ k)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    gammaAbsDevQuantile k δ ≤ subGammaUpperV k δ := by
  rw [gammaAbsDevQuantile_def,
    Measure.quantile_le_iff (gammaAbsDevLaw k) (by linarith [hδ.2]) (by linarith [hδ.1]),
    cdf_gammaAbsDevLaw_eq_measureReal hk]
  exact gammaMeasure_abs_sub_one_le_subGammaUpperV hk hδ

/-- Sub-gamma upper bound on `hillDevV k δ`: for `1 ≤ k` and `δ ∈ (0, 1)`,
`hillDevV k δ ≤ subGammaUpperV k (δ / 2)`. -/
theorem hillDevV_le_subGammaUpperV {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    hillDevV k δ ≤ subGammaUpperV k (δ / 2) := by
  rw [hillDevV_def]
  exact gammaAbsDevQuantile_le_subGammaUpperV hk ⟨half_pos hδ.1, by linarith [hδ.2]⟩

/-- Closed-form sub-gamma upper bound `hillDevV k δ ≤ √(2 log(4 / δ) / k) + log(4 / δ) / k` for
`1 ≤ k` and `δ ∈ (0, 1)`. -/
theorem hillDevV_le_sqrt_add_log_four_div {k : ℕ} (hk : 1 ≤ k)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    hillDevV k δ ≤ √(2 * Real.log (4 / δ) / (k : ℝ)) + Real.log (4 / δ) / (k : ℝ) :=
  (hillDevV_le_subGammaUpperV hk hδ).trans_eq
    (by rw [subGammaUpperV_def, show (2 : ℝ) / (δ / 2) = 4 / δ by ring])

/-- Convergence `hillDevV k δ → 0` as `k → ∞` for every `δ ∈ (0, 1)`. -/
theorem tendsto_hillDevV_atTop_zero {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k : ℕ ↦ hillDevV k δ) atTop (𝓝 0) :=
  squeeze_zero' (by filter_upwards [eventually_ge_atTop 1] with k hk using hillDevV_nonneg hk δ)
    (by filter_upwards [eventually_ge_atTop 1] with k hk using hillDevV_le_subGammaUpperV hk hδ)
    (tendsto_subGammaUpperV_atTop_zero (δ / 2))

/-- Existence of an admissible integer sample size `k ≥ 1` with `hillDevV k (δ / gridCard) < 1 / 2`
and `(k : ℝ) ≤ 4 * (1 + √2) ^ 2 * log (4 * gridCard / δ)` for `δ ∈ (0, 1)` and `1 ≤ gridCard`. -/
theorem exists_hillDevV_lt_one_half {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {gridCard : ℕ} (hgrid : 1 ≤ gridCard) :
    ∃ k : ℕ, 1 ≤ k ∧
      (k : ℝ) ≤ 4 * (1 + √2) ^ 2 * Real.log (4 * (gridCard : ℝ) / δ) ∧
      hillDevV k (δ / (gridCard : ℝ)) < 1 / 2 := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hgrid_ge1 : (1 : ℝ) ≤ (gridCard : ℝ) := by exact_mod_cast hgrid
  set L : ℝ := Real.log (4 * (gridCard : ℝ) / δ)
  have hL_gt1 : 1 < L := by
    have h4_lt : 4 < 4 * (gridCard : ℝ) / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (4 * (gridCard : ℝ) / δ) := Real.log_lt_log (Real.exp_pos 1)
          ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4).trans h4_lt)
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set x : ℝ := 4 * (1 + √2) ^ 2 * L
  let k : ℕ := ⌊x⌋₊
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le (by dsimp [x]; positivity)
  have hk_gt : 2 * (1 + √2) ^ 2 * L < (k : ℝ) := by
    have hx_lt := Nat.lt_floor_add_one x; dsimp [x] at hx_lt; nlinarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := by nlinarith
    exact_mod_cast (show 0 < k from Nat.cast_pos.mp (zero_lt_one.trans this))
  refine ⟨k, hk1, hk_le, ?_⟩
  have hle_sg := hillDevV_le_sqrt_add_log_four_div hk1
    ⟨by positivity, (div_le_self hδ0.le hgrid_ge1).trans_lt hδ1⟩
  rw [show Real.log (4 / (δ / (gridCard : ℝ))) = L by
    dsimp [L]; congr 1; field_simp [hδ0.ne', (by positivity : (gridCard : ℝ) ≠ 0)]] at hle_sg
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hdiv1 : L / (k : ℝ) < 1 / (2 * (1 + √2) ^ 2) := by
    rw [div_lt_div_iff₀ hk_pos (by positivity)]; nlinarith
  have hdiv2 : 2 * L / (k : ℝ) < (1 / (1 + √2)) ^ 2 := by
    rw [one_div_pow, div_lt_div_iff₀ hk_pos (by positivity)]; nlinarith
  have hsqrt_lt : √(2 * L / (k : ℝ)) < 1 / (1 + √2) :=
    (Real.sqrt_lt_sqrt (by positivity) hdiv2).trans_eq (Real.sqrt_sq (by positivity))
  have hsum_eq : 1 / (1 + √2) + 1 / (2 * (1 + √2) ^ 2) = 1 / 2 := by
    field_simp [(by positivity : 1 + √2 ≠ 0)]; nlinarith
  linarith

/-- Nonemptiness and explicit logarithmic upper bounds
`sInf {k ≥ 1 | hillDevV k (δ / gridCard) < 1 / 2} ≤ 4 * (1 + √2) ^ 2 * log (4 * gridCard / δ) ≤
36 * log (4 * gridCard / δ)` for `δ ∈ (0, 1)` and `1 ≤ gridCard`. -/
theorem sInf_hillDevV_lt_one_half_le {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {gridCard : ℕ} (hgrid : 1 ≤ gridCard) :
    ({k : ℕ | 1 ≤ k ∧ hillDevV k (δ / (gridCard : ℝ)) < 1 / 2}).Nonempty ∧
      ((sInf {k : ℕ | 1 ≤ k ∧ hillDevV k (δ / (gridCard : ℝ)) < 1 / 2} : ℕ) : ℝ) ≤
        4 * (1 + √2) ^ 2 * Real.log (4 * (gridCard : ℝ) / δ) ∧
      4 * (1 + √2) ^ 2 * Real.log (4 * (gridCard : ℝ) / δ) ≤
        36 * Real.log (4 * (gridCard : ℝ) / δ) := by
  obtain ⟨k, hk1, hk_le, hV⟩ := exists_hillDevV_lt_one_half hδ hgrid
  have hmem : k ∈ {m : ℕ | 1 ≤ m ∧ hillDevV m (δ / (gridCard : ℝ)) < 1 / 2} := ⟨hk1, hV⟩
  have hgrid_ge1 : (1 : ℝ) ≤ (gridCard : ℝ) := by exact_mod_cast hgrid
  have hL_nn : 0 ≤ Real.log (4 * (gridCard : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ.1).mpr (by linarith [hδ.2]))
  have hsqrt2_lt2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨⟨k, hmem⟩, (Nat.cast_le.mpr (Nat.sInf_le hmem)).trans hk_le,
    mul_le_mul_of_nonneg_right (by nlinarith [Real.sqrt_nonneg 2]) hL_nn⟩

end Papers.arxiv_2505_22371
