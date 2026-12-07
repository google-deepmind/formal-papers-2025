module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Jagadeesan, Davide Viviano,
   "Publication Design with Incentives in Mind", arXiv:2504.21156 (v2),
   https://arxiv.org/abs/2504.21156. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2504_21156.AsymmetricCondLoss

/-!
# Linearly Smoothed Cutoff Best Responses and Constrained Conditional Optimality

This module establishes the smoothed-cutoff best-response construction, Lipschitz regularity of
indirect utility, and conditional-loss optimality among rules fixing the utility of type
`gammaStar`:
1. Continuity and `[0, 1]`-valued Borel measurability of `linearlySmoothedCutoff`.
2. Explicit construction of the canonical planner-preferred researcher best-response strategy
   `smoothedCutoffBestResponse` and evaluation of its indirect utility and conditional planner
   loss.
3. Global `c_m`-Lipschitz continuity and `[0, 1 - C_0]` range of `indirectUtility`.
4. Pointwise conditional-loss optimality, indirect-utility uniqueness, zero-bias uniqueness below
   `gammaStar`, and positive-manipulation uniqueness on `(gammaStar, xStar)` for linearly smoothed
   cutoff rules.

## Main declarations

* `Papers.arxiv_2504_21156.continuous_linearlySmoothedCutoff`,
  `Papers.arxiv_2504_21156.isPublicationRule_linearlySmoothedCutoff`:
  continuity and publication-rule validity of `linearlySmoothedCutoff`.
* `Papers.arxiv_2504_21156.smoothedCutoffBestResponse`,
  `Papers.arxiv_2504_21156.smoothedCutoffBestResponse_def`,
  `Papers.arxiv_2504_21156.isPlannerPreferredBestResponse_smoothedCutoff`,
  `Papers.arxiv_2504_21156.manipCondLoss_smoothedCutoff`:
  canonical planner-preferred best response to `linearlySmoothedCutoff` and its conditional loss.
* `Papers.arxiv_2504_21156.indirectUtility_mem_Icc`,
  `Papers.arxiv_2504_21156.manipResearcherPayoff_le_indirectUtility`,
  `Papers.arxiv_2504_21156.manipResearcherPayoff_eq_indirectUtility_iff`,
  `Papers.arxiv_2504_21156.indirectUtility_smoothedCutoff`,
  `Papers.arxiv_2504_21156.indirectUtility_smoothedCutoff_gammaStar`,
  `Papers.arxiv_2504_21156.lipschitzWith_indirectUtility`:
  bounds, optimality characterization, closed-form evaluation, and Lipschitz regularity of
  `indirectUtility`.
* `Papers.arxiv_2504_21156.smoothedCutoff_condLoss_le`,
  `Papers.arxiv_2504_21156.indirectUtility_eq_of_condLoss_eq_smoothedCutoff`,
  `Papers.arxiv_2504_21156.eq_zero_bias_of_condLoss_eq_smoothedCutoff_lt_gammaStar`,
  `Papers.arxiv_2504_21156.eq_optManip_of_condLoss_eq_smoothedCutoff_Ioo`:
  conditional-loss optimality and uniqueness properties of linearly smoothed cutoff rules fixing
  the indirect utility of type `gammaStar`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21156v2`):
  `\label{lem:asymmetrichelplinearsmooth}`,
  `\label{part:asymmetrichelplinearsmoothunique}`.

## Formalization Notes

None beyond the sign and uniqueness notes documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_21156

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private lemma gammaStar_pos_of_pos' {η c_a : ℝ} (hη : 0 < η) (hca : 0 < c_a) (S : ℝ≥0) :
    0 < gammaStar η c_a S := by
  rw [gammaStar_def]; have hrt : 0 < √c_a := Real.sqrt_pos.mpr hca; positivity

private lemma posteriorWeight_pos' {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    0 < posteriorWeight η S := by
  rw [posteriorWeight_def]; positivity

private lemma posteriorWeight_sq_mul_gammaStar_sq' {η c_a : ℝ} (hη : 0 < η) (hca : 0 ≤ c_a)
    (S : ℝ≥0) :
    posteriorWeight η S ^ 2 * gammaStar η c_a S ^ 2 = c_a := by
  have hmul : posteriorWeight η S * gammaStar η c_a S = √c_a := by
    rw [posteriorWeight_def, gammaStar_def]
    have hden : (S : ℝ) ^ 2 + η ^ 2 ≠ 0 := by positivity
    have hη2 : η ^ 2 ≠ 0 := by positivity
    field_simp
  calc posteriorWeight η S ^ 2 * gammaStar η c_a S ^ 2
      = (posteriorWeight η S * gammaStar η c_a S) ^ 2 := by ring
    _ = (√c_a) ^ 2 := by rw [hmul]
    _ = c_a := Real.sq_sqrt hca

private lemma linearlySmoothedCutoff_eq_max_min {xStar k : ℝ} (hk : 0 < k) (x : ℝ) :
    linearlySmoothedCutoff xStar k x = max 0 (min 1 (1 - k * (xStar - |x|))) := by
  rw [linearlySmoothedCutoff_def]
  have hk_ne : k ≠ 0 := hk.ne'
  split_ifs with h1 h2
  · have hle : 1 - k * (xStar - |x|) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left (by linarith : 1 / k ≤ xStar - |x|) hk.le
      field_simp [hk_ne] at this; linarith
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  · push Not at h1
    have hgt0 : 0 < 1 - k * (xStar - |x|) := by
      have := mul_lt_mul_of_pos_left (by linarith : xStar - |x| < 1 / k) hk
      field_simp [hk_ne] at this; linarith
    have hlt1 : 1 - k * (xStar - |x|) < 1 := by
      linarith [mul_pos hk (by linarith : 0 < xStar - |x|)]
    rw [min_eq_right hlt1.le, max_eq_right hgt0.le]
  · push Not at h2
    have hge1 : 1 ≤ 1 - k * (xStar - |x|) := by
      linarith [mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith : xStar - |x| ≤ 0)]
    rw [min_eq_left hge1, max_eq_right zero_le_one]

/-- For `0 < k`, `linearlySmoothedCutoff xStar k` is continuous on `ℝ`. -/
theorem continuous_linearlySmoothedCutoff {xStar k : ℝ} (hk : 0 < k) :
    Continuous (linearlySmoothedCutoff xStar k) := by
  rw [funext (linearlySmoothedCutoff_eq_max_min hk)]; fun_prop

/-- For `0 < k`, `linearlySmoothedCutoff xStar k` is a valid Borel `[0, 1]`-valued publication
rule. -/
theorem isPublicationRule_linearlySmoothedCutoff {xStar k : ℝ} (hk : 0 < k) :
    IsPublicationRule (linearlySmoothedCutoff xStar k) := by
  rw [isPublicationRule_iff]
  refine ⟨(continuous_linearlySmoothedCutoff hk).measurable, fun x ↦ ?_⟩
  rw [linearlySmoothedCutoff_eq_max_min hk]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Canonical planner-preferred researcher best-response strategy to the linearly smoothed cutoff
rule `linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m`. -/
noncomputable def smoothedCutoffBestResponse (η c_a c_m C_0 : ℝ) (S : ℝ≥0)
    (uStar y : ℝ) : Option ℝ :=
  if |y| ≤ gammaStar η c_a S - uStar / c_m then none
  else
    let v := min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S))
    let b := optManipBias η c_a c_m S y v
    some (if 0 ≤ y then b else -b)

/-- Unfolding identity for `smoothedCutoffBestResponse`. -/
theorem smoothedCutoffBestResponse_def (η c_a c_m C_0 : ℝ) (S : ℝ≥0) (uStar y : ℝ) :
    smoothedCutoffBestResponse η c_a c_m C_0 S uStar y =
      if |y| ≤ gammaStar η c_a S - uStar / c_m then none
      else
        let v := min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S))
        let b := optManipBias η c_a c_m S y v
        some (if 0 ≤ y then b else -b) := by rfl

private lemma smoothedCutoff_reparam {η c_a c_m C_0 : ℝ} (hcm : 0 < c_m) (S : ℝ≥0)
    (uStar x : ℝ) :
    linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m x =
      max 0 (min 1 (uStar + C_0 + c_m * (|x| - gammaStar η c_a S))) := by
  rw [linearlySmoothedCutoff_eq_max_min hcm]; congr 2; field_simp [hcm.ne']; ring

private lemma min_sub_const_eq {C_0 a : ℝ} :
    min 1 (a + C_0) - C_0 = min (1 - C_0) a := by
  rcases le_or_gt (a + C_0) 1 with h | h
  · rw [min_eq_right h, min_eq_right (by linarith)]; ring
  · rw [min_eq_left h.le, min_eq_left (by linarith)]

private lemma smoothedCutoff_payoff_upper (η c_a : ℝ) {c_m : ℝ} (hcm : 0 < c_m)
    {C_0 : ℝ} (hC0 : 0 ≤ C_0) (S : ℝ≥0) (uStar y : ℝ) (d : Option ℝ) :
    manipResearcherPayoff c_m C_0
      (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m) y d ≤
      max 0 (min (1 - C_0) (uStar + c_m * (|y| - gammaStar η c_a S))) := by
  cases d with
  | none => simp
  | some β =>
    simp only [manipResearcherPayoff_some, smoothedCutoff_reparam hcm S uStar (y + β)]
    set W := min 1 (uStar + C_0 + c_m * (|y + β| - gammaStar η c_a S))
    rcases le_or_gt W 0 with hW | hW
    · rw [max_eq_left hW]
      exact (by nlinarith [abs_nonneg β] : 0 - (c_m * |β| + C_0) ≤ 0).trans (le_max_left _ _)
    · rw [max_eq_right hW.le]
      refine le_trans (le_min ?_ ?_) (le_max_right _ _)
      · have hW1 : W ≤ 1 := min_le_left _ _; nlinarith [abs_nonneg β]
      · have hW2 : W ≤ uStar + C_0 + c_m * (|y + β| - gammaStar η c_a S) := min_le_right _ _
        nlinarith [abs_add_le y β]

private lemma smoothedCutoff_eval_at_bestResponse {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) {y uStar : ℝ}
    (hy : gammaStar η c_a S - uStar / c_m < |y|) :
    let p₀ := linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m
    let v := min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S))
    let b := optManipBias η c_a c_m S y v
    let β₀ := if 0 ≤ y then b else -b
    v ∈ Set.Icc 0 1 ∧ p₀ (y + β₀) = optManipPubProb η c_a c_m S y v ∧
      manipResearcherPayoff c_m C_0 p₀ y (some β₀) =
        min (1 - C_0) (uStar + c_m * (|y| - gammaStar η c_a S)) ∧
      manipCondLoss η c_a S p₀ y (some β₀) =
        condLossStar η c_a c_m S y v +
          posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2 := by
  rw [inManipSetting_def] at hset
  rcases hset with ⟨hη, hca, hcm, hC0, _⟩
  intro p₀ v b β₀
  have hu_pos : 0 < uStar + c_m * (|y| - gammaStar η c_a S) := by
    have := mul_lt_mul_of_pos_left (by linarith : -(uStar / c_m) < |y| - gammaStar η c_a S) hcm
    field_simp [hcm.ne'] at this; linarith
  have hv_icc : v ∈ Set.Icc 0 1 := ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
  obtain ⟨hp_mem, hfeas2, hb_nonneg, hach⟩ := optManip_mem_and_achieves hη hca hcm S y hv_icc
  have habs_β₀ : |β₀| = b := by
    change 0 ≤ b at hb_nonneg
    simp only [β₀]; split_ifs <;> simp [abs_of_nonneg hb_nonneg]
  have habs_sum : |y + β₀| = |y| + b := by
    simp only [β₀]; split_ifs with hy0
    · rw [abs_of_nonneg hy0, abs_of_nonneg (by linarith)]
    · push Not at hy0; rw [abs_of_neg hy0, abs_of_neg (by linarith)]; ring
  have hp₀_eq : p₀ (y + β₀) = optManipPubProb η c_a c_m S y v := by
    simp only [p₀, smoothedCutoff_reparam hcm S uStar (y + β₀), habs_sum]
    have hcb : c_m * b = optManipPubProb η c_a c_m S y v - v := by
      simp only [b, optManipBias_def]; field_simp [hcm.ne']
    rcases le_or_gt (uStar + C_0 + c_m * (|y| - gammaStar η c_a S)) 1 with hle1 | hgt1
    · have hv_eq : v = uStar + C_0 + c_m * (|y| - gammaStar η c_a S) := min_eq_right hle1
      have harg : uStar + C_0 + c_m * (|y| + b - gammaStar η c_a S) =
          optManipPubProb η c_a c_m S y v := by linarith
      rw [harg, min_eq_right hp_mem.2, max_eq_right hp_mem.1]
    · have hv_eq : v = 1 := min_eq_left hgt1.le
      have hopt_gt : v ≤ optManipPubProb η c_a c_m S y v := by
        rw [optManipPubProb_def]; split_ifs with hle
        · exact le_rfl
        · refine le_min hv_icc.2 ?_
          have hγ0 : 0 < gammaStar η c_a S := gammaStar_pos_of_pos' hη hca S
          have hD : 0 ≤ y ^ 2 - gammaStar η c_a S ^ 2 := by nlinarith [sq_abs y, not_le.mp hle]
          have hrad : v ≤ √(v ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - gammaStar η c_a S ^ 2)) :=
            calc v = √(v ^ 2) := (Real.sqrt_sq hv_icc.1).symm
              _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (by positivity) hD))
          linarith
      have hp_one : optManipPubProb η c_a c_m S y v = 1 := le_antisymm hp_mem.2 (hv_eq ▸ hopt_gt)
      have hb_zero : b = 0 := by
        dsimp only [b]; rw [optManipBias_def, hp_one, hv_eq, sub_self, zero_div]
      rw [hb_zero, add_zero, hp_one, min_eq_left hgt1.le, max_eq_right zero_le_one]
  refine ⟨hv_icc, hp₀_eq, ?_, ?_⟩
  · simp only [manipResearcherPayoff_some, hp₀_eq, habs_β₀]
    have : optManipPubProb η c_a c_m S y v - c_m * b = v := by
      simpa [abs_of_nonneg hb_nonneg] using hfeas2
    have hv_sub : v - C_0 = min (1 - C_0) (uStar + c_m * (|y| - gammaStar η c_a S)) := by
      simp only [v, show uStar + C_0 + c_m * (|y| - gammaStar η c_a S) =
        uStar + c_m * (|y| - gammaStar η c_a S) + C_0 by ring]
      exact min_sub_const_eq
    linarith
  · have hβ_sq : β₀ ^ 2 = b ^ 2 := by rw [← sq_abs β₀, habs_β₀]
    simp only [manipCondLoss_some, hp₀_eq, hβ_sq]; linarith [hach]

private lemma smoothedCutoff_bestResponse_max {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) (uStar y : ℝ) (d : Option ℝ) :
    manipResearcherPayoff c_m C_0
        (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m) y d ≤
      manipResearcherPayoff c_m C_0
        (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m) y
        (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨_, _, hcm, hC0, _⟩
  have hup := smoothedCutoff_payoff_upper η c_a hcm hC0 S uStar y d
  by_cases hy : |y| ≤ gammaStar η c_a S - uStar / c_m
  · have hσ_none : smoothedCutoffBestResponse η c_a c_m C_0 S uStar y = none := by
      simp [smoothedCutoffBestResponse_def, hy]
    have hu_le : uStar + c_m * (|y| - gammaStar η c_a S) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left (by linarith : |y| - gammaStar η c_a S ≤ -(uStar / c_m))
        hcm.le
      field_simp [hcm.ne'] at this; linarith
    rw [hσ_none, manipResearcherPayoff_none]
    exact hup.trans (max_le le_rfl ((min_le_right _ _).trans hu_le))
  · push Not at hy
    obtain ⟨_, _, hpay, _⟩ := smoothedCutoff_eval_at_bestResponse hset S hy
    have hu_pos : 0 < uStar + c_m * (|y| - gammaStar η c_a S) := by
      have := mul_lt_mul_of_pos_left (by linarith : -(uStar / c_m) < |y| - gammaStar η c_a S) hcm
      field_simp [hcm.ne'] at this; linarith
    rw [max_eq_right (le_min (by linarith) hu_pos.le)] at hup
    have hσ_some : smoothedCutoffBestResponse η c_a c_m C_0 S uStar y = some
        (if 0 ≤ y then optManipBias η c_a c_m S y
            (min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S)))
          else -optManipBias η c_a c_m S y
            (min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S)))) := by
      rw [smoothedCutoffBestResponse_def, ite_eq_right (not_le.mpr hy)]
    rw [hσ_some]; exact hup.trans hpay.symm.le

/-- Under `InManipSetting η c_a c_m C_0` and `uStar ∈ [0, 1 - C_0]`,
`smoothedCutoffBestResponse` is a planner-preferred researcher best response to
`linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m` (pointwise for all
`y : ℝ`). -/
theorem isPlannerPreferredBestResponse_smoothedCutoff {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) {uStar : ℝ}
    (hu : uStar ∈ Set.Icc 0 (1 - C_0)) :
    IsPlannerPreferredBestResponse η c_a c_m C_0 S
      (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m)
      (smoothedCutoffBestResponse η c_a c_m C_0 S uStar) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, hC1⟩
  rw [isPlannerPreferredBestResponse_def]
  set p₀ := linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m
  set σ₀ := smoothedCutoffBestResponse η c_a c_m C_0 S uStar
  refine ⟨?_, Filter.Eventually.of_forall (smoothedCutoff_bestResponse_max hset S uStar),
    Filter.Eventually.of_forall fun y d hpay_ge ↦ ?_⟩
  · let vFun : ℝ → ℝ := fun y ↦ min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S))
    have hv_meas : Measurable vFun := by fun_prop
    let pFun : ℝ → ℝ := fun y ↦ optManipPubProb η c_a c_m S y (vFun y)
    have hp_meas : Measurable pFun := by
      have hp_eq : pFun = fun y ↦
          if y ∈ {y : ℝ | |y| ≤ gammaStar η c_a S} then vFun y
          else min 1 ((2 * vFun y + √(vFun y ^ 2 + 3 * c_m ^ 2 *
            (y ^ 2 - gammaStar η c_a S ^ 2))) / 3) :=
        funext fun y ↦ optManipPubProb_def η c_a c_m S y (vFun y)
      rw [hp_eq]
      refine Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet hv_meas ?_
      exact measurable_const.min (((hv_meas.const_mul 2).add
        (((hv_meas.pow_const 2).add
          (((measurable_id.pow_const 2).sub measurable_const).const_mul _)).sqrt)).div_const 3)
    let bFun : ℝ → ℝ := fun y ↦ (pFun y - vFun y) / c_m
    have hb_meas : Measurable bFun := (hp_meas.sub hv_meas).div_const c_m
    let βFun : ℝ → ℝ := fun y ↦ if y ∈ Set.Ici (0 : ℝ) then bFun y else -bFun y
    have hβ_meas : Measurable βFun := Measurable.ite measurableSet_Ici hb_meas hb_meas.neg
    have hσ_eq : σ₀ = fun y ↦
        if y ∈ {y : ℝ | |y| ≤ gammaStar η c_a S - uStar / c_m} then none else some (βFun y) := by
      ext y; simp [σ₀, smoothedCutoffBestResponse_def, βFun, bFun, pFun, vFun, optManipBias_def]
    rw [hσ_eq]
    exact Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
      measurable_const (Option.measurable_some.comp hβ_meas)
  · by_cases hy : |y| ≤ gammaStar η c_a S - uStar / c_m
    · have hσ_none : σ₀ y = none := by simp [σ₀, smoothedCutoffBestResponse_def, hy]
      rw [hσ_none]
      cases d with
      | none => exact le_rfl
      | some β =>
        simp only [manipCondLoss_none, manipCondLoss_some]
        have hγ_le : |y| ≤ gammaStar η c_a S := hy.trans (sub_le_self _ (div_nonneg hu.1 hcm.le))
        have hca_eq := posteriorWeight_sq_mul_gammaStar_sq' hη hca.le S
        have hγ_pos : 0 ≤ gammaStar η c_a S := (gammaStar_pos_of_pos' hη hca S).le
        have hsq : y ^ 2 ≤ gammaStar η c_a S ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
        have hcoef : 0 ≤ posteriorWeight η S ^ 2 * (β ^ 2 - y ^ 2) + c_a := by
          nlinarith [sq_nonneg β, sq_nonneg (posteriorWeight η S)]
        have hp_nonneg : 0 ≤ p₀ (y + β) :=
          ((isPublicationRule_iff.mp (isPublicationRule_linearlySmoothedCutoff hcm)).2 (y + β)).1
        linarith [mul_nonneg hcoef hp_nonneg]
    · push Not at hy
      have hσ_some : σ₀ y = some (if 0 ≤ y then optManipBias η c_a c_m S y
          (min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S)))
        else -optManipBias η c_a c_m S y
          (min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S)))) := by
        dsimp only [σ₀]; rw [smoothedCutoffBestResponse_def, ite_eq_right (not_le.mpr hy)]
      rw [hσ_some] at hpay_ge ⊢
      obtain ⟨_, _, hpay₀, hloss₀⟩ := smoothedCutoff_eval_at_bestResponse hset S hy
      have hu_pos : 0 < uStar + c_m * (|y| - gammaStar η c_a S) := by
        have := mul_lt_mul_of_pos_left (by linarith : -(uStar / c_m) < |y| - gammaStar η c_a S) hcm
        field_simp [hcm.ne'] at this; linarith
      have hpay_pos : 0 < min (1 - C_0) (uStar + c_m * (|y| - gammaStar η c_a S)) :=
        lt_min (by linarith) hu_pos
      cases d with
      | none => rw [hpay₀, manipResearcherPayoff_none] at hpay_ge; linarith
      | some β =>
        have hup := smoothedCutoff_payoff_upper η c_a hcm hC0 S uStar y (some β)
        rw [max_eq_right hpay_pos.le] at hup
        have hpay_eq : manipResearcherPayoff c_m C_0 p₀ y (some β) =
            min (1 - C_0) (uStar + c_m * (|y| - gammaStar η c_a S)) :=
          le_antisymm hup (hpay₀ ▸ hpay_ge)
        set v := min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S))
        have hv_sub : v - C_0 = min (1 - C_0) (uStar + c_m * (|y| - gammaStar η c_a S)) := by
          simp only [v, show uStar + C_0 + c_m * (|y| - gammaStar η c_a S) =
            uStar + c_m * (|y| - gammaStar η c_a S) + C_0 by ring]
          exact min_sub_const_eq
        have hp₀_rule := isPublicationRule_iff.mp
          (isPublicationRule_linearlySmoothedCutoff
            (xStar := gammaStar η c_a S + (1 - C_0 - uStar) / c_m) hcm)
        have hcs := condLossStar_le_of_mem (η := η) hca (c_m := c_m) S (y := y) (v := v)
          (pb := (p₀ (y + β), β)) (hp₀_rule.2 (y + β))
          (by simp only [manipResearcherPayoff_some] at hpay_eq; linarith)
        rw [hloss₀, manipCondLoss_some]; linarith

/-- Exact conditional planner loss under `linearlySmoothedCutoff` and `smoothedCutoffBestResponse`
for all `y : ℝ`. -/
theorem manipCondLoss_smoothedCutoff {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) (uStar y : ℝ) :
    manipCondLoss η c_a S
      (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m) y
      (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y) =
      (if |y| ≤ gammaStar η c_a S - uStar / c_m then 0
        else condLossStar η c_a c_m S y
          (min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S)))) +
        posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2 := by
  by_cases hy : |y| ≤ gammaStar η c_a S - uStar / c_m
  · simp [smoothedCutoffBestResponse_def, hy]
  · rw [smoothedCutoffBestResponse_def, ite_eq_right hy, ite_eq_right hy]
    exact (smoothedCutoff_eval_at_bestResponse hset S (not_le.mp hy)).2.2.2

private lemma bddAbove_researcherPayoff_range {c_m C_0 : ℝ} (hcm : 0 < c_m)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) (y : ℝ) :
    BddAbove (Set.range fun β : ℝ ↦ p (y + β) - (c_m * |β| + C_0)) := by
  refine ⟨1 - C_0, ?_⟩
  rintro _ ⟨β, rfl⟩
  have hp1 : p (y + β) ≤ 1 := ((isPublicationRule_iff.mp hp).2 (y + β)).2
  nlinarith [abs_nonneg β]

/-- For any publication rule `p` with `0 < c_m` and `C_0 < 1`, `indirectUtility c_m C_0 p y` lies
in `[0, 1 - C_0]`. -/
theorem indirectUtility_mem_Icc {c_m C_0 : ℝ} (hcm : 0 < c_m) (hC1 : C_0 < 1)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) (y : ℝ) :
    indirectUtility c_m C_0 p y ∈ Set.Icc 0 (1 - C_0) := by
  rw [indirectUtility_def]
  refine ⟨le_max_left _ _, max_le (by linarith) (ciSup_le fun β ↦ ?_)⟩
  have hp1 : p (y + β) ≤ 1 := ((isPublicationRule_iff.mp hp).2 (y + β)).2
  nlinarith [abs_nonneg β]

/-- Every researcher action `d : Option ℝ` yields payoff at most `indirectUtility c_m C_0 p y`. -/
theorem manipResearcherPayoff_le_indirectUtility {c_m C_0 : ℝ} (hcm : 0 < c_m)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) (y : ℝ) (d : Option ℝ) :
    manipResearcherPayoff c_m C_0 p y d ≤ indirectUtility c_m C_0 p y := by
  rw [indirectUtility_def]
  cases d with
  | none => simp
  | some β =>
    rw [manipResearcherPayoff_some]
    exact (le_ciSup (bddAbove_researcherPayoff_range hcm hp y) β).trans (le_max_right _ _)

/-- A researcher choice `d` maximizes `manipResearcherPayoff c_m C_0 p y` if and only if its payoff
equals `indirectUtility c_m C_0 p y`. -/
theorem manipResearcherPayoff_eq_indirectUtility_iff {c_m C_0 : ℝ} (hcm : 0 < c_m)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) (y : ℝ) (d : Option ℝ) :
    manipResearcherPayoff c_m C_0 p y d = indirectUtility c_m C_0 p y ↔
      ∀ d', manipResearcherPayoff c_m C_0 p y d' ≤ manipResearcherPayoff c_m C_0 p y d := by
  constructor
  · intro heq d'; rw [heq]; exact manipResearcherPayoff_le_indirectUtility hcm hp y d'
  · intro hmax
    apply le_antisymm (manipResearcherPayoff_le_indirectUtility hcm hp y d)
    rw [indirectUtility_def]
    refine max_le (by simpa using hmax none) (ciSup_le fun β ↦ ?_)
    simpa [manipResearcherPayoff_some] using hmax (some β)

/-- Closed-form indirect utility under `linearlySmoothedCutoff` for all `y : ℝ`. -/
theorem indirectUtility_smoothedCutoff {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) (uStar y : ℝ) :
    indirectUtility c_m C_0
      (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m) y =
      max 0 (min (1 - C_0) (uStar + c_m * (|y| - gammaStar η c_a S))) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨_, _, hcm, _, _⟩
  set p₀ := linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m
  set σ₀ := smoothedCutoffBestResponse η c_a c_m C_0 S uStar
  have hp₀ : IsPublicationRule p₀ := isPublicationRule_linearlySmoothedCutoff hcm
  rw [← (manipResearcherPayoff_eq_indirectUtility_iff hcm hp₀ y (σ₀ y)).mpr
    (smoothedCutoff_bestResponse_max hset S uStar y)]
  by_cases hy : |y| ≤ gammaStar η c_a S - uStar / c_m
  · have hσ_none : σ₀ y = none := by simp [σ₀, smoothedCutoffBestResponse_def, hy]
    have hu_le : uStar + c_m * (|y| - gammaStar η c_a S) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left (by linarith : |y| - gammaStar η c_a S ≤ -(uStar / c_m))
        hcm.le
      field_simp [hcm.ne'] at this; linarith
    rw [hσ_none, manipResearcherPayoff_none]
    exact (max_eq_left ((min_le_right _ _).trans hu_le)).symm
  · push Not at hy
    obtain ⟨_, _, hpay, _⟩ := smoothedCutoff_eval_at_bestResponse hset S hy
    have hu_pos : 0 < uStar + c_m * (|y| - gammaStar η c_a S) := by
      have := mul_lt_mul_of_pos_left (by linarith : -(uStar / c_m) < |y| - gammaStar η c_a S) hcm
      field_simp [hcm.ne'] at this; linarith
    have hσ_some : σ₀ y = some (if 0 ≤ y then optManipBias η c_a c_m S y
        (min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S)))
      else -optManipBias η c_a c_m S y
        (min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S)))) := by
      dsimp only [σ₀]; rw [smoothedCutoffBestResponse_def, ite_eq_right (not_le.mpr hy)]
    rw [hσ_some, hpay, max_eq_right (le_min (by linarith) hu_pos.le)]

/-- The linearly smoothed cutoff rule with cutoff `gammaStar η c_a S + (1 - C_0 - uStar) / c_m`
delivers indirect utility `uStar` to researcher type `gammaStar η c_a S`. -/
theorem indirectUtility_smoothedCutoff_gammaStar {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) {uStar : ℝ}
    (hu : uStar ∈ Set.Icc 0 (1 - C_0)) :
    indirectUtility c_m C_0
      (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m)
      (gammaStar η c_a S) = uStar := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rw [indirectUtility_smoothedCutoff hset S uStar,
    abs_of_pos (gammaStar_pos_of_pos' hset'.1 hset'.2.1 S), sub_self, mul_zero, add_zero,
    min_eq_right hu.2, max_eq_right hu.1]

/-- For any publication rule `p` and `0 < c_m`, `indirectUtility c_m C_0 p` is `c_m`-Lipschitz. -/
theorem lipschitzWith_indirectUtility {c_m C_0 : ℝ} (hcm : 0 < c_m)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) :
    LipschitzWith (Real.toNNReal c_m) (indirectUtility c_m C_0 p) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  simp only [Real.dist_eq, Real.coe_toNNReal c_m hcm.le]
  have hbound : ∀ a b : ℝ,
      indirectUtility c_m C_0 p a - indirectUtility c_m C_0 p b ≤ c_m * |a - b| := by
    intro a b
    have h0 : 0 ≤ indirectUtility c_m C_0 p b := by rw [indirectUtility_def]; exact le_max_left _ _
    have hle : indirectUtility c_m C_0 p a ≤ indirectUtility c_m C_0 p b + c_m * |a - b| := by
      rw [indirectUtility_def]
      refine max_le (by positivity) (ciSup_le fun β ↦ ?_)
      let β' := β + (a - b)
      have htri : |β'| ≤ |β| + |a - b| := abs_add_le β (a - b)
      have hpay : p (b + β') - (c_m * |β'| + C_0) ≤ indirectUtility c_m C_0 p b := by
        simpa [manipResearcherPayoff_some] using
          manipResearcherPayoff_le_indirectUtility (C_0 := C_0) hcm hp b (some β')
      rw [show a + β = b + β' by simp [β']; ring]
      nlinarith
    linarith
  rw [abs_le]
  exact ⟨by have := hbound y₂ y₁; rw [abs_sub_comm] at this; linarith, hbound y₁ y₂⟩

/-- Constrained pointwise conditional-loss optimality of `linearlySmoothedCutoff` among all
publication rules delivering indirect utility `uStar` to type `gammaStar η c_a S`: for every type
`y > 0` and any researcher-optimal choice `d : Option ℝ`, `(p₀, σ₀ y)` achieves conditional loss at
most that of `(p, d)`. -/
theorem smoothedCutoff_condLoss_le {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) {uStar : ℝ}
    (hu_eq : indirectUtility c_m C_0 p (gammaStar η c_a S) = uStar)
    {y : ℝ} (hy_pos : 0 < y) {d : Option ℝ}
    (hd : manipResearcherPayoff c_m C_0 p y d = indirectUtility c_m C_0 p y) :
    manipCondLoss η c_a S
      (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m) y
      (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y) ≤
      manipCondLoss η c_a S p y d ∧
      (manipCondLoss η c_a S p y d =
        manipCondLoss η c_a S
          (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m) y
          (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y) →
        indirectUtility c_m C_0 p y =
          indirectUtility c_m C_0
            (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m) y) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, hC1⟩
  set γ := gammaStar η c_a S
  have hγ_pos : 0 < γ := gammaStar_pos_of_pos' hη hca S
  have hu : uStar ∈ Set.Icc 0 (1 - C_0) := hu_eq ▸ indirectUtility_mem_Icc hcm hC1 hp γ
  have habs_y : |y| = y := abs_of_pos hy_pos
  set u := indirectUtility c_m C_0 p y
  have hu_y_mem : u ∈ Set.Icc 0 (1 - C_0) := indirectUtility_mem_Icc hcm hC1 hp y
  have hlip : |u - uStar| ≤ c_m * |y - γ| := by
    have hL := lipschitzWith_indirectUtility (C_0 := C_0) hcm hp
    rw [lipschitzWith_iff_dist_le_mul] at hL
    simpa [u, hu_eq, Real.dist_eq, Real.coe_toNNReal c_m hcm.le] using hL y γ
  rw [manipCondLoss_smoothedCutoff hset S uStar y, indirectUtility_smoothedCutoff hset S uStar y,
    habs_y]
  rcases lt_trichotomy y γ with hy_lt | rfl | hy_gt
  · rcases le_or_gt y (γ - uStar / c_m) with hy_cut | hy_cut
    · have hu0_eq : max 0 (min (1 - C_0) (uStar + c_m * (y - γ))) = 0 := by
        have := mul_le_mul_of_nonneg_left (by linarith : y - γ ≤ -(uStar / c_m)) hcm.le
        field_simp [hcm.ne'] at this
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
      rw [ite_eq_left hy_cut, hu0_eq, zero_add]
      cases d with
      | none =>
        simp only [manipResearcherPayoff_none] at hd
        simp only [manipCondLoss_none]
        exact ⟨le_rfl, fun _ ↦ hd.symm⟩
      | some β =>
        simp only [manipResearcherPayoff_some] at hd
        have hv_mem : u + C_0 ∈ Set.Icc 0 1 := ⟨by linarith [hu_y_mem.1], by linarith [hu_y_mem.2]⟩
        have h1 := condLossStar_le_of_mem (η := η) hca (c_m := c_m) S (pb := (p (y + β), β))
          ((isPublicationRule_iff.mp hp).2 (y + β)) (by linarith) (y := y) (v := u + C_0)
        have h2 := condLossStar_eq_of_le hη hca hcm S (by rw [habs_y]; exact hy_lt.le) hv_mem
        have hca_eq := posteriorWeight_sq_mul_gammaStar_sq' hη hca.le S
        have hw_pos : 0 < posteriorWeight η S ^ 2 := sq_pos_of_pos (posteriorWeight_pos' hη S)
        have hsq : y ^ 2 < gammaStar η c_a S ^ 2 := by nlinarith [hy_pos, hy_lt]
        have hcoef_pos : 0 < c_a - posteriorWeight η S ^ 2 * y ^ 2 := by nlinarith
        simp only [manipCondLoss_some]
        refine ⟨by nlinarith [hv_mem.1], fun heq ↦ ?_⟩
        have hv_zero : u + C_0 = 0 := by nlinarith [hv_mem.1]
        linarith [hu_y_mem.1]
    · have hy_not : ¬ y ≤ γ - uStar / c_m := not_le.mpr hy_cut
      rw [ite_eq_right hy_not]
      have hu0_pos : 0 < uStar + c_m * (y - γ) := by
        have := mul_lt_mul_of_pos_left (by linarith : -(uStar / c_m) < y - γ) hcm
        field_simp [hcm.ne'] at this; linarith
      have hu0_le : uStar + c_m * (y - γ) ≤ 1 - C_0 := by nlinarith [hu.2]
      rw [min_eq_right hu0_le, max_eq_right hu0_pos.le]
      have hu_ge : uStar + c_m * (y - γ) ≤ u := by
        rw [abs_of_neg (by linarith : y - γ < 0)] at hlip
        linarith [(abs_le.mp hlip).1]
      have hu_pos : 0 < u := hu0_pos.trans_le hu_ge
      cases d with
      | none => simp only [manipResearcherPayoff_none] at hd; linarith
      | some β =>
        simp only [manipResearcherPayoff_some] at hd
        set v₀ := min 1 (uStar + C_0 + c_m * (y - γ))
        have hv₀_eq : v₀ = uStar + C_0 + c_m * (y - γ) := min_eq_right (by linarith)
        have hv₀_mem : v₀ ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
        have hv_mem : u + C_0 ∈ Set.Icc 0 1 := ⟨by linarith, by linarith [hu_y_mem.2]⟩
        have h1 := condLossStar_le_of_mem (η := η) hca (c_m := c_m) S (pb := (p (y + β), β))
          ((isPublicationRule_iff.mp hp).2 (y + β)) (by linarith) (y := y) (v := u + C_0)
        have hmono := strictMonoOn_condLossStar_of_lt hη hca hcm S
          (y := y) (by rw [habs_y]; exact hy_lt)
        have hle_v : v₀ ≤ u + C_0 := by linarith
        have hcond_le := hmono.monotoneOn hv₀_mem hv_mem hle_v
        simp only [manipCondLoss_some]
        refine ⟨by linarith, fun heq ↦ ?_⟩
        by_contra hne
        have hlt_v : v₀ < u + C_0 := lt_of_le_of_ne hle_v (fun h ↦ hne (by linarith))
        exact absurd (hmono hv₀_mem hv_mem hlt_v) (by linarith)
  · have hu_same : u = max 0 (min (1 - C_0) (uStar + c_m * (γ - γ))) := by
      rw [sub_self, mul_zero, add_zero, min_eq_right hu.2, max_eq_right hu.1]; exact hu_eq
    refine ⟨?_, fun _ ↦ hu_same⟩
    have hzero_star : (if γ ≤ γ - uStar / c_m then 0
        else condLossStar η c_a c_m S γ (min 1 (uStar + C_0 + c_m * (γ - γ)))) = 0 := by
      split_ifs
      · rfl
      · exact condLossStar_eq_zero_of_eq hη hca hcm S (abs_of_pos hγ_pos)
          ⟨le_min zero_le_one (by linarith [hu.1]), min_le_left _ _⟩
    rw [hzero_star, zero_add]
    cases d with
    | none => simp
    | some β =>
      simp only [manipCondLoss_some]
      have hca_eq := posteriorWeight_sq_mul_gammaStar_sq' hη hca.le S
      have hp_nonneg : 0 ≤ p (γ + β) := ((isPublicationRule_iff.mp hp).2 (γ + β)).1
      have hcoef : 0 ≤ posteriorWeight η S ^ 2 * (β ^ 2 - γ ^ 2) + c_a := by
        change 0 ≤ posteriorWeight η S ^ 2 * (β ^ 2 - gammaStar η c_a S ^ 2) + c_a
        nlinarith [sq_nonneg β, sq_nonneg (posteriorWeight η S)]
      linarith [mul_nonneg hcoef hp_nonneg]
  · have hy_cut : ¬ y ≤ γ - uStar / c_m := by
      have : 0 ≤ uStar / c_m := div_nonneg hu.1 hcm.le; linarith
    rw [ite_eq_right hy_cut]
    have hu0_pos : 0 < min (1 - C_0) (uStar + c_m * (y - γ)) :=
      lt_min (by linarith) (by nlinarith [hu.1])
    rw [max_eq_right hu0_pos.le]
    have hu_le : u ≤ min (1 - C_0) (uStar + c_m * (y - γ)) := by
      refine le_min hu_y_mem.2 ?_
      rw [abs_of_pos (by linarith : 0 < y - γ)] at hlip
      linarith [(abs_le.mp hlip).2]
    set v₀ := min 1 (uStar + C_0 + c_m * (y - γ))
    have hv₀_sub : v₀ - C_0 = min (1 - C_0) (uStar + c_m * (y - γ)) := by
      simp only [v₀, show uStar + C_0 + c_m * (y - γ) =
        uStar + c_m * (y - γ) + C_0 by ring]
      exact min_sub_const_eq
    have hv₀_pos : 0 < v₀ := by linarith
    have hv₀_mem : v₀ ∈ Set.Icc 0 1 := ⟨hv₀_pos.le, min_le_left _ _⟩
    cases d with
    | none =>
      simp only [manipResearcherPayoff_none] at hd
      have hneg := condLossStar_neg_of_gt hη hca hcm S
        (y := y) (v := v₀) (by rw [habs_y]; exact hy_gt) ⟨hv₀_pos, hv₀_mem.2⟩
      simp only [manipCondLoss_none]
      exact ⟨by linarith, fun heq ↦ by linarith⟩
    | some β =>
      simp only [manipResearcherPayoff_some] at hd
      have hv_mem : u + C_0 ∈ Set.Icc 0 1 := ⟨by linarith [hu_y_mem.1], by linarith [hu_y_mem.2]⟩
      have h1 := condLossStar_le_of_mem (η := η) hca (c_m := c_m) S (pb := (p (y + β), β))
        ((isPublicationRule_iff.mp hp).2 (y + β)) (by linarith) (y := y) (v := u + C_0)
      have hanti := strictAntiOn_condLossStar_of_gt hη hca hcm S
        (y := y) (by rw [habs_y]; exact hy_gt)
      have hle_v : u + C_0 ≤ v₀ := by linarith
      have hcond_le := hanti.antitoneOn hv_mem hv₀_mem hle_v
      simp only [manipCondLoss_some]
      refine ⟨by linarith, fun heq ↦ ?_⟩
      by_contra hne
      have hlt_v : u + C_0 < v₀ := lt_of_le_of_ne hle_v (fun h ↦ hne (by linarith))
      exact absurd (hanti hv_mem hv₀_mem hlt_v) (by linarith)

/-- Indirect-utility uniqueness corollary: any publication rule delivering indirect utility `uStar`
to type `gammaStar` that achieves the minimum conditional planner loss at `y > 0` provides type `y`
the same indirect utility as `linearlySmoothedCutoff`. -/
theorem indirectUtility_eq_of_condLoss_eq_smoothedCutoff {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) {uStar : ℝ}
    (hu_eq : indirectUtility c_m C_0 p (gammaStar η c_a S) = uStar)
    {y : ℝ} (hy_pos : 0 < y) {d : Option ℝ}
    (hd : manipResearcherPayoff c_m C_0 p y d = indirectUtility c_m C_0 p y)
    (hloss_eq : manipCondLoss η c_a S p y d =
      manipCondLoss η c_a S
        (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m) y
        (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y)) :
    indirectUtility c_m C_0 p y =
      indirectUtility c_m C_0
        (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m) y :=
  (smoothedCutoff_condLoss_le hset S hp hu_eq hy_pos hd).2 hloss_eq

/-- Equilibrium choice and publication-probability uniqueness on
`(max 0 (gammaStar - uStar / c_m), gammaStar)`: any researcher-optimal choice `d` achieving the
smoothed-cutoff conditional loss has zero manipulation (`d = some 0`) and
`p y = uStar + C_0 + c_m * (y - gammaStar η c_a S)`. -/
theorem eq_zero_bias_of_condLoss_eq_smoothedCutoff_lt_gammaStar {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) {uStar : ℝ}
    (hu_eq : indirectUtility c_m C_0 p (gammaStar η c_a S) = uStar)
    {y : ℝ} (hy : y ∈ Set.Ioo (max 0 (gammaStar η c_a S - uStar / c_m)) (gammaStar η c_a S))
    {d : Option ℝ}
    (hd : manipResearcherPayoff c_m C_0 p y d = indirectUtility c_m C_0 p y)
    (hloss_eq : manipCondLoss η c_a S p y d =
      manipCondLoss η c_a S
        (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m) y
        (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y)) :
    d = some 0 ∧ p y = uStar + C_0 + c_m * (y - gammaStar η c_a S) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, hC1⟩
  have hy_pos : 0 < y := (le_max_left _ _).trans_lt hy.1
  have hy_cut : ¬ y ≤ gammaStar η c_a S - uStar / c_m :=
    not_le.mpr ((le_max_right _ _).trans_lt hy.1)
  have hu : uStar ∈ Set.Icc 0 (1 - C_0) :=
    hu_eq ▸ indirectUtility_mem_Icc hcm hC1 hp (gammaStar η c_a S)
  have hu_eq_y :=
    indirectUtility_eq_of_condLoss_eq_smoothedCutoff hset S hp hu_eq hy_pos hd hloss_eq
  rw [indirectUtility_smoothedCutoff hset S uStar y, abs_of_pos hy_pos] at hu_eq_y
  have hu0_pos : 0 < uStar + c_m * (y - gammaStar η c_a S) := by
    have := mul_lt_mul_of_pos_left
      (by linarith [not_le.mp hy_cut] : -(uStar / c_m) < y - gammaStar η c_a S) hcm
    field_simp [hcm.ne'] at this; linarith
  have hu0_le : uStar + c_m * (y - gammaStar η c_a S) ≤ 1 - C_0 := by nlinarith [hu.2, hy.2]
  rw [min_eq_right hu0_le, max_eq_right hu0_pos.le] at hu_eq_y
  cases d with
  | none => rw [manipResearcherPayoff_none, hu_eq_y] at hd; linarith
  | some β =>
    rw [manipResearcherPayoff_some, hu_eq_y] at hd
    set v := uStar + C_0 + c_m * (y - gammaStar η c_a S)
    have hv_mem : v ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
    rw [manipCondLoss_smoothedCutoff hset S uStar y, abs_of_pos hy_pos,
      ite_eq_right hy_cut, min_eq_right hv_mem.2] at hloss_eq
    simp only [manipCondLoss_some] at hloss_eq
    have hopt_obj : (posteriorWeight η S ^ 2 * (β ^ 2 - y ^ 2) + c_a) * p (y + β) =
        condLossStar η c_a c_m S y v := by
      change (posteriorWeight η S ^ 2 * (β ^ 2 - y ^ 2) + c_a) * p (y + β) +
          posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2 =
        condLossStar η c_a c_m S y v + posteriorWeight η S ^ 2 * y ^ 2 +
          posteriorWeight η S * (S : ℝ) ^ 2 at hloss_eq
      linarith
    obtain ⟨hp_eq, hb_eq⟩ := optManip_unique_abs hη hca hcm S
      (by rw [abs_of_pos hy_pos]; exact hy.2.ne) hv_mem (pb := (p (y + β), β))
      ((isPublicationRule_iff.mp hp).2 (y + β)) (by simp only [v]; linarith) hopt_obj
    have hp_v : optManipPubProb η c_a c_m S y v = v := by
      rw [optManipPubProb_def]; split_ifs with hle
      · rfl
      · exfalso; rw [abs_of_pos hy_pos] at hle; exact hle hy.2.le
    have hb0 : β = 0 := by
      rw [optManipBias_def, hp_v, sub_self, zero_div] at hb_eq; exact abs_eq_zero.mp hb_eq
    subst hb0
    exact ⟨rfl, by simpa [hp_v, v] using hp_eq⟩

/-- Equilibrium choice and publication-probability uniqueness on `(gammaStar, xStar)`: upward
incentive compatibility from type `gammaStar` rules out negative manipulation via the strict
opposite-sign triangle inequality, forcing `d = some (optManipBias ...)` and
`p (y + optManipBias ...) = optManipPubProb ...`. -/
theorem eq_optManip_of_condLoss_eq_smoothedCutoff_Ioo {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) {uStar : ℝ}
    (hu_eq : indirectUtility c_m C_0 p (gammaStar η c_a S) = uStar)
    {y : ℝ}
    (hy : y ∈ Set.Ioo (gammaStar η c_a S) (gammaStar η c_a S + (1 - C_0 - uStar) / c_m))
    {d : Option ℝ}
    (hd : manipResearcherPayoff c_m C_0 p y d = indirectUtility c_m C_0 p y)
    (hloss_eq : manipCondLoss η c_a S p y d =
      manipCondLoss η c_a S
        (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m) y
        (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y)) :
    let v := uStar + C_0 + c_m * (y - gammaStar η c_a S)
    d = some (optManipBias η c_a c_m S y v) ∧
      p (y + optManipBias η c_a c_m S y v) = optManipPubProb η c_a c_m S y v := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, hC1⟩
  set γ := gammaStar η c_a S
  have hy_pos : 0 < y := (gammaStar_pos_of_pos' hη hca S).trans hy.1
  have hu : uStar ∈ Set.Icc 0 (1 - C_0) := hu_eq ▸ indirectUtility_mem_Icc hcm hC1 hp γ
  intro v
  have hu_eq_y :=
    indirectUtility_eq_of_condLoss_eq_smoothedCutoff hset S hp hu_eq hy_pos hd hloss_eq
  rw [indirectUtility_smoothedCutoff hset S uStar y, abs_of_pos hy_pos] at hu_eq_y
  have hu0_lt : uStar + c_m * (y - γ) < 1 - C_0 := by
    have := mul_lt_mul_of_pos_left (by linarith [hy.2] : y - γ < (1 - C_0 - uStar) / c_m) hcm
    field_simp [hcm.ne'] at this; linarith
  have hu0_pos : 0 < uStar + c_m * (y - γ) := by nlinarith [hu.1, hy.1]
  rw [min_eq_right hu0_lt.le, max_eq_right hu0_pos.le] at hu_eq_y
  have hv_mem : v ∈ Set.Icc 0 1 := ⟨by simp only [v]; linarith, by simp only [v]; linarith⟩
  cases d with
  | none => rw [manipResearcherPayoff_none, hu_eq_y] at hd; linarith
  | some β =>
    rw [manipResearcherPayoff_some, hu_eq_y] at hd
    have hy_cut : ¬ y ≤ γ - uStar / c_m := by
      have : 0 ≤ uStar / c_m := div_nonneg hu.1 hcm.le; linarith [hy.1]
    rw [manipCondLoss_smoothedCutoff hset S uStar y, abs_of_pos hy_pos,
      ite_eq_right hy_cut, min_eq_right hv_mem.2] at hloss_eq
    simp only [manipCondLoss_some] at hloss_eq
    have hopt_obj : (posteriorWeight η S ^ 2 * (β ^ 2 - y ^ 2) + c_a) * p (y + β) =
        condLossStar η c_a c_m S y v := by
      change (posteriorWeight η S ^ 2 * (β ^ 2 - y ^ 2) + c_a) * p (y + β) +
          posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2 =
        condLossStar η c_a c_m S y v + posteriorWeight η S ^ 2 * y ^ 2 +
          posteriorWeight η S * (S : ℝ) ^ 2 at hloss_eq
      linarith
    obtain ⟨hp_eq, hb_eq⟩ := optManip_unique_abs hη hca hcm S
      (by rw [abs_of_pos hy_pos]; exact hy.1.ne') hv_mem (pb := (p (y + β), β))
      ((isPublicationRule_iff.mp hp).2 (y + β)) (by simp only [v]; linarith) hopt_obj
    have hβ_nonneg : 0 ≤ β := by
      by_contra hβ_neg; push Not at hβ_neg
      let β' := β + (y - γ)
      have htri_strict : |β'| < |β| + (y - γ) := by
        rw [abs_of_neg hβ_neg]
        rcases le_or_gt 0 β' with h0 | h0
        · rw [abs_of_nonneg h0]; simp only [β']; linarith
        · rw [abs_of_neg h0]; simp only [β']; linarith [hy.1]
      have hdev := manipResearcherPayoff_le_indirectUtility (C_0 := C_0) hcm hp γ (some β')
      rw [manipResearcherPayoff_some, show γ + β' = y + β by simp [β']; ring, hu_eq] at hdev
      nlinarith
    have hβ_eq : β = optManipBias η c_a c_m S y v := by rwa [abs_of_nonneg hβ_nonneg] at hb_eq
    subst hβ_eq
    exact ⟨rfl, hp_eq⟩

end Papers.arxiv_2504_21156
