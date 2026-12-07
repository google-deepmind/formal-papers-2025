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

public import Papers.arxiv_2504_21156.SmoothedCutoffLoss

/-!
# Continuity and Interior Minimizers of the Smoothed-Cutoff Loss

This module proves that the one-dimensional expected-loss objective
`smoothedCutoffExpectedLoss η c_a c_m C_0 S` is continuous on `[0, 1 - C_0]` and that every
minimizer on `[0, 1 - C_0]` lies strictly in the interior `(0, 1 - C_0)` (equivalently, the
optimal threshold `X⋆ = γ⋆ + (1 - C_0 - u⋆) / c_m` lies strictly in `(γ⋆, γ⋆ + (1 - C_0) / c_m)`).

## Main declarations

* `Papers.arxiv_2504_21156.continuousOn_smoothedCutoffExpectedLoss`:
  continuity of `uStar ↦ smoothedCutoffExpectedLoss η c_a c_m C_0 S uStar` on `[0, 1 - C_0]`.
* `Papers.arxiv_2504_21156.mem_Ioo_of_isMinOn_smoothedCutoffExpectedLoss`:
  strict interiority `uStar ∈ (0, 1 - C_0)` for every minimizer of `smoothedCutoffExpectedLoss`
  on `[0, 1 - C_0]`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21156v2`):
  Appendix B.1 (`\label{proof:thm:1}`, `main_arxiv.tex:2295–2335`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2504_21156

public section

private lemma typeVar_pos' {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    (0 : ℝ) < (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) := by
  change 0 < η ^ 2 + (S : ℝ) ^ 2; positivity

private lemma typeVar_ne_zero' {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) ≠ 0 := by
  exact_mod_cast (typeVar_pos' hη S).ne'

private lemma gammaStar_pos'' {η c_a : ℝ} (hη : 0 < η) (hca : 0 < c_a) (S : ℝ≥0) :
    0 < gammaStar η c_a S := by
  rw [gammaStar_def]
  have : 0 < ((S : ℝ) ^ 2 + η ^ 2) / η ^ 2 := by positivity
  exact mul_pos this (Real.sqrt_pos.mpr hca)

private lemma posteriorWeight_pos' {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    0 < posteriorWeight η S := by
  rw [posteriorWeight_def]; positivity

private lemma posteriorWeight_sq_mul_gammaStar_sq_eq {η c_a : ℝ} (hη : 0 < η) (hca : 0 ≤ c_a)
    (S : ℝ≥0) : posteriorWeight η S ^ 2 * gammaStar η c_a S ^ 2 = c_a := by
  rw [posteriorWeight_def, gammaStar_def, mul_pow, Real.sq_sqrt hca]
  have h1 : (S : ℝ) ^ 2 + η ^ 2 ≠ 0 := by positivity
  have h2 : η ≠ 0 := hη.ne'
  field_simp

private lemma gaussianReal_singleton_zero {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianReal 0 v {x} = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]

/-- `smoothedCutoffExpectedLoss` is continuous on `[0, 1 - C_0]`. -/
theorem continuousOn_smoothedCutoffExpectedLoss {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) :
    ContinuousOn (smoothedCutoffExpectedLoss η c_a c_m C_0 S) (Set.Icc 0 (1 - C_0)) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, _⟩
  let μY := gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)
  have hcongr : Set.EqOn (smoothedCutoffExpectedLoss η c_a c_m C_0 S)
      (fun u ↦ η ^ 2 + ∫ y, smoothedExcessIntegrand η c_a c_m C_0 S u y ∂μY)
      (Set.Icc 0 (1 - C_0)) :=
    fun u hu ↦ smoothedCutoffExpectedLoss_eq_integral hset S hu
  refine ContinuousOn.congr (continuousOn_const.add ?_) hcongr
  intro u₀ hu₀
  refine MeasureTheory.continuousWithinAt_of_dominated
    (bound := fun y ↦ c_a + posteriorWeight η S ^ 2 * y ^ 2)
    (Eventually.of_forall fun u ↦
      (measurable_smoothedExcessIntegrand hset S u).aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact abs_smoothedExcessIntegrand_le hset S u y)
    (integrable_dom_gaussian S) ?_
  have hnull : μY {y : ℝ | |y| = gammaStar η c_a S - u₀ / c_m} = 0 := by
    have hsub : {y : ℝ | |y| = gammaStar η c_a S - u₀ / c_m} ⊆
        {gammaStar η c_a S - u₀ / c_m} ∪ {-(gammaStar η c_a S - u₀ / c_m)} := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      rcases le_or_gt 0 y with h0 | h0
      · left; exact Set.mem_singleton_iff.mpr (by rwa [abs_of_nonneg h0] at hy)
      · right; rw [abs_of_neg h0] at hy; exact Set.mem_singleton_iff.mpr (by linarith)
    refine measure_mono_null hsub ?_
    have hle := measure_union_le (μ := μY) {gammaStar η c_a S - u₀ / c_m}
      {-(gammaStar η c_a S - u₀ / c_m)}
    rw [gaussianReal_singleton_zero (typeVar_ne_zero' hη S),
      gaussianReal_singleton_zero (typeVar_ne_zero' hη S), add_zero] at hle
    exact le_antisymm hle bot_le
  have hae : ∀ᵐ y ∂μY, |y| ≠ gammaStar η c_a S - u₀ / c_m := by
    rw [ae_iff]
    convert hnull using 2
    ext y; simp
  filter_upwards [hae] with y hy
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hopen : {u : ℝ | |y| < gammaStar η c_a S - u / c_m} ∈ 𝓝 u₀ :=
      (isOpen_lt continuous_const (continuous_const.sub (continuous_id.div_const c_m))).mem_nhds hlt
    have hev : (fun u ↦ smoothedExcessIntegrand η c_a c_m C_0 S u y) =ᶠ[𝓝[Set.Icc 0 (1 - C_0)] u₀]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds hopen] with u hu
      rw [smoothedExcessIntegrand_def]; simp [hu.le]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev
      (by rw [smoothedExcessIntegrand_def]; simp [hlt.le])
  · let U : Set ℝ := {u : ℝ | gammaStar η c_a S - u / c_m < |y|}
    have hopen : U ∈ 𝓝 u₀ :=
      (isOpen_lt (continuous_const.sub (continuous_id.div_const c_m)) continuous_const).mem_nhds hgt
    have hev : (fun u ↦ smoothedExcessIntegrand η c_a c_m C_0 S u y) =ᶠ[𝓝[Set.Icc 0 (1 - C_0)] u₀]
        fun u ↦ condLossStar η c_a c_m S y (min 1 (u + C_0 + c_m * (|y| - gammaStar η c_a S))) := by
      filter_upwards [nhdsWithin_le_nhds hopen] with u hu
      rw [smoothedExcessIntegrand_def, ite_eq_right (not_le.mpr hu)]
    let vMap : ℝ → ℝ := fun u ↦ min 1 (u + C_0 + c_m * (|y| - gammaStar η c_a S))
    have hcont_v : ContinuousWithinAt vMap (Set.Icc 0 (1 - C_0)) u₀ := by
      dsimp only [vMap]; fun_prop
    have hv₀_mem : vMap u₀ ∈ Set.Icc 0 1 := by
      have hu_pos : 0 < u₀ + c_m * (|y| - gammaStar η c_a S) := by
        have := mul_lt_mul_of_pos_left (by linarith : -(u₀ / c_m) < |y| - gammaStar η c_a S) hcm
        field_simp [hcm.ne'] at this; linarith
      exact ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
    have hmaps : Set.MapsTo vMap (Set.Icc 0 (1 - C_0) ∩ U) (Set.Icc 0 1) := by
      rintro u ⟨_, hu⟩
      have hu' : gammaStar η c_a S - u / c_m < |y| := hu
      have hu_pos : 0 < u + c_m * (|y| - gammaStar η c_a S) := by
        have := mul_lt_mul_of_pos_left (by linarith : -(u / c_m) < |y| - gammaStar η c_a S) hcm
        field_simp [hcm.ne'] at this; linarith
      exact ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
    have hcomp : ContinuousWithinAt (fun u ↦ condLossStar η c_a c_m S y (vMap u))
        (Set.Icc 0 (1 - C_0) ∩ U) u₀ :=
      ContinuousWithinAt.comp (f := vMap) (g := condLossStar η c_a c_m S y)
        ((continuousOn_condLossStar hη hca hcm S y).continuousWithinAt hv₀_mem)
        (hcont_v.mono Set.inter_subset_left) hmaps
    have hcomp' : ContinuousWithinAt (fun u ↦ condLossStar η c_a c_m S y (vMap u))
        (Set.Icc 0 (1 - C_0)) u₀ :=
      (continuousWithinAt_inter hopen).mp hcomp
    exact hcomp'.congr_of_eventuallyEq hev
      (by rw [smoothedExcessIntegrand_def, ite_eq_right (not_le.mpr hgt)])

private lemma optManipPubProb_gap_ge {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) {a y c v_hi : ℝ} (hγa : gammaStar η c_a S < a) (hay : a < y)
    (hc0 : 0 < c) (hc_hi : c ≤ v_hi) (hv_hi : v_hi < 1) :
    min (1 - v_hi) ((√(1 + 3 * c_m ^ 2 * (a ^ 2 - gammaStar η c_a S ^ 2)) - 1) / 3) ≤
      optManipPubProb η c_a c_m S y c - c := by
  set γ := gammaStar η c_a S
  have hγ_pos : 0 < γ := gammaStar_pos'' hη hca S
  have hy_pos : 0 < y := hγ_pos.trans (hγa.trans hay)
  have hy_gt : γ < |y| := by rw [abs_of_pos hy_pos]; exact hγa.trans hay
  rw [optManipPubProb_def, ite_eq_right (not_le.mpr hy_gt)]
  rcases le_or_gt 1 ((2 * c + √(c ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - γ ^ 2))) / 3) with h1 | h1
  · rw [min_eq_left h1]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h1.le]
    refine (min_le_right _ _).trans ?_
    have hD_ge : 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2) ≤ 3 * c_m ^ 2 * (y ^ 2 - γ ^ 2) := by
      have : a ^ 2 ≤ y ^ 2 := by nlinarith
      nlinarith [sq_nonneg c_m]
    have hD0 : 0 ≤ 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2) := by
      have : 0 ≤ a ^ 2 - γ ^ 2 := by nlinarith
      positivity
    have hs1 : √(c ^ 2 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) ≤
        √(c ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - γ ^ 2)) :=
      Real.sqrt_le_sqrt (by linarith)
    have hcsq : c ^ 2 ≤ 1 := by nlinarith
    have hle_sum : √(c ^ 2 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) + c ≤
        √(1 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) + 1 := by
      have hsq_le := Real.sqrt_le_sqrt (by linarith :
        c ^ 2 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2) ≤ 1 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2))
      linarith
    have hs1_pos : 0 < √(1 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) + 1 := by positivity
    have hs2_pos : 0 < √(c ^ 2 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) + c := by
      have : 0 < √(c ^ 2 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) := Real.sqrt_pos.mpr (by positivity)
      linarith
    have hrat1 : (√(1 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) - 1) *
        (√(1 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) + 1) = 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2) := by
      have := Real.sq_sqrt (by linarith : 0 ≤ 1 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2))
      nlinarith
    have hrat2 : (√(c ^ 2 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) - c) *
        (√(c ^ 2 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) + c) = 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2) := by
      have := Real.sq_sqrt (by positivity : 0 ≤ c ^ 2 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2))
      nlinarith
    have hmono_rad : √(1 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) - 1 ≤
        √(c ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - γ ^ 2)) - c := by
      have hsub1_nn : 0 ≤ √(1 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) - 1 := by
        have := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2))
        rw [Real.sqrt_one] at this; linarith
      nlinarith
    linarith

private lemma condLossStar_mvt_upper {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) {a y v₀ ε v_lo v_hi : ℝ} (hγa : gammaStar η c_a S < a) (hay : a < y)
    (hv_lo_pos : 0 < v_lo) (hv_hi_lt : v_hi < 1) (hε_pos : 0 < ε)
    (hv₀_ge : v_lo ≤ v₀) (hv₁_le : v₀ + ε ≤ v_hi) :
    let m_gap := min (1 - v_hi)
      ((√(1 + 3 * c_m ^ 2 * (a ^ 2 - gammaStar η c_a S ^ 2)) - 1) / 3)
    condLossStar η c_a c_m S y (v₀ + ε) - condLossStar η c_a c_m S y v₀ ≤
      -(2 * posteriorWeight η S ^ 2 * m_gap * v_lo / c_m ^ 2 * ε) := by
  intro m_gap
  set γ := gammaStar η c_a S
  have hγ_pos : 0 < γ := gammaStar_pos'' hη hca S
  have hy_pos : 0 < y := hγ_pos.trans (hγa.trans hay)
  have hy_gt : γ < |y| := by rw [abs_of_pos hy_pos]; exact hγa.trans hay
  have hω_pos : 0 < posteriorWeight η S := posteriorWeight_pos' hη S
  have hm_gap_pos : 0 < m_gap := by
    refine lt_min (by linarith) ?_
    have ha2 : 0 < a ^ 2 - γ ^ 2 := by nlinarith
    have hterm : 0 < 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2) := by positivity
    have hsqrt : 1 < √(1 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) :=
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ < _ := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    linarith
  have hcont_seg : ContinuousOn (condLossStar η c_a c_m S y) (Set.Icc v₀ (v₀ + ε)) :=
    (continuousOn_condLossStar hη hca hcm S y).mono fun v hv ↦
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hderiv_seg : ∀ v ∈ Set.Ioo v₀ (v₀ + ε), HasDerivAt (condLossStar η c_a c_m S y)
      (-2 * posteriorWeight η S ^ 2 *
        (optManipPubProb η c_a c_m S y v - v) * optManipPubProb η c_a c_m S y v / c_m ^ 2)
      v := fun v hv ↦
    (hasDerivAt_condLossStar_of_gt hη hca hcm S hy_gt ⟨by linarith [hv.1], by linarith [hv.2]⟩).1
  obtain ⟨c, hc_mem, hslope⟩ := exists_hasDerivAt_eq_slope (condLossStar η c_a c_m S y)
    (fun v ↦ -2 * posteriorWeight η S ^ 2 *
      (optManipPubProb η c_a c_m S y v - v) * optManipPubProb η c_a c_m S y v / c_m ^ 2)
    (by linarith : v₀ < v₀ + ε) hcont_seg hderiv_seg
  have hc_lo : v_lo ≤ c := by linarith [hc_mem.1]
  have hc_hi : c ≤ v_hi := by linarith [hc_mem.2]
  have hc_pos : 0 < c := hv_lo_pos.trans_le hc_lo
  have hgap : m_gap ≤ optManipPubProb η c_a c_m S y c - c :=
    optManipPubProb_gap_ge hη hca hcm S hγa hay hc_pos hc_hi hv_hi_lt
  have hv_le_p : v_lo ≤ optManipPubProb η c_a c_m S y c := by linarith
  have hprod_ge : m_gap * v_lo ≤
      (optManipPubProb η c_a c_m S y c - c) * optManipPubProb η c_a c_m S y c :=
    mul_le_mul hgap hv_le_p hv_lo_pos.le (hm_gap_pos.le.trans hgap)
  have hnum : 2 * posteriorWeight η S ^ 2 * m_gap * v_lo ≤
      2 * posteriorWeight η S ^ 2 * (optManipPubProb η c_a c_m S y c - c) *
        optManipPubProb η c_a c_m S y c := by
    nlinarith [sq_pos_of_pos hω_pos]
  have hderiv_le : -2 * posteriorWeight η S ^ 2 *
      (optManipPubProb η c_a c_m S y c - c) * optManipPubProb η c_a c_m S y c / c_m ^ 2 ≤
      -(2 * posteriorWeight η S ^ 2 * m_gap * v_lo / c_m ^ 2) := by
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg c_m)
    have hrew : -2 * posteriorWeight η S ^ 2 *
        (optManipPubProb η c_a c_m S y c - c) * optManipPubProb η c_a c_m S y c / c_m ^ 2 =
        -(2 * posteriorWeight η S ^ 2 *
          (optManipPubProb η c_a c_m S y c - c) * optManipPubProb η c_a c_m S y c / c_m ^ 2) := by
      ring
    rw [hrew]; linarith
  have hdiff_eq : condLossStar η c_a c_m S y (v₀ + ε) - condLossStar η c_a c_m S y v₀ =
      (-2 * posteriorWeight η S ^ 2 *
        (optManipPubProb η c_a c_m S y c - c) * optManipPubProb η c_a c_m S y c / c_m ^ 2) *
        ε := by
    have h1 : v₀ + ε - v₀ = ε := by ring
    rw [h1] at hslope
    exact ((eq_div_iff hε_pos.ne').mp hslope).symm
  rw [hdiff_eq]
  nlinarith

private lemma smoothedExcess_diff_zero_pointwise {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ (1 - C_0) / 4) (y : ℝ) :
    let γ := gammaStar η c_a S
    let δ := (1 - C_0) / (4 * c_m)
    let a := γ + δ
    let b := γ + 2 * δ
    let v_lo := C_0 + (1 - C_0) / 4
    let v_hi := C_0 + 3 * (1 - C_0) / 4
    let m_gap := min (1 - v_hi) ((√(1 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) - 1) / 3)
    let M := 2 * posteriorWeight η S ^ 2 * m_gap * v_lo / c_m ^ 2
    smoothedExcessIntegrand η c_a c_m C_0 S ε y - smoothedExcessIntegrand η c_a c_m C_0 S 0 y ≤
      (if y ∈ {y : ℝ | γ - ε / c_m < |y| ∧ |y| ≤ γ} then
        2 * posteriorWeight η S ^ 2 * γ * (ε / c_m) else 0) +
      (if y ∈ Set.Ioo a b then -(M * ε) else 0) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, hC1⟩
  intro γ δ a b v_lo v_hi m_gap M
  have hγ_pos : 0 < γ := gammaStar_pos'' hη hca S
  have hca_eq := posteriorWeight_sq_mul_gammaStar_sq_eq hη hca.le S
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hγa : γ < a := by dsimp [a]; linarith
  have hv_lo_pos : 0 < v_lo := by dsimp [v_lo]; linarith
  have hv_hi_lt : v_hi < 1 := by dsimp [v_hi]; linarith
  by_cases hy_gt : γ < |y|
  · have hy_notS : y ∉ {y : ℝ | γ - ε / c_m < |y| ∧ |y| ≤ γ} := fun h ↦ not_le.mpr hy_gt h.2
    have hcut_ε : ¬ |y| ≤ γ - ε / c_m := not_le.mpr (by linarith [div_pos hε_pos hcm])
    have hcut_0 : ¬ |y| ≤ γ - 0 / c_m := by rw [zero_div, sub_zero]; exact not_le.mpr hy_gt
    have hD_eq : smoothedExcessIntegrand η c_a c_m C_0 S ε y -
        smoothedExcessIntegrand η c_a c_m C_0 S 0 y =
        condLossStar η c_a c_m S y (min 1 (ε + C_0 + c_m * (|y| - γ))) -
          condLossStar η c_a c_m S y (min 1 (0 + C_0 + c_m * (|y| - γ))) := by
      rw [smoothedExcessIntegrand_def, smoothedExcessIntegrand_def,
        ite_eq_right hcut_ε, ite_eq_right hcut_0]
    have hv0_mem : min 1 (0 + C_0 + c_m * (|y| - γ)) ∈ Set.Icc 0 1 :=
      ⟨le_min zero_le_one (by nlinarith), min_le_left _ _⟩
    have hvε_mem : min 1 (ε + C_0 + c_m * (|y| - γ)) ∈ Set.Icc 0 1 :=
      ⟨le_min zero_le_one (by nlinarith), min_le_left _ _⟩
    have hanti := (strictAntiOn_condLossStar_of_gt hη hca hcm S hy_gt).antitoneOn
    by_cases hy_ab : y ∈ Set.Ioo a b
    · rw [ite_eq_right hy_notS, ite_eq_left hy_ab, zero_add]
      have hy_pos : 0 < y := hγ_pos.trans (hγa.trans hy_ab.1)
      have habs_y : |y| = y := abs_of_pos hy_pos
      let v₀ := C_0 + c_m * (y - γ)
      have hcmδ : c_m * δ = (1 - C_0) / 4 := by dsimp [δ]; field_simp [hcm.ne']
      have hv₀_ge : v_lo ≤ v₀ := by
        have h1 : δ < y - γ := by dsimp [a] at hy_ab; linarith [hy_ab.1]
        have h2 := mul_lt_mul_of_pos_left h1 hcm
        dsimp [v_lo, v₀]; linarith
      have hv₀_le : v₀ ≤ C_0 + (1 - C_0) / 2 := by
        have h1 : y - γ < 2 * δ := by dsimp [b] at hy_ab; linarith [hy_ab.2]
        have h2 := mul_lt_mul_of_pos_left h1 hcm
        dsimp [v₀]; linarith
      have hv₁_le : v₀ + ε ≤ v_hi := by dsimp [v_hi]; linarith
      have hmin0 : min 1 (0 + C_0 + c_m * (|y| - γ)) = v₀ := by
        rw [habs_y, zero_add]; exact min_eq_right (by linarith)
      have hminε : min 1 (ε + C_0 + c_m * (|y| - γ)) = v₀ + ε := by
        rw [habs_y, show ε + C_0 + c_m * (y - γ) = v₀ + ε by dsimp [v₀]; ring]
        exact min_eq_right (by linarith)
      rw [hD_eq, hmin0, hminε]
      exact condLossStar_mvt_upper hη hca hcm S hγa hy_ab.1 hv_lo_pos hv_hi_lt hε_pos
        hv₀_ge hv₁_le
    · rw [ite_eq_right hy_notS, ite_eq_right hy_ab, add_zero, hD_eq]
      have hle_v : min 1 (0 + C_0 + c_m * (|y| - γ)) ≤ min 1 (ε + C_0 + c_m * (|y| - γ)) :=
        min_le_min le_rfl (by linarith)
      linarith [hanti hv0_mem hvε_mem hle_v]
  · push Not at hy_gt
    have hy_notab : y ∉ Set.Ioo a b := fun h ↦ by
      have hy_gt_γ : γ < y := hγa.trans h.1
      rw [abs_of_pos (hγ_pos.trans hy_gt_γ)] at hy_gt; linarith
    have hcut_0 : |y| ≤ γ - 0 / c_m := by rw [zero_div, sub_zero]; exact hy_gt
    by_cases hy_S : y ∈ {y : ℝ | γ - ε / c_m < |y| ∧ |y| ≤ γ}
    · rw [ite_eq_left hy_S, ite_eq_right hy_notab, add_zero]
      have hcut_ε : ¬ |y| ≤ γ - ε / c_m := not_le.mpr hy_S.1
      rw [smoothedExcessIntegrand_def, smoothedExcessIntegrand_def,
        ite_eq_right hcut_ε, ite_eq_left hcut_0, sub_zero]
      have hu_pos : 0 < ε + c_m * (|y| - γ) := by
        have := mul_lt_mul_of_pos_left (by linarith [hy_S.1] : -(ε / c_m) < |y| - γ) hcm
        field_simp [hcm.ne'] at this; linarith
      have hv_mem : min 1 (ε + C_0 + c_m * (|y| - γ)) ∈ Set.Icc 0 1 :=
        ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
      rw [condLossStar_eq_of_le hη hca hcm S hy_gt hv_mem]
      have hdiff_sq : c_a - posteriorWeight η S ^ 2 * y ^ 2 ≤
          2 * posteriorWeight η S ^ 2 * γ * (ε / c_m) := by
        have h1 : c_a - posteriorWeight η S ^ 2 * y ^ 2 =
            posteriorWeight η S ^ 2 * (γ - |y|) * (γ + |y|) := by
          have := sq_abs y; nlinarith
        rw [h1]
        have h2 : γ - |y| ≤ ε / c_m := by linarith [hy_S.1]
        have h3 : γ + |y| ≤ 2 * γ := by linarith
        have h4 : (γ - |y|) * (γ + |y|) ≤ (ε / c_m) * (2 * γ) :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
        have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (posteriorWeight η S))
        linarith
      have hnonneg : 0 ≤ c_a - posteriorWeight η S ^ 2 * y ^ 2 := by
        have hsq : y ^ 2 ≤ γ ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
        nlinarith [sq_nonneg (posteriorWeight η S)]
      exact (mul_le_of_le_one_right hnonneg hv_mem.2).trans hdiff_sq
    · rw [ite_eq_right hy_S, ite_eq_right hy_notab, add_zero]
      have hcut_ε : |y| ≤ γ - ε / c_m := by
        by_contra h; exact hy_S ⟨not_le.mp h, hy_gt⟩
      rw [smoothedExcessIntegrand_def, smoothedExcessIntegrand_def,
        ite_eq_left hcut_ε, ite_eq_left hcut_0, sub_self]

private lemma exists_lt_smoothedCutoffExpectedLoss_zero {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) :
    ∃ u ∈ Set.Ioo 0 (1 - C_0),
      smoothedCutoffExpectedLoss η c_a c_m C_0 S u <
        smoothedCutoffExpectedLoss η c_a c_m C_0 S 0 := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, hC1⟩
  let μY := gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)
  have hv_ne : (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) ≠ 0 := typeVar_ne_zero' hη S
  have hv_pos : (0 : ℝ) < (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) := typeVar_pos' hη S
  set γ := gammaStar η c_a S
  have hγ_pos : 0 < γ := gammaStar_pos'' hη hca S
  have hω_pos : 0 < posteriorWeight η S := posteriorWeight_pos' hη S
  let δ := (1 - C_0) / (4 * c_m)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let a := γ + δ
  let b := γ + 2 * δ
  have hab : a < b := by dsimp [a, b]; linarith
  let v_lo := C_0 + (1 - C_0) / 4
  let v_hi := C_0 + 3 * (1 - C_0) / 4
  have hv_lo_pos : 0 < v_lo := by dsimp [v_lo]; linarith
  have hv_hi_lt : v_hi < 1 := by dsimp [v_hi]; linarith
  let m_gap := min (1 - v_hi) ((√(1 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) - 1) / 3)
  have hm_gap_pos : 0 < m_gap := by
    dsimp [m_gap]
    refine lt_min (by linarith) ?_
    have ha2 : 0 < a ^ 2 - γ ^ 2 := by dsimp [a]; nlinarith
    have hterm : 0 < 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2) := by positivity
    have hsqrt : 1 < √(1 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) :=
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ < _ := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    linarith
  let M := 2 * posteriorWeight η S ^ 2 * m_gap * v_lo / c_m ^ 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hμab_pos : 0 < (μY (Set.Ioo a b)).toReal := gaussianReal_zero_measure_Ioo_pos hv_ne hab
  let c_gain := M * (μY (Set.Ioo a b)).toReal
  have hc_gain_pos : 0 < c_gain := mul_pos hM_pos hμab_pos
  let pdfMax := (√(2 * Real.pi * ((⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) : ℝ)))⁻¹
  have hpdfMax_pos : 0 < pdfMax := by dsimp [pdfMax]; positivity
  let C_cost := 4 * posteriorWeight η S ^ 2 * γ * pdfMax / c_m ^ 2
  have hC_cost_pos : 0 < C_cost := by dsimp [C_cost]; positivity
  let ε := min ((1 - C_0) / 4) (c_gain / (2 * C_cost))
  have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
  have hε_lt : ε < 1 - C_0 := (min_le_left _ _).trans_lt (by linarith)
  have hε_le_quarter : ε ≤ (1 - C_0) / 4 := min_le_left _ _
  have hε_quad : C_cost * ε ^ 2 < c_gain * ε := by
    have h1 : ε ≤ c_gain / (2 * C_cost) := min_le_right _ _
    have h2 : ε * (2 * C_cost) ≤ c_gain := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, ?_⟩
  rw [smoothedCutoffExpectedLoss_eq_integral hset S ⟨hε_pos.le, hε_lt.le⟩,
    smoothedCutoffExpectedLoss_eq_integral hset S ⟨le_rfl, by linarith⟩]
  have hint_ε := integrable_smoothedExcessIntegrand hset S ε
  have hint_0 := integrable_smoothedExcessIntegrand hset S 0
  suffices hneg : ∫ y, (smoothedExcessIntegrand η c_a c_m C_0 S ε y -
      smoothedExcessIntegrand η c_a c_m C_0 S 0 y) ∂μY < 0 by
    have hsub := integral_sub hint_ε hint_0
    linarith
  let S_pos : Set ℝ := {y : ℝ | γ - ε / c_m < |y| ∧ |y| ≤ γ}
  have hS_pos_meas : MeasurableSet S_pos :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  have h1_ind : (fun y ↦ if y ∈ S_pos then 2 * posteriorWeight η S ^ 2 * γ * (ε / c_m) else 0) =
      S_pos.indicator (fun _ ↦ 2 * posteriorWeight η S ^ 2 * γ * (ε / c_m)) := by
    ext y; simp [Set.indicator_apply]
  have h2_ind : (fun y ↦ if y ∈ Set.Ioo a b then -(M * ε) else 0) =
      (Set.Ioo a b).indicator (fun _ ↦ -(M * ε)) := by
    ext y; simp [Set.indicator_apply]
  have hi1 : Integrable (fun y ↦ if y ∈ S_pos then 2 * posteriorWeight η S ^ 2 * γ * (ε / c_m)
      else 0) μY := by rw [h1_ind]; exact (integrable_const _).indicator hS_pos_meas
  have hi2 : Integrable (fun y ↦ if y ∈ Set.Ioo a b then -(M * ε) else 0) μY := by
    rw [h2_ind]; exact (integrable_const _).indicator measurableSet_Ioo
  have hle_int := integral_mono (hint_ε.sub hint_0) (hi1.add hi2)
    (fun y ↦ smoothedExcess_diff_zero_pointwise hset S hε_pos hε_le_quarter y)
  have hg_eval : ∫ y, ((if y ∈ S_pos then 2 * posteriorWeight η S ^ 2 * γ * (ε / c_m) else 0) +
      (if y ∈ Set.Ioo a b then -(M * ε) else 0)) ∂μY =
      (2 * posteriorWeight η S ^ 2 * γ * (ε / c_m)) * (μY S_pos).toReal -
        M * ε * (μY (Set.Ioo a b)).toReal := by
    rw [integral_add hi1 hi2, h1_ind, h2_ind, integral_indicator_const _ hS_pos_meas,
      integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, smul_eq_mul]
    simp only [Measure.real]; ring
  have hS_pos_vol : volume S_pos ≤ ENNReal.ofReal (2 * (ε / c_m)) := by
    have hsub : S_pos ⊆ Set.Ioc (γ - ε / c_m) γ ∪ Set.Ico (-γ) (-(γ - ε / c_m)) := by
      intro y hy
      have ⟨h1, h2⟩ : γ - ε / c_m < |y| ∧ |y| ≤ γ := hy
      rcases le_or_gt 0 y with h0 | h0
      · left; rw [abs_of_nonneg h0] at h1 h2; exact ⟨h1, h2⟩
      · right; rw [abs_of_neg h0] at h1 h2; exact ⟨by linarith, by linarith⟩
    calc volume S_pos
        ≤ volume (Set.Ioc (γ - ε / c_m) γ ∪ Set.Ico (-γ) (-(γ - ε / c_m))) := measure_mono hsub
      _ ≤ volume (Set.Ioc (γ - ε / c_m) γ) + volume (Set.Ico (-γ) (-(γ - ε / c_m))) :=
            measure_union_le _ _
      _ = ENNReal.ofReal (ε / c_m) + ENNReal.ofReal (ε / c_m) := by
            rw [Real.volume_Ioc, Real.volume_Ico]
            congr 2 <;> ring
      _ = ENNReal.ofReal (2 * (ε / c_m)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
  have hS_pos_meas_le : (μY S_pos).toReal ≤ pdfMax * (2 * (ε / c_m)) := by
    have h1 : μY S_pos ≤ ENNReal.ofReal pdfMax * ENNReal.ofReal (2 * (ε / c_m)) :=
      (gaussianReal_measure_le_mul_volume hv_ne S_pos hS_pos_meas).trans (by gcongr)
    rw [← ENNReal.ofReal_mul hpdfMax_pos.le] at h1
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h1 |>.trans
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  have hcost_le : (2 * posteriorWeight η S ^ 2 * γ * (ε / c_m)) * (μY S_pos).toReal ≤
      C_cost * ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hS_pos_meas_le (by positivity :
      0 ≤ 2 * posteriorWeight η S ^ 2 * γ * (ε / c_m))
    have h2 : 2 * posteriorWeight η S ^ 2 * γ * (ε / c_m) * (pdfMax * (2 * (ε / c_m))) =
        C_cost * ε ^ 2 := by
      dsimp [C_cost]; field_simp [hcm.ne']; ring
    linarith
  have hgain_eq : M * ε * (μY (Set.Ioo a b)).toReal = c_gain * ε := by
    dsimp [c_gain]; ring
  have hle_int' : ∫ y, (smoothedExcessIntegrand η c_a c_m C_0 S ε y -
      smoothedExcessIntegrand η c_a c_m C_0 S 0 y) ∂μY ≤
    ∫ y, ((if y ∈ S_pos then 2 * posteriorWeight η S ^ 2 * γ * (ε / c_m) else 0) +
      (if y ∈ Set.Ioo a b then -(M * ε) else 0)) ∂μY := hle_int
  linarith

private lemma smoothedExcess_diff_one_sub_pointwise {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 - C_0)
    (hε_cut : ε ≤ c_m * ((2 * max 0 (gammaStar η c_a S - (1 - C_0) / c_m) +
      gammaStar η c_a S) / 3 - (gammaStar η c_a S - (1 - C_0) / c_m)) / 2)
    (y : ℝ) :
    let γ := gammaStar η c_a S
    let L := max 0 (γ - (1 - C_0) / c_m)
    let a := (2 * L + γ) / 3
    let b := (L + 2 * γ) / 3
    smoothedExcessIntegrand η c_a c_m C_0 S (1 - C_0 - ε) y -
        smoothedExcessIntegrand η c_a c_m C_0 S (1 - C_0) y ≤
      (if y ∈ {y : ℝ | γ < |y| ∧ |y| < γ + ε / c_m} then
        posteriorWeight η S ^ 2 * (2 * γ + (1 - C_0) / c_m) * (ε / c_m) else 0) +
      (if y ∈ Set.Ioo a b then -((c_a - posteriorWeight η S ^ 2 * b ^ 2) * ε) else 0) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, hC1⟩
  intro γ L a b
  have hγ_pos : 0 < γ := gammaStar_pos'' hη hca S
  have hca_eq := posteriorWeight_sq_mul_gammaStar_sq_eq hη hca.le S
  have hL_lt : L < γ := max_lt hγ_pos (by linarith [div_pos (by linarith : 0 < 1 - C_0) hcm])
  have hLa : L < a := by dsimp [a]; linarith
  have ha_pos : 0 < a := (le_max_left _ _).trans_lt hLa
  let u := 1 - C_0 - ε
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu_lt : u < 1 - C_0 := by dsimp [u]; linarith
  by_cases hy_gt : γ < |y|
  · have hy_notab : y ∉ Set.Ioo a b := fun h ↦ by
      have : 0 < y := ha_pos.trans h.1
      rw [abs_of_pos this] at hy_gt
      have hbγ : b < γ := by dsimp [b]; linarith
      linarith [h.2]
    have hcut_u : ¬ |y| ≤ γ - u / c_m := not_le.mpr (by linarith [div_pos hu_pos hcm])
    have hcut_1 : ¬ |y| ≤ γ - (1 - C_0) / c_m :=
      not_le.mpr (by linarith [div_pos (by linarith : 0 < 1 - C_0) hcm])
    have hv1_eq : min 1 ((1 - C_0) + C_0 + c_m * (|y| - γ)) = 1 :=
      min_eq_left (by nlinarith)
    by_cases hy_S : y ∈ {y : ℝ | γ < |y| ∧ |y| < γ + ε / c_m}
    · rw [ite_eq_left hy_S, ite_eq_right hy_notab, add_zero]
      rw [smoothedExcessIntegrand_def, smoothedExcessIntegrand_def,
        ite_eq_right hcut_u, ite_eq_right hcut_1, hv1_eq]
      have hvu_pos : 0 < min 1 (u + C_0 + c_m * (|y| - γ)) :=
        lt_min zero_lt_one (by nlinarith)
      have hneg_u : condLossStar η c_a c_m S y (min 1 (u + C_0 + c_m * (|y| - γ))) ≤ 0 :=
        (condLossStar_neg_of_gt hη hca hcm S hy_gt ⟨hvu_pos, min_le_left _ _⟩).le
      have hval_1 : condLossStar η c_a c_m S y 1 = c_a - posteriorWeight η S ^ 2 * y ^ 2 := by
        obtain ⟨hp_m, hfeas, _, hach⟩ := optManip_mem_and_achieves hη hca hcm S y
          ⟨zero_le_one, le_rfl⟩
        have hp1 : optManipPubProb η c_a c_m S y 1 = 1 := by
          have : 1 ≤ optManipPubProb η c_a c_m S y 1 := by
            linarith [mul_nonneg hcm.le (abs_nonneg (optManipBias η c_a c_m S y 1))]
          exact le_antisymm hp_m.2 this
        have hb0 : optManipBias η c_a c_m S y 1 = 0 := by
          rw [optManipBias_def, hp1, sub_self, zero_div]
        rw [← hach, hp1, hb0]; ring
      rw [hval_1]
      have hdiff : -(c_a - posteriorWeight η S ^ 2 * y ^ 2) =
          posteriorWeight η S ^ 2 * (|y| - γ) * (|y| + γ) := by
        have := sq_abs y; nlinarith
      have h1 : |y| - γ ≤ ε / c_m := by linarith [hy_S.2]
      have h2 : |y| + γ ≤ 2 * γ + (1 - C_0) / c_m := by
        have : ε / c_m ≤ (1 - C_0) / c_m := div_le_div_of_nonneg_right hε_lt.le hcm.le
        linarith [hy_S.2]
      have h3 : (|y| - γ) * (|y| + γ) ≤ (ε / c_m) * (2 * γ + (1 - C_0) / c_m) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (posteriorWeight η S))
      linarith
    · rw [ite_eq_right hy_S, ite_eq_right hy_notab, add_zero]
      have hge : γ + ε / c_m ≤ |y| := by
        by_contra h; exact hy_S ⟨hy_gt, not_le.mp h⟩
      have hvu_eq : min 1 (u + C_0 + c_m * (|y| - γ)) = 1 := by
        apply min_eq_left
        have := mul_le_mul_of_nonneg_left (by linarith : ε / c_m ≤ |y| - γ) hcm.le
        field_simp [hcm.ne'] at this; dsimp [u]; linarith
      rw [smoothedExcessIntegrand_def, smoothedExcessIntegrand_def,
        ite_eq_right hcut_u, ite_eq_right hcut_1, hv1_eq, hvu_eq, sub_self]
  · push Not at hy_gt
    have hy_notS : y ∉ {y : ℝ | γ < |y| ∧ |y| < γ + ε / c_m} := fun h ↦ not_le.mpr h.1 hy_gt
    have hcoef_nn : 0 ≤ c_a - posteriorWeight η S ^ 2 * y ^ 2 := by
      have hsq : y ^ 2 ≤ γ ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
      nlinarith [sq_nonneg (posteriorWeight η S)]
    by_cases hy_ab : y ∈ Set.Ioo a b
    · rw [ite_eq_right hy_notS, ite_eq_left hy_ab, zero_add]
      have hy_pos : 0 < y := ha_pos.trans hy_ab.1
      have habs_y : |y| = y := abs_of_pos hy_pos
      have hcut_u : ¬ |y| ≤ γ - u / c_m := by
        rw [habs_y]
        have h1 : ε / c_m < a - (γ - (1 - C_0) / c_m) := by
          have h2 : ε / c_m ≤ (c_m * (a - (γ - (1 - C_0) / c_m)) / 2) / c_m :=
            div_le_div_of_nonneg_right hε_cut hcm.le
          have h3 : (c_m * (a - (γ - (1 - C_0) / c_m)) / 2) / c_m =
              (a - (γ - (1 - C_0) / c_m)) / 2 := by field_simp [hcm.ne']
          have h4 : 0 < a - (γ - (1 - C_0) / c_m) :=
            sub_pos.mpr ((le_max_right _ _).trans_lt hLa)
          linarith
        have h5 : γ - u / c_m = γ - (1 - C_0) / c_m + ε / c_m := by
          dsimp [u]; field_simp [hcm.ne']; ring
        linarith [hy_ab.1]
      have hcut_1 : ¬ |y| ≤ γ - (1 - C_0) / c_m := by
        rw [habs_y]; exact not_le.mpr ((le_max_right _ _).trans_lt (hLa.trans hy_ab.1))
      rw [smoothedExcessIntegrand_def, smoothedExcessIntegrand_def,
        ite_eq_right hcut_u, ite_eq_right hcut_1]
      have hvu_pos : 0 < u + C_0 + c_m * (|y| - γ) := by
        have := mul_lt_mul_of_pos_left
          (by linarith [not_le.mp hcut_u] : -(u / c_m) < |y| - γ) hcm
        field_simp [hcm.ne'] at this; linarith
      have hv1_le1 : (1 - C_0) + C_0 + c_m * (|y| - γ) ≤ 1 := by nlinarith
      have hvu_le1 : u + C_0 + c_m * (|y| - γ) ≤ 1 := by dsimp [u]; linarith
      rw [min_eq_right hvu_le1, min_eq_right hv1_le1,
        condLossStar_eq_of_le hη hca hcm S hy_gt ⟨hvu_pos.le, hvu_le1⟩,
        condLossStar_eq_of_le hη hca hcm S hy_gt ⟨by dsimp [u] at hvu_pos; linarith, hv1_le1⟩]
      have hfactor : (c_a - posteriorWeight η S ^ 2 * y ^ 2) * (u + C_0 + c_m * (|y| - γ)) -
          (c_a - posteriorWeight η S ^ 2 * y ^ 2) * ((1 - C_0) + C_0 + c_m * (|y| - γ)) =
          -((c_a - posteriorWeight η S ^ 2 * y ^ 2) * ε) := by
        dsimp [u]; ring
      rw [hfactor]
      have hcoef_ge : c_a - posteriorWeight η S ^ 2 * b ^ 2 ≤
          c_a - posteriorWeight η S ^ 2 * y ^ 2 := by
        have hsq : y ^ 2 ≤ b ^ 2 := by nlinarith [hy_ab.2, hy_pos]
        nlinarith [sq_nonneg (posteriorWeight η S)]
      nlinarith
    · rw [ite_eq_right hy_notS, ite_eq_right hy_ab, add_zero,
        smoothedExcessIntegrand_def, smoothedExcessIntegrand_def]
      have hcut_le : γ - (1 - C_0) / c_m ≤ γ - u / c_m := by
        have : u / c_m ≤ (1 - C_0) / c_m := div_le_div_of_nonneg_right hu_lt.le hcm.le
        linarith
      split_ifs with h1 h2 h2
      · linarith
      · have hv1_mem : min 1 ((1 - C_0) + C_0 + c_m * (|y| - γ)) ∈ Set.Icc 0 1 := by
          have := mul_lt_mul_of_pos_left
            (by linarith [not_le.mp h2] : -((1 - C_0) / c_m) < |y| - γ) hcm
          field_simp [hcm.ne'] at this
          exact ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
        rw [condLossStar_eq_of_le hη hca hcm S hy_gt hv1_mem]
        linarith [mul_nonneg hcoef_nn hv1_mem.1]
      · exact absurd (h2.trans hcut_le) h1
      · have hvu_mem : min 1 (u + C_0 + c_m * (|y| - γ)) ∈ Set.Icc 0 1 := by
          have := mul_lt_mul_of_pos_left
            (by linarith [not_le.mp h1] : -(u / c_m) < |y| - γ) hcm
          field_simp [hcm.ne'] at this
          exact ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
        have hv1_mem : min 1 ((1 - C_0) + C_0 + c_m * (|y| - γ)) ∈ Set.Icc 0 1 := by
          have := mul_lt_mul_of_pos_left
            (by linarith [not_le.mp h2] : -((1 - C_0) / c_m) < |y| - γ) hcm
          field_simp [hcm.ne'] at this
          exact ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
        rw [condLossStar_eq_of_le hη hca hcm S hy_gt hvu_mem,
          condLossStar_eq_of_le hη hca hcm S hy_gt hv1_mem]
        have hle_v : min 1 (u + C_0 + c_m * (|y| - γ)) ≤
            min 1 ((1 - C_0) + C_0 + c_m * (|y| - γ)) :=
          min_le_min le_rfl (by dsimp [u]; linarith)
        nlinarith

private lemma exists_lt_smoothedCutoffExpectedLoss_one_sub {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) :
    ∃ u ∈ Set.Ioo 0 (1 - C_0),
      smoothedCutoffExpectedLoss η c_a c_m C_0 S u <
        smoothedCutoffExpectedLoss η c_a c_m C_0 S (1 - C_0) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, hC1⟩
  let μY := gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)
  have hv_ne : (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) ≠ 0 := typeVar_ne_zero' hη S
  have hv_pos : (0 : ℝ) < (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) := typeVar_pos' hη S
  set γ := gammaStar η c_a S
  have hγ_pos : 0 < γ := gammaStar_pos'' hη hca S
  have hω_pos : 0 < posteriorWeight η S := posteriorWeight_pos' hη S
  have hca_eq := posteriorWeight_sq_mul_gammaStar_sq_eq hη hca.le S
  let L := max 0 (γ - (1 - C_0) / c_m)
  have hL_lt : L < γ := max_lt hγ_pos (by linarith [div_pos (by linarith : 0 < 1 - C_0) hcm])
  let a := (2 * L + γ) / 3
  let b := (L + 2 * γ) / 3
  have hLa : L < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hbγ : b < γ := by dsimp [b]; linarith
  have ha_pos : 0 < a := (le_max_left _ _).trans_lt hLa
  have hgain_coef_pos : 0 < c_a - posteriorWeight η S ^ 2 * b ^ 2 := by
    have hb_pos : 0 < b := ha_pos.trans hab
    have hsq : b ^ 2 < γ ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hω_pos]
  have hμab_pos : 0 < (μY (Set.Ioo a b)).toReal := gaussianReal_zero_measure_Ioo_pos hv_ne hab
  let c_gain := (c_a - posteriorWeight η S ^ 2 * b ^ 2) * (μY (Set.Ioo a b)).toReal
  have hc_gain_pos : 0 < c_gain := mul_pos hgain_coef_pos hμab_pos
  let pdfMax := (√(2 * Real.pi * ((⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) : ℝ)))⁻¹
  have hpdfMax_pos : 0 < pdfMax := by dsimp [pdfMax]; positivity
  let C_cost := 2 * posteriorWeight η S ^ 2 * (2 * γ + (1 - C_0) / c_m) * pdfMax / c_m ^ 2
  have hC_cost_pos : 0 < C_cost := by
    dsimp [C_cost]
    have : 0 < 2 * γ + (1 - C_0) / c_m := by
      have := div_pos (by linarith : 0 < 1 - C_0) hcm; linarith
    positivity
  let ε_cut := c_m * (a - (γ - (1 - C_0) / c_m)) / 2
  have hε_cut_pos : 0 < ε_cut := by
    have : γ - (1 - C_0) / c_m < a := (le_max_right _ _).trans_lt hLa
    dsimp [ε_cut]; positivity
  let ε := min ((1 - C_0) / 2) (min ε_cut (c_gain / (2 * C_cost)))
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min hε_cut_pos (by positivity))
  have hε_lt : ε < 1 - C_0 := (min_le_left _ _).trans_lt (by linarith)
  have hε_le_cut : ε ≤ ε_cut := (min_le_right _ _).trans (min_le_left _ _)
  have hε_quad : C_cost * ε ^ 2 < c_gain * ε := by
    have h1 : ε ≤ c_gain / (2 * C_cost) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε * (2 * C_cost) ≤ c_gain := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  let u := 1 - C_0 - ε
  have hu_mem : u ∈ Set.Ioo 0 (1 - C_0) := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  refine ⟨u, hu_mem, ?_⟩
  rw [smoothedCutoffExpectedLoss_eq_integral hset S ⟨hu_mem.1.le, hu_mem.2.le⟩,
    smoothedCutoffExpectedLoss_eq_integral hset S ⟨by linarith, le_rfl⟩]
  have hint_u := integrable_smoothedExcessIntegrand hset S u
  have hint_1 := integrable_smoothedExcessIntegrand hset S (1 - C_0)
  suffices hneg : ∫ y, (smoothedExcessIntegrand η c_a c_m C_0 S u y -
      smoothedExcessIntegrand η c_a c_m C_0 S (1 - C_0) y) ∂μY < 0 by
    have hsub := integral_sub hint_u hint_1
    linarith
  let S_pos : Set ℝ := {y : ℝ | γ < |y| ∧ |y| < γ + ε / c_m}
  have hS_pos_meas : MeasurableSet S_pos :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      (isOpen_lt continuous_abs continuous_const).measurableSet
  have h1_ind : (fun y ↦ if y ∈ S_pos then
      posteriorWeight η S ^ 2 * (2 * γ + (1 - C_0) / c_m) * (ε / c_m) else 0) =
      S_pos.indicator (fun _ ↦
        posteriorWeight η S ^ 2 * (2 * γ + (1 - C_0) / c_m) * (ε / c_m)) := by
    ext y; simp [Set.indicator_apply]
  have h2_ind : (fun y ↦ if y ∈ Set.Ioo a b then -((c_a - posteriorWeight η S ^ 2 * b ^ 2) * ε)
      else 0) = (Set.Ioo a b).indicator (fun _ ↦
        -((c_a - posteriorWeight η S ^ 2 * b ^ 2) * ε)) := by
    ext y; simp [Set.indicator_apply]
  have hi1 : Integrable (fun y ↦ if y ∈ S_pos then
      posteriorWeight η S ^ 2 * (2 * γ + (1 - C_0) / c_m) * (ε / c_m) else 0) μY := by
    rw [h1_ind]; exact (integrable_const _).indicator hS_pos_meas
  have hi2 : Integrable (fun y ↦ if y ∈ Set.Ioo a b then
      -((c_a - posteriorWeight η S ^ 2 * b ^ 2) * ε) else 0) μY := by
    rw [h2_ind]; exact (integrable_const _).indicator measurableSet_Ioo
  have hle_int := integral_mono (hint_u.sub hint_1) (hi1.add hi2)
    (fun y ↦ smoothedExcess_diff_one_sub_pointwise hset S hε_pos hε_lt hε_le_cut y)
  have hg_eval : ∫ y, ((if y ∈ S_pos then
      posteriorWeight η S ^ 2 * (2 * γ + (1 - C_0) / c_m) * (ε / c_m) else 0) +
      (if y ∈ Set.Ioo a b then -((c_a - posteriorWeight η S ^ 2 * b ^ 2) * ε) else 0)) ∂μY =
      (posteriorWeight η S ^ 2 * (2 * γ + (1 - C_0) / c_m) * (ε / c_m)) * (μY S_pos).toReal -
        (c_a - posteriorWeight η S ^ 2 * b ^ 2) * ε * (μY (Set.Ioo a b)).toReal := by
    rw [integral_add hi1 hi2, h1_ind, h2_ind, integral_indicator_const _ hS_pos_meas,
      integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, smul_eq_mul]
    simp only [Measure.real]; ring
  have hS_pos_vol : volume S_pos ≤ ENNReal.ofReal (2 * (ε / c_m)) := by
    have hsub : S_pos ⊆ Set.Ioo γ (γ + ε / c_m) ∪ Set.Ioo (-(γ + ε / c_m)) (-γ) := by
      intro y hy
      have ⟨h1, h2⟩ : γ < |y| ∧ |y| < γ + ε / c_m := hy
      rcases le_or_gt 0 y with h0 | h0
      · left; rw [abs_of_nonneg h0] at h1 h2; exact ⟨h1, h2⟩
      · right; rw [abs_of_neg h0] at h1 h2; exact ⟨by linarith, by linarith⟩
    calc volume S_pos
        ≤ volume (Set.Ioo γ (γ + ε / c_m) ∪ Set.Ioo (-(γ + ε / c_m)) (-γ)) := measure_mono hsub
      _ ≤ volume (Set.Ioo γ (γ + ε / c_m)) + volume (Set.Ioo (-(γ + ε / c_m)) (-γ)) :=
            measure_union_le _ _
      _ = ENNReal.ofReal (ε / c_m) + ENNReal.ofReal (ε / c_m) := by
            rw [Real.volume_Ioo, Real.volume_Ioo]; congr 2 <;> ring
      _ = ENNReal.ofReal (2 * (ε / c_m)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
  have hS_pos_meas_le : (μY S_pos).toReal ≤ pdfMax * (2 * (ε / c_m)) := by
    have h1 : μY S_pos ≤ ENNReal.ofReal pdfMax * ENNReal.ofReal (2 * (ε / c_m)) :=
      (gaussianReal_measure_le_mul_volume hv_ne S_pos hS_pos_meas).trans (by gcongr)
    rw [← ENNReal.ofReal_mul hpdfMax_pos.le] at h1
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h1 |>.trans
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  have hcost_le : (posteriorWeight η S ^ 2 * (2 * γ + (1 - C_0) / c_m) * (ε / c_m)) *
      (μY S_pos).toReal ≤ C_cost * ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hS_pos_meas_le (by
      have : 0 < 2 * γ + (1 - C_0) / c_m := by
        have := div_pos (by linarith : 0 < 1 - C_0) hcm; linarith
      positivity : 0 ≤ posteriorWeight η S ^ 2 * (2 * γ + (1 - C_0) / c_m) * (ε / c_m))
    have h2 : posteriorWeight η S ^ 2 * (2 * γ + (1 - C_0) / c_m) * (ε / c_m) *
        (pdfMax * (2 * (ε / c_m))) = C_cost * ε ^ 2 := by
      dsimp [C_cost]; field_simp [hcm.ne']
    linarith
  have hgain_eq : (c_a - posteriorWeight η S ^ 2 * b ^ 2) * ε * (μY (Set.Ioo a b)).toReal =
      c_gain * ε := by
    dsimp [c_gain]; ring
  have hle_int' : ∫ y, (smoothedExcessIntegrand η c_a c_m C_0 S u y -
      smoothedExcessIntegrand η c_a c_m C_0 S (1 - C_0) y) ∂μY ≤
    ∫ y, ((if y ∈ S_pos then
        posteriorWeight η S ^ 2 * (2 * γ + (1 - C_0) / c_m) * (ε / c_m) else 0) +
      (if y ∈ Set.Ioo a b then -((c_a - posteriorWeight η S ^ 2 * b ^ 2) * ε) else 0)) ∂μY :=
    hle_int
  linarith

/-- Any minimizer of `smoothedCutoffExpectedLoss` on `[0, 1 - C_0]` lies strictly inside
`(0, 1 - C_0)`. -/
theorem mem_Ioo_of_isMinOn_smoothedCutoffExpectedLoss {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) {uStar : ℝ}
    (hu_mem : uStar ∈ Set.Icc 0 (1 - C_0))
    (hmin : IsMinOn (smoothedCutoffExpectedLoss η c_a c_m C_0 S) (Set.Icc 0 (1 - C_0)) uStar) :
    uStar ∈ Set.Ioo 0 (1 - C_0) := by
  refine ⟨lt_of_le_of_ne hu_mem.1 ?_, lt_of_le_of_ne hu_mem.2 ?_⟩
  · rintro rfl
    obtain ⟨u, hu, hlt⟩ := exists_lt_smoothedCutoffExpectedLoss_zero hset S
    exact not_lt.mpr (hmin ⟨hu.1.le, hu.2.le⟩) hlt
  · rintro rfl
    obtain ⟨u, hu, hlt⟩ := exists_lt_smoothedCutoffExpectedLoss_one_sub hset S
    exact not_lt.mpr (hmin ⟨hu.1.le, hu.2.le⟩) hlt

end

end Papers.arxiv_2504_21156
