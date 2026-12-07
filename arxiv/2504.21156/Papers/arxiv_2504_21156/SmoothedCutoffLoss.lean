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

public import Papers.arxiv_2504_21156.AsymmetricLemmas

/-!
# Smoothed-Cutoff Expected Loss and Half-Line Symmetry Reduction

This module establishes the one-dimensional expected-loss functional `smoothedCutoffExpectedLoss`
for linearly smoothed cutoff rules in Setting `\label{set:model_p_hacking}`, its exact integral
representation (Equation `\label{eq:optXAsymmetricHelp}`), and the half-line symmetry lower bound
comparing any Borel publication rule `p : ℝ → ℝ` and planner-preferred response `σ` against
linearly smoothed cutoff rules on `(0, ∞)` and `(-∞, 0)`.

## Main declarations

* `Papers.arxiv_2504_21156.smoothedCutoffExpectedLoss`:
  ex-ante expected planner loss `ℰ(u⋆, C_0)` of the linearly smoothed cutoff rule with
  `X⋆ = γ⋆ + (1 - C_0 - u⋆) / c_m`.
* `Papers.arxiv_2504_21156.smoothedCutoffExpectedLoss_eq_integral`:
  exact integral representation `ℰ(u⋆, C_0) = η^2 + ∫ smoothedExcessIntegrand`.
* `Papers.arxiv_2504_21156.expectedManipLoss_ge_half_sum`:
  half-line lower bound `expectedManipLoss p σ ≥ (ℰ(u_+, C_0) + ℰ(u_-, C_0)) / 2` for any Borel
  publication rule `p` and planner-preferred researcher best response `σ`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21156v2`):
  Appendix B.1 (`\label{proof:thm:1}`, Equation `\label{eq:optXAsymmetricHelp}`,
  `main_arxiv.tex:2285–2305`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2504_21156

public section

private lemma typeVar_pos {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    (0 : ℝ) < (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) := by
  change 0 < η ^ 2 + (S : ℝ) ^ 2; positivity

private lemma typeVar_ne_zero {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) ≠ 0 := by
  exact_mod_cast (typeVar_pos hη S).ne'

private lemma gammaStar_pos' {η c_a : ℝ} (hη : 0 < η) (hca : 0 < c_a) (S : ℝ≥0) :
    0 < gammaStar η c_a S := by
  rw [gammaStar_def]
  have : 0 < ((S : ℝ) ^ 2 + η ^ 2) / η ^ 2 := by positivity
  exact mul_pos this (Real.sqrt_pos.mpr hca)

private lemma posteriorWeight_pos_of_pos' {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    0 < posteriorWeight η S := by
  rw [posteriorWeight_def]; positivity

private lemma posteriorWeight_sq_mul_gammaStar_sq'' {η c_a : ℝ} (hη : 0 < η) (hca : 0 ≤ c_a)
    (S : ℝ≥0) : posteriorWeight η S ^ 2 * gammaStar η c_a S ^ 2 = c_a := by
  rw [posteriorWeight_def, gammaStar_def, mul_pow, Real.sq_sqrt hca]
  have h1 : (S : ℝ) ^ 2 + η ^ 2 ≠ 0 := by positivity
  have h2 : η ≠ 0 := hη.ne'
  field_simp

/-- Any nonempty open interval `(a, b)` has strictly positive measure under `gaussianReal 0 v`
for `v ≠ 0`. -/
theorem gaussianReal_zero_measure_Ioo_pos {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < (gaussianReal 0 v (Set.Ioo a b)).toReal := by
  have hpos : 0 < gaussianReal 0 v (Set.Ioo a b) := by
    rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ measurableSet_Ioo]
    have hvol : 0 < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    have hsupp : Set.Ioo a b ⊆ Function.support (gaussianPDF 0 v) ∩ Set.Ioo a b :=
      fun x hx ↦ ⟨(gaussianPDF_pos 0 hv x).ne', hx⟩
    have hpos_int : 0 < volume (Function.support (gaussianPDF 0 v) ∩ Set.Ioo a b) :=
      lt_of_lt_of_le hvol (measure_mono hsupp)
    exact (setLIntegral_pos_iff (measurable_gaussianPDF 0 v)).mpr hpos_int
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

private lemma gaussianReal_zero_symm (v : ℝ≥0) :
    (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
  have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v) (-1)
  have hfun : (fun x : ℝ ↦ (-1 : ℝ) * x) = Neg.neg := by ext x; ring
  have hv : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * v = v := by
    apply NNReal.coe_injective; simp
  simpa [hfun, hv] using h

/-- Uniform Gaussian density upper bound: `gaussianReal 0 v s ≤ (√(2πv))⁻¹ * volume s`. -/
theorem gaussianReal_measure_le_mul_volume {v : ℝ≥0} (hv : v ≠ 0) (s : Set ℝ)
    (hs : MeasurableSet s) :
    gaussianReal 0 v s ≤ ENNReal.ofReal ((√(2 * Real.pi * (v : ℝ)))⁻¹) * volume s := by
  rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ hs]
  calc
    ∫⁻ x in s, gaussianPDF 0 v x ∂volume
        ≤ ∫⁻ _ in s, ENNReal.ofReal ((√(2 * Real.pi * (v : ℝ)))⁻¹) ∂volume := by
          refine lintegral_mono_ae (Eventually.of_forall fun x ↦ ?_)
          rw [gaussianPDF_def]
          apply ENNReal.ofReal_le_ofReal
          rw [gaussianPDFReal_def]
          have h1 : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
          exact mul_le_of_le_one_right (by positivity) h1
    _ = ENNReal.ofReal ((√(2 * Real.pi * (v : ℝ)))⁻¹) * volume s := by
          rw [setLIntegral_const, mul_comm]

/-- Ex-ante expected planner loss `ℰ(u⋆, C_0)` of the linearly smoothed cutoff rule with cutoff
`gammaStar η c_a S + (1 - C_0 - uStar) / c_m` under its canonical planner-preferred equilibrium
(`main_arxiv.tex:2291`). -/
noncomputable def smoothedCutoffExpectedLoss (η c_a c_m C_0 : ℝ) (S : ℝ≥0) (uStar : ℝ) : ℝ :=
  expectedManipLoss η c_a S
    (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m)
    (smoothedCutoffBestResponse η c_a c_m C_0 S uStar)

/-- Unfolding identity for `smoothedCutoffExpectedLoss`. -/
theorem smoothedCutoffExpectedLoss_def (η c_a c_m C_0 : ℝ) (S : ℝ≥0) (uStar : ℝ) :
    smoothedCutoffExpectedLoss η c_a c_m C_0 S uStar =
      expectedManipLoss η c_a S
        (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m)
        (smoothedCutoffBestResponse η c_a c_m C_0 S uStar) := by rfl

/-- Excess conditional-loss integrand in Equation `\label{eq:optXAsymmetricHelp}`
(`main_arxiv.tex:2291`). -/
noncomputable def smoothedExcessIntegrand (η c_a c_m C_0 : ℝ) (S : ℝ≥0)
    (uStar y : ℝ) : ℝ :=
  if |y| ≤ gammaStar η c_a S - uStar / c_m then 0
  else condLossStar η c_a c_m S y (min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S)))

/-- Unfolding identity for `smoothedExcessIntegrand`. -/
theorem smoothedExcessIntegrand_def (η c_a c_m C_0 : ℝ) (S : ℝ≥0) (uStar y : ℝ) :
    smoothedExcessIntegrand η c_a c_m C_0 S uStar y =
      if |y| ≤ gammaStar η c_a S - uStar / c_m then 0
      else condLossStar η c_a c_m S y
        (min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S))) := by rfl

private lemma smoothedExcessIntegrand_neg (η c_a c_m C_0 : ℝ) (S : ℝ≥0) (uStar y : ℝ) :
    smoothedExcessIntegrand η c_a c_m C_0 S uStar (-y) =
      smoothedExcessIntegrand η c_a c_m C_0 S uStar y := by
  simp only [smoothedExcessIntegrand, abs_neg, condLossStar_def, neg_sq]

private lemma condLossStar_abs_le {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) {y v : ℝ} (hv : v ∈ Set.Icc 0 1) :
    |condLossStar η c_a c_m S y v| ≤ c_a + posteriorWeight η S ^ 2 * y ^ 2 := by
  have hω2 : 0 ≤ posteriorWeight η S ^ 2 := sq_nonneg _
  rcases le_or_gt |y| (gammaStar η c_a S) with hle | hgt
  · rw [condLossStar_eq_of_le hη hca hcm S hle hv]
    have hγ := posteriorWeight_sq_mul_gammaStar_sq'' hη hca.le S
    have hγ0 : 0 ≤ gammaStar η c_a S := (gammaStar_pos' hη hca S).le
    have hsq : y ^ 2 ≤ gammaStar η c_a S ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    have hnonneg : 0 ≤ c_a - posteriorWeight η S ^ 2 * y ^ 2 := by nlinarith
    rw [abs_of_nonneg (mul_nonneg hnonneg hv.1)]
    nlinarith [mul_le_of_le_one_right hnonneg hv.2, mul_nonneg hω2 (sq_nonneg y)]
  · obtain ⟨hp_mem, _, _, hach⟩ := optManip_mem_and_achieves hη hca hcm S y hv
    have hle0 : condLossStar η c_a c_m S y v ≤ 0 := by
      rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
      · have h0 : condLossStar η c_a c_m S y 0 ≤ 0 := by
          have := condLossStar_le_of_mem (η := η) hca (c_m := c_m) S (y := y) (v := 0)
            (pb := (0, 0)) ⟨le_rfl, zero_le_one⟩ (by simp)
          simpa using this
        exact h0
      · exact (condLossStar_neg_of_gt hη hca hcm S hgt ⟨hv_pos, hv.2⟩).le
    have hge : -(posteriorWeight η S ^ 2 * y ^ 2) ≤ condLossStar η c_a c_m S y v := by
      rw [← hach]
      have h1 : -(posteriorWeight η S ^ 2 * y ^ 2) ≤
          posteriorWeight η S ^ 2 * (optManipBias η c_a c_m S y v ^ 2 - y ^ 2) + c_a := by
        nlinarith [sq_nonneg (optManipBias η c_a c_m S y v)]
      have h2 : -(posteriorWeight η S ^ 2 * y ^ 2) ≤
          -(posteriorWeight η S ^ 2 * y ^ 2) * optManipPubProb η c_a c_m S y v := by
        nlinarith [hp_mem.2, mul_nonneg hω2 (sq_nonneg y)]
      nlinarith [mul_le_mul_of_nonneg_right h1 hp_mem.1]
    rw [abs_of_nonpos hle0]; linarith

/-- Quadratic dominating bound for `smoothedExcessIntegrand`. -/
theorem abs_smoothedExcessIntegrand_le {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) (uStar y : ℝ) :
    |smoothedExcessIntegrand η c_a c_m C_0 S uStar y| ≤
      c_a + posteriorWeight η S ^ 2 * y ^ 2 := by
  rw [inManipSetting_def] at hset
  rcases hset with ⟨hη, hca, hcm, hC0, _⟩
  unfold smoothedExcessIntegrand
  split_ifs with hy
  · rw [abs_zero]; positivity
  · push Not at hy
    have hu_pos : 0 < uStar + c_m * (|y| - gammaStar η c_a S) := by
      have := mul_lt_mul_of_pos_left (by linarith : -(uStar / c_m) < |y| - gammaStar η c_a S) hcm
      field_simp [hcm.ne'] at this; linarith
    have hv : min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S)) ∈ Set.Icc 0 1 :=
      ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
    exact condLossStar_abs_le hη hca hcm S hv

/-- Measurability of `smoothedExcessIntegrand η c_a c_m C_0 S uStar`. -/
theorem measurable_smoothedExcessIntegrand {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) (uStar : ℝ) :
    Measurable (smoothedExcessIntegrand η c_a c_m C_0 S uStar) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, _⟩
  let vFun : ℝ → ℝ := fun y ↦ min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S))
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
  let objFun : ℝ → ℝ := fun y ↦
    (posteriorWeight η S ^ 2 * (bFun y ^ 2 - y ^ 2) + c_a) * pFun y
  have hobj_meas : Measurable objFun := by fun_prop
  have h_eq : smoothedExcessIntegrand η c_a c_m C_0 S uStar =
      fun y ↦ if y ∈ {y : ℝ | |y| ≤ gammaStar η c_a S - uStar / c_m} then 0 else objFun y := by
    ext y
    simp only [smoothedExcessIntegrand, Set.mem_ofPred_eq]
    split_ifs with hy
    · rfl
    · push Not at hy
      have hu_pos : 0 < uStar + c_m * (|y| - gammaStar η c_a S) := by
        have := mul_lt_mul_of_pos_left (by linarith : -(uStar / c_m) < |y| - gammaStar η c_a S) hcm
        field_simp [hcm.ne'] at this; linarith
      have hv : vFun y ∈ Set.Icc 0 1 := ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
      have hach := (optManip_mem_and_achieves hη hca hcm S y hv).2.2.2
      change condLossStar η c_a c_m S y (vFun y) =
        (posteriorWeight η S ^ 2 * (bFun y ^ 2 - y ^ 2) + c_a) * pFun y
      simpa [bFun, pFun, optManipBias_def] using hach.symm
  rw [h_eq]
  exact Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
    measurable_const hobj_meas

/-- Quadratic Gaussian dominating function is integrable. -/
theorem integrable_dom_gaussian {η c_a : ℝ} (S : ℝ≥0) :
    Integrable (fun y : ℝ ↦ c_a + posteriorWeight η S ^ 2 * y ^ 2)
      (gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)) :=
  (integrable_const c_a).add
    (((memLp_id_gaussianReal (μ := (0 : ℝ)) 2).integrable_sq).const_mul _)

/-- Integrability of `smoothedExcessIntegrand` under the Gaussian researcher-type law. -/
theorem integrable_smoothedExcessIntegrand {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) (uStar : ℝ) :
    Integrable (smoothedExcessIntegrand η c_a c_m C_0 S uStar)
      (gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)) :=
  (integrable_dom_gaussian S).mono'
    (measurable_smoothedExcessIntegrand hset S uStar).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact abs_smoothedExcessIntegrand_le hset S uStar y)

/-- Exact integral representation of `smoothedCutoffExpectedLoss` (Equation
`\label{eq:optXAsymmetricHelp}`, `main_arxiv.tex:2291`):
`ℰ(u⋆, C_0) = η^2 + 𝔼_Y[ℒ⋆(Y, min(1, u⋆ + C_0 + c_m(|Y| - γ⋆))) 1{|Y| > γ⋆ - u⋆/c_m}]`. -/
theorem smoothedCutoffExpectedLoss_eq_integral {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) {uStar : ℝ}
    (hu : uStar ∈ Set.Icc 0 (1 - C_0)) :
    smoothedCutoffExpectedLoss η c_a c_m C_0 S uStar =
      η ^ 2 + ∫ y, smoothedExcessIntegrand η c_a c_m C_0 S uStar y
        ∂gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, _⟩
  rw [smoothedCutoffExpectedLoss_def,
    expectedManipLoss_eq_integral_manipCondLoss hη hcm S
      (isPublicationRule_linearlySmoothedCutoff hcm)
      (isPlannerPreferredBestResponse_smoothedCutoff hset S hu)]
  simp_rw [manipCondLoss_smoothedCutoff hset S uStar]
  have hbase_int : Integrable
      (fun y : ℝ ↦ posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2)
      (gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)) :=
    (((memLp_id_gaussianReal (μ := (0 : ℝ)) 2).integrable_sq).const_mul _).add (integrable_const _)
  have hex_int := integrable_smoothedExcessIntegrand hset S uStar
  have hfun : (fun y : ℝ ↦ (if |y| ≤ gammaStar η c_a S - uStar / c_m then 0
      else condLossStar η c_a c_m S y (min 1 (uStar + C_0 + c_m * (|y| - gammaStar η c_a S)))) +
      posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2) =
      fun y ↦ smoothedExcessIntegrand η c_a c_m C_0 S uStar y +
        (posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2) := by
    ext y; simp only [smoothedExcessIntegrand]; ring
  rw [hfun, integral_add hex_int hbase_int, integral_baseline_manipCondLoss hη S, add_comm]

private lemma gaussianReal_zero_singleton {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianReal 0 v {x} = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]

/-- `(-∞, 0) ∪ (0, ∞)` is a.e. equal to `ℝ` under any nondegenerate centered Gaussian law. -/
theorem gaussianReal_Iio_union_Ioi_ae_eq_univ {v : ℝ≥0} (hv : v ≠ 0) :
    (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[gaussianReal 0 v] Set.univ := by
  rw [ae_eq_univ]
  have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ))ᶜ = {(0 : ℝ)} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff,
      not_or, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ by simp [h]⟩
  rw [hcompl]
  exact gaussianReal_zero_singleton hv 0

private lemma integral_Ioi_eq_half_of_even {v : ℝ≥0} (hv : v ≠ 0) {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 v)) (heven : ∀ y, f (-y) = f y) :
    ∫ y in Set.Ioi (0 : ℝ), f y ∂gaussianReal 0 v = (∫ y, f y ∂gaussianReal 0 v) / 2 := by
  let μ := gaussianReal 0 v
  have hmap := gaussianReal_zero_symm v
  have hIio : ∫ y in Set.Iio (0 : ℝ), f y ∂μ = ∫ y in Set.Ioi (0 : ℝ), f y ∂μ := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext y; simp
    have hsm : AEStronglyMeasurable f (μ.map Neg.neg) := by
      rw [hmap]; exact hf.aestronglyMeasurable
    calc
      ∫ y in Set.Iio (0 : ℝ), f y ∂μ
          = ∫ y in (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ), f (-y) ∂μ := by
              rw [hpre]; exact setIntegral_congr_fun measurableSet_Iio fun y _ ↦ (heven y).symm
      _ = ∫ y in Set.Ioi (0 : ℝ), f y ∂(μ.map Neg.neg) :=
            (setIntegral_map measurableSet_Ioi hsm measurable_neg.aemeasurable).symm
      _ = ∫ y in Set.Ioi (0 : ℝ), f y ∂μ := by rw [hmap]
  have hunion : ∫ y in Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ), f y ∂μ =
      (∫ y in Set.Iio (0 : ℝ), f y ∂μ) + ∫ y in Set.Ioi (0 : ℝ), f y ∂μ :=
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2)
      measurableSet_Ioi hf.integrableOn hf.integrableOn
  have hae := gaussianReal_Iio_union_Ioi_ae_eq_univ hv
  have htot : ∫ y, f y ∂μ = ∫ y in Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ), f y ∂μ := by
    rw [← setIntegral_univ]; exact (setIntegral_congr_set hae).symm
  linarith

/-- By evenness, the integral of the conditional loss of a linearly smoothed cutoff rule over
`(0, ∞)` equals half of `smoothedCutoffExpectedLoss`. -/
theorem smoothedCutoff_half_integral {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) {uStar : ℝ}
    (hu : uStar ∈ Set.Icc 0 (1 - C_0)) :
    ∫ y in Set.Ioi (0 : ℝ),
      manipCondLoss η c_a S
        (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m) y
        (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y)
      ∂gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2) =
      smoothedCutoffExpectedLoss η c_a c_m C_0 S uStar / 2 := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, _⟩
  let p₀ := linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m
  let σ₀ := smoothedCutoffBestResponse η c_a c_m C_0 S uStar
  have hint_full : Integrable (fun y ↦ manipCondLoss η c_a S p₀ y (σ₀ y))
      (gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)) := by
    have hfun : (fun y ↦ manipCondLoss η c_a S p₀ y (σ₀ y)) =
        fun y ↦ smoothedExcessIntegrand η c_a c_m C_0 S uStar y +
          (posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2) := by
      ext y; rw [manipCondLoss_smoothedCutoff hset S uStar y]
      simp [smoothedExcessIntegrand]; ring
    rw [hfun]
    exact (integrable_smoothedExcessIntegrand hset S uStar).add
      ((((memLp_id_gaussianReal (μ := (0 : ℝ)) 2).integrable_sq).const_mul _).add
        (integrable_const _))
  have heven : ∀ y, manipCondLoss η c_a S p₀ (-y) (σ₀ (-y)) =
      manipCondLoss η c_a S p₀ y (σ₀ y) := by
    intro y
    rw [manipCondLoss_smoothedCutoff hset S uStar (-y),
      manipCondLoss_smoothedCutoff hset S uStar y]
    have h1 := smoothedExcessIntegrand_neg η c_a c_m C_0 S uStar y
    simp only [smoothedExcessIntegrand] at h1
    rw [h1, neg_sq]
  rw [integral_Ioi_eq_half_of_even (typeVar_ne_zero hη S) hint_full heven,
    smoothedCutoffExpectedLoss_def,
    expectedManipLoss_eq_integral_manipCondLoss hη hcm S
      (isPublicationRule_linearlySmoothedCutoff hcm)
      (isPlannerPreferredBestResponse_smoothedCutoff hset S hu)]

private lemma isPublicationRule_comp_neg {p : ℝ → ℝ} (hp : IsPublicationRule p) :
    IsPublicationRule (fun x ↦ p (-x)) := by
  rw [isPublicationRule_iff] at hp ⊢
  exact ⟨hp.1.comp measurable_neg, fun x ↦ hp.2 (-x)⟩

private lemma indirectUtility_comp_neg (c_m C_0 : ℝ) (p : ℝ → ℝ) (y : ℝ) :
    indirectUtility c_m C_0 (fun x ↦ p (-x)) y = indirectUtility c_m C_0 p (-y) := by
  rw [indirectUtility_def, indirectUtility_def]
  congr 1
  have hrange : (Set.range fun β : ℝ ↦ p (-(y + β)) - (c_m * |β| + C_0)) =
      Set.range fun β : ℝ ↦ p (-y + β) - (c_m * |β| + C_0) := by
    ext r; constructor
    · rintro ⟨β, rfl⟩
      refine ⟨-β, ?_⟩
      simp only [abs_neg]
      have harg : -y + -β = -(y + β) := by ring
      rw [harg]
    · rintro ⟨β, rfl⟩
      refine ⟨-β, ?_⟩
      simp only [abs_neg]
      have harg : -(y + -β) = -y + β := by ring
      rw [harg]
  exact congrArg sSup hrange

/-- Integrability of `y ↦ manipCondLoss η c_a S p y (σ y)` under the Gaussian type law for any
Borel publication rule `p` and planner-preferred best response `σ`. -/
theorem integrable_manipCondLoss_of_bestResponse {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) {σ : ℝ → Option ℝ}
    (hσ : IsPlannerPreferredBestResponse η c_a c_m C_0 S p σ) :
    Integrable (fun y ↦ manipCondLoss η c_a S p y (σ y))
      (gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, hC1⟩
  have hσ_def := hσ; rw [isPlannerPreferredBestResponse_def] at hσ_def
  have hp_def := hp; rw [isPublicationRule_iff] at hp_def
  let μY := gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)
  have hmeas : Measurable (fun y ↦ manipCondLoss η c_a S p y (σ y)) := by
    classical
    have hb : Measurable (fun y ↦ chosenBias (σ y)) := by
      have h_eq : (fun y ↦ chosenBias (σ y)) = fun y ↦ (σ y).elim 0 id := by
        ext y; cases σ y <;> simp
      rw [h_eq]; exact (Option.measurable_elim 0 measurable_id).comp hσ_def.1
    have h_eq : (fun y ↦ manipCondLoss η c_a S p y (σ y)) =
        fun y ↦ if y ∈ σ ⁻¹' {none} then
          posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2
        else
          (posteriorWeight η S ^ 2 * (chosenBias (σ y) ^ 2 - y ^ 2) + c_a) *
            p (y + chosenBias (σ y)) +
            posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2 := by
      ext y; cases h : σ y <;> simp [h]
    rw [h_eq]
    refine Measurable.ite (Option.measurableSet_none.preimage hσ_def.1) (by fun_prop) ?_
    have hp_comp : Measurable (fun y ↦ p (y + chosenBias (σ y))) :=
      hp_def.1.comp (measurable_id.add hb)
    exact (((((hb.pow_const 2).sub (measurable_id.pow_const 2)).const_mul _).add
      measurable_const).mul hp_comp |>.add ((measurable_id.pow_const 2).const_mul _)).add
      measurable_const
  have hbdd_ae : ∀ᵐ y ∂μY, |chosenBias (σ y)| ≤ (1 - C_0) / c_m := by
    refine (gaussianReal_absolutelyContinuous 0 (typeVar_ne_zero hη S)) ?_
    filter_upwards [hσ_def.2.1] with y hy
    cases h : σ y with
    | none => simp only [chosenBias_none, abs_zero]; exact div_nonneg (by linarith) hcm.le
    | some b =>
      have h0 := hy none
      rw [h, manipResearcherPayoff_none, manipResearcherPayoff_some] at h0
      have hp1 : p (y + b) ≤ 1 := (hp_def.2 (y + b)).2
      have hcm_le : c_m * |b| ≤ 1 - C_0 := by linarith
      rw [chosenBias_some]
      exact (le_div_iff₀ hcm).mpr (by rw [mul_comm]; exact hcm_le)
  let K : ℝ := (1 - C_0) / c_m
  let C : ℝ := posteriorWeight η S ^ 2 * K ^ 2 + c_a + posteriorWeight η S * (S : ℝ) ^ 2
  have hdom : Integrable (fun y : ℝ ↦ C + 2 * posteriorWeight η S ^ 2 * y ^ 2) μY :=
    (integrable_const C).add (((memLp_id_gaussianReal (μ := (0 : ℝ)) 2).integrable_sq).const_mul _)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hbdd_ae] with y hy
  have hω2 : 0 ≤ posteriorWeight η S ^ 2 := sq_nonneg _
  have hωS : 0 ≤ posteriorWeight η S * (S : ℝ) ^ 2 :=
    mul_nonneg (posteriorWeight_pos_of_pos' hη S).le (sq_nonneg _)
  cases h : σ y with
  | none =>
    simp only [manipCondLoss_none, Real.norm_eq_abs, C]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg K, sq_nonneg y]
  | some b =>
    simp only [h, chosenBias_some] at hy
    have hb2 : b ^ 2 ≤ K ^ 2 := by
      have : |b| ^ 2 ≤ K ^ 2 := by nlinarith [abs_nonneg b]
      rwa [sq_abs] at this
    have hp0 := (hp_def.2 (y + b)).1
    have hp1 := (hp_def.2 (y + b)).2
    simp only [manipCondLoss_some, Real.norm_eq_abs, C]
    have hlower : 0 ≤ (posteriorWeight η S ^ 2 * (b ^ 2 - y ^ 2) + c_a) * p (y + b) +
        posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2 := by
      have h1 : (posteriorWeight η S ^ 2 * (b ^ 2 - y ^ 2) + c_a) * p (y + b) +
          posteriorWeight η S ^ 2 * y ^ 2 =
          (posteriorWeight η S ^ 2 * b ^ 2 + c_a) * p (y + b) +
          posteriorWeight η S ^ 2 * y ^ 2 * (1 - p (y + b)) := by ring
      rw [h1]
      exact add_nonneg (add_nonneg (mul_nonneg (by positivity) hp0)
        (mul_nonneg (by positivity) (by linarith))) hωS
    rw [abs_of_nonneg hlower]
    have hterm : (posteriorWeight η S ^ 2 * b ^ 2 + c_a) * p (y + b) ≤
        posteriorWeight η S ^ 2 * K ^ 2 + c_a := by
      calc (posteriorWeight η S ^ 2 * b ^ 2 + c_a) * p (y + b)
          ≤ posteriorWeight η S ^ 2 * b ^ 2 + c_a := mul_le_of_le_one_right (by positivity) hp1
        _ ≤ posteriorWeight η S ^ 2 * K ^ 2 + c_a := by nlinarith
    have hterm2 : posteriorWeight η S ^ 2 * y ^ 2 * (1 - p (y + b)) ≤
        posteriorWeight η S ^ 2 * y ^ 2 := mul_le_of_le_one_right (by positivity) (by linarith)
    nlinarith

/-- Half-line lower bound for any Borel publication rule `p` and planner-preferred response `σ`:
on `(0, ∞)` the expected conditional loss is at least `ℰ(u_+, C_0) / 2` where
`u_+ = indirectUtility c_m C_0 p (gammaStar η c_a S)`, and on `(-∞, 0)` it is at least
`ℰ(u_-, C_0) / 2` where `u_- = indirectUtility c_m C_0 p (-gammaStar η c_a S)`. -/
theorem expectedManipLoss_ge_half_sum {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) {σ : ℝ → Option ℝ}
    (hσ : IsPlannerPreferredBestResponse η c_a c_m C_0 S p σ) :
    let uPlus := indirectUtility c_m C_0 p (gammaStar η c_a S)
    let uMinus := indirectUtility c_m C_0 p (-gammaStar η c_a S)
    let μY := gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)
    smoothedCutoffExpectedLoss η c_a c_m C_0 S uPlus / 2 ≤
        ∫ y in Set.Ioi (0 : ℝ), manipCondLoss η c_a S p y (σ y) ∂μY ∧
      smoothedCutoffExpectedLoss η c_a c_m C_0 S uMinus / 2 ≤
        ∫ y in Set.Iio (0 : ℝ), manipCondLoss η c_a S p y (σ y) ∂μY ∧
      (smoothedCutoffExpectedLoss η c_a c_m C_0 S uPlus +
          smoothedCutoffExpectedLoss η c_a c_m C_0 S uMinus) / 2 ≤
        expectedManipLoss η c_a S p σ := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, hC1⟩
  intro uPlus uMinus μY
  have huPlus : uPlus ∈ Set.Icc 0 (1 - C_0) := indirectUtility_mem_Icc hcm hC1 hp _
  have huMinus : uMinus ∈ Set.Icc 0 (1 - C_0) := indirectUtility_mem_Icc hcm hC1 hp _
  have hint_p := integrable_manipCondLoss_of_bestResponse hset S hp hσ
  have hσ_def := hσ; rw [isPlannerPreferredBestResponse_def] at hσ_def
  have hpos_ae : ∀ᵐ y ∂(μY.restrict (Set.Ioi (0 : ℝ))),
      manipCondLoss η c_a S
          (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uPlus) / c_m) c_m) y
          (smoothedCutoffBestResponse η c_a c_m C_0 S uPlus y) ≤
        manipCondLoss η c_a S p y (σ y) := by
    have hμ_ae : ∀ᵐ y ∂μY, ∀ d : Option ℝ,
        manipResearcherPayoff c_m C_0 p y d ≤ manipResearcherPayoff c_m C_0 p y (σ y) :=
      (gaussianReal_absolutelyContinuous 0 (typeVar_ne_zero hη S)) hσ_def.2.1
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hμ_ae] with y hy hy_pos
    exact (smoothedCutoff_condLoss_le hset S hp rfl hy_pos
      ((manipResearcherPayoff_eq_indirectUtility_iff hcm hp y (σ y)).mpr hy)).1
  have hint_sPlus : Integrable (fun y ↦ manipCondLoss η c_a S
      (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uPlus) / c_m) c_m) y
      (smoothedCutoffBestResponse η c_a c_m C_0 S uPlus y)) μY :=
    integrable_manipCondLoss_of_bestResponse hset S
      (isPublicationRule_linearlySmoothedCutoff hcm)
      (isPlannerPreferredBestResponse_smoothedCutoff hset S huPlus)
  have hpos : smoothedCutoffExpectedLoss η c_a c_m C_0 S uPlus / 2 ≤
      ∫ y in Set.Ioi (0 : ℝ), manipCondLoss η c_a S p y (σ y) ∂μY := by
    rw [← smoothedCutoff_half_integral hset S huPlus]
    exact setIntegral_mono_ae_restrict hint_sPlus.integrableOn hint_p.integrableOn hpos_ae
  let pNeg : ℝ → ℝ := fun x ↦ p (-x)
  let σNeg : ℝ → Option ℝ := fun y ↦ (σ (-y)).map Neg.neg
  have hpNeg : IsPublicationRule pNeg := isPublicationRule_comp_neg hp
  have huNeg_eq : indirectUtility c_m C_0 pNeg (gammaStar η c_a S) = uMinus :=
    indirectUtility_comp_neg c_m C_0 p (gammaStar η c_a S)
  have hmap := gaussianReal_zero_symm (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)
  have hneg_ae : ∀ᵐ y ∂(μY.restrict (Set.Ioi (0 : ℝ))),
      manipCondLoss η c_a S
          (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uMinus) / c_m) c_m) y
          (smoothedCutoffBestResponse η c_a c_m C_0 S uMinus y) ≤
        manipCondLoss η c_a S p (-y) (σ (-y)) := by
    have hμ_ae : ∀ᵐ y ∂μY, ∀ d : Option ℝ,
        manipResearcherPayoff c_m C_0 p (-y) d ≤ manipResearcherPayoff c_m C_0 p (-y) (σ (-y)) := by
      have h0 : ∀ᵐ y ∂μY, ∀ d : Option ℝ,
          manipResearcherPayoff c_m C_0 p y d ≤ manipResearcherPayoff c_m C_0 p y (σ y) :=
        (gaussianReal_absolutelyContinuous 0 (typeVar_ne_zero hη S)) hσ_def.2.1
      have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) μY μY := ⟨measurable_neg, hmap⟩
      exact hmp.quasiMeasurePreserving.ae h0
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hμ_ae] with y hy hy_pos
    have hpay_neg : manipResearcherPayoff c_m C_0 pNeg y (σNeg y) =
        indirectUtility c_m C_0 pNeg y := by
      rw [manipResearcherPayoff_eq_indirectUtility_iff hcm hpNeg y (σNeg y)]
      intro d
      cases d with
      | none =>
        have h0 := hy none
        cases hσy : σ (-y) with
        | none => simp [σNeg, hσy]
        | some b =>
          simp only [σNeg, hσy, Option.map_some, manipResearcherPayoff_none,
            manipResearcherPayoff_some, pNeg, abs_neg, show -(y + -b) = -y + b by ring]
          simpa [hσy] using h0
      | some β =>
        have h0 := hy (some (-β))
        cases hσy : σ (-y) with
        | none =>
          simp only [σNeg, hσy, Option.map_none, manipResearcherPayoff_none,
            manipResearcherPayoff_some, pNeg]
          simpa [hσy, abs_neg, show -(y + β) = -y + -β by ring] using h0
        | some b =>
          simp only [σNeg, hσy, Option.map_some, manipResearcherPayoff_some, pNeg, abs_neg,
            show -(y + -b) = -y + b by ring, show -(y + β) = -y + -β by ring]
          simpa [hσy, abs_neg] using h0
    have hloss_neg : manipCondLoss η c_a S pNeg y (σNeg y) =
        manipCondLoss η c_a S p (-y) (σ (-y)) := by
      cases hσy : σ (-y) with
      | none => simp [σNeg, hσy]
      | some b =>
        simp only [σNeg, hσy, Option.map_some, manipCondLoss_some, pNeg, neg_sq]
        have harg : -(y + -b) = -y + b := by ring
        rw [harg]
    rw [← hloss_neg]
    exact (smoothedCutoff_condLoss_le hset S hpNeg huNeg_eq hy_pos hpay_neg).1
  have hint_sMinus : Integrable (fun y ↦ manipCondLoss η c_a S
      (linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uMinus) / c_m) c_m) y
      (smoothedCutoffBestResponse η c_a c_m C_0 S uMinus y)) μY :=
    integrable_manipCondLoss_of_bestResponse hset S
      (isPublicationRule_linearlySmoothedCutoff hcm)
      (isPlannerPreferredBestResponse_smoothedCutoff hset S huMinus)
  have hsm_p : AEStronglyMeasurable (fun y ↦ manipCondLoss η c_a S p y (σ y))
      (μY.map Neg.neg) := by
    rw [hmap]; exact hint_p.aestronglyMeasurable
  have hIio_eq : ∫ y in Set.Iio (0 : ℝ), manipCondLoss η c_a S p y (σ y) ∂μY =
      ∫ y in Set.Ioi (0 : ℝ), manipCondLoss η c_a S p (-y) (σ (-y)) ∂μY := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext y; simp
    calc
      ∫ y in Set.Iio (0 : ℝ), manipCondLoss η c_a S p y (σ y) ∂μY
          = ∫ y in Set.Iio (0 : ℝ), manipCondLoss η c_a S p y (σ y) ∂(μY.map Neg.neg) := by
              rw [hmap]
      _ = ∫ y in (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ),
            manipCondLoss η c_a S p (-y) (σ (-y)) ∂μY :=
            setIntegral_map measurableSet_Iio hsm_p measurable_neg.aemeasurable
      _ = ∫ y in Set.Ioi (0 : ℝ), manipCondLoss η c_a S p (-y) (σ (-y)) ∂μY := by rw [hpre]
  have hint_p_neg : Integrable (fun y ↦ manipCondLoss η c_a S p (-y) (σ (-y))) μY :=
    (integrable_map_measure hsm_p measurable_neg.aemeasurable).mp (by rwa [hmap])
  have hneg : smoothedCutoffExpectedLoss η c_a c_m C_0 S uMinus / 2 ≤
      ∫ y in Set.Iio (0 : ℝ), manipCondLoss η c_a S p y (σ y) ∂μY := by
    rw [hIio_eq, ← smoothedCutoff_half_integral hset S huMinus]
    exact setIntegral_mono_ae_restrict hint_sMinus.integrableOn hint_p_neg.integrableOn hneg_ae
  have htot : expectedManipLoss η c_a S p σ =
      (∫ y in Set.Iio (0 : ℝ), manipCondLoss η c_a S p y (σ y) ∂μY) +
        ∫ y in Set.Ioi (0 : ℝ), manipCondLoss η c_a S p y (σ y) ∂μY := by
    rw [expectedManipLoss_eq_integral_manipCondLoss hη hcm S hp hσ]
    have hae := gaussianReal_Iio_union_Ioi_ae_eq_univ (typeVar_ne_zero hη S)
    rw [← setIntegral_univ, ← setIntegral_congr_set hae,
      setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2)
        measurableSet_Ioi hint_p.integrableOn hint_p.integrableOn]
  exact ⟨hpos, hneg, by linarith⟩

end

end Papers.arxiv_2504_21156
