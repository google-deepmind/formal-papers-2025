module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Lager, Gilles Mordant, Amit Moscovich,
   "Quantifying the noise sensitivity of the Wasserstein metric for images", arXiv:2510.01015
   (v3), https://arxiv.org/abs/2510.01015. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2510_01015.Defs
public import Papers.arxiv_2510_01015.TorusGrid
public import Papers.arxiv_2510_01015.DyadicPartition
public import Papers.arxiv_2510_01015.NoiseModel

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Single-Image Signed Wasserstein Lower Bounds and Two-Noise Helpers

Formalizes the two-independent-noise lower bounds for Theorems 3.4 and 3.5 of Lager, Mordant,
and Moscovich (`arXiv:2510.01015v3`, `ICML_camera_ready_for_arxiv.tex`), together with shared
two-noise measurability, integrability, and fractional half-normal moment lemmas on
`Papers.arxiv_2510_01015.TorusGrid n`.

## Main declarations

- **Two-noise measurability, pathwise reduction, and integrability**:
  `Papers.arxiv_2510_01015.measurable_signedWassersteinDist_same_image_two_noises`,
  `Papers.arxiv_2510_01015.signedWassersteinDist_same_image_two_noises_le_sub`,
  `Papers.arxiv_2510_01015.integrable_signedWassersteinDist_same_image_two_noises_rpow`, and
  `Papers.arxiv_2510_01015.integrable_signedWassersteinDist_same_image_two_noises`.
- **Two-noise $W_1^\pm$ identity and Theorem 3.4 lower bound**:
  `Papers.arxiv_2510_01015.thm_w1_between_measure_and_noisy_counterpart_eq` and
  `Papers.arxiv_2510_01015.thm_w1_between_measure_and_noisy_counterpart_ge`.
- **Fractional half-normal moment and Theorem 3.5 lower bound**:
  `Papers.arxiv_2510_01015.integral_max_zero_rpow_gaussianReal` and
  `Papers.arxiv_2510_01015.thm_wavBound1Pic_ge`.

## Source correspondence

- `ICML_camera_ready_for_arxiv.tex` (`arXiv:2510.01015v3`):
  - Section 3.3 and Appendix A (`ICML_camera_ready_for_arxiv.tex:848-1138`):
    - Theorem 3.4 (`ICML_camera_ready_for_arxiv.tex:331-340`, equality and lower bound):
      `thm_w1_between_measure_and_noisy_counterpart_eq` and
      `thm_w1_between_measure_and_noisy_counterpart_ge`.
    - Theorem 3.5 (`ICML_camera_ready_for_arxiv.tex:347-371`, lower bound):
      `thm_wavBound1Pic_ge`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_01015

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Two-noise measurability, pathwise reduction, and integrability -/

section TwoNoiseIntegrability

/-- Measurability of `(v₁, v₂) ↦ W_q^±(μ + v₁, μ + v₂)` (`0 < q`) on pairs of grid noises. -/
theorem measurable_signedWassersteinDist_same_image_two_noises {n : ℕ} {q : ℝ} (hq : 0 < q)
    (μ : TorusGrid n → ℝ) :
    Measurable fun z : EuclideanSpace ℝ (TorusGrid n) × EuclideanSpace ℝ (TorusGrid n) ↦
      signedWassersteinDist (ENNReal.ofReal q)
        (discreteSignedMeasure (fun x ↦ μ x + z.1 x))
        (discreteSignedMeasure (fun x ↦ μ x + z.2 x)) := by
  have ha_cont (x : TorusGrid n) :
      Continuous fun z : EuclideanSpace ℝ (TorusGrid n) × EuclideanSpace ℝ (TorusGrid n) ↦
        max (μ x + z.1 x) 0 + max (-(μ x + z.2 x)) 0 :=
    ((continuous_const.add
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) x).comp continuous_fst)).max continuous_const).add
      ((continuous_const.add
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) x).comp continuous_snd)).neg.max continuous_const)
  have hb_cont (y : TorusGrid n) :
      Continuous fun z : EuclideanSpace ℝ (TorusGrid n) × EuclideanSpace ℝ (TorusGrid n) ↦
        max (μ y + z.2 y) 0 + max (-(μ y + z.1 y)) 0 :=
    ((continuous_const.add
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) y).comp continuous_snd)).max continuous_const).add
      ((continuous_const.add
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) y).comp continuous_fst)).neg.max continuous_const)
  have hm := measurable_wassersteinDist_gridMeasure
    (E := EuclideanSpace ℝ (TorusGrid n) × EuclideanSpace ℝ (TorusGrid n)) hq
    (a := fun z x ↦ max (μ x + z.1 x) 0 + max (-(μ x + z.2 x)) 0)
    (b := fun z y ↦ max (μ y + z.2 y) 0 + max (-(μ y + z.1 y)) 0)
    ha_cont hb_cont
    (fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _))
    (fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _))
  have heq : (fun z : EuclideanSpace ℝ (TorusGrid n) × EuclideanSpace ℝ (TorusGrid n) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal q)
        (gridMeasure fun x ↦ max (μ x + z.1 x) 0 + max (-(μ x + z.2 x)) 0)
        (gridMeasure fun y ↦ max (μ y + z.2 y) 0 + max (-(μ y + z.1 y)) 0)).toReal) =
      fun z : EuclideanSpace ℝ (TorusGrid n) × EuclideanSpace ℝ (TorusGrid n) ↦
        signedWassersteinDist (ENNReal.ofReal q)
          (discreteSignedMeasure (fun x ↦ μ x + z.1 x))
          (discreteSignedMeasure (fun x ↦ μ x + z.2 x)) := by
    funext z
    rw [signedWassersteinDist_discreteSignedMeasure, splitPosPartMeasure_def,
      splitNegPartMeasure_def, gridMeasure_add_posParts, gridMeasure_add_posParts]
    rfl
  rwa [heq] at hm

/-- Pathwise overlap-dropping reduction `W_q^±(μ + v₁, μ + v₂) ≤ W_q((v₁ - v₂)_+, (v₁ - v₂)_-)`
for any two noises `v₁, v₂` on `TorusGrid n` with equal total sum. -/
theorem signedWassersteinDist_same_image_two_noises_le_sub {n : ℕ} (q : ℝ≥0∞)
    (μ : TorusGrid n → ℝ) {v₁ v₂ : EuclideanSpace ℝ (TorusGrid n)}
    (hsum : ∑ x : TorusGrid n, v₁ x = ∑ x : TorusGrid n, v₂ x) :
    signedWassersteinDist q
        (discreteSignedMeasure (fun x ↦ μ x + v₁ x))
        (discreteSignedMeasure (fun x ↦ μ x + v₂ x)) ≤
      (TauCeti.wassersteinEDist q
        (gridMeasure (v₁ - v₂).ofLp) (gridMeasure (-(v₁ - v₂).ofLp))).toReal := by
  have h1 : discreteSignedMeasure (fun x ↦ μ x + v₁ x) =
      discreteSignedMeasure μ + discreteSignedMeasure v₁.ofLp := by
    rw [← discreteSignedMeasure_add]; rfl
  have h2 : discreteSignedMeasure (fun x ↦ μ x + v₂ x) =
      discreteSignedMeasure μ + discreteSignedMeasure v₂.ofLp := by
    rw [← discreteSignedMeasure_add]; rfl
  have hv_mass : discreteSignedMeasure v₁.ofLp Set.univ =
      discreteSignedMeasure v₂.ofLp Set.univ := by
    rw [discreteSignedMeasure_univ, discreteSignedMeasure_univ]; exact hsum
  have hsub : (discreteSignedMeasure μ + discreteSignedMeasure v₁.ofLp) -
      (discreteSignedMeasure μ + discreteSignedMeasure v₂.ofLp) =
      discreteSignedMeasure (v₁ - v₂).ofLp := by
    have hdiff : (discreteSignedMeasure μ + discreteSignedMeasure v₁.ofLp) -
        (discreteSignedMeasure μ + discreteSignedMeasure v₂.ofLp) =
        discreteSignedMeasure v₁.ofLp - discreteSignedMeasure v₂.ofLp := by abel
    rw [hdiff, ← discreteSignedMeasure_sub]; rfl
  rw [h1, h2]
  refine (signedWassersteinDist_add_le_sub_of_boundedSpace q rfl hv_mass).trans_eq ?_
  rw [hsub, ← gridMeasure_eq_posPart, ← gridMeasure_neg_eq_negPart]

private lemma wassersteinDist_rpow_noise_le_diam_sum {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 0 < q)
    {v : EuclideanSpace ℝ (TorusGrid n)} (hv : ∑ x : TorusGrid n, v x = 0) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal q)
      (gridMeasure v.ofLp) (gridMeasure (-v.ofLp))).toReal ^ q ≤
      (√2 / 2) ^ q * ∑ x : TorusGrid n, |v x| := by
  have hmass : gridMeasure v.ofLp Set.univ = gridMeasure (-v.ofLp) Set.univ := by
    have h := (splitPosPartMeasure_univ_eq_splitNegPartMeasure_univ_iff v.ofLp 0).2
      (by simpa using hv)
    simpa [splitPosPartMeasure_def, splitNegPartMeasure_def, gridMeasure_def] using h
  have hbound := MeasureTheory.wassersteinDist_rpow_le_of_isMultiscalePartition measurable_edist
    hq hmass ((isMultiscalePartition_torusDyadicCell hn).of_le (Nat.zero_le _))
  simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero, add_zero,
    torusDyadicRadius_zero] at hbound
  have hmass_le : (gridMeasure v.ofLp Set.univ).toReal ≤ ∑ x : TorusGrid n, |v x| := by
    rw [gridMeasure_univ, ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rcases le_total (v x) 0 with hx | hx
    · simp [ENNReal.ofReal_of_nonpos hx, abs_nonneg]
    · rw [ENNReal.toReal_ofReal hx, abs_of_nonneg hx]
  exact hbound.trans (mul_le_mul_of_nonneg_left hmass_le (Real.rpow_nonneg (by positivity) q))

/-- Integrability of `W_q^±(μ + ε₁, μ + ε₂) ^ q` (`0 < q`, `2 ≤ n`) for two zero-sum Gaussian
noises `ε₁, ε₂` on `TorusGrid n`. -/
theorem integrable_signedWassersteinDist_same_image_two_noises_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 0 < q)
    {ε₁ ε₂ : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ₁ σ₂ : ℝ} (μ : TorusGrid n → ℝ)
    (hε₁ : HasLaw ε₁ (zeroSumGaussian (TorusGrid n) σ₁) P)
    (hε₂ : HasLaw ε₂ (zeroSumGaussian (TorusGrid n) σ₂) P) :
    Integrable (fun ω ↦ signedWassersteinDist (ENNReal.ofReal q)
      (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
      (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ^ q) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ signedWassersteinDist (ENNReal.ofReal q)
      (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
      (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ^ q) P :=
    (((measurable_signedWassersteinDist_same_image_two_noises hq μ).pow_const q).comp_aemeasurable
      (hε₁.aemeasurable.prodMk hε₂.aemeasurable)).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ (√2 / 2) ^ q *
      (∑ x : TorusGrid n, |ε₁ ω x| + ∑ x : TorusGrid n, |ε₂ ω x|)) P :=
    ((integrable_sum_abs_hasLaw hε₁).add (integrable_sum_abs_hasLaw hε₂)).const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards [prop_noise_model_properties_sum_zero hn hε₁,
    prop_noise_model_properties_sum_zero hn hε₂] with ω hω₁ hω₂
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (signedWassersteinDist_nonneg _ _ _) _)]
  have hsum_diff : ∑ x : TorusGrid n, (ε₁ ω - ε₂ ω) x = 0 := by
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib, hω₁, hω₂, sub_self]
  have habs_le : ∑ x : TorusGrid n, |(ε₁ ω - ε₂ ω) x| ≤
      ∑ x : TorusGrid n, |ε₁ ω x| + ∑ x : TorusGrid n, |ε₂ ω x| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ ↦ by simpa [PiLp.sub_apply] using abs_sub (ε₁ ω x) (ε₂ ω x)
  calc signedWassersteinDist (ENNReal.ofReal q)
        (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
        (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ^ q
      ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal q)
          (gridMeasure (ε₁ ω - ε₂ ω).ofLp) (gridMeasure (-(ε₁ ω - ε₂ ω).ofLp))).toReal ^ q :=
        Real.rpow_le_rpow (signedWassersteinDist_nonneg _ _ _)
          (signedWassersteinDist_same_image_two_noises_le_sub (ENNReal.ofReal q) μ
            (hω₁.trans hω₂.symm)) hq.le
    _ ≤ (√2 / 2) ^ q * ∑ x : TorusGrid n, |(ε₁ ω - ε₂ ω) x| :=
        wassersteinDist_rpow_noise_le_diam_sum hn hq hsum_diff
    _ ≤ (√2 / 2) ^ q * (∑ x : TorusGrid n, |ε₁ ω x| + ∑ x : TorusGrid n, |ε₂ ω x|) :=
        mul_le_mul_of_nonneg_left habs_le (Real.rpow_nonneg (by positivity) q)

/-- Integrability of `W_q^±(μ + ε₁, μ + ε₂)` (`1 ≤ q`, `2 ≤ n`) for two zero-sum Gaussian
noises `ε₁, ε₂` on `TorusGrid n`. -/
theorem integrable_signedWassersteinDist_same_image_two_noises
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 1 ≤ q)
    {ε₁ ε₂ : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ₁ σ₂ : ℝ} (μ : TorusGrid n → ℝ)
    (hε₁ : HasLaw ε₁ (zeroSumGaussian (TorusGrid n) σ₁) P)
    (hε₂ : HasLaw ε₂ (zeroSumGaussian (TorusGrid n) σ₂) P) :
    Integrable (fun ω ↦ signedWassersteinDist (ENNReal.ofReal q)
      (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
      (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x))) P := by
  have _ : IsProbabilityMeasure P := hε₁.isProbabilityMeasure
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hmeas : AEStronglyMeasurable (fun ω ↦ signedWassersteinDist (ENNReal.ofReal q)
      (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
      (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x))) P :=
    ((measurable_signedWassersteinDist_same_image_two_noises hq_pos μ).comp_aemeasurable
      (hε₁.aemeasurable.prodMk hε₂.aemeasurable)).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ (1 : ℝ) + signedWassersteinDist (ENNReal.ofReal q)
      (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
      (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ^ q) P :=
    (integrable_const (1 : ℝ)).add
      (integrable_signedWassersteinDist_same_image_two_noises_rpow hn hq_pos μ hε₁ hε₂)
  refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  set d := signedWassersteinDist (ENNReal.ofReal q)
    (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
    (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x))
  have hd_nn : 0 ≤ d := signedWassersteinDist_nonneg _ _ _
  rw [Real.norm_of_nonneg hd_nn]
  rcases le_total d 1 with hd1 | hd1
  · linarith [Real.rpow_nonneg hd_nn q]
  · have hpow : d ≤ d ^ q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd1 hq
    linarith

end TwoNoiseIntegrability

/-! ### 2. Two-noise $W_1^\pm$ identity and Theorem 3.4 lower bound -/

section SingleImageW1Lower

/-- Pathwise expectation identity between `W_1^±(μ + ε₁, μ + ε₂)` and
`W_1((ε₁ - ε₂)_+, (ε₁ - ε₂)_-)` under zero-sum Gaussian pixel noises (`2 ≤ n`). -/
theorem thm_w1_between_measure_and_noisy_counterpart_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n)
    {ε₁ ε₂ : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ} (μ : TorusGrid n → ℝ)
    (hε₁ : HasLaw ε₁ (zeroSumGaussian (TorusGrid n) σ) P)
    (hε₂ : HasLaw ε₂ (zeroSumGaussian (TorusGrid n) σ) P) :
    ∫ ω, signedWassersteinDist 1
        (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
        (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ∂P =
      ∫ ω, (TauCeti.wassersteinEDist 1
        (gridMeasure ((ε₁ - ε₂) ω).ofLp) (gridMeasure (-((ε₁ - ε₂) ω).ofLp))).toReal ∂P := by
  refine integral_congr_ae ?_
  filter_upwards [prop_noise_model_properties_sum_zero hn hε₁,
    prop_noise_model_properties_sum_zero hn hε₂] with ω hω₁ hω₂
  have hmass : discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x) Set.univ =
      discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x) Set.univ := by
    rw [discreteSignedMeasure_univ, discreteSignedMeasure_univ, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hω₁, hω₂]
  have hsub : discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x) -
      discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x) =
      discreteSignedMeasure ((ε₁ - ε₂) ω).ofLp := by
    rw [← discreteSignedMeasure_sub]; congr 1; funext x; simp [Pi.sub_apply]
  rw [signedWassersteinDist_def,
    signedWassersteinEDist_one_eq_jordanDecomposition_of_boundedSpace hmass, hsub,
    ← gridMeasure_eq_posPart, ← gridMeasure_neg_eq_negPart]

private lemma integral_gridMeasure_eq_sum_max {n : ℕ} (a f : TorusGrid n → ℝ) :
    ∫ x, f x ∂gridMeasure a = ∑ x : TorusGrid n, max (a x) 0 * f x := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [measureReal_def, gridMeasure_apply, smul_eq_mul]
  have hind : ∑ y : TorusGrid n, ({x} : Set (TorusGrid n)).indicator
      (fun z ↦ ENNReal.ofReal (a z)) y = ENNReal.ofReal (a x) := by
    classical
    simp [Set.indicator_apply]
  rw [hind]
  rcases le_total (a x) 0 with hx | hx
  · simp [ENNReal.ofReal_of_nonpos hx, max_eq_right hx]
  · rw [ENNReal.toReal_ofReal hx, max_eq_left hx]

private lemma one_div_two_mul_sum_abs_le_wassersteinDist_one {n : ℕ}
    {v : EuclideanSpace ℝ (TorusGrid n)} (hv : ∑ x : TorusGrid n, v x = 0) :
    1 / (2 * (n : ℝ)) * ∑ x : TorusGrid n, |v x| ≤
      (TauCeti.wassersteinEDist 1 (gridMeasure v.ofLp) (gridMeasure (-v.ofLp))).toReal := by
  let f : TorusGrid n → ℝ := fun x ↦ if 0 ≤ v x then 1 / (2 * (n : ℝ)) else -(1 / (2 * (n : ℝ)))
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hsep : 1 / (n : ℝ) ≤ dist x y := torusGrid_one_div_le_dist_of_ne hxy
      have hn_nn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
      have hdist_f : dist (f x) (f y) ≤ 1 / (n : ℝ) := by
        rw [Real.dist_eq]; dsimp only [f]
        split_ifs
        · simp
        · rw [show 1 / (2 * (n : ℝ)) - -(1 / (2 * (n : ℝ))) = 1 / (n : ℝ) by ring,
            abs_of_nonneg hn_nn]
        · rw [show -(1 / (2 * (n : ℝ))) - 1 / (2 * (n : ℝ)) = -(1 / (n : ℝ)) by ring,
            abs_neg, abs_of_nonneg hn_nn]
        · simp
      exact hdist_f.trans hsep
  have hmass : discreteSignedMeasure v.ofLp Set.univ =
      (0 : SignedMeasure (TorusGrid n)) Set.univ := by
    rw [discreteSignedMeasure_univ]; simpa using hv
  have hkr : ENNReal.ofReal (∫ x, f x ∂gridMeasure v.ofLp - ∫ x, f x ∂gridMeasure (-v.ofLp)) ≤
      TauCeti.wassersteinEDist 1 (gridMeasure v.ofLp) (gridMeasure (-v.ofLp)) := by
    have hsup := signedWassersteinEDist_one_eq_iSup_of_boundedSpace (X := TorusGrid n) hmass
    have hle : ENNReal.ofReal
        ((∫ x, f x ∂(discreteSignedMeasure v.ofLp).toJordanDecomposition.posPart -
            ∫ x, f x ∂(discreteSignedMeasure v.ofLp).toJordanDecomposition.negPart) -
          (∫ x, f x ∂(0 : SignedMeasure (TorusGrid n)).toJordanDecomposition.posPart -
            ∫ x, f x ∂(0 : SignedMeasure (TorusGrid n)).toJordanDecomposition.negPart)) ≤
        signedWassersteinEDist 1 (discreteSignedMeasure v.ofLp) 0 := by
      rw [hsup]; exact le_iSup₂_of_le f hf_lip le_rfl
    rw [signedWassersteinEDist_def, SignedMeasure.toJordanDecomposition_zero,
      JordanDecomposition.zero_posPart, JordanDecomposition.zero_negPart,
      integral_zero_measure, sub_self, sub_zero, add_zero, zero_add,
      ← gridMeasure_eq_posPart, ← gridMeasure_neg_eq_negPart] at hle
    exact hle
  have hval : ∫ x, f x ∂gridMeasure v.ofLp - ∫ x, f x ∂gridMeasure (-v.ofLp) =
      1 / (2 * (n : ℝ)) * ∑ x : TorusGrid n, |v x| := by
    rw [integral_gridMeasure_eq_sum_max, integral_gridMeasure_eq_sum_max,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [f, Pi.neg_apply]
    split_ifs with hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx), zero_mul, sub_zero, abs_of_nonneg hx]
      ring
    · have hx' : v x ≤ 0 := le_of_not_ge hx
      rw [max_eq_right hx', max_eq_left (neg_nonneg.2 hx'), zero_mul, zero_sub, abs_of_nonpos hx']
      ring
  have hfin : TauCeti.wassersteinEDist 1 (gridMeasure v.ofLp) (gridMeasure (-v.ofLp)) ≠ ⊤ := by
    have hne := signedWassersteinEDist_ne_top (X := TorusGrid n) 1 hmass
    rw [signedWassersteinEDist_def, SignedMeasure.toJordanDecomposition_zero,
      JordanDecomposition.zero_posPart, JordanDecomposition.zero_negPart, add_zero, zero_add,
      ← gridMeasure_eq_posPart, ← gridMeasure_neg_eq_negPart] at hne
    exact hne
  have hnn : 0 ≤ 1 / (2 * (n : ℝ)) * ∑ x : TorusGrid n, |v x| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [hval] at hkr
  exact (ENNReal.toReal_ofReal hnn).symm.trans_le (ENNReal.toReal_mono hfin hkr)

/-- Theorem 3.4 lower bound on expected $W_1^\pm(\mu + \varepsilon_1, \mu + \varepsilon_2)$
for independent zero-sum Gaussian pixel noises (`2 ≤ n`, `0 ≤ σ`, arbitrary `μ`). -/
theorem thm_w1_between_measure_and_noisy_counterpart_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n)
    {ε₁ ε₂ : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (μ : TorusGrid n → ℝ)
    (hindep : ProbabilityTheory.IndepFun ε₁ ε₂ P)
    (hε₁ : ProbabilityTheory.HasLaw ε₁ (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P)
    (hε₂ : ProbabilityTheory.HasLaw ε₂ (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    (n : ℝ) * σ / √Real.pi ≤
      ∫ ω, signedWassersteinDist 1
        (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
        (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ∂P := by
  have hdiff_law : HasLaw (ε₁ - ε₂) (zeroSumGaussian (TorusGrid n) (√2 * σ)) P :=
    hindep.hasLaw_sub_zeroSumGaussian hε₁ hε₂
  rw [thm_w1_between_measure_and_noisy_counterpart_eq hn μ hε₁ hε₂]
  have hint_lhs : Integrable (fun ω ↦ 1 / (2 * (n : ℝ)) *
      ∑ x : TorusGrid n, |(ε₁ - ε₂) ω x|) P :=
    (integrable_sum_abs_hasLaw hdiff_law).const_mul _
  have hint_rhs : Integrable (fun ω ↦ (TauCeti.wassersteinEDist 1
      (gridMeasure ((ε₁ - ε₂) ω).ofLp) (gridMeasure (-((ε₁ - ε₂) ω).ofLp))).toReal) P := by
    simpa only [ENNReal.ofReal_one, Real.rpow_one] using
      integrable_wassersteinDist_noise_rpow hn one_pos hdiff_law
  have hae : ∀ᵐ ω ∂P, 1 / (2 * (n : ℝ)) * ∑ x : TorusGrid n, |(ε₁ - ε₂) ω x| ≤
      (TauCeti.wassersteinEDist 1
        (gridMeasure ((ε₁ - ε₂) ω).ofLp) (gridMeasure (-((ε₁ - ε₂) ω).ofLp))).toReal := by
    filter_upwards [prop_noise_model_properties_sum_zero hn hdiff_law] with ω hω
    exact one_div_two_mul_sum_abs_le_wassersteinDist_one hω
  have hmono := integral_mono_ae hint_lhs hint_rhs hae
  have hcalc : ∫ ω, 1 / (2 * (n : ℝ)) * ∑ x : TorusGrid n, |(ε₁ - ε₂) ω x| ∂P =
      (n : ℝ) * σ / √Real.pi := by
    rw [integral_const_mul, hdiff_law.integral_sum_abs (by positivity),
      fintype_card_torusGrid, Nat.cast_pow, Real.sqrt_div zero_le_two]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    calc 1 / (2 * (n : ℝ)) * ((n : ℝ) ^ 2 * (√2 / √Real.pi) * (√2 * σ))
        = (n : ℝ) ^ 2 / (2 * (n : ℝ)) * ((√2 * √2) * σ / √Real.pi) := by ring
      _ = (n : ℝ) ^ 2 / (2 * (n : ℝ)) * (2 * σ / √Real.pi) := by rw [hsq]
      _ = (n : ℝ) * σ / √Real.pi := by field_simp [hn_ne]
  exact hcalc ▸ hmono

end SingleImageW1Lower

/-! ### 3. Fractional half-normal moment and Theorem 3.5 lower bound -/

section SingleImageWpLower

/-- Fractional positive-part moment of a centered real Gaussian distribution (`0 < r`):
`𝔼[(max X 0) ^ r] = (2 * v) ^ (r / 2) * Γ((r + 1) / 2) / (2 * √π)` for `X ∼ N(0, v)`. -/
theorem integral_max_zero_rpow_gaussianReal (v : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, (max x 0) ^ r ∂gaussianReal 0 v =
      (2 * (v : ℝ)) ^ (r / 2) * Real.Gamma ((r + 1) / 2) / (2 * √Real.pi) := by
  by_cases hv : v = 0
  · subst hv
    simp only [gaussianReal_zero_var, integral_dirac, max_self, Real.zero_rpow hr.ne',
      NNReal.coe_zero, mul_zero, Real.zero_rpow (by positivity : r / 2 ≠ 0), zero_mul, zero_div]
  · have hv' : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
    have hv₂ : 0 < 2 * (v : ℝ) := mul_pos two_pos hv'
    have hb : 0 < (2 * (v : ℝ))⁻¹ := inv_pos.2 hv₂
    have hind : (fun x : ℝ ↦ (max x 0) ^ r * Real.exp (-(2 * (v : ℝ))⁻¹ * x ^ 2)) =
        (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ x ^ r * Real.exp (-(2 * (v : ℝ))⁻¹ * x ^ 2)) := by
      funext x
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem hx, max_eq_left hx.le]
      · rw [Set.indicator_of_notMem hx, max_eq_right (not_lt.1 hx), Real.zero_rpow hr.ne', zero_mul]
    have hgamma : ∫ x in Set.Ioi (0 : ℝ), x ^ r * Real.exp (-(2 * (v : ℝ))⁻¹ * x ^ 2) =
        (2 * (v : ℝ))⁻¹ ^ (-(r + 1) / 2) * (1 / 2) * Real.Gamma ((r + 1) / 2) := by
      have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := r) (b := (2 * (v : ℝ))⁻¹)
        two_pos (by linarith) hb
      rw [← h]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Real.rpow_two]
    calc ∫ x : ℝ, (max x 0) ^ r ∂gaussianReal 0 v
        = ∫ x : ℝ, gaussianPDFReal 0 v x * (max x 0) ^ r :=
          integral_gaussianReal_eq_integral_smul hv
      _ = (√(2 * Real.pi * (v : ℝ)))⁻¹ *
            ∫ x : ℝ, (max x 0) ^ r * Real.exp (-(2 * (v : ℝ))⁻¹ * x ^ 2) := by
          rw [← integral_const_mul]; congr 1; funext x; rw [gaussianPDFReal]; simp only [sub_zero]
          have hexp : -(x ^ 2) / (2 * (v : ℝ)) = -(2 * (v : ℝ))⁻¹ * x ^ 2 := by field_simp
          rw [hexp]; ring
      _ = (√(2 * Real.pi * (v : ℝ)))⁻¹ *
            ((2 * (v : ℝ))⁻¹ ^ (-(r + 1) / 2) * (1 / 2) * Real.Gamma ((r + 1) / 2)) := by
          rw [hind, integral_indicator measurableSet_Ioi, hgamma]
      _ = (2 * (v : ℝ)) ^ (r / 2) * Real.Gamma ((r + 1) / 2) / (2 * √Real.pi) := by
          have hrad : 2 * Real.pi * (v : ℝ) = Real.pi * (2 * (v : ℝ)) := by ring
          have hneg : -(r + 1) / 2 = -((r + 1) / 2) := by ring
          have hsplit : (r + 1) / 2 = r / 2 + 1 / 2 := by ring
          rw [hrad, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow (2 * (v : ℝ)),
            hneg, Real.inv_rpow hv₂.le, Real.rpow_neg hv₂.le, inv_inv,
            hsplit, Real.rpow_add hv₂]
          have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
          have hv_ne : (2 * (v : ℝ)) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hv₂ _).ne'
          field_simp [hpi_ne, hv_ne]

private lemma splitNeg_sub_splitPos_singleton {n : ℕ} (μ e₁ e₂ : TorusGrid n → ℝ)
    (x : TorusGrid n) :
    splitNegPartMeasure (fun y ↦ μ y + e₁ y) (fun y ↦ μ y + e₂ y) {x} -
      splitPosPartMeasure (fun y ↦ μ y + e₁ y) (fun y ↦ μ y + e₂ y) {x} =
      ENNReal.ofReal (max (e₂ x - e₁ x) 0) := by
  have hsingle (g : TorusGrid n → ℝ) : gridMeasure g {x} = ENNReal.ofReal (max (g x) 0) := by
    classical
    rw [gridMeasure_apply]
    have hsum : ∑ y : TorusGrid n, ({x} : Set (TorusGrid n)).indicator
        (fun z ↦ ENNReal.ofReal (g z)) y = ENNReal.ofReal (g x) := by simp [Set.indicator_apply]
    rw [hsum]
    rcases le_total (g x) 0 with h | h
    · simp [ENNReal.ofReal_of_nonpos h, max_eq_right h]
    · rw [max_eq_left h]
  rw [splitNegPartMeasure_apply, splitPosPartMeasure_apply, hsingle, hsingle, hsingle, hsingle,
    ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
    ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
    ← ENNReal.ofReal_sub _ (add_nonneg (le_max_right _ _) (le_max_right _ _))]
  have hdiff : (max (μ x + e₂ x) 0 + max ((-fun y ↦ μ y + e₁ y) x) 0) -
      (max (μ x + e₁ x) 0 + max ((-fun y ↦ μ y + e₂ y) x) 0) = e₂ x - e₁ x := by
    simp only [Pi.neg_apply]
    rcases le_total (μ x + e₁ x) 0 with h1 | h1 <;>
      rcases le_total (μ x + e₂ x) 0 with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2, max_eq_left (neg_nonneg.2 h1),
        max_eq_left (neg_nonneg.2 h2)]; ring
    · rw [max_eq_right h1, max_eq_left h2, max_eq_left (neg_nonneg.2 h1),
        max_eq_right (neg_nonpos.2 h2)]; ring
    · rw [max_eq_left h1, max_eq_right h2, max_eq_right (neg_nonpos.2 h1),
        max_eq_left (neg_nonneg.2 h2)]; ring
    · rw [max_eq_left h1, max_eq_left h2, max_eq_right (neg_nonpos.2 h1),
        max_eq_right (neg_nonpos.2 h2)]; ring
  rw [hdiff]
  rcases le_total (e₂ x - e₁ x) 0 with h | h
  · simp [ENNReal.ofReal_of_nonpos h, max_eq_right h]
  · rw [max_eq_left h]

private lemma sum_posPart_le_coupling_offDiag {n : ℕ} (μ e₁ e₂ : TorusGrid n → ℝ)
    {π : Measure (TorusGrid n × TorusGrid n)}
    (hπ : TauCeti.IsCoupling π
      (splitPosPartMeasure (fun y ↦ μ y + e₁ y) (fun y ↦ μ y + e₂ y))
      (splitNegPartMeasure (fun y ↦ μ y + e₁ y) (fun y ↦ μ y + e₂ y))) :
    ENNReal.ofReal (∑ x : TorusGrid n, max (e₂ x - e₁ x) 0) ≤
      π {z : TorusGrid n × TorusGrid n | z.1 ≠ z.2} := by
  let S := splitPosPartMeasure (fun y ↦ μ y + e₁ y) (fun y ↦ μ y + e₂ y)
  let T := splitNegPartMeasure (fun y ↦ μ y + e₁ y) (fun y ↦ μ y + e₂ y)
  let A : TorusGrid n → Set (TorusGrid n × TorusGrid n) :=
    fun x ↦ ({y : TorusGrid n | y ≠ x}) ×ˢ ({x} : Set (TorusGrid n))
  have hA_meas (x : TorusGrid n) : MeasurableSet (A x) :=
    ((measurableSet_singleton x).compl).prod (measurableSet_singleton x)
  have hstep (x : TorusGrid n) : ENNReal.ofReal (max (e₂ x - e₁ x) 0) ≤ π (A x) := by
    rw [← splitNeg_sub_splitPos_singleton μ e₁ e₂ x, tsub_le_iff_left]
    have hdisj : Disjoint (({x} : Set (TorusGrid n)) ×ˢ ({x} : Set (TorusGrid n))) (A x) := by
      rw [Set.disjoint_left]; intro z hz1 hz2; exact hz2.1 hz1.1
    have hunion : (({x} : Set (TorusGrid n)) ×ˢ ({x} : Set (TorusGrid n))) ∪ A x =
        Set.univ ×ˢ ({x} : Set (TorusGrid n)) := by
      ext z
      simp only [A, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, true_and]
      change (z.1 = x ∧ z.2 = x) ∨ (z.1 ≠ x ∧ z.2 = x) ↔ z.2 = x
      tauto
    have hT : T {x} = π (({x} : Set (TorusGrid n)) ×ˢ ({x} : Set (TorusGrid n))) + π (A x) := by
      have hsnd : π (Set.univ ×ˢ ({x} : Set (TorusGrid n))) = T {x} := by
        dsimp only [T]
        rw [← hπ.snd_eq, Measure.snd_apply (measurableSet_singleton x)]
        congr 1; ext ⟨a, b⟩; simp
      rw [← hsnd, ← hunion, measure_union hdisj (hA_meas x)]
    have hdiag_le : π (({x} : Set (TorusGrid n)) ×ˢ ({x} : Set (TorusGrid n))) ≤ S {x} := by
      have hfst : π (({x} : Set (TorusGrid n)) ×ˢ Set.univ) = S {x} := by
        dsimp only [S]
        rw [← hπ.fst_eq, Measure.fst_apply (measurableSet_singleton x)]
        congr 1; ext ⟨a, b⟩; simp
      rw [← hfst]
      exact measure_mono (Set.prod_mono Subset.rfl (Set.subset_univ _))
    rw [hT]; exact add_le_add_left hdiag_le _
  have hdisj_A : Pairwise fun x y : TorusGrid n ↦ Disjoint (A x) (A y) := by
    intro x y hxy; rw [Set.disjoint_left]; intro z hzx hzy; exact hxy (hzx.2.symm.trans hzy.2)
  have hsub_off : (⋃ x ∈ (Finset.univ : Finset (TorusGrid n)), A x) ⊆
      {z : TorusGrid n × TorusGrid n | z.1 ≠ z.2} := by
    intro z hz
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, A, Set.mem_prod,
      Set.mem_singleton_iff] at hz
    rcases hz with ⟨x, h1, h2⟩; change z.1 ≠ z.2; rw [h2]; exact h1
  calc ENNReal.ofReal (∑ x : TorusGrid n, max (e₂ x - e₁ x) 0)
      = ∑ x : TorusGrid n, ENNReal.ofReal (max (e₂ x - e₁ x) 0) :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ le_max_right _ _
    _ ≤ ∑ x : TorusGrid n, π (A x) := Finset.sum_le_sum fun x _ ↦ hstep x
    _ = π (⋃ x ∈ (Finset.univ : Finset (TorusGrid n)), A x) :=
        (measure_biUnion_finset (fun x _ y _ hxy ↦ hdisj_A hxy) fun x _ ↦ hA_meas x).symm
    _ ≤ π {z : TorusGrid n × TorusGrid n | z.1 ≠ z.2} := measure_mono hsub_off

private lemma signedWassersteinDist_ge_one_div_mul_sum_posPart_rpow {n : ℕ}
    {p : ℕ} (hp : 1 ≤ p) (μ : TorusGrid n → ℝ) {e₁ e₂ : TorusGrid n → ℝ}
    (he₁ : ∑ x : TorusGrid n, e₁ x = 0) (he₂ : ∑ x : TorusGrid n, e₂ x = 0) :
    1 / (n : ℝ) * (∑ x : TorusGrid n, max (e₂ x - e₁ x) 0) ^ (1 / (p : ℝ)) ≤
      signedWassersteinDist (ENNReal.ofReal (p : ℝ))
        (discreteSignedMeasure (fun x ↦ μ x + e₁ x))
        (discreteSignedMeasure (fun x ↦ μ x + e₂ x)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
  have hp_enn0 : ENNReal.ofReal (p : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hp_enn_top : ENNReal.ofReal (p : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
  have hsum_nn : 0 ≤ ∑ x : TorusGrid n, max (e₂ x - e₁ x) 0 :=
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have h_edist : ENNReal.ofReal (1 / (n : ℝ) *
        (∑ x : TorusGrid n, max (e₂ x - e₁ x) 0) ^ (1 / (p : ℝ))) ≤
      signedWassersteinEDist (ENNReal.ofReal (p : ℝ))
        (discreteSignedMeasure (fun x ↦ μ x + e₁ x))
        (discreteSignedMeasure (fun x ↦ μ x + e₂ x)) := by
    rw [signedWassersteinEDist_discreteSignedMeasure]
    refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0 hp_enn_top
        measurable_edist.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le]
    let D : Set (TorusGrid n × TorusGrid n) := {z | z.1 ≠ z.2}
    have hlint : ENNReal.ofReal (1 / (n : ℝ)) ^ (p : ℝ) *
        ENNReal.ofReal (∑ x : TorusGrid n, max (e₂ x - e₁ x) 0) ≤
        ∫⁻ z, ‖edist z.1 z.2‖ₑ ^ (p : ℝ) ∂π := by
      calc ENNReal.ofReal (1 / (n : ℝ)) ^ (p : ℝ) *
              ENNReal.ofReal (∑ x : TorusGrid n, max (e₂ x - e₁ x) 0)
          ≤ ENNReal.ofReal (1 / (n : ℝ)) ^ (p : ℝ) * π D :=
            mul_le_mul_right (sum_posPart_le_coupling_offDiag μ e₁ e₂ hπ) _
        _ = ∫⁻ _ in D, ENNReal.ofReal (1 / (n : ℝ)) ^ (p : ℝ) ∂π := by rw [setLIntegral_const]
        _ ≤ ∫⁻ z in D, ‖edist z.1 z.2‖ₑ ^ (p : ℝ) ∂π := by
            refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun z hz ↦ ?_)
            rw [eNorm_eq_self, edist_dist]
            exact ENNReal.rpow_le_rpow
              (ENNReal.ofReal_le_ofReal (torusGrid_one_div_le_dist_of_ne hz)) hp_pos.le
        _ ≤ ∫⁻ z, ‖edist z.1 z.2‖ₑ ^ (p : ℝ) ∂π := setLIntegral_le_lintegral D _
    calc ENNReal.ofReal (1 / (n : ℝ) *
            (∑ x : TorusGrid n, max (e₂ x - e₁ x) 0) ^ (1 / (p : ℝ)))
        = ENNReal.ofReal (1 / (n : ℝ)) *
            ENNReal.ofReal (∑ x : TorusGrid n, max (e₂ x - e₁ x) 0) ^ (1 / (p : ℝ)) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hsum_nn (by positivity)]
      _ = (ENNReal.ofReal (1 / (n : ℝ)) ^ (p : ℝ) *
            ENNReal.ofReal (∑ x : TorusGrid n, max (e₂ x - e₁ x) 0)) ^ (1 / (p : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      _ ≤ (∫⁻ z, ‖edist z.1 z.2‖ₑ ^ (p : ℝ) ∂π) ^ (1 / (p : ℝ)) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
  have hmass : discreteSignedMeasure (fun x ↦ μ x + e₁ x) Set.univ =
      discreteSignedMeasure (fun x ↦ μ x + e₂ x) Set.univ := by
    rw [discreteSignedMeasure_univ, discreteSignedMeasure_univ, Finset.sum_add_distrib,
      Finset.sum_add_distrib, he₁, he₂]
  have hfin := signedWassersteinEDist_ne_top (X := TorusGrid n) (ENNReal.ofReal (p : ℝ)) hmass
  have hlhs_nn : 0 ≤ 1 / (n : ℝ) * (∑ x : TorusGrid n, max (e₂ x - e₁ x) 0) ^ (1 / (p : ℝ)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hsum_nn _)
  exact (ENNReal.toReal_ofReal hlhs_nn).symm.trans_le (ENNReal.toReal_mono hfin h_edist)

private lemma rpow_sum_ge_card_mul_sum_rpow {n : ℕ} (hn : 2 ≤ n) {p : ℕ} (hp : 1 ≤ p)
    {a : TorusGrid n → ℝ} (ha : ∀ x, 0 ≤ a x) :
    (n : ℝ) ^ (2 / (p : ℝ) - 3) * ∑ x : TorusGrid n, (a x) ^ (1 / (p : ℝ)) ≤
      1 / (n : ℝ) * (∑ x : TorusGrid n, a x) ^ (1 / (p : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
  have hq0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have hq1 : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hp) hp_pos.le
  let w : TorusGrid n → ℝ := fun _ ↦ 1 / (n : ℝ) ^ 2
  have hw_nn : ∀ x ∈ (Finset.univ : Finset (TorusGrid n)), 0 ≤ w x := fun _ _ ↦ by positivity
  have hw_sum : ∑ x ∈ (Finset.univ : Finset (TorusGrid n)), w x = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, fintype_card_torusGrid, nsmul_eq_mul,
      Nat.cast_pow]
    field_simp [hn2_pos.ne']
  have hjensen := (Real.concaveOn_rpow hq0 hq1).le_map_sum hw_nn hw_sum (fun x _ ↦ ha x)
  simp only [w, smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hrhs_fac : (1 / (n : ℝ) ^ 2 * ∑ x : TorusGrid n, a x) ^ (1 / (p : ℝ)) =
      ((n : ℝ) ^ 2) ^ (-(1 / (p : ℝ))) * (∑ x : TorusGrid n, a x) ^ (1 / (p : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun x _ ↦ ha x),
      one_div, Real.inv_rpow hn2_pos.le, Real.rpow_neg hn2_pos.le]
  rw [hrhs_fac] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen
    (show 0 ≤ (1 / (n : ℝ)) * ((n : ℝ) ^ 2) ^ (1 / (p : ℝ)) by positivity)
  have hcancel_rhs : (1 / (n : ℝ)) * ((n : ℝ) ^ 2) ^ (1 / (p : ℝ)) *
      (((n : ℝ) ^ 2) ^ (-(1 / (p : ℝ))) * (∑ x : TorusGrid n, a x) ^ (1 / (p : ℝ))) =
      1 / (n : ℝ) * (∑ x : TorusGrid n, a x) ^ (1 / (p : ℝ)) := by
    rw [← mul_assoc, mul_assoc (1 / (n : ℝ)), ← Real.rpow_add hn2_pos, add_neg_cancel,
      Real.rpow_zero, mul_one]
  have hcancel_lhs : (1 / (n : ℝ)) * ((n : ℝ) ^ 2) ^ (1 / (p : ℝ)) *
      (1 / (n : ℝ) ^ 2 * ∑ x : TorusGrid n, (a x) ^ (1 / (p : ℝ))) =
      (n : ℝ) ^ (2 / (p : ℝ) - 3) * ∑ x : TorusGrid n, (a x) ^ (1 / (p : ℝ)) := by
    have hpow2 : ((n : ℝ) ^ 2) ^ (1 / (p : ℝ)) = (n : ℝ) ^ (2 / (p : ℝ)) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]
      congr 1; ring
    have hpow3 : (n : ℝ) ^ (2 / (p : ℝ) - 3) = (n : ℝ) ^ (2 / (p : ℝ)) / (n : ℝ) ^ 3 := by
      rw [Real.rpow_sub hn_pos, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow2, hpow3]; field_simp [hn_pos.ne']
  rwa [hcancel_lhs, hcancel_rhs] at hmul

private lemma half_normal_rpow_coeff {p : ℕ} (hp : 1 ≤ p) {σ : ℝ} (hσ : 0 ≤ σ) :
    (2 * (((√2 * σ) ^ 2).toNNReal : ℝ)) ^ (1 / (p : ℝ) / 2) *
        Real.Gamma ((1 / (p : ℝ) + 1) / 2) / (2 * √Real.pi) =
      2 ^ (1 / (p : ℝ) - 1) / √Real.pi * Real.Gamma (1 / (2 * (p : ℝ)) + 1 / 2) *
        σ ^ (1 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
  have harg : (1 / (p : ℝ) + 1) / 2 = 1 / (2 * (p : ℝ)) + 1 / 2 := by ring
  have hval : 2 * (((√2 * σ) ^ 2).toNNReal : ℝ) = 4 * σ ^ 2 := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hexp_half : 1 / (p : ℝ) / 2 = 1 / (2 * (p : ℝ)) := by ring
  have hpow4 : (4 : ℝ) ^ (1 / (2 * (p : ℝ))) = 2 ^ (1 / (p : ℝ)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    congr 1; field_simp [hp_pos.ne']
  have hpowσ : (σ ^ 2) ^ (1 / (2 * (p : ℝ))) = σ ^ (1 / (p : ℝ)) := by
    rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ, Nat.cast_ofNat]
    congr 1; field_simp [hp_pos.ne']
  have htwo_sub : (2 : ℝ) ^ (1 / (p : ℝ) - 1) = (2 : ℝ) ^ (1 / (p : ℝ)) / 2 := by
    rw [Real.rpow_sub two_pos, Real.rpow_one]
  rw [harg, hval, hexp_half, Real.mul_rpow (by norm_num) (sq_nonneg σ), hpow4, hpowσ, htwo_sub]
  ring

/-- Theorem 3.5 lower bound on expected $W_p^\pm(\mu + \varepsilon_1, \mu + \varepsilon_2)$ for
independent zero-sum Gaussian pixel noises (`2 ≤ n`, `1 ≤ p`, `0 ≤ σ`, arbitrary `μ`):
`C_p * n ^ (2 / p - 1) * σ ^ (1 / p) ≤ 𝔼[W_p^±(μ + ε₁, μ + ε₂)]`, where
`C_p = 2 ^ (1 / p - 1) / √π * Γ(1 / (2 * p) + 1 / 2)`. -/
theorem thm_wavBound1Pic_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {p : ℕ} (hp : 1 ≤ p)
    {ε₁ ε₂ : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (μ : TorusGrid n → ℝ)
    (hindep : ProbabilityTheory.IndepFun ε₁ ε₂ P)
    (hε₁ : ProbabilityTheory.HasLaw ε₁ (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P)
    (hε₂ : ProbabilityTheory.HasLaw ε₂ (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    2 ^ (1 / (p : ℝ) - 1) / √Real.pi * Real.Gamma (1 / (2 * (p : ℝ)) + 1 / 2) *
        (n : ℝ) ^ (2 / (p : ℝ) - 1) * σ ^ (1 / (p : ℝ)) ≤
      ∫ ω, signedWassersteinDist (ENNReal.ofReal (p : ℝ))
        (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
        (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ∂P := by
  have _ : IsProbabilityMeasure P := hε₁.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq_pos : 0 < 1 / (p : ℝ) := by positivity
  have hq1 : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 hp_pos.le
  have hdiff_law : HasLaw (ε₂ - ε₁) (zeroSumGaussian (TorusGrid n) (√2 * σ)) P :=
    hindep.symm.hasLaw_sub_zeroSumGaussian hε₂ hε₁
  have hint_coord (x : TorusGrid n) :
      Integrable (fun ω ↦ (max ((ε₂ - ε₁) ω x) 0) ^ (1 / (p : ℝ))) P := by
    have hx_law := hdiff_law.eval_zeroSumGaussian x
    have hmeas : AEStronglyMeasurable (fun ω ↦ (max ((ε₂ - ε₁) ω x) 0) ^ (1 / (p : ℝ))) P :=
      (((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hq_pos.le).measurable
        |>.comp_aemeasurable hx_law.aemeasurable).aestronglyMeasurable
    have habs_int : Integrable (fun ω ↦ |(ε₂ - ε₁) ω x|) P :=
      ((hx_law.memLp (memLp_id_gaussianReal' 1 (by simp))).integrable le_rfl).abs
    refine ((integrable_const (1 : ℝ)).add habs_int).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    have hmax_nn : 0 ≤ max ((ε₂ - ε₁) ω x) 0 := le_max_right _ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hmax_nn _)]
    dsimp only [Pi.add_apply]
    have hmax_le : max ((ε₂ - ε₁) ω x) 0 ≤ |(ε₂ - ε₁) ω x| :=
      max_le (le_abs_self _) (abs_nonneg _)
    rcases le_total (max ((ε₂ - ε₁) ω x) 0) 1 with h1 | h1
    · have hle := Real.rpow_le_one hmax_nn h1 hq_pos.le
      linarith [abs_nonneg ((ε₂ - ε₁) ω x)]
    · have hle := Real.rpow_le_rpow_of_exponent_le h1 hq1
      rw [Real.rpow_one] at hle; linarith
  have hint_lhs : Integrable (fun ω ↦ (n : ℝ) ^ (2 / (p : ℝ) - 3) *
      ∑ x : TorusGrid n, (max ((ε₂ - ε₁) ω x) 0) ^ (1 / (p : ℝ))) P :=
    (integrable_finsetSum Finset.univ fun x _ ↦ hint_coord x).const_mul _
  have hint_rhs : Integrable (fun ω ↦ signedWassersteinDist (ENNReal.ofReal (p : ℝ))
      (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
      (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x))) P :=
    integrable_signedWassersteinDist_same_image_two_noises hn hp1 μ hε₁ hε₂
  have hae : ∀ᵐ ω ∂P, (n : ℝ) ^ (2 / (p : ℝ) - 3) *
      ∑ x : TorusGrid n, (max ((ε₂ - ε₁) ω x) 0) ^ (1 / (p : ℝ)) ≤
      signedWassersteinDist (ENNReal.ofReal (p : ℝ))
        (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
        (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) := by
    filter_upwards [prop_noise_model_properties_sum_zero hn hε₁,
      prop_noise_model_properties_sum_zero hn hε₂] with ω hω₁ hω₂
    exact (rpow_sum_ge_card_mul_sum_rpow hn hp
      (a := fun x : TorusGrid n ↦ max (ε₂ ω x - ε₁ ω x) 0) (fun _ ↦ le_max_right _ _)).trans
      (signedWassersteinDist_ge_one_div_mul_sum_posPart_rpow hp μ hω₁ hω₂)
  have hmono := integral_mono_ae hint_lhs hint_rhs hae
  have hcoord_val (x : TorusGrid n) :
      ∫ ω, (max ((ε₂ - ε₁) ω x) 0) ^ (1 / (p : ℝ)) ∂P =
        2 ^ (1 / (p : ℝ) - 1) / √Real.pi * Real.Gamma (1 / (2 * (p : ℝ)) + 1 / 2) *
          σ ^ (1 / (p : ℝ)) := by
    have hx_law := hdiff_law.eval_zeroSumGaussian x
    have hf_meas : AEStronglyMeasurable (fun t : ℝ ↦ (max t 0) ^ (1 / (p : ℝ)))
        (gaussianReal 0 ((√2 * σ) ^ 2).toNNReal) :=
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hq_pos.le
        ).aestronglyMeasurable
    exact (hx_law.integral_comp hf_meas).trans <| by
      rw [integral_max_zero_rpow_gaussianReal _ hq_pos, half_normal_rpow_coeff hp hσ]
  have hcalc : ∫ ω, (n : ℝ) ^ (2 / (p : ℝ) - 3) *
      ∑ x : TorusGrid n, (max ((ε₂ - ε₁) ω x) 0) ^ (1 / (p : ℝ)) ∂P =
      2 ^ (1 / (p : ℝ) - 1) / √Real.pi * Real.Gamma (1 / (2 * (p : ℝ)) + 1 / 2) *
        (n : ℝ) ^ (2 / (p : ℝ) - 1) * σ ^ (1 / (p : ℝ)) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun x _ ↦ hint_coord x]
    simp_rw [hcoord_val]
    rw [Finset.sum_const, Finset.card_univ, fintype_card_torusGrid, nsmul_eq_mul, Nat.cast_pow]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have hpow_n : (n : ℝ) ^ (2 / (p : ℝ) - 3) * (n : ℝ) ^ 2 = (n : ℝ) ^ (2 / (p : ℝ) - 1) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos, Nat.cast_ofNat]; congr 1; ring
    calc (n : ℝ) ^ (2 / (p : ℝ) - 3) * ((n : ℝ) ^ 2 *
            (2 ^ (1 / (p : ℝ) - 1) / √Real.pi * Real.Gamma (1 / (2 * (p : ℝ)) + 1 / 2) *
              σ ^ (1 / (p : ℝ))))
        = 2 ^ (1 / (p : ℝ) - 1) / √Real.pi * Real.Gamma (1 / (2 * (p : ℝ)) + 1 / 2) *
            ((n : ℝ) ^ (2 / (p : ℝ) - 3) * (n : ℝ) ^ 2) * σ ^ (1 / (p : ℝ)) := by ring
      _ = 2 ^ (1 / (p : ℝ) - 1) / √Real.pi * Real.Gamma (1 / (2 * (p : ℝ)) + 1 / 2) *
            (n : ℝ) ^ (2 / (p : ℝ) - 1) * σ ^ (1 / (p : ℝ)) := by rw [hpow_n]
  exact hcalc ▸ hmono

end SingleImageWpLower

end Papers.arxiv_2510_01015
