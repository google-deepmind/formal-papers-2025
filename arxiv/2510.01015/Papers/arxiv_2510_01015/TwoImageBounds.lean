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

public import Papers.arxiv_2510_01015.Rescaling
public import Papers.arxiv_2510_01015.SingleImageBounds

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Two-Image Signed Wasserstein Bounds under Zero-Sum Gaussian Noise

Formalizes Section 3.4 of Lager, Mordant, and Moscovich (`arXiv:2510.01015v3`,
`ICML_camera_ready_for_arxiv.tex`) on the cyclic $n \times n$ 2-torus pixel grid
`Papers.arxiv_2510_01015.TorusGrid n`:

1. **Two-image $W_1^\pm$ perturbation bound (Theorem 3.7)**:
   `Papers.arxiv_2510_01015.thm_wavBound_sharp` and `Papers.arxiv_2510_01015.thm_wavBound`
   prove the sharper additive-tail-free bound
   `𝔼[W_1^±(μ + ε_μ, ν + ε_ν) - W_1^±(μ, ν)] ≤ (4 n log₂ n + n) / √π * σ`
   for any equal-sum signed images `μ, ν` and any zero-sum Gaussian noises `ε_μ, ε_ν` (even without
   assuming independence between `ε_μ` and `ε_ν` or restricting `n` to powers of two), as well as
   the exact bound `(4 n log₂ n + n) / √π * σ + √2 / n` displayed in Theorem 3.7.
2. **Two-image $W_p^\pm$ ($p \ge 1$) expectation bound (Theorem 3.8)**:
   `Papers.arxiv_2510_01015.thm_wp_bound_between_noisy_images` bounds
   `𝔼[W_p^±(μ + ε_μ, ν + ε_ν)]` with the exact `v3` coefficient `1 / √π * n` for nonnegative
   equal-mass images (and in particular probability images) corrupted by independent zero-sum
   Gaussian noises `ε_μ, ε_ν` across all grid sizes `2 ≤ n` and real exponents `1 ≤ p`.
3. **Joint non-vacuity witness on `TorusGrid 4`**:
   `Papers.arxiv_2510_01015.twoImageBounds_torusGrid_four_witness` instantiates two antipodal
   clean probability images on the `4 × 4` torus grid with `W_1(μ, ν) = √2 / 2 > 0` and independent
   zero-sum Gaussian noises, simultaneously inhabiting the single-image and two-image $W_1^\pm$ and
   $W_2^\pm$ theorems.

## Main declarations

- **Two-image $W_1^\pm$ bounds (Theorem 3.7)**: `Papers.arxiv_2510_01015.thm_wavBound_sharp`,
  `Papers.arxiv_2510_01015.thm_wavBound`.
- **Two-image $W_p^\pm$ ($p \ge 1$) bounds (Theorem 3.8)**:
  `Papers.arxiv_2510_01015.thm_wp_bound_between_noisy_images_equal_mass`,
  `Papers.arxiv_2510_01015.thm_wp_bound_between_noisy_images`.
- **Joint `4 × 4` witness**: `Papers.arxiv_2510_01015.twoImageBounds_torusGrid_four_witness`.

## Source correspondence

- `ICML_camera_ready_for_arxiv.tex` (`arXiv:2510.01015v3`):
  - Section 3.4 and Appendix A (`ICML_camera_ready_for_arxiv.tex:1140-1386`):
    - Theorem 3.7 (`ICML_camera_ready_for_arxiv.tex:389-405,1140-1324`): `thm_wavBound_sharp` and
      `thm_wavBound`.
    - Theorem 3.8 (`ICML_camera_ready_for_arxiv.tex:412-430,1327-1386`):
      `thm_wp_bound_between_noisy_images_equal_mass` and `thm_wp_bound_between_noisy_images`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_01015

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Measurability and integrability for two noisy images -/

section Helpers

private lemma measurable_signedWassersteinDist_two_noises {n : ℕ} {q : ℝ} (hq : 0 < q)
    (μ ν : TorusGrid n → ℝ) :
    Measurable fun z : EuclideanSpace ℝ (TorusGrid n) × EuclideanSpace ℝ (TorusGrid n) ↦
      signedWassersteinDist (ENNReal.ofReal q)
        (discreteSignedMeasure (fun x ↦ μ x + z.1 x))
        (discreteSignedMeasure (fun x ↦ ν x + z.2 x)) := by
  have ha_cont (x : TorusGrid n) :
      Continuous fun z : EuclideanSpace ℝ (TorusGrid n) × EuclideanSpace ℝ (TorusGrid n) ↦
        max (μ x + z.1 x) 0 + max (-(ν x + z.2 x)) 0 :=
    ((continuous_const.add
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) x).comp continuous_fst)).max continuous_const).add
      ((continuous_const.add
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) x).comp continuous_snd)).neg.max continuous_const)
  have hb_cont (y : TorusGrid n) :
      Continuous fun z : EuclideanSpace ℝ (TorusGrid n) × EuclideanSpace ℝ (TorusGrid n) ↦
        max (ν y + z.2 y) 0 + max (-(μ y + z.1 y)) 0 :=
    ((continuous_const.add
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) y).comp continuous_snd)).max continuous_const).add
      ((continuous_const.add
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) y).comp continuous_fst)).neg.max continuous_const)
  have hm := measurable_wassersteinDist_gridMeasure
    (E := EuclideanSpace ℝ (TorusGrid n) × EuclideanSpace ℝ (TorusGrid n)) hq
    (a := fun z x ↦ max (μ x + z.1 x) 0 + max (-(ν x + z.2 x)) 0)
    (b := fun z y ↦ max (ν y + z.2 y) 0 + max (-(μ y + z.1 y)) 0)
    ha_cont hb_cont
    (fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _))
    (fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _))
  have heq : (fun z : EuclideanSpace ℝ (TorusGrid n) × EuclideanSpace ℝ (TorusGrid n) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal q)
        (gridMeasure fun x ↦ max (μ x + z.1 x) 0 + max (-(ν x + z.2 x)) 0)
        (gridMeasure fun y ↦ max (ν y + z.2 y) 0 + max (-(μ y + z.1 y)) 0)).toReal) =
      fun z : EuclideanSpace ℝ (TorusGrid n) × EuclideanSpace ℝ (TorusGrid n) ↦
        signedWassersteinDist (ENNReal.ofReal q)
          (discreteSignedMeasure (fun x ↦ μ x + z.1 x))
          (discreteSignedMeasure (fun x ↦ ν x + z.2 x)) := by
    funext z
    rw [signedWassersteinDist_discreteSignedMeasure, splitPosPartMeasure_def,
      splitNegPartMeasure_def, gridMeasure_add_posParts, gridMeasure_add_posParts]
    rfl
  rwa [heq] at hm

private lemma signedWassersteinDist_le_diam_mul_rpow_splitPosMass {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (α β : TorusGrid n → ℝ) :
    signedWassersteinDist (ENNReal.ofReal p)
        (discreteSignedMeasure α) (discreteSignedMeasure β) ≤
      (√2 / 2) * splitPosMass α β ^ p⁻¹ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpinv_nn : 0 ≤ p⁻¹ := inv_nonneg.2 hp_pos.le
  by_cases hsum : ∑ x : TorusGrid n, α x = ∑ x : TorusGrid n, β x
  · rw [signedWassersteinDist_discreteSignedMeasure]
    have hm : splitPosPartMeasure α β Set.univ = splitNegPartMeasure α β Set.univ :=
      (splitPosPartMeasure_univ_eq_splitNegPartMeasure_univ_iff α β).2 hsum
    rcases eq_or_lt_of_le (splitPosMass_nonneg α β) with hm0 | hm_pos
    · have hpos0 : splitPosPartMeasure α β = 0 := by
        rw [← Measure.measure_univ_eq_zero, splitPosPartMeasure_univ, ← hm0, ENNReal.ofReal_zero]
      have hneg0 : splitNegPartMeasure α β = 0 := by
        rw [← Measure.measure_univ_eq_zero, ← hm, hpos0]
        simp
      rw [hpos0, hneg0, TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist,
        ENNReal.toReal_zero, ← hm0, Real.zero_rpow (inv_ne_zero hp_pos.ne'), mul_zero]
    · have hm_enn0 : ENNReal.ofReal (splitPosMass α β) ≠ 0 := (ENNReal.ofReal_pos.2 hm_pos).ne'
      have hm_enn_top : ENNReal.ofReal (splitPosMass α β) ≠ ∞ := ENNReal.ofReal_ne_top
      have hprob1 : IsProbabilityMeasure (rescaledSplitPosMeasure α β) :=
        isProbabilityMeasure_rescaledSplitPosMeasure hm_pos
      have hT_pos : 0 < splitNegMass α β := by
        have hsub := splitPosMass_sub_splitNegMass α β
        rw [Finset.sum_sub_distrib, hsum, sub_self] at hsub
        linarith
      have hST : splitPosMass α β = splitNegMass α β := by
        have hsub := splitPosMass_sub_splitNegMass α β
        rw [Finset.sum_sub_distrib, hsum, sub_self] at hsub
        linarith
      have hprob2 : IsProbabilityMeasure (rescaledSplitNegMeasure α β) :=
        isProbabilityMeasure_rescaledSplitNegMeasure hT_pos
      have heq1 : ENNReal.ofReal (splitPosMass α β) • rescaledSplitPosMeasure α β =
          splitPosPartMeasure α β := by
        rw [rescaledSplitPosMeasure_def, smul_smul, ENNReal.mul_inv_cancel hm_enn0 hm_enn_top,
          one_smul]
      have heq2 : ENNReal.ofReal (splitPosMass α β) • rescaledSplitNegMeasure α β =
          splitNegPartMeasure α β := by
        rw [rescaledSplitNegMeasure_def, ← hST, smul_smul,
          ENNReal.mul_inv_cancel hm_enn0 hm_enn_top, one_smul]
      have hsmul : TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (splitPosPartMeasure α β) (splitNegPartMeasure α β) =
          ENNReal.ofReal (splitPosMass α β) ^ (1 / p) *
            TauCeti.wassersteinEDist (ENNReal.ofReal p)
              (rescaledSplitPosMeasure α β) (rescaledSplitNegMeasure α β) := by
        conv_lhs => rw [← heq1, ← heq2]
        rw [TauCeti.wassersteinEDist_smul hm_enn0 hm_enn_top,
          ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp_pos.le]
      have hd_prob : (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (rescaledSplitPosMeasure α β) (rescaledSplitNegMeasure α β)).toReal ≤ √2 / 2 := by
        have hmass_prob : rescaledSplitPosMeasure α β Set.univ =
            rescaledSplitNegMeasure α β Set.univ := by
          rw [measure_univ, measure_univ]
        have hinterp := MeasureTheory.wassersteinDist_le_diam_rpow_mul_wassersteinDist_one
          (X := TorusGrid n) measurable_edist hp hmass_prob
        have hw1_le : (TauCeti.wassersteinEDist 1
            (rescaledSplitPosMeasure α β) (rescaledSplitNegMeasure α β)).toReal ≤ √2 / 2 := by
          have hpi := TauCeti.isCoupling_prod (rescaledSplitPosMeasure α β)
            (rescaledSplitNegMeasure α β)
          have htc : TauCeti.wassersteinEDist 1
              (rescaledSplitPosMeasure α β) (rescaledSplitNegMeasure α β) ≤
              ENNReal.ofReal (√2 / 2) := by
            have hle := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist one_ne_zero
              ENNReal.one_ne_top hpi
            simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
            refine hle.trans ?_
            have hpt : ∀ z : TorusGrid n × TorusGrid n, edist z.1 z.2 ≤ ENNReal.ofReal (√2 / 2) :=
              fun z ↦ edist_dist z.1 z.2 ▸ ENNReal.ofReal_le_ofReal (torusGrid_dist_le n z.1 z.2)
            calc ∫⁻ z, edist z.1 z.2 ∂(rescaledSplitPosMeasure α β).prod
                    (rescaledSplitNegMeasure α β)
                ≤ ∫⁻ _, ENNReal.ofReal (√2 / 2) ∂(rescaledSplitPosMeasure α β).prod
                    (rescaledSplitNegMeasure α β) := lintegral_mono hpt
              _ = ENNReal.ofReal (√2 / 2) := by simp
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htc).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
        calc (TauCeti.wassersteinEDist (ENNReal.ofReal p)
                (rescaledSplitPosMeasure α β) (rescaledSplitNegMeasure α β)).toReal
            ≤ Metric.diam (Set.univ : Set (TorusGrid n)) ^ (1 - p⁻¹) *
                (TauCeti.wassersteinEDist 1
                  (rescaledSplitPosMeasure α β) (rescaledSplitNegMeasure α β)).toReal ^ p⁻¹ :=
              hinterp
          _ ≤ (√2 / 2) ^ (1 - p⁻¹) * (√2 / 2) ^ p⁻¹ :=
              mul_le_mul
                (Real.rpow_le_rpow Metric.diam_nonneg (torusGrid_diam_le n)
                  (sub_nonneg.2 (inv_le_one_of_one_le₀ hp)))
                (Real.rpow_le_rpow ENNReal.toReal_nonneg hw1_le hpinv_nn)
                (Real.rpow_nonneg ENNReal.toReal_nonneg _)
                (Real.rpow_nonneg (by positivity) _)
          _ = √2 / 2 := by
              rw [← Real.rpow_add (by positivity : (0 : ℝ) < √2 / 2), sub_add_cancel, Real.rpow_one]
      rw [hsmul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal hm_pos.le, one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right hd_prob (Real.rpow_nonneg hm_pos.le _)
  · have hne : discreteSignedMeasure α Set.univ ≠ discreteSignedMeasure β Set.univ := by
      rwa [discreteSignedMeasure_univ, discreteSignedMeasure_univ]
    rw [signedWassersteinDist_def, signedWassersteinEDist_eq_top_of_univ_ne _ hne,
      ENNReal.toReal_top]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (splitPosMass_nonneg α β) _)

private lemma integrable_signedWassersteinDist_two_noises {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {ε_μ ε_ν : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ₁ σ₂ : ℝ}
    (μ ν : TorusGrid n → ℝ)
    (hεμ : HasLaw ε_μ (zeroSumGaussian (TorusGrid n) σ₁) P)
    (hεν : HasLaw ε_ν (zeroSumGaussian (TorusGrid n) σ₂) P) :
    Integrable (fun ω ↦ signedWassersteinDist (ENNReal.ofReal p)
      (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x))
      (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x))) P := by
  have _ : IsProbabilityMeasure P := hεμ.isProbabilityMeasure
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hmeas : AEStronglyMeasurable (fun ω ↦ signedWassersteinDist (ENNReal.ofReal p)
      (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x))
      (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x))) P :=
    (measurable_signedWassersteinDist_two_noises hp_pos μ ν).comp_aemeasurable
      (hεμ.aemeasurable.prodMk hεν.aemeasurable) |>.aestronglyMeasurable
  let C : ℝ := ∑ x : TorusGrid n, (|μ x| + |ν x|)
  have hdom : Integrable (fun ω ↦ (√2 / 2) *
      (1 + C + ∑ x : TorusGrid n, |ε_μ ω x| + ∑ x : TorusGrid n, |ε_ν ω x|)) P :=
    (((integrable_const (1 + C)).add (integrable_sum_abs_hasLaw hεμ)).add
      (integrable_sum_abs_hasLaw hεν)).const_mul (√2 / 2)
  refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (signedWassersteinDist_nonneg _ _ _)]
  have hle1 := signedWassersteinDist_le_diam_mul_rpow_splitPosMass hp
    (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x)
  let M : ℝ := splitPosMass (fun x ↦ μ x + ε_μ ω x) (fun x ↦ ν x + ε_ν ω x)
  have hM_nn : 0 ≤ M := splitPosMass_nonneg _ _
  have hM_pow : M ^ p⁻¹ ≤ 1 + M := by
    rcases le_total M 1 with hM1 | hM1
    · have hle : M ^ p⁻¹ ≤ 1 := Real.rpow_le_one hM_nn hM1 (inv_nonneg.2 hp_pos.le)
      linarith
    · have hle : M ^ p⁻¹ ≤ M ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hM1 (inv_le_one_of_one_le₀ hp)
      rw [Real.rpow_one] at hle
      linarith
  have hM_sum : M ≤ C + ∑ x : TorusGrid n, |ε_μ ω x| + ∑ x : TorusGrid n, |ε_ν ω x| := by
    dsimp only [M]
    rw [splitPosMass_def]
    calc ∑ x : TorusGrid n, (max (μ x + ε_μ ω x) 0 + max (-(ν x + ε_ν ω x)) 0)
        ≤ ∑ x : TorusGrid n, ((|μ x| + |ν x|) + |ε_μ ω x| + |ε_ν ω x|) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have h1 : max (μ x + ε_μ ω x) 0 ≤ |μ x| + |ε_μ ω x| :=
            max_le ((le_abs_self _).trans (abs_add_le _ _)) (by positivity)
          have h2 : max (-(ν x + ε_ν ω x)) 0 ≤ |ν x| + |ε_ν ω x| :=
            max_le ((le_abs_self _).trans ((abs_neg _).trans_le (abs_add_le _ _)))
              (by positivity)
          linarith
      _ = C + ∑ x : TorusGrid n, |ε_μ ω x| + ∑ x : TorusGrid n, |ε_ν ω x| := by
          simp only [C, Finset.sum_add_distrib]
  exact hle1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Helpers

/-! ### 2. Two-image $W_1^\pm$ perturbation bounds -/

section TwoImageW1

/-- Sharp two-image $W_1^\pm$ perturbation bound without an additive `√2 / n` grid error term:
for any `2 ≤ n`, `0 ≤ σ`, equal-sum signed images `μ, ν : TorusGrid n → ℝ`, and zero-sum Gaussian
noises `ε_μ, ε_ν` (even without assuming `ε_μ` and `ε_ν` are independent),
`𝔼[W_1^±(μ + ε_μ, ν + ε_ν) - W_1^±(μ, ν)] ≤ (4 n log₂ n + n) / √π * σ`. -/
theorem thm_wavBound_sharp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 ≤ σ)
    {μ ν : TorusGrid n → ℝ} (hsum : ∑ x : TorusGrid n, μ x = ∑ x : TorusGrid n, ν x)
    {ε_μ ε_ν : Ω → EuclideanSpace ℝ (TorusGrid n)}
    (hεμ : HasLaw ε_μ (zeroSumGaussian (TorusGrid n) σ) P)
    (hεν : HasLaw ε_ν (zeroSumGaussian (TorusGrid n) σ) P) :
    ∫ ω, (signedWassersteinDist 1
        (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x))
        (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x)) -
      signedWassersteinDist 1
        (discreteSignedMeasure μ) (discreteSignedMeasure ν)) ∂P ≤
      (4 * (n : ℝ) * Real.logb 2 (n : ℝ) + (n : ℝ)) / √Real.pi * σ := by
  have _ : IsProbabilityMeasure P := hεμ.isProbabilityMeasure
  have hint_noisy : Integrable (fun ω ↦ signedWassersteinDist 1
      (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x))
      (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x))) P := by
    simpa only [ENNReal.ofReal_one] using
      integrable_signedWassersteinDist_two_noises le_rfl μ ν hεμ hεν
  have hint_μ : Integrable (fun ω ↦ signedWassersteinDist 1
      (discreteSignedMeasure μ)
      (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x))) P := by
    have h0 : HasLaw (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (TorusGrid n)))
        (zeroSumGaussian (TorusGrid n) 0) P := by
      rw [zeroSumGaussian_zero]
      exact ⟨measurable_const.aemeasurable, by simp⟩
    have h := integrable_signedWassersteinDist_two_noises (p := 1) le_rfl μ μ h0 hεμ
    simpa only [ENNReal.ofReal_one, PiLp.zero_apply, add_zero] using h
  have hint_ν : Integrable (fun ω ↦ signedWassersteinDist 1
      (discreteSignedMeasure ν)
      (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x))) P := by
    have h0 : HasLaw (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (TorusGrid n)))
        (zeroSumGaussian (TorusGrid n) 0) P := by
      rw [zeroSumGaussian_zero]
      exact ⟨measurable_const.aemeasurable, by simp⟩
    have h := integrable_signedWassersteinDist_two_noises (p := 1) le_rfl ν ν h0 hεν
    simpa only [ENNReal.ofReal_one, PiLp.zero_apply, add_zero] using h
  have hae : ∀ᵐ ω ∂P,
      signedWassersteinDist 1
          (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x))
          (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x)) -
        signedWassersteinDist 1 (discreteSignedMeasure μ) (discreteSignedMeasure ν) ≤
      signedWassersteinDist 1 (discreteSignedMeasure μ)
          (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x)) +
        signedWassersteinDist 1 (discreteSignedMeasure ν)
          (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x)) := by
    filter_upwards [prop_noise_model_properties_sum_zero hn hεμ,
      prop_noise_model_properties_sum_zero hn hεν] with ω hωμ hων
    have hm1 : discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x) Set.univ =
        discreteSignedMeasure μ Set.univ := by
      rw [discreteSignedMeasure_univ, discreteSignedMeasure_univ, Finset.sum_add_distrib,
        hωμ, add_zero]
    have hm2 : discreteSignedMeasure μ Set.univ = discreteSignedMeasure ν Set.univ := by
      rw [discreteSignedMeasure_univ, discreteSignedMeasure_univ, hsum]
    have hm3 : discreteSignedMeasure ν Set.univ =
        discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x) Set.univ := by
      rw [discreteSignedMeasure_univ, discreteSignedMeasure_univ, Finset.sum_add_distrib,
        hων, add_zero]
    have htri1 := signedWassersteinDist_one_triangle_of_boundedSpace hm1 (hm2.trans hm3)
    have htri2 := signedWassersteinDist_one_triangle_of_boundedSpace hm2 hm3
    rw [signedWassersteinDist_comm measurable_edist 1
      (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x)) (discreteSignedMeasure μ)] at htri1
    linarith
  have hstep1 : ∫ ω, (signedWassersteinDist 1
        (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x))
        (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x)) -
      signedWassersteinDist 1
        (discreteSignedMeasure μ) (discreteSignedMeasure ν)) ∂P ≤
      ∫ ω, signedWassersteinDist 1 (discreteSignedMeasure μ)
        (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x)) ∂P +
      ∫ ω, signedWassersteinDist 1 (discreteSignedMeasure ν)
        (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x)) ∂P := by
    refine (integral_mono_ae (hint_noisy.sub (integrable_const _))
      (hint_μ.add hint_ν) hae).trans_eq ?_
    exact integral_add hint_μ hint_ν
  have hbμ := rmk_single_noise_w1_upper hn hσ μ hεμ
  have hbν := rmk_single_noise_w1_upper hn hσ ν hεν
  have hpi_pos : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  refine hstep1.trans ((add_le_add hbμ hbν).trans_eq ?_)
  field_simp [hpi_pos.ne']
  ring

/-- Two-image $W_1^\pm$ perturbation bound matching the displayed bound in the source paper
(`2 ≤ n`, `0 ≤ σ`, equal-sum signed images `μ, ν`, and zero-sum Gaussian noises `ε_μ, ε_ν`,
generalizing from power-of-two grids and probability images). -/
theorem thm_wavBound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 ≤ σ)
    {μ ν : TorusGrid n → ℝ} (hsum : ∑ x : TorusGrid n, μ x = ∑ x : TorusGrid n, ν x)
    {ε_μ ε_ν : Ω → EuclideanSpace ℝ (TorusGrid n)}
    (hεμ : HasLaw ε_μ (zeroSumGaussian (TorusGrid n) σ) P)
    (hεν : HasLaw ε_ν (zeroSumGaussian (TorusGrid n) σ) P) :
    ∫ ω, (signedWassersteinDist 1
        (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x))
        (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x)) -
      signedWassersteinDist 1
        (discreteSignedMeasure μ) (discreteSignedMeasure ν)) ∂P ≤
      (4 * (n : ℝ) * Real.logb 2 (n : ℝ) + (n : ℝ)) / √Real.pi * σ + √2 / (n : ℝ) := by
  have hsharp := thm_wavBound_sharp hn hσ hsum hεμ hεν
  have htail : 0 ≤ √2 / (n : ℝ) := by positivity
  linarith

end TwoImageW1

/-! ### 3. Two-image $W_p^\pm$ ($p \ge 1$) expectation bounds -/

section TwoImageWp

/-- Expected $W_p^\pm$ upper bound (`1 ≤ p`, `2 ≤ n`, `0 ≤ σ`) between two nonnegative equal-mass
grid images corrupted by independent zero-sum Gaussian noises. -/
theorem thm_wp_bound_between_noisy_images_equal_mass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p) {σ : ℝ} (hσ : 0 ≤ σ)
    {μ ν : TorusGrid n → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x)
    (hsum : ∑ x : TorusGrid n, μ x = ∑ x : TorusGrid n, ν x)
    {ε_μ ε_ν : Ω → EuclideanSpace ℝ (TorusGrid n)}
    (hindep : IndepFun ε_μ ε_ν P)
    (hεμ : HasLaw ε_μ (zeroSumGaussian (TorusGrid n) σ) P)
    (hεν : HasLaw ε_ν (zeroSumGaussian (TorusGrid n) σ) P) :
    ∫ ω, signedWassersteinDist (ENNReal.ofReal p)
        (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x))
        (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x)) ∂P ≤
      (√2 / 2) ^ (1 - p⁻¹) *
          (TauCeti.wassersteinEDist 1 (gridMeasure μ) (gridMeasure ν)).toReal ^ p⁻¹ +
        (√2 / 2) *
          (4 / √Real.pi * (n : ℝ) * Real.logb 2 (n : ℝ) +
            1 / √Real.pi * (n : ℝ)) ^ p⁻¹ * σ ^ p⁻¹ := by
  have _ : IsProbabilityMeasure P := hεμ.isProbabilityMeasure
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpinv0 : 0 ≤ p⁻¹ := inv_nonneg.2 hp_pos.le
  have hpinv1 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have hdiff_law : HasLaw (ε_μ - ε_ν) (zeroSumGaussian (TorusGrid n) (√2 * σ)) P :=
    hindep.hasLaw_sub_zeroSumGaussian hεμ hεν
  let W_clean : ℝ := (TauCeti.wassersteinEDist 1 (gridMeasure μ) (gridMeasure ν)).toReal
  let W_noise : Ω → ℝ := fun ω ↦
    (TauCeti.wassersteinEDist 1
      (gridMeasure ((ε_μ - ε_ν) ω)) (gridMeasure (-(ε_μ - ε_ν) ω))).toReal
  have hint_W_noise : Integrable W_noise P := by
    have h := integrable_wassersteinDist_noise_rpow hn one_pos hdiff_law
    simpa only [W_noise, ENNReal.ofReal_one, Real.rpow_one] using h
  let g : Ω → ℝ := fun ω ↦ W_clean + W_noise ω
  have hint_g : Integrable g P := (integrable_const W_clean).add hint_W_noise
  have hg_nn : ∀ ω, 0 ≤ g ω := fun _ ↦ add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hint_gp : Integrable (fun ω ↦ (g ω) ^ p⁻¹) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ (g ω) ^ p⁻¹) P :=
      ((Real.continuous_rpow_const hpinv0).measurable.comp_aemeasurable
        hint_g.aemeasurable).aestronglyMeasurable
    have hdom : Integrable (fun ω ↦ 1 + g ω) P := (integrable_const (1 : ℝ)).add hint_g
    refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn ω) _)]
    rcases le_total (g ω) 1 with hg1 | hg1
    · have hle : (g ω) ^ p⁻¹ ≤ 1 := Real.rpow_le_one (hg_nn ω) hg1 hpinv0
      linarith [hg_nn ω]
    · have hle : (g ω) ^ p⁻¹ ≤ (g ω) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hg1 hpinv1
      rw [Real.rpow_one] at hle
      linarith
  have hae_le : ∀ᵐ ω ∂P,
      signedWassersteinDist (ENNReal.ofReal p)
          (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x))
          (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x)) ≤
        (√2 / 2) ^ (1 - p⁻¹) * (g ω) ^ p⁻¹ := by
    filter_upwards [prop_noise_model_properties_sum_zero hn hεμ,
      prop_noise_model_properties_sum_zero hn hεν] with ω hωμ hων
    have hprop := prop_wp_to_w1_on_noisy_images hp hμ hν hsum hωμ hων
    have h1 : (fun x ↦ μ x + ε_μ ω x) = μ + (ε_μ ω).ofLp := rfl
    have h2 : (fun x ↦ ν x + ε_ν ω x) = ν + (ε_ν ω).ofLp := rfl
    have h3 : ((ε_μ - ε_ν) ω).ofLp = (ε_μ ω).ofLp - (ε_ν ω).ofLp := rfl
    have h4 : -((ε_μ ω).ofLp - (ε_ν ω).ofLp) = (ε_ν ω).ofLp - (ε_μ ω).ofLp := by
      ext x
      simp [sub_eq_add_neg, add_comm]
    dsimp only [g, W_clean, W_noise]
    rwa [h1, h2, h3, h4]
  have hstep1 : ∫ ω, signedWassersteinDist (ENNReal.ofReal p)
        (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x))
        (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x)) ∂P ≤
      (√2 / 2) ^ (1 - p⁻¹) * ∫ ω, (g ω) ^ p⁻¹ ∂P := by
    refine (integral_mono_ae
      (integrable_signedWassersteinDist_two_noises hp μ ν hεμ hεν)
      (hint_gp.const_mul _) hae_le).trans_eq ?_
    exact integral_const_mul _ _
  have hjensen : ∫ ω, (g ω) ^ p⁻¹ ∂P ≤ (∫ ω, g ω ∂P) ^ p⁻¹ :=
    (Real.concaveOn_rpow hpinv0 hpinv1).le_map_integral
      (Real.continuous_rpow_const hpinv0).continuousOn isClosed_Ici
      (ae_of_all _ hg_nn) hint_g hint_gp
  have hnoise_exp : ∫ ω, W_noise ω ∂P ≤
      2 / √Real.pi * (√2 * σ) * (n : ℝ) * Real.logb 2 (n : ℝ) +
        1 / (2 * √Real.pi) * (√2 * σ) * (n : ℝ) :=
    integral_wassersteinDist_one_zeroSumGaussian_le hn (by positivity) hdiff_law
  have hmean_g : ∫ ω, g ω ∂P = W_clean + ∫ ω, W_noise ω ∂P := by
    rw [integral_add (integrable_const W_clean) hint_W_noise, integral_const]
    simp [measureReal_def]
  set B : ℝ := 4 / √Real.pi * (n : ℝ) * Real.logb 2 (n : ℝ) + 1 / √Real.pi * (n : ℝ)
  have hB_nn : 0 ≤ B := by
    have hlog : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  have hnoise_le :
      2 / √Real.pi * (√2 * σ) * (n : ℝ) * Real.logb 2 (n : ℝ) +
          1 / (2 * √Real.pi) * (√2 * σ) * (n : ℝ) ≤
        (√2 / 2) * B * σ := by
    have hpi_pos : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have heq : (√2 / 2) * B * σ =
        2 / √Real.pi * (√2 * σ) * (n : ℝ) * Real.logb 2 (n : ℝ) +
          1 / (2 * √Real.pi) * (√2 * σ) * (n : ℝ) := by
      dsimp only [B]
      field_simp [hpi_pos.ne']
      ring
    exact heq.symm.le
  have hmean_le : ∫ ω, g ω ∂P ≤ W_clean + (√2 / 2) * B * σ := by
    rw [hmean_g]
    exact add_le_add_right (hnoise_exp.trans hnoise_le) W_clean
  have hmean_nn : 0 ≤ ∫ ω, g ω ∂P := integral_nonneg hg_nn
  have hsubadd : (W_clean + (√2 / 2) * B * σ) ^ p⁻¹ ≤
      W_clean ^ p⁻¹ + ((√2 / 2) * B * σ) ^ p⁻¹ :=
    Real.rpow_add_le_add_rpow ENNReal.toReal_nonneg (by positivity) hpinv0 hpinv1
  have hprod_rpow : ((√2 / 2) * B * σ) ^ p⁻¹ = (√2 / 2) ^ p⁻¹ * B ^ p⁻¹ * σ ^ p⁻¹ := by
    rw [Real.mul_rpow (mul_nonneg (by positivity) hB_nn) hσ,
      Real.mul_rpow (by positivity) hB_nn]
  have hd_comb : (√2 / 2) ^ (1 - p⁻¹) * (√2 / 2) ^ p⁻¹ = √2 / 2 := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < √2 / 2), sub_add_cancel, Real.rpow_one]
  calc ∫ ω, signedWassersteinDist (ENNReal.ofReal p)
          (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x))
          (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x)) ∂P
      ≤ (√2 / 2) ^ (1 - p⁻¹) * (∫ ω, g ω ∂P) ^ p⁻¹ :=
        hstep1.trans (mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg (by positivity) _))
    _ ≤ (√2 / 2) ^ (1 - p⁻¹) * (W_clean + (√2 / 2) * B * σ) ^ p⁻¹ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hmean_nn hmean_le hpinv0)
          (Real.rpow_nonneg (by positivity) _)
    _ ≤ (√2 / 2) ^ (1 - p⁻¹) * (W_clean ^ p⁻¹ + ((√2 / 2) * B * σ) ^ p⁻¹) :=
        mul_le_mul_of_nonneg_left hsubadd (Real.rpow_nonneg (by positivity) _)
    _ = (√2 / 2) ^ (1 - p⁻¹) * W_clean ^ p⁻¹ +
          (√2 / 2) * B ^ p⁻¹ * σ ^ p⁻¹ := by
        rw [hprod_rpow, mul_add, ← mul_assoc, ← mul_assoc, hd_comb]

/-- Expected $W_p^\pm$ upper bound (`1 ≤ p`, `2 ≤ n`, `0 ≤ σ`) between two probability images
`μ, ν : TorusGrid n → ℝ` corrupted by independent zero-sum Gaussian noises `ε_μ, ε_ν`
(generalizing from power-of-two grids to all `2 ≤ n`). -/
theorem thm_wp_bound_between_noisy_images {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p) {σ : ℝ} (hσ : 0 ≤ σ)
    {μ ν : TorusGrid n → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x)
    (hμ_sum : ∑ x : TorusGrid n, μ x = 1) (hν_sum : ∑ x : TorusGrid n, ν x = 1)
    {ε_μ ε_ν : Ω → EuclideanSpace ℝ (TorusGrid n)}
    (hindep : IndepFun ε_μ ε_ν P)
    (hεμ : HasLaw ε_μ (zeroSumGaussian (TorusGrid n) σ) P)
    (hεν : HasLaw ε_ν (zeroSumGaussian (TorusGrid n) σ) P) :
    ∫ ω, signedWassersteinDist (ENNReal.ofReal p)
        (discreteSignedMeasure (fun x ↦ μ x + ε_μ ω x))
        (discreteSignedMeasure (fun x ↦ ν x + ε_ν ω x)) ∂P ≤
      (√2 / 2) ^ (1 - 1 / p) *
          (TauCeti.wassersteinEDist 1 (gridMeasure μ) (gridMeasure ν)).toReal ^ (1 / p) +
        (√2 / 2) *
          (4 / √Real.pi * (n : ℝ) * Real.logb 2 (n : ℝ) +
            1 / √Real.pi * (n : ℝ)) ^ (1 / p) * σ ^ (1 / p) := by
  simpa only [one_div] using
    thm_wp_bound_between_noisy_images_equal_mass hn hp hσ hμ hν
      (hμ_sum.trans hν_sum.symm) hindep hεμ hεν

end TwoImageWp

/-! ### 4. Joint intended-domain witness on `TorusGrid 4` -/

section Witness

/-- Joint intended-domain non-vacuity witness on the `4 × 4` cyclic torus grid
`Papers.arxiv_2510_01015.TorusGrid 4`: two distinct point-mass probability images `μ` and `ν`
placed at antipodal pixels `(0, 0)` and `(2, 2)` achieve clean Wasserstein distance
`W_1(μ, ν) = √2 / 2 > 0`, and under independent unit-variance zero-sum Gaussian noises
simultaneously inhabit the single-image and two-image $W_1^\pm$ and $W_2^\pm$ expectation bounds. -/
theorem twoImageBounds_torusGrid_four_witness :
    let x₀ : TorusGrid 4 := torusGridEquiv 4 (⟨0, by decide⟩, ⟨0, by decide⟩)
    let x₁ : TorusGrid 4 := torusGridEquiv 4 (⟨2, by decide⟩, ⟨2, by decide⟩)
    let μ : TorusGrid 4 → ℝ := fun x ↦ if x = x₀ then 1 else 0
    let ν : TorusGrid 4 → ℝ := fun x ↦ if x = x₁ then 1 else 0
    let Q := zeroSumGaussian (TorusGrid 4) 1
    let P := Q.prod Q
    μ ≠ ν ∧
    (TauCeti.wassersteinEDist 1 (gridMeasure μ) (gridMeasure ν)).toReal = √2 / 2 ∧
    ∫ ω, (signedWassersteinDist 1
        (discreteSignedMeasure (fun x ↦ μ x + ω.1 x))
        (discreteSignedMeasure (fun x ↦ ν x + ω.2 x)) -
      signedWassersteinDist 1
        (discreteSignedMeasure μ) (discreteSignedMeasure ν)) ∂P ≤
      (4 * (4 : ℝ) * Real.logb 2 (4 : ℝ) + (4 : ℝ)) / √Real.pi * 1 + √2 / (4 : ℝ) ∧
    ∫ ω, signedWassersteinDist (ENNReal.ofReal 2)
        (discreteSignedMeasure (fun x ↦ μ x + ω.1 x))
        (discreteSignedMeasure (fun x ↦ ν x + ω.2 x)) ∂P ≤
      (√2 / 2) ^ (1 - 1 / (2 : ℝ)) *
          (TauCeti.wassersteinEDist 1 (gridMeasure μ) (gridMeasure ν)).toReal ^ (1 / (2 : ℝ)) +
        (√2 / 2) *
          (4 / √Real.pi * (4 : ℝ) * Real.logb 2 (4 : ℝ) +
            1 / √Real.pi * (4 : ℝ)) ^ (1 / (2 : ℝ)) * (1 : ℝ) ^ (1 / (2 : ℝ)) ∧
    ∫ ω, signedWassersteinDist (ENNReal.ofReal 2)
        (discreteSignedMeasure (fun x ↦ μ x + ω.1 x))
        (discreteSignedMeasure μ) ∂P ≤
      (4 / √Real.pi * (4 : ℝ) * 1) ^ (1 / (2 : ℝ)) := by
  intro x₀ x₁ μ ν Q P
  have hx01 : x₀ ≠ x₁ := by
    intro h
    have hpair := (torusGridEquiv 4).injective h
    have hfst : (0 : Fin 4) = 2 := congrArg Prod.fst hpair
    revert hfst; decide
  have hμ_ne_ν : μ ≠ ν := by
    intro h
    have hx := congrFun h x₀
    simp [μ, ν, hx01] at hx
  have hgrid_dirac (z : TorusGrid 4) :
      gridMeasure (fun x : TorusGrid 4 ↦ if x = z then (1 : ℝ) else 0) = Measure.dirac z := by
    rw [gridMeasure_def, Finset.sum_eq_single z]
    · simp
    · intro x _ hxz
      simp [hxz]
    · intro hz
      exact absurd (Finset.mem_univ z) hz
  have hhalf :
      dist (torusGridCoord 4 ⟨0, by decide⟩) (torusGridCoord 4 ⟨2, by decide⟩) = 1 / 2 := by
    rw [torusGridCoord_def, torusGridCoord_def, Nat.cast_zero, zero_div,
      show ((2 : ℕ) : ℝ) / (4 : ℕ) = 1 / 2 by norm_num, dist_eq_norm]
    simpa [one_div] using AddCircle.norm_half_period_eq (1 : ℝ)
  have hdist01 : dist x₀ x₁ = √2 / 2 := by
    have h0 : dist (x₀.toTorus.ofLp 0) (x₁.toTorus.ofLp 0) = 1 / 2 := hhalf
    have h1 : dist (x₀.toTorus.ofLp 1) (x₁.toTorus.ofLp 1) = 1 / 2 := hhalf
    rw [torusGrid_dist_eq, PiLp.dist_eq_of_L2, Fin.sum_univ_two, h0, h1,
      show (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = (√2 / 2) ^ 2 by ring_nf; norm_num,
      Real.sqrt_sq (by positivity)]
  have hW1_clean :
      (TauCeti.wassersteinEDist 1 (gridMeasure μ) (gridMeasure ν)).toReal = √2 / 2 := by
    rw [show gridMeasure μ = Measure.dirac x₀ from hgrid_dirac x₀,
      show gridMeasure ν = Measure.dirac x₁ from hgrid_dirac x₁,
      TauCeti.wassersteinEDist_dirac_dirac one_ne_zero x₀ x₁, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg, hdist01]
  have hμ_nn : ∀ x, 0 ≤ μ x := fun x ↦ by dsimp only [μ]; split_ifs <;> norm_num
  have hν_nn : ∀ x, 0 ≤ ν x := fun x ↦ by dsimp only [ν]; split_ifs <;> norm_num
  have hμ_sum : ∑ x : TorusGrid 4, μ x = 1 := by simp [μ]
  have hν_sum : ∑ x : TorusGrid 4, ν x = 1 := by simp [ν]
  have hind : IndepFun (Prod.fst : EuclideanSpace ℝ (TorusGrid 4) ×
      EuclideanSpace ℝ (TorusGrid 4) → EuclideanSpace ℝ (TorusGrid 4)) Prod.snd P :=
    indepFun_prod measurable_id measurable_id
  have hlaw1 : HasLaw (Prod.fst : EuclideanSpace ℝ (TorusGrid 4) ×
      EuclideanSpace ℝ (TorusGrid 4) → EuclideanSpace ℝ (TorusGrid 4)) Q P :=
    (measurePreserving_fst (μ := Q) (ν := Q)).hasLaw
  have hlaw2 : HasLaw (Prod.snd : EuclideanSpace ℝ (TorusGrid 4) ×
      EuclideanSpace ℝ (TorusGrid 4) → EuclideanSpace ℝ (TorusGrid 4)) Q P :=
    (measurePreserving_snd (μ := Q) (ν := Q)).hasLaw
  have hn : 2 ≤ 4 := by norm_num
  have hpow : ∃ η : ℕ, 4 = 2 ^ η := ⟨2, by norm_num⟩
  refine ⟨hμ_ne_ν, hW1_clean,
    thm_wavBound hn zero_le_one (hμ_sum.trans hν_sum.symm) hlaw1 hlaw2,
    thm_wp_bound_between_noisy_images hn (by norm_num) zero_le_one
      hμ_nn hν_nn hμ_sum hν_sum hind hlaw1 hlaw2,
    rmk_single_noise_wavBound1Pic hn hpow (p := 2) (by norm_num) zero_le_one μ hlaw1⟩

end Witness

end Papers.arxiv_2510_01015
