module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Borgers, Natasa Dragovic, Arkadz
   Kirshtein, "Candidate Voter Dynamics", arXiv:2505.03591 (v2),
   https://arxiv.org/abs/2505.03591v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03591.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Candidate Voter Dynamics: Three-Candidate Model

Formalization of Section 5 (`Candidate_voter_arxiv_version.tex:507-595`) of Borgers, Dragovic,
and Kirshtein (`arXiv:2505.03591v2`), proving closed-form Gaussian–error-function formulas for
the three-candidate vote shares `S_L`, `S_M`, `S_R` and their partial derivatives with respect
to candidate positions, together with a concrete symmetric counterexample establishing the sign
discrepancy in printed Equation (28).

## Main results

* `threeCandidateShareL_eq_eval`, `threeCandidateShareM_eq_eval`,
  `threeCandidateShareR_eq_eval`: exact closed-form Gaussian–error-function evaluations for the
  three-candidate vote shares on a Gaussian-smoothed empirical electorate.
* `hasDerivAt_threeCandidateShareLEval`, `hasDerivAt_threeCandidateShareL`: exact partial
  derivative `\partial S_L / \partial \ell`.
* `hasDerivAt_threeCandidateShareMEval`, `hasDerivAt_threeCandidateShareM`: exact partial
  derivative `\partial S_M / \partial m`.
* `hasDerivAt_threeCandidateShareREval`, `hasDerivAt_threeCandidateShareR`: exact partial
  derivative `\partial S_R / \partial r`.
* `threeCandidateDerivMEvalPaper_lt_true_deriv`, `threeCandidateDerivMEvalPaper_ne_true_deriv`:
  counterexample on a non-degenerate three-candidate configuration proving that the printed
  Equation (28) (`threeCandidateDerivMEvalPaper`) disagrees with the true partial derivative.

## Source correspondence

* `Candidate_voter_arxiv_version.tex` (`arXiv:2505.03591v2`):
  Section 5.1 (`\label{eq:3C-S_L_evaluated}` through `\label{eq:3C-dS_R_evaluated}`,
  lines 510–580).
-/

public section

namespace Papers.arxiv_2505_03591

open scoped BigOperators
open MeasureTheory Set

/-! ### Gaussian half-line and interval integral identities -/

private lemma xiWidth_pos {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) : 0 < xiWidth γ σ := by
  rw [xiWidth_def]
  positivity

private lemma xiWidth_sq {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) :
    (xiWidth γ σ) ^ 2 = γ ^ 2 + σ ^ 2 := by
  rw [xiWidth_def, Real.sq_sqrt (by positivity)]

private lemma integral_Iio_exp_neg_sq (u : ℝ) :
    ∫ t in Iio u, Real.exp (-t ^ 2) = (Real.sqrt Real.pi / 2) * (1 + TauCeti.Real.erf u) := by
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hIoi0 : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  have hIio0 : ∫ t in Iio (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    rw [← integral_Iic_eq_integral_Iio]
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ ↦ Real.exp (-t ^ 2))
    simp only [neg_zero, neg_sq] at hneg
    rw [← hneg, hIoi0]
  have hdisj : ∀ a b : ℝ, Disjoint (Iio a) (Ico a b) := fun a b ↦
    disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [mem_Iio, mem_Ico] at hx1 hx2
      linarith
  have hseg : ∫ t in Iio u, Real.exp (-t ^ 2) =
      (∫ t in Iio (0 : ℝ), Real.exp (-t ^ 2)) + ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2) := by
    rcases le_or_gt 0 u with hu | hu
    · rw [intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo,
        ← integral_Ico_eq_integral_Ioo, ← setIntegral_union (hdisj 0 u) measurableSet_Ico
          hint.integrableOn hint.integrableOn, Iio_union_Ico_eq_Iio hu]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hu.le,
        integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo]
      conv_rhs =>
        rw [← Iio_union_Ico_eq_Iio hu.le, setIntegral_union (hdisj u 0) measurableSet_Ico
          hint.integrableOn hint.integrableOn]
      ring
  rw [hseg, hIio0, TauCeti.Real.erf_def]
  field_simp

private lemma integral_Ioi_exp_neg_sq (u : ℝ) :
    ∫ t in Ioi u, Real.exp (-t ^ 2) = (Real.sqrt Real.pi / 2) * (1 - TauCeti.Real.erf u) := by
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hfull : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  have hsplit : (∫ t in Iio u, Real.exp (-t ^ 2)) + ∫ t in Ioi u, Real.exp (-t ^ 2) =
      ∫ t : ℝ, Real.exp (-t ^ 2) := by
    rw [← integral_Iic_eq_integral_Iio, ← compl_Iic]
    exact integral_add_compl measurableSet_Iic hint
  linarith [integral_Iio_exp_neg_sq u]

private lemma integral_Ioo_exp_neg_sq {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Ioo a b, Real.exp (-t ^ 2) =
      (Real.sqrt Real.pi / 2) * (TauCeti.Real.erf b - TauCeti.Real.erf a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hint : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
    have hdisj : Disjoint (Iic a) (Ioo a b) :=
      disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [mem_Iic, mem_Ioo] at hx1 hx2
        linarith
    have hsplit : (∫ t in Iic a, Real.exp (-t ^ 2)) + ∫ t in Ioo a b, Real.exp (-t ^ 2) =
        ∫ t in Iio b, Real.exp (-t ^ 2) := by
      rw [← setIntegral_union hdisj measurableSet_Ioo hint.integrableOn
        hint.integrableOn, Iic_union_Ioo_eq_Iio hlt]
    rw [integral_Iic_eq_integral_Iio] at hsplit
    linarith [integral_Iio_exp_neg_sq a, integral_Iio_exp_neg_sq b]

private lemma setIntegral_comp_mul_add (g : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ x in s, g (a * x + b) = a⁻¹ * ∫ y in (fun x ↦ a * x + b) '' s, g y := by
  have hs1_eq : (fun x ↦ a * x) '' s = (fun y ↦ a⁻¹ * y) ⁻¹' s := by
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [inv_mul_cancel_left₀ ha.ne']
    · intro hy
      exact ⟨a⁻¹ * y, hy, mul_inv_cancel_left₀ ha.ne' y⟩
  have hs1 : MeasurableSet ((fun x ↦ a * x) '' s) := by
    rw [hs1_eq]
    exact hs.preimage (measurable_const_mul a⁻¹)
  have hmul : ∫ x in s, g (a * x + b) = a⁻¹ * ∫ u in (fun x ↦ a * x) '' s, g (u + b) := by
    rw [← integral_indicator hs, ← integral_indicator hs1, ← smul_eq_mul,
      ← abs_of_pos (inv_pos.mpr ha), ← Measure.integral_comp_mul_left]
    congr 1 with x
    rw [hs1_eq]
    by_cases hx : x ∈ s <;> simp [hx, ha.ne']
  have hs2_eq : (fun u ↦ u + b) '' ((fun x ↦ a * x) '' s) =
      (fun y ↦ y - b) ⁻¹' ((fun x ↦ a * x) '' s) := by
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa using hu
    · intro hy
      exact ⟨y - b, hy, sub_add_cancel y b⟩
  have hs2 : MeasurableSet ((fun u ↦ u + b) '' ((fun x ↦ a * x) '' s)) := by
    rw [hs2_eq]
    exact hs1.preimage (measurable_sub_const b)
  have hadd : ∫ u in (fun x ↦ a * x) '' s, g (u + b) =
      ∫ y in (fun u ↦ u + b) '' ((fun x ↦ a * x) '' s), g y := by
    rw [← integral_indicator hs1, ← integral_indicator hs2,
      ← integral_add_right_eq_self (((fun u ↦ u + b) '' ((fun x ↦ a * x) '' s)).indicator g) b]
    congr 1 with u
    by_cases hu : u ∈ (fun x ↦ a * x) '' s
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (by simpa [hs2_eq] using hu)]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (by simpa [hs2_eq] using hu)]
  rw [hmul, hadd, ← image_comp]
  rfl

private lemma image_affine_Iio {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    (fun x ↦ a * x + b) '' Iio c = Iio (a * c + b) := by
  ext y
  simp only [mem_image, mem_Iio]
  constructor
  · rintro ⟨x, hx, rfl⟩
    linarith [mul_lt_mul_of_pos_left hx ha]
  · intro hy
    refine ⟨(y - b) / a, ?_, ?_⟩
    · rw [div_lt_iff₀ ha]
      linarith
    · field_simp [ha.ne']
      ring

private lemma image_affine_Ioi {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    (fun x ↦ a * x + b) '' Ioi c = Ioi (a * c + b) := by
  ext y
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    linarith [mul_lt_mul_of_pos_left hx ha]
  · intro hy
    refine ⟨(y - b) / a, ?_, ?_⟩
    · rw [lt_div_iff₀ ha]
      linarith
    · field_simp [ha.ne']
      ring

private lemma image_affine_Ioo {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    (fun x ↦ a * x + b) '' Ioo c d = Ioo (a * c + b) (a * d + b) := by
  ext y
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hcx, hxd⟩, rfl⟩
    exact ⟨by linarith [mul_lt_mul_of_pos_left hcx ha],
      by linarith [mul_lt_mul_of_pos_left hxd ha]⟩
  · rintro ⟨hcy, hyd⟩
    refine ⟨(y - b) / a, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ ha]
      linarith
    · rw [div_lt_iff₀ ha]
      linarith
    · field_simp [ha.ne']
      ring

private noncomputable def affineArg (γ σ X₀ c x : ℝ) : ℝ :=
  ((γ / σ) * (x - X₀) + (σ / γ) * (x - c)) / (Real.sqrt 2 * xiWidth γ σ)

private lemma affineArg_eq_linear {γ σ X₀ c x : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) :
    affineArg γ σ X₀ c x =
      (xiWidth γ σ / (Real.sqrt 2 * σ * γ)) * x +
        (-((γ / σ) * X₀ + (σ / γ) * c) / (Real.sqrt 2 * xiWidth γ σ)) := by
  have hξ : 0 < xiWidth γ σ := xiWidth_pos hγ hσ
  have hξ2 : (xiWidth γ σ) ^ 2 = γ ^ 2 + σ ^ 2 := xiWidth_sq hγ hσ
  have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [affineArg]
  field_simp [hγ.ne', hσ.ne', hξ.ne', hsqrt2]
  rw [hξ2]
  ring

private lemma gaussianKernel_mul_loyaltyFactor_eq {γ σ X₀ c x : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) :
    gaussianKernel σ (x - X₀) * loyaltyFactor γ c x =
      (Real.exp (-(X₀ - c) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2)) *
        Real.exp (-(affineArg γ σ X₀ c x) ^ 2) := by
  have hξ : 0 < xiWidth γ σ := xiWidth_pos hγ hσ
  have hξ2 : (xiWidth γ σ) ^ 2 = γ ^ 2 + σ ^ 2 := xiWidth_sq hγ hσ
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  rw [gaussianKernel_def, loyaltyFactor_def, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  simp only [affineArg]
  field_simp [hγ.ne', hσ.ne', hξ.ne']
  rw [hsqrt2, hξ2]
  ring

private lemma integrable_gaussianKernel_mul_loyaltyFactor {γ σ X₀ c : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) :
    Integrable (fun x ↦ gaussianKernel σ (x - X₀) * loyaltyFactor γ c x) := by
  have hξ : 0 < xiWidth γ σ := xiWidth_pos hγ hσ
  have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
  let a := xiWidth γ σ / (Real.sqrt 2 * σ * γ)
  let b := -((γ / σ) * X₀ + (σ / γ) * c) / (Real.sqrt 2 * xiWidth γ σ)
  have ha : 0 < a := by positivity
  have hint0 : Integrable (fun x : ℝ ↦ Real.exp (-(a * x + b) ^ 2)) := by
    have h1 : Integrable (fun u : ℝ ↦ Real.exp (-1 * u ^ 2)) :=
      integrable_exp_neg_mul_sq one_pos
    have h2 : Integrable (fun x : ℝ ↦ Real.exp (-1 * (a * (x + b / a)) ^ 2)) :=
      (h1.comp_mul_left' ha.ne').comp_add_right (b / a)
    refine h2.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hlin : a * (x + b / a) = a * x + b := by field_simp [ha.ne']
    rw [hlin, neg_one_mul]
  have heq : (fun x ↦ gaussianKernel σ (x - X₀) * loyaltyFactor γ c x) =
      fun x ↦ (Real.exp (-(X₀ - c) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) /
        Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(a * x + b) ^ 2) := by
    ext x
    rw [gaussianKernel_mul_loyaltyFactor_eq hγ hσ, affineArg_eq_linear hγ hσ]
  rw [heq]
  exact hint0.const_mul _

private lemma prefactor_mul_scale {γ σ X₀ c : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) :
    (Real.exp (-(X₀ - c) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2)) *
      (xiWidth γ σ / (Real.sqrt 2 * σ * γ))⁻¹ * (Real.sqrt Real.pi / 2) =
      γ * (Real.exp (-(X₀ - c) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / (2 * xiWidth γ σ)) := by
  have hξ : 0 < xiWidth γ σ := xiWidth_pos hγ hσ
  have hπ : 0 < Real.sqrt Real.pi := by positivity
  have hsqrt2 : 0 < Real.sqrt 2 := by positivity
  have hdenom : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt 2 * Real.sqrt Real.pi * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hdenom]
  field_simp [hγ.ne', hσ.ne', hξ.ne', hπ.ne', hsqrt2.ne']

private lemma setIntegral_gaussian_loyalty_eq (s : Set ℝ) (hs : MeasurableSet s)
    {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (X₀ c : ℝ) :
    ∫ x in s, gaussianKernel σ (x - X₀) * loyaltyFactor γ c x =
      (Real.exp (-(X₀ - c) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2)) *
        ((xiWidth γ σ / (Real.sqrt 2 * σ * γ))⁻¹ *
          ∫ y in (fun x ↦ (xiWidth γ σ / (Real.sqrt 2 * σ * γ)) * x +
            (-((γ / σ) * X₀ + (σ / γ) * c) / (Real.sqrt 2 * xiWidth γ σ))) '' s,
            Real.exp (-y ^ 2)) := by
  have hξ : 0 < xiWidth γ σ := xiWidth_pos hγ hσ
  have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
  have ha : 0 < xiWidth γ σ / (Real.sqrt 2 * σ * γ) := by positivity
  have hcongr : ∫ x in s, gaussianKernel σ (x - X₀) * loyaltyFactor γ c x =
      (Real.exp (-(X₀ - c) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2)) *
        ∫ x in s, Real.exp (-((xiWidth γ σ / (Real.sqrt 2 * σ * γ)) * x +
          (-((γ / σ) * X₀ + (σ / γ) * c) / (Real.sqrt 2 * xiWidth γ σ))) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hs fun x _ ↦ ?_
    rw [gaussianKernel_mul_loyaltyFactor_eq hγ hσ, affineArg_eq_linear hγ hσ]
  rw [hcongr, setIntegral_comp_mul_add (fun u ↦ Real.exp (-u ^ 2)) hs ha]

private lemma integral_Iio_gaussian_loyalty {γ σ X₀ c b : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) :
    ∫ x in Iio b, gaussianKernel σ (x - X₀) * loyaltyFactor γ c x =
      γ * (Real.exp (-(X₀ - c) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / (2 * xiWidth γ σ)) *
        (1 - TauCeti.Real.erf (-affineArg γ σ X₀ c b)) := by
  have hξ : 0 < xiWidth γ σ := xiWidth_pos hγ hσ
  have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
  have ha : 0 < xiWidth γ σ / (Real.sqrt 2 * σ * γ) := by positivity
  rw [setIntegral_gaussian_loyalty_eq (Iio b) measurableSet_Iio hγ hσ X₀ c,
    image_affine_Iio ha, integral_Iio_exp_neg_sq, ← affineArg_eq_linear hγ hσ,
    TauCeti.Real.erf_neg]
  have hpre := prefactor_mul_scale (X₀ := X₀) (c := c) hγ hσ
  calc
    (Real.exp (-(X₀ - c) ^ 2 / (2 * xiWidth γ σ ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2)) *
        ((xiWidth γ σ / (Real.sqrt 2 * σ * γ))⁻¹ *
          ((Real.sqrt Real.pi / 2) * (1 + TauCeti.Real.erf (affineArg γ σ X₀ c b))))
      = ((Real.exp (-(X₀ - c) ^ 2 / (2 * xiWidth γ σ ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2)) *
          (xiWidth γ σ / (Real.sqrt 2 * σ * γ))⁻¹ * (Real.sqrt Real.pi / 2)) *
        (1 + TauCeti.Real.erf (affineArg γ σ X₀ c b)) := by ring
    _ = γ * (Real.exp (-(X₀ - c) ^ 2 / (2 * xiWidth γ σ ^ 2)) / (2 * xiWidth γ σ)) *
          (1 - -TauCeti.Real.erf (affineArg γ σ X₀ c b)) := by rw [hpre]; ring

private lemma integral_Ioi_gaussian_loyalty {γ σ X₀ c b : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) :
    ∫ x in Ioi b, gaussianKernel σ (x - X₀) * loyaltyFactor γ c x =
      γ * (Real.exp (-(X₀ - c) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / (2 * xiWidth γ σ)) *
        (1 + TauCeti.Real.erf (-affineArg γ σ X₀ c b)) := by
  have hξ : 0 < xiWidth γ σ := xiWidth_pos hγ hσ
  have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
  have ha : 0 < xiWidth γ σ / (Real.sqrt 2 * σ * γ) := by positivity
  rw [setIntegral_gaussian_loyalty_eq (Ioi b) measurableSet_Ioi hγ hσ X₀ c,
    image_affine_Ioi ha, integral_Ioi_exp_neg_sq, ← affineArg_eq_linear hγ hσ,
    TauCeti.Real.erf_neg]
  have hpre := prefactor_mul_scale (X₀ := X₀) (c := c) hγ hσ
  calc
    (Real.exp (-(X₀ - c) ^ 2 / (2 * xiWidth γ σ ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2)) *
        ((xiWidth γ σ / (Real.sqrt 2 * σ * γ))⁻¹ *
          ((Real.sqrt Real.pi / 2) * (1 - TauCeti.Real.erf (affineArg γ σ X₀ c b))))
      = ((Real.exp (-(X₀ - c) ^ 2 / (2 * xiWidth γ σ ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2)) *
          (xiWidth γ σ / (Real.sqrt 2 * σ * γ))⁻¹ * (Real.sqrt Real.pi / 2)) *
        (1 - TauCeti.Real.erf (affineArg γ σ X₀ c b)) := by ring
    _ = γ * (Real.exp (-(X₀ - c) ^ 2 / (2 * xiWidth γ σ ^ 2)) / (2 * xiWidth γ σ)) *
          (1 + -TauCeti.Real.erf (affineArg γ σ X₀ c b)) := by rw [hpre]; ring

private lemma integral_Ioo_gaussian_loyalty {γ σ X₀ c b₁ b₂ : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) (hb : b₁ ≤ b₂) :
    ∫ x in Ioo b₁ b₂, gaussianKernel σ (x - X₀) * loyaltyFactor γ c x =
      γ * (Real.exp (-(X₀ - c) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / (2 * xiWidth γ σ)) *
        (TauCeti.Real.erf (-affineArg γ σ X₀ c b₁) -
          TauCeti.Real.erf (-affineArg γ σ X₀ c b₂)) := by
  have hξ : 0 < xiWidth γ σ := xiWidth_pos hγ hσ
  have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
  have ha : 0 < xiWidth γ σ / (Real.sqrt 2 * σ * γ) := by positivity
  have hab : (xiWidth γ σ / (Real.sqrt 2 * σ * γ)) * b₁ +
      (-((γ / σ) * X₀ + (σ / γ) * c) / (Real.sqrt 2 * xiWidth γ σ)) ≤
      (xiWidth γ σ / (Real.sqrt 2 * σ * γ)) * b₂ +
      (-((γ / σ) * X₀ + (σ / γ) * c) / (Real.sqrt 2 * xiWidth γ σ)) := by
    linarith [mul_le_mul_of_nonneg_left hb ha.le]
  rw [setIntegral_gaussian_loyalty_eq (Ioo b₁ b₂) measurableSet_Ioo hγ hσ X₀ c,
    image_affine_Ioo ha, integral_Ioo_exp_neg_sq hab, ← affineArg_eq_linear hγ hσ,
    ← affineArg_eq_linear hγ hσ, TauCeti.Real.erf_neg, TauCeti.Real.erf_neg]
  have hpre := prefactor_mul_scale (X₀ := X₀) (c := c) hγ hσ
  calc
    (Real.exp (-(X₀ - c) ^ 2 / (2 * xiWidth γ σ ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2)) *
        ((xiWidth γ σ / (Real.sqrt 2 * σ * γ))⁻¹ * ((Real.sqrt Real.pi / 2) *
          (TauCeti.Real.erf (affineArg γ σ X₀ c b₂) -
            TauCeti.Real.erf (affineArg γ σ X₀ c b₁))))
      = ((Real.exp (-(X₀ - c) ^ 2 / (2 * xiWidth γ σ ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2)) *
          (xiWidth γ σ / (Real.sqrt 2 * σ * γ))⁻¹ * (Real.sqrt Real.pi / 2)) *
        (TauCeti.Real.erf (affineArg γ σ X₀ c b₂) -
          TauCeti.Real.erf (affineArg γ σ X₀ c b₁)) := by ring
    _ = γ * (Real.exp (-(X₀ - c) ^ 2 / (2 * xiWidth γ σ ^ 2)) / (2 * xiWidth γ σ)) *
          (-TauCeti.Real.erf (affineArg γ σ X₀ c b₁) -
            -TauCeti.Real.erf (affineArg γ σ X₀ c b₂)) := by rw [hpre]; ring

/-! ### Closed-form three-candidate vote shares (Equations (24)–(26)) -/

/-- Closed-form Gaussian–error-function evaluation of the left candidate's vote share
`S_L(\ell, m, r)` for a Gaussian-smoothed empirical electorate.
Source correspondence: `eq:3C-S_L_evaluated` (`Candidate_voter_arxiv_version.tex:531-534`). -/
theorem threeCandidateShareL_eq_eval {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) (ℓ m r : ℝ) :
    threeCandidateShareL (smoothOpinionDensity w X σ) γ ℓ m r =
      threeCandidateShareLEval w X γ σ ℓ m r := by
  rw [threeCandidateShareL_def]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      IntegrableOn (fun x ↦ w i * (gaussianKernel σ (x - X i) * loyaltyFactor γ ℓ x))
        (Iio ((ℓ + m) / 2)) := fun i _ ↦
    ((integrable_gaussianKernel_mul_loyaltyFactor hγ hσ).const_mul (w i)).integrableOn
  have hrew : ∫ x in Iio ((ℓ + m) / 2), smoothOpinionDensity w X σ x * loyaltyFactor γ ℓ x =
      ∫ x in Iio ((ℓ + m) / 2),
        ∑ i : Fin n, w i * (gaussianKernel σ (x - X i) * loyaltyFactor γ ℓ x) := by
    refine setIntegral_congr_fun measurableSet_Iio fun x _ ↦ ?_
    rw [smoothOpinionDensity_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrew, integral_finsetSum _ hint]
  change (∑ i : Fin n, ∫ x in Iio ((ℓ + m) / 2),
      w i * (gaussianKernel σ (x - X i) * loyaltyFactor γ ℓ x)) =
    γ * ∑ i : Fin n, w i * (Real.exp (-(X i - ℓ) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) /
      (2 * xiWidth γ σ)) *
      (1 - TauCeti.Real.erf (-((γ / σ) * ((ℓ + m) / 2 - X i) + (σ / γ) * ((m - ℓ) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ)))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_Iio_gaussian_loyalty hγ hσ]
  have harg : -affineArg γ σ (X i) ℓ ((ℓ + m) / 2) =
      -((γ / σ) * ((ℓ + m) / 2 - X i) + (σ / γ) * ((m - ℓ) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ) := by
    simp only [affineArg]
    ring
  rw [harg]
  ring

/-- Closed-form Gaussian–error-function evaluation of the middle candidate's vote share
`S_M(\ell, m, r)` for a Gaussian-smoothed empirical electorate when `\ell \le r`.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:535-539`). -/
theorem threeCandidateShareM_eq_eval {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) {ℓ r : ℝ} (hlr : ℓ ≤ r) (m : ℝ) :
    threeCandidateShareM (smoothOpinionDensity w X σ) γ ℓ m r =
      threeCandidateShareMEval w X γ σ ℓ m r := by
  rw [threeCandidateShareM_def]
  have hmid : (ℓ + m) / 2 ≤ (m + r) / 2 := by linarith
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      IntegrableOn (fun x ↦ w i * (gaussianKernel σ (x - X i) * loyaltyFactor γ m x))
        (Ioo ((ℓ + m) / 2) ((m + r) / 2)) := fun i _ ↦
    ((integrable_gaussianKernel_mul_loyaltyFactor hγ hσ).const_mul (w i)).integrableOn
  have hrew : ∫ x in Ioo ((ℓ + m) / 2) ((m + r) / 2),
      smoothOpinionDensity w X σ x * loyaltyFactor γ m x =
      ∫ x in Ioo ((ℓ + m) / 2) ((m + r) / 2),
        ∑ i : Fin n, w i * (gaussianKernel σ (x - X i) * loyaltyFactor γ m x) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [smoothOpinionDensity_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrew, integral_finsetSum _ hint]
  change (∑ i : Fin n, ∫ x in Ioo ((ℓ + m) / 2) ((m + r) / 2),
      w i * (gaussianKernel σ (x - X i) * loyaltyFactor γ m x)) =
    γ * ∑ i : Fin n, w i * (Real.exp (-(X i - m) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) /
      (2 * xiWidth γ σ)) *
      (TauCeti.Real.erf (-((γ / σ) * ((ℓ + m) / 2 - X i) - (σ / γ) * ((m - ℓ) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ)) -
       TauCeti.Real.erf (-((γ / σ) * ((r + m) / 2 - X i) + (σ / γ) * ((r - m) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ)))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_Ioo_gaussian_loyalty hγ hσ hmid]
  have hargL : -affineArg γ σ (X i) m ((ℓ + m) / 2) =
      -((γ / σ) * ((ℓ + m) / 2 - X i) - (σ / γ) * ((m - ℓ) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ) := by
    simp only [affineArg]
    ring
  have hargR : -affineArg γ σ (X i) m ((m + r) / 2) =
      -((γ / σ) * ((r + m) / 2 - X i) + (σ / γ) * ((r - m) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ) := by
    simp only [affineArg]
    ring
  rw [hargL, hargR]
  ring

/-- Closed-form Gaussian–error-function evaluation of the right candidate's vote share
`S_R(\ell, m, r)` for a Gaussian-smoothed empirical electorate.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:540-543`). -/
theorem threeCandidateShareR_eq_eval {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) (ℓ m r : ℝ) :
    threeCandidateShareR (smoothOpinionDensity w X σ) γ ℓ m r =
      threeCandidateShareREval w X γ σ ℓ m r := by
  rw [threeCandidateShareR_def]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      IntegrableOn (fun x ↦ w i * (gaussianKernel σ (x - X i) * loyaltyFactor γ r x))
        (Ioi ((m + r) / 2)) := fun i _ ↦
    ((integrable_gaussianKernel_mul_loyaltyFactor hγ hσ).const_mul (w i)).integrableOn
  have hrew : ∫ x in Ioi ((m + r) / 2), smoothOpinionDensity w X σ x * loyaltyFactor γ r x =
      ∫ x in Ioi ((m + r) / 2),
        ∑ i : Fin n, w i * (gaussianKernel σ (x - X i) * loyaltyFactor γ r x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [smoothOpinionDensity_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrew, integral_finsetSum _ hint]
  change (∑ i : Fin n, ∫ x in Ioi ((m + r) / 2),
      w i * (gaussianKernel σ (x - X i) * loyaltyFactor γ r x)) =
    γ * ∑ i : Fin n, w i * (Real.exp (-(X i - r) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) /
      (2 * xiWidth γ σ)) *
      (1 + TauCeti.Real.erf (-((γ / σ) * ((m + r) / 2 - X i) - (σ / γ) * ((r - m) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ)))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_Ioi_gaussian_loyalty hγ hσ]
  have harg : -affineArg γ σ (X i) r ((m + r) / 2) =
      -((γ / σ) * ((m + r) / 2 - X i) - (σ / γ) * ((r - m) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ) := by
    simp only [affineArg]
    ring
  rw [harg]
  ring

/-! ### Closed-form partial derivatives (Equations (27)–(29)) -/

private lemma hasDerivAt_gaussianPrefactor {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (x₀ c : ℝ) :
    HasDerivAt (fun c' ↦ Real.exp (-(x₀ - c') ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / (2 * xiWidth γ σ))
      (Real.exp (-(x₀ - c) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) * (x₀ - c) / (2 * (xiWidth γ σ) ^ 3))
      c := by
  have hξ : 0 < xiWidth γ σ := xiWidth_pos hγ hσ
  have hsub : HasDerivAt (fun c' ↦ x₀ - c') (-1) c := by
    simpa using (hasDerivAt_id c).const_sub x₀
  have hsq : HasDerivAt (fun c' ↦ (x₀ - c') ^ 2) (2 * (x₀ - c) ^ 1 * (-1)) c :=
    hsub.pow 2
  have hexp_arg : HasDerivAt (fun c' ↦ -(x₀ - c') ^ 2 / (2 * (xiWidth γ σ) ^ 2))
      ((x₀ - c) / (xiWidth γ σ) ^ 2) c := by
    have h1 := hsq.neg.div_const (2 * (xiWidth γ σ) ^ 2)
    have hval : -(2 * (x₀ - c) ^ 1 * -1) / (2 * (xiWidth γ σ) ^ 2) =
        (x₀ - c) / (xiWidth γ σ) ^ 2 := by
      field_simp [hξ.ne']
    rwa [hval] at h1
  have hexp := hexp_arg.exp.div_const (2 * xiWidth γ σ)
  have hval2 : Real.exp (-(x₀ - c) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) *
      ((x₀ - c) / (xiWidth γ σ) ^ 2) / (2 * xiWidth γ σ) =
      Real.exp (-(x₀ - c) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) * (x₀ - c) / (2 * (xiWidth γ σ) ^ 3) := by
    field_simp [hξ.ne']
  rwa [hval2] at hexp

private lemma hasDerivAt_erf_linear {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (a b x : ℝ) :
    HasDerivAt
      (fun x' ↦ TauCeti.Real.erf (-(a * x' + b) / (Real.sqrt 2 * xiWidth γ σ)))
      (-(2 / Real.sqrt Real.pi) *
        Real.exp (-(a * x + b) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) *
        (a / (Real.sqrt 2 * xiWidth γ σ))) x := by
  have hξ : 0 < xiWidth γ σ := xiWidth_pos hγ hσ
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hlin : HasDerivAt (fun x' ↦ -(a * x' + b) / (Real.sqrt 2 * xiWidth γ σ))
      (-a / (Real.sqrt 2 * xiWidth γ σ)) x := by
    refine (((hasDerivAt_id x).const_mul a).add_const b).neg.div_const
      (Real.sqrt 2 * xiWidth γ σ) |>.congr_deriv ?_
    ring
  have herf := (TauCeti.Real.hasDerivAt_erf
    (-(a * x + b) / (Real.sqrt 2 * xiWidth γ σ))).comp x hlin
  have hsq : -(-(a * x + b) / (Real.sqrt 2 * xiWidth γ σ)) ^ 2 =
      -(a * x + b) ^ 2 / (2 * (xiWidth γ σ) ^ 2) := by
    field_simp [hξ.ne']
    rw [hsqrt2]
  rw [hsq] at herf
  refine herf.congr_deriv ?_
  ring

private lemma prefactor_erf_deriv_const {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) :
    (1 / (2 * xiWidth γ σ)) * (2 / Real.sqrt Real.pi) *
      ((1 / 2 * (γ / σ - σ / γ)) / (Real.sqrt 2 * xiWidth γ σ)) =
      (1 / (Real.sqrt (8 * Real.pi) * (xiWidth γ σ) ^ 2)) * (γ / σ - σ / γ) := by
  have hξ : 0 < xiWidth γ σ := xiWidth_pos hγ hσ
  have hπ : 0 < Real.sqrt Real.pi := by positivity
  have hsqrt2 : 0 < Real.sqrt 2 := by positivity
  have h8 : Real.sqrt (8 * Real.pi) = 2 * Real.sqrt 2 * Real.sqrt Real.pi := by
    have : 8 * Real.pi = 2 ^ 2 * (2 * Real.pi) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity)]
    ring
  rw [h8]
  field_simp [hξ.ne', hπ.ne', hsqrt2.ne']

/-- Closed-form partial derivative `\partial S_L^{\mathrm{eval}} / \partial \ell`.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:547-554`). -/
theorem hasDerivAt_threeCandidateShareLEval {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) (ℓ m r : ℝ) :
    HasDerivAt (fun ℓ' ↦ threeCandidateShareLEval w X γ σ ℓ' m r)
      (threeCandidateDerivLEval w X γ σ ℓ m r) ℓ := by
  let d1 : Fin n → ℝ := fun i ↦
    w i * (Real.exp (-(X i - ℓ) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) * (X i - ℓ) /
      (2 * (xiWidth γ σ) ^ 3)) *
      (1 - TauCeti.Real.erf (-((γ / σ) * ((ℓ + m) / 2 - X i) + (σ / γ) * ((m - ℓ) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ)))
  let d2 : Fin n → ℝ := fun i ↦
    w i * (Real.exp (-(X i - ℓ) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) /
      (Real.sqrt (8 * Real.pi) * (xiWidth γ σ) ^ 2)) * (γ / σ - σ / γ) *
      Real.exp (-((γ / σ) * ((ℓ + m) / 2 - X i) + (σ / γ) * ((m - ℓ) / 2)) ^ 2 /
        (2 * (xiWidth γ σ) ^ 2))
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun ℓ' ↦ w i * (Real.exp (-(X i - ℓ') ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / (2 * xiWidth γ σ)) *
          (1 - TauCeti.Real.erf (-((γ / σ) * ((ℓ' + m) / 2 - X i) + (σ / γ) * ((m - ℓ') / 2)) /
            (Real.sqrt 2 * xiWidth γ σ))))
        (d1 i + d2 i) ℓ := by
    intro i _
    let a := (1 / 2) * (γ / σ - σ / γ)
    let b := (γ / σ) * (m / 2 - X i) + (σ / γ) * (m / 2)
    have hlin_eq : ∀ ℓ', (γ / σ) * ((ℓ' + m) / 2 - X i) + (σ / γ) * ((m - ℓ') / 2) =
        a * ℓ' + b := fun ℓ' ↦ by simp only [a, b]; ring
    have herf0 := (hasDerivAt_erf_linear hγ hσ a b ℓ).const_sub 1
    have herf : HasDerivAt
        (fun ℓ' ↦ 1 - TauCeti.Real.erf (-((γ / σ) * ((ℓ' + m) / 2 - X i) +
          (σ / γ) * ((m - ℓ') / 2)) / (Real.sqrt 2 * xiWidth γ σ)))
        ((2 / Real.sqrt Real.pi) *
          Real.exp (-((γ / σ) * ((ℓ + m) / 2 - X i) + (σ / γ) * ((m - ℓ) / 2)) ^ 2 /
            (2 * (xiWidth γ σ) ^ 2)) * (a / (Real.sqrt 2 * xiWidth γ σ))) ℓ := by
      refine herf0.congr_deriv ?_ |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ℓ' ↦ by dsimp only; rw [hlin_eq])
      rw [hlin_eq]
      ring
    have hpref := (hasDerivAt_gaussianPrefactor hγ hσ (X i) ℓ).const_mul (w i)
    refine (hpref.mul herf).congr_deriv ?_
    have hc := prefactor_erf_deriv_const hγ hσ
    dsimp only [d1, d2]
    calc
      w i * (Real.exp (-(X i - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) * (X i - ℓ) /
          (2 * xiWidth γ σ ^ 3)) *
          (1 - TauCeti.Real.erf (-((γ / σ) * ((ℓ + m) / 2 - X i) + (σ / γ) * ((m - ℓ) / 2)) /
            (Real.sqrt 2 * xiWidth γ σ))) +
        w i * (Real.exp (-(X i - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) / (2 * xiWidth γ σ)) *
          ((2 / Real.sqrt Real.pi) *
            Real.exp (-((γ / σ) * ((ℓ + m) / 2 - X i) + (σ / γ) * ((m - ℓ) / 2)) ^ 2 /
              (2 * xiWidth γ σ ^ 2)) * (a / (Real.sqrt 2 * xiWidth γ σ)))
        = w i * (Real.exp (-(X i - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) * (X i - ℓ) /
            (2 * xiWidth γ σ ^ 3)) *
            (1 - TauCeti.Real.erf (-((γ / σ) * ((ℓ + m) / 2 - X i) + (σ / γ) * ((m - ℓ) / 2)) /
              (Real.sqrt 2 * xiWidth γ σ))) +
          w i * Real.exp (-(X i - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) *
            ((1 / (2 * xiWidth γ σ)) * (2 / Real.sqrt Real.pi) *
              (a / (Real.sqrt 2 * xiWidth γ σ))) *
            Real.exp (-((γ / σ) * ((ℓ + m) / 2 - X i) + (σ / γ) * ((m - ℓ) / 2)) ^ 2 /
              (2 * xiWidth γ σ ^ 2)) := by ring
      _ = _ := by
          dsimp only [a]
          rw [hc]
          ring
  have hsum := (HasDerivAt.sum hterm).const_mul γ
  have heq_fn : (fun ℓ' ↦ threeCandidateShareLEval w X γ σ ℓ' m r) =
      fun ℓ' ↦ γ * (∑ i : Fin n, fun y ↦
        w i * (Real.exp (-(X i - y) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / (2 * xiWidth γ σ)) *
          (1 - TauCeti.Real.erf (-((γ / σ) * ((y + m) / 2 - X i) + (σ / γ) * ((m - y) / 2)) /
            (Real.sqrt 2 * xiWidth γ σ)))) ℓ' := by
    ext ℓ'
    simp only [Finset.sum_apply]
    rfl
  have heq_deriv : γ * ∑ i : Fin n, (d1 i + d2 i) = threeCandidateDerivLEval w X γ σ ℓ m r := by
    rw [Finset.sum_add_distrib, mul_add]
    rfl
  rw [heq_fn, ← heq_deriv]
  exact hsum

/-- Closed-form partial derivative `\partial S_L / \partial \ell` for a Gaussian-smoothed
empirical electorate.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:547-554`). -/
theorem hasDerivAt_threeCandidateShareL {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) (ℓ m r : ℝ) :
    HasDerivAt (fun ℓ' ↦ threeCandidateShareL (smoothOpinionDensity w X σ) γ ℓ' m r)
      (threeCandidateDerivLEval w X γ σ ℓ m r) ℓ :=
  (hasDerivAt_threeCandidateShareLEval w X hγ hσ ℓ m r).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ℓ' ↦ threeCandidateShareL_eq_eval w X hγ hσ ℓ' m r)

/-- Closed-form partial derivative `\partial S_M^{\mathrm{eval}} / \partial m`.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:556-570`). -/
theorem hasDerivAt_threeCandidateShareMEval {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) (ℓ m r : ℝ) :
    HasDerivAt (fun m' ↦ threeCandidateShareMEval w X γ σ ℓ m' r)
      (threeCandidateDerivMEval w X γ σ ℓ m r) m := by
  let d1 : Fin n → ℝ := fun i ↦
    w i * (Real.exp (-(X i - m) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) * (X i - m) /
      (2 * (xiWidth γ σ) ^ 3)) *
      (TauCeti.Real.erf (-((γ / σ) * ((ℓ + m) / 2 - X i) - (σ / γ) * ((m - ℓ) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ)) -
       TauCeti.Real.erf (-((γ / σ) * ((m + r) / 2 - X i) + (σ / γ) * ((r - m) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ)))
  let d2 : Fin n → ℝ := fun i ↦
    w i * (Real.exp (-(X i - m) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) /
      (Real.sqrt (8 * Real.pi) * (xiWidth γ σ) ^ 2)) * (γ / σ - σ / γ) *
      Real.exp (-((γ / σ) * ((ℓ + m) / 2 - X i) - (σ / γ) * ((m - ℓ) / 2)) ^ 2 /
        (2 * (xiWidth γ σ) ^ 2))
  let d3 : Fin n → ℝ := fun i ↦
    w i * (Real.exp (-(X i - m) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) /
      (Real.sqrt (8 * Real.pi) * (xiWidth γ σ) ^ 2)) * (γ / σ - σ / γ) *
      Real.exp (-((γ / σ) * ((m + r) / 2 - X i) + (σ / γ) * ((r - m) / 2)) ^ 2 /
        (2 * (xiWidth γ σ) ^ 2))
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun m' ↦ w i * (Real.exp (-(X i - m') ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / (2 * xiWidth γ σ)) *
          (TauCeti.Real.erf (-((γ / σ) * ((ℓ + m') / 2 - X i) - (σ / γ) * ((m' - ℓ) / 2)) /
            (Real.sqrt 2 * xiWidth γ σ)) -
           TauCeti.Real.erf (-((γ / σ) * ((r + m') / 2 - X i) + (σ / γ) * ((r - m') / 2)) /
            (Real.sqrt 2 * xiWidth γ σ))))
        (d1 i - d2 i + d3 i) m := by
    intro i _
    let a := (1 / 2) * (γ / σ - σ / γ)
    let bL := (γ / σ) * (ℓ / 2 - X i) + (σ / γ) * (ℓ / 2)
    let bR := (γ / σ) * (r / 2 - X i) + (σ / γ) * (r / 2)
    have hlinL : ∀ m', (γ / σ) * ((ℓ + m') / 2 - X i) - (σ / γ) * ((m' - ℓ) / 2) =
        a * m' + bL := fun m' ↦ by simp only [a, bL]; ring
    have hlinR : ∀ m', (γ / σ) * ((r + m') / 2 - X i) + (σ / γ) * ((r - m') / 2) =
        a * m' + bR := fun m' ↦ by simp only [a, bR]; ring
    have herfL : HasDerivAt
        (fun m' ↦ TauCeti.Real.erf (-((γ / σ) * ((ℓ + m') / 2 - X i) -
          (σ / γ) * ((m' - ℓ) / 2)) / (Real.sqrt 2 * xiWidth γ σ)))
        (-(2 / Real.sqrt Real.pi) *
          Real.exp (-((γ / σ) * ((ℓ + m) / 2 - X i) - (σ / γ) * ((m - ℓ) / 2)) ^ 2 /
            (2 * (xiWidth γ σ) ^ 2)) * (a / (Real.sqrt 2 * xiWidth γ σ))) m := by
      refine (hasDerivAt_erf_linear hγ hσ a bL m).congr_deriv ?_ |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun m' ↦ by dsimp only; rw [hlinL])
      rw [hlinL]
    have herfR : HasDerivAt
        (fun m' ↦ TauCeti.Real.erf (-((γ / σ) * ((r + m') / 2 - X i) +
          (σ / γ) * ((r - m') / 2)) / (Real.sqrt 2 * xiWidth γ σ)))
        (-(2 / Real.sqrt Real.pi) *
          Real.exp (-((γ / σ) * ((m + r) / 2 - X i) + (σ / γ) * ((r - m) / 2)) ^ 2 /
            (2 * (xiWidth γ σ) ^ 2)) * (a / (Real.sqrt 2 * xiWidth γ σ))) m := by
      refine (hasDerivAt_erf_linear hγ hσ a bR m).congr_deriv ?_ |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun m' ↦ by dsimp only; rw [hlinR])
      have hmr : a * m + bR = (γ / σ) * ((m + r) / 2 - X i) + (σ / γ) * ((r - m) / 2) := by
        simp only [a, bR]; ring
      rw [hmr]
    have hpref := (hasDerivAt_gaussianPrefactor hγ hσ (X i) m).const_mul (w i)
    refine (hpref.mul (herfL.sub herfR)).congr_deriv ?_
    have hc := prefactor_erf_deriv_const hγ hσ
    have hrm : (r + m) / 2 = (m + r) / 2 := by ring
    dsimp only [d1, d2, d3]
    simp only [Pi.sub_apply]
    rw [hrm]
    calc
      w i * (Real.exp (-(X i - m) ^ 2 / (2 * xiWidth γ σ ^ 2)) * (X i - m) /
          (2 * xiWidth γ σ ^ 3)) *
          (TauCeti.Real.erf (-((γ / σ) * ((ℓ + m) / 2 - X i) - (σ / γ) * ((m - ℓ) / 2)) /
            (Real.sqrt 2 * xiWidth γ σ)) -
           TauCeti.Real.erf (-((γ / σ) * ((m + r) / 2 - X i) + (σ / γ) * ((r - m) / 2)) /
            (Real.sqrt 2 * xiWidth γ σ))) +
        w i * (Real.exp (-(X i - m) ^ 2 / (2 * xiWidth γ σ ^ 2)) / (2 * xiWidth γ σ)) *
          (-(2 / Real.sqrt Real.pi) *
            Real.exp (-((γ / σ) * ((ℓ + m) / 2 - X i) - (σ / γ) * ((m - ℓ) / 2)) ^ 2 /
              (2 * xiWidth γ σ ^ 2)) * (a / (Real.sqrt 2 * xiWidth γ σ)) -
          -(2 / Real.sqrt Real.pi) *
            Real.exp (-((γ / σ) * ((m + r) / 2 - X i) + (σ / γ) * ((r - m) / 2)) ^ 2 /
              (2 * xiWidth γ σ ^ 2)) * (a / (Real.sqrt 2 * xiWidth γ σ)))
        = w i * (Real.exp (-(X i - m) ^ 2 / (2 * xiWidth γ σ ^ 2)) * (X i - m) /
            (2 * xiWidth γ σ ^ 3)) *
            (TauCeti.Real.erf (-((γ / σ) * ((ℓ + m) / 2 - X i) - (σ / γ) * ((m - ℓ) / 2)) /
              (Real.sqrt 2 * xiWidth γ σ)) -
             TauCeti.Real.erf (-((γ / σ) * ((m + r) / 2 - X i) + (σ / γ) * ((r - m) / 2)) /
              (Real.sqrt 2 * xiWidth γ σ))) -
          w i * Real.exp (-(X i - m) ^ 2 / (2 * xiWidth γ σ ^ 2)) *
            ((1 / (2 * xiWidth γ σ)) * (2 / Real.sqrt Real.pi) *
              (a / (Real.sqrt 2 * xiWidth γ σ))) *
            Real.exp (-((γ / σ) * ((ℓ + m) / 2 - X i) - (σ / γ) * ((m - ℓ) / 2)) ^ 2 /
              (2 * xiWidth γ σ ^ 2)) +
          w i * Real.exp (-(X i - m) ^ 2 / (2 * xiWidth γ σ ^ 2)) *
            ((1 / (2 * xiWidth γ σ)) * (2 / Real.sqrt Real.pi) *
              (a / (Real.sqrt 2 * xiWidth γ σ))) *
            Real.exp (-((γ / σ) * ((m + r) / 2 - X i) + (σ / γ) * ((r - m) / 2)) ^ 2 /
              (2 * xiWidth γ σ ^ 2)) := by ring
      _ = _ := by
          dsimp only [a]
          rw [hc]
          ring
  have hsum := (HasDerivAt.sum hterm).const_mul γ
  have heq_fn : (fun m' ↦ threeCandidateShareMEval w X γ σ ℓ m' r) =
      fun m' ↦ γ * (∑ i : Fin n, fun y ↦
        w i * (Real.exp (-(X i - y) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / (2 * xiWidth γ σ)) *
          (TauCeti.Real.erf (-((γ / σ) * ((ℓ + y) / 2 - X i) - (σ / γ) * ((y - ℓ) / 2)) /
            (Real.sqrt 2 * xiWidth γ σ)) -
           TauCeti.Real.erf (-((γ / σ) * ((r + y) / 2 - X i) + (σ / γ) * ((r - y) / 2)) /
            (Real.sqrt 2 * xiWidth γ σ)))) m' := by
    ext m'
    simp only [Finset.sum_apply]
    rfl
  have heq_deriv : γ * ∑ i : Fin n, (d1 i - d2 i + d3 i) =
      threeCandidateDerivMEval w X γ σ ℓ m r := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    rfl
  rw [heq_fn, ← heq_deriv]
  exact hsum

/-- Closed-form partial derivative `\partial S_M / \partial m` for a Gaussian-smoothed
empirical electorate when `\ell < r`.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:556-570`). -/
theorem hasDerivAt_threeCandidateShareM {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) {ℓ r : ℝ} (hlr : ℓ < r) (m : ℝ) :
    HasDerivAt (fun m' ↦ threeCandidateShareM (smoothOpinionDensity w X σ) γ ℓ m' r)
      (threeCandidateDerivMEval w X γ σ ℓ m r) m :=
  (hasDerivAt_threeCandidateShareMEval w X hγ hσ ℓ m r).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun m' ↦ threeCandidateShareM_eq_eval w X hγ hσ hlr.le m')

/-- Closed-form partial derivative `\partial S_R^{\mathrm{eval}} / \partial r`.
Source correspondence: `eq:3C-dS_R_evaluated` (`Candidate_voter_arxiv_version.tex:572-579`). -/
theorem hasDerivAt_threeCandidateShareREval {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) (ℓ m r : ℝ) :
    HasDerivAt (fun r' ↦ threeCandidateShareREval w X γ σ ℓ m r')
      (threeCandidateDerivREval w X γ σ ℓ m r) r := by
  let d1 : Fin n → ℝ := fun i ↦
    w i * (Real.exp (-(X i - r) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) * (X i - r) /
      (2 * (xiWidth γ σ) ^ 3)) *
      (1 + TauCeti.Real.erf (-((γ / σ) * ((m + r) / 2 - X i) - (σ / γ) * ((r - m) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ)))
  let d2 : Fin n → ℝ := fun i ↦
    w i * (Real.exp (-(X i - r) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) /
      (Real.sqrt (8 * Real.pi) * (xiWidth γ σ) ^ 2)) * (γ / σ - σ / γ) *
      Real.exp (-((γ / σ) * ((m + r) / 2 - X i) - (σ / γ) * ((r - m) / 2)) ^ 2 /
        (2 * (xiWidth γ σ) ^ 2))
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun r' ↦ w i * (Real.exp (-(X i - r') ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / (2 * xiWidth γ σ)) *
          (1 + TauCeti.Real.erf (-((γ / σ) * ((m + r') / 2 - X i) - (σ / γ) * ((r' - m) / 2)) /
            (Real.sqrt 2 * xiWidth γ σ))))
        (d1 i - d2 i) r := by
    intro i _
    let a := (1 / 2) * (γ / σ - σ / γ)
    let b := (γ / σ) * (m / 2 - X i) + (σ / γ) * (m / 2)
    have hlin_eq : ∀ r', (γ / σ) * ((m + r') / 2 - X i) - (σ / γ) * ((r' - m) / 2) =
        a * r' + b := fun r' ↦ by simp only [a, b]; ring
    have herf0 := (hasDerivAt_erf_linear hγ hσ a b r).const_add 1
    have herf : HasDerivAt
        (fun r' ↦ 1 + TauCeti.Real.erf (-((γ / σ) * ((m + r') / 2 - X i) -
          (σ / γ) * ((r' - m) / 2)) / (Real.sqrt 2 * xiWidth γ σ)))
        (-(2 / Real.sqrt Real.pi) *
          Real.exp (-((γ / σ) * ((m + r) / 2 - X i) - (σ / γ) * ((r - m) / 2)) ^ 2 /
            (2 * (xiWidth γ σ) ^ 2)) * (a / (Real.sqrt 2 * xiWidth γ σ))) r := by
      refine herf0.congr_deriv ?_ |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r' ↦ by dsimp only; rw [hlin_eq])
      rw [hlin_eq]
    have hpref := (hasDerivAt_gaussianPrefactor hγ hσ (X i) r).const_mul (w i)
    refine (hpref.mul herf).congr_deriv ?_
    have hc := prefactor_erf_deriv_const hγ hσ
    dsimp only [d1, d2]
    calc
      w i * (Real.exp (-(X i - r) ^ 2 / (2 * xiWidth γ σ ^ 2)) * (X i - r) /
          (2 * xiWidth γ σ ^ 3)) *
          (1 + TauCeti.Real.erf (-((γ / σ) * ((m + r) / 2 - X i) - (σ / γ) * ((r - m) / 2)) /
            (Real.sqrt 2 * xiWidth γ σ))) +
        w i * (Real.exp (-(X i - r) ^ 2 / (2 * xiWidth γ σ ^ 2)) / (2 * xiWidth γ σ)) *
          (-(2 / Real.sqrt Real.pi) *
            Real.exp (-((γ / σ) * ((m + r) / 2 - X i) - (σ / γ) * ((r - m) / 2)) ^ 2 /
              (2 * xiWidth γ σ ^ 2)) * (a / (Real.sqrt 2 * xiWidth γ σ)))
        = w i * (Real.exp (-(X i - r) ^ 2 / (2 * xiWidth γ σ ^ 2)) * (X i - r) /
            (2 * xiWidth γ σ ^ 3)) *
            (1 + TauCeti.Real.erf (-((γ / σ) * ((m + r) / 2 - X i) - (σ / γ) * ((r - m) / 2)) /
              (Real.sqrt 2 * xiWidth γ σ))) -
          w i * Real.exp (-(X i - r) ^ 2 / (2 * xiWidth γ σ ^ 2)) *
            ((1 / (2 * xiWidth γ σ)) * (2 / Real.sqrt Real.pi) *
              (a / (Real.sqrt 2 * xiWidth γ σ))) *
            Real.exp (-((γ / σ) * ((m + r) / 2 - X i) - (σ / γ) * ((r - m) / 2)) ^ 2 /
              (2 * xiWidth γ σ ^ 2)) := by ring
      _ = _ := by
          dsimp only [a]
          rw [hc]
          ring
  have hsum := (HasDerivAt.sum hterm).const_mul γ
  have heq_fn : (fun r' ↦ threeCandidateShareREval w X γ σ ℓ m r') =
      fun r' ↦ γ * (∑ i : Fin n, fun y ↦
        w i * (Real.exp (-(X i - y) ^ 2 / (2 * (xiWidth γ σ) ^ 2)) / (2 * xiWidth γ σ)) *
          (1 + TauCeti.Real.erf (-((γ / σ) * ((m + y) / 2 - X i) - (σ / γ) * ((y - m) / 2)) /
            (Real.sqrt 2 * xiWidth γ σ)))) r' := by
    ext r'
    simp only [Finset.sum_apply]
    rfl
  have heq_deriv : γ * ∑ i : Fin n, (d1 i - d2 i) = threeCandidateDerivREval w X γ σ ℓ m r := by
    rw [Finset.sum_sub_distrib, mul_sub]
    rfl
  rw [heq_fn, ← heq_deriv]
  exact hsum

/-- Closed-form partial derivative `\partial S_R / \partial r` for a Gaussian-smoothed
empirical electorate.
Source correspondence: `eq:3C-dS_R_evaluated` (`Candidate_voter_arxiv_version.tex:572-579`). -/
theorem hasDerivAt_threeCandidateShareR {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) (ℓ m r : ℝ) :
    HasDerivAt (fun r' ↦ threeCandidateShareR (smoothOpinionDensity w X σ) γ ℓ m r')
      (threeCandidateDerivREval w X γ σ ℓ m r) r :=
  (hasDerivAt_threeCandidateShareREval w X hγ hσ ℓ m r).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r' ↦ threeCandidateShareR_eq_eval w X hγ hσ ℓ m r')

/-- Along a three-candidate steepest-ascent trajectory (`IsThreeCandidateSol`) for a
Gaussian-smoothed empirical electorate with `\ell(t) < r(t)`, the candidate velocities equal
`\alpha`, `\kappa`, `\beta` times the closed-form partial derivatives
`threeCandidateDerivLEval`, `threeCandidateDerivMEval`, and `threeCandidateDerivREval`.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:520-524`). -/
theorem hasDerivAt_of_isThreeCandidateSol_smooth {n : ℕ} {w X : ℝ → Fin n → ℝ}
    {γ σ α κ β : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) {ℓ m r : ℝ → ℝ} {s : Set ℝ}
    (hsol : IsThreeCandidateSol
      (fun x t ↦ smoothOpinionDensity (w t) (X t) σ x) γ α κ β ℓ m r s)
    {t : ℝ} (ht : t ∈ s) (hlr : ℓ t < r t) :
    HasDerivAt ℓ (α * threeCandidateDerivLEval (w t) (X t) γ σ (ℓ t) (m t) (r t)) t ∧
    HasDerivAt m (κ * threeCandidateDerivMEval (w t) (X t) γ σ (ℓ t) (m t) (r t)) t ∧
    HasDerivAt r (β * threeCandidateDerivREval (w t) (X t) γ σ (ℓ t) (m t) (r t)) t := by
  obtain ⟨hℓ, hm, hr⟩ := hsol t ht
  have hdL :
      deriv (fun ℓ' ↦ threeCandidateShareL (smoothOpinionDensity (w t) (X t) σ)
        γ ℓ' (m t) (r t)) (ℓ t) = threeCandidateDerivLEval (w t) (X t) γ σ (ℓ t) (m t) (r t) :=
    (hasDerivAt_threeCandidateShareL (w t) (X t) hγ hσ (ℓ t) (m t) (r t)).deriv
  have hdM :
      deriv (fun m' ↦ threeCandidateShareM (smoothOpinionDensity (w t) (X t) σ)
        γ (ℓ t) m' (r t)) (m t) = threeCandidateDerivMEval (w t) (X t) γ σ (ℓ t) (m t) (r t) :=
    (hasDerivAt_threeCandidateShareM (w t) (X t) hγ hσ hlr (m t)).deriv
  have hdR :
      deriv (fun r' ↦ threeCandidateShareR (smoothOpinionDensity (w t) (X t) σ)
        γ (ℓ t) (m t) r') (r t) = threeCandidateDerivREval (w t) (X t) γ σ (ℓ t) (m t) (r t) :=
    (hasDerivAt_threeCandidateShareR (w t) (X t) hγ hσ (ℓ t) (m t) (r t)).deriv
  rw [hdL] at hℓ
  rw [hdM] at hm
  rw [hdR] at hr
  exact ⟨hℓ, hm, hr⟩

/-- Non-vacuity of `IsThreeCandidateSol` on a non-degenerate two-cluster Gaussian-smoothed
electorate (`n = 2`, distinct opinions `X t 0 ≠ X t 1`) with strictly ordered global equilibrium
candidate positions `\ell(t) < m(t) < r(t)` for all `t ∈ ℝ`. -/
theorem exists_isThreeCandidateSol_smooth :
    ∃ (w X : ℝ → Fin 2 → ℝ) (ℓ m r : ℝ → ℝ),
      (∀ t i, 0 ≤ w t i) ∧ (∀ t, ∑ i, w t i = 1) ∧
      (∀ t, X t 0 ≠ X t 1) ∧ (∀ t, ℓ t < m t ∧ m t < r t) ∧
      IsThreeCandidateSol
        (fun x t ↦ smoothOpinionDensity (w t) (X t) 1 x) 1 1 1 1 ℓ m r Set.univ := by
  let w : ℝ → Fin 2 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
  let X : ℝ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then (-2 : ℝ) else 2
  let ξ : ℝ := xiWidth 1 1
  have hξ_pos : 0 < ξ := xiWidth_pos zero_lt_one zero_lt_one
  have hξ_eq : ξ = Real.sqrt 2 := by
    simp only [ξ, xiWidth_def]
    norm_num
  have hξ_sq : ξ ^ 2 = 2 := by
    rw [hξ_eq, Real.sq_sqrt (by norm_num)]
  have hdenom : Real.sqrt 2 * ξ = 2 := by
    rw [hξ_eq, Real.mul_self_sqrt (by norm_num)]
  let g : ℝ → ℝ := fun c ↦ threeCandidateDerivLEval (w 0) (X 0) 1 1 (-c) 0 c
  have hg_eq : ∀ c : ℝ,
      g c = (1 / 2) * (Real.exp (-(-2 + c) ^ 2 / 4) * (-2 + c) / (2 * ξ ^ 3)) *
              (1 + TauCeti.Real.erf 1) +
            (1 / 2) * (Real.exp (-(2 + c) ^ 2 / 4) * (2 + c) / (2 * ξ ^ 3)) *
              (1 - TauCeti.Real.erf 1) := by
    intro c
    change
      1 * ∑ i : Fin 2,
        w 0 i * (Real.exp (-(X 0 i - -c) ^ 2 / (2 * ξ ^ 2)) * (X 0 i - -c) / (2 * ξ ^ 3)) *
          (1 - TauCeti.Real.erf (-((1 / 1) * ((-c + 0) / 2 - X 0 i) +
            (1 / 1) * ((0 - -c) / 2)) / (Real.sqrt 2 * ξ))) +
      1 * ∑ i : Fin 2,
        w 0 i * (Real.exp (-(X 0 i - -c) ^ 2 / (2 * ξ ^ 2)) /
          (Real.sqrt (8 * Real.pi) * ξ ^ 2)) * (1 / 1 - 1 / 1) *
          Real.exp (-((1 / 1) * ((-c + 0) / 2 - X 0 i) +
            (1 / 1) * ((0 - -c) / 2)) ^ 2 / (2 * ξ ^ 2)) = _
    simp only [Fin.sum_univ_two, w, X, ↓reduceIte, Fin.isValue, one_ne_zero, one_mul,
      hξ_sq, hdenom]
    have harg0 : -((1 / 1 : ℝ) * ((-c + 0) / 2 - -2) + (1 / 1) * ((0 - -c) / 2)) / 2 = -1 := by
      ring
    have harg1 : -((1 / 1 : ℝ) * ((-c + 0) / 2 - 2) + (1 / 1) * ((0 - -c) / 2)) / 2 = 1 := by
      ring
    have hsq0 : -((-2 : ℝ) - -c) ^ 2 / (2 * 2) = -(-2 + c) ^ 2 / 4 := by ring
    have hsq1 : -((2 : ℝ) - -c) ^ 2 / (2 * 2) = -(2 + c) ^ 2 / 4 := by ring
    rw [harg0, harg1, hsq0, hsq1, TauCeti.Real.erf_neg]
    ring
  have hg_cont : Continuous g := by
    have hfun : g = fun c : ℝ ↦
        (1 / 2) * (Real.exp (-(-2 + c) ^ 2 / 4) * (-2 + c) / (2 * ξ ^ 3)) *
          (1 + TauCeti.Real.erf 1) +
        (1 / 2) * (Real.exp (-(2 + c) ^ 2 / 4) * (2 + c) / (2 * ξ ^ 3)) *
          (1 - TauCeti.Real.erf 1) := funext hg_eq
    rw [hfun]
    fun_prop
  have hg0 : g 0 < 0 := by
    rw [hg_eq 0]
    have herf_pos : 0 < TauCeti.Real.erf 1 := TauCeti.Real.erf_pos zero_lt_one
    have hval :
        (1 / 2) * (Real.exp (-(-2 + 0) ^ 2 / 4) * (-2 + 0) / (2 * ξ ^ 3)) *
            (1 + TauCeti.Real.erf 1) +
          (1 / 2) * (Real.exp (-(2 + 0) ^ 2 / 4) * (2 + 0) / (2 * ξ ^ 3)) *
            (1 - TauCeti.Real.erf 1) =
          -(Real.exp (-1) * TauCeti.Real.erf 1 / ξ ^ 3) := by
      norm_num
      ring
    rw [hval]
    have hpos : 0 < Real.exp (-1) * TauCeti.Real.erf 1 / ξ ^ 3 := by positivity
    linarith
  have hg2 : 0 < g 2 := by
    rw [hg_eq 2]
    have h1m : 0 < 1 - TauCeti.Real.erf 1 := sub_pos.mpr (TauCeti.Real.erf_lt_one 1)
    have hval :
        (1 / 2) * (Real.exp (-(-2 + 2) ^ 2 / 4) * (-2 + 2) / (2 * ξ ^ 3)) *
            (1 + TauCeti.Real.erf 1) +
          (1 / 2) * (Real.exp (-(2 + 2) ^ 2 / 4) * (2 + 2) / (2 * ξ ^ 3)) *
            (1 - TauCeti.Real.erf 1) =
          Real.exp (-4) * (1 - TauCeti.Real.erf 1) / ξ ^ 3 := by
      norm_num
      ring
    rw [hval]
    positivity
  obtain ⟨c, hc_mem, hgc⟩ :=
    intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 2) hg_cont.continuousOn ⟨hg0, hg2⟩
  have hc_pos : 0 < c := hc_mem.1
  have hR : threeCandidateDerivREval (w 0) (X 0) 1 1 (-c) 0 c = 0 := by
    have hsym : threeCandidateDerivREval (w 0) (X 0) 1 1 (-c) 0 c = -g c := by
      rw [hg_eq c]
      change
        1 * ∑ i : Fin 2,
          w 0 i * (Real.exp (-(X 0 i - c) ^ 2 / (2 * ξ ^ 2)) * (X 0 i - c) / (2 * ξ ^ 3)) *
            (1 + TauCeti.Real.erf (-((1 / 1) * ((0 + c) / 2 - X 0 i) -
              (1 / 1) * ((c - 0) / 2)) / (Real.sqrt 2 * ξ))) -
        1 * ∑ i : Fin 2,
          w 0 i * (Real.exp (-(X 0 i - c) ^ 2 / (2 * ξ ^ 2)) /
            (Real.sqrt (8 * Real.pi) * ξ ^ 2)) * (1 / 1 - 1 / 1) *
            Real.exp (-((1 / 1) * ((0 + c) / 2 - X 0 i) -
              (1 / 1) * ((c - 0) / 2)) ^ 2 / (2 * ξ ^ 2)) = _
      simp only [Fin.sum_univ_two, w, X, ↓reduceIte, Fin.isValue, one_ne_zero, one_mul,
        hξ_sq, hdenom]
      have harg0 : -((1 / 1 : ℝ) * ((0 + c) / 2 - -2) - (1 / 1) * ((c - 0) / 2)) / 2 = -1 := by
        ring
      have harg1 : -((1 / 1 : ℝ) * ((0 + c) / 2 - 2) - (1 / 1) * ((c - 0) / 2)) / 2 = 1 := by
        ring
      have hsq0 : -((-2 : ℝ) - c) ^ 2 / (2 * 2) = -(2 + c) ^ 2 / 4 := by ring
      have hsq1 : -((2 : ℝ) - c) ^ 2 / (2 * 2) = -(-2 + c) ^ 2 / 4 := by ring
      rw [harg0, harg1, hsq0, hsq1, TauCeti.Real.erf_neg]
      ring
    rw [hsym, hgc, neg_zero]
  have hM : threeCandidateDerivMEval (w 0) (X 0) 1 1 (-c) 0 c = 0 := by
    change
      1 * ∑ i : Fin 2,
        w 0 i * (Real.exp (-(X 0 i - 0) ^ 2 / (2 * ξ ^ 2)) * (X 0 i - 0) / (2 * ξ ^ 3)) *
          (TauCeti.Real.erf (-((1 / 1) * ((-c + 0) / 2 - X 0 i) -
            (1 / 1) * ((0 - -c) / 2)) / (Real.sqrt 2 * ξ)) -
           TauCeti.Real.erf (-((1 / 1) * ((0 + c) / 2 - X 0 i) +
            (1 / 1) * ((c - 0) / 2)) / (Real.sqrt 2 * ξ))) -
      1 * ∑ i : Fin 2,
        w 0 i * (Real.exp (-(X 0 i - 0) ^ 2 / (2 * ξ ^ 2)) /
          (Real.sqrt (8 * Real.pi) * ξ ^ 2)) * (1 / 1 - 1 / 1) *
          Real.exp (-((1 / 1) * ((-c + 0) / 2 - X 0 i) -
            (1 / 1) * ((0 - -c) / 2)) ^ 2 / (2 * ξ ^ 2)) +
      1 * ∑ i : Fin 2,
        w 0 i * (Real.exp (-(X 0 i - 0) ^ 2 / (2 * ξ ^ 2)) /
          (Real.sqrt (8 * Real.pi) * ξ ^ 2)) * (1 / 1 - 1 / 1) *
          Real.exp (-((1 / 1) * ((0 + c) / 2 - X 0 i) +
            (1 / 1) * ((c - 0) / 2)) ^ 2 / (2 * ξ ^ 2)) = 0
    simp only [Fin.sum_univ_two, w, X, ↓reduceIte, Fin.isValue, one_ne_zero, one_mul,
      hξ_sq, hdenom]
    have ha0 : -((1 / 1 : ℝ) * ((-c + 0) / 2 - -2) - (1 / 1) * ((0 - -c) / 2)) / 2 =
        -((2 - c) / 2) := by ring
    have hb0 : -((1 / 1 : ℝ) * ((0 + c) / 2 - -2) + (1 / 1) * ((c - 0) / 2)) / 2 =
        -((2 + c) / 2) := by ring
    have ha1 : -((1 / 1 : ℝ) * ((-c + 0) / 2 - 2) - (1 / 1) * ((0 - -c) / 2)) / 2 =
        (2 + c) / 2 := by ring
    have hb1 : -((1 / 1 : ℝ) * ((0 + c) / 2 - 2) + (1 / 1) * ((c - 0) / 2)) / 2 =
        (2 - c) / 2 := by ring
    have hsq0 : -((-2 : ℝ) - 0) ^ 2 / (2 * 2) = -1 := by ring
    have hsq1 : -((2 : ℝ) - 0) ^ 2 / (2 * 2) = -1 := by ring
    rw [ha0, hb0, ha1, hb1, hsq0, hsq1, TauCeti.Real.erf_neg, TauCeti.Real.erf_neg]
    ring
  refine ⟨w, X, fun _ ↦ -c, fun _ ↦ 0, fun _ ↦ c,
    fun _ _ ↦ by norm_num [w],
    fun _ ↦ by simp only [w, Fin.sum_univ_two]; norm_num,
    fun _ ↦ by norm_num [X],
    fun _ ↦ ⟨by linarith, hc_pos⟩, ?_⟩
  intro t _
  have hdL :
      deriv (fun ℓ' ↦ threeCandidateShareL (smoothOpinionDensity (w t) (X t) 1)
        1 ℓ' 0 c) (-c) = 0 := by
    rw [(hasDerivAt_threeCandidateShareL (w t) (X t) zero_lt_one zero_lt_one (-c) 0 c).deriv]
    exact hgc
  have hdM :
      deriv (fun m' ↦ threeCandidateShareM (smoothOpinionDensity (w t) (X t) 1)
        1 (-c) m' c) 0 = 0 := by
    rw [(hasDerivAt_threeCandidateShareM (w t) (X t)
      zero_lt_one zero_lt_one (by linarith) 0).deriv]
    exact hM
  have hdR :
      deriv (fun r' ↦ threeCandidateShareR (smoothOpinionDensity (w t) (X t) 1)
        1 (-c) 0 r') c = 0 := by
    rw [(hasDerivAt_threeCandidateShareR (w t) (X t) zero_lt_one zero_lt_one (-c) 0 c).deriv]
    exact hR
  rw [hdL, hdM, hdR, mul_zero]
  exact ⟨hasDerivAt_const t (-c), hasDerivAt_const t (0 : ℝ), hasDerivAt_const t c⟩

/-! ### Counterexample for printed Equation (28) -/

/-- Counterexample showing that printed Equation (28) (`threeCandidateDerivMEvalPaper`) is
strictly smaller than the true partial derivative `\partial S_M / \partial m` at the valid
three-candidate configuration `n = 1`, `w_0 = 1`, `X_0 = 1`, `\gamma = 2`, `\sigma = 1`,
`\ell = -1`, `m = 0`, `r = 1` (satisfying `\ell < m < r`, `\gamma > 0`, `\sigma > 0`).
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:556-570`). -/
theorem threeCandidateDerivMEvalPaper_lt_true_deriv :
    threeCandidateDerivMEvalPaper (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 2 1 (-1) 0 1 <
      deriv (fun m' ↦ threeCandidateShareM
        (smoothOpinionDensity (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 1) 2 (-1) m' 1) 0 := by
  have hderiv :
      deriv (fun m' ↦ threeCandidateShareM
        (smoothOpinionDensity (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 1) 2 (-1) m' 1) 0 =
        threeCandidateDerivMEval (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 2 1 (-1) 0 1 :=
    (hasDerivAt_threeCandidateShareM (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
      (by norm_num) (by norm_num) (by norm_num) 0).deriv
  rw [hderiv]
  have hξ : xiWidth 2 1 = Real.sqrt 5 := by
    rw [xiWidth_def]
    norm_num
  have hξsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hdenom : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have htrue :
      threeCandidateDerivMEval (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 2 1 (-1) 0 1 =
        (2 * (Real.exp (-(1 / 10)) / (2 * Real.sqrt 5 ^ 3))) *
          (TauCeti.Real.erf (13 / (4 * Real.sqrt 10)) -
            TauCeti.Real.erf (3 / (4 * Real.sqrt 10))) +
        (2 * (Real.exp (-(1 / 10)) / (Real.sqrt (8 * Real.pi) * 5)) * (3 / 2)) *
          (Real.exp (-(9 / 160)) - Real.exp (-(169 / 160))) := by
    change
      (let ξ := xiWidth 2 1
      2 * ∑ i : Fin 1,
        (1 : ℝ) * (Real.exp (-((1 : ℝ) - 0) ^ 2 / (2 * ξ ^ 2)) * ((1 : ℝ) - 0) / (2 * ξ ^ 3)) *
          (TauCeti.Real.erf (-((2 / 1) * ((-1 + 0) / 2 - 1) - (1 / 2) * ((0 - -1) / 2)) /
            (Real.sqrt 2 * ξ)) -
           TauCeti.Real.erf (-((2 / 1) * ((0 + 1) / 2 - 1) + (1 / 2) * ((1 - 0) / 2)) /
            (Real.sqrt 2 * ξ))) -
      2 * ∑ i : Fin 1,
        (1 : ℝ) * (Real.exp (-((1 : ℝ) - 0) ^ 2 / (2 * ξ ^ 2)) /
          (Real.sqrt (8 * Real.pi) * ξ ^ 2)) * (2 / 1 - 1 / 2) *
          Real.exp (-((2 / 1) * ((-1 + 0) / 2 - 1) - (1 / 2) * ((0 - -1) / 2)) ^ 2 /
            (2 * ξ ^ 2)) +
      2 * ∑ i : Fin 1,
        (1 : ℝ) * (Real.exp (-((1 : ℝ) - 0) ^ 2 / (2 * ξ ^ 2)) /
          (Real.sqrt (8 * Real.pi) * ξ ^ 2)) * (2 / 1 - 1 / 2) *
          Real.exp (-((2 / 1) * ((0 + 1) / 2 - 1) + (1 / 2) * ((1 - 0) / 2)) ^ 2 /
            (2 * ξ ^ 2))) = _
    simp only [Fin.sum_univ_one, hξ, hξsq, hdenom]
    norm_num
    ring_nf
  have hpaper :
      threeCandidateDerivMEvalPaper (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 2 1 (-1) 0 1 =
        (2 * (Real.exp (-(1 / 10)) / (2 * Real.sqrt 5 ^ 3))) *
          (TauCeti.Real.erf (11 / (4 * Real.sqrt 10)) -
            TauCeti.Real.erf (5 / (4 * Real.sqrt 10))) +
        (2 * (Real.exp (-(1 / 10)) / (Real.sqrt (8 * Real.pi) * 5)) * (3 / 2)) *
          (Real.exp (-(121 / 160)) - Real.exp (-(25 / 160))) := by
    change
      (let ξ := xiWidth 2 1
      2 * ∑ i : Fin 1,
        (1 : ℝ) * (Real.exp (-((1 : ℝ) - 0) ^ 2 / (2 * ξ ^ 2)) * ((1 : ℝ) - 0) / (2 * ξ ^ 3)) *
          TauCeti.Real.erf (-((2 / 1) * ((-1 + 0) / 2 - 1) + (1 / 2) * ((0 - -1) / 2)) /
            (Real.sqrt 2 * ξ)) -
      2 * ∑ i : Fin 1,
        (1 : ℝ) * (Real.exp (-((1 : ℝ) - 0) ^ 2 / (2 * ξ ^ 2)) * ((1 : ℝ) - 0) / (2 * ξ ^ 3)) *
          TauCeti.Real.erf (-((2 / 1) * ((0 + 1) / 2 - 1) - (1 / 2) * ((1 - 0) / 2)) /
            (Real.sqrt 2 * ξ)) +
      2 * ∑ i : Fin 1,
        (1 : ℝ) * (Real.exp (-((1 : ℝ) - 0) ^ 2 / (2 * ξ ^ 2)) /
          (Real.sqrt (8 * Real.pi) * ξ ^ 2)) * (2 / 1 - 1 / 2) *
          Real.exp (-((2 / 1) * ((-1 + 0) / 2 - 1) + (1 / 2) * ((0 - -1) / 2)) ^ 2 /
            (2 * ξ ^ 2)) -
      2 * ∑ i : Fin 1,
        (1 : ℝ) * (Real.exp (-((1 : ℝ) - 0) ^ 2 / (2 * ξ ^ 2)) /
          (Real.sqrt (8 * Real.pi) * ξ ^ 2)) * (2 / 1 - 1 / 2) *
          Real.exp (-((2 / 1) * ((0 + 1) / 2 - 1) - (1 / 2) * ((1 - 0) / 2)) ^ 2 /
            (2 * ξ ^ 2))) = _
    simp only [Fin.sum_univ_one, hξ, hξsq, hdenom]
    norm_num
    ring_nf
  rw [htrue, hpaper]
  have hc1 : 0 < 2 * (Real.exp (-(1 / 10)) / (2 * Real.sqrt 5 ^ 3)) := by positivity
  have hc2 : 0 < 2 * (Real.exp (-(1 / 10)) / (Real.sqrt (8 * Real.pi) * 5)) * (3 / 2) := by
    positivity
  have hsqrt10 : 0 < 4 * Real.sqrt 10 := by positivity
  have herf1 : TauCeti.Real.erf (11 / (4 * Real.sqrt 10)) <
      TauCeti.Real.erf (13 / (4 * Real.sqrt 10)) :=
    TauCeti.Real.strictMono_erf (div_lt_div_of_pos_right (by norm_num) hsqrt10)
  have herf2 : TauCeti.Real.erf (3 / (4 * Real.sqrt 10)) <
      TauCeti.Real.erf (5 / (4 * Real.sqrt 10)) :=
    TauCeti.Real.strictMono_erf (div_lt_div_of_pos_right (by norm_num) hsqrt10)
  have hexp1 : Real.exp (-(121 / 160)) < Real.exp (-(9 / 160)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have hexp2 : Real.exp (-(169 / 160)) < Real.exp (-(25 / 160)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have h1 := mul_lt_mul_of_pos_left (sub_lt_sub herf1 herf2) hc1
  have h2 := mul_lt_mul_of_pos_left (sub_lt_sub hexp1 hexp2) hc2
  linarith

/-- Non-equality corollary of `threeCandidateDerivMEvalPaper_lt_true_deriv`: printed
Equation (28) disagrees with the true partial derivative `\partial S_M / \partial m`.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:556-570`). -/
theorem threeCandidateDerivMEvalPaper_ne_true_deriv :
    threeCandidateDerivMEvalPaper (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 2 1 (-1) 0 1 ≠
      deriv (fun m' ↦ threeCandidateShareM
        (smoothOpinionDensity (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 1) 2 (-1) m' 1) 0 :=
  ne_of_lt threeCandidateDerivMEvalPaper_lt_true_deriv

end Papers.arxiv_2505_03591
