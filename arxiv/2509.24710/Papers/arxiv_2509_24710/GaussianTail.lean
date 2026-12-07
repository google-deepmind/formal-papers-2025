module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Giovanni S. Alberti,
   Matteo Santacesaria, "MAD: Manifold Attracted Diffusion", arXiv:2509.24710 (v3),
   https://arxiv.org/abs/2509.24710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24710.GaussianConvCalculus

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Gaussian Tail Decay Bounds for Off-Ball Cutoffs

Formalizes the Gaussian tail-vanishing estimates as `γ → 0⁺` for densities supported outside the
unit ball around a reference point `x₀`, used in the proof of Lemma 3.2 (`lem:extension`) of
`arXiv:2509.24710v3` via smooth bump localization:

- `Papers.«arxiv-2509.24710».tendsto_measureGaussianConv_tail_zero`: `(p₂ * g_γ)(x₀) → 0`.
- `Papers.«arxiv-2509.24710».tendsto_gradient_measureGaussianConv_tail_zero`:
  `∇(p₂ * g_γ)(x₀) → 0`.
- `Papers.«arxiv-2509.24710».tendsto_gamma_mul_deriv_measureGaussianConv_tail_zero`:
  `γ * ∂_γ (p₂ * g_γ)(x₀) → 0`.
- `Papers.«arxiv-2509.24710».tendsto_gamma_smul_deriv_gradient_measureGaussianConv_tail_zero`:
  `γ • ∂_γ ∇(p₂ * g_γ)(x₀) → 0`.

## Source correspondence

- `sec:proofs`, Proof of Lemma `lem:extension`: off-ball remainder tail bounds.
-/

namespace Papers.arxiv_2509_24710

open MeasureTheory Filter Topology InnerProductSpace
open scoped Gradient

public section

noncomputable section

private lemma pow_mul_exp_neg_le_factorial (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ k * Real.exp (-u) ≤ (Nat.factorial k : ℝ) := by
  have hsum : u ^ k / (Nat.factorial k : ℝ) ≤ Real.exp u :=
    le_trans (Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (Nat.factorial i : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg hu i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))) (Real.sum_le_exp_of_nonneg hu (k + 1))
  have huk := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hsum
  calc u ^ k * Real.exp (-u) ≤ (Real.exp u * (Nat.factorial k : ℝ)) * Real.exp (-u) := by gcongr
    _ = (Nat.factorial k : ℝ) * (Real.exp u * Real.exp (-u)) := by ring
    _ = (Nat.factorial k : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private def tailBound (d m k : ℕ) (γ : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * 4 ^ k * (Nat.factorial k : ℝ) * (γ⁻¹) ^ (m + d) *
    Real.exp (-(4 * γ)⁻¹)

private lemma inv_pow_mul_norm_pow_gaussianDensity_tail_le (d m k : ℕ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) {z : EuclideanSpace ℝ (Fin d)} (hz : 1 ≤ ‖z‖) :
    (γ⁻¹) ^ m * (‖z‖ ^ k * gaussianDensity d γ z) ≤ tailBound d m k γ := by
  have hnorm_sq : ‖z‖ ≤ ‖z‖ ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (norm_nonneg z) hz
  let u : ℝ := ‖z‖ ^ 2 / (4 * γ)
  have hu_nn : 0 ≤ u := by positivity
  have hpow_u : ‖z‖ ^ k ≤ 4 ^ k * u ^ k := by
    have hz2_eq : ‖z‖ ^ 2 = (4 * γ) * u := by dsimp [u]; field_simp [hγ0.ne']
    calc ‖z‖ ^ k ≤ (‖z‖ ^ 2) ^ k := pow_le_pow_left₀ (norm_nonneg z) hnorm_sq k
      _ = (4 * γ) ^ k * u ^ k := by rw [hz2_eq, mul_pow]
      _ ≤ 4 ^ k * u ^ k := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith) k) (pow_nonneg hu_nn k)
  have hexp_tail : Real.exp (-(‖z‖ ^ 2 / (4 * γ))) ≤ Real.exp (-(4 * γ)⁻¹) := by
    apply Real.exp_le_exp.mpr; rw [neg_le_neg_iff, div_eq_mul_inv]
    exact le_mul_of_one_le_left (inv_nonneg.mpr (by positivity)) (one_le_pow₀ hz)
  have hexp_split : Real.exp (-‖z‖ ^ 2 / (2 * γ)) =
      Real.exp (-u) * Real.exp (-(‖z‖ ^ 2 / (4 * γ))) := by
    rw [← Real.exp_add]; congr 1; dsimp [u]; field_simp [hγ0.ne']; ring
  have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hrpow_split : (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) ≤
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (γ⁻¹) ^ d := by
    rw [Real.mul_rpow hpi.le hγ0.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hpi.le _)
    calc γ ^ (-(d : ℝ) / 2) = (γ⁻¹) ^ ((d : ℝ) / 2) := by
          rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hγ0.le,
            Real.inv_rpow hγ0.le]
      _ ≤ (γ⁻¹) ^ d := by
          simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le
            ((one_le_inv₀ hγ0).mpr hγ1) (half_le_self (Nat.cast_nonneg d))
  rw [gaussianDensity_def, tailBound]
  calc (γ⁻¹) ^ m * (‖z‖ ^ k * ((2 * Real.pi * γ) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖z‖ ^ 2 / (2 * γ))))
      = (γ⁻¹) ^ m * ((2 * Real.pi * γ) ^ (-(d : ℝ) / 2) *
          (‖z‖ ^ k * Real.exp (-‖z‖ ^ 2 / (2 * γ)))) := by ring
    _ ≤ (γ⁻¹) ^ m * (((2 * Real.pi) ^ (-(d : ℝ) / 2) * (γ⁻¹) ^ d) *
          ((4 ^ k * u ^ k) * (Real.exp (-u) * Real.exp (-(4 * γ)⁻¹)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hrpow_split ?_ (by positivity) (by positivity))
          (by positivity)
        rw [hexp_split]
        exact mul_le_mul hpow_u (mul_le_mul_of_nonneg_left hexp_tail (Real.exp_pos _).le)
          (by positivity) (by positivity)
    _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * 4 ^ k * (u ^ k * Real.exp (-u)) *
          ((γ⁻¹) ^ m * (γ⁻¹) ^ d) * Real.exp (-(4 * γ)⁻¹) := by ring
    _ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * 4 ^ k * (Nat.factorial k : ℝ) *
          (γ⁻¹) ^ (m + d) * Real.exp (-(4 * γ)⁻¹) := by
        rw [← pow_add]; gcongr; exact pow_mul_exp_neg_le_factorial k hu_nn

private lemma tendsto_tailBound_nhdsGT (d m k : ℕ) :
    Filter.Tendsto (tailBound d m k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let C : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * 4 ^ k * (Nat.factorial k : ℝ)
  have h4γ : Filter.Tendsto (fun γ : ℝ ↦ (4 * γ)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have h0' : Filter.Tendsto (fun γ : ℝ ↦ 4 * γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ((continuous_const_mul (4 : ℝ)).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hpos : ∀ᶠ γ : ℝ in nhdsWithin 0 (Set.Ioi 0), 4 * γ ∈ Set.Ioi (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ); exact mul_pos (by norm_num) hγ
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h0', hpos⟩)
  have hexp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + d)).comp h4γ
  have hlim : Filter.Tendsto
      (fun γ : ℝ ↦ (C * 4 ^ (m + d)) * (((4 * γ)⁻¹) ^ (m + d) * Real.exp (-(4 * γ)⁻¹)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := C * 4 ^ (m + d))).mul hexp
  refine hlim.congr fun γ ↦ ?_
  have h4 : (4 : ℝ) ^ (m + d) * (4⁻¹) ^ (m + d) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have hpow : ((4 * γ)⁻¹) ^ (m + d) = γ⁻¹ ^ (m + d) * (4⁻¹) ^ (m + d) := by
    rw [mul_inv_rev, mul_pow]
  dsimp only [tailBound, C]
  calc C * 4 ^ (m + d) * (((4 * γ)⁻¹) ^ (m + d) * Real.exp (-(4 * γ)⁻¹))
      = C * 4 ^ (m + d) * ((γ⁻¹ ^ (m + d) * (4⁻¹) ^ (m + d)) * Real.exp (-(4 * γ)⁻¹)) := by
          rw [hpow]
    _ = C * γ⁻¹ ^ (m + d) * (4 ^ (m + d) * (4⁻¹) ^ (m + d)) * Real.exp (-(4 * γ)⁻¹) := by ring
    _ = C * γ⁻¹ ^ (m + d) * Real.exp (-(4 * γ)⁻¹) := by rw [h4, mul_one]

private lemma tendsto_integral_densityMeasure_tail_zero {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₂_nn : ∀ y, 0 ≤ p₂ y)
    (hp₂_int : Integrable p₂ volume) (x₀ : EuclideanSpace ℝ (Fin d))
    (hp₂_vanish : ∀ y, ‖x₀ - y‖ < 1 → p₂ y = 0)
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → E) {B : ℝ → ℝ}
    (hbound : ∀ γ, 0 < γ → γ ≤ 1 → ∀ y, 1 ≤ ‖x₀ - y‖ → ‖φ γ y‖ ≤ B γ)
    (hB : Filter.Tendsto B (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Filter.Tendsto (fun γ ↦ ∫ y, φ γ y ∂(densityMeasure p₂))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using (tendsto_const_nhds (x := ∫ y, p₂ y)).mul hB)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
    γ (hγ0 : 0 < γ) (hγ1 : γ < 1)
  rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    hp₂_int.1.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew : (∫ y, (ENNReal.ofReal (p₂ y)).toReal • φ γ y) = ∫ y, p₂ y • φ γ y :=
    integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [ENNReal.toReal_ofReal (hp₂_nn y)])
  rw [hrew, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hp₂_int.mul_const (B γ)) (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hp₂_nn y)]
  rcases lt_or_ge ‖x₀ - y‖ 1 with hy | hy
  · simp [hp₂_vanish y hy]
  · exact mul_le_mul_of_nonneg_left (hbound γ hγ0 hγ1.le y hy) (hp₂_nn y)

/-- For a nonnegative integrable function `p₂` vanishing on the unit ball around `x₀`, the
Gaussian convolution `(p₂ * g_γ)(x₀)` tends to `0` as `γ → 0⁺`. -/
theorem tendsto_measureGaussianConv_tail_zero {d : ℕ}
    {p₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₂_nn : ∀ y, 0 ≤ p₂ y)
    (hp₂_int : Integrable p₂ volume) (x₀ : EuclideanSpace ℝ (Fin d))
    (hp₂_vanish : ∀ y, ‖x₀ - y‖ < 1 → p₂ y = 0) :
    Filter.Tendsto (fun γ ↦ measureGaussianConv (densityMeasure p₂) γ x₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simp_rw [measureGaussianConv_def]
  refine tendsto_integral_densityMeasure_tail_zero hp₂_nn hp₂_int x₀ hp₂_vanish
    (fun γ y ↦ gaussianDensity d γ (x₀ - y)) (B := tailBound d 0 0) ?_
    (tendsto_tailBound_nhdsGT d 0 0)
  intro γ hγ0 hγ1 y hy; rw [Real.norm_of_nonneg (gaussianDensity_nonneg hγ0 _)]
  simpa using inv_pow_mul_norm_pow_gaussianDensity_tail_le d 0 0 hγ0 hγ1 hy

/-- For a nonnegative integrable function `p₂` with finite `densityMeasure p₂` vanishing on the
unit ball around `x₀`, the spatial gradient `∇(p₂ * g_γ)(x₀)` tends to `0` as `γ → 0⁺`. -/
theorem tendsto_gradient_measureGaussianConv_tail_zero {d : ℕ}
    {p₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₂_nn : ∀ y, 0 ≤ p₂ y)
    (hp₂_int : Integrable p₂ volume) (hp₂_fin : IsFiniteMeasure (densityMeasure p₂))
    (x₀ : EuclideanSpace ℝ (Fin d)) (hp₂_vanish : ∀ y, ‖x₀ - y‖ < 1 → p₂ y = 0) :
    Filter.Tendsto (fun γ ↦ gradient (measureGaussianConv (densityMeasure p₂) γ) x₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlim := tendsto_integral_densityMeasure_tail_zero hp₂_nn hp₂_int x₀ hp₂_vanish
    (fun γ y ↦ -(γ⁻¹ * gaussianDensity d γ (x₀ - y)) • (x₀ - y)) (B := tailBound d 1 1) ?_
    (tendsto_tailBound_nhdsGT d 1 1)
  · refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    exact (gradient_measureGaussianConv (densityMeasure p₂) hγ x₀).symm
  · intro γ hγ0 hγ1 y hy
    have ht11 := inv_pow_mul_norm_pow_gaussianDensity_tail_le d 1 1 hγ0 hγ1 hy
    simp only [pow_one] at ht11
    rw [norm_smul, norm_neg, Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.mpr hγ0.le) (gaussianDensity_nonneg hγ0 _)), mul_assoc,
      mul_comm (gaussianDensity d γ (x₀ - y)) ‖x₀ - y‖]
    exact ht11

/-- For a nonnegative integrable function `p₂` with finite `densityMeasure p₂` vanishing on the
unit ball around `x₀`, `γ * ∂_γ (p₂ * g_γ)(x₀)` tends to `0` as `γ → 0⁺`. -/
theorem tendsto_gamma_mul_deriv_measureGaussianConv_tail_zero {d : ℕ}
    {p₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₂_nn : ∀ y, 0 ≤ p₂ y)
    (hp₂_int : Integrable p₂ volume) (hp₂_fin : IsFiniteMeasure (densityMeasure p₂))
    (x₀ : EuclideanSpace ℝ (Fin d)) (hp₂_vanish : ∀ y, ‖x₀ - y‖ < 1 → p₂ y = 0) :
    Filter.Tendsto (fun γ ↦ γ * deriv (fun t ↦ measureGaussianConv (densityMeasure p₂) t x₀) γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let B : ℝ → ℝ := fun γ ↦ tailBound d 1 2 γ + (d : ℝ) * tailBound d 0 0 γ
  have hB : Filter.Tendsto B (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [B] using (tendsto_tailBound_nhdsGT d 1 2).add
      ((tendsto_const_nhds (x := (d : ℝ))).mul (tendsto_tailBound_nhdsGT d 0 0))
  have hint_lim := tendsto_integral_densityMeasure_tail_zero hp₂_nn hp₂_int x₀ hp₂_vanish
    (fun γ y ↦ weightedGaussianDensity d γ (x₀ - y) - (d : ℝ) * gaussianDensity d γ (x₀ - y))
    (B := B) ?_ hB
  · have hhalf : Filter.Tendsto (fun γ ↦ (1 / 2 : ℝ) * ∫ y, (weightedGaussianDensity d γ (x₀ - y) -
        (d : ℝ) * gaussianDensity d γ (x₀ - y)) ∂(densityMeasure p₂))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hint_lim
    refine hhalf.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    rw [(hasDerivAt_measureGaussianConv_gamma (densityMeasure p₂) hγ x₀).deriv, integral_const_mul]
    field_simp [hγ.ne']
  · intro γ hγ0 hγ1 y hy
    have hg_nn := gaussianDensity_nonneg hγ0 (x₀ - y)
    have hw_nn : 0 ≤ weightedGaussianDensity d γ (x₀ - y) :=
      mul_nonneg (div_nonneg (sq_nonneg _) hγ0.le) hg_nn
    have ht12 := inv_pow_mul_norm_pow_gaussianDensity_tail_le d 1 2 hγ0 hγ1 hy
    have ht00 := inv_pow_mul_norm_pow_gaussianDensity_tail_le d 0 0 hγ0 hγ1 hy
    simp only [pow_zero, pow_one, one_mul] at ht12 ht00
    rw [Real.norm_eq_abs]
    calc |weightedGaussianDensity d γ (x₀ - y) - (d : ℝ) * gaussianDensity d γ (x₀ - y)|
        ≤ weightedGaussianDensity d γ (x₀ - y) + (d : ℝ) * gaussianDensity d γ (x₀ - y) :=
          (abs_sub _ _).trans (by
            rw [abs_of_nonneg hw_nn, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d) hg_nn)])
      _ = γ⁻¹ * (‖x₀ - y‖ ^ 2 * gaussianDensity d γ (x₀ - y)) +
            (d : ℝ) * gaussianDensity d γ (x₀ - y) := by rw [weightedGaussianDensity_def]; ring
      _ ≤ tailBound d 1 2 γ + (d : ℝ) * tailBound d 0 0 γ :=
          add_le_add ht12 (mul_le_mul_of_nonneg_left ht00 (Nat.cast_nonneg d))

/-- For a nonnegative integrable function `p₂` with finite `densityMeasure p₂` vanishing on the
unit ball around `x₀`, `γ • ∂_γ ∇(p₂ * g_γ)(x₀)` tends to `0` as `γ → 0⁺`. -/
theorem tendsto_gamma_smul_deriv_gradient_measureGaussianConv_tail_zero {d : ℕ}
    {p₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₂_nn : ∀ y, 0 ≤ p₂ y)
    (hp₂_int : Integrable p₂ volume) (hp₂_fin : IsFiniteMeasure (densityMeasure p₂))
    (x₀ : EuclideanSpace ℝ (Fin d)) (hp₂_vanish : ∀ y, ‖x₀ - y‖ < 1 → p₂ y = 0) :
    Filter.Tendsto
      (fun γ ↦ γ • deriv (fun t ↦ gradient (measureGaussianConv (densityMeasure p₂) t) x₀) γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let B : ℝ → ℝ := fun γ ↦ (1 + (d : ℝ) / 2) * tailBound d 1 1 γ + (1 / 2 : ℝ) * tailBound d 2 3 γ
  have hB : Filter.Tendsto B (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [B] using
      ((tendsto_const_nhds (x := (1 + (d : ℝ) / 2))).mul (tendsto_tailBound_nhdsGT d 1 1)).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_tailBound_nhdsGT d 2 3))
  have hint_lim := tendsto_integral_densityMeasure_tail_zero hp₂_nn hp₂_int x₀ hp₂_vanish
    (fun γ y ↦ (γ⁻¹ * gaussianDensity d γ (x₀ - y) -
      (2 * γ)⁻¹ * (weightedGaussianDensity d γ (x₀ - y) -
        (d : ℝ) * gaussianDensity d γ (x₀ - y))) • (x₀ - y))
    (B := B) ?_ hB
  · refine hint_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    rw [(hasDerivAt_gradient_measureGaussianConv_gamma (densityMeasure p₂) hγ x₀).deriv,
      ← integral_smul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [smul_smul]; congr 1; field_simp [hγ.ne']
  · intro γ hγ0 hγ1 y hy
    have hg_nn := gaussianDensity_nonneg hγ0 (x₀ - y)
    have hw_nn : 0 ≤ weightedGaussianDensity d γ (x₀ - y) :=
      mul_nonneg (div_nonneg (sq_nonneg _) hγ0.le) hg_nn
    have ht11 := inv_pow_mul_norm_pow_gaussianDensity_tail_le d 1 1 hγ0 hγ1 hy
    have ht23 := inv_pow_mul_norm_pow_gaussianDensity_tail_le d 2 3 hγ0 hγ1 hy
    simp only [pow_one] at ht11
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |γ⁻¹ * gaussianDensity d γ (x₀ - y) - (2 * γ)⁻¹ *
        (weightedGaussianDensity d γ (x₀ - y) - (d : ℝ) * gaussianDensity d γ (x₀ - y))| ≤
        γ⁻¹ * gaussianDensity d γ (x₀ - y) + (2 * γ)⁻¹ *
          (weightedGaussianDensity d γ (x₀ - y) + (d : ℝ) * gaussianDensity d γ (x₀ - y)) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hγ0.le) hg_nn)]
      · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          rw [abs_of_nonneg hw_nn, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d) hg_nn)]))
          (inv_nonneg.mpr (by positivity))
    calc _ ≤ (γ⁻¹ * gaussianDensity d γ (x₀ - y) + (2 * γ)⁻¹ *
            (weightedGaussianDensity d γ (x₀ - y) + (d : ℝ) * gaussianDensity d γ (x₀ - y))) *
            ‖x₀ - y‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = (1 + (d : ℝ) / 2) * (γ⁻¹ * (‖x₀ - y‖ * gaussianDensity d γ (x₀ - y))) +
            (1 / 2 : ℝ) * ((γ⁻¹) ^ 2 * (‖x₀ - y‖ ^ 3 * gaussianDensity d γ (x₀ - y))) := by
          rw [weightedGaussianDensity_def]; ring
      _ ≤ (1 + (d : ℝ) / 2) * tailBound d 1 1 γ + (1 / 2 : ℝ) * tailBound d 2 3 γ :=
          add_le_add (mul_le_mul_of_nonneg_left ht11 (by positivity))
            (mul_le_mul_of_nonneg_left ht23 (by positivity))

end

end

end Papers.arxiv_2509_24710
