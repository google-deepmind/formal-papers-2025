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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2510_01015.Defs
public import Papers.arxiv_2510_01015.TorusGrid
public import Papers.arxiv_2510_01015.DyadicPartition
public import Papers.arxiv_2510_01015.NoiseModel
public import Papers.arxiv_2510_01015.SingleImageLowerBounds

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Single-Image Signed Wasserstein Bounds under Zero-Sum Gaussian Noise

Formalizes Section 3.3's single-image two-independent-noise two-sided expected $W_1^\pm$ and
$W_p^\pm$ ($p > 1$, $p \in \mathbb{N}$, $n = 2^\eta$) perturbation bounds (Theorems 3.4 and 3.5)
and Remark 3.6's single-noise upper bounds under zero-sum Gaussian pixel noise on
`Papers.arxiv_2510_01015.TorusGrid n`, together with non-vacuity and sharpness witnesses, from
Lager, Mordant, and Moscovich (`arXiv:2510.01015v3`, `ICML_camera_ready_for_arxiv.tex`).

## Main declarations

- **Single-image $W_1$ and $W_1^\pm$ expectation bounds (Theorem 3.4 & Remark 3.6, all $n \ge 2$)**:
  `Papers.arxiv_2510_01015.integral_wassersteinDist_one_zeroSumGaussian_le`,
  `Papers.arxiv_2510_01015.thm_w1_between_measure_and_noisy_counterpart_le`,
  `Papers.arxiv_2510_01015.thm_w1_between_measure_and_noisy_counterpart`, and
  `Papers.arxiv_2510_01015.rmk_single_noise_w1_upper`.
- **Single-image $W_p^\pm$ ($p > 1$, $p \in \mathbb{N}$, $n = 2^\eta$) expectation bounds
  (Theorem 3.5 & Remark 3.6)**:
  `Papers.arxiv_2510_01015.thm_wavBound1Pic_rpow`,
  `Papers.arxiv_2510_01015.thm_wavBound1Pic_le`,
  `Papers.arxiv_2510_01015.thm_wavBound1Pic`,
  `Papers.arxiv_2510_01015.rmk_single_noise_wavBound1Pic_rpow`, and
  `Papers.arxiv_2510_01015.rmk_single_noise_wavBound1Pic`.
- **Non-vacuity and sharpness witnesses**:
  `Papers.arxiv_2510_01015.singleImageBounds_pow_two_witness`,
  `Papers.arxiv_2510_01015.singleImageBounds_non_pow_two_witness`, and
  `Papers.arxiv_2510_01015.not_ae_sum_eq_zero_torusGrid_one`.

## Source correspondence

- `ICML_camera_ready_for_arxiv.tex` (`arXiv:2510.01015v3`):
  - Section 3.3 and Appendix A (`ICML_camera_ready_for_arxiv.tex:848-1138`):
    - Eq. (74) (`ICML_camera_ready_for_arxiv.tex:945-948`):
      `integral_wassersteinDist_one_zeroSumGaussian_le`.
    - Theorem 3.4:
      `thm_w1_between_measure_and_noisy_counterpart_eq`,
      `thm_w1_between_measure_and_noisy_counterpart_ge`,
      `thm_w1_between_measure_and_noisy_counterpart_le`, and
      `thm_w1_between_measure_and_noisy_counterpart`.
    - Theorem 3.5:
      `thm_wavBound1Pic_rpow`, `thm_wavBound1Pic_ge`, `thm_wavBound1Pic_le`, and
      `thm_wavBound1Pic`.
    - Remark 3.6 (single-noise upper bounds):
      `rmk_single_noise_w1_upper`, `rmk_single_noise_wavBound1Pic_rpow`, and
      `rmk_single_noise_wavBound1Pic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_01015

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Expected $W_1$ and $W_1^\pm$ bounds (Theorem 3.4 & Remark 3.6) -/

section SingleImageW1

private lemma two_inv_mul_sqrt_two_mul_sqrt_two_div_pi :
    (2⁻¹ : ℝ) * √2 * √(2 / Real.pi) = 1 / √Real.pi := by
  rw [Real.sqrt_div zero_le_two]
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  calc (2⁻¹ : ℝ) * √2 * (√2 / √Real.pi)
      = 2⁻¹ * (√2 * √2) / √Real.pi := by ring
    _ = 1 / √Real.pi := by rw [hsq]; ring

private lemma w1_level_one_term_le {n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) :
    (2⁻¹ : ℝ) * (torusDyadicRadius n 0 *
      (√(2 / Real.pi) * σ * (min ((2 ^ 1 : ℕ) : ℝ) (n : ℝ) * (n : ℝ)))) ≤
      1 / √Real.pi * σ * (n : ℝ) := by
  rw [torusDyadicRadius_zero]
  have hmin : min ((2 ^ 1 : ℕ) : ℝ) (n : ℝ) ≤ 2 := by
    simpa only [pow_one, Nat.cast_ofNat] using min_le_left (2 : ℝ) (n : ℝ)
  calc (2⁻¹ : ℝ) * (√2 / 2 * (√(2 / Real.pi) * σ * (min ((2 ^ 1 : ℕ) : ℝ) (n : ℝ) * n)))
      ≤ 2⁻¹ * (√2 / 2 * (√(2 / Real.pi) * σ * (2 * n))) := by gcongr
    _ = (2⁻¹ * √2 * √(2 / Real.pi)) * σ * n := by ring
    _ = 1 / √Real.pi * σ * n := by rw [two_inv_mul_sqrt_two_mul_sqrt_two_div_pi]

private lemma w1_level_mid_term_le {n k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 ≤ σ) :
    (2⁻¹ : ℝ) * (torusDyadicRadius n (k - 1) *
      (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) (n : ℝ) * (n : ℝ)))) ≤
      2 / √Real.pi * σ * (n : ℝ) := by
  have hr := torusDyadicRadius_le_two_pow n (k - 1)
  have hr0 := torusDyadicRadius_nonneg n (k - 1)
  have hmin : min ((2 ^ k : ℕ) : ℝ) (n : ℝ) ≤ (2 ^ k : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using min_le_left ((2 ^ k : ℝ)) (n : ℝ)
  have hpow_ne : (2 ^ (k - 1) : ℝ) ≠ 0 := by positivity
  have hpow_eq : (2 ^ k : ℝ) = 2 * (2 ^ (k - 1) : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  calc (2⁻¹ : ℝ) * (torusDyadicRadius n (k - 1) *
        (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) (n : ℝ) * n)))
      ≤ 2⁻¹ * ((√2 / (2 ^ (k - 1) : ℝ)) * (√(2 / Real.pi) * σ * ((2 ^ k : ℝ) * n))) := by
          gcongr
    _ = 2 * (2⁻¹ * √2 * √(2 / Real.pi)) * σ * n := by rw [hpow_eq]; field_simp [hpow_ne]
    _ = 2 / √Real.pi * σ * n := by rw [two_inv_mul_sqrt_two_mul_sqrt_two_div_pi]; ring

private lemma sum_w1_mid_terms_le {n m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∑ k ∈ Finset.Icc 1 m, (2⁻¹ : ℝ) * (torusDyadicRadius n (k - 1) *
      (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) (n : ℝ) * (n : ℝ)))) ≤
      (2 * (m : ℝ) - 1) / √Real.pi * σ * (n : ℝ) := by
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hmid : ∑ k ∈ Finset.Icc 2 m, (2⁻¹ : ℝ) * (torusDyadicRadius n (k - 1) *
      (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) (n : ℝ) * (n : ℝ)))) ≤
      ((m : ℝ) - 1) * (2 / √Real.pi * σ * (n : ℝ)) := by
    calc ∑ k ∈ Finset.Icc 2 m, _
        ≤ ∑ _k ∈ Finset.Icc 2 m, (2 / √Real.pi * σ * (n : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦
            w1_level_mid_term_le (by have := (Finset.mem_Icc.1 hk).1; omega) hσ
      _ = ((Finset.Icc 2 m).card : ℝ) * (2 / √Real.pi * σ * (n : ℝ)) := by simp [nsmul_eq_mul]
      _ = ((m : ℝ) - 1) * (2 / √Real.pi * σ * (n : ℝ)) := by
          rw [Nat.card_Icc, show m + 1 - 2 = m - 1 by omega, Nat.cast_sub hm, Nat.cast_one]
  calc _ ≤ 1 / √Real.pi * σ * (n : ℝ) + ((m : ℝ) - 1) * (2 / √Real.pi * σ * (n : ℝ)) :=
        add_le_add (w1_level_one_term_le hσ) hmid
    _ = (2 * (m : ℝ) - 1) / √Real.pi * σ * (n : ℝ) := by ring

/-- Expected $W_1(\varepsilon_+, \varepsilon_-)$ bound for the zero-sum Gaussian noise on
`Papers.arxiv_2510_01015.TorusGrid n` valid for every grid side length `2 ≤ n`. -/
theorem integral_wassersteinDist_one_zeroSumGaussian_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n)
    {ε : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hε : ProbabilityTheory.HasLaw ε (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    ∫ ω, (TauCeti.wassersteinEDist 1 (gridMeasure (ε ω)) (gridMeasure (-ε ω))).toReal ∂P ≤
      2 / √Real.pi * σ * (n : ℝ) * Real.logb 2 (n : ℝ) +
        1 / (2 * √Real.pi) * σ * (n : ℝ) := by
  have hms := integral_wassersteinDist_rpow_noise_le_multiscale hn one_pos hσ hε
  simp only [ENNReal.ofReal_one, Real.rpow_one] at hms
  rw [Finset.mul_sum] at hms
  refine hms.trans ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hpi_pos : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  by_cases hpow : ∃ η : ℕ, n = 2 ^ η
  · rcases hpow with ⟨η, rfl⟩
    have hη : 1 ≤ η := by
      by_contra hlt
      have h0 : η = 0 := by omega
      subst h0
      omega
    have hlogb : Real.logb 2 ((2 ^ η : ℕ) : ℝ) = (η : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one]
    rw [Nat.clog_pow 2 η (by norm_num)]
    refine (sum_w1_mid_terms_le hη hσ).trans ?_
    rw [hlogb]
    have hcoeff : (2 * (η : ℝ) - 1) / √Real.pi ≤
        2 * (η : ℝ) / √Real.pi + 1 / (2 * √Real.pi) := by
      rw [show 2 * (η : ℝ) / √Real.pi + 1 / (2 * √Real.pi) =
        (2 * (η : ℝ) + 1 / 2) / √Real.pi by field_simp [hpi_pos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hpi_pos.le
    calc (2 * (η : ℝ) - 1) / √Real.pi * σ * ((2 ^ η : ℕ) : ℝ)
        = (2 * (η : ℝ) - 1) / √Real.pi * (σ * ((2 ^ η : ℕ) : ℝ)) := by ring
      _ ≤ (2 * (η : ℝ) / √Real.pi + 1 / (2 * √Real.pi)) * (σ * ((2 ^ η : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hσ hn_pos.le)
      _ = 2 / √Real.pi * σ * ((2 ^ η : ℕ) : ℝ) * (η : ℝ) +
            1 / (2 * √Real.pi) * σ * ((2 ^ η : ℕ) : ℝ) := by ring
  · set m := Nat.log 2 n
    have hm1 : 1 ≤ m := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; simpa using hn
    have hpow_lt : 2 ^ m < n :=
      lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega)) fun heq ↦ hpow ⟨m, heq.symm⟩
    have hclog : Nat.clog 2 n = m + 1 := le_antisymm
      ((Nat.clog_le_iff_le_pow (by norm_num)).2 (Nat.lt_pow_succ_log_self (by norm_num) n).le)
      ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 hpow_lt)
    rw [hclog, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]
    have hlast : (2⁻¹ : ℝ) * (torusDyadicRadius n m *
        (√(2 / Real.pi) * σ * (min ((2 ^ (m + 1) : ℕ) : ℝ) (n : ℝ) * (n : ℝ)))) ≤
        1 / √Real.pi * σ * (n : ℝ) := by
      have hrm : torusDyadicRadius n m ≤ √2 / (n : ℝ) := by
        simpa only [hclog, Nat.add_sub_cancel] using torusDyadicRadius_clog_sub_one_le hn
      have hr0 := torusDyadicRadius_nonneg n m
      have hmin : min ((2 ^ (m + 1) : ℕ) : ℝ) (n : ℝ) ≤ (n : ℝ) := min_le_right _ _
      calc (2⁻¹ : ℝ) * (torusDyadicRadius n m *
            (√(2 / Real.pi) * σ * (min ((2 ^ (m + 1) : ℕ) : ℝ) (n : ℝ) * n)))
          ≤ 2⁻¹ * ((√2 / (n : ℝ)) * (√(2 / Real.pi) * σ * ((n : ℝ) * n))) := by gcongr
        _ = (2⁻¹ * √2 * √(2 / Real.pi)) * σ * n := by field_simp [hn_pos.ne']
        _ = 1 / √Real.pi * σ * n := by rw [two_inv_mul_sqrt_two_mul_sqrt_two_div_pi]
    have hsum_le : ∑ k ∈ Finset.Icc 1 m, (2⁻¹ : ℝ) * (torusDyadicRadius n (k - 1) *
          (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) (n : ℝ) * (n : ℝ)))) +
        (2⁻¹ : ℝ) * (torusDyadicRadius n m *
          (√(2 / Real.pi) * σ * (min ((2 ^ (m + 1) : ℕ) : ℝ) (n : ℝ) * (n : ℝ)))) ≤
        (2 * (m : ℝ)) / √Real.pi * σ * (n : ℝ) := by
      calc _ ≤ (2 * (m : ℝ) - 1) / √Real.pi * σ * (n : ℝ) + 1 / √Real.pi * σ * (n : ℝ) :=
            add_le_add (sum_w1_mid_terms_le hm1 hσ) hlast
        _ = (2 * (m : ℝ)) / √Real.pi * σ * (n : ℝ) := by ring
    refine hsum_le.trans ?_
    have hm_le_log : (m : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      calc (m : ℝ) = Real.logb 2 ((2 : ℝ) ^ m) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 (n : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hpow_lt.le)
    have hnonneg_extra : 0 ≤ 1 / (2 * √Real.pi) * σ * (n : ℝ) := by positivity
    have hlog_step : (2 * (m : ℝ)) / √Real.pi * σ * (n : ℝ) ≤
        2 / √Real.pi * σ * (n : ℝ) * Real.logb 2 (n : ℝ) := by
      rw [show (2 * (m : ℝ)) / √Real.pi * σ * (n : ℝ) =
        (2 / √Real.pi * σ * (n : ℝ)) * (m : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left hm_le_log (by positivity)
    linarith

/-- Theorem 3.4 upper bound on expected $W_1^\pm(\mu + \varepsilon_1, \mu + \varepsilon_2)$ for
independent zero-sum Gaussian pixel noises (`2 ≤ n`, `0 ≤ σ`, arbitrary `μ`). -/
theorem thm_w1_between_measure_and_noisy_counterpart_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n)
    {ε₁ ε₂ : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (μ : TorusGrid n → ℝ)
    (hindep : ProbabilityTheory.IndepFun ε₁ ε₂ P)
    (hε₁ : ProbabilityTheory.HasLaw ε₁ (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P)
    (hε₂ : ProbabilityTheory.HasLaw ε₂ (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    ∫ ω, signedWassersteinDist 1
        (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
        (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ∂P ≤
      (2 * √2 * Real.logb 2 (n : ℝ) + 1 / √2) / √Real.pi * (n : ℝ) * σ := by
  have hdiff_law : HasLaw (ε₁ - ε₂) (zeroSumGaussian (TorusGrid n) (√2 * σ)) P :=
    hindep.hasLaw_sub_zeroSumGaussian hε₁ hε₂
  rw [thm_w1_between_measure_and_noisy_counterpart_eq hn μ hε₁ hε₂]
  refine (integral_wassersteinDist_one_zeroSumGaussian_le hn (by positivity) hdiff_law).trans_eq ?_
  have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  field_simp [hpi_ne, h2_ne]
  ring_nf
  rw [Real.sq_sqrt zero_le_two]
  ring

/-- Theorem 3.4 two-sided bound on expected $W_1^\pm(\mu + \varepsilon_1, \mu + \varepsilon_2)$
under independent zero-sum Gaussian pixel noises (`2 ≤ n`, `0 ≤ σ`, generalizing from
power-of-two grids and probability images to arbitrary signed grid images
`μ : TorusGrid n → ℝ`). -/
theorem thm_w1_between_measure_and_noisy_counterpart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n)
    {ε₁ ε₂ : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (μ : TorusGrid n → ℝ)
    (hindep : ProbabilityTheory.IndepFun ε₁ ε₂ P)
    (hε₁ : ProbabilityTheory.HasLaw ε₁ (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P)
    (hε₂ : ProbabilityTheory.HasLaw ε₂ (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    (n : ℝ) * σ / √Real.pi ≤
      ∫ ω, signedWassersteinDist 1
        (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
        (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ∂P ∧
    ∫ ω, signedWassersteinDist 1
        (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
        (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ∂P ≤
      (2 * √2 * Real.logb 2 (n : ℝ) + 1 / √2) / √Real.pi * (n : ℝ) * σ :=
  ⟨thm_w1_between_measure_and_noisy_counterpart_ge hn hσ μ hindep hε₁ hε₂,
    thm_w1_between_measure_and_noisy_counterpart_le hn hσ μ hindep hε₁ hε₂⟩

/-- Remark 3.6 single-noise $W_1^\pm$ upper bound: when only one copy of `μ` is corrupted by
zero-sum Gaussian noise (`2 ≤ n`, `0 ≤ σ`), the `√2` factor in Theorem 3.4's upper bound drops. -/
theorem rmk_single_noise_w1_upper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n)
    {ε : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ} (hσ : 0 ≤ σ) (μ : TorusGrid n → ℝ)
    (hε : ProbabilityTheory.HasLaw ε (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    ∫ ω, signedWassersteinDist 1 (discreteSignedMeasure μ)
        (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) ∂P ≤
      (2 * Real.logb 2 (n : ℝ) + 1 / 2) / √Real.pi * (n : ℝ) * σ := by
  have heq : ∫ ω, signedWassersteinDist 1 (discreteSignedMeasure μ)
        (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) ∂P =
      ∫ ω, (TauCeti.wassersteinEDist 1
        (gridMeasure (ε ω)) (gridMeasure (-ε ω))).toReal ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [prop_noise_model_properties_sum_zero hn hε] with ω hω
    have hmass : discreteSignedMeasure μ Set.univ =
        discreteSignedMeasure (fun x ↦ μ x + ε ω x) Set.univ := by
      rw [discreteSignedMeasure_univ, discreteSignedMeasure_univ, Finset.sum_add_distrib, hω,
        add_zero]
    have hsub : discreteSignedMeasure μ - discreteSignedMeasure (fun x ↦ μ x + ε ω x) =
        discreteSignedMeasure (-ε ω) := by
      rw [← discreteSignedMeasure_sub]; congr 1; funext x; simp
    have hneg_ofLp : -(-ε ω).ofLp = (ε ω).ofLp := by ext x; simp
    have hneg_ofLp' : (-ε ω).ofLp = -(ε ω).ofLp := rfl
    rw [signedWassersteinDist_def,
      signedWassersteinEDist_one_eq_jordanDecomposition_of_boundedSpace hmass, hsub,
      ← gridMeasure_eq_posPart, ← gridMeasure_neg_eq_negPart, hneg_ofLp, hneg_ofLp',
      TauCeti.wassersteinEDist_comm measurable_edist]
  rw [heq]
  refine (integral_wassersteinDist_one_zeroSumGaussian_le hn hσ hε).trans_eq ?_
  have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp [hpi_ne]

end SingleImageW1

/-! ### 2. Expected $W_p^\pm$ ($p > 1$, $p \in \mathbb{N}$, $n = 2^\eta$) bounds -/

section SingleImageWp

private lemma sum_half_pow_Icc_two_le (η : ℕ) :
    ∑ k ∈ Finset.Icc 2 η, ((1 / 2 : ℝ) ^ k) ≤ 1 / 2 := by
  have hind : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 2 m, ((1 / 2 : ℝ) ^ k) = 1 / 2 - (1 / 2 : ℝ) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih, pow_succ]; ring
  rcases Nat.eq_zero_or_pos η with rfl | hη
  · simp
  · rw [hind η hη]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ η by positivity]

private lemma torusDyadicRadius_le_one (n k : ℕ) : torusDyadicRadius n k ≤ 1 := by
  have hsqrt : √2 / 2 ≤ 1 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa [torusDyadicRadius_zero] using hsqrt
  · have h2pow : (2 : ℝ) ≤ (2 ^ k : ℝ) := by
      exact_mod_cast (show 2 ^ 1 ≤ 2 ^ k from Nat.pow_le_pow_right (by norm_num) hk)
    calc torusDyadicRadius n k ≤ √2 / (2 ^ k : ℝ) := torusDyadicRadius_le_two_pow n k
      _ ≤ √2 / 2 := by gcongr
      _ ≤ 1 := hsqrt

private lemma wp_noise_term_le_two {n k : ℕ} {p : ℕ} (hp : 1 < p) {σ : ℝ} (hσ : 0 ≤ σ) :
    (2⁻¹ : ℝ) * (torusDyadicRadius n (k - 1) ^ (p : ℝ) *
      (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) (n : ℝ) * (n : ℝ)))) ≤
      (2⁻¹ : ℝ) * (torusDyadicRadius n (k - 1) ^ (2 : ℝ) *
        (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) (n : ℝ) * (n : ℝ)))) := by
  have hpow : torusDyadicRadius n (k - 1) ^ (p : ℝ) ≤ torusDyadicRadius n (k - 1) ^ (2 : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_two]
    exact pow_le_pow_of_le_one (torusDyadicRadius_nonneg n (k - 1))
      (torusDyadicRadius_le_one n (k - 1)) (by omega)
  have hmin_nonneg : 0 ≤ min ((2 ^ k : ℕ) : ℝ) (n : ℝ) :=
    le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  gcongr

private lemma w2_level_one_term_le {n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) :
    (2⁻¹ : ℝ) * (torusDyadicRadius n 0 ^ (2 : ℝ) *
      (√(2 / Real.pi) * σ * (min ((2 ^ 1 : ℕ) : ℝ) (n : ℝ) * (n : ℝ)))) ≤
      √2 / 2 / √Real.pi * (n : ℝ) * σ := by
  rw [torusDyadicRadius_zero, Real.rpow_two]
  have hsq : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hmin : min ((2 ^ 1 : ℕ) : ℝ) (n : ℝ) ≤ 2 := by
    simpa only [pow_one, Nat.cast_ofNat] using min_le_left (2 : ℝ) (n : ℝ)
  calc (2⁻¹ : ℝ) * ((√2 / 2) ^ 2 *
        (√(2 / Real.pi) * σ * (min ((2 ^ 1 : ℕ) : ℝ) (n : ℝ) * n)))
      ≤ 2⁻¹ * ((1 / 2) * (√(2 / Real.pi) * σ * (2 * n))) := by rw [hsq]; gcongr
    _ = √2 / 2 / √Real.pi * n * σ := by rw [Real.sqrt_div zero_le_two]; ring

private lemma w2_level_tail_term_le {n k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : 0 ≤ σ) :
    (2⁻¹ : ℝ) * (torusDyadicRadius n (k - 1) ^ (2 : ℝ) *
      (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) (n : ℝ) * (n : ℝ)))) ≤
      4 * √2 / √Real.pi * (n : ℝ) * σ * ((1 / 2 : ℝ) ^ k) := by
  rw [Real.rpow_two]
  have hr := torusDyadicRadius_le_two_pow n (k - 1)
  have hr_nn := torusDyadicRadius_nonneg n (k - 1)
  have hr_sq : torusDyadicRadius n (k - 1) ^ 2 ≤ (√2 / (2 ^ (k - 1) : ℝ)) ^ 2 := by nlinarith
  have hmin : min ((2 ^ k : ℕ) : ℝ) (n : ℝ) ≤ (2 ^ k : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using min_le_left ((2 ^ k : ℝ)) (n : ℝ)
  have hpow_ne : (2 ^ (k - 1) : ℝ) ≠ 0 := by positivity
  have hpow_eq : (2 ^ k : ℝ) = 2 * (2 ^ (k - 1) : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
  have hhalf_pow : ((1 / 2 : ℝ) ^ k) = (2 * (2 ^ (k - 1) : ℝ))⁻¹ := by
    rw [one_div, inv_pow, ← hpow_eq]
  calc (2⁻¹ : ℝ) * (torusDyadicRadius n (k - 1) ^ 2 *
        (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) (n : ℝ) * n)))
      ≤ 2⁻¹ * ((√2 / (2 ^ (k - 1) : ℝ)) ^ 2 * (√(2 / Real.pi) * σ * ((2 ^ k : ℝ) * n))) := by
          gcongr
    _ = 4 * √2 / √Real.pi * n * σ * ((1 / 2 : ℝ) ^ k) := by
          rw [div_pow, Real.sq_sqrt zero_le_two, Real.sqrt_div zero_le_two, hpow_eq, hhalf_pow]
          field_simp [hpow_ne]; ring

private lemma integral_wassersteinDist_rpow_noise_le_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) (hn_pow : ∃ η : ℕ, n = 2 ^ η)
    {p : ℕ} (hp : 1 < p) {ε : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hε : HasLaw ε (zeroSumGaussian (TorusGrid n) σ) P) :
    ∫ ω, (TauCeti.wassersteinEDist (ENNReal.ofReal (p : ℝ))
      (gridMeasure (ε ω)) (gridMeasure (-ε ω))).toReal ^ (p : ℝ) ∂P ≤
      4 / √Real.pi * (n : ℝ) * σ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
  have hms := integral_wassersteinDist_rpow_noise_le_multiscale hn hp_pos hσ hε
  rw [Finset.mul_sum] at hms
  refine hms.trans ?_
  rcases hn_pow with ⟨η, rfl⟩
  have hη : 1 ≤ η := by
    by_contra hlt
    have h0 : η = 0 := by omega
    subst h0
    omega
  rw [Nat.clog_pow 2 η (by norm_num)]
  have h_le_p2 : ∑ k ∈ Finset.Icc 1 η, (2⁻¹ : ℝ) * (torusDyadicRadius (2 ^ η) (k - 1) ^ (p : ℝ) *
      (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) ((2 ^ η : ℕ) : ℝ) * ((2 ^ η : ℕ) : ℝ)))) ≤
      ∑ k ∈ Finset.Icc 1 η, (2⁻¹ : ℝ) * (torusDyadicRadius (2 ^ η) (k - 1) ^ (2 : ℝ) *
        (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) ((2 ^ η : ℕ) : ℝ) * ((2 ^ η : ℕ) : ℝ)))) :=
    Finset.sum_le_sum fun k _ ↦ wp_noise_term_le_two hp hσ
  refine h_le_p2.trans ?_
  have hsplit : Finset.Icc 1 η = insert 1 (Finset.Icc 2 η) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have htail : ∑ k ∈ Finset.Icc 2 η, (2⁻¹ : ℝ) * (torusDyadicRadius (2 ^ η) (k - 1) ^ (2 : ℝ) *
      (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) ((2 ^ η : ℕ) : ℝ) * ((2 ^ η : ℕ) : ℝ)))) ≤
      2 * √2 / √Real.pi * ((2 ^ η : ℕ) : ℝ) * σ := by
    calc ∑ k ∈ Finset.Icc 2 η, _
        ≤ ∑ k ∈ Finset.Icc 2 η,
            4 * √2 / √Real.pi * ((2 ^ η : ℕ) : ℝ) * σ * ((1 / 2 : ℝ) ^ k) :=
          Finset.sum_le_sum fun k hk ↦ w2_level_tail_term_le (Finset.mem_Icc.1 hk).1 hσ
      _ = 4 * √2 / √Real.pi * ((2 ^ η : ℕ) : ℝ) * σ * ∑ k ∈ Finset.Icc 2 η, ((1 / 2 : ℝ) ^ k) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * √2 / √Real.pi * ((2 ^ η : ℕ) : ℝ) * σ * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_half_pow_Icc_two_le η) (by positivity)
      _ = 2 * √2 / √Real.pi * ((2 ^ η : ℕ) : ℝ) * σ := by ring
  have hcomb : (5 * √2 / 2) ≤ 4 := by
    linarith [show 5 * √2 ≤ 8 by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]]
  have hdiv : (5 * √2 / 2) / √Real.pi ≤ 4 / √Real.pi :=
    div_le_div_of_nonneg_right hcomb (Real.sqrt_pos.2 Real.pi_pos).le
  calc (2⁻¹ : ℝ) * (torusDyadicRadius (2 ^ η) (1 - 1) ^ (2 : ℝ) *
        (√(2 / Real.pi) * σ * (min ((2 ^ 1 : ℕ) : ℝ) ((2 ^ η : ℕ) : ℝ) * ((2 ^ η : ℕ) : ℝ)))) +
        ∑ k ∈ Finset.Icc 2 η, (2⁻¹ : ℝ) * (torusDyadicRadius (2 ^ η) (k - 1) ^ (2 : ℝ) *
          (√(2 / Real.pi) * σ * (min ((2 ^ k : ℕ) : ℝ) ((2 ^ η : ℕ) : ℝ) * ((2 ^ η : ℕ) : ℝ))))
      ≤ √2 / 2 / √Real.pi * ((2 ^ η : ℕ) : ℝ) * σ +
          2 * √2 / √Real.pi * ((2 ^ η : ℕ) : ℝ) * σ :=
        add_le_add (w2_level_one_term_le (n := 2 ^ η) hσ) htail
    _ = (5 * √2 / 2) / √Real.pi * (((2 ^ η : ℕ) : ℝ) * σ) := by ring
    _ ≤ 4 / √Real.pi * (((2 ^ η : ℕ) : ℝ) * σ) :=
        mul_le_mul_of_nonneg_right hdiv (mul_nonneg (Nat.cast_nonneg _) hσ)
    _ = 4 / √Real.pi * ((2 ^ η : ℕ) : ℝ) * σ := by ring

private lemma integral_le_rpow_inv_of_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} (hp : 1 ≤ p) {f : Ω → ℝ} {B : ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P)
    (hfp_int : Integrable (fun ω ↦ f ω ^ (p : ℝ)) P)
    (hbound : ∫ ω, f ω ^ (p : ℝ) ∂P ≤ B) :
    ∫ ω, f ω ∂P ≤ B ^ (1 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
  have hq0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have hq1 : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hp) hp_pos.le
  let g : Ω → ℝ := fun ω ↦ f ω ^ (p : ℝ)
  have hcomp : ((fun x : ℝ ↦ x ^ (1 / (p : ℝ))) ∘ g) = f := by
    funext ω; dsimp only [Function.comp_apply, g]
    rw [← Real.rpow_mul (hf_nn ω), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hjensen : ∫ ω, (g ω) ^ (1 / (p : ℝ)) ∂P ≤ (∫ ω, g ω ∂P) ^ (1 / (p : ℝ)) :=
    (Real.concaveOn_rpow hq0 hq1).le_map_integral (Real.continuous_rpow_const hq0).continuousOn
      isClosed_Ici (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hf_nn ω) _) hfp_int (hcomp ▸ hf_int)
  have hjensen_f : ∫ ω, f ω ∂P ≤ (∫ ω, g ω ∂P) ^ (1 / (p : ℝ)) := by
    have hcongr : ∫ ω, f ω ∂P = ∫ ω, (g ω) ^ (1 / (p : ℝ)) ∂P := by congr 1; exact hcomp.symm
    exact hcongr ▸ hjensen
  exact hjensen_f.trans (Real.rpow_le_rpow
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (hf_nn ω) _) hbound hq0)

/-- Theorem 3.5 first display: $p$-th moment bound on
$W_p^\pm(\mu + \varepsilon_1, \mu + \varepsilon_2)$ under independent zero-sum Gaussian pixel
noises (`p > 1`, `p : ℕ`, power-of-two grid `n = 2 ^ η` with `2 ≤ n`, `0 ≤ σ`, arbitrary `μ`). -/
theorem thm_wavBound1Pic_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) (hn_pow : ∃ η : ℕ, n = 2 ^ η)
    {p : ℕ} (hp : 1 < p) {ε₁ ε₂ : Ω → EuclideanSpace ℝ (TorusGrid n)}
    {σ : ℝ} (hσ : 0 ≤ σ) (μ : TorusGrid n → ℝ)
    (hindep : ProbabilityTheory.IndepFun ε₁ ε₂ P)
    (hε₁ : ProbabilityTheory.HasLaw ε₁ (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P)
    (hε₂ : ProbabilityTheory.HasLaw ε₂ (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    ∫ ω, signedWassersteinDist (ENNReal.ofReal (p : ℝ))
        (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
        (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ^ (p : ℝ) ∂P ≤
      4 * √2 / √Real.pi * (n : ℝ) * σ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
  have hdiff_law : HasLaw (ε₁ - ε₂) (zeroSumGaussian (TorusGrid n) (√2 * σ)) P :=
    hindep.hasLaw_sub_zeroSumGaussian hε₁ hε₂
  have hae : ∀ᵐ ω ∂P,
      signedWassersteinDist (ENNReal.ofReal (p : ℝ))
          (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
          (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ^ (p : ℝ) ≤
        (TauCeti.wassersteinEDist (ENNReal.ofReal (p : ℝ))
          (gridMeasure ((ε₁ - ε₂) ω).ofLp)
          (gridMeasure (-((ε₁ - ε₂) ω).ofLp))).toReal ^ (p : ℝ) := by
    filter_upwards [prop_noise_model_properties_sum_zero hn hε₁,
      prop_noise_model_properties_sum_zero hn hε₂] with ω hω₁ hω₂
    exact Real.rpow_le_rpow (signedWassersteinDist_nonneg _ _ _)
      (signedWassersteinDist_same_image_two_noises_le_sub (ENNReal.ofReal (p : ℝ)) μ
        (hω₁.trans hω₂.symm)) hp_pos.le
  have hle_noise : ∫ ω, signedWassersteinDist (ENNReal.ofReal (p : ℝ))
        (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
        (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ^ (p : ℝ) ∂P ≤
      ∫ ω, (TauCeti.wassersteinEDist (ENNReal.ofReal (p : ℝ))
        (gridMeasure ((ε₁ - ε₂) ω).ofLp)
        (gridMeasure (-((ε₁ - ε₂) ω).ofLp))).toReal ^ (p : ℝ) ∂P :=
    integral_mono_ae
      (integrable_signedWassersteinDist_same_image_two_noises_rpow hn hp_pos μ hε₁ hε₂)
      (integrable_wassersteinDist_noise_rpow hn hp_pos hdiff_law) hae
  exact hle_noise.trans <|
    (integral_wassersteinDist_rpow_noise_le_four hn hn_pow hp (by positivity) hdiff_law).trans_eq
      (by ring)

/-- Theorem 3.5 upper half via Jensen's inequality (`p > 1`, `p : ℕ`, `n = 2 ^ η` with `2 ≤ n`,
`0 ≤ σ`, independent zero-sum Gaussian noises `ε₁, ε₂`). -/
theorem thm_wavBound1Pic_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) (hn_pow : ∃ η : ℕ, n = 2 ^ η)
    {p : ℕ} (hp : 1 < p) {ε₁ ε₂ : Ω → EuclideanSpace ℝ (TorusGrid n)}
    {σ : ℝ} (hσ : 0 ≤ σ) (μ : TorusGrid n → ℝ)
    (hindep : ProbabilityTheory.IndepFun ε₁ ε₂ P)
    (hε₁ : ProbabilityTheory.HasLaw ε₁ (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P)
    (hε₂ : ProbabilityTheory.HasLaw ε₂ (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    ∫ ω, signedWassersteinDist (ENNReal.ofReal (p : ℝ))
        (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
        (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ∂P ≤
      (4 * √2 / √Real.pi * (n : ℝ) * σ) ^ (1 / (p : ℝ)) := by
  have _ : IsProbabilityMeasure P := hε₁.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
  have hp1_le : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  exact integral_le_rpow_inv_of_rpow_le (by omega)
    (fun _ ↦ signedWassersteinDist_nonneg _ _ _)
    (integrable_signedWassersteinDist_same_image_two_noises hn hp1_le μ hε₁ hε₂)
    (integrable_signedWassersteinDist_same_image_two_noises_rpow hn hp_pos μ hε₁ hε₂)
    (thm_wavBound1Pic_rpow hn hn_pow hp hσ μ hindep hε₁ hε₂)

/-- Theorem 3.5 second display: two-sided expectation bound on
$W_p^\pm(\mu + \varepsilon_1, \mu + \varepsilon_2)$ under independent zero-sum Gaussian pixel
noises (`p > 1`, `p : ℕ`, power-of-two grid `n = 2 ^ η` with `2 ≤ n`, `0 ≤ σ`, arbitrary `μ`). -/
theorem thm_wavBound1Pic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) (hn_pow : ∃ η : ℕ, n = 2 ^ η)
    {p : ℕ} (hp : 1 < p) {ε₁ ε₂ : Ω → EuclideanSpace ℝ (TorusGrid n)}
    {σ : ℝ} (hσ : 0 ≤ σ) (μ : TorusGrid n → ℝ)
    (hindep : ProbabilityTheory.IndepFun ε₁ ε₂ P)
    (hε₁ : ProbabilityTheory.HasLaw ε₁ (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P)
    (hε₂ : ProbabilityTheory.HasLaw ε₂ (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    2 ^ (1 / (p : ℝ) - 1) / √Real.pi * Real.Gamma (1 / (2 * (p : ℝ)) + 1 / 2) *
        (n : ℝ) ^ (2 / (p : ℝ) - 1) * σ ^ (1 / (p : ℝ)) ≤
      ∫ ω, signedWassersteinDist (ENNReal.ofReal (p : ℝ))
        (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
        (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ∂P ∧
    ∫ ω, signedWassersteinDist (ENNReal.ofReal (p : ℝ))
        (discreteSignedMeasure (fun x ↦ μ x + ε₁ ω x))
        (discreteSignedMeasure (fun x ↦ μ x + ε₂ ω x)) ∂P ≤
      (4 * √2 / √Real.pi * (n : ℝ) * σ) ^ (1 / (p : ℝ)) :=
  ⟨thm_wavBound1Pic_ge hn (by omega) hσ μ hindep hε₁ hε₂,
    thm_wavBound1Pic_le hn hn_pow hp hσ μ hindep hε₁ hε₂⟩

/-- Remark 3.6 single-noise $W_p^\pm$ $p$-th moment upper bound: when only one copy of `μ` is
corrupted by zero-sum Gaussian noise (`p > 1`, `p : ℕ`, `n = 2 ^ η` with `2 ≤ n`, `0 ≤ σ`), the
`√2` factor in Theorem 3.5 drops. -/
theorem rmk_single_noise_wavBound1Pic_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) (hn_pow : ∃ η : ℕ, n = 2 ^ η)
    {p : ℕ} (hp : 1 < p) {ε : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (μ : TorusGrid n → ℝ)
    (hε : ProbabilityTheory.HasLaw ε (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    ∫ ω, signedWassersteinDist (ENNReal.ofReal (p : ℝ))
        (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ) ^ (p : ℝ) ∂P ≤
      4 / √Real.pi * (n : ℝ) * σ := by
  have _ : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
  have h0 : HasLaw (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (TorusGrid n)))
      (zeroSumGaussian (TorusGrid n) 0) P := by
    rw [zeroSumGaussian_zero]; exact ⟨measurable_const.aemeasurable, by simp⟩
  have hint_lhs : Integrable (fun ω ↦ signedWassersteinDist (ENNReal.ofReal (p : ℝ))
      (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ) ^ (p : ℝ)) P := by
    simpa only [PiLp.zero_apply, add_zero] using
      integrable_signedWassersteinDist_same_image_two_noises_rpow hn hp_pos μ hε h0
  have hae : ∀ᵐ ω ∂P,
      signedWassersteinDist (ENNReal.ofReal (p : ℝ))
          (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ) ^ (p : ℝ) ≤
        (TauCeti.wassersteinEDist (ENNReal.ofReal (p : ℝ))
          (gridMeasure (ε ω)) (gridMeasure (-ε ω))).toReal ^ (p : ℝ) := by
    filter_upwards [prop_noise_model_properties_sum_zero hn hε] with ω hω
    have hle := signedWassersteinDist_same_image_two_noises_le_sub (ENNReal.ofReal (p : ℝ)) μ
      (v₁ := ε ω) (v₂ := 0) (by simpa using hω)
    simp only [PiLp.zero_apply, add_zero, sub_zero] at hle
    exact Real.rpow_le_rpow (signedWassersteinDist_nonneg _ _ _) hle hp_pos.le
  exact (integral_mono_ae hint_lhs (integrable_wassersteinDist_noise_rpow hn hp_pos hε) hae).trans
    (integral_wassersteinDist_rpow_noise_le_four hn hn_pow hp hσ hε)

/-- Remark 3.6 single-noise $W_p^\pm$ expectation upper bound via Jensen's inequality (`p > 1`,
`p : ℕ`, `n = 2 ^ η` with `2 ≤ n`, `0 ≤ σ`). -/
theorem rmk_single_noise_wavBound1Pic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) (hn_pow : ∃ η : ℕ, n = 2 ^ η) {p : ℕ} (hp : 1 < p)
    {ε : Ω → EuclideanSpace ℝ (TorusGrid n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (μ : TorusGrid n → ℝ)
    (hε : ProbabilityTheory.HasLaw ε (ProbabilityTheory.zeroSumGaussian (TorusGrid n) σ) P) :
    ∫ ω, signedWassersteinDist (ENNReal.ofReal (p : ℝ))
        (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ) ∂P ≤
      (4 / √Real.pi * (n : ℝ) * σ) ^ (1 / (p : ℝ)) := by
  have _ : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
  have hp1_le : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have h0 : HasLaw (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (TorusGrid n)))
      (zeroSumGaussian (TorusGrid n) 0) P := by
    rw [zeroSumGaussian_zero]; exact ⟨measurable_const.aemeasurable, by simp⟩
  have hint_rpow : Integrable (fun ω ↦ signedWassersteinDist (ENNReal.ofReal (p : ℝ))
      (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ) ^ (p : ℝ)) P := by
    simpa only [PiLp.zero_apply, add_zero] using
      integrable_signedWassersteinDist_same_image_two_noises_rpow hn hp_pos μ hε h0
  have hint_f : Integrable (fun ω ↦ signedWassersteinDist (ENNReal.ofReal (p : ℝ))
      (discreteSignedMeasure (fun x ↦ μ x + ε ω x)) (discreteSignedMeasure μ)) P := by
    simpa only [PiLp.zero_apply, add_zero] using
      integrable_signedWassersteinDist_same_image_two_noises hn hp1_le μ hε h0
  exact integral_le_rpow_inv_of_rpow_le (by omega)
    (fun _ ↦ signedWassersteinDist_nonneg _ _ _) hint_f hint_rpow
    (rmk_single_noise_wavBound1Pic_rpow hn hn_pow hp hσ μ hε)

end SingleImageWp

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `Papers.arxiv_2510_01015.TorusGrid 2` at `σ = 1` with
uniform probability measure `μ = 1 / 4` and independent zero-sum Gaussian noises: noise
properties, two-sided Theorems 3.4 and 3.5 ($p = 2$), and Remark 3.6 are all inhabited. -/
theorem singleImageBounds_pow_two_witness :
    let Q := ProbabilityTheory.zeroSumGaussian (TorusGrid 2) 1
    let P := Q.prod Q
    let μ : TorusGrid 2 → ℝ := fun _ ↦ 1 / 4
    (∀ x : TorusGrid 2, 0 ≤ μ x) ∧
    (∑ x : TorusGrid 2, μ x = 1) ∧
    (∀ x : TorusGrid 2, ProbabilityTheory.HasLaw
      (fun ω : EuclideanSpace ℝ (TorusGrid 2) × EuclideanSpace ℝ (TorusGrid 2) ↦ ω.1 x)
      (ProbabilityTheory.gaussianReal 0 1) P) ∧
    (∀ᵐ ω ∂P, ∑ x : TorusGrid 2, ω.1 x = 0) ∧
    ((2 : ℝ) * 1 / √Real.pi ≤
      ∫ ω, signedWassersteinDist 1
        (discreteSignedMeasure (fun x ↦ μ x + ω.1 x))
        (discreteSignedMeasure (fun x ↦ μ x + ω.2 x)) ∂P ∧
      ∫ ω, signedWassersteinDist 1
        (discreteSignedMeasure (fun x ↦ μ x + ω.1 x))
        (discreteSignedMeasure (fun x ↦ μ x + ω.2 x)) ∂P ≤
      (2 * √2 * Real.logb 2 2 + 1 / √2) / √Real.pi * 2 * 1) ∧
    (2 ^ (1 / (2 : ℝ) - 1) / √Real.pi * Real.Gamma (1 / (2 * (2 : ℝ)) + 1 / 2) *
        (2 : ℝ) ^ (2 / (2 : ℝ) - 1) * (1 : ℝ) ^ (1 / (2 : ℝ)) ≤
      ∫ ω, signedWassersteinDist (ENNReal.ofReal 2)
        (discreteSignedMeasure (fun x ↦ μ x + ω.1 x))
        (discreteSignedMeasure (fun x ↦ μ x + ω.2 x)) ∂P ∧
      ∫ ω, signedWassersteinDist (ENNReal.ofReal 2)
        (discreteSignedMeasure (fun x ↦ μ x + ω.1 x))
        (discreteSignedMeasure (fun x ↦ μ x + ω.2 x)) ∂P ≤
      (4 * √2 / √Real.pi * 2 * 1) ^ (1 / (2 : ℝ))) ∧
    ∫ ω, signedWassersteinDist 1 (discreteSignedMeasure μ)
        (discreteSignedMeasure (fun x ↦ μ x + ω.1 x)) ∂P ≤
      (2 * Real.logb 2 2 + 1 / 2) / √Real.pi * 2 * 1 ∧
    ∫ ω, signedWassersteinDist (ENNReal.ofReal 2)
        (discreteSignedMeasure (fun x ↦ μ x + ω.1 x)) (discreteSignedMeasure μ) ∂P ≤
      (4 / √Real.pi * 2 * 1) ^ (1 / (2 : ℝ)) := by
  intro Q P μ
  have hn : 2 ≤ 2 := le_rfl
  have hpow : ∃ η : ℕ, 2 = 2 ^ η := ⟨1, by norm_num⟩
  have hind : IndepFun (Prod.fst : EuclideanSpace ℝ (TorusGrid 2) ×
      EuclideanSpace ℝ (TorusGrid 2) → EuclideanSpace ℝ (TorusGrid 2)) Prod.snd P :=
    indepFun_prod measurable_id measurable_id
  have hlaw1 : HasLaw (Prod.fst : EuclideanSpace ℝ (TorusGrid 2) ×
      EuclideanSpace ℝ (TorusGrid 2) → EuclideanSpace ℝ (TorusGrid 2)) Q P :=
    (measurePreserving_fst (μ := Q) (ν := Q)).hasLaw
  have hlaw2 : HasLaw (Prod.snd : EuclideanSpace ℝ (TorusGrid 2) ×
      EuclideanSpace ℝ (TorusGrid 2) → EuclideanSpace ℝ (TorusGrid 2)) Q P :=
    (measurePreserving_snd (μ := Q) (ν := Q)).hasLaw
  have hμ_nn : ∀ x : TorusGrid 2, 0 ≤ μ x := fun _ ↦ by norm_num
  have hμ_sum : ∑ x : TorusGrid 2, μ x = 1 := by
    simp only [μ, Finset.sum_const, Finset.card_univ, fintype_card_torusGrid, nsmul_eq_mul]
    norm_num
  have hprop := prop_noise_model_properties hn hlaw1
  have hw1 := thm_w1_between_measure_and_noisy_counterpart hn zero_le_one μ hind hlaw1 hlaw2
  have hw2 := thm_wavBound1Pic hn hpow (p := 2) (by norm_num) zero_le_one μ hind hlaw1 hlaw2
  have hrmk1 := rmk_single_noise_w1_upper hn zero_le_one μ hlaw1
  have hrmk2 := rmk_single_noise_wavBound1Pic hn hpow (p := 2) (by norm_num) zero_le_one μ hlaw1
  refine ⟨hμ_nn, hμ_sum, ?_, hprop.2, ?_, ?_, ?_, ?_⟩
  · intro x; simpa using hprop.1 x
  · simpa using hw1
  · simpa using hw2
  · simpa using hrmk1
  · simpa using hrmk2

/-- Positive non-vacuity witness for non-power-of-two grids: on
`Papers.arxiv_2510_01015.TorusGrid 3` at `σ = 1` with uniform `μ = 1 / 9` and independent
zero-sum Gaussian noises, the two-sided Theorem 3.4 bound and Theorem 3.5 lower bound hold. -/
theorem singleImageBounds_non_pow_two_witness :
    let Q := ProbabilityTheory.zeroSumGaussian (TorusGrid 3) 1
    let P := Q.prod Q
    let μ : TorusGrid 3 → ℝ := fun _ ↦ 1 / 9
    (∀ x : TorusGrid 3, 0 ≤ μ x) ∧
    (∑ x : TorusGrid 3, μ x = 1) ∧
    ((3 : ℝ) * 1 / √Real.pi ≤
      ∫ ω, signedWassersteinDist 1
        (discreteSignedMeasure (fun x ↦ μ x + ω.1 x))
        (discreteSignedMeasure (fun x ↦ μ x + ω.2 x)) ∂P ∧
      ∫ ω, signedWassersteinDist 1
        (discreteSignedMeasure (fun x ↦ μ x + ω.1 x))
        (discreteSignedMeasure (fun x ↦ μ x + ω.2 x)) ∂P ≤
      (2 * √2 * Real.logb 2 3 + 1 / √2) / √Real.pi * 3 * 1) ∧
    2 ^ (1 / (2 : ℝ) - 1) / √Real.pi * Real.Gamma (1 / (2 * (2 : ℝ)) + 1 / 2) *
        (3 : ℝ) ^ (2 / (2 : ℝ) - 1) * (1 : ℝ) ^ (1 / (2 : ℝ)) ≤
      ∫ ω, signedWassersteinDist (ENNReal.ofReal 2)
        (discreteSignedMeasure (fun x ↦ μ x + ω.1 x))
        (discreteSignedMeasure (fun x ↦ μ x + ω.2 x)) ∂P := by
  intro Q P μ
  have hn : 2 ≤ 3 := by norm_num
  have hind : IndepFun (Prod.fst : EuclideanSpace ℝ (TorusGrid 3) ×
      EuclideanSpace ℝ (TorusGrid 3) → EuclideanSpace ℝ (TorusGrid 3)) Prod.snd P :=
    indepFun_prod measurable_id measurable_id
  have hlaw1 : HasLaw (Prod.fst : EuclideanSpace ℝ (TorusGrid 3) ×
      EuclideanSpace ℝ (TorusGrid 3) → EuclideanSpace ℝ (TorusGrid 3)) Q P :=
    (measurePreserving_fst (μ := Q) (ν := Q)).hasLaw
  have hlaw2 : HasLaw (Prod.snd : EuclideanSpace ℝ (TorusGrid 3) ×
      EuclideanSpace ℝ (TorusGrid 3) → EuclideanSpace ℝ (TorusGrid 3)) Q P :=
    (measurePreserving_snd (μ := Q) (ν := Q)).hasLaw
  have hμ_nn : ∀ x : TorusGrid 3, 0 ≤ μ x := fun _ ↦ by norm_num
  have hμ_sum : ∑ x : TorusGrid 3, μ x = 1 := by
    simp only [μ, Finset.sum_const, Finset.card_univ, fintype_card_torusGrid, nsmul_eq_mul]
    norm_num
  have hw1 := thm_w1_between_measure_and_noisy_counterpart hn zero_le_one μ hind hlaw1 hlaw2
  have hw2_ge := thm_wavBound1Pic_ge hn (p := 2) (by norm_num) zero_le_one μ hind hlaw1 hlaw2
  exact ⟨hμ_nn, hμ_sum, by simpa using hw1, by simpa using hw2_ge⟩

/-- Sharpness witness for the standing hypothesis `2 ≤ n`: on the `1 × 1` grid
`Papers.arxiv_2510_01015.TorusGrid 1` at `σ = 1`, the coordinate sum does not vanish almost
surely. -/
theorem not_ae_sum_eq_zero_torusGrid_one :
    ¬ (∀ᵐ x ∂ProbabilityTheory.zeroSumGaussian (TorusGrid 1) 1,
      ∑ i : TorusGrid 1, x i = 0) := by
  let x₀ : TorusGrid 1 := torusGridEquiv 1 (⟨0, by decide⟩, ⟨0, by decide⟩)
  have hsub : Subsingleton (TorusGrid 1) :=
    Fintype.card_le_one_iff_subsingleton.1 (by rw [fintype_card_torusGrid]; norm_num)
  have hsum (x : EuclideanSpace ℝ (TorusGrid 1)) : ∑ i : TorusGrid 1, x i = x x₀ := by
    have huniv : (Finset.univ : Finset (TorusGrid 1)) = {x₀} := by
      ext i; simp [Subsingleton.elim i x₀]
    rw [huniv, Finset.sum_singleton]
  intro hae
  have hae₀ : ∀ᵐ x ∂ProbabilityTheory.zeroSumGaussian (TorusGrid 1) 1, x x₀ = 0 :=
    hae.mono fun x hx ↦ by rwa [hsum] at hx
  have hlaw : ProbabilityTheory.HasLaw (fun x : EuclideanSpace ℝ (TorusGrid 1) ↦ x x₀)
      (Measure.dirac 0) (ProbabilityTheory.zeroSumGaussian (TorusGrid 1) 1) :=
    ProbabilityTheory.hasLaw_dirac_of_ae_eq hae₀
  have hmap := hlaw.map_eq
  rw [ProbabilityTheory.map_eval_zeroSumGaussian,
    ← ProbabilityTheory.gaussianReal_zero_var 0] at hmap
  have hvar : (1 : ℝ≥0) = 0 := by
    simpa using (ProbabilityTheory.gaussianReal_ext_iff.1 hmap).2
  norm_num at hvar

end Witnesses

end Papers.arxiv_2510_01015
