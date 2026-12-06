module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Creech, Alia Hamieh, Simran Khunger,
   Kaneenika Sinha, Jakob Streipel, Kin Ming Tsang, "Explicit zero-free regions for automorphic
   $L$-functions", arXiv:2509.20873, https://arxiv.org/abs/2509.20873. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20873.ZeroFreeLargeT

/-!
# Zero-Free Region for Automorphic $L$-Functions in $|t| < 1$ and Main Theorem 1.1

This module formalizes Section 7 (`sec: ZFR for t small`) and Theorem 1.1 (`main-thm`) of
Creech, Hamieh, Khunger, Sinha, Streipel, and Tsang (*Explicit zero-free regions for automorphic
$L$-functions*, `arXiv:2509.20873v1`):

1. **Very small $|t| \le 0.30992 / \log(k N)$** (`zero_free_very_small_t_lt`,
   `zero_free_very_small_t`): proves $\beta < 1 - \frac{1}{16.7053 \log(k N)}$ under
   `t ≠ 0 ∨ 2 ≤ (f.symmPowerLData 1).completedZeroMult (β + i t)` via the weighted quadratic
   trigonometric polynomial `(u + \lambda_f(n))^2 \ge 0` with `u = 1.189` and `r_1 = 0.684`.
2. **Intermediate $0.30992 / \log(k N) < |t| < 1$** (`zero_free_intermed_t_lt`,
   `zero_free_intermed_t`): proves $\beta < 1 - \frac{1}{16.9309 \log(k N)}$ unconditionally on
   multiplicity via the Section 4 quartic trigonometric polynomial at `r_2 = 0.1133`.
3. **Unconditional simple-real-zero bound at $t = 0$** (`zero_free_real_zero_unconditional_lt`,
   `zero_free_real_zero_unconditional`): specializes the quartic inequality directly at `t = 0`
   (`r_real = 0.08258`) to obtain $\beta < 1 - \frac{1}{69.32 \log(k N)}$ without multiplicity
   restrictions.
4. **Main Theorem 1.1 and nonvanishing regions** (`main_thm_of_im_ne_zero_or_mult_two`,
   `main_thm_of_im_ne_zero_or_mult_two_modularForm`, `main_thm_unconditional`,
   `main_thm_unconditional_modularForm`, `nonvanishing_region_unconditional`,
   `nonvanishing_region_of_im_ne_zero_or_mult_two`) plus concrete instantiation on
   `TauCeti.discriminantNewform`.
-/

public section

namespace Papers.arxiv_2509_20873

open Complex Real PaperLib.LSeries

/-! ### 1. Section 7 Cutoff Parameter and Shared Small-$t$ Quartic Inequality -/

/-- Threshold parameter `γ = 0.30992` separating the very-small and intermediate `|t| < 1`
regimes. -/
noncomputable def smallTGamma : ℝ := 0.30992

/-- Definitional expansion of `smallTGamma`. -/
theorem smallTGamma_def : smallTGamma = 0.30992 := by rfl

private lemma log_weight_mul_level_ge {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k) (hkeven : Even k)
    (f : HeckeRing.GL2.Newform N k) :
    1.38629436 ≤ Real.log ((k : ℝ) * (N : ℝ)) := by
  have hkN4 : (4 : ℝ) ≤ (k : ℝ) * (N : ℝ) := four_le_weight_mul_level hk hkeven f
  have hl4 : Real.log (4 : ℝ) ≤ Real.log ((k : ℝ) * (N : ℝ)) := Real.log_le_log (by norm_num) hkN4
  have h2 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  linarith [log_two_bounds.1]

private lemma zero_gap_bounds {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β t L C : ℝ} (hL : 0 < L)
    (hβ : 0 < β) (hz : lFunction (f.symmPowerLData 1) ((β : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ_ge : 1 - 1 / (C * L) ≤ β) :
    0 ≤ (1 - β) * L ∧ (1 - β) * L ≤ 1 / C := by
  have hcomp : (f.symmPowerLData 1).completed ((β : ℂ) + (t : ℂ) * Complex.I) = 0 := by
    have hγ := f.symmPowerLData_gammaFactor_ne_zero_of_re_pos hk 1
      (s := (β : ℂ) + (t : ℂ) * Complex.I) (by simp; linarith)
    rw [HasMeromorphicContinuation.completed_eq_mul_lFunction
        (f.symmPowerLData_one_hasMeromorphicContinuation hk hχ) (by simp) hγ, hz, mul_zero]
  have hβ_le1 : β ≤ 1 := by
    simpa using (f.symmPowerLData_one_zero_strip hk hχ _ hcomp).2
  have h1 : 1 - β ≤ 1 / (C * L) := by linarith
  refine ⟨mul_nonneg (by linarith) hL.le, ?_⟩
  calc (1 - β) * L ≤ (1 / (C * L)) * L := mul_le_mul_of_nonneg_right h1 hL.le
    _ = 1 / C := by field_simp [hL.ne']

private lemma quartic_small_t_main_ineq {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {β t σ : ℝ} (hz : lFunction (f.symmPowerLData 1) ((β : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β) (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : |t| < 1) :
    zeroFreeA / (σ - β) + 2 * quarticCoeff3 * (σ - β) / ((σ - β) ^ 2 + 4 * t ^ 2) ≤
      zeroFreeB / (σ - 1) + zeroFreeC * Real.stechkinKappa * Real.log ((k : ℝ) * (N : ℝ)) +
        (quarticCoeff2 + 4) * (σ - 1) / ((σ - 1) ^ 2 + 4 * t ^ 2) +
        2 * (σ - 1) / ((σ - 1) ^ 2 + 16 * t ^ 2) := by
  have hσφ : σ < Real.goldenRatio := by linarith [goldenRatio_bounds.1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hpos_comb := quartic_positivity hN hk hkeven f hχ hσ₁ t quarticParamA quarticParamB
  dsimp only at hpos_comb
  rw [← quarticCoeff1_def, ← quarticCoeff2_def, ← quarticCoeff3_def] at hpos_comb
  have hb0 := stechkinDiff_zero_bound f hσ₁ hσφ
  have hb20 := stechkinDiff_two_zero_bound hN hk hkeven f hχ hσ₁ hσ₂
  have hb40 := stechkinDiff_four_zero_bound hN hk hkeven f hχ hσ₁ hσ₂
  have hb1 := stechkinDiff_one_lt_bound hk hkeven f hχ hz hβ hσ₁ hσφ ht
  have hb3 := stechkinDiff_three_lt_bound hN hk hkeven f hχ hz hβ hσ₁ hσφ ht
  have hb22 := stechkinDiff_two_two_lt_bound hN hk hkeven f hχ hσ₁ hσ₂ ht
  have hb42 := stechkinDiff_four_two_lt_bound hN hk hkeven f hχ hσ₁ hσ₂ ht
  have hb33 := stechkinDiff_three_three_mul_lt_bound hN hk hkeven f hχ hz hβ hσ₁ hσφ ht
  have hb44 := stechkinDiff_four_four_lt_bound hN hk hkeven f hχ hσ₁ hσ₂ ht
  have ha2_sub : 0 ≤ quarticCoeff2 - 4 := by rw [quarticCoeff2_eq]; norm_num
  have ha1_sub : 0 ≤ quarticCoeff1 - 3 * quarticCoeff3 := by
    rw [quarticCoeff1_eq, quarticCoeff3_eq]; norm_num
  have ha3_nn : 0 ≤ quarticCoeff3 := by rw [quarticCoeff3_eq]; norm_num
  have h8ab_nn : 0 ≤ 8 * quarticParamA ^ 2 * quarticParamB ^ 2 := by positivity
  have hm0 := mul_le_mul_of_nonneg_left hb0 h8ab_nn
  have hm20 := mul_le_mul_of_nonneg_left hb20 ha2_sub
  have hm40 : 3 * stechkinDiff f 4 σ 0 ≤
      3 * (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
        2 / (σ - 1) - 5.42237 - 2 * ramifiedSumS N σ - ramifiedSumS1 N σ) :=
    mul_le_mul_of_nonneg_left hb40 (by norm_num)
  have hm1 := mul_le_mul_of_nonneg_left hb1 ha1_sub
  have hm3 := mul_le_mul_of_nonneg_left hb3 (by linarith : 0 ≤ 3 * quarticCoeff3)
  have hm22 := mul_le_mul_of_nonneg_left hb22 ha2_sub
  have hm42 : 4 * stechkinDiff f 4 σ (2 * t) ≤
      4 * (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
        2 * (σ - 1) / ((σ - 1) ^ 2 + 4 * t ^ 2) - 2.92759 +
        2 * ramifiedSumT1 N σ + ramifiedSumR1 N σ) :=
    mul_le_mul_of_nonneg_left hb42 (by norm_num)
  have hm33 := mul_le_mul_of_nonneg_left hb33 ha3_nn
  have hsum_all := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add hm0 hm20) hm40) hm1) hm3) hm22) hm42) hm33) hb44
  have hnonneg_sum : 0 ≤
      8 * quarticParamA ^ 2 * quarticParamB ^ 2 * (1 / (σ - 1) - 0.601655) +
        (quarticCoeff2 - 4) * (Real.stechkinKappa * Real.log N + Real.stechkinKappa * Real.log k +
          1 / (σ - 1) - 1.66308 - ramifiedSumS N σ) +
        3 * (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
          2 / (σ - 1) - 5.42237 - 2 * ramifiedSumS N σ - ramifiedSumS1 N σ) +
        (quarticCoeff1 - 3 * quarticCoeff3) * (Real.stechkinKappa / 2 * Real.log N +
          Real.stechkinKappa * Real.log k - 1 / (σ - β) - 0.596438) +
        3 * quarticCoeff3 * (5 / 2 * Real.stechkinKappa * Real.log N +
          4 * Real.stechkinKappa * Real.log k - 2 / (σ - β) - 2.3414 + ramifiedSumR N σ) +
        (quarticCoeff2 - 4) * (Real.stechkinKappa * Real.log N + Real.stechkinKappa * Real.log k +
          (σ - 1) / ((σ - 1) ^ 2 + 4 * t ^ 2) - 0.700692 + ramifiedSumT1 N σ) +
        4 * (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
          2 * (σ - 1) / ((σ - 1) ^ 2 + 4 * t ^ 2) - 2.92759 + 2 * ramifiedSumT1 N σ +
          ramifiedSumR1 N σ) +
        quarticCoeff3 * (5 / 2 * Real.stechkinKappa * Real.log N +
          4 * Real.stechkinKappa * Real.log k - 2 * (σ - β) / ((σ - β) ^ 2 + 4 * t ^ 2) + 1.03 +
          ramifiedSumR N σ) +
        (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
          2 * (σ - 1) / ((σ - 1) ^ 2 + 16 * t ^ 2) - 0.0298279 + 2 * ramifiedSumT1 N σ +
          ramifiedSumR1 N σ) :=
    hpos_comb.trans hsum_all
  have hlog_eq : Real.log ((k : ℝ) * (N : ℝ)) = Real.log k + Real.log N :=
    Real.log_mul hk_pos.ne' hN_pos.ne'
  have hram := ramifiedCombined_le hN hσ₁
  have hD_err :
      8 * quarticParamA ^ 2 * quarticParamB ^ 2 * (-0.601655) +
        (quarticCoeff2 - 4) * (-1.66308) + 3 * (-5.42237) +
        (quarticCoeff1 - 3 * quarticCoeff3) * (-0.596438) +
        3 * quarticCoeff3 * (-2.3414) + (quarticCoeff2 - 4) * (-0.700692) +
        4 * (-2.92759) + quarticCoeff3 * 1.03 + (-0.0298279) ≤ -130.97 := by
    rw [quarticParamA_def, quarticParamB_def, quarticCoeff1_eq, quarticCoeff2_eq, quarticCoeff3_eq]
    norm_num
  have h_id :
      8 * quarticParamA ^ 2 * quarticParamB ^ 2 * (1 / (σ - 1) - 0.601655) +
        (quarticCoeff2 - 4) * (Real.stechkinKappa * Real.log N + Real.stechkinKappa * Real.log k +
          1 / (σ - 1) - 1.66308 - ramifiedSumS N σ) +
        3 * (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
          2 / (σ - 1) - 5.42237 - 2 * ramifiedSumS N σ - ramifiedSumS1 N σ) +
        (quarticCoeff1 - 3 * quarticCoeff3) * (Real.stechkinKappa / 2 * Real.log N +
          Real.stechkinKappa * Real.log k - 1 / (σ - β) - 0.596438) +
        3 * quarticCoeff3 * (5 / 2 * Real.stechkinKappa * Real.log N +
          4 * Real.stechkinKappa * Real.log k - 2 / (σ - β) - 2.3414 + ramifiedSumR N σ) +
        (quarticCoeff2 - 4) * (Real.stechkinKappa * Real.log N + Real.stechkinKappa * Real.log k +
          (σ - 1) / ((σ - 1) ^ 2 + 4 * t ^ 2) - 0.700692 + ramifiedSumT1 N σ) +
        4 * (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
          2 * (σ - 1) / ((σ - 1) ^ 2 + 4 * t ^ 2) - 2.92759 + 2 * ramifiedSumT1 N σ +
          ramifiedSumR1 N σ) +
        quarticCoeff3 * (5 / 2 * Real.stechkinKappa * Real.log N +
          4 * Real.stechkinKappa * Real.log k - 2 * (σ - β) / ((σ - β) ^ 2 + 4 * t ^ 2) + 1.03 +
          ramifiedSumR N σ) +
        (5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
          2 * (σ - 1) / ((σ - 1) ^ 2 + 16 * t ^ 2) - 0.0298279 + 2 * ramifiedSumT1 N σ +
          ramifiedSumR1 N σ) =
      zeroFreeB / (σ - 1) - zeroFreeA / (σ - β) +
        zeroFreeC * Real.stechkinKappa * Real.log ((k : ℝ) * (N : ℝ)) +
        (quarticCoeff2 + 4) * (σ - 1) / ((σ - 1) ^ 2 + 4 * t ^ 2) +
        2 * (σ - 1) / ((σ - 1) ^ 2 + 16 * t ^ 2) -
        2 * quarticCoeff3 * (σ - β) / ((σ - β) ^ 2 + 4 * t ^ 2) +
        ramifiedCombined N σ +
        (8 * quarticParamA ^ 2 * quarticParamB ^ 2 * (-0.601655) +
          (quarticCoeff2 - 4) * (-1.66308) + 3 * (-5.42237) +
          (quarticCoeff1 - 3 * quarticCoeff3) * (-0.596438) +
          3 * quarticCoeff3 * (-2.3414) + (quarticCoeff2 - 4) * (-0.700692) +
          4 * (-2.92759) + quarticCoeff3 * 1.03 + (-0.0298279)) := by
    rw [zeroFreeA_def, zeroFreeB_def, zeroFreeC_def, ramifiedCombined_def, hlog_eq]
    ring
  linarith [hnonneg_sum, h_id, hram, hD_err]

/-! ### 2. Very Small $t$ Case: $|t| \le 0.30992 / \log(k N)$ -/

/-- Strict Section 7 zero-free bound for `|t| ≤ smallTGamma / Real.log (k * N)` under
`t ≠ 0 ∨ 2 ≤ (f.symmPowerLData 1).completedZeroMult (β + i t)`. -/
theorem zero_free_very_small_t_lt {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ} (hk : 0 < k)
    (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β t : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β) (ht : |t| ≤ smallTGamma / Real.log ((k : ℝ) * (N : ℝ)))
    (hcase : t ≠ 0 ∨
      2 ≤ (f.symmPowerLData 1).completedZeroMult ((β : ℂ) + (t : ℂ) * Complex.I)) :
    β < 1 - 1 / (16.7053 * Real.log ((k : ℝ) * (N : ℝ))) := by
  set L : ℝ := Real.log ((k : ℝ) * (N : ℝ))
  have hL_ge : 1.38629436 ≤ L := log_weight_mul_level_ge hk hkeven f
  have hL_pos : 0 < L := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero
    (NeZero.ne N))
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN_ge1
  have ht_lt1 : |t| < 1 := by
    have hdiv : smallTGamma / L ≤ 0.30992 / 1.38629436 :=
      div_le_div_of_nonneg_left (by rw [smallTGamma_def]; norm_num) (by norm_num) hL_ge
    linarith
  set r₁ : ℝ := 0.684
  set σ : ℝ := 1 + r₁ / L
  have hr₁_pos : 0 < r₁ := by norm_num [r₁]
  have hσ₁ : 1 < σ := lt_add_of_pos_right 1 (div_pos hr₁_pos hL_pos)
  have hσφ : σ < Real.goldenRatio := by
    have hrL : r₁ / L ≤ 0.684 / 1.38629436 :=
      div_le_div_of_nonneg_left hr₁_pos.le (by norm_num) hL_ge
    dsimp [σ, r₁]; linarith [goldenRatio_bounds.1]
  by_contra hnot
  have hβ_ge : 1 - 1 / (16.7053 * L) ≤ β := not_lt.mp hnot
  set c : ℝ := (1 - β) * L
  obtain ⟨hc_nn, hc_le⟩ := zero_gap_bounds hk f hχ hL_pos (by linarith) hz hβ_ge
  have hc_nn' : 0 ≤ c := hc_nn
  have hc_le' : c ≤ 1 / 16.7053 := hc_le
  have hpos := quadratic_positivity_weighted hN hk hkeven f hχ hσ₁ (1.189 : ℝ)
  have hb0 := mul_le_mul_of_nonneg_left (stechkinDiff_zero_bound f hσ₁ hσφ)
    (by norm_num : (0 : ℝ) ≤ (1.189 : ℝ) ^ 2)
  have hb1 := mul_le_mul_of_nonneg_left
    (stechkinDiff_one_zero_bound hk hkeven f hχ hz hβ hσ₁ hσφ ht_lt1 hcase)
    (by norm_num : (0 : ℝ) ≤ 2 * (1.189 : ℝ))
  have hb2 := stechkinDiff_two_zero_phi_bound hN hk hkeven f hχ hσ₁ hσφ
  have hramS := ramifiedSumS_nonneg N hσ₁
  have hcomb := hpos.trans (add_le_add (add_le_add hb0 hb1) hb2)
  have hlog_eq : L = Real.log k + Real.log N := Real.log_mul hk_pos.ne' hN_pos.ne'
  have hkap_logN_nn : 0 ≤ (1.189 : ℝ) * Real.stechkinKappa * Real.log N :=
    mul_nonneg (mul_nonneg (by norm_num) Real.stechkinKappa_pos.le) hlogN_nn
  have herr_le : (1.189 : ℝ) ^ 2 * (-0.601655) + 2 * 1.189 * 0.603562 - 1.36737 ≤ 0 := by
    norm_num
  have h_id :
      (1.189 : ℝ) ^ 2 * (1 / (σ - 1) - 0.601655) +
        2 * 1.189 * ((Real.stechkinKappa / 2) * Real.log N + Real.stechkinKappa * Real.log k -
          2 * (σ - β) / ((σ - β) ^ 2 + t ^ 2) + 0.603562) +
        (Real.stechkinKappa * Real.log N + Real.stechkinKappa * Real.log k + 1 / (σ - 1) -
          1.36737 - ramifiedSumS N σ) =
      ((1.189 : ℝ) ^ 2 + 1) / (σ - 1) + (2 * 1.189 + 1) * Real.stechkinKappa * L -
        4 * 1.189 * (σ - β) / ((σ - β) ^ 2 + t ^ 2) -
        1.189 * Real.stechkinKappa * Real.log N - ramifiedSumS N σ +
        ((1.189 : ℝ) ^ 2 * (-0.601655) + 2 * 1.189 * 0.603562 - 1.36737) := by
    rw [hlog_eq]; ring
  rw [h_id] at hcomb
  have hineq : 4 * (1.189 : ℝ) * (σ - β) / ((σ - β) ^ 2 + t ^ 2) ≤
      ((1.189 : ℝ) ^ 2 + 1) / (σ - 1) + (2 * 1.189 + 1) * Real.stechkinKappa * L := by
    linarith only [hcomb, hramS, hkap_logN_nn, herr_le]
  set x : ℝ := r₁ + c
  set x₁ : ℝ := r₁ + 1 / 16.7053
  set y : ℝ := |t| * L
  have hx_ge : r₁ ≤ x := le_add_of_nonneg_right hc_nn'
  have hx_le : x ≤ x₁ := add_le_add_right hc_le' r₁
  have hx_pos : 0 < x := by linarith only [hr₁_pos, hx_ge]
  have hy_nn : 0 ≤ y := mul_nonneg (abs_nonneg t) hL_pos.le
  have hy_le : y ≤ smallTGamma := by
    calc y = |t| * L := rfl
      _ ≤ (smallTGamma / L) * L := mul_le_mul_of_nonneg_right ht hL_pos.le
      _ = smallTGamma := by field_simp [hL_pos.ne']
  have hσ_sub_β : σ - β = x / L := by dsimp [σ, x, c]; field_simp [hL_pos.ne']; ring
  have hσ_sub_1 : σ - 1 = r₁ / L := by dsimp [σ]; ring
  have ht_eq : t ^ 2 = (y / L) ^ 2 := by
    rw [← sq_abs t]; dsimp [y]; field_simp [hL_pos.ne']
  have hLHS_rew : 4 * (1.189 : ℝ) * (σ - β) / ((σ - β) ^ 2 + t ^ 2) =
      (4 * 1.189 * x / (x ^ 2 + y ^ 2)) * L := by
    rw [hσ_sub_β, ht_eq]; field_simp [hL_pos.ne']
  have hRHS_rew : ((1.189 : ℝ) ^ 2 + 1) / (σ - 1) + (2 * 1.189 + 1) * Real.stechkinKappa * L =
      (((1.189 : ℝ) ^ 2 + 1) / r₁ + (2 * 1.189 + 1) * Real.stechkinKappa) * L := by
    rw [hσ_sub_1]; field_simp [hr₁_pos.ne', hL_pos.ne']
  rw [hLHS_rew, hRHS_rew] at hineq
  have hscaled : 4 * (1.189 : ℝ) * x / (x ^ 2 + y ^ 2) ≤
      ((1.189 : ℝ) ^ 2 + 1) / r₁ + (2 * 1.189 + 1) * Real.stechkinKappa :=
    le_of_mul_le_mul_right hineq hL_pos
  have hmono_y : 4 * (1.189 : ℝ) * x / (x ^ 2 + smallTGamma ^ 2) ≤
      4 * 1.189 * x / (x ^ 2 + y ^ 2) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith [hy_nn, hy_le]
  have hmono_x : 4 * (1.189 : ℝ) * x₁ / (x₁ ^ 2 + smallTGamma ^ 2) ≤
      4 * 1.189 * x / (x ^ 2 + smallTGamma ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : smallTGamma ^ 2 ≤ r₁ ^ 2 := by rw [smallTGamma_def]; dsimp [r₁]; norm_num
    have hx₁_ge : r₁ ≤ x₁ := hx_ge.trans hx_le
    have hxx₁ : r₁ ^ 2 ≤ x * x₁ := by
      rw [sq]; exact mul_le_mul hx_ge hx₁_ge hr₁_pos.le (by positivity)
    have hdiff_eq : (4 * (1.189 : ℝ) * x) * (x₁ ^ 2 + smallTGamma ^ 2) -
        (4 * 1.189 * x₁) * (x ^ 2 + smallTGamma ^ 2) =
        4 * 1.189 * (x₁ - x) * (x * x₁ - smallTGamma ^ 2) := by ring
    have hdiff_nn : 0 ≤ 4 * (1.189 : ℝ) * (x₁ - x) * (x * x₁ - smallTGamma ^ 2) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx_le))
        (sub_nonneg.mpr (hsq.trans hxx₁))
    linarith only [hdiff_eq, hdiff_nn]
  have hkap_le : (2 * (1.189 : ℝ) + 1) * Real.stechkinKappa ≤ (2 * 1.189 + 1) * 0.55278641 :=
    mul_le_mul_of_nonneg_left stechkinKappa_bounds.2.le (by positivity)
  have hnum : ((1.189 : ℝ) ^ 2 + 1) / r₁ + (2 * 1.189 + 1) * 0.55278641 <
      4 * 1.189 * x₁ / (x₁ ^ 2 + smallTGamma ^ 2) := by
    rw [smallTGamma_def]; dsimp [r₁, x₁]; norm_num
  linarith only [hmono_x, hmono_y, hscaled, hkap_le, hnum]

/-- Non-strict Section 7 zero-free bound for `|t| ≤ smallTGamma / Real.log (k * N)` under
`t ≠ 0 ∨ 2 ≤ (f.symmPowerLData 1).completedZeroMult (β + i t)`. -/
theorem zero_free_very_small_t {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ} (hk : 0 < k)
    (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β t : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β) (ht : |t| ≤ smallTGamma / Real.log ((k : ℝ) * (N : ℝ)))
    (hcase : t ≠ 0 ∨
      2 ≤ (f.symmPowerLData 1).completedZeroMult ((β : ℂ) + (t : ℂ) * Complex.I)) :
    β ≤ 1 - 1 / (16.7053 * Real.log ((k : ℝ) * (N : ℝ))) :=
  (zero_free_very_small_t_lt hN hk hkeven f hχ hz hβ ht hcase).le

/-! ### 3. Intermediate $t$ Case: $0.30992 / \log(k N) < |t| < 1$ -/

private lemma intermed_y_mono {r₂ x γ y u₁ u₂ : ℝ} (hr₂ : 0 ≤ r₂) (hr₂x : r₂ ≤ x)
    (hγ : 0 < γ) (hγy : γ < y) (hu₂ : 0 ≤ u₂) (hu₁₂ : u₂ ≤ u₁) :
    u₁ / (r₂ ^ 2 + 4 * y ^ 2) - u₂ / (x ^ 2 + 4 * y ^ 2) ≤
      u₁ / (r₂ ^ 2 + 4 * γ ^ 2) - u₂ / (x ^ 2 + 4 * γ ^ 2) := by
  have hy_pos : 0 < y := hγ.trans hγy
  have hy_sq : γ ^ 2 ≤ y ^ 2 := by nlinarith
  have hd1 : u₁ / (r₂ ^ 2 + 4 * γ ^ 2) - u₁ / (r₂ ^ 2 + 4 * y ^ 2) =
      u₁ * (4 * y ^ 2 - 4 * γ ^ 2) / ((r₂ ^ 2 + 4 * γ ^ 2) * (r₂ ^ 2 + 4 * y ^ 2)) := by
    field_simp; ring
  have hd2 : u₂ / (x ^ 2 + 4 * γ ^ 2) - u₂ / (x ^ 2 + 4 * y ^ 2) =
      u₂ * (4 * y ^ 2 - 4 * γ ^ 2) / ((x ^ 2 + 4 * γ ^ 2) * (x ^ 2 + 4 * y ^ 2)) := by
    field_simp; ring
  have hr_pos : 0 < (r₂ ^ 2 + 4 * γ ^ 2) * (r₂ ^ 2 + 4 * y ^ 2) := by positivity
  have hrx : r₂ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hr₂ hr₂x 2
  have hcmp : u₂ * (4 * y ^ 2 - 4 * γ ^ 2) / ((x ^ 2 + 4 * γ ^ 2) * (x ^ 2 + 4 * y ^ 2)) ≤
      u₁ * (4 * y ^ 2 - 4 * γ ^ 2) / ((r₂ ^ 2 + 4 * γ ^ 2) * (r₂ ^ 2 + 4 * y ^ 2)) := by
    refine div_le_div₀ (by nlinarith) (by nlinarith) hr_pos ?_
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  linarith

private lemma intermed_x_mono {x x₂ γ A a₃ : ℝ} (hx : 0 < x) (hxx₂ : x ≤ x₂) (hγ : 0 < γ)
    (hA : 0 < A) (ha₃ : 0 ≤ a₃) (hratio : 2 * a₃ / (4 * γ ^ 2) ≤ A / x₂ ^ 2) :
    A / x₂ + 2 * a₃ * x₂ / (x₂ ^ 2 + 4 * γ ^ 2) ≤ A / x + 2 * a₃ * x / (x ^ 2 + 4 * γ ^ 2) := by
  have hx₂ : 0 < x₂ := lt_of_lt_of_le hx hxx₂
  have hlhs_eq : 2 * a₃ * x₂ / (x₂ ^ 2 + 4 * γ ^ 2) - 2 * a₃ * x / (x ^ 2 + 4 * γ ^ 2) =
      2 * a₃ * (x₂ - x) * (4 * γ ^ 2 - x * x₂) /
        ((x₂ ^ 2 + 4 * γ ^ 2) * (x ^ 2 + 4 * γ ^ 2)) := by
    field_simp; ring
  have hlhs_le1 : 2 * a₃ * (x₂ - x) * (4 * γ ^ 2 - x * x₂) /
        ((x₂ ^ 2 + 4 * γ ^ 2) * (x ^ 2 + 4 * γ ^ 2)) ≤
      2 * a₃ * (x₂ - x) * (4 * γ ^ 2) / ((4 * γ ^ 2) * (4 * γ ^ 2)) := by
    by_cases hneg : 4 * γ ^ 2 - x * x₂ ≤ 0
    · refine le_trans ?_ (by positivity : 0 ≤
        2 * a₃ * (x₂ - x) * (4 * γ ^ 2) / ((4 * γ ^ 2) * (4 * γ ^ 2)))
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by positivity) (by linarith)) hneg) (by positivity)
    · have hpos : 0 < 4 * γ ^ 2 - x * x₂ := lt_of_not_ge hneg
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · exact mul_le_mul_of_nonneg_left (by nlinarith [mul_pos hx hx₂])
          (mul_nonneg (by positivity) (by linarith))
      · exact mul_le_mul (by linarith [sq_nonneg x₂]) (by linarith [sq_nonneg x])
          (by positivity) (by positivity)
  have hlhs_eq2 : 2 * a₃ * (x₂ - x) * (4 * γ ^ 2) / ((4 * γ ^ 2) * (4 * γ ^ 2)) =
      (2 * a₃ / (4 * γ ^ 2)) * (x₂ - x) := by
    field_simp [hγ.ne']
  have hmid : (2 * a₃ / (4 * γ ^ 2)) * (x₂ - x) ≤ (A / x₂ ^ 2) * (x₂ - x) :=
    mul_le_mul_of_nonneg_right hratio (by linarith)
  have hrhs_le : (A / x₂ ^ 2) * (x₂ - x) ≤ (A / (x * x₂)) * (x₂ - x) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact div_le_div_of_nonneg_left hA.le (mul_pos hx hx₂) (by nlinarith)
  have hrhs_eq : (A / (x * x₂)) * (x₂ - x) = A / x - A / x₂ := by
    field_simp [hx.ne', hx₂.ne']
  linarith

/-- Strict Section 7 zero-free bound for `smallTGamma / Real.log (k * N) < |t| < 1`. -/
theorem zero_free_intermed_t_lt {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ} (hk : 0 < k)
    (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β t : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β) (ht_lo : smallTGamma / Real.log ((k : ℝ) * (N : ℝ)) < |t|)
    (ht_hi : |t| < 1) :
    β < 1 - 1 / (16.9309 * Real.log ((k : ℝ) * (N : ℝ))) := by
  set L : ℝ := Real.log ((k : ℝ) * (N : ℝ))
  have hL_ge : 1.38629436 ≤ L := log_weight_mul_level_ge hk hkeven f
  have hL_pos : 0 < L := by linarith
  set r₂ : ℝ := 0.1133
  set σ : ℝ := 1 + r₂ / L
  have hr₂_pos : 0 < r₂ := by norm_num [r₂]
  have hσ₁ : 1 < σ := lt_add_of_pos_right 1 (div_pos hr₂_pos hL_pos)
  have hσ115 : σ < 1.15 := by
    have hrL : r₂ / L ≤ 0.1133 / 1.38629436 :=
      div_le_div_of_nonneg_left hr₂_pos.le (by norm_num) hL_ge
    dsimp [σ, r₂]; linarith
  by_contra hnot
  have hβ_ge : 1 - 1 / (16.9309 * L) ≤ β := not_lt.mp hnot
  set c : ℝ := (1 - β) * L
  obtain ⟨hc_nn, hc_le⟩ := zero_gap_bounds hk f hχ hL_pos (by linarith) hz hβ_ge
  have hc_nn' : 0 ≤ c := hc_nn
  have hc_le' : c ≤ 1 / 16.9309 := hc_le
  have hq := quartic_small_t_main_ineq hN hk hkeven f hχ hz hβ hσ₁ hσ115 ht_hi
  set x : ℝ := r₂ + c
  set x₂ : ℝ := r₂ + 1 / 16.9309
  set y : ℝ := |t| * L
  have hx_ge : r₂ ≤ x := le_add_of_nonneg_right hc_nn'
  have hx_le : x ≤ x₂ := add_le_add_right hc_le' r₂
  have hx_pos : 0 < x := by linarith only [hr₂_pos, hx_ge]
  have hy_gt : smallTGamma < y := by
    calc smallTGamma = (smallTGamma / L) * L := by field_simp [hL_pos.ne']
      _ < |t| * L := mul_lt_mul_of_pos_right ht_lo hL_pos
  have hγ_pos : 0 < smallTGamma := by rw [smallTGamma_def]; norm_num
  have hσ_sub_β : σ - β = x / L := by dsimp [σ, x, c]; field_simp [hL_pos.ne']; ring
  have hσ_sub_1 : σ - 1 = r₂ / L := by dsimp [σ]; ring
  have ht_eq : t ^ 2 = (y / L) ^ 2 := by
    rw [← sq_abs t]; dsimp [y]; field_simp [hL_pos.ne']
  have hL_den1 : x ^ 2 + 4 * y ^ 2 ≠ 0 := by positivity
  have hL_den2 : r₂ ^ 2 + 4 * y ^ 2 ≠ 0 := by positivity
  have hL_den3 : r₂ ^ 2 + 16 * y ^ 2 ≠ 0 := by positivity
  have hLHS_rew :
      zeroFreeA / (σ - β) + 2 * quarticCoeff3 * (σ - β) / ((σ - β) ^ 2 + 4 * t ^ 2) =
        (zeroFreeA / x + 2 * quarticCoeff3 * x / (x ^ 2 + 4 * y ^ 2)) * L := by
    rw [hσ_sub_β, ht_eq]
    field_simp [hL_pos.ne', hx_pos.ne', hL_den1]
  have hRHS_rew :
      zeroFreeB / (σ - 1) + zeroFreeC * Real.stechkinKappa * L +
          (quarticCoeff2 + 4) * (σ - 1) / ((σ - 1) ^ 2 + 4 * t ^ 2) +
          2 * (σ - 1) / ((σ - 1) ^ 2 + 16 * t ^ 2) =
        (zeroFreeB / r₂ + zeroFreeC * Real.stechkinKappa +
            (quarticCoeff2 + 4) * r₂ / (r₂ ^ 2 + 4 * y ^ 2) +
            2 * r₂ / (r₂ ^ 2 + 16 * y ^ 2)) * L := by
    rw [hσ_sub_1, ht_eq]
    field_simp [hL_pos.ne', hr₂_pos.ne', hL_den2, hL_den3]
  rw [hLHS_rew, hRHS_rew] at hq
  have hscaled := le_of_mul_le_mul_right hq hL_pos
  have ha3_nn : 0 ≤ quarticCoeff3 := by rw [quarticCoeff3_eq]; norm_num
  have hu₁₂ : 2 * quarticCoeff3 * x ≤ (quarticCoeff2 + 4) * r₂ := by
    have hx_top : 2 * quarticCoeff3 * x ≤ 2 * quarticCoeff3 * x₂ :=
      mul_le_mul_of_nonneg_left hx_le (by positivity)
    have hnum_u : 2 * quarticCoeff3 * x₂ ≤ (quarticCoeff2 + 4) * r₂ := by
      rw [quarticCoeff2_eq, quarticCoeff3_eq]; dsimp [r₂, x₂]; norm_num
    exact hx_top.trans hnum_u
  have hmono_y1 := intermed_y_mono hr₂_pos.le hx_ge hγ_pos hy_gt (by positivity) hu₁₂
  have hmono_y2 : 2 * r₂ / (r₂ ^ 2 + 16 * y ^ 2) ≤
      2 * r₂ / (r₂ ^ 2 + 16 * smallTGamma ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hA_pos : 0 < zeroFreeA := by rw [zeroFreeA_eq]; norm_num
  have hratio : 2 * quarticCoeff3 / (4 * smallTGamma ^ 2) ≤ zeroFreeA / x₂ ^ 2 := by
    rw [zeroFreeA_eq, quarticCoeff3_eq, smallTGamma_def]; dsimp [x₂, r₂]; norm_num
  have hmono_x := intermed_x_mono hx_pos hx_le hγ_pos hA_pos ha3_nn hratio
  have hC_nn : 0 ≤ zeroFreeC := by rw [zeroFreeC_eq]; norm_num
  have hkap_le : zeroFreeC * Real.stechkinKappa ≤ zeroFreeC * 0.55278641 :=
    mul_le_mul_of_nonneg_left stechkinKappa_bounds.2.le hC_nn
  have hnum : zeroFreeB / r₂ + zeroFreeC * 0.55278641 +
      (quarticCoeff2 + 4) * r₂ / (r₂ ^ 2 + 4 * smallTGamma ^ 2) +
      2 * r₂ / (r₂ ^ 2 + 16 * smallTGamma ^ 2) <
      zeroFreeA / x₂ + 2 * quarticCoeff3 * x₂ / (x₂ ^ 2 + 4 * smallTGamma ^ 2) := by
    rw [zeroFreeA_eq, zeroFreeB_eq, zeroFreeC_eq, quarticCoeff2_eq, quarticCoeff3_eq,
      smallTGamma_def]
    dsimp [r₂, x₂]; norm_num
  linarith

/-- Non-strict Section 7 zero-free bound for `smallTGamma / Real.log (k * N) < |t| < 1`. -/
theorem zero_free_intermed_t {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ} (hk : 0 < k)
    (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β t : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β) (ht_lo : smallTGamma / Real.log ((k : ℝ) * (N : ℝ)) < |t|)
    (ht_hi : |t| < 1) :
    β ≤ 1 - 1 / (16.9309 * Real.log ((k : ℝ) * (N : ℝ))) :=
  (zero_free_intermed_t_lt hN hk hkeven f hχ hz hβ ht_lo ht_hi).le

/-! ### 4. Unconditional Real-Zero Bound at $t = 0$ via Quartic Positivity -/

/-- Strict unconditional zero-free bound at `t = 0`: if `lFunction (f.symmPowerLData 1) β = 0`
with `1 / 2 < β` (no multiplicity restriction), then `β < 1 - 1 / (69.32 * Real.log (k * N))`. -/
theorem zero_free_real_zero_unconditional_lt {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β : ℝ}
    (hz : lFunction (f.symmPowerLData 1) (β : ℂ) = 0) (hβ : 1 / 2 < β) :
    β < 1 - 1 / (69.32 * Real.log ((k : ℝ) * (N : ℝ))) := by
  set L : ℝ := Real.log ((k : ℝ) * (N : ℝ))
  have hL_ge : 1.38629436 ≤ L := log_weight_mul_level_ge hk hkeven f
  have hL_pos : 0 < L := by linarith
  set r₀ : ℝ := 0.08258
  set σ : ℝ := 1 + r₀ / L
  have hr₀_pos : 0 < r₀ := by norm_num [r₀]
  have hσ₁ : 1 < σ := lt_add_of_pos_right 1 (div_pos hr₀_pos hL_pos)
  have hσ115 : σ < 1.15 := by
    have hrL : r₀ / L ≤ 0.08258 / 1.38629436 :=
      div_le_div_of_nonneg_left hr₀_pos.le (by norm_num) hL_ge
    dsimp [σ, r₀]; linarith
  by_contra hnot
  have hβ_ge : 1 - 1 / (69.32 * L) ≤ β := not_lt.mp hnot
  have hz' : lFunction (f.symmPowerLData 1) ((β : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by
    simpa using hz
  set c : ℝ := (1 - β) * L
  obtain ⟨hc_nn, hc_le⟩ := zero_gap_bounds hk f hχ hL_pos (by linarith) hz' hβ_ge
  change 0 ≤ c at hc_nn
  change c ≤ 1 / 69.32 at hc_le
  have hq := quartic_small_t_main_ineq hN hk hkeven f hχ hz' hβ hσ₁ hσ115 (by norm_num)
  have hσβ_ne : σ - β ≠ 0 := by
    set x : ℝ := r₀ + c
    have hx_pos : 0 < x := by linarith
    have heq : σ - β = x / L := by dsimp [σ, x, c]; field_simp [hL_pos.ne']; ring
    rw [heq]; exact (div_pos hx_pos hL_pos).ne'
  have hσ1_ne : σ - 1 ≠ 0 := (sub_pos.mpr hσ₁).ne'
  have hsimp_lhs :
      zeroFreeA / (σ - β) + 2 * quarticCoeff3 * (σ - β) / ((σ - β) ^ 2 + 4 * (0 : ℝ) ^ 2) =
        (zeroFreeA + 2 * quarticCoeff3) / (σ - β) := by
    field_simp [hσβ_ne]; ring
  have hsimp_rhs :
      zeroFreeB / (σ - 1) + zeroFreeC * Real.stechkinKappa * L +
          (quarticCoeff2 + 4) * (σ - 1) / ((σ - 1) ^ 2 + 4 * (0 : ℝ) ^ 2) +
          2 * (σ - 1) / ((σ - 1) ^ 2 + 16 * (0 : ℝ) ^ 2) =
        (zeroFreeB + quarticCoeff2 + 6) / (σ - 1) + zeroFreeC * Real.stechkinKappa * L := by
    field_simp [hσ1_ne]; ring
  rw [hsimp_lhs, hsimp_rhs] at hq
  have hσ_sub_β : σ - β = (r₀ + c) / L := by dsimp [σ, c]; field_simp [hL_pos.ne']; ring
  have hσ_sub_1 : σ - 1 = r₀ / L := by dsimp [σ]; ring
  rw [hσ_sub_β, hσ_sub_1, div_div_eq_mul_div, div_div_eq_mul_div,
    mul_comm (zeroFreeA + 2 * quarticCoeff3) L,
    mul_comm (zeroFreeB + quarticCoeff2 + 6) L] at hq
  have hmul : ((zeroFreeA + 2 * quarticCoeff3) / (r₀ + c)) * L ≤
      ((zeroFreeB + quarticCoeff2 + 6) / r₀ + zeroFreeC * Real.stechkinKappa) * L := by
    have h1 : (zeroFreeA + 2 * quarticCoeff3) / (r₀ + c) * L =
        L * (zeroFreeA + 2 * quarticCoeff3) / (r₀ + c) := by ring
    have h2 : ((zeroFreeB + quarticCoeff2 + 6) / r₀ + zeroFreeC * Real.stechkinKappa) * L =
        L * (zeroFreeB + quarticCoeff2 + 6) / r₀ + zeroFreeC * Real.stechkinKappa * L := by ring
    linarith [hq, h1, h2]
  have hdiv := le_of_mul_le_mul_right hmul hL_pos
  have hmono : (zeroFreeA + 2 * quarticCoeff3) / (r₀ + 1 / 69.32) ≤
      (zeroFreeA + 2 * quarticCoeff3) / (r₀ + c) := by
    have hA_nn : 0 ≤ zeroFreeA + 2 * quarticCoeff3 := by
      rw [zeroFreeA_eq, quarticCoeff3_eq]; norm_num
    exact div_le_div_of_nonneg_left hA_nn (by positivity) (by linarith)
  have hC_nn : 0 ≤ zeroFreeC := by rw [zeroFreeC_eq]; norm_num
  have hkap_le : zeroFreeC * Real.stechkinKappa ≤ zeroFreeC * 0.55278641 :=
    mul_le_mul_of_nonneg_left stechkinKappa_bounds.2.le hC_nn
  have hnum : (zeroFreeB + quarticCoeff2 + 6) / r₀ + zeroFreeC * 0.55278641 <
      (zeroFreeA + 2 * quarticCoeff3) / (r₀ + 1 / 69.32) := by
    rw [zeroFreeA_eq, zeroFreeB_eq, zeroFreeC_eq, quarticCoeff2_eq, quarticCoeff3_eq]
    dsimp [r₀]; norm_num
  linarith

/-- Non-strict unconditional zero-free bound at `t = 0`: any zero `β` with `1 / 2 < β`
satisfies `β ≤ 1 - 1 / (69.32 * Real.log (k * N))`. -/
theorem zero_free_real_zero_unconditional {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β : ℝ}
    (hz : lFunction (f.symmPowerLData 1) (β : ℂ) = 0) (hβ : 1 / 2 < β) :
    β ≤ 1 - 1 / (69.32 * Real.log ((k : ℝ) * (N : ℝ))) :=
  (zero_free_real_zero_unconditional_lt hN hk hkeven f hχ hz hβ).le

/-! ### 5. Main Theorem 1.1, Nonvanishing Regions, and `discriminantNewform` Witness -/

/-- Theorem 1.1 (`\label{main-thm}`) under non-realness or multiplicity `≥ 2` at `t = 0`:
for any zero `β + i t` of `L(s, f)` with `1 / 2 < β` and `t ≠ 0 ∨ 2 ≤ mult`, `β` satisfies the
explicit piecewise zero-free bound with constants `16.7053` and `16.9309`. -/
theorem main_thm_of_im_ne_zero_or_mult_two {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β t : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β)
    (hcase : t ≠ 0 ∨
      2 ≤ (f.symmPowerLData 1).completedZeroMult ((β : ℂ) + (t : ℂ) * Complex.I)) :
    β ≤ if 1 ≤ |t| then
        1 - 1 / (16.7053 * Real.log ((k : ℝ) * (N : ℝ) * |t|))
      else if smallTGamma / Real.log ((k : ℝ) * (N : ℝ)) < |t| then
        1 - 1 / (16.9309 * Real.log ((k : ℝ) * (N : ℝ)))
      else
        1 - 1 / (16.7053 * Real.log ((k : ℝ) * (N : ℝ))) := by
  split_ifs with h1 h2
  · exact zero_free_large_t hN hk hkeven f hχ hz hβ h1
  · exact zero_free_intermed_t hN hk hkeven f hχ hz hβ h2 (lt_of_not_ge h1)
  · exact zero_free_very_small_t hN hk hkeven f hχ hz hβ (not_lt.mp h2) hcase

/-- Theorem 1.1 (`\label{main-thm}`) stated directly for `ModularForm.L hk f.toCuspForm` under
non-realness or multiplicity `≥ 2` at `t = 0`. -/
theorem main_thm_of_im_ne_zero_or_mult_two_modularForm {N : ℕ} [NeZero N] (hN : Squarefree N)
    {k : ℤ} (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {β t : ℝ}
    (hz : ModularForm.L hk f.toCuspForm
      ((β : ℂ) + (t : ℂ) * Complex.I + ((k : ℂ) - 1) / 2) = 0)
    (hβ : 1 / 2 < β)
    (hcase : t ≠ 0 ∨
      2 ≤ (f.symmPowerLData 1).completedZeroMult ((β : ℂ) + (t : ℂ) * Complex.I)) :
    β ≤ if 1 ≤ |t| then
        1 - 1 / (16.7053 * Real.log ((k : ℝ) * (N : ℝ) * |t|))
      else if smallTGamma / Real.log ((k : ℝ) * (N : ℝ)) < |t| then
        1 - 1 / (16.9309 * Real.log ((k : ℝ) * (N : ℝ)))
      else
        1 - 1 / (16.7053 * Real.log ((k : ℝ) * (N : ℝ))) := by
  rw [← symmPowerLData_one_lFunction_eq_modularForm_L hk f hχ] at hz
  exact main_thm_of_im_ne_zero_or_mult_two hN hk hkeven f hχ hz hβ hcase

/-- Unconditional form of Theorem 1.1 covering every zero `β + i t` of `L(s, f)` with
`1 / 2 < β` (including simple real zeros, where the quartic specialization yields `69.32`). -/
theorem main_thm_unconditional {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ} (hk : 0 < k)
    (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β t : ℝ}
    (hz : lFunction (f.symmPowerLData 1) ((β : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hβ : 1 / 2 < β) :
    β ≤ if 1 ≤ |t| then
        1 - 1 / (16.7053 * Real.log ((k : ℝ) * (N : ℝ) * |t|))
      else if smallTGamma / Real.log ((k : ℝ) * (N : ℝ)) < |t| then
        1 - 1 / (16.9309 * Real.log ((k : ℝ) * (N : ℝ)))
      else if t ≠ 0 ∨
          2 ≤ (f.symmPowerLData 1).completedZeroMult ((β : ℂ) + (t : ℂ) * Complex.I) then
        1 - 1 / (16.7053 * Real.log ((k : ℝ) * (N : ℝ)))
      else
        1 - 1 / (69.32 * Real.log ((k : ℝ) * (N : ℝ))) := by
  split_ifs with h1 h2 hcase
  · exact zero_free_large_t hN hk hkeven f hχ hz hβ h1
  · exact zero_free_intermed_t hN hk hkeven f hχ hz hβ h2 (lt_of_not_ge h1)
  · exact zero_free_very_small_t hN hk hkeven f hχ hz hβ (not_lt.mp h2) hcase
  · have ht0 : t = 0 := by
      by_contra hne
      exact hcase (Or.inl hne)
    subst ht0
    have hz0 : lFunction (f.symmPowerLData 1) (β : ℂ) = 0 := by simpa using hz
    exact zero_free_real_zero_unconditional hN hk hkeven f hχ hz0 hβ

/-- Unconditional form of Theorem 1.1 stated directly for `ModularForm.L hk f.toCuspForm`. -/
theorem main_thm_unconditional_modularForm {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {β t : ℝ}
    (hz : ModularForm.L hk f.toCuspForm
      ((β : ℂ) + (t : ℂ) * Complex.I + ((k : ℂ) - 1) / 2) = 0)
    (hβ : 1 / 2 < β) :
    β ≤ if 1 ≤ |t| then
        1 - 1 / (16.7053 * Real.log ((k : ℝ) * (N : ℝ) * |t|))
      else if smallTGamma / Real.log ((k : ℝ) * (N : ℝ)) < |t| then
        1 - 1 / (16.9309 * Real.log ((k : ℝ) * (N : ℝ)))
      else if t ≠ 0 ∨
          2 ≤ (f.symmPowerLData 1).completedZeroMult ((β : ℂ) + (t : ℂ) * Complex.I) then
        1 - 1 / (16.7053 * Real.log ((k : ℝ) * (N : ℝ)))
      else
        1 - 1 / (69.32 * Real.log ((k : ℝ) * (N : ℝ))) := by
  rw [← symmPowerLData_one_lFunction_eq_modularForm_L hk f hχ] at hz
  exact main_thm_unconditional hN hk hkeven f hχ hz hβ

private lemma one_half_lt_sub_inv_of_ge {C L : ℝ} (hC : 16.7053 ≤ C) (hL : 1.38629436 ≤ L) :
    1 / 2 < 1 - 1 / (C * L) := by
  have hCL : 2 < C * L := by nlinarith
  have hinv : 1 / (C * L) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hCL
  linarith

/-- Unconditional nonvanishing region for `L(s, f)` across all `s : ℂ` (including simple real
zeros at `s.im = 0` with constant `69.32`). -/
theorem nonvanishing_region_unconditional {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {s : ℂ}
    (hs : 1 - 1 / ((if 1 ≤ |s.im| then (16.7053 : ℝ)
        else if smallTGamma / Real.log ((k : ℝ) * (N : ℝ)) < |s.im| then 16.9309
        else if s.im ≠ 0 ∨ 2 ≤ (f.symmPowerLData 1).completedZeroMult s then 16.7053
        else 69.32) * Real.log ((k : ℝ) * (N : ℝ) * max 1 |s.im|)) ≤ s.re) :
    lFunction (f.symmPowerLData 1) s ≠ 0 := by
  intro hz
  have hL : 1.38629436 ≤ Real.log ((k : ℝ) * (N : ℝ) * max 1 |s.im|) := by
    have hkN := log_weight_mul_level_ge hk hkeven f
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hm : (k : ℝ) * (N : ℝ) ≤ (k : ℝ) * (N : ℝ) * max 1 |s.im| :=
      le_mul_of_one_le_right (mul_pos hk_pos hN_pos).le (le_max_left 1 _)
    exact hkN.trans (Real.log_le_log (mul_pos hk_pos hN_pos) hm)
  have hhalf : 1 / 2 < s.re := by
    refine lt_of_lt_of_le (one_half_lt_sub_inv_of_ge ?_ hL) hs
    split_ifs <;> norm_num
  have hz' : lFunction (f.symmPowerLData 1) ((s.re : ℂ) + (s.im : ℂ) * Complex.I) = 0 := by
    simpa [Complex.re_add_im] using hz
  by_cases h1 : 1 ≤ |s.im|
  · have hlt := zero_free_large_t_lt hN hk hkeven f hχ hz' hhalf h1
    have hmax : max 1 |s.im| = |s.im| := max_eq_right h1
    simp only [eq_true h1, ite_true, hmax] at hs
    linarith
  · have hmax : max 1 |s.im| = 1 := max_eq_left (lt_of_not_ge h1).le
    simp only [eq_false h1, ite_false, hmax, mul_one] at hs
    by_cases h2 : smallTGamma / Real.log ((k : ℝ) * (N : ℝ)) < |s.im|
    · have hlt := zero_free_intermed_t_lt hN hk hkeven f hχ hz' hhalf h2 (lt_of_not_ge h1)
      simp only [eq_true h2, ite_true] at hs
      linarith
    · simp only [eq_false h2, ite_false] at hs
      by_cases hcase : s.im ≠ 0 ∨ 2 ≤ (f.symmPowerLData 1).completedZeroMult s
      · have hcase' : s.im ≠ 0 ∨
            2 ≤ (f.symmPowerLData 1).completedZeroMult ((s.re : ℂ) + (s.im : ℂ) * Complex.I) := by
          simpa [Complex.re_add_im] using hcase
        have hlt := zero_free_very_small_t_lt hN hk hkeven f hχ hz' hhalf (not_lt.mp h2) hcase'
        simp only [eq_true hcase, ite_true] at hs
        linarith
      · simp only [eq_false hcase, ite_false] at hs
        have him0 : s.im = 0 := by
          by_contra hne
          exact hcase (Or.inl hne)
        have hzs : lFunction (f.symmPowerLData 1) (s.re : ℂ) = 0 := by
          have hs_eq : (s.re : ℂ) = s := by rw [← Complex.re_add_im s, him0]; simp
          rwa [hs_eq]
        have hlt := zero_free_real_zero_unconditional_lt hN hk hkeven f hχ hzs hhalf
        linarith

/-- Nonvanishing region matching the paper's abstract under non-realness or multiplicity `≥ 2` at
`s.im = 0`. -/
theorem nonvanishing_region_of_im_ne_zero_or_mult_two {N : ℕ} [NeZero N] (hN : Squarefree N)
    {k : ℤ} (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {s : ℂ}
    (hcase : s.im ≠ 0 ∨ 2 ≤ (f.symmPowerLData 1).completedZeroMult s)
    (hs : 1 - 1 / ((if 1 ≤ |s.im| then (16.7053 : ℝ)
        else if smallTGamma / Real.log ((k : ℝ) * (N : ℝ)) < |s.im| then 16.9309
        else 16.7053) * Real.log ((k : ℝ) * (N : ℝ) * max 1 |s.im|)) ≤ s.re) :
    lFunction (f.symmPowerLData 1) s ≠ 0 := by
  refine nonvanishing_region_unconditional hN hk hkeven f hχ ?_
  simpa only [eq_true hcase, ite_true] using hs

/-- Joint non-vacuity witness: `TauCeti.discriminantNewform` satisfies all standing hypotheses of
Theorem 1.1 (`Squarefree 1`, `0 < 12`, `Even 12`, `χ = 1`). -/
theorem discriminantNewform_satisfies_main_thm_hypotheses :
    Squarefree (1 : ℕ) ∧ (0 : ℤ) < 12 ∧ Even (12 : ℤ) ∧ TauCeti.discriminantNewform.χ = 1 :=
  ⟨squarefree_one, by norm_num, ⟨6, by norm_num⟩, TauCeti.discriminantNewform_χ⟩

/-- Concrete instantiation of the unconditional zero-free region to the Ramanujan
`Δ`-function (`TauCeti.discriminantNewform`). -/
theorem discriminantNewform_zero_free {s : ℂ}
    (hs : 1 - 1 / ((if 1 ≤ |s.im| then (16.7053 : ℝ)
        else if smallTGamma / Real.log ((12 : ℝ) * (1 : ℝ)) < |s.im| then 16.9309
        else if s.im ≠ 0 ∨
            2 ≤ (TauCeti.discriminantNewform.symmPowerLData 1).completedZeroMult s then
          16.7053
        else 69.32) * Real.log ((12 : ℝ) * (1 : ℝ) * max 1 |s.im|)) ≤ s.re) :
    lFunction (TauCeti.discriminantNewform.symmPowerLData 1) s ≠ 0 :=
  nonvanishing_region_unconditional squarefree_one (by norm_num) ⟨6, by norm_num⟩
    TauCeti.discriminantNewform TauCeti.discriminantNewform_χ (by simpa using hs)

end Papers.arxiv_2509_20873
