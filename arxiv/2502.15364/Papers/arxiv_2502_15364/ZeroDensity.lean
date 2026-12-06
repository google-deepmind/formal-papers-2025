module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoonbok Lee, Łukasz Pańkowski,
   "Universality of the zeta function in short intervals", arXiv:2502.15364 (v1),
   https://arxiv.org/abs/2502.15364, DOI: https://doi.org/10.1007/s11139-025-01144-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15364.ZeroDensityLocal
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Ingham–Titchmarsh Zero-Density Estimate for the Riemann Zeta Function

Unconditional zero-density bound $N(\sigma, T) \le C\, T^{3/2 - \sigma} (\log T)^5$
($1/2 \le \sigma \le 1$, $T \ge 2$) for `RiemannZeta.zetaZeroCount` and `zetaZeroCountUpper`
(`arXiv:2502.15364v1`, Section 1, `\eqref{eqn:zerodensity}`, lines 95–99).

Main results: `exists_zetaZeroCount_le_titchmarsh`, `exists_zetaZeroCountUpper_le`. Errata: None.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric RiemannZeta
open scoped Topology Interval

namespace Papers.arxiv_2502_15364

/-! ### Littlewood's Rectangle Argument and Titchmarsh's Zero-Density Theorem -/

private lemma littlewood_rect_left_int_le {T σ σ₀ T₁ T₂ ε C_S : ℝ}
    (hT : Real.exp 34 ≤ T)
    (hσ_sub : σ - σ₀ ≤ 1 / Real.log T) (hσ₀_hi : σ₀ < 1) (hσ₀_half : 1 / 2 ≤ σ₀)
    (hT10 : 10 ≤ T₁) (hT12 : T₁ ≤ T₂) (hT2_T : T₂ ≤ T)
    (hε_pos : 0 < ε) (hC_S : 0 < C_S)
    (hS : ∀ (T σ : ℝ), Real.exp 10 ≤ T → 1 / 2 ≤ σ → σ ≤ 3 / 2 →
      ∫ t : ℝ in (10 : ℝ)..T,
        ‖mollifiedPsi (Nat.floor (T ^ (1 / 2 : ℝ))) ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C_S * T ^ (3 / 2 - σ) * (Real.log T) ^ 4)
    {Z_rect : Finset ℂ} (hZrect_re : ∀ ρ ∈ Z_rect, σ₀ < ρ.re)
    {F_B L_B : ℂ → ℂ}
    (hLB_d : DifferentiableOn ℂ L_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hLB_eq : Set.EqOn (Complex.exp ∘ L_B) F_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hFB_prod_eq : ∀ z ∈ {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε},
      F_B z * (∏ ρ ∈ Z_rect,
          (z - ρ) ^ analyticOrderNatAt (littlewoodFn (Nat.floor (T ^ (1 / 2 : ℝ)))) ρ) =
        (∏ ρ ∈ Z_rect, (z - (((2 * σ₀ - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I)) ^
          analyticOrderNatAt (littlewoodFn (Nat.floor (T ^ (1 / 2 : ℝ)))) ρ) *
          littlewoodFn (Nat.floor (T ^ (1 / 2 : ℝ))) z) :
    ∫ y : ℝ in T₁..T₂, (L_B ((σ₀ : ℂ) + (y : ℂ) * I)).re ≤
      6 * C_S * T ^ (3 / 2 - σ) * (Real.log T) ^ 4 := by
  set X : ℕ := Nat.floor (T ^ (1 / 2 : ℝ))
  set m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt (littlewoodFn X) ρ
  let pt : ℝ → ℝ → ℂ := fun x y ↦ (x : ℂ) + (y : ℂ) * I
  let refl : ℂ → ℂ := fun ρ ↦ ((2 * σ₀ - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I
  set V_R : Set ℂ := {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε}
  have hT35 : (35 : ℝ) ≤ T := by linarith [Real.add_one_le_exp 34]
  have hT_pos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hVR_pt {y : ℝ} (hy1 : T₁ ≤ y) (hy2 : y ≤ T₂) : pt σ₀ y ∈ V_R := by
    simp only [V_R, Set.mem_ofPred_eq, pt, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hpt_le (y : ℝ) (hy : y ∈ Set.Icc T₁ T₂) :
      (L_B (pt σ₀ y)).re ≤ 2 * ‖mollifiedPsi X (pt σ₀ y)‖ ^ 2 := by
    have hz_VR := hVR_pt hy.1 hy.2
    have hLre : (L_B (pt σ₀ y)).re = Real.log ‖F_B (pt σ₀ y)‖ := by
      rw [← Real.log_exp (L_B (pt σ₀ y)).re, ← Complex.norm_exp,
        show Complex.exp (L_B (pt σ₀ y)) = F_B (pt σ₀ y) from hLB_eq hz_VR]
    have hprod_eq : ∏ ρ ∈ Z_rect, ‖pt σ₀ y - ρ‖ ^ m ρ =
        ∏ ρ ∈ Z_rect, ‖pt σ₀ y - refl ρ‖ ^ m ρ :=
      Finset.prod_congr rfl fun ρ _ ↦ by
        congr 1; rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
          Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp [pt, refl]; ring
    have hprod_ne : (∏ ρ ∈ Z_rect, ‖pt σ₀ y - ρ‖ ^ m ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
        fun h ↦ by have := congrArg Complex.re h; simp [pt] at this; linarith [hZrect_re ρ hρ]))
    have hnorm_eq : ‖F_B (pt σ₀ y)‖ = ‖littlewoodFn X (pt σ₀ y)‖ := by
      have hn := congrArg norm (hFB_prod_eq (pt σ₀ y) hz_VR)
      simp only [norm_mul, norm_prod, norm_pow] at hn
      change ‖F_B (pt σ₀ y)‖ * ∏ ρ ∈ Z_rect, ‖pt σ₀ y - ρ‖ ^ m ρ =
        (∏ ρ ∈ Z_rect, ‖pt σ₀ y - refl ρ‖ ^ m ρ) * ‖littlewoodFn X (pt σ₀ y)‖ at hn
      rw [← hprod_eq, mul_comm _ ‖littlewoodFn X (pt σ₀ y)‖] at hn
      exact mul_right_cancel₀ hprod_ne hn
    rw [hLre, hnorm_eq]
    exact log_norm_littlewoodFn_le_two_mul_norm_sq_mollifiedPsi X (by simp [pt]; linarith [hy.1])
  have hcont_pt : Continuous (fun y : ℝ ↦ pt σ₀ y) := by dsimp only [pt]; fun_prop
  have hint_L : IntervalIntegrable (fun y : ℝ ↦ (L_B (pt σ₀ y)).re) volume T₁ T₂ :=
    (Complex.continuous_re.comp_continuousOn (hLB_d.continuousOn.comp hcont_pt.continuousOn
      fun y hy ↦ hVR_pt ((Set.uIcc_of_le hT12) ▸ hy).1
        ((Set.uIcc_of_le hT12) ▸ hy).2)).intervalIntegrable
  have hcont_ψ : Continuous fun y : ℝ ↦ ‖mollifiedPsi X (pt σ₀ y)‖ ^ 2 :=
    (continuous_iff_continuousAt.mpr fun y ↦ (analyticAt_mollifiedPsi X fun h ↦ by
      have := congrArg Complex.re h; simp [pt] at this; linarith).continuousAt.comp
      hcont_pt.continuousAt).norm.pow 2
  have h1 := intervalIntegral.integral_mono_on hT12 hint_L
    ((hcont_ψ.const_mul 2).intervalIntegrable T₁ T₂) fun y hy ↦ hpt_le y hy
  rw [intervalIntegral.integral_const_mul] at h1
  have hsub_int :
      ∫ y : ℝ in T₁..T₂, ‖mollifiedPsi X (pt σ₀ y)‖ ^ 2 ≤
        ∫ t : ℝ in (10 : ℝ)..T, ‖mollifiedPsi X (pt σ₀ t)‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hT10 hT12 hT2_T
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (hcont_ψ.intervalIntegrable _ _)
  have hS_app := hS T σ₀ (le_trans (Real.exp_le_exp.mpr (by norm_num)) hT)
    hσ₀_half (by linarith)
  have hT_rpow_le : T ^ (3 / 2 - σ₀) ≤ 3 * T ^ (3 / 2 - σ) := by
    have hsplit : T ^ (3 / 2 - σ₀) = T ^ (3 / 2 - σ) * T ^ (σ - σ₀) := by
      rw [← Real.rpow_add hT_pos]; congr 1; ring
    have hdiff_le : T ^ (σ - σ₀) ≤ 3 := by
      have h1' : T ^ (σ - σ₀) ≤ T ^ (1 / Real.log T) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T) hσ_sub
      have h2' : T ^ (1 / Real.log T) = Real.exp 1 := by
        rw [Real.rpow_def_of_pos hT_pos, mul_one_div, div_self hlogT_pos.ne']
      linarith [h1', h2', Real.exp_one_lt_d9]
    rw [hsplit, mul_comm]; exact mul_le_mul_of_nonneg_right hdiff_le (by positivity)
  have h2 : ∫ y : ℝ in T₁..T₂, (L_B (pt σ₀ y)).re ≤
      2 * (C_S * T ^ (3 / 2 - σ₀) * (Real.log T) ^ 4) :=
    h1.trans (mul_le_mul_of_nonneg_left (hsub_int.trans hS_app) (by norm_num))
  have h3 : 2 * (C_S * T ^ (3 / 2 - σ₀) * (Real.log T) ^ 4) ≤
      6 * C_S * T ^ (3 / 2 - σ) * (Real.log T) ^ 4 := by
    calc 2 * (C_S * T ^ (3 / 2 - σ₀) * (Real.log T) ^ 4)
        = (2 * C_S * (Real.log T) ^ 4) * T ^ (3 / 2 - σ₀) := by ring
      _ ≤ (2 * C_S * (Real.log T) ^ 4) * (3 * T ^ (3 / 2 - σ)) :=
          mul_le_mul_of_nonneg_left hT_rpow_le (by positivity)
      _ = 6 * C_S * T ^ (3 / 2 - σ) * (Real.log T) ^ 4 := by ring
  exact h2.trans h3

private lemma littlewood_rect_right_int_ge {T σ σ₀ T₁ T₂ δ ε : ℝ} {X : ℕ}
    (hT : Real.exp 34 ≤ T) (hσ_hi : σ ≤ 1) (hσ₀_lo : 1 / 2 < σ₀) (hσ₀_hi : σ₀ < 1)
    (hT₁_lo : 10 < T₁) (hT₁_hi : T₁ < 11) (hT₂_lo : T - 1 / 2 < T₂) (hT₂_hi : T₂ < T)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) (hε_pos : 0 < ε) (hX_ge : 2560000 ≤ X)
    (hX_half : T ^ (1 / 2 : ℝ) / 2 ≤ (X : ℝ))
    {Z_rect Z_sub : Finset ℂ} (hZsub_sub : Z_sub ⊆ Z_rect)
    (hZrect_mem : ∀ ρ ∈ Z_rect, σ₀ < ρ.re ∧ ρ.re < 2 ∧ T₁ < ρ.im ∧ ρ.im < T₂)
    (hZsub_re : ∀ ρ ∈ Z_sub, σ₀ + δ / 2 ≤ ρ.re)
    (hZrect_refl : ∀ ρ ∈ Z_rect, (2 * σ₀ - ρ.re : ℝ) < 2)
    {F_B L_B : ℂ → ℂ}
    (hFB_ne : ∀ z ∈ {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε},
      F_B z ≠ 0)
    (hLB_eq : Set.EqOn (Complex.exp ∘ L_B) F_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hFB_prod_eq : ∀ z ∈ {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε},
      F_B z * (∏ ρ ∈ Z_rect, (z - ρ) ^ analyticOrderNatAt (littlewoodFn X) ρ) =
        (∏ ρ ∈ Z_rect, (z - (((2 * σ₀ - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I)) ^
          analyticOrderNatAt (littlewoodFn X) ρ) * littlewoodFn X z) :
    (δ / 8) * ((∑ ρ ∈ Z_sub, analyticOrderNatAt (littlewoodFn X) ρ : ℕ) : ℝ) -
        640000 * T ^ (3 / 2 - σ) ≤
      ∫ y : ℝ in T₁..T₂, (L_B ((2 : ℂ) + (y : ℂ) * I)).re := by
  let pt : ℝ → ℝ → ℂ := fun x y ↦ (x : ℂ) + (y : ℂ) * I
  set m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt (littlewoodFn X) ρ
  let refl : ℂ → ℂ := fun ρ ↦ ((2 * σ₀ - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I
  set V_R : Set ℂ := {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε}
  have hT35 : (35 : ℝ) ≤ T := by linarith [Real.add_one_le_exp 34]
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 34) hT
  have hT12 : T₁ ≤ T₂ := by linarith
  have hVR_pt {y : ℝ} (hy1 : T₁ ≤ y) (hy2 : y ≤ T₂) : pt 2 y ∈ V_R := by
    simp only [V_R, Set.mem_ofPred_eq, pt, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨by linarith, by norm_num, by linarith, by linarith⟩
  have hLre z (hz : z ∈ V_R) : (L_B z).re = Real.log ‖F_B z‖ := by
    rw [← Real.log_exp (L_B z).re, ← Complex.norm_exp,
      show Complex.exp (L_B z) = F_B z from hLB_eq hz]
  have hpt2_lo (y : ℝ) := (norm_littlewoodFn_sub_one_le hX_ge (by simp [pt] : 2 ≤ (pt 2 y).re)).2.1
  let bl_r : ℝ → ℂ → ℝ := fun y ρ ↦ Real.log (‖pt 2 y - refl ρ‖ / ‖pt 2 y - ρ‖)
  have hne1 y ρ (hρ : ρ ∈ Z_rect) : ‖pt 2 y - ρ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr
    fun h ↦ by have := congrArg Complex.re h; simp [pt] at this; linarith [(hZrect_mem ρ hρ).2.1])
  have hne2 y ρ (hρ : ρ ∈ Z_rect) : ‖pt 2 y - refl ρ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr
    fun h ↦ by have := congrArg Complex.re h; simp [pt, refl] at this; linarith [hZrect_refl ρ hρ])
  have hpt_eq (y : ℝ) (hy : y ∈ Set.Icc T₁ T₂) : (L_B (pt 2 y)).re =
      Real.log ‖littlewoodFn X (pt 2 y)‖ + ∑ ρ ∈ Z_rect, (m ρ : ℝ) * bl_r y ρ := by
    have hz_VR := hVR_pt hy.1 hy.2
    have hlog_eq := congrArg Real.log (by
      simpa only [norm_mul, norm_prod, norm_pow] using congrArg norm (hFB_prod_eq _ hz_VR))
    rw [Real.log_mul (norm_pos_iff.mpr (hFB_ne _ hz_VR)).ne' (Finset.prod_ne_zero_iff.mpr
        fun ρ hρ ↦ pow_ne_zero _ (hne1 y ρ hρ)),
      Real.log_mul (Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (hne2 y ρ hρ))
        (lt_of_lt_of_le (by norm_num) (hpt2_lo y)).ne',
      Real.log_prod (fun ρ hρ ↦ pow_ne_zero _ (hne1 y ρ hρ)),
      Real.log_prod (fun ρ hρ ↦ pow_ne_zero _ (hne2 y ρ hρ)), ← hLre _ hz_VR] at hlog_eq
    simp_rw [Real.log_pow] at hlog_eq
    rw [show (L_B (pt 2 y)).re = Real.log ‖littlewoodFn X (pt 2 y)‖ +
      ((∑ ρ ∈ Z_rect, (m ρ : ℝ) * Real.log ‖pt 2 y - refl ρ‖) -
        ∑ ρ ∈ Z_rect, (m ρ : ℝ) * Real.log ‖pt 2 y - ρ‖) by linarith, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun ρ hρ ↦ ?_; dsimp only [bl_r]
    rw [Real.log_div (hne2 y ρ hρ) (hne1 y ρ hρ)]; ring
  have hcont_pt : Continuous (fun y : ℝ ↦ pt 2 y) := by dsimp only [pt]; fun_prop
  have hcont_logf : Continuous fun y : ℝ ↦ Real.log ‖littlewoodFn X (pt 2 y)‖ :=
    Continuous.log (continuous_iff_continuousAt.mpr fun y ↦ (analyticAt_littlewoodFn X fun h ↦ by
      have := congrArg Complex.re h; simp [pt] at this).continuousAt.comp
        hcont_pt.continuousAt).norm
      fun y ↦ (lt_of_lt_of_le (by norm_num) (hpt2_lo y)).ne'
  have hlogf_int :
      -640000 * T ^ (3 / 2 - σ) ≤ ∫ y : ℝ in T₁..T₂, Real.log ‖littlewoodFn X (pt 2 y)‖ := by
    have hpt (y : ℝ) : |Real.log ‖littlewoodFn X (pt 2 y)‖| ≤ 640000 / T ^ (1 / 2 : ℝ) :=
      ((norm_littlewoodFn_sub_one_le hX_ge (by simp [pt] : (2 : ℝ) ≤ (pt 2 y).re)).2.2.2).trans
        ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hX_half).trans_eq
          (by rw [div_div_eq_mul_div]; ring))
    have hTpow_half := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T)
      (by linarith : 1 / 2 ≤ 3 / 2 - σ)
    have habs_int :
        |∫ y : ℝ in T₁..T₂, Real.log ‖littlewoodFn X (pt 2 y)‖| ≤ 640000 * T ^ (3 / 2 - σ) := by
      refine ((intervalIntegral.abs_integral_le_integral_abs hT12).trans
        (intervalIntegral.integral_mono_on hT12 (hcont_logf.abs.intervalIntegrable T₁ T₂)
          (continuous_const.intervalIntegrable T₁ T₂) (fun y _ ↦ hpt y))).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen := mul_le_mul_of_nonneg_right (by linarith : T₂ - T₁ ≤ T)
        (by positivity : 0 ≤ 640000 / T ^ (1 / 2 : ℝ))
      have hT_eq : T * (640000 / T ^ (1 / 2 : ℝ)) = 640000 * T ^ (1 / 2 : ℝ) := by
        rw [← mul_div_assoc, mul_comm T 640000, mul_div_assoc]; congr 1
        nth_rw 1 [← Real.rpow_one T]; rw [← Real.rpow_sub hT_pos]; norm_num
      rw [hT_eq] at hlen; exact hlen.trans (by gcongr)
    linarith [(abs_le.mp habs_int).1]
  have hcont_b (ρ : ℂ) (hρ : ρ ∈ Z_rect) : Continuous fun y : ℝ ↦ bl_r y ρ := Continuous.log
    (Continuous.div (by dsimp only [pt, refl]; fun_prop) (by dsimp only [pt]; fun_prop)
      fun y ↦ hne1 y ρ hρ)
    fun y ↦ (div_pos (lt_of_le_of_ne (norm_nonneg _) (hne2 y ρ hρ).symm)
      (lt_of_le_of_ne (norm_nonneg _) (hne1 y ρ hρ).symm)).ne'
  have hbl_nn (ρ : ℂ) (hρ : ρ ∈ Z_rect) (y : ℝ) : 0 ≤ bl_r y ρ := by
    obtain ⟨hρ1, hρ2, _, _⟩ := hZrect_mem ρ hρ
    set a : ℝ := 2 - ρ.re; set b : ℝ := 2 - 2 * σ₀ + ρ.re
    have hsq1 : ‖pt 2 y - ρ‖ ^ 2 = a ^ 2 + (y - ρ.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [pt, a]; ring
    have hsq2 : ‖pt 2 y - refl ρ‖ ^ 2 = b ^ 2 + (y - ρ.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [pt, refl, b]; ring
    have hdiff_sq : 0 ≤ ‖pt 2 y - refl ρ‖ ^ 2 - ‖pt 2 y - ρ‖ ^ 2 := by
      rw [hsq1, hsq2, show b ^ 2 + (y - ρ.im) ^ 2 - (a ^ 2 + (y - ρ.im) ^ 2) =
        (b - a) * (b + a) by ring]; dsimp only [a, b]; nlinarith
    have hnorm_pos : 0 < ‖pt 2 y - ρ‖ := lt_of_le_of_ne (norm_nonneg _) (hne1 y ρ hρ).symm
    exact Real.log_nonneg ((one_le_div hnorm_pos).mpr
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)))
  have hblaschke_nn (ρ : ℂ) (hρ : ρ ∈ Z_rect) : 0 ≤ ∫ y : ℝ in T₁..T₂, bl_r y ρ :=
    intervalIntegral.integral_nonneg hT12 fun y _ ↦ hbl_nn ρ hρ y
  have hblaschke_int (ρ : ℂ) (hρ : ρ ∈ Z_sub) : δ / 8 ≤ ∫ y : ℝ in T₁..T₂, bl_r y ρ := by
    obtain ⟨_, hρ2, hρ_im1, hρ_im2⟩ := hZrect_mem ρ (hZsub_sub hρ)
    dsimp only [bl_r, pt, refl]; simp only [Complex.ofReal_ofNat]
    exact blaschke_rect_integral_ge hσ₀_lo hσ₀_hi (hZsub_re ρ hρ) hρ2 hδ_pos hδ_le1 hT₁_hi
      (by linarith) hρ_im1 hρ_im2
  have hint_b (ρ : ℂ) (hρ : ρ ∈ Z_rect) :
      IntervalIntegrable (fun y : ℝ ↦ (m ρ : ℝ) * bl_r y ρ) volume T₁ T₂ :=
    ((hcont_b ρ hρ).const_mul (m ρ : ℝ)).intervalIntegrable T₁ T₂
  have hsum_int : IntervalIntegrable
      (fun y : ℝ ↦ ∑ ρ ∈ Z_rect, (m ρ : ℝ) * bl_r y ρ) volume T₁ T₂ := by
    rw [show (fun y : ℝ ↦ ∑ ρ ∈ Z_rect, (m ρ : ℝ) * bl_r y ρ) =
        ∑ ρ ∈ Z_rect, fun y : ℝ ↦ (m ρ : ℝ) * bl_r y ρ by ext y; simp]
    exact IntervalIntegrable.sum Z_rect hint_b
  change (δ / 8) * ((∑ ρ ∈ Z_sub, m ρ : ℕ) : ℝ) - 640000 * T ^ (3 / 2 - σ) ≤
    ∫ y : ℝ in T₁..T₂, (L_B (pt 2 y)).re
  rw [intervalIntegral.integral_congr (fun y hy ↦ hpt_eq y ((Set.uIcc_of_le hT12) ▸ hy)),
    intervalIntegral.integral_add (hcont_logf.intervalIntegrable T₁ T₂) hsum_int,
    intervalIntegral.integral_finsetSum hint_b]
  simp only [intervalIntegral.integral_const_mul]
  have hsum_lo : (δ / 8) * ((∑ ρ ∈ Z_sub, m ρ : ℕ) : ℝ) ≤
      ∑ ρ ∈ Z_rect, (m ρ : ℝ) * ∫ y : ℝ in T₁..T₂, bl_r y ρ := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine (Finset.sum_le_sum fun ρ hρ ↦ (mul_comm (δ / 8) (m ρ : ℝ)).le.trans
      (mul_le_mul_of_nonneg_left (hblaschke_int ρ hρ) (Nat.cast_nonneg (m ρ)))).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hZsub_sub fun ρ hρ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hblaschke_nn ρ hρ)
  linarith

private lemma log_re_add_im_sub_im_abs_le_of_pos {a b Δ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hΔ : Δ ≠ 0) :
    |(Complex.log ((b : ℂ) + (Δ : ℂ) * I) - Complex.log ((a : ℂ) + (Δ : ℂ) * I)).im| ≤
      (b - a) / |Δ| := by
  have hslit : ∀ u : ℝ, a ≤ u → (u : ℂ) + (Δ : ℂ) * I ∈ Complex.slitPlane := fun u hu ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ Complex.log ((x : ℂ) + (Δ : ℂ) * I))
      (((u : ℂ) + (Δ : ℂ) * I)⁻¹) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu
    have hd := (Complex.hasDerivAt_log (hslit u hu.1)).scomp u
      ((Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((Δ : ℂ) * I))
    dsimp only [Function.comp_def] at hd; simpa using hd
  have hcont : ContinuousOn (fun u : ℝ ↦ ((u : ℂ) + (Δ : ℂ) * I)⁻¹) (Set.uIcc a b) := fun u hu ↦
    ((Complex.continuous_ofReal.add continuous_const).continuousAt.inv₀
      (Complex.slitPlane_ne_zero (hslit u ((Set.uIcc_of_le hab) ▸ hu).1))).continuousWithinAt
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  refine (Complex.abs_im_le_norm _).trans
    ((intervalIntegral.norm_integral_le_integral_norm hab).trans
      ((intervalIntegral.integral_mono_on hab hcont.intervalIntegrable.norm
        (continuous_const.intervalIntegrable _ _) fun u hu ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv])))
  rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr (Complex.slitPlane_ne_zero
    (hslit u (by linarith [hu.1])))) (abs_pos.mpr hΔ)]
  simpa using Complex.abs_im_le_norm ((u : ℂ) + (Δ : ℂ) * I)

private lemma littlewood_rect_vert_diff_abs_le {X : ℕ} (hX_ge : 2560000 ≤ X)
    {T σ₀ T₁ T₂ ε C_J : ℝ} (hT : Real.exp 34 ≤ T) (hXT : (X : ℝ) ≤ T)
    (hσ₀_lo : 1 / 2 < σ₀) (hσ₀_hi : σ₀ < 1) (hT₁_lo : 10 < T₁) (hT₁_hi : T₁ < 11)
    (hT₂_lo : T - 1 / 2 < T₂) (hT₂_hi : T₂ < T) (hε_pos : 0 < ε) (hC_J : 0 < C_J)
    (hJ : ∀ (T : ℝ) (X : ℕ) (t₀ : ℝ), Real.exp 34 ≤ T → 2560000 ≤ X → (X : ℝ) ≤ T →
      10 ≤ t₀ → t₀ ≤ T + 1 → let c : ℂ := (2 : ℂ) + (t₀ : ℂ) * I
      ∀ (Z_loc : Finset ℂ), (∀ z ∈ Z_loc, z ∈ closedBall c (7 / 4) ∧ littlewoodFn X z = 0) →
        (∀ z ∈ closedBall c (7 / 4), littlewoodFn X z = 0 → z ∈ Z_loc) →
        ((∑ z ∈ Z_loc, analyticOrderNatAt (littlewoodFn X) z : ℕ) : ℝ) ≤ C_J * Real.log T ∧
        ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q (ball c (7 / 4)) ∧ (∀ z ∈ ball c (7 / 4), q z ≠ 0) ∧
          (∀ z ∈ ball c (7 / 4), littlewoodFn X z =
            (∏ w ∈ Z_loc, (z - w) ^ analyticOrderNatAt (littlewoodFn X) w) * q z) ∧
          (∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
            ‖logDeriv q ((u : ℂ) + (t₀ : ℂ) * I)‖ ≤ C_J * Real.log T))
    {Z_K Z_R Z_rect : Finset ℂ}
    (hZK_mem : ∀ z ∈ Z_K, littlewoodFn X z = 0 ∧ 1 / 2 ≤ z.re ∧ z.re ≤ 2 ∧
      9 + 1 / 8 ≤ z.im ∧ z.im ≤ T + 2)
    (hZR_mem : ∀ z ∈ Z_R, z ∈ Z_K ∧ σ₀ < z.re ∧ 9 + 1 / 4 < z.im ∧ z.im ≤ T)
    (hZrect_sub : Z_rect ⊆ Z_R)
    (hZrect_re : ∀ ρ ∈ Z_rect, ρ.re < 2 ∧ (2 * σ₀ - ρ.re : ℝ) < 2)
    {F_B L_B : ℂ → ℂ}
    (hFB_an : AnalyticOnNhd ℂ F_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hFB_ne : ∀ z ∈ {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε},
      F_B z ≠ 0)
    (hLB_d : DifferentiableOn ℂ L_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hLB_eq : Set.EqOn (Complex.exp ∘ L_B) F_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hFB_prod_eq : ∀ z ∈ {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε},
      F_B z * (∏ ρ ∈ Z_rect, (z - ρ) ^ analyticOrderNatAt (littlewoodFn X) ρ) =
        (∏ ρ ∈ Z_rect, (z - (((2 * σ₀ - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I)) ^
          analyticOrderNatAt (littlewoodFn X) ρ) * littlewoodFn X z) :
    |(L_B ((2 : ℂ) + (T₁ : ℂ) * I) - L_B ((2 : ℂ) + (T₂ : ℂ) * I)).im| ≤
      2 * π + 128 * C_J * (Real.log T) ^ 2 := by
  let pt : ℝ → ℝ → ℂ := fun x y ↦ (x : ℂ) + (y : ℂ) * I
  set m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt (littlewoodFn X) ρ
  let refl : ℂ → ℂ := fun ρ ↦ ((2 * σ₀ - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I
  set V_R : Set ℂ := {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε}
  have hVR_open : IsOpen V_R :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 34) hT
  have hlogT : 34 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 34) hT
  have hT35 : (35 : ℝ) ≤ T := by linarith [Real.add_one_le_exp 34]
  have hT12 : T₁ ≤ T₂ := by linarith
  have hpt2_lo (y : ℝ) := (norm_littlewoodFn_sub_one_le hX_ge (by simp [pt] : 2 ≤ (pt 2 y).re)).2.1
  have hpt2_ne0 (y : ℝ) : littlewoodFn X (pt 2 y) ≠ 0 := norm_pos_iff.mp (by linarith [hpt2_lo y])
  have hpt2_ne y (w : ℂ) (hw : w.re < 2) (h : pt 2 y = w) : False := by
    have := congrArg Complex.re h; simp [pt] at this; linarith
  have hpt2_VR (y : ℝ) (hy : y ∈ Set.uIcc T₁ T₂) : pt 2 y ∈ V_R := by
    have hy' := (Set.uIcc_of_le hT12) ▸ hy
    simp only [V_R, Set.mem_ofPred_eq, pt, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨by linarith, by norm_num, by linarith [hy'.1], by linarith [hy'.2]⟩
  have hderiv_y (y : ℝ) (hy : y ∈ Set.uIcc T₁ T₂) :=
    hasDerivAt_exp_comp_vert hVR_open hLB_d hLB_eq (hpt2_VR y hy)
  have ha_pt2 (y : ℝ) : AnalyticAt ℂ (littlewoodFn X) (pt 2 y) :=
    analyticAt_littlewoodFn X fun h ↦ by have := congrArg Complex.re h; simp [pt] at this
  have hlogDeriv_y (y : ℝ) (hy : y ∈ Set.uIcc T₁ T₂) :
      logDeriv F_B (pt 2 y) = logDeriv (littlewoodFn X) (pt 2 y) +
        (∑ ρ ∈ Z_rect, logDeriv (fun w ↦ (w - refl ρ) ^ m ρ) (pt 2 y)) -
        ∑ ρ ∈ Z_rect, logDeriv (fun w ↦ (w - ρ) ^ m ρ) (pt 2 y) := by
    have hz_VR := hpt2_VR y hy
    refine logDeriv_mul_prod_eq (g := refl) (m := m) (hFB_ne _ hz_VR) (hpt2_ne0 y)
      (hFB_an _ hz_VR).differentiableAt (ha_pt2 y).differentiableAt
      (fun ρ hρ ↦ hpt2_ne y ρ (hZrect_re ρ hρ).1)
      (fun ρ hρ ↦ hpt2_ne y (refl ρ) (by simpa [refl] using (hZrect_re ρ hρ).2)) ?_
    filter_upwards [hVR_open.mem_nhds hz_VR] with w hw using hFB_prod_eq w hw
  have hcont_pt : Continuous (fun y : ℝ ↦ pt 2 y) := by dsimp only [pt]; fun_prop
  have hint_f : IntervalIntegrable
      (fun y : ℝ ↦ logDeriv (littlewoodFn X) (pt 2 y) * I) volume T₁ T₂ :=
    (Continuous.mul (continuous_iff_continuousAt.mpr fun y ↦
      ((ha_pt2 y).deriv.div (ha_pt2 y) (hpt2_ne0 y)).continuousAt.comp_of_eq
        hcont_pt.continuousAt rfl) continuous_const).intervalIntegrable _ _
  have hint_term (ρ : ℂ) (hρ : ρ ∈ Z_rect) : IntervalIntegrable
      (fun y : ℝ ↦ logDeriv (fun w : ℂ ↦ (w - refl ρ) ^ m ρ) (pt 2 y) * I -
        logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) (pt 2 y) * I) volume T₁ T₂ := by
    dsimp only [pt]; simp only [Complex.ofReal_ofNat]
    exact (intervalIntegrable_logDeriv_pow_sub_vert T₁ T₂ (refl ρ)
      (by simpa [refl] using (hZrect_re ρ hρ).2) (m ρ)).sub
      (intervalIntegrable_logDeriv_pow_sub_vert T₁ T₂ ρ (hZrect_re ρ hρ).1 (m ρ))
  have hint_sum : IntervalIntegrable (fun y : ℝ ↦ ∑ ρ ∈ Z_rect,
      (logDeriv (fun w : ℂ ↦ (w - refl ρ) ^ m ρ) (pt 2 y) * I -
        logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) (pt 2 y) * I)) volume T₁ T₂ := by
    rw [show (fun y : ℝ ↦ ∑ ρ ∈ Z_rect, (logDeriv (fun w : ℂ ↦ (w - refl ρ) ^ m ρ) (pt 2 y) * I -
        logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) (pt 2 y) * I)) =
        ∑ ρ ∈ Z_rect, fun y : ℝ ↦ logDeriv (fun w : ℂ ↦ (w - refl ρ) ^ m ρ) (pt 2 y) * I -
          logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) (pt 2 y) * I by ext y; simp]
    exact IntervalIntegrable.sum Z_rect hint_term
  let blIm t₀ ρ := (Complex.log (pt 2 t₀ - refl ρ) - Complex.log (pt 2 t₀ - ρ)).im
  have htot_ftc : (L_B (pt 2 T₂) - L_B (pt 2 T₁)).im =
      (∫ y : ℝ in T₁..T₂, logDeriv (littlewoodFn X) (pt 2 y) * I).im +
        ∑ ρ ∈ Z_rect, (m ρ : ℝ) * (blIm T₂ ρ - blIm T₁ ρ) := by
    have hFB_ld_cont :
        ContinuousOn (fun y : ℝ ↦ logDeriv F_B (pt 2 y) * I) (Set.uIcc T₁ T₂) := fun y hy ↦ by
      have hz_VR := hpt2_VR y hy
      have hda := hFB_an _ hz_VR
      exact (((hda.deriv.div hda (hFB_ne _ hz_VR)).continuousAt.comp_of_eq
        hcont_pt.continuousAt rfl).mul continuousAt_const).continuousWithinAt
    have hftc : L_B (pt 2 T₂) - L_B (pt 2 T₁) = ∫ y : ℝ in T₁..T₂, logDeriv F_B (pt 2 y) * I :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_y
        hFB_ld_cont.intervalIntegrable).symm
    have hcongr : ∫ y : ℝ in T₁..T₂, logDeriv F_B (pt 2 y) * I =
        ∫ y : ℝ in T₁..T₂, (logDeriv (littlewoodFn X) (pt 2 y) * I +
          ∑ ρ ∈ Z_rect, (logDeriv (fun w : ℂ ↦ (w - refl ρ) ^ m ρ) (pt 2 y) * I -
            logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) (pt 2 y) * I)) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [hlogDeriv_y y hy, sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul,
          add_sub_assoc, ← Finset.sum_sub_distrib]
    have hdecomp : ∫ y : ℝ in T₁..T₂, logDeriv F_B (pt 2 y) * I =
        (∫ y : ℝ in T₁..T₂, logDeriv (littlewoodFn X) (pt 2 y) * I) +
        ∑ ρ ∈ Z_rect, ((∫ y : ℝ in T₁..T₂,
          logDeriv (fun w : ℂ ↦ (w - refl ρ) ^ m ρ) (pt 2 y) * I) -
          ∫ y : ℝ in T₁..T₂, logDeriv (fun w : ℂ ↦ (w - ρ) ^ m ρ) (pt 2 y) * I) := by
      rw [hcongr, intervalIntegral.integral_add hint_f hint_sum,
        intervalIntegral.integral_finsetSum hint_term]
      congr 1; refine Finset.sum_congr rfl fun ρ hρ ↦ by
        dsimp only [pt]; simp only [Complex.ofReal_ofNat]
        exact intervalIntegral.integral_sub
          (intervalIntegrable_logDeriv_pow_sub_vert T₁ T₂ (refl ρ)
            (by simpa [refl] using (hZrect_re ρ hρ).2) (m ρ))
          (intervalIntegrable_logDeriv_pow_sub_vert T₁ T₂ ρ (hZrect_re ρ hρ).1 (m ρ))
    rw [hftc, hdecomp]; simp only [add_im, Complex.im_sum]; congr 1
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    dsimp only [pt]; simp only [Complex.ofReal_ofNat]
    rw [integral_logDeriv_pow_sub_vert T₁ T₂ (refl ρ) (by simpa [refl] using (hZrect_re ρ hρ).2)
        (m ρ),
      integral_logDeriv_pow_sub_vert T₁ T₂ ρ (hZrect_re ρ hρ).1 (m ρ), ← mul_sub]
    have him : ((m ρ : ℂ) * ((Complex.log ((2 : ℂ) + (T₂ : ℂ) * I - refl ρ) -
        Complex.log ((2 : ℂ) + (T₁ : ℂ) * I - refl ρ)) -
        (Complex.log ((2 : ℂ) + (T₂ : ℂ) * I - ρ) -
        Complex.log ((2 : ℂ) + (T₁ : ℂ) * I - ρ)))).im =
        (m ρ : ℝ) * ((Complex.log ((2 : ℂ) + (T₂ : ℂ) * I - refl ρ) -
          Complex.log ((2 : ℂ) + (T₁ : ℂ) * I - refl ρ)) -
          (Complex.log ((2 : ℂ) + (T₂ : ℂ) * I - ρ) -
          Complex.log ((2 : ℂ) + (T₁ : ℂ) * I - ρ))).im := by
      simp
    rw [him]; congr 1; dsimp only [blIm, pt]; simp only [Complex.ofReal_ofNat, sub_im]; ring
  have hbl_j (t₀ : ℝ) (ht₀_lo : 10 ≤ t₀) (ht₀_hi : t₀ ≤ T) :
      ∑ ρ ∈ Z_rect, (m ρ : ℝ) * |blIm t₀ ρ| ≤ 64 * C_J * (Real.log T) ^ 2 := by
    have hterm (ρ : ℂ) (hρ : ρ ∈ Z_rect) :
        |blIm t₀ ρ| ≤ 8 * ((Nat.floor |t₀ - ρ.im| : ℝ) + 1)⁻¹ := by
      have hρ_lo := (hZK_mem ρ (hZR_mem ρ (hZrect_sub hρ)).1).2.1
      have hρ_lt2 := (hZrect_re ρ hρ).1
      have hρ_gtσ := (hZR_mem ρ (hZrect_sub hρ)).2.1
      set a : ℝ := 2 - ρ.re; set b : ℝ := 2 - (2 * σ₀ - ρ.re)
      rcases lt_or_ge |t₀ - ρ.im| 1 with hlt1 | hge1
      · rw [Nat.floor_eq_zero.mpr hlt1]; push_cast
        exact (log_im_sub_log_im_abs_le _ _).trans (by linarith [Real.pi_le_four])
      · dsimp only [blIm, pt]; simp only [Complex.ofReal_ofNat]
        have heq1 : (2 : ℂ) + (t₀ : ℂ) * I - refl ρ =
            (b : ℂ) + ((t₀ - ρ.im : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [refl, b]
        have heq2 : (2 : ℂ) + (t₀ : ℂ) * I - ρ = (a : ℂ) + ((t₀ - ρ.im : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp [a]
        rw [heq1, heq2]
        have hfl_le : ((Nat.floor |t₀ - ρ.im| : ℝ) + 1) ≤ 2 * |t₀ - ρ.im| := by
          linarith [Nat.floor_le (abs_nonneg (t₀ - ρ.im))]
        have hba : b - a ≤ 4 := by dsimp only [a, b]; linarith
        refine (log_re_add_im_sub_im_abs_le_of_pos (by dsimp only [a]; linarith)
          (by dsimp only [a, b]; linarith) (abs_pos.mp (by linarith))).trans ?_
        calc (b - a) / |t₀ - ρ.im|
            ≤ 4 / |t₀ - ρ.im| := div_le_div_of_nonneg_right hba (by positivity)
          _ ≤ 8 / ((Nat.floor |t₀ - ρ.im| : ℝ) + 1) :=
              (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
          _ = 8 * ((Nat.floor |t₀ - ρ.im| : ℝ) + 1)⁻¹ := div_eq_mul_inv _ _
    have hharm : 1 + Real.log ((Nat.ceil T + 2 : ℕ) : ℝ) ≤ 4 * Real.log T := by
      have h1 : ((Nat.ceil T + 2 : ℕ) : ℝ) ≤ T ^ (3 : ℕ) := by
        push_cast; have := (Nat.ceil_lt_add_one hT_pos.le).le
        rw [pow_three]; nlinarith [show 400 ≤ T * T by nlinarith]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2; push_cast at h2 ⊢; linarith [h2, hlogT]
    refine (Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left (hterm ρ hρ)
      (Nat.cast_nonneg _)).trans ((blaschke_bucket_sum_le hX_ge hT hXT hJ hZK_mem
        (fun z hz ↦ ⟨(hZR_mem z hz).1, (hZR_mem z hz).2.2.2⟩) ht₀_lo ht₀_hi Z_rect
        (fun k ↦ 8 * ((k : ℝ) + 1)⁻¹) hZrect_sub fun _ ↦ by positivity).trans ?_)
    rw [← Finset.mul_sum]
    have hsum_bd := mul_le_mul_of_nonneg_left ((harmonic_sum_le (Nat.ceil T + 2)).trans hharm)
      (by positivity : 0 ≤ 2 * C_J * Real.log T)
    nlinarith
  change |(L_B (pt 2 T₁) - L_B (pt 2 T₂)).im| ≤ 2 * π + 128 * C_J * (Real.log T) ^ 2
  rw [show (L_B (pt 2 T₁) - L_B (pt 2 T₂)).im = -(L_B (pt 2 T₂) - L_B (pt 2 T₁)).im by
    simp only [sub_im]; ring, abs_neg, htot_ftc]
  have h1 := integral_logDeriv_littlewoodFn_vert_im_abs_le hX_ge T₁ T₂
  have h2 : |∑ ρ ∈ Z_rect, (m ρ : ℝ) * (blIm T₂ ρ - blIm T₁ ρ)| ≤
      128 * C_J * (Real.log T) ^ 2 := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      (g := fun ρ ↦ (m ρ : ℝ) * (|blIm T₂ ρ| + |blIm T₁ ρ|)) fun ρ _ ↦ by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg _))).trans ?_
    simp only [mul_add, Finset.sum_add_distrib]
    linarith [hbl_j T₂ (by linarith) hT₂_hi.le, hbl_j T₁ hT₁_lo.le (by linarith)]
  dsimp only [pt]; simp only [Complex.ofReal_ofNat] at h1 ⊢
  exact (abs_add_le _ _).trans (by linarith)

private lemma littlewood_rect_horiz_bd_le {X : ℕ} (hX_ge : 2560000 ≤ X)
    {T σ₀ T₁ T₂ ε C_J : ℝ} (hT : Real.exp 34 ≤ T) (hXT : (X : ℝ) ≤ T)
    (hσ₀_lo : 1 / 2 < σ₀) (hσ₀_hi : σ₀ < 1) (hT₁_lo : 10 < T₁) (hT₁_hi : T₁ < 11)
    (hT₂_lo : T - 1 / 2 < T₂) (hT₂_hi : T₂ < T) (hε_pos : 0 < ε) (hC_J : 0 < C_J)
    (hJ : ∀ (T : ℝ) (X : ℕ) (t₀ : ℝ), Real.exp 34 ≤ T → 2560000 ≤ X → (X : ℝ) ≤ T →
      10 ≤ t₀ → t₀ ≤ T + 1 → let c : ℂ := (2 : ℂ) + (t₀ : ℂ) * I
      ∀ (Z_loc : Finset ℂ), (∀ z ∈ Z_loc, z ∈ closedBall c (7 / 4) ∧ littlewoodFn X z = 0) →
        (∀ z ∈ closedBall c (7 / 4), littlewoodFn X z = 0 → z ∈ Z_loc) →
        ((∑ z ∈ Z_loc, analyticOrderNatAt (littlewoodFn X) z : ℕ) : ℝ) ≤ C_J * Real.log T ∧
        ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q (ball c (7 / 4)) ∧ (∀ z ∈ ball c (7 / 4), q z ≠ 0) ∧
          (∀ z ∈ ball c (7 / 4), littlewoodFn X z =
            (∏ w ∈ Z_loc, (z - w) ^ analyticOrderNatAt (littlewoodFn X) w) * q z) ∧
          (∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
            ‖logDeriv q ((u : ℂ) + (t₀ : ℂ) * I)‖ ≤ C_J * Real.log T))
    {Z_K Z_R Z_rect : Finset ℂ}
    (hZK_mem : ∀ z ∈ Z_K, littlewoodFn X z = 0 ∧ 1 / 2 ≤ z.re ∧ z.re ≤ 2 ∧
      9 + 1 / 8 ≤ z.im ∧ z.im ≤ T + 2)
    (hZK_all : ∀ z : ℂ, littlewoodFn X z = 0 → 1 / 2 ≤ z.re → z.re ≤ 2 →
      9 + 1 / 8 ≤ z.im → z.im ≤ T + 2 → z ∈ Z_K)
    (hZR_mem : ∀ z ∈ Z_R, z ∈ Z_K ∧ σ₀ < z.re ∧ 9 + 1 / 4 < z.im ∧ z.im ≤ T)
    (hZrect_sub : Z_rect ⊆ Z_R)
    (hZrect_re : ∀ ρ ∈ Z_rect, ρ.re < 2 ∧ (2 * σ₀ - ρ.re : ℝ) < 2)
    (hT₁_avoid : ∀ s ∈ Z_K.image Complex.im, s ≠ T₁)
    (hT₂_avoid : ∀ s ∈ Z_K.image Complex.im, s ≠ T₂)
    {F_B L_B : ℂ → ℂ}
    (hFB_an : AnalyticOnNhd ℂ F_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hFB_ne : ∀ z ∈ {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε},
      F_B z ≠ 0)
    (hLB_d : DifferentiableOn ℂ L_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hLB_eq : Set.EqOn (Complex.exp ∘ L_B) F_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hFB_prod_eq : ∀ z ∈ {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε},
      F_B z * (∏ ρ ∈ Z_rect, (z - ρ) ^ analyticOrderNatAt (littlewoodFn X) ρ) =
        (∏ ρ ∈ Z_rect, (z - (((2 * σ₀ - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I)) ^
          analyticOrderNatAt (littlewoodFn X) ρ) * littlewoodFn X z) :
    |((∫ x : ℝ in σ₀..2, L_B ((x : ℂ) + (T₁ : ℂ) * I)) -
        (∫ x : ℝ in σ₀..2, L_B ((x : ℂ) + (T₂ : ℂ) * I))).im| ≤
      (4 * π + 400 * C_J) * (Real.log T) ^ 2 := by
  let pt : ℝ → ℝ → ℂ := fun x y ↦ (x : ℂ) + (y : ℂ) * I
  set V_R : Set ℂ := {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε}
  have hT35 : (35 : ℝ) ≤ T := by linarith [Real.add_one_le_exp 34]
  have hlogT : 34 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 34) hT
  have hT12 : T₁ ≤ T₂ := by linarith
  have hvert_diff := littlewood_rect_vert_diff_abs_le hX_ge hT hXT hσ₀_lo hσ₀_hi hT₁_lo hT₁_hi
    hT₂_lo hT₂_hi hε_pos hC_J hJ hZK_mem hZR_mem hZrect_sub hZrect_re hFB_an hFB_ne hLB_d hLB_eq
    hFB_prod_eq
  have havoid_K t₀ (hav : ∀ s ∈ Z_K.image Complex.im, s ≠ t₀) ρ (hρ : ρ ∈ Z_K) (h : ρ.im = t₀) :
      False := hav ρ.im (Finset.mem_image_of_mem Complex.im hρ) h
  have hrect_sub : (Set.uIcc σ₀ 2 ×ℂ Set.uIcc T₁ T₂) ⊆ V_R := by
    rintro z ⟨hre, him⟩
    rw [Set.uIcc_of_le (by linarith : σ₀ ≤ 2)] at hre; rw [Set.uIcc_of_le hT12] at him
    exact ⟨by linarith [hre.1], by linarith [hre.2], by linarith [him.1], by linarith [him.2]⟩
  have hint_h t (ht : t ∈ Set.uIcc T₁ T₂) :
      IntervalIntegrable (fun x : ℝ ↦ L_B (pt x t)) volume σ₀ 2 :=
    (hLB_d.continuousOn.comp
      (by dsimp only [pt]; fun_prop : Continuous fun x : ℝ ↦ pt x t).continuousOn
      fun x hx ↦ hrect_sub (Complex.mem_reProdIm.mpr
        ⟨by simpa [pt] using hx, by simpa [pt] using ht⟩)).intervalIntegrable
  have hint_h1 := hint_h T₁ Set.left_mem_uIcc
  have hint_h2 := hint_h T₂ Set.right_mem_uIcc
  change |((∫ x : ℝ in σ₀..2, L_B (pt x T₁)) - (∫ x : ℝ in σ₀..2, L_B (pt x T₂))).im| ≤ _
  have him_comm :
      (∫ x : ℝ in σ₀..2, L_B (pt x T₁) - L_B (pt x T₂)).im =
        ∫ x : ℝ in σ₀..2, (L_B (pt x T₁) - L_B (pt x T₂)).im := by
    simpa using (Complex.imCLM.intervalIntegral_comp_comm (hint_h1.sub hint_h2)).symm
  have hc_h (t : ℝ) (ht : t ∈ Set.uIcc T₁ T₂) :
      ContinuousOn (fun x : ℝ ↦ L_B (pt x t)) (Set.uIcc σ₀ 2) :=
    hLB_d.continuousOn.comp
      (by dsimp only [pt]; fun_prop : Continuous fun x : ℝ ↦ pt x t).continuousOn
      fun x hx ↦ hrect_sub (Complex.mem_reProdIm.mpr ⟨by simp [pt, hx], by simp [pt, ht]⟩)
  have hint_im : IntervalIntegrable
      (fun x : ℝ ↦ (L_B (pt x T₁) - L_B (pt x T₂)).im) volume σ₀ 2 :=
    (Complex.continuous_im.comp_continuousOn
      ((hc_h T₁ Set.left_mem_uIcc).sub (hc_h T₂ Set.right_mem_uIcc))).intervalIntegrable
  rw [← intervalIntegral.integral_sub hint_h1 hint_h2, him_comm]
  refine ((intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans
    (intervalIntegral.integral_mono_on (by linarith) hint_im.abs
      ((continuous_const (y := (2 * π + 220 * C_J) * (Real.log T) ^ 2)).intervalIntegrable
        (μ := volume) σ₀ 2) fun x hx ↦ ?_)).trans (by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : 2 - σ₀ ≤ 3 / 2 := by linarith
      have hm : (2 - σ₀) * ((2 * π + 220 * C_J) * (Real.log T) ^ 2) ≤
          (3 / 2) * ((2 * π + 220 * C_J) * (Real.log T) ^ 2) :=
        mul_le_mul_of_nonneg_right hlen (by positivity)
      have hcoeff : (3 / 2 : ℝ) * (2 * π + 220 * C_J) ≤ 4 * π + 400 * C_J := by
        linarith [Real.pi_pos, hC_J]
      exact hm.trans ((by ring : (3 / 2 : ℝ) * ((2 * π + 220 * C_J) * (Real.log T) ^ 2) =
        ((3 / 2) * (2 * π + 220 * C_J)) * (Real.log T) ^ 2).trans_le
        (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))))
  have hb1 := blaschke_horiz_segment_im_abs_le hX_ge hT hXT hσ₀_lo hσ₀_hi hT₁_lo hT₂_hi
    hε_pos hC_J hJ hZK_mem hZK_all hZR_mem hZrect_sub hFB_an hFB_ne hLB_d hLB_eq hFB_prod_eq
    le_rfl hT12 (havoid_K T₁ hT₁_avoid) hx
  have hb2 := blaschke_horiz_segment_im_abs_le hX_ge hT hXT hσ₀_lo hσ₀_hi hT₁_lo hT₂_hi
    hε_pos hC_J hJ hZK_mem hZK_all hZR_mem hZrect_sub hFB_an hFB_ne hLB_d hLB_eq hFB_prod_eq
    hT12 le_rfl (havoid_K T₂ hT₂_avoid) hx
  have hlogT_le_sq : Real.log T ≤ (Real.log T) ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ (Real.log T) ^ 2 := by nlinarith
  have heq : (L_B (pt x T₁) - L_B (pt x T₂)).im = (L_B (pt x T₁) - L_B (pt 2 T₁)).im -
      (L_B (pt x T₂) - L_B (pt 2 T₂)).im + (L_B (pt 2 T₁) - L_B (pt 2 T₂)).im := by
    simp only [sub_im]; ring
  have h46 : 46 * C_J * Real.log T ≤ 46 * C_J * (Real.log T) ^ 2 :=
    mul_le_mul_of_nonneg_left hlogT_le_sq (by positivity)
  have h2pi : 2 * π ≤ 2 * π * (Real.log T) ^ 2 :=
    le_mul_of_one_le_right (by positivity) h1_le_sq
  have habs3 : |(L_B (pt x T₁) - L_B (pt x T₂)).im| ≤
      |(L_B (pt x T₁) - L_B (pt 2 T₁)).im| + |(L_B (pt x T₂) - L_B (pt 2 T₂)).im| +
        |(L_B (pt 2 T₁) - L_B (pt 2 T₂)).im| := by
    rw [heq]; exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  dsimp only [pt] at hb1 hb2 hvert_diff habs3 ⊢
  simp only [Complex.ofReal_ofNat] at hb1 hb2 hvert_diff habs3 ⊢
  linarith [habs3, hb1, hb2, hvert_diff, h46, h2pi]

private lemma littlewood_rect_im_eq {σ₀ T₁ T₂ ε : ℝ} (hσ₀ : σ₀ ≤ 2) (hT12 : T₁ ≤ T₂)
    (hε_pos : 0 < ε) {L_B : ℂ → ℂ}
    (hLB_d : DifferentiableOn ℂ L_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε}) :
    (∫ y : ℝ in T₁..T₂, (L_B ((σ₀ : ℂ) + (y : ℂ) * I)).re) -
        (∫ y : ℝ in T₁..T₂, (L_B ((2 : ℂ) + (y : ℂ) * I)).re) =
      ((∫ x : ℝ in σ₀..2, L_B ((x : ℂ) + (T₁ : ℂ) * I)) -
        (∫ x : ℝ in σ₀..2, L_B ((x : ℂ) + (T₂ : ℂ) * I))).im := by
  let V_R : Set ℂ := {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε}
  have hrect_sub : (Set.uIcc σ₀ 2 ×ℂ Set.uIcc T₁ T₂) ⊆ V_R := by
    rintro z ⟨hre, him⟩
    rw [Set.uIcc_of_le hσ₀] at hre; rw [Set.uIcc_of_le hT12] at him
    exact ⟨by linarith [hre.1], by linarith [hre.2], by linarith [him.1], by linarith [him.2]⟩
  have hrect0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn L_B
    ((σ₀ : ℂ) + (T₁ : ℂ) * I) ((2 : ℂ) + (T₂ : ℂ) * I) (hLB_d.mono (by simpa using hrect_sub))
  simp only [add_re, ofReal_re, re_ofNat, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, im_ofNat, mul_im, zero_add] at hrect0
  have him := congrArg Complex.im hrect0
  simp only [Complex.sub_im, Complex.add_im, smul_eq_mul, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_add, Complex.zero_im, Complex.ofReal_ofNat] at him
  have hre_comm (x : ℝ) (hx : x ∈ Set.uIcc σ₀ 2) :
      (∫ y : ℝ in T₁..T₂, L_B ((x : ℂ) + (y : ℂ) * I)).re =
        ∫ y : ℝ in T₁..T₂, (L_B ((x : ℂ) + (y : ℂ) * I)).re := by
    have hc : ContinuousOn (fun y : ℝ ↦ L_B ((x : ℂ) + (y : ℂ) * I)) (Set.uIcc T₁ T₂) :=
      hLB_d.continuousOn.comp
        (by fun_prop : Continuous fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I).continuousOn
        fun y hy ↦ hrect_sub (Complex.mem_reProdIm.mpr ⟨by simp [hx], by simp [hy]⟩)
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume))
    simpa using hcomm.symm
  have hre2 : (∫ y : ℝ in T₁..T₂, L_B ((2 : ℂ) + (y : ℂ) * I)).re =
      ∫ y : ℝ in T₁..T₂, (L_B ((2 : ℂ) + (y : ℂ) * I)).re := by
    simpa only [Complex.ofReal_ofNat] using hre_comm 2 Set.right_mem_uIcc
  rw [hre2, hre_comm σ₀ Set.left_mem_uIcc] at him
  simp only [Complex.sub_im]
  linarith only [him]

private lemma exists_littlewood_ZK {X : ℕ} (hX_ge : 2560000 ≤ X) (T : ℝ) :
    ∃ Z_K : Finset ℂ,
      (∀ z ∈ Z_K, littlewoodFn X z = 0 ∧ 1 / 2 ≤ z.re ∧ z.re ≤ 2 ∧
        9 + 1 / 8 ≤ z.im ∧ z.im ≤ T + 2) ∧
      (∀ z : ℂ, littlewoodFn X z = 0 → 1 / 2 ≤ z.re → z.re ≤ 2 →
        9 + 1 / 8 ≤ z.im → z.im ≤ T + 2 → z ∈ Z_K) := by
  set N_K : ℕ := Nat.floor T + 2
  choose Z_slice hZslice_mem hZslice_all using fun k : ℕ ↦
    disc_zeros_ball hX_ge (10 + (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine ⟨((Finset.range N_K).biUnion Z_slice).filter fun z ↦
    1 / 2 ≤ z.re ∧ z.re ≤ 2 ∧ 9 + 1 / 8 ≤ z.im ∧ z.im ≤ T + 2, fun z hz ↦ ?_,
    fun z hfz hre1 hre2 him1 him2 ↦ ?_⟩
  · obtain ⟨hbi, hbox⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, _, hzk⟩ := Finset.mem_biUnion.mp hbi
    exact ⟨(hZslice_mem k z hzk).2, hbox⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ?_, hre1, hre2, him1, him2⟩
    set k : ℕ := Nat.floor (z.im - (9 + 1 / 8))
    have hk_lt : k < N_K := by
      have hkT : k ≤ Nat.floor T := Nat.floor_mono (by linarith)
      dsimp only [N_K]; omega
    have hfl1 : (k : ℝ) ≤ z.im - (9 + 1 / 8) := Nat.floor_le (by linarith)
    have hfl2 : z.im - (9 + 1 / 8) ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    exact ⟨k, Finset.mem_range.mpr hk_lt, hZslice_all k z
      (mem_disc_box_closedBall (10 + (k : ℝ)) z hre1 hre2 (abs_le.mpr ⟨by linarith, by linarith⟩))
      hfz⟩

private lemma exists_littlewood_FB_LB {X : ℕ} (hX_ge : 2560000 ≤ X)
    {σ T δ : ℝ} (hT : Real.exp 34 ≤ T) (hδ_pos : 0 < δ)
    (hσ_4δ : 1 / 2 < σ - 4 * δ) (hσ_hi : σ ≤ 1)
    {Z_K : Finset ℂ}
    (hZK_mem : ∀ z ∈ Z_K, littlewoodFn X z = 0 ∧ 1 / 2 ≤ z.re ∧ z.re ≤ 2 ∧
      9 + 1 / 8 ≤ z.im ∧ z.im ≤ T + 2)
    (hZK_all : ∀ z : ℂ, littlewoodFn X z = 0 → 1 / 2 ≤ z.re → z.re ≤ 2 →
      9 + 1 / 8 ≤ z.im → z.im ≤ T + 2 → z ∈ Z_K) :
    ∃ (σ₀ T₁ T₂ ε : ℝ) (Z_R Z_rect : Finset ℂ) (F_B L_B : ℂ → ℂ),
      (σ₀ ∈ Set.Ioo (σ - 2 * δ) (σ - (3 / 2) * δ)) ∧
      (10 < T₁ ∧ T₁ < 11) ∧
      (T - 1 / 2 < T₂ ∧ T₂ < T) ∧ 0 < ε ∧
      (∀ s ∈ Z_K.image Complex.im, s ≠ T₁) ∧ (∀ s ∈ Z_K.image Complex.im, s ≠ T₂) ∧
      (∀ z ∈ Z_R, z ∈ Z_K ∧ σ₀ < z.re ∧ 9 + 1 / 4 < z.im ∧ z.im ≤ T) ∧
      Z_rect ⊆ Z_R ∧
      (∀ ρ ∈ Z_rect, σ₀ < ρ.re ∧ ρ.re < 2 ∧ T₁ < ρ.im ∧ ρ.im < T₂ ∧
        (2 * σ₀ - ρ.re : ℝ) < 2) ∧
      (∀ ρ ∈ (zetaZerosInBox σ T).filter (fun ρ ↦ 11 ≤ ρ.im), ρ.im < T₂ → ρ ∈ Z_rect) ∧
      AnalyticOnNhd ℂ F_B
        {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε} ∧
      (∀ z ∈ {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε},
        F_B z ≠ 0) ∧
      DifferentiableOn ℂ L_B
        {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε} ∧
      Set.EqOn (Complex.exp ∘ L_B) F_B
        {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε} ∧
      (∀ z ∈ {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε},
        F_B z * (∏ ρ ∈ Z_rect, (z - ρ) ^ analyticOrderNatAt (littlewoodFn X) ρ) =
          (∏ ρ ∈ Z_rect, (z - (((2 * σ₀ - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I)) ^
            analyticOrderNatAt (littlewoodFn X) ρ) * littlewoodFn X z) := by
  classical
  let pt : ℝ → ℝ → ℂ := fun x y ↦ (x : ℂ) + (y : ℂ) * I
  have hT35 : (35 : ℝ) ≤ T := by linarith [Real.add_one_le_exp 34]
  have hf_an := analyticOnNhd_littlewoodFn_upperStrip X
  obtain ⟨σ₀, hσ₀_mem, hσ₀_avoid⟩ := exists_avoid_finset_Ioo (a := σ - 2 * δ) (b := σ - (3 / 2) * δ)
    (by linarith) (Z_K.image Complex.re)
  obtain ⟨T₁, hT₁_mem, hT₁_avoid⟩ :=
    exists_avoid_finset_Ioo (a := 10) (b := 11) (by norm_num) (Z_K.image Complex.im)
  obtain ⟨T₂, hT₂_mem, hT₂_avoid⟩ :=
    exists_avoid_finset_Ioo (a := T - 1 / 2) (b := T) (by linarith) (Z_K.image Complex.im)
  set ε₁ : ℝ := ((σ - (3 / 2) * δ) - (σ - 2 * δ)) / (8 * (((Z_K.image Complex.re).card : ℝ) + 1))
  set ε₂ : ℝ := (11 - 10) / (8 * (((Z_K.image Complex.im).card : ℝ) + 1))
  set ε₃ : ℝ := (T - (T - 1 / 2)) / (8 * (((Z_K.image Complex.im).card : ℝ) + 1))
  set ε : ℝ := min ε₁ (min ε₂ ε₃)
  have hcre_nn : (0 : ℝ) ≤ ((Z_K.image Complex.re).card : ℝ) := Nat.cast_nonneg _
  have hcim_nn : (0 : ℝ) ≤ ((Z_K.image Complex.im).card : ℝ) := Nat.cast_nonneg _
  have hε_pos : 0 < ε := lt_min (div_pos (by linarith) (by linarith))
    (lt_min (div_pos (by norm_num) (by linarith)) (div_pos (by norm_num) (by linarith)))
  have hε_bds : ε₁ ≤ δ / 16 ∧ ε₂ ≤ 1 / 8 ∧ ε₃ ≤ 1 / 16 := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only [ε₁, ε₂, ε₃] <;>
      rw [div_le_div_iff₀ (by linarith) (by norm_num)] <;> nlinarith
  set V_R : Set ℂ := {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε}
  have hVR_open : IsOpen V_R :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hVR_conv : Convex ℝ V_R := fun x hx y hy a b ha hb hab ↦ by
    have hlt {u v c : ℝ} (hu : u < c) (hv : v < c) : a * u + b * v < c := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab; subst hab; linarith
      · have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        linarith [mul_lt_mul_of_pos_left hu ha_pos, mul_le_mul_of_nonneg_left hv.le hb]
    have hgt {u v c : ℝ} (hu : c < u) (hv : c < v) : c < a * u + b * v := by
      have := hlt (neg_lt_neg hu) (neg_lt_neg hv); linarith
    simp only [V_R, Set.mem_ofPred_eq, add_re, add_im, Complex.smul_re, Complex.smul_im] at hx hy ⊢
    exact ⟨hgt hx.1 hy.1, hlt hx.2.1 hy.2.1, hgt hx.2.2.1 hy.2.2.1, hlt hx.2.2.2 hy.2.2.2⟩
  have hpt2_VR : pt 2 ((T₁ + T₂) / 2) ∈ V_R := by
    simp only [pt, V_R, Set.mem_ofPred_eq, add_re, mul_re, ofReal_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨by linarith [hσ₀_mem.2], by norm_num,
      by linarith [hT₁_mem.2, hT₂_mem.1, hT35, hε_pos],
      by linarith [hT₁_mem.2, hT₂_mem.1, hT35, hε_pos]⟩
  have hVR_conn : IsConnected V_R := ⟨⟨pt 2 ((T₁ + T₂) / 2), hpt2_VR⟩, hVR_conv.isPreconnected⟩
  set Z_R : Finset ℂ := Z_K.filter fun z ↦ σ₀ < z.re ∧ 9 + 1 / 4 < z.im ∧ z.im ≤ T
  set Z_rect : Finset ℂ := Z_R.filter fun ρ ↦ σ₀ < ρ.re ∧ T₁ < ρ.im ∧ ρ.im < T₂
  have hZrect_all (z : ℂ) (hz : z ∈ V_R) (hfz : littlewoodFn X z = 0) : z ∈ Z_rect := by
    have hε1 : ε ≤ ε₁ := min_le_left _ _
    have hε2 : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hε3 : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hzK : z ∈ Z_K := hZK_all z hfz (by linarith [hz.1, hσ₀_mem.1, hε_bds.1])
      (by_contra fun hgt ↦ littlewoodFn_ne_zero_of_two_lt_re hX_ge (not_le.mp hgt) hfz)
      (by linarith [hz.2.2.1, hT₁_mem.1, hε_bds.2.1])
      (by linarith [hz.2.2.2, hT₂_mem.2, hε_bds.2.2])
    have h2ε1 : 2 * ε₁ = (σ - 3 / 2 * δ - (σ - 2 * δ)) /
        (4 * (((Z_K.image Complex.re).card : ℝ) + 1)) := by
      dsimp only [ε₁]; field_simp; ring
    have h2ε2 : 2 * ε₂ = (11 - 10) / (4 * (((Z_K.image Complex.im).card : ℝ) + 1)) := by
      dsimp only [ε₂]; field_simp; ring
    have h2ε3 : 2 * ε₃ = (T - (T - 1 / 2)) / (4 * (((Z_K.image Complex.im).card : ℝ) + 1)) := by
      dsimp only [ε₃]; field_simp; ring
    have hre_gt : σ₀ < z.re := by_contra fun hle ↦ by
      have hav := hσ₀_avoid z.re (Finset.mem_image_of_mem Complex.re hzK)
      rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hle))] at hav; linarith [hz.1]
    have him1_gt : T₁ < z.im := by_contra fun hle ↦ by
      have hav := hT₁_avoid z.im (Finset.mem_image_of_mem Complex.im hzK)
      rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hle))] at hav; linarith [hz.2.2.1]
    have him2_lt : z.im < T₂ := by_contra fun hle ↦ by
      have hav := hT₂_avoid z.im (Finset.mem_image_of_mem Complex.im hzK)
      rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hle)), neg_sub] at hav; linarith [hz.2.2.2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzK, hre_gt,
      by linarith [hT₁_mem.1], by linarith [hT₂_mem.2]⟩, hre_gt, him1_gt, him2_lt⟩
  obtain ⟨hF_an, hF_ne, hf_eq_PF⟩ := meromorphicNF_factor_out_zeros hVR_conn
    (hf_an.mono fun z hz ↦ mem_upperStripSet.mpr ⟨by linarith [hz.1, hσ₀_mem.1, hε_bds.1,
      (min_le_left _ _ : ε ≤ ε₁)], by linarith [hz.2.2.1, hT₁_mem.1, hε_bds.2.1,
      ((min_le_right _ _).trans (min_le_left _ _) : ε ≤ ε₂)]⟩) hpt2_VR (norm_pos_iff.mp (by
      have hlo := (norm_littlewoodFn_sub_one_le hX_ge (s := pt 2 ((T₁ + T₂) / 2))
        (by dsimp only [pt]; simp)).2.1
      linarith))
    Z_rect hZrect_all
  set m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt (littlewoodFn X) ρ
  let refl : ℂ → ℂ := fun ρ ↦ ((2 * σ₀ - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I
  have hrefl_re (ρ : ℂ) (hρ : ρ ∈ Z_rect) : (refl ρ).re < σ₀ - ε := by
    obtain ⟨hρR, hre_gt, _, _⟩ := Finset.mem_filter.mp hρ
    have hav := hσ₀_avoid ρ.re (Finset.mem_image_of_mem Complex.re (Finset.mem_filter.mp hρR).1)
    rw [abs_of_nonpos (sub_nonpos.mpr hre_gt.le), neg_sub] at hav
    have hε1 : ε ≤ ε₁ := min_le_left _ _
    have h2ε1 : 2 * ε₁ = (σ - 3 / 2 * δ - (σ - 2 * δ)) /
        (4 * (((Z_K.image Complex.re).card : ℝ) + 1)) := by
      dsimp only [ε₁]; field_simp; ring
    simp [refl]; linarith
  set q_R : ℂ → ℂ := toMeromorphicNFOn (fun w ↦ littlewoodFn X w / ∏ ρ ∈ Z_rect, (w - ρ) ^ m ρ) V_R
  set F_B : ℂ → ℂ := fun z ↦ (∏ ρ ∈ Z_rect, (z - refl ρ) ^ m ρ) * q_R z
  have hFB_an : AnalyticOnNhd ℂ F_B V_R := fun z hz ↦ ((Differentiable.fun_finsetProd fun ρ _ ↦
    (differentiable_id.sub_const (refl ρ)).pow (m ρ)).analyticAt z).mul (hF_an z hz)
  have hFB_ne (z : ℂ) (hz : z ∈ V_R) : F_B z ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ by
      have := congrArg Complex.re h; linarith [hz.1, hrefl_re ρ hρ])) (hF_ne z hz)
  have hFB_prod_eq (z : ℂ) (hz : z ∈ V_R) : F_B z * (∏ ρ ∈ Z_rect, (z - ρ) ^ m ρ) =
      (∏ ρ ∈ Z_rect, (z - refl ρ) ^ m ρ) * littlewoodFn X z := by
    rw [hf_eq_PF z hz]; dsimp only [F_B, q_R]; ring
  have hVR_sc : SimplyConnectedSpace V_R :=
    have : ContractibleSpace V_R := Convex.contractibleSpace hVR_conv hVR_conn.nonempty
    SimplyConnectedSpace.ofContractible _
  obtain ⟨L_B, hLB_d, hLB_eq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hVR_sc hVR_open
    (fun z hz ↦ (hFB_an z hz).differentiableWithinAt) (by rintro ⟨z, hz, h0⟩; exact hFB_ne z hz h0)
  have hσ₀_lt1 : σ₀ < 1 := by linarith only [hσ₀_mem.2, hσ_hi, hδ_pos]
  have hT₁_ne : ∀ s ∈ Z_K.image Complex.im, s ≠ T₁ := fun s hs hEq ↦ by
    have h := hT₁_avoid s hs
    rw [hEq, sub_self, abs_zero] at h
    have hpos : (0 : ℝ) < (11 - 10) / (4 * (((Z_K.image Complex.im).card : ℝ) + 1)) := by
      positivity
    linarith
  have hT₂_ne : ∀ s ∈ Z_K.image Complex.im, s ≠ T₂ := fun s hs hEq ↦ by
    have h := hT₂_avoid s hs
    rw [hEq, sub_self, abs_zero] at h
    have hpos : (0 : ℝ) < (T - (T - 1 / 2)) / (4 * (((Z_K.image Complex.im).card : ℝ) + 1)) :=
      div_pos (by linarith) (by positivity)
    linarith
  have hZrect_mem : ∀ ρ ∈ Z_rect, σ₀ < ρ.re ∧ ρ.re < 2 ∧ T₁ < ρ.im ∧ ρ.im < T₂ ∧
      (2 * σ₀ - ρ.re : ℝ) < 2 := fun ρ hρ ↦ by
    have hlt2 : ρ.re < 2 := lt_of_not_ge fun h2 ↦ by
      have h1 := (norm_littlewoodFn_sub_one_le hX_ge h2).2.1
      rw [(hZK_mem ρ (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1).1, norm_zero] at h1
      linarith only [h1]
    have hrefl2 : (2 * σ₀ - ρ.re : ℝ) < 2 := by
      have h := hrefl_re ρ hρ; simp [refl] at h; linarith only [h, hσ₀_lt1, hε_pos]
    exact ⟨(Finset.mem_filter.mp hρ).2.1, hlt2, (Finset.mem_filter.mp hρ).2.2.1,
      (Finset.mem_filter.mp hρ).2.2.2, hrefl2⟩
  have hZrect_of_box :
      ∀ ρ ∈ (zetaZerosInBox σ T).filter (fun ρ ↦ 11 ≤ ρ.im), ρ.im < T₂ → ρ ∈ Z_rect :=
    fun ρ hρ him_lt ↦ by
      obtain ⟨hζbox, him_lo⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hζ0, hre_lo, hre_hi, him_abs⟩ := mem_zetaZerosInBox.mp hζbox
      have hz0 : littlewoodFn X ρ = 0 := by rw [littlewoodFn_def, hζ0]; ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hZK_all ρ hz0 (by linarith [hσ_4δ])
        (by linarith [hre_hi]) (by linarith) (by linarith [(abs_le.mp him_abs).2]),
        by linarith [hσ₀_mem.2, hre_lo], by linarith, by linarith [(abs_le.mp him_abs).2]⟩,
        ⟨by linarith [hσ₀_mem.2, hre_lo], by linarith [hT₁_mem.2], him_lt⟩⟩
  refine ⟨σ₀, T₁, T₂, ε, Z_R, Z_rect, F_B, L_B, hσ₀_mem, hT₁_mem, hT₂_mem, hε_pos,
    hT₁_ne, hT₂_ne, fun z hz ↦ Finset.mem_filter.mp hz, Finset.filter_subset _ Z_R,
    hZrect_mem, hZrect_of_box, hFB_an, hFB_ne, hLB_d, hLB_eq, hFB_prod_eq⟩

private lemma littlewood_rect_combine_bounds {X : ℕ} (hX_ge : 2560000 ≤ X)
    {σ T σ₀ T₁ T₂ δ ε C_J C_S : ℝ} (hX_eq : X = Nat.floor (T ^ (1 / 2 : ℝ)))
    (hX_half : T ^ (1 / 2 : ℝ) / 2 ≤ (X : ℝ))
    (hXT : (X : ℝ) ≤ T) (hT : Real.exp 34 ≤ T) (hσ_hi : σ ≤ 1)
    (hσ₀_mem : σ - 2 * δ < σ₀ ∧ σ₀ < σ - (3 / 2) * δ)
    (hσ₀_lo : 1 / 2 < σ₀) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (h2δ : 2 * δ = 1 / Real.log T) (hT₁_mem : 10 < T₁ ∧ T₁ < 11)
    (hT₂_mem : T - 1 / 2 < T₂ ∧ T₂ < T) (hε_pos : 0 < ε) (hC_J : 0 < C_J)
    (hJ : ∀ (T : ℝ) (X : ℕ) (t₀ : ℝ), Real.exp 34 ≤ T → 2560000 ≤ X → (X : ℝ) ≤ T →
      10 ≤ t₀ → t₀ ≤ T + 1 → let c : ℂ := (2 : ℂ) + (t₀ : ℂ) * I
      ∀ (Z_loc : Finset ℂ), (∀ z ∈ Z_loc, z ∈ closedBall c (7 / 4) ∧ littlewoodFn X z = 0) →
        (∀ z ∈ closedBall c (7 / 4), littlewoodFn X z = 0 → z ∈ Z_loc) →
        ((∑ z ∈ Z_loc, analyticOrderNatAt (littlewoodFn X) z : ℕ) : ℝ) ≤ C_J * Real.log T ∧
        ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q (ball c (7 / 4)) ∧ (∀ z ∈ ball c (7 / 4), q z ≠ 0) ∧
          (∀ z ∈ ball c (7 / 4), littlewoodFn X z =
            (∏ w ∈ Z_loc, (z - w) ^ analyticOrderNatAt (littlewoodFn X) w) * q z) ∧
          (∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
            ‖logDeriv q ((u : ℂ) + (t₀ : ℂ) * I)‖ ≤ C_J * Real.log T))
    (hC_S : 0 < C_S)
    (hS : ∀ (T σ : ℝ), Real.exp 10 ≤ T → 1 / 2 ≤ σ → σ ≤ 3 / 2 →
      ∫ t : ℝ in (10 : ℝ)..T,
        ‖mollifiedPsi (Nat.floor (T ^ (1 / 2 : ℝ))) ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C_S * T ^ (3 / 2 - σ) * (Real.log T) ^ 4)
    {Z_K Z_R Z_rect : Finset ℂ}
    (hZK_mem : ∀ z ∈ Z_K, littlewoodFn X z = 0 ∧ 1 / 2 ≤ z.re ∧ z.re ≤ 2 ∧
      9 + 1 / 8 ≤ z.im ∧ z.im ≤ T + 2)
    (hZK_all : ∀ z : ℂ, littlewoodFn X z = 0 → 1 / 2 ≤ z.re → z.re ≤ 2 →
      9 + 1 / 8 ≤ z.im → z.im ≤ T + 2 → z ∈ Z_K)
    (hT₁_ne : ∀ s ∈ Z_K.image Complex.im, s ≠ T₁)
    (hT₂_ne : ∀ s ∈ Z_K.image Complex.im, s ≠ T₂)
    (hZR_mem : ∀ z ∈ Z_R, z ∈ Z_K ∧ σ₀ < z.re ∧ 9 + 1 / 4 < z.im ∧ z.im ≤ T)
    (hZrect_sub : Z_rect ⊆ Z_R)
    (hZrect_mem : ∀ ρ ∈ Z_rect, σ₀ < ρ.re ∧ ρ.re < 2 ∧ T₁ < ρ.im ∧ ρ.im < T₂ ∧
      (2 * σ₀ - ρ.re : ℝ) < 2)
    (hZrect_of_box : ∀ ρ ∈ (zetaZerosInBox σ T).filter (fun ρ ↦ 11 ≤ ρ.im),
      ρ.im < T₂ → ρ ∈ Z_rect)
    {F_B L_B : ℂ → ℂ}
    (hFB_an : AnalyticOnNhd ℂ F_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hFB_ne : ∀ z ∈ {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε},
      F_B z ≠ 0)
    (hLB_d : DifferentiableOn ℂ L_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hLB_eq : Set.EqOn (Complex.exp ∘ L_B) F_B
      {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε})
    (hFB_prod_eq : ∀ z ∈ {z : ℂ | σ₀ - ε < z.re ∧ z.re < 3 ∧ T₁ - ε < z.im ∧ z.im < T₂ + ε},
      F_B z * (∏ ρ ∈ Z_rect, (z - ρ) ^ analyticOrderNatAt (littlewoodFn X) ρ) =
        (∏ ρ ∈ Z_rect, (z - (((2 * σ₀ - ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I)) ^
          analyticOrderNatAt (littlewoodFn X) ρ) * littlewoodFn X z) :
    ((∑ ρ ∈ (zetaZerosInBox σ T).filter (fun ρ ↦ 11 ≤ ρ.im), zetaZeroOrder ρ : ℕ) : ℝ) ≤
      (16 * (6 * C_S + 640000 + 4 * π + 400 * C_J) + C_J) * T ^ (3 / 2 - σ) *
        (Real.log T) ^ 5 := by
  classical
  have hT35 : (35 : ℝ) ≤ T := by linarith [Real.add_one_le_exp 34]
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 34) hT
  have hlogT : 34 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 34) hT
  have hlogT1 : 1 ≤ Real.log T := by linarith
  have hTpow_ge1 : (1 : ℝ) ≤ T ^ (3 / 2 - σ) := Real.one_le_rpow (by linarith) (by linarith)
  have hT12 : T₁ ≤ T₂ := by linarith [hT₁_mem.2, hT₂_mem.1]
  have hσ_sub : σ - σ₀ ≤ 1 / Real.log T := by linarith only [hσ₀_mem.1, h2δ]
  have hσ₀_lt1 : σ₀ < 1 := by linarith only [hσ₀_mem.2, hσ_hi, hδ_pos]
  have hrect_im := littlewood_rect_im_eq (σ₀ := σ₀) (T₁ := T₁) (T₂ := T₂) (ε := ε)
    (by linarith only [hσ₀_lt1]) hT12 hε_pos hLB_d
  have hleft_int := littlewood_rect_left_int_le hT hσ_sub hσ₀_lt1 hσ₀_lo.le
    hT₁_mem.1.le hT12 hT₂_mem.2.le hε_pos hC_S hS
    (fun ρ hρ ↦ (hZrect_mem ρ hρ).1) hLB_d hLB_eq (by simpa only [hX_eq] using hFB_prod_eq)
  set Z_pos : Finset ℂ := (zetaZerosInBox σ T).filter (fun ρ ↦ 11 ≤ ρ.im)
  set Z_mid := Z_pos.filter (fun ρ ↦ ρ.im < T₂)
  set Z_top := Z_pos.filter (fun ρ ↦ ¬ ρ.im < T₂)
  have hZmid_sub : Z_mid ⊆ Z_rect := fun ρ hρ ↦
    hZrect_of_box ρ (Finset.mem_filter.mp hρ).1 (Finset.mem_filter.mp hρ).2
  have hZmid_re : ∀ ρ ∈ Z_mid, σ₀ + δ / 2 ≤ ρ.re := fun ρ hρ ↦ by
    have hρ_box := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1
    have hre := (mem_zetaZerosInBox.mp hρ_box).2.1
    linarith only [hre, hσ₀_mem.2, hδ_pos]
  have hright_int := littlewood_rect_right_int_ge hT hσ_hi hσ₀_lo hσ₀_lt1
    hT₁_mem.1 hT₁_mem.2 hT₂_mem.1 hT₂_mem.2 hδ_pos hδ_le1 hε_pos hX_ge hX_half
    hZmid_sub (fun ρ hρ ↦ ⟨(hZrect_mem ρ hρ).1, (hZrect_mem ρ hρ).2.1,
      (hZrect_mem ρ hρ).2.2.1, (hZrect_mem ρ hρ).2.2.2.1⟩)
    hZmid_re (fun ρ hρ ↦ (hZrect_mem ρ hρ).2.2.2.2) hFB_ne hLB_eq hFB_prod_eq
  have hhoriz_bd := littlewood_rect_horiz_bd_le hX_ge hT hXT hσ₀_lo hσ₀_lt1
    hT₁_mem.1 hT₁_mem.2 hT₂_mem.1 hT₂_mem.2 hε_pos hC_J hJ hZK_mem hZK_all
    hZR_mem hZrect_sub (fun ρ hρ ↦ ⟨(hZrect_mem ρ hρ).2.1, (hZrect_mem ρ hρ).2.2.2.2⟩)
    hT₁_ne hT₂_ne hFB_an hFB_ne hLB_d hLB_eq hFB_prod_eq
  let m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt (littlewoodFn X) ρ
  let cnt (S : Finset ℂ) : ℝ := ((∑ ρ ∈ S, m ρ : ℕ) : ℝ)
  let cntZ (S : Finset ℂ) : ℝ := ((∑ ρ ∈ S, zetaZeroOrder ρ : ℕ) : ℝ)
  have hZmid_bd : cnt Z_mid ≤
      16 * (6 * C_S + 640000 + 4 * π + 400 * C_J) * T ^ (3 / 2 - σ) * (Real.log T) ^ 5 := by
    have hlog24 : (4 * π + 400 * C_J) * (Real.log T) ^ 2 ≤
        (4 * π + 400 * C_J) * T ^ (3 / 2 - σ) * (Real.log T) ^ 4 := by
      calc (4 * π + 400 * C_J) * (Real.log T) ^ 2
          = (4 * π + 400 * C_J) * (1 * (Real.log T) ^ 2) := by ring
        _ ≤ (4 * π + 400 * C_J) * (T ^ (3 / 2 - σ) * (Real.log T) ^ 4) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hTpow_ge1
              (pow_le_pow_right₀ hlogT1 (by norm_num)) (by positivity) (by positivity))
              (by positivity)
        _ = (4 * π + 400 * C_J) * T ^ (3 / 2 - σ) * (Real.log T) ^ 4 := by ring
    have h640 : 640000 * T ^ (3 / 2 - σ) ≤ 640000 * T ^ (3 / 2 - σ) * (Real.log T) ^ 4 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlogT1)
    have h1 : (δ / 8) * cnt Z_mid ≤
        (6 * C_S + 640000 + 4 * π + 400 * C_J) * T ^ (3 / 2 - σ) * (Real.log T) ^ 4 := by
      dsimp only [cnt, m]
      linarith [hrect_im, hleft_int, hright_int, (abs_le.mp hhoriz_bd).1, hlog24, h640]
    have hδ_eq : 16 * Real.log T * (δ / 8) = 1 := by
      have hne : Real.log T ≠ 0 := (lt_of_lt_of_le zero_lt_one hlogT1).ne'
      rw [show δ / 8 = (2 * δ) / 16 by ring, h2δ]; field_simp [hne]
    have h2 : cnt Z_mid = 16 * Real.log T * ((δ / 8) * cnt Z_mid) := by
      calc cnt Z_mid = 1 * cnt Z_mid := (one_mul _).symm
        _ = (16 * Real.log T * (δ / 8)) * cnt Z_mid := by rw [hδ_eq]
        _ = 16 * Real.log T * ((δ / 8) * cnt Z_mid) := by ring
    calc cnt Z_mid = 16 * Real.log T * ((δ / 8) * cnt Z_mid) := h2
      _ ≤ 16 * Real.log T *
            ((6 * C_S + 640000 + 4 * π + 400 * C_J) * T ^ (3 / 2 - σ) * (Real.log T) ^ 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hcnt_le {S₁ S₂ : Finset ℂ} (h1 : S₁ ⊆ Z_pos) (h2 : S₁ ⊆ S₂) : cntZ S₁ ≤ cnt S₂ :=
    Nat.cast_le.mpr ((Finset.sum_le_sum fun ρ hρ ↦ by
      obtain ⟨hρ_box, him_lo⟩ := Finset.mem_filter.mp (h1 hρ)
      obtain ⟨_, hre_lo, _, _⟩ := mem_zetaZerosInBox.mp hρ_box
      exact zetaZeroOrder_le_analyticOrderNatAt_littlewoodFn hX_ge
        (by linarith [hσ₀_lo, hσ₀_mem.2, hδ_pos, hre_lo]) (by linarith)).trans
        (Finset.sum_le_sum_of_subset h2))
  have hmid_le := (hcnt_le (Finset.filter_subset _ Z_pos) Finset.Subset.rfl).trans hZmid_bd
  obtain ⟨Z_T, hZT_mem, hZT_all⟩ := disc_zeros_ball hX_ge T (by linarith)
  have hZtop_sub : Z_top ⊆ Z_T := fun ρ hρ ↦ by
    obtain ⟨hρ_pos, him_ge⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hρ_box, him_lo⟩ := Finset.mem_filter.mp hρ_pos
    obtain ⟨hζ, hre_lo, hre_hi, him_abs⟩ := mem_zetaZerosInBox.mp hρ_box
    exact hZT_all ρ (mem_disc_box_closedBall T ρ (by linarith) (by linarith)
      (by rw [abs_le]; constructor <;> linarith [hT₂_mem.1, (abs_le.mp him_abs).2]))
      (by rw [littlewoodFn_def, hζ]; ring)
  have htop_le : cntZ Z_top ≤ C_J * T ^ (3 / 2 - σ) * (Real.log T) ^ 5 := by
    have h2 := (hJ T X T hT hX_ge hXT (by linarith) (by linarith) Z_T hZT_mem hZT_all).1
    refine (hcnt_le (Finset.filter_subset _ Z_pos) hZtop_sub).trans (h2.trans ?_)
    calc C_J * Real.log T = C_J * (1 * (Real.log T) ^ 1) := by ring
      _ ≤ C_J * (T ^ (3 / 2 - σ) * (Real.log T) ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hTpow_ge1
            (pow_le_pow_right₀ hlogT1 (by norm_num)) (by positivity) (by positivity)) hC_J.le
      _ = C_J * T ^ (3 / 2 - σ) * (Real.log T) ^ 5 := by ring
  have hsplit_pos : cntZ Z_pos = cntZ Z_mid + cntZ Z_top := by
    dsimp [cntZ]; exact_mod_cast (Finset.sum_filter_add_sum_filter_not Z_pos _ zetaZeroOrder).symm
  change cntZ Z_pos ≤ _; rw [hsplit_pos]
  nlinarith [show (0 : ℝ) ≤ T ^ (3 / 2 - σ) * (Real.log T) ^ 5 by positivity]

private lemma littlewood_rect_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ T : ℝ), Real.exp 34 ≤ T → 1 / 2 + 2 / Real.log T < σ → σ ≤ 1 →
      ((∑ ρ ∈ (zetaZerosInBox σ T).filter (fun ρ ↦ 11 ≤ ρ.im), zetaZeroOrder ρ : ℕ) : ℝ) ≤
        C * T ^ (3 / 2 - σ) * (Real.log T) ^ 5 := by
  obtain ⟨C_J, hC_J, hJ⟩ := exists_jensen_and_logDeriv_ball_le
  obtain ⟨C_S, hC_S, hS⟩ := exists_integral_norm_mollifiedPsi_strip_sq_le
  set C_tot : ℝ := 16 * (6 * C_S + 640000 + 4 * π + 400 * C_J) + C_J
  refine ⟨C_tot, by positivity, fun σ T hT hσ_lo hσ_hi ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 34) hT
  have hlogT : 34 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 34) hT
  set X : ℕ := Nat.floor (T ^ (1 / 2 : ℝ))
  have hX_le : (X : ℝ) ≤ T ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
  have hX_ge : 2560000 ≤ X := by
    have h52 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have h7 : (5 / 2 : ℝ) ^ (17 : ℕ) ≤ T ^ (1 / 2 : ℝ) :=
      (pow_le_pow_left₀ (by norm_num) h52 17).trans (by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hT_pos]
        exact Real.exp_le_exp.mpr (by norm_num; linarith))
    norm_num at h7; exact Nat.le_floor (by linarith)
  have hX_half : T ^ (1 / 2 : ℝ) / 2 ≤ (X : ℝ) :=
    by linarith [Nat.lt_floor_add_one (T ^ (1 / 2 : ℝ)),
      (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ X)]
  have hXT : (X : ℝ) ≤ T := hX_le.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp 34])
      (by norm_num)).trans_eq (Real.rpow_one T))
  set δ : ℝ := 1 / (2 * Real.log T)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one (by positivity)]; linarith
  have h2δ : 2 * δ = 1 / Real.log T := by dsimp only [δ]; ring
  have hσ_4δ : 1 / 2 < σ - 4 * δ := by
    linarith [hσ_lo, h2δ, show (2 : ℝ) * (1 / Real.log T) = 2 / Real.log T by ring]
  obtain ⟨Z_K, hZK_mem, hZK_all⟩ := exists_littlewood_ZK hX_ge T
  obtain ⟨σ₀, T₁, T₂, ε, Z_R, Z_rect, F_B, L_B, hσ₀_mem, hT₁_mem, hT₂_mem, hε_pos, hT₁_ne,
    hT₂_ne, hZR_mem, hZrect_sub, hZrect_mem, hZrect_of_box, hFB_an, hFB_ne, hLB_d, hLB_eq,
    hFB_prod_eq⟩ := exists_littlewood_FB_LB hX_ge hT hδ_pos hσ_4δ hσ_hi hZK_mem hZK_all
  exact littlewood_rect_combine_bounds hX_ge rfl hX_half hXT hT hσ_hi hσ₀_mem
    (by linarith only [hσ_4δ, hσ₀_mem.1, hδ_pos]) hδ_pos hδ_le1 h2δ hT₁_mem hT₂_mem hε_pos hC_J
    hJ hC_S hS hZK_mem hZK_all hT₁_ne hT₂_ne hZR_mem hZrect_sub hZrect_mem hZrect_of_box
    hFB_an hFB_ne hLB_d hLB_eq hFB_prod_eq

/-- Unconditional Ingham–Titchmarsh zero-density bound `zetaZeroCount σ T ≤ C * T ^ (3 / 2 - σ) *
(Real.log T) ^ 5` for `1 / 2 ≤ σ ≤ 1` and `2 ≤ T`. -/
theorem exists_zetaZeroCount_le_titchmarsh : ∃ C : ℝ, 0 < C ∧ ∀ (σ T : ℝ), 1 / 2 ≤ σ → σ ≤ 1 →
    2 ≤ T → (RiemannZeta.zetaZeroCount σ T : ℝ) ≤ C * T ^ (3 / 2 - σ) * (Real.log T) ^ 5 := by
  obtain ⟨C₀, hC₀, hN₀⟩ := exists_zetaZeroCount_zero_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C_R, hC_R, hrect⟩ := littlewood_rect_upper_bound; set N₁₁ : ℝ := (zetaZeroCount 0 11 : ℝ)
  set C_tot : ℝ := max (C₀ * Real.exp 34 / (Real.log 2) ^ 4)
    (max (C₀ * Real.exp 2 / (Real.log 2) ^ 4) (N₁₁ / (Real.log 2) ^ 5 + 2 * C_R + 1))
  refine ⟨C_tot, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun σ T hσ₁ hσ₂ hT ↦ ?_⟩
  have hlogT_ge := Real.log_le_log (by norm_num) hT; have hlogT_pos : 0 < Real.log T := by linarith
  have hTpow_ge1 : (1 : ℝ) ≤ T ^ (3 / 2 - σ) := Real.one_le_rpow (by linarith) (by linarith)
  have hdiv_le (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : x ≤ (x / (Real.log 2) ^ k) * (Real.log T) ^ k :=
    (div_mul_eq_mul_div x _ _).symm ▸ (le_div_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2_pos.le hlogT_ge k) hx)
  have htriv (B : ℝ) (hB : 0 < B) (hTB : T ≤ B * T ^ (3 / 2 - σ)) : (zetaZeroCount σ T : ℝ) ≤
      (C₀ * B / (Real.log 2) ^ 4) * T ^ (3 / 2 - σ) * (Real.log T) ^ 5 := by
    have h1 := (Nat.cast_le.mpr (zetaZeroCount_anti_left (by linarith : (0 : ℝ) ≤ σ))).trans
      ((hN₀ T hT).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTB hC₀.le)
        hlogT_pos.le))
    have hdiv := hdiv_le (C₀ * B) (by positivity) 4; nlinarith [show 0 ≤ T ^ (3 / 2 - σ) *
      Real.log T by positivity, show (Real.log T) ^ 5 = Real.log T * (Real.log T) ^ 4 by ring]
  by_cases hT34 : T < Real.exp 34
  · exact (htriv (Real.exp 34) (Real.exp_pos 34) (by nlinarith)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  · push Not at hT34; by_cases hσ_near : σ ≤ 1 / 2 + 2 / Real.log T
    · have hT_le : T ≤ Real.exp 2 * T ^ (3 / 2 - σ) := ((Real.rpow_one T).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (y := 1) (z := (3 / 2 - σ) + 2 / Real.log T)
          (by linarith) (by linarith))).trans_eq (by
        rw [Real.rpow_add (by linarith : 0 < T)]; nth_rw 2 [Real.rpow_def_of_pos (by linarith)]
        rw [show Real.log T * (2 / Real.log T) = 2 by field_simp [hlogT_pos.ne'], mul_comm])
      exact (htriv (Real.exp 2) (Real.exp_pos 2) hT_le).trans
        (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
    · push Not at hσ_near; have h1 := zetaZeroCount_le_const_add_two_mul_upper (σ := σ) (T := T)
        (by linarith)
      have h2 := hrect σ T hT34 hσ_near hσ₂; have hdiv := hdiv_le N₁₁ (Nat.cast_nonneg _) 5
      have hC_le : N₁₁ / (Real.log 2) ^ 5 + 2 * C_R ≤ C_tot := (le_add_of_nonneg_right
        zero_le_one).trans ((le_max_right _ _).trans (le_max_right _ _))
      nlinarith [show 0 ≤ (N₁₁ / (Real.log 2) ^ 5) * (Real.log T) ^ 5 by positivity,
        show 0 ≤ T ^ (3 / 2 - σ) * (Real.log T) ^ 5 by positivity]

/-- Unconditional Ingham–Titchmarsh bound for the open upper-half-plane zero count
`zetaZeroCountUpper σ T` (`1 / 2 ≤ σ ≤ 1`, `2 ≤ T`). -/
theorem exists_zetaZeroCountUpper_le : ∃ C : ℝ, 0 < C ∧ ∀ (σ T : ℝ), 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
    (zetaZeroCountUpper σ T : ℝ) ≤ C * T ^ (3 / 2 - σ) * (Real.log T) ^ 5 :=
  let ⟨C, hC, h⟩ := exists_zetaZeroCount_le_titchmarsh; ⟨C, hC, fun σ T h₁ h₂ hT ↦
    (Nat.cast_le.mpr (zetaZeroCountUpper_le_zetaZeroCount σ T)).trans (h σ T h₁ h₂ hT)⟩

end Papers.arxiv_2502_15364
