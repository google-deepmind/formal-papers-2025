module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramūnas Garunkštis, Athanasios Sourmelidis,
   Jörn Steuding, "The Lindelöf Hypothesis for Zeta Zero Ordinates", arXiv:2505.14228 (v1),
   https://arxiv.org/abs/2505.14228, DOI: https://doi.org/10.1007/s11139-025-01208-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_14228.ContourShift

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Papers.arxiv_2505_14228.OscillatoryBounds
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Contour Edge Bounds and Dirichlet-Series Expansion for Shifted Zeta Zeros

This module establishes the Dirichlet-series expansion and tail bound for $-\zeta'/\zeta$, together
with the four edge estimates in the rectangular contour decomposition of $\mathcal{I}(x, y, \tau)$
(`arXiv:2505.14228v1`, Section 3): the horizontal integrals $I_1, I_3$, the right-vertical
integral $I_2$ on $\mathrm{Re}\,s = 3/2$, the critical-line contour shift of the $\Delta'/\Delta$
left-vertical integral $J_1$, and the von Mangoldt oscillatory mode-sum expansion of $J_2$.

## Main declarations

* `Papers.arxiv_2505_14228.summable_vonMangoldt_div_rpow`,
  `Papers.arxiv_2505_14228.neg_logDeriv_riemannZeta_eq_tsum_stdExp`,
  `Papers.arxiv_2505_14228.exists_tsum_vonMangoldt_one_add_le`: convergence, oscillatory
  Dirichlet-series identity for $-\zeta'/\zeta$, and $O(1/\eta)$ bound at $\sigma = 1 + \eta$.
* `Papers.arxiv_2505_14228.norm_horizontal_contour_integral_le`: uniform horizontal segment bound
  on $\mathrm{Im}\,s = T'$ (Eq. (12)).
* `Papers.arxiv_2505_14228.exists_norm_right_vertical_integral_le`: $O(1 + \tau/x)$ estimate for
  the right-vertical integral $I_2$ on $\mathrm{Re}\,s = 3/2$ (Eq. (13)).
* `Papers.arxiv_2505_14228.exists_norm_delta_vertical_sub_intervalIntegral_le`: shift of the
  $\Delta'/\Delta$ integral $J_1$ from $\mathrm{Re}\,s = -\eta$ to the critical line
  $\mathrm{Re}\,s = 1/2$ (Eq. (15)).
* `Papers.arxiv_2505_14228.exists_norm_left_vertical_zeta_sub_mode_tsum_le`: termwise expansion
  of the left-vertical $\zeta'/\zeta(1-s)$ integral $J_2$ into the mode series
  `leftVerticalModeIntegral` (Eq. (16)).

## Source correspondence

- `arXiv_version.tex`, Section 3 (`arXiv:2505.14228v1`,
  lines 277–341): Eqs. (12), (13), (14), (15), (16).
-/

public section

namespace Papers.arxiv_2505_14228

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

/-! ### 1. Elementary Bounds, Dominated `tsum`, and Von Mangoldt Dirichlet Series -/

private lemma log_two_pi_le_two : Real.log (2 * π) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hp : π < 3.15 := by linarith [Real.pi_lt_d20]
  have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71) he.le 2, he2]

private lemma two_le_log_ten : (2 : ℝ) ≤ Real.log 10 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos 1]

private lemma continuous_stdExp : Continuous stdExp := by
  have : stdExp = fun t : ℝ ↦ Complex.exp (2 * (Real.pi : ℂ) * I * (t : ℂ)) :=
    funext stdExp_def
  rw [this]; fun_prop

private lemma integral_inv_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (t ^ 2)⁻¹) ≤ 1 / a := by
  have hsub : Set.uIcc a b ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hab]; exact fun _ ht ↦ lt_of_lt_of_le ha ht.1
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun u : ℝ ↦ -u⁻¹) (t ^ 2)⁻¹ t := fun t ht ↦
    (hasDerivAt_inv (hsub ht).ne').neg.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t ^ 2)⁻¹) volume a b :=
    ((continuousOn_pow 2).inv₀ fun t ht ↦ (sq_pos_of_pos (hsub ht)).ne').intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hb0 : 0 ≤ b⁻¹ := inv_nonneg.mpr (ha.trans_le hab).le
  rw [one_div]; linarith

private lemma intervalIntegral_tsum_of_norm_le {a b : ℝ} (hab : a ≤ b)
    {F : ℕ → ℝ → ℂ} {B : ℕ → ℝ}
    (hcont : ∀ n : ℕ, ContinuousOn (F n) (Set.Icc a b))
    (hbound : ∀ n : ℕ, ∀ t ∈ Set.Icc a b, ‖F n t‖ ≤ B n)
    (hsum : Summable B) :
    Summable (fun n : ℕ ↦ ∫ t in a..b, F n t) ∧
      (∫ t in a..b, ∑' n : ℕ, F n t) = ∑' n : ℕ, ∫ t in a..b, F n t := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    (hcont n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnorm_le : ∀ n : ℕ, (∫ t, ‖F n t‖ ∂μ) ≤ (b - a) * B n := fun n ↦ by
    have hconst_int : Integrable (fun _ : ℝ ↦ B n) μ :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hae : ∀ᵐ t ∂μ, ‖F n t‖ ≤ B n :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hbound n t (Set.Ioc_subset_Icc_self ht)
    calc (∫ t, ‖F n t‖ ∂μ) ≤ ∫ _, B n ∂μ := integral_mono_ae (hF_int n).norm hconst_int hae
      _ = volume.real (Set.Ioc a b) * B n := by
          rw [integral_const, smul_eq_mul]; dsimp [μ]
          rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
      _ = (b - a) * B n := by
          rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ t, ‖F n t‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le
      (hsum.mul_left (b - a))
  have hsum_int : Summable (fun n : ℕ ↦ ∫ t in a..b, F n t) := by
    refine Summable.of_norm_bounded (hsum.mul_left (b - a)) fun n ↦ ?_
    rw [intervalIntegral.integral_of_le hab]
    exact (norm_integral_le_integral_norm (F n)).trans (hnorm_le n)
  refine ⟨hsum_int, ?_⟩
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm).symm

/-- Summability of `Λ(n) / n^σ` over `ℕ` for `1 < σ`. -/
theorem summable_vonMangoldt_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ σ) := by
  have hL : LSeriesSummable (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [hσ])
  refine hL.norm.congr fun n ↦ ?_
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- Oscillatory Dirichlet-series identity for `-ζ'/ζ(σ + i u)` (`1 < σ`) in terms of `stdExp`. -/
theorem neg_logDeriv_riemannZeta_eq_tsum_stdExp {σ : ℝ} (hσ : 1 < σ) (u : ℝ) :
    -logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I) =
      ∑' n : ℕ, (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ) *
        stdExp (-(u * Real.log (n : ℝ)) / (2 * π)) := by
  set s : ℂ := (σ : ℂ) + (u : ℂ) * I
  have hs_re : 1 < s.re := by simp [s, hσ]
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re
  rw [neg_div, ← logDeriv_apply,
    LSeries_def₀ (by simp : ((ArithmeticFunction.vonMangoldt 0 : ℝ) : ℂ) = 0)] at hL
  rw [← hL]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← ofReal_natCast, Complex.ofReal_log hn_pos.le]
    have hrpow : (((n : ℝ) ^ σ : ℝ) : ℂ)⁻¹ =
        Complex.exp (-(σ : ℂ) * (Real.log (n : ℝ) : ℂ)) := by
      rw [Real.rpow_def_of_pos hn_pos, ofReal_exp, ← Complex.exp_neg]
      congr 1; push_cast; ring
    have hstd : stdExp (-(u * Real.log (n : ℝ)) / (2 * π)) =
        Complex.exp (-(u : ℂ) * I * (Real.log (n : ℝ) : ℂ)) := by
      rw [stdExp_def]; congr 1
      have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
      push_cast; field_simp [hpi0]
    rw [div_eq_mul_inv, ← cpow_neg, cpow_def_of_ne_zero hn_ne, hlog,
      ofReal_div, div_eq_mul_inv, hrpow, hstd, mul_assoc, ← Complex.exp_add]
    congr 2; dsimp [s]; ring

/-- Uniform bound `∑' n, Λ(n) / n^(1 + η) ≤ C / η` for `0 < η ≤ 1`. -/
theorem exists_tsum_vonMangoldt_one_add_le :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) ≤ C / η := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  refine ⟨1 + |C₀| + 1, by positivity, fun η hη0 hη1 ↦ ?_⟩
  have h1η : 1 < 1 + η := by linarith
  have heval := neg_logDeriv_riemannZeta_eq_tsum_stdExp h1η 0
  simp only [ofReal_zero, zero_mul, add_zero, neg_zero, zero_div, stdExp_zero, mul_one] at heval
  rw [← Complex.ofReal_tsum, ofReal_add, ofReal_one] at heval
  set S : ℝ := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)
  have hS_nn : 0 ≤ S :=
    tsum_nonneg fun _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hS_norm : S = ‖-logDeriv riemannZeta (1 + (η : ℂ))‖ := by
    rw [heval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nn]
  have hbd := hC₀ η hη0 hη1
  have htri : ‖-logDeriv riemannZeta (1 + (η : ℂ))‖ ≤ 1 / η + |C₀| := by
    calc ‖-logDeriv riemannZeta (1 + (η : ℂ))‖
        = ‖(-logDeriv riemannZeta (1 + (η : ℂ)) - (η : ℂ)⁻¹) + (η : ℂ)⁻¹‖ := by ring_nf
      _ ≤ ‖-logDeriv riemannZeta (1 + (η : ℂ)) - (η : ℂ)⁻¹‖ + ‖(η : ℂ)⁻¹‖ := norm_add_le _ _
      _ ≤ C₀ + ‖(η : ℂ)⁻¹‖ := add_le_add hbd le_rfl
      _ ≤ |C₀| + 1 / η := by
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη0, one_div]
          linarith [le_abs_self C₀]
      _ = 1 / η + |C₀| := add_comm _ _
  have h1_le : 1 ≤ 1 / η := (one_le_div hη0).mpr hη1
  rw [hS_norm]
  calc ‖-logDeriv riemannZeta (1 + (η : ℂ))‖
      ≤ 1 / η + |C₀| := htri
    _ ≤ 1 / η + |C₀| * (1 / η) := by nlinarith [abs_nonneg C₀]
    _ ≤ 1 / η + |C₀| * (1 / η) + 1 / η := le_add_of_nonneg_right (by positivity)
    _ = (1 + |C₀| + 1) / η := by ring

/-! ### 2. Horizontal, Right-Vertical, and Left-Vertical Contour Estimates -/

/-- Horizontal contour estimate along `[-η, 3/2] × {T'}` (`I₁` and `I₃`, Eq. (12)). -/
theorem norm_horizontal_contour_integral_le
    {η x T' τ K_τ C_z : ℝ} (hx : 10 ≤ x) (hη : η = 1 / Real.log x)
    (hxT : x ≤ T') (hτ0 : 0 ≤ τ) (hτK : τ ≤ K_τ * x * Real.log x) (hCz : 0 ≤ C_z)
    (hbd : ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
      ‖-logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I)‖ ≤ C_z * (Real.log T') ^ 2) :
    ‖(1 / (2 * (π : ℂ) * I)) *
        ∫ σ in (-η)..(3 / 2 : ℝ),
          logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I) *
            contourWeight τ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
      (C_z * Real.exp (max K_τ 0)) * Real.exp (τ / (2 * x)) * (Real.log T') ^ 2 := by
  have hlogx_ge : 2 ≤ Real.log x := two_le_log_ten.trans (Real.log_le_log (by norm_num) hx)
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hη_le : η ≤ 1 / 2 := by rw [hη]; exact one_div_le_one_div_of_le two_pos hlogx_ge
  have hT_pos : 0 < T' := by linarith
  have hab : -η ≤ (3 / 2 : ℝ) := by linarith
  have hpt : ∀ σ ∈ Set.Ioc (-η) (3 / 2),
      ‖logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I) *
          contourWeight τ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
        C_z * (Real.log T') ^ 2 * Real.exp (max K_τ 0 + τ / (2 * x)) := by
    intro σ hσ
    rw [norm_mul, ← norm_neg (logDeriv riemannZeta _)]
    have hσ_mem : σ ∈ Set.Icc (-1 : ℝ) 2 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have h1 := hbd σ hσ_mem
    have h2 : ‖contourWeight τ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
        Real.exp (max K_τ 0 + τ / (2 * x)) := by
      rcases le_total σ (1 / 2) with hle | hge
      · refine (norm_contourWeight_le_of_le_half hT_pos hle hτ0).trans (Real.exp_le_exp.mpr ?_)
        have hsub : 1 / 2 - σ ≤ 1 / 2 + η := by linarith [hσ.1]
        have hdiv : (1 / 2 - σ) * τ / T' ≤ (1 / 2 + η) * τ / x := by
          calc (1 / 2 - σ) * τ / T'
              ≤ (1 / 2 + η) * τ / T' :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsub hτ0) hT_pos.le
            _ ≤ (1 / 2 + η) * τ / x :=
                div_le_div_of_nonneg_left (by positivity) (by linarith) hxT
        have hητ : η * τ / x ≤ max K_τ 0 := by
          rw [hη]
          have h1' : (1 / Real.log x) * τ / x = τ / (x * Real.log x) := by ring
          rw [h1', div_le_iff₀ (by positivity)]
          calc τ ≤ K_τ * x * Real.log x := hτK
            _ ≤ max K_τ 0 * (x * Real.log x) := by
                nlinarith [le_max_left K_τ 0, show 0 ≤ x * Real.log x by positivity]
        calc (1 / 2 - σ) * τ / T' ≤ (1 / 2 + η) * τ / x := hdiv
          _ = η * τ / x + τ / (2 * x) := by ring
          _ ≤ max K_τ 0 + τ / (2 * x) := by linarith
      · refine (norm_contourWeight_le_one_of_half_le hT_pos hge hτ0).trans ?_
        rw [Real.one_le_exp_iff]
        exact add_nonneg (le_max_right _ _) (by positivity)
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall hpt)
    (intervalIntegrable_const (μ := volume))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_bd
  have hint_bd' := hint_bd.trans_eq (mul_comm _ _)
  rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one, norm_one]
  have hlen : 3 / 2 - (-η) ≤ 2 * π := by linarith [Real.pi_gt_three]
  calc (1 / (2 * π)) * ‖∫ σ in (-η)..(3 / 2 : ℝ), _‖
      ≤ (1 / (2 * π)) * ((C_z * (Real.log T') ^ 2 * Real.exp (max K_τ 0 + τ / (2 * x))) *
          (3 / 2 - (-η))) :=
        mul_le_mul_of_nonneg_left hint_bd' (by positivity)
    _ ≤ (1 / (2 * π)) * ((C_z * (Real.log T') ^ 2 * Real.exp (max K_τ 0 + τ / (2 * x))) *
          (2 * π)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen (by positivity)) (by positivity)
    _ = (C_z * Real.exp (max K_τ 0)) * Real.exp (τ / (2 * x)) * (Real.log T') ^ 2 := by
        rw [Real.exp_add]; field_simp [Real.pi_pos.ne']

/-- Right-vertical contour estimate along `Re s = 3/2` (`I₂`, Eq. (13)). -/
theorem exists_norm_right_vertical_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x x' y' τ : ℝ,
      10 ≤ x → x ≤ x' → x' ≤ y' → 0 ≤ τ → 4 * τ ≤ x' ^ 2 →
        ‖(1 / (2 * (π : ℂ))) *
            ∫ t in x'..y',
              logDeriv riemannZeta ((3 / 2 : ℂ) + (t : ℂ) * I) *
                contourWeight τ ((3 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          C * (1 + τ / x) := by
  have hsum_32 :
      Summable (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    summable_vonMangoldt_div_rpow (by norm_num)
  set S₃₂ : ℝ := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hS₃₂_nn : 0 ≤ S₃₂ :=
    tsum_nonneg fun _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(S₃₂ + 1) * (2 / Real.log 2 + 7), by positivity, fun x x' y' τ hx hxx' hxy hτ0 hτx' ↦ ?_⟩
  let c : ℕ → ℝ := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun _ ↦
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (c n : ℂ) * stdExp (-(t * Real.log (n : ℝ)) / (2 * π)) *
      contourWeight τ ((3 / 2 : ℂ) + (t : ℂ) * I)
  have hpos_Icc : ∀ t ∈ Set.Icc x' y', 0 < t := fun t ht ↦ by linarith [ht.1]
  have hne_Icc : ∀ t ∈ Set.Icc x' y', t ≠ 0 := fun t ht ↦ (hpos_Icc t ht).ne'
  have hlog_c : ContinuousOn Real.log (Set.Icc x' y') :=
    Real.continuousOn_log.mono fun t ht ↦ by simp [hne_Icc t ht]
  have hcw_c : ContinuousOn (fun t : ℝ ↦ contourWeight τ ((3 / 2 : ℂ) + (t : ℂ) * I))
      (Set.Icc x' y') :=
    (differentiableOn_contourWeight τ).continuousOn.comp (by fun_prop) fun t ht ↦ by
      change 0 < ((3 / 2 : ℂ) + (t : ℂ) * I).im; simp [hpos_Icc t ht]
  have hF_cont : ∀ n : ℕ, ContinuousOn (F n) (Set.Icc x' y') := fun n ↦
    (continuousOn_const.mul
      (continuous_stdExp.comp_continuousOn (by fun_prop))).mul hcw_c
  have hF_bd : ∀ n : ℕ, ∀ t ∈ Set.Icc x' y', ‖F n t‖ ≤ c n := fun n t ht ↦ by
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_nn n),
      norm_stdExp, mul_one]
    have hcw : ‖contourWeight τ ((3 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ 1 := by
      simpa using
        norm_contourWeight_le_one_of_half_le (σ := 3 / 2) (hpos_Icc t ht) (by norm_num) hτ0
    exact mul_le_of_le_one_right (hc_nn n) hcw
  obtain ⟨hF_sum, hF_swap⟩ := intervalIntegral_tsum_of_norm_le hxy hF_cont hF_bd hsum_32
  have hcongr : (∫ t in x'..y',
        (-logDeriv riemannZeta ((3 / 2 : ℂ) + (t : ℂ) * I)) *
          contourWeight τ ((3 / 2 : ℂ) + (t : ℂ) * I)) =
      ∫ t in x'..y', ∑' n : ℕ, F n t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hts := neg_logDeriv_riemannZeta_eq_tsum_stdExp (σ := 3 / 2) (by norm_num) t
    have hhalf : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by norm_num
    rw [hhalf] at hts
    rw [hts, ← tsum_mul_right]
  have hmode_bd : ∀ n : ℕ,
      ‖∫ t in x'..y', F n t‖ ≤ c n * (2 / Real.log 2 + 7 * (τ / x)) := by
    intro n
    rcases le_or_gt n 1 with hn1 | hn2
    · have hc0 : c n = 0 := by interval_cases n <;> simp [c]
      have h0 : ∀ t : ℝ, F n t = 0 := fun _ ↦ by simp [F, hc0]
      simp [h0, hc0]
    · have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log two_pos hn_ge2
      let W_app : ℝ → ℂ := fun t ↦
        (Real.exp (-τ / t) : ℂ) * stdExp (-(τ * Real.log t) / (2 * π))
      let M_fn : ℝ → ℂ := fun t ↦
        (Real.exp (-τ / t) : ℂ) * stdExp (-(t * Real.log (n : ℝ) + τ * Real.log t) / (2 * π))
      let E_fn : ℝ → ℂ := fun t ↦
        stdExp (-(t * Real.log (n : ℝ)) / (2 * π)) *
          (contourWeight τ ((3 / 2 : ℂ) + (t : ℂ) * I) - W_app t)
      have hsplit : ∀ t : ℝ, F n t = (c n : ℂ) * (M_fn t + E_fn t) := fun t ↦ by
        dsimp [F, M_fn, E_fn, W_app]
        have hadd : stdExp (-(t * Real.log (n : ℝ)) / (2 * π)) *
            stdExp (-(τ * Real.log t) / (2 * π)) =
            stdExp (-(t * Real.log (n : ℝ) + τ * Real.log t) / (2 * π)) := by
          rw [← stdExp_add]; congr 1; ring
        rw [← hadd]; ring
      have hexp_c : ContinuousOn (fun t : ℝ ↦ (Real.exp (-τ / t) : ℂ)) (Set.Icc x' y') :=
        Complex.continuous_ofReal.comp_continuousOn
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.div continuousOn_id hne_Icc))
      have hW_c : ContinuousOn W_app (Set.Icc x' y') :=
        hexp_c.mul (continuous_stdExp.comp_continuousOn
          (((continuousOn_const.mul hlog_c).neg).div_const _))
      have hM_c : ContinuousOn M_fn (Set.Icc x' y') :=
        hexp_c.mul (continuous_stdExp.comp_continuousOn
          ((((continuousOn_id.mul continuousOn_const).add (continuousOn_const.mul hlog_c)).neg
            ).div_const _))
      have hE_c : ContinuousOn E_fn (Set.Icc x' y') :=
        (continuous_stdExp.comp_continuousOn (by fun_prop)).mul (hcw_c.sub hW_c)
      have hint_F : (∫ t in x'..y', F n t) =
          (c n : ℂ) * ((∫ t in x'..y', M_fn t) + (∫ t in x'..y', E_fn t)) := by
        simp_rw [hsplit, intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_add
          (hM_c.mono (by rw [uIcc_of_le hxy])).intervalIntegrable
          (hE_c.mono (by rw [uIcc_of_le hxy])).intervalIntegrable]
      have hM_bd : ‖∫ t in x'..y', M_fn t‖ ≤ 2 / Real.log 2 := by
        let ph : ℝ → ℝ := fun t ↦ -(t * Real.log (n : ℝ) + τ * Real.log t) / (2 * π)
        let ph' : ℝ → ℝ := fun t ↦ -(Real.log (n : ℝ) + τ / t) / (2 * π)
        have hph_d : ∀ t ∈ Set.Icc x' y', HasDerivAt ph (ph' t) t := fun t ht ↦ by
          have ht0 : 0 < t := hpos_Icc t ht
          have h1 : HasDerivAt (fun u : ℝ ↦ u * Real.log (n : ℝ)) (Real.log (n : ℝ)) t := by
            simpa using (hasDerivAt_id t).mul_const (Real.log (n : ℝ))
          have h2 : HasDerivAt (fun u : ℝ ↦ τ * Real.log u) (τ / t) t := by
            simpa [div_eq_mul_inv] using (Real.hasDerivAt_log ht0.ne').const_mul τ
          exact ((h1.add h2).neg.div_const (2 * π)).congr_deriv rfl
        have hph'_c : ContinuousOn ph' (Set.Icc x' y') :=
          ((continuousOn_const.add
            (continuousOn_const.div continuousOn_id hne_Icc)).neg).div_const _
        have hph'_m : MonotoneOn ph' (Set.Icc x' y') := fun t₁ ht₁ t₂ _ h12 ↦ by
          dsimp [ph']
          have hdiv : τ / t₂ ≤ τ / t₁ := div_le_div_of_nonneg_left hτ0 (hpos_Icc t₁ ht₁) h12
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hph'_lb : ∀ t ∈ Set.Icc x' y', Real.log 2 / (2 * π) ≤ |ph' t| := fun t ht ↦ by
          dsimp [ph']
          have hτt_nn : 0 ≤ τ / t := div_nonneg hτ0 (hpos_Icc t ht).le
          rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * π), abs_of_pos (by linarith)]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hG_m : MonotoneOn (fun t : ℝ ↦ Real.exp (-τ / t)) (Set.Icc x' y') :=
          fun t₁ ht₁ t₂ _ h12 ↦ Real.exp_le_exp.mpr <| by
            have := div_le_div_of_nonneg_left hτ0 (hpos_Icc t₁ ht₁) h12
            linarith [show -τ / t₁ = -(τ / t₁) by ring, show -τ / t₂ = -(τ / t₂) by ring]
        have hG_le : ∀ t ∈ Set.Icc x' y', Real.exp (-τ / t) ≤ 1 := fun t ht ↦
          Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (hpos_Icc t ht).le)
        have hvdc := norm_integral_mul_stdExp_le_of_monotone_weight_deriv hxy zero_le_one
          (div_pos hlog2_pos (by positivity)) hph_d hph'_c (Or.inl hph'_m) hph'_lb
          (fun _ _ ↦ (Real.exp_pos _).le) hG_le (Or.inl hG_m)
        refine hvdc.trans_eq ?_
        field_simp [Real.pi_pos.ne', hlog2_pos.ne']
      have hE_bd : ‖∫ t in x'..y', E_fn t‖ ≤ 7 * (τ / x) := by
        have hpt : ∀ t ∈ Set.Ioc x' y', ‖E_fn t‖ ≤ (7 * τ) * (t ^ 2)⁻¹ := fun t ht ↦ by
          have ht_pos : 0 < t := by linarith [ht.1]
          have ht2 : 2 ≤ t := by linarith [ht.1]
          have hτt : 4 * τ ≤ t ^ 2 :=
            hτx'.trans (pow_le_pow_left₀ (by linarith) ht.1.le 2)
          dsimp [E_fn, W_app]
          rw [norm_mul, norm_stdExp, one_mul]
          have happ := norm_contourWeight_sub_approx_le (σ := 3 / 2) ht2 hτ0 (by norm_num) hτt
          simp only [ofReal_div, ofReal_ofNat] at happ
          have hexp1 : Real.exp ((1 / 2 - (3 / 2 : ℝ)) * τ / t) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (by nlinarith) ht_pos.le)
          rw [show (1 / 2 - (3 / 2 : ℝ)) * τ / t = -τ / t by ring] at happ hexp1
          calc ‖contourWeight τ ((3 / 2 : ℂ) + (t : ℂ) * I) -
                  (Real.exp (-τ / t) : ℂ) * stdExp (-(τ * Real.log t) / (2 * π))‖
              ≤ 7 * Real.exp (-τ / t) * (τ / t ^ 2) := happ
            _ ≤ 7 * 1 * (τ / t ^ 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 (by norm_num))
                  (by positivity)
            _ = (7 * τ) * (t ^ 2)⁻¹ := by ring
        have hint_dom : IntervalIntegrable (fun t : ℝ ↦ (7 * τ) * (t ^ 2)⁻¹) volume x' y' :=
          (((continuousOn_pow 2).inv₀ fun t ht ↦ by
            rw [uIcc_of_le hxy] at ht
            exact (sq_pos_of_pos (hpos_Icc t ht)).ne').const_mul _).intervalIntegrable
        have hle := intervalIntegral.norm_integral_le_of_norm_le hxy
          (Filter.Eventually.of_forall hpt) hint_dom
        rw [intervalIntegral.integral_const_mul] at hle
        calc ‖∫ t in x'..y', E_fn t‖
            ≤ (7 * τ) * ∫ t in x'..y', (t ^ 2)⁻¹ := hle
          _ ≤ (7 * τ) * (1 / x') :=
              mul_le_mul_of_nonneg_left (integral_inv_sq_le (by linarith) hxy) (by positivity)
          _ ≤ (7 * τ) * (1 / x) :=
              mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith) hxx')
                (by positivity)
          _ = 7 * (τ / x) := by ring
      rw [hint_F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_nn n)]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hM_bd hE_bd))
        (hc_nn n)
  have hneg_eq :
      (∫ t in x'..y',
        logDeriv riemannZeta ((3 / 2 : ℂ) + (t : ℂ) * I) *
          contourWeight τ ((3 / 2 : ℂ) + (t : ℂ) * I)) =
      -(∑' n : ℕ, ∫ t in x'..y', F n t) := by
    rw [← hF_swap, ← hcongr, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hneg_eq, mul_neg, norm_neg, norm_mul, norm_div, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_one]
  have htsum_bd : ‖∑' n : ℕ, ∫ t in x'..y', F n t‖ ≤
      S₃₂ * (2 / Real.log 2 + 7 * (τ / x)) := by
    calc ‖∑' n : ℕ, ∫ t in x'..y', F n t‖
        ≤ ∑' n : ℕ, ‖∫ t in x'..y', F n t‖ := norm_tsum_le_tsum_norm hF_sum.norm
      _ ≤ ∑' n : ℕ, c n * (2 / Real.log 2 + 7 * (τ / x)) :=
          Summable.tsum_le_tsum hmode_bd hF_sum.norm (hsum_32.mul_right _)
      _ = S₃₂ * (2 / Real.log 2 + 7 * (τ / x)) := tsum_mul_right
  have h2pi1 : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
  calc (1 / (2 * π)) * ‖∑' n : ℕ, ∫ t in x'..y', F n t‖
      ≤ 1 * (S₃₂ * (2 / Real.log 2 + 7 * (τ / x))) :=
        mul_le_mul ((div_le_one (by positivity)).mpr h2pi1) htsum_bd (norm_nonneg _) zero_le_one
    _ = S₃₂ * (2 / Real.log 2 + 7 * (τ / x)) := one_mul _
    _ ≤ (S₃₂ + 1) * ((2 / Real.log 2 + 7) * (1 + τ / x)) := by
        have hτx_nn : 0 ≤ τ / x := div_nonneg hτ0 (by linarith)
        have h2log_nn : 0 ≤ 2 / Real.log 2 := div_nonneg zero_le_two hlog2_pos.le
        have hlin : 2 / Real.log 2 + 7 * (τ / x) ≤ (2 / Real.log 2 + 7) * (1 + τ / x) := by
          linarith [mul_nonneg h2log_nn hτx_nn]
        exact mul_le_mul (by linarith) hlin (by positivity) (by positivity)
    _ = (S₃₂ + 1) * (2 / Real.log 2 + 7) * (1 + τ / x) := by ring

/-- Left-vertical `Δ'/Δ` contour shift from `Re s = -η` to `Re s = 1/2` (`J₁`, Eq. (15)). -/
theorem exists_norm_delta_vertical_sub_intervalIntegral_le {K_y K_τ : ℝ} (hKy : 1 ≤ K_y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y x' y' τ : ℝ,
      10 ≤ x → x ≤ y → y ≤ K_y * x →
      x ≤ x' → x ≤ y' → x' ≤ y' → y' ≤ y + 1 →
      0 ≤ τ → τ ≤ K_τ * x * Real.log x →
        ‖-(1 / (2 * (π : ℂ))) *
            (∫ t in x'..y',
              zetaDeltaLogDeriv (((-1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I) *
                contourWeight τ (((-1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I)) -
          zetaZeroOrdIntervalIntegral x' y' τ‖ ≤
          C * Real.exp (τ / (2 * x)) * Real.log x := by
  obtain ⟨C_Δ, hC_Δ_pos, hC_Δ⟩ := exists_norm_zetaDeltaLogDeriv_sub_log_le
  let L_K : ℝ := Real.log (K_y + 1) + 1
  have hLK_pos : 0 < L_K := by
    dsimp [L_K]; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ K_y + 1)]
  refine ⟨(2 * L_K + 2 * C_Δ + 4) * Real.exp (max K_τ 0) + C_Δ * L_K + 1, by positivity,
    fun x y x' y' τ hx _ hyK hxx' hxy' hx'y' hy'1 hτ0 hτK ↦ ?_⟩
  set η : ℝ := 1 / Real.log x
  have hlogx_ge : 2 ≤ Real.log x := two_le_log_ten.trans (Real.log_le_log (by norm_num) hx)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hlogx_ge
  let G : ℂ → ℂ := fun s ↦ zetaDeltaLogDeriv s * contourWeight τ s
  let z : ℂ := (-η : ℂ) + (x' : ℂ) * I
  let w : ℂ := (1 / 2 : ℂ) + (y' : ℂ) * I
  have hz_re : z.re = -η := by simp [z]
  have hw_re : w.re = 1 / 2 := by simp [w]
  have hz_im : z.im = x' := by simp [z]
  have hw_im : w.im = y' := by simp [w]
  have hre_le : z.re ≤ w.re := by rw [hz_re, hw_re]; linarith
  have him_le : z.im ≤ w.im := by rw [hz_im, hw_im]; exact hx'y'
  have hG_diff : DifferentiableOn ℂ G (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    refine (differentiableOn_zetaDeltaLogDeriv.mul (differentiableOn_contourWeight τ)).mono ?_
    intro s hs
    rw [mem_reProdIm, uIcc_of_le him_le, hz_im, hw_im] at hs
    change 0 < s.im; linarith [hs.2.1]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z w hG_diff
  simp only [hz_re, hw_re, hz_im, hw_im, smul_eq_mul, ofReal_neg] at hrect
  have hhalf_cast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf_cast] at hrect
  have h2pi_ne : 2 * (π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hshift :
      -(1 / (2 * (π : ℂ))) * (∫ t in x'..y', G ((-η : ℂ) + (t : ℂ) * I)) =
        -(1 / (2 * (π : ℂ))) * (∫ t in x'..y', G ((1 / 2 : ℂ) + (t : ℂ) * I)) -
          (1 / (2 * (π : ℂ) * I)) *
            ((∫ σ in (-η)..(1 / 2 : ℝ), G ((σ : ℂ) + (x' : ℂ) * I)) -
              (∫ σ in (-η)..(1 / 2 : ℝ), G ((σ : ℂ) + (y' : ℂ) * I))) := by
    have hI : (1 / (2 * (π : ℂ) * I)) * I = 1 / (2 * (π : ℂ)) := by
      field_simp [h2pi_ne, I_ne_zero]
    rw [← hI]
    linear_combination (1 / (2 * (π : ℂ) * I)) * hrect
  have hhoriz_bd : ∀ T' : ℝ, x ≤ T' → T' ≤ (K_y + 1) * x →
      ‖∫ σ in (-η)..(1 / 2 : ℝ), G ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
        (L_K + C_Δ + 2) * Real.exp (max K_τ 0) * Real.exp (τ / (2 * x)) * Real.log x := by
    intro T' hxT hTK
    have hT2 : 2 ≤ T' := by linarith
    have hT_pos : 0 < T' := by linarith
    have hlogT_le : |Real.log (T' / (2 * π))| ≤ L_K * Real.log x + 2 := by
      rw [Real.log_div hT_pos.ne' (by positivity), abs_le]
      have hlogT_ub : Real.log T' ≤ L_K * Real.log x := by
        calc Real.log T' ≤ Real.log ((K_y + 1) * x) := Real.log_le_log hT_pos hTK
          _ = Real.log (K_y + 1) + Real.log x := Real.log_mul (by positivity) (by linarith)
          _ ≤ Real.log (K_y + 1) * Real.log x + Real.log x := by
              nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ K_y + 1)]
          _ = L_K * Real.log x := by dsimp [L_K]; ring
      have hnn : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
      exact ⟨by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T'), log_two_pi_le_two],
        by linarith⟩
    have hpt : ∀ σ ∈ Set.Ioc (-η) (1 / 2),
        ‖G ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
          (L_K + C_Δ + 2) * Real.log x * Real.exp (max K_τ 0 + τ / (2 * x)) := by
      intro σ hσ
      dsimp [G]
      rw [norm_mul]
      have hσ1 : |σ| ≤ 1 := abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      have hd_bd : ‖zetaDeltaLogDeriv ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
          (L_K + C_Δ + 2) * Real.log x := by
        have h1 := hC_Δ σ T' hσ1 hT2
        have htri : ‖zetaDeltaLogDeriv ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
            ‖zetaDeltaLogDeriv ((σ : ℂ) + (T' : ℂ) * I) - (-(Real.log (T' / (2 * π)) : ℂ))‖ +
              ‖-(Real.log (T' / (2 * π)) : ℂ)‖ := by
          calc ‖zetaDeltaLogDeriv ((σ : ℂ) + (T' : ℂ) * I)‖
              = ‖(zetaDeltaLogDeriv ((σ : ℂ) + (T' : ℂ) * I) -
                    (-(Real.log (T' / (2 * π)) : ℂ))) +
                  (-(Real.log (T' / (2 * π)) : ℂ))‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at htri
        have hdiv_le : C_Δ / T' ≤ C_Δ := div_le_self hC_Δ_pos.le (by linarith)
        nlinarith
      have hw_bd : ‖contourWeight τ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
          Real.exp (max K_τ 0 + τ / (2 * x)) := by
        refine (norm_contourWeight_le_of_le_half hT_pos hσ.2 hτ0).trans (Real.exp_le_exp.mpr ?_)
        have hsub : 1 / 2 - σ ≤ 1 / 2 + η := by linarith [hσ.1]
        have hdiv : (1 / 2 - σ) * τ / T' ≤ (1 / 2 + η) * τ / x :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsub hτ0) hT_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by linarith) hxT)
        have hητ : η * τ / x ≤ max K_τ 0 := by
          have h1' : η * τ / x = τ / (x * Real.log x) := by dsimp [η]; ring
          rw [h1', div_le_iff₀ (by positivity)]
          calc τ ≤ K_τ * x * Real.log x := hτK
            _ ≤ max K_τ 0 * (x * Real.log x) := by
                nlinarith [le_max_left K_τ 0, show 0 ≤ x * Real.log x by positivity]
        linarith [show (1 / 2 + η) * τ / x = η * τ / x + τ / (2 * x) by ring]
      exact mul_le_mul hd_bd hw_bd (norm_nonneg _) (by positivity)
    have hint := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -η ≤ 1 / 2)
      (Filter.Eventually.of_forall hpt) (intervalIntegrable_const (μ := volume))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hlen : 1 / 2 - (-η) ≤ 1 := by linarith
    calc ‖∫ σ in (-η)..(1 / 2 : ℝ), G ((σ : ℂ) + (T' : ℂ) * I)‖
        ≤ (1 / 2 - (-η)) *
            ((L_K + C_Δ + 2) * Real.log x * Real.exp (max K_τ 0 + τ / (2 * x))) := hint
      _ = ((L_K + C_Δ + 2) * Real.log x * Real.exp (max K_τ 0 + τ / (2 * x))) *
            (1 / 2 - (-η)) := mul_comm _ _
      _ ≤ ((L_K + C_Δ + 2) * Real.log x * Real.exp (max K_τ 0 + τ / (2 * x))) * 1 :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = (L_K + C_Δ + 2) * Real.exp (max K_τ 0) * Real.exp (τ / (2 * x)) * Real.log x := by
          rw [Real.exp_add]; ring
  have hvert_bd :
      ‖-(1 / (2 * (π : ℂ))) * (∫ t in x'..y', G ((1 / 2 : ℂ) + (t : ℂ) * I)) -
          zetaZeroOrdIntervalIntegral x' y' τ‖ ≤ C_Δ * L_K := by
    have hG_cont : ContinuousOn (fun t : ℝ ↦ G ((1 / 2 : ℂ) + (t : ℂ) * I)) (Set.uIcc x' y') :=
      (differentiableOn_zetaDeltaLogDeriv.mul (differentiableOn_contourWeight τ)).continuousOn.comp
        (by fun_prop) fun t ht ↦ by
          rw [uIcc_of_le hx'y'] at ht
          change 0 < ((1 / 2 : ℂ) + (t : ℂ) * I).im; simp; linarith [ht.1]
    have hlog_cont : ContinuousOn
        (fun t : ℝ ↦ (-(Real.log (t / (2 * π)) : ℂ)) * (t : ℂ) ^ (-(τ : ℂ) * I))
        (Set.uIcc x' y') := by
      refine ContinuousOn.mul ?_ ?_
      · exact (Complex.continuous_ofReal.comp_continuousOn
          ((Real.continuousOn_log.comp (continuousOn_id.div_const _) fun t ht ↦ by
            rw [uIcc_of_le hx'y'] at ht
            simp only [mem_compl_iff, mem_singleton_iff, id_eq]
            exact (div_pos (by linarith [ht.1]) (by positivity)).ne'))).neg
      · intro t ht
        rw [uIcc_of_le hx'y'] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        exact (((hasDerivAt_id (t : ℂ)).cpow_const (by simp [ht0])).comp_ofReal
          ).continuousAt.continuousWithinAt
    have hmain_eq : zetaZeroOrdIntervalIntegral x' y' τ =
        -(1 / (2 * (π : ℂ))) *
          ∫ t in x'..y', (-(Real.log (t / (2 * π)) : ℂ)) * (t : ℂ) ^ (-(τ : ℂ) * I) := by
      rw [zetaZeroOrdIntervalIntegral_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hmain_eq, ← mul_sub, ← intervalIntegral.integral_sub
      hG_cont.intervalIntegrable hlog_cont.intervalIntegrable]
    have hcongr : (∫ t in x'..y',
          G ((1 / 2 : ℂ) + (t : ℂ) * I) -
            (-(Real.log (t / (2 * π)) : ℂ)) * (t : ℂ) ^ (-(τ : ℂ) * I)) =
        ∫ t in x'..y',
          (zetaDeltaLogDeriv ((1 / 2 : ℂ) + (t : ℂ) * I) - (-(Real.log (t / (2 * π)) : ℂ))) *
            (t : ℂ) ^ (-(τ : ℂ) * I) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [G]; rw [contourWeight_half_add]; ring
    rw [hcongr, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_one]
    have hpt : ∀ t ∈ Set.Ioc x' y',
        ‖(zetaDeltaLogDeriv ((1 / 2 : ℂ) + (t : ℂ) * I) - (-(Real.log (t / (2 * π)) : ℂ))) *
            (t : ℂ) ^ (-(τ : ℂ) * I)‖ ≤ C_Δ * t⁻¹ := fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht_pos,
        show (-(τ : ℂ) * I).re = 0 by simp, Real.rpow_zero, mul_one]
      have h1 := hC_Δ (1 / 2) t (by norm_num) (by linarith [ht.1])
      simp only [ofReal_div, ofReal_one, ofReal_ofNat] at h1
      rwa [div_eq_mul_inv] at h1
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ C_Δ * t⁻¹) volume x' y' :=
      ((continuousOn_inv₀.mono fun t ht ↦ by
        rw [uIcc_of_le hx'y'] at ht
        simp only [mem_compl_iff, mem_singleton_iff]
        linarith [ht.1]).const_mul C_Δ).intervalIntegrable
    have hle := intervalIntegral.norm_integral_le_of_norm_le hx'y'
      (Filter.Eventually.of_forall hpt) hint_inv
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos (by linarith) (by linarith)] at hle
    have hlog_yx : Real.log (y' / x') ≤ L_K := by
      have hyx_le : y' / x' ≤ K_y + 1 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      calc Real.log (y' / x') ≤ Real.log (K_y + 1) :=
            Real.log_le_log (div_pos (by linarith) (by linarith)) hyx_le
        _ ≤ L_K := by dsimp [L_K]; linarith
    have h2pi1 : 1 / (2 * π) ≤ 1 := (div_le_one (by positivity)).mpr
      (by linarith [Real.pi_gt_three])
    calc (1 / (2 * π)) * ‖∫ t in x'..y', _‖
        ≤ 1 * (C_Δ * Real.log (y' / x')) :=
          mul_le_mul h2pi1 hle (norm_nonneg _) zero_le_one
      _ ≤ C_Δ * L_K := by nlinarith
  have hneg_η : ((-1 / Real.log x : ℝ) : ℂ) = (-η : ℂ) := by dsimp [η]; push_cast; ring
  change ‖-(1 / (2 * (π : ℂ))) *
      (∫ t in x'..y', G (((-1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I)) -
      zetaZeroOrdIntervalIntegral x' y' τ‖ ≤ _
  simp_rw [hneg_η]
  rw [hshift, sub_right_comm]
  have hx'_ub : x' ≤ (K_y + 1) * x := by nlinarith [hyK, hx'y', hy'1]
  have hy'_ub : y' ≤ (K_y + 1) * x := by nlinarith [hyK, hy'1]
  have hhx := hhoriz_bd x' hxx' hx'_ub
  have hhy := hhoriz_bd y' hxy' hy'_ub
  have h2piI : ‖(1 : ℂ) / (2 * (π : ℂ) * I)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
    exact (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  have hcomb_h :
      ‖(1 / (2 * (π : ℂ) * I)) *
          ((∫ σ in (-η)..(1 / 2 : ℝ), G ((σ : ℂ) + (x' : ℂ) * I)) -
            (∫ σ in (-η)..(1 / 2 : ℝ), G ((σ : ℂ) + (y' : ℂ) * I)))‖ ≤
        (2 * L_K + 2 * C_Δ + 4) * Real.exp (max K_τ 0) *
          Real.exp (τ / (2 * x)) * Real.log x := by
    rw [norm_mul]
    calc ‖(1 : ℂ) / (2 * (π : ℂ) * I)‖ * ‖_ - _‖
        ≤ 1 * (‖∫ σ in (-η)..(1 / 2 : ℝ), G ((σ : ℂ) + (x' : ℂ) * I)‖ +
            ‖∫ σ in (-η)..(1 / 2 : ℝ), G ((σ : ℂ) + (y' : ℂ) * I)‖) :=
          mul_le_mul h2piI (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ (2 * L_K + 2 * C_Δ + 4) * Real.exp (max K_τ 0) *
            Real.exp (τ / (2 * x)) * Real.log x := by linarith
  have hexp_ge1 : 1 ≤ Real.exp (τ / (2 * x)) := Real.one_le_exp (by positivity)
  have h1_le_exp_log : 1 ≤ Real.exp (τ / (2 * x)) * Real.log x :=
    one_le_mul_of_one_le_of_one_le hexp_ge1 (by linarith)
  refine (norm_sub_le _ _).trans ?_
  have hCL_le : C_Δ * L_K ≤ (C_Δ * L_K + 1) * Real.exp (τ / (2 * x)) * Real.log x := by
    calc C_Δ * L_K = (C_Δ * L_K) * 1 := (mul_one _).symm
      _ ≤ (C_Δ * L_K) * (Real.exp (τ / (2 * x)) * Real.log x) :=
          mul_le_mul_of_nonneg_left h1_le_exp_log (mul_pos hC_Δ_pos hLK_pos).le
      _ ≤ (C_Δ * L_K + 1) * (Real.exp (τ / (2 * x)) * Real.log x) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (C_Δ * L_K + 1) * Real.exp (τ / (2 * x)) * Real.log x := by ring
  calc ‖-(1 / (2 * (π : ℂ))) * (∫ t in x'..y', G ((1 / 2 : ℂ) + (t : ℂ) * I)) -
          zetaZeroOrdIntervalIntegral x' y' τ‖ + ‖_‖
      ≤ C_Δ * L_K + (2 * L_K + 2 * C_Δ + 4) * Real.exp (max K_τ 0) *
          Real.exp (τ / (2 * x)) * Real.log x := add_le_add hvert_bd hcomb_h
    _ ≤ (C_Δ * L_K + 1) * Real.exp (τ / (2 * x)) * Real.log x +
          (2 * L_K + 2 * C_Δ + 4) * Real.exp (max K_τ 0) *
            Real.exp (τ / (2 * x)) * Real.log x := add_le_add hCL_le le_rfl
    _ = ((2 * L_K + 2 * C_Δ + 4) * Real.exp (max K_τ 0) + C_Δ * L_K + 1) *
          Real.exp (τ / (2 * x)) * Real.log x := by ring

/-- Termwise von Mangoldt expansion of the left-vertical `ζ'/ζ(1 - s)` integral (`J₂`,
Eq. (16)). -/
theorem exists_norm_left_vertical_zeta_sub_mode_tsum_le (K_τ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x x' y' τ : ℝ,
      10 ≤ x → x ≤ x' → x' ≤ y' → 0 ≤ τ → τ ≤ K_τ * x * Real.log x → 4 * τ ≤ x' ^ 2 →
        ‖-(1 / (2 * (π : ℂ))) *
            (∫ t in x'..y',
              (-logDeriv riemannZeta
                ((1 : ℂ) - (((-1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I))) *
                contourWeight τ (((-1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I)) -
          (-(1 / (2 * (π : ℂ))) * ∑' n : ℕ,
            (((ArithmeticFunction.vonMangoldt n : ℝ) /
              (n : ℝ) ^ (1 + 1 / Real.log x) : ℝ) : ℂ) *
              leftVerticalModeIntegral x' y' (1 / 2 + 1 / Real.log x) τ n)‖ ≤
          C * Real.exp (τ / (2 * x)) * (τ / x) * Real.log x := by
  obtain ⟨C_L, hC_L_pos, hC_L⟩ := exists_tsum_vonMangoldt_one_add_le
  refine ⟨7 * C_L * Real.exp (max K_τ 0) + 1, by positivity,
    fun x x' y' τ hx hxx' hx'y' hτ0 hτK hτx' ↦ ?_⟩
  set η : ℝ := 1 / Real.log x
  set d : ℝ := 1 / 2 + η
  have hlogx_ge : 2 ≤ Real.log x := two_le_log_ten.trans (Real.log_le_log (by norm_num) hx)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hlogx_ge
  have hd_abs : |1 / 2 - (-η)| ≤ 3 / 2 := by
    rw [show 1 / 2 - (-η) = 1 / 2 + η by ring, abs_of_pos (by linarith)]; linarith
  have hsum_η : Summable
      (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) :=
    summable_vonMangoldt_div_rpow (by linarith)
  let c : ℕ → ℝ := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun _ ↦
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hS_le : (∑' n : ℕ, c n) ≤ C_L * Real.log x := by
    calc (∑' n : ℕ, c n) ≤ C_L / η := hC_L η hη_pos (by linarith)
      _ = C_L * Real.log x := by dsimp [η]; field_simp [(by linarith : Real.log x ≠ 0)]
  have hpos_Icc : ∀ t ∈ Set.Icc x' y', 0 < t := fun t ht ↦ by linarith [ht.1]
  have hne_Icc : ∀ t ∈ Set.Icc x' y', t ≠ 0 := fun t ht ↦ (hpos_Icc t ht).ne'
  have hlog_c : ContinuousOn Real.log (Set.Icc x' y') :=
    Real.continuousOn_log.mono fun t ht ↦ by simp [hne_Icc t ht]
  have hcw_c : ContinuousOn (fun t : ℝ ↦ contourWeight τ ((-η : ℂ) + (t : ℂ) * I))
      (Set.Icc x' y') :=
    (differentiableOn_contourWeight τ).continuousOn.comp (by fun_prop) fun t ht ↦ by
      change 0 < ((-η : ℂ) + (t : ℂ) * I).im; simp [hpos_Icc t ht]
  have hexp_ub : ∀ t ∈ Set.Icc x' y',
      Real.exp (d * τ / t) ≤ Real.exp (max K_τ 0) * Real.exp (τ / (2 * x)) := fun t ht ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiv : d * τ / t ≤ d * τ / x :=
      div_le_div_of_nonneg_left (by dsimp [d]; positivity) (by linarith) (hxx'.trans ht.1)
    have hητ : η * τ / x ≤ max K_τ 0 := by
      have h1' : η * τ / x = τ / (x * Real.log x) := by dsimp [η]; ring
      rw [h1', div_le_iff₀ (by positivity)]
      calc τ ≤ K_τ * x * Real.log x := hτK
        _ ≤ max K_τ 0 * (x * Real.log x) := by
            nlinarith [le_max_left K_τ 0, show 0 ≤ x * Real.log x by positivity]
    linarith [show d * τ / x = η * τ / x + τ / (2 * x) by dsimp [d]; ring]
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (c n : ℂ) * stdExp (t * Real.log (n : ℝ) / (2 * π)) *
      contourWeight τ ((-η : ℂ) + (t : ℂ) * I)
  have hF_cont : ∀ n : ℕ, ContinuousOn (F n) (Set.Icc x' y') := fun _ ↦
    (continuousOn_const.mul
      (continuous_stdExp.comp_continuousOn (by fun_prop))).mul hcw_c
  let M_exp : ℝ := Real.exp (max K_τ 0) * Real.exp (τ / (2 * x))
  have hF_bd : ∀ n : ℕ, ∀ t ∈ Set.Icc x' y', ‖F n t‖ ≤ c n * M_exp := fun n t ht ↦ by
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_nn n),
      norm_stdExp, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (hc_nn n)
    have hcw := norm_contourWeight_le_of_le_half (hpos_Icc t ht) (by linarith : -η ≤ 1 / 2) hτ0
    rw [ofReal_neg, show (1 / 2 - -η) = d by dsimp [d]; ring] at hcw
    exact hcw.trans (hexp_ub t ht)
  obtain ⟨hF_sum, hF_swap⟩ :=
    intervalIntegral_tsum_of_norm_le hx'y' hF_cont hF_bd (hsum_η.mul_right M_exp)
  have h1s_eq : ∀ t : ℝ,
      (1 : ℂ) - (((-1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I) =
        ((1 + η : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := fun _ ↦ by
    dsimp [η]; push_cast; ring
  have hneg_η : ((-1 / Real.log x : ℝ) : ℂ) = (-η : ℂ) := by dsimp [η]; push_cast; ring
  have hcongr : (∫ t in x'..y',
        (-logDeriv riemannZeta ((1 : ℂ) - (((-1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I))) *
          contourWeight τ (((-1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I)) =
      ∫ t in x'..y', ∑' n : ℕ, F n t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [h1s_eq t, hneg_η, neg_logDeriv_riemannZeta_eq_tsum_stdExp (by linarith : 1 < 1 + η) (-t),
      ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    dsimp [F, c]
    rw [show -(-t * Real.log (n : ℝ)) / (2 * π) = t * Real.log (n : ℝ) / (2 * π) by ring]
  have hL_sum : Summable (fun n : ℕ ↦ (c n : ℂ) * leftVerticalModeIntegral x' y' d τ n) := by
    refine Summable.of_norm_bounded (hsum_η.mul_right (M_exp * (y' - x'))) fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_nn n),
      leftVerticalModeIntegral_def]
    refine mul_le_mul_of_nonneg_left ?_ (hc_nn n)
    have hpt_L : ∀ t ∈ Set.Ioc x' y',
        ‖(Real.exp (d * τ / t) : ℂ) *
            stdExp ((t * Real.log (n : ℝ) - τ * Real.log t) / (2 * π))‖ ≤ M_exp := fun t ht ↦ by
      rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact hexp_ub t (Set.Ioc_subset_Icc_self ht)
    have hint_L := intervalIntegral.norm_integral_le_of_norm_le hx'y'
      (Filter.Eventually.of_forall hpt_L) (intervalIntegrable_const (μ := volume))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_L
    exact hint_L.trans_eq (mul_comm _ _)
  have hdiff_mode : ∀ n : ℕ,
      ‖(∫ t in x'..y', F n t) - (c n : ℂ) * leftVerticalModeIntegral x' y' d τ n‖ ≤
        c n * (7 * M_exp * (τ / x)) := by
    intro n
    let W_app : ℝ → ℂ := fun t ↦
      (Real.exp (d * τ / t) : ℂ) * stdExp (-(τ * Real.log t) / (2 * π))
    let M_fn : ℝ → ℂ := fun t ↦
      (Real.exp (d * τ / t) : ℂ) * stdExp ((t * Real.log (n : ℝ) - τ * Real.log t) / (2 * π))
    let E_fn : ℝ → ℂ := fun t ↦
      stdExp (t * Real.log (n : ℝ) / (2 * π)) *
        (contourWeight τ ((-η : ℂ) + (t : ℂ) * I) - W_app t)
    have hsplit : ∀ t : ℝ, F n t = (c n : ℂ) * (M_fn t + E_fn t) := fun t ↦ by
      dsimp [F, M_fn, E_fn, W_app]
      have hadd : stdExp (t * Real.log (n : ℝ) / (2 * π)) *
          stdExp (-(τ * Real.log t) / (2 * π)) =
          stdExp ((t * Real.log (n : ℝ) - τ * Real.log t) / (2 * π)) := by
        rw [← stdExp_add]; congr 1; ring
      rw [← hadd]; ring
    have hexp_c : ContinuousOn (fun t : ℝ ↦ (Real.exp (d * τ / t) : ℂ)) (Set.Icc x' y') :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.div continuousOn_id hne_Icc))
    have hW_c : ContinuousOn W_app (Set.Icc x' y') :=
      hexp_c.mul (continuous_stdExp.comp_continuousOn
        (((continuousOn_const.mul hlog_c).neg).div_const _))
    have hM_c : ContinuousOn M_fn (Set.Icc x' y') :=
      hexp_c.mul (continuous_stdExp.comp_continuousOn
        (((continuousOn_id.mul continuousOn_const).sub (continuousOn_const.mul hlog_c)
          ).div_const _))
    have hE_c : ContinuousOn E_fn (Set.Icc x' y') :=
      (continuous_stdExp.comp_continuousOn (by fun_prop)).mul (hcw_c.sub hW_c)
    have hint_F : (∫ t in x'..y', F n t) - (c n : ℂ) * leftVerticalModeIntegral x' y' d τ n =
        (c n : ℂ) * ∫ t in x'..y', E_fn t := by
      simp_rw [hsplit, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_add
        (hM_c.mono (by rw [uIcc_of_le hx'y'])).intervalIntegrable
        (hE_c.mono (by rw [uIcc_of_le hx'y'])).intervalIntegrable,
        leftVerticalModeIntegral_def]
      ring
    rw [hint_F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_nn n)]
    refine mul_le_mul_of_nonneg_left ?_ (hc_nn n)
    have hpt : ∀ t ∈ Set.Ioc x' y', ‖E_fn t‖ ≤ (7 * M_exp * τ) * (t ^ 2)⁻¹ := fun t ht ↦ by
      have ht2 : 2 ≤ t := by linarith [ht.1]
      have hτt : 4 * τ ≤ t ^ 2 :=
        hτx'.trans (pow_le_pow_left₀ (by linarith) ht.1.le 2)
      dsimp [E_fn, W_app]
      rw [norm_mul, norm_stdExp, one_mul]
      have happ := norm_contourWeight_sub_approx_le (σ := -η) ht2 hτ0 hd_abs hτt
      rw [ofReal_neg, show 1 / 2 - -η = d by dsimp [d]; ring] at happ
      calc ‖contourWeight τ ((-η : ℂ) + (t : ℂ) * I) -
              (Real.exp (d * τ / t) : ℂ) * stdExp (-(τ * Real.log t) / (2 * π))‖
          ≤ 7 * Real.exp (d * τ / t) * (τ / t ^ 2) := happ
        _ ≤ 7 * M_exp * (τ / t ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hexp_ub t (Set.Ioc_subset_Icc_self ht)) (by norm_num))
              (by positivity)
        _ = (7 * M_exp * τ) * (t ^ 2)⁻¹ := by ring
    have hint_dom : IntervalIntegrable (fun t : ℝ ↦ (7 * M_exp * τ) * (t ^ 2)⁻¹) volume x' y' :=
      (((continuousOn_pow 2).inv₀ fun t ht ↦ by
        rw [uIcc_of_le hx'y'] at ht
        exact (sq_pos_of_pos (hpos_Icc t ht)).ne').const_mul _).intervalIntegrable
    have hle := intervalIntegral.norm_integral_le_of_norm_le hx'y'
      (Filter.Eventually.of_forall hpt) hint_dom
    rw [intervalIntegral.integral_const_mul] at hle
    calc ‖∫ t in x'..y', E_fn t‖
        ≤ (7 * M_exp * τ) * ∫ t in x'..y', (t ^ 2)⁻¹ := hle
      _ ≤ (7 * M_exp * τ) * (1 / x') :=
          mul_le_mul_of_nonneg_left (integral_inv_sq_le (by linarith) hx'y')
            (by dsimp [M_exp]; positivity)
      _ ≤ (7 * M_exp * τ) * (1 / x) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith) hxx')
            (by dsimp [M_exp]; positivity)
      _ = 7 * M_exp * (τ / x) := by ring
  rw [hcongr, hF_swap, ← mul_sub, ← Summable.tsum_sub hF_sum hL_sum, norm_mul, norm_neg,
    norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, norm_one]
  have htsum_bd :
      ‖∑' n : ℕ, ((∫ t in x'..y', F n t) - (c n : ℂ) * leftVerticalModeIntegral x' y' d τ n)‖ ≤
        (7 * C_L * Real.exp (max K_τ 0)) * Real.exp (τ / (2 * x)) * (τ / x) * Real.log x := by
    calc ‖∑' n : ℕ, ((∫ t in x'..y', F n t) - (c n : ℂ) * leftVerticalModeIntegral x' y' d τ n)‖
        ≤ ∑' n : ℕ, ‖(∫ t in x'..y', F n t) - (c n : ℂ) * leftVerticalModeIntegral x' y' d τ n‖ :=
          norm_tsum_le_tsum_norm (hF_sum.sub hL_sum).norm
      _ ≤ ∑' n : ℕ, c n * (7 * M_exp * (τ / x)) :=
          Summable.tsum_le_tsum hdiff_mode (hF_sum.sub hL_sum).norm (hsum_η.mul_right _)
      _ = (∑' n : ℕ, c n) * (7 * M_exp * (τ / x)) := tsum_mul_right
      _ ≤ (C_L * Real.log x) * (7 * M_exp * (τ / x)) :=
          mul_le_mul_of_nonneg_right hS_le (by dsimp [M_exp]; positivity)
      _ = (7 * C_L * Real.exp (max K_τ 0)) * Real.exp (τ / (2 * x)) * (τ / x) * Real.log x := by
          dsimp [M_exp]; ring
  have h2pi1 : 1 / (2 * π) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  calc (1 / (2 * π)) * ‖∑' n : ℕ, _‖
      ≤ 1 * ((7 * C_L * Real.exp (max K_τ 0)) * Real.exp (τ / (2 * x)) * (τ / x) * Real.log x) :=
        mul_le_mul h2pi1 htsum_bd (norm_nonneg _) zero_le_one
    _ ≤ (7 * C_L * Real.exp (max K_τ 0) + 1) * Real.exp (τ / (2 * x)) * (τ / x) * Real.log x := by
        have hnn : 0 ≤ Real.exp (τ / (2 * x)) * (τ / x) * Real.log x := by positivity
        nlinarith

end Papers.arxiv_2505_14228
