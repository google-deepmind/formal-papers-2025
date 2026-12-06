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

public import Papers.arxiv_2505_14228.SecondaryZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Truncated Perron Formula for the Secondary Zeta Function

This module establishes the Fubini interchange and quantitative truncated Perron formula for
$\sum_{0 < \gamma < x} \gamma^{-i\tau}$ in terms of vertical contour integrals of Delsarte's
secondary zeta function $G(s + i\tau)$ on $\mathrm{Re} s = c > 1$, decomposing the Dirichlet-series
remainder across close ($|\gamma - x| \le x / T$), dyadic ($x / T < |\gamma - x| \le x / 2$), and
distant ($|\gamma - x| > x / 2$) ordinate shells (`arXiv:2505.14228v1`, Section 5, lines 448–504).

## Main declarations

* `Papers.arxiv_2505_14228.perron_integral_secondaryZeta_eq_tsum`:
  Fubini interchange expressing $\frac{1}{2\pi} \int_{-T}^T G(c + i(t + \tau)) \frac{x^{c + it}}{c
  + it}\,dt$ on $c > 1$, $T \ge 0$, $x > 0$ as a Dirichlet series of
  `TauCeti.truncatedPerronKernel` terms.
* `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdExpSum_sub_perron_integral_le_general`:
  quantitative truncated Perron formula valid for all $x \ge 2$, $T \ge 2$, $1 < c \le 3$, and
  $\tau \in \mathbb{R}$ (allowing $x = \gamma$ and arbitrary $T \ge 2$) with error scale
  $x^c / ((c - 1)^2 T) + (x / T + 1) (\log x) \log T$.
* `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdExpSum_sub_perron_integral_le`:
  specialization to $T > 2x$ ($x \ge 2$, $1 < c \le 3$, $\tau \in \mathbb{R}$) giving the error
  scale $x^c / ((c - 1)^2 T) + (\log x) \log T$.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2505.14228v1`):
  - Section 5 (Eqs. (20)–(23), lines
    448–504): `perron_integral_secondaryZeta_eq_tsum`,
    `exists_norm_zetaZeroOrdExpSum_sub_perron_integral_le_general`,
    `exists_norm_zetaZeroOrdExpSum_sub_perron_integral_le`.
-/

public section

namespace Papers.arxiv_2505_14228

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators ENNReal Interval

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [le_iff_lt_or_eq]; left; rw [Real.lt_log_iff_exp_lt two_pos]
  have h1 : (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]

/-- Fubini interchange expressing the truncated Perron integral of `secondaryZeta (s + i τ)` on
`1 < c` and `0 ≤ T` (`0 < x`) as a Dirichlet series of `TauCeti.truncatedPerronKernel` terms. -/
theorem perron_integral_secondaryZeta_eq_tsum {x c T : ℝ} (hx : 0 < x) (hc : 1 < c)
    (hT : 0 ≤ T) (τ : ℝ) :
    (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in -T..T,
          secondaryZeta ((c : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
            ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) =
      ∑' k : ℕ, (zetaZeroPosOrd k : ℂ) ^ (-(τ : ℂ) * I) *
        TauCeti.truncatedPerronKernel (x / zetaZeroPosOrd k) c T := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hle : -T ≤ T := by linarith
  have hsum_c : Summable (fun k : ℕ ↦ (zetaZeroPosOrd k) ^ (-c)) :=
    (summable_zetaZeroPosOrd_cpow (s := (c : ℂ)) (by simp [hc])).norm.congr fun k ↦ by
      rw [norm_cpow_eq_rpow_re_of_pos (zetaZeroPosOrd_pos k), neg_re, ofReal_re]
  have hterm_eq : ∀ (k : ℕ) (t : ℝ),
      (zetaZeroPosOrd k : ℂ) ^ (-((c : ℂ) + ((t + τ : ℝ) : ℂ) * I)) *
          TauCeti.perronIntegrand x c t =
        (zetaZeroPosOrd k : ℂ) ^ (-(τ : ℂ) * I) *
          TauCeti.perronIntegrand (x / zetaZeroPosOrd k) c t := fun k t ↦ by
    have hγ := zetaZeroPosOrd_pos k
    rw [TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_def, ofReal_div,
      Complex.div_cpow_ofReal_nonneg hx.le hγ.le,
      show -((c : ℂ) + ((t + τ : ℝ) : ℂ) * I) = -(τ : ℂ) * I + -((c : ℂ) + (t : ℂ) * I) by
        push_cast; ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hγ.ne'), cpow_neg]; ring
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun t : ℝ ↦ (zetaZeroPosOrd k : ℂ) ^ (-((c : ℂ) + ((t + τ : ℝ) : ℂ) * I)) *
        TauCeti.perronIntegrand x c t) (volume.restrict (Set.Ioc (-T) T)) := fun k ↦ by
    rw [funext (hterm_eq k)]
    exact ((TauCeti.continuous_perronIntegrand (div_pos hx (zetaZeroPosOrd_pos k)).ne' hc0.ne')
      |>.const_mul _).aestronglyMeasurable
  have hlint : (∑' k : ℕ, ∫⁻ t in Set.Ioc (-T) T,
      ‖(zetaZeroPosOrd k : ℂ) ^ (-((c : ℂ) + ((t + τ : ℝ) : ℂ) * I)) *
        TauCeti.perronIntegrand x c t‖ₑ) ≠ ∞ := by
    have hstep : (fun k : ℕ ↦ ∫⁻ t in Set.Ioc (-T) T,
        ‖(zetaZeroPosOrd k : ℂ) ^ (-((c : ℂ) + ((t + τ : ℝ) : ℂ) * I)) *
          TauCeti.perronIntegrand x c t‖ₑ) ≤
        fun k : ℕ ↦ ENNReal.ofReal ((x ^ c / c) * (zetaZeroPosOrd k) ^ (-c)) *
          ENNReal.ofReal (2 * T) := fun k ↦ by
      have hγ := zetaZeroPosOrd_pos k
      refine (lintegral_mono fun t ↦ ?_).trans_eq
        (by rw [setLIntegral_const, Real.volume_Ioc, show T - -T = 2 * T by ring])
      rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hγ,
        show (-((c : ℂ) + ((t + τ : ℝ) : ℂ) * I)).re = -c by simp,
        TauCeti.norm_perronIntegrand hx, mul_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hc0
        ((Real.sqrt_sq hc0.le).ge.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t]))))
        (by positivity)
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hstep) ?_)
    rw [ENNReal.tsum_mul_right]; refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (div_nonneg (Real.rpow_nonneg hx.le c) hc0.le)
        (Real.rpow_nonneg (zetaZeroPosOrd_pos k).le _)) (hsum_c.mul_left (x ^ c / c))]
    exact ENNReal.ofReal_lt_top
  rw [show (1 / (2 * (Real.pi : ℂ))) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ by push_cast; ring,
    intervalIntegral.integral_of_le hle, integral_congr_ae (Eventually.of_forall fun t ↦ by
      rw [secondaryZeta_eq_secondaryZetaSeries (by simp [hc]), secondaryZetaSeries_def,
        ← TauCeti.perronIntegrand_def, ← tsum_mul_right]),
    MeasureTheory.integral_tsum hmeas hlint, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [TauCeti.truncatedPerronKernel_def, intervalIntegral.integral_of_le hle,
    integral_congr_ae (Eventually.of_forall (hterm_eq k)), integral_const_mul]; ring

private lemma norm_cexp_sub_one_le (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (f := fun y : ℝ ↦ Complex.exp ((y : ℂ) * z))
    (f' := fun u : ℝ ↦ z * Complex.exp ((u : ℂ) * z))
    (fun u _ ↦ (((hasDerivAt_id u).ofReal_comp.mul_const z).cexp).congr_deriv (by dsimp; ring))
    ((continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).continuousOn.intervalIntegrable)
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hin := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (f := fun u : ℝ ↦ z * Complex.exp ((u : ℂ) * z))
    (C := ‖z‖ * Real.exp ‖z‖)
    fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hu
      rw [norm_mul, Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| by
        rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hu.1.le).trans
          (mul_le_of_le_one_left (norm_nonneg z) hu.2)) (norm_nonneg z)
  simpa using hin

private lemma norm_step_sub_kernel_le_of_close {x γ c T : ℝ} (hx : 2 ≤ x) (hT : 2 ≤ T)
    (hc1 : 1 < c) (hc3 : c ≤ 3) (hγ_close : |γ - x| ≤ x / T) :
    ‖(if γ < x then (1 : ℂ) else 0) - TauCeti.truncatedPerronKernel (x / γ) c T‖ ≤
      2 + 2 * Real.exp 6 / Real.pi := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hc0 : 0 < c := by linarith
  have hxT_le : x / T ≤ x / 2 := div_le_div_of_nonneg_left hx0.le two_pos hT
  have hγ_lo : x / 2 ≤ γ := by linarith [(abs_le.mp hγ_close).1]
  have hγ0 : 0 < γ := by linarith
  set y : ℝ := x / γ
  have hy0 : 0 < y := div_pos hx0 hγ0
  have hlogy : |Real.log y| ≤ 2 / T := by
    rw [abs_le]; constructor
    · have h1 : Real.log (γ / x) ≤ 2 / T := by
        calc Real.log (γ / x)
            ≤ γ / x - 1 := Real.log_le_sub_one_of_pos (div_pos hγ0 hx0)
          _ = (γ - x) / x := by field_simp [hx0.ne']
          _ ≤ (x / T) / x := div_le_div_of_nonneg_right (abs_le.mp hγ_close).2 hx0.le
          _ = 1 / T := by field_simp [hx0.ne']
          _ ≤ 2 / T := div_le_div_of_nonneg_right one_le_two hT0.le
      have hinv : γ / x = y⁻¹ := by dsimp [y]; field_simp [hx0.ne', hγ0.ne']
      rw [hinv, Real.log_inv] at h1
      linarith
    · have hsub1 : Real.log y ≤ (x - γ) / γ :=
        (Real.log_le_sub_one_of_pos hy0).trans_eq (by dsimp [y]; field_simp [hγ0.ne'])
      refine hsub1.trans ?_
      rcases le_or_gt (x - γ) 0 with hle | hgt
      · exact (div_nonpos_of_nonpos_of_nonneg hle hγ0.le).trans (by positivity)
      · have hsub_le : x - γ ≤ x / T := by linarith [(abs_le.mp hγ_close).1]
        calc (x - γ) / γ
            ≤ (x / T) / (x / 2) := div_le_div₀ (by positivity) hsub_le (by positivity) hγ_lo
          _ = 2 / T := by field_simp [hx0.ne', hT0.ne']
  have hdiff : ‖TauCeti.truncatedPerronKernel y c T - TauCeti.truncatedPerronKernel 1 c T‖ ≤
      2 * Real.exp 6 / Real.pi := by
    rw [TauCeti.truncatedPerronKernel_def, TauCeti.truncatedPerronKernel_def, ← mul_sub,
      ← intervalIntegral.integral_sub
        (TauCeti.intervalIntegrable_perronIntegrand hy0.ne' hc0.ne' (-T) T)
        (TauCeti.intervalIntegrable_perronIntegrand one_ne_zero hc0.ne' (-T) T),
      norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hin := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -T) (b := T)
      (f := fun t : ℝ ↦ TauCeti.perronIntegrand y c t - TauCeti.perronIntegrand 1 c t)
      (C := (2 / T) * Real.exp 6)
      fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at ht
        set s : ℂ := (c : ℂ) + (t : ℂ) * I
        have hs0 : s ≠ 0 := fun h ↦ hc0.ne' (by simpa [s] using congrArg Complex.re h)
        have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
        have hs_ub : ‖s‖ ≤ 3 * T := (norm_add_le (c : ℂ) ((t : ℂ) * I)).trans
          (by simp [abs_of_pos hc0]; linarith [abs_le.mpr ⟨ht.1.le, ht.2⟩])
        have hz_ub : ‖(Real.log y : ℂ) * s‖ ≤ 6 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |Real.log y| * ‖s‖
              ≤ (2 / T) * (3 * T) := mul_le_mul hlogy hs_ub (norm_nonneg s) (by positivity)
            _ = 6 := by field_simp [hT0.ne']; ring
        rw [TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_one]
        change ‖(y : ℂ) ^ s / s - s⁻¹‖ ≤ _
        rw [div_eq_mul_inv, ← sub_one_mul, norm_mul, norm_inv,
          cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy0.ne'), ← ofReal_log hy0.le]
        calc ‖Complex.exp ((Real.log y : ℂ) * s) - 1‖ * ‖s‖⁻¹
            ≤ (‖(Real.log y : ℂ) * s‖ * Real.exp ‖(Real.log y : ℂ) * s‖) * ‖s‖⁻¹ :=
              mul_le_mul_of_nonneg_right (norm_cexp_sub_one_le _) (by positivity)
          _ = |Real.log y| * Real.exp ‖(Real.log y : ℂ) * s‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; field_simp [hs_pos.ne']
          _ ≤ (2 / T) * Real.exp 6 :=
              mul_le_mul hlogy (Real.exp_le_exp.mpr hz_ub) (Real.exp_pos _).le (by positivity)
    calc (2 * Real.pi)⁻¹ *
            ‖∫ t in -T..T, (TauCeti.perronIntegrand y c t - TauCeti.perronIntegrand 1 c t)‖
        ≤ (2 * Real.pi)⁻¹ * ((2 / T) * Real.exp 6 * |T - -T|) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = 2 * Real.exp 6 / Real.pi := by
          rw [show T - -T = 2 * T by ring, abs_of_pos (by positivity)]
          field_simp [hT0.ne', Real.pi_pos.ne']
  have hstep1 : ‖if γ < x then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
  have htri2 := norm_sub_le ((if γ < x then (1 : ℂ) else 0) - TauCeti.truncatedPerronKernel 1 c T)
    (TauCeti.truncatedPerronKernel y c T - TauCeti.truncatedPerronKernel 1 c T)
  rw [sub_sub_sub_cancel_right] at htri2
  linarith [norm_sub_le (if γ < x then (1 : ℂ) else 0) (TauCeti.truncatedPerronKernel 1 c T),
    TauCeti.norm_truncatedPerronKernel_one_le hc0.ne' T]

private lemma mem_Ico_zetaZeroCount_iff {k : ℕ} {u w : ℝ} :
    k ∈ Finset.Ico (zetaZeroCount u) (zetaZeroCount w) ↔ zetaZeroPosOrd k ∈ Set.Ico u w := by
  rw [Finset.mem_Ico, Set.mem_Ico]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨not_lt.mp (mt zetaZeroPosOrd_lt_iff_lt_zetaZeroCount.mp (not_lt.mpr h1)),
      zetaZeroPosOrd_lt_iff_lt_zetaZeroCount.mpr h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨not_lt.mp (mt zetaZeroPosOrd_lt_iff_lt_zetaZeroCount.mpr (not_lt.mpr h1)),
      zetaZeroPosOrd_lt_iff_lt_zetaZeroCount.mp h2⟩⟩

private lemma card_posOrd_shell_le {a d x : ℝ} (hx : 2 ≤ x) (hd : 0 ≤ d) (hax : a + d ≤ 3 * x) :
    ((Finset.Ico (zetaZeroCount a) (zetaZeroCount (a + d))).card : ℝ) ≤
      420 * (d + 1) * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlogx : (1 / 2 : ℝ) ≤ Real.log x := half_le_log_two.trans (Real.log_le_log two_pos hx)
  rw [Nat.card_Ico]
  by_cases had2 : a + d ≤ 2
  · rw [zetaZeroCount_eq_zero_of_le_fourteen (by linarith), Nat.zero_sub, Nat.cast_zero]
    positivity
  · push Not at had2
    have hza : zetaZeroCount a = zetaZeroCount (max 1 a) := by
      rcases le_total a 1 with ha1 | ha1
      · rw [max_eq_left ha1, zetaZeroCount_eq_zero_of_le_fourteen (by linarith),
          zetaZeroCount_eq_zero_of_le_fourteen (by norm_num)]
      · rw [max_eq_right ha1]
    have hcnt := zetaZeroCount_sub_le_of_le (le_max_left 1 a)
      (max_le (by linarith) (by linarith)) had2.le
    have hlog3x : Real.log (a + d) ≤ 4 * Real.log x := by
      refine (Real.log_le_log (by linarith) hax).trans ?_
      rw [Real.log_mul (by norm_num) hx0.ne']
      linarith [Real.log_three_lt_d9]
    have hdiff : a + d - max 1 a + 1 ≤ d + 1 := by linarith [le_max_right 1 a]
    rw [hza]
    calc ((zetaZeroCount (a + d) - zetaZeroCount (max 1 a) : ℕ) : ℝ)
        ≤ 105 * (a + d - max 1 a + 1) * Real.log (a + d) := hcnt
      _ ≤ (105 * (d + 1)) * (4 * Real.log x) :=
          mul_le_mul (by linarith) hlog3x (Real.log_nonneg (by linarith)) (by positivity)
      _ = 420 * (d + 1) * Real.log x := by ring

/-- General truncated Perron formula for `zetaZeroOrdExpSum x τ` valid across **all** `2 ≤ x`,
`2 ≤ T`, `1 < c ≤ 3`, and `τ ∈ ℝ` (without requiring `T > 2 * x` or `x ≠ γ`). -/
theorem exists_norm_zetaZeroOrdExpSum_sub_perron_integral_le_general :
    ∃ C : ℝ, 0 < C ∧ ∀ x T c τ : ℝ, 2 ≤ x → 2 ≤ T → 1 < c → c ≤ 3 →
      ‖zetaZeroOrdExpSum x τ -
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t in -T..T,
              secondaryZeta ((c : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
                ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))‖ ≤
        C * (x ^ c / ((c - 1) ^ 2 * T) + (x / T + 1) * Real.log x * Real.log T) := by
  obtain ⟨C_ser, hC_ser_pos, hC_ser⟩ := exists_tsum_zetaZeroPosOrd_rpow_neg_le
  set K₁ : ℝ := 2 + 2 * Real.exp 6 / Real.pi
  set C_out : ℝ := C_ser + 2520 * K₁ + 60000
  refine ⟨C_out, by positivity, fun x T c τ hx hT hc1 hc3 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hc0 : 0 < c := by linarith
  have hlogx : (1 / 2 : ℝ) ≤ Real.log x := half_le_log_two.trans (Real.log_le_log two_pos hx)
  have hlogT : (1 / 2 : ℝ) ≤ Real.log T := half_le_log_two.trans (Real.log_le_log two_pos hT)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [perron_integral_secondaryZeta_eq_tsum hx0 hc1 hT0.le τ]
  let a_step : ℕ → ℂ := fun k ↦
    if zetaZeroPosOrd k < x then (zetaZeroPosOrd k : ℂ) ^ (-(τ : ℂ) * I) else 0
  let a_ker : ℕ → ℂ := fun k ↦ (zetaZeroPosOrd k : ℂ) ^ (-(τ : ℂ) * I) *
    TauCeti.truncatedPerronKernel (x / zetaZeroPosOrd k) c T
  have hexp_tsum : zetaZeroOrdExpSum x τ = ∑' k : ℕ, a_step k := by
    rw [zetaZeroOrdExpSum_eq_sum_posOrd,
      tsum_eq_sum (s := Finset.range (zetaZeroCount x)) fun k hk ↦
        ite_eq_right_iff.mpr fun hlt ↦
          (hk (Finset.mem_range.mpr (zetaZeroPosOrd_lt_iff_lt_zetaZeroCount.mp hlt))).elim]
    exact Finset.sum_congr rfl fun k hk ↦
      (ite_eq_left_iff.mpr fun hge ↦
        (hge (zetaZeroPosOrd_lt_iff_lt_zetaZeroCount.mpr (Finset.mem_range.mp hk))).elim).symm
  have hsum_step : Summable a_step :=
    summable_of_ne_finset_zero (s := Finset.range (zetaZeroCount x)) fun k hk ↦
      ite_eq_right_iff.mpr fun hlt ↦
        (hk (Finset.mem_range.mpr (zetaZeroPosOrd_lt_iff_lt_zetaZeroCount.mp hlt))).elim
  have hsum_rpow : Summable (fun k : ℕ ↦ (zetaZeroPosOrd k) ^ (-c)) :=
    (summable_zetaZeroPosOrd_cpow (s := (c : ℂ)) (by simp [hc1])).norm.congr fun k ↦ by
      rw [norm_cpow_eq_rpow_re_of_pos (zetaZeroPosOrd_pos k), neg_re, ofReal_re]
  have hsum_ker : Summable a_ker := by
    rw [← summable_norm_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hsum_rpow.mul_left (T * x ^ c / (Real.pi * c)))
    have hγ := zetaZeroPosOrd_pos k
    have hnorm1 : ‖(zetaZeroPosOrd k : ℂ) ^ (-(τ : ℂ) * I)‖ = 1 := by
      rw [norm_cpow_eq_rpow_re_of_pos hγ]; simp
    rw [norm_mul, hnorm1, one_mul, TauCeti.truncatedPerronKernel_def, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hin := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -T) (b := T)
      (f := fun t : ℝ ↦ TauCeti.perronIntegrand (x / zetaZeroPosOrd k) c t)
      (C := (x ^ c / c) * (zetaZeroPosOrd k) ^ (-c)) fun t _ ↦ by
        calc ‖TauCeti.perronIntegrand (x / zetaZeroPosOrd k) c t‖
            = (x / zetaZeroPosOrd k) ^ c / Real.sqrt (c ^ 2 + t ^ 2) :=
              TauCeti.norm_perronIntegrand (div_pos hx0 hγ) c t
          _ ≤ (x / zetaZeroPosOrd k) ^ c / c :=
              div_le_div_of_nonneg_left (by positivity) hc0
                ((Real.sqrt_sq hc0.le).ge.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])))
          _ = (x ^ c / c) * (zetaZeroPosOrd k) ^ (-c) := by
              rw [div_eq_mul_inv x (zetaZeroPosOrd k),
                Real.mul_rpow hx0.le (inv_nonneg.mpr hγ.le), Real.inv_rpow hγ.le,
                ← Real.rpow_neg hγ.le]
              ring
    calc (2 * Real.pi)⁻¹ *
            ‖∫ t in -T..T, TauCeti.perronIntegrand (x / zetaZeroPosOrd k) c t‖
        ≤ (2 * Real.pi)⁻¹ * ((x ^ c / c) * (zetaZeroPosOrd k) ^ (-c) * |T - -T|) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = T * x ^ c / (Real.pi * c) * (zetaZeroPosOrd k) ^ (-c) := by
          rw [show T - -T = 2 * T by ring, abs_of_pos (by positivity)]
          field_simp [Real.pi_pos.ne', hc0.ne']
  let e : ℕ → ℝ := fun k ↦ ‖(if zetaZeroPosOrd k < x then (1 : ℂ) else 0) -
    TauCeti.truncatedPerronKernel (x / zetaZeroPosOrd k) c T‖
  have hnorm_sub : ∀ k : ℕ, ‖a_step k - a_ker k‖ = e k := fun k ↦ by
    have hfac : a_step k - a_ker k = (zetaZeroPosOrd k : ℂ) ^ (-(τ : ℂ) * I) *
        ((if zetaZeroPosOrd k < x then (1 : ℂ) else 0) -
          TauCeti.truncatedPerronKernel (x / zetaZeroPosOrd k) c T) := by
      dsimp [a_step, a_ker]; split_ifs <;> ring
    rw [hfac, norm_mul, norm_cpow_eq_rpow_re_of_pos (zetaZeroPosOrd_pos k)]; simp [e]
  have hsum_e : Summable e := (hsum_step.sub hsum_ker).norm.congr hnorm_sub
  rw [hexp_tsum, ← hsum_step.tsum_sub hsum_ker]
  refine (norm_tsum_le_tsum_norm (hsum_step.sub hsum_ker).norm).trans ?_
  rw [tsum_congr hnorm_sub]
  let S₁ : Finset ℕ := Finset.Ico (zetaZeroCount (x - x / T)) (zetaZeroCount (x + 2 * (x / T)))
  set M : ℕ := ⌊Real.log T / Real.log 2⌋₊ + 1
  have hT_lt_2M : T < (2 : ℝ) ^ M := by
    have h1 := (div_lt_iff₀ hlog2_pos).mp (show Real.log T / Real.log 2 < (M : ℝ) by
      dsimp [M]; push_cast; exact Nat.lt_floor_add_one _)
    rwa [← Real.log_pow, Real.log_lt_log_iff hT0 (by positivity)] at h1
  let dR : ℕ → ℝ := fun m ↦ min (x / 2) ((2 : ℝ) ^ m * (x / T))
  let S₂ : ℕ → Finset ℕ := fun m ↦
    Finset.Ico (zetaZeroCount (x - 2 * (2 : ℝ) ^ m * (x / T)))
      (zetaZeroCount (x - (2 : ℝ) ^ m * (x / T))) ∪
      Finset.Ico (zetaZeroCount (x + dR m)) (zetaZeroCount (x + 3 * dR m))
  let maj : ℕ → ℝ := fun k ↦ (if k ∈ S₁ then K₁ else 0) +
    (∑ m ∈ Finset.range M, if k ∈ S₂ m then 4 * ((2 : ℝ) ^ m)⁻¹ else 0) +
    (x ^ c / T) * (zetaZeroPosOrd k) ^ (-c)
  have he_le_maj : ∀ k : ℕ, e k ≤ maj k := fun k ↦ by
    set γ : ℝ := zetaZeroPosOrd k
    have hγ0 : 0 < γ := zetaZeroPosOrd_pos k
    have hm1_nn : 0 ≤ if k ∈ S₁ then K₁ else 0 := by split_ifs <;> positivity
    have hm2_nn : 0 ≤ ∑ m ∈ Finset.range M, if k ∈ S₂ m then 4 * ((2 : ℝ) ^ m)⁻¹ else 0 :=
      Finset.sum_nonneg fun m _ ↦ by split_ifs <;> positivity
    have hm3_nn : 0 ≤ (x ^ c / T) * γ ^ (-c) := by positivity
    by_cases h1 : |γ - x| ≤ x / T
    · have hkS1 : k ∈ S₁ := mem_Ico_zetaZeroCount_iff.mpr
        ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2, div_pos hx0 hT0]⟩
      dsimp [maj]; simp only [hkS1, ↓reduceIte]
      linarith [norm_step_sub_kernel_le_of_close hx hT hc1 hc3 h1]
    · push Not at h1
      have hγ_ne : γ ≠ x := fun h ↦ by simp [h] at h1; linarith [div_pos hx0 hT0]
      have hstep_eq : (if γ < x then (1 : ℂ) else 0) = TauCeti.perronStep (x / γ) := by
        rcases lt_or_gt_of_ne hγ_ne with hlt | hgt
        · simp only [hlt, ↓reduceIte]
          exact (TauCeti.perronStep_of_one_lt ((one_lt_div hγ0).mpr hlt)).symm
        · simp only [hgt.not_gt, ↓reduceIte]
          exact (TauCeti.perronStep_of_lt_one ((div_lt_one hγ0).mpr hgt)).symm
      have he_ker : e k ≤ (x / γ) ^ c / (Real.pi * T * |Real.log (x / γ)|) := by
        dsimp [e]; rw [hstep_eq, norm_sub_rev]
        exact TauCeti.norm_truncatedPerronKernel_sub_step_le (div_pos hx0 hγ0)
          (div_ne_one_of_ne hγ_ne.symm) hc0 hT0
      by_cases h2 : |γ - x| ≤ x / 2
      · have hγ_lo : x / 2 ≤ γ := by linarith [(abs_le.mp h2).1]
        have hγ_hi : γ ≤ 3 * x / 2 := by linarith [(abs_le.mp h2).2]
        have hy_c : (x / γ) ^ c ≤ 8 :=
          ((Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hγ0).mpr (by linarith)) hc0.le).trans
            (Real.rpow_le_rpow_of_exponent_le one_le_two hc3)).trans_eq (by norm_num)
        have hlog_lb : (2 / 3) * (|γ - x| / x) ≤ |Real.log (x / γ)| := by
          rcases lt_or_gt_of_ne hγ_ne with hlt | hgt
          · rw [abs_of_pos (Real.log_pos ((one_lt_div hγ0).mpr hlt)),
              abs_of_neg (sub_neg.mpr hlt), neg_sub]
            have hl := Real.log_le_sub_one_of_pos (div_pos hγ0 hx0)
            have hlog_inv : Real.log (γ / x) = -Real.log (x / γ) := by
              rw [← inv_div, Real.log_inv]
            rw [hlog_inv, show γ / x - 1 = -((x - γ) / x) by field_simp [hx0.ne']; ring] at hl
            linarith [div_pos (sub_pos.mpr hlt) hx0]
          · rw [abs_of_neg (Real.log_neg (div_pos hx0 hγ0) ((div_lt_one hγ0).mpr hgt)),
              abs_of_pos (sub_pos.mpr hgt), ← Real.log_inv, inv_div]
            have hl := Real.log_le_sub_one_of_pos (div_pos hx0 hγ0)
            have hlog_inv : Real.log (x / γ) = -Real.log (γ / x) := by
              rw [← inv_div, Real.log_inv]
            rw [hlog_inv, show x / γ - 1 = -((γ - x) / γ) by field_simp [hγ0.ne']; ring] at hl
            have h23 : (2 / 3) * ((γ - x) / x) ≤ (γ - x) / γ := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hγ0]; nlinarith [sub_pos.mpr hgt]
            linarith
        have he_mid : e k ≤ 4 * ((x / T) / |γ - x|) := by
          have habs_pos : 0 < |γ - x| := abs_pos.mpr (sub_ne_zero.mpr hγ_ne)
          have hden_pos : 0 < Real.pi * T * ((2 / 3) * (|γ - x| / x)) := by positivity
          calc e k
              ≤ (x / γ) ^ c / (Real.pi * T * |Real.log (x / γ)|) := he_ker
            _ ≤ 8 / (Real.pi * T * ((2 / 3) * (|γ - x| / x))) :=
                div_le_div₀ (by norm_num) hy_c hden_pos
                  (mul_le_mul_of_nonneg_left hlog_lb (by positivity))
            _ = (12 / Real.pi) * ((x / T) / |γ - x|) := by
                field_simp [Real.pi_pos.ne', hT0.ne', hx0.ne', sub_ne_zero.mpr hγ_ne]; ring
            _ ≤ 4 * ((x / T) / |γ - x|) :=
                mul_le_mul_of_nonneg_right
                  ((div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])) (by positivity)
        set r : ℝ := |γ - x| / (x / T)
        let A_set := (Finset.range M).filter (fun m ↦ (2 : ℝ) ^ m < r)
        have h0_mem : 0 ∈ A_set := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by positivity), by simpa using (one_lt_div (by positivity)).mpr h1⟩
        set m₀ : ℕ := A_set.max' ⟨0, h0_mem⟩
        have hm₀_mem : m₀ ∈ A_set := Finset.max'_mem A_set ⟨0, h0_mem⟩
        obtain ⟨hm₀_lt_M, hm₀_lo⟩ := Finset.mem_filter.mp hm₀_mem
        rw [Finset.mem_range] at hm₀_lt_M
        have hm₀_hi : r ≤ (2 : ℝ) ^ (m₀ + 1) := by
          by_contra hgt; push Not at hgt
          have hm1_lt_M : m₀ + 1 < M := by
            by_contra hge; push Not at hge
            have hr_le : r ≤ T / 2 :=
              (div_le_div_of_nonneg_right h2 (by positivity)).trans_eq
                (by field_simp [hx0.ne', hT0.ne'])
            have hpow_ge : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (m₀ + 1) :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
            linarith
          exact Nat.not_succ_le_self m₀ (Finset.le_max' A_set (m₀ + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1_lt_M, hgt⟩))
        have hlo_m : (2 : ℝ) ^ m₀ * (x / T) < |γ - x| := (lt_div_iff₀ (by positivity)).mp hm₀_lo
        have hhi_m : |γ - x| ≤ 2 * (2 : ℝ) ^ m₀ * (x / T) := by
          simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using
            (div_le_iff₀ (by positivity)).mp hm₀_hi
        have hk_shell : k ∈ S₂ m₀ := by
          rw [Finset.mem_union]; rcases lt_or_gt_of_ne hγ_ne with hlt | hgt
          · left; rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hlo_m hhi_m
            exact mem_Ico_zetaZeroCount_iff.mpr ⟨by linarith, by linarith⟩
          · right; rw [abs_of_pos (sub_pos.mpr hgt)] at hlo_m hhi_m h2
            have hdR_eq : dR m₀ = (2 : ℝ) ^ m₀ * (x / T) := min_eq_right (by linarith)
            exact mem_Ico_zetaZeroCount_iff.mpr ⟨by linarith [hdR_eq],
              by rw [hdR_eq]; linarith [mul_pos (pow_pos two_pos m₀) (div_pos hx0 hT0)]⟩
        have he_m₀ : e k ≤ 4 * ((2 : ℝ) ^ m₀)⁻¹ := by
          have habs_pos : 0 < |γ - x| := abs_pos.mpr (sub_ne_zero.mpr hγ_ne)
          calc e k
              ≤ 4 * ((x / T) / |γ - x|) := he_mid
            _ ≤ 4 * ((x / T) / ((2 : ℝ) ^ m₀ * (x / T))) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left (by positivity) (by positivity) hlo_m.le)
                  (by norm_num)
            _ = 4 * ((2 : ℝ) ^ m₀)⁻¹ := by congr 1; field_simp [(div_pos hx0 hT0).ne']
        have hle_sum : 4 * ((2 : ℝ) ^ m₀)⁻¹ ≤
            ∑ m ∈ Finset.range M, if k ∈ S₂ m then 4 * ((2 : ℝ) ^ m)⁻¹ else 0 := by
          have h1 := Finset.single_le_sum
            (f := fun m : ℕ ↦ if k ∈ S₂ m then 4 * ((2 : ℝ) ^ m)⁻¹ else 0)
            (fun m _ ↦ by split_ifs <;> positivity) (Finset.mem_range.mpr hm₀_lt_M)
          simpa only [hk_shell, ↓reduceIte] using h1
        dsimp [maj]; linarith
      · push Not at h2
        have hlog_lb3 : (1 / 3 : ℝ) ≤ |Real.log (x / γ)| := by
          rcases lt_or_gt_of_ne hγ_ne with hlt | hgt
          · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at h2
            have h2xy : 2 < x / γ := (lt_div_iff₀ hγ0).mpr (by linarith)
            rw [abs_of_pos (Real.log_pos (one_lt_two.trans h2xy))]
            linarith [half_le_log_two, Real.log_le_log two_pos h2xy.le]
          · rw [abs_of_pos (sub_pos.mpr hgt)] at h2
            have h32 : 3 / 2 < γ / x := (div_lt_div_iff₀ two_pos hx0).mpr (by linarith)
            rw [abs_of_neg (Real.log_neg (div_pos hx0 hγ0) ((div_lt_one hγ0).mpr hgt)),
              ← Real.log_inv, inv_div]
            have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
            rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv] at hl
            linarith [Real.log_le_log (by norm_num) h32.le]
        have he_tail : e k ≤ (x ^ c / T) * γ ^ (-c) := by
          calc e k
              ≤ (x / γ) ^ c / (Real.pi * T * |Real.log (x / γ)|) := he_ker
            _ ≤ (x / γ) ^ c / (Real.pi * T * (1 / 3)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (mul_le_mul_of_nonneg_left hlog_lb3 (by positivity))
            _ = (3 / Real.pi) * ((x ^ c / T) * γ ^ (-c)) := by
                rw [div_eq_mul_inv x γ, Real.mul_rpow hx0.le (inv_nonneg.mpr hγ0.le),
                  Real.inv_rpow hγ0.le, ← Real.rpow_neg hγ0.le]
                field_simp [Real.pi_pos.ne', hT0.ne']
            _ ≤ 1 * ((x ^ c / T) * γ ^ (-c)) :=
                mul_le_mul_of_nonneg_right
                  ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])) (by positivity)
            _ = (x ^ c / T) * γ ^ (-c) := one_mul _
        dsimp [maj]; linarith
  have hs_m1 : Summable (fun k : ℕ ↦ if k ∈ S₁ then K₁ else 0) :=
    summable_of_ne_finset_zero (s := S₁) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ (hk h).elim
  have hs_m2e : ∀ m : ℕ, Summable (fun k : ℕ ↦ if k ∈ S₂ m then 4 * ((2 : ℝ) ^ m)⁻¹ else 0) :=
    fun m ↦ summable_of_ne_finset_zero (s := S₂ m) fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ (hk h).elim
  have hs_m2 : Summable (fun k : ℕ ↦ ∑ m ∈ Finset.range M,
      if k ∈ S₂ m then 4 * ((2 : ℝ) ^ m)⁻¹ else 0) := summable_sum fun m _ ↦ hs_m2e m
  have hs_m3 := hsum_rpow.mul_left (x ^ c / T)
  have htsum_le := Summable.tsum_le_tsum he_le_maj hsum_e ((hs_m1.add hs_m2).add hs_m3)
  rw [(hs_m1.add hs_m2).tsum_add hs_m3, hs_m1.tsum_add hs_m2,
    Summable.tsum_finsetSum (fun m _ ↦ hs_m2e m), tsum_mul_left] at htsum_le
  have hB1 : (∑' k : ℕ, if k ∈ S₁ then K₁ else 0) ≤
      2520 * K₁ * ((x / T + 1) * Real.log x * Real.log T) := by
    rw [tsum_eq_sum (s := S₁) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ (hk h).elim,
      Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    have hcard : (S₁.card : ℝ) ≤ 1260 * (x / T + 1) * Real.log x := by
      have hc := card_posOrd_shell_le (a := x - x / T) (d := 3 * (x / T)) hx (by positivity)
        (by linarith [div_le_self hx0.le (by linarith : 1 ≤ T)])
      rw [show x - x / T + 3 * (x / T) = x + 2 * (x / T) by ring] at hc
      exact hc.trans (by nlinarith [div_pos hx0 hT0])
    calc (S₁.card : ℝ) * K₁
        ≤ (1260 * (x / T + 1) * Real.log x) * K₁ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (1260 * K₁ * ((x / T + 1) * Real.log x)) * 1 := by ring
      _ ≤ (1260 * K₁ * ((x / T + 1) * Real.log x)) * (2 * Real.log T) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2520 * K₁ * ((x / T + 1) * Real.log x * Real.log T) := by ring
  have hB2 : (∑ m ∈ Finset.range M, ∑' k : ℕ,
      if k ∈ S₂ m then 4 * ((2 : ℝ) ^ m)⁻¹ else 0) ≤
      60000 * ((x / T + 1) * Real.log x * Real.log T) := by
    have hshell : ∀ m ∈ Finset.range M,
        (∑' k : ℕ, if k ∈ S₂ m then 4 * ((2 : ℝ) ^ m)⁻¹ else 0) ≤
          15000 * (x / T + 1) * Real.log x := fun m _ ↦ by
      rw [tsum_eq_sum (s := S₂ m) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ (hk h).elim,
        Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      have hcu : ((S₂ m).card : ℝ) ≤ 1260 * ((2 : ℝ) ^ m * (x / T) + 1) * Real.log x := by
        dsimp [S₂]
        set IL := Finset.Ico (zetaZeroCount (x - 2 * (2 : ℝ) ^ m * (x / T)))
          (zetaZeroCount (x - (2 : ℝ) ^ m * (x / T)))
        set IR := Finset.Ico (zetaZeroCount (x + dR m)) (zetaZeroCount (x + 3 * dR m))
        have hu : ((IL ∪ IR).card : ℝ) ≤ (IL.card : ℝ) + (IR.card : ℝ) := by
          exact_mod_cast Finset.card_union_le IL IR
        have hcL := card_posOrd_shell_le (a := x - 2 * (2 : ℝ) ^ m * (x / T))
          (d := (2 : ℝ) ^ m * (x / T)) hx (by positivity)
          (by linarith [mul_nonneg (pow_nonneg zero_le_two m) (div_nonneg hx0.le hT0.le)])
        rw [show x - 2 * (2 : ℝ) ^ m * (x / T) + (2 : ℝ) ^ m * (x / T) =
          x - (2 : ℝ) ^ m * (x / T) by ring] at hcL
        change (IL.card : ℝ) ≤ _ at hcL
        have hcR := card_posOrd_shell_le (a := x + dR m) (d := 2 * dR m) hx
          (mul_nonneg zero_le_two (le_min (by positivity) (by positivity)))
          (by linarith [min_le_left (x / 2) ((2 : ℝ) ^ m * (x / T))])
        rw [show x + dR m + 2 * dR m = x + 3 * dR m by ring] at hcR
        change (IR.card : ℝ) ≤ _ at hcR
        have hdR_le : dR m ≤ (2 : ℝ) ^ m * (x / T) := min_le_right _ _
        nlinarith [mul_nonneg (pow_nonneg zero_le_two m) (div_nonneg hx0.le hT0.le)]
      have hp0 : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
      have hinv1 : ((2 : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      calc ((S₂ m).card : ℝ) * (4 * ((2 : ℝ) ^ m)⁻¹)
          ≤ (1260 * ((2 : ℝ) ^ m * (x / T) + 1) * Real.log x) * (4 * ((2 : ℝ) ^ m)⁻¹) :=
            mul_le_mul_of_nonneg_right hcu (by positivity)
        _ = 5040 * (x / T + ((2 : ℝ) ^ m)⁻¹) * Real.log x := by field_simp [hp0.ne']; ring
        _ ≤ 15000 * (x / T + 1) * Real.log x := by nlinarith [div_pos hx0 hT0]
    have hM_le : (M : ℝ) ≤ 4 * Real.log T := by
      have hfl : (⌊Real.log T / Real.log 2⌋₊ : ℝ) ≤ Real.log T / Real.log 2 :=
        Nat.floor_le (by positivity)
      have hdiv2 : Real.log T / Real.log 2 ≤ 2 * Real.log T := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith [half_le_log_two]
      dsimp [M]; push_cast; linarith
    calc (∑ m ∈ Finset.range M, ∑' k : ℕ, if k ∈ S₂ m then 4 * ((2 : ℝ) ^ m)⁻¹ else 0)
        ≤ ∑ _m ∈ Finset.range M, (15000 * (x / T + 1) * Real.log x) := Finset.sum_le_sum hshell
      _ = (M : ℝ) * (15000 * (x / T + 1) * Real.log x) := by simp
      _ ≤ (4 * Real.log T) * (15000 * (x / T + 1) * Real.log x) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = 60000 * ((x / T + 1) * Real.log x * Real.log T) := by ring
  have hB3 : (x ^ c / T) * (∑' k : ℕ, (zetaZeroPosOrd k) ^ (-c)) ≤
      C_ser * (x ^ c / ((c - 1) ^ 2 * T)) := by
    calc (x ^ c / T) * (∑' k : ℕ, (zetaZeroPosOrd k) ^ (-c))
        ≤ (x ^ c / T) * (C_ser / (c - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (hC_ser c hc1 hc3) (by positivity)
      _ = C_ser * (x ^ c / ((c - 1) ^ 2 * T)) := by
          field_simp [sub_ne_zero.mpr hc1.ne', hT0.ne']
  refine htsum_le.trans ?_; dsimp [C_out]
  nlinarith [(by positivity : 0 ≤ x ^ c / ((c - 1) ^ 2 * T)),
    (by positivity : 0 ≤ (x / T + 1) * Real.log x * Real.log T), (by positivity : 0 < K₁)]

/-- Truncated Perron formula for `zetaZeroOrdExpSum x τ` in the regime `2 * x < T` (`2 ≤ x`,
`1 < c ≤ 3`, `τ ∈ ℝ`), yielding the error scale `x ^ c / ((c - 1) ^ 2 * T) + log x * log T`. -/
theorem exists_norm_zetaZeroOrdExpSum_sub_perron_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x T c τ : ℝ, 2 ≤ x → 2 * x < T → 1 < c → c ≤ 3 →
      ‖zetaZeroOrdExpSum x τ -
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t in -T..T,
              secondaryZeta ((c : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
                ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))‖ ≤
        C * (x ^ c / ((c - 1) ^ 2 * T) + Real.log x * Real.log T) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_zetaZeroOrdExpSum_sub_perron_integral_le_general
  refine ⟨2 * C₀, by positivity, fun x T c τ hx hxT hc1 hc3 ↦ ?_⟩
  have hT0 : 0 < T := by linarith
  have hx_div_T : x / T + 1 ≤ 2 := by
    have h1 : x / T ≤ 1 := (div_le_one hT0).mpr (by linarith)
    linarith
  have hlog_nn : 0 ≤ Real.log x * Real.log T :=
    mul_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
  have hprod : (x / T + 1) * Real.log x * Real.log T ≤ 2 * (Real.log x * Real.log T) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hx_div_T hlog_nn
  refine (hC₀ x T c τ hx (by linarith) hc1 hc3).trans ?_
  nlinarith [(by positivity : 0 ≤ x ^ c / ((c - 1) ^ 2 * T))]

end Papers.arxiv_2505_14228
