module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Buijsman, "Average weighted ratio of
   consecutive level spacings for infinite-dimensional orthogonal random matrices",
   arXiv:2508.14172 (v2), https://arxiv.org/abs/2508.14172v2, DOI:
   https://doi.org/10.1103/ny3r-6cmg. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14172.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Wigner Surmise Spacing and Ratio Integral Identities

Analytical normalization, unit-mean, explicit ensemble specialization, and logarithmic ratio
expectation identities for the two-dimensional Wigner surmise spacing densities
$P_{W,\beta}(s) = A_\beta s^\beta e^{-B_\beta s^2}$ and the three-dimensional Wigner
surmise-inspired ratio density $P_{W,1}(r)$ in the orthogonal symmetry class.

## Main declarations

* `Papers.arxiv_2508_14172.wignerSpacingParamB_pos`: positivity $0 < B_\beta$ ($\beta > -1$).
* `Papers.arxiv_2508_14172.wignerSpacingParamA_pos`: positivity $0 < A_\beta$ ($\beta > -1$).
* `Papers.arxiv_2508_14172.wignerSpacingDensity_integral_eq_one`: unit integral of $P_{W,\beta}$.
* `Papers.arxiv_2508_14172.wignerSpacingDensity_mean_eq_one`: unit mean spacing of $P_{W,\beta}$.
* `Papers.arxiv_2508_14172.wignerSpacingDensity_one_eq`: closed form for $P_{W,1}(s)$.
* `Papers.arxiv_2508_14172.wignerSpacingDensity_four_eq`: closed form for $P_{W,4}(s)$.
* `Papers.arxiv_2508_14172.expectedWeightedRatio_wignerSpacing_orthogonal`:
  $\langle q \rangle_s = \frac{4}{3} + \ln(3\pi / 16)$.
* `Papers.arxiv_2508_14172.wignerRatioDensity_one_integral_eq_one`: unit integral of $P_{W,1}(r)$.
* `Papers.arxiv_2508_14172.expectedWeightedRatio_wignerRatio_orthogonal`:
  $\langle q \rangle_r = \frac{3}{2} - \ln 2$.

## Source correspondence

Corresponds to `average-ratio.tex` (`arXiv:2508.14172v2`):
* Eq. (5): `wignerSpacingParamB_pos`, `wignerSpacingParamA_pos`,
  `wignerSpacingDensity_integral_eq_one`, `wignerSpacingDensity_mean_eq_one`,
  `wignerSpacingDensity_one_eq`, `wignerSpacingDensity_four_eq`.
* Eq. (6): `expectedWeightedRatio_wignerSpacing_orthogonal`.
* Eqs. (8)–(9): `wignerRatioDensity_one_integral_eq_one`,
  `expectedWeightedRatio_wignerRatio_orthogonal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_14172

open Filter MeasureTheory Set
open scoped Topology

/-! ### Two-Dimensional Wigner Surmise Parameters, Normalization, and Mean Spacing -/

/-- Strict positivity $0 < B_\beta$ of the Wigner surmise scale parameter for $\beta > -1$. -/
theorem wignerSpacingParamB_pos {β : ℝ} (hβ : -1 < β) : 0 < wignerSpacingParamB β := by
  rw [wignerSpacingParamB_def]
  have h1 : 0 < Real.Gamma ((β + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma ((β + 2) / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Strict positivity $0 < A_\beta$ of the Wigner surmise normalization constant for
$\beta > -1$. -/
theorem wignerSpacingParamA_pos {β : ℝ} (hβ : -1 < β) : 0 < wignerSpacingParamA β := by
  rw [wignerSpacingParamA_def]
  have h1 : 0 < Real.Gamma ((β + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hB : 0 < wignerSpacingParamB β := wignerSpacingParamB_pos hβ
  positivity

/-- Unit normalization $\int_0^\infty P_{W,\beta}(s)\,ds = 1$ of the two-dimensional Wigner
surmise spacing density for $\beta > -1$. -/
theorem wignerSpacingDensity_integral_eq_one {β : ℝ} (hβ : -1 < β) :
    ∫ s in Set.Ioi (0 : ℝ), wignerSpacingDensity β s = 1 := by
  have hcongr : ∫ s in Set.Ioi (0 : ℝ), wignerSpacingDensity β s = wignerSpacingParamA β *
      ∫ s in Set.Ioi (0 : ℝ), s ^ β * Real.exp (-wignerSpacingParamB β * s ^ (2 : ℝ)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [wignerSpacingDensity_def, Real.rpow_two]; ring
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hβ (wignerSpacingParamB_pos hβ),
    wignerSpacingParamA_def]
  have hB : 0 < wignerSpacingParamB β := wignerSpacingParamB_pos hβ
  have hG : Real.Gamma ((β + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpow : (wignerSpacingParamB β) ^ ((β + 1) / 2) *
      (wignerSpacingParamB β) ^ (-(β + 1) / 2) = 1 := by
    rw [← Real.rpow_add hB]; ring_nf; exact Real.rpow_zero _
  have halg : 2 * (wignerSpacingParamB β) ^ ((β + 1) / 2) / Real.Gamma ((β + 1) / 2) *
      ((wignerSpacingParamB β) ^ (-(β + 1) / 2) * (1 / 2) * Real.Gamma ((β + 1) / 2)) =
    ((wignerSpacingParamB β) ^ ((β + 1) / 2) * (wignerSpacingParamB β) ^ (-(β + 1) / 2)) *
      (Real.Gamma ((β + 1) / 2) / Real.Gamma ((β + 1) / 2)) := by ring
  rw [halg, hpow, div_self hG, mul_one]

/-- Unit mean level spacing $\int_0^\infty s\,P_{W,\beta}(s)\,ds = 1$ of the two-dimensional
Wigner surmise spacing density for $\beta > -1$. -/
theorem wignerSpacingDensity_mean_eq_one {β : ℝ} (hβ : -1 < β) :
    ∫ s in Set.Ioi (0 : ℝ), s * wignerSpacingDensity β s = 1 := by
  have hcongr : ∫ s in Set.Ioi (0 : ℝ), s * wignerSpacingDensity β s = wignerSpacingParamA β *
      ∫ s in Set.Ioi (0 : ℝ), s ^ (β + 1) * Real.exp (-wignerSpacingParamB β * s ^ (2 : ℝ)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [wignerSpacingDensity_def, Real.rpow_add hs, Real.rpow_one, Real.rpow_two]; ring
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith : -1 < β + 1)
    (wignerSpacingParamB_pos hβ), wignerSpacingParamA_def]
  have hB : 0 < wignerSpacingParamB β := wignerSpacingParamB_pos hβ
  have hG1 : 0 < Real.Gamma ((β + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma ((β + 2) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hBhalf : (wignerSpacingParamB β) ^ (-(1 / 2 : ℝ)) =
      Real.Gamma ((β + 1) / 2) / Real.Gamma ((β + 2) / 2) := by
    rw [wignerSpacingParamB_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num; rw [Real.rpow_neg_one, inv_div]
  have hpow : (wignerSpacingParamB β) ^ ((β + 1) / 2) *
      (wignerSpacingParamB β) ^ (-((β + 1) + 1) / 2) =
      Real.Gamma ((β + 1) / 2) / Real.Gamma ((β + 2) / 2) := by
    rw [← Real.rpow_add hB,
      show (β + 1) / 2 + -((β + 1) + 1) / 2 = -(1 / 2 : ℝ) by ring, hBhalf]
  rw [show ((β + 1) + 1) / 2 = (β + 2) / 2 by ring]
  have halg : 2 * (wignerSpacingParamB β) ^ ((β + 1) / 2) / Real.Gamma ((β + 1) / 2) *
      ((wignerSpacingParamB β) ^ (-((β + 1) + 1) / 2) * (1 / 2) * Real.Gamma ((β + 2) / 2)) =
    ((wignerSpacingParamB β) ^ ((β + 1) / 2) * (wignerSpacingParamB β) ^ (-((β + 1) + 1) / 2)) *
      (Real.Gamma ((β + 2) / 2) / Real.Gamma ((β + 1) / 2)) := by ring
  rw [halg, hpow]; field_simp [hG1.ne', hG2.ne']

/-! ### Explicit Wigner Surmise Densities for $\beta = 1$ and $\beta = 4$ -/

private lemma gamma_three_halves : Real.Gamma (3 / 2) = (1 / 2) * Real.sqrt Real.pi := by
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
private lemma gamma_five_halves : Real.Gamma (5 / 2) = (3 / 4) * Real.sqrt Real.pi := by
  rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_three_halves]; ring
private lemma wignerSpacingParamB_one : wignerSpacingParamB 1 = Real.pi / 4 := by
  rw [wignerSpacingParamB_def]; norm_num [gamma_three_halves]
  rw [mul_pow, Real.sq_sqrt Real.pi_nonneg]; ring
private lemma wignerSpacingParamB_four : wignerSpacingParamB 4 = 64 / (9 * Real.pi) := by
  have hG3 : Real.Gamma 3 = 2 := by simp
  rw [wignerSpacingParamB_def]; norm_num [gamma_five_halves, hG3]
  rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_nonneg]; ring

private lemma wignerSpacingParamA_four :
    wignerSpacingParamA 4 = (2 : ℝ) ^ 18 / ((3 : ℝ) ^ 6 * Real.pi ^ 3) := by
  rw [wignerSpacingParamA_def, wignerSpacingParamB_four]; norm_num [gamma_five_halves]
  have hpos : 0 < 64 / (9 * Real.pi) := by positivity
  have hsqrt : Real.sqrt (64 / (9 * Real.pi)) = 8 / (3 * Real.sqrt Real.pi) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    calc 64 / (9 * Real.pi) = 64 / (9 * (Real.sqrt Real.pi) ^ 2) := by
          rw [Real.sq_sqrt Real.pi_nonneg]
      _ = 8 / (3 * Real.sqrt Real.pi) * (8 / (3 * Real.sqrt Real.pi)) := by ring
  rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_two,
    ← Real.sqrt_eq_rpow, hsqrt]
  have hs : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc
    2 * ((64 / (9 * Real.pi)) ^ 2 * (8 / (3 * Real.sqrt Real.pi))) / (3 / 4 * Real.sqrt Real.pi) =
      262144 / (729 * Real.pi ^ 2 * (Real.sqrt Real.pi) ^ 2) := by
        field_simp [Real.pi_ne_zero, hs]; norm_num
    _ = 262144 / (729 * Real.pi ^ 3) := by rw [Real.sq_sqrt Real.pi_nonneg]; ring

/-- Explicit two-dimensional Wigner surmise spacing density
$P_{W,1}(s) = \frac{\pi}{2} s e^{-\frac{\pi}{4} s^2}$ for the orthogonal ensemble. -/
theorem wignerSpacingDensity_one_eq (s : ℝ) :
    wignerSpacingDensity 1 s = (Real.pi / 2) * s * Real.exp (-(Real.pi / 4) * s ^ 2) := by
  rw [wignerSpacingDensity_def, wignerSpacingParamA_def, wignerSpacingParamB_one, Real.rpow_one]
  norm_num [gamma_three_halves]; left; ring

/-- Explicit two-dimensional Wigner surmise spacing density
$P_{W,4}(s) = \frac{2^{18}}{3^6 \pi^3} s^4 e^{-\frac{64}{9\pi} s^2}$ for the symplectic ensemble. -/
theorem wignerSpacingDensity_four_eq (s : ℝ) :
    wignerSpacingDensity 4 s =
      ((2 : ℝ) ^ 18 / ((3 : ℝ) ^ 6 * Real.pi ^ 3)) * s ^ 4 *
        Real.exp (-(64 / (9 * Real.pi)) * s ^ 2) := by
  rw [wignerSpacingDensity_def, wignerSpacingParamA_four, wignerSpacingParamB_four,
    ← Real.rpow_natCast s 4]
  norm_num

/-! ### Orthogonal Expected Weighted Ratio from Two-Dimensional Wigner Surmise -/

private lemma abs_log_le_rpow_add_id {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    |Real.log u| ≤ (2 / a) * u ^ (-a / 2) + u := by
  rcases le_or_gt 1 u with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hlog : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu).trans (by linarith)
    have hnonneg : 0 ≤ (2 / a) * u ^ (-a / 2) := by positivity
    linarith
  · rw [abs_of_nonpos (Real.log_nonpos hu.le h1.le)]
    have hlog1 : 1 - (u ^ (a / 2))⁻¹ ≤ Real.log (u ^ (a / 2)) :=
      Real.one_sub_inv_le_log_of_pos (Real.rpow_pos_of_pos hu _)
    rw [Real.log_rpow hu, ← Real.rpow_neg hu.le] at hlog1
    have hlog2 : -Real.log u ≤ (2 / a) * (u ^ (-(a / 2)) - 1) := by
      have : -Real.log u = (2 / a) * (-(a / 2 * Real.log u)) := by field_simp [ha.ne']
      rw [this]; gcongr; linarith
    have hpos : 0 ≤ 2 / a := by positivity
    have hsub : (2 / a) * (u ^ (-(a / 2)) - 1) ≤ (2 / a) * u ^ (-a / 2) := by
      rw [show -(a / 2) = -a / 2 by ring]; nlinarith
    linarith

private lemma integrableOn_rpow_mul_exp_neg_mul_log {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-B * u) * Real.log u) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (a / 2 - 1) * Real.exp (-B * u)) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a / 2 - 1) zero_lt_one hB
  have h2 : IntegrableOn (fun u : ℝ ↦ u ^ a * Real.exp (-B * u)) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a) zero_lt_one hB
  refine ((h1.const_mul (2 / a)).add h2).mono' (by fun_prop) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hupos : 0 < u := hu
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hupos _), abs_of_pos (Real.exp_pos _)]
  have hr1 : u ^ (a - 1) * u ^ (-a / 2) = u ^ (a / 2 - 1) := by rw [← Real.rpow_add hupos]; ring_nf
  have hr2 : u ^ (a - 1) * u = u ^ a := by rw [← Real.rpow_add_one hupos.ne', sub_add_cancel]
  calc
    u ^ (a - 1) * Real.exp (-B * u) * |Real.log u| ≤
      u ^ (a - 1) * Real.exp (-B * u) * ((2 / a) * u ^ (-a / 2) + u) :=
        mul_le_mul_of_nonneg_left (abs_log_le_rpow_add_id ha hupos)
          (mul_nonneg (Real.rpow_nonneg hupos.le _) (Real.exp_nonneg _))
    _ = _ := by dsimp; rw [← hr1, ← hr2]; ring

private lemma integral_rpow_mul_exp_neg_mul_log {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-B * u) * Real.log u =
      B ^ (-a) * (deriv Real.Gamma a - Real.log B * Real.Gamma a) := by
  have hGammaDeriv :
      deriv Real.Gamma a = ∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t) * Real.log t := by
    rw [(Real.hasDerivAt_Gamma_of_pos ha).deriv]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  have hsub : ∫ u in Set.Ioi (0 : ℝ),
      (B * u) ^ (a - 1) * Real.exp (-(B * u)) * Real.log (B * u) = B⁻¹ * deriv Real.Gamma a := by
    simpa [hGammaDeriv] using integral_comp_mul_left_Ioi
      (fun t ↦ t ^ (a - 1) * Real.exp (-t) * Real.log t) 0 hB
  have hint0 : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-B * u)) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a - 1) zero_lt_one hB
  have hint0_val :
      ∫ u in Set.Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-B * u) = B ^ (-a) * Real.Gamma a := by
    simpa [sub_add_cancel] using
      integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (by linarith : -1 < a - 1) hB
  have hBcancel : B ^ (a - 1) * B ^ (-a) = B⁻¹ := by
    rw [← Real.rpow_add hB, ← Real.rpow_neg_one]; ring_nf
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), (B * u) ^ (a - 1) * Real.exp (-(B * u)) * Real.log (B * u) =
      B⁻¹ * Real.log B * Real.Gamma a +
        B ^ (a - 1) * ∫ u in Set.Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-B * u) * Real.log u := by
    calc
      ∫ u in Set.Ioi (0 : ℝ), (B * u) ^ (a - 1) * Real.exp (-(B * u)) * Real.log (B * u) =
        ∫ u in Set.Ioi (0 : ℝ), ((B ^ (a - 1) * Real.log B) * (u ^ (a - 1) * Real.exp (-B * u)) +
            B ^ (a - 1) * (u ^ (a - 1) * Real.exp (-B * u) * Real.log u)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
          rw [Real.mul_rpow hB.le hu.le, Real.log_mul hB.ne' hu.ne', show -(B * u) = -B * u by ring]
          ring
      _ = (∫ u in Set.Ioi (0 : ℝ), (B ^ (a - 1) * Real.log B) * (u ^ (a - 1) * Real.exp (-B * u))) +
          ∫ u in Set.Ioi (0 : ℝ), B ^ (a - 1) * (u ^ (a - 1) * Real.exp (-B * u) * Real.log u) :=
        integral_add (hint0.const_mul _) ((integrableOn_rpow_mul_exp_neg_mul_log ha hB).const_mul _)
      _ = _ := by rw [integral_const_mul, integral_const_mul, hint0_val, ← hBcancel]; ring
  rw [hsub] at hsplit
  have hmul : B ^ (a - 1) * ∫ u in Set.Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-B * u) * Real.log u =
      B⁻¹ * (deriv Real.Gamma a - Real.log B * Real.Gamma a) := by linarith
  calc
    ∫ u in Set.Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-B * u) * Real.log u =
      (B ^ (a - 1))⁻¹ * (B ^ (a - 1) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-B * u) * Real.log u) := by
        rw [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hB _).ne']
    _ = B ^ (-a) * (deriv Real.Gamma a - Real.log B * Real.Gamma a) := by
        rw [hmul, ← Real.rpow_neg hB.le, ← Real.rpow_neg_one, ← mul_assoc, ← Real.rpow_add hB]
        ring_nf

private lemma deriv_real_gamma_eq_digamma_mul {a : ℝ} (ha : 0 < a) :
    deriv Real.Gamma a = (Complex.digamma a).re * Real.Gamma a := by
  have hcd : HasDerivAt Complex.Gamma (Complex.digamma a * Complex.Gamma a) a := by
    have hd := (Complex.hasDerivAt_Gamma_of_re_pos (s := a) (by simpa using ha)).differentiableAt
    have hne : Complex.Gamma (a : ℂ) ≠ 0 := by
      rw [Complex.Gamma_ofReal]; exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos ha).ne'
    rw [Complex.digamma_def, logDeriv_apply, div_mul_cancel₀ _ hne]; exact hd.hasDerivAt
  have hrd : HasDerivAt Real.Gamma ((Complex.digamma a).re * Real.Gamma a) a := by
    convert hcd.real_of_complex using 1
    · ext x; simp [Real.Gamma]
    · rw [Complex.Gamma_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  exact hrd.deriv

private lemma digamma_five_halves_re : (Complex.digamma ((5 : ℝ) / 2)).re =
    -2 * Real.log 2 - Real.eulerMascheroniConstant + 8 / 3 := by
  have h32 : Complex.digamma ((3 : ℝ) / 2) =
      -2 * Complex.log 2 - Real.eulerMascheroniConstant + 2 := by
    rw [show ((3 : ℝ) / 2 : ℂ) = (1 / 2 : ℂ) + 1 by push_cast; ring,
      Complex.digamma_apply_add_one (1 / 2) (fun m h ↦ by
        have hre := congr_arg Complex.re h; norm_num at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]), Complex.digamma_one_half]; norm_num
  have h52 : Complex.digamma ((5 : ℝ) / 2) =
      -2 * Complex.log 2 - Real.eulerMascheroniConstant + 8 / 3 := by
    rw [show ((5 : ℝ) / 2 : ℂ) = ((3 : ℝ) / 2) + 1 by push_cast; ring,
      Complex.digamma_apply_add_one ((3 : ℝ) / 2) (fun m h ↦ by
        have hre := congr_arg Complex.re h; norm_num at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]), h32]; norm_num; ring
  have hlog2 : (Complex.log 2).re = Real.log 2 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num), Complex.ofReal_re]
  rw [h52]; simp [hlog2]

private lemma integrableOn_wignerSpacingDensity_mul_log {β : ℝ} (hβ : -1 < β) :
    IntegrableOn (fun s : ℝ ↦ wignerSpacingDensity β s * Real.log s) (Set.Ioi 0) := by
  have hA : 0 < wignerSpacingParamA β := wignerSpacingParamA_pos hβ
  have hB : 0 < wignerSpacingParamB β := wignerSpacingParamB_pos hβ
  have h1 := (integrableOn_rpow_mul_exp_neg_mul_sq hB (by linarith : -1 < (β - 1) / 2)).const_mul
    (wignerSpacingParamA β * (2 / (β + 1)))
  have h2 := (integrableOn_rpow_mul_exp_neg_mul_sq hB (by linarith : -1 < β + 1)).const_mul
    (wignerSpacingParamA β)
  refine (h1.add h2).mono' ?_ ?_
  · simp_rw [wignerSpacingDensity_def]; fun_prop
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
    have hspos : 0 < s := hs
    rw [Real.norm_eq_abs, wignerSpacingDensity_def, abs_mul, abs_mul, abs_mul,
      abs_of_pos hA, abs_of_pos (Real.rpow_pos_of_pos hspos _), abs_of_pos (Real.exp_pos _)]
    have hr1 : s ^ β * s ^ (-(β + 1) / 2) = s ^ ((β - 1) / 2) := by
      rw [← Real.rpow_add hspos]; ring_nf
    have hr2 : s ^ β * s = s ^ (β + 1) := by rw [← Real.rpow_add_one hspos.ne']
    calc
      wignerSpacingParamA β * s ^ β * Real.exp (-wignerSpacingParamB β * s ^ 2) * |Real.log s| ≤
        wignerSpacingParamA β * s ^ β * Real.exp (-wignerSpacingParamB β * s ^ 2) *
          ((2 / (β + 1)) * s ^ (-(β + 1) / 2) + s) :=
          mul_le_mul_of_nonneg_left (abs_log_le_rpow_add_id (by linarith) hspos)
            (mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hspos.le _)) (Real.exp_nonneg _))
      _ = _ := by dsimp; rw [← hr1, ← hr2]; ring

private lemma integral_wignerSpacingDensity_mul_log {β : ℝ} (hβ : -1 < β) :
    ∫ s in Set.Ioi (0 : ℝ), wignerSpacingDensity β s * Real.log s =
      (1 / 2) * ((Complex.digamma ((β + 1) / 2)).re - Real.log (wignerSpacingParamB β)) := by
  have hB : 0 < wignerSpacingParamB β := wignerSpacingParamB_pos hβ
  have ha : 0 < (β + 1) / 2 := by linarith
  have hG : Real.Gamma ((β + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hsub : ∫ s in Set.Ioi (0 : ℝ), wignerSpacingDensity β s * Real.log s =
      (wignerSpacingParamA β / 4) * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((β + 1) / 2 - 1) * Real.exp (-wignerSpacingParamB β * u) * Real.log u := by
    rw [← integral_const_mul, ← integral_comp_rpow_Ioi_of_pos (g := fun u ↦
      (wignerSpacingParamA β / 4) *
        (u ^ ((β + 1) / 2 - 1) * Real.exp (-wignerSpacingParamB β * u) * Real.log u)) zero_lt_two]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [wignerSpacingDensity_def, smul_eq_mul, ← Real.rpow_mul hs.le,
      show (2 : ℝ) * ((β + 1) / 2 - 1) = β - 1 by ring,
      show s ^ (2 - 1 : ℝ) = s by norm_num, Real.log_rpow hs, Real.rpow_two]
    have hspow : s * s ^ (β - 1) = s ^ β := by
      rw [mul_comm, ← Real.rpow_add_one hs.ne', sub_add_cancel]
    calc
      wignerSpacingParamA β * s ^ β * Real.exp (-wignerSpacingParamB β * s ^ 2) * Real.log s =
        (wignerSpacingParamA β * (s * s ^ (β - 1)) *
          Real.exp (-wignerSpacingParamB β * s ^ 2)) * Real.log s := by rw [hspow]
      _ = (2 * s) * (wignerSpacingParamA β / 4 *
          (s ^ (β - 1) * Real.exp (-wignerSpacingParamB β * s ^ 2) * ((2 : ℝ) * Real.log s))) := by
          ring
  rw [hsub, integral_rpow_mul_exp_neg_mul_log ha hB, deriv_real_gamma_eq_digamma_mul ha,
    wignerSpacingParamA_def]
  have hpow : (wignerSpacingParamB β) ^ ((β + 1) / 2) *
      (wignerSpacingParamB β) ^ (-((β + 1) / 2)) = 1 := by
    rw [← Real.rpow_add hB, add_neg_cancel, Real.rpow_zero]
  have hcast : (((β + 1) / 2 : ℝ) : ℂ) = ((β : ℂ) + 1) / 2 := by push_cast; ring
  rw [hcast]
  have halg : 2 * (wignerSpacingParamB β) ^ ((β + 1) / 2) / Real.Gamma ((β + 1) / 2) / 4 *
      ((wignerSpacingParamB β) ^ (-((β + 1) / 2)) *
        ((Complex.digamma (((β : ℂ) + 1) / 2)).re * Real.Gamma ((β + 1) / 2) -
          Real.log (wignerSpacingParamB β) * Real.Gamma ((β + 1) / 2))) =
    (1 / 2) * ((wignerSpacingParamB β) ^ ((β + 1) / 2) *
        (wignerSpacingParamB β) ^ (-((β + 1) / 2))) *
      (Real.Gamma ((β + 1) / 2) / Real.Gamma ((β + 1) / 2)) *
      ((Complex.digamma (((β : ℂ) + 1) / 2)).re - Real.log (wignerSpacingParamB β)) := by ring
  rw [halg, hpow, div_self hG]; ring

/-- Two-dimensional Wigner surmise estimate
$\langle q \rangle_s = \frac{4}{3} + \ln(3\pi / 16)$ for the average logarithmically weighted
ratio of consecutive level spacings in the orthogonal ensemble. -/
theorem expectedWeightedRatio_wignerSpacing_orthogonal :
    expectedWeightedRatioFromSpacingDensities (wignerSpacingDensity 1) (wignerSpacingDensity 4) =
      4 / 3 + Real.log (3 * Real.pi / 16) := by
  rw [expectedWeightedRatioFromSpacingDensities_def]
  have hw4 : IntegrableOn (wignerSpacingDensity 4) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_sq
      (wignerSpacingParamB_pos (by norm_num : (-1 : ℝ) < 4))
      (by norm_num : (-1 : ℝ) < 4)).const_mul (wignerSpacingParamA 4))
      (fun s _ ↦ by rw [wignerSpacingDensity_def]; ring) measurableSet_Ioi
  have hlog2 := hw4.const_mul (Real.log 2)
  have h4 := integrableOn_wignerSpacingDensity_mul_log (by norm_num : (-1 : ℝ) < 4)
  have hint4 : IntegrableOn
      (fun s : ℝ ↦ ((1 / 2 : ℝ) * wignerSpacingDensity 4 (s / 2)) * Real.log s) (Set.Ioi 0) := by
    have hind := ((integrable_indicator_iff measurableSet_Ioi).2
      (hlog2.add h4)).comp_mul_left' (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have hhalf : IntegrableOn (fun s : ℝ ↦
        Real.log 2 * wignerSpacingDensity 4 (s / 2) +
          wignerSpacingDensity 4 (s / 2) * Real.log (s / 2)) (Set.Ioi 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioi]; convert hind using 1
      ext s; by_cases hs : s ∈ Set.Ioi (0 : ℝ)
      · have hs2' : (1 / 2 : ℝ) * s ∈ Set.Ioi (0 : ℝ) := by
          rw [Set.mem_Ioi]; linarith [mem_Ioi.mp hs]
        rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs2', div_eq_inv_mul, one_div]; rfl
      · have hs2' : (1 / 2 : ℝ) * s ∉ Set.Ioi (0 : ℝ) := by rw [Set.mem_Ioi] at hs ⊢; linarith
        rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs2']
    refine IntegrableOn.congr_fun (hhalf.const_mul (1 / 2)) (fun s hs ↦ ?_) measurableSet_Ioi
    rw [show s = 2 * (s / 2) by ring, Real.log_mul (by norm_num) (by linarith [mem_Ioi.mp hs]),
      show 2 * (s / 2) / 2 = s / 2 by ring]; ring
  have hsplit : ∫ s in Set.Ioi (0 : ℝ),
      ((1 / 2 : ℝ) * wignerSpacingDensity 4 (s / 2) - wignerSpacingDensity 1 s) * Real.log s =
      (∫ s in Set.Ioi (0 : ℝ), ((1 / 2 : ℝ) * wignerSpacingDensity 4 (s / 2)) * Real.log s) -
        ∫ s in Set.Ioi (0 : ℝ), wignerSpacingDensity 1 s * Real.log s := by
    rw [← integral_sub hint4 (integrableOn_wignerSpacingDensity_mul_log (by norm_num))]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  have hterm4 :
      ∫ s in Set.Ioi (0 : ℝ), ((1 / 2 : ℝ) * wignerSpacingDensity 4 (s / 2)) * Real.log s =
        Real.log 2 + ∫ u in Set.Ioi (0 : ℝ), wignerSpacingDensity 4 u * Real.log u := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ wignerSpacingDensity 4 u * Real.log (2 * u)) 0 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [mul_zero, smul_eq_mul] at hcomp
    calc
      ∫ s in Set.Ioi (0 : ℝ), ((1 / 2 : ℝ) * wignerSpacingDensity 4 (s / 2)) * Real.log s =
        (1 / 2 : ℝ) * ∫ s in Set.Ioi (0 : ℝ),
          wignerSpacingDensity 4 ((1 / 2 : ℝ) * s) * Real.log (2 * ((1 / 2 : ℝ) * s)) := by
          rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          rw [show s / 2 = (1 / 2 : ℝ) * s by ring, show 2 * ((1 / 2 : ℝ) * s) = s by ring]; ring
      _ = ∫ u in Set.Ioi (0 : ℝ),
            (Real.log 2 * wignerSpacingDensity 4 u + wignerSpacingDensity 4 u * Real.log u) := by
          rw [hcomp, ← mul_assoc]; norm_num
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
          rw [Real.log_mul (by norm_num) hu.ne']; ring
      _ = _ := by
          rw [integral_add hlog2 h4, integral_const_mul,
            wignerSpacingDensity_integral_eq_one (by norm_num), mul_one]
  rw [hsplit, hterm4, integral_wignerSpacingDensity_mul_log (by norm_num : (-1 : ℝ) < 4),
    integral_wignerSpacingDensity_mul_log (by norm_num : (-1 : ℝ) < 1)]
  norm_num
  have h52' : Complex.digamma ((5 : ℂ) / 2) = Complex.digamma ((5 : ℝ) / 2) := by push_cast; rfl
  have h1re : (Complex.digamma 1).re = -Real.eulerMascheroniConstant := by
    rw [Complex.digamma_one, Complex.neg_re, Complex.ofReal_re]
  rw [h52', digamma_five_halves_re, h1re, wignerSpacingParamB_four, wignerSpacingParamB_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog_diff : Real.log (Real.pi / 4) - Real.log (64 / (9 * Real.pi)) =
      2 * Real.log (3 * Real.pi / 16) := by
    rw [← Real.log_div (by positivity) (by positivity),
      show (Real.pi / 4) / (64 / (9 * Real.pi)) = (3 * Real.pi / 16) ^ 2 by
        field_simp [hpi.ne']; ring, Real.log_pow]; norm_num
  set L1 := Real.log (Real.pi / 4); set L4 := Real.log (64 / (9 * Real.pi))
  set L3 := Real.log (3 * Real.pi / 16); linarith

/-! ### Three-Dimensional Wigner Surmise-Inspired Orthogonal Ratio Integrals -/

private def wignerQuad (r : ℝ) : ℝ := 1 + r + r ^ 2
private lemma wignerQuad_pos (r : ℝ) : 0 < wignerQuad r := by
  dsimp [wignerQuad]; nlinarith [sq_nonneg (r + 1 / 2)]
private lemma sqrt_wignerQuad_pos (r : ℝ) : 0 < Real.sqrt (wignerQuad r) :=
  Real.sqrt_pos.mpr (wignerQuad_pos r)
private lemma hasDerivAt_wignerQuad (r : ℝ) : HasDerivAt wignerQuad (2 * r + 1) r := by
  convert ((hasDerivAt_id r).const_add 1).add ((hasDerivAt_id r).pow 2) using 1
  · ext x; simp [wignerQuad]
  · simp; ring
private lemma hasDerivAt_sqrt_wignerQuad (r : ℝ) :
    HasDerivAt (fun x ↦ Real.sqrt (wignerQuad x))
      ((2 * r + 1) / (2 * Real.sqrt (wignerQuad r))) r :=
  (hasDerivAt_wignerQuad r).sqrt (wignerQuad_pos r).ne'
private noncomputable def wignerRatioOneAntideriv (r : ℝ) : ℝ :=
  -(3 / 4) * ((2 * r + 1) / (wignerQuad r * Real.sqrt (wignerQuad r)) -
    (1 / 3) * ((2 * r + 1) / Real.sqrt (wignerQuad r)) + 2 / 3)

private lemma wignerRatioDensity_one_eq (r : ℝ) :
    wignerRatioDensity 1 wignerRatioNormConstOne r =
      (27 / 8) * ((r + r ^ 2) / (wignerQuad r ^ 2 * Real.sqrt (wignerQuad r))) := by
  rw [wignerRatioDensity_def, wignerRatioNormConstOne_def, Real.rpow_one]
  have hpow : (wignerQuad r) ^ (1 + (3 / 2 : ℝ) * 1) =
      wignerQuad r ^ 2 * Real.sqrt (wignerQuad r) := by
    rw [show 1 + (3 / 2 : ℝ) * 1 = 2 + 1 / 2 by norm_num, Real.rpow_add (wignerQuad_pos r),
      Real.rpow_two, ← Real.sqrt_eq_rpow]
  rw [show 1 + r + r ^ 2 = wignerQuad r from rfl, hpow]; ring

private lemma hasDerivAt_wignerRatioOneAntideriv (r : ℝ) :
    HasDerivAt wignerRatioOneAntideriv (wignerRatioDensity 1 wignerRatioNormConstOne r) r := by
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul 2).add_const 1
  have hd1 : HasDerivAt (fun x ↦ (2 * x + 1) / Real.sqrt (wignerQuad x))
      (3 / (2 * wignerQuad r * Real.sqrt (wignerQuad r))) r := by
    convert hnum.div (hasDerivAt_sqrt_wignerQuad r) (sqrt_wignerQuad_pos r).ne' using 1
    have hsq : Real.sqrt (wignerQuad r) ^ 2 = wignerQuad r := Real.sq_sqrt (wignerQuad_pos r).le
    field_simp [(wignerQuad_pos r).ne', (sqrt_wignerQuad_pos r).ne']
    rw [hsq]; dsimp [wignerQuad]; ring
  have hd2 : HasDerivAt (fun x ↦ (2 * x + 1) / (wignerQuad x * Real.sqrt (wignerQuad x)))
      ((1 - 8 * r - 8 * r ^ 2) / (2 * wignerQuad r ^ 2 * Real.sqrt (wignerQuad r))) r := by
    have hden := (hasDerivAt_wignerQuad r).mul (hasDerivAt_sqrt_wignerQuad r)
    convert hnum.div hden (mul_ne_zero (wignerQuad_pos r).ne' (sqrt_wignerQuad_pos r).ne') using 1
    dsimp; have hS : Real.sqrt (wignerQuad r) ≠ 0 := (sqrt_wignerQuad_pos r).ne'
    set S := Real.sqrt (wignerQuad r)
    have hsq : S ^ 2 = 1 + r + r ^ 2 := Real.sq_sqrt (wignerQuad_pos r).le
    have hQ : wignerQuad r = S ^ 2 := hsq.symm
    rw [hQ]; field_simp [hS]; linear_combination -4 * hsq
  have hd := ((hd2.sub (hd1.const_mul (1 / 3))).add_const (2 / 3)).const_mul (-(3 / 4))
  convert hd using 1
  · ext x; simp [wignerRatioOneAntideriv]
  · rw [wignerRatioDensity_one_eq]
    field_simp [(wignerQuad_pos r).ne', (sqrt_wignerQuad_pos r).ne']
    dsimp [wignerQuad]; ring

private lemma tendsto_inv_sq_add_inv : Tendsto (fun r : ℝ ↦ r⁻¹ ^ 2 + r⁻¹) atTop (𝓝 0) := by
  simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
private lemma tendsto_inv_quad : Tendsto (fun r : ℝ ↦ r⁻¹ ^ 2 + r⁻¹ + 1) atTop (𝓝 1) := by
  simpa using tendsto_inv_sq_add_inv.add (tendsto_const_nhds (x := (1 : ℝ)))
private lemma tendsto_two_add_inv : Tendsto (fun r : ℝ ↦ (2 : ℝ) + r⁻¹) atTop (𝓝 2) := by
  simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
private lemma tendsto_sqrt_inv_quad :
    Tendsto (fun r : ℝ ↦ Real.sqrt (r⁻¹ ^ 2 + r⁻¹ + 1)) atTop (𝓝 1) := by
  simpa using tendsto_inv_quad.sqrt
private lemma sqrt_wignerQuad_of_pos {r : ℝ} (hr : 0 < r) :
    Real.sqrt (wignerQuad r) = r * Real.sqrt (r⁻¹ ^ 2 + r⁻¹ + 1) := by
  have hQ : wignerQuad r = r ^ 2 * (r⁻¹ ^ 2 + r⁻¹ + 1) := by
    dsimp [wignerQuad]; field_simp [hr.ne']
  rw [hQ, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
private lemma tendsto_two_mul_add_one_div_sqrt_wignerQuad :
    Tendsto (fun r : ℝ ↦ (2 * r + 1) / Real.sqrt (wignerQuad r)) atTop (𝓝 2) := by
  have hq := tendsto_two_add_inv.div tendsto_sqrt_inv_quad one_ne_zero; rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
  have hrpos : 0 < r := hr; dsimp only [Pi.div_apply]; rw [sqrt_wignerQuad_of_pos hrpos]
  field_simp [hrpos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < r⁻¹ ^ 2 + r⁻¹ + 1)).ne']
private lemma tendsto_wignerRatioOneAntideriv_atTop :
    Tendsto wignerRatioOneAntideriv atTop (𝓝 0) := by
  have hterm1 := tendsto_two_mul_add_one_div_sqrt_wignerQuad
  have hinvQ : Tendsto (fun r : ℝ ↦ (wignerQuad r)⁻¹) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_atTop_mono (fun r ↦ ?_) tendsto_id)
    dsimp [wignerQuad]; nlinarith [sq_nonneg r]
  have hterm2 : Tendsto
      (fun r : ℝ ↦ (2 * r + 1) / (wignerQuad r * Real.sqrt (wignerQuad r))) atTop (𝓝 0) := by
    have : (fun r : ℝ ↦ (2 * r + 1) / (wignerQuad r * Real.sqrt (wignerQuad r))) =
        fun r ↦ ((2 * r + 1) / Real.sqrt (wignerQuad r)) * (wignerQuad r)⁻¹ := by ext r; ring
    rw [this]; simpa using hterm1.mul hinvQ
  unfold wignerRatioOneAntideriv
  convert ((hterm2.sub (hterm1.const_mul (1 / 3))).add
    (tendsto_const_nhds (x := (2 / 3 : ℝ)))).const_mul (-(3 / 4)) using 2; norm_num

/-- Unit normalization $\int_0^\infty P_{W,1}(r)\,dr = 1$ of the three-dimensional Wigner
surmise-inspired ratio density in the orthogonal ensemble. -/
theorem wignerRatioDensity_one_integral_eq_one :
    ∫ r in Set.Ioi (0 : ℝ), wignerRatioDensity 1 wignerRatioNormConstOne r = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun r _ ↦ hasDerivAt_wignerRatioOneAntideriv r)
    (fun r hr ↦ by
      rw [wignerRatioDensity_one_eq]; have hrpos : 0 < r := hr
      have hQ : 0 < wignerQuad r := wignerQuad_pos r
      have hS : 0 < Real.sqrt (wignerQuad r) := sqrt_wignerQuad_pos r; positivity)
    tendsto_wignerRatioOneAntideriv_atTop]
  unfold wignerRatioOneAntideriv wignerQuad; norm_num

private lemma wignerEulerPlus_pos (r : ℝ) : 0 < 2 * r + 1 + 2 * Real.sqrt (wignerQuad r) := by
  have hS : 0 < Real.sqrt (wignerQuad r) := sqrt_wignerQuad_pos r
  by_cases hr : 0 ≤ 2 * r + 1
  · linarith
  · push Not at hr
    have hsq : (-(2 * r + 1)) ^ 2 < (2 * Real.sqrt (wignerQuad r)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (wignerQuad_pos r).le]; dsimp [wignerQuad]; nlinarith
    nlinarith

private lemma wignerEulerMinus_pos (r : ℝ) : 0 < 1 - r + 2 * Real.sqrt (wignerQuad r) := by
  have hS : 0 < Real.sqrt (wignerQuad r) := sqrt_wignerQuad_pos r
  by_cases hr : 0 ≤ 1 - r
  · linarith
  · push Not at hr
    have hsq : (-(1 - r)) ^ 2 < (2 * Real.sqrt (wignerQuad r)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (wignerQuad_pos r).le]; dsimp [wignerQuad]; nlinarith
    nlinarith

private noncomputable def wignerRatioPsi (r : ℝ) : ℝ :=
  (1 / 2) * Real.log (2 * r + 1 + 2 * Real.sqrt (wignerQuad r)) -
    (1 / 2) * Real.log (1 - r + 2 * Real.sqrt (wignerQuad r)) -
    (3 / 2) * (r / Real.sqrt (wignerQuad r))

private lemma hasDerivAt_wignerRatioPsi {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt wignerRatioPsi (wignerRatioOneAntideriv r / (1 + r)) r := by
  have hplus : HasDerivAt (fun x ↦ Real.log (2 * x + 1 + 2 * Real.sqrt (wignerQuad x)))
      (1 / Real.sqrt (wignerQuad r)) r := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 r := by
      simpa using ((hasDerivAt_id r).const_mul 2).add_const 1
    have hinner : HasDerivAt (fun x ↦ 2 * x + 1 + 2 * Real.sqrt (wignerQuad x))
        (2 + 2 * ((2 * r + 1) / (2 * Real.sqrt (wignerQuad r)))) r :=
      hlin.add ((hasDerivAt_sqrt_wignerQuad r).const_mul 2)
    convert hinner.log (wignerEulerPlus_pos r).ne' using 1
    have hS : Real.sqrt (wignerQuad r) ≠ 0 := (sqrt_wignerQuad_pos r).ne'
    rw [div_eq_div_iff hS (wignerEulerPlus_pos r).ne']; field_simp [hS]; ring
  have hminus : HasDerivAt (fun x ↦ Real.log (1 - x + 2 * Real.sqrt (wignerQuad x)))
      ((Real.sqrt (wignerQuad r) - 1) / ((1 + r) * Real.sqrt (wignerQuad r))) r := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
      convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r) using 1
      · rfl
      · norm_num
    have hinner : HasDerivAt (fun x ↦ 1 - x + 2 * Real.sqrt (wignerQuad x))
        (-1 + 2 * ((2 * r + 1) / (2 * Real.sqrt (wignerQuad r)))) r :=
      hlin.add ((hasDerivAt_sqrt_wignerQuad r).const_mul 2)
    convert hinner.log (wignerEulerMinus_pos r).ne' using 1
    have hS : Real.sqrt (wignerQuad r) ≠ 0 := (sqrt_wignerQuad_pos r).ne'
    have hsq : Real.sqrt (wignerQuad r) ^ 2 = 1 + r + r ^ 2 := Real.sq_sqrt (wignerQuad_pos r).le
    rw [div_eq_div_iff (mul_ne_zero (by linarith) hS) (wignerEulerMinus_pos r).ne']
    field_simp [hS]; set S := Real.sqrt (wignerQuad r); linear_combination 2 * hsq
  have hrat : HasDerivAt (fun x ↦ x / Real.sqrt (wignerQuad x))
      ((r + 2) / (2 * wignerQuad r * Real.sqrt (wignerQuad r))) r := by
    convert (hasDerivAt_id r).div (hasDerivAt_sqrt_wignerQuad r)
      (sqrt_wignerQuad_pos r).ne' using 1
    · rfl
    · have hsq : Real.sqrt (wignerQuad r) ^ 2 = wignerQuad r := Real.sq_sqrt (wignerQuad_pos r).le
      field_simp [(wignerQuad_pos r).ne', (sqrt_wignerQuad_pos r).ne']
      rw [hsq]; dsimp [wignerQuad]; ring
  have hd := ((hplus.const_mul (1 / 2)).sub (hminus.const_mul (1 / 2))).sub (hrat.const_mul (3 / 2))
  convert hd using 1
  · ext x; simp [wignerRatioPsi]
  · unfold wignerRatioOneAntideriv
    have hS : Real.sqrt (wignerQuad r) ≠ 0 := (sqrt_wignerQuad_pos r).ne'
    have h1r : 1 + r ≠ 0 := by linarith
    set S := Real.sqrt (wignerQuad r)
    have hsq : S ^ 2 = 1 + r + r ^ 2 := Real.sq_sqrt (wignerQuad_pos r).le
    have hQ : wignerQuad r = S ^ 2 := hsq.symm
    rw [hQ]; field_simp [hS, h1r]; linear_combination -12 * hsq

private noncomputable def wignerRatioLogAntideriv (r : ℝ) : ℝ :=
  Real.log (1 + r) * wignerRatioOneAntideriv r - wignerRatioPsi r

private lemma tendsto_wignerRatioPsi_atTop :
    Tendsto wignerRatioPsi atTop (𝓝 (Real.log 2 - 3 / 2)) := by
  have hratio : Tendsto (fun r : ℝ ↦
      (2 * r + 1 + 2 * Real.sqrt (wignerQuad r)) / (1 - r + 2 * Real.sqrt (wignerQuad r)))
      atTop (𝓝 4) := by
    have hnum : Tendsto (fun r : ℝ ↦ 2 + r⁻¹ + 2 * Real.sqrt (r⁻¹ ^ 2 + r⁻¹ + 1)) atTop (𝓝 4) := by
      convert tendsto_two_add_inv.add (tendsto_sqrt_inv_quad.const_mul 2) using 1; norm_num
    have hden : Tendsto (fun r : ℝ ↦ r⁻¹ - 1 + 2 * Real.sqrt (r⁻¹ ^ 2 + r⁻¹ + 1)) atTop (𝓝 1) := by
      have hlin : Tendsto (fun r : ℝ ↦ r⁻¹ - 1) atTop (𝓝 (-1)) := by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).sub (tendsto_const_nhds (x := (1 : ℝ)))
      convert hlin.add (tendsto_sqrt_inv_quad.const_mul 2) using 1; norm_num
    have hq := hnum.div hden one_ne_zero; rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
    have hrpos : 0 < r := hr; dsimp only [Pi.div_apply]; rw [sqrt_wignerQuad_of_pos hrpos]
    have hM : 1 - r + 2 * (r * Real.sqrt (r⁻¹ ^ 2 + r⁻¹ + 1)) ≠ 0 := by
      rw [← sqrt_wignerQuad_of_pos hrpos]; exact (wignerEulerMinus_pos r).ne'
    have hD : r⁻¹ - 1 + 2 * Real.sqrt (r⁻¹ ^ 2 + r⁻¹ + 1) ≠ 0 := by
      intro h0; apply hM
      calc 1 - r + 2 * (r * Real.sqrt (r⁻¹ ^ 2 + r⁻¹ + 1)) =
            r * (r⁻¹ - 1 + 2 * Real.sqrt (r⁻¹ ^ 2 + r⁻¹ + 1)) := by field_simp [hrpos.ne']
        _ = 0 := by rw [h0, mul_zero]
    rw [div_eq_div_iff hD hM]; field_simp [hrpos.ne']
  have hlog_part : Tendsto (fun r : ℝ ↦
      (1 / 2) * Real.log (2 * r + 1 + 2 * Real.sqrt (wignerQuad r)) -
        (1 / 2) * Real.log (1 - r + 2 * Real.sqrt (wignerQuad r))) atTop (𝓝 (Real.log 2)) := by
    have hlog4 := (hratio.log (by norm_num)).const_mul (1 / 2)
    have h4eq : (1 / 2 : ℝ) * Real.log 4 = Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; ring
    rw [h4eq] at hlog4
    refine hlog4.congr fun r ↦ ?_
    rw [Real.log_div (wignerEulerPlus_pos r).ne' (wignerEulerMinus_pos r).ne']; ring
  have htail : Tendsto (fun r : ℝ ↦ r / Real.sqrt (wignerQuad r)) atTop (𝓝 1) := by
    have hsqrt : Tendsto (fun r : ℝ ↦ (Real.sqrt (r⁻¹ ^ 2 + r⁻¹ + 1))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_sqrt_inv_quad.inv₀ (by norm_num)
    refine hsqrt.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
    have hrpos : 0 < r := hr; rw [sqrt_wignerQuad_of_pos hrpos]
    field_simp [hrpos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < r⁻¹ ^ 2 + r⁻¹ + 1)).ne']
  unfold wignerRatioPsi; convert hlog_part.sub (htail.const_mul (3 / 2)) using 2; norm_num

private lemma tendsto_log_one_add_mul_wignerRatioOneAntideriv_atTop :
    Tendsto (fun r : ℝ ↦ Real.log (1 + r) * wignerRatioOneAntideriv r) atTop (𝓝 0) := by
  have hlog : Tendsto (fun r : ℝ ↦ Real.log (1 + r) / (1 + r)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_neg_one, div_eq_mul_inv] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hshift : Tendsto (fun r : ℝ ↦ 1 + r) atTop atTop := by
      simpa [add_comm] using tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    exact hbase.comp hshift
  have hbound : Tendsto (fun r : ℝ ↦ (1 + r) * wignerRatioOneAntideriv r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦
        (1 + r) * ((2 * r + 1) / (wignerQuad r * Real.sqrt (wignerQuad r)))) atTop (𝓝 0) := by
      have : (fun r : ℝ ↦ (1 + r) * ((2 * r + 1) / (wignerQuad r * Real.sqrt (wignerQuad r)))) =
          fun r ↦ ((2 * r + 1) / Real.sqrt (wignerQuad r)) * ((1 + r) / wignerQuad r) := by
        ext r; ring
      rw [this]
      have hq : Tendsto (fun r : ℝ ↦ (1 + r) / wignerQuad r) atTop (𝓝 0) := by
        have hdiv := tendsto_inv_sq_add_inv.div tendsto_inv_quad one_ne_zero; rw [zero_div] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
        have hrpos : 0 < r := hr; dsimp [wignerQuad]; field_simp [hrpos.ne']
      simpa using tendsto_two_mul_add_one_div_sqrt_wignerQuad.mul hq
    have h2' : Tendsto
        (fun r : ℝ ↦ (1 + r) * ((2 * r + 1) / Real.sqrt (wignerQuad r) - 2)) atTop (𝓝 0) := by
      have hrew : ∀ r : ℝ, (1 + r) * ((2 * r + 1) / Real.sqrt (wignerQuad r) - 2) = -3 *
          ((1 + r) / (Real.sqrt (wignerQuad r) * (2 * r + 1 + 2 * Real.sqrt (wignerQuad r)))) := by
        intro r; have hS : Real.sqrt (wignerQuad r) ≠ 0 := (sqrt_wignerQuad_pos r).ne'
        have hsq : Real.sqrt (wignerQuad r) ^ 2 = 1 + r + r ^ 2 :=
          Real.sq_sqrt (wignerQuad_pos r).le
        rw [← mul_div_assoc, eq_div_iff (mul_ne_zero hS (wignerEulerPlus_pos r).ne')]
        field_simp [hS]; set S := Real.sqrt (wignerQuad r)
        linear_combination -(4 + 4 * r) * hsq
      simp_rw [hrew]
      have hq : Tendsto (fun r : ℝ ↦ (1 + r) /
          (Real.sqrt (wignerQuad r) * (2 * r + 1 + 2 * Real.sqrt (wignerQuad r)))) atTop (𝓝 0) := by
        have hden : Tendsto (fun r : ℝ ↦
            Real.sqrt (r⁻¹ ^ 2 + r⁻¹ + 1) * (2 + r⁻¹ + 2 * Real.sqrt (r⁻¹ ^ 2 + r⁻¹ + 1)))
            atTop (𝓝 4) := by
          convert tendsto_sqrt_inv_quad.mul
            (tendsto_two_add_inv.add (tendsto_sqrt_inv_quad.const_mul 2)) using 1; norm_num
        have hdiv := tendsto_inv_sq_add_inv.div hden (by norm_num); rw [zero_div] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
        have hrpos : 0 < r := hr; dsimp only [Pi.div_apply]; rw [sqrt_wignerQuad_of_pos hrpos]
        have hS : Real.sqrt (r⁻¹ ^ 2 + r⁻¹ + 1) ≠ 0 :=
          (Real.sqrt_pos.mpr (by positivity : 0 < r⁻¹ ^ 2 + r⁻¹ + 1)).ne'
        have hP : 2 + r⁻¹ + 2 * Real.sqrt (r⁻¹ ^ 2 + r⁻¹ + 1) ≠ 0 := by positivity
        field_simp [hrpos.ne', hS, hP]
      simpa using hq.const_mul (-3)
    have hsplit : ∀ r : ℝ, (1 + r) * wignerRatioOneAntideriv r =
        -(3 / 4) * ((1 + r) * ((2 * r + 1) / (wignerQuad r * Real.sqrt (wignerQuad r)))) +
          (1 / 4) * ((1 + r) * ((2 * r + 1) / Real.sqrt (wignerQuad r) - 2)) := by
      intro r; unfold wignerRatioOneAntideriv; ring
    simp_rw [hsplit]
    convert (h1.const_mul (-(3 / 4))).add (h2'.const_mul (1 / 4)) using 2; norm_num
  have hprod :
      Tendsto (fun r : ℝ ↦ (Real.log (1 + r) / (1 + r)) * ((1 + r) * wignerRatioOneAntideriv r))
        atTop (𝓝 0) := by simpa using hlog.mul hbound
  refine hprod.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
  have h1r : 1 + r ≠ 0 := by linarith [mem_Ioi.mp hr]
  field_simp [h1r]

/-- Three-dimensional Wigner surmise-inspired estimate
$\langle q \rangle_r = \frac{3}{2} - \ln 2$ for the average logarithmically weighted ratio of
consecutive level spacings in the orthogonal ensemble. -/
theorem expectedWeightedRatio_wignerRatio_orthogonal :
    expectedWeightedRatioFromRatioDensity (wignerRatioDensity 1 wignerRatioNormConstOne) =
      3 / 2 - Real.log 2 := by
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt wignerRatioLogAntideriv
      (Real.log (1 + r) * wignerRatioDensity 1 wignerRatioNormConstOne r) r := by
    intro r hr
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 r := by simpa using (hasDerivAt_id r).const_add 1
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + r)) r := by
      simpa using h1.log (by linarith [mem_Ici.mp hr] : 1 + r ≠ 0)
    convert (hlog.mul (hasDerivAt_wignerRatioOneAntideriv r)).sub
      (hasDerivAt_wignerRatioPsi (mem_Ici.mp hr)) using 1
    · ext x; simp [wignerRatioLogAntideriv]
    · ring
  have hlim : Tendsto wignerRatioLogAntideriv atTop (𝓝 (3 / 2 - Real.log 2)) := by
    convert tendsto_log_one_add_mul_wignerRatioOneAntideriv_atTop.sub
      tendsto_wignerRatioPsi_atTop using 1
    · ext x; simp [wignerRatioLogAntideriv]
    · norm_num
  rw [expectedWeightedRatioFromRatioDensity_def,
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun r hr ↦ by
        rw [wignerRatioDensity_one_eq]; have hrpos : 0 < r := hr
        have hlog : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
        have hQ : 0 < wignerQuad r := wignerQuad_pos r
        have hS : 0 < Real.sqrt (wignerQuad r) := sqrt_wignerQuad_pos r; positivity)
      hlim]
  unfold wignerRatioLogAntideriv wignerRatioOneAntideriv wignerRatioPsi wignerQuad; norm_num

end Papers.arxiv_2508_14172
