module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v2), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01211.OneSidedMellin

import PaperLib.Analysis.SpecialFunctions.SectorialStirling
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# One-Sided Tempered Stable Series Expansion (Proposition 3.3 and Remark 4)

Formalization of Section 3.3 (one-sided Proposition 3.3 and Remark 4) of
`sections/3_series_ts_new_notations.tex` in Agazzotti and Aguilar (`arXiv:2510.01211v2`) under
standard Lean axioms:

- `tsOneSided_mbCharVec`, `tsOneSided_mbCharVec_neg`: characteristic scalar
  $\Delta = 1 - \beta^{-1} < 0$ for Proposition 3.1.
- `hasSum_tsPlusDensity_series`, `tsPlusDensity_eq_tsum`: **Proposition 3.3** obtained by
  shifting the 1D Mellin–Barnes contour across the
  poles $s = k\beta$ ($k \ge 1$) and proving uniform vertical tail decay via sectorial Stirling
  bounds.
- `mainardiWrightF`, `tsPlusDensity_eq_mainardiWrightF`: Mainardi–Wright representation (Remark 4)
  with the required $x^{-1}$ prefactor.
- `tsPlusDensity_ne_mainardiWrightF_without_inv_x`: counterexample witnessing that omitting $x^{-1}$
  in Remark 4 is false.

## Source correspondence

- `sections/3_series_ts_new_notations.tex`: `\label{prop:series_density_TS}` and Remark 4
  (lines 463–498).

## Formalization Notes

- In `sections/3_series_ts_new_notations.tex` (Remark 4, line 493, `arXiv:2510.01211v2`), the
  displayed relation writes
  $f_{\mathrm{TS}_+}(x) = e^{-\lambda x + a\lambda^\beta}\mathrm{F}_\beta(a x^{-\beta})$,
  omitting the prefactor $x^{-1}$ required by Proposition 3.3 (`\eqref{eq:f_TS_series}`, line 466)
  and Mainardi's definition $\mathrm{F}_\nu(z) = \sum_{k=1}^\infty (-z)^k / (k!\,\Gamma(-\nu k))$.
  `tsPlusDensity_eq_mainardiWrightF` proves the exact identity with $x^{-1}$, and
  `tsPlusDensity_ne_mainardiWrightF_without_inv_x` exhibits a concrete counterexample.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory Set Topology
open scoped Real Topology

/-- Mainardi–Wright auxiliary function
$\mathrm{F}_\nu(z) = \sum_{k=1}^\infty \frac{(-z)^k}{k!\,\Gamma(-\nu k)}$
(Mainardi 1994, eq. 2.8; Mainardi 2020, eq. 9). -/
def mainardiWrightF (ν z : ℝ) : ℝ :=
  ∑' k : ℕ, (-z) ^ (k + 1) / (((k + 1).factorial : ℝ) * Real.Gamma (-ν * ((k + 1 : ℕ) : ℝ)))

theorem mainardiWrightF_def (ν z : ℝ) :
    mainardiWrightF ν z =
      ∑' k : ℕ, (-z) ^ (k + 1) /
        (((k + 1).factorial : ℝ) * Real.Gamma (-ν * ((k + 1 : ℕ) : ℝ))) := by
  delta mainardiWrightF; rfl

/-- Characteristic scalar of the one-sided tempered stable Mellin–Barnes integral:
$\Delta = 1 - \beta^{-1} < 0$ for $\beta \in (0, 1)$, so $\Pi_\Delta$ is the right half-plane. -/
theorem tsOneSided_mbCharVec (β : ℝ) :
    mbCharVec (n := 1) le_rfl le_rfl !![-β⁻¹] !![-1] = ![1 - β⁻¹] := by
  ext i; fin_cases i
  simp [mbCharVec_def]; ring

theorem tsOneSided_mbCharVec_neg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    mbCharVec (n := 1) le_rfl le_rfl !![-β⁻¹] !![-1] 0 < 0 := by
  rw [tsOneSided_mbCharVec]
  exact sub_neg.mpr ((one_lt_inv₀ hβ0).mpr hβ1)

private lemma tsOneSided_mbIntegrand_residue {a β x : ℝ} (ha : 0 < a) (hβ0 : 0 < β)
    (hx : 0 < x) (k : ℕ) :
    Tendsto (fun s : ℂ ↦ (s - ((k : ℝ) * β : ℝ)) *
        ((Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) *
          (a : ℂ) ^ (s / (β : ℂ)) * (x : ℂ) ^ (-s - 1)))
      (𝓝[≠] (((k : ℝ) * β : ℝ) : ℂ))
      (𝓝 (-((β : ℂ) * ((-1) ^ k / (k.factorial : ℂ)) * (Complex.Gamma (-((k : ℝ) * β)))⁻¹ *
        (a : ℂ) ^ (k : ℂ) * (x : ℂ) ^ (-(((k : ℝ) * β : ℝ) : ℂ) - 1)))) := by
  let p : ℂ := ((k : ℝ) * β : ℝ)
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hp_div : -p / (β : ℂ) = -(k : ℂ) := by
    simp only [p, Complex.ofReal_mul, Complex.ofReal_natCast]; field_simp [hβC]
  have hmap : Tendsto (fun s : ℂ ↦ -s / (β : ℂ)) (𝓝[≠] p) (𝓝[≠] (-(k : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun s hs heq ↦ ?_⟩
    · have hc : ContinuousAt (fun s : ℂ ↦ -s / (β : ℂ)) p := continuousAt_id.neg.div_const _
      rw [← hp_div]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · apply hs; rw [← hp_div] at heq
      have heq' := congrArg (· * -(β : ℂ)) heq
      simpa [div_eq_mul_inv, hβC] using heq'
  have hG_res : Tendsto (fun s : ℂ ↦ (s - p) * Complex.Gamma (-s / (β : ℂ))) (𝓝[≠] p)
      (𝓝 (-(β : ℂ) * ((-1) ^ k / (k.factorial : ℂ)))) := by
    have ht := (Complex.tendsto_mul_Gamma_neg_natCast k).comp hmap
    refine (ht.const_mul (-(β : ℂ))).congr' (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
    simp only [Function.comp_apply]
    have hmul : -(β : ℂ) * (-s / (β : ℂ) + k) = s - p := by
      simp only [p, Complex.ofReal_mul, Complex.ofReal_natCast]; field_simp [hβC]; ring
    rw [← mul_assoc, hmul]
  have hcont_rest : ContinuousAt (fun s : ℂ ↦
      (Complex.Gamma (-s))⁻¹ * (a : ℂ) ^ (s / (β : ℂ)) * (x : ℂ) ^ (-s - 1)) p := by
    have hc1 : ContinuousAt (fun s : ℂ ↦ (Complex.Gamma (-s))⁻¹) p :=
      (Complex.analyticAt_inv_Gamma (-p)).continuousAt.comp continuousAt_id.neg
    have hc2 : ContinuousAt (fun s : ℂ ↦ (a : ℂ) ^ (s / (β : ℂ))) p := by
      simp_rw [Complex.cpow_def_of_ne_zero haC]; fun_prop
    have hc3 : ContinuousAt (fun s : ℂ ↦ (x : ℂ) ^ (-s - 1)) p := by
      simp_rw [Complex.cpow_def_of_ne_zero hxC]; fun_prop
    exact (hc1.mul hc2).mul hc3
  have hprod := hG_res.mul (hcont_rest.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim_eq : -(β : ℂ) * ((-1) ^ k / (k.factorial : ℂ)) *
      ((Complex.Gamma (-p))⁻¹ * (a : ℂ) ^ (p / (β : ℂ)) * (x : ℂ) ^ (-p - 1)) =
      -((β : ℂ) * ((-1) ^ k / (k.factorial : ℂ)) * (Complex.Gamma (-((k : ℝ) * β)))⁻¹ *
        (a : ℂ) ^ (k : ℂ) * (x : ℂ) ^ (-(((k : ℝ) * β : ℝ) : ℂ) - 1)) := by
    have hpdiv' : p / (β : ℂ) = (k : ℂ) := by
      simp only [p, Complex.ofReal_mul, Complex.ofReal_natCast]; field_simp [hβC]
    rw [hpdiv']; simp only [p, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  rw [hlim_eq] at hprod
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
  simp only [div_eq_mul_inv]; ring

private lemma norm_sin_half_add_mul_I_ge {N : ℕ} {t : ℝ} :
    Real.exp |t| / 2 ≤ ‖Complex.sin (((N : ℂ) + 1 / 2) * Real.pi + (t : ℂ) * Complex.I)‖ := by
  have hre : (((N : ℂ) + 1 / 2) * (Real.pi : ℂ)) =
      ((((N : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [hre, Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Real.sin_add_pi_div_two,
    Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, neg_zero]
  simp only [Complex.ofReal_zero, zero_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, add_zero]
  have hnorm : ‖((-1 : ℂ) ^ N) * (Real.cosh t : ℂ)‖ = Real.cosh t := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.cosh_pos t).le]
  rw [hnorm, ← Real.cosh_abs, Real.cosh_eq]
  linarith [Real.exp_pos (-|t|)]

private lemma im_mul_arg_eq_abs {z : ℂ} : z.im * z.arg = |z.im| * |z.arg| := by
  rcases le_or_gt 0 z.im with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Complex.arg_nonneg_iff.mpr h)]
  · rw [abs_of_neg h, abs_of_neg (Complex.arg_neg_iff.mpr h)]; ring

private lemma abs_im_mul_pi_div_two_sub_le {z : ℂ} (hz : 0 < z.re) :
    (Real.pi / 2) * |z.im| - (Real.pi / 2) * z.re ≤ z.im * z.arg := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have harg : |z.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hz.le
  have hθ0 : 0 ≤ Real.pi / 2 - |z.arg| := sub_nonneg.mpr harg
  have hθ1 : Real.pi / 2 - |z.arg| ≤ Real.pi / 2 := sub_le_self _ (abs_nonneg _)
  have hsin := Real.mul_le_sin hθ0 hθ1
  rw [Real.sin_pi_div_two_sub, Real.cos_abs, Complex.cos_arg hz0] at hsin
  have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hmul := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ (Real.pi / 2) * |z.im|)
  have h1 : (Real.pi / 2) * |z.im| * (2 / Real.pi * (Real.pi / 2 - |z.arg|)) =
      |z.im| * (Real.pi / 2 - |z.arg|) := by field_simp [Real.pi_ne_zero]
  have h2 : (Real.pi / 2) * |z.im| * (z.re / ‖z‖) ≤ (Real.pi / 2) * z.re := by
    have hnorm0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    calc (Real.pi / 2) * |z.im| * (z.re / ‖z‖)
        = (Real.pi / 2) * z.re * (|z.im| / ‖z‖) := by ring
      _ ≤ (Real.pi / 2) * z.re * 1 := by
          gcongr; exact (div_le_one hnorm0).mpr him_le
      _ = (Real.pi / 2) * z.re := mul_one _
  have h3 := h1 ▸ hmul.trans h2
  rw [im_mul_arg_eq_abs]
  linarith

private lemma real_stirlingApprox_zero_re {z : ℂ} (hz : 0 < z.re) :
    (Complex.stirlingApprox 0 z).re =
      (z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2 := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  rw [Complex.stirlingApprox_zero, Complex.add_re, Complex.sub_re, Complex.mul_re]
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.sub_im, Complex.one_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.log_re, Complex.log_im]
  norm_num

private lemma norm_Gamma_div_Gamma_le_of_re_le {z₁ z₂ : ℂ} (hz₁ : 1 ≤ z₁.re)
    (hre : z₁.re ≤ z₂.re) (him : |z₁.im| ≤ |z₂.im|) :
    ‖Complex.Gamma z₁ / Complex.Gamma z₂‖ ≤
      Real.exp (2 * Complex.stirlingSectorConst 0 (Real.pi / 2)) *
        Real.exp ((Real.pi / 2) * z₂.re) * z₂.re ^ (-(z₂.re - z₁.re)) *
        Real.exp ((Real.pi / 2) * (|z₂.im| - |z₁.im|)) := by
  let C₀ : ℝ := Complex.stirlingSectorConst 0 (Real.pi / 2)
  have hz₁_pos : 0 < z₁.re := by linarith
  have hz₂_pos : 0 < z₂.re := by linarith
  have hz₁_slit : z₁ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz₁_pos)
  have hz₂_slit : z₂ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz₂_pos)
  have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ by simp [h0] at hz₁_pos
  have hz₂_ne : z₂ ≠ 0 := fun h0 ↦ by simp [h0] at hz₂_pos
  have h1_norm : 1 ≤ ‖z₁‖ := hz₁.trans (Complex.re_le_norm z₁)
  have h2_norm_re : z₂.re ≤ ‖z₂‖ := Complex.re_le_norm z₂
  have h12_norm : ‖z₁‖ ≤ ‖z₂‖ := by
    rw [← sq_le_sq₀ (norm_nonneg z₁) (norm_nonneg z₂), Complex.sq_norm, Complex.normSq_apply,
      Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_abs z₁.im, sq_abs z₂.im, abs_nonneg z₁.im]
  have hlog_ge0 : 0 ≤ Real.log ‖z₁‖ := Real.log_nonneg h1_norm
  have hlog_le : Real.log ‖z₁‖ ≤ Real.log ‖z₂‖ :=
    Real.log_le_log (by linarith) h12_norm
  have hlog_re_le : Real.log z₂.re ≤ Real.log ‖z₂‖ :=
    Real.log_le_log hz₂_pos h2_norm_re
  have hst₁ := Complex.norm_logGamma_sub_stirlingApprox_le 0 (div_pos Real.pi_pos two_pos)
    (div_lt_self Real.pi_pos (by norm_num))
    (by rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
        exact Complex.abs_arg_le_pi_div_two_iff.mpr hz₁_pos.le) hz₁_ne
  have hst₂ := Complex.norm_logGamma_sub_stirlingApprox_le 0 (div_pos Real.pi_pos two_pos)
    (div_lt_self Real.pi_pos (by norm_num))
    (by rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
        exact Complex.abs_arg_le_pi_div_two_iff.mpr hz₂_pos.le) hz₂_ne
  simp only [max_eq_right zero_le_one, pow_one] at hst₁ hst₂
  have hC₀_nn : 0 ≤ C₀ := Complex.stirlingSectorConst_nonneg 0 (div_pos Real.pi_pos two_pos)
    (div_lt_self Real.pi_pos (by norm_num))
  have hre_diff₁ : (TauCeti.logGamma z₁).re - (Complex.stirlingApprox 0 z₁).re ≤ C₀ := by
    have h1 := (Complex.re_le_norm _).trans hst₁
    rw [Complex.sub_re] at h1
    exact h1.trans (div_le_self hC₀_nn h1_norm)
  have hre_diff₂ : (Complex.stirlingApprox 0 z₂).re - (TauCeti.logGamma z₂).re ≤ C₀ := by
    rw [norm_sub_rev] at hst₂
    have h1 := (Complex.re_le_norm (Complex.stirlingApprox 0 z₂ - TauCeti.logGamma z₂)).trans hst₂
    rw [Complex.sub_re] at h1
    exact h1.trans (div_le_self hC₀_nn (by linarith : 1 ≤ ‖z₂‖))
  have hG₁_ne : Complex.Gamma z₁ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz₁_pos
  have hG₂_ne : Complex.Gamma z₂ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz₂_pos
  have hlogG_diff : Real.log ‖Complex.Gamma z₁ / Complex.Gamma z₂‖ =
      (TauCeti.logGamma z₁).re - (TauCeti.logGamma z₂).re := by
    rw [TauCeti.logGamma_re hz₁_slit, TauCeti.logGamma_re hz₂_slit, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hG₁_ne) (norm_ne_zero_iff.mpr hG₂_ne)]
  have hlog_piece :
      (z₁.re - 1 / 2) * Real.log ‖z₁‖ - (z₂.re - 1 / 2) * Real.log ‖z₂‖ ≤
        -(z₂.re - z₁.re) * Real.log z₂.re := by
    have h1 : (z₁.re - 1 / 2) * Real.log ‖z₁‖ ≤ (z₁.re - 1 / 2) * Real.log ‖z₂‖ :=
      mul_le_mul_of_nonneg_left hlog_le (by linarith)
    have h2 : (z₁.re - 1 / 2) * Real.log ‖z₂‖ - (z₂.re - 1 / 2) * Real.log ‖z₂‖ =
        -(z₂.re - z₁.re) * Real.log ‖z₂‖ := by ring
    have h3 : -(z₂.re - z₁.re) * Real.log ‖z₂‖ ≤ -(z₂.re - z₁.re) * Real.log z₂.re := by
      have := mul_le_mul_of_nonneg_left hlog_re_le (sub_nonneg.mpr hre)
      linarith
    linarith
  have harg₂ : z₂.im * z₂.arg ≤ (Real.pi / 2) * |z₂.im| := by
    rw [im_mul_arg_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Complex.abs_arg_le_pi_div_two_iff.mpr hz₂_pos.le) (abs_nonneg _)
  have harg₁ := abs_im_mul_pi_div_two_sub_le hz₁_pos
  have hlin_piece : (z₂.re - z₁.re) + (Real.pi / 2) * z₁.re ≤ (Real.pi / 2) * z₂.re := by
    have hpi2 : 0 < Real.pi / 2 - 1 := by linarith [Real.pi_gt_three]
    nlinarith
  have hst_diff : (Complex.stirlingApprox 0 z₁).re - (Complex.stirlingApprox 0 z₂).re ≤
      -(z₂.re - z₁.re) * Real.log z₂.re + (Real.pi / 2) * z₂.re +
        (Real.pi / 2) * (|z₂.im| - |z₁.im|) := by
    rw [real_stirlingApprox_zero_re hz₁_pos, real_stirlingApprox_zero_re hz₂_pos]
    linarith
  have htot_log : Real.log ‖Complex.Gamma z₁ / Complex.Gamma z₂‖ ≤
      2 * C₀ + (Real.pi / 2) * z₂.re + Real.log z₂.re * -(z₂.re - z₁.re) +
        (Real.pi / 2) * (|z₂.im| - |z₁.im|) := by
    rw [hlogG_diff]; linarith
  have hexp := Real.exp_le_exp.mpr htot_log
  rw [Real.exp_log (norm_pos_iff.mpr (div_ne_zero hG₁_ne hG₂_ne)),
    Real.exp_add, Real.exp_add, Real.exp_add,
    ← Real.rpow_def_of_pos hz₂_pos] at hexp
  exact hexp

private lemma norm_tsOneSided_mbIntegrand_right_bound {a β x : ℝ} (ha : 0 < a) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hx : 0 < x) :
    ∃ C K δ : ℝ, 0 < C ∧ 0 < K ∧ 0 < δ ∧ ∀ (N : ℕ) (y : ℝ),
      let cN : ℝ := ((N : ℝ) + 1 / 2) * β
      ‖(Complex.Gamma (-((cN : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
            Complex.Gamma (-((cN : ℂ) + (y : ℂ) * Complex.I))) *
          (a : ℂ) ^ (((cN : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) *
          (x : ℂ) ^ (-((cN : ℂ) + (y : ℂ) * Complex.I) - 1)‖ ≤
        C * ((N : ℝ) + 3 / 2) ^ (-(1 - β) * ((N : ℝ) + 1 / 2)) *
          ((K * (a / x ^ β)) ^ ((N : ℝ) + 1 / 2)) * Real.exp (-δ * |y|) := by
  let C₀ : ℝ := Complex.stirlingSectorConst 0 (Real.pi / 2)
  let C : ℝ := 2 * x⁻¹ * Real.exp (2 * C₀ + Real.pi / 2)
  let K : ℝ := Real.exp (Real.pi / 2)
  let δ : ℝ := (Real.pi / 2) * (β⁻¹ - 1)
  have hδ : 0 < δ := mul_pos (div_pos Real.pi_pos two_pos)
    (sub_pos.mpr ((one_lt_inv₀ hβ0).mpr hβ1))
  refine ⟨C, K, δ, by positivity, by positivity, hδ, fun N y ↦ ?_⟩
  dsimp only
  let cN : ℝ := ((N : ℝ) + 1 / 2) * β
  let s : ℂ := (cN : ℂ) + (y : ℂ) * Complex.I
  have hcN0 : 0 < cN := by dsimp [cN]; positivity
  by_cases hsZ : ∃ k : ℤ, s = (k : ℂ)
  · rcases hsZ with ⟨k, hk⟩
    have hk_pos : (0 : ℝ) < k := by
      have hre := congrArg Complex.re hk
      dsimp only [s] at hre
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.intCast_re] at hre
      linarith
    have hk_ge : 1 ≤ k := Int.cast_pos.mp hk_pos
    have hk_neg : -s = -((k.toNat : ℕ) : ℂ) := by
      rw [hk]
      have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast congrArg Neg.neg this.symm
    rw [hk_neg, Complex.Gamma_neg_nat_eq_zero, div_zero, zero_mul, zero_mul, norm_zero]
    positivity
  · push Not at hsZ
    have hne_div : ∀ k : ℤ, s / (β : ℂ) ≠ (k : ℂ) := fun k hk ↦ by
      have hre := congrArg Complex.re hk
      rw [div_eq_mul_inv, ← Complex.ofReal_inv] at hre
      simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.intCast_re] at hre
      have hre' : (N : ℝ) + 1 / 2 = (k : ℝ) := by
        dsimp [cN] at hre; rwa [mul_assoc, mul_inv_cancel₀ hβ0.ne', mul_one] at hre
      have h2 : (2 * N + 1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : 2 * (N : ℝ) + 1 = 2 * k)
      omega
    have hrefl_s := inv_Gamma_neg_eq hsZ
    have hrefl_sb := Complex.Gamma_mul_Gamma_one_sub (-s / (β : ℂ))
    have h1sb_eq : 1 - (-s / (β : ℂ)) = 1 + s / (β : ℂ) := by ring
    rw [h1sb_eq, show (Real.pi : ℂ) * (-s / (β : ℂ)) = -((Real.pi : ℂ) * (s / (β : ℂ))) by ring,
      Complex.sin_neg, div_neg] at hrefl_sb
    have h1sb_re : 0 < (1 + s / (β : ℂ)).re := by
      rw [Complex.add_re, Complex.one_re, div_eq_mul_inv, ← Complex.ofReal_inv]
      simp only [s, cN, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [mul_assoc, mul_inv_cancel₀ hβ0.ne', mul_one]
      positivity
    have hG1sb_ne : Complex.Gamma (1 + s / (β : ℂ)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1sb_re
    have hGsb : Complex.Gamma (-s / (β : ℂ)) =
        -(Real.pi / Complex.sin ((Real.pi : ℂ) * (s / (β : ℂ)))) /
          Complex.Gamma (1 + s / (β : ℂ)) := eq_div_of_mul_eq hG1sb_ne hrefl_sb
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hG_ratio : Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s) =
        (Complex.sin ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * (s / (β : ℂ)))) *
          (Complex.Gamma (1 + s) / Complex.Gamma (1 + s / (β : ℂ))) := by
      rw [div_eq_mul_inv, hrefl_s, hGsb]; field_simp [hpiC, hG1sb_ne]
    have hsin_num : ‖Complex.sin ((Real.pi : ℂ) * s)‖ ≤ Real.exp (Real.pi * |y|) := by
      have harg : (Real.pi : ℂ) * s =
          (((Real.pi * cN : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I) := by
        simp only [s]; push_cast; ring
      rw [harg]
      simpa [abs_mul, abs_of_pos Real.pi_pos] using
        norm_sin_add_mul_I_le (Real.pi * cN) (Real.pi * y)
    have hsin_den : Real.exp (Real.pi * |y| / β) / 2 ≤
        ‖Complex.sin ((Real.pi : ℂ) * (s / (β : ℂ)))‖ := by
      have harg : (Real.pi : ℂ) * (s / (β : ℂ)) =
          ((N : ℂ) + 1 / 2) * Real.pi + ((Real.pi * y / β : ℝ) : ℂ) * Complex.I := by
        simp only [s, cN]; push_cast; field_simp [hβ0.ne']
      rw [harg]
      have hpos : 0 < Real.pi / β := div_pos Real.pi_pos hβ0
      simpa [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hβ0, mul_div_assoc] using
        norm_sin_half_add_mul_I_ge (N := N) (t := Real.pi * y / β)
    have hsin_ratio : ‖Complex.sin ((Real.pi : ℂ) * s) /
        Complex.sin ((Real.pi : ℂ) * (s / (β : ℂ)))‖ ≤
        2 * Real.exp (-(Real.pi * (β⁻¹ - 1) * |y|)) := by
      have hden_pos : 0 < Real.exp (Real.pi * |y| / β) / 2 := by positivity
      rw [norm_div, div_eq_mul_inv]
      calc ‖Complex.sin ((Real.pi : ℂ) * s)‖ * (‖Complex.sin ((Real.pi : ℂ) * (s / (β : ℂ)))‖)⁻¹
          ≤ Real.exp (Real.pi * |y|) * (Real.exp (Real.pi * |y| / β) / 2)⁻¹ :=
            mul_le_mul hsin_num (inv_anti₀ hden_pos hsin_den) (by positivity) (by positivity)
        _ = 2 * Real.exp (-(Real.pi * (β⁻¹ - 1) * |y|)) := by
            rw [inv_div, ← mul_div_assoc, mul_comm _ 2, mul_div_assoc, ← Real.exp_sub]
            congr 2; ring
    have hz12_re : (1 + s).re ≤ (1 + s / (β : ℂ)).re := by
      simp only [s, cN, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        div_eq_mul_inv, ← Complex.ofReal_inv]
      rw [mul_assoc, mul_inv_cancel₀ hβ0.ne', mul_one]
      nlinarith [hβ1.le]
    have hz12_im : |(1 + s).im| ≤ |(1 + s / (β : ℂ)).im| := by
      simp only [s, Complex.add_im, Complex.one_im, zero_add, div_eq_mul_inv, ← Complex.ofReal_inv,
        Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re,
        mul_zero, add_zero, abs_mul, abs_of_pos (inv_pos.mpr hβ0)]
      exact le_mul_of_one_le_right (abs_nonneg y) ((one_le_inv₀ hβ0).mpr hβ1.le)
    have hst := norm_Gamma_div_Gamma_le_of_re_le
      (by simp [s]; linarith) hz12_re hz12_im
    have hre1 : (1 + s).re = 1 + ((N : ℝ) + 1 / 2) * β := by simp [s, cN]
    have hre2 : (1 + s / (β : ℂ)).re = (N : ℝ) + 3 / 2 := by
      rw [Complex.add_re, Complex.one_re, div_eq_mul_inv, ← Complex.ofReal_inv]
      simp only [s, cN, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [mul_assoc, mul_inv_cancel₀ hβ0.ne', mul_one]; ring
    have him1 : |(1 + s).im| = |y| := by simp [s]
    have him2 : |(1 + s / (β : ℂ)).im| = |y| * β⁻¹ := by
      rw [Complex.add_im, Complex.one_im, zero_add, div_eq_mul_inv, ← Complex.ofReal_inv]
      simp only [s, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
        Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add,
        abs_mul, abs_of_pos (inv_pos.mpr hβ0)]
    rw [hre1, hre2, him1, him2,
      show ((N : ℝ) + 3 / 2) - (1 + ((N : ℝ) + 1 / 2) * β) = (1 - β) * ((N : ℝ) + 1 / 2) by ring,
      show (Real.pi / 2) * ((N : ℝ) + 3 / 2) =
          Real.pi / 2 + (Real.pi / 2) * ((N : ℝ) + 1 / 2) by ring,
      Real.exp_add,
      show |y| * β⁻¹ - |y| = (β⁻¹ - 1) * |y| by ring] at hst
    have hpow_a : ‖(a : ℂ) ^ (s / (β : ℂ))‖ = a ^ ((N : ℝ) + 1 / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ha, div_eq_mul_inv, ← Complex.ofReal_inv]
      simp only [s, cN, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [mul_assoc, mul_inv_cancel₀ hβ0.ne', mul_one]
    have hpow_x : ‖(x : ℂ) ^ (-s - 1)‖ = x⁻¹ * (x ^ β) ^ (-((N : ℝ) + 1 / 2)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp only [s, cN, Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
        add_zero, Complex.one_re]
      rw [show -(((N : ℝ) + 1 / 2) * β) - 1 = -1 + β * -((N : ℝ) + 1 / 2) by ring,
        Real.rpow_add hx, Real.rpow_neg_one, Real.rpow_mul hx.le]
    have hpow_ax : ‖(a : ℂ) ^ (s / (β : ℂ))‖ * ‖(x : ℂ) ^ (-s - 1)‖ =
        x⁻¹ * (a / x ^ β) ^ ((N : ℝ) + 1 / 2) := by
      have hr := Real.div_rpow ha.le (Real.rpow_pos_of_pos hx β).le ((N : ℝ) + 1 / 2)
      rw [div_eq_mul_inv (a ^ ((N : ℝ) + 1 / 2)),
        ← Real.rpow_neg (Real.rpow_pos_of_pos hx β).le] at hr
      rw [hpow_a, hpow_x, hr]
      ring
    have hK_pow : Real.exp ((Real.pi / 2) * ((N : ℝ) + 1 / 2)) = K ^ ((N : ℝ) + 1 / 2) := by
      dsimp [K]; rw [← Real.exp_mul]
    have hexp_y : Real.exp (-(Real.pi * (β⁻¹ - 1) * |y|)) *
        Real.exp ((Real.pi / 2) * ((β⁻¹ - 1) * |y|)) = Real.exp (-δ * |y|) := by
      rw [← Real.exp_add]; dsimp [δ]; congr 1; ring
    have hexp_assoc : Real.exp (Real.pi / 2 * ((β⁻¹ - 1) * |y|)) =
        Real.exp (Real.pi / 2 * (β⁻¹ - 1) * |y|) := by congr 1; ring
    rw [norm_mul, norm_mul, hG_ratio, norm_mul,
      mul_assoc (‖Complex.sin ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * (s / (β : ℂ)))‖ *
        ‖Complex.Gamma (1 + s) / Complex.Gamma (1 + s / (β : ℂ))‖), hpow_ax]
    calc ‖Complex.sin ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * (s / (β : ℂ)))‖ *
          ‖Complex.Gamma (1 + s) / Complex.Gamma (1 + s / (β : ℂ))‖ *
          (x⁻¹ * (a / x ^ β) ^ ((N : ℝ) + 1 / 2))
        ≤ (2 * Real.exp (-(Real.pi * (β⁻¹ - 1) * |y|))) *
            (Real.exp (2 * C₀) *
                (Real.exp (Real.pi / 2) * Real.exp ((Real.pi / 2) * ((N : ℝ) + 1 / 2))) *
              ((N : ℝ) + 3 / 2) ^ (-((1 - β) * ((N : ℝ) + 1 / 2))) *
              Real.exp ((Real.pi / 2) * ((β⁻¹ - 1) * |y|))) *
            (x⁻¹ * (a / x ^ β) ^ ((N : ℝ) + 1 / 2)) := by gcongr
      _ = (2 * x⁻¹ * (Real.exp (2 * C₀) * Real.exp (Real.pi / 2))) *
            ((N : ℝ) + 3 / 2) ^ (-(1 - β) * ((N : ℝ) + 1 / 2)) *
            (K ^ ((N : ℝ) + 1 / 2) * (a / x ^ β) ^ ((N : ℝ) + 1 / 2)) *
            (Real.exp (-(Real.pi * (β⁻¹ - 1) * |y|)) *
              Real.exp ((Real.pi / 2) * ((β⁻¹ - 1) * |y|))) := by
          rw [hK_pow, hexp_assoc]; ring
      _ = C * ((N : ℝ) + 3 / 2) ^ (-(1 - β) * ((N : ℝ) + 1 / 2)) *
            ((K * (a / x ^ β)) ^ ((N : ℝ) + 1 / 2)) * Real.exp (-δ * |y|) := by
          dsimp [C]
          rw [Real.mul_rpow (by positivity : 0 ≤ K) (by positivity : 0 ≤ a / x ^ β),
            Real.exp_add (2 * C₀) (Real.pi / 2), hexp_y]

private lemma tendsto_rpow_neg_mul_pow_half_zero {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 3 / 2) ^ (-p * ((N : ℝ) + 1 / 2)) * R ^ ((N : ℝ) + 1 / 2))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 3 / 2) ^ (-p) * R) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 3 / 2 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hp0 := ((tendsto_rpow_neg_atTop hp).comp h0).mul_const R
    simpa [Function.comp_def, zero_mul] using hp0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hgeom : Tendsto (fun N : ℕ ↦ ((1 / 2 : ℝ) ^ ((N : ℝ) + 1 / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa using h1.mul_const _
    refine h2.congr' (eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩)
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  refine squeeze_zero' ?_ ?_ hgeom
  · exact eventually_atTop.mpr ⟨0, fun N _ ↦ by positivity⟩
  · refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    have hN1 : ((N : ℝ) + 3 / 2) ^ (-p) * R ≤ 1 / 2 := (hN₀ N hN).le
    have heq : ((N : ℝ) + 3 / 2) ^ (-p * ((N : ℝ) + 1 / 2)) * R ^ ((N : ℝ) + 1 / 2) =
        (((N : ℝ) + 3 / 2) ^ (-p) * R) ^ ((N : ℝ) + 1 / 2) := by
      rw [Real.mul_rpow (by positivity) hR, ← Real.rpow_mul (by positivity)]
    rw [heq]
    exact Real.rpow_le_rpow (by positivity) hN1 (by positivity)

private lemma tendsto_verticalIntegral_tsOneSided_right_zero {α β x : ℝ} (hα : 0 < α)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) :
    let a : ℝ := tsOneSidedScale α β
    let F : ℂ → ℂ := fun s ↦
      (Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) *
        (a : ℂ) ^ (s / (β : ℂ)) * (x : ℂ) ^ (-s - 1)
    Tendsto (fun N : ℕ ↦ Complex.verticalIntegral (((N : ℝ) + 1 / 2) * β) F) atTop (𝓝 0) := by
  intro a F
  have ha : 0 < a := tsOneSidedScale_pos hα hβ0 hβ1
  obtain ⟨C, K, δ, hC, hK, hδ, hbd⟩ :=
    norm_tsOneSided_mbIntegrand_right_bound (a := a) ha hβ0 hβ1 hx
  have hIexp : ∫ y : ℝ, Real.exp (-δ * |y|) = 2 / δ := by
    have he := TauCeti.integrable_exp_neg_mul_abs hδ
    have hval := TauCeti.integral_exp_neg_mul_abs hδ
    simpa using hval
  let M : ℝ := (2 * Real.pi)⁻¹ * C * (2 / δ)
  have hlim : Tendsto (fun N : ℕ ↦
      M * (((N : ℝ) + 3 / 2) ^ (-(1 - β) * ((N : ℝ) + 1 / 2)) *
        ((K * (a / x ^ β)) ^ ((N : ℝ) + 1 / 2)))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_mul_pow_half_zero (sub_pos.mpr hβ1)
      (by positivity : 0 ≤ K * (a / x ^ β))).const_mul M
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_) hlim
  let cN : ℝ := ((N : ℝ) + 1 / 2) * β
  have hint_exp : Integrable (fun y : ℝ ↦
      C * ((N : ℝ) + 3 / 2) ^ (-(1 - β) * ((N : ℝ) + 1 / 2)) *
        ((K * (a / x ^ β)) ^ ((N : ℝ) + 1 / 2)) * Real.exp (-δ * |y|)) := by
    simpa [neg_mul] using (TauCeti.integrable_exp_neg_mul_abs hδ).const_mul
      (C * ((N : ℝ) + 3 / 2) ^ (-(1 - β) * ((N : ℝ) + 1 / 2)) *
        ((K * (a / x ^ β)) ^ ((N : ℝ) + 1 / 2)))
  rw [Complex.verticalIntegral_def, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc (2 * Real.pi)⁻¹ * ‖∫ y : ℝ, F ((cN : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖F ((cN : ℂ) + (y : ℂ) * Complex.I)‖ := by
        gcongr; exact norm_integral_le_integral_norm _
    _ ≤ (2 * Real.pi)⁻¹ * ∫ y : ℝ,
          C * ((N : ℝ) + 3 / 2) ^ (-(1 - β) * ((N : ℝ) + 1 / 2)) *
            ((K * (a / x ^ β)) ^ ((N : ℝ) + 1 / 2)) * Real.exp (-δ * |y|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcN_ne : ∀ k : ℕ, cN ≠ (k : ℝ) * β := fun k hk ↦ by
          have : (N : ℝ) + 1 / 2 = (k : ℝ) := by
            have := congrArg (· * β⁻¹) hk
            dsimp [cN] at this; field_simp [hβ0.ne'] at this; linarith
          have h2 : (2 * N + 1 : ℤ) = 2 * (k : ℤ) := by
            exact_mod_cast (by linarith : 2 * (N : ℝ) + 1 = 2 * k)
          omega
        have hint_F : Integrable (fun y : ℝ ↦ ‖F ((cN : ℂ) + (y : ℂ) * Complex.I)‖) :=
          (integrable_tsOneSided_mbIntegrand_of_ne hα hβ0 hβ1 hx hcN_ne).norm
        exact integral_mono hint_F hint_exp fun y ↦ hbd N y
    _ = M * (((N : ℝ) + 3 / 2) ^ (-(1 - β) * ((N : ℝ) + 1 / 2)) *
          ((K * (a / x ^ β)) ^ ((N : ℝ) + 1 / 2))) := by
        rw [integral_const_mul, hIexp]; dsimp [M]; ring

private lemma summable_tsPlusDensity_series {a β x : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx : 0 < x) :
    Summable fun k : ℕ ↦
      (-a) ^ (k + 1) * x ^ (-(((k + 1 : ℕ) : ℝ) * β) - 1) /
        (((k + 1).factorial : ℝ) * Real.Gamma (-(((k + 1 : ℕ) : ℝ) * β))) := by
  let C₀ : ℝ := Complex.stirlingSectorConst 0 (Real.pi / 2)
  let M : ℝ := Real.pi⁻¹ * Real.exp (2 * C₀ + Real.pi / 2) * x⁻¹
  let R : ℝ := Real.exp (Real.pi / 2) * (a / x ^ β)
  have hterm_bd : ∀ k : ℕ,
      ‖(-a) ^ (k + 1) * x ^ (-(((k + 1 : ℕ) : ℝ) * β) - 1) /
          (((k + 1).factorial : ℝ) * Real.Gamma (-(((k + 1 : ℕ) : ℝ) * β)))‖ ≤
        M * (((k + 2 : ℝ)) ^ (-(1 - β) * (k + 1 : ℝ)) * R ^ (k + 1)) := fun k ↦ by
    let n : ℕ := k + 1
    by_cases hZ : ∃ m : ℤ, ((n : ℝ) * β) = (m : ℝ)
    · rcases hZ with ⟨m, hm⟩
      have hm_pos : 0 < m := by exact_mod_cast (by rw [← hm]; positivity : (0 : ℝ) < (m : ℝ))
      have hm_neg : -((n : ℝ) * β) = -((m.toNat : ℕ) : ℝ) := by
        rw [hm]; have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
        exact_mod_cast congrArg Neg.neg this.symm
      rw [show -(((k + 1 : ℕ) : ℝ) * β) = -((m.toNat : ℕ) : ℝ) from hm_neg,
        Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero, norm_zero]
      positivity
    · push Not at hZ
      have hrefl_real := Real.Gamma_mul_Gamma_one_sub (-((n : ℝ) * β))
      rw [sub_neg_eq_add, mul_neg, Real.sin_neg, div_neg] at hrefl_real
      have hG_inv : |(Real.Gamma (-((n : ℝ) * β)))⁻¹| ≤
          Real.pi⁻¹ * Real.Gamma (1 + (n : ℝ) * β) := by
        have h1pos : 0 < Real.Gamma (1 + (n : ℝ) * β) := Real.Gamma_pos_of_pos (by positivity)
        have heq : (Real.Gamma (-((n : ℝ) * β)))⁻¹ =
            -(Real.sin (Real.pi * ((n : ℝ) * β)) / Real.pi) * Real.Gamma (1 + (n : ℝ) * β) := by
          by_cases hG0 : Real.Gamma (-((n : ℝ) * β)) = 0
          · have : Real.pi / Real.sin (Real.pi * ((n : ℝ) * β)) = 0 := by
              have hrefl' := hrefl_real
              rw [hG0, zero_mul] at hrefl'
              linarith
            have hsin0 : Real.sin (Real.pi * ((n : ℝ) * β)) = 0 := by
              rw [div_eq_zero_iff] at this
              exact this.resolve_left Real.pi_ne_zero
            rw [hG0, inv_zero, hsin0, zero_div, neg_zero, zero_mul]
          · have hG_eq : Real.Gamma (-((n : ℝ) * β)) =
                -(Real.pi / Real.sin (Real.pi * ((n : ℝ) * β))) / Real.Gamma (1 + (n : ℝ) * β) :=
              eq_div_of_mul_eq h1pos.ne' hrefl_real
            rw [hG_eq, inv_div, div_neg, div_div_eq_mul_div]
            ring
        rw [heq, abs_mul, abs_neg, abs_div, abs_of_pos Real.pi_pos, abs_of_pos h1pos]
        calc (|Real.sin (Real.pi * ((n : ℝ) * β))| / Real.pi) * Real.Gamma (1 + (n : ℝ) * β)
            ≤ (1 / Real.pi) * Real.Gamma (1 + (n : ℝ) * β) := by
              gcongr; exact Real.abs_sin_le_one _
          _ = Real.pi⁻¹ * Real.Gamma (1 + (n : ℝ) * β) := by rw [one_div]
      have hG_ratio := norm_Gamma_div_Gamma_le_of_re_le
        (z₁ := ((1 + (n : ℝ) * β : ℝ) : ℂ)) (z₂ := ((1 + (n : ℝ) : ℝ) : ℂ))
        (by rw [Complex.ofReal_re]; linarith [mul_nonneg (Nat.cast_nonneg n) hβ0.le])
        (by simp only [Complex.ofReal_re]; nlinarith [hβ1.le])
        (by simp)
      have hG_fac : Real.Gamma (1 + (n : ℝ)) = (n.factorial : ℝ) := by
        rw [add_comm]; exact Real.Gamma_nat_eq_factorial n
      have hG_norm : ‖Complex.Gamma ((1 + (n : ℝ) * β : ℝ) : ℂ) /
            Complex.Gamma ((1 + (n : ℝ) : ℝ) : ℂ)‖ =
          Real.Gamma (1 + (n : ℝ) * β) / (n.factorial : ℝ) := by
        rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_div, Complex.norm_real,
          hG_fac, Real.norm_of_nonneg (div_pos (Real.Gamma_pos_of_pos (by positivity))
            (Nat.cast_pos.mpr n.factorial_pos)).le]
      have hG_div : Real.Gamma (1 + (n : ℝ) * β) / (n.factorial : ℝ) ≤
          Real.exp (2 * C₀ + Real.pi / 2) * Real.exp ((Real.pi / 2) * n) *
            ((n : ℝ) + 1) ^ (-(1 - β) * (n : ℝ)) := by
        rw [hG_norm] at hG_ratio
        simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, sub_zero, mul_zero,
          Real.exp_zero, mul_one] at hG_ratio
        refine hG_ratio.trans_eq ?_
        dsimp [C₀]
        rw [show (1 + (n : ℝ)) - (1 + (n : ℝ) * β) = (1 - β) * (n : ℝ) by ring,
          show (Real.pi / 2) * (1 + (n : ℝ)) = Real.pi / 2 + (Real.pi / 2) * (n : ℝ) by ring,
          Real.exp_add, Real.exp_add, show 1 + (n : ℝ) = (n : ℝ) + 1 by ring]
        ring
      have hpow_ax : |(-a) ^ n * x ^ (-((n : ℝ) * β) - 1)| = x⁻¹ * (a / x ^ β) ^ n := by
        rw [abs_mul, abs_pow, abs_neg, abs_of_pos ha,
          abs_of_pos (Real.rpow_pos_of_pos hx _),
          show -((n : ℝ) * β) - 1 = -1 + -((n : ℝ) * β) by ring,
          Real.rpow_add hx, Real.rpow_neg_one, Real.rpow_neg hx.le,
          show (n : ℝ) * β = β * (n : ℝ) by ring, Real.rpow_mul hx.le, Real.rpow_natCast, div_pow]
        ring
      rw [Real.norm_eq_abs, abs_div, hpow_ax, abs_mul,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))]
      calc x⁻¹ * (a / x ^ β) ^ n / ((n.factorial : ℝ) * |Real.Gamma (-((n : ℝ) * β))|)
          = (x⁻¹ * (a / x ^ β) ^ n) *
              ((n.factorial : ℝ)⁻¹ * |(Real.Gamma (-((n : ℝ) * β)))⁻¹|) := by
            rw [div_eq_mul_inv, mul_inv, abs_inv]
        _ ≤ (x⁻¹ * (a / x ^ β) ^ n) *
              ((n.factorial : ℝ)⁻¹ * (Real.pi⁻¹ * Real.Gamma (1 + (n : ℝ) * β))) := by gcongr
        _ = Real.pi⁻¹ * x⁻¹ * (Real.Gamma (1 + (n : ℝ) * β) / (n.factorial : ℝ)) *
              (a / x ^ β) ^ n := by ring
        _ ≤ Real.pi⁻¹ * x⁻¹ *
              (Real.exp (2 * C₀ + Real.pi / 2) * Real.exp ((Real.pi / 2) * n) *
                ((n : ℝ) + 1) ^ (-(1 - β) * (n : ℝ))) * (a / x ^ β) ^ n := by gcongr
        _ = M * (((k + 2 : ℝ)) ^ (-(1 - β) * (k + 1 : ℝ)) * R ^ (k + 1)) := by
            have hK : Real.exp ((Real.pi / 2) * (n : ℝ)) = (Real.exp (Real.pi / 2)) ^ n := by
              rw [mul_comm, ← Real.exp_nat_mul]
            have hn2 : (n : ℝ) + 1 = (k : ℝ) + 2 := by dsimp [n]; push_cast; ring
            have hn1 : (n : ℝ) = (k : ℝ) + 1 := by dsimp [n]; push_cast; ring
            dsimp [M, R]
            rw [hK, hn2, hn1, mul_pow]
            ring
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ (-(1 - β)) * R) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [Function.comp_def, zero_mul] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ1)).comp h0).mul_const R
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine Summable.of_norm_bounded_eventually_nat
    (f := fun k ↦ (-a) ^ (k + 1) * x ^ (-(((k + 1 : ℕ) : ℝ) * β) - 1) /
      (((k + 1).factorial : ℝ) * Real.Gamma (-(((k + 1 : ℕ) : ℝ) * β))))
    ((summable_geometric_two.comp_injective Nat.succ_injective).mul_left M) ?_
  filter_upwards [eventually_ge_atTop N₀] with k hk
  refine (hterm_bd k).trans ?_
  have h1 : (((k : ℝ) + 2) ^ (-(1 - β)) * R) ≤ 1 / 2 := (hN₀ k hk).le
  have hpow_le : (((k : ℝ) + 2) ^ (-(1 - β)) * R) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) h1 (k + 1)
  have heq : ((k : ℝ) + 2) ^ (-(1 - β) * (k + 1 : ℝ)) * R ^ (k + 1) =
      (((k : ℝ) + 2) ^ (-(1 - β)) * R) ^ (k + 1) := by
    rw [Real.rpow_mul (by positivity),
      ← show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
      Real.rpow_natCast, ← mul_pow]
  rw [heq]
  exact mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- **Proposition 3.3**, `HasSum` form:
the series $\sum_{k=1}^\infty \frac{(-a)^k x^{-k\beta-1}}{k!\,\Gamma(-k\beta)}$ sums to
$e^{\lambda x - a\lambda^\beta} f_{\mathrm{TS}_+}(x)$ for every $x > 0$. -/
theorem hasSum_tsPlusDensity_series {α β lam x : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hx : 0 < x) :
    let a : ℝ := tsOneSidedScale α β
    HasSum (fun k : ℕ ↦
        (-a) ^ (k + 1) * x ^ (-(((k + 1 : ℕ) : ℝ) * β) - 1) /
          (((k + 1).factorial : ℝ) * Real.Gamma (-(((k + 1 : ℕ) : ℝ) * β))))
      (Real.exp (lam * x - a * lam ^ β) * tsPlusDensity α β lam x) := by
  intro a
  have ha : 0 < a := tsOneSidedScale_pos hα hβ0 hβ1
  let term : ℕ → ℝ := fun k ↦
    (-a) ^ (k + 1) * x ^ (-(((k + 1 : ℕ) : ℝ) * β) - 1) /
      (((k + 1).factorial : ℝ) * Real.Gamma (-(((k + 1 : ℕ) : ℝ) * β)))
  have hsum := summable_tsPlusDensity_series ha hβ0 hβ1 hx
  suffices htsum : Real.exp (lam * x - a * lam ^ β) * tsPlusDensity α β lam x = ∑' k : ℕ, term k by
    rw [htsum]; exact hsum.hasSum
  let F : ℂ → ℂ := fun s ↦
    (Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) *
      (a : ℂ) ^ (s / (β : ℂ)) * (x : ℂ) ^ (-s - 1)
  let res : ℝ → ℂ := fun p ↦
    -((β : ℂ) * ((-1) ^ (Nat.floor (p / β + 1 / 2)) /
        ((Nat.floor (p / β + 1 / 2)).factorial : ℂ)) * (Complex.Gamma (-p))⁻¹ *
      (a : ℂ) ^ (Nat.floor (p / β + 1 / 2) : ℂ) * (x : ℂ) ^ (-(p : ℂ) - 1))
  have hfloor : ∀ k : ℕ, Nat.floor (((k : ℝ) * β) / β + 1 / 2) = k := fun k ↦ by
    rw [mul_div_cancel_right₀ _ hβ0.ne']
    exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  have hpartial : ∀ N : ℕ,
      ((Real.exp (lam * x - a * lam ^ β) * tsPlusDensity α β lam x : ℝ) : ℂ) =
        (β : ℂ)⁻¹ * Complex.verticalIntegral (((N : ℝ) + 1 / 2) * β) F +
          ∑ k ∈ Finset.range N, ((term k : ℝ) : ℂ) := fun N ↦ by
    let cN : ℝ := ((N : ℝ) + 1 / 2) * β
    let S_N : Finset ℝ := (Finset.range (N + 1)).image (fun k : ℕ ↦ (k : ℝ) * β)
    have hS_N : ∀ p ∈ S_N, (-1 / 2 : ℝ) < p ∧ p < cN := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) hβ0.le], ?_⟩
      dsimp [cN]; nlinarith [(Nat.cast_le (α := ℝ)).mpr hk_le]
    have hdiff : DifferentiableOn ℂ F
        ({z : ℂ | z.re ∈ Icc (-1 / 2 : ℝ) cN} \ ((fun p : ℝ ↦ (p : ℂ)) '' (S_N : Set ℝ))) := by
      intro z hz
      refine (tsOneSided_mbIntegrand_diffAt hα hβ0 hβ1 hx fun k hk ↦ ?_).differentiableWithinAt
      have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
      have hz_eq : z = (((k : ℝ) * β : ℝ) : ℂ) := by
        calc z = -((-z / (β : ℂ)) * (β : ℂ)) := by field_simp [hβC]
          _ = -(-(k : ℂ) * (β : ℂ)) := by rw [hk]
          _ = (((k : ℝ) * β : ℝ) : ℂ) := by push_cast; ring
      have hk_le : k ≤ N := by
        have hre := hz.1.2
        rw [hz_eq, Complex.ofReal_re] at hre
        have hre' : (k : ℝ) ≤ (N : ℝ) + 1 / 2 :=
          le_of_mul_le_mul_right (by simpa [cN] using hre) hβ0
        exact Nat.lt_succ_iff.mp ((Nat.cast_lt (α := ℝ)).mp
          (by push_cast; linarith : (k : ℝ) < ((N + 1 : ℕ) : ℝ)))
      exact hz.2 ⟨(k : ℝ) * β, Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), rfl⟩), hz_eq.symm⟩
    have hres : ∀ p ∈ S_N,
        Tendsto (fun z : ℂ ↦ (z - (p : ℂ)) * F z) (𝓝[≠] (p : ℂ)) (𝓝 (res p)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
      dsimp only [res, F]; rw [hfloor k]
      convert tsOneSided_mbIntegrand_residue ha hβ0 hx k using 2
      push_cast; ring_nf
    have hcN_ne : ∀ k : ℕ, cN ≠ (k : ℝ) * β := fun k hk ↦ by
      have : (N : ℝ) + 1 / 2 = (k : ℝ) := by
        have := congrArg (· * β⁻¹) hk
        dsimp [cN] at this; field_simp [hβ0.ne'] at this; linarith
      have h2 : (2 * N + 1 : ℤ) = 2 * (k : ℤ) := by
        exact_mod_cast (by linarith : 2 * (N : ℝ) + 1 = 2 * k)
      omega
    have hshift := Complex.verticalIntegral_sub_eq_sum_residues
      (by dsimp [cN]; linarith [show (0 : ℝ) < ((N : ℝ) + 1 / 2) * β by positivity])
      S_N hS_N res hdiff hres
      (integrable_tsOneSided_mbIntegrand hα hβ0 hβ1 hx (by norm_num))
      (integrable_tsOneSided_mbIntegrand_of_ne hα hβ0 hβ1 hx hcN_ne)
      (tsOneSided_mbIntegrand_horiz_decay hα hβ0 hβ1 hx
        (by dsimp [cN]; linarith [show (0 : ℝ) ≤ ((N : ℝ) + 1 / 2) * β by positivity]))
    have hsum_S : ∑ p ∈ S_N, res p = ∑ k ∈ Finset.range N, -(β : ℂ) * ((term k : ℝ) : ℂ) := by
      rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ by
        exact_mod_cast mul_right_cancel₀ hβ0.ne' h), Finset.sum_range_succ']
      have h0 : res ((0 : ℕ) * β) = 0 := by
        simp [res, zero_mul, Complex.Gamma_zero]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [res, term]
      rw [hfloor (k + 1), Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_natCast]
      have hx_exp : -(↑(k + 1) * (β : ℂ)) - 1 =
          ((-(((k + 1 : ℕ) : ℝ) * β) - 1 : ℝ) : ℂ) := by push_cast; ring
      have hG_arg : -(↑(k + 1) * (β : ℂ)) =
          ((-(((k + 1 : ℕ) : ℝ) * β) : ℝ) : ℂ) := by push_cast; ring
      have hneg_a : ((-((a : ℂ))) ^ (k + 1)) = (-1 : ℂ) ^ (k + 1) * (a : ℂ) ^ (k + 1) := by
        rw [← mul_pow, neg_one_mul]
      rw [hx_exp, hG_arg, Complex.Gamma_ofReal, Complex.ofReal_cpow hx.le, hneg_a,
        show (a : ℂ) ^ ((k + 1 : ℕ) : ℂ) = (a : ℂ) ^ (k + 1) by norm_cast]
      push_cast
      ring
    have hmb := tsPlusDensity_eq_mellinBarnes hα hβ0 hβ1 hlam (c := -1 / 2) (by norm_num) hx
    have hexp_mul : Real.exp (lam * x - a * lam ^ β) * Real.exp (-lam * x + a * lam ^ β) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hlhs_eq : ((Real.exp (lam * x - a * lam ^ β) * tsPlusDensity α β lam x : ℝ) : ℂ) =
        (β : ℂ)⁻¹ * Complex.verticalIntegral (-1 / 2) F := by
      rw [Complex.ofReal_mul, hmb]
      calc ((Real.exp (lam * x - a * lam ^ β) : ℝ) : ℂ) *
            ((Real.exp (-lam * x + a * lam ^ β) / β : ℂ) * Complex.verticalIntegral (-1 / 2) F)
          = ((((Real.exp (lam * x - a * lam ^ β) * Real.exp (-lam * x + a * lam ^ β) : ℝ) : ℂ)) *
              (β : ℂ)⁻¹) * Complex.verticalIntegral (-1 / 2) F := by
            push_cast; ring
        _ = (β : ℂ)⁻¹ * Complex.verticalIntegral (-1 / 2) F := by rw [hexp_mul]; simp
    have hv_eq : Complex.verticalIntegral (-1 / 2) F =
        Complex.verticalIntegral cN F - ∑ p ∈ S_N, res p := by linear_combination -hshift
    rw [hlhs_eq, hv_eq, hsum_S, mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
    field_simp [hβC]
  have hrem_zero : Tendsto (fun N : ℕ ↦
      (β : ℂ)⁻¹ * Complex.verticalIntegral (((N : ℝ) + 1 / 2) * β) F) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_verticalIntegral_tsOneSided_right_zero hα hβ0 hβ1 hx).const_mul (β : ℂ)⁻¹
  have hser_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((term k : ℝ) : ℂ)) atTop
      (𝓝 ((∑' k : ℕ, term k : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hsum.hasSum.tendsto_sum_nat).congr
      fun N ↦ by simp [term]
  have hrhs_lim : Tendsto (fun N : ℕ ↦
      (β : ℂ)⁻¹ * Complex.verticalIntegral (((N : ℝ) + 1 / 2) * β) F +
        ∑ k ∈ Finset.range N, ((term k : ℝ) : ℂ))
      atTop (𝓝 ((∑' k : ℕ, term k : ℝ) : ℂ)) := by
    simpa [zero_add] using hrem_zero.add hser_lim
  have hconst_lim : Tendsto (fun _ : ℕ ↦
      ((Real.exp (lam * x - a * lam ^ β) * tsPlusDensity α β lam x : ℝ) : ℂ))
      atTop (𝓝 ((Real.exp (lam * x - a * lam ^ β) * tsPlusDensity α β lam x : ℝ) : ℂ)) :=
    tendsto_const_nhds
  have hconst_lim' := hconst_lim.congr fun N ↦ hpartial N
  exact Complex.ofReal_inj.mp (tendsto_nhds_unique hconst_lim' hrhs_lim)

/-- **Proposition 3.3**, `tsum` form:
$f_{\mathrm{TS}_+}(x) = e^{-\lambda x + a \lambda^\beta}
\sum_{k=1}^\infty \frac{(-a)^k x^{-k\beta-1}}{k!\,\Gamma(-k\beta)}$
for every $x > 0$. -/
theorem tsPlusDensity_eq_tsum {α β lam x : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hx : 0 < x) :
    let a : ℝ := tsOneSidedScale α β
    tsPlusDensity α β lam x =
      Real.exp (-lam * x + a * lam ^ β) *
        ∑' k : ℕ, (-a) ^ (k + 1) * x ^ (-(((k + 1 : ℕ) : ℝ) * β) - 1) /
          (((k + 1).factorial : ℝ) * Real.Gamma (-(((k + 1 : ℕ) : ℝ) * β))) := by
  intro a
  have hs := (hasSum_tsPlusDensity_series hα hβ0 hβ1 hlam hx).tsum_eq
  calc tsPlusDensity α β lam x
      = Real.exp (-lam * x + a * lam ^ β) *
          (Real.exp (lam * x - a * lam ^ β) * tsPlusDensity α β lam x) := by
        rw [← mul_assoc, ← Real.exp_add,
          show -lam * x + a * lam ^ β + (lam * x - a * lam ^ β) = 0 by ring,
          Real.exp_zero, one_mul]
    _ = _ := by rw [← hs]

/-- **Remark 4** (Mainardi–Wright representation, with required $x^{-1}$ prefactor):
$f_{\mathrm{TS}_+}(x) = x^{-1} e^{-\lambda x + a\lambda^\beta} \mathrm{F}_\beta(a x^{-\beta})$. -/
theorem tsPlusDensity_eq_mainardiWrightF {α β lam x : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hx : 0 < x) :
    let a : ℝ := tsOneSidedScale α β
    tsPlusDensity α β lam x =
      x⁻¹ * Real.exp (-lam * x + a * lam ^ β) * mainardiWrightF β (a * x ^ (-β)) := by
  intro a
  have ha : 0 < a := tsOneSidedScale_pos hα hβ0 hβ1
  have hsum := summable_tsPlusDensity_series ha hβ0 hβ1 hx
  have hmw : mainardiWrightF β (a * x ^ (-β)) =
      x * ∑' k : ℕ, (-a) ^ (k + 1) * x ^ (-(((k + 1 : ℕ) : ℝ) * β) - 1) /
        (((k + 1).factorial : ℝ) * Real.Gamma (-(((k + 1 : ℕ) : ℝ) * β))) := by
    rw [mainardiWrightF_def, ← hsum.tsum_mul_left x]
    refine tsum_congr fun k ↦ ?_
    have h1 : x * x ^ (-(((k + 1 : ℕ) : ℝ) * β) - 1) = (x ^ (-β)) ^ (k + 1) := by
      rw [show -(((k + 1 : ℕ) : ℝ) * β) - 1 = -1 + (-β) * ((k + 1 : ℕ) : ℝ) by ring,
        Real.rpow_add hx, Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul,
        Real.rpow_mul hx.le, Real.rpow_natCast]
    have h2 : (-(a * x ^ (-β))) ^ (k + 1) = (-a) ^ (k + 1) * (x ^ (-β)) ^ (k + 1) := by
      rw [← mul_pow, neg_mul]
    rw [h2, ← h1]
    ring
  rw [tsPlusDensity_eq_tsum hα hβ0 hβ1 hlam hx, hmw]
  have hxinv : x⁻¹ * Real.exp (-lam * x + a * lam ^ β) *
      (x * ∑' k : ℕ, (-a) ^ (k + 1) * x ^ (-(((k + 1 : ℕ) : ℝ) * β) - 1) /
        (((k + 1).factorial : ℝ) * Real.Gamma (-(((k + 1 : ℕ) : ℝ) * β)))) =
      (x⁻¹ * x) * (Real.exp (-lam * x + a * lam ^ β) *
        ∑' k : ℕ, (-a) ^ (k + 1) * x ^ (-(((k + 1 : ℕ) : ℝ) * β) - 1) /
          (((k + 1).factorial : ℝ) * Real.Gamma (-(((k + 1 : ℕ) : ℝ) * β)))) := by ring
  rw [hxinv, inv_mul_cancel₀ hx.ne', one_mul]

/-- Counterexample refuting the omitted $x^{-1}$ factor in **Remark 4** (line 493 of
`sections/3_series_ts_new_notations.tex`, `arXiv:2510.01211v2`): it is false that
$f_{\mathrm{TS}_+}(x) = e^{-\lambda x + a\lambda^\beta} \mathrm{F}_\beta(a x^{-\beta})$
for all $x > 0$. -/
theorem tsPlusDensity_ne_mainardiWrightF_without_inv_x :
    let α : ℝ := 1
    let β : ℝ := 1 / 2
    let lam : ℝ := 1
    let a : ℝ := tsOneSidedScale α β
    ¬ ∀ x > 0, tsPlusDensity α β lam x =
        Real.exp (-lam * x + a * lam ^ β) * mainardiWrightF β (a * x ^ (-β)) := by
  intro α β lam a hforall
  have hzero_Ioi : ∀ x ∈ Ioi (0 : ℝ), tsPlusDensity α β lam x = 0 := fun x hx ↦ by
    by_cases hx1 : x = 1
    · subst hx1
      have hcont : ContinuousAt (tsPlusDensity α β lam) 1 :=
        (continuous_tsPlusDensity (α := α) (β := β) (lam := lam)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)).continuousAt
      have hev : ∀ᶠ t in 𝓝[≠] (1 : ℝ), tsPlusDensity α β lam t = 0 := by
        refine eventually_nhdsWithin_iff.mpr ?_
        filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht0 htne
        have heq1 := tsPlusDensity_eq_mainardiWrightF (α := α) (β := β) (lam := lam) (x := t)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0
        have heq2 := hforall t ht0
        dsimp only at heq1
        rw [mul_assoc t⁻¹] at heq1
        rw [← heq2] at heq1
        have hmul : (t⁻¹ - 1) * tsPlusDensity α β lam t = 0 := by linarith
        have htinv : t⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (by rw [inv_ne_one]; exact htne)
        exact (mul_eq_zero.mp hmul).resolve_left htinv
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    · have heq1 := tsPlusDensity_eq_mainardiWrightF (α := α) (β := β) (lam := lam) (x := x)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
      have heq2 := hforall x hx
      dsimp only at heq1
      rw [mul_assoc x⁻¹] at heq1
      rw [← heq2] at heq1
      have hmul : (x⁻¹ - 1) * tsPlusDensity α β lam x = 0 := by linarith
      have hxinv : x⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (by rw [inv_ne_one]; exact hx1)
      exact (mul_eq_zero.mp hmul).resolve_left hxinv
  have hint := integral_Ioi_exp_neg_mul_tsPlusDensity (α := α) (β := β) (lam := lam) (q := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, add_zero, sub_self, mul_zero] at hint
  rw [setIntegral_congr_fun measurableSet_Ioi hzero_Ioi, integral_zero] at hint
  norm_num at hint

end Papers.arxiv_2510_01211
