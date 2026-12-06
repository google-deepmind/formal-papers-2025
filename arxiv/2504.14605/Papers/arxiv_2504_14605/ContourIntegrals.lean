module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Ataei, Xiaogang Wang, "Generalized
   Derangetropy Functionals for Modeling Cyclical Information Flow", arXiv:2504.14605 (v1),
   https://arxiv.org/abs/2504.14605, DOI: https://doi.org/10.3390/e27060608. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2504_14605.ContourResidues
import Papers.arxiv_2504_14605.Defs
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Basic

/-!
# Contour Residue Evaluation of the Derangetropy Normalization Integrals

This file evaluates the two definite trigonometric-exponential integrals governing the
normalization constants of Type-I and Type-II derangetropy functionals via Cauchy's residue theorem
and logistic contour parametrization from Appendix A and Section 2.2 of Masoud Ataei and Xiaogang
Wang, *Generalized Derangetropy Functionals for Modeling Cyclical Information Flow*
(`arXiv:2504.14605v1`, *Entropy* 27(6), 2025, 608).

## Main declarations

1. `Papers.«arxiv-2504.14605».integral_sin_pi_div_rpow_self_mul_one_sub`:
   $$\int_0^1 \frac{\sin(\pi z)}{z^z (1 - z)^{1 - z}} \, dz = \frac{\pi}{e},$$
   from Appendix A (equations (50)–(56)) and Section 3.3 (equation (19)).
2. `Papers.«arxiv-2504.14605».integral_sin_pi_mul_rpow_self_mul_one_sub`:
   $$\int_0^1 \sin(\pi z) z^z (1 - z)^{1 - z} \, dz = \frac{\pi e}{24},$$
   from Section 2.2 (equation (5)).

## Source correspondence

- `main.tex` (`arXiv:2504.14605v1`):
  - Section 2.2, equation (5) (lines 200–203): `integral_sin_pi_mul_rpow_self_mul_one_sub`.
  - Section 3.3, equation (19) (lines 348–351) and Appendix A, equations (50)–(56)
    (lines 689–732): `integral_sin_pi_div_rpow_self_mul_one_sub`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

namespace Papers.arxiv_2504_14605

/-! ### Logistic Reparametrization and Horizontal Edge Identities -/

private def logisticMap (t : ℝ) : ℝ :=
  (1 + Real.exp t)⁻¹

private lemma logisticMap_pos (t : ℝ) : 0 < logisticMap t := by
  unfold logisticMap
  positivity

private lemma logisticMap_lt_one (t : ℝ) : logisticMap t < 1 := by
  unfold logisticMap
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos t]

private lemma one_sub_logisticMap (t : ℝ) :
    1 - logisticMap t = Real.exp t * logisticMap t := by
  unfold logisticMap
  have hpos : 1 + Real.exp t ≠ 0 := by positivity
  field_simp
  ring

private lemma hasDerivAt_logisticMap (t : ℝ) :
    HasDerivAt logisticMap (-Real.exp t * logisticMap t ^ 2) t := by
  change HasDerivAt (fun x : ℝ ↦ (1 + Real.exp x)⁻¹) (-Real.exp t * (1 + Real.exp t)⁻¹ ^ 2) t
  have hpos : 1 + Real.exp t ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp t) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (Real.hasDerivAt_exp t)
  convert h1.fun_inv hpos using 1
  field_simp

private lemma continuous_deriv_logisticMap :
    Continuous (fun t : ℝ ↦ -Real.exp t * logisticMap t ^ 2) := by
  change Continuous (fun t : ℝ ↦ -Real.exp t * (1 + Real.exp t)⁻¹ ^ 2)
  have hden : Continuous (fun t : ℝ ↦ 1 + Real.exp t) :=
    continuous_const.add Real.continuous_exp
  exact Real.continuous_exp.neg.mul ((hden.inv₀ (fun _ ↦ by positivity)).pow 2)

private lemma exp_mul_logisticMap (t : ℝ) :
    Real.exp (t * logisticMap t) =
      (1 - logisticMap t) / (logisticMap t ^ logisticMap t *
        (1 - logisticMap t) ^ (1 - logisticMap t)) := by
  set z : ℝ := logisticMap t
  have hz0 : 0 < z := logisticMap_pos t
  have hz1 : 0 < 1 - z := sub_pos.mpr (logisticMap_lt_one t)
  have ht_eq : t = Real.log (1 - z) - Real.log z := by
    have h1 : 1 - z = Real.exp t * z := one_sub_logisticMap t
    have hdiv : (1 - z) / z = Real.exp t := by
      rw [h1, mul_div_cancel_right₀ _ hz0.ne']
    rw [← Real.log_div hz1.ne' hz0.ne', hdiv, Real.log_exp]
  have hr1 : Real.exp (Real.log (1 - z) * z) = (1 - z) ^ z :=
    (Real.rpow_def_of_pos hz1 z).symm
  have hr0 : Real.exp (Real.log z * z) = z ^ z :=
    (Real.rpow_def_of_pos hz0 z).symm
  rw [ht_eq, sub_mul, Real.exp_sub, hr1, hr0]
  have hrpow1 : 1 - z = (1 - z) ^ z * (1 - z) ^ (1 - z) := by
    calc
      1 - z = (1 - z) ^ (1 : ℝ) := (Real.rpow_one (1 - z)).symm
      _ = (1 - z) ^ (z + (1 - z)) := by rw [add_sub_cancel]
      _ = (1 - z) ^ z * (1 - z) ^ (1 - z) := Real.rpow_add hz1 z (1 - z)
  have hz_ne : z ^ z ≠ 0 := (Real.rpow_pos_of_pos hz0 z).ne'
  have h1z_ne : (1 - z) ^ (1 - z) ≠ 0 := (Real.rpow_pos_of_pos hz1 (1 - z)).ne'
  calc
    (1 - z) ^ z / z ^ z
        = ((1 - z) ^ z * (1 - z) ^ (1 - z)) / (z ^ z * (1 - z) ^ (1 - z)) := by
          field_simp
    _ = (1 - z) / (z ^ z * (1 - z) ^ (1 - z)) := by rw [← hrpow1]

private lemma exp_neg_mul_logisticMap (t : ℝ) :
    Real.exp (-t * logisticMap t) =
      (logisticMap t ^ logisticMap t * (1 - logisticMap t) ^ (1 - logisticMap t)) /
        (1 - logisticMap t) := by
  rw [neg_mul, Real.exp_neg, exp_mul_logisticMap, inv_div]

private lemma exp_add_I_mul_pi (t : ℝ) :
    Complex.exp ((t : ℂ) + Complex.I * Real.pi) = -(Real.exp t : ℂ) := by
  rw [Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I,
    ← Complex.ofReal_exp, mul_neg_one]

private lemma exp_sub_I_mul_pi (t : ℝ) :
    Complex.exp ((t : ℂ) - Complex.I * Real.pi) = -(Real.exp t : ℂ) := by
  rw [sub_eq_add_neg, Complex.exp_add,
    show -(Complex.I * (Real.pi : ℂ)) = -((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one, Complex.ofReal_exp]

private lemma im_contourIntegrandTypeII_horizontal (t : ℝ) :
    (contourIntegrandTypeII ((t : ℂ) - Complex.I * Real.pi) -
      contourIntegrandTypeII ((t : ℂ) + Complex.I * Real.pi)).im =
      2 * (Real.sin (Real.pi * logisticMap t) /
        (logisticMap t ^ logisticMap t * (1 - logisticMap t) ^ (1 - logisticMap t))) *
        (-Real.exp t * logisticMap t ^ 2) := by
  set z : ℝ := logisticMap t
  have hden : (1 : ℂ) + (Real.exp t : ℂ) = ((1 + Real.exp t : ℝ) : ℂ) := by push_cast; rfl
  have hz_c : ((1 : ℂ) + (Real.exp t : ℂ))⁻¹ = (z : ℂ) := by
    rw [hden, ← Complex.ofReal_inv]
    rfl
  have harg_sub :
      ((t : ℂ) - Complex.I * Real.pi) / (1 - Complex.exp ((t : ℂ) - Complex.I * Real.pi)) =
      ((t * z : ℝ) : ℂ) - ((Real.pi * z : ℝ) : ℂ) * Complex.I := by
    rw [exp_sub_I_mul_pi, sub_neg_eq_add, div_eq_mul_inv, hz_c]
    push_cast
    ring
  have harg_add :
      ((t : ℂ) + Complex.I * Real.pi) / (1 - Complex.exp ((t : ℂ) + Complex.I * Real.pi)) =
      ((t * z : ℝ) : ℂ) + ((Real.pi * z : ℝ) : ℂ) * Complex.I := by
    rw [exp_add_I_mul_pi, sub_neg_eq_add, div_eq_mul_inv, hz_c]
    push_cast
    ring
  have hval_sub : contourIntegrandTypeII ((t : ℂ) - Complex.I * Real.pi) =
      (z : ℂ) * (Real.exp (t * z) : ℂ) *
        ((Real.cos (Real.pi * z) : ℂ) - Complex.I * (Real.sin (Real.pi * z) : ℂ)) := by
    rw [contourIntegrandTypeII_def, harg_sub, exp_sub_I_mul_pi, sub_neg_eq_add, hz_c,
      sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp, ← neg_mul, ← Complex.ofReal_neg,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hval_add : contourIntegrandTypeII ((t : ℂ) + Complex.I * Real.pi) =
      (z : ℂ) * (Real.exp (t * z) : ℂ) *
        ((Real.cos (Real.pi * z) : ℂ) + Complex.I * (Real.sin (Real.pi * z) : ℂ)) := by
    rw [contourIntegrandTypeII_def, harg_add, exp_add_I_mul_pi, sub_neg_eq_add, hz_c,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast
    ring
  have hdiff_c : contourIntegrandTypeII ((t : ℂ) - Complex.I * Real.pi) -
      contourIntegrandTypeII ((t : ℂ) + Complex.I * Real.pi) =
      ((-2 * (z * Real.exp (t * z) * Real.sin (Real.pi * z)) : ℝ) : ℂ) * Complex.I := by
    rw [hval_sub, hval_add]
    push_cast
    ring
  rw [hdiff_c, Complex.mul_I_im, Complex.ofReal_re, exp_mul_logisticMap]
  have h1z : 1 - z = Real.exp t * z := one_sub_logisticMap t
  rw [h1z]
  have hpos1 : (0 : ℝ) < Real.exp t * z := mul_pos (Real.exp_pos t) (logisticMap_pos t)
  field_simp
  ring

private lemma im_contourIntegrandTypeI_horizontal (t : ℝ) :
    (contourIntegrandTypeI ((t : ℂ) - Complex.I * Real.pi) -
      contourIntegrandTypeI ((t : ℂ) + Complex.I * Real.pi)).im =
      -(2 * (Real.sin (Real.pi * logisticMap t) *
        logisticMap t ^ logisticMap t * (1 - logisticMap t) ^ (1 - logisticMap t)) *
        (-Real.exp t * logisticMap t ^ 2)) := by
  set z : ℝ := logisticMap t
  have hden : (1 : ℂ) + (Real.exp t : ℂ) = ((1 + Real.exp t : ℝ) : ℂ) := by push_cast; rfl
  have hz_c : ((1 : ℂ) + (Real.exp t : ℂ))⁻¹ = (z : ℂ) := by
    rw [hden, ← Complex.ofReal_inv]
    rfl
  have hexp2_sub : Complex.exp (2 * ((t : ℂ) - Complex.I * Real.pi)) = (Real.exp (2 * t) : ℂ) := by
    rw [show 2 * ((t : ℂ) - Complex.I * Real.pi) =
        ((2 * t : ℝ) : ℂ) - ((2 : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    norm_num
  have hexp2_add : Complex.exp (2 * ((t : ℂ) + Complex.I * Real.pi)) = (Real.exp (2 * t) : ℂ) := by
    rw [show 2 * ((t : ℂ) + Complex.I * Real.pi) =
        ((2 * t : ℝ) : ℂ) + ((2 : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    norm_num
  have harg_sub : -((t : ℂ) - Complex.I * Real.pi) /
      (1 - Complex.exp ((t : ℂ) - Complex.I * Real.pi)) =
      ((-t * z : ℝ) : ℂ) + ((Real.pi * z : ℝ) : ℂ) * Complex.I := by
    rw [exp_sub_I_mul_pi, sub_neg_eq_add, div_eq_mul_inv, hz_c]
    push_cast
    ring
  have harg_add : -((t : ℂ) + Complex.I * Real.pi) /
      (1 - Complex.exp ((t : ℂ) + Complex.I * Real.pi)) =
      ((-t * z : ℝ) : ℂ) - ((Real.pi * z : ℝ) : ℂ) * Complex.I := by
    rw [exp_add_I_mul_pi, sub_neg_eq_add, div_eq_mul_inv, hz_c]
    push_cast
    ring
  have hcub : (1 - Complex.exp ((t : ℂ) - Complex.I * Real.pi))⁻¹ ^ 3 = (z : ℂ) ^ 3 := by
    rw [exp_sub_I_mul_pi, sub_neg_eq_add, hz_c]
  have hcub' : (1 - Complex.exp ((t : ℂ) + Complex.I * Real.pi))⁻¹ ^ 3 = (z : ℂ) ^ 3 := by
    rw [exp_add_I_mul_pi, sub_neg_eq_add, hz_c]
  have hval_sub : contourIntegrandTypeI ((t : ℂ) - Complex.I * Real.pi) =
      (Real.exp (2 * t) : ℂ) * (z : ℂ) ^ 3 * (Real.exp (-t * z) : ℂ) *
        ((Real.cos (Real.pi * z) : ℂ) + Complex.I * (Real.sin (Real.pi * z) : ℂ)) := by
    rw [contourIntegrandTypeI_def, div_eq_mul_inv, ← inv_pow, hcub, hexp2_sub, harg_sub,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast
    ring
  have hval_add : contourIntegrandTypeI ((t : ℂ) + Complex.I * Real.pi) =
      (Real.exp (2 * t) : ℂ) * (z : ℂ) ^ 3 * (Real.exp (-t * z) : ℂ) *
        ((Real.cos (Real.pi * z) : ℂ) - Complex.I * (Real.sin (Real.pi * z) : ℂ)) := by
    rw [contourIntegrandTypeI_def, div_eq_mul_inv, ← inv_pow, hcub', hexp2_add, harg_add,
      sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp, ← neg_mul, ← Complex.ofReal_neg,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hdiff_c : contourIntegrandTypeI ((t : ℂ) - Complex.I * Real.pi) -
      contourIntegrandTypeI ((t : ℂ) + Complex.I * Real.pi) =
      ((2 * (Real.exp (2 * t) * z ^ 3 * Real.exp (-t * z) * Real.sin (Real.pi * z)) : ℝ) : ℂ) *
        Complex.I := by
    rw [hval_sub, hval_add]
    push_cast
    ring
  rw [hdiff_c, Complex.mul_I_im, Complex.ofReal_re, exp_neg_mul_logisticMap]
  have h1z : 1 - z = Real.exp t * z := one_sub_logisticMap t
  rw [h1z, show Real.exp (2 * t) = Real.exp t * Real.exp t by rw [← Real.exp_add]; ring_nf]
  have hpos1 : (0 : ℝ) < Real.exp t * z := mul_pos (Real.exp_pos t) (logisticMap_pos t)
  field_simp
  ring

private lemma continuousOn_self_rpow_self_Icc :
    ContinuousOn (fun z : ℝ ↦ z ^ z) (Set.Icc (0 : ℝ) 1) := by
  have heq : Set.EqOn (fun z : ℝ ↦ z ^ z) (fun z : ℝ ↦ Real.exp (-Real.negMulLog z))
      (Set.Icc (0 : ℝ) 1) := by
    intro z hz
    dsimp only
    rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · simp [Real.negMulLog]
    · rw [Real.rpow_def_of_pos hz0, Real.negMulLog]
      ring_nf
  exact (Real.continuous_exp.comp Real.continuous_negMulLog.neg).continuousOn.congr heq

private lemma continuousOn_one_sub_rpow_Icc :
    ContinuousOn (fun z : ℝ ↦ (1 - z) ^ (1 - z)) (Set.Icc (0 : ℝ) 1) := by
  have heq : Set.EqOn (fun z : ℝ ↦ (1 - z) ^ (1 - z))
      (fun z : ℝ ↦ Real.exp (-Real.negMulLog (1 - z))) (Set.Icc (0 : ℝ) 1) := by
    intro z hz
    dsimp only
    have hz1 : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
    rcases eq_or_lt_of_le hz1 with h0 | hpos
    · rw [← h0]
      simp [Real.negMulLog]
    · rw [Real.rpow_def_of_pos hpos, Real.negMulLog]
      ring_nf
  exact ((Real.continuous_exp.comp Real.continuous_negMulLog.neg).comp
    (continuous_const.sub continuous_id)).continuousOn.congr heq

private lemma continuousOn_typeIIRealIntegrand :
    ContinuousOn (fun z : ℝ ↦ Real.sin (Real.pi * z) / (z ^ z * (1 - z) ^ (1 - z)))
      (Set.Icc (0 : ℝ) 1) := by
  have hsin : ContinuousOn (fun z : ℝ ↦ Real.sin (Real.pi * z)) (Set.Icc (0 : ℝ) 1) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  exact hsin.div (continuousOn_self_rpow_self_Icc.mul continuousOn_one_sub_rpow_Icc)
    fun z hz ↦ (rpow_self_mul_one_sub_pos hz.1 hz.2).ne'

private lemma continuousOn_typeIRealIntegrand :
    ContinuousOn (fun z : ℝ ↦ Real.sin (Real.pi * z) * z ^ z * (1 - z) ^ (1 - z))
      (Set.Icc (0 : ℝ) 1) := by
  have hsin : ContinuousOn (fun z : ℝ ↦ Real.sin (Real.pi * z)) (Set.Icc (0 : ℝ) 1) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  exact (hsin.mul continuousOn_self_rpow_self_Icc).mul continuousOn_one_sub_rpow_Icc

private lemma tendsto_logisticMap_atTop :
    Tendsto logisticMap atTop (𝓝 0) := by
  unfold logisticMap
  have h : Tendsto (fun t : ℝ ↦ 1 + Real.exp t) atTop atTop :=
    tendsto_const_nhds.add_atTop Real.tendsto_exp_atTop
  exact tendsto_inv_atTop_zero.comp h

private lemma tendsto_logisticMap_neg_atTop :
    Tendsto (fun R : ℝ ↦ logisticMap (-R)) atTop (𝓝 1) := by
  unfold logisticMap
  have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h1 : Tendsto (fun R : ℝ ↦ 1 + Real.exp (-R)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).add h0
  simpa using h1.inv₀ (by norm_num)

private lemma tendsto_intervalIntegral_Icc_endpoints {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun R : ℝ ↦ ∫ z in logisticMap R..logisticMap (-R), g z)
      atTop (𝓝 (∫ z in (0 : ℝ)..1, g z)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hsub : ∀ R : ℝ, Set.uIcc (logisticMap R) (logisticMap (-R)) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun R ↦ uIcc_subset_Icc ⟨(logisticMap_pos R).le, (logisticMap_lt_one R).le⟩
      ⟨(logisticMap_pos (-R)).le, (logisticMap_lt_one (-R)).le⟩
  have hsplit : ∀ R : ℝ,
      (∫ z in logisticMap R..logisticMap (-R), g z) =
        (∫ z in (0 : ℝ)..1, g z) -
          (∫ z in (0 : ℝ)..logisticMap R, g z) -
          (∫ z in logisticMap (-R)..1, g z) := by
    intro R
    have h0R : IntervalIntegrable g volume 0 (logisticMap R) :=
      (hg.mono (uIcc_subset_Icc ⟨le_refl (0 : ℝ), zero_le_one⟩
        ⟨(logisticMap_pos R).le, (logisticMap_lt_one R).le⟩)).intervalIntegrable
    have hRR : IntervalIntegrable g volume (logisticMap R) (logisticMap (-R)) :=
      (hg.mono (hsub R)).intervalIntegrable
    have hR1 : IntervalIntegrable g volume (logisticMap (-R)) 1 :=
      (hg.mono (uIcc_subset_Icc ⟨(logisticMap_pos (-R)).le, (logisticMap_lt_one (-R)).le⟩
        ⟨zero_le_one, le_refl (1 : ℝ)⟩)).intervalIntegrable
    have h0negR : IntervalIntegrable g volume 0 (logisticMap (-R)) := h0R.trans hRR
    have hsum1 := intervalIntegral.integral_add_adjacent_intervals h0R hRR
    have hsum2 := intervalIntegral.integral_add_adjacent_intervals h0negR hR1
    linarith
  simp_rw [hsplit]
  have ha : Tendsto (fun R : ℝ ↦ ∫ z in (0 : ℝ)..logisticMap R, g z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun R : ℝ ↦ M * |logisticMap R|) atTop (𝓝 0) := by
      simpa using tendsto_logisticMap_atTop.abs.const_mul M
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) hlim
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := logisticMap R) (f := g) (C := M) fun z hz ↦ hM z ?_
    · simpa only [sub_zero] using hle
    · rw [uIoc_of_le (logisticMap_pos R).le] at hz
      exact ⟨hz.1.le, hz.2.trans (logisticMap_lt_one R).le⟩
  have hb : Tendsto (fun R : ℝ ↦ ∫ z in logisticMap (-R)..1, g z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun R : ℝ ↦ M * |1 - logisticMap (-R)|) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        tendsto_logisticMap_neg_atTop).abs.const_mul M
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) hlim
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ hM z ?_
    rw [uIoc_of_le (logisticMap_lt_one (-R)).le] at hz
    exact ⟨(logisticMap_pos (-R)).le.trans hz.1.le, hz.2⟩
  simpa using (tendsto_const_nhds.sub ha).sub hb

private lemma continuousOn_strip_horiz {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (stripDomain \ ({0} : Finset ℂ)))
    (R : ℝ) {y : ℝ} (hy : y = -Real.pi ∨ y = Real.pi) :
    ContinuousOn (fun x : ℝ ↦ F ((x : ℂ) + Complex.I * (y : ℂ))) (uIcc (-R) R) := by
  let z₀ : ℂ := -R - Complex.I * Real.pi
  let w₀ : ℂ := R + Complex.I * Real.pi
  have hRU : Complex.Rectangle z₀ w₀ ⊆ stripDomain := rect_subset_stripDomain R
  have hymem : y ∈ uIcc (-Real.pi) Real.pi := by
    rcases hy with rfl | rfl
    · exact left_mem_uIcc
    · exact right_mem_uIcc
  have hy0 : (y : ℂ) ≠ 0 := by
    rcases hy with rfl | rfl <;> simp [Real.pi_ne_zero]
  have hmaps : Set.MapsTo (fun x : ℝ ↦ (x : ℂ) + Complex.I * (y : ℂ))
      (uIcc (-R) R) (stripDomain \ ({0} : Finset ℂ)) := by
    intro x hx
    refine ⟨hRU ?_, Finset.notMem_singleton.mpr ?_⟩
    · change ((x : ℂ) + Complex.I * (y : ℂ)) ∈ [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]
      rw [Complex.mem_reProdIm]
      simp only [z₀, w₀, sub_re, neg_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
        mul_zero, sub_zero, add_re, add_zero, sub_im, neg_im, neg_zero, mul_im, one_mul,
        zero_sub, add_im, zero_add]
      exact ⟨hx, hymem⟩
    · intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add] at him
      exact hy0 (Complex.ofReal_eq_zero.mpr him)
  exact hF.continuousOn.comp (continuous_ofReal.add continuous_const).continuousOn hmaps

/-! ### Normalization Integrals -/

/-- **Type-II derangetropy normalization integral**:
$$\int_0^1 \frac{\sin(\pi z)}{z^z (1 - z)^{1 - z}} \, dz = \frac{\pi}{e}.$$ -/
theorem integral_sin_pi_div_rpow_self_mul_one_sub :
    ∫ z in (0 : ℝ)..1, Real.sin (Real.pi * z) / (z ^ z * (1 - z) ^ (1 - z)) =
      Real.pi / Real.exp 1 := by
  let g₂ : ℝ → ℝ := fun z ↦ Real.sin (Real.pi * z) / (z ^ z * (1 - z) ^ (1 - z))
  have hmero : MeromorphicAt contourIntegrandTypeII 0 :=
    meromorphicAt_contourIntegrandTypeII_zero
  have hlim_horiz :
      Tendsto (fun R : ℝ ↦
        ((∫ x : ℝ in (-R)..R, contourIntegrandTypeII ((x : ℂ) - Complex.I * Real.pi)) -
          (∫ x : ℝ in (-R)..R, contourIntegrandTypeII ((x : ℂ) + Complex.I * Real.pi))).im)
        atTop (𝓝 (-2 * ∫ z in (0 : ℝ)..1, g₂ z)) := by
    have heq : ∀ R : ℝ, 1 < R →
        ((∫ x : ℝ in (-R)..R, contourIntegrandTypeII ((x : ℂ) - Complex.I * Real.pi)) -
          (∫ x : ℝ in (-R)..R, contourIntegrandTypeII ((x : ℂ) + Complex.I * Real.pi))).im =
          -2 * ∫ z in logisticMap R..logisticMap (-R), g₂ z := by
      intro R _
      have hcont_sub : ContinuousOn
          (fun x : ℝ ↦ contourIntegrandTypeII ((x : ℂ) - Complex.I * Real.pi)) (uIcc (-R) R) := by
        simpa [sub_eq_add_neg] using
          continuousOn_strip_horiz differentiableOn_contourIntegrandTypeII R (Or.inl rfl)
      have hcont_add : ContinuousOn
          (fun x : ℝ ↦ contourIntegrandTypeII ((x : ℂ) + Complex.I * Real.pi)) (uIcc (-R) R) :=
        continuousOn_strip_horiz differentiableOn_contourIntegrandTypeII R (Or.inr rfl)
      have hint_sub : IntervalIntegrable
          (fun x : ℝ ↦ contourIntegrandTypeII ((x : ℂ) - Complex.I * Real.pi)) volume (-R) R :=
        hcont_sub.intervalIntegrable
      have hint_add : IntervalIntegrable
          (fun x : ℝ ↦ contourIntegrandTypeII ((x : ℂ) + Complex.I * Real.pi)) volume (-R) R :=
        hcont_add.intervalIntegrable
      rw [← intervalIntegral.integral_sub hint_sub hint_add]
      change Complex.imCLM (∫ x : ℝ in (-R)..R,
        contourIntegrandTypeII ((x : ℂ) - Complex.I * Real.pi) -
          contourIntegrandTypeII ((x : ℂ) + Complex.I * Real.pi)) =
        -2 * ∫ z in logisticMap R..logisticMap (-R), g₂ z
      rw [← Complex.imCLM.intervalIntegral_comp_comm (hint_sub.sub hint_add)]
      simp_rw [Complex.imCLM_apply, im_contourIntegrandTypeII_horizontal]
      have hbody : (∫ x : ℝ in (-R)..R,
          2 * (Real.sin (Real.pi * logisticMap x) /
            (logisticMap x ^ logisticMap x * (1 - logisticMap x) ^ (1 - logisticMap x))) *
            (-Real.exp x * logisticMap x ^ 2)) =
          2 * ∫ x : ℝ in (-R)..R, g₂ (logisticMap x) * (-Real.exp x * logisticMap x ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        ext x
        simp only [g₂]
        ring
      rw [hbody]
      have hcov := intervalIntegral.integral_comp_mul_deriv'
        (fun t (_ : t ∈ uIcc (-R) R) ↦ hasDerivAt_logisticMap t)
        continuous_deriv_logisticMap.continuousOn
        (continuousOn_typeIIRealIntegrand.mono fun z hz ↦ by
          obtain ⟨t, _, rfl⟩ := hz
          exact ⟨(logisticMap_pos t).le, (logisticMap_lt_one t).le⟩)
      change (∫ t in (-R)..R, g₂ (logisticMap t) * (-Real.exp t * logisticMap t ^ 2)) =
        ∫ z in logisticMap (-R)..logisticMap R, g₂ z at hcov
      rw [hcov, intervalIntegral.integral_symm (logisticMap R) (logisticMap (-R))]
      ring
    refine (tendsto_intervalIntegral_Icc_endpoints continuousOn_typeIIRealIntegrand).const_mul
      (-2 : ℝ) |>.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    exact (heq R hR).symm
  have hlim_vert := tendsto_vertical_zero (F := contourIntegrandTypeII) (C := 2 * Real.exp 8)
    (fun R y hR hy ↦ norm_contourIntegrandTypeII_right_le hR hy)
    (fun R y hR hy ↦ norm_contourIntegrandTypeII_left_le hR hy)
  have hlim_sum :
      Tendsto (fun R : ℝ ↦
        (((∫ x : ℝ in (-R)..R, contourIntegrandTypeII ((x : ℂ) - Complex.I * Real.pi)) -
          (∫ x : ℝ in (-R)..R, contourIntegrandTypeII ((x : ℂ) + Complex.I * Real.pi))) +
          (Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi,
            contourIntegrandTypeII ((R : ℂ) + (y : ℂ) * Complex.I)) -
           Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi,
            contourIntegrandTypeII ((-R : ℂ) + (y : ℂ) * Complex.I)))).im)
        atTop (𝓝 ((-2 * ∫ z in (0 : ℝ)..1, g₂ z) + 0)) := by
    simp only [Complex.add_im]
    exact hlim_horiz.add hlim_vert
  have hconst_eq : ∀ᶠ R : ℝ in atTop,
      (((∫ x : ℝ in (-R)..R, contourIntegrandTypeII ((x : ℂ) - Complex.I * Real.pi)) -
        (∫ x : ℝ in (-R)..R, contourIntegrandTypeII ((x : ℂ) + Complex.I * Real.pi))) +
        (Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi,
          contourIntegrandTypeII ((R : ℂ) + (y : ℂ) * Complex.I)) -
         Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi,
          contourIntegrandTypeII ((-R : ℂ) + (y : ℂ) * Complex.I)))).im =
        -2 * (Real.pi / Real.exp 1) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hrect := rectangle_residue_identity hR differentiableOn_contourIntegrandTypeII hmero
    have hreassoc :
        (∫ x : ℝ in (-R)..R, contourIntegrandTypeII ((x : ℂ) - Complex.I * Real.pi)) -
          (∫ x : ℝ in (-R)..R, contourIntegrandTypeII ((x : ℂ) + Complex.I * Real.pi)) +
          (Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi,
            contourIntegrandTypeII ((R : ℂ) + (y : ℂ) * Complex.I)) -
           Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi,
            contourIntegrandTypeII ((-R : ℂ) + (y : ℂ) * Complex.I))) =
          2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue contourIntegrandTypeII 0 := by
      linear_combination hrect
    rw [hreassoc, residue_contourIntegrandTypeII_zero]
    have hexp_c : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := (Complex.ofReal_exp 1).symm
    rw [hexp_c]
    have hmul : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * -((Real.exp 1 : ℝ) : ℂ)⁻¹ =
        ((-2 * (Real.pi / Real.exp 1) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hmul, Complex.mul_I_im, Complex.ofReal_re]
  have huniq := tendsto_nhds_unique hlim_sum
    (tendsto_const_nhds.congr' (hconst_eq.mono fun _ h ↦ h.symm))
  linarith

/-- **Type-I derangetropy normalization integral**:
$$\int_0^1 \sin(\pi z) z^z (1 - z)^{1 - z} \, dz = \frac{\pi e}{24}.$$ -/
theorem integral_sin_pi_mul_rpow_self_mul_one_sub :
    ∫ z in (0 : ℝ)..1, Real.sin (Real.pi * z) * z ^ z * (1 - z) ^ (1 - z) =
      Real.pi * Real.exp 1 / 24 := by
  let g₁ : ℝ → ℝ := fun z ↦ Real.sin (Real.pi * z) * z ^ z * (1 - z) ^ (1 - z)
  have hmero : MeromorphicAt contourIntegrandTypeI 0 :=
    meromorphicAt_contourIntegrandTypeI_zero
  have hlim_horiz :
      Tendsto (fun R : ℝ ↦
        ((∫ x : ℝ in (-R)..R, contourIntegrandTypeI ((x : ℂ) - Complex.I * Real.pi)) -
          (∫ x : ℝ in (-R)..R, contourIntegrandTypeI ((x : ℂ) + Complex.I * Real.pi))).im)
        atTop (𝓝 (2 * ∫ z in (0 : ℝ)..1, g₁ z)) := by
    have heq : ∀ R : ℝ, 1 < R →
        ((∫ x : ℝ in (-R)..R, contourIntegrandTypeI ((x : ℂ) - Complex.I * Real.pi)) -
          (∫ x : ℝ in (-R)..R, contourIntegrandTypeI ((x : ℂ) + Complex.I * Real.pi))).im =
          2 * ∫ z in logisticMap R..logisticMap (-R), g₁ z := by
      intro R _
      have hcont_sub : ContinuousOn
          (fun x : ℝ ↦ contourIntegrandTypeI ((x : ℂ) - Complex.I * Real.pi)) (uIcc (-R) R) := by
        simpa [sub_eq_add_neg] using
          continuousOn_strip_horiz differentiableOn_contourIntegrandTypeI R (Or.inl rfl)
      have hcont_add : ContinuousOn
          (fun x : ℝ ↦ contourIntegrandTypeI ((x : ℂ) + Complex.I * Real.pi)) (uIcc (-R) R) :=
        continuousOn_strip_horiz differentiableOn_contourIntegrandTypeI R (Or.inr rfl)
      have hint_sub : IntervalIntegrable
          (fun x : ℝ ↦ contourIntegrandTypeI ((x : ℂ) - Complex.I * Real.pi)) volume (-R) R :=
        hcont_sub.intervalIntegrable
      have hint_add : IntervalIntegrable
          (fun x : ℝ ↦ contourIntegrandTypeI ((x : ℂ) + Complex.I * Real.pi)) volume (-R) R :=
        hcont_add.intervalIntegrable
      rw [← intervalIntegral.integral_sub hint_sub hint_add]
      change Complex.imCLM (∫ x : ℝ in (-R)..R,
        contourIntegrandTypeI ((x : ℂ) - Complex.I * Real.pi) -
          contourIntegrandTypeI ((x : ℂ) + Complex.I * Real.pi)) =
        2 * ∫ z in logisticMap R..logisticMap (-R), g₁ z
      rw [← Complex.imCLM.intervalIntegral_comp_comm (hint_sub.sub hint_add)]
      simp_rw [Complex.imCLM_apply, im_contourIntegrandTypeI_horizontal]
      have hbody : (∫ x : ℝ in (-R)..R,
          -(2 * (Real.sin (Real.pi * logisticMap x) *
            logisticMap x ^ logisticMap x * (1 - logisticMap x) ^ (1 - logisticMap x)) *
            (-Real.exp x * logisticMap x ^ 2))) =
          -2 * ∫ x : ℝ in (-R)..R, g₁ (logisticMap x) * (-Real.exp x * logisticMap x ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        ext x
        simp only [g₁]
        ring
      rw [hbody]
      have hcov := intervalIntegral.integral_comp_mul_deriv'
        (fun t (_ : t ∈ uIcc (-R) R) ↦ hasDerivAt_logisticMap t)
        continuous_deriv_logisticMap.continuousOn
        (continuousOn_typeIRealIntegrand.mono fun z hz ↦ by
          obtain ⟨t, _, rfl⟩ := hz
          exact ⟨(logisticMap_pos t).le, (logisticMap_lt_one t).le⟩)
      change (∫ t in (-R)..R, g₁ (logisticMap t) * (-Real.exp t * logisticMap t ^ 2)) =
        ∫ z in logisticMap (-R)..logisticMap R, g₁ z at hcov
      rw [hcov, intervalIntegral.integral_symm (logisticMap R) (logisticMap (-R))]
      ring
    refine (tendsto_intervalIntegral_Icc_endpoints continuousOn_typeIRealIntegrand).const_mul
      (2 : ℝ) |>.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    exact (heq R hR).symm
  have hlim_vert := tendsto_vertical_zero (F := contourIntegrandTypeI) (C := 8 * Real.exp 8)
    (fun R y hR hy ↦ norm_contourIntegrandTypeI_right_le hR hy)
    (fun R y hR hy ↦ norm_contourIntegrandTypeI_left_le hR hy)
  have hlim_sum :
      Tendsto (fun R : ℝ ↦
        (((∫ x : ℝ in (-R)..R, contourIntegrandTypeI ((x : ℂ) - Complex.I * Real.pi)) -
          (∫ x : ℝ in (-R)..R, contourIntegrandTypeI ((x : ℂ) + Complex.I * Real.pi))) +
          (Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi,
            contourIntegrandTypeI ((R : ℂ) + (y : ℂ) * Complex.I)) -
           Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi,
            contourIntegrandTypeI ((-R : ℂ) + (y : ℂ) * Complex.I)))).im)
        atTop (𝓝 ((2 * ∫ z in (0 : ℝ)..1, g₁ z) + 0)) := by
    simp only [Complex.add_im]
    exact hlim_horiz.add hlim_vert
  have hconst_eq : ∀ᶠ R : ℝ in atTop,
      (((∫ x : ℝ in (-R)..R, contourIntegrandTypeI ((x : ℂ) - Complex.I * Real.pi)) -
        (∫ x : ℝ in (-R)..R, contourIntegrandTypeI ((x : ℂ) + Complex.I * Real.pi))) +
        (Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi,
          contourIntegrandTypeI ((R : ℂ) + (y : ℂ) * Complex.I)) -
         Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi,
          contourIntegrandTypeI ((-R : ℂ) + (y : ℂ) * Complex.I)))).im =
        2 * (Real.pi * Real.exp 1 / 24) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hrect := rectangle_residue_identity hR differentiableOn_contourIntegrandTypeI hmero
    have hreassoc :
        (∫ x : ℝ in (-R)..R, contourIntegrandTypeI ((x : ℂ) - Complex.I * Real.pi)) -
          (∫ x : ℝ in (-R)..R, contourIntegrandTypeI ((x : ℂ) + Complex.I * Real.pi)) +
          (Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi,
            contourIntegrandTypeI ((R : ℂ) + (y : ℂ) * Complex.I)) -
           Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi,
            contourIntegrandTypeI ((-R : ℂ) + (y : ℂ) * Complex.I))) =
          2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue contourIntegrandTypeI 0 := by
      linear_combination hrect
    rw [hreassoc, residue_contourIntegrandTypeI_zero]
    have hexp_c : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := (Complex.ofReal_exp 1).symm
    rw [hexp_c]
    have hmul : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (((Real.exp 1 : ℝ) : ℂ) / 24) =
        ((2 * (Real.pi * Real.exp 1 / 24) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hmul, Complex.mul_I_im, Complex.ofReal_re]
  have huniq := tendsto_nhds_unique hlim_sum
    (tendsto_const_nhds.congr' (hconst_eq.mono fun _ h ↦ h.symm))
  linarith

end Papers.arxiv_2504_14605
