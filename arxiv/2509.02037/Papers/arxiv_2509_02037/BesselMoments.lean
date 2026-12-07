module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeon Cho, Byung-Hoon Hwang, Myeong-Su
   Lee, Seok-Bae Yun, "Relativistic BGK model for reactive gas mixtures", arXiv:2509.02037 (v1),
   https://arxiv.org/abs/2509.02037, DOI: https://doi.org/10.3934/krm.2026018. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02037.Defs
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Modified Bessel Evaluations, Monotonicity, and Asymptotics of Rest-Frame Moments

This module evaluates the rest-frame relativistic Jüttner moment integrals `mIntegral` and
`mTildeIntegral` in terms of Macdonald's modified Bessel functions `Real.besselK` (`K_0`, `K_1`,
`K_2`), proves `C^∞` smoothness, strict antitonicity, and lower bounds of `mRatio`, and
establishes the small-`β` (`0⁺`) and large-`β` (`+∞`) asymptotic limits of `mRatio`, `xiFun`, and
`mTildeProdRatio` (`arXiv:2509.02037v1`, Section 3, Lemma 3.1 and Proposition 3.2).

## Main declarations

* `mIntegral_eq_besselK_two`, `mTildeIntegral_eq_besselK_sub`, `mTildeIntegral_eq_besselK_one`,
  `mRatio_eq_besselK`, `xiFun_eq_besselK`: spherical-coordinate and hyperbolic-substitution
  identities expressing rest-frame moments in terms of `Real.besselK`.
* `hasDerivAt_mTildeIntegral`, `contDiffOn_mTildeIntegral`, `contDiffOn_mIntegral`,
  `contDiffOn_mRatio`, `contDiffOn_xiFun`, `deriv_mRatio_neg`, `strictAntiOn_mRatio`,
  `mul_lt_mRatio`: smoothness on `(0, ∞)`, strict antitonicity of `M_i / M̃_i`, and strict lower
  bound `c * m < mRatio c m β`.
* `tendsto_besselK_zero_div_one_nhdsGT_zero`, `tendsto_besselK_zero_div_one_atTop`,
  `tendsto_mRatio_nhdsGT_zero`, `tendsto_mRatio_atTop`, `tendsto_xiFun_nhdsGT_zero`,
  `tendsto_xiFun_atTop`, `mTildeProdRatio`, `tendsto_mTildeProdRatio_mul_exp_atTop`,
  `tendsto_mTildeProdRatio_atTop_of_pos`, `tendsto_mTildeProdRatio_atTop_of_neg`,
  `errata_line553_mTildeProdRatio_inverted_mass_false`: boundary limits at `0⁺` and `+∞`.

## Source correspondence

* `relativistic_BGK_model_gas_mixtures_07_04_2024.tex`
  (`\label{sec-model}`, `\eqref{limits}`, `\eqref{xiinfty}`, `\eqref{xizero}`).

## Formalization Notes

* Line 439 of `arXiv:2509.02037v1` states `\widetilde{M}_i(\widetilde{\beta}) =
  2\pi (m_i c) / (c \widetilde{\beta}) K_1(m_i c^2 \widetilde{\beta})`; the true coefficient
  is `4 * π * m / β` (matching `2 * π * (m * c)^2 * (K_2 - K_0)` via `K_2 - K_0 = (2/x) K_1`).
* Line 553 of `arXiv:2509.02037v1` writes the large-`β` asymptotic of
  `\widetilde{M}_3 \widetilde{M}_4 / (\widetilde{M}_1 \widetilde{M}_2)` with inverted mass factor
  `(m_1 m_2 / (m_3 m_4))^{1/2} exp(c \widetilde{\beta} \Delta m)`; the true leading asymptotic is
  `√(m_3 m_4 / (m_1 m_2)) * exp(c^2 * Δm * β)` (`tendsto_mTildeProdRatio_mul_exp_atTop`,
  `errata_line553_mTildeProdRatio_inverted_mass_false`).
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2509_02037

/-! ### Radial coordinates, hyperbolic substitution, and integrability on `Mom3` -/

private lemma volume_real_ball_mom3_one :
    (volume : Measure Mom3).real (Metric.ball 0 1) = 4 * Real.pi / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma integral_mom3_radial (f : ℝ → ℝ) :
    ∫ p : Mom3, f ‖p‖ = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  rw [integral_fun_norm_addHaar (volume : Measure Mom3) f]
  have hdim : Module.finrank ℝ Mom3 = 3 := finrank_euclideanSpace_fin
  rw [hdim, volume_real_ball_mom3_one]
  simp only [Nat.reduceSub, smul_eq_mul, nsmul_eq_mul]
  ring

private lemma mul_sinh_image_Ioi {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ ↦ a * Real.sinh t) '' Ioi 0 = Ioi 0 := by
  ext r
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact mul_pos ha (Real.sinh_pos_iff.mpr ht)
  · intro hr
    set y : ℝ := r / a
    have hy : 0 < y := div_pos hr ha
    set u : ℝ := y + √(y ^ 2 + 1)
    have hu1 : 1 < u := by
      have hsq : 1 < √(y ^ 2 + 1) := by
        conv_lhs => rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by linarith [sq_pos_of_pos hy])
      linarith
    refine ⟨Real.log u, Real.log_pos hu1, ?_⟩
    have hu_pos : 0 < u := zero_lt_one.trans hu1
    have hprod : (y + √(y ^ 2 + 1)) * (√(y ^ 2 + 1) - y) = 1 := by
      rw [show (y + √(y ^ 2 + 1)) * (√(y ^ 2 + 1) - y) =
        (√(y ^ 2 + 1)) ^ 2 - y ^ 2 by ring, Real.sq_sqrt (by positivity)]
      ring
    have hinv : u⁻¹ = √(y ^ 2 + 1) - y := inv_eq_of_mul_eq_one_right hprod
    rw [Real.sinh_eq, Real.exp_log hu_pos, Real.exp_neg, Real.exp_log hu_pos, hinv]
    have h2y : (u - (√(y ^ 2 + 1) - y)) / 2 = y := by dsimp [u]; ring
    rw [h2y, mul_div_cancel₀ _ ha.ne']

private lemma mul_sinh_injOn {a : ℝ} (ha : 0 < a) :
    InjOn (fun t : ℝ ↦ a * Real.sinh t) (Ioi 0) :=
  fun _ _ _ _ h ↦ Real.sinh_strictMono.injective (mul_left_cancel₀ ha.ne' h)

private lemma sqrt_sq_add_mul_sinh_sq {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    √(a ^ 2 + (a * Real.sinh t) ^ 2) = a * Real.cosh t := by
  have hcosh : a ^ 2 + (a * Real.sinh t) ^ 2 = (a * Real.cosh t) ^ 2 := by
    have h := Real.cosh_sq_sub_sinh_sq t
    linear_combination -a ^ 2 * h
  rw [hcosh, Real.sqrt_sq (mul_nonneg ha (Real.cosh_pos t).le)]

private lemma two_mul_sinh_sq_eq_cosh_two_mul_sub_one (t : ℝ) :
    2 * Real.sinh t ^ 2 = Real.cosh (2 * t) - 1 := by
  have h2 : Real.cosh (2 * t) = Real.cosh t ^ 2 + Real.sinh t ^ 2 := by
    rw [two_mul, Real.cosh_add, sq, sq]
  have h1 := Real.cosh_sq_sub_sinh_sq t
  linarith

private lemma four_mul_sinh_sq_mul_cosh (t : ℝ) :
    4 * Real.sinh t ^ 2 * Real.cosh t = Real.cosh (3 * t) - Real.cosh t := by
  have h3 : Real.cosh (3 * t) = Real.cosh (2 * t) * Real.cosh t +
      Real.sinh (2 * t) * Real.sinh t := by
    rw [show 3 * t = 2 * t + t by ring, Real.cosh_add]
  have hs2 : Real.sinh (2 * t) = 2 * Real.sinh t * Real.cosh t := by
    rw [two_mul, Real.sinh_add]
    ring
  have hc2 := two_mul_sinh_sq_eq_cosh_two_mul_sub_one t
  rw [h3, hs2]
  linear_combination Real.cosh t * hc2

private lemma integrableOn_exp_neg_mul_cosh_mul_sinh_sq_mul_cosh {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.sinh t ^ 2 * Real.cosh t)
      (Ioi 0) := by
  refine (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 3 hx).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have hnn : 0 ≤ Real.exp (-x * Real.cosh t) * Real.sinh t ^ 2 * Real.cosh t := by
    positivity [Real.cosh_pos t]
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hle : Real.sinh t ^ 2 * Real.cosh t ≤ Real.cosh (3 * t) := by
    have h4 := four_mul_sinh_sq_mul_cosh t
    have hcp : 0 < Real.cosh t := Real.cosh_pos t
    have hc3 : 0 < Real.cosh (3 * t) := Real.cosh_pos (3 * t)
    linarith
  calc Real.exp (-x * Real.cosh t) * Real.sinh t ^ 2 * Real.cosh t
      = Real.exp (-x * Real.cosh t) * (Real.sinh t ^ 2 * Real.cosh t) := by ring
    _ ≤ Real.exp (-x * Real.cosh t) * Real.cosh (3 * t) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- Integrability of `p ↦ exp (-c * β * energy c m p)` on `Mom3` for positive `c, m, β`. -/
theorem integrable_exp_neg_mul_energy {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    Integrable (fun p : Mom3 ↦ Real.exp (-c * β * energy c m p)) := by
  have ha : 0 < c * m := mul_pos hc hm
  have hx : 0 < m * c ^ 2 * β := by positivity
  have hfun : (fun p : Mom3 ↦ Real.exp (-c * β * energy c m p)) =
      fun p : Mom3 ↦ Real.exp (-c * β * √((c * m) ^ 2 + ‖p‖ ^ 2)) := by
    ext p
    rw [energy_def]
  rw [hfun, integrable_fun_norm_addHaar (volume : Measure Mom3)
    (f := fun r : ℝ ↦ Real.exp (-c * β * √((c * m) ^ 2 + r ^ 2)))]
  simp only [Nat.reduceSub, finrank_euclideanSpace_fin, smul_eq_mul]
  rw [← mul_sinh_image_Ioi ha, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (fun t _ ↦ ((Real.hasDerivAt_sinh t).const_mul (c * m)).hasDerivWithinAt)
    (mul_sinh_injOn ha)]
  have hbase : IntegrableOn
      (fun t : ℝ ↦ (c * m) ^ 3 * (Real.exp (-(m * c ^ 2 * β) * Real.cosh t) *
        Real.sinh t ^ 2 * Real.cosh t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_cosh_mul_sinh_sq_mul_cosh hx).const_mul ((c * m) ^ 3)
  refine hbase.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, abs_of_pos (mul_pos ha (Real.cosh_pos t)),
    sqrt_sq_add_mul_sinh_sq ha.le t]
  have hexp : -c * β * (c * m * Real.cosh t) = -(m * c ^ 2 * β) * Real.cosh t := by ring
  rw [hexp]
  ring

/-- Integrability of `p ↦ exp (-c * β * energy c m p) / energy c m p` on `Mom3`. -/
theorem integrable_exp_neg_mul_energy_div {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    Integrable (fun p : Mom3 ↦ Real.exp (-c * β * energy c m p) / energy c m p) := by
  have hae : AEStronglyMeasurable
      (fun p : Mom3 ↦ Real.exp (-c * β * energy c m p) / energy c m p) volume :=
    ((Continuous.div (by fun_prop) (continuous_energy c m) fun p ↦
      (energy_pos hc hm p).ne')).aestronglyMeasurable
  refine ((integrable_exp_neg_mul_energy hc hm hβ).const_mul (c * m)⁻¹).mono' hae ?_
  filter_upwards with p
  have hep : 0 < energy c m p := energy_pos hc hm p
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hep), div_eq_mul_inv,
    mul_comm (c * m)⁻¹]
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ hep (mul_pos hc hm)).mpr (mul_le_energy hc.le hm.le p)) (Real.exp_pos _).le

/-- Integrability of `p ↦ energy c m p * exp (-c * β * energy c m p)` on `Mom3`. -/
theorem integrable_energy_mul_exp_neg_mul_energy {c m β : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    Integrable (fun p : Mom3 ↦ energy c m p * Real.exp (-c * β * energy c m p)) := by
  set δ : ℝ := c * β / 2
  have hδ : 0 < δ := by positivity
  refine ((integrable_exp_neg_mul_energy hc hm (half_pos hβ)).const_mul δ⁻¹).mono'
    (by fun_prop) ?_
  filter_upwards with p
  have hep : 0 ≤ energy c m p := energy_nonneg c m p
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hep (Real.exp_pos _).le)]
  have hlin : δ * energy c m p ≤ Real.exp (δ * energy c m p) := by
    linarith [Real.add_one_le_exp (δ * energy c m p)]
  have h1 : energy c m p ≤ δ⁻¹ * Real.exp (δ * energy c m p) := by
    calc energy c m p = δ⁻¹ * (δ * energy c m p) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * Real.exp (δ * energy c m p) := mul_le_mul_of_nonneg_left hlin (by positivity)
  calc energy c m p * Real.exp (-c * β * energy c m p)
      ≤ δ⁻¹ * Real.exp (δ * energy c m p) * Real.exp (-c * β * energy c m p) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = δ⁻¹ * Real.exp (-c * (β / 2) * energy c m p) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [δ]
        ring

/-! ### Modified Bessel evaluations of `mIntegral`, `mTildeIntegral`, `mRatio`, and `xiFun` -/

private lemma integral_exp_neg_mul_cosh_mul_sinh_sq_mul_cosh {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.sinh t ^ 2 * Real.cosh t =
      x⁻¹ * Real.besselK 2 x := by
  let F : ℝ → ℝ := fun t ↦ -x⁻¹ * Real.sinh t * Real.cosh t * Real.exp (-x * Real.cosh t)
  let F' : ℝ → ℝ := fun t ↦
    Real.exp (-x * Real.cosh t) * Real.sinh t ^ 2 * Real.cosh t -
      x⁻¹ * (Real.exp (-x * Real.cosh t) * Real.cosh (2 * t))
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ -x⁻¹ * Real.sinh u * Real.cosh u)
        (-x⁻¹ * Real.cosh (2 * t)) t := by
      have hsc := (Real.hasDerivAt_sinh t).mul (Real.hasDerivAt_cosh t)
      have h2t : Real.cosh t * Real.cosh t + Real.sinh t * Real.sinh t = Real.cosh (2 * t) := by
        rw [two_mul, Real.cosh_add]
      have hsc' : HasDerivAt (fun u : ℝ ↦ Real.sinh u * Real.cosh u) (Real.cosh (2 * t)) t :=
        hsc.congr_deriv h2t
      simpa [mul_assoc] using (hsc'.const_mul (-x⁻¹)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-x * Real.cosh u))
        ((-x * Real.sinh t) * Real.exp (-x * Real.cosh t)) t :=
      ((Real.hasDerivAt_cosh t).const_mul (-x)).exp.congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [F']
    field_simp [hx.ne']
    ring
  have hF'_int : IntegrableOn F' (Ioi 0) :=
    (integrableOn_exp_neg_mul_cosh_mul_sinh_sq_mul_cosh hx).sub
      ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh 2 hx).const_mul x⁻¹)
  have htop : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦
        x⁻¹ * (2 / x) ^ 2 * ((x / 2 * Real.exp t) ^ 2 * Real.exp (-(x / 2 * Real.exp t))))
        atTop (𝓝 0) := by
      have hu : Tendsto (fun t : ℝ ↦ x / 2 * Real.exp t) atTop atTop :=
        Real.tendsto_exp_atTop.const_mul_atTop (half_pos hx)
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hu).const_mul
        (x⁻¹ * (2 / x) ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
    have hsn : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht
    have hcs : Real.cosh t ≤ Real.exp t := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ t)]
    have hsc : Real.sinh t ≤ Real.exp t := (Real.sinh_lt_cosh t).le.trans hcs
    have hce : Real.exp t / 2 ≤ Real.cosh t := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-t)]
    have hexp_le : Real.exp (-x * Real.cosh t) ≤ Real.exp (-(x / 2 * Real.exp t)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hx),
      abs_of_nonneg hsn, abs_of_pos (Real.cosh_pos t), abs_of_pos (Real.exp_pos _)]
    calc x⁻¹ * Real.sinh t * Real.cosh t * Real.exp (-x * Real.cosh t)
        ≤ x⁻¹ * Real.exp t * Real.exp t * Real.exp (-(x / 2 * Real.exp t)) := by
          gcongr
      _ = x⁻¹ * (2 / x) ^ 2 * ((x / 2 * Real.exp t) ^ 2 * Real.exp (-(x / 2 * Real.exp t))) := by
          field_simp [hx.ne']
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'_int htop
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hsplit : ∫ t in Ioi (0 : ℝ), F' t =
      (∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.sinh t ^ 2 * Real.cosh t) -
        x⁻¹ * Real.besselK 2 x := by
    dsimp only [F']
    rw [integral_sub (integrableOn_exp_neg_mul_cosh_mul_sinh_sq_mul_cosh hx)
      ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh 2 hx).const_mul x⁻¹),
      integral_const_mul, ← Real.besselK_def]
  rw [hsplit] at hftc
  linarith

/-- Spherical Bessel evaluation of `mIntegral`:
`mIntegral c m β = 4 * π * (m * c)^2 / (c * β) * K_2(m * c^2 * β)`. -/
theorem mIntegral_eq_besselK_two {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    mIntegral c m β = 4 * Real.pi * (m * c) ^ 2 / (c * β) * Real.besselK 2 (m * c ^ 2 * β) := by
  have ha : 0 < c * m := mul_pos hc hm
  have hx : 0 < m * c ^ 2 * β := by positivity
  rw [mIntegral_def]
  have hrad : (∫ p : Mom3, Real.exp (-c * β * energy c m p)) =
      ∫ p : Mom3, Real.exp (-c * β * √((c * m) ^ 2 + ‖p‖ ^ 2)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [energy_def]
  rw [hrad, integral_mom3_radial (fun r : ℝ ↦ Real.exp (-c * β * √((c * m) ^ 2 + r ^ 2))),
    ← mul_sinh_image_Ioi ha,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ ((Real.hasDerivAt_sinh t).const_mul (c * m)).hasDerivWithinAt)
      (mul_sinh_injOn ha)]
  have hcongr : (∫ t in Ioi (0 : ℝ),
        |c * m * Real.cosh t| •
          ((c * m * Real.sinh t) ^ 2 *
            Real.exp (-c * β * √((c * m) ^ 2 + (c * m * Real.sinh t) ^ 2)))) =
      (c * m) ^ 3 * ∫ t in Ioi (0 : ℝ),
        Real.exp (-(m * c ^ 2 * β) * Real.cosh t) * Real.sinh t ^ 2 * Real.cosh t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [smul_eq_mul, abs_of_pos (mul_pos ha (Real.cosh_pos t)), sqrt_sq_add_mul_sinh_sq ha.le t]
    have hexp : -c * β * (c * m * Real.cosh t) = -(m * c ^ 2 * β) * Real.cosh t := by ring
    rw [hexp]
    ring
  rw [hcongr, integral_exp_neg_mul_cosh_mul_sinh_sq_mul_cosh hx]
  field_simp [hc.ne', hm.ne', hβ.ne']

/-- Difference-of-Bessel representation of `mTildeIntegral`:
`mTildeIntegral c m β = 2 * π * (m * c)^2 * (K_2(m * c^2 * β) - K_0(m * c^2 * β))`. -/
theorem mTildeIntegral_eq_besselK_sub {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    mTildeIntegral c m β =
      2 * Real.pi * (m * c) ^ 2 *
        (Real.besselK 2 (m * c ^ 2 * β) - Real.besselK 0 (m * c ^ 2 * β)) := by
  have ha : 0 < c * m := mul_pos hc hm
  have hx : 0 < m * c ^ 2 * β := by positivity
  rw [mTildeIntegral_def]
  have hrad : (∫ p : Mom3, Real.exp (-c * β * energy c m p) / energy c m p) =
      ∫ p : Mom3, Real.exp (-c * β * √((c * m) ^ 2 + ‖p‖ ^ 2)) / √((c * m) ^ 2 + ‖p‖ ^ 2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [energy_def]
  rw [hrad, integral_mom3_radial
    (fun r : ℝ ↦ Real.exp (-c * β * √((c * m) ^ 2 + r ^ 2)) / √((c * m) ^ 2 + r ^ 2)),
    ← mul_sinh_image_Ioi ha,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ ((Real.hasDerivAt_sinh t).const_mul (c * m)).hasDerivWithinAt)
      (mul_sinh_injOn ha)]
  have hcongr : (∫ t in Ioi (0 : ℝ),
        |c * m * Real.cosh t| •
          ((c * m * Real.sinh t) ^ 2 *
            (Real.exp (-c * β * √((c * m) ^ 2 + (c * m * Real.sinh t) ^ 2)) /
              √((c * m) ^ 2 + (c * m * Real.sinh t) ^ 2)))) =
      ((c * m) ^ 2 / 2) * ∫ t in Ioi (0 : ℝ),
        (Real.exp (-(m * c ^ 2 * β) * Real.cosh t) * Real.cosh (2 * t) -
          Real.exp (-(m * c ^ 2 * β) * Real.cosh t) * Real.cosh (0 * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hcm_pos : 0 < c * m * Real.cosh t := mul_pos ha (Real.cosh_pos t)
    rw [smul_eq_mul, abs_of_pos hcm_pos, sqrt_sq_add_mul_sinh_sq ha.le t]
    have hexp : -c * β * (c * m * Real.cosh t) = -(m * c ^ 2 * β) * Real.cosh t := by ring
    have h2s := two_mul_sinh_sq_eq_cosh_two_mul_sub_one t
    have hs2 : Real.sinh t ^ 2 = (Real.cosh (2 * t) - 1) / 2 := by linarith [h2s]
    rw [hexp, zero_mul, Real.cosh_zero, mul_one]
    field_simp [hcm_pos.ne']
    rw [hs2]
    ring
  rw [hcongr, integral_sub (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 2 hx)
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hx), ← Real.besselK_def, ← Real.besselK_def]
  ring

/-- Single-Bessel evaluation of `mTildeIntegral`:
`mTildeIntegral c m β = 4 * π * m / β * K_1(m * c^2 * β)`. -/
theorem mTildeIntegral_eq_besselK_one {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    mTildeIntegral c m β = 4 * Real.pi * m / β * Real.besselK 1 (m * c ^ 2 * β) := by
  have hx : 0 < m * c ^ 2 * β := by positivity
  have hrec := Real.besselK_add_one_sub_besselK_sub_one 1 hx
  norm_num at hrec
  rw [mTildeIntegral_eq_besselK_sub hc hm hβ, hrec]
  field_simp [hc.ne', hm.ne', hβ.ne']
  ring

/-- Positivity of `mIntegral` for `0 < c`, `0 < m`, `0 < β`. -/
private theorem mIntegral_pos {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    0 < mIntegral c m β := by
  rw [mIntegral_eq_besselK_two hc hm hβ]
  exact mul_pos (div_pos (by positivity [Real.pi_pos]) (mul_pos hc hβ))
    (Real.besselK_pos 2 (by positivity))

/-- Positivity of `mTildeIntegral` for `0 < c`, `0 < m`, `0 < β`. -/
private theorem mTildeIntegral_pos {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    0 < mTildeIntegral c m β := by
  rw [mTildeIntegral_eq_besselK_one hc hm hβ]
  exact mul_pos (div_pos (by positivity [Real.pi_pos]) hβ) (Real.besselK_pos 1 (by positivity))

/-- Bessel-ratio identity
`M_i(β̃) / M̃_i(β̃) = 2 / (c β̃) + m_i c K_0(m_i c^2 β̃) / K_1(m_i c^2 β̃)`. -/
theorem mRatio_eq_besselK {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    mRatio c m β =
      2 / (c * β) +
        m * c * (Real.besselK 0 (m * c ^ 2 * β) / Real.besselK 1 (m * c ^ 2 * β)) := by
  have hx : 0 < m * c ^ 2 * β := by positivity
  have hrec := Real.besselK_add_one_sub_besselK_sub_one 1 hx
  norm_num at hrec
  have hk1 : Real.besselK 1 (m * c ^ 2 * β) ≠ 0 := (Real.besselK_pos 1 hx).ne'
  rw [mRatio_apply, mIntegral_eq_besselK_two hc hm hβ, mTildeIntegral_eq_besselK_one hc hm hβ,
    show Real.besselK 2 (m * c ^ 2 * β) =
      Real.besselK 0 (m * c ^ 2 * β) + 2 / (m * c ^ 2 * β) * Real.besselK 1 (m * c ^ 2 * β) by
      linarith]
  field_simp [hc.ne', hm.ne', hβ.ne', Real.pi_pos.ne', hk1]
  ring

/-- Cancellation of `2 / (c β̃)` in `xiFun`:
`ξ(β̃) = ∑_{i=0,1} m_i c K_0/K_1 - ∑_{i=2,3} m_i c K_0/K_1`. -/
theorem xiFun_eq_besselK {c : ℝ} {m : Fin 4 → ℝ} {β : ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hβ : 0 < β) :
    xiFun c m β =
      m 0 * c * (Real.besselK 0 (m 0 * c ^ 2 * β) / Real.besselK 1 (m 0 * c ^ 2 * β)) +
        m 1 * c * (Real.besselK 0 (m 1 * c ^ 2 * β) / Real.besselK 1 (m 1 * c ^ 2 * β)) -
        m 2 * c * (Real.besselK 0 (m 2 * c ^ 2 * β) / Real.besselK 1 (m 2 * c ^ 2 * β)) -
        m 3 * c * (Real.besselK 0 (m 3 * c ^ 2 * β) / Real.besselK 1 (m 3 * c ^ 2 * β)) := by
  rw [xiFun_def, mRatio_eq_besselK hc (hm 0) hβ, mRatio_eq_besselK hc (hm 1) hβ,
    mRatio_eq_besselK hc (hm 2) hβ, mRatio_eq_besselK hc (hm 3) hβ]
  ring

/-! ### Smoothness, derivatives, monotonicity, and lower bound -/

/-- Derivative of `M̃_i`: `d/dβ M̃_i(β) = -c * M_i(β)` for `0 < β`. -/
theorem hasDerivAt_mTildeIntegral {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    HasDerivAt (mTildeIntegral c m) (-c * mIntegral c m β) β := by
  have hx : 0 < m * c ^ 2 * β := by positivity
  let g : ℝ → ℝ := fun y ↦ 4 * Real.pi * m / y * Real.besselK 1 (m * c ^ 2 * y)
  have hev : g =ᶠ[𝓝 β] mTildeIntegral c m := by
    filter_upwards [eventually_gt_nhds hβ] with y hy
    exact (mTildeIntegral_eq_besselK_one hc hm hy).symm
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 4 * Real.pi * m / y)
      (-(4 * Real.pi * m) / β ^ 2) β := by
    have hi := (hasDerivAt_inv hβ.ne').const_mul (4 * Real.pi * m)
    simpa [div_eq_mul_inv] using hi
  have hd_K : HasDerivAt (fun y : ℝ ↦ Real.besselK 1 (m * c ^ 2 * y))
      ((m * c ^ 2) * ((1 / (m * c ^ 2 * β)) * Real.besselK 1 (m * c ^ 2 * β) -
        Real.besselK 2 (m * c ^ 2 * β))) β := by
    have hdk1 : HasDerivAt (Real.besselK 1)
        ((1 / (m * c ^ 2 * β)) * Real.besselK 1 (m * c ^ 2 * β) -
          Real.besselK 2 (m * c ^ 2 * β)) (m * c ^ 2 * β) := by
      refine (Real.hasDerivAt_besselK 1 hx).congr_deriv ?_
      rw [← (Real.hasDerivAt_besselK 1 hx).deriv, Real.deriv_besselK 1 hx]
      norm_num
    have hlin : HasDerivAt (fun y : ℝ ↦ m * c ^ 2 * y) (m * c ^ 2) β := by
      simpa using (hasDerivAt_id β).const_mul (m * c ^ 2)
    exact (hdk1.comp β hlin).congr_deriv (by ring)
  refine (hd_inv.mul hd_K).congr_of_eventuallyEq hev.symm |>.congr_deriv ?_
  rw [mIntegral_eq_besselK_two hc hm hβ]
  field_simp [hc.ne', hm.ne', hβ.ne']
  ring

/-- `mTildeIntegral c m` is `C^∞` on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_mTildeIntegral {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    ContDiffOn ℝ ∞ (mTildeIntegral c m) (Ioi 0) := by
  let g : ℝ → ℝ := fun β ↦ 4 * Real.pi * m / β * Real.besselK 1 (m * c ^ 2 * β)
  have hg : ContDiffOn ℝ ∞ g (Ioi 0) := by
    have h1 : ContDiffOn ℝ ∞ (fun β : ℝ ↦ 4 * Real.pi * m / β) (Ioi 0) :=
      contDiffOn_const.div contDiffOn_id fun _ hβ ↦ ne_of_gt hβ
    have h2 : ContDiffOn ℝ ∞ (fun β : ℝ ↦ Real.besselK 1 (m * c ^ 2 * β)) (Ioi 0) :=
      (Real.contDiffOn_besselK_Ioi 1).comp (contDiffOn_const.mul contDiffOn_id)
        fun β (hβ : β ∈ Ioi 0) ↦ show 0 < m * c ^ 2 * β by have : 0 < β := hβ; positivity
    exact h1.mul h2
  exact hg.congr fun β hβ ↦ mTildeIntegral_eq_besselK_one hc hm hβ

/-- `mIntegral c m` is `C^∞` on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_mIntegral {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    ContDiffOn ℝ ∞ (mIntegral c m) (Ioi 0) := by
  let g : ℝ → ℝ := fun β ↦ 4 * Real.pi * (m * c) ^ 2 / (c * β) * Real.besselK 2 (m * c ^ 2 * β)
  have hg : ContDiffOn ℝ ∞ g (Ioi 0) := by
    have h1 : ContDiffOn ℝ ∞ (fun β : ℝ ↦ 4 * Real.pi * (m * c) ^ 2 / (c * β)) (Ioi 0) :=
      contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id)
        fun β hβ ↦ (mul_pos hc hβ).ne'
    have h2 : ContDiffOn ℝ ∞ (fun β : ℝ ↦ Real.besselK 2 (m * c ^ 2 * β)) (Ioi 0) :=
      (Real.contDiffOn_besselK_Ioi 2).comp (contDiffOn_const.mul contDiffOn_id)
        fun β (hβ : β ∈ Ioi 0) ↦ show 0 < m * c ^ 2 * β by have : 0 < β := hβ; positivity
    exact h1.mul h2
  exact hg.congr fun β hβ ↦ mIntegral_eq_besselK_two hc hm hβ

/-- `mRatio c m` is `C^∞` on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_mRatio {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    ContDiffOn ℝ ∞ (mRatio c m) (Ioi 0) := by
  have h : (mRatio c m) = fun β ↦ mIntegral c m β / mTildeIntegral c m β := by
    ext β; exact mRatio_apply c m β
  rw [h]
  exact (contDiffOn_mIntegral hc hm).div (contDiffOn_mTildeIntegral hc hm)
    fun β hβ ↦ (mTildeIntegral_pos hc hm hβ).ne'

/-- `xiFun c m` is `C^∞` on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_xiFun {c : ℝ} {m : Fin 4 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) :
    ContDiffOn ℝ ∞ (xiFun c m) (Ioi 0) := by
  have h : xiFun c m = fun β ↦
      mRatio c (m 0) β + mRatio c (m 1) β - mRatio c (m 2) β - mRatio c (m 3) β := by
    ext β; exact xiFun_def c m β
  rw [h]
  exact (((contDiffOn_mRatio hc (hm 0)).add (contDiffOn_mRatio hc (hm 1))).sub
    (contDiffOn_mRatio hc (hm 2))).sub (contDiffOn_mRatio hc (hm 3))

/-- `mTildeIntegral c m` is continuous on `(0, ∞)`. -/
theorem continuousOn_mTildeIntegral {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    ContinuousOn (mTildeIntegral c m) (Ioi 0) :=
  (contDiffOn_mTildeIntegral hc hm).continuousOn

/-- `mIntegral c m` is continuous on `(0, ∞)`. -/
theorem continuousOn_mIntegral {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    ContinuousOn (mIntegral c m) (Ioi 0) :=
  (contDiffOn_mIntegral hc hm).continuousOn

/-- `mRatio c m` is continuous on `(0, ∞)`. -/
theorem continuousOn_mRatio {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    ContinuousOn (mRatio c m) (Ioi 0) :=
  (contDiffOn_mRatio hc hm).continuousOn

/-- `xiFun c m` is continuous on `(0, ∞)`. -/
theorem continuousOn_xiFun {c : ℝ} {m : Fin 4 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) :
    ContinuousOn (xiFun c m) (Ioi 0) :=
  (contDiffOn_xiFun hc hm).continuousOn

/-- `mTildeIntegral c m` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_mTildeIntegral {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    DifferentiableOn ℝ (mTildeIntegral c m) (Ioi 0) :=
  (contDiffOn_mTildeIntegral hc hm).differentiableOn (by simp)

/-- `mIntegral c m` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_mIntegral {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    DifferentiableOn ℝ (mIntegral c m) (Ioi 0) :=
  (contDiffOn_mIntegral hc hm).differentiableOn (by simp)

/-- `mRatio c m` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_mRatio {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    DifferentiableOn ℝ (mRatio c m) (Ioi 0) :=
  (contDiffOn_mRatio hc hm).differentiableOn (by simp)

/-- `xiFun c m` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_xiFun {c : ℝ} {m : Fin 4 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) :
    DifferentiableOn ℝ (xiFun c m) (Ioi 0) :=
  (contDiffOn_xiFun hc hm).differentiableOn (by simp)

private lemma hasDerivAt_mIntegral {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    HasDerivAt (mIntegral c m)
      (-c * ∫ p : Mom3, energy c m p * Real.exp (-c * β * energy c m p)) β := by
  let F : ℝ → Mom3 → ℝ := fun y p ↦ Real.exp (-c * y * energy c m p)
  let F' : ℝ → Mom3 → ℝ := fun y p ↦ -c * energy c m p * Real.exp (-c * y * energy c m p)
  let bound : Mom3 → ℝ := fun p ↦ c * energy c m p * Real.exp (-c * (β / 2) * energy c m p)
  have hb_int : Integrable bound :=
    (integrable_energy_mul_exp_neg_mul_energy hc hm (half_pos hβ)).const_mul c |>.congr
      (Filter.Eventually.of_forall fun p ↦ by dsimp [bound]; ring)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := bound) (s := Ioi (β / 2)) (Ioi_mem_nhds (half_lt_self hβ))
    (Filter.Eventually.of_forall fun y ↦ (by fun_prop : Continuous (F y)).aestronglyMeasurable)
    (integrable_exp_neg_mul_energy hc hm hβ)
    (by fun_prop : Continuous (F' β)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p y (hy : β / 2 < y) ↦ ?_)
    hb_int
    (Filter.Eventually.of_forall fun p y _ ↦ ?_)).2
  · have hm_eq : (fun y : ℝ ↦ ∫ p : Mom3, F y p) = mIntegral c m := by
      ext y; exact (mIntegral_def c m y).symm
    rw [hm_eq] at hd
    refine hd.congr_deriv ?_
    dsimp only [F']
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by ring)
  · dsimp only [F', bound]
    have hep : 0 ≤ energy c m p := energy_nonneg c m p
    have hcE : 0 ≤ c * energy c m p := mul_nonneg hc.le hep
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hc, abs_of_nonneg hep,
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-c * y * energy c m p) ≤ Real.exp (-c * (β / 2) * energy c m p) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left hexp hcE
  · dsimp only [F, F']
    have h1 : HasDerivAt (fun y : ℝ ↦ -c * y * energy c m p) (-c * energy c m p) y :=
      ((hasDerivAt_id y).const_mul (-c) |>.mul_const (energy c m p)).congr_deriv (by ring)
    exact h1.exp.congr_deriv (by ring)

private lemma mIntegral_variance_pos {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    0 < (∫ p : Mom3, energy c m p * Real.exp (-c * β * energy c m p)) * mTildeIntegral c m β -
      mIntegral c m β ^ 2 := by
  let E : Mom3 → ℝ := energy c m
  let w : Mom3 → ℝ := fun p ↦ Real.exp (-c * β * E p)
  have hw : Integrable w := integrable_exp_neg_mul_energy hc hm hβ
  have hw_div : Integrable (fun p ↦ w p / E p) := integrable_exp_neg_mul_energy_div hc hm hβ
  have hw_mul : Integrable (fun p ↦ E p * w p) :=
    integrable_energy_mul_exp_neg_mul_energy hc hm hβ
  have hp1 : Integrable (fun x : Mom3 × Mom3 ↦ (E x.1 * w x.1) * (w x.2 / E x.2)) :=
    hw_mul.mul_prod hw_div
  have hp2 : Integrable (fun x : Mom3 × Mom3 ↦ (w x.1 / E x.1) * (E x.2 * w x.2)) :=
    hw_div.mul_prod hw_mul
  have hp3 : Integrable (fun x : Mom3 × Mom3 ↦ w x.1 * w x.2) := hw.mul_prod hw
  have hdiff_int : Integrable (fun x : Mom3 × Mom3 ↦
      (E x.1 - E x.2) ^ 2 / (E x.1 * E x.2) * (w x.1 * w x.2)) := by
    refine ((hp1.add hp2).sub (hp3.const_mul 2)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have he1 : E x.1 ≠ 0 := (energy_pos hc hm x.1).ne'
    have he2 : E x.2 ≠ 0 := (energy_pos hc hm x.2).ne'
    dsimp only [Pi.add_apply, Pi.sub_apply]
    field_simp [he1, he2]
    ring
  have heq : 2 * ((∫ p : Mom3, E p * w p) * mTildeIntegral c m β - mIntegral c m β ^ 2) =
      ∫ x : Mom3 × Mom3, (E x.1 - E x.2) ^ 2 / (E x.1 * E x.2) * (w x.1 * w x.2) := by
    have hI1 : (∫ p : Mom3, E p * w p) * mTildeIntegral c m β =
        ∫ x : Mom3 × Mom3, (E x.1 * w x.1) * (w x.2 / E x.2) := by
      dsimp only [E, w]
      rw [mTildeIntegral_def, ← integral_prod_mul, ← Measure.volume_eq_prod Mom3 Mom3]
    have hI2 : (∫ p : Mom3, E p * w p) * mTildeIntegral c m β =
        ∫ x : Mom3 × Mom3, (w x.1 / E x.1) * (E x.2 * w x.2) := by
      dsimp only [E, w]
      rw [mul_comm, mTildeIntegral_def, ← integral_prod_mul, ← Measure.volume_eq_prod Mom3 Mom3]
    have hI3 : mIntegral c m β ^ 2 = ∫ x : Mom3 × Mom3, w x.1 * w x.2 := by
      dsimp only [E, w]
      rw [sq, mIntegral_def, ← integral_prod_mul, ← Measure.volume_eq_prod Mom3 Mom3]
    have hadd := integral_add hp1 hp2
    have hsub := integral_sub (hp1.add hp2) (hp3.const_mul 2)
    have hmul : (2 : ℝ) * ∫ x : Mom3 × Mom3, w x.1 * w x.2 =
        ∫ x : Mom3 × Mom3, 2 * (w x.1 * w x.2) :=
      (integral_const_mul (2 : ℝ) (fun x : Mom3 × Mom3 ↦ w x.1 * w x.2)).symm
    have heq_lhs : 2 * ((∫ p : Mom3, E p * w p) * mTildeIntegral c m β - mIntegral c m β ^ 2) =
        ∫ x : Mom3 × Mom3,
          (E x.1 * w x.1 * (w x.2 / E x.2) + w x.1 / E x.1 * (E x.2 * w x.2)) -
            2 * (w x.1 * w x.2) := by
      dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
      linarith [hI1, hI2, hI3, hadd, hsub, hmul]
    rw [heq_lhs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have he1 : E x.1 ≠ 0 := (energy_pos hc hm x.1).ne'
    have he2 : E x.2 ≠ 0 := (energy_pos hc hm x.2).ne'
    field_simp [he1, he2]
    ring
  have hpos : 0 < ∫ x : Mom3 × Mom3,
      (E x.1 - E x.2) ^ 2 / (E x.1 * E x.2) * (w x.1 * w x.2) := by
    rw [integral_pos_iff_support_of_nonneg_ae _ hdiff_int]
    · have hopen : IsOpen {x : Mom3 × Mom3 | ‖x.1‖ ≠ ‖x.2‖} :=
        (isClosed_eq (continuous_norm.comp continuous_fst)
          (continuous_norm.comp continuous_snd)).isOpen_compl
      have hne : ({x : Mom3 × Mom3 | ‖x.1‖ ≠ ‖x.2‖}).Nonempty := by
        obtain ⟨v, hv⟩ := exists_ne (0 : Mom3)
        exact ⟨(0, v), by simpa using (norm_ne_zero_iff.mpr hv).symm⟩
      have hsub : {x : Mom3 × Mom3 | ‖x.1‖ ≠ ‖x.2‖} ⊆
          Function.support (fun x : Mom3 × Mom3 ↦
            (E x.1 - E x.2) ^ 2 / (E x.1 * E x.2) * (w x.1 * w x.2)) := by
        intro x (hx : ‖x.1‖ ≠ ‖x.2‖)
        have hE_ne : E x.1 ≠ E x.2 := by
          intro hE
          have hsq : E x.1 ^ 2 = E x.2 ^ 2 := congrArg (· ^ 2) hE
          dsimp only [E] at hsq
          rw [energy_sq, energy_sq] at hsq
          have hnsq : ‖x.1‖ ^ 2 = ‖x.2‖ ^ 2 := by linarith
          exact hx ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnsq)
        have h1 : (E x.1 - E x.2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hE_ne)
        have h2 : 0 < E x.1 * E x.2 := mul_pos (energy_pos hc hm x.1) (energy_pos hc hm x.2)
        have h3 : 0 < w x.1 * w x.2 := mul_pos (Real.exp_pos _) (Real.exp_pos _)
        exact mul_ne_zero (div_ne_zero h1 h2.ne') h3.ne'
      exact lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono hsub)
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have h2 : 0 ≤ E x.1 * E x.2 := mul_nonneg (energy_nonneg c m x.1) (energy_nonneg c m x.2)
      have h3 : 0 ≤ w x.1 * w x.2 := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      exact mul_nonneg (div_nonneg (sq_nonneg _) h2) h3
  linarith

/-- Strict negativity of `(M_i / M̃_i)'(β̃)` on `(0, ∞)`. -/
theorem deriv_mRatio_neg {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    deriv (mRatio c m) β < 0 := by
  have hm_eq : mRatio c m = fun y ↦ mIntegral c m y / mTildeIntegral c m y := by
    ext y; exact mRatio_apply c m y
  have hmt_pos : 0 < mTildeIntegral c m β := mTildeIntegral_pos hc hm hβ
  have hd : HasDerivAt (mRatio c m)
      (((-c * ∫ p : Mom3, energy c m p * Real.exp (-c * β * energy c m p)) *
          mTildeIntegral c m β -
        mIntegral c m β * (-c * mIntegral c m β)) / mTildeIntegral c m β ^ 2) β := by
    rw [hm_eq]
    exact (hasDerivAt_mIntegral hc hm hβ).div (hasDerivAt_mTildeIntegral hc hm hβ) hmt_pos.ne'
  rw [hd.deriv]
  have hnum : (-c * ∫ p : Mom3, energy c m p * Real.exp (-c * β * energy c m p)) *
        mTildeIntegral c m β - mIntegral c m β * (-c * mIntegral c m β) =
      -c * ((∫ p : Mom3, energy c m p * Real.exp (-c * β * energy c m p)) *
        mTildeIntegral c m β - mIntegral c m β ^ 2) := by
    ring
  rw [hnum]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hc)
    (mIntegral_variance_pos hc hm hβ)) (sq_pos_of_pos hmt_pos)

/-- `mRatio c m` is strictly antitone on `(0, ∞)`. -/
theorem strictAntiOn_mRatio {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    StrictAntiOn (mRatio c m) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_mRatio hc hm)
    fun _ hx ↦ deriv_mRatio_neg hc hm (interior_subset hx)

/-- Strict lower bound `c * m < mRatio c m β` for `0 < c`, `0 < m`, `0 < β`. -/
theorem mul_lt_mRatio {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    c * m < mRatio c m β := by
  have hmt_pos : 0 < mTildeIntegral c m β := mTildeIntegral_pos hc hm hβ
  rw [mRatio_apply, lt_div_iff₀ hmt_pos]
  have hw := integrable_exp_neg_mul_energy hc hm hβ
  have hcmw := (integrable_exp_neg_mul_energy_div hc hm hβ).const_mul (c * m)
  have hdiff_int : Integrable (fun p : Mom3 ↦
      Real.exp (-c * β * energy c m p) -
        c * m * (Real.exp (-c * β * energy c m p) / energy c m p)) :=
    hw.sub hcmw
  have heq : mIntegral c m β - c * m * mTildeIntegral c m β =
      ∫ p : Mom3, Real.exp (-c * β * energy c m p) -
        c * m * (Real.exp (-c * β * energy c m p) / energy c m p) := by
    rw [mIntegral_def, mTildeIntegral_def, ← integral_const_mul, ← integral_sub hw hcmw]
  have hpos : 0 < ∫ p : Mom3, Real.exp (-c * β * energy c m p) -
      c * m * (Real.exp (-c * β * energy c m p) / energy c m p) := by
    rw [integral_pos_iff_support_of_nonneg_ae _ hdiff_int]
    · have hopen : IsOpen {p : Mom3 | p ≠ 0} := isOpen_ne
      have hne : ({p : Mom3 | p ≠ 0}).Nonempty := exists_ne 0
      have hsub : {p : Mom3 | p ≠ 0} ⊆
          Function.support (fun p : Mom3 ↦
            Real.exp (-c * β * energy c m p) -
              c * m * (Real.exp (-c * β * energy c m p) / energy c m p)) := by
        intro p (hp : p ≠ 0)
        have hlt : c * m < energy c m p := by
          rw [energy_def]
          have hnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp
          nth_rw 1 [← Real.sqrt_sq (mul_nonneg hc.le hm.le)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_pos hnorm))
        have hfrac : c * m / energy c m p < 1 := (div_lt_one (energy_pos hc hm p)).mpr hlt
        have hne0 : 1 - c * m / energy c m p ≠ 0 := sub_ne_zero.mpr hfrac.ne'
        have hfac : Real.exp (-c * β * energy c m p) -
            c * m * (Real.exp (-c * β * energy c m p) / energy c m p) =
            (1 - c * m / energy c m p) * Real.exp (-c * β * energy c m p) := by
          ring
        rw [Function.mem_support, hfac]
        exact mul_ne_zero hne0 (Real.exp_pos _).ne'
      exact lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono hsub)
    · refine Filter.Eventually.of_forall fun p ↦ ?_
      have hle : c * m / energy c m p ≤ 1 :=
        (div_le_one (energy_pos hc hm p)).mpr (mul_le_energy hc.le hm.le p)
      have hfac : Real.exp (-c * β * energy c m p) -
          c * m * (Real.exp (-c * β * energy c m p) / energy c m p) =
          (1 - c * m / energy c m p) * Real.exp (-c * β * energy c m p) := by
        ring
      dsimp only
      rw [hfac]
      exact mul_nonneg (sub_nonneg.mpr hle) (Real.exp_pos _).le
  linarith

/-! ### Asymptotic limits at `0⁺` and `+∞` -/

/-- Small-argument Bessel ratio limit `K_0(x) / K_1(x) → 0` as `x → 0⁺`. -/
theorem tendsto_besselK_zero_div_one_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ Real.besselK 0 x / Real.besselK 1 x) (𝓝[>] 0) (𝓝 0) := by
  have hk1 : Tendsto (fun x : ℝ ↦ x * Real.besselK 1 x) (𝓝[>] 0) (𝓝 1) := by
    have h := Real.tendsto_rpow_mul_besselK_nhdsGT_zero one_pos
    norm_num at h
    exact h
  have hk0 : Tendsto (fun x : ℝ ↦ x * Real.besselK 0 x) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ 2 * √(2 * x) + x * Real.exp (-1)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous fun x : ℝ ↦ 2 * √(2 * x) + x * Real.exp (-1) := by fun_prop
      have h0 : 2 * √(2 * (0 : ℝ)) + 0 * Real.exp (-1) = 0 := by simp
      have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [h0] at ht
      exact ht
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact (mul_pos hx (Real.besselK_pos 0 hx)).le
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with x hx
      have hx0 : 0 < x := hx.1
      have hx2 : x ≤ 2 := hx.2.le
      have hk := Real.besselK_zero_le_log_two_div_add_exp_neg_one hx0 hx2
      have hlog : Real.log (2 / x) ≤ 2 * √(2 / x) := by
        have hsq : 2 / x = (√(2 / x)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        have hu : 0 < √(2 / x) := Real.sqrt_pos.mpr (by positivity)
        calc Real.log (2 / x) = Real.log ((√(2 / x)) ^ 2) := by rw [← hsq]
          _ = 2 * Real.log (√(2 / x)) := Real.log_pow (√(2 / x)) 2
          _ ≤ 2 * (√(2 / x) - 1) := by linarith [Real.log_le_sub_one_of_pos hu]
          _ ≤ 2 * √(2 / x) := by linarith
      have hxsqrt : x * (2 * √(2 / x)) = 2 * √(2 * x) := by
        nth_rw 1 [← Real.sqrt_sq hx0.le]
        rw [mul_left_comm, ← Real.sqrt_mul (sq_nonneg x)]
        congr 2
        field_simp [hx0.ne']
      calc x * Real.besselK 0 x ≤ x * (Real.log (2 / x) + Real.exp (-1)) :=
            mul_le_mul_of_nonneg_left hk hx0.le
        _ ≤ x * (2 * √(2 / x) + Real.exp (-1)) := by gcongr
        _ = 2 * √(2 * x) + x * Real.exp (-1) := by rw [mul_add, hxsqrt]
  have hdiv : Tendsto (fun x : ℝ ↦ (x * Real.besselK 0 x) / (x * Real.besselK 1 x))
      (𝓝[>] 0) (𝓝 (0 / 1)) := hk0.div hk1 one_ne_zero
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact mul_div_mul_left _ _ hx.ne'

/-- Large-argument Bessel ratio limit `K_0(x) / K_1(x) → 1` as `x → ∞`. -/
theorem tendsto_besselK_zero_div_one_atTop :
    Tendsto (fun x : ℝ ↦ Real.besselK 0 x / Real.besselK 1 x) atTop (𝓝 1) := by
  have h0 := Real.tendsto_sqrt_mul_exp_mul_besselK 0
  have h1 := Real.tendsto_sqrt_mul_exp_mul_besselK 1
  have hdiv : Tendsto (fun x : ℝ ↦ (√(2 * x / Real.pi) * Real.exp x * Real.besselK 0 x) /
      (√(2 * x / Real.pi) * Real.exp x * Real.besselK 1 x)) atTop (𝓝 (1 / 1)) :=
    h0.div h1 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hs : √(2 * x / Real.pi) * Real.exp x ≠ 0 := by
    positivity [Real.pi_pos]
  exact mul_div_mul_left _ _ hs

/-- Small-`β` limit `mRatio c m β → +∞` as `β → 0⁺`. -/
theorem tendsto_mRatio_nhdsGT_zero {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    Tendsto (mRatio c m) (𝓝[>] 0) atTop := by
  have h0 : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h1 : Tendsto (fun β : ℝ ↦ 2 / (c * β)) (𝓝[>] 0) atTop := by
    have hmul : Tendsto (fun β : ℝ ↦ c * β) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun _ (hβ : _ ∈ Ioi 0) ↦ mul_pos hc hβ)
      simpa using h0.const_mul c
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp hmul).const_mul_atTop two_pos
  have h2 : Tendsto (fun β : ℝ ↦
      m * c * (Real.besselK 0 (m * c ^ 2 * β) / Real.besselK 1 (m * c ^ 2 * β)))
      (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun β : ℝ ↦ m * c ^ 2 * β) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun _ (hβ : _ ∈ Ioi 0) ↦
          mul_pos (mul_pos hm (sq_pos_of_pos hc)) hβ)
      simpa using h0.const_mul (m * c ^ 2)
    simpa using (tendsto_besselK_zero_div_one_nhdsGT_zero.comp hmul).const_mul (m * c)
  refine (h1.atTop_add h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact (mRatio_eq_besselK hc hm hβ).symm

/-- Large-`β` limit `mRatio c m β → c * m` as `β → ∞`. -/
theorem tendsto_mRatio_atTop {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    Tendsto (mRatio c m) atTop (𝓝 (c * m)) := by
  have h1 : Tendsto (fun β : ℝ ↦ 2 / (c * β)) atTop (𝓝 0) := by
    have h : Tendsto (fun β : ℝ ↦ (2 / c) * β⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (2 / c)
    exact h.congr fun β ↦ by ring
  have h2 : Tendsto (fun β : ℝ ↦
      m * c * (Real.besselK 0 (m * c ^ 2 * β) / Real.besselK 1 (m * c ^ 2 * β)))
      atTop (𝓝 (m * c)) := by
    have hmul : Tendsto (fun β : ℝ ↦ m * c ^ 2 * β) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    simpa using (tendsto_besselK_zero_div_one_atTop.comp hmul).const_mul (m * c)
  have hsum : Tendsto (fun β : ℝ ↦
      2 / (c * β) + m * c * (Real.besselK 0 (m * c ^ 2 * β) / Real.besselK 1 (m * c ^ 2 * β)))
      atTop (𝓝 (c * m)) := by
    simpa [mul_comm] using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (mRatio_eq_besselK hc hm hβ).symm

/-- Small-`β` limit `xiFun c m β → 0` as `β → 0⁺`. -/
theorem tendsto_xiFun_nhdsGT_zero {c : ℝ} {m : Fin 4 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) :
    Tendsto (xiFun c m) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hterm : ∀ i : Fin 4, Tendsto (fun β : ℝ ↦
      m i * c * (Real.besselK 0 (m i * c ^ 2 * β) / Real.besselK 1 (m i * c ^ 2 * β)))
      (𝓝[>] 0) (𝓝 0) := fun i ↦ by
    have hmi : 0 < m i := hm i
    have hmul : Tendsto (fun β : ℝ ↦ m i * c ^ 2 * β) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun _ (hβ : _ ∈ Ioi 0) ↦
          mul_pos (mul_pos hmi (sq_pos_of_pos hc)) hβ)
      simpa using h0.const_mul (m i * c ^ 2)
    simpa using (tendsto_besselK_zero_div_one_nhdsGT_zero.comp hmul).const_mul (m i * c)
  have hsum := (((hterm 0).add (hterm 1)).sub (hterm 2)).sub (hterm 3)
  simp only [add_zero, sub_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact (xiFun_eq_besselK hc hm hβ).symm

/-- Large-`β` limit `xiFun c m β → c * massDefect m` as `β → ∞`. -/
theorem tendsto_xiFun_atTop {c : ℝ} {m : Fin 4 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) :
    Tendsto (xiFun c m) atTop (𝓝 (c * massDefect m)) := by
  have hsum := (((tendsto_mRatio_atTop hc (hm 0)).add (tendsto_mRatio_atTop hc (hm 1))).sub
    (tendsto_mRatio_atTop hc (hm 2))).sub (tendsto_mRatio_atTop hc (hm 3))
  have hlim : c * m 0 + c * m 1 - c * m 2 - c * m 3 = c * massDefect m := by
    rw [massDefect_def]; ring
  rw [hlim] at hsum
  refine hsum.congr (fun β ↦ (xiFun_def c m β).symm)

/-- Ratio of reduced equilibrium densities `(M̃₂ * M̃₃) / (M̃₀ * M̃₁)` appearing in the
mass-action equation. -/
def mTildeProdRatio (c : ℝ) (m : Fin 4 → ℝ) (β : ℝ) : ℝ :=
  (mTildeIntegral c (m 2) β * mTildeIntegral c (m 3) β) /
    (mTildeIntegral c (m 0) β * mTildeIntegral c (m 1) β)

/-- Unfolding formula for `mTildeProdRatio`. -/
theorem mTildeProdRatio_def (c : ℝ) (m : Fin 4 → ℝ) (β : ℝ) :
    mTildeProdRatio c m β =
      (mTildeIntegral c (m 2) β * mTildeIntegral c (m 3) β) /
        (mTildeIntegral c (m 0) β * mTildeIntegral c (m 1) β) := by rfl

/-- Positivity of `mTildeProdRatio` for `0 < c`, `0 < m i`, `0 < β`. -/
theorem mTildeProdRatio_pos {c : ℝ} {m : Fin 4 → ℝ} {β : ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hβ : 0 < β) :
    0 < mTildeProdRatio c m β := by
  rw [mTildeProdRatio_def]
  exact div_pos
    (mul_pos (mTildeIntegral_pos hc (hm 2) hβ) (mTildeIntegral_pos hc (hm 3) hβ))
    (mul_pos (mTildeIntegral_pos hc (hm 0) hβ) (mTildeIntegral_pos hc (hm 1) hβ))

/-- Exponentially rescaled large-`β` asymptotic limit:
`(M̃₂ M̃₃ / (M̃₀ M̃₁)) * exp(-c^2 * Δm * β) → √(m₂ m₃ / (m₀ m₁))` as `β → ∞`. -/
theorem tendsto_mTildeProdRatio_mul_exp_atTop {c : ℝ} {m : Fin 4 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) :
    Tendsto (fun β : ℝ ↦ mTildeProdRatio c m β * Real.exp (-c ^ 2 * massDefect m * β))
      atTop (𝓝 (√(m 2 * m 3 / (m 0 * m 1)))) := by
  let S : Fin 4 → ℝ → ℝ := fun i β ↦
    √(2 * (m i * c ^ 2 * β) / Real.pi) * Real.exp (m i * c ^ 2 * β) *
      Real.besselK 1 (m i * c ^ 2 * β)
  have hS : ∀ i : Fin 4, Tendsto (S i) atTop (𝓝 1) := fun i ↦ by
    have hmul : Tendsto (fun β : ℝ ↦ m i * c ^ 2 * β) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity [hm i])
    exact (Real.tendsto_sqrt_mul_exp_mul_besselK 1).comp hmul
  have hprod : Tendsto (fun β : ℝ ↦
      √(m 2 * m 3 / (m 0 * m 1)) * ((S 2 β * S 3 β) / (S 0 β * S 1 β)))
      atTop (𝓝 (√(m 2 * m 3 / (m 0 * m 1)))) := by
    have hq := ((hS 2).mul (hS 3)).div ((hS 0).mul (hS 1)) (by norm_num)
    simpa using hq.const_mul (√(m 2 * m 3 / (m 0 * m 1)))
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β (hβ : 0 < β)
  have hfac : ∀ i : Fin 4,
      mTildeIntegral c (m i) β =
        (4 * Real.pi / β / √(2 * c ^ 2 * β / Real.pi)) * √(m i) *
          Real.exp (-(m i * c ^ 2 * β)) * S i β := by
    intro i
    have hmi := hm i
    have hsq_split : √(2 * (m i * c ^ 2 * β) / Real.pi) =
        √(m i) * √(2 * c ^ 2 * β / Real.pi) := by
      rw [← Real.sqrt_mul hmi.le]
      congr 1
      ring
    have hring : 4 * Real.pi * m i / β = 4 * Real.pi / β * √(m i) * √(m i) := by
      rw [mul_assoc (4 * Real.pi / β), Real.mul_self_sqrt hmi.le]
      ring
    have hne1 : √(2 * c ^ 2 * β / Real.pi) ≠ 0 := by positivity [Real.pi_pos]
    have hne2 : √(m i) ≠ 0 := (Real.sqrt_pos.mpr hmi).ne'
    have hne3 : Real.exp (m i * c ^ 2 * β) ≠ 0 := (Real.exp_pos _).ne'
    dsimp only [S]
    rw [mTildeIntegral_eq_besselK_one hc hmi hβ, hsq_split, Real.exp_neg, hring]
    field_simp [hβ.ne', hne1, hne2, hne3]
  rw [mTildeProdRatio_def, hfac 0, hfac 1, hfac 2, hfac 3]
  have hA : 4 * Real.pi / β / √(2 * c ^ 2 * β / Real.pi) ≠ 0 := by
    positivity [Real.pi_pos]
  have hsqrt_id : √(m 2 * m 3 / (m 0 * m 1)) = (√(m 2) * √(m 3)) / (√(m 0) * √(m 1)) := by
    rw [Real.sqrt_div (mul_pos (hm 2) (hm 3)).le, Real.sqrt_mul (hm 2).le,
      Real.sqrt_mul (hm 0).le]
  have hexp_id :
      (Real.exp (-(m 2 * c ^ 2 * β)) * Real.exp (-(m 3 * c ^ 2 * β))) /
          (Real.exp (-(m 0 * c ^ 2 * β)) * Real.exp (-(m 1 * c ^ 2 * β))) *
        Real.exp (-c ^ 2 * massDefect m * β) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add, massDefect_def]
    convert Real.exp_zero using 2
    ring
  have hms0 : √(m 0) ≠ 0 := (Real.sqrt_pos.mpr (hm 0)).ne'
  have hms1 : √(m 1) ≠ 0 := (Real.sqrt_pos.mpr (hm 1)).ne'
  have hs0 : S 0 β ≠ 0 := by
    dsimp only [S]
    positivity [Real.pi_pos, hm 0, Real.besselK_pos 1 (by positivity : 0 < m 0 * c ^ 2 * β)]
  have hs1 : S 1 β ≠ 0 := by
    dsimp only [S]
    positivity [Real.pi_pos, hm 1, Real.besselK_pos 1 (by positivity : 0 < m 1 * c ^ 2 * β)]
  rw [hsqrt_id]
  calc √(m 2) * √(m 3) / (√(m 0) * √(m 1)) * (S 2 β * S 3 β / (S 0 β * S 1 β))
      = (√(m 2) * √(m 3) / (√(m 0) * √(m 1)) * (S 2 β * S 3 β / (S 0 β * S 1 β))) * 1 :=
        (mul_one _).symm
    _ = (√(m 2) * √(m 3) / (√(m 0) * √(m 1)) * (S 2 β * S 3 β / (S 0 β * S 1 β))) *
          ((Real.exp (-(m 2 * c ^ 2 * β)) * Real.exp (-(m 3 * c ^ 2 * β))) /
            (Real.exp (-(m 0 * c ^ 2 * β)) * Real.exp (-(m 1 * c ^ 2 * β))) *
            Real.exp (-c ^ 2 * massDefect m * β)) := by rw [hexp_id]
    _ = _ := by field_simp [hA, hms0, hms1, hs0, hs1]

/-- Divergence `mTildeProdRatio c m β → +∞` as `β → ∞` when `0 < massDefect m`. -/
theorem tendsto_mTildeProdRatio_atTop_of_pos {c : ℝ} {m : Fin 4 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hΔ : 0 < massDefect m) :
    Tendsto (mTildeProdRatio c m) atTop atTop := by
  have h1 := tendsto_mTildeProdRatio_mul_exp_atTop hc hm
  have hpos : 0 < √(m 2 * m 3 / (m 0 * m 1)) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (hm 2) (hm 3)) (mul_pos (hm 0) (hm 1)))
  have h2 : Tendsto (fun β : ℝ ↦ Real.exp (c ^ 2 * massDefect m * β)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (mul_pos (sq_pos_of_pos hc) hΔ))
  refine (h1.pos_mul_atTop hpos h2).congr fun β ↦ ?_
  rw [mul_assoc, ← Real.exp_add,
    show -c ^ 2 * massDefect m * β + c ^ 2 * massDefect m * β = 0 by ring, Real.exp_zero, mul_one]

/-- Vanishing `mTildeProdRatio c m β → 0` as `β → ∞` when `massDefect m < 0`. -/
theorem tendsto_mTildeProdRatio_atTop_of_neg {c : ℝ} {m : Fin 4 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hΔ : massDefect m < 0) :
    Tendsto (mTildeProdRatio c m) atTop (𝓝 0) := by
  have h1 := tendsto_mTildeProdRatio_mul_exp_atTop hc hm
  have h2 : Tendsto (fun β : ℝ ↦ Real.exp (c ^ 2 * massDefect m * β)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun β : ℝ ↦ c ^ 2 * massDefect m * β) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (mul_neg_of_pos_of_neg (sq_pos_of_pos hc) hΔ)
    exact Real.tendsto_exp_atBot.comp hlin
  simpa using (h1.mul h2).congr fun β ↦ by
    rw [mul_assoc, ← Real.exp_add,
      show -c ^ 2 * massDefect m * β + c ^ 2 * massDefect m * β = 0 by ring,
      Real.exp_zero, mul_one]

/-- When `m 0 * m 1 ≠ m 2 * m 3` (for example `m = ![1, 1, 2, 2]`), the large-`β` rescaled limit of
`mTildeProdRatio` is `√(m 2 * m 3 / (m 0 * m 1))`, strictly distinct from the inverted mass factor
`√(m 0 * m 1 / (m 2 * m 3))`. -/
theorem errata_line553_mTildeProdRatio_inverted_mass_false {c : ℝ} {m : Fin 4 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hne : m 0 * m 1 ≠ m 2 * m 3) :
    ¬ Tendsto (fun β : ℝ ↦ mTildeProdRatio c m β * Real.exp (-c ^ 2 * massDefect m * β))
        atTop (𝓝 (√(m 0 * m 1 / (m 2 * m 3)))) := by
  intro hfalse
  have htrue := tendsto_mTildeProdRatio_mul_exp_atTop hc hm
  have heq : √(m 2 * m 3 / (m 0 * m 1)) = √(m 0 * m 1 / (m 2 * m 3)) :=
    tendsto_nhds_unique htrue hfalse
  have h01 : 0 < m 0 * m 1 := mul_pos (hm 0) (hm 1)
  have h23 : 0 < m 2 * m 3 := mul_pos (hm 2) (hm 3)
  have hsq : m 2 * m 3 / (m 0 * m 1) = m 0 * m 1 / (m 2 * m 3) := by
    have := congrArg (fun x : ℝ ↦ x ^ 2) heq
    simpa [Real.sq_sqrt (div_nonneg h23.le h01.le), Real.sq_sqrt (div_nonneg h01.le h23.le)]
      using this
  rw [div_eq_div_iff h01.ne' h23.ne'] at hsq
  exact hne (by nlinarith)

end Papers.arxiv_2509_02037

end
