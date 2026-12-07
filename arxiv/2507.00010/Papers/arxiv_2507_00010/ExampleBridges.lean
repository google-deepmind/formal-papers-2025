module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yin Peng, Bing-Zhao Li, "The 2p order
   Heisenberg-Pauli-Weyl uncertainty principles related to the offset linear canonical
   transform", arXiv:2507.00010 (v2), https://arxiv.org/abs/2507.00010. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00010.Examples

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Section 3 to Section 4 Bridges for Example 1 (`arXiv:2507.00010v2`)

This module connects the general $C^1$ Section 3 theorems (`olct_shw_2p`, `olct_hpw_order_one`,
and `fourier_shw_2p`) directly to the Example 1 functionals (`exampleShwShift`, `exampleShwBound`,
`tableBoundHPW`, `tableBoundSHW`) defined in `Papers.arxiv_2507_00010.Examples` for Jia-Yin
Peng and Bing-Zhao Li, *"The $2p$ order Heisenberg–Pauli–Weyl uncertainty principles related to the
offset linear canonical transform"*, `arXiv:2507.00010v2`.

## Main declarations

* `Papers.arxiv_2507_00010.exampleSignal_shwAuxShift_eq_of_ae`: identifies `shwAuxShift` on
  `exampleSignal` with `exampleShwShift` for any a.e. representative of `h : Lp ℂ 2 volume`.
* `Papers.arxiv_2507_00010.exampleSignal_lagrangeHpwSeries_eq`: exact evaluation of
  `lagrangeHpwSeries` on `exampleSignal`.
* `Papers.arxiv_2507_00010.exampleSignal_shw_lower_bound_eq`: identifies the lower bound of
  `olct_shw_2p` on `exampleSignal` with `exampleShwBound (M 0 1) r h`.
* `Papers.arxiv_2507_00010.exampleSignal_shw_bound_from_olct`: specializes the general $C^1$
  Theorem 3.4 (`olct_shw_2p`) to obtain `exampleShwBound (M 0 1) r h ≤ Real.sqrt (tableBoundSHW
  (M 0 1) r)`.
* `Papers.arxiv_2507_00010.exampleSignal_hpw_bound_from_olct`: specializes Corollary 1
  (`olct_hpw_order_one`) to obtain `Real.sqrt (tableBoundHPW (M 0 1) r) ≤ Real.sqrt
  (tableBoundSHW (M 0 1) r)`.
* `Papers.arxiv_2507_00010.exampleSignal_shw_bound_from_fourier`: specializes the Fourier $2p$
  SHW inequality (`fourier_shw_2p`) at `Matrix.SpecialLinearGroup.fourierMatrix` and `κ = 0` to
  obtain `exampleShwBound 1 r h ≤ Real.sqrt (tableBoundSHW 1 r)`.

## Source correspondence

* Section 3 (`\label{thm3.2}`, `\eqref{2}`, `\eqref{31}`) →
  Section 4: `exampleSignal_shw_bound_from_olct`,
  `exampleSignal_hpw_bound_from_olct`, `exampleSignal_shw_bound_from_fourier`.
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace MatrixGroups RealInnerProductSpace Real
  Topology

namespace Papers.arxiv_2507_00010

section ExampleOneBridges

private lemma lp_norm_sq_complex_eq_integral_bridge (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ t : ℝ, ‖g t‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g t))

private lemma exampleRealGaussian_deriv1 (r t : ℝ) :
    iteratedDeriv 1 (fun s : ℝ ↦ ((Real.exp (-r / 2 * s ^ 2) : ℝ) : ℂ)) t =
      ((-r * t * Real.exp (-r / 2 * t ^ 2) : ℝ) : ℂ) := by
  rw [iteratedDeriv_one]
  have h1 : HasDerivAt (fun s : ℝ ↦ -r / 2 * s ^ 2) (-r / 2 * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (-r / 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ ((Real.exp (-r / 2 * s ^ 2) : ℝ) : ℂ))
      (((-r * t * Real.exp (-r / 2 * t ^ 2) : ℝ) : ℂ)) t := by
    refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1.exp).congr_deriv ?_
    rw [Complex.ofRealCLM_apply]
    push_cast
    ring
  exact h2.deriv

private lemma tendsto_mul_exp_neg_mul_sq_sub_atTop_atBot {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-c * t ^ 2 - 2 * α * t)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ t * Real.exp (-c * t ^ 2 - 2 * α * t)) atBot (𝓝 0) := by
  have hexp_atTop : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hhalf_atTop : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
  have h0_top : Tendsto (fun y : ℝ ↦ Real.exp (-c * y ^ 2)) atTop (𝓝 0) :=
    (exp_neg_mul_sq_isLittleO_exp_neg hc).tendsto_zero_of_tendsto hexp_atTop
  have h1_top : Tendsto (fun y : ℝ ↦ y * Real.exp (-c * y ^ 2)) atTop (𝓝 0) := by
    have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hc 1).tendsto_zero_of_tendsto hhalf_atTop
    simpa only [Real.rpow_one] using h
  have h0_bot : Tendsto (fun y : ℝ ↦ Real.exp (-c * y ^ 2)) atBot (𝓝 0) := by
    refine (h0_top.comp tendsto_neg_atBot_atTop).congr fun y ↦ ?_
    simp
  have h1_bot : Tendsto (fun y : ℝ ↦ y * Real.exp (-c * y ^ 2)) atBot (𝓝 0) := by
    have h : Tendsto (fun y : ℝ ↦ -((-y) * Real.exp (-c * (-y) ^ 2))) atBot (𝓝 0) := by
      have hneg := ((h1_top.comp tendsto_neg_atBot_atTop).neg).congr fun _ ↦ rfl
      simpa only [neg_zero, Function.comp_apply] using hneg
    exact h.congr fun y ↦ by ring_nf
  have hcomp : ∀ t : ℝ, Real.exp (-c * t ^ 2 - 2 * α * t) =
      Real.exp (α ^ 2 / c) * Real.exp (-c * (t + α / c) ^ 2) := fun t ↦ by
    rw [← Real.exp_add]
    congr 1
    field_simp [hc.ne']
    ring
  have hsplit : (fun t : ℝ ↦ t * Real.exp (-c * t ^ 2 - 2 * α * t)) = fun t : ℝ ↦
      Real.exp (α ^ 2 / c) * ((t + α / c) * Real.exp (-c * (t + α / c) ^ 2) -
        (α / c) * Real.exp (-c * (t + α / c) ^ 2)) := funext fun t ↦ by
    rw [hcomp t]
    ring
  rw [hsplit]
  constructor
  · have hadd : Tendsto (fun t : ℝ ↦ t + α / c) atTop atTop :=
      tendsto_atTop_add_const_right atTop (α / c) tendsto_id
    have h0 := (((h1_top.comp hadd).sub ((h0_top.comp hadd).const_mul (α / c))).const_mul
      (Real.exp (α ^ 2 / c))).congr fun _ ↦ rfl
    simpa only [mul_zero, sub_self, Function.comp_apply] using h0
  · have hadd : Tendsto (fun t : ℝ ↦ t + α / c) atBot atBot :=
      tendsto_atBot_add_const_right atBot (α / c) tendsto_id
    have h0 := (((h1_bot.comp hadd).sub ((h0_bot.comp hadd).const_mul (α / c))).const_mul
      (Real.exp (α ^ 2 / c))).congr fun _ ↦ rfl
    simpa only [mul_zero, sub_self, Function.comp_apply] using h0

private lemma exampleSignal_olctChirp_eq (M : SL(2, ℝ)) {r : ℝ} (hr : 0 < r) :
    olctChirp M (exampleSignal r (M 0 0 / M 0 1) hr) =
      fun t : ℝ ↦ ((Real.exp (-r / 2 * t ^ 2) : ℝ) : ℂ) := by
  ext t
  rw [olctChirp_def, exampleSignal_apply, mul_left_comm, ← Complex.exp_add]
  have h0 :
      ((M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) : ℂ) * Complex.I +
        -((M 0 0 / M 0 1 / 2 * t ^ 2 : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast
    ring
  rw [h0, Complex.exp_zero, mul_one, ← Complex.ofReal_exp]

private lemma exampleSignal_olctModChirp_eq (M : SL(2, ℝ)) {r : ℝ} (hr : 0 < r) :
    olctModChirp M 0 0 (exampleSignal r (M 0 0 / M 0 1) hr) =
      fun t : ℝ ↦ ((Real.exp (-r / 2 * t ^ 2) : ℝ) : ℂ) := by
  ext t
  rw [olctModChirp_def, sub_zero, zero_div, zero_mul, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, one_mul, exampleSignal_olctChirp_eq]

/-- Bridge equating the Section 3 `shwAuxShift` on `exampleSignal` to `exampleShwShift` whenever
`h₀` agrees a.e. with `h : Lp ℂ 2 volume`. -/
theorem exampleSignal_shwAuxShift_eq_of_ae (M : SL(2, ℝ)) {r : ℝ} (hr : 0 < r)
    {h₀ : ℝ → ℂ} {h : Lp ℂ 2 (volume : Measure ℝ)} (hae : (h : ℝ → ℂ) =ᵐ[volume] h₀) :
    shwAuxShift
        (fun t : ℝ ↦ ((exampleWeight r t * (t - 0) ^ 1 : ℝ) : ℂ) *
          olctModChirp M 0 0 (exampleSignal r (M 0 0 / M 0 1) hr) t)
        (fun t : ℝ ↦
          iteratedDeriv 1 (olctModChirp M 0 0 (exampleSignal r (M 0 0 / M 0 1) hr)) t) h₀ =
      exampleShwShift r h := by
  have hmod := exampleSignal_olctModChirp_eq M hr
  have hu_norm : ∀ t : ℝ,
      ‖((exampleWeight r t * (t - 0) ^ 1 : ℝ) : ℂ) *
        olctModChirp M 0 0 (exampleSignal r (M 0 0 / M 0 1) hr) t‖ =
        exampleSpatialMod r t := fun t ↦ by
    rw [hmod, norm_mul]
    dsimp only
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      exampleWeight_apply, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
      sub_zero, pow_one, exampleSpatialMod_apply, mul_comm (Real.exp (-r * t)) |t|, mul_assoc,
      ← Real.exp_add]
    ring_nf
  have hv_norm : ∀ t : ℝ,
      ‖iteratedDeriv 1 (olctModChirp M 0 0 (exampleSignal r (M 0 0 / M 0 1) hr)) t‖ =
        exampleFreqMod r t := fun t ↦ by
    rw [hmod, exampleRealGaussian_deriv1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_neg, abs_of_pos hr, abs_of_pos (Real.exp_pos _), exampleFreqMod_apply]
  have hu_sq : (∫ t : ℝ,
      ‖((exampleWeight r t * (t - 0) ^ 1 : ℝ) : ℂ) *
        olctModChirp M 0 0 (exampleSignal r (M 0 0 / M 0 1) hr) t‖ ^ 2) =
      Real.exp r * Real.sqrt (Real.pi / r) * (1 / (2 * r) + 1) := by
    simp_rw [hu_norm]
    have hpt : (fun t : ℝ ↦ exampleSpatialMod r t ^ 2) =
        fun t : ℝ ↦ t ^ 2 * Real.exp (-r * t ^ 2 - 2 * r * t) := funext fun t ↦ by
      rw [exampleSpatialMod_apply, mul_pow, sq_abs, ← Real.exp_nat_mul]
      ring_nf
    rw [hpt, integral_sq_mul_exp_neg_mul_sq_sub hr r]
    have hr2 : r ^ 2 / r = r := by field_simp
    have hrr : r ^ 2 / r ^ 2 = 1 := by field_simp
    rw [hr2, hrr, mul_comm (Real.sqrt (Real.pi / r)) (Real.exp r)]
  have hv_sq : (∫ t : ℝ,
      ‖iteratedDeriv 1 (olctModChirp M 0 0 (exampleSignal r (M 0 0 / M 0 1) hr)) t‖ ^ 2) =
      1 / 2 * Real.sqrt (Real.pi * r) := by
    simp_rw [hv_norm]
    have hpt : (fun t : ℝ ↦ exampleFreqMod r t ^ 2) =
        fun t : ℝ ↦ r ^ 2 * (t ^ 2 * Real.exp (-r * t ^ 2)) := funext fun t ↦ by
      rw [exampleFreqMod_apply, mul_pow, mul_pow, sq_abs, ← Real.exp_nat_mul]
      ring_nf
    rw [hpt, integral_const_mul, integral_sq_mul_exp_neg_mul_sq hr]
    have hsqrt_r : r * Real.sqrt (Real.pi / r) = Real.sqrt (Real.pi * r) := by
      calc r * Real.sqrt (Real.pi / r)
          = Real.sqrt (r ^ 2) * Real.sqrt (Real.pi / r) := by rw [Real.sqrt_sq hr.le]
        _ = Real.sqrt (r ^ 2 * (Real.pi / r)) := (Real.sqrt_mul (sq_nonneg r) _).symm
        _ = Real.sqrt (Real.pi * r) := by congr 1; field_simp
    have hr_ne : r ≠ 0 := hr.ne'
    calc r ^ 2 * (Real.sqrt (Real.pi / r) / (2 * r))
        = 1 / 2 * (r * Real.sqrt (Real.pi / r)) := by field_simp
      _ = 1 / 2 * Real.sqrt (Real.pi * r) := by rw [hsqrt_r]
  have hint_u : (∫ t : ℝ,
      ‖((exampleWeight r t * (t - 0) ^ 1 : ℝ) : ℂ) *
        olctModChirp M 0 0 (exampleSignal r (M 0 0 / M 0 1) hr) t‖ * ‖h₀ t‖) =
      ∫ t : ℝ, exampleSpatialMod r t * ‖h t‖ := by
    refine integral_congr_ae (hae.mono fun t ht ↦ ?_)
    dsimp only
    rw [hu_norm, ht]
  have hint_v : (∫ t : ℝ,
      ‖iteratedDeriv 1 (olctModChirp M 0 0 (exampleSignal r (M 0 0 / M 0 1) hr)) t‖ * ‖h₀ t‖) =
      ∫ t : ℝ, exampleFreqMod r t * ‖h t‖ := by
    refine integral_congr_ae (hae.mono fun t ht ↦ ?_)
    dsimp only
    rw [hv_norm, ht]
  rw [shwAuxShift_def, exampleShwShift_def, hu_sq, hv_sq, hint_u, hint_v]

/-- Exact evaluation of `lagrangeHpwSeries` on `exampleSignal` at `p = 1`, `ω = exampleWeight r`,
`tₘ = 0`, and `ξₘ = τ = 0`. -/
theorem exampleSignal_lagrangeHpwSeries_eq (M : SL(2, ℝ)) {r : ℝ} (hr : 0 < r) :
    lagrangeHpwSeries (exampleWeight r) 1 0 (olctShiftFreq M 0 0)
        (olctChirp M (exampleSignal r (M 0 0 / M 0 1) hr)) =
      -(Real.sqrt (Real.pi / r) * Real.exp (r / 4) * (1 + r / 2)) := by
  have hr1 : Finset.range (1 / 2 + 1) = {0} := by decide
  have hr0 : Finset.range (0 + 1) = {0} := by decide
  have hIoo : Finset.Ioo 0 (0 + 1) = ∅ := by decide
  have hw0 : PaperLib.Nat.waringCoeff 1 0 = 1 := by decide
  have hshift : olctShiftFreq M 0 0 = 0 := by rw [olctShiftFreq_def, sub_self, zero_div]
  rw [lagrangeHpwSeries_def, hr1, Finset.sum_singleton, hr0]
  simp only [Finset.sum_singleton]
  rw [hIoo, Finset.sum_empty, hw0, hshift]
  simp only [pow_zero, Nat.cast_one, one_pow, one_mul, mul_zero, lagrangeDiagCoeff_def,
    tsub_zero, Nat.choose_self, lagrangeHpwInnerDiag_def, pow_one, mul_one, add_zero,
    iteratedDeriv_zero, neg_one_mul]
  have hwp : weightedPower (exampleWeight r) 1 0 = fun s : ℝ ↦ s * exampleWeight r s :=
    funext fun s ↦ by rw [weightedPower_def, sub_zero, pow_one]
  have hint :
      (∫ t : ℝ, iteratedDeriv 1 (weightedPower (exampleWeight r) 1 0) t *
          ‖olctChirp M (exampleSignal r (M 0 0 / M 0 1) hr) t‖ ^ 2) =
        ∫ t : ℝ, deriv (fun s : ℝ ↦ s * exampleWeight r s) t *
          ‖exampleSignal r (M 0 0 / M 0 1) hr t‖ ^ 2 := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [hwp, iteratedDeriv_one]
    exact congrArg (_ * ·) (norm_sq_olctChirp _ _ t)
  rw [hint, exampleSignal_hpw_integral (M 0 0 / M 0 1) hr]

/-- Exact equality identifying the left-hand side of `olct_shw_2p` on `exampleSignal` with
`exampleShwBound (M 0 1) r h`. -/
theorem exampleSignal_shw_lower_bound_eq (M : SL(2, ℝ)) {r : ℝ} (hr : 0 < r)
    {h₀ : ℝ → ℂ} {h : Lp ℂ 2 (volume : Measure ℝ)} (hae : (h : ℝ → ℂ) =ᵐ[volume] h₀) :
    (|M 0 1| / (2 : ℝ) ^ (1 / (1 : ℝ))) *
        (shwLowerBoundNorm
          (lagrangeHpwSeries (exampleWeight r) 1 0 (olctShiftFreq M 0 0)
            (olctChirp M (exampleSignal r (M 0 0 / M 0 1) hr)))
          (shwAuxShift
            (fun t : ℝ ↦ ((exampleWeight r t * (t - 0) ^ 1 : ℝ) : ℂ) *
              olctModChirp M 0 0 (exampleSignal r (M 0 0 / M 0 1) hr) t)
            (fun t : ℝ ↦
              iteratedDeriv 1 (olctModChirp M 0 0 (exampleSignal r (M 0 0 / M 0 1) hr)) t)
            h₀)) ^ (1 / (1 : ℝ)) =
      exampleShwBound (M 0 1) r h := by
  rw [exampleSignal_shwAuxShift_eq_of_ae M hr hae, exampleSignal_lagrangeHpwSeries_eq M hr,
    shwLowerBoundNorm_def, div_one, Real.rpow_one, Real.rpow_one, exampleShwBound_def,
    exampleShwBoundSq_def, tableBoundHPW_def]
  have h1 : |M 0 1| / 2 = Real.sqrt ((M 0 1) ^ 2 / 4) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.sqrt_div (sq_nonneg _)]
    norm_num
  rw [h1, ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [neg_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  ring_nf

private lemma exampleSignal_hibp_int (M : SL(2, ℝ)) {r : ℝ} (hr : 0 < r) :
    ∀ l ≤ 1 / 2, Integrable (fun t : ℝ ↦
      weightedPower (exampleWeight r) 1 0 t *
        iteratedDeriv (1 - 2 * l) (fun s : ℝ ↦
          ‖iteratedDeriv l (olctModChirp M 0 0 (exampleSignal r (M 0 0 / M 0 1) hr)) s‖ ^ 2) t)
        volume := by
  intro l hl
  obtain rfl : l = 0 := by omega
  have hmod := exampleSignal_olctModChirp_eq M hr
  have hnorm : ∀ s : ℝ,
      ‖((fun t : ℝ ↦ ((Real.exp (-r / 2 * t ^ 2) : ℝ) : ℂ)) s)‖ ^ 2 =
        Real.exp (-r * s ^ 2) := fun s ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    ring_nf
  simp only [Nat.mul_zero, tsub_zero, iteratedDeriv_zero, hmod, hnorm]
  have hpt : (fun t : ℝ ↦
      weightedPower (exampleWeight r) 1 0 t *
        iteratedDeriv 1 (fun s : ℝ ↦ Real.exp (-r * s ^ 2)) t) =
      fun t : ℝ ↦ (-2 * r) * (t ^ 2 * Real.exp (-r * t ^ 2 - 2 * (r / 2) * t)) :=
    funext fun t ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s ^ 2))
          (-2 * r * t * Real.exp (-r * t ^ 2)) t := by
        have hpoly : HasDerivAt (fun s : ℝ ↦ -r * s ^ 2) (-2 * r * t) t :=
          ((hasDerivAt_pow 2 t).const_mul (-r)).congr_deriv (by ring)
        convert hpoly.exp using 1
        ring
      rw [weightedPower_def, sub_zero, pow_one, exampleWeight_apply, iteratedDeriv_one, hd.deriv]
      have hexp : Real.exp (-r * t) * Real.exp (-r * t ^ 2) =
          Real.exp (-r * t ^ 2 - 2 * (r / 2) * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc t * Real.exp (-r * t) * (-2 * r * t * Real.exp (-r * t ^ 2))
          = (-2 * r) * (t ^ 2 * (Real.exp (-r * t) * Real.exp (-r * t ^ 2))) := by ring
        _ = (-2 * r) * (t ^ 2 * Real.exp (-r * t ^ 2 - 2 * (r / 2) * t)) := by rw [hexp]
  rw [hpt]
  exact (integrable_sq_mul_exp_neg_mul_sq_sub hr (r / 2)).const_mul (-2 * r)

private lemma exampleSignal_hbdry (M : SL(2, ℝ)) {r : ℝ} (hr : 0 < r) :
    ∀ l ≤ 1 / 2, ∀ q < 1 - 2 * l,
      Tendsto (fun t : ℝ ↦
        iteratedDeriv q (weightedPower (exampleWeight r) 1 0) t *
          iteratedDeriv (1 - 2 * l - 1 - q) (fun s : ℝ ↦
            ‖iteratedDeriv l (olctModChirp M 0 0 (exampleSignal r (M 0 0 / M 0 1) hr)) s‖ ^ 2) t)
          atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦
        iteratedDeriv q (weightedPower (exampleWeight r) 1 0) t *
          iteratedDeriv (1 - 2 * l - 1 - q) (fun s : ℝ ↦
            ‖iteratedDeriv l (olctModChirp M 0 0 (exampleSignal r (M 0 0 / M 0 1) hr)) s‖ ^ 2) t)
          atBot (𝓝 0) := by
  intro l hl q hq
  obtain rfl : l = 0 := by omega
  obtain rfl : q = 0 := by omega
  have hmod := exampleSignal_olctModChirp_eq M hr
  have hnorm : ∀ s : ℝ,
      ‖((fun t : ℝ ↦ ((Real.exp (-r / 2 * t ^ 2) : ℝ) : ℂ)) s)‖ ^ 2 =
        Real.exp (-r * s ^ 2) := fun s ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    ring_nf
  simp only [Nat.mul_zero, tsub_zero, Nat.sub_self, iteratedDeriv_zero, hmod, hnorm]
  have hpt : (fun t : ℝ ↦ weightedPower (exampleWeight r) 1 0 t * Real.exp (-r * t ^ 2)) =
      fun t : ℝ ↦ t * Real.exp (-r * t ^ 2 - 2 * (r / 2) * t) := funext fun t ↦ by
    rw [weightedPower_def, sub_zero, pow_one, exampleWeight_apply, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hpt]
  exact tendsto_mul_exp_neg_mul_sq_sub_atTop_atBot hr (r / 2)

private lemma exampleSignal_hdiag (M : SL(2, ℝ)) {r : ℝ} (hr : 0 < r) :
    ∀ q ≤ 1 / 2, ∀ n ≤ q, Integrable (fun t : ℝ ↦
      iteratedDeriv (1 - 2 * q) (weightedPower (exampleWeight r) 1 0) t *
        ‖iteratedDeriv n (olctChirp M (exampleSignal r (M 0 0 / M 0 1) hr)) t‖ ^ 2)
        volume := by
  intro q hq n hn
  obtain rfl : q = 0 := by omega
  obtain rfl : n = 0 := by omega
  have hchirp := exampleSignal_olctChirp_eq M hr
  have hnorm : ∀ s : ℝ,
      ‖((fun t : ℝ ↦ ((Real.exp (-r / 2 * t ^ 2) : ℝ) : ℂ)) s)‖ ^ 2 =
        Real.exp (-r * s ^ 2) := fun s ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    ring_nf
  simp only [Nat.mul_zero, tsub_zero, iteratedDeriv_zero, hchirp, hnorm]
  have hpt : (fun t : ℝ ↦
      iteratedDeriv 1 (weightedPower (exampleWeight r) 1 0) t * Real.exp (-r * t ^ 2)) =
      fun t : ℝ ↦ Real.exp (-r * t ^ 2 - 2 * (r / 2) * t) -
        r * (t * Real.exp (-r * t ^ 2 - 2 * (r / 2) * t)) := funext fun t ↦ by
    have hwp : weightedPower (exampleWeight r) 1 0 = fun s : ℝ ↦ s * Real.exp (-r * s) :=
      funext fun s ↦ by rw [weightedPower_def, sub_zero, pow_one, exampleWeight_apply]
    have hd : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-r * s))
        ((1 - r * t) * Real.exp (-r * t)) t := by
      have h1 := (hasDerivAt_id' t).fun_mul (((hasDerivAt_id' t).const_mul (-r)).exp)
      exact h1.congr_deriv (by ring)
    rw [hwp, iteratedDeriv_one, hd.deriv]
    have hexp : Real.exp (-r * t) * Real.exp (-r * t ^ 2) =
        Real.exp (-r * t ^ 2 - 2 * (r / 2) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (1 - r * t) * Real.exp (-r * t) * Real.exp (-r * t ^ 2)
        = (1 - r * t) * (Real.exp (-r * t) * Real.exp (-r * t ^ 2)) := by ring
      _ = Real.exp (-r * t ^ 2 - 2 * (r / 2) * t) -
            r * (t * Real.exp (-r * t ^ 2 - 2 * (r / 2) * t)) := by rw [hexp]; ring
  rw [hpt]
  exact (integrable_exp_neg_mul_sq_sub hr (r / 2)).sub
    ((integrable_mul_exp_neg_mul_sq_sub hr (r / 2)).const_mul r)

private lemma exampleSignal_olct_shw_hyps (M : SL(2, ℝ)) {r : ℝ} (hr : 0 < r) :
    let f := exampleSignal r (M 0 0 / M 0 1) hr
    ContDiff ℝ 1 (exampleWeight r) ∧
      Integrable (fun t : ℝ ↦ (exampleWeight r t) ^ 2 * (t - 0) ^ (2 * 1) * ‖f t‖ ^ 2) volume ∧
      ContDiff ℝ 1 (olctChirp M f) ∧
      (∀ k ≤ 1, MemLp (iteratedDeriv k (olctChirp M f)) 2 volume) ∧
      (∀ l ≤ 1 / 2, Integrable (fun t : ℝ ↦
        weightedPower (exampleWeight r) 1 0 t *
          iteratedDeriv (1 - 2 * l) (fun s : ℝ ↦
            ‖iteratedDeriv l (olctModChirp M 0 0 f) s‖ ^ 2) t) volume) ∧
      (∀ l ≤ 1 / 2, ∀ q < 1 - 2 * l,
        Tendsto (fun t : ℝ ↦
          iteratedDeriv q (weightedPower (exampleWeight r) 1 0) t *
            iteratedDeriv (1 - 2 * l - 1 - q) (fun s : ℝ ↦
              ‖iteratedDeriv l (olctModChirp M 0 0 f) s‖ ^ 2) t) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦
          iteratedDeriv q (weightedPower (exampleWeight r) 1 0) t *
            iteratedDeriv (1 - 2 * l - 1 - q) (fun s : ℝ ↦
              ‖iteratedDeriv l (olctModChirp M 0 0 f) s‖ ^ 2) t) atBot (𝓝 0)) ∧
      (∀ q ≤ 1 / 2, ∀ n ≤ q, Integrable (fun t : ℝ ↦
        iteratedDeriv (1 - 2 * q) (weightedPower (exampleWeight r) 1 0) t *
          ‖iteratedDeriv n (olctChirp M f) t‖ ^ 2) volume) := by
  intro f
  let g₀ : 𝓢(ℝ, ℂ) := exampleSignal r 0 hr
  have hg₀_coe : (g₀ : ℝ → ℂ) = fun t : ℝ ↦ ((Real.exp (-r / 2 * t ^ 2) : ℝ) : ℂ) :=
    funext fun t ↦ by
      dsimp only [g₀]
      rw [exampleSignal_apply]
      have hre : Complex.exp (((-r / 2 * t ^ 2 : ℝ) : ℂ)) =
          ((Real.exp (-r / 2 * t ^ 2) : ℝ) : ℂ) := (Complex.ofReal_exp _).symm
      rw [hre]
      simp
  have hchirp : olctChirp M f = g₀ := by
    rw [hg₀_coe, exampleSignal_olctChirp_eq M hr]
  have hω_cd : ContDiff ℝ 1 (exampleWeight r) := by
    change ContDiff ℝ 1 fun t : ℝ ↦ Real.exp (-r * t)
    fun_prop
  have hwt_int :
      Integrable (fun t : ℝ ↦ (exampleWeight r t) ^ 2 * (t - 0) ^ (2 * 1) * ‖f t‖ ^ 2) volume := by
    refine (integrable_sq_mul_exp_neg_mul_sq_sub hr r).congr (.of_forall fun t ↦ ?_)
    dsimp only [f]
    rw [exampleWeight_apply, norm_sq_exampleSignal, sub_zero, mul_one, ← Real.exp_nat_mul,
      mul_assoc (Real.exp _), mul_left_comm (Real.exp _), ← Real.exp_add]
    congr 2
    ring_nf
  have hg_cd : ContDiff ℝ 1 (olctChirp M f) := by
    rw [hchirp]
    exact (g₀.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)
  have hg_memLp : ∀ k ≤ 1, MemLp (iteratedDeriv k (olctChirp M f)) 2 volume := by
    intro k hk
    rw [hchirp]
    interval_cases k
    · simpa only [iteratedDeriv_zero] using g₀.memLp 2 volume
    · refine ((SchwartzMap.derivCLM ℝ ℂ g₀).memLp 2 volume).ae_eq (.of_forall fun t ↦ ?_)
      rw [iteratedDeriv_one]
      rfl
  exact ⟨hω_cd, hwt_int, hg_cd, hg_memLp,
    exampleSignal_hibp_int M hr, exampleSignal_hbdry M hr, exampleSignal_hdiag M hr⟩

/-- Direct derivation of `exampleShwBound (M 0 1) r h ≤ Real.sqrt (tableBoundSHW (M 0 1) r)` from
the general $C^1$ Theorem 3.4 (`olct_shw_2p`) applied to `exampleSignal` and `exampleWeight`. -/
theorem exampleSignal_shw_bound_from_olct {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (η : ℝ) {r : ℝ}
    (hr : 0 < r) {h : Lp ℂ 2 (volume : Measure ℝ)} (hh : ‖h‖ = 1) :
    exampleShwBound (M 0 1) r h ≤ Real.sqrt (tableBoundSHW (M 0 1) r) := by
  let f := exampleSignal r (M 0 0 / M 0 1) hr
  obtain ⟨hω_cd, hwt_int, hg_cd, hg_memLp, hibp_int, hbdry, hdiag⟩ :=
    exampleSignal_olct_shw_hyps M hr
  have hh_unit : ∫ t : ℝ, ‖(h : ℝ → ℂ) t‖ ^ 2 = 1 := by
    rw [← lp_norm_sq_complex_eq_integral_bridge h, hh, one_pow]
  have hshw := olct_shw_2p hb 0 η (p := 1) le_rfl hω_cd 0 0 f.integrable hwt_int hg_cd hg_memLp
    hibp_int hbdry hdiag
    (fun q hq i _ z hz ↦ by obtain ⟨hiz, hzq⟩ := Finset.mem_Ioo.mp hz; omega)
    (Lp.memLp h) hh_unit
  dsimp only at hshw
  simp only [Nat.cast_one] at hshw
  rw [exampleSignal_shw_lower_bound_eq M hr EventuallyEq.rfl] at hshw
  have hwt : weightedMoment2p (exampleWeight r) 1 0 f =
      ∫ t : ℝ, (exampleWeight r t) ^ 2 * t ^ 2 * ‖f t‖ ^ 2 := by
    rw [weightedMoment2p_def]
    exact integral_congr_ae (.of_forall fun t ↦ by simp)
  have hfr : momentP (2 * 1) 0 (olct M 0 η f) =
      ∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz M 0 η f ξ‖ ^ 2 := by
    rw [momentP_def]
    exact integral_congr_ae (.of_forall fun ξ ↦ by simp [olct_schwartz_eq_olct1DSchwartz])
  have hwt_nn : 0 ≤ weightedMoment2p (exampleWeight r) 1 0 f := by
    rw [hwt]; exact integral_nonneg fun _ ↦ by positivity
  have hrhs_eq :
      (weightedMoment2p (exampleWeight r) 1 0 f) ^ (1 / (2 * (1 : ℝ))) *
          (momentP (2 * 1) 0 (olct M 0 η f)) ^ (1 / (2 * (1 : ℝ))) =
        Real.sqrt (tableBoundSHW (M 0 1) r) := by
    rw [show (1 / (2 * (1 : ℝ))) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hwt_nn, hwt, hfr, exampleSignal_moment_prod hb η hr]
  rwa [hrhs_eq] at hshw

/-- Direct derivation of `Real.sqrt (tableBoundHPW (M 0 1) r) ≤ Real.sqrt (tableBoundSHW (M 0 1)
r)` from Corollary 1 (`olct_hpw_order_one`) applied to `exampleSignal` and `exampleWeight`. -/
theorem exampleSignal_hpw_bound_from_olct {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (η : ℝ) {r : ℝ}
    (hr : 0 < r) :
    Real.sqrt (tableBoundHPW (M 0 1) r) ≤ Real.sqrt (tableBoundSHW (M 0 1) r) := by
  let f := exampleSignal r (M 0 0 / M 0 1) hr
  obtain ⟨hω_cd, hwt_int, hg_cd, hg_memLp, _, _, hdiag⟩ := exampleSignal_olct_shw_hyps M hr
  have hmod_cd : ContDiff ℝ 1 (olctModChirp M 0 0 f) := by
    rw [exampleSignal_olctModChirp_eq M hr, ← exampleSignal_olctChirp_eq M hr]
    exact hg_cd
  have hmod_memLp : MemLp (iteratedDeriv 1 (olctModChirp M 0 0 f)) 2 volume := by
    rw [exampleSignal_olctModChirp_eq M hr, ← exampleSignal_olctChirp_eq M hr]
    exact hg_memLp 1 le_rfl
  have h_deriv_int : Integrable (fun t : ℝ ↦
      deriv (fun s : ℝ ↦ (s - 0) * exampleWeight r s) t * ‖f t‖ ^ 2) volume := by
    refine (hdiag 0 (Nat.zero_le _) 0 le_rfl).congr (.of_forall fun t ↦ ?_)
    have hwp : weightedPower (exampleWeight r) 1 0 = fun s : ℝ ↦ (s - 0) * exampleWeight r s :=
      funext fun s ↦ by rw [weightedPower_def, pow_one, mul_comm]
    dsimp only
    rw [hwp, iteratedDeriv_one, iteratedDeriv_zero]
    exact congrArg (_ * ·) (norm_sq_olctChirp _ _ t)
  have h1 := olct_hpw_order_one hb 0 η hω_cd 0 0 f.integrable (f.memLp 2 volume) hwt_int hmod_cd
    hmod_memLp h_deriv_int
  have hL :
      (|M 0 1| / 2) * |∫ t : ℝ, deriv (fun s : ℝ ↦ (s - 0) * exampleWeight r s) t * ‖f t‖ ^ 2| =
        Real.sqrt (tableBoundHPW (M 0 1) r) := by
    rw [show (fun s : ℝ ↦ (s - 0) * exampleWeight r s) = fun s : ℝ ↦ s * exampleWeight r s from
      funext fun s ↦ by rw [sub_zero], ← exampleSignal_hpw_bound_sq (M 0 1) (M 0 0 / M 0 1) hr]
    have hsq :
        (M 0 1 ^ 2 / 4) *
            (∫ t : ℝ, deriv (fun s : ℝ ↦ s * exampleWeight r s) t * ‖f t‖ ^ 2) ^ 2 =
          ((|M 0 1| / 2) *
            |∫ t : ℝ, deriv (fun s : ℝ ↦ s * exampleWeight r s) t * ‖f t‖ ^ 2|) ^ 2 := by
      rw [mul_pow, div_pow, sq_abs, sq_abs]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hwt : weightedMoment2p (exampleWeight r) 1 0 f =
      ∫ t : ℝ, (exampleWeight r t) ^ 2 * t ^ 2 * ‖f t‖ ^ 2 := by
    rw [weightedMoment2p_def]; exact integral_congr_ae (.of_forall fun t ↦ by simp)
  have hfr : momentP 2 0 (olct M 0 η f) =
      ∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz M 0 η f ξ‖ ^ 2 := by
    rw [momentP_def]
    exact integral_congr_ae (.of_forall fun ξ ↦ by simp [olct_schwartz_eq_olct1DSchwartz])
  have hwt_nn : 0 ≤ weightedMoment2p (exampleWeight r) 1 0 f := by
    rw [hwt]; exact integral_nonneg fun _ ↦ by positivity
  have hR : Real.sqrt (weightedMoment2p (exampleWeight r) 1 0 f) *
      Real.sqrt (momentP 2 0 (olct M 0 η f)) = Real.sqrt (tableBoundSHW (M 0 1) r) := by
    rw [← Real.sqrt_mul hwt_nn, hwt, hfr, exampleSignal_moment_prod hb η hr]
  rwa [hL, hR] at h1

/-- Direct derivation of `exampleShwBound 1 r h ≤ Real.sqrt (tableBoundSHW 1 r)` from the
Fourier-domain $2p$-order SHW inequality (`fourier_shw_2p`) at
`Matrix.SpecialLinearGroup.fourierMatrix` and `κ = 0`. -/
theorem exampleSignal_shw_bound_from_fourier {r : ℝ} (hr : 0 < r)
    {h : Lp ℂ 2 (volume : Measure ℝ)} (hh : ‖h‖ = 1) :
    exampleShwBound 1 r h ≤ Real.sqrt (tableBoundSHW 1 r) := by
  let F : SL(2, ℝ) := Matrix.SpecialLinearGroup.fourierMatrix
  have ha : F 0 0 = 0 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero
  have hb1 : F 0 1 = 1 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one
  have h0_eq : F 0 0 / F 0 1 = 0 := by rw [ha, zero_div]
  let f : 𝓢(ℝ, ℂ) := exampleSignal r 0 hr
  have hchirp : olctChirp F (f : ℝ → ℂ) = f := by
    ext t
    rw [olctChirp_def, ha, zero_div, zero_mul, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul]
  have hmod : olctModChirp F 0 0 (f : ℝ → ℂ) = f := by
    ext t
    rw [olctModChirp_def, hchirp, sub_zero, zero_div, zero_mul, Complex.ofReal_zero,
      neg_zero, zero_mul, Complex.exp_zero, one_mul]
  obtain ⟨hω_cd, hwt_int, hg_cd, hg_memLp, hibp_int, hbdry, hdiag⟩ :=
    exampleSignal_olct_shw_hyps F hr
  change Integrable (fun t : ℝ ↦ (exampleWeight r t) ^ 2 * (t - 0) ^ (2 * 1) *
    ‖exampleSignal r (F 0 0 / F 0 1) hr t‖ ^ 2) volume at hwt_int
  rw [h0_eq] at hwt_int hg_cd hg_memLp hibp_int hbdry hdiag
  change ∀ k ≤ 1, MemLp (iteratedDeriv k (olctChirp F (f : ℝ → ℂ))) 2 volume at hg_memLp
  change ∀ l ≤ 1 / 2, Integrable (fun t : ℝ ↦ weightedPower (exampleWeight r) 1 0 t *
    iteratedDeriv (1 - 2 * l) (fun s : ℝ ↦
      ‖iteratedDeriv l (olctModChirp F 0 0 (f : ℝ → ℂ)) s‖ ^ 2) t) volume at hibp_int
  change ∀ l ≤ 1 / 2, ∀ q < 1 - 2 * l,
    Tendsto (fun t : ℝ ↦ iteratedDeriv q (weightedPower (exampleWeight r) 1 0) t *
      iteratedDeriv (1 - 2 * l - 1 - q) (fun s : ℝ ↦
        ‖iteratedDeriv l (olctModChirp F 0 0 (f : ℝ → ℂ)) s‖ ^ 2) t) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ iteratedDeriv q (weightedPower (exampleWeight r) 1 0) t *
      iteratedDeriv (1 - 2 * l - 1 - q) (fun s : ℝ ↦
        ‖iteratedDeriv l (olctModChirp F 0 0 (f : ℝ → ℂ)) s‖ ^ 2) t) atBot (𝓝 0) at hbdry
  change ∀ q ≤ 1 / 2, ∀ n ≤ q, Integrable (fun t : ℝ ↦
    iteratedDeriv (1 - 2 * q) (weightedPower (exampleWeight r) 1 0) t *
      ‖iteratedDeriv n (olctChirp F (f : ℝ → ℂ)) t‖ ^ 2) volume at hdiag
  rw [hchirp] at hg_memLp hdiag
  rw [hmod] at hibp_int hbdry
  have hh_unit : ∫ t : ℝ, ‖(h : ℝ → ℂ) t‖ ^ 2 = 1 := by
    rw [← lp_norm_sq_complex_eq_integral_bridge h, hh, one_pow]
  have hf_int : ∀ k ≤ 1, Integrable (iteratedDeriv k (f : ℝ → ℂ)) volume := by
    intro k hk
    interval_cases k
    · simpa only [iteratedDeriv_zero] using f.integrable
    · refine (SchwartzMap.derivCLM ℝ ℂ f).integrable.congr (.of_forall fun t ↦ ?_)
      rw [iteratedDeriv_one]; rfl
  have hf_cd : ContDiff ℝ 1 (f : ℝ → ℂ) := (f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)
  have hmod0 : ∀ s : ℝ,
      Complex.exp (-((2 * Real.pi * 0 * s : ℝ) : ℂ) * Complex.I) * (f : ℝ → ℂ) s = f s :=
    fun s ↦ by simp
  have hf_shw := fourier_shw_2p (p := 1) le_rfl hω_cd 0 0 hf_cd hf_int hg_memLp hwt_int
    (fun l hl ↦ by simpa only [hmod0] using hibp_int l hl)
    (fun l hl q hq ↦ by simpa only [hmod0] using hbdry l hl q hq)
    hdiag
    (fun q hq i _ z hz ↦ by obtain ⟨hiz, hzq⟩ := Finset.mem_Ioo.mp hz; omega)
    (Lp.memLp h) hh_unit
  dsimp only at hf_shw
  simp_rw [hmod0] at hf_shw
  have hL : (shwLowerBoundNorm (lagrangeHpwSeries (exampleWeight r) 1 0 0 f)
      (shwAuxShift (fun t : ℝ ↦ ((exampleWeight r t * (t - 0) ^ 1 : ℝ) : ℂ) * f t)
        (fun t : ℝ ↦ iteratedDeriv 1 (f : ℝ → ℂ) t) h) / 2) ^ (1 / (1 : ℕ) : ℝ) =
      exampleShwBound 1 r h := by
    have hlow := exampleSignal_shw_lower_bound_eq F hr (h := h) EventuallyEq.rfl
    have hshift0 : olctShiftFreq F 0 0 = 0 := by rw [olctShiftFreq_def, sub_zero, zero_div]
    change (|F 0 1| / (2 : ℝ) ^ (1 / (1 : ℝ))) *
        (shwLowerBoundNorm
          (lagrangeHpwSeries (exampleWeight r) 1 0 (olctShiftFreq F 0 0)
            (olctChirp F (exampleSignal r (F 0 0 / F 0 1) hr)))
          (shwAuxShift
            (fun t : ℝ ↦ ((exampleWeight r t * (t - 0) ^ 1 : ℝ) : ℂ) *
              olctModChirp F 0 0 (exampleSignal r (F 0 0 / F 0 1) hr) t)
            (fun t : ℝ ↦
              iteratedDeriv 1 (olctModChirp F 0 0 (exampleSignal r (F 0 0 / F 0 1) hr)) t)
            h)) ^ (1 / (1 : ℝ)) = exampleShwBound (F 0 1) r h at hlow
    rw [h0_eq, hb1, abs_one, hshift0] at hlow
    change (1 / (2 : ℝ) ^ (1 / (1 : ℝ))) *
        (shwLowerBoundNorm (lagrangeHpwSeries (exampleWeight r) 1 0 0 (olctChirp F (f : ℝ → ℂ)))
          (shwAuxShift (fun t : ℝ ↦ ((exampleWeight r t * (t - 0) ^ 1 : ℝ) : ℂ) *
            olctModChirp F 0 0 (f : ℝ → ℂ) t)
            (fun t : ℝ ↦ iteratedDeriv 1 (olctModChirp F 0 0 (f : ℝ → ℂ)) t) h)) ^
          (1 / (1 : ℝ)) = exampleShwBound 1 r h at hlow
    rw [hchirp, hmod] at hlow
    simpa only [Nat.cast_one, div_one, Real.rpow_one, one_div, ← div_eq_inv_mul,
      mul_comm (exampleWeight r _)] using hlow
  have hR_red := (olct_hpw_2p_fourier_reduction_eq (p := 1) le_rfl (exampleWeight r) 0 0 f).2
  have hwt : weightedMoment2p (exampleWeight r) 1 0 f =
      ∫ t : ℝ, (exampleWeight r t) ^ 2 * t ^ 2 * ‖f t‖ ^ 2 := by
    rw [weightedMoment2p_def]; exact integral_congr_ae (.of_forall fun t ↦ by simp)
  have hwt_nn : 0 ≤ weightedMoment2p (exampleWeight r) 1 0 f := by
    rw [hwt]; exact integral_nonneg fun _ ↦ by positivity
  have hfr : momentP (2 * 1) 0 (olct F 0 0 f) =
      ∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz F 0 0 f ξ‖ ^ 2 := by
    rw [momentP_def]
    exact integral_congr_ae (.of_forall fun ξ ↦ by simp [olct_schwartz_eq_olct1DSchwartz])
  have hR : 2 * Real.pi *
      (weightedMoment2p (exampleWeight r) 1 0 f) ^ (1 / (2 * ((1 : ℕ) : ℝ))) *
      (momentP (2 * 1) 0 (𝓕 (f : ℝ → ℂ))) ^ (1 / (2 * ((1 : ℕ) : ℝ))) =
      Real.sqrt (tableBoundSHW 1 r) := by
    rw [← hR_red, mul_zero, Nat.cast_one, show (1 / (2 * (1 : ℝ))) = (1 / 2 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hwt_nn, hwt, hfr]
    have hprod := exampleSignal_moment_prod (M := F) (by rw [hb1]; norm_num) 0 hr
    dsimp only at hprod
    rw [h0_eq, hb1] at hprod
    exact congrArg Real.sqrt hprod
  rwa [hL, hR] at hf_shw

end ExampleOneBridges

end Papers.arxiv_2507_00010

end
