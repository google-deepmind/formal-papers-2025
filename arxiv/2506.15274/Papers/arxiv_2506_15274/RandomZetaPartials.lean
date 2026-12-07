module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmoy Bera, E. Malavika, "Metric
   Poissonian pair correlation and additive energy", arXiv:2506.15274 (v2),
   https://arxiv.org/abs/2506.15274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2506_15274.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Exponential-Cosine, Bessel, and Partial Random Zeta Moment Bounds

This module formalizes the elementary analytic bounds and finite partial-product estimates from
Sections 2–3 of Bera–Malavika (*Metric Poissonian pair correlation and additive energy*,
`arXiv:2506.15274v2`) on `ℕ → Circle` with `TauCeti.haarProb (ℕ → Circle)`:

1. **Exponential-cosine and Bessel bounds**: `pointwise_exp_cos_ge_inv`,
   `integral_inv_one_add_sq_sub_two_cos_rpow_le`, `integral_inv_one_add_sq_sub_two_cos_pow_le`,
   `besselI_zero_le_exp`, `log_besselI_zero_le`.
2. **Prime-$2$ and elementary zeta bounds**: `log_inv_one_sub_two_rpow_le`,
   `riemannZeta_two_mul_le`, `tendsto_euler_partial_prod_zeta_re`.
3. **Random Dirichlet polynomials and partial Euler products**: `randomDirichlet`,
   `integral_norm_sq_randomDirichlet`, `integral_norm_sq_randomDirichlet_le`,
   `integral_norm_four_randomDirichlet`, `zetaXPartial`, `integral_norm_zetaXPartial_rpow_le`,
   `log_integral_norm_zetaXPartial_rpow_le`.

## Main declarations

- `Papers.arxiv_2506_15274.pointwise_exp_cos_ge_inv`,
  `Papers.arxiv_2506_15274.integral_inv_one_add_sq_sub_two_cos_rpow_le`,
  `Papers.arxiv_2506_15274.integral_inv_one_add_sq_sub_two_cos_pow_le`.
- `Papers.arxiv_2506_15274.besselI_zero_le_exp`, `Papers.arxiv_2506_15274.log_besselI_zero_le`.
- `Papers.arxiv_2506_15274.log_inv_one_sub_two_rpow_le`,
  `Papers.arxiv_2506_15274.riemannZeta_two_mul_le`.
- `Papers.arxiv_2506_15274.randomDirichlet`, `Papers.arxiv_2506_15274.randomDirichlet_def`,
  `Papers.arxiv_2506_15274.randomDirichlet_eq_sum`,
  `Papers.arxiv_2506_15274.integral_norm_sq_randomDirichlet`,
  `Papers.arxiv_2506_15274.integral_norm_sq_randomDirichlet_le`,
  `Papers.arxiv_2506_15274.integral_norm_four_randomDirichlet`.
- `Papers.arxiv_2506_15274.zetaXPartial`, `Papers.arxiv_2506_15274.zetaXPartial_def`,
  `Papers.arxiv_2506_15274.integral_norm_zetaXPartial_rpow_le`,
  `Papers.arxiv_2506_15274.log_integral_norm_zetaXPartial_rpow_le`.

## Source correspondence

- Section 2 (`MPPC_and_additive_energy.tex`, lines 165–276):
  - Lemma 2.2 (lines 190–195): `pointwise_exp_cos_ge_inv`,
    `integral_inv_one_add_sq_sub_two_cos_rpow_le`, `integral_inv_one_add_sq_sub_two_cos_pow_le`.
  - Lemma 2.3 (lines 224–227): `log_inv_one_sub_two_rpow_le`.
  - Lemma 2.1 (lines 184–187, partial Euler products): `integral_norm_zetaXPartial_rpow_le`,
    `log_integral_norm_zetaXPartial_rpow_le`.
- Section 3 (`MPPC_and_additive_energy.tex`, lines 278–358): `randomDirichlet`,
  `integral_norm_sq_randomDirichlet`, `integral_norm_four_randomDirichlet`.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2506_15274

/-! ### 1. Exponential-Cosine Domination -/

private lemma inv_sqrt_three_lt_one : 1 / Real.sqrt 3 < 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact (div_lt_one (zero_lt_one.trans h1)).mpr h1

private lemma one_add_sq_sub_two_mul_cos_ge_sq {a : ℝ} (ha0 : 0 ≤ a) (x : ℝ) :
    (1 - a) ^ 2 ≤ 1 + a ^ 2 - 2 * a * Real.cos x := by
  have hcos : Real.cos x ≤ 1 := Real.cos_le_one x
  nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hcos)]

private lemma one_add_sq_sub_two_mul_cos_pos {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1 / Real.sqrt 3) (x : ℝ) :
    0 < 1 + a ^ 2 - 2 * a * Real.cos x := by
  have ha_lt : a < 1 := ha1.trans_lt inv_sqrt_three_lt_one
  nlinarith [one_add_sq_sub_two_mul_cos_ge_sq ha0 x, sq_pos_of_pos (sub_pos.mpr ha_lt)]

private lemma log_one_add_ge_sub_sq_div_two {a : ℝ} (ha0 : 0 ≤ a) :
    a - a ^ 2 / 2 ≤ Real.log (1 + a) := by
  let h : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
  have hh_deriv : ∀ t ∈ Ico 0 (a + 1),
      HasDerivAt h (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have hd1 := ((hasDerivAt_id' t).const_add 1).log ht1
    have hd2 := (hasDerivAt_id' t)
    have hd3 := ((hasDerivAt_pow 2 t).div_const 2)
    refine ((hd1.sub hd2).add hd3).congr_deriv ?_
    field_simp
    ring
  have hh_mono : MonotoneOn h (Icc 0 a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a) ?_ ?_ ?_
    · refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.log ?_ ?_) continuousOn_id) ?_
      · exact continuousOn_const.add continuousOn_id
      · intro t ht; linarith [ht.1]
      · exact (continuousOn_id.pow 2).div_const 2
    · refine DifferentiableOn.mono ?_ interior_subset
      intro t ht
      exact (hh_deriv t ⟨ht.1, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      have htIcc : t ∈ Icc 0 a := interior_subset ht
      have hderiv := (hh_deriv t ⟨htIcc.1, by linarith [htIcc.2]⟩).deriv
      rw [hderiv]
      have : 0 ≤ t := htIcc.1
      positivity
  have h0a := hh_mono ⟨le_rfl, ha0⟩ ⟨ha0, le_rfl⟩ ha0
  have h0 : h 0 = 0 := by simp [h]
  rw [h0] at h0a
  dsimp only [h] at h0a
  linarith

private lemma exp_cos_endpoint_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / Real.sqrt 3) :
    0 ≤ Real.exp (betaConst * a ^ 2 + 2 * a) * (1 - a) ^ 2 - 1 := by
  let F : ℝ → ℝ := fun t ↦ 2 * t + betaConst * t ^ 2 + 2 * Real.log (1 - t)
  have h1s3_lt : 1 / Real.sqrt 3 < 1 := inv_sqrt_three_lt_one
  have hsq3_pos' : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hF_deriv : ∀ t ∈ Ico 0 (1 / Real.sqrt 3 + 0.1),
      HasDerivAt F (2 * t * (betaConst - 1 - betaConst * t) / (1 - t)) t := fun t ht ↦ by
    have hsq3_gt : (1.73205 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have ht_lt : t < 1 := by
      have : 1 / Real.sqrt 3 < 0.6 := by rw [div_lt_iff₀ hsq3_pos']; linarith
      linarith [ht.2]
    have h1t : 1 - t ≠ 0 := by linarith
    refine (((hasDerivAt_id' t).const_mul 2 |>.add ((hasDerivAt_pow 2 t).const_mul betaConst)).add
      ((((hasDerivAt_id' t).const_sub 1).log h1t).const_mul 2)).congr_deriv ?_
    field_simp; ring
  have hbeta_lo : 1.703 < betaConst := betaConst_bounds.1
  have hbeta_hi : betaConst < 1.7035 := betaConst_bounds.2
  let t0 : ℝ := (betaConst - 1) / betaConst
  have ht0_pos : 0 < t0 := div_pos (by linarith) (by linarith)
  have ht0_lt : t0 < 1 / Real.sqrt 3 := by
    have hsq3_lt : Real.sqrt 3 < 1.73206 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have ht0_ub : t0 < 0.42 := by dsimp only [t0]; rw [div_lt_iff₀ (by linarith)]; linarith
    have h1s3_lb : 0.57 < 1 / Real.sqrt 3 := by rw [lt_div_iff₀ hsq3_pos']; linarith
    linarith
  have hF_cont : ContinuousOn F (Icc 0 (1 / Real.sqrt 3)) := by
    refine ContinuousOn.add (ContinuousOn.add (continuousOn_const.mul continuousOn_id)
      (continuousOn_const.mul (continuousOn_id.pow 2))) (ContinuousOn.const_mul (ContinuousOn.log
        (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
          simp only [Pi.sub_apply, id_eq]; linarith [ht.2, h1s3_lt]) 2)
  have hF_diff : ∀ t ∈ Ioo 0 (1 / Real.sqrt 3), DifferentiableAt ℝ F t := fun t ht ↦
    (hF_deriv t ⟨ht.1.le, by linarith [ht.2]⟩).differentiableAt
  have hbt0 : betaConst * t0 = betaConst - 1 := mul_div_cancel₀ _ (by linarith)
  have hF_mono : MonotoneOn F (Icc 0 t0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
      (hF_cont.mono (Icc_subset_Icc_right ht0_lt.le))
      (fun t ht ↦ by rw [interior_Icc] at ht; exact (hF_diff t
        ⟨ht.1, ht.2.trans ht0_lt⟩).differentiableWithinAt) fun t ht ↦ ?_
    have htIcc : t ∈ Icc 0 t0 := interior_subset ht
    rw [(hF_deriv t ⟨htIcc.1, by linarith [htIcc.2, ht0_lt]⟩).deriv]
    have hnum : 0 ≤ betaConst - 1 - betaConst * t := by
      have : betaConst * t ≤ betaConst * t0 := mul_le_mul_of_nonneg_left htIcc.2 (by linarith)
      linarith
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two htIcc.1) hnum)
      (by linarith [htIcc.2, ht0_lt, h1s3_lt])
  have hF_anti : AntitoneOn F (Icc t0 (1 / Real.sqrt 3)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t0 (1 / Real.sqrt 3))
      (hF_cont.mono (Icc_subset_Icc_left ht0_pos.le))
      (fun t ht ↦ by rw [interior_Icc] at ht; exact (hF_diff t
        ⟨ht0_pos.trans ht.1, ht.2⟩).differentiableWithinAt) fun t ht ↦ ?_
    have htIcc : t ∈ Icc t0 (1 / Real.sqrt 3) := interior_subset ht
    rw [(hF_deriv t ⟨ht0_pos.le.trans htIcc.1, by linarith [htIcc.2]⟩).deriv]
    have hnum : betaConst - 1 - betaConst * t ≤ 0 := by
      have : betaConst * t0 ≤ betaConst * t := mul_le_mul_of_nonneg_left htIcc.1 (by linarith)
      linarith
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht0_pos, htIcc.1]) hnum)
      (by linarith [htIcc.2, h1s3_lt])
  have hF_a : 0 ≤ F a := by
    by_cases hat : a ≤ t0
    · exact (by simp [F] : F 0 = 0) ▸ hF_mono ⟨le_rfl, ht0_pos.le⟩ ⟨ha0.le, hat⟩ ha0.le
    · have h1 : F (1 / Real.sqrt 3) = 0 := by
        dsimp only [F]
        rw [betaConst_def, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have hsq : 2 * (1 / Real.sqrt 3) = 2 * Real.sqrt 3 / 3 := by
          have : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          field_simp [hsq3_pos'.ne']; nlinarith
        linarith
      exact h1 ▸ hF_anti ⟨le_of_not_ge hat, ha1⟩ ⟨ht0_lt.le, le_rfl⟩ ha1
  have h1a_pos : 0 < 1 - a := sub_pos.mpr (ha1.trans_lt h1s3_lt)
  have hexp : 1 ≤ Real.exp (F a) := Real.one_le_exp hF_a
  have hFa_eq : Real.exp (F a) = Real.exp (betaConst * a ^ 2 + 2 * a) * (1 - a) ^ 2 := by
    dsimp only [F]
    rw [show 2 * a + betaConst * a ^ 2 + 2 * Real.log (1 - a) =
      (betaConst * a ^ 2 + 2 * a) + Real.log ((1 - a) ^ 2) by
        rw [Real.log_pow]; push_cast; ring,
      Real.exp_add, Real.exp_log (sq_pos_of_pos h1a_pos)]
  linarith

private lemma exp_cos_endpoint_pi {a : ℝ} (ha0 : 0 ≤ a) :
    0 ≤ Real.exp (betaConst * a ^ 2 - 2 * a) * (1 + a) ^ 2 - 1 := by
  have hlog : 2 * a - a ^ 2 ≤ 2 * Real.log (1 + a) := by
    linarith [log_one_add_ge_sub_sq_div_two ha0]
  have hbeta : 1 ≤ betaConst := by linarith [betaConst_bounds.1]
  have hexp : 1 ≤ Real.exp (betaConst * a ^ 2 - 2 * a + 2 * Real.log (1 + a)) :=
    Real.one_le_exp (by nlinarith [sq_nonneg a])
  have heq : Real.exp (betaConst * a ^ 2 - 2 * a + 2 * Real.log (1 + a)) =
      Real.exp (betaConst * a ^ 2 - 2 * a) * (1 + a) ^ 2 := by
    rw [show betaConst * a ^ 2 - 2 * a + 2 * Real.log (1 + a) =
      (betaConst * a ^ 2 - 2 * a) + Real.log ((1 + a) ^ 2) by
        rw [Real.log_pow]; push_cast; ring,
      Real.exp_add, Real.exp_log (by positivity)]
  linarith

/-- Pointwise exponential-cosine domination: for `0 < a ≤ 1 / √3`, `betaConst ≤ β`, and every
real `x`, `(1 + a² - 2 a cos x)⁻¹ ≤ exp(β a² + 2 a cos x)`. -/
theorem pointwise_exp_cos_ge_inv {a β : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / Real.sqrt 3)
    (hβ : betaConst ≤ β) (x : ℝ) :
    1 / (1 + a ^ 2 - 2 * a * Real.cos x) ≤ Real.exp (β * a ^ 2 + 2 * a * Real.cos x) := by
  let g : ℝ → ℝ := fun c ↦ Real.exp (betaConst * a ^ 2 + 2 * a * c) * (1 + a ^ 2 - 2 * a * c) - 1
  have hg_deriv : ∀ c : ℝ,
      HasDerivAt g (Real.exp (betaConst * a ^ 2 + 2 * a * c) * (2 * a) * (a ^ 2 - 2 * a * c)) c :=
    fun c ↦ (((((hasDerivAt_id' c).const_mul (2 * a)).const_add (betaConst * a ^ 2)).exp).mul
      (((hasDerivAt_id' c).const_mul (2 * a)).const_sub (1 + a ^ 2)) |>.sub_const 1).congr_deriv
      (by ring)
  have hg_cont : Continuous g := by fun_prop
  have ha_lt : a < 1 := ha1.trans_lt inv_sqrt_three_lt_one
  have hg_mono : MonotoneOn g (Icc (-1) (a / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) (a / 2)) hg_cont.continuousOn
      (fun c _ ↦ (hg_deriv c).differentiableAt.differentiableWithinAt) fun c hc ↦ ?_
    rw [(hg_deriv c).deriv]
    have h2ac : 2 * a * c ≤ 2 * a * (a / 2) :=
      mul_le_mul_of_nonneg_left (interior_subset hc).2 (by linarith)
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (by linarith)
  have hg_anti : AntitoneOn g (Icc (a / 2) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (a / 2) 1) hg_cont.continuousOn
      (fun c _ ↦ (hg_deriv c).differentiableAt.differentiableWithinAt) fun c hc ↦ ?_
    rw [(hg_deriv c).deriv]
    have h2ac : 2 * a * (a / 2) ≤ 2 * a * c :=
      mul_le_mul_of_nonneg_left (interior_subset hc).1 (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le (by linarith))
      (by linarith)
  have hg_neg_one : 0 ≤ g (-1) :=
    (show g (-1) = Real.exp (betaConst * a ^ 2 - 2 * a) * (1 + a) ^ 2 - 1 by
      dsimp only [g]; ring_nf) ▸ exp_cos_endpoint_pi ha0.le
  have hg_one : 0 ≤ g 1 :=
    (show g 1 = Real.exp (betaConst * a ^ 2 + 2 * a) * (1 - a) ^ 2 - 1 by
      dsimp only [g]; ring_nf) ▸ exp_cos_endpoint_zero ha0 ha1
  have hg_cos : 0 ≤ g (Real.cos x) := by
    rcases le_or_gt (Real.cos x) (a / 2) with hca | hca
    · exact hg_neg_one.trans (hg_mono ⟨le_rfl, by linarith⟩
        ⟨Real.neg_one_le_cos x, hca⟩ (Real.neg_one_le_cos x))
    · exact hg_one.trans (hg_anti ⟨hca.le, Real.cos_le_one x⟩ ⟨by linarith, le_rfl⟩
        (Real.cos_le_one x))
  have hden_pos : 0 < 1 + a ^ 2 - 2 * a * Real.cos x :=
    one_add_sq_sub_two_mul_cos_pos ha0.le ha1 x
  dsimp only [g] at hg_cos
  have hbase : 1 / (1 + a ^ 2 - 2 * a * Real.cos x) ≤
      Real.exp (betaConst * a ^ 2 + 2 * a * Real.cos x) := by
    rw [div_le_iff₀ hden_pos]
    linarith
  have hexp_le : betaConst * a ^ 2 + 2 * a * Real.cos x ≤ β * a ^ 2 + 2 * a * Real.cos x :=
    add_le_add (mul_le_mul_of_nonneg_right hβ (sq_nonneg a)) le_rfl
  exact hbase.trans (Real.exp_le_exp.mpr hexp_le)

/-- Integral exponential-cosine domination for real exponents `l ≥ 0`: for `0 < a ≤ 1 / √3` and
`betaConst ≤ β`,
`∫ x in 0..2π, (1 + a² - 2 a cos x)^(-l) ≤ ∫ x in 0..2π, exp(β l a² + 2 l a cos x)`. -/
theorem integral_inv_one_add_sq_sub_two_cos_rpow_le {a l β : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1 / Real.sqrt 3) (hl : 0 ≤ l) (hβ : betaConst ≤ β) :
    ∫ x in (0 : ℝ)..2 * Real.pi, (1 + a ^ 2 - 2 * a * Real.cos x) ^ (-l) ≤
      ∫ x in (0 : ℝ)..2 * Real.pi, Real.exp (β * l * a ^ 2 + 2 * l * a * Real.cos x) := by
  have hint1 : IntervalIntegrable (fun x ↦ (1 + a ^ 2 - 2 * a * Real.cos x) ^ (-l))
      volume 0 (2 * Real.pi) :=
    (Continuous.rpow_const (by fun_prop) fun x ↦
      Or.inl (one_add_sq_sub_two_mul_cos_pos ha0.le ha1 x).ne').continuousOn.intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun x ↦ Real.exp (β * l * a ^ 2 + 2 * l * a * Real.cos x))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (β * l * a ^ 2 + 2 * l * a * Real.cos x)).intervalIntegrable
        0 (2 * Real.pi)
  refine intervalIntegral.integral_mono_on (by positivity) hint1 hint2 fun x _ ↦ ?_
  have hden_pos : 0 < 1 + a ^ 2 - 2 * a * Real.cos x :=
    one_add_sq_sub_two_mul_cos_pos ha0.le ha1 x
  have hrpow := Real.rpow_le_rpow (by positivity) (pointwise_exp_cos_ge_inv ha0 ha1 hβ x) hl
  rw [← Real.exp_mul, show (β * a ^ 2 + 2 * a * Real.cos x) * l =
    β * l * a ^ 2 + 2 * l * a * Real.cos x by ring] at hrpow
  rwa [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul hden_pos.le, neg_one_mul] at hrpow

/-- Natural-exponent integral exponential-cosine domination: for `0 < a ≤ 1 / √3`, `betaConst ≤ β`,
and `l : ℕ`,
`∫ x in 0..2π, (1 + a² - 2 a cos x)⁻¹ ^ l ≤ ∫ x in 0..2π, exp(β l a² + 2 l a cos x)`. -/
theorem integral_inv_one_add_sq_sub_two_cos_pow_le {a β : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1 / Real.sqrt 3) (hβ : betaConst ≤ β) (l : ℕ) :
    ∫ x in (0 : ℝ)..2 * Real.pi, 1 / (1 + a ^ 2 - 2 * a * Real.cos x) ^ l ≤
      ∫ x in (0 : ℝ)..2 * Real.pi,
        Real.exp (β * (l : ℝ) * a ^ 2 + 2 * (l : ℝ) * a * Real.cos x) := by
  have hcongr : ∫ x in (0 : ℝ)..2 * Real.pi, 1 / (1 + a ^ 2 - 2 * a * Real.cos x) ^ l =
      ∫ x in (0 : ℝ)..2 * Real.pi, (1 + a ^ 2 - 2 * a * Real.cos x) ^ (-(l : ℝ)) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [Real.rpow_neg (one_add_sq_sub_two_mul_cos_pos ha0.le ha1 x).le,
        Real.rpow_natCast, one_div]
  exact hcongr ▸ integral_inv_one_add_sq_sub_two_cos_rpow_le ha0 ha1 (Nat.cast_nonneg l) hβ

/-! ### 2. Modified Bessel Function Bound -/

/-- Upper bound `I₀(t) ≤ exp(t² / 4)` for all `t : ℝ`. -/
theorem besselI_zero_le_exp (t : ℝ) :
    Real.besselI 0 t ≤ Real.exp (t ^ 2 / 4) := by
  have hb : HasSum (fun j : ℕ ↦
      (t / 2) ^ (2 * j + 0) / ((j.factorial : ℝ) * ((j + 0).factorial : ℝ)))
      (Real.besselI 0 t) := by simpa using Real.hasSum_besselI_natCast 0 t
  have he := Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (t ^ 2 / 4)
  refine hasSum_le (fun j ↦ ?_) hb he
  have hj_pos : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr j.factorial_pos
  have hj_sq : (j.factorial : ℝ) ≤ (j.factorial : ℝ) * (j.factorial : ℝ) :=
    le_mul_of_one_le_right hj_pos.le (Nat.one_le_cast.mpr j.factorial_pos)
  rw [show (t / 2) ^ (2 * j + 0) = (t ^ 2 / 4) ^ j by rw [add_zero, pow_mul]; ring, add_zero]
  exact div_le_div_of_nonneg_left (pow_nonneg (by positivity) j) hj_pos hj_sq

/-- Logarithmic Bessel bound `log(I₀(t)) ≤ t² / 4` for all `t : ℝ`. -/
theorem log_besselI_zero_le (t : ℝ) :
    Real.log (Real.besselI 0 t) ≤ t ^ 2 / 4 :=
  (Real.log_le_iff_le_exp (Real.besselI_zero_left_pos t)).mpr (besselI_zero_le_exp t)

/-! ### 3. Prime-Two Log Bound -/

/-- Elementary prime-`2` bound: for `1/2 < α < 3/4`,
`log((1 - 2^(-α))⁻¹) ≤ 2.56 / 2^(2α)`. -/
theorem log_inv_one_sub_two_rpow_le {α : ℝ} (hα0 : 1 / 2 < α) (hα1 : α < 3 / 4) :
    Real.log (1 - 1 / (2 : ℝ) ^ α)⁻¹ ≤ 2.56 / (2 : ℝ) ^ (2 * α) := by
  let f : ℝ → ℝ := fun t ↦ 2.56 / (2 : ℝ) ^ (2 * t) + Real.log (1 - 1 / (2 : ℝ) ^ t)
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have h2t_gt1 : ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 4), 1 < (2 : ℝ) ^ t := fun t ht ↦
    Real.one_lt_rpow (by norm_num) (by linarith [ht.1])
  have hsub_pos : ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 4), 0 < 1 - 1 / (2 : ℝ) ^ t := fun t ht ↦
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans (h2t_gt1 t ht))).mpr (h2t_gt1 t ht))
  have hf_deriv : ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 4),
      HasDerivAt f (Real.log 2 * ((2 : ℝ) ^ (2 * t) - 5.12 * ((2 : ℝ) ^ t - 1)) /
        ((2 : ℝ) ^ (2 * t) * ((2 : ℝ) ^ t - 1))) t := fun t ht ↦ by
    have h2t_pos : 0 < (2 : ℝ) ^ t := by positivity
    have h2t1_ne : (2 : ℝ) ^ t - 1 ≠ 0 := sub_ne_zero.mpr (h2t_gt1 t ht).ne'
    have h2_2t_ne : (2 : ℝ) ^ (2 * t) ≠ 0 := by positivity
    have hd_two : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ x) (Real.log 2 * 1 * (2 : ℝ) ^ t) t :=
      (hasDerivAt_id' t).const_rpow h2_pos
    have hd_two2 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (2 * x))
        (Real.log 2 * 2 * (2 : ℝ) ^ (2 * t)) t := by
      have h := ((hasDerivAt_id' t).const_mul 2).const_rpow h2_pos
      convert h using 1; ring
    have hd_term1 : HasDerivAt (fun x : ℝ ↦ 2.56 / (2 : ℝ) ^ (2 * x))
        (-(2.56 * (Real.log 2 * 2 * (2 : ℝ) ^ (2 * t))) / ((2 : ℝ) ^ (2 * t)) ^ 2) t :=
      (hasDerivAt_const t (2.56 : ℝ)).div hd_two2 h2_2t_ne |>.congr_deriv (by ring)
    have hd_inv : HasDerivAt (fun x : ℝ ↦ 1 - 1 / (2 : ℝ) ^ x)
        ((Real.log 2 * 1 * (2 : ℝ) ^ t) / ((2 : ℝ) ^ t) ^ 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_const t (1 : ℝ)).div hd_two h2t_pos.ne')).congr_deriv (by ring)
    have hd_term2 := hd_inv.log (hsub_pos t ht).ne'
    have hsq : ((2 : ℝ) ^ t) ^ 2 = (2 : ℝ) ^ (2 * t) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ t) 2, ← Real.rpow_mul h2_pos.le, mul_comm t]; simp
    refine (hd_term1.add hd_term2).congr_deriv ?_
    rw [show 1 - 1 / (2 : ℝ) ^ t = ((2 : ℝ) ^ t - 1) / (2 : ℝ) ^ t by field_simp [h2t_pos.ne'], hsq]
    field_simp [h2_2t_ne, h2t1_ne, h2t_pos.ne']; rw [← hsq]; ring
  have hf_cont : ContinuousOn f (Icc (1 / 2) (3 / 4)) :=
    (ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop))
      fun _ _ ↦ by positivity).add (ContinuousOn.log (continuousOn_const.sub (ContinuousOn.div
      continuousOn_const (Continuous.continuousOn (by fun_prop)) fun _ _ ↦ by positivity))
      fun t ht ↦ (hsub_pos t ht).ne')
  have hpow8_4 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = 8 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul h2_pos.le]; norm_num
  have hf_anti : AntitoneOn f (Icc (1 / 2) (3 / 4)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) (3 / 4)) hf_cont
      (fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have htIcc : t ∈ Icc (1 / 2 : ℝ) (3 / 4) := interior_subset ht
    rw [(hf_deriv t htIcc).deriv]
    have hu_lo : 1.4 ≤ (2 : ℝ) ^ t :=
      (Real.le_sqrt_of_sq_le (by norm_num) |>.trans_eq (Real.sqrt_eq_rpow 2)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) htIcc.1)
    have hpow4 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) ≤ (1.7 : ℝ) ^ (4 : ℕ) := by
      rw [hpow8_4]; norm_num
    have hu_hi : (2 : ℝ) ^ t ≤ 1.7 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) htIcc.2).trans
        (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4)
    have hsq : (2 : ℝ) ^ (2 * t) = ((2 : ℝ) ^ t) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ t) 2, ← Real.rpow_mul h2_pos.le, mul_comm t]; simp
    have hquad : (2 : ℝ) ^ (2 * t) - 5.12 * ((2 : ℝ) ^ t - 1) ≤ 0 := by rw [hsq]; nlinarith
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (Real.log_nonneg (by norm_num)) hquad)
      (mul_pos (by positivity) (sub_pos.mpr (h2t_gt1 t htIcc))).le
  have hf_34 : 0 < f (3 / 4) := by
    have h2_34_lo : (1.6817 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 4 (by positivity) (by rw [hpow8_4]; norm_num)
    have hpow8_2 : ((2 : ℝ) ^ (2 * (3 / 4 : ℝ))) ^ (2 : ℕ) = 8 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 * (3 / 4 : ℝ))) 2, ← Real.rpow_mul h2_pos.le]; norm_num
    have h2_32_hi : (2 : ℝ) ^ (2 * (3 / 4 : ℝ)) < 2.8286 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [hpow8_2]; norm_num)
    have hterm1 : (0.90504 : ℝ) < 2.56 / (2 : ℝ) ^ (2 * (3 / 4 : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hsub_gt : (0.40536 : ℝ) < 1 - 1 / (2 : ℝ) ^ (3 / 4 : ℝ) := by
      have := one_div_lt_one_div_of_lt (by norm_num) h2_34_lo; linarith
    have hexp_lt : Real.exp (-0.905 : ℝ) < 0.40536 := by
      have h1 := (abs_le.mp (Real.exp_bound (x := (-0.905 : ℝ)) (by norm_num) (n := 10)
        (by decide))).2
      have hsum : (∑ m ∈ Finset.range 10, (-0.905 : ℝ) ^ m / m.factorial) +
          |(-0.905 : ℝ)| ^ 10 * (11 / ((10 : ℕ).factorial * 10)) < 0.40536 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have hterm2 := (Real.lt_log_iff_exp_lt (hsub_pos (3 / 4) ⟨by norm_num, le_rfl⟩)).mpr
      (hexp_lt.trans hsub_gt)
    dsimp only [f]; linarith
  have hf_α := hf_34.le.trans (hf_anti ⟨hα0.le, hα1.le⟩ ⟨by norm_num, le_rfl⟩ hα1.le)
  have hsubα := hsub_pos α ⟨hα0.le, hα1.le⟩
  rw [Real.log_inv]; dsimp only [f] at hf_α; linarith

/-! ### 4. Elementary Riemann Zeta Bound -/

/-- Elementary upper bound and positivity for $\zeta(2\sigma)$ on $(1/2, 3/4)$:
`0 < (riemannZeta (2 * σ)).re`, `(riemannZeta (2 * σ)).re ≤ 1 + 1 / (2 * σ - 1)`, and
`Real.log (riemannZeta (2 * σ)).re ≤ Real.log (σ - 1 / 2)⁻¹`. -/
theorem riemannZeta_two_mul_le {σ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 3 / 4) :
    0 < (riemannZeta (2 * σ)).re ∧
      (riemannZeta (2 * σ)).re ≤ 1 + 1 / (2 * σ - 1) ∧
      Real.log (riemannZeta (2 * σ)).re ≤ Real.log (σ - 1 / 2)⁻¹ := by
  have h2σ_gt1 : 1 < 2 * σ := by linarith
  have hs_eq : (2 : ℂ) * (σ : ℂ) = ((2 * σ : ℝ) : ℂ) := by push_cast; rfl
  have hzeta_eq := zeta_eq_tsum_one_div_nat_add_one_cpow
    (by simpa using h2σ_gt1 : 1 < ((2 * σ : ℝ) : ℂ).re)
  have hterm_eq : ∀ n : ℕ,
      (1 : ℂ) / ((n : ℂ) + 1) ^ ((2 * σ : ℝ) : ℂ) = (((n + 1 : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) :=
    fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [show ((n : ℂ) + 1) = (((n + 1 : ℝ) : ℂ)) by push_cast; rfl,
        ← Complex.ofReal_cpow hn.le, ← Complex.ofReal_one, ← Complex.ofReal_div,
        one_div, ← Real.rpow_neg hn.le]
  have hsum_real : Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ (-(2 * σ)) :=
    ((Real.summable_nat_rpow_inv.mpr h2σ_gt1).comp_injective Nat.succ_injective).congr fun n ↦ by
      simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have hzeta_re : (riemannZeta (2 * σ)).re = ∑' n : ℕ, (n + 1 : ℝ) ^ (-(2 * σ)) := by
    rw [hs_eq, hzeta_eq]
    simp_rw [hterm_eq]
    simpa using Complex.reCLM.map_tsum (Complex.summable_ofReal.mpr hsum_real)
  have hpos : 0 < (riemannZeta (2 * σ)).re := by
    rw [hzeta_re]
    exact (by simp : (0 : ℝ) < ((0 : ℕ) + 1 : ℝ) ^ (-(2 * σ))).trans_le
      (Summable.le_tsum hsum_real 0 fun _ _ ↦ by positivity)
  have hsplit : ∑' n : ℕ, (n + 1 : ℝ) ^ (-(2 * σ)) =
      1 + ∑' n : ℕ, (n + 2 : ℝ) ^ (-(2 * σ)) := by
    rw [hsum_real.tsum_eq_zero_add]
    congr 1
    · simp
    · exact tsum_congr fun n ↦ by simp only [Nat.cast_add, Nat.cast_one]; ring_nf
  have hsum_tail : Summable fun n : ℕ ↦ (n + 2 : ℝ) ^ (-(2 * σ)) :=
    (hsum_real.comp_injective Nat.succ_injective).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_succ]; ring_nf
  have hpart_le : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (k + 2 : ℝ) ^ (-(2 * σ)) ≤ 1 / (2 * σ - 1) := fun N ↦ by
    have hint_k : ∀ k : ℕ, IntervalIntegrable (fun x : ℝ ↦ x ^ (-(2 * σ))) volume
        (k + 1 : ℝ) (k + 2 : ℝ) := fun k ↦
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl <| by
        rw [uIcc_of_le (by linarith)] at hx
        change x ≠ 0
        linarith [hx.1, (by positivity : (0 : ℝ) < k + 1)]).intervalIntegrable
    have hstep : ∀ k : ℕ,
        (k + 2 : ℝ) ^ (-(2 * σ)) ≤ ∫ x in (k + 1 : ℝ)..(k + 2 : ℝ), x ^ (-(2 * σ)) := fun k ↦ by
      rw [show (k + 2 : ℝ) ^ (-(2 * σ)) =
          ∫ _ in (k + 1 : ℝ)..(k + 2 : ℝ), (k + 2 : ℝ) ^ (-(2 * σ)) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hint_k k)
        fun x hx ↦ Real.rpow_le_rpow_of_nonpos
          (by linarith [hx.1, (by positivity : (0 : ℝ) < k + 1)]) hx.2 (by linarith)
    let a_seq : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    have hcon := intervalIntegral.sum_integral_adjacent_intervals (a := a_seq)
      (f := fun x : ℝ ↦ x ^ (-(2 * σ))) (n := N) fun k _ ↦ by
      dsimp only [a_seq]
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hint_k k
    have hsum_int : ∑ k ∈ Finset.range N, (k + 2 : ℝ) ^ (-(2 * σ)) ≤
        ∫ x in (1 : ℝ)..(N + 1 : ℝ), x ^ (-(2 * σ)) := by
      calc ∑ k ∈ Finset.range N, (k + 2 : ℝ) ^ (-(2 * σ))
          ≤ ∑ k ∈ Finset.range N, ∫ x in (k + 1 : ℝ)..(k + 2 : ℝ), x ^ (-(2 * σ)) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
        _ = ∑ k ∈ Finset.range N, ∫ x in a_seq k..a_seq (k + 1), x ^ (-(2 * σ)) :=
            Finset.sum_congr rfl fun k _ ↦ by dsimp only [a_seq]; norm_num [add_assoc]
        _ = ∫ x in a_seq 0..a_seq N, x ^ (-(2 * σ)) := hcon
        _ = ∫ x in (1 : ℝ)..(N + 1 : ℝ), x ^ (-(2 * σ)) := by dsimp only [a_seq]; simp
    have hnot0 : (0 : ℝ) ∉ uIcc (1 : ℝ) (N + 1 : ℝ) := by
      rw [uIcc_of_le (by linarith)]; intro h; linarith [h.1]
    have heval := integral_rpow (Or.inr ⟨show -(2 * σ) ≠ -1 by linarith, hnot0⟩)
    have hpow_nonneg : 0 ≤ (N + 1 : ℝ) ^ (-(2 * σ - 1)) := by positivity
    refine hsum_int.trans (heval ▸ ?_)
    rw [Real.one_rpow, show -(2 * σ) + 1 = -(2 * σ - 1) by ring, div_neg, ← neg_div, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [hpow_nonneg]) (by linarith)
  have hle : (riemannZeta (2 * σ)).re ≤ 1 + 1 / (2 * σ - 1) := by
    rw [hzeta_re, hsplit]
    linarith [le_of_tendsto hsum_tail.hasSum.tendsto_sum_nat (Eventually.of_forall hpart_le)]
  have hlog : Real.log (riemannZeta (2 * σ)).re ≤ Real.log (σ - 1 / 2)⁻¹ := by
    refine Real.log_le_log hpos ?_
    have h1_lt : 1 < 1 / (2 * σ - 1) := (one_lt_div (by linarith)).mpr (by linarith)
    have hinv_eq : (σ - 1 / 2)⁻¹ = 1 / (2 * σ - 1) + 1 / (2 * σ - 1) := by
      field_simp [show σ - 1 / 2 ≠ 0 by linarith, show 2 * σ - 1 ≠ 0 by linarith]; ring
    linarith
  exact ⟨hpos, hle, hlog⟩

/-! ### 5. Random Dirichlet Polynomials and Partial Random Zeta Moments -/

/-- Random Steinhaus Dirichlet polynomial $D_f(X) = \sum_{n \ge 1} f(n) X(n)$ on
`ℕ → Circle`. -/
@[expose] noncomputable def randomDirichlet (f : ℕ → ℂ) (z : ℕ → Circle) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else f n * (SteinhausMultiplicative.steinhausChar n z : ℂ)

/-- Definitional expansion of `randomDirichlet`. -/
theorem randomDirichlet_def (f : ℕ → ℂ) (z : ℕ → Circle) :
    randomDirichlet f z =
      ∑' n : ℕ, if n = 0 then 0 else f n * (SteinhausMultiplicative.steinhausChar n z : ℂ) :=
  rfl

/-- Finite-sum formula for `randomDirichlet` when `Function.support f ⊆ S`. -/
theorem randomDirichlet_eq_sum (f : ℕ → ℂ) {S : Finset ℕ}
    (hS : Function.support f ⊆ (S : Set ℕ)) (z : ℕ → Circle) :
    randomDirichlet f z =
      ∑ n ∈ S.erase 0, f n * (SteinhausMultiplicative.steinhausChar n z : ℂ) := by
  rw [randomDirichlet_def, tsum_eq_sum (s := S.erase 0)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp [(Finset.mem_erase.mp hn).1]
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hfn : f n = 0 := by_contra fun hne ↦ hn (Finset.mem_erase.mpr ⟨hn0, hS hne⟩)
      simp [hfn]

/-- Continuity of `randomDirichlet f` when `f` has finite support. -/
theorem continuous_randomDirichlet {f : ℕ → ℂ} (hf : (Function.support f).Finite) :
    Continuous (randomDirichlet f) := by
  obtain ⟨S, hS⟩ := hf.exists_finset_coe
  have hsub : Function.support f ⊆ (S : Set ℕ) := fun n hn ↦ (Set.ext_iff.mp hS n).mpr hn
  rw [show randomDirichlet f = fun z ↦
      ∑ n ∈ S.erase 0, f n * (SteinhausMultiplicative.steinhausChar n z : ℂ) from
    funext (randomDirichlet_eq_sum f hsub)]
  refine continuous_finsetSum _ fun n _ ↦ continuous_const.mul ?_
  exact continuous_subtype_val.comp (map_continuous (SteinhausMultiplicative.steinhausChar n))

/-- Pointwise sup-norm bound `‖D_f(z)‖ ≤ ∑ |f(n)|` for `Function.support f ⊆ S`. -/
theorem norm_randomDirichlet_le {f : ℕ → ℝ} {S : Finset ℕ}
    (hS : Function.support f ⊆ (S : Set ℕ)) (z : ℕ → Circle) :
    ‖randomDirichlet (fun n ↦ (f n : ℂ)) z‖ ≤ ∑ n ∈ S.erase 0, |f n| := by
  have hsub : Function.support (fun n ↦ (f n : ℂ)) ⊆ (S : Set ℕ) := fun n hn ↦
    hS (by simpa using hn)
  rw [randomDirichlet_eq_sum (fun n ↦ (f n : ℂ)) hsub z]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]

private lemma integral_conj_steinhausChar_mul (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∫ z : ℕ → Circle,
      star (SteinhausMultiplicative.steinhausChar b z : ℂ) *
        (SteinhausMultiplicative.steinhausChar a z : ℂ) ∂TauCeti.haarProb (ℕ → Circle)) =
      if a = b then 1 else 0 := by
  classical
  rw [PontryaginDual.integral_conj_mul_eq_ite]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : SteinhausMultiplicative.steinhausChar b ≠ SteinhausMultiplicative.steinhausChar a :=
      fun heq ↦ hab ((SteinhausMultiplicative.steinhausChar_eq_iff ha hb).mp heq.symm)
    simp [hab, hne]

private lemma integrable_steinhaus_conj_mul (a b : ℕ) (c : ℂ) :
    Integrable (fun z : ℕ → Circle ↦ c *
      (star (SteinhausMultiplicative.steinhausChar b z : ℂ) *
        (SteinhausMultiplicative.steinhausChar a z : ℂ))) (TauCeti.haarProb (ℕ → Circle)) :=
  (continuous_const.mul ((continuous_star.comp (continuous_subtype_val.comp
    (map_continuous (SteinhausMultiplicative.steinhausChar b)))).mul
    (continuous_subtype_val.comp
      (map_continuous (SteinhausMultiplicative.steinhausChar a))))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Orthogonality formula for the $L^2$ norm squared of a finite Steinhaus sum. -/
theorem integral_norm_sq_finset_sum_steinhaus {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (idx : ι → ℕ) (hidx : ∀ i ∈ s, 1 ≤ idx i) :
    (∫ z : ℕ → Circle,
        ‖∑ i ∈ s, c i * (SteinhausMultiplicative.steinhausChar (idx i) z : ℂ)‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle)) =
      (∑ i ∈ s, ∑ j ∈ s, if idx i = idx j then c i * star (c j) else 0).re := by
  let F : (ℕ → Circle) → ℂ := fun z ↦
    ∑ i ∈ s, c i * (SteinhausMultiplicative.steinhausChar (idx i) z : ℂ)
  have hF_cont : Continuous F := continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    (continuous_subtype_val.comp (map_continuous (SteinhausMultiplicative.steinhausChar (idx i))))
  have hint_prod : Integrable (fun z ↦ F z * star (F z)) (TauCeti.haarProb (ℕ → Circle)) :=
    (hF_cont.mul (continuous_star.comp hF_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnorm_re : ∀ z : ℕ → Circle, ‖F z‖ ^ 2 = Complex.reCLM (F z * star (F z)) := fun z ↦ by
    rw [Complex.reCLM_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [show (∫ z : ℕ → Circle, ‖F z‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle)) =
      ∫ z : ℕ → Circle, Complex.reCLM (F z * star (F z)) ∂TauCeti.haarProb (ℕ → Circle) from
    integral_congr_ae (Eventually.of_forall hnorm_re), Complex.reCLM.integral_comp_comm hint_prod]
  have hexpand : ∀ z : ℕ → Circle, F z * star (F z) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * star (c j)) *
        (star (SteinhausMultiplicative.steinhausChar (idx j) z : ℂ) *
          (SteinhausMultiplicative.steinhausChar (idx i) z : ℂ)) := fun z ↦ by
    dsimp only [F]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul]; ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_steinhaus_conj_mul (idx i) (idx j) _]
  rw [Complex.reCLM_apply]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ integrable_steinhaus_conj_mul (idx i) (idx j) _]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, integral_conj_steinhausChar_mul (idx i) (idx j) (hidx i hi) (hidx j hj)]
  split_ifs <;> simp

/-- Second moment $\mathbb{E}[|D_f(X)|^2] = \sum_{n \ge 1} f(n)^2$ for finitely supported real
weights `f`. -/
theorem integral_norm_sq_randomDirichlet_eq_sum {f : ℕ → ℝ} {S : Finset ℕ}
    (hS : Function.support f ⊆ (S : Set ℕ)) :
    (∫ z : ℕ → Circle, ‖randomDirichlet (fun n ↦ (f n : ℂ)) z‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle)) =
      ∑ n ∈ S.erase 0, f n ^ 2 := by
  let fc : ℕ → ℂ := fun n ↦ (f n : ℂ)
  have hsub : Function.support fc ⊆ (S : Set ℕ) := fun n hn ↦ hS (by simpa [fc] using hn)
  have hL : (∫ z : ℕ → Circle, ‖randomDirichlet (fun n ↦ (f n : ℂ)) z‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle)) =
      ∫ z : ℕ → Circle, ‖∑ n ∈ S.erase 0, fc n *
        (SteinhausMultiplicative.steinhausChar n z : ℂ)‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle) :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by
      change ‖randomDirichlet fc z‖ ^ 2 = _
      rw [randomDirichlet_eq_sum fc hsub z])
  rw [hL, integral_norm_sq_finset_sum_steinhaus (S.erase 0) fc (fun n ↦ n) fun n hn ↦
    Nat.pos_of_ne_zero (Finset.mem_erase.mp hn).1]
  have hsum : (∑ i ∈ S.erase 0, ∑ j ∈ S.erase 0,
        if i = j then fc i * star (fc j) else 0) =
      ((∑ i ∈ S.erase 0, f i ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h1 : ∀ j ∈ S.erase 0,
        (if i = j then fc i * star (fc j) else 0) =
          if j = i then ((f i ^ 2 : ℝ) : ℂ) else 0 := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simp [fc, sq]
      · have hij : i ≠ j := Ne.symm hji; simp [hij, hji]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    simp [hi]
  rw [hsum, Complex.ofReal_re]

/-- Second-moment upper bound $\mathbb{E}[|D_f(X)|^2] \le \|f\|_2^2$ for any finitely supported
real sequence `f`. -/
theorem integral_norm_sq_randomDirichlet_le {f : ℕ → ℝ} (hf : (Function.support f).Finite) :
    (∫ z : ℕ → Circle, ‖randomDirichlet (fun n ↦ (f n : ℂ)) z‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle)) ≤
      l2NormSq f := by
  obtain ⟨S, hS⟩ := hf.exists_finset_coe
  have hsub : Function.support f ⊆ (S : Set ℕ) := fun n hn ↦ (Set.ext_iff.mp hS n).mpr hn
  rw [integral_norm_sq_randomDirichlet_eq_sum hsub, l2NormSq_eq_sum fun n hn ↦ hsub hn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 S) fun _ _ _ ↦ sq_nonneg _

/-- Exact second-moment identity $\mathbb{E}[|D_f(X)|^2] = \|f\|_2^2$ for finitely supported
`f : ℕ → ℝ` with `f 0 = 0`. -/
theorem integral_norm_sq_randomDirichlet {f : ℕ → ℝ} (hf : (Function.support f).Finite)
    (hf0 : f 0 = 0) :
    (∫ z : ℕ → Circle, ‖randomDirichlet (fun n ↦ (f n : ℂ)) z‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle)) =
      l2NormSq f := by
  obtain ⟨S, hS⟩ := hf.exists_finset_coe
  have hsub : Function.support f ⊆ (S : Set ℕ) := fun n hn ↦ (Set.ext_iff.mp hS n).mpr hn
  have hsub' : Function.support f ⊆ ((S.erase 0 : Finset ℕ) : Set ℕ) := by
    intro n hn
    rw [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨hsub hn, fun h0 ↦ hn (h0 ▸ hf0)⟩
  rw [integral_norm_sq_randomDirichlet_eq_sum hsub', l2NormSq_eq_sum fun n hn ↦ hsub' hn,
    Finset.erase_idem]

/-- Fourth-moment identity $\mathbb{E}[|D_f(X)|^4] = \sum_{ab = cd,\, a,b,c,d \ge 1}
f(a) f(b) f(c) f(d)$ for finitely supported `f : ℕ → ℝ`. -/
theorem integral_norm_four_randomDirichlet {f : ℕ → ℝ} (hf : (Function.support f).Finite) :
    (∫ z : ℕ → Circle, ‖randomDirichlet (fun n ↦ (f n : ℂ)) z‖ ^ 4
        ∂TauCeti.haarProb (ℕ → Circle)) =
      multEnergySum f := by
  obtain ⟨S, hS⟩ := hf.exists_finset_coe
  have hsub : Function.support f ⊆ (S : Set ℕ) := fun n hn ↦ (Set.ext_iff.mp hS n).mpr hn
  let fc : ℕ → ℂ := fun n ↦ (f n : ℂ)
  have hsubc : Function.support fc ⊆ (S : Set ℕ) := fun n hn ↦ hsub (by simpa [fc] using hn)
  have hsq : ∀ z : ℕ → Circle,
      ‖randomDirichlet (fun n ↦ (f n : ℂ)) z‖ ^ 4 =
        ‖∑ p ∈ S.erase 0 ×ˢ S.erase 0, (fc p.1 * fc p.2) *
          (SteinhausMultiplicative.steinhausChar (p.1 * p.2) z : ℂ)‖ ^ 2 := fun z ↦ by
    have hmul : randomDirichlet fc z * randomDirichlet fc z =
        ∑ p ∈ S.erase 0 ×ˢ S.erase 0, (fc p.1 * fc p.2) *
          (SteinhausMultiplicative.steinhausChar (p.1 * p.2) z : ℂ) := by
      rw [randomDirichlet_eq_sum fc hsubc z, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      rw [SteinhausMultiplicative.steinhausChar_mul (Finset.mem_erase.mp ha).1
        (Finset.mem_erase.mp hb).1, PontryaginDual.mul_apply, Circle.coe_mul]; ring
    rw [← show randomDirichlet (fun n ↦ (f n : ℂ)) z = randomDirichlet fc z from rfl,
      ← hmul, norm_mul, ← sq, ← pow_mul]
  have hL : (∫ z : ℕ → Circle, ‖randomDirichlet (fun n ↦ (f n : ℂ)) z‖ ^ 4
        ∂TauCeti.haarProb (ℕ → Circle)) =
      ∫ z : ℕ → Circle, ‖∑ p ∈ S.erase 0 ×ˢ S.erase 0, (fc p.1 * fc p.2) *
          (SteinhausMultiplicative.steinhausChar (p.1 * p.2) z : ℂ)‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle) := integral_congr_ae (Eventually.of_forall hsq)
  rw [hL, integral_norm_sq_finset_sum_steinhaus (S.erase 0 ×ˢ S.erase 0)
      (fun p ↦ fc p.1 * fc p.2) (fun p ↦ p.1 * p.2) (fun p hp ↦
        Nat.mul_pos (Nat.pos_of_ne_zero (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1)
          (Nat.pos_of_ne_zero (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1)),
    multEnergySum_eq_sum fun n hn ↦ hsub hn]
  have hsum : (∑ p ∈ S.erase 0 ×ˢ S.erase 0, ∑ q ∈ S.erase 0 ×ˢ S.erase 0,
        if p.1 * p.2 = q.1 * q.2 then (fc p.1 * fc p.2) * star (fc q.1 * fc q.2) else 0) =
      ((∑ a ∈ S.erase 0, ∑ b ∈ S.erase 0, ∑ c ∈ S.erase 0, ∑ d ∈ S.erase 0,
        if a * b = c * d then f a * f b * f c * f d else 0 : ℝ) : ℂ) := by
    push_cast; simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [fc, mul_assoc]
  rw [hsum, Complex.ofReal_re]

/-- Partial random Euler product
$\zeta_X^{(M)}(\sigma) = \prod_{k < M} (1 - X(p_k) / p_k^\sigma)^{-1}$. -/
@[expose] noncomputable def zetaXPartial (σ : ℝ) (M : ℕ) (z : ℕ → Circle) : ℂ :=
  ∏ k ∈ Finset.range M,
    (1 - (z k : ℂ) / ((SteinhausMultiplicative.nthPrime k : ℝ) ^ σ : ℝ))⁻¹

/-- Definitional expansion of `zetaXPartial`. -/
theorem zetaXPartial_def (σ : ℝ) (M : ℕ) (z : ℕ → Circle) :
    zetaXPartial σ M z =
      ∏ k ∈ Finset.range M,
        (1 - (z k : ℂ) / ((SteinhausMultiplicative.nthPrime k : ℝ) ^ σ : ℝ))⁻¹ :=
  rfl

/-- Distributivity of real power `(∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r` for `f ≥ 0`. -/
theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma one_sub_circle_div_rpow_ne_zero {σ : ℝ} (hσ : 0 < σ) (k : ℕ) (w : Circle) :
    1 - (w : ℂ) / (((SteinhausMultiplicative.nthPrime k : ℝ) ^ σ : ℝ) : ℂ) ≠ 0 := by
  have hp2 : (2 : ℝ) ≤ SteinhausMultiplicative.nthPrime k := by
    exact_mod_cast SteinhausMultiplicative.two_le_nthPrime k
  have hpow_gt : 1 < (SteinhausMultiplicative.nthPrime k : ℝ) ^ σ :=
    Real.one_lt_rpow (by linarith) hσ
  have hnorm_lt : ‖(w : ℂ) / (((SteinhausMultiplicative.nthPrime k : ℝ) ^ σ : ℝ) : ℂ)‖ < 1 := by
    rw [norm_div, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), one_div, inv_lt_one_iff₀]
    exact Or.inr hpow_gt
  intro h0
  have h1 : (w : ℂ) / (((SteinhausMultiplicative.nthPrime k : ℝ) ^ σ : ℝ) : ℂ) = 1 :=
    (sub_eq_zero.mp h0).symm
  rw [h1, norm_one] at hnorm_lt
  exact lt_irrefl 1 hnorm_lt

/-- Continuity of the partial random Euler product `zetaXPartial σ M` for `0 < σ`. -/
theorem continuous_zetaXPartial {σ : ℝ} (hσ : 0 < σ) (M : ℕ) :
    Continuous (zetaXPartial σ M) := by
  unfold zetaXPartial
  refine continuous_finsetProd _ fun k _ ↦ Continuous.inv₀ ?_ fun z ↦
    one_sub_circle_div_rpow_ne_zero hσ k (z k)
  exact continuous_const.sub ((continuous_subtype_val.comp (continuous_apply k)).div_const _)

private lemma norm_zetaXPartial_pos {σ : ℝ} (hσ : 0 < σ) (M : ℕ) (z : ℕ → Circle) :
    0 < ‖zetaXPartial σ M z‖ := by
  unfold zetaXPartial
  rw [norm_prod]
  exact Finset.prod_pos fun k _ ↦
    norm_pos_iff.mpr (inv_ne_zero (one_sub_circle_div_rpow_ne_zero hσ k (z k)))

private lemma single_prime_euler_factor_integral_rpow_le {σ l : ℝ} (hσ : 1 / 2 < σ)
    (hl : 0 ≤ l) {k : ℕ} (hk : 1 ≤ k) :
    (∫ w : Circle, ‖(1 - (w : ℂ) /
        (((SteinhausMultiplicative.nthPrime k : ℝ) ^ σ : ℝ) : ℂ))⁻¹‖ ^ (2 * l)
        ∂TauCeti.haarProb Circle) ≤
      Real.exp ((l ^ 2 + betaConst * l) / (SteinhausMultiplicative.nthPrime k : ℝ) ^ (2 * σ)) := by
  let p : ℝ := SteinhausMultiplicative.nthPrime k
  let a : ℝ := p ^ (-σ)
  have hp3 : (3 : ℝ) ≤ p := by
    have hk_le := SteinhausMultiplicative.nthPrime_strictMono.monotone hk
    rw [SteinhausMultiplicative.nthPrime_one] at hk_le
    dsimp only [p]; exact_mod_cast hk_le
  have hp_pos : 0 < p := by linarith
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ 1 / Real.sqrt 3 := by
    have hpow_ge : Real.sqrt 3 ≤ p ^ σ := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ.le).trans
        (Real.rpow_le_rpow (by norm_num) hp3 (by linarith))
    rw [show a = 1 / p ^ σ by simp [a, Real.rpow_neg hp_pos.le, one_div]]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hpow_ge
  have hnorm_eq : ∀ θ : ℝ,
      ‖(1 - (Circle.exp θ : ℂ) / ((p ^ σ : ℝ) : ℂ))⁻¹‖ ^ (2 * l) =
        (1 + a ^ 2 - 2 * a * Real.cos θ) ^ (-l) := fun θ ↦ by
    let u : ℂ := 1 - (Circle.exp θ : ℂ) / ((p ^ σ : ℝ) : ℂ)
    have hu_ne : u ≠ 0 := one_sub_circle_div_rpow_ne_zero (by linarith) k (Circle.exp θ)
    have hu_eq : u = ((1 - a * Real.cos θ : ℝ) : ℂ) + (-(a * Real.sin θ) : ℝ) * Complex.I := by
      have ha_eq : (p ^ σ)⁻¹ = a := by simp [a, Real.rpow_neg hp_pos.le]
      dsimp only [u]
      rw [Circle.coe_exp, div_eq_mul_inv, show (((p ^ σ : ℝ) : ℂ))⁻¹ = ((a : ℝ) : ℂ) by
        rw [← Complex.ofReal_inv, ha_eq], Complex.exp_mul_I]
      push_cast; ring
    have hnorm_sq : Complex.normSq u = 1 + a ^ 2 - 2 * a * Real.cos θ := by
      rw [hu_eq, Complex.normSq_add_mul_I]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hns_pos : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu_ne
    have hnorm_u : ‖u‖ = (Complex.normSq u) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_sq (norm_nonneg u)).symm.trans
        (congrArg Real.sqrt (Complex.normSq_eq_norm_sq u).symm)
    rw [norm_inv, hnorm_u, ← Real.rpow_neg_one, ← Real.rpow_mul hns_pos.le,
      ← Real.rpow_mul hns_pos.le, hnorm_sq]
    congr 1
    ring
  rw [Circle.integral_haarProb_eq_zero_two_pi, smul_eq_mul]
  rw [intervalIntegral.integral_congr fun θ _ ↦ hnorm_eq θ]
  have hint_exp :
      ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (betaConst * l * a ^ 2 + 2 * l * a * Real.cos θ) =
        Real.exp (betaConst * l * a ^ 2) * (2 * Real.pi * Real.besselI 0 (2 * l * a)) := by
    have hper : Function.Periodic
        (fun θ : ℝ ↦ Real.exp (2 * l * a * Real.cos θ)) (2 * Real.pi) := fun θ ↦ by
      simp [Real.cos_add_two_pi]
    have hshift :
        ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (2 * l * a * Real.cos θ) =
          ∫ θ in (-Real.pi)..Real.pi, Real.exp (2 * l * a * Real.cos θ) := by
      have h := hper.intervalIntegral_add_eq (-Real.pi) 0
      rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
      exact h.symm
    have hint_negpi :
        ∫ θ in (-Real.pi)..Real.pi, Real.exp (2 * l * a * Real.cos θ) =
          2 * Real.pi * Real.besselI 0 (2 * l * a) := by
      simpa using Real.integral_exp_mul_cos_mul_cos (2 * l * a) 0
    simp_rw [fun θ ↦ Real.exp_add (betaConst * l * a ^ 2) (2 * l * a * Real.cos θ),
      intervalIntegral.integral_const_mul, hshift, hint_negpi]
  have h1 := integral_inv_one_add_sq_sub_two_cos_rpow_le ha_pos ha_le hl le_rfl
  rw [hint_exp] at h1
  have h2 := besselI_zero_le_exp (2 * l * a)
  have ha_sq : a ^ 2 = 1 / p ^ (2 * σ) := by
    dsimp only [a]
    rw [← Real.rpow_natCast (p ^ (-σ)) 2, ← Real.rpow_mul hp_pos.le,
      show (-σ) * ((2 : ℕ) : ℝ) = -(2 * σ) by push_cast; ring,
      Real.rpow_neg hp_pos.le, one_div]
  calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (1 + a ^ 2 - 2 * a * Real.cos θ) ^ (-l)
      ≤ (2 * Real.pi)⁻¹ * (Real.exp (betaConst * l * a ^ 2) *
          (2 * Real.pi * Real.besselI 0 (2 * l * a))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.exp (betaConst * l * a ^ 2) * Real.besselI 0 (2 * l * a) := by
        field_simp [Real.two_pi_pos.ne']
    _ ≤ Real.exp (betaConst * l * a ^ 2) * Real.exp ((2 * l * a) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp ((l ^ 2 + betaConst * l) / p ^ (2 * σ)) := by
        rw [← Real.exp_add]; congr 1
        rw [show (2 * l * a) ^ 2 / 4 = l ^ 2 * a ^ 2 by ring, ha_sq]; ring

private lemma prime_zero_euler_factor_integral_rpow_le {σ l : ℝ} (hσ0 : 1 / 2 < σ)
    (hσ1 : σ < 3 / 4) (hl : 4 ≤ l) :
    (∫ w : Circle, ‖(1 - (w : ℂ) /
        (((SteinhausMultiplicative.nthPrime 0 : ℝ) ^ σ : ℝ) : ℂ))⁻¹‖ ^ (2 * l)
        ∂TauCeti.haarProb Circle) ≤
      Real.exp ((l ^ 2 + betaConst * l) / (SteinhausMultiplicative.nthPrime 0 : ℝ) ^ (2 * σ)) := by
  rw [SteinhausMultiplicative.nthPrime_zero, Nat.cast_ofNat]
  have h2σ_gt1 : 1 < (2 : ℝ) ^ σ := Real.one_lt_rpow (by norm_num) (by linarith)
  have hsub_pos : 0 < 1 - 1 / (2 : ℝ) ^ σ := by
    rw [sub_pos, div_lt_one (zero_lt_one.trans h2σ_gt1)]; exact h2σ_gt1
  have hpt : ∀ w : Circle,
      ‖(1 - (w : ℂ) / (((2 : ℝ) ^ σ : ℝ) : ℂ))⁻¹‖ ^ (2 * l) ≤
        ((1 - 1 / (2 : ℝ) ^ σ)⁻¹) ^ (2 * l) := fun w ↦ by
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    rw [norm_inv]
    refine inv_anti₀ hsub_pos ?_
    have hnorm : ‖(w : ℂ) / (((2 : ℝ) ^ σ : ℝ) : ℂ)‖ = 1 / (2 : ℝ) ^ σ := by
      rw [norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri := norm_sub_norm_le (1 : ℂ) ((w : ℂ) / (((2 : ℝ) ^ σ : ℝ) : ℂ))
    rwa [norm_one, hnorm] at htri
  have hint_lhs : Integrable (fun w : Circle ↦
      ‖(1 - (w : ℂ) / (((2 : ℝ) ^ σ : ℝ) : ℂ))⁻¹‖ ^ (2 * l)) (TauCeti.haarProb Circle) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine Continuous.rpow_const (Continuous.norm (Continuous.inv₀
      (continuous_const.sub (continuous_subtype_val.div_const _)) fun w ↦ ?_)) fun w ↦ Or.inl ?_
    · simpa [SteinhausMultiplicative.nthPrime_zero] using
        one_sub_circle_div_rpow_ne_zero (by linarith) 0 w
    · exact norm_ne_zero_iff.mpr (inv_ne_zero (by
        simpa [SteinhausMultiplicative.nthPrime_zero] using
          one_sub_circle_div_rpow_ne_zero (by linarith) 0 w))
  have hint_le : (∫ w : Circle, ‖(1 - (w : ℂ) / (((2 : ℝ) ^ σ : ℝ) : ℂ))⁻¹‖ ^ (2 * l)
      ∂TauCeti.haarProb Circle) ≤ ((1 - 1 / (2 : ℝ) ^ σ)⁻¹) ^ (2 * l) :=
    (integral_mono hint_lhs (integrable_const _) hpt).trans_eq (by simp)
  have hlog_inv := log_inv_one_sub_two_rpow_le hσ0 hσ1
  have hpow_exp : ((1 - 1 / (2 : ℝ) ^ σ)⁻¹) ^ (2 * l) =
      Real.exp (2 * l * Real.log (1 - 1 / (2 : ℝ) ^ σ)⁻¹) := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hsub_pos), mul_comm]
  have hbeta : 1.703 < betaConst := betaConst_bounds.1
  have h512 : 5.12 * l ≤ l ^ 2 + betaConst * l := by nlinarith
  have hexp_le : Real.exp (2 * l * Real.log (1 - 1 / (2 : ℝ) ^ σ)⁻¹) ≤
      Real.exp ((l ^ 2 + betaConst * l) / (2 : ℝ) ^ (2 * σ)) := by
    refine Real.exp_le_exp.mpr ?_
    calc 2 * l * Real.log (1 - 1 / (2 : ℝ) ^ σ)⁻¹
        ≤ 2 * l * (2.56 / (2 : ℝ) ^ (2 * σ)) := mul_le_mul_of_nonneg_left hlog_inv (by linarith)
      _ = (5.12 * l) / (2 : ℝ) ^ (2 * σ) := by ring
      _ ≤ (l ^ 2 + betaConst * l) / (2 : ℝ) ^ (2 * σ) :=
          div_le_div_of_nonneg_right h512 (by positivity)
  exact hint_le.trans (hpow_exp ▸ hexp_le)

/-- Convergence of the partial Euler product for `ζ(2σ)` as `M → ∞` when `1/2 < σ`. -/
theorem tendsto_euler_partial_prod_zeta_re {σ : ℝ} (hσ : 1 / 2 < σ) :
    Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.range M,
        (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)))⁻¹)
      atTop (𝓝 (riemannZeta (2 * σ)).re) := by
  have h2σ : 1 < 2 * σ := by linarith
  have hs_eq : (2 : ℂ) * (σ : ℂ) = ((2 * σ : ℝ) : ℂ) := by push_cast; rfl
  have hprod_c : Tendsto (fun T : Finset Nat.Primes ↦
        ∏ p ∈ T, (1 - (p : ℂ) ^ (-((2 * σ : ℝ) : ℂ)))⁻¹) atTop
      (𝓝 (riemannZeta ((2 * σ : ℝ) : ℂ))) :=
    riemannZeta_eulerProduct_hasProd (by simpa using h2σ : 1 < ((2 * σ : ℝ) : ℂ).re)
  let g : Nat.Primes → ℝ := fun p ↦ (1 - (p : ℝ) ^ (-(2 * σ)))⁻¹
  have hcoe : ∀ p : Nat.Primes,
      (1 - (p : ℂ) ^ (-((2 * σ : ℝ) : ℂ)))⁻¹ = ((g p : ℝ) : ℂ) := fun p ↦ by
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hp0]
    dsimp only [g]; push_cast; rfl
  have hprod_r : Tendsto (fun T : Finset Nat.Primes ↦ ∏ p ∈ T, g p) atTop
      (𝓝 (riemannZeta (2 * σ)).re) := by
    have h1 := (Complex.reCLM.continuous.tendsto (riemannZeta ((2 * σ : ℝ) : ℂ))).comp hprod_c
    have hlim : Complex.reCLM (riemannZeta ((2 * σ : ℝ) : ℂ)) = (riemannZeta (2 * σ)).re := by
      rw [Complex.reCLM_apply, ← hs_eq]
    rw [hlim] at h1
    refine h1.congr fun T ↦ ?_
    simp only [Function.comp_apply, Complex.reCLM_apply]
    have hsub_eq : (∏ p ∈ T, (1 - (p : ℂ) ^ (-((2 * σ : ℝ) : ℂ)))⁻¹) =
        ∏ p ∈ T, ((g p : ℝ) : ℂ) := Finset.prod_congr rfl fun p _ ↦ hcoe p
    rw [hsub_eq, ← Complex.ofReal_prod, Complex.ofReal_re]
  let φ : ℕ → Nat.Primes := fun k ↦ ⟨SteinhausMultiplicative.nthPrime k,
    SteinhausMultiplicative.prime_nthPrime k⟩
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    SteinhausMultiplicative.nthPrime_strictMono.injective (congrArg Subtype.val hab)
  have hcofinal : Tendsto (fun M : ℕ ↦ (Finset.range M).image φ) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro T
    classical
    let idx : Nat.Primes → ℕ := fun p ↦
      Classical.choose (SteinhausMultiplicative.exists_nthPrime_eq_of_prime p.2)
    refine ⟨T.sup idx + 1, fun M hM p hp ↦
      Finset.mem_image.mpr ⟨idx p, Finset.mem_range.mpr ?_, ?_⟩⟩
    · exact Nat.lt_of_le_of_lt (Finset.le_sup hp) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hM)
    · exact Subtype.ext (Classical.choose_spec
        (SteinhausMultiplicative.exists_nthPrime_eq_of_prime p.2))
  refine (hprod_r.comp hcofinal).congr fun M ↦ ?_
  simp only [Function.comp_apply, Finset.prod_image (fun a _ b _ hab ↦ hφ_inj hab), φ, g]

private lemma euler_partial_prod_le_zeta_re {σ : ℝ} (hσ : 1 / 2 < σ) (M : ℕ) :
    (∏ k ∈ Finset.range M,
      (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)))⁻¹) ≤
      (riemannZeta (2 * σ)).re := by
  have hterm_ge1 : ∀ k : ℕ,
      1 ≤ (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)))⁻¹ := fun k ↦ by
    have hp2 : (2 : ℝ) ≤ SteinhausMultiplicative.nthPrime k := by
      exact_mod_cast SteinhausMultiplicative.two_le_nthPrime k
    have hp_lt1 : (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)) < 1 := by
      rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
      exact Or.inr (Real.one_lt_rpow (by linarith) (by linarith))
    have hsub_le : 1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)) ≤ 1 := by
      have : 0 ≤ (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)) := by positivity
      linarith
    exact one_le_inv_iff₀.mpr ⟨sub_pos.mpr hp_lt1, hsub_le⟩
  refine ge_of_tendsto (tendsto_euler_partial_prod_zeta_re hσ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨M, fun N hMN ↦ ?_⟩
  have hsub : Finset.range M ⊆ Finset.range N := Finset.range_mono hMN
  have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range M,
      (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)))⁻¹ :=
    Finset.prod_nonneg fun k _ ↦ zero_le_one.trans (hterm_ge1 k)
  rw [← Finset.prod_sdiff hsub]
  exact le_mul_of_one_le_left hprod_nonneg (Finset.one_le_prod₀ fun k _ ↦ hterm_ge1 k)

/-- Uniform $2l$-th moment bound for `zetaXPartial`: for `1/2 < σ < 3/4`, `4 ≤ l`, and any `M`,
`∫ z, ‖zetaXPartial σ M z‖ ^ (2 * l) ≤ (σ - 1/2)⁻¹ ^ (l² + β l)`. -/
theorem integral_norm_zetaXPartial_rpow_le {σ l : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 3 / 4)
    (hl : 4 ≤ l) (M : ℕ) :
    (∫ z : ℕ → Circle, ‖zetaXPartial σ M z‖ ^ (2 * l) ∂TauCeti.haarProb (ℕ → Circle)) ≤
      Real.exp ((l ^ 2 + betaConst * l) * Real.log (σ - 1 / 2)⁻¹) := by
  let g : ℕ → Circle → ℝ := fun k w ↦
    ‖(1 - (w : ℂ) / (((SteinhausMultiplicative.nthPrime k : ℝ) ^ σ : ℝ) : ℂ))⁻¹‖ ^ (2 * l)
  have hg_cont : ∀ k : ℕ, Continuous (g k) := fun k ↦
    Continuous.rpow_const (Continuous.norm (Continuous.inv₀
      (continuous_const.sub (continuous_subtype_val.div_const _)) fun w ↦
        one_sub_circle_div_rpow_ne_zero (by linarith) k w)) fun w ↦ Or.inl
      (norm_ne_zero_iff.mpr (inv_ne_zero (one_sub_circle_div_rpow_ne_zero (by linarith) k w)))
  have hnorm_prod : ∀ z : ℕ → Circle,
      ‖zetaXPartial σ M z‖ ^ (2 * l) =
        ∏ j : Fin M, g j.1 (SteinhausMultiplicative.truncTorus M z j) := fun z ↦ by
    unfold zetaXPartial
    rw [norm_prod, finset_prod_rpow _ _ (fun k _ ↦ norm_nonneg _) _,
      ← Fin.prod_univ_eq_prod_range (fun k ↦
        ‖(1 - (z k : ℂ) / (((SteinhausMultiplicative.nthPrime k : ℝ) ^ σ : ℝ) : ℂ))⁻¹‖ ^ (2 * l)) M]
    simp only [g, SteinhausMultiplicative.truncTorus_apply]
  have hF_cont : Continuous (fun w : Fin M → Circle ↦ ∏ j : Fin M, g j.1 (w j)) :=
    continuous_finsetProd _ fun j _ ↦ (hg_cont j.1).comp (continuous_apply j)
  have hint_eq :
      (∫ z : ℕ → Circle, ‖zetaXPartial σ M z‖ ^ (2 * l) ∂TauCeti.haarProb (ℕ → Circle)) =
        ∏ k ∈ Finset.range M, ∫ w : Circle, g k w ∂TauCeti.haarProb Circle := by
    simp_rw [hnorm_prod]
    rw [← integral_map (SteinhausMultiplicative.continuous_truncTorus M).aemeasurable
        hF_cont.aestronglyMeasurable,
      SteinhausMultiplicative.map_truncTorus_haarProb M,
      Circle.integral_haarProb_pi_prod_eq _ fun j ↦
        (hg_cont j.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      Fin.prod_univ_eq_prod_range (fun k ↦ ∫ w : Circle, g k w ∂TauCeti.haarProb Circle) M]
  have hfactor_le : ∀ k : ℕ,
      (∫ w : Circle, g k w ∂TauCeti.haarProb Circle) ≤
        Real.exp ((l ^ 2 + betaConst * l) / (SteinhausMultiplicative.nthPrime k : ℝ) ^ (2 * σ)) :=
    fun k ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact prime_zero_euler_factor_integral_rpow_le hσ0 hσ1 hl
      · exact single_prime_euler_factor_integral_rpow_le hσ0 (by linarith) hk
  have hprod_le :
      (∏ k ∈ Finset.range M, ∫ w : Circle, g k w ∂TauCeti.haarProb Circle) ≤
        Real.exp ((l ^ 2 + betaConst * l) *
          ∑ k ∈ Finset.range M, (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ))) := by
    have h1 : (∏ k ∈ Finset.range M, ∫ w : Circle, g k w ∂TauCeti.haarProb Circle) ≤
        ∏ k ∈ Finset.range M, Real.exp ((l ^ 2 + betaConst * l) /
          (SteinhausMultiplicative.nthPrime k : ℝ) ^ (2 * σ)) :=
      Finset.prod_le_prod₀
        (fun k _ ↦ integral_nonneg fun w ↦ Real.rpow_nonneg (norm_nonneg _) _)
        fun k _ ↦ hfactor_le k
    refine h1.trans_eq ?_
    rw [← Real.exp_sum, Finset.mul_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun k _ ↦ by
      rw [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv])
  have hpow_lt : ∀ k : ℕ, (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)) < 1 := fun k ↦ by
    have hp2 : (2 : ℝ) ≤ SteinhausMultiplicative.nthPrime k := by
      exact_mod_cast SteinhausMultiplicative.two_le_nthPrime k
    rw [Real.rpow_neg (by linarith), inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by linarith) (by linarith))
  have hsum_le :
      (∑ k ∈ Finset.range M, (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ))) ≤
        Real.log (σ - 1 / 2)⁻¹ := by
    have hterm_log : ∀ k : ℕ,
        (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)) ≤
          Real.log (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)))⁻¹ := fun k ↦ by
      have hsub_pos : 0 < 1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)) :=
        sub_pos.mpr (hpow_lt k)
      have hadd := Real.add_one_le_exp (-((SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ))))
      have hlog := Real.log_le_log hsub_pos (by linarith)
      rw [Real.log_exp] at hlog
      rw [Real.log_inv]
      linarith
    have hprod_log :
        (∑ k ∈ Finset.range M,
            Real.log (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)))⁻¹) =
          Real.log (∏ k ∈ Finset.range M,
            (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)))⁻¹) :=
      (Real.log_prod fun k _ ↦ ne_of_gt (inv_pos.mpr (sub_pos.mpr (hpow_lt k)))).symm
    have hprod_pos :
        0 < ∏ k ∈ Finset.range M,
          (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)))⁻¹ :=
      Finset.prod_pos fun k _ ↦ inv_pos.mpr (sub_pos.mpr (hpow_lt k))
    exact (Finset.sum_le_sum fun k _ ↦ hterm_log k).trans (hprod_log ▸
      (Real.log_le_log hprod_pos (euler_partial_prod_le_zeta_re hσ0 M)).trans
        (riemannZeta_two_mul_le hσ0 hσ1).2.2)
  have hc_nonneg : 0 ≤ l ^ 2 + betaConst * l := by
    have : 0 ≤ betaConst := by linarith [betaConst_bounds.1]
    positivity
  rw [hint_eq]
  exact hprod_le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le hc_nonneg))

/-- Logarithmic $2l$-th moment bound for `zetaXPartial`: for `1/2 < σ < 3/4`, `4 ≤ l`, and
any `M`,
`log(∫ z, ‖zetaXPartial σ M z‖ ^ (2 * l)) ≤ (l² + β l) log((σ - 1/2)⁻¹)`. -/
theorem log_integral_norm_zetaXPartial_rpow_le {σ l : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 3 / 4)
    (hl : 4 ≤ l) (M : ℕ) :
    Real.log (∫ z : ℕ → Circle, ‖zetaXPartial σ M z‖ ^ (2 * l) ∂TauCeti.haarProb (ℕ → Circle)) ≤
      (l ^ 2 + betaConst * l) * Real.log (σ - 1 / 2)⁻¹ := by
  have hint_pos : 0 < ∫ z : ℕ → Circle, ‖zetaXPartial σ M z‖ ^ (2 * l)
      ∂TauCeti.haarProb (ℕ → Circle) := by
    have hcont : Continuous (fun z : ℕ → Circle ↦ ‖zetaXPartial σ M z‖ ^ (2 * l)) :=
      (Continuous.norm (continuous_zetaXPartial (by linarith) M)).rpow_const fun z ↦
        Or.inl (norm_zetaXPartial_pos (by linarith) M z).ne'
    have hpt_pos : ∀ z : ℕ → Circle,
        ∏ k ∈ Finset.range M, (1 + (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-σ)) ^ (-(2 * l)) ≤
          ‖zetaXPartial σ M z‖ ^ (2 * l) := fun z ↦ by
      unfold zetaXPartial
      rw [norm_prod, finset_prod_rpow _ _ (fun _ _ ↦ norm_nonneg _) _]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ ?_
      have hnorm_le : ‖1 - (z k : ℂ) / (((SteinhausMultiplicative.nthPrime k : ℝ) ^ σ : ℝ) : ℂ)‖ ≤
          1 + (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-σ) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_div, Circle.norm_coe, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), one_div, Real.rpow_neg (Nat.cast_nonneg _)]
      have hinv : (1 + (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-σ))⁻¹ ≤
          ‖(1 - (z k : ℂ) / (((SteinhausMultiplicative.nthPrime k : ℝ) ^ σ : ℝ) : ℂ))⁻¹‖ := by
        rw [norm_inv]
        exact inv_anti₀ (norm_pos_iff.mpr (one_sub_circle_div_rpow_ne_zero (by linarith) k (z k)))
          hnorm_le
      have hr := Real.rpow_le_rpow (by positivity) hinv (by linarith : 0 ≤ 2 * l)
      rwa [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity), neg_one_mul] at hr
    have hlb : 0 < ∏ k ∈ Finset.range M,
        (1 + (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-σ)) ^ (-(2 * l)) :=
      Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (by positivity) _
    have hi : Integrable (fun z : ℕ → Circle ↦ ‖zetaXPartial σ M z‖ ^ (2 * l))
        (TauCeti.haarProb (ℕ → Circle)) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact hlb.trans_le ((integral_mono (integrable_const _) hi hpt_pos).trans_eq' (by simp))
  exact (Real.log_le_iff_le_exp hint_pos).mpr (integral_norm_zetaXPartial_rpow_le hσ0 hσ1 hl M)

end Papers.arxiv_2506_15274
