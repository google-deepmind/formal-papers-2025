module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, "Operator
   $\ell^\infty \to \ell^\infty$ norm of products of random matrices", arXiv:2502.06711v2,
   https://arxiv.org/abs/2502.06711v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Quantitative Stein Normal Approximation for Independent Sums

Quantitative normal approximation in `1`-Lipschitz expectation and `1`-Wasserstein distance for
sums of independent centered random variables with finite absolute moment of order `α ∈ [2, 3]` and
explicit constant `4`, proved via Stein's method and tail-kernel integration by parts, together with
weighted-sum and half-normal `|·|` expectation corollaries.

## Main declarations

* `abs_integral_lipschitz_sum_sub_gaussianReal_le`: quantitative `1`-Lipschitz
  normal approximation with constant `4` for finite independent centered families with unit total
  variance and finite moment of order `α ∈ [2, 3]`.
* `abs_integral_lipschitz_sum_range_sub_gaussian_le`: sequence (`Finset.range n`)
  and standard Gaussian random variable formulation of quantitative `1`-Lipschitz normal
  approximation.
* `wassersteinEDist_one_map_sum_gaussianReal_le`,
  `wassersteinEDist_one_map_sum_range_gaussianReal_le`: `1`-Wasserstein distance
  reformulations via Kantorovich–Rubinstein duality.
* `abs_integral_lipschitz_weighted_sum_sub_gaussianReal_le`: quantitative
  `1`-Lipschitz normal approximation for normalized weighted sums of independent centered
  unit-variance random variables with finite moment of order `2 * β` (`β ∈ [1, 3 / 2]`).
* `abs_integral_abs_weighted_sum_sub_sqrt_two_div_pi_le`,
  `mul_abs_integral_abs_weighted_sum_sub_sqrt_two_div_pi_le`: quantitative
  half-normal `√(2 / π)` expectation bounds for `|∑ j, a j * B j ω|`.

## Source correspondence

In `matrix_norms.tex` (`\label{s.centered}`):
* `\label{p.gaussian}`, `\label{e.gaussian}`:
  `abs_integral_lipschitz_sum_sub_gaussianReal_le`,
  `abs_integral_lipschitz_sum_range_sub_gaussian_le`
* `W₁` remark following `\label{p.gaussian}`:
  `wassersteinEDist_one_map_sum_gaussianReal_le`,
  `wassersteinEDist_one_map_sum_range_gaussianReal_le`
* Weighted-sum and absolute-moment corollaries of `\label{p.gaussian}` (`\label{s.centered}`,
  `\label{s.sum}`, `\label{s.1P}`):
  `abs_integral_lipschitz_weighted_sum_sub_gaussianReal_le`,
  `abs_integral_abs_weighted_sum_sub_sqrt_two_div_pi_le`,
  `mul_abs_integral_abs_weighted_sum_sub_sqrt_two_div_pi_le`
-/

public section
noncomputable section

open Filter MeasureTheory Real Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_06711

/-! ### Elementary `rpow` and Stein Modulus Estimates -/

section AnalyticHelpers

private lemma abs_integral_le_integral_abs {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ) : |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ :=
  (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm g).trans_eq
    (integral_congr_ae (ae_of_all _ fun x ↦ Real.norm_eq_abs (g x)))

private lemma rpow_add_le_add_rpow_of_mem_Icc {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
  · simp
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · rw [← hab0, show a = 0 by linarith, show b = 0 by linarith, zero_rpow hp_pos.ne', add_zero]
  have hle_div : ∀ u : ℝ, 0 ≤ u → u ≤ a + b → u / (a + b) ≤ (u / (a + b)) ^ p := fun u hu hub ↦ by
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [zero_div, zero_rpow hp_pos.ne']
    exact (rpow_one (u / (a + b))).symm.trans_le
      (rpow_le_rpow_of_exponent_ge (div_pos hu_pos hab_pos) ((div_le_one hab_pos).mpr hub) hp₁)
  have h1 := hle_div a ha (le_add_of_nonneg_right hb); rw [div_rpow ha hab_pos.le] at h1
  have h2 := hle_div b hb (le_add_of_nonneg_left ha); rw [div_rpow hb hab_pos.le] at h2
  have hsum : 1 ≤ (a ^ p + b ^ p) / (a + b) ^ p := by
    calc (1 : ℝ) = a / (a + b) + b / (a + b) := by rw [← add_div, div_self hab_pos.ne']
      _ ≤ a ^ p / (a + b) ^ p + b ^ p / (a + b) ^ p := add_le_add h1 h2
      _ = (a ^ p + b ^ p) / (a + b) ^ p := (add_div _ _ _).symm
  exact ((le_div_iff₀ (rpow_pos_of_pos hab_pos p)).mp hsum).trans_eq' (one_mul _)

private lemma abs_sub_rpow_le_add {t x p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    |t - x| ^ p ≤ |t| ^ p + |x| ^ p :=
  (rpow_le_rpow (abs_nonneg _) (abs_sub t x) hp₀).trans
    (rpow_add_le_add_rpow_of_mem_Icc (abs_nonneg t) (abs_nonneg x) hp₀ hp₁)

private lemma abs_deriv_normalSteinSol_sub_le_two_mul_rpow {h : ℝ → ℝ} (hh : LipschitzWith 1 h)
    {α : ℝ} (hα₂ : 2 ≤ α) (hα₃ : α ≤ 3) (x y : ℝ) :
    |deriv (normalSteinSol h) y - deriv (normalSteinSol h) x| ≤ 2 * |y - x| ^ (α - 2) := by
  have hbdd : |deriv (normalSteinSol h) y - deriv (normalSteinSol h) x| ≤ 2 := by
    have hy : |deriv (normalSteinSol h) y| ≤ 1 := by
      simpa only [NNReal.coe_one] using abs_deriv_normalSteinSol_le_of_lipschitzWith hh y
    have hx : |deriv (normalSteinSol h) x| ≤ 1 := by
      simpa only [NNReal.coe_one] using abs_deriv_normalSteinSol_le_of_lipschitzWith hh x
    linarith [abs_sub (deriv (normalSteinSol h) y) (deriv (normalSteinSol h) x)]
  have hlip : |deriv (normalSteinSol h) y - deriv (normalSteinSol h) x| ≤ 2 * |y - x| := by
    simpa only [NNReal.coe_one, mul_one] using
      abs_deriv_normalSteinSol_sub_le_of_lipschitzWith hh y x
  rcases le_or_gt 1 |y - x| with hge | hlt
  · linarith [one_le_rpow hge (sub_nonneg.mpr hα₂)]
  · rcases eq_or_lt_of_le (abs_nonneg (y - x)) with h0 | hpos
    · rw [← h0] at hlip ⊢
      exact (hlip.trans_eq (mul_zero 2)).trans (mul_nonneg zero_le_two (rpow_nonneg le_rfl _))
    · exact hlip.trans (mul_le_mul_of_nonneg_left ((rpow_one |y - x|).symm.trans_le
        (rpow_le_rpow_of_exponent_ge hpos hlt.le (by linarith : α - 2 ≤ 1))) zero_le_two)

end AnalyticHelpers

/-! ### Moment Bounds and Tail-Kernel Integration by Parts -/

section TailKernelAndMoments

private lemma memLp_two_and_integrable_rpow_of_memLp_ofReal {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α : ℝ} (hα₂ : 2 ≤ α) (hmom : MemLp id (ENNReal.ofReal α) μ) :
    MemLp id 2 μ ∧ Integrable (fun x : ℝ ↦ |x| ^ α) μ ∧
      Integrable (fun x : ℝ ↦ |x| ^ (α - 2)) μ := by
  have hα_pos : 0 < α := by linarith
  have h2 : MemLp id 2 μ := hmom.mono_exponent
    (ENNReal.ofReal_ofNat 2 ▸ ENNReal.ofReal_le_ofReal hα₂)
  have hα_int : Integrable (fun x : ℝ ↦ |x| ^ α) μ := by
    simpa only [id_eq, Real.norm_eq_abs, ENNReal.toReal_ofReal hα_pos.le] using
      hmom.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hα_pos).ne' ENNReal.ofReal_ne_top
  have hα2_int : Integrable (fun x : ℝ ↦ |x| ^ (α - 2)) μ := by
    refine ((integrable_const (1 : ℝ)).add hα_int).mono'
      ((measurable_id.norm).pow_const (α - 2)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg x) _)]
    rcases le_or_gt |x| 1 with hx | hx
    · linarith [rpow_le_one (abs_nonneg x) hx (sub_nonneg.mpr hα₂), rpow_nonneg (abs_nonneg x) α]
    · linarith [rpow_le_rpow_of_exponent_le hx.le (by linarith : α - 2 ≤ α)]
  exact ⟨h2, hα_int, hα2_int⟩

private lemma mul_integral_rpow_sub_two_le_integral_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hα₂ : 2 ≤ α) (hmom : MemLp id (ENNReal.ofReal α) μ) :
    (∫ x, x ^ 2 ∂μ) * (∫ x, |x| ^ (α - 2) ∂μ) ≤ ∫ x, |x| ^ α ∂μ := by
  obtain ⟨h2, hα_int, hα2_int⟩ := memLp_two_and_integrable_rpow_of_memLp_ofReal hα₂ hmom
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ := h2.integrable_sq
  have hpt : ∀ x y : ℝ, x ^ 2 * |y| ^ (α - 2) + y ^ 2 * |x| ^ (α - 2) ≤ |x| ^ α + |y| ^ α := by
    intro x y
    have hmul : ∀ u : ℝ, u ^ 2 * |u| ^ (α - 2) = |u| ^ α := fun u ↦ by
      rcases eq_or_ne u 0 with rfl | hu
      · simp [zero_rpow (by linarith : α ≠ 0)]
      · rw [← sq_abs, ← rpow_two, ← rpow_add (abs_pos.mpr hu)]; congr 1; ring
    have hcheb : 0 ≤ (x ^ 2 - y ^ 2) * (|x| ^ (α - 2) - |y| ^ (α - 2)) := by
      rcases le_or_gt |x| |y| with hxy | hyx
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (by rw [← sq_abs x, ← sq_abs y]; gcongr))
          (sub_nonpos.mpr (rpow_le_rpow (abs_nonneg x) hxy (sub_nonneg.mpr hα₂)))
      · exact mul_nonneg
          (sub_nonneg.mpr (by
            rw [← sq_abs y, ← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg y) hyx.le 2))
          (sub_nonneg.mpr (rpow_le_rpow (abs_nonneg y) hyx.le (sub_nonneg.mpr hα₂)))
    linarith [hmul x, hmul y]
  have hint_x : ∀ y : ℝ,
      (∫ x, x ^ 2 ∂μ) * |y| ^ (α - 2) + y ^ 2 * (∫ x, |x| ^ (α - 2) ∂μ) ≤
        (∫ x, |x| ^ α ∂μ) + |y| ^ α := fun y ↦ by
    have hmono := integral_mono (μ := μ)
      (f := fun x ↦ x ^ 2 * |y| ^ (α - 2) + y ^ 2 * |x| ^ (α - 2))
      (g := fun x ↦ |x| ^ α + |y| ^ α)
      ((hsq_int.mul_const (|y| ^ (α - 2))).add (hα2_int.const_mul (y ^ 2)))
      (hα_int.add (integrable_const (|y| ^ α))) (fun x ↦ hpt x y)
    rw [integral_add (hsq_int.mul_const _) (hα2_int.const_mul _), integral_mul_const,
      integral_const_mul, integral_add hα_int (integrable_const _), integral_const] at hmono
    simpa only [probReal_univ, one_smul] using hmono
  have hmono_y := integral_mono (μ := μ)
    (f := fun y ↦ (∫ x, x ^ 2 ∂μ) * |y| ^ (α - 2) + y ^ 2 * (∫ x, |x| ^ (α - 2) ∂μ))
    (g := fun y ↦ (∫ x, |x| ^ α ∂μ) + |y| ^ α)
    ((hα2_int.const_mul (∫ x, x ^ 2 ∂μ)).add (hsq_int.mul_const (∫ x, |x| ^ (α - 2) ∂μ)))
    ((integrable_const (∫ x, |x| ^ α ∂μ)).add hα_int) hint_x
  rw [integral_add (hα2_int.const_mul _) (hsq_int.mul_const _), integral_const_mul,
    integral_mul_const, integral_add (integrable_const _) hα_int, integral_const] at hmono_y
  simp only [probReal_univ, one_smul] at hmono_y; linarith
private def tailKernel (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ x in Ioi t, x ∂μ
private lemma tailKernel_eq_neg_setIntegral_Iic {μ : Measure ℝ} (h1 : Integrable id μ)
    (hm : ∫ x, x ∂μ = 0) (t : ℝ) : tailKernel μ t = -∫ x in Iic t, x ∂μ := by
  have hsum : (∫ x in Ioi t, x ∂μ) + (∫ x in Iic t, x ∂μ) = ∫ x, x ∂μ := by
    simpa only [compl_Ioi, id_eq] using integral_add_compl (s := Ioi t) measurableSet_Ioi h1
  dsimp only [tailKernel]; linarith
private lemma tailKernel_nonneg {μ : Measure ℝ} (h1 : Integrable id μ) (hm : ∫ x, x ∂μ = 0)
    (t : ℝ) : 0 ≤ tailKernel μ t := by
  rcases le_or_gt 0 t with ht | ht
  · exact setIntegral_nonneg measurableSet_Ioi fun x (hx : t < x) ↦ ht.trans hx.le
  · rw [tailKernel_eq_neg_setIntegral_Iic h1 hm t]
    exact neg_nonneg.mpr (setIntegral_nonpos measurableSet_Iic fun x (hx : x ≤ t) ↦ hx.trans ht.le)
private lemma measurable_tailKernel (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (tailKernel μ) := by
  have heq : tailKernel μ = fun t ↦ ∫ x, (if t < x then x else 0) ∂μ := by
    ext t; dsimp only [tailKernel]; rw [← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Set.indicator_apply])
  rw [heq]
  exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    measurable_snd measurable_const).stronglyMeasurable.integral_prod_right'.measurable
private def steinKernel (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.2 then if p.2 < p.1 then p.1 * g p.2 else 0 else if p.1 ≤ p.2 then (-p.1) * g p.2 else 0
private lemma measurable_steinKernel {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (steinKernel g) := by
  unfold steinKernel
  exact Measurable.ite (measurableSet_Ici.preimage measurable_snd)
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (measurable_fst.mul (hg.comp measurable_snd)) measurable_const)
    (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      (measurable_fst.neg.mul (hg.comp measurable_snd)) measurable_const)
private lemma steinKernel_norm_eq {g : ℝ → ℝ} (p : ℝ × ℝ) :
    ‖steinKernel g p‖ = steinKernel (fun t ↦ |g t|) p := by
  simp only [steinKernel]; split_ifs with h1 h2 h3
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h1.trans h2.le)]
  · simp
  · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonpos (h3.trans (not_le.mp h1).le)]
  · simp
private lemma integral_steinKernel_fst {μ : Measure ℝ} (h1 : Integrable id μ)
    (hm : ∫ x, x ∂μ = 0) (g : ℝ → ℝ) (t : ℝ) :
    ∫ x, steinKernel g (x, t) ∂μ = g t * tailKernel μ t := by
  by_cases ht0 : 0 ≤ t
  · have heq : (fun x ↦ steinKernel g (x, t)) = (Ioi t).indicator (fun x ↦ x * g t) := by
      ext x; simp only [steinKernel, ht0, ↓reduceIte]; split_ifs with htx
      · rw [Set.indicator_of_mem htx]
      · rw [Set.indicator_of_notMem htx]
    rw [heq, integral_indicator measurableSet_Ioi, integral_mul_const, mul_comm]; rfl
  · have heq : (fun x ↦ steinKernel g (x, t)) = (Iic t).indicator (fun x ↦ (-x) * g t) := by
      ext x; simp only [steinKernel, ht0, ↓reduceIte]; split_ifs with hxt
      · rw [Set.indicator_of_mem hxt]
      · rw [Set.indicator_of_notMem hxt]
    rw [heq, integral_indicator measurableSet_Iic]
    simp_rw [neg_mul, integral_neg, integral_mul_const]
    rw [tailKernel_eq_neg_setIntegral_Iic h1 hm t]; ring
private lemma steinKernel_snd_eq_indicator (g : ℝ → ℝ) (x : ℝ) :
    (0 ≤ x → (fun t ↦ steinKernel g (x, t)) = (Ico 0 x).indicator (fun t ↦ x * g t)) ∧
      (x < 0 → (fun t ↦ steinKernel g (x, t)) = (Ico x 0).indicator (fun t ↦ (-x) * g t)) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> (ext t; simp only [steinKernel])
  · split_ifs with ht0 htx
    · rw [Set.indicator_of_mem (⟨ht0, htx⟩ : t ∈ Ico 0 x)]
    · rw [Set.indicator_of_notMem (fun h : t ∈ Ico 0 x ↦ htx h.2)]
    · linarith
    · rw [Set.indicator_of_notMem (fun h : t ∈ Ico 0 x ↦ ht0 h.1)]
  · split_ifs with ht0 _ hxt
    · linarith
    · rw [Set.indicator_of_notMem (fun h : t ∈ Ico x 0 ↦ ht0.not_gt h.2)]
    · rw [Set.indicator_of_mem (⟨hxt, not_le.mp ht0⟩ : t ∈ Ico x 0)]
    · rw [Set.indicator_of_notMem (fun h : t ∈ Ico x 0 ↦ hxt h.1)]
private lemma integrable_steinKernel_snd {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    Integrable (fun t ↦ steinKernel g (x, t)) volume := by
  rcases le_or_gt 0 x with hx | hx
  · rw [(steinKernel_snd_eq_indicator g x).1 hx, integrable_indicator_iff measurableSet_Ico]
    exact (continuous_const.mul hg).integrableOn_Icc.mono_set Ico_subset_Icc_self
  · rw [(steinKernel_snd_eq_indicator g x).2 hx, integrable_indicator_iff measurableSet_Ico]
    exact (continuous_const.mul hg).integrableOn_Icc.mono_set Ico_subset_Icc_self
private lemma integral_steinKernel_snd_of_hasDerivAt {F g : ℝ → ℝ} (hg : Continuous g) {x : ℝ}
    (hd : ∀ t ∈ uIcc 0 x, HasDerivAt F (g t) t) :
    ∫ t, steinKernel g (x, t) ∂volume = x * (F x - F 0) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [(steinKernel_snd_eq_indicator g x).1 hx, integral_indicator measurableSet_Ico,
      integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable _ _)]
  · have hd' : ∀ t ∈ uIcc x 0, HasDerivAt F (g t) t := by rwa [uIcc_comm]
    rw [(steinKernel_snd_eq_indicator g x).2 hx, integral_indicator measurableSet_Ico,
      integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd' (hg.intervalIntegrable _ _)]; ring
private lemma integrable_steinKernel {μ : Measure ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (h_fst : Integrable (fun x ↦ ∫ t, steinKernel (fun t ↦ |g t|) (x, t) ∂volume) μ) :
    Integrable (steinKernel g) (μ.prod volume) := by
  refine (integrable_prod_iff (measurable_steinKernel hg.measurable).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (integrable_steinKernel_snd hg), ?_⟩
  refine h_fst.congr (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun t ↦ ?_))
  dsimp only; rw [steinKernel_norm_eq (x, t)]
private lemma steinKernel_fubini_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (h1 : Integrable id μ)
    (hm : ∫ x, x ∂μ = 0) {g : ℝ → ℝ} (hprod : Integrable (steinKernel g) (μ.prod volume)) :
    Integrable (fun t ↦ g t * tailKernel μ t) volume ∧
      (∫ t, g t * tailKernel μ t ∂volume) = ∫ x, ∫ t, steinKernel g (x, t) ∂volume ∂μ := by
  have hfub := (integral_prod_symm _ hprod).symm.trans (integral_prod _ hprod)
  have hint_t : Integrable (fun t ↦ g t * tailKernel μ t) volume :=
    hprod.integral_prod_right.congr (ae_of_all _ fun t ↦ integral_steinKernel_fst h1 hm g t)
  simp_rw [integral_steinKernel_fst h1 hm] at hfub; exact ⟨hint_t, hfub⟩
private lemma integral_mul_eq_integral_deriv_mul_tailKernel {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {B : ℝ}
    (hB : ∀ t, |deriv g t| ≤ B) :
    Integrable (fun t ↦ deriv g t * tailKernel μ t) volume ∧
      (∫ x, x * g x ∂μ) = ∫ t, deriv g t * tailKernel μ t ∂volume := by
  have hdf_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have h1 : Integrable (fun x : ℝ ↦ x) μ := h2.integrable one_le_two
  have hprod : Integrable (steinKernel (deriv g)) (μ.prod volume) := by
    have haesm : AEStronglyMeasurable
        (fun x ↦ ∫ t, steinKernel (fun t ↦ |deriv g t|) (x, t) ∂volume) μ :=
      (measurable_steinKernel (continuous_abs.comp hdf_cont).measurable).stronglyMeasurable
        |>.integral_prod_right'.aestronglyMeasurable
    refine integrable_steinKernel hdf_cont
      ((h2.integrable_sq.const_mul (max 0 B)).mono' haesm (ae_of_all _ fun x ↦ ?_))
    rw [Real.norm_of_nonneg (integral_nonneg fun t ↦ by rw [← steinKernel_norm_eq]; positivity)]
    have hle : ∀ t, steinKernel (fun t ↦ |deriv g t|) (x, t) ≤
        max 0 B * steinKernel (fun _ ↦ 1) (x, t) := fun t ↦ by
      simp only [steinKernel]; split_ifs with ht0 htx hxt
      · rw [mul_one, mul_comm (max 0 B)]
        exact mul_le_mul_of_nonneg_left ((hB t).trans (le_max_right 0 B)) (ht0.trans htx.le)
      · simp
      · rw [mul_one, mul_comm (max 0 B)]
        exact mul_le_mul_of_nonneg_left ((hB t).trans (le_max_right 0 B))
          (neg_nonneg.mpr (hxt.trans (not_le.mp ht0).le))
      · simp
    calc ∫ t, steinKernel (fun t ↦ |deriv g t|) (x, t) ∂volume
        ≤ ∫ t, max 0 B * steinKernel (fun _ ↦ 1) (x, t) ∂volume :=
          integral_mono (integrable_steinKernel_snd (continuous_abs.comp hdf_cont) x)
            ((integrable_steinKernel_snd continuous_const x).const_mul _) hle
      _ = max 0 B * x ^ 2 := by
          rw [integral_const_mul, integral_steinKernel_snd_of_hasDerivAt (F := id)
            continuous_const (fun t _ ↦ hasDerivAt_id t)]; simp [sq]
  obtain ⟨hint_t, hfub⟩ := steinKernel_fubini_eq h1 hm hprod
  have hxg_int : Integrable (fun x ↦ x * g x) μ := by
    set L : ℝ≥0 := ⟨max 0 B, le_max_left 0 B⟩
    have hlip : LipschitzWith L g := lipschitzWith_of_nnNorm_deriv_le hg.differentiable_one fun w ↦
      by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
        exact (hB w).trans (le_max_right 0 B)
    refine ((h1.norm.const_mul |g 0|).add (h2.integrable_sq.const_mul (max 0 B))).mono'
      (continuous_id.mul hg.continuous).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
    have hd := hlip.dist_le_mul x 0; rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    change |g x - g 0| ≤ max 0 B * |x| at hd
    have hgx : |g x| ≤ |g 0| + max 0 B * |x| := by linarith [abs_sub_abs_le_abs_sub (g x) (g 0)]
    exact (mul_le_mul_of_nonneg_left hgx (abs_nonneg x)).trans_eq
      (by simp only [Real.norm_eq_abs, id_eq]; rw [← sq_abs]; ring)
  have hcongr : (fun x ↦ ∫ t, steinKernel (deriv g) (x, t) ∂volume) =
      fun x ↦ x * g x - g 0 * x := funext fun x ↦ by
    rw [integral_steinKernel_snd_of_hasDerivAt hdf_cont
      (fun t _ ↦ (hg.differentiable_one t).hasDerivAt)]; ring
  rw [hcongr, integral_sub hxg_int (h1.const_mul (g 0)), integral_const_mul, hm, mul_zero,
    sub_zero] at hfub
  exact ⟨hint_t, hfub.symm⟩
private lemma integrable_and_integral_tailKernel {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) :
    Integrable (tailKernel μ) volume ∧ (∫ t, tailKernel μ t ∂volume) = ∫ x, x ^ 2 ∂μ := by
  obtain ⟨hint, heq⟩ := integral_mul_eq_integral_deriv_mul_tailKernel h2 hm (g := id) contDiff_id
    (B := 1) (fun _ ↦ by simp)
  exact ⟨by simpa using hint, by simpa [sq] using heq.symm⟩

private lemma integral_steinKernel_snd_abs_rpow {α : ℝ} (hα₂ : 2 ≤ α) (x : ℝ) :
    ∫ t, steinKernel (fun t ↦ |t| ^ (α - 2)) (x, t) ∂volume = (α - 1)⁻¹ * |x| ^ α := by
  have hα1_pos : 0 < α - 1 := by linarith
  have hcont : Continuous (fun t : ℝ ↦ |t| ^ (α - 2)) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hα₂)
  rcases le_or_gt 0 x with hx | hx
  · have hd : ∀ t ∈ uIcc 0 x,
        HasDerivAt (fun s : ℝ ↦ s ^ (α - 1) / (α - 1)) (|t| ^ (α - 2)) t := fun t ht ↦ by
      rw [uIcc_of_le hx] at ht
      refine ((Real.hasDerivAt_rpow_const (x := t) (p := α - 1)
        (Or.inr (by linarith))).div_const (α - 1)).congr_deriv ?_
      rw [abs_of_nonneg ht.1, show α - 1 - 1 = α - 2 by ring, mul_div_cancel_left₀ _ hα1_pos.ne']
    rw [integral_steinKernel_snd_of_hasDerivAt hcont hd, zero_rpow hα1_pos.ne', zero_div, sub_zero]
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [zero_rpow (by linarith : α ≠ 0)]
    · have hxα : x * x ^ (α - 1) = x ^ α := by
        calc x * x ^ (α - 1) = x ^ (1 : ℝ) * x ^ (α - 1) := by rw [rpow_one]
          _ = x ^ (1 + (α - 1)) := (rpow_add hx_pos 1 (α - 1)).symm
          _ = x ^ α := by congr 1; ring
      rw [abs_of_pos hx_pos, ← mul_div_assoc, hxα, div_eq_inv_mul]
  · have hd : ∀ t ∈ uIcc 0 x,
        HasDerivAt (fun s : ℝ ↦ -((-s) ^ (α - 1) / (α - 1))) (|t| ^ (α - 2)) t := fun t ht ↦ by
      rw [uIcc_of_ge hx.le] at ht
      refine (((((hasDerivAt_id' t).fun_neg).rpow_const
        (Or.inr (by linarith : 1 ≤ α - 1))).div_const (α - 1)).neg).congr_deriv ?_
      rw [abs_of_nonpos ht.2, show α - 1 - 1 = α - 2 by ring]; field_simp [hα1_pos.ne']
    rw [integral_steinKernel_snd_of_hasDerivAt hcont hd]
    have hx_neg_pos : 0 < -x := neg_pos.mpr hx
    have hxα : (-x) * (-x) ^ (α - 1) = (-x) ^ α := by
      calc (-x) * (-x) ^ (α - 1) = (-x) ^ (1 : ℝ) * (-x) ^ (α - 1) := by rw [rpow_one]
        _ = (-x) ^ (1 + (α - 1)) := (rpow_add hx_neg_pos 1 (α - 1)).symm
        _ = (-x) ^ α := by congr 1; ring
    simp only [neg_zero, zero_rpow hα1_pos.ne', zero_div, sub_zero]
    rw [abs_of_neg hx, show x * -((-x) ^ (α - 1) / (α - 1)) = ((-x) * (-x) ^ (α - 1)) / (α - 1) by
      ring, hxα, div_eq_inv_mul]

private lemma integrable_and_integral_abs_rpow_mul_tailKernel {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {α : ℝ} (hα₂ : 2 ≤ α) (hm : ∫ x, x ∂μ = 0)
    (hmom : MemLp id (ENNReal.ofReal α) μ) :
    Integrable (fun t ↦ |t| ^ (α - 2) * tailKernel μ t) volume ∧
      (∫ t, |t| ^ (α - 2) * tailKernel μ t ∂volume) = (α - 1)⁻¹ * ∫ x, |x| ^ α ∂μ := by
  obtain ⟨h2, hα_int, _⟩ := memLp_two_and_integrable_rpow_of_memLp_ofReal hα₂ hmom
  have hcont : Continuous (fun t : ℝ ↦ |t| ^ (α - 2)) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hα₂)
  have hprod : Integrable (steinKernel (fun t ↦ |t| ^ (α - 2))) (μ.prod volume) := by
    refine integrable_steinKernel hcont ?_
    have heq : (fun x ↦ ∫ t, steinKernel (fun t ↦ |(|t| ^ (α - 2))|) (x, t) ∂volume) =
        fun x ↦ (α - 1)⁻¹ * |x| ^ α := funext fun x ↦ by
      rw [show (fun t : ℝ ↦ |(|t| ^ (α - 2))|) = fun t ↦ |t| ^ (α - 2) from
        funext fun t ↦ abs_of_nonneg (rpow_nonneg (abs_nonneg t) _),
        integral_steinKernel_snd_abs_rpow hα₂ x]
    rw [heq]; exact hα_int.const_mul _
  obtain ⟨hint_t, hfub⟩ := steinKernel_fubini_eq (h2.integrable one_le_two) hm hprod
  simp_rw [integral_steinKernel_snd_abs_rpow hα₂, integral_const_mul] at hfub
  exact ⟨hint_t, hfub⟩

end TailKernelAndMoments

/-! ### Quantitative Normal Approximation on Product Measures and Probability Spaces -/

section MainTheorem

private lemma integral_coord_mul_normalSteinSol_sum_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (h2 : ∀ j, MemLp id 2 (μ j))
    (hmean : ∀ j, ∫ x, x ∂μ j = 0) {h : ℝ → ℝ} (hh : LipschitzWith 1 h) (j : ι) :
    (∫ x : ι → ℝ, x j * normalSteinSol h (∑ i, x i) ∂Measure.pi μ) =
      ∫ t, (∫ x : ι → ℝ, deriv (normalSteinSol h) ((∑ i ∈ Finset.univ.erase j, x i) + t)
        ∂Measure.pi μ) * tailKernel (μ j) t ∂volume := by
  let P : Measure (ι → ℝ) := Measure.pi μ
  let S : (ι → ℝ) → ℝ := fun x ↦ ∑ i, x i
  let S_compl : (ι → ℝ) → ℝ := fun x ↦ ∑ i ∈ Finset.univ.erase j, x i
  let f : ℝ → ℝ := normalSteinSol h
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_normalSteinSol_of_lipschitzWith hh
  have hf_bdd : ∀ z, |f z| ≤ 1 := fun z ↦ by
    simpa only [NNReal.coe_one] using abs_normalSteinSol_le_of_lipschitzWith hh z
  have hdf_bdd : ∀ z, |deriv f z| ≤ 1 := fun z ↦ by
    simpa only [NNReal.coe_one] using abs_deriv_normalSteinSol_le_of_lipschitzWith hh z
  have hind_pi := iIndepFun_pi (μ := μ) (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
  let s : Finset ι := Finset.univ.erase j
  let r : Finset ι := {j}
  have hdisj : Disjoint s r := Finset.disjoint_singleton_right.mpr (Finset.notMem_erase j _)
  have hind_sr := hind_pi.indepFun_finset s r hdisj (fun i ↦ measurable_pi_apply i)
  have hind_j : IndepFun S_compl (fun x : ι → ℝ ↦ x j) P := by
    have h1 : S_compl = (fun y : s → ℝ ↦ ∑ i : s, y i) ∘ (fun x (i : s) ↦ x i) := by
      ext x; dsimp only [S_compl, Function.comp_apply, s]; exact (Finset.sum_attach s x).symm
    have h2_eq : (fun x : ι → ℝ ↦ x j) =
        (fun y : r → ℝ ↦ y ⟨j, Finset.mem_singleton_self j⟩) ∘ (fun x (i : r) ↦ x i) := by rfl
    rw [h1, h2_eq]
    exact hind_sr.comp (by fun_prop) (by fun_prop)
  let ν : Measure ℝ := P.map S_compl
  have hScompl_meas : Measurable S_compl := by fun_prop
  have : IsProbabilityMeasure ν :=
    ⟨by dsimp only [ν]; rw [Measure.map_apply hScompl_meas MeasurableSet.univ]; simp [P]⟩
  have hmap_prod : P.map (fun x ↦ (S_compl x, x j)) = ν.prod (μ j) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hScompl_meas.aemeasurable
      (measurable_pi_apply j).aemeasurable).mp hind_j,
      (MeasureTheory.measurePreserving_eval μ j).map_eq]
  let Φ : ℝ × ℝ → ℝ := fun p ↦ p.2 * f (p.1 + p.2)
  have hΦ_cont : Continuous Φ := continuous_snd.mul (hf_c1.continuous.comp continuous_add)
  have hΦ_int : Integrable Φ (ν.prod (μ j)) := by
    refine (((h2 j).integrable one_le_two).norm.comp_snd ν).mono' hΦ_cont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Φ, Function.comp_apply]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hf_bdd (p.1 + p.2)) (abs_nonneg _)).trans_eq (mul_one _)
  have hstep1 : (∫ x, x j * f (S x) ∂P) = ∫ u, (∫ y, y * f (u + y) ∂μ j) ∂ν := by
    have hS_split : ∀ x : ι → ℝ, S x = S_compl x + x j := fun x ↦ by
      dsimp only [S, S_compl]; rw [add_comm]
      exact (Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)).symm
    have hlhs : (∫ x, x j * f (S x) ∂P) = ∫ p, Φ p ∂(P.map (fun x ↦ (S_compl x, x j))) := by
      rw [integral_map (hScompl_meas.prodMk (measurable_pi_apply j)).aemeasurable
        (hmap_prod ▸ hΦ_int.aestronglyMeasurable)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [Φ]; rw [hS_split x]
    rw [hlhs, hmap_prod, integral_prod _ hΦ_int]
  have hstep2 : ∀ u : ℝ, (∫ y, y * f (u + y) ∂μ j) =
      ∫ t, deriv f (u + t) * tailKernel (μ j) t ∂volume := by
    intro u
    let gu : ℝ → ℝ := fun y ↦ f (u + y)
    have hgu_c1 : ContDiff ℝ 1 gu := hf_c1.comp (contDiff_const.add contDiff_id)
    have hdgu : ∀ t, deriv gu t = deriv f (u + t) := fun t ↦ by
      have hd : HasDerivAt gu (deriv f (u + t)) t :=
        (((hf_c1.differentiable_one (u + t)).hasDerivAt.scomp t
          ((hasDerivAt_id' t).const_add u)).congr_deriv (one_smul ℝ _)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      exact hd.deriv
    have hgu_bdd : ∀ t, |deriv gu t| ≤ 1 := fun t ↦ by rw [hdgu t]; exact hdf_bdd (u + t)
    have hibp := (integral_mul_eq_integral_deriv_mul_tailKernel (h2 j) (hmean j) hgu_c1 hgu_bdd).2
    simpa only [gu, hdgu] using hibp
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ deriv f (p.1 + p.2) * tailKernel (μ j) p.2
  have hK_int := (integrable_and_integral_tailKernel (h2 j) (hmean j)).1
  have hK_nn : ∀ t, 0 ≤ tailKernel (μ j) t :=
    tailKernel_nonneg ((h2 j).integrable one_le_two) (hmean j)
  have hΨ_meas : Measurable Ψ :=
    ((hf_c1.continuous_deriv le_rfl).comp continuous_add).measurable.mul
      ((measurable_tailKernel (μ j)).comp measurable_snd)
  have hΨ_int : Integrable Ψ (ν.prod volume) := by
    refine (hK_int.comp_snd ν).mono' hΨ_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp only [Ψ, Function.comp_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p.2)]
    exact (mul_le_mul_of_nonneg_right (hdf_bdd (p.1 + p.2)) (hK_nn p.2)).trans_eq (one_mul _)
  change (∫ x, x j * f (S x) ∂P) = ∫ t, (∫ x, deriv f (S_compl x + t) ∂P) * tailKernel (μ j) t
  rw [hstep1]
  simp_rw [hstep2]
  change (∫ u, (∫ t, Ψ (u, t) ∂volume) ∂ν) = _
  rw [← integral_prod _ hΨ_int, integral_prod_symm _ hΨ_int]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only [Ψ]
  rw [integral_mul_const]
  congr 1
  exact integral_map hScompl_meas.aemeasurable (f := fun a ↦ deriv f (a + t))
    ((hf_c1.continuous_deriv le_rfl).comp (continuous_id.add continuous_const)).aestronglyMeasurable

private lemma abs_integral_sub_deriv_mul_tailKernel_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {α : ℝ} (hα₂ : 2 ≤ α) (hα₃ : α ≤ 3)
    (hmean : ∀ j, ∫ x, x ∂μ j = 0) (hmom : ∀ j, MemLp id (ENNReal.ofReal α) (μ j))
    {h : ℝ → ℝ} (hh : LipschitzWith 1 h) (j : ι) :
    let P := Measure.pi μ
    let S_compl : (ι → ℝ) → ℝ := fun x ↦ ∑ i ∈ Finset.univ.erase j, x i
    |∫ t, (∫ x, (deriv (normalSteinSol h) (S_compl x + x j) -
        deriv (normalSteinSol h) (S_compl x + t)) ∂P) * tailKernel (μ j) t ∂volume| ≤
      4 * ∫ y, |y| ^ α ∂μ j := by
  intro P S_compl
  let f : ℝ → ℝ := normalSteinSol h
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_normalSteinSol_of_lipschitzWith hh
  have hdf_bdd : ∀ z, |deriv f z| ≤ 1 := fun z ↦ by
    simpa only [NNReal.coe_one] using abs_deriv_normalSteinSol_le_of_lipschitzWith hh z
  obtain ⟨h2, _, hα2_int⟩ := memLp_two_and_integrable_rpow_of_memLp_ofReal hα₂ (hmom j)
  have hK_nn : ∀ t, 0 ≤ tailKernel (μ j) t :=
    tailKernel_nonneg (h2.integrable one_le_two) (hmean j)
  obtain ⟨hK_int, hK_eq⟩ := integrable_and_integral_tailKernel h2 (hmean j)
  obtain ⟨htK_int, htK_eq⟩ := integrable_and_integral_abs_rpow_mul_tailKernel hα₂ (hmean j) (hmom j)
  have hpt_bound : ∀ t : ℝ,
      |(∫ x, (deriv f (S_compl x + x j) - deriv f (S_compl x + t)) ∂P) * tailKernel (μ j) t| ≤
        2 * (|t| ^ (α - 2) * tailKernel (μ j) t) +
          (2 * ∫ y, |y| ^ (α - 2) ∂μ j) * tailKernel (μ j) t := by
    intro t; rw [abs_mul, abs_of_nonneg (hK_nn t)]
    have hx_int : Integrable (fun x ↦ |deriv f (S_compl x + x j) - deriv f (S_compl x + t)|) P :=
      Integrable.of_bound (((hf_c1.continuous_deriv le_rfl).comp (by fun_prop)).sub
        ((hf_c1.continuous_deriv le_rfl).comp (by fun_prop))).abs.aestronglyMeasurable 2
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          linarith [abs_sub (deriv f (S_compl x + x j)) (deriv f (S_compl x + t)),
            hdf_bdd (S_compl x + x j), hdf_bdd (S_compl x + t)])
    have hmap_eval : P.map (fun x : ι → ℝ ↦ x j) = μ j :=
      (MeasureTheory.measurePreserving_eval μ j).map_eq
    have heval_meas : AEMeasurable (fun x : ι → ℝ ↦ x j) P := (measurable_pi_apply j).aemeasurable
    have hm_α2 : AEStronglyMeasurable (fun y : ℝ ↦ |y| ^ (α - 2)) (P.map (fun x : ι → ℝ ↦ x j)) :=
      ((measurable_id.norm).pow_const (α - 2)).aestronglyMeasurable
    have hcoord_α2 : Integrable (fun x : ι → ℝ ↦ |x j| ^ (α - 2)) P :=
      (integrable_map_measure hm_α2 heval_meas).mp (hmap_eval.symm ▸ hα2_int)
    have hcoord_α2_eq : (∫ x : ι → ℝ, |x j| ^ (α - 2) ∂P) = ∫ y, |y| ^ (α - 2) ∂μ j := by
      rw [← hmap_eval, integral_map heval_meas hm_α2]
    have hinner : |∫ x, (deriv f (S_compl x + x j) - deriv f (S_compl x + t)) ∂P| ≤
        2 * |t| ^ (α - 2) + 2 * ∫ y, |y| ^ (α - 2) ∂μ j := by
      calc |∫ x, (deriv f (S_compl x + x j) - deriv f (S_compl x + t)) ∂P|
          ≤ ∫ x, |deriv f (S_compl x + x j) - deriv f (S_compl x + t)| ∂P :=
              abs_integral_le_integral_abs P _
        _ ≤ ∫ x : ι → ℝ, (2 * |t| ^ (α - 2) + 2 * |x j| ^ (α - 2)) ∂P := by
              refine integral_mono hx_int ((integrable_const _).add (hcoord_α2.const_mul 2))
                fun x ↦ ?_
              have hm1 := abs_deriv_normalSteinSol_sub_le_two_mul_rpow hh hα₂ hα₃
                (S_compl x + t) (S_compl x + x j)
              rw [add_sub_add_left_eq_sub, abs_sub_comm (x j) t] at hm1
              change |deriv f (S_compl x + x j) - deriv f (S_compl x + t)| ≤
                2 * |t - x j| ^ (α - 2) at hm1
              linarith [abs_sub_rpow_le_add (t := t) (x := x j) (sub_nonneg.mpr hα₂) (by linarith)]
        _ = 2 * |t| ^ (α - 2) + 2 * ∫ y, |y| ^ (α - 2) ∂μ j := by
              rw [integral_add (integrable_const _) (hcoord_α2.const_mul 2), integral_const,
                integral_const_mul, hcoord_α2_eq]; simp [P]
    exact (mul_le_mul_of_nonneg_right hinner (hK_nn t)).trans_eq (by ring)
  have hInt_lhs : Integrable
      (fun t ↦ |(∫ x, (deriv f (S_compl x + x j) - deriv f (S_compl x + t)) ∂P) *
        tailKernel (μ j) t|) volume := by
    have hm2 : Measurable (fun t ↦ ∫ x, deriv f (S_compl x + t) ∂P) :=
      ((hf_c1.continuous_deriv le_rfl).comp
        ((by fun_prop : Continuous S_compl).comp continuous_snd |>.add
          continuous_fst)).measurable.stronglyMeasurable.integral_prod_right'.measurable
    have hm_all : Measurable
        (fun t ↦ (∫ x, (deriv f (S_compl x + x j) - deriv f (S_compl x + t)) ∂P) *
          tailKernel (μ j) t) := by
      have heq : ∀ t, (∫ x, (deriv f (S_compl x + x j) - deriv f (S_compl x + t)) ∂P) =
          (∫ x, deriv f (S_compl x + x j) ∂P) - ∫ x, deriv f (S_compl x + t) ∂P := fun t ↦
        integral_sub
          (Integrable.of_bound
            ((hf_c1.continuous_deriv le_rfl).comp (by fun_prop)).aestronglyMeasurable 1
            (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hdf_bdd (S_compl x + x j)))
          (Integrable.of_bound
            ((hf_c1.continuous_deriv le_rfl).comp (by fun_prop)).aestronglyMeasurable 1
            (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hdf_bdd (S_compl x + t)))
      simp_rw [heq]
      exact (measurable_const.sub hm2).mul (measurable_tailKernel (μ j))
    refine ((htK_int.const_mul 2).add
      (hK_int.const_mul (2 * ∫ y, |y| ^ (α - 2) ∂μ j))).mono'
      hm_all.norm.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_abs]; exact hpt_bound t
  have hint_bound :=
    calc |∫ t, (∫ x, (deriv f (S_compl x + x j) - deriv f (S_compl x + t)) ∂P) *
            tailKernel (μ j) t ∂volume|
        ≤ ∫ t, |(∫ x, (deriv f (S_compl x + x j) - deriv f (S_compl x + t)) ∂P) *
            tailKernel (μ j) t| ∂volume := abs_integral_le_integral_abs volume _
      _ ≤ ∫ t, (2 * (|t| ^ (α - 2) * tailKernel (μ j) t) +
            (2 * ∫ y, |y| ^ (α - 2) ∂μ j) * tailKernel (μ j) t) ∂volume :=
            integral_mono hInt_lhs ((htK_int.const_mul 2).add (hK_int.const_mul _)) hpt_bound
      _ = 2 * ((α - 1)⁻¹ * ∫ y, |y| ^ α ∂μ j) +
            2 * ((∫ y, y ^ 2 ∂μ j) * ∫ y, |y| ^ (α - 2) ∂μ j) := by
            rw [integral_add (htK_int.const_mul 2) (hK_int.const_mul _),
              integral_const_mul, integral_const_mul, htK_eq, hK_eq]; ring
  have hα_nn : 0 ≤ ∫ y, |y| ^ α ∂μ j := integral_nonneg fun y ↦ rpow_nonneg (abs_nonneg y) α
  have hterm1 : (α - 1)⁻¹ * (∫ y, |y| ^ α ∂μ j) ≤ ∫ y, |y| ^ α ∂μ j :=
    (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith)) hα_nn).trans_eq (one_mul _)
  linarith [mul_integral_rpow_sub_two_le_integral_rpow hα₂ (hmom j)]

private lemma abs_integral_lipschitz_sum_pi_sub_gaussianReal_le {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {α : ℝ} (hα₂ : 2 ≤ α) (hα₃ : α ≤ 3)
    (hmean : ∀ j, ∫ x, x ∂μ j = 0) (hmom : ∀ j, MemLp id (ENNReal.ofReal α) (μ j))
    (hvar : ∑ j, ∫ x, x ^ 2 ∂μ j = 1) {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    |(∫ x : ι → ℝ, h (∑ j, x j) ∂Measure.pi μ) - ∫ z, h z ∂gaussianReal 0 1| ≤
      4 * ∑ j, ∫ x, |x| ^ α ∂μ j := by
  classical
  let P : Measure (ι → ℝ) := Measure.pi μ
  let S : (ι → ℝ) → ℝ := fun x ↦ ∑ i, x i
  let S_compl : ι → (ι → ℝ) → ℝ := fun j x ↦ ∑ i ∈ Finset.univ.erase j, x i
  let f : ℝ → ℝ := normalSteinSol h
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_normalSteinSol_of_lipschitzWith hh
  have hf_bdd : ∀ z, |f z| ≤ 1 := fun z ↦ by
    simpa only [NNReal.coe_one] using abs_normalSteinSol_le_of_lipschitzWith hh z
  have hdf_bdd : ∀ z, |deriv f z| ≤ 1 := fun z ↦ by
    simpa only [NNReal.coe_one] using abs_deriv_normalSteinSol_le_of_lipschitzWith hh z
  have hf_ode : ∀ z, deriv f z - z * f z = h z - ∫ u, h u ∂gaussianReal 0 1 := fun z ↦
    normalSteinOp_normalSteinSol_of_lipschitzWith hh z
  have h2 : ∀ j, MemLp id 2 (μ j) := fun j ↦
    (memLp_two_and_integrable_rpow_of_memLp_ofReal hα₂ (hmom j)).1
  have hcoord_int : ∀ j, Integrable (fun x : ι → ℝ ↦ x j) P := fun j ↦
    ((h2 j).comp_measurePreserving (MeasureTheory.measurePreserving_eval μ j)).integrable one_le_two
  have hS_int : Integrable S P := integrable_finsetSum Finset.univ fun j _ ↦ hcoord_int j
  have hhS_int : Integrable (fun x ↦ h (S x)) P := by
    have hmeas_hS : AEStronglyMeasurable (fun x ↦ h (S x)) P :=
      (hh.continuous.comp (by fun_prop : Continuous S)).aestronglyMeasurable
    refine ((integrable_const |h 0|).add hS_int.norm).mono' hmeas_hS (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hd := hh.dist_le_mul (S x) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at hd
    linarith [abs_sub_abs_le_abs_sub (h (S x)) (h 0)]
  have hdfS_int : Integrable (fun x ↦ deriv f (S x)) P :=
    Integrable.of_bound ((hf_c1.continuous_deriv le_rfl).comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hdf_bdd (S x))
  have hxj_fS_int : ∀ j, Integrable (fun x : ι → ℝ ↦ x j * f (S x)) P := fun j ↦ by
    have hm_jf : AEStronglyMeasurable (fun x : ι → ℝ ↦ x j * f (S x)) P :=
      ((measurable_pi_apply j).mul
        (hf_c1.continuous.comp (by fun_prop : Continuous S)).measurable).aestronglyMeasurable
    exact (hcoord_int j).norm.mono' hm_jf (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hf_bdd (S x)) (abs_nonneg _)).trans_eq (mul_one _))
  have hSfS_int : Integrable (fun x ↦ S x * f (S x)) P := by
    rw [show (fun x ↦ S x * f (S x)) = fun x ↦ ∑ j, x j * f (S x) from
      funext fun x ↦ Finset.sum_mul _ _ _]
    exact integrable_finsetSum Finset.univ fun j _ ↦ hxj_fS_int j
  have hsum_K : ∑ j, (∫ t, tailKernel (μ j) t ∂volume) = 1 := by
    simp_rw [(integrable_and_integral_tailKernel (h2 _) (hmean _)).2]; exact hvar
  have hS_split : ∀ (j : ι) (x : ι → ℝ), S x = S_compl j x + x j := fun j x ↦ by
    dsimp only [S, S_compl]; rw [add_comm]
    exact (Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)).symm
  have hstein_diff : (∫ x, h (S x) ∂P) - ∫ z, h z ∂gaussianReal 0 1 =
      ∑ j, ∫ t, (∫ x, (deriv f (S_compl j x + x j) - deriv f (S_compl j x + t)) ∂P) *
        tailKernel (μ j) t ∂volume := by
    have h1 : (∫ x, h (S x) ∂P) - ∫ z, h z ∂gaussianReal 0 1 =
        (∫ x, deriv f (S x) ∂P) - ∑ j, ∫ x, x j * f (S x) ∂P := by
      calc (∫ x, h (S x) ∂P) - ∫ z, h z ∂gaussianReal 0 1
          = ∫ x, (h (S x) - ∫ z, h z ∂gaussianReal 0 1) ∂P := by
              rw [integral_sub hhS_int (integrable_const _), integral_const]; simp [P]
        _ = ∫ x, (deriv f (S x) - S x * f (S x)) ∂P :=
              integral_congr_ae (ae_of_all _ fun x ↦ (hf_ode (S x)).symm)
        _ = (∫ x, deriv f (S x) ∂P) - ∫ x, S x * f (S x) ∂P := integral_sub hdfS_int hSfS_int
        _ = (∫ x, deriv f (S x) ∂P) - ∑ j, ∫ x, x j * f (S x) ∂P := by
              congr 1
              rw [show (fun x ↦ S x * f (S x)) = fun x ↦ ∑ j, x j * f (S x) from
                funext fun x ↦ Finset.sum_mul _ _ _,
                integral_finsetSum Finset.univ fun j _ ↦ hxj_fS_int j]
    have h2_eq : (∫ x, deriv f (S x) ∂P) =
        ∑ j, ∫ t, (∫ x, deriv f (S_compl j x + x j) ∂P) * tailKernel (μ j) t ∂volume := by
      calc (∫ x, deriv f (S x) ∂P)
          = (∑ j, ∫ t, tailKernel (μ j) t ∂volume) * ∫ x, deriv f (S x) ∂P := by
              rw [hsum_K, one_mul]
        _ = ∑ j, (∫ x, deriv f (S x) ∂P) * ∫ t, tailKernel (μ j) t ∂volume := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        _ = ∑ j, ∫ t, (∫ x, deriv f (S_compl j x + x j) ∂P) * tailKernel (μ j) t ∂volume := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_; simp_rw [← hS_split j, integral_const_mul]
    rw [h1, h2_eq]
    have hibp_all : ∀ j : ι, (∫ x, x j * f (S x) ∂P) =
        ∫ t, (∫ x, deriv f (S_compl j x + t) ∂P) * tailKernel (μ j) t ∂volume := fun j ↦
      integral_coord_mul_normalSteinSol_sum_pi μ h2 hmean hh j
    simp_rw [hibp_all, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hK_int := (integrable_and_integral_tailKernel (h2 j) (hmean j)).1
    have hK_nn : ∀ t, 0 ≤ tailKernel (μ j) t :=
      tailKernel_nonneg ((h2 j).integrable one_le_two) (hmean j)
    have hi1 : Integrable (fun t ↦ (∫ x, deriv f (S_compl j x + x j) ∂P) *
        tailKernel (μ j) t) volume := hK_int.const_mul _
    have hi2 : Integrable (fun t ↦ (∫ x, deriv f (S_compl j x + t) ∂P) *
        tailKernel (μ j) t) volume := by
      have hm : Measurable (fun t ↦ ∫ x, deriv f (S_compl j x + t) ∂P) :=
        ((hf_c1.continuous_deriv le_rfl).comp
          ((by fun_prop : Continuous (S_compl j)).comp continuous_snd |>.add
            continuous_fst)).measurable.stronglyMeasurable.integral_prod_right'.measurable
      refine hK_int.mono' (hm.mul (measurable_tailKernel (μ j))).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn t)]
      have hb : |∫ x, deriv f (S_compl j x + t) ∂P| ≤ 1 := by
        have hb' := norm_integral_le_of_norm_le_const (μ := P)
          (f := fun x ↦ deriv f (S_compl j x + t)) (C := 1)
          (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hdf_bdd (S_compl j x + t))
        simpa [Real.norm_eq_abs, P] using hb'
      exact (mul_le_mul_of_nonneg_right hb (hK_nn t)).trans_eq (one_mul _)
    change (∫ t, (∫ x, deriv f (S_compl j x + x j) ∂P) * tailKernel (μ j) t) -
        (∫ t, (∫ x, deriv f (S_compl j x + t) ∂P) * tailKernel (μ j) t) = _
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [← sub_mul]; congr 1
    have hx2 : Integrable (fun x ↦ deriv f (S_compl j x + t)) P :=
      Integrable.of_bound
        ((hf_c1.continuous_deriv le_rfl).comp (by fun_prop)).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hdf_bdd (S_compl j x + t))
    have hx1 : Integrable (fun x ↦ deriv f (S_compl j x + x j)) P := by
      simpa only [← hS_split j] using hdfS_int
    exact (integral_sub hx1 hx2).symm
  rw [hstein_diff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    abs_integral_sub_deriv_mul_tailKernel_le μ hα₂ hα₃ hmean hmom hh j

/-- **Quantitative Normal Approximation for Independent Centered Sums**:
for a finite family `(B j)_{j : ι}` of mutually independent centered random variables on `(Ω, P)`
with finite moment of order `α ∈ [2, 3]` and unit total variance `∑ j, ∫ ω, (B j ω) ^ 2 ∂P = 1`,
every `1`-Lipschitz function `h : ℝ → ℝ` satisfies
`|(∫ ω, h (∑ j, B j ω) ∂P) - ∫ z, h z ∂gaussianReal 0 1| ≤ 4 * ∑ j, ∫ ω, |B j ω| ^ α ∂P`. -/
theorem abs_integral_lipschitz_sum_sub_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → Ω → ℝ} {α : ℝ} (hα₂ : 2 ≤ α) (hα₃ : α ≤ 3)
    (hindep : iIndepFun B P) (hmean : ∀ j, ∫ ω, B j ω ∂P = 0)
    (hmom : ∀ j, MemLp (B j) (ENNReal.ofReal α) P)
    (hvar : ∑ j, ∫ ω, (B j ω) ^ 2 ∂P = 1)
    {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    |(∫ ω, h (∑ j, B j ω) ∂P) - ∫ z, h z ∂gaussianReal 0 1| ≤
      4 * ∑ j, ∫ ω, |B j ω| ^ α ∂P := by
  have hmeas : ∀ j, AEMeasurable (B j) P := fun j ↦ (hmom j).aestronglyMeasurable.aemeasurable
  let μ : ι → Measure ℝ := fun j ↦ P.map (B j)
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦
    ⟨by dsimp only [μ]; rw [Measure.map_apply_of_aemeasurable (hmeas j) MeasurableSet.univ]; simp⟩
  have hpi : P.map (fun ω j ↦ B j ω) = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hindep
  have hμ_mean : ∀ j, ∫ x, x ∂μ j = 0 := fun j ↦ by
    dsimp only [μ]; rw [integral_map (f := fun x : ℝ ↦ x) (hmeas j) aestronglyMeasurable_id]
    exact hmean j
  have hμ_mom : ∀ j, MemLp id (ENNReal.ofReal α) (μ j) := fun j ↦ by
    dsimp only [μ]; rw [memLp_map_measure_iff aestronglyMeasurable_id (hmeas j)]; exact hmom j
  have hμ_var : ∑ j, ∫ x, x ^ 2 ∂μ j = 1 := by
    rw [← hvar]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [μ]; rw [integral_map (f := fun x : ℝ ↦ x ^ 2) (hmeas j) (by fun_prop)]
  have hsum_eq : (∫ ω, h (∑ j, B j ω) ∂P) = ∫ x : ι → ℝ, h (∑ j, x j) ∂Measure.pi μ := by
    rw [← hpi, integral_map (f := fun x : ι → ℝ ↦ h (∑ j, x j)) (aemeasurable_pi_iff.mpr hmeas)
      (hh.continuous.comp (by fun_prop)).aestronglyMeasurable]
  rw [hsum_eq]
  refine (abs_integral_lipschitz_sum_pi_sub_gaussianReal_le μ hα₂ hα₃ hμ_mean hμ_mom hμ_var
    hh).trans_eq ?_
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [μ]
  rw [integral_map (f := fun x : ℝ ↦ |x| ^ α) (hmeas j)
    ((measurable_id.norm).pow_const α).aestronglyMeasurable]

/-- **Quantitative Normal Approximation for Independent Centered Sequences**:
for a sequence `(B j)_{j : ℕ}` of mutually independent centered random variables on `(Ω, P)` with
finite moment of order `α ∈ [2, 3]`, `∑ j ∈ Finset.range n, ∫ ω, (B j ω) ^ 2 ∂P = 1`, and a
standard Gaussian random variable `N` on `(Ω, P)`, every `1`-Lipschitz function `h : ℝ → ℝ`
satisfies
`|(∫ ω, h (∑ j ∈ Finset.range n, B j ω) ∂P) - ∫ ω, h (N ω) ∂P| ≤
  4 * ∑ j ∈ Finset.range n, ∫ ω, |B j ω| ^ α ∂P`. -/
theorem abs_integral_lipschitz_sum_range_sub_gaussian_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℕ → Ω → ℝ} {N : Ω → ℝ} {α : ℝ} (hα₂ : 2 ≤ α) (hα₃ : α ≤ 3) (n : ℕ)
    (hindep : iIndepFun B P) (hmean : ∀ j, ∫ ω, B j ω ∂P = 0)
    (hmom : ∀ j, MemLp (B j) (ENNReal.ofReal α) P)
    (hvar : ∑ j ∈ Finset.range n, ∫ ω, (B j ω) ^ 2 ∂P = 1)
    (hN : HasLaw N (gaussianReal 0 1) P)
    {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    |(∫ ω, h (∑ j ∈ Finset.range n, B j ω) ∂P) - ∫ ω, h (N ω) ∂P| ≤
      4 * ∑ j ∈ Finset.range n, ∫ ω, |B j ω| ^ α ∂P := by
  let B' : Fin n → Ω → ℝ := fun j ↦ B j.val
  have hvar' : ∑ j : Fin n, ∫ ω, (B' j ω) ^ 2 ∂P = 1 := by
    dsimp only [B']; rwa [Fin.sum_univ_eq_sum_range (fun j ↦ ∫ ω, (B j ω) ^ 2 ∂P) n]
  have hN_eq : (∫ ω, h (N ω) ∂P) = ∫ z, h z ∂gaussianReal 0 1 := by
    rw [← hN.map_eq, integral_map hN.aemeasurable hh.continuous.aestronglyMeasurable]
  have hsum_eq : (∫ ω, h (∑ j ∈ Finset.range n, B j ω) ∂P) = ∫ ω, h (∑ j : Fin n, B' j ω) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦
      congrArg h (Fin.sum_univ_eq_sum_range (fun j ↦ B j ω) n).symm)
  rw [hsum_eq, hN_eq, ← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ ω, |B j ω| ^ α ∂P) n]
  exact abs_integral_lipschitz_sum_sub_gaussianReal_le hα₂ hα₃ (hindep.precomp Fin.val_injective)
    (fun j ↦ hmean j.val) (fun j ↦ hmom j.val) hvar' hh

end MainTheorem

/-! ### `1`-Wasserstein Reformulation -/

section WassersteinBound

private lemma hasFiniteMoment_one_of_integrable_abs {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : Integrable (fun x : ℝ ↦ |x|) μ) : TauCeti.HasFiniteMoment 1 μ := by
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
    measurable_edist_right.aestronglyMeasurable]
  exact (memLp_congr_eNorm (by fun_prop) measurable_edist_right.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simp [eDist_eq_eNorm_sub])).mp (memLp_one_iff_integrable.mpr h)

/-- **`1`-Wasserstein Normal Approximation for Independent Centered Sums**:
under the hypotheses of `abs_integral_lipschitz_sum_sub_gaussianReal_le`, the law of `∑ j, B j ω`
under `P` lies within `1`-Wasserstein distance `4 * ∑ j, ∫ ω, |B j ω| ^ α ∂P` of
`gaussianReal 0 1`. -/
theorem wassersteinEDist_one_map_sum_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → Ω → ℝ} {α : ℝ} (hα₂ : 2 ≤ α) (hα₃ : α ≤ 3)
    (hindep : iIndepFun B P) (hmean : ∀ j, ∫ ω, B j ω ∂P = 0)
    (hmom : ∀ j, MemLp (B j) (ENNReal.ofReal α) P)
    (hvar : ∑ j, ∫ ω, (B j ω) ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ ∑ j, B j ω)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (4 * ∑ j, ∫ ω, |B j ω| ^ α ∂P) := by
  let S : Ω → ℝ := fun ω ↦ ∑ j, B j ω
  have hmeas : ∀ j, AEMeasurable (B j) P := fun j ↦ (hmom j).aestronglyMeasurable.aemeasurable
  have hS_meas : AEMeasurable S P :=
    (Finset.aemeasurable_sum Finset.univ fun j _ ↦ hmeas j).congr
      (ae_of_all _ fun ω ↦ by simp [S])
  have : IsProbabilityMeasure (P.map S) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hS_meas MeasurableSet.univ]; simp⟩
  have h1_B : ∀ j, Integrable (B j) P := fun j ↦ by
    have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact ((hmom j).mono_exponent hexp).integrable le_rfl
  have hS_int : Integrable (fun x : ℝ ↦ |x|) (P.map S) := by
    rw [integrable_map_measure (by fun_prop) hS_meas]
    exact (integrable_finsetSum Finset.univ fun j _ ↦ h1_B j).norm
  have hμ1 := hasFiniteMoment_one_of_integrable_abs hS_int
  have hγ1 := hasFiniteMoment_one_of_integrable_abs
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  rw [TauCeti.wassersteinEDist_one_eq_iSup hμ1 hγ1]
  refine iSup₂_le fun h hh ↦ ENNReal.ofReal_le_ofReal ?_
  rw [integral_map hS_meas hh.continuous.aestronglyMeasurable]
  exact (le_abs_self _).trans
    (abs_integral_lipschitz_sum_sub_gaussianReal_le hα₂ hα₃ hindep hmean hmom hvar hh)

/-- **`1`-Wasserstein Normal Approximation for Independent Centered Sequences**:
for a sequence `(B j)_{j : ℕ}` of mutually independent centered random variables on `(Ω, P)` with
finite moment of order `α ∈ [2, 3]` and `∑ j ∈ Finset.range n, ∫ ω, (B j ω) ^ 2 ∂P = 1`, the law
of `∑ j ∈ Finset.range n, B j ω` lies within `1`-Wasserstein distance
`4 * ∑ j ∈ Finset.range n, ∫ ω, |B j ω| ^ α ∂P` of `gaussianReal 0 1`. -/
theorem wassersteinEDist_one_map_sum_range_gaussianReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℕ → Ω → ℝ} {α : ℝ} (hα₂ : 2 ≤ α) (hα₃ : α ≤ 3) (n : ℕ)
    (hindep : iIndepFun B P) (hmean : ∀ j, ∫ ω, B j ω ∂P = 0)
    (hmom : ∀ j, MemLp (B j) (ENNReal.ofReal α) P)
    (hvar : ∑ j ∈ Finset.range n, ∫ ω, (B j ω) ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1
        (P.map (fun ω ↦ ∑ j ∈ Finset.range n, B j ω)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (4 * ∑ j ∈ Finset.range n, ∫ ω, |B j ω| ^ α ∂P) := by
  let B' : Fin n → Ω → ℝ := fun j ↦ B j.val
  have hfun_eq : (fun ω ↦ ∑ j ∈ Finset.range n, B j ω) = fun ω ↦ ∑ j : Fin n, B' j ω := by
    ext ω; exact (Fin.sum_univ_eq_sum_range (fun j ↦ B j ω) n).symm
  have hvar' : ∑ j : Fin n, ∫ ω, (B' j ω) ^ 2 ∂P = 1 := by
    dsimp only [B']
    rwa [Fin.sum_univ_eq_sum_range (fun j ↦ ∫ ω, (B j ω) ^ 2 ∂P) n]
  rw [hfun_eq, ← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ ω, |B j ω| ^ α ∂P) n]
  exact wassersteinEDist_one_map_sum_gaussianReal_le hα₂ hα₃ (hindep.precomp Fin.val_injective)
    (fun j ↦ hmean j.val) (fun j ↦ hmom j.val) hvar'

end WassersteinBound

/-! ### Weighted-Sum and Half-Normal `|·|` Expectation Corollaries -/

section WeightedCorollaries

/-- **Quantitative Normal Approximation for Normalized Weighted Sums**:
for mutually independent centered unit-variance random variables `(B j)_{j : ι}` on `(Ω, P)` with
finite moment of order `2 * β` (`β ∈ [1, 3 / 2]`), real weights `a : ι → ℝ` with
`0 < ∑ j, (a j) ^ 2`, and a `1`-Lipschitz function `h : ℝ → ℝ`,
`|(∫ ω, h ((∑ j, (a j) ^ 2) ^ (-(1 / 2 : ℝ)) * ∑ j, a j * B j ω) ∂P) - ∫ z, h z ∂gaussianReal 0 1|
  ≤ 4 * (∑ j, (a j) ^ 2) ^ (-β) * ∑ j, |a j| ^ (2 * β) * ∫ ω, |B j ω| ^ (2 * β) ∂P`. -/
theorem abs_integral_lipschitz_weighted_sum_sub_gaussianReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → Ω → ℝ} {a : ι → ℝ} {β : ℝ} (hβ₁ : 1 ≤ β) (hβ₂ : β ≤ 3 / 2)
    (hindep : iIndepFun B P) (hmean : ∀ j, ∫ ω, B j ω ∂P = 0)
    (hvar : ∀ j, ∫ ω, (B j ω) ^ 2 ∂P = 1)
    (hmom : ∀ j, MemLp (B j) (ENNReal.ofReal (2 * β)) P)
    (ha : 0 < ∑ j, (a j) ^ 2) {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    |(∫ ω, h ((∑ j, (a j) ^ 2) ^ (-(1 / 2 : ℝ)) * ∑ j, a j * B j ω) ∂P) -
        ∫ z, h z ∂gaussianReal 0 1| ≤
      4 * (∑ j, (a j) ^ 2) ^ (-β) * ∑ j, |a j| ^ (2 * β) * ∫ ω, |B j ω| ^ (2 * β) ∂P := by
  set S₂ : ℝ := ∑ j, (a j) ^ 2
  let c : ι → ℝ := fun j ↦ S₂ ^ (-(1 / 2 : ℝ)) * a j
  let B' : ι → Ω → ℝ := fun j ω ↦ c j * B j ω
  have hindep' : iIndepFun B' P :=
    hindep.comp (fun j x ↦ c j * x) (fun j ↦ measurable_const_mul (c j))
  have hmean' : ∀ j, ∫ ω, B' j ω ∂P = 0 := fun j ↦ by
    dsimp only [B']; rw [integral_const_mul, hmean j, mul_zero]
  have hmom' : ∀ j, MemLp (B' j) (ENNReal.ofReal (2 * β)) P := fun j ↦ (hmom j).const_mul (c j)
  have hc_sq : ∀ j, (c j) ^ 2 = S₂⁻¹ * (a j) ^ 2 := fun j ↦ by
    dsimp only [c]; rw [mul_pow, ← rpow_natCast (S₂ ^ (-(1 / 2 : ℝ))) 2, ← rpow_mul ha.le]
    norm_num [rpow_neg_one]
  have hvar' : ∑ j, ∫ ω, (B' j ω) ^ 2 ∂P = 1 := by
    have hterm : ∀ j, ∫ ω, (B' j ω) ^ 2 ∂P = S₂⁻¹ * (a j) ^ 2 := fun j ↦ by
      dsimp only [B']; simp_rw [mul_pow]; rw [integral_const_mul, hvar j, mul_one, hc_sq j]
    simp_rw [hterm, ← Finset.mul_sum]; exact inv_mul_cancel₀ ha.ne'
  have hsum_eq : ∀ ω, S₂ ^ (-(1 / 2 : ℝ)) * (∑ j, a j * B j ω) = ∑ j, B' j ω := fun ω ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [B', c]; ring
  simp_rw [hsum_eq]
  refine (abs_integral_lipschitz_sum_sub_gaussianReal_le (α := 2 * β) (by linarith) (by linarith)
    hindep' hmean' hmom' hvar' hh).trans_eq ?_
  have hs_pos : 0 < S₂ ^ (-(1 / 2 : ℝ)) := rpow_pos_of_pos ha _
  have hterm_α : ∀ j, ∫ ω, |B' j ω| ^ (2 * β) ∂P =
      S₂ ^ (-β) * (|a j| ^ (2 * β) * ∫ ω, |B j ω| ^ (2 * β) ∂P) := fun j ↦ by
    have hpt : (fun ω ↦ |B' j ω| ^ (2 * β)) =
        fun ω ↦ (S₂ ^ (-β) * |a j| ^ (2 * β)) * |B j ω| ^ (2 * β) := funext fun ω ↦ by
      dsimp only [B', c]
      rw [abs_mul, abs_mul, abs_of_pos hs_pos, mul_rpow (mul_nonneg hs_pos.le (abs_nonneg _))
        (abs_nonneg _), mul_rpow hs_pos.le (abs_nonneg _), ← rpow_mul ha.le,
        show -(1 / 2 : ℝ) * (2 * β) = -β by ring]
    rw [hpt, integral_const_mul, mul_assoc]
  simp_rw [hterm_α, ← Finset.mul_sum, mul_assoc]

/-- **Quantitative Half-Normal Expectation Bound for Weighted Sums**:
for mutually independent centered unit-variance random variables `(B j)_{j : ι}` on `(Ω, P)` with
finite moment of order `2 * β` (`β ∈ [1, 3 / 2]`) and real weights `a : ι → ℝ` with
`0 < ∑ j, (a j) ^ 2`,
`|(∫ ω, |∑ j, a j * B j ω| ∂P) - √(2 / π) * √(∑ j, (a j) ^ 2)| ≤
  4 * (∑ j, (a j) ^ 2) ^ (1 / 2 - β) * ∑ j, |a j| ^ (2 * β) * ∫ ω, |B j ω| ^ (2 * β) ∂P`. -/
theorem abs_integral_abs_weighted_sum_sub_sqrt_two_div_pi_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → Ω → ℝ} {a : ι → ℝ} {β : ℝ} (hβ₁ : 1 ≤ β) (hβ₂ : β ≤ 3 / 2)
    (hindep : iIndepFun B P) (hmean : ∀ j, ∫ ω, B j ω ∂P = 0)
    (hvar : ∀ j, ∫ ω, (B j ω) ^ 2 ∂P = 1)
    (hmom : ∀ j, MemLp (B j) (ENNReal.ofReal (2 * β)) P)
    (ha : 0 < ∑ j, (a j) ^ 2) :
    |(∫ ω, |∑ j, a j * B j ω| ∂P) -
        Real.sqrt (2 / Real.pi) * Real.sqrt (∑ j, (a j) ^ 2)| ≤
      4 * (∑ j, (a j) ^ 2) ^ ((1 : ℝ) / 2 - β) *
        ∑ j, |a j| ^ (2 * β) * ∫ ω, |B j ω| ^ (2 * β) ∂P := by
  set S₂ : ℝ := ∑ j, (a j) ^ 2
  have hh_abs : LipschitzWith 1 (fun x : ℝ ↦ |x|) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y
  have hmain := abs_integral_lipschitz_weighted_sum_sub_gaussianReal_le hβ₁ hβ₂ hindep hmean hvar
    hmom ha hh_abs
  have hs_pos : 0 < S₂ ^ (-(1 / 2 : ℝ)) := rpow_pos_of_pos ha _
  have hsqrt_pos : 0 < Real.sqrt S₂ := Real.sqrt_pos.mpr ha
  have hlhs_abs : (∫ ω, |S₂ ^ (-(1 / 2 : ℝ)) * ∑ j, a j * B j ω| ∂P) =
      S₂ ^ (-(1 / 2 : ℝ)) * ∫ ω, |∑ j, a j * B j ω| ∂P := by
    simp_rw [abs_mul, abs_of_pos hs_pos, integral_const_mul]
  have hgauss_abs : (∫ z, |z| ∂gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
    simpa using TauCeti.Probability.integral_abs_gaussianReal 1
  rw [hlhs_abs, hgauss_abs] at hmain
  have hmul := mul_le_mul_of_nonneg_left hmain hsqrt_pos.le
  have hcancel : Real.sqrt S₂ * S₂ ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← rpow_add ha]; norm_num
  have hlhs_eq : Real.sqrt S₂ *
      |S₂ ^ (-(1 / 2 : ℝ)) * (∫ ω, |∑ j, a j * B j ω| ∂P) - Real.sqrt (2 / Real.pi)| =
      |(∫ ω, |∑ j, a j * B j ω| ∂P) - Real.sqrt (2 / Real.pi) * Real.sqrt S₂| := by
    calc Real.sqrt S₂ *
          |S₂ ^ (-(1 / 2 : ℝ)) * (∫ ω, |∑ j, a j * B j ω| ∂P) - Real.sqrt (2 / Real.pi)|
        = |Real.sqrt S₂| *
            |S₂ ^ (-(1 / 2 : ℝ)) * (∫ ω, |∑ j, a j * B j ω| ∂P) - Real.sqrt (2 / Real.pi)| := by
            rw [abs_of_pos hsqrt_pos]
      _ = |Real.sqrt S₂ *
            (S₂ ^ (-(1 / 2 : ℝ)) * (∫ ω, |∑ j, a j * B j ω| ∂P) - Real.sqrt (2 / Real.pi))| :=
            (abs_mul _ _).symm
      _ = |(∫ ω, |∑ j, a j * B j ω| ∂P) - Real.sqrt (2 / Real.pi) * Real.sqrt S₂| := by
            rw [mul_sub, ← mul_assoc, hcancel, one_mul, mul_comm (Real.sqrt S₂)]
  have hrhs_eq : Real.sqrt S₂ *
      (4 * S₂ ^ (-β) * ∑ j, |a j| ^ (2 * β) * ∫ ω, |B j ω| ^ (2 * β) ∂P) =
      4 * S₂ ^ ((1 : ℝ) / 2 - β) * ∑ j, |a j| ^ (2 * β) * ∫ ω, |B j ω| ^ (2 * β) ∂P := by
    rw [Real.sqrt_eq_rpow, show S₂ ^ ((1 : ℝ) / 2) * (4 * S₂ ^ (-β) *
        ∑ j, |a j| ^ (2 * β) * ∫ ω, |B j ω| ^ (2 * β) ∂P) =
      4 * (S₂ ^ ((1 : ℝ) / 2) * S₂ ^ (-β)) *
        ∑ j, |a j| ^ (2 * β) * ∫ ω, |B j ω| ^ (2 * β) ∂P by ring, ← rpow_add ha, sub_eq_add_neg]
  rwa [hlhs_eq, hrhs_eq] at hmul

/-- **Multiplied Half-Normal Expectation Bound for Arbitrary Weights**:
for mutually independent centered unit-variance random variables `(B j)_{j : ι}` on `(Ω, P)` with
finite moment of order `2 * β` (`β ∈ [1, 3 / 2]`) and arbitrary real weights `a : ι → ℝ`
(including `∑ j, (a j) ^ 2 = 0`),
`(∑ j, (a j) ^ 2) ^ (β - 1 / 2) * |(∫ ω, |∑ j, a j * B j ω| ∂P) - √(2 / π) * √(∑ j, (a j) ^ 2)|
  ≤ 4 * ∑ j, |a j| ^ (2 * β) * ∫ ω, |B j ω| ^ (2 * β) ∂P`. -/
theorem mul_abs_integral_abs_weighted_sum_sub_sqrt_two_div_pi_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → Ω → ℝ} {a : ι → ℝ} {β : ℝ} (hβ₁ : 1 ≤ β) (hβ₂ : β ≤ 3 / 2)
    (hindep : iIndepFun B P) (hmean : ∀ j, ∫ ω, B j ω ∂P = 0)
    (hvar : ∀ j, ∫ ω, (B j ω) ^ 2 ∂P = 1)
    (hmom : ∀ j, MemLp (B j) (ENNReal.ofReal (2 * β)) P) :
    (∑ j, (a j) ^ 2) ^ (β - (1 : ℝ) / 2) *
        |(∫ ω, |∑ j, a j * B j ω| ∂P) -
          Real.sqrt (2 / Real.pi) * Real.sqrt (∑ j, (a j) ^ 2)| ≤
      4 * ∑ j, |a j| ^ (2 * β) * ∫ ω, |B j ω| ^ (2 * β) ∂P := by
  set S₂ : ℝ := ∑ j, (a j) ^ 2
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j)) with ha0 | ha_pos
  · have haj0 : ∀ j, a j = 0 := fun j ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (a i)).mp ha0.symm j
        (Finset.mem_univ j))
    dsimp only [S₂]; simp [haj0, zero_rpow (by positivity : 2 * β ≠ 0)]
  · have hbound := abs_integral_abs_weighted_sum_sub_sqrt_two_div_pi_le hβ₁ hβ₂ hindep hmean hvar
      hmom ha_pos
    refine (mul_le_mul_of_nonneg_left hbound (rpow_nonneg ha_pos.le (β - (1 : ℝ) / 2))).trans_eq ?_
    rw [show S₂ ^ (β - (1 : ℝ) / 2) *
        (4 * S₂ ^ ((1 : ℝ) / 2 - β) * ∑ j, |a j| ^ (2 * β) * ∫ ω, |B j ω| ^ (2 * β) ∂P) =
        4 * (S₂ ^ (β - (1 : ℝ) / 2) * S₂ ^ ((1 : ℝ) / 2 - β)) *
          ∑ j, |a j| ^ (2 * β) * ∫ ω, |B j ω| ^ (2 * β) ∂P by ring,
      ← rpow_add ha_pos, show β - (1 : ℝ) / 2 + ((1 : ℝ) / 2 - β) = 0 by ring, rpow_zero, mul_one]

end WeightedCorollaries

end Papers.arxiv_2502_06711
