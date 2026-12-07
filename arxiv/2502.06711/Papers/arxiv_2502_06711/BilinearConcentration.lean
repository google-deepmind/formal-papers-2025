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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.MomentEfronStein
import PaperLib.Probability.Moments.Rosenthal
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Moment Concentration for Bilinear Matrix-Vector Sums

This module establishes moment concentration inequalities of order `2 * α` (`α ≥ 1`) for sums of
powers of absolute linear combinations of independent random variables:

1. For general (not necessarily centered) mutually independent random variables `(B_{jk})` with
   finite moment of order `2 * α` and real coefficients `(a_{jk})`, the `2 * α` central moment of
   `X = ∑ k, |∑ j, a_{jk} * B_{jk}|` is bounded with explicit constant `(84 * α) ^ α` by
   `E[(∑ j, ∑ k, a_{jk}^2 * (B_{jk} - E[B_{jk}])^2)^α]`.
2. For every `α ≥ 1` and `γ ≥ 2`, there exists a universal constant `C ≥ 0` depending only on `α`
   and `γ` such that for mutually independent centered random variables `(B_{jk})` with finite
   moment of order `2 * α * γ`, the `2 * α` central moment of
   `X = ∑ k, |∑ j, a_{jk} * B_{jk}| ^ γ` is bounded by
   `C * m ^ (α * γ - 1) * n ^ (α - 1)` times
   `∑ j, ∑ k, |a_{jk}| ^ (2 * α * γ) * E[|B_{jk}| ^ (2 * α * γ)]`.

Both finite-index (`Fin m` and `Fin n`) and sequence (`Finset.range m` and `Finset.range n`)
formulations are provided in Lean under standard Lean axioms.

## Main declarations

* `integral_abs_sum_abs_linear_sub_mean_rpow_le`: explicit `(84 * α) ^ α` moment
  concentration bound for `∑ k : Fin n, |∑ j : Fin m, a j k * B j k ω|`.
* `integral_abs_sum_range_abs_linear_sub_mean_rpow_le`: sequence formulation over
  `Finset.range n` and `Finset.range m`.
* `exists_const_concentration_sum_rpow`: `2 * α` central moment concentration for
  `∑ k : Fin n, |∑ j : Fin m, a j k * B j k ω| ^ γ` (`α ≥ 1`, `γ ≥ 2`).
* `exists_const_concentration_sum_range_rpow`: sequence formulation over
  `Finset.range n` and `Finset.range m`.

## Source correspondence

* `matrix_norms.tex`:
  - `\label{l.concentration}`:
    `integral_abs_sum_abs_linear_sub_mean_rpow_le`,
    `integral_abs_sum_range_abs_linear_sub_mean_rpow_le`.
  - `\label{l.concentration.2}`:
    `exists_const_concentration_sum_rpow`,
    `exists_const_concentration_sum_range_rpow`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_06711

/-! ### 1. Scalar Power, Jensen, and `L^p` Helpers -/

section Helpers

private lemma measurable_abs_comp {α : Type*} [MeasurableSpace α] {g : α → ℝ}
    (hg : Measurable g) : Measurable (fun x ↦ |g x|) :=
  continuous_abs.measurable.comp hg

private lemma memLp_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0∞} {u : Ω → ℝ} (hu : MemLp u q μ) :
    MemLp (fun ω ↦ |u ω|) q μ :=
  hu.norm.ae_eq (ae_of_all _ fun ω ↦ Real.norm_eq_abs (u ω))

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hmp : MeasurePreserving φ μ ν) {g : β → ℝ} (hg : Measurable g) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)]

private lemma integrable_of_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hmp : MeasurePreserving φ μ ν) {g : β → ℝ} (hg : Measurable g)
    (hcomp : Integrable (fun x ↦ g (φ x)) μ) : Integrable g ν := by
  rw [← hmp.map_eq]
  exact (integrable_map_measure (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)
    hmp.measurable.aemeasurable).mpr hcomp

private lemma integral_add_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ} (h1 : Integrable f₁ μ) (h2 : Integrable f₂ μ)
    (h3 : Integrable f₃ μ) (h4 : Integrable f₄ μ) :
    ∫ x, (f₁ x + f₂ x + f₃ x + f₄ x) ∂μ =
      ∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ + ∫ x, f₃ x ∂μ + ∫ x, f₄ x ∂μ := by
  have h12 : Integrable (fun x ↦ f₁ x + f₂ x) μ := h1.add h2
  have h123 : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x) μ := h12.add h3
  calc ∫ x, (f₁ x + f₂ x + f₃ x + f₄ x) ∂μ
      = ∫ x, ((f₁ x + f₂ x + f₃ x) + f₄ x) ∂μ := by rfl
    _ = ∫ x, (f₁ x + f₂ x + f₃ x) ∂μ + ∫ x, f₄ x ∂μ := integral_add h123 h4
    _ = (∫ x, (f₁ x + f₂ x) ∂μ + ∫ x, f₃ x ∂μ) + ∫ x, f₄ x ∂μ := by
        rw [show (∫ x, (f₁ x + f₂ x + f₃ x) ∂μ) = ∫ x, ((f₁ x + f₂ x) + f₃ x) ∂μ from rfl,
          integral_add h12 h3]
    _ = ∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ + ∫ x, f₃ x ∂μ + ∫ x, f₄ x ∂μ := by
        rw [integral_add h1 h2]

private lemma integrable_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) {f : Ω → ℝ} (hf0 : 0 ≤ᵐ[μ] f)
    (hfp : MemLp f (ENNReal.ofReal p) μ) : Integrable (fun ω ↦ (f ω) ^ p) μ := by
  have hnorm := hfp.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hnorm
  exact hnorm.congr (hf0.mono fun ω hω ↦ by simp [Real.norm_of_nonneg hω])

private lemma memLp_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {u : Ω → ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (hus : MemLp u (ENNReal.ofReal s) μ) :
    MemLp (fun x ↦ (u x) ^ r) (ENNReal.ofReal (s / r)) μ := by
  have hne0 : ENNReal.ofReal (s / r) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (div_pos hs hr)
  have hsm : AEStronglyMeasurable (fun x ↦ (u x) ^ r) μ :=
    (hus.aestronglyMeasurable.aemeasurable.pow_const r).aestronglyMeasurable
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hne0 ENNReal.ofReal_ne_top hsm,
    ENNReal.toReal_ofReal (div_pos hs hr).le]
  have hEq : (fun x ↦ ‖(u x) ^ r‖ₑ ^ (s / r)) = fun x ↦ ‖u x‖ₑ ^ s := by
    ext x
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (hu0 x) r), Real.eNorm_eq_ofReal (hu0 x),
      ← ENNReal.ofReal_rpow_of_nonneg (hu0 x) hr.le, ← ENNReal.rpow_mul,
      mul_div_cancel₀ _ hr.ne']
  rw [hEq]
  have h := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_ne_zero_iff.mpr hs)
    ENNReal.ofReal_ne_top hus.aestronglyMeasurable).mp hus.eLpNorm_lt_top
  rwa [ENNReal.toReal_ofReal hs.le] at h

private lemma rpow_integral_le_integral_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) {f : Ω → ℝ} (hf0 : 0 ≤ᵐ[μ] f)
    (hfi : Integrable f μ) (hfpi : Integrable (fun ω ↦ (f ω) ^ p) μ) :
    (∫ ω, f ω ∂μ) ^ p ≤ ∫ ω, (f ω) ^ p ∂μ :=
  (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const (by linarith)).continuousOn
    isClosed_Ici hf0 hfi hfpi

private lemma abs_rpow_eq_max_rpow_add_max_neg_rpow {q : ℝ} (hq : 0 < q) (u : ℝ) :
    |u| ^ q = (max u 0) ^ q + (max (-u) 0) ^ q := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, max_eq_left hu, max_eq_right (neg_nonpos.mpr hu),
      Real.zero_rpow hq.ne', add_zero]
  · rw [abs_of_nonpos hu, max_eq_right hu, max_eq_left (neg_nonneg.mpr hu),
      Real.zero_rpow hq.ne', zero_add]

private lemma add_rpow_le_two_rpow_mul {p u v : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ p ≤ 2 ^ (p - 1) * (u ^ p + v ^ p) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin 2)) hp
    (f := ![u, v]) (fun i _ ↦ by fin_cases i <;> assumption)
  simpa [Fin.sum_univ_two] using h

private lemma add_four_rpow_le {p t₁ t₂ t₃ t₄ : ℝ} (hp : 1 ≤ p)
    (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) (h3 : 0 ≤ t₃) (h4 : 0 ≤ t₄) :
    (t₁ + t₂ + t₃ + t₄) ^ p ≤ 4 ^ (p - 1) * (t₁ ^ p + t₂ ^ p + t₃ ^ p + t₄ ^ p) := by
  have step1 := add_rpow_le_two_rpow_mul hp (add_nonneg h1 h2) (add_nonneg h3 h4)
  have step2 := add_rpow_le_two_rpow_mul hp h1 h2
  have step3 := add_rpow_le_two_rpow_mul hp h3 h4
  have h24 : (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1) = 4 ^ (p - 1) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  calc (t₁ + t₂ + t₃ + t₄) ^ p = ((t₁ + t₂) + (t₃ + t₄)) ^ p := by ring_nf
    _ ≤ 2 ^ (p - 1) * ((t₁ + t₂) ^ p + (t₃ + t₄) ^ p) := step1
    _ ≤ 2 ^ (p - 1) * (2 ^ (p - 1) * (t₁ ^ p + t₂ ^ p) + 2 ^ (p - 1) * (t₃ ^ p + t₄ ^ p)) :=
        mul_le_mul_of_nonneg_left (add_le_add step2 step3) (by positivity)
    _ = (2 ^ (p - 1) * 2 ^ (p - 1)) * (t₁ ^ p + t₂ ^ p + t₃ ^ p + t₄ ^ p) := by ring
    _ = 4 ^ (p - 1) * (t₁ ^ p + t₂ ^ p + t₃ ^ p + t₄ ^ p) := by rw [h24]

private lemma rpow_sub_rpow_le_of_le {γ v w : ℝ} (hγ : 1 < γ) (hv : 0 ≤ v) (hvw : v ≤ w) :
    w ^ γ - v ^ γ ≤ γ * w ^ (γ - 1) * (w - v) := by
  rcases eq_or_lt_of_le hvw with rfl | hlt
  · simp
  · obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ γ)
      (fun t ↦ γ * t ^ (γ - 1)) hlt
      (Real.continuous_rpow_const (by linarith)).continuousOn
      (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hv.trans_lt ht.1).ne'))
    have hslope : w ^ γ - v ^ γ = γ * c ^ (γ - 1) * (w - v) := by
      have hne : w - v ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp at hcmvt; linarith
    rw [hslope]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hv.trans hc.1.le) hc.2.le (by linarith)) (by linarith)) (by linarith)

private lemma abs_abs_add_rpow_sub_abs_rpow_le {γ : ℝ} (hγ : 2 ≤ γ) (x y : ℝ) :
    |(|x + y| ^ γ - |x| ^ γ)| ≤ (γ * 2 ^ (γ - 1)) * (|y| ^ γ + |x| ^ (γ - 1) * |y|) := by
  have hγ1 : 1 < γ := by linarith
  have habs_diff : |(|x + y| - |x|)| ≤ |y| := by
    simpa only [add_sub_cancel_left] using abs_abs_sub_abs_le_abs_sub (x + y) x
  have hmvt : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
      |u ^ γ - v ^ γ| ≤ γ * (max u v) ^ (γ - 1) * |u - v| := by
    intro u v hu hv
    rcases le_total v u with hvu | huv
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv hvu (by linarith))),
        abs_of_nonneg (sub_nonneg.mpr hvu), max_eq_left hvu]
      exact rpow_sub_rpow_le_of_le hγ1 hv hvu
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hu huv (by linarith))),
        abs_sub_comm (u : ℝ), abs_of_nonneg (sub_nonneg.mpr huv), max_eq_right huv]
      exact rpow_sub_rpow_le_of_le hγ1 hu huv
  have hmax : max |x + y| |x| ≤ |x| + |y| :=
    max_le (abs_add_le x y) (le_add_of_nonneg_right (abs_nonneg y))
  have hpow_max : (max |x + y| |x|) ^ (γ - 1) ≤
      2 ^ (γ - 1) * (|x| ^ (γ - 1) + |y| ^ (γ - 1)) := by
    calc (max |x + y| |x|) ^ (γ - 1)
        ≤ (|x| + |y|) ^ (γ - 1) :=
          Real.rpow_le_rpow (le_max_of_le_right (abs_nonneg x)) hmax (by linarith)
      _ ≤ 2 ^ (γ - 2) * (|x| ^ (γ - 1) + |y| ^ (γ - 1)) := by
          simpa [show γ - 1 - 1 = γ - 2 by ring] using
            add_rpow_le_two_rpow_mul (by linarith : 1 ≤ γ - 1) (abs_nonneg x) (abs_nonneg y)
      _ ≤ 2 ^ (γ - 1) * (|x| ^ (γ - 1) + |y| ^ (γ - 1)) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
  have hy_mul : |y| ^ (γ - 1) * |y| = |y| ^ γ := by
    rcases eq_or_lt_of_le (abs_nonneg y) with hy0 | hy_pos
    · rw [← hy0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one hy_pos.ne', sub_add_cancel]
  calc |(|x + y| ^ γ - |x| ^ γ)|
      ≤ γ * (max |x + y| |x|) ^ (γ - 1) * |(|x + y| - |x|)| :=
        hmvt (abs_nonneg _) (abs_nonneg _)
    _ ≤ γ * (2 ^ (γ - 1) * (|x| ^ (γ - 1) + |y| ^ (γ - 1))) * |y| := by
        gcongr
    _ = (γ * 2 ^ (γ - 1)) * (|y| ^ (γ - 1) * |y| + |x| ^ (γ - 1) * |y|) := by ring
    _ = (γ * 2 ^ (γ - 1)) * (|y| ^ γ + |x| ^ (γ - 1) * |y|) := by rw [hy_mul]

private lemma sum_rpow_le_card_rpow_mul_sum_rpow {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ∑ j : Fin m, (w j) ^ θ ≤ (m : ℝ) ^ (1 - θ) * (∑ j : Fin m, w j) ^ θ := by
  have hm_pos : (0 : ℝ) < m := by positivity
  set q : ℝ := 1 / θ
  have hq1 : 1 ≤ q := (one_le_div hθ0).mpr hθ1
  have hsum_nn : 0 ≤ ∑ j : Fin m, (w j) ^ θ :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hw j) θ
  have hstep := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin m)) hq1
    (f := fun j ↦ (w j) ^ θ) (fun j _ ↦ Real.rpow_nonneg (hw j) θ)
  simp only [Finset.card_univ, Fintype.card_fin] at hstep
  have hsimp : ∑ j : Fin m, ((w j) ^ θ) ^ q = ∑ j : Fin m, w j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← Real.rpow_mul (hw j), mul_one_div_cancel hθ0.ne', Real.rpow_one]
  rw [hsimp] at hstep
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn q) hstep hθ0.le
  rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hθ0.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Finset.sum_nonneg fun j _ ↦ hw j),
    ← Real.rpow_mul hm_pos.le, show (q - 1) * θ = 1 - θ by dsimp only [q]; field_simp] at hpow
  exact hpow

end Helpers

/-! ### 2. Two-Sided Moment Efron--Stein Inequality on Product Measures -/

section TwoSidedEfronStein

private lemma one_sided_efronStein_rpow_le_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (∀ i, β i) → ℝ} {α : ℝ} (hα : 1 ≤ α) (hg : Measurable g)
    (hgq : MemLp g (ENNReal.ofReal (2 * α)) (Measure.pi μ))
    {W : (∀ i, β i) → ℝ} (hW0 : ∀ x, 0 ≤ W x)
    (hW_mem : MemLp W (ENNReal.ofReal α) (Measure.pi μ))
    (hV_le : ∀ᵐ x ∂Measure.pi μ, efronSteinVPlus μ g x ≤ W x) :
    ∫ x, (max (g x - ∫ y, g y ∂Measure.pi μ) 0) ^ (2 * α) ∂Measure.pi μ ≤
      (8 * α) ^ α * ∫ x, (W x) ^ α ∂Measure.pi μ := by
  set P := Measure.pi μ
  have hq2 : 2 ≤ 2 * α := by linarith
  have hq0 : 0 < 2 * α := by linarith
  have hα0 : 0 < α := by linarith
  have hsqrtW_mem : MemLp (fun x ↦ Real.sqrt (W x)) (ENNReal.ofReal (2 * α)) P := by
    have h := memLp_rpow_of_memLp (r := 1 / 2) (s := α) (by norm_num) hα0 hW0 hW_mem
    rw [show α / (1 / 2 : ℝ) = 2 * α by ring] at h
    exact h.ae_eq (ae_of_all _ fun x ↦ (Real.sqrt_eq_rpow (W x)).symm)
  have hvq : MemLp (fun x ↦ Real.sqrt (efronSteinVPlus μ g x)) (ENNReal.ofReal (2 * α)) P :=
    hsqrtW_mem.mono (measurable_efronSteinVPlus μ hg).sqrt.aestronglyMeasurable
      (hV_le.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt hx)
  have hefs := moment_efronStein_posPart_pi μ hq2 hg hgq hvq
  have hL0 : 0 ≤ ∫ x, (max (g x - ∫ y, g y ∂P) 0) ^ (2 * α) ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _
  have hR0 : 0 ≤ ∫ x, (Real.sqrt (efronSteinVPlus μ g x)) ^ (2 * α) ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hL0 _) hefs hq0.le
  rw [← Real.rpow_mul hL0, one_div_mul_cancel hq0.ne', Real.rpow_one,
    Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg hR0 _),
    ← Real.rpow_mul hR0, one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
  have hconst_le : (Real.sqrt (2 * bblmKappa * (2 * α))) ^ (2 * α) ≤ (8 * α) ^ α := by
    have hnn : 0 ≤ 2 * bblmKappa * (2 * α) := by positivity [bblmKappa_pos]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn,
      show (1 / 2 : ℝ) * (2 * α) = α by ring]
    exact Real.rpow_le_rpow hnn (by nlinarith [bblmKappa_le_two]) hα0.le
  have hV_int : Integrable (fun x ↦ (Real.sqrt (efronSteinVPlus μ g x)) ^ (2 * α)) P :=
    integrable_rpow_of_memLp hq0 (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) hvq
  have hW_int : Integrable (fun x ↦ (W x) ^ α) P :=
    integrable_rpow_of_memLp hα0 (ae_of_all _ hW0) hW_mem
  have hint_le : ∫ x, (Real.sqrt (efronSteinVPlus μ g x)) ^ (2 * α) ∂P ≤
      ∫ x, (W x) ^ α ∂P := by
    refine integral_mono_ae hV_int hW_int (hV_le.mono fun x hx ↦ ?_)
    dsimp only
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (efronSteinVPlus_nonneg μ g x),
      show (1 / 2 : ℝ) * (2 * α) = α by ring]
    exact Real.rpow_le_rpow (efronSteinVPlus_nonneg μ g x) hx hα0.le
  exact hpow.trans (mul_le_mul hconst_le hint_le hR0 (by positivity))

private lemma integral_abs_sub_mean_rpow_two_mul_le_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, β i) → ℝ} {α : ℝ} (hα : 1 ≤ α) (hf : Measurable f)
    (hfq : MemLp f (ENNReal.ofReal (2 * α)) (Measure.pi μ)) :
    Integrable (fun x ↦ (∑ i : ι, ∫ y, (f x - f (Function.update x i y)) ^ 2 ∂(μ i)) ^ α)
      (Measure.pi μ) ∧
    ∫ x, |f x - ∫ y, f y ∂Measure.pi μ| ^ (2 * α) ∂Measure.pi μ ≤
      2 * (8 * α) ^ α *
        ∫ x, (∑ i : ι, ∫ y, (f x - f (Function.update x i y)) ^ 2 ∂(μ i)) ^ α ∂Measure.pi μ := by
  set P := Measure.pi μ
  have hα0 : 0 < α := by linarith
  have hq0 : 0 < 2 * α := by linarith
  have h2le_q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * α) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hf2 : MemLp f 2 P := hfq.mono_exponent h2le_q
  set w : ι → (∀ j, β j) → ℝ := fun i x ↦ ∫ y, (f x - f (Function.update x i y)) ^ 2 ∂(μ i)
  have hw_meas : ∀ i, Measurable (w i) := fun i ↦
    ((((hf.comp measurable_fst).sub (hf.comp measurable_update')).pow_const (2 : ℕ)
      ).stronglyMeasurable.integral_prod_right'.measurable)
  have hw0 : ∀ i x, 0 ≤ w i x := fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hw_mem : ∀ i, MemLp (w i) (ENNReal.ofReal α) P := fun i ↦ by
    have hmp := TauCeti.measurePreserving_update_prod_pi μ i
    set Δ : (∀ j, β j) × β i → ℝ := fun q ↦ |f q.1 - f (Function.update q.1 i q.2)|
    have hΔ_mem : MemLp Δ (ENNReal.ofReal (2 * α)) (P.prod (μ i)) :=
      memLp_abs ((hfq.comp_fst (μ i)).sub (hfq.comp_measurePreserving hmp))
    have hΔ2_mem : MemLp (fun q ↦ (Δ q) ^ (2 : ℝ)) (ENNReal.ofReal α) (P.prod (μ i)) := by
      have h := memLp_rpow_of_memLp (r := 2) (s := 2 * α) (by norm_num) hq0
        (fun _ ↦ abs_nonneg _) hΔ_mem
      rwa [show (2 * α) / (2 : ℝ) = α by ring] at h
    have h1le_α : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα
    have hΔ2_int : Integrable (fun q : (∀ j, β j) × β i ↦
        (f q.1 - f (Function.update q.1 i q.2)) ^ 2) (P.prod (μ i)) :=
      ((hΔ2_mem.mono_exponent h1le_α).integrable le_rfl).congr
        (ae_of_all _ fun q ↦ by dsimp only [Δ]; rw [Real.rpow_two, sq_abs])
    have hΔ2α_int : Integrable (fun q : (∀ j, β j) × β i ↦
        ((f q.1 - f (Function.update q.1 i q.2)) ^ 2) ^ α) (P.prod (μ i)) :=
      (integrable_rpow_of_memLp hα0 (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 2)
        hΔ2_mem).congr (ae_of_all _ fun q ↦ by dsimp only [Δ]; rw [Real.rpow_two, sq_abs])
    have hwα_int : Integrable (fun x ↦ (w i x) ^ α) P := by
      refine hΔ2α_int.integral_prod_left.mono' ((hw_meas i).pow_const α).aestronglyMeasurable ?_
      filter_upwards [hΔ2_int.prod_right_ae, hΔ2α_int.prod_right_ae] with x hx2 hx2α
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hw0 i x) α)]
      exact rpow_integral_le_integral_rpow hα (ae_of_all _ fun _ ↦ sq_nonneg _) hx2 hx2α
    have hα_ne0 : ENNReal.ofReal α ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hα0
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hα_ne0 ENNReal.ofReal_ne_top
      (hw_meas i).aestronglyMeasurable, ENNReal.toReal_ofReal hα0.le]
    have hEq : (∫⁻ x, ‖w i x‖ₑ ^ α ∂P) = ∫⁻ x, ‖(w i x) ^ α‖ₑ ∂P :=
      lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal (hw0 i x), Real.eNorm_eq_ofReal (Real.rpow_nonneg (hw0 i x) α),
          ENNReal.ofReal_rpow_of_nonneg (hw0 i x) hα0.le]
    rw [hEq]
    exact hwα_int.2
  set W : (∀ j, β j) → ℝ := fun x ↦ ∑ i : ι, w i x
  have hW0 : ∀ x, 0 ≤ W x := fun x ↦ Finset.sum_nonneg fun i _ ↦ hw0 i x
  have hW_mem : MemLp W (ENNReal.ofReal α) P :=
    memLp_finsetSum Finset.univ fun i _ ↦ hw_mem i
  have hW_int : Integrable (fun x ↦ (W x) ^ α) P :=
    integrable_rpow_of_memLp hα0 (ae_of_all _ hW0) hW_mem
  have hae_upd : ∀ᵐ x ∂P, ∀ i : ι, MemLp (fun y ↦ f (Function.update x i y)) 2 (μ i) :=
    eventually_all.mpr fun i ↦ TauCeti.ae_memLp_pi_update μ i hf2
  have hVf_le : ∀ᵐ x ∂P, efronSteinVPlus μ f x ≤ W x := by
    filter_upwards [hae_upd] with x hx
    rw [efronSteinVPlus_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsub : MemLp (fun y ↦ f x - f (Function.update x i y)) 2 (μ i) :=
      (memLp_const (f x)).sub (hx i)
    have hsq : Integrable (fun y ↦ (f x - f (Function.update x i y)) ^ 2) (μ i) := by
      simpa using hsub.integrable_sq
    have hpos_sq : Integrable (fun y ↦ (max (f x - f (Function.update x i y)) 0) ^ 2) (μ i) :=
      hsq.mono' ((((measurable_const.sub (hf.comp (measurable_update x))).max
        measurable_const).pow_const (2 : ℕ)).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          rcases le_total 0 (f x - f (Function.update x i y)) with h | h
          · rw [max_eq_left h]
          · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _)
    exact integral_mono hpos_sq hsq fun y ↦ by
      rcases le_total 0 (f x - f (Function.update x i y)) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
  have hVneg_le : ∀ᵐ x ∂P, efronSteinVPlus μ (-f) x ≤ W x := by
    filter_upwards [hae_upd] with x hx
    rw [efronSteinVPlus_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsub : MemLp (fun y ↦ f (Function.update x i y) - f x) 2 (μ i) :=
      (hx i).sub (memLp_const (f x))
    have hsq : Integrable (fun y ↦ (f x - f (Function.update x i y)) ^ 2) (μ i) := by
      simpa [sub_sq_comm] using hsub.integrable_sq
    have hpos_sq : Integrable
        (fun y ↦ (max ((-f) x - (-f) (Function.update x i y)) 0) ^ 2) (μ i) :=
      hsq.mono' ((((measurable_const.sub (hf.neg.comp (measurable_update x))).max
        measurable_const).pow_const (2 : ℕ)).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          rcases le_total 0 ((-f) x - (-f) (Function.update x i y)) with h | h
          · rw [max_eq_left h]; exact (by simp only [Pi.neg_apply]; ring :
              ((-f) x - (-f) (Function.update x i y)) ^ 2 = _).le
          · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _)
    exact integral_mono hpos_sq hsq fun y ↦ by
      rcases le_total 0 ((-f) x - (-f) (Function.update x i y)) with h | h
      · rw [max_eq_left h]; exact (by simp only [Pi.neg_apply]; ring :
          ((-f) x - (-f) (Function.update x i y)) ^ 2 = _).le
      · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
  have hpos := one_sided_efronStein_rpow_le_pi μ hα hf hfq hW0 hW_mem hVf_le
  have hneg := one_sided_efronStein_rpow_le_pi μ hα hf.neg hfq.neg hW0 hW_mem hVneg_le
  set m := ∫ y, f y ∂P
  have hm_neg : (∫ y, (-f) y ∂Measure.pi μ) = -m := integral_neg f
  have hsub_mem : MemLp (fun x ↦ f x - m) (ENNReal.ofReal (2 * α)) P := hfq.sub (memLp_const m)
  have hmax1_int : Integrable (fun x ↦ (max (f x - m) 0) ^ (2 * α)) P :=
    integrable_rpow_of_memLp hq0 (ae_of_all _ fun _ ↦ le_max_right _ _)
      (hsub_mem.mono (((hf.sub measurable_const).max measurable_const).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
          exact max_le (le_abs_self _) (abs_nonneg _)))
  have hmax2_int : Integrable (fun x ↦ (max (-(f x - m)) 0) ^ (2 * α)) P :=
    integrable_rpow_of_memLp hq0 (ae_of_all _ fun _ ↦ le_max_right _ _)
      (hsub_mem.neg.mono (((hf.sub measurable_const).neg.max measurable_const).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (le_max_right _ _), Pi.neg_apply, Real.norm_eq_abs]
          exact max_le (le_abs_self _) (abs_nonneg _)))
  have hneg_eq : (∫ x, (max ((-f) x - ∫ y, (-f) y ∂Measure.pi μ) 0) ^ (2 * α) ∂Measure.pi μ) =
      ∫ x, (max (-(f x - m)) 0) ^ (2 * α) ∂P := by
    rw [hm_neg]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.neg_apply]; congr 2; ring
  rw [hneg_eq] at hneg
  refine ⟨hW_int, ?_⟩
  have hsplit : (fun x ↦ |f x - m| ^ (2 * α)) =
      fun x ↦ (max (f x - m) 0) ^ (2 * α) + (max (-(f x - m)) 0) ^ (2 * α) :=
    funext fun x ↦ abs_rpow_eq_max_rpow_add_max_neg_rpow hq0 (f x - m)
  rw [hsplit, integral_add hmax1_int hmax2_int]
  linarith

end TwoSidedEfronStein

/-! ### 3. Explicit `(84 * α) ^ α` Moment Concentration for Linear Absolute Sums -/

section LinearAbsConcentration

private lemma sum_abs_linear_update_sq_le {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (x : Fin m × Fin n → ℝ) (p : Fin m × Fin n) (y : ℝ) :
    let f : (Fin m × Fin n → ℝ) → ℝ := fun z ↦ ∑ k : Fin n, |∑ j : Fin m, a j k * z (j, k)|
    (f x - f (Function.update x p y)) ^ 2 ≤ (a p.1 p.2) ^ 2 * (x p - y) ^ 2 := by
  intro f
  rcases p with ⟨j, k⟩
  have hsum_sub : f x - f (Function.update x (j, k) y) =
      |∑ i : Fin m, a i k * x (i, k)| -
        |∑ i : Fin m, a i k * Function.update x (j, k) y (i, k)| := by
    dsimp only [f]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · intro k' _ hk'
      have heq : (∑ i : Fin m, a i k' * Function.update x (j, k) y (i, k')) =
          ∑ i : Fin m, a i k' * x (i, k') :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Function.update_of_ne (fun h ↦ hk' (Prod.mk.inj h).2)]
      rw [heq, sub_self]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  have hinner : (∑ i : Fin m, a i k * x (i, k)) -
      (∑ i : Fin m, a i k * Function.update x (j, k) y (i, k)) = a j k * (x (j, k) - y) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp [mul_sub]
    · intro i _ hi
      rw [Function.update_of_ne (fun h ↦ hi (Prod.mk.inj h).1), sub_self]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have habs : |f x - f (Function.update x (j, k) y)| ≤ |a j k| * |x (j, k) - y| := by
    rw [hsum_sub]
    calc |(|∑ i : Fin m, a i k * x (i, k)| -
            |∑ i : Fin m, a i k * Function.update x (j, k) y (i, k)|)|
        ≤ |(∑ i : Fin m, a i k * x (i, k)) -
            (∑ i : Fin m, a i k * Function.update x (j, k) y (i, k))| :=
          abs_abs_sub_abs_le_abs_sub _ _
      _ = |a j k| * |x (j, k) - y| := by rw [hinner, abs_mul]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  simpa only [sq_abs, mul_pow] using hsq

private lemma integral_abs_sum_abs_linear_sub_mean_rpow_le_pi
    {m n : ℕ} {α : ℝ} (hα : 1 ≤ α) (a : Fin m → Fin n → ℝ)
    (ν : Fin m × Fin n → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)]
    (hmom : ∀ p, MemLp id (ENNReal.ofReal (2 * α)) (ν p)) :
    let f : (Fin m × Fin n → ℝ) → ℝ := fun x ↦ ∑ k : Fin n, |∑ j : Fin m, a j k * x (j, k)|
    ∫ x, |f x - ∫ y, f y ∂Measure.pi ν| ^ (2 * α) ∂Measure.pi ν ≤
      (84 * α) ^ α *
        ∫ x, (∑ j : Fin m, ∑ k : Fin n,
          (a j k) ^ 2 * (x (j, k) - ∫ z, z ∂(ν (j, k))) ^ 2) ^ α ∂Measure.pi ν := by
  intro f
  set P := Measure.pi ν
  have hα0 : 0 < α := by linarith
  have hq0 : 0 < 2 * α := by linarith
  have h2le_q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * α) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hf_meas : Measurable f :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_abs_comp (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (measurable_pi_apply (j, k)))
  have hcoord_mem : ∀ p : Fin m × Fin n,
      MemLp (fun x : Fin m × Fin n → ℝ ↦ x p) (ENNReal.ofReal (2 * α)) P := fun p ↦
    (hmom p).comp_measurePreserving (measurePreserving_eval ν p)
  have hf_mem : MemLp f (ENNReal.ofReal (2 * α)) P :=
    memLp_finsetSum Finset.univ fun k _ ↦
      memLp_abs (memLp_finsetSum Finset.univ fun j _ ↦ (hcoord_mem (j, k)).const_mul (a j k))
  obtain ⟨hW_int, hefs⟩ := integral_abs_sub_mean_rpow_two_mul_le_pi ν hα hf_meas hf_mem
  set νmean : Fin m × Fin n → ℝ := fun p ↦ ∫ z, z ∂(ν p)
  set S : (Fin m × Fin n → ℝ) → ℝ :=
    fun x ↦ ∑ p : Fin m × Fin n, (a p.1 p.2) ^ 2 * (x p - νmean p) ^ 2
  have hS_eq : ∀ x, S x =
      ∑ j : Fin m, ∑ k : Fin n, (a j k) ^ 2 * (x (j, k) - νmean (j, k)) ^ 2 :=
    fun _ ↦ Fintype.sum_prod_type _
  have hS0 : ∀ x, 0 ≤ S x :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS_mem : MemLp S (ENNReal.ofReal α) P := by
    refine memLp_finsetSum Finset.univ fun p _ ↦ ?_
    have hsub : MemLp (fun x : Fin m × Fin n → ℝ ↦ |x p - νmean p|)
        (ENNReal.ofReal (2 * α)) P :=
      memLp_abs ((hcoord_mem p).sub (memLp_const (νmean p)))
    have hsq := memLp_rpow_of_memLp (r := 2) (s := 2 * α) (by norm_num) hq0
      (fun _ ↦ abs_nonneg _) hsub
    rw [show (2 * α) / (2 : ℝ) = α by ring] at hsq
    exact (hsq.const_mul ((a p.1 p.2) ^ 2)).ae_eq
      (ae_of_all _ fun x ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
  have hS_int : Integrable S P := by
    have h1le_α : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα
    exact (hS_mem.mono_exponent h1le_α).integrable le_rfl
  have hSα_int : Integrable (fun x ↦ (S x) ^ α) P :=
    integrable_rpow_of_memLp hα0 (ae_of_all _ hS0) hS_mem
  have hdiff_le : ∀ (x : Fin m × Fin n → ℝ) (p : Fin m × Fin n) (y : ℝ),
      (f x - f (Function.update x p y)) ^ 2 ≤ (a p.1 p.2) ^ 2 * (x p - y) ^ 2 :=
    sum_abs_linear_update_sq_le a
  have hvar_eq : ∫ z, S z ∂P =
      ∑ p : Fin m × Fin n, (a p.1 p.2) ^ 2 * ∫ y, (y - νmean p) ^ 2 ∂(ν p) := by
    have hp_int : ∀ p : Fin m × Fin n,
        Integrable (fun x : Fin m × Fin n → ℝ ↦ (a p.1 p.2) ^ 2 * (x p - νmean p) ^ 2) P :=
      fun p ↦ by
        have h2 : MemLp (fun x : Fin m × Fin n → ℝ ↦ x p - νmean p) 2 P :=
          ((hcoord_mem p).mono_exponent h2le_q).sub (memLp_const _)
        exact h2.integrable_sq.const_mul _
    rw [integral_finsetSum Finset.univ fun p _ ↦ hp_int p]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    exact integral_comp_measurePreserving (measurePreserving_eval ν p)
      ((measurable_id.sub measurable_const).pow_const (2 : ℕ))
  have hW_le : ∀ x : Fin m × Fin n → ℝ,
      (∑ p : Fin m × Fin n, ∫ y, (f x - f (Function.update x p y)) ^ 2 ∂(ν p)) ≤
        2 * (S x + ∫ z, S z ∂P) := by
    intro x
    rw [hvar_eq]
    calc ∑ p : Fin m × Fin n, ∫ y, (f x - f (Function.update x p y)) ^ 2 ∂(ν p)
        ≤ ∑ p : Fin m × Fin n,
            ((a p.1 p.2) ^ 2 * (2 * (x p - νmean p) ^ 2 + 2 * ∫ y, (y - νmean p) ^ 2 ∂(ν p))) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hy2 : MemLp (fun y : ℝ ↦ y - νmean p) 2 (ν p) :=
            ((hmom p).mono_exponent h2le_q).sub (memLp_const _)
          have hrhs_int : Integrable
              (fun y : ℝ ↦ (a p.1 p.2) ^ 2 * (2 * (x p - νmean p) ^ 2 + 2 * (y - νmean p) ^ 2))
              (ν p) :=
            ((integrable_const _).add (hy2.integrable_sq.const_mul 2)).const_mul _
          have hlhs_int : Integrable (fun y ↦ (f x - f (Function.update x p y)) ^ 2) (ν p) :=
            hrhs_int.mono'
              (((measurable_const.sub (hf_meas.comp (measurable_update x))).pow_const (2 : ℕ)
                ).aestronglyMeasurable)
              (ae_of_all _ fun y ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                refine (hdiff_le x p y).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
                linarith [sq_nonneg ((x p - νmean p) + (y - νmean p))])
          refine (integral_mono hlhs_int hrhs_int fun y ↦ ?_).trans_eq ?_
          · refine (hdiff_le x p y).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
            linarith [sq_nonneg ((x p - νmean p) + (y - νmean p))]
          · rw [integral_const_mul, integral_add (integrable_const _)
              (hy2.integrable_sq.const_mul 2), integral_const, probReal_univ, one_smul,
              integral_const_mul]
      _ = 2 * (S x + ∑ p : Fin m × Fin n, (a p.1 p.2) ^ 2 * ∫ y, (y - νmean p) ^ 2 ∂(ν p)) := by
          dsimp only [S]; simp only [← Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          ext p; ring
  have hmeanS_nn : 0 ≤ ∫ z, S z ∂P := integral_nonneg hS0
  have hjen : (∫ z, S z ∂P) ^ α ≤ ∫ x, (S x) ^ α ∂P :=
    rpow_integral_le_integral_rpow hα (ae_of_all _ hS0) hS_int hSα_int
  have hW_int_le : ∫ x,
      (∑ p : Fin m × Fin n, ∫ y, (f x - f (Function.update x p y)) ^ 2 ∂(ν p)) ^ α ∂P ≤
        (4 : ℝ) ^ α * ∫ x, (S x) ^ α ∂P := by
    have hdom_int : Integrable
        (fun x ↦ (2 : ℝ) ^ α * (2 : ℝ) ^ (α - 1) * ((S x) ^ α + (∫ z, S z ∂P) ^ α)) P :=
      (hSα_int.add (integrable_const _)).const_mul _
    have hpt : ∀ x,
        (∑ p : Fin m × Fin n, ∫ y, (f x - f (Function.update x p y)) ^ 2 ∂(ν p)) ^ α ≤
          (2 : ℝ) ^ α * (2 : ℝ) ^ (α - 1) * ((S x) ^ α + (∫ z, S z ∂P) ^ α) := fun x ↦ by
      calc (∑ p : Fin m × Fin n, ∫ y, (f x - f (Function.update x p y)) ^ 2 ∂(ν p)) ^ α
          ≤ (2 * (S x + ∫ z, S z ∂P)) ^ α :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
              (hW_le x) hα0.le
        _ = (2 : ℝ) ^ α * (S x + ∫ z, S z ∂P) ^ α :=
            Real.mul_rpow (by norm_num) (add_nonneg (hS0 x) hmeanS_nn)
        _ ≤ (2 : ℝ) ^ α * ((2 : ℝ) ^ (α - 1) * ((S x) ^ α + (∫ z, S z ∂P) ^ α)) :=
            mul_le_mul_of_nonneg_left (add_rpow_le_two_rpow_mul hα (hS0 x) hmeanS_nn)
              (by positivity)
        _ = (2 : ℝ) ^ α * (2 : ℝ) ^ (α - 1) * ((S x) ^ α + (∫ z, S z ∂P) ^ α) := by ring
    have h1 := integral_mono hW_int hdom_int hpt
    rw [integral_const_mul, integral_add hSα_int (integrable_const _), integral_const,
      probReal_univ, one_smul] at h1
    have hpow4 : (2 : ℝ) ^ α * (2 : ℝ) ^ (α - 1) * 2 = (4 : ℝ) ^ α := by
      have h2 : (2 : ℝ) ^ (α - 1) * 2 = (2 : ℝ) ^ α := by
        rw [← Real.rpow_add_one (by norm_num), sub_add_cancel]
      calc (2 : ℝ) ^ α * (2 : ℝ) ^ (α - 1) * 2 = (2 : ℝ) ^ α * ((2 : ℝ) ^ (α - 1) * 2) := by ring
        _ = (2 : ℝ) ^ α * (2 : ℝ) ^ α := by rw [h2]
        _ = (4 : ℝ) ^ α := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hsum2 : (∫ x, (S x) ^ α ∂P) + (∫ z, S z ∂P) ^ α ≤ 2 * ∫ x, (S x) ^ α ∂P := by linarith
    calc ∫ x, (∑ p : Fin m × Fin n, ∫ y, (f x - f (Function.update x p y)) ^ 2 ∂(ν p)) ^ α ∂P
        ≤ (2 : ℝ) ^ α * (2 : ℝ) ^ (α - 1) * (2 * ∫ x, (S x) ^ α ∂P) :=
          h1.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
      _ = ((2 : ℝ) ^ α * (2 : ℝ) ^ (α - 1) * 2) * ∫ x, (S x) ^ α ∂P := by ring
      _ = (4 : ℝ) ^ α * ∫ x, (S x) ^ α ∂P := by rw [hpow4]
  have hconst_final : 2 * (8 * α) ^ α * (4 : ℝ) ^ α ≤ (84 * α) ^ α := by
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ α := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα
    calc 2 * (8 * α) ^ α * (4 : ℝ) ^ α
        ≤ (2 : ℝ) ^ α * (8 * α) ^ α * (4 : ℝ) ^ α := by gcongr
      _ = (64 * α) ^ α := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ (84 * α) ^ α := Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
  have hSα_nn : 0 ≤ ∫ x, (S x) ^ α ∂P :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (hS0 x) α
  have hRHS_eq : ∫ x, (∑ j : Fin m, ∑ k : Fin n,
        (a j k) ^ 2 * (x (j, k) - ∫ z, z ∂(ν (j, k))) ^ 2) ^ α ∂P =
      ∫ x, (S x) ^ α ∂P :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hS_eq x])
  rw [hRHS_eq]
  exact hefs.trans ((mul_le_mul_of_nonneg_left hW_int_le (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hconst_final hSα_nn))

/-- Moment concentration of order `2 * α` (`α ≥ 1`) with explicit constant `(84 * α) ^ α` for
`X = ∑ k : Fin n, |∑ j : Fin m, a j k * B j k|` over mutually independent (not necessarily
centered) random variables `(B j k)` in `L^{2 * α}`. -/
theorem integral_abs_sum_abs_linear_sub_mean_rpow_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n : ℕ} {α : ℝ} (hα : 1 ≤ α)
    (a : Fin m → Fin n → ℝ) (B : Fin m → Fin n → Ω → ℝ)
    (hindep : iIndepFun (Function.uncurry B) μ)
    (hmom : ∀ j k, MemLp (B j k) (ENNReal.ofReal (2 * α)) μ) :
    let X : Ω → ℝ := fun ω ↦ ∑ k : Fin n, |∑ j : Fin m, a j k * B j k ω|
    ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ^ (2 * α) ∂μ ≤
      (84 * α) ^ α *
        ∫ ω, (∑ j : Fin m, ∑ k : Fin n,
          (a j k) ^ 2 * (B j k ω - ∫ ω', B j k ω' ∂μ) ^ 2) ^ α ∂μ := by
  intro X
  have hB_ae : ∀ p : Fin m × Fin n, AEMeasurable (Function.uncurry B p) μ :=
    fun p ↦ (hmom p.1 p.2).aemeasurable
  set ν : Fin m × Fin n → Measure ℝ := fun p ↦ μ.map (Function.uncurry B p)
  have hν_prob : ∀ p, IsProbabilityMeasure (ν p) :=
    fun p ↦ (Measure.isProbabilityMeasure_map_iff (hB_ae p)).mpr inferInstance
  set Φ : Ω → Fin m × Fin n → ℝ := fun ω p ↦ Function.uncurry B p ω
  have hΦ_ae : AEMeasurable Φ μ := AEMeasurable.of_eval hB_ae
  have hpi_eq : μ.map Φ = Measure.pi ν := hindep.map_fun_eq_pi_map hB_ae
  have hν_mom : ∀ p, MemLp id (ENNReal.ofReal (2 * α)) (ν p) := fun p ↦
    (memLp_map_measure_iff aestronglyMeasurable_id (hB_ae p)).mpr (hmom p.1 p.2)
  have hν_mean : ∀ j k, ∫ z, z ∂(ν (j, k)) = ∫ ω', B j k ω' ∂μ := fun j k ↦
    integral_map (hB_ae (j, k)) aestronglyMeasurable_id
  set f : (Fin m × Fin n → ℝ) → ℝ := fun x ↦ ∑ k : Fin n, |∑ j : Fin m, a j k * x (j, k)|
  have hf_meas : Measurable f :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_abs_comp (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (measurable_pi_apply (j, k)))
  set c : ℝ := ∫ y, f y ∂Measure.pi ν
  have hmean_eq : ∫ ω', X ω' ∂μ = c := by
    dsimp only [c]; rw [← hpi_eq, integral_map hΦ_ae hf_meas.aestronglyMeasurable]; rfl
  have hLHS : ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ^ (2 * α) ∂μ =
      ∫ x, |f x - c| ^ (2 * α) ∂Measure.pi ν := by
    have hg : Measurable (fun x ↦ |f x - c| ^ (2 * α)) :=
      (measurable_abs_comp (hf_meas.sub measurable_const)).pow_const (2 * α)
    rw [hmean_eq, ← hpi_eq, integral_map hΦ_ae hg.aestronglyMeasurable]; rfl
  set G : (Fin m × Fin n → ℝ) → ℝ := fun x ↦
    (∑ j : Fin m, ∑ k : Fin n, (a j k) ^ 2 * (x (j, k) - ∫ z, z ∂(ν (j, k))) ^ 2) ^ α
  have hG_meas : Measurable G :=
    (Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (((measurable_pi_apply (j, k)).sub measurable_const).pow_const
        (2 : ℕ))).pow_const α
  have hRHS : ∫ ω, (∑ j : Fin m, ∑ k : Fin n,
        (a j k) ^ 2 * (B j k ω - ∫ ω', B j k ω' ∂μ) ^ 2) ^ α ∂μ =
      ∫ x, G x ∂Measure.pi ν := by
    simp_rw [← hν_mean]
    rw [← hpi_eq, integral_map hΦ_ae hG_meas.aestronglyMeasurable]; rfl
  rw [hLHS, hRHS]
  exact integral_abs_sum_abs_linear_sub_mean_rpow_le_pi hα a ν hν_mom

/-- Sequence formulation of `integral_abs_sum_abs_linear_sub_mean_rpow_le` over `Finset.range n`
and `Finset.range m` for real sequences `a : ℕ → ℕ → ℝ` and mutually independent random variables
`B : ℕ → ℕ → Ω → ℝ` in `L^{2 * α}`. -/
theorem integral_abs_sum_range_abs_linear_sub_mean_rpow_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m n : ℕ) {α : ℝ} (hα : 1 ≤ α)
    (a : ℕ → ℕ → ℝ) (B : ℕ → ℕ → Ω → ℝ)
    (hindep : iIndepFun (Function.uncurry B) μ)
    (hmom : ∀ j k, MemLp (B j k) (ENNReal.ofReal (2 * α)) μ) :
    let X : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, |∑ j ∈ Finset.range m, a j k * B j k ω|
    ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ^ (2 * α) ∂μ ≤
      (84 * α) ^ α *
        ∫ ω, (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range n,
          (a j k) ^ 2 * (B j k ω - ∫ ω', B j k ω' ∂μ) ^ 2) ^ α ∂μ := by
  intro X
  let a' : Fin m → Fin n → ℝ := fun j k ↦ a j k
  let B' : Fin m → Fin n → Ω → ℝ := fun j k ↦ B j k
  have hindep' : iIndepFun (Function.uncurry B') μ :=
    iIndepFun.precomp (g := Prod.map (Fin.val : Fin m → ℕ) (Fin.val : Fin n → ℕ))
      (Fin.val_injective.prodMap Fin.val_injective) hindep
  have h := integral_abs_sum_abs_linear_sub_mean_rpow_le hα a' B' hindep' (fun j k ↦ hmom j k)
  have hX : X = fun ω ↦ ∑ k : Fin n, |∑ j : Fin m, a' j k * B' j k ω| := by
    ext ω; dsimp only [X, a', B']
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Fin.sum_univ_eq_sum_range]
  have hR : (fun ω ↦ (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range n,
        (a j k) ^ 2 * (B j k ω - ∫ ω', B j k ω' ∂μ) ^ 2) ^ α) =
      fun ω ↦ (∑ j : Fin m, ∑ k : Fin n,
        (a' j k) ^ 2 * (B' j k ω - ∫ ω', B' j k ω' ∂μ) ^ 2) ^ α := by
    ext ω; dsimp only [a', B']
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Fin.sum_univ_eq_sum_range]
  rwa [hX, hR]

end LinearAbsConcentration

/-! ### 4. Moment Concentration for Sums of `γ`-Powers of Linear Combinations -/

section PowerSumConcentration

private lemma eLpNorm_rpow_eq_ofReal_integral_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℝ} (hr : 0 < r) {g : Ω → ℝ}
    (hg : MemLp g (ENNReal.ofReal r) μ) :
    (eLpNorm g (ENNReal.ofReal r) μ) ^ r = ENNReal.ofReal (∫ ω, |g ω| ^ r ∂μ) := by
  have hr0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
  rw [eLpNorm_eq_eLpNorm' hr0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr.ne', ENNReal.rpow_one]
  have hint : Integrable (fun ω ↦ |g ω| ^ r) μ := by
    have h := hg.integrable_norm_rpow hr0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr.le] at h
    exact h.congr (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]

private lemma integral_abs_sum_erase_rpow_le_pi {m n : ℕ} (hm : 1 ≤ m)
    {α γ : ℝ} (hα : 1 ≤ α) (hγ : 2 ≤ γ) (a : Fin m → Fin n → ℝ)
    (ν : Fin m × Fin n → Measure ℝ) [∀ q, IsProbabilityMeasure (ν q)]
    (hmean : ∀ q, ∫ z, z ∂(ν q) = 0)
    (hmom : ∀ q, MemLp id (ENNReal.ofReal (2 * α * γ)) (ν q))
    (j : Fin m) (k : Fin n) :
    let p := 2 * α * (γ - 1)
    let R := rosenthalExplicitConst * rosenthalOrderScale p
    ∫ x, |∑ i ∈ Finset.univ.erase j, a i k * x (i, k)| ^ p ∂Measure.pi ν ≤
      2 * R ^ p * (m : ℝ) ^ (α * (γ - 1) - 1) *
        ∑ i : Fin m, |a i k| ^ p * ∫ z, |z| ^ p ∂(ν (i, k)) := by
  intro p R
  set P := Measure.pi ν
  have hp2 : 2 ≤ p := by dsimp only [p]; nlinarith
  have hp0 : 0 < p := by linarith
  have hple : p ≤ 2 * α * γ := by dsimp only [p]; nlinarith
  have hβ1 : 1 ≤ α * (γ - 1) := by nlinarith
  have hR_pos : 0 < R := mul_pos rosenthalExplicitConst_pos (rosenthalOrderScale_pos hp2)
  set Y : Fin m → (Fin m × Fin n → ℝ) → ℝ := fun i x ↦ a i k * x (i, k)
  set s : Finset (Fin m) := Finset.univ.erase j
  have hpi_indep : iIndepFun (fun (q : Fin m × Fin n) (x : Fin m × Fin n → ℝ) ↦ x q) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hcol_indep : iIndepFun (fun (i : Fin m) (x : Fin m × Fin n → ℝ) ↦ x (i, k)) P :=
    iIndepFun.precomp (g := fun i : Fin m ↦ (i, k)) (fun _ _ h ↦ (Prod.mk.inj h).1) hpi_indep
  have hY_indep : iIndepFun Y P :=
    hcol_indep.comp (fun i z ↦ a i k * z) (fun _ ↦ measurable_const.mul measurable_id)
  have hY_mean : ∀ i, ∫ x, Y i x ∂P = 0 := fun i ↦ by
    dsimp only [Y]
    have h0 : ∫ x, x (i, k) ∂P = 0 :=
      (integral_comp_measurePreserving (measurePreserving_eval ν (i, k)) measurable_id).trans
        (hmean (i, k))
    rw [integral_const_mul, h0, mul_zero]
  have hY_Lp : ∀ i, MemLp (Y i) (ENNReal.ofReal p) P := fun i ↦
    (((hmom (i, k)).comp_measurePreserving (measurePreserving_eval ν (i, k))).mono_exponent
      (ENNReal.ofReal_le_ofReal hple)).const_mul (a i k)
  have hY_L2 : ∀ i, MemLp (Y i) 2 P := fun i ↦
    (hY_Lp i).mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2)
  have hS_Lp : MemLp (fun x ↦ ∑ i ∈ s, Y i x) (ENNReal.ofReal p) P :=
    memLp_finsetSum s fun i _ ↦ hY_Lp i
  have hros := eLpNorm_sum_le_explicit_rosenthal (s := s) hp2 hY_indep
    (fun i _ ↦ hY_mean i) (fun i _ ↦ hY_Lp i)
  have hL2_eq := hY_indep.eLpNorm_sum_two_eq (s := s) (fun i _ ↦ hY_mean i) (fun i _ ↦ hY_L2 i)
  rw [hL2_eq, show rosenthalExplicitConst * rosenthalOrderScale p = R from rfl] at hros
  have hros_pow := ENNReal.rpow_le_rpow hros hp0.le
  rw [eLpNorm_rpow_eq_ofReal_integral_abs_rpow hp0 hS_Lp,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.ofReal_rpow_of_nonneg hR_pos.le hp0.le] at hros_pow
  set A : ℝ≥0∞ := (∑ i ∈ s, (eLpNorm (Y i) 2 P) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  set B : ℝ≥0∞ := (∑ i ∈ s, (eLpNorm (Y i) (ENNReal.ofReal p) P) ^ p) ^ (1 / p)
  have hmax_pow : (max A B) ^ p ≤ A ^ p + B ^ p := by
    rcases le_total A B with h | h
    · rw [max_eq_right h]; exact le_add_self
    · rw [max_eq_left h]; exact self_le_add_right _ _
  have hY2_eq : ∀ i, (eLpNorm (Y i) 2 P) ^ (2 : ℝ) = ENNReal.ofReal (∫ x, |Y i x| ^ (2 : ℝ) ∂P) :=
    fun i ↦ by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2]; exact eLpNorm_rpow_eq_ofReal_integral_abs_rpow (by norm_num) (h2 ▸ hY_L2 i)
  have hYp_eq : ∀ i, (eLpNorm (Y i) (ENNReal.ofReal p) P) ^ p =
      ENNReal.ofReal (∫ x, |Y i x| ^ p ∂P) :=
    fun i ↦ eLpNorm_rpow_eq_ofReal_integral_abs_rpow hp0 (hY_Lp i)
  have hA_pow : A ^ p ≤
      ENNReal.ofReal ((∑ i : Fin m, ∫ x, |Y i x| ^ (2 : ℝ) ∂P) ^ (α * (γ - 1))) := by
    dsimp only [A]
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * p = α * (γ - 1) by dsimp only [p]; ring]
    have hsub : ∑ i ∈ s, (eLpNorm (Y i) 2 P) ^ (2 : ℝ) ≤
        ENNReal.ofReal (∑ i : Fin m, ∫ x, |Y i x| ^ (2 : ℝ) ∂P) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
      simp_rw [hY2_eq]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset j Finset.univ)
    exact (ENNReal.rpow_le_rpow hsub (by linarith)).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (by linarith))
  have hB_pow : B ^ p ≤ ENNReal.ofReal (∑ i : Fin m, ∫ x, |Y i x| ^ p ∂P) := by
    dsimp only [B]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
    simp_rw [hYp_eq]
    exact Finset.sum_le_sum_of_subset (Finset.erase_subset j Finset.univ)
  have hreal_raw : ∫ x, |∑ i ∈ s, Y i x| ^ p ∂P ≤
      R ^ p * ((∑ i : Fin m, ∫ x, |Y i x| ^ (2 : ℝ) ∂P) ^ (α * (γ - 1)) +
        ∑ i : Fin m, ∫ x, |Y i x| ^ p ∂P) := by
    have h1 := hros_pow.trans (mul_le_mul_of_nonneg_left
      (hmax_pow.trans (add_le_add hA_pow hB_pow)) bot_le)
    rw [← ENNReal.ofReal_add (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_mul (by positivity)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (add_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)))).mp
      h1
  have hpm_step : (∑ i : Fin m, ∫ x, |Y i x| ^ (2 : ℝ) ∂P) ^ (α * (γ - 1)) ≤
      (m : ℝ) ^ (α * (γ - 1) - 1) * ∑ i : Fin m, ∫ x, |Y i x| ^ p ∂P := by
    have h1 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin m)) hβ1
      (f := fun i ↦ ∫ x, |Y i x| ^ (2 : ℝ) ∂P)
      (fun i _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity))
    have hY2_int : Integrable (fun x ↦ |Y i x| ^ (2 : ℝ)) P :=
      integrable_rpow_of_memLp (by norm_num) (ae_of_all _ fun _ ↦ abs_nonneg _)
        (by
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          exact memLp_abs (h2 ▸ hY_L2 i))
    have hYp_int : Integrable (fun x ↦ (|Y i x| ^ (2 : ℝ)) ^ (α * (γ - 1))) P :=
      (integrable_rpow_of_memLp hp0 (ae_of_all _ fun _ ↦ abs_nonneg _) (memLp_abs (hY_Lp i))).congr
        (ae_of_all _ fun x ↦ by
          dsimp only; rw [← Real.rpow_mul (abs_nonneg _), show 2 * (α * (γ - 1)) = p by ring])
    refine (rpow_integral_le_integral_rpow hβ1
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hY2_int hYp_int).trans_eq ?_
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [← Real.rpow_mul (abs_nonneg _), show 2 * (α * (γ - 1)) = p by ring])
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (α * (γ - 1) - 1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : (1 : ℝ) ≤ m)
      (by linarith : (0 : ℝ) ≤ α * (γ - 1) - 1)
  have hYp_eval : ∀ i : Fin m,
      ∫ x, |Y i x| ^ p ∂P = |a i k| ^ p * ∫ z, |z| ^ p ∂(ν (i, k)) := fun i ↦ by
    have hpt : (fun x ↦ |Y i x| ^ p) = fun x ↦ |a i k| ^ p * |x (i, k)| ^ p :=
      funext fun x ↦ by dsimp only [Y]; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [hpt, integral_const_mul]
    congr 1
    exact integral_comp_measurePreserving (measurePreserving_eval ν (i, k))
      ((measurable_abs_comp measurable_id).pow_const p)
  have hsum_nn : 0 ≤ ∑ i : Fin m, ∫ x, |Y i x| ^ p ∂P :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc ∫ x, |∑ i ∈ s, Y i x| ^ p ∂P
      ≤ R ^ p * ((m : ℝ) ^ (α * (γ - 1) - 1) * ∑ i : Fin m, ∫ x, |Y i x| ^ p ∂P +
          (m : ℝ) ^ (α * (γ - 1) - 1) * ∑ i : Fin m, ∫ x, |Y i x| ^ p ∂P) :=
        hreal_raw.trans (mul_le_mul_of_nonneg_left
          (add_le_add hpm_step (by simpa using mul_le_mul_of_nonneg_right hm_ge1 hsum_nn))
          (by positivity))
    _ = 2 * R ^ p * (m : ℝ) ^ (α * (γ - 1) - 1) *
          ∑ i : Fin m, |a i k| ^ p * ∫ z, |z| ^ p ∂(ν (i, k)) := by
        simp_rw [hYp_eval]; ring

private lemma moment_rpow_le_rpow_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (c : ℝ)
    (hmom : MemLp id (ENNReal.ofReal s) ν) :
    |c| ^ r * ∫ z, |z| ^ r ∂ν ≤ (|c| ^ s * ∫ z, |z| ^ s ∂ν) ^ (r / s) := by
  have hs : 0 < s := hr.trans_le hrs
  have habs_s : MemLp (fun z : ℝ ↦ |z|) (ENNReal.ofReal s) ν := memLp_abs hmom
  have habs_r : MemLp (fun z : ℝ ↦ |z|) (ENNReal.ofReal r) ν :=
    habs_s.mono_exponent (ENNReal.ofReal_le_ofReal hrs)
  have hr_int : Integrable (fun z : ℝ ↦ |z| ^ r) ν :=
    integrable_rpow_of_memLp hr (ae_of_all _ fun _ ↦ abs_nonneg _) habs_r
  have hs_int : Integrable (fun z : ℝ ↦ (|z| ^ r) ^ (s / r)) ν :=
    (integrable_rpow_of_memLp hs (ae_of_all _ fun _ ↦ abs_nonneg _) habs_s).congr
      (ae_of_all _ fun z ↦ by
        dsimp only; rw [← Real.rpow_mul (abs_nonneg z), mul_div_cancel₀ _ hr.ne'])
  have hjen := rpow_integral_le_integral_rpow ((one_le_div hr).mpr hrs)
    (ae_of_all _ fun z ↦ Real.rpow_nonneg (abs_nonneg z) r) hr_int hs_int
  have hsimp : ∫ z, (|z| ^ r) ^ (s / r) ∂ν = ∫ z, |z| ^ s ∂ν :=
    integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only; rw [← Real.rpow_mul (abs_nonneg z), mul_div_cancel₀ _ hr.ne'])
  rw [hsimp] at hjen
  have hr_nn : 0 ≤ ∫ z, |z| ^ r ∂ν := integral_nonneg fun z ↦ Real.rpow_nonneg (abs_nonneg z) r
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hr_nn _) hjen (div_pos hr hs).le
  rw [← Real.rpow_mul hr_nn, div_mul_div_cancel₀ hr.ne', div_self hs.ne', Real.rpow_one] at hpow
  calc |c| ^ r * ∫ z, |z| ^ r ∂ν
      ≤ (|c| ^ s) ^ (r / s) * (∫ z, |z| ^ s ∂ν) ^ (r / s) := by
        rw [← Real.rpow_mul (abs_nonneg c), mul_div_cancel₀ _ hs.ne']
        exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (abs_nonneg c) r)
    _ = (|c| ^ s * ∫ z, |z| ^ s ∂ν) ^ (r / s) :=
        (Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) s)
          (integral_nonneg fun z ↦ Real.rpow_nonneg (abs_nonneg z) s)).symm

private lemma sum_rpow_linear_update_abs_le {m n : ℕ} {γ : ℝ} (hγ : 2 ≤ γ)
    (a : Fin m → Fin n → ℝ) (q : Fin m × Fin n) (x : Fin m × Fin n → ℝ) (y : ℝ) :
    let f : (Fin m × Fin n → ℝ) → ℝ := fun z ↦ ∑ k : Fin n, |∑ i : Fin m, a i k * z (i, k)| ^ γ
    let K₁ := γ * 2 ^ (γ - 1)
    let S' := ∑ i ∈ Finset.univ.erase q.1, a i q.2 * x (i, q.2)
    |f x - f (Function.update x q y)| ≤
      K₁ * |a q.1 q.2| ^ γ * |x q| ^ γ + K₁ * |a q.1 q.2| ^ γ * |y| ^ γ +
        K₁ * |a q.1 q.2| * |x q| * |S'| ^ (γ - 1) +
        K₁ * |a q.1 q.2| * |y| * |S'| ^ (γ - 1) := by
  intro f K₁ S'
  rcases q with ⟨j, k⟩
  have hsum_sub : f x - f (Function.update x (j, k) y) =
      |S' + a j k * x (j, k)| ^ γ - |S' + a j k * y| ^ γ := by
    dsimp only [f]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · have h1 : (∑ i : Fin m, a i k * x (i, k)) = S' + a j k * x (j, k) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_comm]
      have h2 : (∑ i : Fin m, a i k * Function.update x (j, k) y (i, k)) =
          S' + a j k * y := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self, add_comm]
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (fun h ↦ (Finset.ne_of_mem_erase hi) (Prod.mk.inj h).1)]
      rw [h1, h2]
    · intro k' _ hk'
      have heq : (∑ i : Fin m, a i k' * Function.update x (j, k) y (i, k')) =
          ∑ i : Fin m, a i k' * x (i, k') :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Function.update_of_ne (fun h ↦ hk' (Prod.mk.inj h).2)]
      rw [heq, sub_self]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  rw [hsum_sub, show |S' + a j k * x (j, k)| ^ γ - |S' + a j k * y| ^ γ =
    (|S' + a j k * x (j, k)| ^ γ - |S'| ^ γ) -
      (|S' + a j k * y| ^ γ - |S'| ^ γ) by ring]
  have hb1 := abs_abs_add_rpow_sub_abs_rpow_le hγ S' (a j k * x (j, k))
  have hb2 := abs_abs_add_rpow_sub_abs_rpow_le hγ S' (a j k * y)
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at hb1 hb2
  refine (abs_sub _ _).trans ((add_le_add hb1 hb2).trans_eq ?_)
  dsimp only [K₁]; ring

private lemma col_holder_moments_le {m n : ℕ} (hm : 1 ≤ m) {α γ : ℝ} (hα : 1 ≤ α) (hγ : 2 ≤ γ)
    (a : Fin m → Fin n → ℝ) (ν : Fin m × Fin n → Measure ℝ) [∀ q, IsProbabilityMeasure (ν q)]
    (hmom : ∀ q, MemLp id (ENNReal.ofReal (2 * α * γ)) (ν q)) (k : Fin n) :
    let p := 2 * α * (γ - 1)
    (∑ j : Fin m, |a j k| ^ (2 * α) * ∫ z, |z| ^ (2 * α) ∂(ν (j, k))) *
        (∑ i : Fin m, |a i k| ^ p * ∫ z, |z| ^ p ∂(ν (i, k))) ≤
      (m : ℝ) * ∑ j : Fin m, |a j k| ^ (2 * α * γ) * ∫ z, |z| ^ (2 * α * γ) ∂(ν (j, k)) := by
  intro p
  have hγ0 : 0 < γ := by linarith
  have hq0 : 0 < 2 * α := by linarith
  have hp0 : 0 < p := by dsimp only [p]; nlinarith
  have hm_pos : (0 : ℝ) < m := by positivity
  set M_s : Fin m → ℝ := fun j ↦ |a j k| ^ (2 * α * γ) * ∫ z, |z| ^ (2 * α * γ) ∂(ν (j, k))
  set M_2α : Fin m → ℝ := fun j ↦ |a j k| ^ (2 * α) * ∫ z, |z| ^ (2 * α) ∂(ν (j, k))
  set M_p : Fin m → ℝ := fun i ↦ |a i k| ^ p * ∫ z, |z| ^ p ∂(ν (i, k))
  have hMs_nn : ∀ j : Fin m, 0 ≤ M_s j := fun _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have h1_pt : ∀ j : Fin m, M_2α j ≤ (M_s j) ^ (1 / γ) := fun j ↦ by
    have h := moment_rpow_le_rpow_moment hq0 (by nlinarith : 2 * α ≤ 2 * α * γ) (a j k)
      (hmom (j, k))
    rwa [show (2 * α) / (2 * α * γ) = 1 / γ by field_simp] at h
  have h2_pt : ∀ i : Fin m, M_p i ≤ (M_s i) ^ ((γ - 1) / γ) := fun i ↦ by
    have h := moment_rpow_le_rpow_moment hp0 (by dsimp only [p]; nlinarith : p ≤ 2 * α * γ)
      (a i k) (hmom (i, k))
    rwa [show p / (2 * α * γ) = (γ - 1) / γ by dsimp only [p]; field_simp] at h
  have hb1 : ∑ j : Fin m, M_2α j ≤ (m : ℝ) ^ (1 - 1 / γ) * (∑ j : Fin m, M_s j) ^ (1 / γ) :=
    (Finset.sum_le_sum fun j _ ↦ h1_pt j).trans
      (sum_rpow_le_card_rpow_mul_sum_rpow hm (by positivity)
        ((div_le_one hγ0).mpr (by linarith)) hMs_nn)
  have hb2 : ∑ i : Fin m, M_p i ≤
      (m : ℝ) ^ (1 - (γ - 1) / γ) * (∑ i : Fin m, M_s i) ^ ((γ - 1) / γ) :=
    (Finset.sum_le_sum fun i _ ↦ h2_pt i).trans
      (sum_rpow_le_card_rpow_mul_sum_rpow hm (div_pos (by linarith) hγ0)
        ((div_le_one hγ0).mpr (by linarith)) hMs_nn)
  have hm_exp : (m : ℝ) ^ (1 - 1 / γ) * (m : ℝ) ^ (1 - (γ - 1) / γ) = (m : ℝ) := by
    rw [← Real.rpow_add hm_pos, show (1 - 1 / γ) + (1 - (γ - 1) / γ) = 1 by field_simp; ring,
      Real.rpow_one]
  set Sk := ∑ j : Fin m, M_s j
  have hSk_nn : 0 ≤ Sk := Finset.sum_nonneg fun j _ ↦ hMs_nn j
  have hSk_exp : Sk ^ (1 / γ) * Sk ^ ((γ - 1) / γ) = Sk := by
    rcases eq_or_lt_of_le hSk_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity), zero_mul]
    · rw [← Real.rpow_add hpos, show 1 / γ + (γ - 1) / γ = 1 by field_simp; ring, Real.rpow_one]
  calc (∑ j : Fin m, M_2α j) * (∑ i : Fin m, M_p i)
      ≤ ((m : ℝ) ^ (1 - 1 / γ) * Sk ^ (1 / γ)) *
          ((m : ℝ) ^ (1 - (γ - 1) / γ) * Sk ^ ((γ - 1) / γ)) :=
        mul_le_mul hb1 hb2
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
          (by positivity)
    _ = ((m : ℝ) ^ (1 - 1 / γ) * (m : ℝ) ^ (1 - (γ - 1) / γ)) *
          (Sk ^ (1 / γ) * Sk ^ ((γ - 1) / γ)) := by ring
    _ = (m : ℝ) * Sk := by rw [hm_exp, hSk_exp]

private lemma integral_coord_bound_rpow_pi {m n : ℕ} (hm : 1 ≤ m)
    {α γ : ℝ} (hα : 1 ≤ α) (hγ : 2 ≤ γ) (a : Fin m → Fin n → ℝ)
    (ν : Fin m × Fin n → Measure ℝ) [∀ q, IsProbabilityMeasure (ν q)]
    (hmean : ∀ q, ∫ z, z ∂(ν q) = 0)
    (hmom : ∀ q, MemLp id (ENNReal.ofReal (2 * α * γ)) (ν q))
    (q : Fin m × Fin n) :
    let p := 2 * α * (γ - 1)
    let K₁ := γ * 2 ^ (γ - 1)
    let R := rosenthalExplicitConst * rosenthalOrderScale p
    let S' : (Fin m × Fin n → ℝ) → ℝ := fun x ↦ ∑ i ∈ Finset.univ.erase q.1, a i q.2 * x (i, q.2)
    let D : (Fin m × Fin n → ℝ) → ℝ → ℝ := fun x y ↦
      K₁ * |a q.1 q.2| ^ γ * |x q| ^ γ + K₁ * |a q.1 q.2| ^ γ * |y| ^ γ +
        K₁ * |a q.1 q.2| * |x q| * |S' x| ^ (γ - 1) +
        K₁ * |a q.1 q.2| * |y| * |S' x| ^ (γ - 1)
    Integrable (fun x ↦ ∫ y, (D x y) ^ (2 * α) ∂(ν q)) (Measure.pi ν) ∧
    ∫ x, ∫ y, (D x y) ^ (2 * α) ∂(ν q) ∂Measure.pi ν ≤
      4 ^ (2 * α - 1) * K₁ ^ (2 * α) *
        (2 * (|a q.1 q.2| ^ (2 * α * γ) * ∫ z, |z| ^ (2 * α * γ) ∂(ν q)) +
          4 * R ^ p * (m : ℝ) ^ (α * (γ - 1) - 1) *
            (|a q.1 q.2| ^ (2 * α) * ∫ z, |z| ^ (2 * α) ∂(ν q)) *
            ∑ i : Fin m, |a i q.2| ^ p * ∫ z, |z| ^ p ∂(ν (i, q.2))) := by
  intro p K₁ R S' D
  rcases q with ⟨j, k⟩
  set P := Measure.pi ν
  have hγ0 : 0 < γ := by linarith
  have hq0 : 0 < 2 * α := by linarith
  have hp0 : 0 < p := by dsimp only [p]; nlinarith
  have hs0 : 0 < 2 * α * γ := by positivity
  have hK1_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  have hcoord_s : ∀ q' : Fin m × Fin n,
      MemLp (fun x : Fin m × Fin n → ℝ ↦ x q') (ENNReal.ofReal (2 * α * γ)) P :=
    fun q' ↦ (hmom q').comp_measurePreserving (measurePreserving_eval ν q')
  have hy_γ_mem : MemLp (fun y : ℝ ↦ |y| ^ γ) (ENNReal.ofReal (2 * α)) (ν (j, k)) := by
    have h := memLp_rpow_of_memLp hγ0 hs0 (fun _ ↦ abs_nonneg _) (memLp_abs (hmom (j, k)))
    rwa [show (2 * α * γ) / γ = 2 * α by field_simp] at h
  have hy_1_mem : MemLp (fun y : ℝ ↦ |y|) (ENNReal.ofReal (2 * α)) (ν (j, k)) :=
    (memLp_abs (hmom (j, k))).mono_exponent (ENNReal.ofReal_le_ofReal (by nlinarith))
  have hD_mem_y : ∀ x, MemLp (D x) (ENNReal.ofReal (2 * α)) (ν (j, k)) := fun x ↦ by
    dsimp only [D]
    exact (((memLp_const _).add (hy_γ_mem.const_mul _)).add (memLp_const _)).add
      ((hy_1_mem.const_mul _).mul_const _)
  have hD0 : ∀ x y, 0 ≤ D x y := fun _ _ ↦ by dsimp only [D]; positivity
  have hD2α_int_y : ∀ x, Integrable (fun y ↦ (D x y) ^ (2 * α)) (ν (j, k)) := fun x ↦
    integrable_rpow_of_memLp hq0 (ae_of_all _ fun y ↦ hD0 x y) (hD_mem_y x)
  have hx_s_int : Integrable (fun x : Fin m × Fin n → ℝ ↦ |x (j, k)| ^ (2 * α * γ)) P :=
    integrable_rpow_of_memLp hs0 (ae_of_all _ fun _ ↦ abs_nonneg _) (memLp_abs (hcoord_s (j, k)))
  have hy_s_int : Integrable (fun y : ℝ ↦ |y| ^ (2 * α * γ)) (ν (j, k)) :=
    integrable_rpow_of_memLp hs0 (ae_of_all _ fun _ ↦ abs_nonneg _) (memLp_abs (hmom (j, k)))
  have hy_2α_int : Integrable (fun y : ℝ ↦ |y| ^ (2 * α)) (ν (j, k)) :=
    integrable_rpow_of_memLp hq0 (ae_of_all _ fun _ ↦ abs_nonneg _) hy_1_mem
  have hS'_meas : Measurable S' :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply (i, k))
  have hS'_Lp : MemLp S' (ENNReal.ofReal p) P :=
    memLp_finsetSum (Finset.univ.erase j) fun i _ ↦
      (((hcoord_s (i, k)).mono_exponent
        (ENNReal.ofReal_le_ofReal (by dsimp only [p]; nlinarith))).const_mul (a i k))
  have hS'_p_int : Integrable (fun x ↦ |S' x| ^ p) P :=
    integrable_rpow_of_memLp hp0 (ae_of_all _ fun _ ↦ abs_nonneg _) (memLp_abs hS'_Lp)
  have hmp_upd := TauCeti.measurePreserving_update_prod_pi ν (j, k)
  have hprod_S'_y : Integrable
      (fun w : (Fin m × Fin n → ℝ) × ℝ ↦ |S' w.1| ^ p * |w.2| ^ (2 * α))
      (P.prod (ν (j, k))) := hS'_p_int.mul_prod hy_2α_int
  have hupd_eq : ∀ w : (Fin m × Fin n → ℝ) × ℝ,
      |Function.update w.1 (j, k) w.2 (j, k)| ^ (2 * α) *
          |S' (Function.update w.1 (j, k) w.2)| ^ p =
        |S' w.1| ^ p * |w.2| ^ (2 * α) := fun w ↦ by
    have hS'_inv : S' (Function.update w.1 (j, k) w.2) = S' w.1 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (fun h ↦ (Finset.ne_of_mem_erase hi) (Prod.mk.inj h).1)]
    rw [Function.update_self, hS'_inv, mul_comm]
  have hx_S'_meas : Measurable
      (fun x : Fin m × Fin n → ℝ ↦ |x (j, k)| ^ (2 * α) * |S' x| ^ p) :=
    ((measurable_abs_comp (measurable_pi_apply (j, k))).pow_const (2 * α)).mul
      ((measurable_abs_comp hS'_meas).pow_const p)
  have hx_S'_int : Integrable
      (fun x : Fin m × Fin n → ℝ ↦ |x (j, k)| ^ (2 * α) * |S' x| ^ p) P :=
    integrable_of_comp_measurePreserving hmp_upd hx_S'_meas
      (hprod_S'_y.congr (ae_of_all _ fun w ↦ (hupd_eq w).symm))
  have hx_S'_eval : ∫ x, |x (j, k)| ^ (2 * α) * |S' x| ^ p ∂P =
      (∫ z, |z| ^ (2 * α) ∂(ν (j, k))) * ∫ x, |S' x| ^ p ∂P := by
    rw [← integral_comp_measurePreserving hmp_upd hx_S'_meas]
    simp_rw [hupd_eq]
    rw [integral_prod_mul (fun x : Fin m × Fin n → ℝ ↦ |S' x| ^ p)
      (fun z : ℝ ↦ |z| ^ (2 * α)), mul_comm]
  set M_s := |a j k| ^ (2 * α * γ) * ∫ z, |z| ^ (2 * α * γ) ∂(ν (j, k))
  set M_2α := |a j k| ^ (2 * α) * ∫ z, |z| ^ (2 * α) ∂(ν (j, k))
  set U : (Fin m × Fin n → ℝ) → ℝ → ℝ := fun x y ↦
    4 ^ (2 * α - 1) * K₁ ^ (2 * α) *
      (|a j k| ^ (2 * α * γ) * |x (j, k)| ^ (2 * α * γ) +
        |a j k| ^ (2 * α * γ) * |y| ^ (2 * α * γ) +
        |a j k| ^ (2 * α) * (|x (j, k)| ^ (2 * α) * |S' x| ^ p) +
        |a j k| ^ (2 * α) * |y| ^ (2 * α) * |S' x| ^ p)
  have hD_le_U : ∀ x y, (D x y) ^ (2 * α) ≤ U x y := fun x y ↦ by
    have h4 := add_four_rpow_le (by linarith : 1 ≤ 2 * α)
      (by positivity : 0 ≤ K₁ * |a j k| ^ γ * |x (j, k)| ^ γ)
      (by positivity : 0 ≤ K₁ * |a j k| ^ γ * |y| ^ γ)
      (by positivity : 0 ≤ K₁ * |a j k| * |x (j, k)| * |S' x| ^ (γ - 1))
      (by positivity : 0 ≤ K₁ * |a j k| * |y| * |S' x| ^ (γ - 1))
    refine h4.trans_eq ?_
    have hpow1 : ∀ u : ℝ, 0 ≤ u → (u ^ γ) ^ (2 * α) = u ^ (2 * α * γ) := fun u hu ↦ by
      rw [← Real.rpow_mul hu]; congr 1; ring
    have hpow2 : ∀ u : ℝ, 0 ≤ u → (u ^ (γ - 1)) ^ (2 * α) = u ^ p := fun u hu ↦ by
      rw [← Real.rpow_mul hu]; dsimp only [p]; congr 1; ring
    dsimp only [U]
    repeat rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [hpow1 _ (abs_nonneg _), hpow1 _ (abs_nonneg _), hpow1 _ (abs_nonneg _),
      hpow2 _ (abs_nonneg _)]
    ring
  have hUy_eq : ∀ x, ∫ y, U x y ∂(ν (j, k)) =
      4 ^ (2 * α - 1) * K₁ ^ (2 * α) *
        (|a j k| ^ (2 * α * γ) * |x (j, k)| ^ (2 * α * γ) + M_s +
          |a j k| ^ (2 * α) * (|x (j, k)| ^ (2 * α) * |S' x| ^ p) +
          M_2α * |S' x| ^ p) := fun _ ↦ by
    dsimp only [U, M_s, M_2α]
    rw [integral_const_mul, integral_add_four (integrable_const _) (hy_s_int.const_mul _)
      (integrable_const _) ((hy_2α_int.const_mul _).mul_const _),
      integral_const, integral_const, probReal_univ, one_smul, one_smul,
      integral_const_mul, integral_mul_const, integral_const_mul]
  have hU_int_y : ∀ x, Integrable (U x) (ν (j, k)) := fun _ ↦ by
    dsimp only [U]
    exact ((((integrable_const _).add (hy_s_int.const_mul _)).add (integrable_const _)).add
      ((hy_2α_int.const_mul _).mul_const _)).const_mul _
  have hUx_int : Integrable (fun x ↦ ∫ y, U x y ∂(ν (j, k))) P := by
    simp_rw [hUy_eq]
    exact ((((hx_s_int.const_mul _).add (integrable_const _)).add
      (hx_S'_int.const_mul _)).add (hS'_p_int.const_mul _)).const_mul _
  have hD_meas_prod :
      Measurable (fun w : (Fin m × Fin n → ℝ) × ℝ ↦ (D w.1 w.2) ^ (2 * α)) :=
    ((((measurable_const.mul
        ((measurable_abs_comp ((measurable_pi_apply (j, k)).comp measurable_fst)).pow_const γ)
      ).add (measurable_const.mul ((measurable_abs_comp measurable_snd).pow_const γ))).add
      ((measurable_const.mul
        (measurable_abs_comp ((measurable_pi_apply (j, k)).comp measurable_fst))).mul
        ((measurable_abs_comp (hS'_meas.comp measurable_fst)).pow_const (γ - 1)))).add
      ((measurable_const.mul (measurable_abs_comp measurable_snd)).mul
        ((measurable_abs_comp (hS'_meas.comp measurable_fst)).pow_const (γ - 1)))).pow_const
      (2 * α)
  have hDx_int : Integrable (fun x ↦ ∫ y, (D x y) ^ (2 * α) ∂(ν (j, k))) P :=
    hUx_int.mono' hD_meas_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg (hD0 x y) (2 * α))]
        exact integral_mono (hD2α_int_y x) (hU_int_y x) (hD_le_U x))
  refine ⟨hDx_int, ?_⟩
  have hstep1 : ∫ x, ∫ y, (D x y) ^ (2 * α) ∂(ν (j, k)) ∂P ≤
      ∫ x, ∫ y, U x y ∂(ν (j, k)) ∂P :=
    integral_mono hDx_int hUx_int fun x ↦ integral_mono (hD2α_int_y x) (hU_int_y x) (hD_le_U x)
  have hstep2 : ∫ x, ∫ y, U x y ∂(ν (j, k)) ∂P =
      4 ^ (2 * α - 1) * K₁ ^ (2 * α) * (2 * M_s + 2 * M_2α * ∫ x, |S' x| ^ p ∂P) := by
    simp_rw [hUy_eq]
    rw [integral_const_mul, integral_add_four (hx_s_int.const_mul _) (integrable_const _)
      (hx_S'_int.const_mul _) (hS'_p_int.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_const_mul, hx_S'_eval, integral_const_mul]
    have hx_s_eval : ∫ x, |x (j, k)| ^ (2 * α * γ) ∂P = ∫ z, |z| ^ (2 * α * γ) ∂(ν (j, k)) :=
      integral_comp_measurePreserving (measurePreserving_eval ν (j, k))
        ((measurable_abs_comp measurable_id).pow_const (2 * α * γ))
    rw [hx_s_eval]; dsimp only [M_s, M_2α]; ring
  have hros_S' := integral_abs_sum_erase_rpow_le_pi hm hα hγ a ν hmean hmom j k
  have hM2α_nn : 0 ≤ M_2α :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  refine hstep1.trans (hstep2.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have hmul := mul_le_mul_of_nonneg_left hros_S' (mul_nonneg zero_le_two hM2α_nn)
  linarith

private lemma concentration_sum_rpow_pi {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {α γ : ℝ} (hα : 1 ≤ α) (hγ : 2 ≤ γ) (a : Fin m → Fin n → ℝ)
    (ν : Fin m × Fin n → Measure ℝ) [∀ q, IsProbabilityMeasure (ν q)]
    (hmean : ∀ q, ∫ z, z ∂(ν q) = 0)
    (hmom : ∀ q, MemLp id (ENNReal.ofReal (2 * α * γ)) (ν q)) :
    let f : (Fin m × Fin n → ℝ) → ℝ := fun x ↦ ∑ k : Fin n, |∑ i : Fin m, a i k * x (i, k)| ^ γ
    let p := 2 * α * (γ - 1)
    let K₁ := γ * 2 ^ (γ - 1)
    let R := rosenthalExplicitConst * rosenthalOrderScale p
    let C := 2 * (8 * α) ^ α * 4 ^ (2 * α - 1) * K₁ ^ (2 * α) * (2 + 4 * R ^ p)
    ∫ x, |f x - ∫ y, f y ∂Measure.pi ν| ^ (2 * α) ∂Measure.pi ν ≤
      C * (m : ℝ) ^ (α * γ - 1) * (n : ℝ) ^ (α - 1) *
        ∑ j : Fin m, ∑ k : Fin n, |a j k| ^ (2 * α * γ) * ∫ z, |z| ^ (2 * α * γ) ∂(ν (j, k)) := by
  intro f p K₁ R C
  set P := Measure.pi ν
  have hα0 : 0 < α := by linarith
  have hγ0 : 0 < γ := by linarith
  have hq0 : 0 < 2 * α := by linarith
  have hp2 : 2 ≤ p := by dsimp only [p]; nlinarith
  have hs0 : 0 < 2 * α * γ := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hK1_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  have hR_pos : 0 < R := mul_pos rosenthalExplicitConst_pos (rosenthalOrderScale_pos hp2)
  have hf_meas : Measurable f :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_abs_comp (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (measurable_pi_apply (i, k)))).pow_const γ
  have hcoord_s : ∀ q : Fin m × Fin n,
      MemLp (fun x : Fin m × Fin n → ℝ ↦ x q) (ENNReal.ofReal (2 * α * γ)) P :=
    fun q ↦ (hmom q).comp_measurePreserving (measurePreserving_eval ν q)
  have hf_mem : MemLp f (ENNReal.ofReal (2 * α)) P := by
    refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
    have hlin : MemLp (fun x : Fin m × Fin n → ℝ ↦ |∑ i : Fin m, a i k * x (i, k)|)
        (ENNReal.ofReal (2 * α * γ)) P :=
      memLp_abs (memLp_finsetSum Finset.univ fun i _ ↦ (hcoord_s (i, k)).const_mul (a i k))
    have hpow := memLp_rpow_of_memLp hγ0 hs0 (fun _ ↦ abs_nonneg _) hlin
    rwa [show (2 * α * γ) / γ = 2 * α by field_simp] at hpow
  obtain ⟨hW_int, hefs⟩ := integral_abs_sub_mean_rpow_two_mul_le_pi ν hα hf_meas hf_mem
  set S' : Fin m → Fin n → (Fin m × Fin n → ℝ) → ℝ :=
    fun j k x ↦ ∑ i ∈ Finset.univ.erase j, a i k * x (i, k)
  set D : Fin m × Fin n → (Fin m × Fin n → ℝ) → ℝ → ℝ := fun q x y ↦
    K₁ * |a q.1 q.2| ^ γ * |x q| ^ γ + K₁ * |a q.1 q.2| ^ γ * |y| ^ γ +
      K₁ * |a q.1 q.2| * |x q| * |S' q.1 q.2 x| ^ (γ - 1) +
      K₁ * |a q.1 q.2| * |y| * |S' q.1 q.2 x| ^ (γ - 1)
  have hw_rpow_le : ∀ (q : Fin m × Fin n) (x : Fin m × Fin n → ℝ),
      (∫ y, (f x - f (Function.update x q y)) ^ 2 ∂(ν q)) ^ α ≤
        ∫ y, (D q x y) ^ (2 * α) ∂(ν q) := fun q x ↦ by
    have hy_1 : MemLp (fun y : ℝ ↦ |y|) (ENNReal.ofReal (2 * α)) (ν q) :=
      (memLp_abs (hmom q)).mono_exponent (ENNReal.ofReal_le_ofReal (by nlinarith))
    have hy_γ : MemLp (fun y : ℝ ↦ |y| ^ γ) (ENNReal.ofReal (2 * α)) (ν q) := by
      have h := memLp_rpow_of_memLp hγ0 hs0 (fun _ ↦ abs_nonneg _) (memLp_abs (hmom q))
      rwa [show (2 * α * γ) / γ = 2 * α by field_simp] at h
    have hD_mem : MemLp (D q x) (ENNReal.ofReal (2 * α)) (ν q) :=
      (((memLp_const _).add (hy_γ.const_mul _)).add (memLp_const _)).add
        ((hy_1.const_mul _).mul_const _)
    have hD0 : ∀ y, 0 ≤ D q x y := fun _ ↦ by dsimp only [D]; positivity
    have hD2_int : Integrable (fun y ↦ (D q x y) ^ 2) (ν q) := by
      have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * α) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      simpa using (hD_mem.mono_exponent h2).integrable_sq
    have hD2α_int : Integrable (fun y ↦ ((D q x y) ^ 2) ^ α) (ν q) :=
      (integrable_rpow_of_memLp hq0 (ae_of_all _ hD0) hD_mem).congr
        (ae_of_all _ fun y ↦ by
          dsimp only; rw [← Real.rpow_natCast, ← Real.rpow_mul (hD0 y)]; push_cast; ring_nf)
    have hdiff := sum_rpow_linear_update_abs_le hγ a q x
    have hf2_y : Integrable (fun y ↦ (f x - f (Function.update x q y)) ^ 2) (ν q) :=
      hD2_int.mono' (((measurable_const.sub (hf_meas.comp (measurable_update x))).pow_const
        (2 : ℕ)).aestronglyMeasurable) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdiff y) 2)
    have h1 := integral_mono hf2_y hD2_int fun y ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdiff y) 2
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) h1 hα0.le).trans
      ((rpow_integral_le_integral_rpow hα (ae_of_all _ fun _ ↦ sq_nonneg _) hD2_int
        hD2α_int).trans_eq (integral_congr_ae (ae_of_all _ fun y ↦ ?_)))
    dsimp only; rw [← Real.rpow_natCast, ← Real.rpow_mul (hD0 y)]; push_cast; ring_nf
  set M_s : Fin m → Fin n → ℝ :=
    fun j k ↦ |a j k| ^ (2 * α * γ) * ∫ z, |z| ^ (2 * α * γ) ∂(ν (j, k))
  set M_2α : Fin m → Fin n → ℝ :=
    fun j k ↦ |a j k| ^ (2 * α) * ∫ z, |z| ^ (2 * α) ∂(ν (j, k))
  set M_p : Fin m → Fin n → ℝ :=
    fun j k ↦ |a j k| ^ p * ∫ z, |z| ^ p ∂(ν (j, k))
  have hcoord_bound := integral_coord_bound_rpow_pi hm hα hγ a ν hmean hmom
  have hW_le_sum : ∫ x,
      (∑ q : Fin m × Fin n, ∫ y, (f x - f (Function.update x q y)) ^ 2 ∂(ν q)) ^ α ∂P ≤
        (m * n : ℝ) ^ (α - 1) *
          ∑ q : Fin m × Fin n, ∫ x, ∫ y, (D q x y) ^ (2 * α) ∂(ν q) ∂P := by
    have hpt : ∀ x : Fin m × Fin n → ℝ,
        (∑ q : Fin m × Fin n, ∫ y, (f x - f (Function.update x q y)) ^ 2 ∂(ν q)) ^ α ≤
          (m * n : ℝ) ^ (α - 1) * ∑ q : Fin m × Fin n, ∫ y, (D q x y) ^ (2 * α) ∂(ν q) :=
      fun x ↦ by
        have h1 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
          (Finset.univ : Finset (Fin m × Fin n)) hα
          (f := fun q ↦ ∫ y, (f x - f (Function.update x q y)) ^ 2 ∂(ν q))
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun q _ ↦ hw_rpow_le q x) (by positivity))
    have hrhs_int : Integrable
        (fun x ↦ (m * n : ℝ) ^ (α - 1) *
          ∑ q : Fin m × Fin n, ∫ y, (D q x y) ^ (2 * α) ∂(ν q)) P :=
      (integrable_finsetSum Finset.univ fun q _ ↦ (hcoord_bound q).1).const_mul _
    refine (integral_mono hW_int hrhs_int hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦ (hcoord_bound q).1]
  set S_tot := ∑ j : Fin m, ∑ k : Fin n, M_s j k
  have hS_tot_nn : 0 ≤ S_tot := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hdouble_sum_le :
      (m * n : ℝ) ^ (α - 1) *
          ∑ q : Fin m × Fin n, ∫ x, ∫ y, (D q x y) ^ (2 * α) ∂(ν q) ∂P ≤
        4 ^ (2 * α - 1) * K₁ ^ (2 * α) * (2 + 4 * R ^ p) *
          (m : ℝ) ^ (α * γ - 1) * (n : ℝ) ^ (α - 1) * S_tot := by
    have hsum1 : ∑ q : Fin m × Fin n, ∫ x, ∫ y, (D q x y) ^ (2 * α) ∂(ν q) ∂P ≤
        4 ^ (2 * α - 1) * K₁ ^ (2 * α) *
          (2 * S_tot +
            4 * R ^ p * (m : ℝ) ^ (α * (γ - 1) - 1) *
              ∑ k : Fin n, (∑ j : Fin m, M_2α j k) * (∑ i : Fin m, M_p i k)) := by
      refine (Finset.sum_le_sum fun q _ ↦ (hcoord_bound q).2).trans_eq ?_
      change ∑ q : Fin m × Fin n, 4 ^ (2 * α - 1) * K₁ ^ (2 * α) *
          (2 * M_s q.1 q.2 +
            4 * R ^ p * (m : ℝ) ^ (α * (γ - 1) - 1) * M_2α q.1 q.2 *
              ∑ i : Fin m, M_p i q.2) = _
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      congr 1
      simp only [Finset.sum_add_distrib]
      have h1_eq : (∑ j : Fin m, ∑ k : Fin n, 2 * M_s j k) = 2 * S_tot := by
        dsimp only [S_tot]; simp_rw [← Finset.mul_sum]
      have h2_eq : (∑ j : Fin m, ∑ k : Fin n,
            4 * R ^ p * (m : ℝ) ^ (α * (γ - 1) - 1) * M_2α j k * ∑ i : Fin m, M_p i k) =
          4 * R ^ p * (m : ℝ) ^ (α * (γ - 1) - 1) *
            ∑ k : Fin n, (∑ j : Fin m, M_2α j k) * (∑ i : Fin m, M_p i k) := by
        rw [Finset.sum_comm]
        simp_rw [mul_assoc (4 * R ^ p * (m : ℝ) ^ (α * (γ - 1) - 1)), ← Finset.mul_sum,
          ← Finset.sum_mul]
      rw [h1_eq, h2_eq]
    have hsum2 : ∑ k : Fin n, (∑ j : Fin m, M_2α j k) * (∑ i : Fin m, M_p i k) ≤
        (m : ℝ) * S_tot := by
      calc ∑ k : Fin n, (∑ j : Fin m, M_2α j k) * (∑ i : Fin m, M_p i k)
          ≤ ∑ k : Fin n, (m : ℝ) * ∑ j : Fin m, M_s j k :=
            Finset.sum_le_sum fun k _ ↦ col_holder_moments_le hm hα hγ a ν hmom k
        _ = (m : ℝ) * S_tot := by rw [← Finset.mul_sum, Finset.sum_comm]
    have hm_pow_le : (m : ℝ) ^ (α - 1) ≤ (m : ℝ) ^ (α * γ - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by nlinarith)
    have hm_pow_eq : (m : ℝ) ^ (α - 1) * ((m : ℝ) ^ (α * (γ - 1) - 1) * (m : ℝ)) =
        (m : ℝ) ^ (α * γ - 1) := by
      rw [← Real.rpow_add_one hm_pos.ne', ← Real.rpow_add hm_pos]
      congr 1; ring
    have hmn_pow : (m * n : ℝ) ^ (α - 1) = (m : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1) :=
      Real.mul_rpow hm_pos.le hn_pos.le
    have hinner1 : 2 * S_tot +
          4 * R ^ p * (m : ℝ) ^ (α * (γ - 1) - 1) *
            ∑ k : Fin n, (∑ j : Fin m, M_2α j k) * (∑ i : Fin m, M_p i k) ≤
        2 * S_tot + 4 * R ^ p * (m : ℝ) ^ (α * (γ - 1) - 1) * ((m : ℝ) * S_tot) := by
      gcongr
    have hinner2 : 2 * (m : ℝ) ^ (α - 1) + 4 * R ^ p * (m : ℝ) ^ (α * γ - 1) ≤
        2 * (m : ℝ) ^ (α * γ - 1) + 4 * R ^ p * (m : ℝ) ^ (α * γ - 1) := by
      gcongr
    calc (m * n : ℝ) ^ (α - 1) *
            ∑ q : Fin m × Fin n, ∫ x, ∫ y, (D q x y) ^ (2 * α) ∂(ν q) ∂P
        ≤ (m : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1) *
            (4 ^ (2 * α - 1) * K₁ ^ (2 * α) *
              (2 * S_tot + 4 * R ^ p * (m : ℝ) ^ (α * (γ - 1) - 1) * ((m : ℝ) * S_tot))) := by
          rw [hmn_pow]
          exact mul_le_mul_of_nonneg_left
            (hsum1.trans (mul_le_mul_of_nonneg_left hinner1 (by positivity))) (by positivity)
      _ = 4 ^ (2 * α - 1) * K₁ ^ (2 * α) * (n : ℝ) ^ (α - 1) * S_tot *
            (2 * (m : ℝ) ^ (α - 1) + 4 * R ^ p * (m : ℝ) ^ (α * γ - 1)) := by
          linear_combination
            4 ^ (2 * α - 1) * K₁ ^ (2 * α) * (n : ℝ) ^ (α - 1) * S_tot * 4 * R ^ p * hm_pow_eq
      _ ≤ 4 ^ (2 * α - 1) * K₁ ^ (2 * α) * (n : ℝ) ^ (α - 1) * S_tot *
            (2 * (m : ℝ) ^ (α * γ - 1) + 4 * R ^ p * (m : ℝ) ^ (α * γ - 1)) :=
          mul_le_mul_of_nonneg_left hinner2 (by positivity)
      _ = 4 ^ (2 * α - 1) * K₁ ^ (2 * α) * (2 + 4 * R ^ p) *
            (m : ℝ) ^ (α * γ - 1) * (n : ℝ) ^ (α - 1) * S_tot := by ring
  refine hefs.trans ((mul_le_mul_of_nonneg_left (hW_le_sum.trans hdouble_sum_le)
    (by positivity)).trans_eq ?_)
  dsimp only [C, S_tot, M_s]; ring

/-- For every `α ≥ 1` and `γ ≥ 2`, there exists a constant `C ≥ 0` depending only on `α` and `γ`
such that for all real arrays `a : Fin m → Fin n → ℝ` and mutually independent centered random
variables `B : Fin m → Fin n → Ω → ℝ` in `L^{2 * α * γ}`, the `2 * α` central moment of
`X = ∑ k : Fin n, |∑ j : Fin m, a j k * B j k| ^ γ` is at most
`C * m ^ (α * γ - 1) * n ^ (α - 1) * ∑ j, ∑ k, |a j k| ^ (2 * α * γ) * E[|B j k| ^ (2 * α * γ)]`. -/
theorem exists_const_concentration_sum_rpow
    {α γ : ℝ} (hα : 1 ≤ α) (hγ : 2 ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {m n : ℕ} (a : Fin m → Fin n → ℝ) (B : Fin m → Fin n → Ω → ℝ),
        iIndepFun (Function.uncurry B) μ →
        (∀ j k, ∫ ω, B j k ω ∂μ = 0) →
        (∀ j k, MemLp (B j k) (ENNReal.ofReal (2 * α * γ)) μ) →
        let X : Ω → ℝ := fun ω ↦ ∑ k : Fin n, |∑ j : Fin m, a j k * B j k ω| ^ γ
        ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ^ (2 * α) ∂μ ≤
          C * (m : ℝ) ^ (α * γ - 1) * (n : ℝ) ^ (α - 1) *
            ∑ j : Fin m, ∑ k : Fin n,
              |a j k| ^ (2 * α * γ) * ∫ ω, |B j k ω| ^ (2 * α * γ) ∂μ := by
  set p : ℝ := 2 * α * (γ - 1)
  have hp2 : 2 ≤ p := by dsimp only [p]; nlinarith
  set K₁ : ℝ := γ * 2 ^ (γ - 1)
  set R : ℝ := rosenthalExplicitConst * rosenthalOrderScale p
  have hR_pos : 0 < R := mul_pos rosenthalExplicitConst_pos (rosenthalOrderScale_pos hp2)
  set C : ℝ := 2 * (8 * α) ^ α * 4 ^ (2 * α - 1) * K₁ ^ (2 * α) * (2 + 4 * R ^ p)
  have hC0 : 0 ≤ C := by dsimp only [C, K₁]; positivity
  refine ⟨C, hC0, ?_⟩
  intro Ω _ μ _ m n a B hindep hmean hmom X
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hX0 : X = fun _ ↦ 0 := by
      ext ω; simp [X, Real.zero_rpow (by linarith : γ ≠ 0)]
    simp [hX0, Real.zero_rpow (by linarith : 2 * α ≠ 0)]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hX0 : X = fun _ ↦ 0 := by ext ω; simp [X]
    simp [hX0, Real.zero_rpow (by linarith : 2 * α ≠ 0)]
  have hB_ae : ∀ q : Fin m × Fin n, AEMeasurable (Function.uncurry B q) μ :=
    fun q ↦ (hmom q.1 q.2).aemeasurable
  set ν : Fin m × Fin n → Measure ℝ := fun q ↦ μ.map (Function.uncurry B q)
  have hν_prob : ∀ q, IsProbabilityMeasure (ν q) :=
    fun q ↦ (Measure.isProbabilityMeasure_map_iff (hB_ae q)).mpr inferInstance
  set Φ : Ω → Fin m × Fin n → ℝ := fun ω q ↦ Function.uncurry B q ω
  have hΦ_ae : AEMeasurable Φ μ := AEMeasurable.of_eval hB_ae
  have hpi_eq : μ.map Φ = Measure.pi ν := hindep.map_fun_eq_pi_map hB_ae
  have hν_mean : ∀ q, ∫ z, z ∂(ν q) = 0 := fun q ↦
    (integral_map (hB_ae q) aestronglyMeasurable_id).trans (hmean q.1 q.2)
  have hν_mom : ∀ q, MemLp id (ENNReal.ofReal (2 * α * γ)) (ν q) := fun q ↦
    (memLp_map_measure_iff aestronglyMeasurable_id (hB_ae q)).mpr (hmom q.1 q.2)
  set f : (Fin m × Fin n → ℝ) → ℝ := fun x ↦ ∑ k : Fin n, |∑ i : Fin m, a i k * x (i, k)| ^ γ
  have hf_meas : Measurable f :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_abs_comp (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (measurable_pi_apply (i, k)))).pow_const γ
  set c : ℝ := ∫ y, f y ∂Measure.pi ν
  have hmean_eq : ∫ ω', X ω' ∂μ = c := by
    dsimp only [c]; rw [← hpi_eq, integral_map hΦ_ae hf_meas.aestronglyMeasurable]; rfl
  have hLHS : ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ^ (2 * α) ∂μ =
      ∫ x, |f x - c| ^ (2 * α) ∂Measure.pi ν := by
    have hg : Measurable (fun x ↦ |f x - c| ^ (2 * α)) :=
      (measurable_abs_comp (hf_meas.sub measurable_const)).pow_const (2 * α)
    rw [hmean_eq, ← hpi_eq, integral_map hΦ_ae hg.aestronglyMeasurable]; rfl
  have hRHS_term : ∀ j k, ∫ z, |z| ^ (2 * α * γ) ∂(ν (j, k)) =
      ∫ ω, |B j k ω| ^ (2 * α * γ) ∂μ := fun j k ↦ by
    have hg : Measurable (fun z : ℝ ↦ |z| ^ (2 * α * γ)) :=
      (measurable_abs_comp measurable_id).pow_const (2 * α * γ)
    exact integral_map (hB_ae (j, k)) hg.aestronglyMeasurable
  rw [hLHS]
  simp_rw [← hRHS_term]
  exact concentration_sum_rpow_pi hm_pos hn_pos hα hγ a ν hν_mean hν_mom

/-- Sequence formulation of `exists_const_concentration_sum_rpow` over `Finset.range n` and
`Finset.range m` for real sequences `a : ℕ → ℕ → ℝ` and mutually independent centered random
variables `B : ℕ → ℕ → Ω → ℝ` in `L^{2 * α * γ}`. -/
theorem exists_const_concentration_sum_range_rpow
    {α γ : ℝ} (hα : 1 ≤ α) (hγ : 2 ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (m n : ℕ) (a : ℕ → ℕ → ℝ) (B : ℕ → ℕ → Ω → ℝ),
        iIndepFun (Function.uncurry B) μ →
        (∀ j k, ∫ ω, B j k ω ∂μ = 0) →
        (∀ j k, MemLp (B j k) (ENNReal.ofReal (2 * α * γ)) μ) →
        let X : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, |∑ j ∈ Finset.range m, a j k * B j k ω| ^ γ
        ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ^ (2 * α) ∂μ ≤
          C * (m : ℝ) ^ (α * γ - 1) * (n : ℝ) ^ (α - 1) *
            ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range n,
              |a j k| ^ (2 * α * γ) * ∫ ω, |B j k ω| ^ (2 * α * γ) ∂μ := by
  obtain ⟨C, hC0, hC⟩ := exists_const_concentration_sum_rpow hα hγ
  refine ⟨C, hC0, ?_⟩
  intro Ω _ μ _ m n a B hindep hmean hmom X
  let a' : Fin m → Fin n → ℝ := fun j k ↦ a j k
  let B' : Fin m → Fin n → Ω → ℝ := fun j k ↦ B j k
  have hindep' : iIndepFun (Function.uncurry B') μ :=
    iIndepFun.precomp (g := Prod.map (Fin.val : Fin m → ℕ) (Fin.val : Fin n → ℕ))
      (Fin.val_injective.prodMap Fin.val_injective) hindep
  have h := hC a' B' hindep' (fun j k ↦ hmean j k) (fun j k ↦ hmom j k)
  have hX : X = fun ω ↦ ∑ k : Fin n, |∑ j : Fin m, a' j k * B' j k ω| ^ γ := by
    ext ω; dsimp only [X, a', B']
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Fin.sum_univ_eq_sum_range]
  have hR : (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range n,
        |a j k| ^ (2 * α * γ) * ∫ ω, |B j k ω| ^ (2 * α * γ) ∂μ) =
      ∑ j : Fin m, ∑ k : Fin n,
        |a' j k| ^ (2 * α * γ) * ∫ ω, |B' j k ω| ^ (2 * α * γ) ∂μ := by
    dsimp only [a', B']
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Fin.sum_univ_eq_sum_range]
  rwa [hX, hR]

end PowerSumConcentration

end Papers.arxiv_2502_06711
