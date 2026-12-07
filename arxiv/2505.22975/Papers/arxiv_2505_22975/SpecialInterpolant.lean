module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Goldstein, Piotr Hajłasz,
   "$C^2$-Lusin approximation of convex functions: one variable case",
   arXiv:2505.22975 (v2), https://arxiv.org/abs/2505.22975v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.HermiteConvex
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Cofinite

import PaperLib.Analysis.Calculus.WhitneyOneDim
import PaperLib.Analysis.Real.IntervalComponents
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tent-Density $C^2$ Convex Interpolation and Cofinite $C^2$ Convergence

This module formalizes the local tent-density interpolation and cofinite $C^2$ convergence
estimates of Section 2.1 ("Proof of a special case") of Paweł Goldstein and Piotr Hajłasz,
*"$C^2$-Lusin approximation of convex functions: one variable case"* (`arXiv:2505.22975v2`):

1. **One-sided endpoint integral average supremum (`endpointAvgMax`)**: the quantity
   `max (sup_{x ∈ (0, b - a]} (1 / x) ∫_a^{a + x} h) (sup_{x ∈ (0, b - a]} (1 / x) ∫_{b - x}^b h)`
   controlling the second derivative of the tent-density interpolant.
2. **Tent-density $C^2$ convex interpolant (`specialInterpolant`, `lemmaT5`)**: on `[a, b]`
   (`a < b`), given boundary values `y₀, y₁`, slopes `d₀, d₁`, and nonnegative integrable curvature
   `h` satisfying `d₁ - d₀ = ∫_a^b h(t) dt` and `y₁ - y₀ = d₀ (b - a) + ∫_a^b h(t) (b - t) dt`
   with bounded one-sided endpoint averages, `specialInterpolant a b y₀ d₀ y₁ d₁` is globally
   `ContDiff ℝ 2`, globally convex on `ℝ`, matches `(y₀, d₀, 0)` at `a` and `(y₁, d₁, 0)` at `b`,
   and satisfies `0 ≤ u_i'' ≤ 4 * endpointAvgMax h a b` on `[a, b]`.
3. **Uniform $C^2$ convergence on complementary intervals (`corollaryT6`)**: across pairwise
   disjoint subintervals `[a_i i, b_i i] ⊆ [α, β] ⊂ (a, b)` where `u''(a_i i) = u''(b_i i) = 0`
   and `h(a_i i) = h(b_i i) = 0` with uniform one-sided endpoint average convergence, the
   interpolants `u_i i := specialInterpolant (a_i i) (b_i i) (u (a_i i)) (u' (a_i i)) ...`
   satisfy `sup_{[a_i, b_i]} |u_i''| → 0`, `sup_{[a_i, b_i]} |u''| → 0`, and full $C^2$ sup-norm
   convergence `sup_{[a_i, b_i]} (|u_i - u| + |(u_i - u)'| + |(u_i - u)''|) → 0` along
   `Filter.cofinite`.

## Main declarations

* `Papers.arxiv_2505_22975.endpointAvgMax`, `Papers.arxiv_2505_22975.endpointAvgMax_def`.
* `Papers.arxiv_2505_22975.specialInterpolant`,
  `Papers.arxiv_2505_22975.specialInterpolant_def`,
  `Papers.arxiv_2505_22975.triangleDensity_le_four_mul_of_integral_le`,
  `Papers.arxiv_2505_22975.lemmaT5`.
* `Papers.arxiv_2505_22975.corollaryT6`.
* `Papers.arxiv_2505_22975.lemmaT5_nonvacuity`.

## Source correspondence

Corresponds to `GHN_v3_May_2025.tex`, Section 2.1:
* `\eqref{eq13}`: `Papers.arxiv_2505_22975.endpointAvgMax`.
* `\eqref{eq15}`–`\eqref{eq17}` and `\label{T5}`: `Papers.arxiv_2505_22975.specialInterpolant`,
  `Papers.arxiv_2505_22975.triangleDensity_le_four_mul_of_integral_le`,
  `Papers.arxiv_2505_22975.lemmaT5`.
* `\label{T6}` (`\eqref{eq19}`, `\eqref{eq18}`): `Papers.arxiv_2505_22975.corollaryT6`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2505_22975

/-! ### 1. One-Sided Endpoint Averages and Tent-Density Interpolation -/

/-- Maximum of the one-sided endpoint integral averages of `h` over `(a, a + x]` and
`[b - x, b)` for `0 < x ≤ b - a`. -/
noncomputable def endpointAvgMax (h : ℝ → ℝ) (a b : ℝ) : ℝ :=
  max
    (sSup ((fun x ↦ (1 / x) * ∫ t in a..(a + x), h t) '' Set.Ioc 0 (b - a)))
    (sSup ((fun x ↦ (1 / x) * ∫ t in (b - x)..b, h t) '' Set.Ioc 0 (b - a)))

/-- Definitional unfolding of `endpointAvgMax`. -/
theorem endpointAvgMax_def (h : ℝ → ℝ) (a b : ℝ) :
    endpointAvgMax h a b =
      max
        (sSup ((fun x ↦ (1 / x) * ∫ t in a..(a + x), h t) '' Set.Ioc 0 (b - a)))
        (sSup ((fun x ↦ (1 / x) * ∫ t in (b - x)..b, h t) '' Set.Ioc 0 (b - a))) := by
  rw [endpointAvgMax]

/-- Explicit $C^2$ convex interpolant on `[a, b]` matching `(y₀, d₀, 0)` at `a` and
`(y₁, d₁, 0)` at `b` via a shifted symmetric tent second-derivative density when `d₀ < d₁` and
an affine function when `d₀ = d₁`. -/
noncomputable def specialInterpolant (a b y₀ d₀ y₁ d₁ x : ℝ) : ℝ :=
  if d₀ < d₁ then
    Real.trianglePrimitive (b - a) y₀ d₀ (d₁ - d₀)
      ((b - a) - (y₁ - y₀ - d₀ * (b - a)) / (d₁ - d₀)) (x - a)
  else
    y₀ + d₀ * (x - a)

/-- Definitional unfolding of `specialInterpolant`. -/
theorem specialInterpolant_def (a b y₀ d₀ y₁ d₁ x : ℝ) :
    specialInterpolant a b y₀ d₀ y₁ d₁ x =
      if d₀ < d₁ then
        Real.trianglePrimitive (b - a) y₀ d₀ (d₁ - d₀)
          ((b - a) - (y₁ - y₀ - d₀ * (b - a)) / (d₁ - d₀)) (x - a)
      else
        y₀ + d₀ * (x - a) := by
  rw [specialInterpolant]

/-- Formula for `specialInterpolant` when `d₀ < d₁`. -/
@[simp, grind =]
theorem specialInterpolant_of_lt {a b y₀ d₀ y₁ d₁ : ℝ} (hd : d₀ < d₁) (x : ℝ) :
    specialInterpolant a b y₀ d₀ y₁ d₁ x =
      Real.trianglePrimitive (b - a) y₀ d₀ (d₁ - d₀)
        ((b - a) - (y₁ - y₀ - d₀ * (b - a)) / (d₁ - d₀)) (x - a) := by
  rw [specialInterpolant_def]
  split_ifs
  rfl

/-- Formula for `specialInterpolant` when `¬ (d₀ < d₁)`. -/
@[simp, grind =]
theorem specialInterpolant_of_not_lt {a b y₀ d₀ y₁ d₁ : ℝ} (hd : ¬ d₀ < d₁) (x : ℝ) :
    specialInterpolant a b y₀ d₀ y₁ d₁ x = y₀ + d₀ * (x - a) := by
  rw [specialInterpolant_def]
  split_ifs
  rfl

private lemma integral_pos_mul_of_integral_pos {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume 0 c) (hg_nonneg : ∀ t ∈ Set.Icc 0 c, 0 ≤ g t)
    (hg_pos : 0 < ∫ t in (0 : ℝ)..c, g t) :
    0 < ∫ t in (0 : ℝ)..c, t * g t := by
  have htg_int : IntervalIntegrable (fun t ↦ t * g t) volume 0 c :=
    hg_int.continuousOn_mul continuousOn_id
  have htg_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 c)] fun t ↦ t * g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg ht.1.le (hg_nonneg t ⟨ht.1.le, ht.2⟩)
  have htg_nn : 0 ≤ ∫ t in (0 : ℝ)..c, t * g t :=
    intervalIntegral.integral_nonneg hc.le fun t ht ↦ mul_nonneg ht.1 (hg_nonneg t ht)
  refine lt_of_le_of_ne htg_nn fun hzero ↦ ?_
  have hae0 : (fun t ↦ t * g t) =ᵐ[volume.restrict (Set.Ioc 0 c)] 0 := by
    rw [intervalIntegral.integral_of_le hc.le] at hzero
    exact (integral_eq_zero_iff_of_nonneg_ae htg_nonneg htg_int.1).mp hzero.symm
  have hg_ae0 : g =ᵐ[volume.restrict (Set.Ioc 0 c)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae0] with t ht hmul
    exact (mul_eq_zero.mp hmul).resolve_left ht.1.ne'
  have hg0 : ∫ t in (0 : ℝ)..c, g t = 0 := by
    rw [intervalIntegral.integral_of_le hc.le]
    exact integral_eq_zero_of_ae hg_ae0
  linarith

private lemma endpointAvg_bounds_of_le {a b M : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh_int : IntervalIntegrable h volume a b) (hh_le : ∀ t ∈ Set.Icc a b, h t ≤ M) :
    BddAbove ((fun x ↦ (1 / x) * ∫ t in a..(a + x), h t) '' Set.Ioc 0 (b - a)) ∧
    BddAbove ((fun x ↦ (1 / x) * ∫ t in (b - x)..b, h t) '' Set.Ioc 0 (b - a)) ∧
    endpointAvgMax h a b ≤ M := by
  have hL : ∀ y ∈ (fun x ↦ (1 / x) * ∫ t in a..(a + x), h t) '' Set.Ioc 0 (b - a), y ≤ M := by
    rintro _ ⟨x, hx, rfl⟩
    have ha_le : a ≤ a + x := le_add_of_nonneg_right hx.1.le
    have hsub : Set.Icc a (a + x) ⊆ Set.Icc a b := fun t ht ↦ ⟨ht.1, by linarith [ht.2, hx.2]⟩
    have hint : IntervalIntegrable h volume a (a + x) :=
      hh_int.mono_set (by rw [Set.uIcc_of_le ha_le, Set.uIcc_of_le hab.le]; exact hsub)
    have hmono := intervalIntegral.integral_mono_on ha_le hint intervalIntegrable_const
      fun t ht ↦ hh_le t (hsub ht)
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (one_div_nonneg.mpr hx.1.le)
    have hx0 : x ≠ 0 := hx.1.ne'
    exact hmul.trans_eq (by field_simp)
  have hR : ∀ y ∈ (fun x ↦ (1 / x) * ∫ t in (b - x)..b, h t) '' Set.Ioc 0 (b - a), y ≤ M := by
    rintro _ ⟨x, hx, rfl⟩
    have hbx_le : b - x ≤ b := sub_le_self b hx.1.le
    have hsub : Set.Icc (b - x) b ⊆ Set.Icc a b := fun t ht ↦ ⟨by linarith [ht.1, hx.2], ht.2⟩
    have hint : IntervalIntegrable h volume (b - x) b :=
      hh_int.mono_set (by rw [Set.uIcc_of_le hbx_le, Set.uIcc_of_le hab.le]; exact hsub)
    have hmono := intervalIntegral.integral_mono_on hbx_le hint intervalIntegrable_const
      fun t ht ↦ hh_le t (hsub ht)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, mul_comm] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (one_div_nonneg.mpr hx.1.le)
    have hx0 : x ≠ 0 := hx.1.ne'
    exact hmul.trans_eq (by field_simp)
  have hne : (Set.Ioc 0 (b - a)).Nonempty := ⟨b - a, ⟨sub_pos.mpr hab, le_rfl⟩⟩
  refine ⟨⟨M, hL⟩, ⟨M, hR⟩, ?_⟩
  rw [endpointAvgMax_def]
  exact max_le (csSup_le (hne.image _) hL) (csSup_le (hne.image _) hR)

private lemma triangleDensity_le_four_mul_of_le_half {c P τ ε : ℝ} {h : ℝ → ℝ}
    (hc : 0 < c) (hh_int : IntervalIntegrable h volume 0 c)
    (hh_nonneg : ∀ t ∈ Set.Icc 0 c, 0 ≤ h t)
    (hP_eq : P = ∫ t in (0 : ℝ)..c, h t) (hP_pos : 0 < P)
    (hτ_eq : P * τ = ∫ t in (0 : ℝ)..c, t * h t) (hτ_mem : τ ∈ Set.Ioo 0 c)
    (h_left : ∀ x ∈ Set.Ioc 0 c, (1 / x) * ∫ t in (0 : ℝ)..x, h t ≤ ε)
    (hτ_half : τ ≤ c / 2) :
    ∀ t, Real.triangleDensity c P τ t ≤ 4 * ε := by
  intro t
  have hc_mem : c ∈ Set.Ioc 0 c := ⟨hc, le_rfl⟩
  have hPc_le : (1 / c) * P ≤ ε := by rw [hP_eq]; exact h_left c hc_mem
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hPc_le
  have hP_le_εc : P ≤ ε * c := by
    have hc_ne : c ≠ 0 := hc.ne'
    calc P = (1 / c * P) * c := by field_simp
      _ ≤ ε * c := mul_le_mul_of_nonneg_right hPc_le hc.le
  set x : ℝ := P / (2 * ε)
  have hx_pos : 0 < x := by positivity
  have hx_le_half : x ≤ c / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hx_le_c : x ≤ c := (by linarith : x < c).le
  have hx_mem : x ∈ Set.Ioc 0 c := ⟨hx_pos, hx_le_c⟩
  have hx_uIcc : x ∈ Set.uIcc 0 c := by rw [Set.uIcc_of_le hc.le]; exact ⟨hx_pos.le, hx_le_c⟩
  have hh_0x : IntervalIntegrable h volume 0 x :=
    hh_int.mono_set (Set.uIcc_subset_uIcc_left hx_uIcc)
  have hh_xc : IntervalIntegrable h volume x c :=
    hh_int.mono_set (Set.uIcc_subset_uIcc_right hx_uIcc)
  have hth_0c : IntervalIntegrable (fun u ↦ u * h u) volume 0 c :=
    hh_int.continuousOn_mul continuousOn_id
  have hth_0x : IntervalIntegrable (fun u ↦ u * h u) volume 0 x :=
    hth_0c.mono_set (Set.uIcc_subset_uIcc_left hx_uIcc)
  have hth_xc : IntervalIntegrable (fun u ↦ u * h u) volume x c :=
    hth_0c.mono_set (Set.uIcc_subset_uIcc_right hx_uIcc)
  have h_int_0x : ∫ u in (0 : ℝ)..x, h u ≤ P / 2 := by
    have h2 := mul_le_mul_of_nonneg_left (h_left x hx_mem) hx_pos.le
    rw [← mul_assoc, mul_one_div_cancel hx_pos.ne', one_mul] at h2
    have hxε : x * ε = P / 2 := by dsimp [x]; field_simp
    linarith
  have h_int_xc : ∫ u in x..c, h u ≤ 2 * ε * τ := by
    have hmono : ∫ u in x..c, h u ≤ ∫ u in x..c, (1 / x) * (u * h u) := by
      refine intervalIntegral.integral_mono_on hx_le_c hh_xc (hth_xc.const_mul (1 / x)) ?_
      intro u hu
      have hmul : x * h u ≤ u * h u :=
        mul_le_mul_of_nonneg_right hu.1 (hh_nonneg u ⟨hx_pos.le.trans hu.1, hu.2⟩)
      calc h u = (1 / x) * (x * h u) := by field_simp
        _ ≤ (1 / x) * (u * h u) := mul_le_mul_of_nonneg_left hmul (by positivity)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hmom_nonneg : 0 ≤ ∫ u in (0 : ℝ)..x, u * h u :=
      intervalIntegral.integral_nonneg hx_pos.le fun u hu ↦
        mul_nonneg hu.1 (hh_nonneg u ⟨hu.1, hu.2.trans hx_le_c⟩)
    have hmom_split : ∫ u in (0 : ℝ)..c, u * h u =
        (∫ u in (0 : ℝ)..x, u * h u) + ∫ u in x..c, u * h u :=
      (intervalIntegral.integral_add_adjacent_intervals hth_0x hth_xc).symm
    have hbound : (1 / x) * ∫ u in x..c, u * h u ≤ (1 / x) * (P * τ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsimp : (1 / x) * (P * τ) = 2 * ε * τ := by dsimp [x]; field_simp
    linarith
  have hP_split : P = (∫ u in (0 : ℝ)..x, h u) + ∫ u in x..c, h u := by
    rw [hP_eq, intervalIntegral.integral_add_adjacent_intervals hh_0x hh_xc]
  have hdiv_le : P / τ ≤ 4 * ε := (div_le_iff₀ hτ_mem.1).mpr (by linarith)
  have hmin : min τ (c - τ) = τ := min_eq_left (by linarith)
  calc Real.triangleDensity c P τ t
      ≤ P / min τ (c - τ) := Real.triangleDensity_le_peak hc hP_pos hτ_mem t
    _ = P / τ := by rw [hmin]
    _ ≤ 4 * ε := hdiv_le

/-- Pointwise $4\varepsilon$ bound on `Real.triangleDensity c P τ` whenever `P` and `P * τ` are the
total mass and first moment of a nonnegative integrable density `h` on `[0, c]` whose averages over
all left intervals `[0, x]` and right intervals `[c - x, c]` (`0 < x ≤ c`) are bounded by `ε`. -/
theorem triangleDensity_le_four_mul_of_integral_le {c P τ ε : ℝ} {h : ℝ → ℝ}
    (hc : 0 < c) (hh_int : IntervalIntegrable h volume 0 c)
    (hh_nonneg : ∀ t ∈ Set.Icc 0 c, 0 ≤ h t)
    (hP_eq : P = ∫ t in (0 : ℝ)..c, h t) (hP_pos : 0 < P)
    (hτ_eq : P * τ = ∫ t in (0 : ℝ)..c, t * h t) (hτ_mem : τ ∈ Set.Ioo 0 c)
    (h_left : ∀ x ∈ Set.Ioc 0 c, (1 / x) * ∫ t in (0 : ℝ)..x, h t ≤ ε)
    (h_right : ∀ x ∈ Set.Ioc 0 c, (1 / x) * ∫ t in (c - x)..c, h t ≤ ε) :
    ∀ t, Real.triangleDensity c P τ t ≤ 4 * ε := by
  by_cases hτ_half : τ ≤ c / 2
  · exact triangleDensity_le_four_mul_of_le_half hc hh_int hh_nonneg hP_eq hP_pos hτ_eq hτ_mem
      h_left hτ_half
  · intro t
    set h' : ℝ → ℝ := fun u ↦ h (c - u)
    have hh'_int : IntervalIntegrable h' volume 0 c := by
      simpa [h'] using (hh_int.comp_sub_left c).symm
    have hh'_nonneg : ∀ u ∈ Set.Icc 0 c, 0 ≤ h' u := fun u hu ↦
      hh_nonneg (c - u) ⟨sub_nonneg.mpr hu.2, sub_le_self c hu.1⟩
    have hP'_eq : P = ∫ u in (0 : ℝ)..c, h' u := by
      have hcomp := intervalIntegral.integral_comp_sub_left h c (a := 0) (b := c)
      rw [sub_self, sub_zero] at hcomp
      exact hP_eq.trans hcomp.symm
    have hτ'_eq : P * (c - τ) = ∫ u in (0 : ℝ)..c, u * h' u := by
      have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ (c - u) * h u) c
        (a := 0) (b := c)
      rw [sub_self, sub_zero] at hcomp
      have hfun : (fun u ↦ (c - (c - u)) * h (c - u)) = fun u ↦ u * h' u :=
        funext fun u ↦ by simp only [h', sub_sub_cancel]
      rw [hfun] at hcomp
      have hsub : ∫ u in (0 : ℝ)..c, (c - u) * h u =
          c * (∫ u in (0 : ℝ)..c, h u) - ∫ u in (0 : ℝ)..c, u * h u := by
        have hf : (fun u ↦ (c - u) * h u) = fun u ↦ c * h u - u * h u := funext fun u ↦ by ring
        rw [hf, intervalIntegral.integral_sub (hh_int.const_mul c)
          (by simpa only [id_eq] using hh_int.continuousOn_mul continuousOn_id),
          intervalIntegral.integral_const_mul]
      rw [hcomp, hsub, ← hP_eq, ← hτ_eq]; ring
    have hτ'_mem : c - τ ∈ Set.Ioo 0 c := ⟨sub_pos.mpr hτ_mem.2, sub_lt_self c hτ_mem.1⟩
    have h'_left : ∀ x ∈ Set.Ioc 0 c, (1 / x) * ∫ u in (0 : ℝ)..x, h' u ≤ ε := fun x hx ↦ by
      have hcomp := intervalIntegral.integral_comp_sub_left h c (a := 0) (b := x)
      rw [sub_zero] at hcomp
      change (1 / x) * ∫ u in (0 : ℝ)..x, h (c - u) ≤ ε
      rw [hcomp]; exact h_right x hx
    have hbd := triangleDensity_le_four_mul_of_le_half hc hh'_int hh'_nonneg hP'_eq hP_pos
      hτ'_eq hτ'_mem h'_left (by linarith) (c - t)
    rwa [Real.triangleDensity_symm] at hbd

/-- **Tent-density $C^2$ convex interpolant bound**: on `[a, b]` (`a < b`), if `h` is nonnegative
and interval-integrable with bounded one-sided endpoint averages and matches the slope and value
increments `d₁ - d₀ = ∫_a^b h(t) dt` and `y₁ - y₀ = d₀ (b - a) + ∫_a^b h(t) (b - t) dt`, then
`u_i := specialInterpolant a b y₀ d₀ y₁ d₁` is globally `ContDiff ℝ 2`, globally convex on `ℝ`,
matches `(y₀, d₀, 0)` at `a` and `(y₁, d₁, 0)` at `b`, and satisfies
`0 ≤ deriv^[2] u_i x ≤ 4 * endpointAvgMax h a b` for all `x ∈ Set.Icc a b`. -/
theorem lemmaT5 {a b y₀ d₀ y₁ d₁ : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh_int : IntervalIntegrable h volume a b)
    (hh_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ h t)
    (hbdd_left : BddAbove ((fun x ↦ (1 / x) * ∫ t in a..(a + x), h t) '' Set.Ioc 0 (b - a)))
    (hbdd_right : BddAbove ((fun x ↦ (1 / x) * ∫ t in (b - x)..b, h t) '' Set.Ioc 0 (b - a)))
    (hd_eq : d₁ - d₀ = ∫ t in a..b, h t)
    (hy_eq : y₁ - y₀ = d₀ * (b - a) + ∫ t in a..b, h t * (b - t)) :
    let u_i := specialInterpolant a b y₀ d₀ y₁ d₁
    ContDiff ℝ 2 u_i ∧ ConvexOn ℝ Set.univ u_i ∧
      u_i a = y₀ ∧ deriv u_i a = d₀ ∧ deriv^[2] u_i a = 0 ∧
      u_i b = y₁ ∧ deriv u_i b = d₁ ∧ deriv^[2] u_i b = 0 ∧
      ∀ x ∈ Set.Icc a b, 0 ≤ deriv^[2] u_i x ∧ deriv^[2] u_i x ≤ 4 * endpointAvgMax h a b := by
  intro u_i
  have hc : 0 < b - a := sub_pos.mpr hab
  have hP_nonneg : 0 ≤ d₁ - d₀ :=
    hd_eq ▸ intervalIntegral.integral_nonneg hab.le hh_nonneg
  by_cases hd_lt : d₀ < d₁
  · set c : ℝ := b - a
    set P : ℝ := d₁ - d₀
    have hP : 0 < P := sub_pos.mpr hd_lt
    set τ : ℝ := c - (y₁ - y₀ - d₀ * c) / P
    set h₀ : ℝ → ℝ := fun t ↦ h (a + t)
    have hh₀_int : IntervalIntegrable h₀ volume 0 c := by
      have h1 := hh_int.comp_add_left a
      simpa [h₀, c, add_sub_cancel] using h1
    have hh₀_nonneg : ∀ t ∈ Set.Icc 0 c, 0 ≤ h₀ t := fun t ht ↦
      hh_nonneg (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hP_eq : P = ∫ t in (0 : ℝ)..c, h₀ t := by
      have h1 := intervalIntegral.integral_comp_add_left h a (a := 0) (b := c)
      simp only [add_zero, show a + c = b by dsimp [c]; ring] at h1
      exact hd_eq.trans h1.symm
    have hsub_eq : y₁ - y₀ - d₀ * c = ∫ t in (0 : ℝ)..c, (c - t) * h₀ t := by
      have h1 := intervalIntegral.integral_comp_add_left (fun t ↦ h t * (b - t)) a
        (a := 0) (b := c)
      simp only [add_zero, show a + c = b by dsimp [c]; ring] at h1
      have hfun : (fun t ↦ h (a + t) * (b - (a + t))) = fun t ↦ (c - t) * h₀ t :=
        funext fun t ↦ by dsimp [h₀, c]; ring
      rw [hfun] at h1
      linarith
    have hτ_eq : P * τ = ∫ t in (0 : ℝ)..c, t * h₀ t := by
      have hfun : (fun t ↦ (c - t) * h₀ t) = fun t ↦ c * h₀ t - t * h₀ t :=
        funext fun t ↦ by ring
      have hsub_int : ∫ t in (0 : ℝ)..c, (c * h₀ t - t * h₀ t) =
          (∫ t in (0 : ℝ)..c, c * h₀ t) - ∫ t in (0 : ℝ)..c, t * h₀ t :=
        intervalIntegral.integral_sub (hh₀_int.const_mul c)
          (hh₀_int.continuousOn_mul continuousOn_id)
      have hsplit : ∫ t in (0 : ℝ)..c, (c - t) * h₀ t =
          c * (∫ t in (0 : ℝ)..c, h₀ t) - ∫ t in (0 : ℝ)..c, t * h₀ t := by
        rw [hfun, hsub_int, intervalIntegral.integral_const_mul]
      have hPτ : P * τ = P * c - (y₁ - y₀ - d₀ * c) := by
        dsimp [τ]
        rw [mul_sub, mul_div_cancel₀ _ hP.ne']
      calc P * τ = P * c - (y₁ - y₀ - d₀ * c) := hPτ
        _ = c * (∫ t in (0 : ℝ)..c, h₀ t) - ∫ t in (0 : ℝ)..c, (c - t) * h₀ t := by
            rw [← hP_eq, ← hsub_eq]; ring
        _ = ∫ t in (0 : ℝ)..c, t * h₀ t := by rw [hsplit]; ring
    have hPτ_pos : 0 < P * τ :=
      hτ_eq ▸ integral_pos_mul_of_integral_pos hc hh₀_int hh₀_nonneg (hP_eq ▸ hP)
    have hPcτ_pos : 0 < P * (c - τ) := by
      have h1 : P * (c - τ) = y₁ - y₀ - d₀ * c := by
        dsimp [τ]
        rw [sub_sub_cancel, mul_div_cancel₀ _ hP.ne']
      rw [h1, hsub_eq]
      set h₁ : ℝ → ℝ := fun u ↦ h₀ (c - u)
      have hh₁_int : IntervalIntegrable h₁ volume 0 c := by
        simpa [h₁] using (hh₀_int.comp_sub_left c).symm
      have hh₁_nonneg : ∀ u ∈ Set.Icc 0 c, 0 ≤ h₁ u := fun u hu ↦
        hh₀_nonneg (c - u) ⟨sub_nonneg.mpr hu.2, sub_le_self c hu.1⟩
      have hh₁_pos : 0 < ∫ u in (0 : ℝ)..c, h₁ u := by
        have hcomp := intervalIntegral.integral_comp_sub_left h₀ c (a := 0) (b := c)
        rw [sub_self, sub_zero] at hcomp
        change 0 < ∫ u in (0 : ℝ)..c, h₀ (c - u)
        rw [hcomp, ← hP_eq]
        exact hP
      have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ (c - u) * h₀ u) c
        (a := 0) (b := c)
      rw [sub_self, sub_zero] at hcomp
      have hfun : (fun u ↦ (c - (c - u)) * h₀ (c - u)) = fun u ↦ u * h₁ u :=
        funext fun u ↦ by dsimp [h₁]; ring
      rw [hfun] at hcomp
      rw [← hcomp]
      exact integral_pos_mul_of_integral_pos hc hh₁_int hh₁_nonneg hh₁_pos
    have hτ_mem : τ ∈ Set.Ioo 0 c :=
      ⟨pos_of_mul_pos_right hPτ_pos hP.le, sub_pos.mp (pos_of_mul_pos_right hPcτ_pos hP.le)⟩
    set tri := Real.trianglePrimitive c y₀ d₀ P τ
    have hu_eq : u_i = fun x ↦ tri (x - a) := funext (specialInterpolant_of_lt hd_lt)
    have htri_cd : ContDiff ℝ 2 tri := Real.contDiff_two_trianglePrimitive c y₀ d₀ P τ
    have htri_conv : ConvexOn ℝ Set.univ tri := Real.convexOn_univ_trianglePrimitive c y₀ d₀ P τ
    have hu_cd : ContDiff ℝ 2 u_i := by
      rw [hu_eq]
      exact htri_cd.comp (contDiff_id.sub contDiff_const)
    have hu_conv : ConvexOn ℝ Set.univ u_i := by
      rw [hu_eq]
      refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
      have hlin : (u • x + v • y) - a = u • (x - a) + v • (y - a) := by
        simp only [smul_eq_mul]
        calc u * x + v * y - a = u * x + v * y - (u + v) * a := by rw [huv, one_mul]
          _ = u * (x - a) + v * (y - a) := by ring
      change tri ((u • x + v • y) - a) ≤ u • tri (x - a) + v • tri (y - a)
      rw [hlin]
      exact htri_conv.2 trivial trivial hu hv huv
    have hu_d1 : ∀ x, deriv u_i x = deriv tri (x - a) := fun x ↦ by
      rw [hu_eq]
      have hd := ((htri_cd.differentiable (by norm_num) (x - a)).hasDerivAt).comp x
        ((hasDerivAt_id' x).sub_const a)
      change deriv (tri ∘ fun z ↦ z - a) x = deriv tri (x - a)
      simpa using hd.deriv
    have hu_d2 : ∀ x, deriv^[2] u_i x = Real.triangleDensity c P τ (x - a) := fun x ↦ by
      have hfun : deriv u_i = (deriv tri) ∘ fun z ↦ z - a := funext hu_d1
      have hd := ((htri_cd.differentiable_deriv_two (x - a)).hasDerivAt).comp x
        ((hasDerivAt_id' x).sub_const a)
      have hd' : HasDerivAt (deriv tri ∘ fun z ↦ z - a) (deriv (deriv tri) (x - a)) x := by
        simpa using hd
      change deriv (deriv u_i) x = Real.triangleDensity c P τ (x - a)
      rw [hfun, hd'.deriv]
      exact Real.deriv2_trianglePrimitive c y₀ d₀ P τ (x - a)
    have h_left : ∀ r ∈ Set.Ioc 0 c, (1 / r) * ∫ t in (0 : ℝ)..r, h₀ t ≤ endpointAvgMax h a b := by
      intro r hr
      have hcomp := intervalIntegral.integral_comp_add_left h a (a := 0) (b := r)
      simp only [add_zero] at hcomp
      change (1 / r) * ∫ t in (0 : ℝ)..r, h (a + t) ≤ endpointAvgMax h a b
      rw [hcomp]
      exact (le_csSup hbdd_left ⟨r, hr, rfl⟩).trans (le_max_left _ _)
    have h_right : ∀ r ∈ Set.Ioc 0 c,
        (1 / r) * ∫ t in (c - r)..c, h₀ t ≤ endpointAvgMax h a b := by
      intro r hr
      have hcomp := intervalIntegral.integral_comp_add_left h a (a := c - r) (b := c)
      simp only [show a + (c - r) = b - r by dsimp [c]; ring,
        show a + c = b by dsimp [c]; ring] at hcomp
      change (1 / r) * ∫ t in (c - r)..c, h (a + t) ≤ endpointAvgMax h a b
      rw [hcomp]
      exact (le_csSup hbdd_right ⟨r, hr, rfl⟩).trans (le_max_right _ _)
    refine ⟨hu_cd, hu_conv, ?_, ?_, ?_, ?_, ?_, ?_, fun x _ ↦ ?_⟩
    · rw [hu_eq]; simp [tri]
    · rw [hu_d1]; simp [tri]
    · rw [hu_d2]; simp
    · rw [hu_eq]
      dsimp [tri]
      rw [show b - a = c from rfl, Real.trianglePrimitive_right hc hP hτ_mem]
      have hPτ_sub : P * (c - τ) = y₁ - y₀ - d₀ * c := by
        dsimp [τ]; rw [sub_sub_cancel, mul_div_cancel₀ _ hP.ne']
      rw [hPτ_sub]
      ring
    · rw [hu_d1, show b - a = c from rfl, Real.deriv_trianglePrimitive_right hc hP hτ_mem]
      dsimp [P]; ring
    · rw [hu_d2, show b - a = c from rfl, Real.triangleDensity_right]
    · rw [hu_d2]
      exact ⟨Real.triangleDensity_nonneg c P τ (x - a),
        triangleDensity_le_four_mul_of_integral_le hc hh₀_int hh₀_nonneg hP_eq hP hτ_eq
          hτ_mem h_left h_right (x - a)⟩
  · have hd_eq_val : d₀ = d₁ := le_antisymm (sub_nonneg.mp hP_nonneg) (not_lt.mp hd_lt)
    have hu_eq : u_i = fun x ↦ y₀ + d₀ * (x - a) := funext (specialInterpolant_of_not_lt hd_lt)
    have hu_cd : ContDiff ℝ 2 u_i := by rw [hu_eq]; fun_prop
    have hu_d1 : ∀ x, deriv u_i x = d₀ := fun x ↦ by
      rw [hu_eq]
      have hd : HasDerivAt (fun z ↦ y₀ + d₀ * (z - a)) d₀ x := by
        convert (hasDerivAt_const x y₀).add (((hasDerivAt_id' x).sub_const a).const_mul d₀) using 1
        ring
      exact hd.deriv
    have hu_d2 : ∀ x, deriv^[2] u_i x = 0 := fun x ↦ by
      have hfun : deriv u_i = fun _ ↦ d₀ := funext hu_d1
      change deriv (deriv u_i) x = 0
      rw [hfun, deriv_const]
    have hu_conv : ConvexOn ℝ Set.univ u_i :=
      convexOn_of_deriv2_nonneg' convex_univ (hu_cd.differentiable (by norm_num)).differentiableOn
        hu_cd.differentiable_deriv_two.differentiableOn fun x _ ↦ by rw [hu_d2 x]
    have hint0 : ∫ t in a..b, h t = 0 := by linarith
    have hae0 : h =ᵐ[volume.restrict (Set.Ioc a b)] 0 := by
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] h := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hh_nonneg t ⟨ht.1.le, ht.2⟩
      rw [intervalIntegral.integral_of_le hab.le] at hint0
      exact (integral_eq_zero_iff_of_nonneg_ae hnn hh_int.1).mp hint0
    have hint_prod0 : ∫ t in a..b, h t * (b - t) = 0 := by
      have hae_prod : (fun t ↦ h t * (b - t)) =ᵐ[volume.restrict (Set.Ioc a b)] 0 := by
        filter_upwards [hae0] with t ht
        simp [ht]
      rw [intervalIntegral.integral_of_le hab.le]
      exact integral_eq_zero_of_ae hae_prod
    have hy1_eq : y₁ = y₀ + d₀ * (b - a) := by linarith
    have havg_nonneg : 0 ≤ endpointAvgMax h a b := by
      have h0_mem : (0 : ℝ) ∈
          (fun x ↦ (1 / x) * ∫ t in a..(a + x), h t) '' Set.Ioc 0 (b - a) := by
        refine ⟨b - a, ⟨hc, le_rfl⟩, ?_⟩
        dsimp only
        rw [add_sub_cancel, ← hd_eq, hd_eq_val, sub_self, mul_zero]
      exact (le_csSup hbdd_left h0_mem).trans (le_max_left _ _)
    refine ⟨hu_cd, hu_conv, ?_, hu_d1 a, hu_d2 a, ?_, ?_, hu_d2 b, fun x _ ↦ ?_⟩
    · rw [hu_eq]; simp
    · rw [hu_eq, hy1_eq]
    · rw [hu_d1 b, hd_eq_val]
    · rw [hu_d2 x]
      exact ⟨le_rfl, by positivity⟩

/-! ### 2. Cofinite $C^2$ Convergence on Complementary Intervals -/

private lemma contDiffOn_two_open_derivs {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) :
    (∀ x ∈ U, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x) ∧
    ContinuousOn (deriv f) U ∧ ContinuousOn (deriv^[2] f) U := by
  have hf_diff : DifferentiableOn ℝ f U := hf.differentiableOn (by norm_num)
  have hf1_cd : ContDiffOn ℝ 1 (derivWithin f U) U := hf.derivWithin hU.uniqueDiffOn (by norm_num)
  have hf1_diff : DifferentiableOn ℝ (derivWithin f U) U := hf1_cd.differentiableOn (by norm_num)
  have hf2_cont : ContinuousOn (derivWithin (derivWithin f U) U) U :=
    hf1_cd.continuousOn_derivWithin hU.uniqueDiffOn (by norm_num)
  have heq1 : Set.EqOn (derivWithin f U) (deriv f) U := fun x hx ↦
    ((hf_diff x hx).differentiableAt (hU.mem_nhds hx)).hasDerivAt.hasDerivWithinAt.derivWithin
      (hU.uniqueDiffWithinAt hx)
  have heq2 : Set.EqOn (derivWithin (derivWithin f U) U) (deriv^[2] f) U := by
    intro x hx
    have hd1 : DifferentiableAt ℝ (deriv f) x := by
      have hd_within : DifferentiableWithinAt ℝ (deriv f) U x :=
        (hf1_diff x hx).congr heq1.symm (heq1 hx).symm
      exact hd_within.differentiableAt (hU.mem_nhds hx)
    have hd2 : HasDerivWithinAt (derivWithin f U) (deriv^[2] f x) U x :=
      hd1.hasDerivAt.hasDerivWithinAt.congr heq1 (heq1 hx)
    exact hd2.derivWithin (hU.uniqueDiffWithinAt hx)
  refine ⟨fun x hx ↦ ⟨(hf_diff x hx).differentiableAt (hU.mem_nhds hx), ?_⟩,
    hf1_cd.continuousOn.congr heq1.symm, hf2_cont.congr heq2.symm⟩
  exact ((hf1_diff x hx).congr heq1.symm (heq1 hx).symm).differentiableAt (hU.mem_nhds hx)

private lemma tendsto_length_cofinite_zero_of_disjoint_Icc {ι : Type*} {α β : ℝ}
    {a_i b_i : ι → ℝ} (hab_i : ∀ i, a_i i < b_i i)
    (hsub : ∀ i, Set.Icc (a_i i) (b_i i) ⊆ Set.Icc α β)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Icc (a_i i) (b_i i)) (Set.Icc (a_i j) (b_i j)))) :
    Filter.Tendsto (fun i ↦ b_i i - a_i i) Filter.cofinite (nhds 0) := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hα_le : α ≤ a_i i₀ := (hsub i₀ (left_mem_Icc.mpr (hab_i i₀).le)).1
    have hb_le : b_i i₀ ≤ β := (hsub i₀ (right_mem_Icc.mpr (hab_i i₀).le)).2
    have hαβ : α ≤ β := hα_le.trans ((hab_i i₀).le.trans hb_le)
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    set S : Set ι := {i : ι | ¬ dist (b_i i - a_i i) 0 < ε}
    by_contra hinf
    have hS_inf : S.Infinite := hinf
    obtain ⟨N : ℕ, hN⟩ := exists_nat_gt ((β - α) / ε)
    obtain ⟨F, hFS, hFcard⟩ := hS_inf.exists_subset_card_eq N
    have hdisj_Ioo : Pairwise (fun i j ↦ Disjoint (Set.Ioo (a_i i) (b_i i))
        (Set.Ioo (a_i j) (b_i j))) := fun i j hij ↦
      (hdisj hij).mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
    have hvol_sum : (∑ i ∈ F, ENNReal.ofReal (b_i i - a_i i)) ≤ ENNReal.ofReal (β - α) := by
      have h1 : (∑ i ∈ F, MeasureTheory.volume (Set.Ioo (a_i i) (b_i i))) =
          MeasureTheory.volume (⋃ i ∈ F, Set.Ioo (a_i i) (b_i i)) := by
        symm
        exact MeasureTheory.measure_biUnion_finset (fun i _ j _ hij ↦ hdisj_Ioo hij)
          (fun _ _ ↦ measurableSet_Ioo)
      have h2 : (⋃ i ∈ F, Set.Ioo (a_i i) (b_i i)) ⊆ Set.Icc α β :=
        Set.iUnion₂_subset fun i _ ↦ Set.Ioo_subset_Icc_self.trans (hsub i)
      calc (∑ i ∈ F, ENNReal.ofReal (b_i i - a_i i))
          = ∑ i ∈ F, MeasureTheory.volume (Set.Ioo (a_i i) (b_i i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Real.volume_Ioo]
        _ = MeasureTheory.volume (⋃ i ∈ F, Set.Ioo (a_i i) (b_i i)) := h1
        _ ≤ MeasureTheory.volume (Set.Icc α β) := MeasureTheory.measure_mono h2
        _ = ENNReal.ofReal (β - α) := Real.volume_Icc
    have hreal_sum : (∑ i ∈ F, (b_i i - a_i i)) ≤ β - α := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_sum
      rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
        ENNReal.toReal_ofReal (sub_nonneg.mpr hαβ)] at hto
      refine le_trans ?_ hto
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hab_i i).le)]
    have hlow : (N : ℝ) * ε ≤ ∑ i ∈ F, (b_i i - a_i i) := by
      calc (N : ℝ) * ε = ∑ _i ∈ F, ε := by rw [Finset.sum_const, nsmul_eq_mul, hFcard]
        _ ≤ ∑ i ∈ F, (b_i i - a_i i) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hiS : ¬ dist (b_i i - a_i i) 0 < ε := hFS hi
            rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr (hab_i i)), not_lt] at hiS
            exact hiS
    have hN_le : (N : ℝ) ≤ (β - α) / ε := (le_div_iff₀ hε).mpr (hlow.trans hreal_sum)
    linarith
  · rw [not_nonempty_iff] at hne
    simp

private lemma corollaryT6_of_tendsto_deriv2 {ι : Type*} {a b α β : ℝ} (haα : a < α) (hβb : β < b)
    {a_i b_i : ι → ℝ} (hab_i : ∀ i, a_i i < b_i i)
    (hsub : ∀ i, Set.Icc (a_i i) (b_i i) ⊆ Set.Icc α β)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Icc (a_i i) (b_i i)) (Set.Icc (a_i j) (b_i j))))
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Ioo a b))
    (hu2_left : ∀ i, deriv^[2] u (a_i i) = 0)
    (hu2_right : ∀ i, deriv^[2] u (b_i i) = 0)
    {u_i : ι → ℝ → ℝ} (hu_i : ∀ i, ContDiffOn ℝ 2 (u_i i) (Set.Ioo a b))
    (h0_left : ∀ i, u_i i (a_i i) = u (a_i i))
    (h1_left : ∀ i, deriv (u_i i) (a_i i) = deriv u (a_i i))
    (h2_left : ∀ i, deriv^[2] (u_i i) (a_i i) = deriv^[2] u (a_i i))
    (h0_right : ∀ i, u_i i (b_i i) = u (b_i i))
    (h1_right : ∀ i, deriv (u_i i) (b_i i) = deriv u (b_i i))
    (h2_right : ∀ i, deriv^[2] (u_i i) (b_i i) = deriv^[2] u (b_i i))
    (hlim_ui : Filter.Tendsto (fun i ↦
      sSup ((fun x ↦ |deriv^[2] (u_i i) x|) '' Set.Icc (a_i i) (b_i i)))
      Filter.cofinite (nhds 0)) :
    Filter.Tendsto (fun i ↦
      sSup ((fun x ↦ |deriv^[2] u x|) '' Set.Icc (a_i i) (b_i i)))
      Filter.cofinite (nhds 0) ∧
    Filter.Tendsto (fun i ↦
      sSup ((fun x ↦ |u_i i x - u x| + |deriv (u_i i) x - deriv u x| +
        |deriv^[2] (u_i i) x - deriv^[2] u x|) '' Set.Icc (a_i i) (b_i i)))
      Filter.cofinite (nhds 0) := by
  have hIcc_Ioo : Set.Icc α β ⊆ Set.Ioo a b := fun x hx ↦ ⟨haα.trans_le hx.1, hx.2.trans_lt hβb⟩
  have hsub_Ioo : ∀ i, Set.Icc (a_i i) (b_i i) ⊆ Set.Ioo a b := fun i ↦ (hsub i).trans hIcc_Ioo
  obtain ⟨hu_diff, _, hu2_cont⟩ := contDiffOn_two_open_derivs isOpen_Ioo hu
  have hlen : Filter.Tendsto (fun i ↦ b_i i - a_i i) Filter.cofinite (nhds 0) :=
    tendsto_length_cofinite_zero_of_disjoint_Icc hab_i hsub hdisj
  have hu2_unif : UniformContinuousOn (deriv^[2] u) (Set.Icc α β) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hu2_cont.mono hIcc_Ioo)
  have hu2_bdd : ∀ i, BddAbove ((fun x ↦ |deriv^[2] u x|) '' Set.Icc (a_i i) (b_i i)) := fun i ↦
    (isCompact_Icc.image_of_continuousOn
      ((hu2_cont.mono (hsub_Ioo i)).abs)).bddAbove
  have hlim_u : Filter.Tendsto (fun i ↦
      sSup ((fun x ↦ |deriv^[2] u x|) '' Set.Icc (a_i i) (b_i i)))
      Filter.cofinite (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hunif⟩ := Metric.uniformContinuousOn_iff.mp hu2_unif (ε / 2) (half_pos hε)
    have h_cof : ∀ᶠ i : ι in Filter.cofinite, b_i i - a_i i < δ :=
      (Metric.tendsto_nhds.mp hlen δ hδ_pos).mono fun i hi ↦ by
        simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr (hab_i i))] using hi
    refine h_cof.mono fun i hi_len ↦ ?_
    set S_i := (fun x ↦ |deriv^[2] u x|) '' Set.Icc (a_i i) (b_i i)
    have ha_mem : a_i i ∈ Set.Icc (a_i i) (b_i i) := left_mem_Icc.mpr (hab_i i).le
    have hb_mem : b_i i ∈ Set.Icc (a_i i) (b_i i) := right_mem_Icc.mpr (hab_i i).le
    have hS_ne : S_i.Nonempty := ⟨_, ⟨a_i i, ha_mem, rfl⟩⟩
    have hS_nonneg : 0 ≤ sSup S_i := by
      have hz : |deriv^[2] u (b_i i)| = 0 := by rw [hu2_right i, abs_zero]
      exact hz ▸ le_csSup (hu2_bdd i) ⟨b_i i, hb_mem, rfl⟩
    have hS_le : sSup S_i ≤ ε / 2 := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      have hdistA : dist x (a_i i) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        exact (sub_le_sub_right hx.2 (a_i i)).trans_lt hi_len
      have hdistB : dist x (b_i i) < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
        exact (sub_le_sub_left hx.1 (b_i i)).trans_lt hi_len
      have h1 := hunif x (hsub i hx) (a_i i) (hsub i ha_mem) hdistA
      have h2 := hunif x (hsub i hx) (b_i i) (hsub i hb_mem) hdistB
      rw [Real.dist_eq, hu2_left i, sub_zero] at h1
      rw [Real.dist_eq, hu2_right i, sub_zero] at h2
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hS_nonneg]
    exact hS_le.trans_lt (half_lt_self hε)
  refine ⟨hlim_u, ?_⟩
  have hui2_bdd : ∀ i, BddAbove ((fun x ↦ |deriv^[2] (u_i i) x|) '' Set.Icc (a_i i) (b_i i)) := by
    intro i
    obtain ⟨_, _, hui2_cont⟩ := contDiffOn_two_open_derivs isOpen_Ioo (hu_i i)
    exact (isCompact_Icc.image_of_continuousOn ((hui2_cont.mono (hsub_Ioo i)).abs)).bddAbove
  let M₂ : ι → ℝ := fun i ↦
    sSup ((fun x ↦ |deriv^[2] (u_i i) x|) '' Set.Icc (a_i i) (b_i i)) +
      sSup ((fun x ↦ |deriv^[2] u x|) '' Set.Icc (a_i i) (b_i i))
  have hM₂_nonneg : ∀ i, 0 ≤ M₂ i := fun i ↦ by
    have ha_mem : a_i i ∈ Set.Icc (a_i i) (b_i i) := left_mem_Icc.mpr (hab_i i).le
    have hb_mem : b_i i ∈ Set.Icc (a_i i) (b_i i) := right_mem_Icc.mpr (hab_i i).le
    have hz1 : |deriv^[2] (u_i i) (a_i i)| = 0 := by rw [h2_left i, hu2_left i, abs_zero]
    have hz2 : |deriv^[2] u (b_i i)| = 0 := by rw [hu2_right i, abs_zero]
    have h1 : 0 ≤ sSup ((fun x ↦ |deriv^[2] (u_i i) x|) '' Set.Icc (a_i i) (b_i i)) :=
      hz1 ▸ le_csSup (hui2_bdd i) ⟨a_i i, ha_mem, rfl⟩
    have h2 : 0 ≤ sSup ((fun x ↦ |deriv^[2] u x|) '' Set.Icc (a_i i) (b_i i)) :=
      hz2 ▸ le_csSup (hu2_bdd i) ⟨b_i i, hb_mem, rfl⟩
    exact add_nonneg h1 h2
  have hpoint_le : ∀ i, ∀ x ∈ Set.Icc (a_i i) (b_i i),
      |u_i i x - u x| + |deriv (u_i i) x - deriv u x| +
        |deriv^[2] (u_i i) x - deriv^[2] u x| ≤
        ((b_i i - a_i i) ^ 2 + (b_i i - a_i i) + 1) * M₂ i := by
    intro i
    obtain ⟨hui_diff, _, _⟩ := contDiffOn_two_open_derivs isOpen_Ioo (hu_i i)
    set w : ℝ → ℝ := fun x ↦ u_i i x - u x
    have hw_d1 : ∀ y ∈ Set.Icc (a_i i) (b_i i), deriv w y = deriv (u_i i) y - deriv u y :=
      fun y hy ↦ ((hui_diff y (hsub_Ioo i hy)).1.hasDerivAt.sub
        (hu_diff y (hsub_Ioo i hy)).1.hasDerivAt).deriv
    have hw_d2_has : ∀ y ∈ Set.Icc (a_i i) (b_i i),
        HasDerivWithinAt (deriv w) (deriv^[2] (u_i i) y - deriv^[2] u y)
          (Set.Icc (a_i i) (b_i i)) y := by
      intro y hy
      have hd : HasDerivWithinAt (fun z ↦ deriv (u_i i) z - deriv u z)
          (deriv^[2] (u_i i) y - deriv^[2] u y) (Set.Icc (a_i i) (b_i i)) y :=
        ((hui_diff y (hsub_Ioo i hy)).2.hasDerivAt.sub
          (hu_diff y (hsub_Ioo i hy)).2.hasDerivAt).hasDerivWithinAt
      exact hd.congr hw_d1 (hw_d1 y hy)
    have hM2_pt : ∀ y ∈ Set.Icc (a_i i) (b_i i),
        |deriv^[2] (u_i i) y - deriv^[2] u y| ≤ M₂ i := fun y hy ↦ by
      have h1 : |deriv^[2] (u_i i) y| ≤
          sSup ((fun z ↦ |deriv^[2] (u_i i) z|) '' Set.Icc (a_i i) (b_i i)) :=
        le_csSup (hui2_bdd i) ⟨y, hy, rfl⟩
      have h2 : |deriv^[2] u y| ≤
          sSup ((fun z ↦ |deriv^[2] u z|) '' Set.Icc (a_i i) (b_i i)) :=
        le_csSup (hu2_bdd i) ⟨y, hy, rfl⟩
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have ha_mem : a_i i ∈ Set.Icc (a_i i) (b_i i) := left_mem_Icc.mpr (hab_i i).le
    have hd1_le : ∀ y ∈ Set.Icc (a_i i) (b_i i),
        |deriv (u_i i) y - deriv u y| ≤ (b_i i - a_i i) * M₂ i := by
      intro y hy
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun z hz ↦ (hw_d2_has z ⟨hz.1, hz.2.trans hy.2⟩).mono
          (Set.Icc_subset_Icc le_rfl hy.2))
        (fun z hz ↦ by
          rw [Real.norm_eq_abs]
          exact hM2_pt z ⟨hz.1, hz.2.le.trans hy.2⟩)
        y ⟨hy.1, le_rfl⟩
      rw [hw_d1 (a_i i) ha_mem, h1_left i, sub_self, sub_zero, Real.norm_eq_abs,
        hw_d1 y hy] at hmvt
      calc |deriv (u_i i) y - deriv u y|
          ≤ M₂ i * (y - a_i i) := hmvt
        _ ≤ M₂ i * (b_i i - a_i i) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 (a_i i)) (hM₂_nonneg i)
        _ = (b_i i - a_i i) * M₂ i := mul_comm _ _
    intro x hx
    have hw_has : ∀ z ∈ Set.Icc (a_i i) x,
        HasDerivWithinAt w (deriv (u_i i) z - deriv u z) (Set.Icc (a_i i) x) z := by
      intro z hz
      have hz' : z ∈ Set.Icc (a_i i) (b_i i) := ⟨hz.1, hz.2.trans hx.2⟩
      exact ((hui_diff z (hsub_Ioo i hz')).1.hasDerivAt.sub
        (hu_diff z (hsub_Ioo i hz')).1.hasDerivAt).hasDerivWithinAt
    have hmvt0 := norm_image_sub_le_of_norm_deriv_le_segment' hw_has
      (fun z hz ↦ by
        rw [Real.norm_eq_abs]
        exact hd1_le z ⟨hz.1, hz.2.le.trans hx.2⟩)
      x ⟨hx.1, le_rfl⟩
    have hwa0 : w (a_i i) = 0 := sub_eq_zero.mpr (h0_left i)
    rw [hwa0, sub_zero, Real.norm_eq_abs] at hmvt0
    have h0_le : |u_i i x - u x| ≤ (b_i i - a_i i) ^ 2 * M₂ i := by
      calc |u_i i x - u x|
          ≤ (b_i i - a_i i) * M₂ i * (x - a_i i) := hmvt0
        _ ≤ (b_i i - a_i i) * M₂ i * (b_i i - a_i i) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 (a_i i))
              (mul_nonneg (sub_nonneg.mpr (hab_i i).le) (hM₂_nonneg i))
        _ = (b_i i - a_i i) ^ 2 * M₂ i := by ring
    have h1_le := hd1_le x hx
    have h2_le := hM2_pt x hx
    linarith
  have hlim_bound : Filter.Tendsto
      (fun i ↦ ((b_i i - a_i i) ^ 2 + (b_i i - a_i i) + 1) * M₂ i)
      Filter.cofinite (nhds 0) := by
    have hM₂_lim : Filter.Tendsto M₂ Filter.cofinite (nhds 0) := by
      simpa [M₂] using hlim_ui.add hlim_u
    have hpoly : Filter.Tendsto (fun i ↦ (b_i i - a_i i) ^ 2 + (b_i i - a_i i) + 1)
        Filter.cofinite (nhds ((0 : ℝ) ^ 2 + 0 + 1)) :=
      ((hlen.pow 2).add hlen).add tendsto_const_nhds
    simpa using hpoly.mul hM₂_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_bound
    (fun i ↦ ?_) (fun i ↦ ?_)
  · have hb_mem : b_i i ∈ Set.Icc (a_i i) (b_i i) := right_mem_Icc.mpr (hab_i i).le
    have hz_b : |u_i i (b_i i) - u (b_i i)| + |deriv (u_i i) (b_i i) - deriv u (b_i i)| +
        |deriv^[2] (u_i i) (b_i i) - deriv^[2] u (b_i i)| = 0 := by
      rw [h0_right i, h1_right i, h2_right i]
      simp
    refine hz_b ▸ le_csSup ?_ ⟨b_i i, hb_mem, rfl⟩
    exact ⟨((b_i i - a_i i) ^ 2 + (b_i i - a_i i) + 1) * M₂ i,
      by rintro _ ⟨x, hx, rfl⟩; exact hpoint_le i x hx⟩
  · have ha_mem : a_i i ∈ Set.Icc (a_i i) (b_i i) := left_mem_Icc.mpr (hab_i i).le
    exact csSup_le ⟨_, ⟨a_i i, ha_mem, rfl⟩⟩ fun _ ⟨x, hx, hxy⟩ ↦
      hxy ▸ hpoint_le i x hx

private lemma integral_nonneg_le_of_Icc {α p q β : ℝ} (hαp : α ≤ p) (hpq : p ≤ q) (hqβ : q ≤ β)
    {h : ℝ → ℝ} (hh_int : IntervalIntegrable h volume α β)
    (hh_nonneg : ∀ t ∈ Set.Icc α β, 0 ≤ h t) :
    0 ≤ ∫ t in p..q, h t ∧ ∫ t in p..q, h t ≤ ∫ t in α..β, h t := by
  have hαβ : α ≤ β := hαp.trans (hpq.trans hqβ)
  have h0_pq : 0 ≤ ∫ t in p..q, h t :=
    intervalIntegral.integral_nonneg hpq fun t ht ↦ hh_nonneg t ⟨hαp.trans ht.1, ht.2.trans hqβ⟩
  have h_ap : IntervalIntegrable h volume α p := hh_int.mono_set
    (by rw [Set.uIcc_of_le hαp, Set.uIcc_of_le hαβ]
        exact Set.Icc_subset_Icc le_rfl (hpq.trans hqβ))
  have h_pq : IntervalIntegrable h volume p q := hh_int.mono_set
    (by rw [Set.uIcc_of_le hpq, Set.uIcc_of_le hαβ]
        exact Set.Icc_subset_Icc hαp hqβ)
  have h_qb : IntervalIntegrable h volume q β := hh_int.mono_set
    (by rw [Set.uIcc_of_le hqβ, Set.uIcc_of_le hαβ]
        exact Set.Icc_subset_Icc (hαp.trans hpq) le_rfl)
  have h0_ap : 0 ≤ ∫ t in α..p, h t :=
    intervalIntegral.integral_nonneg hαp fun t ht ↦ hh_nonneg t ⟨ht.1, ht.2.trans (hpq.trans hqβ)⟩
  have h0_qb : 0 ≤ ∫ t in q..β, h t :=
    intervalIntegral.integral_nonneg hqβ fun t ht ↦ hh_nonneg t ⟨(hαp.trans hpq).trans ht.1, ht.2⟩
  have hs1 := intervalIntegral.integral_add_adjacent_intervals h_ap (h_pq.trans h_qb)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals h_pq h_qb
  exact ⟨h0_pq, by linarith⟩

private lemma endpointAvg_bddAbove_of_unif {ι : Type*} {α β : ℝ} {h : ℝ → ℝ}
    (hh_int : IntervalIntegrable h volume α β)
    (hh_nonneg : ∀ t ∈ Set.Icc α β, 0 ≤ h t)
    {a_i b_i : ι → ℝ} (hab_i : ∀ i, a_i i < b_i i)
    (hsub : ∀ i, Set.Icc (a_i i) (b_i i) ⊆ Set.Icc α β)
    (ha_zero : ∀ i, h (a_i i) = 0) (hb_zero : ∀ i, h (b_i i) = 0)
    (havg_unif : ∀ η > 0, ∃ r₀ > 0, ∀ i, ∀ r ∈ Set.Ioc 0 r₀,
      |(1 / r) * (∫ t in (a_i i)..(a_i i + r), h t) - h (a_i i)| ≤ η ∧
      |(1 / r) * (∫ t in (b_i i - r)..(b_i i), h t) - h (b_i i)| ≤ η) :
    (∀ i, BddAbove ((fun x ↦ (1 / x) * ∫ t in (a_i i)..(a_i i + x), h t) ''
      Set.Ioc 0 (b_i i - a_i i))) ∧
    (∀ i, BddAbove ((fun x ↦ (1 / x) * ∫ t in (b_i i - x)..(b_i i), h t) ''
      Set.Ioc 0 (b_i i - a_i i))) := by
  obtain ⟨r₀, hr₀, havg1⟩ := havg_unif 1 zero_lt_one
  set M : ℝ := max 1 ((1 / r₀) * ∫ t in α..β, h t)
  refine ⟨fun i ↦ ⟨M, ?_⟩, fun i ↦ ⟨M, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hx_le : x ≤ r₀
    · have h1 := (havg1 i x ⟨hx.1, hx_le⟩).1
      rw [ha_zero i, sub_zero] at h1
      exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
    · have hαa : α ≤ a_i i := (hsub i (left_mem_Icc.mpr (hab_i i).le)).1
      have hbb : b_i i ≤ β := (hsub i (right_mem_Icc.mpr (hab_i i).le)).2
      obtain ⟨h0_int, hint_le⟩ := integral_nonneg_le_of_Icc hαa (le_add_of_nonneg_right hx.1.le)
        ((by linarith [hx.2] : a_i i + x ≤ b_i i).trans hbb) hh_int hh_nonneg
      have hinv : 1 / x ≤ 1 / r₀ := one_div_le_one_div_of_le hr₀ (lt_of_not_ge hx_le).le
      calc (1 / x) * ∫ t in (a_i i)..(a_i i + x), h t
          ≤ (1 / r₀) * ∫ t in (a_i i)..(a_i i + x), h t := mul_le_mul_of_nonneg_right hinv h0_int
        _ ≤ (1 / r₀) * ∫ t in α..β, h t := mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ ≤ M := le_max_right _ _
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hx_le : x ≤ r₀
    · have h1 := (havg1 i x ⟨hx.1, hx_le⟩).2
      rw [hb_zero i, sub_zero] at h1
      exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
    · have hαa : α ≤ a_i i := (hsub i (left_mem_Icc.mpr (hab_i i).le)).1
      have hbb : b_i i ≤ β := (hsub i (right_mem_Icc.mpr (hab_i i).le)).2
      obtain ⟨h0_int, hint_le⟩ := integral_nonneg_le_of_Icc
        (hαa.trans (by linarith [hx.2] : a_i i ≤ b_i i - x)) (sub_le_self _ hx.1.le) hbb
        hh_int hh_nonneg
      have hinv : 1 / x ≤ 1 / r₀ := one_div_le_one_div_of_le hr₀ (lt_of_not_ge hx_le).le
      calc (1 / x) * ∫ t in (b_i i - x)..(b_i i), h t
          ≤ (1 / r₀) * ∫ t in (b_i i - x)..(b_i i), h t := mul_le_mul_of_nonneg_right hinv h0_int
        _ ≤ (1 / r₀) * ∫ t in α..β, h t := mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ ≤ M := le_max_right _ _

private lemma endpointAvgMax_tendsto_zero {ι : Type*} {α β : ℝ} {h : ℝ → ℝ}
    (hh_int : IntervalIntegrable h volume α β)
    (hh_nonneg : ∀ t ∈ Set.Icc α β, 0 ≤ h t)
    {a_i b_i : ι → ℝ} (hab_i : ∀ i, a_i i < b_i i)
    (hsub : ∀ i, Set.Icc (a_i i) (b_i i) ⊆ Set.Icc α β)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Icc (a_i i) (b_i i)) (Set.Icc (a_i j) (b_i j))))
    (ha_zero : ∀ i, h (a_i i) = 0) (hb_zero : ∀ i, h (b_i i) = 0)
    (havg_unif : ∀ η > 0, ∃ r₀ > 0, ∀ i, ∀ r ∈ Set.Ioc 0 r₀,
      |(1 / r) * (∫ t in (a_i i)..(a_i i + r), h t) - h (a_i i)| ≤ η ∧
      |(1 / r) * (∫ t in (b_i i - r)..(b_i i), h t) - h (b_i i)| ≤ η) :
    Filter.Tendsto (fun i ↦ endpointAvgMax h (a_i i) (b_i i)) Filter.cofinite (nhds 0) := by
  obtain ⟨hbddL, _⟩ := endpointAvg_bddAbove_of_unif hh_int hh_nonneg hab_i hsub
    ha_zero hb_zero havg_unif
  have hlen : Filter.Tendsto (fun i ↦ b_i i - a_i i) Filter.cofinite (nhds 0) :=
    tendsto_length_cofinite_zero_of_disjoint_Icc hab_i hsub hdisj
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r₀, hr₀, havg⟩ := havg_unif (ε / 2) (half_pos hε)
  have h_cof : ∀ᶠ i : ι in Filter.cofinite, b_i i - a_i i < r₀ :=
    (Metric.tendsto_nhds.mp hlen r₀ hr₀).mono fun i hi ↦ by
      simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr (hab_i i))] using hi
  refine h_cof.mono fun i hi_len ↦ ?_
  have hne : (Set.Ioc 0 (b_i i - a_i i)).Nonempty :=
    ⟨b_i i - a_i i, sub_pos.mpr (hab_i i), le_rfl⟩
  have hαa : α ≤ a_i i := (hsub i (left_mem_Icc.mpr (hab_i i).le)).1
  have hbb : b_i i ≤ β := (hsub i (right_mem_Icc.mpr (hab_i i).le)).2
  have h0_avg : 0 ≤ endpointAvgMax h (a_i i) (b_i i) := by
    obtain ⟨h0_int, _⟩ := integral_nonneg_le_of_Icc hαa
      (le_add_of_nonneg_right (sub_pos.mpr (hab_i i)).le)
      (by rw [add_sub_cancel]; exact hbb) hh_int hh_nonneg
    have hmul : 0 ≤ (1 / (b_i i - a_i i)) * ∫ t in (a_i i)..(a_i i + (b_i i - a_i i)), h t :=
      mul_nonneg (one_div_nonneg.mpr (sub_pos.mpr (hab_i i)).le) h0_int
    exact hmul.trans
      ((le_csSup (hbddL i) ⟨b_i i - a_i i, ⟨sub_pos.mpr (hab_i i), le_rfl⟩, rfl⟩).trans
        (le_max_left _ _))
  have hle_avg : endpointAvgMax h (a_i i) (b_i i) ≤ ε / 2 := by
    rw [endpointAvgMax_def]
    refine max_le (csSup_le (hne.image _) ?_) (csSup_le (hne.image _) ?_)
    · rintro _ ⟨r, hr, rfl⟩
      have h1 := (havg i r ⟨hr.1, (hr.2.trans_lt hi_len).le⟩).1
      rw [ha_zero i, sub_zero] at h1
      exact (le_abs_self _).trans h1
    · rintro _ ⟨r, hr, rfl⟩
      have h1 := (havg i r ⟨hr.1, (hr.2.trans_lt hi_len).le⟩).2
      rw [hb_zero i, sub_zero] at h1
      exact (le_abs_self _).trans h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0_avg]
  exact hle_avg.trans_lt (half_lt_self hε)

/-- **Cofinite $C^2$ convergence on complementary intervals**: across pairwise disjoint
subintervals `[a_i i, b_i i] ⊆ [α, β] ⊂ (a, b)` where `u ∈ C^2(a, b)` satisfies
`u''(a_i i) = u''(b_i i) = 0` and the nonnegative integrable curvature density `h` satisfies
`h(a_i i) = h(b_i i) = 0`, uniform one-sided endpoint average convergence, and the slope/value
moment equations on `[a_i i, b_i i]`, the tent-density interpolants
`u_i i := specialInterpolant (a_i i) (b_i i) (u (a_i i)) (deriv u (a_i i))`
`(u (b_i i)) (deriv u (b_i i))`
satisfy:
1. `sup_{[a_i, b_i]} |u_i''| → 0` along `Filter.cofinite`,
2. `sup_{[a_i, b_i]} |u''| → 0` along `Filter.cofinite`, and
3. `sup_{[a_i, b_i]} (|u_i - u| + |(u_i - u)'| + |(u_i - u)''|) → 0` along `Filter.cofinite`. -/
theorem corollaryT6 {ι : Type*} {a b α β : ℝ} (haα : a < α) (hβb : β < b)
    {a_i b_i : ι → ℝ} (hab_i : ∀ i, a_i i < b_i i)
    (hsub : ∀ i, Set.Icc (a_i i) (b_i i) ⊆ Set.Icc α β)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Icc (a_i i) (b_i i)) (Set.Icc (a_i j) (b_i j))))
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Ioo a b))
    (hu2_left : ∀ i, deriv^[2] u (a_i i) = 0)
    (hu2_right : ∀ i, deriv^[2] u (b_i i) = 0)
    {h : ℝ → ℝ} (hh_int : IntervalIntegrable h volume α β)
    (hh_nonneg : ∀ t ∈ Set.Icc α β, 0 ≤ h t)
    (hd_eq : ∀ i, deriv u (b_i i) - deriv u (a_i i) = ∫ t in (a_i i)..(b_i i), h t)
    (hy_eq : ∀ i, u (b_i i) - u (a_i i) =
      deriv u (a_i i) * (b_i i - a_i i) + ∫ t in (a_i i)..(b_i i), h t * (b_i i - t))
    (ha_zero : ∀ i, h (a_i i) = 0)
    (hb_zero : ∀ i, h (b_i i) = 0)
    (havg_unif : ∀ η > 0, ∃ r₀ > 0, ∀ i, ∀ r ∈ Set.Ioc 0 r₀,
      |(1 / r) * (∫ t in (a_i i)..(a_i i + r), h t) - h (a_i i)| ≤ η ∧
      |(1 / r) * (∫ t in (b_i i - r)..(b_i i), h t) - h (b_i i)| ≤ η) :
    let u_i : ι → ℝ → ℝ := fun i ↦
      specialInterpolant (a_i i) (b_i i) (u (a_i i)) (deriv u (a_i i))
        (u (b_i i)) (deriv u (b_i i))
    Filter.Tendsto (fun i ↦
      sSup ((fun x ↦ |deriv^[2] (u_i i) x|) '' Set.Icc (a_i i) (b_i i)))
      Filter.cofinite (nhds 0) ∧
    Filter.Tendsto (fun i ↦
      sSup ((fun x ↦ |deriv^[2] u x|) '' Set.Icc (a_i i) (b_i i)))
      Filter.cofinite (nhds 0) ∧
    Filter.Tendsto (fun i ↦
      sSup ((fun x ↦ |u_i i x - u x| + |deriv (u_i i) x - deriv u x| +
        |deriv^[2] (u_i i) x - deriv^[2] u x|) '' Set.Icc (a_i i) (b_i i)))
      Filter.cofinite (nhds 0) := by
  intro u_i
  obtain ⟨hbddL, hbddR⟩ := endpointAvg_bddAbove_of_unif hh_int hh_nonneg hab_i hsub
    ha_zero hb_zero havg_unif
  have hT5 : ∀ i, ContDiff ℝ 2 (u_i i) ∧ ConvexOn ℝ Set.univ (u_i i) ∧
      u_i i (a_i i) = u (a_i i) ∧ deriv (u_i i) (a_i i) = deriv u (a_i i) ∧
      deriv^[2] (u_i i) (a_i i) = 0 ∧
      u_i i (b_i i) = u (b_i i) ∧ deriv (u_i i) (b_i i) = deriv u (b_i i) ∧
      deriv^[2] (u_i i) (b_i i) = 0 ∧
      ∀ x ∈ Set.Icc (a_i i) (b_i i),
        0 ≤ deriv^[2] (u_i i) x ∧ deriv^[2] (u_i i) x ≤ 4 * endpointAvgMax h (a_i i) (b_i i) := by
    intro i
    have hαβ : α ≤ β := (hsub i (left_mem_Icc.mpr (hab_i i).le)).1.trans
      (hsub i (left_mem_Icc.mpr (hab_i i).le)).2
    have hh_int_i : IntervalIntegrable h volume (a_i i) (b_i i) :=
      hh_int.mono_set (by rw [Set.uIcc_of_le (hab_i i).le, Set.uIcc_of_le hαβ]; exact hsub i)
    exact lemmaT5 (hab_i i) hh_int_i (fun t ht ↦ hh_nonneg t (hsub i ht))
      (hbddL i) (hbddR i) (hd_eq i) (hy_eq i)
  have havg_lim := endpointAvgMax_tendsto_zero hh_int hh_nonneg hab_i hsub hdisj
    ha_zero hb_zero havg_unif
  have hlim_ui : Filter.Tendsto (fun i ↦
      sSup ((fun x ↦ |deriv^[2] (u_i i) x|) '' Set.Icc (a_i i) (b_i i)))
      Filter.cofinite (nhds 0) := by
    have h4 : Filter.Tendsto (fun i ↦ 4 * endpointAvgMax h (a_i i) (b_i i))
        Filter.cofinite (nhds (4 * 0)) := tendsto_const_nhds.mul havg_lim
    rw [mul_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun i ↦ ?_) (fun i ↦ ?_)
    · have ha_mem : a_i i ∈ Set.Icc (a_i i) (b_i i) := left_mem_Icc.mpr (hab_i i).le
      have hbd := (hT5 i).2.2.2.2.2.2.2.2
      have hS_bdd : BddAbove ((fun x ↦ |deriv^[2] (u_i i) x|) '' Set.Icc (a_i i) (b_i i)) :=
        ⟨4 * endpointAvgMax h (a_i i) (b_i i), by
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [abs_of_nonneg (hbd x hx).1]
          exact (hbd x hx).2⟩
      exact le_csSup_of_le hS_bdd ⟨a_i i, ha_mem, rfl⟩ (abs_nonneg _)
    · have ha_mem : a_i i ∈ Set.Icc (a_i i) (b_i i) := left_mem_Icc.mpr (hab_i i).le
      have hbd := (hT5 i).2.2.2.2.2.2.2.2
      refine csSup_le ⟨_, ⟨a_i i, ha_mem, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [abs_of_nonneg (hbd x hx).1]
      exact (hbd x hx).2
  obtain ⟨hlim_u, hlim_diff⟩ := corollaryT6_of_tendsto_deriv2 haα hβb hab_i hsub hdisj hu
    hu2_left hu2_right (fun i ↦ (hT5 i).1.contDiffOn) (fun i ↦ (hT5 i).2.2.1)
    (fun i ↦ (hT5 i).2.2.2.1) (fun i ↦ (hT5 i).2.2.2.2.1.trans (hu2_left i).symm)
    (fun i ↦ (hT5 i).2.2.2.2.2.1) (fun i ↦ (hT5 i).2.2.2.2.2.2.1)
    (fun i ↦ (hT5 i).2.2.2.2.2.2.2.1.trans (hu2_right i).symm) hlim_ui
  exact ⟨hlim_ui, hlim_u, hlim_diff⟩

/-! ### 3. Non-Vacuity Benchmark -/

/-- Non-vacuity benchmark for `lemmaT5` on `[1, 3]` with the asymmetric nonnegative linear
curvature density `h t = 2 * (t - 1)`. -/
theorem lemmaT5_nonvacuity :
    let u_i := specialInterpolant 1 3 2 1 (20 / 3) 5
    ContDiff ℝ 2 u_i ∧ ConvexOn ℝ Set.univ u_i ∧
      u_i 1 = 2 ∧ deriv u_i 1 = 1 ∧ deriv^[2] u_i 1 = 0 ∧
      u_i 3 = 20 / 3 ∧ deriv u_i 3 = 5 ∧ deriv^[2] u_i 3 = 0 ∧
      ∀ x ∈ Set.Icc (1 : ℝ) 3, 0 ≤ deriv^[2] u_i x ∧ deriv^[2] u_i x ≤ 16 := by
  intro u_i
  have hint1 : ∫ t in (1 : ℝ)..3, 2 * (t - 1) = (5 : ℝ) - 1 := by
    have hd : ∀ t ∈ Set.uIcc (1 : ℝ) 3,
        HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2) (2 * (t - 1)) t := fun t _ ↦ by
      have hlin := (hasDerivAt_id' t).sub_const (1 : ℝ)
      convert hlin.pow 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ ↦ 2 * (t - 1)).intervalIntegrable 1 3)]
    norm_num
  have hint2 : (20 / 3 : ℝ) - 2 = 1 * (3 - 1) + ∫ t in (1 : ℝ)..3, 2 * (t - 1) * (3 - t) := by
    have hd : ∀ t ∈ Set.uIcc (1 : ℝ) 3,
        HasDerivAt (fun z : ℝ ↦ 2 * (z - 1) ^ 2 - (2 / 3 : ℝ) * (z - 1) ^ 3)
          (2 * (t - 1) * (3 - t)) t := fun t _ ↦ by
      have hlin := (hasDerivAt_id' t).sub_const (1 : ℝ)
      convert ((hlin.pow 2).const_mul (2 : ℝ)).sub
        ((hlin.pow 3).const_mul (2 / 3 : ℝ)) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ ↦ 2 * (t - 1) * (3 - t)).intervalIntegrable 1 3)]
    norm_num
  obtain ⟨hbddL, hbddR, hmax_le⟩ := endpointAvg_bounds_of_le (a := 1) (b := 3) (M := 4)
    (by norm_num)
    ((by fun_prop : Continuous fun t : ℝ ↦ 2 * (t - 1)).intervalIntegrable 1 3)
    (fun t ht ↦ by linarith [ht.1, ht.2])
  obtain ⟨hcd, hconv, h0a, h1a, h2a, h0b, h1b, h2b, hbd⟩ := lemmaT5 (a := 1) (b := 3)
    (y₀ := 2) (d₀ := 1) (y₁ := 20 / 3) (d₁ := 5) (by norm_num)
    ((by fun_prop : Continuous fun t : ℝ ↦ 2 * (t - 1)).intervalIntegrable 1 3)
    (fun t ht ↦ by linarith [ht.1]) hbddL hbddR hint1.symm hint2
  refine ⟨hcd, hconv, h0a, h1a, h2a, h0b, h1b, h2b, fun x hx ↦ ?_⟩
  exact ⟨(hbd x hx).1, (hbd x hx).2.trans (by linarith)⟩

end Papers.arxiv_2505_22975
