module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dante de Roos, Ben Chugg, Peter Grünwald,
   Aaditya Ramdas, "Rao-Blackwellized e-variables", arXiv:2512.16759,
   https://arxiv.org/abs/2512.16759. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16759.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Concave Utility Extensions, Trichotomy, and Log-Utility `eRatio` Bound

This module develops order-continuous extensions of concave utilities `f : (0, ∞) → ℝ` onto
`ℝ≥0∞ = [0, ∞]`, establishes their asymptotic trichotomy and local boundedness, and proves the
`eRatio` inequality for extended log-utility.

## Main declarations

- **Concave utility extensions & trichotomy**: `extendConcaveUtility_log`,
  `tendsto_extendConcaveUtility_zero`, `tendsto_extendConcaveUtility_top`,
  `continuous_extendConcaveUtility`,
  `hasWellDefinedExpectation_extendConcaveUtility_of_bddAbove`,
  `hasWellDefinedExpectation_extendConcaveUtility_of_bddBelow`,
  `exists_add_bound_of_concaveOn_monotoneOn`,
  `monotoneOn_or_eventually_decreasing`.
- **Log-utility integration and `eRatio` bound**: `measurable_extendLogUtility`,
  `integrable_log_of_lintegral_lt_top`, `erealExpectation_eq_coe_integral`,
  `erealExpectation_extendLogUtility_le_of_eRatio`.

## Source correspondence

From `main.tex` (`arXiv:2512.16759v2`):
Section 2.1 (`main.tex:87`), Section 2.3 (`main.tex:131-175`), and
Appendix C (`main.tex:444-531`).

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16759

/-! ### Concave utility extensions and trichotomy -/

section ConcaveUtilityExtension

theorem extendConcaveUtility_log : extendConcaveUtility Real.log = extendLogUtility := by
  ext x
  by_cases hx0 : x = 0
  · subst hx0; rw [extendConcaveUtility_zero, extendLogUtility_zero]
    exact (EReal.tendsto_coe_nhds_bot_iff.mpr Real.tendsto_log_nhdsGT_zero).liminf_eq
  by_cases hxtop : x = ⊤
  · subst hxtop; rw [extendConcaveUtility_top, extendLogUtility_top]
    exact (EReal.tendsto_coe_nhds_top_iff.mpr Real.tendsto_log_atTop).liminf_eq
  rw [extendConcaveUtility_def, extendLogUtility_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hx0), ite_eq_right_iff.mpr (fun h ↦ absurd h hxtop),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hx0), ite_eq_right_iff.mpr (fun h ↦ absurd h hxtop)]

private lemma concaveOn_Ioi_secant_le_left {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    {x a b : ℝ} (hx0 : 0 < x) (hxa : x ≤ a) (hab : a < b) :
    f x ≤ f a + ((f b - f a) / (b - a)) * (x - a) := by
  rcases hxa.eq_or_lt with rfl | hlt; · simp
  have hsl := hf.slope_anti_adjacent hx0 (hx0.trans (hlt.trans hab)) hlt hab
  have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul; linarith

private lemma concaveOn_Ioi_secant_le_right {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    {a b x : ℝ} (ha0 : 0 < a) (hab : a < b) (hbx : b ≤ x) :
    f x ≤ f b + ((f b - f a) / (b - a)) * (x - b) := by
  rcases hbx.eq_or_lt with rfl | hlt; · simp
  have hsl := hf.slope_anti_adjacent ha0 (ha0.trans (hab.trans hlt)) hab hlt
  have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul; linarith

private lemma concaveOn_Ioi_bddAbove_near_zero {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    {c : ℝ} : ∃ M : ℝ, ∀ x ∈ Ioc 0 c, f x ≤ M := by
  refine ⟨f c + |f (c + 1) - f c| * c, fun x hx ↦ ?_⟩
  have hsec := concaveOn_Ioi_secant_le_left hf hx.1 hx.2 (lt_add_one c)
  have h1 : (f (c + 1) - f c) / (c + 1 - c) * (x - c) ≤ |f (c + 1) - f c| * c := by
    rw [add_sub_cancel_left, div_one]
    calc (f (c + 1) - f c) * (x - c) ≤ |(f (c + 1) - f c) * (x - c)| := le_abs_self _
      _ = |f (c + 1) - f c| * |x - c| := abs_mul _ _
      _ ≤ |f (c + 1) - f c| * c := by
          gcongr; rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]; linarith [hx.1]
  linarith

private lemma concaveOn_Ioi_of_lt_right {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hfab : f b < f a) :
    AntitoneOn f (Ici b) ∧ Tendsto f atTop atBot ∧ ∃ M : ℝ, ∀ x ∈ Ioi 0, f x ≤ M := by
  set s := (f b - f a) / (b - a)
  have hs : s < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hfab) (sub_pos.mpr hab)
  have hanti : AntitoneOn f (Ici b) := fun x hx y _ hxy ↦ by
    rcases hxy.eq_or_lt with rfl | hlt; · exact le_rfl
    rcases (hx : b ≤ x).eq_or_lt with rfl | hbx
    · have := concaveOn_Ioi_secant_le_right hf ha0 hab hlt.le
      nlinarith [sub_pos.mpr hlt]
    · have h1 := hf.slope_anti_adjacent ha0 (ha0.trans (hab.trans hbx)) hab hbx
      have h2 := hf.slope_anti_adjacent (ha0.trans hab) (ha0.trans (hab.trans (hbx.trans hlt)))
        hbx hlt
      have h3 := (div_le_iff₀ (sub_pos.mpr hlt)).mp (h2.trans (h1.trans hs.le))
      linarith [show 0 * (y - x) = 0 from zero_mul _]
  have htend : Tendsto f atTop atBot := tendsto_atTop_atBot.mpr fun C ↦
    ⟨max b (b + (C - f b) / s), fun x hx ↦ by
      have h1 := concaveOn_Ioi_secant_le_right hf ha0 hab ((le_max_left _ _).trans hx)
      have h2 : s * (x - b) ≤ C - f b := by
        calc s * (x - b) ≤ s * ((C - f b) / s) :=
              mul_le_mul_of_nonpos_left (by linarith [(le_max_right _ _).trans hx]) hs.le
          _ = C - f b := mul_div_cancel₀ _ hs.ne
      linarith⟩
  obtain ⟨M₁, hM₁⟩ := concaveOn_Ioi_bddAbove_near_zero hf (c := a)
  set M₂ := f a + |(f a - f (a / 2)) / (a - a / 2)| * (b - a)
  refine ⟨hanti, htend, max M₁ (max (f b) M₂), fun x hx ↦ ?_⟩
  rcases le_or_gt x a with hxa | hax
  · exact (hM₁ x ⟨hx, hxa⟩).trans (le_max_left _ _)
  rcases le_or_gt b x with hbx | hxb
  · exact (hanti le_rfl hbx hbx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hmid := concaveOn_Ioi_secant_le_right hf (half_pos ha0) (half_lt_self ha0) hax.le
  have hle : (f a - f (a / 2)) / (a - a / 2) * (x - a) ≤
      |(f a - f (a / 2)) / (a - a / 2)| * (b - a) := calc
    _ ≤ |(f a - f (a / 2)) / (a - a / 2) * (x - a)| := le_abs_self _
    _ = |(f a - f (a / 2)) / (a - a / 2)| * |x - a| := abs_mul _ _
    _ ≤ |(f a - f (a / 2)) / (a - a / 2)| * (b - a) := by
        gcongr; rw [abs_of_nonneg (sub_nonneg.mpr hax.le)]; linarith
  exact (le_trans (by linarith) (le_max_right (f b) M₂)).trans (le_max_right _ _)

private lemma concaveOn_Ioi_monoOn_of_lt_left {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hfab : f a < f b) :
    MonotoneOn f (Ioc 0 a) := fun x hx y hy hxy ↦ by
  have hs : 0 < (f b - f a) / (b - a) := div_pos (sub_pos.mpr hfab) (sub_pos.mpr hab)
  rcases hxy.eq_or_lt with rfl | hlt; · exact le_rfl
  rcases hy.2.eq_or_lt with rfl | hya
  · have := concaveOn_Ioi_secant_le_left hf hx.1 hlt.le hab
    nlinarith [sub_neg.mpr hlt]
  · have h1 := hf.slope_anti_adjacent hy.1 (ha0.trans hab) hya hab
    have h2 := hf.slope_anti_adjacent hx.1 ha0 hlt hya
    have h3 := (le_div_iff₀ (sub_pos.mpr hlt)).mp (hs.le.trans (h1.trans h2))
    linarith [show 0 * (y - x) = 0 from zero_mul _]

private lemma tendsto_nhdsGT_zero_of_monotoneOn {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hm : MonotoneOn f (Ioc 0 a)) :
    Tendsto (fun t : ℝ ↦ (f t : EReal)) (𝓝[>] 0) (𝓝 (⨅ t : Ioc 0 a, (f t.1 : EReal))) := by
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    exact hl.trans_le (iInf_le (fun s : Ioc 0 a ↦ (f s.1 : EReal)) ⟨t, ht.1, ht.2.le⟩)
  · obtain ⟨t₀, ht₀⟩ := iInf_lt_iff.mp hu
    filter_upwards [Ioo_mem_nhdsGT t₀.2.1] with t ht
    exact (EReal.coe_le_coe_iff.mpr (hm ⟨ht.1, ht.2.le.trans t₀.2.2⟩ t₀.2 ht.2.le)).trans_lt ht₀

private lemma tendsto_nhdsGT_zero_of_antitoneOn {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hm : AntitoneOn f (Ioc 0 a)) :
    Tendsto (fun t : ℝ ↦ (f t : EReal)) (𝓝[>] 0) (𝓝 (⨆ t : Ioc 0 a, (f t.1 : EReal))) := by
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨t₀, ht₀⟩ := lt_iSup_iff.mp hl
    filter_upwards [Ioo_mem_nhdsGT t₀.2.1] with t ht
    exact ht₀.trans_le (EReal.coe_le_coe_iff.mpr (hm ⟨ht.1, ht.2.le.trans t₀.2.2⟩ t₀.2 ht.2.le))
  · filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    exact (le_iSup (fun s : Ioc 0 a ↦ (f s.1 : EReal)) ⟨t, ht.1, ht.2.le⟩).trans_lt hu

private lemma tendsto_atTop_of_monotoneOn {f : ℝ → ℝ} {b : ℝ} (hm : MonotoneOn f (Ici b)) :
    Tendsto (fun t : ℝ ↦ (f t : EReal)) atTop (𝓝 (⨆ t : Ici b, (f t.1 : EReal))) := by
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨t₀, ht₀⟩ := lt_iSup_iff.mp hl
    filter_upwards [Ici_mem_atTop t₀.1] with t ht
    exact ht₀.trans_le (EReal.coe_le_coe_iff.mpr (hm t₀.2 (t₀.2.trans ht) ht))
  · filter_upwards [Ici_mem_atTop b] with t ht
    exact (le_iSup (fun s : Ici b ↦ (f s.1 : EReal)) ⟨t, ht⟩).trans_lt hu

theorem tendsto_extendConcaveUtility_zero {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f) :
    Tendsto (fun t : ℝ ↦ (f t : EReal)) (𝓝[>] 0) (𝓝 (extendConcaveUtility f 0)) := by
  rw [extendConcaveUtility_zero]
  by_cases hex : ∃ a b : ℝ, 0 < a ∧ a < b ∧ f a < f b
  · obtain ⟨a, b, ha0, hab, hfab⟩ := hex
    have ht := tendsto_nhdsGT_zero_of_monotoneOn ha0
      (concaveOn_Ioi_monoOn_of_lt_left hf ha0 hab hfab)
    simpa only [ht.liminf_eq] using ht
  · have hanti : AntitoneOn f (Ioi 0) := fun x hx y hy hxy ↦ by
      rcases hxy.eq_or_lt with rfl | hlt; · exact le_rfl
      by_contra h; push Not at h; exact hex ⟨x, y, hx, hlt, h⟩
    have ht := tendsto_nhdsGT_zero_of_antitoneOn zero_lt_one (hanti.mono Ioc_subset_Ioi_self)
    simpa only [ht.liminf_eq] using ht

theorem tendsto_extendConcaveUtility_top {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f) :
    Tendsto (fun t : ℝ ↦ (f t : EReal)) atTop (𝓝 (extendConcaveUtility f ⊤)) := by
  rw [extendConcaveUtility_top]
  by_cases hex : ∃ a b : ℝ, 0 < a ∧ a < b ∧ f b < f a
  · obtain ⟨a, b, ha0, hab, hfab⟩ := hex
    have ht : Tendsto (fun t : ℝ ↦ (f t : EReal)) atTop (𝓝 ⊥) :=
      EReal.tendsto_coe_nhds_bot_iff.mpr (concaveOn_Ioi_of_lt_right hf ha0 hab hfab).2.1
    simpa only [ht.liminf_eq] using ht
  · have hmono : MonotoneOn f (Ioi 0) := fun x hx y hy hxy ↦ by
      rcases hxy.eq_or_lt with rfl | hlt; · exact le_rfl
      by_contra h; push Not at h; exact hex ⟨x, y, hx, hlt, h⟩
    have ht := tendsto_atTop_of_monotoneOn (b := 1) (hmono.mono (Ici_subset_Ioi.mpr zero_lt_one))
    simpa only [ht.liminf_eq] using ht

theorem continuous_extendConcaveUtility {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f) :
    Continuous (extendConcaveUtility f) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx0 : x = 0
  · subst hx0; rw [ContinuousAt, tendsto_nhds]; intro s hs hs_mem
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((tendsto_extendConcaveUtility_zero hf).eventually (hs.mem_nhds hs_mem))
    filter_upwards [Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ)] with y hy
    by_cases hy0 : y = 0; · simpa [hy0] using hs_mem
    have hytop : y ≠ ⊤ := (hy.trans ENNReal.ofReal_lt_top).ne
    have hy_r : y.toReal ∈ Ioo 0 δ :=
      ⟨ENNReal.toReal_pos hy0 hytop, ENNReal.toReal_lt_of_lt_ofReal hy⟩
    change extendConcaveUtility f y ∈ s
    rw [← ENNReal.ofReal_toReal hytop, extendConcaveUtility_ofReal hy_r.1]; exact hsub hy_r
  by_cases hxtop : x = ⊤
  · subst hxtop; rw [ContinuousAt, tendsto_nhds]; intro s hs hs_mem
    obtain ⟨M, hsub⟩ := mem_atTop_sets.mp
      ((tendsto_extendConcaveUtility_top hf).eventually (hs.mem_nhds hs_mem))
    filter_upwards [Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := max M 1))] with y hy
    by_cases hytop : y = ⊤; · simpa [hytop] using hs_mem
    have hlt : max M 1 < y.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hytop).mp hy
    have hy0 : 0 < y.toReal := by linarith [le_max_right M 1]
    change extendConcaveUtility f y ∈ s
    rw [← ENNReal.ofReal_toReal hytop, extendConcaveUtility_ofReal hy0]
    exact hsub y.toReal ((le_max_left M 1).trans hlt.le)
  have hx_open : Ioo (0 : ℝ≥0∞) ⊤ ∈ 𝓝 x :=
    isOpen_Ioo.mem_nhds ⟨pos_iff_ne_zero.mpr hx0, lt_top_iff_ne_top.mpr hxtop⟩
  have hcont : ContinuousAt (fun y : ℝ≥0∞ ↦ (f y.toReal : EReal)) x :=
    continuous_coe_real_ereal.continuousAt.comp
      (((hf.continuousOn isOpen_Ioi).continuousAt
        (isOpen_Ioi.mem_nhds (ENNReal.toReal_pos hx0 hxtop))).comp
          (ENNReal.continuousAt_toReal hxtop))
  refine hcont.congr_of_eventuallyEq (eventually_of_mem hx_open fun y hy ↦ ?_)
  conv_lhs => rw [← ENNReal.ofReal_toReal hy.2.ne,
    extendConcaveUtility_ofReal (ENNReal.toReal_pos hy.1.ne' hy.2.ne)]

private lemma extendConcaveUtility_le_of_bddAbove {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    {C : ℝ} (hC : ∀ x ∈ Ioi 0, f x ≤ C) (x : ℝ≥0∞) :
    extendConcaveUtility f x ≤ (C : EReal) := by
  by_cases h0 : x = 0
  · rw [h0]; exact le_of_tendsto (tendsto_extendConcaveUtility_zero hf)
      (eventually_nhdsWithin_of_forall fun t ht ↦ EReal.coe_le_coe_iff.mpr (hC t ht))
  by_cases htop : x = ⊤
  · rw [htop]; exact le_of_tendsto (tendsto_extendConcaveUtility_top hf)
      (eventually_atTop.mpr
        ⟨1, fun t ht ↦ EReal.coe_le_coe_iff.mpr (hC t (zero_lt_one.trans_le ht))⟩)
  rw [← ENNReal.ofReal_toReal htop, extendConcaveUtility_ofReal (ENNReal.toReal_pos h0 htop)]
  exact EReal.coe_le_coe_iff.mpr (hC _ (ENNReal.toReal_pos h0 htop))

theorem hasWellDefinedExpectation_extendConcaveUtility_of_bddAbove {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioi 0) f) {C : ℝ} (hC : ∀ x ∈ Ioi 0, f x ≤ C) (X : Ω → ℝ≥0∞) :
    HasWellDefinedExpectation P (fun ω ↦ extendConcaveUtility f (X ω)) :=
  hasWellDefinedExpectation_of_bddAbove fun ω ↦ extendConcaveUtility_le_of_bddAbove hf hC (X ω)

theorem hasWellDefinedExpectation_extendConcaveUtility_of_bddBelow {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioi 0) f) {C : ℝ} (hC : ∀ x ∈ Ioi 0, C ≤ f x) (X : Ω → ℝ≥0∞) :
    HasWellDefinedExpectation P (fun ω ↦ extendConcaveUtility f (X ω)) := by
  refine hasWellDefinedExpectation_of_bddBelow (C := C) fun ω ↦ ?_
  by_cases h0 : X ω = 0
  · rw [h0]; exact ge_of_tendsto (tendsto_extendConcaveUtility_zero hf)
      (eventually_nhdsWithin_of_forall fun t ht ↦ EReal.coe_le_coe_iff.mpr (hC t ht))
  by_cases htop : X ω = ⊤
  · rw [htop]; exact ge_of_tendsto (tendsto_extendConcaveUtility_top hf)
      (eventually_atTop.mpr
        ⟨1, fun t ht ↦ EReal.coe_le_coe_iff.mpr (hC t (zero_lt_one.trans_le ht))⟩)
  rw [← ENNReal.ofReal_toReal htop, extendConcaveUtility_ofReal (ENNReal.toReal_pos h0 htop)]
  exact EReal.coe_le_coe_iff.mpr (hC _ (ENNReal.toReal_pos h0 htop))

lemma exists_add_bound_of_concaveOn_monotoneOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    (hm : MonotoneOn f (Ioi 0)) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ≥0∞,
      erealPosPart (extendConcaveUtility f (x + ENNReal.ofReal η)) ≤
        erealPosPart (extendConcaveUtility f x) + ENNReal.ofReal M := by
  set M := max (max (f (2 * η)) 0) (max (f (2 * η) - f η) 1)
  have hM1 : f (2 * η) ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM2 : f (2 * η) - f η ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM0 : 0 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨M, by positivity, fun x ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_add, extendConcaveUtility_ofReal hη, erealPosPart_coe]
    have hle : f η ≤ f (2 * η) := hm (mem_Ioi.mpr hη) (mem_Ioi.mpr (by linarith)) (by linarith)
    exact (ENNReal.ofReal_le_ofReal (hle.trans hM1)).trans le_add_self
  by_cases hxtop : x = ⊤
  · subst hxtop; rw [top_add]; exact le_self_add
  have hxr : 0 < x.toReal := ENNReal.toReal_pos hx0 hxtop
  have hadd_eq : x + ENNReal.ofReal η = ENNReal.ofReal (x.toReal + η) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hxtop, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hη.le]
  rw [hadd_eq, extendConcaveUtility_ofReal (by linarith)]
  conv_lhs => rw [erealPosPart_coe]
  conv_rhs => rw [← ENNReal.ofReal_toReal hxtop, extendConcaveUtility_ofReal hxr, erealPosPart_coe]
  rcases le_total x.toReal η with hxη | hxη
  · have hle : f (x.toReal + η) ≤ f (2 * η) :=
      hm (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) (by linarith)
    exact (ENNReal.ofReal_le_ofReal (hle.trans hM1)).trans le_add_self
  rcases hxη.eq_or_lt with heq | hlt
  · have hle : f (x.toReal + η) ≤ M := by rw [← heq, ← two_mul]; exact hM1
    exact (ENNReal.ofReal_le_ofReal hle).trans le_add_self
  have hnorm : ∀ u v w : ℝ, (-u - -v) / w = -((u - v) / w) := fun u v w ↦ by ring
  have hs1 : (f (x.toReal + η) - f x.toReal) / η ≤
      (f (x.toReal + η) - f η) / (x.toReal + η - η) := by
    have h1 := hf.neg.secant_mono_aux3 (x := η) (y := x.toReal) (z := x.toReal + η)
      (mem_Ioi.mpr hη) (mem_Ioi.mpr (by linarith)) hlt (by linarith)
    simp only [Pi.neg_apply, add_sub_cancel_left] at h1
    rw [hnorm, hnorm, neg_le_neg_iff] at h1
    exact h1
  have hs2 : (f (x.toReal + η) - f η) / (x.toReal + η - η) ≤ (f (2 * η) - f η) / η := by
    have h2 := hf.neg.secant_mono_aux2 (x := η) (y := 2 * η) (z := x.toReal + η)
      (mem_Ioi.mpr hη) (mem_Ioi.mpr (by linarith)) (by linarith) (by linarith)
    simp only [Pi.neg_apply] at h2
    rw [show 2 * η - η = η by ring, hnorm, hnorm, neg_le_neg_iff] at h2
    exact h2
  have hsl := (div_le_div_iff_of_pos_right hη).mp (hs1.trans hs2)
  calc ENNReal.ofReal (f (x.toReal + η))
      ≤ ENNReal.ofReal (max (f x.toReal) 0 + M) :=
          ENNReal.ofReal_le_ofReal (by linarith [le_max_left (f x.toReal) 0])
    _ = ENNReal.ofReal (f x.toReal) + ENNReal.ofReal M := by
          rw [ENNReal.ofReal_add (le_max_right _ _) hM0]; simp

theorem monotoneOn_or_eventually_decreasing {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f) :
    (⊥ < extendConcaveUtility f ⊤ ∧ MonotoneOn f (Ioi 0) ∧
      Monotone (extendConcaveUtility f)) ∨
    (extendConcaveUtility f ⊤ = ⊥ ∧ extendConcaveUtility f 0 = ⊥ ∧
      (∃ M : ℝ, ∀ x : ℝ≥0∞, extendConcaveUtility f x ≤ (M : EReal)) ∧
      (∃ a₀ : ℝ, 0 < a₀ ∧ MonotoneOn f (Ioc 0 a₀)) ∧
      (∃ b₀ : ℝ, 0 < b₀ ∧ AntitoneOn f (Ici b₀))) ∨
    (extendConcaveUtility f ⊤ = ⊥ ∧ (∃ L : ℝ, extendConcaveUtility f 0 = (L : EReal)) ∧
      (∃ M : ℝ, ∀ x : ℝ≥0∞, extendConcaveUtility f x ≤ (M : EReal)) ∧
      (∃ b₀ : ℝ, 0 < b₀ ∧ AntitoneOn f (Ici b₀)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x ≤ ENNReal.ofReal δ,
        erealPosPart (extendConcaveUtility f x) ≤ ENNReal.ofReal C ∧
        erealNegPart (extendConcaveUtility f x) ≤ ENNReal.ofReal C)) := by
  by_cases htop : ⊥ < extendConcaveUtility f ⊤
  · left
    have hmono_Ioi : MonotoneOn f (Ioi 0) := fun x hx y hy hxy ↦ by
      rcases hxy.eq_or_lt with rfl | hlt; · exact le_rfl
      by_contra h; push Not at h
      have hbot : extendConcaveUtility f ⊤ = ⊥ := by
        rw [extendConcaveUtility_top]
        exact (EReal.tendsto_coe_nhds_bot_iff.mpr
          (concaveOn_Ioi_of_lt_right hf hx hlt h).2.1).liminf_eq
      exact htop.ne' hbot
    have hmono_ext : Monotone (extendConcaveUtility f) := fun x y hxy ↦ by
      rcases hxy.eq_or_lt with rfl | hlt; · exact le_rfl
      by_cases hx0 : x = 0
      · subst hx0; refine le_of_tendsto (tendsto_extendConcaveUtility_zero hf) ?_
        by_cases hytop : y = ⊤
        · subst hytop; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          exact (EReal.coe_le_coe_iff.mpr (hmono_Ioi ht.1 zero_lt_one ht.2.le)).trans
            (ge_of_tendsto (tendsto_extendConcaveUtility_top hf)
              (eventually_atTop.mpr ⟨1, fun s hs ↦
                EReal.coe_le_coe_iff.mpr (hmono_Ioi zero_lt_one (zero_lt_one.trans_le hs) hs)⟩))
        have hyr : 0 < y.toReal := ENNReal.toReal_pos hlt.ne' hytop
        filter_upwards [Ioo_mem_nhdsGT hyr] with t ht
        rw [← ENNReal.ofReal_toReal hytop, extendConcaveUtility_ofReal hyr]
        exact EReal.coe_le_coe_iff.mpr (hmono_Ioi ht.1 hyr ht.2.le)
      by_cases hytop : y = ⊤
      · subst hytop; have hxr := ENNReal.toReal_pos hx0 hlt.ne
        rw [← ENNReal.ofReal_toReal hlt.ne, extendConcaveUtility_ofReal hxr]
        exact ge_of_tendsto (tendsto_extendConcaveUtility_top hf)
          (eventually_atTop.mpr ⟨x.toReal, fun s hs ↦
            EReal.coe_le_coe_iff.mpr (hmono_Ioi hxr (hxr.trans_le hs) hs)⟩)
      have hxr := ENNReal.toReal_pos hx0 hlt.ne_top
      have hyr := ENNReal.toReal_pos (pos_iff_ne_zero.mp (pos_of_gt hlt)) hytop
      rw [← ENNReal.ofReal_toReal hlt.ne_top, extendConcaveUtility_ofReal hxr]
      conv_rhs => rw [← ENNReal.ofReal_toReal hytop, extendConcaveUtility_ofReal hyr]
      exact EReal.coe_le_coe_iff.mpr
        (hmono_Ioi hxr hyr ((ENNReal.toReal_le_toReal hlt.ne_top hytop).mpr hlt.le))
    exact ⟨htop, hmono_Ioi, hmono_ext⟩
  have htop_eq : extendConcaveUtility f ⊤ = ⊥ := le_bot_iff.mp (not_lt.mp htop)
  have hex_r : ∃ a b : ℝ, 0 < a ∧ a < b ∧ f b < f a := by
    by_contra h; push Not at h
    have hmono : MonotoneOn f (Ioi 0) := fun x hx y hy hxy ↦
      hxy.eq_or_lt.elim (fun heq ↦ heq ▸ le_rfl) (fun hlt ↦ h x y hx hlt)
    have hge : (f 1 : EReal) ≤ extendConcaveUtility f ⊤ :=
      ge_of_tendsto (tendsto_extendConcaveUtility_top hf) (eventually_atTop.mpr ⟨1, fun s hs ↦
        EReal.coe_le_coe_iff.mpr (hmono zero_lt_one (zero_lt_one.trans_le hs) hs)⟩)
    rw [htop_eq] at hge; exact (EReal.bot_lt_coe (f 1)).not_ge hge
  obtain ⟨a, b, ha0, hab, hfab⟩ := hex_r
  obtain ⟨hanti_b, _, M, hM⟩ := concaveOn_Ioi_of_lt_right hf ha0 hab hfab
  have hM_ext : ∀ x : ℝ≥0∞, extendConcaveUtility f x ≤ (M : EReal) :=
    extendConcaveUtility_le_of_bddAbove hf hM
  by_cases hz : extendConcaveUtility f 0 = ⊥
  · right; left
    have hex_l : ∃ a₁ b₁ : ℝ, 0 < a₁ ∧ a₁ < b₁ ∧ f a₁ < f b₁ := by
      by_contra h; push Not at h
      have hanti0 : AntitoneOn f (Ioi 0) := fun x hx y hy hxy ↦
        hxy.eq_or_lt.elim (fun heq ↦ heq ▸ le_rfl) (fun hlt ↦ h x y hx hlt)
      have hge : (f 1 : EReal) ≤ extendConcaveUtility f 0 :=
        ge_of_tendsto (tendsto_extendConcaveUtility_zero hf)
          (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦
            EReal.coe_le_coe_iff.mpr (hanti0 ht.1 zero_lt_one ht.2.le))
      rw [hz] at hge; exact (EReal.bot_lt_coe (f 1)).not_ge hge
    obtain ⟨a₁, b₁, ha₁, hab₁, hfab₁⟩ := hex_l
    exact ⟨htop_eq, hz, ⟨M, hM_ext⟩,
      ⟨a₁, ha₁, concaveOn_Ioi_monoOn_of_lt_left hf ha₁ hab₁ hfab₁⟩,
      ⟨b, ha0.trans hab, hanti_b⟩⟩
  · right; right
    obtain ⟨M₀, hM₀⟩ := concaveOn_Ioi_bddAbove_near_zero hf (c := 1)
    have hz_lt : extendConcaveUtility f 0 < ⊤ :=
      (le_of_tendsto (tendsto_extendConcaveUtility_zero hf)
        (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦
          EReal.coe_le_coe_iff.mpr (hM₀ t ⟨ht.1, ht.2.le⟩))).trans_lt (EReal.coe_lt_top M₀)
    set L := (extendConcaveUtility f 0).toReal
    have hL : extendConcaveUtility f 0 = (L : EReal) := (EReal.coe_toReal hz_lt.ne hz).symm
    refine ⟨htop_eq, ⟨L, hL⟩, ⟨M, hM_ext⟩, ⟨b, ha0.trans hab, hanti_b⟩, fun δ hδ ↦ ?_⟩
    obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((tendsto_extendConcaveUtility_zero hf).eventually (isOpen_Ioo.mem_nhds
        (by rw [hL]; exact ⟨EReal.coe_lt_coe_iff.mpr (by linarith),
          EReal.coe_lt_coe_iff.mpr (by linarith)⟩ :
          extendConcaveUtility f 0 ∈ Ioo ((L - 1 : ℝ) : EReal) ((L + 1 : ℝ) : EReal))))
    set η₀ := min (η / 2) δ
    have hη₀ : 0 < η₀ := lt_min (half_pos hη) hδ
    obtain ⟨m₁, hm₁⟩ := isCompact_Icc.bddBelow_image
      ((hf.continuousOn isOpen_Ioi).mono fun _ hx ↦ mem_Ioi.mpr (hη₀.trans_le hx.1))
    set C := max (max |L| (|L - 1| + 1)) (max |m₁| |M|)
    refine ⟨C, fun x hx ↦ ?_⟩
    have hlow : -(C : EReal) ≤ extendConcaveUtility f x := by
      rw [← EReal.coe_neg]
      by_cases hx0 : x = 0
      · rw [hx0, hL, EReal.coe_le_coe_iff]
        linarith [neg_abs_le L, le_max_left |L| (|L - 1| + 1),
          le_max_left (max |L| (|L - 1| + 1)) (max |m₁| |M|)]
      have hxtop : x ≠ ⊤ := (hx.trans_lt ENNReal.ofReal_lt_top).ne
      have hxr : 0 < x.toReal := ENNReal.toReal_pos hx0 hxtop
      have hxδ : x.toReal ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ.le hx
      rw [← ENNReal.ofReal_toReal hxtop, extendConcaveUtility_ofReal hxr, EReal.coe_le_coe_iff]
      by_cases hxη : x.toReal < η₀
      · have h1 :=
          (hsub ⟨hxr, hxη.trans_le ((min_le_left _ _).trans (half_lt_self hη).le)⟩).1
        rw [EReal.coe_lt_coe_iff] at h1
        have hC1 : |L - 1| + 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
        linarith [neg_abs_le (L - 1)]
      push Not at hxη
      have hm_le : m₁ ≤ f x.toReal := hm₁ ⟨x.toReal, ⟨hxη, hxδ⟩, rfl⟩
      have hC2 : |m₁| ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      linarith [neg_abs_le m₁]
    have hup : extendConcaveUtility f x ≤ (C : EReal) :=
      (hM_ext x).trans (EReal.coe_le_coe_iff.mpr
        ((le_abs_self M).trans ((le_max_right _ _).trans (le_max_right _ _))))
    refine ⟨by rw [erealPosPart_def]; exact (EReal.toENNReal_le_toENNReal hup).trans (by simp), ?_⟩
    rw [erealNegPart_def]
    exact (EReal.toENNReal_le_toENNReal
      (by simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr hlow)).trans (by simp)

end ConcaveUtilityExtension

/-! ### Log-utility integration and `eRatio` bound -/

section LogUtilityERatio

lemma measurable_extendLogUtility : Measurable extendLogUtility := by
  have heq : extendLogUtility = fun x ↦
      if x = 0 then ⊥ else if x = ⊤ then ⊤ else (Real.log x.toReal : EReal) :=
    funext extendLogUtility_def
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite (measurableSet_singleton ⊤) measurable_const
      measurable_id.ennreal_toReal.log.coe_real_ereal)

lemma integrable_log_of_lintegral_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → ℝ≥0∞} (hE_meas : Measurable E)
    (hE_ae : (fun ω ↦ extendLogUtility (E ω)) =ᵐ[P] fun ω ↦ (Real.log (E ω).toReal : EReal))
    (hpos : ∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P < ⊤)
    (hneg : ∫⁻ ω, erealNegPart (extendLogUtility (E ω)) ∂P < ⊤) :
    Integrable (fun ω ↦ Real.log (E ω).toReal) P := by
  refine ⟨hE_meas.ennreal_toReal.log.aestronglyMeasurable, ?_⟩
  have hle : (fun ω ↦ ‖Real.log (E ω).toReal‖ₑ) ≤ᵐ[P]
      fun ω ↦ erealPosPart (extendLogUtility (E ω)) + erealNegPart (extendLogUtility (E ω)) := by
    filter_upwards [hE_ae] with ω hω
    rw [hω, erealPosPart_coe, erealNegPart_coe, Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 (Real.log (E ω).toReal) with hx | hx
    · rw [abs_of_nonneg hx]; exact le_self_add
    · rw [abs_of_nonpos hx]; exact le_add_self
  have hm1 : Measurable fun ω ↦ erealPosPart (extendLogUtility (E ω)) :=
    measurable_erealPosPart.comp (measurable_extendLogUtility.comp hE_meas)
  rw [hasFiniteIntegral_iff_eNorm]
  exact (lintegral_mono_ae hle).trans_lt
    (by rw [lintegral_add_left hm1]; exact ENNReal.add_lt_top.mpr ⟨hpos, hneg⟩)

lemma erealExpectation_eq_coe_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → EReal} {f : Ω → ℝ} (hf_int : Integrable f P)
    (hYf : ∀ᵐ ω ∂P, Y ω = (f ω : EReal)) :
    erealExpectation P Y = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  have hpos_eq : ∫⁻ ω, erealPosPart (Y ω) ∂P = ENNReal.ofReal (∫ ω, max (f ω) 0 ∂P) := by
    rw [lintegral_congr_ae (hYf.mono fun ω hω ↦ by rw [hω, erealPosPart_coe])]
    have hmax : (fun ω ↦ ENNReal.ofReal (f ω)) = fun ω ↦ ENNReal.ofReal (max (f ω) 0) :=
      funext fun ω ↦ by simp
    rw [hmax]
    exact (ofReal_integral_eq_lintegral_ofReal hf_int.pos_part
      (Eventually.of_forall fun ω ↦ le_max_right _ _)).symm
  have hneg_eq : ∫⁻ ω, erealNegPart (Y ω) ∂P = ENNReal.ofReal (∫ ω, max (-f ω) 0 ∂P) := by
    rw [lintegral_congr_ae (hYf.mono fun ω hω ↦ by rw [hω, erealNegPart_coe])]
    have hmax : (fun ω ↦ ENNReal.ofReal (-f ω)) = fun ω ↦ ENNReal.ofReal (max (-f ω) 0) :=
      funext fun ω ↦ by simp
    rw [hmax]
    exact (ofReal_integral_eq_lintegral_ofReal hf_int.neg.pos_part
      (Eventually.of_forall fun ω ↦ le_max_right _ _)).symm
  have hp_nn : 0 ≤ ∫ ω, max (f ω) 0 ∂P := integral_nonneg fun ω ↦ le_max_right _ _
  have hn_nn : 0 ≤ ∫ ω, max (-f ω) 0 ∂P := integral_nonneg fun ω ↦ le_max_right _ _
  have hint_sub : ∫ ω, f ω ∂P = (∫ ω, max (f ω) 0 ∂P) - ∫ ω, max (-f ω) 0 ∂P := by
    have hdecomp : f = (fun ω ↦ max (f ω) 0) - fun ω ↦ max (-f ω) 0 := funext fun ω ↦ by
      simp only [Pi.sub_apply]
      rcases le_total 0 (f ω) with h | h <;> simp [h]
    conv_lhs => rw [hdecomp]
    exact integral_sub hf_int.pos_part hf_int.neg.pos_part
  rw [erealExpectation_def, hpos_eq, hneg_eq]
  simp [max_eq_left hp_nn, max_eq_left hn_nn, ← EReal.coe_sub, hint_sub]

theorem erealExpectation_extendLogUtility_le_of_eRatio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E G : Ω → ℝ≥0∞}
    (hE_meas : Measurable E) (hG_meas : Measurable G)
    (hE_top : ∀ᵐ ω ∂P, E ω < ⊤) (hG_top : ∀ᵐ ω ∂P, G ω < ⊤)
    (hzero : ∀ᵐ ω ∂P, G ω = 0 → E ω = 0) (hRatio : ∫⁻ ω, eRatio (E ω) (G ω) ∂P ≤ 1)
    (hE_pos : ∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P < ⊤)
    (hG_well : HasWellDefinedExpectation P (fun ω ↦ extendLogUtility (G ω))) :
    erealExpectation P (fun ω ↦ extendLogUtility (E ω)) ≤
      erealExpectation P (fun ω ↦ extendLogUtility (G ω)) := by
  by_cases hE_neg : ∫⁻ ω, erealNegPart (extendLogUtility (E ω)) ∂P = ⊤
  · rw [erealExpectation_def, hE_neg, EReal.coe_ennreal_top, EReal.sub_top]
    have hbot_sub : ∀ {p n : ℝ≥0∞}, p ≠ ⊤ → n ≠ ⊤ → ⊥ ≤ (p : EReal) - (n : EReal) := by
      intro p n hp hn
      lift p to ℝ≥0 using hp; lift n to ℝ≥0 using hn
      simp only [ENNReal.coe_nnreal_eq, EReal.coe_ennreal_ofReal, NNReal.zero_le_coe,
        max_eq_left, ← EReal.coe_sub]
      exact (EReal.bot_lt_coe _).le
    rcases hasWellDefinedExpectation_iff.mp hG_well with hG_pos | hG_neg
    · by_cases hGn : ∫⁻ ω, erealNegPart (extendLogUtility (G ω)) ∂P = ⊤
      · rw [erealExpectation_def, hGn, EReal.coe_ennreal_top, EReal.sub_top]
      · rw [erealExpectation_def]; exact hbot_sub hG_pos.ne hGn
    · by_cases hGp : ∫⁻ ω, erealPosPart (extendLogUtility (G ω)) ∂P = ⊤
      · rw [erealExpectation_def, hGp, EReal.coe_ennreal_top,
          EReal.top_sub (by simpa [EReal.coe_ennreal_eq_top_iff] using hG_neg.ne)]
        exact bot_le
      · rw [erealExpectation_def]; exact hbot_sub hGp hG_neg.ne
  · have hE_neg_lt : ∫⁻ ω, erealNegPart (extendLogUtility (E ω)) ∂P < ⊤ :=
      lt_top_iff_ne_top.mpr hE_neg
    have hE_neg_ae := ae_lt_top (show Measurable fun ω ↦ erealNegPart (extendLogUtility (E ω)) from
      measurable_erealNegPart.comp (measurable_extendLogUtility.comp hE_meas)) hE_neg_lt.ne
    have hE_pos_ae : ∀ᵐ ω ∂P, 0 < E ω := by
      filter_upwards [hE_neg_ae] with ω hω
      refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
      rw [h0, extendLogUtility_zero, erealNegPart_bot] at hω; exact lt_irrefl ⊤ hω
    have hG_pos_ae : ∀ᵐ ω ∂P, 0 < G ω :=
      hE_pos_ae.mp (hzero.mono fun ω hz hEp ↦ pos_iff_ne_zero.mpr fun h0 ↦ hEp.ne' (hz h0))
    let r : Ω → ℝ := fun ω ↦ (eRatio (E ω) (G ω)).toReal
    have hr_meas : Measurable (fun ω ↦ eRatio (E ω) (G ω)) := by
      rw [show (fun ω ↦ eRatio (E ω) (G ω)) = _ from funext fun ω ↦ eRatio_def (E ω) (G ω)]
      exact Measurable.ite ((hE_meas (measurableSet_singleton ⊤)).inter
        (hG_meas (measurableSet_singleton ⊤))) measurable_const (hE_meas.div hG_meas)
    have hr_top : ∀ᵐ ω ∂P, eRatio (E ω) (G ω) < ⊤ :=
      ae_lt_top hr_meas (hRatio.trans_lt ENNReal.one_lt_top).ne
    have hr_int : Integrable r P := by
      refine ⟨hr_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      refine (lintegral_congr_ae (hr_top.mono fun ω hω ↦ ?_)).trans_lt
        (hRatio.trans_lt ENNReal.one_lt_top)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hω.ne]
    have hr_integral_le : ∫ ω, r ω ∂P ≤ 1 := by
      have hof := ofReal_integral_eq_lintegral_ofReal hr_int
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      rw [lintegral_congr_ae (hr_top.mono fun ω hω ↦ ENNReal.ofReal_toReal hω.ne)] at hof
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
        (hof.symm ▸ hRatio.trans_eq ENNReal.ofReal_one.symm)
    let u : Ω → ℝ := fun ω ↦ Real.log (E ω).toReal
    let v : Ω → ℝ := fun ω ↦ Real.log (G ω).toReal
    have hu_ae : (fun ω ↦ extendLogUtility (E ω)) =ᵐ[P] fun ω ↦ (u ω : EReal) := by
      filter_upwards [hE_pos_ae, hE_top] with ω h0 htop
      rw [← ENNReal.ofReal_toReal htop.ne,
        extendLogUtility_ofReal (ENNReal.toReal_pos h0.ne' htop.ne)]
    have hv_ae : (fun ω ↦ extendLogUtility (G ω)) =ᵐ[P] fun ω ↦ (v ω : EReal) := by
      filter_upwards [hG_pos_ae, hG_top] with ω h0 htop
      rw [← ENNReal.ofReal_toReal htop.ne,
        extendLogUtility_ofReal (ENNReal.toReal_pos h0.ne' htop.ne)]
    have huv_ae : ∀ᵐ ω ∂P, u ω ≤ v ω + (r ω - 1) := by
      filter_upwards [hE_pos_ae, hE_top, hG_pos_ae, hG_top] with ω hE0 hEt hG0 hGt
      have hEp := ENNReal.toReal_pos hE0.ne' hEt.ne
      have hGp := ENNReal.toReal_pos hG0.ne' hGt.ne
      have hr_eq : r ω = (E ω).toReal / (G ω).toReal := by
        simp only [r, eRatio_of_ne_top hGt.ne, ENNReal.toReal_div]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hEp hGp)
      rw [Real.log_div hEp.ne' hGp.ne', ← hr_eq] at hlog; linarith
    have hm1 : Measurable fun ω ↦ erealNegPart (extendLogUtility (E ω)) :=
      measurable_erealNegPart.comp (measurable_extendLogUtility.comp hE_meas)
    have hG_neg_lt : ∫⁻ ω, erealNegPart (extendLogUtility (G ω)) ∂P < ⊤ := by
      have hle : (fun ω ↦ erealNegPart (extendLogUtility (G ω))) ≤ᵐ[P]
          fun ω ↦ erealNegPart (extendLogUtility (E ω)) + eRatio (E ω) (G ω) := by
        filter_upwards [hu_ae, hv_ae, huv_ae, hr_top] with ω hu hv huv hrt
        rw [hv, hu, erealNegPart_coe, erealNegPart_coe, ← ENNReal.ofReal_toReal hrt.ne]
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
      exact (lintegral_mono_ae hle).trans_lt (by
        rw [lintegral_add_left hm1]
        exact ENNReal.add_lt_top.mpr ⟨hE_neg_lt, hRatio.trans_lt ENNReal.one_lt_top⟩)
    have hu_int : Integrable u P :=
      integrable_log_of_lintegral_lt_top hE_meas hu_ae hE_pos hE_neg_lt
    by_cases hG_pos : ∫⁻ ω, erealPosPart (extendLogUtility (G ω)) ∂P = ⊤
    · have hG_exp : erealExpectation P (fun ω ↦ extendLogUtility (G ω)) = ⊤ := by
        rw [erealExpectation_def, hG_pos, EReal.coe_ennreal_top,
          EReal.top_sub (by simpa [EReal.coe_ennreal_eq_top_iff] using hG_neg_lt.ne)]
      rw [hG_exp]
      exact le_top
    · have hG_pos_lt : ∫⁻ ω, erealPosPart (extendLogUtility (G ω)) ∂P < ⊤ :=
        lt_top_iff_ne_top.mpr hG_pos
      have hv_int : Integrable v P :=
        integrable_log_of_lintegral_lt_top hG_meas hv_ae hG_pos_lt hG_neg_lt
      rw [erealExpectation_eq_coe_integral hu_int hu_ae,
        erealExpectation_eq_coe_integral hv_int hv_ae, EReal.coe_le_coe_iff]
      calc
        ∫ ω, u ω ∂P ≤ ∫ ω, (v ω + (r ω - 1)) ∂P :=
          integral_mono_ae hu_int (hv_int.add (hr_int.sub (integrable_const 1))) huv_ae
        _ = (∫ ω, v ω ∂P) + ∫ ω, (r ω - 1) ∂P :=
          integral_add hv_int (hr_int.sub (integrable_const 1))
        _ = (∫ ω, v ω ∂P) + ((∫ ω, r ω ∂P) - 1) := by
          rw [integral_sub hr_int (integrable_const 1), integral_const, probReal_univ, one_smul]
        _ ≤ ∫ ω, v ω ∂P := by linarith

end LogUtilityERatio

end Papers.arxiv_2512_16759
