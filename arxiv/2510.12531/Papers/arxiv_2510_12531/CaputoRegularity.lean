module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.BernsteinConvolution.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Locally Absolutely Continuous Caputo–Bernstein Regularity and Volterra Bridge

Provides the unconditional bridge from Volterra integral equations to pointwise Caputo–Bernstein
fractional differential equations on $(0, \infty)$ under minimal local absolute continuity:
continuity at $0^+$, differentiability on $(0, \infty)$ with continuous derivative `u'` integrable
on $(0, T]$ (`sub_eq_integral_Ioc_of_ac`, `continuousOn_bernsteinCaputoDeriv_of_ac`,
`integral_Ioc_bernsteinCaputoDeriv_eq_of_ac`, `bernsteinCaputoDeriv_eq_of_volterra_of_ac`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_12531

/-- Fundamental theorem of calculus on `[0, t]` from continuity at `0⁺`, differentiability on
`(0, ∞)`, continuous derivative on `(0, ∞)`, and local integrability of `u'` on `(0, T]`. -/
theorem sub_eq_integral_Ioc_of_ac {u u' : ℝ → ℝ}
    (hu_cont0 : ContinuousWithinAt u (Ici 0) 0)
    (hu_deriv : ∀ r > 0, HasDerivAt u (u' r) r) (hu'_cont : ContinuousOn u' (Ioi 0))
    (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T)) {t : ℝ} (ht : 0 ≤ t) :
    u t - u 0 = ∫ s in Ioc 0 t, u' s := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hsub : ∀ ε ∈ Ioo 0 t,
        u t - u ε = ∫ s in Ioc 0 t, (Ioc ε t).indicator u' s := by
      intro ε hε
      have hint_cc : IntervalIntegrable u' volume ε t :=
        (hu'_cont.mono (fun _ (hx : _ ∈ Icc ε t) ↦
          lt_of_lt_of_le hε.1 hx.1)).intervalIntegrable_of_Icc hε.2.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hu_deriv r (by
          rw [uIcc_of_le hε.2.le] at hr; exact hε.1.trans_le hr.1))
        hint_cc
      rw [intervalIntegral.integral_of_le hε.2.le,
        ← Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left hε.1.le),
        ← integral_indicator measurableSet_Ioc] at hftc
      exact hftc.symm
    have hlimL : Tendsto (fun ε ↦ u t - u ε) (𝓝[>] 0) (𝓝 (u t - u 0)) :=
      tendsto_const_nhds.sub (hu_cont0.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    have hlimR : Tendsto (fun ε ↦ ∫ s in Ioc 0 t, (Ioc ε t).indicator u' s)
        (𝓝[>] 0) (𝓝 (∫ s in Ioc 0 t, u' s)) := by
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun s ↦ ‖u' s‖)
        ?_ ?_ (hu'_int t ht_pos).norm ?_
      · refine eventually_nhdsWithin_of_forall fun ε _ ↦ ?_
        exact ((hu'_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable
          measurableSet_Ioc).indicator measurableSet_Ioc
      · refine eventually_nhdsWithin_of_forall fun ε _ ↦ ?_
        filter_upwards with s
        by_cases hs : s ∈ Ioc ε t <;> simp [hs]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s (hs : s ∈ Ioc 0 t)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT_of_mem ⟨le_rfl, hs.1⟩] with ε (hε : ε ∈ Ioo 0 s)
        simp [show s ∈ Ioc ε t from ⟨hε.2, hs.2⟩]
    exact tendsto_nhds_unique (hlimL.congr' (by
      filter_upwards [Ioo_mem_nhdsGT_of_mem ⟨le_rfl, ht_pos⟩] with ε hε
      exact hsub ε hε)) hlimR

/-- Continuity of `bernsteinCaputoDeriv a b ν u` on `(0, ∞)` when `u` is locally absolutely
continuous on `[0, ∞)` with continuous derivative `u'` on `(0, ∞)`. -/
theorem continuousOn_bernsteinCaputoDeriv_of_ac (a b : ℝ) {ν : Measure ℝ≥0}
    (hν : TauCeti.IsBernsteinLevyMeasure ν) {u u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt u (u' r) r) (hu'_cont : ContinuousOn u' (Ioi 0))
    (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T)) :
    ContinuousOn (bernsteinCaputoDeriv a b ν u) (Ioi 0) := by
  have hu'_eq : ∀ r > 0, deriv u r = u' r := fun r hr ↦ (hu_deriv r hr).deriv
  have hcongr_cap : ∀ t > 0, bernsteinCaputoDeriv a b ν u t =
      b * u' t + ∫ s in Ioc 0 t, u' (t - s) * bernsteinTail a ν s := fun t ht ↦ by
    rw [bernsteinCaputoDeriv_def, hu'_eq t ht, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [hu'_eq (t - s) (sub_pos.mpr hs.2)]
  intro t₀ (ht₀ : 0 < t₀)
  refine ContinuousAt.continuousWithinAt ?_
  have hsplit : ∀ t ∈ Ioo (3 * t₀ / 4) (5 * t₀ / 4),
      bernsteinCaputoDeriv a b ν u t = b * u' t +
        (∫ s in Ioc 0 (t₀ / 2), u' (t - s) * bernsteinTail a ν s) +
        (∫ r in Ioc 0 (t - t₀ / 2), u' r * bernsteinTail a ν (t - r)) := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hm_le : t₀ / 2 ≤ t := by linarith [ht.1]
    have hIoc : Ioc 0 t = Ioc 0 (t₀ / 2) ∪ Ioc (t₀ / 2) t :=
      (Ioc_union_Ioc_eq_Ioc (by linarith) hm_le).symm
    have hdisj : Disjoint (Ioc 0 (t₀ / 2)) (Ioc (t₀ / 2) t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h2.1 h1.2
    have hint_t : IntegrableOn (fun s ↦ u' (t - s) * bernsteinTail a ν s) (Ioc 0 t) := by
      have hint1 : IntegrableOn (fun s ↦ u' (t - s) * bernsteinTail a ν s)
          (Ioc 0 (t₀ / 2)) := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hu'_cont.mono (fun _ (hx : _ ∈ Icc (t₀ / 4) (5 * t₀ / 4)) ↦
            lt_of_lt_of_le (by linarith : 0 < t₀ / 4) hx.1))
        have hsm : AEStronglyMeasurable (fun s ↦ u' (t - s))
            (volume.restrict (Ioc 0 (t₀ / 2))) :=
          (hu'_cont.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦ by
            change 0 < t - s; linarith [hs.2, ht.1]).aestronglyMeasurable measurableSet_Ioc
        refine ((integrableOn_bernsteinTail_Ioc a hν (t₀ / 2)).norm.const_mul M).mono'
          (hsm.mul (aestronglyMeasurable_bernsteinTail a ν _)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (hM (t - s) ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩) (norm_nonneg _)
      have hint2 : IntegrableOn (fun s ↦ u' (t - s) * bernsteinTail a ν s)
          (Ioc (t₀ / 2) t) := by
        have hmp := Measure.measurePreserving_sub_left volume t
        have hemb := (Homeomorph.subLeft t).measurableEmbedding
        have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Ioo 0 (t - t₀ / 2) = Ioo (t₀ / 2) t := by
          ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;>
            linarith [h.1, h.2]
        rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← hpre]
        have hcomp_eq : (fun s ↦ u' (t - s) * bernsteinTail a ν s) =
            (fun x ↦ u' x * bernsteinTail a ν (t - x)) ∘ (fun s ↦ t - s) := by
          ext s; simp [sub_sub_cancel]
        rw [hcomp_eq, ← IntegrableOn, hmp.integrableOn_comp_preimage hemb]
        have hB : ∀ r ∈ Ioo 0 (t - t₀ / 2),
            ‖u' r * bernsteinTail a ν (t - r)‖ ≤
              ‖u' r‖ * (|a| + (ν (Ioi (t₀ / 2).toNNReal)).toReal) := by
          intro r hr
          have htr : t₀ / 2 ≤ t - r := by linarith [hr.2]
          have htr_pos : 0 < t - r := lt_of_lt_of_le (half_pos ht₀) htr
          have hanti := bernsteinTail_antitoneOn a hν (half_pos ht₀) htr_pos htr
          have hle_pos : a ≤ bernsteinTail a ν (t - r) := by
            rw [bernsteinTail_def]; linarith [ENNReal.toReal_nonneg (a := ν (Ioi (t - r).toNNReal))]
          have hbound : |bernsteinTail a ν (t - r)| ≤
              |a| + (ν (Ioi (t₀ / 2).toNNReal)).toReal :=
            abs_le.mpr ⟨by
              linarith [neg_abs_le a, hle_pos,
                ENNReal.toReal_nonneg (a := ν (Ioi (t₀ / 2).toNNReal))],
              by linarith [hanti, le_abs_self a, show bernsteinTail a ν (t₀ / 2) =
                a + (ν (Ioi (t₀ / 2).toNNReal)).toReal from bernsteinTail_def ..]⟩
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hbound (norm_nonneg (u' r))
        have hint_sub : IntegrableOn u' (Ioo 0 (t - t₀ / 2)) :=
          (hu'_int (t - t₀ / 2) (by linarith [ht.1, ht₀])).mono_set Ioo_subset_Ioc_self
        refine (hint_sub.norm.mul_const (|a| + (ν (Ioi (t₀ / 2).toNNReal)).toReal)).mono' ?_ ?_
        · have hsm_u : AEStronglyMeasurable u' (volume.restrict (Ioo 0 (t - t₀ / 2))) :=
            (hu'_cont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo
          have hsm_t : AEStronglyMeasurable (fun r ↦ bernsteinTail a ν (t - r))
              (volume.restrict (Ioo 0 (t - t₀ / 2))) :=
            ((measurable_bernsteinTail a ν).comp
              (measurable_const.sub measurable_id)).aestronglyMeasurable
          simpa using (hsm_u.mul hsm_t).congr (Eventually.of_forall fun r ↦ by simp)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          simpa using hB r hr
      rw [hIoc]; exact hint1.union hint2
    have hsplit_int : ∫ s in Ioc 0 t, u' (t - s) * bernsteinTail a ν s =
        (∫ s in Ioc 0 (t₀ / 2), u' (t - s) * bernsteinTail a ν s) +
        (∫ s in Ioc (t₀ / 2) t, u' (t - s) * bernsteinTail a ν s) := by
      rw [hIoc]
      exact setIntegral_union hdisj measurableSet_Ioc
        (hint_t.mono_set (hIoc ▸ subset_union_left)) (hint_t.mono_set (hIoc ▸ subset_union_right))
    have hsub_int : ∫ s in Ioc (t₀ / 2) t, u' (t - s) * bernsteinTail a ν s =
        ∫ r in Ioc 0 (t - t₀ / 2), u' r * bernsteinTail a ν (t - r) := by
      rw [← intervalIntegral.integral_of_le hm_le,
        ← intervalIntegral.integral_of_le (by linarith : 0 ≤ t - t₀ / 2)]
      have hc := intervalIntegral.integral_comp_sub_left
        (fun x ↦ u' x * bernsteinTail a ν (t - x)) t (a := t₀ / 2) (b := t)
      simp only [sub_self, sub_sub_cancel] at hc
      exact hc
    rw [hcongr_cap t ht_pos, hsplit_int, hsub_int]; ring
  have hc0 : ContinuousAt (fun t ↦ b * u' t) t₀ :=
    continuousAt_const.mul (hu'_cont.continuousAt (Ioi_mem_nhds ht₀))
  have hc1 : ContinuousAt
      (fun t ↦ ∫ s in Ioc 0 (t₀ / 2), u' (t - s) * bernsteinTail a ν s) t₀ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hu'_cont.mono (fun _ (hx : _ ∈ Icc (t₀ / 4) (5 * t₀ / 4)) ↦
        lt_of_lt_of_le (by linarith : 0 < t₀ / 4) hx.1))
    refine (continuousWithinAt_of_dominated (s := Ioo (3 * t₀ / 4) (5 * t₀ / 4))
      (bound := fun s ↦ M * |bernsteinTail a ν s|) ?_ ?_
      ((integrableOn_bernsteinTail_Ioc a hν (t₀ / 2)).norm.const_mul M) ?_).continuousAt
      (Ioo_mem_nhds (by linarith) (by linarith))
    · refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      have hsm : AEStronglyMeasurable (fun s ↦ u' (t - s))
          (volume.restrict (Ioc 0 (t₀ / 2))) :=
        (hu'_cont.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦ by
          change 0 < t - s; linarith [hs.2, ht.1]).aestronglyMeasurable measurableSet_Ioc
      exact hsm.mul (aestronglyMeasurable_bernsteinTail a ν _)
    · refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (hM (t - s) ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩) (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsub_pos : 0 < t₀ - s := by linarith [hs.2]
      have hcomp : ContinuousAt (fun t ↦ u' (t - s)) t₀ :=
        ContinuousAt.comp (f := fun t ↦ t - s) (g := u') (x := t₀)
          (hu'_cont.continuousAt (Ioi_mem_nhds hsub_pos))
          (continuousAt_id.sub continuousAt_const)
      exact (hcomp.mul continuousAt_const).continuousWithinAt
  have hc2 : ContinuousAt (fun t ↦
      ∫ r in Ioc 0 (t - t₀ / 2), u' r * bernsteinTail a ν (t - r)) t₀ := by
    let μ : Measure ℝ := volume.restrict (Ioc 0 (3 * t₀ / 4))
    let C : ℝ := |a| + (ν (Ioi (t₀ / 2).toNNReal)).toReal
    have hC_nn : 0 ≤ C := add_nonneg (abs_nonneg a) ENNReal.toReal_nonneg
    let F : ℝ → ℝ → ℝ := fun t r ↦
      (Ioc 0 (t - t₀ / 2)).indicator (fun r ↦ u' r * bernsteinTail a ν (t - r)) r
    have hF_eq : ∀ t ∈ Ioo (3 * t₀ / 4) (5 * t₀ / 4),
        (∫ r in Ioc 0 (t - t₀ / 2), u' r * bernsteinTail a ν (t - r)) = ∫ r, F t r ∂μ := by
      intro t ht
      have hsub : Ioc 0 (t - t₀ / 2) ⊆ Ioc 0 (3 * t₀ / 4) :=
        Ioc_subset_Ioc_right (by linarith [ht.2])
      rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioc]
    have hcont_F : ContinuousWithinAt (fun t ↦ ∫ r, F t r ∂μ)
        (Ioo (3 * t₀ / 4) (5 * t₀ / 4)) t₀ := by
      refine continuousWithinAt_of_dominated (bound := fun r ↦ ‖u' r‖ * C) ?_ ?_
        ((hu'_int (3 * t₀ / 4) (by linarith)).norm.mul_const C) ?_
      · refine eventually_nhdsWithin_of_forall fun t _ ↦ ?_
        have hsm_u : AEStronglyMeasurable u' μ :=
          (hu'_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
        have hsm_t : AEStronglyMeasurable (fun r ↦ bernsteinTail a ν (t - r)) μ :=
          ((measurable_bernsteinTail a ν).comp
            (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
        exact (hsm_u.mul hsm_t).indicator measurableSet_Ioc
      · refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
        by_cases hr : r ∈ Ioc 0 (t - t₀ / 2)
        · simp only [F, indicator_of_mem hr, norm_mul, Real.norm_eq_abs]
          have htr : t₀ / 2 ≤ t - r := by linarith [hr.2]
          have htr_pos : 0 < t - r := lt_of_lt_of_le (half_pos ht₀) htr
          have hanti := bernsteinTail_antitoneOn a hν (half_pos ht₀) htr_pos htr
          have hle_pos : a ≤ bernsteinTail a ν (t - r) := by
            rw [bernsteinTail_def]; linarith [ENNReal.toReal_nonneg (a := ν (Ioi (t - r).toNNReal))]
          have htail_le : |bernsteinTail a ν (t - r)| ≤ C :=
            abs_le.mpr ⟨by
              linarith [neg_abs_le a, ENNReal.toReal_nonneg (a := ν (Ioi (t₀ / 2).toNNReal))], by
              linarith [hanti, le_abs_self a, show bernsteinTail a ν (t₀ / 2) =
                a + (ν (Ioi (t₀ / 2).toNNReal)).toReal from bernsteinTail_def ..]⟩
          exact mul_le_mul_of_nonneg_left htail_le (norm_nonneg (u' r))
        · simp only [F, indicator_of_notMem hr, norm_zero]
          exact mul_nonneg (norm_nonneg _) hC_nn
      · have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t₀ - t₀ / 2 := by rw [ae_iff]; simp
        have hae_cont : ∀ᵐ r ∂μ, ContinuousAt (fun x ↦ bernsteinTail a ν (t₀ - x)) r := by
          have hmp := Measure.measurePreserving_sub_left volume t₀
          let N : Set ℝ := {x | ¬ ContinuousAt (bernsteinTail a ν) x} ∩ Ioi 0
          have hN : volume N = 0 := by
            have h := ae_iff.mp (eventually_continuousAt_bernsteinTail a hν)
            rwa [Measure.restrict_apply' measurableSet_Ioi] at h
          have hpre : volume ((fun r ↦ t₀ - r) ⁻¹' N) = 0 := by
            rw [hmp.measure_preimage (NullMeasurableSet.of_null hN), hN]
          rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
          refine measure_mono_null (fun r ⟨hnot, hr⟩ ↦ ?_) hpre
          refine ⟨fun hc ↦ hnot ?_, ?_⟩
          · exact hc.comp (continuousAt_const.sub continuousAt_id)
          · change 0 < t₀ - r; linarith [hr.2]
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne, hae_cont]
          with r hr hne' hcont_r
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have hc_tail : ContinuousAt (fun t ↦ u' r * bernsteinTail a ν (t - r)) t₀ := by
            refine continuousAt_const.mul ?_
            have hcomp : (fun t ↦ bernsteinTail a ν (t - r)) =
                (fun x ↦ bernsteinTail a ν (t₀ - x)) ∘ (fun t ↦ t₀ - t + r) := by
              ext t; simp [sub_eq_add_neg]; abel_nf
            rw [hcomp]
            exact ContinuousAt.comp (by simpa using hcont_r)
              ((continuousAt_const.sub continuousAt_id).add continuousAt_const)
          refine hc_tail.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : r + t₀ / 2 < t₀))]
              with t (ht : r + t₀ / 2 < t)
            simp only [F, indicator_of_mem (show r ∈ Ioc 0 (t - t₀ / 2) from ⟨hr.1, by linarith⟩)]
          · simp only [F, indicator_of_mem (show r ∈ Ioc 0 (t₀ - t₀ / 2) from ⟨hr.1, by linarith⟩)]
        · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t₀ < r + t₀ / 2))]
              with t (ht : t < r + t₀ / 2)
            simp only [F, indicator_of_notMem (fun h ↦ by linarith [h.2] :
              r ∉ Ioc 0 (t - t₀ / 2))]
          · simp only [F, indicator_of_notMem (fun h ↦ by linarith [h.2] :
              r ∉ Ioc 0 (t₀ - t₀ / 2))]
    have hcont_at : ContinuousAt (fun t ↦ ∫ r, F t r ∂μ) t₀ :=
      hcont_F.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
    have hnhds_F : Ioo (3 * t₀ / 4) (5 * t₀ / 4) ∈ 𝓝 t₀ :=
      Ioo_mem_nhds (by linarith) (by linarith)
    refine hcont_at.congr_of_eventuallyEq ?_
    filter_upwards [hnhds_F] with t ht
    exact hF_eq t ht
  have hnhds : Ioo (3 * t₀ / 4) (5 * t₀ / 4) ∈ 𝓝 t₀ :=
    Ioo_mem_nhds (a := 3 * t₀ / 4) (b := 5 * t₀ / 4) (x := t₀) (by linarith) (by linarith)
  refine ((hc0.add hc1).add hc2).congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with t ht
  exact hsplit t ht

private lemma ac_volterra_fubini_setup (a b : ℝ) {ν : Measure ℝ≥0}
    (hν : TauCeti.IsBernsteinLevyMeasure ν) {u u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt u (u' r) r)
    (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T)) {T : ℝ} (hT_pos : 0 < T) :
    let h_int := hu'_int T hT_pos
    let g : ℝ → ℝ := (Ioc 0 T).indicator (h_int.aestronglyMeasurable.mk u')
    let K : ℝ × ℝ → ℝ :=
      fun p ↦ if p.2 < p.1 then g (p.1 - p.2) * bernsteinTail a ν p.2 else 0
    let μ : Measure ℝ := volume.restrict (Ioo 0 T)
    Integrable K (μ.prod μ) ∧
      IntegrableOn (bernsteinCaputoDeriv a b ν u) (Ioc 0 T) ∧
      ((∀ s ∈ Ioo 0 T, ∫ t in Ioo 0 T, K (t, s) =
          (∫ r in Ioc 0 (T - s), u' r) * bernsteinTail a ν s) ∧
        (∀ t ∈ Ioo 0 T, ∫ s in Ioo 0 T, K (t, s) =
          ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s)) := by
  have hu'_eq : ∀ r > 0, deriv u r = u' r := fun r hr ↦ (hu_deriv r hr).deriv
  let h_int := hu'_int T hT_pos
  let g0 : ℝ → ℝ := h_int.aestronglyMeasurable.mk u'
  have hg0_meas : Measurable g0 := h_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg0_ae : u' =ᵐ[volume.restrict (Ioc 0 T)] g0 := h_int.aestronglyMeasurable.ae_eq_mk
  let g : ℝ → ℝ := (Ioc 0 T).indicator g0
  have hg_meas : Measurable g := hg0_meas.indicator measurableSet_Ioc
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let K : ℝ × ℝ → ℝ :=
    fun p ↦ if p.2 < p.1 then g (p.1 - p.2) * bernsteinTail a ν p.2 else 0
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((hg_meas.comp (measurable_fst.sub measurable_snd)).mul
        ((measurable_bernsteinTail a ν).comp measurable_snd)) measurable_const
  have hg_ae_Ioo : ∀ s ∈ Ioo 0 T,
      g =ᵐ[volume.restrict (Ioo 0 (T - s))] u' := fun s hs ↦ by
    have hsub_oo : Ioo 0 (T - s) ⊆ Ioc 0 T :=
      Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (by linarith [hs.1]))
    have hae1 : g0 =ᵐ[volume.restrict (Ioo 0 (T - s))] u' :=
      ae_restrict_of_ae_restrict_of_subset hsub_oo hg0_ae.symm
    refine EventuallyEq.trans (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_) hae1
    exact indicator_of_mem (show r ∈ Ioc 0 T from ⟨hr.1, hr.2.le.trans (by linarith [hs.1])⟩) g0
  have hshift : ∀ s ∈ Ioo 0 T,
      IntegrableOn (fun t ↦ g (t - s)) (Ioo s T) ∧
        ∫ t in Ioo s T, g (t - s) = ∫ r in Ioc 0 (T - s), u' r ∧
        ∫ t in Ioo s T, ‖g (t - s)‖ ≤ ∫ r in Ioc 0 T, ‖u' r‖ := by
    intro s hs
    have hmp := measurePreserving_sub_right volume s
    have hemb := (Homeomorph.subRight s).measurableEmbedding
    have hpre : (fun t : ℝ ↦ t - s) ⁻¹' Ioo 0 (T - s) = Ioo s T := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;>
        linarith [h.1, h.2]
    have hint_sub : IntegrableOn u' (Ioo 0 (T - s)) :=
      h_int.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (by linarith [hs.1])))
    have hint_g : IntegrableOn g (Ioo 0 (T - s)) :=
      hint_sub.congr (hg_ae_Ioo s hs).symm
    refine ⟨?_, ?_, ?_⟩
    · have hi := (hmp.integrableOn_comp_preimage hemb).mpr hint_g
      rwa [hpre] at hi
    · have hi := hmp.setIntegral_preimage_emb hemb g (Ioo 0 (T - s))
      rw [hpre] at hi
      rw [hi, integral_congr_ae (hg_ae_Ioo s hs), ← integral_Ioc_eq_integral_Ioo]
    · have hi := hmp.setIntegral_preimage_emb hemb (fun r ↦ ‖g r‖) (Ioo 0 (T - s))
      rw [hpre] at hi
      have hrw : (fun r ↦ ‖g r‖) =ᵐ[volume.restrict (Ioo 0 (T - s))] fun r ↦ ‖u' r‖ :=
        (hg_ae_Ioo s hs).mono fun r hr ↦ congrArg norm hr
      rw [hi, integral_congr_ae hrw, ← integral_Ioc_eq_integral_Ioo]
      have hint_norm_sub : IntegrableOn (fun r ↦ ‖u' r‖) (Ioc 0 (T - s)) :=
        (h_int.mono_set (Ioc_subset_Ioc_right (by linarith [hs.1]))).norm
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      exact integral_mono (IntegrableOn.integrable_indicator hint_norm_sub measurableSet_Ioc)
        (IntegrableOn.integrable_indicator h_int.norm measurableSet_Ioc)
        (indicator_le_indicator_of_subset (Ioc_subset_Ioc_right (by linarith [hs.1]))
          fun _ ↦ norm_nonneg _)
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo s T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hs.1.le
      have hint_s : Integrable
          ((Ioo s T).indicator fun t ↦ g (t - s) * bernsteinTail a ν s) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact (hshift s hs).1.mul_const (bernsteinTail a ν s)
      refine hint_s.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [K]; split_ifs with hst
      · rw [indicator_of_mem (show t ∈ Ioo s T from ⟨hst, ht.2⟩)]
      · rw [indicator_of_notMem (fun (h : t ∈ Ioo s T) ↦ hst h.1)]
    · have htail_oo : IntegrableOn (bernsteinTail a ν) (Ioo 0 T) := by
        rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact integrableOn_bernsteinTail_Ioc a hν T
      refine (htail_oo.norm.const_mul (∫ r in Ioc 0 T, ‖u' r‖)).mono'
        (hK_meas.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo s T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hs.1.le
      have heq_on : ∫ t in Ioo 0 T, ‖K (t, s)‖ =
          ∫ t in Ioo 0 T, (Ioo s T).indicator
            (fun t ↦ ‖g (t - s)‖ * ‖bernsteinTail a ν s‖) t := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        dsimp only [K]; split_ifs with hst
        · rw [indicator_of_mem (show t ∈ Ioo s T from ⟨hst, ht.2⟩), norm_mul]
        · rw [indicator_of_notMem (fun (h : t ∈ Ioo s T) ↦ hst h.1), norm_zero]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        show (∫ t, ‖K (t, s)‖ ∂μ) = ∫ t in Ioo s T, ‖g (t - s)‖ * ‖bernsteinTail a ν s‖ by
          rw [heq_on, integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict_of_subset hsub],
        integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hshift s hs).2.2 (norm_nonneg _)
  have ht_slice : ∀ t ∈ Ioo 0 T, ∫ s in Ioo 0 T, K (t, s) =
      ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s := fun t ht ↦ by
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
    have h1 : ∫ s in Ioo 0 T, K (t, s) =
        ∫ s in Ioo 0 t, g (t - s) * bernsteinTail a ν s := by
      have h2 : ∫ s in Ioo 0 T, K (t, s) =
          ∫ s in Ioo 0 T, (Ioo 0 t).indicator (fun s ↦ g (t - s) * bernsteinTail a ν s) s := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp only [K]; split_ifs with hst
        · rw [indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs.1, hst⟩)]
        · rw [indicator_of_notMem fun (h : s ∈ Ioo 0 t) ↦ hst h.2]
      rw [h2, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    have hae_sub : (fun s ↦ g (t - s)) =ᵐ[volume.restrict (Ioo 0 t)] fun s ↦ deriv u (t - s) := by
      have hmp := Measure.measurePreserving_sub_left volume t
      have hae_g_oo : g =ᵐ[volume.restrict (Ioo 0 t)] u' := by
        have hsub_t : Ioo 0 t ⊆ Ioc 0 T :=
          Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2.le)
        have h1 : g =ᵐ[volume.restrict (Ioo 0 t)] g0 :=
          ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
            indicator_of_mem (show r ∈ Ioc 0 T from ⟨hr.1, hr.2.le.trans ht.2.le⟩) g0
        exact EventuallyEq.trans h1 (ae_restrict_of_ae_restrict_of_subset hsub_t hg0_ae.symm)
      let S : Set ℝ := {r | g r ≠ u' r} ∩ Ioo 0 t
      have hS : volume S = 0 := by
        have h := ae_iff.mp hae_g_oo
        rwa [Measure.restrict_apply' measurableSet_Ioo] at h
      have hpre : volume ((fun s ↦ t - s) ⁻¹' S) = 0 := by
        rw [hmp.measure_preimage (NullMeasurableSet.of_null hS), hS]
      have hae_comp : (fun s ↦ g (t - s)) =ᵐ[volume.restrict (Ioo 0 t)] fun s ↦ u' (t - s) := by
        rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo]
        have hsub_null : ({s | g (t - s) ≠ u' (t - s)} ∩ Ioo 0 t : Set ℝ) ⊆
            (fun s ↦ t - s) ⁻¹' S :=
          fun s hs ↦ ⟨hs.1, sub_pos.mpr hs.2.2, sub_lt_self t hs.2.1⟩
        exact measure_mono_null hsub_null hpre
      exact hae_comp.trans (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        (hu'_eq (t - s) (sub_pos.mpr hs.2)).symm)
    rw [h1, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hae_sub.mono fun s hs ↦ by simp [hs])
  have hs_slice : ∀ s ∈ Ioo 0 T, ∫ t in Ioo 0 T, K (t, s) =
      (∫ r in Ioc 0 (T - s), u' r) * bernsteinTail a ν s := fun s hs ↦ by
    have hsub : Ioo s T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hs.1.le
    have hslice : ∫ t in Ioo 0 T, K (t, s) =
        ∫ t in Ioo 0 T, (Ioo s T).indicator (fun t ↦ g (t - s) * bernsteinTail a ν s) t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [K]; split_ifs with hst
      · rw [indicator_of_mem (show t ∈ Ioo s T from ⟨hst, ht.2⟩)]
      · rw [indicator_of_notMem fun (h : t ∈ Ioo s T) ↦ hst h.1]
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_mul_const, (hshift s hs).2.1]
  have hb_int : IntegrableOn (fun t ↦ b * deriv u t) (Ioc 0 T) :=
    Integrable.congr (h_int.const_mul b)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by dsimp only; rw [hu'_eq t ht.1])
  have hconv_int : IntegrableOn
      (fun t ↦ ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s) (Ioc 0 T) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine hK_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ht_slice t ht
  exact ⟨hK_int, Integrable.congr (hb_int.add hconv_int) (Eventually.of_forall fun _ ↦ rfl),
    hs_slice, ht_slice⟩

/-- **Unconditional Volterra integral identity under local absolute continuity**: if `u` is
continuous at `0⁺`, differentiable on `(0, ∞)` with derivative `u'` integrable on `(0, T]`, then
$\int_0^T \mathcal{D}_t^f u(t)\,dt = b(u(T) - u(0)) + \int_0^T (u(T - s) - u(0))\nu_f(s)\,ds$. -/
theorem integral_Ioc_bernsteinCaputoDeriv_eq_of_ac (a b : ℝ) {ν : Measure ℝ≥0}
    (hν : TauCeti.IsBernsteinLevyMeasure ν) {u u' : ℝ → ℝ}
    (hu_cont0 : ContinuousWithinAt u (Ici 0) 0)
    (hu_deriv : ∀ r > 0, HasDerivAt u (u' r) r) (hu'_cont : ContinuousOn u' (Ioi 0))
    (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T)) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in Ioc 0 T, bernsteinCaputoDeriv a b ν u t =
      b * (u T - u 0) +
        ∫ s in Ioc 0 T, (u (T - s) - u 0) * bernsteinTail a ν s := by
  have hu_ftc : ∀ t ≥ 0, u t - u 0 = ∫ s in Ioc 0 t, u' s := fun t ht ↦
    sub_eq_integral_Ioc_of_ac hu_cont0 hu_deriv hu'_cont hu'_int ht
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · have hu'_eq : ∀ r > 0, deriv u r = u' r := fun r hr ↦ (hu_deriv r hr).deriv
    obtain ⟨hK_int, _, hs_slice, ht_slice⟩ :=
      ac_volterra_fubini_setup a b hν hu_deriv hu'_int hT_pos
    have hconv_eq : (∫ t in Ioc 0 T, ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s) =
        ∫ s in Ioc 0 T, (u (T - s) - u 0) * bernsteinTail a ν s := by
      have hlhs : (∫ t in Ioo 0 T, ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s) =
          ∫ t in Ioo 0 T, ∫ s in Ioo 0 T,
            (if s < t then (Ioc 0 T).indicator
              ((hu'_int T hT_pos).aestronglyMeasurable.mk u') (t - s) * bernsteinTail a ν s
            else 0) :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ (ht_slice t ht).symm
      have hrhs : (∫ s in Ioo 0 T, ∫ t in Ioo 0 T,
            (if s < t then (Ioc 0 T).indicator
              ((hu'_int T hT_pos).aestronglyMeasurable.mk u') (t - s) * bernsteinTail a ν s
            else 0)) =
          ∫ s in Ioc 0 T, (u (T - s) - u 0) * bernsteinTail a ν s := by
        rw [integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [hs_slice s hs, ← hu_ftc (T - s) (by linarith [hs.2])]
      rw [integral_Ioc_eq_integral_Ioo, hlhs, integral_integral_swap hK_int, hrhs]
    have hb_int : IntegrableOn (fun t ↦ b * deriv u t) (Ioc 0 T) :=
      Integrable.congr ((hu'_int T hT_pos).const_mul b)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
          dsimp only; rw [hu'_eq t ht.1])
    have hconv_int : IntegrableOn
        (fun t ↦ ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s) (Ioc 0 T) := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine hK_int.integral_prod_left.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ht_slice t ht
    have hb_val : ∫ t in Ioc 0 T, b * deriv u t = b * (u T - u 0) := by
      rw [integral_const_mul,
        show ∫ t in Ioc 0 T, deriv u t = ∫ t in Ioc 0 T, u' t from
          setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hu'_eq t ht.1,
        ← hu_ftc T hT]
    rw [show (fun t ↦ bernsteinCaputoDeriv a b ν u t) =
        fun t ↦ b * deriv u t + ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s from
        funext fun _ ↦ rfl,
      integral_add hb_int hconv_int, hb_val, hconv_eq]

/-- **Pointwise Caputo–Bernstein bridge from Volterra equation under local AC**: if `u` is
continuous at `0⁺` and locally AC on `[0, ∞)` with derivative `u'` continuous on `(0, ∞)` and
integrable on `(0, T]`, `v` is continuous on `[0, ∞)`, and the Volterra integral equation holds for
all `t ≥ 0`, then `bernsteinCaputoDeriv a b ν u t = v t` for every `t > 0`. -/
theorem bernsteinCaputoDeriv_eq_of_volterra_of_ac (a b : ℝ) {ν : Measure ℝ≥0}
    (hν : TauCeti.IsBernsteinLevyMeasure ν) {u u' v : ℝ → ℝ}
    (hu_cont0 : ContinuousWithinAt u (Ici 0) 0)
    (hu_deriv : ∀ r > 0, HasDerivAt u (u' r) r) (hu'_cont : ContinuousOn u' (Ioi 0))
    (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T)) (hv_cont : ContinuousOn v (Ici 0))
    (hvolt : ∀ t ≥ 0, b * (u t - u 0) +
        ∫ s in Ioc 0 t, (u (t - s) - u 0) * bernsteinTail a ν s =
      ∫ s in Ioc 0 t, v s)
    {t : ℝ} (ht : 0 < t) :
    bernsteinCaputoDeriv a b ν u t = v t := by
  have hD_cont : ContinuousOn (bernsteinCaputoDeriv a b ν u) (Ioi 0) :=
    continuousOn_bernsteinCaputoDeriv_of_ac a b hν hu_deriv hu'_cont hu'_int
  have hint_eq : ∀ T ≥ 0,
      ∫ r in Ioc 0 T, bernsteinCaputoDeriv a b ν u r = ∫ r in Ioc 0 T, v r := fun T hT ↦
    (integral_Ioc_bernsteinCaputoDeriv_eq_of_ac a b hν hu_cont0 hu_deriv hu'_cont hu'_int hT).trans
      (hvolt T hT)
  have hD_int : IntervalIntegrable (bernsteinCaputoDeriv a b ν u) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      (ac_volterra_fubini_setup a b hν hu_deriv hu'_int ht).2.1
  have hd_lhs : HasDerivAt (fun T ↦ ∫ r in (0 : ℝ)..T, bernsteinCaputoDeriv a b ν u r)
      (bernsteinCaputoDeriv a b ν u t) t := by
    have hsm : StronglyMeasurableAtFilter (bernsteinCaputoDeriv a b ν u) (𝓝 t) volume := by
      refine ⟨Ioo (t / 2) (2 * t), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
      exact (hD_cont.mono (fun _ (hx : _ ∈ Ioo (t / 2) (2 * t)) ↦
        lt_of_lt_of_le (half_pos ht) hx.1.le)).aestronglyMeasurable measurableSet_Ioo
    exact intervalIntegral.integral_hasDerivAt_right hD_int hsm
      (hD_cont.continuousAt (Ioi_mem_nhds ht))
  have hv_int : IntervalIntegrable v volume 0 t :=
    (hv_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le
  have hd_rhs : HasDerivAt (fun T ↦ ∫ r in (0 : ℝ)..T, v r) (v t) t := by
    have hsm : StronglyMeasurableAtFilter v (𝓝 t) volume := by
      refine ⟨Ioo (t / 2) (2 * t), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
      exact (hv_cont.mono (fun _ (hx : _ ∈ Ioo (t / 2) (2 * t)) ↦
        (lt_of_lt_of_le (half_pos ht) hx.1.le).le)).aestronglyMeasurable measurableSet_Ioo
    exact intervalIntegral.integral_hasDerivAt_right hv_int hsm
      (hv_cont.continuousAt (Ici_mem_nhds ht))
  have hev : (fun T ↦ ∫ r in (0 : ℝ)..T, v r) =ᶠ[𝓝 t]
      fun T ↦ ∫ r in (0 : ℝ)..T, bernsteinCaputoDeriv a b ν u r := by
    filter_upwards [Ioi_mem_nhds ht] with T (hT : 0 < T)
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact (hint_eq T hT.le).symm
  exact (hd_lhs.congr_of_eventuallyEq hev).unique hd_rhs

end Papers.arxiv_2510_12531
