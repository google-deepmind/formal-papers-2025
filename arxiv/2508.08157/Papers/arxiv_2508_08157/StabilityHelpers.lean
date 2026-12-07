/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Chiara Cicolani, Cristina
   Pignotti, "Time-delayed opinion dynamics with leader-follower interactions: consensus,
   stability, and mean-field limits", arXiv:2508.08157, https://arxiv.org/abs/2508.08157, DOI:
   https://doi.org/10.4310/CMS.260326190826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
public import Papers.arxiv_2508_08157.ParticleODE
public import Papers.arxiv_2508_08157.Supports
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic

import Mathlib.Analysis.MeanInequalities
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Scalar Grönwall, Leader Distances, and Flow-Coupling Stability Engine

Foundational analytical engine for the Wasserstein stability estimates of arXiv:2508.08157,
Section 4.1 (`Papers.«arxiv-2508.08157».WassersteinStability`):

1. **Scalar integral and delayed integral Grönwall inequalities**:
   `integral_gronwall_le` and `delayed_integral_gronwall_le`.
2. **Leader `ℓ^p` and `ℓ^∞` distances**: `leaderLpDist`,
   `leaderLInftyDist`, comparison inequalities, and the `p → ∞` limit.
3. **Kernel interaction coupling bound**: `norm_integral_kernelInteraction_sub_le`.
4. **Characteristic flow recovery and coupling `L^p` Grönwall engine**:
   `pde_stability_step`, `follower_pde_stability_step`, and
   `leaderLpDist_stability_on_Icc`.

## Main declarations

* `integral_gronwall_le`, `delayed_integral_gronwall_le`.
* `leaderLpDist`, `leaderLpDist_def`,
  `leaderLpDist_nonneg`, `leaderLInftyDist`,
  `leaderLInftyDist_def`, `leaderLInftyDist_nonneg`,
  `norm_sub_le_leaderLInftyDist`,
  `leaderLpDist_le_leaderLInftyDist`,
  `leaderLpDist_one_le_leaderLpDist`,
  `tendsto_leaderLpDist_atTop`.
* `norm_integral_kernelInteraction_sub_le`.
* `wDist_le_of_mono`, `bddAbove_wDist_image`,
  `sup_wDist_mono`, `tendsto_wDist_atTop`,
  `continuousOn_union_Icc`, `continuous_kernelInt_retract`,
  `lipschitzWith_kernelInt_retract`, `norm_kernelInt_retract_le`,
  `pde_stability_step`, `follower_pde_stability_step`.

## Source correspondence

* Supports `arXiv:2508.08157v1`, Section 4.1 (Lemma `\ref{4.3}` and Lemma `\ref{stab}`).

## Formalization Notes

None in this module (pointwise Grönwall along the characteristic ODE flow plus coupling `L^p` norms
avoids assuming existence of an optimal Monge transport map `\mathcal{S}_0` for arbitrary
probability measures).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_08157

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Prob (d : ℕ) := ProbabilityMeasure (Vec d)
private abbrev wDist {d : ℕ} (p : ℝ≥0∞) (α β : Prob d) : ℝ :=
  (TauCeti.wassersteinEDist p (α : Measure (Vec d)) (β : Measure (Vec d))).toReal

/-! ### 1. Scalar Integral and Delayed Integral Grönwall Inequalities -/

section GronwallHelpers

/-- **Linear integral Grönwall inequality**: if `u` and `B` are continuous on `[0, T]`, `0 ≤ A`,
and `u t ≤ H + ∫ s in 0..t, (A * u s + B s)` for all `t ∈ [0, T]`, then
`u t ≤ H * exp (A * t) + ∫ s in 0..t, exp (A * (t - s)) * B s` for all `t ∈ [0, T]`. -/
theorem integral_gronwall_le {u B : ℝ → ℝ} {A H T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hu : ContinuousOn u (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hineq : ∀ t ∈ Icc 0 T, u t ≤ H + ∫ s in (0 : ℝ)..t, (A * u s + B s)) :
    ∀ t ∈ Icc 0 T,
      u t ≤ H * Real.exp (A * t) + ∫ s in (0 : ℝ)..t, Real.exp (A * (t - s)) * B s := by
  let g : ℝ → ℝ := fun t ↦ H + ∫ s in (0 : ℝ)..t, (A * u s + B s)
  let w : ℝ → ℝ := fun t ↦
    Real.exp (-A * t) * g t - ∫ s in (0 : ℝ)..t, Real.exp (-A * s) * B s
  have hF_c : ContinuousOn (fun s ↦ A * u s + B s) (Icc 0 T) := (continuousOn_const.mul hu).add hB
  have hG_c : ContinuousOn (fun s ↦ Real.exp (-A * s) * B s) (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hB
  have hprim (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 T)) :
      ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, f s) (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T)
      ((hf.mono (by rw [uIcc_of_le hT])).integrableOn_compact (μ := volume) isCompact_uIcc)
    rwa [uIcc_of_le hT] at h1
  have hw_c : ContinuousOn w (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_const.add (hprim _ hF_c))).sub (hprim _ hG_c)
  have hw_d : ∀ t ∈ Ioo 0 T, HasDerivAt w (Real.exp (-A * t) * (A * (u t - g t))) t := fun t ht ↦ by
    have hn : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hd_of (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 T)) :
        HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, f s) (f t) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hf.mono (uIcc_subset_Icc (left_mem_Icc.2 hT)
          (Ioo_subset_Icc_self ht))).intervalIntegrable)
        ⟨Icc 0 T, hn, hf.aestronglyMeasurable measurableSet_Icc⟩ (hf.continuousAt hn)
    have hexp : HasDerivAt (fun r ↦ Real.exp (-A * r)) (Real.exp (-A * t) * (-A)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-A)).exp
    exact ((hexp.mul ((hd_of _ hF_c).const_add H)).sub (hd_of _ hG_c)).congr_deriv (by ring)
  have hw_anti : AntitoneOn w (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hw_c
    (fun t ht ↦ by
      rw [interior_Icc] at ht; exact (hw_d t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hw_d t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos hA (sub_nonpos.2 (hineq t (Ioo_subset_Icc_self ht)))))
  intro t ht
  have hgt : Real.exp (-A * t) * g t ≤ H + ∫ s in (0 : ℝ)..t, Real.exp (-A * s) * B s := by
    have := hw_anti (left_mem_Icc.2 hT) ht ht.1
    simp only [w, g, intervalIntegral.integral_same, mul_zero, Real.exp_zero, one_mul, sub_zero,
      add_zero] at this; linarith
  have hmul := mul_le_mul_of_nonneg_left hgt (Real.exp_pos (A * t)).le
  have hpull : Real.exp (A * t) * ∫ s in (0 : ℝ)..t, Real.exp (-A * s) * B s =
      ∫ s in (0 : ℝ)..t, Real.exp (A * (t - s)) * B s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [show Real.exp (A * t) * (Real.exp (-A * t) * g t) = g t by
        rw [← mul_assoc, ← Real.exp_add]; simp,
      mul_add, hpull, mul_comm (Real.exp (A * t)) H] at hmul
  exact (hineq t ht).trans hmul

private lemma runningMax_continuousOn {u : ℝ → ℝ} {H T : ℝ} (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun t ↦ max H (sSup (u '' Icc 0 t))) (Icc 0 T) := by
  let M : ℝ → ℝ := fun t ↦ max H (sSup (u '' Icc 0 t))
  have hu_le (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 t) : u s ≤ M t :=
    le_max_of_le_right <| le_csSup
      (isCompact_Icc.image_of_continuousOn (hu.mono (Icc_subset_Icc_right ht.2))).bddAbove
      ⟨s, hs, rfl⟩
  have hM_mono : MonotoneOn M (Icc 0 T) := fun a ha b hb hab ↦ max_le_max_left H <| csSup_le_csSup
    (isCompact_Icc.image_of_continuousOn (hu.mono (Icc_subset_Icc_right hb.2))).bddAbove
    ((nonempty_Icc.2 ha.1).image u) (image_mono (Icc_subset_Icc_right hab))
  have hM_max (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
      M b ≤ max (M a) (sSup (u '' Icc a b)) :=
    max_le (le_max_of_le_left (le_max_left _ _)) <| csSup_le ((nonempty_Icc.2 hb.1).image u)
      fun _ ⟨s, hs, hr⟩ ↦ hr ▸ (le_total s a).elim
        (fun h ↦ le_max_of_le_left (hu_le a ha s ⟨hs.1, h⟩))
        (fun h ↦ le_max_of_le_right <| le_csSup
          (isCompact_Icc.image_of_continuousOn (hu.mono (Icc_subset_Icc ha.1 hb.2))).bddAbove
          ⟨s, ⟨h, hs.2⟩, rfl⟩)
  intro t ht; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuousWithinAt_iff.1 (hu t ht) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩; rw [Real.dist_eq]
  rcases le_total s t with hle | hle
  · have hsub : M t ≤ M s + 2 * (ε / 3) := (hM_max s t hs ht hle).trans <|
      max_le (by linarith) <| csSup_le ((nonempty_Icc.2 hle).image u) fun _ ⟨r, hr, hreq⟩ ↦
        hreq ▸ by
          have hr_d : dist r t < δ := by
            rw [Real.dist_eq] at hst ⊢; rw [abs_of_nonpos (sub_nonpos.2 hr.2)]
            rw [abs_of_nonpos (sub_nonpos.2 hle)] at hst; linarith [hr.1]
          have hur : |u r - u t| < ε / 3 := by
            simpa only [Real.dist_eq] using hδu ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩ hr_d
          have hus : |u s - u t| < ε / 3 := by simpa only [Real.dist_eq] using hδu hs hst
          linarith [(abs_lt.1 hur).2, (abs_lt.1 hus).1, hu_le s hs s ⟨hs.1, le_rfl⟩]
    rw [abs_of_nonpos (sub_nonpos.2 (hM_mono hs ht hle))]; linarith
  · have hsub : M s ≤ M t + 2 * (ε / 3) := (hM_max t s ht hs hle).trans <|
      max_le (by linarith) <| csSup_le ((nonempty_Icc.2 hle).image u) fun _ ⟨r, hr, hreq⟩ ↦
        hreq ▸ by
          have hr_d : dist r t < δ := by
            rw [Real.dist_eq] at hst ⊢; rw [abs_of_nonneg (sub_nonneg.2 hr.1)]
            rw [abs_of_nonneg (sub_nonneg.2 hle)] at hst; linarith [hr.2]
          have hur : |u r - u t| < ε / 3 := by
            simpa only [Real.dist_eq] using hδu ⟨ht.1.trans hr.1, hr.2.trans hs.2⟩ hr_d
          linarith [(abs_lt.1 hur).2, hu_le t ht t ⟨ht.1, le_rfl⟩]
    rw [abs_of_nonneg (sub_nonneg.2 (hM_mono ht hs hle))]; linarith

/-- **Delayed linear integral Grönwall inequality**: if `u` is continuous on `[0, T]`, bounded by
`H` on `[-τ, 0]`, and satisfies `u t ≤ H + ∫ s in 0..t, (A * u s + B * u (s - τ) + C)` on `[0, T]`
with nonnegative constants `A, B, C, H, τ, T`, then `u t ≤ (H + C * T) * exp ((A + B) * T)` for all
`t ∈ [0, T]`. -/
theorem delayed_integral_gronwall_le {u : ℝ → ℝ} {A B C H τ T : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hH : 0 ≤ H) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hu : ContinuousOn u (Icc 0 T)) (hhist : ∀ s ∈ Icc (-τ) 0, u s ≤ H)
    (hdel_int : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s ↦ u (s - τ)) volume 0 t)
    (hineq : ∀ t ∈ Icc 0 T, u t ≤ H + ∫ s in (0 : ℝ)..t, (A * u s + B * u (s - τ) + C)) :
    ∀ t ∈ Icc 0 T, u t ≤ (H + C * T) * Real.exp ((A + B) * T) := by
  let M : ℝ → ℝ := fun t ↦ max H (sSup (u '' Icc 0 t))
  have hM_c : ContinuousOn M (Icc 0 T) := runningMax_continuousOn hu
  have hM_nn (t : ℝ) : 0 ≤ M t := hH.trans (le_max_left _ _)
  have hu_le (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 t) : u s ≤ M t :=
    le_max_of_le_right <| le_csSup
      (isCompact_Icc.image_of_continuousOn (hu.mono (Icc_subset_Icc_right ht.2))).bddAbove
      ⟨s, hs, rfl⟩
  have hu_del (s : ℝ) (hs : s ∈ Icc 0 T) : u (s - τ) ≤ M s :=
    (le_or_gt (s - τ) 0).elim (fun h ↦ (hhist _ ⟨by linarith [hs.1], h⟩).trans (le_max_left _ _))
      (fun h ↦ hu_le s hs _ ⟨h.le, by linarith⟩)
  have hM_ineq : ∀ t ∈ Icc 0 T, M t ≤ H + ∫ s in (0 : ℝ)..t, ((A + B) * M s + C) := fun t ht ↦ by
    have hM_int : IntervalIntegrable (fun s ↦ (A + B) * M s + C) volume 0 t :=
      (((continuousOn_const.mul hM_c).add continuousOn_const).mono
        (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hnn_int : 0 ≤ ∫ s in (0 : ℝ)..t, ((A + B) * M s + C) :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦
        add_nonneg (mul_nonneg (add_nonneg hA hB) (hM_nn s)) hC
    refine max_le (by linarith)
      (csSup_le ((nonempty_Icc.2 ht.1).image u) fun _ ⟨r, hr, hreq⟩ ↦ hreq ▸ ?_)
    have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    have hu_int_r : IntervalIntegrable (fun s ↦ A * u s + B * u (s - τ) + C) volume 0 r :=
      ((((continuousOn_const.mul hu).mono
        (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hrT.2)).intervalIntegrable).add
        ((hdel_int r hrT).const_mul B)).add intervalIntegrable_const
    have hMr :=
      hM_int.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hr.2)
    have hMrt :=
      hM_int.mono_set (by rw [uIcc_of_le hr.2, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hr.1)
    have hs1 : ∫ s in (0 : ℝ)..r, (A * u s + B * u (s - τ) + C) ≤
        ∫ s in (0 : ℝ)..r, ((A + B) * M s + C) :=
      intervalIntegral.integral_mono_on hr.1 hu_int_r hMr fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hrT.2⟩
        linarith [mul_le_mul_of_nonneg_left (hu_le s hsT s ⟨hs.1, le_rfl⟩) hA,
          mul_le_mul_of_nonneg_left (hu_del s hsT) hB]
    have hs2 : ∫ s in (0 : ℝ)..r, ((A + B) * M s + C) ≤ ∫ s in (0 : ℝ)..t, ((A + B) * M s + C) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hMr hMrt]
      have hrt_nn : 0 ≤ ∫ s in r..t, ((A + B) * M s + C) :=
        intervalIntegral.integral_nonneg hr.2 fun s _ ↦
          add_nonneg (mul_nonneg (add_nonneg hA hB) (hM_nn s)) hC
      linarith
    exact (hineq r hrT).trans (by linarith)
  have hG := integral_gronwall_le (add_nonneg hA hB) hT hM_c continuousOn_const hM_ineq
  intro t ht
  have hint_le : ∫ s in (0 : ℝ)..t, Real.exp ((A + B) * (t - s)) * C ≤
      C * T * Real.exp ((A + B) * T) := by
    have hLi : IntervalIntegrable (fun s ↦ Real.exp ((A + B) * (t - s)) * C) volume 0 t :=
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul
        continuous_const).intervalIntegrable 0 t
    have hm : ∫ s in (0 : ℝ)..t, Real.exp ((A + B) * (t - s)) * C ≤
        ∫ _ in (0 : ℝ)..t, Real.exp ((A + B) * T) * C :=
      intervalIntegral.integral_mono_on ht.1 hLi intervalIntegrable_const fun s hs ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) (add_nonneg hA hB))) hC
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    exact hm.trans <| (mul_le_mul_of_nonneg_right ht.2
      (mul_nonneg (Real.exp_pos _).le hC)).trans_eq (by ring)
  exact ((hu_le t ht t ⟨ht.1, le_rfl⟩).trans (hG t ht)).trans <| (add_le_add
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (add_nonneg hA hB))) hH) hint_le).trans_eq
    (by ring)

end GronwallHelpers

/-! ### 2. Leader `ℓ^p` and `ℓ^∞` Distances -/

section LeaderDistances

/-- Normalized `ℓ^p` distance between two finite leader configurations in `ℝ^d`:
`((m : ℝ)⁻¹ * ∑ j : Fin m, ‖u j - v j‖ ^ p) ^ p⁻¹`. -/
def leaderLpDist {d m : ℕ} (p : ℝ) (u v : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (((m : ℝ)⁻¹) * ∑ j : Fin m, ‖u j - v j‖ ^ p) ^ p⁻¹

/-- Definitional unfolding of `leaderLpDist`. -/
theorem leaderLpDist_def {d m : ℕ} (p : ℝ) (u v : Fin m → EuclideanSpace ℝ (Fin d)) :
    leaderLpDist p u v = (((m : ℝ)⁻¹) * ∑ j : Fin m, ‖u j - v j‖ ^ p) ^ p⁻¹ := rfl

/-- Nonnegativity of `leaderLpDist`. -/
theorem leaderLpDist_nonneg {d m : ℕ} (p : ℝ) (u v : Fin m → EuclideanSpace ℝ (Fin d)) :
    0 ≤ leaderLpDist p u v :=
  Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Maximum (`ℓ^∞`) distance between two finite leader configurations in `ℝ^d`:
`sup_{j : Fin m} ‖u j - v j‖`. -/
def leaderLInftyDist {d m : ℕ} (u v : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup { r : ℝ | ∃ j : Fin m, r = ‖u j - v j‖ }

/-- Definitional unfolding of `leaderLInftyDist`. -/
theorem leaderLInftyDist_def {d m : ℕ} (u v : Fin m → EuclideanSpace ℝ (Fin d)) :
    leaderLInftyDist u v = sSup { r : ℝ | ∃ j : Fin m, r = ‖u j - v j‖ } := rfl

/-- Nonnegativity of `leaderLInftyDist`. -/
theorem leaderLInftyDist_nonneg {d m : ℕ} (u v : Fin m → EuclideanSpace ℝ (Fin d)) :
    0 ≤ leaderLInftyDist u v := Real.sSup_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Coordinatewise bound `‖u j - v j‖ ≤ leaderLInftyDist u v`. -/
theorem norm_sub_le_leaderLInftyDist {d m : ℕ} (u v : Fin m → EuclideanSpace ℝ (Fin d))
    (j : Fin m) : ‖u j - v j‖ ≤ leaderLInftyDist u v := by
  have hfin : { r : ℝ | ∃ k : Fin m, r = ‖u k - v k‖ }.Finite := by
    rw [show { r : ℝ | ∃ k : Fin m, r = ‖u k - v k‖ } = Set.range fun k : Fin m ↦ ‖u k - v k‖ from
      Set.ext fun _ ↦ ⟨fun ⟨k, h⟩ ↦ ⟨k, h.symm⟩, fun ⟨k, h⟩ ↦ ⟨k, h.symm⟩⟩]
    exact Set.finite_range _
  exact le_csSup hfin.bddAbove ⟨j, rfl⟩

/-- Upper bound `leaderLpDist p u v ≤ leaderLInftyDist u v` for `0 < p`. -/
theorem leaderLpDist_le_leaderLInftyDist {d m : ℕ} [NeZero m] {p : ℝ} (hp : 0 < p)
    (u v : Fin m → EuclideanSpace ℝ (Fin d)) : leaderLpDist p u v ≤ leaderLInftyDist u v := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hsum : ((m : ℝ)⁻¹) * ∑ j : Fin m, ‖u j - v j‖ ^ p ≤ (leaderLInftyDist u v) ^ p :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (norm_nonneg _)
      (norm_sub_le_leaderLInftyDist u v j) hp.le) (inv_nonneg.2 hm.le)).trans_eq <| by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm.ne',
          one_mul]
  rw [leaderLpDist_def]
  exact (Real.rpow_le_rpow (mul_nonneg (inv_nonneg.2 hm.le)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) hsum
    (inv_nonneg.2 hp.le)).trans_eq <| by
      rw [← Real.rpow_mul (leaderLInftyDist_nonneg u v), mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- Comparison `leaderLpDist 1 u v ≤ leaderLpDist p u v` for `1 ≤ p` (via Jensen's inequality). -/
theorem leaderLpDist_one_le_leaderLpDist {d m : ℕ} [NeZero m] {p : ℝ} (hp : 1 ≤ p)
    (u v : Fin m → EuclideanSpace ℝ (Fin d)) : leaderLpDist 1 u v ≤ leaderLpDist p u v := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [leaderLpDist_def, leaderLpDist_def]; simp only [inv_one, Real.rpow_one]
  have hjen := (convexOn_rpow hp).map_sum_le (t := (Finset.univ : Finset (Fin m)))
    (fun _ _ ↦ inv_nonneg.2 hm.le)
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm.ne'])
    (fun j _ ↦ mem_Ici.2 (norm_nonneg (u j - v j)))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjen
  have hnn : 0 ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ‖u j - v j‖ :=
    mul_nonneg (inv_nonneg.2 hm.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  exact (show _ = (((m : ℝ)⁻¹ * ∑ j : Fin m, ‖u j - v j‖) ^ p) ^ p⁻¹ by
    rw [← Real.rpow_mul hnn, mul_inv_cancel₀ hp0.ne', Real.rpow_one]).trans_le
    (Real.rpow_le_rpow (Real.rpow_nonneg hnn p) hjen (inv_nonneg.2 hp0.le))

/-- `ℓ^p` leader distance converges to `ℓ^∞` leader distance as `p → ∞`. -/
theorem tendsto_leaderLpDist_atTop {d m : ℕ} [NeZero m]
    (u v : Fin m → EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun p : ℝ ↦ leaderLpDist p u v) atTop (𝓝 (leaderLInftyDist u v)) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin m ↦ ‖u j - v j‖)
    Finset.univ_nonempty
  have hmax : leaderLInftyDist u v = ‖u j₀ - v j₀‖ := le_antisymm
    (Real.sSup_le (fun _ ⟨j, hr⟩ ↦ hr ▸ hj₀ j (Finset.mem_univ j)) (norm_nonneg _))
    (norm_sub_le_leaderLInftyDist u v j₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [Real.rpow_zero] using
      ((Real.continuousAt_const_rpow (inv_pos.2 hm).ne').tendsto.comp
        tendsto_inv_atTop_zero).mul_const (leaderLInftyDist u v))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    rw [leaderLpDist_def, hmax]
    have hpow := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.2 hm.le)
      (Real.rpow_nonneg (norm_nonneg _) _))
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j : Fin m ↦ ‖u j - v j‖ ^ p)
        (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j₀)) (inv_nonneg.2 hm.le))
      (inv_nonneg.2 hp.le)
    rwa [Real.mul_rpow (inv_nonneg.2 hm.le) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp.ne', Real.rpow_one] at hpow
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    exact leaderLpDist_le_leaderLInftyDist hp u v

end LeaderDistances

/-! ### 3. Kernel Integral Coupling Estimate -/

section KernelCoupling

/-- **Kernel interaction coupling estimate**: for a globally `L`-Lipschitz positive bounded weight
kernel `w`, points `z₁, z₂ ∈ closedBall 0 R`, and probability measures `α₁, α₂` supported in
`closedBall 0 R`,
`‖(∫ w₁, w z₁ w₁ • (w₁ - z₁) ∂α₁) - (∫ w₂, w z₂ w₂ • (w₂ - z₂) ∂α₂)‖ ≤`
`(2 * R * L + kernelInfNorm w) * (‖z₁ - z₂‖ + (W_1(α₁, α₂)).toReal)`. -/
theorem norm_integral_kernelInteraction_sub_le {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hw : IsLipWeightKernel w L) {R : ℝ} {z₁ z₂ : EuclideanSpace ℝ (Fin d)} (hz₁ : ‖z₁‖ ≤ R)
    {α₁ α₂ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure α₁] [IsProbabilityMeasure α₂]
    (hα₁ : α₁ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (hα₂ : α₂ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0) :
    ‖(∫ x, w z₁ x • (x - z₁) ∂α₁) - (∫ y, w z₂ y • (y - z₂) ∂α₂)‖ ≤
      (2 * R * (L : ℝ) + kernelInfNorm w) *
        (‖z₁ - z₂‖ + (TauCeti.wassersteinEDist 1 α₁ α₂).toReal) := by
  have hR : 0 ≤ R := (norm_nonneg z₁).trans hz₁
  have hcont (z : Vec d) : Continuous fun x : Vec d ↦ w z x • (x - z) :=
    (hw.isWeightKernel.continuous.comp (continuous_const.prodMk continuous_id)).smul
      (continuous_id.sub continuous_const)
  have hint₁ := IsBoundedSupport.integrable_of_continuous ⟨R, hR, hα₁⟩ (hcont z₁)
  have hint₂ := IsBoundedSupport.integrable_of_continuous ⟨R, hR, hα₂⟩ (hcont z₂)
  obtain ⟨π, hπ, hπ_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    one_ne_zero ENNReal.one_ne_top α₁ α₂ ⟨α₁.prod α₂, TauCeti.isCoupling_prod α₁ α₂⟩
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hae₁ : ∀ᵐ q : Vec d × Vec d ∂π, ‖q.1‖ ≤ R :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_norm_le_of_compl_closedBall_eq_zero hα₁)
  have hae₂ : ∀ᵐ q : Vec d × Vec d ∂π, ‖q.2‖ ≤ R :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_norm_le_of_compl_closedBall_eq_zero hα₂)
  have hnorm_int : Integrable (fun q : Vec d × Vec d ↦ ‖q.1 - q.2‖) π :=
    (integrable_const (R + R)).mono' (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable
      (by filter_upwards [hae₁, hae₂] with q h1 h2
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le q.1 q.2).trans (add_le_add h1 h2))
  have hW1 : ∫ q, ‖q.1 - q.2‖ ∂π = (TauCeti.wassersteinEDist 1 α₁ α₂).toReal := by
    rw [← hπ_opt, eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable,
      show ∫⁻ q, ‖edist q.1 q.2‖ₑ ∂π = ∫⁻ q, ENNReal.ofReal ‖q.1 - q.2‖ ∂π from
        lintegral_congr fun q ↦ by rw [eNorm_eq_self, edist_dist, dist_eq_norm],
      ← ofReal_integral_eq_lintegral_ofReal hnorm_int (ae_of_all _ fun _ ↦ norm_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hπ₁ : Integrable (fun q : Vec d × Vec d ↦ w z₁ q.1 • (q.1 - z₁)) π :=
    hπ.measurePreserving_fst.integrable_comp_of_integrable hint₁
  have hπ₂ : Integrable (fun q : Vec d × Vec d ↦ w z₂ q.2 • (q.2 - z₂)) π :=
    hπ.measurePreserving_snd.integrable_comp_of_integrable hint₂
  have heq₁ : ∫ x, w z₁ x • (x - z₁) ∂α₁ = ∫ q, w z₁ q.1 • (q.1 - z₁) ∂π := by
    rw [← hπ.fst_eq, Measure.fst,
      integral_map measurable_fst.aemeasurable (hcont z₁).aestronglyMeasurable]
  have heq₂ : ∫ y, w z₂ y • (y - z₂) ∂α₂ = ∫ q, w z₂ q.2 • (q.2 - z₂) ∂π := by
    rw [← hπ.snd_eq, Measure.snd,
      integral_map measurable_snd.aemeasurable (hcont z₂).aestronglyMeasurable]
  rw [heq₁, heq₂, ← integral_sub hπ₁ hπ₂]
  have hbd_int : Integrable (fun q : Vec d × Vec d ↦
      (2 * R * (L : ℝ) + kernelInfNorm w) * (‖z₁ - z₂‖ + ‖q.1 - q.2‖)) π :=
    ((integrable_const ‖z₁ - z₂‖).add hnorm_int).const_mul _
  refine (norm_integral_le_of_norm_le hbd_int
    (by filter_upwards [hae₁] with q hq₁; exact norm_kernelInteraction_sub_le hw hz₁ hq₁)).trans_eq
    ?_
  rw [integral_const_mul, integral_add (integrable_const _) hnorm_int, integral_const,
    probReal_univ, one_smul, hW1]

end KernelCoupling

/-! ### 4. Characteristic Flow Recovery and Coupling `L^p` Grönwall Engine -/

section FlowEngine

/-- Monotonicity in exponent for real-valued Wasserstein distance on compactly supported laws. -/
theorem wDist_le_of_mono {d : ℕ} {p q : ℝ≥0∞} (hpq : p ≤ q) {R : ℝ}
    {α β : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hα : (α : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (hβ : (β : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0) :
    (TauCeti.wassersteinEDist p (α : Measure (EuclideanSpace ℝ (Fin d)))
        (β : Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤
      (TauCeti.wassersteinEDist q (α : Measure (EuclideanSpace ℝ (Fin d)))
        (β : Measure (EuclideanSpace ℝ (Fin d)))).toReal :=
  ENNReal.toReal_mono (((TauCeti.wassersteinEDist_mono_exponent (p := q) (q := ∞) le_top _ _).trans
    (wassersteinEDist_top_le_of_compl_closedBall_eq_zero hα hβ)).trans_lt ENNReal.ofReal_lt_top).ne
    (TauCeti.wassersteinEDist_mono_exponent hpq _ _)

/-- Boundedness above for the image of real-valued Wasserstein distances on uniformly compactly
supported measure curves. -/
theorem bddAbove_wDist_image {d : ℕ}
    {μ₁ μ₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {S : Set ℝ} {R₁ R₂ : ℝ}
    (h₁ : ∀ s ∈ S, (μ₁ s : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R₁)ᶜ = 0)
    (h₂ : ∀ s ∈ S, (μ₂ s : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R₂)ᶜ = 0)
    (p : ℝ≥0∞) :
    BddAbove ((fun s ↦ (TauCeti.wassersteinEDist p
      (μ₁ s : Measure (EuclideanSpace ℝ (Fin d)))
      (μ₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' S) :=
  ⟨max (R₁ + R₂) 0, fun _ ⟨s, hs, hr⟩ ↦ hr ▸
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
      (TauCeti.wassersteinEDist_mono_exponent (p := p) (q := ∞) le_top _ _).trans
        (wassersteinEDist_top_le_of_compl_closedBall_eq_zero (h₁ s hs) (h₂ s hs))).trans_eq
      ENNReal.toReal_ofReal'⟩

/-- Exponent monotonicity of the supremum of real-valued Wasserstein distances. -/
theorem sup_wDist_mono {d : ℕ}
    {μ₁ μ₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {S : Set ℝ}
    {p q : ℝ≥0∞} (hpq : p ≤ q) {R : ℝ}
    (h₁ : ∀ s ∈ S, (μ₁ s : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (h₂ : ∀ s ∈ S, (μ₂ s : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0) :
    sSup ((fun s ↦ (TauCeti.wassersteinEDist p
      (μ₁ s : Measure (EuclideanSpace ℝ (Fin d)))
      (μ₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' S) ≤
      sSup ((fun s ↦ (TauCeti.wassersteinEDist q
        (μ₁ s : Measure (EuclideanSpace ℝ (Fin d)))
        (μ₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  exact csSup_le (hne.image _) fun _ ⟨s, hs, hr⟩ ↦ hr ▸
    (wDist_le_of_mono hpq (h₁ s hs) (h₂ s hs)).trans
      (le_csSup (bddAbove_wDist_image h₁ h₂ q) ⟨s, hs, rfl⟩)

/-- Convergence of real-valued `W_p` to `W_∞` as `p → ∞` for compactly supported probability
measures. -/
theorem tendsto_wDist_atTop {d : ℕ} {α β : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hα : (α : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (hβ : (β : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0) :
    Tendsto (fun q : ℝ≥0 ↦ (TauCeti.wassersteinEDist (q : ℝ≥0∞)
        (α : Measure (EuclideanSpace ℝ (Fin d)))
        (β : Measure (EuclideanSpace ℝ (Fin d)))).toReal) atTop
      (𝓝 (TauCeti.wassersteinEDist ∞ (α : Measure (EuclideanSpace ℝ (Fin d)))
        (β : Measure (EuclideanSpace ℝ (Fin d)))).toReal) :=
  (ENNReal.continuousAt_toReal ((wassersteinEDist_top_le_of_compl_closedBall_eq_zero
    hα hβ).trans_lt ENNReal.ofReal_lt_top).ne).tendsto.comp
    (TauCeti.tendsto_wassersteinEDist_atTop _ _)

private lemma continuousOn_wDist {d : ℕ} {μ₁ μ₂ : ℝ → Prob d} {S : Set ℝ}
    (h₁ : IsNarrowBoundedContOn μ₁ S) (h₂ : IsNarrowBoundedContOn μ₂ S)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    ContinuousOn (fun s ↦ wDist p (μ₁ s) (μ₂ s)) S := by
  let W (α β : Prob d) : ℝ≥0∞ :=
    TauCeti.wassersteinEDist p (α : Measure (Vec d)) (β : Measure (Vec d))
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨R₁, _, hS₁⟩ := h₁.2; obtain ⟨R₂, _, hS₂⟩ := h₂.2
  have hfin (s : ℝ) (hs : s ∈ S) : W (μ₁ s) (μ₂ s) ≠ ∞ :=
    ((TauCeti.wassersteinEDist_mono_exponent (p := p) (q := ∞) le_top _ _).trans
      (wassersteinEDist_top_le_of_compl_closedBall_eq_zero (hS₁ s hs) (hS₂ s hs)) |>.trans_lt
      ENNReal.ofReal_lt_top).ne
  intro t ht; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hε3 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨U₁, hU₁o, htU₁, hU₁⟩ := mem_nhdsWithin.1 <|
    ENNReal.tendsto_nhds_zero.1 (h₁.tendsto_wassersteinEDist hp0 hp_top ht) _ hε3
  obtain ⟨U₂, hU₂o, htU₂, hU₂⟩ := mem_nhdsWithin.1 <|
    ENNReal.tendsto_nhds_zero.1 (h₂.tendsto_wassersteinEDist hp0 hp_top ht) _ hε3
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 (hU₁o.inter hU₂o) t ⟨htU₁, htU₂⟩
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
  have hbd (a₁ a₂ b₁ b₂ : Prob d) (hf : W b₁ b₂ ≠ ∞)
      (h1 : W a₁ b₁ ≤ ENNReal.ofReal (ε / 3)) (h2 : W b₂ a₂ ≤ ENNReal.ofReal (ε / 3)) :
      (W a₁ a₂).toReal ≤ (W b₁ b₂).toReal + 2 * (ε / 3) := by
    have htri : W a₁ a₂ ≤ W a₁ b₁ + (W b₁ b₂ + W b₂ a₂) :=
      (TauCeti.wassersteinEDist_triangle measurable_edist hp1 _ _ _).trans
        (add_le_add le_rfl (TauCeti.wassersteinEDist_triangle measurable_edist hp1 _ _ _))
    have hsum : ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) = ENNReal.ofReal (2 * (ε / 3)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf, ENNReal.ofReal_ne_top⟩) <|
      htri.trans <| (add_le_add h1 (add_le_add le_rfl h2)).trans_eq (by rw [add_left_comm, hsum])
    rwa [ENNReal.toReal_add hf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at hr
  have hs1 : W (μ₁ s) (μ₁ t) ≤ ENNReal.ofReal (ε / 3) := hU₁ ⟨(hδ_sub hst).1, hs⟩
  have hs2 : W (μ₂ s) (μ₂ t) ≤ ENNReal.ofReal (ε / 3) := hU₂ ⟨(hδ_sub hst).2, hs⟩
  have h1 := hbd (μ₁ s) (μ₂ s) (μ₁ t) (μ₂ t) (hfin t ht) hs1
    (by rwa [show W (μ₂ t) (μ₂ s) = W (μ₂ s) (μ₂ t) from
      TauCeti.wassersteinEDist_comm measurable_edist p _ _])
  have h2 := hbd (μ₁ t) (μ₂ t) (μ₁ s) (μ₂ s) (hfin s hs)
    (by rwa [show W (μ₁ t) (μ₁ s) = W (μ₁ s) (μ₁ t) from
      TauCeti.wassersteinEDist_comm measurable_edist p _ _]) hs2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Joint continuity of the retracted kernel interaction integral along a narrowly continuous,
uniformly compactly supported probability measure curve. -/
theorem continuous_kernelInt_retract {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hw : IsLipWeightKernel w L) {R : ℝ} (hR : 0 ≤ R)
    {α : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hα_c : Continuous α)
    (hα_b : ∀ t, (α t : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0) :
    Continuous (uncurry fun t x ↦
      ∫ z, w (radialRetract R x) z • (z - radialRetract R x) ∂(α t : Measure _)) := by
  have hnb : IsNarrowBoundedContOn α Set.univ := ⟨hα_c.continuousOn, ⟨R, hR, fun t _ ↦ hα_b t⟩⟩
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  let Cw : ℝ := 2 * R * (L : ℝ) + kernelInfNorm w
  have hCw_pos : 0 < Cw := by
    have := kernelInfNorm_pos hw.isWeightKernel
    dsimp only [Cw]; linarith [mul_nonneg (mul_nonneg zero_le_two hR) L.coe_nonneg]
  have hδW : ∀ᶠ t in 𝓝 t₀,
      TauCeti.wassersteinEDist 1 (α t : Measure (Vec d)) (α t₀ : Measure (Vec d)) <
        ENNReal.ofReal (ε / (2 * Cw)) := by
    have ht := hnb.tendsto_wassersteinEDist one_ne_zero ENNReal.one_ne_top (mem_univ t₀)
    rw [nhdsWithin_univ] at ht
    exact ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.eventually_nhds_iff.1 hδW
  refine ⟨min δ₁ (ε / (2 * Cw)), lt_min hδ₁ (by positivity), fun ⟨t, x⟩ htx ↦ ?_⟩
  have hW_lt : wDist 1 (α t) (α t₀) < ε / (2 * Cw) := by
    have hlt := hδ₁_sub ((le_max_left _ _).trans_lt (htx.trans_le (min_le_left _ _)))
    have h := (ENNReal.toReal_lt_toReal (hlt.trans ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).2 hlt
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hret_lt : ‖radialRetract R x - radialRetract R x₀‖ < ε / (2 * Cw) := by
    have hl := (lipschitzWith_one_radialRetract (E := Vec d) hR).dist_le_mul x x₀
    rw [NNReal.coe_one, one_mul, dist_eq_norm] at hl
    exact hl.trans_lt ((le_max_right _ _).trans_lt (htx.trans_le (min_le_right _ _)))
  rw [dist_eq_norm]
  exact ((norm_integral_kernelInteraction_sub_le hw (norm_radialRetract_le hR x)
    (z₂ := radialRetract R x₀) (hα_b t) (hα_b t₀)).trans_lt
    (mul_lt_mul_of_pos_left (add_lt_add hret_lt hW_lt) hCw_pos)).trans_eq
    (by field_simp [hCw_pos.ne']; ring)

/-- Global spatial Lipschitz bound for the retracted kernel interaction integral. -/
theorem lipschitzWith_kernelInt_retract {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hw : IsLipWeightKernel w L) {R : ℝ} (hR : 0 ≤ R)
    {α : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure α]
    (hα : α (closedBall 0 R)ᶜ = 0) :
    LipschitzWith ⟨2 * R * (L : ℝ) + kernelInfNorm w,
      add_nonneg (mul_nonneg (mul_nonneg zero_le_two hR) L.coe_nonneg) (kernelInfNorm_nonneg w)⟩
      (fun x ↦ ∫ z, w (radialRetract R x) z • (z - radialRetract R x) ∂α) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hm := norm_integral_kernelInteraction_sub_le hw (norm_radialRetract_le hR x₁)
    (z₂ := radialRetract R x₂) hα hα
  rw [TauCeti.wassersteinEDist_self, ENNReal.toReal_zero, add_zero] at hm
  have hl := (lipschitzWith_one_radialRetract (E := Vec d) hR).dist_le_mul x₁ x₂
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hl
  exact hm.trans (mul_le_mul_of_nonneg_left hl
    (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hR) L.coe_nonneg) (kernelInfNorm_nonneg w)))

/-- Uniform norm bound for the retracted kernel interaction integral. -/
theorem norm_kernelInt_retract_le {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsWeightKernel w)
    {R : ℝ} (hR : 0 ≤ R) {α : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure α]
    (hα : α (closedBall 0 R)ᶜ = 0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖∫ z, w (radialRetract R x) z • (z - radialRetract R x) ∂α‖ ≤ 2 * R * kernelInfNorm w := by
  have hb : ∀ᵐ z ∂α, ‖w (radialRetract R x) z • (z - radialRetract R x)‖ ≤
      2 * R * kernelInfNorm w := by
    filter_upwards [ae_norm_le_of_compl_closedBall_eq_zero hα] with z hz
    rw [norm_smul, Real.norm_eq_abs]
    have hd : ‖z - radialRetract R x‖ ≤ 2 * R := by
      linarith [norm_sub_le z (radialRetract R x), norm_radialRetract_le hR x]
    exact (mul_le_mul (abs_le_kernelInfNorm hw _ _) hd (norm_nonneg _)
      (kernelInfNorm_nonneg w)).trans_eq (by ring)
  simpa using norm_integral_le_of_norm_le_const hb

/-- Gluing continuity across `[a, 0]` and `[0, b]` into `[a, b]`. -/
theorem continuousOn_union_Icc {α : Type*} [TopologicalSpace α] {f : ℝ → α} {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (h₁ : ContinuousOn f (Icc a 0)) (h₂ : ContinuousOn f (Icc 0 b)) :
    ContinuousOn f (Icc a b) := by
  rw [← Icc_union_Icc_eq_Icc ha hb]; exact h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc

private lemma eq_map_flow_of_isMeasureContinuitySol {d : ℕ} {μ : ℝ → Prob d}
    {v vc : ℝ → Vec d → Vec d} {T b R M : ℝ} {L : ℝ≥0}
    (hsol : IsMeasureContinuitySol μ v T) (hb : b ∈ Ioo 0 T)
    (hvc_c : Continuous (uncurry vc)) (hvc_l : ∀ t, LipschitzWith L (vc t))
    (hvc_b : ∀ t x, ‖vc t x‖ ≤ M)
    (hμ_b : ∀ t ∈ Icc 0 b, (μ t : Measure (Vec d)) (closedBall 0 R)ᶜ = 0)
    (hvc_e : ∀ t ∈ Ioo 0 b, ∀ x ∈ closedBall 0 R, vc t x = v t x) :
    ∀ t ∈ Icc 0 b, (μ t : Measure (Vec d)) =
      (μ 0 : Measure (Vec d)).map
        (ODE.nonautonomousFlow vc hvc_c hvc_l ⟨M, fun t ↦ hvc_b t 0⟩ 0 t) := by
  have hb0 : 0 ≤ b := hb.1.le
  let μc : ℝ → Prob d := fun t ↦ μ (projIcc 0 b hb0 t)
  have hμc_c : Continuous μc := (hsol.1.mono (Icc_subset_Ico_right hb.2)).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (projIcc 0 b hb0 t).2
  have hvc_int : ∫⁻ t in Ioo 0 b, ∫⁻ x, ‖vc t x‖ₑ ∂(μc t : Measure _) < ∞ := by
    have hinner (t : ℝ) : ∫⁻ x, ‖vc t x‖ₑ ∂(μc t : Measure _) ≤ ENNReal.ofReal M :=
      (lintegral_mono (g := fun _ ↦ ENNReal.ofReal M) fun x ↦ by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hvc_b t x)).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one])
    exact ((setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal M) measurableSet_Ioo
      fun t _ ↦ hinner t).trans_eq (setLIntegral_const (Ioo 0 b) (ENNReal.ofReal M))).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top)
  have hceq : TauCeti.IsContinuityEquation (fun t ↦ ((μc t).toFiniteMeasure : Measure (Vec d)))
      vc 0 b := by
    simp only [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
    refine ⟨measurable_toMeasure_of_continuous hμc_c, hvc_c.measurable, ?_, hvc_int, ?_⟩
    · rw [show (∫⁻ t in Ioo 0 b, (μc t : Measure (Vec d)) univ) = ∫⁻ _ in Ioo 0 b, (1 : ℝ≥0∞) from
          lintegral_congr fun _ ↦ measure_univ, setLIntegral_const, one_mul]
      exact measure_Ioo_lt_top
    · intro φ hφ hφc hφs
      obtain ⟨_, _, heq⟩ := hsol.2 φ hφ hφc
        (hφs.trans (prod_mono (fun t ht ↦ ht.2.trans hb.2) subset_rfl))
      have hz0 (x : Vec d) : φ (0, x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hx ↦ (hφs hx).1.1.false
      have hdeq : ∀ t ∈ Ioo 0 b, (∫ x, fderiv ℝ φ (t, x) (1, vc t x) ∂(μc t : Measure _)) =
          ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _) := fun t ht ↦ by
        dsimp only [μc]; rw [congrArg Subtype.val (projIcc_of_mem hb0 ⟨ht.1.le, ht.2.le⟩)]
        refine integral_congr_ae ?_
        filter_upwards [ae_norm_le_of_compl_closedBall_eq_zero
          (hμ_b t ⟨ht.1.le, ht.2.le⟩)] with x hx
        rw [hvc_e t ht x (mem_closedBall_zero_iff.2 hx)]
      have hout : ∀ t ∈ Ioo 0 T \ Ioo 0 b,
          (∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _)) = 0 := fun t ht ↦ by
        have hfd (x : Vec d) : fderiv ℝ φ (t, x) (1, v t x) = 0 := by
          rw [fderiv_of_notMem_tsupport ℝ fun hx ↦ ht.2 (hφs hx).1]; simp
        simp [hfd]
      rw [setIntegral_congr_fun measurableSet_Ioo hdeq,
        ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
          (Ioo_subset_Ioo_right hb.2.le) hout]
      simpa [hz0] using heq
  intro t ht
  have h1 := MeasureTheory.eq_map_flow_of_isContinuityEquation hvc_c hvc_l
    (Φ := ODE.nonautonomousFlow vc hvc_c hvc_l ⟨M, fun t ↦ hvc_b t 0⟩)
    (fun s x ↦ ODE.nonautonomousFlow_self vc hvc_c hvc_l _ s x)
    (fun s x τ ↦ ODE.hasDerivAt_nonautonomousFlow vc hvc_c hvc_l _ s τ x)
    (ν := fun t ↦ (μc t).toFiniteMeasure) hceq
    (ProbabilityMeasure.toFiniteMeasure_continuous.comp hμc_c).continuousOn ht
  have hpt : (projIcc 0 b hb0 t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hb0 ht)
  have hp0 : (projIcc 0 b hb0 0 : ℝ) = 0 :=
    congrArg Subtype.val (projIcc_of_mem hb0 (left_mem_Icc.2 hb0))
  simpa only [μc, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hpt, hp0] using h1

private lemma wDist_le_of_flow_gronwall {d : ℕ} {v₁ v₂ : ℝ → Vec d → Vec d} {L₁ L₂ : ℝ≥0}
    {M₁ M₂ : ℝ} (hv₁_c : Continuous (uncurry v₁)) (hv₁_l : ∀ t, LipschitzWith L₁ (v₁ t))
    (hv₁_b : ∀ t x, ‖v₁ t x‖ ≤ M₁) (hv₂_c : Continuous (uncurry v₂))
    (hv₂_l : ∀ t, LipschitzWith L₂ (v₂ t)) (hv₂_b : ∀ t x, ‖v₂ t x‖ ≤ M₂)
    {μ₁ μ₂ : ℝ → Prob d} {b R A : ℝ} {B : ℝ → ℝ} (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hB_c : ContinuousOn B (Icc 0 b)) (hB_nn : ∀ s ∈ Icc 0 b, 0 ≤ B s)
    (hμ₁_b : (μ₁ 0 : Measure (Vec d)) (closedBall 0 R)ᶜ = 0)
    (hμ₂_b : (μ₂ 0 : Measure (Vec d)) (closedBall 0 R)ᶜ = 0)
    (hmap₁ : ∀ t ∈ Icc 0 b, (μ₁ t : Measure (Vec d)) = (μ₁ 0 : Measure (Vec d)).map
      (ODE.nonautonomousFlow v₁ hv₁_c hv₁_l ⟨M₁, fun t ↦ hv₁_b t 0⟩ 0 t))
    (hmap₂ : ∀ t ∈ Icc 0 b, (μ₂ t : Measure (Vec d)) = (μ₂ 0 : Measure (Vec d)).map
      (ODE.nonautonomousFlow v₂ hv₂_c hv₂_l ⟨M₂, fun t ↦ hv₂_b t 0⟩ 0 t))
    (hv_diff : ∀ s ∈ Icc 0 b, ∀ x y, ‖v₁ s x - v₂ s y‖ ≤ A * ‖x - y‖ + B s)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    ∀ t ∈ Icc 0 b, wDist p (μ₁ t) (μ₂ t) ≤
      Real.exp (A * b) * wDist p (μ₁ 0) (μ₂ 0) + Real.exp (A * b) * ∫ s in (0 : ℝ)..t, B s := by
  let Φ₁ := ODE.nonautonomousFlow v₁ hv₁_c hv₁_l ⟨M₁, fun t ↦ hv₁_b t 0⟩
  let Φ₂ := ODE.nonautonomousFlow v₂ hv₂_c hv₂_l ⟨M₂, fun t ↦ hv₂_b t 0⟩
  have hpt (x y : Vec d) (t : ℝ) (ht : t ∈ Icc 0 b) :
      ‖Φ₁ 0 t x - Φ₂ 0 t y‖ ≤
        Real.exp (A * b) * ‖x - y‖ + Real.exp (A * b) * ∫ s in (0 : ℝ)..t, B s := by
    let u : ℝ → ℝ := fun s ↦ ‖Φ₁ 0 s x - Φ₂ 0 s y‖
    have hu_c : ContinuousOn u (Icc 0 b) :=
      ((ODE.continuous_nonautonomousFlow_right v₁ hv₁_c hv₁_l _ 0 x).sub
        (ODE.continuous_nonautonomousFlow_right v₂ hv₂_c hv₂_l _ 0 y)).norm.continuousOn
    have hu_ineq : ∀ r ∈ Icc 0 b, u r ≤ ‖x - y‖ + ∫ s in (0 : ℝ)..r, (A * u s + B s) := by
      intro r hr
      have hi₁ : IntervalIntegrable (fun s ↦ v₁ s (Φ₁ 0 s x)) volume 0 r :=
        (hv₁_c.comp (continuous_id.prodMk
          (ODE.continuous_nonautonomousFlow_right v₁ hv₁_c hv₁_l _ 0 x))).intervalIntegrable 0 r
      have hi₂ : IntervalIntegrable (fun s ↦ v₂ s (Φ₂ 0 s y)) volume 0 r :=
        (hv₂_c.comp (continuous_id.prodMk
          (ODE.continuous_nonautonomousFlow_right v₂ hv₂_c hv₂_l _ 0 y))).intervalIntegrable 0 r
      have hsub : Φ₁ 0 r x - Φ₂ 0 r y =
          (x - y) + ∫ s in (0 : ℝ)..r, (v₁ s (Φ₁ 0 s x) - v₂ s (Φ₂ 0 s y)) := by
        rw [intervalIntegral.integral_sub hi₁ hi₂]; dsimp only [Φ₁, Φ₂]
        rw [ODE.nonautonomousFlow_eq_integral v₁ hv₁_c hv₁_l ⟨M₁, fun s ↦ hv₁_b s 0⟩ 0 r x,
          ODE.nonautonomousFlow_eq_integral v₂ hv₂_c hv₂_l ⟨M₂, fun s ↦ hv₂_b s 0⟩ 0 r y]; abel
      exact (show u r = _ by dsimp only [u]; rw [hsub]).trans_le <| (norm_add_le _ _).trans <|
        add_le_add le_rfl <| (intervalIntegral.norm_integral_le_integral_norm hr.1).trans <|
        intervalIntegral.integral_mono_on hr.1 (hi₁.sub hi₂).norm
          (((continuousOn_const.mul hu_c).add hB_c).mono
            (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable
          fun s hs ↦ hv_diff s ⟨hs.1, hs.2.trans hr.2⟩ (Φ₁ 0 s x) (Φ₂ 0 s y)
    have hG := integral_gronwall_le hA hb hu_c hB_c hu_ineq t ht
    have hint : ∫ s in (0 : ℝ)..t, Real.exp (A * (t - s)) * B s ≤
        Real.exp (A * b) * ∫ s in (0 : ℝ)..t, B s := by
      rw [← intervalIntegral.integral_const_mul]
      have hLi : IntervalIntegrable (fun s ↦ Real.exp (A * (t - s)) * B s) volume 0 t :=
        (((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul hB_c).mono
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
      have hRi : IntervalIntegrable (fun s ↦ Real.exp (A * b) * B s) volume 0 t :=
        ((hB_c.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
          (μ := volume)).const_mul _
      exact intervalIntegral.integral_mono_on ht.1 hLi hRi fun s hs ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) hA))
          (hB_nn s ⟨hs.1, hs.2.trans ht.2⟩)
    exact hG.trans <| (add_le_add (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hA)) (norm_nonneg _)) hint).trans_eq
      (by ring)
  intro t ht
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  let α₀ : Measure (Vec d) := (μ₁ 0 : Measure (Vec d))
  let β₀ : Measure (Vec d) := (μ₂ 0 : Measure (Vec d))
  obtain ⟨π, hπ, hπ_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist hp0 hp_top
    α₀ β₀ ⟨α₀.prod β₀, TauCeti.isCoupling_prod α₀ β₀⟩
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let C : ℝ := Real.exp (A * b) * ∫ s in (0 : ℝ)..t, B s
  have hC_nn : 0 ≤ C := mul_nonneg (Real.exp_pos _).le
    (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hB_nn s ⟨hs.1, hs.2.trans ht.2⟩)
  let K : ℝ≥0 := ⟨Real.exp (A * b), (Real.exp_pos _).le⟩
  have hW_le : TauCeti.wassersteinEDist p (μ₁ t : Measure (Vec d)) (μ₂ t : Measure (Vec d)) ≤
      (K : ℝ≥0∞) * TauCeti.wassersteinEDist p α₀ β₀ + ENNReal.ofReal C := by
    rw [hmap₁ t ht, hmap₂ t ht, ← hπ_opt]
    have hm₁ : Measurable (Φ₁ 0 t) :=
      (ODE.lipschitzWith_nonautonomousFlow v₁ hv₁_c hv₁_l _ 0 t).continuous.measurable
    have hm₂ : Measurable (Φ₂ 0 t) :=
      (ODE.lipschitzWith_nonautonomousFlow v₂ hv₂_c hv₂_l _ 0 t).continuous.measurable
    refine (TauCeti.wassersteinEDist_map_le_eLpNorm (p := p) hπ
      hm₁.aestronglyMeasurable hm₂.aestronglyMeasurable).trans ?_
    have hptE (q : Vec d × Vec d) : edist (Φ₁ 0 t q.1) (Φ₂ 0 t q.2) ≤
        (K : ℝ≥0∞) * edist q.1 q.2 + ENNReal.ofReal C := by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul K.coe_nonneg,
        ← ENNReal.ofReal_add (mul_nonneg K.coe_nonneg (norm_nonneg _)) hC_nn]
      exact ENNReal.ofReal_le_ofReal (hpt q.1 q.2 t ht)
    refine (eLpNorm_mono_eNorm (f := fun q : Vec d × Vec d ↦ edist (Φ₁ 0 t q.1) (Φ₂ 0 t q.2))
      (measurable_edist.comp (hm₁.prodMap hm₂)).aestronglyMeasurable
      (g := (fun q : Vec d × Vec d ↦ (K : ℝ≥0∞) * edist q.1 q.2) + fun _ ↦ ENNReal.ofReal C)
      fun q ↦ by simpa only [Pi.add_apply, eNorm_eq_self] using hptE q).trans
      ((eLpNorm_add_le hp1).trans (add_le_add ?_ ?_))
    · simpa only [ENNReal.smul_def, smul_eq_mul] using
        eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (p := p) (c := K)
          (f := fun q : Vec d × Vec d ↦ (K : ℝ≥0∞) * edist q.1 q.2)
          (g := fun q : Vec d × Vec d ↦ edist q.1 q.2)
          (measurable_const.mul measurable_edist).aestronglyMeasurable
          (ae_of_all _ fun _ ↦ by simp only [eNorm_eq_self, le_rfl])
    · rw [eLpNorm_const' (ENNReal.ofReal C) hp0 hp_top, eNorm_eq_self, measure_univ,
        ENNReal.one_rpow, mul_one]
  have hW0_ne : TauCeti.wassersteinEDist p α₀ β₀ ≠ ∞ :=
    (((TauCeti.wassersteinEDist_mono_exponent (p := p) (q := ∞) le_top α₀ β₀).trans
      (wassersteinEDist_top_le_of_compl_closedBall_eq_zero hμ₁_b hμ₂_b)).trans_lt
      ENNReal.ofReal_lt_top).ne
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hW0_ne, ENNReal.ofReal_ne_top⟩)
    hW_le
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hW0_ne) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hC_nn] at hr

/-- Algebraic closure of a delayed flow-Grönwall inequality on `[0, b]` to a `b`-independent
exponential bound on `[0, T]`. -/
theorem delayed_flow_gronwall_close {θ : ℝ → ℝ} {A Cφ C_src H τ b T : ℝ}
    (hA : 0 ≤ A) (hCφ : 0 ≤ Cφ) (hCsrc : 0 ≤ C_src) (hH : 0 ≤ H) (hτ : 0 ≤ τ)
    (hb0 : 0 ≤ b) (hbT : b ≤ T) (hθ_c : ContinuousOn θ (Icc (-τ) b))
    (hθ_hist : ∀ s ∈ Icc (-τ) 0, θ s ≤ H)
    (hflow : ∀ t ∈ Icc 0 b,
      θ t ≤ Real.exp (A * b) * θ 0 +
        Real.exp (A * b) * ∫ s in (0 : ℝ)..t, (Cφ * θ (s - τ) + C_src)) :
    let E : ℝ := Real.exp (A * T) * Real.exp (Real.exp (A * T) * Cφ * T)
    ∀ t ∈ Icc 0 b, θ t ≤ E * H + (E * T) * C_src := by
  intro E t ht
  have hG := delayed_integral_gronwall_le le_rfl (mul_nonneg (Real.exp_pos _).le hCφ)
    (mul_nonneg (Real.exp_pos _).le hCsrc) (mul_nonneg (Real.exp_pos _).le hH) hτ hb0
    (hθ_c.mono (Icc_subset_Icc_left (neg_nonpos.2 hτ)))
    (fun s hs ↦ (hθ_hist s hs).trans (le_mul_of_one_le_left hH
      (Real.one_le_exp (mul_nonneg hA hb0))))
    (fun r hr ↦ ((hθ_c.comp (continuous_id.sub continuous_const).continuousOn
      fun s (hs : s ∈ Icc 0 r) ↦ ⟨by change -τ ≤ s - τ; linarith [hs.1],
        by change s - τ ≤ b; linarith [hs.2, hr.2]⟩).mono
      (by rw [uIcc_of_le hr.1])).intervalIntegrable)
    (fun r hr ↦ by
      have hpull : Real.exp (A * b) * ∫ s in (0 : ℝ)..r, (Cφ * θ (s - τ) + C_src) =
          ∫ s in (0 : ℝ)..r, (0 * θ s + (Real.exp (A * b) * Cφ) * θ (s - τ) +
            Real.exp (A * b) * C_src) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [← hpull]
      exact (hflow r hr).trans (add_le_add (mul_le_mul_of_nonneg_left
        (hθ_hist 0 ⟨neg_nonpos.2 hτ, le_rfl⟩) (Real.exp_pos _).le) le_rfl)) t ht
  simp only [zero_add] at hG
  have hE_le : Real.exp (A * b) * Real.exp (Real.exp (A * b) * Cφ * b) ≤ E :=
    mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hbT hA))
      (Real.exp_le_exp.2 (mul_le_mul
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hbT hA)) hCφ)
        hbT hb0 (mul_nonneg (Real.exp_pos _).le hCφ)))
      (Real.exp_pos _).le (Real.exp_pos _).le
  rw [show (Real.exp (A * b) * H + Real.exp (A * b) * C_src * b) *
        Real.exp (Real.exp (A * b) * Cφ * b) =
      (Real.exp (A * b) * Real.exp (Real.exp (A * b) * Cφ * b)) * H +
        ((Real.exp (A * b) * Real.exp (Real.exp (A * b) * Cφ * b)) * b) * C_src by ring] at hG
  exact hG.trans (add_le_add (mul_le_mul_of_nonneg_right hE_le hH)
    (mul_le_mul_of_nonneg_right (mul_le_mul hE_le hbT hb0
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) hCsrc))

/-- Unified single-equation continuity-equation `W_p` stability step via characteristic flow
recovery and delayed coupling Grönwall. -/
theorem pde_stability_step {d : ℕ}
    {ν₁ ν₂ g₁ g₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {v₁ v₂ vc₁ vc₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {τ₂ T b R A Cφ C_src M : ℝ} {L : ℝ≥0}
    (hτ₂ : 0 ≤ τ₂) (hb : b ∈ Ioo 0 T) (hR : 0 ≤ R) (hA : 0 ≤ A) (hCφ : 0 ≤ Cφ) (hCsrc : 0 ≤ C_src)
    (hg₁ : ContinuousOn g₁ (Icc (-τ₂) 0)) (hg₂ : ContinuousOn g₂ (Icc (-τ₂) 0))
    (hsol₁ : IsMeasureContinuitySol ν₁ v₁ T) (hsol₂ : IsMeasureContinuitySol ν₂ v₂ T)
    (heq₁ : ∀ s ∈ Icc (-τ₂) 0, ν₁ s = g₁ s) (heq₂ : ∀ s ∈ Icc (-τ₂) 0, ν₂ s = g₂ s)
    (hν₁_b : ∀ s ∈ Ico (-τ₂) T, (ν₁ s : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (hν₂_b : ∀ s ∈ Ico (-τ₂) T, (ν₂ s : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (hvc₁_c : Continuous (uncurry vc₁)) (hvc₁_l : ∀ s, LipschitzWith L (vc₁ s))
    (hvc₁_b : ∀ s x, ‖vc₁ s x‖ ≤ M)
    (hvc₁_e : ∀ s ∈ Ioo 0 b, ∀ x ∈ closedBall 0 R, vc₁ s x = v₁ s x)
    (hvc₂_c : Continuous (uncurry vc₂)) (hvc₂_l : ∀ s, LipschitzWith L (vc₂ s))
    (hvc₂_b : ∀ s x, ‖vc₂ s x‖ ≤ M)
    (hvc₂_e : ∀ s ∈ Ioo 0 b, ∀ x ∈ closedBall 0 R, vc₂ s x = v₂ s x)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hdiff : ∀ s ∈ Icc 0 b, ∀ x y, ‖vc₁ s x - vc₂ s y‖ ≤ A * ‖x - y‖ +
      (Cφ * (TauCeti.wassersteinEDist p
        (ν₁ (s - τ₂) : Measure (EuclideanSpace ℝ (Fin d)))
        (ν₂ (s - τ₂) : Measure (EuclideanSpace ℝ (Fin d)))).toReal + C_src)) :
    let E : ℝ := Real.exp (A * T) * Real.exp (Real.exp (A * T) * Cφ * T)
    ∀ t ∈ Icc 0 b,
      (TauCeti.wassersteinEDist p (ν₁ t : Measure (EuclideanSpace ℝ (Fin d)))
        (ν₂ t : Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤
      E * sSup ((fun s ↦ (TauCeti.wassersteinEDist p
        (g₁ s : Measure (EuclideanSpace ℝ (Fin d)))
        (g₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' Icc (-τ₂) 0) + (E * T) * C_src := by
  have hb0 : 0 ≤ b := hb.1.le; have hT : 0 < T := hb.1.trans hb.2
  have hν₁_c := continuousOn_union_Icc (neg_nonpos.2 hτ₂) hb0 (hg₁.congr fun s hs ↦ heq₁ s hs)
    (hsol₁.1.mono (Icc_subset_Ico_right hb.2))
  have hν₂_c := continuousOn_union_Icc (neg_nonpos.2 hτ₂) hb0 (hg₂.congr fun s hs ↦ heq₂ s hs)
    (hsol₂.1.mono (Icc_subset_Ico_right hb.2))
  let θ : ℝ → ℝ := fun s ↦ wDist p (ν₁ s) (ν₂ s)
  have hθ_c : ContinuousOn θ (Icc (-τ₂) b) := continuousOn_wDist
    ⟨hν₁_c, ⟨R, hR, fun s hs ↦ hν₁_b s ⟨hs.1, hs.2.trans_lt hb.2⟩⟩⟩
    ⟨hν₂_c, ⟨R, hR, fun s hs ↦ hν₂_b s ⟨hs.1, hs.2.trans_lt hb.2⟩⟩⟩ hp1 hp_top
  have hθ_hist : ∀ s ∈ Icc (-τ₂) 0, θ s ≤ sSup ((fun r ↦ wDist p (g₁ r) (g₂ r)) '' Icc (-τ₂) 0) :=
    fun s hs ↦ by
      have h1 : ∀ r ∈ Icc (-τ₂) 0, (g₁ r : Measure (Vec d)) (closedBall 0 R)ᶜ = 0 := fun r hr ↦ by
        rw [← heq₁ r hr]; exact hν₁_b r ⟨hr.1, hr.2.trans_lt hT⟩
      have h2 : ∀ r ∈ Icc (-τ₂) 0, (g₂ r : Measure (Vec d)) (closedBall 0 R)ᶜ = 0 := fun r hr ↦ by
        rw [← heq₂ r hr]; exact hν₂_b r ⟨hr.1, hr.2.trans_lt hT⟩
      rw [show θ s = wDist p (g₁ s) (g₂ s) by dsimp only [θ]; rw [heq₁ s hs, heq₂ s hs]]
      exact le_csSup (bddAbove_wDist_image h1 h2 p) ⟨s, hs, rfl⟩
  have hB_c : ContinuousOn (fun s ↦ Cφ * θ (s - τ₂) + C_src) (Icc 0 b) :=
    (continuousOn_const.mul (hθ_c.comp (continuous_id.sub continuous_const).continuousOn
      fun s (hs : s ∈ Icc 0 b) ↦ ⟨by change -τ₂ ≤ s - τ₂; linarith [hs.1],
        by change s - τ₂ ≤ b; linarith [hs.2]⟩)).add continuousOn_const
  exact delayed_flow_gronwall_close hA hCφ hCsrc
    (Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg) hτ₂ hb0 hb.2.le hθ_c hθ_hist
    (wDist_le_of_flow_gronwall hvc₁_c hvc₁_l hvc₁_b hvc₂_c hvc₂_l hvc₂_b hb0 hA hB_c
      (fun _ _ ↦ add_nonneg (mul_nonneg hCφ ENNReal.toReal_nonneg) hCsrc)
      (hν₁_b 0 ⟨neg_nonpos.2 hτ₂, hT⟩) (hν₂_b 0 ⟨neg_nonpos.2 hτ₂, hT⟩)
      (eq_map_flow_of_isMeasureContinuitySol hsol₁ hb hvc₁_c hvc₁_l hvc₁_b
        (fun s hs ↦ hν₁_b s ⟨by linarith [hs.1], hs.2.trans_lt hb.2⟩) hvc₁_e)
      (eq_map_flow_of_isMeasureContinuitySol hsol₂ hb hvc₂_c hvc₂_l hvc₂_b
        (fun s hs ↦ hν₂_b s ⟨by linarith [hs.1], hs.2.trans_lt hb.2⟩) hvc₂_e)
      hdiff hp1 hp_top)

/-- Unified follower PDE `W_p` stability step for two-kernel interaction velocities (used for both
Case (i) via empirical leader measures and Case (ii) directly). -/
theorem follower_pde_stability_step {d : ℕ}
    {φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lφ Lρ : ℝ≥0}
    (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ T b R K B_lead : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hb : b ∈ Ioo 0 T) (hR : 0 ≤ R)
    (hKφ : kernelInfNorm φ ≤ K) (hKρ : kernelInfNorm ρ ≤ K) (hBl : 0 ≤ B_lead)
    {μ₁ μ₂ ν₁ ν₂ g₁ g₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg₁ : ContinuousOn g₁ (Icc (-τ₂) 0)) (hg₂ : ContinuousOn g₂ (Icc (-τ₂) 0))
    (hsol₁ : IsMeasureContinuitySol ν₁ v₁ T) (hsol₂ : IsMeasureContinuitySol ν₂ v₂ T)
    (heq₁ : ∀ s ∈ Icc (-τ₂) 0, ν₁ s = g₁ s) (heq₂ : ∀ s ∈ Icc (-τ₂) 0, ν₂ s = g₂ s)
    (hμ₁_c : ContinuousOn μ₁ (Icc (-τ₁) b)) (hμ₂_c : ContinuousOn μ₂ (Icc (-τ₁) b))
    (hμ₁_b : ∀ s ∈ Ico (-τ₁) T, (μ₁ s : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (hμ₂_b : ∀ s ∈ Ico (-τ₁) T, (μ₂ s : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (hν₁_b : ∀ s ∈ Ico (-τ₂) T, (ν₁ s : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (hν₂_b : ∀ s ∈ Ico (-τ₂) T, (ν₂ s : Measure (EuclideanSpace ℝ (Fin d))) (closedBall 0 R)ᶜ = 0)
    (hv₁_eq : ∀ s ∈ Ioo 0 b, ∀ x ∈ closedBall 0 R,
      caseTwoFollowerVel φ ρ τ₁ τ₂ (fun r ↦ (μ₁ r : Measure _)) (fun r ↦ (ν₁ r : Measure _)) s x =
        v₁ s x)
    (hv₂_eq : ∀ s ∈ Ioo 0 b, ∀ x ∈ closedBall 0 R,
      caseTwoFollowerVel φ ρ τ₁ τ₂ (fun r ↦ (μ₂ r : Measure _)) (fun r ↦ (ν₂ r : Measure _)) s x =
        v₂ s x)
    (hμ_w1 : ∀ s ∈ Icc 0 b, (TauCeti.wassersteinEDist 1
      (μ₁ (s - τ₁) : Measure (EuclideanSpace ℝ (Fin d)))
      (μ₂ (s - τ₁) : Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤ B_lead)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    let Cφ : ℝ := 2 * R * (Lφ : ℝ) + K; let Cρ : ℝ := 2 * R * (Lρ : ℝ) + K
    let E₂ : ℝ := Real.exp ((Cφ + Cρ) * T) * Real.exp (Real.exp ((Cφ + Cρ) * T) * Cφ * T)
    ∀ t ∈ Icc 0 b,
      (TauCeti.wassersteinEDist p (ν₁ t : Measure (EuclideanSpace ℝ (Fin d)))
        (ν₂ t : Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤
      E₂ * sSup ((fun s ↦ (TauCeti.wassersteinEDist p
        (g₁ s : Measure (EuclideanSpace ℝ (Fin d)))
        (g₂ s : Measure (EuclideanSpace ℝ (Fin d)))).toReal) '' Icc (-τ₂) 0) +
      (E₂ * T) * (Cρ * B_lead) := by
  intro Cφ Cρ E₂
  have hCφ_nn : 0 ≤ Cφ := by
    have := kernelInfNorm_nonneg φ; dsimp only [Cφ]; nlinarith [Lφ.coe_nonneg]
  have hCρ_nn : 0 ≤ Cρ := by
    have := kernelInfNorm_nonneg ρ; dsimp only [Cρ]; nlinarith [Lρ.coe_nonneg]
  have hA_nn : 0 ≤ Cφ + Cρ := add_nonneg hCφ_nn hCρ_nn
  have hb0 : 0 ≤ b := hb.1.le
  have hpc : Continuous fun s ↦ (projIcc 0 b hb0 s : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  let mkV : (ℝ → Prob d) → (ℝ → Prob d) → ℝ → Vec d → Vec d := fun μ ν s x ↦
    let sc : ℝ := (projIcc 0 b hb0 s : ℝ)
    (∫ z, φ (radialRetract R x) z • (z - radialRetract R x) ∂(ν (sc - τ₂) : Measure _)) +
      ∫ z, ρ (radialRetract R x) z • (z - radialRetract R x) ∂(μ (sc - τ₁) : Measure _)
  have hVp (μ ν g : ℝ → Prob d) (hg : ContinuousOn g (Icc (-τ₂) 0)) (hν0 : ContinuousOn ν (Ico 0 T))
      (heq : ∀ s ∈ Icc (-τ₂) 0, ν s = g s) (hμc : ContinuousOn μ (Icc (-τ₁) b))
      (hμb : ∀ s ∈ Ico (-τ₁) T, (μ s : Measure (Vec d)) (closedBall 0 R)ᶜ = 0)
      (hνb : ∀ s ∈ Ico (-τ₂) T, (ν s : Measure (Vec d)) (closedBall 0 R)ᶜ = 0) :
      Continuous (uncurry (mkV μ ν)) ∧ (∀ s, LipschitzWith ⟨Cφ + Cρ, hA_nn⟩ (mkV μ ν s)) ∧
      (∀ s x, ‖mkV μ ν s x‖ ≤ 2 * R * kernelInfNorm φ + 2 * R * kernelInfNorm ρ) ∧
      (∀ s ∈ Ioo 0 b, ∀ x ∈ closedBall 0 R,
        mkV μ ν s x = caseTwoFollowerVel φ ρ τ₁ τ₂ (fun r ↦ (μ r : Measure _))
          (fun r ↦ (ν r : Measure _)) s x) := by
    have hνc := continuousOn_union_Icc (neg_nonpos.2 hτ₂) hb0 (hg.congr fun s hs ↦ heq s hs)
      (hν0.mono (Icc_subset_Ico_right hb.2))
    have hμdc := hμc.comp_continuous (hpc.sub continuous_const) fun s ↦
      ⟨by change -τ₁ ≤ (projIcc 0 b hb0 s : ℝ) - τ₁; linarith [(projIcc 0 b hb0 s).2.1],
       by change (projIcc 0 b hb0 s : ℝ) - τ₁ ≤ b; linarith [(projIcc 0 b hb0 s).2.2]⟩
    have hνdc := hνc.comp_continuous (hpc.sub continuous_const) fun s ↦
      ⟨by change -τ₂ ≤ (projIcc 0 b hb0 s : ℝ) - τ₂; linarith [(projIcc 0 b hb0 s).2.1],
       by change (projIcc 0 b hb0 s : ℝ) - τ₂ ≤ b; linarith [(projIcc 0 b hb0 s).2.2]⟩
    have hμdb (s : ℝ) :
        (μ ((projIcc 0 b hb0 s : ℝ) - τ₁) : Measure (Vec d)) (closedBall 0 R)ᶜ = 0 :=
      hμb ((projIcc 0 b hb0 s : ℝ) - τ₁) ⟨by linarith [(projIcc 0 b hb0 s).2.1],
        by linarith [(projIcc 0 b hb0 s).2.2, hb.2]⟩
    have hνdb (s : ℝ) :
        (ν ((projIcc 0 b hb0 s : ℝ) - τ₂) : Measure (Vec d)) (closedBall 0 R)ᶜ = 0 :=
      hνb ((projIcc 0 b hb0 s : ℝ) - τ₂) ⟨by linarith [(projIcc 0 b hb0 s).2.1],
        by linarith [(projIcc 0 b hb0 s).2.2, hb.2]⟩
    exact ⟨(continuous_kernelInt_retract hφ hR hνdc hνdb).add
        (continuous_kernelInt_retract hρ hR hμdc hμdb),
      fun s ↦ ((lipschitzWith_kernelInt_retract hφ hR (hνdb s)).add
        (lipschitzWith_kernelInt_retract hρ hR (hμdb s))).weaken
        (Subtype.mk_le_mk.2 (by change (2 * R * (Lφ : ℝ) + kernelInfNorm φ) +
          (2 * R * (Lρ : ℝ) + kernelInfNorm ρ) ≤ Cφ + Cρ; dsimp only [Cφ, Cρ]; linarith)),
      fun s x ↦ (norm_add_le _ _).trans (add_le_add
        (norm_kernelInt_retract_le hφ.isWeightKernel hR (hνdb s) x)
        (norm_kernelInt_retract_le hρ.isWeightKernel hR (hμdb s) x)),
      fun s hs x hx ↦ by
        dsimp only [mkV]
        rw [caseTwoFollowerVel_apply, congrArg Subtype.val (projIcc_of_mem hb0 ⟨hs.1.le, hs.2.le⟩),
          radialRetract_eq_self (mem_closedBall_zero_iff.1 hx)]⟩
  obtain ⟨hv₁_c, hv₁_l, hv₁_b, hv₁_e⟩ := hVp μ₁ ν₁ g₁ hg₁ hsol₁.1 heq₁ hμ₁_c hμ₁_b hν₁_b
  obtain ⟨hv₂_c, hv₂_l, hv₂_b, hv₂_e⟩ := hVp μ₂ ν₂ g₂ hg₂ hsol₂.1 heq₂ hμ₂_c hμ₂_b hν₂_b
  exact pde_stability_step hτ₂ hb hR hA_nn hCφ_nn (mul_nonneg hCρ_nn hBl) hg₁ hg₂ hsol₁ hsol₂
    heq₁ heq₂ hν₁_b hν₂_b hv₁_c hv₁_l hv₁_b
    (fun s hs x hx ↦ (hv₁_e s hs x hx).trans (hv₁_eq s hs x hx))
    hv₂_c hv₂_l hv₂_b (fun s hs x hx ↦ (hv₂_e s hs x hx).trans (hv₂_eq s hs x hx)) hp1 hp_top
    (fun s hs x y ↦ by
      have hret : ‖radialRetract R x - radialRetract R y‖ ≤ ‖x - y‖ := by
        simpa [dist_eq_norm] using (lipschitzWith_one_radialRetract (E := Vec d) hR).dist_le_mul x y
      have hν1 := hν₁_b (s - τ₂) ⟨by linarith [hs.1], by linarith [hs.2, hb.2]⟩
      have hν2 := hν₂_b (s - τ₂) ⟨by linarith [hs.1], by linarith [hs.2, hb.2]⟩
      have hμ1 := hμ₁_b (s - τ₁) ⟨by linarith [hs.1], by linarith [hs.2, hb.2]⟩
      have hμ2 := hμ₂_b (s - τ₁) ⟨by linarith [hs.1], by linarith [hs.2, hb.2]⟩
      have h1 := (norm_integral_kernelInteraction_sub_le hφ (norm_radialRetract_le hR x)
        (z₂ := radialRetract R y) hν1 hν2).trans <|
        mul_le_mul (by dsimp only [Cφ]; linarith) (add_le_add hret (wDist_le_of_mono hp1 hν1 hν2))
          (add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg) hCφ_nn
      have h2 := (norm_integral_kernelInteraction_sub_le hρ (norm_radialRetract_le hR x)
        (z₂ := radialRetract R y) hμ1 hμ2).trans <|
        mul_le_mul (by dsimp only [Cρ]; linarith) (add_le_add hret (hμ_w1 s hs))
          (add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg) hCρ_nn
      dsimp only [mkV]; rw [congrArg Subtype.val (projIcc_of_mem hb0 hs), add_sub_add_comm]
      exact (norm_add_le _ _).trans <| (add_le_add h1 h2).trans_eq <| by
        change Cφ * (‖x - y‖ + wDist p (ν₁ (s - τ₂)) (ν₂ (s - τ₂))) + Cρ * (‖x - y‖ + B_lead) =
          (Cφ + Cρ) * ‖x - y‖ + (Cφ * wDist p (ν₁ (s - τ₂)) (ν₂ (s - τ₂)) + Cρ * B_lead)
        ring)

end FlowEngine

end Papers.arxiv_2508_08157
