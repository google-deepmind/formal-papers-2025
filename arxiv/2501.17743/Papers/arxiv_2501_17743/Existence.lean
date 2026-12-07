/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, "A note on the
   Cucker-Smale model with time delay and communication failures", arXiv:2501.17743v2,
   https://arxiv.org/abs/2501.17743, DOI: https://doi.org/10.1007/s40574-025-00495-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2501_17743.DistributedDelay
public import Papers.arxiv_2501_17743.PointwiseDelay

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun


/-!
# Delayed Cucker-Smale Systems Under Communication Failures: Global Existence

Global Carathéodory existence via the method of steps for the pointwise-delayed and
distributed-delayed second-order Cucker-Smale models when the delay has a positive lower bound
and the influence function is globally Lipschitz.

## Main declarations

* `Papers.arxiv_2501_17743.exists_isPointwiseDelaySol`,
  `Papers.arxiv_2501_17743.exists_isDistributedDelaySol`: global
  Carathéodory existence in Lean under standard Lean axioms when $0 < \tau_0 \le \tau(t) \le
  \bar\tau$
  (or $0 < \tau_0 \le \tau_1(t) < \tau_2(t) \le \bar\tau$) and $\psi$ is globally Lipschitz.

## Source correspondence

* `main.tex` (`arXiv:2501.17743v2`): Section 2 (`\label{timedelay}`,
  `\eqref{onoff}`, `\eqref{taubounded}`, `\eqref{weight}`, `\eqref{incond}`, line 127) and
  Section 4 (`\label{distributed}`, `\eqref{hkd}`, `\eqref{delay_distr}`, `\eqref{weightd}`,
  `\eqref{h(t)}`, `\eqref{inconddist}`).

## Formalization Notes

* As noted in `Papers.arxiv_2501_17743.Basic`, `\eqref{onoff}` in Section 2 (line 94) prints
  delayed position differences in place of the velocity differences used in Section 3 (line 291);
  `Papers.arxiv_2501_17743.exists_isPointwiseDelaySol` establishes global existence for the
  velocity-alignment
  system `Papers.arxiv_2501_17743.IsPointwiseDelaySol`.
-/

public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_17743

/-! ### Section 1: Radial clamping and method-of-steps Carathéodory existence -/

section MethodOfSteps

private lemma aestronglyMeasurable_agentState {N d : ℕ} {μ : Measure ℝ}
    {g : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hg : ∀ i, AEStronglyMeasurable (g i) μ) :
    AEStronglyMeasurable (fun t i ↦ g i t) μ := by
  have heq : (fun t i ↦ g i t) = fun t ↦ ∑ i : Fin N,
      ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i (g i t) := by
    ext t j; simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).continuous
      |>.comp_aestronglyMeasurable (hg i)

private noncomputable def radialClamp {d : ℕ} (R : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (max 1 (‖w‖ / R))⁻¹ • w

private lemma radialClamp_eq_of_norm_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ ≤ R) : radialClamp R w = w := by
  simp [radialClamp, max_eq_left ((div_le_one hR).mpr hw)]

private lemma norm_radialClamp_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    (w : EuclideanSpace ℝ (Fin d)) : ‖radialClamp R w‖ ≤ R := by
  rcases le_or_gt ‖w‖ R with hw | hw
  · rw [radialClamp_eq_of_norm_le hR hw]; exact hw
  · have hw_pos : 0 < ‖w‖ := hR.trans hw
    rw [radialClamp, max_eq_right ((one_le_div hR).mpr hw.le), norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by field_simp [hR.ne', hw_pos.ne'])

private lemma norm_radialClamp_sub_le_of_norm_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hle : ‖w₁‖ ≤ ‖w₂‖) :
    ‖radialClamp R w₁ - radialClamp R w₂‖ ≤ 2 * ‖w₁ - w₂‖ := by
  rcases le_or_gt ‖w₂‖ R with hw₂ | hw₂
  · rw [radialClamp_eq_of_norm_le hR (hle.trans hw₂), radialClamp_eq_of_norm_le hR hw₂]
    linarith [norm_nonneg (w₁ - w₂)]
  · set m₁ : ℝ := max 1 (‖w₁‖ / R)
    set m₂ : ℝ := max 1 (‖w₂‖ / R)
    have hm₁_ge1 : 1 ≤ m₁ := le_max_left _ _
    have hm₁_pos : 0 < m₁ := zero_lt_one.trans_le hm₁_ge1
    have hc₁_le1 : m₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm₁_ge1
    have hc₂_le_c₁ : m₂⁻¹ ≤ m₁⁻¹ :=
      inv_anti₀ hm₁_pos (max_le_max_left 1 (div_le_div_of_nonneg_right hle hR.le))
    have hc₂_mul : m₂⁻¹ * ‖w₂‖ = R := by
      rw [show m₂ = ‖w₂‖ / R from max_eq_right ((one_le_div hR).mpr hw₂.le)]
      have hw₂_pos : 0 < ‖w₂‖ := hR.trans hw₂; field_simp [hR.ne', hw₂_pos.ne']
    have hc₁_mul_le : m₁⁻¹ * ‖w₁‖ ≤ R :=
      (inv_mul_le_iff₀ hm₁_pos).mpr ((div_le_iff₀ hR).mp (le_max_right 1 (‖w₁‖ / R)))
    have hsplit : radialClamp R w₁ - radialClamp R w₂ =
        m₁⁻¹ • (w₁ - w₂) + (m₁⁻¹ - m₂⁻¹) • w₂ := by
      simp only [radialClamp, m₁, m₂, smul_sub, sub_smul]; abel
    have hnorm_diff : ‖w₂‖ - ‖w₁‖ ≤ ‖w₁ - w₂‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le w₂ w₁
    calc ‖radialClamp R w₁ - radialClamp R w₂‖
      _ ≤ ‖m₁⁻¹ • (w₁ - w₂)‖ + ‖(m₁⁻¹ - m₂⁻¹) • w₂‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = m₁⁻¹ * ‖w₁ - w₂‖ + (m₁⁻¹ - m₂⁻¹) * ‖w₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm₁_pos.le),
            Real.norm_of_nonneg (sub_nonneg.mpr hc₂_le_c₁)]
      _ ≤ 1 * ‖w₁ - w₂‖ + m₁⁻¹ * (‖w₂‖ - ‖w₁‖) :=
          add_le_add (mul_le_mul_of_nonneg_right hc₁_le1 (norm_nonneg _))
            (by nlinarith [hc₂_mul, hc₁_mul_le])
      _ ≤ 1 * ‖w₁ - w₂‖ + 1 * ‖w₁ - w₂‖ :=
          add_le_add le_rfl ((mul_le_of_le_one_left (sub_nonneg.mpr hle) hc₁_le1).trans
            (by linarith))
      _ = 2 * ‖w₁ - w₂‖ := by ring

private lemma norm_radialClamp_sub_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    ‖radialClamp R w₁ - radialClamp R w₂‖ ≤ 2 * ‖w₁ - w₂‖ := by
  rcases le_total ‖w₁‖ ‖w₂‖ with h | h
  · exact norm_radialClamp_sub_le_of_norm_le hR h
  · rw [norm_sub_rev, norm_sub_rev w₁ w₂]; exact norm_radialClamp_sub_le_of_norm_le hR h

private lemma inner_sub_radialClamp_nonpos {d : ℕ} {B R : ℝ} (hR : 0 < R) (hBR : B ≤ R)
    {z w : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ ≤ B) (hw : B ≤ ‖w‖) :
    ⟪z - radialClamp R w, w⟫_ℝ ≤ 0 := by
  have hzw : ⟪z, w⟫_ℝ ≤ B * ‖w‖ :=
    (real_inner_le_norm z w).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg w))
  rcases le_or_gt ‖w‖ R with hwR | hwR
  · rw [radialClamp_eq_of_norm_le hR hwR, inner_sub_left, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg w]
  · have hw_pos : 0 < ‖w‖ := hR.trans hwR
    rw [radialClamp, max_eq_right ((one_le_div hR).mpr hwR.le), inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq,
      show (‖w‖ / R)⁻¹ * ‖w‖ ^ 2 = R * ‖w‖ by field_simp [hR.ne', hw_pos.ne']]
    nlinarith [norm_nonneg w]

private lemma norm_pairCoupling_clamp_sub_le {N d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ≥0}
    (hψ_bdd : Bornology.IsBounded (Set.range ψ)) (hψ_lip : LipschitzWith Lψ ψ) {B : ℝ} (hB : 0 ≤ B)
    {x₁ x₂ v₁ v₂ : Fin N → EuclideanSpace ℝ (Fin d)} (i : Fin N)
    {xp vp : EuclideanSpace ℝ (Fin d)} (hvp : ‖vp‖ ≤ B) :
    ‖ψ ‖x₁ i - xp‖ • (vp - radialClamp (B + 1) (v₁ i)) -
        ψ ‖x₂ i - xp‖ • (vp - radialClamp (B + 1) (v₂ i))‖ ≤
      (2 * (Lψ : ℝ) * (B + 1) + 2 * influenceSup ψ) * max ‖x₁ - x₂‖ ‖v₁ - v₂‖ := by
  set R : ℝ := B + 1
  have hR : 0 < R := by dsimp only [R]; linarith
  set w₁ := radialClamp R (v₁ i); set w₂ := radialClamp R (v₂ i)
  set M : ℝ := max ‖x₁ - x₂‖ ‖v₁ - v₂‖
  have hsplit : ψ ‖x₁ i - xp‖ • (vp - w₁) - ψ ‖x₂ i - xp‖ • (vp - w₂) =
      (ψ ‖x₁ i - xp‖ - ψ ‖x₂ i - xp‖) • (vp - w₁) + ψ ‖x₂ i - xp‖ • (w₂ - w₁) := by
    simp only [smul_sub, sub_smul]; abel
  have hψ_diff : |ψ ‖x₁ i - xp‖ - ψ ‖x₂ i - xp‖| ≤ (Lψ : ℝ) * M := by
    have h1 := hψ_lip.dist_le_mul ‖x₁ i - xp‖ ‖x₂ i - xp‖
    rw [Real.dist_eq, Real.dist_eq] at h1
    have h2 : |‖x₁ i - xp‖ - ‖x₂ i - xp‖| ≤ M :=
      ((abs_norm_sub_norm_le _ _).trans_eq
        (congrArg norm (sub_sub_sub_cancel_right (x₁ i) (x₂ i) xp))).trans
        ((norm_le_pi_norm (x₁ - x₂) i).trans (le_max_left _ _))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 Lψ.coe_nonneg)
  have hvpw₁ : ‖vp - w₁‖ ≤ 2 * R :=
    (norm_sub_le vp w₁).trans (by linarith [norm_radialClamp_le hR (v₁ i)])
  have hw_diff : ‖w₂ - w₁‖ ≤ 2 * M := by
    rw [norm_sub_rev]
    exact (norm_radialClamp_sub_le hR (v₁ i) (v₂ i)).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (v₁ - v₂) i).trans (le_max_right _ _))
        (by norm_num))
  calc ‖ψ ‖x₁ i - xp‖ • (vp - w₁) - ψ ‖x₂ i - xp‖ • (vp - w₂)‖
    _ ≤ ‖(ψ ‖x₁ i - xp‖ - ψ ‖x₂ i - xp‖) • (vp - w₁)‖ + ‖ψ ‖x₂ i - xp‖ • (w₂ - w₁)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ = |ψ ‖x₁ i - xp‖ - ψ ‖x₂ i - xp‖| * ‖vp - w₁‖ + |ψ ‖x₂ i - xp‖| * ‖w₂ - w₁‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ((Lψ : ℝ) * M) * (2 * R) + influenceSup ψ * (2 * M) :=
        add_le_add
          (mul_le_mul hψ_diff hvpw₁ (norm_nonneg _)
            (mul_nonneg Lψ.coe_nonneg (le_max_of_le_left (norm_nonneg _))))
          (mul_le_mul (abs_le_influenceSup hψ_bdd _) hw_diff (norm_nonneg _)
            (influenceSup_nonneg ψ))
    _ = (2 * (Lψ : ℝ) * R + 2 * influenceSup ψ) * M := by ring

private lemma norm_le_of_eq_add_intervalIntegral_inner_nonpos {d : ℕ} {a b B : ℝ}
    (hab : a ≤ b) (hB : 0 ≤ B) {v g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : IntegrableOn g (Icc a b))
    (hv_eq : ∀ t ∈ Icc a b, v t = v a + ∫ s in a..t, g s) (hva : ‖v a‖ ≤ B)
    (hdissip : ∀ s ∈ Icc a b, B ≤ ‖v s‖ → ⟪g s, v s⟫_ℝ ≤ 0) :
    ∀ t ∈ Icc a b, ‖v t‖ ≤ B := by
  obtain ⟨hv_ac, hv_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab hg).mpr
      hv_eq
  have hv_cont : ContinuousOn v (Icc a b) := by
    simpa only [uIcc_of_le hab] using hv_ac.continuousOn
  intro t₂ ht₂; by_contra hgt; push Not at hgt
  let S : Set ℝ := Icc a t₂ ∩ (fun s ↦ ‖v s‖) ⁻¹' Iic B
  have hS_bdd : BddAbove S := ⟨t₂, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    ((hv_cont.mono (Icc_subset_Icc_right ht₂.2)).norm).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  let t₁ : ℝ := sSup S
  obtain ⟨⟨hat₁, ht₁t₂⟩, hvt₁_le⟩ : t₁ ∈ S :=
    hS_closed.csSup_mem ⟨a, ⟨le_rfl, ht₂.1⟩, hva⟩ hS_bdd
  change ‖v t₁‖ ≤ B at hvt₁_le
  have ht₁_lt : t₁ < t₂ := ht₁t₂.lt_of_ne fun heq ↦ by rw [heq] at hvt₁_le; linarith
  have hB_le_on : ∀ s ∈ Icc t₁ t₂, B ≤ ‖v s‖ := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · by_contra hltB; push Not at hltB
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp
        (((hv_cont.mono (Icc_subset_Icc_right ht₂.2)).norm) t₁ ⟨hat₁, ht₁t₂⟩)
        (B - ‖v t₁‖) (by linarith)
      let r₀ : ℝ := min t₂ (t₁ + δ / 2)
      have hr₀_gt : t₁ < r₀ := lt_min ht₁_lt (by linarith)
      have hr₀_mem : r₀ ∈ Icc a t₂ := ⟨hat₁.trans hr₀_gt.le, min_le_left _ _⟩
      have hval := hclose hr₀_mem (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [min_le_right t₂ (t₁ + δ / 2)])
      rw [Real.dist_eq] at hval
      have hr₀_norm : ‖v r₀‖ ≤ B := by linarith [(abs_lt.mp hval).2]
      have hr₀_le : r₀ ≤ t₁ := le_csSup hS_bdd ⟨hr₀_mem, hr₀_norm⟩
      linarith
    · by_contra hltB; push Not at hltB
      have hs_le : s ≤ t₁ := le_csSup hS_bdd ⟨⟨hat₁.trans hs.1, hs.2⟩, hltB.le⟩
      linarith
  have hsub_12 : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc hat₁ ht₂.2
  have hv_ac_12 : AbsolutelyContinuousOnInterval v t₁ t₂ :=
    hv_ac.mono (by rw [uIcc_of_le ht₁t₂, uIcc_of_le hab]; exact hsub_12)
  let q : ℝ → ℝ := fun r ↦ ‖v r‖ ^ 2
  have hq_ac : AbsolutelyContinuousOnInterval q t₁ t₂ :=
    hv_ac_12.comp_of_contDiffAt fun _ _ ↦ (contDiff_norm_sq ℝ).contDiffAt
  have hq_eq_inner : q = fun r ↦ ⟪v r, v r⟫_ℝ :=
    funext fun r ↦ (real_inner_self_eq_norm_sq (v r)).symm
  have hdq_nonpos : ∀ᵐ s ∂volume.restrict (Icc t₁ t₂), deriv q s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv_deriv] with s hs hst
    have hsb : s ∈ Icc a b := hsub_12 hst
    have hdq : HasDerivAt q (2 * ⟪g s, v s⟫_ℝ) s := by
      refine (hq_eq_inner ▸ (hs hsb).inner ℝ (hs hsb)).congr_deriv ?_
      rw [real_inner_comm (v s) (g s), two_mul]
    rw [hdq.deriv]
    linarith [hdissip s hsb (hB_le_on s hst)]
  have hdiff_nonpos : q t₂ - q t₁ ≤ 0 := by
    rw [← hq_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := t₁) (b := t₂)]
    exact intervalIntegral.integral_mono_ae_restrict ht₁t₂ hq_ac.intervalIntegrable_deriv
      intervalIntegrable_const hdq_nonpos
  have hsq_lt : B ^ 2 < ‖v t₂‖ ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_nonneg hB, abs_of_nonneg (norm_nonneg _)])
  have hsq_le : ‖v t₁‖ ^ 2 ≤ B ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hB])
  dsimp only [q] at hdiff_nonpos; linarith

private noncomputable def stepClampField {N d : ℕ}
    (acc : (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) → (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) →
      (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (R : ℝ)
    (prev : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (y : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :
    (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) :=
  (fun i ↦ radialClamp R (y.2 i),
    fun i ↦ acc (fun j s ↦ (prev s).1 j) (fun j s ↦ (prev s).2 j)
      y.1 (fun k ↦ radialClamp R (y.2 k)) i t)

private abbrev StepHistValid {N d : ℕ} (τ₀ τ_bar : ℝ)
    (v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (traj : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, ContinuousOn (fun t ↦ (traj t).1 i) (Icc (-τ_bar) ((k : ℝ) * τ₀))) ∧
    (∀ i, ContinuousOn (fun t ↦ (traj t).2 i) (Icc (-τ_bar) ((k : ℝ) * τ₀))) ∧
    (∀ i, ∀ s ∈ Icc (-τ_bar) ((k : ℝ) * τ₀), ‖(traj s).2 i‖ ≤ initVelSup v₀ τ_bar)

private abbrev StepOpSpec {N d : ℕ} (τ₀ τ_bar L_acc M₀ : ℝ)
    (v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (acc : (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) → (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) →
      (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < τ₀ ∧ 0 ≤ τ_bar ∧ 0 ≤ M₀ ∧
    (∀ a ≥ 0, ∀ xp₁ vp₁ xp₂ vp₂ : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      (∀ j, ∀ s ∈ Icc (-τ_bar) a, xp₁ j s = xp₂ j s ∧ vp₁ j s = vp₂ j s) →
      ∀ (xc vc : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N), ∀ t ∈ Icc a (a + τ₀),
        acc xp₁ vp₁ xc vc i t = acc xp₂ vp₂ xc vc i t) ∧
    (∀ a ≥ 0, ∀ xp vp : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      (∀ j, ContinuousOn (xp j) (Icc (-τ_bar) a)) → (∀ j, ContinuousOn (vp j) (Icc (-τ_bar) a)) →
      ∀ (xc vc : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N),
        AEStronglyMeasurable (fun t ↦ acc xp vp xc vc i t) (volume.restrict (Icc a (a + τ₀)))) ∧
    (∀ a ≥ 0, ∀ xp vp : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      (∀ j, ContinuousOn (xp j) (Icc (-τ_bar) a)) → (∀ j, ContinuousOn (vp j) (Icc (-τ_bar) a)) →
      (∀ j, ∀ s ∈ Icc (-τ_bar) a, ‖vp j s‖ ≤ initVelSup v₀ τ_bar) →
      ∀ i, ∀ᵐ t ∂volume.restrict (Icc a (a + τ₀)), ‖acc xp vp 0 0 i t‖ ≤ M₀) ∧
    (∀ a ≥ 0, ∀ xp vp : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      (∀ j, ContinuousOn (xp j) (Icc (-τ_bar) a)) → (∀ j, ContinuousOn (vp j) (Icc (-τ_bar) a)) →
      (∀ j, ∀ s ∈ Icc (-τ_bar) a, ‖vp j s‖ ≤ initVelSup v₀ τ_bar) →
      ∀ i, ∀ᵐ t ∂volume.restrict (Icc a (a + τ₀)),
        ∀ x₁ x₂ v₁ v₂ : Fin N → EuclideanSpace ℝ (Fin d),
          ‖acc xp vp x₁ (fun k ↦ radialClamp (initVelSup v₀ τ_bar + 1) (v₁ k)) i t -
            acc xp vp x₂ (fun k ↦ radialClamp (initVelSup v₀ τ_bar + 1) (v₂ k)) i t‖ ≤
            L_acc * max ‖x₁ - x₂‖ ‖v₁ - v₂‖) ∧
    (∀ a ≥ 0, ∀ xp vp : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      (∀ j, ContinuousOn (xp j) (Icc (-τ_bar) a)) → (∀ j, ContinuousOn (vp j) (Icc (-τ_bar) a)) →
      (∀ j, ∀ s ∈ Icc (-τ_bar) a, ‖vp j s‖ ≤ initVelSup v₀ τ_bar) →
      ∀ (xc vc : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N),
        ∀ t ∈ Icc a (a + τ₀), initVelSup v₀ τ_bar ≤ ‖vc i‖ →
          ⟪acc xp vp xc (fun k ↦ radialClamp (initVelSup v₀ τ_bar + 1) (vc k)) i t, vc i⟫_ℝ ≤ 0)

private lemma isCaratheodoryLipschitzOn_stepClampField {N d : ℕ}
    {τ₀ τ_bar L_acc M₀ : ℝ} {v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {acc : (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) → (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) →
      (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hspec : StepOpSpec τ₀ τ_bar L_acc M₀ v₀ acc)
    {k : ℕ} {prev : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))}
    (hp : StepHistValid τ₀ τ_bar v₀ k prev) :
    ODE.IsCaratheodoryLipschitzOn (stepClampField acc (initVelSup v₀ τ_bar + 1) prev)
      ((k : ℝ) * τ₀) (((k + 1 : ℕ) : ℝ) * τ₀) (fun _ ↦ max 2 L_acc) := by
  rcases hspec with ⟨hτ₀, _, hM₀, _, hacc_meas, hacc_zero_bdd, hacc_lip, _⟩
  rcases hp with ⟨hxp, hvp, hbp⟩
  set a : ℝ := (k : ℝ) * τ₀
  set R : ℝ := initVelSup v₀ τ_bar + 1
  have hR : 0 < R := by dsimp only [R]; linarith [initVelSup_nonneg v₀ τ_bar]
  set L_step : ℝ := max 2 L_acc
  have hL_step : 0 ≤ L_step := le_max_of_le_left (by norm_num)
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hτ₀.le
  have hb_eq : ((k + 1 : ℕ) : ℝ) * τ₀ = a + τ₀ := by dsimp only [a]; push_cast; ring
  rw [hb_eq, ODE.isCaratheodoryLipschitzOn_iff]
  have hmeas_all : ∀ y, AEStronglyMeasurable (fun t ↦ stepClampField acc R prev t y)
      (volume.restrict (Icc a (a + τ₀))) := fun y ↦
    aestronglyMeasurable_const.prodMk
      (aestronglyMeasurable_agentState fun i ↦ hacc_meas a ha _ _ hxp hvp y.1 _ i)
  have hzero_clamp :
      (fun m : Fin N ↦ radialClamp R ((0 : Fin N → EuclideanSpace ℝ (Fin d)) m)) = 0 := by
    ext m; simp [radialClamp]
  have hint_zero : IntegrableOn (fun t ↦ stepClampField acc R prev t 0) (Icc a (a + τ₀)) := by
    refine (integrableOn_const (C := max R M₀) (hs := isCompact_Icc.measure_lt_top.ne)
      (hC := by simp)).mono' (hmeas_all 0) ?_
    filter_upwards [eventually_all.mpr fun i ↦ hacc_zero_bdd a ha _ _ hxp hvp hbp i] with t ht
    rw [Prod.norm_def]; refine max_le ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (hR.le.trans (le_max_left R M₀))).mpr fun i ↦ ?_
      simp only [stepClampField, Prod.snd_zero, Pi.zero_apply, radialClamp, norm_zero, zero_div,
        max_eq_left zero_le_one, inv_one, one_smul]
      exact hR.le.trans (le_max_left R M₀)
    · refine (pi_norm_le_iff_of_nonneg (hM₀.trans (le_max_right R M₀))).mpr fun i ↦ ?_
      dsimp only [stepClampField]; rw [Prod.fst_zero, Prod.snd_zero, hzero_clamp]
      exact (ht i).trans (le_max_right R M₀)
  have hae_lip : ∀ᵐ t ∂volume.restrict (Icc a (a + τ₀)), ∀ y₁ y₂,
      ‖stepClampField acc R prev t y₁ - stepClampField acc R prev t y₂‖ ≤
        L_step * ‖y₁ - y₂‖ := by
    filter_upwards [eventually_all.mpr fun i ↦ hacc_lip a ha _ _ hxp hvp hbp i] with t ht y₁ y₂
    rw [Prod.norm_def]; refine max_le ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL_step (norm_nonneg _))).mpr fun i ↦ ?_
      calc ‖radialClamp R (y₁.2 i) - radialClamp R (y₂.2 i)‖
        _ ≤ 2 * ‖y₁.2 i - y₂.2 i‖ := norm_radialClamp_sub_le hR _ _
        _ ≤ 2 * ‖y₁.2 - y₂.2‖ :=
            mul_le_mul_of_nonneg_left (norm_le_pi_norm (y₁.2 - y₂.2) i) (by norm_num)
        _ ≤ L_step * ‖y₁ - y₂‖ :=
            mul_le_mul (le_max_left 2 L_acc) (norm_snd_le (y₁ - y₂)) (norm_nonneg _) hL_step
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL_step (norm_nonneg _))).mpr fun i ↦ ?_
      exact (ht i y₁.1 y₂.1 y₁.2 y₂.2).trans
        (mul_le_mul (le_max_right 2 L_acc)
          (max_le (norm_fst_le (y₁ - y₂)) (norm_snd_le (y₁ - y₂)))
          (le_max_of_le_left (norm_nonneg _)) hL_step)
  exact ⟨by linarith, integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (hC := by simp),
    Eventually.of_forall fun _ ↦ hL_step, hmeas_all, hint_zero, hae_lip⟩

private noncomputable def stepNextFun {N d : ℕ}
    {τ₀ τ_bar L_acc M₀ : ℝ} {v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {acc : (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) → (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) →
      (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hspec : StepOpSpec τ₀ τ_bar L_acc M₀ v₀ acc)
    {m : ℕ} {prev : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))}
    (hp : StepHistValid τ₀ τ_bar v₀ m prev) (t : ℝ) :
    (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) :=
  if t ≤ (m : ℝ) * τ₀ then prev t
  else (isCaratheodoryLipschitzOn_stepClampField hspec hp).forwardSol (prev ((m : ℝ) * τ₀)) t

private lemma stepNextFun_eq_prev {N d : ℕ}
    {τ₀ τ_bar L_acc M₀ : ℝ} {v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {acc : (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) → (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) →
      (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hspec : StepOpSpec τ₀ τ_bar L_acc M₀ v₀ acc)
    {m : ℕ} {prev : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))}
    (hp : StepHistValid τ₀ τ_bar v₀ m prev) {t : ℝ} (ht : t ≤ (m : ℝ) * τ₀) :
    stepNextFun hspec hp t = prev t := by
  dsimp only [stepNextFun]; split_ifs; rfl

private lemma stepNextFun_eq_sol {N d : ℕ}
    {τ₀ τ_bar L_acc M₀ : ℝ} {v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {acc : (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) → (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) →
      (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hspec : StepOpSpec τ₀ τ_bar L_acc M₀ v₀ acc)
    {m : ℕ} {prev : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))}
    (hp : StepHistValid τ₀ τ_bar v₀ m prev) {t : ℝ}
    (ht : t ∈ Icc ((m : ℝ) * τ₀) (((m + 1 : ℕ) : ℝ) * τ₀)) :
    stepNextFun hspec hp t =
      (isCaratheodoryLipschitzOn_stepClampField hspec hp).forwardSol (prev ((m : ℝ) * τ₀)) t := by
  dsimp only [stepNextFun]; split_ifs with hle
  · obtain rfl : t = (m : ℝ) * τ₀ := le_antisymm hle ht.1
    exact ((isCaratheodoryLipschitzOn_stepClampField hspec hp).forwardSol_initial _).symm
  · rfl

private lemma stepHistValid_stepNextFun {N d : ℕ}
    {τ₀ τ_bar L_acc M₀ : ℝ} {v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {acc : (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) → (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) →
      (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hspec : StepOpSpec τ₀ τ_bar L_acc M₀ v₀ acc)
    {m : ℕ} {prev : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))}
    (hp : StepHistValid τ₀ τ_bar v₀ m prev) :
    StepHistValid τ₀ τ_bar v₀ (m + 1) (stepNextFun hspec hp) := by
  have hτ₀ := hspec.1
  have hτ_bar := hspec.2.1
  set a : ℝ := (m : ℝ) * τ₀
  set b : ℝ := ((m + 1 : ℕ) : ℝ) * τ₀
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg m) hτ₀.le
  have hb_eq : b = a + τ₀ := by dsimp only [a, b]; push_cast; ring
  have hab : a ≤ b := by linarith
  let B : ℝ := initVelSup v₀ τ_bar
  have hB : 0 ≤ B := initVelSup_nonneg v₀ τ_bar
  let p₁ (i : Fin N) :
      ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) →L[ℝ]
        EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let p₂ (i : Fin N) :
      ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) →L[ℝ]
        EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let hf := isCaratheodoryLipschitzOn_stepClampField hspec hp
  let sol := hf.forwardSol (prev a)
  have hsol_a : sol a = prev a := hf.forwardSol_initial (prev a)
  have hsol_cont : ContinuousOn sol (Icc a b) := hf.continuousOn_forwardSol (prev a)
  have hf_int := hf.integrableOn_comp hsol_cont
  have hsol_bound : ∀ i, ∀ t ∈ Icc a b, ‖(sol t).2 i‖ ≤ B := fun i ↦ by
    refine norm_le_of_eq_add_intervalIntegral_inner_nonpos hab hB
      ((p₂ i).integrable_comp hf_int) (fun t ht ↦ ?_)
      (by rw [hsol_a]; exact hp.2.2 i a ⟨by linarith, le_rfl⟩) (fun s hs hBs ↦
        hspec.2.2.2.2.2.2.2 a ha _ _ hp.1 hp.2.1 hp.2.2 (sol s).1 (sol s).2 i s (hb_eq ▸ hs) hBs)
    have hint_at := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hf_int.mono_set (Icc_subset_Icc_right ht.2))
    have h1 := congrArg (p₂ i) (hf.forwardSol_eq_add_intervalIntegral (prev a) t ht)
    rw [map_add, ← (p₂ i).intervalIntegral_comp_comm hint_at] at h1
    change (sol t).2 i = (prev a).2 i +
      ∫ s in a..t, (stepClampField acc (initVelSup v₀ τ_bar + 1) prev s (sol s)).2 i at h1
    rwa [← hsol_a] at h1
  have hunion : Icc (-τ_bar) a ∪ Icc a b = Icc (-τ_bar) b :=
    Icc_union_Icc_eq_Icc (by linarith) hab
  have hcont_proj : ∀ (proj :
      ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) →L[ℝ]
        EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun s ↦ proj (prev s)) (Icc (-τ_bar) a) →
      ContinuousOn (fun t ↦ proj (stepNextFun hspec hp t)) (Icc (-τ_bar) b) := fun proj hp_c ↦ by
    rw [← hunion]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
      ⟨hp_c.congr fun s hs ↦ congrArg proj (stepNextFun_eq_prev hspec hp hs.2),
        (proj.continuous.comp_continuousOn hsol_cont).congr
          fun s hs ↦ congrArg proj (stepNextFun_eq_sol hspec hp hs)⟩
  refine ⟨fun i ↦ hcont_proj (p₁ i) (hp.1 i), fun i ↦ hcont_proj (p₂ i) (hp.2.1 i),
    fun i s hs ↦ ?_⟩
  rcases le_or_gt s a with hsa | has
  · rw [stepNextFun_eq_prev hspec hp hsa]; exact hp.2.2 i s ⟨hs.1, hsa⟩
  · rw [stepNextFun_eq_sol hspec hp ⟨has.le, hs.2⟩]
    exact hsol_bound i s ⟨has.le, hs.2⟩

private lemma exists_delay_integral_sol_of_stepOp {N d : ℕ}
    {τ₀ τ_bar L_acc M₀ : ℝ} {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
    {acc : (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) → (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) →
      (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hspec : StepOpSpec τ₀ τ_bar L_acc M₀ v₀ acc) :
    ∃ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      (∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
        (∀ i, ContinuousOn (x i) (Ici 0) ∧ ContinuousOn (v i) (Ici 0)) ∧
        (∀ i, ∀ t ≥ 0, x i t = x i 0 + ∫ s in (0 : ℝ)..t, v i s) ∧
        (∀ i, ∀ t ≥ 0, v i t = v i 0 + ∫ s in (0 : ℝ)..t,
          acc x v (fun k ↦ x k s) (fun k ↦ v k s) i s) := by
  have hτ₀ := hspec.1
  have hτ_bar := hspec.2.1
  let B : ℝ := initVelSup v₀ τ_bar
  let R : ℝ := B + 1
  have hR : 0 < R := by dsimp only [R, B]; linarith [initVelSup_nonneg v₀ τ_bar]
  have hBR : B ≤ R := by dsimp only [R]; linarith
  let p₁ (i : Fin N) :
      ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) →L[ℝ]
        EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let p₂ (i : Fin N) :
      ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) →L[ℝ]
        EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let StepBox (k : ℕ) :=
    { traj : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) //
      StepHistValid τ₀ τ_bar v₀ k traj }
  let step : ∀ k : ℕ, StepBox k := fun k ↦ Nat.rec (motive := StepBox)
    ⟨fun t ↦ (fun i ↦ x₀ i t, fun i ↦ v₀ i t), by
      simp only [StepHistValid, Nat.cast_zero, zero_mul]
      exact ⟨hx₀, hv₀, fun i s hs ↦ norm_le_initVelSup_mem hv₀ hs⟩⟩
    (fun _ ih ↦ ⟨stepNextFun hspec ih.2, stepHistValid_stepNextFun hspec ih.2⟩) k
  have hstep_agree : ∀ {j m : ℕ}, j ≤ m → ∀ {t : ℝ}, t ≤ (j : ℝ) * τ₀ →
      (step j).1 t = (step m).1 t := by
    intro j m hjm; induction hjm with
    | refl => intro _ _; rfl
    | @step l hjl ih =>
      intro t ht
      have htl : t ≤ (l : ℝ) * τ₀ :=
        ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjl) hτ₀.le)
      exact (ih ht).trans (stepNextFun_eq_prev hspec (step l).2 htl).symm
  let globalTraj : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun t ↦ if t ≤ 0 then (step 0).1 t else (step (⌊t / τ₀⌋₊ + 1)).1 t
  have hglobal_eq_step : ∀ (m : ℕ) {t : ℝ}, t ≤ (m : ℝ) * τ₀ →
      globalTraj t = (step m).1 t := by
    intro m t htm; dsimp only [globalTraj]; split_ifs with ht0
    · exact hstep_agree (Nat.zero_le m) (by simpa using ht0)
    · set k : ℕ := ⌊t / τ₀⌋₊ + 1
      have htk : t ≤ (k : ℝ) * τ₀ :=
        ((div_lt_iff₀ hτ₀).mp (by dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _)).le
      rcases le_total k m with hkm | hmk
      · exact hstep_agree hkm htk
      · exact (hstep_agree hmk htm).symm
  let x : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun i t ↦ (globalTraj t).1 i
  let v : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun i t ↦ (globalTraj t).2 i
  have hcont_proj : ∀ (proj :
      ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) →
        EuclideanSpace ℝ (Fin d)),
      (∀ m : ℕ, ContinuousOn (fun s ↦ proj ((step m).1 s)) (Icc (-τ_bar) ((m : ℝ) * τ₀))) →
      ContinuousOn (fun t ↦ proj (globalTraj t)) (Ici 0) := fun proj hcp t (ht : 0 ≤ t) ↦ by
    set m : ℕ := ⌊t / τ₀⌋₊ + 1
    have htm : t < (m : ℝ) * τ₀ :=
      (div_lt_iff₀ hτ₀).mp (by dsimp only [m]; push_cast; exact Nat.lt_floor_add_one (t / τ₀))
    have hc : ContinuousOn (fun s ↦ proj (globalTraj s)) (Icc 0 ((m : ℝ) * τ₀)) :=
      ((hcp m).mono (Icc_subset_Icc_left (neg_nonpos.mpr hτ_bar))).congr
        fun s hs ↦ congrArg proj (hglobal_eq_step m hs.2)
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exact (hc 0 ⟨le_rfl, htm.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE htm)
    · exact (hc t ⟨ht, htm.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hpos htm))
  have hcont_Ici : ∀ i, ContinuousOn (x i) (Ici 0) ∧ ContinuousOn (v i) (Ici 0) := fun i ↦
    ⟨hcont_proj (fun z ↦ z.1 i) (fun m ↦ (step m).2.1 i),
      hcont_proj (fun z ↦ z.2 i) (fun m ↦ (step m).2.2.1 i)⟩
  let globalRHS : Fin N → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun i s ↦ acc x v (fun k ↦ x k s) (fun k ↦ v k s) i s
  have hstep_int_eq : ∀ m : ℕ,
      (∀ i, IntegrableOn (globalRHS i) (Icc 0 ((m : ℝ) * τ₀))) ∧
      (∀ i, ∀ t ∈ Icc 0 ((m : ℝ) * τ₀),
        x i t = x i 0 + (∫ s in (0 : ℝ)..t, v i s) ∧
        v i t = v i 0 + ∫ s in (0 : ℝ)..t, globalRHS i s) := by
    intro m; induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      refine ⟨fun i ↦ by simp [IntegrableOn, Icc_self], fun i t ht ↦ ?_⟩
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1; simp
    | succ m ih =>
      set a : ℝ := (m : ℝ) * τ₀
      set b : ℝ := ((m + 1 : ℕ) : ℝ) * τ₀
      have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg m) hτ₀.le
      have hb_eq : b = a + τ₀ := by dsimp only [a, b]; push_cast; ring
      have hab : a ≤ b := by linarith
      let hf := isCaratheodoryLipschitzOn_stepClampField hspec (step m).2
      let sol := hf.forwardSol ((step m).1 a)
      have hsol_on : ∀ s ∈ Icc a b, globalTraj s = sol s := fun s hs ↦
        (hglobal_eq_step (m + 1) hs.2).trans (stepNextFun_eq_sol hspec (step m).2 hs)
      have hv_le_B : ∀ k, ∀ s ∈ Icc a b, ‖v k s‖ ≤ B := fun k s hs ↦ by
        rw [show v k s = ((step (m + 1)).1 s).2 k from
          congrArg (fun z ↦ z.2 k) (hglobal_eq_step (m + 1) hs.2)]
        exact (step (m + 1)).2.2.2 k s ⟨by linarith [hs.1], hs.2⟩
      have hrhs_ab : ∀ i, ∀ s ∈ Icc a b,
          globalRHS i s = (stepClampField acc R (step m).1 s (sol s)).2 i := fun i s hs ↦ by
        have hgs := hsol_on s hs
        have hxc : (fun k ↦ x k s) = (sol s).1 := funext fun k ↦ congrArg (fun z ↦ z.1 k) hgs
        have hvc : (fun k ↦ radialClamp R ((sol s).2 k)) = fun k ↦ v k s := funext fun k ↦ by
          rw [← show v k s = (sol s).2 k from congrArg (fun z ↦ z.2 k) hgs]
          exact radialClamp_eq_of_norm_le hR ((hv_le_B k s hs).trans hBR)
        dsimp only [globalRHS, stepClampField]; rw [hxc, hvc]
        exact hspec.2.2.2.1 a ha _ _ _ _ (fun j r hr ↦
          ⟨congrArg (fun z ↦ z.1 j) (hglobal_eq_step m hr.2),
            congrArg (fun z ↦ z.2 j) (hglobal_eq_step m hr.2)⟩) _ _ i s (hb_eq ▸ hs)
      have hf_int := hf.integrableOn_comp (hf.continuousOn_forwardSol ((step m).1 a))
      have hint_ab : ∀ i, IntegrableOn (globalRHS i) (Icc a b) := fun i ↦ by
        have hp_int : IntegrableOn
            (fun s ↦ (stepClampField acc R (step m).1 s (sol s)).2 i) (Icc a b) :=
          (p₂ i).integrable_comp hf_int
        exact hp_int.congr_fun (fun s hs ↦ (hrhs_ab i s hs).symm) measurableSet_Icc
      refine ⟨fun i ↦ Icc_union_Icc_eq_Icc ha hab ▸ (ih.1 i).union (hint_ab i), fun i t ht ↦ ?_⟩
      rcases le_or_gt t a with hta | hat
      · exact ih.2 i t ⟨ht.1, hta⟩
      · obtain ⟨hxa, hva⟩ := ih.2 i a ⟨ha, le_rfl⟩
        have htab : t ∈ Icc a b := ⟨hat.le, ht.2⟩
        have hint_sol := (intervalIntegrable_iff_integrableOn_Icc_of_le hat.le).mpr
          (hf_int.mono_set (Icc_subset_Icc_right ht.2))
        have hsol_t := hf.forwardSol_eq_add_intervalIntegral ((step m).1 a) t htab
        have hx_at : x i t = x i a + ∫ s in a..t, v i s := by
          have h1 := congrArg (p₁ i) hsol_t
          rw [map_add, ← (p₁ i).intervalIntegral_comp_comm hint_sol] at h1
          rw [show x i t = (sol t).1 i from congrArg (fun z ↦ z.1 i) (hsol_on t htab),
            show x i a = ((step m).1 a).1 i from
              congrArg (fun z ↦ z.1 i) (hglobal_eq_step m le_rfl)]
          refine (show (sol t).1 i = ((step m).1 a).1 i +
              ∫ s in a..t, radialClamp R ((sol s).2 i) from h1).trans (congrArg _ ?_)
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hat.le] at hs
          have hsb : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
          rw [← show v i s = (sol s).2 i from congrArg (fun z ↦ z.2 i) (hsol_on s hsb),
            radialClamp_eq_of_norm_le hR ((hv_le_B i s hsb).trans hBR)]
        have hv_at : v i t = v i a + ∫ s in a..t, globalRHS i s := by
          have h1 := congrArg (p₂ i) hsol_t
          rw [map_add, ← (p₂ i).intervalIntegral_comp_comm hint_sol] at h1
          rw [show v i t = (sol t).2 i from congrArg (fun z ↦ z.2 i) (hsol_on t htab),
            show v i a = ((step m).1 a).2 i from
              congrArg (fun z ↦ z.2 i) (hglobal_eq_step m le_rfl)]
          refine (show (sol t).2 i = ((step m).1 a).2 i +
              ∫ s in a..t, (stepClampField acc R (step m).1 s (sol s)).2 i from h1).trans
            (congrArg _ (intervalIntegral.integral_congr fun s hs ↦ ?_))
          rw [uIcc_of_le hat.le] at hs; exact (hrhs_ab i s ⟨hs.1, hs.2.trans ht.2⟩).symm
        have hv_0a : IntervalIntegrable (v i) volume 0 a := ((hcont_Ici i).2.mono
          (by rw [uIcc_of_le ha]; exact Icc_subset_Ici_self)).intervalIntegrable
        have hv_at_i : IntervalIntegrable (v i) volume a t := ((hcont_Ici i).2.mono
          (by rw [uIcc_of_le hat.le]; exact fun s hs ↦ ha.trans hs.1)).intervalIntegrable
        have hr_0a := (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr (ih.1 i)
        have hr_at := (intervalIntegrable_iff_integrableOn_Icc_of_le hat.le).mpr
          ((hint_ab i).mono_set (Icc_subset_Icc_right ht.2))
        exact ⟨by rw [hx_at, hxa, add_assoc,
            intervalIntegral.integral_add_adjacent_intervals hv_0a hv_at_i],
          by rw [hv_at, hva, add_assoc,
            intervalIntegral.integral_add_adjacent_intervals hr_0a hr_at]⟩
  refine ⟨x, v, fun i s hs ↦ ?_, hcont_Ici, fun i t ht ↦ ?_, fun i t ht ↦ ?_⟩
  · have h0 := hglobal_eq_step 0 (by simpa using hs.2)
    exact ⟨congrArg (fun z ↦ z.1 i) h0, congrArg (fun z ↦ z.2 i) h0⟩
  · set m : ℕ := ⌊t / τ₀⌋₊ + 1
    exact ((hstep_int_eq m).2 i t ⟨ht, ((div_lt_iff₀ hτ₀).mp
      (by dsimp only [m]; push_cast; exact Nat.lt_floor_add_one _)).le⟩).1
  · set m : ℕ := ⌊t / τ₀⌋₊ + 1
    exact ((hstep_int_eq m).2 i t ⟨ht, ((div_lt_iff₀ hτ₀).mp
      (by dsimp only [m]; push_cast; exact Nat.lt_floor_add_one _)).le⟩).2

private lemma continuousOn_parametric_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a₁ a₂ u₁ u₂ : ℝ} (hu : u₁ ≤ u₂)
    {c d : ℝ → ℝ} (hc_cont : ContinuousOn c (Icc a₁ a₂)) (hd_cont : ContinuousOn d (Icc a₁ a₂))
    (hc_mem : MapsTo c (Icc a₁ a₂) (Icc u₁ u₂)) (hd_mem : MapsTo d (Icc a₁ a₂) (Icc u₁ u₂))
    {G : ℝ × ℝ → E} (hG : ContinuousOn G (Icc a₁ a₂ ×ˢ Icc u₁ u₂)) :
    ContinuousOn (fun t ↦ ∫ u in (c t)..(d t), G (t, u)) (Icc a₁ a₂) := by
  have hK : IsCompact (Icc a₁ a₂ ×ˢ Icc u₁ u₂) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hG
  set M' : ℝ := max M 0
  have hslice_int : ∀ t ∈ Icc a₁ a₂, ∀ p ∈ Icc u₁ u₂, ∀ q ∈ Icc u₁ u₂,
      IntervalIntegrable (fun u ↦ G (t, u)) volume p q := fun t ht p hp q hq ↦
    ((hG.comp (continuousOn_const.prodMk continuousOn_id) fun u hu' ↦ ⟨ht, hu'⟩).mono
      (uIcc_subset_Icc hp hq)).intervalIntegrable
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  have hlen_pos : 0 < u₂ - u₁ + 1 := by linarith
  obtain ⟨δ₁, hδ₁, hGδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hG) (ε / (2 * (u₂ - u₁ + 1))) (by positivity)
  have hε3 : 0 < ε / (4 * (M' + 1)) := by positivity
  obtain ⟨δc, hδc, hcδ⟩ := Metric.continuousOn_iff.mp hc_cont t₀ ht₀ _ hε3
  obtain ⟨δd, hδd, hdδ⟩ := Metric.continuousOn_iff.mp hd_cont t₀ ht₀ _ hε3
  refine ⟨min δ₁ (min δc δd), lt_min hδ₁ (lt_min hδc hδd), fun t ht hdist ↦ ?_⟩
  have hct := hc_mem ht; have hdt := hd_mem ht; have hct₀ := hc_mem ht₀; have hdt₀ := hd_mem ht₀
  have hsplit : (∫ u in (c t)..(d t), G (t, u)) - ∫ u in (c t₀)..(d t₀), G (t₀, u) =
      (∫ u in (c t₀)..(d t₀), (G (t, u) - G (t₀, u))) +
        (∫ u in (c t)..(c t₀), G (t, u)) + (∫ u in (d t₀)..(d t), G (t, u)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hslice_int t ht _ hct _ hct₀)
      (hslice_int t ht _ hct₀ _ hdt),
      ← intervalIntegral.integral_add_adjacent_intervals (hslice_int t ht _ hct₀ _ hdt₀)
        (hslice_int t ht _ hdt₀ _ hdt),
      intervalIntegral.integral_sub (hslice_int t ht _ hct₀ _ hdt₀)
        (hslice_int t₀ ht₀ _ hct₀ _ hdt₀)]; abel
  rw [dist_eq_norm, hsplit]
  have hbnd_mid : ‖∫ u in (c t₀)..(d t₀), (G (t, u) - G (t₀, u))‖ ≤ ε / 2 := by
    have hpt : ∀ u ∈ uIoc (c t₀) (d t₀),
        ‖G (t, u) - G (t₀, u)‖ ≤ ε / (2 * (u₂ - u₁ + 1)) := fun u hu' ↦ by
      have hu_m := uIcc_subset_Icc hct₀ hdt₀ (uIoc_subset_uIcc hu')
      have hd_prod : dist (t, u) (t₀, u) < δ₁ := by
        simpa [Prod.dist_eq, max_eq_left dist_nonneg] using hdist.trans_le (min_le_left _ _)
      have hGdist := hGδ (t, u) ⟨ht, hu_m⟩ (t₀, u) ⟨ht₀, hu_m⟩ hd_prod
      rw [dist_eq_norm] at hGdist; exact hGdist.le
    have habs : |d t₀ - c t₀| ≤ u₂ - u₁ :=
      abs_le.mpr ⟨by linarith [hct₀.2, hdt₀.1], by linarith [hct₀.1, hdt₀.2]⟩
    calc ‖∫ u in (c t₀)..(d t₀), (G (t, u) - G (t₀, u))‖
      _ ≤ (ε / (2 * (u₂ - u₁ + 1))) * |d t₀ - c t₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ (ε / (2 * (u₂ - u₁ + 1))) * (u₂ - u₁ + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  have hbnd_end : ∀ p ∈ Icc u₁ u₂, ∀ q ∈ Icc u₁ u₂, |q - p| < ε / (4 * (M' + 1)) →
      ‖∫ u in p..q, G (t, u)‖ < ε / 4 := fun p hp q hq hpq ↦ by
    have hM'0 : 0 ≤ M' := le_max_right M 0
    refine ((intervalIntegral.norm_integral_le_of_norm_le_const fun u hu' ↦
      (hM (t, u) ⟨ht, uIcc_subset_Icc hp hq (uIoc_subset_uIcc hu')⟩).trans (le_max_left M 0)).trans
      (by gcongr; linarith : M' * |q - p| ≤ (M' + 1) * |q - p|)).trans_lt ?_
    exact (mul_lt_mul_of_pos_left hpq (by positivity)).trans_eq (by field_simp)
  have hbnd_c := hbnd_end (c t) hct (c t₀) hct₀ (by
    simpa [Real.dist_eq, abs_sub_comm] using
      hcδ t ht (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hbnd_d := hbnd_end (d t₀) hdt₀ (d t) hdt (by
    simpa [Real.dist_eq] using
      hdδ t ht (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)

private lemma norm_distKernel_sum_le {N d : ℕ} (hN : 2 ≤ N)
    {τ_bar : ℝ} {τ₁ τ₂ β : ℝ → ℝ} {t α_t C : ℝ}
    (h1 : 0 ≤ τ₁ t) (h12 : τ₁ t < τ₂ t) (h2 : τ₂ t ≤ τ_bar)
    (hβ_cont : ContinuousOn β (Icc 0 τ_bar)) (hβ_pos : ∀ s ∈ Icc 0 τ_bar, 0 < β s)
    (hα_t : α_t ∈ Icc 0 1) (i : Fin N) (F : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (hF : ∀ j ∈ Finset.univ.erase i, ∀ s ∈ Icc (t - τ₂ t) (t - τ₁ t),
      ‖F j s‖ ≤ β (t - s) * (((N : ℝ) - 1)⁻¹ * C)) :
    ‖(distDelayNorm τ₁ τ₂ β t)⁻¹ • ∑ j ∈ Finset.univ.erase i, α_t •
        ∫ s in (t - τ₂ t)..(t - τ₁ t), F j s‖ ≤ C := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hh_pos := distDelayNorm_pos h1 h12 h2 hβ_cont hβ_pos
  have hle_t : t - τ₂ t ≤ t - τ₁ t := by linarith
  have hβ_s : ContinuousOn (fun s ↦ β (t - s)) (Icc (t - τ₂ t) (t - τ₁ t)) :=
    hβ_cont.comp (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hβ_int : IntervalIntegrable (fun s ↦ β (t - s)) volume (t - τ₂ t) (t - τ₁ t) :=
    (hβ_s.mono (by rw [uIcc_of_le hle_t])).intervalIntegrable
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ‖α_t • ∫ s in (t - τ₂ t)..(t - τ₁ t), F j s‖ ≤
        distDelayNorm τ₁ τ₂ β t * (((N : ℝ) - 1)⁻¹ * C) := fun j hj ↦ by
    rw [norm_smul, Real.norm_of_nonneg hα_t.1]
    have hint_le : ‖∫ s in (t - τ₂ t)..(t - τ₁ t), F j s‖ ≤
        ∫ s in (t - τ₂ t)..(t - τ₁ t), β (t - s) * (((N : ℝ) - 1)⁻¹ * C) :=
      intervalIntegral.norm_integral_le_of_norm_le hle_t
        (Eventually.of_forall fun s hs ↦ hF j hj s (Ioc_subset_Icc_self hs)) (hβ_int.mul_const _)
    rw [intervalIntegral.integral_mul_const, integral_beta_sub_eq_distDelayNorm] at hint_le
    exact (mul_le_of_le_one_left (norm_nonneg _) hα_t.2).trans hint_le
  have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
  calc (distDelayNorm τ₁ τ₂ β t)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, _‖
    _ ≤ (distDelayNorm τ₁ τ₂ β t)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, distDelayNorm τ₁ τ₂ β t * (((N : ℝ) - 1)⁻¹ * C) :=
        mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ hterm) (inv_nonneg.mpr hh_pos.le)
    _ = C := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hh_pos.ne', hN1_pos.ne']

/-- Global Carathéodory existence for the pointwise-delayed Cucker-Smale system when the
continuous delay `τ` is bounded away from zero (`0 < τ₀ ≤ τ(t) ≤ τ_bar`), the influence function
`ψ` is continuous, strictly positive, bounded, and globally Lipschitz, the communication weight
`α` is measurable with values in `[0, 1]`, and the initial histories `x₀, v₀` are continuous on
`[-τ_bar, 0]`. -/
theorem exists_isPointwiseDelaySol {N d : ℕ} (hN : 2 ≤ N)
    {τ₀ τ_bar : ℝ} (hτ₀ : 0 < τ₀) {τ ψ α : ℝ → ℝ}
    (hτ_cont : ContinuousOn τ (Ici 0)) (hτ_mem : ∀ t ≥ 0, τ t ∈ Icc τ₀ τ_bar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : Bornology.IsBounded (Set.range ψ)) {Lψ : ℝ≥0} (hψ_lip : LipschitzWith Lψ ψ)
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0)))
    (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0)) :
    ∃ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v := by
  have hτ_bar : 0 ≤ τ_bar := hτ₀.le.trans ((hτ_mem 0 le_rfl).1.trans (hτ_mem 0 le_rfl).2)
  have hτ_mem0 : ∀ t ≥ 0, τ t ∈ Icc 0 τ_bar := fun t ht ↦
    ⟨hτ₀.le.trans (hτ_mem t ht).1, (hτ_mem t ht).2⟩
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcard : ∀ i : Fin N, ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  set B : ℝ := initVelSup v₀ τ_bar
  have hB : 0 ≤ B := initVelSup_nonneg v₀ τ_bar
  set K : ℝ := influenceSup ψ
  have hK : 0 ≤ K := influenceSup_nonneg ψ
  let L_acc : ℝ := 2 * (Lψ : ℝ) * (B + 1) + 2 * K
  let acc (xp vp : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
      (xc vc : Fin N → EuclideanSpace ℝ (Fin d)) : Fin N → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun i t ↦ ∑ j ∈ Finset.univ.erase i,
      (α t * (((N : ℝ) - 1)⁻¹ * ψ ‖xc i - xp j (t - τ t)‖)) • (vp j (t - τ t) - vc i)
  have hlag_mem : ∀ {a t : ℝ}, 0 ≤ a → t ∈ Icc a (a + τ₀) → t - τ t ∈ Icc (-τ_bar) a := by
    intro a t ha ht; have hτt := hτ_mem t (ha.trans ht.1)
    exact ⟨by linarith [ht.1, hτt.2], by linarith [ht.2, hτt.1]⟩
  obtain ⟨x, v, hinit, hcont, hx_eq, hv_eq⟩ := exists_delay_integral_sol_of_stepOp
    hx₀ hv₀ (L_acc := L_acc) (M₀ := K * B) (acc := acc)
    ⟨hτ₀, hτ_bar, mul_nonneg hK hB,
      fun a ha xp₁ vp₁ xp₂ vp₂ hhist xc vc i t ht ↦ Finset.sum_congr rfl fun j _ ↦ by
        obtain ⟨h1, h2⟩ := hhist j (t - τ t) (hlag_mem ha ht); rw [h1, h2],
      fun a ha xp vp hxp hvp xc vc i ↦ by
        have hα_m : AEStronglyMeasurable α (volume.restrict (Icc a (a + τ₀))) :=
          hα_meas.mono_set fun t ht ↦ ha.trans ht.1
        have hlag_c : ContinuousOn (fun t ↦ t - τ t) (Icc a (a + τ₀)) :=
          continuousOn_id.sub (hτ_cont.mono fun t ht ↦ ha.trans ht.1)
        refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
        have hg_c : ContinuousOn
            (fun t ↦ (((N : ℝ) - 1)⁻¹ * ψ ‖xc i - xp j (t - τ t)‖) • (vp j (t - τ t) - vc i))
            (Icc a (a + τ₀)) :=
          (continuousOn_const.mul (hψ_cont.comp_continuousOn
            (continuousOn_const.sub ((hxp j).comp hlag_c fun _ ht ↦ hlag_mem ha ht)).norm)).smul
            (((hvp j).comp hlag_c fun _ ht ↦ hlag_mem ha ht).sub continuousOn_const)
        exact (hα_m.smul (hg_c.aestronglyMeasurable measurableSet_Icc)).congr
          (Eventually.of_forall fun t ↦ (mul_smul (α t) _ _).symm),
      fun a ha xp vp _ _ hbp i ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hαt := hα_mem t (ha.trans ht.1)
        have hterm : ∀ j ∈ Finset.univ.erase i,
            ‖(α t * (((N : ℝ) - 1)⁻¹ * ψ ‖(0 : Fin N → EuclideanSpace ℝ (Fin d)) i -
              xp j (t - τ t)‖)) • (vp j (t - τ t) -
                (0 : Fin N → EuclideanSpace ℝ (Fin d)) i)‖ ≤
              ((N : ℝ) - 1)⁻¹ * K * B := fun j _ ↦ by
          rw [Pi.zero_apply, sub_zero, norm_smul, Real.norm_of_nonneg
            (mul_nonneg hαt.1 (mul_nonneg (inv_nonneg.mpr hN1_pos.le) (hψ_pos _).le))]
          have hr : α t * (((N : ℝ) - 1)⁻¹ * ψ ‖(0 : EuclideanSpace ℝ (Fin d)) -
              xp j (t - τ t)‖) ≤ ((N : ℝ) - 1)⁻¹ * K :=
            (mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr hN1_pos.le) (hψ_pos _).le)
              hαt.2).trans (mul_le_mul_of_nonneg_left (le_influenceSup hψ_bdd _)
                (inv_nonneg.mpr hN1_pos.le))
          exact mul_le_mul hr (hbp j (t - τ t) (hlag_mem ha ht)) (norm_nonneg _)
            (mul_nonneg (inv_nonneg.mpr hN1_pos.le) hK)
        calc ‖acc xp vp 0 0 i t‖
          _ ≤ ∑ j ∈ Finset.univ.erase i, ((N : ℝ) - 1)⁻¹ * K * B := norm_sum_le_of_le _ hterm
          _ = K * B := by rw [Finset.sum_const, nsmul_eq_mul, hcard i]; field_simp [hN1_pos.ne'],
      fun a ha xp vp _ _ hbp i ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x₁ x₂ v₁ v₂
        set M : ℝ := max ‖x₁ - x₂‖ ‖v₁ - v₂‖
        have hαt := hα_mem t (ha.trans ht.1)
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ j ∈ Finset.univ.erase i,
            ‖(α t * (((N : ℝ) - 1)⁻¹ * ψ ‖x₁ i - xp j (t - τ t)‖)) •
                (vp j (t - τ t) - radialClamp (B + 1) (v₁ i)) -
              (α t * (((N : ℝ) - 1)⁻¹ * ψ ‖x₂ i - xp j (t - τ t)‖)) •
                (vp j (t - τ t) - radialClamp (B + 1) (v₂ i))‖ ≤
              ((N : ℝ) - 1)⁻¹ * (L_acc * M) := fun j _ ↦ by
          have hrew : (α t * (((N : ℝ) - 1)⁻¹ * ψ ‖x₁ i - xp j (t - τ t)‖)) •
                (vp j (t - τ t) - radialClamp (B + 1) (v₁ i)) -
              (α t * (((N : ℝ) - 1)⁻¹ * ψ ‖x₂ i - xp j (t - τ t)‖)) •
                (vp j (t - τ t) - radialClamp (B + 1) (v₂ i)) =
              (α t * ((N : ℝ) - 1)⁻¹) •
                (ψ ‖x₁ i - xp j (t - τ t)‖ • (vp j (t - τ t) - radialClamp (B + 1) (v₁ i)) -
                  ψ ‖x₂ i - xp j (t - τ t)‖ • (vp j (t - τ t) - radialClamp (B + 1) (v₂ i))) := by
            simp only [smul_sub, smul_smul, mul_assoc]
          rw [hrew, norm_smul, Real.norm_of_nonneg (mul_nonneg hαt.1 (inv_nonneg.mpr hN1_pos.le))]
          exact mul_le_mul (mul_le_of_le_one_left (inv_nonneg.mpr hN1_pos.le) hαt.2)
            (norm_pairCoupling_clamp_sub_le hψ_bdd hψ_lip hB i (hbp j _ (hlag_mem ha ht)))
            (norm_nonneg _) (inv_nonneg.mpr hN1_pos.le)
        calc ‖∑ j ∈ Finset.univ.erase i, _‖
          _ ≤ ∑ j ∈ Finset.univ.erase i, ((N : ℝ) - 1)⁻¹ * (L_acc * M) := norm_sum_le_of_le _ hterm
          _ = L_acc * M := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard i]; field_simp [hN1_pos.ne'],
      fun a ha xp vp _ _ hbp xc vc i t ht hBvc ↦ by
        have hαt := hα_mem t (ha.trans ht.1)
        rw [sum_inner]; refine Finset.sum_nonpos fun j _ ↦ ?_; rw [real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hαt.1 (mul_nonneg (inv_nonneg.mpr hN1_pos.le) (hψ_pos _).le))
          (inner_sub_radialClamp_nonpos (by linarith) (by linarith)
            (hbp j (t - τ t) (hlag_mem ha ht)) hBvc)⟩
  refine ⟨x, v,
    (isPointwiseDelaySol_iff_integral hτ_cont hτ_mem0 hψ_cont hα_meas hα_mem hx₀ hv₀).mpr
      ⟨hinit, hcont, hx_eq, fun i t ht ↦ ?_⟩⟩
  simpa only [acc, pointwiseCommRate_apply] using hv_eq i t ht

/-- Global Carathéodory existence for the distributed-delay Cucker-Smale system when the
continuous delay bounds satisfy `0 < τ₀ ≤ τ₁(t) < τ₂(t) ≤ τ_bar` on `[0, +∞)`, the influence
function `ψ` is continuous, strictly positive, bounded, and globally Lipschitz, the delay kernel
`β` is continuous and strictly positive on `[0, τ_bar]`, the communication weight `α` is
measurable with values in `[0, 1]`, and the initial histories `x₀, v₀` are continuous on
`[-τ_bar, 0]`. -/
theorem exists_isDistributedDelaySol {N d : ℕ} (hN : 2 ≤ N)
    {τ₀ τ_bar : ℝ} (hτ₀ : 0 < τ₀) {τ₁ τ₂ ψ β α : ℝ → ℝ}
    (hτ₁_cont : ContinuousOn τ₁ (Ici 0)) (hτ₂_cont : ContinuousOn τ₂ (Ici 0))
    (hτ_bounds : ∀ t ≥ 0, τ₀ ≤ τ₁ t ∧ τ₁ t < τ₂ t ∧ τ₂ t ≤ τ_bar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : Bornology.IsBounded (Set.range ψ)) {Lψ : ℝ≥0} (hψ_lip : LipschitzWith Lψ ψ)
    (hβ_cont : ContinuousOn β (Icc 0 τ_bar)) (hβ_pos : ∀ s ∈ Icc 0 τ_bar, 0 < β s)
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0)))
    (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0)) :
    ∃ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v := by
  have hτ0_le_bar : τ₀ ≤ τ_bar := (hτ_bounds 0 le_rfl).1.trans
    ((hτ_bounds 0 le_rfl).2.1.le.trans (hτ_bounds 0 le_rfl).2.2)
  have hτ_bar : 0 ≤ τ_bar := hτ₀.le.trans hτ0_le_bar
  have hτ_bounds0 : ∀ t ≥ 0, 0 ≤ τ₁ t ∧ τ₁ t < τ₂ t ∧ τ₂ t ≤ τ_bar := fun t ht ↦
    ⟨hτ₀.le.trans (hτ_bounds t ht).1, (hτ_bounds t ht).2.1, (hτ_bounds t ht).2.2⟩
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  set B : ℝ := initVelSup v₀ τ_bar
  have hB : 0 ≤ B := initVelSup_nonneg v₀ τ_bar
  set K : ℝ := influenceSup ψ
  have hK : 0 ≤ K := influenceSup_nonneg ψ
  let L_acc : ℝ := 2 * (Lψ : ℝ) * (B + 1) + 2 * K
  let acc (xp vp : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
      (xc vc : Fin N → EuclideanSpace ℝ (Fin d)) : Fin N → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun i t ↦ (distDelayNorm τ₁ τ₂ β t)⁻¹ • ∑ j ∈ Finset.univ.erase i, α t •
      ∫ s in (t - τ₂ t)..(t - τ₁ t),
        (β (t - s) * (((N : ℝ) - 1)⁻¹ * ψ ‖xc i - xp j s‖)) • (vp j s - vc i)
  have hlag_sub : ∀ {a t : ℝ}, 0 ≤ a → t ∈ Icc a (a + τ₀) →
      Icc (t - τ₂ t) (t - τ₁ t) ⊆ Icc (-τ_bar) a := fun {a t} ha ht s hs ↦ by
    obtain ⟨h1, _, h2⟩ := hτ_bounds t (ha.trans ht.1)
    exact ⟨by linarith [hs.1, ht.1, h2], by linarith [hs.2, ht.2, h1]⟩
  have hslice_cont : ∀ {a : ℝ} (ha : 0 ≤ a) {xp vp : Fin N → ℝ → EuclideanSpace ℝ (Fin d)},
      (∀ j, ContinuousOn (xp j) (Icc (-τ_bar) a)) → (∀ j, ContinuousOn (vp j) (Icc (-τ_bar) a)) →
      ∀ (xc vc : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) {t : ℝ}, t ∈ Icc a (a + τ₀) →
      ContinuousOn
        (fun s ↦ (β (t - s) * (((N : ℝ) - 1)⁻¹ * ψ ‖xc i - xp j s‖)) • (vp j s - vc i))
        (Icc (t - τ₂ t) (t - τ₁ t)) := fun {a} ha {xp vp} hxp hvp xc vc i j {t} ht ↦ by
    obtain ⟨h1, _, h2⟩ := hτ_bounds0 t (ha.trans ht.1)
    have hsub := hlag_sub ha ht
    have hβ_s : ContinuousOn (fun s ↦ β (t - s)) (Icc (t - τ₂ t) (t - τ₁ t)) :=
      hβ_cont.comp (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact (hβ_s.mul (continuousOn_const.mul (hψ_cont.comp_continuousOn
      (continuousOn_const.sub ((hxp j).mono hsub)).norm))).smul
      (((hvp j).mono hsub).sub continuousOn_const)
  obtain ⟨x, v, hinit, hcont, hx_eq, hv_eq⟩ := exists_delay_integral_sol_of_stepOp
    hx₀ hv₀ (L_acc := L_acc) (M₀ := K * B) (acc := acc)
    ⟨hτ₀, hτ_bar, mul_nonneg hK hB,
      fun a ha xp₁ vp₁ xp₂ vp₂ hhist xc vc i t ht ↦ by
        dsimp only [acc]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (α t • ·) ?_
        obtain ⟨_, h12, _⟩ := hτ_bounds t (ha.trans ht.1)
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by linarith : t - τ₂ t ≤ t - τ₁ t)] at hs
        obtain ⟨h1, h2⟩ := hhist j s (hlag_sub ha ht hs); rw [h1, h2],
      fun a ha xp vp hxp hvp xc vc i ↦ by
        have hsub_Ici : Icc a (a + τ₀) ⊆ Ici 0 := fun t ht ↦ ha.trans ht.1
        have h1_mem0 : MapsTo τ₁ (Icc a (a + τ₀)) (Icc 0 τ_bar) := fun t ht ↦
          ⟨(hτ_bounds0 t (ha.trans ht.1)).1,
            (hτ_bounds0 t (ha.trans ht.1)).2.1.le.trans (hτ_bounds0 t (ha.trans ht.1)).2.2⟩
        have h2_mem0 : MapsTo τ₂ (Icc a (a + τ₀)) (Icc 0 τ_bar) := fun t ht ↦
          ⟨(hτ_bounds0 t (ha.trans ht.1)).1.trans (hτ_bounds0 t (ha.trans ht.1)).2.1.le,
            (hτ_bounds0 t (ha.trans ht.1)).2.2⟩
        have hβ_snd : ContinuousOn (fun p : ℝ × ℝ ↦ β p.2) (Icc a (a + τ₀) ×ˢ Icc 0 τ_bar) :=
          hβ_cont.comp continuousOn_snd fun _ hp ↦ hp.2
        have hh_inv_cont : ContinuousOn (fun t ↦ (distDelayNorm τ₁ τ₂ β t)⁻¹) (Icc a (a + τ₀)) :=
          (continuousOn_parametric_integral hτ_bar (hτ₁_cont.mono hsub_Ici)
            (hτ₂_cont.mono hsub_Ici) h1_mem0 h2_mem0 hβ_snd).inv₀ fun t ht ↦
              (distDelayNorm_pos (hτ_bounds0 t (ha.trans ht.1)).1
                (hτ_bounds0 t (ha.trans ht.1)).2.1 (hτ_bounds0 t (ha.trans ht.1)).2.2
                hβ_cont hβ_pos).ne'
        have h1_mem : MapsTo τ₁ (Icc a (a + τ₀)) (Icc τ₀ τ_bar) := fun t ht ↦
          ⟨(hτ_bounds t (ha.trans ht.1)).1,
            (hτ_bounds t (ha.trans ht.1)).2.1.le.trans (hτ_bounds t (ha.trans ht.1)).2.2⟩
        have h2_mem : MapsTo τ₂ (Icc a (a + τ₀)) (Icc τ₀ τ_bar) := fun t ht ↦
          ⟨(hτ_bounds t (ha.trans ht.1)).1.trans (hτ_bounds t (ha.trans ht.1)).2.1.le,
            (hτ_bounds t (ha.trans ht.1)).2.2⟩
        have hrew : (fun t ↦ acc xp vp xc vc i t) = fun t ↦
            ∑ j ∈ Finset.univ.erase i, α t • ((distDelayNorm τ₁ τ₂ β t)⁻¹ •
              ∫ u in (τ₁ t)..(τ₂ t),
                (β u * (((N : ℝ) - 1)⁻¹ * ψ ‖xc i - xp j (t - u)‖)) • (vp j (t - u) - vc i)) := by
          funext t; dsimp only [acc]; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcv : (∫ u in (τ₁ t)..(τ₂ t),
              (β u * (((N : ℝ) - 1)⁻¹ * ψ ‖xc i - xp j (t - u)‖)) • (vp j (t - u) - vc i)) =
              ∫ s in (t - τ₂ t)..(t - τ₁ t),
                (β (t - s) * (((N : ℝ) - 1)⁻¹ * ψ ‖xc i - xp j s‖)) • (vp j s - vc i) := by
            simpa only [sub_sub_cancel] using (intervalIntegral.integral_comp_sub_left
              (fun u ↦ (β u * (((N : ℝ) - 1)⁻¹ * ψ ‖xc i - xp j (t - u)‖)) •
                (vp j (t - u) - vc i)) t (a := t - τ₂ t) (b := t - τ₁ t)).symm
          rw [hcv]; exact smul_comm _ _ _
        rw [hrew]; refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
        have hdiff_m : MapsTo (fun p : ℝ × ℝ ↦ p.1 - p.2)
            (Icc a (a + τ₀) ×ˢ Icc τ₀ τ_bar) (Icc (-τ_bar) a) :=
          fun p hp ↦ ⟨by linarith [hp.1.1, hp.2.2], by linarith [hp.1.2, hp.2.1]⟩
        have hβ_p : ContinuousOn (fun p : ℝ × ℝ ↦ β p.2) (Icc a (a + τ₀) ×ˢ Icc τ₀ τ_bar) :=
          hβ_cont.comp continuousOn_snd fun _ hp ↦ ⟨hτ₀.le.trans hp.2.1, hp.2.2⟩
        have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦
            (β p.2 * (((N : ℝ) - 1)⁻¹ * ψ ‖xc i - xp j (p.1 - p.2)‖)) • (vp j (p.1 - p.2) - vc i))
            (Icc a (a + τ₀) ×ˢ Icc τ₀ τ_bar) :=
          (hβ_p.mul (continuousOn_const.mul (hψ_cont.comp_continuousOn
            (continuousOn_const.sub ((hxp j).comp
              (continuousOn_fst.sub continuousOn_snd) hdiff_m)).norm))).smul
            (((hvp j).comp (continuousOn_fst.sub continuousOn_snd) hdiff_m).sub continuousOn_const)
        have hq_cont := hh_inv_cont.smul (continuousOn_parametric_integral hτ0_le_bar
          (hτ₁_cont.mono hsub_Ici) (hτ₂_cont.mono hsub_Ici) h1_mem h2_mem hG_cont)
        exact (hα_meas.mono_set hsub_Ici).smul (hq_cont.aestronglyMeasurable measurableSet_Icc),
      fun a ha xp vp _ _ hbp i ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        obtain ⟨h1, h12, h2⟩ := hτ_bounds0 t (ha.trans ht.1)
        refine norm_distKernel_sum_le hN h1 h12 h2 hβ_cont hβ_pos (hα_mem t (ha.trans ht.1)) i _
          fun j _ s hs ↦ ?_
        have hβ_nn := (hβ_pos (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).le
        rw [Pi.zero_apply, sub_zero, norm_smul, Real.norm_of_nonneg
          (mul_nonneg hβ_nn (mul_nonneg (inv_nonneg.mpr hN1_pos.le) (hψ_pos _).le)), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hβ_nn
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (le_influenceSup hψ_bdd _)
          (inv_nonneg.mpr hN1_pos.le)) (hbp j s (hlag_sub ha ht hs)) (norm_nonneg _)
          (mul_nonneg (inv_nonneg.mpr hN1_pos.le) hK),
      fun a ha xp vp hxp hvp hbp i ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x₁ x₂ v₁ v₂
        obtain ⟨h1, h12, h2⟩ := hτ_bounds0 t (ha.trans ht.1)
        have hle_t : t - τ₂ t ≤ t - τ₁ t := by linarith
        dsimp only [acc]; rw [← smul_sub, ← Finset.sum_sub_distrib]
        have hsub_eq : (∑ j ∈ Finset.univ.erase i,
            (α t • (∫ s in (t - τ₂ t)..(t - τ₁ t),
                (β (t - s) * (((N : ℝ) - 1)⁻¹ * ψ ‖x₁ i - xp j s‖)) •
                  (vp j s - radialClamp (B + 1) (v₁ i))) -
              α t • ∫ s in (t - τ₂ t)..(t - τ₁ t),
                (β (t - s) * (((N : ℝ) - 1)⁻¹ * ψ ‖x₂ i - xp j s‖)) •
                  (vp j s - radialClamp (B + 1) (v₂ i)))) =
            ∑ j ∈ Finset.univ.erase i, α t • ∫ s in (t - τ₂ t)..(t - τ₁ t),
              ((β (t - s) * (((N : ℝ) - 1)⁻¹ * ψ ‖x₁ i - xp j s‖)) •
                  (vp j s - radialClamp (B + 1) (v₁ i)) -
                (β (t - s) * (((N : ℝ) - 1)⁻¹ * ψ ‖x₂ i - xp j s‖)) •
                  (vp j s - radialClamp (B + 1) (v₂ i))) :=
          Finset.sum_congr rfl fun j _ ↦ by
            have hi1 : IntervalIntegrable
                (fun s ↦ (β (t - s) * (((N : ℝ) - 1)⁻¹ * ψ ‖x₁ i - xp j s‖)) •
                  (vp j s - radialClamp (B + 1) (v₁ i))) volume (t - τ₂ t) (t - τ₁ t) :=
              ((hslice_cont ha hxp hvp x₁ (fun k ↦ radialClamp (B + 1) (v₁ k)) i j ht).mono
                (by rw [uIcc_of_le hle_t])).intervalIntegrable
            have hi2 : IntervalIntegrable
                (fun s ↦ (β (t - s) * (((N : ℝ) - 1)⁻¹ * ψ ‖x₂ i - xp j s‖)) •
                  (vp j s - radialClamp (B + 1) (v₂ i))) volume (t - τ₂ t) (t - τ₁ t) :=
              ((hslice_cont ha hxp hvp x₂ (fun k ↦ radialClamp (B + 1) (v₂ k)) i j ht).mono
                (by rw [uIcc_of_le hle_t])).intervalIntegrable
            rw [← smul_sub, intervalIntegral.integral_sub hi1 hi2]
        rw [hsub_eq]
        refine norm_distKernel_sum_le hN h1 h12 h2 hβ_cont hβ_pos (hα_mem t (ha.trans ht.1)) i _
          fun j _ s hs ↦ ?_
        have hβ_nn := (hβ_pos (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).le
        have hrew : (β (t - s) * (((N : ℝ) - 1)⁻¹ * ψ ‖x₁ i - xp j s‖)) •
              (vp j s - radialClamp (B + 1) (v₁ i)) -
            (β (t - s) * (((N : ℝ) - 1)⁻¹ * ψ ‖x₂ i - xp j s‖)) •
              (vp j s - radialClamp (B + 1) (v₂ i)) =
            (β (t - s) * ((N : ℝ) - 1)⁻¹) •
              (ψ ‖x₁ i - xp j s‖ • (vp j s - radialClamp (B + 1) (v₁ i)) -
                ψ ‖x₂ i - xp j s‖ • (vp j s - radialClamp (B + 1) (v₂ i))) := by
          simp only [smul_sub, smul_smul, mul_assoc]
        rw [hrew, norm_smul, Real.norm_of_nonneg (mul_nonneg hβ_nn (inv_nonneg.mpr hN1_pos.le)),
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_pairCoupling_clamp_sub_le hψ_bdd hψ_lip hB i (hbp j s (hlag_sub ha ht hs)))
          (inv_nonneg.mpr hN1_pos.le)) hβ_nn,
      fun a ha xp vp hxp hvp hbp xc vc i t ht hBvc ↦ by
        have hαt := hα_mem t (ha.trans ht.1)
        obtain ⟨h1, h12, h2⟩ := hτ_bounds0 t (ha.trans ht.1)
        have hh_pos := distDelayNorm_pos h1 h12 h2 hβ_cont hβ_pos
        have hle_t : t - τ₂ t ≤ t - τ₁ t := by linarith
        dsimp only [acc]; rw [real_inner_smul_left, sum_inner]
        refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh_pos.le)
          (Finset.sum_nonpos fun j _ ↦ ?_)
        rw [real_inner_smul_left]
        refine mul_nonpos_of_nonneg_of_nonpos hαt.1 ?_
        have hF_int : IntervalIntegrable
            (fun s ↦ (β (t - s) * (((N : ℝ) - 1)⁻¹ * ψ ‖xc i - xp j s‖)) •
              (vp j s - radialClamp (B + 1) (vc i))) volume (t - τ₂ t) (t - τ₁ t) :=
          ((hslice_cont ha hxp hvp xc (fun k ↦ radialClamp (B + 1) (vc k)) i j ht).mono
            (by rw [uIcc_of_le hle_t])).intervalIntegrable
        have hinner_comm : ⟪∫ s in (t - τ₂ t)..(t - τ₁ t),
            (β (t - s) * (((N : ℝ) - 1)⁻¹ * ψ ‖xc i - xp j s‖)) •
              (vp j s - radialClamp (B + 1) (vc i)), vc i⟫_ℝ =
            ∫ s in (t - τ₂ t)..(t - τ₁ t),
              (β (t - s) * (((N : ℝ) - 1)⁻¹ * ψ ‖xc i - xp j s‖)) *
                ⟪vp j s - radialClamp (B + 1) (vc i), vc i⟫_ℝ := by
          rw [real_inner_comm]; change innerSL ℝ (vc i) _ = _
          rw [← (innerSL ℝ (vc i)).intervalIntegral_comp_comm hF_int]
          exact intervalIntegral.integral_congr fun s _ ↦ by
            change ⟪vc i, _⟫_ℝ = _; rw [real_inner_comm, real_inner_smul_left]
        rw [hinner_comm, ← neg_nonneg, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_nonneg hle_t fun s hs ↦ ?_
        rw [neg_nonneg]
        have h1_pos : (0 : ℝ) < B + 1 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (hβ_pos (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).le
            (mul_nonneg (inv_nonneg.mpr hN1_pos.le) (hψ_pos _).le))
          (inner_sub_radialClamp_nonpos h1_pos (by linarith)
            (hbp j s (hlag_sub ha ht hs)) hBvc)⟩
  refine ⟨x, v, (isDistributedDelaySol_iff_integral hτ₁_cont hτ₂_cont hτ_bounds0 hψ_cont
    hβ_cont hβ_pos hα_meas hα_mem hx₀ hv₀).mpr ⟨hinit, hcont, hx_eq, fun i t ht ↦ ?_⟩⟩
  simpa only [acc, distCommRate_apply] using hv_eq i t ht

end MethodOfSteps

end Papers.arxiv_2501_17743
