module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fadil Santosa, Tong Shi, "Analysis and
   Simulation of Plasmons in Graphene with Time- and Space-dependent Drude Weight",
   arXiv:2506.11390 (v1), https://arxiv.org/abs/2506.11390v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11390.FiniteDifferenceTaylor

import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Light-Cone Quadrature Error and Oscillatory Semicircle Slice Bounds

This module proves the $O(\Delta x)$ light-cone quadrature error upper bound for $C^2$ spatial
second derivatives and the oscillatory semicircle slice trapezoidal lower bound used in Section 4.3
of Fadil Santosa and Tong Shi, *Analysis and Simulation of Plasmons in Graphene with Time- and
Space-dependent Drude Weight*, `arXiv:2506.11390v1`.

## Main declarations

* `Papers.arxiv_2506_11390.nondimLightConeOpReal_sub_fdIntegralApproxFromVxx_le`: $O(\Delta x)$
  light-cone quadrature error bound when $\Delta t = \Delta x$.
* `Papers.arxiv_2506_11390.fzCos_slice_lower`: $7 / (24 n^{3/2})$ lower bound for the
  composite trapezoidal defect of $s \mapsto \sqrt{1 - s^2} \cos(z s)$ on $[-1, 1]$.

## Source correspondence

* Section 4.3 (`\label{consis error}`, lines 955–984): light-cone composite trapezoidal error
  bound and endpoint-singularity analysis for oscillatory semicircle integrands.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff Interval

namespace Papers.arxiv_2506_11390

private lemma abs_coneSlice_sub_quad_le {vxx : ℝ → ℝ → ℝ} {x₀ t₀ Δx M₀ M₁ : ℝ}
    {k' : ℕ} (hk' : 0 < k') (hΔx : 0 < Δx)
    (hM₀ : ∀ x ∈ Icc (x₀ - (k' : ℝ) * Δx) (x₀ + (k' : ℝ) * Δx),
      |vxx x (t₀ - (k' : ℝ) * Δx)| ≤ M₀)
    (hM₁ : ∀ x₁ x₂,
      x₁ ∈ Icc (x₀ - (k' : ℝ) * Δx) (x₀ + (k' : ℝ) * Δx) →
      x₂ ∈ Icc (x₀ - (k' : ℝ) * Δx) (x₀ + (k' : ℝ) * Δx) →
      |vxx x₁ (t₀ - (k' : ℝ) * Δx) - vxx x₂ (t₀ - (k' : ℝ) * Δx)| ≤ M₁ * |x₁ - x₂|) :
    |(1 / ((k' : ℝ) * Δx) ^ 2) *
          (∫ x' in (-(k' : ℝ) * Δx)..((k' : ℝ) * Δx),
            Real.sqrt (((k' : ℝ) * Δx) ^ 2 - x' ^ 2) *
              vxx (x₀ - x') (t₀ - (k' : ℝ) * Δx)) -
        (1 / (k' : ℝ) ^ 2) *
          ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
              vxx (x₀ - (l' : ℝ) * Δx) (t₀ - (k' : ℝ) * Δx)| ≤
      4 * M₀ / ((k' : ℝ) * Real.sqrt (k' : ℝ)) + 4 * M₁ * Δx := by
  have hk'_pos : 0 < (k' : ℝ) := Nat.cast_pos.mpr hk'
  have ht'_pos : 0 < (k' : ℝ) * Δx := mul_pos hk'_pos hΔx
  have hM₀_nn : 0 ≤ M₀ :=
    (abs_nonneg _).trans (hM₀ x₀ ⟨by linarith, by linarith⟩)
  have hM₁_nn : 0 ≤ M₁ := le_of_not_gt fun hM1 ↦ by
    have h1 := hM₁ x₀ (x₀ + (k' : ℝ) * Δx) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have hpos : 0 < |x₀ - (x₀ + (k' : ℝ) * Δx)| := by
      rw [show x₀ - (x₀ + (k' : ℝ) * Δx) = -((k' : ℝ) * Δx) by ring, abs_neg, abs_of_pos ht'_pos]
      exact ht'_pos
    linarith [abs_nonneg (vxx x₀ (t₀ - (k' : ℝ) * Δx) -
      vxx (x₀ + (k' : ℝ) * Δx) (t₀ - (k' : ℝ) * Δx)), mul_neg_of_neg_of_pos hM1 hpos]
  rw [show (-(k' : ℝ) * Δx) = -((k' : ℝ) * Δx) by ring,
    coneSliceIntegral_eq_unit_interval vxx x₀ t₀ ht'_pos]
  let w : ℝ → ℝ := fun s ↦ Real.sqrt (1 - s ^ 2)
  let ϕ : ℝ → ℝ := fun s ↦ vxx (x₀ - (k' : ℝ) * Δx * s) (t₀ - (k' : ℝ) * Δx)
  let g : ℝ → ℝ := fun s ↦ w s * ϕ s
  let N : ℕ := 2 * k'
  have hN_pos : 0 < N := by omega
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hϕ_lip : ∀ s₁ s₂, s₁ ∈ Icc (-1 : ℝ) 1 → s₂ ∈ Icc (-1 : ℝ) 1 →
      |ϕ s₁ - ϕ s₂| ≤ (M₁ * ((k' : ℝ) * Δx)) * |s₁ - s₂| := by
    intro s₁ s₂ hs₁ hs₂
    have hx₁ : x₀ - (k' : ℝ) * Δx * s₁ ∈ Icc (x₀ - (k' : ℝ) * Δx) (x₀ + (k' : ℝ) * Δx) :=
      ⟨by nlinarith [hs₁.1, hs₁.2, ht'_pos], by nlinarith [hs₁.1, hs₁.2, ht'_pos]⟩
    have hx₂ : x₀ - (k' : ℝ) * Δx * s₂ ∈ Icc (x₀ - (k' : ℝ) * Δx) (x₀ + (k' : ℝ) * Δx) :=
      ⟨by nlinarith [hs₂.1, hs₂.2, ht'_pos], by nlinarith [hs₂.1, hs₂.2, ht'_pos]⟩
    have hlip := hM₁ _ _ hx₁ hx₂
    have hdiff : |(x₀ - (k' : ℝ) * Δx * s₁) - (x₀ - (k' : ℝ) * Δx * s₂)| =
        ((k' : ℝ) * Δx) * |s₁ - s₂| := by
      rw [show (x₀ - (k' : ℝ) * Δx * s₁) - (x₀ - (k' : ℝ) * Δx * s₂) =
          -((k' : ℝ) * Δx * (s₁ - s₂)) by ring, abs_neg, abs_mul, abs_of_pos ht'_pos]
    rw [hdiff] at hlip
    calc |ϕ s₁ - ϕ s₂| = |vxx (x₀ - (k' : ℝ) * Δx * s₁) (t₀ - (k' : ℝ) * Δx) -
            vxx (x₀ - (k' : ℝ) * Δx * s₂) (t₀ - (k' : ℝ) * Δx)| := rfl
      _ ≤ M₁ * ((k' : ℝ) * Δx * |s₁ - s₂|) := hlip
      _ = (M₁ * ((k' : ℝ) * Δx)) * |s₁ - s₂| := by ring
  have hϕ_cont : ContinuousOn ϕ (Icc (-1) 1) := by
    intro s hs
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    have hL_pos : 0 < M₁ * ((k' : ℝ) * Δx) + 1 := by positivity
    refine ⟨ε / (M₁ * ((k' : ℝ) * Δx) + 1), by positivity, fun s' hs' hdist ↦ ?_⟩
    have hl := hϕ_lip s' s hs' hs
    rw [Real.dist_eq] at hdist ⊢
    have hle : (M₁ * ((k' : ℝ) * Δx)) * |s' - s| ≤
        (M₁ * ((k' : ℝ) * Δx) + 1) * |s' - s| := by
      have hnn : 0 ≤ |s' - s| := abs_nonneg _
      nlinarith
    calc |ϕ s' - ϕ s|
        ≤ (M₁ * ((k' : ℝ) * Δx)) * |s' - s| := hl
      _ ≤ (M₁ * ((k' : ℝ) * Δx) + 1) * |s' - s| := hle
      _ < (M₁ * ((k' : ℝ) * Δx) + 1) * (ε / (M₁ * ((k' : ℝ) * Δx) + 1)) :=
          mul_lt_mul_of_pos_left hdist hL_pos
      _ = ε := mul_div_cancel₀ _ hL_pos.ne'
  have hg_cont : ContinuousOn g (Icc (-1) 1) :=
    (by fun_prop : Continuous w).continuousOn.mul hϕ_cont
  have hcomp_eq :
      intervalIntegral.compositeTrapezoidal g (-1) 1 N =
        (1 / (k' : ℝ) ^ 2) *
          ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
              vxx (x₀ - (l' : ℝ) * Δx) (t₀ - (k' : ℝ) * Δx) := by
    rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico g (-1) 1 hN_ne]
    simp only [intervalIntegral.trapezoidalStep_def, intervalIntegral.trapezoidalNode_def]
    have hg_neg1 : g (-1) = 0 := by simp [g, w]
    have hg_one : g 1 = 0 := by simp [g, w]
    rw [hg_neg1, hg_one, add_zero, zero_div, zero_add]
    have hN_cast : (N : ℝ) = 2 * (k' : ℝ) := by exact_mod_cast rfl
    have hstep_val : (1 - -1 : ℝ) / (N : ℝ) = 1 / (k' : ℝ) := by
      rw [hN_cast]; field_simp [hk'_pos.ne']; ring
    rw [hstep_val]
    have hsum_bij :
        ∑ m ∈ Finset.Ico 1 N, g (-1 + (m : ℝ) * (1 / (k' : ℝ))) =
          (1 / (k' : ℝ)) *
            ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
              Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                vxx (x₀ - (l' : ℝ) * Δx) (t₀ - (k' : ℝ) * Δx) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ (m : ℤ) - (k' : ℤ)) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_Icc]; omega
      · intro m₁ _ m₂ _ h; omega
      · intro l' hl'; rw [Finset.mem_Icc] at hl'
        refine ⟨(l' + (k' : ℤ)).toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩; omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        dsimp [g, w, ϕ]
        have hs : -1 + (m : ℝ) * (1 / (k' : ℝ)) = ((m : ℤ) - (k' : ℤ) : ℝ) / (k' : ℝ) := by
          push_cast; field_simp [hk'_pos.ne']; ring
        have harg : x₀ - (k' : ℝ) * Δx * (((m : ℤ) - (k' : ℤ) : ℝ) / (k' : ℝ)) =
            x₀ - (((m : ℤ) - (k' : ℤ) : ℤ) : ℝ) * Δx := by
          field_simp [hk'_pos.ne']
          push_cast; ring
        rw [hs, harg]
        have hsqrt :
            Real.sqrt (1 - (((m : ℤ) - (k' : ℤ) : ℝ) / (k' : ℝ)) ^ 2) =
              (1 / (k' : ℝ)) *
                Real.sqrt ((k' : ℝ) ^ 2 - (((m : ℤ) - (k' : ℤ) : ℤ) : ℝ) ^ 2) := by
          have h1 : 1 - (((m : ℤ) - (k' : ℤ) : ℝ) / (k' : ℝ)) ^ 2 =
              ((k' : ℝ) ^ 2 - (((m : ℤ) - (k' : ℤ) : ℤ) : ℝ) ^ 2) / (k' : ℝ) ^ 2 := by
            push_cast; field_simp [hk'_pos.ne']
          rw [h1, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hk'_pos.le]
          push_cast; ring
        rw [hsqrt]; push_cast; ring
    rw [hsum_bij]; ring
  rw [← hcomp_eq]
  have hsplit_int : ∫ s in (-1 : ℝ)..1, g s =
      ∑ m ∈ Finset.range N,
        ∫ s in intervalIntegral.trapezoidalNode (-1) 1 N m..
            intervalIntegral.trapezoidalNode (-1) 1 N (m + 1), g s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := intervalIntegral.trapezoidalNode (-1) 1 N) (n := N) (f := g) (μ := volume)
      fun m hm ↦ (hg_cont.mono (Icc_subset_Icc
        (intervalIntegral.trapezoidalNode_mem_Icc (by norm_num) hN_ne hm.le).1
        (intervalIntegral.trapezoidalNode_mem_Icc
          (by norm_num) hN_ne hm).2)).intervalIntegrable_of_Icc
        (intervalIntegral.trapezoidalNode_mono (by norm_num) N (Nat.le_succ m))
    rw [intervalIntegral.trapezoidalNode_zero,
      intervalIntegral.trapezoidalNode_self (-1) 1 hN_ne] at h
    exact h.symm
  rw [hsplit_int, intervalIntegral.compositeTrapezoidal_def, ← Finset.sum_sub_distrib]
  have hpanel_bound : ∀ m ∈ Finset.range N,
      |(∫ s in intervalIntegral.trapezoidalNode (-1) 1 N m..
            intervalIntegral.trapezoidalNode (-1) 1 N (m + 1), g s) -
          intervalIntegral.trapezoidalRule g
            (intervalIntegral.trapezoidalNode (-1) 1 N m)
            (intervalIntegral.trapezoidalNode (-1) 1 N (m + 1))| ≤
        M₀ * |(∫ s in intervalIntegral.trapezoidalNode (-1) 1 N m..
              intervalIntegral.trapezoidalNode (-1) 1 N (m + 1), w s) -
            intervalIntegral.trapezoidalRule w
              (intervalIntegral.trapezoidalNode (-1) 1 N m)
              (intervalIntegral.trapezoidalNode (-1) 1 N (m + 1))| +
          2 * M₁ * Δx / (k' : ℝ) := by
    intro m hm
    have hm_lt : m < N := Finset.mem_range.mp hm
    let aₘ := intervalIntegral.trapezoidalNode (-1) 1 N m
    let bₘ := intervalIntegral.trapezoidalNode (-1) 1 N (m + 1)
    have habₘ : aₘ ≤ bₘ := intervalIntegral.trapezoidalNode_mono (by norm_num) N (Nat.le_succ m)
    have hsubₘ : Icc aₘ bₘ ⊆ Icc (-1) 1 :=
      Icc_subset_Icc
        (intervalIntegral.trapezoidalNode_mem_Icc (by norm_num) hN_ne hm_lt.le).1
        (intervalIntegral.trapezoidalNode_mem_Icc (by norm_num) hN_ne hm_lt).2
    have hlen : bₘ - aₘ = 1 / (k' : ℝ) := by
      have h := intervalIntegral.trapezoidalNode_succ_sub (-1) 1 N m
      rw [intervalIntegral.trapezoidalStep_def] at h
      have hN_cast : (N : ℝ) = 2 * (k' : ℝ) := by exact_mod_cast rfl
      rw [hN_cast] at h
      linarith [show (1 - -1 : ℝ) / (2 * (k' : ℝ)) = 1 / (k' : ℝ) by
        field_simp [hk'_pos.ne']; ring]
    have ha_mem : aₘ ∈ Icc (-1 : ℝ) 1 :=
      intervalIntegral.trapezoidalNode_mem_Icc (by norm_num) hN_ne hm_lt.le
    have hx_a : x₀ - (k' : ℝ) * Δx * aₘ ∈ Icc (x₀ - (k' : ℝ) * Δx) (x₀ + (k' : ℝ) * Δx) :=
      ⟨by nlinarith [ha_mem.1, ha_mem.2, ht'_pos], by nlinarith [ha_mem.1, ha_mem.2, ht'_pos]⟩
    have hca : |ϕ aₘ| ≤ M₀ := hM₀ _ hx_a
    have hϕ_osc : ∀ s ∈ Icc aₘ bₘ, |ϕ s - ϕ aₘ| ≤ M₁ * Δx := fun s hs ↦ by
      have hl := hϕ_lip s aₘ (hsubₘ hs) ha_mem
      have hsal : |s - aₘ| ≤ 1 / (k' : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2]
      calc |ϕ s - ϕ aₘ|
          ≤ (M₁ * ((k' : ℝ) * Δx)) * |s - aₘ| := hl
        _ ≤ (M₁ * ((k' : ℝ) * Δx)) * (1 / (k' : ℝ)) :=
            mul_le_mul_of_nonneg_left hsal (by positivity)
        _ = M₁ * Δx := by field_simp [hk'_pos.ne']
    have hw_int : IntervalIntegrable w volume aₘ bₘ :=
      (by fun_prop : Continuous w).intervalIntegrable aₘ bₘ
    have hg_int : IntervalIntegrable g volume aₘ bₘ :=
      (hg_cont.mono hsubₘ).intervalIntegrable_of_Icc habₘ
    have hrem_int : IntervalIntegrable (fun s ↦ w s * (ϕ s - ϕ aₘ)) volume aₘ bₘ :=
      ((by fun_prop : Continuous w).continuousOn.mul
        ((hϕ_cont.mono hsubₘ).sub continuousOn_const)).intervalIntegrable_of_Icc habₘ
    have hsplit_eq :
        (∫ s in aₘ..bₘ, g s) - intervalIntegral.trapezoidalRule g aₘ bₘ =
          ϕ aₘ * ((∫ s in aₘ..bₘ, w s) - intervalIntegral.trapezoidalRule w aₘ bₘ) +
            ((∫ s in aₘ..bₘ, w s * (ϕ s - ϕ aₘ)) -
              (bₘ - aₘ) * ((w bₘ * (ϕ bₘ - ϕ aₘ)) / 2)) := by
      have hg_fun : ∀ s, g s = ϕ aₘ * w s + w s * (ϕ s - ϕ aₘ) := fun s ↦ by dsimp [g]; ring
      have hint_eq : ∫ s in aₘ..bₘ, g s =
          ϕ aₘ * (∫ s in aₘ..bₘ, w s) + ∫ s in aₘ..bₘ, w s * (ϕ s - ϕ aₘ) := by
        calc ∫ s in aₘ..bₘ, g s
            = ∫ s in aₘ..bₘ, (ϕ aₘ * w s + w s * (ϕ s - ϕ aₘ)) :=
                intervalIntegral.integral_congr fun s _ ↦ hg_fun s
          _ = (∫ s in aₘ..bₘ, ϕ aₘ * w s) + ∫ s in aₘ..bₘ, w s * (ϕ s - ϕ aₘ) :=
                intervalIntegral.integral_add (hw_int.const_mul (ϕ aₘ)) hrem_int
          _ = ϕ aₘ * (∫ s in aₘ..bₘ, w s) + ∫ s in aₘ..bₘ, w s * (ϕ s - ϕ aₘ) := by
                rw [intervalIntegral.integral_const_mul]
      rw [hint_eq, intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalRule_def]
      dsimp [g]; ring
    have hw_le_one : ∀ s, w s ≤ 1 := fun s ↦ Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg s])
    have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ Real.sqrt_nonneg _
    have hrem_int_le : |∫ s in aₘ..bₘ, w s * (ϕ s - ϕ aₘ)| ≤ M₁ * Δx / (k' : ℝ) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := aₘ) (b := bₘ)
        (C := M₁ * Δx) (f := fun s ↦ w s * (ϕ s - ϕ aₘ)) fun s hs ↦ by
          rw [uIoc_of_le habₘ] at hs
          have hs_mem : s ∈ Icc aₘ bₘ := ⟨hs.1.le, hs.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s)]
          calc w s * |ϕ s - ϕ aₘ|
              ≤ 1 * (M₁ * Δx) := mul_le_mul (hw_le_one s) (hϕ_osc s hs_mem)
                  (abs_nonneg _) zero_le_one
            _ = M₁ * Δx := one_mul _
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr habₘ), hlen] at hnorm
      exact hnorm.trans_eq (by ring)
    have hrem_trap_le : |(bₘ - aₘ) * ((w bₘ * (ϕ bₘ - ϕ aₘ)) / 2)| ≤
        M₁ * Δx / (k' : ℝ) := by
      rw [hlen, abs_mul, abs_of_pos (by positivity : 0 < 1 / (k' : ℝ)), abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg (hw_nn bₘ)]
      have hosc_b := hϕ_osc bₘ ⟨habₘ, le_rfl⟩
      calc (1 / (k' : ℝ)) * ((w bₘ * |ϕ bₘ - ϕ aₘ|) / 2)
          ≤ (1 / (k' : ℝ)) * ((1 * (M₁ * Δx)) / 2) := by
            gcongr; exact hw_le_one bₘ
        _ ≤ (1 / (k' : ℝ)) * (M₁ * Δx) := by
            have hnn : 0 ≤ M₁ * Δx := by positivity
            gcongr; linarith
        _ = M₁ * Δx / (k' : ℝ) := by ring
    have hrem_tot : |(∫ s in aₘ..bₘ, w s * (ϕ s - ϕ aₘ)) -
        (bₘ - aₘ) * ((w bₘ * (ϕ bₘ - ϕ aₘ)) / 2)| ≤
        2 * M₁ * Δx / (k' : ℝ) := by
      have h2 := abs_sub_le (∫ s in aₘ..bₘ, w s * (ϕ s - ϕ aₘ)) 0
        ((bₘ - aₘ) * ((w bₘ * (ϕ bₘ - ϕ aₘ)) / 2))
      rw [sub_zero, zero_sub, abs_neg] at h2
      have hsum : M₁ * Δx / (k' : ℝ) + M₁ * Δx / (k' : ℝ) = 2 * M₁ * Δx / (k' : ℝ) := by ring
      linarith [hrem_int_le, hrem_trap_le, hsum]
    have hmain_term : |ϕ aₘ * ((∫ s in aₘ..bₘ, w s) - intervalIntegral.trapezoidalRule w aₘ bₘ)| ≤
        M₀ * |(∫ s in aₘ..bₘ, w s) - intervalIntegral.trapezoidalRule w aₘ bₘ| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hca (abs_nonneg _)
    rw [hsplit_eq]
    exact (abs_add_le _ _).trans (add_le_add hmain_term hrem_tot)
  have hfull_w := semicircle_full_trapezoidal_error_le hk'
  have hN_cast : (N : ℝ) = 2 * (k' : ℝ) := by exact_mod_cast rfl
  calc
    |∑ m ∈ Finset.range N,
        ((∫ s in intervalIntegral.trapezoidalNode (-1) 1 N m..
            intervalIntegral.trapezoidalNode (-1) 1 N (m + 1), g s) -
          intervalIntegral.trapezoidalRule g
            (intervalIntegral.trapezoidalNode (-1) 1 N m)
            (intervalIntegral.trapezoidalNode (-1) 1 N (m + 1)))|
        ≤ ∑ m ∈ Finset.range N,
            |(∫ s in intervalIntegral.trapezoidalNode (-1) 1 N m..
                intervalIntegral.trapezoidalNode (-1) 1 N (m + 1), g s) -
              intervalIntegral.trapezoidalRule g
                (intervalIntegral.trapezoidalNode (-1) 1 N m)
                (intervalIntegral.trapezoidalNode (-1) 1 N (m + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range N,
          (M₀ * |(∫ s in intervalIntegral.trapezoidalNode (-1) 1 N m..
                intervalIntegral.trapezoidalNode (-1) 1 N (m + 1), w s) -
              intervalIntegral.trapezoidalRule w
                (intervalIntegral.trapezoidalNode (-1) 1 N m)
                (intervalIntegral.trapezoidalNode (-1) 1 N (m + 1))| +
            2 * M₁ * Δx / (k' : ℝ)) :=
          Finset.sum_le_sum hpanel_bound
    _ = M₀ * ∑ m ∈ Finset.range (2 * k'),
            |(∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * k') m..
                intervalIntegral.trapezoidalNode (-1) 1 (2 * k') (m + 1), w s) -
              intervalIntegral.trapezoidalRule w
                (intervalIntegral.trapezoidalNode (-1) 1 (2 * k') m)
                (intervalIntegral.trapezoidalNode (-1) 1 (2 * k') (m + 1))| +
          (N : ℝ) * (2 * M₁ * Δx / (k' : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
    _ ≤ M₀ * (4 / ((k' : ℝ) * Real.sqrt (k' : ℝ))) + (2 * (k' : ℝ)) * (2 * M₁ * Δx / (k' : ℝ)) := by
          rw [hN_cast]
          gcongr
    _ = 4 * M₀ / ((k' : ℝ) * Real.sqrt (k' : ℝ)) + 4 * M₁ * Δx := by
          field_simp [hk'_pos.ne']; ring

/-- Uniform first-order $O(\Delta t + \Delta x)$ convergence bound for the nondimensional
light-cone quadrature operator `fdIntegralApproxFromVxx`: if $v_{xx}$ is bounded by $M_0$,
Lipschitz in space with constant $M_1$, and Lipschitz in time with constant $M_2$ on the causal
box $[-(A + T), A + T] \times [0, T]$, then on every grid point
$(l \Delta x, k \Delta t)$ with $|l| \Delta x \le A$, $k \Delta t \le T$, $\Delta t = \Delta x > 0$,
$$|\Phi_{\mathrm{nd}}[v](l \Delta x, k \Delta t) - F_{l, k}(v_{xx})| \le
\left(\frac{3 \pi}{4} M_0 + 12 M_0 + \left(\frac{\pi}{2} + 4\right) T M_1 +
  \frac{\pi}{2} T M_2\right) \Delta x.$$ -/
theorem nondimLightConeOpReal_sub_fdIntegralApproxFromVxx_le {v : ℝ → ℝ → ℝ}
    {A T M₀ M₁ M₂ Δx Δt : ℝ} {l : ℤ} {k : ℕ}
    (hΔx : 0 < Δx) (hstep : Δt = Δx) (hx : |(l : ℝ) * Δx| ≤ A) (ht : (k : ℝ) * Δt ≤ T)
    (hv_xx_cont : Continuous (Function.uncurry (spatialSecondDerivReal v)))
    (hM₀ : ∀ x ∈ Icc (-(A + T)) (A + T), ∀ t ∈ Icc 0 T,
      |spatialSecondDerivReal v x t| ≤ M₀)
    (hM₁ : ∀ x₁ x₂, x₁ ∈ Icc (-(A + T)) (A + T) → x₂ ∈ Icc (-(A + T)) (A + T) →
      ∀ t ∈ Icc 0 T, |spatialSecondDerivReal v x₁ t - spatialSecondDerivReal v x₂ t| ≤
        M₁ * |x₁ - x₂|)
    (hM₂ : ∀ x ∈ Icc (-(A + T)) (A + T), ∀ t₁ t₂, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |spatialSecondDerivReal v x t₁ - spatialSecondDerivReal v x t₂| ≤ M₂ * |t₁ - t₂|) :
    |nondimLightConeOpReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
        fdIntegralApproxFromVxx (spatialSecondDerivReal v) Δx Δt l k| ≤
      ((Real.pi / 4 + 12) * M₀ + ((Real.pi / 2 + 4) * T * M₁ + (Real.pi / 2) * T * M₂)) *
        Δx := by
  have hk_nn : 0 ≤ (k : ℝ) * Δt := mul_nonneg (Nat.cast_nonneg k) (hstep ▸ hΔx.le)
  have hT_nn : 0 ≤ T := hk_nn.trans ht
  have hx_mem : (l : ℝ) * Δx ∈ Icc (-(A + T)) (A + T) := by
    rw [abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  have ht_mem : (k : ℝ) * Δt ∈ Icc 0 T := ⟨hk_nn, ht⟩
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ ((l : ℝ) * Δx) hx_mem ((k : ℝ) * Δt) ht_mem)
  let vxx := spatialSecondDerivReal v
  let x₀ : ℝ := (l : ℝ) * Δx
  let t₀ : ℝ := (k : ℝ) * Δt
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [Nat.cast_zero, zero_mul, nondimLightConeOpReal_def, lightConeOpReal_zero_time, zero_sub,
      abs_neg, fdIntegralApproxFromVxx_def]
    simp only [Nat.cast_zero, zero_mul, Nat.zero_sub, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
      Finset.sum_empty, mul_zero, add_zero]
    rw [hstep, abs_mul, abs_of_pos (by positivity : 0 < Real.pi * Δx / 4)]
    have htip0 := hM₀ ((l : ℝ) * Δx) hx_mem 0 ⟨le_rfl, hT_nn⟩
    have hterm1 : (Real.pi * Δx / 4) * |vxx ((l : ℝ) * Δx) 0| ≤
        (Real.pi / 4) * M₀ * Δx := by
      calc (Real.pi * Δx / 4) * |vxx ((l : ℝ) * Δx) 0|
          ≤ (Real.pi * Δx / 4) * M₀ := mul_le_mul_of_nonneg_left htip0 (by positivity)
        _ = (Real.pi / 4) * M₀ * Δx := by ring
    have hT_M₁ : 0 ≤ T * M₁ := by
      rcases eq_or_lt_of_le hT_nn with rfl | hT_pos
      · simp
      · have hAT_pos : 0 < A + T := by linarith [abs_nonneg ((l : ℝ) * Δx), hT_pos]
        refine mul_nonneg hT_pos.le (le_of_not_gt fun hM1 ↦ ?_)
        have h1 := hM₁ 0 (min 1 (A + T))
          ⟨by linarith, by linarith⟩
          ⟨by linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) hAT_pos.le], min_le_right _ _⟩
          0 ⟨le_rfl, hT_nn⟩
        have hpos : 0 < |0 - min 1 (A + T)| := by
          rw [zero_sub, abs_neg, abs_of_pos (lt_min zero_lt_one hAT_pos)]
          exact lt_min zero_lt_one hAT_pos
        linarith [abs_nonneg (vxx 0 0 - vxx (min 1 (A + T)) 0), mul_neg_of_neg_of_pos hM1 hpos]
    have hT_M₂ : 0 ≤ T * M₂ := by
      rcases eq_or_lt_of_le hT_nn with rfl | hT_pos
      · simp
      · refine mul_nonneg hT_pos.le (le_of_not_gt fun hM2 ↦ ?_)
        have h2 := hM₂ ((l : ℝ) * Δx) hx_mem 0 T ⟨le_rfl, hT_nn⟩ ⟨hT_nn, le_rfl⟩
        have hpos : 0 < |0 - T| := by rw [zero_sub, abs_neg, abs_of_pos hT_pos]; exact hT_pos
        linarith [abs_nonneg (vxx ((l : ℝ) * Δx) 0 - vxx ((l : ℝ) * Δx) T),
          mul_neg_of_neg_of_pos hM2 hpos]
    have hrest : 0 ≤
        (12 * M₀ + ((Real.pi / 2 + 4) * (T * M₁) + (Real.pi / 2) * (T * M₂))) * Δx := by
      have : 0 ≤ Real.pi / 2 + 4 := by positivity
      exact mul_nonneg (add_nonneg (by positivity) (add_nonneg (mul_nonneg this hT_M₁)
        (mul_nonneg (by positivity) hT_M₂))) hΔx.le
    linarith
  · have hT_pos : 0 < T := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hk_pos) (hstep ▸ hΔx)) ht
    have hAT_pos : 0 < A + T := by linarith [abs_nonneg ((l : ℝ) * Δx), hT_pos]
    have hM₁_nn : 0 ≤ M₁ := le_of_not_gt fun hM1 ↦ by
      have h1 := hM₁ 0 (min 1 (A + T)) ⟨by linarith, by linarith⟩
        ⟨by linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) hAT_pos.le], min_le_right _ _⟩
        ((k : ℝ) * Δt) ht_mem
      have hpos : 0 < |0 - min 1 (A + T)| := by
        rw [zero_sub, abs_neg, abs_of_pos (lt_min zero_lt_one hAT_pos)]
        exact lt_min zero_lt_one hAT_pos
      linarith [abs_nonneg (spatialSecondDerivReal v 0 ((k : ℝ) * Δt) -
        spatialSecondDerivReal v (min 1 (A + T)) ((k : ℝ) * Δt)), mul_neg_of_neg_of_pos hM1 hpos]
    have hM₂_nn : 0 ≤ M₂ := le_of_not_gt fun hM2 ↦ by
      have h2 := hM₂ ((l : ℝ) * Δx) hx_mem 0 T ⟨le_rfl, hT_nn⟩ ⟨hT_nn, le_rfl⟩
      have hpos : 0 < |0 - T| := by rw [zero_sub, abs_neg, abs_of_pos hT_pos]; exact hT_pos
      linarith [abs_nonneg (spatialSecondDerivReal v ((l : ℝ) * Δx) 0 -
        spatialSecondDerivReal v ((l : ℝ) * Δx) T), mul_neg_of_neg_of_pos hM2 hpos]
    let φ : ℝ → ℝ := fun t' ↦
      if t' = 0 then (Real.pi / 2) * vxx x₀ t₀
      else (1 / t' ^ 2) * ∫ x' in (-t')..t', Real.sqrt (t' ^ 2 - x' ^ 2) * vxx (x₀ - x') (t₀ - t')
    have hφ_cont : ContinuousOn φ (Icc 0 t₀) := by
      intro t' ht'
      by_cases ht0 : t' = 0
      · subst ht0
        have htend := tendsto_coneTip_slice hv_xx_cont x₀ t₀
        have ht₀_pos : 0 < t₀ := mul_pos (Nat.cast_pos.mpr hk_pos) (hstep ▸ hΔx)
        rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE ht₀_pos]
        refine continuousWithinAt_Ioi_iff_Ici.mp ?_
        have hφ0 : φ 0 = (Real.pi / 2) * vxx x₀ t₀ := by simp [φ]
        rw [ContinuousWithinAt, hφ0]
        refine htend.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        simp [φ, hs.ne', vxx]
      · have ht'_pos : 0 < t' := lt_of_le_of_ne ht'.1 (Ne.symm ht0)
        have hψ_cont : ContinuousAt
            (fun s ↦ ∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) * vxx (x₀ - s * u) (t₀ - s)) t' := by
          let K' : Set (ℝ × ℝ) := Icc (x₀ - (t' + 1)) (x₀ + (t' + 1)) ×ˢ
            Icc (t₀ - (t' + 1)) (t₀ + (t' + 1))
          obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc (s := Icc (x₀ - (t' + 1))
            (x₀ + (t' + 1))) (t := Icc (t₀ - (t' + 1))
              (t₀ + (t' + 1)))).exists_bound_of_continuousOn hv_xx_cont.continuousOn
          refine intervalIntegral.continuousAt_of_dominated_interval
            (F := fun s u ↦ Real.sqrt (1 - u ^ 2) * vxx (x₀ - s * u) (t₀ - s))
            (bound := fun _ ↦ max B 0) ?_ ?_ intervalIntegrable_const ?_
          · refine Eventually.of_forall fun s ↦ Continuous.aestronglyMeasurable ?_
            have hc : Continuous (fun u : ℝ ↦ vxx (x₀ - s * u) (t₀ - s)) :=
              hv_xx_cont.comp ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk
                continuous_const)
            exact (by fun_prop : Continuous fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)).mul hc
          · filter_upwards [Metric.ball_mem_nhds t' zero_lt_one] with s hs
            refine Eventually.of_forall fun u hu ↦ ?_
            rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
            rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
            have hs_abs : |s| ≤ t' + 1 :=
              abs_le.mpr ⟨by linarith [ht'_pos, hs.1], by linarith [hs.2]⟩
            have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2⟩
            have hsu : |s * u| ≤ t' + 1 := by
              rw [abs_mul]
              calc |s| * |u| ≤ (t' + 1) * 1 :=
                    mul_le_mul hs_abs hu_abs (abs_nonneg _) (by positivity)
                _ = t' + 1 := mul_one _
            rw [abs_le] at hsu
            have hmem : (x₀ - s * u, t₀ - s) ∈ K' :=
              ⟨⟨by linarith, by linarith⟩,
                ⟨by linarith [hs.1, ht'_pos], by linarith [hs.2, ht'_pos]⟩⟩
            have hrt : Real.sqrt (1 - u ^ 2) ≤ 1 :=
              Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg u])
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.norm_eq_abs]
            calc Real.sqrt (1 - u ^ 2) * ‖Function.uncurry vxx (x₀ - s * u, t₀ - s)‖
                ≤ 1 * max B 0 := mul_le_mul hrt ((hB _ hmem).trans (le_max_left B 0))
                    (norm_nonneg _) zero_le_one
              _ = max B 0 := one_mul _
          · refine Eventually.of_forall fun u _ ↦ ?_
            have hc : Continuous (fun s : ℝ ↦ vxx (x₀ - s * u) (t₀ - s)) :=
              hv_xx_cont.comp ((continuous_const.sub (continuous_id.mul continuous_const)).prodMk
                (continuous_const.sub continuous_id))
            exact continuous_const.continuousAt.mul hc.continuousAt
        have hcongr : φ =ᶠ[𝓝 t'] fun s ↦
            ∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) * vxx (x₀ - s * u) (t₀ - s) := by
          filter_upwards [Ioi_mem_nhds ht'_pos] with s (hs : 0 < s)
          simp only [φ, hs.ne', ↓reduceIte]
          exact coneSliceIntegral_eq_unit_interval vxx x₀ t₀ hs
        exact (hψ_cont.congr hcongr.symm).continuousWithinAt
    have hnondim_eq : nondimLightConeOpReal v x₀ t₀ = ∫ t' in (0 : ℝ)..t₀, φ t' := by
      rw [nondimLightConeOpReal_def, lightConeOpReal_def]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t' ht' _
      have ht0 : t' ≠ 0 := ht'
      simp [φ, ht0, vxx]
    have hstep_pos : 0 < Δt := hstep ▸ hΔx
    have hsplit_t : ∫ t' in (0 : ℝ)..t₀, φ t' =
        ∑ m ∈ Finset.range k, ∫ t' in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt), φ t' := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun m : ℕ ↦ (m : ℝ) * Δt) (n := k) (f := φ) (μ := volume)
        fun m hm ↦ (hφ_cont.mono (Icc_subset_Icc (by positivity) (by
          have : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
          dsimp [t₀]; nlinarith))).intervalIntegrable_of_Icc (by
            have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
            nlinarith)
      simpa [t₀] using h.symm
    have hφ_bd : ∀ t' ∈ Icc 0 t₀, |φ t'| ≤ (Real.pi / 2) * M₀ := by
      intro t' ht'
      by_cases ht0 : t' = 0
      · subst ht0
        simp only [φ, ↓reduceIte, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
        exact mul_le_mul_of_nonneg_left (hM₀ x₀ hx_mem t₀ ht_mem) (by positivity)
      · have ht'_pos : 0 < t' := lt_of_le_of_ne ht'.1 (Ne.symm ht0)
        simp only [φ, ht0, ↓reduceIte]
        rw [coneSliceIntegral_eq_unit_interval vxx x₀ t₀ ht'_pos]
        have hf_int : IntervalIntegrable
            (fun s ↦ Real.sqrt (1 - s ^ 2) * vxx (x₀ - t' * s) (t₀ - t')) volume (-1) 1 :=
          ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)).mul
            (hv_xx_cont.comp ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk
              continuous_const))).intervalIntegrable (-1) 1
        have hdom_int : IntervalIntegrable (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2) * M₀)
            volume (-1) 1 :=
          (by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2) * M₀).intervalIntegrable
            (-1) 1
        have hle_dom : ∫ s in (-1 : ℝ)..1,
              Real.sqrt (1 - s ^ 2) * vxx (x₀ - t' * s) (t₀ - t') ≤
            (Real.pi / 2) * M₀ := by
          have h := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hf_int hdom_int
            fun s hs ↦ by
              have hs_abs : |s| ≤ 1 := abs_le.mpr hs
              have hts : |t' * s| ≤ T := by
                rw [abs_mul, abs_of_pos ht'_pos]
                nlinarith [ht'.2, ht, hs_abs]
              rw [abs_le] at hts
              have hx_s : x₀ - t' * s ∈ Icc (-(A + T)) (A + T) := by
                rw [abs_le] at hx
                exact ⟨by linarith [ht'.2, ht], by linarith [ht'.2, ht]⟩
              have ht_s : t₀ - t' ∈ Icc 0 T := ⟨by linarith [ht'.2], by linarith [ht'.1, ht]⟩
              exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM₀ _ hx_s _ ht_s))
                (Real.sqrt_nonneg _)
          simpa [intervalIntegral.integral_mul_const, integral_sqrt_one_sub_sq] using h
        have hge_dom : -((Real.pi / 2) * M₀) ≤
            ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) * vxx (x₀ - t' * s) (t₀ - t') := by
          have h := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
            hdom_int.neg hf_int fun s hs ↦ by
              have hs_abs : |s| ≤ 1 := abs_le.mpr hs
              have hts : |t' * s| ≤ T := by
                rw [abs_mul, abs_of_pos ht'_pos]
                nlinarith [ht'.2, ht, hs_abs]
              rw [abs_le] at hts
              have hx_s : x₀ - t' * s ∈ Icc (-(A + T)) (A + T) := by
                rw [abs_le] at hx
                exact ⟨by linarith [ht'.2, ht], by linarith [ht'.2, ht]⟩
              have ht_s : t₀ - t' ∈ Icc 0 T := ⟨by linarith [ht'.2], by linarith [ht'.1, ht]⟩
              have hneg : -M₀ ≤ vxx (x₀ - t' * s) (t₀ - t') :=
                neg_le_of_abs_le (hM₀ _ hx_s _ ht_s)
              simpa [neg_mul] using mul_le_mul_of_nonneg_left hneg (Real.sqrt_nonneg _)
          simpa [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const,
            integral_sqrt_one_sub_sq] using h
        exact abs_le.mpr ⟨hge_dom, hle_dom⟩
    have hφ_lip : ∀ t₁ t₂, t₁ ∈ Icc 0 t₀ → t₂ ∈ Icc 0 t₀ →
        |φ t₁ - φ t₂| ≤ (Real.pi / 2) * (M₁ + M₂) * |t₁ - t₂| := by
      intro t₁ t₂ ht₁ ht₂
      let ψ : ℝ → ℝ := fun r ↦
        ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) * vxx (x₀ - r * s) (t₀ - r)
      have hφ_eq_ψ : ∀ r ∈ Icc 0 t₀, φ r = ψ r := fun r hr ↦ by
        by_cases hr0 : r = 0
        · subst hr0
          simp [φ, ψ, intervalIntegral.integral_mul_const, integral_sqrt_one_sub_sq]
        · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
          simp only [φ, hr0, ↓reduceIte]
          exact coneSliceIntegral_eq_unit_interval vxx x₀ t₀ hr_pos
      rw [hφ_eq_ψ t₁ ht₁, hφ_eq_ψ t₂ ht₂]
      dsimp [ψ]
      have hψ_sub :
          (∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) * vxx (x₀ - t₁ * s) (t₀ - t₁)) -
            (∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) * vxx (x₀ - t₂ * s) (t₀ - t₂)) =
          ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) *
            (vxx (x₀ - t₁ * s) (t₀ - t₁) - vxx (x₀ - t₂ * s) (t₀ - t₂)) := by
        have h1 : IntervalIntegrable
            (fun s ↦ Real.sqrt (1 - s ^ 2) * vxx (x₀ - t₁ * s) (t₀ - t₁)) volume (-1) 1 :=
          ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)).mul
            (hv_xx_cont.comp ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk
              continuous_const))).intervalIntegrable (-1) 1
        have h2 : IntervalIntegrable
            (fun s ↦ Real.sqrt (1 - s ^ 2) * vxx (x₀ - t₂ * s) (t₀ - t₂)) volume (-1) 1 :=
          ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)).mul
            (hv_xx_cont.comp ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk
              continuous_const))).intervalIntegrable (-1) 1
        rw [← intervalIntegral.integral_sub h1 h2]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        ring
      rw [hψ_sub]
      have hdiff_pt : ∀ s ∈ Icc (-1 : ℝ) 1,
          |vxx (x₀ - t₁ * s) (t₀ - t₁) - vxx (x₀ - t₂ * s) (t₀ - t₂)| ≤
            (M₁ + M₂) * |t₁ - t₂| := fun s hs ↦ by
        have hs_abs : |s| ≤ 1 := abs_le.mpr hs
        have hx1 : x₀ - t₁ * s ∈ Icc (-(A + T)) (A + T) := by
          rw [abs_le] at hx
          have : |t₁ * s| ≤ T := by
            rw [abs_mul, abs_of_nonneg ht₁.1]
            calc t₁ * |s| ≤ t₀ * 1 := mul_le_mul ht₁.2 hs_abs (abs_nonneg s) (ht₁.1.trans ht₁.2)
              _ ≤ T := by dsimp [t₀]; linarith
          rw [abs_le] at this
          exact ⟨by linarith, by linarith⟩
        have hx2 : x₀ - t₂ * s ∈ Icc (-(A + T)) (A + T) := by
          rw [abs_le] at hx
          have : |t₂ * s| ≤ T := by
            rw [abs_mul, abs_of_nonneg ht₂.1]
            calc t₂ * |s| ≤ t₀ * 1 := mul_le_mul ht₂.2 hs_abs (abs_nonneg s) (ht₂.1.trans ht₂.2)
              _ ≤ T := by dsimp [t₀]; linarith
          rw [abs_le] at this
          exact ⟨by linarith, by linarith⟩
        have ht1s : t₀ - t₁ ∈ Icc 0 T := ⟨by linarith [ht₁.2], by linarith [ht₁.1, ht]⟩
        have ht2s : t₀ - t₂ ∈ Icc 0 T := ⟨by linarith [ht₂.2], by linarith [ht₂.1, ht]⟩
        have hsp := hM₁ _ _ hx1 hx2 _ ht1s
        have htm := hM₂ _ hx2 _ _ ht1s ht2s
        have hs1 : |(x₀ - t₁ * s) - (x₀ - t₂ * s)| ≤ |t₁ - t₂| := by
          rw [show (x₀ - t₁ * s) - (x₀ - t₂ * s) = -((t₁ - t₂) * s) by ring, abs_neg, abs_mul]
          calc |t₁ - t₂| * |s| ≤ |t₁ - t₂| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr hs)
                  (abs_nonneg _)
            _ = |t₁ - t₂| := mul_one _
        have htd : |(t₀ - t₁) - (t₀ - t₂)| = |t₁ - t₂| := by
          rw [show (t₀ - t₁) - (t₀ - t₂) = -(t₁ - t₂) by ring, abs_neg]
        calc |vxx (x₀ - t₁ * s) (t₀ - t₁) - vxx (x₀ - t₂ * s) (t₀ - t₂)|
            ≤ |vxx (x₀ - t₁ * s) (t₀ - t₁) - vxx (x₀ - t₂ * s) (t₀ - t₁)| +
                |vxx (x₀ - t₂ * s) (t₀ - t₁) - vxx (x₀ - t₂ * s) (t₀ - t₂)| := abs_sub_le _ _ _
          _ ≤ M₁ * |(x₀ - t₁ * s) - (x₀ - t₂ * s)| + M₂ * |(t₀ - t₁) - (t₀ - t₂)| :=
                add_le_add hsp htm
          _ ≤ M₁ * |t₁ - t₂| + M₂ * |t₁ - t₂| := by
                rw [htd]
                gcongr
          _ = (M₁ + M₂) * |t₁ - t₂| := by ring
      let B := (M₁ + M₂) * |t₁ - t₂|
      have hdiff_int : IntervalIntegrable (fun s ↦ Real.sqrt (1 - s ^ 2) *
            (vxx (x₀ - t₁ * s) (t₀ - t₁) - vxx (x₀ - t₂ * s) (t₀ - t₂))) volume (-1) 1 :=
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)).mul
          ((hv_xx_cont.comp ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk
            continuous_const)).sub
            (hv_xx_cont.comp ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk
              continuous_const)))).intervalIntegrable (-1) 1
      have hdom_int : IntervalIntegrable (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2) * B) volume (-1) 1 :=
        (by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2) * B).intervalIntegrable
          (-1) 1
      have hle_dom :
          ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) *
              (vxx (x₀ - t₁ * s) (t₀ - t₁) - vxx (x₀ - t₂ * s) (t₀ - t₂)) ≤
            (Real.pi / 2) * B := by
        have h := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hdiff_int hdom_int
          fun s hs ↦ mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hdiff_pt s hs))
            (Real.sqrt_nonneg _)
        simpa [intervalIntegral.integral_mul_const, integral_sqrt_one_sub_sq] using h
      have hge_dom : -((Real.pi / 2) * B) ≤
          ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) *
            (vxx (x₀ - t₁ * s) (t₀ - t₁) - vxx (x₀ - t₂ * s) (t₀ - t₂)) := by
        have h := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hdom_int.neg
          hdiff_int fun s hs ↦ by
            have hneg := neg_le_of_abs_le (hdiff_pt s hs)
            simpa [neg_mul] using mul_le_mul_of_nonneg_left hneg (Real.sqrt_nonneg _)
        simpa [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const,
          integral_sqrt_one_sub_sq] using h
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have htrap_t :
        |nondimLightConeOpReal v x₀ t₀ - intervalIntegral.compositeTrapezoidal φ 0 t₀ k| ≤
          ((Real.pi / 2) * T * (M₁ + M₂)) * Δx := by
      rw [hnondim_eq, hsplit_t, intervalIntegral.compositeTrapezoidal_def, ← Finset.sum_sub_distrib]
      have hpanel_t : ∀ m ∈ Finset.range k,
          |(∫ t' in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt), φ t') -
              intervalIntegral.trapezoidalRule φ
                (intervalIntegral.trapezoidalNode 0 t₀ k m)
                (intervalIntegral.trapezoidalNode 0 t₀ k (m + 1))| ≤
            ((Real.pi / 2) * (M₁ + M₂) * Δt) * Δt := by
        intro m hm
        have hm_lt : m < k := Finset.mem_range.mp hm
        have hnode_m : intervalIntegral.trapezoidalNode 0 t₀ k m = (m : ℝ) * Δt := by
          simp only [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def,
            sub_zero, zero_add, t₀]
          field_simp [Nat.cast_ne_zero.mpr hk_pos.ne']
        have hnode_m1 : intervalIntegral.trapezoidalNode 0 t₀ k (m + 1) =
            ((m + 1 : ℕ) : ℝ) * Δt := by
          simp only [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def,
            sub_zero, zero_add, t₀]
          field_simp [Nat.cast_ne_zero.mpr hk_pos.ne']
        rw [hnode_m, hnode_m1]
        let a := (m : ℝ) * Δt
        let b := ((m + 1 : ℕ) : ℝ) * Δt
        have hab : a ≤ b := by
          have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          dsimp [a, b]; nlinarith [hstep_pos]
        have ha_mem : a ∈ Icc 0 t₀ := ⟨by dsimp [a]; positivity, by
          have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_lt.le
          dsimp [a, t₀]; nlinarith [hstep_pos]⟩
        have hb_mem : b ∈ Icc 0 t₀ := ⟨by dsimp [b]; positivity, by
          have : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_lt
          dsimp [b, t₀]; nlinarith [hstep_pos]⟩
        have hsub : Icc a b ⊆ Icc 0 t₀ := Icc_subset_Icc ha_mem.1 hb_mem.2
        have hlen : b - a = Δt := by dsimp [a, b]; push_cast; ring
        have hφ_int : IntervalIntegrable φ volume a b :=
          (hφ_cont.mono hsub).intervalIntegrable_of_Icc hab
        have hrewrite :
            (∫ t' in a..b, φ t') - (b - a) * ((φ a + φ b) / 2) =
              ∫ t' in a..b, (φ t' - (φ a + φ b) / 2) := by
          rw [intervalIntegral.integral_sub hφ_int intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul]
        change |(∫ t' in a..b, φ t') - intervalIntegral.trapezoidalRule φ a b| ≤
          ((Real.pi / 2) * (M₁ + M₂) * Δt) * Δt
        rw [intervalIntegral.trapezoidalRule_def,
          show (b - a) / 2 * (φ a + φ b) = (b - a) * ((φ a + φ b) / 2) by ring, hrewrite]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
          (C := (Real.pi / 2) * (M₁ + M₂) * Δt) (f := fun t' ↦ φ t' - (φ a + φ b) / 2)
          fun t' ht' ↦ by
            rw [uIoc_of_le hab] at ht'
            have ht'_mem : t' ∈ Icc 0 t₀ := hsub ⟨ht'.1.le, ht'.2⟩
            have h1 := hφ_lip t' a ht'_mem ha_mem
            have h2 := hφ_lip t' b ht'_mem hb_mem
            have hta : |t' - a| ≤ Δt := by
              rw [abs_of_nonneg (sub_nonneg.mpr ht'.1.le)]; linarith [ht'.2, hlen]
            have htb : |t' - b| ≤ Δt := by
              rw [abs_of_nonpos (sub_nonpos.mpr ht'.2)]; linarith [ht'.1, hlen]
            have h1' : |φ t' - φ a| ≤ (Real.pi / 2) * (M₁ + M₂) * Δt :=
              h1.trans (mul_le_mul_of_nonneg_left hta (by positivity))
            have h2' : |φ t' - φ b| ≤ (Real.pi / 2) * (M₁ + M₂) * Δt :=
              h2.trans (mul_le_mul_of_nonneg_left htb (by positivity))
            rw [Real.norm_eq_abs, show φ t' - (φ a + φ b) / 2 =
                ((φ t' - φ a) + (φ t' - φ b)) / 2 by ring, abs_div,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_add_le (φ t' - φ a) (φ t' - φ b)]
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), hlen] at hnorm
        exact hnorm
      calc
        |∑ m ∈ Finset.range k,
            ((∫ t' in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt), φ t') -
              intervalIntegral.trapezoidalRule φ
                (intervalIntegral.trapezoidalNode 0 t₀ k m)
                (intervalIntegral.trapezoidalNode 0 t₀ k (m + 1)))|
            ≤ ∑ m ∈ Finset.range k,
                |(∫ t' in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt), φ t') -
                  intervalIntegral.trapezoidalRule φ
                    (intervalIntegral.trapezoidalNode 0 t₀ k m)
                    (intervalIntegral.trapezoidalNode 0 t₀ k (m + 1))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.range k, ((Real.pi / 2) * (M₁ + M₂) * Δt) * Δt :=
              Finset.sum_le_sum hpanel_t
        _ = (k : ℝ) * (((Real.pi / 2) * (M₁ + M₂) * Δt) * Δt) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = (Real.pi / 2) * ((k : ℝ) * Δt) * (M₁ + M₂) * Δt := by ring
        _ ≤ (Real.pi / 2) * T * (M₁ + M₂) * Δx := by
              rw [hstep]
              have hnn : 0 ≤ (Real.pi / 2) * (M₁ + M₂) * Δx := by positivity
              calc (Real.pi / 2) * ((k : ℝ) * Δx) * (M₁ + M₂) * Δx
                  = ((k : ℝ) * Δx) * ((Real.pi / 2) * (M₁ + M₂) * Δx) := by ring
                _ ≤ T * ((Real.pi / 2) * (M₁ + M₂) * Δx) :=
                    mul_le_mul_of_nonneg_right (hstep ▸ ht) hnn
                _ = (Real.pi / 2) * T * (M₁ + M₂) * Δx := by ring
    have hcomp_t :
        intervalIntegral.compositeTrapezoidal φ 0 t₀ k =
          Δt * (φ 0 / 2 + φ t₀ / 2 + ∑ k' ∈ Finset.Icc 1 (k - 1), φ ((k' : ℝ) * Δt)) := by
      rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico φ 0 t₀ hk_pos.ne']
      simp only [intervalIntegral.trapezoidalStep_def, intervalIntegral.trapezoidalNode_def,
        sub_zero, zero_add]
      have hstep_val : t₀ / (k : ℝ) = Δt := by
        dsimp [t₀]; field_simp [Nat.cast_ne_zero.mpr hk_pos.ne']
      rw [hstep_val]
      have hsum_Ico :
          ∑ k' ∈ Finset.Ico 1 k, φ ((k' : ℝ) * Δt) =
            ∑ k' ∈ Finset.Icc 1 (k - 1), φ ((k' : ℝ) * Δt) := by
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext x; simp; omega
      rw [hsum_Ico]
      ring
    have hquad_slices :
        |intervalIntegral.compositeTrapezoidal φ 0 t₀ k -
            fdIntegralApproxFromVxx vxx Δx Δt l k| ≤
          ((Real.pi / 4) * M₀ + 12 * M₀ + 4 * T * M₁) * Δx := by
      rw [hcomp_t, fdIntegralApproxFromVxx_def]
      have hφ0 : φ 0 = (Real.pi / 2) * vxx ((l : ℝ) * Δx) ((k : ℝ) * Δt) := by
        simp [φ, x₀, t₀]
      have hdiff_eq :
          Δt * (φ 0 / 2 + φ t₀ / 2 + ∑ k' ∈ Finset.Icc 1 (k - 1), φ ((k' : ℝ) * Δt)) -
            ((Real.pi * Δt / 4) * vxx ((l : ℝ) * Δx) ((k : ℝ) * Δt) +
              Δx * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), (1 / (k' : ℝ) ^ 2) *
                ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
                  Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                    vxx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt)) =
          Δt * (φ t₀ / 2) +
            Δx * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
              (φ ((k' : ℝ) * Δt) - (1 / (k' : ℝ) ^ 2) *
                ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
                  Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                    vxx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt)) := by
        rw [hφ0, hstep, Finset.sum_sub_distrib, mul_sub]; ring
      rw [hdiff_eq]
      have htop_le : |Δt * (φ t₀ / 2)| ≤ (Real.pi / 4) * M₀ * Δx := by
        rw [abs_mul, abs_of_pos hstep_pos, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hstep]
        have hbd := hφ_bd t₀ ⟨hk_nn, le_rfl⟩
        calc Δx * (|φ t₀| / 2) ≤ Δx * (((Real.pi / 2) * M₀) / 2) := by gcongr
          _ = (Real.pi / 4) * M₀ * Δx := by ring
      have hslice_le : ∀ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
          |φ ((k' : ℝ) * Δt) - (1 / (k' : ℝ) ^ 2) *
              ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
                Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                  vxx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt)| ≤
            4 * M₀ / ((k' : ℝ) * Real.sqrt (k' : ℝ)) + 4 * M₁ * Δx := by
        intro k' hk'
        rw [Finset.mem_Icc] at hk'
        have hk'_pos : 0 < k' := hk'.1
        have hk'_ne : (k' : ℝ) * Δt ≠ 0 := (mul_pos (Nat.cast_pos.mpr hk'_pos) hstep_pos).ne'
        have hk'_x_ne : (k' : ℝ) * Δx ≠ 0 := hstep ▸ hk'_ne
        have hk'_le_k : k' ≤ k := by omega
        have ht_sub : t₀ - (k' : ℝ) * Δx = ((k - k' : ℤ) : ℝ) * Δt := by
          dsimp [t₀]
          rw [hstep, show ((k - k' : ℤ) : ℝ) = (k : ℝ) - (k' : ℝ) by push_cast; ring]; ring
        have hx_sub : ∀ l' : ℤ, x₀ - (l' : ℝ) * Δx = ((l - l' : ℤ) : ℝ) * Δx := fun l' ↦ by
          dsimp [x₀]; push_cast; ring
        have hk'_T : (k' : ℝ) * Δx ≤ T := by
          have hk'_le : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'_le_k
          calc (k' : ℝ) * Δx ≤ (k : ℝ) * Δx := mul_le_mul_of_nonneg_right hk'_le hΔx.le
            _ = (k : ℝ) * Δt := by rw [hstep]
            _ ≤ T := ht
        have ht_in : t₀ - (k' : ℝ) * Δx ∈ Icc 0 T := by
          refine ⟨?_, ?_⟩
          · dsimp [t₀]; rw [← hstep]
            have hk'_le : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'_le_k
            nlinarith [hΔx.le]
          · linarith [hk_nn, mul_nonneg (Nat.cast_nonneg k') hΔx.le, ht]
        have hx_box : ∀ x ∈ Icc (x₀ - (k' : ℝ) * Δx) (x₀ + (k' : ℝ) * Δx),
            x ∈ Icc (-(A + T)) (A + T) := fun x hx' ↦ by
          rw [abs_le] at hx
          exact ⟨by linarith [hx'.1, hk'_T], by linarith [hx'.2, hk'_T]⟩
        have hslice := abs_coneSlice_sub_quad_le hk'_pos hΔx
          (vxx := vxx) (x₀ := x₀) (t₀ := t₀) (M₀ := M₀) (M₁ := M₁)
          (fun x hx' ↦ hM₀ x (hx_box x hx') _ ht_in)
          (fun x₁ x₂ hx₁ hx₂ ↦ hM₁ x₁ x₂ (hx_box x₁ hx₁) (hx_box x₂ hx₂) _ ht_in)
        have hφ_eq : φ ((k' : ℝ) * Δt) =
            (1 / ((k' : ℝ) * Δx) ^ 2) *
              ∫ x' in (-(k' : ℝ) * Δx)..((k' : ℝ) * Δx),
                Real.sqrt (((k' : ℝ) * Δx) ^ 2 - x' ^ 2) *
                  vxx (x₀ - x') (t₀ - (k' : ℝ) * Δx) := by
          rw [hstep]
          simp only [φ, hk'_x_ne, ↓reduceIte, neg_mul]
        simp_rw [← ht_sub, ← hx_sub]
        rw [hφ_eq]
        exact hslice
      have hsum_bd :
          |Δx * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
              (φ ((k' : ℝ) * Δt) - (1 / (k' : ℝ) ^ 2) *
                ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
                  Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                    vxx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt))| ≤
            (12 * M₀ + 4 * T * M₁) * Δx := by
        rw [abs_mul, abs_of_pos hΔx]
        have hcard_k : ((Finset.Icc (1 : ℕ) (k - 1)).card : ℝ) ≤ (k : ℝ) := by
          have hc : (Finset.Icc (1 : ℕ) (k - 1)).card ≤ k := by rw [Nat.card_Icc]; omega
          exact_mod_cast hc
        calc
          Δx * |∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), _|
              ≤ Δx * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
                  |φ ((k' : ℝ) * Δt) - (1 / (k' : ℝ) ^ 2) *
                    ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
                      Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                        vxx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hΔx.le
          _ ≤ Δx * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
                (4 * M₀ / ((k' : ℝ) * Real.sqrt (k' : ℝ)) + 4 * M₁ * Δx) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hslice_le) hΔx.le
          _ = Δx * (4 * M₀ * (∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
                  1 / ((k' : ℝ) * Real.sqrt (k' : ℝ))) +
                ((Finset.Icc (1 : ℕ) (k - 1)).card : ℝ) * (4 * M₁ * Δx)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              congr 2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ ↦ ?_; ring
          _ ≤ Δx * (4 * M₀ * 3 + (k : ℝ) * (4 * M₁ * Δx)) := by
              gcongr; exact sum_Icc_inv_pow_three_halves_le (k - 1)
          _ = (12 * M₀ + 4 * ((k : ℝ) * Δt) * M₁) * Δx := by rw [hstep]; ring
          _ ≤ (12 * M₀ + 4 * T * M₁) * Δx := by
              gcongr
      calc |Δt * (φ t₀ / 2) + Δx * _|
          ≤ |Δt * (φ t₀ / 2)| + |Δx * _| := abs_add_le _ _
        _ ≤ (Real.pi / 4) * M₀ * Δx + (12 * M₀ + 4 * T * M₁) * Δx := add_le_add htop_le hsum_bd
        _ = ((Real.pi / 4) * M₀ + 12 * M₀ + 4 * T * M₁) * Δx := by ring
    calc |nondimLightConeOpReal v x₀ t₀ - fdIntegralApproxFromVxx vxx Δx Δt l k|
        ≤ |nondimLightConeOpReal v x₀ t₀ - intervalIntegral.compositeTrapezoidal φ 0 t₀ k| +
            |intervalIntegral.compositeTrapezoidal φ 0 t₀ k -
              fdIntegralApproxFromVxx vxx Δx Δt l k| := abs_sub_le _ _ _
      _ ≤ ((Real.pi / 2) * T * (M₁ + M₂)) * Δx +
            ((Real.pi / 4) * M₀ + 12 * M₀ + 4 * T * M₁) * Δx := add_le_add htrap_t hquad_slices
      _ = ((Real.pi / 4 + 12) * M₀ + ((Real.pi / 2 + 4) * T * M₁ + (Real.pi / 2) * T * M₂)) *
            Δx := by ring

private lemma integral_odd_on_symm {f : ℝ → ℝ} {a : ℝ} (h_odd : ∀ x, f (-x) = -f x) :
    ∫ x in (-a)..a, f x = 0 := by
  have hsub := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
  rw [neg_neg] at hsub
  have hneg : ∫ x in (-a)..a, f (-x) = -∫ x in (-a)..a, f x := by
    simp_rw [h_odd, intervalIntegral.integral_neg]
  linarith

/-- Oscillatory semicircle weight $s \mapsto \sqrt{1 - s^2} \cos(z s)$ on $[-1, 1]$. -/
def fzCos (z s : ℝ) : ℝ := Real.sqrt (1 - s ^ 2) * Real.cos (z * s)

/-- Definitional application of `fzCos`. -/
@[simp] theorem fzCos_apply (z s : ℝ) :
    fzCos z s = Real.sqrt (1 - s ^ 2) * Real.cos (z * s) := rfl

private lemma fzCos_concaveOn {z : ℝ} (hz : |z| ≤ 1 / 4) :
    ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fzCos z) := by
  have hcont : ContinuousOn (fzCos z) (Icc (-1) 1) := by unfold fzCos; fun_prop
  have hf1 : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fzCos z)
      ((-s / Real.sqrt (1 - s ^ 2)) * Real.cos (z * s) -
        z * Real.sqrt (1 - s ^ 2) * Real.sin (z * s)) s := fun s hs ↦ by
    have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hsq_d : HasDerivAt (fun u ↦ Real.sqrt (1 - u ^ 2)) (-s / Real.sqrt (1 - s ^ 2)) s := by
      have hin : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * s) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
        exact ((hasDerivAt_const s (1 : ℝ)).sub hp).congr_deriv (by ring)
      convert hin.sqrt hpos.ne' using 1; ring
    have hcos_d : HasDerivAt (fun u ↦ Real.cos (z * u)) (-z * Real.sin (z * s)) s := by
      have hin : HasDerivAt (fun u : ℝ ↦ z * u) z s := by
        simpa using (hasDerivAt_id s).const_mul z
      convert hin.cos using 1; ring
    refine (hsq_d.mul hcos_d).congr_deriv ?_; ring
  let fz' : ℝ → ℝ := fun u ↦ (-u / Real.sqrt (1 - u ^ 2)) * Real.cos (z * u) -
    z * Real.sqrt (1 - u ^ 2) * Real.sin (z * u)
  let fz'' : ℝ → ℝ := fun u ↦ -((1 - u ^ 2) * Real.sqrt (1 - u ^ 2))⁻¹ * Real.cos (z * u) +
    2 * z * (u / Real.sqrt (1 - u ^ 2)) * Real.sin (z * u) -
    z ^ 2 * Real.sqrt (1 - u ^ 2) * Real.cos (z * u)
  have hf2 : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt fz' (fz'' s) s := fun s hs ↦ by
    have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hrt_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq_d : HasDerivAt (fun u ↦ Real.sqrt (1 - u ^ 2)) (-s / Real.sqrt (1 - s ^ 2)) s := by
      have hin : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * s) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
        exact ((hasDerivAt_const s (1 : ℝ)).sub hp).congr_deriv (by ring)
      convert hin.sqrt hpos.ne' using 1; ring
    have hrat_d : HasDerivAt (fun u ↦ -u / Real.sqrt (1 - u ^ 2))
        (-((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))⁻¹) s := by
      have hneg_id : HasDerivAt (fun u : ℝ ↦ -u) (-1) s := (hasDerivAt_id s).neg
      refine (hneg_id.div hsq_d hrt_pos.ne').congr_deriv ?_
      field_simp [hrt_pos.ne']; rw [Real.sq_sqrt hpos.le]; ring
    have hcos_d : HasDerivAt (fun u ↦ Real.cos (z * u)) (-z * Real.sin (z * s)) s := by
      have hin : HasDerivAt (fun u : ℝ ↦ z * u) z s := by
        simpa using (hasDerivAt_id s).const_mul z
      convert hin.cos using 1; ring
    have hsin_d : HasDerivAt (fun u ↦ Real.sin (z * u)) (z * Real.cos (z * s)) s := by
      have hin : HasDerivAt (fun u : ℝ ↦ z * u) z s := by
        simpa using (hasDerivAt_id s).const_mul z
      convert hin.sin using 1; ring
    refine ((hrat_d.mul hcos_d).sub ((hsq_d.const_mul z).mul hsin_d)).congr_deriv ?_
    dsimp [fz'']; ring
  have hf2_le : ∀ s ∈ Ioo (-1 : ℝ) 1, fz'' s ≤ 0 := fun s hs ↦ by
    have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hzs_abs : |z * s| ≤ 1 / 4 := by
      have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
      rw [abs_mul]
      calc |z| * |s| ≤ (1 / 4) * 1 := mul_le_mul hz hs_abs (abs_nonneg _) (by norm_num)
        _ = 1 / 4 := mul_one _
    have hcos_ge : 15 / 16 ≤ Real.cos (z * s) := by
      have h := Real.one_sub_sq_div_two_le_cos (x := z * s)
      have hsq : (z * s) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [hzs_abs, abs_nonneg (z * s)]
      linarith
    have hzsin_le : |z * s * Real.sin (z * s)| ≤ 1 / 16 := by
      have h1 : |Real.sin (z * s)| ≤ |z * s| := Real.abs_sin_le_abs
      calc |z * s * Real.sin (z * s)| = |z * s| * |Real.sin (z * s)| := abs_mul _ _
        _ ≤ |z * s| * |z * s| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ (1 / 4) * (1 / 4) := mul_le_mul hzs_abs hzs_abs (abs_nonneg _) (by norm_num)
        _ = 1 / 16 := by norm_num
    have ht1 : -((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))⁻¹ * Real.cos (z * s) ≤
        -(15 / 16) * ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))⁻¹ := by
      have hinv_pos : 0 < ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))⁻¹ := by positivity
      nlinarith
    have ht2 : 2 * z * (s / Real.sqrt (1 - s ^ 2)) * Real.sin (z * s) ≤
        (1 / 8) * (Real.sqrt (1 - s ^ 2))⁻¹ := by
      have hzs_sin : z * s * Real.sin (z * s) ≤ 1 / 16 := (le_abs_self _).trans hzsin_le
      have heq : 2 * z * (s / Real.sqrt (1 - s ^ 2)) * Real.sin (z * s) =
          2 * ((z * s) * Real.sin (z * s)) * (Real.sqrt (1 - s ^ 2))⁻¹ := by ring
      rw [heq]
      have hinv_nn : 0 ≤ (Real.sqrt (1 - s ^ 2))⁻¹ := by positivity
      nlinarith
    have ht3 : 0 ≤ z ^ 2 * Real.sqrt (1 - s ^ 2) * Real.cos (z * s) := by
      have hcos_nn : 0 ≤ Real.cos (z * s) := by linarith
      positivity
    have h12 : -(15 / 16) * ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))⁻¹ +
        (1 / 8) * (Real.sqrt (1 - s ^ 2))⁻¹ ≤ 0 := by
      have hinv_le : (1 : ℝ) ≤ (1 - s ^ 2)⁻¹ :=
        (one_le_inv₀ hpos).mpr (by nlinarith [sq_nonneg s])
      have hrewrite : -(15 / 16) * ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))⁻¹ +
          (1 / 8) * (Real.sqrt (1 - s ^ 2))⁻¹ =
          (Real.sqrt (1 - s ^ 2))⁻¹ * (1 / 8 - (15 / 16) * (1 - s ^ 2)⁻¹) := by
        rw [mul_inv_rev]; ring
      rw [hrewrite]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    dsimp [fz'']
    linarith
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (-1) 1) hcont
    (fun s hs ↦ (hf1 s (by simpa [interior_Icc] using hs)).hasDerivWithinAt)
    (fun s hs ↦ (hf2 s (by simpa [interior_Icc] using hs)).hasDerivWithinAt)
    (fun s hs ↦ hf2_le s (by simpa [interior_Icc] using hs))

lemma fzCos_slice_lower {z : ℝ} {n : ℕ} (hz : |z| ≤ 1 / 4) (hn : 0 < n) :
    7 / (24 * ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
      (∫ s in (-1 : ℝ)..1, fzCos z s) -
        intervalIntegral.compositeTrapezoidal (fzCos z) (-1) 1 (2 * n) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hconc := fzCos_concaveOn hz
  have hsplit_int : ∫ s in (-1 : ℝ)..1, fzCos z s =
      ∑ m ∈ Finset.range (2 * n),
        ∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m..
            intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1), fzCos z s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := intervalIntegral.trapezoidalNode (-1) 1 (2 * n)) (n := 2 * n) (f := fzCos z)
      (μ := volume) fun m _ ↦ (by unfold fzCos; fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.trapezoidalNode_zero,
      intervalIntegral.trapezoidalNode_self (-1) 1 (by omega)] at h
    exact h.symm
  rw [hsplit_int, intervalIntegral.compositeTrapezoidal_def, ← Finset.sum_sub_distrib]
  have hpanel_nn : ∀ m ∈ Finset.range (2 * n),
      0 ≤ (∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m..
            intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1), fzCos z s) -
          intervalIntegral.trapezoidalRule (fzCos z)
            (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m)
            (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1)) := by
    intro m hm
    have hm_lt : m < 2 * n := Finset.mem_range.mp hm
    let a := intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m
    let b := intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1)
    have hab : a ≤ b :=
      intervalIntegral.trapezoidalNode_mono (by norm_num) (2 * n) (Nat.le_succ m)
    have hba : 0 < b - a := by
      have h := intervalIntegral.trapezoidalNode_succ_sub (-1) 1 (2 * n) m
      rw [intervalIntegral.trapezoidalStep_def] at h
      have hpos : 0 < (1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ) := by positivity
      linarith
    have ha_mem : a ∈ Icc (-1 : ℝ) 1 := by
      have hstep : 0 ≤ (1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ) := by positivity
      have ha_eq : a = -1 + (m : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ)) := rfl
      have hm_le : (m : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hm_lt.le
      refine ⟨by nlinarith, ?_⟩
      have h1 : (m : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ)) ≤ 2 := by
        calc (m : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ))
            ≤ ((2 * n : ℕ) : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ)) := by gcongr
          _ = 2 := by field_simp [(by positivity : 0 < ((2 * n : ℕ) : ℝ)).ne']; ring
      linarith
    have hb_mem : b ∈ Icc (-1 : ℝ) 1 := by
      have hstep : 0 ≤ (1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ) := by positivity
      have hb_eq : b = -1 + ((m + 1 : ℕ) : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ)) := rfl
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hm_lt
      refine ⟨by nlinarith, ?_⟩
      have h1 : ((m + 1 : ℕ) : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ)) ≤ 2 := by
        calc ((m + 1 : ℕ) : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ))
            ≤ ((2 * n : ℕ) : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ)) := by gcongr
          _ = 2 := by field_simp [(by positivity : 0 < ((2 * n : ℕ) : ℝ)).ne']; ring
      linarith
    have hline : ∀ s ∈ Icc a b,
        (b - s) / (b - a) * fzCos z a + (s - a) / (b - a) * fzCos z b ≤ fzCos z s := by
      intro s hs
      have hc := hconc.2 ha_mem hb_mem (div_nonneg (sub_nonneg.mpr hs.2) hba.le)
        (div_nonneg (sub_nonneg.mpr hs.1) hba.le) (by field_simp [hba.ne']; ring)
      have hs_eq : (b - s) / (b - a) * a + (s - a) / (b - a) * b = s := by
        field_simp [hba.ne']; ring
      change (b - s) / (b - a) * fzCos z a + (s - a) / (b - a) * fzCos z b ≤ fzCos z s
      simpa only [smul_eq_mul, hs_eq] using hc
    have hc_lin :
        Continuous (fun s ↦ (b - s) / (b - a) * fzCos z a + (s - a) / (b - a) * fzCos z b) := by
      fun_prop
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
      (hc_lin.intervalIntegrable a b)
      ((by unfold fzCos; fun_prop : Continuous _).intervalIntegrable a b) hline
    have hint_lin :
        ∫ s in a..b, ((b - s) / (b - a) * fzCos z a + (s - a) / (b - a) * fzCos z b) =
          intervalIntegral.trapezoidalRule (fzCos z) a b := by
      let F : ℝ → ℝ := fun s ↦ -((b - s) ^ 2 / (2 * (b - a))) * fzCos z a +
        ((s - a) ^ 2 / (2 * (b - a))) * fzCos z b
      have hF : ∀ s ∈ uIcc a b, HasDerivAt F
          ((b - s) / (b - a) * fzCos z a + (s - a) / (b - a) * fzCos z b) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun u ↦ -((b - u) ^ 2 / (2 * (b - a))) * fzCos z a)
            ((b - s) / (b - a) * fzCos z a) s := by
          have ha_d : HasDerivAt (fun u : ℝ ↦ b - u) (-1) s := by
            simpa using (hasDerivAt_id s).const_sub b
          have hp_d : HasDerivAt (fun u : ℝ ↦ (b - u) ^ 2) (2 * (b - s) * (-1)) s :=
            (ha_d.pow 2).congr_deriv (by ring)
          refine ((hp_d.div_const (2 * (b - a))).neg.mul_const (fzCos z a)).congr_deriv ?_
          field_simp [hba.ne']
        have h2 : HasDerivAt (fun u ↦ ((u - a) ^ 2 / (2 * (b - a))) * fzCos z b)
            ((s - a) / (b - a) * fzCos z b) s := by
          have ha_d : HasDerivAt (fun u : ℝ ↦ u - a) 1 s := by
            simpa using (hasDerivAt_id s).sub_const a
          have hp_d : HasDerivAt (fun u : ℝ ↦ (u - a) ^ 2) (2 * (s - a) * 1) s :=
            (ha_d.pow 2).congr_deriv (by ring)
          refine ((hp_d.div_const (2 * (b - a))).mul_const (fzCos z b)).congr_deriv ?_
          field_simp [hba.ne']
        exact h1.add h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc_lin.intervalIntegrable a b),
        intervalIntegral.trapezoidalRule_def]
      dsimp [F]; field_simp [hba.ne']; ring
    linarith [hmono, hint_lin]
  have htwo_le :
      ((∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * n) 0..
            intervalIntegral.trapezoidalNode (-1) 1 (2 * n) 1, fzCos z s) -
          intervalIntegral.trapezoidalRule (fzCos z)
            (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) 0)
            (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) 1)) +
        ((∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n - 1)..
            intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n), fzCos z s) -
          intervalIntegral.trapezoidalRule (fzCos z)
            (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n - 1))
            (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n))) ≤
        ∑ m ∈ Finset.range (2 * n),
          ((∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m..
                intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1), fzCos z s) -
              intervalIntegral.trapezoidalRule (fzCos z)
                (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m)
                (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1))) := by
    have hdisj : (0 : ℕ) ≠ 2 * n - 1 := by omega
    have hsub : ({0, 2 * n - 1} : Finset ℕ) ⊆ Finset.range (2 * n) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ hpanel_nn m hm
    rw [Finset.sum_pair hdisj, Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)] at hsum_sub
    exact hsum_sub
  have hlast_ge :
      7 / (48 * ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
        (∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n - 1)..
            intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n), fzCos z s) -
          intervalIntegral.trapezoidalRule (fzCos z)
            (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n - 1))
            (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n)) := by
    let a := intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n - 1)
    have ha_eq : a = 1 - 1 / (n : ℝ) := by
      simp only [a, intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hn_pos.ne']; ring
    have hb_eq : intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n) = 1 :=
      intervalIntegral.trapezoidalNode_self (-1) 1 (by omega)
    rw [hb_eq]
    have ha_le_one : a ≤ 1 := by rw [ha_eq]; linarith [show 0 < 1 / (n : ℝ) by positivity]
    have hn1_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hinv_le1 : (1 : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn1_ge
    have hc_pos : 0 < 2 - 1 / (n : ℝ) := by linarith
    have hc_ge_one : 1 ≤ 2 - 1 / (n : ℝ) := by linarith
    have hf_cos_ge : ∀ s ∈ Icc a 1, 31 / 32 ≤ Real.cos (z * s) := fun s hs ↦ by
      have ha_ge_neg1 : -1 ≤ a := by linarith [ha_eq]
      have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      have hzs : |z * s| ≤ 1 / 4 := by
        rw [abs_mul]
        calc |z| * |s| ≤ (1 / 4) * 1 := mul_le_mul hz hs1 (abs_nonneg _) (by norm_num)
          _ = 1 / 4 := mul_one _
      have h := Real.one_sub_sq_div_two_le_cos (x := z * s)
      have hsq : (z * s) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [hzs, abs_nonneg (z * s)]
      linarith
    have hf_lo : ∀ s ∈ Icc a 1,
        (31 / 32) * Real.sqrt (2 - 1 / (n : ℝ)) * Real.sqrt (1 - s) ≤ fzCos z s := fun s hs ↦ by
      have hw_lo : Real.sqrt (2 - 1 / (n : ℝ)) * Real.sqrt (1 - s) ≤ Real.sqrt (1 - s ^ 2) := by
        rw [← Real.sqrt_mul hc_pos.le]
        refine Real.sqrt_le_sqrt ?_
        have h1 : 2 - 1 / (n : ℝ) ≤ 1 + s := by linarith [ha_eq, hs.1]
        have h2 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
        nlinarith
      have hcos := hf_cos_ge s hs
      calc (31 / 32) * Real.sqrt (2 - 1 / (n : ℝ)) * Real.sqrt (1 - s)
          = Real.sqrt (2 - 1 / (n : ℝ)) * Real.sqrt (1 - s) * (31 / 32) := by ring
        _ ≤ Real.sqrt (1 - s ^ 2) * Real.cos (z * s) :=
            mul_le_mul hw_lo hcos (by norm_num) (Real.sqrt_nonneg _)
    have hint_sqrt :
        ∫ s in a..1, Real.sqrt (1 - s) = (2 / 3) * (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
      let G : ℝ → ℝ := fun s ↦ -(2 / 3) * (1 - s) * Real.sqrt (1 - s)
      have hG_cont : ContinuousOn G (Icc a 1) := by fun_prop
      have hG_deriv : ∀ s ∈ Ioo a 1, HasDerivAt G (Real.sqrt (1 - s)) s := fun s hs ↦ by
        have hpos : 0 < 1 - s := sub_pos.mpr hs.2
        have hd1 : HasDerivAt (fun u : ℝ ↦ -(2 / 3) * (1 - u)) (2 / 3) s := by
          have ht : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
          convert ht.const_mul (-(2 / 3 : ℝ)) using 1; ring
        have hd2 : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u))
            (-1 / (2 * Real.sqrt (1 - s))) s := by
          have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := (hasDerivAt_id s).const_sub 1
          exact hlin.sqrt hpos.ne'
        refine (hd1.mul hd2).congr_deriv ?_
        have hs_ne : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hs_ne]; rw [Real.sq_sqrt hpos.le]; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_le_one hG_cont hG_deriv
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s)).intervalIntegrable a 1)
      rw [hftc]; dsimp [G]
      rw [sub_self, Real.sqrt_zero, mul_zero, zero_sub, ha_eq,
        show 1 - (1 - 1 / (n : ℝ)) = 1 / (n : ℝ) by ring,
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
      ring
    have hint_lo :
        (31 / 48) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
          ∫ s in a..1, fzCos z s := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) ha_le_one
        ((by fun_prop : Continuous fun s : ℝ ↦
          (31 / 32) * Real.sqrt (2 - 1 / (n : ℝ)) * Real.sqrt (1 - s)).intervalIntegrable a 1)
        ((by unfold fzCos; fun_prop : Continuous _).intervalIntegrable a 1) hf_lo
      rw [intervalIntegral.integral_const_mul, hint_sqrt] at hmono
      calc (31 / 48) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ))
          = (31 / 32) * Real.sqrt (2 - 1 / (n : ℝ)) *
              (2 / 3 * (1 / ((n : ℝ) * Real.sqrt (n : ℝ)))) := by ring
        _ ≤ ∫ s in a..1, fzCos z s := hmono
    have hwa_eq : Real.sqrt (1 - a ^ 2) = Real.sqrt (2 - 1 / (n : ℝ)) / Real.sqrt (n : ℝ) := by
      rw [ha_eq, show 1 - (1 - 1 / (n : ℝ)) ^ 2 = (2 - 1 / (n : ℝ)) / (n : ℝ) by ring,
        Real.sqrt_div hc_pos.le]
    have htrap_le :
        intervalIntegral.trapezoidalRule (fzCos z) a 1 ≤
          (1 / 2) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      rw [intervalIntegral.trapezoidalRule_def, show fzCos z 1 = 0 by simp [fzCos], add_zero]
      dsimp [fzCos]
      have hfza : Real.sqrt (1 - a ^ 2) * Real.cos (z * a) ≤
          Real.sqrt (2 - 1 / (n : ℝ)) / Real.sqrt (n : ℝ) := by
        rw [← hwa_eq]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.cos_le_one _)
      have h1a : 1 - a = 1 / (n : ℝ) := by rw [ha_eq]; ring
      have hmul : (1 - a) * (Real.sqrt (1 - a ^ 2) * Real.cos (z * a) / 2) ≤
          (1 / (n : ℝ)) * ((Real.sqrt (2 - 1 / (n : ℝ)) / Real.sqrt (n : ℝ)) / 2) := by
        rw [h1a]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfza (by norm_num))
          (by positivity)
      calc (1 - a) / 2 * (Real.sqrt (1 - a ^ 2) * Real.cos (z * a))
          = (1 - a) * (Real.sqrt (1 - a ^ 2) * Real.cos (z * a) / 2) := by ring
        _ ≤ (1 / (n : ℝ)) * ((Real.sqrt (2 - 1 / (n : ℝ)) / Real.sqrt (n : ℝ)) / 2) := hmul
        _ = (1 / 2) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
    have hrt1 : 1 ≤ Real.sqrt (2 - 1 / (n : ℝ)) := Real.one_le_sqrt.mpr hc_ge_one
    have hden_pos : 0 < (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
    have hsub_eq :
        (31 / 48) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) -
          (1 / 2) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) =
          (7 / 48) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      ring
    calc 7 / (48 * ((n : ℝ) * Real.sqrt (n : ℝ)))
        = (7 / 48) * 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ ≤ (7 / 48) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by gcongr
      _ ≤ (∫ s in a..1, fzCos z s) - intervalIntegral.trapezoidalRule (fzCos z) a 1 := by
          linarith [hint_lo, htrap_le, hsub_eq]
  have hfirst_eq :
      (∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * n) 0..
          intervalIntegral.trapezoidalNode (-1) 1 (2 * n) 1, fzCos z s) -
        intervalIntegral.trapezoidalRule (fzCos z)
          (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) 0)
          (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) 1) =
        (∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n - 1)..
            intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n), fzCos z s) -
          intervalIntegral.trapezoidalRule (fzCos z)
            (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n - 1))
            (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n)) := by
    have ha0 : intervalIntegral.trapezoidalNode (-1) 1 (2 * n) 0 = -1 :=
      intervalIntegral.trapezoidalNode_zero (-1) 1 (2 * n)
    have hb0 : intervalIntegral.trapezoidalNode (-1) 1 (2 * n) 1 = -(1 - 1 / (n : ℝ)) := by
      simp only [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]
      rw [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hn_pos.ne']; ring
    have haN : intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n - 1) = 1 - 1 / (n : ℝ) := by
      simp only [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hn_pos.ne']; ring
    have hbN : intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (2 * n) = 1 :=
      intervalIntegral.trapezoidalNode_self (-1) 1 (by omega)
    rw [ha0, hb0, haN, hbN]
    have hf_even : ∀ s, fzCos z (-s) = fzCos z s := fun s ↦ by
      dsimp [fzCos]; rw [neg_sq, mul_neg, Real.cos_neg]
    have hint_even :
        ∫ s in (-1 : ℝ)..(-(1 - 1 / (n : ℝ))), fzCos z s =
          ∫ s in (1 - 1 / (n : ℝ))..1, fzCos z s := by
      have h := intervalIntegral.integral_comp_neg (a := (1 - 1 / (n : ℝ))) (b := 1) (fzCos z)
      simpa [hf_even] using h.symm
    have htrap_even :
        intervalIntegral.trapezoidalRule (fzCos z) (-1) (-(1 - 1 / (n : ℝ))) =
          intervalIntegral.trapezoidalRule (fzCos z) (1 - 1 / (n : ℝ)) 1 := by
      rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalRule_def,
        show fzCos z (-1) = fzCos z 1 from by simp,
        hf_even (1 - 1 / (n : ℝ))]
      ring
    rw [hint_even, htrap_even]
  calc 7 / (24 * ((n : ℝ) * Real.sqrt (n : ℝ)))
      = 7 / (48 * ((n : ℝ) * Real.sqrt (n : ℝ))) + 7 / (48 * ((n : ℝ) * Real.sqrt (n : ℝ))) := by
          ring
    _ ≤ _ := by linarith [htwo_le, hlast_ge, hfirst_eq]

end Papers.arxiv_2506_11390

end
