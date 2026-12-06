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

public import Papers.arxiv_2506_11390.TruncationConsistency

import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 4.3 Lossless Constant-Drude-Weight Counterexample

This module constructs an explicit analytical counterexample from the Section 4.4 lossless
constant-Drude-weight benchmark solution ($\tau = \infty$, $D_0 = 0.675$, $\xi_0 = 4$,
$\omega_0 = \mathrm{undampedOmega0}\;1\;1\;D_0\;\xi_0$) proving a positive $\Omega(T h)$
lower bound on the local truncation error $|\mathcal{E}(0, k h)|$ in Section 4.3 of Fadil
Santosa and Tong Shi, *Analysis and Simulation of Plasmons in Graphene with Time- and
Space-dependent Drude Weight*, `arXiv:2506.11390v1`.

## Main declarations

* `Papers.arxiv_2506_11390.bgBenchmark_truncationError_lowerBound`: explicit constant
  $c_0 = 1/10 > 0$ such that $c_0 (k h) h \le |\mathcal{E}(0, k h)|$ for all $k \ge 2$ and
  $0 < h$ with $k h \le 1/16$, refuting $O(\Delta t^2) + O(\Delta x^2)$ consistency.

## Source correspondence

* Section 4.3 (`\label{consis error}`, `p. 17, l. 981`) and Section 4.4 (`l. 1012–1026`):
  lossless constant-Drude-weight plane-wave benchmark and exact $\Theta(h)$ truncation-error
  asymptotics.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff Interval

namespace Papers.arxiv_2506_11390

private lemma integral_odd_on_symm {f : ℝ → ℝ} {a : ℝ} (h_odd : ∀ x, f (-x) = -f x) :
    ∫ x in (-a)..a, f x = 0 := by
  have hsub := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
  rw [neg_neg] at hsub
  have hneg : ∫ x in (-a)..a, f (-x) = -∫ x in (-a)..a, f x := by
    simp_rw [h_odd, intervalIntegral.integral_neg]
  linarith

private def bgBenchmarkV (ω₀ : ℝ) : ℝ → ℝ → ℝ :=
  timePrimitiveReal (fun x t ↦ bgCurrentReal 4 ω₀ x t)

private lemma bgBenchmarkV_explicit {ω₀ : ℝ} (hω_pos : 0 < ω₀) (x t : ℝ) :
    bgBenchmarkV ω₀ x t = (2 / ω₀) * (Real.sin (4 * x) - Real.sin (4 * x - ω₀ * t)) := by
  unfold bgBenchmarkV
  rw [timePrimitiveReal_def]
  simp_rw [bgCurrentReal_def]
  let F : ℝ → ℝ := fun u ↦ -(2 / ω₀) * Real.sin (4 * x - ω₀ * u)
  have hF : ∀ u ∈ uIcc 0 t, HasDerivAt F (2 * Real.cos (4 * x - ω₀ * u)) u := fun u _ ↦ by
    have hin : HasDerivAt (fun r ↦ 4 * x - ω₀ * r) (-ω₀) u := by
      simpa using ((hasDerivAt_id u).const_mul ω₀).const_sub (4 * x)
    refine ((hin.sin).const_mul (-(2 / ω₀))).congr_deriv ?_
    field_simp [hω_pos.ne']
  have hint : IntervalIntegrable (fun u ↦ 2 * Real.cos (4 * x - ω₀ * u)) volume 0 t :=
    (by fun_prop : Continuous _).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp [F]
  rw [mul_zero, sub_zero]
  ring

private lemma bgBenchmarkV_xx_explicit {ω₀ : ℝ} (hω_pos : 0 < ω₀) (x t : ℝ) :
    spatialSecondDerivReal (bgBenchmarkV ω₀) x t =
      -(2 * 4 ^ 2 / ω₀) * (Real.sin (4 * x) - Real.sin (4 * x - ω₀ * t)) := by
  have h1 : ∀ y, deriv (fun z ↦ bgBenchmarkV ω₀ z t) y =
      (2 * 4 / ω₀) * (Real.cos (4 * y) - Real.cos (4 * y - ω₀ * t)) := fun y ↦ by
    have hv_fun : (fun z ↦ bgBenchmarkV ω₀ z t) =
        fun z ↦ (2 / ω₀) * (Real.sin (4 * z) - Real.sin (4 * z - ω₀ * t)) :=
      funext fun z ↦ bgBenchmarkV_explicit hω_pos z t
    rw [hv_fun]
    have hd1 : HasDerivAt (fun z ↦ Real.sin (4 * z)) (4 * Real.cos (4 * y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul 4).sin
    have hd2 : HasDerivAt (fun z ↦ Real.sin (4 * z - ω₀ * t))
        (4 * Real.cos (4 * y - ω₀ * t)) y := by
      have hin : HasDerivAt (fun z ↦ 4 * z - ω₀ * t) 4 y := by
        simpa using ((hasDerivAt_id y).const_mul 4).sub_const (ω₀ * t)
      simpa [mul_comm] using hin.sin
    have hd : HasDerivAt
        (fun z ↦ (2 / ω₀) * (Real.sin (4 * z) - Real.sin (4 * z - ω₀ * t)))
        ((2 / ω₀) * (4 * Real.cos (4 * y) - 4 * Real.cos (4 * y - ω₀ * t))) y :=
      (hd1.sub hd2).const_mul (2 / ω₀)
    rw [hd.deriv]
    ring
  rw [spatialSecondDerivReal_def]
  simp_rw [h1]
  have hd1 : HasDerivAt (fun y ↦ Real.cos (4 * y)) (-4 * Real.sin (4 * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul 4).cos
  have hd2 : HasDerivAt (fun y ↦ Real.cos (4 * y - ω₀ * t))
      (-4 * Real.sin (4 * x - ω₀ * t)) x := by
    have hin : HasDerivAt (fun y ↦ 4 * y - ω₀ * t) 4 x := by
      simpa using ((hasDerivAt_id x).const_mul 4).sub_const (ω₀ * t)
    simpa [mul_comm] using hin.cos
  have hd : HasDerivAt
      (fun y ↦ (2 * 4 / ω₀) * (Real.cos (4 * y) - Real.cos (4 * y - ω₀ * t)))
      ((2 * 4 / ω₀) * (-4 * Real.sin (4 * x) - -4 * Real.sin (4 * x - ω₀ * t))) x :=
    (hd1.sub hd2).const_mul (2 * 4 / ω₀)
  rw [hd.deriv]
  ring

private def bgBenchmarkPhi (ω₀ T t' : ℝ) : ℝ :=
  if t' = 0 then (Real.pi / 2) * spatialSecondDerivReal (bgBenchmarkV ω₀) 0 T
  else (1 / t' ^ 2) * ∫ x' in (-t')..t',
    Real.sqrt (t' ^ 2 - x' ^ 2) * spatialSecondDerivReal (bgBenchmarkV ω₀) (-x') (T - t')

private lemma bgBenchmarkPhi_exact {ω₀ T : ℝ} (hω_pos : 0 < ω₀) {t' : ℝ} (ht' : t' ∈ Icc 0 T) :
    bgBenchmarkPhi ω₀ T t' = -(2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * (T - t')) *
      (Real.pi * Real.besselJRadial 1 (4 * t')) := by
  by_cases ht0 : t' = 0
  · rw [ht0]
    simp only [bgBenchmarkPhi, ↓reduceIte, sub_zero, mul_zero]
    rw [Real.besselJRadial_zero]
    have h0 : spatialSecondDerivReal (bgBenchmarkV ω₀) 0 T =
        (2 * 4 ^ 2 / ω₀) * Real.sin (-ω₀ * T) := by
      rw [bgBenchmarkV_xx_explicit hω_pos 0 T]; simp [mul_zero, Real.sin_zero, zero_sub]
    rw [h0, show -ω₀ * T = -(ω₀ * T) by ring, Real.sin_neg,
      show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      Nat.factorial_one, Nat.cast_one, Real.rpow_neg_one, inv_one, mul_one]
    ring
  · have ht'_pos : 0 < t' := lt_of_le_of_ne ht'.1 (Ne.symm ht0)
    simp only [bgBenchmarkPhi, ht0, ↓reduceIte]
    have heq_sub : ∀ x', spatialSecondDerivReal (bgBenchmarkV ω₀) (-x') (T - t') =
        -(2 * 4 ^ 2 / ω₀) * (Real.sin (ω₀ * (T - t')) * Real.cos (4 * x') +
          (Real.cos (ω₀ * (T - t')) - 1) * Real.sin (4 * x')) := fun x' ↦ by
      rw [bgBenchmarkV_xx_explicit hω_pos]
      have h1 : Real.sin (4 * -x') = -Real.sin (4 * x') := by
        rw [show 4 * -x' = -(4 * x') by ring, Real.sin_neg]
      have h2 : Real.sin (4 * -x' - ω₀ * (T - t')) =
          -(Real.sin (4 * x') * Real.cos (ω₀ * (T - t')) +
            Real.cos (4 * x') * Real.sin (ω₀ * (T - t'))) := by
        rw [show 4 * -x' - ω₀ * (T - t') = -(4 * x' + ω₀ * (T - t')) by ring,
          Real.sin_neg, Real.sin_add]
      rw [h1, h2]
      ring
    have hslice :
        (1 / t' ^ 2) * ∫ x' in (-t')..t',
            Real.sqrt (t' ^ 2 - x' ^ 2) *
              spatialSecondDerivReal (bgBenchmarkV ω₀) (-x') (T - t') =
          ∫ s in (-1 : ℝ)..1,
            Real.sqrt (1 - s ^ 2) *
              spatialSecondDerivReal (bgBenchmarkV ω₀) (0 - t' * s) (T - t') := by
      simpa [zero_sub] using
        coneSliceIntegral_eq_unit_interval (spatialSecondDerivReal (bgBenchmarkV ω₀)) 0 T ht'_pos
    rw [hslice]
    have hcongr :
        (fun s ↦ Real.sqrt (1 - s ^ 2) *
            spatialSecondDerivReal (bgBenchmarkV ω₀) (0 - t' * s) (T - t')) =
          fun s ↦ (-(2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * (T - t'))) *
              (Real.sqrt (1 - s ^ 2) * Real.cos ((4 * t') * s)) +
            (-(2 * 4 ^ 2 / ω₀) * (Real.cos (ω₀ * (T - t')) - 1)) *
              (Real.sqrt (1 - s ^ 2) * Real.sin ((4 * t') * s)) := by
      ext s
      rw [zero_sub, heq_sub (t' * s)]
      have harg : 4 * (t' * s) = (4 * t') * s := by ring
      rw [harg]; ring
    rw [hcongr]
    have h1 : IntervalIntegrable
        (fun s ↦ (-(2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * (T - t'))) *
          (Real.sqrt (1 - s ^ 2) * Real.cos ((4 * t') * s))) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable (-1) 1
    have h2 : IntervalIntegrable
        (fun s ↦ (-(2 * 4 ^ 2 / ω₀) * (Real.cos (ω₀ * (T - t')) - 1)) *
          (Real.sqrt (1 - s ^ 2) * Real.sin ((4 * t') * s))) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable (-1) 1
    have hodd : ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) * Real.sin ((4 * t') * s) = 0 :=
      integral_odd_on_symm fun s ↦ by
        rw [neg_sq, show (4 * t') * (-s) = -((4 * t') * s) by ring, Real.sin_neg, mul_neg]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hodd, mul_zero, add_zero,
      integral_sqrt_one_sub_sq_mul_cos]

private lemma bgBenchmark_slice_defect_ge {ω₀ h : ℝ} {k k' : ℕ}
    (hω_pos : 0 < ω₀) (hω_hi : ω₀ < 1.1377) (hh : 0 < h) (kh_le : (k : ℝ) * h ≤ 1 / 16)
    (hk' : k' ∈ Finset.Icc (1 : ℕ) (k - 1)) :
    (2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * ((k - k' : ℕ) : ℝ) * h) *
        (7 / (24 * ((k' : ℝ) * Real.sqrt (k' : ℝ)))) ≤
      (1 / (k' : ℝ) ^ 2) *
        ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
          Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
            spatialSecondDerivReal (bgBenchmarkV ω₀) ((-l' : ℤ) * h) (((k - k' : ℤ) : ℝ) * h) -
        bgBenchmarkPhi ω₀ ((k : ℝ) * h) ((k' : ℝ) * h) := by
  let T : ℝ := (k : ℝ) * h
  rw [Finset.mem_Icc] at hk'
  have hk'_pos : 0 < k' := hk'.1
  have hk'_r : 0 < (k' : ℝ) := Nat.cast_pos.mpr hk'_pos
  have hk'_le : k' ≤ k := by omega
  have hk'_mem : (k' : ℝ) * h ∈ Icc 0 T :=
    ⟨by positivity, by dsimp [T]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk'_le) hh.le⟩
  have ht_eq : T - (k' : ℝ) * h = ((k - k' : ℕ) : ℝ) * h := by
    dsimp [T]; rw [Nat.cast_sub hk'_le]; ring
  have ht_eq_z : ((k - k' : ℤ) : ℝ) * h = ((k - k' : ℕ) : ℝ) * h := by
    rw [show (k : ℤ) - (k' : ℤ) = ((k - k' : ℕ) : ℤ) by omega]; push_cast; rfl
  have hφ_k' : bgBenchmarkPhi ω₀ T ((k' : ℝ) * h) =
      -(2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * ((k - k' : ℕ) : ℝ) * h) *
        ∫ s in (-1 : ℝ)..1, fzCos (4 * ((k' : ℝ) * h)) s := by
    rw [bgBenchmarkPhi_exact hω_pos hk'_mem, ht_eq]
    simp only [fzCos_apply]
    rw [integral_sqrt_one_sub_sq_mul_cos, mul_assoc ω₀ ((k - k' : ℕ) : ℝ) h]
  have hodd_sum :
      ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
        Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) * Real.sin (4 * ((l' : ℝ) * h)) = 0 := by
    have hbij :
        ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) * Real.sin (4 * ((l' : ℝ) * h)) =
          ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - ((-l' : ℤ) : ℝ) ^ 2) *
              Real.sin (4 * (((-l' : ℤ) : ℝ) * h)) := by
      refine Finset.sum_bij (fun l' _ ↦ -l') ?_ ?_ ?_ ?_
      · intro l' hl'; rw [Finset.mem_Icc] at hl' ⊢; omega
      · intro l₁ _ l₂ _ h; omega
      · intro l' hl'; rw [Finset.mem_Icc] at hl'
        exact ⟨-l', Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro l' _; simp
    have hneg_eq :
        ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - ((-l' : ℤ) : ℝ) ^ 2) *
              Real.sin (4 * (((-l' : ℤ) : ℝ) * h)) =
          -∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) * Real.sin (4 * ((l' : ℝ) * h)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      push_cast
      rw [neg_sq, show 4 * (-l' * h) = -(4 * (l' * h)) by ring, Real.sin_neg, mul_neg]
    linarith
  have hS_eq :
      (1 / (k' : ℝ) ^ 2) *
        ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
          Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
            spatialSecondDerivReal (bgBenchmarkV ω₀) ((-l' : ℤ) * h) (((k - k' : ℤ) : ℝ) * h) =
        -(2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * ((k - k' : ℕ) : ℝ) * h) *
          intervalIntegral.compositeTrapezoidal (fzCos (4 * ((k' : ℝ) * h)))
            (-1) 1 (2 * k') := by
    have hterm_rw : ∀ l' : ℤ,
        spatialSecondDerivReal (bgBenchmarkV ω₀) ((-l' : ℤ) * h) (((k - k' : ℤ) : ℝ) * h) =
          -(2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * ((k - k' : ℕ) : ℝ) * h) *
              Real.cos (4 * ((l' : ℝ) * h)) -
            (2 * 4 ^ 2 / ω₀) * (Real.cos (ω₀ * ((k - k' : ℕ) : ℝ) * h) - 1) *
              Real.sin (4 * ((l' : ℝ) * h)) := fun l' ↦ by
      rw [bgBenchmarkV_xx_explicit hω_pos, ht_eq_z]
      push_cast
      have h1 : Real.sin (4 * (-↑l' * h)) = -Real.sin (4 * (↑l' * h)) := by
        rw [show 4 * (-↑l' * h) = -(4 * (↑l' * h)) by ring, Real.sin_neg]
      have h2 : Real.sin (4 * (-↑l' * h) - ω₀ * (↑(k - k') * h)) =
          -(Real.sin (4 * (↑l' * h)) * Real.cos (ω₀ * ↑(k - k') * h) +
            Real.cos (4 * (↑l' * h)) * Real.sin (ω₀ * ↑(k - k') * h)) := by
        rw [show 4 * (-↑l' * h) - ω₀ * (↑(k - k') * h) =
            -(4 * (↑l' * h) + ω₀ * ↑(k - k') * h) by ring, Real.sin_neg, Real.sin_add]
      rw [h1, h2]; ring
    have hsum_cos :
        (1 / (k' : ℝ) ^ 2) *
          ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) * Real.cos (4 * ((l' : ℝ) * h)) =
          intervalIntegral.compositeTrapezoidal (fzCos (4 * ((k' : ℝ) * h)))
            (-1) 1 (2 * k') := by
      rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico _ (-1) 1 (by omega)]
      simp only [intervalIntegral.trapezoidalStep_def, intervalIntegral.trapezoidalNode_def]
      have hf_neg1 : fzCos (4 * ((k' : ℝ) * h)) (-1) = 0 := by simp [fzCos_apply]
      have hf_one : fzCos (4 * ((k' : ℝ) * h)) 1 = 0 := by simp [fzCos_apply]
      rw [hf_neg1, hf_one, add_zero, zero_div, zero_add]
      have hstep1 : (1 - -1 : ℝ) / ((2 * k' : ℕ) : ℝ) = 1 / (k' : ℝ) := by
        push_cast; field_simp [hk'_r.ne']; ring
      rw [hstep1]
      have hbij :
          ∑ m ∈ Finset.Ico 1 (2 * k'),
              fzCos (4 * ((k' : ℝ) * h)) (-1 + (m : ℝ) * (1 / (k' : ℝ))) =
            (1 / (k' : ℝ)) *
              ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
                Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) * Real.cos (4 * ((l' : ℝ) * h)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ ↦ (m : ℤ) - (k' : ℤ)) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_Icc]; omega
        · intro m₁ _ m₂ _ h; omega
        · intro l' hl'; rw [Finset.mem_Icc] at hl'
          exact ⟨(l' + (k' : ℤ)).toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          rw [Finset.mem_Ico] at hm
          simp only [fzCos_apply]
          have hs : -1 + (m : ℝ) * (1 / (k' : ℝ)) = ((m : ℤ) - (k' : ℤ) : ℝ) / (k' : ℝ) := by
            push_cast; field_simp [hk'_r.ne']; ring
          rw [hs]
          have h1 : 1 - (((m : ℤ) - (k' : ℤ) : ℝ) / (k' : ℝ)) ^ 2 =
              ((k' : ℝ) ^ 2 - (((m : ℤ) - (k' : ℤ) : ℤ) : ℝ) ^ 2) / (k' : ℝ) ^ 2 := by
            push_cast; field_simp [hk'_r.ne']
          have hcos : 4 * ((k' : ℝ) * h) * (((m : ℤ) - (k' : ℤ) : ℝ) / (k' : ℝ)) =
              4 * ((((m : ℤ) - (k' : ℤ) : ℤ) : ℝ) * h) := by
            field_simp [hk'_r.ne']
            push_cast; ring
          rw [h1, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hk'_r.le, hcos]
          push_cast; ring
      rw [hbij]; ring
    simp_rw [hterm_rw]
    have hsplit_s :
        ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
              (-(2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * ↑(k - k') * h) * Real.cos (4 * (↑l' * h)) -
                (2 * 4 ^ 2 / ω₀) * (Real.cos (ω₀ * ↑(k - k') * h) - 1) *
                  Real.sin (4 * (↑l' * h))) =
          (-(2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * ↑(k - k') * h)) *
              ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
                Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) * Real.cos (4 * (↑l' * h)) -
            ((2 * 4 ^ 2 / ω₀) * (Real.cos (ω₀ * ↑(k - k') * h) - 1)) *
              ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
                Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) * Real.sin (4 * (↑l' * h)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_; ring
    rw [hsplit_s, hodd_sum, mul_zero, sub_zero, ← mul_left_comm, hsum_cos]
  change (2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * ((k - k' : ℕ) : ℝ) * h) *
      (7 / (24 * ((k' : ℝ) * Real.sqrt (k' : ℝ)))) ≤
    (1 / (k' : ℝ) ^ 2) *
      ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
        Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
          spatialSecondDerivReal (bgBenchmarkV ω₀) ((-l' : ℤ) * h)
            (((k - k' : ℤ) : ℝ) * h) -
      bgBenchmarkPhi ω₀ T ((k' : ℝ) * h)
  rw [hS_eq, hφ_k']
  have hz_bd : |4 * ((k' : ℝ) * h)| ≤ 1 / 4 := by
    have hnonneg : 0 ≤ 4 * ((k' : ℝ) * h) := by positivity
    rw [abs_of_nonneg hnonneg]
    have hk'_le_r : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'_le
    calc 4 * ((k' : ℝ) * h) ≤ 4 * ((k : ℝ) * h) := by gcongr
      _ ≤ 4 * (1 / 16) := by linarith
      _ = 1 / 4 := by norm_num
  have hsin_nn : 0 ≤ Real.sin (ω₀ * ((k - k' : ℕ) : ℝ) * h) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    have hle : ((k - k' : ℕ) : ℝ) * h ≤ (k : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le k k')) hh.le
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hprod : ω₀ * (((k - k' : ℕ) : ℝ) * h) ≤ 1.1377 * (1 / 16) :=
      mul_le_mul hω_hi.le (hle.trans kh_le) (by positivity) (by norm_num)
    linarith
  have hlow := fzCos_slice_lower hz_bd hk'_pos
  have hfac_eq :
      -(2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * ((k - k' : ℕ) : ℝ) * h) *
          intervalIntegral.compositeTrapezoidal (fzCos (4 * ((k' : ℝ) * h))) (-1) 1 (2 * k') -
        -(2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * ((k - k' : ℕ) : ℝ) * h) *
          ∫ s in (-1 : ℝ)..1, fzCos (4 * ((k' : ℝ) * h)) s =
        (2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * ((k - k' : ℕ) : ℝ) * h) *
          ((∫ s in (-1 : ℝ)..1, fzCos (4 * ((k' : ℝ) * h)) s) -
            intervalIntegral.compositeTrapezoidal (fzCos (4 * ((k' : ℝ) * h)))
              (-1) 1 (2 * k')) := by
    ring
  rw [hfac_eq]
  exact mul_le_mul_of_nonneg_left hlow (by positivity)

private lemma bgBenchmark_A_term_nonneg {D₀ ω₀ h : ℝ} {k : ℕ}
    (hD₀ : 0 ≤ D₀) (hω_pos : 0 < ω₀) (hω_hi : ω₀ < 1.1377)
    (hh : 0 < h) (kh_le : (k : ℝ) * h ≤ 1 / 16) :
    0 ≤ fdCoeffA ⊤ (fun _ _ ↦ D₀) h h 0 k *
      (deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) ((k : ℝ) * h) -
        centralDiffT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) ((k : ℝ) * h)) := by
  let T : ℝ := (k : ℝ) * h
  have hT_nn : 0 ≤ T := by positivity
  rw [fdCoeffA_def, dampingRate_top, zero_add]
  have hderiv_t : deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) T = 2 * Real.cos (ω₀ * T) := by
    have hv0 : (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) =
        fun u ↦ (2 / ω₀) * Real.sin (ω₀ * u) := by
      ext u; rw [bgBenchmarkV_explicit hω_pos]; simp [Real.sin_neg]
    rw [hv0]
    have hd : HasDerivAt (fun u ↦ (2 / ω₀) * Real.sin (ω₀ * u)) (2 * Real.cos (ω₀ * T)) T := by
      have h1 : HasDerivAt (fun u ↦ ω₀ * u) ω₀ T := by simpa using (hasDerivAt_id T).const_mul ω₀
      convert h1.sin.const_mul (2 / ω₀) using 1
      field_simp [hω_pos.ne']
    exact hd.deriv
  have hdiff_t : centralDiffT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) T =
      2 * Real.cos (ω₀ * T) * (Real.sin (ω₀ * h) / (ω₀ * h)) := by
    rw [centralDiffT_def, bgBenchmarkV_explicit hω_pos, bgBenchmarkV_explicit hω_pos]
    simp only [Int.cast_zero, zero_mul, mul_zero, zero_sub, Real.sin_zero, Real.sin_neg]
    have hsub : Real.sin (ω₀ * (T + h)) - Real.sin (ω₀ * (T - h)) =
        2 * Real.cos (ω₀ * T) * Real.sin (ω₀ * h) := by
      rw [show ω₀ * (T + h) = ω₀ * T + ω₀ * h by ring,
        show ω₀ * (T - h) = ω₀ * T - ω₀ * h by ring, Real.sin_add, Real.sin_sub]; ring
    calc (2 / ω₀ * -(-Real.sin (ω₀ * (T + h))) - 2 / ω₀ * -(-Real.sin (ω₀ * (T - h)))) / (2 * h)
        = (Real.sin (ω₀ * (T + h)) - Real.sin (ω₀ * (T - h))) / (ω₀ * h) := by
          field_simp [hω_pos.ne', hh.ne']
      _ = 2 * Real.cos (ω₀ * T) * (Real.sin (ω₀ * h) / (ω₀ * h)) := by
          rw [hsub]; ring
  have hcos_nn : 0 ≤ Real.cos (ω₀ * T) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · have : 0 ≤ ω₀ * T := mul_nonneg hω_pos.le hT_nn
      linarith [Real.pi_pos]
    · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hprod : ω₀ * T ≤ 1.1377 * (1 / 16) :=
        mul_le_mul hω_hi.le kh_le hT_nn (by norm_num)
      linarith
  have hsin_le : Real.sin (ω₀ * h) / (ω₀ * h) ≤ 1 := by
    rw [div_le_one (mul_pos hω_pos hh)]
    exact Real.sin_le (mul_pos hω_pos hh).le
  change 0 ≤ (1 / 2 * D₀) *
    (deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) T -
      centralDiffT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) T)
  rw [hderiv_t, hdiff_t]
  have hsub : 2 * Real.cos (ω₀ * T) - 2 * Real.cos (ω₀ * T) * (Real.sin (ω₀ * h) / (ω₀ * h)) =
      2 * Real.cos (ω₀ * T) * (1 - Real.sin (ω₀ * h) / (ω₀ * h)) := by ring
  rw [hsub]
  exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) hcos_nn) (by linarith))

private lemma bgBenchmark_tt_bound {ω₀ h : ℝ} {k : ℕ}
    (hω_pos : 0 < ω₀) (hω_hi : ω₀ < 1.1377) (hk2 : 2 ≤ k)
    (hh : 0 < h) (kh_le : (k : ℝ) * h ≤ 1 / 16) :
    |deriv (fun s ↦ deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) s) ((k : ℝ) * h) -
        centralDiffTT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) ((k : ℝ) * h)| ≤
      (3 / 10 : ℝ) * ((k : ℝ) * h) * h ^ 2 := by
  let T : ℝ := (k : ℝ) * h
  have hT_pos : 0 < T := mul_pos (Nat.cast_pos.mpr (by omega)) hh
  have hh_le : h ≤ 1 / 32 := by
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    nlinarith
  have hv0 : (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) = fun u ↦ (2 / ω₀) * Real.sin (ω₀ * u) := by
    ext u; rw [bgBenchmarkV_explicit hω_pos]; simp [Real.sin_neg]
  have hderiv1 : ∀ s, deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) s = 2 * Real.cos (ω₀ * s) :=
    fun s ↦ by
      rw [hv0]
      have hd : HasDerivAt (fun u ↦ (2 / ω₀) * Real.sin (ω₀ * u)) (2 * Real.cos (ω₀ * s)) s := by
        have h1 : HasDerivAt (fun u ↦ ω₀ * u) ω₀ s := by simpa using (hasDerivAt_id s).const_mul ω₀
        convert h1.sin.const_mul (2 / ω₀) using 1
        field_simp [hω_pos.ne']
      exact hd.deriv
  have hderiv2 : deriv (fun s ↦ deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) s) T =
      -(2 * ω₀ * Real.sin (ω₀ * T)) := by
    simp_rw [hderiv1]
    have hd : HasDerivAt (fun s ↦ 2 * Real.cos (ω₀ * s)) (-(2 * ω₀ * Real.sin (ω₀ * T))) T := by
      have h1 : HasDerivAt (fun s ↦ ω₀ * s) ω₀ T := by simpa using (hasDerivAt_id T).const_mul ω₀
      convert h1.cos.const_mul 2 using 1; ring
    exact hd.deriv
  have hcd2 : centralDiffTT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) T =
      -(2 * ω₀ * Real.sin (ω₀ * T)) * (2 * (1 - Real.cos (ω₀ * h)) / (ω₀ * h) ^ 2) := by
    rw [centralDiffTT_def, bgBenchmarkV_explicit hω_pos, bgBenchmarkV_explicit hω_pos,
      bgBenchmarkV_explicit hω_pos]
    simp only [Int.cast_zero, zero_mul, mul_zero, zero_sub, Real.sin_zero, Real.sin_neg]
    have h1 : Real.sin (ω₀ * (T + h)) + Real.sin (ω₀ * (T - h)) - 2 * Real.sin (ω₀ * T) =
        -(2 * Real.sin (ω₀ * T) * (1 - Real.cos (ω₀ * h))) := by
      rw [show ω₀ * (T + h) = ω₀ * T + ω₀ * h by ring,
        show ω₀ * (T - h) = ω₀ * T - ω₀ * h by ring, Real.sin_add, Real.sin_sub]
      ring
    calc (2 / ω₀ * -(-Real.sin (ω₀ * (T + h))) + 2 / ω₀ * -(-Real.sin (ω₀ * (T - h))) -
            2 * (2 / ω₀ * -(-Real.sin (ω₀ * T)))) / h ^ 2
        = (2 / ω₀) * (Real.sin (ω₀ * (T + h)) + Real.sin (ω₀ * (T - h)) -
            2 * Real.sin (ω₀ * T)) / h ^ 2 := by ring
      _ = (2 / ω₀) * -(2 * Real.sin (ω₀ * T) * (1 - Real.cos (ω₀ * h))) / h ^ 2 := by rw [h1]
      _ = -(2 * ω₀ * Real.sin (ω₀ * T)) * (2 * (1 - Real.cos (ω₀ * h)) / (ω₀ * h) ^ 2) := by
          field_simp [hω_pos.ne', hh.ne']
  change |deriv (fun s ↦ deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) s) T -
      centralDiffTT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) T| ≤
    (3 / 10 : ℝ) * T * h ^ 2
  rw [hderiv2, hcd2]
  have hfac : -(2 * ω₀ * Real.sin (ω₀ * T)) -
      -(2 * ω₀ * Real.sin (ω₀ * T)) * (2 * (1 - Real.cos (ω₀ * h)) / (ω₀ * h) ^ 2) =
      -(2 * ω₀ * Real.sin (ω₀ * T)) * (1 - 2 * (1 - Real.cos (ω₀ * h)) / (ω₀ * h) ^ 2) := by
    ring
  rw [hfac, abs_mul]
  have hsinT : |-(2 * ω₀ * Real.sin (ω₀ * T))| ≤ 2 * ω₀ ^ 2 * T := by
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * ω₀)]
    have hsin_le := (Real.abs_sin_le_abs (x := ω₀ * T)).trans_eq
      (abs_of_nonneg (mul_nonneg hω_pos.le hT_pos.le))
    calc 2 * ω₀ * |Real.sin (ω₀ * T)| ≤ 2 * ω₀ * (ω₀ * T) := by gcongr
      _ = 2 * ω₀ ^ 2 * T := by ring
  have hcos_err : |1 - 2 * (1 - Real.cos (ω₀ * h)) / (ω₀ * h) ^ 2| ≤ (ω₀ * h) ^ 2 / 12 := by
    have hr : 0 < ω₀ * h / 2 := by positivity
    have hsin_r : (ω₀ * h / 2) - (ω₀ * h / 2) ^ 3 / 6 ≤ Real.sin (ω₀ * h / 2) := by
      let G : ℝ → ℝ := fun r ↦ Real.sin r - r + r ^ 3 / 6
      have hG0 : G 0 = 0 := by simp [G]
      have hG_deriv : ∀ r, HasDerivAt G (Real.cos r - 1 + r ^ 2 / 2) r := fun r ↦ by
        refine (((Real.hasDerivAt_sin r).sub (hasDerivAt_id r)).add
          ((hasDerivAt_pow 3 r).div_const 6)).congr_deriv ?_
        push_cast; ring
      have hG_mono : Monotone G := monotone_of_deriv_nonneg
        (by dsimp [G]; fun_prop) fun r ↦ by
          rw [(hG_deriv r).deriv]
          linarith [Real.one_sub_sq_div_two_le_cos (x := r)]
      have h0le := hG_mono hr.le
      rw [hG0] at h0le
      dsimp [G] at h0le
      linarith
    have hsin_nn : 0 ≤ Real.sin (ω₀ * h / 2) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi hr.le ?_
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hprod : ω₀ * h ≤ 1.1377 * (1 / 32) := mul_le_mul hω_hi.le hh_le hh.le (by norm_num)
      linarith
    have hq_nn : 0 ≤ Real.sin (ω₀ * h / 2) / (ω₀ * h / 2) := div_nonneg hsin_nn hr.le
    have hq_le1 : Real.sin (ω₀ * h / 2) / (ω₀ * h / 2) ≤ 1 :=
      (div_le_one hr).mpr (Real.sin_le hr.le)
    have h1_sub_q : 1 - Real.sin (ω₀ * h / 2) / (ω₀ * h / 2) ≤ (ω₀ * h / 2) ^ 2 / 6 := by
      have hdiv : 1 - (ω₀ * h / 2) ^ 2 / 6 ≤ Real.sin (ω₀ * h / 2) / (ω₀ * h / 2) := by
        rw [le_div_iff₀ hr]; linarith
      linarith
    have hid : 1 - 2 * (1 - Real.cos (ω₀ * h)) / (ω₀ * h) ^ 2 =
        1 - (Real.sin (ω₀ * h / 2) / (ω₀ * h / 2)) ^ 2 := by
      have hdouble : Real.cos (ω₀ * h) = 1 - 2 * Real.sin (ω₀ * h / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (ω₀ * h / 2)
        rw [show 2 * (ω₀ * h / 2) = ω₀ * h by ring, Real.cos_sq'] at h2
        linarith
      rw [hdouble]
      field_simp [(mul_pos hω_pos hh).ne']
      ring
    rw [hid, abs_of_nonneg (by nlinarith [hq_nn, hq_le1])]
    have hfac_sq : 1 - (Real.sin (ω₀ * h / 2) / (ω₀ * h / 2)) ^ 2 =
        (1 - Real.sin (ω₀ * h / 2) / (ω₀ * h / 2)) *
          (1 + Real.sin (ω₀ * h / 2) / (ω₀ * h / 2)) := by ring
    rw [hfac_sq]
    calc (1 - Real.sin (ω₀ * h / 2) / (ω₀ * h / 2)) *
            (1 + Real.sin (ω₀ * h / 2) / (ω₀ * h / 2))
        ≤ ((ω₀ * h / 2) ^ 2 / 6) * 2 :=
          mul_le_mul h1_sub_q (by linarith) (by linarith) (by positivity)
      _ = (ω₀ * h) ^ 2 / 12 := by ring
  calc |-(2 * ω₀ * Real.sin (ω₀ * T))| * |1 - 2 * (1 - Real.cos (ω₀ * h)) / (ω₀ * h) ^ 2|
      ≤ (2 * ω₀ ^ 2 * T) * ((ω₀ * h) ^ 2 / 12) :=
        mul_le_mul hsinT hcos_err (abs_nonneg _) (by positivity)
    _ = (ω₀ ^ 4 / 6) * T * h ^ 2 := by ring
    _ ≤ (3 / 10 : ℝ) * T * h ^ 2 := by
        have hω2 : ω₀ ^ 2 ≤ 1.1377 ^ 2 :=
          sq_le_sq' (by linarith [hω_pos]) hω_hi.le
        have hω4' : ω₀ ^ 4 ≤ (1.1377 : ℝ) ^ 4 := by
          calc ω₀ ^ 4 = ω₀ ^ 2 * ω₀ ^ 2 := by ring
            _ ≤ 1.1377 ^ 2 * 1.1377 ^ 2 := mul_self_le_mul_self (sq_nonneg ω₀) hω2
            _ = (1.1377 : ℝ) ^ 4 := by ring
        have hω4 : ω₀ ^ 4 / 6 ≤ 3 / 10 := by
          calc ω₀ ^ 4 / 6 ≤ (1.1377 : ℝ) ^ 4 / 6 :=
                div_le_div_of_nonneg_right hω4' (by norm_num)
            _ ≤ (3 / 10 : ℝ) := by norm_num
        have hnn : 0 ≤ T * h ^ 2 := by positivity
        calc (ω₀ ^ 4 / 6) * T * h ^ 2
            = (ω₀ ^ 4 / 6) * (T * h ^ 2) := by ring
          _ ≤ (3 / 10 : ℝ) * (T * h ^ 2) := mul_le_mul_of_nonneg_right hω4 hnn
          _ = (3 / 10 : ℝ) * T * h ^ 2 := by ring

private lemma bgBenchmark_rep_bound {ω₀ h : ℝ} {k : ℕ}
    (hω_pos : 0 < ω₀) (hk2 : 2 ≤ k) (hh : 0 < h) (kh_le : (k : ℝ) * h ≤ 1 / 16) :
    |fdIntegralApproxFromVxx (spatialSecondDerivReal (bgBenchmarkV ω₀)) h h 0 k -
        fdIntegralApprox (bgBenchmarkV ω₀) h h 0 k| ≤
      8 * ((k : ℝ) * h) * h ^ 2 := by
  let T : ℝ := (k : ℝ) * h
  have hT_pos : 0 < T := mul_pos (Nat.cast_pos.mpr (by omega)) hh
  have hh_le : h ≤ 1 / 32 := by
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    nlinarith
  have hcos_4 : |1 - 2 * (1 - Real.cos (4 * h)) / (4 * h) ^ 2| ≤ (4 * h) ^ 2 / 12 := by
    have hr : 0 < 4 * h / 2 := by positivity
    have hsin_r : (4 * h / 2) - (4 * h / 2) ^ 3 / 6 ≤ Real.sin (4 * h / 2) := by
      let G : ℝ → ℝ := fun r ↦ Real.sin r - r + r ^ 3 / 6
      have hG0 : G 0 = 0 := by simp [G]
      have hG_deriv : ∀ r, HasDerivAt G (Real.cos r - 1 + r ^ 2 / 2) r := fun r ↦ by
        refine (((Real.hasDerivAt_sin r).sub (hasDerivAt_id r)).add
          ((hasDerivAt_pow 3 r).div_const 6)).congr_deriv ?_
        push_cast; ring
      have hG_mono : Monotone G := monotone_of_deriv_nonneg
        (by dsimp [G]; fun_prop) fun r ↦ by
          rw [(hG_deriv r).deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := r)]
      have h0le := hG_mono hr.le; rw [hG0] at h0le; dsimp [G] at h0le; linarith
    have hsin_nn : 0 ≤ Real.sin (4 * h / 2) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi hr.le ?_
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      linarith
    have hq_nn : 0 ≤ Real.sin (4 * h / 2) / (4 * h / 2) := div_nonneg hsin_nn hr.le
    have hq_le1 : Real.sin (4 * h / 2) / (4 * h / 2) ≤ 1 := (div_le_one hr).mpr (Real.sin_le hr.le)
    have h1_sub_q : 1 - Real.sin (4 * h / 2) / (4 * h / 2) ≤ (4 * h / 2) ^ 2 / 6 := by
      have hdiv : 1 - (4 * h / 2) ^ 2 / 6 ≤ Real.sin (4 * h / 2) / (4 * h / 2) := by
        rw [le_div_iff₀ hr]; linarith
      linarith
    have hid : 1 - 2 * (1 - Real.cos (4 * h)) / (4 * h) ^ 2 =
        1 - (Real.sin (4 * h / 2) / (4 * h / 2)) ^ 2 := by
      have hdouble : Real.cos (4 * h) = 1 - 2 * Real.sin (4 * h / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (4 * h / 2)
        rw [show 2 * (4 * h / 2) = 4 * h by ring, Real.cos_sq'] at h2; linarith
      rw [hdouble]; field_simp [(mul_pos (by norm_num : (0 : ℝ) < 4) hh).ne']; ring
    rw [hid, abs_of_nonneg (by nlinarith [hq_nn, hq_le1])]
    have hfac_sq : 1 - (Real.sin (4 * h / 2) / (4 * h / 2)) ^ 2 =
        (1 - Real.sin (4 * h / 2) / (4 * h / 2)) *
          (1 + Real.sin (4 * h / 2) / (4 * h / 2)) := by ring
    rw [hfac_sq]
    calc (1 - Real.sin (4 * h / 2) / (4 * h / 2)) *
            (1 + Real.sin (4 * h / 2) / (4 * h / 2))
        ≤ ((4 * h / 2) ^ 2 / 6) * 2 :=
          mul_le_mul h1_sub_q (by linarith) (by linarith) (by positivity)
      _ = (4 * h) ^ 2 / 12 := by ring
  have hxx_err : ∀ x t : ℝ, 0 ≤ t → t ≤ T →
      |centralDiffXX (bgBenchmarkV ω₀) h x t - spatialSecondDerivReal (bgBenchmarkV ω₀) x t| ≤
        43 * T * h ^ 2 := by
    intro x t _ htT
    rw [centralDiffXX_def, bgBenchmarkV_xx_explicit hω_pos, bgBenchmarkV_explicit hω_pos,
      bgBenchmarkV_explicit hω_pos, bgBenchmarkV_explicit hω_pos]
    have h_id :
        ((2 / ω₀) * (Real.sin (4 * (x + h)) - Real.sin (4 * (x + h) - ω₀ * t)) +
          (2 / ω₀) * (Real.sin (4 * (x - h)) - Real.sin (4 * (x - h) - ω₀ * t)) -
          2 * ((2 / ω₀) * (Real.sin (4 * x) - Real.sin (4 * x - ω₀ * t)))) / h ^ 2 -
          -(2 * 4 ^ 2 / ω₀) * (Real.sin (4 * x) - Real.sin (4 * x - ω₀ * t)) =
        (2 * 4 ^ 2 / ω₀) * (Real.sin (4 * x) - Real.sin (4 * x - ω₀ * t)) *
          (1 - 2 * (1 - Real.cos (4 * h)) / (4 * h) ^ 2) := by
      have hs1 : Real.sin (4 * (x + h)) + Real.sin (4 * (x - h)) - 2 * Real.sin (4 * x) =
          -(2 * Real.sin (4 * x) * (1 - Real.cos (4 * h))) := by
        rw [show 4 * (x + h) = 4 * x + 4 * h by ring,
          show 4 * (x - h) = 4 * x - 4 * h by ring, Real.sin_add, Real.sin_sub]; ring
      have hs2 : Real.sin (4 * (x + h) - ω₀ * t) + Real.sin (4 * (x - h) - ω₀ * t) -
            2 * Real.sin (4 * x - ω₀ * t) =
          -(2 * Real.sin (4 * x - ω₀ * t) * (1 - Real.cos (4 * h))) := by
        rw [show 4 * (x + h) - ω₀ * t = (4 * x - ω₀ * t) + 4 * h by ring,
          show 4 * (x - h) - ω₀ * t = (4 * x - ω₀ * t) - 4 * h by ring,
          Real.sin_add (4 * x - ω₀ * t) (4 * h), Real.sin_sub (4 * x - ω₀ * t) (4 * h)]; ring
      have hcomb :
          (2 / ω₀) * (Real.sin (4 * (x + h)) - Real.sin (4 * (x + h) - ω₀ * t)) +
            (2 / ω₀) * (Real.sin (4 * (x - h)) - Real.sin (4 * (x - h) - ω₀ * t)) -
            2 * ((2 / ω₀) * (Real.sin (4 * x) - Real.sin (4 * x - ω₀ * t))) =
          (2 / ω₀) * ((Real.sin (4 * (x + h)) + Real.sin (4 * (x - h)) -
              2 * Real.sin (4 * x)) -
            (Real.sin (4 * (x + h) - ω₀ * t) + Real.sin (4 * (x - h) - ω₀ * t) -
              2 * Real.sin (4 * x - ω₀ * t))) := by ring
      rw [hcomb, hs1, hs2]
      field_simp [hω_pos.ne', hh.ne']
      ring
    rw [h_id, abs_mul]
    have hsin_diff : |Real.sin (4 * x) - Real.sin (4 * x - ω₀ * t)| ≤ ω₀ * T := by
      have hprod : Real.sin (4 * x) - Real.sin (4 * x - ω₀ * t) =
          2 * Real.sin (ω₀ * t / 2) * Real.cos (4 * x - ω₀ * t / 2) := by
        let α := 4 * x - ω₀ * t / 2
        let β := ω₀ * t / 2
        have h1 : Real.sin (4 * x) = Real.sin (α + β) := by congr 1; dsimp [α, β]; ring
        have h2 : Real.sin (4 * x - ω₀ * t) = Real.sin (α - β) := by congr 1; dsimp [α, β]; ring
        have h3 : Real.cos (4 * x - ω₀ * t / 2) = Real.cos α := rfl
        rw [h1, h2, h3, Real.sin_add α β, Real.sin_sub α β]; dsimp [β]; ring
      rw [hprod, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hs1 := (Real.abs_sin_le_abs (x := ω₀ * t / 2)).trans_eq
        (abs_of_nonneg (by positivity))
      calc 2 * |Real.sin (ω₀ * t / 2)| * |Real.cos (4 * x - ω₀ * t / 2)|
          ≤ 2 * (ω₀ * t / 2) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by norm_num))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = ω₀ * t := by ring
        _ ≤ ω₀ * T := mul_le_mul_of_nonneg_left htT hω_pos.le
    have hv_bd : |(2 * 4 ^ 2 / ω₀) * (Real.sin (4 * x) - Real.sin (4 * x - ω₀ * t))| ≤
        2 * 4 ^ 2 * T := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * 4 ^ 2 / ω₀)]
      calc (2 * 4 ^ 2 / ω₀) * |Real.sin (4 * x) - Real.sin (4 * x - ω₀ * t)|
          ≤ (2 * 4 ^ 2 / ω₀) * (ω₀ * T) := mul_le_mul_of_nonneg_left hsin_diff (by positivity)
        _ = 2 * 4 ^ 2 * T := by field_simp [hω_pos.ne']
    calc |(2 * 4 ^ 2 / ω₀) * (Real.sin (4 * x) - Real.sin (4 * x - ω₀ * t))| *
            |1 - 2 * (1 - Real.cos (4 * h)) / (4 * h) ^ 2|
        ≤ (2 * 4 ^ 2 * T) * ((4 * h) ^ 2 / 12) :=
          mul_le_mul hv_bd hcos_4 (abs_nonneg _) (by positivity)
      _ = (4 ^ 4 / 6) * T * h ^ 2 := by ring
      _ ≤ 43 * T * h ^ 2 := by
          have hnn : 0 ≤ T * h ^ 2 := by positivity
          nlinarith
  have hcone := abs_fdIntegralApproxFromVxx_sub_fdIntegralApprox_le_on_cone
    (v := bgBenchmarkV ω₀) (l := 0) (k := k) (M := 43 * T) hh rfl le_rfl
    (hxx_err ((0 : ℤ) * h) ((k : ℝ) * h) hT_pos.le le_rfl)
    fun k' hk' l' _ ↦ by
      rw [Finset.mem_Icc] at hk'
      have ht_nn : 0 ≤ ((k - k' : ℤ) : ℝ) * h := by
        have : (0 : ℤ) ≤ (k : ℤ) - (k' : ℤ) := by omega
        exact mul_nonneg (by exact_mod_cast this) hh.le
      have ht_le : ((k - k' : ℤ) : ℝ) * h ≤ T := by
        have : (k : ℤ) - (k' : ℤ) ≤ (k : ℤ) := by omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hh.le
      exact hxx_err ((0 - l' : ℤ) * h) ((k - k' : ℤ) * h) ht_nn ht_le
  refine hcone.trans ?_
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hfac : Real.pi * h / 4 + 2 * T ≤ 1 / 6 := by nlinarith [hh_le, kh_le]
  have hnn : 0 ≤ 43 * T * h ^ 2 := by positivity
  calc (Real.pi * h / 4 + 2 * T) * (43 * T) * h ^ 2
      = (Real.pi * h / 4 + 2 * T) * (43 * T * h ^ 2) := by ring
    _ ≤ (1 / 6) * (43 * T * h ^ 2) := mul_le_mul_of_nonneg_right hfac hnn
    _ ≤ 8 * T * h ^ 2 := by nlinarith

private lemma bgBenchmark_trap_phi_bound {ω₀ h : ℝ} {k : ℕ}
    (hω_lo : 1.1376 < ω₀) (hω_hi : ω₀ < 1.1377) (hk2 : 2 ≤ k)
    (hh : 0 < h) (kh_le : (k : ℝ) * h ≤ 1 / 16) :
    |(∫ t' in (0 : ℝ)..((k : ℝ) * h), bgBenchmarkPhi ω₀ ((k : ℝ) * h) t') -
        intervalIntegral.compositeTrapezoidal (bgBenchmarkPhi ω₀ ((k : ℝ) * h)) 0
          ((k : ℝ) * h) k| ≤
      16 * ((k : ℝ) * h) * h ^ 2 := by
  let T : ℝ := (k : ℝ) * h
  have hω_pos : 0 < ω₀ := by linarith
  have hT_pos : 0 < T := mul_pos (Nat.cast_pos.mpr (by omega)) hh
  let ψ : ℝ → ℝ := fun t' ↦
    -(2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * (T - t')) * (Real.pi * Real.besselJRadial 1 (4 * t'))
  have hcongr_ψ : ∀ t' ∈ Icc 0 T, bgBenchmarkPhi ω₀ T t' = ψ t' :=
    fun t' ht' ↦ bgBenchmarkPhi_exact hω_pos ht'
  have hint_eq : ∫ t' in (0 : ℝ)..T, bgBenchmarkPhi ω₀ T t' = ∫ t' in (0 : ℝ)..T, ψ t' :=
    intervalIntegral.integral_congr fun t' ht' ↦ by
      rw [uIcc_of_le hT_pos.le] at ht'; exact hcongr_ψ t' ht'
  have hcomp_eq : intervalIntegral.compositeTrapezoidal (bgBenchmarkPhi ω₀ T) 0 T k =
      intervalIntegral.compositeTrapezoidal ψ 0 T k := by
    simp only [intervalIntegral.compositeTrapezoidal_def, intervalIntegral.trapezoidalRule_def]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < k := Finset.mem_range.mp hm
    have h1 := intervalIntegral.trapezoidalNode_mem_Icc hT_pos.le (by omega : k ≠ 0) hm_lt.le
    have h2 := intervalIntegral.trapezoidalNode_mem_Icc hT_pos.le (by omega : k ≠ 0) hm_lt
    rw [hcongr_ψ _ h1, hcongr_ψ _ h2]
  change |(∫ t' in (0 : ℝ)..T, bgBenchmarkPhi ω₀ T t') -
      intervalIntegral.compositeTrapezoidal (bgBenchmarkPhi ω₀ T) 0 T k| ≤
    16 * T * h ^ 2
  rw [hint_eq, hcomp_eq]
  let H : ℝ → ℝ → ℝ := fun s t' ↦
    -(2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * (T - t')) * Real.cos (4 * t' * s)
  have hψ_eq_int : ∀ t' : ℝ, ψ t' = ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) * H s t' := by
    intro t'
    have heq : (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2) * H s t') =
        fun s : ℝ ↦ (-(2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * (T - t'))) *
          (Real.sqrt (1 - s ^ 2) * Real.cos ((4 * t') * s)) := by
      ext s; dsimp [H]; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq_mul_cos]
  have hFubini :
      ∫ t' in (0 : ℝ)..T, ψ t' =
        ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) * ∫ t' in (0 : ℝ)..T, H s t' := by
    simp_rw [hψ_eq_int]
    rw [intervalIntegral.integral_of_le hT_pos.le,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le hT_pos.le]
    have hcont_prod : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (1 - p.2 ^ 2) * H p.2 p.1) := by
      dsimp [H]; fun_prop
    have hint_prod : Integrable (Function.uncurry fun t' s ↦ Real.sqrt (1 - s ^ 2) * H s t')
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-1) 1))) := by
      rw [Measure.prod_restrict]
      change IntegrableOn _ (Ioc 0 T ×ˢ Ioc (-1) 1) (volume.prod volume)
      exact (hcont_prod.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [MeasureTheory.integral_integral_swap hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
  have hcomp_swap :
      intervalIntegral.compositeTrapezoidal ψ 0 T k =
        ∫ s in (-1 : ℝ)..1,
          Real.sqrt (1 - s ^ 2) * intervalIntegral.compositeTrapezoidal (H s) 0 T k := by
    simp only [intervalIntegral.compositeTrapezoidal_def, intervalIntegral.trapezoidalRule_def]
    let g : ℕ → ℝ → ℝ := fun m s ↦
      Real.sqrt (1 - s ^ 2) *
        ((intervalIntegral.trapezoidalNode 0 T k (m + 1) -
            intervalIntegral.trapezoidalNode 0 T k m) / 2 *
          (H s (intervalIntegral.trapezoidalNode 0 T k m) +
            H s (intervalIntegral.trapezoidalNode 0 T k (m + 1))))
    have hint_panel : ∀ m ∈ Finset.range k,
        (intervalIntegral.trapezoidalNode 0 T k (m + 1) -
            intervalIntegral.trapezoidalNode 0 T k m) / 2 *
          (ψ (intervalIntegral.trapezoidalNode 0 T k m) +
            ψ (intervalIntegral.trapezoidalNode 0 T k (m + 1))) =
        ∫ s in (-1 : ℝ)..1, g m s := by
      intro m _
      let a := intervalIntegral.trapezoidalNode 0 T k m
      let b := intervalIntegral.trapezoidalNode 0 T k (m + 1)
      rw [hψ_eq_int a, hψ_eq_int b]
      have ha_int : IntervalIntegrable (fun s ↦ Real.sqrt (1 - s ^ 2) * H s a) volume (-1) 1 :=
        (by dsimp [H]; fun_prop : Continuous _).intervalIntegrable (-1) 1
      have hb_int : IntervalIntegrable (fun s ↦ Real.sqrt (1 - s ^ 2) * H s b) volume (-1) 1 :=
        (by dsimp [H]; fun_prop : Continuous _).intervalIntegrable (-1) 1
      rw [← intervalIntegral.integral_add ha_int hb_int, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [g]; ring
    have hsum_int : ∀ S : Finset ℕ,
        (∑ m ∈ S, ∫ s in (-1 : ℝ)..1, g m s) = ∫ s in (-1 : ℝ)..1, ∑ m ∈ S, g m s := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, ih, ← intervalIntegral.integral_add]
        · refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [Finset.sum_insert ha]
        · exact (by dsimp [g, H]; fun_prop : Continuous _).intervalIntegrable (-1) 1
        · exact (by dsimp [g, H]; fun_prop : Continuous _).intervalIntegrable (-1) 1
    rw [Finset.sum_congr rfl hint_panel, hsum_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [g]; rw [Finset.mul_sum]
  have hc1 : Continuous (fun s ↦ ∫ t' in (0 : ℝ)..T, H s t') :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by dsimp [H]; fun_prop) 0 T
  have hc2 : Continuous (fun s ↦ intervalIntegral.compositeTrapezoidal (H s) 0 T k) := by
    simp only [intervalIntegral.compositeTrapezoidal_def, intervalIntegral.trapezoidalRule_def]
    dsimp [H]; fun_prop
  have hint_prod1 : IntervalIntegrable
      (fun s ↦ Real.sqrt (1 - s ^ 2) * ∫ t' in (0 : ℝ)..T, H s t') volume (-1) 1 :=
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)).mul hc1).intervalIntegrable
      (-1) 1
  have hint_prod2 : IntervalIntegrable
      (fun s ↦ Real.sqrt (1 - s ^ 2) * intervalIntegral.compositeTrapezoidal (H s) 0 T k)
      volume (-1) 1 :=
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)).mul hc2).intervalIntegrable
      (-1) 1
  rw [hFubini, hcomp_swap, ← intervalIntegral.integral_sub hint_prod1 hint_prod2]
  have hH_err : ∀ s ∈ Icc (-1 : ℝ) 1,
      |(∫ t' in (0 : ℝ)..T, H s t') - intervalIntegral.compositeTrapezoidal (H s) 0 T k| ≤
        115 * T ^ 3 / (12 * (k : ℝ) ^ 2) := by
    intro s hs
    let H' : ℝ → ℝ := fun t' ↦
      -(2 * 4 ^ 2 / ω₀) * (-ω₀ * Real.cos (ω₀ * (T - t')) * Real.cos (4 * t' * s) -
        4 * s * Real.sin (ω₀ * (T - t')) * Real.sin (4 * t' * s))
    let H'' : ℝ → ℝ := fun t' ↦
      -(2 * 4 ^ 2 / ω₀) * (-(ω₀ ^ 2 + (4 * s) ^ 2) * Real.sin (ω₀ * (T - t')) *
          Real.cos (4 * t' * s) +
        2 * ω₀ * (4 * s) * Real.cos (ω₀ * (T - t')) * Real.sin (4 * t' * s))
    have hH_d1 : ∀ t' ∈ Icc 0 T, HasDerivAt (H s) (H' t') t' := fun t' _ ↦ by
      have hin1 : HasDerivAt (fun u ↦ ω₀ * (T - u)) (-ω₀) t' := by
        simpa using (((hasDerivAt_id t').const_sub T).const_mul ω₀)
      have hd1 : HasDerivAt (fun u ↦ Real.sin (ω₀ * (T - u)))
          (-ω₀ * Real.cos (ω₀ * (T - t'))) t' := by
        simpa [mul_comm] using hin1.sin
      have hin2 : HasDerivAt (fun u ↦ 4 * u * s) (4 * s) t' :=
        (((hasDerivAt_id t').const_mul 4).mul_const s).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun u ↦ Real.cos (4 * u * s))
          (-(4 * s) * Real.sin (4 * t' * s)) t' := by
        simpa [mul_comm] using hin2.cos
      have hraw := (hd1.mul hd2).const_mul (-(2 * 4 ^ 2 / ω₀))
      have hG : H s = fun y ↦ -(2 * 4 ^ 2 / ω₀) *
          (((fun u ↦ Real.sin (ω₀ * (T - u))) * (fun u ↦ Real.cos (4 * u * s))) y) :=
        funext fun y ↦ by dsimp [H]; ring
      rw [← hG] at hraw
      exact hraw.congr_deriv (by dsimp [H']; ring)
    have hH_d2 : ∀ t' ∈ Icc 0 T, HasDerivAt H' (H'' t') t' := fun t' _ ↦ by
      have hin1 : HasDerivAt (fun u ↦ ω₀ * (T - u)) (-ω₀) t' := by
        simpa using (((hasDerivAt_id t').const_sub T).const_mul ω₀)
      have hsin1 : HasDerivAt (fun u ↦ Real.sin (ω₀ * (T - u)))
          (-ω₀ * Real.cos (ω₀ * (T - t'))) t' := by
        simpa [mul_comm] using hin1.sin
      have hcos1 : HasDerivAt (fun u ↦ Real.cos (ω₀ * (T - u)))
          (ω₀ * Real.sin (ω₀ * (T - t'))) t' := by
        simpa [mul_comm] using hin1.cos
      have hin2 : HasDerivAt (fun u ↦ 4 * u * s) (4 * s) t' :=
        (((hasDerivAt_id t').const_mul 4).mul_const s).congr_deriv (by ring)
      have hsin2 : HasDerivAt (fun u ↦ Real.sin (4 * u * s))
          ((4 * s) * Real.cos (4 * t' * s)) t' := by
        simpa [mul_comm] using hin2.sin
      have hcos2 : HasDerivAt (fun u ↦ Real.cos (4 * u * s))
          (-(4 * s) * Real.sin (4 * t' * s)) t' := by
        simpa [mul_comm] using hin2.cos
      have ht1 := (hcos1.const_mul (-ω₀)).mul hcos2
      have ht2 := (hsin1.const_mul (4 * s)).mul hsin2
      have hraw := (ht1.sub ht2).const_mul (-(2 * 4 ^ 2 / ω₀))
      have hG : H' = fun y ↦ -(2 * 4 ^ 2 / ω₀) *
          ((((fun u ↦ -ω₀ * Real.cos (ω₀ * (T - u))) * (fun u ↦ Real.cos (4 * u * s))) -
            ((fun u ↦ 4 * s * Real.sin (ω₀ * (T - u))) * (fun u ↦ Real.sin (4 * u * s)))) y) :=
        funext fun y ↦ by dsimp [H']
      rw [← hG] at hraw
      exact hraw.congr_deriv (by dsimp [H'']; ring)
    have hM_bd : ∀ t' ∈ Icc 0 T, |H'' t'| ≤ 115 := fun t' ht' ↦ by
      have hs_abs : |s| ≤ 1 := abs_le.mpr hs
      have ht1 : |Real.sin (ω₀ * (T - t'))| ≤ ω₀ * T := by
        have h := Real.abs_sin_le_abs (x := ω₀ * (T - t'))
        rw [abs_mul, abs_of_pos hω_pos, abs_of_nonneg (sub_nonneg.mpr ht'.2)] at h
        exact h.trans (mul_le_mul_of_nonneg_left (by linarith [ht'.1]) hω_pos.le)
      have ht2 : |Real.sin (4 * t' * s)| ≤ 4 * T := by
        have h := Real.abs_sin_le_abs (x := 4 * t' * s)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_nonneg ht'.1] at h
        calc |Real.sin (4 * t' * s)|
            ≤ 4 * t' * |s| := h
          _ ≤ 4 * T * 1 := mul_le_mul (mul_le_mul_of_nonneg_left ht'.2 (by norm_num))
                hs_abs (abs_nonneg _) (by positivity)
          _ = 4 * T := mul_one _
      have hsq_s : (4 * s) ^ 2 ≤ 4 ^ 2 := by
        have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        nlinarith
      have h1 : |-(ω₀ ^ 2 + (4 * s) ^ 2) * Real.sin (ω₀ * (T - t')) * Real.cos (4 * t' * s)| ≤
          (ω₀ ^ 2 + 4 ^ 2) * (ω₀ * T) := by
        rw [neg_mul, neg_mul, abs_neg, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ ω₀ ^ 2 + (4 * s) ^ 2)]
        calc (ω₀ ^ 2 + (4 * s) ^ 2) * |Real.sin (ω₀ * (T - t'))| * |Real.cos (4 * t' * s)|
            ≤ (ω₀ ^ 2 + 4 ^ 2) * (ω₀ * T) * 1 :=
              mul_le_mul (mul_le_mul (by linarith) ht1 (abs_nonneg _) (by positivity))
                (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          _ = (ω₀ ^ 2 + 4 ^ 2) * (ω₀ * T) := mul_one _
      have h2 : |2 * ω₀ * (4 * s) * Real.cos (ω₀ * (T - t')) * Real.sin (4 * t' * s)| ≤
          2 * ω₀ * 4 * (4 * T) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * ω₀),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        calc 2 * ω₀ * (4 * |s|) * |Real.cos (ω₀ * (T - t'))| * |Real.sin (4 * t' * s)|
            ≤ 2 * ω₀ * (4 * 1) * 1 * (4 * T) := by
              gcongr
              exact Real.abs_cos_le_one _
          _ = 2 * ω₀ * 4 * (4 * T) := by ring
      dsimp [H'']
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * 4 ^ 2 / ω₀)]
      have hsum := (abs_add_le _ _).trans (add_le_add h1 h2)
      have hnum1 : (ω₀ ^ 2 + 4 ^ 2) * (ω₀ * T) + 2 * ω₀ * 4 * (4 * T) ≤ 4 := by
        have hωT : ω₀ * T ≤ 1.1377 * (1 / 16) :=
          mul_le_mul hω_hi.le kh_le hT_pos.le (by norm_num)
        have hT_le : T ≤ 1 / 16 := kh_le
        have hω2 : ω₀ ^ 2 ≤ 1.1377 ^ 2 := sq_le_sq' (by linarith) hω_hi.le
        calc (ω₀ ^ 2 + 4 ^ 2) * (ω₀ * T) + 2 * ω₀ * 4 * (4 * T)
            ≤ (1.1377 ^ 2 + 4 ^ 2) * (1.1377 * (1 / 16)) +
                2 * 1.1377 * 4 * (4 * (1 / 16)) := by gcongr
          _ ≤ 4 := by norm_num
      have hnum2 : (2 * 4 ^ 2 / ω₀) * 4 ≤ 115 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hω_pos]
        nlinarith [hω_lo]
      calc (2 * 4 ^ 2 / ω₀) * |_ + _|
          ≤ (2 * 4 ^ 2 / ω₀) * ((ω₀ ^ 2 + 4 ^ 2) * (ω₀ * T) + 2 * ω₀ * 4 * (4 * T)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ (2 * 4 ^ 2 / ω₀) * 4 := mul_le_mul_of_nonneg_left hnum1 (by positivity)
        _ ≤ 115 := hnum2
    have hpeano := intervalIntegral.abs_integral_sub_compositeTrapezoidal_le hT_pos.le
      (by omega : 0 < k)
      hH_d1 hH_d2 ((by dsimp [H'']; fun_prop : Continuous _).intervalIntegrable 0 T) hM_bd
    simpa only [sub_zero] using hpeano
  have hdiff_cont : Continuous (fun s ↦ Real.sqrt (1 - s ^ 2) *
      ((∫ t' in (0 : ℝ)..T, H s t') - intervalIntegral.compositeTrapezoidal (H s) 0 T k)) :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)).mul (hc1.sub hc2)
  have hbound_int : IntervalIntegrable
      (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2) * (115 * T ^ 3 / (12 * (k : ℝ) ^ 2))) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable (-1) 1
  have hhi := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (hdiff_cont.intervalIntegrable (-1) 1) hbound_int fun s hs ↦
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hH_err s hs)) (Real.sqrt_nonneg _)
  have hlo := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    hbound_int.neg (hdiff_cont.intervalIntegrable (-1) 1) fun s hs ↦ by
      rw [Pi.neg_apply, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hH_err s hs)) (Real.sqrt_nonneg _)
  rw [intervalIntegral.integral_mul_const, integral_sqrt_one_sub_sq] at hhi
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, intervalIntegral.integral_mul_const,
    integral_sqrt_one_sub_sq] at hlo
  have hbd_final : (Real.pi / 2) * (115 * T ^ 3 / (12 * (k : ℝ) ^ 2)) ≤ 16 * T * h ^ 2 := by
    have hk_r_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hTh : T ^ 3 / (k : ℝ) ^ 2 = T * h ^ 2 := by
      dsimp [T]; field_simp [hk_r_ne]
    have hcoeff : (Real.pi / 2) * (115 / 12) ≤ 16 := by linarith [Real.pi_lt_d2]
    have hnn : 0 ≤ T * h ^ 2 := by positivity
    calc (Real.pi / 2) * (115 * T ^ 3 / (12 * (k : ℝ) ^ 2))
        = (Real.pi / 2) * ((115 / 12) * (T ^ 3 / (k : ℝ) ^ 2)) := by ring
      _ = ((Real.pi / 2) * (115 / 12)) * (T * h ^ 2) := by rw [hTh]; ring
      _ ≤ 16 * (T * h ^ 2) := mul_le_mul_of_nonneg_right hcoeff hnn
      _ = 16 * T * h ^ 2 := by ring
  simp_rw [mul_sub] at hhi hlo
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Section 4.3 Erratum Counterexample** (`arXiv:2506.11390v1`, Section 4.3, p. 17, l. 981):
Consider the Section 4.4 lossless constant-Drude-weight benchmark solution
$j_0(x, t) = 2 \cos(\xi_0 x - \omega_0 t)$ with $\tau = \infty$, $D(x, t) \equiv D_0 = 0.675$,
$\xi_0 = 4$, and $\omega_0 = \mathrm{undampedOmega0}\;1\;1\;D_0\;\xi_0$, whose time primitive is
$v(x, t) = \mathrm{timePrimitiveReal}\;j_0\;x\;t = \frac{2}{\omega_0}
\left(\sin(\xi_0 x) - \sin(\xi_0 x - \omega_0 t)\right)$.
For mesh size $h = \Delta x = \Delta t$ and $T = k h$ satisfying $0 < T \le 1 / 16$ and $k \ge 2$,
the exact truncation error $|\mathcal{E}(0, T)|$ at $l = 0$ satisfies an explicit $\Omega(T h)$
lower bound
$$c_0 \, T \, h \le |\mathcal{E}(0, k h)|$$
with $c_0 > 0$ independent of $h$, showing that $\mathcal{E}(0, T)$ is strictly $\Theta(h)$ and
cannot be $O(\Delta t^2) + O(\Delta x^2)$ as stated in `p. 17, l. 981`. -/
theorem bgBenchmark_truncationError_lowerBound :
    let D₀ : ℝ := 675 / 1000
    let ξ₀ : ℝ := 4
    let ω₀ : ℝ := undampedOmega0 1 1 D₀ ξ₀
    let j_real : ℝ → ℝ → ℝ := fun x t ↦ bgCurrentReal ξ₀ ω₀ x t
    let v : ℝ → ℝ → ℝ := timePrimitiveReal j_real
    ∃ c₀ > 0, ∀ (k : ℕ) (h : ℝ), 2 ≤ k → 0 < h → (k : ℝ) * h ≤ 1 / 16 →
      c₀ * ((k : ℝ) * h) * h ≤ |truncationError ⊤ (fun _ _ ↦ D₀) v h h 0 k| := by
  dsimp only
  let D₀ : ℝ := 675 / 1000
  let ω₀ : ℝ := undampedOmega0 1 1 D₀ 4
  have hω_bd := undampedOmega0_benchmark_bounds
  have hω_pos : 0 < ω₀ := by dsimp [ω₀, D₀]; linarith [hω_bd.1]
  refine ⟨1 / 10, by norm_num, fun k h hk2 hh kh_le ↦ ?_⟩
  let T : ℝ := (k : ℝ) * h
  have hT_pos : 0 < T := mul_pos (Nat.cast_pos.mpr (by omega)) hh
  let vxx := spatialSecondDerivReal (bgBenchmarkV ω₀)
  let φ := bgBenchmarkPhi ω₀ T
  change (1 / 10 : ℝ) * ((k : ℝ) * h) * h ≤
    |truncationError ⊤ (fun _ _ ↦ D₀) (bgBenchmarkV ω₀) h h 0 k|
  rw [truncationError_eq_sum_errors]
  have hcomp_t :
      intervalIntegral.compositeTrapezoidal φ 0 T k =
        h * (φ 0 / 2 + φ T / 2 + ∑ k' ∈ Finset.Icc 1 (k - 1), φ ((k' : ℝ) * h)) := by
    rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico φ 0 T (by omega)]
    simp only [intervalIntegral.trapezoidalStep_def, intervalIntegral.trapezoidalNode_def,
      sub_zero, zero_add]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep_val : T / (k : ℝ) = h := by dsimp [T]; field_simp [hk_ne]
    rw [hstep_val]
    have hsum_Ico :
        ∑ k' ∈ Finset.Ico 1 k, φ ((k' : ℝ) * h) =
          ∑ k' ∈ Finset.Icc 1 (k - 1), φ ((k' : ℝ) * h) := by
      congr 1
    rw [hsum_Ico]; ring
  have hφ_T0 : φ T = 0 := by
    dsimp [φ]
    rw [bgBenchmarkPhi_exact hω_pos ⟨hT_pos.le, le_rfl⟩, sub_self, mul_zero, Real.sin_zero,
      mul_zero, zero_mul]
  have hPhi_eq :
      nondimLightConeOpReal (bgBenchmarkV ω₀) ((0 : ℤ) * h) ((k : ℝ) * h) =
        ∫ t' in (0 : ℝ)..T, φ t' := by
    rw [nondimLightConeOpReal_def, lightConeOpReal_def]
    simp only [Int.cast_zero, zero_mul, zero_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t' ht' _
    have ht0 : t' ≠ 0 := ht'
    simp [φ, bgBenchmarkPhi, ht0, T]
  have hF_sub_comp :
      fdIntegralApproxFromVxx vxx h h 0 k - intervalIntegral.compositeTrapezoidal φ 0 T k =
        h * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
          ((1 / (k' : ℝ) ^ 2) *
            ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
              Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                vxx ((-l' : ℤ) * h) (((k - k' : ℤ) : ℝ) * h) -
            φ ((k' : ℝ) * h)) := by
    rw [fdIntegralApproxFromVxx_def, hcomp_t, hφ_T0]
    have hφ0 : φ 0 = (Real.pi / 2) * vxx 0 T := by simp [φ, bgBenchmarkPhi, vxx]
    simp only [zero_div, add_zero, Int.cast_zero, zero_mul, zero_sub] at hφ0 ⊢
    rw [hφ0, show (k : ℝ) * h = T from rfl, Finset.sum_sub_distrib, mul_sub]
    ring
  have hslice_sum_ge :
      (2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * ((k - 1 : ℕ) : ℝ) * h) * (7 / 24) ≤
        ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
          ((1 / (k' : ℝ) ^ 2) *
            ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
              Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                vxx ((-l' : ℤ) * h) (((k - k' : ℤ) : ℝ) * h) -
            φ ((k' : ℝ) * h)) := by
    have hnn : ∀ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
        0 ≤ (1 / (k' : ℝ) ^ 2) *
          ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
              vxx ((-l' : ℤ) * h) (((k - k' : ℤ) : ℝ) * h) -
          φ ((k' : ℝ) * h) := fun k' hk' ↦ by
      have hk'_le : k' ≤ k := by rw [Finset.mem_Icc] at hk'; omega
      have hsin_nn : 0 ≤ Real.sin (ω₀ * ((k - k' : ℕ) : ℝ) * h) := by
        refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
        have hle : ((k - k' : ℕ) : ℝ) * h ≤ T := by
          dsimp [T]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k k') hh.le
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hprod : ω₀ * (((k - k' : ℕ) : ℝ) * h) ≤ 1.1377 * (1 / 16) :=
          mul_le_mul hω_bd.2.le (hle.trans kh_le) (by positivity) (by norm_num)
        linarith
      have hpos : 0 ≤ (2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * ((k - k' : ℕ) : ℝ) * h) *
          (7 / (24 * ((k' : ℝ) * Real.sqrt (k' : ℝ)))) := by positivity
      exact hpos.trans (bgBenchmark_slice_defect_ge hω_pos hω_bd.2 hh kh_le hk')
    have h1_mem : 1 ∈ Finset.Icc (1 : ℕ) (k - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h1 := Finset.single_le_sum hnn h1_mem
    have h1_ge := bgBenchmark_slice_defect_ge hω_pos hω_bd.2 hh kh_le h1_mem
    simp only [Nat.cast_one, Real.sqrt_one, mul_one] at h1_ge
    exact h1_ge.trans (by simpa using h1)
  have hsin_k1 : (1 / Real.pi) * ω₀ * T ≤ Real.sin (ω₀ * ((k - 1 : ℕ) : ℝ) * h) := by
    have harg_nn : 0 ≤ ω₀ * ((k - 1 : ℕ) : ℝ) * h := by positivity
    have harg_le : ω₀ * ((k - 1 : ℕ) : ℝ) * h ≤ Real.pi / 2 := by
      have hle : ((k - 1 : ℕ) : ℝ) * h ≤ T := by
        dsimp [T]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) hh.le
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hprod : ω₀ * (((k - 1 : ℕ) : ℝ) * h) ≤ 1.1377 * (1 / 16) :=
        mul_le_mul hω_bd.2.le (hle.trans kh_le) (by positivity) (by norm_num)
      linarith
    have hmul := Real.mul_le_sin harg_nn harg_le
    have hk1_ge : T / 2 ≤ ((k - 1 : ℕ) : ℝ) * h := by
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      dsimp [T]; nlinarith
    calc (1 / Real.pi) * ω₀ * T
        = (2 / Real.pi) * (ω₀ * (T / 2)) := by ring
      _ ≤ (2 / Real.pi) * (ω₀ * (((k - 1 : ℕ) : ℝ) * h)) := by gcongr
      _ = (2 / Real.pi) * (ω₀ * ((k - 1 : ℕ) : ℝ) * h) := by ring
      _ ≤ Real.sin (ω₀ * ((k - 1 : ℕ) : ℝ) * h) := hmul
  have hmain_pos :
      (7 * D₀ * 4 ^ 2 / (24 * Real.pi ^ 2)) * T * h ≤
        (1 / (2 * Real.pi)) * D₀ *
          (fdIntegralApproxFromVxx vxx h h 0 k -
            intervalIntegral.compositeTrapezoidal φ 0 T k) := by
    rw [hF_sub_comp]
    have hlow1 :
        (2 * 4 ^ 2 / ω₀) * ((1 / Real.pi) * ω₀ * T) * (7 / 24) ≤
          ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
            ((1 / (k' : ℝ) ^ 2) *
              ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
                Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                  vxx ((-l' : ℤ) * h) (((k - k' : ℤ) : ℝ) * h) -
              φ ((k' : ℝ) * h)) := by
      calc (2 * 4 ^ 2 / ω₀) * ((1 / Real.pi) * ω₀ * T) * (7 / 24)
          ≤ (2 * 4 ^ 2 / ω₀) * Real.sin (ω₀ * ((k - 1 : ℕ) : ℝ) * h) * (7 / 24) := by gcongr
        _ ≤ _ := hslice_sum_ge
    have hlow2 :
        (7 * 4 ^ 2 / (12 * Real.pi)) * T * h ≤
          h * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
            ((1 / (k' : ℝ) ^ 2) *
              ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
                Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                  vxx ((-l' : ℤ) * h) (((k - k' : ℤ) : ℝ) * h) -
              φ ((k' : ℝ) * h)) := by
      have heq : h * ((2 * 4 ^ 2 / ω₀) * ((1 / Real.pi) * ω₀ * T) * (7 / 24)) =
          (7 * 4 ^ 2 / (12 * Real.pi)) * T * h := by
        field_simp [hω_pos.ne']; ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hlow1 hh.le
    calc (7 * D₀ * 4 ^ 2 / (24 * Real.pi ^ 2)) * T * h
        = (1 / (2 * Real.pi)) * D₀ * ((7 * 4 ^ 2 / (12 * Real.pi)) * T * h) := by ring
      _ ≤ (1 / (2 * Real.pi)) * D₀ *
            (h * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
              ((1 / (k' : ℝ) ^ 2) *
                ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
                  Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                    vxx ((-l' : ℤ) * h) (((k - k' : ℤ) : ℝ) * h) -
                φ ((k' : ℝ) * h))) := by gcongr
  have hcomb_eq :
      deriv (fun s ↦ deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) s) ((k : ℝ) * h) -
          centralDiffTT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) ((k : ℝ) * h) +
        fdCoeffA ⊤ (fun _ _ ↦ D₀) h h 0 k *
          (deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) ((k : ℝ) * h) -
            centralDiffT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) ((k : ℝ) * h)) -
        1 / (2 * Real.pi) * D₀ *
          (nondimLightConeOpReal (bgBenchmarkV ω₀) ((0 : ℤ) * h) ((k : ℝ) * h) -
            fdIntegralApprox (bgBenchmarkV ω₀) h h 0 k) =
      (1 / (2 * Real.pi)) * D₀ *
          (fdIntegralApproxFromVxx vxx h h 0 k -
            intervalIntegral.compositeTrapezoidal φ 0 T k) +
        fdCoeffA ⊤ (fun _ _ ↦ D₀) h h 0 k *
          (deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) ((k : ℝ) * h) -
            centralDiffT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) ((k : ℝ) * h)) +
        (deriv (fun s ↦ deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) s) ((k : ℝ) * h) -
          centralDiffTT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) ((k : ℝ) * h)) -
        ((1 / (2 * Real.pi)) * D₀ *
          ((∫ t' in (0 : ℝ)..T, φ t') - intervalIntegral.compositeTrapezoidal φ 0 T k)) +
        (1 / (2 * Real.pi)) * D₀ *
          (fdIntegralApprox (bgBenchmarkV ω₀) h h 0 k -
            fdIntegralApproxFromVxx vxx h h 0 k) := by
    rw [hPhi_eq]
    ring
  rw [hcomb_eq]
  have hmain_num : (31 / 100 : ℝ) * T * h ≤
      (7 * D₀ * 4 ^ 2 / (24 * Real.pi ^ 2)) * T * h := by
    have hcoeff : (31 / 100 : ℝ) ≤ 7 * D₀ * 4 ^ 2 / (24 * Real.pi ^ 2) := by
      rw [le_div_iff₀ (by positivity : 0 < 24 * Real.pi ^ 2)]
      have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := by
        rw [sq, sq]; exact mul_self_lt_mul_self Real.pi_pos.le Real.pi_lt_d2
      dsimp [D₀]
      linarith
    have hnn : 0 ≤ T * h := by positivity
    nlinarith
  have h_err_tot :
      |(deriv (fun s ↦ deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) s) ((k : ℝ) * h) -
            centralDiffTT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) ((k : ℝ) * h))| +
          |(1 / (2 * Real.pi)) * D₀ *
            ((∫ t' in (0 : ℝ)..T, φ t') - intervalIntegral.compositeTrapezoidal φ 0 T k)| +
          |(1 / (2 * Real.pi)) * D₀ *
            (fdIntegralApprox (bgBenchmarkV ω₀) h h 0 k -
              fdIntegralApproxFromVxx vxx h h 0 k)| ≤
        (1 / 10 : ℝ) * T * h := by
    have hD_pi : (1 / (2 * Real.pi)) * D₀ ≤ 12 / 100 := by
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      dsimp [D₀]
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    have e1 := bgBenchmark_tt_bound hω_pos hω_bd.2 hk2 hh kh_le
    have e2 : |(1 / (2 * Real.pi)) * D₀ *
        ((∫ t' in (0 : ℝ)..T, φ t') - intervalIntegral.compositeTrapezoidal φ 0 T k)| ≤
        (12 / 100) * (16 * T * h ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / (2 * Real.pi)) * D₀)]
      exact mul_le_mul hD_pi (bgBenchmark_trap_phi_bound hω_bd.1 hω_bd.2 hk2 hh kh_le)
        (abs_nonneg _) (by positivity)
    have e3 : |(1 / (2 * Real.pi)) * D₀ *
        (fdIntegralApprox (bgBenchmarkV ω₀) h h 0 k -
          fdIntegralApproxFromVxx vxx h h 0 k)| ≤
        (12 / 100) * (8 * T * h ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / (2 * Real.pi)) * D₀), abs_sub_comm]
      exact mul_le_mul hD_pi (bgBenchmark_rep_bound hω_pos hk2 hh kh_le)
        (abs_nonneg _) (by positivity)
    have hh_le : h ≤ 1 / 32 := by
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      nlinarith
    have hsum3 : (3 / 10 : ℝ) * T * h ^ 2 + (12 / 100) * (16 * T * h ^ 2) +
        (12 / 100) * (8 * T * h ^ 2) ≤ (1 / 10 : ℝ) * T * h := by
      have h1 : (3 / 10 : ℝ) * h + (12 / 100) * (16 * h) + (12 / 100) * (8 * h) ≤ 1 / 10 := by
        linarith [hh_le]
      have hnn : 0 ≤ T * h := by positivity
      calc (3 / 10 : ℝ) * T * h ^ 2 + (12 / 100) * (16 * T * h ^ 2) + (12 / 100) * (8 * T * h ^ 2)
          = ((3 / 10 : ℝ) * h + (12 / 100) * (16 * h) + (12 / 100) * (8 * h)) * (T * h) := by ring
        _ ≤ (1 / 10 : ℝ) * (T * h) := mul_le_mul_of_nonneg_right h1 hnn
        _ = (1 / 10 : ℝ) * T * h := by ring
    linarith
  have hge_pos :
      (1 / 10 : ℝ) * T * h ≤
        (1 / (2 * Real.pi)) * D₀ *
            (fdIntegralApproxFromVxx vxx h h 0 k -
              intervalIntegral.compositeTrapezoidal φ 0 T k) +
          fdCoeffA ⊤ (fun _ _ ↦ D₀) h h 0 k *
            (deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) ((k : ℝ) * h) -
              centralDiffT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) ((k : ℝ) * h)) +
          (deriv (fun s ↦ deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) s) ((k : ℝ) * h) -
            centralDiffTT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) ((k : ℝ) * h)) -
          ((1 / (2 * Real.pi)) * D₀ *
            ((∫ t' in (0 : ℝ)..T, φ t') - intervalIntegral.compositeTrapezoidal φ 0 T k)) +
          (1 / (2 * Real.pi)) * D₀ *
            (fdIntegralApprox (bgBenchmarkV ω₀) h h 0 k -
              fdIntegralApproxFromVxx vxx h h 0 k) := by
    have hA' := bgBenchmark_A_term_nonneg (D₀ := D₀) (by norm_num) hω_pos hω_bd.2 hh kh_le
    have h1 := neg_le_abs
      (deriv (fun s ↦ deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) s) ((k : ℝ) * h) -
        centralDiffTT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) ((k : ℝ) * h))
    have h2 := le_abs_self ((1 / (2 * Real.pi)) * D₀ *
      ((∫ t' in (0 : ℝ)..T, φ t') - intervalIntegral.compositeTrapezoidal φ 0 T k))
    have h3 := neg_le_abs ((1 / (2 * Real.pi)) * D₀ *
      (fdIntegralApprox (bgBenchmarkV ω₀) h h 0 k -
        fdIntegralApproxFromVxx vxx h h 0 k))
    have hmargin : (1 / 10 : ℝ) * T * h ≤ (31 / 100 : ℝ) * T * h - (1 / 10 : ℝ) * T * h := by
      nlinarith [hT_pos, hh]
    have hmain_comb : (31 / 100 : ℝ) * T * h ≤
        (1 / (2 * Real.pi)) * D₀ *
            (fdIntegralApproxFromVxx vxx h h 0 k -
              intervalIntegral.compositeTrapezoidal φ 0 T k) +
          fdCoeffA ⊤ (fun _ _ ↦ D₀) h h 0 k *
            (deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) ((k : ℝ) * h) -
              centralDiffT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) ((k : ℝ) * h)) := by
      simpa only [add_zero] using add_le_add (hmain_num.trans hmain_pos) hA'
    have herr_comb :
        -(|deriv (fun s ↦ deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) s) ((k : ℝ) * h) -
              centralDiffTT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) ((k : ℝ) * h)| +
            |(1 / (2 * Real.pi)) * D₀ *
              ((∫ t' in (0 : ℝ)..T, φ t') - intervalIntegral.compositeTrapezoidal φ 0 T k)| +
            |(1 / (2 * Real.pi)) * D₀ *
              (fdIntegralApprox (bgBenchmarkV ω₀) h h 0 k -
                fdIntegralApproxFromVxx vxx h h 0 k)|) ≤
          (deriv (fun s ↦ deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) s) ((k : ℝ) * h) -
              centralDiffTT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) ((k : ℝ) * h)) -
            ((1 / (2 * Real.pi)) * D₀ *
              ((∫ t' in (0 : ℝ)..T, φ t') - intervalIntegral.compositeTrapezoidal φ 0 T k)) +
            (1 / (2 * Real.pi)) * D₀ *
              (fdIntegralApprox (bgBenchmarkV ω₀) h h 0 k -
                fdIntegralApproxFromVxx vxx h h 0 k) := by
      convert add_le_add (add_le_add (neg_le.mp h1) (neg_le_neg h2)) (neg_le.mp h3) using 1
      ring
    calc (1 / 10 : ℝ) * T * h
        ≤ (31 / 100 : ℝ) * T * h - (1 / 10 : ℝ) * T * h := hmargin
      _ ≤ (31 / 100 : ℝ) * T * h +
            (-(|deriv (fun s ↦ deriv (fun u ↦ bgBenchmarkV ω₀ ((0 : ℤ) * h) u) s) ((k : ℝ) * h) -
                  centralDiffTT (bgBenchmarkV ω₀) h ((0 : ℤ) * h) ((k : ℝ) * h)| +
                |(1 / (2 * Real.pi)) * D₀ *
                  ((∫ t' in (0 : ℝ)..T, φ t') - intervalIntegral.compositeTrapezoidal φ 0 T k)| +
                |(1 / (2 * Real.pi)) * D₀ *
                  (fdIntegralApprox (bgBenchmarkV ω₀) h h 0 k -
                    fdIntegralApproxFromVxx vxx h h 0 k)|)) := by
          rw [sub_eq_add_neg]
          exact add_le_add le_rfl (neg_le_neg h_err_tot)
      _ ≤ _ := by
          convert add_le_add hmain_comb herr_comb using 1
          ring
  exact hge_pos.trans (le_abs_self _)

end Papers.arxiv_2506_11390

end
