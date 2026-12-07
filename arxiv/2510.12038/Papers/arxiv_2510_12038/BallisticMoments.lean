module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12038.BallisticOscillatory

import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Konno Density Moment Identities and Weierstrass Continuous-Test Upgrade

This file folds the stationary-phase `[-π, π]` moment limits onto the Konno density `konnoDensity`,
proving `m`-th moment convergence for the `0`, `1`, and cross `B`-branch weights, and upgrades
moment convergence on `[-1, 1]` with uniform `ℓ¹` mass control to arbitrary continuous test
functions `g : ℝ → ℝ` via Weierstrass polynomial approximation, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.12038».integral_neg_pi_pi_dispDeriv`: exact folding identity
  `(1 / (2 π)) ∫_{-π}^π g (dispDeriv θ k) dk = ∫ y, g y * konnoDensity θ y`.
* `Papers.«arxiv-2510.12038».tendsto_moment_B0`,
  `Papers.«arxiv-2510.12038».tendsto_moment_B1`,
  `Papers.«arxiv-2510.12038».tendsto_moment_Bcross`: `m`-th moment convergence for the three
  basis-started quadratic and cross `B`-branch weights.
* `Papers.«arxiv-2510.12038».tendsto_continuous_of_tendsto_moments`: Weierstrass polynomial
  approximation upgrade from moments to all continuous test functions `g : ℝ → ℝ`.

## Source correspondence

Supports the stationary-phase / Appendix Fourier proof of Section 3.3.2 Lemma 3.6
(`Section3.tex`, lines 270–294) of `arXiv:2510.12038v2`.
-/

public section

open scoped NNReal ENNReal ComplexConjugate Matrix
open MeasureTheory Filter Topology Polynomial

namespace Papers.arxiv_2510_12038

private lemma integral_finset_sum_ba {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x : ℝ, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  have hint : ∀ (t : Finset ι), (∀ i ∈ t, Integrable (f i) volume) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) volume := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact integrable_zero ℝ ℝ volume
    | @insert i t hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (ht i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : Integrable (f i) volume := hf i (Finset.mem_insert_self i s)
    have hfs : Integrable (fun x ↦ ∑ j ∈ s, f j x) volume :=
      hint s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add hfi hfs, ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma tendsto_finset_sum_ba {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {L : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-! ### Folding `[-π, π]` onto Konno density integrals -/

/-- Exact folding identity for all `cos θ ≠ 0, sin θ ≠ 0`:
`(1 / (2π)) ∫_{-π}^π g (dispDeriv θ k) dk = ∫ a, g a * konnoDensity θ a`. -/
theorem integral_neg_pi_pi_dispDeriv {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (1 / (2 * Real.pi)) * ∫ k in (-Real.pi)..Real.pi, g (dispDeriv θ k) =
      ∫ y : ℝ, g y * konnoDensity θ y := by
  have hfold_slope :
      (1 / (2 * Real.pi)) * ∫ k in (-Real.pi)..Real.pi, g (dispersionSlope θ k) =
        ∫ y : ℝ, g y * konnoDensity θ y := by
    have hcont : Continuous (fun k ↦ g (dispersionSlope θ k)) := by
      have hsl_eq : dispersionSlope θ = fun k ↦ Real.sin k * |Real.cos θ| / dispDen θ k :=
        funext fun k ↦ by rw [dispersionSlope_def, dispDen_def]
      have hsl : Continuous (dispersionSlope θ) := by
        rw [hsl_eq]
        exact (by fun_prop : Continuous fun k ↦ Real.sin k * |Real.cos θ|).div
          (contDiff_dispDen hsin).continuous (fun k ↦ (dispDen_pos hsin k).ne')
      exact hg.comp hsl
    have hsplit : ∫ k in (-Real.pi)..Real.pi, g (dispersionSlope θ k) =
        (∫ k in (-Real.pi)..(-(Real.pi / 2)), g (dispersionSlope θ k)) +
        (∫ k in (-(Real.pi / 2))..(Real.pi / 2), g (dispersionSlope θ k)) +
        (∫ k in (Real.pi / 2)..Real.pi, g (dispersionSlope θ k)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hright : ∫ k in (Real.pi / 2)..Real.pi, g (dispersionSlope θ k) =
        ∫ t in (0 : ℝ)..(Real.pi / 2), g (dispersionSlope θ t) := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun k ↦ g (dispersionSlope θ k)) Real.pi
        (a := (0 : ℝ)) (b := Real.pi / 2)
      simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      congr 1; simp [dispersionSlope_def, Real.sin_pi_sub, Real.cos_pi_sub]
    have hleft : ∫ k in (-Real.pi)..(-(Real.pi / 2)), g (dispersionSlope θ k) =
        ∫ t in (-(Real.pi / 2))..(0 : ℝ), g (dispersionSlope θ t) := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun k ↦ g (dispersionSlope θ k))
        (-Real.pi) (a := -(Real.pi / 2)) (b := (0 : ℝ))
      simp only [sub_zero, show -Real.pi - -(Real.pi / 2) = -(Real.pi / 2) by ring] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      congr 1
      have hs : Real.sin (-Real.pi - t) = Real.sin t := by
        rw [show -Real.pi - t = -(t + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg]
      have hc : Real.cos (-Real.pi - t) = -Real.cos t := by
        rw [show -Real.pi - t = -(t + Real.pi) by ring, Real.cos_neg, Real.cos_add_pi]
      simp [dispersionSlope_def, hs, hc]
    have houter : (∫ k in (-Real.pi)..(-(Real.pi / 2)), g (dispersionSlope θ k)) +
        (∫ k in (Real.pi / 2)..Real.pi, g (dispersionSlope θ k)) =
        ∫ t in (-(Real.pi / 2))..(Real.pi / 2), g (dispersionSlope θ t) := by
      rw [hleft, hright]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    rw [hsplit, show (∫ k in (-Real.pi)..(-(Real.pi / 2)), g (dispersionSlope θ k)) +
          (∫ k in (-(Real.pi / 2))..(Real.pi / 2), g (dispersionSlope θ k)) +
          (∫ k in (Real.pi / 2)..Real.pi, g (dispersionSlope θ k)) =
        2 * ∫ k in (-(Real.pi / 2))..(Real.pi / 2), g (dispersionSlope θ k) by linarith [houter]]
    rw [integral_konnoDensity_mul_continuousOn hcos hsin hg.continuousOn]
    ring
  rcases lt_or_gt_of_ne hcos with hneg | hpos
  · have heq : ∀ k : ℝ, dispDeriv θ k = dispersionSlope θ (-k) := fun k ↦ by
      simp only [dispDeriv_def, dispDen_def, dispersionSlope_def, abs_of_neg hneg, Real.sin_neg,
        Real.cos_neg]
      ring
    simp_rw [heq]
    have hcomp := intervalIntegral.integral_comp_neg (fun k ↦ g (dispersionSlope θ k))
      (a := -Real.pi) (b := Real.pi)
    simp only [neg_neg] at hcomp
    rw [hcomp, hfold_slope]
  · have heq : ∀ k : ℝ, dispDeriv θ k = dispersionSlope θ k := fun k ↦ by
      simp only [dispDeriv_def, dispDen_def, dispersionSlope_def, abs_of_pos hpos]
    simp_rw [heq]
    exact hfold_slope

/-- Moment convergence for `e^{2 n θ} |∑ j, spectralIntegralB θ n 0 x j|^2`. -/
theorem tendsto_moment_B0 {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) (m : ℕ) :
    Tendsto (fun n : ℕ ↦
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (((x : ℝ) / (n : ℝ)) ^ m : ℂ) *
          (((1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 1) n (x, 1)‖ ^ 2 : ℝ) : ℂ))
      atTop
      (𝓝 ((((1 / 8 : ℝ) * ∫ y : ℝ, y ^ m * ((1 + y) ^ 2 * konnoDensity θ y) : ℝ) : ℂ))) := by
  have hbase := (tendsto_moment_rotQuantumWalk hcos hsin 1 1 m).const_mul (1 / 4 : ℂ)
  have hlhs : ∀ n : ℕ,
      (1 / 4 : ℂ) * ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (((x : ℝ) / (n : ℝ)) ^ m : ℂ) *
          (rotQuantumWalk θ (basisVec 0 1) n (x, 1) *
            conj (rotQuantumWalk θ (basisVec 0 1) n (x, 1))) =
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (((x : ℝ) / (n : ℝ)) ^ m : ℂ) *
          (((1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 1) n (x, 1)‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hrhs :
      (1 / 4 : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
        ∫ k in (-Real.pi)..Real.pi,
          (((dispDeriv θ k : ℂ) ^ m) *
              (walkProj θ 1 k 0 (fin2OfUnitsInt 1) *
                conj (walkProj θ 1 k 0 (fin2OfUnitsInt 1))) +
            ((-dispDeriv θ k : ℂ) ^ m) *
              (walkProj θ (-1) k 0 (fin2OfUnitsInt 1) *
                conj (walkProj θ (-1) k 0 (fin2OfUnitsInt 1))))) =
      (((1 / 8 : ℝ) * ∫ y : ℝ, y ^ m * ((1 + y) ^ 2 * konnoDensity θ y) : ℝ) : ℂ) := by
    have hq_p : ∀ k : ℝ, walkProj θ 1 k 0 0 = ((((1 + dispDeriv θ k) / 2 : ℝ)) : ℂ) := fun k ↦ by
      rw [walkProj_zero_zero]; push_cast; ring
    have hq_m : ∀ k : ℝ, walkProj θ (-1) k 0 0 = ((((1 - dispDeriv θ k) / 2 : ℝ)) : ℂ) := fun k ↦ by
      rw [walkProj_zero_zero]; push_cast; ring
    simp only [fin2OfUnitsInt_one, hq_p, hq_m, Complex.conj_ofReal]
    have hcont_p : Continuous (fun k : ℝ ↦
        ((dispDeriv θ k : ℂ) ^ m * (((1 + dispDeriv θ k) / 2 : ℝ) : ℂ) *
          (((1 + dispDeriv θ k) / 2 : ℝ) : ℂ))) := by
      have hc := (contDiff_dispDeriv hsin).continuous; fun_prop
    have hcont_m : Continuous (fun k : ℝ ↦
        ((-dispDeriv θ k : ℂ) ^ m * (((1 - dispDeriv θ k) / 2 : ℝ) : ℂ) *
          (((1 - dispDeriv θ k) / 2 : ℝ) : ℂ))) := by
      have hc := (contDiff_dispDeriv hsin).continuous; fun_prop
    have hmul_assoc : ∀ k : ℝ,
        ((dispDeriv θ k : ℂ) ^ m) * ((((1 + dispDeriv θ k) / 2 : ℝ) : ℂ) *
          (((1 + dispDeriv θ k) / 2 : ℝ) : ℂ)) +
        ((-dispDeriv θ k : ℂ) ^ m) * ((((1 - dispDeriv θ k) / 2 : ℝ) : ℂ) *
          (((1 - dispDeriv θ k) / 2 : ℝ) : ℂ)) =
        ((dispDeriv θ k : ℂ) ^ m * (((1 + dispDeriv θ k) / 2 : ℝ) : ℂ) *
          (((1 + dispDeriv θ k) / 2 : ℝ) : ℂ)) +
        ((-dispDeriv θ k : ℂ) ^ m * (((1 - dispDeriv θ k) / 2 : ℝ) : ℂ) *
          (((1 - dispDeriv θ k) / 2 : ℝ) : ℂ)) := fun _ ↦ by ring
    simp_rw [hmul_assoc]
    rw [intervalIntegral.integral_add
      (hcont_p.intervalIntegrable _ _) (hcont_m.intervalIntegrable _ _)]
    have hneg_eq :
        ∫ k in (-Real.pi)..Real.pi,
          ((-dispDeriv θ k : ℂ) ^ m * (((1 - dispDeriv θ k) / 2 : ℝ) : ℂ) *
            (((1 - dispDeriv θ k) / 2 : ℝ) : ℂ)) =
        ∫ k in (-Real.pi)..Real.pi,
          ((dispDeriv θ k : ℂ) ^ m * (((1 + dispDeriv θ k) / 2 : ℝ) : ℂ) *
            (((1 + dispDeriv θ k) / 2 : ℝ) : ℂ)) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun k ↦ ((-dispDeriv θ k : ℂ) ^ m * (((1 - dispDeriv θ k) / 2 : ℝ) : ℂ) *
          (((1 - dispDeriv θ k) / 2 : ℝ) : ℂ))) (a := -Real.pi) (b := Real.pi)
      simp only [neg_neg] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun k _ ↦ ?_
      simp only [dispDeriv_neg, sub_neg_eq_add, Complex.ofReal_neg, neg_neg]
    rw [hneg_eq, ← two_mul]
    have hreal_int :
        ∫ k in (-Real.pi)..Real.pi,
          ((dispDeriv θ k : ℂ) ^ m * (((1 + dispDeriv θ k) / 2 : ℝ) : ℂ) *
            (((1 + dispDeriv θ k) / 2 : ℝ) : ℂ)) =
        (((1 / 4 : ℝ) * ∫ k in (-Real.pi)..Real.pi,
            dispDeriv θ k ^ m * (1 + dispDeriv θ k) ^ 2 : ℝ) : ℂ) := by
      have hcast : ∀ k : ℝ,
          ((dispDeriv θ k : ℂ) ^ m * (((1 + dispDeriv θ k) / 2 : ℝ) : ℂ) *
            (((1 + dispDeriv θ k) / 2 : ℝ) : ℂ)) =
          (((1 / 4 : ℝ) * (dispDeriv θ k ^ m * (1 + dispDeriv θ k) ^ 2) : ℝ) : ℂ) := fun k ↦ by
        push_cast; ring
      simp_rw [hcast, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
    rw [hreal_int]
    have hfold := integral_neg_pi_pi_dispDeriv hcos hsin
      (g := fun y : ℝ ↦ y ^ m * (1 + y) ^ 2) (by fun_prop)
    have hfold_c : ((1 / (2 * Real.pi)) *
        ∫ k in (-Real.pi)..Real.pi, dispDeriv θ k ^ m * (1 + dispDeriv θ k) ^ 2 : ℝ) =
        ∫ y : ℝ, y ^ m * ((1 + y) ^ 2 * konnoDensity θ y) := by
      simpa [mul_assoc] using hfold
    calc
      (1 / 4 : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
          (2 * ((((1 / 4 : ℝ) * ∫ k in (-Real.pi)..Real.pi,
            dispDeriv θ k ^ m * (1 + dispDeriv θ k) ^ 2 : ℝ) : ℂ))))
        = (((1 / 8 : ℝ) * ((1 / (2 * Real.pi)) *
            ∫ k in (-Real.pi)..Real.pi,
              dispDeriv θ k ^ m * (1 + dispDeriv θ k) ^ 2) : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by rw [hfold_c]
  simpa only [hlhs, hrhs] using hbase

/-- Moment convergence for `e^{2 n θ} |∑ j, spectralIntegralB θ n 1 x j|^2`. -/
theorem tendsto_moment_B1 {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) (m : ℕ) :
    Tendsto (fun n : ℕ ↦
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (((x : ℝ) / (n : ℝ)) ^ m : ℂ) *
          (((1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)‖ ^ 2 : ℝ) : ℂ))
      atTop
      (𝓝 ((((1 / 8 : ℝ) * ∫ y : ℝ, y ^ m * ((1 - y ^ 2) * konnoDensity θ y) : ℝ) : ℂ))) := by
  have hbase := (tendsto_moment_rotQuantumWalk hcos hsin (-1) (-1) m).const_mul (1 / 4 : ℂ)
  have hlhs : ∀ n : ℕ,
      (1 / 4 : ℂ) * ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (((x : ℝ) / (n : ℝ)) ^ m : ℂ) *
          (rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1) *
            conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1))) =
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (((x : ℝ) / (n : ℝ)) ^ m : ℂ) *
          (((1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have h1_sub : ∀ k : ℝ, Real.sin θ ^ 2 / dispDen θ k ^ 2 = 1 - dispDeriv θ k ^ 2 := fun k ↦ by
    have hpos : 0 < 1 - Real.cos k ^ 2 * Real.cos θ ^ 2 := by
      have hp := sq_pos_of_pos (dispDen_pos hsin k)
      rwa [dispDen_sq hsin k] at hp
    rw [dispDeriv_def, div_pow, mul_pow, dispDen_sq hsin k, one_sub_div hpos.ne']
    congr 1
    nlinarith [Real.cos_sq_add_sin_sq k, Real.cos_sq_add_sin_sq θ]
  have hq_sq : ∀ (σ : ℝ) (hσ : σ ^ 2 = 1) (k : ℝ),
      walkProj θ σ k 0 1 * conj (walkProj θ σ k 0 1) =
        (((1 / 4 : ℝ) * (1 - dispDeriv θ k ^ 2) : ℝ) : ℂ) := fun σ hσ k ↦ by
    have hexp : Complex.exp (Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hconj_e : conj (Complex.exp (Complex.I * (k : ℂ))) =
        Complex.exp (-Complex.I * (k : ℂ)) := by
      rw [← Complex.exp_conj]; simp
    simp only [walkProj_zero_one, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
      hconj_e]
    have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    have h1c : (Real.sin θ : ℂ) ^ 2 / (dispDen θ k : ℂ) ^ 2 =
        ((1 - dispDeriv θ k ^ 2 : ℝ) : ℂ) := by exact_mod_cast h1_sub k
    calc
      1 / 2 * ((σ : ℂ) * (1 / (dispDen θ k : ℂ) *
            (Complex.exp (Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)))) *
          ((1 / (2 : ℂ)) * ((σ : ℂ) * (1 / (dispDen θ k : ℂ) *
            (Complex.exp (-Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)))))
        = (1 / 4 : ℂ) * ((σ : ℂ) ^ 2) *
            (Complex.exp (Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ))) *
            ((Real.sin θ : ℂ) ^ 2 / (dispDen θ k : ℂ) ^ 2) := by ring
      _ = (1 / 4 : ℂ) * ((1 - dispDeriv θ k ^ 2 : ℝ) : ℂ) := by
            rw [hσc, hexp, h1c]; ring
      _ = _ := by push_cast; ring
  have hrhs :
      (1 / 4 : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
        ∫ k in (-Real.pi)..Real.pi,
          (((dispDeriv θ k : ℂ) ^ m) *
              (walkProj θ 1 k 0 (fin2OfUnitsInt (-1)) *
                conj (walkProj θ 1 k 0 (fin2OfUnitsInt (-1)))) +
            ((-dispDeriv θ k : ℂ) ^ m) *
              (walkProj θ (-1) k 0 (fin2OfUnitsInt (-1)) *
                conj (walkProj θ (-1) k 0 (fin2OfUnitsInt (-1)))))) =
      (((1 / 8 : ℝ) * ∫ y : ℝ, y ^ m * ((1 - y ^ 2) * konnoDensity θ y) : ℝ) : ℂ) := by
    simp only [fin2OfUnitsInt_neg_one, hq_sq 1 (by norm_num), hq_sq (-1) (by norm_num)]
    have hcont_p : Continuous (fun k : ℝ ↦
        (dispDeriv θ k : ℂ) ^ m * (((1 / 4 : ℝ) * (1 - dispDeriv θ k ^ 2) : ℝ) : ℂ)) := by
      have hc := (contDiff_dispDeriv hsin).continuous; fun_prop
    have hcont_m : Continuous (fun k : ℝ ↦
        (-dispDeriv θ k : ℂ) ^ m * (((1 / 4 : ℝ) * (1 - dispDeriv θ k ^ 2) : ℝ) : ℂ)) := by
      have hc := (contDiff_dispDeriv hsin).continuous; fun_prop
    rw [intervalIntegral.integral_add
      (hcont_p.intervalIntegrable _ _) (hcont_m.intervalIntegrable _ _)]
    have hneg_eq :
        ∫ k in (-Real.pi)..Real.pi,
          (-dispDeriv θ k : ℂ) ^ m * (((1 / 4 : ℝ) * (1 - dispDeriv θ k ^ 2) : ℝ) : ℂ) =
        ∫ k in (-Real.pi)..Real.pi,
          (dispDeriv θ k : ℂ) ^ m * (((1 / 4 : ℝ) * (1 - dispDeriv θ k ^ 2) : ℝ) : ℂ) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun k ↦ (-dispDeriv θ k : ℂ) ^ m * (((1 / 4 : ℝ) * (1 - dispDeriv θ k ^ 2) : ℝ) : ℂ))
        (a := -Real.pi) (b := Real.pi)
      simp only [neg_neg] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun k _ ↦ ?_
      simp only [dispDeriv_neg, neg_sq, Complex.ofReal_neg, neg_neg]
    rw [hneg_eq, ← two_mul]
    have hreal_int :
        ∫ k in (-Real.pi)..Real.pi,
          (dispDeriv θ k : ℂ) ^ m * (((1 / 4 : ℝ) * (1 - dispDeriv θ k ^ 2) : ℝ) : ℂ) =
        (((1 / 4 : ℝ) * ∫ k in (-Real.pi)..Real.pi,
            dispDeriv θ k ^ m * (1 - dispDeriv θ k ^ 2) : ℝ) : ℂ) := by
      have hcast : ∀ k : ℝ,
          (dispDeriv θ k : ℂ) ^ m * (((1 / 4 : ℝ) * (1 - dispDeriv θ k ^ 2) : ℝ) : ℂ) =
          (((1 / 4 : ℝ) * (dispDeriv θ k ^ m * (1 - dispDeriv θ k ^ 2)) : ℝ) : ℂ) := fun k ↦ by
        push_cast; ring
      simp_rw [hcast, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
    rw [hreal_int]
    have hfold := integral_neg_pi_pi_dispDeriv hcos hsin
      (g := fun y : ℝ ↦ y ^ m * (1 - y ^ 2)) (by fun_prop)
    have hfold_c : ((1 / (2 * Real.pi)) *
        ∫ k in (-Real.pi)..Real.pi, dispDeriv θ k ^ m * (1 - dispDeriv θ k ^ 2) : ℝ) =
        ∫ y : ℝ, y ^ m * ((1 - y ^ 2) * konnoDensity θ y) := by
      simpa [mul_assoc] using hfold
    calc
      (1 / 4 : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
          (2 * ((((1 / 4 : ℝ) * ∫ k in (-Real.pi)..Real.pi,
            dispDeriv θ k ^ m * (1 - dispDeriv θ k ^ 2) : ℝ) : ℂ))))
        = (((1 / 8 : ℝ) * ((1 / (2 * Real.pi)) *
            ∫ k in (-Real.pi)..Real.pi,
              dispDeriv θ k ^ m * (1 - dispDeriv θ k ^ 2)) : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by rw [hfold_c]
  simpa only [hlhs, hrhs] using hbase

/-- Moment convergence for `e^{2 n θ} (∑ B_0) * conj (∑ B_1)`. -/
theorem tendsto_moment_Bcross {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    (m : ℕ) :
    Tendsto (fun n : ℕ ↦
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (((x : ℝ) / (n : ℝ)) ^ m : ℂ) *
          ((Complex.I / 4 : ℂ) * (rotQuantumWalk θ (basisVec 0 1) n (x, 1) *
            conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)))))
      atTop
      (𝓝 ((((1 / 8 : ℝ) *
        ∫ y : ℝ, y ^ m * (y * (1 + y) * Real.tan θ * konnoDensity θ y) : ℝ) : ℂ))) := by
  have hbase := (tendsto_moment_rotQuantumWalk hcos hsin 1 (-1) m).const_mul (Complex.I / 4 : ℂ)
  have hlhs : ∀ n : ℕ,
      (Complex.I / 4 : ℂ) * ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (((x : ℝ) / (n : ℝ)) ^ m : ℂ) *
          (rotQuantumWalk θ (basisVec 0 1) n (x, 1) *
            conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1))) =
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (((x : ℝ) / (n : ℝ)) ^ m : ℂ) *
          ((Complex.I / 4 : ℂ) * (rotQuantumWalk θ (basisVec 0 1) n (x, 1) *
            conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)))) := fun n ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hI_exp : ∀ k : ℝ,
      Complex.I * conj (Complex.exp (Complex.I * (k : ℂ))) =
        Complex.I * (Real.cos k : ℂ) + (Real.sin k : ℂ) := fun k ↦ by
    rw [← Complex.exp_conj]
    have h1 : conj (Complex.I * (k : ℂ)) = ((-k : ℝ) : ℂ) * Complex.I := by simp [mul_comm]
    rw [h1, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, neg_mul]
    calc
      Complex.I * ((Real.cos k : ℂ) + -((Real.sin k : ℂ) * Complex.I))
        = Complex.I * (Real.cos k : ℂ) - Complex.I ^ 2 * (Real.sin k : ℂ) := by ring
      _ = Complex.I * (Real.cos k : ℂ) + (Real.sin k : ℂ) := by rw [Complex.I_sq]; ring
  have hqp : ∀ k : ℝ,
      Complex.I * (walkProj θ 1 k 0 0 * conj (walkProj θ 1 k 0 1)) =
        (1 / 4 : ℂ) * (1 + (dispDeriv θ k : ℂ)) * ((Real.sin θ : ℂ) / (dispDen θ k : ℂ)) *
          (Complex.I * (Real.cos k : ℂ) + (Real.sin k : ℂ)) := fun k ↦ by
    simp only [walkProj_zero_zero, walkProj_zero_one, Complex.ofReal_one, one_mul, map_mul,
      map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
    rw [← hI_exp k]; ring
  have hqm : ∀ k : ℝ,
      Complex.I * (walkProj θ (-1) k 0 0 * conj (walkProj θ (-1) k 0 1)) =
        -(1 / 4 : ℂ) * (1 - (dispDeriv θ k : ℂ)) * ((Real.sin θ : ℂ) / (dispDen θ k : ℂ)) *
          (Complex.I * (Real.cos k : ℂ) + (Real.sin k : ℂ)) := fun k ↦ by
    simp only [walkProj_zero_zero, walkProj_zero_one, Complex.ofReal_neg, Complex.ofReal_one,
      neg_mul, one_mul, map_mul, map_div₀, map_one, map_ofNat, map_neg, Complex.conj_ofReal]
    rw [← hI_exp k]; ring
  have hrhs :
      (Complex.I / 4 : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
        ∫ k in (-Real.pi)..Real.pi,
          (((dispDeriv θ k : ℂ) ^ m) *
              (walkProj θ 1 k 0 (fin2OfUnitsInt 1) *
                conj (walkProj θ 1 k 0 (fin2OfUnitsInt (-1)))) +
            ((-dispDeriv θ k : ℂ) ^ m) *
              (walkProj θ (-1) k 0 (fin2OfUnitsInt 1) *
                conj (walkProj θ (-1) k 0 (fin2OfUnitsInt (-1)))))) =
      (((1 / 8 : ℝ) *
        ∫ y : ℝ, y ^ m * (y * (1 + y) * Real.tan θ * konnoDensity θ y) : ℝ) : ℂ) := by
    simp only [fin2OfUnitsInt_one, fin2OfUnitsInt_neg_one]
    rw [show (Complex.I / 4 : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
          ∫ k in (-Real.pi)..Real.pi,
            (((dispDeriv θ k : ℂ) ^ m) *
                (walkProj θ 1 k 0 0 * conj (walkProj θ 1 k 0 1)) +
              ((-dispDeriv θ k : ℂ) ^ m) *
                (walkProj θ (-1) k 0 0 * conj (walkProj θ (-1) k 0 1)))) =
        (1 / 4 : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
          (Complex.I * ∫ k in (-Real.pi)..Real.pi,
            (((dispDeriv θ k : ℂ) ^ m) * (walkProj θ 1 k 0 0 * conj (walkProj θ 1 k 0 1)) +
              ((-dispDeriv θ k : ℂ) ^ m) * (walkProj θ (-1) k 0 0 * conj (walkProj θ (-1) k 0 1)))))
        by ring,
      ← intervalIntegral.integral_const_mul]
    have hpull : ∀ k : ℝ,
        Complex.I * (((dispDeriv θ k : ℂ) ^ m) * (walkProj θ 1 k 0 0 * conj (walkProj θ 1 k 0 1)) +
            ((-dispDeriv θ k : ℂ) ^ m) * (walkProj θ (-1) k 0 0 * conj (walkProj θ (-1) k 0 1))) =
        ((dispDeriv θ k : ℂ) ^ m *
            ((1 / 4 : ℂ) * (1 + (dispDeriv θ k : ℂ)) * ((Real.sin θ : ℂ) / (dispDen θ k : ℂ)) *
              (Complex.I * (Real.cos k : ℂ) + (Real.sin k : ℂ)))) +
        ((-dispDeriv θ k : ℂ) ^ m *
            (-(1 / 4 : ℂ) * (1 - (dispDeriv θ k : ℂ)) * ((Real.sin θ : ℂ) / (dispDen θ k : ℂ)) *
              (Complex.I * (Real.cos k : ℂ) + (Real.sin k : ℂ)))) := fun k ↦ by
      calc
        Complex.I * (((dispDeriv θ k : ℂ) ^ m) * (walkProj θ 1 k 0 0 * conj (walkProj θ 1 k 0 1)) +
            ((-dispDeriv θ k : ℂ) ^ m) * (walkProj θ (-1) k 0 0 * conj (walkProj θ (-1) k 0 1)))
          = ((dispDeriv θ k : ℂ) ^ m) *
              (Complex.I * (walkProj θ 1 k 0 0 * conj (walkProj θ 1 k 0 1))) +
            ((-dispDeriv θ k : ℂ) ^ m) *
              (Complex.I * (walkProj θ (-1) k 0 0 * conj (walkProj θ (-1) k 0 1))) := by ring
        _ = _ := by rw [hqp k, hqm k]
    simp_rw [hpull]
    have hcont_p : Continuous (fun k : ℝ ↦ (dispDeriv θ k : ℂ) ^ m *
        ((1 / 4 : ℂ) * (1 + (dispDeriv θ k : ℂ)) * ((Real.sin θ : ℂ) / (dispDen θ k : ℂ)) *
          (Complex.I * (Real.cos k : ℂ) + (Real.sin k : ℂ)))) := by
      have hc1 := (contDiff_dispDeriv hsin).continuous
      have hc2 := (contDiff_dispDen hsin).continuous
      have hne : ∀ k : ℝ, (dispDen θ k : ℂ) ≠ 0 :=
        fun k ↦ Complex.ofReal_ne_zero.mpr (dispDen_pos hsin k).ne'
      exact (((Complex.continuous_ofReal.comp hc1).pow m).mul
        ((((continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.comp hc1))).mul
          (continuous_const.div (Complex.continuous_ofReal.comp hc2) hne))).mul (by fun_prop)))
    have hcont_m : Continuous (fun k : ℝ ↦ (-dispDeriv θ k : ℂ) ^ m *
        (-(1 / 4 : ℂ) * (1 - (dispDeriv θ k : ℂ)) * ((Real.sin θ : ℂ) / (dispDen θ k : ℂ)) *
          (Complex.I * (Real.cos k : ℂ) + (Real.sin k : ℂ)))) := by
      have hc1 := (contDiff_dispDeriv hsin).continuous
      have hc2 := (contDiff_dispDen hsin).continuous
      have hne : ∀ k : ℝ, (dispDen θ k : ℂ) ≠ 0 :=
        fun k ↦ Complex.ofReal_ne_zero.mpr (dispDen_pos hsin k).ne'
      exact (((Complex.continuous_ofReal.comp hc1).neg.pow m).mul
        ((((continuous_const.mul
            (continuous_const.sub (Complex.continuous_ofReal.comp hc1))).mul
          (continuous_const.div (Complex.continuous_ofReal.comp hc2) hne))).mul (by fun_prop)))
    rw [intervalIntegral.integral_add
      (hcont_p.intervalIntegrable _ _) (hcont_m.intervalIntegrable _ _)]
    have hneg_m :
        ∫ k in (-Real.pi)..Real.pi, (-dispDeriv θ k : ℂ) ^ m *
          (-(1 / 4 : ℂ) * (1 - (dispDeriv θ k : ℂ)) * ((Real.sin θ : ℂ) / (dispDen θ k : ℂ)) *
            (Complex.I * (Real.cos k : ℂ) + (Real.sin k : ℂ))) =
        ∫ k in (-Real.pi)..Real.pi, (dispDeriv θ k : ℂ) ^ m *
          ((1 / 4 : ℂ) * (1 + (dispDeriv θ k : ℂ)) * ((Real.sin θ : ℂ) / (dispDen θ k : ℂ)) *
            (-Complex.I * (Real.cos k : ℂ) + (Real.sin k : ℂ))) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun k ↦ (-dispDeriv θ k : ℂ) ^ m *
          (-(1 / 4 : ℂ) * (1 - (dispDeriv θ k : ℂ)) * ((Real.sin θ : ℂ) / (dispDen θ k : ℂ)) *
            (Complex.I * (Real.cos k : ℂ) + (Real.sin k : ℂ))))
        (a := -Real.pi) (b := Real.pi)
      simp only [neg_neg] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun k _ ↦ ?_
      have hden_neg : dispDen θ (-k) = dispDen θ k := by simp [dispDen_def, Real.cos_neg]
      simp only [dispDeriv_neg, hden_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
        neg_neg, sub_neg_eq_add]
      ring
    rw [hneg_m, ← intervalIntegral.integral_add (hcont_p.intervalIntegrable _ _)]
    · have hcomb : ∀ k : ℝ,
          (dispDeriv θ k : ℂ) ^ m *
              ((1 / 4 : ℂ) * (1 + (dispDeriv θ k : ℂ)) * ((Real.sin θ : ℂ) / (dispDen θ k : ℂ)) *
                (Complex.I * (Real.cos k : ℂ) + (Real.sin k : ℂ))) +
            (dispDeriv θ k : ℂ) ^ m *
              ((1 / 4 : ℂ) * (1 + (dispDeriv θ k : ℂ)) * ((Real.sin θ : ℂ) / (dispDen θ k : ℂ)) *
                (-Complex.I * (Real.cos k : ℂ) + (Real.sin k : ℂ))) =
          (((1 / 2 : ℝ) * (dispDeriv θ k ^ m *
            (dispDeriv θ k * (1 + dispDeriv θ k) * Real.tan θ)) : ℝ) : ℂ) := fun k ↦ by
        have htan : Real.sin k * Real.sin θ / dispDen θ k = dispDeriv θ k * Real.tan θ := by
          rw [dispDeriv_def, Real.tan_eq_sin_div_cos]
          field_simp [hcos, (dispDen_pos hsin k).ne']
        have htan_c : (Real.sin k : ℂ) * (Real.sin θ : ℂ) / (dispDen θ k : ℂ) =
            (dispDeriv θ k : ℂ) * (Real.tan θ : ℂ) := by exact_mod_cast htan
        calc
          _ = (1 / 2 : ℂ) * (dispDeriv θ k : ℂ) ^ m * (1 + (dispDeriv θ k : ℂ)) *
                ((Real.sin k : ℂ) * (Real.sin θ : ℂ) / (dispDen θ k : ℂ)) := by ring
          _ = (1 / 2 : ℂ) * (dispDeriv θ k : ℂ) ^ m * (1 + (dispDeriv θ k : ℂ)) *
                ((dispDeriv θ k : ℂ) * (Real.tan θ : ℂ)) := by rw [htan_c]
          _ = _ := by push_cast; ring
      simp_rw [hcomb, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
      have hfold := integral_neg_pi_pi_dispDeriv hcos hsin
        (g := fun y : ℝ ↦ y ^ m * (y * (1 + y) * Real.tan θ)) (by fun_prop)
      have hfold_c : ((1 / (2 * Real.pi)) *
          ∫ k in (-Real.pi)..Real.pi,
            dispDeriv θ k ^ m * (dispDeriv θ k * (1 + dispDeriv θ k) * Real.tan θ) : ℝ) =
          ∫ y : ℝ, y ^ m * (y * (1 + y) * Real.tan θ * konnoDensity θ y) := by
        simpa [mul_assoc] using hfold
      calc
        (1 / 4 : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
            ((((1 / 2 : ℝ) * ∫ k in (-Real.pi)..Real.pi,
              dispDeriv θ k ^ m *
                (dispDeriv θ k * (1 + dispDeriv θ k) * Real.tan θ) : ℝ) : ℂ)))
          = (((1 / 8 : ℝ) * ((1 / (2 * Real.pi)) *
              ∫ k in (-Real.pi)..Real.pi,
                dispDeriv θ k ^ m *
                  (dispDeriv θ k * (1 + dispDeriv θ k) * Real.tan θ)) : ℝ) : ℂ) := by
              push_cast; ring
        _ = _ := by rw [hfold_c]
    · have hcont_m2 : Continuous (fun k : ℝ ↦ (dispDeriv θ k : ℂ) ^ m *
          ((1 / 4 : ℂ) * (1 + (dispDeriv θ k : ℂ)) * ((Real.sin θ : ℂ) / (dispDen θ k : ℂ)) *
            (-Complex.I * (Real.cos k : ℂ) + (Real.sin k : ℂ)))) := by
        have hc1 := (contDiff_dispDeriv hsin).continuous
        have hc2 := (contDiff_dispDen hsin).continuous
        have hne : ∀ k : ℝ, (dispDen θ k : ℂ) ≠ 0 :=
          fun k ↦ Complex.ofReal_ne_zero.mpr (dispDen_pos hsin k).ne'
        exact (((Complex.continuous_ofReal.comp hc1).pow m).mul
          ((((continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.comp hc1))).mul
            (continuous_const.div (Complex.continuous_ofReal.comp hc2) hne))).mul (by fun_prop)))
      exact hcont_m2.intervalIntegrable _ _
  simpa only [hlhs, hrhs] using hbase

/-! ### Weierstrass upgrade from moments to continuous test functions -/

/-- Generic Weierstrass upgrade: moment convergence on `[-1, 1]` with uniform `ℓ¹` bound upgrades
to convergence against every continuous test function `g : ℝ → ℝ`. -/
theorem tendsto_continuous_of_tendsto_moments {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {w : ℕ → ℤ → ℂ} {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hw_bound : ∀ n : ℕ, ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ‖w n x‖ ≤ 1)
    (hmom : ∀ m : ℕ, Tendsto (fun n : ℕ ↦
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (((x : ℝ) / (n : ℝ)) ^ m : ℂ) * w n x)
      atTop (𝓝 ((∫ y : ℝ, y ^ m * (ρ y * konnoDensity θ y) : ℝ) : ℂ)))
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n : ℕ ↦
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g ((x : ℝ) / (n : ℝ)) : ℂ) * w n x)
      atTop (𝓝 ((∫ y : ℝ, g y * (ρ y * konnoDensity θ y) : ℝ) : ℂ)) := by
  have hint_prod : ∀ {h : ℝ → ℝ}, Continuous h →
      Integrable (fun y : ℝ ↦ h y * (ρ y * konnoDensity θ y)) volume := fun {h} hh ↦ by
    have heq : (fun y : ℝ ↦ h y * (ρ y * konnoDensity θ y)) =
        fun y ↦ (h y * ρ y) * konnoDensity θ y := funext fun y ↦ by ring
    rw [heq]
    exact integrable_konnoDensity_mul_continuousOn hcos hsin (hh.mul hρ).continuousOn
  have hpoly : ∀ p : ℝ[X], Tendsto (fun n : ℕ ↦
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ((p.eval ((x : ℝ) / (n : ℝ)) : ℝ) : ℂ) * w n x)
      atTop (𝓝 ((∫ y : ℝ, p.eval y * (ρ y * konnoDensity θ y) : ℝ) : ℂ)) := fun p ↦ by
    have hlhs : ∀ n : ℕ,
        ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ((p.eval ((x : ℝ) / (n : ℝ)) : ℝ) : ℂ) * w n x =
        ∑ m ∈ p.support, (p.coeff m : ℂ) *
          ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (((x : ℝ) / (n : ℝ)) ^ m : ℂ) * w n x := fun n ↦ by
      simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by push_cast; ring
    have hrhs :
        ((∫ y : ℝ, p.eval y * (ρ y * konnoDensity θ y) : ℝ) : ℂ) =
        ∑ m ∈ p.support, (p.coeff m : ℂ) *
          ((∫ y : ℝ, y ^ m * (ρ y * konnoDensity θ y) : ℝ) : ℂ) := by
      have hr : ∫ y : ℝ, p.eval y * (ρ y * konnoDensity θ y) =
          ∑ m ∈ p.support, p.coeff m * ∫ y : ℝ, y ^ m * (ρ y * konnoDensity θ y) := by
        have heq : (fun y : ℝ ↦ p.eval y * (ρ y * konnoDensity θ y)) =
            fun y ↦ ∑ m ∈ p.support, p.coeff m * (y ^ m * (ρ y * konnoDensity θ y)) := by
          ext y; rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [heq, integral_finset_sum_ba]
        · exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
        · intro m _; exact (hint_prod (continuous_pow m)).const_mul _
      rw [hr, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by push_cast; rfl
    simp_rw [hlhs, hrhs]
    exact tendsto_finset_sum_ba _ fun m _ ↦ tendsto_const_nhds.mul (hmom m)
  let Mρ : ℝ := ∫ y : ℝ, |ρ y * konnoDensity θ y|
  have hMρ_nn : 0 ≤ Mρ := integral_nonneg fun _ ↦ abs_nonneg _
  have hint_abs : Integrable (fun y : ℝ ↦ |ρ y * konnoDensity θ y|) volume :=
    (integrable_konnoDensity_mul_continuousOn hcos hsin hρ.continuousOn).norm
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  set δ : ℝ := ε / (3 * (1 + Mρ))
  have hδ_pos : 0 < δ := by positivity
  let gIcc : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun y ↦ g y.1, hg.comp continuous_subtype_val⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap (-1) 1 gIcc δ hδ_pos
  have hp_le : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g y - p.eval y| ≤ δ := fun y hy ↦ by
    have h1 := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - gIcc)
      ⟨y, hy⟩
    have h1' : |p.eval y - g y| ≤ ‖p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - gIcc‖ := by
      simpa [gIcc] using h1
    have h2 : |p.eval y - g y| < δ := h1'.trans_lt hp
    rw [abs_sub_comm]; exact h2.le
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hpoly p)) (ε / 3) (by positivity)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsum_diff :
      ‖(∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g ((x : ℝ) / (n : ℝ)) : ℂ) * w n x) -
        (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ((p.eval ((x : ℝ) / (n : ℝ)) : ℝ) : ℂ) * w n x)‖ ≤
        δ := by
    rw [← Finset.sum_sub_distrib]
    calc
      ‖∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ((g ((x : ℝ) / (n : ℝ)) : ℂ) * w n x -
            ((p.eval ((x : ℝ) / (n : ℝ)) : ℝ) : ℂ) * w n x)‖
        ≤ ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            ‖((g ((x : ℝ) / (n : ℝ)) - p.eval ((x : ℝ) / (n : ℝ)) : ℝ) : ℂ) * w n x‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
          rw [← sub_mul, Complex.ofReal_sub]
      _ ≤ ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), δ * ‖w n x‖ := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [Finset.mem_Icc] at hx
          have hx_mem : (x : ℝ) / (n : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
            constructor
            · rw [le_div_iff₀ hn_pos]; have : (-(n : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.1
              push_cast at this; linarith
            · rw [div_le_iff₀ hn_pos]; have : (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hx.2
              linarith
          exact mul_le_mul_of_nonneg_right (hp_le _ hx_mem) (norm_nonneg _)
      _ = δ * ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ‖w n x‖ := by rw [← Finset.mul_sum]
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (hw_bound n) hδ_pos.le
      _ = δ := mul_one δ
  have hint_diff :
      ‖((∫ y : ℝ, p.eval y * (ρ y * konnoDensity θ y) : ℝ) : ℂ) -
        ((∫ y : ℝ, g y * (ρ y * konnoDensity θ y) : ℝ) : ℂ)‖ ≤ δ * Mρ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ← integral_sub (hint_prod p.continuous) (hint_prod hg)]
    have hle : |∫ y : ℝ, (p.eval y * (ρ y * konnoDensity θ y) - g y * (ρ y * konnoDensity θ y))| ≤
        ∫ y : ℝ, δ * |ρ y * konnoDensity θ y| := by
      refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (hint_abs.const_mul δ)
        (Filter.Eventually.of_forall fun y ↦ ?_))
      dsimp only
      rw [← sub_mul, abs_mul]
      by_cases hy : |y| < |Real.cos θ|
      · have hy1 : y ∈ Set.Icc (-1 : ℝ) 1 := by
          have hcos1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
          exact abs_le.mp (hy.le.trans hcos1)
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hp_le y hy1) (abs_nonneg _)
      · have hz : konnoDensity θ y = 0 := konnoDensity_eq_zero_of_le_abs (not_lt.mp hy)
        simp [hz]
    rw [integral_const_mul] at hle
    exact hle
  have hmid :
      ‖(∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ((p.eval ((x : ℝ) / (n : ℝ)) : ℝ) : ℂ) * w n x) -
        ((∫ y : ℝ, p.eval y * (ρ y * konnoDensity θ y) : ℝ) : ℂ)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN n (le_trans (le_max_left _ _) hn)
  rw [dist_eq_norm]
  have hδ_sum : δ + δ * Mρ = ε / 3 := by
    dsimp only [δ]; field_simp [show (1 + Mρ) ≠ 0 by linarith]
  calc
    ‖(∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g ((x : ℝ) / (n : ℝ)) : ℂ) * w n x) -
        ((∫ y : ℝ, g y * (ρ y * konnoDensity θ y) : ℝ) : ℂ)‖
      = ‖((∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g ((x : ℝ) / (n : ℝ)) : ℂ) * w n x) -
            (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
              ((p.eval ((x : ℝ) / (n : ℝ)) : ℝ) : ℂ) * w n x)) +
          (((∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
              ((p.eval ((x : ℝ) / (n : ℝ)) : ℝ) : ℂ) * w n x) -
            ((∫ y : ℝ, p.eval y * (ρ y * konnoDensity θ y) : ℝ) : ℂ)) +
          (((∫ y : ℝ, p.eval y * (ρ y * konnoDensity θ y) : ℝ) : ℂ) -
            ((∫ y : ℝ, g y * (ρ y * konnoDensity θ y) : ℝ) : ℂ)))‖ := by congr 1; ring
    _ ≤ δ + (ε / 3 + δ * Mρ) := by
        refine (norm_add_le _ _).trans (add_le_add hsum_diff ?_)
        exact (norm_add_le _ _).trans (add_le_add hmid.le hint_diff)
    _ = 2 * (ε / 3) := by linarith
    _ < ε := by linarith

end Papers.arxiv_2510_12038
