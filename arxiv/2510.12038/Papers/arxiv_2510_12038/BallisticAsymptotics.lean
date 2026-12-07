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

public import Papers.arxiv_2510_12038.BallisticMoments

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Ballistic Integral Asymptotics (Lemma 3.6)

This file proves Section 3.3.2 Lemma 3.6 (`\label{lemma: integral_asymptotics}`, equations
`(3.19)–(3.21)`) unconditionally under standard Lean axioms by upgrading the continuous-test
limits of the `B`-branch quadratic and cross forms via continuous tent sandwiching and
dominated convergence.

## Main declarations

* `Papers.«arxiv-2510.12038».tendsto_sum_continuous_spectralIntegralB_zero`,
  `Papers.«arxiv-2510.12038».tendsto_sum_continuous_spectralIntegralB_one`,
  `Papers.«arxiv-2510.12038».tendsto_sum_continuous_spectralIntegralB_cross`: continuous test
  function limits for the three `B`-branch quadratic and cross forms.
* `Papers.«arxiv-2510.12038».tendsto_sum_Ioc_of_continuous_dominated`: generic dominated
  continuous-sandwiching bridge from `C(ℝ, ℝ)` convergence to `Finset.Ioc ⌊n y₁⌋ ⌊n y₂⌋` limits.
* `Papers.«arxiv-2510.12038».tendsto_integral_spectralIntegralB_zero`,
  `Papers.«arxiv-2510.12038».tendsto_integral_spectralIntegralB_one`,
  `Papers.«arxiv-2510.12038».tendsto_integral_spectralIntegralB_cross`: **Lemma 3.6**
  (`(3.19)–(3.21)`) on arbitrary intervals `y₁ < y₂` (and hence in particular on
  `-|cos θ| + ε ≤ y₁ < y₂ ≤ |cos θ| - ε`).

## Source correspondence

Formalizes Section 3.3.2 Lemma 3.6 (`\label{lemma: integral_asymptotics}`,
`\label{eqns: integral_quantum_limit_0}`, `\label{eqns: integral_quantum_limit_1}`,
`\label{eqns: integral_quantum_limit_cross}`, `Section3.tex` lines 270–294) of `arXiv:2510.12038v2`.
-/

public section

open scoped NNReal ENNReal ComplexConjugate Matrix
open MeasureTheory Filter Topology

namespace Papers.arxiv_2510_12038

/-! ### Continuous test-function limits for the three `B`-branch forms -/

/-- Continuous test-function limit for `e^{2 n θ} |∑ j, spectralIntegralB θ n 0 x j|^2`. -/
theorem tendsto_sum_continuous_spectralIntegralB_zero {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n : ℕ ↦
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        g ((x : ℝ) / (n : ℝ)) *
          (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2))
      atTop (𝓝 ((1 / 8 : ℝ) * ∫ y : ℝ, g y * ((1 + y) ^ 2 * konnoDensity θ y))) := by
  have heq : ∀ (n : ℕ) (x : ℤ),
      Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2 =
      (1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 1) n (x, 1)‖ ^ 2 := fun n x ↦ by
    have h := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2) (exp_mul_sum_spectralIntegralB_zero θ n x)
    simp only [norm_mul, mul_pow, Complex.norm_exp, Complex.mul_re, Complex.natCast_re,
      Complex.ofReal_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero,
      ← Real.exp_nat_mul] at h
    rw [show (2 : ℕ) * ((n : ℝ) * θ) = 2 * (n : ℝ) * θ by push_cast; ring,
      show ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) by norm_num] at h
    exact h
  simp_rw [heq]
  have hC := tendsto_continuous_of_tendsto_moments hcos hsin
    (w := fun n x ↦ (((1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 1) n (x, 1)‖ ^ 2 : ℝ) : ℂ))
    (ρ := fun y ↦ (1 / 8 : ℝ) * (1 + y) ^ 2) (by fun_prop)
    (fun n ↦ by
      have h1 := sum_norm_sq_rotQuantumWalk_basisVec_le_one θ 1 n 1 (Finset.Icc (-(n : ℤ)) n)
      have hnorm : ∀ x,
          ‖(((1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 1) n (x, 1)‖ ^ 2 : ℝ) : ℂ)‖ =
          (1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 1) n (x, 1)‖ ^ 2 := fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp_rw [hnorm, ← Finset.mul_sum]; linarith)
    (fun m ↦ by
      have hm := tendsto_moment_B0 hcos hsin m
      have hpull : (∫ y : ℝ, y ^ m * ((1 / 8 : ℝ) * (1 + y) ^ 2 * konnoDensity θ y)) =
          (1 / 8 : ℝ) * ∫ y : ℝ, y ^ m * ((1 + y) ^ 2 * konnoDensity θ y) := by
        rw [← integral_const_mul]; congr 1; ext y; ring
      rwa [hpull]) hg
  have hre := (Complex.continuous_re.tendsto _).comp hC
  have hre_lhs : ∀ n : ℕ,
      (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g ((x : ℝ) / (n : ℝ)) : ℂ) *
        (((1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 1) n (x, 1)‖ ^ 2 : ℝ) : ℂ)).re =
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g ((x : ℝ) / (n : ℝ)) *
        ((1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 1) n (x, 1)‖ ^ 2) := fun n ↦ by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hre_rhs : ∫ y : ℝ, g y * ((1 / 8 : ℝ) * (1 + y) ^ 2 * konnoDensity θ y) =
      (1 / 8 : ℝ) * ∫ y : ℝ, g y * ((1 + y) ^ 2 * konnoDensity θ y) := by
    rw [← integral_const_mul]; congr 1; ext y; ring
  simpa only [Function.comp_def, hre_lhs, Complex.ofReal_re, hre_rhs] using hre

/-- Continuous test-function limit for `e^{2 n θ} |∑ j, spectralIntegralB θ n 1 x j|^2`. -/
theorem tendsto_sum_continuous_spectralIntegralB_one {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n : ℕ ↦
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        g ((x : ℝ) / (n : ℝ)) *
          (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2))
      atTop (𝓝 ((1 / 8 : ℝ) * ∫ y : ℝ, g y * ((1 - y ^ 2) * konnoDensity θ y))) := by
  have heq : ∀ (n : ℕ) (x : ℤ),
      Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2 =
      (1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)‖ ^ 2 := fun n x ↦ by
    have h := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2) (exp_mul_sum_spectralIntegralB_one θ n x)
    simp only [norm_mul, mul_pow, Complex.norm_exp, Complex.mul_re, Complex.natCast_re,
      Complex.ofReal_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero,
      ← Real.exp_nat_mul] at h
    rw [show (2 : ℕ) * ((n : ℝ) * θ) = 2 * (n : ℝ) * θ by push_cast; ring,
      show ‖(-Complex.I / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) by
        rw [norm_div, norm_neg, Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num]; norm_num] at h
    exact h
  simp_rw [heq]
  have hC := tendsto_continuous_of_tendsto_moments hcos hsin
    (w := fun n x ↦ (((1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)‖ ^ 2 : ℝ) : ℂ))
    (ρ := fun y ↦ (1 / 8 : ℝ) * (1 - y ^ 2)) (by fun_prop)
    (fun n ↦ by
      have h1 := sum_norm_sq_rotQuantumWalk_basisVec_le_one θ (-1) n 1 (Finset.Icc (-(n : ℤ)) n)
      have hnorm : ∀ x,
          ‖(((1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)‖ ^ 2 : ℝ) : ℂ)‖ =
          (1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)‖ ^ 2 := fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp_rw [hnorm, ← Finset.mul_sum]; linarith)
    (fun m ↦ by
      have hm := tendsto_moment_B1 hcos hsin m
      have hpull : (∫ y : ℝ, y ^ m * ((1 / 8 : ℝ) * (1 - y ^ 2) * konnoDensity θ y)) =
          (1 / 8 : ℝ) * ∫ y : ℝ, y ^ m * ((1 - y ^ 2) * konnoDensity θ y) := by
        rw [← integral_const_mul]; congr 1; ext y; ring
      rwa [hpull]) hg
  have hre := (Complex.continuous_re.tendsto _).comp hC
  have hre_lhs : ∀ n : ℕ,
      (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g ((x : ℝ) / (n : ℝ)) : ℂ) *
        (((1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)‖ ^ 2 : ℝ) : ℂ)).re =
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g ((x : ℝ) / (n : ℝ)) *
        ((1 / 4 : ℝ) * ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)‖ ^ 2) := fun n ↦ by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hre_rhs : ∫ y : ℝ, g y * ((1 / 8 : ℝ) * (1 - y ^ 2) * konnoDensity θ y) =
      (1 / 8 : ℝ) * ∫ y : ℝ, g y * ((1 - y ^ 2) * konnoDensity θ y) := by
    rw [← integral_const_mul]; congr 1; ext y; ring
  simpa only [Function.comp_def, hre_lhs, Complex.ofReal_re, hre_rhs] using hre

/-- Continuous test-function limit for the complex cross term
`e^{2 n θ} (∑ j, spectralIntegralB θ n 0 x j) * conj (∑ j, spectralIntegralB θ n 1 x j)`. -/
theorem tendsto_sum_continuous_spectralIntegralB_cross {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n : ℕ ↦
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (g ((x : ℝ) / (n : ℝ)) : ℂ) *
          (Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
            (∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
            conj (∑ j : Fin 2, spectralIntegralB θ n 1 x j)))
      atTop
      (𝓝 ((((1 / 8 : ℝ) *
        ∫ y : ℝ, g y * (y * (1 + y) * Real.tan θ * konnoDensity θ y) : ℝ) : ℂ))) := by
  have heq : ∀ (n : ℕ) (x : ℤ),
      Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
        (∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
        conj (∑ j : Fin 2, spectralIntegralB θ n 1 x j) =
      (Complex.I / 4 : ℂ) * (rotQuantumWalk θ (basisVec 0 1) n (x, 1) *
        conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1))) := fun n x ↦ by
    have h0 := exp_mul_sum_spectralIntegralB_zero θ n x
    have h1 := congr_arg conj (exp_mul_sum_spectralIntegralB_one θ n x)
    have hcexp : conj (Complex.exp ((n : ℂ) * (θ : ℂ))) = Complex.exp ((n : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_conj]; simp
    rw [map_mul, hcexp, map_mul, map_div₀, map_neg, map_ofNat, Complex.conj_I] at h1
    have h2 : Complex.exp (2 * (n : ℂ) * (θ : ℂ)) =
        Complex.exp ((n : ℂ) * (θ : ℂ)) * Complex.exp ((n : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc
      Complex.exp (2 * (n : ℂ) * (θ : ℂ)) * (∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
          conj (∑ j : Fin 2, spectralIntegralB θ n 1 x j)
        = (Complex.exp ((n : ℂ) * (θ : ℂ)) * ∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
            (Complex.exp ((n : ℂ) * (θ : ℂ)) *
              conj (∑ j : Fin 2, spectralIntegralB θ n 1 x j)) := by
            rw [h2]; ring
      _ = ((1 / 2 : ℂ) * rotQuantumWalk θ (basisVec 0 1) n (x, 1)) *
            ((- -Complex.I / (2 : ℂ)) * conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1))) := by
            rw [h0, h1]
      _ = _ := by ring
  simp_rw [heq]
  have hC := tendsto_continuous_of_tendsto_moments hcos hsin
    (w := fun n x ↦ (Complex.I / 4 : ℂ) * (rotQuantumWalk θ (basisVec 0 1) n (x, 1) *
      conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1))))
    (ρ := fun y ↦ (1 / 8 : ℝ) * (y * (1 + y) * Real.tan θ)) (by fun_prop)
    (fun n ↦ by
      have h0 := sum_norm_sq_rotQuantumWalk_basisVec_le_one θ 1 n 1 (Finset.Icc (-(n : ℤ)) n)
      have h1 := sum_norm_sq_rotQuantumWalk_basisVec_le_one θ (-1) n 1 (Finset.Icc (-(n : ℤ)) n)
      calc
        ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            ‖(Complex.I / 4 : ℂ) * (rotQuantumWalk θ (basisVec 0 1) n (x, 1) *
              conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)))‖
          ≤ ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
              (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (‖rotQuantumWalk θ (basisVec 0 1) n (x, 1)‖ ^ 2 +
                ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)‖ ^ 2)) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [norm_mul, norm_mul, Complex.norm_conj,
              show ‖(Complex.I / 4 : ℂ)‖ = (1 / 4 : ℝ) by
                rw [norm_div, Complex.norm_I, show ‖(4 : ℂ)‖ = 4 by norm_num]]
            have ham : ‖rotQuantumWalk θ (basisVec 0 1) n (x, 1)‖ *
                ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)‖ ≤
                (1 / 2 : ℝ) * (‖rotQuantumWalk θ (basisVec 0 1) n (x, 1)‖ ^ 2 +
                  ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)‖ ^ 2) := by
              nlinarith [sq_nonneg (‖rotQuantumWalk θ (basisVec 0 1) n (x, 1)‖ -
                ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)‖)]
            exact mul_le_mul_of_nonneg_left ham (by norm_num)
        _ = (1 / 8 : ℝ) * ((∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
                ‖rotQuantumWalk θ (basisVec 0 1) n (x, 1)‖ ^ 2) +
              (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
                ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)‖ ^ 2)) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ ≤ 1 := by linarith)
    (fun m ↦ by
      have hm := tendsto_moment_Bcross hcos hsin m
      have hpull : (∫ y : ℝ, y ^ m * ((1 / 8 : ℝ) * (y * (1 + y) * Real.tan θ) *
          konnoDensity θ y)) =
          (1 / 8 : ℝ) * ∫ y : ℝ, y ^ m * (y * (1 + y) * Real.tan θ * konnoDensity θ y) := by
        rw [← integral_const_mul]; congr 1; ext y; ring
      rwa [hpull]) hg
  have hpull : (∫ y : ℝ, g y * ((1 / 8 : ℝ) * (y * (1 + y) * Real.tan θ) * konnoDensity θ y)) =
      (1 / 8 : ℝ) * ∫ y : ℝ, g y * (y * (1 + y) * Real.tan θ * konnoDensity θ y) := by
    rw [← integral_const_mul]; congr 1; ext y; ring
  rwa [hpull] at hC

/-! ### Continuous tent sandwiching from `C(ℝ, ℝ)` to interval sums `Ioc ⌊n y₁⌋ ⌊n y₂⌋` -/

private noncomputable def unitRamp (a b x : ℝ) : ℝ :=
  max 0 (min 1 ((x - a) / (b - a)))

private lemma continuous_unitRamp (a b : ℝ) : Continuous (unitRamp a b) := by
  unfold unitRamp; fun_prop

private lemma unitRamp_nonneg (a b x : ℝ) : 0 ≤ unitRamp a b x := le_max_left _ _

private lemma unitRamp_le_one (a b x : ℝ) : unitRamp a b x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma unitRamp_eq_zero_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    unitRamp a b x = 0 := by
  have hdiv : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [unitRamp, min_eq_right (hdiv.trans zero_le_one), hdiv]

private lemma unitRamp_eq_one_of_le {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    unitRamp a b x = 1 := by
  have hdiv : 1 ≤ (x - a) / (b - a) := by rw [one_le_div (by linarith)]; linarith
  simp [unitRamp, min_eq_left hdiv]

/-- Continuous inner tent `tentIn y₁ y₂ δ ≤ 1_{(y₁, y₂]}` for `0 < δ < (y₂ - y₁) / 2`. -/
private noncomputable def tentIn (y₁ y₂ δ x : ℝ) : ℝ :=
  min (unitRamp y₁ (y₁ + δ) x) (1 - unitRamp (y₂ - δ) y₂ x)

/-- Continuous outer tent `1_{(y₁, y₂]} ≤ tentOut y₁ y₂ δ` for `0 < δ`. -/
private noncomputable def tentOut (y₁ y₂ δ x : ℝ) : ℝ :=
  min (unitRamp (y₁ - δ) y₁ x) (1 - unitRamp y₂ (y₂ + δ) x)

private lemma continuous_tentIn (y₁ y₂ δ : ℝ) : Continuous (tentIn y₁ y₂ δ) :=
  (continuous_unitRamp _ _).min (continuous_const.sub (continuous_unitRamp _ _))

private lemma continuous_tentOut (y₁ y₂ δ : ℝ) : Continuous (tentOut y₁ y₂ δ) :=
  (continuous_unitRamp _ _).min (continuous_const.sub (continuous_unitRamp _ _))

private lemma tentIn_le_ind {y₁ y₂ δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    tentIn y₁ y₂ δ x ≤ (Set.Ioc y₁ y₂).indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [Set.indicator_apply]
  split_ifs with hx
  · exact (min_le_left _ _).trans (unitRamp_le_one _ _ _)
  · rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h | h
    · exact (min_le_left _ _).trans_eq (unitRamp_eq_zero_of_le (by linarith) h)
    · have h1 : unitRamp (y₂ - δ) y₂ x = 1 := unitRamp_eq_one_of_le (by linarith) h.le
      exact (min_le_right _ _).trans_eq (by rw [h1, sub_self])

private lemma ind_le_tentOut {y₁ y₂ δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (Set.Ioc y₁ y₂).indicator (fun _ ↦ (1 : ℝ)) x ≤ tentOut y₁ y₂ δ x := by
  rw [Set.indicator_apply]
  split_ifs with hx
  · refine le_min ?_ ?_
    · exact (unitRamp_eq_one_of_le (by linarith) hx.1.le).symm.le
    · rw [unitRamp_eq_zero_of_le (by linarith) hx.2, sub_zero]
  · exact le_min (unitRamp_nonneg _ _ _) (by linarith [unitRamp_le_one y₂ (y₂ + δ) x])

private lemma tentIn_nonneg (y₁ y₂ δ x : ℝ) : 0 ≤ tentIn y₁ y₂ δ x :=
  le_min (unitRamp_nonneg _ _ _) (by linarith [unitRamp_le_one (y₂ - δ) y₂ x])

private lemma tentOut_nonneg (y₁ y₂ δ x : ℝ) : 0 ≤ tentOut y₁ y₂ δ x :=
  le_min (unitRamp_nonneg _ _ _) (by linarith [unitRamp_le_one y₂ (y₂ + δ) x])

private lemma tentOut_le_one (y₁ y₂ δ x : ℝ) : tentOut y₁ y₂ δ x ≤ 1 :=
  (min_le_left _ _).trans (unitRamp_le_one _ _ _)

/-- Generic dominated-convergence limit of `tentIn` and `tentOut` integrals against any `L¹`
function `φ : ℝ → ℝ`. -/
private lemma tendsto_integral_tents {φ : ℝ → ℝ} (hφ : Integrable φ volume)
    {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    Tendsto (fun k : ℕ ↦ ∫ y : ℝ, tentIn y₁ y₂ ((y₂ - y₁) / (4 * ((k : ℝ) + 1))) y * φ y)
      atTop (𝓝 (∫ y in y₁..y₂, φ y)) ∧
    Tendsto (fun k : ℕ ↦ ∫ y : ℝ, tentOut y₁ y₂ ((y₂ - y₁) / (4 * ((k : ℝ) + 1))) y * φ y)
      atTop (𝓝 (∫ y in y₁..y₂, φ y)) := by
  let δ : ℕ → ℝ := fun k ↦ (y₂ - y₁) / (4 * ((k : ℝ) + 1))
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 4 * ((k : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop h1
  have htarget :
      ∫ y in y₁..y₂, φ y = ∫ y : ℝ, (Set.Ioc y₁ y₂).indicator (fun _ ↦ (1 : ℝ)) y * φ y := by
    rw [intervalIntegral.integral_of_le hy.le, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    simp only [Set.indicator_apply]; split_ifs <;> simp
  have hae_ne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ y₁ ∧ y ≠ y₂ := by
    have h1 : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ y₁ := by rw [MeasureTheory.ae_iff]; simp
    have h2 : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ y₂ := by rw [MeasureTheory.ae_iff]; simp
    exact h1.and h2
  rw [htarget]
  constructor
  · refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖φ y‖)
      (fun k ↦ ((continuous_tentIn y₁ y₂ (δ k)).aestronglyMeasurable).mul hφ.aestronglyMeasurable)
      hφ.norm (fun k ↦ Filter.Eventually.of_forall fun y ↦ ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (tentIn_nonneg _ _ _ _)]
      have hle : tentIn y₁ y₂ (δ k) y ≤ 1 := (min_le_left _ _).trans (unitRamp_le_one _ _ _)
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    · filter_upwards [hae_ne] with y ⟨hy1, hy2⟩
      by_cases hin : y ∈ Set.Ioc y₁ y₂
      · have hy1' : y₁ < y := hin.1
        have hy2' : y < y₂ := lt_of_le_of_ne hin.2 hy2
        have hev : ∀ᶠ k in atTop, tentIn y₁ y₂ (δ k) y * φ y =
            (Set.Ioc y₁ y₂).indicator (fun _ ↦ (1 : ℝ)) y * φ y := by
          have hlt := hδ_lim.eventually (gt_mem_nhds (lt_min (sub_pos.mpr hy1') (sub_pos.mpr hy2')))
          filter_upwards [hlt] with k hk
          have h1 : unitRamp y₁ (y₁ + δ k) y = 1 :=
            unitRamp_eq_one_of_le (by linarith [hδ_pos k]) (by linarith [(lt_min_iff.mp hk).1])
          have h2 : unitRamp (y₂ - δ k) y₂ y = 0 :=
            unitRamp_eq_zero_of_le (by linarith [hδ_pos k]) (by linarith [(lt_min_iff.mp hk).2])
          simp [tentIn, h1, h2, hin]
        exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ hk.symm)
      · have hzero : ∀ k, tentIn y₁ y₂ (δ k) y * φ y =
            (Set.Ioc y₁ y₂).indicator (fun _ ↦ (1 : ℝ)) y * φ y := fun k ↦ by
          have hle_ind := tentIn_le_ind (y₁ := y₁) (y₂ := y₂) (hδ_pos k) y
          rw [Set.indicator_of_notMem hin] at hle_ind
          rw [le_antisymm hle_ind (tentIn_nonneg _ _ _ _), zero_mul,
            Set.indicator_of_notMem hin, zero_mul]
        exact tendsto_const_nhds.congr fun k ↦ (hzero k).symm
  · refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖φ y‖)
      (fun k ↦ ((continuous_tentOut y₁ y₂ (δ k)).aestronglyMeasurable).mul hφ.aestronglyMeasurable)
      hφ.norm (fun k ↦ Filter.Eventually.of_forall fun y ↦ ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (tentOut_nonneg _ _ _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (tentOut_le_one _ _ _ _)
    · filter_upwards [hae_ne] with y ⟨hy1, hy2⟩
      by_cases hin : y ∈ Set.Ioc y₁ y₂
      · have h1 : ∀ k, tentOut y₁ y₂ (δ k) y * φ y =
            (Set.Ioc y₁ y₂).indicator (fun _ ↦ (1 : ℝ)) y * φ y := fun k ↦ by
          have hge_ind := ind_le_tentOut (y₁ := y₁) (y₂ := y₂) (hδ_pos k) y
          rw [Set.indicator_of_mem hin] at hge_ind
          rw [le_antisymm (tentOut_le_one _ _ _ _) hge_ind, Set.indicator_of_mem hin, one_mul]
        exact tendsto_const_nhds.congr fun k ↦ (h1 k).symm
      · rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hin
        have hev : ∀ᶠ k in atTop, tentOut y₁ y₂ (δ k) y * φ y =
            (Set.Ioc y₁ y₂).indicator (fun _ ↦ (1 : ℝ)) y * φ y := by
          rcases hin with h | h
          · have hy1' : y < y₁ := lt_of_le_of_ne h hy1
            have hlt := hδ_lim.eventually (gt_mem_nhds (sub_pos.mpr hy1'))
            filter_upwards [hlt] with k hk
            have hr : unitRamp (y₁ - δ k) y₁ y = 0 :=
              unitRamp_eq_zero_of_le (by linarith [hδ_pos k]) (by linarith)
            have ht : tentOut y₁ y₂ (δ k) y = 0 := le_antisymm ((min_le_left _ _).trans_eq hr)
              (le_min (unitRamp_nonneg _ _ _) (by linarith [unitRamp_le_one y₂ (y₂ + δ k) y]))
            have hnot : y ∉ Set.Ioc y₁ y₂ := fun hh ↦ not_lt_of_ge h hh.1
            simp [ht, hnot]
          · have hlt := hδ_lim.eventually (gt_mem_nhds (sub_pos.mpr h))
            filter_upwards [hlt] with k hk
            have hr : unitRamp y₂ (y₂ + δ k) y = 1 :=
              unitRamp_eq_one_of_le (by linarith [hδ_pos k]) (by linarith)
            have ht : tentOut y₁ y₂ (δ k) y = 0 := le_antisymm
              ((min_le_right _ _).trans_eq (by rw [hr, sub_self]))
              (le_min (unitRamp_nonneg _ _ _) (by linarith [unitRamp_le_one y₂ (y₂ + δ k) y]))
            have hnot : y ∉ Set.Ioc y₁ y₂ := fun hh ↦ not_le_of_gt h hh.2
            simp [ht, hnot]
        exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ hk.symm)

private lemma sum_Ioc_eq_sum_Icc_indicator {E : Type*} [AddCommMonoid E]
    (f : ℤ → E) {n : ℕ} (hn : 1 ≤ n) (y₁ y₂ : ℝ)
    (hsupp : ∀ x : ℤ, (n : ℤ) < |x| → f x = 0) :
    ∑ x ∈ Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋, f x =
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if (x : ℝ) / (n : ℝ) ∈ Set.Ioc y₁ y₂ then f x else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmem_iff : ∀ x : ℤ,
      x ∈ Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋ ↔ (x : ℝ) / (n : ℝ) ∈ Set.Ioc y₁ y₂ := fun x ↦ by
    simp only [Finset.mem_Ioc, Set.mem_Ioc, Int.floor_lt, Int.le_floor, lt_div_iff₀ hn_pos,
      div_le_iff₀ hn_pos, mul_comm y₁, mul_comm y₂]
  have h1 : ∑ x ∈ Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋, f x =
      ∑ x ∈ (Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋) ∩ Finset.Icc (-(n : ℤ)) (n : ℤ), f x := by
    refine (Finset.sum_subset Finset.inter_subset_left fun x _ hnot ↦ ?_).symm
    apply hsupp
    by_contra hle
    exact hnot (Finset.mem_inter.mpr ⟨‹_›, Finset.mem_Icc.mpr (abs_le.mp (not_lt.mp hle))⟩)
  rw [h1]
  have hfilt : (Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋) ∩ Finset.Icc (-(n : ℤ)) (n : ℤ) =
      (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
        (fun x ↦ x ∈ Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋) := by
    ext x; simp [and_comm]
  rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [hmem_iff x]

/-- Generic sandwiching from continuous-test convergence to interval convergence on
`Ioc ⌊n y₁⌋ ⌊n y₂⌋` for any complex weight `w` dominated by a nonnegative weight `dom` that also
converges against continuous test functions. -/
theorem tendsto_sum_Ioc_of_continuous_dominated
    {w : ℕ → ℤ → ℂ} {dom : ℕ → ℤ → ℝ} {φ φdom : ℝ → ℝ}
    (hφ : Integrable φ volume) (hφdom : Integrable φdom volume)
    (hsupp : ∀ (n : ℕ) (x : ℤ), (n : ℤ) < |x| → w n x = 0)
    (hdom_le : ∀ (n : ℕ) (x : ℤ), ‖w n x‖ ≤ dom n x)
    (hw_cont : ∀ {g : ℝ → ℝ}, Continuous g →
      Tendsto (fun n : ℕ ↦ ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g ((x : ℝ) / (n : ℝ)) : ℂ) * w n x)
        atTop (𝓝 ((∫ y : ℝ, g y * φ y : ℝ) : ℂ)))
    (hdom_cont : ∀ {g : ℝ → ℝ}, Continuous g →
      Tendsto (fun n : ℕ ↦ ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g ((x : ℝ) / (n : ℝ)) * dom n x)
        atTop (𝓝 (∫ y : ℝ, g y * φdom y)))
    {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    Tendsto (fun n : ℕ ↦ ∑ x ∈ Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋, w n x)
      atTop (𝓝 ((∫ y in y₁..y₂, φ y : ℝ) : ℂ)) := by
  let δ : ℕ → ℝ := fun k ↦ (y₂ - y₁) / (4 * ((k : ℝ) + 1))
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  obtain ⟨hIn_φ, _⟩ := tendsto_integral_tents hφ hy
  obtain ⟨hIn_dom, hOut_dom⟩ := tendsto_integral_tents hφdom hy
  have hdiff_dom : Tendsto (fun k : ℕ ↦
      ∫ y : ℝ, (tentOut y₁ y₂ (δ k) y - tentIn y₁ y₂ (δ k) y) * φdom y) atTop (𝓝 0) := by
    have heq : ∀ k, ∫ y : ℝ, (tentOut y₁ y₂ (δ k) y - tentIn y₁ y₂ (δ k) y) * φdom y =
        (∫ y : ℝ, tentOut y₁ y₂ (δ k) y * φdom y) - (∫ y : ℝ, tentIn y₁ y₂ (δ k) y * φdom y) :=
      fun k ↦ by
        have hsub_fn : (fun y : ℝ ↦ (tentOut y₁ y₂ (δ k) y - tentIn y₁ y₂ (δ k) y) * φdom y) =
            fun y ↦ tentOut y₁ y₂ (δ k) y * φdom y - tentIn y₁ y₂ (δ k) y * φdom y :=
          funext fun y ↦ sub_mul _ _ _
        rw [hsub_fn]
        exact integral_sub
          (hφdom.bdd_mul (c := 1) (continuous_tentOut _ _ _).aestronglyMeasurable
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (tentOut_nonneg _ _ _ _)]
              exact tentOut_le_one _ _ _ _))
          (hφdom.bdd_mul (c := 1) (continuous_tentIn _ _ _).aestronglyMeasurable
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (tentIn_nonneg _ _ _ _)]
              exact (min_le_left _ _).trans (unitRamp_le_one _ _ _)))
    simp_rw [heq]
    simpa [sub_self] using hOut_dom.sub hIn_dom
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨k1, hk1⟩ := (Metric.tendsto_atTop.mp hIn_φ) (ε / 4) (by positivity)
  obtain ⟨k2, hk2⟩ := (Metric.tendsto_atTop.mp hdiff_dom) (ε / 4) (by positivity)
  let k : ℕ := max k1 k2
  have hdom_k : |∫ y : ℝ, (tentOut y₁ y₂ (δ k) y - tentIn y₁ y₂ (δ k) y) * φdom y| < ε / 4 := by
    simpa [Real.dist_eq, sub_zero] using hk2 k (le_max_right _ _)
  have hT_w := hw_cont (continuous_tentIn y₁ y₂ (δ k))
  have hT_d := hdom_cont ((continuous_tentOut y₁ y₂ (δ k)).sub (continuous_tentIn y₁ y₂ (δ k)))
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hT_w) (ε / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hT_d) (ε / 4) (by positivity)
  refine ⟨max (max N1 N2) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnN2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  rw [dist_eq_norm, sum_Ioc_eq_sum_Icc_indicator (w n) hn1 y₁ y₂ (hsupp n)]
  have hstep1 :
      ‖(∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          if (x : ℝ) / (n : ℝ) ∈ Set.Ioc y₁ y₂ then w n x else 0) -
        (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (tentIn y₁ y₂ (δ k) ((x : ℝ) / (n : ℝ)) : ℂ) * w n x)‖ ≤
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (tentOut y₁ y₂ (δ k) ((x : ℝ) / (n : ℝ)) - tentIn y₁ y₂ (δ k) ((x : ℝ) / (n : ℝ))) *
          dom n x := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    have hind_eq : (if (x : ℝ) / (n : ℝ) ∈ Set.Ioc y₁ y₂ then w n x else 0) =
        Complex.ofReal ((Set.Ioc y₁ y₂).indicator (fun _ ↦ (1 : ℝ)) ((x : ℝ) / (n : ℝ))) *
          w n x := by
      rw [Set.indicator_apply]; split_ifs <;> simp
    rw [hind_eq, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hdiff_nn : 0 ≤ (Set.Ioc y₁ y₂).indicator (fun _ ↦ (1 : ℝ)) ((x : ℝ) / (n : ℝ)) -
        tentIn y₁ y₂ (δ k) ((x : ℝ) / (n : ℝ)) :=
      sub_nonneg.mpr (tentIn_le_ind (hδ_pos k) _)
    rw [abs_of_nonneg hdiff_nn]
    exact mul_le_mul (sub_le_sub_right (ind_le_tentOut (hδ_pos k) _) _) (hdom_le n x)
      (norm_nonneg _)
      (sub_nonneg.mpr ((tentIn_le_ind (hδ_pos k) _).trans (ind_le_tentOut (hδ_pos k) _)))
  have hstep2 :
      ‖(∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (tentIn y₁ y₂ (δ k) ((x : ℝ) / (n : ℝ)) : ℂ) * w n x) -
        ((∫ y : ℝ, tentIn y₁ y₂ (δ k) y * φ y : ℝ) : ℂ)‖ < ε / 4 := by
    simpa [dist_eq_norm] using hN1 n hnN1
  have hstep3 :
      ‖((∫ y : ℝ, tentIn y₁ y₂ (δ k) y * φ y : ℝ) : ℂ) -
        ((∫ y in y₁..y₂, φ y : ℝ) : ℂ)‖ < ε / 4 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h := hk1 k (le_max_left _ _)
    rwa [Real.dist_eq] at h
  have hdom_n :
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (tentOut y₁ y₂ (δ k) ((x : ℝ) / (n : ℝ)) - tentIn y₁ y₂ (δ k) ((x : ℝ) / (n : ℝ))) *
          dom n x < ε / 2 := by
    have hd := hN2 n hnN2
    rw [Real.dist_eq] at hd
    dsimp only [Pi.sub_apply] at hd
    have h1 := (abs_lt.mp hd).2
    have h2 := (abs_lt.mp hdom_k).2
    linarith
  calc
    ‖(∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if (x : ℝ) / (n : ℝ) ∈ Set.Ioc y₁ y₂ then w n x else 0) -
        ((∫ y in y₁..y₂, φ y : ℝ) : ℂ)‖
      = ‖((∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            if (x : ℝ) / (n : ℝ) ∈ Set.Ioc y₁ y₂ then w n x else 0) -
          (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (tentIn y₁ y₂ (δ k) ((x : ℝ) / (n : ℝ)) : ℂ) * w n x)) +
          (((∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
              (tentIn y₁ y₂ (δ k) ((x : ℝ) / (n : ℝ)) : ℂ) * w n x) -
            ((∫ y : ℝ, tentIn y₁ y₂ (δ k) y * φ y : ℝ) : ℂ)) +
          (((∫ y : ℝ, tentIn y₁ y₂ (δ k) y * φ y : ℝ) : ℂ) -
            ((∫ y in y₁..y₂, φ y : ℝ) : ℂ)))‖ := by
        congr 1; ring
    _ ≤ ‖(∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            if (x : ℝ) / (n : ℝ) ∈ Set.Ioc y₁ y₂ then w n x else 0) -
          (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (tentIn y₁ y₂ (δ k) ((x : ℝ) / (n : ℝ)) : ℂ) * w n x)‖ +
        (‖(∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
              (tentIn y₁ y₂ (δ k) ((x : ℝ) / (n : ℝ)) : ℂ) * w n x) -
            ((∫ y : ℝ, tentIn y₁ y₂ (δ k) y * φ y : ℝ) : ℂ)‖ +
        ‖((∫ y : ℝ, tentIn y₁ y₂ (δ k) y * φ y : ℝ) : ℂ) -
          ((∫ y in y₁..y₂, φ y : ℝ) : ℂ)‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ < ε / 2 + (ε / 4 + ε / 4) := by linarith
    _ = ε := by ring

/-! ### Lemma 3.6 (`\label{lemma: integral_asymptotics}`, equations `(3.19)–(3.21)`) -/

/-- **Lemma 3.6, equation `(3.19)`** (`\label{eqns: integral_quantum_limit_0}`), valid for all
`cos θ ≠ 0`, `sin θ ≠ 0`, and all `y₁ < y₂`. -/
theorem tendsto_integral_spectralIntegralB_zero {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        Real.exp (2 * (n : ℝ) * θ) *
          ‖∑ j : Fin 2, spectralIntegralB θ n 0 ⌈a * (n : ℝ)⌉ j‖ ^ 2)
      atTop (𝓝 ((1 / 8 : ℝ) * ∫ a in y₁..y₂, (1 + a) ^ 2 * konnoDensity θ a)) := by
  have hsum_t : Tendsto (fun n : ℕ ↦
      ∑ x ∈ Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋,
        ((Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2 : ℝ) : ℂ))
      atTop (𝓝 ((∫ a in y₁..y₂, (1 / 8 : ℝ) * ((1 + a) ^ 2 * konnoDensity θ a) : ℝ) : ℂ)) := by
    have hint : Integrable (fun a : ℝ ↦ (1 / 8 : ℝ) * ((1 + a) ^ 2 * konnoDensity θ a)) volume := by
      have heq : (fun a : ℝ ↦ (1 / 8 : ℝ) * ((1 + a) ^ 2 * konnoDensity θ a)) =
          fun a ↦ ((1 / 8 : ℝ) * (1 + a) ^ 2) * konnoDensity θ a := funext fun a ↦ by ring
      rw [heq]
      exact integrable_konnoDensity_mul_continuousOn hcos hsin
        (by fun_prop : Continuous _).continuousOn
    refine tendsto_sum_Ioc_of_continuous_dominated hint hint
      (fun n x hx ↦ by
        have h := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2) (exp_mul_sum_spectralIntegralB_zero θ n x)
        rw [rotQuantumWalk_basisVec_eq_zero_of_abs_gt θ 1 n x 1 hx, mul_zero, norm_zero,
          zero_pow (by norm_num)] at h
        simp only [norm_mul, mul_pow, Complex.norm_exp, Complex.mul_re, Complex.natCast_re,
          Complex.ofReal_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero,
          ← Real.exp_nat_mul] at h
        rw [show (2 : ℕ) * ((n : ℝ) * θ) = 2 * (n : ℝ) * θ by push_cast; ring] at h
        rw [h, Complex.ofReal_zero])
      (fun n x ↦ by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)])
      (fun {g} hg ↦ by
        have h := (Complex.continuous_ofReal.tendsto _).comp
          (tendsto_sum_continuous_spectralIntegralB_zero hcos hsin hg)
        have hpull : ∫ y : ℝ, g y * ((1 / 8 : ℝ) * ((1 + y) ^ 2 * konnoDensity θ y)) =
            (1 / 8 : ℝ) * ∫ y : ℝ, g y * ((1 + y) ^ 2 * konnoDensity θ y) := by
          rw [← integral_const_mul]; congr 1; ext y; ring
        rw [hpull]
        simpa [Function.comp_def, Complex.ofReal_sum] using h)
      (fun {g} hg ↦ by
        have h := tendsto_sum_continuous_spectralIntegralB_zero hcos hsin hg
        have hpull : ∫ y : ℝ, g y * ((1 / 8 : ℝ) * ((1 + y) ^ 2 * konnoDensity θ y)) =
            (1 / 8 : ℝ) * ∫ y : ℝ, g y * ((1 + y) ^ 2 * konnoDensity θ y) := by
          rw [← integral_const_mul]; congr 1; ext y; ring
        rwa [hpull]) hy
  have hreal := (Complex.continuous_re.tendsto _).comp hsum_t
  simp only [Function.comp_def, Complex.re_sum, Complex.ofReal_re] at hreal
  rw [intervalIntegral.integral_const_mul] at hreal
  refine hreal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hk : ⌊(n : ℝ) * y₁⌋ ≤ ⌊(n : ℝ) * y₂⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg n))
  have h := sum_Ioc_eq_mul_intervalIntegral_ceil
    (fun x ↦ Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2) hn hk
  rwa [smul_eq_mul] at h

/-- **Lemma 3.6, equation `(3.20)`** (`\label{eqns: integral_quantum_limit_1}`), valid for all
`cos θ ≠ 0`, `sin θ ≠ 0`, and all `y₁ < y₂`. -/
theorem tendsto_integral_spectralIntegralB_one {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        Real.exp (2 * (n : ℝ) * θ) *
          ‖∑ j : Fin 2, spectralIntegralB θ n 1 ⌈a * (n : ℝ)⌉ j‖ ^ 2)
      atTop (𝓝 ((1 / 8 : ℝ) * ∫ a in y₁..y₂, (1 - a ^ 2) * konnoDensity θ a)) := by
  have hsum_t : Tendsto (fun n : ℕ ↦
      ∑ x ∈ Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋,
        ((Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2 : ℝ) : ℂ))
      atTop (𝓝 ((∫ a in y₁..y₂, (1 / 8 : ℝ) * ((1 - a ^ 2) * konnoDensity θ a) : ℝ) : ℂ)) := by
    have hint : Integrable (fun a : ℝ ↦ (1 / 8 : ℝ) * ((1 - a ^ 2) * konnoDensity θ a)) volume := by
      have heq : (fun a : ℝ ↦ (1 / 8 : ℝ) * ((1 - a ^ 2) * konnoDensity θ a)) =
          fun a ↦ ((1 / 8 : ℝ) * (1 - a ^ 2)) * konnoDensity θ a := funext fun a ↦ by ring
      rw [heq]
      exact integrable_konnoDensity_mul_continuousOn hcos hsin
        (by fun_prop : Continuous _).continuousOn
    refine tendsto_sum_Ioc_of_continuous_dominated hint hint
      (fun n x hx ↦ by
        have h := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2) (exp_mul_sum_spectralIntegralB_one θ n x)
        rw [rotQuantumWalk_basisVec_eq_zero_of_abs_gt θ (-1) n x 1 hx, mul_zero, norm_zero,
          zero_pow (by norm_num)] at h
        simp only [norm_mul, mul_pow, Complex.norm_exp, Complex.mul_re, Complex.natCast_re,
          Complex.ofReal_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero,
          ← Real.exp_nat_mul] at h
        rw [show (2 : ℕ) * ((n : ℝ) * θ) = 2 * (n : ℝ) * θ by push_cast; ring] at h
        rw [h, Complex.ofReal_zero])
      (fun n x ↦ by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)])
      (fun {g} hg ↦ by
        have h := (Complex.continuous_ofReal.tendsto _).comp
          (tendsto_sum_continuous_spectralIntegralB_one hcos hsin hg)
        have hpull : ∫ y : ℝ, g y * ((1 / 8 : ℝ) * ((1 - y ^ 2) * konnoDensity θ y)) =
            (1 / 8 : ℝ) * ∫ y : ℝ, g y * ((1 - y ^ 2) * konnoDensity θ y) := by
          rw [← integral_const_mul]; congr 1; ext y; ring
        rw [hpull]
        simpa [Function.comp_def, Complex.ofReal_sum] using h)
      (fun {g} hg ↦ by
        have h := tendsto_sum_continuous_spectralIntegralB_one hcos hsin hg
        have hpull : ∫ y : ℝ, g y * ((1 / 8 : ℝ) * ((1 - y ^ 2) * konnoDensity θ y)) =
            (1 / 8 : ℝ) * ∫ y : ℝ, g y * ((1 - y ^ 2) * konnoDensity θ y) := by
          rw [← integral_const_mul]; congr 1; ext y; ring
        rwa [hpull]) hy
  have hreal := (Complex.continuous_re.tendsto _).comp hsum_t
  simp only [Function.comp_def, Complex.re_sum, Complex.ofReal_re] at hreal
  rw [intervalIntegral.integral_const_mul] at hreal
  refine hreal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hk : ⌊(n : ℝ) * y₁⌋ ≤ ⌊(n : ℝ) * y₂⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg n))
  have h := sum_Ioc_eq_mul_intervalIntegral_ceil
    (fun x ↦ Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2) hn hk
  rwa [smul_eq_mul] at h

/-- **Lemma 3.6, equation `(3.21)`** (`\label{eqns: integral_quantum_limit_cross}`), valid for all
`cos θ ≠ 0`, `sin θ ≠ 0`, and all `y₁ < y₂`. -/
theorem tendsto_integral_spectralIntegralB_cross {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    Tendsto (fun n : ℕ ↦
      (n : ℂ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
          (∑ j : Fin 2, spectralIntegralB θ n 0 ⌈a * (n : ℝ)⌉ j) *
          conj (∑ j : Fin 2, spectralIntegralB θ n 1 ⌈a * (n : ℝ)⌉ j))
      atTop
      (𝓝 ((((1 / 8 : ℝ) *
        ∫ a in y₁..y₂, a * (1 + a) * Real.tan θ * konnoDensity θ a : ℝ) : ℂ))) := by
  let dom : ℕ → ℤ → ℝ := fun n x ↦
    Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2 +
      Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2
  let φ : ℝ → ℝ := fun a ↦ (1 / 8 : ℝ) * (a * (1 + a) * Real.tan θ * konnoDensity θ a)
  let φdom : ℝ → ℝ := fun a ↦
    (1 / 8 : ℝ) * ((1 + a) ^ 2 * konnoDensity θ a) + (1 / 8 : ℝ) * ((1 - a ^ 2) * konnoDensity θ a)
  have hφ_int : Integrable φ volume := by
    have heq : φ = fun a ↦ ((1 / 8 : ℝ) * (a * (1 + a) * Real.tan θ)) * konnoDensity θ a := by
      ext a; dsimp only [φ]; ring
    rw [heq]
    exact integrable_konnoDensity_mul_continuousOn hcos hsin
      (by fun_prop : Continuous _).continuousOn
  have hφdom_int : Integrable φdom volume := by
    have heq : φdom = fun a ↦ ((1 / 8 : ℝ) * ((1 + a) ^ 2 + (1 - a ^ 2))) * konnoDensity θ a := by
      ext a; dsimp only [φdom]; ring
    rw [heq]
    exact integrable_konnoDensity_mul_continuousOn hcos hsin
      (by fun_prop : Continuous _).continuousOn
  have hsum_t : Tendsto (fun n : ℕ ↦
      ∑ x ∈ Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋,
        Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
          (∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
          conj (∑ j : Fin 2, spectralIntegralB θ n 1 x j))
      atTop (𝓝 ((∫ a in y₁..y₂, φ a : ℝ) : ℂ)) := by
    refine tendsto_sum_Ioc_of_continuous_dominated (dom := dom) hφ_int hφdom_int
      (fun n x hx ↦ by
        have h0 := exp_mul_sum_spectralIntegralB_zero θ n x
        rw [rotQuantumWalk_basisVec_eq_zero_of_abs_gt θ 1 n x 1 hx, mul_zero] at h0
        have h2 : Complex.exp (2 * (n : ℂ) * (θ : ℂ)) =
            Complex.exp ((n : ℂ) * (θ : ℂ)) * Complex.exp ((n : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [h2, show Complex.exp ((n : ℂ) * (θ : ℂ)) * Complex.exp ((n : ℂ) * (θ : ℂ)) *
            (∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
            conj (∑ j : Fin 2, spectralIntegralB θ n 1 x j) =
          (Complex.exp ((n : ℂ) * (θ : ℂ)) * ∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
            (Complex.exp ((n : ℂ) * (θ : ℂ)) *
              conj (∑ j : Fin 2, spectralIntegralB θ n 1 x j)) by ring, h0, zero_mul])
      (fun n x ↦ by
        have hexp_n : ‖Complex.exp (2 * (n : ℂ) * (θ : ℂ))‖ = Real.exp (2 * (n : ℝ) * θ) := by
          rw [show (2 * (n : ℂ) * (θ : ℂ)) = ((2 * (n : ℝ) * θ : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_exp_ofReal]
        rw [norm_mul, norm_mul, Complex.norm_conj, hexp_n]
        have ham : ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ *
            ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ≤
            ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2 +
              ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2 := by
          nlinarith [sq_nonneg (‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ -
            ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖)]
        calc
          Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ *
              ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖
            = Real.exp (2 * (n : ℝ) * θ) *
                (‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ *
                  ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖) := by ring
          _ ≤ Real.exp (2 * (n : ℝ) * θ) *
                (‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2 +
                  ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2) :=
              mul_le_mul_of_nonneg_left ham (Real.exp_pos _).le
          _ = dom n x := by dsimp only [dom]; ring)
      (fun {g} hg ↦ by
        have h := tendsto_sum_continuous_spectralIntegralB_cross hcos hsin hg
        have hpull : ∫ y : ℝ, g y * φ y =
            (1 / 8 : ℝ) * ∫ y : ℝ, g y * (y * (1 + y) * Real.tan θ * konnoDensity θ y) := by
          rw [← integral_const_mul]; congr 1; ext y; dsimp only [φ]; ring
        rwa [hpull])
      (fun {g} hg ↦ by
        have h0 := tendsto_sum_continuous_spectralIntegralB_zero hcos hsin hg
        have h1 := tendsto_sum_continuous_spectralIntegralB_one hcos hsin hg
        have hadd := h0.add h1
        have hlhs : ∀ n : ℕ,
            ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g ((x : ℝ) / (n : ℝ)) * dom n x =
            (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g ((x : ℝ) / (n : ℝ)) *
              (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2)) +
            (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g ((x : ℝ) / (n : ℝ)) *
              (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2)) :=
          fun n ↦ by simp_rw [dom, mul_add, Finset.sum_add_distrib]
        have hrhs : ∫ y : ℝ, g y * φdom y =
            (1 / 8 : ℝ) * (∫ y : ℝ, g y * ((1 + y) ^ 2 * konnoDensity θ y)) +
            (1 / 8 : ℝ) * (∫ y : ℝ, g y * ((1 - y ^ 2) * konnoDensity θ y)) := by
          have hi0 : Integrable (fun y : ℝ ↦ g y * ((1 + y) ^ 2 * konnoDensity θ y)) volume := by
            have heq : (fun y : ℝ ↦ g y * ((1 + y) ^ 2 * konnoDensity θ y)) =
                fun y ↦ (g y * (1 + y) ^ 2) * konnoDensity θ y := funext fun y ↦ by ring
            rw [heq]; exact integrable_konnoDensity_mul_continuousOn hcos hsin
              (hg.mul (by fun_prop)).continuousOn
          have hi1 : Integrable (fun y : ℝ ↦ g y * ((1 - y ^ 2) * konnoDensity θ y)) volume := by
            have heq : (fun y : ℝ ↦ g y * ((1 - y ^ 2) * konnoDensity θ y)) =
                fun y ↦ (g y * (1 - y ^ 2)) * konnoDensity θ y := funext fun y ↦ by ring
            rw [heq]; exact integrable_konnoDensity_mul_continuousOn hcos hsin
              (hg.mul (by fun_prop)).continuousOn
          have heq : (fun y : ℝ ↦ g y * φdom y) =
              fun y ↦ (1 / 8 : ℝ) * (g y * ((1 + y) ^ 2 * konnoDensity θ y)) +
                (1 / 8 : ℝ) * (g y * ((1 - y ^ 2) * konnoDensity θ y)) := by
            ext y; dsimp only [φdom]; ring
          rw [heq, integral_add (hi0.const_mul _) (hi1.const_mul _),
            integral_const_mul, integral_const_mul]
        simpa only [hlhs, hrhs] using hadd) hy
  have hpull_lim : ∫ a in y₁..y₂, φ a =
      (1 / 8 : ℝ) * ∫ a in y₁..y₂, a * (1 + a) * Real.tan θ * konnoDensity θ a := by
    dsimp only [φ]; rw [intervalIntegral.integral_const_mul]
  rw [hpull_lim] at hsum_t
  refine hsum_t.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hk : ⌊(n : ℝ) * y₁⌋ ≤ ⌊(n : ℝ) * y₂⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg n))
  have h := sum_Ioc_eq_mul_intervalIntegral_ceil
    (fun x ↦ Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
      (∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
      conj (∑ j : Fin 2, spectralIntegralB θ n 1 x j)) hn hk
  rwa [Complex.real_smul] at h

end Papers.arxiv_2510_12038
