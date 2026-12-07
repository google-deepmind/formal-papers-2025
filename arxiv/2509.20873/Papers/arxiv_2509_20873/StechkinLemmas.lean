module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Creech, Alia Hamieh, Simran Khunger,
   Kaneenika Sinha, Jakob Streipel, Kin Ming Tsang, "Explicit zero-free regions for automorphic
   $L$-functions", arXiv:2509.20873, https://arxiv.org/abs/2509.20873. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaPartialFraction
public import PaperLib.NumberTheory.LFunctions.CompletedPartialFraction
public import PaperLib.NumberTheory.LFunctions.StechkinDigamma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stechkin Differencing Lemmas, Numerical Bounds, and Zeta/Digamma Estimates

This module formalizes Section 3 of Creech–Hamieh–Khunger–Sinha–Streipel–Tsang
(Lemma 3.1: `stechkin_lemma_a`, `stechkin_lemma_b`; Lemma 3.2: `mccurley_eq22_lemma`;
Lemma 3.3: `stechkin_three_t_lemma`; Lemma 3.4: `digamma_stechkin_diff_bound`;
Corollary 3.5: `digamma_stechkin_diff_le_main_add_const`), establishes the concrete numerical
bounds and Taylor exponential estimates used throughout the zero-free region proof, proves
zero-sum symmetrization and zero-isolation inequalities on
`TauCeti.LFunctions.AnalyticLFunctionData`, and proves the Stechkin-differenced Riemann zeta
and shifted half-digamma estimates under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_20873

open Complex Real Filter Set

/-! ### Section 3: Stechkin Differencing and Digamma Bounds -/

/-- Stechkin kernel differencing inequality on `0 ≤ z.re ≤ 1`. -/
theorem stechkin_lemma_a {σ t : ℝ} (hσ : 1 < σ) {z : ℂ} (hz0 : 0 ≤ z.re)
    (hz1 : z.re ≤ 1) :
    0 ≤ Complex.stechkinKernel ((σ : ℂ) + (t : ℂ) * Complex.I) z -
      (1 / Real.sqrt 5) * Complex.stechkinKernel ((Real.stechkinSigma₁ σ : ℂ) +
        (t : ℂ) * Complex.I) z :=
  Complex.stechkinKernel_sub_nonneg hσ hz0 hz1

/-- Single-pole Stechkin differencing bound for `z.im = t` and `1 / 2 ≤ z.re ≤ 1`. -/
theorem stechkin_lemma_b {σ t : ℝ} (hσ : 1 < σ) {z : ℂ} (hz0 : 1 / 2 ≤ z.re)
    (hz1 : z.re ≤ 1) (ht : z.im = t) :
    0 ≤ (((σ : ℂ) + (t : ℂ) * Complex.I - 1 + starRingEnd ℂ z)⁻¹).re -
      (1 / Real.sqrt 5) * Complex.stechkinKernel ((Real.stechkinSigma₁ σ : ℂ) +
        (t : ℂ) * Complex.I) z :=
  Complex.re_inv_add_conj_sub_nonneg hσ hz0 hz1 ht

/-- McCurley's `t = 0` single-pole Stechkin lower bound on `1 / 2 ≤ z.re ≤ 1`, `|z.im| < 1`. -/
theorem mccurley_eq22_lemma {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio) {z : ℂ}
    (hz0 : 1 / 2 ≤ z.re) (hz1 : z.re ≤ 1) (him : |z.im| < 1) :
    (-0.6 : ℝ) ≤ (((σ : ℂ) - 1 + starRingEnd ℂ z)⁻¹).re -
      (1 / Real.sqrt 5) * Complex.stechkinKernel (Real.stechkinSigma₁ σ : ℂ) z := by
  have h := Complex.re_inv_add_conj_sub_ge_neg_three_fifths hσ₁ hσ₂ hz0 hz1 him
  linarith

/-- McCurley–Stechkin lower bound at imaginary part `3 * z.im` on `1 / 2 ≤ z.re ≤ 1`. -/
theorem stechkin_three_t_lemma {σ : ℝ} (hσ : 1 < σ) {z : ℂ} (hz0 : 1 / 2 ≤ z.re)
    (hz1 : z.re ≤ 1) :
    -Real.goldenRatio / Real.sqrt 5 - 2 / 5 ≤
      (((σ : ℂ) + ((3 * z.im : ℝ) : ℂ) * Complex.I - 1 + starRingEnd ℂ z)⁻¹).re -
        (1 / Real.sqrt 5) * Complex.stechkinKernel ((Real.stechkinSigma₁ σ : ℂ) +
          ((3 * z.im : ℝ) : ℂ) * Complex.I) z ∧
      (-1.12361 : ℝ) ≤ -Real.goldenRatio / Real.sqrt 5 - 2 / 5 := by
  refine ⟨Complex.re_inv_add_conj_sub_ge_of_im_eq_three_mul hσ hz0 hz1, ?_⟩
  have h5_lo : (2.2360679 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hgr_hi : Real.goldenRatio < (1.6180340 : ℝ) := by
    have h5_hi : Real.sqrt 5 < (2.2360680 : ℝ) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [Real.goldenRatio]; linarith
  have hdiv : Real.goldenRatio / Real.sqrt 5 ≤ (1.6180340 : ℝ) / 2.2360679 :=
    div_le_div₀ (by norm_num) hgr_hi.le (by norm_num) h5_lo.le
  have hsub : -Real.goldenRatio / Real.sqrt 5 = -(Real.goldenRatio / Real.sqrt 5) := by ring
  linarith [hsub, show (1.6180340 : ℝ) / 2.2360679 + 2 / 5 ≤ 1.12361 by norm_num]

/-- Generalized Stechkin–McCurley digamma difference inequality for `1 < σ < Real.goldenRatio`. -/
theorem digamma_stechkin_diff_bound {σ a t : ℝ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) (ha : 0 ≤ a) (m : ℕ) :
    (Complex.digamma ((σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + (a : ℂ))).re -
      (1 / Real.sqrt 5) * (Complex.digamma ((Real.stechkinSigma₁ σ : ℂ) +
        (m : ℂ) * (t : ℂ) * Complex.I + (a : ℂ))).re ≤
      if m = 0 then
        Real.stechkinKappa * Real.log (Real.goldenRatio + a) +
          1 / (Real.sqrt 5 * (Real.goldenRatio + a))
      else if |t| < 1 then
        (Real.stechkinKappa / 2) * Real.log ((Real.goldenRatio + a) ^ 2 + (m : ℝ) ^ 2) -
          Real.stechkinKappa * ((2 * Real.goldenRatio + 2 * a) /
            ((2 * Real.goldenRatio + 2 * a) ^ 2 + 4 * (m : ℝ) ^ 2)) +
          1 / (2 * (1 + a)) + 1 / (2 * Real.sqrt 5 * (Real.goldenRatio + a))
      else
        Real.stechkinKappa * Real.log ((m : ℝ) * |t|) + (Real.stechkinKappa / 2) *
          Real.log (1 + ((Real.goldenRatio + a) / ((m : ℝ) * t)) ^ 2) +
          1 / (2 * (1 + a)) + 1 / (2 * Real.sqrt 5 * (Real.goldenRatio + a)) :=
  Complex.re_digamma_stechkin_diff_le hσ₁ hσ₂ ha m

/-- Main-plus-error decomposition of the generalized Stechkin–McCurley digamma bound. -/
theorem digamma_stechkin_diff_le_main_add_const {σ k a t : ℝ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) (hk : 0 < k) (ha : 0 ≤ a) (m : ℕ) :
    (Complex.digamma ((σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + (a : ℂ))).re -
      (1 / Real.sqrt 5) * (Complex.digamma ((Real.stechkinSigma₁ σ : ℂ) +
        (m : ℂ) * (t : ℂ) * Complex.I + (a : ℂ))).re ≤
      Real.stechkinGammaMain k a m t + Real.stechkinGammaConst k a m t :=
  Complex.re_digamma_stechkin_diff_le_main_add_const hσ₁ hσ₂ hk ha m

/-! ### Concrete Numerical Bounds and Taylor `exp` Helpers -/

/-- Six-term Taylor lower bound for `Real.exp x` on `0 ≤ x`. -/
theorem exp_ge_sum_six {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 7
  simpa [Finset.sum_range_succ, Nat.factorial] using h

/-- Six-term Taylor upper bound for `Real.exp x` on `0 ≤ x ≤ 1`. -/
theorem exp_le_sum_six {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 * 7 / 4320 := by
  have h := Real.exp_bound' hx0 hx1 (n := 6) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at h
  linarith

/-- Upper bound `Real.log x < m * 0.69314719 + r` via the six-term Taylor polynomial of `exp`. -/
theorem log_lt_of_lt_two_pow_mul_exp {x r : ℝ} (hx : 0 < x) (m : ℕ) (hr : 0 ≤ r)
    (h : x < (2 : ℝ) ^ m *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 / 720)) :
    Real.log x < (m : ℝ) * 0.69314719 + r := by
  have hle : (2 : ℝ) ^ m *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 / 720) ≤
      (2 : ℝ) ^ m * Real.exp r :=
    mul_le_mul_of_nonneg_left (exp_ge_sum_six hr) (by positivity)
  have hl := Real.log_lt_log hx (h.trans_le hle)
  rw [Real.log_mul (by positivity) (Real.exp_pos r).ne', Real.log_pow, Real.log_exp] at hl
  have hl2 : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 0.69314719 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg m)
  linarith

/-- Lower bound `m * 0.69314718 + r < Real.log x` via the six-term Taylor polynomial of `exp`. -/
theorem lt_log_of_two_pow_mul_exp_lt {x r : ℝ} (m : ℕ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h : (2 : ℝ) ^ m *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 * 7 / 4320) < x) :
    (m : ℝ) * 0.69314718 + r < Real.log x := by
  have hle : (2 : ℝ) ^ m * Real.exp r ≤ (2 : ℝ) ^ m *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 * 7 / 4320) :=
    mul_le_mul_of_nonneg_left (exp_le_sum_six hr0 hr1) (by positivity)
  have hl := Real.log_lt_log (mul_pos (by positivity) (Real.exp_pos r)) (hle.trans_lt h)
  rw [Real.log_mul (by positivity) (Real.exp_pos r).ne', Real.log_pow, Real.log_exp] at hl
  have hl2 : (m : ℝ) * 0.69314718 ≤ (m : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg m)
  linarith

/-- Explicit decimal enclosure for `√5`. -/
theorem sqrt_five_bounds : 2.2360679 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.2360680 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Explicit decimal enclosure for `√2`. -/
theorem sqrt_two_bounds : 1.4142135 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4142136 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Explicit decimal enclosure for `Real.goldenRatio`. -/
theorem goldenRatio_bounds :
    1.6180339 < Real.goldenRatio ∧ Real.goldenRatio < 1.6180340 := by
  rcases sqrt_five_bounds with ⟨hlo, hhi⟩
  rw [Real.goldenRatio]
  exact ⟨by linarith, by linarith⟩

/-- Explicit decimal enclosure for `Real.stechkinKappa`. -/
theorem stechkinKappa_bounds :
    0.55278640 < Real.stechkinKappa ∧ Real.stechkinKappa < 0.55278641 := by
  have hlo : (2.23606797 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 5 < (2.23606798 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [Real.stechkinKappa_def]
  have h1 : (1 : ℝ) / 2.23606798 < 1 / Real.sqrt 5 :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) hhi
  have h2 : 1 / Real.sqrt 5 < (1 : ℝ) / 2.23606797 :=
    one_div_lt_one_div_of_lt (by norm_num) hlo
  exact ⟨by linarith [show (0.55278640 : ℝ) ≤ 1 - 1 / 2.23606797 by norm_num],
    by linarith [show (1 : ℝ) - 1 / 2.23606798 ≤ 0.55278641 by norm_num]⟩

/-- Explicit decimal enclosure for `Real.log 2`. -/
theorem log_two_bounds : 0.69314718 < Real.log 2 ∧ Real.log 2 < 0.69314719 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

/-- Explicit decimal enclosure for `Real.log 3`. -/
theorem log_three_bounds : 1.0986122 < Real.log 3 ∧ Real.log 3 < 1.0986123 :=
  ⟨by linarith [Real.log_three_gt_d9], by linarith [Real.log_three_lt_d9]⟩

/-- Explicit decimal enclosure for `Real.log Real.pi`. -/
theorem log_pi_bounds :
    1.1447298 < Real.log Real.pi ∧ Real.log Real.pi < 1.1447299 := by
  have hpi_lo : (3.14159265 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3.14159266 : ℝ) := by linarith [Real.pi_lt_d20]
  have hexp_lo : Real.exp (0.04611759 : ℝ) < (3.14159265 : ℝ) / 3 :=
    (exp_le_sum_six (x := (0.04611759 : ℝ)) (by norm_num) (by norm_num)).trans_lt (by norm_num)
  have hexp_hi : (3.14159266 : ℝ) / 3 < Real.exp (0.04611761 : ℝ) :=
    (by norm_num : (3.14159266 : ℝ) / 3 < _).trans_le
      (exp_ge_sum_six (x := (0.04611761 : ℝ)) (by norm_num))
  have hl := Real.log_lt_log (mul_pos (by norm_num) (Real.exp_pos _))
    (by linarith : (3 : ℝ) * Real.exp 0.04611759 < Real.pi)
  have hu := Real.log_lt_log Real.pi_pos
    (by linarith : Real.pi < (3 : ℝ) * Real.exp 0.04611761)
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl hu
  exact ⟨by linarith [Real.log_three_gt_d9], by linarith [Real.log_three_lt_d9]⟩

/-- Explicit decimal enclosure for `Real.log (2 * Real.pi)`. -/
theorem log_two_pi_bounds :
    1.8378770 < Real.log (2 * Real.pi) ∧ Real.log (2 * Real.pi) < 1.8378771 := by
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero]
  have hpi_lo : (3.1415926535 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3.1415926536 : ℝ) := by linarith [Real.pi_lt_d20]
  have hexp_lo : Real.exp (0.0461175971 : ℝ) < (3.1415926535 : ℝ) / 3 :=
    (exp_le_sum_six (x := (0.0461175971 : ℝ)) (by norm_num) (by norm_num)).trans_lt (by norm_num)
  have hexp_hi : (3.1415926536 : ℝ) / 3 < Real.exp (0.0461175973 : ℝ) :=
    (by norm_num : (3.1415926536 : ℝ) / 3 < _).trans_le
      (exp_ge_sum_six (x := (0.0461175973 : ℝ)) (by norm_num))
  have hl := Real.log_lt_log (mul_pos (by norm_num) (Real.exp_pos _))
    (by linarith : (3 : ℝ) * Real.exp 0.0461175971 < Real.pi)
  have hu := Real.log_lt_log Real.pi_pos
    (by linarith : Real.pi < (3 : ℝ) * Real.exp 0.0461175973)
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl hu
  exact ⟨by linarith [Real.log_two_gt_d9, Real.log_three_gt_d9],
    by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]⟩

/-- Explicit decimal enclosure for `Real.log Real.goldenRatio`. -/
theorem log_goldenRatio_bounds :
    0.4812118 < Real.log Real.goldenRatio ∧ Real.log Real.goldenRatio < 0.4812119 := by
  have h5_lo : (2.236067977 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h5_hi : Real.sqrt 5 < (2.236067978 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hgl : (1.618033988 : ℝ) < Real.goldenRatio := by rw [Real.goldenRatio]; linarith
  have hgu : Real.goldenRatio < (1.618033989 : ℝ) := by rw [Real.goldenRatio]; linarith
  have h85 : Real.log (8 / 5 : ℝ) = 3 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have hexp_lo : Real.exp (0.01120818 : ℝ) < (1.618033988 : ℝ) / (8 / 5) :=
    (exp_le_sum_six (x := (0.01120818 : ℝ)) (by norm_num) (by norm_num)).trans_lt (by norm_num)
  have hexp_hi : (1.618033989 : ℝ) / (8 / 5) < Real.exp (0.01120820 : ℝ) :=
    (by norm_num : (1.618033989 : ℝ) / (8 / 5) < _).trans_le
      (exp_ge_sum_six (x := (0.01120820 : ℝ)) (by norm_num))
  have hl := Real.log_lt_log (mul_pos (by norm_num : (0 : ℝ) < 8 / 5) (Real.exp_pos _))
    (by linarith : (8 / 5 : ℝ) * Real.exp 0.01120818 < Real.goldenRatio)
  have hu := Real.log_lt_log Real.goldenRatio_pos
    (by linarith : Real.goldenRatio < (8 / 5 : ℝ) * Real.exp 0.01120820)
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, h85] at hl hu
  exact ⟨by linarith [Real.log_two_gt_d9, Real.log_five_lt_d9],
    by linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]⟩

/-- Upper bound `Real.stechkinSigma₁ σ < 1.754` for `0 ≤ σ < 1.15`. -/
theorem stechkinSigma₁_lt_of_lt_115 {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ : σ < 1.15) :
    Real.stechkinSigma₁ σ < 1.754 := by
  rw [Real.stechkinSigma₁_def]
  have hsq : σ ^ 2 < 1.15 ^ 2 := by nlinarith
  have hrt : Real.sqrt (1 + 4 * σ ^ 2) < 2.508 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  linarith

/-! ### Zero-Sum Symmetrization and Zero-Isolation on `AnalyticLFunctionData` -/

private lemma entireCompletion_nontrivial_of_strip {d : TauCeti.LFunctions.AnalyticLFunctionData}
    (hp : d.polarOrder = 0) (hM : d.HasMeromorphicContinuation)
    (hz : ∀ ρ : ℂ, d.completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) : ∃ z : ℂ, d.entireCompletion z ≠ 0 := by
  refine ⟨(σ : ℂ), fun h0 ↦ ?_⟩
  rw [d.entireCompletion_eq_completed_of_polarOrder_eq_zero hp hM] at h0
  have hle := (hz (σ : ℂ) h0).2
  rw [Complex.ofReal_re] at hle
  linarith

private lemma mem_completedZeroSupport_one_sub_conj
    {d : TauCeti.LFunctions.AnalyticLFunctionData}
    (hsd : PaperLib.LSeries.IsSelfDualOffZero d) (hM : d.HasMeromorphicContinuation)
    (hfe : d.HasFunctionalEquation) (hne : ∃ z : ℂ, d.entireCompletion z ≠ 0)
    {ρ : ℂ} (hρ : ρ ∈ d.completedZeroSupport) :
    1 - starRingEnd ℂ ρ ∈ d.completedZeroSupport := by
  rw [d.mem_completedZeroSupport_iff hM hne]
  rw [← d.completedZeroMult_pos_iff hM hne, d.completedZeroMult_one_sub hsd hM hfe,
    d.completedZeroMult_conj hsd hM, d.completedZeroMult_pos_iff hM hne]
  exact (d.mem_completedZeroSupport_iff hM hne).mp hρ

private lemma mem_completedZeroSupport_conj
    {d : TauCeti.LFunctions.AnalyticLFunctionData}
    (hsd : PaperLib.LSeries.IsSelfDualOffZero d) (hM : d.HasMeromorphicContinuation)
    (hne : ∃ z : ℂ, d.entireCompletion z ≠ 0)
    {ρ : ℂ} (hρ : ρ ∈ d.completedZeroSupport) :
    starRingEnd ℂ ρ ∈ d.completedZeroSupport := by
  rw [d.mem_completedZeroSupport_iff hM hne]
  rw [← d.completedZeroMult_pos_iff hM hne, d.completedZeroMult_conj hsd hM,
    d.completedZeroMult_pos_iff hM hne]
  exact (d.mem_completedZeroSupport_iff hM hne).mp hρ

private noncomputable def conjReflEquivCompletedZeros
    {d : TauCeti.LFunctions.AnalyticLFunctionData}
    (hsd : PaperLib.LSeries.IsSelfDualOffZero d) (hM : d.HasMeromorphicContinuation)
    (hfe : d.HasFunctionalEquation) (hne : ∃ z : ℂ, d.entireCompletion z ≠ 0) :
    d.completedZeroSupport ≃ d.completedZeroSupport where
  toFun ρ := ⟨1 - starRingEnd ℂ (ρ : ℂ),
    mem_completedZeroSupport_one_sub_conj hsd hM hfe hne ρ.2⟩
  invFun ρ := ⟨1 - starRingEnd ℂ (ρ : ℂ),
    mem_completedZeroSupport_one_sub_conj hsd hM hfe hne ρ.2⟩
  left_inv ρ := by ext; simp
  right_inv ρ := by ext; simp

private lemma summable_completedZero_stechkinKernel
    {d : TauCeti.LFunctions.AnalyticLFunctionData}
    (hp : d.polarOrder = 0) (hsd : PaperLib.LSeries.IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    (hord : TauCeti.OrderLE d.entireCompletion 1)
    (hz : ∀ ρ : ℂ, d.completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun ρ : d.completedZeroSupport ↦
      (d.completedZeroMult ρ : ℝ) * Complex.stechkinKernel s (ρ : ℂ)) := by
  have hne : ∃ z : ℂ, d.entireCompletion z ≠ 0 := by
    refine ⟨s, fun h0 ↦ ?_⟩
    rw [d.entireCompletion_eq_completed_of_polarOrder_eq_zero hp hM] at h0
    linarith [(hz s h0).2]
  have h1 := d.summable_completedZeroMult_mul_re_inv_sub hp hsd hM hfe hord hz hs
  let e := conjReflEquivCompletedZeros hsd hM hfe hne
  have h2 : Summable (fun ρ : d.completedZeroSupport ↦
      (d.completedZeroMult ρ : ℝ) * ((s - 1 + starRingEnd ℂ (ρ : ℂ))⁻¹).re) := by
    refine (h1.comp_injective e.injective).congr fun ρ ↦ ?_
    dsimp only [Function.comp_apply, e, conjReflEquivCompletedZeros]
    change (d.completedZeroMult (1 - starRingEnd ℂ (ρ : ℂ)) : ℝ) *
        ((s - (1 - starRingEnd ℂ (ρ : ℂ)))⁻¹).re =
      (d.completedZeroMult (ρ : ℂ) : ℝ) * ((s - 1 + starRingEnd ℂ (ρ : ℂ))⁻¹).re
    rw [d.completedZeroMult_one_sub hsd hM hfe, d.completedZeroMult_conj hsd hM]
    have hsub : s - (1 - starRingEnd ℂ (ρ : ℂ)) = s - 1 + starRingEnd ℂ (ρ : ℂ) := by ring
    rw [hsub]
  refine (h1.add h2).congr fun ρ ↦ ?_
  rw [Complex.stechkinKernel_def, Complex.add_re, mul_add]

/-- Symmetrized Stechkin difference over `d.completedZeroSupport`. -/
theorem completedZero_stechkin_tsum_eq {d : TauCeti.LFunctions.AnalyticLFunctionData}
    (hp : d.polarOrder = 0) (hsd : PaperLib.LSeries.IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    (hord : TauCeti.OrderLE d.entireCompletion 1)
    (hz : ∀ ρ : ℂ, d.completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    (∑' ρ : d.completedZeroSupport,
        (d.completedZeroMult ρ : ℝ) *
          (((σ : ℂ) + (t : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) -
      (1 / Real.sqrt 5) * (∑' ρ : d.completedZeroSupport,
        (d.completedZeroMult ρ : ℝ) *
          (((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) =
      (1 / 2 : ℝ) * ∑' ρ : d.completedZeroSupport,
        (d.completedZeroMult ρ : ℝ) *
          (Complex.stechkinKernel ((σ : ℂ) + (t : ℂ) * Complex.I) (ρ : ℂ) -
            (1 / Real.sqrt 5) *
              Complex.stechkinKernel
                ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I) (ρ : ℂ)) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  set s₁ : ℂ := (Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I
  have hs : 1 < s.re := by simp [s, hσ]
  have hs₁ : 1 < s₁.re := by
    simp only [s₁, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, zero_mul,
      sub_self, add_zero]
    exact lt_trans hσ (Real.lt_stechkinSigma₁ σ)
  have hne := entireCompletion_nontrivial_of_strip hp hM hz hσ
  let e := conjReflEquivCompletedZeros hsd hM hfe hne
  have hsum_single : ∀ {w : ℂ}, 1 < w.re →
      ∑' ρ : d.completedZeroSupport, (d.completedZeroMult ρ : ℝ) * ((w - (ρ : ℂ))⁻¹).re =
        (1 / 2 : ℝ) * ∑' ρ : d.completedZeroSupport,
          (d.completedZeroMult ρ : ℝ) * Complex.stechkinKernel w (ρ : ℂ) := by
    intro w hw
    have ha := d.summable_completedZeroMult_mul_re_inv_sub hp hsd hM hfe hord hz hw
    have hb : Summable (fun ρ : d.completedZeroSupport ↦
        (d.completedZeroMult ρ : ℝ) * ((w - 1 + starRingEnd ℂ (ρ : ℂ))⁻¹).re) := by
      refine (ha.comp_injective e.injective).congr fun ρ ↦ ?_
      dsimp only [Function.comp_apply, e, conjReflEquivCompletedZeros]
      change (d.completedZeroMult (1 - starRingEnd ℂ (ρ : ℂ)) : ℝ) *
          ((w - (1 - starRingEnd ℂ (ρ : ℂ)))⁻¹).re =
        (d.completedZeroMult (ρ : ℂ) : ℝ) * ((w - 1 + starRingEnd ℂ (ρ : ℂ))⁻¹).re
      rw [d.completedZeroMult_one_sub hsd hM hfe, d.completedZeroMult_conj hsd hM]
      have hsub : w - (1 - starRingEnd ℂ (ρ : ℂ)) = w - 1 + starRingEnd ℂ (ρ : ℂ) := by ring
      rw [hsub]
    have heq : ∑' ρ : d.completedZeroSupport,
          (d.completedZeroMult ρ : ℝ) * ((w - 1 + starRingEnd ℂ (ρ : ℂ))⁻¹).re =
        ∑' ρ : d.completedZeroSupport,
          (d.completedZeroMult ρ : ℝ) * ((w - (ρ : ℂ))⁻¹).re := by
      rw [← e.tsum_eq (fun ρ : d.completedZeroSupport ↦
        (d.completedZeroMult ρ : ℝ) * ((w - (ρ : ℂ))⁻¹).re)]
      congr 1; funext ρ
      dsimp only [e, conjReflEquivCompletedZeros]
      change (d.completedZeroMult (ρ : ℂ) : ℝ) * ((w - 1 + starRingEnd ℂ (ρ : ℂ))⁻¹).re =
        (d.completedZeroMult (1 - starRingEnd ℂ (ρ : ℂ)) : ℝ) *
          ((w - (1 - starRingEnd ℂ (ρ : ℂ)))⁻¹).re
      rw [d.completedZeroMult_one_sub hsd hM hfe, d.completedZeroMult_conj hsd hM]
      have hsub : w - (1 - starRingEnd ℂ (ρ : ℂ)) = w - 1 + starRingEnd ℂ (ρ : ℂ) := by ring
      rw [hsub]
    have hadd : ∑' ρ : d.completedZeroSupport,
          (d.completedZeroMult ρ : ℝ) * Complex.stechkinKernel w (ρ : ℂ) =
        2 * ∑' ρ : d.completedZeroSupport,
          (d.completedZeroMult ρ : ℝ) * ((w - (ρ : ℂ))⁻¹).re := by
      have hcongr : ∑' ρ : d.completedZeroSupport,
            (d.completedZeroMult ρ : ℝ) * Complex.stechkinKernel w (ρ : ℂ) =
          ∑' ρ : d.completedZeroSupport,
            ((d.completedZeroMult ρ : ℝ) * ((w - (ρ : ℂ))⁻¹).re +
              (d.completedZeroMult ρ : ℝ) * ((w - 1 + starRingEnd ℂ (ρ : ℂ))⁻¹).re) := by
        congr 1; funext ρ; rw [Complex.stechkinKernel_def, Complex.add_re, mul_add]
      rw [hcongr, ha.tsum_add hb, heq]; ring
    linarith
  rw [hsum_single hs, hsum_single hs₁]
  have hk := summable_completedZero_stechkinKernel hp hsd hM hfe hord hz hs
  have hk₁ := summable_completedZero_stechkinKernel hp hsd hM hfe hord hz hs₁
  have hts : (∑' ρ : d.completedZeroSupport,
        (d.completedZeroMult ρ : ℝ) * Complex.stechkinKernel s (ρ : ℂ)) -
      (1 / Real.sqrt 5) * (∑' ρ : d.completedZeroSupport,
        (d.completedZeroMult ρ : ℝ) * Complex.stechkinKernel s₁ (ρ : ℂ)) =
      ∑' ρ : d.completedZeroSupport,
        (d.completedZeroMult ρ : ℝ) *
          (Complex.stechkinKernel s (ρ : ℂ) -
            (1 / Real.sqrt 5) * Complex.stechkinKernel s₁ (ρ : ℂ)) := by
    rw [← tsum_mul_left, ← hk.tsum_sub (hk₁.mul_left (1 / Real.sqrt 5))]
    congr 1; funext ρ; ring
  linarith

private lemma completedZero_stechkin_summable_and_nonneg
    {d : TauCeti.LFunctions.AnalyticLFunctionData}
    (hp : d.polarOrder = 0) (hsd : PaperLib.LSeries.IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    (hord : TauCeti.OrderLE d.entireCompletion 1)
    (hz : ∀ ρ : ℂ, d.completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let s₁ : ℂ := (Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I
    let f : d.completedZeroSupport → ℝ := fun ρ ↦
      (d.completedZeroMult ρ : ℝ) *
        (Complex.stechkinKernel s (ρ : ℂ) -
          (1 / Real.sqrt 5) * Complex.stechkinKernel s₁ (ρ : ℂ))
    Summable f ∧ ∀ ρ, 0 ≤ f ρ := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  set s₁ : ℂ := (Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I
  have hs : 1 < s.re := by simp [s, hσ]
  have hs₁ : 1 < s₁.re := by
    simp only [s₁, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, zero_mul,
      sub_self, add_zero]
    exact lt_trans hσ (Real.lt_stechkinSigma₁ σ)
  have hne := entireCompletion_nontrivial_of_strip hp hM hz hσ
  have hk := summable_completedZero_stechkinKernel hp hsd hM hfe hord hz hs
  have hk₁ := (summable_completedZero_stechkinKernel hp hsd hM hfe hord hz hs₁).mul_left
    (1 / Real.sqrt 5)
  have hsum : Summable (fun ρ : d.completedZeroSupport ↦
      (d.completedZeroMult ρ : ℝ) *
        (Complex.stechkinKernel s (ρ : ℂ) -
          (1 / Real.sqrt 5) * Complex.stechkinKernel s₁ (ρ : ℂ))) := by
    refine (hk.sub hk₁).congr fun ρ ↦ ?_; ring
  refine ⟨hsum, fun ρ ↦ ?_⟩
  have hmem := (d.mem_completedZeroSupport_iff hM hne).mp ρ.2
  rw [d.entireCompletion_eq_completed_of_polarOrder_eq_zero hp hM] at hmem
  have hstrip := hz (ρ : ℂ) hmem
  exact mul_nonneg (Nat.cast_nonneg _) (stechkin_lemma_a hσ hstrip.1 hstrip.2)

/-- Nonpositivity of the negated Stechkin zero sum on `d.completedZeroSupport`. -/
theorem neg_completedZero_stechkin_tsum_le_zero {d : TauCeti.LFunctions.AnalyticLFunctionData}
    (hp : d.polarOrder = 0) (hsd : PaperLib.LSeries.IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    (hord : TauCeti.OrderLE d.entireCompletion 1)
    (hz : ∀ ρ : ℂ, d.completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    -((∑' ρ : d.completedZeroSupport,
          (d.completedZeroMult ρ : ℝ) *
            (((σ : ℂ) + (t : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) -
        (1 / Real.sqrt 5) * (∑' ρ : d.completedZeroSupport,
          (d.completedZeroMult ρ : ℝ) *
            (((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re)) ≤ 0 := by
  rw [completedZero_stechkin_tsum_eq hp hsd hM hfe hord hz hσ t]
  have ⟨_, hnn⟩ := completedZero_stechkin_summable_and_nonneg hp hsd hM hfe hord hz hσ t
  have hts : 0 ≤ ∑' ρ : d.completedZeroSupport, (d.completedZeroMult ρ : ℝ) *
      (Complex.stechkinKernel ((σ : ℂ) + (t : ℂ) * Complex.I) (ρ : ℂ) -
        (1 / Real.sqrt 5) *
          Complex.stechkinKernel ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I) (ρ : ℂ)) :=
    tsum_nonneg hnn
  linarith

/-- Single-zero isolation for `d.completed ρ₀ = 0` with `1 / 2 < ρ₀.re`. -/
theorem neg_completedZero_stechkin_tsum_le_neg_single
    {d : TauCeti.LFunctions.AnalyticLFunctionData}
    (hp : d.polarOrder = 0) (hsd : PaperLib.LSeries.IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    (hord : TauCeti.OrderLE d.entireCompletion 1)
    (hz : ∀ ρ : ℂ, d.completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) {ρ₀ : ℂ} (hρ₀ : d.completed ρ₀ = 0)
    (hre : 1 / 2 < ρ₀.re) :
    -((∑' ρ : d.completedZeroSupport,
          (d.completedZeroMult ρ : ℝ) *
            (((σ : ℂ) + (t : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) -
        (1 / Real.sqrt 5) * (∑' ρ : d.completedZeroSupport,
          (d.completedZeroMult ρ : ℝ) *
            (((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re)) ≤
      -(Complex.stechkinKernel ((σ : ℂ) + (t : ℂ) * Complex.I) ρ₀ -
        (1 / Real.sqrt 5) * Complex.stechkinKernel
          ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I) ρ₀) := by
  rw [completedZero_stechkin_tsum_eq hp hsd hM hfe hord hz hσ t]
  have hne := entireCompletion_nontrivial_of_strip hp hM hz hσ
  have hent := d.entireCompletion_eq_completed_of_polarOrder_eq_zero hp hM
  have hmem₀ : ρ₀ ∈ d.completedZeroSupport :=
    (d.mem_completedZeroSupport_iff hM hne).mpr (hent ▸ hρ₀)
  have hmem₁ := mem_completedZeroSupport_one_sub_conj hsd hM hfe hne hmem₀
  let x₀ : d.completedZeroSupport := ⟨ρ₀, hmem₀⟩
  let x₁ : d.completedZeroSupport := ⟨1 - starRingEnd ℂ ρ₀, hmem₁⟩
  have hne_x : x₀ ≠ x₁ := by
    intro heq
    have hre_eq := congrArg (fun x : d.completedZeroSupport ↦ (x : ℂ).re) heq
    simp only [x₀, x₁, Complex.sub_re, Complex.one_re, Complex.conj_re] at hre_eq
    linarith
  have ⟨hsum, hnn⟩ := completedZero_stechkin_summable_and_nonneg hp hsd hM hfe hord hz hσ t
  set f : d.completedZeroSupport → ℝ := fun ρ ↦
    (d.completedZeroMult ρ : ℝ) *
      (Complex.stechkinKernel ((σ : ℂ) + (t : ℂ) * Complex.I) (ρ : ℂ) -
        (1 / Real.sqrt 5) * Complex.stechkinKernel
          ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I) (ρ : ℂ))
  have hfin : ∑ x ∈ ({x₀, x₁} : Finset d.completedZeroSupport), f x ≤ ∑' x, f x :=
    hsum.sum_le_tsum {x₀, x₁} (fun x _ ↦ hnn x)
  rw [Finset.sum_pair hne_x] at hfin
  have hm₀ : (1 : ℝ) ≤ d.completedZeroMult ρ₀ := by
    exact_mod_cast (d.completedZeroMult_pos_iff hM hne).mpr (hent ▸ hρ₀)
  have hm₁ : (1 : ℝ) ≤ d.completedZeroMult (1 - starRingEnd ℂ ρ₀) := by
    rw [d.completedZeroMult_one_sub hsd hM hfe, d.completedZeroMult_conj hsd hM]; exact hm₀
  have hstrip := hz ρ₀ hρ₀
  have hker := stechkin_lemma_a (t := t) hσ hstrip.1 hstrip.2
  have hker₁ : Complex.stechkinKernel ((σ : ℂ) + (t : ℂ) * Complex.I) (1 - starRingEnd ℂ ρ₀) -
      (1 / Real.sqrt 5) * Complex.stechkinKernel
        ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I) (1 - starRingEnd ℂ ρ₀) =
      Complex.stechkinKernel ((σ : ℂ) + (t : ℂ) * Complex.I) ρ₀ -
        (1 / Real.sqrt 5) * Complex.stechkinKernel
          ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I) ρ₀ := by
    rw [Complex.stechkinKernel_one_sub_conj, Complex.stechkinKernel_one_sub_conj]
  have hf0 : Complex.stechkinKernel ((σ : ℂ) + (t : ℂ) * Complex.I) ρ₀ -
      (1 / Real.sqrt 5) * Complex.stechkinKernel
        ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I) ρ₀ ≤ f x₀ :=
    le_mul_of_one_le_left hker hm₀
  have hf1 : Complex.stechkinKernel ((σ : ℂ) + (t : ℂ) * Complex.I) ρ₀ -
      (1 / Real.sqrt 5) * Complex.stechkinKernel
        ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I) ρ₀ ≤ f x₁ := by
    dsimp only [f, x₁]; rw [hker₁]; exact le_mul_of_one_le_left hker hm₁
  linarith

/-- Conjugate-pair zero isolation at `t = 0` when `ρ₀.im ≠ 0` or `2 ≤ d.completedZeroMult ρ₀`. -/
theorem neg_completedZero_stechkin_tsum_le_neg_pair_of_im_ne_zero_or_two_le
    {d : TauCeti.LFunctions.AnalyticLFunctionData}
    (hp : d.polarOrder = 0) (hsd : PaperLib.LSeries.IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    (hord : TauCeti.OrderLE d.entireCompletion 1)
    (hz : ∀ ρ : ℂ, d.completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) {ρ₀ : ℂ} (hρ₀ : d.completed ρ₀ = 0) (hre : 1 / 2 < ρ₀.re)
    (hcase : ρ₀.im ≠ 0 ∨ 2 ≤ d.completedZeroMult ρ₀) :
    -((∑' ρ : d.completedZeroSupport,
          (d.completedZeroMult ρ : ℝ) * (((σ : ℂ) - (ρ : ℂ))⁻¹).re) -
        (1 / Real.sqrt 5) * (∑' ρ : d.completedZeroSupport,
          (d.completedZeroMult ρ : ℝ) *
            (((Real.stechkinSigma₁ σ : ℂ) - (ρ : ℂ))⁻¹).re)) ≤
      -((Complex.stechkinKernel (σ : ℂ) ρ₀ -
          (1 / Real.sqrt 5) * Complex.stechkinKernel (Real.stechkinSigma₁ σ : ℂ) ρ₀) +
        (Complex.stechkinKernel (σ : ℂ) (starRingEnd ℂ ρ₀) -
          (1 / Real.sqrt 5) *
            Complex.stechkinKernel (Real.stechkinSigma₁ σ : ℂ) (starRingEnd ℂ ρ₀))) := by
  have hts0 := completedZero_stechkin_tsum_eq hp hsd hM hfe hord hz hσ 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hts0
  rw [hts0]
  have ⟨hsum, hnn⟩ := completedZero_stechkin_summable_and_nonneg hp hsd hM hfe hord hz hσ 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hsum hnn
  have hne := entireCompletion_nontrivial_of_strip hp hM hz hσ
  have hent := d.entireCompletion_eq_completed_of_polarOrder_eq_zero hp hM
  have hmem₀ : ρ₀ ∈ d.completedZeroSupport :=
    (d.mem_completedZeroSupport_iff hM hne).mpr (hent ▸ hρ₀)
  have hmem₁ := mem_completedZeroSupport_one_sub_conj hsd hM hfe hne hmem₀
  let x₀ : d.completedZeroSupport := ⟨ρ₀, hmem₀⟩
  let x₁ : d.completedZeroSupport := ⟨1 - starRingEnd ℂ ρ₀, hmem₁⟩
  have hx₀₁ : x₀ ≠ x₁ := fun heq ↦ by
    have hre_eq := congrArg (fun x : d.completedZeroSupport ↦ (x : ℂ).re) heq
    simp only [x₀, x₁, Complex.sub_re, Complex.one_re, Complex.conj_re] at hre_eq; linarith
  set D : ℂ → ℝ := fun z ↦ Complex.stechkinKernel (σ : ℂ) z -
    (1 / Real.sqrt 5) * Complex.stechkinKernel (Real.stechkinSigma₁ σ : ℂ) z
  have hD_nn : ∀ {z : ℂ}, 0 ≤ z.re → z.re ≤ 1 → 0 ≤ D z := fun h0 h1 ↦ by
    simpa [D] using stechkin_lemma_a (t := 0) hσ h0 h1
  have hD_refl : ∀ z : ℂ, D (1 - starRingEnd ℂ z) = D z := fun z ↦ by
    dsimp only [D]; rw [Complex.stechkinKernel_one_sub_conj, Complex.stechkinKernel_one_sub_conj]
  have hstrip := hz ρ₀ hρ₀
  have hD0 : 0 ≤ D ρ₀ := hD_nn hstrip.1 hstrip.2
  have hDc : 0 ≤ D (starRingEnd ℂ ρ₀) :=
    hD_nn (by rw [Complex.conj_re]; exact hstrip.1) (by rw [Complex.conj_re]; exact hstrip.2)
  have hm₀ : (1 : ℝ) ≤ d.completedZeroMult ρ₀ := by
    exact_mod_cast (d.completedZeroMult_pos_iff hM hne).mpr (hent ▸ hρ₀)
  set f : d.completedZeroSupport → ℝ := fun ρ ↦ (d.completedZeroMult ρ : ℝ) * D (ρ : ℂ)
  by_cases him : ρ₀.im ≠ 0
  · have hmem_c := mem_completedZeroSupport_conj hsd hM hne hmem₀
    have hmem_c1 := mem_completedZeroSupport_one_sub_conj hsd hM hfe hne hmem_c
    let y₀ : d.completedZeroSupport := ⟨starRingEnd ℂ ρ₀, hmem_c⟩
    let y₁ : d.completedZeroSupport := ⟨1 - starRingEnd ℂ (starRingEnd ℂ ρ₀), hmem_c1⟩
    have hy₀₁ : y₀ ≠ y₁ := fun heq ↦ by
      have hre_eq := congrArg (fun x : d.completedZeroSupport ↦ (x : ℂ).re) heq
      simp only [y₀, y₁, Complex.sub_re, Complex.one_re, Complex.conj_re] at hre_eq; linarith
    have hx₀y₀ : x₀ ≠ y₀ := fun heq ↦ by
      have him_eq := congrArg (fun x : d.completedZeroSupport ↦ (x : ℂ).im) heq
      simp only [x₀, y₀, Complex.conj_im] at him_eq; exact him (by linarith)
    have hx₀y₁ : x₀ ≠ y₁ := fun heq ↦ by
      have hre_eq := congrArg (fun x : d.completedZeroSupport ↦ (x : ℂ).re) heq
      simp only [x₀, y₁, Complex.sub_re, Complex.one_re, Complex.conj_re] at hre_eq; linarith
    have hx₁y₀ : x₁ ≠ y₀ := fun heq ↦ by
      have hre_eq := congrArg (fun x : d.completedZeroSupport ↦ (x : ℂ).re) heq
      simp only [x₁, y₀, Complex.sub_re, Complex.one_re, Complex.conj_re] at hre_eq; linarith
    have hx₁y₁ : x₁ ≠ y₁ := fun heq ↦ by
      have him_eq := congrArg (fun x : d.completedZeroSupport ↦ (x : ℂ).im) heq
      simp only [x₁, y₁, Complex.sub_im, Complex.one_im, Complex.conj_im,
        RingHomCompTriple.comp_apply, RingHom.id_apply] at him_eq
      exact him (by linarith)
    let S : Finset d.completedZeroSupport := {x₀, x₁, y₀, y₁}
    have hfin := hsum.sum_le_tsum S (fun x _ ↦ hnn x)
    have hS : ∑ x ∈ S, f x = f x₀ + f x₁ + f y₀ + f y₁ := by
      simp only [S]
      rw [Finset.sum_insert (by simp [hx₀₁, hx₀y₀, hx₀y₁]),
        Finset.sum_insert (by simp [hx₁y₀, hx₁y₁]), Finset.sum_pair hy₀₁]
      ring
    have hm₁ : (1 : ℝ) ≤ d.completedZeroMult (1 - starRingEnd ℂ ρ₀) := by
      rw [d.completedZeroMult_one_sub hsd hM hfe, d.completedZeroMult_conj hsd hM]; exact hm₀
    have hmc : (1 : ℝ) ≤ d.completedZeroMult (starRingEnd ℂ ρ₀) := by
      rw [d.completedZeroMult_conj hsd hM]; exact hm₀
    have hmc1 : (1 : ℝ) ≤ d.completedZeroMult (1 - starRingEnd ℂ (starRingEnd ℂ ρ₀)) := by
      rw [d.completedZeroMult_one_sub hsd hM hfe, d.completedZeroMult_conj hsd hM,
        d.completedZeroMult_conj hsd hM]; exact hm₀
    have hf_x0 : D ρ₀ ≤ f x₀ := le_mul_of_one_le_left hD0 hm₀
    have hf_x1 : D ρ₀ ≤ f x₁ := by
      dsimp [f, x₁]; rw [hD_refl]; exact le_mul_of_one_le_left hD0 hm₁
    have hf_y0 : D (starRingEnd ℂ ρ₀) ≤ f y₀ := le_mul_of_one_le_left hDc hmc
    have hf_y1 : D (starRingEnd ℂ ρ₀) ≤ f y₁ := by
      dsimp [f, y₁]; rw [hD_refl]; exact le_mul_of_one_le_left hDc hmc1
    linarith
  · push Not at him
    have hm2 : 2 ≤ d.completedZeroMult ρ₀ := hcase.resolve_left (not_not.mpr him)
    have hfin := hsum.sum_le_tsum ({x₀, x₁} : Finset d.completedZeroSupport) (fun x _ ↦ hnn x)
    rw [Finset.sum_pair hx₀₁] at hfin
    have hm2r : (2 : ℝ) ≤ d.completedZeroMult ρ₀ := by exact_mod_cast hm2
    have hm12r : (2 : ℝ) ≤ d.completedZeroMult (1 - starRingEnd ℂ ρ₀) := by
      rw [d.completedZeroMult_one_sub hsd hM hfe, d.completedZeroMult_conj hsd hM]; exact hm2r
    have hf_x0 : 2 * D ρ₀ ≤ f x₀ := mul_le_mul_of_nonneg_right hm2r hD0
    have hf_x1 : 2 * D ρ₀ ≤ f x₁ := by
      dsimp [f, x₁]; rw [hD_refl]; exact mul_le_mul_of_nonneg_right hm12r hD0
    have hc : starRingEnd ℂ ρ₀ = ρ₀ := Complex.ext rfl (by simp [him])
    rw [hc]
    linarith

end Papers.arxiv_2509_20873
