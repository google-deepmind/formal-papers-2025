module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Sieve.BombieriVinogradov
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2511_09365.DiophantineBasic
import Papers.arxiv_2511_09365.PrimeExpSumsMinor
import TauCeti.Data.Int.GCD

/-!
# Log-Free Polynomial Exponential Sum Estimates Over the Primes

This module proves the log-free rational-approximation estimates for monomial exponential sums
weighted by the von Mangoldt function and over short intervals of primes, together with an
explicit counterexample to the literal positive-exponent typo in the printed statement of the
von Mangoldt Weyl lemma, all under standard Lean axioms.

## Main declarations

* `log_free_weyl_erratum_counterexample`: disproves the literal positive-exponent bound
  $\|\theta q\|_{\mathbb{R}/\mathbb{Z}} \le \varepsilon^{C_2} X^{-m}$ at $m = 1$.
* `log_free_weyl`: repaired log-free Weyl estimate for $\sum_{n \le X} \Lambda(n) e(n^m \theta)$
  via Siegel--Walfisz major-arc asymptotics, reduced-residue Gauss sum decay, and 1D log-free
  Weyl approximation.
* `mem_Ico_ceil_filter_prime`: characterization of primes in $[X, (1 + \eta) X)$.
* `log_free_weyl_two`: log-free Weyl estimate for short-interval prime sums
  $\sum_{X \le p < (1 + \eta) X} e(p^m \theta)$ via discrete partial summation from `log_free_weyl`.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Appendix B
(`\label{appC}`, lines 1069--1105):
* `\label{log-free-weyl}`: `log_free_weyl` and
  `log_free_weyl_erratum_counterexample`.
* `\label{log-free-weyl-2}`: `log_free_weyl_two`.

## Formalization Notes

* In `\label{log-free-weyl}` (`\label{log-free-0}`, line 1076 of `arXiv:2511.09365v2`), the
  approximation bound is printed as $\|\theta q\|_{\mathbb{R}/\mathbb{Z}} \le \varepsilon^{O_m(1)}
  X^{-m}$ with a missing minus sign in the exponent of $\varepsilon$ (whereas `\label{with-logs}`
  on line 1082 and line 1085 show $\eta X^m \ll \varepsilon^{-1}$). This literal positive exponent
  fails already at $m = 1$ (`log_free_weyl_erratum_counterexample`) and is repaired to
  $\varepsilon^{-C} X^{-m}$ in `log_free_weyl`.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 1. Discrete Abel Summation and Chebyshev Partial-Sum Helpers -/

private lemma sum_Icc_one_abel (N : ℕ) (c g : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N, c n * g n =
      (∑ n ∈ Finset.Icc 1 N, c n) * g N +
        ∑ k ∈ Finset.Icc 1 (N - 1), (∑ n ∈ Finset.Icc 1 k, c n) * (g k - g (k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hIcc1 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hL : ∑ n ∈ Finset.Icc 1 (N + 1), c n * g n =
          c (N + 1) * g (N + 1) + ∑ n ∈ Finset.Icc 1 N, c n * g n := by
        rw [hIcc1, Finset.sum_insert (by simp)]
      have hC : ∑ n ∈ Finset.Icc 1 (N + 1), c n = c (N + 1) + ∑ n ∈ Finset.Icc 1 N, c n := by
        rw [hIcc1, Finset.sum_insert (by simp)]
      have hR : ∑ k ∈ Finset.Icc 1 (N + 1 - 1), (∑ n ∈ Finset.Icc 1 k, c n) * (g k - g (k + 1)) =
          (∑ n ∈ Finset.Icc 1 N, c n) * (g N - g (N + 1)) +
            ∑ k ∈ Finset.Icc 1 (N - 1), (∑ n ∈ Finset.Icc 1 k, c n) * (g k - g (k + 1)) := by
        conv_lhs => rw [Nat.add_sub_cancel, hIcc2,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      rw [hL, ih, hC, hR]; ring

private lemma norm_sum_Icc_one_real_mul_le (N : ℕ) (c : ℕ → ℝ) (g : ℕ → ℂ) (hgN : ‖g N‖ ≤ 1) :
    ‖∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * g n‖ ≤
      |∑ n ∈ Finset.Icc 1 N, c n| +
        ∑ k ∈ Finset.Icc 1 (N - 1), |∑ n ∈ Finset.Icc 1 k, c n| * ‖g k - g (k + 1)‖ := by
  have hab := sum_Icc_one_abel N (fun n ↦ (c n : ℂ)) g
  simp only [← Complex.ofReal_sum] at hab; rw [hab]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hgN
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma sum_Icc_abel_sub {M K : ℕ} (hM : 1 ≤ M) (hMK : M ≤ K) (S : ℕ → ℂ) (w : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc M K, (S n - S (n - 1)) * (w n : ℂ) =
      S K * (w K : ℂ) - S (M - 1) * (w M : ℂ) +
        ∑ n ∈ Finset.Icc M (K - 1), S n * (((w n - w (n + 1)) : ℝ) : ℂ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMK; clear hMK
  induction d with
  | zero =>
    rw [show M + 0 - 1 = M - 1 by omega, Finset.Icc_eq_empty_of_lt (by omega : M - 1 < M)]
    simp [sub_mul]
  | succ d ih =>
    have hIcc1 : Finset.Icc M (M + (d + 1)) = insert (M + d + 1) (Finset.Icc M (M + d)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc M (M + d) = insert (M + d) (Finset.Icc M (M + d - 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hR : ∑ n ∈ Finset.Icc M (M + (d + 1) - 1), S n * (((w n - w (n + 1)) : ℝ) : ℂ) =
        S (M + d) * (((w (M + d) - w (M + d + 1)) : ℝ) : ℂ) +
          ∑ n ∈ Finset.Icc M (M + d - 1), S n * (((w n - w (n + 1)) : ℝ) : ℂ) := by
      rw [show M + (d + 1) - 1 = M + d by omega, hIcc2,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [hIcc1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, hR,
      show M + d + 1 - 1 = M + d by omega, show M + (d + 1) = M + d + 1 by omega]
    push_cast; ring

private lemma sum_Icc_telescoping_sub {M K : ℕ} (hM : 1 ≤ M) (hMK : M ≤ K) (w : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc M (K - 1), (w n - w (n + 1)) = w M - w K := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMK; clear hMK
  induction d with
  | zero =>
    rw [show M + 0 - 1 = M - 1 by omega, Finset.Icc_eq_empty_of_lt (by omega : M - 1 < M)]; simp
  | succ d ih =>
    have hIcc : Finset.Icc M (M + (d + 1) - 1) = insert (M + d) (Finset.Icc M (M + d - 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      show M + (d + 1) = M + d + 1 by omega]; ring

private lemma sum_Icc_one_vonMangoldt_eq_psi (k : ℕ) :
    ∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n = Chebyshev.psi (k : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  have hIcc : Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]

/-! ### 2. Counterexample to the Literal Positive Exponent in Lemma B.1 -/

private lemma geom_sum_Icc_one (z : ℂ) (N : ℕ) :
    (z - 1) * ∑ n ∈ Finset.Icc 1 N, z ^ n = z * (z ^ N - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]; ring

private lemma stdExp_three_halves : CircleMethod.stdExp (3 / 2 : ℝ) = -1 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + ((1 : ℤ) : ℝ) by norm_num, CircleMethod.stdExp_add_intCast,
    CircleMethod.stdExp_def,
    show 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]

private lemma norm_sum_Icc_stdExp_three_div_two_N_ge {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) / 6 ≤ ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * (3 / (2 * (N : ℝ))))‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set θ : ℝ := 3 / (2 * (N : ℝ)); set z : ℂ := CircleMethod.stdExp θ
  have hsum_z : ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * θ) =
      ∑ n ∈ Finset.Icc 1 N, z ^ n :=
    Finset.sum_congr rfl fun n _ ↦ CircleMethod.stdExp_nat_mul n θ
  rw [hsum_z]
  have hzN : z ^ N = -1 := by
    rw [← CircleMethod.stdExp_nat_mul,
      show (N : ℝ) * θ = (3 / 2 : ℝ) by dsimp [θ]; field_simp [hN_pos.ne'], stdExp_three_halves]
  have hprod : ‖z - 1‖ * ‖∑ n ∈ Finset.Icc 1 N, z ^ n‖ = 2 := by
    rw [← norm_mul, geom_sum_Icc_one, hzN, show (-1 : ℂ) - 1 = -2 by norm_num,
      mul_neg, norm_neg, norm_mul, CircleMethod.norm_stdExp, one_mul, Complex.norm_ofNat]
  have hz_sub : ‖z - 1‖ ≤ 12 / (N : ℝ) := by
    have h1 : ‖z - 1‖ ≤ 2 * Real.pi * |θ| := by
      simpa [z, CircleMethod.stdExp_zero] using CircleMethod.norm_stdExp_sub_stdExp_le θ 0
    rw [abs_of_pos (by dsimp [θ]; positivity)] at h1
    have h2 : 2 * Real.pi * θ = 3 * Real.pi / (N : ℝ) := by dsimp [θ]; field_simp [hN_pos.ne']
    exact h1.trans (h2.trans_le
      (div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hN_pos.le))
  have hmul := mul_le_mul_of_nonneg_right hz_sub (norm_nonneg (∑ n ∈ Finset.Icc 1 N, z ^ n))
  rw [hprod, div_mul_eq_mul_div, le_div_iff₀ hN_pos] at hmul; linarith

/-- Explicit counterexample showing that the literal positive exponent $\varepsilon^{C_2} X^{-m}$
in the printed statement of the log-free von Mangoldt Weyl lemma fails already at $m = 1$. -/
theorem log_free_weyl_erratum_counterexample (C₁ C₂ : ℝ) (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ X ≥ (2 : ℝ), ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∃ θ : ℝ,
      ε * X ≤ ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) ^ 1 * θ)‖ ∧
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ ε ^ (-C₁) →
        ¬ (Real.distInt (θ * (q : ℝ)) ≤ ε ^ C₂ * (X ^ 1)⁻¹) := by
  obtain ⟨C_pnt, hC_pnt_pos, hpnt⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_poly_error 1
  set K_exp : ℕ := ⌈800 * (C_pnt + 1)⌉₊ + 2; set M₀ : ℕ := 2 ^ K_exp
  have hM₀_ge3 : 3 ≤ M₀ := by
    have : 2 ^ 2 ≤ M₀ := Nat.pow_le_pow_right (by norm_num) (by dsimp [K_exp]; omega); omega
  have hlogM₀ : 400 * (C_pnt + 1) ≤ Real.log (M₀ : ℝ) := by
    have h1 : Real.log (M₀ : ℝ) = (K_exp : ℝ) * Real.log 2 := by
      dsimp [M₀]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hK : 800 * (C_pnt + 1) ≤ (K_exp : ℝ) := by
      dsimp [K_exp]; push_cast; linarith [Nat.le_ceil (800 * (C_pnt + 1))]
    nlinarith [Real.log_two_gt_d9]
  let D : ℕ → ℝ := fun k ↦ Chebyshev.psi (k : ℝ) - (k : ℝ)
  have hD_small : ∀ k : ℕ, M₀ ≤ k → |D k| ≤ (k : ℝ) / 400 := fun k hk ↦ by
    have hlogk : 400 * (C_pnt + 1) ≤ Real.log (k : ℝ) :=
      hlogM₀.trans (Real.log_le_log (by positivity) (by exact_mod_cast hk))
    have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le (by positivity) hlogk
    have h1 := hpnt (k : ℝ) (by exact_mod_cast hM₀_ge3.trans hk); rw [Real.rpow_one] at h1
    exact h1.trans ((div_le_div_iff₀ hlogk_pos (by norm_num)).mpr
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
  set B_fix : ℝ := ∑ k ∈ Finset.Icc 1 M₀, |D k|
  have hB_fix_nn : 0 ≤ B_fix := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set N : ℕ := max (max M₀ (400 * (⌈B_fix⌉₊ + 1))) (4 * 12 ^ (⌈C₁⌉₊ + 1))
  have hN_ge_M₀ : M₀ ≤ N := le_max_of_le_left (le_max_left _ _)
  have hN_ge3 : 3 ≤ N := hM₀_ge3.trans hN_ge_M₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := 3 / (2 * (N : ℝ))
  refine ⟨(N : ℝ), by exact_mod_cast (by omega : 2 ≤ N),
    1 / 12, by norm_num, by norm_num, θ, ?_, ?_⟩
  · rw [Nat.floor_natCast]
    let g : ℕ → ℂ := fun n ↦ CircleMethod.stdExp ((n : ℝ) * θ)
    have hphase : ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) ^ 1 * θ) =
        (∑ n ∈ Finset.Icc 1 N, g n) +
          ∑ n ∈ Finset.Icc 1 N, (((ArithmeticFunction.vonMangoldt n - 1 : ℝ)) : ℂ) * g n := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by dsimp [g]; rw [pow_one]; push_cast; ring
    have hg_step : ∀ k : ℕ, ‖g k - g (k + 1)‖ ≤ 12 / (N : ℝ) := fun k ↦ by
      have h1 := CircleMethod.norm_stdExp_sub_stdExp_le ((k : ℝ) * θ) (((k + 1 : ℕ) : ℝ) * θ)
      have hsub : |(k : ℝ) * θ - ((k + 1 : ℕ) : ℝ) * θ| = θ := by
        rw [Nat.cast_add, Nat.cast_one, show (k : ℝ) * θ - ((k : ℝ) + 1) * θ = -θ by ring,
          abs_neg, abs_of_pos (by dsimp [θ]; positivity)]
      rw [hsub] at h1
      have h2 : 2 * Real.pi * θ = 3 * Real.pi / (N : ℝ) := by dsimp [θ]; field_simp [hN_pos.ne']
      exact h1.trans (h2.trans_le
        (div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hN_pos.le))
    have hc_sum : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 k, (ArithmeticFunction.vonMangoldt n - 1) = D k :=
      fun k ↦ by rw [Finset.sum_sub_distrib, sum_Icc_one_vonMangoldt_eq_psi]; simp [D]
    have hab := norm_sum_Icc_one_real_mul_le N (fun n ↦ ArithmeticFunction.vonMangoldt n - 1) g
      (CircleMethod.norm_stdExp _).le
    simp only [hc_sum] at hab
    have hsplit_k : ∑ k ∈ Finset.Icc 1 (N - 1), |D k| * ‖g k - g (k + 1)‖ ≤
        (12 / (N : ℝ)) * B_fix + (12 / (N : ℝ)) * ∑ k ∈ Finset.Icc M₀ (N - 1), |D k| := by
      have hstep_le : ∑ k ∈ Finset.Icc 1 (N - 1), |D k| * ‖g k - g (k + 1)‖ ≤
          (12 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 (N - 1), |D k| := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [mul_comm (12 / (N : ℝ))]; exact mul_le_mul_of_nonneg_left (hg_step k) (abs_nonneg _)
      refine hstep_le.trans ?_
      rw [← mul_add, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N - 1)) (· ≤ M₀)]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
        rw [Finset.mem_filter, Finset.mem_Icc] at hk; exact Finset.mem_Icc.mpr ⟨hk.1.1, hk.2⟩
      · refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
        rw [Finset.mem_filter, Finset.mem_Icc] at hk; exact Finset.mem_Icc.mpr ⟨by omega, hk.1.2⟩
    have htail_le : (12 / (N : ℝ)) * ∑ k ∈ Finset.Icc M₀ (N - 1), |D k| ≤ 3 * (N : ℝ) / 100 := by
      have h1 : ∑ k ∈ Finset.Icc M₀ (N - 1), |D k| ≤ (N : ℝ) * ((N : ℝ) / 400) := by
        have hpt : ∀ k ∈ Finset.Icc M₀ (N - 1), |D k| ≤ (N : ℝ) / 400 := fun k hk ↦
          (hD_small k (Finset.mem_Icc.mp hk).1).trans (div_le_div_of_nonneg_right
            (by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).2; omega : k ≤ N)) (by norm_num))
        refine ((Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Nat.card_Icc]; exact_mod_cast (by omega : N - 1 + 1 - M₀ ≤ N)
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (by field_simp [hN_pos.ne']; ring)
    have hhead_le : (12 / (N : ℝ)) * B_fix ≤ 3 * (N : ℝ) / 100 := by
      have h1 : 400 * ((⌈B_fix⌉₊ : ℝ) + 1) ≤ (N : ℝ) :=
        by exact_mod_cast (le_max_of_le_left (le_max_right _ _) : 400 * (⌈B_fix⌉₊ + 1) ≤ N)
      have h3 : (12 / (N : ℝ)) * B_fix ≤ 3 / 100 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]; linarith [Nat.le_ceil B_fix]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      linarith
    have herr_tot : ‖∑ n ∈ Finset.Icc 1 N,
        (((ArithmeticFunction.vonMangoldt n - 1 : ℝ)) : ℂ) * g n‖ ≤ (N : ℝ) / 12 := by
      have hDN := hD_small N hN_ge_M₀; linarith [hab.trans (add_le_add le_rfl hsplit_k)]
    have hgeom := norm_sum_Icc_stdExp_three_div_two_N_ge (by omega : 1 ≤ N)
    have hrev := norm_sub_le ((∑ n ∈ Finset.Icc 1 N, g n) +
        ∑ n ∈ Finset.Icc 1 N, (((ArithmeticFunction.vonMangoldt n - 1 : ℝ)) : ℂ) * g n)
      (∑ n ∈ Finset.Icc 1 N, (((ArithmeticFunction.vonMangoldt n - 1 : ℝ)) : ℂ) * g n)
    rw [add_sub_cancel_right] at hrev; rw [hphase]; linarith
  · intro q hq1 hq_le
    have hq_pow : (q : ℝ) ≤ (12 : ℝ) ^ ⌈C₁⌉₊ := by
      have h1 : (1 / 12 : ℝ) ^ (-C₁) = (12 : ℝ) ^ C₁ := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      rw [h1] at hq_le
      exact hq_le.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Nat.le_ceil C₁)).trans_eq (Real.rpow_natCast 12 ⌈C₁⌉₊))
    have hN_q : 48 * (12 : ℝ) ^ ⌈C₁⌉₊ ≤ (N : ℝ) := by
      have h2 : (4 : ℝ) * (12 : ℝ) ^ (⌈C₁⌉₊ + 1) ≤ (N : ℝ) :=
        by exact_mod_cast (le_max_right _ _ : 4 * 12 ^ (⌈C₁⌉₊ + 1) ≤ N)
      rwa [pow_succ, show (4 : ℝ) * ((12 : ℝ) ^ ⌈C₁⌉₊ * 12) = 48 * (12 : ℝ) ^ ⌈C₁⌉₊ by ring] at h2
    have hθq_pos : 0 < θ * (q : ℝ) := by dsimp [θ]; positivity
    have hθq_half : θ * (q : ℝ) ≤ 1 / 2 := by
      dsimp [θ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    have hdist_lb : 3 / (2 * (N : ℝ)) ≤ Real.distInt (θ * (q : ℝ)) := by
      rw [distInt_eq_abs_of_abs_le_half (by rwa [abs_of_pos hθq_pos]), abs_of_pos hθq_pos]
      dsimp [θ]; exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hq1)
    have hrhs_ub : (1 / 12 : ℝ) ^ C₂ * ((N : ℝ) ^ 1)⁻¹ ≤ (N : ℝ)⁻¹ := by
      rw [pow_one]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hN_pos.le)
        (Real.rpow_le_one (x := 1 / 12) (by norm_num) (by norm_num) hC₂)
    have hstrict : (N : ℝ)⁻¹ < 3 / (2 * (N : ℝ)) := by
      rw [← one_div, div_lt_div_iff₀ hN_pos (by positivity)]; linarith
    linarith

/-! ### 3. Log-Free von Mangoldt Weyl Estimate (Siegel--Walfisz Major-Arc Analysis) -/

private lemma exists_large_X_threshold (D : ℕ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ X₀ ≥ (2 : ℝ) ^ 32, ∀ {X : ℝ}, X₀ ≤ X →
      (Real.log X) ^ D ≤ X / K ∧ K ≤ (Real.log X) ^ 3 := by
  set M_D : ℝ := (2 * ((D : ℝ) + 1)) ^ D * K
  set X₀ : ℝ := max ((2 : ℝ) ^ 32) (max (Real.exp (K + 1)) (M_D ^ 2))
  refine ⟨X₀, le_max_left _ _, fun {X} hX ↦ ?_⟩
  have hX_32 : (2 : ℝ) ^ 32 ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_32
  have hX_exp : Real.exp (K + 1) ≤ X := (le_max_of_le_right (le_max_left _ _)).trans hX
  have hX_sq : M_D ^ 2 ≤ X := (le_max_of_le_right (le_max_right _ _)).trans hX
  have hlog_ge : K + 1 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos (K + 1)) hX_exp
    rwa [Real.log_exp] at this
  have hlog1 : 1 ≤ Real.log X := by linarith
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne D 0 with rfl | hD0
    · rw [pow_zero, le_div_iff₀ (by positivity), one_mul]
      have : K ≤ M_D := by simp [M_D]
      nlinarith
    · have hlog_rpow := Real.log_le_rpow_div hX_pos.le
        (by positivity : (0 : ℝ) < (2 * ((D : ℝ) + 1))⁻¹)
      rw [div_inv_eq_mul, mul_comm _ (2 * ((D : ℝ) + 1))] at hlog_rpow
      have hp := pow_le_pow_left₀ (by linarith) hlog_rpow D
      rw [mul_pow, ← Real.rpow_natCast (X ^ (2 * ((D : ℝ) + 1))⁻¹) D,
        ← Real.rpow_mul hX_pos.le] at hp
      have hexp_le : (2 * ((D : ℝ) + 1))⁻¹ * (D : ℝ) ≤ 1 / 2 := by
        rw [inv_mul_le_iff₀ (by positivity)]; linarith
      have hXrpow : X ^ ((2 * ((D : ℝ) + 1))⁻¹ * (D : ℝ)) ≤ Real.sqrt X :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le).trans_eq (Real.sqrt_eq_rpow X).symm
      have hMD_sqrt : M_D ≤ Real.sqrt X := by
        have h := Real.sqrt_le_sqrt hX_sq
        rwa [Real.sqrt_sq (by dsimp [M_D]; positivity)] at h
      rw [le_div_iff₀ (by positivity)]
      have h1 : (Real.log X) ^ D * K ≤ M_D * Real.sqrt X :=
        (mul_le_mul_of_nonneg_right
          (hp.trans (mul_le_mul_of_nonneg_left hXrpow (by positivity))) (by positivity)).trans_eq
          (by dsimp [M_D]; ring)
      exact h1.trans ((mul_le_mul_of_nonneg_right hMD_sqrt (Real.sqrt_nonneg X)).trans_eq
        (Real.mul_self_sqrt hX_pos.le))
  · exact (by linarith : K ≤ Real.log X).trans
      ((pow_one (Real.log X)).symm.trans_le (pow_le_pow_right₀ hlog1 (by norm_num)))

private lemma card_Icc_filter_coprime_eq_totient {q : ℕ} (hq : 1 ≤ q) :
    ((Finset.Icc 1 q).filter (Nat.Coprime · q)).card = q.totient := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp
  · rw [Nat.totient_eq_card_coprime]
    refine congr_arg Finset.card ?_
    ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.coprime_comm]
    refine ⟨fun ⟨⟨_, hrq⟩, hcop⟩ ↦ ⟨?_, hcop⟩, fun ⟨hrq, hcop⟩ ↦ ⟨⟨?_, hrq.le⟩, hcop⟩⟩
    · rcases eq_or_lt_of_le hrq with rfl | hlt
      · rw [Nat.coprime_self] at hcop; omega
      · exact hlt
    · rcases eq_or_ne r 0 with rfl | hr0
      · simp only [Nat.coprime_zero_right] at hcop; omega
      · omega

private lemma sum_Icc_coprime_partition {E : Type*} [AddCommMonoid E] (N : ℕ) {q : ℕ}
    (hq : 1 ≤ q) (f : ℕ → E) :
    ∑ n ∈ (Finset.Icc 1 N).filter (Nat.Coprime · q), f n =
      ∑ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % q = r % q), f n := by
  set R := (Finset.Icc 1 q).filter (Nat.Coprime · q)
  have hdisj : (R : Set ℕ).PairwiseDisjoint
      fun r ↦ (Finset.Icc 1 N).filter (fun n ↦ n % q = r % q) := by
    intro r₁ hr₁ r₂ hr₂ hne
    refine Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ hne ?_
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
    rw [Finset.mem_filter] at hn₁ hn₂
    rcases eq_or_lt_of_le hq with rfl | hq2
    · omega
    · have hr₁_lt : r₁ < q := lt_of_le_of_ne hr₁.1.2 fun heq ↦ by
        rw [heq, Nat.coprime_self] at hr₁; omega
      have hr₂_lt : r₂ < q := lt_of_le_of_ne hr₂.1.2 fun heq ↦ by
        rw [heq, Nat.coprime_self] at hr₂; omega
      rw [Nat.mod_eq_of_lt hr₁_lt] at hn₁; rw [Nat.mod_eq_of_lt hr₂_lt] at hn₂
      exact hn₁.2.symm.trans hn₂.2
  have hunion : (Finset.Icc 1 N).filter (Nat.Coprime · q) =
      R.biUnion fun r ↦ (Finset.Icc 1 N).filter (fun n ↦ n % q = r % q) := by
    ext n; simp only [R, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨fun ⟨hnI, hcop⟩ ↦ ?_, fun ⟨r, ⟨_, hrcop⟩, hnI, hmod⟩ ↦ ⟨hnI, ?_⟩⟩
    · rcases eq_or_lt_of_le hq with rfl | hq2
      · exact ⟨1, ⟨⟨le_rfl, le_rfl⟩, by simp⟩, hnI, by omega⟩
      · have hmod_cop : Nat.Coprime (n % q) q := by
          rw [Nat.Coprime, ← Nat.gcd_rec q n, Nat.gcd_comm]; exact hcop
        have hmod_ne0 : n % q ≠ 0 := fun h0 ↦ by
          rw [h0, Nat.coprime_zero_left] at hmod_cop; omega
        have hmod_lt : n % q < q := Nat.mod_lt n hq
        exact ⟨n % q, ⟨⟨by omega, hmod_lt.le⟩, hmod_cop⟩, hnI, (Nat.mod_eq_of_lt hmod_lt).symm⟩
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec q n, hmod, ← Nat.gcd_rec q r, Nat.gcd_comm]
      exact hrcop
  rw [hunion, Finset.sum_biUnion hdisj]

private lemma sum_Icc_vonMangoldt_not_coprime_le_q_mul_log (N : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n ≤ (q : ℝ) * Real.log (N : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [Finset.Icc_eq_empty_of_lt]
  have hq0 : q ≠ 0 := by omega
  have heq : ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ (Finset.Icc 1 N).filter
        (fun n ↦ ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
        ArithmeticFunction.vonMangoldt n := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by
      by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0 <;> simp [hΛ]
  have hsub : (Finset.Icc 1 N).filter
        (fun n ↦ ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0) ⊆
      q.primeFactors.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hncop, hΛ⟩
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨p, k, hp_pr, hk_pos, rfl⟩ := hΛ
    have hp_dvd_q : p ∣ q := by
      by_contra hndvd; exact hncop ((hp_pr.coprime_iff_not_dvd.mpr hndvd).pow_left k)
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd_q, hq0⟩,
      Finset.mem_filter.mpr ⟨hnI, dvd_pow_self p hk_pos.ne'⟩⟩
  have hbiUnion_le : ∀ S : Finset ℕ,
      (∑ n ∈ S.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n)),
        ArithmeticFunction.vonMangoldt n) ≤
      ∑ p ∈ S, ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n),
        ArithmeticFunction.vonMangoldt n := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h1 := Finset.sum_union_inter (s₁ := (Finset.Icc 1 N).filter (fun n ↦ a ∣ n))
        (s₂ := s.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n)))
        (f := ArithmeticFunction.vonMangoldt)
      have h2 : 0 ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ a ∣ n) ∩
          s.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n)),
          ArithmeticFunction.vonMangoldt n :=
        Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
      linarith
  have hcard_q : q.primeFactors.card ≤ q := by
    have hsub_q : q.primeFactors ⊆ Finset.Icc 1 q := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
        Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hp)⟩
    exact (Finset.card_le_card hsub_q).trans_eq (by simp)
  rw [heq]
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg).trans (hbiUnion_le _)
  have h2 : (∑ p ∈ q.primeFactors, ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n),
      ArithmeticFunction.vonMangoldt n) ≤ (q.primeFactors.card : ℝ) * Real.log (N : ℝ) :=
    (Finset.sum_le_sum fun p hp ↦
      Chebyshev.sum_Icc_vonMangoldt_dvd_prime_le_log (Nat.prime_of_mem_primeFactors hp) N).trans_eq
      (by simp)
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_q)
    (Real.log_natCast_nonneg N))

private lemma stdExp_pow_major_arc_factor {m n r q : ℕ} (hq : 1 ≤ q) (hmod : n % q = r % q)
    (a : ℤ) (β : ℝ) :
    CircleMethod.stdExp ((n : ℝ) ^ m * ((a : ℝ) / q + β)) =
      CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / q) *
        CircleMethod.stdExp ((n : ℝ) ^ m * β) := by
  have hcongr : (n : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ)] := by
    change (n : ℤ) % (q : ℤ) = (r : ℤ) % (q : ℤ); exact_mod_cast hmod
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (hcongr.pow m)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (n : ℝ) ^ m = (r : ℝ) ^ m - (q : ℝ) * (t : ℝ) := by
    have htR : (r : ℝ) ^ m - (n : ℝ) ^ m = (q : ℝ) * (t : ℝ) := by exact_mod_cast ht
    linarith
  have h1 : (n : ℝ) ^ m * ((a : ℝ) / q + β) =
      ((a : ℝ) * (r : ℝ) ^ m / q + (n : ℝ) ^ m * β) - ((a * t : ℤ) : ℝ) := by
    rw [mul_add, hpow]; push_cast; field_simp [hq_ne]; ring
  rw [h1, CircleMethod.stdExp_sub_intCast, CircleMethod.stdExp_add]

private lemma nat_pow_sub_succ_pow_le {m k N : ℕ} (hm : 1 ≤ m) (hk : k + 1 ≤ N) :
    (((k + 1) ^ m - k ^ m : ℕ) : ℝ) ≤ (m : ℝ) * (N : ℝ) ^ (m - 1) := by
  rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ k) m), Nat.cast_pow, Nat.cast_pow]
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hNpow : (N : ℝ) * (N : ℝ) ^ (m - 1) = (N : ℝ) ^ m := by
        simpa [Nat.sub_add_cancel hm1] using (pow_succ' (N : ℝ) (m - 1)).symm
      have hid : ((k + 1 : ℕ) : ℝ) ^ (m + 1) - (k : ℝ) ^ (m + 1) =
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ m - (k : ℝ) ^ m) + (k : ℝ) ^ m := by
        push_cast; ring
      have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ m - (k : ℝ) ^ m :=
        sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) m)
      have hk1N : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Nat.le_succ k |>.trans hk)
      have hstep : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ m - (k : ℝ) ^ m) + (k : ℝ) ^ m ≤
          (N : ℝ) * ((m : ℝ) * (N : ℝ) ^ (m - 1)) + (N : ℝ) ^ m :=
        add_le_add (mul_le_mul hk1N (ih hm1) hnn (Nat.cast_nonneg _))
          (pow_le_pow_left₀ (Nat.cast_nonneg k) hkN m)
      rw [hid]; refine hstep.trans_eq ?_
      rw [show (N : ℝ) * ((m : ℝ) * (N : ℝ) ^ (m - 1)) =
        (m : ℝ) * ((N : ℝ) * (N : ℝ) ^ (m - 1)) by ring, hNpow]; push_cast; ring

private lemma norm_stdExp_pow_step_le {m k N : ℕ} (hm : 1 ≤ m) (hk : k + 1 ≤ N) (β : ℝ) :
    ‖CircleMethod.stdExp ((k : ℝ) ^ m * β) -
        CircleMethod.stdExp (((k + 1 : ℕ) : ℝ) ^ m * β)‖ ≤
      8 * (m : ℝ) * (N : ℝ) ^ (m - 1) * |β| := by
  have h1 := CircleMethod.norm_stdExp_sub_stdExp_le ((k : ℝ) ^ m * β) (((k + 1 : ℕ) : ℝ) ^ m * β)
  have hdiff : |(k : ℝ) ^ m * β - ((k + 1 : ℕ) : ℝ) ^ m * β| =
      (((k + 1) ^ m - k ^ m : ℕ) : ℝ) * |β| := by
    rw [← sub_mul, abs_mul, abs_sub_comm, ← Nat.cast_pow, ← Nat.cast_pow,
      ← Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ k) m), abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hdiff] at h1
  have h2 : 2 * Real.pi * ((((k + 1) ^ m - k ^ m : ℕ) : ℝ) * |β|) ≤
      8 * (((m : ℝ) * (N : ℝ) ^ (m - 1)) * |β|) :=
    mul_le_mul (by linarith [Real.pi_lt_four])
      (mul_le_mul_of_nonneg_right (nat_pow_sub_succ_pow_le hm hk) (abs_nonneg β))
      (by positivity) (by norm_num)
  exact (h1.trans h2).trans_eq (by ring)

private lemma norm_primeSum_sub_major_term_le {m B₁ A_sw : ℕ} (hm : 1 ≤ m)
    (hA_sw : 4 * B₁ + 4 ≤ A_sw) {C_sw : ℝ} (hC_sw_pos : 0 < C_sw)
    (hSW : ∀ N q a : ℕ, 3 ≤ N → 1 ≤ q → (q : ℝ) ≤ (Real.log (N : ℝ)) ^ (A_sw : ℝ) →
      Nat.Coprime a q →
      |(∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % q = a % q),
        ArithmeticFunction.vonMangoldt n) - (N : ℝ) / q.totient| ≤
        C_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ (A_sw : ℝ))
    {X β : ℝ} {q : ℕ} (a : ℤ) (hX32 : (2 : ℝ) ^ 32 ≤ X) (hq1 : 1 ≤ q)
    (hq_le : (q : ℝ) ≤ (Real.log X) ^ (2 * B₁))
    (hβ_le : |β| ≤ (Real.log X) ^ (2 * B₁) * (X ^ m)⁻¹) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          CircleMethod.stdExp ((n : ℝ) ^ m * ((a : ℝ) / q + β))) -
      ((q.totient : ℂ)⁻¹) *
        (∑ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / q)) *
        (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, CircleMethod.stdExp ((n : ℝ) ^ m * β))‖ ≤
      (1 + 32 * (m : ℝ)) * (Real.log X) ^ (4 * B₁ + 1) +
        (1 + 16 * (m : ℝ)) * C_sw * (4 : ℝ) ^ A_sw * X / (Real.log X) ^ 4 := by
  set N : ℕ := ⌊X⌋₊
  set R := (Finset.Icc 1 q).filter (Nat.Coprime · q)
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX32
  have hlogX_ge16 : 16 ≤ Real.log X := by
    have h1 := Real.log_le_log (by positivity) hX32
    rw [Real.log_pow] at h1; norm_num at h1; linarith [Real.log_two_gt_d9]
  have hN_ge16 : 16 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX_pos.le
  have hX_le_2N : X ≤ 2 * (N : ℝ) := by linarith [Nat.lt_floor_add_one X]
  have hsplit_cop : ∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        CircleMethod.stdExp ((n : ℝ) ^ m * ((a : ℝ) / q + β)) =
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          CircleMethod.stdExp ((n : ℝ) ^ m * ((a : ℝ) / q + β))) +
      ∑ r ∈ R, CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / q) *
        ∑ n ∈ Finset.Icc 1 N,
          (if n % q = r % q then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) *
            CircleMethod.stdExp ((n : ℝ) ^ m * β) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (Nat.Coprime · q), add_comm]
    congr 1; rw [sum_Icc_coprime_partition N hq1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hmod
    · rw [stdExp_pow_major_arc_factor hq1 hmod a β]; ring
    · simp
  have hmain_rew : ((q.totient : ℂ)⁻¹) *
      (∑ r ∈ R, CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / q)) *
      (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) ^ m * β)) =
      ∑ r ∈ R, CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / q) *
        ∑ n ∈ Finset.Icc 1 N,
          (((q.totient : ℝ)⁻¹ : ℝ) : ℂ) * CircleMethod.stdExp ((n : ℝ) ^ m * β) := by
    rw [mul_comm ((q.totient : ℂ)⁻¹), mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by push_cast; rfl
  rw [hsplit_cop, hmain_rew, add_sub_assoc, ← Finset.sum_sub_distrib]
  have hncop_norm : ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        CircleMethod.stdExp ((n : ℝ) ^ m * ((a : ℝ) / q + β))‖ ≤
      (Real.log X) ^ (4 * B₁ + 1) := by
    have h1 : ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          CircleMethod.stdExp ((n : ℝ) ^ m * ((a : ℝ) / q + β))‖ ≤
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
          ArithmeticFunction.vonMangoldt n :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (g := ArithmeticFunction.vonMangoldt) fun n _ ↦ by
        rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg])
    have h2 : (q : ℝ) * Real.log (N : ℝ) ≤ (Real.log X) ^ (2 * B₁ + 1) :=
      (mul_le_mul hq_le (Real.log_le_log hN_pos hNX)
        (Real.log_natCast_nonneg N) (by positivity)).trans_eq (pow_succ _ _).symm
    exact (h1.trans (sum_Icc_vonMangoldt_not_coprime_le_q_mul_log N hq1)).trans
      (h2.trans (pow_le_pow_right₀ (by linarith) (by omega)))
  let g : ℕ → ℂ := fun n ↦ CircleMethod.stdExp ((n : ℝ) ^ m * β)
  have hg_step : ∀ k ∈ Finset.Icc 1 (N - 1),
      ‖g k - g (k + 1)‖ ≤ 16 * (m : ℝ) * (Real.log X) ^ (2 * B₁) / (N : ℝ) := fun k hk ↦ by
    have hkN : k + 1 ≤ N := by have := (Finset.mem_Icc.mp hk).2; omega
    have h1 := norm_stdExp_pow_step_le hm hkN β
    have hpow_X : (N : ℝ) ^ (m - 1) * (X ^ m)⁻¹ ≤ 2 / (N : ℝ) := by
      have hX_split : X ^ m = X ^ (m - 1) * X := by
        simpa [Nat.sub_add_cancel hm] using (pow_succ X (m - 1))
      have hN_pow_le : (N : ℝ) ^ (m - 1) ≤ X ^ (m - 1) := pow_le_pow_left₀ hN_pos.le hNX (m - 1)
      have hinvX : (N : ℝ) ^ (m - 1) * (X ^ m)⁻¹ ≤ X⁻¹ :=
        (mul_le_mul_of_nonneg_right hN_pow_le (by positivity)).trans_eq
          (by rw [hX_split]; field_simp [hX_pos.ne'])
      refine hinvX.trans ?_
      rw [inv_le_iff_one_le_mul₀ hX_pos, div_mul_eq_mul_div, one_le_div hN_pos]; linarith
    calc ‖g k - g (k + 1)‖
        ≤ 8 * (m : ℝ) * (Real.log X) ^ (2 * B₁) * ((N : ℝ) ^ (m - 1) * (X ^ m)⁻¹) :=
          (h1.trans (mul_le_mul_of_nonneg_left hβ_le (by positivity))).trans_eq (by ring)
      _ ≤ 16 * (m : ℝ) * (Real.log X) ^ (2 * B₁) / (N : ℝ) :=
          (mul_le_mul_of_nonneg_left hpow_X (by positivity)).trans_eq (by ring)
  set K₀ : ℕ := ⌊Real.sqrt X⌋₊
  have hsqrt_ge : (2 : ℝ) ^ 16 ≤ Real.sqrt X := by
    have h := Real.sqrt_le_sqrt hX32
    rwa [show (2 : ℝ) ^ 32 = ((2 : ℝ) ^ 16) ^ 2 by norm_num, Real.sqrt_sq (by positivity)] at h
  have hX14 : X ^ (1 / 4 : ℝ) ≤ (K₀ : ℝ) := by
    set w : ℝ := X ^ (1 / 4 : ℝ)
    have hw_sq : w ^ 2 = Real.sqrt X := by
      dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le,
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hw_ge2 : 2 ≤ w := by
      have h : (2 : ℝ) ^ 2 ≤ w ^ 2 := by linarith [show (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 16 by norm_num]
      nlinarith [show 0 ≤ w by dsimp [w]; positivity]
    nlinarith [Nat.lt_floor_add_one (Real.sqrt X)]
  have hK₀_ge3 : 3 ≤ K₀ := Nat.le_floor (by norm_num; linarith)
  have hlog_large : ∀ {k : ℕ}, K₀ ≤ k →
      (1 / 4 : ℝ) * Real.log X ≤ Real.log (k : ℝ) ∧
        (q : ℝ) ≤ (Real.log (k : ℝ)) ^ (A_sw : ℝ) := fun {k} hk ↦ by
    have hk_ge : X ^ (1 / 4 : ℝ) ≤ (k : ℝ) := hX14.trans (by exact_mod_cast hk)
    have hlogk : (1 / 4 : ℝ) * Real.log X ≤ Real.log (k : ℝ) := by
      have h := Real.log_le_log (by positivity) hk_ge
      rwa [Real.log_rpow hX_pos] at h
    have hsq_log : Real.log X ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith
    refine ⟨hlogk, hq_le.trans ?_⟩
    exact ((pow_le_pow_left₀ (by linarith) hsq_log (2 * B₁)).trans_eq
      (by rw [← pow_mul]; congr 1; omega : _ = (Real.log (k : ℝ)) ^ (4 * B₁))).trans
      ((pow_le_pow_right₀ (by linarith) (by omega)).trans_eq (Real.rpow_natCast _ A_sw).symm)
  have hr_bound : ∀ r ∈ R,
      ‖CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / q) *
          ∑ n ∈ Finset.Icc 1 N,
            (if n % q = r % q then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * g n -
        CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / q) *
          ∑ n ∈ Finset.Icc 1 N, (((q.totient : ℝ)⁻¹ : ℝ) : ℂ) * g n‖ ≤
      32 * (m : ℝ) * (Real.log X) ^ (2 * B₁ + 1) +
        (1 + 16 * (m : ℝ)) * C_sw * (4 : ℝ) ^ A_sw * X / (Real.log X) ^ (2 * B₁ + 4) := by
    intro r hr
    have hrcop : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
    let c_r : ℕ → ℝ := fun n ↦
      (if n % q = r % q then ArithmeticFunction.vonMangoldt n else 0) - (q.totient : ℝ)⁻¹
    let E_r : ℕ → ℝ := fun k ↦
      (∑ n ∈ (Finset.Icc 1 k).filter (fun n ↦ n % q = r % q), ArithmeticFunction.vonMangoldt n) -
        (k : ℝ) / q.totient
    have hc_r_eq : CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / q) *
          ∑ n ∈ Finset.Icc 1 N,
            (if n % q = r % q then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * g n -
        CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / q) *
          ∑ n ∈ Finset.Icc 1 N, (((q.totient : ℝ)⁻¹ : ℝ) : ℂ) * g n =
        CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / q) *
          ∑ n ∈ Finset.Icc 1 N, (c_r n : ℂ) * g n := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [c_r]; split_ifs <;> push_cast <;> ring
    have hsum_cr : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 k, c_r n = E_r k := fun k ↦ by
      dsimp [c_r, E_r]
      rw [Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, div_eq_mul_inv]
    rw [hc_r_eq, norm_mul, CircleMethod.norm_stdExp, one_mul]
    have hab := norm_sum_Icc_one_real_mul_le N c_r g (CircleMethod.norm_stdExp _).le
    simp only [hsum_cr] at hab
    have hEr_large : ∀ {k : ℕ}, K₀ ≤ k → k ≤ N →
        |E_r k| ≤ C_sw * (4 : ℝ) ^ A_sw * (N : ℝ) / (Real.log X) ^ A_sw := fun {k} hk_lo hk_hi ↦ by
      obtain ⟨hlogk, hq_k⟩ := hlog_large hk_lo
      have h1 := hSW k q r (hK₀_ge3.trans hk_lo) hq1 hq_k hrcop
      rw [Real.rpow_natCast] at h1
      have hden_pos : 0 < ((1 / 4 : ℝ) * Real.log X) ^ A_sw := by positivity
      have hden_le : ((1 / 4 : ℝ) * Real.log X) ^ A_sw ≤ (Real.log (k : ℝ)) ^ A_sw :=
        pow_le_pow_left₀ (by positivity) hlogk A_sw
      have hL_ne : (Real.log X) ^ A_sw ≠ 0 := by positivity
      have h2 : C_sw * (k : ℝ) / (Real.log (k : ℝ)) ^ A_sw ≤
          C_sw * (N : ℝ) / (((1 / 4 : ℝ) * Real.log X) ^ A_sw) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hk_hi) hC_sw_pos.le) hden_pos hden_le
      refine (h1.trans h2).trans_eq ?_
      rw [mul_pow, one_div, inv_pow]; field_simp [hL_ne]
    have hK₀_le_N : K₀ ≤ N := Nat.floor_mono
      (by nlinarith [Real.mul_self_sqrt hX_pos.le, show (1 : ℝ) ≤ (2 : ℝ) ^ 16 by norm_num])
    have hEN_bd : |E_r N| ≤ C_sw * (4 : ℝ) ^ A_sw * X / (Real.log X) ^ (2 * B₁ + 4) :=
      (hEr_large hK₀_le_N le_rfl).trans (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hNX (by positivity)) (by positivity)
        (pow_le_pow_right₀ (by linarith) (by omega)))
    have hsum_step : ∑ k ∈ Finset.Icc 1 (N - 1), |E_r k| * ‖g k - g (k + 1)‖ ≤
        (16 * (m : ℝ) * (Real.log X) ^ (2 * B₁) / (N : ℝ)) *
            ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (· < K₀), |E_r k| +
          (16 * (m : ℝ) * (Real.log X) ^ (2 * B₁) / (N : ℝ)) *
            ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ ¬ k < K₀), |E_r k| := by
      rw [← mul_add, Finset.sum_filter_add_sum_filter_not, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [mul_comm _ |E_r k|]; exact mul_le_mul_of_nonneg_left (hg_step k hk) (abs_nonneg _)
    have hEr_triv : ∀ k ∈ (Finset.Icc 1 (N - 1)).filter (· < K₀),
        |E_r k| ≤ Real.sqrt X * Real.log X := fun k hk ↦ by
      have hk_mem := Finset.mem_filter.mp hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem.1).1
      have hk_sqrt : (k : ℝ) ≤ Real.sqrt X :=
        (by exact_mod_cast hk_mem.2.le : (k : ℝ) ≤ K₀).trans (Nat.floor_le (Real.sqrt_nonneg X))
      have hsum_le : ∑ n ∈ (Finset.Icc 1 k).filter (fun n ↦ n % q = r % q),
          ArithmeticFunction.vonMangoldt n ≤ Real.sqrt X * Real.log X := by
        have hsub : (Finset.Icc 1 k).filter (fun n ↦ n % q = r % q) ⊆ Finset.Icc 1 ⌊(k : ℝ)⌋₊ := by
          rw [Nat.floor_natCast]; exact Finset.filter_subset _ _
        have hkX : (k : ℝ) ≤ X :=
          (Nat.cast_le.mpr ((Finset.mem_Icc.mp hk_mem.1).2.trans (Nat.sub_le N 1))).trans hNX
        exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg).trans
          (ArithmeticFunction.sum_Icc_vonMangoldt_le (by exact_mod_cast hk1))).trans
          (mul_le_mul hk_sqrt (Real.log_le_log (Nat.cast_pos.mpr hk1) hkX)
            (Real.log_natCast_nonneg k) (Real.sqrt_nonneg X))
      have hdiv_le : (k : ℝ) / q.totient ≤ Real.sqrt X * Real.log X := by
        have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq1)
        exact (div_le_self (Nat.cast_nonneg k) htot1).trans
          (hk_sqrt.trans (le_mul_of_one_le_right (Real.sqrt_nonneg X) (by linarith)))
      have hsum_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 k).filter (fun n ↦ n % q = r % q),
          ArithmeticFunction.vonMangoldt n :=
        Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
      have hdiv_nn : 0 ≤ (k : ℝ) / q.totient := by positivity
      dsimp [E_r]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsmall_part : (16 * (m : ℝ) * (Real.log X) ^ (2 * B₁) / (N : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (· < K₀), |E_r k| ≤
        32 * (m : ℝ) * (Real.log X) ^ (2 * B₁ + 1) := by
      have hcard_lt : (((Finset.Icc 1 (N - 1)).filter (· < K₀)).card : ℝ) ≤ Real.sqrt X := by
        have hsub : (Finset.Icc 1 (N - 1)).filter (· < K₀) ⊆ Finset.range K₀ := fun k hk ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        exact (by exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range K₀) :
          _ ≤ (K₀ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg X))
      have hsum1 : ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (· < K₀), |E_r k| ≤ X * Real.log X :=
        ((Finset.sum_le_sum hEr_triv).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
          ((mul_le_mul_of_nonneg_right hcard_lt (by positivity)).trans_eq
            (by rw [← mul_assoc, Real.mul_self_sqrt hX_pos.le]))
      refine (mul_le_mul_of_nonneg_left
        (hsum1.trans (mul_le_mul_of_nonneg_right hX_le_2N (by positivity)))
        (by positivity)).trans_eq ?_
      rw [pow_succ]; field_simp [hN_pos.ne']; ring
    have hlarge_part : (16 * (m : ℝ) * (Real.log X) ^ (2 * B₁) / (N : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ ¬ k < K₀), |E_r k| ≤
        16 * (m : ℝ) * C_sw * (4 : ℝ) ^ A_sw * X / (Real.log X) ^ (2 * B₁ + 4) := by
      have hcard_N : (((Finset.Icc 1 (N - 1)).filter (fun k ↦ ¬ k < K₀)).card : ℝ) ≤ (N : ℝ) := by
        have := (Finset.card_filter_le (Finset.Icc 1 (N - 1)) (fun k ↦ ¬ k < K₀)).trans
          (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 (N - 1)).card ≤ N)
        exact_mod_cast this
      have hsum2 : ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ ¬ k < K₀), |E_r k| ≤
          (N : ℝ) * (C_sw * (4 : ℝ) ^ A_sw * (N : ℝ) / (Real.log X) ^ A_sw) :=
        ((Finset.sum_le_sum
            (g := fun _ ↦ C_sw * (4 : ℝ) ^ A_sw * (N : ℝ) / (Real.log X) ^ A_sw)
            fun k hk ↦ by
              rw [Finset.mem_filter, Finset.mem_Icc] at hk; exact hEr_large (by omega) (by omega)
          ).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
          (mul_le_mul_of_nonneg_right hcard_N (by positivity))
      have hpow_le : (Real.log X) ^ (4 * B₁ + 4) ≤ (Real.log X) ^ A_sw :=
        pow_le_pow_right₀ (by linarith) hA_sw
      have hmid : ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ ¬ k < K₀), |E_r k| ≤
          (N : ℝ) * (C_sw * (4 : ℝ) ^ A_sw * X / (Real.log X) ^ (4 * B₁ + 4)) :=
        hsum2.trans (mul_le_mul_of_nonneg_left
          (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hNX (by positivity))
            (by positivity) hpow_le) (Nat.cast_nonneg N))
      refine (mul_le_mul_of_nonneg_left hmid (by positivity)).trans_eq ?_
      rw [show 4 * B₁ + 4 = 2 * B₁ + (2 * B₁ + 4) by omega,
        pow_add (Real.log X) (2 * B₁) (2 * B₁ + 4)]
      have hL_ne : (Real.log X) ^ (2 * B₁) ≠ 0 := by positivity
      have hL2_ne : (Real.log X) ^ (2 * B₁ + 4) ≠ 0 := by positivity
      field_simp [hN_pos.ne', hL_ne, hL2_ne]
    have htot :=
      hab.trans (add_le_add hEN_bd (hsum_step.trans (add_le_add hsmall_part hlarge_part)))
    have hmerge : C_sw * (4 : ℝ) ^ A_sw * X / (Real.log X) ^ (2 * B₁ + 4) +
        16 * (m : ℝ) * C_sw * (4 : ℝ) ^ A_sw * X / (Real.log X) ^ (2 * B₁ + 4) =
        (1 + 16 * (m : ℝ)) * C_sw * (4 : ℝ) ^ A_sw * X / (Real.log X) ^ (2 * B₁ + 4) := by ring
    linarith
  have hcard_R : (R.card : ℝ) ≤ (Real.log X) ^ (2 * B₁) := by
    rw [card_Icc_filter_coprime_eq_totient hq1]
    exact (by exact_mod_cast Nat.totient_le q : (q.totient : ℝ) ≤ q).trans hq_le
  have hR_sum : ‖∑ r ∈ R, (CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / q) *
        ∑ n ∈ Finset.Icc 1 N,
          (if n % q = r % q then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) * g n -
      CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / q) *
        ∑ n ∈ Finset.Icc 1 N, (((q.totient : ℝ)⁻¹ : ℝ) : ℂ) * g n)‖ ≤
      32 * (m : ℝ) * (Real.log X) ^ (4 * B₁ + 1) +
        (1 + 16 * (m : ℝ)) * C_sw * (4 : ℝ) ^ A_sw * X / (Real.log X) ^ 4 := by
    refine ((norm_sum_le _ _).trans ((Finset.sum_le_sum hr_bound).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))).trans ?_
    refine (mul_le_mul_of_nonneg_right hcard_R (by positivity)).trans_eq ?_
    have hL_ne : (Real.log X) ^ (2 * B₁) ≠ 0 := by positivity
    have hL4_ne : (Real.log X) ^ 4 ≠ 0 := by positivity
    rw [mul_add, pow_add (Real.log X) (2 * B₁) 4,
      show (Real.log X) ^ (2 * B₁) * (32 * (m : ℝ) * (Real.log X) ^ (2 * B₁ + 1)) =
        32 * (m : ℝ) * ((Real.log X) ^ (2 * B₁) * (Real.log X) ^ (2 * B₁ + 1)) by ring,
      ← pow_add, show 2 * B₁ + (2 * B₁ + 1) = 4 * B₁ + 1 by omega]
    congr 1; field_simp [hL_ne, hL4_ne]
  exact (norm_add_le _ _).trans ((add_le_add hncop_norm hR_sum).trans_eq (by ring))

/-- Log-free Weyl rational-approximation estimate for von Mangoldt monomial exponential sums:
for every $m \ge 1$, there exists $C \ge 1$ such that if $X > 0$, $0 < \varepsilon < 1/2$, and
$\bigl|\sum_{1 \le n \le X} \Lambda(n) e(n^m \theta)\bigr| \ge \varepsilon X$, then there exists
$1 \le q \le \varepsilon^{-C}$ satisfying
$\|\theta q\|_{\mathbb{R}/\mathbb{Z}} \le \varepsilon^{-C} X^{-m}$. -/
theorem log_free_weyl (m : ℕ) (hm : 1 ≤ m) :
    ∃ C ≥ (1 : ℝ), ∀ {X ε θ : ℝ}, 0 < X → 0 < ε → ε < 1 / 2 →
      ε * X ≤ ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) ^ m * θ)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ε ^ (-C) ∧
        Real.distInt (θ * (q : ℝ)) ≤ ε ^ (-C) * (X ^ m)⁻¹ := by
  obtain ⟨C₁_raw, hC₁_raw, hwithLogs⟩ := exists_nat_approx_withLogs_vonMangoldt_pow m hm
  set B₁ : ℕ := ⌈C₁_raw⌉₊
  have hB₁_pos : 1 ≤ B₁ := by exact_mod_cast (hC₁_raw.trans (Nat.le_ceil C₁_raw))
  obtain ⟨C_gauss, hC_gauss_pos, c_gauss, hc_gauss_pos, hgauss⟩ :=
    norm_sum_coprime_pow_stdExp_le m hm
  obtain ⟨C_W_raw, hC_W_raw, hweyl_lf⟩ := exists_nat_approx_logFree_of_weylSum m
  set B_W : ℕ := ⌈C_W_raw⌉₊
  have hB_W_pos : 1 ≤ B_W := by exact_mod_cast (hC_W_raw.trans (Nat.le_ceil C_W_raw))
  set A_sw : ℕ := 4 * B₁ + 4
  obtain ⟨C_sw, hC_sw_pos, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_prime_ap A_sw (by positivity)
  set D_thr : ℕ := 4 * B₁ + 2 * B_W + 4
  set K_thr : ℝ := max 100
    (6 * (1 + 32 * (m : ℝ)) + 6 * (1 + 16 * (m : ℝ)) * C_sw * (4 : ℝ) ^ A_sw + 8 * (2 : ℝ) ^ B_W)
  obtain ⟨X₀, hX₀_32, hX₀_spec⟩ :=
    exists_large_X_threshold D_thr K_thr (le_max_of_le_left (by norm_num))
  set B_g1 : ℕ := ⌈(2 * C_gauss + 1) ^ (c_gauss⁻¹)⌉₊ + 1
  set B_g2 : ℕ := ⌈c_gauss⁻¹⌉₊ + 1
  set B_out : ℕ := max (max (2 * B₁) (⌈X₀ ^ m⌉₊ + 1)) (B_g1 + B_g2 + 2 * B_W + m + 1)
  have hB_out1 : 1 ≤ B_out :=
    le_trans (by omega : 1 ≤ 2 * B₁) (le_max_of_le_left (le_max_left _ _))
  refine ⟨(B_out : ℝ), by exact_mod_cast hB_out1, fun {X ε θ} hX0 hε0 hε hsum ↦ ?_⟩
  have hX2 : 2 ≤ X := by
    by_contra! hlt
    have hfl : ⌊X⌋₊ < 2 := (Nat.floor_lt hX0.le).mpr hlt
    have hzero : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) ^ m * θ) = 0 := by
      interval_cases ⌊X⌋₊ <;> simp
    rw [hzero, norm_zero] at hsum; linarith [mul_pos hε0 hX0]
  have hinv_gt2 : 2 < ε⁻¹ := (lt_inv_comm₀ zero_lt_two hε0).mpr (by linarith)
  have hinv_pow : (ε⁻¹) ^ B_out = ε ^ (-(B_out : ℝ)) := by
    rw [Real.rpow_neg hε0.le, ← Real.inv_rpow hε0.le, Real.rpow_natCast]
  rw [← hinv_pow]
  have hL_gt : 1 < Real.log X / ε := by linarith [(log_div_eps_real_bounds hX2 hε0 hε).1]
  rcases le_or_gt ε ((Real.log X)⁻¹) with hε_small | hε_large
  · -- Case A: ε ≤ (log X)⁻¹
    obtain ⟨q, hq1, hq_le, hq_dist⟩ := hwithLogs hX2 hε0 hε hsum
    have hL_le_sq : Real.log X / ε ≤ (ε⁻¹) ^ 2 := by
      rw [div_eq_mul_inv, sq]
      exact mul_le_mul_of_nonneg_right
        ((le_inv_comm₀ (Real.log_pos (by linarith)) hε0).mpr hε_small) (by positivity)
    have hp : (Real.log X / ε) ^ C₁_raw ≤ (ε⁻¹) ^ B_out :=
      (((Real.rpow_le_rpow_of_exponent_le hL_gt.le (Nat.le_ceil C₁_raw)).trans_eq
        (Real.rpow_natCast _ B₁)).trans
        ((pow_le_pow_left₀ (by positivity) hL_le_sq B₁).trans_eq (pow_mul _ 2 B₁).symm)).trans
        (pow_le_pow_right₀ (by linarith) (le_max_of_le_left (le_max_left _ _)))
    exact ⟨q, hq1, hq_le.trans hp, hq_dist.trans (mul_le_mul_of_nonneg_right hp (by positivity))⟩
  · -- Case B: (log X)⁻¹ < ε
    rcases le_or_gt X X₀ with hX_le | hX_gt
    · -- Bounded X ≤ X₀: choose q = 1
      refine ⟨1, le_rfl, by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ ε⁻¹), ?_⟩
      rw [Nat.cast_one, mul_one]
      have hXm : X ^ m ≤ (ε⁻¹) ^ B_out := by
        have h1 : X ^ m ≤ ((⌈X₀ ^ m⌉₊ + 1 : ℕ) : ℝ) :=
          (pow_le_pow_left₀ hX0.le hX_le m).trans (by push_cast; linarith [Nat.le_ceil (X₀ ^ m)])
        have h2 : ((⌈X₀ ^ m⌉₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (⌈X₀ ^ m⌉₊ + 1) :=
          by exact_mod_cast Nat.lt_two_pow_self.le
        exact (h1.trans h2).trans ((pow_le_pow_left₀ zero_le_two hinv_gt2.le _).trans
          (pow_le_pow_right₀ (by linarith) (le_max_of_le_left (le_max_right _ _))))
      refine (Real.distInt_le_half θ).trans ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans ?_)
      rw [le_mul_inv_iff₀ (by positivity)]; simpa using hXm
    · -- Large X > X₀ with (log X)⁻¹ < ε
      have hX32 : (2 : ℝ) ^ 32 ≤ X := hX₀_32.trans hX_gt.le
      obtain ⟨hlogD_le, hK_le_log3⟩ := hX₀_spec hX_gt.le
      have hlogX_ge16 : 16 ≤ Real.log X := by
        have h1 := Real.log_le_log (by positivity) hX32
        rw [Real.log_pow] at h1; norm_num at h1; linarith [Real.log_two_gt_d9]
      have hinv_lt_log : ε⁻¹ < Real.log X := (inv_lt_comm₀ (by positivity) hε0).mp hε_large
      have hL_le_log2 : Real.log X / ε ≤ (Real.log X) ^ 2 := by
        rw [div_eq_mul_inv, sq]; exact mul_le_mul_of_nonneg_left hinv_lt_log.le (by positivity)
      obtain ⟨q₀, hq₀1, hq₀_le, hq₀_dist⟩ := hwithLogs hX2 hε0 hε hsum
      have hp_log : (Real.log X / ε) ^ C₁_raw ≤ (Real.log X) ^ (2 * B₁) :=
        ((Real.rpow_le_rpow_of_exponent_le hL_gt.le (Nat.le_ceil C₁_raw)).trans_eq
          (Real.rpow_natCast _ B₁)).trans
          ((pow_le_pow_left₀ (by positivity) hL_le_log2 B₁).trans_eq (pow_mul _ 2 B₁).symm)
      set a₀ : ℤ := round (θ * (q₀ : ℝ)); set g : ℕ := Int.gcd a₀ q₀
      have hq₀_ne : q₀ ≠ 0 := by omega
      have hg_pos : 1 ≤ g := Int.gcd_pos_of_ne_zero_right a₀ (by exact_mod_cast hq₀_ne)
      set q : ℕ := q₀ / g; set a : ℤ := a₀ / (g : ℤ)
      have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hq₀1 (Nat.gcd_dvd_right a₀.natAbs q₀)) hg_pos
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
      have hcop : IsCoprime a (q : ℤ) := TauCeti.Int.isCoprime_div_gcd_div_gcd hq₀_ne a₀
      have hq_le_log : (q : ℝ) ≤ (Real.log X) ^ (2 * B₁) :=
        (by exact_mod_cast Nat.div_le_self q₀ g : (q : ℝ) ≤ q₀).trans (hq₀_le.trans hp_log)
      have hrat_eq : (a : ℝ) / q = (a₀ : ℝ) / q₀ := by
        have ha_mul : a * (g : ℤ) = a₀ := Int.ediv_mul_cancel (Int.gcd_dvd_left a₀ q₀)
        have hq_mul : q * g = q₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right a₀.natAbs q₀)
        rw [div_eq_div_iff hq_pos.ne' (Nat.cast_ne_zero.mpr hq₀_ne),
          show (q₀ : ℝ) = (q : ℝ) * g by exact_mod_cast hq_mul.symm,
          show (a₀ : ℝ) = (a : ℝ) * g by exact_mod_cast ha_mul.symm]; ring
      set β : ℝ := θ - (a : ℝ) / q
      have hθ_eq : θ = (a : ℝ) / q + β := by dsimp [β]; ring
      have hβ_le : |β| ≤ (Real.log X) ^ (2 * B₁) * (X ^ m)⁻¹ := by
        have hq₀R_pos : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀1
        have hβ_q₀ : |β| = Real.distInt (θ * (q₀ : ℝ)) / q₀ := by
          rw [Real.distInt_def]; dsimp [β, a₀]
          rw [hrat_eq, show θ - (round (θ * (q₀ : ℝ)) : ℝ) / q₀ =
            (θ * (q₀ : ℝ) - round (θ * (q₀ : ℝ))) / q₀ by field_simp [hq₀R_pos.ne'],
            abs_div, abs_of_pos hq₀R_pos]
        rw [hβ_q₀]
        exact (div_le_self (Real.distInt_nonneg _) (by exact_mod_cast hq₀1)).trans
          (hq₀_dist.trans (mul_le_mul_of_nonneg_right hp_log (by positivity)))
      have hmaj :=
        norm_primeSum_sub_major_term_le hm le_rfl hC_sw_pos hSW a hX32 hq1 hq_le_log hβ_le
      have herr_lt_half :
          (1 + 32 * (m : ℝ)) * (Real.log X) ^ (4 * B₁ + 1) +
            (1 + 16 * (m : ℝ)) * C_sw * (4 : ℝ) ^ A_sw * X / (Real.log X) ^ 4 ≤
          (1 / 2 : ℝ) * ε * X := by
        have hX_div_log_lt : X / Real.log X < ε * X := by
          rw [div_eq_mul_inv, mul_comm]; exact mul_lt_mul_of_pos_right hε_large hX0
        have hK_tot : 6 * (1 + 32 * (m : ℝ)) + 6 * (1 + 16 * (m : ℝ)) * C_sw * (4 : ℝ) ^ A_sw +
            8 * (2 : ℝ) ^ B_W ≤ K_thr := le_max_right _ _
        have hK1 : 6 * (1 + 32 * (m : ℝ)) ≤ K_thr := by
          have hnn : 0 ≤ 6 * (1 + 16 * (m : ℝ)) * C_sw * (4 : ℝ) ^ A_sw + 8 * (2 : ℝ) ^ B_W := by
            positivity
          linarith
        have hK2 : 6 * (1 + 16 * (m : ℝ)) * C_sw * (4 : ℝ) ^ A_sw ≤ K_thr := by
          have hnn : 0 ≤ 6 * (1 + 32 * (m : ℝ)) + 8 * (2 : ℝ) ^ B_W := by positivity
          linarith
        have herr1 : (1 + 32 * (m : ℝ)) * (Real.log X) ^ (4 * B₁ + 1) ≤
            (1 / 6 : ℝ) * (X / Real.log X) := by
          have hp : (Real.log X) ^ (4 * B₁ + 2) ≤ X / K_thr :=
            (pow_le_pow_right₀ (by linarith) (by dsimp [D_thr]; omega)).trans hlogD_le
          rw [le_div_iff₀ (by dsimp [K_thr]; positivity)] at hp
          rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_assoc, ← pow_succ]
          exact (mul_le_mul_of_nonneg_right (by linarith : 1 + 32 * (m : ℝ) ≤ K_thr / 6)
            (by positivity)).trans (by linarith)
        have herr2 : (1 + 16 * (m : ℝ)) * C_sw * (4 : ℝ) ^ A_sw * X / (Real.log X) ^ 4 ≤
            (1 / 6 : ℝ) * (X / Real.log X) := by
          have hL_pos : 0 < Real.log X := by positivity
          rw [div_le_iff₀ (by positivity), show (1 / 6 : ℝ) * (X / Real.log X) * (Real.log X) ^ 4 =
              (1 / 6 : ℝ) * X * (Real.log X) ^ 3 by field_simp [hL_pos.ne']]
          nlinarith [mul_le_mul_of_nonneg_left (hK2.trans hK_le_log3) hX0.le]
        have hεX : 0 < ε * X := mul_pos hε0 hX0; linarith
      set S_cop : ℂ := ∑ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / q)
      set N : ℕ := ⌊X⌋₊
      set S_beta : ℂ := ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) ^ m * β)
      have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      have hmain_lb : (1 / 2 : ℝ) * ε * X ≤ (q.totient : ℝ)⁻¹ * ‖S_cop‖ * ‖S_beta‖ := by
        rw [hθ_eq] at hsum
        have htri := norm_le_norm_sub_add
          (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
            CircleMethod.stdExp ((n : ℝ) ^ m * ((a : ℝ) / q + β)))
          (((q.totient : ℂ)⁻¹) * S_cop * S_beta)
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast] at htri; linarith
      have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
      have hX_le_2N : X ≤ 2 * (N : ℝ) := by linarith [Nat.lt_floor_add_one X]
      have hN1 : 1 ≤ N := Nat.floor_pos.mpr (by linarith)
      have hq_pow : (q : ℝ) ≤ (ε⁻¹) ^ (B_g1 + B_g2) := by
        have hbeta_ub : ‖S_beta‖ ≤ X :=
          ((norm_sum_le _ _).trans_eq (by simp [CircleMethod.norm_stdExp])).trans hNX
        have hcop_ub : (q.totient : ℝ)⁻¹ * ‖S_cop‖ ≤ C_gauss * (q : ℝ) ^ (-c_gauss) :=
          (mul_le_mul_of_nonneg_left (hgauss hq1 hcop) (by positivity)).trans_eq
            (by field_simp [htot_pos.ne'])
        have h1 : (1 / 2 : ℝ) * ε ≤ C_gauss * (q : ℝ) ^ (-c_gauss) := le_of_mul_le_mul_right
          (hmain_lb.trans (mul_le_mul hcop_ub hbeta_ub (norm_nonneg _) (by positivity))) hX0
        have hqc_pos : 0 < (q : ℝ) ^ c_gauss := by positivity
        rw [Real.rpow_neg hq_pos.le, ← div_eq_mul_inv, le_div_iff₀ hqc_pos] at h1
        have h2 : (q : ℝ) ^ c_gauss ≤ (2 * C_gauss + 1) * ε⁻¹ := by
          have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ε⁻¹)
          rw [show 2 * ε⁻¹ * ((1 / 2 : ℝ) * ε * (q : ℝ) ^ c_gauss) = (q : ℝ) ^ c_gauss by
            field_simp [hε0.ne']] at hmul
          have hC_step : 2 * ε⁻¹ * C_gauss ≤ (2 * C_gauss + 1) * ε⁻¹ := by
            have : (0 : ℝ) < ε⁻¹ := inv_pos.mpr hε0; linarith
          exact hmul.trans hC_step
        have h3 := Real.rpow_le_rpow (by positivity) h2 (inv_nonneg.mpr hc_gauss_pos.le)
        rw [← Real.rpow_mul hq_pos.le, mul_inv_cancel₀ hc_gauss_pos.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) (by positivity)] at h3
        have hp1 : (2 * C_gauss + 1) ^ c_gauss⁻¹ ≤ (ε⁻¹) ^ B_g1 := by
          have hc1 : (2 * C_gauss + 1) ^ c_gauss⁻¹ ≤ (B_g1 : ℝ) := by
            dsimp [B_g1]; push_cast; linarith [Nat.le_ceil ((2 * C_gauss + 1) ^ c_gauss⁻¹)]
          exact (hc1.trans (by exact_mod_cast Nat.lt_two_pow_self.le)).trans
            (pow_le_pow_left₀ zero_le_two hinv_gt2.le B_g1)
        have hp2 : (ε⁻¹) ^ c_gauss⁻¹ ≤ (ε⁻¹) ^ B_g2 :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by dsimp [B_g2]; push_cast; linarith [Nat.le_ceil (c_gauss⁻¹)])).trans_eq
            (Real.rpow_natCast _ B_g2)
        exact h3.trans ((mul_le_mul hp1 hp2 (by positivity) (by positivity)).trans_eq
          (pow_add _ _ _).symm)
      have hq_final : (q : ℝ) ≤ (ε⁻¹) ^ B_out := hq_pow.trans (pow_le_pow_right₀ (by linarith)
        (le_trans (by omega : B_g1 + B_g2 ≤ B_g1 + B_g2 + 2 * B_W + m + 1) (le_max_right _ _)))
      refine ⟨q, hq1, hq_final, ?_⟩
      have hcop_le1 : (q.totient : ℝ)⁻¹ * ‖S_cop‖ ≤ 1 := by
        rw [inv_mul_le_iff₀ htot_pos, mul_one]
        exact (norm_sum_le _ _).trans_eq
          (by simp [CircleMethod.norm_stdExp, card_Icc_filter_coprime_eq_totient hq1])
      have hbeta_lb : (ε / 2) * (N : ℝ) ≤
          ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (β * (n : ℝ) ^ m)‖ := by
        have h1 : (1 / 2 : ℝ) * ε * X ≤ ‖S_beta‖ :=
          hmain_lb.trans
            ((mul_le_mul_of_nonneg_right hcop_le1 (norm_nonneg _)).trans_eq (one_mul _))
        rw [intervalIcc_def]
        refine ((mul_le_mul_of_nonneg_left hNX (by positivity)).trans
          ((by ring : (ε / 2) * X = (1 / 2 : ℝ) * ε * X).trans_le h1)).trans_eq ?_
        dsimp [S_beta]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring_nf
      have heps2_base : (ε / 2) ^ (-C_W_raw) ≤ (2 * ε⁻¹) ^ B_W := by
        have h1 : (ε / 2) ^ (-C_W_raw) = (2 * ε⁻¹) ^ C_W_raw := by
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
          congr 1; field_simp [hε0.ne']
        exact h1.trans_le ((Real.rpow_le_rpow_of_exponent_le (by linarith)
          (Nat.le_ceil C_W_raw)).trans_eq (Real.rpow_natCast _ B_W))
      have heps2_pow_log : (ε / 2) ^ (-C_W_raw) ≤ (2 : ℝ) ^ B_W * (Real.log X) ^ B_W :=
        heps2_base.trans ((pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hinv_lt_log.le zero_le_two) B_W).trans_eq (mul_pow _ _ _))
      have heps2_pow_inv : (ε / 2) ^ (-C_W_raw) ≤ (ε⁻¹) ^ (2 * B_W) :=
        heps2_base.trans ((pow_le_pow_left₀ (by positivity)
          ((mul_le_mul_of_nonneg_right hinv_gt2.le (inv_nonneg.mpr hε0.le)).trans_eq (sq _).symm)
          B_W).trans_eq (pow_mul _ 2 B_W).symm)
      have hK_bw : 8 * (2 : ℝ) ^ B_W ≤ K_thr := by
        have hsumK : 6 * (1 + 32 * (m : ℝ)) + 6 * (1 + 16 * (m : ℝ)) * C_sw * (4 : ℝ) ^ A_sw +
            8 * (2 : ℝ) ^ B_W ≤ K_thr := le_max_right _ _
        linarith [show 0 ≤ 6 * (1 + 32 * (m : ℝ)) +
          6 * (1 + 16 * (m : ℝ)) * C_sw * (4 : ℝ) ^ A_sw by positivity]
      rcases hweyl_lf hN1 (by positivity) (by linarith) hbeta_lb with
        hN_small | ⟨q₁, hq₁1, hq₁_le, hq₁_dist⟩
      · exfalso
        have h1 : (N : ℝ) ≤ (2 : ℝ) ^ B_W * (Real.log X) ^ D_thr :=
          (hN_small.trans heps2_pow_log).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith) (by dsimp [D_thr]; omega)) (by positivity))
        have hcancel : (Real.log X) ^ D_thr * (8 * (2 : ℝ) ^ B_W) ≤ X :=
          (mul_le_mul_of_nonneg_left hK_bw (by positivity)).trans
            ((le_div_iff₀ (by dsimp [K_thr]; positivity)).mp hlogD_le)
        have h2 : (2 : ℝ) ^ B_W * (Real.log X) ^ D_thr ≤ X / 8 := by
          rw [le_div_iff₀ (by norm_num)]; linarith
        linarith
      · have hq₁β_half : |(q₁ : ℝ) * β| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q₁)]
          have hprod1 : (q₁ : ℝ) * |β| ≤
              ((2 : ℝ) ^ B_W * (Real.log X) ^ (B_W + 2 * B₁)) * (X ^ m)⁻¹ :=
            (mul_le_mul (hq₁_le.trans heps2_pow_log) hβ_le (abs_nonneg β)
              (by positivity)).trans_eq (by rw [pow_add]; ring)
          have hp : (Real.log X) ^ (B_W + 2 * B₁) ≤ X / K_thr :=
            (pow_le_pow_right₀ (by linarith) (by dsimp [D_thr]; omega)).trans hlogD_le
          have h4 : (Real.log X) ^ (B_W + 2 * B₁) * (8 * (2 : ℝ) ^ B_W) ≤ X :=
            (mul_le_mul_of_nonneg_left hK_bw (by positivity)).trans
              ((le_div_iff₀ (by dsimp [K_thr]; positivity)).mp hp)
          have h2le8 : (2 : ℝ) * (2 : ℝ) ^ B_W ≤ 8 * (2 : ℝ) ^ B_W :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          have hprod2 : (2 : ℝ) ^ B_W * (Real.log X) ^ (B_W + 2 * B₁) ≤ X / 2 := by
            rw [le_div_iff₀ zero_lt_two]
            exact ((by ring : (2 : ℝ) ^ B_W * (Real.log X) ^ (B_W + 2 * B₁) * 2 =
              (Real.log X) ^ (B_W + 2 * B₁) * (2 * (2 : ℝ) ^ B_W)).trans_le
              (mul_le_mul_of_nonneg_left h2le8 (by positivity))).trans h4
          have hX_le_Xm : X ≤ X ^ m :=
            (pow_one X).symm.trans_le (pow_le_pow_right₀ (by linarith) hm)
          have hX2m : (X / 2) * (X ^ m)⁻¹ ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hX_le_Xm zero_le_two)
              (by positivity)).trans_eq (by field_simp [show X ^ m ≠ 0 by positivity])
          exact hprod1.trans ((mul_le_mul_of_nonneg_right hprod2 (by positivity)).trans hX2m)
        have hβ_from_q₁ : |β| ≤ (ε⁻¹) ^ (2 * B_W) * (2 : ℝ) ^ m * (X ^ m)⁻¹ := by
          have hdist_eq := distInt_eq_abs_of_abs_le_half hq₁β_half
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q₁)] at hdist_eq
          have hβ_le_dist : |β| ≤ Real.distInt ((q₁ : ℝ) * β) := by
            rw [hdist_eq]; exact le_mul_of_one_le_left (abs_nonneg β) (by exact_mod_cast hq₁1)
          rw [Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast] at hq₁_dist
          have hNm_inv : ((N : ℝ) ^ m)⁻¹ ≤ (2 : ℝ) ^ m * (X ^ m)⁻¹ := by
            have hXm : X ^ m ≤ (2 : ℝ) ^ m * (N : ℝ) ^ m :=
              (pow_le_pow_left₀ hX0.le hX_le_2N m).trans_eq (mul_pow _ _ _)
            rw [inv_le_iff_one_le_mul₀ (by positivity)]
            exact ((mul_inv_cancel₀ (by positivity : X ^ m ≠ 0)).symm.trans_le
              (mul_le_mul_of_nonneg_right hXm (by positivity))).trans_eq (by ring)
          exact (hβ_le_dist.trans hq₁_dist).trans
            ((mul_le_mul heps2_pow_inv hNm_inv (by positivity) (by positivity)).trans_eq
              (mul_assoc _ _ _).symm)
        have hdist_qβ : Real.distInt (θ * (q : ℝ)) ≤ (q : ℝ) * |β| := by
          rw [show θ * (q : ℝ) = (q : ℝ) * β + (a : ℝ) by rw [hθ_eq]; field_simp [hq_pos.ne']; ring,
            Real.distInt_add_intCast]
          simpa [abs_mul, abs_of_pos hq_pos] using Real.distInt_le_abs_sub_int ((q : ℝ) * β) 0
        have h2m_inv : (2 : ℝ) ^ m ≤ (ε⁻¹) ^ m := pow_le_pow_left₀ zero_le_two hinv_gt2.le m
        have hqβ : (q : ℝ) * |β| ≤ (ε⁻¹) ^ (B_g1 + B_g2 + 2 * B_W + m) * (X ^ m)⁻¹ := by
          have h2 : |β| ≤ (ε⁻¹) ^ (2 * B_W + m) * (X ^ m)⁻¹ := hβ_from_q₁.trans
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2m_inv (by positivity))
              (by positivity)).trans_eq (by rw [← pow_add]))
          exact (mul_le_mul hq_pow h2 (abs_nonneg β) (by positivity)).trans_eq
            (by rw [← mul_assoc, ← pow_add]; congr 2; omega)
        refine (hdist_qβ.trans hqβ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact pow_le_pow_right₀ (by linarith)
          (le_trans (by omega : B_g1 + B_g2 + 2 * B_W + m ≤ B_g1 + B_g2 + 2 * B_W + m + 1)
            (le_max_right _ _))

/-! ### 4. Short-Interval Prime Exponential Sum Estimate -/

/-- Membership characterization for primes in the real interval $[X, (1 + \eta) X)$. -/
theorem mem_Ico_ceil_filter_prime {X η : ℝ} {n : ℕ} :
    n ∈ (Finset.Ico ⌈X⌉₊ ⌈(1 + η) * X⌉₊).filter Nat.Prime ↔
      n.Prime ∧ X ≤ (n : ℝ) ∧ (n : ℝ) < (1 + η) * X := by
  rw [Finset.mem_filter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil, and_comm]

private lemma norm_sum_Ico_prime_sub_vonMangoldt_div_log_le {X η : ℝ} (hX : 2 ≤ X)
    (hη0 : 0 < η) (hη : η < 1 / 2) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) :
    ‖(∑ p ∈ (Finset.Ico ⌈X⌉₊ ⌈(1 + η) * X⌉₊).filter Nat.Prime, f p) -
      ∑ n ∈ Finset.Ico ⌈X⌉₊ ⌈(1 + η) * X⌉₊,
        (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) : ℝ) : ℂ) * f n‖ ≤
      8 * Real.sqrt X := by
  set I := Finset.Ico ⌈X⌉₊ ⌈(1 + η) * X⌉₊
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hdiff_eq : (∑ p ∈ I.filter Nat.Prime, f p) -
      ∑ n ∈ I, (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) : ℝ) : ℂ) * f n =
      -(∑ n ∈ I.filter (fun n ↦ ¬ n.Prime),
          (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) : ℝ) : ℂ) * f n) := by
    rw [← Finset.sum_filter_add_sum_filter_not I Nat.Prime
      (fun n ↦ (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) : ℝ) : ℂ) * f n)]
    have hprime_eq : ∑ n ∈ I.filter Nat.Prime,
        (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) : ℝ) : ℂ) * f n =
        ∑ p ∈ I.filter Nat.Prime, f p := Finset.sum_congr rfl fun p hp ↦ by
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
      have hlogp_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).ne'
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr, div_self hlogp_ne,
        Complex.ofReal_one, one_mul]
    rw [hprime_eq]; ring
  rw [hdiff_eq, norm_neg]
  have htri : ‖∑ n ∈ I.filter (fun n ↦ ¬ n.Prime),
      (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) : ℝ) : ℂ) * f n‖ ≤
      (∑ n ∈ I.filter (fun n ↦ ¬ n.Prime), ArithmeticFunction.vonMangoldt n) / Real.log X := by
    rw [Finset.sum_div]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    have hXn : X ≤ (n : ℝ) := Nat.ceil_le.mp (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
    have hlogn : Real.log X ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) hXn
    rw [norm_mul, hf, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith))]
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hlogX_pos hlogn
  have hsub_Ioc : I.filter (fun n ↦ ¬ n.Prime) ⊆
      (Finset.Ioc 0 ⌊2 * X⌋₊).filter (fun n ↦ ¬ n.Prime) := fun n hn ↦ by
    obtain ⟨hnI, hnp⟩ := Finset.mem_filter.mp hn; obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hnI
    have hXn := Nat.ceil_le.mp hlo; have hn_lt := Nat.lt_ceil.mp hhi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨by exact_mod_cast (by linarith : (0 : ℝ) < n), Nat.le_floor (by nlinarith)⟩, hnp⟩
  have hnot_prime_sum : ∑ n ∈ I.filter (fun n ↦ ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      8 * Real.sqrt X * Real.log X := by
    have h1 : ∑ n ∈ I.filter (fun n ↦ ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
        Chebyshev.psi (2 * X) - Chebyshev.theta (2 * X) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc
        fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hsqrt2 : Real.sqrt (2 * X) ≤ 2 * Real.sqrt X := by
      rw [Real.sqrt_mul zero_le_two]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩)
        (Real.sqrt_nonneg X)
    have hlog2X : Real.log (2 * X) ≤ 2 * Real.log X :=
      (Real.log_le_log (by positivity) (by nlinarith : 2 * X ≤ X ^ 2)).trans_eq (Real.log_pow X 2)
    exact (h1.trans (Chebyshev.psi_sub_theta_le (x := 2 * X) (by linarith))).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hsqrt2 zero_le_two) hlog2X
        (Real.log_nonneg (by linarith)) (by positivity)).trans_eq (by ring))
  exact htri.trans ((div_le_div_of_nonneg_right hnot_prime_sum hlogX_pos.le).trans_eq
    (by field_simp [hlogX_pos.ne']))

/-- Log-free Weyl rational-approximation estimate for polynomial exponential sums over primes in
short intervals $[X, (1 + \eta) X)$: for every $m \ge 1$, there exists $C \ge 1$ such that if
$X \ge 2$, $\delta, \eta \in (0, 1/2)$, and
$\bigl|\sum_{X \le p < (1+\eta)X} e(p^m \theta)\bigr| \ge \delta \eta X / \log X$, then there
exists $1 \le q \le (\eta \delta)^{-C}$ satisfying
$\|\theta q\|_{\mathbb{R}/\mathbb{Z}} \le (\eta \delta)^{-C} X^{-m}$. -/
theorem log_free_weyl_two (m : ℕ) (hm : 1 ≤ m) :
    ∃ C ≥ (1 : ℝ), ∀ {X δ η θ : ℝ}, 2 ≤ X → 0 < δ → δ < 1 / 2 → 0 < η → η < 1 / 2 →
      δ * η * X / Real.log X ≤
        ‖∑ p ∈ (Finset.Ico ⌈X⌉₊ ⌈(1 + η) * X⌉₊).filter Nat.Prime,
          CircleMethod.stdExp ((p : ℝ) ^ m * θ)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (η * δ) ^ (-C) ∧
        Real.distInt (θ * (q : ℝ)) ≤ (η * δ) ^ (-C) * (X ^ m)⁻¹ := by
  obtain ⟨C₁_raw, hC₁_raw, hweyl1⟩ := log_free_weyl m hm
  set B₁ : ℕ := ⌈C₁_raw⌉₊
  have hB₁_pos : 1 ≤ B₁ := by exact_mod_cast (hC₁_raw.trans (Nat.le_ceil C₁_raw))
  set B₂ : ℕ := max (28 * m + 1) (4 * B₁ + m)
  have hB₂_pos : 1 ≤ B₂ := le_trans (by omega : 1 ≤ 28 * m + 1) (le_max_left _ _)
  refine ⟨(B₂ : ℝ), by exact_mod_cast hB₂_pos, fun {X δ η θ} hX hδ0 hδ hη0 hη hsum ↦ ?_⟩
  have hηδ_pos : 0 < η * δ := mul_pos hη0 hδ0
  have hinv_gt4 : 4 < (η * δ)⁻¹ := (lt_inv_comm₀ (by norm_num) hηδ_pos).mpr (by nlinarith)
  have hinv_pow : ((η * δ)⁻¹) ^ B₂ = (η * δ) ^ (-(B₂ : ℝ)) := by
    rw [Real.rpow_neg hηδ_pos.le, ← Real.inv_rpow hηδ_pos.le, Real.rpow_natCast]
  rw [← hinv_pow]
  rcases le_or_gt X ((64 : ℝ) ^ 4 * ((η * δ)⁻¹) ^ 4) with hX_small | hX_gt
  · refine ⟨1, le_rfl, by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ (η * δ)⁻¹), ?_⟩
    rw [Nat.cast_one, mul_one]
    have h64 : (64 : ℝ) ≤ ((η * δ)⁻¹) ^ 6 :=
      (by norm_num : (64 : ℝ) ≤ 2 ^ 6).trans (pow_le_pow_left₀ zero_le_two (by linarith) 6)
    have hX_pow28 : X ≤ ((η * δ)⁻¹) ^ 28 :=
      hX_small.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h64 4)
        (by positivity)).trans_eq (by ring))
    have hXm : X ^ m ≤ ((η * δ)⁻¹) ^ B₂ :=
      ((pow_le_pow_left₀ (by linarith) hX_pow28 m).trans_eq (pow_mul _ 28 m).symm).trans
        (pow_le_pow_right₀ (by linarith)
          (le_trans (by omega : 28 * m ≤ 28 * m + 1) (le_max_left _ _)))
    refine (Real.distInt_le_half θ).trans ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans ?_)
    rw [le_mul_inv_iff₀ (by positivity)]; simpa using hXm
  · have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
    set u : ℝ := Real.sqrt (Real.sqrt X)
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hu_sq : u ^ 2 = Real.sqrt X := Real.sq_sqrt (Real.sqrt_nonneg X)
    have hu4 : u ^ 4 = X := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu_sq, Real.sq_sqrt (by linarith)]
    have hu_gt : 64 * (η * δ)⁻¹ < u := by
      by_contra! hle; have hp := pow_le_pow_left₀ hu_pos.le hle 4; rw [hu4, mul_pow] at hp; linarith
    have hlogX_le_4u : Real.log X ≤ 4 * u := by
      rw [← hu4, Real.log_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)) (by norm_num)
    have hsqrt_err : 8 * Real.sqrt X ≤ (1 / 2 : ℝ) * (δ * η * X / Real.log X) := by
      rw [mul_div_assoc', le_div_iff₀ hlogX_pos]
      have h64 : 64 < η * δ * u := by
        have := mul_lt_mul_of_pos_left hu_gt hηδ_pos
        rwa [← mul_assoc, mul_comm (η * δ) 64, mul_assoc, mul_inv_cancel₀ hηδ_pos.ne',
          mul_one] at this
      calc 8 * Real.sqrt X * Real.log X
          ≤ 8 * u ^ 2 * (4 * u) := by
            rw [← hu_sq]; exact mul_le_mul_of_nonneg_left hlogX_le_4u (by positivity)
        _ ≤ (1 / 2 : ℝ) * (η * δ * u) * u ^ 3 :=
            (by ring : 8 * u ^ 2 * (4 * u) = (1 / 2 : ℝ) * 64 * u ^ 3).trans_le
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h64.le (by positivity)) (by positivity))
        _ = (1 / 2 : ℝ) * (δ * η * X) := by rw [← hu4]; ring
    let f : ℕ → ℂ := fun n ↦ CircleMethod.stdExp ((n : ℝ) ^ m * θ)
    have hvm_lb : (1 / 2 : ℝ) * (δ * η * X / Real.log X) ≤
        ‖∑ n ∈ Finset.Ico ⌈X⌉₊ ⌈(1 + η) * X⌉₊,
          (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) : ℝ) : ℂ) * f n‖ := by
      have hdiff := norm_sum_Ico_prime_sub_vonMangoldt_div_log_le hX hη0 hη f
        (fun _ ↦ CircleMethod.norm_stdExp _)
      have htri := norm_le_norm_sub_add
        (∑ p ∈ (Finset.Ico ⌈X⌉₊ ⌈(1 + η) * X⌉₊).filter Nat.Prime, f p)
        (∑ n ∈ Finset.Ico ⌈X⌉₊ ⌈(1 + η) * X⌉₊,
          (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) : ℝ) : ℂ) * f n)
      linarith
    set M : ℕ := ⌈X⌉₊; set B : ℕ := ⌈(1 + η) * X⌉₊
    have hM_ge2 : 2 ≤ M := by simpa using Nat.ceil_mono hX
    have hMB_lt : M < B := by
      by_contra! hge
      rw [Finset.Ico_eq_empty_of_le hge, Finset.sum_empty, norm_zero] at hvm_lb
      linarith [show 0 < (1 / 2 : ℝ) * (δ * η * X / Real.log X) by positivity]
    set K : ℕ := B - 1; have hMK : M ≤ K := by omega
    have hIco_eq : Finset.Ico M B = Finset.Icc M K := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    let S : ℕ → ℂ := fun k ↦ ∑ n ∈ Finset.Icc 1 k, (ArithmeticFunction.vonMangoldt n : ℂ) * f n
    let w : ℕ → ℝ := fun n ↦ (Real.log (n : ℝ))⁻¹
    have hS_step : ∀ n : ℕ, 1 ≤ n →
        S n - S (n - 1) = (ArithmeticFunction.vonMangoldt n : ℂ) * f n := fun n hn ↦ by
      have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      dsimp [S]
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_sub_cancel_right]
    have hrew_abel : ∑ n ∈ Finset.Ico M B,
        (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) : ℝ) : ℂ) * f n =
        S K * (w K : ℂ) - S (M - 1) * (w M : ℂ) +
          ∑ n ∈ Finset.Icc M (K - 1), S n * (((w n - w (n + 1)) : ℝ) : ℂ) := by
      rw [hIco_eq, ← sum_Icc_abel_sub (by omega) hMK S w]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hS_step n (le_trans (by omega) (Finset.mem_Icc.mp hn).1)]; dsimp [w]; push_cast; ring
    obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.Icc (M - 1) K)
      (fun k ↦ ‖S k‖) ⟨M, Finset.mem_Icc.mpr ⟨by omega, hMK⟩⟩
    have hw_pos : ∀ n : ℕ, M ≤ n → 0 < w n := fun n hn ↦ by
      dsimp [w]; exact inv_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    have hw_anti : ∀ n ∈ Finset.Icc M (K - 1), 0 ≤ w n - w (n + 1) := fun n hn ↦ by
      have hnM : M ≤ n := (Finset.mem_Icc.mp hn).1
      exact sub_nonneg.mpr (inv_anti₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast Nat.le_succ n)))
    have hab_ub : ‖∑ n ∈ Finset.Ico M B,
        (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) : ℝ) : ℂ) * f n‖ ≤
        2 * (Real.log X)⁻¹ * ‖S k₀‖ := by
      rw [hrew_abel]
      have h1 : ‖S K * (w K : ℂ)‖ ≤ ‖S k₀‖ * w K := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos K hMK)]
        exact mul_le_mul_of_nonneg_right
          (hk₀_max K (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) (hw_pos K hMK).le
      have h2 : ‖S (M - 1) * (w M : ℂ)‖ ≤ ‖S k₀‖ * w M := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos M le_rfl)]
        exact mul_le_mul_of_nonneg_right
          (hk₀_max (M - 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) (hw_pos M le_rfl).le
      have h3 : ‖∑ n ∈ Finset.Icc M (K - 1), S n * (((w n - w (n + 1)) : ℝ) : ℂ)‖ ≤
          ‖S k₀‖ * (w M - w K) := by
        have hterm : ∀ n ∈ Finset.Icc M (K - 1),
            ‖S n * (((w n - w (n + 1)) : ℝ) : ℂ)‖ ≤ ‖S k₀‖ * (w n - w (n + 1)) := fun n hn ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_anti n hn)]
          have hn' := Finset.mem_Icc.mp hn
          exact mul_le_mul_of_nonneg_right
            (hk₀_max n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (hw_anti n hn)
        exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans_eq
          (by rw [← Finset.mul_sum, sum_Icc_telescoping_sub (by omega) hMK])
      have htri := ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
        (add_le_add (add_le_add h1 h2) h3)
      have hwM_le : w M ≤ (Real.log X)⁻¹ :=
        inv_anti₀ hlogX_pos (Real.log_le_log (by linarith) (Nat.le_ceil X))
      nlinarith [norm_nonneg (S k₀)]
    have hSk₀_lb : (η * δ / 4) * X ≤ ‖S k₀‖ := by
      have hcomb : ((η * δ) * X / 2) * (Real.log X)⁻¹ ≤ (2 * ‖S k₀‖) * (Real.log X)⁻¹ :=
        (by ring : ((η * δ) * X / 2) * (Real.log X)⁻¹ =
          (1 / 2 : ℝ) * (δ * η * X / Real.log X)).trans_le
          (hvm_lb.trans (hab_ub.trans_eq (by ring)))
      linarith [le_of_mul_le_mul_right hcomb (inv_pos.mpr hlogX_pos)]
    obtain ⟨hk₀_lo, hk₀_hi⟩ := Finset.mem_Icc.mp hk₀_mem
    have hk₀_pos : 1 ≤ k₀ := by omega
    have hk₀_le_2X : (k₀ : ℝ) ≤ 2 * X := by
      have hK_lt : (K : ℝ) < (1 + η) * X := Nat.lt_ceil.mp (by omega : K < B)
      have h1 : (k₀ : ℝ) ≤ K := by exact_mod_cast hk₀_hi
      nlinarith
    have hX_le_2k₀ : X ≤ 2 * (k₀ : ℝ) := by
      have hk₀_M : (M : ℝ) - 1 ≤ (k₀ : ℝ) := by
        have : ((M - 1 : ℕ) : ℝ) ≤ k₀ := by exact_mod_cast hk₀_lo
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      linarith [Nat.le_ceil X]
    have hweyl_in : (η * δ / 8) * (k₀ : ℝ) ≤
        ‖∑ n ∈ Finset.Icc 1 ⌊(k₀ : ℝ)⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) ^ m * θ)‖ := by
      rw [Nat.floor_natCast]
      exact (by nlinarith : (η * δ / 8) * (k₀ : ℝ) ≤ (η * δ / 4) * X).trans hSk₀_lb
    obtain ⟨q, hq1, hq_le, hq_dist⟩ :=
      hweyl1 (Nat.cast_pos.mpr hk₀_pos) (by positivity) (by nlinarith) hweyl_in
    have hp_eps : (η * δ / 8) ^ (-C₁_raw) ≤ ((η * δ)⁻¹) ^ (4 * B₁) := by
      have h1 : (η * δ / 8) ^ (-C₁_raw) = (8 * (η * δ)⁻¹) ^ C₁_raw := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
        congr 1; field_simp [hηδ_pos.ne']
      have h8_3 : (8 : ℝ) ≤ ((η * δ)⁻¹) ^ 3 :=
        (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ zero_le_two (by linarith) 3)
      have h8 : 8 * (η * δ)⁻¹ ≤ ((η * δ)⁻¹) ^ 4 :=
        (mul_le_mul_of_nonneg_right h8_3 (by positivity)).trans_eq (by ring)
      exact (h1 ▸ (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil C₁_raw)).trans_eq
        (Real.rpow_natCast _ B₁)).trans
        ((pow_le_pow_left₀ (by positivity) h8 B₁).trans_eq (pow_mul _ 4 B₁).symm)
    have hk₀m_inv : (((k₀ : ℝ) ^ m))⁻¹ ≤ ((η * δ)⁻¹) ^ m * (X ^ m)⁻¹ := by
      have hXm : X ^ m ≤ (2 : ℝ) ^ m * (k₀ : ℝ) ^ m :=
        (pow_le_pow_left₀ (by linarith) hX_le_2k₀ m).trans_eq (mul_pow _ _ _)
      have h2m : (2 : ℝ) ^ m ≤ ((η * δ)⁻¹) ^ m := pow_le_pow_left₀ zero_le_two (by linarith) m
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      exact (((mul_inv_cancel₀ (by positivity : X ^ m ≠ 0)).symm.trans_le
        (mul_le_mul_of_nonneg_right hXm (by positivity))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2m (by positivity))
          (by positivity))).trans_eq (by ring)
    refine ⟨q, hq1, (hq_le.trans hp_eps).trans (pow_le_pow_right₀ (by linarith)
      (le_trans (by omega : 4 * B₁ ≤ 4 * B₁ + m) (le_max_right _ _))), ?_⟩
    exact ((hq_dist.trans (mul_le_mul hp_eps hk₀m_inv (by positivity) (by positivity))).trans_eq
      (by rw [← mul_assoc, ← pow_add])).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (le_max_right _ _))
        (by positivity))

end Papers.arxiv_2511_09365
