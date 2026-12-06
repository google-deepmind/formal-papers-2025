module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12297.PrimeIndicator
public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Polylog--Zeta Factorization, Zeta Reconstruction, and Analytic $q$-Analogs

Formalizes Section 5 (`sec:application-key-results`) and Appendix C (`thm:polylog-zeta`,
`app:fdlift-proofs`) of `arXiv:2509.12297v1` (`fejer_kernel_lift.tex`):

1. **Polylog--$\zeta$ factorization (`thm:polylog-zeta`)**: Dirichlet series identities for
   $\mathfrak{S}(n, q)$ and $\mathfrak{F}(n, q)$ ($n \ge 2$) when $|q| > 1$ and $\Re s > 1$,
   together with real-axis versions for $q > 1$.
2. **Repaired reconstruction of $\zeta(s)$ (`cor:reconstruct-zeta` and Remark)**:
   non-vanishing of $\mathrm{Li}_s(1/q) - q^{-1}$ and the quotient representation of $\zeta(s)$
   both on the real regime $q > 1, s > 1$ (where $\mathrm{Li}_s(1/q) \in (0, \infty)$) and on
   the complex domain $|q| \ge 1 + (2/3)^{\Re s}$ (including $|q| \ge 5/3$) with $\Re s > 1$.
3. **Analytic $q$-analogs $\mathfrak{F}_\tau(z, q)$ and $\mathfrak{F}_\sigma(z, q)$
   (`thm:q-analog-limit`)**: definitions on the principal branch $(1/q)^z$, entireness for
   $|q| > 1$, integer-branch bridges, divisor-polynomial evaluations at $n \ge 2$, limits as
   $q \to 1^+$ to $\tau(n) - 2$ and $\sigma(n) - n - 1$, and non-integer divergence.

## Main declarations

* `LSeries_fejerSum_ge_two`, `LSeries_primeIndicator_ge_two` (`thm:polylog-zeta`).
* `polylog_sub_inv_ofReal_ne_zero`, `riemannZeta_eq_LSeries_fejerSum_div_ofReal`,
  `polylog_sub_inv_ne_zero_of_le_norm`, `riemannZeta_eq_LSeries_fejerSum_div`,
  `riemannZeta_eq_LSeries_fejerSum_div_of_five_thirds_le` (repaired `cor:reconstruct-zeta` and
  Remark).
* `qAnalogTau`, `qAnalogSigma`, `differentiable_qAnalogTau`, `differentiable_qAnalogSigma`,
  `qAnalogTau_natCast`, `qAnalogSigma_natCast`, `tendsto_qAnalogTau_natCast`,
  `tendsto_qAnalogSigma_natCast`, `tendsto_qAnalogTau_re_atTop_of_not_int`,
  `tendsto_qAnalogSigma_re_atTop_of_not_int` (`thm:q-analog-limit`).

## Source correspondence (`arXiv:2509.12297v1`)

* Section 5.1: `thm:polylog-zeta`, repaired `cor:reconstruct-zeta`, and Remark.
* Section 5.2 and Appendix C (`app:fdlift-proofs`): `qAnalogTau`, `qAnalogSigma`, entireness,
  `thm:q-analog-limit`, and non-integer divergence at $q \to 1^+$.

## Formalization Notes

* In `cor:reconstruct-zeta` (`fejer_kernel_lift.tex` L1128--1134), $\mathrm{Li}_s(1/q) - q^{-1}$
  can vanish on $|q| > 1$, $\Re s > 1$ near $|q| \approx 1$ for large $|\mathrm{Im}\, s|$, and
  positivity in the Remark (L1135--1137) requires real $s > 1$ (witnessed in `Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter Set ArithmeticFunction
open scoped Topology LSeries.notation ArithmeticFunction.sigma

/-! ### Auxiliary Lemmas -/

private lemma one_lt_norm_ofReal_pz {q : ℝ} (hq : 1 < q) : 1 < ‖(q : ℂ)‖ := by
  simpa [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ q)] using hq

private lemma norm_inv_lt_one_of_one_lt {q : ℂ} (hq : 1 < ‖q‖) : ‖1 / q‖ < 1 := by
  rw [one_div, norm_inv]; exact inv_lt_one_of_one_lt₀ hq

private lemma ne_zero_of_one_lt_norm_pz {q : ℂ} (hq : 1 < ‖q‖) :
    q ≠ 0 ∧ q - 1 ≠ 0 ∧ 1 / q ≠ 0 := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨hq0, fun h ↦ ?_, one_div_ne_zero hq0⟩
  have hnorm1 : ‖q‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
  linarith

private lemma one_div_pow_eq_cpow_neg (q : ℂ) (i : ℕ) : (1 / q) ^ i = q ^ (-(i : ℂ)) := by
  rw [one_div, inv_pow, Complex.cpow_neg, Complex.cpow_natCast]

private lemma summable_polylog_tail (s : ℂ) {q : ℂ} (hq : 1 < ‖q‖) :
    Summable (fun n : ℕ ↦ (1 / q) ^ (n + 2) / ((n + 2 : ℂ) ^ s)) :=
  ((summable_nat_add_iff 1).mpr
    (Complex.summable_polylog_term s (norm_inv_lt_one_of_one_lt hq))).congr fun n ↦ by
      push_cast; ring_nf

/-! ### Polylogarithm Bridge and `thm:polylog-zeta` -/

/-- At `z = 1`, `fejerSum q 1 = 0`. -/
@[simp] theorem fejerSum_one (q : ℂ) : fejerSum q (1 : ℂ) = 0 := by
  have hempty : ((1 : ℕ).divisors.filter (fun d ↦ 2 ≤ d)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun d hd ↦ by
      rw [Nat.divisors_one, Finset.mem_singleton] at hd; omega
  rw [show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, fejerSum_natCast q (n := 1) (le_refl 1),
    hempty, Finset.sum_empty, mul_zero]

/-- At `z = 1`, `primeIndicator q 1 = -(q - 1)` for `q ≠ 0`, explaining why the Dirichlet
series for `primeIndicator` in `thm:polylog-zeta` sums over `n ≥ 2`. -/
theorem primeIndicator_one {q : ℂ} (hq : q ≠ 0) : primeIndicator q (1 : ℂ) = -(q - 1) := by
  rw [primeIndicator_def, fejerSum_one, zero_sub, Complex.cpow_neg_one]
  rw [show (q - 1) * q * q⁻¹ = q - 1 by field_simp [hq]]

/-- Shifted series representation of $\mathrm{Li}_s(1/q) - q^{-1}$ for $|q| > 1$. -/
theorem polylog_sub_inv_eq_tsum_add_two (s : ℂ) {q : ℂ} (hq : 1 < ‖q‖) :
    Complex.polylog s (1 / q) - q⁻¹ =
      ∑' n : ℕ, (1 / q) ^ (n + 2) / ((n + 2 : ℂ) ^ s) := by
  have hs := Complex.summable_polylog_term s (norm_inv_lt_one_of_one_lt hq)
  rw [Complex.polylog_def, hs.tsum_eq_zero_add,
    show (1 / q) ^ (0 + 1) / (((0 : ℕ) : ℂ) + 1) ^ s = q⁻¹ by simp, add_sub_cancel_left]
  exact tsum_congr fun n ↦ by push_cast; ring_nf

/-- Series bridge $\mathrm{Li}_s(1/q) - q^{-1} = \sum_{i \ge 2} q^{-i} i^{-s}$ for
$|q| > 1$ and arbitrary $s \in \mathbb{C}$. -/
theorem polylog_sub_inv_eq_tsum (s : ℂ) {q : ℂ} (hq : 1 < ‖q‖) :
    Complex.polylog s (1 / q) - q⁻¹ =
      ∑' i : ℕ, (if i < 2 then 0 else q ^ (-(i : ℂ))) / (i : ℂ) ^ s := by
  have hs_full :
      Summable (fun i : ℕ ↦ (if i < 2 then 0 else q ^ (-(i : ℂ))) / (i : ℂ) ^ s) := by
    rw [← summable_nat_add_iff 2]
    exact (summable_polylog_tail s hq).congr fun n ↦ by
      rw [ite_eq_right_iff.mpr (by omega), one_div_pow_eq_cpow_neg]; push_cast; rfl
  rw [polylog_sub_inv_eq_tsum_add_two s hq, ← hs_full.sum_add_tsum_nat_add 2,
    Finset.sum_eq_zero (fun i hi ↦ by simp [Finset.mem_range.mp hi]), zero_add]
  exact tsum_congr fun n ↦ by
    rw [ite_eq_right_iff.mpr (by omega), one_div_pow_eq_cpow_neg]; push_cast; rfl

/-- `LSeriesSummable` for the unnormalized weights `i ↦ 1_{i ≥ 2} q^{-i}` when `1 < ‖q‖`. -/
theorem LSeriesSummable_rawWeight (s : ℂ) {q : ℂ} (hq : 1 < ‖q‖) :
    LSeriesSummable (fun i : ℕ ↦ if i < 2 then 0 else q ^ (-(i : ℂ))) s := by
  change Summable (LSeries.term (fun i : ℕ ↦ if i < 2 then 0 else q ^ (-(i : ℂ))) s)
  rw [← summable_nat_add_iff 2]
  exact (summable_polylog_tail s hq).congr fun n ↦ by
    rw [LSeries.term_of_ne_zero (by omega), ite_eq_right_iff.mpr (by omega),
      one_div_pow_eq_cpow_neg]
    push_cast; rfl

/-- `LSeries` evaluation for the unnormalized weights `i ↦ 1_{i ≥ 2} q^{-i}` when `1 < ‖q‖`. -/
theorem LSeries_rawWeight (s : ℂ) {q : ℂ} (hq : 1 < ‖q‖) :
    LSeries (fun i : ℕ ↦ if i < 2 then 0 else q ^ (-(i : ℂ))) s =
      Complex.polylog s (1 / q) - q⁻¹ := by
  rw [LSeries_def₀ (by simp), polylog_sub_inv_eq_tsum s hq]

/-- `LSeriesSummable` for `primeWeight q` when `1 < ‖q‖` and arbitrary `s : ℂ`. -/
theorem LSeriesSummable_primeWeight (s : ℂ) {q : ℂ} (hq : 1 < ‖q‖) :
    LSeriesSummable (primeWeight q) s := by
  have hterm : LSeries.term (primeWeight q) s = fun i ↦ ((q - 1) * q) *
      LSeries.term (fun j : ℕ ↦ if j < 2 then 0 else q ^ (-(j : ℂ))) s i := by
    ext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [LSeries.term_of_ne_zero hi, LSeries.term_of_ne_zero hi, primeWeight_def]
      split_ifs <;> ring
  change Summable (LSeries.term (primeWeight q) s)
  rw [hterm]
  exact (LSeriesSummable_rawWeight s hq).mul_left ((q - 1) * q)

/-- Exact evaluation of `LSeries (primeWeight q) s` for `1 < ‖q‖`:
$A(s) = (q - 1) q (\mathrm{Li}_s(1/q) - q^{-1})$. -/
theorem LSeries_primeWeight (s : ℂ) {q : ℂ} (hq : 1 < ‖q‖) :
    LSeries (primeWeight q) s = (q - 1) * q * (Complex.polylog s (1 / q) - q⁻¹) := by
  rw [LSeries_def₀ (by simp), ← LSeries_rawWeight s hq, LSeries_def₀ (by simp), ← tsum_mul_left]
  exact tsum_congr fun i ↦ by rw [primeWeight_def]; split_ifs <;> ring

/-- Absolute convergence of $\sum_{n \ge 1} \mathfrak{S}(n, q) n^{-s}$ for $|q| > 1$ and
$\Re s > 1$ (`thm:polylog-zeta`). -/
theorem LSeriesSummable_fejerSum_natCast {q s : ℂ} (hq : 1 < ‖q‖) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ fejerSum q (n : ℂ)) s := by
  refine (LSeriesSummable_congr s fun {n} hn ↦ ?_).mpr
    ((LSeriesSummable_primeWeight s hq).convolution (LSeriesSummable_one_iff.mpr hs))
  rw [fejerSum_eq_fdLift, fdLift_natCast_eq_convolution (primeWeight q) (Nat.pos_of_ne_zero hn)]

private lemma fejerSum_ge_two_congr (q : ℂ) {n : ℕ} (hn : n ≠ 0) :
    (if n < 2 then 0 else fejerSum q (n : ℂ)) = fejerSum q (n : ℂ) := by
  rcases Nat.lt_trichotomy n 1 with h0 | rfl | _
  · omega
  · simp
  · rw [ite_eq_right_iff.mpr (by omega)]

/-- Absolute convergence of $\sum_{n \ge 2} \mathfrak{S}(n, q) n^{-s}$ for $|q| > 1$ and
$\Re s > 1$ (`thm:polylog-zeta`). -/
theorem LSeriesSummable_fejerSum_ge_two {q s : ℂ} (hq : 1 < ‖q‖) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ if n < 2 then 0 else fejerSum q (n : ℂ)) s :=
  (LSeriesSummable_congr s (fejerSum_ge_two_congr q)).mpr (LSeriesSummable_fejerSum_natCast hq hs)

/-- Polylog--$\zeta$ factorization (`thm:polylog-zeta`) for `fejerSum`:
$\sum_{n \ge 1} \mathfrak{S}(n, q) n^{-s} =
(q - 1) q\,\zeta(s)\,(\mathrm{Li}_s(1/q) - q^{-1})$. -/
theorem LSeries_fejerSum_natCast {q s : ℂ} (hq : 1 < ‖q‖) (hs : 1 < s.re) :
    LSeries (fun n ↦ fejerSum q (n : ℂ)) s =
      (q - 1) * q * riemannZeta s * (Complex.polylog s (1 / q) - q⁻¹) := by
  rw [LSeries_congr (fun {n} _ ↦ fejerSum_eq_fdLift q (n : ℂ)) s,
    LSeries_fdLift_natCast hs (LSeriesSummable_primeWeight s hq), LSeries_primeWeight s hq]
  ring

/-- Polylog--$\zeta$ factorization (`thm:polylog-zeta`) for
$\sum_{n \ge 2} \mathfrak{S}(n, q) n^{-s}$. -/
theorem LSeries_fejerSum_ge_two {q s : ℂ} (hq : 1 < ‖q‖) (hs : 1 < s.re) :
    LSeries (fun n ↦ if n < 2 then 0 else fejerSum q (n : ℂ)) s =
      (q - 1) * q * riemannZeta s * (Complex.polylog s (1 / q) - q⁻¹) := by
  rw [LSeries_congr (fejerSum_ge_two_congr q) s, LSeries_fejerSum_natCast hq hs]

/-- `LSeriesHasSum` statement of `thm:polylog-zeta` for $\mathfrak{S}(n, q)$ ($n \ge 2$). -/
theorem LSeriesHasSum_fejerSum_ge_two {q s : ℂ} (hq : 1 < ‖q‖) (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ if n < 2 then 0 else fejerSum q (n : ℂ)) s
      ((q - 1) * q * riemannZeta s * (Complex.polylog s (1 / q) - q⁻¹)) :=
  LSeriesHasSum_iff.mpr
    ⟨LSeriesSummable_fejerSum_ge_two hq hs, LSeries_fejerSum_ge_two hq hs⟩

private lemma primeIndicator_ge_two_eq_sub (q : ℂ) (n : ℕ) :
    (if n < 2 then (0 : ℂ) else primeIndicator q (n : ℂ)) =
      (if n < 2 then 0 else fejerSum q (n : ℂ)) - primeWeight q n := by
  rw [primeWeight_def, primeIndicator_def]; split_ifs <;> ring

/-- Absolute convergence of $\sum_{n \ge 2} \mathfrak{F}(n, q) n^{-s}$ for $|q| > 1$ and
$\Re s > 1$ (`thm:polylog-zeta`). -/
theorem LSeriesSummable_primeIndicator_ge_two {q s : ℂ} (hq : 1 < ‖q‖) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ if n < 2 then 0 else primeIndicator q (n : ℂ)) s := by
  rw [show (fun n : ℕ ↦ if n < 2 then (0 : ℂ) else primeIndicator q (n : ℂ)) =
      (fun n : ℕ ↦ if n < 2 then (0 : ℂ) else fejerSum q (n : ℂ)) - primeWeight q from
    funext (primeIndicator_ge_two_eq_sub q)]
  exact (LSeriesSummable_fejerSum_ge_two hq hs).sub (LSeriesSummable_primeWeight s hq)

/-- Polylog--$\zeta$ factorization (`thm:polylog-zeta`) for `primeIndicator` over $n \ge 2$:
$\sum_{n \ge 2} \mathfrak{F}(n, q) n^{-s} =
(q - 1) q\,(\zeta(s) - 1)\,(\mathrm{Li}_s(1/q) - q^{-1})$. -/
theorem LSeries_primeIndicator_ge_two {q s : ℂ} (hq : 1 < ‖q‖) (hs : 1 < s.re) :
    LSeries (fun n ↦ if n < 2 then 0 else primeIndicator q (n : ℂ)) s =
      (q - 1) * q * (riemannZeta s - 1) * (Complex.polylog s (1 / q) - q⁻¹) := by
  rw [show (fun n : ℕ ↦ if n < 2 then (0 : ℂ) else primeIndicator q (n : ℂ)) =
      (fun n : ℕ ↦ if n < 2 then (0 : ℂ) else fejerSum q (n : ℂ)) - primeWeight q from
    funext (primeIndicator_ge_two_eq_sub q),
    LSeries_sub (LSeriesSummable_fejerSum_ge_two hq hs) (LSeriesSummable_primeWeight s hq),
    LSeries_fejerSum_ge_two hq hs, LSeries_primeWeight s hq]
  ring

/-- `LSeriesHasSum` statement of `thm:polylog-zeta` for $\mathfrak{F}(n, q)$ ($n \ge 2$). -/
theorem LSeriesHasSum_primeIndicator_ge_two {q s : ℂ} (hq : 1 < ‖q‖) (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ if n < 2 then 0 else primeIndicator q (n : ℂ)) s
      ((q - 1) * q * (riemannZeta s - 1) * (Complex.polylog s (1 / q) - q⁻¹)) :=
  LSeriesHasSum_iff.mpr
    ⟨LSeriesSummable_primeIndicator_ge_two hq hs, LSeries_primeIndicator_ge_two hq hs⟩

/-- Real-axis `thm:polylog-zeta` for the normalized Fejér sum when real `q > 1` and `1 < s.re`. -/
theorem LSeries_fejerSumReal_ge_two {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ if n < 2 then 0 else (((q - 1) * q * rawSumReal q (n : ℝ) : ℝ) : ℂ)) s =
      ((q : ℂ) - 1) * (q : ℂ) * riemannZeta s *
        (Complex.polylog s (1 / (q : ℂ)) - (q : ℂ)⁻¹) := by
  have hcongr : ∀ {n : ℕ}, n ≠ 0 →
      (if n < 2 then (0 : ℂ) else (((q - 1) * q * rawSumReal q (n : ℝ) : ℝ) : ℂ)) =
        if n < 2 then 0 else fejerSum (q : ℂ) (n : ℂ) := fun {n} _ ↦ by
    split_ifs
    · rfl
    · rw [fejerSum_def]; push_cast; rw [ofReal_rawSumReal hq (n : ℝ), Complex.ofReal_natCast]
  rw [LSeries_congr hcongr s, LSeries_fejerSum_ge_two (one_lt_norm_ofReal_pz hq) hs]

/-- Real-axis `thm:polylog-zeta` for `primeIndicatorReal` when real `q > 1` and `1 < s.re`. -/
theorem LSeries_primeIndicatorReal_ge_two {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ if n < 2 then 0 else (primeIndicatorReal q (n : ℝ) : ℂ)) s =
      ((q : ℂ) - 1) * (q : ℂ) * (riemannZeta s - 1) *
        (Complex.polylog s (1 / (q : ℂ)) - (q : ℂ)⁻¹) := by
  have hcongr : ∀ {n : ℕ}, n ≠ 0 →
      (if n < 2 then (0 : ℂ) else (primeIndicatorReal q (n : ℝ) : ℂ)) =
        if n < 2 then 0 else primeIndicator (q : ℂ) (n : ℂ) := fun {n} _ ↦ by
    split_ifs
    · rfl
    · rw [ofReal_primeIndicatorReal hq (n : ℝ), Complex.ofReal_natCast]
  rw [LSeries_congr hcongr s, LSeries_primeIndicator_ge_two (one_lt_norm_ofReal_pz hq) hs]

/-! ### Repaired $\zeta(s)$ Reconstruction (`cor:reconstruct-zeta` and Remark) -/

private lemma ofReal_tsum_polylog_pos {q : ℝ} (hq : 1 < q) (s : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hsumC : Summable (fun n : ℕ ↦ (1 / (q : ℂ)) ^ (n + k) / ((n + k : ℂ) ^ (s : ℂ)))) :
    0 < (∑' n : ℕ, (1 / (q : ℂ)) ^ (n + k) / ((n + k : ℂ) ^ (s : ℂ))).re ∧
      (∑' n : ℕ, (1 / (q : ℂ)) ^ (n + k) / ((n + k : ℂ) ^ (s : ℂ))).im = 0 := by
  let f : ℕ → ℝ := fun n ↦ (1 / q) ^ (n + k) / (n + k : ℝ) ^ s
  have hf : ∀ n : ℕ, 0 < f n := fun n ↦ by
    have : (0 : ℝ) < n + k := by exact_mod_cast (by omega : 0 < n + k)
    positivity
  have hcast : ∀ n : ℕ, (f n : ℂ) = (1 / (q : ℂ)) ^ (n + k) / ((n + k : ℂ) ^ (s : ℂ)) :=
    fun n ↦ by
      dsimp [f]; push_cast
      rw [Complex.ofReal_cpow (by exact_mod_cast (by omega : 0 ≤ n + k))]; simp
  have hsumR : Summable f := (hsumC.congr fun n ↦ (hcast n).symm).norm.congr fun n ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hf n).le]
  have htsum : ∑' n : ℕ, (1 / (q : ℂ)) ^ (n + k) / ((n + k : ℂ) ^ (s : ℂ)) =
      ((∑' n : ℕ, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun n ↦ (hcast n).symm
  rw [htsum, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hsumR.tsum_pos (fun n ↦ (hf n).le) 0 (hf 0), rfl⟩

/-- Positivity and reality of $\mathrm{Li}_s(1/q)$ for real $q > 1$ and real $s$
(Remark after `cor:reconstruct-zeta`). -/
theorem polylog_ofReal_pos_re_im_zero {q : ℝ} (hq : 1 < q) (s : ℝ) :
    0 < (Complex.polylog (s : ℂ) (1 / (q : ℂ))).re ∧
      (Complex.polylog (s : ℂ) (1 / (q : ℂ))).im = 0 := by
  rw [Complex.polylog_def]
  simpa only [Nat.cast_one] using ofReal_tsum_polylog_pos hq s le_rfl (by
    simpa only [Nat.cast_one] using
      Complex.summable_polylog_term (s : ℂ) (norm_inv_lt_one_of_one_lt (one_lt_norm_ofReal_pz hq)))

/-- Positivity and reality of $\mathrm{Li}_s(1/q) - q^{-1}$ for real $q > 1$ and real $s$
(Remark and real regime of `cor:reconstruct-zeta`). -/
theorem polylog_sub_inv_ofReal_pos_re_im_zero {q : ℝ} (hq : 1 < q) (s : ℝ) :
    0 < (Complex.polylog (s : ℂ) (1 / (q : ℂ)) - (q : ℂ)⁻¹).re ∧
      (Complex.polylog (s : ℂ) (1 / (q : ℂ)) - (q : ℂ)⁻¹).im = 0 := by
  have hqC := one_lt_norm_ofReal_pz hq
  rw [polylog_sub_inv_eq_tsum_add_two (s : ℂ) hqC]
  exact ofReal_tsum_polylog_pos hq s (by omega) (summable_polylog_tail (s : ℂ) hqC)

/-- Non-vanishing of $\mathrm{Li}_s(1/q) - q^{-1}$ for real $q > 1$ and real $s$. -/
theorem polylog_sub_inv_ofReal_ne_zero {q : ℝ} (hq : 1 < q) (s : ℝ) :
    Complex.polylog (s : ℂ) (1 / (q : ℂ)) - (q : ℂ)⁻¹ ≠ 0 := fun h ↦ by
  have hpos := (polylog_sub_inv_ofReal_pos_re_im_zero hq s).1
  rw [h, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

private lemma zeta_eq_div_of_polylog_ne {q s : ℂ} (hq : 1 < ‖q‖) (hs : 1 < s.re)
    (hpoly : Complex.polylog s (1 / q) - q⁻¹ ≠ 0) :
    riemannZeta s =
      LSeries (fun n ↦ if n < 2 then 0 else fejerSum q (n : ℂ)) s /
        ((q - 1) * q * (Complex.polylog s (1 / q) - q⁻¹)) := by
  obtain ⟨hq0, hq1, _⟩ := ne_zero_of_one_lt_norm_pz hq
  rw [LSeries_fejerSum_ge_two hq hs,
    show (q - 1) * q * riemannZeta s * (Complex.polylog s (1 / q) - q⁻¹) =
      riemannZeta s * ((q - 1) * q * (Complex.polylog s (1 / q) - q⁻¹)) by ring,
    mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero hq1 hq0) hpoly)]

/-- Reconstruction of $\zeta(s)$ (`cor:reconstruct-zeta`, real regime): for real $q > 1$ and
real $s > 1$, $\mathrm{Li}_s(1/q) - q^{-1} > 0$ and the quotient equals $\zeta(s)$. -/
theorem riemannZeta_eq_LSeries_fejerSum_div_ofReal {q s : ℝ} (hq : 1 < q) (hs : 1 < s) :
    riemannZeta (s : ℂ) =
      LSeries (fun n ↦ if n < 2 then 0 else fejerSum (q : ℂ) (n : ℂ)) (s : ℂ) /
        (((q : ℂ) - 1) * (q : ℂ) * (Complex.polylog (s : ℂ) (1 / (q : ℂ)) - (q : ℂ)⁻¹)) :=
  zeta_eq_div_of_polylog_ne (one_lt_norm_ofReal_pz hq) (by simpa using hs)
    (polylog_sub_inv_ofReal_ne_zero hq s)

/-- Non-vanishing of $\mathrm{Li}_s(1/q) - q^{-1}$ on the safe complex annulus
$|q| \ge 1 + (2/3)^{\Re s}$ for $\Re s > 1$ (`cor:reconstruct-zeta`, complex regime). -/
theorem polylog_sub_inv_ne_zero_of_le_norm {q s : ℂ} (hs : 1 < s.re)
    (hq : 1 + (2 / 3 : ℝ) ^ s.re ≤ ‖q‖) :
    Complex.polylog s (1 / q) - q⁻¹ ≠ 0 := by
  have hs_pos : 0 < s.re := by linarith
  have h23_pos : 0 < (2 / 3 : ℝ) ^ s.re := Real.rpow_pos_of_pos (by norm_num) s.re
  have hq_gt : 1 < ‖q‖ := by linarith
  have hq_pos : 0 < ‖q‖ := by linarith
  have hq1_pos : 0 < ‖q‖ - 1 := by linarith
  have hs_shift := summable_polylog_tail s hq_gt
  have hsplit : Complex.polylog s (1 / q) - q⁻¹ =
      (1 / q) ^ 2 / ((2 : ℂ) ^ s) + ∑' n : ℕ, (1 / q) ^ (n + 3) / ((n + 3 : ℂ) ^ s) := by
    rw [polylog_sub_inv_eq_tsum_add_two s hq_gt, hs_shift.tsum_eq_zero_add]
    congr 1; · norm_num
    · exact tsum_congr fun n ↦ by push_cast; ring_nf
  let f : ℕ → ℝ := fun n ↦ ‖(1 / q) ^ (n + 3) / ((n + 3 : ℂ) ^ s)‖
  let g : ℕ → ℝ := fun n ↦ (‖q‖⁻¹ ^ 3 / (3 : ℝ) ^ s.re) * (‖q‖⁻¹) ^ n
  have hf_sum : Summable f :=
    (((summable_nat_add_iff 1).mpr hs_shift).congr fun n ↦ by
      push_cast; ring_nf).norm.congr fun _ ↦ rfl
  have hg_sum : Summable g :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hq_pos.le)
      (inv_lt_one_of_one_lt₀ hq_gt)).mul_left _
  have hnorm_term : ∀ n : ℕ, f n = ‖q‖⁻¹ ^ (n + 3) / (n + 3 : ℝ) ^ s.re := fun n ↦ by
    dsimp [f]
    rw [norm_div, norm_pow, one_div, norm_inv,
      show (n + 3 : ℂ) = ((n + 3 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast_cpow_of_pos (by omega)]
    push_cast; rfl
  have htail_lt : ‖∑' n : ℕ, (1 / q) ^ (n + 3) / ((n + 3 : ℂ) ^ s)‖ <
      ‖q‖⁻¹ ^ 2 / ((3 : ℝ) ^ s.re * (‖q‖ - 1)) := by
    have hf_le : ∀ n : ℕ, f n ≤ g n := fun n ↦ by
      rw [hnorm_term n]; dsimp [g]
      rw [show ‖q‖⁻¹ ^ 3 / (3 : ℝ) ^ s.re * ‖q‖⁻¹ ^ n = ‖q‖⁻¹ ^ (n + 3) / (3 : ℝ) ^ s.re by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)]) hs_pos.le)
    have hf_lt1 : f 1 < g 1 := by
      rw [hnorm_term 1]; dsimp [g]
      rw [show ‖q‖⁻¹ ^ 3 / (3 : ℝ) ^ s.re * ‖q‖⁻¹ ^ 1 = ‖q‖⁻¹ ^ (1 + 3) / (3 : ℝ) ^ s.re by ring]
      exact div_lt_div_of_pos_left (by positivity) (by positivity)
        (Real.rpow_lt_rpow (by norm_num) (by norm_num) hs_pos)
    have hsum_g : ∑' n : ℕ, g n = ‖q‖⁻¹ ^ 2 / ((3 : ℝ) ^ s.re * (‖q‖ - 1)) := by
      dsimp [g]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hq_pos.le)
        (inv_lt_one_of_one_lt₀ hq_gt)]
      field_simp [hq_pos.ne', hq1_pos.ne']
    exact (norm_tsum_le_tsum_norm hf_sum).trans_lt
      ((hg_sum.tsum_lt_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hf_le hf_lt1).trans_eq hsum_g)
  have hlead_norm : ‖(1 / q) ^ 2 / ((2 : ℂ) ^ s)‖ = ‖q‖⁻¹ ^ 2 / (2 : ℝ) ^ s.re := by
    rw [norm_div, norm_pow, one_div, norm_inv, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      Complex.norm_natCast_cpow_of_pos (by norm_num)]
    norm_num
  have hle_lead : ‖q‖⁻¹ ^ 2 / ((3 : ℝ) ^ s.re * (‖q‖ - 1)) ≤ ‖(1 / q) ^ 2 / ((2 : ℂ) ^ s)‖ := by
    rw [hlead_norm]
    have hdiv : (2 : ℝ) ^ s.re / (3 : ℝ) ^ s.re ≤ ‖q‖ - 1 := by
      rw [← Real.div_rpow (by norm_num) (by norm_num)]; linarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
      nlinarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ s.re)).mp hdiv])
  have hstrict := htail_lt.trans_le hle_lead
  intro h0; rw [h0] at hsplit
  have hnorm_eq : ‖(1 / q) ^ 2 / ((2 : ℂ) ^ s)‖ =
      ‖∑' n : ℕ, (1 / q) ^ (n + 3) / ((n + 3 : ℂ) ^ s)‖ := by
    rw [eq_neg_of_add_eq_zero_left hsplit.symm, norm_neg]
  linarith

/-- Non-vanishing of $\mathrm{Li}_s(1/q) - q^{-1}$ for $|q| \ge 5/3$ and $\Re s > 1$. -/
theorem polylog_sub_inv_ne_zero_of_five_thirds_le {q s : ℂ} (hs : 1 < s.re)
    (hq : (5 / 3 : ℝ) ≤ ‖q‖) :
    Complex.polylog s (1 / q) - q⁻¹ ≠ 0 := by
  have h23 : (2 / 3 : ℝ) ^ s.re ≤ 2 / 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs.le
  exact polylog_sub_inv_ne_zero_of_le_norm hs (by linarith)

/-- Reconstruction of $\zeta(s)$ (`cor:reconstruct-zeta`, complex regime): for $\Re s > 1$ and
$|q| \ge 1 + (2/3)^{\Re s}$, $\mathrm{Li}_s(1/q) - q^{-1} \ne 0$ and the quotient equals
$\zeta(s)$. -/
theorem riemannZeta_eq_LSeries_fejerSum_div {q s : ℂ} (hs : 1 < s.re)
    (hq : 1 + (2 / 3 : ℝ) ^ s.re ≤ ‖q‖) :
    riemannZeta s =
      LSeries (fun n ↦ if n < 2 then 0 else fejerSum q (n : ℂ)) s /
        ((q - 1) * q * (Complex.polylog s (1 / q) - q⁻¹)) := by
  have h23_pos : 0 < (2 / 3 : ℝ) ^ s.re := Real.rpow_pos_of_pos (by norm_num) s.re
  exact zeta_eq_div_of_polylog_ne (by linarith) hs (polylog_sub_inv_ne_zero_of_le_norm hs hq)

/-- Reconstruction of $\zeta(s)$ (`cor:reconstruct-zeta`) for $|q| \ge 5/3$ and $\Re s > 1$. -/
theorem riemannZeta_eq_LSeries_fejerSum_div_of_five_thirds_le {q s : ℂ} (hs : 1 < s.re)
    (hq : (5 / 3 : ℝ) ≤ ‖q‖) :
    riemannZeta s =
      LSeries (fun n ↦ if n < 2 then 0 else fejerSum q (n : ℂ)) s /
        ((q - 1) * q * (Complex.polylog s (1 / q) - q⁻¹)) := by
  have h23 : (2 / 3 : ℝ) ^ s.re ≤ 2 / 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs.le
  exact riemannZeta_eq_LSeries_fejerSum_div hs (by linarith)

/-! ### Analytic $q$-Analogs $\mathfrak{F}_\tau(z, q)$ and $\mathfrak{F}_\sigma(z, q)$ -/

/-- Analytic $q$-analog of the divisor-counting function $\tau(n)$ (Section 5.2, principal
branch $(1/q)^z$):
$\mathfrak{F}_\tau(z, q) = \sum_{i \ge 2} \frac{F(z, i)}{i^2} (1/q)^i - (1/q)^z$. -/
noncomputable def qAnalogTau (q z : ℂ) : ℂ :=
  (∑' i : ℕ, if i < 2 then 0 else fejerTerm z i * (1 / q) ^ i) - (1 / q) ^ z

/-- Definitional unfolding of `qAnalogTau`. -/
theorem qAnalogTau_def (q z : ℂ) :
    qAnalogTau q z =
      (∑' i : ℕ, if i < 2 then 0 else fejerTerm z i * (1 / q) ^ i) - (1 / q) ^ z := rfl

/-- Analytic $q$-analog of the sum-of-divisors function $\sigma(n)$ (Section 5.2, principal
branch $(1/q)^z$):
$\mathfrak{F}_\sigma(z, q) = \sum_{i \ge 2} \frac{F(z, i)}{i} (1/q)^i - z (1/q)^z$. -/
noncomputable def qAnalogSigma (q z : ℂ) : ℂ :=
  (∑' i : ℕ, if i < 2 then 0 else (fejerKernel z i / (i : ℂ)) * (1 / q) ^ i) -
    z * (1 / q) ^ z

/-- Definitional unfolding of `qAnalogSigma`. -/
theorem qAnalogSigma_def (q z : ℂ) :
    qAnalogSigma q z =
      (∑' i : ℕ, if i < 2 then 0 else (fejerKernel z i / (i : ℂ)) * (1 / q) ^ i) -
        z * (1 / q) ^ z := rfl

private lemma inv_cpow_intCast (q : ℂ) (m : ℤ) : (1 / q) ^ (m : ℂ) = q ^ (-(m : ℂ)) := by
  rw [Complex.cpow_neg, Complex.cpow_intCast, Complex.cpow_intCast, one_div, inv_zpow]

private lemma tsum_qAnalogTau_eq_rawSum (q z : ℂ) :
    (∑' i : ℕ, if i < 2 then 0 else fejerTerm z i * (1 / q) ^ i) = rawSum q z := by
  rw [rawSum_def]
  refine tsum_congr fun i ↦ ?_
  split_ifs
  · rfl
  · rw [one_div_pow_eq_cpow_neg, mul_comm]

/-- Branch-independent integer bridge (Appendix A): at any integer `m : ℤ`, `qAnalogTau` agrees
with `rawSum q m - q ^ (-m)` for every `q : ℂ`. -/
theorem qAnalogTau_intCast_eq_rawSum_sub (q : ℂ) (m : ℤ) :
    qAnalogTau q (m : ℂ) = rawSum q (m : ℂ) - q ^ (-(m : ℂ)) := by
  rw [qAnalogTau_def, tsum_qAnalogTau_eq_rawSum, inv_cpow_intCast]

/-- Bridge from `qAnalogTau` to `rawSum` away from the negative real branch cut `q.arg = π`. -/
theorem qAnalogTau_eq_rawSum_sub_of_arg_ne_pi {q : ℂ} (harg : q.arg ≠ π) (z : ℂ) :
    qAnalogTau q z = rawSum q z - q ^ (-z) := by
  rw [qAnalogTau_def, tsum_qAnalogTau_eq_rawSum, one_div, Complex.inv_cpow q z harg,
    Complex.cpow_neg]

/-- Bridge from `qAnalogTau` to `rawSum` on the right half-plane `0 < q.re`. -/
theorem qAnalogTau_eq_rawSum_sub_of_re_pos {q : ℂ} (hq : 0 < q.re) (z : ℂ) :
    qAnalogTau q z = rawSum q z - q ^ (-z) :=
  qAnalogTau_eq_rawSum_sub_of_arg_ne_pi (Complex.arg_lt_pi_iff.mpr (Or.inl hq.le)).ne z

/-- Bridge from `qAnalogTau` to `primeIndicator` when `1 < ‖q‖` and `q.arg ≠ π`. -/
theorem qAnalogTau_eq_primeIndicator_div {q : ℂ} (hq : 1 < ‖q‖) (harg : q.arg ≠ π) (z : ℂ) :
    qAnalogTau q z = primeIndicator q z / ((q - 1) * q) := by
  obtain ⟨hq0, hq1, _⟩ := ne_zero_of_one_lt_norm_pz hq
  have hden : (q - 1) * q ≠ 0 := mul_ne_zero hq1 hq0
  rw [qAnalogTau_eq_rawSum_sub_of_arg_ne_pi harg, primeIndicator_eq_mul]
  field_simp [hden]

/-- Termwise summability of `qAnalogTau q z` for `1 < ‖q‖`. -/
theorem summable_qAnalogTau_term {q : ℂ} (hq : 1 < ‖q‖) (z : ℂ) :
    Summable (fun i : ℕ ↦ if i < 2 then 0 else fejerTerm z i * (1 / q) ^ i) := by
  refine (summable_rawSum_term hq z).congr fun i ↦ ?_
  split_ifs
  · rfl
  · rw [one_div_pow_eq_cpow_neg, mul_comm]

private lemma summable_nat_mul_norm_inv_pow {q : ℂ} (hq : 1 < ‖q‖) :
    Summable (fun i : ℕ ↦ (i : ℝ) * (‖q‖⁻¹) ^ i) := by
  have hinv : ‖(‖q‖⁻¹ : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg q))]
    exact inv_lt_one_of_one_lt₀ hq
  simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hinv

private lemma norm_qAnalogSigma_term_le {q : ℂ} {R : ℝ} (hR : 0 ≤ R) (w : ℂ) (hwR : |w.im| ≤ R)
    (i : ℕ) :
    ‖if i < 2 then 0 else (fejerKernel w i / (i : ℂ)) * (1 / q) ^ i‖ ≤
      Real.cosh (2 * π * R) * ((i : ℝ) * (‖q‖⁻¹) ^ i) := by
  split_ifs with hi
  · rw [norm_zero]
    exact mul_nonneg (Real.cosh_pos _).le (mul_nonneg (Nat.cast_nonneg i) (by positivity))
  · have hcosh : Real.cosh (2 * π * |w.im|) ≤ Real.cosh (2 * π * R) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)),
        abs_of_nonneg (mul_nonneg (by positivity) hR)]
      exact mul_le_mul_of_nonneg_left hwR (by positivity)
    rw [norm_mul, norm_div, norm_pow, one_div, norm_inv, Complex.norm_natCast]
    have hk : ‖fejerKernel w i‖ / (i : ℝ) ≤ Real.cosh (2 * π * R) * (i : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      calc ‖fejerKernel w i‖ ≤ (i : ℝ) ^ 2 * Real.cosh (2 * π * |w.im|) := norm_fejerKernel_le w i
        _ ≤ (i : ℝ) ^ 2 * Real.cosh (2 * π * R) := by gcongr
        _ = Real.cosh (2 * π * R) * (i : ℝ) * (i : ℝ) := by ring
    calc (‖fejerKernel w i‖ / (i : ℝ)) * (‖q‖⁻¹) ^ i
      _ ≤ (Real.cosh (2 * π * R) * (i : ℝ)) * (‖q‖⁻¹) ^ i :=
            mul_le_mul_of_nonneg_right hk (by positivity)
      _ = Real.cosh (2 * π * R) * ((i : ℝ) * (‖q‖⁻¹) ^ i) := by ring

/-- Termwise summability of `qAnalogSigma q z` for `1 < ‖q‖`. -/
theorem summable_qAnalogSigma_term {q : ℂ} (hq : 1 < ‖q‖) (z : ℂ) :
    Summable (fun i : ℕ ↦ if i < 2 then 0 else (fejerKernel z i / (i : ℂ)) * (1 / q) ^ i) :=
  Summable.of_norm_bounded ((summable_nat_mul_norm_inv_pow hq).mul_left
    (Real.cosh (2 * π * |z.im|))) (norm_qAnalogSigma_term_le (abs_nonneg z.im) z le_rfl)

/-- Entireness of $z \mapsto \mathfrak{F}_\tau(z, q)$ for $|q| > 1$. -/
theorem differentiable_qAnalogTau {q : ℂ} (hq : 1 < ‖q‖) :
    Differentiable ℂ (qAnalogTau q) := by
  obtain ⟨_, _, h1q⟩ := ne_zero_of_one_lt_norm_pz hq
  have hfn : qAnalogTau q = fun z ↦ rawSum q z - (1 / q) ^ z :=
    funext fun z ↦ by rw [qAnalogTau_def, tsum_qAnalogTau_eq_rawSum]
  rw [hfn]
  exact (differentiable_rawSum hq).sub (differentiable_id.const_cpow (Or.inl h1q))

/-- Entireness of $z \mapsto \mathfrak{F}_\sigma(z, q)$ for $|q| > 1$ (Appendix C). -/
theorem differentiable_qAnalogSigma {q : ℂ} (hq : 1 < ‖q‖) :
    Differentiable ℂ (qAnalogSigma q) := by
  obtain ⟨_, _, h1q⟩ := ne_zero_of_one_lt_norm_pz hq
  have hsum_diff : Differentiable ℂ
      (fun z ↦ ∑' i : ℕ, if i < 2 then 0 else (fejerKernel z i / (i : ℂ)) * (1 / q) ^ i) := by
    intro z
    let R : ℝ := ‖z‖ + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    let U : Set ℂ := Metric.ball 0 R
    have hU : IsOpen U := Metric.isOpen_ball
    have hzU : z ∈ U := by simp only [U, Metric.mem_ball, dist_zero_right, R]; linarith
    let F : ℕ → ℂ → ℂ := fun i w ↦
      if i < 2 then 0 else (fejerKernel w i / (i : ℂ)) * (1 / q) ^ i
    have hu : Summable (fun i : ℕ ↦ Real.cosh (2 * π * R) * ((i : ℝ) * (‖q‖⁻¹) ^ i)) :=
      (summable_nat_mul_norm_inv_pow hq).mul_left _
    have hF_diff : ∀ i : ℕ, DifferentiableOn ℂ (F i) U := fun i ↦ by
      dsimp [F]
      split_ifs
      · exact differentiableOn_const 0
      · exact (((differentiable_fejerKernel i).div_const (i : ℂ)).mul_const _).differentiableOn
    have hF_le : ∀ (i : ℕ) (w : ℂ), w ∈ U →
        ‖F i w‖ ≤ Real.cosh (2 * π * R) * ((i : ℝ) * (‖q‖⁻¹) ^ i) := fun i w hw ↦
      norm_qAnalogSigma_term_le hR w ((Complex.abs_im_le_norm w).trans (by
        rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le)) i
    exact (Complex.differentiableOn_tsum_of_summable_norm hu hF_diff hU hF_le).differentiableAt
      (hU.mem_nhds hzU)
  have hfn : qAnalogSigma q = fun z ↦
      (∑' i : ℕ, if i < 2 then 0 else (fejerKernel z i / (i : ℂ)) * (1 / q) ^ i) -
        z * (1 / q) ^ z := funext (qAnalogSigma_def q)
  rw [hfn]
  exact hsum_diff.sub (differentiable_id.mul (differentiable_id.const_cpow (Or.inl h1q)))

private lemma tsum_fejerTerm_natCast_mul {n : ℕ} (hn : 2 ≤ n) (g : ℕ → ℂ) :
    ∑' i : ℕ, (if i < 2 then 0 else fejerTerm (n : ℂ) i * g i) =
      ∑ d ∈ n.divisors with 2 ≤ d, g d := by
  have hcongr : (fun i : ℕ ↦ if i < 2 then 0 else fejerTerm (n : ℂ) i * g i) =
      fun i : ℕ ↦ if i ∈ n.divisors.filter (fun d ↦ 2 ≤ d) then g i else 0 := by
    ext i
    rcases lt_or_ge i 2 with hi2 | hi2
    · have hnot : i ∉ n.divisors.filter (fun d ↦ 2 ≤ d) := by simp [Finset.mem_filter]; omega
      simp [hi2, hnot]
    · rw [ite_eq_right_iff.mpr (by omega), fejerTerm_natCast n (by omega)]
      by_cases hd : i ∣ n
      · have hmem : i ∈ n.divisors.filter (fun d ↦ 2 ≤ d) :=
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by omega⟩, hi2⟩
        simp [hd, hmem]
      · have hnot : i ∉ n.divisors.filter (fun d ↦ 2 ≤ d) := by
          simp only [Finset.mem_filter, Nat.mem_divisors]; tauto
        simp [hd, hnot]
  rw [hcongr, tsum_eq_sum (s := n.divisors.filter (fun d ↦ 2 ≤ d)) fun i hi ↦ by simp [hi]]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

private lemma filter_two_le_erase (n : ℕ) :
    (n.divisors.filter (fun d ↦ 2 ≤ d)).erase n = n.divisors.filter (fun d ↦ 2 ≤ d ∧ d < n) := by
  ext d
  simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
  exact ⟨fun ⟨hne, ⟨hd, hn0⟩, hd2⟩ ↦
      ⟨⟨hd, hn0⟩, hd2, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd) hne⟩,
    fun ⟨⟨hd, hn0⟩, hd2, hlt⟩ ↦ ⟨hlt.ne, ⟨hd, hn0⟩, hd2⟩⟩

private lemma filter_erase_one_erase_n (n : ℕ) :
    (n.divisors.erase 1).erase n = n.divisors.filter (fun d ↦ 2 ≤ d ∧ d < n) := by
  ext d
  simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
  refine ⟨fun ⟨hne_n, hne_1, hd, hn0⟩ ↦ ?_,
    fun ⟨⟨hd, hn0⟩, _, hdn⟩ ↦ ⟨hdn.ne, by omega, hd, hn0⟩⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0)
  exact ⟨⟨hd, hn0⟩, Nat.lt_of_le_of_ne hd_pos hne_1.symm,
    lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd) hne_n⟩

/-- Divisor-polynomial evaluation of `qAnalogTau` at integers `n ≥ 2` (`thm:q-analog-limit`):
$\mathfrak{F}_\tau(n, q) = \sum_{d \mid n,\, 2 \le d < n} (1/q)^d$. -/
theorem qAnalogTau_natCast (q : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    qAnalogTau q (n : ℂ) = ∑ d ∈ n.divisors with 2 ≤ d ∧ d < n, (1 / q) ^ d := by
  have hn_mem : n ∈ n.divisors.filter (fun d ↦ 2 ≤ d) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩, hn⟩
  have hsplit := (Finset.add_sum_erase (n.divisors.filter (fun d ↦ 2 ≤ d))
    (fun d ↦ (1 / q) ^ d) hn_mem).symm
  rw [qAnalogTau_def, tsum_fejerTerm_natCast_mul hn (fun d ↦ (1 / q) ^ d),
    Complex.cpow_natCast, hsplit, filter_two_le_erase]
  ring

/-- Divisor-polynomial evaluation of `qAnalogSigma` at integers `n ≥ 2` (`thm:q-analog-limit`):
$\mathfrak{F}_\sigma(n, q) = \sum_{d \mid n,\, 2 \le d < n} d (1/q)^d$. -/
theorem qAnalogSigma_natCast (q : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    qAnalogSigma q (n : ℂ) = ∑ d ∈ n.divisors with 2 ≤ d ∧ d < n, (d : ℂ) * (1 / q) ^ d := by
  have hrew : (fun i : ℕ ↦ if i < 2 then 0 else (fejerKernel (n : ℂ) i / (i : ℂ)) * (1 / q) ^ i) =
      fun i : ℕ ↦ if i < 2 then 0 else fejerTerm (n : ℂ) i * ((i : ℂ) * (1 / q) ^ i) := by
    ext i; split_ifs with hi
    · rfl
    · have hi0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [fejerTerm_def]; field_simp [hi0]
  have hn_mem : n ∈ n.divisors.filter (fun d ↦ 2 ≤ d) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩, hn⟩
  have hsplit := (Finset.add_sum_erase (n.divisors.filter (fun d ↦ 2 ≤ d))
    (fun d ↦ (d : ℂ) * (1 / q) ^ d) hn_mem).symm
  rw [qAnalogSigma_def, hrew, tsum_fejerTerm_natCast_mul hn (fun d ↦ (d : ℂ) * (1 / q) ^ d),
    Complex.cpow_natCast, hsplit, filter_two_le_erase]
  ring

private lemma tendsto_finset_sum_nhds {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℂ} {b : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_inv_ofReal_one_nhdsGT :
    Tendsto (fun q : ℝ ↦ 1 / (q : ℂ)) (𝓝[>] 1) (𝓝 (1 : ℂ)) := by
  have hc : ContinuousAt (fun q : ℝ ↦ (1 : ℂ) / (q : ℂ)) 1 :=
    (continuousAt_const (y := (1 : ℂ))).div
      (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))) (by norm_num)
  simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))

/-- Classical limit (`thm:q-analog-limit`) for `qAnalogTau`:
$\lim_{q \to 1^+} \mathfrak{F}_\tau(n, q) = \tau(n) - 2$ for every integer $n \ge 2$. -/
theorem tendsto_qAnalogTau_natCast {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun q : ℝ ↦ qAnalogTau (q : ℂ) (n : ℂ)) (𝓝[>] 1) (𝓝 ((σ 0 n : ℂ) - 2)) := by
  have heq : (fun q : ℝ ↦ qAnalogTau (q : ℂ) (n : ℂ)) =
      fun q : ℝ ↦ ∑ d ∈ n.divisors with 2 ≤ d ∧ d < n, (1 / (q : ℂ)) ^ d :=
    funext fun q ↦ qAnalogTau_natCast (q : ℂ) hn
  have hsum : ∑ d ∈ n.divisors with 2 ≤ d ∧ d < n, (1 : ℂ) = (σ 0 n : ℂ) - 2 := by
    have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
    have hdisj : n ∈ n.divisors.erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩⟩
    have hcard : #((n.divisors.filter (fun d ↦ 2 ≤ d ∧ d < n))) + 2 = σ 0 n := by
      rw [ArithmeticFunction.sigma_zero_apply, ← filter_erase_one_erase_n]
      have hc1 := Finset.card_erase_add_one hdisj
      have hc2 := Finset.card_erase_add_one h1
      omega
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact eq_sub_of_add_eq (by exact_mod_cast hcard)
  rw [heq, ← hsum]
  exact tendsto_finset_sum_nhds _ fun d _ ↦ by simpa using tendsto_inv_ofReal_one_nhdsGT.pow d

/-- Classical limit (`thm:q-analog-limit`) for `qAnalogSigma`:
$\lim_{q \to 1^+} \mathfrak{F}_\sigma(n, q) = \sigma(n) - n - 1$ for every integer $n \ge 2$. -/
theorem tendsto_qAnalogSigma_natCast {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun q : ℝ ↦ qAnalogSigma (q : ℂ) (n : ℂ)) (𝓝[>] 1)
      (𝓝 ((σ 1 n : ℂ) - (n : ℂ) - 1)) := by
  have heq : (fun q : ℝ ↦ qAnalogSigma (q : ℂ) (n : ℂ)) =
      fun q : ℝ ↦ ∑ d ∈ n.divisors with 2 ≤ d ∧ d < n, (d : ℂ) * (1 / (q : ℂ)) ^ d :=
    funext fun q ↦ qAnalogSigma_natCast (q : ℂ) hn
  have hsum : ∑ d ∈ n.divisors with 2 ≤ d ∧ d < n, (d : ℂ) = (σ 1 n : ℂ) - (n : ℂ) - 1 := by
    have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
    have hdisj : n ∈ n.divisors.erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩⟩
    have hsplit1 := (Finset.add_sum_erase n.divisors (fun d ↦ (d : ℂ)) h1).symm
    have hsplit2 := (Finset.add_sum_erase (n.divisors.erase 1) (fun d ↦ (d : ℂ)) hdisj).symm
    have hsig : ∑ d ∈ n.divisors, (d : ℂ) = (σ 1 n : ℂ) := by
      rw [ArithmeticFunction.sigma_one_apply]; push_cast; rfl
    rw [filter_erase_one_erase_n] at hsplit2
    rw [hsplit2, Nat.cast_one] at hsplit1
    linear_combination hsig - hsplit1
  rw [heq, ← hsum]
  exact tendsto_finset_sum_nhds _ fun d _ ↦ by
    simpa using tendsto_const_nhds.mul (tendsto_inv_ofReal_one_nhdsGT.pow d)

/-! ### Divergence Outside Integer Arguments as $q \to 1^+$ -/

/-- Uniform positive lower bound $\mathrm{sinc}(\pi x)^2 \le \phi_i(x)$ for all
$x \in \mathbb{R}$ and $i \ge 1$. -/
theorem sinc_sq_le_phiReal (x : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    Real.sinc (π * x) ^ 2 ≤ phiReal x i := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [hi]
  · by_cases hsin : Real.sin (π * x / (i : ℝ)) = 0
    · rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
      have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hx : x = (i : ℝ) * (k : ℝ) := by
        apply mul_left_cancel₀ Real.pi_ne_zero
        calc π * x = (i : ℝ) * (π * x / (i : ℝ)) := by field_simp [hi0]
          _ = (i : ℝ) * ((k : ℝ) * π) := by rw [hk]
          _ = π * ((i : ℝ) * (k : ℝ)) := by ring
      have hsinc0 : Real.sinc (π * x) = 0 := by
        rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx0), hx]
        have harg : π * ((i : ℝ) * (k : ℝ)) = ((i : ℤ) * k : ℤ) * π := by push_cast; ring
        rw [harg, Real.sin_int_mul_pi, zero_div]
      rw [hsinc0, zero_pow two_ne_zero]; exact phiReal_nonneg x i
    · have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
      have hden_le : (i : ℝ) ^ 2 * Real.sin (π * x / (i : ℝ)) ^ 2 ≤ (π * x) ^ 2 := by
        have h2 : Real.sin (π * x / (i : ℝ)) ^ 2 ≤ (π * x / (i : ℝ)) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
        calc (i : ℝ) ^ 2 * Real.sin (π * x / (i : ℝ)) ^ 2
          _ ≤ (i : ℝ) ^ 2 * (π * x / (i : ℝ)) ^ 2 := by gcongr
          _ = (π * x) ^ 2 := by field_simp [hi_pos.ne']
      have hden_pos : 0 < (i : ℝ) ^ 2 * Real.sin (π * x / (i : ℝ)) ^ 2 :=
        mul_pos (pow_pos hi_pos 2) (sq_pos_of_ne_zero hsin)
      rw [phiReal_eq_sin_div_sq hi hsin, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx0),
        div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le

private lemma sinc_pi_sq_pos_of_not_int {x : ℝ} (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    0 < Real.sinc (π * x) ^ 2 := by
  have hpix0 : π * x ≠ 0 := mul_ne_zero Real.pi_ne_zero (by simpa using hx 0)
  have hsin : Real.sin (π * x) ≠ 0 := fun h ↦ by
    rcases Real.sin_eq_zero_iff.mp h with ⟨k, hk⟩
    exact hx k (mul_left_cancel₀ Real.pi_ne_zero (by linarith [hk]))
  rw [Real.sinc_of_ne_zero hpix0]
  exact sq_pos_of_ne_zero (div_ne_zero hsin hpix0)

private lemma c_mul_inv_le_tsum_of_ge {q c : ℝ} (hq : 1 < q) {g : ℕ → ℝ}
    (hg_sum : Summable (fun i : ℕ ↦ if i < 2 then 0 else g i * q ^ (-(i : ℝ))))
    (hg : ∀ i : ℕ, 2 ≤ i → c ≤ g i) :
    c * ((q - 1) * q)⁻¹ ≤ ∑' i : ℕ, if i < 2 then 0 else g i * q ^ (-(i : ℝ)) := by
  have hwt : Summable (fun i : ℕ ↦ if i < 2 then 0 else q ^ (-(i : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) (fun i ↦ ?_)
      (summable_rawSumReal_term hq 0)
    split_ifs with hi
    · simp
    · rw [phiReal_zero_left (by omega), mul_one]
  have hwt_eq : ∑' i : ℕ, (if i < 2 then (0 : ℝ) else q ^ (-(i : ℝ))) = ((q - 1) * q)⁻¹ :=
    eq_inv_of_mul_eq_one_right (tsum_rawWeightReal_eq_one hq)
  rw [← hwt_eq, ← hwt.tsum_mul_left]
  refine (hwt.mul_left c).tsum_le_tsum (fun i ↦ ?_) hg_sum
  split_ifs with hi
  · simp
  · exact mul_le_mul_of_nonneg_right (hg i (by omega)) (by positivity)

private lemma tendsto_c_mul_inv_sub {c a x : ℝ} (hc : 0 < c) :
    Tendsto (fun q : ℝ ↦ c * ((q - 1) * q)⁻¹ - a * q ^ (-x)) (𝓝[>] 1) atTop := by
  have hsub : Tendsto (fun q : ℝ ↦ q - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_id.sub continuous_const).tendsto' 1 0 (by simp) |>.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq; exact sub_pos.mpr hq
  have hmul : Tendsto (fun q : ℝ ↦ ((q - 1) * q)⁻¹) (𝓝[>] (1 : ℝ)) atTop := by
    have hqinv : Tendsto (fun q : ℝ ↦ q⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 (1⁻¹ : ℝ)) :=
      ((continuousAt_inv₀ one_ne_zero).tendsto).mono_left nhdsWithin_le_nhds
    exact ((tendsto_inv_nhdsGT_zero.comp hsub).atTop_mul_pos zero_lt_one
      (by simpa using hqinv)).congr fun q ↦ by dsimp; rw [mul_inv]
  have h2 : Tendsto (fun q : ℝ ↦ -(a * q ^ (-x))) (𝓝[>] 1) (𝓝 (-(a * 1 ^ (-x)))) :=
    (tendsto_const_nhds.mul ((Real.continuousAt_rpow_const 1 (-x)
      (Or.inl one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds)).neg
  simpa only [sub_eq_add_neg] using (hmul.const_mul_atTop hc).atTop_add h2

private lemma half_not_int : ∀ k : ℤ, (1 / 2 : ℝ) ≠ (k : ℝ) := fun k hk ↦ by
  have : (1 : ℤ) = 2 * k := by
    have hC : ((1 : ℝ)) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast hC
  omega

/-- Non-integer divergence (Section 5.2 remark): for any real $x \notin \mathbb{Z}$,
$\Re \mathfrak{F}_\tau(x, q) \to +\infty$ as $q \to 1^+$. -/
theorem tendsto_qAnalogTau_re_atTop_of_not_int {x : ℝ} (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    Tendsto (fun q : ℝ ↦ (qAnalogTau (q : ℂ) (x : ℂ)).re) (𝓝[>] 1) atTop := by
  let c : ℝ := Real.sinc (π * x) ^ 2
  have hc : 0 < c := sinc_pi_sq_pos_of_not_int hx
  have hlb : ∀ᶠ q : ℝ in 𝓝[>] 1, c * ((q - 1) * q)⁻¹ - 1 * q ^ (-x) ≤
      (qAnalogTau (q : ℂ) (x : ℂ)).re := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 1 < q)
    have hq0 : 0 < q := by linarith
    have hre : (qAnalogTau (q : ℂ) (x : ℂ)).re = rawSumReal q x - q ^ (-x) := by
      rw [qAnalogTau_eq_rawSum_sub_of_re_pos (by simpa using hq0), ← ofReal_rawSumReal hq x,
        ← Complex.ofReal_neg, ← Complex.ofReal_cpow hq0.le (-x), ← Complex.ofReal_sub,
        Complex.ofReal_re]
    have hsum' : Summable (fun i : ℕ ↦ if i < 2 then 0 else phiReal x i * q ^ (-(i : ℝ))) :=
      (summable_rawSumReal_term hq x).congr fun i ↦ by split_ifs <;> simp [mul_comm]
    have hraw_eq : rawSumReal q x = ∑' i : ℕ, if i < 2 then 0 else phiReal x i * q ^ (-(i : ℝ)) :=
      tsum_congr fun i ↦ by split_ifs <;> simp [mul_comm]
    have htsum := c_mul_inv_le_tsum_of_ge hq hsum' fun i hi ↦ sinc_sq_le_phiReal x (by omega)
    rw [hre, one_mul, hraw_eq]; linarith
  exact tendsto_atTop_mono' (𝓝[>] 1) hlb (tendsto_c_mul_inv_sub hc)

/-- Specialization of non-integer divergence at $z = 1/2$:
$\lim_{q \to 1^+} \Re \mathfrak{F}_\tau(1/2, q) = +\infty$. -/
theorem tendsto_qAnalogTau_re_half_atTop :
    Tendsto (fun q : ℝ ↦ (qAnalogTau (q : ℂ) (1 / 2 : ℂ)).re) (𝓝[>] 1) atTop := by
  simpa using tendsto_qAnalogTau_re_atTop_of_not_int half_not_int

/-- Non-integer divergence for `qAnalogSigma`: for any real $x \notin \mathbb{Z}$,
$\Re \mathfrak{F}_\sigma(x, q) \to +\infty$ as $q \to 1^+$. -/
theorem tendsto_qAnalogSigma_re_atTop_of_not_int {x : ℝ} (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    Tendsto (fun q : ℝ ↦ (qAnalogSigma (q : ℂ) (x : ℂ)).re) (𝓝[>] 1) atTop := by
  let c : ℝ := Real.sinc (π * x) ^ 2
  have hc : 0 < c := sinc_pi_sq_pos_of_not_int hx
  have hlb : ∀ᶠ q : ℝ in 𝓝[>] 1, c * ((q - 1) * q)⁻¹ - x * q ^ (-x) ≤
      (qAnalogSigma (q : ℂ) (x : ℂ)).re := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 1 < q)
    have hq0 : 0 < q := by linarith
    have hqC := one_lt_norm_ofReal_pz hq
    let g : ℕ → ℝ := fun i ↦ (i : ℝ) * phiReal x i
    let termR : ℕ → ℝ := fun i ↦ if i < 2 then 0 else g i * q ^ (-(i : ℝ))
    have hker : ∀ i : ℕ, 2 ≤ i → fejerKernel (x : ℂ) i / (i : ℂ) = (g i : ℂ) := fun i hi ↦ by
      have hi0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : fejerKernel (x : ℂ) i / (i : ℂ) = (i : ℂ) * fejerTerm (x : ℂ) i := by
        rw [fejerTerm_def]; field_simp [hi0]
      rw [h1, ← ofReal_phiReal]; dsimp [g]; push_cast; rfl
    have hqpow : ∀ i : ℕ, (1 / (q : ℂ)) ^ i = ((q ^ (-(i : ℝ)) : ℝ) : ℂ) := fun i ↦ by
      rw [one_div, Real.rpow_neg hq0.le, Real.rpow_natCast, inv_pow]; push_cast; rfl
    have hsumR : Summable termR := by
      refine (summable_qAnalogSigma_term hqC (x : ℂ)).norm.congr fun i ↦ ?_
      dsimp [termR]; split_ifs with hi
      · simp
      · rw [hker i (by omega), hqpow i, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg i) (phiReal_nonneg x i))
            (by positivity))]
    have hsig_eq : (qAnalogSigma (q : ℂ) (x : ℂ)).re = (∑' i : ℕ, termR i) - x * q ^ (-x) := by
      rw [qAnalogSigma_def]
      have htsumC :
          (∑' i : ℕ, if i < 2 then 0 else (fejerKernel (x : ℂ) i / (i : ℂ)) * (1 / (q : ℂ)) ^ i) =
            ((∑' i : ℕ, termR i : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun i ↦ ?_
        dsimp [termR]; split_ifs with hi
        · simp
        · rw [hker i (by omega), hqpow i]; push_cast; rfl
      have hpowC : (x : ℂ) * (1 / (q : ℂ)) ^ (x : ℂ) = ((x * q ^ (-x) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_cpow (by positivity)]
        push_cast; rw [one_div, Real.inv_rpow hq0.le, Real.rpow_neg hq0.le]
      rw [htsumC, hpowC, ← Complex.ofReal_sub, Complex.ofReal_re]
    have htsum_ge := c_mul_inv_le_tsum_of_ge hq hsumR fun i hi ↦ by
      dsimp [g]
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
      exact (sinc_sq_le_phiReal x (i := i) (by omega)).trans (by
        simpa using mul_le_mul_of_nonneg_right hi1 (phiReal_nonneg x i))
    rw [hsig_eq]; linarith
  exact tendsto_atTop_mono' (𝓝[>] 1) hlb (tendsto_c_mul_inv_sub hc)

/-- Specialization of non-integer divergence for `qAnalogSigma` at $z = 1/2$:
$\lim_{q \to 1^+} \Re \mathfrak{F}_\sigma(1/2, q) = +\infty$. -/
theorem tendsto_qAnalogSigma_re_half_atTop :
    Tendsto (fun q : ℝ ↦ (qAnalogSigma (q : ℂ) (1 / 2 : ℂ)).re) (𝓝[>] 1) atTop := by
  simpa using tendsto_qAnalogSigma_re_atTop_of_not_int half_not_int

end Papers.arxiv_2509_12297
