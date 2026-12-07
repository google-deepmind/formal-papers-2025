module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Gao, Qiyu Yang, "An improved upper
   bound for the distribution of iterated Euler totient functions", arXiv:2506.23882 (v2),
   https://arxiv.org/abs/2506.23882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.IteratedLogAbel
public import PaperLib.NumberTheory.ArithmeticFunction.IteratedTotient
public import PaperLib.NumberTheory.Sieve.TotientCongruenceSieve

import Mathlib.NumberTheory.Bertrand

/-!
# Iterated Totient Halving, Primorial Sieve Splitting, and Parameter Range Analysis

This module formalizes the iterated Euler totient halving bounds, the primorial sieve splitting
mechanism, the non-empty iteration-depth parameter range, and the unconditional fixed-cutoff upper
bound for Gao and Yang (*An improved upper bound for the distribution of iterated Euler totient
functions*, `arXiv:2506.23882v2`), together with an unconditional refutation of the parameter
choice $y = \exp((\log_3 x)^2)$ in the primorial non-divisibility estimate.

## Main declarations

- `Papers.arxiv_2506_23882.card_filter_totient_iterate_ge_half_le_two`,
  `Papers.arxiv_2506_23882.card_filter_totient_iterate_ge_le_inv`:
  sharpness of $c < 1/2$ (for $c \ge 1/2$ and $k \ge 1$, at most two positive integers satisfy
  $\varphi^{[k+1]}(n) \ge c n$) and the exponential cutoff bound $\le 1/c$ whenever
  $2^{-k} \le c$.
- `Papers.arxiv_2506_23882.not_primorial_dvd_totient_of_totient_iterate_ge`,
  `Papers.arxiv_2506_23882.exists_card_filter_totient_iterate_ge_le_rpow_log`: primorial
  Euler-product splitting implying $P(\lfloor y_0 \rfloor_+) \nmid \varphi(n)$ whenever
  $\varphi^{[k+1]}(n) \ge c n$ and $\prod_{p \le y_0} (1 - 1/p) < c$, and the resulting
  unconditional bound $O_c(x / (\log x)^\beta)$ uniform in $k \ge 1$.
- `Papers.arxiv_2506_23882.one_lt_iterLog_two_div_iterLog_four`: non-emptiness of the range
  $1 \le k \le \log_2 x / \log_4 x$ for $x > \exp(\exp(\exp 1))$.
- `Papers.arxiv_2506_23882.prime_dvd_totient_imp_sq_dvd_or_exists_prime_modEq_one`,
  `Papers.arxiv_2506_23882.card_filter_prime_dvd_totient_le`,
  `Papers.arxiv_2506_23882.eventually_exp_iterLog_three_sq_gt_egps_threshold`,
  `Papers.arxiv_2506_23882.not_card_filter_not_primorial_dvd_totient_le_exp_iterLog_sq`:
  totient divisibility classification, Brun–Titchmarsh upper bound for $p \mid \varphi(n)$, failure
  of the Erdős–Granville–Pomerance–Spiro threshold condition for $y = \exp((\log_3 x)^2)$ at fixed
  $k \ge 1$, and an unconditional $k = 1$ counterexample refuting the claimed $O(x y /
  ((\log x)^{c_1} \log y))$ bound.

## Source correspondence

`Eulertotient-v5.tex` (`arXiv:2506.23882v2`):
- Section 2 (optimality of $c < 1/2$):
  `Papers.arxiv_2506_23882.card_filter_totient_iterate_ge_half_le_two`,
  `Papers.arxiv_2506_23882.card_filter_totient_iterate_ge_le_inv`.
- `\label{ffor1}` and fixed-cutoff primorial splitting:
  `Papers.arxiv_2506_23882.not_primorial_dvd_totient_of_totient_iterate_ge`,
  `Papers.arxiv_2506_23882.exists_card_filter_totient_iterate_ge_le_rpow_log`.
- `\label{thm2}` and Section 2 (range $1 \le k \le \log_2 x / \log_4 x$):
  `Papers.arxiv_2506_23882.one_lt_iterLog_two_div_iterLog_four`.
- `\label{pnmidphiknErdos}`, and condition (iv) ($y = \exp((\log_3 x)^2)$):
  `Papers.arxiv_2506_23882.prime_dvd_totient_imp_sq_dvd_or_exists_prime_modEq_one`,
  `Papers.arxiv_2506_23882.card_filter_prime_dvd_totient_le`,
  `Papers.arxiv_2506_23882.eventually_exp_iterLog_three_sq_gt_egps_threshold`,
  `Papers.arxiv_2506_23882.not_card_filter_not_primorial_dvd_totient_le_exp_iterLog_sq`.

## Formalization Notes

In Section 2 (`\label{ffor5}` and condition (iv)), the paper sets $y = \exp((\log_3 x)^2)$ inside
the Erdős–Granville–Pomerance–Spiro estimate `\label{pnmidphiknErdos}` under the precondition
$y \le (c_2 k^{-1} \log_2 x)^k / (c_1 \log_2 x) + 1$ and asserts the bound
$\#\{n \le x : P(y) \nmid \varphi_k(n)\} = O(x y / ((\log x)^{c_1} \log y))$. For every fixed
$k \ge 1$, $\exp((\log_3 x)^2)$ eventually exceeds $(c_2 k^{-1} \log_2 x)^k / (c_1 \log_2 x) + 1$
(`Papers.arxiv_2506_23882.eventually_exp_iterLog_three_sq_gt_egps_threshold`). Moreover, at
$k = 1$ the claimed upper bound fails unconditionally for $y = \exp((\log_3 x)^2)$ because choosing
a prime $p \in (y/2, y]$ yields
$\#\{1 \le n \le x : P(y) \nmid \varphi(n)\} \ge \lfloor x \rfloor_+ / 2$ for arbitrarily large
$x$, whereas $x y / ((\log x)^{c_1} \log y) = o(x)$
(`Papers.arxiv_2506_23882.not_card_filter_not_primorial_dvd_totient_le_exp_iterLog_sq`). An
unconditional upper bound $O_c(x / (\log x)^\beta)$ nevertheless holds by keeping the primorial
cutoff fixed in terms of $c$
(`Papers.arxiv_2506_23882.exists_card_filter_totient_iterate_ge_le_rpow_log`).
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2506_23882

open Nat

section HalvingAndSharpness

/-- Sharpness of the threshold $c < 1/2$: for every $k \ge 1$, $c \ge 1/2$, and $x \in \mathbb{R}$,
at most two integers $n \in [1, \lfloor x \rfloor_+]$ satisfy $\varphi^{[k+1]}(n) \ge c n$. -/
theorem card_filter_totient_iterate_ge_half_le_two {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : 1 / 2 ≤ c) (x : ℝ) :
    ((Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ))).card ≤ 2 := by
  refine (Finset.card_le_card (t := Finset.Icc 1 2) fun n hn ↦ ?_).trans (by decide)
  rcases Finset.mem_filter.mp hn with ⟨hn_icc, hge⟩
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_icc).1
  refine Finset.mem_Icc.mpr ⟨hn1, ?_⟩
  by_contra! hn2
  have hlt := totient_iterate_lt_div_two_of_two_lt hn2 hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hhalf : (n : ℝ) / 2 ≤ c * (n : ℝ) := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hc hn_pos.le
  linarith

/-- Exponential halving bound at threshold $c \ge 2^{-k}$: for every $k \in \mathbb{N}$, $c > 0$
with $2^{-k} \le c$, and $x \in \mathbb{R}$, at most $1/c$ integers $n \in [1, \lfloor x \rfloor_+]$
satisfy $\varphi^{[k+1]}(n) \ge c n$. -/
theorem card_filter_totient_iterate_ge_le_inv {k : ℕ} {c : ℝ} (hc : 0 < c)
    (hk : (1 : ℝ) / 2 ^ k ≤ c) (x : ℝ) :
    (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ))).card : ℝ) ≤ 1 / c := by
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ)) ⊆ Finset.Icc 1 ⌊1 / c⌋₊ := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_icc, hge⟩
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_icc).1
    refine Finset.mem_Icc.mpr ⟨hn1, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
    have hle1 : Nat.totient^[k + 1] n ≤ 1 := by
      by_contra! hgt1
      have hlt := totient_iterate_lt_div_two_pow_of_one_lt hgt1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hpow : (n : ℝ) / 2 ^ k ≤ c * (n : ℝ) := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right hk hn_pos.le
      linarith
    have hle1_r : (Nat.totient^[k + 1] n : ℝ) ≤ 1 := by exact_mod_cast hle1
    exact (le_div_iff₀ hc).mpr (by linarith)
  have hcard : ((Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ))).card ≤ ⌊1 / c⌋₊ :=
    (Finset.card_le_card hsub).trans (by simp)
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))

end HalvingAndSharpness

section PrimorialSplittingBound

/-- Primorial divisibility obstruction for large iterated totients: if $n \ge 1$, $k \ge 1$,
$c > 0$, $\prod_{p \le y_0} (1 - 1/p) < c$, and $\varphi^{[k+1]}(n) \ge c n$, then
$P(\lfloor y_0 \rfloor_+) \nmid \varphi(n)$. -/
theorem not_primorial_dvd_totient_of_totient_iterate_ge {n k : ℕ} {y₀ c : ℝ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hc : 0 < c)
    (hprod : ∏ p ∈ Nat.primesLE ⌊y₀⌋₊, (1 - 1 / (p : ℝ)) < c)
    (hge : c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ)) :
    ¬ primorial ⌊y₀⌋₊ ∣ n.totient := by
  intro hdvd
  have hk2 : (Nat.totient^[k + 1] n : ℝ) ≤ (Nat.totient^[2] n : ℝ) := by
    exact_mod_cast totient_iterate_le_of_le (j := 2) (Nat.succ_le_succ hk) n
  have hdvd1 : primorial ⌊y₀⌋₊ ∣ Nat.totient^[1] n := by simpa using hdvd
  have hne1 : Nat.totient^[1] n ≠ 0 := (totient_iterate_pos hn 1).ne'
  have hprim := totient_iterate_le_mul_prod_primesLE_of_primorial_dvd (k := 1) hdvd1 hne1
  rw [Function.iterate_one] at hprim
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have htot_le : (n.totient : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.totient_le n
  have hlt1 : (n.totient : ℝ) * ∏ p ∈ Nat.primesLE ⌊y₀⌋₊, (1 - 1 / (p : ℝ)) <
      (n.totient : ℝ) * c := mul_lt_mul_of_pos_left hprod htot_pos
  have hle2 : (n.totient : ℝ) * c ≤ c * (n : ℝ) := by
    rw [mul_comm c (n : ℝ)]
    exact mul_le_mul_of_nonneg_right htot_le hc.le
  linarith

/-- Unconditional fixed-cutoff upper bound for large iterated totients: for every $c > 0$, there
exist $C > 0$ and $\beta > 0$ such that for all $x \ge 3$ and $k \ge 1$,
$\#\{1 \le n \le \lfloor x \rfloor_+ : \varphi^{[k+1]}(n) \ge c n\} \le C x / (\log x)^\beta$. -/
theorem exists_card_filter_totient_iterate_ge_le_rpow_log {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ β > (0 : ℝ), ∀ x : ℝ, 3 ≤ x → ∀ k : ℕ, 1 ≤ k →
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ))).card : ℝ) ≤
        C * x / (Real.log x) ^ β := by
  obtain ⟨y₀, _, hprod⟩ := exists_primorial_prod_one_sub_inv_lt hc
  let M : ℕ := ⌊y₀⌋₊
  obtain ⟨C₀, hC₀_pos, hC₀_bd⟩ := exists_card_filter_not_primorial_dvd_totient_le M
  let β : ℝ := 1 / max (M : ℝ) 2
  have hmax_ge2 : (2 : ℝ) ≤ max (M : ℝ) 2 := le_max_right _ _
  have hβ_pos : 0 < β := by positivity
  have hβ_le1 : β ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  refine ⟨2 * C₀, by positivity, β, hβ_pos, fun x hx k hk ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hN3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hN_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogN_ge1 : 1 ≤ Real.log (⌊x⌋₊ : ℝ) := by
    rw [Real.le_log_iff_exp_le hN_pos]
    have hN_r : (3 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hN3
    exact Real.exp_one_lt_d9.le.trans (by linarith)
  have hlogN_pos : 0 < Real.log (⌊x⌋₊ : ℝ) := by linarith
  have hx_le_twoN : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    have h1N : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊x⌋₊)
    linarith
  have hlogx_le : Real.log x ≤ 2 * Real.log (⌊x⌋₊ : ℝ) := by
    have h1 : Real.log x ≤ Real.log (2 * (⌊x⌋₊ : ℝ)) := Real.log_le_log hx_pos hx_le_twoN
    have h2 : Real.log (2 * (⌊x⌋₊ : ℝ)) = Real.log 2 + Real.log (⌊x⌋₊ : ℝ) :=
      Real.log_mul (by norm_num) hN_pos.ne'
    have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    linarith
  have hrpow_le : (Real.log x) ^ β ≤ 2 * (Real.log (⌊x⌋₊ : ℝ)) ^ β := by
    have h1 : (Real.log x) ^ β ≤ (2 * Real.log (⌊x⌋₊ : ℝ)) ^ β :=
      Real.rpow_le_rpow hlogx_pos.le hlogx_le hβ_pos.le
    rw [Real.mul_rpow (by norm_num) hlogN_pos.le] at h1
    have h2β : (2 : ℝ) ^ β ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ_le1
    exact h1.trans (mul_le_mul_of_nonneg_right h2β (Real.rpow_nonneg hlogN_pos.le β))
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ)) ⊆
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ ¬ primorial M ∣ n.totient) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_icc, hge⟩
    exact Finset.mem_filter.mpr ⟨hn_icc, not_primorial_dvd_totient_of_totient_iterate_ge
      (Finset.mem_Icc.mp hn_icc).1 hk hc hprod hge⟩
  have hcard_le : (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ))).card : ℝ) ≤
      C₀ * (⌊x⌋₊ : ℝ) / (Real.log (⌊x⌋₊ : ℝ)) ^ β :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hC₀_bd ⌊x⌋₊ hN3)
  have hN_le_x : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hrpowN_pos : 0 < (Real.log (⌊x⌋₊ : ℝ)) ^ β := Real.rpow_pos_of_pos hlogN_pos β
  have hrpowx_pos : 0 < (Real.log x) ^ β := Real.rpow_pos_of_pos hlogx_pos β
  have hinv_le : 1 / (Real.log (⌊x⌋₊ : ℝ)) ^ β ≤ 2 / (Real.log x) ^ β := by
    rw [div_le_div_iff₀ hrpowN_pos hrpowx_pos]
    linarith
  calc (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ))).card : ℝ)
      ≤ C₀ * (⌊x⌋₊ : ℝ) * (1 / (Real.log (⌊x⌋₊ : ℝ)) ^ β) := by
        rw [← div_eq_mul_one_div]
        exact hcard_le
    _ ≤ C₀ * x * (2 / (Real.log x) ^ β) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hN_le_x hC₀_pos.le) hinv_le (by positivity)
          (by positivity)
    _ = 2 * C₀ * x / (Real.log x) ^ β := by ring

end PrimorialSplittingBound

section IterationDepthRange

/-- Non-emptiness of the iteration-depth range $1 \le k \le \log_2 x / \log_4 x$: whenever
$x > \exp(\exp(\exp 1))$, both $\log_4 x > 0$ and $\log_2 x / \log_4 x > 1$ hold. -/
theorem one_lt_iterLog_two_div_iterLog_four {x : ℝ} (hx : Real.iterExp 3 1 < x) :
    0 < Real.iterLog 4 x ∧ 1 < Real.iterLog 2 x / Real.iterLog 4 x := by
  have hx40 : Real.iterExp 4 0 < x := by
    simpa only [Real.iterExp_succ', Real.exp_zero] using hx
  have h2_pos : 0 < Real.iterLog 2 x :=
    Real.iterLog_pos_of_iterExp_zero_lt (j := 2) (k := 4) (by omega) hx40
  have h3_pos : 0 < Real.iterLog 3 x :=
    Real.iterLog_pos_of_iterExp_zero_lt (j := 3) (k := 4) (by omega) hx40
  have h4_pos : 0 < Real.iterLog 4 x :=
    Real.iterLog_pos_of_iterExp_zero_lt (j := 4) (k := 4) le_rfl hx40
  have h4_lt_3 : Real.iterLog 4 x < Real.iterLog 3 x := by
    rw [Real.iterLog_succ]
    linarith [Real.log_le_sub_one_of_pos h3_pos]
  have h3_lt_2 : Real.iterLog 3 x < Real.iterLog 2 x := by
    rw [Real.iterLog_succ]
    linarith [Real.log_le_sub_one_of_pos h2_pos]
  exact ⟨h4_pos, (one_lt_div h4_pos).mpr (h4_lt_3.trans h3_lt_2)⟩

end IterationDepthRange

section TotientDivisibilityAndCounterexample

private lemma tendsto_iterLog_two_atTop :
    Tendsto (fun x : ℝ ↦ Real.iterLog 2 x) atTop atTop := by
  simp only [Real.iterLog_two]
  exact (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).congr fun _ ↦ rfl

private lemma tendsto_iterLog_three_atTop :
    Tendsto (fun x : ℝ ↦ Real.iterLog 3 x) atTop atTop := by
  simp only [Real.iterLog_three]
  exact (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).congr fun _ ↦ rfl

private lemma tendsto_exp_iterLog_three_sq_div_log_rpow {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (fun x : ℝ ↦ Real.exp ((Real.iterLog 3 x) ^ 2) / (Real.log x) ^ c₁)
      atTop (𝓝 0) := by
  have hcomp : Tendsto
      (fun x : ℝ ↦ (Real.log (Real.iterLog 2 x)) ^ 2 / (Real.iterLog 2 x) ^ (1 : ℝ))
      atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_rpow_atTop 2 zero_lt_one).comp tendsto_iterLog_two_atTop
  have hratio : Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x) ^ 2 / Real.iterLog 2 x) atTop (𝓝 0) := by
    refine hcomp.congr' ?_
    filter_upwards [tendsto_iterLog_two_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with x h2
    rw [Real.rpow_one, Real.iterLog_succ 2 x]
  have hbot : Tendsto (fun x : ℝ ↦ -(c₁ / 2) * Real.iterLog 2 x) atTop atBot := by
    have h1 := tendsto_neg_atTop_atBot.comp
      (tendsto_iterLog_two_atTop.const_mul_atTop (half_pos hc₁))
    refine h1.congr fun x ↦ ?_
    dsimp only [Function.comp_apply]
    ring
  have hexp_zero : Tendsto (fun x : ℝ ↦ Real.exp (-(c₁ / 2) * Real.iterLog 2 x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hbot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop (Real.iterExp 2 0)] with x hx
    have hl1 : 0 < Real.log x :=
      Real.iterLog_pos_of_iterExp_zero_lt (j := 1) (k := 2) (by omega) hx
    exact div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hl1.le c₁)
  · filter_upwards [eventually_gt_atTop (Real.iterExp 2 0),
      hratio.eventually (gt_mem_nhds (half_pos hc₁))] with x hx hrat
    have hl1 : 0 < Real.log x :=
      Real.iterLog_pos_of_iterExp_zero_lt (j := 1) (k := 2) (by omega) hx
    have hl2 : 0 < Real.iterLog 2 x :=
      Real.iterLog_pos_of_iterExp_zero_lt (j := 2) (k := 2) le_rfl hx
    have hrpow : (Real.log x) ^ c₁ = Real.exp (c₁ * Real.iterLog 2 x) := by
      rw [Real.rpow_def_of_pos hl1, Real.iterLog_two, mul_comm]
    rw [hrpow, ← Real.exp_sub, Real.exp_le_exp]
    have hsq_lt : (Real.iterLog 3 x) ^ 2 < (c₁ / 2) * Real.iterLog 2 x :=
      (div_lt_iff₀ hl2).mp hrat
    linarith

/-- Prime divisibility classification for $\varphi(n)$: if $n \ne 0$, $p$ is prime, and
$p \mid \varphi(n)$, then either $p^2 \mid n$ or there exists a prime $q \mid n$ with
$q \equiv 1 \pmod p$. -/
theorem prime_dvd_totient_imp_sq_dvd_or_exists_prime_modEq_one {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hdvd : p ∣ n.totient) :
    p ^ 2 ∣ n ∨ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ≡ 1 [MOD p] := by
  rw [Nat.totient_eq_prod_factorization hn, Finsupp.prod, Nat.support_factorization] at hdvd
  obtain ⟨q, hq_mem, hq_dvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
  rcases hp.prime.dvd_or_dvd hq_dvd with hpow | hsub
  · have hpq_dvd : p ∣ q := hp.dvd_of_dvd_pow hpow
    have hpq : p = q := ((Nat.dvd_prime hq).mp hpq_dvd).resolve_left hp.ne_one
    subst hpq
    have hne0 : n.factorization p - 1 ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hpow
      exact hp.not_dvd_one hpow
    have h2le : 2 ≤ n.factorization p := by
      have h1le : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn hqn
      omega
    exact Or.inl ((Nat.pow_dvd_pow p h2le).trans (Nat.ordProj_dvd n p))
  · refine Or.inr ⟨q, hq, hqn, ?_⟩
    exact (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hq, hsub⟩).modEq

/-- Brun–Titchmarsh upper bound for integers with $p \mid \varphi(n)$: for every prime $p$ and
integer $N > e^e$,
$\#\{1 \le n \le N : p \mid \varphi(n)\} \le N / p^2 + 109 N (\log \log N) / (p - 1)$. -/
theorem card_filter_prime_dvd_totient_le {p N : ℕ} (hp : p.Prime)
    (hN : Real.exp (Real.exp 1) < (N : ℝ)) :
    (((Finset.Icc 1 N).filter (fun n ↦ p ∣ n.totient)).card : ℝ) ≤
      (N : ℝ) / (p : ℝ) ^ 2 +
        (N : ℝ) * (109 * (Real.log (Real.log (N : ℝ)) / ((p : ℝ) - 1))) := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsub : (Finset.Icc 1 N).filter (fun n ↦ p ∣ n.totient) ⊆
      (Finset.Icc 1 N).filter (fun n ↦ p ^ 2 ∣ n) ∪
        (primesCongrOne p (N : ℝ)).biUnion (fun q ↦ (Finset.Icc 1 N).filter (fun n ↦ q ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_icc, hdvd⟩
    rcases Finset.mem_Icc.mp hn_icc with ⟨hn1, hnN⟩
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn1
    rcases prime_dvd_totient_imp_sq_dvd_or_exists_prime_modEq_one hn0 hp hdvd with
      hp2 | ⟨q, hq, hqn, hmod⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn_icc, hp2⟩)
    · have hqN : q ≤ N := (Nat.le_of_dvd hn1 hqn).trans hnN
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, ?_, ?_⟩)
      · exact mem_primesCongrOne_iff.mpr ⟨hq, by exact_mod_cast hqN, hmod⟩
      · exact Finset.mem_filter.mpr ⟨hn_icc, hqn⟩
  have hcard_nat : ((Finset.Icc 1 N).filter (fun n ↦ p ∣ n.totient)).card ≤
      ((Finset.Icc 1 N).filter (fun n ↦ p ^ 2 ∣ n)).card +
        ∑ q ∈ primesCongrOne p (N : ℝ), ((Finset.Icc 1 N).filter (fun n ↦ q ∣ n)).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hcard_r : (((Finset.Icc 1 N).filter (fun n ↦ p ∣ n.totient)).card : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun n ↦ p ^ 2 ∣ n)).card : ℝ) +
        ∑ q ∈ primesCongrOne p (N : ℝ),
          (((Finset.Icc 1 N).filter (fun n ↦ q ∣ n)).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hp2_term : (((Finset.Icc 1 N).filter (fun n ↦ p ^ 2 ∣ n)).card : ℝ) ≤
      (N : ℝ) / (p : ℝ) ^ 2 := by
    have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    have hc := card_filter_dvd_Icc_le h1 hN_nn
    rw [Nat.floor_natCast, Nat.cast_pow] at hc
    exact hc
  have hsum_term : (∑ q ∈ primesCongrOne p (N : ℝ),
        (((Finset.Icc 1 N).filter (fun n ↦ q ∣ n)).card : ℝ)) ≤
      (N : ℝ) * ∑ q ∈ primesCongrOne p (N : ℝ), (1 / (q : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq1 : 1 ≤ q := (mem_primesCongrOne_iff.mp hq).1.one_le
    have hq_le := card_filter_dvd_Icc_le hq1 hN_nn
    rw [Nat.floor_natCast, div_eq_mul_one_div] at hq_le
    exact hq_le
  have hbt := sum_inv_primesCongrOne_le hp.one_le hN
  have htot_eq : (p.totient : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [htot_eq] at hbt
  have hsum_bound : (N : ℝ) * ∑ q ∈ primesCongrOne p (N : ℝ), (1 / (q : ℝ)) ≤
      (N : ℝ) * (109 * (Real.log (Real.log (N : ℝ)) / ((p : ℝ) - 1))) :=
    mul_le_mul_of_nonneg_left hbt hN_nn
  linarith

/-- Failure of the Erdős–Granville–Pomerance–Spiro threshold precondition for
$y = \exp((\log_3 x)^2)$ at every fixed $k \ge 1$: for any $k \ge 1$ and $c_1, c_2 > 0$,
$(c_2 k^{-1} \log_2 x)^k / (c_1 \log_2 x) + 1 < \exp((\log_3 x)^2)$ holds eventually as
$x \to \infty$. -/
theorem eventually_exp_iterLog_three_sq_gt_egps_threshold {k : ℕ} (hk : 1 ≤ k) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (c₂ * (k : ℝ)⁻¹ * Real.iterLog 2 x) ^ k / (c₁ * Real.iterLog 2 x) + 1 <
        Real.exp ((Real.iterLog 3 x) ^ 2) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let A : ℝ := (c₂ * (k : ℝ)⁻¹) ^ k / c₁
  have hA_pos : 0 < A := _root_.div_pos (pow_pos (mul_pos hc₂ (inv_pos.mpr hk_pos)) k) hc₁
  have hA1_pos : 0 < A + 1 := add_pos hA_pos zero_lt_one
  let B : ℝ := (k : ℝ) + |Real.log (A + 1)| + 1
  filter_upwards [eventually_gt_atTop (Real.iterExp 3 1),
    tendsto_iterLog_three_atTop.eventually (eventually_gt_atTop (max B 1))] with x hx h3
  have hx30 : Real.iterExp 3 0 < x :=
    (Real.iterExp_strictMono 3 zero_lt_one).trans hx
  have hu_ge1 : 1 ≤ Real.iterLog 2 x := by
    have hexp : Real.iterExp 2 1 < x := by
      have h1lt : Real.iterExp 2 1 < Real.iterExp 3 1 := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, Real.iterExp_add]
        exact Real.iterExp_strictMono 2 (Real.lt_iterExp_self (m := 1) le_rfl 1)
      exact h1lt.trans hx
    exact (Real.lt_iterLog_of_iterExp_lt hexp).le
  have hu_pos : 0 < Real.iterLog 2 x :=
    Real.iterLog_pos_of_iterExp_zero_lt (j := 2) (k := 3) (by omega) hx30
  have hpow_ge1 : 1 ≤ (Real.iterLog 2 x) ^ (k - 1) := one_le_pow₀ hu_ge1
  have hlhs_eq : (c₂ * (k : ℝ)⁻¹ * Real.iterLog 2 x) ^ k / (c₁ * Real.iterLog 2 x) + 1 =
      A * (Real.iterLog 2 x) ^ (k - 1) + 1 := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [mul_pow]
    conv_lhs => lhs; lhs; rhs; rw [hk_eq, pow_succ]
    dsimp only [A]
    field_simp [hu_pos.ne', hc₁.ne']
  have hlhs_le : A * (Real.iterLog 2 x) ^ (k - 1) + 1 ≤
      (A + 1) * (Real.iterLog 2 x) ^ (k - 1) := by
    linarith
  have h3_gt1 : 1 < Real.iterLog 3 x := lt_of_le_of_lt (le_max_right _ _) h3
  have h3_gtB : B < Real.iterLog 3 x := lt_of_le_of_lt (le_max_left _ _) h3
  have hlog_eq : Real.log ((A + 1) * (Real.iterLog 2 x) ^ (k - 1)) =
      Real.log (A + 1) + ((k - 1 : ℕ) : ℝ) * Real.iterLog 3 x := by
    rw [Real.log_mul hA1_pos.ne' (pow_pos hu_pos _).ne', Real.log_pow, ← Real.iterLog_succ 2 x]
  have hk_sub_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hlog_lt_sq : Real.log ((A + 1) * (Real.iterLog 2 x) ^ (k - 1)) < (Real.iterLog 3 x) ^ 2 := by
    have h1 : ((k - 1 : ℕ) : ℝ) + |Real.log (A + 1)| < Real.iterLog 3 x := by
      dsimp only [B] at h3_gtB
      linarith
    have h2 : (((k - 1 : ℕ) : ℝ) + |Real.log (A + 1)|) * Real.iterLog 3 x <
        (Real.iterLog 3 x) ^ 2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_right h1 (by linarith)
    have h3_mul : |Real.log (A + 1)| ≤ |Real.log (A + 1)| * Real.iterLog 3 x :=
      le_mul_of_one_le_right (abs_nonneg _) h3_gt1.le
    have h4 : Real.log (A + 1) ≤ |Real.log (A + 1)| := le_abs_self _
    rw [hlog_eq]
    linarith
  have hexp_lt := Real.exp_lt_exp.mpr hlog_lt_sq
  rw [Real.exp_log (mul_pos hA1_pos (pow_pos hu_pos _))] at hexp_lt
  linarith

/-- Unconditional $k = 1$ refutation of the claimed primorial non-divisibility upper bound at
$y = \exp((\log_3 x)^2)$: for any $c_1 > 0$, $C \in \mathbb{R}$, and $x_0 \in \mathbb{R}$, there
exists $x \ge x_0$ with $x > \exp(\exp(\exp 1))$ such that
$\#\{1 \le n \le \lfloor x \rfloor_+ : P(\lfloor y \rfloor_+) \nmid \varphi(n)\} >
C x y / ((\log x)^{c_1} (\log_3 x)^2)$. -/
theorem not_card_filter_not_primorial_dvd_totient_le_exp_iterLog_sq {c₁ : ℝ} (hc₁ : 0 < c₁)
    (C x₀ : ℝ) :
    ∃ x ≥ x₀, Real.iterExp 3 1 < x ∧
      C * (x * Real.exp ((Real.iterLog 3 x) ^ 2) /
          ((Real.log x) ^ c₁ * (Real.iterLog 3 x) ^ 2)) <
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ ¬ primorial ⌊Real.exp ((Real.iterLog 3 x) ^ 2)⌋₊ ∣ n.totient)).card : ℝ) := by
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC_le_M : C ≤ M := le_max_left C 1
  have hev_lhs : ∀ᶠ x : ℝ in atTop,
      M * (Real.exp ((Real.iterLog 3 x) ^ 2) / (Real.log x) ^ c₁) < 1 / 4 :=
    ((tendsto_exp_iterLog_three_sq_div_log_rpow hc₁).const_mul M).eventually
      (by simpa only [mul_zero] using gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_exp_neg : ∀ᶠ x : ℝ in atTop, 436 * Real.exp (-Real.iterLog 3 x) < 1 / 4 := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-Real.iterLog 3 x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_iterLog_three_atTop)
    have ht : Tendsto (fun x : ℝ ↦ 436 * Real.exp (-Real.iterLog 3 x)) atTop (𝓝 0) := by
      simpa only [mul_zero] using h1.const_mul 436
    exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev : ∀ᶠ x : ℝ in atTop,
      x₀ ≤ x ∧ Real.iterExp 3 1 < x ∧ Real.exp (Real.exp 1) + 2 < x ∧ 4 ≤ x ∧
        3 ≤ Real.iterLog 3 x ∧ 436 * Real.exp (-Real.iterLog 3 x) < 1 / 4 ∧
        M * (Real.exp ((Real.iterLog 3 x) ^ 2) / (Real.log x) ^ c₁) < 1 / 4 :=
    (eventually_ge_atTop x₀).and
      ((eventually_gt_atTop (Real.iterExp 3 1)).and
        ((eventually_gt_atTop (Real.exp (Real.exp 1) + 2)).and
          ((eventually_ge_atTop (4 : ℝ)).and
            ((tendsto_iterLog_three_atTop.eventually (eventually_ge_atTop (3 : ℝ))).and
              (hev_exp_neg.and hev_lhs)))))
  obtain ⟨x, hx0, hx31, hx_ee, hx4, ht3, hexp_neg, hlhs_small⟩ := hev.exists
  refine ⟨x, hx0, hx31, ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx30 : Real.iterExp 3 0 < x := (Real.iterExp_strictMono 3 zero_lt_one).trans hx31
  set t : ℝ := Real.iterLog 3 x
  set y : ℝ := Real.exp (t ^ 2)
  have hy_ge10 : 10 ≤ y := by
    have ht2 : 9 ≤ t ^ 2 := by nlinarith
    exact (by linarith [Real.add_one_le_exp (9 : ℝ)] : (10 : ℝ) ≤ Real.exp 9).trans
      (Real.exp_le_exp.mpr ht2)
  have hy2_ne : ⌊y / 2⌋₊ ≠ 0 := by
    have : 5 ≤ ⌊y / 2⌋₊ := Nat.le_floor (by linarith)
    omega
  obtain ⟨p, hp, hfl_lt_p, hp_le_two⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊y / 2⌋₊ hy2_ne
  have hy2_lt_p : y / 2 < (p : ℝ) := by
    have h1 : y / 2 < (⌊y / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (y / 2)
    have h2 : (⌊y / 2⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hfl_lt_p
    exact h1.trans_le h2
  have hp_gt5 : (5 : ℝ) < (p : ℝ) := by linarith
  have hp_le_y : (p : ℝ) ≤ y := by
    have h1 : (p : ℝ) ≤ 2 * (⌊y / 2⌋₊ : ℝ) := by exact_mod_cast hp_le_two
    have h2 : (⌊y / 2⌋₊ : ℝ) ≤ y / 2 := Nat.floor_le (by linarith)
    linarith
  have hp_dvd_prim : p ∣ primorial ⌊y⌋₊ :=
    hp.dvd_primorial_iff.mpr (Nat.le_floor hp_le_y)
  have hN_ee : Real.exp (Real.exp 1) < (⌊x⌋₊ : ℝ) := by
    have h1 : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    linarith
  have hN_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := lt_trans (Real.exp_pos _) hN_ee
  have hN_le_x : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hll_le : Real.log (Real.log (⌊x⌋₊ : ℝ)) ≤ Real.iterLog 2 x := by
    have h1 : Real.exp 1 < Real.log (⌊x⌋₊ : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hN_ee
    have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hN_pos hN_le_x
    rw [Real.iterLog_two]
    exact Real.log_le_log (lt_trans (Real.exp_pos 1) h1) hlog_le
  have hiter2_eq : Real.iterLog 2 x = Real.exp t := by
    have h2_pos : 0 < Real.iterLog 2 x :=
      Real.iterLog_pos_of_iterExp_zero_lt (j := 2) (k := 3) (by omega) hx30
    dsimp only [t]
    rw [Real.iterLog_succ 2 x, Real.exp_log h2_pos]
  have hp_sub_gt : y / 4 < (p : ℝ) - 1 := by linarith
  have hterm1 : (⌊x⌋₊ : ℝ) / (p : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ) / 25 := by
    have : (25 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left hN_pos.le (by norm_num) this
  have hterm2 : 109 * (Real.log (Real.log (⌊x⌋₊ : ℝ)) / ((p : ℝ) - 1)) ≤ 1 / 4 := by
    have hy4_pos : 0 < y / 4 := by linarith
    have h1 : Real.log (Real.log (⌊x⌋₊ : ℝ)) / ((p : ℝ) - 1) ≤ Real.exp t / (y / 4) :=
      div_le_div₀ (Real.exp_pos t).le (hll_le.trans_eq hiter2_eq) hy4_pos hp_sub_gt.le
    have h2 : Real.exp t / (y / 4) = 4 * Real.exp (t - t ^ 2) := by
      dsimp only [y]
      rw [Real.exp_sub]
      ring
    have h3 : Real.exp (t - t ^ 2) ≤ Real.exp (-t) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    linarith
  have hdvd_le_half : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p ∣ n.totient)).card : ℝ) ≤
      (⌊x⌋₊ : ℝ) / 2 := by
    have hbt := card_filter_prime_dvd_totient_le hp hN_ee
    have hmul := mul_le_mul_of_nonneg_left hterm2 hN_pos.le
    linarith
  have hcomp_sum : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p ∣ n.totient)).card +
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ n.totient)).card = ⌊x⌋₊ := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  have hnot_p_ge : (⌊x⌋₊ : ℝ) / 2 ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ n.totient)).card : ℝ) := by
    have hcomp_r : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p ∣ n.totient)).card : ℝ) +
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ n.totient)).card : ℝ) = (⌊x⌋₊ : ℝ) := by
      exact_mod_cast hcomp_sum
    linarith
  have hsub_prim : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ n.totient) ⊆
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ primorial ⌊y⌋₊ ∣ n.totient) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_icc, hnd⟩
    exact Finset.mem_filter.mpr ⟨hn_icc, fun hdvd ↦ hnd (hp_dvd_prim.trans hdvd)⟩
  have hrhs_gt : x / 4 <
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ primorial ⌊y⌋₊ ∣ n.totient)).card : ℝ) := by
    have hcard_le : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ n.totient)).card : ℝ) ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ primorial ⌊y⌋₊ ∣ n.totient)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_prim
    have hx_quarter : x / 4 < (⌊x⌋₊ : ℝ) / 2 := by
      have h1 : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
      linarith
    exact hx_quarter.trans_le (hnot_p_ge.trans hcard_le)
  have hlhs_lt : C * (x * y / ((Real.log x) ^ c₁ * t ^ 2)) < x / 4 := by
    have hlogx_pos : 0 < Real.log x :=
      Real.iterLog_pos_of_iterExp_zero_lt (j := 1) (k := 3) (by omega) hx30
    have hrpow_pos : 0 < (Real.log x) ^ c₁ := Real.rpow_pos_of_pos hlogx_pos c₁
    have ht2_ge1 : 1 ≤ t ^ 2 := by nlinarith
    have hfrac_nn : 0 ≤ x * y / ((Real.log x) ^ c₁ * t ^ 2) := by positivity
    have h1 : C * (x * y / ((Real.log x) ^ c₁ * t ^ 2)) ≤
        M * (x * y / ((Real.log x) ^ c₁ * t ^ 2)) := mul_le_mul_of_nonneg_right hC_le_M hfrac_nn
    have h2 : M * (x * y / ((Real.log x) ^ c₁ * t ^ 2)) ≤
        M * (x * y / (Real.log x) ^ c₁) := by
      refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
      refine div_le_div_of_nonneg_left (mul_nonneg hx_pos.le (Real.exp_pos _).le) hrpow_pos ?_
      exact le_mul_of_one_le_right hrpow_pos.le ht2_ge1
    have h3 : M * (x * y / (Real.log x) ^ c₁) = x * (M * (y / (Real.log x) ^ c₁)) := by ring
    have h4 : x * (M * (y / (Real.log x) ^ c₁)) < x * (1 / 4) :=
      mul_lt_mul_of_pos_left hlhs_small hx_pos
    linarith
  exact hlhs_lt.trans hrhs_gt

end TotientDivisibilityAndCounterexample

end Papers.arxiv_2506_23882
