module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen Oussi, "New type degenerate Simsek
   numbers and related aspects", arXiv:2508.11720 (v2), https://arxiv.org/abs/2508.11720v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.DegenerateStirlingStar
public import PaperLib.Combinatorics.Enumerative.SimsekNumber
public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBridge

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# New Type Degenerate Simsek Numbers: Explicit Formulas, Generating Functions, and Recurrences

This module formalizes the new type degenerate Simsek numbers $y_{1, \alpha}^*(n, k; \lambda)$
introduced in Section 2 of Lahcen Oussi, *"New type degenerate Simsek numbers and related aspects"*
(`arXiv:2508.11720v2`), over arbitrary commutative $\mathbb{Q}$-algebras $R$, fields $K$ of
characteristic zero, $\mathbb{R}$, and $\mathbb{C}$:
$$y_{1, \alpha}^*(n, k; \lambda) =
  \frac{1}{k!} \sum_{l=0}^{k} \sum_{j=0}^{l}
    \binom{l}{j} \alpha^{k - l} s(k, l)\, \lambda^j j^n,$$
defined analytically and formally via the exponential generating function
$$F_k(t; \alpha, \lambda) = \frac{(\lambda e^t + 1)_{k, \alpha}}{k!}
  = \sum_{n=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) \frac{t^n}{n!}.$$

## Main declarations

- `degSimsek`, `degSimsek_def`, `map_degSimsek`: explicit double-sum definition over commutative
  $\mathbb{Q}$-algebras and ring-homomorphism functoriality.
- `degSimsek_zero_right`, `degSimsek_one_right`, `degSimsek_zero_left`,
  `degSimsek_zero_left_eq_sum_div`, `degSimsek_zero_deg`, `degSimsek_zero_arg`: boundary
  evaluations at $k = 0, 1$, row $n = 0$, classical Simsek specialization $\alpha = 0$, and
  vanishing/degenerate falling-factorial specialization at $\lambda = 0$.
- `degSimsekGenSeries`, `degSimsekGenSeries_def`, `coeff_degSimsekGenSeries`,
  `map_degSimsekGenSeries`, `factorial_smul_degSimsekGenSeries`, `degSimsekGenSeries_eq`:
  formal exponential generating series in $R\llbracket X \rrbracket$.
- `realDegSimsekGenFun`, `realDegSimsekGenFun_def`, `hasSum_degSimsek_div_factorial_real`,
  `tsum_degSimsek_div_factorial_real`, `complexDegSimsekGenFun`, `complexDegSimsekGenFun_def`,
  `hasSum_degSimsek_div_factorial_complex`, `tsum_degSimsek_div_factorial_complex`,
  `realDegSimsekGenFun_eq_descPochhammer`, `complexDegSimsekGenFun_eq_descPochhammer`,
  `realDegSimsekGenFun_eq_higherOrderBernoulli`,
  `complexDegSimsekGenFun_eq_higherOrderBernoulli`: convergent real and complex exponential
  generating functions, falling-factorial forms, and higher-order Bernoulli polynomial
  representations.
- `realDegSimsekGenFun_functional_eq`, `realDegSimsekGenFun_functional_eq_div`,
  `sum_deg_stirlingFirst_mul_pow_eq_sum_degSimsek`,
  `sum_pow_eq_sum_simsekNumber`: generating functional equation and degenerate Stirling inversion.
- `degSimsek_eq_sum`, `degSimsek_eq_sum_alt`, `degSimsek_eq_sum_higherOrderBernoulli`,
  `degSimsek_eq_sum_higherOrderBernoulli_field`,
  `degSimsek_eq_sum_degenerateStirlingSecond_simsekNumber`,
  `degSimsek_eq_sum_degStirlingSecondStar`,
  `not_forall_degSimsek_eq_sum_degStirlingSecondStar_right`: explicit binomial, higher-order
  Bernoulli, degenerate Stirling, classical Simsek, and Kim new-type degenerate Stirling expansions.
- `degSimsek_succ_right`, `degSimsek_succ_left`: column and row recurrence relations.
- `exists_degSimsek_numbers_witness`: non-vacuity and classical separation witness on $\mathbb{Q}$
  and $\mathbb{R}$.

## Source correspondence

- `arXiv:2508.11720v2`, Section 2:
  - Exponential generating function and higher-order Bernoulli representation:
    `degSimsekGenSeries`, `factorial_smul_degSimsekGenSeries`, `degSimsekGenSeries_eq`,
    `realDegSimsekGenFun`, `hasSum_degSimsek_div_factorial_real`,
    `tsum_degSimsek_div_factorial_real`, `complexDegSimsekGenFun`,
    `hasSum_degSimsek_div_factorial_complex`, `tsum_degSimsek_div_factorial_complex`,
    `realDegSimsekGenFun_eq_descPochhammer`, `complexDegSimsekGenFun_eq_descPochhammer`,
    `realDegSimsekGenFun_eq_higherOrderBernoulli`,
    `complexDegSimsekGenFun_eq_higherOrderBernoulli`.
  - Functional equation and degenerate Stirling inversion:
    `realDegSimsekGenFun_functional_eq`, `realDegSimsekGenFun_functional_eq_div`,
    `sum_deg_stirlingFirst_mul_pow_eq_sum_degSimsek`, `sum_pow_eq_sum_simsekNumber`.
  - Explicit double-sum expansions: `degSimsek`, `degSimsek_def`, `degSimsek_eq_sum`,
    `degSimsek_eq_sum_alt`.
  - Higher-order Bernoulli number representation ($k \ge 1$):
    `degSimsek_eq_sum_higherOrderBernoulli`, `degSimsek_eq_sum_higherOrderBernoulli_field`.
  - Classical specialization ($\alpha = 0$) and small-index evaluations:
    `degSimsek_zero_deg`, `degSimsek_zero_right`, `degSimsek_one_right`, `degSimsek_zero_left`,
    `degSimsek_zero_left_eq_sum_div`, `degSimsek_zero_arg`.
  - Expansion via $S_{2, \alpha}(k, l)$ and classical Simsek numbers:
    `degSimsek_eq_sum_degenerateStirlingSecond_simsekNumber`.
  - Expansion via $S_2^*(n, j \mid \alpha / \lambda)$ (repaired statement and counterexample):
    `degSimsek_eq_sum_degStirlingSecondStar`,
    `not_forall_degSimsek_eq_sum_degStirlingSecondStar_right`.
  - Column and row recurrences: `degSimsek_succ_right`, `degSimsek_succ_left`.

## Formalization Notes

- In `arXiv:2508.11720v2` (Section 2, expansion in terms of new-type degenerate Stirling numbers
  $S_2^*$), the displayed formula writes $S_2^*(n, k \mid \alpha / \lambda)$ with fixed index $k$
  in place of the summation index $S_2^*(n, j \mid \alpha / \lambda)$ (and omits $\lambda \neq 0$,
  while the intermediate proof display repeats $\lambda^j$ around $j!$).
  `not_forall_degSimsek_eq_sum_degStirlingSecondStar_right` refutes the un-repaired $k$-indexed
  formula at $(n, k, \alpha, \lambda) = (0, 1, 1, 1)$ (where the left-hand side equals $2$ and
  the right-hand side equals $0$), and `degSimsek_eq_sum_degStirlingSecondStar` establishes the
  repaired $j$-indexed identity over any characteristic-zero field $K$ for $\lambda \neq 0$.
- The higher-order Bernoulli representations `degSimsek_eq_sum_higherOrderBernoulli` and
  `degSimsek_eq_sum_higherOrderBernoulli_field` explicitly include the natural positive-denominator
  domain guard $1 \le k$ so that $j / k$ is well-defined.
-/

@[expose] public section

namespace Papers.arxiv_2508_11720

open Combinatorics PaperLib.Combinatorics Finset
open scoped PowerSeries

/-! ### 1. Definition, functoriality, and boundary specializations -/

section DefinitionAndBasic

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The new type degenerate Simsek number
$y_{1, \alpha}^*(n, k; \lambda) = \frac{1}{k!} \sum_{l=0}^{k} \sum_{j=0}^{l}
\binom{l}{j} \alpha^{k - l} s(k, l)\, \lambda^j j^n$
over a commutative $\mathbb{Q}$-algebra $R$, with $0^0 = 1$. -/
def degSimsek (n k : ℕ) (α lam : R) : R :=
  algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
    ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
      (l.choose j : R) * α ^ (k - l) * (Nat.signedStirlingFirst k l : R) *
        lam ^ j * (j : R) ^ n

/-- Definitional unfolding of `degSimsek`. -/
theorem degSimsek_def (n k : ℕ) (α lam : R) :
    degSimsek n k α lam =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
        ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
          (l.choose j : R) * α ^ (k - l) * (Nat.signedStirlingFirst k l : R) *
            lam ^ j * (j : R) ^ n :=
  rfl

private lemma natCast_mul_inv_factorial (k : ℕ) :
    (k.factorial : R) * algebraMap ℚ R (k.factorial : ℚ)⁻¹ = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]

private lemma inv_factorial_mul_inj (n : ℕ) {a b : R}
    (h : algebraMap ℚ R (n.factorial : ℚ)⁻¹ * a = algebraMap ℚ R (n.factorial : ℚ)⁻¹ * b) :
    a = b := by
  have hmul := congrArg ((n.factorial : R) * ·) h
  rwa [← mul_assoc, natCast_mul_inv_factorial, one_mul,
    ← mul_assoc, natCast_mul_inv_factorial, one_mul] at hmul

private lemma inv_factorial_mul_inv_factorial_eq {n k : ℕ} (hk : k ≤ n) :
    (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) := by
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hk0, hnk0, hn0]
  linarith

private lemma factorial_mul_simsekNumber_eq_sum (n l : ℕ) (lam : R) :
    (l.factorial : R) * simsekNumber n l lam =
      ∑ j ∈ Finset.range (l + 1), (l.choose j : R) * (j : R) ^ n * lam ^ j := by
  rw [simsekNumber_def, ← mul_assoc, natCast_mul_inv_factorial, one_mul]

private lemma degSimsek_eq_sum_simsekNumber (n k : ℕ) (α lam : R) :
    degSimsek n k α lam =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
        ∑ l ∈ Finset.range (k + 1),
          α ^ (k - l) * (Nat.signedStirlingFirst k l : R) *
            ((l.factorial : R) * simsekNumber n l lam) := by
  rw [degSimsek_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [factorial_mul_simsekNumber_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras commute with `degSimsek`. -/
theorem map_degSimsek {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (n k : ℕ) (α lam : R) :
    f (degSimsek n k α lam) = degSimsek n k (f α) (f lam) := by
  simp [degSimsek_def, RingHom.map_rat_algebraMap]

/-- Evaluation of `degSimsek` at $k = 0$: $y_{1, \alpha}^*(n, 0; \lambda) = \delta_{n, 0}$. -/
@[simp, grind =]
theorem degSimsek_zero_right (n : ℕ) (α lam : R) :
    degSimsek n 0 α lam = if n = 0 then 1 else 0 := by
  cases n <;> simp [degSimsek_def]

/-- Evaluation of `degSimsek` at $k = 1$:
$y_{1, \alpha}^*(n, 1; \lambda) = \delta_{n, 0} + \lambda$. -/
@[simp, grind =]
theorem degSimsek_one_right (n : ℕ) (α lam : R) :
    degSimsek n 1 α lam = (if n = 0 then 1 else 0) + lam := by
  cases n <;> simp [degSimsek_def, Finset.sum_range_succ]

/-- Evaluation of `degSimsek` at $n = 0$:
$y_{1, \alpha}^*(0, k; \lambda) = \frac{1}{k!} (\lambda + 1)_{k, \alpha}$. -/
theorem degSimsek_zero_left (k : ℕ) (α lam : R) :
    degSimsek 0 k α lam =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ * degenerateDescFactorial α (lam + 1) k := by
  rw [degSimsek_def, degenerateDescFactorial_eq_sum_degenerateStirlingFirst]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hbin :
      ∑ j ∈ Finset.range (l + 1),
          (l.choose j : R) * α ^ (k - l) * (Nat.signedStirlingFirst k l : R) *
            lam ^ j * (j : R) ^ 0 =
        degenerateStirlingFirst α k l * (lam + 1) ^ l := by
    rw [degenerateStirlingFirst_def, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_zero, one_pow, mul_one, mul_one]
    ring
  exact hbin

/-- Field evaluation of `degSimsek` at $n = 0$ for $\alpha \neq 0$:
$y_{1, \alpha}^*(0, k; \lambda) = \frac{\alpha^k}{k!} \sum_{l=0}^{k} s(k, l)
\left(\frac{\lambda + 1}{\alpha}\right)^l$. -/
theorem degSimsek_zero_left_eq_sum_div {K : Type*} [Field K] [CharZero K]
    (k : ℕ) {α : K} (hα : α ≠ 0) (lam : K) :
    degSimsek 0 k α lam =
      (α ^ k / (k.factorial : K)) *
        ∑ l ∈ Finset.range (k + 1),
          (Nat.signedStirlingFirst k l : K) * ((lam + 1) / α) ^ l := by
  rw [degSimsek_zero_left]
  have hscale :
      degenerateDescFactorial α (lam + 1) k =
        α ^ k * degenerateDescFactorial 1 ((lam + 1) / α) k := by
    have hpow := pow_mul_degenerateDescFactorial α⁻¹ α (lam + 1) k
    rw [inv_mul_cancel₀ hα, inv_mul_eq_div] at hpow
    calc
      degenerateDescFactorial α (lam + 1) k
        = (α * α⁻¹) ^ k * degenerateDescFactorial α (lam + 1) k := by
            rw [mul_inv_cancel₀ hα, one_pow, one_mul]
      _ = α ^ k * (α⁻¹ ^ k * degenerateDescFactorial α (lam + 1) k) := by
            rw [mul_pow, mul_assoc]
      _ = α ^ k * degenerateDescFactorial 1 ((lam + 1) / α) k := by rw [hpow]
  rw [hscale, degenerateDescFactorial_eq_sum_degenerateStirlingFirst]
  have hsum :
      ∑ l ∈ Finset.range (k + 1),
          degenerateStirlingFirst (1 : K) k l * ((lam + 1) / α) ^ l =
        ∑ l ∈ Finset.range (k + 1),
          (Nat.signedStirlingFirst k l : K) * ((lam + 1) / α) ^ l := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [degenerateStirlingFirst_one_left]
  rw [hsum, map_inv₀, map_natCast]
  ring

/-- Classical Simsek specialization at $\alpha = 0$:
$y_{1, 0}^*(n, k; \lambda) = y_1(n, k; \lambda)$. -/
@[simp, grind =]
theorem degSimsek_zero_deg (n k : ℕ) (lam : R) :
    degSimsek n k (0 : R) lam = simsekNumber n k lam := by
  rw [degSimsek_def, simsekNumber_def]
  congr 1
  have hcollapse :
      ∑ l ∈ Finset.range (k + 1),
          (∑ j ∈ Finset.range (l + 1),
            (l.choose j : R) * (0 : R) ^ (k - l) * (Nat.signedStirlingFirst k l : R) *
              lam ^ j * (j : R) ^ n) =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * (j : R) ^ n * lam ^ j := by
    rw [Finset.sum_range_succ]
    have hzero :
        ∑ l ∈ Finset.range k,
            (∑ j ∈ Finset.range (l + 1),
              (l.choose j : R) * (0 : R) ^ (k - l) * (Nat.signedStirlingFirst k l : R) *
                lam ^ j * (j : R) ^ n) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hkl : k - l ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hl)
      simp [zero_pow hkl]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm, mul_left_comm]
  exact hcollapse

/-- Evaluation of `degSimsek` at $\lambda = 0$:
$y_{1, \alpha}^*(n, k; 0) = \frac{1}{k!} (1)_{k, \alpha}$ if $n = 0$, and $0$ otherwise. -/
@[simp, grind =]
theorem degSimsek_zero_arg (n k : ℕ) (α : R) :
    degSimsek n k α (0 : R) =
      if n = 0 then algebraMap ℚ R (k.factorial : ℚ)⁻¹ * degenerateDescFactorial α 1 k else 0 := by
  split_ifs with hn
  · subst hn
    rw [degSimsek_zero_left, zero_add]
  · rw [degSimsek_def]
    have hzero :
        ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
            (l.choose j : R) * α ^ (k - l) * (Nat.signedStirlingFirst k l : R) *
              (0 : R) ^ j * (j : R) ^ n = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      cases j with
      | zero => simp [zero_pow hn]
      | succ j => simp
    rw [hzero, mul_zero]

end DefinitionAndBasic

/-! ### 2. Formal and analytic exponential generating functions -/

section GeneratingFunctions

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{y_{1, \alpha}^*(n, k; \lambda)}{n!} X^n \in R\llbracket X \rrbracket$
of the new type degenerate Simsek numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
def degSimsekGenSeries (k : ℕ) (α lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degSimsek n k α lam

variable {R}

/-- Definitional unfolding of `degSimsekGenSeries`. -/
theorem degSimsekGenSeries_def (k : ℕ) (α lam : R) :
    degSimsekGenSeries R k α lam =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degSimsek n k α lam :=
  rfl

/-- Coefficient of $X^n$ in `degSimsekGenSeries R k α lam`. -/
@[simp, grind =]
theorem coeff_degSimsekGenSeries (k n : ℕ) (α lam : R) :
    PowerSeries.coeff n (degSimsekGenSeries R k α lam) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degSimsek n k α lam :=
  PowerSeries.coeff_mk _ _

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degSimsekGenSeries`. -/
@[simp]
theorem map_degSimsekGenSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (k : ℕ) (α lam : R) :
    PowerSeries.map f (degSimsekGenSeries R k α lam) =
      degSimsekGenSeries S k (f α) (f lam) := by
  ext n
  simp [RingHom.map_rat_algebraMap, map_degSimsek]

/-- Factorial-cleared formal exponential generating series identity:
$k!\, \sum_{n=0}^{\infty} \frac{y_{1, \alpha}^*(n, k; \lambda)}{n!} X^n =
(\lambda e^X + 1)_{k, \alpha}$ in $R\llbracket X \rrbracket$. -/
theorem factorial_smul_degSimsekGenSeries (k : ℕ) (α lam : R) :
    (k.factorial : R) • degSimsekGenSeries R k α lam =
      degenerateDescFactorial (PowerSeries.C α) (PowerSeries.C lam * PowerSeries.exp R + 1) k := by
  rw [degenerateDescFactorial_eq_sum_degenerateStirlingFirst]
  ext n
  rw [PowerSeries.coeff_smul, coeff_degSimsekGenSeries, smul_eq_mul, degSimsek_def,
    mul_left_comm (k.factorial : R), ← mul_assoc (k.factorial : R), natCast_mul_inv_factorial,
    one_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hst : degenerateStirlingFirst (PowerSeries.C α) k l =
      PowerSeries.C ((Nat.signedStirlingFirst k l : R) * α ^ (k - l)) := by
    rw [degenerateStirlingFirst_def, ← map_pow, ← map_intCast (PowerSeries.C : R →+* R⟦X⟧),
      ← map_mul]
  rw [hst, PowerSeries.coeff_C_mul, add_pow]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, mul_pow, ← map_pow, ← map_natCast (PowerSeries.C : R →+* R⟦X⟧),
    mul_right_comm (PowerSeries.C (lam ^ j)), ← map_mul, PowerSeries.coeff_C_mul,
    PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div]
  ring

/-- Formal exponential generating series identity:
$\sum_{n=0}^{\infty} \frac{y_{1, \alpha}^*(n, k; \lambda)}{n!} X^n =
\frac{1}{k!} (\lambda e^X + 1)_{k, \alpha}$ in $R\llbracket X \rrbracket$. -/
theorem degSimsekGenSeries_eq (k : ℕ) (α lam : R) :
    degSimsekGenSeries R k α lam =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
        degenerateDescFactorial (PowerSeries.C α)
          (PowerSeries.C lam * PowerSeries.exp R + 1) k := by
  rw [← factorial_smul_degSimsekGenSeries, smul_smul, mul_comm, natCast_mul_inv_factorial,
    one_smul]

/-- Real exponential generating function
$F_k(t; \alpha, \lambda) = \frac{(\lambda e^t + 1)_{k, \alpha}}{k!}$ for $t \in \mathbb{R}$. -/
noncomputable def realDegSimsekGenFun (k : ℕ) (α lam t : ℝ) : ℝ :=
  degenerateDescFactorial α (lam * Real.exp t + 1) k / (k.factorial : ℝ)

/-- Definitional unfolding of `realDegSimsekGenFun`. -/
theorem realDegSimsekGenFun_def (k : ℕ) (α lam t : ℝ) :
    realDegSimsekGenFun k α lam t =
      degenerateDescFactorial α (lam * Real.exp t + 1) k / (k.factorial : ℝ) :=
  rfl

/-- Convergent real exponential generating series for `degSimsek`:
$\sum_{n=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) \frac{t^n}{n!} = F_k(t; \alpha, \lambda)$
(`HasSum` form). -/
theorem hasSum_degSimsek_div_factorial_real (k : ℕ) (α lam t : ℝ) :
    HasSum (fun n : ℕ ↦ degSimsek n k α lam * (t ^ n / (n.factorial : ℝ)))
      (realDegSimsekGenFun k α lam t) := by
  have hterm : ∀ l ∈ Finset.range (k + 1),
      HasSum (fun n : ℕ ↦
          ((k.factorial : ℝ)⁻¹ * α ^ (k - l) * (Nat.signedStirlingFirst k l : ℝ) *
            (l.factorial : ℝ)) * (simsekNumber n l lam * (t ^ n / (n.factorial : ℝ))))
        (((k.factorial : ℝ)⁻¹ * α ^ (k - l) * (Nat.signedStirlingFirst k l : ℝ) *
            (l.factorial : ℝ)) * ((lam * Real.exp t + 1) ^ l / (l.factorial : ℝ))) :=
    fun l _ ↦ (Real.hasSum_simsekNumber_div_factorial l lam t).mul_left _
  convert hasSum_sum hterm using 1
  · ext n
    rw [degSimsek_eq_sum_simsekNumber, map_inv₀, map_natCast, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · rw [realDegSimsekGenFun_def, degenerateDescFactorial_eq_sum_degenerateStirlingFirst,
      div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hlf : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    rw [degenerateStirlingFirst_def]
    field_simp [hlf]

/-- Convergent real exponential generating series for `degSimsek`:
$\sum_{n=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) \frac{t^n}{n!} = F_k(t; \alpha, \lambda)$
(`tsum` form). -/
theorem tsum_degSimsek_div_factorial_real (k : ℕ) (α lam t : ℝ) :
    ∑' n : ℕ, degSimsek n k α lam * (t ^ n / (n.factorial : ℝ)) =
      realDegSimsekGenFun k α lam t :=
  (hasSum_degSimsek_div_factorial_real k α lam t).tsum_eq

/-- Complex exponential generating function
$F_k(z; \alpha, \lambda) = \frac{(\lambda e^z + 1)_{k, \alpha}}{k!}$ for $z \in \mathbb{C}$. -/
noncomputable def complexDegSimsekGenFun (k : ℕ) (α lam z : ℂ) : ℂ :=
  degenerateDescFactorial α (lam * Complex.exp z + 1) k / (k.factorial : ℂ)

/-- Definitional unfolding of `complexDegSimsekGenFun`. -/
theorem complexDegSimsekGenFun_def (k : ℕ) (α lam z : ℂ) :
    complexDegSimsekGenFun k α lam z =
      degenerateDescFactorial α (lam * Complex.exp z + 1) k / (k.factorial : ℂ) :=
  rfl

/-- Convergent complex exponential generating series for `degSimsek`:
$\sum_{n=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) \frac{z^n}{n!} = F_k(z; \alpha, \lambda)$
(`HasSum` form). -/
theorem hasSum_degSimsek_div_factorial_complex (k : ℕ) (α lam z : ℂ) :
    HasSum (fun n : ℕ ↦ degSimsek n k α lam * (z ^ n / (n.factorial : ℂ)))
      (complexDegSimsekGenFun k α lam z) := by
  have hterm : ∀ l ∈ Finset.range (k + 1),
      HasSum (fun n : ℕ ↦
          ((k.factorial : ℂ)⁻¹ * α ^ (k - l) * (Nat.signedStirlingFirst k l : ℂ) *
            (l.factorial : ℂ)) * (simsekNumber n l lam * (z ^ n / (n.factorial : ℂ))))
        (((k.factorial : ℂ)⁻¹ * α ^ (k - l) * (Nat.signedStirlingFirst k l : ℂ) *
            (l.factorial : ℂ)) * ((lam * Complex.exp z + 1) ^ l / (l.factorial : ℂ))) :=
    fun l _ ↦ (Complex.hasSum_simsekNumber_div_factorial l lam z).mul_left _
  convert hasSum_sum hterm using 1
  · ext n
    rw [degSimsek_eq_sum_simsekNumber, map_inv₀, map_natCast, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · rw [complexDegSimsekGenFun_def, degenerateDescFactorial_eq_sum_degenerateStirlingFirst,
      div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hlf : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    rw [degenerateStirlingFirst_def]
    field_simp [hlf]

/-- Convergent complex exponential generating series for `degSimsek`:
$\sum_{n=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) \frac{z^n}{n!} = F_k(z; \alpha, \lambda)$
(`tsum` form). -/
theorem tsum_degSimsek_div_factorial_complex (k : ℕ) (α lam z : ℂ) :
    ∑' n : ℕ, degSimsek n k α lam * (z ^ n / (n.factorial : ℂ)) =
      complexDegSimsekGenFun k α lam z :=
  (hasSum_degSimsek_div_factorial_complex k α lam z).tsum_eq

private lemma degenerateDescFactorial_eq_pow_mul_descPochhammer
    {K : Type*} [Field K] (k : ℕ) {α : K} (hα : α ≠ 0) (x : K) :
    degenerateDescFactorial α x k = α ^ k * (descPochhammer K k).eval (x / α) := by
  have hpow := pow_mul_degenerateDescFactorial α⁻¹ α x k
  rw [inv_mul_cancel₀ hα, inv_mul_eq_div, degenerateDescFactorial_one_left] at hpow
  calc
    degenerateDescFactorial α x k
      = (α * α⁻¹) ^ k * degenerateDescFactorial α x k := by
          rw [mul_inv_cancel₀ hα, one_pow, one_mul]
    _ = α ^ k * (α⁻¹ ^ k * degenerateDescFactorial α x k) := by rw [mul_pow, mul_assoc]
    _ = α ^ k * (descPochhammer K k).eval (x / α) := by rw [hpow]

/-- Real falling-factorial representation of `realDegSimsekGenFun` for $\alpha \neq 0$:
$F_k(t; \alpha, \lambda) = \frac{\alpha^k}{k!} \left(\frac{\lambda e^t + 1}{\alpha}\right)_k$. -/
theorem realDegSimsekGenFun_eq_descPochhammer (k : ℕ) {α : ℝ} (hα : α ≠ 0) (lam t : ℝ) :
    realDegSimsekGenFun k α lam t =
      (α ^ k / (k.factorial : ℝ)) *
        (descPochhammer ℝ k).eval ((lam * Real.exp t + 1) / α) := by
  rw [realDegSimsekGenFun_def, degenerateDescFactorial_eq_pow_mul_descPochhammer k hα]
  ring

/-- Complex falling-factorial representation of `complexDegSimsekGenFun` for $\alpha \neq 0$:
$F_k(z; \alpha, \lambda) = \frac{\alpha^k}{k!} \left(\frac{\lambda e^z + 1}{\alpha}\right)_k$. -/
theorem complexDegSimsekGenFun_eq_descPochhammer (k : ℕ) {α : ℂ} (hα : α ≠ 0) (lam z : ℂ) :
    complexDegSimsekGenFun k α lam z =
      (α ^ k / (k.factorial : ℂ)) *
        (descPochhammer ℂ k).eval ((lam * Complex.exp z + 1) / α) := by
  rw [complexDegSimsekGenFun_def, degenerateDescFactorial_eq_pow_mul_descPochhammer k hα]
  ring

/-- Real higher-order Bernoulli polynomial representation for $\alpha \neq 0$:
$F_k(t; \alpha, \lambda) = \frac{\alpha^k}{k!} B_k^{(k+1)}\!\left(\frac{\lambda e^t + 1}{\alpha}
+ 1\right)$. -/
theorem realDegSimsekGenFun_eq_higherOrderBernoulli (k : ℕ) {α : ℝ} (hα : α ≠ 0) (lam t : ℝ) :
    realDegSimsekGenFun k α lam t =
      (α ^ k / (k.factorial : ℝ)) *
        higherOrderBernoulliFun (k + 1) k ((lam * Real.exp t + 1) / α + 1) := by
  rw [realDegSimsekGenFun_eq_descPochhammer k hα,
    Polynomial.descPochhammer_eval_eq_higherOrderBernoulli, ← higherOrderBernoulliFun_def]

/-- Complex higher-order Bernoulli polynomial representation for $\alpha \neq 0$:
$F_k(z; \alpha, \lambda) = \frac{\alpha^k}{k!} B_k^{(k+1)}\!\left(\frac{\lambda e^z + 1}{\alpha}
+ 1\right)$. -/
theorem complexDegSimsekGenFun_eq_higherOrderBernoulli (k : ℕ) {α : ℂ} (hα : α ≠ 0) (lam z : ℂ) :
    complexDegSimsekGenFun k α lam z =
      (α ^ k / (k.factorial : ℂ)) *
        Polynomial.aeval ((lam * Complex.exp z + 1) / α + 1)
          (Polynomial.higherOrderBernoulli (k + 1) k) := by
  rw [complexDegSimsekGenFun_eq_descPochhammer k hα,
    Polynomial.descPochhammer_eval_eq_higherOrderBernoulli]

end GeneratingFunctions

/-! ### 3. Functional equation and degenerate Stirling inversion -/

section FunctionalEquationAndInversion

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Real generating functional equation:
$(\lambda e^t)_{k, \alpha} = \sum_{l=0}^{k} (-1)_{k - l, \alpha} \binom{k}{l} l!\,
F_l(t; \alpha, \lambda)$. -/
theorem realDegSimsekGenFun_functional_eq (k : ℕ) (α lam t : ℝ) :
    degenerateDescFactorial α (lam * Real.exp t) k =
      ∑ l ∈ Finset.range (k + 1),
        degenerateDescFactorial α (-1) (k - l) * (k.choose l : ℝ) *
          (l.factorial : ℝ) * realDegSimsekGenFun l α lam t := by
  have hadd : lam * Real.exp t = (lam * Real.exp t + 1) + (-1) := by ring
  conv_lhs => rw [hadd, degenerateDescFactorial_add]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hlf : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [realDegSimsekGenFun_def, mul_assoc _ (l.factorial : ℝ), mul_div_cancel₀ _ hlf]
  ring

/-- Real generating functional equation in divided falling-factorial form for $\alpha \neq 0$:
$\alpha^k \left(\frac{\lambda e^t}{\alpha}\right)_k = \sum_{l=0}^{k} (-1)_{k - l, \alpha}
\binom{k}{l} l!\, F_l(t; \alpha, \lambda)$. -/
theorem realDegSimsekGenFun_functional_eq_div (k : ℕ) {α : ℝ} (hα : α ≠ 0) (lam t : ℝ) :
    α ^ k * (descPochhammer ℝ k).eval ((lam * Real.exp t) / α) =
      ∑ l ∈ Finset.range (k + 1),
        degenerateDescFactorial α (-1) (k - l) * (k.choose l : ℝ) *
          (l.factorial : ℝ) * realDegSimsekGenFun l α lam t := by
  rw [← degenerateDescFactorial_eq_pow_mul_descPochhammer k hα,
    realDegSimsekGenFun_functional_eq]

/-- Degenerate Stirling inversion identity:
$\sum_{j=0}^{k} \alpha^{k - j} s(k, j)\, \lambda^j j^n =
\sum_{l=0}^{k} (-1)_{k - l, \alpha} l! \binom{k}{l} y_{1, \alpha}^*(n, l; \lambda)$. -/
theorem sum_deg_stirlingFirst_mul_pow_eq_sum_degSimsek (n k : ℕ) (α lam : R) :
    ∑ j ∈ Finset.range (k + 1),
        α ^ (k - j) * (Nat.signedStirlingFirst k j : R) * lam ^ j * (j : R) ^ n =
      ∑ l ∈ Finset.range (k + 1),
        degenerateDescFactorial α (-1) (k - l) * (l.factorial : R) *
          (k.choose l : R) * degSimsek n l α lam := by
  have hps :
      degenerateDescFactorial (PowerSeries.C α) (PowerSeries.C lam * PowerSeries.exp R) k =
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : R⟦X⟧) *
            ((l.factorial : R) • degSimsekGenSeries R l α lam) *
            PowerSeries.C (degenerateDescFactorial α (-1) (k - l)) := by
    have hsplit : PowerSeries.C lam * PowerSeries.exp R =
        (PowerSeries.C lam * PowerSeries.exp R + 1) + (-1) := by ring
    conv_lhs => rw [hsplit, degenerateDescFactorial_add]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [factorial_smul_degSimsekGenSeries]
    congr 1
    have hmap := RingHom.map_degenerateDescFactorial (PowerSeries.C : R →+* R⟦X⟧) α (-1) (k - l)
    simpa using hmap.symm
  rw [degenerateDescFactorial_eq_sum_degenerateStirlingFirst] at hps
  have hcoeff := congrArg (PowerSeries.coeff n) hps
  rw [map_sum, map_sum] at hcoeff
  refine inv_factorial_mul_inj n ?_
  calc
    algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
        ∑ j ∈ Finset.range (k + 1),
          α ^ (k - j) * (Nat.signedStirlingFirst k j : R) * lam ^ j * (j : R) ^ n
      = ∑ j ∈ Finset.range (k + 1),
          PowerSeries.coeff n
            (degenerateStirlingFirst (PowerSeries.C α) k j *
              (PowerSeries.C lam * PowerSeries.exp R) ^ j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [degenerateStirlingFirst_def, mul_pow, ← map_pow,
            ← map_intCast (PowerSeries.C : R →+* R⟦X⟧), ← map_pow, ← mul_assoc, ← map_mul,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.exp_pow_eq_rescale_exp,
            PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div]
          ring
    _ = ∑ l ∈ Finset.range (k + 1),
          PowerSeries.coeff n
            ((k.choose l : R⟦X⟧) * ((l.factorial : R) • degSimsekGenSeries R l α lam) *
              PowerSeries.C (degenerateDescFactorial α (-1) (k - l))) := hcoeff
    _ = algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
          ∑ l ∈ Finset.range (k + 1),
            degenerateDescFactorial α (-1) (k - l) * (l.factorial : R) *
              (k.choose l : R) * degSimsek n l α lam := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← map_natCast (PowerSeries.C : R →+* R⟦X⟧), mul_right_comm, ← map_mul,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, coeff_degSimsekGenSeries, smul_eq_mul]
          ring

/-- Classical Simsek Stirling inversion ($\alpha = 0$):
$\lambda^k k^n = \sum_{l=0}^{k} (-1)^{k - l} \binom{k}{l} l!\, y_1(n, l; \lambda)$. -/
theorem sum_pow_eq_sum_simsekNumber (n k : ℕ) (lam : R) :
    lam ^ k * (k : R) ^ n =
      ∑ l ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - l) * (k.choose l : R) * (l.factorial : R) * simsekNumber n l lam :=
  (sum_neg_one_pow_choose_factorial_mul_simsekNumber n k lam).symm

end FunctionalEquationAndInversion

/-! ### 4. Explicit sums, Bernoulli bridges, and degenerate Stirling expansions -/

section ExplicitAndBridgeFormulas

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Primary explicit double-sum formula:
$y_{1, \alpha}^*(n, k; \lambda) = \frac{1}{k!} \sum_{l=0}^{k} \sum_{j=0}^{l}
\binom{l}{j} \alpha^{k - l} s(k, l)\, \lambda^j j^n$. -/
theorem degSimsek_eq_sum (n k : ℕ) (α lam : R) :
    degSimsek n k α lam =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
        ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
          (l.choose j : R) * α ^ (k - l) * (Nat.signedStirlingFirst k l : R) *
            lam ^ j * (j : R) ^ n :=
  degSimsek_def n k α lam

/-- Alternative explicit double-sum formula:
$y_{1, \alpha}^*(n, k; \lambda) = \frac{1}{k!} \sum_{l=0}^{k} \sum_{j=0}^{l}
\binom{k}{l} \alpha^{l - j} \lambda^j j^n (1)_{k - l, \alpha} s(l, j)$. -/
theorem degSimsek_eq_sum_alt (n k : ℕ) (α lam : R) :
    degSimsek n k α lam =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
        ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
          (k.choose l : R) * α ^ (l - j) * lam ^ j * (j : R) ^ n *
            degenerateDescFactorial α 1 (k - l) * (Nat.signedStirlingFirst l j : R) := by
  have hps :
      (k.factorial : R) • degSimsekGenSeries R k α lam =
        ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
          PowerSeries.C ((k.choose l : R) * α ^ (l - j) * lam ^ j *
            degenerateDescFactorial α 1 (k - l) * (Nat.signedStirlingFirst l j : R)) *
            PowerSeries.rescale (j : R) (PowerSeries.exp R) := by
    rw [factorial_smul_degSimsekGenSeries, degenerateDescFactorial_add]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [degenerateDescFactorial_eq_sum_degenerateStirlingFirst, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmap := RingHom.map_degenerateDescFactorial (PowerSeries.C : R →+* R⟦X⟧) α 1 (k - l)
    simp only [map_one] at hmap
    rw [← hmap, degenerateStirlingFirst_def, mul_pow, ← map_pow,
      ← map_intCast (PowerSeries.C : R →+* R⟦X⟧), ← map_pow,
      ← map_natCast (PowerSeries.C : R →+* R⟦X⟧), PowerSeries.exp_pow_eq_rescale_exp]
    simp only [map_mul]
    ring
  have hcoeff := congrArg (PowerSeries.coeff n) hps
  rw [PowerSeries.coeff_smul, coeff_degSimsekGenSeries, smul_eq_mul, map_sum] at hcoeff
  have hinner :
      (k.factorial : R) * degSimsek n k α lam =
        ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
          (k.choose l : R) * α ^ (l - j) * lam ^ j * (j : R) ^ n *
            degenerateDescFactorial α 1 (k - l) * (Nat.signedStirlingFirst l j : R) := by
    refine inv_factorial_mul_inj n ?_
    rw [mul_left_comm, hcoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div]
    ring
  rw [← hinner, ← mul_assoc, mul_comm (algebraMap ℚ R _), natCast_mul_inv_factorial, one_mul]

/-- Higher-order Bernoulli number representation for $k \ge 1$:
$y_{1, \alpha}^*(n, k; \lambda) = \frac{1}{k!} \sum_{j=0}^{k} \alpha^{k - j} \binom{k}{j}
\frac{j}{k} B_{k - j}^{(k)} \sum_{l=0}^{j} \binom{j}{l} \lambda^l l^n$. -/
theorem degSimsek_eq_sum_higherOrderBernoulli (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (α lam : R) :
    degSimsek n k α lam =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
        ∑ j ∈ Finset.range (k + 1),
          α ^ (k - j) * (k.choose j : R) *
            algebraMap ℚ R (((j : ℚ) / (k : ℚ)) * higherOrderBernoulli k (k - j)) *
            ∑ l ∈ Finset.range (j + 1), (j.choose l : R) * lam ^ l * (l : R) ^ n := by
  rw [degSimsek_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [Nat.signedStirlingFirst_succ_zero]
  · have hq := Nat.signedStirlingFirst_eq_choose_mul_higherOrderBernoulli hj1 hjk
    have hmap :
        (Nat.signedStirlingFirst k j : R) =
          (k.choose j : R) *
            algebraMap ℚ R (((j : ℚ) / (k : ℚ)) * higherOrderBernoulli k (k - j)) := by
      have h1 := congrArg (algebraMap ℚ R) hq
      simpa [map_mul, map_intCast, map_natCast, mul_assoc] using h1
    rw [hmap]
    ring

/-- Higher-order Bernoulli number representation over a characteristic-zero field $K$ for $k \ge 1$.
-/
theorem degSimsek_eq_sum_higherOrderBernoulli_field {K : Type*} [Field K] [CharZero K]
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (α lam : K) :
    degSimsek n k α lam =
      (k.factorial : K)⁻¹ *
        ∑ j ∈ Finset.range (k + 1),
          α ^ (k - j) * (k.choose j : K) *
            (((j : K) / (k : K)) * algebraMap ℚ K (higherOrderBernoulli k (k - j))) *
            ∑ l ∈ Finset.range (j + 1), (j.choose l : K) * lam ^ l * (l : K) ^ n := by
  rw [degSimsek_eq_sum_higherOrderBernoulli n hk α lam, map_inv₀, map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_div₀, map_natCast]

/-- Expansion via degenerate Stirling numbers of the second kind and classical Simsek numbers:
$y_{1, \alpha}^*(n, k; \lambda) = \frac{1}{k!} \sum_{l=0}^{k} \sum_{j=0}^{l}
S_{2, \alpha}(k, l)\, s(l, j)\, j!\, y_1(n, j; \lambda)$. -/
theorem degSimsek_eq_sum_degenerateStirlingSecond_simsekNumber (n k : ℕ) (α lam : R) :
    degSimsek n k α lam =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
        ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
          degenerateStirlingSecond α k l * (Nat.signedStirlingFirst l j : R) *
            (j.factorial : R) * simsekNumber n j lam := by
  rw [degSimsek_eq_sum_simsekNumber]
  congr 1
  have hrect :
      ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
          degenerateStirlingSecond α k l * (Nat.signedStirlingFirst l j : R) *
            (j.factorial : R) * simsekNumber n j lam =
        ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          degenerateStirlingSecond α k l * (Nat.signedStirlingFirst l j : R) *
            (j.factorial : R) * simsekNumber n j lam := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hlk)) fun j _ hj ↦ ?_
    have hlj : l < j := by
      rw [Finset.mem_range, not_lt] at hj
      exact hj
    simp [Nat.signedStirlingFirst_eq_zero_of_lt hlj]
  rw [hrect, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have horth :
      ∑ l ∈ Finset.range (k + 1),
          degenerateStirlingSecond α k l * (Nat.signedStirlingFirst l j : R) *
            (j.factorial : R) * simsekNumber n j lam =
        (∑ l ∈ Finset.range (k + 1),
            degenerateStirlingSecond α k l * (Nat.signedStirlingFirst l j : R)) *
          ((j.factorial : R) * simsekNumber n j lam) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [horth, sum_degenerateStirlingSecond_mul_signedStirlingFirst, degenerateStirlingFirst_def]
  ring

/-- Repaired expansion in terms of new-type degenerate Stirling numbers of the second kind
$S_2^*(n, j \mid \alpha / \lambda)$ over a characteristic-zero field $K$ for $\lambda \neq 0$:
$y_{1, \alpha}^*(n, k; \lambda) = \frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} j!\, \lambda^j
(\lambda + 1)_{k - j, \alpha}\, S_2^*(n, j \mid \alpha / \lambda)$. -/
theorem degSimsek_eq_sum_degStirlingSecondStar {K : Type*} [Field K] [CharZero K]
    (n k : ℕ) (α : K) {lam : K} (hlam : lam ≠ 0) :
    degSimsek n k α lam =
      (k.factorial : K)⁻¹ *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : K) * (j.factorial : K) * lam ^ j *
            degenerateDescFactorial α (lam + 1) (k - j) *
            degStirlingSecondStar (α / lam) n j := by
  have hps :
      (k.factorial : K) • degSimsekGenSeries K k α lam =
        ∑ j ∈ Finset.range (k + 1),
          PowerSeries.C ((k.choose j : K) * (j.factorial : K) * lam ^ j *
            degenerateDescFactorial α (lam + 1) (k - j)) *
            PaperLib.PowerSeries.degStirlingSecondStarSeries K (α / lam) j := by
    rw [factorial_smul_degSimsekGenSeries]
    have hsplit : PowerSeries.C lam * PowerSeries.exp K + 1 =
        PowerSeries.C lam * (PowerSeries.exp K - 1) + PowerSeries.C (lam + 1) := by
      rw [map_add, map_one]
      ring
    rw [hsplit, degenerateDescFactorial_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hscale :
        degenerateDescFactorial (PowerSeries.C α) (PowerSeries.C lam * (PowerSeries.exp K - 1)) j =
          PowerSeries.C (lam ^ j) *
            degenerateDescFactorial (PowerSeries.C (α / lam)) (PowerSeries.exp K - 1) j := by
      have hmul := pow_mul_degenerateDescFactorial
        (PowerSeries.C lam) (PowerSeries.C (α / lam)) (PowerSeries.exp K - 1) j
      rw [← map_mul, mul_div_cancel₀ α hlam, ← map_pow] at hmul
      exact hmul.symm
    have hstar :
        degenerateDescFactorial (PowerSeries.C (α / lam)) (PowerSeries.exp K - 1) j =
          PowerSeries.C (j.factorial : K) *
            PaperLib.PowerSeries.degStirlingSecondStarSeries K (α / lam) j := by
      rw [degenerateDescFactorial_eq_sum_degenerateStirlingFirst, ← PowerSeries.smul_eq_C_mul,
        PaperLib.PowerSeries.factorial_smul_degStirlingSecondStarSeries]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [PowerSeries.smul_eq_C_mul]
      congr 1
      have hmap := RingHom.map_degenerateStirlingFirst
        (PowerSeries.C : K →+* K⟦X⟧) (α / lam) j m
      exact hmap.symm
    have hdesc :
        degenerateDescFactorial (PowerSeries.C α) (PowerSeries.C (lam + 1)) (k - j) =
          PowerSeries.C (degenerateDescFactorial α (lam + 1) (k - j)) := by
      have hmap := RingHom.map_degenerateDescFactorial
        (PowerSeries.C : K →+* K⟦X⟧) α (lam + 1) (k - j)
      exact hmap.symm
    rw [hscale, hstar, hdesc, ← map_natCast (PowerSeries.C : K →+* K⟦X⟧)]
    simp only [map_mul]
    ring
  have hcoeff := congrArg (PowerSeries.coeff n) hps
  rw [PowerSeries.coeff_smul, coeff_degSimsekGenSeries, smul_eq_mul, map_sum] at hcoeff
  have hinner :
      (k.factorial : K) * degSimsek n k α lam =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : K) * (j.factorial : K) * lam ^ j *
            degenerateDescFactorial α (lam + 1) (k - j) *
            degStirlingSecondStar (α / lam) n j := by
    refine inv_factorial_mul_inj n ?_
    rw [mul_left_comm, hcoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PaperLib.PowerSeries.coeff_degStirlingSecondStarSeries]
    ring
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← hinner, inv_mul_cancel_left₀ hk0]

/-- Counterexample refuting the un-repaired formula with fixed second index $k$ inside $S_2^*$:
at $(n, k, \alpha, \lambda) = (0, 1, 1, 1)$, the left-hand side equals $2$ while the right-hand
side equals $0$. -/
theorem not_forall_degSimsek_eq_sum_degStirlingSecondStar_right :
    ¬ (∀ (n k : ℕ) (α lam : ℚ), lam ≠ 0 →
      degSimsek n k α lam =
        (k.factorial : ℚ)⁻¹ *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℚ) * (j.factorial : ℚ) * lam ^ j *
              degenerateDescFactorial α (lam + 1) (k - j) *
              degStirlingSecondStar (α / lam) n k) := by
  intro h
  have h01 := h 0 1 1 1 one_ne_zero
  have hlhs : degSimsek 0 1 (1 : ℚ) 1 = 2 := by
    rw [degSimsek_one_right]
    norm_num
  have hrhs :
      ((1 : ℕ).factorial : ℚ)⁻¹ *
          ∑ j ∈ Finset.range 2,
            ((1 : ℕ).choose j : ℚ) * (j.factorial : ℚ) * (1 : ℚ) ^ j *
              degenerateDescFactorial (1 : ℚ) (1 + 1) (1 - j) *
              degStirlingSecondStar ((1 : ℚ) / 1) 0 1 = 0 := by
    simp [degStirlingSecondStar_zero_succ]
  rw [hlhs, hrhs] at h01
  norm_num at h01

end ExplicitAndBridgeFormulas

/-! ### 5. Column and row recurrence relations -/

section Recurrences

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Column recurrence with respect to $k$:
$y_{1, \alpha}^*(n, k + 1; \lambda) = \frac{1}{k + 1} \left(
\lambda \sum_{l=0}^{n} \binom{n}{l} y_{1, \alpha}^*(l, k; \lambda)
+ (1 - k\alpha)\, y_{1, \alpha}^*(n, k; \lambda) \right)$. -/
theorem degSimsek_succ_right (n k : ℕ) (α lam : R) :
    degSimsek n (k + 1) α lam =
      algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ *
        (lam * ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * degSimsek l k α lam +
          (1 - (k : R) * α) * degSimsek n k α lam) := by
  have hps :
      ((k + 1).factorial : R) • degSimsekGenSeries R (k + 1) α lam =
        (k.factorial : R) •
          (PowerSeries.C lam * (PowerSeries.exp R * degSimsekGenSeries R k α lam) +
            PowerSeries.C (1 - (k : R) * α) * degSimsekGenSeries R k α lam) := by
    calc
      ((k + 1).factorial : R) • degSimsekGenSeries R (k + 1) α lam
        = degenerateDescFactorial (PowerSeries.C α)
            (PowerSeries.C lam * PowerSeries.exp R + 1) (k + 1) :=
          factorial_smul_degSimsekGenSeries (k + 1) α lam
      _ = degenerateDescFactorial (PowerSeries.C α)
            (PowerSeries.C lam * PowerSeries.exp R + 1) k *
            (PowerSeries.C lam * PowerSeries.exp R + 1 - (k : R⟦X⟧) * PowerSeries.C α) :=
          degenerateDescFactorial_succ _ _ k
      _ = ((k.factorial : R) • degSimsekGenSeries R k α lam) *
            (PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C (1 - (k : R) * α)) := by
          rw [factorial_smul_degSimsekGenSeries]
          simp only [map_sub, map_one, map_mul, map_natCast]
          ring
      _ = (k.factorial : R) •
            (PowerSeries.C lam * (PowerSeries.exp R * degSimsekGenSeries R k α lam) +
              PowerSeries.C (1 - (k : R) * α) * degSimsekGenSeries R k α lam) := by
          simp only [PowerSeries.smul_eq_C_mul]
          ring
  have hcoeff := congrArg (PowerSeries.coeff n) hps
  have hexp_mul :
      PowerSeries.coeff n (PowerSeries.exp R * degSimsekGenSeries R k α lam) =
        algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
          ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * degSimsek l k α lam := by
    rw [mul_comm (PowerSeries.exp R), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    dsimp only
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [coeff_degSimsekGenSeries, PowerSeries.coeff_exp, one_div]
    have hq : algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.choose l : R) =
        algebraMap ℚ R ((n - l).factorial : ℚ)⁻¹ * algebraMap ℚ R (l.factorial : ℚ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ R) (n.choose l), ← map_mul,
        ← inv_factorial_mul_inv_factorial_eq hln, map_mul, mul_comm]
    rw [← mul_assoc _ (n.choose l : R), hq]
    ring
  rw [PowerSeries.coeff_smul, coeff_degSimsekGenSeries, smul_eq_mul, PowerSeries.coeff_smul,
    map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_degSimsekGenSeries,
    hexp_mul, smul_eq_mul] at hcoeff
  have hclear :
      ((k + 1).factorial : R) * degSimsek n (k + 1) α lam =
        (k.factorial : R) *
          (lam * ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * degSimsek l k α lam +
            (1 - (k : R) * α) * degSimsek n k α lam) := by
    refine inv_factorial_mul_inj n ?_
    calc
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
          (((k + 1).factorial : R) * degSimsek n (k + 1) α lam)
        = ((k + 1).factorial : R) *
            (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degSimsek n (k + 1) α lam) := by ring
      _ = (k.factorial : R) *
            (lam * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
                ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * degSimsek l k α lam) +
              (1 - (k : R) * α) *
                (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degSimsek n k α lam)) := hcoeff
      _ = algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
            ((k.factorial : R) *
              (lam * ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * degSimsek l k α lam +
                (1 - (k : R) * α) * degSimsek n k α lam)) := by ring
  have hmul := congrArg (algebraMap ℚ R ((k + 1).factorial : ℚ)⁻¹ * ·) hclear
  rw [← mul_assoc, mul_comm (algebraMap ℚ R ((k + 1).factorial : ℚ)⁻¹),
    natCast_mul_inv_factorial, one_mul] at hmul
  rw [hmul]
  have hfac_div :
      algebraMap ℚ R ((k + 1).factorial : ℚ)⁻¹ * (k.factorial : R) =
        algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    rw [mul_inv, map_mul, mul_assoc, mul_comm (algebraMap ℚ R (k.factorial : ℚ)⁻¹),
      natCast_mul_inv_factorial, mul_one]
  rw [← mul_assoc, hfac_div]

/-- Row recurrence with respect to $n$ for $k \ge 1$:
$y_{1, \alpha}^*(n + 1, k; \lambda) =
\frac{\lambda}{k} \sum_{j=0}^{n} \binom{n}{j}
\bigl(y_{1, \alpha}^*(j, k - 1; \lambda) + y_{1, \alpha}^*(j + 1, k - 1; \lambda)\bigr)
+ \frac{1 + \alpha - k\alpha}{k}\, y_{1, \alpha}^*(n + 1, k - 1; \lambda)$. -/
theorem degSimsek_succ_left (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (α lam : R) :
    degSimsek (n + 1) k α lam =
      (lam * algebraMap ℚ R (k : ℚ)⁻¹) *
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : R) * (degSimsek j (k - 1) α lam + degSimsek (j + 1) (k - 1) α lam) +
        ((1 + α - (k : R) * α) * algebraMap ℚ R (k : ℚ)⁻¹) *
          degSimsek (n + 1) (k - 1) α lam := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.succ_eq_add_one]
  rw [degSimsek_succ_right (n + 1) m α lam]
  have hpascal :
      ∑ l ∈ Finset.range (n + 2), ((n + 1).choose l : R) * degSimsek l m α lam =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : R) * (degSimsek j m α lam + degSimsek (j + 1) m α lam) := by
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hsplit :
        ∑ j ∈ Finset.range (n + 1), ((n + 1).choose (j + 1) : R) * degSimsek (j + 1) m α lam =
          (∑ j ∈ Finset.range (n + 1), (n.choose (j + 1) : R) * degSimsek (j + 1) m α lam) +
            ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * degSimsek (j + 1) m α lam := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    have hshift :
        (∑ j ∈ Finset.range (n + 1), (n.choose (j + 1) : R) * degSimsek (j + 1) m α lam) +
            degSimsek 0 m α lam =
          ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * degSimsek j m α lam := by
      rw [Finset.sum_range_succ (fun j ↦ (n.choose (j + 1) : R) * degSimsek (j + 1) m α lam) n,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul, add_zero,
        Finset.sum_range_succ' (fun j ↦ (n.choose j : R) * degSimsek j m α lam) n]
      simp [add_comm]
    rw [hsplit]
    calc
      (∑ j ∈ Finset.range (n + 1), (n.choose (j + 1) : R) * degSimsek (j + 1) m α lam) +
          (∑ j ∈ Finset.range (n + 1), (n.choose j : R) * degSimsek (j + 1) m α lam) +
          degSimsek 0 m α lam
        = ((∑ j ∈ Finset.range (n + 1), (n.choose (j + 1) : R) * degSimsek (j + 1) m α lam) +
              degSimsek 0 m α lam) +
            ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * degSimsek (j + 1) m α lam := by ring
      _ = (∑ j ∈ Finset.range (n + 1), (n.choose j : R) * degSimsek j m α lam) +
            ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * degSimsek (j + 1) m α lam := by
          rw [hshift]
      _ = ∑ j ∈ Finset.range (n + 1),
            (n.choose j : R) * (degSimsek j m α lam + degSimsek (j + 1) m α lam) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  rw [hpascal]
  have hcoef : (1 : R) - (m : R) * α = 1 + α - ((m + 1 : ℕ) : R) * α := by
    push_cast
    ring
  rw [hcoef]
  ring

end Recurrences

/-! ### 6. Non-vacuity and separation witness -/

section Witness

/-- Non-vacuity and classical-separation witness on $\mathbb{Q}$ and $\mathbb{R}$:
exhibits nontriviality of $\mathbb{Q}$ and $\mathbb{R}$, exact evaluations
$y_{1, 2}^*(1, 2; 3) = 9$, $y_{1, 2}^*(0, 2; 3) = 4$, and $F_2(0; 2, 3) = 4$, and strict
separation from the classical Simsek number $y_1(1, 2; 3) = 12$. -/
theorem exists_degSimsek_numbers_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      degSimsek 1 2 (2 : ℚ) 3 = 9 ∧
      PowerSeries.coeff 1 (degSimsekGenSeries ℚ 2 (2 : ℚ) 3) = 9 ∧
      degSimsek 1 2 (2 : ℚ) 3 ≠ simsekNumber 1 2 (3 : ℚ) ∧
      degSimsek 1 2 (2 : ℝ) 3 = 9 ∧
      degSimsek 0 2 (2 : ℝ) 3 = 4 ∧
      realDegSimsekGenFun 2 (2 : ℝ) 3 0 = 4 := by
  have hq01 : degSimsek 0 1 (2 : ℚ) 3 = 4 := by
    rw [degSimsek_one_right]
    norm_num
  have hq11 : degSimsek 1 1 (2 : ℚ) 3 = 3 := by
    rw [degSimsek_one_right]
    norm_num
  have hq12 : degSimsek 1 2 (2 : ℚ) 3 = 9 := by
    rw [degSimsek_succ_right, Finset.sum_range_succ, Finset.sum_range_one, hq01, hq11]
    norm_num
  have hr01 : degSimsek 0 1 (2 : ℝ) 3 = 4 := by
    rw [degSimsek_one_right]
    norm_num
  have hr11 : degSimsek 1 1 (2 : ℝ) 3 = 3 := by
    rw [degSimsek_one_right]
    norm_num
  have hr12 : degSimsek 1 2 (2 : ℝ) 3 = 9 := by
    rw [degSimsek_succ_right, Finset.sum_range_succ, Finset.sum_range_one, hr01, hr11]
    norm_num
  refine ⟨inferInstance, inferInstance, hq12, ?_, ?_, hr12, ?_, ?_⟩
  · rw [coeff_degSimsekGenSeries, hq12]
    norm_num
  · have hcl : simsekNumber 1 2 (3 : ℚ) = 12 := by
      simp [simsekNumber_def, Finset.sum_range_succ]
      norm_num
    rw [hq12, hcl]
    norm_num
  · rw [degSimsek_zero_left, degenerateDescFactorial_two]
    norm_num
  · simp [realDegSimsekGenFun_def, degenerateDescFactorial_two]
    norm_num

end Witness

end Papers.arxiv_2508_11720
