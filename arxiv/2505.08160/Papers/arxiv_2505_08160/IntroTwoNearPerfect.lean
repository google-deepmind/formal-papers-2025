module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satvik Beri, Joshua Zelinsky, "On near
   superperfect numbers, the Goormaghtigh conjecture, and Mertens' theorem", arXiv:2505.08160,
   https://arxiv.org/abs/2505.08160. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.NearPerfect

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Introductory Near-Perfect Families and `2`-Near-Perfect Classifications

Formalization of the introductory near-perfect constructions and `2`-near-perfect classification
results reviewed in Section 1 of Satvik Beri and Joshua Zelinsky,
*"On near superperfect numbers, the Goormaghtigh conjecture, and Mertens' theorem"*
(`arXiv:2505.08160v1`, `main.tex` lines 54–79):

1. Pollack and Shevelev's three infinite families of `1`-near-perfect numbers (`main.tex`
   lines 56–60), together with concrete witnesses and the sharp `0 < k` characterization for the
   first family.
2. Classification of `2`-near-perfect numbers of the form `n = 2 ^ k * p` with `p` prime and
   `0 < k` into four explicit rational divisor-form cases (`IsTwoPowPrimeTwoNearPerfectCase`,
   `two_pow_mul_prime_cases`), with concrete witnesses for all four families
   (`n = 12, 40, 80, 48, 96`).
3. Complete classification of `2`-near-perfect numbers of the form `n = 2 ^ k * p ^ 2` with `p`
   prime: `n ∈ {18, 36, 200}` (`two_pow_mul_prime_sq_mem`,
   `isTwoNearPerfect_two_pow_mul_prime_sq_iff`).

## Main declarations

- Pollack–Shevelev `1`-near-perfect families:
  `isKNearPerfectWith_pollack_shevelev_one`, `isKNearPerfect_pollack_shevelev_one`,
  `isKNearPerfectWith_pollack_shevelev_one_iff`,
  `not_isKNearPerfectWith_pollack_shevelev_one_zero_two`,
  `isKNearPerfectWith_pollack_shevelev_two`, `isKNearPerfect_pollack_shevelev_two`,
  `isKNearPerfectWith_pollack_shevelev_three`, `isKNearPerfect_pollack_shevelev_three`.
- Classification of `2`-near-perfect numbers of the form `2 ^ k * p`:
  `IsTwoPowPrimeTwoNearPerfectCase`, `isTwoPowPrimeTwoNearPerfectCase_def`,
  `isTwoPowPrimeTwoNearPerfectCase_iff`, `isTwoPowPrimeTwoNearPerfectCase_iff_cleared`,
  `IsTwoNearPerfectWith.two_pow_mul_prime_cases`,
  `IsTwoNearPerfect.exists_two_pow_mul_prime_case`.
- Classification of `2`-near-perfect numbers of the form `2 ^ k * p ^ 2`:
  `IsTwoNearPerfectWith.two_pow_mul_prime_sq_mem`, `IsTwoNearPerfect.two_pow_mul_prime_sq_mem`,
  `isTwoNearPerfect_two_pow_mul_prime_sq_iff`.

## Source correspondence

- `main.tex` lines 56–60 (Pollack–Shevelev families):
  `isKNearPerfectWith_pollack_shevelev_one`, `isKNearPerfectWith_pollack_shevelev_two`,
  `isKNearPerfectWith_pollack_shevelev_three`.
- Theorem 1 (`\label{classification of 2 near perfect of form power of two times a prime}`,
  `main.tex` lines 68–75): `IsTwoPowPrimeTwoNearPerfectCase`,
  `IsTwoNearPerfectWith.two_pow_mul_prime_cases`,
  `IsTwoNearPerfect.exists_two_pow_mul_prime_case`.
- Theorem 2 (`\label{Second main result power of 2 times square of a prime}`, `main.tex`
  lines 77–78): `IsTwoNearPerfectWith.two_pow_mul_prime_sq_mem`,
  `IsTwoNearPerfect.two_pow_mul_prime_sq_mem`, `isTwoNearPerfect_two_pow_mul_prime_sq_iff`.

## Formalization notes

In the introductory summary of Pollack and Shevelev's first `1`-near-perfect family
`$2^{t-1}(2^t - 2^k - 1)$` (`main.tex` line 57), the condition `$k \ge 1$` from Pollack and
Shevelev (2012) is omitted: at `$k = 0, t = 2$`, `$2^2 - 2^0 - 1 = 2$` is prime, giving `$n = 4$`
with `$\sigma(4) = 7 \ne 9 = 2 \cdot 4 + 2^0$`
(`not_isKNearPerfectWith_pollack_shevelev_one_zero_two`). Under primality of `$2^t - 2^k - 1$`,
`isKNearPerfectWith_pollack_shevelev_one_iff` proves that `$2^{t-1}(2^t - 2^k - 1)$` is
`1`-near-perfect with omitted divisor `$2^k$` if and only if `$0 < k$` (equivalently
`$2^t - 2^k - 1 \ne 2$`).
-/

@[expose] public section

namespace Papers.arxiv_2505_08160

open Nat Finset
open scoped ArithmeticFunction.sigma

/-! ### Pollack–Shevelev's Three `1`-Near-Perfect Families -/

section PollackShevelev

private lemma mersenne_exp_ge_two_and_ne_two {p : ℕ} (hp : (2 ^ p - 1).Prime) :
    2 ≤ p ∧ 2 ^ p - 1 ≠ 2 := by
  have hp2 : 2 ≤ p := by
    by_contra hlt
    interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
  refine ⟨hp2, ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
  have hpow : 4 ≤ 2 ^ (r + 2) := by
    rw [pow_add]
    have h1 : 1 ≤ 2 ^ r := one_le_pow₀ (by decide)
    omega
  omega

private lemma two_pow_add_one_lt_of_prime_sub {k t : ℕ} (hp : (2 ^ t - 2 ^ k - 1).Prime) :
    2 ^ k + 1 < 2 ^ t ∧ k < t := by
  have h2 : 2 ≤ 2 ^ t - 2 ^ k - 1 := hp.two_le
  have hlt : 2 ^ k + 1 < 2 ^ t := by omega
  have hkt : k < t := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  exact ⟨hlt, hkt⟩

/-- Pollack–Shevelev's first family of `1`-near-perfect numbers: if `0 < k` and
`2 ^ t - 2 ^ k - 1` is prime, then `2 ^ (t - 1) * (2 ^ t - 2 ^ k - 1)` is `1`-near-perfect with
omitted divisor `{2 ^ k}`. -/
theorem isKNearPerfectWith_pollack_shevelev_one {k t : ℕ} (hk : 0 < k)
    (hp : (2 ^ t - 2 ^ k - 1).Prime) :
    IsKNearPerfectWith 1 {2 ^ k} (2 ^ (t - 1) * (2 ^ t - 2 ^ k - 1)) := by
  obtain ⟨hlt, hkt⟩ := two_pow_add_one_lt_of_prime_sub hp
  set q := 2 ^ t - 2 ^ k - 1
  have ht1 : 1 ≤ t := by omega
  have hq_odd : q % 2 = 1 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hqk : q + 2 ^ (k' + 1) + 1 = 2 ^ (t' + 1) := by omega
    rw [pow_succ', pow_succ'] at hqk
    omega
  have hq2 : q ≠ 2 := by omega
  have hpos : 0 < 2 ^ (t - 1) * q := mul_pos (pow_pos (by decide) _) hp.pos
  rw [isKNearPerfectWith_iff]
  refine ⟨hpos, singleton_subset_iff.mpr (mem_divisors.mpr
    ⟨ dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) q, hpos.ne' ⟩), card_singleton _, ?_⟩
  rw [sum_singleton, ← pow_one q, sigma_one_two_pow_mul_odd_prime_pow hp hq2 (t - 1) 1]
  rw [Nat.sub_add_cancel ht1, sum_range_succ, sum_range_one, pow_zero, pow_one]
  have h1q : 1 + q = 2 ^ t - 2 ^ k := by omega
  rw [h1q]
  have h2t1 : 2 * (2 ^ (t - 1) * q) = 2 ^ t * q := by
    conv_rhs => rw [← Nat.sub_add_cancel ht1, pow_succ']
    ring
  rw [h2t1]
  zify [show 1 ≤ 2 ^ t from one_le_pow₀ (by decide),
    show 2 ^ k ≤ 2 ^ t by omega, show 2 ^ k + 1 ≤ 2 ^ t by omega]
  have hsub : (q : ℤ) = (2 : ℤ) ^ t - (2 : ℤ) ^ k - 1 := by
    dsimp [q]
    zify [show 1 ≤ 2 ^ t - 2 ^ k by omega, show 2 ^ k ≤ 2 ^ t by omega]
  rw [hsub]
  ring

/-- Existential corollary of `isKNearPerfectWith_pollack_shevelev_one`. -/
theorem isKNearPerfect_pollack_shevelev_one {k t : ℕ} (hk : 0 < k)
    (hp : (2 ^ t - 2 ^ k - 1).Prime) :
    IsKNearPerfect 1 (2 ^ (t - 1) * (2 ^ t - 2 ^ k - 1)) :=
  isKNearPerfect_iff.mpr ⟨{2 ^ k}, isKNearPerfectWith_pollack_shevelev_one hk hp⟩

/-- At the degenerate boundary `k = 0, t = 2` where `2 ^ 2 - 2 ^ 0 - 1 = 2` is prime, the number
`2 ^ (2 - 1) * (2 ^ 2 - 2 ^ 0 - 1) = 4` is not `1`-near-perfect with `{2 ^ 0}`. -/
theorem not_isKNearPerfectWith_pollack_shevelev_one_zero_two :
    ¬ IsKNearPerfectWith 1 {2 ^ 0} (2 ^ (2 - 1) * (2 ^ 2 - 2 ^ 0 - 1)) := by
  rw [isKNearPerfectWith_iff, ArithmeticFunction.sigma_one_apply]
  decide

/-- Under primality of `2 ^ t - 2 ^ k - 1`, Pollack–Shevelev's first expression is
`1`-near-perfect with omitted divisor `{2 ^ k}` if and only if `0 < k`. -/
theorem isKNearPerfectWith_pollack_shevelev_one_iff {k t : ℕ}
    (hp : (2 ^ t - 2 ^ k - 1).Prime) :
    IsKNearPerfectWith 1 {2 ^ k} (2 ^ (t - 1) * (2 ^ t - 2 ^ k - 1)) ↔ 0 < k := by
  refine ⟨fun h ↦ ?_, fun hk ↦ isKNearPerfectWith_pollack_shevelev_one hk hp⟩
  by_contra hk0
  have hk_eq : k = 0 := by omega
  subst hk_eq
  obtain ⟨hlt, _⟩ := two_pow_add_one_lt_of_prime_sub hp
  have ht2 : 2 ≤ t := by
    rcases t with _ | _ | _ <;> omega
  have hdvd : 2 ∣ 2 ^ t - 2 ^ 0 - 1 := by
    obtain ⟨r, rfl⟩ : ∃ r, t = r + 2 := ⟨t - 2, by omega⟩
    rw [pow_add]
    exact ⟨2 * 2 ^ r - 1, by omega⟩
  have h2eq : 2 ^ t - 2 ^ 0 - 1 = 2 :=
    (((Nat.dvd_prime hp).mp hdvd).resolve_left (by decide)).symm
  have ht_eq : t = 2 := by
    by_contra hne
    have ht3 : 3 ≤ t := by omega
    have hge : 2 ^ 3 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht3
    omega
  subst ht_eq
  exact not_isKNearPerfectWith_pollack_shevelev_one_zero_two h

/-- Pollack–Shevelev's first family stated under the odd-prime condition
`2 ^ t - 2 ^ k - 1 ≠ 2`. -/
theorem isKNearPerfectWith_pollack_shevelev_one_of_ne_two {k t : ℕ}
    (hp : (2 ^ t - 2 ^ k - 1).Prime) (hne : 2 ^ t - 2 ^ k - 1 ≠ 2) :
    IsKNearPerfectWith 1 {2 ^ k} (2 ^ (t - 1) * (2 ^ t - 2 ^ k - 1)) := by
  refine isKNearPerfectWith_pollack_shevelev_one ?_ hp
  by_contra hk0
  have hk_eq : k = 0 := by omega
  subst hk_eq
  obtain ⟨hlt, _⟩ := two_pow_add_one_lt_of_prime_sub hp
  have ht2 : 2 ≤ t := by
    rcases t with _ | _ | _ <;> omega
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 2 := ⟨t - 2, by omega⟩
  have hdvd : 2 ∣ 2 ^ (r + 2) - 2 ^ 0 - 1 := by
    rw [pow_add]
    exact ⟨2 * 2 ^ r - 1, by omega⟩
  exact hne (((Nat.dvd_prime hp).mp hdvd).resolve_left (by decide)).symm

/-- Pollack–Shevelev's second family of `1`-near-perfect numbers: if `2 ^ p - 1` is a Mersenne
prime, then `2 ^ (2 * p - 1) * (2 ^ p - 1)` is `1`-near-perfect with omitted divisor
`{2 ^ p * (2 ^ p - 1)}`. -/
theorem isKNearPerfectWith_pollack_shevelev_two {p : ℕ} (hp : (2 ^ p - 1).Prime) :
    IsKNearPerfectWith 1 {2 ^ p * (2 ^ p - 1)} (2 ^ (2 * p - 1) * (2 ^ p - 1)) := by
  obtain ⟨hp2, hq2⟩ := mersenne_exp_ge_two_and_ne_two hp
  set q := 2 ^ p - 1
  have hpos : 0 < 2 ^ (2 * p - 1) * q := mul_pos (pow_pos (by decide) _) hp.pos
  rw [isKNearPerfectWith_iff]
  refine ⟨hpos, singleton_subset_iff.mpr (mem_divisors.mpr
    ⟨mul_dvd_mul_right (pow_dvd_pow 2 (by omega)) q, hpos.ne'⟩), card_singleton _, ?_⟩
  rw [sum_singleton, ← pow_one q, sigma_one_two_pow_mul_odd_prime_pow hp hq2 (2 * p - 1) 1]
  rw [show 2 * p - 1 + 1 = 2 * p by omega, sum_range_succ, sum_range_one, pow_zero, pow_one]
  have h1q : 1 + q = 2 ^ p := by
    have h1 : 1 ≤ 2 ^ p := one_le_pow₀ (by decide)
    omega
  have h2n : 2 * (2 ^ (2 * p - 1) * q) = 2 ^ (2 * p) * q := by
    conv_rhs => rw [show 2 * p = (2 * p - 1) + 1 by omega, pow_succ']
    ring
  rw [h1q, h2n]
  zify [show 1 ≤ 2 ^ (2 * p) from one_le_pow₀ (by decide),
    show 1 ≤ 2 ^ p from one_le_pow₀ (by decide)]
  have hq_z : (q : ℤ) = (2 : ℤ) ^ p - 1 := by
    dsimp [q]
    zify [show 1 ≤ 2 ^ p from one_le_pow₀ (by decide)]
  rw [hq_z, show (2 : ℤ) ^ (2 * p) = ((2 : ℤ) ^ p) ^ 2 by rw [← pow_mul, mul_comm]]
  ring

/-- Existential corollary of `isKNearPerfectWith_pollack_shevelev_two`. -/
theorem isKNearPerfect_pollack_shevelev_two {p : ℕ} (hp : (2 ^ p - 1).Prime) :
    IsKNearPerfect 1 (2 ^ (2 * p - 1) * (2 ^ p - 1)) :=
  isKNearPerfect_iff.mpr ⟨{2 ^ p * (2 ^ p - 1)}, isKNearPerfectWith_pollack_shevelev_two hp⟩

/-- Pollack–Shevelev's third family of `1`-near-perfect numbers: if `2 ^ p - 1` is a Mersenne
prime, then `2 ^ (p - 1) * (2 ^ p - 1) ^ 2` is `1`-near-perfect with omitted divisor
`{2 ^ p - 1}`. -/
theorem isKNearPerfectWith_pollack_shevelev_three {p : ℕ} (hp : (2 ^ p - 1).Prime) :
    IsKNearPerfectWith 1 {2 ^ p - 1} (2 ^ (p - 1) * (2 ^ p - 1) ^ 2) := by
  obtain ⟨hp2, hq2⟩ := mersenne_exp_ge_two_and_ne_two hp
  set q := 2 ^ p - 1
  have hpos : 0 < 2 ^ (p - 1) * q ^ 2 := mul_pos (pow_pos (by decide) _) (pow_pos hp.pos 2)
  rw [isKNearPerfectWith_iff]
  refine ⟨hpos, singleton_subset_iff.mpr (mem_divisors.mpr
    ⟨dvd_mul_of_dvd_right (dvd_pow_self q (by decide)) _, hpos.ne'⟩), card_singleton _, ?_⟩
  rw [sum_singleton, sigma_one_two_pow_mul_odd_prime_pow hp hq2 (p - 1) 2]
  rw [show p - 1 + 1 = p by omega, sum_range_succ, sum_range_succ, sum_range_one, pow_zero,
    pow_one]
  have h2n : 2 * (2 ^ (p - 1) * q ^ 2) = (q + 1) * q ^ 2 := by
    have hqp : q + 1 = 2 * 2 ^ (p - 1) := by
      have hsub : 2 ^ p = 2 * 2 ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
      have h1 : 1 ≤ 2 ^ p := one_le_pow₀ (by decide)
      dsimp [q]
      omega
    rw [hqp]
    ring
  rw [h2n]
  ring

/-- Existential corollary of `isKNearPerfectWith_pollack_shevelev_three`. -/
theorem isKNearPerfect_pollack_shevelev_three {p : ℕ} (hp : (2 ^ p - 1).Prime) :
    IsKNearPerfect 1 (2 ^ (p - 1) * (2 ^ p - 1) ^ 2) :=
  isKNearPerfect_iff.mpr ⟨{2 ^ p - 1}, isKNearPerfectWith_pollack_shevelev_three hp⟩

/-- Concrete witness for Pollack–Shevelev's first family (`k = 1, t = 3`, `n = 20`). -/
theorem isKNearPerfectWith_two_twenty : IsKNearPerfectWith 1 {2} 20 := by
  simpa using isKNearPerfectWith_pollack_shevelev_one (k := 1) (t := 3) (by decide) (by decide)

/-- Concrete witness for Pollack–Shevelev's second family (`p = 2`, `n = 24`). -/
theorem isKNearPerfectWith_twelve_twenty_four : IsKNearPerfectWith 1 {12} 24 := by
  simpa using isKNearPerfectWith_pollack_shevelev_two (p := 2) (by decide)

/-- Concrete witness for Pollack–Shevelev's third family (`p = 2`, `n = 18`). -/
theorem isKNearPerfectWith_three_eighteen : IsKNearPerfectWith 1 {3} 18 := by
  simpa using isKNearPerfectWith_pollack_shevelev_three (p := 2) (by decide)

end PollackShevelev

/-! ### Classification of `2`-Near-Perfect Numbers of the Form `2 ^ k * p` -/

section TwoPowMulPrime

/-- The four explicit rational divisor-form cases classifying `2`-near-perfect numbers of the form
`n = 2 ^ k * p` (`p` prime, `0 < k`) with omitted divisors `d₁` and `d₂` (up to swapping `d₁` and
`d₂`), stated over `ℚ` so subtraction and division are exact. -/
def IsTwoPowPrimeTwoNearPerfectCase (k p d₁ d₂ : ℕ) : Prop :=
  ((p : ℚ) = (2 : ℚ) ^ k - 1 ∧ d₁ = 1 ∧ d₂ = p) ∨
  (∃ a b : ℕ, (p : ℚ) = (2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - (2 : ℚ) ^ b - 1 ∧
    d₁ = 2 ^ a ∧ d₂ = 2 ^ b) ∨
  (∃ a b : ℕ, (p : ℚ) = ((2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - 1) / (1 + (2 : ℚ) ^ b) ∧
    d₁ = 2 ^ a ∧ d₂ = 2 ^ b * p) ∨
  (∃ a b : ℕ, (p : ℚ) = ((2 : ℚ) ^ (k + 1) - 1) / (1 + (2 : ℚ) ^ a + (2 : ℚ) ^ b) ∧
    d₁ = 2 ^ a * p ∧ d₂ = 2 ^ b * p)

theorem isTwoPowPrimeTwoNearPerfectCase_def (k p d₁ d₂ : ℕ) :
    IsTwoPowPrimeTwoNearPerfectCase k p d₁ d₂ =
      (((p : ℚ) = (2 : ℚ) ^ k - 1 ∧ d₁ = 1 ∧ d₂ = p) ∨
      (∃ a b : ℕ, (p : ℚ) = (2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - (2 : ℚ) ^ b - 1 ∧
        d₁ = 2 ^ a ∧ d₂ = 2 ^ b) ∨
      (∃ a b : ℕ, (p : ℚ) = ((2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - 1) / (1 + (2 : ℚ) ^ b) ∧
        d₁ = 2 ^ a ∧ d₂ = 2 ^ b * p) ∨
      (∃ a b : ℕ, (p : ℚ) = ((2 : ℚ) ^ (k + 1) - 1) / (1 + (2 : ℚ) ^ a + (2 : ℚ) ^ b) ∧
        d₁ = 2 ^ a * p ∧ d₂ = 2 ^ b * p)) := rfl

@[simp, grind =] theorem isTwoPowPrimeTwoNearPerfectCase_iff {k p d₁ d₂ : ℕ} :
    IsTwoPowPrimeTwoNearPerfectCase k p d₁ d₂ ↔
      ((p : ℚ) = (2 : ℚ) ^ k - 1 ∧ d₁ = 1 ∧ d₂ = p) ∨
      (∃ a b : ℕ, (p : ℚ) = (2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - (2 : ℚ) ^ b - 1 ∧
        d₁ = 2 ^ a ∧ d₂ = 2 ^ b) ∨
      (∃ a b : ℕ, (p : ℚ) = ((2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - 1) / (1 + (2 : ℚ) ^ b) ∧
        d₁ = 2 ^ a ∧ d₂ = 2 ^ b * p) ∨
      (∃ a b : ℕ, (p : ℚ) = ((2 : ℚ) ^ (k + 1) - 1) / (1 + (2 : ℚ) ^ a + (2 : ℚ) ^ b) ∧
        d₁ = 2 ^ a * p ∧ d₂ = 2 ^ b * p) := Iff.rfl

/-- Cleared-denominator natural-number equivalence for `IsTwoPowPrimeTwoNearPerfectCase`, free of
division and subtraction. -/
theorem isTwoPowPrimeTwoNearPerfectCase_iff_cleared {k p d₁ d₂ : ℕ} :
    IsTwoPowPrimeTwoNearPerfectCase k p d₁ d₂ ↔
      (p + 1 = 2 ^ k ∧ d₁ = 1 ∧ d₂ = p) ∨
      (∃ a b : ℕ, p + 2 ^ a + 2 ^ b + 1 = 2 ^ (k + 1) ∧ d₁ = 2 ^ a ∧ d₂ = 2 ^ b) ∨
      (∃ a b : ℕ, p * (1 + 2 ^ b) + 2 ^ a + 1 = 2 ^ (k + 1) ∧ d₁ = 2 ^ a ∧ d₂ = 2 ^ b * p) ∨
      (∃ a b : ℕ, p * (1 + 2 ^ a + 2 ^ b) + 1 = 2 ^ (k + 1) ∧
        d₁ = 2 ^ a * p ∧ d₂ = 2 ^ b * p) := by
  rw [isTwoPowPrimeTwoNearPerfectCase_iff]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact_mod_cast (show (p : ℚ) + 1 = (2 : ℚ) ^ k by linarith)
    · have hq : (p : ℚ) + 1 = (2 : ℚ) ^ k := by exact_mod_cast h
      linarith
  · refine exists_congr fun a ↦ exists_congr fun b ↦ and_congr_left fun _ ↦
      ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact_mod_cast (show (p : ℚ) + (2 : ℚ) ^ a + (2 : ℚ) ^ b + 1 = (2 : ℚ) ^ (k + 1) by
        linarith)
    · have hq : (p : ℚ) + (2 : ℚ) ^ a + (2 : ℚ) ^ b + 1 = (2 : ℚ) ^ (k + 1) := by
        exact_mod_cast h
      linarith
  · refine exists_congr fun a ↦ exists_congr fun b ↦ and_congr_left fun _ ↦
      ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hpos : (0 : ℚ) < 1 + (2 : ℚ) ^ b := by positivity
      have hm := (eq_div_iff hpos.ne').mp h
      exact_mod_cast (show (p : ℚ) * (1 + (2 : ℚ) ^ b) + (2 : ℚ) ^ a + 1 =
        (2 : ℚ) ^ (k + 1) by linarith)
    · have hpos : (0 : ℚ) < 1 + (2 : ℚ) ^ b := by positivity
      have hq : (p : ℚ) * (1 + (2 : ℚ) ^ b) + (2 : ℚ) ^ a + 1 = (2 : ℚ) ^ (k + 1) := by
        exact_mod_cast h
      exact (eq_div_iff hpos.ne').mpr (by linarith)
  · refine exists_congr fun a ↦ exists_congr fun b ↦ and_congr_left fun _ ↦
      ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hpos : (0 : ℚ) < 1 + (2 : ℚ) ^ a + (2 : ℚ) ^ b := by positivity
      have hm := (eq_div_iff hpos.ne').mp h
      exact_mod_cast (show (p : ℚ) * (1 + (2 : ℚ) ^ a + (2 : ℚ) ^ b) + 1 =
        (2 : ℚ) ^ (k + 1) by linarith)
    · have hpos : (0 : ℚ) < 1 + (2 : ℚ) ^ a + (2 : ℚ) ^ b := by positivity
      have hq : (p : ℚ) * (1 + (2 : ℚ) ^ a + (2 : ℚ) ^ b) + 1 = (2 : ℚ) ^ (k + 1) := by
        exact_mod_cast h
      exact (eq_div_iff hpos.ne').mpr (by linarith)

private lemma two_pow_mul_prime_case_of_le {k' p d₁ d₂ a₁ b₁ a₂ b₂ : ℕ}
    (hb₁ : b₁ ≤ 1) (hb₂ : b₂ ≤ 1) (hble : b₁ ≤ b₂)
    (hd₁ : d₁ = 2 ^ a₁ * p ^ b₁) (hd₂ : d₂ = 2 ^ a₂ * p ^ b₂)
    (heq : p + 1 + d₁ + d₂ = 2 ^ (k' + 1 + 1)) :
    IsTwoPowPrimeTwoNearPerfectCase (k' + 1) p d₁ d₂ := by
  subst hd₁ hd₂
  rw [isTwoPowPrimeTwoNearPerfectCase_iff_cleared]
  interval_cases b₁ <;> interval_cases b₂
  · simp only [pow_zero, mul_one] at heq ⊢
    exact Or.inr (Or.inl ⟨a₁, a₂, by omega, rfl, rfl⟩)
  · simp only [pow_zero, pow_one, mul_one] at heq ⊢
    rcases Nat.eq_zero_or_pos a₂ with rfl | ha₂
    · rw [pow_zero, one_mul] at heq ⊢
      have hk_pow : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := pow_succ'
      have ha₁ : a₁ = 0 := by
        by_contra ha₁_ne
        obtain ⟨a', rfl⟩ : ∃ a', a₁ = a' + 1 := ⟨a₁ - 1, by omega⟩
        have ha_pow : 2 ^ (a' + 1) = 2 * 2 ^ a' := pow_succ'
        omega
      subst ha₁
      exact Or.inl ⟨by omega, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨a₁, a₂, by linear_combination heq, rfl, rfl⟩))
  · simp only [pow_one] at heq ⊢
    exact Or.inr (Or.inr (Or.inr ⟨a₁, a₂, by linear_combination heq, rfl, rfl⟩))

/-- Every `2`-near-perfect number of the form `n = 2 ^ k * p` (`p` prime, `0 < k`) with omitted
divisors `d₁` and `d₂` satisfies one of the four divisor-form cases of
`IsTwoPowPrimeTwoNearPerfectCase` (up to swapping `d₁` and `d₂`). -/
theorem IsTwoNearPerfectWith.two_pow_mul_prime_cases {n d₁ d₂ k p : ℕ}
    (h : IsTwoNearPerfectWith d₁ d₂ n) (hn : n = 2 ^ k * p) (hp : p.Prime) (hk : 0 < k) :
    IsTwoPowPrimeTwoNearPerfectCase k p d₁ d₂ ∨
      IsTwoPowPrimeTwoNearPerfectCase k p d₂ d₁ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h1 : IsTwoNearPerfectWith d₁ d₂ (2 ^ (k' + 1) * p ^ 1) := by simpa [hn] using h
  have hp2 : p ≠ 2 := IsTwoNearPerfect.ne_two_of_two_pow_mul_pow ⟨d₁, d₂, h1⟩
  have hlt : p < 2 ^ (k' + 1 + 1) := h1.prime_lt_two_pow_succ hp hp2
  have heq0 := h1.two_pow_mul_odd_prime_pow_equiv_eq hp hp2
  rw [sum_range_one, pow_zero, mul_one] at heq0
  have heq : p + 1 + d₁ + d₂ = 2 ^ (k' + 1 + 1) := by omega
  obtain ⟨a₁, _, b₁, hb₁, hd₁⟩ := (mem_divisors_two_pow_mul_prime_pow hp).mp h1.left_mem_divisors
  obtain ⟨a₂, _, b₂, hb₂, hd₂⟩ := (mem_divisors_two_pow_mul_prime_pow hp).mp h1.right_mem_divisors
  rcases le_total b₁ b₂ with hble | hble
  · exact Or.inl (two_pow_mul_prime_case_of_le hb₁ hb₂ hble hd₁ hd₂ heq)
  · exact Or.inr (two_pow_mul_prime_case_of_le hb₂ hb₁ hble hd₂ hd₁ (by omega))

/-- Every `2`-near-perfect number of the form `n = 2 ^ k * p` (`p` prime) admits omitted divisors
`d₁, d₂` satisfying `IsTwoPowPrimeTwoNearPerfectCase k p d₁ d₂`. -/
theorem IsTwoNearPerfect.exists_two_pow_mul_prime_case {n k p : ℕ}
    (h : IsTwoNearPerfect n) (hn : n = 2 ^ k * p) (hp : p.Prime) :
    ∃ d₁ d₂ : ℕ, IsTwoNearPerfectWith d₁ d₂ n ∧
      IsTwoPowPrimeTwoNearPerfectCase k p d₁ d₂ := by
  have hk : 0 < k := (show IsTwoNearPerfect (2 ^ k * p ^ 1) by simpa [hn] using h).one_le_two_exp hp
  obtain ⟨d₁, d₂, hd⟩ := isTwoNearPerfect_iff.mp h
  rcases IsTwoNearPerfectWith.two_pow_mul_prime_cases hd hn hp hk with hc | hc
  · exact ⟨d₁, d₂, hd, hc⟩
  · exact ⟨d₂, d₁, hd.symm, hc⟩

/-- Concrete Case 1 witness for `IsTwoPowPrimeTwoNearPerfectCase`: `n = 12 = 2 ^ 2 * 3` with
omitted divisors `d₁ = 1` and `d₂ = 3`. -/
theorem isTwoNearPerfectWith_and_case_one_twelve :
    IsTwoNearPerfectWith 1 3 12 ∧ IsTwoPowPrimeTwoNearPerfectCase 2 3 1 3 := by
  refine ⟨isTwoNearPerfectWith_one_three_twelve, ?_⟩
  rw [isTwoPowPrimeTwoNearPerfectCase_iff_cleared]
  exact Or.inl ⟨by decide, rfl, rfl⟩

/-- Concrete Case 2 witness for `IsTwoPowPrimeTwoNearPerfectCase`: `n = 40 = 2 ^ 3 * 5` with
omitted divisors `d₁ = 2` and `d₂ = 8`. -/
theorem isTwoNearPerfectWith_and_case_two_forty :
    IsTwoNearPerfectWith 2 8 40 ∧ IsTwoPowPrimeTwoNearPerfectCase 3 5 2 8 := by
  have hw : IsTwoNearPerfectWith 2 8 (2 ^ 3 * 5 ^ 1) := by
    rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_equiv_eq (by decide) (by decide)]
    decide
  refine ⟨by simpa using hw, ?_⟩
  rw [isTwoPowPrimeTwoNearPerfectCase_iff_cleared]
  exact Or.inr (Or.inl ⟨1, 3, by decide, by decide, by decide⟩)

/-- Concrete Case 3 witness for `IsTwoPowPrimeTwoNearPerfectCase`: `n = 80 = 2 ^ 4 * 5` with
omitted divisors `d₁ = 16` and `d₂ = 10` (and `n = 48 = 2 ^ 4 * 3` with `d₁ = 4`, `d₂ = 24`). -/
theorem isTwoNearPerfectWith_and_case_three_eighty_and_forty_eight :
    (IsTwoNearPerfectWith 16 10 80 ∧ IsTwoPowPrimeTwoNearPerfectCase 4 5 16 10) ∧
    (IsTwoNearPerfectWith 4 24 48 ∧ IsTwoPowPrimeTwoNearPerfectCase 4 3 4 24) := by
  have hw80 : IsTwoNearPerfectWith 16 10 (2 ^ 4 * 5 ^ 1) := by
    rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_equiv_eq (by decide) (by decide)]
    decide
  have hw48 : IsTwoNearPerfectWith 4 24 (2 ^ 4 * 3 ^ 1) := by
    rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_equiv_eq (by decide) (by decide)]
    decide
  refine ⟨⟨by simpa using hw80, ?_⟩, ⟨by simpa using hw48, ?_⟩⟩
  · rw [isTwoPowPrimeTwoNearPerfectCase_iff_cleared]
    exact Or.inr (Or.inr (Or.inl ⟨4, 1, by decide, by decide, by decide⟩))
  · rw [isTwoPowPrimeTwoNearPerfectCase_iff_cleared]
    exact Or.inr (Or.inr (Or.inl ⟨2, 3, by decide, by decide, by decide⟩))

/-- Concrete Case 4 witness for `IsTwoPowPrimeTwoNearPerfectCase`: `n = 96 = 2 ^ 5 * 3` with
omitted divisors `d₁ = 12` and `d₂ = 48`. -/
theorem isTwoNearPerfectWith_and_case_four_ninety_six :
    IsTwoNearPerfectWith 12 48 96 ∧ IsTwoPowPrimeTwoNearPerfectCase 5 3 12 48 := by
  have hw96 : IsTwoNearPerfectWith 12 48 (2 ^ 5 * 3 ^ 1) := by
    rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_equiv_eq (by decide) (by decide)]
    decide
  refine ⟨by simpa using hw96, ?_⟩
  rw [isTwoPowPrimeTwoNearPerfectCase_iff_cleared]
  exact Or.inr (Or.inr (Or.inr ⟨2, 4, by decide, by decide, by decide⟩))

end TwoPowMulPrime

/-! ### Classification of `2`-Near-Perfect Numbers of the Form `2 ^ k * p ^ 2` -/

section TwoPowMulPrimeSq

private lemma two_pow_ne_between {n c l : ℕ} (hl : 2 ^ l < c) (hu : c < 2 ^ (l + 1))
    (h : 2 ^ n = c) : False := by
  rcases le_or_gt n l with hle | hgt
  · have h1 : 2 ^ n ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hle
    omega
  · have h1 : 2 ^ (l + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hgt
    omega

private lemma prime_sq_case_c_eq_one {k p a b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hp_odd : Odd p) (hak : a ≤ k) (hb : b ≤ 2)
    (heq : 2 ^ (k + 1) * (p + 1) = (p + 1) ^ 2 + 2 ^ a * p ^ b) : False := by
  have hdvd_mul : (p + 1) ∣ 2 ^ a * p ^ b := by
    have hlt : p + 1 < 2 ^ (k + 1) := by nlinarith [pow_pos hp.pos b, pow_pos (by decide : 0 < 2) a]
    obtain ⟨d, hd⟩ : ∃ d, 2 ^ (k + 1) = p + 1 + d := ⟨2 ^ (k + 1) - (p + 1), by omega⟩
    exact ⟨d, by rw [hd] at heq; linear_combination -heq⟩
  have hcop : (p + 1).Coprime (p ^ b) :=
    (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left p)).pow_right b
  obtain ⟨u, hua, hp1⟩ := (Nat.dvd_prime_pow prime_two).mp (hcop.dvd_of_dvd_mul_right hdvd_mul)
  have hu2 : 2 ≤ u := by
    by_contra hu
    interval_cases u <;> omega
  have h2u_pos : 0 < 2 ^ u := pow_pos (by decide) u
  have heq_div : 2 ^ (k + 1) = 2 ^ u + 2 ^ (a - u) * p ^ b := by
    apply Nat.eq_of_mul_eq_mul_right h2u_pos
    rw [add_mul, mul_right_comm (2 ^ (a - u)) (p ^ b) (2 ^ u), ← pow_add 2 (a - u) u,
      Nat.sub_add_cancel hua, ← hp1]
    linear_combination heq
  have hpb_odd : Odd (p ^ b) := hp_odd.pow
  rcases lt_trichotomy (a - u) u with hlt | heq_au | hgt
  · have heq2 : 2 ^ (k + 1 - (a - u)) = 2 ^ (u - (a - u)) + p ^ b := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) (a - u))
      rw [add_mul, ← pow_add 2 (k + 1 - (a - u)), Nat.sub_add_cancel (by omega),
        ← pow_add 2 (u - (a - u)), Nat.sub_add_cancel (by omega), mul_comm (p ^ b)]
      exact heq_div
    obtain ⟨r, hr⟩ := hpb_odd
    rw [show k + 1 - (a - u) = (k + 1 - (a - u) - 1) + 1 by omega, pow_succ',
      show u - (a - u) = (u - (a - u) - 1) + 1 by omega, pow_succ', hr] at heq2
    omega
  · have hku : 3 ≤ k + 1 - u := by omega
    have heq2 : 2 ^ (k + 1 - u) = 1 + p ^ b := by
      apply Nat.eq_of_mul_eq_mul_right h2u_pos
      rw [add_mul, one_mul, ← pow_add 2 (k + 1 - u) u, Nat.sub_add_cancel (by omega),
        mul_comm (p ^ b)]
      rw [heq_au] at heq_div
      exact heq_div
    interval_cases b
    · rw [pow_zero] at heq2
      have h8 : 2 ^ 3 ≤ 2 ^ (k + 1 - u) := Nat.pow_le_pow_right (by decide) hku
      omega
    · rw [pow_one, add_comm 1 p, hp1] at heq2
      have hgt2 : 2 ^ u < 2 ^ (k + 1 - u) :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
      omega
    · obtain ⟨r, rfl⟩ := hp_odd
      obtain ⟨w, hw⟩ : ∃ w, k + 1 - u = w + 3 := ⟨k + 1 - u - 3, by omega⟩
      rw [hw, pow_add] at heq2
      have hsq : 1 + (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 2 := by ring
      omega
  · have heq2 : 2 ^ (k + 1 - u) = 1 + 2 ^ (a - 2 * u) * p ^ b := by
      apply Nat.eq_of_mul_eq_mul_right h2u_pos
      rw [add_mul, one_mul, ← pow_add 2 (k + 1 - u) u, Nat.sub_add_cancel (by omega),
        mul_right_comm (2 ^ (a - 2 * u)) (p ^ b) (2 ^ u), ← pow_add 2 (a - 2 * u) u,
        show a - 2 * u + u = a - u by omega]
      exact heq_div
    rw [show k + 1 - u = (k - u) + 1 by omega, pow_succ',
      show a - 2 * u = (a - 2 * u - 1) + 1 by omega, pow_succ', mul_assoc 2] at heq2
    omega

private lemma prime_sq_case_zero_zero {k p a : ℕ} (hp3 : 3 ≤ p) (hp_odd : Odd p)
    (hk : 1 ≤ k) (hak : a ≤ k) (hplt : p < 2 ^ (k + 1))
    (heq : 2 ^ (k + 1) * (p + 1) = p * (p + 1) + 2 + 2 ^ a) : k = 1 ∧ p = 3 := by
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ (k + 1) = p + t ∧ 1 ≤ t := ⟨2 ^ (k + 1) - p, by omega, by omega⟩
  have hteq : t * (p + 1) = 2 + 2 ^ a := by
    rw [ht.1] at heq
    linear_combination heq
  have hpt : p + t = 2 * 2 ^ k := by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ'
    omega
  have ht_odd : t % 2 = 1 := by
    obtain ⟨r, rfl⟩ := hp_odd
    omega
  have h2a_le : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hak
  have ht_lt : t < 3 := by
    by_contra ht3
    nlinarith
  have ht1 : t = 1 := by omega
  rw [ht1, one_mul] at hteq
  have hk_le : 2 ^ k ≤ 2 := by omega
  have hk_eq : k = 1 := by
    by_contra hkne
    have hk2 : 2 ≤ k := by omega
    have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
    omega
  subst hk_eq
  exact ⟨rfl, by omega⟩

private lemma prime_sq_case_two_zero {k p a : ℕ} (hp_odd : Odd p) (hk : 1 ≤ k) (hak : a ≤ k)
    (heq : 2 ^ (k + 1) * (p + 1) = 2 * p ^ 2 + p + 1 + 2 ^ a) : False := by
  have h2k : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h2a_le : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hak
  have h12a : 1 + 2 ^ a < 2 ^ (k + 1) := by
    rw [pow_succ']
    omega
  have hle_2p : 2 ^ (k + 1) ≤ 2 * p := by nlinarith
  have hdiv4 : 4 ∣ 2 ^ (k + 1) := by
    rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
    exact ⟨2 ^ (k - 1), by ring⟩
  obtain ⟨r, rfl⟩ := hp_odd
  obtain ⟨q, hq⟩ := hdiv4
  have hle_4r : 2 ^ (k + 1) ≤ 4 * r := by omega
  have hmul : 2 ^ (k + 1) * (2 * r + 1 + 1) ≤ 4 * r * (2 * r + 1 + 1) :=
    Nat.mul_le_mul_right _ hle_4r
  nlinarith [Nat.zero_le (2 ^ a)]

private lemma prime_sq_case_zero_one {k p a : ℕ} (hp_odd : Odd p) (ha1 : 1 ≤ a) (hak : a ≤ k)
    (heq : 2 ^ (k + 1) * (p + 1) = p ^ 2 + (2 ^ a + 1) * p + 2) : False := by
  rcases eq_or_lt_of_le ha1 with rfl | ha2
  · have hcancel : 2 ^ (k + 1) = p + 2 :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p + 1) (by linear_combination heq)
    obtain ⟨r, rfl⟩ := hp_odd
    rw [pow_succ'] at hcancel
    omega
  · have h2a4 : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha2
    obtain ⟨d, hd, hd2⟩ : ∃ d, 2 ^ a = d + 2 ∧ 2 ≤ d := ⟨2 ^ a - 2, by omega, by omega⟩
    have hid : 2 ^ (k + 1) * (p + 1) + d = (p + 1) * (p + d + 2) := by
      rw [hd] at heq
      linear_combination heq
    have hlt1 : 2 ^ (k + 1) < p + d + 2 := by nlinarith
    obtain ⟨q, hq⟩ : ∃ q, p + d + 2 = 2 ^ (k + 1) + q := ⟨p + d + 2 - 2 ^ (k + 1), by omega⟩
    have hdvd : (p + 1) ∣ d := ⟨q, by rw [hq] at hid; linear_combination hid⟩
    have hp_le : p + 1 ≤ d := Nat.le_of_dvd (by omega) hdvd
    have hle2 : 2 ^ (a + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := pow_succ'
    omega

private lemma prime_sq_case_two_one {k p a : ℕ} (hp3 : 3 ≤ p) (hp_odd : Odd p)
    (ha1 : 1 ≤ a) (hak : a ≤ k)
    (heq : 2 ^ (k + 1) * (p + 1) = 2 * p ^ 2 + (2 ^ a + 1) * p + 1) : k = 3 ∧ p = 5 := by
  rcases eq_or_lt_of_le ha1 with rfl | ha2
  · exfalso
    have hcancel : 2 ^ (k + 1) = 2 * p + 1 :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p + 1) (by linear_combination heq)
    rw [pow_succ'] at hcancel
    omega
  · have h2a4 : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha2
    obtain ⟨d, hd, hd2⟩ : ∃ d, 2 ^ a = d + 2 ∧ 2 ≤ d := ⟨2 ^ a - 2, by omega, by omega⟩
    have hid : 2 ^ (k + 1) * (p + 1) + d = (p + 1) * (2 * p + d + 1) := by
      rw [hd] at heq
      linear_combination heq
    have hlt1 : 2 ^ (k + 1) < 2 * p + d + 1 := by nlinarith
    obtain ⟨q, hq⟩ : ∃ q, 2 * p + d + 1 = 2 ^ (k + 1) + q :=
      ⟨2 * p + d + 1 - 2 ^ (k + 1), by omega⟩
    have hdvd : (p + 1) ∣ d := ⟨q, by rw [hq] at hid; linear_combination hid⟩
    have hp_le : p + 1 ≤ d := Nat.le_of_dvd (by omega) hdvd
    have hpow4 : 2 ^ (a + 2) = 4 * 2 ^ a := by rw [pow_add]; ring
    have hlt2 : 2 ^ (k + 1) < 2 ^ (a + 2) := by omega
    have hka_lt : k + 1 < a + 2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
    have hka : k = a := by omega
    subst hka
    have heq_k : 2 ^ k * (p + 2) = 2 * p ^ 2 + p + 1 := by
      rw [pow_succ'] at heq
      nlinarith
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 3 := ⟨p - 3, by omega⟩
    have hid7 : (p' + 5) * (2 * p' + 3) + 7 = 2 * (p' + 3) ^ 2 + (p' + 3) + 1 := by ring
    have hgt : 2 * p' + 3 < 2 ^ k := by nlinarith
    obtain ⟨s, hs⟩ : ∃ s, 2 ^ k = 2 * p' + 3 + s := ⟨2 ^ k - (2 * p' + 3), by omega⟩
    have hdvd7 : (p' + 5) ∣ 7 := ⟨s, by rw [hs] at heq_k; linear_combination hid7 - heq_k⟩
    have hp'_le : p' ≤ 2 := by
      have h7 := Nat.le_of_dvd (by decide) hdvd7
      omega
    have hp'2 : p' = 2 := by
      interval_cases p'
      · exact absurd hdvd7 (by decide)
      · exact absurd hdvd7 (by decide)
      · rfl
    subst hp'2
    have h2k8 : 2 ^ k = 8 := by omega
    have hk3 : k = 3 := by
      rcases lt_trichotomy k 3 with hlt | rfl | hgt
      · have hk2 : k = 2 := by omega
        subst hk2
        omega
      · rfl
      · have h16 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hgt
        omega
    exact ⟨hk3, rfl⟩

private lemma mod_four_two_pow_add_two_of_ge_three {a m p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (ha3 : 3 ≤ a) (hm : (p + 1) * m = 2 ^ a + 2) :
    5 ≤ p ∧ Odd m ∧ 8 ≤ 2 ^ a := by
  have h8 : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha3
  have hmod4 : (2 ^ a + 2) % 4 = 2 := by
    rw [show a = (a - 2) + 2 by omega, pow_add]
    omega
  obtain ⟨r, rfl⟩ := hp_odd
  have hm_odd : Odd m := by
    rw [odd_iff]
    by_contra hm_even
    obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s := ⟨m / 2, by omega⟩
    have heq4 : (2 * r + 1 + 1) * (2 * s) = 4 * ((r + 1) * s) := by ring
    omega
  have hp_ne1 : r ≠ 0 := by
    rintro rfl
    exact absurd hp (by decide)
  have hp_ne3 : r ≠ 1 := by
    rintro rfl
    omega
  exact ⟨by omega, hm_odd, h8⟩

private lemma prime_sq_case_zero_two {k p a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hp_odd : Odd p) (ha1 : 1 ≤ a) (hak : a ≤ k)
    (heq : 2 ^ (k + 1) * (p + 1) = p ^ 2 + p + 2 + 2 ^ a * p ^ 2) : k = 2 ∧ p = 3 := by
  obtain ⟨u, rfl⟩ : ∃ u, k = a + u := ⟨k - a, by omega⟩
  have hpow_au : 2 ^ (a + u + 1) = 2 ^ a * (2 * 2 ^ u) := by
    rw [pow_succ', pow_add]
    ring
  have hdvd_2a : 2 ^ a ∣ p ^ 2 + p + 2 := by
    have hle_sq : p ^ 2 ≤ 2 * 2 ^ u * (p + 1) := by
      nlinarith [pow_pos (by decide : 0 < 2) a, hpow_au]
    obtain ⟨q, hq⟩ : ∃ q, 2 * 2 ^ u * (p + 1) = p ^ 2 + q :=
      ⟨2 * 2 ^ u * (p + 1) - p ^ 2, by omega⟩
    exact ⟨q, by linear_combination -heq + (p + 1) * hpow_au + 2 ^ a * hq⟩
  have hdvd_p1 : (p + 1) ∣ 2 ^ a + 2 := by
    obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have hid_p : (p + 1) * (p + 2 ^ a * p') + (2 ^ a + 2) = p ^ 2 + p + 2 + 2 ^ a * p ^ 2 := by
      rw [hp']
      ring
    have hlt : p + 2 ^ a * p' < 2 ^ (a + u + 1) := by nlinarith [Nat.zero_le (2 ^ a)]
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (a + u + 1) = p + 2 ^ a * p' + m :=
      ⟨2 ^ (a + u + 1) - (p + 2 ^ a * p'), by omega⟩
    exact ⟨m, by rw [hm] at heq; linear_combination hid_p - heq⟩
  obtain ⟨m, hm⟩ := id hdvd_p1
  have hm_symm : (p + 1) * m = 2 ^ a + 2 := hm.symm
  rcases eq_or_lt_of_le ha1 with rfl | ha2
  · have hp_le : p + 1 ≤ 4 := Nat.le_of_dvd (by decide) hdvd_p1
    have hp_eq : p = 3 := by omega
    subst hp_eq
    have h2k : 2 ^ (1 + u + 1) = 8 := by omega
    have hu1 : u = 1 := by
      rcases lt_trichotomy u 1 with hlt | rfl | hgt
      · interval_cases u; omega
      · rfl
      · have h16 : 2 ^ 4 ≤ 2 ^ (1 + u + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    subst hu1
    exact ⟨rfl, rfl⟩
  · rcases eq_or_lt_of_le (show 2 ≤ a from ha2) with rfl | ha3
    · exfalso
      have hp_le : p + 1 ≤ 6 := Nat.le_of_dvd (by decide) hdvd_p1
      obtain ⟨r, rfl⟩ := hp_odd
      have hr : r = 1 ∨ r = 2 := by omega
      rcases hr with rfl | rfl
      · exact absurd hdvd_p1 (by decide)
      · exact two_pow_ne_between (l := 4) (by decide) (by decide)
          (show 2 ^ (2 + u + 1) = 22 by omega)
    · exfalso
      obtain ⟨hp5, hm_odd, h8⟩ := mod_four_two_pow_add_two_of_ge_three hp hp_odd ha3 hm_symm
      have hdvd_lin : 2 ^ a ∣ 2 * (p + m) := by
        obtain ⟨q, hq⟩ := hdvd_2a
        have hid_m : m * (p ^ 2 + p + 2) = p * 2 ^ a + 2 * (p + m) := by
          linear_combination p * hm_symm
        have hp_le_mq : p ≤ m * q := by nlinarith
        obtain ⟨d, hd⟩ : ∃ d, m * q = p + d := ⟨m * q - p, by omega⟩
        exact ⟨d, by linear_combination -hid_m + m * hq + 2 ^ a * hd⟩
      rcases lt_trichotomy m 3 with hm1 | rfl | hm4
      · obtain ⟨t, rfl⟩ := hm_odd
        have ht0 : t = 0 := by omega
        subst ht0
        have hp_eq : p = 2 ^ a + 1 := by omega
        subst hp_eq
        obtain ⟨c, hc⟩ := hdvd_lin
        rcases le_or_gt c 2 with hc2 | hc3 <;> nlinarith
      · have hle : 2 ^ a ≤ 2 * (p + 3) := Nat.le_of_dvd (by omega) hdvd_lin
        have hp_eq5 : p = 5 := by omega
        subst hp_eq5
        have h2a16 : 2 ^ a = 16 := by omega
        rw [h2a16] at heq
        exact two_pow_ne_between (l := 6) (by decide) (by decide)
          (show 2 ^ (a + u + 1) = 72 by omega)
      · obtain ⟨t, rfl⟩ := hm_odd
        have ht2 : 2 ≤ t := by omega
        have hle : 2 ^ a ≤ 2 * (p + (2 * t + 1)) := Nat.le_of_dvd (by omega) hdvd_lin
        nlinarith

private lemma prime_sq_case_two_two {k p a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hp_odd : Odd p) (ha1 : 1 ≤ a) (hak : a ≤ k)
    (heq : 2 ^ (k + 1) * (p + 1) = 2 * p ^ 2 + p + 1 + 2 ^ a * p ^ 2) : False := by
  obtain ⟨u, rfl⟩ : ∃ u, k = a + u := ⟨k - a, by omega⟩
  have hpow_au : 2 ^ (a + u + 1) = 2 ^ a * (2 * 2 ^ u) := by
    rw [pow_succ', pow_add]
    ring
  have hdvd_2a : 2 ^ a ∣ 2 * p ^ 2 + p + 1 := by
    have hle_sq : p ^ 2 ≤ 2 * 2 ^ u * (p + 1) := by
      nlinarith [pow_pos (by decide : 0 < 2) a, hpow_au]
    obtain ⟨q, hq⟩ : ∃ q, 2 * 2 ^ u * (p + 1) = p ^ 2 + q :=
      ⟨2 * 2 ^ u * (p + 1) - p ^ 2, by omega⟩
    exact ⟨q, by linear_combination -heq + (p + 1) * hpow_au + 2 ^ a * hq⟩
  have hdvd_p1 : (p + 1) ∣ 2 ^ a + 2 := by
    obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have hid_p : (p + 1) * (2 * p' + 1 + 2 ^ a * p') + (2 ^ a + 2) =
        2 * p ^ 2 + p + 1 + 2 ^ a * p ^ 2 := by
      rw [hp']
      ring
    have hlt : 2 * p' + 1 + 2 ^ a * p' < 2 ^ (a + u + 1) := by nlinarith [Nat.zero_le (2 ^ a)]
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (a + u + 1) = 2 * p' + 1 + 2 ^ a * p' + m :=
      ⟨2 ^ (a + u + 1) - (2 * p' + 1 + 2 ^ a * p'), by omega⟩
    exact ⟨m, by rw [hm] at heq; linear_combination hid_p - heq⟩
  obtain ⟨m, hm⟩ := id hdvd_p1
  have hm_symm : (p + 1) * m = 2 ^ a + 2 := hm.symm
  rcases eq_or_lt_of_le ha1 with rfl | ha2
  · have hp_le : p + 1 ≤ 4 := Nat.le_of_dvd (by decide) hdvd_p1
    have hp_eq : p = 3 := by omega
    subst hp_eq
    exact two_pow_ne_between (l := 3) (by decide) (by decide)
      (show 2 ^ (1 + u + 1) = 10 by omega)
  · rcases eq_or_lt_of_le (show 2 ≤ a from ha2) with rfl | ha3
    · have hp_le : p + 1 ≤ 6 := Nat.le_of_dvd (by decide) hdvd_p1
      obtain ⟨r, rfl⟩ := hp_odd
      have hr : r = 1 ∨ r = 2 := by omega
      rcases hr with rfl | rfl
      · exact absurd hdvd_p1 (by decide)
      · exact two_pow_ne_between (l := 4) (by decide) (by decide)
          (show 2 ^ (2 + u + 1) = 26 by omega)
    · obtain ⟨hp5, hm_odd, h8⟩ := mod_four_two_pow_add_two_of_ge_three hp hp_odd ha3 hm_symm
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      have hdvd_lin : 2 ^ a ∣ 2 * (2 * p' + 1 + m) := by
        obtain ⟨q, hq⟩ := hdvd_2a
        have hid_m : m * (2 * (p' + 1) ^ 2 + (p' + 1) + 1) =
            (2 * p' + 1) * 2 ^ a + 2 * (2 * p' + 1 + m) := by
          linear_combination (2 * p' + 1) * hm_symm
        have hp_le_mq : 2 * p' + 1 ≤ m * q := by nlinarith
        obtain ⟨d, hd⟩ : ∃ d, m * q = 2 * p' + 1 + d := ⟨m * q - (2 * p' + 1), by omega⟩
        exact ⟨d, by linear_combination -hid_m + m * hq + 2 ^ a * hd⟩
      obtain ⟨t, rfl⟩ := hm_odd
      rcases eq_or_lt_of_le (Nat.zero_le t) with ht0 | ht1
      · subst ht0
        have hp'_eq : p' = 2 ^ a := by omega
        subst hp'_eq
        obtain ⟨c, hc⟩ := hdvd_lin
        rcases le_or_gt c 4 with hc4 | hc5 <;> nlinarith
      · rcases eq_or_lt_of_le (show 1 ≤ t by omega) with rfl | ht2
        · have h2a_eq : 2 ^ a = 3 * p' + 4 := by omega
          rw [h2a_eq] at hdvd_lin
          obtain ⟨c, hc⟩ := hdvd_lin
          rcases c with _ | _ | c
          · omega
          · omega
          · nlinarith
        · rcases eq_or_lt_of_le (show 2 ≤ t by omega) with rfl | ht3
          · have hle : 2 ^ a ≤ 2 * (2 * p' + 1 + 5) := Nat.le_of_dvd (by omega) hdvd_lin
            have hp'_eq4 : p' = 4 := by omega
            subst hp'_eq4
            exact two_pow_ne_between (l := 4) (by decide) (by decide) (show 2 ^ a = 28 by omega)
          · have hle : 2 ^ a ≤ 2 * (2 * p' + 1 + (2 * t + 1)) := Nat.le_of_dvd (by omega) hdvd_lin
            nlinarith

private lemma two_pow_mul_prime_sq_mem_of_odd_even {d₁ d₂ k p : ℕ}
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2)) (hp : p.Prime) (hp2 : p ≠ 2)
    (hodd₁ : Odd d₁) (heven₂ : Even d₂) :
    2 ^ k * p ^ 2 ∈ ({18, 36, 200} : Finset ℕ) := by
  have hk : 1 ≤ k := h.one_le_two_exp hp
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hplt : p < 2 ^ (k + 1) := h.prime_lt_two_pow_succ hp hp2
  obtain ⟨a₁, _, c, hc, hd₁⟩ := (mem_divisors_two_pow_mul_prime_pow hp).mp h.left_mem_divisors
  obtain ⟨a, hak, b, hb, hd₂⟩ := (mem_divisors_two_pow_mul_prime_pow hp).mp h.right_mem_divisors
  have ha₁ : a₁ = 0 := by
    by_contra ha₁_ne
    have he1 : Even d₁ := by
      rw [hd₁, show a₁ = (a₁ - 1) + 1 by omega, pow_succ']
      exact ⟨2 ^ (a₁ - 1) * p ^ c, by ring⟩
    exact Nat.not_even_iff_odd.mpr hodd₁ he1
  subst ha₁
  rw [pow_zero, one_mul] at hd₁
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have ha_eq : a = 0 := by omega
    rw [ha_eq, pow_zero, one_mul] at hd₂
    exact Nat.not_even_iff_odd.mpr (hd₂ ▸ hp_odd.pow) heven₂
  have heq0 := h.two_pow_mul_odd_prime_pow_equiv_eq hp hp2
  rw [sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm 1 p, hd₁, hd₂] at heq0
  have heq_master : 2 ^ (k + 1) * (p + 1) = p * (p + 1) + 1 + p ^ c + 2 ^ a * p ^ b := by
    zify [hplt.le] at heq0
    zify
    linarith
  interval_cases c
  · interval_cases b
    · obtain ⟨rfl, rfl⟩ := prime_sq_case_zero_zero hp3 hp_odd hk hak hplt
        (by linear_combination heq_master)
      decide
    · exact False.elim (prime_sq_case_zero_one hp_odd ha1 hak
        (by linear_combination heq_master))
    · obtain ⟨rfl, rfl⟩ := prime_sq_case_zero_two hp hp3 hp_odd ha1 hak
        (by linear_combination heq_master)
      decide
  · exact False.elim (prime_sq_case_c_eq_one hp hp3 hp_odd hak hb
      (by linear_combination heq_master))
  · interval_cases b
    · exact False.elim (prime_sq_case_two_zero hp_odd hk hak
        (by linear_combination heq_master))
    · obtain ⟨rfl, rfl⟩ := prime_sq_case_two_one hp3 hp_odd ha1 hak
        (by linear_combination heq_master)
      decide
    · exact False.elim (prime_sq_case_two_two hp hp3 hp_odd ha1 hak
        (by linear_combination heq_master))

/-- Every `2`-near-perfect number of the form `n = 2 ^ k * p ^ 2` with `p` prime belongs to
`{18, 36, 200}`. -/
theorem IsTwoNearPerfectWith.two_pow_mul_prime_sq_mem {n d₁ d₂ k p : ℕ}
    (h : IsTwoNearPerfectWith d₁ d₂ n) (hn : n = 2 ^ k * p ^ 2) (hp : p.Prime) :
    n ∈ ({18, 36, 200} : Finset ℕ) := by
  subst hn
  have hp2 : p ≠ 2 := IsTwoNearPerfect.ne_two_of_two_pow_mul_pow ⟨d₁, d₂, h⟩
  by_cases he₁ : Even d₁
  · have ho₂ : Odd d₂ := (h.even_iff_odd_of_even hp hp2 even_two).mp he₁
    exact two_pow_mul_prime_sq_mem_of_odd_even h.symm hp hp2 ho₂ he₁
  · have ho₁ : Odd d₁ := Nat.not_even_iff_odd.mp he₁
    have he₂ : Even d₂ := (h.symm.even_iff_odd_of_even hp hp2 even_two).mpr ho₁
    exact two_pow_mul_prime_sq_mem_of_odd_even h hp hp2 ho₁ he₂

/-- Every `2`-near-perfect number of the form `n = 2 ^ k * p ^ 2` with `p` prime belongs to
`{18, 36, 200}`. -/
theorem IsTwoNearPerfect.two_pow_mul_prime_sq_mem {n k p : ℕ}
    (h : IsTwoNearPerfect n) (hn : n = 2 ^ k * p ^ 2) (hp : p.Prime) :
    n ∈ ({18, 36, 200} : Finset ℕ) := by
  obtain ⟨d₁, d₂, hd⟩ := isTwoNearPerfect_iff.mp h
  exact IsTwoNearPerfectWith.two_pow_mul_prime_sq_mem hd hn hp

/-- `18 = 2 ^ 1 * 3 ^ 2` is `2`-near-perfect with omitted divisors `1` and `2`. -/
theorem isTwoNearPerfectWith_one_two_eighteen : IsTwoNearPerfectWith 1 2 18 := by
  have hw : IsTwoNearPerfectWith 1 2 (2 ^ 1 * 3 ^ 2) := by
    rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_equiv_eq (by decide) (by decide)]
    decide
  simpa using hw

/-- `36 = 2 ^ 2 * 3 ^ 2` is `2`-near-perfect with omitted divisors `1` and `18`. -/
theorem isTwoNearPerfectWith_one_eighteen_thirty_six : IsTwoNearPerfectWith 1 18 36 := by
  have hw : IsTwoNearPerfectWith 1 18 (2 ^ 2 * 3 ^ 2) := by
    rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_equiv_eq (by decide) (by decide)]
    decide
  simpa using hw

/-- `200 = 2 ^ 3 * 5 ^ 2` is `2`-near-perfect with omitted divisors `25` and `40`. -/
theorem isTwoNearPerfectWith_twenty_five_forty_two_hundred : IsTwoNearPerfectWith 25 40 200 := by
  have hw : IsTwoNearPerfectWith 25 40 (2 ^ 3 * 5 ^ 2) := by
    rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_equiv_eq (by decide) (by decide)]
    decide
  simpa using hw

/-- For any prime `p` and exponent `k`, `2 ^ k * p ^ 2` is `2`-near-perfect if and only if
`2 ^ k * p ^ 2 ∈ {18, 36, 200}`. -/
theorem isTwoNearPerfect_two_pow_mul_prime_sq_iff {k p : ℕ} (hp : p.Prime) :
    IsTwoNearPerfect (2 ^ k * p ^ 2) ↔ 2 ^ k * p ^ 2 ∈ ({18, 36, 200} : Finset ℕ) := by
  refine ⟨fun h ↦ IsTwoNearPerfect.two_pow_mul_prime_sq_mem h rfl hp, fun hmem ↦ ?_⟩
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h18 | h36 | h200
  · rw [h18]
    exact isTwoNearPerfect_iff.mpr ⟨1, 2, isTwoNearPerfectWith_one_two_eighteen⟩
  · rw [h36]
    exact isTwoNearPerfect_iff.mpr ⟨1, 18, isTwoNearPerfectWith_one_eighteen_thirty_six⟩
  · rw [h200]
    exact isTwoNearPerfect_iff.mpr ⟨25, 40, isTwoNearPerfectWith_twenty_five_forty_two_hundred⟩

end TwoPowMulPrimeSq

end Papers.arxiv_2505_08160
