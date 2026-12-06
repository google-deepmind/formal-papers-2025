module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie and Wouter van Doorn,
"Resolution of two conjectures by Erdős and Hall concerning separable numbers",
arXiv:2510.19727 (v1), https://arxiv.org/abs/2510.19727.
Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Squarefree
public import Papers.arxiv_2510_19727.Defs

import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.PrimeCounting

/-!
# Interlocking Pairs Multiplying to the Product of the First $k$ Primes

This module formalizes the resolution of the second conjecture of Erdős and Hall (1978) by Cambie
and van Doorn (`arXiv:2510.19727v1`): there are only finitely many interlocking pairs $(m, n)$
whose product $m n$ equals the product $P_k$ of the first $k$ primes, and in fact $k \le 8$ for
every such pair.

Specifically, we define $P_k$ (`firstPrimesProd`) and prove:
1. Basic multiplicative and divisor-count properties of $P_k$, including positivity,
   squarefreeness, characterization of its prime divisors, and $\tau(P_k) = 2^k$.
2. The odd-$k$ obstruction: whenever $k$ is odd and $m n = P_k$, one has
   $|\tau(m) - \tau(n)| \ge 2^{(k - 1)/2}$, so $(m, n)$ cannot interlock for any odd $k > 1$.
3. The main upper bound $k \le 8$ whenever $(m, n)$ interlocks and $m n = P_k$, proved by tracking
   the forced alternation of the first nine primes $\{2, 3, 5, 7, 11, 13, 17, 19, 23\}$ between $m$
   and $n$ until divisors $23$ and $26$ of the same factor leave only the non-squarefree candidates
   $24$ and $25$ in $(23, 26)$.
4. Finiteness of the set of all interlocking pairs $(m, n)$ whose product equals $P_k$ for some
   $k \in \mathbb{N}$, together with explicit interlocking realizations for every even $k \le 8$.

## Main declarations

* `Papers.arxiv_2510_19727.firstPrimesProd`: product $P_k = \prod_{i=0}^{k-1} p_i$ of the first
  $k$ primes, with API lemmas `Papers.arxiv_2510_19727.firstPrimesProd_def`,
  `Papers.arxiv_2510_19727.firstPrimesProd_zero`,
  `Papers.arxiv_2510_19727.firstPrimesProd_succ`,
  `Papers.arxiv_2510_19727.firstPrimesProd_pos`,
  `Papers.arxiv_2510_19727.squarefree_firstPrimesProd`,
  `Papers.arxiv_2510_19727.prime_dvd_firstPrimesProd_iff`, and
  `Papers.arxiv_2510_19727.card_divisors_firstPrimesProd`.
* `Papers.arxiv_2510_19727.two_pow_le_abs_card_divisors_sub_of_mul_eq_firstPrimesProd_odd`,
  `Papers.arxiv_2510_19727.not_areInterlocking_of_mul_eq_firstPrimesProd_odd`: divisor-count gap
  lower bound and non-interlocking for odd $k > 1$.
* `Papers.arxiv_2510_19727.le_eight_of_areInterlocking_of_mul_eq_firstPrimesProd`: $k \le 8$ for
  every interlocking pair $(m, n)$ with $m n = P_k$.
* `Papers.arxiv_2510_19727.finite_interlocking_mul_eq_firstPrimesProd`: finiteness of the set of
  interlocking pairs multiplying to $P_k$ for some $k$.
* `Papers.arxiv_2510_19727.exists_areInterlocking_mul_eq_firstPrimesProd_of_even_le_eight`:
  existence of an interlocking pair $(m, n)$ with $m n = P_k$ for every even $k \le 8$.

## Source correspondence

* Abstract (`arXiv:2510.19727v1`, line 73) and Section 1 (`\label{sec:intro}`, line 85):
  `finite_interlocking_mul_eq_firstPrimesProd`.
* Section 2 (`\label{sec:results}`, line 221): `firstPrimesProd`,
  `two_pow_le_abs_card_divisors_sub_of_mul_eq_firstPrimesProd_odd`,
  `not_areInterlocking_of_mul_eq_firstPrimesProd_odd`.
* Section 2, Theorem 9 (`\label{thm:onlyfewproducts}`, lines 223–229):
  `le_eight_of_areInterlocking_of_mul_eq_firstPrimesProd`.
* Section 2, concluding remark (`arXiv:2510.19727v1`, lines 231–232):
  `exists_areInterlocking_mul_eq_firstPrimesProd_of_even_le_eight`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_19727

/-! ### 1. Product of the First $k$ Primes -/

/-- The product $P_k = \prod_{i=0}^{k-1} p_i$ of the first $k$ rational primes. -/
@[expose] noncomputable def firstPrimesProd (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

lemma firstPrimesProd_def (k : ℕ) :
    firstPrimesProd k = ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i :=
  rfl

@[simp, grind =]
lemma firstPrimesProd_zero : firstPrimesProd 0 = 1 := by
  simp [firstPrimesProd_def]

/-- Step recurrence $P_{k + 1} = P_k \cdot p_k$ for the product of the first $k + 1$ primes. -/
theorem firstPrimesProd_succ (k : ℕ) :
    firstPrimesProd (k + 1) = firstPrimesProd k * Nat.nth Nat.Prime k := by
  rw [firstPrimesProd_def, firstPrimesProd_def, Finset.prod_range_succ]

/-- For every $k \in \mathbb{N}$, the product $P_k$ of the first $k$ primes is positive. -/
theorem firstPrimesProd_pos (k : ℕ) : 0 < firstPrimesProd k := by
  rw [firstPrimesProd_def]
  exact Finset.prod_pos fun i _ ↦ (Nat.prime_nth_prime i).pos

/-- A prime $p$ divides $P_k$ if and only if $p$ is one of the first $k$ primes. -/
@[simp, grind =]
theorem prime_dvd_firstPrimesProd_iff {p k : ℕ} (hp : p.Prime) :
    p ∣ firstPrimesProd k ↔ ∃ i < k, p = Nat.nth Nat.Prime i := by
  induction k with
  | zero =>
    simp [hp.ne_one]
  | succ m ih =>
    rw [firstPrimesProd_succ, hp.dvd_mul, ih,
      Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime m)]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, rfl⟩
      · exact Or.inr rfl

private lemma coprime_firstPrimesProd_nth_prime (k : ℕ) :
    (firstPrimesProd k).Coprime (Nat.nth Nat.Prime k) := by
  rw [Nat.coprime_comm, (Nat.prime_nth_prime k).coprime_iff_not_dvd,
    prime_dvd_firstPrimesProd_iff (Nat.prime_nth_prime k)]
  rintro ⟨i, hi, heq⟩
  have hik : k = i := Nat.nth_injective Nat.infinite_setOfPred_prime heq
  omega

/-- For every $k \in \mathbb{N}$, the product $P_k$ of the first $k$ primes is squarefree. -/
theorem squarefree_firstPrimesProd (k : ℕ) : Squarefree (firstPrimesProd k) := by
  induction k with
  | zero =>
    rw [firstPrimesProd_zero]
    exact squarefree_one
  | succ m ih =>
    rw [firstPrimesProd_succ]
    exact (Nat.squarefree_mul (coprime_firstPrimesProd_nth_prime m)).mpr
      ⟨ih, (Nat.prime_nth_prime m).squarefree⟩

/-- The product $P_k$ of the first $k$ primes has exactly $2^k$ positive divisors. -/
@[simp, grind =]
theorem card_divisors_firstPrimesProd (k : ℕ) :
    (firstPrimesProd k).divisors.card = 2 ^ k := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    rw [firstPrimesProd_succ, (coprime_firstPrimesProd_nth_prime m).card_divisors_mul, ih,
      (Nat.prime_nth_prime m).divisors, Finset.card_pair (Nat.prime_nth_prime m).one_lt.ne,
      pow_succ]

/-! ### 2. Odd-$k$ Divisor-Count Obstruction -/

/-- Whenever $k$ is odd and $m n = P_k$, the divisor counts of $m$ and $n$ differ by at least
$2^{(k - 1) / 2}$. -/
theorem two_pow_le_abs_card_divisors_sub_of_mul_eq_firstPrimesProd_odd {m n k : ℕ}
    (hodd : Odd k) (hprod : m * n = firstPrimesProd k) :
    (2 ^ ((k - 1) / 2) : ℤ) ≤ |(m.divisors.card : ℤ) - (n.divisors.card : ℤ)| := by
  have hsq : Squarefree (m * n) := hprod ▸ squarefree_firstPrimesProd k
  have hcop : m.Coprime n := Nat.coprime_of_squarefree_mul hsq
  have hmul_card : m.divisors.card * n.divisors.card = 2 ^ k := by
    rw [← hcop.card_divisors_mul, hprod, card_divisors_firstPrimesProd]
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨n.divisors.card, hmul_card.symm⟩
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ⟨m.divisors.card, ((mul_comm n.divisors.card m.divisors.card).trans hmul_card).symm⟩
  have hab : a + b = k := by
    apply Nat.pow_right_injective (by decide : 1 < 2)
    dsimp only
    rw [pow_add, ← ha, ← hb, hmul_card]
  obtain ⟨r, rfl⟩ := hodd
  have hr_eq : (2 * r + 1 - 1) / 2 = r := by omega
  rw [hr_eq, ha, hb]
  by_cases har : a ≤ r
  · have hrb : r + 1 ≤ b := by omega
    have hpow_a : 2 ^ a ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) har
    have hpow_b : 2 * 2 ^ r ≤ 2 ^ b := by
      calc 2 * 2 ^ r = 2 ^ (r + 1) := by ring
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hrb
    have hZ : (2 ^ r : ℤ) ≤ (2 ^ b : ℤ) - (2 ^ a : ℤ) := by
      have h1 : (2 ^ a : ℤ) ≤ (2 ^ r : ℤ) := by exact_mod_cast hpow_a
      have h2 : 2 * (2 ^ r : ℤ) ≤ (2 ^ b : ℤ) := by exact_mod_cast hpow_b
      omega
    rw [← abs_neg, neg_sub]
    exact hZ.trans (le_abs_self _)
  · have hbr : b ≤ r := by omega
    have hra : r + 1 ≤ a := by omega
    have hpow_b : 2 ^ b ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hbr
    have hpow_a : 2 * 2 ^ r ≤ 2 ^ a := by
      calc 2 * 2 ^ r = 2 ^ (r + 1) := by ring
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hra
    have hZ : (2 ^ r : ℤ) ≤ (2 ^ a : ℤ) - (2 ^ b : ℤ) := by
      have h1 : (2 ^ b : ℤ) ≤ (2 ^ r : ℤ) := by exact_mod_cast hpow_b
      have h2 : 2 * (2 ^ r : ℤ) ≤ (2 ^ a : ℤ) := by exact_mod_cast hpow_a
      omega
    exact hZ.trans (le_abs_self _)

private lemma one_lt_left_of_areInterlocking_mul_firstPrimesProd {m n k : ℕ}
    (hk : 2 ≤ k) (h : AreInterlocking m n) (hprod : m * n = firstPrimesProd k) :
    1 < m := by
  have hm_pos : 0 < m := h.pos_left
  by_contra hm_le
  have hm1 : m = 1 := by omega
  subst hm1
  rw [one_mul] at hprod
  have h2n : 2 ∣ n := by
    rw [hprod, prime_dvd_firstPrimesProd_iff Nat.prime_two]
    exact ⟨0, by omega, Nat.nth_prime_zero_eq_two.symm⟩
  have h3n : 3 ∣ n := by
    rw [hprod, prime_dvd_firstPrimesProd_iff Nat.prime_three]
    exact ⟨1, by omega, Nat.nth_prime_one_eq_three.symm⟩
  obtain ⟨d, _, hd2, hd3⟩ := h.exists_dvd_left h2n h3n (by decide) (by decide)
  omega

/-- For any odd integer $k > 1$, no interlocking pair $(m, n)$ satisfies $m n = P_k$. -/
theorem not_areInterlocking_of_mul_eq_firstPrimesProd_odd {m n k : ℕ}
    (hk : 1 < k) (hodd : Odd k) (hprod : m * n = firstPrimesProd k) :
    ¬ AreInterlocking m n := by
  intro h
  have hk3 : 3 ≤ k := by
    rcases hodd with ⟨r, rfl⟩
    omega
  have hm1 : 1 < m := one_lt_left_of_areInterlocking_mul_firstPrimesProd (by omega) h hprod
  have hn1 : 1 < n := one_lt_left_of_areInterlocking_mul_firstPrimesProd (by omega) h.symm
    (mul_comm m n ▸ hprod)
  have hcop : m.Coprime n :=
    Nat.coprime_of_squarefree_mul (hprod ▸ squarefree_firstPrimesProd k)
  have hmin_ne : m.minFac ≠ n.minFac := by
    intro heq
    have hd_gt : 1 < m.minFac := (Nat.minFac_prime hm1.ne').one_lt
    have hd_gcd : m.minFac ∣ m.gcd n :=
      Nat.dvd_gcd (Nat.minFac_dvd m) (heq ▸ Nat.minFac_dvd n)
    rw [hcop.gcd_eq_one] at hd_gcd
    have := Nat.le_of_dvd one_pos hd_gcd
    omega
  have hdiff_le : |(m.divisors.card : ℤ) - (n.divisors.card : ℤ)| ≤ 1 := by
    rcases lt_or_gt_of_ne hmin_ne with hlt | hgt
    · rcases h.symm.card_divisors_mem_pair_of_minFac_lt hm1 hlt with heq | hadd
      · rw [heq]; simp
      · have hZ : (m.divisors.card : ℤ) = (n.divisors.card : ℤ) + 1 := by exact_mod_cast hadd.symm
        rw [hZ]; ring_nf; norm_num
    · rcases h.card_divisors_mem_pair_of_minFac_lt hn1 hgt with heq | hadd
      · rw [heq]; simp
      · have hZ : (n.divisors.card : ℤ) = (m.divisors.card : ℤ) + 1 := by exact_mod_cast hadd.symm
        rw [hZ]; ring_nf; norm_num
  have hdiff_ge := two_pow_le_abs_card_divisors_sub_of_mul_eq_firstPrimesProd_odd hodd hprod
  have hpow_ge : (2 : ℤ) ≤ (2 ^ ((k - 1) / 2) : ℤ) := by
    have hk_div : 1 ≤ (k - 1) / 2 := by omega
    have hnat : 2 ^ 1 ≤ 2 ^ ((k - 1) / 2) := Nat.pow_le_pow_right (by decide) hk_div
    exact_mod_cast hnat
  omega

/-! ### 3. Resolution of the Erdős–Hall Primorial-Product Conjecture ($k \le 8$) -/

private lemma nth_prime_five : Nat.nth Nat.Prime 5 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← hc]
  exact Nat.nth_count (by decide)

private lemma nth_prime_six : Nat.nth Nat.Prime 6 = 17 := by
  have hc : Nat.count Nat.Prime 17 = 6 := by decide
  rw [← hc]
  exact Nat.nth_count (by decide)

private lemma nth_prime_seven : Nat.nth Nat.Prime 7 = 19 := by
  have hc : Nat.count Nat.Prime 19 = 7 := by decide
  rw [← hc]
  exact Nat.nth_count (by decide)

private lemma nth_prime_eight : Nat.nth Nat.Prime 8 = 23 := by
  have hc : Nat.count Nat.Prime 23 = 8 := by decide
  rw [← hc]
  exact Nat.nth_count (by decide)

private lemma not_sq_dvd_of_squarefree {x a d : ℕ} (hx : Squarefree x) (ha : 1 < a)
    (had : a * a ∣ d) (hdx : d ∣ x) : False :=
  Nat.not_lt.mpr (Nat.isUnit_iff.mp (hx a (had.trans hdx))).le ha

private lemma not_common_dvd_of_coprime {m n p d : ℕ} (hcop : m.Coprime n) (hp : 1 < p)
    (hpm : p ∣ m) (hpd : p ∣ d) (hdn : d ∣ n) : False := by
  have hg : p ∣ m.gcd n := Nat.dvd_gcd hpm (hpd.trans hdn)
  rw [hcop.gcd_eq_one] at hg
  exact absurd (Nat.le_of_dvd one_pos hg) (by omega)

private lemma false_of_areInterlocking_mul_firstPrimesProd_ge_nine_left {m n k : ℕ}
    (hk : 9 ≤ k) (h : AreInterlocking m n) (hprod : m * n = firstPrimesProd k) (h2m : 2 ∣ m) :
    False := by
  have hsq_prod : Squarefree (m * n) := hprod ▸ squarefree_firstPrimesProd k
  obtain ⟨hcop, hsqm, hsqn⟩ := Nat.squarefree_mul_iff.mp hsq_prod
  have hdvd_or : ∀ p i : ℕ, p.Prime → i < k → Nat.nth Nat.Prime i = p → p ∣ m ∨ p ∣ n := by
    intro p i hp hik hip
    refine hp.dvd_mul.mp ?_
    rw [hprod, prime_dvd_firstPrimesProd_iff hp]
    exact ⟨i, hik, hip.symm⟩
  -- Step 1: 3 ∣ n (since 2 ∣ m and (2, 3) contains no integer).
  have h3n : 3 ∣ n := by
    rcases hdvd_or 3 1 Nat.prime_three (by omega) Nat.nth_prime_one_eq_three with h3m | h3n
    · obtain ⟨d, _, hd1, hd2⟩ := h.exists_dvd_right h2m h3m (by decide) (by decide)
      omega
    · exact h3n
  -- Step 2: 5 ∣ m (if 5 ∣ n, the only integer in (3, 5) is 4 = 2^2, contradicting Squarefree m).
  have h5m : 5 ∣ m := by
    rcases hdvd_or 5 2 Nat.prime_five (by omega) Nat.nth_prime_two_eq_five with h5m | h5n
    · exact h5m
    · obtain ⟨d, hdm, hd1, hd2⟩ := h.exists_dvd_left h3n h5n (by decide) (by decide)
      have hd4 : d = 4 := by omega
      subst hd4
      exact False.elim (not_sq_dvd_of_squarefree hsqm (a := 2) (by decide) (by decide) hdm)
  have h10m : 10 ∣ m := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2m h5m
  -- Step 3: 7 ∣ n (if 7 ∣ m, the only integer in (5, 7) is 6, which shares 2 with m).
  have h7n : 7 ∣ n := by
    rcases hdvd_or 7 3 (by decide) (by omega) Nat.nth_prime_three_eq_seven with h7m | h7n
    · obtain ⟨d, hdn, hd1, hd2⟩ := h.exists_dvd_right h5m h7m (by decide) (by decide)
      have hd6 : d = 6 := by omega
      subst hd6
      exact False.elim (not_common_dvd_of_coprime hcop (p := 2) (by decide) h2m (by decide) hdn)
    · exact h7n
  -- Step 4: 11 ∣ n (since 10 ∣ m and (10, 11) contains no integer).
  have h11n : 11 ∣ n := by
    rcases hdvd_or 11 4 (by decide) (by omega) Nat.nth_prime_four_eq_eleven with h11m | h11n
    · obtain ⟨d, _, hd1, hd2⟩ := h.exists_dvd_right h10m h11m (by decide) (by decide)
      omega
    · exact h11n
  -- Step 5: 13 ∣ m (if 13 ∣ n, the only integer in (11, 13) is 12, divisible by 2^2).
  have h13m : 13 ∣ m := by
    rcases hdvd_or 13 5 (by decide) (by omega) nth_prime_five with h13m | h13n
    · exact h13m
    · obtain ⟨d, hdm, hd1, hd2⟩ := h.exists_dvd_left h11n h13n (by decide) (by decide)
      have hd12 : d = 12 := by omega
      subst hd12
      exact False.elim (not_sq_dvd_of_squarefree hsqm (a := 2) (by decide) (by decide) hdm)
  have h26m : 26 ∣ m := (by decide : Nat.Coprime 2 13).mul_dvd_of_dvd_of_dvd h2m h13m
  -- Step 6: 21 = 3 * 7 ∣ n directly forces 23 = p_8 ∣ m (since 22 shares 11 with n).
  have h21n : 21 ∣ n := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3n h7n
  have h23m : 23 ∣ m := by
    rcases hdvd_or 23 8 (by decide) (by omega) nth_prime_eight with h23m | h23n
    · exact h23m
    · obtain ⟨d, hdm, hd1, hd2⟩ := h.exists_dvd_left h21n h23n (by decide) (by decide)
      have hd22 : d = 22 := by omega
      subst hd22
      exact False.elim
        (not_common_dvd_of_coprime hcop.symm (p := 11) (by decide) h11n (by decide) hdm)
  -- Step 7: 23 ∣ m and 26 ∣ m force a divisor d ∈ {24, 25} of n, contradicting Squarefree n.
  obtain ⟨d, hdn, hd1, hd2⟩ := h.exists_dvd_right h23m h26m (by decide) (by decide)
  have hcases : d = 24 ∨ d = 25 := by omega
  rcases hcases with rfl | rfl
  · exact not_sq_dvd_of_squarefree hsqn (a := 2) (by decide) (by decide) hdn
  · exact not_sq_dvd_of_squarefree hsqn (a := 5) (by decide) (by decide) hdn

/-- If $(m, n)$ is an interlocking pair whose product $m n$ equals the product $P_k$ of the first
$k$ primes, then $k \le 8$. -/
theorem le_eight_of_areInterlocking_of_mul_eq_firstPrimesProd {m n k : ℕ}
    (h : AreInterlocking m n) (hprod : m * n = firstPrimesProd k) :
    k ≤ 8 := by
  by_contra hk
  push Not at hk
  have h2_prod : 2 ∣ m * n := by
    rw [hprod, prime_dvd_firstPrimesProd_iff Nat.prime_two]
    exact ⟨0, by omega, Nat.nth_prime_zero_eq_two.symm⟩
  rcases Nat.prime_two.dvd_mul.mp h2_prod with h2m | h2n
  · exact false_of_areInterlocking_mul_firstPrimesProd_ge_nine_left hk h hprod h2m
  · exact false_of_areInterlocking_mul_firstPrimesProd_ge_nine_left hk h.symm
      (mul_comm m n ▸ hprod) h2n

/-! ### 4. Finiteness Corollary and Even $k \le 8$ Realizability -/

private lemma firstPrimesProd_mono : Monotone firstPrimesProd := by
  intro a b hab
  rw [firstPrimesProd_def, firstPrimesProd_def]
  exact Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hab)
    fun i _ _ ↦ (Nat.prime_nth_prime i).one_le

/-- The set of interlocking pairs $(m, n)$ whose product equals the product $P_k$ of the first $k$
primes for some $k \in \mathbb{N}$ is finite. -/
theorem finite_interlocking_mul_eq_firstPrimesProd :
    {p : ℕ × ℕ | AreInterlocking p.1 p.2 ∧ ∃ k : ℕ, p.1 * p.2 = firstPrimesProd k}.Finite := by
  refine ((Set.finite_Icc 0 (firstPrimesProd 8)).prod
    (Set.finite_Icc 0 (firstPrimesProd 8))).subset ?_
  rintro ⟨m, n⟩ ⟨h, k, hprod⟩
  have hk8 : k ≤ 8 := le_eight_of_areInterlocking_of_mul_eq_firstPrimesProd h hprod
  have hmul_le : m * n ≤ firstPrimesProd 8 := hprod.trans_le (firstPrimesProd_mono hk8)
  exact ⟨⟨Nat.zero_le m, (Nat.le_mul_of_pos_right m h.pos_right).trans hmul_le⟩,
    ⟨Nat.zero_le n, (Nat.le_mul_of_pos_left n h.pos_left).trans hmul_le⟩⟩

private lemma firstPrimesProd_two : firstPrimesProd 2 = 6 := by
  rw [firstPrimesProd_succ, firstPrimesProd_succ, firstPrimesProd_zero,
    Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]

private lemma firstPrimesProd_four : firstPrimesProd 4 = 210 := by
  rw [firstPrimesProd_succ, firstPrimesProd_succ, firstPrimesProd_two,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]

private lemma firstPrimesProd_six : firstPrimesProd 6 = 30030 := by
  rw [firstPrimesProd_succ, firstPrimesProd_succ, firstPrimesProd_four,
    Nat.nth_prime_four_eq_eleven, nth_prime_five]

private lemma firstPrimesProd_eight : firstPrimesProd 8 = 9699690 := by
  rw [firstPrimesProd_succ, firstPrimesProd_succ, firstPrimesProd_six,
    nth_prime_six, nth_prime_seven]

private lemma divisors_pair_eq_of_mul_firstPrimesProd {m n k : ℕ} {Sm Sn : Finset ℕ}
    (hm : 0 < m) (hn : 0 < n) (hprod : m * n = firstPrimesProd (2 * k))
    (hSm_dvd : ∀ d ∈ Sm, d ∣ m) (hSn_dvd : ∀ d ∈ Sn, d ∣ n)
    (hSm_card : Sm.card = 2 ^ k) (hSn_card : Sn.card = 2 ^ k) :
    m.divisors = Sm ∧ n.divisors = Sn := by
  have hSm_sub : Sm ⊆ m.divisors := fun d hd ↦ Nat.mem_divisors.mpr ⟨hSm_dvd d hd, hm.ne'⟩
  have hSn_sub : Sn ⊆ n.divisors := fun d hd ↦ Nat.mem_divisors.mpr ⟨hSn_dvd d hd, hn.ne'⟩
  have hle_m : 2 ^ k ≤ m.divisors.card := hSm_card ▸ Finset.card_le_card hSm_sub
  have hle_n : 2 ^ k ≤ n.divisors.card := hSn_card ▸ Finset.card_le_card hSn_sub
  have hcop : m.Coprime n :=
    Nat.coprime_of_squarefree_mul (hprod ▸ squarefree_firstPrimesProd (2 * k))
  have hmul : m.divisors.card * n.divisors.card = 2 ^ k * 2 ^ k := by
    rw [← hcop.card_divisors_mul, hprod, card_divisors_firstPrimesProd, two_mul, pow_add]
  have hpow_pos : 0 < 2 ^ k := by positivity
  have heq_m : m.divisors.card ≤ 2 ^ k := by nlinarith
  have heq_n : n.divisors.card ≤ 2 ^ k := by nlinarith
  exact ⟨(Finset.eq_of_subset_of_card_le hSm_sub (heq_m.trans_eq hSm_card.symm)).symm,
    (Finset.eq_of_subset_of_card_le hSn_sub (heq_n.trans_eq hSn_card.symm)).symm⟩

private def divs130 : Finset ℕ := {1, 2, 5, 10, 13, 26, 65, 130}

private def divs231 : Finset ℕ := {1, 3, 7, 11, 21, 33, 77, 231}

private def divs2470 : Finset ℕ :=
  {1, 2, 5, 10, 13, 19, 26, 38, 65, 95, 130, 190, 247, 494, 1235, 2470}

private def divs3927 : Finset ℕ :=
  {1, 3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309, 3927}

private lemma areInterlocking_130_231 : AreInterlocking 130 231 := by
  have hprod : 130 * 231 = firstPrimesProd (2 * 3) := by
    rw [show 2 * 3 = 6 from rfl, firstPrimesProd_six]
  obtain ⟨hm, hn⟩ := divisors_pair_eq_of_mul_firstPrimesProd (m := 130) (n := 231) (k := 3)
    (Sm := divs130) (Sn := divs231) (by decide) (by decide) hprod
    (by decide) (by decide) (by decide) (by decide)
  rw [areInterlocking_iff, hm, hn]
  decide

private lemma areInterlocking_2470_3927 : AreInterlocking 2470 3927 := by
  have hprod : 2470 * 3927 = firstPrimesProd (2 * 4) := by
    rw [show 2 * 4 = 8 from rfl, firstPrimesProd_eight]
  obtain ⟨hm, hn⟩ := divisors_pair_eq_of_mul_firstPrimesProd (m := 2470) (n := 3927) (k := 4)
    (Sm := divs2470) (Sn := divs3927) (by decide) (by decide) hprod
    (by decide) (by decide) (by decide) (by decide)
  rw [areInterlocking_iff, hm, hn]
  decide

/-- For every even integer $k \le 8$, there exists an interlocking pair $(m, n)$ whose product
$m n$ equals the product $P_k$ of the first $k$ primes. -/
theorem exists_areInterlocking_mul_eq_firstPrimesProd_of_even_le_eight {k : ℕ}
    (heven : Even k) (hle : k ≤ 8) :
    ∃ m n : ℕ, AreInterlocking m n ∧ m * n = firstPrimesProd k := by
  rcases heven with ⟨r, rfl⟩
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, by decide, by simp⟩
  · exact ⟨2, 3, by decide, firstPrimesProd_two.symm⟩
  · exact ⟨10, 21, by decide, firstPrimesProd_four.symm⟩
  · exact ⟨130, 231, areInterlocking_130_231, firstPrimesProd_six.symm⟩
  · exact ⟨2470, 3927, areInterlocking_2470_3927, firstPrimesProd_eight.symm⟩

end Papers.arxiv_2510_19727
