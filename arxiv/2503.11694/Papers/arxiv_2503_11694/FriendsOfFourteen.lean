module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, "A note on solitary numbers",
   arXiv:2503.11694 (v2), https://arxiv.org/abs/2503.11694v2, DOI:
   https://doi.org/10.7546/nntdm.2025.31.3.617-623. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2503_11694.AbundancyProperties

import PaperLib.NumberTheory.ArithmeticFunction.Quasiperfect.LowerBounds
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Structural Properties of Friends of Fourteen

Necessary arithmetic and structural conditions for a positive integer $F$ to be a friend of
$14$, formalized under standard Lean axioms from Section 3 of Sagar Mandal, *"A note on
solitary numbers"* (`arXiv:2503.11694v2`).

## Main declarations

- **Oddness and non-squareness**:
  - `IsFriendOfFourteen.odd`: every friend $F$ of $14$ is odd;
  - `IsFriendOfFourteen.not_isSquare`: no friend $F$ of $14$ is a square;
  - `IsFriendOfFourteen.odd_and_not_isSquare`: combined positivity, oddness, and
    non-squareness of any friend $F$ of $14$.
- **Exact $2$-adic valuation of $\sigma_1(F)$**:
  - `IsFriendOfFourteen.four_dvd_and_not_eight_dvd_sigma_one`: $4 \mid \sigma_1(F)$ and
    $8 \nmid \sigma_1(F)$;
  - `IsFriendOfFourteen.four_exact_dvd_sigma_one`: $4 \parallel \sigma_1(F)$.
- **Prime divisors congruent to $7 \pmod 8$ and $7$-adic valuation**:
  - `IsFriendOfFourteen.even_factorization_of_mod_eight_eq_seven`: if $p \mid F$ is prime with
    $p \equiv 7 \pmod 8$, then $v_p(F)$ is even;
  - `IsFriendOfFourteen.exists_pow_two_mul_exact_dvd_of_mod_eight_eq_seven`: if $p \mid F$ is
    prime with $p \equiv 7 \pmod 8$, then $p^{2 a} \parallel F$ for some $a > 0$;
  - `IsFriendOfFourteen.seven_dvd`: $7 \mid F$;
  - `IsFriendOfFourteen.exists_seven_pow_two_mul_exact_dvd`: $7^{2 a} \parallel F$ for some
    $a > 0$.
- **Exponent restrictions and parity of exponents**:
  - `IsFriendOfFourteen.factorization_mod_eight_ne_seven` and
    `IsFriendOfFourteen.factorization_mod_eight_ne_seven_all`: no prime divisor of $F$ has
    exponent congruent to $7 \pmod 8$;
  - `IsFriendOfFourteen.card_primeFactors_odd_factorization_le_two` and
    `IsFriendOfFourteen.eq_of_three_prime_dvd_odd_factorization`: at most two distinct prime
    divisors of $F$ have odd exponents in $F$.
- **Small prime divisors $3$ and $5$**:
  - `IsFriendOfFourteen.three_exact_dvd_of_three_dvd`,
    `IsFriendOfFourteen.factorization_three_eq_one_of_three_dvd`, and
    `IsFriendOfFourteen.not_nine_dvd`: if $3 \mid F$ then $3 \parallel F$, and in particular
    $9 \nmid F$;
  - `IsFriendOfFourteen.not_three_dvd_and_five_dvd`: $3$ and $5$ cannot both divide $F$.
- **Lower bounds on $\omega(F)$ and upper bound on prime divisors**:
  - `IsFriendOfFourteen.four_le_card_primeFactors_of_three_or_five_dvd` and
    `IsFriendOfFourteen.four_le_cardDistinctFactors_of_three_or_five_dvd`: $\omega(F) \ge 4$
    whenever $3 \mid F$ or $5 \mid F$;
  - `IsFriendOfFourteen.eight_le_card_primeFactors_of_coprime` and
    `IsFriendOfFourteen.eight_le_cardDistinctFactors_of_coprime`: $\omega(F) \ge 8$ whenever
    $\gcd(3, F) = \gcd(5, F) = 1$;
  - `IsFriendOfFourteen.four_le_card_primeFactors`: unconditional lower bound
    $4 \le F.\mathrm{primeFactors.card}$;
  - `IsFriendOfFourteen.prime_dvd_lt_mul_sqrt` and
    `IsFriendOfFourteen.prime_dvd_le_mul_sqrt`: every prime divisor $p \mid F$ satisfies
    $p < 1.4 \sqrt{F}$ (and $p \le 1.4 \sqrt{F}$).

## Source correspondence

- `main.tex` (`arXiv:2503.11694v2`):
  - `\label{thm 3.1}`: `IsFriendOfFourteen.odd`, `IsFriendOfFourteen.not_isSquare`,
    `IsFriendOfFourteen.odd_and_not_isSquare`;
  - `\label{rem3.1}`: `IsFriendOfFourteen.four_dvd_and_not_eight_dvd_sigma_one`,
    `IsFriendOfFourteen.four_exact_dvd_sigma_one`;
  - `\label{thm 3.2}`: `IsFriendOfFourteen.even_factorization_of_mod_eight_eq_seven`,
    `IsFriendOfFourteen.exists_pow_two_mul_exact_dvd_of_mod_eight_eq_seven`;
  - Section 3 Corollary (following `\label{thm 3.2}`): `IsFriendOfFourteen.seven_dvd`,
    `IsFriendOfFourteen.exists_seven_pow_two_mul_exact_dvd`;
  - Section 3 Theorem (exponents modulo $8$):
    `IsFriendOfFourteen.factorization_mod_eight_ne_seven`,
    `IsFriendOfFourteen.factorization_mod_eight_ne_seven_all`;
  - Section 3 Theorem (odd-exponent prime divisors):
    `IsFriendOfFourteen.card_primeFactors_odd_factorization_le_two`,
    `IsFriendOfFourteen.eq_of_three_prime_dvd_odd_factorization`;
  - Section 3 Theorem (exact divisibility by $3$):
    `IsFriendOfFourteen.three_exact_dvd_of_three_dvd`,
    `IsFriendOfFourteen.factorization_three_eq_one_of_three_dvd`,
    `IsFriendOfFourteen.not_nine_dvd`;
  - `\label{lemma 3.8}`: `IsFriendOfFourteen.not_three_dvd_and_five_dvd`;
  - Section 3 Theorem (lower bounds on $\omega(F)$):
    `IsFriendOfFourteen.four_le_card_primeFactors_of_three_or_five_dvd`,
    `IsFriendOfFourteen.four_le_cardDistinctFactors_of_three_or_five_dvd`,
    `IsFriendOfFourteen.eight_le_card_primeFactors_of_coprime`,
    `IsFriendOfFourteen.eight_le_cardDistinctFactors_of_coprime`,
    `IsFriendOfFourteen.four_le_card_primeFactors`;
  - Section 3 Theorem (upper bound $p < 1.4 \sqrt{F}$):
    `IsFriendOfFourteen.prime_dvd_lt_mul_sqrt`,
    `IsFriendOfFourteen.prime_dvd_le_mul_sqrt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_11694

open scoped ArithmeticFunction.sigma ArithmeticFunction.omega

section PrivateHelpers

private lemma nth_prime_eq_of_count {k p : ℕ} (hp : p.Prime) (hc : p.count Nat.Prime = k) :
    Nat.nth Nat.Prime k = p :=
  hc ▸ Nat.nth_count hp

private lemma np5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_eq_of_count (by decide) (by decide)
private lemma np6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_eq_of_count (by decide) (by decide)
private lemma np7 : Nat.nth Nat.Prime 7 = 19 := nth_prime_eq_of_count (by decide) (by decide)
private lemma np8 : Nat.nth Nat.Prime 8 = 23 := nth_prime_eq_of_count (by decide) (by decide)
private lemma np9 : Nat.nth Nat.Prime 9 = 29 := nth_prime_eq_of_count (by decide) (by decide)

private lemma sigma_one_prime_pow_step_two {p : ℕ} (hp : p.Prime) (m : ℕ) :
    σ 1 (p ^ (m + 2)) = p ^ 2 * σ 1 (p ^ m) + (p + 1) := by
  rw [ArithmeticFunction.sigma_prime_pow_succ hp (m + 1),
    ArithmeticFunction.sigma_prime_pow_succ hp m, pow_one]
  ring

private lemma odd_sq_mod_eight {p : ℕ} (ho : Odd p) : p ^ 2 % 8 = 1 := by
  obtain ⟨t, rfl⟩ := ho
  rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have h : (2 * (s + s) + 1) ^ 2 = 8 * (2 * s ^ 2 + s) + 1 := by ring
    omega
  · have h : (2 * (2 * s + 1) + 1) ^ 2 = 8 * (2 * s ^ 2 + 3 * s + 1) + 1 := by ring
    omega

private lemma eight_dvd_sigma_one_prime_pow_odd_of_mod_eight_eq_seven {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 7) (a : ℕ) : 8 ∣ σ 1 (p ^ (2 * a + 1)) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  induction a with
  | zero =>
    rw [mul_zero, zero_add, ArithmeticFunction.sigma_prime_pow_succ hp 0]
    simp only [pow_zero, pow_one, ArithmeticFunction.sigma_one_apply, Nat.divisors_one,
      Finset.sum_singleton, mul_one]
    omega
  | succ k ih =>
    have hp2 : p ^ 2 % 8 = 1 := by
      rw [sq, Nat.mul_mod, hmod]
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, sigma_one_prime_pow_step_two hp,
      Nat.add_mod, Nat.mul_mod, hp2, ih]
    omega

private lemma sigma_one_prime_pow_add_two_mod_eight {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (m : ℕ) : σ 1 (p ^ (m + 2)) % 8 = (σ 1 (p ^ m) % 8 + (p + 1)) % 8 := by
  have hp2 : p ^ 2 % 8 = 1 := odd_sq_mod_eight ho
  rw [sigma_one_prime_pow_step_two hp, Nat.add_mod, Nat.mul_mod, hp2]
  omega

private lemma sigma_one_prime_pow_add_eight_mod_eight {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (m : ℕ) : σ 1 (p ^ (m + 8)) % 8 = σ 1 (p ^ m) % 8 := by
  rw [show m + 8 = ((m + 2 + 2) + 2) + 2 by ring,
    sigma_one_prime_pow_add_two_mod_eight hp ho,
    sigma_one_prime_pow_add_two_mod_eight hp ho,
    sigma_one_prime_pow_add_two_mod_eight hp ho,
    sigma_one_prime_pow_add_two_mod_eight hp ho]
  obtain ⟨t, rfl⟩ := ho
  omega

private lemma sigma_one_prime_pow_seven_mod_eight {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    σ 1 (p ^ 7) % 8 = 0 := by
  have h1 : σ 1 (p ^ 1) = p + 1 := by
    rw [ArithmeticFunction.sigma_prime_pow_succ hp 0]
    simp
  rw [show (7 : ℕ) = ((1 + 2) + 2) + 2 by decide,
    sigma_one_prime_pow_add_two_mod_eight hp ho,
    sigma_one_prime_pow_add_two_mod_eight hp ho,
    sigma_one_prime_pow_add_two_mod_eight hp ho, h1]
  obtain ⟨t, rfl⟩ := ho
  omega

private lemma eight_dvd_sigma_one_prime_pow_of_mod_eight_eq_seven {p m : ℕ} (hp : p.Prime)
    (ho : Odd p) (hm : m % 8 = 7) : 8 ∣ σ 1 (p ^ m) := by
  have hgen : ∀ k : ℕ, σ 1 (p ^ (8 * k + 7)) % 8 = 0 := fun k ↦ by
    induction k with
    | zero =>
      simpa only [mul_zero, zero_add] using sigma_one_prime_pow_seven_mod_eight hp ho
    | succ r ih =>
      rw [show 8 * (r + 1) + 7 = (8 * r + 7) + 8 by ring,
        sigma_one_prime_pow_add_eight_mod_eight hp ho, ih]
  rw [Nat.dvd_iff_mod_eq_zero, show m = 8 * (m / 8) + 7 by omega]
  exact hgen (m / 8)

private lemma two_dvd_sigma_one_prime_pow_of_odd {p a : ℕ} (hp : p.Prime) (ho : Odd p)
    (ha : Odd a) : 2 ∣ σ 1 (p ^ a) := by
  have hmod : ∀ m : ℕ, σ 1 (p ^ m) % 2 = (m + 1) % 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [ArithmeticFunction.sigma_prime_pow_succ hp k, pow_one, Nat.add_mod, Nat.mul_mod,
        Nat.odd_iff.mp ho, ih]
      omega
  rw [Nat.dvd_iff_mod_eq_zero, hmod]
  obtain ⟨k, rfl⟩ := ha
  omega

private lemma abundancyEulerProd_lt_rat_of_card_le {n s m : ℕ} {B : ℚ}
    (hn2 : 2 ≤ n) (hm : n.primeFactors.card ≤ m)
    (hs : ∀ p ∈ n.primeFactors, Nat.nth Nat.Prime s ≤ p)
    (hprod : (∏ j ∈ Finset.range m,
      (Nat.nth Nat.Prime (j + s) : ℚ) / ((Nat.nth Nat.Prime (j + s) : ℚ) - 1)) ≤ B) :
    (n.abundancyIndex : ℝ) < (B : ℝ) := by
  have h1 : (n.abundancyIndex : ℝ) < n.abundancyEulerProd :=
    Nat.abundancyIndex_lt_abundancyEulerProd_of_two_le hn2
  have h2 : n.abundancyEulerProd ≤
      ∏ j ∈ Finset.range m,
        (Nat.nth Nat.Prime (j + s) : ℝ) / ((Nat.nth Nat.Prime (j + s) : ℝ) - 1) :=
    PaperLib.Nat.abundancyEulerProd_le_prod_nth_prime_of_card_le hm hs
  have h3 : (∏ j ∈ Finset.range m,
      (Nat.nth Nat.Prime (j + s) : ℝ) / ((Nat.nth Nat.Prime (j + s) : ℝ) - 1)) ≤ (B : ℝ) := by
    have hcast : ((∏ j ∈ Finset.range m,
        (Nat.nth Nat.Prime (j + s) : ℚ) / ((Nat.nth Nat.Prime (j + s) : ℚ) - 1) : ℚ) : ℝ) ≤
        (B : ℝ) := by
      exact_mod_cast hprod
    simpa only [Rat.cast_prod, Rat.cast_div, Rat.cast_natCast, Rat.cast_sub, Rat.cast_one,
      Rat.cast_ofNat] using hcast
  exact h1.trans_le (h2.trans h3)

end PrivateHelpers

section StructuralProperties

/-- Every friend $F$ of $14$ is odd. -/
theorem IsFriendOfFourteen.odd {F : ℕ} (hF : IsFriendOfFourteen F) : Odd F := by
  by_contra hnot
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot
  have h7 : 7 ∣ F :=
    (by decide : Nat.Coprime 7 12).dvd_of_dvd_mul_left ⟨σ 1 F, hF.seven_mul_sigma_one_eq.symm⟩
  have h2 : 2 ∣ F := ⟨m, by omega⟩
  have h14 : 14 ∣ F := (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd h2 h7
  obtain ⟨k, hk⟩ := h14
  have h14lt : 14 < F := hF.fourteen_lt
  have hk1 : 1 < k := by nlinarith
  have hlt := Nat.abundancyIndex_lt_mul_right (by decide : (14 : ℕ) ≠ 0) hk1
  rw [← hk, hF.abundancyIndex_eq, abundancyIndex_fourteen] at hlt
  exact lt_irrefl _ hlt

/-- No friend $F$ of $14$ is a square. -/
theorem IsFriendOfFourteen.not_isSquare {F : ℕ} (hF : IsFriendOfFourteen F) : ¬ IsSquare F := by
  rintro ⟨r, rfl⟩
  have hr0 : r ≠ 0 := fun h ↦ hF.ne_zero (by simp [h])
  have hodd_prod : Odd (σ 1 (r * r)) := by
    rw [Nat.sigma_one_eq_prod_primeFactors hF.ne_zero]
    refine Nat.odd_finset_prod fun p hp ↦ ?_
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_odd : Odd p := (Nat.odd_and_three_le_of_odd_of_mem_primeFactors hF.odd hp).1
    have hfac_even : Even ((r * r).factorization p) := by
      rw [Nat.factorization_mul hr0 hr0]
      exact ⟨r.factorization p, rfl⟩
    exact Nat.odd_sigma_one_prime_pow_of_even hp_pr hp_odd hfac_even
  have hmul := hF.seven_mul_sigma_one_eq
  have heven_lhs : Even (7 * σ 1 (r * r)) := ⟨6 * (r * r), by omega⟩
  have hodd_lhs : Odd (7 * σ 1 (r * r)) := (by decide : Odd 7).mul hodd_prod
  exact (Nat.not_odd_iff_even.mpr heven_lhs) hodd_lhs

/-- Every friend $F$ of $14$ is a positive, odd, non-square integer. -/
theorem IsFriendOfFourteen.odd_and_not_isSquare {F : ℕ} (hF : IsFriendOfFourteen F) :
    0 < F ∧ Odd F ∧ ¬ IsSquare F :=
  ⟨hF.pos, hF.odd, hF.not_isSquare⟩

/-- For any friend $F$ of $14$, $4 \mid \sigma_1(F)$ and $8 \nmid \sigma_1(F)$. -/
theorem IsFriendOfFourteen.four_dvd_and_not_eight_dvd_sigma_one {F : ℕ}
    (hF : IsFriendOfFourteen F) : 4 ∣ σ 1 F ∧ ¬ 8 ∣ σ 1 F := by
  have hmul := hF.seven_mul_sigma_one_eq
  refine ⟨?_, ?_⟩
  · exact (by decide : Nat.Coprime 4 7).dvd_of_dvd_mul_left ⟨3 * F, by omega⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := hF.odd
    omega

/-- For any friend $F$ of $14$, $4 \parallel \sigma_1(F)$. -/
theorem IsFriendOfFourteen.four_exact_dvd_sigma_one {F : ℕ} (hF : IsFriendOfFourteen F) :
    TauCeti.Nat.IsExactDivisor 4 (σ 1 F) := by
  have hsig_ne : σ 1 F ≠ 0 := by
    have := hF.seven_mul_sigma_one_eq
    have := hF.pos
    omega
  exact (PaperLib.FriendlyNumbers.Nat.isExactDivisor_four_iff hsig_ne).mpr
    hF.four_dvd_and_not_eight_dvd_sigma_one

/-- If $F$ is a friend of $14$ and $p \mid F$ is a prime satisfying $p \equiv 7 \pmod 8$, then the
exponent $v_p(F)$ of $p$ in $F$ is even. -/
theorem IsFriendOfFourteen.even_factorization_of_mod_eight_eq_seven {F p : ℕ}
    (hF : IsFriendOfFourteen F) (hp : p.Prime) (hpF : p ∣ F) (hmod : p % 8 = 7) :
    Even (F.factorization p) := by
  have hp_mem : p ∈ F.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpF, hF.ne_zero⟩
  by_contra hnot
  obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hnot
  have h8 : 8 ∣ σ 1 (p ^ F.factorization p) := by
    rw [ha]
    exact eight_dvd_sigma_one_prime_pow_odd_of_mod_eight_eq_seven hp hmod a
  exact hF.four_dvd_and_not_eight_dvd_sigma_one.2
    (h8.trans (Nat.sigma_one_prime_pow_factorization_dvd hp_mem))

/-- If $F$ is a friend of $14$ and $p \mid F$ is a prime satisfying $p \equiv 7 \pmod 8$, then
$p^{2 a} \parallel F$ for some positive integer $a$. -/
theorem IsFriendOfFourteen.exists_pow_two_mul_exact_dvd_of_mod_eight_eq_seven {F p : ℕ}
    (hF : IsFriendOfFourteen F) (hp : p.Prime) (hpF : p ∣ F) (hmod : p % 8 = 7) :
    ∃ a : ℕ, 0 < a ∧ TauCeti.Nat.IsExactDivisor (p ^ (2 * a)) F := by
  have hp_mem : p ∈ F.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpF, hF.ne_zero⟩
  have hpos : 0 < F.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization F ▸ hp_mem))
  obtain ⟨a, ha⟩ := hF.even_factorization_of_mod_eight_eq_seven hp hpF hmod
  refine ⟨a, by omega, ?_⟩
  exact (Nat.isExactDivisor_prime_pow_iff_factorization_eq hp (by omega) hF.ne_zero).mpr
    (by omega)

/-- Every friend $F$ of $14$ is divisible by $7$. -/
theorem IsFriendOfFourteen.seven_dvd {F : ℕ} (hF : IsFriendOfFourteen F) : 7 ∣ F :=
  (by decide : Nat.Coprime 7 12).dvd_of_dvd_mul_left ⟨σ 1 F, hF.seven_mul_sigma_one_eq.symm⟩

/-- Every friend $F$ of $14$ satisfies $7^{2 a} \parallel F$ for some positive integer $a$. -/
theorem IsFriendOfFourteen.exists_seven_pow_two_mul_exact_dvd {F : ℕ}
    (hF : IsFriendOfFourteen F) :
    ∃ a : ℕ, 0 < a ∧ TauCeti.Nat.IsExactDivisor (7 ^ (2 * a)) F :=
  hF.exists_pow_two_mul_exact_dvd_of_mod_eight_eq_seven Nat.prime_seven hF.seven_dvd (by decide)

/-- No prime divisor $p$ of a friend $F$ of $14$ has an exponent $v_p(F) \equiv 7 \pmod 8$. -/
theorem IsFriendOfFourteen.factorization_mod_eight_ne_seven {F p : ℕ}
    (hF : IsFriendOfFourteen F) (hp : p.Prime) (hpF : p ∣ F) :
    F.factorization p % 8 ≠ 7 := by
  intro hmod
  have hp_mem : p ∈ F.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpF, hF.ne_zero⟩
  have ho : Odd p := (Nat.odd_and_three_le_of_odd_of_mem_primeFactors hF.odd hp_mem).1
  have h8 : 8 ∣ σ 1 (p ^ F.factorization p) :=
    eight_dvd_sigma_one_prime_pow_of_mod_eight_eq_seven hp ho hmod
  exact hF.four_dvd_and_not_eight_dvd_sigma_one.2
    (h8.trans (Nat.sigma_one_prime_pow_factorization_dvd hp_mem))

/-- For every friend $F$ of $14$ and every $p \in \mathbb{N}$, $v_p(F) \not\equiv 7 \pmod 8$. -/
theorem IsFriendOfFourteen.factorization_mod_eight_ne_seven_all {F : ℕ}
    (hF : IsFriendOfFourteen F) (p : ℕ) : F.factorization p % 8 ≠ 7 := by
  by_cases hp : p ∈ F.primeFactors
  · exact hF.factorization_mod_eight_ne_seven
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  · have hz : F.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (Nat.support_factorization F ▸ hp)
    rw [hz]
    decide

/-- At most two distinct prime divisors of a friend $F$ of $14$ have odd exponents in $F$. -/
theorem IsFriendOfFourteen.card_primeFactors_odd_factorization_le_two {F : ℕ}
    (hF : IsFriendOfFourteen F) :
    (F.primeFactors.filter fun p ↦ Odd (F.factorization p)).card ≤ 2 := by
  set S := F.primeFactors.filter fun p ↦ Odd (F.factorization p)
  have h2_each : ∀ p ∈ S, 2 ∣ σ 1 (p ^ F.factorization p) := by
    intro p hp
    obtain ⟨hp_mem, hp_odd_exp⟩ := Finset.mem_filter.mp hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_odd : Odd p := (Nat.odd_and_three_le_of_odd_of_mem_primeFactors hF.odd hp_mem).1
    exact two_dvd_sigma_one_prime_pow_of_odd hp_pr hp_odd hp_odd_exp
  have hpow_dvd_gen : ∀ T : Finset ℕ, (∀ p ∈ T, 2 ∣ σ 1 (p ^ F.factorization p)) →
      2 ^ T.card ∣ ∏ p ∈ T, σ 1 (p ^ F.factorization p) := by
    intro T hT
    induction T using Finset.cons_induction with
    | empty => simp
    | cons a t hat ih =>
      rw [Finset.card_cons, pow_succ', Finset.prod_cons]
      exact mul_dvd_mul (hT a (Finset.mem_cons_self a t))
        (ih fun p hp ↦ hT p (Finset.mem_cons_of_mem hp))
  have hpow_dvd : 2 ^ S.card ∣ ∏ p ∈ S, σ 1 (p ^ F.factorization p) :=
    hpow_dvd_gen S h2_each
  have hprod_dvd : (∏ p ∈ S, σ 1 (p ^ F.factorization p)) ∣ σ 1 F := by
    rw [Nat.sigma_one_eq_prod_primeFactors hF.ne_zero]
    exact Finset.prod_dvd_prod_of_subset S F.primeFactors
      (fun p ↦ σ 1 (p ^ F.factorization p)) (Finset.filter_subset _ _)
  have h2_dvd_sig : 2 ^ S.card ∣ σ 1 F := hpow_dvd.trans hprod_dvd
  by_contra! hgt
  have h8_dvd : 8 ∣ 2 ^ S.card := by
    obtain ⟨k, hk⟩ : ∃ k, S.card = 3 + k := ⟨S.card - 3, by omega⟩
    rw [hk, pow_add]
    exact ⟨2 ^ k, rfl⟩
  exact hF.four_dvd_and_not_eight_dvd_sigma_one.2 (h8_dvd.trans h2_dvd_sig)

/-- Any three prime divisors of a friend $F$ of $14$ having odd exponents in $F$ cannot be
pairwise distinct. -/
theorem IsFriendOfFourteen.eq_of_three_prime_dvd_odd_factorization {F p₁ p₂ p₃ : ℕ}
    (hF : IsFriendOfFourteen F)
    (hp₁ : p₁ ∈ F.primeFactors) (hp₂ : p₂ ∈ F.primeFactors) (hp₃ : p₃ ∈ F.primeFactors)
    (ho₁ : Odd (F.factorization p₁)) (ho₂ : Odd (F.factorization p₂))
    (ho₃ : Odd (F.factorization p₃)) :
    p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
  by_contra! hne
  rcases hne with ⟨h12, h13, h23⟩
  set S := F.primeFactors.filter fun p ↦ Odd (F.factorization p)
  have hsub : ({p₁, p₂, p₃} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hp₁, ho₁⟩
    · exact Finset.mem_filter.mpr ⟨hp₂, ho₂⟩
    · exact Finset.mem_filter.mpr ⟨hp₃, ho₃⟩
  have hcard3 : ({p₁, p₂, p₃} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hle2 : S.card ≤ 2 := hF.card_primeFactors_odd_factorization_le_two
  have hle3 := Finset.card_le_card hsub
  omega

private lemma factorization_three_eq_one_aux {F : ℕ} (hF : IsFriendOfFourteen F)
    (h3 : 3 ∣ F) : F.factorization 3 = 1 := by
  have h3_mem : 3 ∈ F.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hF.ne_zero⟩
  have ha_pos : 1 ≤ F.factorization 3 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization F ▸ h3_mem))
  obtain ⟨b, hb_pos, hb_exact⟩ := hF.exists_seven_pow_two_mul_exact_dvd
  have h7_fac : F.factorization 7 = 2 * b :=
    (Nat.isExactDivisor_prime_pow_iff_factorization_eq Nat.prime_seven (by omega)
      hF.ne_zero).mp hb_exact
  by_contra hne1
  rcases (by omega : 3 ≤ F.factorization 3 ∨ F.factorization 3 = 2) with ha3 | ha2
  · have hd3 : 3 ^ 3 ∣ F := (Nat.prime_three.pow_dvd_iff_le_factorization hF.ne_zero).mpr ha3
    have hd7 : 7 ^ 2 ∣ F :=
      (Nat.prime_seven.pow_dvd_iff_le_factorization hF.ne_zero).mpr (by omega)
    have hdvd : 3 ^ 3 * 7 ^ 2 ∣ F :=
      (by decide : Nat.Coprime (3 ^ 3) (7 ^ 2)).mul_dvd_of_dvd_of_dvd hd3 hd7
    have hle : (3 ^ 3 * 7 ^ 2 : ℕ).abundancyIndex ≤ F.abundancyIndex :=
      Nat.abundancyIndex_le_of_dvd hF.ne_zero hdvd
    have hab : (3 ^ 3 * 7 ^ 2 : ℕ).abundancyIndex = 760 / 441 := by
      rw [(by decide : Nat.Coprime (3 ^ 3) (7 ^ 2)).abundancyIndex_mul,
        Nat.prime_three.abundancyIndex_pow_eq_sub_div 3,
        Nat.prime_seven.abundancyIndex_pow_eq_sub_div 2]
      norm_num
    rw [hab, hF.abundancyIndex_eq] at hle
    norm_num at hle
  · have hd3 : 3 ^ 2 ∣ F :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hF.ne_zero).mpr (by omega)
    have hd7 : 7 ^ (2 * b) ∣ F :=
      (Nat.prime_seven.pow_dvd_iff_le_factorization hF.ne_zero).mpr (by omega)
    have hcop37 : Nat.Coprime (3 ^ 2) (7 ^ (2 * b)) :=
      (by decide : Nat.Coprime 3 7).pow 2 (2 * b)
    have hd37 : 3 ^ 2 * 7 ^ (2 * b) ∣ F := hcop37.mul_dvd_of_dvd_of_dvd hd3 hd7
    set m := F / (3 ^ 2 * 7 ^ (2 * b))
    have hF_eq : F = 3 ^ 2 * 7 ^ (2 * b) * m := (Nat.mul_div_cancel' hd37).symm
    have hn3m : ¬ 3 ∣ m := by
      rintro ⟨r, hr⟩
      have h3_3 : 3 ^ 3 ∣ F := ⟨7 ^ (2 * b) * r, by rw [hF_eq, hr]; ring⟩
      have := (Nat.prime_three.pow_dvd_iff_le_factorization hF.ne_zero).mp h3_3
      omega
    have hn7m : ¬ 7 ∣ m := by
      rintro ⟨r, hr⟩
      have h7_succ : 7 ^ (2 * b + 1) ∣ F := ⟨3 ^ 2 * r, by rw [hF_eq, hr]; ring⟩
      have := (Nat.prime_seven.pow_dvd_iff_le_factorization hF.ne_zero).mp h7_succ
      omega
    have hcop3m : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr hn3m
    have hcop7m : Nat.Coprime 7 m := Nat.prime_seven.coprime_iff_not_dvd.mpr hn7m
    have hcop37_m : Nat.Coprime (3 ^ 2 * 7 ^ (2 * b)) m :=
      (hcop3m.pow_left 2).mul_left (hcop7m.pow_left (2 * b))
    have hsig_eq : σ 1 F = 13 * σ 1 (7 ^ (2 * b)) * σ 1 m := by
      have h9 : σ 1 (3 ^ 2) = 13 := by decide
      rw [hF_eq, hcop37_m.sigma_one_mul, hcop37.sigma_one_mul, h9]
    have h7pow : 7 ^ (2 * b) = 7 * 7 ^ (2 * b - 1) := by
      have hexp : 2 * b = (2 * b - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ']
    have hmul : 7 * (13 * σ 1 (7 ^ (2 * b)) * σ 1 m) =
        7 * (12 * 3 ^ 2 * 7 ^ (2 * b - 1) * m) := by
      have h7sig := hF.seven_mul_sigma_one_eq
      rw [hsig_eq] at h7sig
      calc 7 * (13 * σ 1 (7 ^ (2 * b)) * σ 1 m) = 12 * F := h7sig
        _ = 12 * (3 ^ 2 * (7 * 7 ^ (2 * b - 1)) * m) := by rw [hF_eq, h7pow]
        _ = 7 * (12 * 3 ^ 2 * 7 ^ (2 * b - 1) * m) := by ring
    have hcancel : 13 * (σ 1 (7 ^ (2 * b)) * σ 1 m) =
        12 * 3 ^ 2 * 7 ^ (2 * b - 1) * m := by
      have hmul' : 7 * (13 * (σ 1 (7 ^ (2 * b)) * σ 1 m)) =
          7 * (12 * 3 ^ 2 * 7 ^ (2 * b - 1) * m) := by
        simpa only [mul_assoc] using hmul
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) hmul'
    have h13_dvd_prod : 13 ∣ 12 * 3 ^ 2 * 7 ^ (2 * b - 1) * m :=
      ⟨σ 1 (7 ^ (2 * b)) * σ 1 m, hcancel.symm⟩
    have hcop13 : Nat.Coprime 13 (12 * 3 ^ 2 * 7 ^ (2 * b - 1)) :=
      (by decide : Nat.Coprime 13 (12 * 3 ^ 2)).mul_right
        ((by decide : Nat.Coprime 13 7).pow_right (2 * b - 1))
    have h13m : 13 ∣ m := hcop13.dvd_of_dvd_mul_left h13_dvd_prod
    have h7_2_dvd : 7 ^ 2 ∣ 7 ^ (2 * b) := pow_dvd_pow 7 (by omega)
    have hdvd : 3 ^ 2 * 7 ^ 2 * 13 ∣ F := by
      rw [hF_eq]
      exact mul_dvd_mul (mul_dvd_mul_left (3 ^ 2) h7_2_dvd) h13m
    have hle : (3 ^ 2 * 7 ^ 2 * 13 : ℕ).abundancyIndex ≤ F.abundancyIndex :=
      Nat.abundancyIndex_le_of_dvd hF.ne_zero hdvd
    have hab : (3 ^ 2 * 7 ^ 2 * 13 : ℕ).abundancyIndex = 38 / 21 := by
      rw [(by decide : Nat.Coprime (3 ^ 2 * 7 ^ 2) 13).abundancyIndex_mul,
        (by decide : Nat.Coprime (3 ^ 2) (7 ^ 2)).abundancyIndex_mul,
        Nat.prime_three.abundancyIndex_pow_eq_sub_div 2,
        Nat.prime_seven.abundancyIndex_pow_eq_sub_div 2,
        ← pow_one 13, (by decide : Nat.Prime 13).abundancyIndex_pow_eq_sub_div 1]
      norm_num
    rw [hab, hF.abundancyIndex_eq] at hle
    norm_num at hle

/-- If $3$ divides a friend $F$ of $14$, then $3 \parallel F$. -/
theorem IsFriendOfFourteen.three_exact_dvd_of_three_dvd {F : ℕ}
    (hF : IsFriendOfFourteen F) (h3 : 3 ∣ F) : TauCeti.Nat.IsExactDivisor 3 F := by
  have hfac := factorization_three_eq_one_aux hF h3
  simpa only [pow_one] using
    (Nat.isExactDivisor_prime_pow_iff_factorization_eq Nat.prime_three one_ne_zero
      hF.ne_zero).mpr hfac

/-- If $3$ divides a friend $F$ of $14$, then $v_3(F) = 1$. -/
theorem IsFriendOfFourteen.factorization_three_eq_one_of_three_dvd {F : ℕ}
    (hF : IsFriendOfFourteen F) (h3 : 3 ∣ F) : F.factorization 3 = 1 :=
  factorization_three_eq_one_aux hF h3

/-- No friend $F$ of $14$ is divisible by $9$. -/
theorem IsFriendOfFourteen.not_nine_dvd {F : ℕ} (hF : IsFriendOfFourteen F) : ¬ 9 ∣ F := by
  intro h9
  have h3 : 3 ∣ F := dvd_trans (by decide : 3 ∣ 9) h9
  have h1 : F.factorization 3 = 1 := hF.factorization_three_eq_one_of_three_dvd h3
  have h2 : 2 ≤ F.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hF.ne_zero).mp h9
  omega

/-- The primes $3$ and $5$ cannot simultaneously divide a friend $F$ of $14$. -/
theorem IsFriendOfFourteen.not_three_dvd_and_five_dvd {F : ℕ}
    (hF : IsFriendOfFourteen F) : ¬ (3 ∣ F ∧ 5 ∣ F) := by
  rintro ⟨h3, h5⟩
  obtain ⟨b, hb_pos, hb_exact⟩ := hF.exists_seven_pow_two_mul_exact_dvd
  have h7_fac : F.factorization 7 = 2 * b :=
    (Nat.isExactDivisor_prime_pow_iff_factorization_eq Nat.prime_seven (by omega)
      hF.ne_zero).mp hb_exact
  have h7_sq : 7 ^ 2 ∣ F :=
    (Nat.prime_seven.pow_dvd_iff_le_factorization hF.ne_zero).mpr (by omega)
  have hdvd : 3 * 5 * 7 ^ 2 ∣ F :=
    (by decide : Nat.Coprime (3 * 5) (7 ^ 2)).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5) h7_sq
  have hle : (3 * 5 * 7 ^ 2 : ℕ).abundancyIndex ≤ F.abundancyIndex :=
    Nat.abundancyIndex_le_of_dvd hF.ne_zero hdvd
  have hab : (3 * 5 * 7 ^ 2 : ℕ).abundancyIndex = 456 / 245 := by
    rw [(by decide : Nat.Coprime (3 * 5) (7 ^ 2)).abundancyIndex_mul,
      (by decide : Nat.Coprime 3 5).abundancyIndex_mul,
      ← pow_one 3, Nat.prime_three.abundancyIndex_pow_eq_sub_div 1,
      ← pow_one 5, Nat.prime_five.abundancyIndex_pow_eq_sub_div 1,
      Nat.prime_seven.abundancyIndex_pow_eq_sub_div 2]
    norm_num
  rw [hab, hF.abundancyIndex_eq] at hle
  norm_num at hle

/-- If $F$ is a friend of $14$ divisible by $3$ or $5$, then $F$ has at least four distinct prime
factors. -/
theorem IsFriendOfFourteen.four_le_card_primeFactors_of_three_or_five_dvd {F : ℕ}
    (hF : IsFriendOfFourteen F) (h35 : 3 ∣ F ∨ 5 ∣ F) : 4 ≤ F.primeFactors.card := by
  by_contra! hlt
  rcases h35 with h3 | h5
  · have hn5 : ¬ 5 ∣ F := fun h5 ↦ hF.not_three_dvd_and_five_dvd ⟨h3, h5⟩
    have hfac3 : F.factorization 3 = 1 := hF.factorization_three_eq_one_of_three_dvd h3
    set m := F / 3
    have hF_eq : F = 3 * m := (Nat.mul_div_cancel' h3).symm
    have hm_ne : m ≠ 0 := fun hm0 ↦ hF.ne_zero (by rw [hF_eq, hm0, mul_zero])
    have hn3m : ¬ 3 ∣ m := by
      rintro ⟨r, hr⟩
      have h9 : 9 ∣ F := ⟨r, by rw [hF_eq, hr]; ring⟩
      exact hF.not_nine_dvd h9
    have hcop3m : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr hn3m
    have hcard_eq : F.primeFactors.card = 1 + m.primeFactors.card := by
      rw [hF_eq, Nat.primeFactors_mul (by decide) hm_ne,
        Finset.card_union_of_disjoint ((Nat.disjoint_primeFactors (by decide) hm_ne).mpr hcop3m),
        Nat.prime_three.primeFactors, Finset.card_singleton]
    have hm_card : m.primeFactors.card ≤ 2 := by omega
    have h7m : 7 ∣ m :=
      (by decide : Nat.Coprime 7 3).dvd_of_dvd_mul_left (hF_eq ▸ hF.seven_dvd)
    have hm2 : 2 ≤ m := by
      have h7le : 7 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) h7m
      omega
    have hs : ∀ p ∈ m.primeFactors, Nat.nth Nat.Prime 3 ≤ p := by
      intro p hp
      have hm_odd : Odd m := hF.odd.of_dvd_nat (hF_eq ▸ dvd_mul_left m 3)
      obtain ⟨hp_odd, h3le⟩ := Nat.odd_and_three_le_of_odd_of_mem_primeFactors hm_odd hp
      have hp_dvd_m : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      have hp3 : p ≠ 3 := fun h ↦ hn3m (h ▸ hp_dvd_m)
      have hp5 : p ≠ 5 := fun h ↦ hn5 (h ▸ (hF_eq ▸ hp_dvd_m.trans (dvd_mul_left m 3)))
      rw [Nat.nth_prime_three_eq_seven]
      obtain ⟨k, rfl⟩ := hp_odd
      omega
    have hprod_le : (∏ j ∈ Finset.range 2,
        (Nat.nth Nat.Prime (j + 3) : ℚ) / ((Nat.nth Nat.Prime (j + 3) : ℚ) - 1)) ≤ 77 / 60 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceAdd,
        Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
      norm_num
    have hm_lt := abundancyEulerProd_lt_rat_of_card_le hm2 hm_card hs hprod_le
    have hF_ab : (F.abundancyIndex : ℝ) = (4 / 3 : ℝ) * (m.abundancyIndex : ℝ) := by
      have hq : F.abundancyIndex = (4 / 3 : ℚ) * m.abundancyIndex := by
        rw [hF_eq, hcop3m.abundancyIndex_mul, ← pow_one 3,
          Nat.prime_three.abundancyIndex_pow_eq_sub_div 1]
        norm_num
      rw [hq]
      push_cast
      rfl
    have hF_val : (F.abundancyIndex : ℝ) = 12 / 7 := by
      rw [hF.abundancyIndex_eq]
      norm_num
    linarith
  · have hn3 : ¬ 3 ∣ F := fun h3 ↦ hF.not_three_dvd_and_five_dvd ⟨h3, h5⟩
    have hs : ∀ p ∈ F.primeFactors, Nat.nth Nat.Prime 2 ≤ p := by
      intro p hp
      obtain ⟨hp_odd, h3le⟩ := Nat.odd_and_three_le_of_odd_of_mem_primeFactors hF.odd hp
      have hp3 : p ≠ 3 := fun h ↦ hn3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
      rw [Nat.nth_prime_two_eq_five]
      obtain ⟨k, rfl⟩ := hp_odd
      omega
    have hF2 : 2 ≤ F := by have := hF.fourteen_lt; omega
    have hprod_le : (∏ j ∈ Finset.range 3,
        (Nat.nth Nat.Prime (j + 2) : ℚ) / ((Nat.nth Nat.Prime (j + 2) : ℚ) - 1)) ≤ 77 / 48 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceAdd,
        Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
      norm_num
    have hF_lt := abundancyEulerProd_lt_rat_of_card_le hF2 (by omega : F.primeFactors.card ≤ 3)
      hs hprod_le
    have hF_val : (F.abundancyIndex : ℝ) = 12 / 7 := by
      rw [hF.abundancyIndex_eq]
      norm_num
    linarith

/-- If $F$ is a friend of $14$ divisible by $3$ or $5$, then $\omega(F) \ge 4$. -/
theorem IsFriendOfFourteen.four_le_cardDistinctFactors_of_three_or_five_dvd {F : ℕ}
    (hF : IsFriendOfFourteen F) (h35 : 3 ∣ F ∨ 5 ∣ F) : 4 ≤ ω F := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  exact hF.four_le_card_primeFactors_of_three_or_five_dvd h35

/-- If $F$ is a friend of $14$ coprime to both $3$ and $5$, then $F$ has at least eight distinct
prime factors. -/
theorem IsFriendOfFourteen.eight_le_card_primeFactors_of_coprime {F : ℕ}
    (hF : IsFriendOfFourteen F) (h3 : Nat.Coprime 3 F) (h5 : Nat.Coprime 5 F) :
    8 ≤ F.primeFactors.card := by
  by_contra! hlt
  have hs : ∀ p ∈ F.primeFactors, Nat.nth Nat.Prime 3 ≤ p := by
    intro p hp
    obtain ⟨hp_odd, h3le⟩ := Nat.odd_and_three_le_of_odd_of_mem_primeFactors hF.odd hp
    have hp_dvd : p ∣ F := Nat.dvd_of_mem_primeFactors hp
    have hp3 : p ≠ 3 := fun h ↦ (Nat.prime_three.coprime_iff_not_dvd.mp h3) (h ▸ hp_dvd)
    have hp5 : p ≠ 5 := fun h ↦ (Nat.prime_five.coprime_iff_not_dvd.mp h5) (h ▸ hp_dvd)
    rw [Nat.nth_prime_three_eq_seven]
    obtain ⟨k, rfl⟩ := hp_odd
    omega
  have hF2 : 2 ≤ F := by have := hF.fourteen_lt; omega
  have hprod_le : (∏ j ∈ Finset.range 7,
      (Nat.nth Nat.Prime (j + 3) : ℚ) / ((Nat.nth Nat.Prime (j + 3) : ℚ) - 1)) ≤
      2800733 / 1658880 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceAdd,
      Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, np5, np6, np7, np8, np9]
    norm_num
  have hF_lt := abundancyEulerProd_lt_rat_of_card_le hF2 (by omega : F.primeFactors.card ≤ 7)
    hs hprod_le
  have hF_val : (F.abundancyIndex : ℝ) = 12 / 7 := by
    rw [hF.abundancyIndex_eq]
    norm_num
  linarith

/-- If $F$ is a friend of $14$ coprime to both $3$ and $5$, then $\omega(F) \ge 8$. -/
theorem IsFriendOfFourteen.eight_le_cardDistinctFactors_of_coprime {F : ℕ}
    (hF : IsFriendOfFourteen F) (h3 : Nat.Coprime 3 F) (h5 : Nat.Coprime 5 F) : 8 ≤ ω F := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  exact hF.eight_le_card_primeFactors_of_coprime h3 h5

/-- Every friend $F$ of $14$ has at least four distinct prime factors. -/
theorem IsFriendOfFourteen.four_le_card_primeFactors {F : ℕ} (hF : IsFriendOfFourteen F) :
    4 ≤ F.primeFactors.card := by
  by_cases h3 : 3 ∣ F
  · exact hF.four_le_card_primeFactors_of_three_or_five_dvd (Or.inl h3)
  · by_cases h5 : 5 ∣ F
    · exact hF.four_le_card_primeFactors_of_three_or_five_dvd (Or.inr h5)
    · have hc3 : Nat.Coprime 3 F := Nat.prime_three.coprime_iff_not_dvd.mpr h3
      have hc5 : Nat.Coprime 5 F := Nat.prime_five.coprime_iff_not_dvd.mpr h5
      exact (by omega : 8 ≤ F.primeFactors.card → 4 ≤ F.primeFactors.card)
        (hF.eight_le_card_primeFactors_of_coprime hc3 hc5)

/-- No prime divisor $p$ of a friend $F$ of $14$ can reach or exceed $1.4 \sqrt{F}$. -/
theorem IsFriendOfFourteen.prime_dvd_lt_mul_sqrt {F p : ℕ} (hF : IsFriendOfFourteen F)
    (hp : p.Prime) (hpF : p ∣ F) : (p : ℝ) < (1.4 : ℝ) * Real.sqrt F := by
  have hp_mem : p ∈ F.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpF, hF.ne_zero⟩
  have hp2_le_sig : p ^ 2 ≤ σ 1 F := by
    by_cases hp7 : p = 7
    · subst hp7
      obtain ⟨b, hb_pos, hb_exact⟩ := hF.exists_seven_pow_two_mul_exact_dvd
      have h7_fac : F.factorization 7 = 2 * b :=
        (Nat.isExactDivisor_prime_pow_iff_factorization_eq Nat.prime_seven (by omega)
          hF.ne_zero).mp hb_exact
      have h7_sq : 7 ^ 2 ∣ F :=
        (Nat.prime_seven.pow_dvd_iff_le_factorization hF.ne_zero).mpr (by omega)
      have h49 : 49 ≤ F := Nat.le_of_dvd hF.pos h7_sq
      have h7sig := hF.seven_mul_sigma_one_eq
      omega
    · set a := F.factorization p
      have ha_pos : 1 ≤ a :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization F ▸ hp_mem))
      have hpa_dvd_F : p ^ a ∣ F :=
        (hp.pow_dvd_iff_le_factorization hF.ne_zero).mpr le_rfl
      have hcop7 : Nat.Coprime (p ^ a) 7 :=
        (hp.coprime_iff_not_dvd.mpr fun hd ↦
          hp7 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).mp hd)).pow_left a
      have hpa_dvd_sig : p ^ a ∣ σ 1 F := by
        have hpa_dvd_12F : p ^ a ∣ 7 * σ 1 F := by
          rw [hF.seven_mul_sigma_one_eq]
          exact hpa_dvd_F.trans (dvd_mul_left F 12)
        exact hcop7.dvd_of_dvd_mul_left hpa_dvd_12F
      have hsig_dvd_sig : σ 1 (p ^ a) ∣ σ 1 F :=
        Nat.sigma_one_prime_pow_factorization_dvd hp_mem
      have hcop_sig : Nat.Coprime (p ^ a) (σ 1 (p ^ a)) :=
        (hp.coprime_sigma_one_pow a).pow_left a
      have hmul_dvd : p ^ a * σ 1 (p ^ a) ∣ σ 1 F :=
        hcop_sig.mul_dvd_of_dvd_of_dvd hpa_dvd_sig hsig_dvd_sig
      have hsig_pos : 0 < σ 1 F := ArithmeticFunction.sigma_pos 1 F hF.ne_zero
      have hmul_le : p ^ a * σ 1 (p ^ a) ≤ σ 1 F := Nat.le_of_dvd hsig_pos hmul_dvd
      have hp_le_pa : p ≤ p ^ a := le_self_pow₀ hp.one_le (by omega)
      have hp_le_sig : p ≤ σ 1 (p ^ a) := by
        rw [ArithmeticFunction.sigma_one_apply]
        exact hp_le_pa.trans (Finset.single_le_sum (f := fun d : ℕ ↦ d)
          (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self _ (pow_ne_zero a hp.ne_zero)))
      calc p ^ 2 = p * p := sq p
        _ ≤ p ^ a * σ 1 (p ^ a) := Nat.mul_le_mul hp_le_pa hp_le_sig
        _ ≤ σ 1 F := hmul_le
  have hp2_real : (p : ℝ) ^ 2 ≤ (12 / 7 : ℝ) * (F : ℝ) := by
    have hp2_r : (p : ℝ) ^ 2 ≤ (σ 1 F : ℝ) := by exact_mod_cast hp2_le_sig
    have h7sig_r : (7 : ℝ) * (σ 1 F : ℝ) = (12 : ℝ) * (F : ℝ) := by
      exact_mod_cast hF.seven_mul_sigma_one_eq
    linarith
  have hF_pos_r : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr hF.pos
  have hsq_lt : (p : ℝ) ^ 2 < ((1.4 : ℝ) * Real.sqrt F) ^ 2 := by
    calc (p : ℝ) ^ 2 ≤ (12 / 7 : ℝ) * (F : ℝ) := hp2_real
      _ < (1.4 : ℝ) ^ 2 * (F : ℝ) := mul_lt_mul_of_pos_right (by norm_num) hF_pos_r
      _ = (1.4 : ℝ) ^ 2 * (Real.sqrt F) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg F)]
      _ = ((1.4 : ℝ) * Real.sqrt F) ^ 2 := by ring
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

/-- No prime divisor $p$ of a friend $F$ of $14$ can exceed $1.4 \sqrt{F}$. -/
theorem IsFriendOfFourteen.prime_dvd_le_mul_sqrt {F p : ℕ} (hF : IsFriendOfFourteen F)
    (hp : p.Prime) (hpF : p ∣ F) : (p : ℝ) ≤ (1.4 : ℝ) * Real.sqrt F :=
  (hF.prime_dvd_lt_mul_sqrt hp hpF).le

end StructuralProperties

end Papers.arxiv_2503_11694
