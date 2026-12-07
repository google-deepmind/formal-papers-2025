module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, "Divisibility and Sequence
   Properties of $\sigma^+$ and $\varphi^+$", arXiv:2508.11660 (v2),
   https://arxiv.org/abs/2508.11660v2, DOI: https://doi.org/10.7546/nntdm.2025.31.4.899-907.
   Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.PrimePowerShift
public import Mathlib.NumberTheory.FactorisationProperties

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divisibility and Abundancy Bounds for $\sigma$ and $\sigma^+$

This module formalizes the sum-of-divisors and prime-power-shifted sum-of-divisors divisibility
theorems and abundancy index bounds from Section 2 of Sagar Mandal,
*"Divisibility and Sequence Properties of $\sigma^+$ and $\varphi^+$"* (`arXiv:2508.11660v2`).

## Main declarations

- `Papers.arxiv_2508_11660.sigma_prime_add_one_dvd`,
  `Papers.arxiv_2508_11660.not_add_one_dvd_sigma_prime_mul`,
  `Papers.arxiv_2508_11660.sigma_twenty_eq`: introductory divisibility observations for
  $\sigma(n)$ at primes, products of two primes, and $n = 20 = 2^2 \cdot 5$.
- `Papers.arxiv_2508_11660.sigma_eq_two_mul_add_one_of_prime_sq_mul_prime`,
  `Papers.arxiv_2508_11660.sigma_eq_two_mul_add_one_of_prime_sq_mul_prime_iff`: characterization
  of $(p, q) = (2, 5)$ among primes solving $\sigma(p^2 q) = 2(p^2 q + 1)$.
- `Papers.arxiv_2508_11660.not_add_one_dvd_sigmaPlus_prime`,
  `Papers.arxiv_2508_11660.not_add_one_dvd_sigmaPlus_prime_mul`: non-divisibility
  $(p + 1) \nmid \sigma^+(p)$ and $(pq + 1) \nmid \sigma^+(pq)$ for all primes $p, q$.
- `Papers.arxiv_2508_11660.sigmaPlus_ne_two_mul_add_one_prime_sq_mul_prime`: impossibility of
  $\sigma^+(p^2 q) = 2(p^2 q + 1)$ for all primes $p, q$.
- `Papers.arxiv_2508_11660.abundancyIndex_bounds_sigmaPlus`,
  `Papers.arxiv_2508_11660.abundancyIndex_bounds_sigmaPlus_prod`: the double inequality
  $\frac{1}{2} I(n) < \frac{\sigma^+(n)}{n + 1} < 2^{\omega(n)} I(n)$ for every integer $n > 1$
  and for explicit prime-power factorizations $n = p_1^{r_1} \cdots p_r^{r_r}$ ($r \ge 1$).

## Source correspondence

- `main.tex` (`arXiv:2508.11660v2`):
  - Section 2, lines 94--113: `sigma_prime_add_one_dvd`, `not_add_one_dvd_sigma_prime_mul`,
    `sigma_twenty_eq`, `twenty_one_dvd_sigma_twenty`.
  - Theorem (`\label{thm2}`, lines 114--131): `sigma_eq_two_mul_add_one_of_prime_sq_mul_prime`,
    `sigma_eq_two_mul_add_one_of_prime_sq_mul_prime_iff`.
  - Section 2, line 135: `not_add_one_dvd_sigmaPlus_prime`.
  - Theorem (lines 136--158): `not_add_one_dvd_sigmaPlus_prime_mul`.
  - Theorem (lines 160--175): `sigmaPlus_ne_two_mul_add_one_prime_sq_mul_prime`.
  - Theorem (lines 176--189): `abundancyIndex_bounds_sigmaPlus`,
    `abundancyIndex_bounds_sigmaPlus_prod`.
-/

public section

namespace Papers.arxiv_2508_11660

section Helpers

private lemma sigma_one_prime_eq {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [← pow_one p, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_comm]

private lemma sigma_one_prime_sq_eq {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ 2) = 1 + p + p ^ 2 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_assoc]

private lemma sigma_one_prime_cube_eq {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ 3) = 1 + p + p ^ 2 + p ^ 3 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_assoc]

private lemma sigmaPlus_prime_sq_eq {p : ℕ} (hp : p.Prime) :
    (p ^ 2).sigmaPlus = 2 + p + p ^ 2 := by
  rw [Nat.sigmaPlus_prime_pow hp (by decide : 0 < 2), sigma_one_prime_sq_eq hp]
  omega

private lemma sigmaPlus_prime_cube_eq {p : ℕ} (hp : p.Prime) :
    (p ^ 3).sigmaPlus = 2 + p + p ^ 2 + p ^ 3 := by
  rw [Nat.sigmaPlus_prime_pow hp (by decide : 0 < 3), sigma_one_prime_cube_eq hp]
  omega

private lemma abundancyIndex_eq_sigma_one_div (n : ℕ) :
    n.abundancyIndex = (ArithmeticFunction.sigma 1 n : ℚ) / (n : ℚ) := by
  simp [Nat.abundancyIndex, ArithmeticFunction.sigma_apply]

private lemma primeFactors_finset_prod_prime_pow {ι : Type*} (s : Finset ι) {p e : ι → ℕ}
    (hp : ∀ j ∈ s, (p j).Prime) (he : ∀ j ∈ s, 1 ≤ e j) (hinj : Set.InjOn p s) :
    (∏ j ∈ s, p j ^ e j).primeFactors = s.image p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcop : (p a ^ e a).Coprime (∏ j ∈ s, p j ^ e j) := by
      refine Nat.Coprime.prod_right fun b hb ↦ ?_
      refine ((Nat.coprime_primes (hp a (Finset.mem_insert_self a s))
        (hp b (Finset.mem_insert_of_mem hb))).2 ?_).pow _ _
      intro heq
      exact ha (hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) heq ▸ hb)
    rw [Finset.prod_insert ha, hcop.primeFactors_mul, Finset.image_insert,
      Nat.primeFactors_prime_pow (by have := he a (Finset.mem_insert_self a s); omega)
        (hp a (Finset.mem_insert_self a s)),
      ih (fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ he j (Finset.mem_insert_of_mem hj))
        (hinj.mono (Finset.subset_insert a s))]
    ext q
    simp

end Helpers

/-- For every prime $p$, $p + 1 \mid \sigma(p)$. -/
theorem sigma_prime_add_one_dvd {p : ℕ} (hp : p.Prime) :
    p + 1 ∣ ArithmeticFunction.sigma 1 p := by
  rw [sigma_one_prime_eq hp]

/-- For all primes $p, q$, $pq + 1 \nmid \sigma(pq)$. -/
theorem not_add_one_dvd_sigma_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ¬ (p * q + 1 ∣ ArithmeticFunction.sigma 1 (p * q)) := by
  by_cases hpq : p = q
  · subst hpq
    rw [← sq, sigma_one_prime_sq_eq hp]
    rintro ⟨k, hk⟩
    have hp2 : 2 ≤ p := hp.two_le
    rcases k with _ | _ | k
    · omega
    · omega
    · nlinarith
  · have hcop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_prime_eq hp, sigma_one_prime_eq hq]
    rintro ⟨k, hk⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    rcases k with _ | _ | k
    · nlinarith
    · nlinarith
    · have hge2 : (p * q + 1) * 2 ≤ (p * q + 1) * (k + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have hpos : 1 ≤ (p - 1) * (q - 1) :=
        Nat.mul_le_mul (show 1 ≤ p - 1 by omega) (show 1 ≤ q - 1 by omega)
      zify [show 1 ≤ p by omega, show 1 ≤ q by omega] at hk hge2 hpos
      linarith

/-- At $n = 20 = 2^2 \cdot 5$, $\sigma(20) = 2(20 + 1) = 42$. -/
theorem sigma_twenty_eq : ArithmeticFunction.sigma 1 20 = 2 * (20 + 1) := by
  have h20 : (20 : ℕ) = 2 ^ 2 * 5 := by norm_num
  have hcop : (2 ^ 2 : ℕ).Coprime 5 := by decide
  rw [h20, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    sigma_one_prime_sq_eq Nat.prime_two, sigma_one_prime_eq Nat.prime_five]
  norm_num

/-- In particular, $20 + 1 \mid \sigma(20)$. -/
theorem twenty_one_dvd_sigma_twenty : 20 + 1 ∣ ArithmeticFunction.sigma 1 20 :=
  ⟨2, sigma_twenty_eq⟩

/-- If $\sigma(n) = 2(n + 1)$ holds for $n = p^2 q$ with $p, q$ prime, then $p = 2$ and $q = 5$. -/
theorem sigma_eq_two_mul_add_one_of_prime_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : ArithmeticFunction.sigma 1 (p ^ 2 * q) = 2 * (p ^ 2 * q + 1)) :
    p = 2 ∧ q = 5 := by
  by_cases hpq : p = q
  · subst hpq
    have hcube : p ^ 2 * p = p ^ 3 := by ring
    rw [hcube, sigma_one_prime_cube_eq hp] at h
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  · have hcop : (p ^ 2).Coprime q := ((Nat.coprime_primes hp hq).2 hpq).pow_left 2
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_prime_sq_eq hp, sigma_one_prime_eq hq] at h
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hZ : ((p : ℤ) ^ 2 - (p : ℤ) - 1) * ((q : ℤ) - 1) = 2 * (p : ℤ) := by
      zify at h
      linarith
    have hquad : p ^ 2 ≤ 3 * p + 1 := by
      have hp1 : (1 : ℤ) ≤ (p : ℤ) ^ 2 - (p : ℤ) - 1 := by nlinarith
      have hq1 : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
      have hle : ((p : ℤ) ^ 2 - (p : ℤ) - 1) * 1 ≤
          ((p : ℤ) ^ 2 - (p : ℤ) - 1) * ((q : ℤ) - 1) :=
        mul_le_mul_of_nonneg_left hq1 (by omega)
      zify
      linarith
    have hp_le3 : p ≤ 3 := by
      by_contra! hgt
      nlinarith
    interval_cases p
    · refine ⟨rfl, ?_⟩
      omega
    · exfalso
      omega

/-- For primes $p, q$, $\sigma(p^2 q) = 2(p^2 q + 1)$ holds if and only if $p = 2$ and $q = 5$. -/
theorem sigma_eq_two_mul_add_one_of_prime_sq_mul_prime_iff {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) :
    ArithmeticFunction.sigma 1 (p ^ 2 * q) = 2 * (p ^ 2 * q + 1) ↔ p = 2 ∧ q = 5 := by
  refine ⟨sigma_eq_two_mul_add_one_of_prime_sq_mul_prime hp hq, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact sigma_twenty_eq

/-- For every prime $p$, $\sigma^+(p) = p + 2$, so $p + 1 \nmid \sigma^+(p)$. -/
theorem not_add_one_dvd_sigmaPlus_prime {p : ℕ} (hp : p.Prime) :
    ¬ (p + 1 ∣ p.sigmaPlus) := by
  rw [Nat.sigmaPlus_prime hp]
  rintro ⟨k, hk⟩
  have hp2 : 2 ≤ p := hp.two_le
  rcases k with _ | _ | k
  · omega
  · omega
  · nlinarith

/-- For any primes $p, q$, $pq + 1 \nmid \sigma^+(pq)$. -/
theorem not_add_one_dvd_sigmaPlus_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ¬ (p * q + 1 ∣ (p * q).sigmaPlus) := by
  by_cases hpq : p = q
  · subst hpq
    rw [← sq, sigmaPlus_prime_sq_eq hp]
    rintro ⟨k, hk⟩
    have hp2 : 2 ≤ p := hp.two_le
    rcases k with _ | _ | k
    · omega
    · omega
    · nlinarith
  · have hcop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
    rw [Nat.sigmaPlus_mul hcop, Nat.sigmaPlus_prime hp, Nat.sigmaPlus_prime hq]
    rintro ⟨k, hk⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hpq6 : 6 ≤ p * q := by
      rcases eq_or_ne p 2 with rfl | hp2'
      · have hq3 : 3 ≤ q := Nat.lt_of_le_of_ne hq2 hpq
        omega
      · have hp3 : 3 ≤ p := Nat.lt_of_le_of_ne hp2 (Ne.symm hp2')
        nlinarith
    rcases k with _ | _ | _ | k
    · nlinarith
    · nlinarith
    · have hodd : (p - 2) * (q - 2) = 6 := by
        zify [hp2, hq2] at hk ⊢
        linarith
      have hp_ne2 : p ≠ 2 := by
        rintro rfl
        simp at hodd
      have hq_ne2 : q ≠ 2 := by
        rintro rfl
        simp at hodd
      have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
      have hq_odd : Odd q := hq.odd_of_ne_two hq_ne2
      have hprod_odd : Odd ((p - 2) * (q - 2)) := by
        rcases hp_odd with ⟨a, rfl⟩
        rcases hq_odd with ⟨b, rfl⟩
        have ha : 1 ≤ a := by omega
        have hb : 1 ≤ b := by omega
        have ha_eq : 2 * a + 1 - 2 = 2 * (a - 1) + 1 := by omega
        have hb_eq : 2 * b + 1 - 2 = 2 * (b - 1) + 1 := by omega
        refine ⟨2 * (a - 1) * (b - 1) + (a - 1) + (b - 1), ?_⟩
        rw [ha_eq, hb_eq]
        ring
      rw [hodd] at hprod_odd
      exact Nat.not_odd_iff_even.mpr (by decide : Even 6) hprod_odd
    · have hge3 : (p * q + 1) * 3 ≤ (p * q + 1) * (k + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith

/-- For any primes $p, q$, $\sigma^+(p^2 q) \neq 2(p^2 q + 1)$. -/
theorem sigmaPlus_ne_two_mul_add_one_prime_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p ^ 2 * q).sigmaPlus ≠ 2 * (p ^ 2 * q + 1) := by
  intro h
  by_cases hpq : p = q
  · subst hpq
    have hcube : p ^ 2 * p = p ^ 3 := by ring
    rw [hcube, sigmaPlus_prime_cube_eq hp] at h
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  · have hcop : (p ^ 2).Coprime q := ((Nat.coprime_primes hp hq).2 hpq).pow_left 2
    rw [Nat.sigmaPlus_mul hcop, sigmaPlus_prime_sq_eq hp, Nat.sigmaPlus_prime hq] at h
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hZ : ((p : ℤ) ^ 2 - (p : ℤ) - 2) * ((q : ℤ) - 2) = 4 * (p : ℤ) + 6 := by
      zify at h
      linarith
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      norm_num at hZ
    have hp3 : 3 ≤ p := Nat.lt_of_le_of_ne hp2 (Ne.symm hp_ne2)
    have hquad : p ^ 2 ≤ 5 * p + 8 := by
      have hp1 : (1 : ℤ) ≤ (p : ℤ) ^ 2 - (p : ℤ) - 2 := by nlinarith
      have hq_ne2 : q ≠ 2 := by
        rintro rfl
        norm_num at hZ
        linarith [show (0 : ℤ) ≤ (p : ℤ) by positivity]
      have hq1 : (1 : ℤ) ≤ (q : ℤ) - 2 := by
        have hq3 : (3 : ℤ) ≤ (q : ℤ) := by
          exact_mod_cast Nat.lt_of_le_of_ne hq2 (Ne.symm hq_ne2)
        linarith
      have hle : ((p : ℤ) ^ 2 - (p : ℤ) - 2) * 1 ≤
          ((p : ℤ) ^ 2 - (p : ℤ) - 2) * ((q : ℤ) - 2) :=
        mul_le_mul_of_nonneg_left hq1 (by nlinarith)
      zify
      linarith
    have hp_le6 : p ≤ 6 := by
      by_contra! hgt
      nlinarith
    interval_cases p
    · omega
    · exact absurd hp (by decide)
    · omega
    · exact absurd hp (by decide)

/-- For every integer $n > 1$ with $r = \omega(n)$ distinct prime factors and abundancy index
$I(n) = \sigma(n)/n$,
$$
  \frac{1}{2} I(n) < \frac{\sigma^+(n)}{n + 1} < 2^r I(n).
$$ -/
theorem abundancyIndex_bounds_sigmaPlus {n : ℕ} (hn : 1 < n) :
    (1 / 2 : ℚ) * n.abundancyIndex < (n.sigmaPlus : ℚ) / ((n : ℚ) + 1) ∧
      (n.sigmaPlus : ℚ) / ((n : ℚ) + 1) <
        (2 : ℚ) ^ n.primeFactors.card * n.abundancyIndex := by
  rw [abundancyIndex_eq_sigma_one_div]
  have hn_gt1 : (1 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hn_pos : (0 : ℚ) < (n : ℚ) := by linarith
  have hn1_pos : (0 : ℚ) < (n : ℚ) + 1 := by linarith
  have h2n_pos : (0 : ℚ) < 2 * (n : ℚ) := by linarith
  have hsig_pos : (0 : ℚ) < (ArithmeticFunction.sigma 1 n : ℚ) := by
    have h0 : n ≠ 0 := by omega
    have h1 : 0 < ArithmeticFunction.sigma 1 n := by
      simp only [ArithmeticFunction.sigma_apply, pow_one]
      exact Finset.sum_pos (fun _ hd ↦ Nat.pos_of_mem_divisors hd)
        ⟨1, Nat.one_mem_divisors.mpr h0⟩
    exact_mod_cast h1
  have hsig_lt : (ArithmeticFunction.sigma 1 n : ℚ) < (n.sigmaPlus : ℚ) := by
    exact_mod_cast Nat.sigma_lt_sigmaPlus hn
  have hsigPlus_lt : (n.sigmaPlus : ℚ) <
      (2 : ℚ) ^ n.primeFactors.card * (ArithmeticFunction.sigma 1 n : ℚ) := by
    exact_mod_cast Nat.sigmaPlus_lt_two_pow_mul_sigma hn
  refine ⟨?_, ?_⟩
  · have h1 : (1 / 2 : ℚ) * ((ArithmeticFunction.sigma 1 n : ℚ) / (n : ℚ)) =
        (ArithmeticFunction.sigma 1 n : ℚ) / (2 * (n : ℚ)) := by ring
    rw [h1]
    have h2 : (ArithmeticFunction.sigma 1 n : ℚ) / (2 * (n : ℚ)) <
        (ArithmeticFunction.sigma 1 n : ℚ) / ((n : ℚ) + 1) := by
      rw [div_lt_div_iff₀ h2n_pos hn1_pos]
      exact mul_lt_mul_of_pos_left (by linarith) hsig_pos
    have h3 : (ArithmeticFunction.sigma 1 n : ℚ) / ((n : ℚ) + 1) <
        (n.sigmaPlus : ℚ) / ((n : ℚ) + 1) :=
      div_lt_div_of_pos_right hsig_lt hn1_pos
    exact lt_trans h2 h3
  · have h1 : (n.sigmaPlus : ℚ) / ((n : ℚ) + 1) < (n.sigmaPlus : ℚ) / (n : ℚ) := by
      have hsp_pos : (0 : ℚ) < (n.sigmaPlus : ℚ) := lt_trans hsig_pos hsig_lt
      rw [div_lt_div_iff₀ hn1_pos hn_pos]
      exact mul_lt_mul_of_pos_left (by linarith) hsp_pos
    have h2 : (n.sigmaPlus : ℚ) / (n : ℚ) <
        (2 : ℚ) ^ n.primeFactors.card * ((ArithmeticFunction.sigma 1 n : ℚ) / (n : ℚ)) := by
      rw [← mul_div_assoc]
      exact div_lt_div_of_pos_right hsigPlus_lt hn_pos
    exact lt_trans h1 h2

/-- Indexed prime-power factorization corollary of `abundancyIndex_bounds_sigmaPlus`: if
$n = \prod_{j=1}^r p_j^{e_j}$ for $r \ge 1$ distinct primes $p_j$ and exponents $e_j \ge 1$, then
$$
  \frac{1}{2} I(n) < \frac{\sigma^+(n)}{n + 1} < 2^r I(n).
$$ -/
theorem abundancyIndex_bounds_sigmaPlus_prod {r : ℕ} (hr : 0 < r) {p e : Fin r → ℕ}
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) (he : ∀ j, 1 ≤ e j) :
    let n := ∏ j, p j ^ e j
    (1 / 2 : ℚ) * n.abundancyIndex < (n.sigmaPlus : ℚ) / ((n : ℚ) + 1) ∧
      (n.sigmaPlus : ℚ) / ((n : ℚ) + 1) < (2 : ℚ) ^ r * n.abundancyIndex := by
  intro n
  have hpf : n.primeFactors = Finset.univ.image p :=
    primeFactors_finset_prod_prime_pow Finset.univ (fun j _ ↦ hp j) (fun j _ ↦ he j) hinj.injOn
  have hcard : n.primeFactors.card = r := by
    rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hn1 : 1 < n := by
    obtain ⟨j₀⟩ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    have hge : p j₀ ^ e j₀ ≤ n := by
      have hpos : ∀ j, 0 < p j ^ e j := fun j ↦ pow_pos (hp j).pos _
      calc
        p j₀ ^ e j₀ = ∏ j ∈ ({j₀} : Finset (Fin r)), p j ^ e j := by simp
        _ ≤ ∏ j ∈ Finset.univ, p j ^ e j :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
            fun j _ _ ↦ hpos j
    have hpj : 2 ≤ p j₀ ^ e j₀ := by
      calc
        2 ≤ p j₀ := (hp j₀).two_le
        _ = p j₀ ^ 1 := (pow_one _).symm
        _ ≤ p j₀ ^ e j₀ := Nat.pow_le_pow_right (hp j₀).pos (he j₀)
    omega
  rw [← hcard]
  exact abundancyIndex_bounds_sigmaPlus hn1

end Papers.arxiv_2508_11660
