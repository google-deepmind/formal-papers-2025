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

public import PaperLib.NumberTheory.Diophantine.PalindromicDigits.Goormaghtigh
public import Papers.arxiv_2505_08160.Defs

import PaperLib.NumberTheory.ArithmeticFunction.Quasiperfect.LowerBounds
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Odd Kalita–Saikia Near Superperfect Numbers, Norton-Type Functions, and Goormaghtigh Consequences

Prime-factor bounds, modified abundancy inequalities, Norton and Kalita–Norton–Saikia function
evaluations, Goormaghtigh collision consequences, and empirical benchmarks for Kalita–Saikia
numbers in Section 1–2 of Satvik Beri and Joshua Zelinsky, *"On near superperfect numbers, the
Goormaghtigh conjecture, and Mertens' theorem"* (`arXiv:2505.08160v1`, `main.tex` lines 95–252,
272–287).

## Main declarations

- Modified abundancy bounds: `odd_prime_sigma_div_le_prod`, `odd_prime_sigma_div_lt_prod`,
  `IsKalitaSaikiaNumber.sigma_sigma_div_le_of_odd`,
  `IsKalitaSaikiaNumber.sigma_sigma_div_lt_of_odd`.
- Prime-factor & smallest-prime bounds:
  `odd_nearSuperperfect_prime_sigma_three_le_and_first_eq_three`,
  `odd_nearSuperperfect_prime_sigma_first_eq_three_of_mem`,
  `odd_kalitaSaikia_nearSuperperfect_three_le_card_primeFactors_and_minFac`.
- Euler-product & Norton bounds: `sigma_one_div_eq_prod_primeFactors_iff`,
  `nortonFn_le_card_primeFactors_of_odd`.
- Evaluations & comparisons: `nortonFn_two`, `kalitaSaikiaFn_two`,
  `kalitaSaikiaFn_two_lt_nortonFn_two`, `nortonFn_three`, `kalitaSaikiaFn_three`,
  `kalitaSaikiaFn_three_ne_five`, `kalitaSaikiaFn_three_lt_nortonFn_three`,
  `kalitaSaikiaFourFn_two`, `kalitaSaikiaFourFn_two_eq_nortonFn_two`,
  `kalitaSaikiaFourFn_three`, `kalitaSaikiaFourFn_three_eq_nortonFn_three`.
- Squareness, collisions, Goormaghtigh implication & fourth-power bounds (using Yuan's `m = 3`
  Goormaghtigh theorem for the fourth-power and `7`-prime bounds):
  `odd_kalitaSaikia_nearSuperperfect_isSquare_sigma`,
  `odd_kalitaSaikia_nearSuperperfect_exists_sigma_collision`,
  `noOddKalitaSaikiaNearSuperperfect_of_goormaghtigh`,
  `odd_kalitaSaikia_nearSuperperfect_four_le_factorization`,
  `odd_kalitaSaikia_nearSuperperfect_pow_four_dvd`,
  `IsKalitaSaikiaNumber.sigma_sigma_div_le_of_pow_four_dvd`,
  `IsKalitaSaikiaNumber.sigma_sigma_div_lt_of_pow_four_dvd`,
  `odd_kalitaSaikia_nearSuperperfect_seven_le_card_primeFactors_of_not_three_dvd`.
- Witnesses & OEIS A337343 benchmarks: `isKalitaSaikiaNumber_65025`,
  `isKalitaSaikiaNumber_1750329_and_pow_four_dvd`, `isKalitaSaikiaNumber_pair_two_apart`,
  `oeisA337343Fn_mul`, `le_oeisA337343Fn_sigma_one_of_mem_initial_finset`.

## Source correspondence

`arXiv:2505.08160v1` (`main.tex`):
- Theorem 3 (`\label{strong version of KS1}`, `main.tex` lines 97–101, 123–168):
  `odd_nearSuperperfect_prime_sigma_three_le_and_first_eq_three`,
  `odd_nearSuperperfect_prime_sigma_first_eq_three_of_mem`,
  `odd_kalitaSaikia_nearSuperperfect_three_le_card_primeFactors_and_minFac`.
- Lemma 4 (`\label{Modified abundance lemma}`, `main.tex` lines 110–121):
  `odd_prime_sigma_div_le_prod`, `odd_prime_sigma_div_lt_prod`,
  `IsKalitaSaikiaNumber.sigma_sigma_div_le_of_odd`,
  `IsKalitaSaikiaNumber.sigma_sigma_div_lt_of_odd`.
- `\label{classic upper bound on sigma}` & Norton bound (`main.tex` lines 171–180):
  `Nat.sigma_one_div_le_prod_primeFactors`, `sigma_one_div_eq_prod_primeFactors_iff`,
  `nortonFn_le_card_primeFactors_of_odd`.
- Evaluations (`main.tex` lines 185, 231, 241): `nortonFn_two`, `kalitaSaikiaFn_two`,
  `kalitaSaikiaFn_two_lt_nortonFn_two`, `nortonFn_three`, `kalitaSaikiaFn_three`,
  `kalitaSaikiaFn_three_ne_five`, `kalitaSaikiaFn_three_lt_nortonFn_three`,
  `kalitaSaikiaFourFn_two_eq_nortonFn_two`, `kalitaSaikiaFourFn_three_eq_nortonFn_three`.
- Squareness, collisions, Goormaghtigh implication & Theorem 9 (`main.tex` lines 194–215):
  `odd_kalitaSaikia_nearSuperperfect_isSquare_sigma`,
  `odd_kalitaSaikia_nearSuperperfect_exists_sigma_collision`,
  `noOddKalitaSaikiaNearSuperperfect_of_goormaghtigh`,
  `odd_kalitaSaikia_nearSuperperfect_four_le_factorization`,
  `odd_kalitaSaikia_nearSuperperfect_pow_four_dvd`.
- Lemma 10 (`\label{upper bound for sigma sigma for KS numbers with 4th power}`) & Proposition 11
  (`main.tex` lines 218–224): `IsKalitaSaikiaNumber.sigma_sigma_div_le_of_pow_four_dvd`,
  `IsKalitaSaikiaNumber.sigma_sigma_div_lt_of_pow_four_dvd`,
  `odd_kalitaSaikia_nearSuperperfect_seven_le_card_primeFactors_of_not_three_dvd`.
- Pairs `2` apart & OEIS A337343 (`main.tex` lines 274–286):
  `isKalitaSaikiaNumber_pair_two_apart`, `oeisA337343Fn_mul`,
  `le_oeisA337343Fn_sigma_one_of_mem_initial_finset`.

## Formalization notes

Two minor statement discrepancies in Section 1–2 of `arXiv:2505.08160v1` are noted:
1. In Theorem 3 (`\label{strong version of KS1}`, `main.tex` line 100), `"if k=3, k+3 or k=5"` is a
   typographical slip for `"if k=3, k=4, or k=5"` (`k ≤ 5`, `main.tex` line 166).
2. On `main.tex` line 185, `"a(3) > KS(3) = 5"` has an off-by-one value for `KS(3)`: the `5`-prime
   product over `5, 7, 11, 13, 17` is `< 2` (`main.tex` line 167), whereas including `19` exceeds
   `2`, giving `kalitaSaikiaFn 3 = 6 < 7 = nortonFn 3` (`kalitaSaikiaFn_three`,
   `kalitaSaikiaFn_three_ne_five`, `kalitaSaikiaFn_three_lt_nortonFn_three`).
-/

@[expose] public section

namespace Papers.arxiv_2505_08160

open Nat Finset
open scoped ArithmeticFunction.sigma

/-! ### 1. Submultiplicativity of `σ 1` and Modified Abundancy Upper Bounds -/

section ModifiedAbundancyBounds

private lemma sigma_one_mul_le (a b : ℕ) : σ 1 (a * b) ≤ σ 1 a * σ 1 b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply]
  let f : ℕ → ℕ × ℕ := fun d ↦ (d.gcd a, d / d.gcd a)
  have hsub : (a * b).divisors.image f ⊆ a.divisors ×ˢ b.divisors := fun p hp ↦ by
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hp
    have hg_pos : 0 < d.gcd a := Nat.gcd_pos_of_pos_left a (pos_of_mem_divisors hd)
    have hmul_dvd : d.gcd a * (d / d.gcd a) ∣ d.gcd a * (a / d.gcd a * b) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a), ← mul_assoc,
        Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)]
      exact dvd_of_mem_divisors hd
    exact mem_product.mpr ⟨mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩, mem_divisors.mpr
      ⟨(Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_left
        ((Nat.mul_dvd_mul_iff_left hg_pos).mp hmul_dvd), hb⟩⟩
  have hinj : Set.InjOn f (a * b).divisors := fun d₁ _ d₂ _ hfeq ↦ by
    rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ a),
      show d₁.gcd a * (d₁ / d₁.gcd a) = (f d₁).1 * (f d₁).2 from rfl, hfeq,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ a)]
  calc ∑ d ∈ (a * b).divisors, d
      = ∑ d ∈ (a * b).divisors, (f d).1 * (f d).2 :=
        sum_congr rfl fun d _ ↦ (Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)).symm
    _ = ∑ p ∈ (a * b).divisors.image f, p.1 * p.2 :=
        (sum_image (f := fun p : ℕ × ℕ ↦ p.1 * p.2) hinj).symm
    _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, p.1 * p.2 := sum_le_sum_of_subset hsub
    _ = (∑ x ∈ a.divisors, x) * ∑ y ∈ b.divisors, y := by
        rw [sum_product, sum_mul]; exact sum_congr rfl fun x _ ↦ (mul_sum _ _ x).symm

private lemma sigma_one_prod_le {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    σ 1 (∏ i ∈ s, g i) ≤ ∏ i ∈ s, σ 1 (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [prod_cons, prod_cons]
    exact (sigma_one_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

private lemma sigma_sigma_prime_pow_div_lt {p a m : ℕ} (hp : p.Prime)
    (hσ : (σ 1 (p ^ a)).Prime) (hma : m ≤ a) :
    (σ 1 (σ 1 (p ^ a)) : ℝ) / ((p ^ a : ℕ) : ℝ) <
      (p : ℝ) / ((p : ℝ) - 1) + 1 / (p : ℝ) ^ m := by
  have hσ1 : σ 1 (σ 1 (p ^ a)) = σ 1 (p ^ a) + 1 := by
    simpa using ArithmeticFunction.sigma_prime_pow_succ (j := 1) hσ 0
  have hmul_nat : (p - 1) * σ 1 (p ^ a) + 1 = p * p ^ a := by
    have h1 := mul_pred_sigma_one_prime_pow hp a; have h2 : 1 ≤ p ^ (a + 1) := one_le_pow₀ hp.one_le
    rw [pow_succ'] at h1 h2; omega
  set pr : ℝ := (p : ℝ)
  have hpr2 : 2 ≤ pr := Nat.ofNat_le_cast.mpr hp.two_le
  have hpr_sub : 0 < pr - 1 := by linarith
  have hpa_pos : 0 < pr ^ a := pow_pos (by linarith) a
  have hpm_ne : pr ^ m ≠ 0 := (pow_pos (by linarith) m).ne'
  have hmul_real : (pr - 1) * (σ 1 (σ 1 (p ^ a)) : ℝ) = pr * pr ^ a + pr - 2 := by
    have hcast : ((p - 1 : ℕ) : ℝ) * (σ 1 (p ^ a) : ℝ) + 1 = pr * pr ^ a := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, pr] using
        congr_arg ((↑) : ℕ → ℝ) hmul_nat
    rw [Nat.cast_sub hp.one_le, Nat.cast_one] at hcast
    rw [hσ1, Nat.cast_add, Nat.cast_one]; linarith
  have hsplit : pr ^ a = pr ^ m * pr ^ (a - m) := by rw [← pow_add, Nat.add_sub_of_le hma]
  have hrem : 1 ≤ pr ^ (a - m) := one_le_pow₀ (by linarith)
  rw [Nat.cast_pow, div_lt_iff₀ hpa_pos]
  refine lt_of_mul_lt_mul_left ?_ hpr_sub.le
  have h1 : (pr - 1) * (pr / (pr - 1)) = pr := mul_div_cancel₀ pr hpr_sub.ne'
  have h2 : 1 / pr ^ m * pr ^ a = pr ^ (a - m) := by
    rw [hsplit, one_div, inv_mul_cancel_left₀ hpm_ne]
  have hrhs : (pr - 1) * ((pr / (pr - 1) + 1 / pr ^ m) * pr ^ a) =
      pr * pr ^ a + (pr - 1) * pr ^ (a - m) := by linear_combination h1 * pr ^ a + (pr - 1) * h2
  rw [hmul_real, hrhs]; nlinarith

private lemma sigma_sigma_div_le_prod_primeFactors_step {n : ℕ} (hn0 : n ≠ 0) :
    (σ 1 (σ 1 n) : ℝ) / (n : ℝ) ≤
      ∏ p ∈ n.primeFactors,
        (σ 1 (σ 1 (p ^ n.factorization p)) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) := by
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hn0
  have hle_nat : σ 1 (σ 1 n) ≤ ∏ p ∈ n.primeFactors, σ 1 (σ 1 (p ^ n.factorization p)) := by
    rw [sigma_one_eq_prod_primeFactors hn0]; exact sigma_one_prod_le _ _
  calc (σ 1 (σ 1 n) : ℝ) / (n : ℝ)
      ≤ ((∏ p ∈ n.primeFactors, σ 1 (σ 1 (p ^ n.factorization p)) : ℕ) : ℝ) /
          ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) := by
        rw [hn_prod]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_nat) (Nat.cast_nonneg n)
    _ = ∏ p ∈ n.primeFactors,
          (σ 1 (σ 1 (p ^ n.factorization p)) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Nat.cast_prod, prod_div_distrib]

private lemma sigma_sigma_div_le_prod_primeFactors_aux {n m : ℕ} (hks : IsKalitaSaikiaNumber n)
    (hm : ∀ p ∈ n.primeFactors, m ≤ n.factorization p) :
    (σ 1 (σ 1 n) : ℝ) / (n : ℝ) ≤
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1) + 1 / (p : ℝ) ^ m) :=
  (sigma_sigma_div_le_prod_primeFactors_step hks.pos.ne').trans
    (prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦
      (sigma_sigma_prime_pow_div_lt (prime_of_mem_primeFactors hp)
        ((isKalitaSaikiaNumber_iff_factorization.mp hks).2 p hp) (hm p hp)).le)

private lemma sigma_sigma_div_lt_prod_primeFactors_aux {n m : ℕ} (h1 : 1 < n)
    (hks : IsKalitaSaikiaNumber n) (hm : ∀ p ∈ n.primeFactors, m ≤ n.factorization p) :
    (σ 1 (σ 1 n) : ℝ) / (n : ℝ) <
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1) + 1 / (p : ℝ) ^ m) := by
  obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr h1
  refine (sigma_sigma_div_le_prod_primeFactors_step hks.pos.ne').trans_lt
    (Finset.prod_lt_prod_of_nonempty₀ (fun p hp ↦ ?_) (fun p hp ↦
      sigma_sigma_prime_pow_div_lt (prime_of_mem_primeFactors hp)
        ((isKalitaSaikiaNumber_iff_factorization.mp hks).2 p hp) (hm p hp)) ⟨q, hq⟩)
  have hp_pr := prime_of_mem_primeFactors hp
  have h1 := ArithmeticFunction.sigma_pos 1 _
    (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero (n.factorization p) hp_pr.ne_zero)).ne'
  have h2 := pow_pos hp_pr.pos (n.factorization p)
  positivity

/-- For every odd Kalita–Saikia number `n`,
`σ 1 (σ 1 n) / n ≤ ∏ p ∈ n.primeFactors, (p / (p - 1) + 1 / p ^ 2)`. -/
theorem IsKalitaSaikiaNumber.sigma_sigma_div_le_of_odd {n : ℕ} (ho : Odd n)
    (hks : IsKalitaSaikiaNumber n) :
    (σ 1 (σ 1 n) : ℝ) / (n : ℝ) ≤
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1) + 1 / (p : ℝ) ^ 2) :=
  sigma_sigma_div_le_prod_primeFactors_aux hks fun _ hp ↦ (hks.even_factorization_of_odd ho hp).2
/-- For every odd Kalita–Saikia number `n > 1`,
`σ 1 (σ 1 n) / n < ∏ p ∈ n.primeFactors, (p / (p - 1) + 1 / p ^ 2)`. -/
theorem IsKalitaSaikiaNumber.sigma_sigma_div_lt_of_odd {n : ℕ} (ho : Odd n) (h1 : 1 < n)
    (hks : IsKalitaSaikiaNumber n) :
    (σ 1 (σ 1 n) : ℝ) / (n : ℝ) <
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1) + 1 / (p : ℝ) ^ 2) :=
  sigma_sigma_div_lt_prod_primeFactors_aux h1 hks fun _ hp ↦
    (hks.even_factorization_of_odd ho hp).2

private lemma indexed_isKalitaSaikia_and_primeFactors {k : ℕ} {p a : Fin k → ℕ}
    (hp_pr : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    (hσ_pr : ∀ i, (σ 1 (p i ^ a i)).Prime) :
    ∀ s : Finset (Fin k),
      IsKalitaSaikiaNumber (∏ i ∈ s, p i ^ a i) ∧
        (∏ i ∈ s, p i ^ a i).primeFactors = s.image p := by
  have ha_ne : ∀ i, a i ≠ 0 := fun i ha0 ↦ by
    have := hσ_pr i; rw [ha0, pow_zero] at this; exact this.ne_one rfl
  intro s; induction s using Finset.cons_induction with
  | empty => exact ⟨isKalitaSaikiaNumber_one, by simp⟩
  | cons i t hit ih =>
    have hcop : (p i ^ a i).Coprime (∏ j ∈ t, p j ^ a j) :=
      Coprime.prod_right fun j hj ↦ ((hp_pr i).coprime_iff_not_dvd.mpr fun hd ↦
        hit (hp_inj ((prime_dvd_prime_iff_eq (hp_pr i) (hp_pr j)).mp hd) ▸ hj)).pow _ _
    have hks_i := isKalitaSaikiaNumber_prime_pow (hp_pr i) (ha_ne i) (hσ_pr i)
    rw [prod_cons]; refine ⟨hks_i.mul_of_coprime hcop ih.1, ?_⟩
    rw [primeFactors_mul hks_i.pos.ne' ih.1.pos.ne', primeFactors_prime_pow (ha_ne i) (hp_pr i),
      ih.2, cons_eq_insert, image_insert, singleton_union]

private lemma indexed_minFac_eq_first {n k : ℕ} {p a : Fin k → ℕ} (hn : n = ∏ i, p i ^ a i)
    (hp_pr : ∀ i, (p i).Prime) (hp_mono : StrictMono p)
    (hσ_pr : ∀ i, (σ 1 (p i ^ a i)).Prime) (h0 : 0 < k) : n.minFac = p ⟨0, h0⟩ := by
  have hbundle := indexed_isKalitaSaikia_and_primeFactors hp_pr hp_mono.injective hσ_pr univ
  rw [← hn] at hbundle
  have hp0_dvd : p ⟨0, h0⟩ ∣ n :=
    dvd_of_mem_primeFactors (hbundle.2 ▸ mem_image_of_mem p (mem_univ _))
  have hn1 : n ≠ 1 := fun h1 ↦ (hp_pr ⟨0, h0⟩).ne_one (Nat.dvd_one.mp (h1 ▸ hp0_dvd))
  have hmin_mem : n.minFac ∈ n.primeFactors :=
    mem_primeFactors.mpr ⟨minFac_prime hn1, minFac_dvd n, hbundle.1.pos.ne'⟩
  rw [hbundle.2, mem_image] at hmin_mem; obtain ⟨j, -, hj_eq⟩ := hmin_mem
  exact le_antisymm (minFac_le_of_dvd (hp_pr ⟨0, h0⟩).two_le hp0_dvd)
    (hj_eq ▸ hp_mono.monotone (Fin.le_def.mpr (Nat.zero_le j.1)))

/-- Modified abundancy inequality: if `n = ∏ i, p i ^ a i` is odd with strictly increasing primes
`p i` such that `σ 1 (p i ^ a i)` is prime for every `i`, then
`σ 1 (σ 1 n) / n ≤ ∏ i, (p i / (p i - 1) + 1 / p i ^ 2)`. -/
theorem odd_prime_sigma_div_le_prod {n k : ℕ} {p a : Fin k → ℕ}
    (ho : Odd n) (hn : n = ∏ i, p i ^ a i) (hp_pr : ∀ i, (p i).Prime)
    (hp_mono : StrictMono p) (hσ_pr : ∀ i, (σ 1 (p i ^ a i)).Prime) :
    (σ 1 (σ 1 n) : ℝ) / (n : ℝ) ≤ ∏ i, ((p i : ℝ) / ((p i : ℝ) - 1) + 1 / (p i : ℝ) ^ 2) := by
  have hbundle := indexed_isKalitaSaikia_and_primeFactors hp_pr hp_mono.injective hσ_pr univ
  rw [← hn] at hbundle; have hle := hbundle.1.sigma_sigma_div_le_of_odd ho
  rwa [hbundle.2, prod_image fun _ _ _ _ h ↦ hp_mono.injective h] at hle
/-- Strict modified abundancy inequality when `0 < k`: if `n = ∏ i, p i ^ a i` (`k ≥ 1`) is odd
with strictly increasing primes `p i` and prime `σ 1 (p i ^ a i)` for every `i`, then
`σ 1 (σ 1 n) / n < ∏ i, (p i / (p i - 1) + 1 / p i ^ 2)`. -/
theorem odd_prime_sigma_div_lt_prod {n k : ℕ} {p a : Fin k → ℕ}
    (hk : 0 < k) (ho : Odd n) (hn : n = ∏ i, p i ^ a i) (hp_pr : ∀ i, (p i).Prime)
    (hp_mono : StrictMono p) (hσ_pr : ∀ i, (σ 1 (p i ^ a i)).Prime) :
    (σ 1 (σ 1 n) : ℝ) / (n : ℝ) < ∏ i, ((p i : ℝ) / ((p i : ℝ) - 1) + 1 / (p i : ℝ) ^ 2) := by
  have hbundle := indexed_isKalitaSaikia_and_primeFactors hp_pr hp_mono.injective hσ_pr univ
  rw [← hn] at hbundle
  have h1 : 1 < n := (hp_pr ⟨0, hk⟩).one_lt.trans_le (le_of_dvd hbundle.1.pos
    (dvd_of_mem_primeFactors (hbundle.2 ▸ mem_image_of_mem p (mem_univ _))))
  have hlt := hbundle.1.sigma_sigma_div_lt_of_odd ho h1
  rwa [hbundle.2, prod_image fun _ _ _ _ h ↦ hp_mono.injective h] at hlt
end ModifiedAbundancyBounds

/-! ### 2. Classic Euler Bound, Norton Function Evaluations, and Kalita–Norton–Saikia Bounds -/

section NortonAndEvaluations

/-- For every positive integer `n`, `σ 1 n / n = ∏ p ∈ n.primeFactors, p / (p - 1)` iff `n = 1`. -/
theorem sigma_one_div_eq_prod_primeFactors_iff {n : ℕ} (hn : 0 < n) :
    (σ 1 n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ↔ n = 1 :=
  ⟨fun heq ↦ by by_contra hne1; exact (sigma_one_div_lt_prod_primeFactors (by omega)).ne heq,
    fun h1 ↦ by subst h1; simp⟩

private lemma kalitaNortonSaikiaFactor_ge_one {α c : ℝ} {p : ℕ} (hp : 2 ≤ p) (hc : 0 ≤ c) :
    1 ≤ (p : ℝ) / ((p : ℝ) - 1) + c / (p : ℝ) ^ α := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have h1 : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  linarith [div_nonneg hc (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ p) α)]

private lemma kalitaNortonSaikiaFactor_anti {m a b : ℕ} {c : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hc : 0 ≤ c) :
    (b : ℝ) / ((b : ℝ) - 1) + c / (b : ℝ) ^ m ≤
      (a : ℝ) / ((a : ℝ) - 1) + c / (a : ℝ) ^ m := by
  have ha_pos : (0 : ℝ) < (a : ℝ) ^ m := pow_pos (by exact_mod_cast (by omega : 0 < a)) m
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ m := pow_pos (by exact_mod_cast (by omega : 0 < b)) m
  have h2 : c / (b : ℝ) ^ m ≤ c / (a : ℝ) ^ m := (div_le_div_iff₀ hb_pos ha_pos).mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) m) hc)
  linarith [nat_div_pred_le ha hab]

private lemma kalitaNortonSaikiaProd_mono_right {α c : ℝ} {n : ℕ} (hn : 1 ≤ n) (hc : 0 ≤ c) :
    Monotone (kalitaNortonSaikiaProd α c n) :=
  monotone_nat_of_le_succ fun m ↦ by
    rw [kalitaNortonSaikiaProd_def, kalitaNortonSaikiaProd_def,
      show n + (m + 1) = (n + m) + 1 by omega, Finset.prod_Ico_succ_top (by omega : n ≤ n + m)]
    exact le_mul_of_one_le_right
      (prod_nonneg fun r hr ↦ zero_le_one.trans (kalitaNortonSaikiaFactor_ge_one
        (nthPrimeOneIndexed_prime (hn.trans (mem_Ico.mp hr).1)).two_le hc))
      (kalitaNortonSaikiaFactor_ge_one (nthPrimeOneIndexed_prime (by omega)).two_le hc)

private lemma kalitaNortonSaikiaFn_eq_succ_of_bounds {α c : ℝ} {n m : ℕ} (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hle : kalitaNortonSaikiaProd α c n m ≤ 2)
    (hgt : 2 < kalitaNortonSaikiaProd α c n (m + 1)) :
    kalitaNortonSaikiaFn α c n = m + 1 :=
  (kalitaNortonSaikiaFn_eq_iff hn hc).mpr ⟨by omega, hgt, fun k _ hk ↦
    (kalitaNortonSaikiaProd_mono_right hn hc (by omega : k ≤ m)).trans hle⟩

private lemma kalitaNortonSaikiaProd_eq_ratCast {α : ℝ} {d : ℕ} (hα : α = (d : ℝ))
    {cr : ℝ} {c : ℚ} (hc : cr = (c : ℝ)) (n m : ℕ) :
    kalitaNortonSaikiaProd α cr n m =
      ((∏ j ∈ Finset.range m,
        ((nthPrimeOneIndexed (n + j) : ℚ) / ((nthPrimeOneIndexed (n + j) : ℚ) - 1) +
          c / (nthPrimeOneIndexed (n + j) : ℚ) ^ d) : ℚ) : ℝ) := by
  subst hα hc
  rw [kalitaNortonSaikiaProd_def, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  push_cast; exact prod_congr rfl fun j _ ↦ by rw [Real.rpow_natCast]

private lemma prod_primeFactors_le_kalitaNortonSaikiaProd {N n m : ℕ} {α c : ℝ}
    (hα : α = (m : ℝ)) (hn : 1 ≤ n) (hc : 0 ≤ c)
    (hmin : ∀ p ∈ N.primeFactors, nthPrimeOneIndexed n ≤ p) :
    (∏ p ∈ N.primeFactors, ((p : ℝ) / ((p : ℝ) - 1) + c / (p : ℝ) ^ m)) ≤
      kalitaNortonSaikiaProd α c n N.primeFactors.card := by
  subst hα; set k := N.primeFactors.card; set emb := N.primeFactors.orderEmbOfFin rfl
  have hmap : Finset.univ.image emb = N.primeFactors := by ext x; simp [emb]
  have hs : ∀ p ∈ N.primeFactors, Nat.nth Nat.Prime (n - 1) ≤ p := by
    simpa only [← nthPrimeOneIndexed_def] using hmin
  have h_ord : ∀ i : Fin k, nthPrimeOneIndexed (n + i.1) ≤ emb i := fun i ↦ by
    have h := PaperLib.Nat.nth_prime_add_le_orderEmbOfFin (n := N) (k := k) (s := n - 1) rfl hs i
    rwa [show i.1 + (n - 1) = (n + i.1) - 1 by omega, ← nthPrimeOneIndexed_def] at h
  rw [← hmap, prod_image fun _ _ _ _ h ↦ emb.injective h, kalitaNortonSaikiaProd_def,
    Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left, ← Fin.prod_univ_eq_prod_range]
  refine prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · have hnn := zero_le_one.trans (kalitaNortonSaikiaFactor_ge_one (α := (m : ℝ))
      (prime_of_mem_primeFactors (orderEmbOfFin_mem N.primeFactors rfl i)).two_le hc)
    rwa [Real.rpow_natCast] at hnn
  · rw [Real.rpow_natCast]
    exact kalitaNortonSaikiaFactor_anti (nthPrimeOneIndexed_prime (by omega)).two_le (h_ord i) hc

/-- Norton's prime-factor lower bound: if `N` is an odd perfect or odd abundant number whose
smallest prime factor is `P_n` (`n ≥ 1`), then `nortonFn n ≤ N.primeFactors.card`. -/
theorem nortonFn_le_card_primeFactors_of_odd {N n : ℕ} (ho : Odd N)
    (hab : N.Perfect ∨ N.Abundant) (hn : 1 ≤ n) (hmin : N.minFac = nthPrimeOneIndexed n) :
    nortonFn n ≤ N.primeFactors.card := by
  have hN0 : 0 < N := ho.pos
  have h2N : 2 ≤ N ∧ 2 ≤ (σ 1 N : ℝ) / (N : ℝ) := by
    rcases hab with hp | ha
    · have hN1 : N ≠ 1 := fun h1 ↦ (by decide : ¬ (1 : ℕ).Perfect) (h1 ▸ hp)
      exact ⟨by omega, by rw [hp.sigma_one_eq_two_mul, Nat.cast_mul, Nat.cast_ofNat,
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hN0.ne')]⟩
    · have hlt := abundant_iff_two_mul_lt_sigma_one.mp ha
      have hN1 : N ≠ 1 := fun h1 ↦ by subst h1; simp at hlt
      exact ⟨by omega, (le_div_iff₀ (Nat.cast_pos.mpr hN0)).mpr (by exact_mod_cast hlt.le)⟩
  have hgt2 : 2 < ∏ p ∈ N.primeFactors, (p : ℝ) / ((p : ℝ) - 1) :=
    h2N.2.trans_lt (sigma_one_div_lt_prod_primeFactors h2N.1)
  have hcard_pos : 1 ≤ N.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hle_prod := prod_primeFactors_le_kalitaNortonSaikiaProd (N := N) (m := 1) (α := 1) (c := 0)
    (by norm_num) hn le_rfl fun p hp ↦ hmin ▸ minFac_le_of_dvd (prime_of_mem_primeFactors hp).two_le
      (dvd_of_mem_primeFactors hp)
  simp only [zero_div, add_zero] at hle_prod
  have hgt_kns : 2 < kalitaNortonSaikiaProd 1 0 n N.primeFactors.card := hgt2.trans_le hle_prod
  rw [nortonFn_def]; by_contra! hlt
  linarith [(kalitaNortonSaikiaFn_spec (α := 1) hn le_rfl).2.2 _ hcard_pos hlt]

private lemma kalitaNortonSaikiaFn_eq_succ_of_rat_bounds {α cr : ℝ} (d : ℕ) (c : ℚ)
    (hα : α = (d : ℝ)) (hcr : cr = (c : ℝ)) {n m : ℕ} (hn : 1 ≤ n) (hc : 0 ≤ cr)
    (hle : (∏ j ∈ Finset.range m,
      ((nthPrimeOneIndexed (n + j) : ℚ) / ((nthPrimeOneIndexed (n + j) : ℚ) - 1) +
        c / (nthPrimeOneIndexed (n + j) : ℚ) ^ d)) ≤ 2)
    (hgt : 2 < ∏ j ∈ Finset.range (m + 1),
      ((nthPrimeOneIndexed (n + j) : ℚ) / ((nthPrimeOneIndexed (n + j) : ℚ) - 1) +
        c / (nthPrimeOneIndexed (n + j) : ℚ) ^ d)) :
    kalitaNortonSaikiaFn α cr n = m + 1 := by
  refine kalitaNortonSaikiaFn_eq_succ_of_bounds hn hc ?_ ?_
  · rw [kalitaNortonSaikiaProd_eq_ratCast hα hcr n m]; exact_mod_cast hle
  · rw [kalitaNortonSaikiaProd_eq_ratCast hα hcr n (m + 1)]; exact_mod_cast hgt

/-- Evaluation of Norton's function at `2`: `nortonFn 2 = 3`. -/
theorem nortonFn_two : nortonFn 2 = 3 :=
  nortonFn_def 2 ▸ kalitaNortonSaikiaFn_eq_succ_of_rat_bounds 1 0 (by norm_num) (by norm_num)
    (by decide) le_rfl (by simp [prod_range_succ]; norm_num) (by simp [prod_range_succ]; norm_num)
/-- Evaluation of the Kalita–Saikia function at `2`: `kalitaSaikiaFn 2 = 2`. -/
theorem kalitaSaikiaFn_two : kalitaSaikiaFn 2 = 2 :=
  kalitaSaikiaFn_def 2 ▸ kalitaNortonSaikiaFn_eq_succ_of_rat_bounds 2 1 (by norm_num) (by norm_num)
    (by decide) zero_le_one (by simp; norm_num) (by simp [prod_range_succ]; norm_num)
/-- Strict inequality `kalitaSaikiaFn 2 < nortonFn 2` (`2 < 3`). -/
theorem kalitaSaikiaFn_two_lt_nortonFn_two : kalitaSaikiaFn 2 < nortonFn 2 := by
  rw [kalitaSaikiaFn_two, nortonFn_two]; decide
/-- Evaluation of Norton's function at `3`: `nortonFn 3 = 7`. -/
theorem nortonFn_three : nortonFn 3 = 7 :=
  nortonFn_def 3 ▸ kalitaNortonSaikiaFn_eq_succ_of_rat_bounds 1 0 (by norm_num) (by norm_num)
    (by decide) le_rfl (by simp [prod_range_succ]; norm_num) (by simp [prod_range_succ]; norm_num)
/-- Exact evaluation of the Kalita–Saikia function at `3`: `kalitaSaikiaFn 3 = 6`. -/
theorem kalitaSaikiaFn_three : kalitaSaikiaFn 3 = 6 :=
  kalitaSaikiaFn_def 3 ▸ kalitaNortonSaikiaFn_eq_succ_of_rat_bounds 2 1 (by norm_num) (by norm_num)
    (by decide) zero_le_one (by simp [prod_range_succ]; norm_num)
    (by simp [prod_range_succ]; norm_num)
/-- Witness recording that `kalitaSaikiaFn 3 ≠ 5` (since `kalitaSaikiaFn 3 = 6`). -/
theorem kalitaSaikiaFn_three_ne_five : kalitaSaikiaFn 3 ≠ 5 := by rw [kalitaSaikiaFn_three]; decide
/-- Strict inequality `kalitaSaikiaFn 3 < nortonFn 3` (`6 < 7`). -/
theorem kalitaSaikiaFn_three_lt_nortonFn_three : kalitaSaikiaFn 3 < nortonFn 3 := by
  rw [kalitaSaikiaFn_three, nortonFn_three]; decide
/-- Evaluation of the fourth-power Kalita–Saikia function at `2`: `kalitaSaikiaFourFn 2 = 3`. -/
theorem kalitaSaikiaFourFn_two : kalitaSaikiaFourFn 2 = 3 :=
  kalitaSaikiaFourFn_def 2 ▸ kalitaNortonSaikiaFn_eq_succ_of_rat_bounds 4 1 (by norm_num)
    (by norm_num) (by decide) zero_le_one (by simp [prod_range_succ]; norm_num)
    (by simp [prod_range_succ]; norm_num)
/-- Equality `kalitaSaikiaFourFn 2 = nortonFn 2` (`= 3`). -/
theorem kalitaSaikiaFourFn_two_eq_nortonFn_two : kalitaSaikiaFourFn 2 = nortonFn 2 := by
  rw [kalitaSaikiaFourFn_two, nortonFn_two]
/-- Evaluation of the fourth-power Kalita–Saikia function at `3`: `kalitaSaikiaFourFn 3 = 7`. -/
theorem kalitaSaikiaFourFn_three : kalitaSaikiaFourFn 3 = 7 :=
  kalitaSaikiaFourFn_def 3 ▸ kalitaNortonSaikiaFn_eq_succ_of_rat_bounds 4 1 (by norm_num)
    (by norm_num) (by decide) zero_le_one (by simp [prod_range_succ]; norm_num)
    (by simp [prod_range_succ]; norm_num)
/-- Equality `kalitaSaikiaFourFn 3 = nortonFn 3` (`= 7`). -/
theorem kalitaSaikiaFourFn_three_eq_nortonFn_three : kalitaSaikiaFourFn 3 = nortonFn 3 := by
  rw [kalitaSaikiaFourFn_three, nortonFn_three]

end NortonAndEvaluations

/-! ### 3. Prime-Factor and Smallest-Prime Bounds for Odd Kalita–Saikia Near Superperfect Numbers -/

section MainKalitaSaikiaTheorem

private lemma two_lt_sigma_sigma_div_of_isNearSuperperfect {n : ℕ} (hnsp : IsNearSuperperfect n) :
    2 < (σ 1 (σ 1 n) : ℝ) / (n : ℝ) := by
  obtain ⟨hn_pos, d, hd, heq⟩ := isNearSuperperfect_iff_mem_divisors.mp hnsp
  have := pos_of_mem_divisors hd
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hn_pos)]; exact_mod_cast (by omega : 2 * n < σ 1 (σ 1 n))

private lemma not_isNearSuperperfect_odd_kalitaSaikia_card_two {n : ℕ} (ho : Odd n)
    (hks : IsKalitaSaikiaNumber n) (hk : n.primeFactors.card = 2) :
    ¬ IsNearSuperperfect n := by
  intro hnsp
  have hn0 : n ≠ 0 := hks.pos.ne'
  have h2lt := two_lt_sigma_sigma_div_of_isNearSuperperfect hnsp
  set emb := n.primeFactors.orderEmbOfFin hk
  set p := emb 0; set q := emb 1
  have hp_mem : p ∈ n.primeFactors := orderEmbOfFin_mem n.primeFactors hk 0
  have hq_mem : q ∈ n.primeFactors := orderEmbOfFin_mem n.primeFactors hk 1
  have hp_odd3 := odd_and_three_le_of_odd_of_mem_primeFactors ho hp_mem
  have hq_odd3 := odd_and_three_le_of_odd_of_mem_primeFactors ho hq_mem
  have hpq_lt : p < q := emb.strictMono (by decide : (0 : Fin 2) < 1)
  have hpf_eq : n.primeFactors = {p, q} := by
    have hmap : Finset.univ.map emb.toEmbedding = n.primeFactors := by ext x; simp [emb]
    rw [← hmap]; ext x; simp only [mem_map, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi, p, q],
      fun h ↦ h.elim (fun h1 ↦ ⟨0, h1.symm⟩) fun h2 ↦ ⟨1, h2.symm⟩⟩
  have hprod_bound : (σ 1 (σ 1 n) : ℝ) / (n : ℝ) ≤
      ((p : ℝ) / ((p : ℝ) - 1) + 1 / (p : ℝ) ^ 2) *
        ((q : ℝ) / ((q : ℝ) - 1) + 1 / (q : ℝ) ^ 2) := by
    simpa only [hpf_eq, prod_pair hpq_lt.ne] using hks.sigma_sigma_div_le_of_odd ho
  have hp3 : p = 3 := by
    by_contra hp_ne3
    have hp5 : 5 ≤ p := by obtain ⟨r, hr⟩ := hp_odd3.1; omega
    have hq7 : 7 ≤ q := by obtain ⟨r, hr⟩ := hq_odd3.1; omega
    have hfp := kalitaNortonSaikiaFactor_anti (m := 2) (c := 1) (by decide) hp5 zero_le_one
    have hfq := kalitaNortonSaikiaFactor_anti (m := 2) (c := 1) (by decide) hq7 zero_le_one
    have hq_r : (7 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq7
    have hfq_nn : 0 ≤ (q : ℝ) / ((q : ℝ) - 1) + 1 / (q : ℝ) ^ 2 :=
      add_nonneg (div_nonneg (by linarith) (by linarith))
        (div_nonneg zero_le_one (pow_nonneg (by linarith) 2))
    have hmul := mul_le_mul hfp hfq hfq_nn (by norm_num)
    have hrhs : ((5 : ℝ) / ((5 : ℝ) - 1) + 1 / (5 : ℝ) ^ 2) *
        ((7 : ℝ) / ((7 : ℝ) - 1) + 1 / (7 : ℝ) ^ 2) = 15007 / 9800 := by norm_num
    linarith
  have hq5 : q = 5 := by
    by_contra hq_ne5
    have hq7 : 7 ≤ q := by obtain ⟨r, hr⟩ := hq_odd3.1; omega
    have hfq := kalitaNortonSaikiaFactor_anti (m := 2) (c := 1) (by decide) hq7 zero_le_one
    have hq_val : (7 : ℝ) / ((7 : ℝ) - 1) + 1 / (7 : ℝ) ^ 2 = 349 / 294 := by norm_num
    have hp_val : (p : ℝ) / ((p : ℝ) - 1) + 1 / (p : ℝ) ^ 2 = 29 / 18 := by rw [hp3]; norm_num
    rw [hp_val] at hprod_bound; linarith
  obtain ⟨hev_a, ha2⟩ := hks.even_factorization_of_odd ho (hp3 ▸ hp_mem)
  obtain ⟨hev_b, hb2⟩ := hks.even_factorization_of_odd ho (hq5 ▸ hq_mem)
  set a := n.factorization 3; set b := n.factorization 5
  have hn_eq : n = 3 ^ a * 5 ^ b := by
    have hn_prod : ∏ r ∈ n.primeFactors, r ^ n.factorization r = n := by
      simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hn0
    rw [← hn_prod, hpf_eq, hp3, hq5, prod_pair (by decide)]
  have hfac := (isKalitaSaikiaNumber_iff_factorization.mp hks).2
  have hσ3_pr : (σ 1 (3 ^ a)).Prime := hfac 3 (hp3 ▸ hp_mem)
  have hσ5_pr : (σ 1 (5 ^ b)).Prime := hfac 5 (hq5 ▸ hq_mem)
  have ha_ne4 : a ≠ 4 := fun ha4 ↦ (by norm_num : ¬ (121 : ℕ).Prime)
    ((by rw [sigma_one_prime_pow_eq_div prime_three 4]; norm_num : σ 1 (3 ^ 4) = 121) ▸
      ha4 ▸ hσ3_pr)
  have hb_ne4 : b ≠ 4 := fun hb4 ↦ (by norm_num : ¬ (781 : ℕ).Prime)
    ((by rw [sigma_one_prime_pow_eq_div prime_five 4]; norm_num : σ 1 (5 ^ 4) = 781) ▸
      hb4 ▸ hσ5_pr)
  have hσ3_succ : 2 * (σ 1 (3 ^ a) + 1) = 3 * 3 ^ a + 1 := by
    have h1 := mul_pred_sigma_one_prime_pow prime_three a
    have h2 : 1 ≤ 3 ^ (a + 1) := one_le_pow₀ (by decide)
    rw [pow_succ'] at h1 h2; omega
  have hσ5_succ : 4 * (σ 1 (5 ^ b) + 1) = 5 * 5 ^ b + 3 := by
    have h1 := mul_pred_sigma_one_prime_pow prime_five b
    have h2 : 1 ≤ 5 ^ (b + 1) := one_le_pow₀ (by decide)
    rw [pow_succ'] at h1 h2; omega
  have h8_le : 8 * σ 1 (σ 1 n) ≤ (3 * 3 ^ a + 1) * (5 * 5 ^ b + 3) := by
    have h3s : σ 1 (σ 1 (3 ^ a)) = σ 1 (3 ^ a) + 1 := by
      simpa using ArithmeticFunction.sigma_prime_pow_succ (j := 1) hσ3_pr 0
    have h5s : σ 1 (σ 1 (5 ^ b)) = σ 1 (5 ^ b) + 1 := by
      simpa using ArithmeticFunction.sigma_prime_pow_succ (j := 1) hσ5_pr 0
    rw [hn_eq, ((by decide : (3 : ℕ).Coprime 5).pow a b).sigma_one_mul]
    calc 8 * σ 1 (σ 1 (3 ^ a) * σ 1 (5 ^ b))
        ≤ 8 * (σ 1 (σ 1 (3 ^ a)) * σ 1 (σ 1 (5 ^ b))) :=
          Nat.mul_le_mul_left 8 (sigma_one_mul_le _ _)
      _ = (2 * (σ 1 (3 ^ a) + 1)) * (4 * (σ 1 (5 ^ b) + 1)) := by rw [h3s, h5s]; ring
      _ = (3 * 3 ^ a + 1) * (5 * 5 ^ b + 3) := by rw [hσ3_succ, hσ5_succ]
  have h9 : 9 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide : 0 < 3) ha2
  have h25 : 25 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide : 0 < 5) hb2
  obtain ⟨_, d, hd, heq⟩ := isNearSuperperfect_iff_mem_divisors.mp hnsp
  have hd1 : 1 ≤ d := pos_of_mem_divisors hd
  rcases eq_or_ne a 2 with ha_eq2 | ha_ne2
  · rcases eq_or_ne b 2 with hb_eq2 | hb_ne2
    · have hn225 : n = 225 := by rw [hn_eq, ha_eq2, hb_eq2]; norm_num
      have h13 : σ 1 (3 ^ 2) = 13 := by rw [sigma_one_prime_pow_eq_div prime_three 2]; norm_num
      have h31 : σ 1 (5 ^ 2) = 31 := by rw [sigma_one_prime_pow_eq_div prime_five 2]; norm_num
      have hσ13 : σ 1 13 = 14 := by
        simpa using ArithmeticFunction.sigma_prime_pow_succ (j := 1) (by norm_num : Nat.Prime 13) 0
      have hσ31 : σ 1 31 = 32 := by
        simpa using ArithmeticFunction.sigma_prime_pow_succ (j := 1) (by norm_num : Nat.Prime 31) 0
      have hσ225 : σ 1 (σ 1 225) = 448 := by
        rw [show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 by norm_num,
          (by norm_num : (3 ^ 2 : ℕ).Coprime (5 ^ 2)).sigma_one_mul, h13, h31,
          (by norm_num : (13 : ℕ).Coprime 31).sigma_one_mul, hσ13, hσ31]
      rw [hn225, hσ225] at heq; omega
    · have hb6 : 6 ≤ b := by obtain ⟨r, hr⟩ := hev_b; omega
      have h5_6 : 15625 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide : 0 < 5) hb6
      have hgt : 16 * (3 ^ a * 5 ^ b) < 8 * σ 1 (σ 1 n) := by omega
      nlinarith
  · have ha6 : 6 ≤ a := by obtain ⟨r, hr⟩ := hev_a; omega
    have h3_6 : 729 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide : 0 < 3) ha6
    have hgt : 16 * (3 ^ a * 5 ^ b) < 8 * σ 1 (σ 1 n) := by omega
    nlinarith

/-- Every odd Kalita–Saikia near superperfect number `n` has at least `3` distinct prime factors,
and if `n` has at most `5` distinct prime factors then its smallest prime factor is `3`. -/
theorem odd_kalitaSaikia_nearSuperperfect_three_le_card_primeFactors_and_minFac {n : ℕ}
    (ho : Odd n) (hks : IsKalitaSaikiaNumber n) (hnsp : IsNearSuperperfect n) :
    3 ≤ n.primeFactors.card ∧ (n.primeFactors.card ≤ 5 → n.minFac = 3) := by
  have hn0 : n ≠ 0 := hks.pos.ne'
  have h3le : 3 ≤ n.primeFactors.card := by
    by_contra! hlt
    rcases (by omega : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
        n.primeFactors.card = 2) with h0 | h1 | h2
    · exact not_isNearSuperperfect_one
        (((Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp h0)).resolve_left hn0) ▸ hnsp)
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hp_mem : p ∈ n.primeFactors := hp_eq ▸ mem_singleton_self p
      have hn_prod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
        simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hn0
      rw [hp_eq, prod_singleton] at hn_prod
      exact not_isNearSuperperfect_prime_pow_of_prime_sigma (prime_of_mem_primeFactors hp_mem)
        ((isKalitaSaikiaNumber_iff_factorization.mp hks).2 p hp_mem) (by rwa [hn_prod])
    · exact not_isNearSuperperfect_odd_kalitaSaikia_card_two ho hks h2 hnsp
  refine ⟨h3le, fun hk5 ↦ ?_⟩
  have hn1 : n ≠ 1 := fun h1 ↦ by simp [h1] at h3le
  have hmin_odd3 := odd_and_three_le_of_odd_of_mem_primeFactors ho
    (mem_primeFactors.mpr ⟨minFac_prime hn1, minFac_dvd n, hn0⟩)
  by_contra hne3
  have hmin5 : nthPrimeOneIndexed 3 ≤ n.minFac := by
    rw [nthPrimeOneIndexed_three]; obtain ⟨r, hr⟩ := hmin_odd3.1; omega
  have hgt_kns : 2 < kalitaNortonSaikiaProd 2 1 3 n.primeFactors.card :=
    (two_lt_sigma_sigma_div_of_isNearSuperperfect hnsp).trans_le
      ((hks.sigma_sigma_div_le_of_odd ho).trans
        (prod_primeFactors_le_kalitaNortonSaikiaProd (m := 2) (by norm_num) (by decide) zero_le_one
          fun p hp ↦ hmin5.trans (minFac_le_of_dvd (prime_of_mem_primeFactors hp).two_le
            (dvd_of_mem_primeFactors hp))))
  have hk_lt : n.primeFactors.card < kalitaNortonSaikiaFn 2 1 3 := by
    rw [kalitaNortonSaikiaFn_two_one, kalitaSaikiaFn_three]; omega
  linarith [(kalitaNortonSaikiaFn_spec (α := 2) (by decide) zero_le_one).2.2 _ (by omega) hk_lt]

/-- Generalization of Kalita and Saikia's prime-power theorem: if `n = ∏ i, p i ^ a i` is an odd
near superperfect number with strictly increasing primes `p i` and prime `σ 1 (p i ^ a i)` for all
`i`, then `3 ≤ k`, and whenever `k ≤ 5` the smallest prime factor is `p ⟨0, h0⟩ = 3`. -/
theorem odd_nearSuperperfect_prime_sigma_three_le_and_first_eq_three
    {n k : ℕ} {p a : Fin k → ℕ} (ho : Odd n) (hn : n = ∏ i, p i ^ a i)
    (hp_pr : ∀ i, (p i).Prime) (hp_mono : StrictMono p)
    (hσ_pr : ∀ i, (σ 1 (p i ^ a i)).Prime) (hnsp : IsNearSuperperfect n) :
    3 ≤ k ∧ ∀ h0 : 0 < k, k ≤ 5 → p ⟨0, h0⟩ = 3 := by
  have hbundle := indexed_isKalitaSaikia_and_primeFactors hp_pr hp_mono.injective hσ_pr univ
  rw [← hn] at hbundle
  have hcard : n.primeFactors.card = k := by
    rw [hbundle.2, Finset.card_image_of_injective _ hp_mono.injective, Finset.card_fin]
  have hmain := odd_kalitaSaikia_nearSuperperfect_three_le_card_primeFactors_and_minFac ho
    hbundle.1 hnsp
  rw [hcard] at hmain
  exact ⟨hmain.1, fun h0 hk5 ↦ (indexed_minFac_eq_first hn hp_pr hp_mono hσ_pr h0).symm.trans
    (hmain.2 hk5)⟩

/-- Explicit `k ∈ {3, 4, 5}` specialization: if `n = ∏ i, p i ^ a i` is an odd near superperfect
number with strictly increasing primes `p i`, prime `σ 1 (p i ^ a i)`, and `k = 3 ∨ k = 4 ∨ k = 5`,
then `p ⟨0, h0⟩ = 3`. -/
theorem odd_nearSuperperfect_prime_sigma_first_eq_three_of_mem
    {n k : ℕ} {p a : Fin k → ℕ} (ho : Odd n) (hn : n = ∏ i, p i ^ a i)
    (hp_pr : ∀ i, (p i).Prime) (hp_mono : StrictMono p)
    (hσ_pr : ∀ i, (σ 1 (p i ^ a i)).Prime) (hnsp : IsNearSuperperfect n)
    (hk : k = 3 ∨ k = 4 ∨ k = 5) (h0 : 0 < k) :
    p ⟨0, h0⟩ = 3 :=
  (odd_nearSuperperfect_prime_sigma_three_le_and_first_eq_three ho hn hp_pr hp_mono hσ_pr hnsp).2
    h0 (by omega)

end MainKalitaSaikiaTheorem

/-! ### 4. Squareness of `σ 1 n`, Prime Collisions, Goormaghtigh Implication, and Fourth Powers -/

section GoormaghtighAndFourthPowers

private lemma sigma_one_odd_prime_pow_mod_two {p : ℕ} (hp : p.Prime) (ho : Odd p) (a : ℕ) :
    σ 1 (p ^ a) % 2 = (a + 1) % 2 := by
  induction a with
  | zero => simp
  | succ m ih =>
    rw [ArithmeticFunction.sigma_prime_pow_succ hp m, pow_one, Nat.add_mod, Nat.mul_mod,
      odd_iff.mp ho, ih]; omega

private lemma exists_two_pow_mul_odd_sq_of_odd_sigma_one {m : ℕ} (hm : m ≠ 0)
    (ho : Odd (σ 1 m)) : ∃ k b : ℕ, Odd b ∧ m = 2 ^ k * b ^ 2 := by
  have heven : ∀ q ∈ m.primeFactors, q ≠ 2 → 2 ∣ m.factorization q := fun q hq hq2 ↦ by
    have hq_pr := prime_of_mem_primeFactors hq
    have hmod := sigma_one_odd_prime_pow_mod_two hq_pr
      (odd_iff.mpr (hq_pr.eq_two_or_odd.resolve_left hq2)) (m.factorization q)
    rw [odd_iff.mp (ho.of_dvd_nat (sigma_one_prime_pow_factorization_dvd hq))] at hmod; omega
  set k := m.factorization 2
  set b := ∏ q ∈ m.primeFactors.erase 2, q ^ (m.factorization q / 2)
  have hb_odd : Odd b := odd_finset_prod fun q hq ↦
    (odd_iff.mpr ((prime_of_mem_primeFactors (mem_of_mem_erase hq)).eq_two_or_odd.resolve_left
      (ne_of_mem_erase hq))).pow
  have hb_sq : b ^ 2 = ∏ q ∈ m.primeFactors.erase 2, q ^ m.factorization q := by
    rw [← prod_pow]; exact prod_congr rfl fun q hq ↦ by
      rw [← pow_mul, Nat.div_mul_cancel (heven q (mem_of_mem_erase hq) (ne_of_mem_erase hq))]
  have hm_prod : ∏ q ∈ m.primeFactors, q ^ m.factorization q = m := by
    simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hm
  refine ⟨k, b, hb_odd, ?_⟩; rw [hb_sq]
  by_cases h2 : 2 ∈ m.primeFactors
  · change m = 2 ^ m.factorization 2 * ∏ q ∈ m.primeFactors.erase 2, q ^ m.factorization q
    rw [mul_prod_erase m.primeFactors (fun q ↦ q ^ m.factorization q) h2, hm_prod]
  · rw [show k = 0 from Finsupp.notMem_support_iff.mp (support_factorization m ▸ h2), pow_zero,
      one_mul, erase_eq_of_notMem h2, hm_prod]

/-- If `n` is an odd Kalita–Saikia near superperfect number, then `σ 1 n` is a perfect square. -/
theorem odd_kalitaSaikia_nearSuperperfect_isSquare_sigma {n : ℕ} (ho : Odd n)
    (hks : IsKalitaSaikiaNumber n) (hnsp : IsNearSuperperfect n) : IsSquare (σ 1 n) := by
  have hn0 : n ≠ 0 := hnsp.pos.ne'
  have hσ_odd : Odd (σ 1 n) := by
    rw [sigma_one_eq_prod_primeFactors hn0]; refine odd_finset_prod fun p hp ↦ ?_
    obtain ⟨r, hr⟩ := (hks.even_factorization_of_odd ho hp).1
    have hmod := sigma_one_odd_prime_pow_mod_two (prime_of_mem_primeFactors hp)
      (odd_and_three_le_of_odd_of_mem_primeFactors ho hp).1 (n.factorization p)
    exact odd_iff.mpr (by omega)
  obtain ⟨k, b, -, h_eq⟩ := exists_two_pow_mul_odd_sq_of_odd_sigma_one
    (ArithmeticFunction.sigma_pos 1 n hn0).ne'
    ((isNearOrDeficientSuperperfect_iff.mpr (Or.inl hnsp)).odd_sigma_sigma_of_odd ho)
  have hk0 : k = 0 := by
    by_contra hk_ne
    have h2 : 2 ∣ σ 1 n := h_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hk_ne) _
    have := odd_iff.mp hσ_odd; omega
  rw [hk0, pow_zero, one_mul, pow_two] at h_eq; exact ⟨b, h_eq⟩

/-- Prime-power `σ 1` collision property: if `n` is an odd Kalita–Saikia near superperfect number,
then for every `p ∈ n.primeFactors` there exists a distinct prime factor `q ∈ n.primeFactors`
(`q ≠ p`) such that `σ 1 (p ^ n.factorization p) = σ 1 (q ^ n.factorization q)`. -/
theorem odd_kalitaSaikia_nearSuperperfect_exists_sigma_collision {n p : ℕ} (ho : Odd n)
    (hks : IsKalitaSaikiaNumber n) (hnsp : IsNearSuperperfect n) (hp : p ∈ n.primeFactors) :
    ∃ q ∈ n.primeFactors, q ≠ p ∧ σ 1 (p ^ n.factorization p) = σ 1 (q ^ n.factorization q) := by
  have hfac := (isKalitaSaikiaNumber_iff_factorization.mp hks).2
  set r := σ 1 (p ^ n.factorization p)
  have hr_pr : r.Prime := hfac p hp
  obtain ⟨b, hb⟩ := odd_kalitaSaikia_nearSuperperfect_isSquare_sigma ho hks hnsp
  have hprod : b * b = r * ∏ q ∈ n.primeFactors.erase p, σ 1 (q ^ n.factorization q) := by
    rw [← hb, sigma_one_eq_prod_primeFactors hnsp.pos.ne',
      ← mul_prod_erase n.primeFactors (fun q ↦ σ 1 (q ^ n.factorization q)) hp]
  obtain ⟨c, rfl⟩ :=
    (hr_pr.dvd_mul.mp ⟨∏ q ∈ n.primeFactors.erase p, σ 1 (q ^ n.factorization q), hprod⟩).elim
      id id
  have hr_dvd_rest : r ∣ ∏ q ∈ n.primeFactors.erase p, σ 1 (q ^ n.factorization q) :=
    ⟨c * c, Nat.mul_left_cancel hr_pr.pos (by linear_combination -hprod)⟩
  obtain ⟨q, hq_er, hdvd_q⟩ := Prime.exists_mem_finset_dvd hr_pr.prime hr_dvd_rest
  exact ⟨q, mem_of_mem_erase hq_er, ne_of_mem_erase hq_er,
    (prime_dvd_prime_iff_eq hr_pr (hfac q (mem_of_mem_erase hq_er))).mp hdvd_q⟩

/-- Conditional on `PaperLib.Nat.GoormaghtighConjecture`, there are no odd Kalita–Saikia near
superperfect numbers (`NoOddKalitaSaikiaNearSuperperfectConjecture`). -/
theorem noOddKalitaSaikiaNearSuperperfect_of_goormaghtigh
    (hG : PaperLib.Nat.GoormaghtighConjecture) :
    NoOddKalitaSaikiaNearSuperperfectConjecture := by
  rw [noOddKalitaSaikiaNearSuperperfectConjecture_iff]
  rintro ⟨n, ho, hks, hnsp⟩
  have hn1 : 1 < n := by
    have := hnsp.pos; by_contra! hle; exact not_isNearSuperperfect_one ((by omega : n = 1) ▸ hnsp)
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn1
  obtain ⟨q, hq, hqp, hcol⟩ :=
    odd_kalitaSaikia_nearSuperperfect_exists_sigma_collision ho hks hnsp hp
  have ha2 := (hks.even_factorization_of_odd ho hp).2
  have hb2 := (hks.even_factorization_of_odd ho hq).2
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (prime_of_mem_primeFactors hp),
    ArithmeticFunction.sigma_one_apply_prime_pow (prime_of_mem_primeFactors hq)] at hcol
  exact hqp (hG.eq_of_geom_sum_eq_of_three_le
    (odd_and_three_le_of_odd_of_mem_primeFactors ho hp).2
    (odd_and_three_le_of_odd_of_mem_primeFactors ho hq).2 (by omega) (by omega) hcol).1.symm

/-- Every prime factor `p ∈ n.primeFactors` of an odd Kalita–Saikia near superperfect number `n`
satisfies `4 ≤ n.factorization p` (proved via Yuan's theorem on the `m = 3` Goormaghtigh equation,
`PaperLib.Nat.eq_of_geom_sum_three_eq_geom_sum_of_three_le`). -/
theorem odd_kalitaSaikia_nearSuperperfect_four_le_factorization {n p : ℕ} (ho : Odd n)
    (hks : IsKalitaSaikiaNumber n) (hnsp : IsNearSuperperfect n) (hp : p ∈ n.primeFactors) :
    4 ≤ n.factorization p := by
  obtain ⟨hev, ha2⟩ := hks.even_factorization_of_odd ho hp
  by_contra! hlt
  have ha_eq : n.factorization p = 2 := by obtain ⟨r, hr⟩ := hev; omega
  obtain ⟨q, hq, hqp, hcol⟩ :=
    odd_kalitaSaikia_nearSuperperfect_exists_sigma_collision ho hks hnsp hp
  rw [ha_eq, ArithmeticFunction.sigma_one_apply_prime_pow (prime_of_mem_primeFactors hp),
    ArithmeticFunction.sigma_one_apply_prime_pow (prime_of_mem_primeFactors hq)] at hcol
  obtain ⟨hb_ev, hb2⟩ := hks.even_factorization_of_odd ho hq
  exact hqp (PaperLib.Nat.eq_of_geom_sum_three_eq_geom_sum_of_three_le
    (odd_and_three_le_of_odd_of_mem_primeFactors ho hp).2
    (odd_and_three_le_of_odd_of_mem_primeFactors ho hq).2 (by omega)
    (by obtain ⟨r, hr⟩ := hb_ev; exact ⟨r, by omega⟩) hcol).1.symm

/-- Every prime divisor `p` of an odd Kalita–Saikia near superperfect number `n` satisfies
`p ^ 4 ∣ n` (proved via Yuan's `m = 3` Goormaghtigh theorem). -/
theorem odd_kalitaSaikia_nearSuperperfect_pow_four_dvd {n p : ℕ} (ho : Odd n)
    (hks : IsKalitaSaikiaNumber n) (hnsp : IsNearSuperperfect n) (hp : p.Prime)
    (hpn : p ∣ n) : p ^ 4 ∣ n :=
  (hp.pow_dvd_iff_le_factorization hnsp.pos.ne').mpr
    (odd_kalitaSaikia_nearSuperperfect_four_le_factorization ho hks hnsp
      (mem_primeFactors.mpr ⟨hp, hpn, hnsp.pos.ne'⟩))
/-- Fourth-power modified abundancy upper bound: if `n` is a Kalita–Saikia number such that
`p ^ 4 ∣ n` for every prime `p ∣ n`, then
`σ 1 (σ 1 n) / n ≤ ∏ p ∈ n.primeFactors, (p / (p - 1) + 1 / p ^ 4)`. -/
theorem IsKalitaSaikiaNumber.sigma_sigma_div_le_of_pow_four_dvd {n : ℕ}
    (hks : IsKalitaSaikiaNumber n) (h4 : ∀ p : ℕ, p.Prime → p ∣ n → p ^ 4 ∣ n) :
    (σ 1 (σ 1 n) : ℝ) / (n : ℝ) ≤
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1) + 1 / (p : ℝ) ^ 4) :=
  sigma_sigma_div_le_prod_primeFactors_aux hks fun p hp ↦
    ((prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hks.pos.ne').mp
      (h4 p (prime_of_mem_primeFactors hp) (dvd_of_mem_primeFactors hp))
/-- Strict fourth-power modified abundancy upper bound for `n > 1`: if `n > 1` is a Kalita–Saikia
number with `p ^ 4 ∣ n` for every prime `p ∣ n`, then
`σ 1 (σ 1 n) / n < ∏ p ∈ n.primeFactors, (p / (p - 1) + 1 / p ^ 4)`. -/
theorem IsKalitaSaikiaNumber.sigma_sigma_div_lt_of_pow_four_dvd {n : ℕ} (h1 : 1 < n)
    (hks : IsKalitaSaikiaNumber n) (h4 : ∀ p : ℕ, p.Prime → p ∣ n → p ^ 4 ∣ n) :
    (σ 1 (σ 1 n) : ℝ) / (n : ℝ) <
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1) + 1 / (p : ℝ) ^ 4) :=
  sigma_sigma_div_lt_prod_primeFactors_aux h1 hks fun p hp ↦
    ((prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hks.pos.ne').mp
      (h4 p (prime_of_mem_primeFactors hp) (dvd_of_mem_primeFactors hp))
/-- Every odd Kalita–Saikia near superperfect number `n` not divisible by `3` has at least `7`
distinct prime factors (proved via `odd_kalitaSaikia_nearSuperperfect_pow_four_dvd`, using
Yuan's `m = 3` Goormaghtigh theorem, together with `kalitaSaikiaFourFn 3 = 7`). -/
theorem odd_kalitaSaikia_nearSuperperfect_seven_le_card_primeFactors_of_not_three_dvd {n : ℕ}
    (ho : Odd n) (hks : IsKalitaSaikiaNumber n) (hnsp : IsNearSuperperfect n)
    (h3 : ¬ 3 ∣ n) : 7 ≤ n.primeFactors.card := by
  have h2lt := two_lt_sigma_sigma_div_of_isNearSuperperfect hnsp
  have hle4 := hks.sigma_sigma_div_le_of_pow_four_dvd
    (fun p hp hpn ↦ odd_kalitaSaikia_nearSuperperfect_pow_four_dvd ho hks hnsp hp hpn)
  have hp5 : ∀ p ∈ n.primeFactors, nthPrimeOneIndexed 3 ≤ p := fun p hp ↦ by
    rw [nthPrimeOneIndexed_three]
    have hne3 : p ≠ 3 := fun heq ↦ h3 (heq ▸ dvd_of_mem_primeFactors hp)
    obtain ⟨r, hr⟩ := (odd_and_three_le_of_odd_of_mem_primeFactors ho hp).1
    have := (odd_and_three_le_of_odd_of_mem_primeFactors ho hp).2; omega
  have hgt_kns : 2 < kalitaNortonSaikiaProd 4 1 3 n.primeFactors.card :=
    h2lt.trans_le (hle4.trans (prod_primeFactors_le_kalitaNortonSaikiaProd (m := 4)
      (by norm_num) (by decide) zero_le_one hp5))
  have h3le := (odd_kalitaSaikia_nearSuperperfect_three_le_card_primeFactors_and_minFac ho hks
    hnsp).1
  rw [← kalitaSaikiaFourFn_three, ← kalitaNortonSaikiaFn_four_one]; by_contra! hlt
  linarith [(kalitaNortonSaikiaFn_spec (α := 4) (by decide) zero_le_one).2.2 _ (by omega) hlt]
end GoormaghtighAndFourthPowers

/-! ### 5. Non-Vacuity Witnesses, Kalita–Saikia Pairs, and OEIS A337343 Benchmarks -/

section WitnessesAndBenchmarks
/-- Non-vacuity witness on an odd multi-prime Kalita–Saikia number: `65025 = 3 ^ 2 * 5 ^ 2 * 17 ^ 2`
is odd, satisfies `IsKalitaSaikiaNumber`, and has `3` distinct prime factors. -/
theorem isKalitaSaikiaNumber_65025 :
    Odd 65025 ∧ IsKalitaSaikiaNumber 65025 ∧ (65025 : ℕ).primeFactors.card = 3 := by
  have hks : IsKalitaSaikiaNumber 65025 := by
    rw [show (65025 : ℕ) = 225 * 289 by norm_num]
    exact (isKalitaSaikiaNumber_of_mem_initial_finset 225 (by decide)).mul_of_coprime (by norm_num)
      (isKalitaSaikiaNumber_of_mem_initial_finset 289 (by decide))
  have hpf : (65025 : ℕ).primeFactors = {3, 5, 17} := by
    rw [show (65025 : ℕ) = 3 ^ 2 * (5 ^ 2 * 17 ^ 2) by norm_num,
      primeFactors_mul (by norm_num) (by norm_num), primeFactors_mul (by norm_num) (by norm_num),
      primeFactors_prime_pow (by decide) prime_three, primeFactors_prime_pow (by decide) prime_five,
      primeFactors_prime_pow (by decide) (by norm_num : Nat.Prime 17)]
    ext x; simp only [mem_union, mem_insert, mem_singleton]
  exact ⟨by decide, hks, by rw [hpf]; decide⟩
/-- Non-vacuity witness for the fourth-power modified abundancy bound: `1750329 = 3 ^ 6 * 7 ^ 4`
is an odd Kalita–Saikia number with `2` distinct prime factors (`3` and `7`, where
`σ 1 (3 ^ 6) = 1093` and `σ 1 (7 ^ 4) = 2801` are prime) and `p ^ 4 ∣ 1750329` for all `p.Prime`
dividing `1750329`. -/
theorem isKalitaSaikiaNumber_1750329_and_pow_four_dvd :
    Odd 1750329 ∧ IsKalitaSaikiaNumber 1750329 ∧ (1750329 : ℕ).primeFactors.card = 2 ∧
      ∀ p : ℕ, p.Prime → p ∣ 1750329 → p ^ 4 ∣ 1750329 := by
  have hσ7 : σ 1 (7 ^ 4) = 2801 := by rw [sigma_one_prime_pow_eq_div prime_seven 4]; norm_num
  have hks : IsKalitaSaikiaNumber 1750329 := by
    rw [show (1750329 : ℕ) = 729 * 7 ^ 4 by norm_num]
    exact (isKalitaSaikiaNumber_of_mem_initial_finset 729 (by decide)).mul_of_coprime (by norm_num)
      (isKalitaSaikiaNumber_prime_pow prime_seven (by decide) (by rw [hσ7]; norm_num))
  have hpf : (1750329 : ℕ).primeFactors = {3, 7} := by
    rw [show (1750329 : ℕ) = 3 ^ 6 * 7 ^ 4 by norm_num,
      primeFactors_mul (by norm_num) (by norm_num),
      primeFactors_prime_pow (by decide) prime_three,
      primeFactors_prime_pow (by decide) prime_seven]
    ext x; simp only [mem_union, mem_insert, mem_singleton]
  refine ⟨by decide, hks, by rw [hpf]; decide, fun p hp hpn ↦ ?_⟩
  have hmem : p ∈ (1750329 : ℕ).primeFactors := mem_primeFactors.mpr ⟨hp, hpn, by norm_num⟩
  rw [hpf, mem_insert, mem_singleton] at hmem; rcases hmem with rfl | rfl <;> norm_num
/-- All three pairs `(2, 4)`, `(16, 18)`, and `(576, 578)` consist of Kalita–Saikia numbers
separated by `2`. -/
theorem isKalitaSaikiaNumber_pair_two_apart :
    ∀ n ∈ ({2, 16, 576} : Finset ℕ), IsKalitaSaikiaNumber n ∧ IsKalitaSaikiaNumber (n + 2) := by
  intro n hn; simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl <;>
    exact ⟨isKalitaSaikiaNumber_of_mem_initial_finset _ (by decide),
      isKalitaSaikiaNumber_of_mem_initial_finset _ (by decide)⟩
/-- Complete multiplicativity of the OEIS A337343 arithmetic function `oeisA337343Fn`:
`oeisA337343Fn (a * b) = oeisA337343Fn a * oeisA337343Fn b` for all `a, b : ℕ`. -/
theorem oeisA337343Fn_mul (a b : ℕ) :
    oeisA337343Fn (a * b) = oeisA337343Fn a * oeisA337343Fn b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  set S := (a * b).primeFactors
  have extend_eq : ∀ c : ℕ, c ≠ 0 → c.primeFactors ⊆ S →
      oeisA337343Fn c =
        ∏ p ∈ S, if p = 2 then 1 else prevOddPrime p ^ c.factorization p := fun c hc hsub ↦ by
    rw [oeisA337343Fn_apply_of_ne_zero hc]; refine prod_subset hsub fun p _ hp_not ↦ ?_
    rw [Finsupp.notMem_support_iff.mp (support_factorization c ▸ hp_not), pow_zero, ite_self]
  have hS : S = a.primeFactors ∪ b.primeFactors := primeFactors_mul ha hb
  rw [oeisA337343Fn_apply_of_ne_zero (mul_ne_zero ha hb),
    extend_eq a ha (hS ▸ subset_union_left), extend_eq b hb (hS ▸ subset_union_right),
    ← prod_mul_distrib]
  refine prod_congr rfl fun p _ ↦ ?_
  by_cases hp2 : p = 2
  · simp [hp2]
  · simp only [hp2, ↓reduceIte, ← pow_add, factorization_mul ha hb, Finsupp.add_apply]

private lemma le_oeisA337343Fn_sigma_of_prime_sigma {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hσ : σ 1 n = p) (hnq : n ≤ q) (hqp : q < p) : n ≤ oeisA337343Fn (σ 1 n) := by
  rw [hσ, show p = p ^ 1 from (pow_one p).symm,
    oeisA337343Fn_odd_prime_pow hp (by have := hq.two_le; omega) 1, pow_one]
  exact hnq.trans ((prevOddPrime_spec (lt_of_le_of_lt hq.two_le hqp)).2.2 q hq hqp)
private lemma mul_le_oeisA337343Fn_sigma_of_coprime {m k : ℕ} (hcop : m.Coprime k)
    (hm : m ≤ oeisA337343Fn (σ 1 m)) (hk : k ≤ oeisA337343Fn (σ 1 k)) :
    m * k ≤ oeisA337343Fn (σ 1 (m * k)) := by
  rw [hcop.sigma_one_mul, oeisA337343Fn_mul]; exact Nat.mul_le_mul hm hk
/-- Empirical OEIS A337343 benchmark: all `21` Kalita–Saikia numbers listed in Section 1 up to
`1156` satisfy `n ≤ oeisA337343Fn (σ 1 n)`. -/
theorem le_oeisA337343Fn_sigma_one_of_mem_initial_finset :
    ∀ n ∈ ({1, 2, 4, 9, 16, 18, 25, 36, 50, 64, 100, 144, 225, 289, 400, 450, 576, 578, 729,
      900, 1156} : Finset ℕ), n ≤ oeisA337343Fn (σ 1 n) := by
  have h1 : 1 ≤ oeisA337343Fn (σ 1 1) := by simp
  have h2 := le_oeisA337343Fn_sigma_of_prime_sigma (n := 2) prime_three prime_two
    (by simpa using sigma_one_two_pow_eq 1) le_rfl (by decide)
  have h4 := le_oeisA337343Fn_sigma_of_prime_sigma (n := 4) prime_seven prime_five
    (by simpa using sigma_one_two_pow_eq 2) (by decide) (by decide)
  have h16 := le_oeisA337343Fn_sigma_of_prime_sigma (n := 16) (by norm_num : Nat.Prime 31)
    (by norm_num : Nat.Prime 29) (by simpa using sigma_one_two_pow_eq 4) (by decide) (by decide)
  have h64 := le_oeisA337343Fn_sigma_of_prime_sigma (n := 64) (by norm_num : Nat.Prime 127)
    (by norm_num : Nat.Prime 113) (by simpa using sigma_one_two_pow_eq 6) (by decide) (by decide)
  have h9 := le_oeisA337343Fn_sigma_of_prime_sigma (n := 9) (by norm_num : Nat.Prime 13)
    (by norm_num : Nat.Prime 11) (by rw [show (9 : ℕ) = 3 ^ 2 by norm_num,
      sigma_one_prime_pow_eq_div prime_three 2]; norm_num) (by decide) (by decide)
  have h25 := le_oeisA337343Fn_sigma_of_prime_sigma (n := 25) (by norm_num : Nat.Prime 31)
    (by norm_num : Nat.Prime 29) (by rw [show (25 : ℕ) = 5 ^ 2 by norm_num,
      sigma_one_prime_pow_eq_div prime_five 2]; norm_num) (by decide) (by decide)
  have h289 := le_oeisA337343Fn_sigma_of_prime_sigma (n := 289) (by norm_num : Nat.Prime 307)
    (by norm_num : Nat.Prime 293) (by rw [show (289 : ℕ) = 17 ^ 2 by norm_num,
      sigma_one_prime_pow_eq_div (by norm_num : Nat.Prime 17) 2]; norm_num) (by decide) (by decide)
  have h729 := le_oeisA337343Fn_sigma_of_prime_sigma (n := 729) (by norm_num : Nat.Prime 1093)
    (by norm_num : Nat.Prime 733) (by rw [show (729 : ℕ) = 3 ^ 6 by norm_num,
      sigma_one_prime_pow_eq_div prime_three 6]; norm_num) (by decide) (by decide)
  have h225 := mul_le_oeisA337343Fn_sigma_of_coprime (by norm_num) h9 h25
  intro n hn; simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, h2, h4, h9, h16, mul_le_oeisA337343Fn_sigma_of_coprime (by norm_num) h2 h9, h25,
    mul_le_oeisA337343Fn_sigma_of_coprime (by norm_num) h4 h9,
    mul_le_oeisA337343Fn_sigma_of_coprime (by norm_num) h2 h25, h64,
    mul_le_oeisA337343Fn_sigma_of_coprime (by norm_num) h4 h25,
    mul_le_oeisA337343Fn_sigma_of_coprime (by norm_num) h16 h9, h225, h289,
    mul_le_oeisA337343Fn_sigma_of_coprime (by norm_num) h16 h25,
    mul_le_oeisA337343Fn_sigma_of_coprime (by norm_num) h2 h225,
    mul_le_oeisA337343Fn_sigma_of_coprime (by norm_num) h64 h9,
    mul_le_oeisA337343Fn_sigma_of_coprime (by norm_num) h2 h289, h729,
    mul_le_oeisA337343Fn_sigma_of_coprime (by norm_num) h4 h225,
    mul_le_oeisA337343Fn_sigma_of_coprime (by norm_num) h4 h289]
end WitnessesAndBenchmarks

end Papers.arxiv_2505_08160
