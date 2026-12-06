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

public import Papers.arxiv_2505_08160.Defs

import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Search-Pruning Criteria for Near and Deficient Superperfect Numbers

Algorithmic pruning criteria and divisor-sum bounds from Section 3 of Satvik Beri and Joshua
Zelinsky, *On near superperfect numbers, the Goormaghtigh conjecture, and Mertens' theorem*
(`arXiv:2505.08160v1`), eliminating candidates from the search set `Q` of near or deficient
superperfect numbers (`IsNearOrDeficientSuperperfect`) without computing `σ 1 (σ 1 n)` in full,
together with the sharpened upper bound on `σ 1 n` for near superperfect numbers.

## Main declarations

- Odd `σ 1` characterization and odd candidate structure:
  `odd_sigma_one_iff_exists_two_pow_mul_odd_sq`,
  `IsNearOrDeficientSuperperfect.exists_sigma_eq_two_pow_mul_odd_sq`.
- Upper bound on `σ 1 n` and even abundant exclusion:
  `IsNearOrDeficientSuperperfect.sigma_le_three_mul`,
  `not_isNearOrDeficientSuperperfect_of_two_dvd_sigma_of_two_mul_lt`,
  `IsNearOrDeficientSuperperfect.exists_two_pow_mul_odd_sq_of_six_dvd`,
  `IsNearOrDeficientSuperperfect.exists_eq_two_pow_mul_odd_sq_of_six_dvd`.
- Exact-divisor exclusions at `8`, `(3, p)`, and `(2, 5)`:
  `not_isNearOrDeficientSuperperfect_of_isExactDivisor_eight_of_gt`,
  `not_isNearOrDeficientSuperperfect_of_eight_dvd_of_not_sixteen_dvd`,
  `not_isNearOrDeficientSuperperfect_of_isExactDivisor_three_and_prime_mod_eq_two`,
  `not_isNearOrDeficientSuperperfect_of_three_not_nine_dvd_of_prime_mod_three_eq_two`,
  `not_isNearOrDeficientSuperperfect_of_two_dvd_of_isExactDivisor_five`,
  `not_isNearOrDeficientSuperperfect_of_two_dvd_of_five_dvd_of_not_twenty_five_dvd`.
- Sharpened square-root bound for near superperfect numbers:
  `IsNearSuperperfect.sigma_le_three_mul_sub_sqrt`.
- Counterexamples to the literal wording of `Q` on `main.tex` line 303:
  `counterexample_literal_q_lemma25_one_thirty_six`,
  `counterexample_literal_q_lemma28_ten`.

## Source correspondence

`arXiv:2505.08160v1` (`main.tex`, Section 3, lines 288–363):
- Proposition 21 (`main.tex` lines 305–309, odd candidate proposition and odd `σ` characterization):
  `odd_sigma_one_iff_exists_two_pow_mul_odd_sq`,
  `IsNearOrDeficientSuperperfect.exists_sigma_eq_two_pow_mul_odd_sq`.
- Lemma 22 (`\label{sigma(n) at most 3n when n near super}`, `main.tex` line 314):
  `IsNearOrDeficientSuperperfect.sigma_le_three_mul`.
- Lemma 23 (`main.tex` lines 319–322, even abundant `σ(n)` exclusion):
  `not_isNearOrDeficientSuperperfect_of_two_dvd_sigma_of_two_mul_lt`.
- Lemma 24 (`main.tex` lines 325–326, `6 ∣ n` structure lemma):
  `IsNearOrDeficientSuperperfect.exists_two_pow_mul_odd_sq_of_six_dvd`,
  `IsNearOrDeficientSuperperfect.exists_eq_two_pow_mul_odd_sq_of_six_dvd`.
- Lemma 25 (`\label{no 8s lemma}`, `main.tex` lines 330–333):
  `not_isNearOrDeficientSuperperfect_of_isExactDivisor_eight_of_gt`,
  `not_isNearOrDeficientSuperperfect_of_eight_dvd_of_not_sixteen_dvd`.
- Lemma 26 (`main.tex` lines 338–339, `3 ∥ n` and `p ∥ n` with odd prime `p ≡ 2 (mod 3)`):
  `not_isNearOrDeficientSuperperfect_of_isExactDivisor_three_and_prime_mod_eq_two`,
  `not_isNearOrDeficientSuperperfect_of_three_not_nine_dvd_of_prime_mod_three_eq_two`.
- Lemma 27 (`main.tex` lines 343–355, sharpened `3n - (√(12n + 1) - 1) / 2` bound):
  `IsNearSuperperfect.sigma_le_three_mul_sub_sqrt`.
- Lemma 28 (`main.tex` lines 358–359, `2 ∣ n` and `5 ∥ n` exclusion) & line 303 formalization note:
  `not_isNearOrDeficientSuperperfect_of_two_dvd_of_isExactDivisor_five`,
  `not_isNearOrDeficientSuperperfect_of_two_dvd_of_five_dvd_of_not_twenty_five_dvd`,
  `counterexample_literal_q_lemma25_one_thirty_six`,
  `counterexample_literal_q_lemma28_ten`.

## Formalization notes

In Section 3 (`main.tex` line 301), the authors introduce *deficient superperfect* numbers
(`2n - d = σ(σ(n))` for a positive divisor `d ∣ n`) as the natural counterpart detected alongside
near superperfect numbers (`2n + d = σ(σ(n))`), citing *deficient-perfect* numbers (`2n - d = σ(n)`)
by analogy. Two lines later (`main.tex` line 303), `Q` is written literally as the set of numbers
that are "either near superperfect or are deficient perfect" instead of "deficient superperfect".
Under that literal reading (`IsNearSuperperfect n ∨ IsDeficientPerfect n`), the exclusions
for `8 ∥ n` (`n > 8`, Lemma 25, `\label{no 8s lemma}`) and for `2 ∣ n` with `5 ∥ n` (Lemma 28,
`main.tex` line 358) do not hold: `n = 136 = 8 · 17` satisfies `8 ∥ 136`, `136 > 8`, and
`σ(136) = 270 = 2 · 136 - 2` (`counterexample_literal_q_lemma25_one_thirty_six`), while `n = 10`
satisfies `2 ∣ 10`, `5 ∥ 10`, and `σ(10) = 18 = 2 · 10 - 2`
(`counterexample_literal_q_lemma28_ten`). Formalizing `Q` as `IsNearOrDeficientSuperperfect`
(near superperfect or deficient superperfect, matching line 301 and the `σ(σ(n)) ≤ 3n` arguments
throughout Section 3) validates every result in Section 3 uniformly. In addition, the proof of
Proposition 21 (`main.tex` line 307) writes out only the `2n + d = σ(σ(n))` case; the
`2n - d = σ(σ(n))` case has the same odd parity when `n` is odd
(`IsNearOrDeficientSuperperfect.odd_sigma_sigma_of_odd`).
-/

public section

namespace Papers.arxiv_2505_08160

open Nat Finset
open scoped ArithmeticFunction.sigma

/-! ### 1. Private Divisor-Sum and Parity Helpers -/

section Helpers

private lemma sigma_one_prime_eq {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa using ArithmeticFunction.sigma_prime_pow_succ (j := 1) hp 0

private lemma sigma_one_mul_le (c s : ℕ) : σ 1 c * s ≤ σ 1 (c * s) := by
  rcases eq_or_ne c 0 with rfl | hc0; · simp
  rcases eq_or_ne s 0 with rfl | hs0; · simp
  have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
  let emb : ℕ ↪ ℕ := ⟨(· * s), fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hs_pos h⟩
  have hsub : c.divisors.map emb ⊆ (c * s).divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_map.mp hx
    exact mem_divisors.mpr ⟨mul_dvd_mul_right (dvd_of_mem_divisors hd) s, mul_ne_zero hc0 hs0⟩
  calc σ 1 c * s = (∑ d ∈ c.divisors, d) * s := by rw [ArithmeticFunction.sigma_one_apply]
    _ = ∑ d ∈ c.divisors, d * s := Finset.sum_mul _ _ _
    _ = ∑ x ∈ c.divisors.map emb, x := (Finset.sum_map c.divisors emb id).symm
    _ ≤ ∑ x ∈ (c * s).divisors, x := Finset.sum_le_sum_of_subset hsub
    _ = σ 1 (c * s) := (ArithmeticFunction.sigma_one_apply (c * s)).symm

private lemma one_add_sigma_one_mul_le {c k : ℕ} (hc0 : c ≠ 0) (hk : 2 ≤ k) :
    1 + σ 1 c * k ≤ σ 1 (c * k) := by
  have hk0 : k ≠ 0 := by omega
  let emb : ℕ ↪ ℕ := ⟨(· * k), fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right (by omega) h⟩
  have h1_notMem : 1 ∉ c.divisors.map emb := by
    intro hmem
    obtain ⟨d, hd, hdk⟩ := mem_map.mp hmem
    have hd1 : 1 ≤ d := pos_of_mem_divisors hd
    change d * k = 1 at hdk
    nlinarith
  have hsub : insert 1 (c.divisors.map emb) ⊆ (c * k).divisors := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact mem_divisors.mpr ⟨one_dvd _, mul_ne_zero hc0 hk0⟩
    · obtain ⟨d, hd, rfl⟩ := mem_map.mp hx'
      exact mem_divisors.mpr ⟨mul_dvd_mul_right (dvd_of_mem_divisors hd) k, mul_ne_zero hc0 hk0⟩
  calc 1 + σ 1 c * k = 1 + (∑ d ∈ c.divisors, d) * k := by rw [ArithmeticFunction.sigma_one_apply]
    _ = 1 + ∑ d ∈ c.divisors, d * k := by rw [Finset.sum_mul]
    _ = 1 + ∑ x ∈ c.divisors.map emb, x := congrArg (1 + ·) (Finset.sum_map c.divisors emb id).symm
    _ = ∑ x ∈ insert 1 (c.divisors.map emb), x :=
      (Finset.sum_insert (f := fun x ↦ x) h1_notMem).symm
    _ ≤ ∑ x ∈ (c * k).divisors, x := Finset.sum_le_sum_of_subset hsub
    _ = σ 1 (c * k) := (ArithmeticFunction.sigma_one_apply (c * k)).symm

private lemma self_le_sigma_one (m : ℕ) : m ≤ σ 1 m := by
  simpa using sigma_one_mul_le 1 m

private lemma add_one_le_sigma_one {m : ℕ} (hm : 2 ≤ m) : m + 1 ≤ σ 1 m := by
  have h := one_add_sigma_one_mul_le one_ne_zero hm
  have h1 : σ 1 1 = 1 := by simp
  rw [h1, one_mul] at h
  omega

private lemma odd_sigma_one_two_pow (k : ℕ) : Odd (σ 1 (2 ^ k)) := by
  rw [sigma_one_two_pow_eq, pow_succ']
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  exact ⟨2 ^ k - 1, by omega⟩

private lemma odd_sigma_one_odd_prime_pow_iff {p : ℕ} (hp : p.Prime) (ho : Odd p) (e : ℕ) :
    Odd (σ 1 (p ^ e)) ↔ Even e := by
  induction e with
  | zero => simp
  | succ m ih =>
    rw [ArithmeticFunction.sigma_prime_pow_succ hp m, pow_one, odd_iff, even_iff]
    rw [odd_iff, even_iff] at ih
    have hp1 : p % 2 = 1 := odd_iff.mp ho
    rw [Nat.add_mod, Nat.mul_mod, hp1]
    omega

private lemma odd_finset_prod_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih => rw [prod_cons, Nat.odd_mul, ih, forall_mem_cons]

private lemma odd_sigma_one_iff_isSquare_of_odd {c : ℕ} (ho : Odd c) :
    Odd (σ 1 c) ↔ IsSquare c := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at ho
  have hprod : σ 1 c = ∏ p ∈ c.primeFactors, σ 1 (p ^ c.factorization p) := by
    conv_lhs => rw [← prod_factorization_pow_eq_self hc0]
    simpa [Finsupp.prod, support_factorization] using
      sigma_one_prod_prime_pow (S := c.primeFactors)
        (fun p hp ↦ prime_of_mem_primeFactors hp) c.factorization
  rw [hprod, odd_finset_prod_iff, isSquare_iff_even_factorization]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · by_cases hmem : p ∈ c.primeFactors
    · exact (odd_sigma_one_odd_prime_pow_iff hp
        (ho.of_dvd_nat (dvd_of_mem_primeFactors hmem)) _).mp (h p hmem)
    · have h0 : c.factorization p = 0 := by
        rw [mem_primeFactors, not_and, not_and_or] at hmem
        rcases hmem hp with hnd | hne
        · exact factorization_eq_zero_of_not_dvd hnd
        · exact absurd hc0 hne
      simp [h0]
  · have hpr : p.Prime := prime_of_mem_primeFactors hp
    exact (odd_sigma_one_odd_prime_pow_iff hpr
      (ho.of_dvd_nat (dvd_of_mem_primeFactors hp)) _).mpr (h p hpr)

end Helpers

/-! ### 2. Odd `σ 1` Characterization and Odd Candidates in `Q` -/

section OddSigmaCharacterization

/-- For every positive integer `a`, `σ 1 a` is odd if and only if `a = 2 ^ k * m ^ 2` for some
`k : ℕ` and some odd `m : ℕ`. -/
theorem odd_sigma_one_iff_exists_two_pow_mul_odd_sq {a : ℕ} (ha : 0 < a) :
    Odd (σ 1 a) ↔ ∃ k m : ℕ, Odd m ∧ a = 2 ^ k * m ^ 2 := by
  refine ⟨fun hodd ↦ ?_, fun ⟨k, m, hm, ha_eq⟩ ↦ ?_⟩
  · obtain ⟨k, c, hc_odd, rfl⟩ := exists_eq_two_pow_mul_odd ha.ne'
    have hcop : (2 ^ k).Coprime c := (coprime_two_left.mpr hc_odd).pow_left k
    rw [hcop.sigma_one_mul, Nat.odd_mul] at hodd
    obtain ⟨m, rfl⟩ := (odd_sigma_one_iff_isSquare_of_odd hc_odd).mp hodd.2
    exact ⟨k, m, (Nat.odd_mul.mp hc_odd).1, by ring⟩
  · subst ha_eq
    have hm2_odd : Odd (m ^ 2) := hm.pow
    have hcop : (2 ^ k).Coprime (m ^ 2) := (coprime_two_left.mpr hm2_odd).pow_left k
    rw [hcop.sigma_one_mul, Nat.odd_mul]
    exact ⟨odd_sigma_one_two_pow k,
      (odd_sigma_one_iff_isSquare_of_odd hm2_odd).mpr ⟨m, sq m⟩⟩

/-- If `n` is odd and near or deficient superperfect, then `σ 1 n = 2 ^ k * m ^ 2` for some
`k : ℕ` and some odd `m : ℕ`. -/
theorem IsNearOrDeficientSuperperfect.exists_sigma_eq_two_pow_mul_odd_sq {n : ℕ}
    (hq : IsNearOrDeficientSuperperfect n) (ho : Odd n) :
    ∃ k m : ℕ, Odd m ∧ σ 1 n = 2 ^ k * m ^ 2 :=
  (odd_sigma_one_iff_exists_two_pow_mul_odd_sq
    (ArithmeticFunction.sigma_pos 1 n hq.pos.ne')).mp (hq.odd_sigma_sigma_of_odd ho)

end OddSigmaCharacterization

/-! ### 3. Upper Bound `σ 1 n ≤ 3 * n`, Even Abundant `σ 1 n`, and `6 ∣ n` -/

section BoundsAndSixDvd

/-- Every near or deficient superperfect number `n` satisfies `σ 1 n ≤ 3 * n`. -/
theorem IsNearOrDeficientSuperperfect.sigma_le_three_mul {n : ℕ}
    (hq : IsNearOrDeficientSuperperfect n) : σ 1 n ≤ 3 * n :=
  (self_le_sigma_one (σ 1 n)).trans hq.sigma_sigma_le_three_mul

/-- If `2 ∣ σ 1 n` and `2 * n < σ 1 n`, then `n` is neither near superperfect nor deficient
superperfect. -/
theorem not_isNearOrDeficientSuperperfect_of_two_dvd_sigma_of_two_mul_lt {n : ℕ}
    (h2 : 2 ∣ σ 1 n) (hlt : 2 * n < σ 1 n) : ¬ IsNearOrDeficientSuperperfect n := by
  intro hq
  have hn : 0 < n := hq.pos
  obtain ⟨k, hk⟩ := h2
  have hk2 : 2 ≤ k := by omega
  have hsum : 1 + 3 * k ≤ σ 1 (2 * k) := by
    have h := one_add_sigma_one_mul_le (by decide : 2 ≠ 0) hk2
    rwa [sigma_one_prime_eq prime_two] at h
  have hle := hq.sigma_sigma_le_three_mul
  rw [hk] at hle hlt
  omega

/-- If `6 ∣ n` and `n` is near or deficient superperfect, then `n = 2 ^ m * b ^ 2` for some
`m : ℕ` and some odd `b : ℕ`. -/
theorem IsNearOrDeficientSuperperfect.exists_two_pow_mul_odd_sq_of_six_dvd {n : ℕ}
    (h6 : 6 ∣ n) (hq : IsNearOrDeficientSuperperfect n) :
    ∃ m b : ℕ, Odd b ∧ n = 2 ^ m * b ^ 2 := by
  have hn : 0 < n := hq.pos
  have hσ6 : σ 1 6 = 12 := by rw [ArithmeticFunction.sigma_one_apply]; decide
  obtain ⟨k, rfl⟩ := h6
  have hk1 : 1 ≤ k := by omega
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hle := hq.sigma_sigma_le_three_mul
    have h12_28 : σ 1 12 = 28 := by rw [ArithmeticFunction.sigma_one_apply]; decide
    rw [mul_one, hσ6, h12_28] at hle
    omega
  · have hgt : 2 * (6 * k) < σ 1 (6 * k) := by
      have h := one_add_sigma_one_mul_le (by decide : 6 ≠ 0) hk2
      rw [hσ6] at h
      omega
    have hnot2 : ¬ 2 ∣ σ 1 (6 * k) := fun h2 ↦
      not_isNearOrDeficientSuperperfect_of_two_dvd_sigma_of_two_mul_lt h2 hgt hq
    have hodd : Odd (σ 1 (6 * k)) := odd_iff.mpr (by omega)
    exact (odd_sigma_one_iff_exists_two_pow_mul_odd_sq hn).mp hodd

/-- If `6 ∣ n` and `n` is near or deficient superperfect, then `n = 2 ^ m * a` for some `m : ℕ` and
some odd square `a : ℕ`. -/
theorem IsNearOrDeficientSuperperfect.exists_eq_two_pow_mul_odd_sq_of_six_dvd {n : ℕ}
    (h6 : 6 ∣ n) (hq : IsNearOrDeficientSuperperfect n) :
    ∃ m a : ℕ, Odd a ∧ IsSquare a ∧ n = 2 ^ m * a := by
  obtain ⟨m, b, hb, hneq⟩ := hq.exists_two_pow_mul_odd_sq_of_six_dvd h6
  exact ⟨m, b ^ 2, hb.pow, ⟨b, sq b⟩, hneq⟩

end BoundsAndSixDvd

/-! ### 4. Exact-Divisor Exclusions at `8` and `(3, p)` -/

section ExactDivisorEightAndThree

/-- If `8` is an exact divisor of `n` (`8 ∥ n`) and `8 < n`, then `n` is neither near superperfect
nor deficient superperfect. -/
theorem not_isNearOrDeficientSuperperfect_of_isExactDivisor_eight_of_gt {n : ℕ}
    (h8 : TauCeti.Nat.IsExactDivisor 8 n) (hgt : 8 < n) :
    ¬ IsNearOrDeficientSuperperfect n := by
  intro hq
  obtain ⟨hdvd, hcop⟩ := TauCeti.Nat.isExactDivisor_iff.mp h8
  set m := n / 8
  have hn_eq : n = 8 * m := (Nat.mul_div_cancel' hdvd).symm
  have hm2 : 2 ≤ m := by omega
  have hσ8 : σ 1 8 = 15 := by simpa using sigma_one_two_pow_eq 3
  have hσn : σ 1 n = 15 * σ 1 m := by rw [hn_eq, hcop.sigma_one_mul, hσ8]
  set s := σ 1 m
  have hs_ge : m + 1 ≤ s := add_one_le_sigma_one hm2
  have hsum : 24 * s ≤ σ 1 (15 * s) := by
    have h := sigma_one_mul_le 15 s
    have hσ15 : σ 1 15 = 24 := by rw [ArithmeticFunction.sigma_one_apply]; decide
    rwa [hσ15] at h
  have hle := hq.sigma_sigma_le_three_mul
  rw [hσn] at hle
  omega

/-- If `8 ∣ n`, `¬ 16 ∣ n`, and `8 < n`, then `n` is neither near superperfect nor deficient
superperfect. -/
theorem not_isNearOrDeficientSuperperfect_of_eight_dvd_of_not_sixteen_dvd {n : ℕ}
    (h8 : 8 ∣ n) (h16 : ¬ 16 ∣ n) (hgt : 8 < n) : ¬ IsNearOrDeficientSuperperfect n := by
  have hex : TauCeti.Nat.IsExactDivisor 8 n := by
    rw [TauCeti.Nat.isExactDivisor_iff, show (8 : ℕ) = 2 ^ 3 from rfl,
      coprime_pow_left_iff (by decide), prime_two.coprime_iff_not_dvd]
    exact ⟨h8, fun hd ↦ h16 (by simpa using Nat.mul_dvd_of_dvd_div h8 hd)⟩
  exact not_isNearOrDeficientSuperperfect_of_isExactDivisor_eight_of_gt hex hgt

/-- If `3` and an odd prime `p ≡ 2 (mod 3)` are both exact divisors of `n`, then `n` is neither
near superperfect nor deficient superperfect. -/
theorem not_isNearOrDeficientSuperperfect_of_isExactDivisor_three_and_prime_mod_eq_two
    {n p : ℕ} (h3 : TauCeti.Nat.IsExactDivisor 3 n) (hp : p.Prime) (hoddp : Odd p)
    (hpmod : p % 3 = 2) (hpn : TauCeti.Nat.IsExactDivisor p n) :
    ¬ IsNearOrDeficientSuperperfect n := by
  intro hq
  have hn : 0 < n := hq.pos
  have hp_odd_mod : p % 2 = 1 := odd_iff.mp hoddp
  have h6p : 6 ∣ p + 1 := ⟨(p + 1) / 6, by omega⟩
  obtain ⟨t, ht⟩ := h6p
  have ht1 : 1 ≤ t := by omega
  have hcop3p : Nat.Coprime 3 p := prime_three.coprime_iff_not_dvd.mpr (by omega)
  have h3p : TauCeti.Nat.IsExactDivisor (3 * p) n := h3.mul hpn hcop3p
  obtain ⟨hdvd, hcopm⟩ := TauCeti.Nat.isExactDivisor_iff.mp h3p
  set m := n / (3 * p)
  have hn_eq : n = 3 * p * m := (Nat.mul_div_cancel' hdvd).symm
  have hm_pos : 0 < m := by
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0, mul_zero] at hn_eq; omega
    · exact Nat.pos_of_ne_zero hm0
  have hσm_pos : 0 < σ 1 m := ArithmeticFunction.sigma_pos 1 m hm_pos.ne'
  have hm_le : m ≤ σ 1 m := self_le_sigma_one m
  have hσn : σ 1 n = 24 * (t * σ 1 m) := by
    rw [hn_eq, hcopm.sigma_one_mul, hcop3p.sigma_one_mul, sigma_one_prime_eq prime_three,
      sigma_one_prime_eq hp, ht]
    ring
  set k := t * σ 1 m
  have hk_pos : 1 ≤ k := Nat.mul_pos ht1 hσm_pos
  have hsum : 60 * k ≤ σ 1 (24 * k) := by
    have h := sigma_one_mul_le 24 k
    have hσ24 : σ 1 24 = 60 := by rw [ArithmeticFunction.sigma_one_apply]; decide
    rwa [hσ24] at h
  have h3n_lt : 3 * n < 54 * k := by
    calc 3 * n = 9 * p * m := by rw [hn_eq]; ring
      _ ≤ 9 * p * σ 1 m := Nat.mul_le_mul_left _ hm_le
      _ < 54 * t * σ 1 m := Nat.mul_lt_mul_of_pos_right (by omega) hσm_pos
      _ = 54 * k := by ring
  have hle := hq.sigma_sigma_le_three_mul
  rw [hσn] at hle
  omega

/-- Divisibility phrasing of the `(3, p)` exclusion: if `3 ∣ n`, `¬ 9 ∣ n`, and `p` is an odd
prime with `p % 3 = 2`, `p ∣ n`, and `¬ p ^ 2 ∣ n`, then `n` is neither near superperfect nor
deficient superperfect. -/
theorem not_isNearOrDeficientSuperperfect_of_three_not_nine_dvd_of_prime_mod_three_eq_two
    {n p : ℕ} (h3 : 3 ∣ n) (h9 : ¬ 9 ∣ n) (hp : p.Prime) (hoddp : Odd p)
    (hpmod : p % 3 = 2) (hpn : p ∣ n) (hpsq : ¬ p ^ 2 ∣ n) :
    ¬ IsNearOrDeficientSuperperfect n :=
  not_isNearOrDeficientSuperperfect_of_isExactDivisor_three_and_prime_mod_eq_two
    (TauCeti.Nat.IsExactDivisor.of_not_sq_dvd prime_three h3 (by simpa using h9))
    hp hoddp hpmod (TauCeti.Nat.IsExactDivisor.of_not_sq_dvd hp hpn hpsq)

end ExactDivisorEightAndThree

/-! ### 5. Sharpened Square-Root Bound for Near Superperfect Numbers -/

section SharpenedBound

private lemma add_sqrt_le_sigma_one_of_not_prime {S : ℕ} (hS : 1 < S) (hnp : ¬ S.Prime) :
    (S : ℝ) + Real.sqrt (S : ℝ) ≤ (σ 1 S : ℝ) := by
  set q := S.minFac
  have hq_pr : q.Prime := S.minFac_prime hS.ne'
  have hq2 : 2 ≤ q := hq_pr.two_le
  have hq_dvd : q ∣ S := S.minFac_dvd
  set d := S / q
  have hqd_le : q ≤ d := S.minFac_le_div (by omega) hnp
  have hmul : q * d = S := Nat.mul_div_cancel' hq_dvd
  have hd_lt : d < S := by nlinarith
  have hS_le_sq : S ≤ d ^ 2 := by
    calc S = q * d := hmul.symm
      _ ≤ d * d := Nat.mul_le_mul_right d hqd_le
      _ = d ^ 2 := (sq d).symm
  have hsqrt : Real.sqrt (S : ℝ) ≤ (d : ℝ) :=
    (Real.sqrt_le_left (Nat.cast_nonneg d)).mpr (by exact_mod_cast hS_le_sq)
  have hsum_nat : d + S ≤ σ 1 S := by
    have hsub : ({d, S} : Finset ℕ) ⊆ S.divisors := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hq_dvd, by omega⟩
      · rw [mem_singleton.mp hx']
        exact mem_divisors_self S (by omega)
    calc d + S = ∑ x ∈ ({d, S} : Finset ℕ), x :=
          (Finset.sum_pair (f := fun x ↦ x) hd_lt.ne).symm
      _ ≤ ∑ x ∈ S.divisors, x := Finset.sum_le_sum_of_subset hsub
      _ = σ 1 S := (ArithmeticFunction.sigma_one_apply S).symm
  have hsum_real : (d : ℝ) + (S : ℝ) ≤ (σ 1 S : ℝ) := by exact_mod_cast hsum_nat
  linarith

private lemma not_prime_sigma_of_isNearSuperperfect_of_not_two_pow {n : ℕ}
    (h : IsNearSuperperfect n) (hn2pow : ¬ ∃ k : ℕ, n = 2 ^ k) :
    1 < σ 1 n ∧ ¬ (σ 1 n).Prime := by
  have hn_pos : 0 < n := h.pos
  have hn1 : n ≠ 1 := fun e ↦ not_isNearSuperperfect_one (e ▸ h)
  have hn2 : 2 ≤ n := by omega
  have hσ3 : 3 ≤ σ 1 n := by have := add_one_le_sigma_one hn2; omega
  refine ⟨by omega, fun hpr ↦ ?_⟩
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨k, m, hm_odd, rfl⟩ := exists_eq_two_pow_mul_odd hn_pos.ne'
    have hk1 : 1 ≤ k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [pow_zero, one_mul] at hev
        exact absurd hm_odd (Nat.not_odd_iff_even.mpr hev)
      · omega
    have hm1 : m ≠ 1 := fun hm ↦ hn2pow ⟨k, by simp [hm]⟩
    have hm3 : 3 ≤ m := by
      have hm_mod := odd_iff.mp hm_odd
      omega
    have hcop : (2 ^ k).Coprime m := (coprime_two_left.mpr hm_odd).pow_left k
    rw [hcop.sigma_one_mul] at hpr
    have hA : 3 ≤ σ 1 (2 ^ k) := by
      rw [sigma_one_two_pow_eq]
      have hpow : 4 ≤ 2 ^ (k + 1) :=
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hB : 4 ≤ σ 1 m := by have := add_one_le_sigma_one (by omega : 2 ≤ m); omega
    rcases hpr.eq_one_or_self_of_dvd (σ 1 (2 ^ k)) (dvd_mul_right _ _) with h1 | heq
    · omega
    · nlinarith
  · have hq : IsNearOrDeficientSuperperfect n := isNearOrDeficientSuperperfect_iff.mpr (Or.inl h)
    obtain ⟨k, b, hb_odd, hσ_eq⟩ := hq.exists_sigma_eq_two_pow_mul_odd_sq hodd
    rw [hσ_eq] at hpr hσ3
    rcases eq_or_ne b 1 with rfl | hb1
    · simp only [one_pow, mul_one] at hpr hσ3
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · norm_num at hσ3
        · norm_num at hσ3
        · omega
      have h2eq : 2 = 2 ^ k :=
        (prime_dvd_prime_iff_eq prime_two hpr).mp (dvd_pow_self 2 (by omega))
      omega
    · have hb3 : 3 ≤ b := by
        have hb_mod := odd_iff.mp hb_odd
        omega
      have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rcases hpr.eq_one_or_self_of_dvd b ⟨2 ^ k * b, by ring⟩ with h1 | heq
      · omega
      · nlinarith

/-- Every near superperfect number `n` satisfies the sharpened divisor-sum bound
`σ 1 n ≤ 3 * n - (√(12 * n + 1) - 1) / 2`. -/
theorem IsNearSuperperfect.sigma_le_three_mul_sub_sqrt {n : ℕ} (h : IsNearSuperperfect n) :
    (σ 1 n : ℝ) ≤ 3 * (n : ℝ) - (Real.sqrt (12 * (n : ℝ) + 1) - 1) / 2 := by
  by_cases hpow : ∃ k : ℕ, n = 2 ^ k
  · obtain ⟨k, rfl⟩ := hpow
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hσ : (σ 1 (2 ^ k) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) - 1 := by
      have hnat : σ 1 (2 ^ k) + 1 = 2 * 2 ^ k := by
        rw [sigma_one_two_pow_eq, pow_succ']
        omega
      have hreal : (σ 1 (2 ^ k) : ℝ) + 1 = 2 * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hsqrt : Real.sqrt (12 * ((2 ^ k : ℕ) : ℝ) + 1) ≤ 2 * ((2 ^ k : ℕ) : ℝ) + 3 := by
      refine (Real.sqrt_le_left (by positivity)).mpr ?_
      nlinarith
    linarith
  · obtain ⟨hS1, hnp⟩ := not_prime_sigma_of_isNearSuperperfect_of_not_two_pow h hpow
    have hcomp := add_sqrt_le_sigma_one_of_not_prime hS1 hnp
    have hle_nat := (isNearOrDeficientSuperperfect_iff.mpr (Or.inl h)).sigma_sigma_le_three_mul
    have hle_real : (σ 1 (σ 1 n) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hle_nat
    set w : ℝ := (Real.sqrt (12 * (n : ℝ) + 1) - 1) / 2
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (12 * (n : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hw_nn : 0 ≤ w := by dsimp [w]; linarith
    have hw_eq : w ^ 2 + w = 3 * (n : ℝ) := by
      have hsq : (2 * w + 1) ^ 2 = 12 * (n : ℝ) + 1 := by
        have h2w : 2 * w + 1 = Real.sqrt (12 * (n : ℝ) + 1) := by dsimp [w]; ring
        rw [h2w, Real.sq_sqrt (by positivity)]
      linarith
    by_contra! hgt
    have hw2_lt : w ^ 2 < (σ 1 n : ℝ) := by linarith
    have hw_lt_sqrt : w < Real.sqrt (σ 1 n : ℝ) := by
      calc w = Real.sqrt (w ^ 2) := (Real.sqrt_sq hw_nn).symm
        _ < Real.sqrt (σ 1 n : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg w) hw2_lt
    linarith

end SharpenedBound

/-! ### 6. Exact-Divisor Exclusion at `(2, 5)` and Literal-`Q` Counterexamples -/

section ExactDivisorFiveAndCounterexamples

/-- If `2 ∣ n` and `5` is an exact divisor of `n` (`5 ∥ n`), then `n` is neither near superperfect
nor deficient superperfect. -/
theorem not_isNearOrDeficientSuperperfect_of_two_dvd_of_isExactDivisor_five {n : ℕ}
    (h2 : 2 ∣ n) (h5 : TauCeti.Nat.IsExactDivisor 5 n) :
    ¬ IsNearOrDeficientSuperperfect n := by
  intro hq
  have hn : 0 < n := hq.pos
  obtain ⟨k, u, hu_odd, hn_eq⟩ := exists_eq_two_pow_mul_odd hn.ne'
  have hk1 : 1 ≤ k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [pow_zero, one_mul] at hn_eq
      subst hn_eq
      exact absurd hu_odd (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2))
    · omega
  have h5_dvd : 5 ∣ n := h5.dvd
  have h25_ndvd : ¬ 25 ∣ n := by simpa using h5.not_sq_dvd (by decide)
  have hcop5_2k : Nat.Coprime 5 (2 ^ k) :=
    (prime_five.coprime_iff_not_dvd.mpr (by decide)).pow_right k
  have h5u : 5 ∣ u := hcop5_2k.dvd_of_dvd_mul_left (hn_eq ▸ h5_dvd)
  have h25u : ¬ 25 ∣ u := fun hdu ↦ h25_ndvd (hn_eq ▸ dvd_mul_of_dvd_right hdu (2 ^ k))
  have h5_exact_u : TauCeti.Nat.IsExactDivisor 5 u :=
    TauCeti.Nat.IsExactDivisor.of_not_sq_dvd prime_five h5u (by simpa using h25u)
  obtain ⟨_, hcop5m⟩ := TauCeti.Nat.isExactDivisor_iff.mp h5_exact_u
  set m := u / 5
  have hu_eq : u = 5 * m := (Nat.mul_div_cancel' h5u).symm
  have hm_pos : 0 < m := by
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0, mul_zero] at hu_eq; rw [hu_eq, mul_zero] at hn_eq; omega
    · exact Nat.pos_of_ne_zero hm0
  have hσm_pos : 0 < σ 1 m := ArithmeticFunction.sigma_pos 1 m hm_pos.ne'
  have hm_le : m ≤ σ 1 m := self_le_sigma_one m
  have hcop2u : (2 ^ k).Coprime u := (coprime_two_left.mpr hu_odd).pow_left k
  have hσn : σ 1 n = 6 * (2 ^ (k + 1) - 1) * σ 1 m := by
    rw [hn_eq, hcop2u.sigma_one_mul, hu_eq, hcop5m.sigma_one_mul, sigma_one_two_pow_eq,
      sigma_one_prime_eq prime_five]
    ring
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hσn1 : σ 1 n = 18 * σ 1 m := by norm_num at hσn; linarith
    set s := σ 1 m
    have hsum : 39 * s ≤ σ 1 (18 * s) := by
      have h := sigma_one_mul_le 18 s
      have hσ18 : σ 1 18 = 39 := by rw [ArithmeticFunction.sigma_one_apply]; decide
      rwa [hσ18] at h
    have hle := hq.sigma_sigma_le_three_mul
    rw [hσn1] at hle
    have hn10 : n = 10 * m := by rw [hn_eq, hu_eq]; ring
    omega
  · have h2_dvd_σ : 2 ∣ σ 1 n := ⟨3 * (2 ^ (k + 1) - 1) * σ 1 m, by rw [hσn]; ring⟩
    have hpow4 : 4 ≤ 2 ^ k :=
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
    have hcoef : 10 * 2 ^ k < 6 * (2 ^ (k + 1) - 1) := by
      rw [pow_succ']
      omega
    have h2n_lt : 2 * n < σ 1 n := by
      calc 2 * n = 10 * 2 ^ k * m := by rw [hn_eq, hu_eq]; ring
        _ ≤ 10 * 2 ^ k * σ 1 m := Nat.mul_le_mul_left _ hm_le
        _ < 6 * (2 ^ (k + 1) - 1) * σ 1 m := Nat.mul_lt_mul_of_pos_right hcoef hσm_pos
        _ = σ 1 n := hσn.symm
    exact not_isNearOrDeficientSuperperfect_of_two_dvd_sigma_of_two_mul_lt h2_dvd_σ h2n_lt hq

/-- Divisibility phrasing of the `(2, 5)` exclusion: if `2 ∣ n`, `5 ∣ n`, and `¬ 25 ∣ n`, then `n`
is neither near superperfect nor deficient superperfect. -/
theorem not_isNearOrDeficientSuperperfect_of_two_dvd_of_five_dvd_of_not_twenty_five_dvd {n : ℕ}
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h25 : ¬ 25 ∣ n) : ¬ IsNearOrDeficientSuperperfect n :=
  not_isNearOrDeficientSuperperfect_of_two_dvd_of_isExactDivisor_five h2
    (TauCeti.Nat.IsExactDivisor.of_not_sq_dvd prime_five h5 (by simpa using h25))

/-- Counterexample (`n = 10`) showing that `2 ∣ n` and `5 ∥ n` do not exclude `n` from the literal
disjunction `IsNearSuperperfect n ∨ IsDeficientPerfect n` (`10` is deficient-perfect with `d = 2`
since `σ 1 10 + 2 = 20`). -/
theorem counterexample_literal_q_lemma28_ten :
    2 ∣ 10 ∧ TauCeti.Nat.IsExactDivisor 5 10 ∧
      (IsNearSuperperfect 10 ∨ IsDeficientPerfect 10) := by
  refine ⟨by decide, TauCeti.Nat.isExactDivisor_iff.mpr ⟨by decide, by decide⟩, Or.inr ?_⟩
  rw [isDeficientPerfect_iff_mem_divisors]
  refine ⟨by decide, 2, mem_divisors.mpr ⟨by decide, by decide⟩, ?_⟩
  rw [ArithmeticFunction.sigma_one_apply]
  decide

/-- Counterexample (`n = 136 = 8 * 17`) showing that `8 ∥ n` and `8 < n` do not exclude `n` from
the literal disjunction `IsNearSuperperfect n ∨ IsDeficientPerfect n` (`136` is deficient-perfect
with `d = 2` since `σ 1 136 + 2 = 272 = 2 * 136`). -/
theorem counterexample_literal_q_lemma25_one_thirty_six :
    TauCeti.Nat.IsExactDivisor 8 136 ∧ 8 < 136 ∧
      (IsNearSuperperfect 136 ∨ IsDeficientPerfect 136) := by
  refine ⟨TauCeti.Nat.isExactDivisor_iff.mpr ⟨by decide, by decide⟩, by decide, Or.inr ?_⟩
  rw [isDeficientPerfect_iff_mem_divisors]
  refine ⟨by decide, 2, mem_divisors.mpr ⟨by decide, by decide⟩, ?_⟩
  have hcop : (8 : ℕ).Coprime 17 := by norm_num
  have hp17 : (17 : ℕ).Prime := by norm_num
  have hσ8 : σ 1 8 = 15 := by simpa using sigma_one_two_pow_eq 3
  rw [show (136 : ℕ) = 8 * 17 by norm_num, hcop.sigma_one_mul, hσ8, sigma_one_prime_eq hp17]

end ExactDivisorFiveAndCounterexamples

end Papers.arxiv_2505_08160
