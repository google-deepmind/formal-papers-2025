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
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequence Properties, Conjectures, and Open Questions for $\sigma^+$ and $\varphi^+$

This module formalizes the sequence properties of $\{\sigma^+(n)\}_{n=1}^\infty$ and
$\{\varphi^+(n)\}_{n=1}^\infty$ (infinitely many repeated values, infinitely many non-trivial
three-term arithmetic progressions, and local growth at primes $q = 2p - 1$ for $p \in
\text{OEIS A005382}$ with $p > 2$), together with canonical `Prop` definitions for Conjectures 1--2
and Open Questions 1--6 from Sagar Mandal,
*"Divisibility and Sequence Properties of $\sigma^+$ and $\varphi^+$"* (`arXiv:2508.11660v2`).

## Main declarations

- `Papers.arxiv_2508_11660.infinite_sigmaPlus_equal_pairs`: infinitude of distinct positive
  pairs $(n, m)$ with $\sigma^+(n) = \sigma^+(m)$, witnessed by $(2^k \cdot 5, 2^{k-1} \cdot 9)$.
- `Papers.arxiv_2508_11660.infinite_sigmaPlus_arithProg3`,
  `Papers.arxiv_2508_11660.infinite_sigmaPlus_arithProg3_values`: infinitude of index triples
  and distinct value triples forming three-term arithmetic progressions in
  $\{\sigma^+(n)\}_{n=1}^\infty$, witnessed by $(2^k, 2^{k+2}, 2^k \cdot 5)$.
- `Papers.arxiv_2508_11660.infinite_totientPlus_equal_pairs`: infinitude of distinct positive
  pairs $(n, m)$ with $\varphi^+(n) = \varphi^+(m)$, witnessed by $(7p, 9p)$ ($p \notin \{3, 7\}$).
- `Papers.arxiv_2508_11660.infinite_totientPlus_arithProg3`,
  `Papers.arxiv_2508_11660.infinite_totientPlus_arithProg3_values`: infinitude of index triples
  and distinct value triples forming three-term arithmetic progressions in
  $\{\varphi^+(n)\}_{n=1}^\infty$, witnessed by $(3p, 7p, 11p)$ ($p \ge 13$).
- `Papers.arxiv_2508_11660.IsA005382Prime`, `Papers.arxiv_2508_11660.isA005382Prime_three`,
  `Papers.arxiv_2508_11660.totientPlus_lt_succ_of_isA005382Prime`: for every prime $p > 2$
  such that $q = 2p - 1$ is prime (witnessed by $p = 3$), $\varphi^+(q) < \varphi^+(q + 1)$.
- `Papers.arxiv_2508_11660.SigmaPlusPrimeConjecture`,
  `Papers.arxiv_2508_11660.TotientPlusPrimeConjecture`: Conjectures 1 and 2 of the paper.
- `Papers.arxiv_2508_11660.OpenQuestion1` .. `Papers.arxiv_2508_11660.OpenQuestion6`:
  Open Questions 1 through 6 of the paper.

## Source correspondence

- `main.tex` (`arXiv:2508.11660v2`):
  - Open question 1 (lines 133--134): `OpenQuestion1`, `openQuestion1_iff`.
  - Open questions 2--3 (lines 191--192): `OpenQuestion2`, `openQuestion2_iff`, `OpenQuestion3`,
    `openQuestion3_iff`.
  - Theorem (lines 195--202): `infinite_sigmaPlus_equal_pairs`.
  - Theorem (lines 203--211): `infinite_sigmaPlus_arithProg3`,
    `infinite_sigmaPlus_arithProg3_values`.
  - Conjecture 1 (`\label{c1}`, line 213): `SigmaPlusPrimeConjecture`,
    `sigmaPlusPrimeConjecture_iff`.
  - Open questions 4--5 (lines 269--271): `OpenQuestion4`, `openQuestion4_iff`, `OpenQuestion5`,
    `openQuestion5_iff`.
  - Theorem (lines 274--280): `infinite_totientPlus_equal_pairs`.
  - Theorem (lines 281--288): `infinite_totientPlus_arithProg3`,
    `infinite_totientPlus_arithProg3_values`.
  - Theorem (lines 290--295): `IsA005382Prime`, `isA005382Prime_iff`, `isA005382Prime_three`,
    `totientPlus_lt_succ_of_isA005382Prime`.
  - Open question 6 (line 297): `OpenQuestion6`, `openQuestion6_iff`.
  - Conjecture 2 (line 299): `TotientPlusPrimeConjecture`, `totientPlusPrimeConjecture_iff`.

## Proof notes

- In the proof of the three-term arithmetic progression theorem for $\sigma^+$ (line 208), the
  third parameter is written $c = 2^{k+1} \cdot 5$, whereas the displayed identity on line 209
  evaluates $\sigma^+(2^k) + \sigma^+(2^k \cdot 5) = 2^{k+1} + 2^{k+1} \cdot 7 = 2^{k+4} =
  2\sigma^+(2^{k+2})$. The formalization uses the intended triple $(2^k, 2^{k+2}, 2^k \cdot 5)$.
-/

public section

namespace Papers.arxiv_2508_11660

section Helpers

private lemma sum_range_two_pow_add_one (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), 2 ^ j + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma sigmaPlus_two_pow {k : ℕ} (hk : 0 < k) :
    (2 ^ k).sigmaPlus = 2 ^ (k + 1) := by
  rw [Nat.sigmaPlus_prime_pow Nat.prime_two hk,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  exact sum_range_two_pow_add_one k

private lemma sigmaPlus_nine : (9 : ℕ).sigmaPlus = 14 := by
  have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
  rw [h9, Nat.sigmaPlus_prime_pow Nat.prime_three (by decide : 0 < 2),
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
  simp [Finset.sum_range_succ]

private lemma totientPlus_nine : (9 : ℕ).totientPlus = 7 := by
  have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
  rw [h9, Nat.totientPlus_prime_pow Nat.prime_three (by decide : 0 < 2)]
  norm_num

private lemma prime_coprime_of_lt {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hlt : a < p) :
    a.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
    Nat.not_lt.mpr (Nat.le_of_dvd ha hdvd) hlt).symm

end Helpers

/-- In the sequence $\{\sigma^+(n)\}_{n=1}^\infty$, there exist infinitely many pairs
$(n, m) \in \mathbb{N}^2$ with $n \neq m$ such that $\sigma^+(n) = \sigma^+(m)$. -/
theorem infinite_sigmaPlus_equal_pairs :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ p.1.sigmaPlus = p.2.sigmaPlus}.Infinite := by
  let f : ℕ → ℕ × ℕ := fun k ↦ (2 ^ (k + 2) * 5, 2 ^ (k + 1) * 9)
  have hinj : Function.Injective f := by
    intro a b hab
    have hfst : 2 ^ (a + 2) * 5 = 2 ^ (b + 2) * 5 := congrArg Prod.fst hab
    have hpow : 2 ^ (a + 2) = 2 ^ (b + 2) := Nat.eq_of_mul_eq_mul_right (by decide) hfst
    have hab2 : a + 2 = b + 2 := Nat.pow_right_injective (by decide) hpow
    omega
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro _ ⟨k, rfl⟩
  dsimp only [f, Set.mem_ofPred_eq]
  have hcop5 : (2 ^ (k + 2)).Coprime 5 := (by decide : (2 : ℕ).Coprime 5).pow_left _
  have hcop9 : (2 ^ (k + 1)).Coprime 9 := (by decide : (2 : ℕ).Coprime 9).pow_left _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (pow_pos (by decide) _) (by decide)
  · exact Nat.mul_pos (pow_pos (by decide) _) (by decide)
  · intro heq
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := by ring
    have hpos : 0 < 2 ^ (k + 1) := pow_pos (by decide) _
    omega
  · rw [Nat.sigmaPlus_mul hcop5, Nat.sigmaPlus_mul hcop9,
      sigmaPlus_two_pow (by omega), sigmaPlus_two_pow (by omega),
      Nat.sigmaPlus_prime Nat.prime_five, sigmaPlus_nine]
    ring

/-- The sequence $\{\sigma^+(n)\}_{n=1}^\infty$ contains infinitely many non-trivial three-term
arithmetic progressions. -/
theorem infinite_sigmaPlus_arithProg3 :
    {t : ℕ × ℕ × ℕ |
      1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      t.1.sigmaPlus < t.2.1.sigmaPlus ∧ t.2.1.sigmaPlus < t.2.2.sigmaPlus ∧
      2 * t.2.1.sigmaPlus = t.1.sigmaPlus + t.2.2.sigmaPlus}.Infinite := by
  let f : ℕ → ℕ × ℕ × ℕ := fun k ↦ (2 ^ (k + 1), 2 ^ (k + 3), 2 ^ (k + 1) * 5)
  have hinj : Function.Injective f := by
    intro a b hab
    have hfst : 2 ^ (a + 1) = 2 ^ (b + 1) := congrArg Prod.fst hab
    have hab1 : a + 1 = b + 1 := Nat.pow_right_injective (by decide) hfst
    omega
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro _ ⟨k, rfl⟩
  dsimp only [f, Set.mem_ofPred_eq]
  have hcop5 : (2 ^ (k + 1)).Coprime 5 := (by decide : (2 : ℕ).Coprime 5).pow_left _
  have ha_pos : 0 < 2 ^ (k + 1) := pow_pos (by decide) _
  have hb_pos : 0 < 2 ^ (k + 3) := pow_pos (by decide) _
  have hb_eq : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
  have hsp_a : (2 ^ (k + 1)).sigmaPlus = 2 ^ (k + 2) := sigmaPlus_two_pow (by omega)
  have hsp_b : (2 ^ (k + 3)).sigmaPlus = 4 * 2 ^ (k + 2) := by
    rw [sigmaPlus_two_pow (by omega)]
    ring
  have hsp_c : (2 ^ (k + 1) * 5).sigmaPlus = 7 * 2 ^ (k + 2) := by
    rw [Nat.sigmaPlus_mul hcop5, hsp_a, Nat.sigmaPlus_prime Nat.prime_five]
    ring
  have hsp_pos : 0 < 2 ^ (k + 2) := pow_pos (by decide) _
  rw [hsp_a, hsp_b, hsp_c]
  refine ⟨ha_pos, hb_pos, Nat.mul_pos ha_pos (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb_eq]; omega
  · rw [hb_eq]; omega
  · omega
  · omega
  · ring

/-- The set of distinct value triples $(u, v, w)$ forming non-trivial three-term arithmetic
progressions attained by $\{\sigma^+(n)\}_{n=1}^\infty$ at strictly increasing positive indices
is infinite. -/
theorem infinite_sigmaPlus_arithProg3_values :
    {v : ℕ × ℕ × ℕ |
      v.1 < v.2.1 ∧ v.2.1 < v.2.2 ∧ 2 * v.2.1 = v.1 + v.2.2 ∧
      ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧
        a.sigmaPlus = v.1 ∧ b.sigmaPlus = v.2.1 ∧ c.sigmaPlus = v.2.2}.Infinite := by
  let g : ℕ → ℕ × ℕ × ℕ := fun k ↦ (2 ^ (k + 2), 4 * 2 ^ (k + 2), 7 * 2 ^ (k + 2))
  have hinj : Function.Injective g := by
    intro a b hab
    have hfst : 2 ^ (a + 2) = 2 ^ (b + 2) := congrArg Prod.fst hab
    have hab2 : a + 2 = b + 2 := Nat.pow_right_injective (by decide) hfst
    omega
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro _ ⟨k, rfl⟩
  dsimp only [g, Set.mem_ofPred_eq]
  have hcop5 : (2 ^ (k + 1)).Coprime 5 := (by decide : (2 : ℕ).Coprime 5).pow_left _
  have ha_pos : 0 < 2 ^ (k + 1) := pow_pos (by decide) _
  have hb_eq : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
  have hsp_a : (2 ^ (k + 1)).sigmaPlus = 2 ^ (k + 2) := sigmaPlus_two_pow (by omega)
  have hsp_b : (2 ^ (k + 3)).sigmaPlus = 4 * 2 ^ (k + 2) := by
    rw [sigmaPlus_two_pow (by omega)]
    ring
  have hsp_c : (2 ^ (k + 1) * 5).sigmaPlus = 7 * 2 ^ (k + 2) := by
    rw [Nat.sigmaPlus_mul hcop5, hsp_a, Nat.sigmaPlus_prime Nat.prime_five]
    ring
  have hsp_pos : 0 < 2 ^ (k + 2) := pow_pos (by decide) _
  refine ⟨by omega, by omega, by ring, 2 ^ (k + 1), 2 ^ (k + 3), 2 ^ (k + 1) * 5,
    ha_pos, ?_, ?_, hsp_a, hsp_b, hsp_c⟩
  · rw [hb_eq]; omega
  · rw [hb_eq]; omega

/-- In the sequence $\{\varphi^+(n)\}_{n=1}^\infty$, there exist infinitely many pairs
$(n, m) \in \mathbb{N}^2$ with $n \neq m$ such that $\varphi^+(n) = \varphi^+(m)$. -/
theorem infinite_totientPlus_equal_pairs :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ p.1.totientPlus = p.2.totientPlus}.Infinite := by
  have hprimes : {p : ℕ | p.Prime ∧ 7 < p}.Infinite := by
    refine Set.Infinite.mono ?_ (Nat.infinite_setOfPred_prime.sdiff (Set.finite_le_nat 7))
    intro p hp
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le] at hp ⊢
    exact hp
  let f : ℕ → ℕ × ℕ := fun p ↦ (7 * p, 9 * p)
  have hinj : Function.Injective f := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (congrArg Prod.fst hab)
  refine Set.Infinite.mono ?_ (hprimes.image hinj.injOn)
  rintro _ ⟨p, ⟨hp, hp7⟩, rfl⟩
  dsimp only [f, Set.mem_ofPred_eq]
  have hcop7 : (7 : ℕ).Coprime p := prime_coprime_of_lt hp (by decide) hp7
  have hcop9 : (9 : ℕ).Coprime p := by
    have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [h9]
    exact (prime_coprime_of_lt hp (by decide) (by omega)).pow_left 2
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [Nat.totientPlus_mul hcop7, Nat.totientPlus_mul hcop9,
    Nat.totientPlus_prime Nat.prime_seven, totientPlus_nine, Nat.totientPlus_prime hp]

/-- The sequence $\{\varphi^+(n)\}_{n=1}^\infty$ contains infinitely many non-trivial three-term
arithmetic progressions. -/
theorem infinite_totientPlus_arithProg3 :
    {t : ℕ × ℕ × ℕ |
      1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      t.1.totientPlus < t.2.1.totientPlus ∧ t.2.1.totientPlus < t.2.2.totientPlus ∧
      2 * t.2.1.totientPlus = t.1.totientPlus + t.2.2.totientPlus}.Infinite := by
  have hprimes : {p : ℕ | p.Prime ∧ 13 ≤ p}.Infinite := by
    refine Set.Infinite.mono ?_ (Nat.infinite_setOfPred_prime.sdiff (Set.finite_le_nat 12))
    intro p hp
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le] at hp ⊢
    exact ⟨hp.1, by omega⟩
  let f : ℕ → ℕ × ℕ × ℕ := fun p ↦ (3 * p, 7 * p, 11 * p)
  have hinj : Function.Injective f := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (congrArg Prod.fst hab)
  refine Set.Infinite.mono ?_ (hprimes.image hinj.injOn)
  rintro _ ⟨p, ⟨hp, hp13⟩, rfl⟩
  dsimp only [f, Set.mem_ofPred_eq]
  have hcop3 : (3 : ℕ).Coprime p := prime_coprime_of_lt hp (by decide) (by omega)
  have hcop7 : (7 : ℕ).Coprime p := prime_coprime_of_lt hp (by decide) (by omega)
  have hcop11 : (11 : ℕ).Coprime p := prime_coprime_of_lt hp (by decide) (by omega)
  have ha : (3 * p).totientPlus = 3 * p := by
    rw [Nat.totientPlus_mul hcop3, Nat.totientPlus_prime Nat.prime_three, Nat.totientPlus_prime hp]
  have hb : (7 * p).totientPlus = 7 * p := by
    rw [Nat.totientPlus_mul hcop7, Nat.totientPlus_prime Nat.prime_seven, Nat.totientPlus_prime hp]
  have hc : (11 * p).totientPlus = 11 * p := by
    rw [Nat.totientPlus_mul hcop11, Nat.totientPlus_prime (by decide : Nat.Prime 11),
      Nat.totientPlus_prime hp]
  rw [ha, hb, hc]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The set of distinct value triples $(u, v, w)$ forming non-trivial three-term arithmetic
progressions attained by $\{\varphi^+(n)\}_{n=1}^\infty$ at strictly increasing positive indices
is infinite. -/
theorem infinite_totientPlus_arithProg3_values :
    {v : ℕ × ℕ × ℕ |
      v.1 < v.2.1 ∧ v.2.1 < v.2.2 ∧ 2 * v.2.1 = v.1 + v.2.2 ∧
      ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧
        a.totientPlus = v.1 ∧ b.totientPlus = v.2.1 ∧ c.totientPlus = v.2.2}.Infinite := by
  have hprimes : {p : ℕ | p.Prime ∧ 13 ≤ p}.Infinite := by
    refine Set.Infinite.mono ?_ (Nat.infinite_setOfPred_prime.sdiff (Set.finite_le_nat 12))
    intro p hp
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le] at hp ⊢
    exact ⟨hp.1, by omega⟩
  let g : ℕ → ℕ × ℕ × ℕ := fun p ↦ (3 * p, 7 * p, 11 * p)
  have hinj : Function.Injective g := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (congrArg Prod.fst hab)
  refine Set.Infinite.mono ?_ (hprimes.image hinj.injOn)
  rintro _ ⟨p, ⟨hp, hp13⟩, rfl⟩
  dsimp only [g, Set.mem_ofPred_eq]
  have hcop3 : (3 : ℕ).Coprime p := prime_coprime_of_lt hp (by decide) (by omega)
  have hcop7 : (7 : ℕ).Coprime p := prime_coprime_of_lt hp (by decide) (by omega)
  have hcop11 : (11 : ℕ).Coprime p := prime_coprime_of_lt hp (by decide) (by omega)
  have ha : (3 * p).totientPlus = 3 * p := by
    rw [Nat.totientPlus_mul hcop3, Nat.totientPlus_prime Nat.prime_three, Nat.totientPlus_prime hp]
  have hb : (7 * p).totientPlus = 7 * p := by
    rw [Nat.totientPlus_mul hcop7, Nat.totientPlus_prime Nat.prime_seven, Nat.totientPlus_prime hp]
  have hc : (11 * p).totientPlus = 11 * p := by
    rw [Nat.totientPlus_mul hcop11, Nat.totientPlus_prime (by decide : Nat.Prime 11),
      Nat.totientPlus_prime hp]
  exact ⟨by omega, by omega, by omega, 3 * p, 7 * p, 11 * p,
    by omega, by omega, by omega, ha, hb, hc⟩

/-- Predicate characterizing primes $p$ in OEIS A005382, i.e., primes $p$ for which $2p - 1$ is
also prime. -/
def IsA005382Prime (p : ℕ) : Prop :=
  p.Prime ∧ (2 * p - 1).Prime

/-- Unfolding lemma for `IsA005382Prime`. -/
@[simp]
theorem isA005382Prime_iff (p : ℕ) :
    IsA005382Prime p ↔ p.Prime ∧ (2 * p - 1).Prime :=
  Iff.rfl

/-- Non-vacuity witness for `totientPlus_lt_succ_of_isA005382Prime`: $p = 3$ with
$q = 2 \cdot 3 - 1 = 5$ witnesses `IsA005382Prime p ∧ 2 < p`. -/
theorem isA005382Prime_three : IsA005382Prime 3 ∧ 2 < 3 :=
  ⟨⟨Nat.prime_three, Nat.prime_five⟩, by decide⟩

/-- For every prime $p \in \text{OEIS A005382}$ with $p > 2$, letting $q = 2p - 1$, one has
$\varphi^+(q) < \varphi^+(q + 1)$. -/
theorem totientPlus_lt_succ_of_isA005382Prime {p : ℕ} (hp : IsA005382Prime p) (hp2 : 2 < p) :
    (2 * p - 1).totientPlus < (2 * p - 1 + 1).totientPlus := by
  have hsucc : 2 * p - 1 + 1 = 2 * p := by omega
  have hcop : (2 : ℕ).Coprime p := prime_coprime_of_lt hp.1 (by decide) hp2
  rw [hsucc, Nat.totientPlus_prime hp.2, Nat.totientPlus_mul hcop,
    Nat.totientPlus_prime Nat.prime_two, Nat.totientPlus_prime hp.1]
  omega

/-- **Conjecture 1** of `arXiv:2508.11660v2`: for every prime $q \ge 3$, there exist infinitely
many pairs $(p, n) \in \mathbb{N}^2$ with $p$ prime and $n \ge 1$ such that
$\sigma^+(n) = 2p - q$. -/
def SigmaPlusPrimeConjecture : Prop :=
  ∀ q : ℕ, q.Prime → 3 ≤ q →
    {pair : ℕ × ℕ |
      pair.1.Prime ∧ 1 ≤ pair.2 ∧
      (pair.2.sigmaPlus : ℤ) = 2 * (pair.1 : ℤ) - (q : ℤ)}.Infinite

/-- Unfolding lemma for `SigmaPlusPrimeConjecture`. -/
@[simp]
theorem sigmaPlusPrimeConjecture_iff :
    SigmaPlusPrimeConjecture ↔
      ∀ q : ℕ, q.Prime → 3 ≤ q →
        {pair : ℕ × ℕ |
          pair.1.Prime ∧ 1 ≤ pair.2 ∧
          (pair.2.sigmaPlus : ℤ) = 2 * (pair.1 : ℤ) - (q : ℤ)}.Infinite :=
  Iff.rfl

/-- **Conjecture 2** of `arXiv:2508.11660v2`: for every prime $q \ge 3$, there exist infinitely
many pairs $(p, n) \in \mathbb{N}^2$ with $p$ prime and $n \ge 1$ such that
$\varphi^+(n) = 2p - q$. -/
def TotientPlusPrimeConjecture : Prop :=
  ∀ q : ℕ, q.Prime → 3 ≤ q →
    {pair : ℕ × ℕ |
      pair.1.Prime ∧ 1 ≤ pair.2 ∧
      (pair.2.totientPlus : ℤ) = 2 * (pair.1 : ℤ) - (q : ℤ)}.Infinite

/-- Unfolding lemma for `TotientPlusPrimeConjecture`. -/
@[simp]
theorem totientPlusPrimeConjecture_iff :
    TotientPlusPrimeConjecture ↔
      ∀ q : ℕ, q.Prime → 3 ≤ q →
        {pair : ℕ × ℕ |
          pair.1.Prime ∧ 1 ≤ pair.2 ∧
          (pair.2.totientPlus : ℤ) = 2 * (pair.1 : ℤ) - (q : ℤ)}.Infinite :=
  Iff.rfl

/-- **Open Question 1** of `arXiv:2508.11660v2`: are there infinitely many positive composite
integers $n$ such that $n + 1 \mid \sigma(n)$? -/
def OpenQuestion1 : Prop :=
  {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ n + 1 ∣ ArithmeticFunction.sigma 1 n}.Infinite

/-- Unfolding lemma for `OpenQuestion1`. -/
@[simp]
theorem openQuestion1_iff :
    OpenQuestion1 ↔
      {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ n + 1 ∣ ArithmeticFunction.sigma 1 n}.Infinite :=
  Iff.rfl

/-- **Open Question 2** of `arXiv:2508.11660v2`: does there exist any positive composite integer
$n$ such that $n + 1 \mid \sigma^+(n)$? -/
def OpenQuestion2 : Prop :=
  ∃ n : ℕ, 1 < n ∧ ¬ n.Prime ∧ n + 1 ∣ n.sigmaPlus

/-- Unfolding lemma for `OpenQuestion2`. -/
@[simp]
theorem openQuestion2_iff :
    OpenQuestion2 ↔ ∃ n : ℕ, 1 < n ∧ ¬ n.Prime ∧ n + 1 ∣ n.sigmaPlus :=
  Iff.rfl

/-- **Open Question 3** of `arXiv:2508.11660v2`: are there infinitely many positive composite
integers $n$ such that $n + 1 \mid \sigma^+(n)$? -/
def OpenQuestion3 : Prop :=
  {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ n + 1 ∣ n.sigmaPlus}.Infinite

/-- Unfolding lemma for `OpenQuestion3`. -/
@[simp]
theorem openQuestion3_iff :
    OpenQuestion3 ↔ {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ n + 1 ∣ n.sigmaPlus}.Infinite :=
  Iff.rfl

/-- **Open Question 4** of `arXiv:2508.11660v2`: does there exist any positive composite integer
$n \neq 4$ such that $\varphi^+(n) \mid (n - 1)$? -/
def OpenQuestion4 : Prop :=
  ∃ n : ℕ, 1 < n ∧ ¬ n.Prime ∧ n ≠ 4 ∧ n.totientPlus ∣ n - 1

/-- Unfolding lemma for `OpenQuestion4`. -/
@[simp]
theorem openQuestion4_iff :
    OpenQuestion4 ↔ ∃ n : ℕ, 1 < n ∧ ¬ n.Prime ∧ n ≠ 4 ∧ n.totientPlus ∣ n - 1 :=
  Iff.rfl

/-- **Open Question 5** of `arXiv:2508.11660v2`: are there infinitely many positive composite
integers $n$ such that $\varphi^+(n) \mid (n - 1)$? -/
def OpenQuestion5 : Prop :=
  {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ n.totientPlus ∣ n - 1}.Infinite

/-- Unfolding lemma for `OpenQuestion5`. -/
@[simp]
theorem openQuestion5_iff :
    OpenQuestion5 ↔ {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ n.totientPlus ∣ n - 1}.Infinite :=
  Iff.rfl

/-- **Open Question 6** of `arXiv:2508.11660v2`: are there infinitely many primes $p$ such that
$\varphi^+(p) < \varphi^+(p + 1)$? -/
def OpenQuestion6 : Prop :=
  {p : ℕ | p.Prime ∧ p.totientPlus < (p + 1).totientPlus}.Infinite

/-- Unfolding lemma for `OpenQuestion6`. -/
@[simp]
theorem openQuestion6_iff :
    OpenQuestion6 ↔ {p : ℕ | p.Prime ∧ p.totientPlus < (p + 1).totientPlus}.Infinite :=
  Iff.rfl

end Papers.arxiv_2508_11660
