module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varsha Jarali, Prasanna Poojary, Vadiraja
   Bhatta G. R, "Some more constructions of $n-$cycle permutation polynomials",
   arXiv:2506.21936v1, https://arxiv.org/abs/2506.21936. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21936.Preliminary

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Triple-Cycle Linear Binomials over $\mathbb{F}_{2^m}$

This module formalizes the second part of Section 4 (Theorem 4.1 and Corollary 4.1) of
Varsha Jarali, Prasanna Poojary, and Vadiraja Bhatta G. R.,
*Some more constructions of $n$-cycle permutation polynomials* (`arXiv:2506.21936v1`):

1. **Three-iterate expansion (`eval_iterate_three_linearBinomial`)**: over a finite field $F$ of
   cardinality $2^m$ ($m > 0$), for $F(X) = a X^{2^i} + b X^{2^j}$,
   $$F^{[3]}(x) = A_1 x^{2^{3i \bmod m}} + A_2 x^{2^{3j \bmod m}}
     + B_1 x^{2^{(2i + j) \bmod m}} + B_2 x^{2^{(i + 2j) \bmod m}},$$
   with $A_1 = a^{2^{2i} + 2^i + 1}$, $A_2 = b^{2^{2j} + 2^j + 1}$,
   $B_1 = a^{2^i + 1} b^{2^{2i}} + a^{2^{i+j} + 1} b^{2^i} + a^{2^{i+j} + 2^j} b$, and
   $B_2 = a b^{2^{i+j} + 2^i} + a^{2^j} b^{2^{i+j} + 1} + a^{2^{2j}} b^{2^j + 1}$.
2. **Triple-cycle classification (`linearBinomial_isCyclePermPoly_three_iff`,
   `not_isCyclePermPoly_three_linearBinomial_of_coprime`)**: for $a, b \in F^\times$ and
   $0 \le i < j < m$, $a X^{2^i} + b X^{2^j}$ is a $3$-cycle permutation polynomial over $F$ if
   and only if either $3 \mid m$ with $j - i \in \{m/3, 2m/3\}$ or $2 \mid m$ with $j - i = m/2$,
   and the corresponding merged Frobenius-power coefficients equal $1$ on $x^{2^0}$ and $0$
   elsewhere. In particular, no linear binomial is a $3$-cycle when $\gcd(m, 6) = 1$.
3. **Half-exponent specialization (`linearBinomial_half_isCyclePermPoly_three_iff`,
   `not_isCyclePermPoly_three_linearBinomial_half_of_subfield`)**: over $F_{2^{2k}}$ ($k > 0$),
   $a X^{2^k} + b X$ ($a, b \in F^\times$) is a $3$-cycle if and only if
   $b^3 + a^{2^k + 1} b^{2^k} = 1$ and $a^{2^k + 1} + b^2 + b^{2^k + 1} + b^{2^{k+1}} = 0$, which
   never holds when $a, b \in F_{2^k}^\times$.

## Main declarations

- `Papers.arxiv_2506_21936.eval_iterate_three_linearBinomial`
- `Papers.arxiv_2506_21936.not_isCyclePermPoly_three_linearBinomial_of_coprime`
- `Papers.arxiv_2506_21936.linearBinomial_isCyclePermPoly_three_iff`
- `Papers.arxiv_2506_21936.linearBinomial_isCyclePermPoly_three_of_three_mul_iff`
- `Papers.arxiv_2506_21936.linearBinomial_isCyclePermPoly_three_of_three_mul_two_iff`
- `Papers.arxiv_2506_21936.linearBinomial_isCyclePermPoly_three_of_two_mul_iff`
- `Papers.arxiv_2506_21936.linearBinomial_half_isCyclePermPoly_three_iff`
- `Papers.arxiv_2506_21936.not_isCyclePermPoly_three_linearBinomial_half_of_subfield`
- `Papers.arxiv_2506_21936.exists_linearBinomial_half_subfield_counterexample`

## Source correspondence

- `archive_format.tex` (`arXiv:2506.21936v1`, lines 482–616):
  - Theorem 4.1 (lines 482–512): `eval_iterate_three_linearBinomial`,
    `not_isCyclePermPoly_three_linearBinomial_of_coprime`,
    `linearBinomial_isCyclePermPoly_three_iff`, and specializations for $m = 3k$ and $m = 2k$.
  - Corollary 4.1 (lines 608–613): `linearBinomial_half_isCyclePermPoly_three_iff`,
    `not_isCyclePermPoly_three_linearBinomial_half_of_subfield`,
    `exists_linearBinomial_half_subfield_counterexample`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2506_21936

section LinearBinomials

private lemma add_pow_two_pow {F : Type*} [CommRing F] [CharP F 2] (u v : F) (r : ℕ) :
    (u + v) ^ 2 ^ r = u ^ 2 ^ r + v ^ 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul, ← pow_succ]

/-- Explicit $3$-iterate evaluation formula for a linear binomial $F(X) = a X^{2^i} + b X^{2^j}$
over a finite field $F$ of cardinality $2^m$. -/
theorem eval_iterate_three_linearBinomial {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m i j : ℕ} (hcard : Nat.card F = 2 ^ m) (a b x : F) :
    (fun y : F ↦ (C a * X ^ 2 ^ i + C b * X ^ 2 ^ j).eval y)^[3] x =
      a ^ (2 ^ (2 * i) + 2 ^ i + 1) * x ^ 2 ^ (3 * i % m) +
      b ^ (2 ^ (2 * j) + 2 ^ j + 1) * x ^ 2 ^ (3 * j % m) +
      (a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (i + j) + 1) * b ^ 2 ^ i +
        a ^ (2 ^ (i + j) + 2 ^ j) * b) * x ^ 2 ^ ((2 * i + j) % m) +
      (a * b ^ (2 ^ (i + j) + 2 ^ i) + a ^ 2 ^ j * b ^ (2 ^ (i + j) + 1) +
        a ^ 2 ^ (2 * j) * b ^ (2 ^ j + 1)) * x ^ 2 ^ ((i + 2 * j) % m) := by
  let P : F → F := fun y ↦ a * y ^ 2 ^ i + b * y ^ 2 ^ j
  have hev : (fun y : F ↦ (C a * X ^ 2 ^ i + C b * X ^ 2 ^ j).eval y) = P := by
    ext y
    simp [P]
  rw [hev, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
  have hP2 : P (P x) =
      a ^ (2 ^ i + 1) * x ^ 2 ^ (2 * i) +
      (a * b ^ 2 ^ i + a ^ 2 ^ j * b) * x ^ 2 ^ (i + j) +
      b ^ (2 ^ j + 1) * x ^ 2 ^ (2 * j) := by
    dsimp only [P]
    rw [add_pow_two_pow _ _ i, add_pow_two_pow _ _ j, mul_pow, mul_pow, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    have ha1 : a * (a ^ 2 ^ i * x ^ 2 ^ (i + i)) = a ^ (2 ^ i + 1) * x ^ 2 ^ (2 * i) := by
      rw [← mul_assoc, mul_comm a (a ^ 2 ^ i), ← pow_succ, show i + i = 2 * i by ring]
    have hb1 : b * (b ^ 2 ^ j * x ^ 2 ^ (j + j)) = b ^ (2 ^ j + 1) * x ^ 2 ^ (2 * j) := by
      rw [← mul_assoc, mul_comm b (b ^ 2 ^ j), ← pow_succ, show j + j = 2 * j by ring]
    have hab1 : a * (b ^ 2 ^ i * x ^ 2 ^ (j + i)) + b * (a ^ 2 ^ j * x ^ 2 ^ (i + j)) =
        (a * b ^ 2 ^ i + a ^ 2 ^ j * b) * x ^ 2 ^ (i + j) := by
      rw [show j + i = i + j by ring]
      ring
    rw [mul_add, mul_add, ha1, hb1]
    linear_combination hab1
  have hP3_raw : P (P (P x)) =
      a ^ (2 ^ (2 * i) + 2 ^ i + 1) * x ^ 2 ^ (3 * i) +
      b ^ (2 ^ (2 * j) + 2 ^ j + 1) * x ^ 2 ^ (3 * j) +
      (a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (i + j) + 1) * b ^ 2 ^ i +
        a ^ (2 ^ (i + j) + 2 ^ j) * b) * x ^ 2 ^ (2 * i + j) +
      (a * b ^ (2 ^ (i + j) + 2 ^ i) + a ^ 2 ^ j * b ^ (2 ^ (i + j) + 1) +
        a ^ 2 ^ (2 * j) * b ^ (2 ^ j + 1)) * x ^ 2 ^ (i + 2 * j) := by
    rw [hP2]
    dsimp only [P]
    simp only [add_pow_two_pow, mul_pow, ← pow_mul, ← pow_add]
    have ht1 : a * (a ^ ((2 ^ i + 1) * 2 ^ i) * x ^ 2 ^ (2 * i + i)) =
        a ^ (2 ^ (2 * i) + 2 ^ i + 1) * x ^ 2 ^ (3 * i) := by
      have hexp : (2 ^ i + 1) * 2 ^ i + 1 = 2 ^ (2 * i) + 2 ^ i + 1 := by
        rw [add_mul, one_mul, ← pow_add, show i + i = 2 * i by ring]
      rw [← mul_assoc, ← pow_succ', hexp, show 2 * i + i = 3 * i by ring]
    have ht2 : b * (b ^ ((2 ^ j + 1) * 2 ^ j) * x ^ 2 ^ (2 * j + j)) =
        b ^ (2 ^ (2 * j) + 2 ^ j + 1) * x ^ 2 ^ (3 * j) := by
      have hexp : (2 ^ j + 1) * 2 ^ j + 1 = 2 ^ (2 * j) + 2 ^ j + 1 := by
        rw [add_mul, one_mul, ← pow_add, show j + j = 2 * j by ring]
      rw [← mul_assoc, ← pow_succ', hexp, show 2 * j + j = 3 * j by ring]
    have ht3 : a * ((a ^ 2 ^ i * b ^ 2 ^ (i + i) + a ^ 2 ^ (j + i) * b ^ 2 ^ i) *
        x ^ 2 ^ (i + j + i)) =
        (a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (i + j) + 1) * b ^ 2 ^ i) *
          x ^ 2 ^ (2 * i + j) := by
      rw [show i + i = 2 * i by ring, show j + i = i + j by ring,
        show i + j + i = 2 * i + j by ring]; ring
    have ht4 : b * (a ^ ((2 ^ i + 1) * 2 ^ j) * x ^ 2 ^ (2 * i + j)) =
        a ^ (2 ^ (i + j) + 2 ^ j) * b * x ^ 2 ^ (2 * i + j) := by
      rw [show (2 ^ i + 1) * 2 ^ j = 2 ^ (i + j) + 2 ^ j by rw [add_mul, one_mul, ← pow_add]]; ring
    have ht5 : a * (b ^ ((2 ^ j + 1) * 2 ^ i) * x ^ 2 ^ (2 * j + i)) =
        a * b ^ (2 ^ (i + j) + 2 ^ i) * x ^ 2 ^ (i + 2 * j) := by
      rw [show (2 ^ j + 1) * 2 ^ i = 2 ^ (i + j) + 2 ^ i by
        rw [add_mul, one_mul, ← pow_add, add_comm j i], show 2 * j + i = i + 2 * j by ring]; ring
    have ht6 : b * ((a ^ 2 ^ j * b ^ 2 ^ (i + j) + a ^ 2 ^ (j + j) * b ^ 2 ^ j) *
        x ^ 2 ^ (i + j + j)) =
        (a ^ 2 ^ j * b ^ (2 ^ (i + j) + 1) + a ^ 2 ^ (2 * j) * b ^ (2 ^ j + 1)) *
          x ^ 2 ^ (i + 2 * j) := by
      rw [show j + j = 2 * j by ring, show i + j + j = i + 2 * j by ring]; ring
    rw [mul_add, mul_add, mul_add, mul_add, ht1, ht2, ht3, ht4, ht5, ht6]
    ring
  rw [hP3_raw,
    pow_q_pow_eq_of_modEq hcard x (Nat.mod_modEq (3 * i) m).symm,
    pow_q_pow_eq_of_modEq hcard x (Nat.mod_modEq (3 * j) m).symm,
    pow_q_pow_eq_of_modEq hcard x (Nat.mod_modEq (2 * i + j) m).symm,
    pow_q_pow_eq_of_modEq hcard x (Nat.mod_modEq (i + 2 * j) m).symm]

private lemma three_mul_sub_mod_eq_zero_iff {m i j : ℕ} (hm : 0 < m) (hij : i < j) (hjm : j < m) :
    (3 * (j - i)) % m = 0 ↔ 3 ∣ m ∧ (j - i = m / 3 ∨ j - i = 2 * m / 3) := by
  set d := j - i
  have hd_pos : 0 < d := by omega
  have hd_lt : d < m := by omega
  constructor
  · intro hmod
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hq_pos : 0 < q := by nlinarith
    have hq_lt : q < 3 := by nlinarith
    rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl
    · refine ⟨⟨d, by omega⟩, Or.inl (by omega)⟩
    · have h3dvd : 3 ∣ 2 * m := ⟨d, by omega⟩
      have h3m : 3 ∣ m := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3dvd
      refine ⟨h3m, Or.inr (by omega)⟩
  · rintro ⟨⟨k, rfl⟩, h1 | h2⟩
    · rw [h1, Nat.mul_div_cancel_left k (by decide : 0 < 3), Nat.mod_self]
    · have hk2 : 2 * (3 * k) / 3 = 2 * k := by omega
      rw [h2, hk2, show 3 * (2 * k) = (3 * k) * 2 by ring, Nat.mul_mod_right]

private lemma two_mul_sub_mod_eq_zero_iff {m i j : ℕ} (hm : 0 < m) (hij : i < j) (hjm : j < m) :
    (2 * (j - i)) % m = 0 ↔ 2 ∣ m ∧ j - i = m / 2 := by
  set d := j - i
  have hd_pos : 0 < d := by omega
  have hd_lt : d < m := by omega
  constructor
  · intro hmod
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hq_eq : q = 1 := by nlinarith
    subst hq_eq
    exact ⟨⟨d, by omega⟩, by omega⟩
  · rintro ⟨⟨k, rfl⟩, h1⟩
    rw [h1, Nat.mul_div_cancel_left k (by decide : 0 < 2), Nat.mod_self]

private lemma mod_eq_mod_add_iff {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + b) % m = a % m ↔ b = 0 := by
  rw [Nat.mod_eq_of_lt ha]
  constructor
  · intro h
    by_cases hab : a + b < m
    · rw [Nat.mod_eq_of_lt hab] at h
      omega
    · have hab2 : a + b - m < m := by omega
      rw [Nat.mod_eq_sub_mod (by omega : m ≤ a + b), Nat.mod_eq_of_lt hab2] at h
      omega
  · rintro rfl
    simp [Nat.mod_eq_of_lt ha]

private lemma fin_three_ite_eq_zero_iff {F : Type*} [AddCommMonoid F]
    {m i₁ i₂ i₃ : ℕ} (hi₁ : i₁ < m) (hi₂ : i₂ < m) (hi₃ : i₃ < m)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (v₁ v₂ v₃ : F) :
    (∀ r : Fin m, (if r.1 = i₁ then v₁ else 0) + (if r.1 = i₂ then v₂ else 0) +
        (if r.1 = i₃ then v₃ else 0) = 0) ↔
      v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0 := by
  constructor
  · intro h
    have e1 := h ⟨i₁, hi₁⟩
    have e2 := h ⟨i₂, hi₂⟩
    have e3 := h ⟨i₃, hi₃⟩
    simp only [h12, h12.symm, h13, h13.symm, h23, h23.symm, ↓reduceIte, add_zero, zero_add]
      at e1 e2 e3
    exact ⟨e1, e2, e3⟩
  · rintro ⟨rfl, rfl, rfl⟩ r
    simp

private lemma fin_two_ite_eq_zero_iff {F : Type*} [AddCommMonoid F]
    {m i₁ i₂ : ℕ} (hi₁ : i₁ < m) (hi₂ : i₂ < m) (h12 : i₁ ≠ i₂) (v₁ v₂ : F) :
    (∀ r : Fin m, (if r.1 = i₁ then v₁ else 0) + (if r.1 = i₂ then v₂ else 0) = 0) ↔
      v₁ = 0 ∧ v₂ = 0 := by
  constructor
  · intro h
    have e1 := h ⟨i₁, hi₁⟩
    have e2 := h ⟨i₂, hi₂⟩
    simp only [h12, h12.symm, ↓reduceIte, add_zero, zero_add] at e1 e2
    exact ⟨e1, e2⟩
  · rintro ⟨rfl, rfl⟩ r
    simp

private lemma mod_add_eq_mod_iff {m a b : ℕ} (hm : 0 < m) :
    a % m = (a + b) % m ↔ b % m = 0 := by
  constructor
  · intro h
    have hmod : (a % m + b % m) % m = a % m := by rw [← Nat.add_mod, h]
    exact (mod_eq_mod_add_iff (Nat.mod_lt a hm) (Nat.mod_lt b hm)).mp
      (by simpa [Nat.mod_eq_of_lt (Nat.mod_lt a hm)] using hmod)
  · intro h
    rw [Nat.add_mod, h, add_zero, Nat.mod_mod]

private lemma linearBinomial_isCyclePermPoly_three_core
    {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m i j : ℕ} (hm : 0 < m) (hij : i < j) (hjm : j < m) (hcard : Nat.card F = 2 ^ m)
    (A₁ A₂ B₁ B₂ : F) (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    (∀ x : F, A₁ * x ^ 2 ^ (3 * i % m) + A₂ * x ^ 2 ^ (3 * j % m) +
        B₁ * x ^ 2 ^ ((2 * i + j) % m) + B₂ * x ^ 2 ^ ((i + 2 * j) % m) = x) ↔
      (3 ∣ m ∧ (j - i = m / 3 ∨ j - i = 2 * m / 3) ∧
        (((3 * i) % m = 0 ∧ A₁ + A₂ = 1 ∧ B₁ = 0 ∧ B₂ = 0) ∨
         ((2 * i + j) % m = 0 ∧ A₁ + A₂ = 0 ∧ B₁ = 1 ∧ B₂ = 0) ∨
         ((i + 2 * j) % m = 0 ∧ A₁ + A₂ = 0 ∧ B₁ = 0 ∧ B₂ = 1))) ∨
      (2 ∣ m ∧ j - i = m / 2 ∧
        (((3 * i) % m = 0 ∧ A₁ + B₂ = 1 ∧ A₂ + B₁ = 0) ∨
         ((3 * j) % m = 0 ∧ A₁ + B₂ = 0 ∧ A₂ + B₁ = 1))) := by
  classical
  set d := j - i
  have hd_pos : 0 < d := by omega
  have hd_lt : d < m := by omega
  set r₁ : ℕ := (3 * i) % m
  set r₂ : ℕ := (3 * j) % m
  set r₃ : ℕ := (2 * i + j) % m
  set r₄ : ℕ := (i + 2 * j) % m
  let c : Fin m → F := fun r ↦
    (if r.1 = r₁ then A₁ else 0) + (if r.1 = r₂ then A₂ else 0) +
      (if r.1 = r₃ then B₁ else 0) + (if r.1 = r₄ then B₂ else 0) +
      (if r.1 = 0 then 1 else 0)
  have hsum_eq : ∀ x : F, (∑ r : Fin m, c r * x ^ 2 ^ r.1) =
      (A₁ * x ^ 2 ^ r₁ + A₂ * x ^ 2 ^ r₂ + B₁ * x ^ 2 ^ r₃ + B₂ * x ^ 2 ^ r₄) + x := by
    intro x
    simp only [c, add_mul, Finset.sum_add_distrib]
    have hterm : ∀ (e : ℕ) (v : F),
        (∑ r : Fin m, (if r.1 = e % m then v else 0) * x ^ 2 ^ r.1) = v * x ^ 2 ^ (e % m) := by
      intro e v
      let idx : Fin m := ⟨e % m, Nat.mod_lt e hm⟩
      rw [Finset.sum_eq_single idx]
      · simp [idx]
      · intro r _ hr
        have hne : r.1 ≠ e % m := fun h ↦ hr (Fin.ext h)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ idx) hnot
    have hterm0 : (∑ r : Fin m, (if r.1 = 0 then (1 : F) else 0) * x ^ 2 ^ r.1) = x := by
      have h0 := hterm 0 1
      simp only [Nat.zero_mod, pow_zero, pow_one, one_mul] at h0
      exact h0
    rw [hterm (3 * i) A₁, hterm (3 * j) A₂, hterm (2 * i + j) B₁, hterm (i + 2 * j) B₂, hterm0]
  have hiff_coeff : (∀ x : F, A₁ * x ^ 2 ^ r₁ + A₂ * x ^ 2 ^ r₂ +
      B₁ * x ^ 2 ^ r₃ + B₂ * x ^ 2 ^ r₄ = x) ↔ ∀ r : Fin m, c r = 0 := by
    have hsub : ∀ x : F, (A₁ * x ^ 2 ^ r₁ + A₂ * x ^ 2 ^ r₂ +
        B₁ * x ^ 2 ^ r₃ + B₂ * x ^ 2 ^ r₄ = x) ↔ (∑ r : Fin m, c r * x ^ 2 ^ r.1) = 0 :=
      fun x ↦ by rw [hsum_eq, CharTwo.add_eq_zero]
    simp_rw [hsub]
    exact ⟨eq_zero_of_sum_frobeniusPow_eq_zero hm hcard, fun hc x ↦ by simp [hc]⟩
  rw [hiff_coeff]
  have hr1_ne_r3 : r₁ ≠ r₃ := fun h ↦ by
    have hmod := (mod_add_eq_mod_iff hm).mp (by rwa [show 3 * i + d = 2 * i + j by omega])
    rw [Nat.mod_eq_of_lt hd_lt] at hmod; omega
  have hr2_ne_r4 : r₂ ≠ r₄ := fun h ↦ by
    have hmod := (mod_add_eq_mod_iff hm).mp
      (by rwa [show (i + 2 * j) + d = 3 * j by omega, eq_comm])
    rw [Nat.mod_eq_of_lt hd_lt] at hmod; omega
  have hr3_ne_r4 : r₃ ≠ r₄ := fun h ↦ by
    have hmod := (mod_add_eq_mod_iff hm).mp
      (by rwa [show (2 * i + j) + d = i + 2 * j by omega])
    rw [Nat.mod_eq_of_lt hd_lt] at hmod; omega
  have hr1_eq_r2_iff : r₁ = r₂ ↔ (3 * d) % m = 0 := by
    change (3 * i) % m = (3 * j) % m ↔ _
    rw [show 3 * j = 3 * i + 3 * d by omega]
    exact mod_add_eq_mod_iff hm
  have hr1_eq_r4_iff : r₁ = r₄ ↔ (2 * d) % m = 0 := by
    change (3 * i) % m = (i + 2 * j) % m ↔ _
    rw [show i + 2 * j = 3 * i + 2 * d by omega]
    exact mod_add_eq_mod_iff hm
  have hr2_eq_r3_iff : r₂ = r₃ ↔ (2 * d) % m = 0 := by
    change (3 * j) % m = (2 * i + j) % m ↔ _
    rw [show 3 * j = (2 * i + j) + 2 * d by omega, eq_comm]
    exact mod_add_eq_mod_iff hm
  have hnot_both : ¬ ((3 * d) % m = 0 ∧ (2 * d) % m = 0) := by
    rintro ⟨h3, h2⟩
    obtain ⟨q3, hq3⟩ := Nat.dvd_of_mod_eq_zero h3
    obtain ⟨q2, hq2⟩ := Nat.dvd_of_mod_eq_zero h2
    refine Nat.not_dvd_of_pos_of_lt hd_pos hd_lt ⟨q3 - q2, ?_⟩
    zify [show q2 ≤ q3 by nlinarith] at hq3 hq2 ⊢
    linear_combination hq3 - hq2
  by_cases h3d : (3 * d) % m = 0
  · have h2d : (2 * d) % m ≠ 0 := fun h2 ↦ hnot_both ⟨h3d, h2⟩
    have hr12 : r₁ = r₂ := hr1_eq_r2_iff.mpr h3d
    have hr14 : r₁ ≠ r₄ := fun h ↦ h2d (hr1_eq_r4_iff.mp h)
    have hnot2d : ∀ P : Prop, ¬ (2 ∣ m ∧ d = m / 2 ∧ P) :=
      fun P ⟨h2, hd2, _⟩ ↦ h2d ((two_mul_sub_mod_eq_zero_iff hm hij hjm).mpr ⟨h2, hd2⟩)
    obtain ⟨h3m, hd3⟩ := (three_mul_sub_mod_eq_zero_iff hm hij hjm).mp h3d
    change d = m / 3 ∨ d = 2 * m / 3 at hd3
    simp only [h3m, hd3, true_and, hnot2d, or_false]
    by_cases hr10 : r₁ = 0
    · have hr30 : r₃ ≠ 0 := fun h ↦ hr1_ne_r3 (hr10.trans h.symm)
      have hr40 : r₄ ≠ 0 := fun h ↦ hr14 (hr10.trans h.symm)
      simp only [hr10, hr30, hr40, true_and, false_and, or_false]
      have hc_eq : ∀ r : Fin m, c r = (if r.1 = 0 then A₁ + A₂ + 1 else 0) +
          (if r.1 = r₃ then B₁ else 0) + (if r.1 = r₄ then B₂ else 0) := fun r ↦ by
        dsimp only [c]; rw [← hr12, hr10]; split_ifs <;> ring
      simp_rw [hc_eq]
      rw [fin_three_ite_eq_zero_iff hm (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
        hr30.symm hr40.symm hr3_ne_r4]; simp only [CharTwo.add_eq_zero]
    · by_cases hr30 : r₃ = 0
      · have hr40 : r₄ ≠ 0 := fun h ↦ hr3_ne_r4 (hr30.trans h.symm)
        simp only [hr10, hr30, hr40, true_and, false_and, false_or, or_false]
        have hc_eq : ∀ r : Fin m, c r = (if r.1 = r₁ then A₁ + A₂ else 0) +
            (if r.1 = 0 then B₁ + 1 else 0) + (if r.1 = r₄ then B₂ else 0) := fun r ↦ by
          dsimp only [c]; rw [← hr12, hr30]; split_ifs <;> ring
        simp_rw [hc_eq]
        rw [fin_three_ite_eq_zero_iff (Nat.mod_lt _ hm) hm (Nat.mod_lt _ hm)
          hr10 hr14 hr40.symm]; simp only [CharTwo.add_eq_zero]
      · by_cases hr40 : r₄ = 0
        · simp only [hr10, hr30, hr40, true_and, false_and, false_or]
          have hc_eq : ∀ r : Fin m, c r = (if r.1 = r₁ then A₁ + A₂ else 0) +
              (if r.1 = r₃ then B₁ else 0) + (if r.1 = 0 then B₂ + 1 else 0) := fun r ↦ by
            dsimp only [c]; rw [← hr12, hr40]; split_ifs <;> ring
          simp_rw [hc_eq]
          rw [fin_three_ite_eq_zero_iff (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) hm
            hr1_ne_r3 hr10 hr30]; simp only [CharTwo.add_eq_zero]
        · simp only [hr10, hr30, hr40, false_and, or_self, iff_false]
          intro hc
          have h0 := hc ⟨0, hm⟩
          dsimp only [c] at h0
          rw [← hr12] at h0
          simp only [Ne.symm hr10, Ne.symm hr30, Ne.symm hr40, ↓reduceIte, zero_add] at h0
          exact one_ne_zero h0
  · have hnot3d : ∀ P : Prop, ¬ (3 ∣ m ∧ (d = m / 3 ∨ d = 2 * m / 3) ∧ P) :=
      fun P ⟨h3, hd3, _⟩ ↦ h3d ((three_mul_sub_mod_eq_zero_iff hm hij hjm).mpr ⟨h3, hd3⟩)
    by_cases h2d : (2 * d) % m = 0
    · have hr14 : r₁ = r₄ := hr1_eq_r4_iff.mpr h2d
      have hr23 : r₂ = r₃ := hr2_eq_r3_iff.mpr h2d
      have hr12 : r₁ ≠ r₂ := fun h ↦ h3d (hr1_eq_r2_iff.mp h)
      obtain ⟨h2m, hd2⟩ := (two_mul_sub_mod_eq_zero_iff hm hij hjm).mp h2d
      change d = m / 2 at hd2
      simp only [h2m, hnot3d, true_and, false_or]
      simp only [hd2, true_and]
      by_cases hr10 : r₁ = 0
      · have hr20 : r₂ ≠ 0 := fun h ↦ hr12 (hr10.trans h.symm)
        simp only [hr10, hr20, true_and, false_and, or_false]
        have hc_eq : ∀ r : Fin m, c r =
            (if r.1 = 0 then A₁ + B₂ + 1 else 0) + (if r.1 = r₂ then A₂ + B₁ else 0) :=
          fun r ↦ by dsimp only [c]; rw [← hr14, ← hr23, hr10]; split_ifs <;> ring
        simp_rw [hc_eq]
        rw [fin_two_ite_eq_zero_iff hm (Nat.mod_lt _ hm) hr20.symm]; simp only [CharTwo.add_eq_zero]
      · by_cases hr20 : r₂ = 0
        · simp only [hr10, hr20, true_and, false_and, false_or]
          have hc_eq : ∀ r : Fin m, c r =
              (if r.1 = r₁ then A₁ + B₂ else 0) + (if r.1 = 0 then A₂ + B₁ + 1 else 0) :=
            fun r ↦ by dsimp only [c]; rw [← hr14, ← hr23, hr20]; split_ifs <;> ring
          simp_rw [hc_eq]
          rw [fin_two_ite_eq_zero_iff (Nat.mod_lt _ hm) hm hr10]; simp only [CharTwo.add_eq_zero]
        · simp only [hr10, hr20, false_and, or_self, iff_false]
          intro hc
          have h0 := hc ⟨0, hm⟩
          dsimp only [c] at h0
          rw [← hr14, ← hr23] at h0
          simp only [Ne.symm hr10, Ne.symm hr20, ↓reduceIte, zero_add] at h0
          exact one_ne_zero h0
    · have hnot2d : ∀ P : Prop, ¬ (2 ∣ m ∧ d = m / 2 ∧ P) :=
        fun P ⟨h2, hd2, _⟩ ↦ h2d ((two_mul_sub_mod_eq_zero_iff hm hij hjm).mpr ⟨h2, hd2⟩)
      simp only [hnot3d, hnot2d, or_self, iff_false]
      have hr12 : r₁ ≠ r₂ := fun h ↦ h3d (hr1_eq_r2_iff.mp h)
      have hr14 : r₁ ≠ r₄ := fun h ↦ h2d (hr1_eq_r4_iff.mp h)
      have hr23 : r₂ ≠ r₃ := fun h ↦ h2d (hr2_eq_r3_iff.mp h)
      intro hc
      by_cases hr10 : r₁ = 0
      · have hr20 : r₂ ≠ 0 := fun h ↦ hr12 (hr10.trans h.symm)
        have h2 := hc ⟨r₂, Nat.mod_lt _ hm⟩
        dsimp only [c] at h2
        simp only [hr12.symm, hr23, hr2_ne_r4, hr20, ↓reduceIte, add_zero, zero_add] at h2
        exact hA₂ h2
      · have h1 := hc ⟨r₁, Nat.mod_lt _ hm⟩
        dsimp only [c] at h1
        simp only [hr12, hr1_ne_r3, hr14, hr10, ↓reduceIte, add_zero] at h1
        exact hA₁ h1

/-- Complete characterization of when a linear binomial $F(X) = a X^{2^i} + b X^{2^j}$
($a, b \in F^\times$, $0 \le i < j < m$) is a $3$-cycle permutation polynomial over $F_{2^m}$. -/
theorem linearBinomial_isCyclePermPoly_three_iff
    {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m i j : ℕ} (hm : 0 < m) (hij : i < j) (hjm : j < m) (hcard : Nat.card F = 2 ^ m)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsCyclePermPoly (C a * X ^ 2 ^ i + C b * X ^ 2 ^ j) 3 ↔
      (3 ∣ m ∧ (j - i = m / 3 ∨ j - i = 2 * m / 3) ∧
        (((3 * i) % m = 0 ∧
          a ^ (2 ^ (2 * i) + 2 ^ i + 1) + b ^ (2 ^ (2 * j) + 2 ^ j + 1) = 1 ∧
          a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (i + j) + 1) * b ^ 2 ^ i +
            a ^ (2 ^ (i + j) + 2 ^ j) * b = 0 ∧
          a * b ^ (2 ^ (i + j) + 2 ^ i) + a ^ 2 ^ j * b ^ (2 ^ (i + j) + 1) +
            a ^ 2 ^ (2 * j) * b ^ (2 ^ j + 1) = 0) ∨
         ((2 * i + j) % m = 0 ∧
          a ^ (2 ^ (2 * i) + 2 ^ i + 1) + b ^ (2 ^ (2 * j) + 2 ^ j + 1) = 0 ∧
          a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (i + j) + 1) * b ^ 2 ^ i +
            a ^ (2 ^ (i + j) + 2 ^ j) * b = 1 ∧
          a * b ^ (2 ^ (i + j) + 2 ^ i) + a ^ 2 ^ j * b ^ (2 ^ (i + j) + 1) +
            a ^ 2 ^ (2 * j) * b ^ (2 ^ j + 1) = 0) ∨
         ((i + 2 * j) % m = 0 ∧
          a ^ (2 ^ (2 * i) + 2 ^ i + 1) + b ^ (2 ^ (2 * j) + 2 ^ j + 1) = 0 ∧
          a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (i + j) + 1) * b ^ 2 ^ i +
            a ^ (2 ^ (i + j) + 2 ^ j) * b = 0 ∧
          a * b ^ (2 ^ (i + j) + 2 ^ i) + a ^ 2 ^ j * b ^ (2 ^ (i + j) + 1) +
            a ^ 2 ^ (2 * j) * b ^ (2 ^ j + 1) = 1))) ∨
      (2 ∣ m ∧ j - i = m / 2 ∧
        (((3 * i) % m = 0 ∧
          a ^ (2 ^ (2 * i) + 2 ^ i + 1) +
            (a * b ^ (2 ^ (i + j) + 2 ^ i) + a ^ 2 ^ j * b ^ (2 ^ (i + j) + 1) +
              a ^ 2 ^ (2 * j) * b ^ (2 ^ j + 1)) = 1 ∧
          b ^ (2 ^ (2 * j) + 2 ^ j + 1) +
            (a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (i + j) + 1) * b ^ 2 ^ i +
              a ^ (2 ^ (i + j) + 2 ^ j) * b) = 0) ∨
         ((3 * j) % m = 0 ∧
          a ^ (2 ^ (2 * i) + 2 ^ i + 1) +
            (a * b ^ (2 ^ (i + j) + 2 ^ i) + a ^ 2 ^ j * b ^ (2 ^ (i + j) + 1) +
              a ^ 2 ^ (2 * j) * b ^ (2 ^ j + 1)) = 0 ∧
          b ^ (2 ^ (2 * j) + 2 ^ j + 1) +
            (a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (i + j) + 1) * b ^ 2 ^ i +
              a ^ (2 ^ (i + j) + 2 ^ j) * b) = 1))) := by
  rw [isCyclePermPoly_iff]
  simp only [(by decide : 0 < 3), true_and, eval_iterate_three_linearBinomial hcard a b]
  exact linearBinomial_isCyclePermPoly_three_core hm hij hjm hcard _ _ _ _
    (pow_ne_zero _ ha) (pow_ne_zero _ hb)

/-- When $\gcd(m, 2) = 1$ and $\gcd(m, 3) = 1$, no linear binomial $a X^{2^i} + b X^{2^j}$
($a, b \in F^\times$, $0 \le i < j < m$) can be a $3$-cycle over $F_{2^m}$. -/
theorem not_isCyclePermPoly_three_linearBinomial_of_coprime
    {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m i j : ℕ} (hm : 0 < m) (hij : i < j) (hjm : j < m) (hcard : Nat.card F = 2 ^ m)
    (hcop2 : Nat.Coprime m 2) (hcop3 : Nat.Coprime m 3) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IsCyclePermPoly (C a * X ^ 2 ^ i + C b * X ^ 2 ^ j) 3 := by
  rw [linearBinomial_isCyclePermPoly_three_iff hm hij hjm hcard ha hb]
  rintro (⟨h3, _⟩ | ⟨h2, _⟩)
  · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hcop3.symm h3
  · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2.symm h2

/-- Specialization of `linearBinomial_isCyclePermPoly_three_iff` when $m = 3 k$ and $j = i + k$. -/
theorem linearBinomial_isCyclePermPoly_three_of_three_mul_iff
    {F : Type*} [Field F] [Finite F] [CharP F 2]
    {k i : ℕ} (hk : 0 < k) (hi : i + k < 3 * k) (hcard : Nat.card F = 2 ^ (3 * k))
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsCyclePermPoly (C a * X ^ 2 ^ i + C b * X ^ 2 ^ (i + k)) 3 ↔
      ((3 * i) % (3 * k) = 0 ∧
        a ^ (2 ^ (2 * i) + 2 ^ i + 1) + b ^ (2 ^ (2 * (i + k)) + 2 ^ (i + k) + 1) = 1 ∧
        a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (2 * i + k) + 1) * b ^ 2 ^ i +
          a ^ (2 ^ (2 * i + k) + 2 ^ (i + k)) * b = 0 ∧
        a * b ^ (2 ^ (2 * i + k) + 2 ^ i) + a ^ 2 ^ (i + k) * b ^ (2 ^ (2 * i + k) + 1) +
          a ^ 2 ^ (2 * (i + k)) * b ^ (2 ^ (i + k) + 1) = 0) ∨
      ((2 * i + (i + k)) % (3 * k) = 0 ∧
        a ^ (2 ^ (2 * i) + 2 ^ i + 1) + b ^ (2 ^ (2 * (i + k)) + 2 ^ (i + k) + 1) = 0 ∧
        a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (2 * i + k) + 1) * b ^ 2 ^ i +
          a ^ (2 ^ (2 * i + k) + 2 ^ (i + k)) * b = 1 ∧
        a * b ^ (2 ^ (2 * i + k) + 2 ^ i) + a ^ 2 ^ (i + k) * b ^ (2 ^ (2 * i + k) + 1) +
          a ^ 2 ^ (2 * (i + k)) * b ^ (2 ^ (i + k) + 1) = 0) ∨
      ((i + 2 * (i + k)) % (3 * k) = 0 ∧
        a ^ (2 ^ (2 * i) + 2 ^ i + 1) + b ^ (2 ^ (2 * (i + k)) + 2 ^ (i + k) + 1) = 0 ∧
        a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (2 * i + k) + 1) * b ^ 2 ^ i +
          a ^ (2 ^ (2 * i + k) + 2 ^ (i + k)) * b = 0 ∧
        a * b ^ (2 ^ (2 * i + k) + 2 ^ i) + a ^ 2 ^ (i + k) * b ^ (2 ^ (2 * i + k) + 1) +
          a ^ 2 ^ (2 * (i + k)) * b ^ (2 ^ (i + k) + 1) = 1) := by
  rw [linearBinomial_isCyclePermPoly_three_iff (by omega) (by omega) hi hcard ha hb]
  have h3dvd : 3 ∣ 3 * k := dvd_mul_right 3 k
  have hsub1 : i + k - i = k := by omega
  have hnot2 : ∀ P : Prop, ¬ (2 ∣ 3 * k ∧ k = (3 * k) / 2 ∧ P) := fun P ⟨_, h, _⟩ ↦ by omega
  simp only [h3dvd, hsub1, show (3 * k) / 3 = k by omega, true_or, true_and, hnot2, or_false,
    show i + (i + k) = 2 * i + k by ring]

private lemma mod_eq_zero_of_lt_three_mul {x M : ℕ} (hM : 0 < M) (hx : x < 3 * M) :
    x % M = 0 ↔ x = 0 ∨ x = M ∨ x = 2 * M := by
  by_cases h2 : 2 * M ≤ x
  · rw [Nat.mod_eq_sub_mod (by omega : M ≤ x), Nat.mod_eq_sub_mod (by omega : M ≤ x - M),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases h1 : M ≤ x
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Specialization of `linearBinomial_isCyclePermPoly_three_iff` when $m = 3 k$ and
$j = i + 2 k$. -/
theorem linearBinomial_isCyclePermPoly_three_of_three_mul_two_iff
    {F : Type*} [Field F] [Finite F] [CharP F 2]
    {k i : ℕ} (hk : 0 < k) (hi : i + 2 * k < 3 * k) (hcard : Nat.card F = 2 ^ (3 * k))
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsCyclePermPoly (C a * X ^ 2 ^ i + C b * X ^ 2 ^ (i + 2 * k)) 3 ↔
      (i = 0 ∧
        a ^ (2 ^ (2 * i) + 2 ^ i + 1) + b ^ (2 ^ (2 * (i + 2 * k)) + 2 ^ (i + 2 * k) + 1) = 1 ∧
        a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (2 * i + 2 * k) + 1) * b ^ 2 ^ i +
          a ^ (2 ^ (2 * i + 2 * k) + 2 ^ (i + 2 * k)) * b = 0 ∧
        a * b ^ (2 ^ (2 * i + 2 * k) + 2 ^ i) +
          a ^ 2 ^ (i + 2 * k) * b ^ (2 ^ (2 * i + 2 * k) + 1) +
          a ^ 2 ^ (2 * (i + 2 * k)) * b ^ (2 ^ (i + 2 * k) + 1) = 0) ∨
      (3 * i = k ∧
        a ^ (2 ^ (2 * i) + 2 ^ i + 1) + b ^ (2 ^ (2 * (i + 2 * k)) + 2 ^ (i + 2 * k) + 1) = 0 ∧
        a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (2 * i + 2 * k) + 1) * b ^ 2 ^ i +
          a ^ (2 ^ (2 * i + 2 * k) + 2 ^ (i + 2 * k)) * b = 1 ∧
        a * b ^ (2 ^ (2 * i + 2 * k) + 2 ^ i) +
          a ^ 2 ^ (i + 2 * k) * b ^ (2 ^ (2 * i + 2 * k) + 1) +
          a ^ 2 ^ (2 * (i + 2 * k)) * b ^ (2 ^ (i + 2 * k) + 1) = 0) ∨
      (3 * i = 2 * k ∧
        a ^ (2 ^ (2 * i) + 2 ^ i + 1) + b ^ (2 ^ (2 * (i + 2 * k)) + 2 ^ (i + 2 * k) + 1) = 0 ∧
        a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (2 * i + 2 * k) + 1) * b ^ 2 ^ i +
          a ^ (2 ^ (2 * i + 2 * k) + 2 ^ (i + 2 * k)) * b = 0 ∧
        a * b ^ (2 ^ (2 * i + 2 * k) + 2 ^ i) +
          a ^ 2 ^ (i + 2 * k) * b ^ (2 ^ (2 * i + 2 * k) + 1) +
          a ^ 2 ^ (2 * (i + 2 * k)) * b ^ (2 ^ (i + 2 * k) + 1) = 1) := by
  rw [linearBinomial_isCyclePermPoly_three_iff (by omega) (by omega) hi hcard ha hb]
  have h3dvd : 3 ∣ 3 * k := dvd_mul_right 3 k
  have hsub2 : i + 2 * k - i = 2 * k := by omega
  have hm1 : (3 * i) % (3 * k) = 0 ↔ i = 0 :=
    (mod_eq_zero_of_lt_three_mul (by omega) (by omega)).trans (by omega)
  have hm2 : (2 * i + (i + 2 * k)) % (3 * k) = 0 ↔ 3 * i = k :=
    (mod_eq_zero_of_lt_three_mul (by omega) (by omega)).trans (by omega)
  have hm3 : (i + 2 * (i + 2 * k)) % (3 * k) = 0 ↔ 3 * i = 2 * k :=
    (mod_eq_zero_of_lt_three_mul (by omega) (by omega)).trans (by omega)
  have hnot2 : ∀ P : Prop, ¬ (2 ∣ 3 * k ∧ 2 * k = (3 * k) / 2 ∧ P) :=
    fun P ⟨_, h, _⟩ ↦ by omega
  simp only [h3dvd, hsub2, show 2 * (3 * k) / 3 = 2 * k by omega, or_true, true_and, hm1, hm2, hm3,
    hnot2, or_false, show i + (i + 2 * k) = 2 * i + 2 * k by ring]

/-- Specialization of `linearBinomial_isCyclePermPoly_three_iff` when $m = 2 k$ and $j = i + k$. -/
theorem linearBinomial_isCyclePermPoly_three_of_two_mul_iff
    {F : Type*} [Field F] [Finite F] [CharP F 2]
    {k i : ℕ} (hk : 0 < k) (hi : i + k < 2 * k) (hcard : Nat.card F = 2 ^ (2 * k))
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsCyclePermPoly (C a * X ^ 2 ^ i + C b * X ^ 2 ^ (i + k)) 3 ↔
      ((i = 0 ∨ 3 * i = 2 * k) ∧
        a ^ (2 ^ (2 * i) + 2 ^ i + 1) +
          (a * b ^ (2 ^ (2 * i + k) + 2 ^ i) + a ^ 2 ^ (i + k) * b ^ (2 ^ (2 * i + k) + 1) +
            a ^ 2 ^ (2 * (i + k)) * b ^ (2 ^ (i + k) + 1)) = 1 ∧
        b ^ (2 ^ (2 * (i + k)) + 2 ^ (i + k) + 1) +
          (a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (2 * i + k) + 1) * b ^ 2 ^ i +
            a ^ (2 ^ (2 * i + k) + 2 ^ (i + k)) * b) = 0) ∨
      (3 * i = k ∧
        a ^ (2 ^ (2 * i) + 2 ^ i + 1) +
          (a * b ^ (2 ^ (2 * i + k) + 2 ^ i) + a ^ 2 ^ (i + k) * b ^ (2 ^ (2 * i + k) + 1) +
            a ^ 2 ^ (2 * (i + k)) * b ^ (2 ^ (i + k) + 1)) = 0 ∧
        b ^ (2 ^ (2 * (i + k)) + 2 ^ (i + k) + 1) +
          (a ^ (2 ^ i + 1) * b ^ 2 ^ (2 * i) + a ^ (2 ^ (2 * i + k) + 1) * b ^ 2 ^ i +
            a ^ (2 ^ (2 * i + k) + 2 ^ (i + k)) * b) = 1) := by
  rw [linearBinomial_isCyclePermPoly_three_iff (by omega) (by omega) hi hcard ha hb]
  have h2dvd : 2 ∣ 2 * k := dvd_mul_right 2 k
  have hsub : i + k - i = k := by omega
  have hm1 : (3 * i) % (2 * k) = 0 ↔ i = 0 ∨ 3 * i = 2 * k :=
    (mod_eq_zero_of_lt_three_mul (by omega) (by omega)).trans (by omega)
  have hm2 : (3 * (i + k)) % (2 * k) = 0 ↔ 3 * i = k :=
    (mod_eq_zero_of_lt_three_mul (by omega) (by omega)).trans (by omega)
  have hnot3 : ∀ P : Prop, ¬ (3 ∣ 2 * k ∧ (k = (2 * k) / 3 ∨ k = 2 * (2 * k) / 3) ∧ P) :=
    fun P ⟨_, h, _⟩ ↦ by omega
  simp only [hnot3, false_or, h2dvd, hsub, show (2 * k) / 2 = k by omega, true_and, hm1, hm2,
    show i + (i + k) = 2 * i + k by ring]

/-- Characterization of when $F(X) = a X^{2^k} + b X$ ($a, b \in F^\times$) is a $3$-cycle
permutation polynomial over $F_{2^{2k}}$. -/
theorem linearBinomial_half_isCyclePermPoly_three_iff
    {F : Type*} [Field F] [Finite F] [CharP F 2]
    {k : ℕ} (hk : 0 < k) (hcard : Nat.card F = 2 ^ (2 * k))
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsCyclePermPoly (C a * X ^ 2 ^ k + C b * X) 3 ↔
      b ^ 3 + a ^ (2 ^ k + 1) * b ^ 2 ^ k = 1 ∧
        a ^ (2 ^ k + 1) + b ^ 2 + b ^ (2 ^ k + 1) + b ^ 2 ^ (k + 1) = 0 := by
  have hpoly : C a * X ^ 2 ^ k + C b * X = C b * X ^ 2 ^ 0 + C a * X ^ 2 ^ (0 + k) := by
    simp only [pow_zero, pow_one, zero_add]; ring
  rw [hpoly, linearBinomial_isCyclePermPoly_three_of_two_mul_iff hk (by omega) hcard hb ha]
  have ha2k : a ^ 2 ^ (2 * k) = a := by
    simpa using pow_q_pow_eq_of_modEq hcard a (Nat.mod_modEq (2 * k) (2 * k)).symm
  have hb2k : b ^ 2 ^ (2 * k) = b := by
    simpa using pow_q_pow_eq_of_modEq hcard b (Nat.mod_modEq (2 * k) (2 * k)).symm
  have hnotk : ¬ (0 = k) := by omega
  simp only [true_or, true_and, mul_zero, pow_zero, pow_one, zero_add, hnotk, false_and, or_false]
  have heq1 : b ^ (1 + 1 + 1) +
      (b * a ^ (2 ^ k + 1) + b ^ 2 ^ k * a ^ (2 ^ k + 1) + b ^ 2 ^ (2 * k) * a ^ (2 ^ k + 1)) =
      b ^ 3 + a ^ (2 ^ k + 1) * b ^ 2 ^ k := by
    rw [hb2k, show b ^ (1 + 1 + 1) +
        (b * a ^ (2 ^ k + 1) + b ^ 2 ^ k * a ^ (2 ^ k + 1) + b * a ^ (2 ^ k + 1)) =
        b ^ 3 + (b * a ^ (2 ^ k + 1) + b * a ^ (2 ^ k + 1)) + a ^ (2 ^ k + 1) * b ^ 2 ^ k
        by ring, CharTwo.add_self_eq_zero, add_zero]
  have heq2 : a ^ (2 ^ (2 * k) + 2 ^ k + 1) +
      (b ^ (1 + 1) * a + b ^ (2 ^ k + 1) * a + b ^ (2 ^ k + 2 ^ k) * a) =
      a * (a ^ (2 ^ k + 1) + b ^ 2 + b ^ (2 ^ k + 1) + b ^ 2 ^ (k + 1)) := by
    rw [show 2 ^ (2 * k) + 2 ^ k + 1 = 2 ^ (2 * k) + (2 ^ k + 1) by omega, pow_add, ha2k,
      show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by omega]
    ring
  rw [heq1, heq2, mul_eq_zero, or_iff_right ha]

/-- When $a, b \in F_{2^k}^\times$ (i.e. $a^{2^k} = a$ and $b^{2^k} = b$), the linear binomial
$F(X) = a X^{2^k} + b X$ is never a $3$-cycle permutation polynomial over $F_{2^{2k}}$. -/
theorem not_isCyclePermPoly_three_linearBinomial_half_of_subfield
    {F : Type*} [Field F] [Finite F] [CharP F 2]
    {k : ℕ} (hk : 0 < k) (hcard : Nat.card F = 2 ^ (2 * k))
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (ha_sub : a ^ 2 ^ k = a) (hb_sub : b ^ 2 ^ k = b) :
    ¬ IsCyclePermPoly (C a * X ^ 2 ^ k + C b * X) 3 := by
  rw [linearBinomial_half_isCyclePermPoly_three_iff hk hcard ha hb]
  rintro ⟨h1, h2⟩
  have ha_sq : a ^ (2 ^ k + 1) = a ^ 2 := by rw [pow_succ, ha_sub, sq]
  have hb_sq : b ^ (2 ^ k + 1) = b ^ 2 := by rw [pow_succ, hb_sub, sq]
  have hb_sq2 : b ^ 2 ^ (k + 1) = b ^ 2 := by rw [pow_succ, pow_mul, hb_sub]
  rw [ha_sq, hb_sq, hb_sq2, add_assoc (a ^ 2 + b ^ 2), CharTwo.add_self_eq_zero, add_zero] at h2
  have hab_sq : (a + b) ^ 2 = 0 := by rw [CharTwo.add_sq, h2]
  obtain rfl : a = b := CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hab_sq)
  rw [ha_sq, hb_sub, ← pow_succ, CharTwo.add_self_eq_zero] at h1
  exact zero_ne_one h1

/-- Counterexample witness for the subfield condition in the half-exponent $3$-cycle binomial
criterion over `GaloisField 2 4`. -/
theorem exists_linearBinomial_half_subfield_counterexample :
    ∃ a b : GaloisField 2 4, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 ^ 2 = a ∧ b ^ 2 ^ 2 = b ∧
      b ^ 2 = a * b + 1 ∧ ¬ IsCyclePermPoly (C a * X ^ 2 ^ 2 + C b * X) 3 := by
  let _ := Fintype.ofFinite (GaloisField 2 4)
  let _ := Fintype.ofFinite (GaloisField 2 4)ˣ
  have hcard : Nat.card (GaloisField 2 4) = 2 ^ (2 * 2) := GaloisField.card 2 4 (by decide)
  have hcard_u : Nat.card (GaloisField 2 4)ˣ = 15 := by
    rw [Nat.card_units, hcard]
    decide
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
  have hord : orderOf u = 15 := (orderOf_eq_card_of_forall_mem_zpowers hu).trans hcard_u
  let b : GaloisField 2 4 := (u ^ 5 : (GaloisField 2 4)ˣ)
  have hb_ne : b ≠ 0 := Units.ne_zero _
  have hb3 : b ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, show 5 * 3 = 15 by rfl, ← hord,
      pow_orderOf_eq_one, Units.val_one]
  have hb_ne1 : b ≠ 1 := fun h1 ↦ by
    have hdvd : 15 ∣ 5 := hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [b] using h1))
    revert hdvd; decide
  have hb_sq : b ^ 2 = b + 1 := by
    have hfac : (b + 1) * (b ^ 2 + b + 1) = b ^ 3 + 1 := by
      calc (b + 1) * (b ^ 2 + b + 1) = b ^ 3 + (b ^ 2 + b ^ 2) + (b + b) + 1 := by ring
        _ = b ^ 3 + 1 := by simp [CharTwo.add_self_eq_zero]
    rw [hb3, CharTwo.add_self_eq_zero, mul_eq_zero] at hfac
    rcases hfac with h | h
    · exact absurd (CharTwo.add_eq_zero.mp h) hb_ne1
    · rw [← CharTwo.add_eq_zero, ← add_assoc]
      exact h
  have hb4 : b ^ 2 ^ 2 = b := by rw [show 2 ^ 2 = 3 + 1 by rfl, pow_succ, hb3, one_mul]
  refine ⟨1, b, one_ne_zero, hb_ne, by simp, hb4, by simpa using hb_sq, ?_⟩
  exact not_isCyclePermPoly_three_linearBinomial_half_of_subfield
    (by decide) hcard one_ne_zero hb_ne (by simp) hb4

end LinearBinomials

end Papers.arxiv_2506_21936
