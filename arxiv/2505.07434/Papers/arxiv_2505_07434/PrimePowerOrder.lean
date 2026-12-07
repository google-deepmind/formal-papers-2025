module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Viglietta, Yasuyuki Kachi,
   "Efficient Lifting of Discrete Logarithms Modulo Prime Powers", arXiv:2505.07434,
   https://arxiv.org/abs/2505.07434v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Giovanni Viglietta and Yasuyuki Kachi,
"Efficient Lifting of Discrete Logarithms Modulo Prime Powers", arXiv:2505.07434 (v2),
https://arxiv.org/abs/2505.07434v2. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, algorithms, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Multiplicity

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Prime-Power Multiplicative Orders and Binomial Congruences

Number-theoretic foundations for lifting discrete logarithms modulo prime powers, adapted from
Giovanni Viglietta and Yasuyuki Kachi, *Efficient Lifting of Discrete Logarithms Modulo Prime
Powers* (`arXiv:2505.07434v2`), formalized in Lean under standard Lean axioms.

This module establishes the bridges between integer congruences modulo $m$, multiplicative orders
in `ZMod m`, and extended $p$-adic valuations `emultiplicity (p : ℤ) · : ℕ∞`, together with the
prime-power order dichotomy, the binomial congruence lemmas for odd primes and for $p = 2$, and the
exact prime-power multiplicative order formulas used in the discrete-logarithm lifting analysis.

## Main declarations

- **Multiplicative order and Fermat's Little Theorem bridges**:
  - `orderOf_intCast_dvd_iff_modEq`: `orderOf (x : ZMod m)` divides `r` if and only if
    `x ^ r ≡ 1 [ZMOD (m : ℤ)]`.
  - `isUnit_intCast_of_not_dvd_prime_pow`: an integer not divisible by a prime `p` casts to a unit
    in `ZMod (p ^ j)`.
  - `orderOf_intCast_pos`: for `1 ≤ m` and `x` coprime to `m`, `0 < orderOf (x : ZMod m)`.
  - `isLeast_orderOf_intCast`: `orderOf (x : ZMod m)` is the least positive exponent `r` with
    `x ^ r ≡ 1 [ZMOD (m : ℤ)]`.
  - `pow_modEq_pow_iff_modEq_orderOf`: `x ^ u ≡ x ^ v [ZMOD (m : ℤ)]` if and only if
    `u ≡ v [MOD orderOf (x : ZMod m)]`.
  - `pow_prime_sub_one_modEq_one`, `orderOf_intCast_prime_dvd_sub_one`,
    `orderOf_intCast_prime_pos`, `orderOf_intCast_prime_le_sub_one`: Fermat's Little Theorem
    consequences for `¬ (p : ℤ) ∣ x`.
- **Prime-power multiplicative order step and tower formula**:
  - `orderOf_intCast_prime_pow_succ_eq_or`, `orderOf_intCast_prime_pow_succ_mem`: for prime `p`,
    `0 < j`, and `¬ (p : ℤ) ∣ x`, the order modulo `p ^ (j + 1)` equals either the order modulo
    `p ^ j` or `p` times that order.
  - `exists_orderOf_intCast_prime_pow_eq`: for `1 ≤ r`, there exists `i < r` such that
    `orderOf (x : ZMod (p ^ r)) = orderOf (x : ZMod p) * p ^ i`.
- **Prime-power binomial congruences**:
  - `pow_prime_pow_modEq_one_add_div`, `pow_prime_pow_modEq_one_add`: for an odd prime `p` and
    `1 ≤ r ≤ emultiplicity (p : ℤ) (x - 1)`, expanding `x ^ (p ^ j)` modulo `p ^ (r + j + 1)`.
  - `pow_two_pow_succ_modEq_one_add_div`, `pow_two_pow_succ_modEq_one_add`: for
    `1 ≤ r ≤ emultiplicity (2 : ℤ) (x ^ 2 - 1)`, expanding `x ^ (2 ^ (j + 1))` modulo
    `2 ^ (r + j + 1)`.
- **Exact prime-power multiplicative order formulas**:
  - `orderOf_intCast_prime_pow_eq_of_pow_modEq_one`: if `x ^ t ≡ 1 [ZMOD (p : ℤ) ^ r]` for `0 < t`
    with `¬ p ∣ t`, then `orderOf (x : ZMod (p ^ r)) = orderOf (x : ZMod p)`.
  - `orderOf_intCast_odd_prime_pow_eq`: exact order modulo `p ^ k` when `p` is an odd prime and
    `r < k` is the exact `p`-adic valuation of `x ^ orderOf (x : ZMod p) - 1`.
  - `two_pow_not_dvd_sub_one_of_sq`: if `x` is odd and `r ≥ 1` is the exact $2$-adic valuation of
    `x ^ 2 - 1`, then `¬ (2 : ℤ) ^ r ∣ x - 1`.
  - `orderOf_intCast_two_pow_eq`: exact order `2 ^ (k - r + 1)` modulo `2 ^ k` when `x` is odd and
    `r < k` is the exact $2$-adic valuation of `x ^ 2 - 1`.

## Source correspondence

- Section 1 (`\label{s:1}`, `line 88`, notation, multiplicative order, and Fermat's Little Theorem):
  `orderOf_intCast_dvd_iff_modEq`, `isUnit_intCast_of_not_dvd_prime_pow`, `orderOf_intCast_pos`,
  `isLeast_orderOf_intCast`, `pow_modEq_pow_iff_modEq_orderOf`, `pow_prime_sub_one_modEq_one`,
  `orderOf_intCast_prime_dvd_sub_one`, `orderOf_intCast_prime_pos`,
  `orderOf_intCast_prime_le_sub_one`.
- Section 3, Lemma 1 (`\label{l:1}`, `lines 184–200`, and iterated application on `line 279`):
  `orderOf_intCast_prime_pow_succ_mem`, `orderOf_intCast_prime_pow_succ_eq_or`,
  `exists_orderOf_intCast_prime_pow_eq`.
- Section 3, Lemma 2 (`\label{l:2}`, `lines 202–225`):
  `pow_prime_pow_modEq_one_add`, `pow_prime_pow_modEq_one_add_div`.
- Section 3, Lemma 3 (`\label{l:3}`, `lines 227–255`):
  `pow_two_pow_succ_modEq_one_add`, `pow_two_pow_succ_modEq_one_add_div`.
- Section 3, Theorem 4 (`\label{t:1}`, `lines 277–283` and `lines 316–318`) and Section 5
  (`\label{s:5}`, `lines 456–458`):
  `orderOf_intCast_prime_pow_eq_of_pow_modEq_one`, `orderOf_intCast_odd_prime_pow_eq`,
  `two_pow_not_dvd_sub_one_of_sq`, `orderOf_intCast_two_pow_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_07434

open ZMod

/-! ### Multiplicative order and Fermat's Little Theorem bridges -/

/-- For any modulus `m`, exponent `r`, and integer `x`, the multiplicative order of `(x : ZMod m)`
divides `r` if and only if `x ^ r ≡ 1 [ZMOD (m : ℤ)]`. -/
theorem orderOf_intCast_dvd_iff_modEq {m r : ℕ} (x : ℤ) :
    orderOf (x : ZMod m) ∣ r ↔ x ^ r ≡ 1 [ZMOD (m : ℤ)] := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Int.cast_pow, ← Int.cast_one, intCast_eq_intCast_iff]

/-- If a prime `p` does not divide an integer `x`, then `x` casts to a unit in `ZMod (p ^ j)` for
every exponent `j : ℕ`. -/
theorem isUnit_intCast_of_not_dvd_prime_pow {p : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) (j : ℕ) : IsUnit (x : ZMod (p ^ j)) := by
  rw [isUnit_intCast_iff_isCoprime, Nat.cast_pow]
  exact (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hx).pow_left)

/-- For any positive modulus `m` and integer `x` coprime to `m`, the multiplicative order of
`(x : ZMod m)` is strictly positive. -/
theorem orderOf_intCast_pos {m : ℕ} (hm : 1 ≤ m) {x : ℤ} (hx : IsCoprime x (m : ℤ)) :
    0 < orderOf (x : ZMod m) := by
  rw [orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
  refine ⟨Nat.totient m, Nat.totient_pos.mpr hm, ?_⟩
  simpa only [Units.val_pow_eq_pow_val, coe_unitOfIsCoprime, Units.val_one] using
    congr_arg Units.val (ZMod.pow_totient (unitOfIsCoprime x hx))

/-- For any positive modulus `m` and integer `x` coprime to `m`, `orderOf (x : ZMod m)` is the
least positive natural number `r` satisfying `x ^ r ≡ 1 [ZMOD (m : ℤ)]`. -/
theorem isLeast_orderOf_intCast {m : ℕ} (hm : 1 ≤ m) {x : ℤ} (hx : IsCoprime x (m : ℤ)) :
    IsLeast {r : ℕ | 0 < r ∧ x ^ r ≡ 1 [ZMOD (m : ℤ)]} (orderOf (x : ZMod m)) := by
  refine ⟨⟨orderOf_intCast_pos hm hx, (orderOf_intCast_dvd_iff_modEq x).mp dvd_rfl⟩, ?_⟩
  rintro r ⟨hr0, hr1⟩
  exact Nat.le_of_dvd hr0 ((orderOf_intCast_dvd_iff_modEq x).mpr hr1)

/-- For any positive modulus `m`, integer `x` coprime to `m`, and exponents `u, v : ℕ`, we have
`x ^ u ≡ x ^ v [ZMOD (m : ℤ)]` if and only if `u ≡ v [MOD orderOf (x : ZMod m)]`. -/
theorem pow_modEq_pow_iff_modEq_orderOf {m : ℕ} (hm : 1 ≤ m) {x : ℤ}
    (hx : IsCoprime x (m : ℤ)) (u v : ℕ) :
    x ^ u ≡ x ^ v [ZMOD (m : ℤ)] ↔ u ≡ v [MOD orderOf (x : ZMod m)] := by
  have hfin : IsOfFinOrder (x : ZMod m) := orderOf_pos_iff.mp (orderOf_intCast_pos hm hx)
  rw [← intCast_eq_intCast_iff, Int.cast_pow, Int.cast_pow, hfin.pow_eq_pow_iff_modEq]

/-- By Fermat's Little Theorem, if a prime `p` does not divide `x : ℤ`, then
`x ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)]`. -/
theorem pow_prime_sub_one_modEq_one {p : ℕ} {x : ℤ} (hp : p.Prime) (hx : ¬ (p : ℤ) ∣ x) :
    x ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] :=
  Int.ModEq.pow_card_sub_one_eq_one hp
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hx).symm

/-- If a prime `p` does not divide `x : ℤ`, then the multiplicative order of `(x : ZMod p)` divides
`p - 1`. -/
theorem orderOf_intCast_prime_dvd_sub_one {p : ℕ} {x : ℤ} (hp : p.Prime) (hx : ¬ (p : ℤ) ∣ x) :
    orderOf (x : ZMod p) ∣ p - 1 :=
  (orderOf_intCast_dvd_iff_modEq x).mpr (pow_prime_sub_one_modEq_one hp hx)

/-- If a prime `p` does not divide `x : ℤ`, then the multiplicative order of `(x : ZMod p)` is
strictly positive. -/
theorem orderOf_intCast_prime_pos {p : ℕ} {x : ℤ} (hp : p.Prime) (hx : ¬ (p : ℤ) ∣ x) :
    0 < orderOf (x : ZMod p) :=
  orderOf_intCast_pos hp.one_le
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hx).symm

/-- If a prime `p` does not divide `x : ℤ`, then the multiplicative order of `(x : ZMod p)` is at
most `p - 1`. -/
theorem orderOf_intCast_prime_le_sub_one {p : ℕ} {x : ℤ} (hp : p.Prime) (hx : ¬ (p : ℤ) ∣ x) :
    orderOf (x : ZMod p) ≤ p - 1 :=
  Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (orderOf_intCast_prime_dvd_sub_one hp hx)

/-! ### Prime-power multiplicative order step and tower formula -/

/-- For a prime `p`, positive exponent `j`, and integer `x` not divisible by `p`, the
multiplicative order of `x` modulo `p ^ (j + 1)` equals either its order modulo `p ^ j` or `p`
times its order modulo `p ^ j`. -/
theorem orderOf_intCast_prime_pow_succ_eq_or {p j : ℕ} {x : ℤ}
    (hp : p.Prime) (hj : 0 < j) (hx : ¬ (p : ℤ) ∣ x) :
    orderOf (x : ZMod (p ^ (j + 1))) = orderOf (x : ZMod (p ^ j)) ∨
      orderOf (x : ZMod (p ^ (j + 1))) = p * orderOf (x : ZMod (p ^ j)) := by
  set d := orderOf (x : ZMod (p ^ j))
  set d' := orderOf (x : ZMod (p ^ (j + 1)))
  have hcop : IsCoprime x ((p ^ j : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hx).pow_left).symm
  have hd_pos : 0 < d := orderOf_intCast_pos (Nat.one_le_pow j p hp.pos) hcop
  have hd_dvd : d ∣ d' := by
    refine (orderOf_intCast_dvd_iff_modEq x).mpr ?_
    exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (Nat.le_succ j)))
      ((orderOf_intCast_dvd_iff_modEq x).mp dvd_rfl)
  have hd'_dvd : d' ∣ p * d := by
    refine (orderOf_intCast_dvd_iff_modEq x).mpr ?_
    have hxd : ((p ^ j : ℕ) : ℤ) ∣ x ^ d - 1 :=
      ((orderOf_intCast_dvd_iff_modEq x).mp dvd_rfl).symm.dvd
    obtain ⟨m, hm⟩ := hxd
    have hxd_eq : x ^ d = 1 + (p : ℤ) ^ j * m := by
      rw [Nat.cast_pow] at hm
      linarith
    have hpuv : (p : ℤ) * (p : ℤ) ^ j * 1 ∣ ((p : ℤ) ^ j) ^ p := by
      rw [mul_one, ← pow_succ', ← pow_mul]
      refine pow_dvd_pow (p : ℤ) ?_
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    obtain ⟨y, hy⟩ := exists_one_add_mul_pow_prime_eq hp (one_dvd _) hpuv m
    rw [pow_mul', hxd_eq, hy, Int.modEq_iff_dvd]
    refine ⟨-(m + 1 * y), ?_⟩
    push_cast
    ring
  obtain ⟨k, hk_eq⟩ := hd_dvd
  have hkp : k ∣ p := by
    refine Nat.dvd_of_mul_dvd_mul_left hd_pos ?_
    rw [← hk_eq, mul_comm d p]
    exact hd'_dvd
  rcases hp.eq_one_or_self_of_dvd k hkp with rfl | hk_p
  · left
    simpa only [mul_one] using hk_eq
  · right
    rw [hk_eq, hk_p, mul_comm]

/-- Set-membership form of `orderOf_intCast_prime_pow_succ_eq_or`: for a prime `p`, positive
exponent `j`, and integer `x` not divisible by `p`, `orderOf (x : ZMod (p ^ (j + 1)))` belongs to
`{orderOf (x : ZMod (p ^ j)), p * orderOf (x : ZMod (p ^ j))}`. -/
theorem orderOf_intCast_prime_pow_succ_mem {p j : ℕ} {x : ℤ}
    (hp : p.Prime) (hj : 0 < j) (hx : ¬ (p : ℤ) ∣ x) :
    orderOf (x : ZMod (p ^ (j + 1))) ∈
      ({orderOf (x : ZMod (p ^ j)), p * orderOf (x : ZMod (p ^ j))} : Set ℕ) := by
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
    orderOf_intCast_prime_pow_succ_eq_or hp hj hx

/-- For any prime `p`, exponent `1 ≤ r`, and integer `x` not divisible by `p`, there exists a
natural number `i < r` such that `orderOf (x : ZMod (p ^ r)) = orderOf (x : ZMod p) * p ^ i`. -/
theorem exists_orderOf_intCast_prime_pow_eq {p r : ℕ} {x : ℤ}
    (hp : p.Prime) (hr : 1 ≤ r) (hx : ¬ (p : ℤ) ∣ x) :
    ∃ i < r, orderOf (x : ZMod (p ^ r)) = orderOf (x : ZMod p) * p ^ i := by
  induction r, hr using Nat.le_induction with
  | base =>
    exact ⟨0, Nat.zero_lt_one, by rw [pow_one, pow_zero, mul_one]⟩
  | succ k hk ih =>
    obtain ⟨i, hi, hord⟩ := ih
    rcases orderOf_intCast_prime_pow_succ_eq_or hp hk hx with heq | heq
    · exact ⟨i, Nat.lt_succ_of_lt hi, heq.trans hord⟩
    · refine ⟨i + 1, Nat.add_lt_add_right hi 1, ?_⟩
      rw [heq, hord, pow_succ]
      ring

/-! ### Prime-power binomial congruences -/

private lemma one_add_emod_mul_pow_modEq (q b : ℤ) (m : ℕ) :
    1 + q * b ^ m ≡ 1 + (q % b) * b ^ m [ZMOD b ^ (m + 1)] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-(q / b), ?_⟩
  have hdiv := Int.emod_add_mul_ediv q b
  calc
    1 + q % b * b ^ m - (1 + q * b ^ m) = (q % b - q) * b ^ m := by ring
    _ = (-(b * (q / b))) * b ^ m := by
      congr 1
      linarith
    _ = b ^ (m + 1) * -(q / b) := by
      rw [pow_succ]
      ring

/-- For an odd prime `p`, integer `x`, and positive integer `r` at most the extended `p`-adic
valuation of `x - 1`, raising `x` to `p ^ j` satisfies
`x ^ (p ^ j) ≡ 1 + ((x - 1) / p ^ r) * p ^ (r + j) [ZMOD p ^ (r + j + 1)]` for every `j : ℕ`. -/
theorem pow_prime_pow_modEq_one_add_div {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (x : ℤ)
    {r : ℕ} (hr1 : 1 ≤ r) (hrv : (r : ℕ∞) ≤ emultiplicity (p : ℤ) (x - 1)) (j : ℕ) :
    x ^ (p ^ j) ≡ 1 + ((x - 1) / (p : ℤ) ^ r) * (p : ℤ) ^ (r + j) [ZMOD (p : ℤ) ^ (r + j + 1)] := by
  set q : ℤ := (x - 1) / (p : ℤ) ^ r
  have hdvd : (p : ℤ) ^ r ∣ x - 1 := pow_dvd_iff_le_emultiplicity.mpr hrv
  have hx_eq : x = 1 + (p : ℤ) ^ r * q := by
    have hmul := Int.mul_ediv_cancel' hdvd
    linarith
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr hp_odd even_two
    omega
  have hpuv : (p : ℤ) * (p : ℤ) ^ r * (p : ℤ) ∣ ((p : ℤ) ^ r) ^ p := by
    have hexp : r + 2 ≤ r * p := by nlinarith
    calc
      (p : ℤ) * (p : ℤ) ^ r * (p : ℤ) = (p : ℤ) ^ (r + 2) := by ring
      _ ∣ (p : ℤ) ^ (r * p) := pow_dvd_pow (p : ℤ) hexp
      _ = ((p : ℤ) ^ r) ^ p := by rw [pow_mul]
  obtain ⟨y, hy⟩ :=
    exists_one_add_mul_pow_prime_pow_eq hp (dvd_pow_self (p : ℤ) (Nat.ne_of_gt hr1)) hpuv q j
  rw [hx_eq, hy, Int.modEq_iff_dvd]
  refine ⟨-y, ?_⟩
  calc
    1 + q * (p : ℤ) ^ (r + j) - (1 + (p : ℤ) ^ j * (p : ℤ) ^ r * (q + (p : ℤ) * y)) =
        1 + q * (p : ℤ) ^ (r + j) -
          (1 + q * ((p : ℤ) ^ r * (p : ℤ) ^ j) + ((p : ℤ) ^ r * (p : ℤ) ^ j * (p : ℤ)) * y) := by
      ring
    _ = (p : ℤ) ^ (r + j + 1) * (-y) := by
      rw [← pow_add, ← pow_succ]
      ring

/-- For an odd prime `p`, integer `x`, and positive integer `r` at most the extended `p`-adic
valuation of `x - 1`, raising `x` to `p ^ j` satisfies
`x ^ (p ^ j) ≡ 1 + (((x - 1) / p ^ r) % p) * p ^ (r + j) [ZMOD p ^ (r + j + 1)]` for every
`j : ℕ`. -/
theorem pow_prime_pow_modEq_one_add {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (x : ℤ)
    {r : ℕ} (hr1 : 1 ≤ r) (hrv : (r : ℕ∞) ≤ emultiplicity (p : ℤ) (x - 1)) (j : ℕ) :
    x ^ (p ^ j) ≡
      1 + (((x - 1) / (p : ℤ) ^ r) % (p : ℤ)) * (p : ℤ) ^ (r + j)
        [ZMOD (p : ℤ) ^ (r + j + 1)] :=
  (pow_prime_pow_modEq_one_add_div hp hp_odd x hr1 hrv j).trans
    (one_add_emod_mul_pow_modEq _ _ _)

/-- For an integer `x` and positive integer `r` at most the extended $2$-adic valuation of
`x ^ 2 - 1`, raising `x` to `2 ^ (j + 1)` satisfies
`x ^ (2 ^ (j + 1)) ≡ 1 + ((x ^ 2 - 1) / 2 ^ r) * 2 ^ (r + j) [ZMOD 2 ^ (r + j + 1)]` for every
`j : ℕ`. -/
theorem pow_two_pow_succ_modEq_one_add_div (x : ℤ) {r : ℕ} (hr1 : 1 ≤ r)
    (hrv : (r : ℕ∞) ≤ emultiplicity (2 : ℤ) (x ^ 2 - 1)) (j : ℕ) :
    x ^ (2 ^ (j + 1)) ≡
      1 + ((x ^ 2 - 1) / (2 : ℤ) ^ r) * (2 : ℤ) ^ (r + j) [ZMOD (2 : ℤ) ^ (r + j + 1)] := by
  set q : ℤ := (x ^ 2 - 1) / (2 : ℤ) ^ r
  have hdvd : (2 : ℤ) ^ r ∣ x ^ 2 - 1 := pow_dvd_iff_le_emultiplicity.mpr hrv
  have hx2_eq : x ^ 2 = 1 + q * (2 : ℤ) ^ r := by
    have hmul := Int.mul_ediv_cancel' hdvd
    linarith
  induction j with
  | zero =>
    rw [zero_add, pow_one, add_zero, hx2_eq]
  | succ j ih =>
    by_cases hge2 : 2 ≤ r + j
    · obtain ⟨m, hm⟩ := ih.symm.dvd
      have hstep : x ^ (2 ^ (j + 1)) = 1 + (2 : ℤ) ^ (r + j) * (q + 2 * m) := by
        calc
          x ^ (2 ^ (j + 1)) = 1 + q * (2 : ℤ) ^ (r + j) + (2 : ℤ) ^ (r + j + 1) * m := by linarith
          _ = 1 + (2 : ℤ) ^ (r + j) * (q + 2 * m) := by
            rw [pow_succ]
            ring
      have hpow : x ^ (2 ^ (j + 1 + 1)) = (x ^ (2 ^ (j + 1))) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hpow, hstep, Int.modEq_iff_dvd]
      have h2dvd : (2 : ℤ) ^ (r + (j + 1) + 1) ∣ (2 : ℤ) ^ (2 * (r + j)) :=
        pow_dvd_pow 2 (by omega)
      obtain ⟨c, hc⟩ := h2dvd
      refine ⟨-(m + c * (q + 2 * m) ^ 2), ?_⟩
      calc
        1 + q * (2 : ℤ) ^ (r + (j + 1)) - (1 + (2 : ℤ) ^ (r + j) * (q + 2 * m)) ^ 2 =
            -(2 : ℤ) ^ (r + (j + 1) + 1) * m - (2 : ℤ) ^ (2 * (r + j)) * (q + 2 * m) ^ 2 := by
          rw [mul_comm 2 (r + j), pow_mul]
          simp only [pow_add, pow_one]
          ring
        _ = (2 : ℤ) ^ (r + (j + 1) + 1) * -(m + c * (q + 2 * m) ^ 2) := by
          rw [hc]
          ring
    · have hr_eq : r = 1 := by omega
      have hj_eq : j = 0 := by omega
      subst hr_eq hj_eq
      have hx_odd : Odd x := by
        rw [← Int.not_even_iff_odd, even_iff_two_dvd]
        intro h2x
        have h2x2 : (2 : ℤ) ∣ x ^ 2 := dvd_pow h2x two_ne_zero
        rw [pow_one] at hdvd
        have h21 : (2 : ℤ) ∣ 1 := by
          have hsub := dvd_sub h2x2 hdvd
          simpa only [sub_sub_cancel] using hsub
        norm_num at h21
      obtain ⟨m, rfl⟩ := hx_odd
      obtain ⟨t, ht⟩ := Int.even_mul_succ_self m
      have hx2_eight : (2 * m + 1) ^ 2 - 1 = 8 * t := by
        calc
          (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by ring
          _ = 4 * (t + t) := by rw [ht]
          _ = 8 * t := by ring
      have hq_eq : q = 4 * t := by
        change ((2 * m + 1) ^ 2 - 1) / (2 : ℤ) ^ 1 = 4 * t
        rw [pow_one, hx2_eight, show (8 * t : ℤ) = 2 * (4 * t) by ring,
          Int.mul_ediv_cancel_left _ (by norm_num)]
      have hx2_val : (2 * m + 1) ^ 2 = 1 + 8 * t := by linarith
      rw [hq_eq, Int.modEq_iff_dvd]
      refine ⟨-8 * t ^ 2, ?_⟩
      calc
        1 + 4 * t * (2 : ℤ) ^ (1 + (0 + 1)) - (2 * m + 1) ^ (2 ^ (0 + 1 + 1)) =
            1 + 16 * t - ((2 * m + 1) ^ 2) ^ 2 := by ring
        _ = 1 + 16 * t - (1 + 8 * t) ^ 2 := by rw [hx2_val]
        _ = (2 : ℤ) ^ (1 + (0 + 1) + 1) * (-8 * t ^ 2) := by ring

/-- For an integer `x` and positive integer `r` at most the extended $2$-adic valuation of
`x ^ 2 - 1`, raising `x` to `2 ^ (j + 1)` satisfies
`x ^ (2 ^ (j + 1)) ≡ 1 + (((x ^ 2 - 1) / 2 ^ r) % 2) * 2 ^ (r + j) [ZMOD 2 ^ (r + j + 1)]` for
every `j : ℕ`. -/
theorem pow_two_pow_succ_modEq_one_add (x : ℤ) {r : ℕ} (hr1 : 1 ≤ r)
    (hrv : (r : ℕ∞) ≤ emultiplicity (2 : ℤ) (x ^ 2 - 1)) (j : ℕ) :
    x ^ (2 ^ (j + 1)) ≡
      1 + (((x ^ 2 - 1) / (2 : ℤ) ^ r) % 2) * (2 : ℤ) ^ (r + j) [ZMOD (2 : ℤ) ^ (r + j + 1)] :=
  (pow_two_pow_succ_modEq_one_add_div x hr1 hrv j).trans (one_add_emod_mul_pow_modEq _ _ _)

/-! ### Exact prime-power multiplicative order formulas -/

/-- If `p` is prime, `1 ≤ r`, `p` does not divide `x : ℤ`, and `x ^ t ≡ 1 [ZMOD (p : ℤ) ^ r]` for
some positive `t : ℕ` not divisible by `p`, then
`orderOf (x : ZMod (p ^ r)) = orderOf (x : ZMod p)`. -/
theorem orderOf_intCast_prime_pow_eq_of_pow_modEq_one {p r t : ℕ} {x : ℤ}
    (hp : p.Prime) (hr : 1 ≤ r) (hx : ¬ (p : ℤ) ∣ x)
    (ht_pos : 0 < t) (hpt : ¬ p ∣ t) (hxt : x ^ t ≡ 1 [ZMOD (p : ℤ) ^ r]) :
    orderOf (x : ZMod (p ^ r)) = orderOf (x : ZMod p) := by
  obtain ⟨i, -, hord⟩ := exists_orderOf_intCast_prime_pow_eq hp hr hx
  have hdvd : orderOf (x : ZMod (p ^ r)) ∣ t :=
    (orderOf_intCast_dvd_iff_modEq x).mpr (by simpa only [Nat.cast_pow] using hxt)
  have hpi_t : p ^ i ∣ t := (dvd_mul_left (p ^ i) _).trans (hord ▸ hdvd)
  have hfac_le : (p ^ i).factorization p ≤ t.factorization p :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero i hp.ne_zero) ht_pos.ne').mpr hpi_t p
  rw [hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpt,
    Nat.le_zero] at hfac_le
  rw [hord, hfac_le, pow_zero, mul_one]

/-- For an odd prime `p`, integer `x` not divisible by `p`, and exponents `1 ≤ r < k` such that
`p ^ r` divides `x ^ orderOf (x : ZMod p) - 1` while `p ^ (r + 1)` does not, the multiplicative
order of `x` modulo `p ^ k` equals `orderOf (x : ZMod p) * p ^ (k - r)`. -/
theorem orderOf_intCast_odd_prime_pow_eq {p r k : ℕ} {x : ℤ}
    (hp : p.Prime) (hp_odd : Odd p) (hx : ¬ (p : ℤ) ∣ x)
    (hr1 : 1 ≤ r) (hrk : r < k)
    (hdvd : (p : ℤ) ^ r ∣ x ^ orderOf (x : ZMod p) - 1)
    (hndvd : ¬ (p : ℤ) ^ (r + 1) ∣ x ^ orderOf (x : ZMod p) - 1) :
    orderOf (x : ZMod (p ^ k)) = orderOf (x : ZMod p) * p ^ (k - r) := by
  set d := orderOf (x : ZMod p)
  have hd_pos : 0 < d := orderOf_intCast_prime_pos hp hx
  obtain ⟨i, -, hord⟩ := exists_orderOf_intCast_prime_pow_eq (r := k) hp (by omega) hx
  have hrv : (r : ℕ∞) ≤ emultiplicity (p : ℤ) (x ^ d - 1) :=
    pow_dvd_iff_le_emultiplicity.mp hdvd
  set q : ℤ := (x ^ d - 1) / (p : ℤ) ^ r
  have htop : x ^ (d * p ^ (k - r)) ≡ 1 [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    have hcong := pow_prime_pow_modEq_one_add_div hp hp_odd (x ^ d) hr1 hrv (k - r)
    rw [← pow_mul, show r + (k - r) = k by omega] at hcong
    have hmod_k : x ^ (d * p ^ (k - r)) ≡ 1 + q * (p : ℤ) ^ k [ZMOD (p : ℤ) ^ k] :=
      hcong.of_dvd (pow_dvd_pow (p : ℤ) (Nat.le_succ k))
    rw [Nat.cast_pow]
    refine hmod_k.trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-q, by ring⟩
  have hi_le : i ≤ k - r := by
    have hdvd_top : d * p ^ i ∣ d * p ^ (k - r) :=
      hord ▸ (orderOf_intCast_dvd_iff_modEq x).mpr htop
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (Nat.dvd_of_mul_dvd_mul_left hd_pos hdvd_top)
  have hge : k - r ≤ i := by
    by_contra hlt
    have hi_sub : i ≤ k - r - 1 := by omega
    have hdvd_prev : orderOf (x : ZMod (p ^ k)) ∣ d * p ^ (k - r - 1) := by
      rw [hord]
      exact mul_dvd_mul_left d (Nat.pow_dvd_pow p hi_sub)
    have hprev_one : (x ^ d) ^ (p ^ (k - r - 1)) ≡ 1 [ZMOD (p : ℤ) ^ k] := by
      rw [← pow_mul, ← Nat.cast_pow]
      exact (orderOf_intCast_dvd_iff_modEq x).mp hdvd_prev
    have hcong := pow_prime_pow_modEq_one_add_div hp hp_odd (x ^ d) hr1 hrv (k - r - 1)
    rw [show r + (k - r - 1) + 1 = k by omega, show r + (k - r - 1) = k - 1 by omega] at hcong
    have hq_mod : 1 + q * (p : ℤ) ^ (k - 1) ≡ 1 [ZMOD (p : ℤ) ^ k] :=
      hcong.symm.trans hprev_one
    have hpk_dvd : (p : ℤ) ^ k ∣ q * (p : ℤ) ^ (k - 1) := by
      simpa only [add_sub_cancel_left] using hq_mod.symm.dvd
    have hp_dvd_q : (p : ℤ) ∣ q := by
      have hk_split : (p : ℤ) ^ k = (p : ℤ) ^ (k - 1) * (p : ℤ) := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [hk_split, mul_comm q] at hpk_dvd
      exact Int.dvd_of_mul_dvd_mul_left
        (pow_ne_zero (k - 1) (Int.natCast_ne_zero.mpr hp.ne_zero)) hpk_dvd
    apply hndvd
    rw [pow_succ]
    have hmul_q : (p : ℤ) ^ r * q = x ^ d - 1 := Int.mul_ediv_cancel' hdvd
    rw [← hmul_q]
    exact mul_dvd_mul_left ((p : ℤ) ^ r) hp_dvd_q
  rw [hord, le_antisymm hi_le hge]

/-- If `x` is an odd integer and `r ≥ 1` is the exact $2$-adic valuation of `x ^ 2 - 1` (so
`2 ^ r ∣ x ^ 2 - 1` and `¬ 2 ^ (r + 1) ∣ x ^ 2 - 1`), then `2 ^ r` does not divide `x - 1`. -/
theorem two_pow_not_dvd_sub_one_of_sq {r : ℕ} {x : ℤ}
    (hx : ¬ (2 : ℤ) ∣ x) (hr1 : 1 ≤ r)
    (hdvd : (2 : ℤ) ^ r ∣ x ^ 2 - 1) (hndvd : ¬ (2 : ℤ) ^ (r + 1) ∣ x ^ 2 - 1) :
    ¬ (2 : ℤ) ^ r ∣ x - 1 := by
  have hmul : emultiplicity (2 : ℤ) (x - 1) + emultiplicity (2 : ℤ) (x + 1) = (r : ℕ∞) := by
    rw [← emultiplicity_mul Int.prime_two, show (x - 1) * (x + 1) = x ^ 2 - 1 by ring]
    exact emultiplicity_eq_coe.mpr ⟨hdvd, hndvd⟩
  have h2_add : (2 : ℤ) ∣ x + 1 := by
    have hx_odd : Odd x := by rwa [← Int.not_even_iff_odd, even_iff_two_dvd]
    exact even_iff_two_dvd.mp (hx_odd.add_odd odd_one)
  have h1_le : (1 : ℕ∞) ≤ emultiplicity (2 : ℤ) (x + 1) := by
    simpa only [Nat.cast_one, pow_one] using
      (pow_dvd_iff_le_emultiplicity (a := (2 : ℤ)) (b := x + 1) (k := 1)).mp h2_add
  have hr_split : ((r - 1 : ℕ) : ℕ∞) + 1 = (r : ℕ∞) := by
    exact_mod_cast Nat.sub_add_cancel hr1
  have hle_pred : emultiplicity (2 : ℤ) (x - 1) ≤ ((r - 1 : ℕ) : ℕ∞) := by
    refine (ENat.add_le_add_iff_right ENat.one_ne_top).mp ?_
    rw [hr_split, ← hmul]
    exact add_le_add_right h1_le _
  have hlt_r : emultiplicity (2 : ℤ) (x - 1) < (r : ℕ∞) :=
    lt_of_le_of_lt hle_pred (Nat.cast_lt.mpr (Nat.sub_lt hr1 Nat.one_pos))
  rw [pow_dvd_iff_le_emultiplicity]
  exact not_le_of_gt hlt_r

/-- For an odd integer `x` and exponents `1 ≤ r < k` such that `2 ^ r ∣ x ^ 2 - 1` and
`¬ 2 ^ (r + 1) ∣ x ^ 2 - 1`, the multiplicative order of `x` modulo `2 ^ k` equals
`2 ^ (k - r + 1)`. -/
theorem orderOf_intCast_two_pow_eq {r k : ℕ} {x : ℤ}
    (hx : ¬ (2 : ℤ) ∣ x) (hr1 : 1 ≤ r) (hrk : r < k)
    (hdvd : (2 : ℤ) ^ r ∣ x ^ 2 - 1) (hndvd : ¬ (2 : ℤ) ^ (r + 1) ∣ x ^ 2 - 1) :
    orderOf (x : ZMod (2 ^ k)) = 2 ^ (k - r + 1) := by
  have hord2 : orderOf (x : ZMod 2) = 1 := by
    have hpos := orderOf_intCast_prime_pos Nat.prime_two hx
    have hle := orderOf_intCast_prime_le_sub_one Nat.prime_two hx
    omega
  obtain ⟨i, -, hord⟩ := exists_orderOf_intCast_prime_pow_eq (r := k) Nat.prime_two (by omega) hx
  rw [hord2, one_mul] at hord
  have hrv : (r : ℕ∞) ≤ emultiplicity (2 : ℤ) (x ^ 2 - 1) :=
    pow_dvd_iff_le_emultiplicity.mp hdvd
  set q : ℤ := (x ^ 2 - 1) / (2 : ℤ) ^ r
  have htop : x ^ (2 ^ (k - r + 1)) ≡ 1 [ZMOD ((2 ^ k : ℕ) : ℤ)] := by
    have hcong := pow_two_pow_succ_modEq_one_add_div x hr1 hrv (k - r)
    rw [show r + (k - r) = k by omega] at hcong
    have hmod_k : x ^ (2 ^ (k - r + 1)) ≡ 1 + q * (2 : ℤ) ^ k [ZMOD (2 : ℤ) ^ k] :=
      hcong.of_dvd (pow_dvd_pow 2 (Nat.le_succ k))
    rw [Nat.cast_pow, Nat.cast_ofNat]
    refine hmod_k.trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-q, by ring⟩
  have hi_le : i ≤ k - r + 1 := by
    have hdvd_top : 2 ^ i ∣ 2 ^ (k - r + 1) :=
      hord ▸ (orderOf_intCast_dvd_iff_modEq x).mpr htop
    exact (Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).mp hdvd_top
  have hge : k - r + 1 ≤ i := by
    by_contra hlt
    have hi_sub : i ≤ k - r := by omega
    have hdvd_prev : orderOf (x : ZMod (2 ^ k)) ∣ 2 ^ (k - r) := by
      rw [hord]
      exact Nat.pow_dvd_pow 2 hi_sub
    have hprev_one : x ^ (2 ^ (k - r)) ≡ 1 [ZMOD (2 : ℤ) ^ k] := by
      have hcast := (orderOf_intCast_dvd_iff_modEq x).mp hdvd_prev
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hcong := pow_two_pow_succ_modEq_one_add_div x hr1 hrv (k - r - 1)
    rw [show k - r - 1 + 1 = k - r by omega,
      show r + (k - r - 1) + 1 = k by omega,
      show r + (k - r - 1) = k - 1 by omega] at hcong
    have hq_mod : 1 + q * (2 : ℤ) ^ (k - 1) ≡ 1 [ZMOD (2 : ℤ) ^ k] :=
      hcong.symm.trans hprev_one
    have h2k_dvd : (2 : ℤ) ^ k ∣ q * (2 : ℤ) ^ (k - 1) := by
      simpa only [add_sub_cancel_left] using hq_mod.symm.dvd
    have h2_dvd_q : (2 : ℤ) ∣ q := by
      have hk_split : (2 : ℤ) ^ k = (2 : ℤ) ^ (k - 1) * 2 := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [hk_split, mul_comm q] at h2k_dvd
      exact Int.dvd_of_mul_dvd_mul_left (pow_ne_zero (k - 1) (by norm_num)) h2k_dvd
    apply hndvd
    rw [pow_succ]
    have hmul_q : (2 : ℤ) ^ r * q = x ^ 2 - 1 := Int.mul_ediv_cancel' hdvd
    rw [← hmul_q]
    exact mul_dvd_mul_left ((2 : ℤ) ^ r) h2_dvd_q
  rw [hord, le_antisymm hi_le hge]

end Papers.arxiv_2505_07434
