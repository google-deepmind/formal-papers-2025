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

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Dual Modular Exponentiation and Binomial Truncations

This module formalizes the modular exponentiation routines, binomial-series truncations, and
exact modular-multiplication upper bounds used in the performance optimization of prime-power
discrete-logarithm lifting (`arXiv:2505.07434v2`).

When lifting discrete logarithms modulo $p^k$, powers $e^d \bmod p^k$ of a base satisfying
$p^r \mid (e - 1)$ admit low-degree Newton binomial truncations once $2r \ge k$ (linear) or
$3r \ge k$ (quadratic). For the remaining iterations where $3r < k$, computing two powers
$a^{b_1} \bmod m$ and $a^{b_2} \bmod m$ ($b_1 \le b_2$) simultaneously via binary exponentiation
shares all squaring steps and uses at most $3 \lceil \log_2 b_2 \rceil$ modular multiplications
whenever $2 \le \mathrm{threshold} \le 15$ and $2 \le b_2$ (for $\mathrm{threshold} \le 1$ at
$b_1 = b_2 = 2$, the unrolled loop takes $4 > 3 = 3 \lceil \log_2 2 \rceil$ multiplications, as
recorded in `powDualLoopMulCount_two_two_gt`).

## Main declarations

* `pow_modEq_one_add_mul_of_two_mul_ge`, `pow_emod_eq_one_add_mul_of_two_mul_ge`: linear binomial
  truncation $e^d \equiv 1 + (e - 1) d \pmod{p^k}$ when $p^r \mid (e - 1)$ and $k \le 2r$.
* `pow_modEq_one_add_quad_of_three_mul_ge`, `pow_emod_eq_one_add_quad_of_three_mul_ge`: quadratic
  binomial truncation $e^d \equiv 1 + (e - 1)(d + (e - 1)\lfloor d(d - 1)/2\rfloor) \pmod{p^k}$
  when $p^r \mid (e - 1)$ and $k \le 3r$.
* `modPow`, `modPow_def`, `modPow_zero`, `modPow_one`, `modPow_of_two_le`, `modPow_nonneg`,
  `modPow_lt`, `modPow_modEq`, `modPow_eq_pow_emod`: repeated-squaring modular exponentiation and
  its soundness.
* `powMulCount`, `powMulCount_def`, `powMulCount_zero`, `powMulCount_one`, `powMulCount_of_two_le`,
  `powMulCount_le_two_mul_log`, `powMulCount_le_two_mul_clog`: modular-multiplication count of
  repeated squaring and its $2 \lfloor \log_2 n \rfloor \le 2 \lceil \log_2 n \rceil$ upper
  bounds.
* `powDualLoop`, `powDualLoop_def`, `powDualLoop_zero`, `powDualLoop_of_pos`,
  `powDualLoop_fst_modEq`, `powDualLoop_snd_modEq`, `powDualLoop_eq`: shared-squaring binary
  exponentiation loop and its soundness.
* `powDual`, `powDual_def`, `powDual_of_le`, `powDual_of_gt`, `powDual_eq_pow_emod_pair`,
  `powDual_fst_modEq`, `powDual_snd_modEq`: dual modular exponentiation with small-exponent
  fallback and its soundness.
* `powDualLoopMulCount`, `powDualLoopMulCount_def`, `powDualLoopMulCount_zero`,
  `powDualLoopMulCount_of_pos`, `powDualMulCount`, `powDualMulCount_def`, `powDualMulCount_of_le`,
  `powDualMulCount_of_gt`, `powDualLoopMulCount_le_three_mul_clog_of_three_le`,
  `powDualLoopMulCount_le_three_mul_clog`, `powDualMulCount_le_three_mul_clog`,
  `powDualMulCount_le_three_mul_clog_of_two_le`, `powDualMulCount_default_le_three_mul_clog`,
  `powDualLoopMulCount_two_two_gt`: exact modular-multiplication counts for dual exponentiation
  and the worst-case $3 \lceil \log_2 b_2 \rceil$ bound.

## Source correspondence

* Section 4 (`\label{s:4}`, line 344): repeated-squaring modular-multiplication bound — `modPow`,
  `modPow_eq_pow_emod`, `powMulCount`, `powMulCount_le_two_mul_log`,
  `powMulCount_le_two_mul_clog`.
* Equation and Listing 3 (`\label{alg:3}`, lines 429–431): linear binomial
  truncation — `pow_modEq_one_add_mul_of_two_mul_ge`, `pow_emod_eq_one_add_mul_of_two_mul_ge`.
* Section 4 (lines 392–396) and Listing 3 (`\label{alg:3}`, lines 432–434): quadratic binomial
  truncation — `pow_modEq_one_add_quad_of_three_mul_ge`,
  `pow_emod_eq_one_add_quad_of_three_mul_ge`.
* Listing 2 (`\label{alg:2}`, `pow_dual`, lines 406–423) and Section 4 (lines 400–404): dual
  modular exponentiation and its $3 \lceil \log_2 b_2 \rceil$ multiplication bound —
  `powDualLoop`, `powDual`, `powDual_eq_pow_emod_pair`, `powDual_fst_modEq`,
  `powDual_snd_modEq`, `powDualLoopMulCount`, `powDualMulCount`,
  `powDualLoopMulCount_le_three_mul_clog`, `powDualMulCount_le_three_mul_clog`,
  `powDualMulCount_le_three_mul_clog_of_two_le`, `powDualMulCount_default_le_three_mul_clog`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_07434

/-! ### Modular binomial truncations -/

/-- Linear binomial truncation modulo `(p : ℤ) ^ k`: whenever `(p : ℤ) ^ r` divides `e - 1`
and `k ≤ r + r`, raising `e` to a natural-number power `d` is congruent modulo `(p : ℤ) ^ k`
to `1 + (e - 1) * d`. -/
theorem pow_modEq_one_add_mul_of_two_mul_ge {p r k : ℕ} {e : ℤ}
    (hdvd : (p : ℤ) ^ r ∣ e - 1) (hkr : k ≤ r + r) (d : ℕ) :
    e ^ d ≡ 1 + (e - 1) * (d : ℤ) [ZMOD (p : ℤ) ^ k] := by
  have hpk_dvd : (p : ℤ) ^ k ∣ (e - 1) ^ 2 := by
    have hr2 : (p : ℤ) ^ (r + r) ∣ (e - 1) ^ 2 := by
      rw [pow_add, sq]
      exact mul_dvd_mul hdvd hdvd
    exact dvd_trans (pow_dvd_pow (p : ℤ) hkr) hr2
  induction d with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero, add_zero, Int.ModEq.refl]
  | succ d ih =>
    calc
      e ^ (d + 1) = e ^ d * e := pow_succ e d
      _ ≡ (1 + (e - 1) * (d : ℤ)) * e [ZMOD (p : ℤ) ^ k] := ih.mul_right e
      _ = (1 + (e - 1) * ((d + 1 : ℕ) : ℤ)) + (e - 1) ^ 2 * (d : ℤ) := by
        push_cast
        ring
      _ ≡ 1 + (e - 1) * ((d + 1 : ℕ) : ℤ) [ZMOD (p : ℤ) ^ k] :=
        Int.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hpk_dvd (d : ℤ))

/-- Remainder form of linear binomial truncation modulo `(p : ℤ) ^ k`: whenever `(p : ℤ) ^ r`
divides `e - 1` and `k ≤ r + r`, `(e ^ d) % (p : ℤ) ^ k` equals
`(1 + (e - 1) * d) % (p : ℤ) ^ k`. -/
theorem pow_emod_eq_one_add_mul_of_two_mul_ge {p r k : ℕ} {e : ℤ}
    (hdvd : (p : ℤ) ^ r ∣ e - 1) (hkr : k ≤ r + r) (d : ℕ) :
    (e ^ d) % (p : ℤ) ^ k = (1 + (e - 1) * (d : ℤ)) % (p : ℤ) ^ k :=
  pow_modEq_one_add_mul_of_two_mul_ge hdvd hkr d

/-- Quadratic binomial truncation modulo `(p : ℤ) ^ k`: whenever `(p : ℤ) ^ r` divides `e - 1`
and `k ≤ r + r + r`, raising `e` to a natural-number power `d` is congruent modulo
`(p : ℤ) ^ k` to `1 + (e - 1) * (d + (e - 1) * ((d * (d - 1)) / 2))`. -/
theorem pow_modEq_one_add_quad_of_three_mul_ge {p r k : ℕ} {e : ℤ}
    (hdvd : (p : ℤ) ^ r ∣ e - 1) (hkr : k ≤ r + r + r) (d : ℕ) :
    e ^ d ≡ 1 + (e - 1) * ((d : ℤ) + (e - 1) * (((d : ℤ) * ((d : ℤ) - 1)) / 2))
      [ZMOD (p : ℤ) ^ k] := by
  have hpk_dvd : (p : ℤ) ^ k ∣ (e - 1) ^ 3 := by
    have hr3 : (p : ℤ) ^ (r + r + r) ∣ (e - 1) ^ 3 := by
      have h3 : (e - 1) ^ 3 = (e - 1) * (e - 1) * (e - 1) := by ring
      rw [pow_add, pow_add, h3]
      exact mul_dvd_mul (mul_dvd_mul hdvd hdvd) hdvd
    exact dvd_trans (pow_dvd_pow (p : ℤ) hkr) hr3
  induction d with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, Int.zero_ediv, mul_zero, add_zero,
      Int.ModEq.refl]
  | succ d ih =>
    have hchoose :
        (((d + 1 : ℕ) : ℤ) * (((d + 1 : ℕ) : ℤ) - 1)) / 2 =
          ((d : ℤ) * ((d : ℤ) - 1)) / 2 + (d : ℤ) := by
      have hnum :
          ((d + 1 : ℕ) : ℤ) * (((d + 1 : ℕ) : ℤ) - 1) =
            (d : ℤ) * ((d : ℤ) - 1) + 2 * (d : ℤ) := by
        push_cast
        ring
      rw [hnum, Int.add_mul_ediv_left _ _ (by decide : (2 : ℤ) ≠ 0)]
    calc
      e ^ (d + 1) = e ^ d * e := pow_succ e d
      _ ≡ (1 + (e - 1) * ((d : ℤ) + (e - 1) * (((d : ℤ) * ((d : ℤ) - 1)) / 2))) * e
          [ZMOD (p : ℤ) ^ k] := ih.mul_right e
      _ = (1 + (e - 1) * (((d + 1 : ℕ) : ℤ) +
            (e - 1) * ((((d + 1 : ℕ) : ℤ) * (((d + 1 : ℕ) : ℤ) - 1)) / 2))) +
            (e - 1) ^ 3 * (((d : ℤ) * ((d : ℤ) - 1)) / 2) := by
        rw [hchoose]
        push_cast
        ring
      _ ≡ 1 + (e - 1) * (((d + 1 : ℕ) : ℤ) +
            (e - 1) * ((((d + 1 : ℕ) : ℤ) * (((d + 1 : ℕ) : ℤ) - 1)) / 2))
          [ZMOD (p : ℤ) ^ k] :=
        Int.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hpk_dvd _)

/-- Remainder form of quadratic binomial truncation modulo `(p : ℤ) ^ k`: whenever
`(p : ℤ) ^ r` divides `e - 1` and `k ≤ r + r + r`, `(e ^ d) % (p : ℤ) ^ k` equals
`(1 + (e - 1) * (d + (e - 1) * ((d * (d - 1)) / 2))) % (p : ℤ) ^ k`. -/
theorem pow_emod_eq_one_add_quad_of_three_mul_ge {p r k : ℕ} {e : ℤ}
    (hdvd : (p : ℤ) ^ r ∣ e - 1) (hkr : k ≤ r + r + r) (d : ℕ) :
    (e ^ d) % (p : ℤ) ^ k =
      (1 + (e - 1) * ((d : ℤ) + (e - 1) * (((d : ℤ) * ((d : ℤ) - 1)) / 2))) % (p : ℤ) ^ k :=
  pow_modEq_one_add_quad_of_three_mul_ge hdvd hkr d

/-! ### Repeated-squaring modular exponentiation and multiplication count -/

/-- Standard top-down repeated-squaring modular exponentiation computing `(a ^ n) % m`. -/
def modPow (a : ℤ) (n : ℕ) (m : ℤ) : ℤ :=
  if n = 0 then
    1 % m
  else if n = 1 then
    a % m
  else
    let half := modPow a (n / 2) m
    let sq := (half * half) % m
    if n % 2 = 1 then (sq * a) % m else sq
termination_by n
decreasing_by omega

/-- Unfolding equation for `modPow`. -/
theorem modPow_def (a : ℤ) (n : ℕ) (m : ℤ) :
    modPow a n m =
      if n = 0 then 1 % m
      else if n = 1 then a % m
      else
        let half := modPow a (n / 2) m
        let sq := (half * half) % m
        if n % 2 = 1 then (sq * a) % m else sq := by
  rw [modPow]

/-- Evaluating `modPow` at exponent `0` yields `1 % m`. -/
@[simp, grind =]
theorem modPow_zero (a m : ℤ) : modPow a 0 m = 1 % m := by
  rw [modPow_def]
  simp only [↓reduceIte]

/-- Evaluating `modPow` at exponent `1` yields `a % m`. -/
@[simp, grind =]
theorem modPow_one (a m : ℤ) : modPow a 1 m = a % m := by
  rw [modPow_def]
  simp only [one_ne_zero, ↓reduceIte]

/-- Recursive step of `modPow` for exponents `2 ≤ n`. -/
theorem modPow_of_two_le (a : ℤ) {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    modPow a n m =
      let half := modPow a (n / 2) m
      let sq := (half * half) % m
      if n % 2 = 1 then (sq * a) % m else sq := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  rw [modPow_def, ite_eq_right hn0, ite_eq_right hn1]

/-- For a positive modulus `1 ≤ m`, `modPow a n m` is nonnegative. -/
theorem modPow_nonneg (a : ℤ) (n : ℕ) {m : ℤ} (hm : 1 ≤ m) : 0 ≤ modPow a n m := by
  have hm0 : m ≠ 0 := by omega
  rw [modPow_def]
  split_ifs
  · exact Int.emod_nonneg 1 hm0
  · exact Int.emod_nonneg a hm0
  · exact Int.emod_nonneg _ hm0
  · exact Int.emod_nonneg _ hm0

/-- For a positive modulus `1 ≤ m`, `modPow a n m` is strictly less than `m`. -/
theorem modPow_lt (a : ℤ) (n : ℕ) {m : ℤ} (hm : 1 ≤ m) : modPow a n m < m := by
  have hmp : 0 < m := by omega
  rw [modPow_def]
  split_ifs
  · exact Int.emod_lt_of_pos 1 hmp
  · exact Int.emod_lt_of_pos a hmp
  · exact Int.emod_lt_of_pos _ hmp
  · exact Int.emod_lt_of_pos _ hmp

/-- `modPow a n m` is congruent to `a ^ n` modulo `m` for every modulus `m : ℤ`. -/
theorem modPow_modEq (a : ℤ) (n : ℕ) (m : ℤ) : modPow a n m ≡ a ^ n [ZMOD m] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [modPow_zero, pow_zero]
      exact Int.mod_modEq 1 m
    rcases eq_or_ne n 1 with rfl | hn1
    · simp only [modPow_one, pow_one]
      exact Int.mod_modEq a m
    have hn2 : 2 ≤ n := by omega
    have hdiv_lt : n / 2 < n := by omega
    have ih_half : modPow a (n / 2) m ≡ a ^ (n / 2) [ZMOD m] := ih (n / 2) hdiv_lt
    have hsq :
        ((modPow a (n / 2) m * modPow a (n / 2) m) % m) ≡ a ^ (2 * (n / 2)) [ZMOD m] := by
      have hmul : modPow a (n / 2) m * modPow a (n / 2) m ≡
          a ^ (n / 2) * a ^ (n / 2) [ZMOD m] := ih_half.mul ih_half
      have hpow : a ^ (n / 2) * a ^ (n / 2) = a ^ (2 * (n / 2)) := by
        rw [two_mul, pow_add]
      exact (Int.mod_modEq _ m).trans (hpow ▸ hmul)
    rw [modPow_of_two_le a hn2 m]
    dsimp only
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · rw [ite_eq_right (by omega : ¬ n % 2 = 1)]
      have hn_eq : 2 * (n / 2) = n := by omega
      calc
        (modPow a (n / 2) m * modPow a (n / 2) m) % m
            ≡ a ^ (2 * (n / 2)) [ZMOD m] := hsq
        _ = a ^ n := by rw [hn_eq]
    · rw [ite_eq_left hmod]
      have hn_eq : 2 * (n / 2) + 1 = n := by omega
      calc
        (((modPow a (n / 2) m * modPow a (n / 2) m) % m) * a) % m
            ≡ ((modPow a (n / 2) m * modPow a (n / 2) m) % m) * a [ZMOD m] := Int.mod_modEq _ m
        _ ≡ a ^ (2 * (n / 2)) * a [ZMOD m] := hsq.mul_right a
        _ = a ^ n := by rw [← pow_succ, hn_eq]

/-- Soundness of repeated squaring: for `1 ≤ m`, `modPow a n m` equals `(a ^ n) % m`. -/
theorem modPow_eq_pow_emod (a : ℤ) (n : ℕ) {m : ℤ} (hm : 1 ≤ m) :
    modPow a n m = (a ^ n) % m := by
  have hmod : (modPow a n m) % m = modPow a n m :=
    Int.emod_eq_of_lt (modPow_nonneg a n hm) (modPow_lt a n hm)
  exact hmod.symm.trans (modPow_modEq a n m)

/-- Exact count of modular multiplications performed by `modPow a n m`. -/
def powMulCount (n : ℕ) : ℕ :=
  if n = 0 then
    0
  else if n = 1 then
    0
  else
    powMulCount (n / 2) + 1 + n % 2
termination_by n
decreasing_by omega

/-- Unfolding equation for `powMulCount`. -/
theorem powMulCount_def (n : ℕ) :
    powMulCount n =
      if n = 0 then 0
      else if n = 1 then 0
      else powMulCount (n / 2) + 1 + n % 2 := by
  rw [powMulCount]

/-- `powMulCount` performs `0` modular multiplications at exponent `0`. -/
@[simp, grind =]
theorem powMulCount_zero : powMulCount 0 = 0 := by
  rw [powMulCount_def]
  simp only [↓reduceIte]

/-- `powMulCount` performs `0` modular multiplications at exponent `1`. -/
@[simp, grind =]
theorem powMulCount_one : powMulCount 1 = 0 := by
  rw [powMulCount_def]
  simp only [one_ne_zero, ↓reduceIte]

/-- Recursive step of `powMulCount` for exponents `2 ≤ n`. -/
theorem powMulCount_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    powMulCount n = powMulCount (n / 2) + 1 + n % 2 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  rw [powMulCount_def, ite_eq_right hn0, ite_eq_right hn1]

/-- Repeated squaring uses at most `2 * Nat.log 2 n` modular multiplications for every `n : ℕ`. -/
theorem powMulCount_le_two_mul_log (n : ℕ) : powMulCount n ≤ 2 * Nat.log 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 2 with hn2 | hn2
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · simp only [powMulCount_zero, zero_le]
      · simp only [powMulCount_one, zero_le]
    · have hdiv_lt : n / 2 < n := by omega
      have ih_half : powMulCount (n / 2) ≤ 2 * Nat.log 2 (n / 2) := ih (n / 2) hdiv_lt
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
        Nat.log_of_one_lt_of_le Nat.one_lt_two hn2
      rw [powMulCount_of_two_le hn2, hlog]
      omega

/-- Repeated squaring uses at most `2 * Nat.clog 2 n` modular multiplications for every `n : ℕ`. -/
theorem powMulCount_le_two_mul_clog (n : ℕ) : powMulCount n ≤ 2 * Nat.clog 2 n :=
  (powMulCount_le_two_mul_log n).trans (Nat.mul_le_mul_left 2 (Nat.log_le_clog 2 n))

/-! ### Dual modular exponentiation and `3 * Nat.clog 2 b2` multiplication bound -/

/-- Tail-recursive shared-squaring binary exponentiation loop accumulating
`((r1 * a ^ b1) % m, (r2 * a ^ b2) % m)` when `b1 ≤ b2`. -/
def powDualLoop (a : ℤ) (b1 b2 : ℕ) (m r1 r2 : ℤ) : ℤ × ℤ :=
  if 0 < b2 then
    let r1' := if b1 % 2 = 1 then (r1 * a) % m else r1
    let r2' := if b2 % 2 = 1 then (r2 * a) % m else r2
    let a' := (a * a) % m
    powDualLoop a' (b1 / 2) (b2 / 2) m r1' r2'
  else
    (r1, r2)
termination_by b2
decreasing_by omega

/-- Unfolding equation for `powDualLoop`. -/
theorem powDualLoop_def (a : ℤ) (b1 b2 : ℕ) (m r1 r2 : ℤ) :
    powDualLoop a b1 b2 m r1 r2 =
      if 0 < b2 then
        let r1' := if b1 % 2 = 1 then (r1 * a) % m else r1
        let r2' := if b2 % 2 = 1 then (r2 * a) % m else r2
        let a' := (a * a) % m
        powDualLoop a' (b1 / 2) (b2 / 2) m r1' r2'
      else
        (r1, r2) := by
  rw [powDualLoop]

/-- When `b2 = 0`, `powDualLoop` terminates immediately and returns `(r1, r2)`. -/
@[simp, grind =]
theorem powDualLoop_zero (a : ℤ) (b1 : ℕ) (m r1 r2 : ℤ) :
    powDualLoop a b1 0 m r1 r2 = (r1, r2) := by
  rw [powDualLoop_def]
  simp only [lt_self_iff_false, ↓reduceIte]

/-- Single iteration step of `powDualLoop` when `0 < b2`. -/
theorem powDualLoop_of_pos (a : ℤ) (b1 : ℕ) {b2 : ℕ} (hb2 : 0 < b2) (m r1 r2 : ℤ) :
    powDualLoop a b1 b2 m r1 r2 =
      let r1' := if b1 % 2 = 1 then (r1 * a) % m else r1
      let r2' := if b2 % 2 = 1 then (r2 * a) % m else r2
      let a' := (a * a) % m
      powDualLoop a' (b1 / 2) (b2 / 2) m r1' r2' := by
  rw [powDualLoop_def, ite_eq_left hb2]

private lemma step_acc_pow_modEq (a m r : ℤ) (b : ℕ) :
    (if b % 2 = 1 then (r * a) % m else r) * ((a * a) % m) ^ (b / 2) ≡
      r * a ^ b [ZMOD m] := by
  have hsq : ((a * a) % m) ^ (b / 2) ≡ a ^ (2 * (b / 2)) [ZMOD m] := by
    have hp := (Int.mod_modEq (a * a) m).pow (b / 2)
    have hpow : (a * a) ^ (b / 2) = a ^ (2 * (b / 2)) := by
      rw [← sq, ← pow_mul]
    exact hpow ▸ hp
  rcases Nat.mod_two_eq_zero_or_one b with hmod | hmod
  · rw [ite_eq_right (by omega : ¬ b % 2 = 1)]
    have hb_eq : 2 * (b / 2) = b := by omega
    calc
      r * ((a * a) % m) ^ (b / 2) ≡ r * a ^ (2 * (b / 2)) [ZMOD m] := hsq.mul_left r
      _ = r * a ^ b := by rw [hb_eq]
  · rw [ite_eq_left hmod]
    have hb_eq : 2 * (b / 2) + 1 = b := by omega
    calc
      ((r * a) % m) * ((a * a) % m) ^ (b / 2)
          ≡ (r * a) * a ^ (2 * (b / 2)) [ZMOD m] := (Int.mod_modEq (r * a) m).mul hsq
      _ = r * (a ^ (2 * (b / 2)) * a) := by ring
      _ = r * a ^ b := by rw [← pow_succ, hb_eq]

/-- First-component congruence invariant of `powDualLoop` when `b1 ≤ b2`. -/
theorem powDualLoop_fst_modEq {b1 b2 : ℕ} (hb : b1 ≤ b2) (a m r1 r2 : ℤ) :
    (powDualLoop a b1 b2 m r1 r2).1 ≡ r1 * a ^ b1 [ZMOD m] := by
  induction b2 using Nat.strong_induction_on generalizing a b1 r1 r2 with
  | ind b2 ih =>
    rcases eq_or_lt_of_le (Nat.zero_le b2) with rfl | hb2
    · have hb1 : b1 = 0 := Nat.le_zero.mp hb
      subst hb1
      simp only [powDualLoop_zero, pow_zero, mul_one, Int.ModEq.refl]
    · rw [powDualLoop_of_pos a b1 hb2 m r1 r2]
      dsimp only
      have hdiv_lt : b2 / 2 < b2 := Nat.div_lt_self hb2 Nat.one_lt_two
      have hdiv_le : b1 / 2 ≤ b2 / 2 := Nat.div_le_div_right hb
      exact (ih (b2 / 2) hdiv_lt hdiv_le _ _ _).trans (step_acc_pow_modEq a m r1 b1)

/-- Second-component congruence invariant of `powDualLoop`. -/
theorem powDualLoop_snd_modEq (a : ℤ) (b1 b2 : ℕ) (m r1 r2 : ℤ) :
    (powDualLoop a b1 b2 m r1 r2).2 ≡ r2 * a ^ b2 [ZMOD m] := by
  induction b2 using Nat.strong_induction_on generalizing a b1 r1 r2 with
  | ind b2 ih =>
    rcases eq_or_lt_of_le (Nat.zero_le b2) with rfl | hb2
    · simp only [powDualLoop_zero, pow_zero, mul_one, Int.ModEq.refl]
    · rw [powDualLoop_of_pos a b1 hb2 m r1 r2]
      dsimp only
      have hdiv_lt : b2 / 2 < b2 := Nat.div_lt_self hb2 Nat.one_lt_two
      exact (ih (b2 / 2) hdiv_lt _ _ _ _).trans (step_acc_pow_modEq a m r2 b2)

/-- Exact evaluation of `powDualLoop` when `b1 ≤ b2` and the accumulators `r1, r2` lie in
`[0, m)`. -/
theorem powDualLoop_eq {b1 b2 : ℕ} (hb : b1 ≤ b2) {m r1 r2 : ℤ}
    (hr1_lo : 0 ≤ r1) (hr1_hi : r1 < m) (hr2_lo : 0 ≤ r2) (hr2_hi : r2 < m) (a : ℤ) :
    powDualLoop a b1 b2 m r1 r2 = ((r1 * a ^ b1) % m, (r2 * a ^ b2) % m) := by
  induction b2 using Nat.strong_induction_on generalizing a b1 r1 r2 with
  | ind b2 ih =>
    rcases eq_or_lt_of_le (Nat.zero_le b2) with rfl | hb2
    · have hb1 : b1 = 0 := Nat.le_zero.mp hb
      subst hb1
      simp only [powDualLoop_zero, pow_zero, mul_one]
      rw [Int.emod_eq_of_lt hr1_lo hr1_hi, Int.emod_eq_of_lt hr2_lo hr2_hi]
    · have hm0 : m ≠ 0 := by omega
      have hmp : 0 < m := by omega
      let r1' := if b1 % 2 = 1 then (r1 * a) % m else r1
      let r2' := if b2 % 2 = 1 then (r2 * a) % m else r2
      have hr1'_lo : 0 ≤ r1' := by
        dsimp only [r1']
        split_ifs
        · exact Int.emod_nonneg _ hm0
        · exact hr1_lo
      have hr1'_hi : r1' < m := by
        dsimp only [r1']
        split_ifs
        · exact Int.emod_lt_of_pos _ hmp
        · exact hr1_hi
      have hr2'_lo : 0 ≤ r2' := by
        dsimp only [r2']
        split_ifs
        · exact Int.emod_nonneg _ hm0
        · exact hr2_lo
      have hr2'_hi : r2' < m := by
        dsimp only [r2']
        split_ifs
        · exact Int.emod_lt_of_pos _ hmp
        · exact hr2_hi
      rw [powDualLoop_of_pos a b1 hb2 m r1 r2]
      dsimp only
      have hdiv_lt : b2 / 2 < b2 := Nat.div_lt_self hb2 Nat.one_lt_two
      have hdiv_le : b1 / 2 ≤ b2 / 2 := Nat.div_le_div_right hb
      rw [ih (b2 / 2) hdiv_lt hdiv_le hr1'_lo hr1'_hi hr2'_lo hr2'_hi ((a * a) % m)]
      exact Prod.ext (step_acc_pow_modEq a m r1 b1) (step_acc_pow_modEq a m r2 b2)

/-- Dual modular exponentiation computing `((a ^ b1) % m, (a ^ b2) % m)` for `b1 ≤ b2`,
falling back to two powers `a ^ b1` and `a ^ (b2 - b1)` when `b2 ≤ threshold` and using
`powDualLoop` above `threshold`. -/
def powDual (a : ℤ) (b1 b2 : ℕ) (m : ℤ) (threshold : ℕ := 15) : ℤ × ℤ :=
  if b2 ≤ threshold then
    let r1 := (a ^ b1) % m
    let r2 := (a ^ (b2 - b1)) % m
    (r1, (r1 * r2) % m)
  else
    powDualLoop a b1 b2 m 1 1

/-- Unfolding equation for `powDual`. -/
theorem powDual_def (a : ℤ) (b1 b2 : ℕ) (m : ℤ) (threshold : ℕ) :
    powDual a b1 b2 m threshold =
      if b2 ≤ threshold then
        let r1 := (a ^ b1) % m
        let r2 := (a ^ (b2 - b1)) % m
        (r1, (r1 * r2) % m)
      else
        powDualLoop a b1 b2 m 1 1 :=
  rfl

/-- Small-exponent branch of `powDual` when `b2 ≤ threshold`. -/
theorem powDual_of_le (a : ℤ) (b1 : ℕ) {b2 threshold : ℕ} (h : b2 ≤ threshold) (m : ℤ) :
    powDual a b1 b2 m threshold =
      ((a ^ b1) % m, (((a ^ b1) % m) * ((a ^ (b2 - b1)) % m)) % m) := by
  rw [powDual_def, ite_eq_left h]

/-- Shared-squaring branch of `powDual` when `threshold < b2`. -/
theorem powDual_of_gt (a : ℤ) (b1 : ℕ) {b2 threshold : ℕ} (h : threshold < b2) (m : ℤ) :
    powDual a b1 b2 m threshold = powDualLoop a b1 b2 m 1 1 := by
  rw [powDual_def, ite_eq_right (Nat.not_le.mpr h)]

/-- Exact pair evaluation of `powDual`: for `2 ≤ m` and `b1 ≤ b2`,
`powDual a b1 b2 m threshold` equals `((a ^ b1) % m, (a ^ b2) % m)`. -/
theorem powDual_eq_pow_emod_pair {m : ℤ} (hm : 2 ≤ m) {b1 b2 : ℕ} (hb : b1 ≤ b2)
    (a : ℤ) (threshold : ℕ) :
    powDual a b1 b2 m threshold = ((a ^ b1) % m, (a ^ b2) % m) := by
  rw [powDual_def]
  split_ifs with hth
  · dsimp only
    rw [← Int.mul_emod, ← pow_add, Nat.add_sub_of_le hb]
  · have h1m : (1 : ℤ) < m := by omega
    rw [powDualLoop_eq hb zero_le_one h1m zero_le_one h1m a, one_mul, one_mul]

/-- First-component modular soundness of `powDual` for `1 ≤ m` and `b1 ≤ b2`. -/
theorem powDual_fst_modEq {m : ℤ} (hm : 1 ≤ m) {b1 b2 : ℕ} (hb : b1 ≤ b2)
    (a : ℤ) (threshold : ℕ) :
    (powDual a b1 b2 m threshold).1 ≡ a ^ b1 [ZMOD m] := by
  obtain rfl | hm2 := eq_or_lt_of_le hm
  · exact Int.modEq_one
  · rw [powDual_eq_pow_emod_pair hm2 hb a threshold]
    exact Int.mod_modEq (a ^ b1) m

/-- Second-component modular soundness of `powDual` for `1 ≤ m` and `b1 ≤ b2`. -/
theorem powDual_snd_modEq {m : ℤ} (hm : 1 ≤ m) {b1 b2 : ℕ} (hb : b1 ≤ b2)
    (a : ℤ) (threshold : ℕ) :
    (powDual a b1 b2 m threshold).2 ≡ a ^ b2 [ZMOD m] := by
  obtain rfl | hm2 := eq_or_lt_of_le hm
  · exact Int.modEq_one
  · rw [powDual_eq_pow_emod_pair hm2 hb a threshold]
    exact Int.mod_modEq (a ^ b2) m

/-! ### Exact multiplication counters for `powDualLoop` and `powDual` -/

/-- Exact number of modular multiplications performed by `powDualLoop a b1 b2 m r1 r2`. -/
def powDualLoopMulCount (b1 b2 : ℕ) : ℕ :=
  if 0 < b2 then
    (if b1 % 2 = 1 then 1 else 0) + (if b2 % 2 = 1 then 1 else 0) + 1 +
      powDualLoopMulCount (b1 / 2) (b2 / 2)
  else
    0
termination_by b2
decreasing_by omega

/-- Unfolding equation for `powDualLoopMulCount`. -/
theorem powDualLoopMulCount_def (b1 b2 : ℕ) :
    powDualLoopMulCount b1 b2 =
      if 0 < b2 then
        (if b1 % 2 = 1 then 1 else 0) + (if b2 % 2 = 1 then 1 else 0) + 1 +
          powDualLoopMulCount (b1 / 2) (b2 / 2)
      else
        0 := by
  rw [powDualLoopMulCount]

/-- `powDualLoopMulCount` performs `0` multiplications when `b2 = 0`. -/
@[simp, grind =]
theorem powDualLoopMulCount_zero (b1 : ℕ) : powDualLoopMulCount b1 0 = 0 := by
  rw [powDualLoopMulCount_def]
  simp only [lt_self_iff_false, ↓reduceIte]

/-- Single iteration step of `powDualLoopMulCount` when `0 < b2`. -/
theorem powDualLoopMulCount_of_pos (b1 : ℕ) {b2 : ℕ} (hb2 : 0 < b2) :
    powDualLoopMulCount b1 b2 =
      (if b1 % 2 = 1 then 1 else 0) + (if b2 % 2 = 1 then 1 else 0) + 1 +
        powDualLoopMulCount (b1 / 2) (b2 / 2) := by
  rw [powDualLoopMulCount_def, ite_eq_left hb2]

/-- Exact number of modular multiplications performed by `powDual a b1 b2 m threshold`
when small powers are evaluated via `modPow`. -/
def powDualMulCount (b1 b2 : ℕ) (threshold : ℕ := 15) : ℕ :=
  if b2 ≤ threshold then
    powMulCount b1 + powMulCount (b2 - b1) + 1
  else
    powDualLoopMulCount b1 b2

/-- Unfolding equation for `powDualMulCount`. -/
theorem powDualMulCount_def (b1 b2 threshold : ℕ) :
    powDualMulCount b1 b2 threshold =
      if b2 ≤ threshold then
        powMulCount b1 + powMulCount (b2 - b1) + 1
      else
        powDualLoopMulCount b1 b2 :=
  rfl

/-- Small-exponent branch of `powDualMulCount` when `b2 ≤ threshold`. -/
theorem powDualMulCount_of_le (b1 : ℕ) {b2 threshold : ℕ} (h : b2 ≤ threshold) :
    powDualMulCount b1 b2 threshold = powMulCount b1 + powMulCount (b2 - b1) + 1 := by
  rw [powDualMulCount_def, ite_eq_left h]

/-- Shared-squaring branch of `powDualMulCount` when `threshold < b2`. -/
theorem powDualMulCount_of_gt (b1 : ℕ) {b2 threshold : ℕ} (h : threshold < b2) :
    powDualMulCount b1 b2 threshold = powDualLoopMulCount b1 b2 := by
  rw [powDualMulCount_def, ite_eq_right (Nat.not_le.mpr h)]

private def bitLen (n : ℕ) : ℕ :=
  if 0 < n then 1 + bitLen (n / 2) else 0
termination_by n
decreasing_by omega

private def popCount (n : ℕ) : ℕ :=
  if 0 < n then (if n % 2 = 1 then 1 else 0) + popCount (n / 2) else 0
termination_by n
decreasing_by omega

private lemma bitLen_zero : bitLen 0 = 0 := by
  rw [bitLen]
  simp only [lt_self_iff_false, ↓reduceIte]

private lemma popCount_zero : popCount 0 = 0 := by
  rw [popCount]
  simp only [lt_self_iff_false, ↓reduceIte]

private lemma bitLen_of_pos {n : ℕ} (hn : 0 < n) : bitLen n = 1 + bitLen (n / 2) := by
  rw [bitLen, ite_eq_left hn]

private lemma popCount_of_pos {n : ℕ} (hn : 0 < n) :
    popCount n = (if n % 2 = 1 then 1 else 0) + popCount (n / 2) := by
  rw [popCount, ite_eq_left hn]

private lemma popCount_le_bitLen (n : ℕ) : popCount n ≤ bitLen n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · rw [popCount_zero, bitLen_zero]
    · rw [popCount_of_pos hn, bitLen_of_pos hn]
      have ih_div := ih (n / 2) (Nat.div_lt_self hn Nat.one_lt_two)
      split_ifs <;> omega

private lemma bitLen_eq_log_succ {n : ℕ} (hn : 0 < n) : bitLen n = Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [bitLen_of_pos hn]
    rcases lt_or_ge n 2 with hn2 | hn2
    · have hn1 : n = 1 := by omega
      subst hn1
      simp only [Nat.div_eq_of_lt Nat.one_lt_two, bitLen_zero, add_zero, Nat.log_one_right,
        zero_add]
    · have hdiv_pos : 0 < n / 2 := Nat.div_pos hn2 Nat.zero_lt_two
      have hdiv_lt : n / 2 < n := Nat.div_lt_self hn Nat.one_lt_two
      rw [ih (n / 2) hdiv_lt hdiv_pos, Nat.log_of_one_lt_of_le Nat.one_lt_two hn2]
      omega

private lemma bitLen_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) : bitLen n ≤ k := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · rw [bitLen_zero]
    exact Nat.zero_le k
  · rw [bitLen_eq_log_succ hn]
    have hlt : Nat.log 2 n < k := Nat.log_lt_of_lt_pow (Nat.ne_of_gt hn) h
    omega

private lemma popCount_two_pow (k : ℕ) : popCount (2 ^ k) = 1 := by
  induction k with
  | zero =>
    rw [pow_zero, popCount_of_pos Nat.zero_lt_one]
    simp only [Nat.mod_succ, ↓reduceIte, Nat.div_eq_of_lt Nat.one_lt_two, popCount_zero, add_zero]
  | succ k ih =>
    have hpos : 0 < 2 ^ (k + 1) := Nat.pow_pos Nat.zero_lt_two
    have hmod : 2 ^ (k + 1) % 2 = 0 := by
      rw [pow_succ]
      exact Nat.mul_mod_left (2 ^ k) 2
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ]
      exact Nat.mul_div_left (2 ^ k) Nat.zero_lt_two
    rw [popCount_of_pos hpos, hmod, ite_eq_right Nat.zero_ne_one, zero_add, hdiv, ih]

private lemma powDualLoopMulCount_eq_popCount_add_bitLen {b1 b2 : ℕ} (hb : b1 ≤ b2) :
    powDualLoopMulCount b1 b2 = popCount b1 + popCount b2 + bitLen b2 := by
  induction b2 using Nat.strong_induction_on generalizing b1 with
  | ind b2 ih =>
    rcases eq_or_lt_of_le (Nat.zero_le b2) with rfl | hb2
    · have hb1 : b1 = 0 := Nat.le_zero.mp hb
      subst hb1
      rw [powDualLoopMulCount_zero, popCount_zero, bitLen_zero]
    · have hdiv_lt : b2 / 2 < b2 := Nat.div_lt_self hb2 Nat.one_lt_two
      have hdiv_le : b1 / 2 ≤ b2 / 2 := Nat.div_le_div_right hb
      rw [powDualLoopMulCount_of_pos b1 hb2, ih (b2 / 2) hdiv_lt hdiv_le,
        popCount_of_pos hb2, bitLen_of_pos hb2]
      rcases eq_or_lt_of_le (Nat.zero_le b1) with rfl | hb1
      · simp only [Nat.zero_mod, zero_ne_one, ↓reduceIte, Nat.zero_div, popCount_zero]
        omega
      · rw [popCount_of_pos hb1]
        omega

/-- Worst-case modular-multiplication bound for `powDualLoop`: for `b1 ≤ b2` and `3 ≤ b2`,
`powDualLoopMulCount b1 b2 ≤ 3 * Nat.clog 2 b2`. -/
theorem powDualLoopMulCount_le_three_mul_clog_of_three_le {b1 b2 : ℕ}
    (hb : b1 ≤ b2) (hb2 : 3 ≤ b2) :
    powDualLoopMulCount b1 b2 ≤ 3 * Nat.clog 2 b2 := by
  have hb2_pos : 0 < b2 := by omega
  have hb2_ne : b2 ≠ 0 := by omega
  rw [powDualLoopMulCount_eq_popCount_add_bitLen hb]
  let k := Nat.log 2 b2
  have hpow_le : 2 ^ k ≤ b2 := Nat.pow_log_le_self 2 hb2_ne
  have hlt_pow_succ : b2 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two b2
  have hbit2 : bitLen b2 = k + 1 := bitLen_eq_log_succ hb2_pos
  obtain hpow_eq | hpow_lt := eq_or_lt_of_le hpow_le
  · rw [← hpow_eq] at hb hb2 ⊢
    have hk2 : 2 ≤ k := by
      rcases lt_or_ge k 2 with hk_lt | hk_ge
      · obtain hk0 | hk1 : k = 0 ∨ k = 1 := by omega
        · rw [hk0] at hb2
          omega
        · rw [hk1] at hb2
          omega
      · exact hk_ge
    have hclog : Nat.clog 2 (2 ^ k) = k := Nat.clog_pow 2 k Nat.one_lt_two
    have hpop2 : popCount (2 ^ k) = 1 := popCount_two_pow k
    have hpop1 : popCount b1 ≤ k := by
      obtain rfl | hb1_lt := eq_or_lt_of_le hb
      · rw [popCount_two_pow]
        omega
      · exact (popCount_le_bitLen b1).trans (bitLen_le_of_lt_two_pow hb1_lt)
    have hbit_pow : bitLen (2 ^ k) = k + 1 := by
      rw [hpow_eq]
      exact hbit2
    rw [hpop2, hbit_pow, hclog]
    omega
  · have hclog : k + 1 ≤ Nat.clog 2 b2 :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hpow_lt
    have hpop1 : popCount b1 ≤ k + 1 :=
      (popCount_le_bitLen b1).trans (bitLen_le_of_lt_two_pow (lt_of_le_of_lt hb hlt_pow_succ))
    have hpop2 : popCount b2 ≤ k + 1 := hbit2 ▸ popCount_le_bitLen b2
    omega

/-- Worst-case modular-multiplication bound for `powDualLoop` when `b1 ≤ b2` and
`4 ≤ b2`. -/
theorem powDualLoopMulCount_le_three_mul_clog {b1 b2 : ℕ}
    (hb : b1 ≤ b2) (hb2 : 4 ≤ b2) :
    powDualLoopMulCount b1 b2 ≤ 3 * Nat.clog 2 b2 :=
  powDualLoopMulCount_le_three_mul_clog_of_three_le hb (by omega)

private lemma powMulCount_fallback_le_three_mul_clog {b1 b2 : ℕ}
    (hb : b1 ≤ b2) (hb2 : 2 ≤ b2) (hb2_hi : b2 ≤ 15) :
    powMulCount b1 + powMulCount (b2 - b1) + 1 ≤ 3 * Nat.clog 2 b2 := by
  have h_le2 : ∀ {x : ℕ}, x ≤ 3 → powMulCount x ≤ 2 := fun {x} hx ↦ by
    have hlog : Nat.log 2 x ≤ Nat.log 2 3 := Nat.log_mono_right hx
    have h3 : Nat.log 2 3 = 1 := by decide
    have hmul := powMulCount_le_two_mul_log x
    omega
  have h_le4 : ∀ {x : ℕ}, x ≤ 7 → powMulCount x ≤ 4 := fun {x} hx ↦ by
    have hlog : Nat.log 2 x ≤ Nat.log 2 7 := Nat.log_mono_right hx
    have h7 : Nat.log 2 7 = 2 := by decide
    have hmul := powMulCount_le_two_mul_log x
    omega
  have h_le6 : ∀ {x : ℕ}, x ≤ 15 → powMulCount x ≤ 6 := fun {x} hx ↦ by
    have hlog : Nat.log 2 x ≤ Nat.log 2 15 := Nat.log_mono_right hx
    have h15 : Nat.log 2 15 = 3 := by decide
    have hmul := powMulCount_le_two_mul_log x
    omega
  rcases eq_or_lt_of_le hb2 with h2 | hb3
  · subst h2
    have hc2 : Nat.clog 2 2 = 1 := by decide
    have hp2 : powMulCount 2 = 1 := by
      rw [powMulCount_of_two_le le_rfl]
      simp only [Nat.div_self Nat.zero_lt_two, powMulCount_one, Nat.mod_self]
    obtain rfl | rfl | rfl : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 := by omega
    · simp only [Nat.sub_zero, powMulCount_zero, hp2, hc2]
      omega
    · simp only [Nat.reduceSub, powMulCount_one, hc2]
      omega
    · simp only [Nat.sub_self, powMulCount_zero, hp2, hc2]
      omega
  · rcases le_or_gt b2 4 with hb4 | hb5
    · have hclog : 2 ≤ Nat.clog 2 b2 :=
        (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ 1 < b2)
      rcases eq_or_lt_of_le (Nat.zero_le b1) with rfl | hb1_pos
      · have hp := h_le4 (by omega : b2 ≤ 7)
        simp only [Nat.sub_zero, powMulCount_zero]
        omega
      · rcases eq_or_lt_of_le hb with rfl | hb_lt
        · have hp := h_le4 (by omega : b1 ≤ 7)
          simp only [Nat.sub_self, powMulCount_zero]
          omega
        · have hp1 := h_le2 (by omega : b1 ≤ 3)
          have hp2 := h_le2 (by omega : b2 - b1 ≤ 3)
          omega
    · rcases le_or_gt b2 8 with hb8 | hb9
      · have hclog : 3 ≤ Nat.clog 2 b2 :=
          (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ 2 < b2)
        rcases eq_or_lt_of_le (Nat.zero_le b1) with rfl | hb1_pos
        · have hp := h_le6 hb2_hi
          simp only [Nat.sub_zero, powMulCount_zero]
          omega
        · rcases eq_or_lt_of_le hb with rfl | hb_lt
          · have hp := h_le6 hb2_hi
            simp only [Nat.sub_self, powMulCount_zero]
            omega
          · have hp1 := h_le4 (by omega : b1 ≤ 7)
            have hp2 := h_le4 (by omega : b2 - b1 ≤ 7)
            omega
      · have hclog : 4 ≤ Nat.clog 2 b2 :=
          (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ 3 < b2)
        rcases le_or_gt b1 7 with hb1_7 | hb1_8
        · have hp1 := h_le4 hb1_7
          have hp2 := h_le6 (by omega : b2 - b1 ≤ 15)
          omega
        · have hp1 := h_le6 (hb.trans hb2_hi)
          have hp2 := h_le4 (by omega : b2 - b1 ≤ 7)
          omega

/-- Worst-case modular-multiplication bound for `powDual`: when `b1 ≤ b2`, `3 ≤ b2`, and
`threshold ≤ 15`, `powDualMulCount b1 b2 threshold ≤ 3 * Nat.clog 2 b2`. -/
theorem powDualMulCount_le_three_mul_clog {b1 b2 threshold : ℕ}
    (hb : b1 ≤ b2) (hb2 : 3 ≤ b2) (hth : threshold ≤ 15) :
    powDualMulCount b1 b2 threshold ≤ 3 * Nat.clog 2 b2 := by
  rw [powDualMulCount_def]
  split_ifs with hle
  · exact powMulCount_fallback_le_three_mul_clog hb (by omega) (hle.trans hth)
  · exact powDualLoopMulCount_le_three_mul_clog_of_three_le hb hb2

/-- Worst-case modular-multiplication bound for `powDual` including `b2 = 2`: when
`b1 ≤ b2`, `2 ≤ b2`, and `2 ≤ threshold ≤ 15`,
`powDualMulCount b1 b2 threshold ≤ 3 * Nat.clog 2 b2`. -/
theorem powDualMulCount_le_three_mul_clog_of_two_le {b1 b2 threshold : ℕ}
    (hb : b1 ≤ b2) (hb2 : 2 ≤ b2) (hth2 : 2 ≤ threshold) (hth15 : threshold ≤ 15) :
    powDualMulCount b1 b2 threshold ≤ 3 * Nat.clog 2 b2 := by
  rcases eq_or_lt_of_le hb2 with h2 | hb3
  · subst h2
    rw [powDualMulCount_of_le b1 hth2]
    exact powMulCount_fallback_le_three_mul_clog hb le_rfl (by decide)
  · exact powDualMulCount_le_three_mul_clog hb hb3 hth15

/-- Worst-case modular-multiplication bound for `powDual` at its default `threshold = 15`:
for `b1 ≤ b2` and `2 ≤ b2`, `powDualMulCount b1 b2 ≤ 3 * Nat.clog 2 b2`. -/
theorem powDualMulCount_default_le_three_mul_clog {b1 b2 : ℕ}
    (hb : b1 ≤ b2) (hb2 : 2 ≤ b2) :
    powDualMulCount b1 b2 ≤ 3 * Nat.clog 2 b2 :=
  powDualMulCount_le_three_mul_clog_of_two_le hb hb2 (by decide) le_rfl

/-- Sharpness witness showing that `powDualLoopMulCount 2 2 = 4 > 3 * Nat.clog 2 2`. -/
theorem powDualLoopMulCount_two_two_gt :
    3 * Nat.clog 2 2 < powDualLoopMulCount 2 2 := by
  have hc : Nat.clog 2 2 = 1 := by decide
  have hp1 : powDualLoopMulCount 2 2 = 1 + powDualLoopMulCount 1 1 := by
    rw [powDualLoopMulCount_of_pos 2 Nat.zero_lt_two]
    simp only [Nat.mod_self, zero_ne_one, ↓reduceIte, Nat.div_self Nat.zero_lt_two, zero_add]
  have hp2 : powDualLoopMulCount 1 1 = 3 := by
    rw [powDualLoopMulCount_of_pos 1 Nat.zero_lt_one]
    simp only [Nat.mod_succ, ↓reduceIte, Nat.div_eq_of_lt Nat.one_lt_two, powDualLoopMulCount_zero]
  omega

end Papers.arxiv_2505_07434
