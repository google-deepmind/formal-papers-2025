module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bart Jacobs, "Discrete Boltzmann distributions via multisets and their coefficients",
arXiv:2507.05719 (2025), https://arxiv.org/abs/2507.05719. Original paper copyright (c) 2025
Bart Jacobs, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Multichoose Coefficients and Summation Identities

Factorial, positivity, absorption, symmetry, and weighted summation identities for the canonical
Mathlib multichoose coefficient `Nat.multichoose m j`, giving the number of multisets of size `j`
drawn from an `m`-element set.

## Main declarations

- `Papers.arxiv_2507_05719.multichoose_eq_factorial_div`: factorial formula
  `Nat.multichoose m j = (m + j - 1)! / ((m - 1)! * j!)` for `1 ≤ m`.
- `Papers.arxiv_2507_05719.multichoose_pos`: strict positivity `0 < Nat.multichoose m j` for
  `1 ≤ m`.
- `Papers.arxiv_2507_05719.mul_multichoose_comm`: symmetry identity
  `n * Nat.multichoose m n = m * Nat.multichoose n m`.
- `Papers.arxiv_2507_05719.multichoose_succ_mul`: absorption identity
  `Nat.multichoose n (j + 1) * (j + 1) = n * Nat.multichoose (n + 1) j`.
- `Papers.arxiv_2507_05719.sum_range_multichoose_eq`: unweighted multichoose sum
  `∑ j ∈ Finset.range m, Nat.multichoose n j = Nat.multichoose m n` for `1 ≤ n` and `1 ≤ m`.
- `Papers.arxiv_2507_05719.sum_range_multichoose_mul`: linear-weighted multichoose sum
  `∑ j ∈ Finset.range m, Nat.multichoose n j * j = n * Nat.multichoose (m - 1) (n + 1)`
  for `1 ≤ n` and `2 ≤ m`.
- `Papers.arxiv_2507_05719.sum_range_multichoose_mul_sq`: quadratic-weighted multichoose sum
  `∑ j ∈ Finset.range m, Nat.multichoose n j * j ^ 2` for `1 ≤ n` and `3 ≤ m`.
- `Papers.arxiv_2507_05719.sum_range_multichoose_mul_sq_of_two_le`: extension of the
  quadratic-weighted multichoose sum to `1 ≤ n` and `2 ≤ m`.

## Source correspondence

Formalizes Section 2 of Bart Jacobs, *"Discrete Boltzmann distributions
via multisets and their coefficients"*, `arXiv:2507.05719` (`boltzmann-coefficients.tex`):

- Factorial representation of multichoose coefficients in `\label{MultiChooseSec}`:
  `Papers.arxiv_2507_05719.multichoose_eq_factorial_div`.
- `\label{ChooseSumLem}` item `\label{ChooseSumLemZero}`:
  `Papers.arxiv_2507_05719.sum_range_multichoose_eq`.
- `\label{ChooseSumLem}` item `\label{ChooseSumLemOne}`:
  `Papers.arxiv_2507_05719.sum_range_multichoose_mul`.
- `\label{ChooseSumLem}` item `\label{ChooseSumLemTwo}`:
  `Papers.arxiv_2507_05719.sum_range_multichoose_mul_sq` (with boundary extension to `m = 2` in
  `Papers.arxiv_2507_05719.sum_range_multichoose_mul_sq_of_two_le`).

## Formalization Notes

In the opening display of `\label{MultiChooseSec}`, the binomial denominator is printed as
`(n - i)! \cdot i` instead of `(n - i)! \cdot i!`; the multichoose factorial formula
`(m + j - 1)! / ((m - 1)! * j!)` and all three summation identities in `\label{ChooseSumLem}` are
exact as stated (and the third identity also holds at `m = 2` under natural-number subtraction
since `Nat.multichoose 0 (n + 2) = 0`).
-/

public section

namespace Papers.arxiv_2507_05719

open Nat

/-- Factorial formula for the multichoose coefficient: for `1 ≤ m` and any `j : ℕ`,
`Nat.multichoose m j = (m + j - 1)! / ((m - 1)! * j!)`. -/
theorem multichoose_eq_factorial_div {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    Nat.multichoose m j = (m + j - 1)! / ((m - 1)! * j !) := by
  rw [Nat.multichoose_eq]
  have hle : j ≤ m + j - 1 := by omega
  rw [Nat.choose_eq_factorial_div_factorial hle, Nat.mul_comm]
  have hsub : m + j - 1 - j = m - 1 := by omega
  rw [hsub]

/-- Strict positivity of the multichoose coefficient: for `1 ≤ m` and any `j : ℕ`,
`0 < Nat.multichoose m j`. -/
theorem multichoose_pos {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : 0 < Nat.multichoose m j := by
  rw [Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

/-- Symmetry identity for multichoose coefficients: for all `m n : ℕ`,
`n * Nat.multichoose m n = m * Nat.multichoose n m`. -/
theorem mul_multichoose_comm (m n : ℕ) : n * Nat.multichoose m n = m * Nat.multichoose n m := by
  cases m with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp
  | succ m =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.multichoose_eq, Nat.multichoose_eq]
      have h1 : (m + 1 + (n + 1) - 1).choose (n + 1) * (n + 1) =
          (m + 1 + (n + 1) - 1).choose n * (m + 1) := by
        have h := Nat.choose_succ_right_eq (m + 1 + (n + 1) - 1) n
        have hsub : m + 1 + (n + 1) - 1 - n = m + 1 := by omega
        rwa [hsub] at h
      have h2 : (m + 1 + (n + 1) - 1).choose n = (n + 1 + (m + 1) - 1).choose (m + 1) := by
        have heq : m + 1 + (n + 1) - 1 = n + (m + 1) := by omega
        have heq' : n + 1 + (m + 1) - 1 = n + (m + 1) := by omega
        rw [heq, heq']
        exact Nat.choose_symm_add
      rw [Nat.mul_comm (n + 1), h1, h2, Nat.mul_comm]

/-- Absorption identity for multichoose coefficients: for all `n j : ℕ`,
`Nat.multichoose n (j + 1) * (j + 1) = n * Nat.multichoose (n + 1) j`. -/
theorem multichoose_succ_mul (n j : ℕ) :
    Nat.multichoose n (j + 1) * (j + 1) = n * Nat.multichoose (n + 1) j := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.multichoose_eq, Nat.multichoose_eq]
    have h1 : n + 1 + (j + 1) - 1 = n + j + 1 := by omega
    have h2 : n + 1 + 1 + j - 1 = n + j + 1 := by omega
    rw [h1, h2, Nat.choose_succ_right_eq]
    have hsub : n + j + 1 - j = n + 1 := by omega
    rw [hsub, Nat.mul_comm]

/-- Unweighted multichoose summation identity: for `1 ≤ n` and `1 ≤ m`,
`∑ j ∈ Finset.range m, Nat.multichoose n j = Nat.multichoose m n`. -/
theorem sum_range_multichoose_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range m, Nat.multichoose n j = Nat.multichoose m n := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
  have h1 : m' + 1 + n - 1 = m' + n := by omega
  rw [h1]

/-- Linear-weighted multichoose summation identity: for `1 ≤ n` and `2 ≤ m`,
`∑ j ∈ Finset.range m, Nat.multichoose n j * j = n * Nat.multichoose (m - 1) (n + 1)`. -/
theorem sum_range_multichoose_mul {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range m, Nat.multichoose n j * j = n * Nat.multichoose (m - 1) (n + 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show m' + 2 = (m' + 1) + 1 by omega, Finset.sum_range_succ']
  simp only [Nat.mul_zero, Nat.add_zero]
  have hterm : ∀ j, Nat.multichoose n (j + 1) * (j + 1) = n * Nat.multichoose (n + 1) j :=
    fun j ↦ multichoose_succ_mul n j
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_range_multichoose_eq (by omega) (by omega)]
  have hsub : m' + 1 + 1 - 1 = m' + 1 := by omega
  rw [hsub]

/-- Quadratic-weighted multichoose summation identity for `1 ≤ n` and `2 ≤ m`:
`∑ j ∈ Finset.range m, Nat.multichoose n j * j ^ 2` equals
`n * (n + 1) * Nat.multichoose (m - 2) (n + 2) + n * Nat.multichoose (m - 1) (n + 1)`. -/
theorem sum_range_multichoose_mul_sq_of_two_le {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range m, Nat.multichoose n j * j ^ 2 =
      n * (n + 1) * Nat.multichoose (m - 2) (n + 2) + n * Nat.multichoose (m - 1) (n + 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show m' + 2 = (m' + 1) + 1 by omega, Finset.sum_range_succ']
  simp only [Nat.zero_pow (Nat.succ_pos 1), Nat.mul_zero, Nat.add_zero]
  have hstep : ∀ j, Nat.multichoose n (j + 1) * (j + 1) ^ 2 =
      n * (Nat.multichoose (n + 1) j * j) + n * Nat.multichoose (n + 1) j := by
    intro j
    calc
      Nat.multichoose n (j + 1) * (j + 1) ^ 2
        = Nat.multichoose n (j + 1) * (j + 1) * (j + 1) := by rw [sq, Nat.mul_assoc]
      _ = n * Nat.multichoose (n + 1) j * (j + 1) := by rw [multichoose_succ_mul]
      _ = n * (Nat.multichoose (n + 1) j * j) + n * Nat.multichoose (n + 1) j := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_range_multichoose_eq (by omega) (by omega)]
  have hsub1 : m' + 1 + 1 - 1 = m' + 1 := by omega
  have hsub2 : m' + 1 + 1 - 2 = m' := by omega
  rw [hsub1, hsub2]
  cases m' with
  | zero =>
    simp
  | succ k =>
    rw [sum_range_multichoose_mul (by omega) (by omega)]
    have hsub3 : k + 1 + 1 - 1 = k + 1 := by omega
    rw [hsub3, ← Nat.mul_assoc]

/-- Quadratic-weighted multichoose summation identity for `1 ≤ n` and `3 ≤ m`:
`∑ j ∈ Finset.range m, Nat.multichoose n j * j ^ 2` equals
`n * (n + 1) * Nat.multichoose (m - 2) (n + 2) + n * Nat.multichoose (m - 1) (n + 1)`. -/
theorem sum_range_multichoose_mul_sq {n m : ℕ} (hn : 1 ≤ n) (hm : 3 ≤ m) :
    ∑ j ∈ Finset.range m, Nat.multichoose n j * j ^ 2 =
      n * (n + 1) * Nat.multichoose (m - 2) (n + 2) + n * Nat.multichoose (m - 1) (n + 1) :=
  sum_range_multichoose_mul_sq_of_two_le hn (by omega)

end Papers.arxiv_2507_05719
