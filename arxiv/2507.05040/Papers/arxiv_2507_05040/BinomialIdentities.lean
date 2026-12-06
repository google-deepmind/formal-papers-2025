module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel A. Rodríguez, Piergiulio Tempesta,
   "A new discretization of the Euler equation via the finite operator theory", arXiv:2507.05040
   (v1), https://arxiv.org/abs/2507.05040. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Combinatorial and Alternating Binomial Moment Identities

This module formalizes the combinatorial identities from the Appendix of
Rodríguez and Tempesta (`arXiv:2507.05040v1`), together with the binomial inversion
theorem needed to relate lattice function values to Newton-Gregory coefficients.

## Main declarations

- `alternatingBinomialPoly_eq_sub_one_pow`: Newton binomial alternating identity (`\label{bin1}`).
- `alternatingBinomialPoly_zero`: base case at `n = 0` (`\label{bin3}`).
- `alternatingBinomial_eq_kronecker`, `alternatingBinomial_fwd_eq_kronecker`: zeroth alternating
  binomial moments (`\label{bin2}`, `\label{bin4}`).
- `alternatingBinomialLinear_fwd_eq_kronecker`: first alternating binomial moment
  (`\label{bin5}`–`\label{bin7}`).
- `alternatingBinomialSquare_fwd_eq`: second alternating binomial moment
  (`\label{bin8}`–`\label{bin14}`).
- `alternatingBinomialIndicial_eq`: alternating binomial moment of the indicial polynomial,
  eq. (49).
- `binomial_inversion_iff`: mutual binomial inversion for sequences over a commutative ring.

## Source correspondence

- `\label{bin1}`–`\label{bin14}`, eq. (49) in `OCNMP_RT_finale_submitted_21_jan_2024.tex`
  (`arXiv:2507.05040v1`).
-/

public section

namespace Papers.arxiv_2507_05040

section BinomialMoments

variable {R : Type*} [CommRing R]

/-- Newton's alternating binomial polynomial
`\sum_{k=0}^n (-1)^{n-k} \binom{n}{k} a^k = (a - 1)^n`. -/
theorem alternatingBinomialPoly_eq_sub_one_pow (n : ℕ) (a : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (Nat.choose n k : R) * a ^ k =
      (a - 1) ^ n := by
  have h := add_pow a (-1 : R) n
  rw [sub_eq_add_neg, h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Vanishing of the alternating binomial sum for `n > 0`. -/
theorem alternatingBinomial_zero_of_pos {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (Nat.choose n k : R) = 0 := by
  have h := alternatingBinomialPoly_eq_sub_one_pow (R := R) n 1
  simp only [one_pow, mul_one, sub_self, zero_pow (Nat.ne_of_gt hn)] at h
  exact h

/-- Base value of Newton's alternating binomial polynomial at `n = 0`. -/
theorem alternatingBinomialPoly_zero (a : R) :
    ∑ k ∈ Finset.range 1, (-1 : R) ^ (0 - k) * (Nat.choose 0 k : R) * a ^ k = 1 := by
  simp

/-- Zeroth alternating binomial moment with backward sign `(-1)^{n-k}`. -/
theorem alternatingBinomial_eq_kronecker (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (Nat.choose n k : R) =
      if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · simp
  · simp [alternatingBinomial_zero_of_pos (R := R) (Nat.succ_pos n)]

/-- Zeroth alternating binomial moment with forward sign `(-1)^k`. -/
theorem alternatingBinomial_fwd_eq_kronecker (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (Nat.choose n k : R) =
      if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · simp
  · have h := add_pow (-1 : R) (1 : R) (n + 1)
    simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero n), one_pow, mul_one] at h
    simpa [mul_comm] using h.symm

private lemma choose_mul_natCast (n k : ℕ) :
    (Nat.choose (n + 1) (k + 1) : R) * ((k + 1 : ℕ) : R) =
      ((n + 1 : ℕ) : R) * (Nat.choose n k : R) := by
  rw [← Nat.cast_mul, (Nat.add_one_mul_choose_eq n k).symm, Nat.cast_mul]

/-- First-moment polynomial identity
`\sum_{k=0}^n (-1)^{n-k} \binom{n}{k} k a^k = n a (a-1)^{n-1}` for `1 ≤ n`. -/
theorem alternatingBinomialLinearPoly_eq {n : ℕ} (hn : 1 ≤ n) (a : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (k : R) * a ^ k =
      (n : R) * a * (a - 1) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (-1 : R) ^ (m - k) * (Nat.choose (m + 1) (k + 1) : R) * ((k + 1 : ℕ) : R) * a ^ (k + 1) =
        ((m + 1 : ℕ) : R) * a *
          ((-1 : R) ^ (m - k) * (Nat.choose m k : R) * a ^ k) := by
    intro k _
    calc
      (-1 : R) ^ (m - k) * (Nat.choose (m + 1) (k + 1) : R) * ((k + 1 : ℕ) : R) * a ^ (k + 1)
          = (-1 : R) ^ (m - k) * ((Nat.choose (m + 1) (k + 1) : R) * ((k + 1 : ℕ) : R)) *
              a ^ (k + 1) := by ring
      _ = (-1 : R) ^ (m - k) * (((m + 1 : ℕ) : R) * (Nat.choose m k : R)) *
            (a * a ^ k) := by rw [choose_mul_natCast, pow_succ']
      _ = ((m + 1 : ℕ) : R) * a *
            ((-1 : R) ^ (m - k) * (Nat.choose m k : R) * a ^ k) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, alternatingBinomialPoly_eq_sub_one_pow]

/-- Vanishing of the first alternating binomial moment for `n > 1`. -/
theorem alternatingBinomialLinear_zero_of_one_lt {n : ℕ} (hn : 1 < n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (k : R) = 0 := by
  have h := alternatingBinomialLinearPoly_eq (R := R) (Nat.le_of_lt hn) 1
  have hm : n - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hn
  simp only [one_pow, mul_one, sub_self, zero_pow hm, mul_zero] at h
  exact h

/-- First alternating binomial moment `\sum_{k=0}^n (-1)^k \binom{n}{k} k = -\delta_{n,1}`. -/
theorem alternatingBinomialLinear_fwd_eq_kronecker (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (Nat.choose n k : R) * (k : R) =
      if n = 1 then -1 else 0 := by
  rcases n with _ | _ | m
  · simp
  · simp [Finset.sum_range_succ]
  · have h := alternatingBinomialLinear_zero_of_one_lt (R := R) (n := m + 2) (by omega)
    have hsign : ∀ k ∈ Finset.range (m + 3),
        (-1 : R) ^ (m + 2 - k) * (Nat.choose (m + 2) k : R) * (k : R) =
          (-1 : R) ^ (m + 2) * ((-1 : R) ^ k * (Nat.choose (m + 2) k : R) * (k : R)) := by
      intro k hk
      have hk_le : k ≤ m + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc
        (-1 : R) ^ (m + 2 - k) * (Nat.choose (m + 2) k : R) * (k : R)
            = (-1 : R) ^ (m + 2 - k) * ((-1 : R) ^ k * (-1 : R) ^ k) *
                (Nat.choose (m + 2) k : R) * (k : R) := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
        _ = ((-1 : R) ^ (m + 2 - k) * (-1 : R) ^ k) *
              ((-1 : R) ^ k * (Nat.choose (m + 2) k : R) * (k : R)) := by ring
        _ = (-1 : R) ^ (m + 2) * ((-1 : R) ^ k * (Nat.choose (m + 2) k : R) * (k : R)) := by
              rw [← pow_add, Nat.sub_add_cancel hk_le]
    rw [Finset.sum_congr rfl hsign, ← Finset.mul_sum] at h
    have hunit : (-1 : R) ^ (m + 2) * ((-1 : R) ^ (m + 2) *
        ∑ k ∈ Finset.range (m + 3), (-1 : R) ^ k * (Nat.choose (m + 2) k : R) * (k : R)) = 0 := by
      rw [h, mul_zero]
    have hsq : (-1 : R) ^ (m + 2) * (-1 : R) ^ (m + 2) = (1 : R) := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [← mul_assoc, hsq, one_mul] at hunit
    simpa using hunit

/-- Second falling-moment polynomial identity
`\sum_{k=0}^n (-1)^{n-k} \binom{n}{k} k (k-1) a^{k-2} = n (n-1) (a-1)^{n-2}` for `2 ≤ n`. -/
theorem alternatingBinomialFallingTwoPoly_eq {n : ℕ} (hn : 2 ≤ n) (a : R) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (k : R) * ((k : R) - 1) * a ^ (k - 2) =
      (n : R) * ((n : R) - 1) * (a - 1) ^ (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (-1 : R) ^ (m - k) * (Nat.choose (m + 2) (k + 2) : R) *
        ((k + 2 : ℕ) : R) * (((k + 2 : ℕ) : R) - 1) * a ^ k =
      ((m + 2 : ℕ) : R) * (((m + 2 : ℕ) : R) - 1) *
        ((-1 : R) ^ (m - k) * (Nat.choose m k : R) * a ^ k) := by
    intro k _
    have hc1 : (Nat.choose (m + 2) (k + 2) : R) * ((k + 2 : ℕ) : R) =
        ((m + 2 : ℕ) : R) * (Nat.choose (m + 1) (k + 1) : R) := choose_mul_natCast (m + 1) (k + 1)
    have hc2 : (Nat.choose (m + 1) (k + 1) : R) * ((k + 1 : ℕ) : R) =
        ((m + 1 : ℕ) : R) * (Nat.choose m k : R) := choose_mul_natCast m k
    have hk1 : (((k + 2 : ℕ) : R) - 1) = ((k + 1 : ℕ) : R) := by push_cast; ring
    have hm1 : (((m + 2 : ℕ) : R) - 1) = ((m + 1 : ℕ) : R) := by push_cast; ring
    rw [hk1, hm1]
    calc
      (-1 : R) ^ (m - k) * (Nat.choose (m + 2) (k + 2) : R) *
          ((k + 2 : ℕ) : R) * ((k + 1 : ℕ) : R) * a ^ k
          = (-1 : R) ^ (m - k) *
              (((Nat.choose (m + 2) (k + 2) : R) * ((k + 2 : ℕ) : R)) * ((k + 1 : ℕ) : R)) *
              a ^ k := by ring
      _ = (-1 : R) ^ (m - k) *
            (((m + 2 : ℕ) : R) * ((Nat.choose (m + 1) (k + 1) : R) * ((k + 1 : ℕ) : R))) *
            a ^ k := by rw [hc1]; ring
      _ = (-1 : R) ^ (m - k) *
            (((m + 2 : ℕ) : R) * (((m + 1 : ℕ) : R) * (Nat.choose m k : R))) *
            a ^ k := by rw [hc2]
      _ = ((m + 2 : ℕ) : R) * ((m + 1 : ℕ) : R) *
            ((-1 : R) ^ (m - k) * (Nat.choose m k : R) * a ^ k) := by ring
  have hsum :
      ∑ x ∈ Finset.range (m + 1),
          (-1 : R) ^ (m - x) * (Nat.choose (m + 2) (x + 2) : R) *
            ((x + 2 : ℕ) : R) * (((x + 2 : ℕ) : R) - 1) * a ^ x =
        ((m + 2 : ℕ) : R) * (((m + 2 : ℕ) : R) - 1) * (a - 1) ^ m := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, alternatingBinomialPoly_eq_sub_one_pow]
  simpa [Nat.add_assoc] using hsum

/-- Difference between second and first alternating binomial moment polynomials for `2 ≤ n`. -/
theorem alternatingBinomialSquareDiffPoly_eq {n : ℕ} (hn : 2 ≤ n) (a : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (k : R) ^ 2 * a ^ k -
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (k : R) * a ^ k =
      (n : R) * ((n : R) - 1) * a ^ 2 * (a - 1) ^ (n - 2) := by
  have h := alternatingBinomialFallingTwoPoly_eq (R := R) hn a
  have hmul := congrArg (· * a ^ 2) h
  rw [Finset.sum_mul] at hmul
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          ((-1 : R) ^ (n - k) * (Nat.choose n k : R) * (k : R) ^ 2 * a ^ k -
            (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (k : R) * a ^ k) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (k : R) * ((k : R) - 1) *
            a ^ (k - 2) * a ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | _ | k
    · simp
    · simp
    · have hpow : a ^ (k + 2 - 2) * a ^ 2 = a ^ (k + 2) := by
        rw [Nat.add_sub_cancel, ← pow_add]
      calc
        (-1 : R) ^ (n - (k + 2)) * (Nat.choose n (k + 2) : R) *
              ((k + 2 : ℕ) : R) ^ 2 * a ^ (k + 2) -
            (-1 : R) ^ (n - (k + 2)) * (Nat.choose n (k + 2) : R) *
              ((k + 2 : ℕ) : R) * a ^ (k + 2)
            = (-1 : R) ^ (n - (k + 2)) * (Nat.choose n (k + 2) : R) * ((k + 2 : ℕ) : R) *
                (((k + 2 : ℕ) : R) - 1) * a ^ (k + 2) := by ring
        _ = (-1 : R) ^ (n - (k + 2)) * (Nat.choose n (k + 2) : R) * ((k + 2 : ℕ) : R) *
              (((k + 2 : ℕ) : R) - 1) * (a ^ (k + 2 - 2) * a ^ 2) := by rw [hpow]
        _ = (-1 : R) ^ (n - (k + 2)) * (Nat.choose n (k + 2) : R) * ((k + 2 : ℕ) : R) *
              (((k + 2 : ℕ) : R) - 1) * a ^ (k + 2 - 2) * a ^ 2 := by ring
  rw [← Finset.sum_sub_distrib, hsum, hmul]
  ring

/-- Second-moment polynomial identity
`\sum_{k=0}^n (-1)^{n-k} \binom{n}{k} k^2 a^k = n a (n a - 1) (a - 1)^{n-2}` for `2 ≤ n`. -/
theorem alternatingBinomialSquarePoly_eq {n : ℕ} (hn : 2 ≤ n) (a : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (k : R) ^ 2 * a ^ k =
      (n : R) * a * ((n : R) * a - 1) * (a - 1) ^ (n - 2) := by
  have hdiff := alternatingBinomialSquareDiffPoly_eq (R := R) hn a
  have hlin := alternatingBinomialLinearPoly_eq (R := R) (le_trans (by decide : 1 ≤ 2) hn) a
  have hsub : n - 1 = (n - 2) + 1 := by omega
  calc
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (k : R) ^ 2 * a ^ k
        = (∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (k : R) ^ 2 * a ^ k -
           ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (k : R) * a ^ k) +
          ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (k : R) * a ^ k := by ring
    _ = (n : R) * ((n : R) - 1) * a ^ 2 * (a - 1) ^ (n - 2) +
          (n : R) * a * (a - 1) ^ (n - 1) := by rw [hdiff, hlin]
    _ = (n : R) * ((n : R) - 1) * a ^ 2 * (a - 1) ^ (n - 2) +
          (n : R) * a * ((a - 1) ^ (n - 2) * (a - 1)) := by
            rw [hsub, pow_succ (a - 1) (n - 2)]
    _ = (n : R) * a * ((n : R) * a - 1) * (a - 1) ^ (n - 2) := by ring

/-- Vanishing of the second alternating binomial moment for `n > 2`. -/
theorem alternatingBinomialSquare_zero_of_two_lt {n : ℕ} (hn : 2 < n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (k : R) ^ 2 = 0 := by
  have h := alternatingBinomialSquarePoly_eq (R := R) (Nat.le_of_lt hn) 1
  have hm : n - 2 ≠ 0 := Nat.sub_ne_zero_of_lt hn
  simp only [one_pow, mul_one, sub_self, zero_pow hm, mul_zero] at h
  exact h

/-- Second alternating binomial moment
`\sum_{k=0}^n (-1)^k \binom{n}{k} k^2 = 2\delta_{n,2} - \delta_{n,1}`. -/
theorem alternatingBinomialSquare_fwd_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (Nat.choose n k : R) * (k : R) ^ 2 =
      (if n = 2 then 2 else 0) - (if n = 1 then 1 else 0) := by
  rcases n with _ | _ | _ | m
  · simp
  · simp [Finset.sum_range_succ]
  · simp [Finset.sum_range_succ]; ring
  · have h := alternatingBinomialSquare_zero_of_two_lt (R := R) (n := m + 3) (by omega)
    have hsign : ∀ k ∈ Finset.range (m + 4),
        (-1 : R) ^ (m + 3 - k) * (Nat.choose (m + 3) k : R) * (k : R) ^ 2 =
          (-1 : R) ^ (m + 3) * ((-1 : R) ^ k * (Nat.choose (m + 3) k : R) * (k : R) ^ 2) := by
      intro k hk
      have hk_le : k ≤ m + 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc
        (-1 : R) ^ (m + 3 - k) * (Nat.choose (m + 3) k : R) * (k : R) ^ 2
            = ((-1 : R) ^ (m + 3 - k) * (-1 : R) ^ k) *
                ((-1 : R) ^ k * (Nat.choose (m + 3) k : R) * (k : R) ^ 2) := by
              have h2 : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
                rw [← pow_add, ← two_mul, pow_mul]; norm_num
              calc
                (-1 : R) ^ (m + 3 - k) * (Nat.choose (m + 3) k : R) * (k : R) ^ 2
                    = (-1 : R) ^ (m + 3 - k) * ((-1 : R) ^ k * (-1 : R) ^ k) *
                        (Nat.choose (m + 3) k : R) * (k : R) ^ 2 := by rw [h2, mul_one]
                _ = ((-1 : R) ^ (m + 3 - k) * (-1 : R) ^ k) *
                      ((-1 : R) ^ k * (Nat.choose (m + 3) k : R) * (k : R) ^ 2) := by ring
        _ = (-1 : R) ^ (m + 3) *
              ((-1 : R) ^ k * (Nat.choose (m + 3) k : R) * (k : R) ^ 2) := by
              rw [← pow_add, Nat.sub_add_cancel hk_le]
    rw [Finset.sum_congr rfl hsign, ← Finset.mul_sum] at h
    have hunit : (-1 : R) ^ (m + 3) * ((-1 : R) ^ (m + 3) *
        ∑ k ∈ Finset.range (m + 4),
          (-1 : R) ^ k * (Nat.choose (m + 3) k : R) * (k : R) ^ 2) = 0 := by
      rw [h, mul_zero]
    have hsq : (-1 : R) ^ (m + 3) * (-1 : R) ^ (m + 3) = (1 : R) := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [← mul_assoc, hsq, one_mul] at hunit
    simpa using hunit

/-- Alternating binomial moment of the Euler indicial polynomial `\Lambda_k = k(k-1) + a k + b`:
`\sum_{k=0}^n (-1)^k \binom{n}{k} \Lambda_k = 2 \delta_{n,2} - a \delta_{n,1} + b \delta_{n,0}`. -/
theorem alternatingBinomialIndicial_eq (n : ℕ) (a b : R) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * (Nat.choose n k : R) * ((k : R) * ((k : R) - 1) + a * (k : R) + b) =
      (if n = 2 then 2 else 0) - (if n = 1 then a else 0) + (if n = 0 then b else 0) := by
  have hdecom : ∀ k ∈ Finset.range (n + 1),
      (-1 : R) ^ k * (Nat.choose n k : R) * ((k : R) * ((k : R) - 1) + a * (k : R) + b) =
        (-1 : R) ^ k * (Nat.choose n k : R) * (k : R) ^ 2 +
          (a - 1) * ((-1 : R) ^ k * (Nat.choose n k : R) * (k : R)) +
          b * ((-1 : R) ^ k * (Nat.choose n k : R)) := by
    intro k _
    ring
  rw [Finset.sum_congr rfl hdecom, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, alternatingBinomialSquare_fwd_eq,
    alternatingBinomialLinear_fwd_eq_kronecker, alternatingBinomial_fwd_eq_kronecker]
  rcases n with _ | _ | _ | m <;> simp
  ring

end BinomialMoments

section BinomialInversion

variable {R : Type*} [CommRing R]

private lemma orthogonal_binomial_row (n j : ℕ) (hjn : j ≤ n) :
    ∑ k ∈ Finset.Icc j n,
      (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (Nat.choose k j : R) =
      if n = j then 1 else 0 := by
  have hchoose : ∀ k ∈ Finset.Icc j n,
      (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (Nat.choose k j : R) =
        (Nat.choose n j : R) *
          ((-1 : R) ^ ((n - j) - (k - j)) * (Nat.choose (n - j) (k - j) : R)) := by
    intro k hk
    have hjk : j ≤ k := (Finset.mem_Icc.mp hk).1
    have hsub : n - k = (n - j) - (k - j) := by omega
    have hc : (Nat.choose n k : R) * (Nat.choose k j : R) =
        (Nat.choose n j : R) * (Nat.choose (n - j) (k - j) : R) := by
      rw [← Nat.cast_mul, Nat.choose_mul (n := n) hjk, Nat.cast_mul]
    calc
      (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (Nat.choose k j : R)
          = (-1 : R) ^ (n - k) * ((Nat.choose n k : R) * (Nat.choose k j : R)) := by ring
      _ = (-1 : R) ^ ((n - j) - (k - j)) *
            ((Nat.choose n j : R) * (Nat.choose (n - j) (k - j) : R)) := by rw [hsub, hc]
      _ = (Nat.choose n j : R) *
            ((-1 : R) ^ ((n - j) - (k - j)) * (Nat.choose (n - j) (k - j) : R)) := by ring
  rw [Finset.sum_congr rfl hchoose, ← Finset.mul_sum]
  have hreindex :
      ∑ k ∈ Finset.Icc j n, (-1 : R) ^ ((n - j) - (k - j)) * (Nat.choose (n - j) (k - j) : R) =
        ∑ m ∈ Finset.range (n - j + 1), (-1 : R) ^ ((n - j) - m) * (Nat.choose (n - j) m : R) := by
    refine Finset.sum_nbij (fun k ↦ k - j) ?_ ?_ ?_ ?_
    · intro k hk
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 : j ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
      have h2 : j ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
      dsimp only at h
      omega
    · intro m hm
      have hm' : m ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      refine ⟨m + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only
      omega
    · intro k _
      rfl
  rw [hreindex, alternatingBinomial_eq_kronecker]
  by_cases hnj : n = j
  · subst hnj
    simp
  · have hne : n - j ≠ 0 := by omega
    simp [hnj, hne]

/-- Forward direction of binomial inversion: if `u n = \sum_{k=0}^n \binom{n}{k} w k`, then
`w n = \sum_{j=0}^n (-1)^{n-j} \binom{n}{j} u j`. -/
theorem binomial_inversion_left {u w : ℕ → R}
    (hu : ∀ n, u n = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * w k) (n : ℕ) :
    w n = ∑ j ∈ Finset.range (n + 1), (-1 : R) ^ (n - j) * (Nat.choose n j : R) * u j := by
  have hsub : ∀ k ∈ Finset.range (n + 1),
      (-1 : R) ^ (n - k) * (Nat.choose n k : R) * u k =
        ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (Nat.choose k j : R) * w j := by
    intro k _
    rw [hu k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl hsub]
  have hswap :
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (Nat.choose k j : R) * w j =
      ∑ j ∈ Finset.range (n + 1),
        (∑ k ∈ Finset.Icc j n,
          (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (Nat.choose k j : R)) * w j := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      exact ⟨by omega, ⟨by omega, by omega⟩⟩
    · intro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ h
      cases h
      rfl
    · intro ⟨j, k⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
      refine ⟨⟨k, j⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro ⟨k, j⟩ _
      rfl
  rw [hswap]
  have hdiag : ∀ j ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.Icc j n,
        (-1 : R) ^ (n - k) * (Nat.choose n k : R) * (Nat.choose k j : R)) * w j =
        if j = n then w n else 0 := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [orthogonal_binomial_row n j hjn]
    by_cases hjn_eq : j = n
    · subst hjn_eq
      simp
    · have hnj : n ≠ j := Ne.symm hjn_eq
      simp [hjn_eq, hnj]
  rw [Finset.sum_congr rfl hdiag]
  simp

/-- Reverse direction of binomial inversion: if
`w k = \sum_{j=0}^k (-1)^{k-j} \binom{k}{j} u j`, then
`u n = \sum_{k=0}^n \binom{n}{k} w k`. -/
theorem binomial_inversion_right {u w : ℕ → R}
    (hw : ∀ k, w k = ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ (k - j) * (Nat.choose k j : R) * u j)
    (n : ℕ) :
    u n = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * w k := by
  have hw' : ∀ k, (-1 : R) ^ k * w k =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : R) * ((-1 : R) ^ j * u j) := by
    intro k
    rw [hw k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsq : (-1 : R) ^ k * (-1 : R) ^ (k - j) = (-1 : R) ^ j := by
      calc
        (-1 : R) ^ k * (-1 : R) ^ (k - j)
            = (-1 : R) ^ ((k - j) + j) * (-1 : R) ^ (k - j) := by rw [Nat.sub_add_cancel hjk]
        _ = ((-1 : R) ^ (k - j) * (-1 : R) ^ (k - j)) * (-1 : R) ^ j := by rw [pow_add]; ring
        _ = 1 * (-1 : R) ^ j := by
              have h2' : (-1 : R) ^ (k - j) * (-1 : R) ^ (k - j) = 1 := by
                rw [← pow_add, ← two_mul, pow_mul]; norm_num
              rw [h2']
        _ = (-1 : R) ^ j := one_mul _
    calc
      (-1 : R) ^ k * ((-1 : R) ^ (k - j) * (Nat.choose k j : R) * u j)
          = ((-1 : R) ^ k * (-1 : R) ^ (k - j)) * (Nat.choose k j : R) * u j := by ring
      _ = (-1 : R) ^ j * (Nat.choose k j : R) * u j := by rw [hsq]
      _ = (Nat.choose k j : R) * ((-1 : R) ^ j * u j) := by ring
  have hinv := binomial_inversion_left
    (u := fun m ↦ (-1 : R) ^ m * w m) (w := fun m ↦ (-1 : R) ^ m * u m) hw' n
  have hsqn : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    u n = (-1 : R) ^ n * ((-1 : R) ^ n * u n) := by rw [← mul_assoc, hsqn, one_mul]
    _ = (-1 : R) ^ n *
          ∑ j ∈ Finset.range (n + 1),
            (-1 : R) ^ (n - j) * (Nat.choose n j : R) * ((-1 : R) ^ j * w j) :=
          congrArg ((-1 : R) ^ n * ·) hinv
    _ = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * w k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsign : (-1 : R) ^ n * ((-1 : R) ^ (n - k) * (-1 : R) ^ k) = 1 := by
            rw [← pow_add, Nat.sub_add_cancel hkn, ← pow_add, ← two_mul, pow_mul]
            norm_num
          calc
            (-1 : R) ^ n * ((-1 : R) ^ (n - k) * (Nat.choose n k : R) * ((-1 : R) ^ k * w k))
                = ((-1 : R) ^ n * ((-1 : R) ^ (n - k) * (-1 : R) ^ k)) *
                    (Nat.choose n k : R) * w k := by ring
            _ = 1 * (Nat.choose n k : R) * w k := by rw [hsign]
            _ = (Nat.choose n k : R) * w k := by rw [one_mul]

/-- Mutual equivalence of binomial inversion between two sequences over a commutative ring. -/
theorem binomial_inversion_iff (u w : ℕ → R) :
    (∀ n, u n = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * w k) ↔
      (∀ k, w k = ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ (k - j) * (Nat.choose k j : R) * u j) :=
  ⟨fun h ↦ binomial_inversion_left h, fun h ↦ binomial_inversion_right h⟩

end BinomialInversion

end Papers.arxiv_2507_05040
