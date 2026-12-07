module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Florian Fürnsinn, Daniel
   Vargas-Montoya, Wadim Zudilin, "Galois Groups of Apéry-like Series Modulo Primes",
   arXiv:2510.23298, https://arxiv.org/abs/2510.23298, DOI:
   https://doi.org/10.1017/S0004972725100932. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23298.Sequences

import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Creative-Telescoping Recurrences for Franel, Apéry, Domb, and Almkvist–Zudilin Numbers

This module proves under standard Lean axioms the exact integer three-term recurrence relations
satisfied by the Franel numbers (`franelCoeff_recurrence`), Apéry numbers
(`aperyCoeff_recurrence`), alternating Domb numbers (`dombCoeff_recurrence`), and
Almkvist–Zudilin numbers (`azCoeff_recurrence`) via explicit creative-telescoping certificates
(`arXiv:2510.23298`).

## Main declarations

* `franelCoeff_recurrence`: `(n + 1)^2 b_{n+1} - (7n^2 + 7n + 2) b_n - 8n^2 b_{n-1} = 0` for
  `1 ≤ n`.
* `aperyCoeff_recurrence`: `(n + 1)^3 α_{n+1} - (2n + 1)(17n^2 + 17n + 5) α_n + n^3 α_{n-1} = 0`
  for `1 ≤ n`.
* `dombCoeff_recurrence`: `(n + 1)^3 δ_{n+1} + 2(2n + 1)(5n^2 + 5n + 2) δ_n + 64n^3 δ_{n-1} = 0`
  for `1 ≤ n`.
* `azCoeff_recurrence`: `(n + 1)^3 ξ_{n+1} + (2n + 1)(7n^2 + 7n + 3) ξ_n + 81n^3 ξ_{n-1} = 0`
  for `1 ≤ n`.

## Source correspondence

`apery.tex`:
* Introduction (L259): order-2, degree-3 difference equations satisfied by `α_n`, `δ_n`, and
  `ξ_n` (`aperyCoeff_recurrence`, `dombCoeff_recurrence`, `azCoeff_recurrence`).
* Section 2, Equation (1) (L339–341): recurrence equivalent to the second-order linear
  differential equation for the Franel generating series (`franelCoeff_recurrence`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_23298

section Recurrences

private theorem neg_one_pow_of_odd {R : Type*} [Ring R] {n : ℕ} (hn : n % 2 = 1) :
    (-1 : R) ^ n = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]

private theorem iteT {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_iff.mpr fun hc ↦ absurd h hc

private theorem iteF {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := ite_eq_right_iff.mpr fun hc ↦ absurd hc h

private theorem sum_range_eq_of_zero {n m : ℕ} (hm : m ≤ n + 1) (f : ℕ → ℤ)
    (hf : ∀ k, m < k → f k = 0) :
    ∑ k ∈ Finset.range (m + 1), f k = ∑ k ∈ Finset.range (n + 2), f k :=
  Finset.sum_subset (Finset.range_mono (by omega)) fun k _ h ↦
    hf k (not_lt.mp (Finset.mem_range.not.mp h))

private theorem choose_succ_right_rat (a b : ℕ) (hb : b ≤ a) :
    ((a.choose (b + 1) : ℕ) : ℚ) = (a.choose b : ℚ) * ((a : ℚ) - b) / ((b : ℚ) + 1) := by
  have h := congrArg (fun x : ℕ ↦ (x : ℚ)) (Nat.choose_succ_right_eq a b)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hb] at h
  have hb1 : (b : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hb1]; linarith

private theorem choose_succ_left_rat (a b : ℕ) (hb : b ≤ a) :
    (((a + 1).choose b : ℕ) : ℚ) = (a.choose b : ℚ) * ((a : ℚ) + 1) / ((a : ℚ) + 1 - b) := by
  have h := congrArg (fun x : ℕ ↦ (x : ℚ)) (Nat.choose_mul_succ_eq a b)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : b ≤ a + 1)] at h
  have : (b : ℚ) ≤ a := Nat.cast_le.mpr hb
  field_simp [show (a : ℚ) + 1 - b ≠ 0 by linarith]; linarith

private theorem choose_pred_left_rat (a b : ℕ) (ha : 1 ≤ a) (hb : b < a) :
    (((a - 1).choose b : ℕ) : ℚ) = (a.choose b : ℚ) * ((a : ℚ) - b) / (a : ℚ) := by
  have h := choose_succ_left_rat (a - 1) b (by omega)
  rw [Nat.sub_add_cancel ha, Nat.cast_sub ha] at h
  push_cast at h
  have : (b : ℚ) + 1 ≤ a := by exact_mod_cast hb
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hab : (a : ℚ) - 1 + 1 - b ≠ 0 := by linarith
  field_simp [ha0, hab] at h ⊢
  linarith

private theorem choose_succ_add_choose_rat (a b : ℕ) :
    (((a + 1).choose (b + 1) : ℕ) : ℚ) = (a.choose b : ℚ) * ((a : ℚ) + 1) / ((b : ℚ) + 1) := by
  have h := congrArg (fun x : ℕ ↦ (x : ℚ)) (Nat.add_one_mul_choose_eq a b)
  push_cast at h; have hb1 : (b : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hb1]; linarith

private theorem choose_self_pred_rat (a k : ℕ) (hk : 1 ≤ k) (hka : k ≤ a) :
    ((a.choose k : ℕ) : ℚ) = (a.choose (k - 1) : ℚ) * ((a : ℚ) + 1 - k) / (k : ℚ) := by
  have h := choose_succ_right_rat a (k - 1) (by omega)
  rw [Nat.sub_add_cancel hk, Nat.cast_sub hk] at h
  rw [h]; field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]; ring

private theorem choose_succ_from_pred_rat (a k : ℕ) (hk : 1 ≤ k) (hka : k ≤ a) :
    (((a + 1).choose k : ℕ) : ℚ) = (a.choose (k - 1) : ℚ) * ((a : ℚ) + 1) / (k : ℚ) := by
  rw [choose_succ_left_rat a k hka, choose_self_pred_rat a k hk hka]
  have : (k : ℚ) ≤ a := Nat.cast_le.mpr hka
  field_simp [show (a : ℚ) + 1 - k ≠ 0 by linarith, Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]

private theorem choose_pred_from_pred_rat (a k : ℕ) (ha : 1 ≤ a) (hk : 1 ≤ k) (hka : k < a) :
    (((a - 1).choose k : ℕ) : ℚ) =
      (a.choose (k - 1) : ℚ) * ((a : ℚ) - k) * ((a : ℚ) + 1 - k) / ((a : ℚ) * k) := by
  rw [choose_pred_left_rat a k ha hka, choose_self_pred_rat a k hk hka.le]; ring

private theorem centralBinom_succ_rat (k : ℕ) : (((2 * (k + 1)).choose (k + 1) : ℕ) : ℚ) =
    2 * (2 * (k : ℚ) + 1) / ((k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
  have h := congrArg (fun x : ℕ ↦ (x : ℚ)) (Nat.succ_mul_centralBinom_succ k)
  simp only [Nat.centralBinom] at h; push_cast at h
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hk1]; linarith

private theorem centralBinom_from_catalan_rat (m : ℕ) :
    (((2 * m).choose m : ℕ) : ℚ) = ((m : ℚ) + 1) * (catalan m : ℚ) := by
  have h := congrArg (fun x : ℕ ↦ (x : ℚ)) (succ_mul_catalan_eq_centralBinom m)
  simp only [Nat.centralBinom] at h; push_cast at h; linarith

private theorem catalan_succ_rat (m : ℕ) :
    (catalan (m + 1) : ℚ) = 2 * (2 * (m : ℚ) + 1) / ((m : ℚ) + 2) * (catalan m : ℚ) := by
  have h1 := centralBinom_from_catalan_rat (m + 1)
  have h2 := centralBinom_from_catalan_rat m
  have h3 := centralBinom_succ_rat m
  push_cast at h1
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
  rw [h3, h2] at h1; field_simp [hm1] at h1; field_simp [hm2]; linarith

private theorem choose_add_pred_rat (n k : ℕ) (hk : 1 ≤ k) :
    (((n + k).choose n : ℕ) : ℚ) = ((n + k - 1).choose n : ℚ) * ((n : ℚ) + k) / (k : ℚ) := by
  have h := choose_succ_left_rat (n + k - 1) n (by omega)
  rw [show n + k - 1 + 1 = n + k by omega, Nat.cast_sub (by omega : 1 ≤ n + k)] at h
  push_cast at h; rw [h]; field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]; ring

private theorem choose_add_succ_pred_rat (n k : ℕ) (hk : 1 ≤ k) :
    (((n + 1 + k).choose (n + 1) : ℕ) : ℚ) =
      ((n + k - 1).choose n : ℚ) * ((n : ℚ) + 1 + k) * ((n : ℚ) + k) / (((n : ℚ) + 1) * k) := by
  rw [show n + 1 + k = n + k + 1 by omega, choose_succ_add_choose_rat (n + k) n,
    choose_add_pred_rat n k hk]
  push_cast; have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hn1, Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]; ring

private theorem choose_add_pred_self_rat (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (((n - 1 + k).choose (n - 1) : ℕ) : ℚ) = ((n + k - 1).choose n : ℚ) * (n : ℚ) / (k : ℚ) := by
  have h := choose_succ_right_rat (n + k - 1) (n - 1) (by omega)
  rw [Nat.sub_add_cancel hn, Nat.cast_sub (by omega : 1 ≤ n + k), Nat.cast_sub hn] at h
  push_cast at h; rw [show n - 1 + k = n + k - 1 by omega]
  rw [h]; field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0),
    Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring

private def Gb (n k : ℕ) : ℤ :=
  if 1 ≤ k ∧ k ≤ n + 1 then
    (4 * (k : ℤ) ^ 3 - 18 * (k : ℤ) ^ 2 * n - 12 * (k : ℤ) ^ 2 +
      27 * (k : ℤ) * n ^ 2 + 39 * (k : ℤ) * n + 12 * (k : ℤ) -
      14 * (n : ℤ) ^ 3 - 32 * (n : ℤ) ^ 2 - 22 * (n : ℤ) - 4) * (n.choose (k - 1) : ℤ) ^ 3
  else 0

private theorem franel_pointwise (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n + 1) :
    (n : ℤ) * ((n + 1 : ℤ) ^ 2 * ((n + 1).choose k : ℤ) ^ 3 -
      (7 * (n : ℤ) ^ 2 + 7 * n + 2) * (n.choose k : ℤ) ^ 3 -
      8 * (n : ℤ) ^ 2 * ((n - 1).choose k : ℤ) ^ 3) = Gb n (k + 1) - Gb n k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Gb]
    rw [iteT (by omega : 1 ≤ 1 ∧ 1 ≤ n + 1), iteF (by omega : ¬(1 ≤ 0 ∧ 0 ≤ n + 1))]
    simp only [Nat.choose_zero_right, Nat.sub_self, Nat.cast_one, one_pow, mul_one]
    push_cast; ring
  · rcases eq_or_lt_of_le hk with rfl | hkn
    · simp only [Gb]
      rw [iteF (by omega : ¬(1 ≤ n + 1 + 1 ∧ n + 1 + 1 ≤ n + 1)),
        iteT (by omega : 1 ≤ n + 1 ∧ n + 1 ≤ n + 1),
        Nat.choose_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        Nat.choose_eq_zero_of_lt (by omega : n - 1 < n + 1), Nat.add_sub_cancel, Nat.choose_self]
      push_cast; ring
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkn) with rfl | hkn_lt
      · have hc2 : k.choose (k - 1) = k := by
          have h := Nat.choose_succ_self_right (k - 1); rwa [Nat.sub_add_cancel hn] at h
        simp only [Gb]
        rw [iteT (by omega : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1), iteT (by omega : 1 ≤ k ∧ k ≤ k + 1),
          Nat.choose_eq_zero_of_lt (Nat.sub_lt hn zero_lt_one), Nat.choose_self,
          Nat.add_sub_cancel, Nat.choose_self, Nat.choose_succ_self_right, hc2]
        push_cast; ring
      · rw [← @Int.cast_inj ℚ]; simp only [Gb]
        rw [iteT (by omega : 1 ≤ k + 1 ∧ k + 1 ≤ n + 1), iteT (by omega : 1 ≤ k ∧ k ≤ n + 1),
          Nat.add_sub_cancel]
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        push_cast
        rw [choose_self_pred_rat n k hk1 hkn_lt.le, choose_succ_from_pred_rat n k hk1 hkn_lt.le,
          choose_pred_from_pred_rat n k hn hk1 hkn_lt]
        field_simp [Nat.cast_ne_zero.mpr hk0, Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring

/-- Exact integer three-term recurrence satisfied by `franelCoeff` for `n ≥ 1`. -/
theorem franelCoeff_recurrence (n : ℕ) (hn : 1 ≤ n) :
    (n + 1 : ℤ) ^ 2 * franelCoeff (n + 1) -
      (7 * (n : ℤ) ^ 2 + 7 * n + 2) * franelCoeff n -
      8 * (n : ℤ) ^ 2 * franelCoeff (n - 1) = 0 := by
  have h1 : franelCoeff (n + 1) = ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℤ) ^ 3 := by
    rw [franelCoeff_def]
  have h2 : franelCoeff n = ∑ k ∈ Finset.range (n + 2), (n.choose k : ℤ) ^ 3 := by
    rw [franelCoeff_def]; exact sum_range_eq_of_zero (by omega) _ fun k hk ↦ by
      simp [Nat.choose_eq_zero_of_lt hk]
  have h3 : franelCoeff (n - 1) = ∑ k ∈ Finset.range (n + 2), ((n - 1).choose k : ℤ) ^ 3 := by
    rw [franelCoeff_def]; exact sum_range_eq_of_zero (by omega) _ fun k hk ↦ by
      simp [Nat.choose_eq_zero_of_lt (by omega : n - 1 < k)]
  have hmul : (n : ℤ) * ((n + 1 : ℤ) ^ 2 * franelCoeff (n + 1) -
      (7 * (n : ℤ) ^ 2 + 7 * n + 2) * franelCoeff n -
      8 * (n : ℤ) ^ 2 * franelCoeff (n - 1)) = 0 := by
    rw [h1, h2, h3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hpt : ∑ k ∈ Finset.range (n + 2),
        (n : ℤ) * ((n + 1 : ℤ) ^ 2 * ((n + 1).choose k : ℤ) ^ 3 -
          (7 * (n : ℤ) ^ 2 + 7 * n + 2) * (n.choose k : ℤ) ^ 3 -
          8 * (n : ℤ) ^ 2 * ((n - 1).choose k : ℤ) ^ 3) =
        ∑ k ∈ Finset.range (n + 2), (Gb n (k + 1) - Gb n k) :=
      Finset.sum_congr rfl fun k hk ↦
        franel_pointwise n k hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have htop : Gb n (n + 2) = 0 := by simp [Gb]
    have hbot : Gb n 0 = 0 := by simp [Gb]
    rw [hpt, Finset.sum_range_sub (Gb n), htop, hbot, sub_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast (by omega : n ≠ 0))

private def Ga (n k : ℕ) : ℤ :=
  if 1 ≤ k ∧ k ≤ n + 1 then
    4 * (2 * (n : ℤ) + 1) * (2 * (k : ℤ) ^ 2 - 3 * (k : ℤ) - 4 * (n : ℤ) ^ 2 - 4 * n) *
      (n.choose (k - 1) : ℤ) ^ 2 * ((n + k - 1).choose n : ℤ) ^ 2
  else 0

private theorem apery_pointwise (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n + 1) :
    (n + 1 : ℤ) ^ 3 * ((n + 1).choose k : ℤ) ^ 2 * ((n + 1 + k).choose (n + 1) : ℤ) ^ 2 -
      (2 * (n : ℤ) + 1) * (17 * (n : ℤ) ^ 2 + 17 * n + 5) *
        (n.choose k : ℤ) ^ 2 * ((n + k).choose n : ℤ) ^ 2 +
      (n : ℤ) ^ 3 * ((n - 1).choose k : ℤ) ^ 2 * ((n - 1 + k).choose (n - 1) : ℤ) ^ 2 =
      Ga n (k + 1) - Ga n k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Ga]
    rw [iteT (by omega : 1 ≤ 1 ∧ 1 ≤ n + 1), iteF (by omega : ¬(1 ≤ 0 ∧ 0 ≤ n + 1))]
    simp only [add_zero, Nat.add_sub_cancel, Nat.choose_zero_right, Nat.choose_self,
      Nat.sub_self, Nat.cast_one, one_pow, mul_one]; push_cast; ring
  · rcases eq_or_lt_of_le hk with rfl | hkn
    · simp only [Ga]
      rw [iteF (by omega : ¬(1 ≤ n + 1 + 1 ∧ n + 1 + 1 ≤ n + 1)),
        iteT (by omega : 1 ≤ n + 1 ∧ n + 1 ≤ n + 1),
        Nat.choose_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        Nat.choose_eq_zero_of_lt (by omega : n - 1 < n + 1), Nat.add_sub_cancel, Nat.choose_self,
        show n + 1 + (n + 1) = 2 * (n + 1) by omega, show n + (n + 1) - 1 = 2 * n by omega]
      have hcb := congrArg (fun x : ℕ ↦ ((x : ℤ) ^ 2)) (Nat.succ_mul_centralBinom_succ n)
      simp only [Nat.centralBinom] at hcb; push_cast at hcb ⊢; linear_combination (↑n + 1) * hcb
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkn) with rfl | hkn_lt
      · have hc2 : k.choose (k - 1) = k := by
          have h := Nat.choose_succ_self_right (k - 1); rwa [Nat.sub_add_cancel hn] at h
        rw [← @Int.cast_inj ℚ]; simp only [Ga]
        rw [iteT (by omega : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1), iteT (by omega : 1 ≤ k ∧ k ≤ k + 1),
          Nat.choose_eq_zero_of_lt (Nat.sub_lt hn zero_lt_one), Nat.choose_self,
          Nat.add_sub_cancel, Nat.choose_self, Nat.choose_succ_self_right, hc2]
        have hup : (((k + 1 + k).choose (k + 1) : ℕ) : ℚ) =
            ((2 * k).choose k : ℚ) * (2 * (k : ℚ) + 1) / ((k : ℚ) + 1) := by
          rw [show k + 1 + k = 2 * k + 1 by omega]
          have h := choose_succ_add_choose_rat (2 * k) k; push_cast at h; exact h
        have hdn : (((2 * k - 1).choose k : ℕ) : ℚ) = ((2 * k).choose k : ℚ) / 2 := by
          rw [choose_pred_left_rat (2 * k) k (by omega) (by omega)]
          push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]; ring
        push_cast; rw [show k + k = 2 * k by omega, show k + (k + 1) - 1 = 2 * k by omega,
          hup, hdn]
        have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
        field_simp [hk1]; ring
      · rw [← @Int.cast_inj ℚ]; simp only [Ga]
        rw [iteT (by omega : 1 ≤ k + 1 ∧ k + 1 ≤ n + 1), iteT (by omega : 1 ≤ k ∧ k ≤ n + 1),
          Nat.add_sub_cancel, show n + (k + 1) - 1 = n + k by omega]
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        push_cast
        rw [choose_self_pred_rat n k hk1 hkn_lt.le, choose_succ_from_pred_rat n k hk1 hkn_lt.le,
          choose_pred_from_pred_rat n k hn hk1 hkn_lt, choose_add_pred_rat n k hk1,
          choose_add_succ_pred_rat n k hk1, choose_add_pred_self_rat n k hn hk1]
        have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
        field_simp [Nat.cast_ne_zero.mpr hk0, Nat.cast_ne_zero.mpr (by omega : n ≠ 0), hn1]; ring

/-- Exact integer three-term recurrence satisfied by `aperyCoeff` for `n ≥ 1`. -/
theorem aperyCoeff_recurrence (n : ℕ) (hn : 1 ≤ n) :
    (n + 1 : ℤ) ^ 3 * aperyCoeff (n + 1) -
      (2 * (n : ℤ) + 1) * (17 * (n : ℤ) ^ 2 + 17 * n + 5) * aperyCoeff n +
      (n : ℤ) ^ 3 * aperyCoeff (n - 1) = 0 := by
  have h1 : aperyCoeff (n + 1) = ∑ k ∈ Finset.range (n + 2),
      ((n + 1).choose k : ℤ) ^ 2 * ((n + 1 + k).choose (n + 1) : ℤ) ^ 2 := by rw [aperyCoeff_def]
  have h2 : aperyCoeff n = ∑ k ∈ Finset.range (n + 2),
      (n.choose k : ℤ) ^ 2 * ((n + k).choose n : ℤ) ^ 2 := by
    rw [aperyCoeff_def]; exact sum_range_eq_of_zero (by omega) _ fun k hk ↦ by
      simp [Nat.choose_eq_zero_of_lt hk]
  have h3 : aperyCoeff (n - 1) = ∑ k ∈ Finset.range (n + 2),
      ((n - 1).choose k : ℤ) ^ 2 * ((n - 1 + k).choose (n - 1) : ℤ) ^ 2 := by
    rw [aperyCoeff_def]; exact sum_range_eq_of_zero (by omega) _ fun k hk ↦ by
      simp [Nat.choose_eq_zero_of_lt (by omega : n - 1 < k)]
  rw [h1, h2, h3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hpt : ∑ k ∈ Finset.range (n + 2),
      ((n + 1 : ℤ) ^ 3 * (((n + 1).choose k : ℤ) ^ 2 * ((n + 1 + k).choose (n + 1) : ℤ) ^ 2) -
        (2 * (n : ℤ) + 1) * (17 * (n : ℤ) ^ 2 + 17 * n + 5) *
          ((n.choose k : ℤ) ^ 2 * ((n + k).choose n : ℤ) ^ 2) +
        (n : ℤ) ^ 3 * (((n - 1).choose k : ℤ) ^ 2 * ((n - 1 + k).choose (n - 1) : ℤ) ^ 2)) =
      ∑ k ∈ Finset.range (n + 2), (Ga n (k + 1) - Ga n k) := Finset.sum_congr rfl fun k hk ↦ by
    have := apery_pointwise n k hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)); linarith
  have htop : Ga n (n + 2) = 0 := by simp [Ga]
  have hbot : Ga n 0 = 0 := by simp [Ga]
  rw [hpt, Finset.sum_range_sub (Ga n), htop, hbot, sub_zero]

private def dTerm (m k : ℕ) : ℤ :=
  if k ≤ m then
    (-1 : ℤ) ^ m * ((2 * k).choose k : ℤ) * ((2 * (m - k)).choose (m - k) : ℤ) *
      (m.choose k : ℤ) ^ 2
  else 0

private def Gd (n k : ℕ) : ℤ :=
  if 1 ≤ k ∧ k ≤ n then
    (-1 : ℤ) ^ n * (-2) *
      (4 * (k : ℤ) ^ 3 - 18 * (k : ℤ) ^ 2 * n - 12 * (k : ℤ) ^ 2 +
        26 * (k : ℤ) * n ^ 2 + 37 * (k : ℤ) * n + 11 * (k : ℤ) -
        12 * (n : ℤ) ^ 3 - 26 * (n : ℤ) ^ 2 - 16 * (n : ℤ) - 2) *
      k * ((2 * k).choose k : ℤ) * (catalan (n - k) : ℤ) * (n.choose (k - 1) : ℤ) ^ 2
  else 0

private def lhsD (n k : ℕ) : ℤ :=
  (n + 1 : ℤ) ^ 3 * dTerm (n + 1) k +
    2 * (2 * (n : ℤ) + 1) * (5 * (n : ℤ) ^ 2 + 5 * n + 2) * dTerm n k +
    64 * (n : ℤ) ^ 3 * dTerm (n - 1) k

private theorem domb_pointwise (n k : ℕ) (hn : 1 ≤ n) (hk : k < n) :
    lhsD n k = Gd n (k + 1) - Gd n k := by
  have hpow1 : (-1 : ℚ) ^ (n + 1) = -((-1 : ℚ) ^ n) := by rw [pow_succ]; ring
  have hpow2 : (-1 : ℚ) ^ (n - 1) = -((-1 : ℚ) ^ n) := by
    (conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]); ring
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [← @Int.cast_inj ℚ]; simp only [lhsD, dTerm, Gd]
    rw [iteT (Nat.zero_le _), iteT (Nat.zero_le _), iteT (Nat.zero_le _),
      iteT (by omega : 1 ≤ 1 ∧ 1 ≤ n), iteF (by omega : ¬(1 ≤ 0 ∧ 0 ≤ n))]
    have h2n1 : 2 * (n : ℚ) - 1 ≠ 0 := by have : (1 : ℚ) ≤ n := Nat.cast_le.mpr hn; linarith
    have hden : 2 * (2 * (n : ℚ) - 1) ≠ 0 := mul_ne_zero two_ne_zero h2n1
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have hcb1 : ((n : ℚ) + 1) * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ) =
        2 * (2 * (n : ℚ) + 1) * ((2 * n).choose n : ℚ) := by
      have h := congrArg (fun x : ℕ ↦ (x : ℚ)) (Nat.succ_mul_centralBinom_succ n)
      simp only [Nat.centralBinom] at h; push_cast at h; linarith
    have hcb2 : 2 * (2 * (n : ℚ) - 1) * (((2 * (n - 1)).choose (n - 1) : ℕ) : ℚ) =
        (n : ℚ) * ((2 * n).choose n : ℚ) := by
      have h := congrArg (fun x : ℕ ↦ (x : ℚ)) (Nat.succ_mul_centralBinom_succ (n - 1))
      simp only [Nat.centralBinom] at h; rw [Nat.sub_add_cancel hn] at h
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
      rw [Nat.cast_sub hn] at h; push_cast at h; linarith
    have hcat2 : 2 * (2 * (n : ℚ) - 1) * (catalan (n - 1) : ℚ) = ((2 * n).choose n : ℚ) := by
      have hc := congrArg (fun x : ℕ ↦ (x : ℚ)) (succ_mul_catalan_eq_centralBinom (n - 1))
      simp only [Nat.centralBinom] at hc; rw [Nat.sub_add_cancel hn] at hc
      simp only [Nat.cast_mul] at hc
      apply mul_left_cancel₀ hn_ne
      calc (n : ℚ) * (2 * (2 * (n : ℚ) - 1) * (catalan (n - 1) : ℚ))
          = 2 * (2 * (n : ℚ) - 1) * ((n : ℚ) * (catalan (n - 1) : ℚ)) := by ring
        _ = 2 * (2 * (n : ℚ) - 1) * (((2 * (n - 1)).choose (n - 1) : ℕ) : ℚ) := by rw [hc]
        _ = (n : ℚ) * ((2 * n).choose n : ℚ) := hcb2
    simp only [Nat.sub_self, Nat.sub_zero, Nat.choose_zero_right, mul_zero, Nat.choose_self]
    push_cast; rw [hpow1, hpow2, show (((2 : ℕ).choose 1 : ℕ) : ℚ) = 2 by norm_num]
    apply mul_left_cancel₀ (mul_ne_zero hn1 hden)
    linear_combination
      -(2 * (2 * (n : ℚ) - 1) * ((n : ℚ) + 1) ^ 3 * (-1 : ℚ) ^ n * hcb1) -
        ((n : ℚ) + 1) * 64 * (n : ℚ) ^ 3 * (-1 : ℚ) ^ n * hcb2 -
        ((n : ℚ) + 1) * (-1 : ℚ) ^ n * (-4) * (-12 * (n : ℚ) ^ 3 + 3 * n + 1) * hcat2
  · rw [← @Int.cast_inj ℚ]; simp only [lhsD, dTerm, Gd]
    rw [iteT (by omega : k ≤ n + 1), iteT (by omega : k ≤ n), iteT (by omega : k ≤ n - 1),
      iteT (by omega : 1 ≤ k + 1 ∧ k + 1 ≤ n), iteT (by omega : 1 ≤ k ∧ k ≤ n)]
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set m : ℕ := n - (k + 1)
    have hm_cast : (m : ℚ) = (n : ℚ) - k - 1 := by
      have : (m : ℚ) = ((n - (k + 1) : ℕ) : ℚ) := rfl
      rw [this, Nat.cast_sub (by omega : k + 1 ≤ n)]; push_cast; ring
    rw [Nat.add_sub_cancel, show n - k = m + 1 by omega, show n + 1 - k = m + 2 by omega,
      show n - 1 - k = m by omega]; push_cast
    rw [hpow1, hpow2, choose_self_pred_rat n k hk1 hk.le,
      choose_succ_from_pred_rat n k hk1 hk.le, choose_pred_from_pred_rat n k hn hk1 hk,
      centralBinom_succ_rat k, centralBinom_succ_rat (m + 1),
      centralBinom_from_catalan_rat (m + 1), centralBinom_from_catalan_rat m, catalan_succ_rat m]
    push_cast
    rw [hm_cast, show (n : ℚ) - k - 1 + 1 + 1 = (n : ℚ) - k + 1 by ring,
      show (n : ℚ) - k - 1 + 2 = (n : ℚ) - k + 1 by ring,
      show (n : ℚ) - k - 1 + 1 = (n : ℚ) - k by ring]
    have hk1_ne : (k : ℚ) + 1 ≠ 0 := by positivity
    have hkle : (k : ℚ) + 1 ≤ n := by exact_mod_cast hk
    field_simp [Nat.cast_ne_zero.mpr hk0, hk1_ne, hn_ne,
      show (n : ℚ) - k ≠ 0 by linarith, show (n : ℚ) - k + 1 ≠ 0 by linarith]; ring

private theorem domb_tail (n : ℕ) (hn : 1 ≤ n) : lhsD n n + lhsD n (n + 1) = -Gd n n := by
  rw [← @Int.cast_inj ℚ]; simp only [lhsD, dTerm, Gd]
  rw [iteT (by omega : n ≤ n + 1), iteT (le_refl n), iteF (by omega : ¬n ≤ n - 1),
    iteT (le_refl (n + 1)), iteF (by omega : ¬n + 1 ≤ n), iteF (by omega : ¬n + 1 ≤ n - 1),
    iteT (by omega : 1 ≤ n ∧ n ≤ n)]
  have hc2 : n.choose (n - 1) = n := by
    have h := Nat.choose_succ_self_right (n - 1); rwa [Nat.sub_add_cancel hn] at h
  have hpow1 : (-1 : ℚ) ^ (n + 1) = -((-1 : ℚ) ^ n) := by rw [pow_succ]; ring
  simp only [Nat.sub_self, mul_zero, Nat.choose_self, Nat.choose_succ_self_right, hc2,
    catalan_zero]
  push_cast
  rw [hpow1, centralBinom_succ_rat n, show (2 * (n + 1 - n)).choose (n + 1 - n) = 2 by
    rw [show n + 1 - n = 1 by omega]; decide]
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hn1]; ring

/-- Exact integer three-term recurrence satisfied by `dombCoeff` for `n ≥ 1`. -/
theorem dombCoeff_recurrence (n : ℕ) (hn : 1 ≤ n) :
    (n + 1 : ℤ) ^ 3 * dombCoeff (n + 1) +
      2 * (2 * (n : ℤ) + 1) * (5 * (n : ℤ) ^ 2 + 5 * n + 2) * dombCoeff n +
      64 * (n : ℤ) ^ 3 * dombCoeff (n - 1) = 0 := by
  have hd_eq : ∀ m : ℕ, m ≤ n + 1 →
      dombCoeff m = ∑ k ∈ Finset.range (n + 2), dTerm m k := fun m hm ↦ by
    have h1 : dombCoeff m = ∑ k ∈ Finset.range (m + 1), dTerm m k := by
      rw [dombCoeff_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [dTerm, iteT (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_assoc]
    rw [h1]; exact sum_range_eq_of_zero hm _ fun k hk ↦ by simp [dTerm, iteF (by omega : ¬k ≤ m)]
  rw [hd_eq (n + 1) (le_refl _), hd_eq n (by omega), hd_eq (n - 1) (by omega),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsplit : ∑ k ∈ Finset.range (n + 2),
      ((n + 1 : ℤ) ^ 3 * dTerm (n + 1) k +
        2 * (2 * (n : ℤ) + 1) * (5 * (n : ℤ) ^ 2 + 5 * n + 2) * dTerm n k +
        64 * (n : ℤ) ^ 3 * dTerm (n - 1) k) =
      (∑ k ∈ Finset.range n, lhsD n k) + (lhsD n n + lhsD n (n + 1)) := by
    rw [show n + 2 = n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [lhsD]; ring
  have htel : ∑ k ∈ Finset.range n, lhsD n k = Gd n n - Gd n 0 := by
    have hpt : ∑ k ∈ Finset.range n, lhsD n k = ∑ k ∈ Finset.range n, (Gd n (k + 1) - Gd n k) :=
      Finset.sum_congr rfl fun k hk ↦ domb_pointwise n k hn (Finset.mem_range.mp hk)
    rw [hpt, Finset.sum_range_sub (Gd n)]
  have hbot : Gd n 0 = 0 := by simp [Gd]
  rw [hsplit, htel, hbot, sub_zero, domb_tail n hn, add_neg_cancel]

private def xTerm (m k : ℕ) : ℤ :=
  if 3 * k ≤ m then
    (-1 : ℤ) ^ (m - k) * (3 : ℤ) ^ (m - 3 * k) * (azMidCoeff k : ℤ) *
      (m.choose (3 * k) : ℤ) * ((m + k).choose m : ℤ)
  else 0

private def Gx (n k : ℕ) : ℤ :=
  if 1 ≤ k ∧ 3 * k ≤ n + 1 then
    108 * (4 * (n : ℤ) + 1) * (-1 : ℤ) ^ (n - k) * (3 : ℤ) ^ (n + 1 - 3 * k) *
      (k : ℤ) ^ 2 * (n.choose (3 * k - 1) : ℤ) * ((n + k - 1).choose n : ℤ) *
      ((3 * k - 1).choose (k - 1) : ℤ) * ((2 * k).choose k : ℤ)
  else 0

private theorem neg_one_pow_two_mul (m : ℕ) : (-1 : ℚ) ^ (2 * m) = 1 := by
  rw [pow_mul]; norm_num

private theorem azMidCoeff_eq_choose_pred (k : ℕ) (hk : 1 ≤ k) : ((azMidCoeff k : ℕ) : ℚ) =
    3 * ((3 * k - 1).choose (k - 1) : ℚ) * ((2 * k).choose k : ℚ) := by
  have h := choose_succ_add_choose_rat (3 * k - 1) (k - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 3 * k), Nat.sub_add_cancel hk,
    Nat.cast_sub (by omega : 1 ≤ 3 * k), Nat.cast_sub hk] at h
  push_cast at h; rw [azMidCoeff_def]; push_cast; rw [h]
  field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]; ring

private theorem az_pointwise_zero (n : ℕ) (hn : 1 ≤ n) :
    3 * ((n + 1 : ℤ) ^ 3 * xTerm (n + 1) 0 +
      (2 * (n : ℤ) + 1) * (7 * (n : ℤ) ^ 2 + 7 * n + 3) * xTerm n 0 +
      81 * (n : ℤ) ^ 3 * xTerm (n - 1) 0) = Gx n 1 - Gx n 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [xTerm, Gx, azMidCoeff_zero]
  · rw [← @Int.cast_inj ℚ]; simp only [xTerm, Gx]
    rw [iteT (Nat.zero_le _), iteT (Nat.zero_le _), iteT (Nat.zero_le _),
      iteT (by omega : 1 ≤ 1 ∧ 3 * 1 ≤ n + 1), iteF (by omega : ¬(1 ≤ 0 ∧ 0 ≤ n + 1))]
    have hc2 : (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
      rw [choose_succ_right_rat n 1 (by omega), choose_succ_right_rat n 0 (by omega)]
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, sub_zero, zero_add,
        one_mul, div_one]; ring
    have hp1 : (-1 : ℚ) ^ (n + 1) = (-1 : ℚ) ^ (n - 1) := by
      rw [show n + 1 = (n - 1) + 2 by omega, pow_add]; norm_num
    have hp2 : (-1 : ℚ) ^ n = -((-1 : ℚ) ^ (n - 1)) := by
      (conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]); ring
    have h3_1 : (3 : ℚ) ^ (n + 1) = 27 * (3 : ℚ) ^ (n - 2) := by
      rw [show n + 1 = (n - 2) + 3 by omega, pow_add]; ring
    have h3_2 : (3 : ℚ) ^ n = 9 * (3 : ℚ) ^ (n - 2) := by
      (conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]); ring
    have h3_3 : (3 : ℚ) ^ (n - 1) = 3 * (3 : ℚ) ^ (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_add]; ring
    simp only [mul_zero, Nat.sub_zero, add_zero, Nat.choose_zero_right, Nat.choose_self,
      azMidCoeff_zero, show (3 * 1 - 1 : ℕ) = 2 by rfl, show (1 - 1 : ℕ) = 0 by rfl,
      show (2 * 1 : ℕ) = 2 by rfl, show n + 1 - 3 * 1 = n - 2 by omega,
      show n + 1 - 1 = n by omega]; push_cast
    rw [hp1, hp2, h3_1, h3_2, h3_3, hc2, show (((2 : ℕ).choose 1 : ℕ) : ℚ) = 2 by norm_num]; ring

private theorem az_pointwise_interior (n k : ℕ) (hk1 : 1 ≤ k) (hle : 3 * k ≤ n - 2) :
    3 * ((n + 1 : ℤ) ^ 3 * xTerm (n + 1) k +
      (2 * (n : ℤ) + 1) * (7 * (n : ℤ) ^ 2 + 7 * n + 3) * xTerm n k +
      81 * (n : ℤ) ^ 3 * xTerm (n - 1) k) = Gx n (k + 1) - Gx n k := by
  have hn : 1 ≤ n := by omega
  rw [← @Int.cast_inj ℚ]; simp only [xTerm, Gx]
  rw [iteT (by omega : 3 * k ≤ n + 1), iteT (by omega : 3 * k ≤ n),
    iteT (by omega : 3 * k ≤ n - 1), iteT (by omega : 1 ≤ k + 1 ∧ 3 * (k + 1) ≤ n + 1),
    iteT (by omega : 1 ≤ k ∧ 3 * k ≤ n + 1)]
  set e : ℕ := n - 3 * k - 2
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hk1_ne : (k : ℚ) + 1 ≠ 0 := by positivity
  have h31 : 3 * (k : ℚ) + 1 ≠ 0 := by positivity
  have h32 : 3 * (k : ℚ) + 2 ≠ 0 := by positivity
  have h21 : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
  have h22 : 2 * (k : ℚ) + 2 ≠ 0 := by positivity
  have hp1 : (-1 : ℚ) ^ (n + 1 - k) = (-1 : ℚ) ^ (n - k - 1) := by
    rw [show n + 1 - k = (n - k - 1) + 2 by omega, pow_add]; norm_num
  have hp2 : (-1 : ℚ) ^ (n - k) = -((-1 : ℚ) ^ (n - k - 1)) := by
    (conv_lhs => rw [show n - k = (n - k - 1) + 1 by omega, pow_succ]); ring
  have h3_1 : (3 : ℚ) ^ (n + 1 - 3 * k) = 27 * (3 : ℚ) ^ e := by
    rw [show n + 1 - 3 * k = e + 3 by omega, pow_add]; ring
  have h3_2 : (3 : ℚ) ^ (n - 3 * k) = 9 * (3 : ℚ) ^ e := by
    (conv_lhs => rw [show n - 3 * k = e + 2 by omega, pow_add]); ring
  have h3_3 : (3 : ℚ) ^ (n - 1 - 3 * k) = 3 * (3 : ℚ) ^ e := by
    rw [show n - 1 - 3 * k = e + 1 by omega, pow_add]; ring
  have ha1 := choose_self_pred_rat n (3 * k) (by omega) (by omega)
  have ha4 : ((n.choose (3 * (k + 1) - 1) : ℕ) : ℚ) =
      (n.choose (3 * k - 1) : ℚ) * ((n : ℚ) - 3 * k + 1) * ((n : ℚ) - 3 * k) *
        ((n : ℚ) - 3 * k - 1) / (3 * (k : ℚ) * (3 * (k : ℚ) + 1) * (3 * (k : ℚ) + 2)) := by
    rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega, choose_succ_right_rat n (3 * k + 1) (by omega),
      choose_succ_right_rat n (3 * k) (by omega), ha1]
    push_cast; field_simp [hk_ne, h31, h32]; ring
  have hc1 : (((3 * (k + 1) - 1).choose k : ℕ) : ℚ) =
      ((3 * k - 1).choose (k - 1) : ℚ) * 3 * (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 1) /
        ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)) := by
    have h3 : (((3 * k).choose k : ℕ) : ℚ) = 3 * ((3 * k - 1).choose (k - 1) : ℚ) := by
      have hs := choose_succ_add_choose_rat (3 * k - 1) (k - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 3 * k), Nat.sub_add_cancel hk1,
        Nat.cast_sub (by omega : 1 ≤ 3 * k), Nat.cast_sub hk1] at hs
      push_cast at hs; rw [hs]; field_simp [hk_ne]; ring
    rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega,
      choose_succ_left_rat (3 * k + 1) k (by omega), choose_succ_left_rat (3 * k) k (by omega), h3]
    push_cast; rw [show 3 * (k : ℚ) + 1 + 1 - k = 2 * k + 2 by ring,
      show 3 * (k : ℚ) + 1 - k = 2 * k + 1 by ring]; field_simp [h21, h22]; ring
  rw [Nat.add_sub_cancel, show n + (k + 1) - 1 = n + k by omega,
    show n - 1 - k = n - k - 1 by omega, show n - (k + 1) = n - k - 1 by omega,
    show n + 1 - 3 * (k + 1) = e by omega]; push_cast
  rw [hp1, hp2, h3_1, h3_2, h3_3, ha1, choose_succ_from_pred_rat n (3 * k) (by omega) (by omega),
    choose_pred_from_pred_rat n (3 * k) hn (by omega) (by omega), ha4,
    choose_add_pred_rat n k hk1, choose_add_succ_pred_rat n k hk1,
    choose_add_pred_self_rat n k hn hk1, hc1, centralBinom_succ_rat k,
    azMidCoeff_eq_choose_pred k hk1]
  push_cast; field_simp [hk_ne, hn_ne, hn1, hk1_ne, h31, h32, h21, h22]; ring

private theorem az_pointwise_boundary (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hbd : n - 1 ≤ 3 * k ∧ 3 * k ≤ n + 1) :
    3 * ((n + 1 : ℤ) ^ 3 * xTerm (n + 1) k +
      (2 * (n : ℤ) + 1) * (7 * (n : ℤ) ^ 2 + 7 * n + 3) * xTerm n k +
      81 * (n : ℤ) ^ 3 * xTerm (n - 1) k) = Gx n (k + 1) - Gx n k := by
  have hgx1 : Gx n (k + 1) = 0 := by
    simp only [Gx]; exact iteF (by omega : ¬(1 ≤ k + 1 ∧ 3 * (k + 1) ≤ n + 1))
  have hgx0 : Gx n k =
      108 * (4 * (n : ℤ) + 1) * (-1 : ℤ) ^ (n - k) * (3 : ℤ) ^ (n + 1 - 3 * k) *
        (k : ℤ) ^ 2 * (n.choose (3 * k - 1) : ℤ) * ((n + k - 1).choose n : ℤ) *
        ((3 * k - 1).choose (k - 1) : ℤ) * ((2 * k).choose k : ℤ) := by
    simp only [Gx]; exact iteT (by omega : 1 ≤ k ∧ 3 * k ≤ n + 1)
  rw [hgx1, zero_sub, hgx0]
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h31 : 3 * (k : ℚ) + 1 ≠ 0 := by positivity
  have h32 : 3 * (k : ℚ) + 2 ≠ 0 := by positivity
  rcases (by omega : 3 * k = n - 1 ∨ 3 * k = n ∨ 3 * k = n + 1) with hnm1 | hne | hnp1
  · rw [show n = 3 * k + 1 by omega, ← @Int.cast_inj ℚ]; simp only [xTerm]
    rw [iteT (by omega : 3 * k ≤ 3 * k + 1 + 1), iteT (by omega : 3 * k ≤ 3 * k + 1),
      iteT (by omega : 3 * k ≤ 3 * k + 1 - 1)]
    have hc_a : (((3 * k + 1 + 1).choose (3 * k) : ℕ) : ℚ) =
        (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 1) / 2 := by
      rw [choose_succ_left_rat (3 * k + 1) (3 * k) (by omega), Nat.choose_succ_self_right]
      push_cast; ring
    have hc_b : (((3 * k + 1).choose (3 * k - 1) : ℕ) : ℚ) =
        (3 * (k : ℚ) + 1) * (3 * (k : ℚ)) / 2 := by
      have h := choose_succ_left_rat (3 * k) (3 * k - 1) (by omega)
      have h2 : (3 * k).choose (3 * k - 1) = 3 * k := by
        have ht := Nat.choose_succ_self_right (3 * k - 1)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ 3 * k)] at ht
      rw [h2, Nat.cast_sub (by omega : 1 ≤ 3 * k)] at h; push_cast at h; rw [h]; ring
    have hb1 : (((3 * k + 1 + k).choose (3 * k + 1) : ℕ) : ℚ) =
        ((4 * k).choose (3 * k) : ℚ) * (4 * (k : ℚ) + 1) / (3 * (k : ℚ) + 1) := by
      rw [show 3 * k + 1 + k = 4 * k + 1 by omega]
      have h := choose_succ_add_choose_rat (4 * k) (3 * k); push_cast at h; exact h
    have hb2 : (((3 * k + 1 + 1 + k).choose (3 * k + 1 + 1) : ℕ) : ℚ) =
        ((4 * k).choose (3 * k) : ℚ) * (4 * (k : ℚ) + 2) * (4 * (k : ℚ) + 1) /
          ((3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 1)) := by
      rw [show 3 * k + 1 + 1 + k = 4 * k + 1 + 1 by omega,
        choose_succ_add_choose_rat (4 * k + 1) (3 * k + 1),
        choose_succ_add_choose_rat (4 * k) (3 * k)]
      push_cast; field_simp [h31, h32]; ring
    have hb4 : (((3 * k + 1 + k - 1).choose (3 * k + 1) : ℕ) : ℚ) =
        ((4 * k).choose (3 * k) : ℚ) * (k : ℚ) / (3 * (k : ℚ) + 1) := by
      rw [show 3 * k + 1 + k - 1 = 4 * k by omega,
        choose_succ_right_rat (4 * k) (3 * k) (by omega)]
      push_cast; ring
    rw [show 3 * k + 1 - 1 = 3 * k by omega, Nat.choose_self, Nat.choose_succ_self_right,
      show 3 * k + k = 4 * k by omega, show 3 * k + 1 + 1 - k = 2 * (k + 1) by omega,
      show 3 * k - k = 2 * k by omega, show 3 * k + 1 + 1 - 3 * k = 2 by omega,
      show 3 * k + 1 - 3 * k = 1 by omega, show 3 * k - 3 * k = 0 by omega]; push_cast
    rw [neg_one_pow_two_mul (k + 1), neg_one_pow_of_odd (by omega : (3 * k + 1 - k) % 2 = 1),
      neg_one_pow_two_mul k, hc_a, hc_b, hb1, hb2, hb4, azMidCoeff_eq_choose_pred k hk1]
    norm_num; field_simp [h31, h32]; ring
  · rw [hne.symm, ← @Int.cast_inj ℚ]; simp only [xTerm]
    rw [iteT (by omega : 3 * k ≤ 3 * k + 1), iteT (le_refl (3 * k)),
      iteF (by omega : ¬3 * k ≤ 3 * k - 1)]
    have hc_b : (((3 * k).choose (3 * k - 1) : ℕ) : ℚ) = 3 * (k : ℚ) := by
      have h := Nat.choose_succ_self_right (3 * k - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 3 * k)] at h; rw [h]; push_cast; ring
    have hb1 : (((3 * k + k).choose (3 * k) : ℕ) : ℚ) =
        4 * ((4 * k - 1).choose (3 * k) : ℚ) := by
      have h := choose_succ_left_rat (4 * k - 1) (3 * k) (by omega)
      rw [show 4 * k - 1 + 1 = 4 * k by omega, Nat.cast_sub (by omega : 1 ≤ 4 * k)] at h
      push_cast at h; rw [show 4 * (k : ℚ) - 1 + 1 - 3 * k = k by ring] at h
      rw [show 3 * k + k = 4 * k by omega, h]; field_simp [hk_ne]; ring
    have hb2 : (((3 * k + 1 + k).choose (3 * k + 1) : ℕ) : ℚ) =
        4 * ((4 * k - 1).choose (3 * k) : ℚ) * (4 * (k : ℚ) + 1) / (3 * (k : ℚ) + 1) := by
      rw [show 3 * k + 1 + k = 4 * k + 1 by omega]
      have h := choose_succ_add_choose_rat (4 * k) (3 * k); push_cast at h
      rw [h, show (4 * k).choose (3 * k) = (3 * k + k).choose (3 * k) by
        rw [show 3 * k + k = 4 * k by omega], hb1]
    rw [show 3 * k + k - 1 = 4 * k - 1 by omega, Nat.choose_self, Nat.choose_succ_self_right,
      show 3 * k - k = 2 * k by omega, show 3 * k + 1 - 3 * k = 1 by omega,
      show 3 * k - 3 * k = 0 by omega]; push_cast
    rw [neg_one_pow_of_odd (by omega : (3 * k + 1 - k) % 2 = 1), neg_one_pow_two_mul k,
      hc_b, hb1, hb2, azMidCoeff_eq_choose_pred k hk1]
    norm_num; field_simp [h31]; ring
  · rw [show n = 3 * k - 1 by omega, ← @Int.cast_inj ℚ]; simp only [xTerm]
    rw [iteT (by omega : 3 * k ≤ 3 * k - 1 + 1), iteF (by omega : ¬3 * k ≤ 3 * k - 1),
      iteF (by omega : ¬3 * k ≤ 3 * k - 1 - 1)]
    have hb1 : (((3 * k + k).choose (3 * k) : ℕ) : ℚ) =
        ((4 * k - 2).choose (3 * k - 1) : ℚ) * 4 * (4 * (k : ℚ) - 1) / (3 * (k : ℚ)) := by
      rw [show 3 * k + k = 4 * k by omega]
      have h1 := choose_succ_add_choose_rat (4 * k - 1) (3 * k - 1)
      have h2 := choose_succ_left_rat (4 * k - 2) (3 * k - 1) (by omega)
      rw [show 4 * k - 1 + 1 = 4 * k by omega, show 3 * k - 1 + 1 = 3 * k by omega,
        Nat.cast_sub (by omega : 1 ≤ 4 * k), Nat.cast_sub (by omega : 1 ≤ 3 * k)] at h1
      rw [show 4 * k - 2 + 1 = 4 * k - 1 by omega, Nat.cast_sub (by omega : 2 ≤ 4 * k),
        Nat.cast_sub (by omega : 1 ≤ 3 * k)] at h2
      push_cast at h1 h2; rw [show 4 * (k : ℚ) - 2 + 1 - (3 * (k : ℚ) - 1) = k by ring] at h2
      rw [h1, h2]; field_simp [hk_ne]; ring
    rw [show 3 * k - 1 + 1 = 3 * k by omega, Nat.choose_self, Nat.choose_self,
      show 3 * k - 1 + k - 1 = 4 * k - 2 by omega, show 3 * k - k = 2 * k by omega,
      show 3 * k - 3 * k = 0 by omega]
    push_cast; rw [Nat.cast_sub (by omega : 1 ≤ 3 * k)]; push_cast
    rw [neg_one_pow_two_mul k, neg_one_pow_of_odd (by omega : (3 * k - 1 - k) % 2 = 1),
      hb1, azMidCoeff_eq_choose_pred k hk1]
    norm_num; field_simp [hk_ne]; ring

private theorem az_pointwise (n k : ℕ) (hn : 1 ≤ n) :
    3 * ((n + 1 : ℤ) ^ 3 * xTerm (n + 1) k +
      (2 * (n : ℤ) + 1) * (7 * (n : ℤ) ^ 2 + 7 * n + 3) * xTerm n k +
      81 * (n : ℤ) ^ 3 * xTerm (n - 1) k) = Gx n (k + 1) - Gx n k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact az_pointwise_zero n hn
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hhi : n + 1 < 3 * k
    · simp only [xTerm, Gx]
      rw [iteF (by omega : ¬3 * k ≤ n + 1), iteF (by omega : ¬3 * k ≤ n),
        iteF (by omega : ¬3 * k ≤ n - 1), iteF (by omega : ¬(1 ≤ k + 1 ∧ 3 * (k + 1) ≤ n + 1)),
        iteF (by omega : ¬(1 ≤ k ∧ 3 * k ≤ n + 1))]; ring
    · by_cases hlo : 3 * k ≤ n - 2
      · exact az_pointwise_interior n k hk1 hlo
      · exact az_pointwise_boundary n k hn hk1 ⟨by omega, by omega⟩

/-- Exact integer three-term recurrence satisfied by `azCoeff` for `n ≥ 1`. -/
theorem azCoeff_recurrence (n : ℕ) (hn : 1 ≤ n) :
    (n + 1 : ℤ) ^ 3 * azCoeff (n + 1) +
      (2 * (n : ℤ) + 1) * (7 * (n : ℤ) ^ 2 + 7 * n + 3) * azCoeff n +
      81 * (n : ℤ) ^ 3 * azCoeff (n - 1) = 0 := by
  have hx_eq : ∀ m : ℕ, m ≤ n + 1 → azCoeff m = ∑ k ∈ Finset.range (n + 2), xTerm m k :=
    fun m hm ↦ by
      rw [azCoeff_def]
      refine (sum_range_eq_of_zero hm _ fun k hk ↦ ?_).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      · simp [Nat.choose_eq_zero_of_lt (by omega : m < 3 * k)]
      · by_cases h3 : 3 * k ≤ m
        · simp [xTerm, h3]
        · simp [xTerm, h3, Nat.choose_eq_zero_of_lt (not_le.mp h3)]
  have hmul : 3 * ((n + 1 : ℤ) ^ 3 * azCoeff (n + 1) +
      (2 * (n : ℤ) + 1) * (7 * (n : ℤ) ^ 2 + 7 * n + 3) * azCoeff n +
      81 * (n : ℤ) ^ 3 * azCoeff (n - 1)) = 0 := by
    rw [hx_eq (n + 1) (le_refl _), hx_eq n (by omega), hx_eq (n - 1) (by omega),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    have hpt_sum : ∑ k ∈ Finset.range (n + 2),
        3 * ((n + 1 : ℤ) ^ 3 * xTerm (n + 1) k +
          (2 * (n : ℤ) + 1) * (7 * (n : ℤ) ^ 2 + 7 * n + 3) * xTerm n k +
          81 * (n : ℤ) ^ 3 * xTerm (n - 1) k) =
        ∑ k ∈ Finset.range (n + 2), (Gx n (k + 1) - Gx n k) :=
      Finset.sum_congr rfl fun k _ ↦ az_pointwise n k hn
    have htop : Gx n (n + 2) = 0 := by
      simp only [Gx]; exact iteF (by omega : ¬(1 ≤ n + 2 ∧ 3 * (n + 2) ≤ n + 1))
    have hbot : Gx n 0 = 0 := by simp [Gx]
    rw [hpt_sum, Finset.sum_range_sub (Gx n), htop, hbot, sub_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)

end Recurrences

end Papers.arxiv_2510_23298
