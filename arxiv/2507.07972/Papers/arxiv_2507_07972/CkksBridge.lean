module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Garimella, Austin Ebel, Brandon
   Reagen, "EinHops: Einsum Notation for Expressive Homomorphic Operations on RNS-CKKS Tensors",
   arXiv:2507.07972v1, https://arxiv.org/abs/2507.07972. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07972.Einsum
public import Papers.arxiv_2507_07972.Packing
public import Papers.arxiv_2507_07972.RnsCkks
public import Papers.arxiv_2507_07972.SlotOps
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Ring

/-!
# RNS-CKKS Ring-to-Slot Bridge for EinHops (Sections 2.1 and 4 of `arXiv:2507.07972v1`)

This module bridges the polynomial ring layer `RnsCkks` to the CKKS slot-space algorithm
`einHopsEval` in `Packing` / `SlotOps`:

- **Power-of-5 CKKS evaluation roots `ckksPow5Roots m`**: proves that for `M = 2^m`, the powers
  `5^j mod (4 * M)` (`j < M`) generate `M` pairwise conjugate-distinct roots of `X^(2M) + 1`,
  yielding the real-coefficient canonical embedding isomorphism
  `ckksPow5Equiv m : NegacyclicRing ℝ (2 * 2^m) ≃+* (Fin (2^m) → ℂ)`.
- **Galois-to-rotation equivalence (`main.tex:240`)**: proves that the negacyclic Galois
  automorphism `X ↦ X^(5^k)` (`rotUpRing m k`) corresponds under `ckksPow5Equiv m` to exact
  cyclic slot rotation `rotUp k`, and `rotDownRing m k` corresponds to `rotDown k`.
- **Ring-level EinHops evaluation (`einHopsRingEval`)**: lifts BSGS alignment, `rotSumDown`,
  `treeMul`, `rotSumUp`, and binary masking to operations in `NegacyclicRing ℝ (2 * 2^m)`,
  proving exact compatibility with `einHopsEval` and logical einsum semantics `evalEinsum`.
- **Ciphertext rotation, `Δ`-rounded integer encoding, and approximate rescaling**: connects
  key-switched `CkksCiphertext.galoisRotate`, `ckksEncodeInt`, and `ckksRescaleInt` to the
  power-of-5 CKKS slot layout with explicit `(2^m) / Δ` error bounds.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_07972

open Polynomial

/-! ### Power-of-5 Modular Arithmetic and Distinct Roots (`main.tex:227, 240`) -/

private theorem pow5_two_pow_mod (t : ℕ) :
    5 ^ 2 ^ t % 2 ^ (t + 3) = 1 + 2 ^ (t + 2) := by
  induction t with
  | zero => decide
  | succ t ih =>
      set q := 5 ^ 2 ^ t / 2 ^ (t + 3)
      have hdiv : 5 ^ 2 ^ t = q * 2 ^ (t + 3) + (1 + 2 ^ (t + 2)) := by
        have h := Nat.div_add_mod (5 ^ 2 ^ t) (2 ^ (t + 3))
        rw [ih, mul_comm (2 ^ (t + 3)) q] at h
        exact h.symm
      have hpow5 : 5 ^ 2 ^ (t + 1) = (5 ^ 2 ^ t) ^ 2 := by
        rw [pow_succ, pow_mul]
      have h2t3 : 2 ^ (t + 3) = 2 * 2 ^ (t + 2) := by rw [pow_succ]; ring
      have h2t4 : 2 ^ (t + 4) = 2 * 2 ^ (t + 3) := by rw [pow_succ]; ring
      have hexpand : 5 ^ 2 ^ (t + 1) =
          (1 + 2 ^ (t + 3)) +
            (q ^ 2 * 2 ^ (t + 2) + q * (1 + 2 ^ (t + 2)) + 2 ^ t) * 2 ^ (t + 4) := by
        rw [hpow5, hdiv]
        have ha : (2 ^ (t + 3)) ^ 2 = 2 ^ (t + 2) * 2 ^ (t + 4) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
        have hb : (2 ^ (t + 2)) ^ 2 = 2 ^ t * 2 ^ (t + 4) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
        calc (q * 2 ^ (t + 3) + (1 + 2 ^ (t + 2))) ^ 2
            = q ^ 2 * (2 ^ (t + 3)) ^ 2 +
                q * (1 + 2 ^ (t + 2)) * (2 * 2 ^ (t + 3)) +
                (1 + 2 * 2 ^ (t + 2) + (2 ^ (t + 2)) ^ 2) := by ring
          _ = q ^ 2 * (2 ^ (t + 2) * 2 ^ (t + 4)) +
                q * (1 + 2 ^ (t + 2)) * 2 ^ (t + 4) +
                (1 + 2 ^ (t + 3) + 2 ^ t * 2 ^ (t + 4)) := by rw [ha, hb, ← h2t4, ← h2t3]
          _ = (1 + 2 ^ (t + 3)) +
                (q ^ 2 * 2 ^ (t + 2) + q * (1 + 2 ^ (t + 2)) + 2 ^ t) * 2 ^ (t + 4) := by ring
      have hlt : 1 + 2 ^ (t + 3) < 2 ^ (t + 4) := by
        have hpos : 2 ≤ 2 ^ (t + 3) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (t + 3) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [hexpand, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private theorem pow5_mod_four_two_pow (m : ℕ) :
    5 ^ 2 ^ m % (4 * 2 ^ m) = 1 := by
  have h4m : 4 * 2 ^ m = 2 ^ (m + 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_comm]
  have h2m3 : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by rw [pow_succ]; ring
  have hdiv : 5 ^ 2 ^ m = 1 + (2 * (5 ^ 2 ^ m / 2 ^ (m + 3)) + 1) * 2 ^ (m + 2) := by
    have h := Nat.div_add_mod (5 ^ 2 ^ m) (2 ^ (m + 3))
    rw [pow5_two_pow_mod] at h
    calc 5 ^ 2 ^ m
        = 2 ^ (m + 3) * (5 ^ 2 ^ m / 2 ^ (m + 3)) + (1 + 2 ^ (m + 2)) := h.symm
      _ = 1 + (2 * (5 ^ 2 ^ m / 2 ^ (m + 3)) + 1) * 2 ^ (m + 2) := by rw [h2m3]; ring
  have hlt1 : 1 < 2 ^ (m + 2) := by
    calc 1 < 2 ^ 2 := by decide
      _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [h4m, hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1]

private theorem pow5_two_pow_odd_mod (t s : ℕ) (hs : s % 2 = 1) :
    (5 ^ 2 ^ t) ^ s % 2 ^ (t + 3) = 1 + 2 ^ (t + 2) := by
  obtain ⟨u, hu⟩ : ∃ u, s = 2 * u + 1 := ⟨s / 2, by omega⟩
  subst hu
  clear hs
  have hstep : ((1 + 2 ^ (t + 2)) ^ 2) % 2 ^ (t + 3) = 1 := by
    have hb : (2 ^ (t + 2)) ^ 2 = 2 ^ (t + 1) * 2 ^ (t + 3) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have h2t3 : 2 * 2 ^ (t + 2) = 2 ^ (t + 3) := by rw [pow_succ]; ring
    have hexp : (1 + 2 ^ (t + 2)) ^ 2 = 1 + (1 + 2 ^ (t + 1)) * 2 ^ (t + 3) := by
      calc (1 + 2 ^ (t + 2)) ^ 2
          = 1 + 2 * 2 ^ (t + 2) + (2 ^ (t + 2)) ^ 2 := by ring
        _ = 1 + 2 ^ (t + 3) + 2 ^ (t + 1) * 2 ^ (t + 3) := by rw [h2t3, hb]
        _ = 1 + (1 + 2 ^ (t + 1)) * 2 ^ (t + 3) := by ring
    have hlt1 : 1 < 2 ^ (t + 3) := by
      calc 1 < 2 ^ 3 := by decide
        _ ≤ 2 ^ (t + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hexp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1]
  have hbase : (5 ^ 2 ^ t) ≡ (1 + 2 ^ (t + 2)) [MOD 2 ^ (t + 3)] := by
    rw [Nat.ModEq, pow5_two_pow_mod]
    have hlt : 1 + 2 ^ (t + 2) < 2 ^ (t + 3) := by
      have h2t3 : 2 ^ (t + 3) = 2 * 2 ^ (t + 2) := by rw [pow_succ]; ring
      have hpos : 2 ≤ 2 ^ (t + 2) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact (Nat.mod_eq_of_lt hlt).symm
  have hsq : ((1 + 2 ^ (t + 2)) ^ 2) ^ u % 2 ^ (t + 3) = 1 % 2 ^ (t + 3) := by
    induction u with
    | zero => simp
    | succ u ihu =>
        rw [pow_succ, Nat.mul_mod, ihu, hstep, mul_one, Nat.mod_mod]
  have hmod : (5 ^ 2 ^ t) ^ (2 * u + 1) ≡ (1 + 2 ^ (t + 2)) ^ (2 * u + 1) [MOD 2 ^ (t + 3)] :=
    hbase.pow (2 * u + 1)
  rw [Nat.ModEq] at hmod
  rw [hmod, pow_add, pow_mul, pow_one, Nat.mul_mod, hsq]
  have hlt1 : 1 < 2 ^ (t + 3) := by
    calc 1 < 2 ^ 3 := by decide
      _ ≤ 2 ^ (t + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : 1 + 2 ^ (t + 2) < 2 ^ (t + 3) := by
    have h2t3 : 2 ^ (t + 3) = 2 * 2 ^ (t + 2) := by rw [pow_succ]; ring
    have hpos : 2 ≤ 2 ^ (t + 2) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [Nat.mod_eq_of_lt hlt1, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hlt]

private theorem exists_pow2_mul_odd :
    ∀ d : ℕ, 0 < d → ∃ t s : ℕ, d = 2 ^ t * s ∧ s % 2 = 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    by_cases hodd : d % 2 = 1
    · exact ⟨0, d, by simp, hodd⟩
    · have h2 : d / 2 < d := by omega
      have hpos : 0 < d / 2 := by omega
      obtain ⟨t, s, hds, hs⟩ := ih (d / 2) h2 hpos
      refine ⟨t + 1, s, ?_, hs⟩
      rw [pow_succ, mul_comm (2 ^ t) 2, mul_assoc, ← hds]
      omega

private theorem pow5_mod_four_two_pow_inj {m a b : ℕ}
    (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (hdvd : (4 * 2 ^ m : ℤ) ∣ ((5 ^ a : ℤ) - (5 ^ b : ℤ))) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have h4m : 4 * 2 ^ m = 2 ^ (m + 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_comm]
    have hdvd_nat : 2 ^ (m + 2) ∣ 5 ^ b - 5 ^ a := by
      have hle : 5 ^ a ≤ 5 ^ b := Nat.pow_le_pow_right (by omega) (le_of_lt hlt)
      have h1 : ((2 ^ (m + 2) : ℕ) : ℤ) = (4 * 2 ^ m : ℤ) := by
        rw [← h4m]; push_cast; rfl
      have h2 : ((5 ^ b - 5 ^ a : ℕ) : ℤ) = (5 ^ b : ℤ) - (5 ^ a : ℤ) := by
        rw [Nat.cast_sub hle]; push_cast; rfl
      have hdvd' : ((2 ^ (m + 2) : ℕ) : ℤ) ∣ ((5 ^ b - 5 ^ a : ℕ) : ℤ) := by
        rw [h1, h2]
        exact dvd_neg.mp (by simpa only [neg_sub] using hdvd)
      exact Int.ofNat_dvd.mp hdvd'
    have hsub : 5 ^ b - 5 ^ a = 5 ^ a * (5 ^ (b - a) - 1) := by
      have hb_eq : b = a + (b - a) := (Nat.add_sub_cancel' (le_of_lt hlt)).symm
      conv_lhs => rw [hb_eq, pow_add, ← Nat.mul_sub_one]
    rw [hsub] at hdvd_nat
    have hcop : Nat.Coprime (2 ^ (m + 2)) (5 ^ a) :=
      Nat.Coprime.pow (m + 2) a (by decide)
    have hdvd_d : 2 ^ (m + 2) ∣ 5 ^ (b - a) - 1 := hcop.dvd_of_dvd_mul_left hdvd_nat
    obtain ⟨t, s, hts, hs⟩ := exists_pow2_mul_odd (b - a) (by omega)
    have ht_lt : t < m := by
      by_contra hge
      have h1 : 2 ^ m ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (not_lt.mp hge)
      have hspos : 1 ≤ s := by omega
      have h2 : 2 ^ t ≤ 2 ^ t * s := Nat.le_mul_of_pos_right _ hspos
      omega
    have ht3 : 2 ^ (t + 3) ∣ 2 ^ (m + 2) :=
      Nat.pow_dvd_pow 2 (by omega)
    have hdvd_t : 2 ^ (t + 3) ∣ 5 ^ (b - a) - 1 := dvd_trans ht3 hdvd_d
    have hmod_one : 5 ^ (b - a) % 2 ^ (t + 3) = 1 := by
      obtain ⟨k, hk⟩ := hdvd_t
      have hge1 : 1 ≤ 5 ^ (b - a) := Nat.one_le_pow _ _ (by omega)
      have heq : 5 ^ (b - a) = 1 + k * 2 ^ (t + 3) := by
        rw [(Nat.sub_eq_iff_eq_add hge1).mp hk, mul_comm, add_comm]
      have hlt1 : 1 < 2 ^ (t + 3) := by
        calc 1 < 2 ^ 3 := by decide
          _ ≤ 2 ^ (t + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1]
    have hmod_pow : 5 ^ (b - a) % 2 ^ (t + 3) = 1 + 2 ^ (t + 2) := by
      rw [hts, pow_mul]
      exact pow5_two_pow_odd_mod t s hs
    rw [hmod_one] at hmod_pow
    have hpos : 0 < 2 ^ (t + 2) := Nat.two_pow_pos (t + 2)
    omega
  · rfl
  · exfalso
    have hdvd_rev : (4 * 2 ^ m : ℤ) ∣ ((5 ^ b : ℤ) - (5 ^ a : ℤ)) :=
      dvd_neg.mp (by simpa only [neg_sub] using hdvd)
    have h4m : 4 * 2 ^ m = 2 ^ (m + 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_comm]
    have hdvd_nat : 2 ^ (m + 2) ∣ 5 ^ a - 5 ^ b := by
      have hle : 5 ^ b ≤ 5 ^ a := Nat.pow_le_pow_right (by omega) (le_of_lt hgt)
      have h1 : ((2 ^ (m + 2) : ℕ) : ℤ) = (4 * 2 ^ m : ℤ) := by
        rw [← h4m]; push_cast; rfl
      have h2 : ((5 ^ a - 5 ^ b : ℕ) : ℤ) = (5 ^ a : ℤ) - (5 ^ b : ℤ) := by
        rw [Nat.cast_sub hle]; push_cast; rfl
      have hdvd' : ((2 ^ (m + 2) : ℕ) : ℤ) ∣ ((5 ^ a - 5 ^ b : ℕ) : ℤ) := by
        rw [h1, h2]
        exact dvd_neg.mp (by simpa only [neg_sub] using hdvd_rev)
      exact Int.ofNat_dvd.mp hdvd'
    have hsub : 5 ^ a - 5 ^ b = 5 ^ b * (5 ^ (a - b) - 1) := by
      have ha_eq : a = b + (a - b) := (Nat.add_sub_cancel' (le_of_lt hgt)).symm
      conv_lhs => rw [ha_eq, pow_add, ← Nat.mul_sub_one]
    rw [hsub] at hdvd_nat
    have hcop : Nat.Coprime (2 ^ (m + 2)) (5 ^ b) :=
      Nat.Coprime.pow (m + 2) b (by decide)
    have hdvd_d : 2 ^ (m + 2) ∣ 5 ^ (a - b) - 1 := hcop.dvd_of_dvd_mul_left hdvd_nat
    obtain ⟨t, s, hts, hs⟩ := exists_pow2_mul_odd (a - b) (by omega)
    have ht_lt : t < m := by
      by_contra hge
      have h1 : 2 ^ m ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (not_lt.mp hge)
      have hspos : 1 ≤ s := by omega
      have h2 : 2 ^ t ≤ 2 ^ t * s := Nat.le_mul_of_pos_right _ hspos
      omega
    have ht3 : 2 ^ (t + 3) ∣ 2 ^ (m + 2) :=
      Nat.pow_dvd_pow 2 (by omega)
    have hdvd_t : 2 ^ (t + 3) ∣ 5 ^ (a - b) - 1 := dvd_trans ht3 hdvd_d
    have hmod_one : 5 ^ (a - b) % 2 ^ (t + 3) = 1 := by
      obtain ⟨k, hk⟩ := hdvd_t
      have hge1 : 1 ≤ 5 ^ (a - b) := Nat.one_le_pow _ _ (by omega)
      have heq : 5 ^ (a - b) = 1 + k * 2 ^ (t + 3) := by
        rw [(Nat.sub_eq_iff_eq_add hge1).mp hk, mul_comm, add_comm]
      have hlt1 : 1 < 2 ^ (t + 3) := by
        calc 1 < 2 ^ 3 := by decide
          _ ≤ 2 ^ (t + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1]
    have hmod_pow : 5 ^ (a - b) % 2 ^ (t + 3) = 1 + 2 ^ (t + 2) := by
      rw [hts, pow_mul]
      exact pow5_two_pow_odd_mod t s hs
    rw [hmod_one] at hmod_pow
    have hpos : 0 < 2 ^ (t + 2) := Nat.two_pow_pos (t + 2)
    omega

private theorem pow5_add_pow5_not_dvd (m a b : ℕ) :
    ¬ ((4 * 2 ^ m : ℤ) ∣ ((5 ^ a : ℤ) + (5 ^ b : ℤ))) := by
  intro hdvd
  have h4 : (4 : ℤ) ∣ ((5 ^ a : ℤ) + (5 ^ b : ℤ)) :=
    dvd_trans (dvd_mul_right 4 (2 ^ m : ℤ)) hdvd
  have h4nat : 4 ∣ 5 ^ a + 5 ^ b := by
    have hz : ((4 : ℕ) : ℤ) ∣ ((5 ^ a + 5 ^ b : ℕ) : ℤ) := by
      push_cast
      exact h4
    exact Int.ofNat_dvd.mp hz
  have h5mod : ∀ k : ℕ, 5 ^ k % 4 = 1 := fun k ↦ by
    induction k with
    | zero => decide
    | succ k ihk => rw [pow_succ, Nat.mul_mod, ihk]
  have hmod2 : (5 ^ a + 5 ^ b) % 4 = 2 := by
    rw [Nat.add_mod, h5mod a, h5mod b]
  have hmod0 : (5 ^ a + 5 ^ b) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4nat
  omega

/-! ### Power-of-5 Canonical Embedding Isomorphism and Galois Rotations (`main.tex:227, 240`) -/

/-- Standard CKKS power-of-5 evaluation roots `ζ j = exp(I * π * 5^j / (2 * 2^m))` for
`j : Fin (2^m)` (`main.tex:227, 240`). -/
public noncomputable def ckksPow5Roots (m : ℕ) : Fin (2 ^ m) → ℂ :=
  fun j ↦ Complex.exp (Complex.I * Real.pi * ((5 ^ j.val : ℕ) : ℂ) / ((2 * 2 ^ m : ℕ) : ℂ))

/-- Each `ckksPow5Roots m j` is a `(2 * 2^m)`-th root of `-1` (`ζ^(2M) + 1 = 0`). -/
public theorem ckksPow5Roots_pow_add_one (m : ℕ) (j : Fin (2 ^ m)) :
    ckksPow5Roots m j ^ (2 * 2 ^ m) + 1 = 0 := by
  unfold ckksPow5Roots
  rw [← Complex.exp_nat_mul]
  have h2m0 : ((2 * 2 ^ m : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.two_pow_pos m))
  have harg : ((2 * 2 ^ m : ℕ) : ℂ) *
      (Complex.I * Real.pi * ((5 ^ j.val : ℕ) : ℂ) / ((2 * 2 ^ m : ℕ) : ℂ)) =
      ((5 ^ j.val : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    field_simp [h2m0]
  rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hodd : Odd (5 ^ j.val) := Odd.pow (by decide : Odd 5)
  rw [Odd.neg_one_pow hodd, neg_add_cancel]

private theorem ckksPow5_exp_eq_iff (m : ℕ) (A B : ℤ) :
    Complex.exp (Complex.I * Real.pi * (A : ℂ) / ((2 * 2 ^ m : ℕ) : ℂ)) =
      Complex.exp (Complex.I * Real.pi * (B : ℂ) / ((2 * 2 ^ m : ℕ) : ℂ)) ↔
      (4 * 2 ^ m : ℤ) ∣ (A - B) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  have h2m0 : ((2 * 2 ^ m : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.two_pow_pos m))
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    have hmul : Complex.I * Real.pi * (A : ℂ) =
        Complex.I * Real.pi * (B : ℂ) +
          (k : ℂ) * (4 * (2 ^ m : ℂ)) * (Complex.I * Real.pi) := by
      have h := congr_arg (· * ((2 * 2 ^ m : ℕ) : ℂ)) hk
      rw [div_mul_cancel₀ _ h2m0, add_mul, div_mul_cancel₀ _ h2m0] at h
      push_cast at h ⊢
      linear_combination h
    have hsub : ((A - B : ℤ) : ℂ) * (Complex.I * Real.pi) =
        ((k * (4 * 2 ^ m : ℤ) : ℤ) : ℂ) * (Complex.I * Real.pi) := by
      push_cast
      linear_combination hmul
    have hce : ((A - B : ℤ) : ℂ) = ((k * (4 * 2 ^ m : ℤ) : ℤ) : ℂ) :=
      mul_right_cancel₀ (mul_ne_zero Complex.I_ne_zero hpi0) hsub
    have hze : A - B = k * (4 * 2 ^ m : ℤ) := Int.cast_injective hce
    exact ⟨k, by rw [mul_comm, hze]⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hAB : (A : ℂ) - (B : ℂ) = (k : ℂ) * (4 * (2 ^ m : ℂ)) := by
      have hc := congr_arg (Int.cast (R := ℂ)) hk
      push_cast at hc ⊢
      linear_combination hc
    have h4 : ((2 * 2 ^ m : ℕ) : ℂ) = 2 * (2 ^ m : ℂ) := by push_cast; ring
    have h2m0' : (2 : ℂ) * (2 ^ m : ℂ) ≠ 0 := by rwa [← h4]
    rw [h4]
    calc Complex.I * Real.pi * (A : ℂ) / (2 * (2 ^ m : ℂ))
        = Complex.I * Real.pi * ((B : ℂ) + (k : ℂ) * (4 * (2 ^ m : ℂ))) /
            (2 * (2 ^ m : ℂ)) := by
          rw [eq_add_of_sub_eq hAB, add_comm]
      _ = Complex.I * Real.pi * (B : ℂ) / (2 * (2 ^ m : ℂ)) +
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [h2m0']; ring

/-- The `2 * 2^m` roots `{ckksPow5Roots m j, star (ckksPow5Roots m j)}` are pairwise distinct. -/
public theorem ckksPow5Roots_distinct (m : ℕ) :
    Function.Injective
      (Sum.elim (ckksPow5Roots m) (fun j ↦ star (ckksPow5Roots m j))) := by
  have hstar : ∀ j : Fin (2 ^ m),
      star (ckksPow5Roots m j) =
        Complex.exp (Complex.I * Real.pi * ((-(5 ^ j.val : ℤ) : ℤ) : ℂ) /
          ((2 * 2 ^ m : ℕ) : ℂ)) := fun j ↦ by
    unfold ckksPow5Roots
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    rw [map_div₀, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_natCast, map_natCast]
    push_cast
    ring
  rintro (a | a) (b | b) hab
  · simp only [Sum.elim_inl, ckksPow5Roots] at hab
    have hab' :
        Complex.exp (Complex.I * Real.pi * (((5 ^ a.val : ℕ) : ℤ) : ℂ) /
          ((2 * 2 ^ m : ℕ) : ℂ)) =
        Complex.exp (Complex.I * Real.pi * (((5 ^ b.val : ℕ) : ℤ) : ℂ) /
          ((2 * 2 ^ m : ℕ) : ℂ)) := by
      simpa only [Int.cast_natCast] using hab
    have hdvd := (ckksPow5_exp_eq_iff m ((5 ^ a.val : ℕ) : ℤ) ((5 ^ b.val : ℕ) : ℤ)).mp hab'
    push_cast at hdvd
    exact congr_arg Sum.inl (Fin.ext (pow5_mod_four_two_pow_inj a.isLt b.isLt hdvd))
  · simp only [Sum.elim_inl, Sum.elim_inr] at hab
    rw [hstar b, ckksPow5Roots] at hab
    have hab' :
        Complex.exp (Complex.I * Real.pi * (((5 ^ a.val : ℕ) : ℤ) : ℂ) /
          ((2 * 2 ^ m : ℕ) : ℂ)) =
        Complex.exp (Complex.I * Real.pi * ((-(5 ^ b.val : ℤ) : ℤ) : ℂ) /
          ((2 * 2 ^ m : ℕ) : ℂ)) := by
      simpa only [Int.cast_natCast] using hab
    have hdvd := (ckksPow5_exp_eq_iff m ((5 ^ a.val : ℕ) : ℤ) (-(5 ^ b.val : ℤ))).mp hab'
    push_cast at hdvd
    have hadd : (4 * 2 ^ m : ℤ) ∣ ((5 ^ a.val : ℤ) + (5 ^ b.val : ℤ)) := by
      simpa only [sub_neg_eq_add] using hdvd
    exact absurd hadd (pow5_add_pow5_not_dvd m a.val b.val)
  · simp only [Sum.elim_inr, Sum.elim_inl] at hab
    rw [hstar a, ckksPow5Roots] at hab
    have hab' :
        Complex.exp (Complex.I * Real.pi * ((-(5 ^ a.val : ℤ) : ℤ) : ℂ) /
          ((2 * 2 ^ m : ℕ) : ℂ)) =
        Complex.exp (Complex.I * Real.pi * (((5 ^ b.val : ℕ) : ℤ) : ℂ) /
          ((2 * 2 ^ m : ℕ) : ℂ)) := by
      simpa only [Int.cast_natCast] using hab
    have hdvd := (ckksPow5_exp_eq_iff m (-(5 ^ a.val : ℤ)) ((5 ^ b.val : ℕ) : ℤ)).mp hab'
    push_cast at hdvd
    have hadd : (4 * 2 ^ m : ℤ) ∣ ((5 ^ a.val : ℤ) + (5 ^ b.val : ℤ)) := by
      have hdvd' : (4 * 2 ^ m : ℤ) ∣ (-((5 ^ a.val : ℤ) + (5 ^ b.val : ℤ))) := by
        simpa only [neg_add, sub_eq_add_neg] using hdvd
      exact dvd_neg.mp hdvd'
    exact absurd hadd (pow5_add_pow5_not_dvd m a.val b.val)
  · simp only [Sum.elim_inr] at hab
    rw [hstar a, hstar b] at hab
    have hdvd := (ckksPow5_exp_eq_iff m (-(5 ^ a.val : ℤ)) (-(5 ^ b.val : ℤ))).mp hab
    have hdvd' : (4 * 2 ^ m : ℤ) ∣ ((5 ^ b.val : ℤ) - (5 ^ a.val : ℤ)) := by
      simpa only [sub_neg_eq_add, neg_add_eq_sub] using hdvd
    exact congr_arg Sum.inr (Fin.ext (pow5_mod_four_two_pow_inj b.isLt a.isLt hdvd').symm)

/-- Raising `ckksPow5Roots m j` to the `5^k` Galois exponent cyclically shifts the slot index by
`k mod (2^m)` (`(ckksPow5Roots m j)^(5^k) = ckksPow5Roots m ((j + k) mod 2^m)`). -/
public theorem ckksPow5Roots_pow_five (m : ℕ) (j : Fin (2 ^ m)) (k : ℕ) :
    ckksPow5Roots m j ^ (5 ^ k) =
      ckksPow5Roots m ⟨(j.val + k) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ := by
  unfold ckksPow5Roots
  rw [← Complex.exp_nat_mul]
  have hmul : ((5 ^ k : ℕ) : ℂ) *
      (Complex.I * Real.pi * ((5 ^ j.val : ℕ) : ℂ) / ((2 * 2 ^ m : ℕ) : ℂ)) =
      Complex.I * Real.pi * (((5 ^ (j.val + k) : ℤ) : ℤ) : ℂ) / ((2 * 2 ^ m : ℕ) : ℂ) := by
    rw [pow_add]
    push_cast
    ring
  rw [hmul]
  change _ = Complex.exp (Complex.I * Real.pi * (((5 ^ ((j.val + k) % 2 ^ m) : ℤ) : ℤ) : ℂ) /
    ((2 * 2 ^ m : ℕ) : ℂ))
  rw [ckksPow5_exp_eq_iff]
  have hdiv : (5 ^ (j.val + k) : ℤ) - (5 ^ ((j.val + k) % 2 ^ m) : ℤ) =
      (5 ^ ((j.val + k) % 2 ^ m) : ℤ) *
        ((5 ^ (2 ^ m) : ℤ) ^ ((j.val + k) / 2 ^ m) - 1) := by
    have heq : j.val + k = (j.val + k) % 2 ^ m + 2 ^ m * ((j.val + k) / 2 ^ m) :=
      calc j.val + k = 2 ^ m * ((j.val + k) / 2 ^ m) + (j.val + k) % 2 ^ m :=
            (Nat.div_add_mod _ _).symm
        _ = (j.val + k) % 2 ^ m + 2 ^ m * ((j.val + k) / 2 ^ m) := Nat.add_comm _ _
    conv_lhs => arg 1; rw [heq, pow_add, pow_mul]
    ring
  rw [hdiv]
  refine dvd_mul_of_dvd_right ?_ _
  have hpow5_1 : (4 * 2 ^ m : ℤ) ∣ ((5 ^ (2 ^ m) : ℤ) - 1) := by
    set q := 5 ^ 2 ^ m / (4 * 2 ^ m)
    have h := Nat.div_add_mod (5 ^ 2 ^ m) (4 * 2 ^ m)
    rw [pow5_mod_four_two_pow m] at h
    refine ⟨q, ?_⟩
    have hz : (5 ^ 2 ^ m : ℤ) = (4 * 2 ^ m : ℤ) * (q : ℤ) + 1 := by exact_mod_cast h.symm
    linarith
  exact dvd_trans hpow5_1 (sub_one_dvd_pow_sub_one (5 ^ (2 ^ m) : ℤ) ((j.val + k) / 2 ^ m))

/-- Real-coefficient CKKS canonical embedding ring isomorphism at the power-of-5 roots
`NegacyclicRing ℝ (2 * 2^m) ≃+* (Fin (2^m) → ℂ)` (`main.tex:227`). -/
public noncomputable def ckksPow5Equiv (m : ℕ) :
    NegacyclicRing ℝ (2 * 2 ^ m) ≃+* (Fin (2 ^ m) → ℂ) :=
  realSlotEquiv (Nat.two_pow_pos m) (ckksPow5Roots m)
    (ckksPow5Roots_pow_add_one m) (ckksPow5Roots_distinct m)

/-- Every power of `5` is odd (`5^k % 2 = 1`). -/
public theorem pow_five_odd (k : ℕ) : 5 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ihk => rw [pow_succ, Nat.mul_mod, ihk]

/-- Ring-level upward cyclic slot rotation by `k` slots via the Galois automorphism `X ↦ X^(5^k)`
on `NegacyclicRing ℝ (2 * 2^m)` (`main.tex:240`). -/
public noncomputable def rotUpRing (m k : ℕ) :
    NegacyclicRing ℝ (2 * 2 ^ m) →+* NegacyclicRing ℝ (2 * 2 ^ m) :=
  negacyclicGalois ℝ (2 * 2 ^ m) (5 ^ k) (pow_five_odd k)

/-- Ring-level downward cyclic slot rotation by `k` slots via the Galois automorphism
`X ↦ X^(5^(2^m - k % 2^m))` on `NegacyclicRing ℝ (2 * 2^m)`. -/
public noncomputable def rotDownRing (m k : ℕ) :
    NegacyclicRing ℝ (2 * 2 ^ m) →+* NegacyclicRing ℝ (2 * 2 ^ m) :=
  rotUpRing m (2 ^ m - k % 2 ^ m)

/-- **Galois-to-rotation equivalence (`rotUp`)** (`main.tex:240`):
applying `rotUpRing m k` (`negacyclicGalois` with `g = 5^k`) in the polynomial ring
`ℝ[X]/(X^(2*2^m) + 1)` corresponds under canonical decoding `ckksPow5Equiv m` to `rotUp k`. -/
public theorem ckksPow5Equiv_rotUpRing (m k : ℕ) (p : NegacyclicRing ℝ (2 * 2 ^ m)) :
    ckksPow5Equiv m (rotUpRing m k p) = rotUp k (ckksPow5Equiv m p) := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
  ext j
  rw [ckksPow5Equiv, realSlotEquiv_apply, realSlotEquiv_apply, rotUpRing,
    negacyclicGalois_mk, realSlotDecodeHom_mk, rotUp_apply, realSlotDecodeHom_mk,
    Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_comp,
    Polynomial.eval_pow, Polynomial.eval_X, ckksPow5Roots_pow_five]

/-- **Galois-to-rotation equivalence (`rotDown`)**:
applying `rotDownRing m k` in `ℝ[X]/(X^(2*2^m) + 1)` corresponds under `ckksPow5Equiv m`
to `rotDown k`. -/
public theorem ckksPow5Equiv_rotDownRing (m k : ℕ) (p : NegacyclicRing ℝ (2 * 2 ^ m)) :
    ckksPow5Equiv m (rotDownRing m k p) = rotDown k (ckksPow5Equiv m p) := by
  rw [rotDownRing, ckksPow5Equiv_rotUpRing]
  ext j
  rw [rotUp_apply, rotDown_apply]

/-! ### Ring-Level EinHops Execution Pipeline (`main.tex:418–496`) -/

/-- Ring-level logarithmic rotate-and-sum down (`rotSumDown` via Galois automorphisms). -/
public noncomputable def rotSumDownRing (m stride : ℕ) :
    ℕ → NegacyclicRing ℝ (2 * 2 ^ m) → NegacyclicRing ℝ (2 * 2 ^ m)
  | 0, p => p
  | e + 1, p =>
      let prev := rotSumDownRing m stride e p
      prev + rotDownRing m (2 ^ e * stride) prev

/-- `ckksPow5Equiv` intertwines `rotSumDownRing` and `rotSumDown`. -/
public theorem ckksPow5Equiv_rotSumDownRing (m stride : ℕ) :
    ∀ e p, ckksPow5Equiv m (rotSumDownRing m stride e p) =
      rotSumDown stride e (ckksPow5Equiv m p)
  | 0, _ => by rw [rotSumDownRing, rotSumDown_zero]
  | e + 1, p => by
      simp only [rotSumDownRing, rotSumDown_succ, map_add,
        ckksPow5Equiv_rotSumDownRing m stride e p, ckksPow5Equiv_rotDownRing]

/-- Ring-level logarithmic rotate-and-sum up (`rotSumUp` via Galois automorphisms). -/
public noncomputable def rotSumUpRing (m stride : ℕ) :
    ℕ → NegacyclicRing ℝ (2 * 2 ^ m) → NegacyclicRing ℝ (2 * 2 ^ m)
  | 0, p => p
  | e + 1, p =>
      let prev := rotSumUpRing m stride e p
      prev + rotUpRing m (2 ^ e * stride) prev

/-- `ckksPow5Equiv` intertwines `rotSumUpRing` and `rotSumUp`. -/
public theorem ckksPow5Equiv_rotSumUpRing (m stride : ℕ) :
    ∀ e p, ckksPow5Equiv m (rotSumUpRing m stride e p) =
      rotSumUp stride e (ckksPow5Equiv m p)
  | 0, _ => by rw [rotSumUpRing, rotSumUp_zero]
  | e + 1, p => by
      simp only [rotSumUpRing, rotSumUp_succ, map_add,
        ckksPow5Equiv_rotSumUpRing m stride e p, ckksPow5Equiv_rotUpRing]

/-- Ring-level BSGS matrix-vector product operating directly in `NegacyclicRing ℝ (2 * 2^m)`
by multiplying Galois-rotated plaintext polynomials with encoded pre-rotated diagonals
`(ckksPow5Equiv m).symm (bsgsDiag M n₁ g b)` (`main.tex:409, 432`). -/
public noncomputable def bsgsMatVecRing (m : ℕ)
    (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (n₁ n₂ : ℕ)
    (p : NegacyclicRing ℝ (2 * 2 ^ m)) : NegacyclicRing ℝ (2 * 2 ^ m) :=
  ∑ g : Fin n₂, rotUpRing m (g.val * n₁)
    (∑ b : Fin n₁,
      (ckksPow5Equiv m).symm (bsgsDiag M n₁ g.val b.val) * rotUpRing m b.val p)

/-- `ckksPow5Equiv` intertwines `bsgsMatVecRing` and `bsgsMatVec`. -/
public theorem ckksPow5Equiv_bsgsMatVecRing (m : ℕ)
    (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (n₁ n₂ : ℕ)
    (p : NegacyclicRing ℝ (2 * 2 ^ m)) :
    ckksPow5Equiv m (bsgsMatVecRing m M n₁ n₂ p) =
      bsgsMatVec M n₁ n₂ (ckksPow5Equiv m p) := by
  simp only [bsgsMatVecRing, bsgsMatVec_eq, map_sum, ckksPow5Equiv_rotUpRing, map_mul,
    RingEquiv.apply_symm_apply, rotUp_sum, rotUp_mul]

/-- Ring-level operand slot alignment (`nop` for suffix-aligned tensors, BSGS Galois permutation
otherwise). -/
public noncomputable def alignOperandRing {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂)
    (hpos₁ : ∀ a ∈ axes₁, 0 < dim a) (hpos₂ : ∀ a ∈ axes₂, 0 < dim a)
    {m : ℕ} (hfit : shapeProd dim axes₁ ≤ 2 ^ m) (n₁ n₂ : ℕ)
    (p : NegacyclicRing ℝ (2 * 2 ^ m)) : NegacyclicRing ℝ (2 * 2 ^ m) :=
  if axes₁ <:+ axes₂ then p
  else bsgsMatVecRing m
    (slotAlignMatrix (expandAlignSrc hsub hpos₁ hpos₂ hfit)) n₁ n₂ p

/-- `ckksPow5Equiv` intertwines `alignOperandRing` and `alignOperandSlots`. -/
public theorem ckksPow5Equiv_alignOperandRing {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂)
    (hpos₁ : ∀ a ∈ axes₁, 0 < dim a) (hpos₂ : ∀ a ∈ axes₂, 0 < dim a)
    {m : ℕ} (hfit : shapeProd dim axes₁ ≤ 2 ^ m) (n₁ n₂ : ℕ)
    (p : NegacyclicRing ℝ (2 * 2 ^ m)) :
    ckksPow5Equiv m (alignOperandRing hsub hpos₁ hpos₂ hfit n₁ n₂ p) =
      alignOperandSlots hsub hpos₁ hpos₂ hfit n₁ n₂ (ckksPow5Equiv m p) := by
  rw [alignOperandRing, alignOperandSlots_eq]
  split_ifs
  · rfl
  · exact ckksPow5Equiv_bsgsMatVecRing m _ n₁ n₂ p

/-- Ring-level multi-axis broadcast (`broadcastSlotsAxes` via `rotSumDownRing`). -/
public noncomputable def broadcastSlotsAxesRing {α : Type*} [DecidableEq α]
    (exp : α → ℕ) (axes : List α) (m : ℕ) :
    List α → NegacyclicRing ℝ (2 * 2 ^ m) → NegacyclicRing ℝ (2 * 2 ^ m)
  | [], p => p
  | a :: rest, p =>
      broadcastSlotsAxesRing exp axes m rest
        (rotSumDownRing m (axisStride (fun b ↦ 2 ^ exp b) axes a) (exp a) p)

/-- `ckksPow5Equiv` intertwines `broadcastSlotsAxesRing` and `broadcastSlotsAxes`. -/
public theorem ckksPow5Equiv_broadcastSlotsAxesRing {α : Type*} [DecidableEq α]
    (exp : α → ℕ) (axes : List α) (m : ℕ) :
    ∀ L p, ckksPow5Equiv m (broadcastSlotsAxesRing exp axes m L p) =
      broadcastSlotsAxes exp axes L (ckksPow5Equiv m p)
  | [], _ => by rw [broadcastSlotsAxesRing, broadcastSlotsAxes_nil]
  | a :: rest, p => by
      simp only [broadcastSlotsAxesRing, broadcastSlotsAxes_cons,
        ckksPow5Equiv_broadcastSlotsAxesRing exp axes m rest, ckksPow5Equiv_rotSumDownRing]

/-- Ring-level multi-axis contraction reduction (`reduceSlotsAxes` via `rotSumUpRing`). -/
public noncomputable def reduceSlotsAxesRing {α : Type*} [DecidableEq α]
    (exp : α → ℕ) (axes : List α) (m : ℕ) :
    List α → NegacyclicRing ℝ (2 * 2 ^ m) → NegacyclicRing ℝ (2 * 2 ^ m)
  | [], p => p
  | c :: rest, p =>
      rotSumUpRing m (axisStride (fun b ↦ 2 ^ exp b) axes c) (exp c)
        (reduceSlotsAxesRing exp axes m rest p)

/-- `ckksPow5Equiv` intertwines `reduceSlotsAxesRing` and `reduceSlotsAxes`. -/
public theorem ckksPow5Equiv_reduceSlotsAxesRing {α : Type*} [DecidableEq α]
    (exp : α → ℕ) (axes : List α) (m : ℕ) :
    ∀ C p, ckksPow5Equiv m (reduceSlotsAxesRing exp axes m C p) =
      reduceSlotsAxes exp axes C (ckksPow5Equiv m p)
  | [], _ => by rw [reduceSlotsAxesRing, reduceSlotsAxes_nil]
  | c :: rest, p => by
      simp only [reduceSlotsAxesRing, reduceSlotsAxes_cons,
        ckksPow5Equiv_rotSumUpRing, ckksPow5Equiv_reduceSlotsAxesRing exp axes m rest p]

/-- Balanced binary tree polynomial multiplication in any commutative semiring `R`. -/
public def treeMulRing {R : Type*} [CommSemiring R] : List R → R
  | [] => 1
  | [p] => p
  | p₁ :: p₂ :: rest =>
      let l := p₁ :: p₂ :: rest
      let half := l.length / 2
      have h1 : (l.take half).length < l.length := by
        rw [List.length_take]
        have : l.length ≥ 2 := by simp only [l, List.length_cons]; omega
        omega
      have h2 : (l.drop half).length < l.length := by
        rw [List.length_drop]
        have : l.length ≥ 2 := by simp only [l, List.length_cons]; omega
        omega
      treeMulRing (l.take half) * treeMulRing (l.drop half)
termination_by l => l.length

/-- `treeMulRing` computes `l.prod`. -/
public theorem treeMulRing_eq_list_prod {R : Type*} [CommSemiring R] :
    ∀ l : List R, treeMulRing l = l.prod := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    match l with
    | [] => simp only [treeMulRing, List.prod_nil]
    | [p] => simp only [treeMulRing, List.prod_singleton]
    | p₁ :: p₂ :: rest =>
        set L := p₁ :: p₂ :: rest with hL
        have hlenL : L.length = n := hlen
        have hge2 : 2 ≤ n := by rw [← hlenL, hL]; simp only [List.length_cons]; omega
        unfold treeMulRing
        dsimp only
        have hlt1 : (L.take (L.length / 2)).length < n := by rw [List.length_take, hlenL]; omega
        have hlt2 : (L.drop (L.length / 2)).length < n := by rw [List.length_drop, hlenL]; omega
        rw [ih _ hlt1 _ rfl, ih _ hlt2 _ rfl, ← List.prod_append, List.take_append_drop]

private theorem list_map_prod_ofFn {R T : Type*} [CommSemiring R] [CommSemiring T] {S k : ℕ}
    (f : R →+* (Fin S → T)) (ps : Fin k → R) :
    f (treeMulRing (List.ofFn ps)) = treeMul (List.ofFn fun r ↦ f (ps r)) := by
  rw [treeMulRing_eq_list_prod, treeMul_eq_list_prod, map_list_prod, List.map_ofFn]
  rfl

/-- **Ring-Level End-to-End EinHops Pipeline** (`main.tex:216–245, 481–496`):
executes EinHops directly in the CKKS polynomial quotient ring `NegacyclicRing ℝ (2 * 2^m)`
using ring additions, ring multiplications, encoded plaintext masks/diagonals, and Galois
automorphisms `X ↦ X^(5^k)`. -/
public noncomputable def einHopsRingEval {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (exp : α → ℕ) (m n₁ n₂ : ℕ)
    (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes spec) ≤ 2 ^ m)
    (hfit_ops : ∀ r, shapeProd (fun a ↦ 2 ^ exp a) (spec.opAxes r) ≤ 2 ^ m)
    (inputs : Fin k → NegacyclicRing ℝ (2 * 2 ^ m)) :
    NegacyclicRing ℝ (2 * 2 ^ m) :=
  let padDim := fun a ↦ 2 ^ exp a
  let hpos : ∀ a, 0 < padDim a := fun a ↦ Nat.two_pow_pos (exp a)
  let aligned : Fin k → NegacyclicRing ℝ (2 * 2 ^ m) := fun r ↦
    alignOperandRing (opAxes_subset_broadcast spec r)
      (fun a _ ↦ hpos a) (fun a _ ↦ hpos a) (hfit_ops r) n₁ n₂ (inputs r)
  let broadcasted : Fin k → NegacyclicRing ℝ (2 * 2 ^ m) := fun r ↦
    broadcastSlotsAxesRing exp (broadcastAxes spec) m (missingAxes spec r) (aligned r)
  let prodRing : NegacyclicRing ℝ (2 * 2 ^ m) := treeMulRing (List.ofFn broadcasted)
  let reduced : NegacyclicRing ℝ (2 * 2 ^ m) :=
    reduceSlotsAxesRing exp (broadcastAxes spec) m (contractAxes spec) prodRing
  let dedupOut : NegacyclicRing ℝ (2 * 2 ^ m) :=
    if (contractAxes spec).isEmpty then reduced
    else
      (ckksPow5Equiv m).symm (outputMask (R := ℂ) (shapeProd padDim spec.outAxes.dedup)) * reduced
  if spec.outAxes.Nodup then dedupOut
  else
    bsgsMatVecRing m
      (slotAlignMatrix (expandAlignSrc (fun _ h ↦ List.mem_dedup.mp h)
        (fun a _ ↦ hpos a) (fun a _ ↦ hpos a)
        (le_trans (shapeProd_outAxes_dedup_le_broadcast spec exp) hfit)))
      n₁ n₂ dedupOut

/-- Canonical decoding `ckksPow5Equiv m` commutes with the entire EinHops pipeline:
ring-level execution `einHopsRingEval` equals slot-space execution `einHopsEval` on decoded slots
(`main.tex:227, 240, 481–496`). -/
public theorem ckksPow5Equiv_einHopsRingEval {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (exp : α → ℕ) (m n₁ n₂ : ℕ)
    (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes spec) ≤ 2 ^ m)
    (hfit_ops : ∀ r, shapeProd (fun a ↦ 2 ^ exp a) (spec.opAxes r) ≤ 2 ^ m)
    (inputs : Fin k → NegacyclicRing ℝ (2 * 2 ^ m)) :
    ckksPow5Equiv m (einHopsRingEval spec exp m n₁ n₂ hfit hfit_ops inputs) =
      einHopsEval spec exp m n₁ n₂ hfit hfit_ops (fun r ↦ ckksPow5Equiv m (inputs r)) := by
  rw [einHopsRingEval, einHopsEval_eq]
  dsimp only
  have h1 : (fun r ↦ ckksPow5Equiv m
      (broadcastSlotsAxesRing exp (broadcastAxes spec) m (missingAxes spec r)
        (alignOperandRing (opAxes_subset_broadcast spec r)
          (fun a _ ↦ Nat.two_pow_pos (exp a)) (fun a _ ↦ Nat.two_pow_pos (exp a))
          (hfit_ops r) n₁ n₂ (inputs r)))) =
      fun r ↦ broadcastSlotsAxes exp (broadcastAxes spec) (missingAxes spec r)
        (alignOperandSlots (opAxes_subset_broadcast spec r)
          (fun a _ ↦ Nat.two_pow_pos (exp a)) (fun a _ ↦ Nat.two_pow_pos (exp a))
          (hfit_ops r) n₁ n₂ (ckksPow5Equiv m (inputs r))) := by
    ext r i
    rw [ckksPow5Equiv_broadcastSlotsAxesRing, ckksPow5Equiv_alignOperandRing]
  have hmul : ckksPow5Equiv m (treeMulRing (List.ofFn fun r ↦
      broadcastSlotsAxesRing exp (broadcastAxes spec) m (missingAxes spec r)
        (alignOperandRing (opAxes_subset_broadcast spec r)
          (fun a _ ↦ Nat.two_pow_pos (exp a)) (fun a _ ↦ Nat.two_pow_pos (exp a))
          (hfit_ops r) n₁ n₂ (inputs r)))) =
      treeMul (List.ofFn fun r ↦
        broadcastSlotsAxes exp (broadcastAxes spec) (missingAxes spec r)
          (alignOperandSlots (opAxes_subset_broadcast spec r)
            (fun a _ ↦ Nat.two_pow_pos (exp a)) (fun a _ ↦ Nat.two_pow_pos (exp a))
            (hfit_ops r) n₁ n₂ (ckksPow5Equiv m (inputs r)))) := by
    change (ckksPow5Equiv m).toRingHom (treeMulRing _) = _
    rw [list_map_prod_ofFn]
    change treeMul (List.ofFn fun r ↦ ckksPow5Equiv m _) = _
    rw [h1]
  have hred : ckksPow5Equiv m (reduceSlotsAxesRing exp (broadcastAxes spec) m (contractAxes spec)
      (treeMulRing (List.ofFn fun r ↦
        broadcastSlotsAxesRing exp (broadcastAxes spec) m (missingAxes spec r)
          (alignOperandRing (opAxes_subset_broadcast spec r)
            (fun a _ ↦ Nat.two_pow_pos (exp a)) (fun a _ ↦ Nat.two_pow_pos (exp a))
            (hfit_ops r) n₁ n₂ (inputs r))))) =
      reduceSlotsAxes exp (broadcastAxes spec) (contractAxes spec)
        (treeMul (List.ofFn fun r ↦
          broadcastSlotsAxes exp (broadcastAxes spec) (missingAxes spec r)
            (alignOperandSlots (opAxes_subset_broadcast spec r)
              (fun a _ ↦ Nat.two_pow_pos (exp a)) (fun a _ ↦ Nat.two_pow_pos (exp a))
              (hfit_ops r) n₁ n₂ (ckksPow5Equiv m (inputs r))))) := by
    rw [ckksPow5Equiv_reduceSlotsAxesRing, hmul]
  have hdedup : ckksPow5Equiv m (if (contractAxes spec).isEmpty then
        reduceSlotsAxesRing exp (broadcastAxes spec) m (contractAxes spec)
          (treeMulRing (List.ofFn fun r ↦
            broadcastSlotsAxesRing exp (broadcastAxes spec) m (missingAxes spec r)
              (alignOperandRing (opAxes_subset_broadcast spec r)
                (fun a _ ↦ Nat.two_pow_pos (exp a)) (fun a _ ↦ Nat.two_pow_pos (exp a))
                (hfit_ops r) n₁ n₂ (inputs r))))
      else
        (ckksPow5Equiv m).symm
          (outputMask (shapeProd (fun a ↦ 2 ^ exp a) spec.outAxes.dedup)) *
          reduceSlotsAxesRing exp (broadcastAxes spec) m (contractAxes spec)
            (treeMulRing (List.ofFn fun r ↦
              broadcastSlotsAxesRing exp (broadcastAxes spec) m (missingAxes spec r)
                (alignOperandRing (opAxes_subset_broadcast spec r)
                  (fun a _ ↦ Nat.two_pow_pos (exp a)) (fun a _ ↦ Nat.two_pow_pos (exp a))
                  (hfit_ops r) n₁ n₂ (inputs r))))) =
      if (contractAxes spec).isEmpty then
        reduceSlotsAxes exp (broadcastAxes spec) (contractAxes spec)
          (treeMul (List.ofFn fun r ↦
            broadcastSlotsAxes exp (broadcastAxes spec) (missingAxes spec r)
              (alignOperandSlots (opAxes_subset_broadcast spec r)
                (fun a _ ↦ Nat.two_pow_pos (exp a)) (fun a _ ↦ Nat.two_pow_pos (exp a))
                (hfit_ops r) n₁ n₂ (ckksPow5Equiv m (inputs r)))))
      else
        outputMask (shapeProd (fun a ↦ 2 ^ exp a) spec.outAxes.dedup) *
          reduceSlotsAxes exp (broadcastAxes spec) (contractAxes spec)
            (treeMul (List.ofFn fun r ↦
              broadcastSlotsAxes exp (broadcastAxes spec) (missingAxes spec r)
                (alignOperandSlots (opAxes_subset_broadcast spec r)
                  (fun a _ ↦ Nat.two_pow_pos (exp a)) (fun a _ ↦ Nat.two_pow_pos (exp a))
                  (hfit_ops r) n₁ n₂ (ckksPow5Equiv m (inputs r))))) := by
    by_cases he : (contractAxes spec).isEmpty = true
    · rw [ite_eq_left he, ite_eq_left he, hred]
    · rw [ite_eq_right he, ite_eq_right he, map_mul, RingEquiv.apply_symm_apply, hred]
  by_cases hnd : spec.outAxes.Nodup
  · rw [ite_eq_left hnd, ite_eq_left hnd]
    exact hdedup
  · rw [ite_eq_right hnd, ite_eq_right hnd, ckksPow5Equiv_bsgsMatVecRing, hdedup]

/-- **End-to-End CKKS Ring-Level EinHops Correctness** (`main.tex:185, 227, 240, 481–496`):
encoding zero-padded row-major packed operands via `(ckksPow5Equiv m).symm` into
`ℝ[X]/(X^(2*2^m) + 1)`, running `einHopsRingEval`, and decoding via `ckksPow5Equiv m` produces the
exact packed einsum result `evalEinsum spec dim ops`. -/
public theorem ckksPow5Equiv_einHopsRingEval_correct {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (spec : EinsumSpec α k) {dim : α → ℕ} (exp : α → ℕ)
    (hpad : ∀ a, dim a ≤ 2 ^ exp a) {m n₁ n₂ : ℕ}
    (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes spec) ≤ 2 ^ m)
    (hfit_ops : ∀ r, shapeProd (fun a ↦ 2 ^ exp a) (spec.opAxes r) ≤ 2 ^ m)
    (hbsgs : 2 ^ m ≤ n₁ * n₂)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) ℂ) :
    ckksPow5Equiv m (einHopsRingEval spec exp m n₁ n₂ hfit hfit_ops
        (fun r ↦ (ckksPow5Equiv m).symm
          (packTensor (fun a _ ↦ Nat.two_pow_pos (exp a)) (zeroPadTensor (ops r))))) =
      packTensor (fun a _ ↦ Nat.two_pow_pos (exp a)) (zeroPadTensor (evalEinsum spec dim ops)) := by
  rw [ckksPow5Equiv_einHopsRingEval]
  simp_rw [RingEquiv.apply_symm_apply]
  exact einHopsEval_correct hk spec exp hpad hfit hfit_ops hbsgs ops

/-- Logical tensor extraction from `ckksPow5Equiv m (einHopsRingEval ...)`. -/
public theorem ckksPow5Equiv_einHopsRingEval_unpack {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (spec : EinsumSpec α k) {dim : α → ℕ} (exp : α → ℕ)
    (hpad : ∀ a, dim a ≤ 2 ^ exp a) {m n₁ n₂ : ℕ}
    (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes spec) ≤ 2 ^ m)
    (hfit_ops : ∀ r, shapeProd (fun a ↦ 2 ^ exp a) (spec.opAxes r) ≤ 2 ^ m)
    (hfit_out : shapeProd (fun a ↦ 2 ^ exp a) spec.outAxes ≤ 2 ^ m)
    (hbsgs : 2 ^ m ≤ n₁ * n₂)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) ℂ)
    (y : PosVal dim spec.outAxes) :
    unpackTensor (fun a _ ↦ Nat.two_pow_pos (exp a)) hfit_out
        (ckksPow5Equiv m (einHopsRingEval spec exp m n₁ n₂ hfit hfit_ops
          (fun r ↦ (ckksPow5Equiv m).symm
            (packTensor (fun a _ ↦ Nat.two_pow_pos (exp a)) (zeroPadTensor (ops r))))))
        (embedPos hpad y) =
      evalEinsum spec dim ops y := by
  rw [ckksPow5Equiv_einHopsRingEval_correct hk spec exp hpad hfit hfit_ops hbsgs ops,
    unpackTensor_packTensor, zeroPadTensor_embedPos hpad]

/-! ### Ciphertext Rotation, `Δ`-Rounded Encoding, and Rescaling Error Bounds -/

/-- Decrypted slot semantics of key-switched CKKS Galois rotation with generator `5^k`:
decrypting and decoding `ct.galoisRotate (5^k)` equals `rotUp k` of the decrypted slots plus the
decoded key-switching noise (`main.tex:240`). -/
public theorem ckksDecrypt_galoisRotatePow5 {m L : ℕ} (k : ℕ)
    (s : NegacyclicRing ℝ (2 * 2 ^ m))
    (ct : CkksCiphertext (NegacyclicRing ℝ (2 * 2 ^ m)))
    (decomp B e_rk : Fin L → NegacyclicRing ℝ (2 * 2 ^ m))
    (rk : Fin L → CkksCiphertext (NegacyclicRing ℝ (2 * 2 ^ m)))
    (hdecomp : ∑ i : Fin L, decomp i * B i = rotUpRing m k ct.a)
    (hrk : ∀ i : Fin L, ckksDecrypt s (rk i) = B i * rotUpRing m k s + e_rk i) :
    ckksPow5Equiv m (ckksDecrypt s (ct.galoisRotate (5 ^ k) (pow_five_odd k) decomp rk)) =
      rotUp k (ckksPow5Equiv m (ckksDecrypt s ct)) +
        ckksPow5Equiv m (∑ i : Fin L, decomp i * e_rk i) := by
  rw [ckksDecrypt_galoisRotate (5 ^ k) (pow_five_odd k) s ct decomp B e_rk rk hdecomp hrk,
    map_add]
  congr 1
  exact ckksPow5Equiv_rotUpRing m k (ckksDecrypt s ct)

/-- Encoding a packed tensor with CKKS scaling factor `Δ > 0` and integer coefficient rounding
recovers the packed zero-padded tensor up to at most `2^m / Δ` per slot (`main.tex:228`). -/
public theorem ckksEncodeInt_packTensor_error {α : Type*} {dim padDim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < padDim a) (m : ℕ) {Δ : ℝ} (hΔ : 0 < Δ)
    (T : Tensor dim axes ℂ) (j : Fin (2 ^ m)) :
    let v := packTensor (S := 2 ^ m) hpos (zeroPadTensor (padDim := padDim) T)
    ‖ckksDecodeScaled (ckksPow5Roots m) Δ
        (ckksEncodeInt (Nat.two_pow_pos m) (ckksPow5Roots m)
          (ckksPow5Roots_pow_add_one m) (ckksPow5Roots_distinct m) Δ v) j - v j‖ ≤
      ((2 ^ m : ℕ) : ℝ) / Δ :=
  ckksDecodeScaled_encodeInt_error (Nat.two_pow_pos m) (ckksPow5Roots m)
    (ckksPow5Roots_pow_add_one m) (ckksPow5Roots_distinct m) hΔ _ j

/-- Approximate CKKS rescaling at power-of-5 roots (`main.tex:245`):
rescaling an integer polynomial of degree `< 2 * 2^m` by an RNS modulus `q > 0` at scale `Δ > 0`
matches division by `Δ * q` within `2^m / Δ` per slot. -/
public theorem ckksDecodeScaled_rescaleInt_pow5 {m q : ℕ} (hq : 0 < q)
    {Δ : ℝ} (hΔ : 0 < Δ) (p : ℤ[X]) (hp : p.natDegree < 2 * 2 ^ m) (j : Fin (2 ^ m)) :
    ‖ckksDecodeScaled (ckksPow5Roots m) Δ (ckksRescaleInt q p) j -
        ((Δ : ℂ) * (q : ℂ))⁻¹ * ((p.map (algebraMap ℤ ℂ)).eval (ckksPow5Roots m j))‖ ≤
      ((2 ^ m : ℕ) : ℝ) / Δ :=
  ckksDecodeScaled_rescaleInt_error (Nat.two_pow_pos m) hq (ckksPow5Roots m)
    (ckksPow5Roots_pow_add_one m) hΔ p hp j

/-- Joint non-vacuity witness for `CkksBridge`:
for `m = 4` (`16` slots, negacyclic ring `ℝ[X]/(X^32 + 1)`), `ckksPow5Equiv 4` is bijective,
`einHopsRingEval` computes the trace of a `4 × 4` matrix via ring operations and Galois
automorphisms `X ↦ X^(5^k)`, and integer-rounded encoding at `Δ = 2^20` achieves slot error at
most `16 / 2^20`. -/
public theorem ckksBridge_nonvacuity :
    let exp : Char → ℕ := fun _ ↦ 2
    let spec : EinsumSpec Char 1 :=
      { opAxes := fun _ ↦ ['i', 'i']
        outAxes := []
        outAxes_subset := fun _ ha ↦ absurd ha List.not_mem_nil }
    Function.Bijective (ckksPow5Equiv 4) ∧
      (∀ (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes spec) ≤ 2 ^ 4)
         (hfit_ops : ∀ r, shapeProd (fun a ↦ 2 ^ exp a) (spec.opAxes r) ≤ 2 ^ 4),
        let dim : Char → ℕ := fun _ ↦ 4
        let M : Matrix (Fin 4) (Fin 4) ℂ :=
          Matrix.of fun i j ↦ ((4 * i.val + j.val + 1 : ℕ) : ℂ)
        let T : Tensor dim ['i', 'i'] ℂ := fun x ↦ M (x 0) (x 1)
        let inRing := fun (_ : Fin 1) ↦ (ckksPow5Equiv 4).symm
          (packTensor (fun _ _ ↦ Nat.two_pow_pos 2) (zeroPadTensor T))
        let outRing := einHopsRingEval spec exp 4 4 4 hfit hfit_ops inRing
        unpackTensor (axes := spec.outAxes) (fun _ _ ↦ Nat.two_pow_pos 2)
          (by decide) (ckksPow5Equiv 4 outRing) (fun k ↦ Fin.elim0 k) = Matrix.trace M) ∧
      (∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin (2 ^ 4)),
        let dim : Char → ℕ := fun _ ↦ 4
        let T : Tensor dim ['i', 'i'] ℂ := fun x ↦ M (x 0) (x 1)
        let v := packTensor (S := 2 ^ 4) (fun _ _ ↦ by decide)
          (zeroPadTensor (padDim := fun _ ↦ 4) T)
        ‖ckksDecodeScaled (ckksPow5Roots 4) (2 ^ 20)
            (ckksEncodeInt (Nat.two_pow_pos 4) (ckksPow5Roots 4)
              (ckksPow5Roots_pow_add_one 4) (ckksPow5Roots_distinct 4) (2 ^ 20) v) j - v j‖ ≤
          ((2 ^ 4 : ℕ) : ℝ) / (2 ^ 20)) := by
  dsimp only
  refine ⟨(ckksPow5Equiv 4).bijective, ?_, ?_⟩
  · intro hfit hfit_ops
    let dim : Char → ℕ := fun _ ↦ 4
    let exp : Char → ℕ := fun _ ↦ 2
    let spec : EinsumSpec Char 1 :=
      { opAxes := fun _ ↦ ['i', 'i']
        outAxes := []
        outAxes_subset := fun _ ha ↦ absurd ha List.not_mem_nil }
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun i j ↦ ((4 * i.val + j.val + 1 : ℕ) : ℂ)
    let T : Tensor dim (spec.opAxes 0) ℂ := fun x ↦ M (x 0) (x 1)
    have hpad : ∀ a, dim a ≤ 2 ^ exp a := fun _ ↦ le_refl 4
    have h1 := ckksPow5Equiv_einHopsRingEval_unpack (by decide : 1 ≤ 1) spec exp hpad
      hfit hfit_ops (by decide) (by decide : 2 ^ 4 ≤ 4 * 4)
      (fun _ ↦ T) (fun k : Fin spec.outAxes.length ↦ Fin.elim0 k)
    have hemb : embedPos hpad (fun k : Fin spec.outAxes.length ↦
        (Fin.elim0 k : Fin (dim spec.outAxes[k]))) =
        (fun k : Fin spec.outAxes.length ↦ Fin.elim0 k) := by
      ext k; exact Fin.elim0 k
    rw [hemb] at h1
    refine h1.trans ?_
    have hcons : PosVal.Consistent (fun k : Fin spec.outAxes.length ↦
        (Fin.elim0 k : Fin (dim spec.outAxes[k]))) :=
      PosVal.consistent_of_nodup (by decide : ([] : List Char).Nodup) _
    have hev := evalEinsum_apply_of_consistent spec dim (fun _ ↦ T) hcons
    rw [hev]
    have hC : contractAxes spec = ['i'] := by rw [contractAxes_eq, allAxes_eq]; decide
    have hCi : (contractAxes spec)[(⟨0, by rw [hC]; decide⟩ :
        Fin (contractAxes spec).length)] = 'i' := by
      simp only [Fin.getElem_fin, hC, List.getElem_cons_zero]
    let e : Fin 4 ≃ PosVal dim (contractAxes spec) :=
      { toFun := fun i t ↦ Fin.cast (by
          have ht : t.val = 0 :=
            Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq t.isLt (congrArg List.length hC))
          have h0 : t = ⟨0, by rw [hC]; decide⟩ := Fin.ext ht
          rw [h0, hCi]) i
        invFun := fun c ↦ Fin.cast (by rw [hCi]) (c ⟨0, by rw [hC]; decide⟩)
        left_inv := fun i ↦ Fin.ext rfl
        right_inv := fun c ↦ by
          ext t
          have ht : t.val = 0 :=
            Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq t.isLt (congrArg List.length hC))
          have h0 : t = ⟨0, by rw [hC]; decide⟩ := Fin.ext ht
          subst h0
          rfl }
    rw [← Equiv.sum_comp e]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.prod_univ_one]
    dsimp only [T]
    let jc := findAxisPos (contractAxes spec) 'i' (by rw [hC]; decide)
    have h0 : (restrictPos (opAxes_subset_broadcast spec 0)
        (joinPos (e i) (restrictPos (fun _ h ↦ List.mem_dedup.mp h) fun k ↦ Fin.elim0 k))
        ⟨0, by decide⟩).val = i.val := by
      have hj := restrictPos_joinPos_left (broadcastAxes_nodup spec)
        (opAxes_subset_broadcast spec 0) (e i)
        (restrictPos (fun _ h ↦ List.mem_dedup.mp h) fun k ↦ Fin.elim0 k)
        ⟨0, by decide⟩ jc (by rw [getElem_findAxisPos]; rfl)
      exact hj.trans (by simp only [e, Equiv.coe_fn_mk, Fin.val_cast])
    have h1' : (restrictPos (opAxes_subset_broadcast spec 0)
        (joinPos (e i) (restrictPos (fun _ h ↦ List.mem_dedup.mp h) fun k ↦ Fin.elim0 k))
        ⟨1, by decide⟩).val = i.val := by
      have hj := restrictPos_joinPos_left (broadcastAxes_nodup spec)
        (opAxes_subset_broadcast spec 0) (e i)
        (restrictPos (fun _ h ↦ List.mem_dedup.mp h) fun k ↦ Fin.elim0 k)
        ⟨1, by decide⟩ jc (by rw [getElem_findAxisPos]; rfl)
      exact hj.trans (by simp only [e, Equiv.coe_fn_mk, Fin.val_cast])
    congr 1
    · exact Fin.ext h0
    · exact Fin.ext h1'
  · intro M j
    exact ckksEncodeInt_packTensor_error (fun _ _ ↦ by decide) 4
      (by norm_num : (0 : ℝ) < 2 ^ 20) _ j

attribute [nolint defsWithUnderscore]
  ckksPow5Roots ckksPow5Equiv rotUpRing rotDownRing rotSumDownRing rotSumUpRing bsgsMatVecRing
  alignOperandRing broadcastSlotsAxesRing reduceSlotsAxesRing treeMulRing einHopsRingEval

end Papers.arxiv_2507_07972
