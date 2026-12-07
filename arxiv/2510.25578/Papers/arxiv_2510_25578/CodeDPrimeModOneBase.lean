module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25578.CodeDPrimeBase

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2510_25578.Partitions

/-!
# Table Definitions and Arithmetic for `C_{D'}` when `ℓ ≡ 1 (mod p)` (`Th2(1)–(2)`)

Defines the Table 1 and Table 2 integer/natural-number weights and frequencies
(`d2Case{1,2}{Weight,Freq}`), proves their `ℂ`/`Real.sqrt` companion identities, positivity, and
pairwise distinctness (`weights_distinct_definingSetD2_{case1,case2}`) unconditionally for all
valid $(p, \ell, k)$ with $\ell \equiv 1 \pmod p$.

## Source correspondence

* `main.tex`: Section 4, Theorem 2(1)–(2), Tables 8–9 (L1202–1259, L1344–1410).
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 1. Table 1 and Table 2 Weights and Frequencies -/

section TableDefinitions

/-- Signed integer expressions for the eight nonzero weights $w_1, \dots, w_8$ in Table 1
($\ell \equiv 1 \pmod p$, $p \equiv 1 \pmod 4$). -/
def d2Case1WeightInt (p ℓ k : ℕ) (ε : ℤ) (i : Fin 8) : ℤ :=
  let b : ℤ := (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1)
  let σ : ℤ := ε * spsDivP p ℓ k; let pe : ℤ := (p : ℤ) ^ eTot ℓ k
  let pe1 : ℤ := (p : ℤ) ^ (eTot ℓ k - 1); let pr : ℤ := (p : ℤ) ^ eHalf ℓ k
  let N : ℤ := (expN p ℓ k : ℤ); let s : ℤ := (sParam p ℓ k : ℤ)
  let p1 : ℤ := (p : ℤ) - 1; let l1 : ℤ := (ℓ : ℤ) - 1
  match i with
  | 0 => b | 1 => b + σ * (pe1 * p1 ^ 2 + pr * p1 - 2 * l1 * s * pr * p1)
  | 2 => b + σ * (pe1 * p1 ^ 2 - 2 * l1 * s * pr * p1)
  | 3 => b + σ * (pe * p1 - 2 * l1 * N * ((p : ℤ) + 1))
  | 4 => b + σ * (pe * p1 - 2 * l1 * N * p1)
  | 5 => b + σ * (pe1 * p1 ^ 2 - 2 * pr - 2 * l1 * s * (pr * p1 - ((p : ℤ) + 1)))
  | 6 => b + σ * (pe1 * p1 ^ 2 - 2 * l1 * s * (pr * p1 - ((p : ℤ) + 1)))
  | 7 => b + σ * (pe1 * p1 ^ 2 - 2 * l1 * N * p1)

/-- Applied unfolding lemma for `d2Case1WeightInt`. -/
theorem d2Case1WeightInt_apply (p ℓ k : ℕ) (ε : ℤ) (i : Fin 8) :
    d2Case1WeightInt p ℓ k ε i =
      let b : ℤ := (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1)
      let σ : ℤ := ε * spsDivP p ℓ k; let pe : ℤ := (p : ℤ) ^ eTot ℓ k
      let pe1 : ℤ := (p : ℤ) ^ (eTot ℓ k - 1); let pr : ℤ := (p : ℤ) ^ eHalf ℓ k
      let N : ℤ := (expN p ℓ k : ℤ); let s : ℤ := (sParam p ℓ k : ℤ)
      let p1 : ℤ := (p : ℤ) - 1; let l1 : ℤ := (ℓ : ℤ) - 1
      match i with
      | 0 => b | 1 => b + σ * (pe1 * p1 ^ 2 + pr * p1 - 2 * l1 * s * pr * p1)
      | 2 => b + σ * (pe1 * p1 ^ 2 - 2 * l1 * s * pr * p1)
      | 3 => b + σ * (pe * p1 - 2 * l1 * N * ((p : ℤ) + 1))
      | 4 => b + σ * (pe * p1 - 2 * l1 * N * p1)
      | 5 => b + σ * (pe1 * p1 ^ 2 - 2 * pr - 2 * l1 * s * (pr * p1 - ((p : ℤ) + 1)))
      | 6 => b + σ * (pe1 * p1 ^ 2 - 2 * l1 * s * (pr * p1 - ((p : ℤ) + 1)))
      | 7 => b + σ * (pe1 * p1 ^ 2 - 2 * l1 * N * p1) := (rfl)

/-- Natural-number nonzero weights $w_1, \dots, w_8$ in Table 1. -/
def d2Case1Weight (p ℓ k : ℕ) (ε : ℤ) (i : Fin 8) : ℕ := (d2Case1WeightInt p ℓ k ε i).toNat

/-- Unfolding lemma for `d2Case1Weight`. -/
theorem d2Case1Weight_def (p ℓ k : ℕ) (ε : ℤ) :
    d2Case1Weight p ℓ k ε = fun i : Fin 8 ↦ (d2Case1WeightInt p ℓ k ε i).toNat := (rfl)

/-- Applied unfolding lemma for `d2Case1Weight`. -/
@[simp]
theorem d2Case1Weight_apply (p ℓ k : ℕ) (ε : ℤ) (i : Fin 8) :
    d2Case1Weight p ℓ k ε i = (d2Case1WeightInt p ℓ k ε i).toNat := (rfl)

/-- Signed integer expressions for the eight nonzero-weight frequencies $A_{w_1}, \dots, A_{w_8}$
in Table 1 ($\ell \equiv 1 \pmod p$, $p \equiv 1 \pmod 4$). -/
def d2Case1FreqInt (p ℓ k : ℕ) (ε : ℤ) (i : Fin 8) : ℤ :=
  let aPos : ℤ := (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k
  let aNeg : ℤ := (p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k
  let pHalf : ℤ := (((p - 1) / 2 : ℕ) : ℤ); let N : ℤ := (expN p ℓ k : ℤ)
  match i with
  | 0 => aPos - 1 | 1 => aPos * (2 * ((ℓ : ℤ) - 1) * N)
  | 2 => aPos * (2 * ((ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * N) | 3 => pHalf * aNeg | 4 => pHalf * aNeg
  | 5 => pHalf * aNeg * (2 * ((ℓ : ℤ) - 1) * N)
  | 6 => pHalf * aNeg * (2 * ((ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * N)
  | 7 => pHalf * aNeg * ((p : ℤ) ^ eTot ℓ k - 1)

/-- Applied unfolding lemma for `d2Case1FreqInt`. -/
theorem d2Case1FreqInt_apply (p ℓ k : ℕ) (ε : ℤ) (i : Fin 8) :
    d2Case1FreqInt p ℓ k ε i =
      let aPos : ℤ := (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k
      let aNeg : ℤ := (p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k
      let pHalf : ℤ := (((p - 1) / 2 : ℕ) : ℤ); let N : ℤ := (expN p ℓ k : ℤ)
      match i with
      | 0 => aPos - 1 | 1 => aPos * (2 * ((ℓ : ℤ) - 1) * N)
      | 2 => aPos * (2 * ((ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * N) | 3 => pHalf * aNeg
      | 4 => pHalf * aNeg | 5 => pHalf * aNeg * (2 * ((ℓ : ℤ) - 1) * N)
      | 6 => pHalf * aNeg * (2 * ((ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * N)
      | 7 => pHalf * aNeg * ((p : ℤ) ^ eTot ℓ k - 1) := (rfl)

/-- Natural-number frequencies $A_{w_1}, \dots, A_{w_8}$ in Table 1. -/
def d2Case1Freq (p ℓ k : ℕ) (ε : ℤ) (i : Fin 8) : ℕ := (d2Case1FreqInt p ℓ k ε i).toNat

/-- Unfolding lemma for `d2Case1Freq`. -/
theorem d2Case1Freq_def (p ℓ k : ℕ) (ε : ℤ) :
    d2Case1Freq p ℓ k ε = fun i : Fin 8 ↦ (d2Case1FreqInt p ℓ k ε i).toNat := (rfl)

/-- Applied unfolding lemma for `d2Case1Freq`. -/
@[simp]
theorem d2Case1Freq_apply (p ℓ k : ℕ) (ε : ℤ) (i : Fin 8) :
    d2Case1Freq p ℓ k ε i = (d2Case1FreqInt p ℓ k ε i).toNat := (rfl)

/-- Signed integer expressions for the six nonzero weights $w_1, \dots, w_6$ in Table 2
($\ell \equiv 1 \pmod p$, $p \equiv 3 \pmod 4$). -/
def d2Case2WeightInt (p ℓ k : ℕ) (ε : ℤ) (i : Fin 6) : ℤ :=
  let b : ℤ := (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1)
  let σ : ℤ := ε * spsDivP p ℓ k; let pe : ℤ := (p : ℤ) ^ eTot ℓ k
  let pe1 : ℤ := (p : ℤ) ^ (eTot ℓ k - 1); let pr : ℤ := (p : ℤ) ^ eHalf ℓ k
  let N : ℤ := (expN p ℓ k : ℤ); let s : ℤ := (sParam p ℓ k : ℤ)
  let p1 : ℤ := (p : ℤ) - 1; let l1 : ℤ := (ℓ : ℤ) - 1
  match i with
  | 0 => b | 1 => b + σ * (pe1 * p1 ^ 2 + pr * p1 - 2 * l1 * s * pr * p1)
  | 2 => b + σ * (pe1 * p1 ^ 2 - 2 * l1 * s * pr * p1)
  | 3 => b + σ * (pe * p1 - 2 * (p : ℤ) * l1 * N)
  | 4 => b + σ * (pe1 * p1 ^ 2 - 2 * pr - 2 * l1 * s * (pr * p1 - (p : ℤ)))
  | 5 => b + σ * (pe1 * p1 ^ 2 - 2 * l1 * s * (pr * p1 - (p : ℤ)))

/-- Applied unfolding lemma for `d2Case2WeightInt`. -/
theorem d2Case2WeightInt_apply (p ℓ k : ℕ) (ε : ℤ) (i : Fin 6) :
    d2Case2WeightInt p ℓ k ε i =
      let b : ℤ := (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1)
      let σ : ℤ := ε * spsDivP p ℓ k; let pe : ℤ := (p : ℤ) ^ eTot ℓ k
      let pe1 : ℤ := (p : ℤ) ^ (eTot ℓ k - 1); let pr : ℤ := (p : ℤ) ^ eHalf ℓ k
      let N : ℤ := (expN p ℓ k : ℤ); let s : ℤ := (sParam p ℓ k : ℤ)
      let p1 : ℤ := (p : ℤ) - 1; let l1 : ℤ := (ℓ : ℤ) - 1
      match i with
      | 0 => b | 1 => b + σ * (pe1 * p1 ^ 2 + pr * p1 - 2 * l1 * s * pr * p1)
      | 2 => b + σ * (pe1 * p1 ^ 2 - 2 * l1 * s * pr * p1)
      | 3 => b + σ * (pe * p1 - 2 * (p : ℤ) * l1 * N)
      | 4 => b + σ * (pe1 * p1 ^ 2 - 2 * pr - 2 * l1 * s * (pr * p1 - (p : ℤ)))
      | 5 => b + σ * (pe1 * p1 ^ 2 - 2 * l1 * s * (pr * p1 - (p : ℤ))) := (rfl)

/-- Natural-number nonzero weights $w_1, \dots, w_6$ in Table 2. -/
def d2Case2Weight (p ℓ k : ℕ) (ε : ℤ) (i : Fin 6) : ℕ := (d2Case2WeightInt p ℓ k ε i).toNat

/-- Unfolding lemma for `d2Case2Weight`. -/
theorem d2Case2Weight_def (p ℓ k : ℕ) (ε : ℤ) :
    d2Case2Weight p ℓ k ε = fun i : Fin 6 ↦ (d2Case2WeightInt p ℓ k ε i).toNat := (rfl)

/-- Applied unfolding lemma for `d2Case2Weight`. -/
@[simp]
theorem d2Case2Weight_apply (p ℓ k : ℕ) (ε : ℤ) (i : Fin 6) :
    d2Case2Weight p ℓ k ε i = (d2Case2WeightInt p ℓ k ε i).toNat := (rfl)

/-- Signed integer expressions for the six nonzero-weight frequencies $A_{w_1}, \dots, A_{w_6}$
in Table 2 ($\ell \equiv 1 \pmod p$, $p \equiv 3 \pmod 4$). -/
def d2Case2FreqInt (p ℓ k : ℕ) (ε : ℤ) (i : Fin 6) : ℤ :=
  let aPos : ℤ := (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k
  let aNeg : ℤ := (p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k
  let N : ℤ := (expN p ℓ k : ℤ)
  match i with
  | 0 => aPos - 1 | 1 => aPos * (2 * ((ℓ : ℤ) - 1) * N)
  | 2 => aPos * (2 * ((ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * N) | 3 => ((p : ℤ) - 1) * aNeg
  | 4 => ((p : ℤ) - 1) * aNeg * (((ℓ : ℤ) - 1) * N)
  | 5 => ((p : ℤ) - 1) * aNeg * ((2 * (ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * N)

/-- Applied unfolding lemma for `d2Case2FreqInt`. -/
theorem d2Case2FreqInt_apply (p ℓ k : ℕ) (ε : ℤ) (i : Fin 6) :
    d2Case2FreqInt p ℓ k ε i =
      let aPos : ℤ := (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k
      let aNeg : ℤ := (p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k
      let N : ℤ := (expN p ℓ k : ℤ)
      match i with
      | 0 => aPos - 1 | 1 => aPos * (2 * ((ℓ : ℤ) - 1) * N)
      | 2 => aPos * (2 * ((ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * N) | 3 => ((p : ℤ) - 1) * aNeg
      | 4 => ((p : ℤ) - 1) * aNeg * (((ℓ : ℤ) - 1) * N)
      | 5 => ((p : ℤ) - 1) * aNeg * ((2 * (ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * N) := (rfl)

/-- Natural-number frequencies $A_{w_1}, \dots, A_{w_6}$ in Table 2. -/
def d2Case2Freq (p ℓ k : ℕ) (ε : ℤ) (i : Fin 6) : ℕ := (d2Case2FreqInt p ℓ k ε i).toNat

/-- Unfolding lemma for `d2Case2Freq`. -/
theorem d2Case2Freq_def (p ℓ k : ℕ) (ε : ℤ) :
    d2Case2Freq p ℓ k ε = fun i : Fin 6 ↦ (d2Case2FreqInt p ℓ k ε i).toNat := (rfl)

/-- Applied unfolding lemma for `d2Case2Freq`. -/
@[simp]
theorem d2Case2Freq_apply (p ℓ k : ℕ) (ε : ℤ) (i : Fin 6) :
    d2Case2Freq p ℓ k ε i = (d2Case2FreqInt p ℓ k ε i).toNat := (rfl)

end TableDefinitions

/-! ### 2. Arithmetic Bounds, Positivity, Distinctness, and `ℂ`/`Real.sqrt` Table Companions -/

section ArithmeticAndComplexTables

private lemma eHalf_eq_half_mul_pow {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    eHalf ℓ k = ((ℓ - 1) / 2) * ℓ ^ (k - 1) := by
  have := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  rw [eHalf_def, eTot_eq hℓ hk]; nth_rw 1 [show ℓ - 1 = 2 * ((ℓ - 1) / 2) by omega]
  rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]

lemma mod_one_params {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hmod : ℓ % p = 1) :
    2 * p + 1 ≤ ℓ ∧ 7 ≤ ℓ ∧ p ≤ (ℓ - 1) / 2 ∧ 3 ≤ eHalf ℓ k ∧ 6 ≤ eTot ℓ k := by
  have := hp.two_le; have := hℓ.one_lt; have := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hle : 2 * p ≤ ℓ - 1 := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd (by omega)
    ⟨ℓ / p, by have := Nat.div_add_mod ℓ p; rw [hmod] at this; omega⟩)
  have hpe : 3 ≤ eHalf ℓ k := by
    rw [eHalf_eq_half_mul_pow hℓ hℓ2 hk]
    exact (by omega : 3 ≤ (ℓ - 1) / 2).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hℓ.pos))
  exact ⟨by omega, by omega, by omega, hpe, by have := two_mul_eHalf hℓ hℓ2 hk; omega⟩

private lemma three_pow_gt_two_mul_sq_add_two_mul : ∀ m : ℕ, 3 ≤ m → 2 * m ^ 2 + 2 * m < 3 ^ m
  | 0, _ | 1, _ | 2, _ => by omega
  | 3, _ => by norm_num
  | m + 4, _ => by
      have := three_pow_gt_two_mul_sq_add_two_mul (m + 3) (by omega)
      have := pow_succ' 3 (m + 3); nlinarith

private lemma pow_half_ell_sub_one_gt {p ℓ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hmod : ℓ % p = 1) : (p + 1) * (ℓ - 1) < p ^ ((ℓ - 1) / 2) := by
  obtain ⟨_, hℓ7, hpm, _, _⟩ := mod_one_params hp hp2 hℓ hℓ2 one_pos hmod
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2); set m := (ℓ - 1) / 2
  have h1 : (p + 1) * (ℓ - 1) ≤ 2 * m ^ 2 + 2 * m := by rw [show ℓ - 1 = 2 * m by omega]; nlinarith
  exact h1.trans_lt
    ((three_pow_gt_two_mul_sq_add_two_mul m (by omega)).trans_le (Nat.pow_le_pow_left hp3 m))

private lemma pow_eHalf_gt_mul_add_one {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hmod : ℓ % p = 1) : (p + 1) * (ℓ - 1) < p ^ eHalf ℓ k :=
  (pow_half_ell_sub_one_gt hp hp2 hℓ hℓ2 hmod).trans_le (Nat.pow_le_pow_right hp.pos
    (by rw [eHalf_eq_half_mul_pow hℓ hℓ2 hk]
        exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hℓ.pos)))

private lemma pow_eHalf_sub_one_gt_two_mul_of_two_le_k {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk2 : 2 ≤ k) (hmod : ℓ % p = 1) :
    2 * (ℓ - 1) < p ^ (eHalf ℓ k - 1) := by
  have hk : 0 < k := by omega
  have hℓ7 := (mod_one_params hp hp2 hℓ hℓ2 hk hmod).2.1
  have hpow : 7 ≤ ℓ ^ (k - 1) :=
    hℓ7.trans ((pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos (by omega)))
  have h7m : 7 * ((ℓ - 1) / 2) ≤ eHalf ℓ k := by
    rw [eHalf_eq_half_mul_pow hℓ hℓ2 hk, mul_comm]; exact Nat.mul_le_mul_left _ hpow
  have := hp.two_le
  exact (Nat.mul_lt_mul_of_pos_right (by omega : 2 < p + 1) (by omega : 0 < ℓ - 1)).trans
    ((pow_half_ell_sub_one_gt hp hp2 hℓ hℓ2 hmod).trans_le (Nat.pow_le_pow_right hp.pos (by omega)))

lemma mod_one_hpℓ {p ℓ : ℕ} (hmod : ℓ % p = 1) : p ≠ ℓ := by
  rintro rfl; rw [Nat.mod_self] at hmod; exact Nat.one_ne_zero hmod.symm

private lemma expN_lt_bounds {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hmod : ℓ % p = 1) :
    0 < expN p ℓ k ∧ 2 * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ) ≤ (p : ℤ) ^ eTot ℓ k - 1 ∧
      2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k + 1 := by
  have hpℓ := mod_one_hpℓ hmod; have h2N_nat := two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord
  have hNpos : 0 < expN p ℓ k := by
    have := one_lt_pow₀ hp.one_lt (eTot_pos hℓ hk).ne'
    by_contra! h0; rw [show expN p ℓ k = 0 by omega, mul_zero] at h2N_nat; omega
  have h2N : 2 * (ℓ : ℤ) ^ k * (expN p ℓ k : ℤ) = (p : ℤ) ^ eTot ℓ k - 1 := by
    zify [Nat.one_le_pow (eTot ℓ k) p hp.pos] at h2N_nat; exact h2N_nat
  have h2s : 2 * (ℓ : ℤ) ^ k * (sParam p ℓ k : ℤ) = (p : ℤ) ^ eHalf ℓ k + 1 := by
    exact_mod_cast two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  have hℓk : (ℓ : ℤ) ≤ (ℓ : ℤ) ^ k :=
    by exact_mod_cast (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk)
  exact ⟨hNpos, by nlinarith, by nlinarith⟩

private lemma d2_weight_pos_sub {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hmod : ℓ % p = 1) {ε a b : ℤ} (hε : ε = 1 ∨ ε = -1)
    (ha0 : 0 ≤ a) (ha : a ≤ 2 * (p : ℤ) ^ (eTot ℓ k + 1))
    (hb0 : 0 ≤ b) (hb : b ≤ 2 * (p : ℤ) ^ (eTot ℓ k + 1)) :
    0 < (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1) + ε * spsDivP p ℓ k * (a - b) := by
  have he6 := (mod_one_params hp hp2 hℓ hℓ2 hk hmod).2.2.2.2
  have he := (two_mul_eHalf hℓ hℓ2 hk).symm; have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> decide
  have hab : |a - b| ≤ 2 * (p : ℤ) ^ (eTot ℓ k + 1) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul : |ε * spsDivP p ℓ k * (a - b)| ≤ 2 * (p : ℤ) ^ (3 * eHalf ℓ k) := by
    rw [mul_assoc, abs_mul, hε_abs, one_mul, abs_mul, spsDivP_def, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hab (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← pow_add]; congr 2; omega
  have hpw : (p : ℤ) ^ (3 * eHalf ℓ k) * (p : ℤ) ≤ (p : ℤ) ^ (2 * eTot ℓ k - 2) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by omega) (by omega)
  have h0 : (0 : ℤ) < (p : ℤ) ^ (3 * eHalf ℓ k) := by positivity
  have h3p : 2 * (p : ℤ) ^ (3 * eHalf ℓ k) < (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1) := by
    nlinarith [le_mul_of_one_le_right (by positivity : 0 ≤ (p : ℤ) ^ (2 * eTot ℓ k - 2))
      (by omega : 1 ≤ (p : ℤ) - 1)]
  linarith [neg_abs_le (ε * spsDivP p ℓ k * (a - b))]

private lemma d2_weight_terms_bounds {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hmod : ℓ % p = 1) :
    let M : ℤ := 2 * (p : ℤ) ^ (eTot ℓ k + 1); let pe : ℤ := (p : ℤ) ^ eTot ℓ k
    let pe1 : ℤ := (p : ℤ) ^ (eTot ℓ k - 1); let pr : ℤ := (p : ℤ) ^ eHalf ℓ k
    let N : ℤ := (expN p ℓ k : ℤ); let s : ℤ := (sParam p ℓ k : ℤ)
    pe1 * ((p : ℤ) - 1) ^ 2 + pr * ((p : ℤ) - 1) ≤ M ∧ pe1 * ((p : ℤ) - 1) ^ 2 ≤ M ∧
      pe * ((p : ℤ) - 1) ≤ M ∧ 2 * pr + 2 * ((ℓ : ℤ) - 1) * s * pr * ((p : ℤ) - 1) ≤ M ∧
      2 * ((ℓ : ℤ) - 1) * s * pr * ((p : ℤ) - 1) ≤ M ∧ 2 * ((ℓ : ℤ) - 1) * N * ((p : ℤ) + 1) ≤ M ∧
      2 * ((ℓ : ℤ) - 1) * N * ((p : ℤ) - 1) ≤ M ∧ 2 * (p : ℤ) * ((ℓ : ℤ) - 1) * N ≤ M ∧
      (p : ℤ) + 1 ≤ pr * ((p : ℤ) - 1) := by
  intro M pe pe1 pr N s
  obtain ⟨_, _, _, hr3, he6⟩ := mod_one_params hp hp2 hℓ hℓ2 hk hmod
  obtain ⟨_, hN_ub, hs_ub⟩ := expN_lt_bounds hp hp2 hℓ hℓ2 hk hord hmod
  have he := (two_mul_eHalf hℓ hℓ2 hk).symm; have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hℓ1 : (0 : ℤ) ≤ (ℓ : ℤ) - 1 := by have := hℓ.two_le; omega
  have hpr0 : (0 : ℤ) ≤ pr := (by positivity); have hpe0 : (0 : ℤ) ≤ pe := (by positivity)
  have hpe10 : (0 : ℤ) ≤ pe1 := by positivity
  have hM : M = 2 * pe * (p : ℤ) := by dsimp only [M, pe]; rw [pow_succ]; ring
  have hpe1 : pe1 * (p : ℤ) = pe := by
    dsimp only [pe1, pe]; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpe_sq : pe = pr * pr := by dsimp only [pe, pr]; rw [← pow_add, ← two_mul, ← he]
  have hpr_le : pr ≤ pe := hpe_sq ▸ le_mul_of_one_le_right hpr0 (one_le_pow₀ (by omega))
  have h27 : (27 : ℤ) ≤ pr := (show (27 : ℤ) = (3 : ℤ) ^ 3 by norm_num).trans_le
    ((pow_le_pow_left₀ (by omega) hp3 3).trans (pow_le_pow_right₀ (by omega) hr3))
  have h1 : pe1 * ((p : ℤ) - 1) ^ 2 + pr * ((p : ℤ) - 1) ≤ M := by
    nlinarith only [hpe1, hpe10, hpr_le, hpe0, hp3, hM]
  have hB : 2 * pr + 2 * ((ℓ : ℤ) - 1) * s * pr * ((p : ℤ) - 1) ≤ M := by
    have := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hs_ub hpr0).trans_eq
      (by rw [add_mul, one_mul, ← hpe_sq])) (by omega : 0 ≤ (p : ℤ) - 1)
    rw [hM]; nlinarith only [this, hpr_le, hpe0, hp3]
  have hB2 : 2 * ((ℓ : ℤ) - 1) * N * ((p : ℤ) + 1) ≤ M := by
    have := mul_le_mul_of_nonneg_right hN_ub (by omega : 0 ≤ (p : ℤ) + 1)
    rw [hM]; nlinarith only [this, hpe0, hp3]
  have hN3 : 2 * (p : ℤ) * ((ℓ : ℤ) - 1) * N ≤ M := by
    have := mul_le_mul_of_nonneg_left hN_ub (by omega : (0 : ℤ) ≤ p); rw [hM]
    nlinarith only [this, hpe0, hp3]
  exact ⟨h1, (le_add_of_nonneg_right (mul_nonneg hpr0 (by omega))).trans h1,
    by rw [hM]; nlinarith only [hpe0, hp3], hB, by linarith only [hB, hpr0], hB2,
    (mul_le_mul_of_nonneg_left (by omega : (p : ℤ) - 1 ≤ (p : ℤ) + 1) (by positivity)).trans hB2,
    hN3, (by omega : (p : ℤ) + 1 ≤ 27 * ((p : ℤ) - 1)).trans (mul_le_mul_of_nonneg_right h27
      (by omega))⟩

private lemma d2_tail_bounds {pr p ℓ s t M : ℤ} (hpr0 : 0 ≤ pr) (hℓ1 : 0 ≤ ℓ - 1) (hs0 : 0 ≤ s)
    (ht0 : 0 ≤ t) (ht : t ≤ pr * (p - 1)) (hB : 2 * pr + 2 * (ℓ - 1) * s * pr * (p - 1) ≤ M) :
    0 ≤ 2 * pr + 2 * (ℓ - 1) * s * (pr * (p - 1) - t) ∧
      2 * pr + 2 * (ℓ - 1) * s * (pr * (p - 1) - t) ≤ M ∧
      0 ≤ 2 * (ℓ - 1) * s * (pr * (p - 1) - t) ∧ 2 * (ℓ - 1) * s * (pr * (p - 1) - t) ≤ M := by
  have hs20 : 0 ≤ 2 * (ℓ - 1) * s := mul_nonneg (mul_nonneg (by positivity) hℓ1) hs0
  have : 2 * (ℓ - 1) * s * (pr * (p - 1) - t) ≤ 2 * (ℓ - 1) * s * pr * (p - 1) := by
    rw [mul_assoc (2 * (ℓ - 1) * s)]; exact mul_le_mul_of_nonneg_left (by omega) hs20
  exact ⟨add_nonneg (by positivity) (mul_nonneg hs20 (by omega)), by linarith,
    mul_nonneg hs20 (by omega), by linarith⟩

/-- Strict positivity of every Table 1 integer weight for all `(p, ℓ, k)` with `ℓ % p = 1`. -/
theorem d2Case1WeightInt_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hmod : ℓ % p = 1) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : Fin 8) :
    0 < d2Case1WeightInt p ℓ k ε i := by
  obtain ⟨hA1, hA2, hA3, hB1, hB1', hB2, hB3, _, hpr_gt⟩ :=
    d2_weight_terms_bounds hp hp2 hℓ hℓ2 hk hord hmod
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp1 : (0 : ℤ) ≤ (p : ℤ) - 1 := by have := hp.two_le; omega
  have hℓ1 : (0 : ℤ) ≤ (ℓ : ℤ) - 1 := by have := hℓ.two_le; omega
  have hpr0 : (0 : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k := by positivity
  obtain ⟨hC1a, hC1b, hC2a, hC2b⟩ :=
    d2_tail_bounds hpr0 hℓ1 (by positivity) (by positivity) hpr_gt hB1
  have ps := fun {a b : ℤ} ha0 ha hb0 hb ↦
    d2_weight_pos_sub hp hp2 hℓ hℓ2 hk hmod hε (a := a) (b := b) ha0 ha hb0 hb
  fin_cases i <;> rw [d2Case1WeightInt_apply] <;> dsimp only
  · exact mul_pos (by positivity) (by have := hp.two_le; omega)
  · exact ps (add_nonneg (by positivity) (mul_nonneg hpr0 hp1)) hA1 (mul_nonneg (by positivity) hp1)
      hB1'
  · exact ps (by positivity) hA2 (mul_nonneg (by positivity) hp1) hB1'
  · exact ps (mul_nonneg (by positivity) hp1) hA3 (by positivity) hB2
  · exact ps (mul_nonneg (by positivity) hp1) hA3 (mul_nonneg (by positivity) hp1) hB3
  · rw [show ∀ a b c : ℤ, a - b - c = a - (b + c) from fun _ _ _ ↦ by ring]
    exact ps (by positivity) hA2 hC1a hC1b
  · exact ps (by positivity) hA2 hC2a hC2b
  · exact ps (by positivity) hA2 (mul_nonneg (by positivity) hp1) hB3

/-- Strict positivity of every Table 2 integer weight for all `(p, ℓ, k)` with `ℓ % p = 1`. -/
theorem d2Case2WeightInt_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hmod : ℓ % p = 1) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : Fin 6) :
    0 < d2Case2WeightInt p ℓ k ε i := by
  obtain ⟨_, hA2, hA3, hB1, _, _, _, hB4, hpr_gt⟩ :=
    d2_weight_terms_bounds hp hp2 hℓ hℓ2 hk hord hmod
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp1 : (0 : ℤ) ≤ (p : ℤ) - 1 := by have := hp.two_le; omega
  have hℓ1 : (0 : ℤ) ≤ (ℓ : ℤ) - 1 := by have := hℓ.two_le; omega
  have hpr0 : (0 : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k := by positivity
  obtain ⟨hC3a, hC3b, hC4a, hC4b⟩ :=
    d2_tail_bounds hpr0 hℓ1 (by positivity) (by positivity) (by omega : (p : ℤ) ≤ _) hB1
  have w1 := d2Case1WeightInt_pos hp hp2 hℓ hℓ2 hk hord hmod hε
  fin_cases i
  · exact w1 0
  · exact w1 1
  · exact w1 2
  all_goals rw [d2Case2WeightInt_apply]; dsimp only
  · exact d2_weight_pos_sub hp hp2 hℓ hℓ2 hk hmod hε (mul_nonneg (by positivity) hp1) hA3
      (by positivity) hB4
  · rw [show ∀ a b c : ℤ, a - b - c = a - (b + c) from fun _ _ _ ↦ by ring]
    exact d2_weight_pos_sub hp hp2 hℓ hℓ2 hk hmod hε (by positivity) hA2 hC3a hC3b
  · exact d2_weight_pos_sub hp hp2 hℓ hℓ2 hk hmod hε (by positivity) hA2 hC4a hC4b

/-- Integer cast `(d2Case1Weight p ℓ k ε i : ℤ) = d2Case1WeightInt p ℓ k ε i`. -/
theorem d2Case1Weight_coe {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin 8) :
    (d2Case1Weight p ℓ k ε i : ℤ) = d2Case1WeightInt p ℓ k ε i :=
  Int.toNat_of_nonneg (d2Case1WeightInt_pos hp hp2 hℓ hℓ2 hk hord hmod hε i).le

/-- Strict positivity of every Table 1 weight `d2Case1Weight`. -/
theorem d2Case1Weight_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin 8) : 0 < d2Case1Weight p ℓ k ε i :=
  Int.ofNat_lt.mp (d2Case1Weight_coe hp hp2 hℓ hℓ2 hk hord hmod hε i ▸
    d2Case1WeightInt_pos hp hp2 hℓ hℓ2 hk hord hmod hε i)

/-- Integer cast `(d2Case2Weight p ℓ k ε i : ℤ) = d2Case2WeightInt p ℓ k ε i`. -/
theorem d2Case2Weight_coe {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin 6) :
    (d2Case2Weight p ℓ k ε i : ℤ) = d2Case2WeightInt p ℓ k ε i :=
  Int.toNat_of_nonneg (d2Case2WeightInt_pos hp hp2 hℓ hℓ2 hk hord hmod hε i).le

/-- Strict positivity of every Table 2 weight `d2Case2Weight`. -/
theorem d2Case2Weight_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin 6) : 0 < d2Case2Weight p ℓ k ε i :=
  Int.ofNat_lt.mp (d2Case2Weight_coe hp hp2 hℓ hℓ2 hk hord hmod hε i ▸
    d2Case2WeightInt_pos hp hp2 hℓ hℓ2 hk hord hmod hε i)

private lemma freq_factors_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hmod : ℓ % p = 1) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    0 < (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k - 1 ∧
      0 < (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k ∧
      0 < (p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k ∧ 0 < (((p - 1) / 2 : ℕ) : ℤ) ∧
      0 < 2 * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ) ∧
      0 < 2 * ((ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * (expN p ℓ k : ℤ) ∧
      0 < ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ) ∧
      0 < (2 * (ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * (expN p ℓ k : ℤ) ∧ 0 < (p : ℤ) ^ eTot ℓ k - 1 := by
  obtain ⟨_, hℓ7, _, _, he6⟩ := mod_one_params hp hp2 hℓ hℓ2 hk hmod
  have hN0 : (0 : ℤ) < (expN p ℓ k : ℤ) :=
    by exact_mod_cast (expN_lt_bounds hp hp2 hℓ hℓ2 hk hord hmod).1
  have := hp.two_le
  have hℓk : (ℓ : ℤ) ≤ (ℓ : ℤ) ^ k :=
    by exact_mod_cast (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk)
  have hpe1 : (1 : ℤ) < (p : ℤ) ^ eTot ℓ k := by exact_mod_cast one_lt_pow₀ hp.one_lt (by omega)
  refine ⟨add_mul_spsDivP_sub_one_pos_of_four_le_eTot hp hp2 hℓ hℓ2 hk (by omega) hε,
    add_mul_spsDivP_pos hp hp2 hℓ hℓ2 hk hε, sub_mul_spsDivP_pos hp hp2 hℓ hℓ2 hk hε,
    by exact_mod_cast (by omega : 1 ≤ (p - 1) / 2), ?_, ?_, ?_, ?_, by omega⟩ <;> nlinarith

/-- Strict positivity of every Table 1 integer frequency for all `(p, ℓ, k)` with `ℓ % p = 1`. -/
theorem d2Case1FreqInt_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin 8) : 0 < d2Case1FreqInt p ℓ k ε i := by
  obtain ⟨h1, h2, h3, h4, h6, h7, _, _, h10⟩ := freq_factors_pos hp hp2 hℓ hℓ2 hk hord hmod hε
  fin_cases i <;> rw [d2Case1FreqInt_apply] <;> dsimp only <;>
    first | exact h1 | exact mul_pos h2 h6 | exact mul_pos h2 h7 | exact mul_pos h4 h3 |
      exact mul_pos (mul_pos h4 h3) h6 | exact mul_pos (mul_pos h4 h3) h7 |
      exact mul_pos (mul_pos h4 h3) h10

/-- Strict positivity of every Table 2 integer frequency for all `(p, ℓ, k)` with `ℓ % p = 1`. -/
theorem d2Case2FreqInt_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin 6) : 0 < d2Case2FreqInt p ℓ k ε i := by
  obtain ⟨h1, h2, h3, _, h6, h7, h8, h9, _⟩ := freq_factors_pos hp hp2 hℓ hℓ2 hk hord hmod hε
  have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.two_le; omega
  fin_cases i <;> rw [d2Case2FreqInt_apply] <;> dsimp only <;>
    first | exact h1 | exact mul_pos h2 h6 | exact mul_pos h2 h7 | exact mul_pos hp1 h3 |
      exact mul_pos (mul_pos hp1 h3) h8 | exact mul_pos (mul_pos hp1 h3) h9

/-- Integer cast `(d2Case1Freq p ℓ k ε i : ℤ) = d2Case1FreqInt p ℓ k ε i`. -/
theorem d2Case1Freq_coe {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin 8) :
    (d2Case1Freq p ℓ k ε i : ℤ) = d2Case1FreqInt p ℓ k ε i :=
  Int.toNat_of_nonneg (d2Case1FreqInt_pos hp hp2 hℓ hℓ2 hk hord hmod hε i).le

/-- Strict positivity of every Table 1 frequency `d2Case1Freq`. -/
theorem d2Case1Freq_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin 8) : 0 < d2Case1Freq p ℓ k ε i :=
  Int.ofNat_lt.mp (d2Case1Freq_coe hp hp2 hℓ hℓ2 hk hord hmod hε i ▸
    d2Case1FreqInt_pos hp hp2 hℓ hℓ2 hk hord hmod hε i)

/-- Integer cast `(d2Case2Freq p ℓ k ε i : ℤ) = d2Case2FreqInt p ℓ k ε i`. -/
theorem d2Case2Freq_coe {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin 6) :
    (d2Case2Freq p ℓ k ε i : ℤ) = d2Case2FreqInt p ℓ k ε i :=
  Int.toNat_of_nonneg (d2Case2FreqInt_pos hp hp2 hℓ hℓ2 hk hord hmod hε i).le

/-- Strict positivity of every Table 2 frequency `d2Case2Freq`. -/
theorem d2Case2Freq_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin 6) : 0 < d2Case2Freq p ℓ k ε i :=
  Int.ofNat_lt.mp (d2Case2Freq_coe hp hp2 hℓ hℓ2 hk hord hmod hε i ▸
    d2Case2FreqInt_pos hp hp2 hℓ hℓ2 hk hord hmod hε i)

private lemma mod_class_pair_eq {r q₁ q₂ c₁ c₂ : ℤ} (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂)
    (hc1r : c₁ < r) (hc2r : c₂ < r) (h : r * q₁ + c₁ = r * q₂ + c₂) : c₁ = c₂ ∧ q₁ = q₂ := by
  have hq : q₁ = q₂ := by_contra fun hne ↦ by
    rcases (by omega : q₁ ≤ q₂ - 1 ∨ q₂ ≤ q₁ - 1) with hm | hm <;>
      have := mul_le_mul_of_nonneg_left hm (by omega : 0 ≤ r) <;> nlinarith
  exact ⟨by subst hq; linarith, hq⟩

private lemma zmod_ell_eq_one {p ℓ : ℕ} (hmod : ℓ % p = 1) : (ℓ : ZMod p) = 1 := by
  rw [← ZMod.natCast_mod, hmod, Nat.cast_one]

lemma distinct_shared_bounds {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hmod : ℓ % p = 1) :
    (p : ℤ) ^ eHalf ℓ k = (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) ∧
      (p : ℤ) ^ (eTot ℓ k - 1) = (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k ∧
      (p : ℤ) ^ eTot ℓ k = (p : ℤ) ^ eHalf ℓ k * (p : ℤ) ^ eHalf ℓ k ∧
      0 < (ℓ : ℤ) ^ k - ((ℓ : ℤ) - 1) ∧ (k = 1 → (ℓ : ℤ) ^ k = ℓ) ∧
      (2 ≤ k → 1 ≤ (ℓ : ℤ) ^ k * ((p : ℤ) - 1) - 2 * ((ℓ : ℤ) - 1) * (p : ℤ) ∧
        2 * ((ℓ : ℤ) - 1) < (p : ℤ) ^ (eHalf ℓ k - 1)) := by
  obtain ⟨h2p1, _, _, hr3, _⟩ := mod_one_params hp hp2 hℓ hℓ2 hk hmod
  have he := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hℓk : (ℓ : ℤ) ≤ (ℓ : ℤ) ^ k :=
    by exact_mod_cast (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk)
  refine ⟨by rw [← pow_succ, Nat.sub_add_cancel (by omega)], by rw [← pow_add]; congr 1; omega,
    by rw [← pow_add, ← two_mul, ← he], by omega, fun hk1 ↦ by subst hk1; ring, fun hk2 ↦ ⟨?_, ?_⟩⟩
  · have : (ℓ : ℤ) ^ 2 ≤ (ℓ : ℤ) ^ k := by exact_mod_cast Nat.pow_le_pow_right hℓ.pos hk2
    have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
    have : 2 * (p : ℤ) + 1 ≤ ℓ := by omega
    nlinarith
  · have h := pow_eHalf_sub_one_gt_two_mul_of_two_le_k hp hp2 hℓ hℓ2 hk2 hmod
    zify [hℓ.one_lt.le] at h; exact h

private lemma distinct_class0_inj {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hmod : ℓ % p = 1) :
    let pr1 : ℤ := (p : ℤ) ^ (eHalf ℓ k - 1); let r : ℤ := (p : ℤ) ^ eHalf ℓ k
    let L : ℤ := (ℓ : ℤ) ^ k
    let q0 : ℤ := ((ℓ : ℤ) - 1) * ((p : ℤ) - 1) * r - L * pr1 * ((p : ℤ) - 1) ^ 2
    let q1 : ℤ := ((p : ℤ) - 1) * (L - ((ℓ : ℤ) - 1))
    let q2 : ℤ := -((ℓ : ℤ) - 1) * ((p : ℤ) - 1)
    q0 ≠ q1 ∧ q0 ≠ q2 ∧ q1 ≠ q2 := by
  intro pr1 r L q0 q1 q2
  obtain ⟨h2p1, _, _, hr3, _⟩ := mod_one_params hp hp2 hℓ hℓ2 hk hmod
  obtain ⟨hr_split, _, _, hL_gt, hk1, hk2⟩ := distinct_shared_bounds hp hp2 hℓ hℓ2 hk hmod
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have h2ℓ : (2 : ℤ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ne_of_gt (by dsimp only [q1, q2, L]; nlinarith)⟩
  · have hZ := congrArg (Int.cast (R := ZMod p)) h; dsimp only [q0, q1, pr1, r, L] at hZ
    push_cast at hZ; rw [ZMod.natCast_self, zero_pow (by omega), zero_pow (by omega),
      zmod_ell_eq_one hmod, one_pow] at hZ
    have : Fact p.Prime := ⟨hp⟩; exact one_ne_zero (by linear_combination hZ : (1 : ZMod p) = 0)
  · have hz : ((p : ℤ) - 1) * (pr1 * (((ℓ : ℤ) - 1) * p - L * (p - 1)) + ((ℓ : ℤ) - 1)) = 0 := by
      dsimp only [q0, q2, r, pr1, L] at h; rw [← sub_eq_zero.mpr h, hr_split]; ring
    rcases mul_eq_zero.mp hz with _ | hfac
    · omega
    · have hpr1 : 0 < pr1 := by positivity
      dsimp only [L] at hfac; rcases (by omega : k = 1 ∨ 2 ≤ k) with hk_eq | hk_ge
      · have h2p1z : 2 * (p : ℤ) + 1 ≤ ℓ := by omega
        rw [show ((ℓ : ℤ) - 1) * (p : ℤ) - (ℓ : ℤ) ^ k * ((p : ℤ) - 1) = (ℓ : ℤ) - (p : ℤ) by
          rw [hk1 hk_eq]; ring] at hfac
        nlinarith only [hpr1, h2p1z, hp3, hfac]
      · obtain ⟨hklb, hpr_gt⟩ := hk2 hk_ge
        have hsub : 1 ≤ (ℓ : ℤ) ^ k * ((p : ℤ) - 1) - ((ℓ : ℤ) - 1) * p := by
          nlinarith only [hklb, h2ℓ, hp3]
        have hfac' : (ℓ : ℤ) - 1 = (p : ℤ) ^ (eHalf ℓ k - 1) *
            ((ℓ : ℤ) ^ k * ((p : ℤ) - 1) - ((ℓ : ℤ) - 1) * p) := by
          dsimp only [pr1] at hfac; linear_combination hfac
        linarith [le_mul_of_one_le_right (by positivity : 0 ≤ (p : ℤ) ^ (eHalf ℓ k - 1)) hsub]

private lemma mod_p_ne_neg_two {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hmod : ℓ % p = 1)
    {A : ℤ} (c : ℤ) (hA : A = (ℓ : ℤ) ^ k * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) -
      c * ((ℓ : ℤ) - 1) * (p : ℤ) ^ eHalf ℓ k) (h3 : 3 ≤ eHalf ℓ k) :
    A ≠ -2 * (ℓ : ℤ) ^ k + c * ((ℓ : ℤ) - 1) := by
  intro h; have hZ := congrArg (Int.cast (R := ZMod p)) h; rw [hA] at hZ; push_cast at hZ
  rw [ZMod.natCast_self, zero_pow (by omega), zero_pow (by omega), zmod_ell_eq_one hmod,
    one_pow] at hZ
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp
    (by push_cast; linear_combination hZ : ((2 : ℕ) : ZMod p) = 0)))

private def d2Case1Rem (p ℓ : ℕ) : Fin 8 → ℤ
  | 0 | 1 | 2 => 0 | 4 | 7 => ((ℓ : ℤ) - 1) * ((p : ℤ) - 1)
  | 3 | 5 | 6 => ((ℓ : ℤ) - 1) * ((p : ℤ) + 1)

private def d2Case1Quo (p ℓ k : ℕ) : Fin 8 → ℤ
  | 0 => ((ℓ : ℤ) - 1) * ((p : ℤ) - 1) * (p : ℤ) ^ eHalf ℓ k -
      (ℓ : ℤ) ^ k * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) ^ 2
  | 1 => ((p : ℤ) - 1) * ((ℓ : ℤ) ^ k - ((ℓ : ℤ) - 1)) | 2 => -((ℓ : ℤ) - 1) * ((p : ℤ) - 1)
  | 3 => (ℓ : ℤ) ^ k * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) -
      2 * ((ℓ : ℤ) - 1) * (p : ℤ) ^ eHalf ℓ k
  | 4 => (ℓ : ℤ) ^ k * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1)
  | 5 => -2 * (ℓ : ℤ) ^ k + 2 * ((ℓ : ℤ) - 1) | 6 => 2 * ((ℓ : ℤ) - 1) | 7 => 0

private lemma fin8_inj_of_rem_quo (p ℓ : ℕ) (hp : 3 ≤ p) (hℓ : 3 ≤ ℓ) (quo : Fin 8 → ℤ)
    (h01 : quo 0 ≠ quo 1) (h02 : quo 0 ≠ quo 2) (h12 : quo 1 ≠ quo 2) (h47 : quo 4 ≠ quo 7)
    (h35 : quo 3 ≠ quo 5) (h36 : quo 3 ≠ quo 6) (h56 : quo 5 ≠ quo 6) {i j : Fin 8}
    (hrem : d2Case1Rem p ℓ i = d2Case1Rem p ℓ j) (hquo : quo i = quo j) : i = j := by
  have h1 : 0 < ((ℓ : ℤ) - 1) * ((p : ℤ) - 1) := by nlinarith
  have h2 : ((ℓ : ℤ) - 1) * ((p : ℤ) - 1) < ((ℓ : ℤ) - 1) * ((p : ℤ) + 1) := by nlinarith
  fin_cases i <;> fin_cases j <;> dsimp [d2Case1Rem] at hrem <;>
    first | rfl | omega | exact absurd hquo ‹_› | exact absurd hquo.symm ‹_›

private lemma mod_one_h2Ls_h2LN {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hmod : ℓ % p = 1) :
    2 * (ℓ : ℤ) ^ k * (sParam p ℓ k : ℤ) = (p : ℤ) ^ eHalf ℓ k + 1 ∧
      2 * (ℓ : ℤ) ^ k * (expN p ℓ k : ℤ) = (p : ℤ) ^ eHalf ℓ k * (p : ℤ) ^ eHalf ℓ k - 1 := by
  have hpℓ := mod_one_hpℓ hmod; have hpe := (distinct_shared_bounds hp hp2 hℓ hℓ2 hk hmod).2.2.1
  have h := two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord
  zify [Nat.one_le_pow (eTot ℓ k) p hp.pos] at h; rw [hpe] at h
  exact ⟨by exact_mod_cast two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord, h⟩

private lemma d2Case1_hbase_id {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hmod : ℓ % p = 1) (ε : ℤ) (i : Fin 8) :
    (ℓ : ℤ) ^ k * (d2Case1WeightInt p ℓ k ε i - (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1)) =
      ε * spsDivP p ℓ k *
        (((ℓ : ℤ) ^ k * (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 -
            ((ℓ : ℤ) - 1) * ((p : ℤ) - 1) * ((p : ℤ) ^ eHalf ℓ k * (p : ℤ) ^ eHalf ℓ k)) +
          ((p : ℤ) ^ eHalf ℓ k * d2Case1Quo p ℓ k i + d2Case1Rem p ℓ i)) := by
  obtain ⟨hr_split, hpe1, hpe, _, _, _⟩ := distinct_shared_bounds hp hp2 hℓ hℓ2 hk hmod
  obtain ⟨h2Ls, h2LN⟩ := mod_one_h2Ls_h2LN hp hp2 hℓ hℓ2 hk hord hmod
  rw [d2Case1WeightInt_apply]; dsimp only; fin_cases i
  · rw [sub_self, mul_zero]; dsimp only [d2Case1Quo, d2Case1Rem]; rw [hpe1]; ring
  · simp only [add_sub_cancel_left]; rw [mul_left_comm ((ℓ : ℤ) ^ k)]; congr 1
    dsimp only [d2Case1Quo, d2Case1Rem]; rw [hpe1]
    linear_combination (-((ℓ : ℤ) - 1) * (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1)) * h2Ls
  · simp only [add_sub_cancel_left]; rw [mul_left_comm ((ℓ : ℤ) ^ k)]; congr 1
    dsimp only [d2Case1Quo, d2Case1Rem]; rw [hpe1]
    linear_combination (-((ℓ : ℤ) - 1) * (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1)) * h2Ls
  · simp only [add_sub_cancel_left]; rw [mul_left_comm ((ℓ : ℤ) ^ k)]; congr 1
    dsimp only [d2Case1Quo, d2Case1Rem]; rw [hpe, hpe1]
    linear_combination (-((ℓ : ℤ) - 1) * ((p : ℤ) + 1)) * h2LN +
      ((ℓ : ℤ) ^ k * (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1)) * hr_split
  · simp only [add_sub_cancel_left]; rw [mul_left_comm ((ℓ : ℤ) ^ k)]; congr 1
    dsimp only [d2Case1Quo, d2Case1Rem]; rw [hpe, hpe1]
    linear_combination (-((ℓ : ℤ) - 1) * ((p : ℤ) - 1)) * h2LN +
      ((ℓ : ℤ) ^ k * (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1)) * hr_split
  · simp only [add_sub_cancel_left]; rw [mul_left_comm ((ℓ : ℤ) ^ k)]; congr 1
    dsimp only [d2Case1Quo, d2Case1Rem]; rw [hpe1]
    linear_combination
      (-((ℓ : ℤ) - 1) * ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) - ((p : ℤ) + 1))) * h2Ls
  · simp only [add_sub_cancel_left]; rw [mul_left_comm ((ℓ : ℤ) ^ k)]; congr 1
    dsimp only [d2Case1Quo, d2Case1Rem]; rw [hpe1]
    linear_combination
      (-((ℓ : ℤ) - 1) * ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) - ((p : ℤ) + 1))) * h2Ls
  · simp only [add_sub_cancel_left]; rw [mul_left_comm ((ℓ : ℤ) ^ k)]; congr 1
    dsimp only [d2Case1Quo, d2Case1Rem]; rw [hpe1]
    linear_combination (-((ℓ : ℤ) - 1) * ((p : ℤ) - 1)) * h2LN

private def d2Case2Rem (p ℓ : ℕ) : Fin 6 → ℤ
  | 0 | 1 | 2 => 0 | 3 | 4 | 5 => (p : ℤ) * ((ℓ : ℤ) - 1)

private def d2Case2Quo (p ℓ k : ℕ) : Fin 6 → ℤ
  | 0 => ((ℓ : ℤ) - 1) * ((p : ℤ) - 1) * (p : ℤ) ^ eHalf ℓ k -
      (ℓ : ℤ) ^ k * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) ^ 2
  | 1 => ((p : ℤ) - 1) * ((ℓ : ℤ) ^ k - ((ℓ : ℤ) - 1)) | 2 => -((ℓ : ℤ) - 1) * ((p : ℤ) - 1)
  | 3 => (ℓ : ℤ) ^ k * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) -
      ((ℓ : ℤ) - 1) * (p : ℤ) ^ eHalf ℓ k
  | 4 => -2 * (ℓ : ℤ) ^ k + ((ℓ : ℤ) - 1) | 5 => (ℓ : ℤ) - 1

private lemma fin6_inj_of_rem_quo (p ℓ : ℕ) (hv : (0 : ℤ) < (p : ℤ) * ((ℓ : ℤ) - 1))
    (quo : Fin 6 → ℤ) (h01 : quo 0 ≠ quo 1) (h02 : quo 0 ≠ quo 2) (h12 : quo 1 ≠ quo 2)
    (h34 : quo 3 ≠ quo 4) (h35 : quo 3 ≠ quo 5) (h45 : quo 4 ≠ quo 5) {i j : Fin 6}
    (hrem : d2Case2Rem p ℓ i = d2Case2Rem p ℓ j) (hquo : quo i = quo j) : i = j := by
  fin_cases i <;> fin_cases j <;> dsimp [d2Case2Rem] at hrem <;>
    first | rfl | omega | exact absurd hquo ‹_› | exact absurd hquo.symm ‹_›

private lemma d2Case2_hbase_id {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hmod : ℓ % p = 1) (ε : ℤ) (i : Fin 6) :
    (ℓ : ℤ) ^ k * (d2Case2WeightInt p ℓ k ε i - (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1)) =
      ε * spsDivP p ℓ k *
        (((ℓ : ℤ) ^ k * (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 -
            ((ℓ : ℤ) - 1) * ((p : ℤ) - 1) * ((p : ℤ) ^ eHalf ℓ k * (p : ℤ) ^ eHalf ℓ k)) +
          ((p : ℤ) ^ eHalf ℓ k * d2Case2Quo p ℓ k i + d2Case2Rem p ℓ i)) := by
  obtain ⟨hr_split, hpe1, hpe, _, _, _⟩ := distinct_shared_bounds hp hp2 hℓ hℓ2 hk hmod
  obtain ⟨h2Ls, h2LN⟩ := mod_one_h2Ls_h2LN hp hp2 hℓ hℓ2 hk hord hmod
  have h1 := d2Case1_hbase_id hp hp2 hℓ hℓ2 hk hord hmod ε
  fin_cases i; { exact h1 0 }; { exact h1 1 }; { exact h1 2 }
  all_goals
    rw [d2Case2WeightInt_apply]; dsimp only; simp only [add_sub_cancel_left]
    rw [mul_left_comm ((ℓ : ℤ) ^ k)]; congr 1; dsimp only [d2Case2Quo, d2Case2Rem]; rw [hpe1]
  · rw [hpe]; linear_combination (-((ℓ : ℤ) - 1) * (p : ℤ)) * h2LN +
      ((ℓ : ℤ) ^ k * (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1)) * hr_split
  all_goals
    linear_combination (-((ℓ : ℤ) - 1) * ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) - (p : ℤ))) * h2Ls

private lemma d2_distinct_reduce {p ℓ k : ℕ} (hp : p.Prime) {ε B : ℤ} (hε : ε = 1 ∨ ε = -1)
    {w₁ w₂ r q₁ q₂ c₁ c₂ : ℤ} (hw : w₁ = w₂) (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂)
    (hc1r : c₁ < r) (hc2r : c₂ < r)
    (h1 : (ℓ : ℤ) ^ k * (w₁ - (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1)) =
      ε * spsDivP p ℓ k * (B + (r * q₁ + c₁)))
    (h2 : (ℓ : ℤ) ^ k * (w₂ - (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1)) =
      ε * spsDivP p ℓ k * (B + (r * q₂ + c₂))) : c₁ = c₂ ∧ q₁ = q₂ := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  have hσ : ε * spsDivP p ℓ k ≠ 0 := mul_ne_zero hε0 <| by
    rw [spsDivP_def]; exact mul_ne_zero (by positivity) (by exact_mod_cast pow_ne_zero _ hp.ne_zero)
  exact mod_class_pair_eq hc1 hc2 hc1r hc2r
    (add_left_cancel (mul_left_cancel₀ hσ (by rw [← h1, ← h2, hw])))

private lemma mod_p_quo_ne_rem_mul {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hmod : ℓ % p = 1) {c : ℤ} (hc : c = 1 ∨ c = 2) :
    (ℓ : ℤ) ^ k * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) -
      c * ((ℓ : ℤ) - 1) * (p : ℤ) ^ eHalf ℓ k ≠ c * ((ℓ : ℤ) - 1) := by
  have h2p1 := (mod_one_params hp hp2 hℓ hℓ2 hk hmod).1
  obtain ⟨hr_split, _, _, _, hk1, hk2⟩ := distinct_shared_bounds hp hp2 hℓ hℓ2 hk hmod
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hℓ3 : (3 : ℤ) ≤ ℓ := by have := hℓ.two_le; omega
  have hpr1 : (0 : ℤ) < (p : ℤ) ^ (eHalf ℓ k - 1) := by positivity
  rw [show (ℓ : ℤ) ^ k * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) -
      c * ((ℓ : ℤ) - 1) * (p : ℤ) ^ eHalf ℓ k = (p : ℤ) ^ (eHalf ℓ k - 1) *
        ((ℓ : ℤ) ^ k * ((p : ℤ) - 1) - c * ((ℓ : ℤ) - 1) * (p : ℤ)) by rw [hr_split]; ring]
  rcases (by omega : k = 1 ∨ 2 ≤ k) with hk_eq | hk_ge
  · rw [hk1 hk_eq]; have h2p1z : 2 * (p : ℤ) + 1 ≤ ℓ := by omega
    have hneg : (ℓ : ℤ) * ((p : ℤ) - 1) - c * ((ℓ : ℤ) - 1) * (p : ℤ) < 0 := by
      rcases hc with rfl | rfl <;> nlinarith
    exact ne_of_lt ((mul_neg_of_pos_of_neg hpr1 hneg).trans (by rcases hc with rfl | rfl <;> omega))
  · obtain ⟨hklb, _⟩ := hk2 hk_ge
    have h1 : 1 ≤ (ℓ : ℤ) ^ k * ((p : ℤ) - 1) - c * ((ℓ : ℤ) - 1) * (p : ℤ) := by
      have : 0 ≤ ((ℓ : ℤ) - 1) * (p : ℤ) := by nlinarith
      rcases hc with rfl | rfl <;> [linarith; exact hklb]
    exact ne_of_gt (lt_of_lt_of_le (by rcases hc with rfl | rfl <;> omega)
      (le_mul_of_one_le_right hpr1.le h1))

/-- All eight nonzero weights in Table 1 (`d2Case1Weight`) are pairwise distinct for all valid
`(p, ℓ, k)` with `ℓ % p = 1`. -/
theorem weights_distinct_definingSetD2_case1 {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) : Function.Injective (d2Case1Weight p ℓ k ε) := by
  have hr3 := (mod_one_params hp hp2 hℓ hℓ2 hk hmod).2.2.2.1
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hℓ3 : (3 : ℤ) ≤ ℓ := by have := hℓ.two_le; omega
  have hr_lt : ((ℓ : ℤ) - 1) * ((p : ℤ) + 1) < (p : ℤ) ^ eHalf ℓ k := by
    have h := pow_eHalf_gt_mul_add_one hp hp2 hℓ hℓ2 hk hmod
    zify [hℓ.one_lt.le] at h; rw [mul_comm] at h; exact h
  have hrem_bd : ∀ i : Fin 8, 0 ≤ d2Case1Rem p ℓ i ∧ d2Case1Rem p ℓ i < (p : ℤ) ^ eHalf ℓ k :=
    fun i ↦ by fin_cases i <;> dsimp [d2Case1Rem] <;> exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hq01, hq02, hq12⟩ := distinct_class0_inj hp hp2 hℓ hℓ2 hk hmod
  have hq47 : d2Case1Quo p ℓ k 4 ≠ d2Case1Quo p ℓ k 7 := by
    dsimp [d2Case1Quo]; exact ne_of_gt (mul_pos (by positivity) (by omega))
  have hq56 : d2Case1Quo p ℓ k 5 ≠ d2Case1Quo p ℓ k 6 := by
    have : (0 : ℤ) < (ℓ : ℤ) ^ k := by positivity
    dsimp [d2Case1Quo]; omega
  intro i j hij
  obtain ⟨hrem_eq, hquo_eq⟩ := d2_distinct_reduce hp hε
    (by rw [← d2Case1Weight_coe hp hp2 hℓ hℓ2 hk hord hmod hε i,
      ← d2Case1Weight_coe hp hp2 hℓ hℓ2 hk hord hmod hε j, hij])
    (hrem_bd i).1 (hrem_bd j).1 (hrem_bd i).2 (hrem_bd j).2
    (d2Case1_hbase_id hp hp2 hℓ hℓ2 hk hord hmod ε i)
    (d2Case1_hbase_id hp hp2 hℓ hℓ2 hk hord hmod ε j)
  exact fin8_inj_of_rem_quo p ℓ (by have := hp.two_le; omega) (by have := hℓ.two_le; omega)
    (d2Case1Quo p ℓ k) hq01 hq02 hq12 hq47
    (mod_p_ne_neg_two hp hp2 hmod 2 (A := d2Case1Quo p ℓ k 3) rfl hr3)
    (mod_p_quo_ne_rem_mul hp hp2 hℓ hℓ2 hk hmod (.inr rfl)) hq56 hrem_eq hquo_eq

/-- All six nonzero weights in Table 2 (`d2Case2Weight`) are pairwise distinct for all valid
`(p, ℓ, k)` with `ℓ % p = 1`. -/
theorem weights_distinct_definingSetD2_case2 {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) : Function.Injective (d2Case2Weight p ℓ k ε) := by
  have hr3 := (mod_one_params hp hp2 hℓ hℓ2 hk hmod).2.2.2.1
  have hℓ3 : (3 : ℤ) ≤ ℓ := by have := hℓ.two_le; omega
  have hpr0 : (0 : ℤ) < (p : ℤ) ^ eHalf ℓ k := pow_pos (by exact_mod_cast hp.pos) _
  have hr_lt : (p : ℤ) * ((ℓ : ℤ) - 1) < (p : ℤ) ^ eHalf ℓ k := by
    have h := pow_eHalf_gt_mul_add_one hp hp2 hℓ hℓ2 hk hmod; zify [hℓ.one_lt.le] at h; nlinarith
  have hrem_bd : ∀ i : Fin 6, 0 ≤ d2Case2Rem p ℓ i ∧ d2Case2Rem p ℓ i < (p : ℤ) ^ eHalf ℓ k :=
    fun i ↦ by fin_cases i <;> dsimp [d2Case2Rem] <;> exact ⟨by nlinarith, by linarith⟩
  obtain ⟨hq01, hq02, hq12⟩ := distinct_class0_inj hp hp2 hℓ hℓ2 hk hmod
  have hq45 : d2Case2Quo p ℓ k 4 ≠ d2Case2Quo p ℓ k 5 := by
    have : (0 : ℤ) < (ℓ : ℤ) ^ k := by positivity
    dsimp [d2Case2Quo]; omega
  have hq34 : d2Case2Quo p ℓ k 3 ≠ d2Case2Quo p ℓ k 4 := by
    have hne := mod_p_ne_neg_two hp hp2 hmod 1 (A := d2Case2Quo p ℓ k 3)
      (by dsimp [d2Case2Quo]; ring) hr3
    rwa [one_mul] at hne
  intro i j hij
  obtain ⟨hrem_eq, hquo_eq⟩ := d2_distinct_reduce hp hε
    (by rw [← d2Case2Weight_coe hp hp2 hℓ hℓ2 hk hord hmod hε i,
      ← d2Case2Weight_coe hp hp2 hℓ hℓ2 hk hord hmod hε j, hij])
    (hrem_bd i).1 (hrem_bd j).1 (hrem_bd i).2 (hrem_bd j).2
    (d2Case2_hbase_id hp hp2 hℓ hℓ2 hk hord hmod ε i)
    (d2Case2_hbase_id hp hp2 hℓ hℓ2 hk hord hmod ε j)
  exact fin6_inj_of_rem_quo p ℓ (by have := hp.two_le; nlinarith)
    (d2Case2Quo p ℓ k) hq01 hq02 hq12 hq34
    (by simpa [d2Case2Quo] using mod_p_quo_ne_rem_mul hp hp2 hℓ hℓ2 hk hmod (.inl rfl))
    hq45 hrem_eq hquo_eq

private lemma mod_one_complex_eqs {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hmod : ℓ % p = 1) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k; let r : ℂ := (p : ℂ) ^ eHalf ℓ k
    q = r ^ 2 ∧ (p : ℂ) ^ (2 * eTot ℓ k - 2) = q ^ 2 / (p : ℂ) ^ 2 ∧
      (p : ℂ) ^ (eTot ℓ k - 1) = q / (p : ℂ) ∧ r = (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) ∧
      (spsDivP p ℓ k : ℂ) = sqrtPStar p ^ eTot ℓ k / (p : ℂ) ∧
      (expN p ℓ k : ℂ) = (q - 1) / (2 * (ℓ : ℂ) ^ k) ∧
      (sParam p ℓ k : ℂ) = (r + 1) / (2 * (ℓ : ℂ) ^ k) := by
  intro q r
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hℓ_ne : (ℓ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  have hpℓ := mod_one_hpℓ hmod; have he6 := (mod_one_params hp hp2 hℓ hℓ2 hk hmod).2.2.2.2
  have he : eTot ℓ k = 2 * eHalf ℓ k := (two_mul_eHalf hℓ hℓ2 hk).symm
  have h2e : (p : ℂ) ^ (2 * eTot ℓ k - 2) * (p : ℂ) ^ 2 = ((p : ℂ) ^ eTot ℓ k) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega), mul_comm 2, pow_mul]
  have he1 : (p : ℂ) ^ (eTot ℓ k - 1) * (p : ℂ) = (p : ℂ) ^ eTot ℓ k := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have h1N : (2 : ℂ) * (ℓ : ℂ) ^ k * (expN p ℓ k : ℂ) = q - 1 := by
    have h := two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord
    dsimp only [q]; zify [Nat.one_le_pow (eTot ℓ k) p hp.pos] at h; exact_mod_cast h
  have h1s : (2 : ℂ) * (ℓ : ℂ) ^ k * (sParam p ℓ k : ℂ) = r + 1 := by
    dsimp only [r]; exact_mod_cast two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  refine ⟨by dsimp only [q, r]; rw [← pow_mul, mul_comm, ← he],
    by dsimp only [q]; rw [← h2e]; field_simp [hp_ne],
    by dsimp only [q]; rw [← he1]; field_simp [hp_ne],
    by dsimp only [r]; exact_mod_cast (by rw [← two_mul_eHalf hℓ hℓ2 hk, mul_comm 2, pow_mul,
      Real.sqrt_sq (by positivity)] : (p : ℝ) ^ eHalf ℓ k = Real.sqrt ((p : ℝ) ^ eTot ℓ k)),
    by field_simp [hp_ne]; rw [sqrtPStar_even_pow (even_eTot hℓ hℓ2 hk), ← eHalf_def,
        ← p_mul_spsDivP hℓ hℓ2 hk, Int.cast_mul, Int.cast_natCast]; ring,
    by field_simp [hℓ_ne]; linear_combination h1N, by field_simp [hℓ_ne]; linear_combination h1s⟩

/-- Verbatim complex length formula for $\mathcal{C}_{D'}$ when $\ell \equiv 1 \pmod p$
(`main.tex:1206, 1235`). -/
theorem card_definingSetD2_mod_one_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) (hmod : ℓ % p = 1) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k
    ((definingSetD2 p ℓ k (Fq := Fq) f).card : ℂ) =
      q ^ 2 / p + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
        (q * ((p : ℂ) - 1) / p - ((ℓ : ℂ) - 1) * (q - 1) / (ℓ : ℂ) ^ k) - 1 := by
  have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
  have hp : p.Prime := Fact.out
  have hd := card_definingSetD2_div hp2 hℓ hℓ2 (mod_one_hpℓ hmod) hk hord hcard hf
  dsimp only at hd ⊢; rw [hd, ite_eq_left hmod]
  field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, Nat.cast_ne_zero.mpr hℓ.ne_zero]; ring

/-- Verbatim `ℂ` / `Real.sqrt` companion identities matching every weight row of Table 1
(`main.tex:1220–1228`). -/
theorem d2Case1Weight_complex {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hmod : ℓ % p = 1) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : Fin 8) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k
    let sqq : ℂ := (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
    let sps : ℂ := sqrtPStar p ^ eTot ℓ k
    (d2Case1Weight p ℓ k ε i : ℂ) = match i with
      | 0 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1)
      | 1 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 + sqq * ((p : ℂ) - 1) / p -
            ((ℓ : ℂ) - 1) * (q + sqq) * ((p : ℂ) - 1) / ((p : ℂ) * (ℓ : ℂ) ^ k))
      | 2 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 -
            ((ℓ : ℂ) - 1) * (q + sqq) * ((p : ℂ) - 1) / ((p : ℂ) * (ℓ : ℂ) ^ k))
      | 3 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / p * ((p : ℂ) - 1) -
            ((ℓ : ℂ) - 1) * (q - 1) / ((p : ℂ) * (ℓ : ℂ) ^ k) * ((p : ℂ) + 1))
      | 4 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / p * ((p : ℂ) - 1) -
            ((ℓ : ℂ) - 1) * (q - 1) / ((p : ℂ) * (ℓ : ℂ) ^ k) * ((p : ℂ) - 1))
      | 5 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 - 2 * sqq / p -
            ((ℓ : ℂ) - 1) * (sqq + 1) / ((p : ℂ) * (ℓ : ℂ) ^ k) *
              (sqq * ((p : ℂ) - 1) - ((p : ℂ) + 1)))
      | 6 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 -
            ((ℓ : ℂ) - 1) * (sqq + 1) / ((p : ℂ) * (ℓ : ℂ) ^ k) *
              (sqq * ((p : ℂ) - 1) - ((p : ℂ) + 1)))
      | 7 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 -
            ((ℓ : ℂ) - 1) * (q - 1) / ((p : ℂ) * (ℓ : ℂ) ^ k) * ((p : ℂ) - 1)) := by
  have hℓ_ne : (ℓ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  obtain ⟨hq, hq2, he1, hsqq, hsps, hexpN, hsParam⟩ :=
    mod_one_complex_eqs hp hp2 hℓ hℓ2 hk hord hmod
  dsimp only at hq hq2 he1 hsqq hsps hexpN hsParam ⊢
  rw [← Int.cast_natCast (R := ℂ), d2Case1Weight_coe hp hp2 hℓ hℓ2 hk hord hmod hε i]
  fin_cases i <;> rw [d2Case1WeightInt_apply] <;> dsimp only <;> push_cast <;>
    simp only [hq2, he1, hsps, hexpN, hsParam, ← hsqq, hq] <;>
    field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, hℓ_ne]

/-- Verbatim `ℂ` / `Real.sqrt` companion identities matching every frequency row of Table 1
(`main.tex:1220–1228`). -/
theorem d2Case1Freq_complex {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hmod : ℓ % p = 1) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : Fin 8) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k
    let aPos : ℂ :=
      (p : ℂ) ^ (eTot ℓ k - 1) + (ε : ℂ) * ((p : ℂ) - 1) * (sqrtPStar p ^ eTot ℓ k / p)
    let aNeg : ℂ := (p : ℂ) ^ (eTot ℓ k - 1) - (ε : ℂ) * (sqrtPStar p ^ eTot ℓ k / p)
    (d2Case1Freq p ℓ k ε i : ℂ) = match i with
      | 0 => aPos - 1
      | 1 => (q - 1) * ((ℓ : ℂ) - 1) / (ℓ : ℂ) ^ k * aPos
      | 2 => (q - 1) * ((ℓ : ℂ) ^ k - (ℓ : ℂ) + 1) / (ℓ : ℂ) ^ k * aPos
      | 3 => ((p : ℂ) - 1) / 2 * aNeg
      | 4 => ((p : ℂ) - 1) / 2 * aNeg
      | 5 => (q - 1) * ((ℓ : ℂ) - 1) * ((p : ℂ) - 1) / (2 * (ℓ : ℂ) ^ k) * aNeg
      | 6 => (q - 1) * ((ℓ : ℂ) ^ k - (ℓ : ℂ) + 1) * ((p : ℂ) - 1) / (2 * (ℓ : ℂ) ^ k) * aNeg
      | 7 => ((p : ℂ) - 1) * (q - 1) / 2 * aNeg := by
  have hℓ_ne : (ℓ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h2div : ((((p - 1) / 2 : ℕ) : ℤ) : ℂ) = ((p : ℂ) - 1) / 2 := by
    have h2C : (2 : ℂ) * (((p - 1) / 2 : ℕ) : ℂ) = ((p - 1 : ℕ) : ℂ) := by
      exact_mod_cast (by omega : 2 * ((p - 1) / 2) = p - 1)
    rw [Nat.cast_sub hp.pos, Nat.cast_one] at h2C; rw [Int.cast_natCast]; linear_combination h2C / 2
  obtain ⟨_, _, _, _, hsps, hexpN, _⟩ := mod_one_complex_eqs hp hp2 hℓ hℓ2 hk hord hmod
  dsimp only at hsps hexpN ⊢
  rw [← Int.cast_natCast (R := ℂ), d2Case1Freq_coe hp hp2 hℓ hℓ2 hk hord hmod hε i]
  fin_cases i <;> rw [d2Case1FreqInt_apply] <;> dsimp only <;>
    (repeat rw [Int.cast_mul]) <;> (try rw [h2div]) <;> push_cast <;> simp only [hsps, hexpN] <;>
    field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, hℓ_ne]

/-- Verbatim `ℂ` / `Real.sqrt` companion identities matching every weight row of Table 2
(`main.tex:1249–1256`). -/
theorem d2Case2Weight_complex {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hmod : ℓ % p = 1) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : Fin 6) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k
    let sqq : ℂ := (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
    let sps : ℂ := sqrtPStar p ^ eTot ℓ k
    (d2Case2Weight p ℓ k ε i : ℂ) = match i with
      | 0 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1)
      | 1 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 + sqq * ((p : ℂ) - 1) / p -
            ((ℓ : ℂ) - 1) * (q + sqq) * ((p : ℂ) - 1) / ((p : ℂ) * (ℓ : ℂ) ^ k))
      | 2 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 -
            ((ℓ : ℂ) - 1) * (q + sqq) * ((p : ℂ) - 1) / ((p : ℂ) * (ℓ : ℂ) ^ k))
      | 3 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / p * ((p : ℂ) - 1) - ((ℓ : ℂ) - 1) * (q - 1) / (ℓ : ℂ) ^ k)
      | 4 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 - 2 * sqq / p -
            ((ℓ : ℂ) - 1) * (sqq + 1) / ((p : ℂ) * (ℓ : ℂ) ^ k) * (sqq * ((p : ℂ) - 1) - p))
      | 5 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 -
            ((ℓ : ℂ) - 1) * (sqq + 1) / ((p : ℂ) * (ℓ : ℂ) ^ k) *
              (sqq * ((p : ℂ) - 1) - p)) := by
  have hℓ_ne : (ℓ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  obtain ⟨hq, hq2, he1, hsqq, hsps, hexpN, hsParam⟩ :=
    mod_one_complex_eqs hp hp2 hℓ hℓ2 hk hord hmod
  dsimp only at hq hq2 he1 hsqq hsps hexpN hsParam ⊢
  rw [← Int.cast_natCast (R := ℂ), d2Case2Weight_coe hp hp2 hℓ hℓ2 hk hord hmod hε i]
  fin_cases i <;> rw [d2Case2WeightInt_apply] <;> dsimp only <;> push_cast <;>
    simp only [hq2, he1, hsps, hexpN, hsParam, ← hsqq, hq] <;>
    field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, hℓ_ne]

/-- Verbatim `ℂ` / `Real.sqrt` companion identities matching every frequency row of Table 2
(`main.tex:1249–1256`). -/
theorem d2Case2Freq_complex {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hmod : ℓ % p = 1) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : Fin 6) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k
    let aPos : ℂ :=
      (p : ℂ) ^ (eTot ℓ k - 1) + (ε : ℂ) * ((p : ℂ) - 1) * (sqrtPStar p ^ eTot ℓ k / p)
    let aNeg : ℂ := (p : ℂ) ^ (eTot ℓ k - 1) - (ε : ℂ) * (sqrtPStar p ^ eTot ℓ k / p)
    (d2Case2Freq p ℓ k ε i : ℂ) = match i with
      | 0 => aPos - 1
      | 1 => (q - 1) * ((ℓ : ℂ) - 1) / (ℓ : ℂ) ^ k * aPos
      | 2 => (q - 1) * ((ℓ : ℂ) ^ k - (ℓ : ℂ) + 1) / (ℓ : ℂ) ^ k * aPos
      | 3 => ((p : ℂ) - 1) * aNeg
      | 4 => (q - 1) * ((ℓ : ℂ) - 1) * ((p : ℂ) - 1) / (2 * (ℓ : ℂ) ^ k) * aNeg
      | 5 => (q - 1) * (2 * (ℓ : ℂ) ^ k - (ℓ : ℂ) + 1) * ((p : ℂ) - 1) / (2 * (ℓ : ℂ) ^ k) *
          aNeg := by
  have hℓ_ne : (ℓ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  obtain ⟨_, _, _, _, hsps, hexpN, _⟩ := mod_one_complex_eqs hp hp2 hℓ hℓ2 hk hord hmod
  dsimp only at hsps hexpN ⊢
  rw [← Int.cast_natCast (R := ℂ), d2Case2Freq_coe hp hp2 hℓ hℓ2 hk hord hmod hε i]
  fin_cases i <;> rw [d2Case2FreqInt_apply] <;> dsimp only <;> push_cast <;>
    simp only [hsps, hexpN] <;>
    field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, hℓ_ne]

end ArithmeticAndComplexTables

end Papers.arxiv_2510_25578
