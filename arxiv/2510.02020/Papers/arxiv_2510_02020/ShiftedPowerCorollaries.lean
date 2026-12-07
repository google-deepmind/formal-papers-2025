module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Zheng, Nung-Sing Sze, Zejun Huang, "The
   dimension and Bose distance of some BCH codes of length $\frac{q^{m}-1}λ$", arXiv:2510.02020
   (v2), https://arxiv.org/abs/2510.02020. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02020.ShiftedPowerParams
public import Papers.arxiv_2510_02020.NarrowSenseDimension
public import Papers.arxiv_2510_02020.NonNarrowSense

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# Shifted-Power Dimension Corollaries and Strict-Optimality Witnesses

Formalizes the shifted-power dimension corollaries (`\lambda \delta = a q^{h+k} + b`) from
Section 7 and the single-parity-check strict-optimality counterexamples from Section 8 of Run
Zheng, Nung-Sing Sze, and Zejun Huang, *The dimension and Bose distance of some BCH codes of
length $\frac{q^m-1}{\lambda}$* (`arXiv:2510.02020v2`), under standard Lean axioms.

* **Main declarations**: `finrank_narrowSenseBCHCode_shiftedPower_odd`,
  `finrank_narrowSenseBCHCode_shiftedPower_even_zero`,
  `finrank_narrowSenseBCHCode_shiftedPower_even_zero_eq_literal`,
  `finrank_narrowSenseBCHCode_shiftedPower_even_pos`,
  `finrank_narrowSenseBCHCode_shiftedPower_even_pos_eq_literal`,
  `counterexample_shiftedPower_cor5e1`, `exists_counterexample_shiftedPower_cor5e1`,
  `parityCheckCode`, `finrank_parityCheckCode`, `hammingMinDist_parityCheckCode`,
  `not_isDimensionOptimalLinearCode_of_hammingMinDist_eq_two`,
  `not_isOptimalLinearCode_nonNarrowSense_ternary_80`,
  `exists_not_isOptimalLinearCode_nonNarrowSense_ternary_80`,
  `not_isOptimalLinearCode_nonNarrowSense_quaternary_255`,
  `exists_not_isOptimalLinearCode_nonNarrowSense_quaternary_255`.
* **Source correspondence**: Section 7 Corollary `example1` Eq. `(cor52)` (`L1405–1413`),
  Corollary `example2` repaired Eq. `(69)` (`L1494–1502`) and repaired Eq. `(cor5e1)`
  (`L1514–1529`); Section 8 optimality definition (`L1349`) and Examples 1–2 (`L1769–1780`).
* **Source notes**: (1) In Corollary `example2` (`k = 0`, Eq. `(69)`), the floor around
  $(a - 1)(3 + (-1)^\lambda) / (2\lambda)$ is omitted; equality with the literal unfloored form
  holds when $2\lambda \mid (a - 1)(3 + (-1)^\lambda)$
  (`finrank_narrowSenseBCHCode_shiftedPower_even_zero_eq_literal`). (2) In Corollary `example2`
  (`k ≥ 1`, Eq. `(cor5e1)`), the faulty $-\frac{m(q - 1)(q^{k - 1} - 1)}{2\lambda}$ term from
  literal `\tilde{f}(\delta)` cancels against the repaired `\tilde{f}` correction, leaving a
  parity-independent two-branch formula (`finrank_narrowSenseBCHCode_shiftedPower_even_pos`); for
  $(q, m, \lambda, n, k, a, b, \delta) = (3, 14, 2, 2391484, 2, 1, 85, 9884)$, the true dimension
  is `2299994` whereas literal Eq. `(cor5e1)` yields `2299980`
  (`counterexample_shiftedPower_cor5e1`). (3) In Section 8 (`L1780`), the `[80, 76, 2]` ternary
  and `[255, 251, 2]` quaternary BCH codes are distance-optimal by the Hamming bound, yet fail
  dimension-optimality and strict optimality (`L1349`) against the single-parity-check codes
  `[80, 79, 2]` and `[255, 254, 2]` (`not_isOptimalLinearCode_nonNarrowSense_ternary_80`,
  `not_isOptimalLinearCode_nonNarrowSense_quaternary_255`).
-/

public section

namespace Papers.arxiv_2510_02020

open Finset

/-! ### Section 7 Corollary `example1`: odd-degree shifted-power dimension Eq. `(cor52)` -/

section OddShiftedPower

private lemma odd_shifted_delta_bounds {m q lam k a b δ : ℕ} (hm5 : 5 ≤ m)
    (hq : 2 ≤ q) (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1) (hb1 : lam ≤ b)
    (hb2 : b ≤ q ^ (m / 2 - k + 1)) (hδ_eq : lam * δ = a * q ^ (m / 2 + k) + b) :
    2 ≤ δ ∧ δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1 := by
  have hq3 : 8 ≤ q ^ (m / 2 + k) := calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
    _ ≤ q ^ (m / 2 + k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hδ2 : 2 ≤ δ := by
    by_contra hlt
    have hle : lam * δ ≤ lam * 1 := Nat.mul_le_mul_left lam (by omega)
    nlinarith
  have hx_eq : lam * (δ - 1) = a * q ^ (m / 2 + k) + (b - lam) := by
    rw [Nat.mul_sub_one, hδ_eq]; omega
  have hb_lt : b - lam < q ^ (m / 2 + k) :=
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (show m / 2 - k + 1 ≤ m / 2 + k by
      omega))
  have ha_le : a * q ^ (m / 2 + k) ≤ (q - 1) * q ^ (m / 2 + k) := Nat.mul_le_mul_right _ ha2
  have hq_sub : (q - 1) * q ^ (m / 2 + k) + q ^ (m / 2 + k) = q ^ (m / 2 + k + 1) := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega), pow_succ']
  have hhi_exp : m / 2 + k + 1 ≤ (2 * m - 1) / 3 + 1 := by omega
  have hx_lt : lam * (δ - 1) < q ^ ((2 * m - 1) / 3 + 1) :=
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hhi_exp)
  exact ⟨hδ2, (le_div_add_one_iff_mul_pred_lt_pow hq hlam
    (dvd_pow_sub_one_of_dvd hdvd _) (by omega)).mpr hx_lt⟩

/-- **Section 7 Corollary `example1` (Eq. `(cor52)`)**: closed-form dimension of the narrow-sense
BCH code `C_{(q, n, δ)}` for odd `m ≥ 5`, `n = (q ^ m - 1) / lam`, and
`lam * δ = a * q ^ (m / 2 + k) + b` with `1 ≤ k ≤ (2 * m - 1) / 3 - m / 2`, `1 ≤ a ≤ q - 1`, and
`lam ≤ b ≤ q ^ (m / 2 - k + 1)`. -/
theorem finrank_narrowSenseBCHCode_shiftedPower_odd (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n k a b δ : ℕ} [NeZero n]
    (hm : Odd m) (hm5 : 5 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (ha1 : 1 ≤ a) (ha2 : a ≤ Fintype.card F - 1)
    (hb1 : lam ≤ b) (hb2 : b ≤ Fintype.card F ^ (m / 2 - k + 1))
    (hδ_eq : lam * δ = a * Fintype.card F ^ (m / 2 + k) + b) :
    (Module.finrank F (narrowSenseBCHCode F n β δ) : ℚ) =
      let q := Fintype.card F
      if a * q ^ (2 * k - 1) + lam ≤ b then
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) +
          ((q : ℚ) - 1) / (lam : ℚ) * (m : ℚ) * (a : ℚ) ^ 2 *
            (q : ℚ) ^ (2 * (k : ℤ) - 3) * (((q : ℚ) - 1) * (k : ℚ) + 1)
      else
        (n : ℚ) - ((q : ℚ) - 1) / (lam : ℚ) * (m : ℚ) * (a : ℚ) * (q : ℚ) ^ (m / 2 + k - 1) +
          ((q : ℚ) - 1) / (lam : ℚ) * (m : ℚ) * (a : ℚ) * (q : ℚ) ^ (2 * (k : ℤ) - 3) *
            ((a : ℚ) * ((q : ℚ) - 1) * (k : ℚ) + (a : ℚ) - (q : ℚ)) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨hδ2, hδ_hi⟩ :=
    odd_shifted_delta_bounds hm5 hq hlam hdvd hk1 hk2 ha1 ha2 hb1 hb2 hδ_eq
  rw [finrank_narrowSenseBCHCode_odd F hm (by omega) hlam hdvd hn hβ hδ2 hδ_hi]
  have hsub := NCount_sub_fDelta_shiftedPower_odd hm hq hlam hdvd hk1 hk2 ha1 ha2 hb1 hb2 hδ_eq
  dsimp only
  by_cases hgt : a * q ^ (2 * k - 1) + lam ≤ b
  · simp only [hgt, ↓reduceIte] at hsub ⊢; rw [hsub]; ring
  · simp only [hgt, ↓reduceIte] at hsub ⊢; rw [hsub]; ring

end OddShiftedPower

/-! ### Section 7 Corollary `example2`, case `k = 0`: repaired Eq. `(69)` -/

section EvenZeroShiftedPower

private lemma even_zero_shifted_delta_bounds {m q lam a b δ : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hq : 2 ≤ q) (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1)
    (hb1 : lam ≤ b) (hb2 : b ≤ q ^ (m / 2)) (hδ_eq : lam * δ = a * q ^ (m / 2) + b) :
    2 ≤ δ ∧ δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1 ∧
      δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1 := by
  have hq2 : 4 ≤ q ^ (m / 2) := calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
    _ ≤ q ^ (m / 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hδ2 : 2 ≤ δ := by
    by_contra hlt
    have hle : lam * δ ≤ lam * 1 := Nat.mul_le_mul_left lam (by omega)
    nlinarith
  have hx_eq : lam * (δ - 1) = a * q ^ (m / 2) + (b - lam) := by
    rw [Nat.mul_sub_one, hδ_eq]; omega
  have ha_le : a * q ^ (m / 2) ≤ (q - 1) * q ^ (m / 2) := Nat.mul_le_mul_right _ ha2
  have hq_sub : (q - 1) * q ^ (m / 2) + q ^ (m / 2) = q ^ (m / 2 + 1) := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega), pow_succ']
  have hx_lt1 : lam * (δ - 1) < q ^ (m / 2 + 1) := by omega
  have hh_le : m / 2 + 1 ≤ (2 * m - 1) / 3 + 1 := by rcases hm with ⟨u, rfl⟩; omega
  have hx_lt2 : lam * (δ - 1) < q ^ ((2 * m - 1) / 3 + 1) :=
    lt_of_lt_of_le hx_lt1 (Nat.pow_le_pow_right (by omega) hh_le)
  exact ⟨hδ2,
    (le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _) (by omega)).mpr
      hx_lt1,
    (le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _) (by omega)).mpr
      hx_lt2⟩

/-- **Section 7 Corollary `example2`, case `k = 0` (repaired Eq. `(69)`)**: exact dimension of
`C_{(q, n, δ)}` for even `m ≥ 4`, `n = (q ^ m - 1) / lam`, and `lam * δ = a * q ^ (m / 2) + b`
with `1 ≤ a ≤ q - 1` and `lam ≤ b ≤ q ^ (m / 2)`, preserving the floor around
`(a - 1)(3 + (-1) ^ lam) / (2 * lam)`. -/
theorem finrank_narrowSenseBCHCode_shiftedPower_even_zero (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {m lam n a b δ : ℕ} [NeZero n]
    (hm : Even m) (hm4 : 4 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (ha1 : 1 ≤ a) (ha2 : a ≤ Fintype.card F - 1) (hb1 : lam ≤ b)
    (hb2 : b ≤ Fintype.card F ^ (m / 2))
    (hδ_eq : lam * δ = a * Fintype.card F ^ (m / 2) + b) :
    (Module.finrank F (narrowSenseBCHCode F n β δ) : ℚ) =
      let q := Fintype.card F
      let S := ∑ t ∈ Finset.Icc 1 a, ((((2 * t) / lam : ℕ) : ℚ) - ((t / lam : ℕ) : ℚ))
      let fl := (⌊(((a : ℤ) - 1 : ℤ) : ℚ) * (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ))⌋ : ℚ)
      if b < a + lam then
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) +
          (m : ℚ) * (((a : ℚ) + (b : ℚ) - (lam : ℚ)) / (lam : ℚ) -
            (((2 * a) / lam : ℕ) : ℚ) + S) -
          (m : ℚ) / 2 * fl
      else if ¬ lam ∣ 2 * a then
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) + (m : ℚ) * S - (m : ℚ) / 2 * fl
      else
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) + (m : ℚ) * S - (m : ℚ) / 2 * fl - (m : ℚ) / 2 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨hδ2, hδ_mid, hδ_hi⟩ :=
    even_zero_shifted_delta_bounds hm hm4 hq hlam hdvd ha1 ha2 hb1 hb2 hδ_eq
  rw [finrank_narrowSenseBCHCode_even_eq_literal F hm hm4 hlam hdvd hn hβ hδ2 hδ_hi
      (Or.inr (Or.inl hδ_mid)),
    fTildeDelta_shiftedPower_even_zero hq hlam hdvd ha1 ha2 hb1 hb2 hδ_eq,
    gDelta_shiftedPower_even_zero hq hlam hdvd ha1 ha2 hb1 hb2 hδ_eq]
  dsimp only
  by_cases hlt : b < a + lam
  · have hnot : ¬ (a + lam ≤ b ∧ lam ∣ 2 * a) := fun h ↦ by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), Int.cast_add, Int.cast_zero, add_zero]
    ring
  · by_cases hdvd2 : lam ∣ 2 * a
    · have hcond : a + lam ≤ b ∧ lam ∣ 2 * a := ⟨by omega, hdvd2⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        ite_eq_right_iff.mpr (fun h ↦ absurd hdvd2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), Int.cast_add, Int.cast_one]
      ring
    · have hnot : ¬ (a + lam ≤ b ∧ lam ∣ 2 * a) := fun h ↦ hdvd2 h.2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        ite_eq_left_iff.mpr (fun h ↦ absurd hdvd2 h),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), Int.cast_add, Int.cast_zero, add_zero]
      ring

/-- Conditional match to literal Eq. `(69)` when `(2 * lam) ∣ (a - 1) * (3 + (-1) ^ lam)`. -/
theorem finrank_narrowSenseBCHCode_shiftedPower_even_zero_eq_literal (F : Type*) {E : Type*}
    [Field F] [Fintype F] [Field E] [Algebra F E] {m lam n a b δ : ℕ} [NeZero n]
    (hm : Even m) (hm4 : 4 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (ha1 : 1 ≤ a) (ha2 : a ≤ Fintype.card F - 1) (hb1 : lam ≤ b)
    (hb2 : b ≤ Fintype.card F ^ (m / 2))
    (hδ_eq : lam * δ = a * Fintype.card F ^ (m / 2) + b)
    (hdvd_fl : (2 * (lam : ℤ)) ∣ ((a : ℤ) - 1) * (3 + (-1 : ℤ) ^ lam)) :
    (Module.finrank F (narrowSenseBCHCode F n β δ) : ℚ) =
      let q := Fintype.card F
      let S := ∑ t ∈ Finset.Icc 1 a, ((((2 * t) / lam : ℕ) : ℚ) - ((t / lam : ℕ) : ℚ))
      if b < a + lam then
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) +
          (m : ℚ) * (((a : ℚ) + (b : ℚ) - (lam : ℚ)) / (lam : ℚ) -
            (((2 * a) / lam : ℕ) : ℚ) + S) -
          (m : ℚ) * ((a : ℚ) - 1) * (3 + (-1 : ℚ) ^ lam) / (4 * (lam : ℚ))
      else if ¬ lam ∣ 2 * a then
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) + (m : ℚ) * S -
          (m : ℚ) * ((a : ℚ) - 1) * (3 + (-1 : ℚ) ^ lam) / (4 * (lam : ℚ))
      else
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) + (m : ℚ) * S -
          (m : ℚ) * ((a : ℚ) - 1) * (3 + (-1 : ℚ) ^ lam) / (4 * (lam : ℚ)) - (m : ℚ) / 2 := by
  rw [finrank_narrowSenseBCHCode_shiftedPower_even_zero F hm hm4 hlam hdvd hn hβ ha1 ha2 hb1 hb2
    hδ_eq]
  obtain ⟨u, hu⟩ := hdvd_fl
  have hlamQ : (2 * (lam : ℚ)) ≠ 0 := by positivity
  have huQ : (((a : ℤ) - 1 : ℤ) : ℚ) * (3 + (-1 : ℚ) ^ lam) = (2 * (lam : ℚ)) * (u : ℚ) := by
    exact_mod_cast hu
  have hdiv :
      (((a : ℤ) - 1 : ℤ) : ℚ) * (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ)) = (u : ℚ) := by
    rw [huQ, mul_div_cancel_left₀ _ hlamQ]
  have hfl :
      (⌊(((a : ℤ) - 1 : ℤ) : ℚ) * (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ))⌋ : ℚ) =
        ((a : ℚ) - 1) * (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ)) := by
    rw [hdiv, Int.floor_intCast, ← hdiv]; push_cast; rfl
  dsimp only; rw [hfl]; split_ifs <;> ring

end EvenZeroShiftedPower

/-! ### Section 7 Corollary `example2`, case `k ≥ 1`: repaired Eq. `(cor5e1)` & counterexample -/

section EvenPosShiftedPower

private lemma even_pos_shifted_delta_bounds {m q lam k a b δ : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hq : 2 ≤ q) (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (ha1 : 1 ≤ a) (ha2 : a ≤ q - 1) (hb1 : lam ≤ b)
    (hb2 : b ≤ q ^ (m / 2 - k)) (hδ_eq : lam * δ = a * q ^ (m / 2 + k) + b) :
    2 ≤ δ ∧ δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1 ∧
      ¬ δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1 ∧ kDelta m q lam δ = k := by
  have hq3 : 8 ≤ q ^ (m / 2 + k) := calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
    _ ≤ q ^ (m / 2 + k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hδ2 : 2 ≤ δ := by
    by_contra hlt
    have hle : lam * δ ≤ lam * 1 := Nat.mul_le_mul_left lam (by omega)
    nlinarith
  have hx_eq : lam * (δ - 1) = a * q ^ (m / 2 + k) + (b - lam) := by
    rw [Nat.mul_sub_one, hδ_eq]; omega
  have hx_lo : q ^ (m / 2 + k) ≤ lam * (δ - 1) :=
    le_trans (Nat.le_mul_of_pos_left _ ha1) (hx_eq ▸ Nat.le_add_right _ _)
  have hb_lt : b - lam < q ^ (m / 2 + k) :=
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (show m / 2 - k ≤ m / 2 + k by
      omega))
  have ha_le : a * q ^ (m / 2 + k) ≤ (q - 1) * q ^ (m / 2 + k) := Nat.mul_le_mul_right _ ha2
  have hq_sub : (q - 1) * q ^ (m / 2 + k) + q ^ (m / 2 + k) = q ^ (m / 2 + k + 1) := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega), pow_succ']
  have hx_hi : lam * (δ - 1) < q ^ (m / 2 + k + 1) := by omega
  have hhi_exp : m / 2 + k + 1 ≤ (2 * m - 1) / 3 + 1 := by rcases hm with ⟨u, rfl⟩; omega
  have hx_top : lam * (δ - 1) < q ^ ((2 * m - 1) / 3 + 1) :=
    lt_of_lt_of_le hx_hi (Nat.pow_le_pow_right (by omega) hhi_exp)
  have hδ_hi := (le_div_add_one_iff_mul_pred_lt_pow hq hlam
    (dvd_pow_sub_one_of_dvd hdvd _) (by omega)).mpr hx_top
  have hnot_le : ¬ δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1 := fun hle ↦ by
    have hlt := (le_div_add_one_iff_mul_pred_lt_pow hq hlam
      (dvd_pow_sub_one_of_dvd hdvd _) (by omega)).mp hle
    have hpow : q ^ (m / 2 + 1) ≤ q ^ (m / 2 + k) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hx_half : q ^ (m / 2) ≤ lam * (δ - 1) :=
    le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)) hx_lo
  have hlog_lo := sub_le_logOffset_of_pow_le (m := m) hq hx_lo
  have hlog_hi := add_logOffset_lt_of_lt_pow hq hx_half hx_hi
  have hk_eq : kDelta m q lam δ = k := by rw [kDelta_def]; omega
  exact ⟨hδ2, hδ_hi, hnot_le, hk_eq⟩

/-- **Section 7 Corollary `example2`, case `k ≥ 1` (repaired Eq. `(cor5e1)`)**: exact dimension
of `C_{(q, n, δ)}` for even `m ≥ 4`, `n = (q ^ m - 1) / lam`, and `lam * δ = a * q ^ (m / 2 + k)
+ b` with `1 ≤ k ≤ (2 * m - 1) / 3 - m / 2`, `1 ≤ a ≤ q - 1`, and `lam ≤ b ≤ q ^ (m / 2 - k)`.
The spurious `-(m * (q - 1) * (q ^ (k - 1) - 1)) / (2 * lam)` term from literal `\tilde{f}`
cancels against `fTildeDeltaRepaired - fTildeDelta`, making the dimension parity-independent in
`lam`. -/
theorem finrank_narrowSenseBCHCode_shiftedPower_even_pos (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {m lam n k a b δ : ℕ} [NeZero n]
    (hm : Even m) (hm4 : 4 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (ha1 : 1 ≤ a) (ha2 : a ≤ Fintype.card F - 1)
    (hb1 : lam ≤ b) (hb2 : b ≤ Fintype.card F ^ (m / 2 - k))
    (hδ_eq : lam * δ = a * Fintype.card F ^ (m / 2 + k) + b) :
    (Module.finrank F (narrowSenseBCHCode F n β δ) : ℚ) =
      let q := Fintype.card F
      if a * q ^ (2 * k) + lam < b then
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) +
          (m : ℚ) * (((q : ℚ) - 1) / (lam : ℚ)) * (a : ℚ) ^ 2 * (q : ℚ) ^ (2 * k - 2) *
            (((k : ℚ) - 1 / 2) * ((q : ℚ) - 1) + (q : ℚ))
      else
        (n : ℚ) +
          (m : ℚ) * (((q : ℚ) - 1) / (lam : ℚ)) * (a : ℚ) * (q : ℚ) ^ (2 * k - 2) *
            ((a : ℚ) * ((k : ℚ) - 1 / 2) * ((q : ℚ) - 1) + ((a : ℚ) - 1) * (q : ℚ)) -
          (m : ℚ) * (a : ℚ) * (q : ℚ) ^ (m / 2 + k - 1) * (((q : ℚ) - 1) / (lam : ℚ)) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨hδ2, hδ_hi, hnot_le, hk_eq⟩ :=
    even_pos_shifted_delta_bounds hm hm4 hq hlam hdvd hk1 hk2 ha1 ha2 hb1 hb2 hδ_eq
  have hfin := finrank_narrowSenseBCHCode_even F hm hm4 hlam hdvd hn hβ hδ2 hδ_hi
  have hsub := fTildeDeltaRepaired_sub_fTildeDelta m (Fintype.card F) lam δ
  have hdef := evenDefect_shiftedPower_pos hm hq hlam hdvd hk1 hk2 ha1 ha2 hb1 hb2 hδ_eq
  have hpowZ : (Fintype.card F : ℚ) ^ ((kDelta m (Fintype.card F) lam δ : ℤ) - 1) =
      (Fintype.card F : ℚ) ^ (k - 1) := by
    rw [hk_eq, ← zpow_natCast, show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega]
  have hsplit : (n : ℚ) - (m : ℚ) * ((NCount (Fintype.card F) δ : ℚ) -
        fTildeDeltaRepaired m (Fintype.card F) lam δ) -
      (m : ℚ) / 2 * (gDelta m (Fintype.card F) lam δ : ℚ) =
      (n : ℚ) - ((m : ℚ) * ((NCount (Fintype.card F) δ : ℚ) -
          fTildeDelta m (Fintype.card F) lam δ) +
        (m : ℚ) / 2 * (gDelta m (Fintype.card F) lam δ : ℚ)) +
      (m : ℚ) * (fTildeDeltaRepaired m (Fintype.card F) lam δ -
        fTildeDelta m (Fintype.card F) lam δ) := by ring
  rw [hfin, hsplit]
  dsimp only
  by_cases hgt : a * Fintype.card F ^ (2 * k) + lam < b <;> by_cases hO : Odd lam
  · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (Or.inr hO) hc)] at hsub
    rw [ite_eq_left_iff.mpr (fun hc ↦ absurd ⟨hgt, hO⟩ hc)] at hdef
    rw [hsub, hdef, ite_eq_left_iff.mpr (fun hc ↦ absurd hgt hc)]
    ring
  · rw [ite_eq_right_iff.mpr (fun hc ↦ False.elim (hO (Or.resolve_left hc hnot_le))),
      hpowZ] at hsub
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc.2 hO),
      ite_eq_left_iff.mpr (fun hc ↦ absurd hgt hc)] at hdef
    rw [hsub, hdef, ite_eq_left_iff.mpr (fun hc ↦ absurd hgt hc)]
    ring
  · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (Or.inr hO) hc)] at hsub
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc.1 hgt),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hgt),
      ite_eq_left_iff.mpr (fun hc ↦ absurd hO hc)] at hdef
    rw [hsub, hdef, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hgt)]
    ring
  · rw [ite_eq_right_iff.mpr (fun hc ↦ False.elim (hO (Or.resolve_left hc hnot_le))),
      hpowZ] at hsub
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc.1 hgt),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hgt),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hO)] at hdef
    rw [hsub, hdef, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hgt)]
    ring

/-- Conditional match to literal Eq. `(cor5e1)` when `lam` is odd or `k = 1`. -/
theorem finrank_narrowSenseBCHCode_shiftedPower_even_pos_eq_literal (F : Type*) {E : Type*}
    [Field F] [Fintype F] [Field E] [Algebra F E] {m lam n k a b δ : ℕ} [NeZero n]
    (hm : Even m) (hm4 : 4 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (ha1 : 1 ≤ a) (ha2 : a ≤ Fintype.card F - 1)
    (hb1 : lam ≤ b) (hb2 : b ≤ Fintype.card F ^ (m / 2 - k))
    (hδ_eq : lam * δ = a * Fintype.card F ^ (m / 2 + k) + b) (hcond : Odd lam ∨ k = 1) :
    (Module.finrank F (narrowSenseBCHCode F n β δ) : ℚ) =
      let q := Fintype.card F
      if a * q ^ (2 * k) + lam < b ∧ Odd lam then
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) +
          (m : ℚ) * (((q : ℚ) - 1) / (lam : ℚ)) * (a : ℚ) ^ 2 * (q : ℚ) ^ (2 * k - 2) *
            (((k : ℚ) - 1 / 2) * ((q : ℚ) - 1) + (q : ℚ))
      else if a * q ^ (2 * k) + lam < b then
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) +
          (m : ℚ) * (((q : ℚ) - 1) / (lam : ℚ)) * (a : ℚ) ^ 2 * (q : ℚ) ^ (2 * k - 2) *
            (((k : ℚ) - 1 / 2) * ((q : ℚ) - 1) + (q : ℚ)) -
          (m : ℚ) * ((q : ℚ) - 1) * ((q : ℚ) ^ (k - 1) - 1) / (2 * (lam : ℚ))
      else if Odd lam then
        (n : ℚ) +
          (m : ℚ) * (((q : ℚ) - 1) / (lam : ℚ)) * (a : ℚ) * (q : ℚ) ^ (2 * k - 2) *
            ((a : ℚ) * ((k : ℚ) - 1 / 2) * ((q : ℚ) - 1) + ((a : ℚ) - 1) * (q : ℚ)) -
          (m : ℚ) * (a : ℚ) * (q : ℚ) ^ (m / 2 + k - 1) * (((q : ℚ) - 1) / (lam : ℚ))
      else
        (n : ℚ) +
          (m : ℚ) * (((q : ℚ) - 1) / (lam : ℚ)) * (a : ℚ) * (q : ℚ) ^ (2 * k - 2) *
            ((a : ℚ) * ((k : ℚ) - 1 / 2) * ((q : ℚ) - 1) + ((a : ℚ) - 1) * (q : ℚ)) -
          (m : ℚ) * (a : ℚ) * (q : ℚ) ^ (m / 2 + k - 1) * (((q : ℚ) - 1) / (lam : ℚ)) -
          (m : ℚ) * ((q : ℚ) - 1) * ((q : ℚ) ^ (k - 1) - 1) / (2 * (lam : ℚ)) := by
  rw [finrank_narrowSenseBCHCode_shiftedPower_even_pos F hm hm4 hlam hdvd hn hβ hk1 hk2 ha1 ha2
    hb1 hb2 hδ_eq]
  dsimp only
  rcases hcond with hO | rfl
  · by_cases hgt : a * Fintype.card F ^ (2 * k) + lam < b <;> simp [hgt, hO]
  · by_cases hgt : a * Fintype.card F ^ (2 * 1) + lam < b <;>
      by_cases hO : Odd lam <;> simp [hgt, hO]

/-- Over `F = ZMod 3` (`q = 3`), `m = 14`, `lam = 2`, `n = 2391484`, `k = 2`, `a = 1`, `b = 85`,
and `δ = 9884`, all hypotheses of Corollary `example2` (`k ≥ 1`) hold together with
`1 * 3 ^ (2 * 2) + 2 < 85` and `Even 2`, yet
`Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) = 2299994 ≠ 2299980`
(the literal Eq. `(cor5e1)` value). -/
theorem counterexample_shiftedPower_cor5e1 {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {β : E} (hβ : IsPrimitiveRoot β 2391484) :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    Even 14 ∧ 4 ≤ 14 ∧ 1 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 3) - 1 ∧
      2391484 = (Fintype.card (ZMod 3) ^ 14 - 1) / 2 ∧
      1 ≤ 2 ∧ 2 ≤ (2 * 14 - 1) / 3 - 14 / 2 ∧ 1 ≤ 1 ∧ 1 ≤ Fintype.card (ZMod 3) - 1 ∧
      2 ≤ 85 ∧ 85 ≤ Fintype.card (ZMod 3) ^ (14 / 2 - 2) ∧ ¬ Fintype.card (ZMod 3) ∣ 85 ∧
      2 * 9884 = 1 * Fintype.card (ZMod 3) ^ (14 / 2 + 2) + 85 ∧
      1 * Fintype.card (ZMod 3) ^ (2 * 2) + 2 < 85 ∧ Even 2 ∧
      Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) = 2299994 ∧
      (2391484 : ℚ) - 14 * (NCount 3 9884 : ℚ) +
          14 * (((3 : ℚ) - 1) / 2) * (1 : ℚ) ^ 2 * (3 : ℚ) ^ (2 * 2 - 2) *
            (((2 : ℚ) - 1 / 2) * ((3 : ℚ) - 1) + 3) -
          14 * ((3 : ℚ) - 1) * ((3 : ℚ) ^ (2 - 1) - 1) / (2 * 2) = 2299980 ∧
      (Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) : ℚ) ≠
        (2391484 : ℚ) - 14 * (NCount 3 9884 : ℚ) +
          14 * (((3 : ℚ) - 1) / 2) * (1 : ℚ) ^ 2 * (3 : ℚ) ^ (2 * 2 - 2) *
            (((2 : ℚ) - 1 / 2) * ((3 : ℚ) - 1) + 3) -
          14 * ((3 : ℚ) - 1) * ((3 : ℚ) ^ (2 - 1) - 1) / (2 * 2) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hfinQ :
      (Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) : ℚ) = 2299994 := by
    rw [finrank_narrowSenseBCHCode_shiftedPower_even_pos (ZMod 3) (m := 14) (lam := 2)
      (n := 2391484) (k := 2) (a := 1) (b := 85) (δ := 9884) (by decide) (by decide) (by decide)
      (by decide) (by decide) hβ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    dsimp only
    rw [show Fintype.card (ZMod 3) = 3 by decide, ite_eq_left_iff.mpr (by decide),
      show NCount 3 9884 = 6589 by decide]
    norm_num
  have hfin :
      Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) = 2299994 := by
    exact_mod_cast hfinQ
  have hlit :
      (2391484 : ℚ) - 14 * (NCount 3 9884 : ℚ) +
          14 * (((3 : ℚ) - 1) / 2) * (1 : ℚ) ^ 2 * (3 : ℚ) ^ (2 * 2 - 2) *
            (((2 : ℚ) - 1 / 2) * ((3 : ℚ) - 1) + 3) -
          14 * ((3 : ℚ) - 1) * ((3 : ℚ) ^ (2 - 1) - 1) / (2 * 2) = 2299980 := by
    rw [show NCount 3 9884 = 6589 by decide]; norm_num
  have hneq :
      (Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) : ℚ) ≠
        (2391484 : ℚ) - 14 * (NCount 3 9884 : ℚ) +
          14 * (((3 : ℚ) - 1) / 2) * (1 : ℚ) ^ 2 * (3 : ℚ) ^ (2 * 2 - 2) *
            (((2 : ℚ) - 1 / 2) * ((3 : ℚ) - 1) + 3) -
          14 * ((3 : ℚ) - 1) * ((3 : ℚ) ^ (2 - 1) - 1) / (2 * 2) := by
    rw [hfinQ, hlit]; norm_num
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, hfin, hlit, hneq⟩

/-- Unconditional existence of a degree-14 extension `E` of `ZMod 3` and a primitive `2391484`-th
root of unity `β : E` realizing `counterexample_shiftedPower_cor5e1`. -/
theorem exists_counterexample_shiftedPower_cor5e1 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (β : E),
      IsPrimitiveRoot β 2391484 ∧
      Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) = 2299994 ∧
      (Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 2391484 β 9884) : ℚ) ≠
        (2391484 : ℚ) - 14 * (NCount 3 9884 : ℚ) +
          14 * (((3 : ℚ) - 1) / 2) * (1 : ℚ) ^ 2 * (3 : ℚ) ^ (2 * 2 - 2) *
            (((2 : ℚ) - 1 / 2) * ((3 : ℚ) - 1) + 3) -
          14 * ((3 : ℚ) - 1) * ((3 : ℚ) ^ (2 - 1) - 1) / (2 * 2) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨E, fField, fFin, fAlg, _, β, _, _, hβ, _⟩ :=
    exists_primitiveElement_and_primitiveRoot (ZMod 3) (m := 14) (lam := 2)
      (by decide) (by decide) (by decide)
  let _ : Field E := fField; let _ : Fintype E := fFin; let _ : Algebra (ZMod 3) E := fAlg
  rw [show (Fintype.card (ZMod 3) ^ 14 - 1) / 2 = 2391484 by decide] at hβ
  have hce := counterexample_shiftedPower_cor5e1 hβ
  exact ⟨E, fField, fFin, fAlg, β, hβ,
    hce.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hce.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end EvenPosShiftedPower

/-! ### Section 8 strict-optimality note: `[80,76,2]` and `[255,251,2]` witnesses -/

section OptimalityErratum

/-- Single-parity-check linear code of length `n` over `F`, consisting of words
`c : Fin n → F` with `∑ i, c i = 0`, instantiated on `TauCeti.singleParityCheckCode F (Fin n)`. -/
def parityCheckCode (F : Type*) [Field F] (n : ℕ) : TauCeti.LinearCode F (Fin n) :=
  TauCeti.singleParityCheckCode F (Fin n)

/-- Definitional unfolding of `parityCheckCode`. -/
theorem parityCheckCode_def (F : Type*) [Field F] (n : ℕ) :
    parityCheckCode F n = TauCeti.singleParityCheckCode F (Fin n) := by rfl

/-- Membership characterization for `parityCheckCode`. -/
@[simp] theorem mem_parityCheckCode {F : Type*} [Field F] {n : ℕ} {c : Fin n → F} :
    c ∈ parityCheckCode F n ↔ ∑ i, c i = 0 :=
  TauCeti.mem_singleParityCheckCode F (Fin n)

/-- For any field `F` and `n : ℕ`, `Module.finrank F (parityCheckCode F n) = n - 1`. -/
theorem finrank_parityCheckCode (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F (parityCheckCode F n) = n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [parityCheckCode_def, TauCeti.singleParityCheckCode_eq_top_of_isEmpty, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · have heq : TauCeti.repetitionCode F (Fin n) =
        Submodule.span F ({Function.const (Fin n) (1 : F)} : Set (Fin n → F)) := by
      ext x
      simp only [TauCeti.mem_repetitionCode, Submodule.mem_span_singleton]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by ext i; simpa using congrFun ha i⟩,
        fun ⟨a, ha⟩ ↦ ⟨a, by ext i; simpa using congrFun ha i⟩⟩
    have hne : Function.const (Fin n) (1 : F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, hn⟩)
    have hrep : Module.finrank F (TauCeti.repetitionCode F (Fin n)) = 1 := by
      rw [heq, finrank_span_singleton hne]
    have hdual := Submodule.finrank_add_finrank_euclideanDual (TauCeti.repetitionCode F (Fin n))
    rw [TauCeti.euclideanDual_repetitionCode, Fintype.card_fin, hrep,
      ← parityCheckCode_def] at hdual
    omega

/-- For `2 ≤ n` over any field `F`, `parityCheckCode F n` has minimum Hamming distance `2`. -/
theorem hammingMinDist_parityCheckCode (F : Type*) [Field F] [DecidableEq F] {n : ℕ}
    (hn : 2 ≤ n) : (parityCheckCode F n : Set (Fin n → F)).hammingMinDist = 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let w : Fin n → F := fun i ↦ if i = i0 then 1 else if i = i1 then -1 else 0
  have hwi0 : w i0 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hwi1 : w i1 = -1 := by simp [w, h01.symm]
  have hw_mem : w ∈ parityCheckCode F n := by
    rw [mem_parityCheckCode, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hzero : ∑ i ∈ (Finset.univ.erase i0).erase i1, w i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        simp [w, hi.1, hi.2.1]
    rw [hwi0, hwi1, hzero, add_zero, add_neg_cancel]
  have hw_ne : w ≠ 0 := fun h ↦ one_ne_zero (hwi0.symm.trans (congrFun h i0))
  have hw_wt : hammingNorm w = 2 := by
    rw [hammingNorm]
    have hflt : Finset.univ.filter (fun i ↦ w i ≠ 0) = {i0, i1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hi0 : i = i0
      · subst hi0; simp [w]
      · by_cases hi1 : i = i1
        · subst hi1; simp [w, hi0]
        · simp [w, hi0, hi1]
    rw [hflt, Finset.card_pair h01]
  have hnt : (parityCheckCode F n : Set (Fin n → F)).Nontrivial :=
    ⟨w, hw_mem, 0, (parityCheckCode F n).zero_mem, hw_ne⟩
  apply le_antisymm
  · exact hw_wt ▸ Set.hammingMinDist_le_hammingNorm (parityCheckCode F n).zero_mem hw_mem hw_ne
  · rw [Set.le_hammingMinDist_iff hnt]
    intro x hx y hy hxy
    have hz_mem : x - y ∈ parityCheckCode F n := (parityCheckCode F n).sub_mem hx hy
    have hz_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hdist : hammingDist x y = hammingNorm (x - y) := by
      simp [hammingDist, hammingNorm, sub_ne_zero]
    rw [hdist]
    by_contra hlt
    have hpos : 0 < hammingNorm (x - y) := Finset.card_pos.mpr
      (by obtain ⟨k, hk⟩ := Function.ne_iff.mp hz_ne
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
    have h1 : hammingNorm (x - y) = 1 := by omega
    rw [hammingNorm, Finset.card_eq_one] at h1
    obtain ⟨k, hk⟩ := h1
    have hzk : (x - y) k ≠ 0 := by
      have hk_mem : k ∈ Finset.univ.filter (fun i ↦ (x - y) i ≠ 0) :=
        hk ▸ Finset.mem_singleton_self k
      exact (Finset.mem_filter.mp hk_mem).2
    have hsum : ∑ i, (x - y) i = (x - y) k := Finset.sum_eq_single k
      (fun i _ hik ↦ by
        by_contra hzi
        exact hik (Finset.mem_singleton.mp (hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩)))
      (fun h ↦ absurd (Finset.mem_univ k) h)
    rw [mem_parityCheckCode, hsum] at hz_mem
    exact hzk hz_mem

/-- Any linear code `C` of length `n ≥ 2` with minimum distance `2` and dimension `< n - 1` fails
dimension-optimality and strict optimality, witnessed by `parityCheckCode F n`. -/
theorem not_isDimensionOptimalLinearCode_of_hammingMinDist_eq_two {F : Type*} [Field F]
    [DecidableEq F] {n : ℕ} {C : TauCeti.LinearCode F (Fin n)} (hn : 2 ≤ n)
    (hd : (C : Set (Fin n → F)).hammingMinDist = 2) (hdim : Module.finrank F C < n - 1) :
    ¬ IsDimensionOptimalLinearCode C ∧ ¬ IsOptimalLinearCode C := by
  have hne_dim : ¬ IsDimensionOptimalLinearCode C := fun hdim_opt ↦
    (isDimensionOptimalLinearCode_iff.mp hdim_opt).2
      ⟨parityCheckCode F n, by rw [finrank_parityCheckCode]; exact hdim,
        by rw [hammingMinDist_parityCheckCode F hn, hd]⟩
  exact ⟨hne_dim, fun hopt ↦ hne_dim (isOptimalLinearCode_iff.mp hopt).1⟩

/-- The `[80, 76, 2]` ternary BCH codes `bchCode F 80 β 2 b` (`b ∈ [11, 17] ∪ [21, 25]`) are
distance-optimal, yet fail dimension-optimality and strict optimality against `[80, 79, 2]`
(`parityCheckCode F 80`). -/
theorem not_isOptimalLinearCode_nonNarrowSense_ternary_80 (F : Type*) {E : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Field E] [Algebra F E]
    (hq3 : Fintype.card F = 3) {β : E} (hβ : IsPrimitiveRoot β 80) {b : ℕ}
    (hb : b ∈ Icc 11 17 ∪ Icc 21 25) :
    ¬ IsDimensionOptimalLinearCode (bchCode F 80 β 2 b) ∧
      ¬ IsOptimalLinearCode (bchCode F 80 β 2 b) := by
  obtain ⟨hdim, _, hd, _⟩ := example_nonNarrowSense_ternary_80 F hq3 hβ hb
  exact not_isDimensionOptimalLinearCode_of_hammingMinDist_eq_two (by omega) hd (by omega)

/-- Existence witness over `ZMod 3` for the `[80, 76, 2]` non-narrow-sense BCH codes:
distance-optimal, yet neither dimension-optimal nor strictly optimal. -/
theorem exists_not_isOptimalLinearCode_nonNarrowSense_ternary_80 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (β : E),
      IsPrimitiveRoot β 80 ∧ ∀ b ∈ Icc 11 17 ∪ Icc 21 25,
        Module.finrank (ZMod 3) (bchCode (ZMod 3) 80 β 2 b) = 76 ∧
        (bchCode (ZMod 3) 80 β 2 b : Set (Fin 80 → ZMod 3)).hammingMinDist = 2 ∧
        IsDistanceOptimalLinearCode (bchCode (ZMod 3) 80 β 2 b) ∧
        ¬ IsDimensionOptimalLinearCode (bchCode (ZMod 3) 80 β 2 b) ∧
        ¬ IsOptimalLinearCode (bchCode (ZMod 3) 80 β 2 b) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨E, fField, fFin, fAlg, _, β, _, _, hβ, _⟩ :=
    exists_primitiveElement_and_primitiveRoot (ZMod 3) (m := 4) (lam := 1) (by decide) (by decide)
      (by decide)
  let _ : Field E := fField; let _ : Fintype E := fFin; let _ : Algebra (ZMod 3) E := fAlg
  rw [show (Fintype.card (ZMod 3) ^ 4 - 1) / 1 = 80 by decide] at hβ
  refine ⟨E, fField, fFin, fAlg, β, hβ, fun b hb ↦ ?_⟩
  obtain ⟨hdim, _, hd, hdopt⟩ :=
    example_nonNarrowSense_ternary_80 (ZMod 3) (by decide) hβ hb
  obtain ⟨hnd, hno⟩ :=
    not_isOptimalLinearCode_nonNarrowSense_ternary_80 (ZMod 3) (by decide) hβ hb
  exact ⟨hdim, hd, hdopt, hnd, hno⟩

/-- The `[255, 251, 2]` quaternary BCH codes `bchCode F 255 β 2 b`
(`b ∈ [18, 30] ∪ [35, 46] ∪ [52, 62]`) are distance-optimal, yet fail dimension-optimality and
strict optimality against `[255, 254, 2]` (`parityCheckCode F 255`). -/
theorem not_isOptimalLinearCode_nonNarrowSense_quaternary_255 (F : Type*) {E : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Field E] [Algebra F E]
    (hq4 : Fintype.card F = 4) {β : E} (hβ : IsPrimitiveRoot β 255) {b : ℕ}
    (hb : b ∈ Icc 18 30 ∪ Icc 35 46 ∪ Icc 52 62) :
    ¬ IsDimensionOptimalLinearCode (bchCode F 255 β 2 b) ∧
      ¬ IsOptimalLinearCode (bchCode F 255 β 2 b) := by
  obtain ⟨hdim, _, hd, _⟩ := example_nonNarrowSense_quaternary_255 F hq4 hβ hb
  exact not_isDimensionOptimalLinearCode_of_hammingMinDist_eq_two (by omega) hd (by omega)

/-- Existence witness over `GaloisField 2 2` for the `[255, 251, 2]` non-narrow-sense BCH codes:
distance-optimal, yet neither dimension-optimal nor strictly optimal. -/
theorem exists_not_isOptimalLinearCode_nonNarrowSense_quaternary_255 :
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (GaloisField 2 2) E) (β : E),
      IsPrimitiveRoot β 255 ∧ ∀ b ∈ Icc 18 30 ∪ Icc 35 46 ∪ Icc 52 62,
        Module.finrank (GaloisField 2 2) (bchCode (GaloisField 2 2) 255 β 2 b) = 251 ∧
        (bchCode (GaloisField 2 2) 255 β 2 b : Set (Fin 255 → GaloisField 2 2)).hammingMinDist =
          2 ∧
        IsDistanceOptimalLinearCode (bchCode (GaloisField 2 2) 255 β 2 b) ∧
        ¬ IsDimensionOptimalLinearCode (bchCode (GaloisField 2 2) 255 β 2 b) ∧
        ¬ IsOptimalLinearCode (bchCode (GaloisField 2 2) 255 β 2 b) := by
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hq4 : Fintype.card (GaloisField 2 2) = 4 :=
    Nat.card_eq_fintype_card.symm.trans (by simpa using GaloisField.card 2 2 (by norm_num))
  obtain ⟨E, fField, fFin, fAlg, _, β, _, _, hβ, _⟩ :=
    exists_primitiveElement_and_primitiveRoot (GaloisField 2 2) (m := 4) (lam := 1)
      (by omega) (by omega) (by rw [hq4]; decide)
  rw [hq4, show (4 ^ 4 - 1) / 1 = 255 by norm_num] at hβ
  let _ : Field E := fField; let _ : Fintype E := fFin
  let _ : Algebra (GaloisField 2 2) E := fAlg
  refine ⟨E, fField, fFin, fAlg, β, hβ, fun b hb ↦ ?_⟩
  obtain ⟨hdim, _, hd, hdopt⟩ := example_nonNarrowSense_quaternary_255 (GaloisField 2 2) hq4 hβ hb
  obtain ⟨hnd, hno⟩ :=
    not_isOptimalLinearCode_nonNarrowSense_quaternary_255 (GaloisField 2 2) hq4 hβ hb
  exact ⟨hdim, hd, hdopt, hnd, hno⟩

end OptimalityErratum

end Papers.arxiv_2510_02020
