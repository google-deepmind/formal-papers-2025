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

public import Papers.arxiv_2510_02020.NarrowSenseDimension
public import Papers.arxiv_2510_02020.NarrowSenseBose
public import Papers.arxiv_2510_02020.NonNarrowSense

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# Narrow-Sense BCH Corollaries and Table 1 Examples

Formalizes the Section 1 designed-distance range comparison, the Section 5 explicit dimension
corollaries (Corollary `CC`, Eq. `(cor2e1)`, and Corollary `hlx`, Eq. `(cor3e0)`), and all eight
parameter families in Section 6 Table 1 of Run Zheng, Nung-Sing Sze, and
Zejun Huang, *The dimension and Bose distance of some BCH codes of length
$\frac{q^m-1}{\lambda}$* (`arXiv:2510.02020v2`), under standard Lean axioms.

* **Main declarations**: `designedDistance_range_le`,
  `finrank_narrowSenseBCHCode_even_le_succ`, `finrank_narrowSenseBCHCode_odd_le_add_two`,
  `table1_row1_ternary_40_delta_2`, `table1_row2_ternary_40_delta_3_4`,
  `table1_row3_ternary_40_delta_5`, `table1_row4_ternary_40_delta_6_7`,
  `table1_row5_ternary_40_delta_8`, `table1_row6_ternary_121_delta_6_7`,
  `table1_row7_ternary_121_delta_9_10`, `table1_row8_quaternary_85_delta_4_5`,
  `exists_table1_ternary_40`, `exists_table1_ternary_121`, `exists_table1_quaternary_85`.
* **Source correspondence**: Section 1 range inequality (`L187`); Section 5 Corollary `CC`
  (Eq. `(cor2e1)`, `L1076–1091`) and Corollary `hlx` (Eq. `(cor3e0)`, `L1133–1153`);
  Section 6 Table 1 (`\label{table1}`, `L1363–1380`).
* **Source notes**: None.
-/

public section

namespace Papers.arxiv_2510_02020

open Finset Polynomial

/-! ### Section 1 range-comparison inequality -/

/-- **Section 1 range comparison (`L187`)**: for `4 ≤ m`, `2 ≤ q`, and `1 ≤ lam`,
`((q ^ ((m + 1) / 2) - 1) / lam) * q ^ ⌈(m - 4) / 6⌉ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam`. -/
theorem designedDistance_range_le {m q lam : ℕ} (hm4 : 4 ≤ m) (hq : 2 ≤ q) (hlam : 1 ≤ lam) :
    ((q ^ ((m + 1) / 2) - 1 : ℚ) / lam) * (q : ℚ) ^ (((m - 4) + 5) / 6) ≤
      (q ^ ((2 * m - 1) / 3 + 1) - 1 : ℚ) / lam := by
  have hexp : (m + 1) / 2 + ((m - 4) + 5) / 6 ≤ (2 * m - 1) / 3 + 1 := by omega
  have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hlam0 : (0 : ℚ) < (lam : ℚ) := by exact_mod_cast hlam
  rw [div_mul_eq_mul_div, sub_mul, one_mul, ← pow_add]
  exact div_le_div_of_nonneg_right
    (sub_le_sub (pow_le_pow_right₀ hq1 hexp) (one_le_pow₀ hq1)) hlam0.le

/-! ### Private algebraic and digit-truncation helpers for Corollaries `CC` and `hlx` -/

private lemma natCast_div_sub_of_dvd {lam C x y : ℕ} (hlam : 1 ≤ lam) (hC : lam ∣ C) :
    (((x + C) / lam : ℕ) : ℚ) - (((y + C) / lam : ℕ) : ℚ) =
      ((x / lam : ℕ) : ℚ) - ((y / lam : ℕ) : ℚ) := by
  rcases hC with ⟨k, rfl⟩
  rw [add_comm x _, add_comm y _, Nat.mul_add_div hlam, Nat.mul_add_div hlam]; push_cast; ring

private lemma natCast_add_mul_div_sub {lam k x : ℕ} (hlam : 1 ≤ lam) :
    (((x + lam * k) / lam : ℕ) : ℚ) - ((x / lam : ℕ) : ℚ) = (k : ℚ) := by
  rw [add_comm x _, Nat.mul_add_div hlam]; push_cast; ring

private lemma natCast_div_add_mul_pow_sub {q lam e x y c : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) :
    (((x + c * q ^ e) / lam : ℕ) : ℚ) - (((y + c * q ^ e) / lam : ℕ) : ℚ) =
      (((x + c) / lam : ℕ) : ℚ) - (((y + c) / lam : ℕ) : ℚ) := by
  have hqe := Nat.one_le_pow e q (by omega)
  rw [show x + c * q ^ e = (x + c) + c * (q ^ e - 1) by zify [hqe]; ring,
    show y + c * q ^ e = (y + c) + c * (q ^ e - 1) by zify [hqe]; ring]
  exact natCast_div_sub_of_dvd hlam (dvd_mul_of_dvd_right (dvd_pow_sub_one_of_dvd hdvd e) c)

private lemma natCast_div_add_mul_q_sub {q lam x c : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) :
    (((x + c * q) / lam : ℕ) : ℚ) - (((x + c) / lam : ℕ) : ℚ) =
      (c : ℚ) * ((q : ℚ) - 1) / (lam : ℚ) := by
  rcases dvd_mul_of_dvd_right hdvd c with ⟨k, hk⟩
  have hzk : (lam * k : ℤ) = (c : ℤ) * ((q : ℤ) - 1) := by
    have h0 : lam * k = c * (q - 1) := hk.symm; zify [show 1 ≤ q by omega] at h0; exact h0
  have h2 : (lam : ℚ) * (k : ℚ) = (c : ℚ) * ((q : ℚ) - 1) := by exact_mod_cast hzk
  have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
  rw [show x + c * q = (x + c) + lam * k by zify [show 1 ≤ q by omega]; linarith,
    natCast_add_mul_div_sub hlam]; field_simp [hlamQ]; linarith

private lemma sum_digit_range_eq_of_lt_pow {q x h K : ℕ} (hq : 2 ≤ q) (hKh : K ≤ h)
    (hlt : ∑ ℓ ∈ Finset.range h, digit q x ℓ * q ^ ℓ < q ^ K) :
    ∑ ℓ ∈ Finset.range h, digit q x ℓ * q ^ ℓ = ∑ ℓ ∈ Finset.range K, digit q x ℓ * q ^ ℓ := by
  have h1 := sum_digit_mul_pow hq h x
  have h2 : x % q ^ h = x % q ^ K :=
    (Nat.mod_eq_of_lt (h1 ▸ hlt)).symm.trans (Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow q hKh))
  rw [h1, h2, ← sum_digit_mul_pow hq K x]

private lemma sum_Icc_one_cast_rat (a : ℕ) :
    ∑ t ∈ Finset.Icc 1 a, (t : ℚ) = (a : ℚ) * ((a : ℚ) + 1) / 2 := by
  induction a with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

private lemma sum_Ico_one_cast_rat (a : ℕ) :
    ∑ t ∈ Finset.Ico 1 a, (t : ℚ) = (a : ℚ) * ((a : ℚ) - 1) / 2 := by
  rcases a with _ | n
  · simp
  · rw [show Finset.Ico 1 (n + 1) = Finset.Icc 1 n from rfl, sum_Icc_one_cast_rat]
    push_cast; ring

private lemma sum_mul_q_sub_two_mul {q lam : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (S : Finset ℕ) :
    ∑ t ∈ S, ((((t * q + t) / lam : ℕ) : ℚ) - (((2 * t) / lam : ℕ) : ℚ)) =
      (((q : ℚ) - 1) / (lam : ℚ)) * ∑ t ∈ S, (t : ℚ) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h := natCast_div_add_mul_q_sub hq hlam hdvd (x := t) (c := t)
  rw [show t + t * q = t * q + t by ring, show t + t = 2 * t by ring] at h; rw [h]; ring

/-! ### Section 5 Corollary `CC` (even `m`, Eq. `(cor2e1)`) -/

/-- **Corollary `CC` (Eq. `(cor2e1)`)**: for even `m ≥ 4`, `1 ≤ lam`, `lam ∣ q - 1`,
`n = (q ^ m - 1) / lam`, and `2 ≤ δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1` (`q = Fintype.card F`),
the dimension of `narrowSenseBCHCode F n β δ` satisfies the four-branch explicit formula. -/
theorem finrank_narrowSenseBCHCode_even_le_succ (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Even m) (hm4 : 4 ≤ m)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1) (hn : n = (Fintype.card F ^ m - 1) / lam)
    {β : E} (hβ : IsPrimitiveRoot β n) (hδ2 : 2 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ (m / 2 + 1) - 1) / lam + 1) :
    let q := Fintype.card F; let h := m / 2
    let dh := digit q (lam * (δ - 1)) h; let d0 := digit q (lam * (δ - 1)) 0
    let low := ∑ ℓ ∈ Finset.range h, digit q (lam * (δ - 1)) ℓ * q ^ ℓ
    (Module.finrank F (narrowSenseBCHCode F n β δ) : ℚ) =
      if δ ≤ (q ^ h - 1) / lam + 1 then (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ)
      else if dh ≤ low ∧ lam ∣ 2 * dh then
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) +
          (m : ℚ) * ∑ t ∈ Finset.Icc 1 dh, ((((2 * t) / lam : ℕ) : ℚ) - ((t / lam : ℕ) : ℚ)) -
          (m : ℚ) / 2 * (⌊(3 + (-1 : ℚ) ^ lam) * ((dh : ℚ) - 1) / (2 * (lam : ℚ))⌋ : ℚ) -
          (m : ℚ) / 2
      else if dh ≤ low then
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) +
          (m : ℚ) * ∑ t ∈ Finset.Icc 1 dh, ((((2 * t) / lam : ℕ) : ℚ) - ((t / lam : ℕ) : ℚ)) -
          (m : ℚ) / 2 * (⌊(3 + (-1 : ℚ) ^ lam) * ((dh : ℚ) - 1) / (2 * (lam : ℚ))⌋ : ℚ)
      else
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) +
          (m : ℚ) * (∑ t ∈ Finset.Icc 1 dh, ((((2 * t) / lam : ℕ) : ℚ) - ((t / lam : ℕ) : ℚ)) +
            (((d0 + dh) / lam : ℕ) : ℚ) - (((2 * dh) / lam : ℕ) : ℚ)) -
          (m : ℚ) / 2 * (⌊(3 + (-1 : ℚ) ^ lam) * ((dh : ℚ) - 1) / (2 * (lam : ℚ))⌋ : ℚ) := by
  dsimp only
  set q := Fintype.card F; set h := m / 2; set x := lam * (δ - 1)
  set dh := digit q x h; set d0 := digit q x 0
  set low := ∑ ℓ ∈ Finset.range h, digit q x ℓ * q ^ ℓ
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq0 : 0 < q := by omega
  have hexp_le : h + 1 ≤ (2 * m - 1) / 3 + 1 := by omega
  have hδ_hi' : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1 :=
    hδ_hi.trans (Nat.add_le_add_right (Nat.div_le_div_right
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right hq0 hexp_le) 1)) 1)
  rw [finrank_narrowSenseBCHCode_even_eq_literal F hm hm4 hlam hdvd hn hβ hδ2 hδ_hi'
    (Or.inr (Or.inl hδ_hi)), show NCount (Fintype.card F) δ = NCount q δ from rfl]
  change _ = _
  by_cases h1 : δ ≤ (q ^ h - 1) / lam + 1
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc, fTildeDelta_of_le h1, gDelta_of_le h1]; ring
  · have h1_gt : (q ^ h - 1) / lam + 1 < δ := not_le.mp h1
    have hx_lo : q ^ h ≤ x := by_contra fun hlt ↦
      h1 ((le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd h)
        (by omega)).mpr (not_le.mp hlt))
    have hx_hi : x < q ^ (h + 1) := (le_div_add_one_iff_mul_pred_lt_pow hq hlam
      (dvd_pow_sub_one_of_dvd hdvd (h + 1)) (by omega)).mp hδ_hi
    have hk0 : kDelta m q lam δ = 0 := by rw [kDelta_def]; exact logOffset_eq_zero hq hx_lo hx_hi
    have hs0 : sDelta m q lam δ = 0 := by
      rw [sDelta_def]
      exact minPosShift_eq_zero_of_logOffset_zero hm hq hx_lo (kDelta_def _ _ _ _ ▸ hk0)
    have hdh_pos : 0 < dh := digit_top_pos_of_mem_Ico hq hx_lo hx_hi
    have hdh_lt : dh < q := digit_lt hq0 x h
    have hw : wDelta m q lam δ = dh * q ^ h := by
      rw [wDelta_def, hk0, hs0, add_zero, Int.toNat_natCast, add_zero,
        Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    have hmu : muEven m q lam δ = min low dh := by
      rw [muEven_def, hk0, hs0, Nat.sub_zero, sub_zero, Int.toNat_natCast, add_zero,
        Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add,
        Nat.sub_self, pow_zero, mul_one]
    have hf_sub : (((muEven m q lam δ + wDelta m q lam δ) / lam : ℕ) : ℚ) -
        (((muEven m q lam δ / q + wDelta m q lam δ) / lam : ℕ) : ℚ) =
        (((min low dh + dh) / lam : ℕ) : ℚ) - ((dh / lam : ℕ) : ℚ) := by
      rw [Nat.div_eq_of_lt (lt_of_le_of_lt (hmu ▸ min_le_right low dh) hdh_lt), hmu, hw,
        natCast_div_add_mul_pow_sub hq hlam hdvd, zero_add]
    have htau : tauDelta m q lam δ = if dh ≤ low ∧ lam ∣ 2 * dh then 1 else 0 := by
      rw [tauDelta_def, hk0, add_zero, Finset.sum_Ico_succ_top le_rfl,
        Finset.sum_Ico_succ_top le_rfl]
      simp only [Finset.Ico_self, Finset.sum_empty, zero_add, Nat.sub_self, pow_zero, mul_one]
      congr 1; exact propext ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨a, b⟩ ↦ ⟨a, hdh_pos, b⟩⟩
    have hIcc_split : ∑ t ∈ Finset.Icc 1 dh, ((((2 * t) / lam : ℕ) : ℚ) - ((t / lam : ℕ) : ℚ)) =
        ∑ t ∈ Finset.Ico 1 dh, ((((2 * t) / lam : ℕ) : ℚ) - ((t / lam : ℕ) : ℚ)) +
          ((((2 * dh) / lam : ℕ) : ℚ) - ((dh / lam : ℕ) : ℚ)) :=
      Finset.sum_Ico_succ_top (a := 1) hdh_pos _
    rw [fTildeDelta_of_Ioc h1_gt hδ_hi, gDelta_of_Ioc h1_gt hδ_hi]
    dsimp only; rw [hf_sub, htau, ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
      show (((dh : ℤ) - 1 : ℤ) : ℚ) * (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ)) =
        (3 + (-1 : ℚ) ^ lam) * ((dh : ℚ) - 1) / (2 * (lam : ℚ)) by push_cast; ring,
      show digit q (lam * (δ - 1)) (m / 2) = dh from rfl]
    by_cases hdh_le : dh ≤ low
    · rw [min_eq_right hdh_le, show dh + dh = 2 * dh by ring]
      by_cases hdvd2 : lam ∣ 2 * dh
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hdh_le, hdvd2⟩ hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hdh_le, hdvd2⟩ hc, hIcc_split]; push_cast; ring
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.2 hdvd2,
          ite_eq_left_iff.mpr fun hc ↦ absurd hdh_le hc,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc.2 hdvd2, hIcc_split]; push_cast; ring
    · have hlow_lt : low < dh := not_le.mp hdh_le
      have hlow_eq : low = d0 := by
        simpa [low, d0, Finset.range_one] using sum_digit_range_eq_of_lt_pow (K := 1) hq
          (by omega) (by simpa only [pow_one] using hlow_lt.trans hdh_lt)
      rw [min_eq_left hlow_lt.le, ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hdh_le,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hdh_le,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hdh_le, hlow_eq, hIcc_split]; push_cast; ring

/-! ### Section 5 Corollary `hlx` (odd `m`, Eq. `(cor3e0)`) -/

/-- **Corollary `hlx` (Eq. `(cor3e0)`)**: for odd `m ≥ 5`, `1 ≤ lam`, `lam ∣ q - 1`,
`n = (q ^ m - 1) / lam`, and `2 ≤ δ ≤ (q ^ (m / 2 + 2) - 1) / lam + 1` (`q = Fintype.card F`),
the dimension of `narrowSenseBCHCode F n β δ` satisfies the five-branch explicit formula. -/
theorem finrank_narrowSenseBCHCode_odd_le_add_two (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Odd m) (hm5 : 5 ≤ m)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1) (hn : n = (Fintype.card F ^ m - 1) / lam)
    {β : E} (hβ : IsPrimitiveRoot β n) (hδ2 : 2 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ (m / 2 + 2) - 1) / lam + 1) :
    let q := Fintype.card F; let h := m / 2
    let dh1 := digit q (lam * (δ - 1)) (h + 1); let dh := digit q (lam * (δ - 1)) h
    let d1 := digit q (lam * (δ - 1)) 1; let d0 := digit q (lam * (δ - 1)) 0
    let low := ∑ ℓ ∈ Finset.range h, digit q (lam * (δ - 1)) ℓ * q ^ ℓ
    (Module.finrank F (narrowSenseBCHCode F n β δ) : ℚ) =
      if δ ≤ (q ^ (h + 1) - 1) / lam + 1 then (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ)
      else if 0 < dh ∧ low < dh1 then
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) +
          (m : ℚ) * ((((d0 + dh1 + dh) / lam : ℕ) : ℚ) - (((2 * dh1 + dh) / lam : ℕ) : ℚ) +
            (dh1 : ℚ) ^ 2 * ((q : ℚ) - 1) / (lam : ℚ) +
            ∑ i ∈ Finset.Icc 1 dh,
              ((((2 * dh1 + i) / lam : ℕ) : ℚ) - (((dh1 + i) / lam : ℕ) : ℚ)))
      else if 0 < dh then
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) +
          (m : ℚ) * ((dh1 : ℚ) ^ 2 * ((q : ℚ) - 1) / (lam : ℚ) +
            ∑ i ∈ Finset.Icc 1 dh,
              ((((2 * dh1 + i) / lam : ℕ) : ℚ) - (((dh1 + i) / lam : ℕ) : ℚ)))
      else if low < dh1 * q then
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) +
          (m : ℚ) * (((dh1 : ℚ) ^ 2 - (dh1 : ℚ) + (d1 : ℚ)) * ((q : ℚ) - 1) / (lam : ℚ) +
            (((d1 + d0 + dh1) / lam : ℕ) : ℚ) - (((d1 + dh1) / lam : ℕ) : ℚ))
      else
        (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) +
          (m : ℚ) * ((dh1 : ℚ) ^ 2 * ((q : ℚ) - 1) / (lam : ℚ)) := by
  dsimp only
  set q := Fintype.card F; set h := m / 2; set x := lam * (δ - 1)
  set dh1 := digit q x (h + 1); set dh := digit q x h
  set d1 := digit q x 1; set d0 := digit q x 0
  set low := ∑ ℓ ∈ Finset.range h, digit q x ℓ * q ^ ℓ
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq0 : 0 < q := by omega
  have hmo : m % 2 = 1 := Nat.odd_iff.mp hm
  have hmoz : (m : ℤ) % 2 = 1 := by exact_mod_cast hmo
  have hexp_le : h + 2 ≤ (2 * m - 1) / 3 + 1 := by omega
  have hδ_hi' : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1 :=
    hδ_hi.trans (Nat.add_le_add_right (Nat.div_le_div_right
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right hq0 hexp_le) 1)) 1)
  rw [finrank_narrowSenseBCHCode_odd F hm (by omega) hlam hdvd hn hβ hδ2 hδ_hi']
  change _ = _
  by_cases h1 : δ ≤ (q ^ (h + 1) - 1) / lam + 1
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc, fDelta_of_le h1]; ring
  · have h1_gt : (q ^ (h + 1) - 1) / lam + 1 < δ := not_le.mp h1
    have hx_lo : q ^ (h + 1) ≤ x := by_contra fun hlt ↦
      h1 ((le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd (h + 1))
        (by omega)).mpr (not_le.mp hlt))
    have hx_hi : x < q ^ (h + 2) := (le_div_add_one_iff_mul_pred_lt_pow hq hlam
      (dvd_pow_sub_one_of_dvd hdvd (h + 2)) (by omega)).mp hδ_hi
    have hx_half : q ^ h ≤ x := le_trans (Nat.pow_le_pow_right hq0 (Nat.le_succ h)) hx_lo
    have hk1 : kDelta m q lam δ = 1 := by
      have hsub := sub_le_logOffset_of_pow_le (m := m) hq hx_lo
      have hadd := add_logOffset_lt_of_lt_pow hq hx_half hx_hi
      rw [kDelta_def]; change logOffset m q x = 1; omega
    have hdh1_pos : 0 < dh1 := digit_top_pos_of_mem_Ico hq hx_lo hx_hi
    have hdh1_lt : dh1 < q := digit_lt hq0 x (h + 1)
    have hdh_lt : dh < q := digit_lt hq0 x h
    have hf_rewrite : fDelta m q lam δ =
        (((muOdd m q lam δ + wDelta m q lam δ) / lam : ℕ) : ℚ) -
          (((muOdd m q lam δ / q + wDelta m q lam δ) / lam : ℕ) : ℚ) +
          (∑ t ∈ TiSet m q lam δ 0, ((((t / q + t) / lam - t / lam : ℕ) : ℚ)) +
          ∑ t ∈ TiSet m q lam δ 1,
            ((((t * q + t) / lam : ℕ) : ℚ) - (((2 * t) / lam : ℕ) : ℚ))) := by
      have hw_le_x : wDelta m q lam δ ≤ x := by refine wDelta_le_self hq ?_; rw [hk1]; exact hx_hi
      rw [fDelta_of_gt h1_gt]; dsimp only
      rw [hk1, Nat.cast_one, sub_self, mul_zero, zero_mul, zero_add,
        show Finset.Icc (-((1 : ℕ) : ℤ) + 1) ((1 : ℕ) : ℤ) = {0, 1} by decide,
        Finset.sum_pair (by decide)]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [mem_TiSet hq0, add_zero, Int.toNat_natCast] at ht
        have hltq2 : t < q ^ 2 := Nat.lt_of_mul_lt_mul_right <| lt_of_lt_of_le
          (ht.2.1.trans_le hw_le_x)
          (by rw [← pow_add, show 2 + h = h + 2 by omega]; exact hx_hi.le)
        rw [mulPowFloor_of_neg q t (by omega), mulPowFloor_of_neg q t (by omega),
          show (-(2 * (0 : ℤ) - 1)).toNat = 1 by decide,
          show (-(2 * (0 : ℤ) - 2)).toNat = 2 by decide,
          pow_one, Nat.div_eq_of_lt hltq2, zero_add,
          Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_left t (t / q)))]
      · refine Finset.sum_congr rfl fun t _ ↦ by
          rw [mul_one, mulPowFloor_of_nonneg q t (by omega), mulPowFloor_of_nonneg q t (by omega),
            show (2 - 1 : ℤ).toNat = 1 by rfl, show (2 - 2 : ℤ).toNat = 0 by rfl,
            pow_one, pow_zero, mul_one, ← two_mul]
    have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
      show NCount (Fintype.card F) δ = NCount q δ from rfl]
    by_cases hdh_pos : 0 < dh
    · have hs0 : sDelta m q lam δ = 0 := by
        rw [sDelta_def]
        exact minPosShift_eq_of_digits hq hx_half (by rw [← kDelta_def, hk1, hmo])
          (by rw [← kDelta_def, hk1, hmoz]; omega)
          (by rw [add_zero, show (((m / 2 : ℕ) : ℤ)).toNat = h by omega]; exact hdh_pos)
          fun s hs1 _ ↦ by rw [← kDelta_def, hk1, hmoz] at hs1; omega
      have hw : wDelta m q lam δ = dh1 * q ^ (h + 1) + dh * q ^ h := by
        rw [wDelta_def, hk1, hs0, add_zero, Int.toNat_natCast,
          show h + 1 + 1 = (h + 1) + 1 by rfl, Finset.sum_Ico_succ_top (by omega),
          Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add, add_comm]
      have hmu : muOdd m q lam δ = min low dh1 := by
        rw [muOdd_def, hk1, hs0, sub_zero, show m / 2 - 1 + 1 = h by omega,
          show (((m / 2 : ℕ) : ℤ) + 1).toNat = h + 1 by omega,
          show m / 2 + 1 + 1 = (h + 1) + 1 by rfl, Finset.sum_Ico_succ_top le_rfl,
          Finset.Ico_self, Finset.sum_empty, zero_add, Nat.sub_self, pow_zero, mul_one]
      have hmu_sub : (((muOdd m q lam δ + wDelta m q lam δ) / lam : ℕ) : ℚ) -
          (((muOdd m q lam δ / q + wDelta m q lam δ) / lam : ℕ) : ℚ) =
          (((min low dh1 + dh1 + dh) / lam : ℕ) : ℚ) - (((dh1 + dh) / lam : ℕ) : ℚ) := by
        rw [Nat.div_eq_of_lt (lt_of_le_of_lt (hmu ▸ min_le_right low dh1) hdh1_lt), hmu, zero_add,
          hw, ← add_assoc, natCast_div_add_mul_pow_sub hq hlam hdvd, add_right_comm _ _ dh,
          add_comm (dh1 * q ^ (h + 1)) dh, natCast_div_add_mul_pow_sub hq hlam hdvd,
          add_right_comm _ dh dh1, add_comm dh dh1]
      have hTi1_eq : TiSet m q lam δ 1 = Finset.Icc 1 dh1 := by
        ext t; rw [mem_TiSet hq0, hk1, show ((1 : ℕ) : ℤ) - 1 = 0 by rfl, Int.toNat_zero,
          pow_zero, show ((h : ℕ) : ℤ) + 1 = (h + 1 : ℕ) by omega, Int.toNat_natCast, hw,
          Finset.mem_Icc]
        have hdh_b : dh * q ^ h < q ^ (h + 1) :=
          pow_succ' q h ▸ Nat.mul_lt_mul_of_pos_right hdh_lt (pow_pos hq0 h)
        refine ⟨fun ⟨ht1, ht2, _⟩ ↦ ⟨ht1, by
          by_contra hgt; have := Nat.mul_le_mul_right (q ^ (h + 1)) (by omega : dh1 + 1 ≤ t)
          rw [add_one_mul] at this; omega⟩, fun ⟨ht1, ht2⟩ ↦ ⟨ht1, lt_of_le_of_lt
          (Nat.mul_le_mul_right _ ht2) (Nat.lt_add_of_pos_right (Nat.mul_pos hdh_pos
          (pow_pos hq0 h))), Nat.not_dvd_of_pos_of_lt ht1 (lt_of_le_of_lt ht2 hdh1_lt)⟩⟩
      have hTi0_eq : TiSet m q lam δ 0 =
          (Finset.Ico q (dh1 * q + dh)).filter (fun t ↦ ¬ q ∣ t) := by
        ext t; rw [mem_TiSet hq0, hk1, sub_zero, Int.toNat_natCast, pow_one, add_zero,
          Int.toNat_natCast, hw, show dh1 * q ^ (h + 1) + dh * q ^ h = (dh1 * q + dh) * q ^ h by
            rw [pow_succ']; ring, Nat.mul_lt_mul_right (pow_pos hq0 h),
          Finset.mem_filter, Finset.mem_Ico]
        tauto
      have hS1_sub : (Finset.Icc q (dh1 * q)).filter (fun t ↦ ¬ q ∣ t) ⊆
          (Finset.Ico q (dh1 * q + dh)).filter (fun t ↦ ¬ q ∣ t) := by
        simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
        exact fun t ⟨⟨h1', h2⟩, hnd⟩ ↦ ⟨⟨h1', by omega⟩, hnd⟩
      have hS_diff : (Finset.Ico q (dh1 * q + dh)).filter (fun t ↦ ¬ q ∣ t) \
          (Finset.Icc q (dh1 * q)).filter (fun t ↦ ¬ q ∣ t) =
          Finset.Ico (dh1 * q + 1) (dh1 * q + dh) := by
        ext t; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
        refine ⟨fun ⟨⟨⟨_, h2⟩, hnd⟩, hnot⟩ ↦ ⟨by by_contra hle; exact hnot ⟨⟨by omega, by omega⟩,
            hnd⟩, h2⟩, fun ⟨h1', h2⟩ ↦ ?_⟩
        have hnd : ¬ q ∣ t := fun hd ↦ by
          have hteq : dh1 * q + (t - dh1 * q) = t := by omega
          rw [← hteq, Nat.dvd_add_right (dvd_mul_left q dh1)] at hd
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : t - dh1 * q < q) hd
        exact ⟨⟨⟨le_trans (Nat.le_mul_of_pos_left q hdh1_pos) (by omega), h2⟩, hnd⟩,
          fun h ↦ by omega⟩
      have hTi0_tail : ∑ t ∈ Finset.Ico (dh1 * q + 1) (dh1 * q + dh),
          ((((t / q + t) / lam - t / lam : ℕ) : ℚ)) =
          ∑ i ∈ Finset.Ico 1 dh,
            ((((2 * dh1 + i) / lam : ℕ) : ℚ) - (((dh1 + i) / lam : ℕ) : ℚ)) := by
        rw [show dh1 * q + 1 = 1 + dh1 * q by ring, show dh1 * q + dh = dh + dh1 * q by ring,
          ← Finset.sum_Ico_add' _ 1 dh (dh1 * q)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        have hdiv : (i + dh1 * q) / q = dh1 := by
          rw [mul_comm dh1 q, add_comm, Nat.mul_add_div hq0, Nat.div_eq_of_lt (hi.2.trans hdh_lt),
            add_zero]
        have hq1 : 1 ≤ q := by omega
        rw [Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_left _ _)), hdiv,
          show dh1 + (i + dh1 * q) = (2 * dh1 + i) + dh1 * (q - 1) by zify [hq1]; ring,
          show i + dh1 * q = (dh1 + i) + dh1 * (q - 1) by zify [hq1]; ring,
          natCast_div_sub_of_dvd hlam (dvd_mul_of_dvd_right hdvd dh1)]
      have hTi_sum : ∑ t ∈ TiSet m q lam δ 0, ((((t / q + t) / lam - t / lam : ℕ) : ℚ)) +
          ∑ t ∈ TiSet m q lam δ 1,
            ((((t * q + t) / lam : ℕ) : ℚ) - (((2 * t) / lam : ℕ) : ℚ)) =
          (dh1 : ℚ) ^ 2 * ((q : ℚ) - 1) / (lam : ℚ) +
            ∑ i ∈ Finset.Ico 1 dh,
              ((((2 * dh1 + i) / lam : ℕ) : ℚ) - (((dh1 + i) / lam : ℕ) : ℚ)) := by
        rw [hTi0_eq, ← Finset.sum_sdiff hS1_sub, hS_diff, adl q lam dh1 hq0 hlam hdvd,
          hTi0_tail, hTi1_eq, sum_mul_q_sub_two_mul hq hlam hdvd, sum_Icc_one_cast_rat]
        field_simp [hlamQ]; ring
      by_cases hlow : low < dh1
      · have hlow_eq : low = d0 := by
          simpa [low, d0, Finset.range_one] using sum_digit_range_eq_of_lt_pow (K := 1) hq
            (by omega) (by simpa only [pow_one] using hlow.trans hdh1_lt)
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hdh_pos, hlow⟩ hc, hf_rewrite, hmu_sub,
          min_eq_left hlow.le, hlow_eq, hTi_sum,
          show Finset.Icc 1 dh = Finset.Ico 1 (dh + 1) from rfl,
          Finset.sum_Ico_succ_top (a := 1) hdh_pos _]; ring
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.2 hlow,
          ite_eq_left_iff.mpr fun hc ↦ absurd hdh_pos hc, hf_rewrite, hmu_sub,
          min_eq_right (not_lt.mp hlow), show dh1 + dh1 + dh = 2 * dh1 + dh by ring, hTi_sum,
          show Finset.Icc 1 dh = Finset.Ico 1 (dh + 1) from rfl,
          Finset.sum_Ico_succ_top (a := 1) hdh_pos _]; ring
    · have hdh0 : dh = 0 := by omega
      have hs1 : sDelta m q lam δ = 1 := by
        rw [sDelta_def]
        refine minPosShift_eq_of_digits hq hx_half (by rw [← kDelta_def, hk1, hmo])
          (by rw [← kDelta_def, hk1, hmoz]; omega) ?_ fun s hs1 _ ↦ ?_
        · rw [show (((m / 2 : ℕ) : ℤ) + 1).toNat = h + 1 by omega]; exact hdh1_pos
        · rw [← kDelta_def, hk1, hmoz] at hs1; obtain rfl : s = 0 := by omega
          rw [add_zero, show (((m / 2 : ℕ) : ℤ)).toNat = h by omega]; exact hdh0
      have hw : wDelta m q lam δ = dh1 * q ^ (h + 1) := by
        rw [wDelta_def, hk1, hs1, show (((h : ℕ) : ℤ) + 1).toNat = h + 1 by omega,
          Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
      have hmu : muOdd m q lam δ = min low (dh1 * q) := by
        rw [muOdd_def, hk1, hs1, show (((h : ℕ) : ℤ) - 1 + 1).toNat = h by omega,
          show h - 1 + 1 = h by omega, show h + 1 + 1 = (h + 1) + 1 by rfl,
          Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top le_rfl,
          Finset.Ico_self, Finset.sum_empty, zero_add, Nat.sub_self, pow_zero,
          show digit q x h = 0 from hdh0, zero_mul, zero_add,
          show h + 1 - h = 1 by omega, pow_one]
      have hTi1_eq : TiSet m q lam δ 1 = Finset.Ico 1 dh1 := by
        ext t; rw [mem_TiSet hq0, hk1, show ((1 : ℕ) : ℤ) - 1 = 0 by rfl, Int.toNat_zero,
          pow_zero, show ((h : ℕ) : ℤ) + 1 = (h + 1 : ℕ) by omega, Int.toNat_natCast, hw,
          Nat.mul_lt_mul_right (pow_pos hq0 (h + 1)), Finset.mem_Ico]
        exact ⟨fun ⟨ht1, ht2, _⟩ ↦ ⟨ht1, ht2⟩, fun ⟨ht1, ht2⟩ ↦
          ⟨ht1, ht2, Nat.not_dvd_of_pos_of_lt ht1 (ht2.trans hdh1_lt)⟩⟩
      have hTi0_eq : TiSet m q lam δ 0 = (Finset.Icc q (dh1 * q)).filter (fun t ↦ ¬ q ∣ t) := by
        ext t; rw [mem_TiSet hq0, hk1, sub_zero, Int.toNat_natCast, pow_one, add_zero,
          Int.toNat_natCast, hw,
          show dh1 * q ^ (h + 1) = (dh1 * q) * q ^ h by rw [pow_succ']; ring,
          Nat.mul_lt_mul_right (pow_pos hq0 h), Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨ht1, ht2, hnd⟩ ↦ ⟨⟨ht1, ht2.le⟩, hnd⟩, fun ⟨⟨ht1, ht2⟩, hnd⟩ ↦
          ⟨ht1, lt_of_le_of_ne ht2 fun heq ↦ hnd (heq ▸ dvd_mul_left q dh1), hnd⟩⟩
      have hTi_sum : ∑ t ∈ TiSet m q lam δ 0, ((((t / q + t) / lam - t / lam : ℕ) : ℚ)) +
          ∑ t ∈ TiSet m q lam δ 1,
            ((((t * q + t) / lam : ℕ) : ℚ) - (((2 * t) / lam : ℕ) : ℚ)) =
          ((dh1 : ℚ) ^ 2 - (dh1 : ℚ)) * ((q : ℚ) - 1) / (lam : ℚ) := by
        rw [hTi0_eq, adl q lam dh1 hq0 hlam hdvd, hTi1_eq, sum_mul_q_sub_two_mul hq hlam hdvd,
          sum_Ico_one_cast_rat]; field_simp [hlamQ]; ring
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hdh_pos,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hdh_pos]
      by_cases hlow : low < dh1 * q
      · have hlow_eq : low = d1 * q + d0 := by
          have hq2 : low < q ^ 2 := hlow.trans
            ((Nat.mul_lt_mul_of_pos_right hdh1_lt hq0).trans_eq (pow_two q).symm)
          have h2 := sum_digit_range_eq_of_lt_pow hq (by omega : 2 ≤ h) hq2
          rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one] at h2
          dsimp only [low]; rw [h2]; ring
        have hmu_eq : muOdd m q lam δ = d1 * q + d0 := by rw [hmu, min_eq_left hlow.le, hlow_eq]
        have hmu_sub : (((muOdd m q lam δ + wDelta m q lam δ) / lam : ℕ) : ℚ) -
            (((muOdd m q lam δ / q + wDelta m q lam δ) / lam : ℕ) : ℚ) =
            (d1 : ℚ) * ((q : ℚ) - 1) / (lam : ℚ) +
              (((d1 + d0 + dh1) / lam : ℕ) : ℚ) - (((d1 + dh1) / lam : ℕ) : ℚ) := by
          have hqsub := natCast_div_add_mul_q_sub hq hlam hdvd (x := d0 + dh1) (c := d1)
          rw [show muOdd m q lam δ / q = d1 by rw [hmu_eq, mul_comm d1 q, Nat.mul_add_div hq0,
              Nat.div_eq_of_lt (digit_lt hq0 x 0), add_zero],
            hmu_eq, hw, natCast_div_add_mul_pow_sub hq hlam hdvd]
          rw [show d0 + dh1 + d1 * q = d1 * q + d0 + dh1 by ring,
            show d0 + dh1 + d1 = d1 + d0 + dh1 by ring] at hqsub
          linarith
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd hlow hc, hf_rewrite, hmu_sub, hTi_sum]
        field_simp [hlamQ]; ring
      · have hmu_eq : muOdd m q lam δ = dh1 * q := by rw [hmu, min_eq_right (not_lt.mp hlow)]
        have hmu_sub : (((muOdd m q lam δ + wDelta m q lam δ) / lam : ℕ) : ℚ) -
            (((muOdd m q lam δ / q + wDelta m q lam δ) / lam : ℕ) : ℚ) =
            (dh1 : ℚ) * ((q : ℚ) - 1) / (lam : ℚ) := by
          rw [show muOdd m q lam δ / q = dh1 by rw [hmu_eq, Nat.mul_div_cancel _ hq0], hmu_eq, hw,
            add_comm (dh1 * q), add_comm dh1, natCast_div_add_mul_q_sub hq hlam hdvd]
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hlow, hf_rewrite, hmu_sub, hTi_sum]
        field_simp [hlamQ]; ring

/-! ### Section 6 Table 1 narrow-sense BCH examples -/

private lemma table1_finrank_le {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m lam n δ q r : ℕ} [NeZero n] (hq : Fintype.card F = q) {β : E}
    (hβ : IsPrimitiveRoot β n)
    (hp : 4 ≤ m ∧ 1 ≤ lam ∧ lam ∣ q - 1 ∧ n = (q ^ m - 1) / lam ∧ 2 ≤ δ ∧
      δ ≤ (q ^ (m - m / 2) - 1) / lam + 1 ∧ m * NCount q δ ≤ n ∧ n - m * NCount q δ = r) :
    Module.finrank F (narrowSenseBCHCode F n β δ) = r := by
  rcases hp with ⟨hm4, hlam, hdvd, hn, hδ2, hδ_lo, hle, hr⟩
  have hq0 : 0 < q := by have := Fintype.one_lt_card (α := F); omega
  have hδ_hi : δ ≤ (q ^ (m - m / 2 + 1) - 1) / lam + 1 := hδ_lo.trans <| Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right hq0 (Nat.le_succ _)) 1)) 1
  have hQ : (Module.finrank F (narrowSenseBCHCode F n β δ) : ℚ) =
      (n : ℚ) - (m : ℚ) * (NCount q δ : ℚ) := by
    rcases Nat.even_or_odd m with hm | hm
    · have hsub : m - m / 2 = m / 2 := by obtain ⟨k, rfl⟩ := hm; omega
      have hlo : δ ≤ (q ^ (m / 2) - 1) / lam + 1 := hsub ▸ hδ_lo
      have hhi : δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1 := hsub ▸ hδ_hi
      have h' := finrank_narrowSenseBCHCode_even_le_succ F hm hm4 hlam (hq ▸ hdvd) (hq ▸ hn) hβ
        hδ2 (hq ▸ hhi)
      dsimp only at h'; rwa [hq, ite_eq_left_iff.mpr fun hc ↦ absurd hlo hc] at h'
    · have hsub : m - m / 2 = m / 2 + 1 := by obtain ⟨k, rfl⟩ := hm; omega
      have hlo : δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1 := hsub ▸ hδ_lo
      have hhi : δ ≤ (q ^ (m / 2 + 2) - 1) / lam + 1 := by
        rw [show m / 2 + 2 = m / 2 + 1 + 1 by rfl, ← hsub]; exact hδ_hi
      have h' := finrank_narrowSenseBCHCode_odd_le_add_two F hm (by obtain ⟨k, rfl⟩ := hm; omega)
        hlam (hq ▸ hdvd) (hq ▸ hn) hβ hδ2 (hq ▸ hhi)
      dsimp only at h'; rwa [hq, ite_eq_left_iff.mpr fun hc ↦ absurd hlo hc] at h'
  have hQ' : (Module.finrank F (narrowSenseBCHCode F n β δ) : ℚ) =
      ((n - m * NCount q δ : ℕ) : ℚ) := by rw [Nat.cast_sub hle, Nat.cast_mul]; exact hQ
  exact hr ▸ (by exact_mod_cast hQ')

private lemma table1_zmod3_40_finrank_six_to_eight {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {β : E} (hβ : IsPrimitiveRoot β 40) {δ r : ℕ}
    (hlo : 6 ≤ δ) (hhi : δ ≤ 8) (hr : 42 - 4 * NCount 3 δ = r) :
    Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 40 β δ) = r := by
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hQ := finrank_narrowSenseBCHCode_even_le_succ (ZMod 3) (m := 4) (lam := 2) (n := 40)
    (δ := δ) (by decide) (by decide) (by decide) (by rw [hq]) (by rw [hq]; decide) hβ
    (by omega) (by rw [hq]; interval_cases δ <;> decide)
  dsimp only at hQ; rw [hq] at hQ
  have hdig : ∀ ℓ, digit 3 (2 * (δ - 1)) ℓ = (2 * (δ - 1) / 3 ^ ℓ) % 3 := fun _ ↦ digit_def _ _ _
  simp_rw [hdig] at hQ
  have hbr1 : ¬ δ ≤ (3 ^ (4 / 2) - 1) / 2 + 1 := by omega
  have hdh : (2 * (δ - 1) / 3 ^ (4 / 2)) % 3 = 1 := by interval_cases δ <;> decide
  have hcond : (2 * (δ - 1) / 3 ^ (4 / 2)) % 3 ≤
        ∑ ℓ ∈ Finset.range (4 / 2), (2 * (δ - 1) / 3 ^ ℓ) % 3 * 3 ^ ℓ ∧
      2 ∣ 2 * ((2 * (δ - 1) / 3 ^ (4 / 2)) % 3) := by interval_cases δ <;> decide
  rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hbr1),
    ite_eq_left_iff.mpr (fun hc ↦ absurd hcond hc),
    hdh, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton] at hQ
  norm_num at hQ
  have hle : 4 * NCount 3 δ ≤ 42 := by interval_cases δ <;> decide
  have hQ' : (Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 40 β δ) : ℚ) =
      ((42 - 4 * NCount 3 δ : ℕ) : ℚ) := by
    rw [Nat.cast_sub hle, Nat.cast_mul]; push_cast; linarith
  exact hr ▸ (by exact_mod_cast hQ')

private lemma table1_hamming_ge {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E]
    [Algebra F E] {n δ dB r : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (hδ2 : 2 ≤ δ)
    (hδn : δ ≤ n) (hfin : Module.finrank F (narrowSenseBCHCode F n β δ) = r) (hr : 0 < r)
    (hbose : bchBoseDistance F n β δ 1 = dB) :
    dB ≤ (narrowSenseBCHCode F n β δ : Set (Fin n → F)).hammingMinDist :=
  hbose ▸ bchBoseDistance_le_hammingMinDist hβ hδ2 hδn fun hbot ↦ by
    change narrowSenseBCHCode F n β δ = ⊥ at hbot; rw [hbot, finrank_bot] at hfin; omega

private lemma table1_pair_small {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E]
    [Algebra F E] {m lam n δ₁ q r : ℕ} [NeZero n]
    (hq : Fintype.card F = q) {β : E} (hβ : IsPrimitiveRoot β n)
    (hp : 4 ≤ m ∧ 1 ≤ lam ∧ lam ∣ q - 1 ∧ n = (q ^ m - 1) / lam ∧ q.Coprime n ∧ 2 ≤ δ₁ ∧
      δ₁ + 1 ≤ n ∧ q ∣ δ₁ ∧ δ₁ + 1 ≤ (q ^ (m - m / 2) - 1) / lam ∧ ¬ q ∣ δ₁ + 1 ∧
      m * NCount q δ₁ ≤ n ∧ m * NCount q (δ₁ + 1) ≤ n ∧ n - m * NCount q δ₁ = r ∧
      n - m * NCount q (δ₁ + 1) = r ∧ 0 < r)
    {δ : ℕ} (hδ : δ = δ₁ ∨ δ = δ₁ + 1) :
    Module.finrank F (narrowSenseBCHCode F n β δ) = r ∧ bchBoseDistance F n β δ 1 = δ₁ + 1 ∧
      δ₁ + 1 ≤ (narrowSenseBCHCode F n β δ : Set (Fin n → F)).hammingMinDist := by
  rcases hp with ⟨hm4, hlam, hdvd, hn, hcop, hδ1, hδn, hdvd', hδhi, hnd, hle, hle', hr, hr', hr0⟩
  have hfin : Module.finrank F (narrowSenseBCHCode F n β δ) = r := by
    rcases hδ with rfl | rfl
    · exact table1_finrank_le hq hβ ⟨hm4, hlam, hdvd, hn, hδ1, by omega, hle, hr⟩
    · exact table1_finrank_le hq hβ
        ⟨hm4, hlam, hdvd, hn, by omega, Nat.le_succ_of_le hδhi, hle', hr'⟩
  have hb' := bchBoseDistance_narrowSense_small F (by omega) hlam (hq ▸ hdvd) (hq ▸ hn) hβ
    (by omega) (hq ▸ hδhi) (hq ▸ hnd)
  have hbose : bchBoseDistance F n β δ 1 = δ₁ + 1 := by
    rcases hδ with rfl | rfl
    · exact (bchBoseDistance_narrowSense_eq_succ_of_dvd F (hq ▸ hcop) hβ hδ1 (by omega)
        (hq ▸ hdvd')).trans hb'
    · exact hb'
  exact ⟨hfin, hbose, table1_hamming_ge hβ (by rcases hδ with rfl | rfl <;> omega)
    (by rcases hδ with rfl | rfl <;> omega) hfin hr0 hbose⟩

private lemma bose_zmod3_40_even_self {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {β : E} (hβ : IsPrimitiveRoot β 40) {δ : ℕ}
    (hp : 5 ≤ δ ∧ δ ≤ 13 ∧ ¬ 3 ∣ δ ∧
      ∑ ℓ ∈ Finset.Ico 2 3, (2 * δ / 3 ^ ℓ % 3) * 3 ^ (ℓ - 2) ≤
        ∑ ℓ ∈ Finset.range 2, (2 * δ / 3 ^ ℓ % 3) * 3 ^ ℓ) :
    bchBoseDistance (ZMod 3) 40 β δ 1 = δ := by
  rcases hp with ⟨hlo, hhi, hnd, hge⟩
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hj0 : jBose 4 3 2 δ = 0 := by
    rw [jBose_def]; exact logOffset_eq_zero (by decide) (by omega) (by omega)
  have hr0 : rBose 4 3 2 δ = 0 := rBose_def _ _ _ _ ▸
    minPosShift_eq_zero_of_logOffset_zero ⟨2, rfl⟩ (by decide) (by omega)
      (jBose_def _ _ _ _ ▸ hj0)
  refine bchBoseDistance_narrowSense_even_zero_eq_self (ZMod 3) (m := 4) (lam := 2) (n := 40)
    (δ := δ) (by decide) (by decide) (by decide) (by rw [hq]) (by rw [hq]; decide) hβ
    (by rw [hq]; omega) (by rw [hq]; omega) (by rwa [hq]) (by rwa [hq]) ?_
  rw [hq, hj0]; simpa [digit_def] using hge

private lemma row1_hammingMinDist_eq_two {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {β : E} (hβ : IsPrimitiveRoot β 40)
    (hle : 2 ≤ (narrowSenseBCHCode (ZMod 3) 40 β 2 : Set (Fin 40 → ZMod 3)).hammingMinDist) :
    (narrowSenseBCHCode (ZMod 3) 40 β 2 : Set (Fin 40 → ZMod 3)).hammingMinDist = 2 := by
  let p : (ZMod 3)[X] := 1 + X ^ 20; let v : Fin 40 → ZMod 3 := TauCeti.polyToCodeword 40 p
  have hp_deg : p.natDegree < 40 := lt_of_le_of_lt (natDegree_add_le _ _)
    (max_lt (by simp) ((natDegree_X_pow_le 20).trans_lt (by omega)))
  have hneg : β ^ 20 + 1 = 0 := by
    have h40 : (β ^ 20) ^ 2 = 1 := by rw [← pow_mul]; simpa using hβ.pow_eq_one
    have hfac : (β ^ 20 - 1) * (β ^ 20 + 1) = 0 := by linear_combination h40
    exact (mul_eq_zero.mp hfac).resolve_left
      (sub_ne_zero.mpr (hβ.pow_ne_one_of_pos_of_lt (by omega) (by omega)))
  have hv_mem : v ∈ narrowSenseBCHCode (ZMod 3) 40 β 2 := by
    refine (Coding.mem_bchCode_iff_forall_range_aeval_eq_zero (ZMod 3) hβ).mpr fun k hk ↦ ?_
    obtain rfl : k = 0 := by omega
    rw [TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hp_deg]
    simp only [p, map_add, map_one, map_pow, aeval_X, Int.cast_one, Nat.cast_zero, add_zero]
    have : Fact (1 < 40) := ⟨by decide⟩
    rw [ZMod.val_one, pow_one]
    linear_combination hneg
  have hv0 : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp [v, TauCeti.polyToCodeword_apply, p] at h0
  have hsub : Finset.univ.filter (fun i : Fin 40 ↦ v i ≠ 0) ⊆
      ({⟨0, by decide⟩, ⟨20, by decide⟩} : Finset (Fin 40)) := fun i hi ↦ by
    simp only [Finset.mem_filter, v, TauCeti.polyToCodeword_apply, p, coeff_add, coeff_one,
      coeff_X_pow, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    by_cases h0 : (i : ℕ) = 0; · exact Or.inl (Fin.ext h0)
    · by_cases h20 : (i : ℕ) = 20; · exact Or.inr (Fin.ext h20)
      · simp [h0, h20] at hi
  exact le_antisymm ((Set.hammingMinDist_le_hammingNorm (zero_mem _) hv_mem hv0).trans
    ((Finset.card_le_card hsub).trans Finset.card_le_two)) hle

/-- **Table 1 Row 1**: `[40, 36, 2]_3` (`q = 3, m = 4, lam = 2, n = 40, δ = 2`) has dimension
`36`, Bose distance `2`, and exact minimum Hamming distance `2` (witnessed by `1 + X ^ 20`). -/
theorem table1_row1_ternary_40_delta_2 {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {β : E} (hβ : IsPrimitiveRoot β 40) :
    Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 40 β 2) = 36 ∧
      bchBoseDistance (ZMod 3) 40 β 2 1 = 2 ∧
      (narrowSenseBCHCode (ZMod 3) 40 β 2 : Set (Fin 40 → ZMod 3)).hammingMinDist = 2 := by
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hfin := table1_finrank_le hq (m := 4) (lam := 2) (n := 40) (δ := 2) (r := 36)
    hβ (by decide)
  have hbose : bchBoseDistance (ZMod 3) 40 β 2 1 = 2 :=
    bchBoseDistance_narrowSense_small (ZMod 3) (m := 4) (lam := 2) (n := 40) (δ := 2)
      (by decide) (by decide) (by rw [hq]) (by rw [hq]; decide) hβ (by decide)
      (by rw [hq]; decide) (by rw [hq]; decide)
  exact ⟨hfin, hbose, row1_hammingMinDist_eq_two hβ
    (table1_hamming_ge hβ (by decide) (by decide) hfin (by decide) hbose)⟩

/-- **Table 1 Row 2**: `[40, 32, ≥ 4]_3` (`q = 3, m = 4, lam = 2, n = 40, δ ∈ {3, 4}`). -/
theorem table1_row2_ternary_40_delta_3_4 {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {β : E} (hβ : IsPrimitiveRoot β 40)
    {δ : ℕ} (hδ : δ = 3 ∨ δ = 4) :
    Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 40 β δ) = 32 ∧
      bchBoseDistance (ZMod 3) 40 β δ 1 = 4 ∧
      4 ≤ (narrowSenseBCHCode (ZMod 3) 40 β δ : Set (Fin 40 → ZMod 3)).hammingMinDist :=
  table1_pair_small (ZMod.card 3) (m := 4) (lam := 2) (δ₁ := 3) (r := 32) hβ (by decide) hδ

/-- **Table 1 Row 3**: `[40, 28, ≥ 5]_3` (`q = 3, m = 4, lam = 2, n = 40, δ = 5`). -/
theorem table1_row3_ternary_40_delta_5 {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {β : E} (hβ : IsPrimitiveRoot β 40) :
    Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 40 β 5) = 28 ∧
      bchBoseDistance (ZMod 3) 40 β 5 1 = 5 ∧
      5 ≤ (narrowSenseBCHCode (ZMod 3) 40 β 5 : Set (Fin 40 → ZMod 3)).hammingMinDist := by
  have hfin := table1_finrank_le (ZMod.card 3) (m := 4) (lam := 2) (n := 40) (δ := 5)
    (r := 28) hβ (by decide)
  have hbose := bose_zmod3_40_even_self hβ (δ := 5) (by decide)
  exact ⟨hfin, hbose, table1_hamming_ge hβ (by decide) (by decide) hfin (by decide) hbose⟩

/-- **Table 1 Row 4**: `[40, 26, ≥ 7]_3` (`q = 3, m = 4, lam = 2, n = 40, δ ∈ {6, 7}`). -/
theorem table1_row4_ternary_40_delta_6_7 {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {β : E} (hβ : IsPrimitiveRoot β 40)
    {δ : ℕ} (hδ : δ = 6 ∨ δ = 7) :
    Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 40 β δ) = 26 ∧
      bchBoseDistance (ZMod 3) 40 β δ 1 = 7 ∧
      7 ≤ (narrowSenseBCHCode (ZMod 3) 40 β δ : Set (Fin 40 → ZMod 3)).hammingMinDist := by
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hfin : Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 40 β δ) = 26 :=
    table1_zmod3_40_finrank_six_to_eight hβ (by rcases hδ with rfl | rfl <;> omega)
      (by rcases hδ with rfl | rfl <;> omega) (by rcases hδ with rfl | rfl <;> decide)
  have hbose7 := bose_zmod3_40_even_self hβ (δ := 7) (by decide)
  have hbose : bchBoseDistance (ZMod 3) 40 β δ 1 = 7 := by
    rcases hδ with rfl | rfl
    · exact (bchBoseDistance_narrowSense_eq_succ_of_dvd (ZMod 3) (by rw [hq]; decide) hβ
        (by decide) (by decide) (by rw [hq]; decide)).trans hbose7
    · exact hbose7
  exact ⟨hfin, hbose, table1_hamming_ge hβ (by rcases hδ with rfl | rfl <;> omega)
    (by rcases hδ with rfl | rfl <;> omega) hfin (by decide) hbose⟩

/-- **Table 1 Row 5**: `[40, 22, ≥ 8]_3` (`q = 3, m = 4, lam = 2, n = 40, δ = 8`). -/
theorem table1_row5_ternary_40_delta_8 {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {β : E} (hβ : IsPrimitiveRoot β 40) :
    Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 40 β 8) = 22 ∧
      bchBoseDistance (ZMod 3) 40 β 8 1 = 8 ∧
      8 ≤ (narrowSenseBCHCode (ZMod 3) 40 β 8 : Set (Fin 40 → ZMod 3)).hammingMinDist := by
  have hfin : Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 40 β 8) = 22 :=
    table1_zmod3_40_finrank_six_to_eight hβ (δ := 8) (by decide) (by decide) (by decide)
  have hbose := bose_zmod3_40_even_self hβ (δ := 8) (by decide)
  exact ⟨hfin, hbose, table1_hamming_ge hβ (by decide) (by decide) hfin (by decide) hbose⟩

/-- **Table 1 Row 6**: `[121, 101, ≥ 7]_3` (`q = 3, m = 5, lam = 2, n = 121, δ ∈ {6, 7}`). -/
theorem table1_row6_ternary_121_delta_6_7 {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {β : E} (hβ : IsPrimitiveRoot β 121)
    {δ : ℕ} (hδ : δ = 6 ∨ δ = 7) :
    Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 121 β δ) = 101 ∧
      bchBoseDistance (ZMod 3) 121 β δ 1 = 7 ∧
      7 ≤ (narrowSenseBCHCode (ZMod 3) 121 β δ : Set (Fin 121 → ZMod 3)).hammingMinDist :=
  table1_pair_small (ZMod.card 3) (m := 5) (lam := 2) (δ₁ := 6) (r := 101) hβ (by decide) hδ

/-- **Table 1 Row 7**: `[121, 91, ≥ 10]_3` (`q = 3, m = 5, lam = 2, n = 121, δ ∈ {9, 10}`). -/
theorem table1_row7_ternary_121_delta_9_10 {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {β : E} (hβ : IsPrimitiveRoot β 121)
    {δ : ℕ} (hδ : δ = 9 ∨ δ = 10) :
    Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 121 β δ) = 91 ∧
      bchBoseDistance (ZMod 3) 121 β δ 1 = 10 ∧
      10 ≤ (narrowSenseBCHCode (ZMod 3) 121 β δ : Set (Fin 121 → ZMod 3)).hammingMinDist :=
  table1_pair_small (ZMod.card 3) (m := 5) (lam := 2) (δ₁ := 9) (r := 91) hβ (by decide) hδ

/-- **Table 1 Row 8**: `[85, 73, ≥ 5]_4` (`q = 4`, `m = 4, lam = 3, n = 85`, `δ ∈ {4, 5}`). -/
theorem table1_row8_quaternary_85_delta_4_5 (F : Type*) {E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] (hq4 : Fintype.card F = 4)
    {β : E} (hβ : IsPrimitiveRoot β 85) {δ : ℕ} (hδ : δ = 4 ∨ δ = 5) :
    Module.finrank F (narrowSenseBCHCode F 85 β δ) = 73 ∧
      bchBoseDistance F 85 β δ 1 = 5 ∧
      5 ≤ (narrowSenseBCHCode F 85 β δ : Set (Fin 85 → F)).hammingMinDist :=
  table1_pair_small hq4 (m := 4) (lam := 3) (δ₁ := 4) (r := 73) hβ (by decide) hδ

/-- Unconditional existence of a degree-4 extension `E` of `ZMod 3` and primitive `40`-th root of
unity `β : E` realizing Table 1 Rows 1–5. -/
theorem exists_table1_ternary_40 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (β : E),
      IsPrimitiveRoot β 40 ∧
        (Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 40 β 2) = 36 ∧
          bchBoseDistance (ZMod 3) 40 β 2 1 = 2 ∧
          (narrowSenseBCHCode (ZMod 3) 40 β 2 : Set (Fin 40 → ZMod 3)).hammingMinDist = 2) ∧
        (∀ δ, δ = 3 ∨ δ = 4 →
          Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 40 β δ) = 32 ∧
            bchBoseDistance (ZMod 3) 40 β δ 1 = 4 ∧
            4 ≤ (narrowSenseBCHCode (ZMod 3) 40 β δ : Set (Fin 40 → ZMod 3)).hammingMinDist) ∧
        (Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 40 β 5) = 28 ∧
          bchBoseDistance (ZMod 3) 40 β 5 1 = 5 ∧
          5 ≤ (narrowSenseBCHCode (ZMod 3) 40 β 5 : Set (Fin 40 → ZMod 3)).hammingMinDist) ∧
        (∀ δ, δ = 6 ∨ δ = 7 →
          Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 40 β δ) = 26 ∧
            bchBoseDistance (ZMod 3) 40 β δ 1 = 7 ∧
            7 ≤ (narrowSenseBCHCode (ZMod 3) 40 β δ : Set (Fin 40 → ZMod 3)).hammingMinDist) ∧
        (Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 40 β 8) = 22 ∧
          bchBoseDistance (ZMod 3) 40 β 8 1 = 8 ∧
          8 ≤ (narrowSenseBCHCode (ZMod 3) 40 β 8 : Set (Fin 40 → ZMod 3)).hammingMinDist) := by
  obtain ⟨E, fField, fFin, fAlg, _, β, _, _, hβ, _⟩ :=
    exists_primitiveElement_and_primitiveRoot (ZMod 3) (m := 4) (lam := 2) (by decide) (by decide)
      (by decide)
  let _ : Field E := fField; let _ : Fintype E := fFin; let _ : Algebra (ZMod 3) E := fAlg
  rw [show (Fintype.card (ZMod 3) ^ 4 - 1) / 2 = 40 by decide] at hβ
  exact ⟨E, fField, fFin, fAlg, β, hβ,
    table1_row1_ternary_40_delta_2 hβ, fun _ h ↦ table1_row2_ternary_40_delta_3_4 hβ h,
    table1_row3_ternary_40_delta_5 hβ, fun _ h ↦ table1_row4_ternary_40_delta_6_7 hβ h,
    table1_row5_ternary_40_delta_8 hβ⟩

/-- Unconditional existence of a degree-5 extension `E` of `ZMod 3` and primitive `121`-st root
of unity `β : E` realizing Table 1 Rows 6–7. -/
theorem exists_table1_ternary_121 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 3) E) (β : E),
      IsPrimitiveRoot β 121 ∧
        (∀ δ, δ = 6 ∨ δ = 7 →
          Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 121 β δ) = 101 ∧
            bchBoseDistance (ZMod 3) 121 β δ 1 = 7 ∧
            7 ≤ (narrowSenseBCHCode (ZMod 3) 121 β δ : Set (Fin 121 → ZMod 3)).hammingMinDist) ∧
        (∀ δ, δ = 9 ∨ δ = 10 →
          Module.finrank (ZMod 3) (narrowSenseBCHCode (ZMod 3) 121 β δ) = 91 ∧
            bchBoseDistance (ZMod 3) 121 β δ 1 = 10 ∧
            10 ≤ (narrowSenseBCHCode (ZMod 3) 121 β δ :
              Set (Fin 121 → ZMod 3)).hammingMinDist) := by
  obtain ⟨E, fField, fFin, fAlg, _, β, _, _, hβ, _⟩ :=
    exists_primitiveElement_and_primitiveRoot (ZMod 3) (m := 5) (lam := 2) (by decide) (by decide)
      (by decide)
  let _ : Field E := fField; let _ : Fintype E := fFin; let _ : Algebra (ZMod 3) E := fAlg
  rw [show (Fintype.card (ZMod 3) ^ 5 - 1) / 2 = 121 by decide] at hβ
  exact ⟨E, fField, fFin, fAlg, β, hβ,
    fun _ h ↦ table1_row6_ternary_121_delta_6_7 hβ h,
    fun _ h ↦ table1_row7_ternary_121_delta_9_10 hβ h⟩

/-- Unconditional existence of a degree-4 extension `E` of `GaloisField 2 2` and primitive
`85`-th root of unity `β : E` realizing Table 1 Row 8. -/
theorem exists_table1_quaternary_85 :
    let _ := Classical.decEq (GaloisField 2 2)
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (GaloisField 2 2) E) (β : E),
      IsPrimitiveRoot β 85 ∧
        ∀ δ, δ = 4 ∨ δ = 5 →
          Module.finrank (GaloisField 2 2) (narrowSenseBCHCode (GaloisField 2 2) 85 β δ) = 73 ∧
            bchBoseDistance (GaloisField 2 2) 85 β δ 1 = 5 ∧
            5 ≤ (narrowSenseBCHCode (GaloisField 2 2) 85 β δ :
              Set (Fin 85 → GaloisField 2 2)).hammingMinDist := by
  let _ := Classical.decEq (GaloisField 2 2)
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hq : Fintype.card (GaloisField 2 2) = 4 :=
    Nat.card_eq_fintype_card.symm.trans (by simpa using GaloisField.card 2 2 (by norm_num))
  obtain ⟨E, fField, fFin, fAlg, _, β, _, _, hβ, _⟩ :=
    exists_primitiveElement_and_primitiveRoot (GaloisField 2 2) (m := 4) (lam := 3) (by decide)
      (by decide) (by rw [hq])
  let _ : Field E := fField; let _ : Fintype E := fFin; let _ : Algebra _ E := fAlg
  rw [hq, show (4 ^ 4 - 1) / 3 = 85 by decide] at hβ
  exact ⟨E, fField, fFin, fAlg, β, hβ,
    fun _ h ↦ table1_row8_quaternary_85_delta_4_5 (GaloisField 2 2) hq hβ h⟩

end Papers.arxiv_2510_02020
