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

public import Papers.arxiv_2510_02020.AuxSums
public import Papers.arxiv_2510_02020.HalfOrderCosets

import Mathlib.Tactic

/-!
# Coset-Leader Partition Sets `AkSet`, `BkSet`, and Lemma `th2`

Formalizes the sets $\mathcal{A}_k(i)$ (`AkSet`), $\mathcal{B}_k(i)$ (`BkSet`), coordinate parts
$t(a), \alpha(a)$, Remarks `rm3`, `rr2`, `rm4`, `rm6`, `cor2`, and the partition theorem
Lemma `th2` (`[zheng2025, Thm 2]`) from Section 3 of Run Zheng, Nung-Sing Sze, and Zejun Huang,
*The dimension and Bose distance of some BCH codes of length $\frac{q^m-1}{\lambda}$*
(`arXiv:2510.02020v2`), under standard Lean axioms.

* **Main declarations**: `AkSet`, `BkSet`, `tPartOdd`, `alphaPartOdd`, `tPartEven`,
  `alphaPartEven`, `not_dvd_tPartOdd`, `not_dvd_tPartEven`, `mem_AkSet_iff_t_alpha`,
  `mem_BkSet_iff_t_alpha`, `sum_low_le_high_of_mem_AkSet`, `sum_low_le_high_of_mem_BkSet`,
  `pairwiseDisjoint_AkSet`, `pairwiseDisjoint_BkSet`, `S_inter_Ico_eq_biUnion_AkSet`,
  `SH_inter_Ico_eq_biUnion_BkSet`.
* **Source correspondence**: Section 3: Remarks `rm3`, `rr2`, `rm4`, `rm6`, `cor2`; Lemma `th2`
  (`[zheng2025, Thm 2]`).
* **Source notes**: None.
-/

@[expose] public section

namespace Papers.arxiv_2510_02020

open Finset

/-- `AkSet m q k i` ($\mathcal{A}_k(i)$): `a ∈ [q^(h+k), q^(h+k+1))` satisfying `(p31)`–`(p33)`. -/
def AkSet (m q k : ℕ) (i : ℤ) : Finset ℕ :=
  let h := m / 2
  (Finset.Ico (q ^ (h + k)) (q ^ (h + k + 1))).filter (fun a ↦
    0 < digit q a (h + i).toNat ∧
    ∑ ℓ ∈ Finset.range (k + i).toNat, digit q a ℓ * q ^ ℓ ≤
      ∑ ℓ ∈ Finset.range (k + i).toNat, digit q a ((h - i + 1).toNat + ℓ) * q ^ ℓ ∧
    0 < digit q a 0 ∧ ∀ ℓ ∈ Finset.Ico (k + i).toNat (h + i).toNat, digit q a ℓ = 0)

/-- `BkSet m q k i` ($\mathcal{B}_k(i)$): `a ∈ [q^(h+k), q^(h+k+1))` satisfying `(p31)`, `(p35)`,
`(p36)`. -/
def BkSet (m q k : ℕ) (i : ℤ) : Finset ℕ :=
  let h := m / 2
  (Finset.Ico (q ^ (h + k)) (q ^ (h + k + 1))).filter (fun a ↦
    0 < digit q a (h + i).toNat ∧
    ∑ ℓ ∈ Finset.range (k + i + 1).toNat, digit q a ℓ * q ^ ℓ ≤
      ∑ ℓ ∈ Finset.range (k + i + 1).toNat, digit q a ((h - i).toNat + ℓ) * q ^ ℓ ∧
    0 < digit q a 0 ∧ ∀ ℓ ∈ Finset.Ico (k + i + 1).toNat (h + i).toNat, digit q a ℓ = 0)

/-- `t(a)` for `a ∈ AkSet m q k i` (odd `m`). -/
def tPartOdd (m q k : ℕ) (i : ℤ) (a : ℕ) : ℕ :=
  let h := m / 2; ∑ ℓ ∈ Finset.Ico (h + i).toNat (h + k + 1), digit q a ℓ * q ^ (ℓ - (h + i).toNat)

/-- `α(a)` for `a ∈ AkSet m q k i` (odd `m`). -/
def alphaPartOdd (q k : ℕ) (i : ℤ) (a : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range (k + i).toNat, digit q a ℓ * q ^ ℓ

/-- `t(a)` for `a ∈ BkSet m q k i` (even `m`). -/
def tPartEven (m q k : ℕ) (i : ℤ) (a : ℕ) : ℕ :=
  let h := m / 2; ∑ ℓ ∈ Finset.Ico (h + i).toNat (h + k + 1), digit q a ℓ * q ^ (ℓ - (h + i).toNat)

/-- `α(a)` for `a ∈ BkSet m q k i` (even `m`). -/
def alphaPartEven (q k : ℕ) (i : ℤ) (a : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range (k + i + 1).toNat, digit q a ℓ * q ^ ℓ

/-- Unified block condition characterizing both `AkSet` (`m % 2 = 1`) and `BkSet` (`m % 2 = 0`). -/
def isShiftBlock (m q k : ℕ) (i : ℤ) (a : ℕ) : Prop :=
  let h := m / 2; let p := m % 2; let lowLen := (k + i + 1 - p).toNat
  let mirStart := (h - i + p).toNat; let hiStart := (h + i).toNat
  q ^ (h + k) ≤ a ∧ a < q ^ (h + k + 1) ∧ 0 < digit q a hiStart ∧
    ∑ ℓ ∈ Finset.range lowLen, digit q a ℓ * q ^ ℓ ≤
      ∑ ℓ ∈ Finset.range lowLen, digit q a (mirStart + ℓ) * q ^ ℓ ∧
    0 < digit q a 0 ∧ ∀ ℓ ∈ Finset.Ico lowLen hiStart, digit q a ℓ = 0

private lemma mem_AkSet_iff_isShiftBlock {m q k : ℕ} (hm : Odd m) {i : ℤ} {a : ℕ} :
    a ∈ AkSet m q k i ↔ isShiftBlock m q k i a := by
  simp only [AkSet, Finset.mem_filter, Finset.mem_Ico, isShiftBlock, Nat.odd_iff.mp hm,
    Nat.cast_one, add_sub_cancel_right, and_assoc]

private lemma mem_BkSet_iff_isShiftBlock {m q k : ℕ} (hm : Even m) {i : ℤ} {a : ℕ} :
    a ∈ BkSet m q k i ↔ isShiftBlock m q k i a := by
  simp only [BkSet, Finset.mem_filter, Finset.mem_Ico, isShiftBlock, Nat.even_iff.mp hm,
    Nat.cast_zero, sub_zero, add_zero, and_assoc]

/-- A `isShiftBlock` element lies in `S_set m q` or (for even `m`, `i = 0`) in `H_set m q`. -/
theorem shift_block_mem_S_or_H {m q k : ℕ} (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hk_lo : m % 2 ≤ k) (hk_hi : k ≤ (2 * m - 1) / 3 - m / 2)
    {i : ℤ} (hi_lo : -(k : ℤ) + m % 2 ≤ i) (hi_hi : i ≤ k) {a : ℕ}
    (ha : isShiftBlock m q k i a) :
    a ∈ S_set m q ∨ (m % 2 = 0 ∧ i = 0 ∧ a ∈ H_set m q) := by
  let h := m / 2; let p := m % 2; let lowLen := (k + i + 1 - p).toNat
  let r := (h - i + p).toNat; let hiStart := (h + i).toNat
  have hm_eq : m = 2 * h + p := by omega
  have hp_le : p ≤ 1 := by omega
  have h3k : 3 * k ≤ h + p := by omega
  have hrm : r < m := by omega
  have hq0 : 0 < q := by omega
  have hm0 : 0 < m := by omega
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos hm0 hq).ne'⟩
  rcases ha with ⟨ha_lo, ha_hi, hhi_pos, hle_sum, h0_pos, hzero⟩
  have ha1 : 1 ≤ a := le_trans (Nat.one_le_pow _ _ hq0) ha_lo
  have hhk3 : h + k + 1 ≤ m - m / 3 := by omega
  have ha_lt_n : a < q ^ m - 1 := lt_of_lt_of_le ha_hi ((Nat.pow_le_pow_right hq0 (by omega)).trans
    (pow_lt_pow_sub_one (by omega) hq (by omega)).le)
  have hnd : ¬ q ∣ a := not_dvd_iff_digit_zero_pos.mpr h0_pos
  let b := (a * q ^ r) % (q ^ m - 1)
  have hb_qm : b < q ^ m := lt_of_lt_of_le (Nat.mod_lt _ (pow_sub_one_pos hm0 hq)) (Nat.sub_le _ _)
  have hb_top0 : ∀ j ∈ Finset.Ico (h + k + 1) m, digit q b j = 0 := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj; rw [digit_mul_pow_mod hm0 hq ha_lt_n hj.2, Nat.mod_eq_of_lt hrm,
      show (j + m - r) % m = j + hiStart - m by
        rw [show j + m - r = (j + hiStart - m) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]]
    exact hzero _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hb_lt : b < q ^ (h + k + 1) := lt_pow_of_digits_zero hq (by omega) hb_qm hb_top0
  obtain ⟨hb_div, ha_div⟩ := div_shift_eq hm0 hq ha_lt_n hrm (by omega : r ≤ h + k + 1)
    (by omega : h + k + 1 ≤ m) ha_hi hb_lt
  rw [show h + k + 1 - r = lowLen by omega] at hb_div ha_div
  have hdiv_le : b / q ^ r ≤ a / q ^ r := by rw [hb_div, ha_div]; exact hle_sum
  have hnot_lead : b < a → a ∈ S_set m q := fun hba ↦ mem_S_set.mpr ⟨ha1, ha_lt_n, hnd,
    fun hlead ↦ by have := (isCosetLeader_iff_forall_le.mp hlead).2 r; omega⟩
  rcases lt_or_eq_of_le hdiv_le with hdiv_lt | hdiv_eq
  · exact Or.inl (hnot_lead (lt_of_div_lt_of_pos (pow_pos hq0 r) hdiv_lt))
  · by_cases hi_pos : 0 < i
    · have har0 : digit q a r = 0 := hzero r (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hbr_pos : 0 < digit q b r := by
        rw [← Nat.zero_add r, digit_mul_pow_mod_add hm0 hq ha_lt_n hrm (by omega)]; exact h0_pos
      have : digit q b r = digit q a r := by simp only [digit_def, hdiv_eq]
      omega
    · by_cases heven0 : p = 0 ∧ i = 0
      · right; refine ⟨heven0.1, heven0.2, ?_⟩
        rw [mem_H_set_iff (Nat.even_iff.mpr heven0.1) hm4 hq (by simpa [h] using hk_hi)
          (Finset.mem_Ico.mpr ⟨ha_lo, ha_hi⟩)]
        have hr_h : r = h := by omega
        have hdig_eq : ∀ ℓ ∈ Finset.range (k + 1), digit q a (h + ℓ) = digit q a ℓ := fun ℓ hℓ ↦ by
          have hb_sum : ∑ t ∈ Finset.range (k + 1), digit q a t * q ^ t =
              ∑ t ∈ Finset.range (k + 1), digit q a (h + t) * q ^ t := by
            rw [← show lowLen = k + 1 by omega, ← hb_div, hdiv_eq, ha_div, hr_h]
          have hd1 := (sum_digit_coeff_lt hq (k + 1) (digit q a) (fun _ _ ↦ digit_lt hq0 a _)).2 ℓ
          have hd2 := (sum_digit_coeff_lt hq (k + 1) (fun t ↦ digit q a (h + t))
            (fun _ _ ↦ digit_lt hq0 a _)).2 ℓ
          rw [hb_sum] at hd1; simpa [Finset.mem_range.mp hℓ] using (hd1.symm.trans hd2).symm
        exact ⟨h0_pos, (hdig_eq k (Finset.mem_range.mpr (Nat.lt_succ_self k))) ▸
          digit_top_pos_of_mem_Ico hq ha_lo ha_hi, fun ℓ hℓ ↦ by
            rw [Finset.mem_Ico] at hℓ; exact hzero ℓ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
          hdig_eq⟩
      · left; apply hnot_lead
        have hb_mod_lt : b % q ^ r < q ^ hiStart := by
          rw [← sum_digit_mul_pow hq r b, sum_digit_range_eq_of_zero (by omega : hiStart ≤ r)
            fun j hj ↦ by
              rw [Finset.mem_Ico] at hj
              rw [digit_mul_pow_mod_sub hm0 hq ha_lt_n hrm hj.2, show j + m - r = j + hiStart by
                omega]
              exact digit_eq_zero_of_lt (lt_of_lt_of_le ha_hi
                (Nat.pow_le_pow_right hq0 (by omega)))]
          exact (sum_digit_coeff_lt hq hiStart (digit q b) (fun _ _ ↦ digit_lt hq0 b _)).1
        have ha_mod_ge : q ^ hiStart ≤ a % q ^ r := by
          rw [← sum_digit_mul_pow hq r a]
          exact le_trans (Nat.le_mul_of_pos_left _ hhi_pos) (Finset.single_le_sum
            (f := fun ℓ ↦ digit q a ℓ * q ^ ℓ) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (by omega)))
        rw [← Nat.div_add_mod b (q ^ r), ← Nat.div_add_mod a (q ^ r), hdiv_eq]
        exact Nat.add_lt_add_left (lt_of_lt_of_le hb_mod_lt ha_mod_ge) _

private lemma mem_S_iff_exists_shift_block {m q k : ℕ} (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hk_lo : m % 2 ≤ k) (hk_hi : k ≤ (2 * m - 1) / 3 - m / 2)
    {a : ℕ} (ha_lo : q ^ (m / 2 + k) ≤ a) (ha_hi : a < q ^ (m / 2 + k + 1)) :
    a ∈ S_set m q →
      ∃ i ∈ Finset.Icc (-(k : ℤ) + m % 2) k, isShiftBlock m q k i a := by
  let h := m / 2; let p := m % 2; have hm_eq : m = 2 * h + p := by omega
  have hp_le : p ≤ 1 := by omega
  have h3k : 3 * k ≤ h + p := by omega
  have hq0 : 0 < q := by omega
  have hm0 : 0 < m := by omega
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos hm0 hq).ne'⟩
  intro haS; rw [mem_S_set] at haS
  rcases haS with ⟨_, ha_lt_n, hnd, hnot_lead⟩
  have h0_pos : 0 < digit q a 0 := not_dvd_iff_digit_zero_pos.mp hnd
  have hhk_pos : 0 < digit q a (h + k) := digit_top_pos_of_mem_Ico hq ha_lo ha_hi
  rw [isCosetLeader_iff_forall_le] at hnot_lead
  have hex : ∃ r : ℕ, (a * q ^ r) % (q ^ m - 1) < a := by
    by_contra hfor; push Not at hfor; exact hnot_lead ⟨ha_lt_n, hfor⟩
  rcases hex with ⟨r0, hr0⟩
  set r := r0 % m; have hr_lt : r < m := Nat.mod_lt r0 hm0
  set b := (a * q ^ r) % (q ^ m - 1)
  have hba : b < a := by rw [mul_pow_mod_rem hm0 hq r0] at hr0; exact hr0
  have hb_lt : b < q ^ (h + k + 1) := lt_trans hba ha_hi
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by
    simp [b, h0, Nat.mod_eq_of_lt ha_lt_n] at hba
  have hr_le : r ≤ h + k := by_contra fun hgt ↦ absurd
    (digit_eq_zero_of_lt (ℓ := r) (lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right hq0 (by omega))))
    (by rw [show digit q b r = digit q a 0 by
      simpa using digit_mul_pow_mod_add hm0 hq ha_lt_n hr_lt (j := 0) (by omega)]; omega)
  have hr_ge : h - k + p ≤ r := by_contra fun hlt ↦ absurd
    (digit_eq_zero_of_lt (ℓ := h + k + r)
      (lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right hq0 (by omega))))
    (by rw [digit_mul_pow_mod_add hm0 hq ha_lt_n hr_lt (by omega)]; omega)
  let i : ℤ := (h + p : ℤ) - r; let lowLen := (k + i + 1 - p).toNat
  have hzero_i : ∀ ℓ ∈ Finset.Ico lowLen (h + i).toNat, digit q a ℓ = 0 := fun ℓ hℓ ↦ by
    rw [Finset.mem_Ico] at hℓ
    rw [← digit_mul_pow_mod_add hm0 hq ha_lt_n hr_lt (j := ℓ) (by omega)]
    exact digit_eq_zero_of_lt (lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right hq0 (by omega)))
  let S_idx := (Finset.Icc i (k : ℤ)).filter (fun j ↦ 0 < digit q a ((h : ℤ) + j).toNat)
  have hS_ne : S_idx.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
    by simpa [show ((h : ℤ) + (k : ℤ)).toNat = h + k by omega] using hhk_pos⟩⟩
  let i' := S_idx.min' hS_ne
  have hi'_mem := Finset.mem_filter.mp (Finset.min'_mem S_idx hS_ne)
  have hi'_icc := Finset.mem_Icc.mp hi'_mem.1
  refine ⟨i', Finset.mem_Icc.mpr ⟨by omega, hi'_icc.2⟩, ha_lo, ha_hi, hi'_mem.2, ?_, h0_pos, ?_⟩
  · let lowLen' := (k + i' + 1 - p).toNat; let mir' := (h - i' + p).toNat
    rcases eq_or_lt_of_le hi'_icc.1 with hii'_eq | hii'
    · obtain ⟨hb_div, ha_div⟩ := div_shift_eq hm0 hq ha_lt_n hr_lt (by omega : r ≤ h + k + 1)
        (by omega : h + k + 1 ≤ m) ha_hi hb_lt
      rw [show h + k + 1 - r = lowLen by omega] at hb_div ha_div
      change ∑ ℓ ∈ Finset.range lowLen', digit q a ℓ * q ^ ℓ ≤
        ∑ ℓ ∈ Finset.range lowLen', digit q a (mir' + ℓ) * q ^ ℓ
      rw [show lowLen' = lowLen by dsimp only [lowLen', lowLen, i']; rw [← hii'_eq],
        show mir' = r by dsimp only [mir', i']; rw [← hii'_eq]; omega, ← hb_div, ← ha_div]
      exact Nat.div_le_div_right hba.le
    · have htop_lt : ∑ ℓ ∈ Finset.range lowLen', digit q a ℓ * q ^ ℓ < q ^ (lowLen' - 1) := by
        rw [show lowLen' = (lowLen' - 1) + 1 by omega, Finset.sum_range_succ,
          hzero_i _ (Finset.mem_Ico.mpr (by omega)), zero_mul, add_zero]
        exact (sum_digit_coeff_lt hq (lowLen' - 1) (digit q a) (fun _ _ ↦ digit_lt hq0 a _)).1
      have hmir_ge : q ^ (lowLen' - 1) ≤
          ∑ ℓ ∈ Finset.range lowLen', digit q a (mir' + ℓ) * q ^ ℓ :=
        le_trans (Nat.le_mul_of_pos_left _ (by rwa [show mir' + (lowLen' - 1) = h + k by omega]))
          (Finset.single_le_sum (f := fun ℓ ↦ digit q a (mir' + ℓ) * q ^ ℓ)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
      exact le_trans htop_lt.le hmir_ge
  · intro ℓ hℓ; rw [Finset.mem_Ico] at hℓ
    by_cases hℓ_lt : ℓ < (h + i).toNat
    · exact hzero_i ℓ (Finset.mem_Ico.mpr ⟨by omega, hℓ_lt⟩)
    · by_contra hne0
      have hpos : 0 < digit q a ((h : ℤ) + ((ℓ : ℤ) - h)).toNat := by
        rw [show ((h : ℤ) + ((ℓ : ℤ) - h)).toNat = ℓ by omega]; exact Nat.pos_of_ne_zero hne0
      have hle_min := Finset.min'_le S_idx _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpos⟩)
      omega

private lemma not_dvd_tPart_aux {m q k a : ℕ} {i : ℤ} (hq : 2 ≤ q) (hik : i ≤ k)
    (ha_lt : a < q ^ (m / 2 + k + 1)) (hpos : 0 < digit q a (((m / 2 : ℕ) : ℤ) + i).toNat) :
    ¬ q ∣ (let h := m / 2; ∑ ℓ ∈ Finset.Ico (h + i).toNat (h + k + 1),
      digit q a ℓ * q ^ (ℓ - (h + i).toNat)) := by
  dsimp only; rw [sum_digit_Ico_eq_div hq (by omega) ha_lt, not_dvd_iff_digit_zero_pos]
  rw [digit_zero_eq, ← digit_def]; simpa using hpos

/-- **Remark `rm3`** (odd case): for `a ∈ AkSet m q k i`, `q ∤ tPartOdd m q k i a`. -/
theorem not_dvd_tPartOdd {m q k a : ℕ} {i : ℤ} (hq : 2 ≤ q) (hik : i ≤ k)
    (ha : a ∈ AkSet m q k i) : ¬ q ∣ tPartOdd m q k i a := by
  rw [AkSet, Finset.mem_filter, Finset.mem_Ico] at ha; exact not_dvd_tPart_aux hq hik ha.1.2 ha.2.1

/-- **Remark `rm3`** (even case): for `a ∈ BkSet m q k i`, `q ∤ tPartEven m q k i a`. -/
theorem not_dvd_tPartEven {m q k a : ℕ} {i : ℤ} (hq : 2 ≤ q) (hik : i ≤ k)
    (ha : a ∈ BkSet m q k i) : ¬ q ∣ tPartEven m q k i a := by
  rw [BkSet, Finset.mem_filter, Finset.mem_Ico] at ha; exact not_dvd_tPart_aux hq hik ha.1.2 ha.2.1

private lemma eq_tPart_mul_pow_add_alpha_aux {m q k a lowLen : ℕ} {i : ℤ} (hq : 2 ≤ q)
    (hik : i ≤ k) (hlow_le : lowLen ≤ (((m / 2 : ℕ) : ℤ) + i).toNat)
    (ha_lt : a < q ^ (m / 2 + k + 1))
    (hz : ∀ ℓ ∈ Finset.Ico lowLen (((m / 2 : ℕ) : ℤ) + i).toNat, digit q a ℓ = 0) :
    a = (let h := m / 2; ∑ ℓ ∈ Finset.Ico (h + i).toNat (h + k + 1),
      digit q a ℓ * q ^ (ℓ - (h + i).toNat)) * q ^ (((m / 2 : ℕ) : ℤ) + i).toNat +
      ∑ ℓ ∈ Finset.range lowLen, digit q a ℓ * q ^ ℓ := by
  dsimp only
  rw [sum_digit_Ico_eq_div hq (r := (((m / 2 : ℕ) : ℤ) + i).toNat) (m := m / 2 + k + 1)
    (by omega) ha_lt,
    show ∑ ℓ ∈ Finset.range lowLen, digit q a ℓ * q ^ ℓ =
      a % q ^ (((m / 2 : ℕ) : ℤ) + i).toNat by
      rw [← sum_digit_mul_pow hq _ a]; exact (sum_digit_range_eq_of_zero hlow_le hz).symm,
    mul_comm (a / q ^ _)]
  exact (Nat.div_add_mod a (q ^ (((m / 2 : ℕ) : ℤ) + i).toNat)).symm

private lemma dvd_add_of_mul_pow_add {q lam e t α a : ℕ} (hq : 2 ≤ q) (hlam : lam ∣ q - 1)
    (heq : a = t * q ^ e + α) : lam ∣ a ↔ lam ∣ t + α := by
  rcases dvd_trans hlam (Nat.sub_one_dvd_pow_sub_one q e) with ⟨u, hu⟩
  have hrew : a = lam * (t * u) + (t + α) := by
    zify [Nat.one_le_pow e q (by omega)] at hu ⊢
    have hzeq := congrArg (Nat.cast (R := ℤ)) heq; push_cast at hzeq ⊢
    rw [hzeq, show (q : ℤ) ^ e = (lam : ℤ) * u + 1 by linarith]; ring
  rw [hrew]; exact Nat.dvd_add_right (dvd_mul_right _ _)

/-- **Remark `rr2`** (odd case): `a = tPartOdd m q k i a * q ^ (h + i).toNat + alphaPartOdd`. -/
theorem eq_tPartOdd_mul_pow_add_alphaPartOdd {m q k a : ℕ} {i : ℤ} (hm5 : 5 ≤ m) (hq : 2 ≤ q)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (hi1 : -(k : ℤ) + 1 ≤ i) (hi2 : i ≤ k)
    (ha : a ∈ AkSet m q k i) :
    a = tPartOdd m q k i a * q ^ (((m / 2 : ℕ) : ℤ) + i).toNat + alphaPartOdd q k i a := by
  rw [AkSet, Finset.mem_filter, Finset.mem_Ico] at ha
  exact eq_tPart_mul_pow_add_alpha_aux hq hi2 (by omega) ha.1.2 ha.2.2.2.2

/-- **Remark `rr2`** (odd case divisibility): `λ ∣ a ↔ λ ∣ tPartOdd + alphaPartOdd` when
`λ ∣ q - 1`. -/
theorem dvd_iff_dvd_tPartOdd_add_alphaPartOdd {m q lam k a : ℕ} {i : ℤ} (hm5 : 5 ≤ m)
    (hq : 2 ≤ q) (hlam : lam ∣ q - 1) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2)
    (hi1 : -(k : ℤ) + 1 ≤ i) (hi2 : i ≤ k) (ha : a ∈ AkSet m q k i) :
    lam ∣ a ↔ lam ∣ tPartOdd m q k i a + alphaPartOdd q k i a :=
  dvd_add_of_mul_pow_add hq hlam (eq_tPartOdd_mul_pow_add_alphaPartOdd hm5 hq hk2 hi1 hi2 ha)

/-- **Remark `rr2`** (even case): `a = tPartEven m q k i a * q ^ (h + i).toNat + alphaPartEven`. -/
theorem eq_tPartEven_mul_pow_add_alphaPartEven {m q k a : ℕ} {i : ℤ} (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (hi1 : -(k : ℤ) ≤ i) (hi2 : i ≤ k)
    (ha : a ∈ BkSet m q k i) :
    a = tPartEven m q k i a * q ^ (((m / 2 : ℕ) : ℤ) + i).toNat + alphaPartEven q k i a := by
  rw [BkSet, Finset.mem_filter, Finset.mem_Ico] at ha
  exact eq_tPart_mul_pow_add_alpha_aux hq hi2 (by omega) ha.1.2 ha.2.2.2.2

/-- **Remark `rr2`** (even case divisibility): `λ ∣ a ↔ λ ∣ tPartEven + alphaPartEven` when
`λ ∣ q - 1`. -/
theorem dvd_iff_dvd_tPartEven_add_alphaPartEven {m q lam k a : ℕ} {i : ℤ} (hm4 : 4 ≤ m)
    (hq : 2 ≤ q) (hlam : lam ∣ q - 1) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2)
    (hi1 : -(k : ℤ) ≤ i) (hi2 : i ≤ k) (ha : a ∈ BkSet m q k i) :
    lam ∣ a ↔ lam ∣ tPartEven m q k i a + alphaPartEven q k i a :=
  dvd_add_of_mul_pow_add hq hlam (eq_tPartEven_mul_pow_add_alphaPartEven hm4 hq hk2 hi1 hi2 ha)

private lemma sum_mirror_eq_mulPowFloor_aux {m q k a b : ℕ} {i : ℤ} (hq : 2 ≤ q)
    (hb : b ≤ 1) (hk_hi : i ≤ k) (hi_lo : -(k : ℤ) + b ≤ i)
    (hgap : (0 : ℤ) ≤ 2 * i - b → (k + i + 1 - b).toNat ≤ (((m / 2 : ℕ) : ℤ) - i + b).toNat)
    (hle_hi : (k + i + 1 - b).toNat ≤ (((m / 2 : ℕ) : ℤ) + i).toNat)
    (ha_lt : a < q ^ (m / 2 + k + 1))
    (hzero : ∀ ℓ ∈ Finset.Ico (k + i + 1 - b).toNat (((m / 2 : ℕ) : ℤ) + i).toNat,
      digit q a ℓ = 0) :
    ∑ ℓ ∈ Finset.range (k + i + 1 - b).toNat,
        digit q a ((((m / 2 : ℕ) : ℤ) - i + b).toNat + ℓ) * q ^ ℓ =
      mulPowFloor q (let h := m / 2; ∑ ℓ ∈ Finset.Ico (h + i).toNat (h + k + 1),
        digit q a ℓ * q ^ (ℓ - (h + i).toNat)) (2 * i - b) := by
  dsimp only; set h := m / 2; set lowLen := (k + i + 1 - b).toNat
  set mirStart := ((h : ℤ) - i + b).toNat; set hiStart := ((h : ℕ) + i).toNat
  have hmir_sum : ∑ ℓ ∈ Finset.range lowLen, digit q a (mirStart + ℓ) * q ^ ℓ =
      (a / q ^ mirStart) % q ^ lowLen := by
    have hs := sum_digit_Ico hq mirStart (h + k + 1) a
    rw [Finset.sum_Ico_eq_sum_range, show h + k + 1 - mirStart = lowLen by omega] at hs
    simpa only [Nat.add_sub_cancel_left] using hs
  have hdiv_lt : a / q ^ mirStart < q ^ lowLen := (Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)).mpr
    (by rwa [← pow_add, show lowLen + mirStart = h + k + 1 by omega])
  rw [sum_digit_Ico_eq_div hq (by omega : hiStart ≤ h + k + 1) ha_lt, hmir_sum,
    Nat.mod_eq_of_lt hdiv_lt]
  by_cases he_nn : (0 : ℤ) ≤ 2 * i - b
  · rw [mulPowFloor_of_nonneg _ _ he_nn]
    have hz_slice : ∑ ℓ ∈ Finset.Ico mirStart hiStart, digit q a ℓ * q ^ (ℓ - mirStart) = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by
        have hℓ' := Finset.mem_Ico.mp hℓ
        rw [hzero ℓ (Finset.mem_Ico.mpr ⟨le_trans (hgap he_nn) hℓ'.1, hℓ'.2⟩), zero_mul]
    rw [← sum_digit_Ico_eq_div hq (by omega : mirStart ≤ h + k + 1) ha_lt,
      ← sum_digit_Ico_eq_div hq (by omega : hiStart ≤ h + k + 1) ha_lt,
      ← Finset.sum_Ico_consecutive _ (by omega : mirStart ≤ hiStart)
        (by omega : hiStart ≤ h + k + 1), hz_slice, zero_add, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ℓ hℓ ↦ by
      rw [Finset.mem_Ico] at hℓ
      rw [mul_assoc, ← pow_add, show ℓ - hiStart + (2 * i - b).toNat = ℓ - mirStart by omega]
  · rw [mulPowFloor_of_neg _ _ (not_le.mp he_nn), Nat.div_div_eq_div_mul, ← pow_add,
      show hiStart + (-(2 * i - b)).toNat = mirStart by omega]

/-- **Remark `rm4`** (odd case mirror sum): the upper mirror sum equals `mulPowFloor q t (2i-1)`. -/
theorem sum_mirror_odd_eq_mulPowFloor {m q k a : ℕ} {i : ℤ} (hm5 : 5 ≤ m) (hq : 2 ≤ q)
    (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (hi1 : -(k : ℤ) + 1 ≤ i) (hi2 : i ≤ k)
    (ha : a ∈ AkSet m q k i) :
    ∑ ℓ ∈ Finset.range (k + i).toNat,
        digit q a ((((m / 2 : ℕ) : ℤ) - i + 1).toNat + ℓ) * q ^ ℓ =
      mulPowFloor q (tPartOdd m q k i a) (2 * i - 1) := by
  rw [AkSet, Finset.mem_filter, Finset.mem_Ico] at ha
  simpa [tPartOdd] using sum_mirror_eq_mulPowFloor_aux (m := m) (b := 1) hq (by omega) hi2
    (by omega) (fun _ ↦ by omega) (by omega) ha.1.2 (by simpa using ha.2.2.2.2)

/-- **Remark `rm4`** (even case mirror sum): the upper mirror sum equals `mulPowFloor q t (2i)`. -/
theorem sum_mirror_even_eq_mulPowFloor {m q k a : ℕ} {i : ℤ} (hm : Even m) (hm4 : 4 ≤ m)
    (hq : 2 ≤ q) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (hi1 : -(k : ℤ) ≤ i) (hi2 : i ≤ k)
    (ha : a ∈ BkSet m q k i) :
    ∑ ℓ ∈ Finset.range (k + i + 1).toNat,
        digit q a ((((m / 2 : ℕ) : ℤ) - i).toNat + ℓ) * q ^ ℓ =
      mulPowFloor q (tPartEven m q k i a) (2 * i) := by
  have hp : m % 2 = 0 := Nat.even_iff.mp hm
  rw [BkSet, Finset.mem_filter, Finset.mem_Ico] at ha
  simpa [tPartEven] using sum_mirror_eq_mulPowFloor_aux (m := m) (b := 0) hq (by omega) hi2
    (by omega) (fun _ ↦ by omega) (by omega) ha.1.2 (by simpa using ha.2.2.2.2)

private lemma mem_t_alpha_aux {m q k a b : ℕ} {i : ℤ} (hq : 2 ≤ q) (hb : b ≤ 1)
    (h3k : 3 * k + 1 ≤ m / 2 + 2 * b) (hi1 : -(k : ℤ) + b ≤ i) (hi2 : i ≤ k) :
    (a ∈ Finset.Ico (q ^ (m / 2 + k)) (q ^ (m / 2 + k + 1)) ∧
      0 < digit q a (((m / 2 : ℕ) : ℤ) + i).toNat ∧
      ∑ ℓ ∈ Finset.range (k + i + 1 - b).toNat, digit q a ℓ * q ^ ℓ ≤
        ∑ ℓ ∈ Finset.range (k + i + 1 - b).toNat,
          digit q a ((((m / 2 : ℕ) : ℤ) - i + b).toNat + ℓ) * q ^ ℓ ∧
      0 < digit q a 0 ∧
      ∀ ℓ ∈ Finset.Ico (k + i + 1 - b).toNat (((m / 2 : ℕ) : ℤ) + i).toNat, digit q a ℓ = 0) ↔
    ∃ t α, a = t * q ^ (((m / 2 : ℕ) : ℤ) + i).toNat + α ∧
      q ^ (k - i).toNat ≤ t ∧ t < q ^ (k - i + 1).toNat ∧ ¬ q ∣ t ∧
      1 ≤ α ∧ α ≤ mulPowFloor q t (2 * i - b) ∧ ¬ q ∣ α := by
  let h := m / 2; let lowLen := (k + i + 1 - b).toNat; let hiStart := ((h : ℤ) + i).toNat
  have hq0 : 0 < q := by omega
  have hlow_hi : lowLen ≤ hiStart := by omega
  constructor
  · intro ha; have hha := ha.1; rw [Finset.mem_Ico] at hha
    let t := ∑ ℓ ∈ Finset.Ico hiStart (h + k + 1), digit q a ℓ * q ^ (ℓ - hiStart)
    let α := ∑ ℓ ∈ Finset.range lowLen, digit q a ℓ * q ^ ℓ
    have ht_div : t = a / q ^ hiStart := sum_digit_Ico_eq_div hq (by omega) hha.2
    have halpha_nd : ¬ q ∣ α := by
      rw [not_dvd_iff_digit_zero_pos]
      have hd0 := (sum_digit_coeff_lt hq lowLen (digit q a) (fun _ _ ↦ digit_lt hq0 a _)).2 0
      rw [ite_eq_left_iff.mpr (by omega)] at hd0; change 0 < digit q α 0; rw [hd0]; exact ha.2.2.2.1
    refine ⟨t, α, eq_tPart_mul_pow_add_alpha_aux hq hi2 hlow_hi hha.2 ha.2.2.2.2,
      by rw [ht_div, Nat.le_div_iff_mul_le (pow_pos hq0 _), ← pow_add,
          show (k - i).toNat + hiStart = h + k by omega]; exact hha.1,
      by rw [ht_div, Nat.div_lt_iff_lt_mul (pow_pos hq0 _), ← pow_add,
          show (k - i + 1).toNat + hiStart = h + k + 1 by omega]; exact hha.2,
      not_dvd_tPart_aux hq hi2 hha.2 ha.2.1,
      Nat.pos_of_ne_zero fun h0 ↦ halpha_nd (h0 ▸ dvd_zero q), ?_, halpha_nd⟩
    rw [← sum_mirror_eq_mulPowFloor_aux hq hb hi2 hi1 (fun _ ↦ by omega) hlow_hi hha.2
      ha.2.2.2.2]
    exact ha.2.2.1
  · rintro ⟨t, α, rfl, ht_lo, ht_hi, hnd_t, halpha_pos, halpha_le, hnd_alpha⟩
    have halpha_lt : α < q ^ lowLen := by
      rcases le_or_gt (0 : ℤ) (2 * i - b) with hi0 | hi0
      · rw [mulPowFloor_of_nonneg _ _ hi0] at halpha_le
        have h1 := Nat.mul_lt_mul_of_pos_right ht_hi (pow_pos hq0 (2 * i - b).toNat)
        rw [← pow_add, show (k - i + 1).toNat + (2 * i - b).toNat = lowLen by omega] at h1
        exact lt_of_le_of_lt halpha_le h1
      · rw [mulPowFloor_of_neg _ _ hi0] at halpha_le
        refine lt_of_le_of_lt halpha_le ((Nat.div_lt_iff_lt_mul (pow_pos hq0 _)).mpr ?_)
        rwa [← pow_add, show lowLen + (-(2 * i - b)).toNat = (k - i + 1).toNat by omega]
    have halpha_lt_hi := lt_of_lt_of_le halpha_lt (Nat.pow_le_pow_right hq0 hlow_hi)
    have ha_lo : q ^ (h + k) ≤ t * q ^ hiStart + α := by
      rw [show h + k = (k - i).toNat + hiStart by omega, pow_add]
      exact le_trans (Nat.mul_le_mul_right _ ht_lo) (Nat.le_add_right _ _)
    have ha_hi : t * q ^ hiStart + α < q ^ (h + k + 1) := by
      rw [show h + k + 1 = (k - i + 1).toNat + hiStart by omega, pow_add]; nlinarith
    have hdig : ∀ ℓ, digit q (t * q ^ hiStart + α) ℓ =
        if ℓ < hiStart then digit q α ℓ else digit q t (ℓ - hiStart) :=
      fun ℓ ↦ digit_add_mul_pow hq0 t α _ ℓ halpha_lt_hi
    have hlow_eq : ∑ ℓ ∈ Finset.range lowLen, digit q (t * q ^ hiStart + α) ℓ * q ^ ℓ = α := by
      rw [Finset.sum_congr rfl (fun ℓ hℓ ↦ by
        rw [hdig ℓ, ite_eq_left_iff.mpr (by rw [Finset.mem_range] at hℓ; omega)]),
        sum_digit_mul_pow_eq_self hq halpha_lt]
    have hzero : ∀ ℓ ∈ Finset.Ico lowLen hiStart, digit q (t * q ^ hiStart + α) ℓ = 0 :=
      fun ℓ hℓ ↦ by
        rw [Finset.mem_Ico] at hℓ; rw [hdig, ite_eq_left_iff.mpr (by omega)]
        exact digit_eq_zero_of_lt (lt_of_lt_of_le halpha_lt (Nat.pow_le_pow_right hq0 hℓ.1))
    refine ⟨Finset.mem_Ico.mpr ⟨ha_lo, ha_hi⟩,
      by rw [hdig, ite_eq_right_iff.mpr (by omega), Nat.sub_self, ← not_dvd_iff_digit_zero_pos]
         exact hnd_t, ?_,
      by rw [hdig, ite_eq_left_iff.mpr (by omega), ← not_dvd_iff_digit_zero_pos]; exact hnd_alpha,
      hzero⟩
    have hmir := sum_mirror_eq_mulPowFloor_aux hq hb hi2 hi1 (fun _ ↦ by omega) hlow_hi ha_hi hzero
    have ht_eq : (let h := m / 2; ∑ ℓ ∈ Finset.Ico hiStart (h + k + 1),
        digit q (t * q ^ hiStart + α) ℓ * q ^ (ℓ - hiStart)) = t := by
      dsimp only; rw [sum_digit_Ico_eq_div hq (by omega : hiStart ≤ h + k + 1) ha_hi, mul_comm t _,
        Nat.mul_add_div (pow_pos hq0 _), Nat.div_eq_of_lt halpha_lt_hi, add_zero]
    rw [hlow_eq, hmir, ht_eq]; exact halpha_le

/-- **Remark `rm4`** (odd membership via `(t, α)`): characterizes `a ∈ AkSet m q k i` via
`t = tPartOdd` and `α = alphaPartOdd`. -/
theorem mem_AkSet_iff_t_alpha {m q k a : ℕ} {i : ℤ} (hm5 : 5 ≤ m) (hq : 2 ≤ q)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (hi1 : -(k : ℤ) + 1 ≤ i) (hi2 : i ≤ k) :
    a ∈ AkSet m q k i ↔
      ∃ t α, a = t * q ^ (((m / 2 : ℕ) : ℤ) + i).toNat + α ∧
        q ^ (k - i).toNat ≤ t ∧ t < q ^ (k - i + 1).toNat ∧ ¬ q ∣ t ∧
        1 ≤ α ∧ α ≤ mulPowFloor q t (2 * i - 1) ∧ ¬ q ∣ α := by
  simpa only [AkSet, Finset.mem_filter, Nat.cast_one, add_sub_cancel_right, and_assoc] using
    mem_t_alpha_aux (m := m) (a := a) (b := 1) hq (by omega) (by omega) hi1 hi2

/-- **Remark `rm4`** (even membership via `(t, α)`): characterizes `a ∈ BkSet m q k i` via
`t = tPartEven` and `α = alphaPartEven`. -/
theorem mem_BkSet_iff_t_alpha {m q k a : ℕ} {i : ℤ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (hi1 : -(k : ℤ) ≤ i) (hi2 : i ≤ k) :
    a ∈ BkSet m q k i ↔
      ∃ t α, a = t * q ^ (((m / 2 : ℕ) : ℤ) + i).toNat + α ∧
        q ^ (k - i).toNat ≤ t ∧ t < q ^ (k - i + 1).toNat ∧ ¬ q ∣ t ∧
        1 ≤ α ∧ α ≤ mulPowFloor q t (2 * i) ∧ ¬ q ∣ α := by
  have hp : m % 2 = 0 := Nat.even_iff.mp hm
  simpa only [BkSet, Finset.mem_filter, Nat.cast_zero, sub_zero, mul_zero, add_zero, and_assoc]
    using mem_t_alpha_aux (m := m) (a := a) (b := 0) hq (by omega) (by omega)
      (by simpa using hi1) hi2

private lemma sum_low_le_high_aux {q a lowLen cut mirStart hiEnd : ℕ}
    (h1 : lowLen ≤ cut) (h3 : hiEnd - mirStart = lowLen)
    (hle : ∑ ℓ ∈ Finset.range lowLen, digit q a ℓ * q ^ ℓ ≤
      ∑ ℓ ∈ Finset.range lowLen, digit q a (mirStart + ℓ) * q ^ ℓ)
    (hz : ∀ ℓ ∈ Finset.Ico lowLen cut, digit q a ℓ = 0) :
    ∑ ℓ ∈ Finset.range cut, digit q a ℓ * q ^ ℓ ≤
      ∑ ℓ ∈ Finset.Ico mirStart hiEnd, digit q a ℓ * q ^ (ℓ - mirStart) := by
  have hzs : ∑ ℓ ∈ Finset.Ico lowLen cut, digit q a ℓ * q ^ ℓ = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ ↦ by rw [hz ℓ hℓ, zero_mul]
  rw [← Finset.sum_range_add_sum_Ico _ h1, hzs, add_zero, Finset.sum_Ico_eq_sum_range, h3]
  convert hle using 2 with ℓ _; simp only [Nat.add_sub_cancel_left]

/-- **Remark `rm6`** (odd case): lower digits up to `h - k` are bounded by the upper mirror. -/
theorem sum_low_le_high_of_mem_AkSet {m q k a : ℕ} {i : ℤ} (hm5 : 5 ≤ m) (hk1 : 1 ≤ k)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (hi1 : -(k : ℤ) + 1 ≤ i) (hi2 : i ≤ k)
    (ha : a ∈ AkSet m q k i) :
    ∑ ℓ ∈ Finset.range (m / 2 - k + 1), digit q a ℓ * q ^ ℓ ≤
      ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - i + 1).toNat (m / 2 + k + 1),
        digit q a ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - i + 1).toNat) := by
  rw [AkSet, Finset.mem_filter, Finset.mem_Ico] at ha
  exact sum_low_le_high_aux (by omega) (by omega) ha.2.2.1 fun ℓ hℓ ↦
    ha.2.2.2.2 ℓ (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hℓ).1,
      lt_of_lt_of_le (Finset.mem_Ico.mp hℓ).2 (by omega)⟩)

/-- **Remark `rm6`** (even case): lower digits up to `h - k - 1` are bounded by the upper mirror. -/
theorem sum_low_le_high_of_mem_BkSet {m q k a : ℕ} {i : ℤ} (hm : Even m) (hm4 : 4 ≤ m)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (hi1 : -(k : ℤ) ≤ i) (hi2 : i ≤ k)
    (ha : a ∈ BkSet m q k i) :
    ∑ ℓ ∈ Finset.range (m / 2 - k), digit q a ℓ * q ^ ℓ ≤
      ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - i).toNat (m / 2 + k + 1),
        digit q a ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - i).toNat) := by
  have hp : m % 2 = 0 := Nat.even_iff.mp hm
  rw [BkSet, Finset.mem_filter, Finset.mem_Ico] at ha
  exact sum_low_le_high_aux (by omega) (by omega) ha.2.2.1 fun ℓ hℓ ↦
    ha.2.2.2.2 ℓ (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hℓ).1,
      lt_of_lt_of_le (Finset.mem_Ico.mp hℓ).2 (by omega)⟩)

/-- **Remark `cor2`** (odd minimality): if `a ∈ AkSet m q k i`, then `i` is the smallest index
in `[-k + 1, k]` with `0 < digit q a (m / 2 + i).toNat`. -/
theorem mem_AkSet_min_index {m q k a : ℕ} {i j : ℤ} (hm5 : 5 ≤ m) (hk1 : 1 ≤ k)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (hi1 : -(k : ℤ) + 1 ≤ i) (hi2 : i ≤ k)
    (ha : a ∈ AkSet m q k i) (hj1 : -(k : ℤ) + 1 ≤ j) (hj2 : j < i) :
    digit q a (((m / 2 : ℕ) : ℤ) + j).toNat = 0 := by
  rw [AkSet, Finset.mem_filter] at ha; exact ha.2.2.2.2 _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

/-- **Remark `cor2`** (even minimality): if `a ∈ BkSet m q k i`, then `i` is the smallest index
in `[-k, k]` with `0 < digit q a (m / 2 + i).toNat`. -/
theorem mem_BkSet_min_index {m q k a : ℕ} {i j : ℤ} (hm : Even m) (hm4 : 4 ≤ m)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) (hi1 : -(k : ℤ) ≤ i) (hi2 : i ≤ k)
    (ha : a ∈ BkSet m q k i) (hj1 : -(k : ℤ) ≤ j) (hj2 : j < i) :
    digit q a (((m / 2 : ℕ) : ℤ) + j).toNat = 0 := by
  have hp : m % 2 = 0 := Nat.even_iff.mp hm
  rw [BkSet, Finset.mem_filter] at ha; exact ha.2.2.2.2 _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private lemma pairwiseDisjoint_of_min {m q : ℕ} {lo hi : ℤ} {F : ℤ → Finset ℕ}
    (hpos : ∀ i a, a ∈ F i → 0 < digit q a (((m / 2 : ℕ) : ℤ) + i).toNat)
    (hmin : ∀ i j a, lo ≤ i → i ≤ hi → a ∈ F i → lo ≤ j → j < i →
      digit q a (((m / 2 : ℕ) : ℤ) + j).toNat = 0) :
    (↑(Finset.Icc lo hi) : Set ℤ).PairwiseDisjoint F := by
  intro i hi' j hj' hij; simp only [Finset.coe_Icc, Set.mem_Icc] at hi' hj'
  rw [Function.onFun, Finset.disjoint_left]; intro a hai haj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact absurd (hpos i a hai) (by rw [hmin j i a hj'.1 hj'.2 haj hi'.1 hlt]; omega)
  · exact absurd (hpos j a haj) (by rw [hmin i j a hi'.1 hi'.2 hai hj'.1 hgt]; omega)

/-- **Remark `cor2`** (odd disjointness): the sets `AkSet m q k i` (`-k + 1 ≤ i ≤ k`) are
pairwise disjoint. -/
theorem pairwiseDisjoint_AkSet {m q k : ℕ} (hm5 : 5 ≤ m) (hk1 : 1 ≤ k)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) :
    (↑(Finset.Icc (-(k : ℤ) + 1) k) : Set ℤ).PairwiseDisjoint (AkSet m q k) :=
  pairwiseDisjoint_of_min (fun _ _ h ↦ (Finset.mem_filter.mp h).2.1)
    (fun _ _ _ hi1 hi2 ha hj1 hj2 ↦ mem_AkSet_min_index hm5 hk1 hk2 hi1 hi2 ha hj1 hj2)

/-- **Remark `cor2`** (even disjointness): the sets `BkSet m q k i` (`-k ≤ i ≤ k`) are pairwise
disjoint. -/
theorem pairwiseDisjoint_BkSet {m q k : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) :
    (↑(Finset.Icc (-(k : ℤ)) k) : Set ℤ).PairwiseDisjoint (BkSet m q k) :=
  pairwiseDisjoint_of_min (fun _ _ h ↦ (Finset.mem_filter.mp h).2.1)
    (fun _ _ _ hi1 hi2 ha hj1 hj2 ↦ mem_BkSet_min_index hm hm4 hk2 hi1 hi2 ha hj1 hj2)

/-- **Lemma `th2`** (odd case, `[zheng2025, Thm 2]`): for odd `m ≥ 5`, `2 ≤ q`, and
`1 ≤ k ≤ (2 * m - 1) / 3 - m / 2`, `S_set m q ∩ [q^(h+k), q^(h+k+1))` is the disjoint union of
`AkSet m q k i` over `i ∈ [-k + 1, k]`. -/
theorem S_inter_Ico_eq_biUnion_AkSet {m q k : ℕ} (hm : Odd m) (hm5 : 5 ≤ m) (hq : 2 ≤ q)
    (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) :
    S_set m q ∩ Finset.Ico (q ^ (m / 2 + k)) (q ^ (m / 2 + k + 1)) =
      (Finset.Icc (-(k : ℤ) + 1) k).biUnion (AkSet m q k) := by
  have hp : m % 2 = 1 := Nat.odd_iff.mp hm
  ext a; rw [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_Ico]
  refine ⟨fun ⟨haS, ha_lo, ha_hi⟩ ↦ ?_, fun ⟨i, hi, haA⟩ ↦ ?_⟩
  · obtain ⟨i, hi, hblk⟩ :=
      mem_S_iff_exists_shift_block (by omega) hq (by omega) hk2 ha_lo ha_hi haS
    exact ⟨i, by rw [Finset.mem_Icc] at hi ⊢; omega, (mem_AkSet_iff_isShiftBlock hm).mpr hblk⟩
  · rw [Finset.mem_Icc] at hi
    have ha_bounds := (Finset.mem_filter.mp haA).1; rw [Finset.mem_Ico] at ha_bounds
    refine ⟨?_, ha_bounds⟩
    rcases shift_block_mem_S_or_H (by omega) hq (by omega) hk2 (by omega) hi.2
      ((mem_AkSet_iff_isShiftBlock hm).mp haA) with haS | ⟨hp0, _⟩
    · exact haS
    · omega

/-- **Lemma `th2`** (even case, `[zheng2025, Thm 2]`): for even `m ≥ 4`, `2 ≤ q`, and
`0 ≤ k ≤ (2 * m - 1) / 3 - m / 2`, `(S_set m q ∪ H_set m q) ∩ [q^(h+k), q^(h+k+1))` is the
disjoint union of `BkSet m q k i` over `i ∈ [-k, k]`. -/
theorem SH_inter_Ico_eq_biUnion_BkSet {m q k : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hk2 : k ≤ (2 * m - 1) / 3 - m / 2) :
    (S_set m q ∪ H_set m q) ∩ Finset.Ico (q ^ (m / 2 + k)) (q ^ (m / 2 + k + 1)) =
      (Finset.Icc (-(k : ℤ)) k).biUnion (BkSet m q k) := by
  have hp : m % 2 = 0 := Nat.even_iff.mp hm
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  ext a; rw [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico]
  refine ⟨?_, fun ⟨i, hi, haB⟩ ↦ ?_⟩
  · rintro ⟨haS | haH, ha_lo, ha_hi⟩
    · obtain ⟨i, hi, hblk⟩ := mem_S_iff_exists_shift_block hm4 hq (by omega) hk2 ha_lo ha_hi haS
      exact ⟨i, by rw [Finset.mem_Icc] at hi ⊢; omega, (mem_BkSet_iff_isShiftBlock hm).mpr hblk⟩
    · have hcorr := (mem_H_set_iff hm hm4 hq hk2 (Finset.mem_Ico.mpr ⟨ha_lo, ha_hi⟩)).mp haH
      refine ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [BkSet, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨ha_lo, ha_hi⟩,
        by simpa using (hcorr.2.2.2 0 (Finset.mem_range.mpr (Nat.succ_pos k))).symm ▸ hcorr.1,
        ?_, hcorr.1, fun ℓ hℓ ↦ by
          simp only [add_zero, Int.toNat_natCast] at hℓ; exact hcorr.2.2.1 ℓ hℓ⟩
      simp only [add_zero, sub_zero, Int.toNat_natCast]
      exact le_of_eq (Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hcorr.2.2.2 ℓ hℓ])
  · rw [Finset.mem_Icc] at hi
    have ha_bounds := (Finset.mem_filter.mp haB).1; rw [Finset.mem_Ico] at ha_bounds
    refine ⟨?_, ha_bounds⟩
    rcases shift_block_mem_S_or_H hm4 hq (by omega) hk2 (by omega) hi.2
      ((mem_BkSet_iff_isShiftBlock hm).mp haB) with haS | ⟨_, _, haH⟩
    · exact Or.inl haS
    · exact Or.inr haH

end Papers.arxiv_2510_02020
