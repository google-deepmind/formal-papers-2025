module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouèssi Norbert Adédji, Marija Bliznac
   Trebješanin, Jelena Pleština, "Thabit and Williams Numbers Base $b$ as a Sum or Difference
   of Two $g$-Repdigits", arXiv:2507.12906, https://arxiv.org/abs/2507.12906, DOI:
   https://doi.org/10.1007/s10474-026-01610-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2507_12906.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Elementary Decimal Reduction and Verified Finite-Range Enumeration

Elementary modular, $2$-adic, and $5$-adic exponent upper bounds for base $g = 10$ across
$b \in \{2, 4, 5, 6, 8, 10, 12\}$, a verified finite-range enumeration engine for all decimal
($g = 10$) sum- and difference-of-two-repdigits solutions, exact positive-exponent counts for all
seven elementary bases, and concrete representations from Subsections 3.1 and 4.1 of Kouèssi
Norbert Adédji, Marija Bliznac Trebješanin, and Jelena Pleština, *Thabit and Williams Numbers Base
$b$ as a Sum or Difference of Two $g$-Repdigits* (`arXiv:2507.12906v2`, `main.tex`).

Every result in this module is proved under standard Lean axioms, using only integer arithmetic,
prime-power divisibility, and kernel-checked finite-range enumeration.

## Main declarations

- **Base $b = g = 10$ modular bounds**: `decimal_sum_b10_n_le_one`, `decimal_diff_b10_n_le_one`.
- **Elementary $2$-adic and $5$-adic bounds**: `decimal_sum_b{2,4,5,6,8,12}_n_le`,
  `decimal_diff_b{2,4,5,6,8,12}_n_le`.
- **Verified finite-range enumeration engine**: `parseDecimalRepdigit`,
  `parseDecimalRepdigit_eq_some_iff`, `sumSolutionsAt`, `nodup_sumSolutionsAt`,
  `mem_sumSolutionsAt_iff`, `diffSolutionsAt`, `nodup_diffSolutionsAt`, `mem_diffSolutionsAt_iff`,
  `sumSolutionsSlice`, `sumSolutionsSlice_add`, `sumSolutionsSlice_length_add`,
  `sumSolutionsPosRange`, `sumSolutionsPosRange_def`, `nodup_sumSolutionsPosRange`,
  `mem_sumSolutionsPosRange_iff`, `diffSolutionsSlice`, `diffSolutionsSlice_add`,
  `diffSolutionsSlice_length_add`, `diffSolutionsPosRange`, `diffSolutionsPosRange_def`,
  `nodup_diffSolutionsPosRange`, `mem_diffSolutionsPosRange_iff`.
- **Canonical solution sets and count bridges**: `decimalSumPosSet`, `decimalSumPosNonExSet`,
  `decimalDiffPosSet`, `not_isProp12OrderedException_ten_of_ne`,
  `decimalSumPosNonExSet_eq_decimalSumPosSet_of_ne`,
  `decimalSumPosSet_eq_setOf_mem_sumSolutionsPosRange`,
  `finite_and_ncard_decimalSumPosSet_of_bound`,
  `decimalDiffPosSet_eq_setOf_mem_diffSolutionsPosRange`,
  `finite_and_ncard_decimalDiffPosSet_of_bound`.
- **Exact positive-exponent counts for $b \in \{2, 4, 5, 6, 8, 10, 12\}$**:
  `finite_and_ncard_decimalSumPosSet_{two,four,five,six,eight,twelve}`,
  `decimalSumPosNonExSet_ten`, `decimal_sum_b10_pos_unique`,
  `finite_and_ncard_decimalSumPosNonExSet_ten`,
  `finite_and_ncard_decimalDiffPosSet_{two,four,five,six,eight,ten,twelve}`,
  `decimalDiffPosSet_twelve`.
- **Concrete base-$2$ representations**: `isSumRepdigitSolution_thm35_ex{1,2,3,4}`,
  `isDiffRepdigitSolution_thm46_ex{1,2,3,4}`.

## Source correspondence

- Subsection 3.1 (`main.tex`, lines 858–910): sum counts for $b \in \{2, 4, 5, 6, 8, 12\}$
  (Table 3, lines 864–882); base $b = g = 10$ classification (lines 885–897,
  `decimal_sum_b10_n_le_one`, `decimalSumPosNonExSet_ten`, `decimal_sum_b10_pos_unique`,
  `finite_and_ncard_decimalSumPosNonExSet_ten`); concrete base-$2$ sum representations
  (Theorem 13, lines 900–910).
- Subsection 4.1 (`main.tex`, lines 1250–1282): difference counts for
  $b \in \{2, 4, 5, 6, 8, 12\}$ (Table 5, lines 1251–1270); base $b = g = 10$ classification
  (line 1272, `decimal_diff_b10_n_le_one`, `finite_and_ncard_decimalDiffPosSet_ten`); concrete
  base-$2$ difference representations (Theorem 19, lines 1274–1282).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12906

/-! ### Cleared-denominator identities and elementary divisibility helpers -/

private lemma sum_eq_mul_nine {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) :
    9 * ((b : ℤ) + s₁) * (b : ℤ) ^ n + (9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ)) =
      (d₁ : ℤ) * 10 ^ l + (d₂ : ℤ) * 10 ^ m := by
  rw [isSumRepdigitSolution_iff] at hsol
  rcases hsol with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩
  have hmul := congrArg (· * 9) heq; rw [thabitWilliamsVal_def] at hmul; simp only [add_mul] at hmul
  have hr1 : (repdigitVal 10 d₁ l : ℤ) * 9 = (d₁ : ℤ) * ((10 : ℤ) ^ l - 1) :=
    intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10) d₁ l
  have hr2 : (repdigitVal 10 d₂ m : ℤ) * 9 = (d₂ : ℤ) * ((10 : ℤ) ^ m - 1) :=
    intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10) d₂ m
  rw [hr1, hr2] at hmul; linarith

private lemma diff_m_le_l {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) : m ≤ l := by
  rw [isDiffRepdigitSolution_iff] at hsol
  rcases hsol with ⟨hb, _, hs₁, hs₂, _, hd₁', hd₂, _, _, hm, heq⟩
  have hnn : 0 ≤ thabitWilliamsVal b n s₁ s₂ := thabitWilliamsVal_nonneg hb hs₁ hs₂
  have hlt : 10 ^ (m - 1) < 10 ^ l := (pow_pred_le_repdigitVal (by omega) hd₂ hm).trans_lt
    ((by omega : repdigitVal 10 d₂ m ≤ repdigitVal 10 d₁ l).trans_lt
      (repdigitVal_lt_pow (by omega) hd₁'))
  have : m - 1 < l := (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp hlt
  omega

private lemma diff_eq_mul_nine {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) :
    9 * ((b : ℤ) + s₁) * (b : ℤ) ^ n + (9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ)) =
      (d₁ : ℤ) * 10 ^ l - (d₂ : ℤ) * 10 ^ m := by
  rw [isDiffRepdigitSolution_iff] at hsol
  rcases hsol with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩
  have hmul := congrArg (· * 9) heq; rw [thabitWilliamsVal_def] at hmul
  simp only [add_mul, sub_mul] at hmul
  have hr1 : (repdigitVal 10 d₁ l : ℤ) * 9 = (d₁ : ℤ) * ((10 : ℤ) ^ l - 1) :=
    intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10) d₁ l
  have hr2 : (repdigitVal 10 d₂ m : ℤ) * 9 = (d₂ : ℤ) * ((10 : ℤ) ^ m - 1) :=
    intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10) d₂ m
  rw [hr1, hr2] at hmul; linarith

private lemma int_not_dvd_of_abs_lt {M x : ℤ} (hx : x ≠ 0) (hlo : -M < x) (hhi : x < M) :
    ¬ M ∣ x := by
  rintro ⟨k, rfl⟩
  have hk0 : k ≠ 0 := by rintro rfl; exact hx (by ring)
  rcases lt_or_gt_of_ne hk0 with hlt | hgt
  · have : M * k ≤ -M := by nlinarith
    omega
  · have : M ≤ M * k := by nlinarith
    omega

private lemma pow_dvd_pow_int_of_dvd {p b k n : ℕ} (hpb : p ∣ b) (hkn : k ≤ n) :
    ((p ^ k : ℕ) : ℤ) ∣ (b : ℤ) ^ n := by
  exact_mod_cast (pow_dvd_pow_of_dvd hpb k).trans (Nat.pow_dvd_pow b hkn)

private lemma ten_dvd_pow {k : ℕ} (hk : 1 ≤ k) : (10 : ℤ) ∣ (10 : ℤ) ^ k := by
  exact_mod_cast Nat.pow_dvd_pow 10 hk

private lemma hundred_dvd_pow {k : ℕ} (hk : 2 ≤ k) : (100 : ℤ) ∣ (10 : ℤ) ^ k := by
  exact_mod_cast Nat.pow_dvd_pow 10 hk

private lemma ten_pow_le {k m : ℕ} (h : k ≤ m) : ((10 ^ k : ℕ) : ℤ) ≤ (10 : ℤ) ^ m := by
  exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 10) h

private lemma ten_pow_split {a b : ℕ} (h : b ≤ a) : (10 : ℤ) ^ a = 10 ^ b * 10 ^ (a - b) := by
  rw [← pow_add]; congr 1; omega

private lemma ten_pow_ne_zero (k : ℕ) : (10 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)

private lemma exp_lt_of_prime_pow_dvd {q a b k n e : ℕ} (hq : Nat.Prime q) (hq9 : ¬ q ∣ 9)
    (hqb : ¬ q ∣ b) (ha_pos : 1 ≤ a) (ha_lt : a < q ^ e) (hdvd : q ^ k ∣ 9 * a * b ^ n) :
    k < e := by
  have hcop9 : Nat.Coprime (q ^ k) 9 := (hq.coprime_iff_not_dvd.mpr hq9).pow_left k
  have hcopb : Nat.Coprime (q ^ k) (b ^ n) := (hq.coprime_iff_not_dvd.mpr hqb).pow k n
  have hqa : q ^ k ∣ a := hcop9.dvd_of_dvd_mul_left (hcopb.dvd_of_dvd_mul_right hdvd)
  exact (Nat.pow_lt_pow_iff_right hq.one_lt).mp (lt_of_le_of_lt (Nat.le_of_dvd ha_pos hqa) ha_lt)

private lemma not_nine_or_eleven_mul_pow_eq_pow {a m n : ℕ} (ha : a = 9 ∨ a = 11) :
    (a : ℤ) * 10 ^ n ≠ 10 ^ m := by
  intro heq; have hnat : a * 10 ^ n = 10 ^ m := by exact_mod_cast heq
  rcases ha with rfl | rfl
  · have h3 : 3 ∣ 10 := Nat.Prime.dvd_of_dvd_pow (by decide) ⟨3 * 10 ^ n, by linarith⟩
    norm_num at h3
  · have h11 : 11 ∣ 10 := Nat.Prime.dvd_of_dvd_pow (by decide) ⟨10 ^ n, by linarith⟩
    norm_num at h11

private lemma digit_mul_pow_sub_one_bounds {d k e : ℕ} (hd₁ : 1 ≤ d) (hd₂ : d ≤ 9)
    (hk₁ : 1 ≤ k) (hke : k ≤ e) :
    (9 : ℤ) ≤ (d : ℤ) * ((10 : ℤ) ^ k - 1) ∧
    (d : ℤ) * ((10 : ℤ) ^ k - 1) ≤ 9 * ((10 : ℤ) ^ e - 1) := by
  have h10_lo : (10 : ℤ) ≤ (10 : ℤ) ^ k := by simpa using ten_pow_le hk₁
  have h10_hi : (10 : ℤ) ^ k ≤ (10 : ℤ) ^ e := by simpa using ten_pow_le hke
  have hd1z : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd₁
  have hd2z : (d : ℤ) ≤ 9 := by exact_mod_cast hd₂
  exact ⟨by nlinarith only [hd1z, h10_lo], by nlinarith only [hd2z, h10_lo, h10_hi]⟩

private lemma bm1_mul_pow_le {b n : ℕ} {s₁ : ℤ} (hb : 1 ≤ b) (hs₁ : s₁ = -1 ∨ s₁ = 1) :
    ((b - 1 : ℕ) : ℤ) * (b : ℤ) ^ n ≤ ((b : ℤ) + s₁) * (b : ℤ) ^ n :=
  mul_le_mul_of_nonneg_right (by rcases hs₁ with rfl | rfl <;> omega)
    (pow_nonneg (Nat.cast_nonneg b) n)

private lemma n_le_of_mul_pow_lt {b n nMax B : ℕ} (hb : 2 ≤ b)
    (hlt : (b - 1) * b ^ n < B) (hpow : B ≤ (b - 1) * b ^ (nMax + 1)) : n ≤ nMax := by
  have : n < nMax + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp
    (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt hpow))
  omega

/-! ### Base `b = g = 10` modular exponent bounds -/

/-- Every ordered (`l ≤ m`) decimal sum-of-two-repdigits solution in base `b = 10` outside the
ordered parametric infinite families satisfies `n ≤ 1`. -/
theorem decimal_sum_b10_n_le_one {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution 10 10 s₁ s₂ d₁ d₂ l m n)
    (hnotex : ¬ IsProp12OrderedException 10 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 1 := by
  have h9 := sum_eq_mul_nine hsol; push_cast at h9
  rw [isSumRepdigitSolution_iff] at hsol
  rcases hsol with ⟨_, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', hl, hm, _⟩
  rw [isSign_iff] at hs₁ hs₂; by_contra hn; push Not at hn
  set C : ℤ := 9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ)
  have h10C : (10 : ℤ) ∣ C := by
    rw [show C = (d₁ : ℤ) * 10 ^ l + (d₂ : ℤ) * 10 ^ m - 9 * (10 + s₁) * 10 ^ n by linarith]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (ten_dvd_pow hl) _)
      (dvd_mul_of_dvd_right (ten_dvd_pow hm) _))
      (dvd_mul_of_dvd_right (ten_dvd_pow (k := n) (by omega)) _)
  have hC_cases : (s₂ = -1 ∧ d₁ + d₂ = 9) ∨ (s₂ = 1 ∧ d₁ + d₂ = 11) := by
    rcases hs₂ with rfl | rfl <;> omega
  rcases hC_cases with ⟨rfl, hsum9⟩ | ⟨rfl, hsum11⟩
  · have hC0 : C = 0 := by omega
    have hfact : 9 * (10 + s₁) * 10 ^ n = 10 ^ l * ((d₁ : ℤ) + (d₂ : ℤ) * 10 ^ (m - l)) := by
      rw [ten_pow_split hlm] at h9; linarith
    rcases eq_or_lt_of_le hlm with rfl | hlt
    · simp only [Nat.sub_self, pow_zero, mul_one] at hfact
      rw [show (d₁ : ℤ) + (d₂ : ℤ) = 9 by omega] at hfact
      rcases hs₁ with rfl | rfl
      · exact not_nine_or_eleven_mul_pow_eq_pow (a := 9) (m := l) (n := n) (Or.inl rfl)
          (by push_cast; linarith)
      · exact not_nine_or_eleven_mul_pow_eq_pow (a := 11) (m := l) (n := n) (Or.inr rfl)
          (by push_cast; linarith)
    · have h10_not_rhs : ¬ (10 : ℤ) ∣ ((d₁ : ℤ) + (d₂ : ℤ) * 10 ^ (m - l)) := fun hdvd ↦ by
        have : (10 : ℤ) ∣ (d₁ : ℤ) := by
          simpa using dvd_sub hdvd (dvd_mul_of_dvd_right (ten_dvd_pow (k := m - l) (by omega))
            (d₂ : ℤ))
        omega
      have h10_not_lhs : ¬ (10 : ℤ) ∣ 9 * (10 + s₁) := by rcases hs₁ with rfl | rfl <;> omega
      have hln : l = n := by
        rcases lt_trichotomy l n with hln | hln | hnl
        · exfalso; rw [ten_pow_split (le_of_lt hln)] at hfact
          have hc : 9 * (10 + s₁) * 10 ^ (n - l) = (d₁ : ℤ) + (d₂ : ℤ) * 10 ^ (m - l) :=
            mul_left_cancel₀ (ten_pow_ne_zero l) (by linarith)
          exact h10_not_rhs (hc ▸ dvd_mul_of_dvd_right (ten_dvd_pow (k := n - l) (by omega)) _)
        · exact hln
        · exfalso; rw [ten_pow_split (le_of_lt hnl)] at hfact
          have hc : 9 * (10 + s₁) = 10 ^ (l - n) * ((d₁ : ℤ) + (d₂ : ℤ) * 10 ^ (m - l)) :=
            mul_left_cancel₀ (ten_pow_ne_zero n) (by linarith)
          exact h10_not_lhs (hc ▸ dvd_mul_of_dvd_left (ten_dvd_pow (k := l - n) (by omega)) _)
      subst hln
      have hc : 9 * (10 + s₁) = (d₁ : ℤ) + (d₂ : ℤ) * 10 ^ (m - l) :=
        mul_left_cancel₀ (ten_pow_ne_zero l) (by linarith)
      have hml_le : m - l ≤ 1 := by
        by_contra hge
        have h100 : (100 : ℤ) ≤ (10 : ℤ) ^ (m - l) := by simpa using ten_pow_le (k := 2) (by omega)
        rcases hs₁ with rfl | rfl <;> nlinarith only [hc, h100, hd₁, hd₂]
      rw [show m - l = 1 by omega, pow_one] at hc
      rcases hs₁ with rfl | rfl
      · apply hnotex; rw [isProp12OrderedException_iff]; right; right
        exact ⟨by omega, rfl, rfl, rfl, by omega, by omega, by omega, rfl⟩
      · omega
  · have hC20 : C = 20 := by omega
    have hl1 : l = 1 := by
      by_contra hlne
      have h100C : (100 : ℤ) ∣ C := by
        rw [show C = (d₁ : ℤ) * 10 ^ l + (d₂ : ℤ) * 10 ^ m - 9 * (10 + s₁) * 10 ^ n by linarith]
        exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (hundred_dvd_pow (k := l) (by omega)) _)
          (dvd_mul_of_dvd_right (hundred_dvd_pow (k := m) (by omega)) _))
          (dvd_mul_of_dvd_right (hundred_dvd_pow hn) _)
      omega
    subst hl1
    rw [pow_one, ten_pow_split (b := 1) (by omega : 1 ≤ n),
      ten_pow_split (b := 1) (by omega : 1 ≤ m), pow_one] at h9
    have hdiv10 : 9 * (10 + s₁) * 10 ^ (n - 1) + 2 = (d₁ : ℤ) + (d₂ : ℤ) * 10 ^ (m - 1) := by
      linarith
    have hm2 : 2 ≤ m := by
      by_contra hmlt; rw [show m = 1 by omega] at hdiv10; norm_num at hdiv10
      have h10n1 : (10 : ℤ) ≤ (10 : ℤ) ^ (n - 1) := by simpa using ten_pow_le (k := 1) (by omega)
      rcases hs₁ with rfl | rfl <;> nlinarith only [hdiv10, h10n1, hsum11]
    have hd1_dvd : (10 : ℤ) ∣ ((d₁ : ℤ) - 2) := by
      rw [show (d₁ : ℤ) - 2 = 9 * (10 + s₁) * 10 ^ (n - 1) - (d₂ : ℤ) * 10 ^ (m - 1) by linarith]
      exact dvd_sub (dvd_mul_of_dvd_right (ten_dvd_pow (k := n - 1) (by omega)) _)
        (dvd_mul_of_dvd_right (ten_dvd_pow (k := m - 1) (by omega)) _)
    obtain rfl : d₁ = 2 := by omega
    obtain rfl : d₂ = 9 := by omega
    rcases hs₁ with rfl | rfl
    · exact not_nine_or_eleven_mul_pow_eq_pow (a := 9) (m := m - 1) (n := n - 1) (Or.inl rfl)
        (by push_cast at hdiv10 ⊢; linarith)
    · exact not_nine_or_eleven_mul_pow_eq_pow (a := 11) (m := m - 1) (n := n - 1) (Or.inr rfl)
        (by push_cast at hdiv10 ⊢; linarith)

/-- Every decimal difference-of-two-repdigits solution in base `b = 10` satisfies `n ≤ 1`. -/
theorem decimal_diff_b10_n_le_one {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 10 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 1 := by
  have hml := diff_m_le_l hsol; have h9 := diff_eq_mul_nine hsol; push_cast at h9
  rw [isDiffRepdigitSolution_iff] at hsol
  rcases hsol with ⟨_, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', hl, hm, _⟩
  rw [isSign_iff] at hs₁ hs₂; by_contra hn; push Not at hn
  set C : ℤ := 9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ)
  have h10C : (10 : ℤ) ∣ C := by
    rw [show C = (d₁ : ℤ) * 10 ^ l - (d₂ : ℤ) * 10 ^ m - 9 * (10 + s₁) * 10 ^ n by linarith]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (ten_dvd_pow hl) _)
      (dvd_mul_of_dvd_right (ten_dvd_pow hm) _))
      (dvd_mul_of_dvd_right (ten_dvd_pow (k := n) (by omega)) _)
  have hC_cases : (s₂ = 1 ∧ C = 10) ∨ (s₂ = -1 ∧ C = -10) := by rcases hs₂ with rfl | rfl <;> omega
  have hm1 : m = 1 := by
    by_contra hmne
    have h100C : (100 : ℤ) ∣ C := by
      rw [show C = (d₁ : ℤ) * 10 ^ l - (d₂ : ℤ) * 10 ^ m - 9 * (10 + s₁) * 10 ^ n by linarith]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (hundred_dvd_pow (k := l) (by omega)) _)
        (dvd_mul_of_dvd_right (hundred_dvd_pow (k := m) (by omega)) _))
        (dvd_mul_of_dvd_right (hundred_dvd_pow hn) _)
    rcases hC_cases with ⟨_, hC⟩ | ⟨_, hC⟩ <;> omega
  subst hm1
  rw [pow_one, ten_pow_split (b := 1) (by omega : 1 ≤ n),
    ten_pow_split (b := 1) (by omega : 1 ≤ l), pow_one] at h9
  have hl2 : 2 ≤ l := by
    by_contra hllt; rw [show l = 1 by omega] at h9; norm_num at h9
    have h10n1 : (10 : ℤ) ≤ (10 : ℤ) ^ (n - 1) := by simpa using ten_pow_le (k := 1) (by omega)
    rcases hC_cases with ⟨_, hC⟩ | ⟨_, hC⟩ <;> rcases hs₁ with rfl | rfl <;>
      nlinarith only [h9, h10n1, hd₁, hd₁', hd₂, hd₂', hC]
  rcases hC_cases with ⟨rfl, hC⟩ | ⟨rfl, hC⟩
  · have hd2_dvd : (10 : ℤ) ∣ ((d₂ : ℤ) + 1) := by
      rw [show (d₂ : ℤ) + 1 = (d₁ : ℤ) * 10 ^ (l - 1) - 9 * (10 + s₁) * 10 ^ (n - 1) by linarith]
      exact dvd_sub (dvd_mul_of_dvd_right (ten_dvd_pow (k := l - 1) (by omega)) _)
        (dvd_mul_of_dvd_right (ten_dvd_pow (k := n - 1) (by omega)) _)
    omega
  · have hd2_dvd : (10 : ℤ) ∣ ((d₂ : ℤ) - 1) := by
      rw [show (d₂ : ℤ) - 1 = (d₁ : ℤ) * 10 ^ (l - 1) - 9 * (10 + s₁) * 10 ^ (n - 1) by linarith]
      exact dvd_sub (dvd_mul_of_dvd_right (ten_dvd_pow (k := l - 1) (by omega)) _)
        (dvd_mul_of_dvd_right (ten_dvd_pow (k := n - 1) (by omega)) _)
    omega

/-! ### Unified `p`-adic exponent upper bounds for `b ∈ {2, 4, 5, 6, 8, 12}` -/

private lemma decimal_sum_padic_n_le_ordered {b p q e₁ e₂ nMax : ℕ} {s₁ s₂ : ℤ}
    {d₁ d₂ l m n : ℕ} (hpq : p * q = 10) (hq : Nat.Prime q) (hq9 : ¬ q ∣ 9) (hp : p ∣ b)
    (hqb : ¬ q ∣ b) (he₁ : 1 ≤ e₁) (he₁₂ : e₁ ≤ e₂) (hnMax : e₂ - 1 ≤ nMax)
    (hpe₁ : 27 < p ^ e₁) (hqb_e₁ : b + 1 < q ^ e₁) (hpe₂ : 9 * 10 ^ (e₁ - 1) + 9 < p ^ e₂)
    (hpow : 10 ^ (e₁ - 1) + 10 ^ (e₂ - 1) ≤ (b - 1) * b ^ (nMax + 1)) (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) : n ≤ nMax := by
  have h9 := sum_eq_mul_nine hsol
  rw [isSumRepdigitSolution_iff] at hsol
  rcases hsol with ⟨hb, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', hl, hm, heq⟩
  rw [isSign_iff] at hs₁ hs₂
  have hp10 : p ∣ 10 := ⟨q, hpq.symm⟩; have hq10 : q ∣ 10 := ⟨p, by linarith⟩
  set a : ℕ := ((b : ℤ) + s₁).toNat
  have ha_cast : (a : ℤ) = (b : ℤ) + s₁ := by rcases hs₁ with rfl | rfl <;> omega
  have ha_pos : 1 ≤ a := by rcases hs₁ with rfl | rfl <;> omega
  have ha_lt1 : a < q ^ e₁ := lt_of_le_of_lt (by rcases hs₁ with rfl | rfl <;> omega) hqb_e₁
  set C : ℤ := 9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ)
  have hstep1 : n ≤ e₁ - 1 ∨ l ≤ e₁ - 1 := by
    by_cases hC0 : C = 0
    · right
      have hmul : 9 * (a : ℤ) * (b : ℤ) ^ n =
          (10 : ℤ) ^ l * ((d₁ : ℤ) + (d₂ : ℤ) * 10 ^ (m - l)) := by
        rw [ten_pow_split hlm] at h9; rw [ha_cast]; linarith
      have hnat : 9 * a * b ^ n = 10 ^ l * (d₁ + d₂ * 10 ^ (m - l)) := by exact_mod_cast hmul
      have := exp_lt_of_prime_pow_dvd hq hq9 hqb ha_pos ha_lt1
        ((pow_dvd_pow_of_dvd hq10 l).trans ⟨d₁ + d₂ * 10 ^ (m - l), hnat⟩)
      omega
    · by_contra hboth; push Not at hboth
      have hpC : ((p ^ e₁ : ℕ) : ℤ) ∣ C := by
        rw [show C = (d₁ : ℤ) * 10 ^ l + (d₂ : ℤ) * 10 ^ m -
            9 * ((b : ℤ) + s₁) * (b : ℤ) ^ n by linarith]
        exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_int_of_dvd hp10 (by omega)) _)
          (dvd_mul_of_dvd_right (pow_dvd_pow_int_of_dvd hp10 (by omega)) _))
          (dvd_mul_of_dvd_right (pow_dvd_pow_int_of_dvd hp (by omega)) _)
      exact int_not_dvd_of_abs_lt hC0 (by rcases hs₂ with rfl | rfl <;> omega)
        (by rcases hs₂ with rfl | rfl <;> omega) hpC
  rcases hstep1 with hn_small | hl_le; · omega
  set K : ℤ := (d₁ : ℤ) * ((10 : ℤ) ^ l - 1) - 9 * s₂ - (d₂ : ℤ)
  have hK_eq : 9 * ((b : ℤ) + s₁) * (b : ℤ) ^ n - (d₂ : ℤ) * 10 ^ m = K := by linarith
  have hstep2 : n ≤ e₂ - 1 ∨ m ≤ e₂ - 1 := by
    by_cases hK0 : K = 0
    · right
      have hmul : 9 * (a : ℤ) * (b : ℤ) ^ n = (d₂ : ℤ) * 10 ^ m := by rw [ha_cast]; linarith
      have hnat : 9 * a * b ^ n = d₂ * 10 ^ m := by exact_mod_cast hmul
      have := exp_lt_of_prime_pow_dvd hq hq9 hqb ha_pos
        (ha_lt1.trans_le (Nat.pow_le_pow_right hq.pos he₁₂))
        ((pow_dvd_pow_of_dvd hq10 m).trans ⟨d₂, by linarith⟩)
      omega
    · by_contra hboth; push Not at hboth
      have hpK : ((p ^ e₂ : ℕ) : ℤ) ∣ K := by
        rw [← hK_eq]; exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_int_of_dvd hp (by omega)) _)
          (dvd_mul_of_dvd_right (pow_dvd_pow_int_of_dvd hp10 (by omega)) _)
      have ⟨hd1_lo, hd1_hi⟩ := digit_mul_pow_sub_one_bounds hd₁ hd₁' hl hl_le
      have hpe2' : 9 * (10 : ℤ) ^ (e₁ - 1) + 9 < ((p ^ e₂ : ℕ) : ℤ) := by exact_mod_cast hpe₂
      have h9_lt : (9 : ℤ) < ((p ^ e₂ : ℕ) : ℤ) := by exact_mod_cast (by omega : 9 < p ^ e₂)
      exact int_not_dvd_of_abs_lt hK0 (by rcases hs₂ with rfl | rfl <;> omega)
        (by rcases hs₂ with rfl | rfl <;> omega) hpK
  rcases hstep2 with hn_small | hm_le; · omega
  have hr1 : repdigitVal 10 d₁ l ≤ 10 ^ (e₁ - 1) - 1 :=
    (repdigitVal_le_pow_sub_one (by omega) hd₁').trans
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hl_le) 1)
  have hr2 : repdigitVal 10 d₂ m ≤ 10 ^ (e₂ - 1) - 1 :=
    (repdigitVal_le_pow_sub_one (by omega) hd₂').trans
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hm_le) 1)
  have h10e1 : 1 ≤ 10 ^ (e₁ - 1) := Nat.one_le_pow _ 10 (by omega)
  have h10e2 : 1 ≤ 10 ^ (e₂ - 1) := Nat.one_le_pow _ 10 (by omega)
  have hr1' : (repdigitVal 10 d₁ l : ℤ) ≤ (10 : ℤ) ^ (e₁ - 1) - 1 := by
    zify [h10e1] at hr1; exact hr1
  have hr2' : (repdigitVal 10 d₂ m : ℤ) ≤ (10 : ℤ) ^ (e₂ - 1) - 1 := by
    zify [h10e2] at hr2; exact hr2
  rw [thabitWilliamsVal_def] at heq
  have hbm1 := bm1_mul_pow_le (n := n) (by omega : 1 ≤ b) hs₁
  have hlt_int : ((b - 1 : ℕ) : ℤ) * (b : ℤ) ^ n <
      ((10 ^ (e₁ - 1) + 10 ^ (e₂ - 1) : ℕ) : ℤ) := by
    push_cast; rcases hs₂ with rfl | rfl <;> linarith
  exact n_le_of_mul_pow_lt hb (by exact_mod_cast hlt_int) hpow

private lemma decimal_sum_padic_n_le {b p q e₁ e₂ nMax : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hpq : p * q = 10) (hq : Nat.Prime q) (hq9 : ¬ q ∣ 9) (hp : p ∣ b) (hqb : ¬ q ∣ b)
    (he₁ : 1 ≤ e₁) (he₁₂ : e₁ ≤ e₂) (hnMax : e₂ - 1 ≤ nMax) (hpe₁ : 27 < p ^ e₁)
    (hqb_e₁ : b + 1 < q ^ e₁) (hpe₂ : 9 * 10 ^ (e₁ - 1) + 9 < p ^ e₂)
    (hpow : 10 ^ (e₁ - 1) + 10 ^ (e₂ - 1) ≤ (b - 1) * b ^ (nMax + 1))
    (hsol : IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) : n ≤ nMax := by
  rcases le_total l m with hlm | hml
  · exact decimal_sum_padic_n_le_ordered hpq hq hq9 hp hqb he₁ he₁₂ hnMax hpe₁ hqb_e₁ hpe₂ hpow
      hlm hsol
  · exact decimal_sum_padic_n_le_ordered hpq hq hq9 hp hqb he₁ he₁₂ hnMax hpe₁ hqb_e₁ hpe₂ hpow
      hml hsol.swap

private lemma decimal_diff_padic_n_le {b p e₁ e₂ nMax : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hp : p ∣ b) (hp10 : p ∣ 10) (he₁ : 1 ≤ e₁) (he₁₂ : e₁ ≤ e₂) (hnMax : e₂ - 1 ≤ nMax)
    (hpe₁ : 17 < p ^ e₁) (hpe₂ : 9 * 10 ^ (e₁ - 1) + 9 < p ^ e₂)
    (hpow : 10 ^ (e₂ - 1) ≤ (b - 1) * b ^ (nMax + 1))
    (hsol : IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) : n ≤ nMax := by
  have hml := diff_m_le_l hsol; have h9 := diff_eq_mul_nine hsol
  rw [isDiffRepdigitSolution_iff] at hsol
  rcases hsol with ⟨hb, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', _, hm, heq⟩
  rw [isSign_iff] at hs₁ hs₂
  set C : ℤ := 9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ)
  have hstep1 : n ≤ e₁ - 1 ∨ m ≤ e₁ - 1 := by
    by_contra hboth; push Not at hboth
    have hpC : ((p ^ e₁ : ℕ) : ℤ) ∣ C := by
      rw [show C = (d₁ : ℤ) * 10 ^ l - (d₂ : ℤ) * 10 ^ m -
          9 * ((b : ℤ) + s₁) * (b : ℤ) ^ n by linarith]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_int_of_dvd hp10 (by omega)) _)
        (dvd_mul_of_dvd_right (pow_dvd_pow_int_of_dvd hp10 (by omega)) _))
        (dvd_mul_of_dvd_right (pow_dvd_pow_int_of_dvd hp (by omega)) _)
    exact int_not_dvd_of_abs_lt (by rcases hs₂ with rfl | rfl <;> omega)
      (by rcases hs₂ with rfl | rfl <;> omega) (by rcases hs₂ with rfl | rfl <;> omega) hpC
  rcases hstep1 with hn_small | hm_le; · omega
  set K : ℤ := (d₂ : ℤ) * ((10 : ℤ) ^ m - 1) + (d₁ : ℤ) + 9 * s₂
  have hK_eq : 9 * ((b : ℤ) + s₁) * (b : ℤ) ^ n - (d₁ : ℤ) * 10 ^ l = -K := by linarith
  have hstep2 : n ≤ e₂ - 1 ∨ l ≤ e₂ - 1 := by
    by_contra hboth; push Not at hboth
    have hpK : ((p ^ e₂ : ℕ) : ℤ) ∣ K := dvd_neg.mp <| by
      rw [← hK_eq]; exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_int_of_dvd hp (by omega)) _)
        (dvd_mul_of_dvd_right (pow_dvd_pow_int_of_dvd hp10 (by omega)) _)
    have ⟨hd2_lo, hd2_hi⟩ := digit_mul_pow_sub_one_bounds hd₂ hd₂' hm hm_le
    have hpe2' : 9 * (10 : ℤ) ^ (e₁ - 1) + 9 < ((p ^ e₂ : ℕ) : ℤ) := by exact_mod_cast hpe₂
    exact int_not_dvd_of_abs_lt (by rcases hs₂ with rfl | rfl <;> omega)
      (by rcases hs₂ with rfl | rfl <;> omega) (by rcases hs₂ with rfl | rfl <;> omega) hpK
  rcases hstep2 with hn_small | hl_le; · omega
  have hr1 : repdigitVal 10 d₁ l ≤ 10 ^ (e₂ - 1) - 1 :=
    (repdigitVal_le_pow_sub_one (by omega) hd₁').trans
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hl_le) 1)
  have hr2_pos : 1 ≤ repdigitVal 10 d₂ m := repdigitVal_pos (by omega) hd₂ hm
  have h10e2 : 1 ≤ 10 ^ (e₂ - 1) := Nat.one_le_pow _ 10 (by omega)
  have hr1' : (repdigitVal 10 d₁ l : ℤ) ≤ (10 : ℤ) ^ (e₂ - 1) - 1 := by
    zify [h10e2] at hr1; exact hr1
  rw [thabitWilliamsVal_def] at heq
  have hbm1 := bm1_mul_pow_le (n := n) (by omega : 1 ≤ b) hs₁
  have hlt_int : ((b - 1 : ℕ) : ℤ) * (b : ℤ) ^ n < ((10 ^ (e₂ - 1) : ℕ) : ℤ) := by
    have hr2' : (1 : ℤ) ≤ (repdigitVal 10 d₂ m : ℤ) := by exact_mod_cast hr2_pos
    push_cast; rcases hs₂ with rfl | rfl <;> linarith
  exact n_le_of_mul_pow_lt hb (by exact_mod_cast hlt_int) hpow

private lemma decimal_sum_even_n_le {b nMax : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (h2 : 2 ∣ b) (h5 : ¬ 5 ∣ b) (hb : b + 1 < 5 ^ 5) (hnMax : 16 ≤ nMax)
    (hpow : 10 ^ 4 + 10 ^ 16 ≤ (b - 1) * b ^ (nMax + 1))
    (hsol : IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) : n ≤ nMax :=
  decimal_sum_padic_n_le (p := 2) (q := 5) (e₁ := 5) (e₂ := 17) rfl (by decide) (by decide) h2 h5
    (by omega) (by omega) hnMax (by norm_num) hb (by norm_num) hpow hsol

private lemma decimal_diff_even_n_le {b nMax : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (h2 : 2 ∣ b) (hnMax : 16 ≤ nMax) (hpow : 10 ^ 16 ≤ (b - 1) * b ^ (nMax + 1))
    (hsol : IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) : n ≤ nMax :=
  decimal_diff_padic_n_le (p := 2) (e₁ := 5) (e₂ := 17) h2 (by decide) (by omega) (by omega) hnMax
    (by norm_num) (by norm_num) hpow hsol

/-- Every decimal sum-of-two-repdigits solution in base `b = 2` satisfies `n ≤ 53`. -/
theorem decimal_sum_b2_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution 2 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 53 :=
  decimal_sum_even_n_le (by decide) (by decide) (by norm_num) (by omega) (by norm_num) hsol

/-- Every decimal sum-of-two-repdigits solution in base `b = 4` satisfies `n ≤ 25`. -/
theorem decimal_sum_b4_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution 4 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 25 :=
  decimal_sum_even_n_le (by decide) (by decide) (by norm_num) (by omega) (by norm_num) hsol

/-- Every decimal sum-of-two-repdigits solution in base `b = 5` satisfies `n ≤ 4`. -/
theorem decimal_sum_b5_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution 5 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 4 :=
  decimal_sum_padic_n_le (p := 5) (q := 2) (e₁ := 3) (e₂ := 5) (nMax := 4) rfl (by decide)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hsol

/-- Every decimal sum-of-two-repdigits solution in base `b = 6` satisfies `n ≤ 19`. -/
theorem decimal_sum_b6_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution 6 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 19 :=
  decimal_sum_even_n_le (by decide) (by decide) (by norm_num) (by omega) (by norm_num) hsol

/-- Every decimal sum-of-two-repdigits solution in base `b = 8` satisfies `n ≤ 16`. -/
theorem decimal_sum_b8_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution 8 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 16 :=
  decimal_sum_even_n_le (by decide) (by decide) (by norm_num) (by omega) (by norm_num) hsol

/-- Every decimal sum-of-two-repdigits solution in base `b = 12` satisfies `n ≤ 16`. -/
theorem decimal_sum_b12_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution 12 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 16 :=
  decimal_sum_even_n_le (by decide) (by decide) (by norm_num) (by omega) (by norm_num) hsol

/-- Every decimal difference-of-two-repdigits solution in base `b = 2` satisfies `n ≤ 53`. -/
theorem decimal_diff_b2_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 2 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 53 :=
  decimal_diff_even_n_le (by decide) (by omega) (by norm_num) hsol

/-- Every decimal difference-of-two-repdigits solution in base `b = 4` satisfies `n ≤ 25`. -/
theorem decimal_diff_b4_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 4 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 25 :=
  decimal_diff_even_n_le (by decide) (by omega) (by norm_num) hsol

/-- Every decimal difference-of-two-repdigits solution in base `b = 5` satisfies `n ≤ 2`. -/
theorem decimal_diff_b5_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 5 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 2 :=
  decimal_diff_padic_n_le (p := 5) (e₁ := 2) (e₂ := 3) (nMax := 2) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) hsol

/-- Every decimal difference-of-two-repdigits solution in base `b = 6` satisfies `n ≤ 19`. -/
theorem decimal_diff_b6_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 6 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 19 :=
  decimal_diff_even_n_le (by decide) (by omega) (by norm_num) hsol

/-- Every decimal difference-of-two-repdigits solution in base `b = 8` satisfies `n ≤ 16`. -/
theorem decimal_diff_b8_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 8 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 16 :=
  decimal_diff_even_n_le (by decide) (by omega) (by norm_num) hsol

/-- Every decimal difference-of-two-repdigits solution in base `b = 12` satisfies `n ≤ 16`. -/
theorem decimal_diff_b12_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 12 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 16 :=
  decimal_diff_even_n_le (by decide) (by omega) (by norm_num) hsol

/-! ### Verified finite-range decimal enumeration engine -/

/-- Parse a natural number `x` as a decimal repdigit `repdigitVal 10 d k` (`1 ≤ d ≤ 9`, `1 ≤ k`),
returning `some (d, k)` if `x` is a decimal repdigit and `none` otherwise. -/
@[expose] def parseDecimalRepdigit (x : ℕ) : Option (ℕ × ℕ) :=
  let d := x % 10
  if d = 0 then none
  else if x < 10 then some (d, 1)
  else if (x / 10) % 10 ≠ d then none
  else
    let k := Nat.log 10 x + 1
    if d * (10 ^ k - 1) = 9 * x then some (d, k) else none

/-- Characterization of `parseDecimalRepdigit x = some (d, k)` in terms of `repdigitVal 10 d k`. -/
theorem parseDecimalRepdigit_eq_some_iff {x d k : ℕ} :
    parseDecimalRepdigit x = some (d, k) ↔ 1 ≤ d ∧ d ≤ 9 ∧ 1 ≤ k ∧ x = repdigitVal 10 d k := by
  constructor
  · intro h; unfold parseDecimalRepdigit at h; dsimp only at h
    by_cases h0 : x % 10 = 0; · simp [h0] at h
    simp only [h0, ↓reduceIte] at h
    by_cases hlt : x < 10
    · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by omega, by omega, le_refl 1, by rw [repdigitVal_one_right (by omega)]; omega⟩
    simp only [hlt, ↓reduceIte] at h
    by_cases hdiv : (x / 10) % 10 ≠ x % 10; · simp [hdiv] at h
    simp only [hdiv, ↓reduceIte] at h
    by_cases heq : x % 10 * (10 ^ (Nat.log 10 x + 1) - 1) = 9 * x
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hmul := repdigitVal_mul_sub_one (by omega : 2 ≤ 10) (x % 10) (Nat.log 10 x + 1)
      exact ⟨by omega, by omega, Nat.le_add_left 1 _, by omega⟩
    · simp [heq] at h
  · rintro ⟨hd₁, hd₂, hk, rfl⟩; unfold parseDecimalRepdigit; dsimp only
    cases k with
    | zero => omega
    | succ k' =>
      have hsucc := repdigitVal_succ (by omega : 2 ≤ 10) d k'
      have hmod : repdigitVal 10 d (k' + 1) % 10 = d := by rw [hsucc]; omega
      simp only [hmod, show d ≠ 0 by omega, ↓reduceIte]
      cases k' with
      | zero =>
        rw [repdigitVal_one_right (by omega : 2 ≤ 10)]; simp only [show d < 10 by omega, ↓reduceIte]
      | succ k'' =>
        have hge10 : 10 ≤ repdigitVal 10 d (k'' + 2) := by
          have h1 := pow_pred_le_repdigitVal (g := 10) (d := d) (m := k'' + 2)
            (by omega) hd₁ (by omega)
          have h2 : 10 ≤ 10 ^ (k'' + 1) :=
            (by norm_num : 10 = 10 ^ 1) ▸ Nat.pow_le_pow_right (by omega) (by omega)
          simpa using h2.trans h1
        have hdiv10 : repdigitVal 10 d (k'' + 2) / 10 = repdigitVal 10 d (k'' + 1) := by
          rw [hsucc]; omega
        have hmod2 : repdigitVal 10 d (k'' + 1) % 10 = d := by
          rw [repdigitVal_succ (by omega : 2 ≤ 10) d k'']; omega
        have hlog : Nat.log 10 (repdigitVal 10 d (k'' + 2)) = k'' + 1 := by
          rw [Nat.log_eq_iff (Or.inl (Nat.succ_ne_zero k''))]
          exact ⟨pow_pred_le_repdigitVal (g := 10) (by omega) hd₁ (by omega),
            repdigitVal_lt_pow (g := 10) (by omega) hd₂⟩
        have hmul : d * (10 ^ (k'' + 2) - 1) = 9 * repdigitVal 10 d (k'' + 2) := by
          have h := repdigitVal_mul_sub_one (by omega : 2 ≤ 10) d (k'' + 2); omega
        simp only [show ¬ repdigitVal 10 d (k'' + 2) < 10 by omega, hdiv10, hmod2, ne_eq,
          not_true_eq_false, hlog, ↓reduceIte]
        rw [ite_eq_left_iff]; intro hne; exact absurd hmul hne

private lemma nodup_flatMap_of_proj {α β : Type*} {l : List α} {f : α → List β}
    (p : β → α) (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hp : ∀ a ∈ l, ∀ b ∈ f a, p b = a) : (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, hl.imp_of_mem fun ha hb hab x hxa hxb ↦ ?_⟩
  exact hab ((hp _ ha x hxa).symm.trans (hp _ hb x hxb))

private lemma nodup_pair_flatMap {α β γ : Type*} {l₁ : List α} {l₂ : List β}
    (f : α → β → List γ) (p₁ : γ → α) (p₂ : γ → β) (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hf : ∀ a ∈ l₁, ∀ b ∈ l₂, (f a b).Nodup)
    (hp : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ f a b, p₁ c = a ∧ p₂ c = b) :
    (l₁.flatMap fun a ↦ l₂.flatMap fun b ↦ f a b).Nodup := by
  refine nodup_flatMap_of_proj p₁ h₁
    (fun a ha ↦ nodup_flatMap_of_proj p₂ h₂ (fun b hb ↦ hf a ha b hb)
      (fun b hb c hc ↦ (hp a ha b hb c hc).2))
    (fun a ha c hc ↦ ?_)
  rw [List.mem_flatMap] at hc; rcases hc with ⟨b, hb, hc⟩; exact (hp a ha b hb c hc).1

private lemma mem_digits_one_to_nine {d : ℕ} :
    d ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ) ↔ 1 ≤ d ∧ d ≤ 9 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Enumerate all ordered (`l ≤ m`) decimal sum-of-two-repdigits solutions
`(s₁, s₂, d₁, d₂, l, m, n)` at base `b` and exponent `n`. -/
@[expose] def sumSolutionsAt (b n : ℕ) : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  ([-1, 1] : List ℤ).flatMap fun s₁ ↦
    ([-1, 1] : List ℤ).flatMap fun s₂ ↦
      let val := thabitWilliamsVal b n s₁ s₂
      if val ≤ 0 then []
      else
        let N := val.toNat
        let D := Nat.log 10 N + 1
        let ms := if D ≤ 1 then [1] else [D - 1, D]
        ms.flatMap fun m ↦
          ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).flatMap fun d₂ ↦
            let r₂ := repdigitVal 10 d₂ m
            if r₂ < N then
              match parseDecimalRepdigit (N - r₂) with
              | some (d₁, l) => if l ≤ m then [(s₁, s₂, d₁, d₂, l, m, n)] else []
              | none => []
            else []

private lemma mem_sumStep_iff {n N m d₂ : ℕ} {s₁ s₂ : ℤ} {t : ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ} :
    t ∈ (if repdigitVal 10 d₂ m < N then match parseDecimalRepdigit (N - repdigitVal 10 d₂ m) with
        | some (d₁, l) => if l ≤ m then [(s₁, s₂, d₁, d₂, l, m, n)] else [] | none => []
      else []) ↔ ∃ d₁ l, repdigitVal 10 d₂ m < N ∧
        parseDecimalRepdigit (N - repdigitVal 10 d₂ m) = some (d₁, l) ∧
        l ≤ m ∧ t = (s₁, s₂, d₁, d₂, l, m, n) := by
  by_cases hr : repdigitVal 10 d₂ m < N
  · simp only [hr, ↓reduceIte, true_and]
    cases parseDecimalRepdigit (N - repdigitVal 10 d₂ m) with
    | none => simp
    | some p => rcases p with ⟨d₁, l⟩; by_cases hlm : l ≤ m <;> simp [hlm]
  · simp [hr]

private lemma nodup_sumStep (n N m d₂ : ℕ) (s₁ s₂ : ℤ) :
    (if repdigitVal 10 d₂ m < N then match parseDecimalRepdigit (N - repdigitVal 10 d₂ m) with
        | some (d₁, l) => if l ≤ m then [(s₁, s₂, d₁, d₂, l, m, n)] else [] | none => []
      else []).Nodup := by
  by_cases hr : repdigitVal 10 d₂ m < N
  · simp only [hr, ↓reduceIte]
    cases parseDecimalRepdigit (N - repdigitVal 10 d₂ m) with
    | none => exact List.nodup_nil
    | some p => by_cases hlm : p.2 ≤ m <;> simp [hlm]
  · simp [hr]

private lemma mem_sumSolutionsAt_elim {b n : ℕ} {t : ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (ht : t ∈ sumSolutionsAt b n) :
    ∃ s₁ ∈ ([-1, 1] : List ℤ), ∃ s₂ ∈ ([-1, 1] : List ℤ), 0 < thabitWilliamsVal b n s₁ s₂ ∧
      ∃ m ∈ (if Nat.log 10 (thabitWilliamsVal b n s₁ s₂).toNat + 1 ≤ 1 then [1]
        else [Nat.log 10 (thabitWilliamsVal b n s₁ s₂).toNat,
          Nat.log 10 (thabitWilliamsVal b n s₁ s₂).toNat + 1]),
      ∃ d₂ ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ), ∃ d₁ l,
        repdigitVal 10 d₂ m < (thabitWilliamsVal b n s₁ s₂).toNat ∧
        parseDecimalRepdigit ((thabitWilliamsVal b n s₁ s₂).toNat - repdigitVal 10 d₂ m) =
          some (d₁, l) ∧ l ≤ m ∧ t = (s₁, s₂, d₁, d₂, l, m, n) := by
  unfold sumSolutionsAt at ht
  rw [List.mem_flatMap] at ht; rcases ht with ⟨s₁, hs₁, ht⟩
  rw [List.mem_flatMap] at ht; rcases ht with ⟨s₂, hs₂, ht⟩
  by_cases hval : thabitWilliamsVal b n s₁ s₂ ≤ 0
  · simp [hval] at ht
  · simp only [hval, ↓reduceIte, Nat.add_sub_cancel] at ht
    rw [List.mem_flatMap] at ht; rcases ht with ⟨m, hm, ht⟩
    rw [List.mem_flatMap] at ht; rcases ht with ⟨d₂, hd₂, ht⟩
    rcases mem_sumStep_iff.mp ht with ⟨d₁, l, hr, hp, hlm, rfl⟩
    exact ⟨s₁, hs₁, s₂, hs₂, by omega, m, hm, d₂, hd₂, d₁, l, hr, hp, hlm, rfl⟩

/-- The list `sumSolutionsAt b n` has no duplicate entries. -/
theorem nodup_sumSolutionsAt (b n : ℕ) : (sumSolutionsAt b n).Nodup := by
  unfold sumSolutionsAt
  refine nodup_pair_flatMap _ (fun t ↦ t.1) (fun t ↦ t.2.1) (by decide) (by decide)
    (fun s₁ _ s₂ _ ↦ ?_) (fun s₁ _ s₂ _ t ht ↦ ?_)
  · by_cases hval : thabitWilliamsVal b n s₁ s₂ ≤ 0; · simp [hval]
    simp only [hval, ↓reduceIte]
    have hms : (if Nat.log 10 (thabitWilliamsVal b n s₁ s₂).toNat + 1 ≤ 1 then [1]
        else [Nat.log 10 (thabitWilliamsVal b n s₁ s₂).toNat + 1 - 1,
          Nat.log 10 (thabitWilliamsVal b n s₁ s₂).toNat + 1]).Nodup := by
      by_cases hD : Nat.log 10 (thabitWilliamsVal b n s₁ s₂).toNat + 1 ≤ 1
      · simp [hD]
      · simp only [hD, ↓reduceIte, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_true]; omega
    exact nodup_pair_flatMap _ (fun t ↦ t.2.2.2.2.2.1) (fun t ↦ t.2.2.2.1) hms (by decide)
      (fun m _ d₂ _ ↦ nodup_sumStep n _ m d₂ s₁ s₂)
      (fun _ _ _ _ t ht ↦ by
        rcases mem_sumStep_iff.mp ht with ⟨_, _, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩)
  · by_cases hval : thabitWilliamsVal b n s₁ s₂ ≤ 0; · simp [hval] at ht
    simp only [hval, ↓reduceIte] at ht
    rw [List.mem_flatMap] at ht; rcases ht with ⟨m, _, ht⟩
    rw [List.mem_flatMap] at ht; rcases ht with ⟨d₂, _, ht⟩
    rcases mem_sumStep_iff.mp ht with ⟨_, _, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩

/-- Completeness and soundness of `sumSolutionsAt b n` for every base `b ≥ 2`. -/
theorem mem_sumSolutionsAt_iff {b n : ℕ} (hb : 2 ≤ b) {s₁ s₂ : ℤ} {d₁ d₂ l m n' : ℕ} :
    (s₁, s₂, d₁, d₂, l, m, n') ∈ sumSolutionsAt b n ↔
      n' = n ∧ l ≤ m ∧ IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n' := by
  constructor
  · intro hmem
    rcases mem_sumSolutionsAt_elim hmem with
      ⟨s₁', hs₁', s₂', hs₂', hval, m', hm', d₂', hd₂', d₁', l', hr₂, hp, hlm', heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hn_eq⟩; subst n'
    rcases parseDecimalRepdigit_eq_some_iff.mp hp with ⟨hd₁, hd₁', hl, hrem⟩
    have hd₂ := mem_digits_one_to_nine.mp hd₂'
    have hm : 1 ≤ m := by
      by_cases hD : Nat.log 10 (thabitWilliamsVal b n s₁ s₂).toNat + 1 ≤ 1
      · simp only [hD, ↓reduceIte, List.mem_singleton] at hm'; omega
      · simp only [hD, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm'; omega
    refine ⟨rfl, hlm', ?_⟩; rw [isSumRepdigitSolution_iff]
    refine ⟨hb, by omega, isSign_iff.mpr (by simpa using hs₁'),
      isSign_iff.mpr (by simpa using hs₂'), hd₁, hd₁', hd₂.1, hd₂.2, hl, hm, ?_⟩
    have hN_cast : ((thabitWilliamsVal b n s₁ s₂).toNat : ℤ) = thabitWilliamsVal b n s₁ s₂ :=
      Int.toNat_of_nonneg (by omega)
    omega
  · rintro ⟨hn', hlm, hsol⟩; subst n'
    rw [isSumRepdigitSolution_iff] at hsol
    rcases hsol with ⟨_, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', hl, hm, heq⟩
    rw [isSign_iff] at hs₁ hs₂
    have hr1_pos := repdigitVal_pos (g := 10) (by omega) hd₁ hl
    have hr2_pos := repdigitVal_pos (g := 10) (by omega) hd₂ hm
    have hval_pos : 0 < thabitWilliamsVal b n s₁ s₂ := by omega
    set N := (thabitWilliamsVal b n s₁ s₂).toNat
    have hN_eq : N = repdigitVal 10 d₁ l + repdigitVal 10 d₂ m := by omega
    set D := Nat.log 10 N + 1
    have h10_lo : 10 ^ (D - 1) ≤ N := by simpa [D] using Nat.pow_log_le_self 10 (by omega : N ≠ 0)
    have h10_hi : N < 10 ^ D := Nat.lt_pow_succ_log_self (by omega : 1 < 10) N
    have hm_le_D : m ≤ D := by
      have : m - 1 < D := (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp <|
        (pow_pred_le_repdigitVal (by omega) hd₂ hm).trans_lt (lt_of_lt_of_le (by omega) h10_hi.le)
      omega
    have hD_le_m1 : D - 1 ≤ m := by
      have hr1_lt : repdigitVal 10 d₁ l < 10 ^ m :=
        (repdigitVal_lt_pow (by omega) hd₁').trans_le (Nat.pow_le_pow_right (by omega) hlm)
      have hr2_lt := repdigitVal_lt_pow (g := 10) (m := m) (by omega) hd₂'
      have hN_lt : N < 10 ^ (m + 1) := by rw [pow_succ]; omega
      have : D - 1 < m + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp
        (h10_lo.trans_lt hN_lt)
      omega
    have hm_mem : m ∈ (if D ≤ 1 then [1] else [D - 1, D]) := by
      by_cases hD : D ≤ 1
      · simp only [hD, ↓reduceIte, List.mem_singleton]; omega
      · simp only [hD, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hp : parseDecimalRepdigit (N - repdigitVal 10 d₂ m) = some (d₁, l) := by
      rw [parseDecimalRepdigit_eq_some_iff]; exact ⟨hd₁, hd₁', hl, by omega⟩
    unfold sumSolutionsAt
    rw [List.mem_flatMap]; refine ⟨s₁, by simpa using hs₁, ?_⟩
    rw [List.mem_flatMap]; refine ⟨s₂, by simpa using hs₂, ?_⟩
    simp only [show ¬ thabitWilliamsVal b n s₁ s₂ ≤ 0 by omega, ↓reduceIte]
    rw [List.mem_flatMap]; refine ⟨m, hm_mem, ?_⟩
    rw [List.mem_flatMap]; refine ⟨d₂, mem_digits_one_to_nine.mpr ⟨hd₂, hd₂'⟩, ?_⟩
    exact mem_sumStep_iff.mpr ⟨d₁, l, by omega, hp, hlm, rfl⟩

/-- Enumerate all positive-value decimal difference-of-two-repdigits solutions
`(s₁, s₂, d₁, d₂, l, m, n)` at base `b` and exponent `n`. -/
@[expose] def diffSolutionsAt (b n : ℕ) : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  ([-1, 1] : List ℤ).flatMap fun s₁ ↦
    ([-1, 1] : List ℤ).flatMap fun s₂ ↦
      let val := thabitWilliamsVal b n s₁ s₂
      if val ≤ 0 then []
      else
        let N := val.toNat
        let D := Nat.log 10 N + 1
        [D, D + 1].flatMap fun l ↦
          ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).flatMap fun d₁ ↦
            let r₁ := repdigitVal 10 d₁ l
            if N < r₁ then
              match parseDecimalRepdigit (r₁ - N) with
              | some (d₂, m) => [(s₁, s₂, d₁, d₂, l, m, n)]
              | none => []
            else []

private lemma mem_diffStep_iff {n N l d₁ : ℕ} {s₁ s₂ : ℤ} {t : ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ} :
    t ∈ (if N < repdigitVal 10 d₁ l then match parseDecimalRepdigit (repdigitVal 10 d₁ l - N) with
        | some (d₂, m) => [(s₁, s₂, d₁, d₂, l, m, n)] | none => []
      else []) ↔ ∃ d₂ m, N < repdigitVal 10 d₁ l ∧
        parseDecimalRepdigit (repdigitVal 10 d₁ l - N) = some (d₂, m) ∧
        t = (s₁, s₂, d₁, d₂, l, m, n) := by
  by_cases hr : N < repdigitVal 10 d₁ l
  · simp only [hr, ↓reduceIte, true_and]
    cases parseDecimalRepdigit (repdigitVal 10 d₁ l - N) with
    | none => simp
    | some p => rcases p with ⟨d₂, m⟩; simp
  · simp [hr]

private lemma nodup_diffStep (n N l d₁ : ℕ) (s₁ s₂ : ℤ) :
    (if N < repdigitVal 10 d₁ l then match parseDecimalRepdigit (repdigitVal 10 d₁ l - N) with
        | some (d₂, m) => [(s₁, s₂, d₁, d₂, l, m, n)] | none => []
      else []).Nodup := by
  by_cases hr : N < repdigitVal 10 d₁ l
  · simp only [hr, ↓reduceIte]
    cases parseDecimalRepdigit (repdigitVal 10 d₁ l - N) with
    | none => exact List.nodup_nil
    | some p => simp
  · simp [hr]

private lemma mem_diffSolutionsAt_elim {b n : ℕ} {t : ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (ht : t ∈ diffSolutionsAt b n) :
    ∃ s₁ ∈ ([-1, 1] : List ℤ), ∃ s₂ ∈ ([-1, 1] : List ℤ), 0 < thabitWilliamsVal b n s₁ s₂ ∧
      ∃ l ∈ [Nat.log 10 (thabitWilliamsVal b n s₁ s₂).toNat + 1,
        Nat.log 10 (thabitWilliamsVal b n s₁ s₂).toNat + 2],
      ∃ d₁ ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ), ∃ d₂ m,
        (thabitWilliamsVal b n s₁ s₂).toNat < repdigitVal 10 d₁ l ∧
        parseDecimalRepdigit (repdigitVal 10 d₁ l - (thabitWilliamsVal b n s₁ s₂).toNat) =
          some (d₂, m) ∧ t = (s₁, s₂, d₁, d₂, l, m, n) := by
  unfold diffSolutionsAt at ht
  rw [List.mem_flatMap] at ht; rcases ht with ⟨s₁, hs₁, ht⟩
  rw [List.mem_flatMap] at ht; rcases ht with ⟨s₂, hs₂, ht⟩
  by_cases hval : thabitWilliamsVal b n s₁ s₂ ≤ 0
  · simp [hval] at ht
  · simp only [hval, ↓reduceIte] at ht
    rw [List.mem_flatMap] at ht; rcases ht with ⟨l, hl, ht⟩
    rw [List.mem_flatMap] at ht; rcases ht with ⟨d₁, hd₁, ht⟩
    rcases mem_diffStep_iff.mp ht with ⟨d₂, m, hr, hp, rfl⟩
    exact ⟨s₁, hs₁, s₂, hs₂, by omega, l, hl, d₁, hd₁, d₂, m, hr, hp, rfl⟩

/-- The list `diffSolutionsAt b n` has no duplicate entries. -/
theorem nodup_diffSolutionsAt (b n : ℕ) : (diffSolutionsAt b n).Nodup := by
  unfold diffSolutionsAt
  refine nodup_pair_flatMap _ (fun t ↦ t.1) (fun t ↦ t.2.1) (by decide) (by decide)
    (fun s₁ _ s₂ _ ↦ ?_) (fun s₁ _ s₂ _ t ht ↦ ?_)
  · by_cases hval : thabitWilliamsVal b n s₁ s₂ ≤ 0; · simp [hval]
    simp only [hval, ↓reduceIte]
    exact nodup_pair_flatMap _ (fun t ↦ t.2.2.2.2.1) (fun t ↦ t.2.2.1) (by simp) (by decide)
      (fun l _ d₁ _ ↦ nodup_diffStep n _ l d₁ s₁ s₂)
      (fun _ _ _ _ t ht ↦ by rcases mem_diffStep_iff.mp ht with ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩)
  · by_cases hval : thabitWilliamsVal b n s₁ s₂ ≤ 0; · simp [hval] at ht
    simp only [hval, ↓reduceIte] at ht
    rw [List.mem_flatMap] at ht; rcases ht with ⟨l, _, ht⟩
    rw [List.mem_flatMap] at ht; rcases ht with ⟨d₁, _, ht⟩
    rcases mem_diffStep_iff.mp ht with ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩

/-- Completeness and soundness of `diffSolutionsAt b n` for every base `b ≥ 2`. -/
theorem mem_diffSolutionsAt_iff {b n : ℕ} (hb : 2 ≤ b) {s₁ s₂ : ℤ} {d₁ d₂ l m n' : ℕ} :
    (s₁, s₂, d₁, d₂, l, m, n') ∈ diffSolutionsAt b n ↔
      n' = n ∧ 0 < thabitWilliamsVal b n' s₁ s₂ ∧
      IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n' := by
  constructor
  · intro hmem
    rcases mem_diffSolutionsAt_elim hmem with
      ⟨s₁', hs₁', s₂', hs₂', hval, l', hl', d₁', hd₁', d₂', m', hr₁, hp, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hn_eq⟩; subst n'
    rcases parseDecimalRepdigit_eq_some_iff.mp hp with ⟨hd₂, hd₂', hm, hrem⟩
    have hd₁ := mem_digits_one_to_nine.mp hd₁'
    have hl : 1 ≤ l := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'; omega
    refine ⟨rfl, hval, ?_⟩; rw [isDiffRepdigitSolution_iff]
    refine ⟨hb, by omega, isSign_iff.mpr (by simpa using hs₁'),
      isSign_iff.mpr (by simpa using hs₂'), hd₁.1, hd₁.2, hd₂, hd₂', hl, hm, ?_⟩
    have hN_cast : ((thabitWilliamsVal b n s₁ s₂).toNat : ℤ) = thabitWilliamsVal b n s₁ s₂ :=
      Int.toNat_of_nonneg (by omega)
    omega
  · rintro ⟨hn', hval_pos, hsol⟩; subst n'
    have hml := diff_m_le_l hsol
    rw [isDiffRepdigitSolution_iff] at hsol
    rcases hsol with ⟨_, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', hl, hm, heq⟩
    rw [isSign_iff] at hs₁ hs₂
    have hr2_pos := repdigitVal_pos (g := 10) (by omega) hd₂ hm
    set N := (thabitWilliamsVal b n s₁ s₂).toNat
    have hN_pos : 0 < N := by omega
    have hN_eq : N + repdigitVal 10 d₂ m = repdigitVal 10 d₁ l := by omega
    set D := Nat.log 10 N + 1
    have h10_lo : 10 ^ (D - 1) ≤ N := by simpa [D] using Nat.pow_log_le_self 10 (by omega : N ≠ 0)
    have h10_hi : N < 10 ^ D := Nat.lt_pow_succ_log_self (by omega : 1 < 10) N
    have hD_le_l : D ≤ l := by
      have : D - 1 < l := (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp <|
        h10_lo.trans_lt (lt_of_lt_of_le (by omega : N < repdigitVal 10 d₁ l)
          (repdigitVal_lt_pow (by omega) hd₁').le)
      omega
    have hl_le_D1 : l ≤ D + 1 := by
      rcases eq_or_lt_of_le hl with rfl | hl2; · omega
      have h9N_eq : 9 * (N : ℤ) = (d₁ : ℤ) * (10 ^ l - 1) - (d₂ : ℤ) * (10 ^ m - 1) := by
        have hr1 := intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10) d₁ l
        have hr2 := intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10) d₂ m
        have hN_int : (N : ℤ) + (repdigitVal 10 d₂ m : ℤ) = (repdigitVal 10 d₁ l : ℤ) := by
          exact_mod_cast hN_eq
        norm_num at hr1 hr2; linarith
      have h10l_split : (10 : ℤ) ^ l = 10 * 10 ^ (l - 1) := by simpa using ten_pow_split (b := 1) hl
      rcases eq_or_lt_of_le hml with hml_eq | hml_lt
      · rw [hml_eq] at h9N_eq
        have hpow_gt : (1 : ℤ) < (10 : ℤ) ^ l := by
          have := ten_pow_le hl; norm_num at this; linarith
        have hd_gt : (d₂ : ℤ) < (d₁ : ℤ) := by nlinarith only [h9N_eq, hN_pos, hpow_gt]
        have h10l1_pos : (1 : ℤ) ≤ (10 : ℤ) ^ (l - 1) := one_le_pow₀ (by omega)
        have hle_N : 10 ^ (l - 1) ≤ N := by
          exact_mod_cast (by nlinarith only [h9N_eq, hd_gt, h10l_split, h10l1_pos] :
            (10 : ℤ) ^ (l - 1) ≤ (N : ℤ))
        have : l - 1 < D := (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp
          (hle_N.trans_lt h10_hi)
        omega
      · have h10m : (10 : ℤ) ^ m ≤ (10 : ℤ) ^ (l - 1) := by
          simpa using ten_pow_le (by omega : m ≤ l - 1)
        have h10l1_split : (10 : ℤ) ^ (l - 1) = 10 * 10 ^ (l - 2) := by
          rw [← pow_succ']; congr 1; omega
        have hlt_N : 10 ^ (l - 2) < N := by
          have hd1z : (1 : ℤ) ≤ (d₁ : ℤ) := by exact_mod_cast hd₁
          have hd2z : (d₂ : ℤ) ≤ 9 := by exact_mod_cast hd₂'
          have h10m_ge : (1 : ℤ) ≤ (10 : ℤ) ^ m := one_le_pow₀ (by omega)
          have h10l2_ge : (1 : ℤ) ≤ (10 : ℤ) ^ (l - 2) := one_le_pow₀ (by omega)
          have : 9 * (10 : ℤ) ^ (l - 2) < 9 * (N : ℤ) := by
            nlinarith only [h9N_eq, h10m, h10l_split, h10l1_split, hd1z, hd2z, h10m_ge, h10l2_ge]
          exact_mod_cast (by linarith : (10 : ℤ) ^ (l - 2) < (N : ℤ))
        have : l - 2 < D := (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp (hlt_N.trans h10_hi)
        omega
    have hl_mem : l ∈ [D, D + 1] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hp : parseDecimalRepdigit (repdigitVal 10 d₁ l - N) = some (d₂, m) := by
      rw [parseDecimalRepdigit_eq_some_iff]; exact ⟨hd₂, hd₂', hm, by omega⟩
    unfold diffSolutionsAt
    rw [List.mem_flatMap]; refine ⟨s₁, by simpa using hs₁, ?_⟩
    rw [List.mem_flatMap]; refine ⟨s₂, by simpa using hs₂, ?_⟩
    simp only [show ¬ thabitWilliamsVal b n s₁ s₂ ≤ 0 by omega, ↓reduceIte]
    rw [List.mem_flatMap]; refine ⟨l, hl_mem, ?_⟩
    rw [List.mem_flatMap]; refine ⟨d₁, mem_digits_one_to_nine.mpr ⟨hd₁, hd₁'⟩, ?_⟩
    exact mem_diffStep_iff.mpr ⟨d₂, m, by omega, hp, rfl⟩

private lemma slice_flatMap_add {α : Type*} (f : ℕ → List α) (lo a c : ℕ) :
    ((List.range (a + c)).map (· + lo)).flatMap f =
      ((List.range a).map (· + lo)).flatMap f ++
      ((List.range c).map (· + (lo + a))).flatMap f := by
  rw [List.range_add, List.map_append, List.flatMap_append, List.map_map]
  congr 2; exact List.map_congr_left fun i _ ↦ by dsimp only [Function.comp_apply]; omega

private lemma nodup_posRange_of_proj {α : Type*} (f : ℕ → List α) (p : α → ℕ) (nMax : ℕ)
    (hf : ∀ n, (f n).Nodup) (hp : ∀ n t, t ∈ f n → p t = n) :
    (((List.range nMax).map (· + 1)).flatMap f).Nodup :=
  nodup_flatMap_of_proj p (List.nodup_range.map (fun _ _ h ↦ by omega))
    (fun n _ ↦ hf n) (fun n _ t ht ↦ hp n t ht)

private lemma mem_posRange_flatMap_iff {α : Type*} {f : ℕ → List α} {nMax : ℕ} {x : α} :
    x ∈ ((List.range nMax).map (· + 1)).flatMap f ↔ ∃ k, 1 ≤ k ∧ k ≤ nMax ∧ x ∈ f k := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, hmem⟩
    rw [List.mem_map] at hk; rcases hk with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    exact ⟨i + 1, by omega, by omega, hmem⟩
  · rintro ⟨k, hk1, hk2, hmem⟩
    exact ⟨k, List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), by omega⟩, hmem⟩

/-- Ordered (`l ≤ m`) decimal sum solutions in base `b` across exponents `n ∈ [lo, lo + count)`. -/
@[expose] def sumSolutionsSlice (b lo count : ℕ) : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  ((List.range count).map (· + lo)).flatMap (sumSolutionsAt b)

/-- Concatenation law splitting `sumSolutionsSlice b lo (a + c)` into two contiguous slices. -/
theorem sumSolutionsSlice_add (b lo a c : ℕ) :
    sumSolutionsSlice b lo (a + c) = sumSolutionsSlice b lo a ++ sumSolutionsSlice b (lo + a) c :=
  slice_flatMap_add (sumSolutionsAt b) lo a c

/-- Additive length formula for `sumSolutionsSlice b lo (a + c)`. -/
theorem sumSolutionsSlice_length_add (b lo a c : ℕ) :
    (sumSolutionsSlice b lo (a + c)).length =
      (sumSolutionsSlice b lo a).length + (sumSolutionsSlice b (lo + a) c).length := by
  rw [sumSolutionsSlice_add, List.length_append]

/-- All ordered (`l ≤ m`) decimal sum solutions in base `b` across exponents `1 ≤ n ≤ nMax`. -/
@[expose] def sumSolutionsPosRange (b nMax : ℕ) : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  sumSolutionsSlice b 1 nMax

/-- Definitional unfolding of `sumSolutionsPosRange b nMax` as `sumSolutionsSlice b 1 nMax`. -/
theorem sumSolutionsPosRange_def (b nMax : ℕ) :
    sumSolutionsPosRange b nMax = sumSolutionsSlice b 1 nMax := rfl

/-- The list `sumSolutionsPosRange b nMax` has no duplicate entries. -/
theorem nodup_sumSolutionsPosRange (b nMax : ℕ) : (sumSolutionsPosRange b nMax).Nodup :=
  nodup_posRange_of_proj (sumSolutionsAt b) (fun t ↦ t.2.2.2.2.2.2) nMax
    (nodup_sumSolutionsAt b) fun _ _ ht ↦ by
      rcases mem_sumSolutionsAt_elim ht with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩; rfl

/-- Completeness and soundness of `sumSolutionsPosRange b nMax` for every base `b ≥ 2`. -/
theorem mem_sumSolutionsPosRange_iff {b nMax : ℕ} (hb : 2 ≤ b) {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    (s₁, s₂, d₁, d₂, l, m, n) ∈ sumSolutionsPosRange b nMax ↔
      1 ≤ n ∧ n ≤ nMax ∧ l ≤ m ∧ IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n := by
  unfold sumSolutionsPosRange sumSolutionsSlice; rw [mem_posRange_flatMap_iff]
  constructor
  · rintro ⟨k, hk1, hk2, hmem⟩
    rcases (mem_sumSolutionsAt_iff hb).mp hmem with ⟨rfl, hlm, hsol⟩; exact ⟨hk1, hk2, hlm, hsol⟩
  · rintro ⟨hn1, hn2, hlm, hsol⟩
    exact ⟨n, hn1, hn2, (mem_sumSolutionsAt_iff hb).mpr ⟨rfl, hlm, hsol⟩⟩

/-- Positive-value decimal difference solutions in base `b` across `n ∈ [lo, lo + count)`. -/
@[expose] def diffSolutionsSlice (b lo count : ℕ) : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  ((List.range count).map (· + lo)).flatMap (diffSolutionsAt b)

/-- Concatenation law splitting `diffSolutionsSlice b lo (a + c)` into two contiguous slices. -/
theorem diffSolutionsSlice_add (b lo a c : ℕ) :
    diffSolutionsSlice b lo (a + c) =
      diffSolutionsSlice b lo a ++ diffSolutionsSlice b (lo + a) c :=
  slice_flatMap_add (diffSolutionsAt b) lo a c

/-- Additive length formula for `diffSolutionsSlice b lo (a + c)`. -/
theorem diffSolutionsSlice_length_add (b lo a c : ℕ) :
    (diffSolutionsSlice b lo (a + c)).length =
      (diffSolutionsSlice b lo a).length + (diffSolutionsSlice b (lo + a) c).length := by
  rw [diffSolutionsSlice_add, List.length_append]

/-- All decimal difference solutions in base `b` across exponents `1 ≤ n ≤ nMax`. -/
@[expose] def diffSolutionsPosRange (b nMax : ℕ) : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  diffSolutionsSlice b 1 nMax

/-- Definitional unfolding of `diffSolutionsPosRange b nMax` as `diffSolutionsSlice b 1 nMax`. -/
theorem diffSolutionsPosRange_def (b nMax : ℕ) :
    diffSolutionsPosRange b nMax = diffSolutionsSlice b 1 nMax := rfl

/-- The list `diffSolutionsPosRange b nMax` has no duplicate entries. -/
theorem nodup_diffSolutionsPosRange (b nMax : ℕ) : (diffSolutionsPosRange b nMax).Nodup :=
  nodup_posRange_of_proj (diffSolutionsAt b) (fun t ↦ t.2.2.2.2.2.2) nMax
    (nodup_diffSolutionsAt b) fun _ _ ht ↦ by
      rcases mem_diffSolutionsAt_elim ht with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩; rfl

/-- Completeness and soundness of `diffSolutionsPosRange b nMax` for every base `b ≥ 2`. -/
theorem mem_diffSolutionsPosRange_iff {b nMax : ℕ} (hb : 2 ≤ b) {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    (s₁, s₂, d₁, d₂, l, m, n) ∈ diffSolutionsPosRange b nMax ↔
      1 ≤ n ∧ n ≤ nMax ∧ IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n := by
  unfold diffSolutionsPosRange diffSolutionsSlice; rw [mem_posRange_flatMap_iff]
  constructor
  · rintro ⟨k, hk1, hk2, hmem⟩
    rcases (mem_diffSolutionsAt_iff hb).mp hmem with ⟨rfl, _, hsol⟩; exact ⟨hk1, hk2, hsol⟩
  · rintro ⟨hn1, hn2, hsol⟩
    have hpos : 0 < thabitWilliamsVal b n s₁ s₂ := by
      have hsol' := hsol; rw [isDiffRepdigitSolution_iff] at hsol'
      rw [thabitWilliamsVal_pos_iff hb hsol'.2.2.1 hsol'.2.2.2.1]; omega
    exact ⟨n, hn1, hn2, (mem_diffSolutionsAt_iff hb).mpr ⟨rfl, hpos, hsol⟩⟩

/-! ### Canonical positive-exponent solution sets and generic count bridges -/

/-- Set of all ordered (`l ≤ m`) decimal sum-of-two-repdigits solutions in base `b` with `n ≥ 1`. -/
def decimalSumPosSet (b : ℕ) : Set (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {t | 1 ≤ t.2.2.2.2.2.2 ∧ t.2.2.2.2.1 ≤ t.2.2.2.2.2.1 ∧
    IsSumRepdigitSolution b 10 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2}

@[grind =] theorem mem_decimalSumPosSet_iff {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    (s₁, s₂, d₁, d₂, l, m, n) ∈ decimalSumPosSet b ↔
      1 ≤ n ∧ l ≤ m ∧ IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n := Iff.rfl

/-- Set of all ordered (`l ≤ m`) decimal sum solutions in base `b` with `n ≥ 1` outside the
ordered parametric infinite families. -/
def decimalSumPosNonExSet (b : ℕ) : Set (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {t | 1 ≤ t.2.2.2.2.2.2 ∧ t.2.2.2.2.1 ≤ t.2.2.2.2.2.1 ∧
    IsSumRepdigitSolution b 10 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      t.2.2.2.2.2.2 ∧
    ¬ IsProp12OrderedException b 10 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      t.2.2.2.2.2.2}

@[grind =] theorem mem_decimalSumPosNonExSet_iff {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    (s₁, s₂, d₁, d₂, l, m, n) ∈ decimalSumPosNonExSet b ↔
      1 ≤ n ∧ l ≤ m ∧ IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n ∧
      ¬ IsProp12OrderedException b 10 s₁ s₂ d₁ d₂ l m n := Iff.rfl

/-- Set of all decimal difference-of-two-repdigits solutions in base `b` with `n ≥ 1`. -/
def decimalDiffPosSet (b : ℕ) : Set (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {t | 1 ≤ t.2.2.2.2.2.2 ∧
    IsDiffRepdigitSolution b 10 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2}

@[grind =] theorem mem_decimalDiffPosSet_iff {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    (s₁, s₂, d₁, d₂, l, m, n) ∈ decimalDiffPosSet b ↔
      1 ≤ n ∧ IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n := Iff.rfl

/-- For `g = 10` and any base `b ≠ 10`, no tuple belongs to `IsProp12OrderedException b 10`. -/
theorem not_isProp12OrderedException_ten_of_ne {b : ℕ} (hb : b ≠ 10) {s₁ s₂ : ℤ}
    {d₁ d₂ l m n : ℕ} : ¬ IsProp12OrderedException b 10 s₁ s₂ d₁ d₂ l m n := by
  rw [isProp12OrderedException_iff]
  have h10_ne_pow : ∀ k, 10 ≠ 2 ^ k := fun k hk ↦ by
    have h52 : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (n := k) (by decide) ⟨2, by omega⟩
    norm_num at h52
  rintro (⟨_, _, _, k, _, hk, _⟩ | ⟨_, _, _, k, _, hk, _⟩ | ⟨_, rfl, _⟩)
  · exact h10_ne_pow k hk
  · exact h10_ne_pow k hk
  · exact hb rfl

/-- For every base `b ≠ 10`, `decimalSumPosNonExSet b` coincides with `decimalSumPosSet b`. -/
theorem decimalSumPosNonExSet_eq_decimalSumPosSet_of_ne {b : ℕ} (hb : b ≠ 10) :
    decimalSumPosNonExSet b = decimalSumPosSet b := by
  ext ⟨s₁, s₂, d₁, d₂, l, m, n⟩
  simp [mem_decimalSumPosNonExSet_iff, mem_decimalSumPosSet_iff,
    not_isProp12OrderedException_ten_of_ne hb]

private lemma finite_and_ncard_of_eq_nodup_list {α : Type*} {S : Set α}
    {L : List α} (hL : L.Nodup) (hS : S = {x | x ∈ L}) : S.Finite ∧ S.ncard = L.length := by
  classical
  have hcoe : S = (L.toFinset : Set α) := by rw [hS]; ext x; simp
  rw [hcoe]
  exact ⟨L.toFinset.finite_toSet, by rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hL]⟩

/-- Given a universal bound `n ≤ nMax` for base-`b` decimal sum solutions with `n ≥ 1`,
`decimalSumPosSet b` coincides with the elements of `sumSolutionsPosRange b nMax`. -/
theorem decimalSumPosSet_eq_setOf_mem_sumSolutionsPosRange {b nMax : ℕ} (hb : 2 ≤ b)
    (hbound : ∀ s₁ s₂ d₁ d₂ l m n, 1 ≤ n → l ≤ m →
      IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n → n ≤ nMax) :
    decimalSumPosSet b = {t | t ∈ sumSolutionsPosRange b nMax} := by
  ext ⟨s₁, s₂, d₁, d₂, l, m, n⟩
  simp only [mem_decimalSumPosSet_iff, Set.mem_ofPred_eq, mem_sumSolutionsPosRange_iff hb]
  exact ⟨fun ⟨hn, hlm, hsol⟩ ↦ ⟨hn, hbound s₁ s₂ d₁ d₂ l m n hn hlm hsol, hlm, hsol⟩,
    fun ⟨hn, _, hlm, hsol⟩ ↦ ⟨hn, hlm, hsol⟩⟩

/-- Generic finiteness and `ncard` bridge for `decimalSumPosSet b` from an exponent bound. -/
theorem finite_and_ncard_decimalSumPosSet_of_bound {b nMax : ℕ} (hb : 2 ≤ b)
    (hbound : ∀ s₁ s₂ d₁ d₂ l m n, 1 ≤ n → l ≤ m →
      IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n → n ≤ nMax) :
    (decimalSumPosSet b).Finite ∧ (decimalSumPosSet b).ncard =
      (sumSolutionsPosRange b nMax).length :=
  finite_and_ncard_of_eq_nodup_list (nodup_sumSolutionsPosRange b nMax)
    (decimalSumPosSet_eq_setOf_mem_sumSolutionsPosRange hb hbound)

/-- Given a universal bound `n ≤ nMax` for base-`b` decimal difference solutions with `n ≥ 1`,
`decimalDiffPosSet b` coincides with the elements of `diffSolutionsPosRange b nMax`. -/
theorem decimalDiffPosSet_eq_setOf_mem_diffSolutionsPosRange {b nMax : ℕ} (hb : 2 ≤ b)
    (hbound : ∀ s₁ s₂ d₁ d₂ l m n, 1 ≤ n →
      IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n → n ≤ nMax) :
    decimalDiffPosSet b = {t | t ∈ diffSolutionsPosRange b nMax} := by
  ext ⟨s₁, s₂, d₁, d₂, l, m, n⟩
  simp only [mem_decimalDiffPosSet_iff, Set.mem_ofPred_eq, mem_diffSolutionsPosRange_iff hb]
  exact ⟨fun ⟨hn, hsol⟩ ↦ ⟨hn, hbound s₁ s₂ d₁ d₂ l m n hn hsol, hsol⟩,
    fun ⟨hn, _, hsol⟩ ↦ ⟨hn, hsol⟩⟩

/-- Generic finiteness and `ncard` bridge for `decimalDiffPosSet b` from an exponent bound. -/
theorem finite_and_ncard_decimalDiffPosSet_of_bound {b nMax : ℕ} (hb : 2 ≤ b)
    (hbound : ∀ s₁ s₂ d₁ d₂ l m n, 1 ≤ n →
      IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n → n ≤ nMax) :
    (decimalDiffPosSet b).Finite ∧ (decimalDiffPosSet b).ncard =
      (diffSolutionsPosRange b nMax).length :=
  finite_and_ncard_of_eq_nodup_list (nodup_diffSolutionsPosRange b nMax)
    (decimalDiffPosSet_eq_setOf_mem_diffSolutionsPosRange hb hbound)

/-! ### Exact positive-exponent solution counts for `b ∈ {2, 4, 5, 6, 8, 10, 12}` -/

private lemma sum_count_of_bound {b nMax k : ℕ} (hb : 2 ≤ b)
    (hbound : ∀ {s₁ s₂ d₁ d₂ l m n}, IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n → n ≤ nMax)
    (hlen : (sumSolutionsPosRange b nMax).length = k) :
    (decimalSumPosSet b).Finite ∧ (decimalSumPosSet b).ncard = k :=
  have h := finite_and_ncard_decimalSumPosSet_of_bound hb (fun _ _ _ _ _ _ _ _ _ hs ↦ hbound hs)
  ⟨h.1, h.2.trans hlen⟩

private lemma diff_count_of_bound {b nMax k : ℕ} (hb : 2 ≤ b)
    (hbound : ∀ {s₁ s₂ d₁ d₂ l m n}, IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n → n ≤ nMax)
    (hlen : (diffSolutionsPosRange b nMax).length = k) :
    (decimalDiffPosSet b).Finite ∧ (decimalDiffPosSet b).ncard = k :=
  have h := finite_and_ncard_decimalDiffPosSet_of_bound hb (fun _ _ _ _ _ _ _ _ hs ↦ hbound hs)
  ⟨h.1, h.2.trans hlen⟩

private lemma sum_count_of_two_slices {b a c k : ℕ} (hb : 2 ≤ b)
    (hbound : ∀ {s₁ s₂ d₁ d₂ l m n}, IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n → n ≤ a + c)
    (h1 : (sumSolutionsSlice b 1 a).length = k) (h2 : (sumSolutionsSlice b (1 + a) c).length = 0) :
    (decimalSumPosSet b).Finite ∧ (decimalSumPosSet b).ncard = k :=
  sum_count_of_bound hb hbound
    (by rw [sumSolutionsPosRange_def, sumSolutionsSlice_length_add]; omega)

private lemma diff_count_of_two_slices {b a c k : ℕ} (hb : 2 ≤ b)
    (hbound : ∀ {s₁ s₂ d₁ d₂ l m n}, IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n → n ≤ a + c)
    (h1 : (diffSolutionsSlice b 1 a).length = k)
    (h2 : (diffSolutionsSlice b (1 + a) c).length = 0) :
    (decimalDiffPosSet b).Finite ∧ (decimalDiffPosSet b).ncard = k :=
  diff_count_of_bound hb hbound
    (by rw [diffSolutionsPosRange_def, diffSolutionsSlice_length_add]; omega)

/-- There are `66` ordered (`l ≤ m`) decimal sum solutions in base `b = 2` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalSumPosSet_two :
    (decimalSumPosSet 2).Finite ∧ (decimalSumPosSet 2).ncard = 66 :=
  sum_count_of_bound (by omega) decimal_sum_b2_n_le <| by
    have h1 : (sumSolutionsSlice 2 1 15).length = 66 := by decide
    have h2 : (sumSolutionsSlice 2 16 15).length = 0 := by decide
    have h3 : (sumSolutionsSlice 2 31 15).length = 0 := by decide
    have h4 : (sumSolutionsSlice 2 46 8).length = 0 := by decide
    rw [sumSolutionsPosRange_def, show (53 : ℕ) = 15 + (15 + (15 + 8)) from rfl,
      sumSolutionsSlice_length_add, sumSolutionsSlice_length_add, sumSolutionsSlice_length_add]
    simp only [Nat.reduceAdd]; omega

/-- There are `21` ordered (`l ≤ m`) decimal sum solutions in base `b = 4` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalSumPosSet_four :
    (decimalSumPosSet 4).Finite ∧ (decimalSumPosSet 4).ncard = 21 :=
  sum_count_of_two_slices (a := 15) (c := 10) (by omega) decimal_sum_b4_n_le (by decide) (by decide)

/-- There are `13` ordered (`l ≤ m`) decimal sum solutions in base `b = 5` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalSumPosSet_five :
    (decimalSumPosSet 5).Finite ∧ (decimalSumPosSet 5).ncard = 13 :=
  sum_count_of_bound (by omega) decimal_sum_b5_n_le (by decide)

/-- There are `3` ordered (`l ≤ m`) decimal sum solutions in base `b = 6` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalSumPosSet_six :
    (decimalSumPosSet 6).Finite ∧ (decimalSumPosSet 6).ncard = 3 :=
  sum_count_of_two_slices (a := 10) (c := 9) (by omega) decimal_sum_b6_n_le (by decide) (by decide)

/-- There are `10` ordered (`l ≤ m`) decimal sum solutions in base `b = 8` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalSumPosSet_eight :
    (decimalSumPosSet 8).Finite ∧ (decimalSumPosSet 8).ncard = 10 :=
  sum_count_of_two_slices (a := 8) (c := 8) (by omega) decimal_sum_b8_n_le (by decide) (by decide)

/-- Exact description of `decimalSumPosNonExSet 10`: the unique non-exceptional ordered decimal
sum-of-two-repdigits solution in base `b = 10` with `n ≥ 1` is `(-1, 1, 3, 8, 1, 2, 1)`. -/
theorem decimalSumPosNonExSet_ten :
    decimalSumPosNonExSet 10 = {(-1, 1, 3, 8, 1, 2, 1)} := by
  have hlist : sumSolutionsPosRange 10 1 = [(-1, -1, 1, 8, 1, 2, 1), (-1, 1, 3, 8, 1, 2, 1)] := rfl
  ext ⟨s₁, s₂, d₁, d₂, l, m, n⟩
  simp only [mem_decimalSumPosNonExSet_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hn, hlm, hsol, hnotex⟩
    have hmem : (s₁, s₂, d₁, d₂, l, m, n) ∈ sumSolutionsPosRange 10 1 :=
      (mem_sumSolutionsPosRange_iff (by omega)).mpr
        ⟨hn, decimal_sum_b10_n_le_one hlm hsol hnotex, hlm, hsol⟩
    rw [hlist] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | hgood
    · exfalso; apply hnotex; rw [isProp12OrderedException_iff]; right; right
      exact ⟨by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact hgood
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hmem : ((-1 : ℤ), (1 : ℤ), 3, 8, 1, 2, 1) ∈ sumSolutionsPosRange 10 1 := by
      rw [hlist]; simp
    have hspec := (mem_sumSolutionsPosRange_iff (by omega)).mp hmem
    refine ⟨hspec.1, hspec.2.2.1, hspec.2.2.2, ?_⟩
    rw [isProp12OrderedException_iff]
    rintro (⟨h2, _⟩ | ⟨h2, _⟩ | ⟨_, _, _, hs2, _⟩) <;> omega

/-- Uniqueness of the non-exceptional ordered decimal sum solution in base `b = 10` with `n ≥ 1`. -/
theorem decimal_sum_b10_pos_unique {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} (hn : 1 ≤ n) (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution 10 10 s₁ s₂ d₁ d₂ l m n)
    (hnotex : ¬ IsProp12OrderedException 10 10 s₁ s₂ d₁ d₂ l m n) :
    s₁ = -1 ∧ s₂ = 1 ∧ d₁ = 3 ∧ d₂ = 8 ∧ l = 1 ∧ m = 2 ∧ n = 1 := by
  have hmem : (s₁, s₂, d₁, d₂, l, m, n) ∈ decimalSumPosNonExSet 10 := ⟨hn, hlm, hsol, hnotex⟩
  rw [decimalSumPosNonExSet_ten] at hmem
  simpa only [Set.mem_singleton_iff, Prod.mk.injEq] using hmem

/-- There is `1` non-exceptional ordered (`l ≤ m`) decimal sum solution in base `b = 10` with
`n ≥ 1`. -/
theorem finite_and_ncard_decimalSumPosNonExSet_ten :
    (decimalSumPosNonExSet 10).Finite ∧ (decimalSumPosNonExSet 10).ncard = 1 := by
  rw [decimalSumPosNonExSet_ten]; exact ⟨Set.finite_singleton _, Set.ncard_singleton _⟩

/-- There are `2` ordered (`l ≤ m`) decimal sum solutions in base `b = 12` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalSumPosSet_twelve :
    (decimalSumPosSet 12).Finite ∧ (decimalSumPosSet 12).ncard = 2 :=
  sum_count_of_two_slices (a := 8) (c := 8) (by omega) decimal_sum_b12_n_le (by decide) (by decide)

/-- There are `68` decimal difference solutions in base `b = 2` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalDiffPosSet_two :
    (decimalDiffPosSet 2).Finite ∧ (decimalDiffPosSet 2).ncard = 68 :=
  diff_count_of_bound (by omega) decimal_diff_b2_n_le <| by
    have h1 : (diffSolutionsSlice 2 1 15).length = 68 := by decide
    have h2 : (diffSolutionsSlice 2 16 15).length = 0 := by decide
    have h3 : (diffSolutionsSlice 2 31 15).length = 0 := by decide
    have h4 : (diffSolutionsSlice 2 46 8).length = 0 := by decide
    rw [diffSolutionsPosRange_def, show (53 : ℕ) = 15 + (15 + (15 + 8)) from rfl,
      diffSolutionsSlice_length_add, diffSolutionsSlice_length_add, diffSolutionsSlice_length_add]
    simp only [Nat.reduceAdd]; omega

/-- There are `16` decimal difference solutions in base `b = 4` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalDiffPosSet_four :
    (decimalDiffPosSet 4).Finite ∧ (decimalDiffPosSet 4).ncard = 16 :=
  diff_count_of_two_slices (a := 15) (c := 10) (by omega) decimal_diff_b4_n_le (by decide)
    (by decide)

/-- There are `4` decimal difference solutions in base `b = 5` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalDiffPosSet_five :
    (decimalDiffPosSet 5).Finite ∧ (decimalDiffPosSet 5).ncard = 4 :=
  diff_count_of_bound (by omega) decimal_diff_b5_n_le (by decide)

/-- There are `4` decimal difference solutions in base `b = 6` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalDiffPosSet_six :
    (decimalDiffPosSet 6).Finite ∧ (decimalDiffPosSet 6).ncard = 4 :=
  diff_count_of_two_slices (a := 10) (c := 9) (by omega) decimal_diff_b6_n_le (by decide)
    (by decide)

/-- There are `7` decimal difference solutions in base `b = 8` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalDiffPosSet_eight :
    (decimalDiffPosSet 8).Finite ∧ (decimalDiffPosSet 8).ncard = 7 :=
  diff_count_of_two_slices (a := 8) (c := 8) (by omega) decimal_diff_b8_n_le (by decide) (by decide)

/-- There are `11` decimal difference solutions in base `b = 10` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalDiffPosSet_ten :
    (decimalDiffPosSet 10).Finite ∧ (decimalDiffPosSet 10).ncard = 11 :=
  diff_count_of_bound (by omega) decimal_diff_b10_n_le_one (by decide)

/-- There are no decimal difference solutions in base `b = 12` with `n ≥ 1`. -/
theorem decimalDiffPosSet_twelve : decimalDiffPosSet 12 = ∅ := by
  have hset := decimalDiffPosSet_eq_setOf_mem_diffSolutionsPosRange (b := 12) (nMax := 16)
    (by omega) (fun _ _ _ _ _ _ _ _ hsol ↦ decimal_diff_b12_n_le hsol)
  have hlen : (diffSolutionsPosRange 12 16).length = 0 := by
    have h1 : (diffSolutionsSlice 12 1 8).length = 0 := by decide
    have h2 : (diffSolutionsSlice 12 9 8).length = 0 := by decide
    rw [diffSolutionsPosRange_def, show (16 : ℕ) = 8 + 8 from rfl, diffSolutionsSlice_length_add]
    simp only [Nat.reduceAdd]; omega
  rw [hset, List.length_eq_zero_iff.mp hlen]; ext x; simp

/-- There are `0` decimal difference solutions in base `b = 12` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalDiffPosSet_twelve :
    (decimalDiffPosSet 12).Finite ∧ (decimalDiffPosSet 12).ncard = 0 := by
  rw [decimalDiffPosSet_twelve]; exact ⟨Set.finite_empty, Set.ncard_empty _⟩

/-! ### Concrete base-`2` decimal representations -/

private lemma isSumRepdigitSolution_two_ten_of_eq {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hs₁ : s₁ = -1 ∨ s₁ = 1) (hs₂ : s₂ = -1 ∨ s₂ = 1) (hd₁ : 1 ≤ d₁ ∧ d₁ ≤ 9)
    (hd₂ : 1 ≤ d₂ ∧ d₂ ≤ 9) (hlm : 1 ≤ l ∧ 1 ≤ m)
    (heq : ((2 : ℤ) + s₁) * 2 ^ n + s₂ =
      ((d₁ * (10 ^ l - 1) / 9 : ℕ) : ℤ) + ((d₂ * (10 ^ m - 1) / 9 : ℕ) : ℤ)) :
    IsSumRepdigitSolution 2 10 s₁ s₂ d₁ d₂ l m n := by
  rw [isSumRepdigitSolution_iff, thabitWilliamsVal_def,
    repdigitVal_eq_mul_pow_sub_one_div (by omega : 2 ≤ 10),
    repdigitVal_eq_mul_pow_sub_one_div (by omega : 2 ≤ 10)]
  exact ⟨by omega, by omega, isSign_iff.mpr hs₁, isSign_iff.mpr hs₂, hd₁.1, hd₁.2, hd₂.1, hd₂.2,
    hlm.1, hlm.2, by simpa using heq⟩

private lemma isDiffRepdigitSolution_two_ten_of_eq {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hs₁ : s₁ = -1 ∨ s₁ = 1) (hs₂ : s₂ = -1 ∨ s₂ = 1) (hd₁ : 1 ≤ d₁ ∧ d₁ ≤ 9)
    (hd₂ : 1 ≤ d₂ ∧ d₂ ≤ 9) (hlm : 1 ≤ l ∧ 1 ≤ m)
    (heq : ((2 : ℤ) + s₁) * 2 ^ n + s₂ =
      ((d₁ * (10 ^ l - 1) / 9 : ℕ) : ℤ) - ((d₂ * (10 ^ m - 1) / 9 : ℕ) : ℤ)) :
    IsDiffRepdigitSolution 2 10 s₁ s₂ d₁ d₂ l m n := by
  rw [isDiffRepdigitSolution_iff, thabitWilliamsVal_def,
    repdigitVal_eq_mul_pow_sub_one_div (by omega : 2 ≤ 10),
    repdigitVal_eq_mul_pow_sub_one_div (by omega : 2 ≤ 10)]
  exact ⟨by omega, by omega, isSign_iff.mpr hs₁, isSign_iff.mpr hs₂, hd₁.1, hd₁.2, hd₂.1, hd₂.2,
    hlm.1, hlm.2, by simpa using heq⟩

/-- Concrete sum representation `(2 - 1) * 2 ^ 8 - 1 = 33 + 222`. -/
theorem isSumRepdigitSolution_thm35_ex1 : IsSumRepdigitSolution 2 10 (-1) (-1) 3 2 2 3 8 :=
  isSumRepdigitSolution_two_ten_of_eq (Or.inl rfl) (Or.inl rfl) (by omega) (by omega) (by omega)
    (by norm_num)

/-- Concrete sum representation `(2 - 1) * 2 ^ 4 + 1 = 9 + 8`. -/
theorem isSumRepdigitSolution_thm35_ex2 : IsSumRepdigitSolution 2 10 (-1) 1 9 8 1 1 4 :=
  isSumRepdigitSolution_two_ten_of_eq (Or.inl rfl) (Or.inr rfl) (by omega) (by omega) (by omega)
    (by norm_num)

/-- Concrete sum representation `(2 + 1) * 2 ^ 5 + 1 = 9 + 88`. -/
theorem isSumRepdigitSolution_thm35_ex3 : IsSumRepdigitSolution 2 10 1 1 9 8 1 2 5 :=
  isSumRepdigitSolution_two_ten_of_eq (Or.inr rfl) (Or.inr rfl) (by omega) (by omega) (by omega)
    (by norm_num)

/-- Concrete sum representation `(2 + 1) * 2 ^ 3 - 1 = 1 + 22`. -/
theorem isSumRepdigitSolution_thm35_ex4 : IsSumRepdigitSolution 2 10 1 (-1) 1 2 1 2 3 :=
  isSumRepdigitSolution_two_ten_of_eq (Or.inr rfl) (Or.inl rfl) (by omega) (by omega) (by omega)
    (by norm_num)

/-- Concrete difference representation `(2 - 1) * 2 ^ 9 - 1 = 555 - 44`. -/
theorem isDiffRepdigitSolution_thm46_ex1 : IsDiffRepdigitSolution 2 10 (-1) (-1) 5 4 3 2 9 :=
  isDiffRepdigitSolution_two_ten_of_eq (Or.inl rfl) (Or.inl rfl) (by omega) (by omega) (by omega)
    (by norm_num)

/-- Concrete difference representation `(2 - 1) * 2 ^ 6 + 1 = 66 - 1`. -/
theorem isDiffRepdigitSolution_thm46_ex2 : IsDiffRepdigitSolution 2 10 (-1) 1 6 1 2 1 6 :=
  isDiffRepdigitSolution_two_ten_of_eq (Or.inl rfl) (Or.inr rfl) (by omega) (by omega) (by omega)
    (by norm_num)

/-- Concrete difference representation `(2 + 1) * 2 ^ 8 + 1 = 777 - 8`. -/
theorem isDiffRepdigitSolution_thm46_ex3 : IsDiffRepdigitSolution 2 10 1 1 7 8 3 1 8 :=
  isDiffRepdigitSolution_two_ten_of_eq (Or.inr rfl) (Or.inr rfl) (by omega) (by omega) (by omega)
    (by norm_num)

/-- Concrete difference representation `(2 + 1) * 2 ^ 2 - 1 = 77 - 66`. -/
theorem isDiffRepdigitSolution_thm46_ex4 : IsDiffRepdigitSolution 2 10 1 (-1) 7 6 2 2 2 :=
  isDiffRepdigitSolution_two_ten_of_eq (Or.inr rfl) (Or.inl rfl) (by omega) (by omega) (by omega)
    (by norm_num)

end Papers.arxiv_2507_12906

end
