module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Vanessa Jelmyer, "The
   Two-Step Property and the Mathematics of Musical Scale Size", arXiv:2512.09956 (v2),
   https://arxiv.org/abs/2512.09956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sort
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pythagorean Scales and the $k$-Step Property

This module formalizes the foundational definitions and structural properties of Pythagorean
musical scales and their successive step ratios from Sections 1 and 2.2 of Clader and Jelmyer
(`arXiv:2512.09956v2`).

## Main declarations

- `Papers.arxiv_2512_09956.irrational_logb_two_three`: irrationality of $\log_2(3)$.
- `Papers.arxiv_2512_09956.pythagoreanNote`: the rational pitch ratio $3^b / 2^a$.
- `Papers.arxiv_2512_09956.pythagoreanExponent`: the unique octave-normalizing exponent
  $\lfloor b \log_2(3) \rfloor$ for $b \ge 1$.
- `Papers.arxiv_2512_09956.pythagoreanScaleFinset`: the finite set $P_n$ of pitch ratios
  $3^b / 2^a \in [1, 2]$ with $0 \le b < n$.
- `Papers.arxiv_2512_09956.pythagoreanScale`: the elements of $P_n$ arranged in strictly
  increasing numerical order.
- `Papers.arxiv_2512_09956.stepRatios`, `Papers.arxiv_2512_09956.stepCount`: the list of
  consecutive ratios $s_{m+1} / s_m$ and the count of distinct step ratios.
- `Papers.arxiv_2512_09956.HasKStepProperty`, `Papers.arxiv_2512_09956.HasTwoStepProperty`:
  the $k$-step and $2$-step properties for $P_n$.

## Source correspondence

- `2StepProperty.tex` (Section 1 & Section 2.2, lines 53–63,
  214–236): definitions of $P_n$, sorted Pythagorean scales, and the $k$-step / $2$-step
  properties, together with the unique-exponent observation for $0 < b < n$.

## Formalization notes

- `2StepProperty.tex` (Section 1, line 60; Section 2.2, line 236) states that no Pythagorean
  scale has the $1$-step property; at $n = 1$, $P_1 = \{1, 2\}$ satisfies `HasKStepProperty 1 1`
  (`hasOneStepProperty_one`), while for all $n \ge 2$ the $1$-step property fails
  (`not_hasOneStepProperty_of_two_le`).
-/

@[expose] public section

namespace Papers.arxiv_2512_09956

/-! ### Irrationality of $\log_2(3)$ -/

private lemma not_two_zpow_eq_three_zpow {p q : ℤ} (hq : q ≠ 0)
    (hpow : (2 : ℝ) ^ p = (3 : ℝ) ^ q) : False := by
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · have hq_nat : 1 ≤ (-q).toNat := by omega
    have hq_eq : ((-q).toNat : ℤ) = -q := Int.toNat_of_nonneg (by omega)
    have h3 : (3 : ℝ) ^ q = ((3 : ℝ) ^ (-q).toNat)⁻¹ := by
      rw [← zpow_natCast, hq_eq, zpow_neg, inv_inv]
    rcases le_total p 0 with hp_le | hp_gt
    · have hp_eq : ((-p).toNat : ℤ) = -p := Int.toNat_of_nonneg (by omega)
      have h2 : (2 : ℝ) ^ p = ((2 : ℝ) ^ (-p).toNat)⁻¹ := by
        rw [← zpow_natCast, hp_eq, zpow_neg, inv_inv]
      rw [h2, h3, inv_inj] at hpow
      have hnat : (2 : ℕ) ^ (-p).toNat = (3 : ℕ) ^ (-q).toNat := by exact_mod_cast hpow
      rcases Nat.eq_zero_or_pos (-p).toNat with hp0 | hp1
      · rw [hp0, pow_zero] at hnat
        have : 3 ≤ (3 : ℕ) ^ (-q).toNat := le_self_pow₀ (by norm_num) (by omega)
        omega
      · have hdvd2 : 2 ∣ (3 : ℕ) ^ (-q).toNat := hnat ▸ dvd_pow_self 2 (by omega)
        exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd2)) (Odd.pow (by decide))
    · rcases eq_or_lt_of_le hp_gt with rfl | hp_pos
      · rw [zpow_zero] at hpow
        have hlt1 : (3 : ℝ) ^ q < 1 := zpow_lt_one_of_neg₀ (by norm_num) hq_neg
        linarith
      · have hgt1 : (1 : ℝ) < (2 : ℝ) ^ p := one_lt_zpow₀ (by norm_num) hp_pos
        have hlt1 : (3 : ℝ) ^ q < 1 := zpow_lt_one_of_neg₀ (by norm_num) hq_neg
        linarith
  · exact hq rfl
  · rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
    · have hlt1 : (2 : ℝ) ^ p < 1 := zpow_lt_one_of_neg₀ (by norm_num) hp_neg
      have hgt1 : (1 : ℝ) < (3 : ℝ) ^ q := one_lt_zpow₀ (by norm_num) hq_pos
      linarith
    · rw [zpow_zero] at hpow
      have hgt1 : (1 : ℝ) < (3 : ℝ) ^ q := one_lt_zpow₀ (by norm_num) hq_pos
      linarith
    · have hp_eq : ((p.toNat : ℕ) : ℤ) = p := Int.toNat_of_nonneg hp_pos.le
      have hq_eq : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq_pos.le
      rw [← hp_eq, ← hq_eq, zpow_natCast, zpow_natCast] at hpow
      have hnat : (2 : ℕ) ^ p.toNat = (3 : ℕ) ^ q.toNat := by exact_mod_cast hpow
      have hdvd2 : 2 ∣ (3 : ℕ) ^ q.toNat := hnat ▸ dvd_pow_self 2 (by omega)
      exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd2)) (Odd.pow (by decide))

/-- $\log_2(3)$ is irrational: no rational $p / q$ satisfies $2^{p/q} = 3$. -/
theorem irrational_logb_two_three : Irrational (Real.logb 2 3) := by
  rw [irrational_iff_ne_rational]
  intro p q hq hlog
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hpow : (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) = 3 := by
    rw [← hlog, Real.rpow_logb h2pos (by norm_num) (by norm_num)]
  have hqne : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hpow_q : ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ (q : ℝ) = (3 : ℝ) ^ (q : ℝ) :=
    congrArg (fun x : ℝ ↦ x ^ (q : ℝ)) hpow
  rw [← Real.rpow_mul h2pos.le, div_mul_cancel₀ _ hqne, Real.rpow_intCast,
    Real.rpow_intCast] at hpow_q
  exact not_two_zpow_eq_three_zpow hq hpow_q

/-! ### Pythagorean notes, unique octave exponents, and the scale $P_n$ -/

/-- The rational frequency ratio $3^b / 2^a$ associated to $b$ fifths and $a$ octaves. -/
def pythagoreanNote (b : ℕ) (a : ℤ) : ℚ :=
  (3 : ℚ) ^ b / (2 : ℚ) ^ a

/-- Definitional equality for `pythagoreanNote`. -/
theorem pythagoreanNote_def (b : ℕ) (a : ℤ) :
    pythagoreanNote b a = (3 : ℚ) ^ b / (2 : ℚ) ^ a := rfl

/-- At `b = 0` and `a = 0`, `pythagoreanNote 0 0 = 1`. -/
@[simp]
theorem pythagoreanNote_zero_zero : pythagoreanNote 0 0 = 1 := by
  norm_num [pythagoreanNote]

/-- At `b = 0` and `a = -1`, `pythagoreanNote 0 (-1) = 2`. -/
@[simp]
theorem pythagoreanNote_zero_neg_one : pythagoreanNote 0 (-1) = 2 := by
  norm_num [pythagoreanNote]

/-- Every Pythagorean note $3^b / 2^a$ is strictly positive. -/
@[simp]
theorem pythagoreanNote_pos (b : ℕ) (a : ℤ) : 0 < pythagoreanNote b a := by
  unfold pythagoreanNote
  positivity

/-- Multiplication of Pythagorean notes adds exponents. -/
theorem pythagoreanNote_mul (b₁ b₂ : ℕ) (a₁ a₂ : ℤ) :
    pythagoreanNote b₁ a₁ * pythagoreanNote b₂ a₂ = pythagoreanNote (b₁ + b₂) (a₁ + a₂) := by
  unfold pythagoreanNote
  rw [pow_add, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), div_mul_div_comm]

/-- Division of Pythagorean notes subtracts exponents when `b₂ ≤ b₁`. -/
theorem pythagoreanNote_div {b₁ b₂ : ℕ} (hb : b₂ ≤ b₁) (a₁ a₂ : ℤ) :
    pythagoreanNote b₁ a₁ / pythagoreanNote b₂ a₂ = pythagoreanNote (b₁ - b₂) (a₁ - a₂) := by
  unfold pythagoreanNote
  have h3 : (3 : ℚ) ^ b₁ / (3 : ℚ) ^ b₂ = (3 : ℚ) ^ (b₁ - b₂) := by
    rw [div_eq_iff (pow_ne_zero b₂ (by norm_num)), ← pow_add, Nat.sub_add_cancel hb]
  rw [div_div_div_comm, h3, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]

/-- Distinct pairs `(b, a)` yield distinct rational numbers $3^b / 2^a$. -/
theorem pythagoreanNote_inj {b₁ b₂ : ℕ} {a₁ a₂ : ℤ}
    (h : pythagoreanNote b₁ a₁ = pythagoreanNote b₂ a₂) : b₁ = b₂ ∧ a₁ = a₂ := by
  unfold pythagoreanNote at h
  have h2a₁ : (2 : ℚ) ^ a₁ ≠ 0 := zpow_ne_zero a₁ (by norm_num)
  have h2a₂ : (2 : ℚ) ^ a₂ ≠ 0 := zpow_ne_zero a₂ (by norm_num)
  rw [div_eq_div_iff h2a₁ h2a₂] at h
  have hshift : (3 : ℚ) ^ b₁ * (2 : ℚ) ^ (a₂ - a₁) = (3 : ℚ) ^ b₂ := by
    rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), ← mul_div_assoc, div_eq_iff h2a₁, h, mul_comm]
  rcases le_total a₁ a₂ with ha | ha
  · set d : ℕ := (a₂ - a₁).toNat
    have hd : ((d : ℕ) : ℤ) = a₂ - a₁ := Int.toNat_of_nonneg (by omega)
    rw [← hd, zpow_natCast] at hshift
    have hnat : (3 : ℕ) ^ b₁ * (2 : ℕ) ^ d = (3 : ℕ) ^ b₂ := by exact_mod_cast hshift
    have hd0 : d = 0 := by
      by_contra hd_ne
      have hdvd2 : 2 ∣ (3 : ℕ) ^ b₂ := by
        rw [← hnat]
        exact dvd_mul_of_dvd_right (dvd_pow_self 2 hd_ne) _
      exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd2)) (Odd.pow (by decide))
    rw [hd0, pow_zero, mul_one] at hnat
    have hb : b₁ = b₂ := Nat.pow_right_injective (by norm_num) hnat
    exact ⟨hb, by omega⟩
  · set d : ℕ := (a₁ - a₂).toNat
    have hd : ((d : ℕ) : ℤ) = a₁ - a₂ := Int.toNat_of_nonneg (by omega)
    have hshift' : (3 : ℚ) ^ b₁ = (3 : ℚ) ^ b₂ * (2 : ℚ) ^ (a₁ - a₂) := by
      rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), ← mul_div_assoc, eq_div_iff h2a₂, h]
    rw [← hd, zpow_natCast] at hshift'
    have hnat : (3 : ℕ) ^ b₁ = (3 : ℕ) ^ b₂ * (2 : ℕ) ^ d := by exact_mod_cast hshift'
    have hd0 : d = 0 := by
      by_contra hd_ne
      have hdvd2 : 2 ∣ (3 : ℕ) ^ b₁ := by
        rw [hnat]
        exact dvd_mul_of_dvd_right (dvd_pow_self 2 hd_ne) _
      exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd2)) (Odd.pow (by decide))
    rw [hd0, pow_zero, mul_one] at hnat
    have hb : b₁ = b₂ := Nat.pow_right_injective (by norm_num) hnat
    exact ⟨hb, by omega⟩

/-- The unique octave exponent $\lfloor b \log_2(3) \rfloor$ normalizing $3^b$ into $[1, 2]$ for
$b \ge 1$. -/
noncomputable def pythagoreanExponent (b : ℕ) : ℤ :=
  ⌊(b : ℝ) * Real.logb 2 3⌋

/-- Definitional equality for `pythagoreanExponent`. -/
theorem pythagoreanExponent_def (b : ℕ) :
    pythagoreanExponent b = ⌊(b : ℝ) * Real.logb 2 3⌋ := rfl

/-- At `b = 0`, `pythagoreanExponent 0 = 0`. -/
@[simp]
theorem pythagoreanExponent_zero : pythagoreanExponent 0 = 0 := by
  simp [pythagoreanExponent]

/-- At `b = 0`, `1 ≤ pythagoreanNote 0 a ≤ 2` holds if and only if `a = 0` or `a = -1`. -/
theorem pythagoreanNote_zero_mem_Icc_iff (a : ℤ) :
    (1 ≤ pythagoreanNote 0 a ∧ pythagoreanNote 0 a ≤ 2) ↔ a = 0 ∨ a = -1 := by
  constructor
  · rintro ⟨h1, h2⟩
    unfold pythagoreanNote at h1 h2
    simp only [pow_zero, one_div] at h1 h2
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ a := zpow_pos (by norm_num) a
    have ha_le : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ (0 : ℤ) := by
      rw [zpow_zero]
      exact (one_le_inv₀ h2pos).mp h1
    have ha_ge : (2 : ℚ) ^ (-1 : ℤ) ≤ (2 : ℚ) ^ a := by
      rw [zpow_neg_one]
      exact inv_le_of_inv_le₀ h2pos h2
    have ha0 : a ≤ 0 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp ha_le
    have ha1 : -1 ≤ a := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp ha_ge
    omega
  · rintro (rfl | rfl) <;> norm_num [pythagoreanNote]

private lemma logb_two_zpow_real (a : ℤ) : Real.logb 2 ((2 : ℝ) ^ a) = (a : ℝ) := by
  rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]

/-- For `1 ≤ b`, `1 ≤ pythagoreanNote b a ≤ 2` holds if and only if `a = pythagoreanExponent b`. -/
theorem pythagoreanNote_mem_Icc_iff {b : ℕ} (hb : 1 ≤ b) (a : ℤ) :
    (1 ≤ pythagoreanNote b a ∧ pythagoreanNote b a ≤ 2) ↔ a = pythagoreanExponent b := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hne1 : pythagoreanNote b a ≠ 1 := by
    intro heq
    have : pythagoreanNote b a = pythagoreanNote 0 0 := by simpa [pythagoreanNote] using heq
    exact absurd (pythagoreanNote_inj this).1 (by omega)
  have hne2 : pythagoreanNote b a ≠ 2 := by
    intro heq
    have : pythagoreanNote b a = pythagoreanNote 0 (-1) := by
      simpa [pythagoreanNote] using heq
    exact absurd (pythagoreanNote_inj this).1 (by omega)
  have hstrict : (1 ≤ pythagoreanNote b a ∧ pythagoreanNote b a ≤ 2) ↔
      (1 < pythagoreanNote b a ∧ pythagoreanNote b a < 2) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 hne1.symm, lt_of_le_of_ne h2 hne2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩⟩
  rw [hstrict, pythagoreanExponent_def, eq_comm, Int.floor_eq_iff]
  unfold pythagoreanNote
  have hreal : (1 < (3 : ℚ) ^ b / (2 : ℚ) ^ a ∧ (3 : ℚ) ^ b / (2 : ℚ) ^ a < 2) ↔
      ((2 : ℝ) ^ a < (3 : ℝ) ^ b ∧ (3 : ℝ) ^ b < (2 : ℝ) ^ (a + 1)) := by
    have h1R : (1 : ℝ) < (3 : ℝ) ^ b / (2 : ℝ) ^ a ↔ (2 : ℝ) ^ a < (3 : ℝ) ^ b := by
      rw [one_lt_div (zpow_pos h2pos a)]
    have h2R : (3 : ℝ) ^ b / (2 : ℝ) ^ a < 2 ↔ (3 : ℝ) ^ b < (2 : ℝ) ^ (a + 1) := by
      rw [div_lt_iff₀ (zpow_pos h2pos a), zpow_add_one₀ h2pos.ne', mul_comm]
    have hcast : (((3 : ℚ) ^ b / (2 : ℚ) ^ a : ℚ) : ℝ) = (3 : ℝ) ^ b / (2 : ℝ) ^ a := by
      push_cast
      rfl
    have hq1 : ((1 : ℚ) < (3 : ℚ) ^ b / (2 : ℚ) ^ a) ↔
        (1 : ℝ) < (3 : ℝ) ^ b / (2 : ℝ) ^ a := by
      rw [← Rat.cast_lt (K := ℝ), Rat.cast_one, hcast]
    have hq2 : ((3 : ℚ) ^ b / (2 : ℚ) ^ a < (2 : ℚ)) ↔
        (3 : ℝ) ^ b / (2 : ℝ) ^ a < (2 : ℝ) := by
      rw [← Rat.cast_lt (K := ℝ), Rat.cast_ofNat, hcast]
    rw [hq1, hq2, h1R, h2R]
  rw [hreal]
  constructor
  · rintro ⟨h1, h2⟩
    have hlog1 := (Real.logb_lt_logb_iff h2gt1 (zpow_pos h2pos a) (pow_pos h3pos b)).mpr h1
    have hlog2 := (Real.logb_lt_logb_iff h2gt1 (pow_pos h3pos b) (zpow_pos h2pos (a + 1))).mpr h2
    rw [logb_two_zpow_real, Real.logb_pow] at hlog1
    rw [Real.logb_pow, logb_two_zpow_real, Int.cast_add, Int.cast_one] at hlog2
    exact ⟨hlog1.le, hlog2⟩
  · rintro ⟨h1, h2⟩
    have hne : (a : ℝ) ≠ (b : ℝ) * Real.logb 2 3 := by
      intro heq
      have hrat : Real.logb 2 3 = ((a : ℚ) / (b : ℚ) : ℚ) := by
        have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
        push_cast
        rw [eq_div_iff hbR, mul_comm]
        exact heq.symm
      exact irrational_logb_two_three.ne_rat ((a : ℚ) / (b : ℚ)) hrat
    have hlt1 : (a : ℝ) < (b : ℝ) * Real.logb 2 3 := lt_of_le_of_ne h1 hne
    rw [← logb_two_zpow_real a, ← Real.logb_pow] at hlt1
    have hlt2 : (b : ℝ) * Real.logb 2 3 < ((a + 1 : ℤ) : ℝ) := by
      push_cast
      exact h2
    rw [← Real.logb_pow, ← logb_two_zpow_real (a + 1)] at hlt2
    exact ⟨(Real.logb_lt_logb_iff h2gt1 (zpow_pos h2pos a) (pow_pos h3pos b)).mp hlt1,
      (Real.logb_lt_logb_iff h2gt1 (pow_pos h3pos b) (zpow_pos h2pos (a + 1))).mp hlt2⟩

/-- The finite set $P_n = \{3^b / 2^a \mid 0 \le b < n,\; 1 \le 3^b / 2^a \le 2\}$ of notes in
the $n$-note Pythagorean scale. -/
noncomputable def pythagoreanScaleFinset : ℕ → Finset ℚ
  | 0 => ∅
  | n + 1 =>
    insert 1 (insert 2 ((Finset.Ico 1 (n + 1)).image fun b ↦
      pythagoreanNote b (pythagoreanExponent b)))

/-- Exact membership characterization of `pythagoreanScaleFinset n` matching the defining set
$\{3^b / 2^a \mid 0 \le b < n,\; 1 \le 3^b / 2^a \le 2\}$. -/
theorem mem_pythagoreanScaleFinset_iff (n : ℕ) (q : ℚ) :
    q ∈ pythagoreanScaleFinset n ↔
      ∃ (b : ℕ) (a : ℤ), b < n ∧ 1 ≤ pythagoreanNote b a ∧ pythagoreanNote b a ≤ 2 ∧
        q = pythagoreanNote b a := by
  cases n with
  | zero =>
    simp [pythagoreanScaleFinset]
  | succ m =>
    simp only [pythagoreanScaleFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro (rfl | rfl | ⟨b, ⟨hb1, hbm⟩, rfl⟩)
      · exact ⟨0, 0, Nat.zero_lt_succ m, by norm_num [pythagoreanNote]⟩
      · exact ⟨0, -1, Nat.zero_lt_succ m, by norm_num [pythagoreanNote]⟩
      · obtain ⟨h1, h2⟩ := (pythagoreanNote_mem_Icc_iff hb1 (pythagoreanExponent b)).mpr rfl
        exact ⟨b, pythagoreanExponent b, hbm, h1, h2, rfl⟩
    · rintro ⟨b, a, hbm, h1, h2, rfl⟩
      rcases Nat.eq_zero_or_pos b with rfl | hb1
      · rcases (pythagoreanNote_zero_mem_Icc_iff a).mp ⟨h1, h2⟩ with rfl | rfl
        · left; norm_num [pythagoreanNote]
        · right; left; norm_num [pythagoreanNote]
      · right; right
        have ha := (pythagoreanNote_mem_Icc_iff hb1 a).mp ⟨h1, h2⟩
        exact ⟨b, ⟨hb1, hbm⟩, by rw [ha]⟩

/-- For `1 ≤ n`, `pythagoreanScaleFinset n` contains exactly `n + 1` distinct rational notes. -/
theorem card_pythagoreanScaleFinset {n : ℕ} (hn : 1 ≤ n) :
    (pythagoreanScaleFinset n).card = n + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    unfold pythagoreanScaleFinset
    have hnot2 : (2 : ℚ) ∉ (Finset.Ico 1 (m + 1)).image
        (fun b ↦ pythagoreanNote b (pythagoreanExponent b)) := by
      rw [Finset.mem_image]
      rintro ⟨b, hb, heq⟩
      rw [Finset.mem_Ico] at hb
      have : pythagoreanNote b (pythagoreanExponent b) = pythagoreanNote 0 (-1) := by
        simpa [pythagoreanNote] using heq
      exact absurd (pythagoreanNote_inj this).1 (by omega)
    have hnot1 : (1 : ℚ) ∉ insert 2 ((Finset.Ico 1 (m + 1)).image
        (fun b ↦ pythagoreanNote b (pythagoreanExponent b))) := by
      rw [Finset.mem_insert, Finset.mem_image]
      rintro (h12 | ⟨b, hb, heq⟩)
      · norm_num at h12
      · rw [Finset.mem_Ico] at hb
        have : pythagoreanNote b (pythagoreanExponent b) = pythagoreanNote 0 0 := by
          simpa [pythagoreanNote] using heq
        exact absurd (pythagoreanNote_inj this).1 (by omega)
    have hinj : Set.InjOn (fun b ↦ pythagoreanNote b (pythagoreanExponent b))
        (Finset.Ico 1 (m + 1)) := by
      intro b₁ _ b₂ _ heq
      exact (pythagoreanNote_inj heq).1
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_image_of_injOn hinj, Nat.card_Ico]
    omega

/-- The $n$-note Pythagorean scale arranged in strictly increasing numerical order. -/
noncomputable def pythagoreanScale (n : ℕ) : List ℚ :=
  (pythagoreanScaleFinset n).sort (· ≤ ·)

/-- Membership in the sorted list `pythagoreanScale n` coincides with membership in
`pythagoreanScaleFinset n`. -/
@[simp]
theorem mem_pythagoreanScale {n : ℕ} {q : ℚ} :
    q ∈ pythagoreanScale n ↔ q ∈ pythagoreanScaleFinset n :=
  Finset.mem_sort (· ≤ ·)

/-- For `1 ≤ n`, `pythagoreanScale n` has length `n + 1`. -/
theorem length_pythagoreanScale {n : ℕ} (hn : 1 ≤ n) :
    (pythagoreanScale n).length = n + 1 := by
  rw [pythagoreanScale, Finset.length_sort, card_pythagoreanScaleFinset hn]

/-- `pythagoreanScale n` has no duplicate elements. -/
theorem nodup_pythagoreanScale (n : ℕ) : (pythagoreanScale n).Nodup :=
  Finset.sort_nodup (pythagoreanScaleFinset n) (· ≤ ·)

/-- `pythagoreanScale n` is strictly increasing. -/
theorem pairwise_lt_pythagoreanScale (n : ℕ) : (pythagoreanScale n).Pairwise (· < ·) :=
  ((Finset.pairwise_sort (pythagoreanScaleFinset n) (· ≤ ·)).and
    (nodup_pythagoreanScale n)).imp fun h ↦ lt_of_le_of_ne h.1 h.2

/-- Base-2 logarithm of an interior note `pythagoreanNote b (pythagoreanExponent b)` equals the
fractional part `Int.fract (b * log₂(3))`. -/
theorem logb_two_pythagoreanNote_exponent (b : ℕ) :
    Real.logb 2 (pythagoreanNote b (pythagoreanExponent b) : ℝ) =
      Int.fract ((b : ℝ) * Real.logb 2 3) := by
  unfold pythagoreanNote pythagoreanExponent
  push_cast
  rw [Real.logb_div (pow_ne_zero b (by norm_num)) (zpow_ne_zero _ (by norm_num)),
    Real.logb_pow, logb_two_zpow_real, Int.fract]

/-! ### Successive step ratios and the $k$-step property -/

/-- The list of successive ratios $s_{m+1} / s_m$ between consecutive elements of a list `s`. -/
def stepRatios : List ℚ → List ℚ
  | [] => []
  | [_] => []
  | x :: y :: xs => (y / x) :: stepRatios (y :: xs)

/-- `stepRatios [] = []`. -/
@[simp]
theorem stepRatios_nil : stepRatios [] = [] := rfl

/-- `stepRatios [x] = []`. -/
@[simp]
theorem stepRatios_singleton (x : ℚ) : stepRatios [x] = [] := rfl

/-- `stepRatios (x :: y :: xs) = (y / x) :: stepRatios (y :: xs)`. -/
@[simp]
theorem stepRatios_cons_cons (x y : ℚ) (xs : List ℚ) :
    stepRatios (x :: y :: xs) = (y / x) :: stepRatios (y :: xs) := rfl

/-- Length of `stepRatios s` is `s.length - 1`. -/
@[simp]
theorem length_stepRatios (s : List ℚ) : (stepRatios s).length = s.length - 1 := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [stepRatios, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      omega

/-- The number of distinct ratios between successive elements of `s`. -/
def stepCount (s : List ℚ) : ℕ :=
  (stepRatios s).dedup.length

/-- Definitional equality for `stepCount`. -/
theorem stepCount_def (s : List ℚ) : stepCount s = (stepRatios s).dedup.length := rfl

/-- A Pythagorean scale $P_n$ has the *$k$-step property* if there are exactly $k$ distinct ratios
between successive notes when arranged in increasing numerical order. -/
noncomputable def HasKStepProperty (k n : ℕ) : Prop :=
  stepCount (pythagoreanScale n) = k

/-- A Pythagorean scale $P_n$ has the *$2$-step property* if there are exactly $2$ distinct ratios
between successive notes when arranged in increasing numerical order. -/
noncomputable def HasTwoStepProperty (n : ℕ) : Prop :=
  HasKStepProperty 2 n

/-- Unfolding characterization of `HasTwoStepProperty`. -/
theorem hasTwoStepProperty_iff (n : ℕ) :
    HasTwoStepProperty n ↔ stepCount (pythagoreanScale n) = 2 := Iff.rfl

/-- Any strictly increasing $(n + 1)$-note scale $s = [s_0, \dots, s_n]$ on $[1, 2]$ ($n \ge 1$)
whose consecutive ratios are all equal has $s_j = 2^{j / n}$ for all $0 \le j \le n$
(`Section 1`, lines 58–60 of `2StepProperty.tex`). -/
theorem evenlySpacedScale_eq_rpow {n : ℕ} (hn : 1 ≤ n) {s : List ℝ}
    (hpair : s.Pairwise (· < ·)) (hlen : s.length = n + 1)
    (h0 : s[0]'(by omega) = 1) (hn_last : s[n]'(by omega) = 2)
    (hconst : ∃ r : ℝ, ∀ k (hk : k < n),
      s[k + 1]'(by omega) / s[k]'(by omega) = r) :
    ∀ j (hj : j ≤ n), s[j]'(by omega) = (2 : ℝ) ^ ((j : ℝ) / (n : ℝ)) := by
  obtain ⟨r, hr⟩ := hconst
  have hs_ge_one : ∀ k (hk : k ≤ n), 1 ≤ s[k]'(by omega) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [h0]
    | succ k ih =>
      intro hk
      have hlt : s[k]'(by omega) < s[k + 1]'(by omega) :=
        List.pairwise_iff_getElem.mp hpair k (k + 1) (by omega) (by omega) (Nat.lt_succ_self k)
      exact (ih (by omega)).trans hlt.le
  have hs_pos : ∀ k (hk : k ≤ n), 0 < s[k]'(by omega) :=
    fun k hk ↦ lt_of_lt_of_le zero_lt_one (hs_ge_one k hk)
  have hs_eq_pow : ∀ j (hj : j ≤ n), s[j]'(by omega) = r ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [h0, pow_zero]
    | succ j ih =>
      intro hj
      have hj_lt : j < n := by omega
      have hj_le : j ≤ n := by omega
      calc s[j + 1]'(by omega)
          = (s[j + 1]'(by omega) / s[j]'(by omega)) * s[j]'(by omega) :=
              (div_mul_cancel₀ _ (hs_pos j hj_le).ne').symm
        _ = r * r ^ j := by rw [hr j hj_lt, ih hj_le]
        _ = r ^ (j + 1) := (pow_succ' r j).symm
  have hr_pow_n : r ^ n = 2 := by
    rw [← hs_eq_pow n le_rfl, hn_last]
  have hr_pos : 0 < r := by
    have h01 : s[0]'(by omega) < s[1]'(by omega) :=
      List.pairwise_iff_getElem.mp hpair 0 1 (by omega) (by omega) Nat.zero_lt_one
    rw [h0, hs_eq_pow 1 hn, pow_one] at h01
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hr_eq : r = (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    rw [← hr_pow_n, ← Real.rpow_natCast r n, one_div, Real.rpow_rpow_inv hr_pos.le hn_ne]
  intro j hj
  rw [hs_eq_pow j hj, hr_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- At $n = 1$, the $1$-note Pythagorean scale $P_1 = \{1, 2\}$ has a single step ratio (`2`)
and therefore satisfies the $1$-step property (`HasKStepProperty 1 1`). -/
theorem hasOneStepProperty_one : HasKStepProperty 1 1 := by
  have hlen := length_pythagoreanScale (n := 1) le_rfl
  have h1 : (1 : ℚ) ∈ pythagoreanScale 1 := by
    rw [mem_pythagoreanScale, mem_pythagoreanScaleFinset_iff]
    exact ⟨0, 0, Nat.zero_lt_one, by simp⟩
  have h2 : (2 : ℚ) ∈ pythagoreanScale 1 := by
    rw [mem_pythagoreanScale, mem_pythagoreanScaleFinset_iff]
    exact ⟨0, -1, Nat.zero_lt_one, by simp⟩
  have hpair := pairwise_lt_pythagoreanScale 1
  cases hs : pythagoreanScale 1 with
  | nil => simp [hs] at hlen
  | cons x xs =>
    cases xs with
    | nil => simp [hs] at hlen
    | cons y ys =>
      cases ys with
      | cons z zs => simp [hs] at hlen
      | nil =>
        rw [hs] at h1 h2 hpair
        have hxy : x < y := (List.pairwise_cons.mp hpair).1 y (List.mem_cons_self ..)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with hx | hx <;> rcases h2 with hy | hy <;> try linarith
        rw [HasKStepProperty, stepCount_def, hs, ← hx, ← hy]
        simp [stepRatios]

private lemma getElem_stepRatios (L : List ℚ) (k : ℕ) (hk : k + 1 < L.length) :
    (stepRatios L)[k]'(by simp [length_stepRatios]; omega) =
      L[k + 1] / L[k]'(by omega) := by
  induction L generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases xs with
    | nil => simp at hk
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ m =>
        simp only [stepRatios_cons_cons, List.getElem_cons_succ]
        exact ih m (by simp at hk ⊢; omega)

/-- For every $n \ge 2$, the $n$-note Pythagorean scale $P_n$ does not have the $1$-step
property (`Section 1`, lines 58–60; `Section 2.2`, line 236 of `2StepProperty.tex`). -/
theorem not_hasOneStepProperty_of_two_le {n : ℕ} (hn : 2 ≤ n) : ¬HasKStepProperty 1 n := by
  intro h1
  set S := pythagoreanScale n
  have hn1 : 1 ≤ n := by omega
  have hlen : S.length = n + 1 := length_pythagoreanScale hn1
  have hpair : S.Pairwise (· < ·) := pairwise_lt_pythagoreanScale n
  have hS_bounds : ∀ q ∈ S, (1 : ℚ) ≤ q ∧ q ≤ 2 := by
    intro q hq
    rw [mem_pythagoreanScale, mem_pythagoreanScaleFinset_iff] at hq
    obtain ⟨b, a, _, hq1, hq2, rfl⟩ := hq
    exact ⟨hq1, hq2⟩
  have hmem1 : (1 : ℚ) ∈ S := by
    rw [mem_pythagoreanScale, mem_pythagoreanScaleFinset_iff]
    exact ⟨0, 0, by omega, by simp⟩
  have hmem2 : (2 : ℚ) ∈ S := by
    rw [mem_pythagoreanScale, mem_pythagoreanScaleFinset_iff]
    exact ⟨0, -1, by omega, by simp⟩
  have hS0 : S[0]'(by omega) = 1 := by
    obtain ⟨i, hi, hSi⟩ := List.mem_iff_getElem.mp hmem1
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · exact hSi
    · have hlt : S[0]'(by omega) < S[i]'hi :=
        List.pairwise_iff_getElem.mp hpair 0 i (by omega) hi hi_pos
      have hge : (1 : ℚ) ≤ S[0]'(by omega) := (hS_bounds _ (List.getElem_mem _)).1
      linarith
  have hSn : S[n]'(by omega) = 2 := by
    obtain ⟨i, hi, hSi⟩ := List.mem_iff_getElem.mp hmem2
    rcases eq_or_lt_of_le (by omega : i ≤ n) with rfl | hi_lt
    · exact hSi
    · have hlt : S[i]'hi < S[n]'(by omega) :=
        List.pairwise_iff_getElem.mp hpair i n hi (by omega) hi_lt
      have hle : S[n]'(by omega) ≤ 2 := (hS_bounds _ (List.getElem_mem _)).2
      linarith
  have hr_ex : ∃ r : ℚ, ∀ k (hk : k < n), S[k + 1]'(by omega) / S[k]'(by omega) = r := by
    cases hdedup : (stepRatios S).dedup with
    | nil =>
      simp [HasKStepProperty, stepCount_def, S, hdedup] at h1
    | cons r rs =>
      cases rs with
      | cons r' rs' =>
        simp [HasKStepProperty, stepCount_def, S, hdedup] at h1
      | nil =>
        refine ⟨r, fun k hk ↦ ?_⟩
        have hmem : (stepRatios S)[k]'(by simp [length_stepRatios, hlen]; omega) ∈
            stepRatios S := List.getElem_mem _
        have hmem_dedup : (stepRatios S)[k]'(by simp [length_stepRatios, hlen]; omega) ∈
            (stepRatios S).dedup := List.mem_dedup.mpr hmem
        rw [hdedup, List.mem_singleton] at hmem_dedup
        rw [← hmem_dedup, getElem_stepRatios S k (by omega)]
  obtain ⟨r, hr⟩ := hr_ex
  have hS_ne : ∀ k (hk : k ≤ n), S[k]'(by omega) ≠ 0 := by
    intro k hk
    have hge : (1 : ℚ) ≤ S[k]'(by omega) := (hS_bounds _ (List.getElem_mem _)).1
    linarith
  have hS_pow : ∀ j (hj : j ≤ n), S[j]'(by omega) = r ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hS0, pow_zero]
    | succ j ih =>
      intro hj
      have hj_lt : j < n := by omega
      have hj_le : j ≤ n := by omega
      calc S[j + 1]'(by omega)
          = (S[j + 1]'(by omega) / S[j]'(by omega)) * S[j]'(by omega) :=
              (div_mul_cancel₀ _ (hS_ne j hj_le)).symm
        _ = r * r ^ j := by rw [hr j hj_lt, ih hj_le]
        _ = r ^ (j + 1) := (pow_succ' r j).symm
  have hr_n : r ^ n = 2 := by
    rw [← hS_pow n le_rfl, hSn]
  have hmem32 : (3 / 2 : ℚ) ∈ S := by
    rw [mem_pythagoreanScale, mem_pythagoreanScaleFinset_iff]
    exact ⟨1, 1, by omega, by norm_num [pythagoreanNote]⟩
  obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hmem32
  have hj_le : j ≤ n := by omega
  have hr_j : r ^ j = 3 / 2 := by
    rw [← hS_pow j hj_le, hj_eq]
  have hpow_eq : (3 / 2 : ℚ) ^ n = (2 : ℚ) ^ j := by
    calc (3 / 2 : ℚ) ^ n
        = (r ^ j) ^ n := by rw [hr_j]
      _ = (r ^ n) ^ j := by rw [← pow_mul, mul_comm j n, pow_mul]
      _ = (2 : ℚ) ^ j := by rw [hr_n]
  have h2n_ne : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [div_pow, div_eq_iff h2n_ne, ← pow_add] at hpow_eq
  have hnat : (3 : ℕ) ^ n = (2 : ℕ) ^ (j + n) := by exact_mod_cast hpow_eq
  have hdvd2 : 2 ∣ (3 : ℕ) ^ n := hnat ▸ dvd_pow_self 2 (by omega)
  exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd2)) (Odd.pow (by decide))

end Papers.arxiv_2512_09956
