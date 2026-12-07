module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryce Iversen, "Using Simple Linear Models
   with Truncation to Determine the Gregorian Day of the Week", arXiv:2511.00082 (v2),
   https://arxiv.org/abs/2511.00082v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2511_00082.Calendar
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Truncated Linear Day-of-Year Formula `D(y, m, d)`

This module formalizes Section 3.2 (`Counting the number of days into a year`, Equations (6)
and (9)) of Bryce Iversen's *Using Simple Linear Models with Truncation to Determine the
Gregorian Day of the Week* (`arXiv:2511.00082v2`).

## Main declarations

- `janFebIndicator`: The truncated linear indicator `⌊6 / 5 - m / 10⌋` taking the value `1` on
  January and February (`m = 1, 2`) and `0` on March through December (`m = 3, ..., 12`).
- `dayOfYear`: The 1-indexed day-of-year formula `D(y, m, d)` from Equation (6).
- `round_dayOfYear_model_eq`: Algebraic equivalence between rounding the revised OLS model
  `⌊1009 m / 33 - 1739 / 55 + l(y) + 1 / 2⌋` and `⌊1009 m / 33 - 3423 / 110 + l(y)⌋`
  (Equation (9)).
- `dayOfYear_eq_daysBeforeMonth_add_day`: Exactness theorem proving that for every year `y : ℤ`
  and every month `1 ≤ m ≤ 12`, `D(y, m, d)` equals `daysBeforeMonth y m + d`.

## Source correspondence

- Section 3.2 (`Counting the number of days into a year`, lines 142–230): Equation (6), Equation
  (9), and the January/February error correction
  `f(m) = ⌊6 / 5 - m / 10⌋`.
-/

public section

namespace Papers.arxiv_2511_00082

/-- Truncated linear indicator `⌊6 / 5 - m / 10⌋` used to detect January and February in
Equation (6) (Section 3.2, line 228). -/
def janFebIndicator (m : ℤ) : ℤ :=
  ⌊(6 : ℚ) / 5 - (m : ℚ) / 10⌋

/-- For every calendar month `1 ≤ m ≤ 12`, `janFebIndicator m` equals `1` if `m ≤ 2` and `0`
otherwise. -/
theorem janFebIndicator_eq_ite {m : ℤ} (hm1 : 1 ≤ m) (hm2 : m ≤ 12) :
    janFebIndicator m = if m ≤ 2 then 1 else 0 := by
  unfold janFebIndicator
  interval_cases m <;> norm_num

/-- Day-of-year formula `D(y, m, d)` (1-indexed: January 1 is `1`) from Equation (6). -/
def dayOfYear (y m d : ℤ) : ℤ :=
  ⌊1009 * (m : ℚ) / 33 - 3423 / 110 + leapIndicator y⌋ +
    (2 - leapIndicator y) * ⌊(6 : ℚ) / 5 - (m : ℚ) / 10⌋ + d - 1

/-- Definitional expansion of `dayOfYear`. -/
theorem dayOfYear_def (y m d : ℤ) :
    dayOfYear y m d =
      ⌊1009 * (m : ℚ) / 33 - 3423 / 110 + leapIndicator y⌋ +
        (2 - leapIndicator y) * ⌊(6 : ℚ) / 5 - (m : ℚ) / 10⌋ + d - 1 := by
  unfold dayOfYear
  rfl

/-- Equation (9): rounding
`1009 m / 33 - 1739 / 55 + l(y)` via `⌊x + 1/2⌋` equals `⌊1009 m / 33 - 3423 / 110 + l(y)⌋`. -/
theorem round_dayOfYear_model_eq (y m : ℤ) :
    ⌊1009 * (m : ℚ) / 33 - 1739 / 55 + leapIndicator y + 1 / 2⌋ =
      ⌊1009 * (m : ℚ) / 33 - 3423 / 110 + leapIndicator y⌋ := by
  congr 1
  ring

/-- Exactness of `D(y, m, d)` across all 12 months in both non-leap and leap years: for every
`y : ℤ` and `1 ≤ m ≤ 12`, `D(y, m, d)` equals `daysBeforeMonth y m + d`. -/
theorem dayOfYear_eq_daysBeforeMonth_add_day (y : ℤ) {m : ℤ} (hm1 : 1 ≤ m) (hm2 : m ≤ 12)
    (d : ℤ) :
    dayOfYear y m d = daysBeforeMonth y m + d := by
  unfold dayOfYear
  by_cases hly : IsLeapYear y
  · have hl : leapIndicator y = 1 := leapIndicator_of_isLeapYear hly
    simp only [hl, daysBeforeMonth_def, Int.cast_one]
    interval_cases m <;> norm_num <;> ring
  · have hl : leapIndicator y = 0 := leapIndicator_of_not_isLeapYear hly
    simp only [hl, daysBeforeMonth_def, Int.cast_zero]
    interval_cases m <;> norm_num <;> ring

/-- On January 1 of any year `y`, `D(y, 1, 1) = 1`. -/
@[simp]
theorem dayOfYear_jan1 (y : ℤ) : dayOfYear y 1 1 = 1 := by
  rw [dayOfYear_eq_daysBeforeMonth_add_day y (by omega) (by omega) 1]
  simp [daysBeforeMonth_def]

/-- On December 31 of any year `y`, `D(y, 12, 31) = daysInYear y` (`366` in a leap year, `365`
otherwise). -/
@[simp]
theorem dayOfYear_dec31 (y : ℤ) : dayOfYear y 12 31 = daysInYear y := by
  rw [dayOfYear_eq_daysBeforeMonth_add_day y (by omega) (by omega) 31]
  simp [daysBeforeMonth_def, daysInYear_def]
  ring

/-- For every valid Gregorian date `(y, m, d)`, `1 ≤ D(y, m, d) ≤ daysInYear y`. -/
theorem dayOfYear_bounds {y m d : ℤ} (h : IsValidGregorianDate y m d) :
    1 ≤ dayOfYear y m d ∧ dayOfYear y m d ≤ daysInYear y := by
  rw [isValidGregorianDate_iff] at h
  rcases h with ⟨hm1, hm2, hd1, hd2⟩
  rw [dayOfYear_eq_daysBeforeMonth_add_day y hm1 hm2 d]
  have hleap1 := leapIndicator_nonneg y
  have hleap2 := leapIndicator_le_one y
  rw [daysBeforeMonth_def, daysInYear_def]
  rw [daysInMonth_def] at hd2
  interval_cases m <;> simp only [Int.reduceEq] at * <;> split_ifs at hd2 <;> omega

end Papers.arxiv_2511_00082
