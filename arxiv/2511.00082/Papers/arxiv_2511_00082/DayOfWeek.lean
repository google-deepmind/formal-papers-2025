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
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2511_00082.Calendar
public import Papers.arxiv_2511_00082.DayOfYear
public import Papers.arxiv_2511_00082.LeapYears
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gregorian Day-of-the-Week Formula `W(y, m, d)`, Correctness, and Worked Examples

This module formalizes Sections 3, 3.3, 4, and 5 of Bryce Iversen's *Using Simple Linear Models
with Truncation to Determine the Gregorian Day of the Week* (`arXiv:2511.00082v2`).

## Main declarations

- `dayOfWeekUnsimplified`: The unsimplified day-of-week formula `W(y, m, d)` from Equation (1)
  and Equation (10).
- `dayOfWeekSimplified`: The simplified day-of-week formula `W(y, m, d)` from Equation (11).
- `dayOfWeekZMod7`, `weekdayOfDate`: Canonical `ZMod 7` and `Weekday` forms of `W(y, m, d)`.
- `dayOfWeekUnsimplified_eq_dayOfWeekSimplified`: Algebraic proof that Equation (10) equals
  Equation (11) for all integers `y m d : ℤ`.
- `dayOfWeekSimplified_eq_epoch_add_elapsedDays`: Main correctness theorem proving that for every
  valid Gregorian date `(y, m, d)`, `W(y, m, d)` equals `(4 + elapsedDaysSinceEpoch y m d) % 7`
  (and in `ZMod 7`, `epochWeekday + elapsedDaysSinceEpoch y m d`).
- `dayOfWeekSimplified_add_400`, `dayOfWeekSimplified_eq_zeller`: 400-year periodicity and
  equivalence with Zeller's congruence (Section 2 and Section 5).
- `example_berlin_wall_1989_11_09`, `example_paris_olympics_2024_07_26`: Complete formal
  verifications of the two worked examples in Section 4.1 and Section 4.2.

## Source correspondence

- Section 3 (`The Formula`, Eq. (1), lines 50–70): Epoch calibration (`1582-10-15`, `1582-12-31`,
  `1582-01-01`, `1583-01-01`, `1584-01-01`) and `W(y, m, d)`.
- Section 3.3 (`Determining the Day of the Week`, Eqs. (10)–(11), lines 232–260): Unsimplified
  and simplified formulas for `W(y, m, d)`.
- Section 4 (`Examples`, Sections 4.1–4.2, lines 261–334): November 9, 1989 (`Thursday = 3`)
  and July 26, 2024 (`Friday = 4`).
- Section 5 (`Discussion & Conclusion`, lines 337–340): Comparison with Zeller's congruence.

## Formalization Notes

- In Section 4.2 (line 329), the intermediate sum `4 + 365 * (2024 - 1582) - 1 + 107 + 208`
  is printed as `161647` instead of `161648`, though the reduced result `W(2024, 7, 26) = 4`
  (`Friday`, line 330) is the true value of `161648 mod 7`.
-/

public section

namespace Papers.arxiv_2511_00082

/-- Unsimplified Gregorian day-of-the-week formula `W(y, m, d)` taking values in `{0, ..., 6}`
(`Monday = 0` to `Sunday = 6`) from Equation (1) and Equation (10). -/
def dayOfWeekUnsimplified (y m d : ℤ) : ℤ :=
  (epochWeekdayInt + 365 * (y - epochYear) - 1 + leapYearsSinceEpoch y + dayOfYear y m d) % 7

/-- Simplified Gregorian day-of-the-week formula `W(y, m, d)` from Equation (11). -/
def dayOfWeekSimplified (y m d : ℤ) : ℤ :=
  (365 * y - 577811 + ⌊(y : ℚ) / 4⌋ - ⌊(y : ℚ) / 100⌋ + ⌊(y : ℚ) / 400⌋ - leapIndicator y +
    ⌊1009 * (m : ℚ) / 33 - 3423 / 110 + leapIndicator y⌋ +
    (2 - leapIndicator y) * ⌊(6 : ℚ) / 5 - (m : ℚ) / 10⌋ + d) % 7

/-- Canonical `ZMod 7` day-of-the-week residue class for date `(y, m, d)`. -/
def dayOfWeekZMod7 (y m d : ℤ) : ZMod 7 :=
  ((dayOfWeekSimplified y m d : ℤ) : ZMod 7)

/-- Day of the week as an inductive `Weekday` for date `(y, m, d)`. -/
def weekdayOfDate (y m d : ℤ) : Weekday :=
  Weekday.ofZMod7 (dayOfWeekZMod7 y m d)

/-- Equivalence of Equation (10) (`dayOfWeekUnsimplified`) and Equation (11)
(`dayOfWeekSimplified`) for all integer triples `(y, m, d)`. -/
theorem dayOfWeekUnsimplified_eq_dayOfWeekSimplified (y m d : ℤ) :
    dayOfWeekUnsimplified y m d = dayOfWeekSimplified y m d := by
  unfold dayOfWeekUnsimplified dayOfWeekSimplified
  rw [epochWeekdayInt_eq, epochYear_eq, leapYearsSinceEpoch_def, dayOfYear_def]
  congr 1
  ring

/-- Epoch calibration (Section 3, lines 59–69): `1582-10-15` is `Friday` (`4`), and `1582-12-31`
is also `Friday` (`4`). -/
theorem dayOfWeek_epoch_and_end_of_1582 :
    dayOfWeekSimplified 1582 10 15 = 4 ∧ dayOfWeekSimplified 1582 12 31 = 4 := by
  have h1582 : ¬IsLeapYear 1582 := by rw [isLeapYear_def]; omega
  unfold dayOfWeekSimplified
  rw [leapIndicator_of_not_isLeapYear h1582]
  norm_num

/-- Year-start calibration (Section 3, line 69): `1582-01-01` is `Friday` (`4`), `1583-01-01` is
`Saturday` (`5`), and `1584-01-01` is `Sunday` (`6`). -/
theorem dayOfWeek_jan1_1582_to_1584 :
    dayOfWeekSimplified 1582 1 1 = 4 ∧
      dayOfWeekSimplified 1583 1 1 = 5 ∧
      dayOfWeekSimplified 1584 1 1 = 6 := by
  have h1582 : ¬IsLeapYear 1582 := by rw [isLeapYear_def]; omega
  have h1583 : ¬IsLeapYear 1583 := by rw [isLeapYear_def]; omega
  have h1584 : IsLeapYear 1584 := by rw [isLeapYear_def]; omega
  unfold dayOfWeekSimplified
  rw [leapIndicator_of_not_isLeapYear h1582, leapIndicator_of_not_isLeapYear h1583,
    leapIndicator_of_isLeapYear h1584]
  norm_num

/-- Main Theorem (integer modulus form): for every valid Gregorian calendar date `(y, m, d)`,
`W(y, m, d)` equals `(4 + elapsedDaysSinceEpoch y m d) % 7`. -/
theorem dayOfWeekSimplified_eq_epoch_add_elapsedDays {y m d : ℤ}
    (h : IsValidGregorianDate y m d) :
    dayOfWeekSimplified y m d = (4 + elapsedDaysSinceEpoch y m d) % 7 := by
  rw [isValidGregorianDate_iff] at h
  rw [← dayOfWeekUnsimplified_eq_dayOfWeekSimplified]
  unfold dayOfWeekUnsimplified
  rw [epochWeekdayInt_eq, epochYear_eq, elapsedDaysSinceEpoch_def,
    leapYearsSinceEpoch_eq_signedLeapCountSinceEpoch,
    dayOfYear_eq_daysBeforeMonth_add_day y h.1 h.2.1 d]
  omega

/-- Main Theorem (`ZMod 7` form): for every valid Gregorian calendar date `(y, m, d)`,
`dayOfWeekZMod7 y m d` equals `epochWeekday + (elapsedDaysSinceEpoch y m d : ZMod 7)`. -/
theorem dayOfWeekZMod7_eq_epoch_add_elapsedDays {y m d : ℤ}
    (h : IsValidGregorianDate y m d) :
    dayOfWeekZMod7 y m d = epochWeekday + (elapsedDaysSinceEpoch y m d : ZMod 7) := by
  unfold dayOfWeekZMod7
  rw [epochWeekday_eq, dayOfWeekSimplified_eq_epoch_add_elapsedDays h]
  have hdiv : 4 + elapsedDaysSinceEpoch y m d =
      (4 + elapsedDaysSinceEpoch y m d) % 7 + 7 * ((4 + elapsedDaysSinceEpoch y m d) / 7) := by
    omega
  have h7 : (7 : ZMod 7) = 0 := by decide
  have hmod : (((4 + elapsedDaysSinceEpoch y m d) % 7 : ℤ) : ZMod 7) =
      ((4 + elapsedDaysSinceEpoch y m d : ℤ) : ZMod 7) := by
    calc
      (((4 + elapsedDaysSinceEpoch y m d) % 7 : ℤ) : ZMod 7)
          = (((4 + elapsedDaysSinceEpoch y m d) % 7 +
              7 * ((4 + elapsedDaysSinceEpoch y m d) / 7) : ℤ) : ZMod 7) := by
            push_cast
            rw [h7, zero_mul, add_zero]
      _ = ((4 + elapsedDaysSinceEpoch y m d : ℤ) : ZMod 7) := by
            rw [← hdiv]
  rw [hmod]
  push_cast
  ring

/-- Advancing any valid Gregorian date by one day advances `dayOfWeekZMod7` by `1`. -/
theorem dayOfWeekZMod7_nextGregorianDate {y m d : ℤ} (h : IsValidGregorianDate y m d) :
    let (y', m', d') := nextGregorianDate (y, m, d)
    dayOfWeekZMod7 y' m' d' = dayOfWeekZMod7 y m d + 1 := by
  have hnext_valid := nextGregorianDate_valid h
  have hnext_days := elapsedDaysSinceEpoch_nextGregorianDate h
  rcases hnext : nextGregorianDate (y, m, d) with ⟨y', m', d'⟩
  rw [hnext] at hnext_valid hnext_days
  dsimp only at hnext_valid hnext_days ⊢
  rw [dayOfWeekZMod7_eq_epoch_add_elapsedDays hnext_valid,
    dayOfWeekZMod7_eq_epoch_add_elapsedDays h, hnext_days]
  push_cast
  ring

/-- The Gregorian day-of-the-week formula is periodic with period `400` years. -/
theorem dayOfWeekSimplified_add_400 (y m d : ℤ) :
    dayOfWeekSimplified (y + 400) m d = dayOfWeekSimplified y m d := by
  rw [← dayOfWeekUnsimplified_eq_dayOfWeekSimplified,
    ← dayOfWeekUnsimplified_eq_dayOfWeekSimplified]
  unfold dayOfWeekUnsimplified
  rw [epochWeekdayInt_eq, epochYear_eq, leapYearsSinceEpoch_add_400]
  have hdoy : dayOfYear (y + 400) m d = dayOfYear y m d := by
    simp [dayOfYear_def, leapIndicator_add_400]
  rw [hdoy]
  omega

/-- Zeller's congruence (Zeller 1886, cited in Sections 2 and 5), normalized to the paper's
`Monday = 0` through `Sunday = 6` convention. -/
def zellerDayOfWeek (y m d : ℤ) : ℤ :=
  let m' := if m ≤ 2 then m + 12 else m
  let y' := if m ≤ 2 then y - 1 else y
  let k := y' % 100
  let j := y' / 100
  let h := (d + (13 * (m' + 1)) / 5 + k + k / 4 + j / 4 + 5 * j) % 7
  (h + 5) % 7

private theorem zellerDayOfWeek_add_400 (y m d : ℤ) :
    zellerDayOfWeek (y + 400) m d = zellerDayOfWeek y m d := by
  dsimp only [zellerDayOfWeek]
  split_ifs <;> omega

private theorem dayOfWeekSimplified_add_mul_400 (r : ℤ) (k : ℕ) (m d : ℤ) :
    dayOfWeekSimplified (r + 400 * (k : ℤ)) m d = dayOfWeekSimplified r m d := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hcast : r + 400 * ↑(n + 1) = (r + 400 * ↑n) + 400 := by push_cast; ring
    rw [hcast, dayOfWeekSimplified_add_400, ih]

private theorem zellerDayOfWeek_add_mul_400 (r : ℤ) (k : ℕ) (m d : ℤ) :
    zellerDayOfWeek (r + 400 * (k : ℤ)) m d = zellerDayOfWeek r m d := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hcast : r + 400 * ↑(n + 1) = (r + 400 * ↑n) + 400 := by push_cast; ring
    rw [hcast, zellerDayOfWeek_add_400, ih]

private theorem dayOfWeekSimplified_mod_400 (y m d : ℤ) :
    dayOfWeekSimplified y m d = dayOfWeekSimplified (y % 400) m d := by
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (y / 400)
  · have hy : y = y % 400 + 400 * (k : ℤ) := by omega
    conv_lhs => rw [hy]
    rw [dayOfWeekSimplified_add_mul_400]
  · have hy : y % 400 = y + 400 * (k : ℤ) := by omega
    rw [hy, dayOfWeekSimplified_add_mul_400]

private theorem zellerDayOfWeek_mod_400 (y m d : ℤ) :
    zellerDayOfWeek y m d = zellerDayOfWeek (y % 400) m d := by
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (y / 400)
  · have hy : y = y % 400 + 400 * (k : ℤ) := by omega
    conv_lhs => rw [hy]
    rw [zellerDayOfWeek_add_mul_400]
  · have hy : y % 400 = y + 400 * (k : ℤ) := by omega
    rw [hy, zellerDayOfWeek_add_mul_400]

private def monthOffsetClosed (isLeap : Bool) (m : ℕ) : ℤ :=
  let lp : ℤ := if isLeap then 1 else 0
  match m with
  | 1 => 0
  | 2 => 31
  | 3 => 59 + lp
  | 4 => 90 + lp
  | 5 => 120 + lp
  | 6 => 151 + lp
  | 7 => 181 + lp
  | 8 => 212 + lp
  | 9 => 243 + lp
  | 10 => 273 + lp
  | 11 => 304 + lp
  | 12 => 334 + lp
  | _ => 0

private theorem daysBeforeMonth_eq_closed (y : ℤ) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 12) :
    daysBeforeMonth y (m : ℤ) = monthOffsetClosed (decide (IsLeapYear y)) m := by
  by_cases hly : IsLeapYear y
  · have hl : leapIndicator y = 1 := leapIndicator_of_isLeapYear hly
    have hd : decide (IsLeapYear y) = true := decide_eq_true hly
    rw [daysBeforeMonth_def, hl, hd]
    interval_cases m <;> rfl
  · have hl : leapIndicator y = 0 := leapIndicator_of_not_isLeapYear hly
    have hd : decide (IsLeapYear y) = false := decide_eq_false hly
    rw [daysBeforeMonth_def, hl, hd]
    interval_cases m <;> rfl

private theorem offset400_closed_eq :
    ∀ c ∈ Finset.range 4, ∀ q ∈ Finset.range 25, ∀ s ∈ Finset.range 4,
      ∀ m ∈ Finset.Icc (1 : ℕ) 12,
        let r : ℤ := 100 * (c : ℤ) + 4 * (q : ℤ) + (s : ℤ)
        let isLeap : Bool := decide ((4 ∣ r) ∧ (¬(100 ∣ r) ∨ (400 ∣ r)))
        let lp : ℤ := if isLeap then 1 else 0
        (4 + 365 * (r - 1582) - 1 + (r / 4 - r / 100 + r / 400 - 383 - lp) +
            monthOffsetClosed isLeap m) % 7 =
          zellerDayOfWeek r (m : ℤ) 0 := by
  decide

/-- Equivalence between `W(y, m, d)` (Equation (11)) and Zeller's congruence for every valid
Gregorian date `(y, m, d)`. -/
theorem dayOfWeekSimplified_eq_zeller {y m d : ℤ} (h : IsValidGregorianDate y m d) :
    dayOfWeekSimplified y m d = zellerDayOfWeek y m d := by
  rw [dayOfWeekSimplified_mod_400 y m d, zellerDayOfWeek_mod_400 y m d,
    ← dayOfWeekUnsimplified_eq_dayOfWeekSimplified]
  rw [isValidGregorianDate_iff] at h
  rcases h with ⟨hm1, hm2, _, _⟩
  have hr_nonneg : 0 ≤ y % 400 := by omega
  have hr_lt : y % 400 < 400 := by omega
  lift y % 400 to ℕ using hr_nonneg with r hr
  have hr_nat_lt : r < 400 := by exact_mod_cast hr_lt
  have hm_nonneg : 0 ≤ m := by omega
  lift m to ℕ using hm_nonneg with mn hm
  have hm_mem : mn ∈ Finset.Icc (1 : ℕ) 12 :=
    Finset.mem_Icc.mpr ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩
  have hoff := offset400_closed_eq (r / 100) (Finset.mem_range.mpr (by omega))
    ((r % 100) / 4) (Finset.mem_range.mpr (by omega))
    (r % 4) (Finset.mem_range.mpr (by omega)) mn hm_mem
  dsimp only at hoff
  have hr_decomp : (100 * ↑(r / 100) + 4 * ↑((r % 100) / 4) + ↑(r % 4) : ℤ) = (r : ℤ) := by
    omega
  rw [hr_decomp] at hoff
  unfold dayOfWeekUnsimplified
  rw [epochWeekdayInt_eq, epochYear_eq, leapYearsSinceEpoch_eq_ediv,
    dayOfYear_eq_daysBeforeMonth_add_day (r : ℤ) (by exact_mod_cast hm1)
      (by exact_mod_cast hm2) d,
    daysBeforeMonth_eq_closed (r : ℤ) (by exact_mod_cast hm1) (by exact_mod_cast hm2)]
  have hlp_eq : leapIndicator (r : ℤ) =
      if decide ((4 ∣ (r : ℤ)) ∧ (¬(100 ∣ (r : ℤ)) ∨ (400 ∣ (r : ℤ)))) then 1 else 0 := by
    by_cases hly : IsLeapYear (r : ℤ)
    · rw [leapIndicator_of_isLeapYear hly]
      rw [isLeapYear_def] at hly
      simp [hly]
    · rw [leapIndicator_of_not_isLeapYear hly]
      rw [isLeapYear_def] at hly
      simp [hly]
  have hdec_eq : decide (IsLeapYear (r : ℤ)) =
      decide ((4 ∣ (r : ℤ)) ∧ (¬(100 ∣ (r : ℤ)) ∨ (400 ∣ (r : ℤ)))) := by
    by_cases hly : IsLeapYear (r : ℤ)
    · have h1 : decide (IsLeapYear (r : ℤ)) = true := decide_eq_true hly
      rw [isLeapYear_def] at hly
      rw [h1, decide_eq_true hly]
    · have h1 : decide (IsLeapYear (r : ℤ)) = false := decide_eq_false hly
      rw [isLeapYear_def] at hly
      rw [h1, decide_eq_false hly]
  rw [hlp_eq, hdec_eq]
  have hz : zellerDayOfWeek (r : ℤ) (mn : ℤ) d = (zellerDayOfWeek (r : ℤ) (mn : ℤ) 0 + d) % 7 := by
    dsimp only [zellerDayOfWeek]
    split_ifs <;> omega
  rw [hz]
  omega

/-- Section 4.1 (`November 9, 1989: The Fall of the Berlin Wall`): `l(1989) = 0`,
`L(1989) = 99`, `D(1989, 11, 9) = 313`, and `W(1989, 11, 9) = 3` (`Thursday`). -/
theorem example_berlin_wall_1989_11_09 :
    leapIndicator 1989 = 0 ∧
      leapYearsSinceEpoch 1989 = 99 ∧
      dayOfYear 1989 11 9 = 313 ∧
      dayOfWeekSimplified 1989 11 9 = 3 ∧
      weekdayOfDate 1989 11 9 = .thursday := by
  have h1989 : ¬IsLeapYear 1989 := by rw [isLeapYear_def]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact leapIndicator_of_not_isLeapYear h1989
  · rw [leapYearsSinceEpoch_def, leapIndicator_of_not_isLeapYear h1989]; norm_num
  · rw [dayOfYear_def, leapIndicator_of_not_isLeapYear h1989]; norm_num
  · unfold dayOfWeekSimplified; rw [leapIndicator_of_not_isLeapYear h1989]; norm_num
  · unfold weekdayOfDate dayOfWeekZMod7 dayOfWeekSimplified
    rw [leapIndicator_of_not_isLeapYear h1989]
    norm_num
    decide

/-- Section 4.2 (`July 26, 2024: The Paris 2024 Summer Olympics Opening Ceremony`):
`l(2024) = 1`, `L(2024) = 107`, `D(2024, 7, 26) = 208`, the unreduced sum equals `161648`,
and `W(2024, 7, 26) = 4` (`Friday`). -/
theorem example_paris_olympics_2024_07_26 :
    leapIndicator 2024 = 1 ∧
      leapYearsSinceEpoch 2024 = 107 ∧
      dayOfYear 2024 7 26 = 208 ∧
      4 + 365 * (2024 - 1582) - 1 + leapYearsSinceEpoch 2024 + dayOfYear 2024 7 26 = 161648 ∧
      dayOfWeekSimplified 2024 7 26 = 4 ∧
      weekdayOfDate 2024 7 26 = .friday := by
  have h2024 : IsLeapYear 2024 := by rw [isLeapYear_def]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact leapIndicator_of_isLeapYear h2024
  · rw [leapYearsSinceEpoch_def, leapIndicator_of_isLeapYear h2024]; norm_num
  · rw [dayOfYear_def, leapIndicator_of_isLeapYear h2024]; norm_num
  · rw [leapYearsSinceEpoch_def, dayOfYear_def, leapIndicator_of_isLeapYear h2024]; norm_num
  · unfold dayOfWeekSimplified; rw [leapIndicator_of_isLeapYear h2024]; norm_num
  · unfold weekdayOfDate dayOfWeekZMod7 dayOfWeekSimplified
    rw [leapIndicator_of_isLeapYear h2024]
    norm_num
    decide

end Papers.arxiv_2511_00082
