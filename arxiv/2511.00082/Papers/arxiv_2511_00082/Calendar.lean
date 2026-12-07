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

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gregorian Calendar Conventions, Leap Years, and Serial Day Counting

This module formalizes the foundational Gregorian calendar definitions, conventions, and epoch
serial-day arithmetic used in Sections 1 and 3 of Bryce Iversen's *Using Simple Linear Models with
Truncation to Determine the Gregorian Day of the Week* (`arXiv:2511.00082v2`).

## Main declarations

- `Weekday`, `Month`: Days of the week (`Monday = 0` through `Sunday = 6`, equipped with an
  explicit equivalence `weekdayEquivZMod7 : Weekday ≃ ZMod 7`) and months of the year
  (`January = 1` through `December = 12`).
- `epochYear`, `epochMonth`, `epochDay`, `epochWeekday`: Constants for the Gregorian calendar
  epoch Friday, October 15, 1582 (`1582-10-15`, weekday code `4`).
- `IsLeapYear`, `leapIndicator`: The Gregorian leap-year condition and its `{0, 1}` indicator `l(y)`
  from Equation (2).
- `daysInMonth`, `daysInYear`, `IsValidGregorianDate`, `IsPostEpochDate`: Valid calendar dates
  and month/year lengths.
- `nextGregorianDate`, `elapsedDaysSinceEpoch`: One-day advancement on valid Gregorian dates and
  the signed count of elapsed days since `1582-10-15`.

## Source correspondence

- Section 1 (`Introduction`, lines 38–40): ISO 8601 week ordering with `Monday = 0` to `Sunday = 6`,
  month numbering `1..12`, and Gregorian epoch `1582-10-15`.
- Section 3 (`The Formula`, lines 50–70) and Section 3.1 (`Counting Leap Years`, Eq. (2)
  `\label{equation:is-leap-year}`, lines 75–82): Leap-year indicator `l(y)` and epoch constants.

## Formalization Notes

- Equations (2) and (10) print `(y \mid 4) \land (y \nmid 100 \lor y \mid 400)` with reversed
  divisibility operand order; following the prose in Section 1 and worked examples in Section 4,
  `IsLeapYear y` is defined via standard divisibility `(4 ∣ y) ∧ (¬(100 ∣ y) ∨ (400 ∣ y))`.
-/

public section

namespace Papers.arxiv_2511_00082

/-- Days of the week ordered Monday through Sunday, matching Section 1 (`Monday = 0` to
`Sunday = 6`). -/
inductive Weekday : Type
  | monday
  | tuesday
  | wednesday
  | thursday
  | friday
  | saturday
  | sunday
  deriving DecidableEq, Repr

/-- Numerical code `0..6` assigned to a `Weekday` (`Monday = 0`, ..., `Sunday = 6`). -/
@[expose] def Weekday.toInt : Weekday → ℤ
  | .monday => 0
  | .tuesday => 1
  | .wednesday => 2
  | .thursday => 3
  | .friday => 4
  | .saturday => 5
  | .sunday => 6

/-- Convert a residue class in `ZMod 7` to the corresponding `Weekday`. -/
@[expose] def Weekday.ofZMod7 (z : ZMod 7) : Weekday :=
  match z.val with
  | 0 => .monday
  | 1 => .tuesday
  | 2 => .wednesday
  | 3 => .thursday
  | 4 => .friday
  | 5 => .saturday
  | _ => .sunday

/-- Equivalence between `Weekday` and `ZMod 7` sending `Monday ↦ 0`, ..., `Sunday ↦ 6`. -/
@[expose] def weekdayEquivZMod7 : Weekday ≃ ZMod 7 where
  toFun w := (w.toInt : ZMod 7)
  invFun := Weekday.ofZMod7
  left_inv w := by cases w <;> rfl
  right_inv z := by
    fin_cases z <;> rfl

@[simp]
theorem weekdayEquivZMod7_apply (w : Weekday) : weekdayEquivZMod7 w = (w.toInt : ZMod 7) := by
  simp [weekdayEquivZMod7]

@[simp]
theorem weekdayEquivZMod7_symm_apply (z : ZMod 7) :
    weekdayEquivZMod7.symm z = Weekday.ofZMod7 z := by
  simp [weekdayEquivZMod7]

/-- Months of the Gregorian year (`January = 1` through `December = 12`). -/
inductive Month : Type
  | january
  | february
  | march
  | april
  | may
  | june
  | july
  | august
  | september
  | october
  | november
  | december
  deriving DecidableEq, Repr

/-- Numerical month code `1..12` assigned to a `Month` (`January = 1`, ..., `December = 12`). -/
def Month.toInt : Month → ℤ
  | .january => 1
  | .february => 2
  | .march => 3
  | .april => 4
  | .may => 5
  | .june => 6
  | .july => 7
  | .august => 8
  | .september => 9
  | .october => 10
  | .november => 11
  | .december => 12

/-- Gregorian epoch year `E_y = 1582`. -/
def epochYear : ℤ := 1582

theorem epochYear_eq : epochYear = 1582 := by unfold epochYear; rfl

/-- Gregorian epoch month (`October = 10`). -/
def epochMonth : ℤ := 10

/-- Gregorian epoch day of month (`15`). -/
def epochDay : ℤ := 15

/-- Gregorian epoch day of the week `E_w = 4` (`Friday`) in `ZMod 7`. -/
def epochWeekday : ZMod 7 := 4

theorem epochWeekday_eq : epochWeekday = 4 := by unfold epochWeekday; rfl

/-- Gregorian epoch day of the week `E_w = 4` (`Friday`) as an integer in `0..6`. -/
def epochWeekdayInt : ℤ := 4

theorem epochWeekdayInt_eq : epochWeekdayInt = 4 := by unfold epochWeekdayInt; rfl

/-- A year `y : ℤ` is a Gregorian leap year iff it is divisible by `4`, except centurial years
divisible by `100` which must also be divisible by `400`. -/
def IsLeapYear (y : ℤ) : Prop :=
  (4 ∣ y) ∧ (¬(100 ∣ y) ∨ (400 ∣ y))

instance instDecidablePredIsLeapYear : DecidablePred IsLeapYear := fun y =>
  inferInstanceAs (Decidable ((4 ∣ y) ∧ (¬(100 ∣ y) ∨ (400 ∣ y))))

theorem isLeapYear_def (y : ℤ) :
    IsLeapYear y ↔ (4 ∣ y) ∧ (¬(100 ∣ y) ∨ (400 ∣ y)) := by
  unfold IsLeapYear
  rfl

/-- Indicator function `l(y) ∈ {0, 1}` returning `1` when `y` is a Gregorian leap year and `0`
otherwise (Equation (2)). -/
def leapIndicator (y : ℤ) : ℤ :=
  if IsLeapYear y then 1 else 0

theorem leapIndicator_def (y : ℤ) :
    leapIndicator y = if IsLeapYear y then 1 else 0 := by
  unfold leapIndicator
  rfl

@[simp]
theorem leapIndicator_of_isLeapYear {y : ℤ} (hy : IsLeapYear y) :
    leapIndicator y = 1 := by
  simp [leapIndicator, hy]

@[simp]
theorem leapIndicator_of_not_isLeapYear {y : ℤ} (hy : ¬IsLeapYear y) :
    leapIndicator y = 0 := by
  simp [leapIndicator, hy]

theorem leapIndicator_nonneg (y : ℤ) : 0 ≤ leapIndicator y := by
  unfold leapIndicator
  split_ifs <;> omega

theorem leapIndicator_le_one (y : ℤ) : leapIndicator y ≤ 1 := by
  unfold leapIndicator
  split_ifs <;> omega

/-- Shifting any year by `400` preserves the Gregorian leap-year property. -/
theorem isLeapYear_add_400 (y : ℤ) : IsLeapYear (y + 400) ↔ IsLeapYear y := by
  unfold IsLeapYear
  have h4 : (4 : ℤ) ∣ y + 400 ↔ (4 : ℤ) ∣ y := by omega
  have h100 : (100 : ℤ) ∣ y + 400 ↔ (100 : ℤ) ∣ y := by omega
  have h400 : (400 : ℤ) ∣ y + 400 ↔ (400 : ℤ) ∣ y := by omega
  rw [h4, h100, h400]

@[simp]
theorem leapIndicator_add_400 (y : ℤ) : leapIndicator (y + 400) = leapIndicator y := by
  simp only [leapIndicator, isLeapYear_add_400]

/-- Number of days in month `m ∈ {1, ..., 12}` of Gregorian year `y` (totalized to `0` outside
`1 ≤ m ≤ 12`). -/
def daysInMonth (y m : ℤ) : ℤ :=
  if m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 8 ∨ m = 10 ∨ m = 12 then 31
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30
  else if m = 2 then 28 + leapIndicator y
  else 0

theorem daysInMonth_def (y m : ℤ) :
    daysInMonth y m =
      if m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 8 ∨ m = 10 ∨ m = 12 then 31
      else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30
      else if m = 2 then 28 + leapIndicator y
      else 0 := by
  unfold daysInMonth
  rfl

theorem daysInMonth_pos {y m : ℤ} (hm1 : 1 ≤ m) (hm2 : m ≤ 12) : 0 < daysInMonth y m := by
  have hleap := leapIndicator_nonneg y
  unfold daysInMonth
  split_ifs <;> omega

/-- Total number of days in Gregorian year `y` (`366` in a leap year, `365` otherwise). -/
def daysInYear (y : ℤ) : ℤ :=
  365 + leapIndicator y

theorem daysInYear_def (y : ℤ) : daysInYear y = 365 + leapIndicator y := by
  unfold daysInYear
  rfl

/-- Predicate stating that `(y, m, d)` is a valid proleptic Gregorian calendar date. -/
def IsValidGregorianDate (y m d : ℤ) : Prop :=
  1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth y m

theorem isValidGregorianDate_iff (y m d : ℤ) :
    IsValidGregorianDate y m d ↔ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth y m := by
  unfold IsValidGregorianDate
  rfl

/-- Predicate stating that `(y, m, d)` is a valid Gregorian date on or after the Gregorian
epoch `1582-10-15`. -/
def IsPostEpochDate (y m d : ℤ) : Prop :=
  IsValidGregorianDate y m d ∧
    (1582 < y ∨ (y = 1582 ∧ (10 < m ∨ (m = 10 ∧ 15 ≤ d))))

/-- Advance a valid Gregorian calendar date `(y, m, d)` by one calendar day. -/
def nextGregorianDate (ymd : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (y, m, d) := ymd
  if d < daysInMonth y m then (y, m, d + 1)
  else if m < 12 then (y, m + 1, 1)
  else (y + 1, 1, 1)

theorem nextGregorianDate_valid {y m d : ℤ} (h : IsValidGregorianDate y m d) :
    let (y', m', d') := nextGregorianDate (y, m, d)
    IsValidGregorianDate y' m' d' := by
  rcases h with ⟨hm1, hm2, hd1, hd2⟩
  dsimp only [nextGregorianDate]
  split_ifs with h1 h2 <;> dsimp only
  · exact ⟨hm1, hm2, by omega, by omega⟩
  · refine ⟨by omega, by omega, le_rfl, ?_⟩
    exact daysInMonth_pos (by omega) (by omega)
  · refine ⟨by omega, by omega, le_rfl, ?_⟩
    exact daysInMonth_pos (by omega) (by omega)

/-- Cumulative number of days in year `y` strictly before month `m` (`1 ≤ m ≤ 12`). -/
def daysBeforeMonth (y m : ℤ) : ℤ :=
  match m with
  | 1 => 0
  | 2 => 31
  | 3 => 59 + leapIndicator y
  | 4 => 90 + leapIndicator y
  | 5 => 120 + leapIndicator y
  | 6 => 151 + leapIndicator y
  | 7 => 181 + leapIndicator y
  | 8 => 212 + leapIndicator y
  | 9 => 243 + leapIndicator y
  | 10 => 273 + leapIndicator y
  | 11 => 304 + leapIndicator y
  | 12 => 334 + leapIndicator y
  | _ => 0

theorem daysBeforeMonth_def (y m : ℤ) :
    daysBeforeMonth y m =
      match m with
      | 1 => 0
      | 2 => 31
      | 3 => 59 + leapIndicator y
      | 4 => 90 + leapIndicator y
      | 5 => 120 + leapIndicator y
      | 6 => 151 + leapIndicator y
      | 7 => 181 + leapIndicator y
      | 8 => 212 + leapIndicator y
      | 9 => 243 + leapIndicator y
      | 10 => 273 + leapIndicator y
      | 11 => 304 + leapIndicator y
      | 12 => 334 + leapIndicator y
      | _ => 0 := by
  unfold daysBeforeMonth
  rfl

theorem daysBeforeMonth_add_daysInMonth {y m : ℤ} (hm1 : 1 ≤ m) (hm2 : m < 12) :
    daysBeforeMonth y m + daysInMonth y m = daysBeforeMonth y (m + 1) := by
  interval_cases m <;> simp [daysBeforeMonth, daysInMonth] <;> ring

theorem daysBeforeMonth_dec_add_daysInMonth (y : ℤ) :
    daysBeforeMonth y 12 + daysInMonth y 12 = daysInYear y := by
  simp [daysBeforeMonth, daysInMonth, daysInYear]
  ring

/-- Exact signed number of Gregorian leap years in the half-open interval between `1582` and `y`:
counts leap years in `[1582, y)` when `1582 ≤ y`, and negates the count in `[y, 1582)` when
`y < 1582`. -/
def signedLeapCountSinceEpoch (y : ℤ) : ℤ :=
  if 1582 ≤ y then
    ↑((Finset.Ico 1582 y).filter IsLeapYear).card
  else
    -↑((Finset.Ico y 1582).filter IsLeapYear).card

theorem signedLeapCountSinceEpoch_def (y : ℤ) :
    signedLeapCountSinceEpoch y =
      if 1582 ≤ y then
        ↑((Finset.Ico 1582 y).filter IsLeapYear).card
      else
        -↑((Finset.Ico y 1582).filter IsLeapYear).card := by
  unfold signedLeapCountSinceEpoch
  rfl

theorem signedLeapCountSinceEpoch_1582 : signedLeapCountSinceEpoch 1582 = 0 := by
  simp [signedLeapCountSinceEpoch]

theorem signedLeapCountSinceEpoch_succ (y : ℤ) :
    signedLeapCountSinceEpoch (y + 1) = signedLeapCountSinceEpoch y + leapIndicator y := by
  by_cases hy : 1582 ≤ y
  · have hy1 : 1582 ≤ y + 1 := by omega
    simp only [signedLeapCountSinceEpoch, hy, hy1, ↓reduceIte]
    have hIco : Finset.Ico 1582 (y + 1) = insert y (Finset.Ico 1582 y) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hy_not_mem : y ∉ Finset.Ico 1582 y := by simp
    rw [hIco, Finset.filter_insert]
    by_cases hly : IsLeapYear y
    · simp [hly, hy_not_mem]
    · simp [hly]
  · push Not at hy
    have hIco : Finset.Ico y 1582 = insert y (Finset.Ico (y + 1) 1582) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hy_not_mem : y ∉ Finset.Ico (y + 1) 1582 := by simp
    by_cases hy1 : 1582 ≤ y + 1
    · have hy_eq : y = 1581 := by omega
      subst hy_eq
      decide
    · simp only [signedLeapCountSinceEpoch, not_le.mpr hy, hy1, ↓reduceIte]
      rw [hIco, Finset.filter_insert]
      by_cases hly : IsLeapYear y
      · simp [hly, hy_not_mem]
      · simp [hly]

/-- Exact signed number of days elapsed since the Gregorian epoch `1582-10-15`. -/
def elapsedDaysSinceEpoch (y m d : ℤ) : ℤ :=
  365 * (y - 1582) + signedLeapCountSinceEpoch y + daysBeforeMonth y m + d - 288

theorem elapsedDaysSinceEpoch_def (y m d : ℤ) :
    elapsedDaysSinceEpoch y m d =
      365 * (y - 1582) + signedLeapCountSinceEpoch y + daysBeforeMonth y m + d - 288 := by
  unfold elapsedDaysSinceEpoch
  rfl

@[simp]
theorem elapsedDaysSinceEpoch_epoch : elapsedDaysSinceEpoch 1582 10 15 = 0 := by
  simp [elapsedDaysSinceEpoch, signedLeapCountSinceEpoch_1582, daysBeforeMonth,
    leapIndicator, IsLeapYear]

theorem elapsedDaysSinceEpoch_dec31_1582 : elapsedDaysSinceEpoch 1582 12 31 = 77 := by
  simp [elapsedDaysSinceEpoch, signedLeapCountSinceEpoch_1582, daysBeforeMonth,
    leapIndicator, IsLeapYear]

/-- Advancing a valid Gregorian date by one day increases `elapsedDaysSinceEpoch` by `1`. -/
theorem elapsedDaysSinceEpoch_nextGregorianDate {y m d : ℤ} (h : IsValidGregorianDate y m d) :
    let (y', m', d') := nextGregorianDate (y, m, d)
    elapsedDaysSinceEpoch y' m' d' = elapsedDaysSinceEpoch y m d + 1 := by
  rcases h with ⟨hm1, hm2, hd1, hd2⟩
  dsimp only [nextGregorianDate]
  split_ifs with h1 h2 <;> dsimp only
  · simp only [elapsedDaysSinceEpoch]
    ring
  · have hd_eq : d = daysInMonth y m := by omega
    simp only [elapsedDaysSinceEpoch, hd_eq]
    have hbm := daysBeforeMonth_add_daysInMonth (y := y) hm1 h2
    linarith
  · have hd_eq : d = daysInMonth y m := by omega
    have hm_eq : m = 12 := by omega
    subst hm_eq
    simp only [elapsedDaysSinceEpoch, hd_eq, signedLeapCountSinceEpoch_succ, daysBeforeMonth,
      daysInMonth]
    norm_num
    ring

end Papers.arxiv_2511_00082
