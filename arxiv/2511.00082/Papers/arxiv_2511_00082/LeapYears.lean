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
# Cumulative Leap-Year Formula `L(y)` Since the Gregorian Epoch

This module formalizes Section 3.1 (`Counting Leap Years`, Equations (4) and (5)) of Bryce
Iversen's *Using Simple Linear Models with Truncation to Determine the Gregorian Day of the Week*
(`arXiv:2511.00082v2`).

## Main declarations

- `leapYearsUnsimplified`: The unsimplified cumulative leap-year formula (Equation (4)) derived
  from the 1200 back-dated baseline,
  centurial corrections, and the `92` leap years between `1200` and `1582`.
- `leapYearsSinceEpoch`: The simplified cumulative leap-year formula `L(y)` (Equation (5)).
- `leapYearsUnsimplified_eq_leapYearsSinceEpoch`: Algebraic proof that Equation (4) equals
  Equation (5) for every integer year `y : ℤ`.
- `leapYearsSinceEpoch_eq_signedLeapCountSinceEpoch`: Exact combinatorial theorem proving that
  `L(y)` equals the exact signed count of Gregorian leap years between `1582` and `y` (and in
  particular `((Finset.Ico 1582 y).filter IsLeapYear).card` for all `y ≥ 1582`).

## Source correspondence

- Section 3.1 (`Counting Leap Years`, lines 120–138): Epoch leap-year offset `92` between `1200`
  and `1582`, Equation (4), and Equation (5).
-/

public section

namespace Papers.arxiv_2511_00082

/-- Unsimplified cumulative leap-year formula since `1582` (Equation (4)). -/
def leapYearsUnsimplified (y : ℤ) : ℤ :=
  ⌊(y : ℚ) / 4⌋ - 300 - ⌊((y - 1200 : ℤ) : ℚ) / 100⌋ + ⌊((y - 1200 : ℤ) : ℚ) / 400⌋ -
    92 - leapIndicator y

/-- Simplified cumulative leap-year formula `L(y)` counting Gregorian leap years strictly before
year `y` relative to the `1582` epoch (Equation (5)). -/
def leapYearsSinceEpoch (y : ℤ) : ℤ :=
  ⌊(y : ℚ) / 4⌋ - ⌊(y : ℚ) / 100⌋ + ⌊(y : ℚ) / 400⌋ - 383 - leapIndicator y

/-- Definitional expansion of `leapYearsSinceEpoch`. -/
theorem leapYearsSinceEpoch_def (y : ℤ) :
    leapYearsSinceEpoch y =
      ⌊(y : ℚ) / 4⌋ - ⌊(y : ℚ) / 100⌋ + ⌊(y : ℚ) / 400⌋ - 383 - leapIndicator y := by
  unfold leapYearsSinceEpoch
  rfl

/-- Equivalence of Equation (4) (`leapYearsUnsimplified`) and Equation (5)
(`leapYearsSinceEpoch`) for all integer years `y : ℤ`. -/
theorem leapYearsUnsimplified_eq_leapYearsSinceEpoch (y : ℤ) :
    leapYearsUnsimplified y = leapYearsSinceEpoch y := by
  unfold leapYearsUnsimplified leapYearsSinceEpoch
  have h100 : ((y - 1200 : ℤ) : ℚ) / 100 = (y : ℚ) / 100 + (-12 : ℤ) := by
    push_cast
    ring
  have h400 : ((y - 1200 : ℤ) : ℚ) / 400 = (y : ℚ) / 400 + (-3 : ℤ) := by
    push_cast
    ring
  rw [h100, h400, Int.floor_add_intCast, Int.floor_add_intCast]
  ring

private theorem floor_rat_div_eq_ediv (y : ℤ) {k : ℤ} (hk : 0 < k) :
    ⌊(y : ℚ) / (k : ℚ)⌋ = y / k := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Int.cast_pos.mpr hk
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hkQ]
    exact_mod_cast Int.ediv_mul_le y (ne_of_gt hk)
  · rw [div_lt_iff₀ hkQ]
    exact_mod_cast Int.lt_ediv_add_one_mul_self y hk

/-- Integer-division form of `leapYearsSinceEpoch`. -/
theorem leapYearsSinceEpoch_eq_ediv (y : ℤ) :
    leapYearsSinceEpoch y = y / 4 - y / 100 + y / 400 - 383 - leapIndicator y := by
  unfold leapYearsSinceEpoch
  have h4 : (4 : ℚ) = ((4 : ℤ) : ℚ) := by norm_num
  have h100 : (100 : ℚ) = ((100 : ℤ) : ℚ) := by norm_num
  have h400 : (400 : ℚ) = ((400 : ℤ) : ℚ) := by norm_num
  rw [h4, h100, h400, floor_rat_div_eq_ediv y (by omega), floor_rat_div_eq_ediv y (by omega),
    floor_rat_div_eq_ediv y (by omega)]

/-- Value of `L(1582)` at the Gregorian epoch year (`0`). -/
@[simp]
theorem leapYearsSinceEpoch_1582 : leapYearsSinceEpoch 1582 = 0 := by
  have h1582 : ¬IsLeapYear 1582 := by
    rw [isLeapYear_def]
    omega
  unfold leapYearsSinceEpoch
  rw [leapIndicator_of_not_isLeapYear h1582]
  norm_num

/-- Advancing the year from `y` to `y + 1` increases `L(y)` by `l(y)`. -/
theorem leapYearsSinceEpoch_succ (y : ℤ) :
    leapYearsSinceEpoch (y + 1) = leapYearsSinceEpoch y + leapIndicator y := by
  rw [leapYearsSinceEpoch_eq_ediv (y + 1), leapYearsSinceEpoch_eq_ediv y]
  have hd4 : (y + 1) / 4 - y / 4 = if (4 : ℤ) ∣ y + 1 then 1 else 0 := by omega
  have hd100 : (y + 1) / 100 - y / 100 = if (100 : ℤ) ∣ y + 1 then 1 else 0 := by omega
  have hd400 : (y + 1) / 400 - y / 400 = if (400 : ℤ) ∣ y + 1 then 1 else 0 := by omega
  have hl : (if (4 : ℤ) ∣ y + 1 then (1 : ℤ) else 0) -
      (if (100 : ℤ) ∣ y + 1 then 1 else 0) +
      (if (400 : ℤ) ∣ y + 1 then 1 else 0) = leapIndicator (y + 1) := by
    by_cases hly : IsLeapYear (y + 1)
    · rw [leapIndicator_of_isLeapYear hly]
      rw [isLeapYear_def] at hly
      split_ifs <;> omega
    · rw [leapIndicator_of_not_isLeapYear hly]
      rw [isLeapYear_def] at hly
      split_ifs <;> omega
  linarith

/-- Exact combinatorial equivalence: for every integer year `y : ℤ`, `L(y)` equals the exact
signed number of Gregorian leap years between `1582` and `y`. -/
theorem leapYearsSinceEpoch_eq_signedLeapCountSinceEpoch (y : ℤ) :
    leapYearsSinceEpoch y = signedLeapCountSinceEpoch y := by
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (y - 1582)
  · have hy : y = 1582 + (k : ℤ) := by omega
    rw [hy]
    clear hy hk y
    induction k with
    | zero =>
      simp [leapYearsSinceEpoch_1582, signedLeapCountSinceEpoch_1582]
    | succ n ih =>
      have hcast : (1582 : ℤ) + ↑(n + 1) = (1582 + ↑n) + 1 := by push_cast; ring
      rw [hcast, leapYearsSinceEpoch_succ, signedLeapCountSinceEpoch_succ, ih]
  · have hy : y = 1582 - (k : ℤ) := by omega
    rw [hy]
    clear hy hk y
    induction k with
    | zero =>
      simp [leapYearsSinceEpoch_1582, signedLeapCountSinceEpoch_1582]
    | succ n ih =>
      have hcast : (1582 : ℤ) - ↑n = (1582 - ↑(n + 1)) + 1 := by push_cast; ring
      have h1 := leapYearsSinceEpoch_succ (1582 - ↑(n + 1))
      have h2 := signedLeapCountSinceEpoch_succ (1582 - ↑(n + 1))
      rw [← hcast] at h1 h2
      linarith

/-- For every year `y ≥ 1582`, `L(y)` equals the cardinality of Gregorian leap years in
`[1582, y - 1]`. -/
theorem leapYearsSinceEpoch_eq_card {y : ℤ} (hy : 1582 ≤ y) :
    leapYearsSinceEpoch y = ↑((Finset.Ico 1582 y).filter IsLeapYear).card := by
  rw [leapYearsSinceEpoch_eq_signedLeapCountSinceEpoch]
  simp [signedLeapCountSinceEpoch_def, hy]

/-- Verification of the Section 3.1 epoch offset: there are `92` Gregorian leap years strictly
after `1200` and before `1582` (`1204, 1208, ..., 1580`). -/
theorem leapYears_1200_to_1582 :
    ((Finset.Ioc 1200 1582).filter IsLeapYear).card = 92 := by
  decide

/-- Across any 400-year Gregorian cycle, `L(y + 400) = L(y) + 97`. -/
theorem leapYearsSinceEpoch_add_400 (y : ℤ) :
    leapYearsSinceEpoch (y + 400) = leapYearsSinceEpoch y + 97 := by
  rw [leapYearsSinceEpoch_eq_ediv (y + 400), leapYearsSinceEpoch_eq_ediv y,
    leapIndicator_add_400]
  omega

end Papers.arxiv_2511_00082
