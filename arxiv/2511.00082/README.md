# Formalization of *Using Simple Linear Models with Truncation to Determine the Gregorian Day of the Week* (`arXiv:2511.00082v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Bryce Iversen's preprint *Using Simple Linear Models with Truncation to Determine the Gregorian Day of the Week* (`arXiv:2511.00082v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source of Bryce Iversen, *Using Simple Linear Models with Truncation to Determine the Gregorian Day of the Week*, `arXiv:2511.00082v2`. Every discrepancy is a minor typographical slip whose intended mathematical meaning is clear from surrounding prose and tables; the main algorithm and closed-form weekday formula hold without exception for all valid Gregorian dates.

### 1. Reversed Divisibility Operand Order in Equations (2) and (10)

- **Source location**: Section 3.1, Equation (2) (`\label{equation:is-leap-year}`, line 79) and Section 3.3, Equation (10) (`\label{equation:unsimplified-formula}`, line 243).
- **Note**: Both equations print
  $$l(y) = \begin{cases} 1 & \text{if } (y \mid 4) \land (y \nmid 100 \lor y \mid 400) \\ 0 & \text{otherwise.} \end{cases}$$
  Under standard mathematical notation (`a \mid b` meaning "`a` divides `b`"), `y \mid 4` requires `y` to divide `4`, which holds for `y = 1, 2, 4` rather than years divisible by `4`. Section 1 (line 38, *"a leap year occurs on years divisible by four--except for years divisible by 100 ... divisible by 400"*) and the worked examples in Section 4 (`l(1989) = 0`, `l(2024) = 1`, lines 265 and 301) confirm the intended condition `(4 \mid y) \land (100 \nmid y \lor 400 \mid y)`.
- **Formalization resolution**: `IsLeapYear` in [`Calendar.lean`](Papers/arxiv_2511_00082/Calendar.lean) is defined using standard divisibility `(4 ∣ y) ∧ (¬(100 ∣ y) ∨ (400 ∣ y))`.

### 2. Intercept Typo in Equation (7) (`-655/22` vs. `-665/22`)

- **Source location**: Section 3.2, Equation (7) (`\label{equation:initial-day-of-the-year-model}`, line 153) and Table 1 (`\label{table:initial-day-of-the-year-model-table}`, lines 165–187).
- **Note**: Equation (7) prints the Ordinary Least Squares regression line on the 12-month non-leap first-day-of-month dataset `(m, y_m)_{m=1}^{12}` with `y = [1, 32, 60, 91, 121, 152, 182, 213, 244, 274, 305, 335]` as
  $$\widehat{\text{Day of the Year}} = \frac{4350(\text{Month})}{143} - \frac{655}{22}.$$
  Computing the exact OLS intercept from $\bar{x} = 13/2$, $\bar{y} = 335/2$, and slope $b = 4350/143$ yields
  $$a = \bar{y} - b\bar{x} = \frac{335}{2} - \frac{4350}{143}\cdot\frac{13}{2} = \frac{3685 - 4350}{22} = -\frac{665}{22} \approx -30.2273$$
  rather than $-655/22 \approx -29.7727$. Every numerical prediction, residual, and rounded integer in Table 1 (e.g., for $m = 1$: $4350/143 - 665/22 \approx 0.1923 \approx 0.2$, rounding to $0$ with error $1$, whereas $4350/143 - 655/22 \approx 0.6469$, which would round to $1$ with error $0$) was computed using the exact intercept $-665/22$.
- **Formalization resolution**: [`LinearRegression.lean`](Papers/arxiv_2511_00082/LinearRegression.lean) proves `ols_allMonths_exact` with the exact OLS intercept `-665 / 22` and verifies all 12 rows of Table 1 (`table1_rounded_errors`).

### 3. Intermediate Arithmetic Typo in the July 26, 2024 Worked Example

- **Source location**: Section 4.2 (`July 26, 2024: The Paris 2024 Summer Olympics Opening Ceremony`, lines 327–330).
- **Note**: Line 327 writes `[365(442) + 3 + 107 + 208] (mod 7)` and line 328 simplifies this to `[161330 + 318] (mod 7)`, which equals `161648 (mod 7)`. Line 329 prints `[161647] (mod 7)` (off by `1`, and `161647 ≡ 3 (mod 7)` rather than `4`), while line 330 states the final result `W(2024, 7, 26) = 4` (`Friday`), which is the true value of `161648 mod 7`.
- **Formalization resolution**: `example_paris_olympics_2024_07_26` in [`DayOfWeek.lean`](Papers/arxiv_2511_00082/DayOfWeek.lean) verifies both the exact unreduced sum `161648` and the reduced day of the week `W(2024, 7, 26) = 4` (`Weekday.friday`).

## Source & Attribution

- **Title**: *Using Simple Linear Models with Truncation to Determine the Gregorian Day of the Week*
- **Author(s)**: Bryce Iversen
- **Copyright**: Copyright © 2025 Bryce Iversen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00082 (`arXiv:2511.00082v2`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalized Results

All definitions, Ordinary Least Squares (OLS) linear models, truncation/floor identities, modular weekday congruences, and worked examples from `arXiv:2511.00082v2` are formalized and verified unconditionally under standard Lean axioms:

- **Gregorian Calendar Conventions & Epoch Serial Days** ([`Calendar.lean`](Papers/arxiv_2511_00082/Calendar.lean)):
  - `Weekday` (`Monday = 0` through `Sunday = 6`, equipped with `weekdayEquivZMod7 : Weekday ≃ ZMod 7`) and `Month` (`January = 1` through `December = 12`).
  - Gregorian epoch constants (`1582-10-15`, `E_y = 1582`, `E_w = 4` = Friday), leap-year predicate `IsLeapYear`, leap-year indicator `l(y) ∈ {0, 1}` (Equation (2)), month/year day counts (`daysInMonth`, `daysInYear`), valid date predicates (`IsValidGregorianDate`, `IsPostEpochDate`), one-day advancement `nextGregorianDate`, and exact signed elapsed days since epoch `elapsedDaysSinceEpoch`.
- **Ordinary Least Squares Linear Models** ([`LinearRegression.lean`](Papers/arxiv_2511_00082/LinearRegression.lean)):
  - General 1D Ordinary Least Squares formulas (`olsSlope`, `olsIntercept`, `olsResidualSq`) over a `LinearOrderedField` and global residual-sum-of-squares optimality (`olsResidualSq_ge`).
  - Exact rational OLS derivations for:
    1. Back-dated leap years `1200..1296` (`slope = 1/4`, `intercept = -300`, `RSS = 0`, Equation (3));
    2. All-12-months non-leap day-of-year data (`slope = 4350/143`, `intercept = -665/22`, Equation (7) and all 12 rows of Table 1);
    3. March–December (`m = 3..12`) non-leap day-of-year data (`slope = 1009/33`, `intercept = -1739/55`, Equation (8) and all 12 rows of Table 2, showing zero rounded error on `m = 3..12` and error `2` on `m = 1, 2`).
- **Cumulative Leap-Year Formula `L(y)`** ([`LeapYears.lean`](Papers/arxiv_2511_00082/LeapYears.lean)):
  - Equivalence between the unsimplified Equation (4) (`leapYearsUnsimplified`) and simplified Equation (5) (`leapYearsSinceEpoch`) for all `y : ℤ`.
  - Exact combinatorial equivalence (`leapYearsSinceEpoch_eq_signedLeapCountSinceEpoch` and `leapYearsSinceEpoch_eq_card`) proving `L(y)` counts the exact number of Gregorian leap years in `[1582, y - 1]` for all `y ≥ 1582` (and signed leap years for all `y : ℤ`), along with the `92` leap-year offset between `1200` and `1582` and `400`-year increment `L(y + 400) = L(y) + 97`.
- **Day-of-Year Formula `D(y, m, d)`** ([`DayOfYear.lean`](Papers/arxiv_2511_00082/DayOfYear.lean)):
  - Rounding identity `⌊1009 m / 33 - 1739 / 55 + l(y) + 1/2⌋ = ⌊1009 m / 33 - 3423 / 110 + l(y)⌋` (Equation (9)) and January/February step-function evaluation `⌊6/5 - m/10⌋ = if m ≤ 2 then 1 else 0`.
  - Exactness theorem (`dayOfYear_eq_daysBeforeMonth_add_day`) proving `D(y, m, d) = daysBeforeMonth y m + d` (Equation (6)) for every year `y : ℤ` and every month `1 ≤ m ≤ 12`.
- **Day-of-the-Week Formula `W(y, m, d)` & Worked Examples** ([`DayOfWeek.lean`](Papers/arxiv_2511_00082/DayOfWeek.lean)):
  - Algebraic equivalence between Equation (10) (`dayOfWeekUnsimplified`) and Equation (11) (`dayOfWeekSimplified`) for all `y m d : ℤ`.
  - Epoch and year-start calibrations (`1582-10-15` Friday, `1582-12-31` Friday, `1582-01-01` Friday, `1583-01-01` Saturday, `1584-01-01` Sunday).
  - Universal correctness (`dayOfWeekSimplified_eq_epoch_add_elapsedDays` and `dayOfWeekZMod7_eq_epoch_add_elapsedDays`): for every valid Gregorian date `(y, m, d)`, `W(y, m, d)` agrees with `(4 + elapsedDaysSinceEpoch y m d) mod 7`, advances by `1 mod 7` per calendar day (`dayOfWeekZMod7_nextGregorianDate`), has period `400` years (`dayOfWeekSimplified_add_400`), and agrees with Zeller's congruence (`dayOfWeekSimplified_eq_zeller`).
  - Formal verification of the two worked examples in Section 4: November 9, 1989 (`Thursday = 3`, `example_berlin_wall_1989_11_09`) and July 26, 2024 (`Friday = 4`, `example_paris_olympics_2024_07_26`).
- **Root Export** ([`../arxiv-2511.00082.lean`](Papers/arxiv_2511_00082/)): Publicly re-exports all submodules.

See `## Formalization Notes` for three minor typographical discrepancies noted in `arXiv:2511.00082v2`.
