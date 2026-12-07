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

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordinary Least Squares Linear Models for Gregorian Calendar Quantities

This module formalizes the Ordinary Least Squares (OLS) simple linear regression derivations and
tables in Sections 2, 3.1, and 3.2 of Bryce Iversen's *Using Simple Linear Models with Truncation
to Determine the Gregorian Day of the Week* (`arXiv:2511.00082v2`).

## Main declarations

- `olsMean`, `olsSxx`, `olsSxy`, `olsSlope`, `olsIntercept`, `olsResidualSq`: Exact 1D Ordinary
  Least Squares regression formulas over an ordered field and the quadratic optimality theorem
  `olsResidualSq_ge` showing `(olsSlope xs ys, olsIntercept xs ys)` uniquely minimizes the
  residual sum of squares.
- `leapYears1200DataX`, `leapYears1200DataY`: The 25-point dataset of back-dated leap years
  `1200, 1204, ..., 1296` from Section 3.1, proving exact OLS slope `1 / 4`, intercept `-300`,
  and zero residual error (Equation (3)).
- `allMonthsDataX`, `allMonthsDataY`: The 12-month non-leap first-day-of-month dataset from
  Section 3.2, proving exact OLS slope `4350 / 143`, exact OLS intercept `-665 / 22`, and
  verifying all 12 rows of Table 1.
- `marToDecDataX`, `marToDecDataY`: The 10-month (March–December) non-leap dataset from
  Section 3.2, proving exact OLS slope `1009 / 33`, exact OLS intercept `-1739 / 55` (Equation
  (8)), zero rounded error on months `3..12`, and error `2` on months `1..2` (Table 2).

## Source correspondence

- Section 2 (`Methods`, line 44): Ordinary Least Squares (OLS) closed-form linear equations.
- Section 3.1 (`Counting Leap Years`, Eq. (3) `\label{equation:initial-leap-years-model}`, lines
  86–101): OLS fit `y / 4 - 300` on `1200..1296` and local fits `y / 4 - 303`, `y / 4 - 304`.
- Section 3.2 (`Counting the number of days into a year`, Eq. (7), Table 1, Eq. (8), Table 2,
  lines 149–218): Initial 12-month and revised 10-month OLS day-of-year models.

## Formalization Notes

- Equation (7) (`\label{equation:initial-day-of-the-year-model}`, line 153) prints the intercept as
  `-655 / 22`, whereas the exact OLS intercept for the 12-month dataset `[1, 32, 60, ..., 335]`
  (and the value used to compute every entry of Table 1) is `-665 / 22`.
-/

public section

namespace Papers.arxiv_2511_00082

section OLS

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Sample arithmetic mean of a non-empty list over an ordered field. -/
def olsMean (xs : List K) : K :=
  xs.sum / (xs.length : K)

/-- Centered sum of squared predictor deviations `∑ (x_i - x̄)^2`. -/
def olsSxx (xs : List K) : K :=
  (xs.map fun x => (x - olsMean xs) ^ 2).sum

/-- Centered cross-product sum `∑ (x_i - x̄)(y_i - ȳ)`. -/
def olsSxy (xs ys : List K) : K :=
  ((xs.zip ys).map fun p => (p.1 - olsMean xs) * (p.2 - olsMean ys)).sum

/-- Ordinary Least Squares slope `b = S_xy / S_xx`. -/
def olsSlope (xs ys : List K) : K :=
  olsSxy xs ys / olsSxx xs

/-- Ordinary Least Squares intercept `a = ȳ - b x̄`. -/
def olsIntercept (xs ys : List K) : K :=
  olsMean ys - olsSlope xs ys * olsMean xs

/-- Residual sum of squares `∑ (y_i - (b x_i + a))^2` for candidate slope `b` and intercept `a`. -/
def olsResidualSq (xs ys : List K) (b a : K) : K :=
  ((xs.zip ys).map fun p => (p.2 - (b * p.1 + a)) ^ 2).sum

private theorem sum_map_sub_mean (xs : List K) (hne : xs ≠ []) :
    (xs.map fun x => x - olsMean xs).sum = 0 := by
  have hlen0 : xs.length ≠ 0 := by
    intro h
    exact hne (List.length_eq_zero_iff.mp h)
  have hlen : (xs.length : K) ≠ 0 := Nat.cast_ne_zero.mpr hlen0
  have hmap : ∀ l : List K, (l.map fun z => z - olsMean xs).sum =
      l.sum - (l.length : K) * olsMean xs := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ihl =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [ihl]
      ring
  rw [hmap xs, olsMean]
  field_simp [hlen]
  ring

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_zip_map_snd {α β γ : Type*} [AddCommMonoid γ] (xs : List α) (ys : List β)
    (hlen : xs.length = ys.length) (f : β → γ) :
    ((xs.zip ys).map fun p => f p.2).sum = (ys.map f).sum := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [ih ys hlen]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_zip_map_fst {α β γ : Type*} [AddCommMonoid γ] (xs : List α) (ys : List β)
    (hlen : xs.length = ys.length) (f : α → γ) :
    ((xs.zip ys).map fun p => f p.1).sum = (xs.map f).sum := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [ih ys hlen]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_zip_const_left_aux (xs ys : List K) (hlen : xs.length = ys.length) (c m : K) :
    ((xs.zip ys).map fun p => c * (p.2 - m)).sum =
      c * (ys.map fun y => y - m).sum := by
  rw [sum_zip_map_snd xs ys hlen (fun y => c * (y - m))]
  clear hlen xs
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_zip_const_right_aux (xs ys : List K) (hlen : xs.length = ys.length) (c m : K) :
    ((xs.zip ys).map fun p => (p.1 - m) * c).sum =
      (xs.map fun x => x - m).sum * c := by
  rw [sum_zip_map_fst xs ys hlen (fun x => (x - m) * c)]
  clear hlen ys
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_zip_sq_left_aux (xs ys : List K) (hlen : xs.length = ys.length) (m : K) :
    ((xs.zip ys).map fun p => (p.1 - m) ^ 2).sum =
      (xs.map fun x => (x - m) ^ 2).sum :=
  sum_zip_map_fst xs ys hlen (fun x => (x - m) ^ 2)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_zip_const_sq (xs ys : List K) (hlen : xs.length = ys.length) (c : K) :
    ((xs.zip ys).map fun _ => c ^ 2).sum = (xs.length : K) * c ^ 2 := by
  rw [sum_zip_map_fst xs ys hlen (fun _ => c ^ 2)]
  clear hlen ys
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

private theorem list_sum_nonneg : ∀ (l : List K), (∀ z ∈ l, 0 ≤ z) → 0 ≤ l.sum
  | [], _ => le_rfl
  | x :: tl, h => add_nonneg (h x (by simp))
      (list_sum_nonneg tl fun z hz => h z (List.mem_cons_of_mem x hz))

private theorem list_sum_eq_zero_of_nonneg :
    ∀ (l : List K), (∀ z ∈ l, 0 ≤ z) → l.sum = 0 → ∀ z ∈ l, z = 0
  | [], _, _, _, hz => by simp at hz
  | x :: tl, hnn, hsum, z, hz => by
    have hx0 : 0 ≤ x := hnn x (by simp)
    have htl0 : 0 ≤ tl.sum := list_sum_nonneg tl fun w hw => hnn w (List.mem_cons_of_mem x hw)
    rw [List.sum_cons] at hsum
    have hx_eq : x = 0 := by linarith
    have htl_eq : tl.sum = 0 := by linarith
    rcases List.mem_cons.mp hz with rfl | hztl
    · exact hx_eq
    · exact list_sum_eq_zero_of_nonneg tl
        (fun w hw => hnn w (List.mem_cons_of_mem x hw)) htl_eq z hztl

private theorem olsResidualSq_decompose (xs ys : List K) (hne : xs ≠ [])
    (hlen : xs.length = ys.length) (b a : K) :
    olsResidualSq xs ys b a =
      olsResidualSq xs ys (olsSlope xs ys) (olsIntercept xs ys) +
        olsSxx xs * (b - olsSlope xs ys) ^ 2 +
        (xs.length : K) * ((b * olsMean xs + a) - olsMean ys) ^ 2 := by
  have hyne : ys ≠ [] := by
    intro h
    rw [h, List.length_nil, List.length_eq_zero_iff] at hlen
    exact hne hlen
  set b0 := olsSlope xs ys
  set a0 := olsIntercept xs ys
  set d := (b * olsMean xs + a) - olsMean ys
  have ha0 : b0 * olsMean xs + a0 = olsMean ys := by
    dsimp only [a0, olsIntercept]
    ring
  have hpoint : ∀ p : K × K,
      (p.2 - (b * p.1 + a)) ^ 2 =
        (p.2 - (b0 * p.1 + a0)) ^ 2 +
        ((p.1 - olsMean xs) ^ 2) * (b - b0) ^ 2 +
        d ^ 2 -
        2 * (b - b0) * ((p.1 - olsMean xs) * (p.2 - olsMean ys) -
          b0 * (p.1 - olsMean xs) ^ 2) -
        2 * d * ((p.2 - olsMean ys) - b * (p.1 - olsMean xs)) := by
    intro p
    have h1 : p.2 - (b * p.1 + a) =
        (p.2 - (b0 * p.1 + a0)) - (b - b0) * (p.1 - olsMean xs) - d := by
      dsimp only [d]
      linarith [ha0]
    have h2 : p.2 - (b0 * p.1 + a0) = (p.2 - olsMean ys) - b0 * (p.1 - olsMean xs) := by
      linarith [ha0]
    rw [h1, h2]
    ring
  have hsum : olsResidualSq xs ys b a =
      olsResidualSq xs ys b0 a0 +
      olsSxx xs * (b - b0) ^ 2 +
      (xs.length : K) * d ^ 2 -
      2 * (b - b0) * (olsSxy xs ys - b0 * olsSxx xs) -
      2 * d * ((ys.map fun y => y - olsMean ys).sum -
        b * (xs.map fun x => x - olsMean xs).sum) := by
    unfold olsResidualSq
    have hmap : ((xs.zip ys).map fun p => (p.2 - (b * p.1 + a)) ^ 2).sum =
        ((xs.zip ys).map fun p =>
          (p.2 - (b0 * p.1 + a0)) ^ 2 +
          ((p.1 - olsMean xs) ^ 2) * (b - b0) ^ 2 +
          d ^ 2 -
          2 * (b - b0) * ((p.1 - olsMean xs) * (p.2 - olsMean ys) -
            b0 * (p.1 - olsMean xs) ^ 2) -
          2 * d * ((p.2 - olsMean ys) - b * (p.1 - olsMean xs))).sum := by
      congr 1
      exact List.map_congr_left fun p _ => hpoint p
    rw [hmap]
    have hsplit : ∀ l : List (K × K),
        (l.map fun p =>
          (p.2 - (b0 * p.1 + a0)) ^ 2 +
          ((p.1 - olsMean xs) ^ 2) * (b - b0) ^ 2 +
          d ^ 2 -
          2 * (b - b0) * ((p.1 - olsMean xs) * (p.2 - olsMean ys) -
            b0 * (p.1 - olsMean xs) ^ 2) -
          2 * d * ((p.2 - olsMean ys) - b * (p.1 - olsMean xs))).sum =
        (l.map fun p => (p.2 - (b0 * p.1 + a0)) ^ 2).sum +
        (l.map fun p => (p.1 - olsMean xs) ^ 2).sum * (b - b0) ^ 2 +
        (l.map fun _ => d ^ 2).sum -
        2 * (b - b0) * (((l.map fun p => (p.1 - olsMean xs) * (p.2 - olsMean ys)).sum) -
          b0 * (l.map fun p => (p.1 - olsMean xs) ^ 2).sum) -
        2 * d * (((l.map fun p => p.2 - olsMean ys).sum) -
          b * (l.map fun p => p.1 - olsMean xs).sum) := by
      intro l
      induction l with
      | nil => simp
      | cons p lp ihl =>
        simp only [List.map_cons, List.sum_cons]
        rw [ihl]
        ring
    rw [hsplit]
    have hsq : ((xs.zip ys).map fun p => (p.1 - olsMean xs) ^ 2).sum = olsSxx xs :=
      sum_zip_sq_left_aux xs ys hlen (olsMean xs)
    have h1y : ((xs.zip ys).map fun p => p.2 - olsMean ys).sum =
        (ys.map fun y => y - olsMean ys).sum := by
      simpa using sum_zip_const_left_aux xs ys hlen 1 (olsMean ys)
    have h1x : ((xs.zip ys).map fun p => p.1 - olsMean xs).sum =
        (xs.map fun x => x - olsMean xs).sum := by
      simpa using sum_zip_const_right_aux xs ys hlen 1 (olsMean xs)
    rw [hsq, sum_zip_const_sq xs ys hlen d, h1y, h1x]
    rfl
  rw [hsum, sum_map_sub_mean xs hne, sum_map_sub_mean ys hyne]
  by_cases hsxx : olsSxx xs = 0
  · have hsxy0 : olsSxy xs ys = 0 := by
      have hall0 := list_sum_eq_zero_of_nonneg (xs.map fun x => (x - olsMean xs) ^ 2)
        (fun z hz => by
          rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
          exact sq_nonneg _) hsxx
      have hterm0 : ∀ p ∈ xs.zip ys, (p.1 - olsMean xs) * (p.2 - olsMean ys) = 0 := by
        intro p hp
        have hp1 : p.1 ∈ xs := (List.of_mem_zip hp).1
        have hsq : (p.1 - olsMean xs) ^ 2 = 0 :=
          hall0 ((p.1 - olsMean xs) ^ 2) (List.mem_map.mpr ⟨p.1, hp1, rfl⟩)
        have hdiff0 : p.1 - olsMean xs = 0 := sq_eq_zero_iff.mp hsq
        rw [hdiff0, zero_mul]
      unfold olsSxy
      exact List.sum_eq_zero fun z hz => by
        rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
        exact hterm0 p hp
    rw [hsxx, hsxy0]
    ring
  · have hb0 : b0 * olsSxx xs = olsSxy xs ys := by
      dsimp only [b0, olsSlope]
      exact div_mul_cancel₀ _ hsxx
    rw [hb0]
    ring

/-- Global optimality of Ordinary Least Squares: for any non-empty paired dataset `(xs, ys)` of
equal length, `(olsSlope xs ys, olsIntercept xs ys)` minimizes `olsResidualSq xs ys b a` over
all `(b, a) : K × K`. -/
theorem olsResidualSq_ge (xs ys : List K) (hne : xs ≠ []) (hlen : xs.length = ys.length)
    (b a : K) :
    olsResidualSq xs ys (olsSlope xs ys) (olsIntercept xs ys) ≤ olsResidualSq xs ys b a := by
  rw [olsResidualSq_decompose xs ys hne hlen b a]
  have hsxx : 0 ≤ olsSxx xs :=
    list_sum_nonneg _ fun z hz => by
      rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
      exact sq_nonneg _
  have h1 : 0 ≤ olsSxx xs * (b - olsSlope xs ys) ^ 2 := mul_nonneg hsxx (sq_nonneg _)
  have h2 : 0 ≤ (xs.length : K) * ((b * olsMean xs + a) - olsMean ys) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

end OLS

/-- Predictor years `1200, 1204, ..., 1296` for the back-dated leap-year regression in Section 3.1
(Figure 1, Equation (3)). -/
def leapYears1200DataX : List ℚ :=
  (List.range 25).map fun k => (1200 + 4 * (k : ℚ))

/-- Cumulative leap years since `1200` (`0, 1, ..., 24`) on `leapYears1200DataX`. -/
def leapYears1200DataY : List ℚ :=
  (List.range 25).map fun k => (k : ℚ)

/-- Equation (3): OLS on `1200..1296` yields slope
`1 / 4`, intercept `-300`, and zero residual sum of squares. -/
theorem ols_leapYears1200_exact :
    olsSlope leapYears1200DataX leapYears1200DataY = 1 / 4 ∧
      olsIntercept leapYears1200DataX leapYears1200DataY = -300 ∧
      olsResidualSq leapYears1200DataX leapYears1200DataY (1 / 4) (-300) = 0 := by
  norm_num [olsSlope, olsIntercept, olsSxy, olsSxx, olsMean, olsResidualSq,
    leapYears1200DataX, leapYears1200DataY, List.range_succ]

/-- All 12 months `1, 2, ..., 12` for Table 1. -/
def allMonthsDataX : List ℚ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

/-- First-day-of-month day-of-year values for a non-leap year (`1, 32, ..., 335`). -/
def allMonthsDataY : List ℚ :=
  [1, 32, 60, 91, 121, 152, 182, 213, 244, 274, 305, 335]

/-- Exact OLS slope `4350 / 143` and exact OLS intercept `-665 / 22` on the 12-month non-leap
dataset (Equation (7) / Table 1). -/
theorem ols_allMonths_exact :
    olsSlope allMonthsDataX allMonthsDataY = 4350 / 143 ∧
      olsIntercept allMonthsDataX allMonthsDataY = -665 / 22 := by
  norm_num [olsSlope, olsIntercept, olsSxy, olsSxx, olsMean, allMonthsDataX, allMonthsDataY]

/-- Rounded initial linear model `⌊(4350 m / 143 - 665 / 22) + 1/2⌋` for month `m`. -/
def initialModelRounded (m : ℤ) : ℤ :=
  ⌊(4350 * (m : ℚ)) / 143 - 665 / 22 + 1 / 2⌋

/-- Verification of all 12 rounded predictions and rounding errors in Table 1. -/
theorem table1_rounded_errors :
    (allMonthsDataX.zip allMonthsDataY).map
        (fun p => p.2 - (initialModelRounded ⌊p.1⌋ : ℚ)) =
      [1, 1, -1, 0, -1, 0, -1, 0, 0, 0, 1, 0] := by
  norm_num [allMonthsDataX, allMonthsDataY, initialModelRounded]

/-- Predictor months `3, 4, ..., 12` (excluding January and February) for Equation (8) and
Table 2. -/
def marToDecDataX : List ℚ :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

/-- First-day-of-month day-of-year values for months `3..12` in a non-leap year (`60..335`). -/
def marToDecDataY : List ℚ :=
  [60, 91, 121, 152, 182, 213, 244, 274, 305, 335]

/-- Equation (8): OLS on months `3..12` yields
exact slope `1009 / 33` and exact intercept `-1739 / 55`. -/
theorem ols_marToDec_exact :
    olsSlope marToDecDataX marToDecDataY = 1009 / 33 ∧
      olsIntercept marToDecDataX marToDecDataY = -1739 / 55 := by
  norm_num [olsSlope, olsIntercept, olsSxy, olsSxx, olsMean, marToDecDataX, marToDecDataY]

/-- Rounded revised linear model `⌊(1009 m / 33 - 1739 / 55) + 1/2⌋` for month `m`. -/
def revisedModelRounded (m : ℤ) : ℤ :=
  ⌊(1009 * (m : ℚ)) / 33 - 1739 / 55 + 1 / 2⌋

/-- Verification of all 12 rounded predictions and rounding errors in Table 2: zero error on
March–December (`m = 3..12`)
and error `2` on January and February (`m = 1, 2`). -/
theorem table2_rounded_errors :
    (allMonthsDataX.zip allMonthsDataY).map
        (fun p => p.2 - (revisedModelRounded ⌊p.1⌋ : ℚ)) =
      [2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  norm_num [allMonthsDataX, allMonthsDataY, revisedModelRounded]

end Papers.arxiv_2511_00082
