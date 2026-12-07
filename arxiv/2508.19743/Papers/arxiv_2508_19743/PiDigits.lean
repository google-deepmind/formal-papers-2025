module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slade Sanderson, "Superoptimal continued
   fractions", arXiv:2508.19743v2, https://arxiv.org/abs/2508.19743, DOI:
   https://doi.org/10.1090/proc/17626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import Mathlib.Analysis.Real.Pi.Irrational

/-!
# High-Precision Bounds on `π` and Exact Continued-Fraction Digits of `π - 3`

This module derives 26-digit rational bounds on `Real.pi` via Machin's formula and the alternating
Taylor series of `Real.arctan`, and uses them to certify the exact first 21 regular
continued-fraction partial quotients and convergents of `π - 3` needed for the numerical examples
in S. Sanderson, *Superoptimal continued fractions* (`arXiv:2508.19743v2`).

## Main declarations

- `machin_formula`: Machin's identity
  `π / 4 = 4 * arctan (1 / 5) - arctan (1 / 239)`.
- `arctanPartialSum`: the `N`-term Maclaurin partial sum of `arctan x`.
- `partialSum_even_le_arctan`, `arctan_le_partialSum_odd`:
  alternating Taylor sandwich bounds on `Real.arctan x` for `0 ≤ x`.
- `pi_gt_d26`, `pi_lt_d26`: 26-digit rational bounds
  `3.14159265358979323846264338 < π < 3.14159265358979323846264339`.
- `piFrac`, `piFrac_mem_Ioo`, `irrational_piFrac`:
  the fractional part `π - 3 ∈ (0, 1)` and its irrationality.
- `piDigitsList`, `piDigitsSeq`: the first 22 regular
  continued-fraction partial quotients of `π - 3`.
- `piFrac_mem_openCylinder_21`, `cfDigit_piFrac_eq`,
  `iterate_gaussMap_piFrac_ne_zero`, `cfNumSeq_piFrac_eq`,
  `cfDenSeq_piFrac_eq`, `cfNumSeq_piDigitsSeq_values`,
  `cfDenSeq_piDigitsSeq_values`: exact certification of the first 21 partial
  quotients, Gauss-map nonvanishing, and convergents `p_n / q_n` of `π - 3` for `0 ≤ n ≤ 21`.

## Source correspondence

Supports the numerical computations for `x = π - 3` in
`superoptimal_continued_fractions.tex`:
- `\label{eg: jump}`: jump continued fraction orbit, partial quotients, and convergents of `π - 3`.
- `\label{eg: hurwitz}`: Hurwitz–Borel continued fraction orbit, partial quotients, and convergents
  of `π - 3`.

## Formalization notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2508_19743

/-! ### Machin's Formula and Alternating Taylor Bounds for `arctan` -/

section MachinAndArctan

/-- Machin's formula: `π / 4 = 4 * arctan (1 / 5) - arctan (1 / 239)`. -/
theorem machin_formula :
    Real.pi / 4 = 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) := by
  have h1 : Real.arctan (1 / 5) + Real.arctan (1 / 5) = Real.arctan (5 / 12) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h2 : Real.arctan (5 / 12) + Real.arctan (5 / 12) = Real.arctan (120 / 119) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h3 : Real.arctan (120 / 119) + Real.arctan (-(1 / 239)) = Real.arctan 1 := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  rw [Real.arctan_neg, Real.arctan_one] at h3
  linarith

/-- The `N`-term Maclaurin partial sum `∑_{k < N} (-1)^k x^(2k+1) / (2k+1)` of `arctan x`. -/
noncomputable def arctanPartialSum (x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1)

/-- Definitional unfolding lemma for `arctanPartialSum`. -/
theorem arctanPartialSum_def (x : ℝ) (N : ℕ) :
    arctanPartialSum x N =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1) := rfl

@[simp, grind =]
theorem arctanPartialSum_zero (x : ℝ) : arctanPartialSum x 0 = 0 := by
  simp [arctanPartialSum_def]

@[simp, grind =]
theorem arctanPartialSum_at_zero (N : ℕ) : arctanPartialSum 0 N = 0 := by
  simp [arctanPartialSum_def]

private lemma hasDerivAt_arctanPartialSum (N : ℕ) (t : ℝ) :
    HasDerivAt (fun u ↦ arctanPartialSum u N)
      (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k)) t := by
  have hfun : (fun u ↦ arctanPartialSum u N) =
      fun u ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * u ^ (2 * k + 1) / (2 * k + 1) := rfl
  rw [hfun]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * k + 1) t
  have hmul := (hpow.const_mul ((-1 : ℝ) ^ k)).div_const (2 * (k : ℝ) + 1)
  have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  convert hmul using 1
  push_cast
  field_simp [hne]

private lemma geom_alt_sum_identity (N : ℕ) (t : ℝ) :
    1 / (1 + t ^ 2) - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) =
      (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2) := by
  have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  rw [sub_eq_iff_eq_add', div_eq_iff hden, add_mul, div_mul_cancel₀ _ hden]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul]
    have hpow : (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1)) =
        -((-1 : ℝ) ^ n * t ^ (2 * n) * t ^ 2) := by
      rw [pow_succ, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      ring
    linarith

private lemma hasDerivAt_arctan_sub_partialSum (N : ℕ) (t : ℝ) :
    HasDerivAt (fun u ↦ Real.arctan u - arctanPartialSum u N)
      ((-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2)) t := by
  convert (Real.hasDerivAt_arctan t).sub (hasDerivAt_arctanPartialSum N t) using 1
  exact (geom_alt_sum_identity N t).symm

/-- For every even truncation `2 * m` and `0 ≤ x`, the Maclaurin partial sum underestimates
`Real.arctan x`. -/
theorem partialSum_even_le_arctan {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    arctanPartialSum x (2 * m) ≤ Real.arctan x := by
  let f : ℝ → ℝ := fun t ↦ Real.arctan t - arctanPartialSum t (2 * m)
  have hderiv : ∀ t : ℝ, HasDerivAt f ((-1 : ℝ) ^ (2 * m) * t ^ (2 * (2 * m)) / (1 + t ^ 2)) t :=
    hasDerivAt_arctan_sub_partialSum (2 * m)
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hderiv t).deriv, Even.neg_one_pow (even_two_mul m), one_mul, pow_mul]
    positivity
  have h0 : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [f, Real.arctan_zero, arctanPartialSum_at_zero, sub_self, sub_nonneg] at h0
  exact h0

/-- For every odd truncation `2 * m + 1` and `0 ≤ x`, the Maclaurin partial sum overestimates
`Real.arctan x`. -/
theorem arctan_le_partialSum_odd {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    Real.arctan x ≤ arctanPartialSum x (2 * m + 1) := by
  let f : ℝ → ℝ := fun t ↦ Real.arctan t - arctanPartialSum t (2 * m + 1)
  have hderiv : ∀ t : ℝ,
      HasDerivAt f ((-1 : ℝ) ^ (2 * m + 1) * t ^ (2 * (2 * m + 1)) / (1 + t ^ 2)) t :=
    hasDerivAt_arctan_sub_partialSum (2 * m + 1)
  have hanti : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hderiv t).deriv, Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul, neg_div, pow_mul]
    exact neg_nonpos.mpr (by positivity)
  have h0 : f x ≤ f 0 := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [f, Real.arctan_zero, arctanPartialSum_at_zero, sub_self, sub_nonpos] at h0
  exact h0

end MachinAndArctan

/-! ### 26-Digit Rational Bounds on `π` -/

section PiBounds

private def arctanPartialSumRat (q : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => arctanPartialSumRat q n + (-1 : ℚ) ^ n * q ^ (2 * n + 1) / (2 * n + 1)

private lemma arctanPartialSum_ratCast (q : ℚ) (N : ℕ) :
    arctanPartialSum (q : ℝ) N = (arctanPartialSumRat q N : ℝ) := by
  induction N with
  | zero => simp [arctanPartialSumRat]
  | succ n ih =>
    rw [arctanPartialSum_def, Finset.sum_range_succ, ← arctanPartialSum_def, ih,
      arctanPartialSumRat]
    push_cast
    rfl

private lemma machin_lower_rat :
    ((314159265358979323846264338 : ℚ) / 10 ^ 26) <
      16 * arctanPartialSumRat (1 / 5) 20 - 4 * arctanPartialSumRat (1 / 239) 7 := by
  norm_num [arctanPartialSumRat]

private lemma machin_upper_rat :
    16 * arctanPartialSumRat (1 / 5) 21 - 4 * arctanPartialSumRat (1 / 239) 6 <
      ((314159265358979323846264339 : ℚ) / 10 ^ 26) := by
  norm_num [arctanPartialSumRat]

/-- 26-digit lower bound on `Real.pi`: `3.14159265358979323846264338 < π`. -/
theorem pi_gt_d26 : (3.14159265358979323846264338 : ℝ) < Real.pi := by
  have h1 : arctanPartialSum ((1 / 5 : ℚ) : ℝ) 20 ≤ Real.arctan (1 / 5) := by
    simpa using partialSum_even_le_arctan (x := (1 / 5 : ℝ)) (by norm_num) 10
  have h2 : Real.arctan (1 / 239) ≤ arctanPartialSum ((1 / 239 : ℚ) : ℝ) 7 := by
    simpa using arctan_le_partialSum_odd (x := (1 / 239 : ℝ)) (by norm_num) 3
  rw [arctanPartialSum_ratCast] at h1 h2
  have hrat : ((314159265358979323846264338 : ℚ) / 10 ^ 26 : ℝ) <
      16 * (arctanPartialSumRat (1 / 5) 20 : ℝ) - 4 * (arctanPartialSumRat (1 / 239) 7 : ℝ) := by
    exact_mod_cast machin_lower_rat
  have hpi : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
    linarith [machin_formula]
  have hdec : (3.14159265358979323846264338 : ℝ) =
      ((314159265358979323846264338 : ℚ) / 10 ^ 26 : ℝ) := by
    norm_num
  linarith

/-- 26-digit upper bound on `Real.pi`: `π < 3.14159265358979323846264339`. -/
theorem pi_lt_d26 : Real.pi < (3.14159265358979323846264339 : ℝ) := by
  have h1 : Real.arctan (1 / 5) ≤ arctanPartialSum ((1 / 5 : ℚ) : ℝ) 21 := by
    simpa using arctan_le_partialSum_odd (x := (1 / 5 : ℝ)) (by norm_num) 10
  have h2 : arctanPartialSum ((1 / 239 : ℚ) : ℝ) 6 ≤ Real.arctan (1 / 239) := by
    simpa using partialSum_even_le_arctan (x := (1 / 239 : ℝ)) (by norm_num) 3
  rw [arctanPartialSum_ratCast] at h1 h2
  have hrat : 16 * (arctanPartialSumRat (1 / 5) 21 : ℝ) -
      4 * (arctanPartialSumRat (1 / 239) 6 : ℝ) <
      ((314159265358979323846264339 : ℚ) / 10 ^ 26 : ℝ) := by
    exact_mod_cast machin_upper_rat
  have hpi : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
    linarith [machin_formula]
  have hdec : (3.14159265358979323846264339 : ℝ) =
      ((314159265358979323846264339 : ℚ) / 10 ^ 26 : ℝ) := by
    norm_num
  linarith

end PiBounds

/-! ### Regular Continued-Fraction Partial Quotients and Convergents of `π - 3` -/

section PiContinuedFraction

/-- The fractional part `π - 3` of Archimedes' constant. -/
noncomputable def piFrac : ℝ := Real.pi - 3

/-- Definitional unfolding lemma for `piFrac`. -/
theorem piFrac_def : piFrac = Real.pi - 3 := rfl

/-- `π - 3` lies in the open unit interval `(0, 1)`. -/
theorem piFrac_mem_Ioo : piFrac ∈ Ioo (0 : ℝ) 1 := by
  rw [piFrac_def, mem_Ioo]
  constructor <;> linarith [pi_gt_d26, pi_lt_d26]

/-- `π - 3` is irrational. -/
theorem irrational_piFrac : Irrational piFrac := by
  simpa [piFrac_def] using irrational_pi.sub_ratCast 3

/-- The first 22 regular continued-fraction partial quotients `[a₁, …, a₂₂]` of `π - 3`. -/
def piDigitsList : List ℕ :=
  [7, 15, 1, 292, 1, 1, 1, 2, 1, 3, 1, 14, 2, 1, 1, 2, 2, 2, 2, 1, 84, 2]

/-- Definitional unfolding lemma for `piDigitsList`. -/
theorem piDigitsList_def :
    piDigitsList = [7, 15, 1, 292, 1, 1, 1, 2, 1, 3, 1, 14, 2, 1, 1, 2, 2, 2, 2, 1, 84, 2] := rfl

/-- `1`-indexed sequence of partial quotients extending `piDigitsList` (with `0` at index `0` and
default `1` beyond index `22`). -/
def piDigitsSeq (k : ℕ) : ℕ :=
  if k = 0 then 0 else (piDigitsList[k - 1]?).getD 1

/-- Definitional unfolding lemma for `piDigitsSeq`. -/
theorem piDigitsSeq_def (k : ℕ) :
    piDigitsSeq k = if k = 0 then 0 else (piDigitsList[k - 1]?).getD 1 := rfl

@[simp, grind =]
theorem piDigitsSeq_zero : piDigitsSeq 0 = 0 := rfl

/-- Every partial quotient `piDigitsSeq k` for `k ≥ 1` is at least `1`. -/
theorem one_le_piDigitsSeq {k : ℕ} (hk : 1 ≤ k) : 1 ≤ piDigitsSeq k := by
  rw [piDigitsSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  by_cases hlt : k - 1 < 22
  · have : ∀ j < 22, 1 ≤ (piDigitsList[j]?).getD 1 := by decide
    exact this (k - 1) hlt
  · have hlen : piDigitsList.length ≤ k - 1 := by
      simp only [piDigitsList_def, List.length_cons, List.length_nil]
      omega
    rw [List.getElem?_eq_none hlen]
    exact le_rfl

private def piNumPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let p := piNumPair n
    (p.2, piDigitsSeq (n + 2) * p.2 + p.1)

private def piDenPair : ℕ → ℕ × ℕ
  | 0 => (1, piDigitsSeq 1)
  | n + 1 =>
    let q := piDenPair n
    (q.2, piDigitsSeq (n + 2) * q.2 + q.1)

private lemma piNumPair_eq (n : ℕ) :
    piNumPair n = (GenContFract.cfNumSeq piDigitsSeq n,
      GenContFract.cfNumSeq piDigitsSeq (n + 1)) := by
  induction n with
  | zero => simp [piNumPair]
  | succ n ih =>
    simp only [piNumPair, ih, GenContFract.cfNumSeq_add_two]

private lemma piDenPair_eq (n : ℕ) :
    piDenPair n = (GenContFract.cfDenSeq piDigitsSeq n,
      GenContFract.cfDenSeq piDigitsSeq (n + 1)) := by
  induction n with
  | zero => simp [piDenPair]
  | succ n ih =>
    simp only [piDenPair, ih, GenContFract.cfDenSeq_add_two]

private lemma cfNumSeq_piDigitsSeq_eq_fst (n : ℕ) :
    GenContFract.cfNumSeq piDigitsSeq n = (piNumPair n).1 := by
  rw [piNumPair_eq]

private lemma cfDenSeq_piDigitsSeq_eq_fst (n : ℕ) :
    GenContFract.cfDenSeq piDigitsSeq n = (piDenPair n).1 := by
  rw [piDenPair_eq]

private lemma piDigitsSeq_cfNum_20 : GenContFract.cfNumSeq piDigitsSeq 20 = 948881364 := by
  rw [cfNumSeq_piDigitsSeq_eq_fst]; decide

private lemma piDigitsSeq_cfNum_21 : GenContFract.cfNumSeq piDigitsSeq 21 = 80376924307 := by
  rw [cfNumSeq_piDigitsSeq_eq_fst]; decide

private lemma piDigitsSeq_cfDen_20 : GenContFract.cfDenSeq piDigitsSeq 20 = 6701487259 := by
  rw [cfDenSeq_piDigitsSeq_eq_fst]; decide

private lemma piDigitsSeq_cfDen_21 : GenContFract.cfDenSeq piDigitsSeq 21 = 567663097408 := by
  rw [cfDenSeq_piDigitsSeq_eq_fst]; decide

private lemma piDigitsSeq_cfNumInt_zero (n : ℕ) :
    GenContFract.cfNumSeqInt 0 piDigitsSeq n = (GenContFract.cfNumSeq piDigitsSeq n : ℤ) := by
  rw [show (0 : ℤ) = (piDigitsSeq 0 : ℤ) by rfl, GenContFract.cfNumSeqInt_natCast]

/-- `π - 3` lies in the depth-21 open fundamental continued-fraction cylinder of `piDigitsSeq`. -/
theorem piFrac_mem_openCylinder_21 : piFrac ∈ GenContFract.openCylinder piDigitsSeq 21 := by
  have hodd : Odd (21 : ℕ) := ⟨10, rfl⟩
  rw [GenContFract.openCylinder_def, mem_Ioo,
    GenContFract.cylinderLeft_of_odd piDigitsSeq hodd,
    GenContFract.cylinderRight_of_odd piDigitsSeq hodd,
    GenContFract.cfNumZeroPrev_succ, GenContFract.cfDenPrev_succ,
    piDigitsSeq_cfNumInt_zero 21, piDigitsSeq_cfNumInt_zero 20,
    piDigitsSeq_cfNum_21, piDigitsSeq_cfNum_20,
    piDigitsSeq_cfDen_21, piDigitsSeq_cfDen_20]
  have hlo : (0.14159265358979323846264338 : ℝ) < piFrac := by
    rw [piFrac_def]; linarith [pi_gt_d26]
  have hhi : piFrac < (0.14159265358979323846264339 : ℝ) := by
    rw [piFrac_def]; linarith [pi_lt_d26]
  constructor
  · exact lt_trans (by norm_num) hlo
  · exact lt_trans hhi (by norm_num)

/-- Exact certification of the first 21 regular continued-fraction partial quotients of `π - 3`. -/
theorem cfDigit_piFrac_eq {k : ℕ} (hk1 : 1 ≤ k) (hk21 : k ≤ 21) :
    GenContFract.cfDigit piFrac k = piDigitsSeq k :=
  (GenContFract.cfDigit_eq_of_mem_openCylinder (fun _ hj _ ↦ one_le_piDigitsSeq hj)
    piFrac_mem_openCylinder_21).2 k hk1 hk21

/-- Every Gauss-map iterate `gaussMap^[k] (π - 3)` is nonzero (for all `k : ℕ`, by irrationality of
`π - 3`). -/
theorem iterate_gaussMap_piFrac_ne_zero (k : ℕ) :
    GenContFract.gaussMap^[k] piFrac ≠ 0 := by
  have hpos : 0 < GenContFract.gaussMap^[k] piFrac :=
    (GenContFract.one_le_cfDigit_succ_iff (Ioo_subset_Ico_self piFrac_mem_Ioo) k).mp
      ((GenContFract.irrational_iff_forall_one_le_cfDigit
        (Ioo_subset_Ico_self piFrac_mem_Ioo)).mp irrational_piFrac (k + 1) (Nat.succ_pos k))
  exact hpos.ne'

/-- Exact agreement of the `n`-th regular continued-fraction numerator `p_n(π - 3)` with
`GenContFract.cfNumSeq piDigitsSeq n` for all `n ≤ 21`. -/
theorem cfNumSeq_piFrac_eq {n : ℕ} (hn : n ≤ 21) :
    GenContFract.cfNumSeq (GenContFract.cfDigit piFrac) n =
      GenContFract.cfNumSeq piDigitsSeq n := by
  have hcongr : GenContFract.cfNumSeqInt 0 (GenContFract.cfDigit piFrac) n =
      GenContFract.cfNumSeqInt 0 piDigitsSeq n :=
    GenContFract.cfNumSeqInt_zero_congr fun _ hj1 hjn ↦ cfDigit_piFrac_eq hj1 (hjn.trans hn)
  have h1 : GenContFract.cfNumSeqInt 0 (GenContFract.cfDigit piFrac) n =
      (GenContFract.cfNumSeq (GenContFract.cfDigit piFrac) n : ℤ) := by
    rw [show (0 : ℤ) = (GenContFract.cfDigit piFrac 0 : ℤ) by simp,
      GenContFract.cfNumSeqInt_natCast]
  rw [h1, piDigitsSeq_cfNumInt_zero] at hcongr
  exact_mod_cast hcongr

/-- Exact agreement of the `n`-th regular continued-fraction denominator `q_n(π - 3)` with
`GenContFract.cfDenSeq piDigitsSeq n` for all `n ≤ 21`. -/
theorem cfDenSeq_piFrac_eq {n : ℕ} (hn : n ≤ 21) :
    GenContFract.cfDenSeq (GenContFract.cfDigit piFrac) n =
      GenContFract.cfDenSeq piDigitsSeq n :=
  GenContFract.cfDenSeq_congr fun _ hj1 hjn ↦ cfDigit_piFrac_eq hj1 (hjn.trans hn)

/-- Explicit table of the first 22 regular continued-fraction numerators `p_0, …, p_21` of
`π - 3`. -/
theorem cfNumSeq_piDigitsSeq_values :
    (List.range 22).map (GenContFract.cfNumSeq piDigitsSeq) =
      [0, 1, 15, 16, 4687, 4703, 9390, 14093, 37576, 51669, 192583, 244252,
       3612111, 7468474, 11080585, 18549059, 48178703, 114906465, 277991633,
       670889731, 948881364, 80376924307] := by
  have hmap : (List.range 22).map (GenContFract.cfNumSeq piDigitsSeq) =
      (List.range 22).map (fun n ↦ (piNumPair n).1) :=
    List.map_congr_left fun n _ ↦ cfNumSeq_piDigitsSeq_eq_fst n
  rw [hmap]
  decide

/-- Explicit table of the first 22 regular continued-fraction denominators `q_0, …, q_21` of
`π - 3`. -/
theorem cfDenSeq_piDigitsSeq_values :
    (List.range 22).map (GenContFract.cfDenSeq piDigitsSeq) =
      [1, 7, 106, 113, 33102, 33215, 66317, 99532, 265381, 364913, 1360120, 1725033,
       25510582, 52746197, 78256779, 131002976, 340262731, 811528438, 1963319607,
       4738167652, 6701487259, 567663097408] := by
  have hmap : (List.range 22).map (GenContFract.cfDenSeq piDigitsSeq) =
      (List.range 22).map (fun n ↦ (piDenPair n).1) :=
    List.map_congr_left fun n _ ↦ cfDenSeq_piDigitsSeq_eq_fst n
  rw [hmap]
  decide

end PiContinuedFraction

end Papers.arxiv_2508_19743
