module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franciszek Kobus, "Certain Representation
   of the Rationals With Bounded Partial Quotients", arXiv:2504.07970 (v4),
   https://arxiv.org/abs/2504.07970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07970.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.PNat.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse Collatz Representation for Eventually Periodic Sequences

This module formalizes the second half of Section 2 of *Collatz Representations With Bounded
Partial Quotients* (`arXiv:2504.07970v4`): the affine inverse maps $f_a(y) = (2^a y - 1) / 3$,
the closed-form formula for $C^{-1}$ on purely periodic and eventually periodic sequences,
global injectivity of $C$ on admissible rationals via $2$-adic valuations, Lemma 2.10 (existence
and uniqueness of $C^{-1}$), and Corollary 2.11 (the bijection between eventually periodic
sequences and eventually periodic admissible rationals).

## Main declarations

- `Papers.«arxiv-2504.07970».wordSum`, `Papers.«arxiv-2504.07970».invStep`,
  `Papers.«arxiv-2504.07970».invWord`, `Papers.«arxiv-2504.07970».invOffset`:
  inverse Collatz affine steps and exact numerator offsets.
- `Papers.«arxiv-2504.07970».invOffset_eq_sum`: closed-form sum matching Eq. (4) of the source.
- `Papers.«arxiv-2504.07970».periodicRat`, `Papers.«arxiv-2504.07970».evPeriodicSeq`,
  `Papers.«arxiv-2504.07970».evPeriodicRat`: explicit $C^{-1}$ on purely periodic and
  eventually periodic sequences.
- `Papers.«arxiv-2504.07970».collatzRep_injective`: injectivity of `collatzRep` on
  `IsCollatzAdmissible`.
- `Papers.«arxiv-2504.07970».collatzRep_evPeriodicRat`,
  `Papers.«arxiv-2504.07970».eq_evPeriodicRat_of_collatzRep_eq`: Lemma 2.10 (existence and
  uniqueness).
- `Papers.«arxiv-2504.07970».collatzRepEquiv`: Corollary 2.11 (bijection between eventually
  periodic admissible rationals and eventually periodic sequences).

## Source correspondence

- `main.tex` Section 2:
  - Eq. (2)–(4) (lines 125–135): `invStep`, `invWord`, `invOffset`, `invOffset_eq_sum`,
    `periodicRat`.
  - Lemma (lines 121–138): `collatzRep_evPeriodicRat`, `eq_evPeriodicRat_of_collatzRep_eq`,
    `evPeriodicRat_congr`.
  - Corollary (line 140): `isEvPeriodicRat_iff_isEvPeriodicSeq`, `collatzRepEquiv`.

## Formalization notes

- Uniqueness in Lemma (lines 121–138) is proved in the source assuming the target orbit is
  already periodic; here `collatzRep_injective` establishes injectivity on all admissible
  rationals directly via $2$-adic valuations.
-/

public section

namespace Papers.arxiv_2504_07970

private local instance instFactPrimeTwoInv : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Sum of a finite list of positive integers `b : List ℕ+`. -/
def wordSum (a : List ℕ+) : ℕ :=
  (a.map (fun x : ℕ+ ↦ (x : ℕ))).sum

/-- Definitional unfolding of `wordSum`. -/
theorem wordSum_def (a : List ℕ+) :
    wordSum a = (a.map (fun x : ℕ+ ↦ (x : ℕ))).sum := by
  rfl

@[simp]
theorem wordSum_nil : wordSum [] = 0 := by
  simp [wordSum_def]

@[simp]
theorem wordSum_cons (c : ℕ+) (a : List ℕ+) :
    wordSum (c :: a) = (c : ℕ) + wordSum a := by
  simp [wordSum_def]

@[simp]
theorem wordSum_append (a b : List ℕ+) :
    wordSum (a ++ b) = wordSum a + wordSum b := by
  simp [wordSum_def]

@[simp]
theorem wordSum_replicate (n : ℕ) (c : ℕ+) :
    wordSum (List.replicate n c) = n * (c : ℕ) := by
  simp [wordSum_def]

/-- Lower bound `a.length ≤ wordSum a` for any list of positive integers. -/
theorem length_le_wordSum (a : List ℕ+) : a.length ≤ wordSum a := by
  induction a with
  | nil => simp
  | cons c a ih =>
    simp only [List.length_cons, wordSum_cons]
    have hc : 1 ≤ (c : ℕ) := c.pos
    omega

/-- One inverse Collatz step for partial quotient `c : ℕ+`:
`invStep c y = (2 ^ (c : ℕ) * y - 1) / 3`. -/
def invStep (c : ℕ+) (y : ℚ) : ℚ :=
  (2 ^ (c : ℕ) * y - 1) / 3

/-- Definitional unfolding of `invStep`. -/
theorem invStep_def (c : ℕ+) (y : ℚ) :
    invStep c y = (2 ^ (c : ℕ) * y - 1) / 3 := by
  rfl

/-- Iterated inverse Collatz affine map along a finite list `a : List ℕ+`. -/
def invWord (a : List ℕ+) (y : ℚ) : ℚ :=
  a.foldr invStep y

/-- Definitional unfolding of `invWord`. -/
theorem invWord_def (a : List ℕ+) (y : ℚ) :
    invWord a y = a.foldr invStep y := by
  rfl

@[simp]
theorem invWord_nil (y : ℚ) : invWord [] y = y := by
  rfl

@[simp]
theorem invWord_cons (c : ℕ+) (a : List ℕ+) (y : ℚ) :
    invWord (c :: a) y = invStep c (invWord a y) := by
  rfl

@[simp]
theorem invWord_append (a b : List ℕ+) (y : ℚ) :
    invWord (a ++ b) y = invWord a (invWord b y) := by
  simp [invWord_def, List.foldr_append]

/-- Numerator offset `invOffset b` associated to a finite sequence `b : List ℕ+`, defined by
`invOffset [] = 0` and `invOffset (c :: b) = 3 ^ b.length + 2 ^ c * invOffset b`. -/
def invOffset : List ℕ+ → ℕ
  | [] => 0
  | c :: b => 3 ^ b.length + 2 ^ (c : ℕ) * invOffset b

@[simp]
theorem invOffset_nil : invOffset [] = 0 := by
  rfl

@[simp]
theorem invOffset_cons (c : ℕ+) (b : List ℕ+) :
    invOffset (c :: b) = 3 ^ b.length + 2 ^ (c : ℕ) * invOffset b := by
  rfl

/-- Exact cleared-denominator affine formula for `invWord a y`:
`3 ^ a.length * invWord a y = 2 ^ wordSum a * y - invOffset a`. -/
theorem three_pow_mul_invWord (a : List ℕ+) (y : ℚ) :
    (3 : ℚ) ^ a.length * invWord a y = (2 : ℚ) ^ wordSum a * y - (invOffset a : ℚ) := by
  induction a with
  | nil => simp
  | cons c a ih =>
    simp only [List.length_cons, invWord_cons, wordSum_cons, invOffset_cons]
    have hstep : 3 * invStep c (invWord a y) = (2 : ℚ) ^ (c : ℕ) * invWord a y - 1 := by
      rw [invStep_def]
      ring
    calc (3 : ℚ) ^ (a.length + 1) * invStep c (invWord a y)
        = (3 : ℚ) ^ a.length * (3 * invStep c (invWord a y)) := by rw [pow_succ]; ring
      _ = (3 : ℚ) ^ a.length * ((2 : ℚ) ^ (c : ℕ) * invWord a y - 1) := by rw [hstep]
      _ = (2 : ℚ) ^ (c : ℕ) * ((3 : ℚ) ^ a.length * invWord a y) - (3 : ℚ) ^ a.length := by
            ring
      _ = (2 : ℚ) ^ (c : ℕ) * ((2 : ℚ) ^ wordSum a * y - (invOffset a : ℚ)) -
            (3 : ℚ) ^ a.length := by rw [ih]
      _ = (2 : ℚ) ^ ((c : ℕ) + wordSum a) * y -
            ((3 ^ a.length + 2 ^ (c : ℕ) * invOffset a : ℕ) : ℚ) := by
            rw [pow_add]
            push_cast
            ring

/-- Difference of two outputs of `invWord a`:
`invWord a y₁ - invWord a y₂ = (2 ^ wordSum a / 3 ^ a.length) * (y₁ - y₂)`. -/
theorem invWord_sub_invWord (a : List ℕ+) (y₁ y₂ : ℚ) :
    invWord a y₁ - invWord a y₂ =
      ((2 : ℚ) ^ wordSum a / (3 : ℚ) ^ a.length) * (y₁ - y₂) := by
  have h1 := three_pow_mul_invWord a y₁
  have h2 := three_pow_mul_invWord a y₂
  have h3 : (3 : ℚ) ^ a.length ≠ 0 := by positivity
  have hdiff : (3 : ℚ) ^ a.length * (invWord a y₁ - invWord a y₂) =
      (2 : ℚ) ^ wordSum a * (y₁ - y₂) := by
    linarith
  field_simp [h3]
  linarith

/-- Closed-form expansion of `invOffset b` matching Equation (4) of the source paper:
`invOffset b = 3 ^ (b.length - 1) + ∑ i ∈ Finset.Ico 1 b.length,
  3 ^ (b.length - 1 - i) * ∏ j ∈ Finset.range i, 2 ^ (b.getD j 1 : ℕ)`. -/
theorem invOffset_eq_sum (b : List ℕ+) (hb : b ≠ []) :
    invOffset b = 3 ^ (b.length - 1) +
      ∑ i ∈ Finset.Ico 1 b.length,
        3 ^ (b.length - 1 - i) * ∏ j ∈ Finset.range i, 2 ^ ((b.getD j 1 : ℕ+) : ℕ) := by
  induction b with
  | nil => contradiction
  | cons c b ih =>
    cases b with
    | nil => simp
    | cons d b' =>
      have ih' := ih (List.cons_ne_nil d b')
      rw [invOffset_cons, ih']
      simp only [List.length_cons, Nat.add_sub_cancel]
      have hsplit : Finset.Ico 1 (b'.length + 1 + 1) =
          insert 1 (Finset.Ico 2 (b'.length + 1 + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hshift :
          ∑ i ∈ Finset.Ico 2 (b'.length + 1 + 1),
            3 ^ (b'.length + 1 - i) *
              ∏ j ∈ Finset.range i, 2 ^ (((c :: d :: b').getD j 1 : ℕ+) : ℕ) =
          2 ^ (c : ℕ) * ∑ i ∈ Finset.Ico 1 (b'.length + 1),
            3 ^ (b'.length - i) *
              ∏ j ∈ Finset.range i, 2 ^ (((d :: b').getD j 1 : ℕ+) : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk; exact ⟨k + 1, by simp; omega, by omega⟩
        · intro i hi
          simp only [Finset.mem_Ico] at hi
          have hsub : b'.length + 1 - i = b'.length - (i - 1) := by omega
          have hprod : ∏ j ∈ Finset.range i, 2 ^ (((c :: d :: b').getD j 1 : ℕ+) : ℕ) =
              2 ^ (c : ℕ) * ∏ x ∈ Finset.range (i - 1),
                2 ^ (((d :: b').getD x 1 : ℕ+) : ℕ) := by
            have hi1 : i = (i - 1) + 1 := by omega
            conv_lhs => rw [hi1, Finset.prod_range_succ']
            have h0 : ((c :: d :: b').getD 0 1 : ℕ+) = c := rfl
            have hrest : ∏ x ∈ Finset.range (i - 1),
                2 ^ (((c :: d :: b').getD (x + 1) 1 : ℕ+) : ℕ) =
                ∏ x ∈ Finset.range (i - 1), 2 ^ (((d :: b').getD x 1 : ℕ+) : ℕ) :=
              Finset.prod_congr rfl fun _ _ ↦ rfl
            rw [h0, hrest, mul_comm]
          rw [hsub, hprod]; ring
      have hterm1 : 3 ^ (b'.length + 1 - 1) *
          ∏ j ∈ Finset.range 1, 2 ^ (((c :: d :: b').getD j 1 : ℕ+) : ℕ) =
          2 ^ (c : ℕ) * 3 ^ b'.length := by
        simp; ring
      rw [hshift, hterm1, mul_add]

/-- For any nonempty `b : List ℕ+`, `invOffset b` is odd. -/
theorem odd_invOffset {b : List ℕ+} (hb : b ≠ []) : Odd (invOffset b) := by
  cases b with
  | nil => contradiction
  | cons c b' =>
    rw [invOffset_cons]
    have h3 : Odd (3 ^ b'.length) := (by decide : Odd 3).pow
    have h2 : Even (2 ^ (c : ℕ) * invOffset b') := by
      obtain ⟨e, he⟩ : ∃ e, (c : ℕ) = e + 1 := ⟨(c : ℕ) - 1, by have := c.pos; omega⟩
      rw [he, pow_succ', mul_assoc]
      exact even_two_mul _
    exact h3.add_even h2

/-- For any nonempty `b : List ℕ+`, `0 < invOffset b`. -/
theorem invOffset_pos {b : List ℕ+} (hb : b ≠ []) : 0 < invOffset b := by
  cases b with
  | nil => contradiction
  | cons c b' => rw [invOffset_cons]; positivity

/-- For any nonempty `b : List ℕ+`, `2 ^ wordSum b - 3 ^ b.length` is odd (and hence nonzero). -/
theorem odd_two_pow_sub_three_pow {b : List ℕ+} (hb : b ≠ []) :
    Odd ((2 : ℤ) ^ wordSum b - (3 : ℤ) ^ b.length) := by
  have hsum : 1 ≤ wordSum b :=
    (Nat.succ_le_of_lt (List.length_pos_of_ne_nil hb)).trans (length_le_wordSum b)
  obtain ⟨s, hs⟩ : ∃ s, wordSum b = s + 1 := ⟨wordSum b - 1, by omega⟩
  have hev : Even ((2 : ℤ) ^ wordSum b) := by rw [hs, pow_succ']; exact even_two_mul _
  exact hev.sub_odd ((by decide : Odd (3 : ℤ)).pow)

/-- For any nonempty `b : List ℕ+`, `(2 : ℚ) ^ wordSum b - (3 : ℚ) ^ b.length ≠ 0`. -/
theorem two_pow_wordSum_sub_three_pow_ne_zero {b : List ℕ+} (hb : b ≠ []) :
    (2 : ℚ) ^ wordSum b - (3 : ℚ) ^ b.length ≠ 0 := by
  have hodd := odd_two_pow_sub_three_pow hb
  have hne : ((2 : ℤ) ^ wordSum b - (3 : ℤ) ^ b.length) ≠ 0 := by
    intro h0
    rw [h0] at hodd
    exact (by decide : ¬ Odd (0 : ℤ)) hodd
  exact_mod_cast hne

/-- The rational number `C⁻¹([(b)])` corresponding to a purely periodic block `b : List ℕ+`,
given by `invOffset b / (2 ^ wordSum b - 3 ^ b.length)` (returning `0` on `[]`). -/
def periodicRat (b : List ℕ+) : ℚ :=
  (invOffset b : ℚ) / ((2 : ℚ) ^ wordSum b - (3 : ℚ) ^ b.length)

/-- Definitional unfolding of `periodicRat`. -/
theorem periodicRat_def (b : List ℕ+) :
    periodicRat b = (invOffset b : ℚ) / ((2 : ℚ) ^ wordSum b - (3 : ℚ) ^ b.length) := by
  rfl

/-- Fixed-point equation for `periodicRat b`: `invWord b (periodicRat b) = periodicRat b`. -/
theorem invWord_periodicRat {b : List ℕ+} (hb : b ≠ []) :
    invWord b (periodicRat b) = periodicRat b := by
  have h3 : (3 : ℚ) ^ b.length ≠ 0 := by positivity
  have hd : (2 : ℚ) ^ wordSum b - (3 : ℚ) ^ b.length ≠ 0 :=
    two_pow_wordSum_sub_three_pow_ne_zero hb
  have hmul := three_pow_mul_invWord b (periodicRat b)
  have hbal : ((2 : ℚ) ^ wordSum b - (3 : ℚ) ^ b.length) * periodicRat b = (invOffset b : ℚ) := by
    rw [periodicRat_def]
    field_simp [hd]
  apply mul_left_cancel₀ h3
  linarith

/-- `q = periodicRat b` iff `invWord b q = q` (for nonempty `b`). -/
theorem eq_periodicRat_iff_invWord_eq {b : List ℕ+} (hb : b ≠ []) {q : ℚ} :
    q = periodicRat b ↔ invWord b q = q := by
  have hd : (2 : ℚ) ^ wordSum b - (3 : ℚ) ^ b.length ≠ 0 :=
    two_pow_wordSum_sub_three_pow_ne_zero hb
  constructor
  · rintro rfl; exact invWord_periodicRat hb
  · intro hfix
    have hmul := three_pow_mul_invWord b q
    rw [hfix] at hmul
    have hbal : ((2 : ℚ) ^ wordSum b - (3 : ℚ) ^ b.length) * q = (invOffset b : ℚ) := by linarith
    rw [periodicRat_def, eq_div_iff hd, mul_comm]
    exact hbal

/-- `periodicRat b` belongs to `QOdd` for every nonempty `b`. -/
theorem isQOdd_periodicRat {b : List ℕ+} (hb : b ≠ []) : IsQOdd (periodicRat b) := by
  rw [isQOdd_iff_exists_odd_div]
  refine ⟨(invOffset b : ℤ), (2 : ℤ) ^ wordSum b - (3 : ℤ) ^ b.length, ?_,
    odd_two_pow_sub_three_pow hb, ?_⟩
  · exact Int.odd_iff.mpr (by exact_mod_cast Nat.odd_iff.mp (odd_invOffset hb))
  · rw [periodicRat_def]; push_cast; rfl

/-- Extract `IsQOdd` from `IsCollatzAdmissible`. -/
theorem IsCollatzAdmissible.isQOdd {q : ℚ} (hq : IsCollatzAdmissible q) : IsQOdd q :=
  (cast (isCollatzAdmissible_def q) hq).1

/-- Extract the non-hitting condition from `IsCollatzAdmissible`. -/
theorem IsCollatzAdmissible.iterate_ne {q : ℚ} (hq : IsCollatzAdmissible q) (k : ℕ) :
    collatzNext^[k] q ≠ -1 / 3 :=
  (cast (isCollatzAdmissible_def q) hq).2 k

/-- Extract `IsCollatzAdmissible` from `IsEvPeriodicRat`. -/
theorem IsEvPeriodicRat.isCollatzAdmissible {q : ℚ} (hq : IsEvPeriodicRat q) :
    IsCollatzAdmissible q :=
  (cast (isEvPeriodicRat_def q) hq).1

private lemma invStep_collatz_spec (c : ℕ+) {q : ℚ} (hq : IsQOdd q) :
    IsQOdd (invStep c q) ∧ collatzExponent (invStep c q) = (c : ℕ) ∧
      collatzNext (invStep c q) = q := by
  have hq' := (isQOdd_iff q).mp hq
  have hstep : 3 * invStep c q + 1 = (2 : ℚ) ^ (c : ℕ) * q := by
    rw [invStep_def]; ring
  have hodd : IsQOdd (invStep c q) := by
    rw [isQOdd_iff_exists_odd_div]
    refine ⟨(2 : ℤ) ^ (c : ℕ) * q.num - q.den, 3 * q.den, ?_, ?_, ?_⟩
    · obtain ⟨e, he⟩ : ∃ e, (c : ℕ) = e + 1 := ⟨(c : ℕ) - 1, by have := c.pos; omega⟩
      have hev : Even ((2 : ℤ) ^ (c : ℕ) * q.num) := by
        rw [he, pow_succ', mul_assoc]; exact even_two_mul _
      exact hev.sub_odd (Int.odd_iff.mpr (by exact_mod_cast Nat.odd_iff.mp hq'.2))
    · exact (by decide : Odd (3 : ℤ)).mul
        (Int.odd_iff.mpr (by exact_mod_cast Nat.odd_iff.mp hq'.2))
    · rw [invStep_def]
      conv_lhs => rw [← Rat.num_div_den q]
      have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      push_cast; field_simp [hqd]
  exact ⟨hodd, collatzNext_of_exact c.pos hq hstep⟩

/-- `invWord a` preserves `IsQOdd`. -/
theorem isQOdd_invWord {a : List ℕ+} {q : ℚ} (hq : IsQOdd q) : IsQOdd (invWord a q) := by
  induction a with
  | nil => simpa using hq
  | cons c a ih => rw [invWord_cons]; exact (invStep_collatz_spec c ih).1

/-- `invWord a` preserves `IsCollatzAdmissible`, and computes the exact prefix of `collatzRep`. -/
theorem isCollatzAdmissible_invWord {a : List ℕ+} {q : ℚ} (hq : IsCollatzAdmissible q) :
    IsCollatzAdmissible (invWord a q) := by
  induction a with
  | nil => simpa using hq
  | cons c a ih =>
    rw [invWord_cons]
    obtain ⟨hodd, _, hnext⟩ := invStep_collatz_spec c ih.isQOdd
    rw [isCollatzAdmissible_def]
    refine ⟨hodd, fun k hk ↦ ?_⟩
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      have h0 : 3 * invStep c (invWord a q) + 1 = 0 := by rw [hk]; norm_num
      have h1 : 3 * invStep c (invWord a q) + 1 = (2 : ℚ) ^ (c : ℕ) * invWord a q := by
        rw [invStep_def]; ring
      rw [h1] at h0
      exact ih.isQOdd.ne_zero ((mul_eq_zero.mp h0).resolve_left (by positivity))
    | succ k =>
      rw [Function.iterate_succ_apply, hnext] at hk
      exact ih.iterate_ne k hk

/-- Iterates of `collatzNext` on `invWord a q` for `IsQOdd q` recover `q` after `a.length` steps
and match `a` on the first `a.length` partial quotients. -/
theorem collatzNext_iterate_invWord (a : List ℕ+) {q : ℚ} (hq : IsQOdd q) :
    collatzNext^[a.length] (invWord a q) = q ∧
      ∀ (i : ℕ) (hi : i < a.length),
        collatzNext^[i] (invWord a q) = invWord (a.drop i) q ∧
        collatzExponent (collatzNext^[i] (invWord a q)) = (a[i] : ℕ) := by
  induction a with
  | nil => simp
  | cons c a ih =>
    obtain ⟨_, hexp_c, hnext_c⟩ := invStep_collatz_spec c (isQOdd_invWord hq)
    have hlen : collatzNext^[(c :: a).length] (invWord (c :: a) q) = q := by
      rw [List.length_cons, Function.iterate_succ_apply, invWord_cons, hnext_c, ih.1]
    refine ⟨hlen, fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      simp only [Function.iterate_zero, id_eq, List.drop_zero, List.getElem_cons_zero]
      exact ⟨trivial, hexp_c⟩
    | succ i =>
      have hi' : i < a.length := Nat.lt_of_succ_lt_succ hi
      rw [Function.iterate_succ_apply, invWord_cons, hnext_c]
      simpa using ih.2 i hi'

private lemma iterate_mod_eq_of_period {α : Type*} {f : α → α} {x : α} {n : ℕ}
    (_hn : 0 < n) (hfix : f^[n] x = x) (k : ℕ) : f^[k % n] x = f^[k] x := by
  have hdiv := Nat.div_add_mod k n
  have hstep : ∀ q : ℕ, f^[n * q + k % n] x = f^[k % n] x := by
    intro q
    induction q with
    | zero => simp
    | succ q ihq =>
      rw [Nat.mul_succ, add_right_comm, add_comm (n * q + k % n) n,
        Function.iterate_add_apply, ihq, ← Function.iterate_add_apply, add_comm,
        Function.iterate_add_apply, hfix]
  simpa [hdiv] using (hstep (k / n)).symm

/-- `periodicRat b` is Collatz-admissible and fixed after `b.length` steps (`IsAbsPeriodicRat`).
-/
theorem isAbsPeriodicRat_periodicRat {b : List ℕ+} (hb : b ≠ []) :
    IsAbsPeriodicRat (periodicRat b) := by
  have hodd := isQOdd_periodicRat hb
  have hiter := (collatzNext_iterate_invWord b hodd).1
  rw [invWord_periodicRat hb] at hiter
  have hadm : IsCollatzAdmissible (periodicRat b) := by
    rw [isCollatzAdmissible_def]
    refine ⟨hodd, fun k hk ↦ ?_⟩
    have hmod := iterate_mod_eq_of_period (List.length_pos_of_ne_nil hb) hiter k
    rw [← hmod] at hk
    have hlt : k % b.length < b.length := Nat.mod_lt k (List.length_pos_of_ne_nil hb)
    have hdrop := ((collatzNext_iterate_invWord b hodd).2 (k % b.length) hlt).1
    rw [invWord_periodicRat hb] at hdrop
    rw [hdrop] at hk
    have h3eq : 3 * invWord (b.drop (k % b.length)) (periodicRat b) + 1 = 0 := by
      rw [hk]; norm_num
    have hne_nil : b.drop (k % b.length) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    cases hd : b.drop (k % b.length) with
    | nil => exact hne_nil hd
    | cons d rest =>
      rw [hd, invWord_cons] at h3eq
      have hstep : 3 * invStep d (invWord rest (periodicRat b)) + 1 =
          (2 : ℚ) ^ (d : ℕ) * invWord rest (periodicRat b) := by rw [invStep_def]; ring
      rw [hstep] at h3eq
      exact (isQOdd_invWord hodd).ne_zero ((mul_eq_zero.mp h3eq).resolve_left (by positivity))
  rw [isAbsPeriodicRat_def]
  exact ⟨hadm, b.length, List.length_pos_of_ne_nil hb, hiter⟩

/-- `periodicRat b` is Collatz-admissible for every nonempty `b`. -/
theorem isCollatzAdmissible_periodicRat {b : List ℕ+} (hb : b ≠ []) :
    IsCollatzAdmissible (periodicRat b) :=
  (cast (isAbsPeriodicRat_def _) (isAbsPeriodicRat_periodicRat hb)).1

/-- Exact Collatz representation of `periodicRat b`: `collatzRep (periodicRat b) k =
b[k % b.length]`. -/
theorem collatzRep_periodicRat {b : List ℕ+} (hb : b ≠ []) (k : ℕ) :
    collatzRep (periodicRat b) k =
      b[k % b.length]'(Nat.mod_lt k (List.length_pos_of_ne_nil hb)) := by
  have hadm := isCollatzAdmissible_periodicRat hb
  have hlen_pos : 0 < b.length := List.length_pos_of_ne_nil hb
  have hfix : collatzNext^[b.length] (periodicRat b) = periodicRat b := by
    have := (collatzNext_iterate_invWord b hadm.isQOdd).1
    rwa [invWord_periodicRat hb] at this
  have hmod := iterate_mod_eq_of_period hlen_pos hfix k
  have hlt : k % b.length < b.length := Nat.mod_lt k hlen_pos
  have hexp := ((collatzNext_iterate_invWord b hadm.isQOdd).2 (k % b.length) hlt).2
  rw [invWord_periodicRat hb] at hexp
  apply PNat.coe_inj.mp
  rw [collatzRep_val_eq hadm k, ← hmod, hexp]

/-- Infinite eventually periodic sequence `[a₁, ..., a_m, (b₁, ..., b_n)]`. -/
def evPeriodicSeq (a b : List ℕ+) (hb : b ≠ []) (k : ℕ) : ℕ+ :=
  if h : k < a.length then a[k] else b[(k - a.length) % b.length]'(
    Nat.mod_lt _ (List.length_pos_of_ne_nil hb))

/-- Evaluation of `evPeriodicSeq` on prefix indices `k < a.length`. -/
@[simp]
theorem evPeriodicSeq_lt (a b : List ℕ+) (hb : b ≠ []) {k : ℕ} (hk : k < a.length) :
    evPeriodicSeq a b hb k = a[k] := by
  simp [evPeriodicSeq, hk]

/-- Evaluation of `evPeriodicSeq` on periodic tail indices `a.length ≤ k`. -/
theorem evPeriodicSeq_ge (a b : List ℕ+) (hb : b ≠ []) {k : ℕ} (hk : a.length ≤ k) :
    evPeriodicSeq a b hb k = b[(k - a.length) % b.length]'(
      Nat.mod_lt _ (List.length_pos_of_ne_nil hb)) := by
  have hnot : ¬ k < a.length := by omega
  simp [evPeriodicSeq, hnot]

/-- `evPeriodicSeq a b hb` is eventually periodic. -/
theorem isEvPeriodicSeq_evPeriodicSeq (a b : List ℕ+) (hb : b ≠ []) :
    IsEvPeriodicSeq (evPeriodicSeq a b hb) := by
  rw [isEvPeriodicSeq_def]
  refine ⟨a.length, b.length, List.length_pos_of_ne_nil hb, fun k ↦ ?_⟩
  rw [evPeriodicSeq_ge a b hb (by omega), evPeriodicSeq_ge a b hb (by omega)]
  have hmod : (a.length + k + b.length - a.length) % b.length =
      (a.length + k - a.length) % b.length := by
    have : a.length + k + b.length - a.length = (a.length + k - a.length) + b.length := by omega
    rw [this, Nat.add_mod_right]
  simp only [hmod]

/-- The rational number `C⁻¹([a₁, ..., a_m, (b₁, ..., b_n)])` corresponding to an eventually
periodic sequence with preperiod `a` and nonempty period `b`. -/
def evPeriodicRat (a b : List ℕ+) : ℚ :=
  invWord a (periodicRat b)

/-- Definitional unfolding of `evPeriodicRat`. -/
theorem evPeriodicRat_def (a b : List ℕ+) :
    evPeriodicRat a b = invWord a (periodicRat b) := by
  rfl

@[simp]
theorem evPeriodicRat_nil_left (b : List ℕ+) : evPeriodicRat [] b = periodicRat b := by
  simp [evPeriodicRat_def]

@[simp]
theorem evPeriodicRat_cons_left (c : ℕ+) (a b : List ℕ+) :
    evPeriodicRat (c :: a) b = invStep c (evPeriodicRat a b) := by
  simp [evPeriodicRat_def]

@[simp]
theorem evPeriodicRat_append_left (a₁ a₂ b : List ℕ+) :
    evPeriodicRat (a₁ ++ a₂) b = invWord a₁ (evPeriodicRat a₂ b) := by
  simp [evPeriodicRat_def]

/-- `evPeriodicRat a b` is Collatz-admissible for every nonempty `b`. -/
theorem isCollatzAdmissible_evPeriodicRat (a b : List ℕ+) (hb : b ≠ []) :
    IsCollatzAdmissible (evPeriodicRat a b) :=
  isCollatzAdmissible_invWord (isCollatzAdmissible_periodicRat hb)

/-- Forward Collatz iterate of `evPeriodicRat a b` after `a.length` steps equals
`periodicRat b`. -/
theorem collatzNext_iterate_evPeriodicRat_length (a b : List ℕ+) (hb : b ≠ []) :
    collatzNext^[a.length] (evPeriodicRat a b) = periodicRat b :=
  (collatzNext_iterate_invWord a (isQOdd_periodicRat hb)).1

/-- `evPeriodicRat a b` is eventually periodic under `collatzNext`. -/
theorem isEvPeriodicRat_evPeriodicRat (a b : List ℕ+) (hb : b ≠ []) :
    IsEvPeriodicRat (evPeriodicRat a b) := by
  rw [isEvPeriodicRat_def]
  refine ⟨isCollatzAdmissible_evPeriodicRat a b hb, a.length, b.length,
    List.length_pos_of_ne_nil hb, ?_⟩
  rw [add_comm a.length b.length, Function.iterate_add_apply,
    collatzNext_iterate_evPeriodicRat_length a b hb]
  have hper := (collatzNext_iterate_invWord b (isQOdd_periodicRat hb)).1
  rwa [invWord_periodicRat hb] at hper

/-- Existence part of Lemma 2.10: `collatzRep (evPeriodicRat a b) = evPeriodicSeq a b hb`. -/
theorem collatzRep_evPeriodicRat (a b : List ℕ+) (hb : b ≠ []) :
    collatzRep (evPeriodicRat a b) = evPeriodicSeq a b hb := by
  funext k
  have hadm := isCollatzAdmissible_evPeriodicRat a b hb
  by_cases hk : k < a.length
  · rw [evPeriodicSeq_lt a b hb hk]
    apply PNat.coe_inj.mp
    rw [collatzRep_val_eq hadm k]
    exact ((collatzNext_iterate_invWord a (isQOdd_periodicRat hb)).2 k hk).2
  · rw [evPeriodicSeq_ge a b hb (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, k = a.length + j := ⟨k - a.length, by omega⟩
    rw [collatzRep_add, collatzNext_iterate_evPeriodicRat_length a b hb, collatzRep_periodicRat hb]
    simp

private lemma eq_invWord_prefix_of_admissible {q : ℚ} (hq : IsCollatzAdmissible q) (m : ℕ) :
    q = invWord (List.ofFn fun i : Fin m ↦ collatzRep q i) (collatzNext^[m] q) := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, invWord_cons]
    have ih' := ih hq.next
    have hshift : (List.ofFn fun i : Fin m ↦ collatzRep (collatzNext q) i) =
        List.ofFn fun i : Fin m ↦ collatzRep q i.succ := by
      congr 1; funext i; exact (collatzRep_succ q i).symm
    rw [hshift] at ih'
    have hstep1 : invStep (collatzRep q 0) (collatzNext q) = q := by
      have h1 := collatzNext_iterate_succ_eq hq 0
      simp only [Nat.zero_add, Function.iterate_one, Function.iterate_zero, id_eq] at h1
      rw [invStep_def, h1]
      have hpow : (2 : ℚ) ^ (collatzRep q 0 : ℕ) ≠ 0 := by positivity
      field_simp [hpow]; ring
    rw [← Function.iterate_succ_apply collatzNext m q] at ih'
    rw [← ih']
    simpa using hstep1.symm

/-- Global injectivity of `collatzRep` on Collatz-admissible rationals: two admissible rationals
with the same Collatz sequence must be equal. -/
theorem collatzRep_injective {q₁ q₂ : ℚ} (h₁ : IsCollatzAdmissible q₁)
    (h₂ : IsCollatzAdmissible q₂) (heq : collatzRep q₁ = collatzRep q₂) : q₁ = q₂ := by
  by_contra hne
  have hdiff_ne : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
  set m : ℕ := (padicValRat 2 (q₁ - q₂)).natAbs + 1
  let w : List ℕ+ := List.ofFn fun i : Fin m ↦ collatzRep q₁ i
  have hw_len : w.length = m := List.length_ofFn
  have hw2 : w = List.ofFn fun i : Fin m ↦ collatzRep q₂ i := by simp only [w, heq]
  have hq1 : q₁ = invWord w (collatzNext^[m] q₁) := eq_invWord_prefix_of_admissible h₁ m
  have hq2 : q₂ = invWord w (collatzNext^[m] q₂) := by
    rw [hw2]; exact eq_invWord_prefix_of_admissible h₂ m
  have hdiff : q₁ - q₂ = ((2 : ℚ) ^ wordSum w / (3 : ℚ) ^ m) *
      (collatzNext^[m] q₁ - collatzNext^[m] q₂) := by
    conv_lhs => rw [hq1, hq2]
    rw [invWord_sub_invWord, hw_len]
  have hr1 : IsQOdd (collatzNext^[m] q₁) := (h₁.iterate m).isQOdd
  have hr2 : IsQOdd (collatzNext^[m] q₂) := (h₂.iterate m).isQOdd
  have hrm_ne : collatzNext^[m] q₁ - collatzNext^[m] q₂ ≠ 0 := by
    intro hr0; rw [hr0, mul_zero] at hdiff; exact hdiff_ne hdiff
  have hval_r1 : padicValRat 2 (collatzNext^[m] q₁) = 0 :=
    ((isQOdd_iff_padicValRat_eq_zero _).mp hr1).2
  have hval_r2 : padicValRat 2 (-collatzNext^[m] q₂) = 0 := by
    rw [padicValRat.neg]; exact ((isQOdd_iff_padicValRat_eq_zero _).mp hr2).2
  have hval_rm : 0 ≤ padicValRat 2 (collatzNext^[m] q₁ - collatzNext^[m] q₂) := by
    have hmin := padicValRat.min_le_padicValRat_add (p := 2)
      (q := collatzNext^[m] q₁) (r := -collatzNext^[m] q₂) (by simpa [sub_eq_add_neg] using hrm_ne)
    rw [hval_r1, hval_r2, min_self] at hmin
    simpa [sub_eq_add_neg] using hmin
  have hval_3 : padicValRat 2 ((3 : ℚ) ^ m) = 0 := by
    have h3odd : IsQOdd (3 : ℚ) := isQOdd_natCast.mpr (by decide)
    rw [padicValRat.pow, ((isQOdd_iff_padicValRat_eq_zero _).mp h3odd).2, mul_zero]
  have hval_scale : padicValRat 2 ((2 : ℚ) ^ wordSum w / (3 : ℚ) ^ m) = (wordSum w : ℤ) := by
    have h2self : padicValRat 2 (2 : ℚ) = 1 := by
      simpa using padicValRat.self (p := 2) (by norm_num)
    rw [padicValRat.div (by positivity) (by positivity), padicValRat.pow, h2self, mul_one,
      hval_3, sub_zero]
  have hval_diff : (wordSum w : ℤ) ≤ padicValRat 2 (q₁ - q₂) := by
    rw [hdiff, padicValRat.mul (by positivity) hrm_ne, hval_scale]; linarith
  have hm_le : (m : ℤ) ≤ (wordSum w : ℤ) := by exact_mod_cast (hw_len ▸ length_le_wordSum w)
  have hm_gt : padicValRat 2 (q₁ - q₂) < (m : ℤ) := by simp only [m]; omega
  omega

/-- Uniqueness part of Lemma 2.10: any admissible rational whose Collatz sequence equals
`evPeriodicSeq a b hb` must equal `evPeriodicRat a b`. -/
theorem eq_evPeriodicRat_of_collatzRep_eq {q : ℚ} (hq : IsCollatzAdmissible q)
    {a b : List ℕ+} (hb : b ≠ []) (hrep : collatzRep q = evPeriodicSeq a b hb) :
    q = evPeriodicRat a b :=
  collatzRep_injective hq (isCollatzAdmissible_evPeriodicRat a b hb)
    (hrep.trans (collatzRep_evPeriodicRat a b hb).symm)

/-- Representation invariance: equal eventually periodic sequences yield equal `evPeriodicRat`
values. -/
theorem evPeriodicRat_congr {a₁ b₁ a₂ b₂ : List ℕ+} (hb₁ : b₁ ≠ []) (hb₂ : b₂ ≠ [])
    (heq : evPeriodicSeq a₁ b₁ hb₁ = evPeriodicSeq a₂ b₂ hb₂) :
    evPeriodicRat a₁ b₁ = evPeriodicRat a₂ b₂ :=
  collatzRep_injective (isCollatzAdmissible_evPeriodicRat a₁ b₁ hb₁)
    (isCollatzAdmissible_evPeriodicRat a₂ b₂ hb₂)
    ((collatzRep_evPeriodicRat a₁ b₁ hb₁).trans
      (heq.trans (collatzRep_evPeriodicRat a₂ b₂ hb₂).symm))

private lemma evPeriodicSeq_slices_eq {s : ℕ → ℕ+} {m n : ℕ}
    (hper : ∀ k : ℕ, s (m + k + n) = s (m + k))
    (hb : (List.ofFn fun i : Fin n ↦ s (m + i)) ≠ []) :
    evPeriodicSeq (List.ofFn fun i : Fin m ↦ s i) (List.ofFn fun i : Fin n ↦ s (m + i)) hb = s := by
  let a : List ℕ+ := List.ofFn fun i : Fin m ↦ s i
  let b : List ℕ+ := List.ofFn fun i : Fin n ↦ s (m + i)
  funext k
  by_cases hk : k < m
  · have hk' : k < a.length := by simpa [a] using hk
    rw [evPeriodicSeq_lt a b hb hk']
    simp [a]
  · have hk' : a.length ≤ k := by simpa [a] using Nat.le_of_not_lt hk
    rw [evPeriodicSeq_ge a b hb hk']
    have hal : a.length = m := List.length_ofFn
    have hbl : b.length = n := List.length_ofFn
    rw [hal]
    have hstep : ∀ q_iter : ℕ, s (m + (q_iter * n + (k - m) % n)) = s (m + (k - m) % n) := by
      intro q_iter
      induction q_iter with
      | zero => simp
      | succ q_iter ihq => rw [Nat.succ_mul, add_right_comm, ← add_assoc, hper, ihq]
    have hdiv : k = m + ((k - m) / n * n + (k - m) % n) := by
      have hdm : n * ((k - m) / n) + (k - m) % n = k - m := Nat.div_add_mod (k - m) n
      rw [mul_comm] at hdm
      omega
    simp only [b, List.getElem_ofFn, hbl]
    conv_rhs => rw [hdiv]
    exact (hstep ((k - m) / n)).symm

/-- An admissible rational `q` is eventually periodic under `collatzNext` iff its sequence
`collatzRep q` is eventually periodic. -/
theorem isEvPeriodicRat_iff_isEvPeriodicSeq {q : ℚ} (hq : IsCollatzAdmissible q) :
    IsEvPeriodicRat q ↔ IsEvPeriodicSeq (collatzRep q) := by
  constructor
  · exact IsEvPeriodicRat.isEvPeriodicSeq
  · intro hs
    obtain ⟨m, n, hn, hper⟩ := (cast (isEvPeriodicSeq_def _) hs)
    let a : List ℕ+ := List.ofFn fun i : Fin m ↦ collatzRep q i
    let b : List ℕ+ := List.ofFn fun i : Fin n ↦ collatzRep q (m + i)
    have hb : b ≠ [] := List.ne_nil_of_length_pos (by simp [b]; omega)
    have hev : collatzRep q = evPeriodicSeq a b hb :=
      (evPeriodicSeq_slices_eq hper hb).symm
    rw [eq_evPeriodicRat_of_collatzRep_eq hq hb hev]
    exact isEvPeriodicRat_evPeriodicRat a b hb

/-- Noncomputable inverse `cInv s` of `collatzRep` on eventually periodic sequences `s : ℕ → ℕ+`
(totalized to `0` if `s` is not eventually periodic). -/
noncomputable def cInv (s : ℕ → ℕ+) : ℚ := by
  classical
  exact if h : ∃ m n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, s (m + k + n) = s (m + k) then
    let m := h.choose
    let n := h.choose_spec.choose
    evPeriodicRat (List.ofFn fun i : Fin m ↦ s i) (List.ofFn fun i : Fin n ↦ s (m + i))
  else 0

/-- Characteristic specification of `cInv`: for any eventually periodic sequence `s`, `cInv s` is
the unique admissible rational with `collatzRep (cInv s) = s`. -/
theorem cInv_spec {s : ℕ → ℕ+} (hs : IsEvPeriodicSeq s) :
    IsEvPeriodicRat (cInv s) ∧ collatzRep (cInv s) = s := by
  classical
  have hs' : ∃ m n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, s (m + k + n) = s (m + k) :=
    cast (isEvPeriodicSeq_def s) hs
  have hdef : cInv s = evPeriodicRat (List.ofFn fun i : Fin hs'.choose ↦ s i)
      (List.ofFn fun i : Fin hs'.choose_spec.choose ↦ s (hs'.choose + i)) := by
    simp only [cInv]
    split_ifs
    rfl
  set m := hs'.choose
  set n := hs'.choose_spec.choose
  have hn : 1 ≤ n := hs'.choose_spec.choose_spec.1
  have hper := hs'.choose_spec.choose_spec.2
  let a : List ℕ+ := List.ofFn fun i : Fin m ↦ s i
  let b : List ℕ+ := List.ofFn fun i : Fin n ↦ s (m + i)
  have hb : b ≠ [] := List.ne_nil_of_length_pos (by simp [b]; omega)
  have heq : evPeriodicSeq a b hb = s := evPeriodicSeq_slices_eq hper hb
  rw [hdef]
  exact ⟨isEvPeriodicRat_evPeriodicRat a b hb, (collatzRep_evPeriodicRat a b hb).trans heq⟩

/-- Corollary 2.11: `collatzRep` and `cInv` induce a bijection between eventually periodic
Collatz-admissible rationals and eventually periodic sequences of positive integers. -/
noncomputable def collatzRepEquiv :
    {q : ℚ // IsEvPeriodicRat q} ≃ {s : ℕ → ℕ+ // IsEvPeriodicSeq s} where
  toFun q := ⟨collatzRep q.1, q.2.isEvPeriodicSeq⟩
  invFun s := ⟨cInv s.1, (cInv_spec s.2).1⟩
  left_inv q := by
    ext
    have hspec := cInv_spec q.2.isEvPeriodicSeq
    exact collatzRep_injective hspec.1.isCollatzAdmissible q.2.isCollatzAdmissible hspec.2
  right_inv s := by
    ext k
    exact congrFun (cInv_spec s.2).2 k

@[simp]
theorem collatzRepEquiv_apply (q : {q : ℚ // IsEvPeriodicRat q}) :
    (collatzRepEquiv q).1 = collatzRep q.1 := by
  rfl

@[simp]
theorem collatzRepEquiv_symm_apply (s : {s : ℕ → ℕ+ // IsEvPeriodicSeq s}) :
    (collatzRepEquiv.symm s).1 = cInv s.1 := by
  rfl

end Papers.arxiv_2504_07970
