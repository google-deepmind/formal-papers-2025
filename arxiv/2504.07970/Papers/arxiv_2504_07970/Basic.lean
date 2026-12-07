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

public import PaperLib.NumberTheory.Collatz.Accelerated
public import Mathlib.Data.PNat.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicValRat

/-!
# Odd-Numerator Odd-Denominator Rationals and the Collatz Representation

This module formalizes Section 2 of *Collatz Representations With Bounded Partial Quotients*
(`arXiv:2504.07970v4`), defining the set $\mathbb{Q}^{\mathrm{odd}}$ of rational numbers with
odd reduced numerator and odd denominator, the accelerated rational Collatz step, the Collatz
representation $C$, periodicity notions, and concrete examples.

## Main declarations

- `Papers.«arxiv-2504.07970».IsQOdd`, `Papers.«arxiv-2504.07970».QOdd`:
  rationals with odd reduced numerator and odd reduced denominator, bridged to
  `padicValRat 2 q = 0` via `TauCeti.NumberTheory.Padics.PadicValRat.eq_zero_iff`.
- `Papers.«arxiv-2504.07970».collatzExponent`, `Papers.«arxiv-2504.07970».collatzNext`,
  `Papers.«arxiv-2504.07970».IsCollatzAdmissible`, `Papers.«arxiv-2504.07970».collatzRep`:
  the rational Collatz algorithm and infinite sequence of positive partial quotients.
- `Papers.«arxiv-2504.07970».collatzNext_step_spec`: one-step preservation of `IsQOdd` and
  positivity of partial quotients whenever `q ≠ -1 / 3`.
- `Papers.«arxiv-2504.07970».isCollatzAdmissible_neg_one_div_three`,
  `Papers.«arxiv-2504.07970».isCollatzAdmissible_neg_five_div_nine`: counterexamples at
  `-1 / 3` and `-5 / 9` where the orbit hits `3 * q + 1 = 0`.
- `Papers.«arxiv-2504.07970».collatzRep_natCast`: bridge to
  `PaperLib.NumberTheory.Collatz.Accelerated`.
- `Papers.«arxiv-2504.07970».IsAbsPeriodicSeq`, `Papers.«arxiv-2504.07970».IsEvPeriodicSeq`,
  `Papers.«arxiv-2504.07970».IsAbsPeriodicRat`, `Papers.«arxiv-2504.07970».IsEvPeriodicRat`.
- `Papers.«arxiv-2504.07970».collatzRep_one`, `Papers.«arxiv-2504.07970».collatzRep_neg_one`.

## Source correspondence

- `main.tex` Section 2:
  - Definition (line 72): `IsQOdd`, `QOdd`.
  - Definition (lines 73–79) & Definition (line 82): `collatzExponent`, `collatzNext`,
    `collatzRep`.
  - Remark (line 83) & Eq. (1) (line 88): `collatzNext_step_spec`,
    `three_mul_add_one_num_of_not_dvd`, `three_mul_add_one_num_of_dvd`,
    `isCollatzAdmissible_of_not_three_dvd_den`.
  - Examples (lines 92–98): `collatzRep_one`, `collatzRep_neg_one` (additional Section 2, 3,
    and 4 concrete examples live in `Examples.lean`).
  - Periodicity definitions (lines 103–104): `IsAbsPeriodicSeq`, `IsEvPeriodicSeq`,
    `IsAbsPeriodicRat`, `IsEvPeriodicRat`.

## Formalization notes

- Remark (lines 83–89) asserts that the Collatz algorithm defines a total function
  `QOdd → (ℕ → ℕ+)`. At `-1 / 3 ∈ QOdd` (and preimages such as `-5 / 9`), `3 * q + 1 = 0`,
  whose `2`-adic valuation is not a finite positive integer and produces `0 ∉ QOdd`. We restrict
  well-definedness of `collatzRep` to `IsCollatzAdmissible`.
- Lines 103–104 transpose the preperiod length `k` and period length `n` in the subscript
  notation `[a₁, ..., aₙ, (aₙ₊₁, ..., aₙ₊ₖ)]`.
-/

public section

namespace Papers.arxiv_2504_07970

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Predicate expressing that a rational number `q` has odd reduced numerator and odd
denominator (`q ∈ ℚ^odd`). -/
def IsQOdd (q : ℚ) : Prop :=
  Odd q.num ∧ Odd q.den

/-- Definitional unfolding of `IsQOdd`. -/
theorem isQOdd_def (q : ℚ) : IsQOdd q = (Odd q.num ∧ Odd q.den) := by
  rfl

/-- Characterization of `IsQOdd`. -/
theorem isQOdd_iff (q : ℚ) : IsQOdd q ↔ Odd q.num ∧ Odd q.den := by
  rfl

/-- The set `ℚ^odd` of rational numbers with odd numerators and odd denominators. -/
def QOdd : Set ℚ :=
  {q : ℚ | IsQOdd q}

/-- Membership in `QOdd`. -/
@[simp]
theorem mem_qOdd_iff (q : ℚ) : q ∈ QOdd ↔ IsQOdd q := by
  rfl

/-- `IsQOdd q` implies `q ≠ 0`. -/
theorem IsQOdd.ne_zero {q : ℚ} (hq : IsQOdd q) : q ≠ 0 := by
  intro h0
  subst h0
  simp only [isQOdd_iff, Rat.num_zero] at hq
  exact (by decide : ¬ Odd (0 : ℤ)) hq.1

/-- Equivalence between `IsQOdd q` and non-divisibility of `q.num.natAbs` and `q.den` by `2`. -/
theorem isQOdd_iff_not_two_dvd (q : ℚ) :
    IsQOdd q ↔ ¬ 2 ∣ q.num.natAbs ∧ ¬ 2 ∣ q.den := by
  rw [isQOdd_iff, ← Int.not_even_iff_odd, ← Nat.not_even_iff_odd]
  have h1 : ¬ Even q.num ↔ ¬ 2 ∣ q.num.natAbs := by
    rw [even_iff_two_dvd]
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa [Int.natCast_natAbs] using Int.natAbs_dvd_natAbs.mpr h
    · simpa [Int.natCast_natAbs] using Int.natCast_dvd.mpr h
  have h2 : ¬ Even q.den ↔ ¬ 2 ∣ q.den := by
    rw [even_iff_two_dvd]
  exact and_congr h1 h2

/-- Bridge to `TauCeti.NumberTheory.Padics.PadicValRat.eq_zero_iff`:
`q ∈ ℚ^odd` if and only if `q ≠ 0` and `padicValRat 2 q = 0`. -/
theorem isQOdd_iff_padicValRat_eq_zero (q : ℚ) :
    IsQOdd q ↔ q ≠ 0 ∧ padicValRat 2 q = 0 := by
  constructor
  · intro hq
    refine ⟨hq.ne_zero, ?_⟩
    exact (padicValRat.eq_zero_iff hq.ne_zero).mpr ((isQOdd_iff_not_two_dvd q).mp hq)
  · rintro ⟨hq0, hval⟩
    exact (isQOdd_iff_not_two_dvd q).mpr ((padicValRat.eq_zero_iff hq0).mp hval)

private lemma natOdd_to_intOdd {n : ℕ} (hn : Odd n) : Odd (n : ℤ) :=
  Int.odd_iff.mpr (by exact_mod_cast Nat.odd_iff.mp hn)

/-- Any rational representable as a quotient `x / y` of two odd integers belongs to `QOdd`, and
conversely every element of `QOdd` has this form. -/
theorem isQOdd_iff_exists_odd_div (q : ℚ) :
    IsQOdd q ↔ ∃ x y : ℤ, Odd x ∧ Odd y ∧ q = (x : ℚ) / (y : ℚ) := by
  constructor
  · intro hq
    refine ⟨q.num, q.den, hq.1, natOdd_to_intOdd hq.2, ?_⟩
    exact (Rat.num_div_den q).symm
  · rintro ⟨x, y, hx, hy, rfl⟩
    have hx0 : x ≠ 0 := by
      intro h0; subst h0; exact (by decide : ¬ Odd (0 : ℤ)) hx
    have hy0 : y ≠ 0 := by
      intro h0; subst h0; exact (by decide : ¬ Odd (0 : ℤ)) hy
    have hq0 : (x : ℚ) / (y : ℚ) ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.mpr hx0) (Int.cast_ne_zero.mpr hy0)
    rw [isQOdd_iff_padicValRat_eq_zero]
    refine ⟨hq0, ?_⟩
    have hdiv : (x : ℚ) / (y : ℚ) = Rat.divInt x y := Rat.intCast_div_eq_divInt x y
    rw [padicValRat.defn 2 hq0 hdiv]
    have hx2 : ¬ (2 : ℤ) ∣ x := fun h ↦
      (Int.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr h)
    have hy2 : ¬ (2 : ℤ) ∣ y := fun h ↦
      (Int.not_even_iff_odd.mpr hy) (even_iff_two_dvd.mpr h)
    have hm1 : multiplicity (2 : ℤ) x = 0 := multiplicity_eq_zero_of_not_dvd hx2
    have hm2 : multiplicity (2 : ℤ) y = 0 := multiplicity_eq_zero_of_not_dvd hy2
    simp [hm1, hm2]

/-- `0` is not in `QOdd`. -/
@[simp]
theorem not_isQOdd_zero : ¬ IsQOdd 0 :=
  fun h ↦ h.ne_zero rfl

/-- `1` is in `QOdd`. -/
@[simp]
theorem isQOdd_one : IsQOdd 1 := by
  simp [isQOdd_iff]

/-- `-1` is in `QOdd`. -/
@[simp]
theorem isQOdd_neg_one : IsQOdd (-1) := by
  simp [isQOdd_iff]

/-- `-1 / 3` is in `QOdd`. -/
theorem isQOdd_neg_one_div_three : IsQOdd (-1 / 3) := by
  rw [isQOdd_iff_exists_odd_div]
  refine ⟨-1, 3, by decide, by decide, ?_⟩
  norm_num

/-- `IsQOdd` is closed under negation. -/
theorem IsQOdd.neg {q : ℚ} (hq : IsQOdd q) : IsQOdd (-q) := by
  rw [isQOdd_iff, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den]
  exact ⟨Odd.neg hq.1, hq.2⟩

/-- An integer cast belongs to `QOdd` iff the integer is odd. -/
@[simp]
theorem isQOdd_intCast {n : ℤ} : IsQOdd (n : ℚ) ↔ Odd n := by
  simp [isQOdd_iff]

/-- A natural number cast belongs to `QOdd` iff the natural number is odd. -/
@[simp]
theorem isQOdd_natCast {n : ℕ} : IsQOdd (n : ℚ) ↔ Odd n := by
  rw [show (n : ℚ) = ((n : ℤ) : ℚ) by push_cast; rfl, isQOdd_intCast, Int.odd_iff, Nat.odd_iff]
  omega

/-- `IsQOdd` is closed under multiplication. -/
theorem IsQOdd.mul {q r : ℚ} (hq : IsQOdd q) (hr : IsQOdd r) : IsQOdd (q * r) := by
  rw [isQOdd_iff_padicValRat_eq_zero] at hq hr ⊢
  refine ⟨mul_ne_zero hq.1 hr.1, ?_⟩
  rw [padicValRat.mul hq.1 hr.1, hq.2, hr.2, add_zero]

/-- `IsQOdd` is closed under inversion. -/
theorem IsQOdd.inv {q : ℚ} (hq : IsQOdd q) : IsQOdd q⁻¹ := by
  rw [isQOdd_iff_padicValRat_eq_zero] at hq ⊢
  refine ⟨inv_ne_zero hq.1, ?_⟩
  rw [padicValRat.inv, hq.2, neg_zero]

/-- `IsQOdd` is closed under division. -/
theorem IsQOdd.div {q r : ℚ} (hq : IsQOdd q) (hr : IsQOdd r) : IsQOdd (q / r) :=
  div_eq_mul_inv q r ▸ hq.mul hr.inv

/-- The `2`-adic valuation of the numerator of `3 * q + 1`. -/
noncomputable def collatzExponent (q : ℚ) : ℕ :=
  padicValInt 2 (3 * q + 1).num

/-- Definitional unfolding of `collatzExponent`. -/
theorem collatzExponent_def (q : ℚ) :
    collatzExponent q = padicValInt 2 (3 * q + 1).num := by
  rfl

/-- One accelerated Collatz step on `ℚ`: `(3 * q + 1) / 2 ^ (collatzExponent q)`. -/
noncomputable def collatzNext (q : ℚ) : ℚ :=
  (3 * q + 1) / (2 : ℚ) ^ collatzExponent q

/-- Definitional unfolding of `collatzNext`. -/
theorem collatzNext_def (q : ℚ) :
    collatzNext q = (3 * q + 1) / (2 : ℚ) ^ collatzExponent q := by
  rfl

/-- Admissibility predicate for running the infinite Collatz algorithm on `q ∈ ℚ^odd`:
`q` has odd numerator and denominator and its orbit never hits `-1 / 3` (where `3 * q + 1 = 0`). -/
def IsCollatzAdmissible (q : ℚ) : Prop :=
  IsQOdd q ∧ ∀ k : ℕ, collatzNext^[k] q ≠ -1 / 3

/-- Definitional unfolding of `IsCollatzAdmissible`. -/
theorem isCollatzAdmissible_def (q : ℚ) :
    IsCollatzAdmissible q = (IsQOdd q ∧ ∀ k : ℕ, collatzNext^[k] q ≠ -1 / 3) := by
  rfl

private lemma int_three_mul_odd {a : ℤ} (ha : Odd a) : Odd (3 * a) :=
  (by decide : Odd (3 : ℤ)).mul ha

private lemma rat_three_mul_add_one_ne_zero {q : ℚ} (hq : q ≠ -1 / 3) : 3 * q + 1 ≠ 0 := by
  intro h
  apply hq
  linarith

private lemma coprime_int_add_of_coprime {a : ℤ} {d : ℕ} (hcop : a.natAbs.Coprime d) :
    (a + (d : ℤ)).natAbs.Coprime d := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ (a + (d : ℤ)).natAbs := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_right _ _)
  have hp_add : (p : ℤ) ∣ a + (d : ℤ) := by
    simpa [Int.natCast_natAbs] using Int.natCast_dvd.mpr hpa
  have hp_d : (p : ℤ) ∣ (d : ℤ) := Int.natCast_dvd.mpr hpd
  have hp_a : (p : ℤ) ∣ a := (Int.dvd_add_left hp_d).mp hp_add
  have hp_a_nat : p ∣ a.natAbs := by
    simpa [Int.natCast_natAbs] using Int.natAbs_dvd_natAbs.mpr hp_a
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_a_nat hpd)

private lemma odd_den_three_mul_add_one {q : ℚ} (hq : IsQOdd q) :
    Odd (3 * q + 1).den := by
  have hden_dvd : (3 * q + 1).den ∣ q.den := by
    have heq : 3 * q + 1 = Rat.divInt (3 * q.num + q.den) (q.den : ℤ) := by
      have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      conv_lhs => rw [← Rat.num_div_den q]
      rw [← Rat.intCast_div_eq_divInt]
      push_cast
      field_simp [hqd]
    have hnd := Rat.den_dvd (3 * q.num + q.den) (q.den : ℤ)
    rw [← heq] at hnd
    have hnd_nat : ((3 * q + 1).den : ℕ) ∣ ((q.den : ℤ).natAbs) :=
      Int.ofNat_dvd.mp (by simpa using hnd)
    simpa using hnd_nat
  exact hq.2.of_dvd_nat hden_dvd

/-- Explicit reduced numerator and denominator of `3 * q + 1` when `3 ∣ q.den`. -/
theorem three_mul_add_one_num_of_dvd {q : ℚ} (h3 : 3 ∣ q.den) :
    (3 * q + 1).num = q.num + (q.den : ℤ) / 3 ∧ (3 * q + 1).den = q.den / 3 := by
  obtain ⟨d, hd⟩ := h3
  have hd_pos : 0 < d := by
    have := q.den_pos
    omega
  have hd_nz : d ≠ 0 := hd_pos.ne'
  have hcop : (q.num + (d : ℤ)).natAbs.Coprime d := by
    have hqred : q.num.natAbs.Coprime q.den := q.reduced
    rw [hd] at hqred
    exact coprime_int_add_of_coprime (hqred.of_dvd_right (dvd_mul_left d 3))
  let r : ℚ := Rat.mk' (q.num + (d : ℤ)) d hd_nz hcop
  have heq : 3 * q + 1 = r := by
    have hr_div : r = ((q.num + (d : ℤ) : ℤ) : ℚ) / (d : ℚ) := by
      rw [show r = Rat.mk' (q.num + (d : ℤ)) d hd_nz hcop from rfl, Rat.mk_eq_divInt,
        ← Rat.intCast_div_eq_divInt]
      push_cast
      rfl
    rw [hr_div]
    conv_lhs => rw [← Rat.num_div_den q, hd]
    have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_nz
    push_cast
    field_simp [hdq]
  rw [heq]
  refine ⟨?_, ?_⟩
  · change q.num + (d : ℤ) = q.num + (q.den : ℤ) / 3
    rw [hd]
    push_cast
    omega
  · change d = q.den / 3
    rw [hd]
    omega

/-- Explicit reduced numerator and denominator of `3 * q + 1` when `¬ 3 ∣ q.den`. -/
theorem three_mul_add_one_num_of_not_dvd {q : ℚ} (h3 : ¬ 3 ∣ q.den) :
    (3 * q + 1).num = 3 * q.num + q.den ∧ (3 * q + 1).den = q.den := by
  have hcop : (3 * q.num + (q.den : ℤ)).natAbs.Coprime q.den := by
    have hqred : q.num.natAbs.Coprime q.den := q.reduced
    have h3cop : Nat.Coprime 3 q.den := Nat.prime_three.coprime_iff_not_dvd.mpr h3
    have hmul : (3 * q.num).natAbs.Coprime q.den := by
      rw [Int.natAbs_mul]
      exact h3cop.mul_left hqred
    exact coprime_int_add_of_coprime hmul
  let r : ℚ := Rat.mk' (3 * q.num + (q.den : ℤ)) q.den q.den_nz hcop
  have heq : 3 * q + 1 = r := by
    have hr_div : r = ((3 * q.num + (q.den : ℤ) : ℤ) : ℚ) / (q.den : ℚ) := by
      rw [show r = Rat.mk' (3 * q.num + (q.den : ℤ)) q.den q.den_nz hcop from rfl,
        Rat.mk_eq_divInt, ← Rat.intCast_div_eq_divInt]
      push_cast
      rfl
    rw [hr_div]
    conv_lhs => rw [← Rat.num_div_den q]
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    push_cast
    field_simp [hqd]
  rw [heq]
  exact ⟨rfl, rfl⟩

/-- One-step soundness of the Collatz algorithm on `QOdd \ {-1 / 3}`:
`3 * q + 1 ≠ 0`, `1 ≤ collatzExponent q`, `padicValRat 2 (3 * q + 1) = collatzExponent q`,
and `collatzNext q` belongs to `QOdd`. -/
theorem collatzNext_step_spec {q : ℚ} (hq : IsQOdd q) (hne : q ≠ -1 / 3) :
    3 * q + 1 ≠ 0 ∧
      1 ≤ collatzExponent q ∧
      padicValRat 2 (3 * q + 1) = (collatzExponent q : ℤ) ∧
      IsQOdd (collatzNext q) := by
  have hr0 : 3 * q + 1 ≠ 0 := rat_three_mul_add_one_ne_zero hne
  have hden_odd : Odd (3 * q + 1).den := odd_den_three_mul_add_one hq
  have hden_m0 : multiplicity 2 (3 * q + 1).den = 0 := by
    apply multiplicity_eq_zero_of_not_dvd
    intro hdvd
    exact (Nat.not_even_iff_odd.mpr hden_odd) (even_iff_two_dvd.mpr hdvd)
  have hval_eq : padicValRat 2 (3 * q + 1) = (collatzExponent q : ℤ) := by
    rw [padicValRat_def, collatzExponent_def, hden_m0, Nat.cast_zero, sub_zero]
  have hnum_even : Even (3 * q + 1).num := by
    by_cases h3 : 3 ∣ q.den
    · obtain ⟨hnum, _⟩ := three_mul_add_one_num_of_dvd h3
      rw [hnum]
      obtain ⟨d, hd⟩ := h3
      have hd_odd : Odd d := hq.2.of_dvd_nat ⟨3, by linarith⟩
      have hd_div : (q.den : ℤ) / 3 = (d : ℤ) := by
        rw [hd]; push_cast; omega
      rw [hd_div]
      exact hq.1.add_odd (natOdd_to_intOdd hd_odd)
    · obtain ⟨hnum, _⟩ := three_mul_add_one_num_of_not_dvd h3
      rw [hnum]
      exact (int_three_mul_odd hq.1).add_odd (natOdd_to_intOdd hq.2)
  have hnum_nz : (3 * q + 1).num ≠ 0 := Rat.num_ne_zero.mpr hr0
  have h2dvd : (2 : ℤ) ∣ (3 * q + 1).num := even_iff_two_dvd.mp hnum_even
  have h2dvd_nat : 2 ∣ (3 * q + 1).num.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr h2dvd
  have h1le : 1 ≤ collatzExponent q := by
    rw [collatzExponent_def, padicValInt]
    exact one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.mpr hnum_nz) h2dvd_nat
  have hnext_nz : collatzNext q ≠ 0 := by
    rw [collatzNext_def]
    exact div_ne_zero hr0 (by positivity)
  have hnext_val : padicValRat 2 (collatzNext q) = 0 := by
    have h2self : padicValRat 2 (2 : ℚ) = 1 := by
      simpa using padicValRat.self (p := 2) (by norm_num)
    rw [collatzNext_def, padicValRat.div hr0 (by positivity), hval_eq, padicValRat.pow,
      h2self, mul_one, sub_self]
  have hnext_odd : IsQOdd (collatzNext q) :=
    (isQOdd_iff_padicValRat_eq_zero _).mpr ⟨hnext_nz, hnext_val⟩
  exact ⟨hr0, h1le, hval_eq, hnext_odd⟩

/-- Exact evaluation of `collatzExponent` and `collatzNext` from `3 * q + 1 = 2 ^ e * r`
with `1 ≤ e` and `IsQOdd r`. -/
theorem collatzNext_of_exact {q r : ℚ} {e : ℕ} (he : 1 ≤ e) (hr : IsQOdd r)
    (hstep : 3 * q + 1 = (2 : ℚ) ^ e * r) :
    collatzExponent q = e ∧ collatzNext q = r := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hval : padicValRat 2 (3 * q + 1) = (e : ℤ) := by
    have h2self : padicValRat 2 (2 : ℚ) = 1 := by
      simpa using padicValRat.self (p := 2) (by norm_num)
    rw [hstep, padicValRat.mul (by positivity) hr0, padicValRat.pow, h2self, mul_one,
      ((isQOdd_iff_padicValRat_eq_zero r).mp hr).2, add_zero]
  have hodd_q : IsQOdd q := by
    have hq_eq : q = ((2 : ℚ) ^ e * r - 1) / 3 := by linarith
    rw [hq_eq]
    have h2er : ∃ x y : ℤ, Odd x ∧ Odd y ∧ ((2 : ℚ) ^ e * r - 1) / 3 = (x : ℚ) / (y : ℚ) := by
      refine ⟨(2 : ℤ) ^ e * r.num - r.den, 3 * r.den, ?_, ?_, ?_⟩
      · have hev : Even ((2 : ℤ) ^ e * r.num) := by
          obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
          rw [pow_succ', mul_assoc]
          exact even_two_mul _
        exact hev.sub_odd (natOdd_to_intOdd hr.2)
      · exact int_three_mul_odd (natOdd_to_intOdd hr.2)
      · conv_lhs => rw [← Rat.num_div_den r]
        have hrd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
        push_cast
        field_simp [hrd]
    exact (isQOdd_iff_exists_odd_div _).mpr h2er
  have hden_odd : Odd (3 * q + 1).den := odd_den_three_mul_add_one hodd_q
  have hden_m0 : multiplicity 2 (3 * q + 1).den = 0 := by
    apply multiplicity_eq_zero_of_not_dvd
    intro hdvd
    exact (Nat.not_even_iff_odd.mpr hden_odd) (even_iff_two_dvd.mpr hdvd)
  have hexp : collatzExponent q = e := by
    have := hval
    rw [padicValRat_def, ← collatzExponent_def, hden_m0, Nat.cast_zero, sub_zero] at this
    exact Int.ofNat.inj this
  refine ⟨hexp, ?_⟩
  rw [collatzNext_def, hexp, hstep]
  have h2nz : (2 : ℚ) ^ e ≠ 0 := by positivity
  field_simp [h2nz]

/-- If `q` is `IsCollatzAdmissible`, then every iterate `collatzNext^[k] q` is `IsCollatzAdmissible`
and `IsQOdd`, and `1 ≤ collatzExponent (collatzNext^[k] q)`. -/
theorem IsCollatzAdmissible.iterate {q : ℚ} (hq : IsCollatzAdmissible q) (k : ℕ) :
    IsCollatzAdmissible (collatzNext^[k] q) := by
  refine ⟨?_, fun j ↦ ?_⟩
  · induction k with
    | zero => exact hq.1
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (collatzNext_step_spec ih (hq.2 k)).2.2.2
  · rw [← Function.iterate_add_apply]
    exact hq.2 (j + k)

/-- If `q` is `IsCollatzAdmissible`, then `collatzNext q` is `IsCollatzAdmissible`. -/
theorem IsCollatzAdmissible.next {q : ℚ} (hq : IsCollatzAdmissible q) :
    IsCollatzAdmissible (collatzNext q) := by
  simpa using hq.iterate 1

/-- Along an admissible orbit, every exponent `collatzExponent (collatzNext^[k] q)` is `≥ 1`. -/
theorem IsCollatzAdmissible.one_le_exponent {q : ℚ} (hq : IsCollatzAdmissible q) (k : ℕ) :
    1 ≤ collatzExponent (collatzNext^[k] q) :=
  (collatzNext_step_spec (hq.iterate k).1 (hq.2 k)).2.1

/-- Counterexample to totality of the Collatz algorithm on `QOdd`: `-1 / 3` belongs to `QOdd`
yet `3 * (-1 / 3) + 1 = 0`, so it is not admissible. -/
theorem isCollatzAdmissible_neg_one_div_three : ¬ IsCollatzAdmissible (-1 / 3) := by
  intro h
  exact h.2 0 rfl

/-- Evaluation of `collatzNext (-5 / 9) = -1 / 3`, giving a second non-admissible point in
`QOdd`. -/
theorem collatzNext_neg_five_div_nine : collatzNext (-5 / 9) = -1 / 3 := by
  exact (collatzNext_of_exact (q := -5 / 9) (r := -1 / 3) (e := 1) (by omega)
    isQOdd_neg_one_div_three (by norm_num)).2

/-- `-5 / 9` belongs to `QOdd` yet fails admissibility after one step. -/
theorem isCollatzAdmissible_neg_five_div_nine :
    IsQOdd (-5 / 9) ∧ ¬ IsCollatzAdmissible (-5 / 9) := by
  refine ⟨?_, ?_⟩
  · rw [isQOdd_iff_exists_odd_div]
    exact ⟨-5, 9, by decide, by decide, by norm_num⟩
  · intro h
    apply h.2 1
    simpa using collatzNext_neg_five_div_nine

private lemma not_three_dvd_den_three_mul_add_one {q : ℚ} (h3 : ¬ 3 ∣ q.den) :
    ¬ 3 ∣ (3 * q + 1).den := by
  rw [(three_mul_add_one_num_of_not_dvd h3).2]
  exact h3

private lemma not_three_dvd_den_collatzNext {q : ℚ} (h3 : ¬ 3 ∣ q.den) :
    ¬ 3 ∣ (collatzNext q).den := by
  have hden_dvd : (collatzNext q).den ∣ (3 * q + 1).den * 2 ^ collatzExponent q := by
    have hr := (3 * q + 1).num_div_den
    have heq : collatzNext q =
        Rat.divInt (3 * q + 1).num ((3 * q + 1).den * 2 ^ collatzExponent q : ℕ) := by
      rw [collatzNext_def, ← Rat.intCast_div_eq_divInt]
      conv_lhs => rw [← hr]
      push_cast
      rw [div_div]
    have hnd := Rat.den_dvd (3 * q + 1).num (((3 * q + 1).den * 2 ^ collatzExponent q : ℕ) : ℤ)
    rw [← heq] at hnd
    exact Int.natCast_dvd_natCast.mp (by simpa only [Int.natAbs_natCast] using hnd)
  intro hd3
  have hd3' : 3 ∣ (3 * q + 1).den * 2 ^ collatzExponent q := hd3.trans hden_dvd
  rcases Nat.prime_three.dvd_mul.mp hd3' with h | h
  · exact not_three_dvd_den_three_mul_add_one h3 h
  · have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h
    omega

private lemma neg_one_div_three_den : (-1 / 3 : ℚ).den = 3 := by
  have h13 : (-1 / 3 : ℚ) = Rat.mk' (-1) 3 (by decide) (by decide) := by
    rw [Rat.mk_eq_divInt, ← Rat.intCast_div_eq_divInt]
    norm_num
  rw [h13]

/-- Every rational in `QOdd` whose reduced denominator is not divisible by `3` is admissible. -/
theorem isCollatzAdmissible_of_not_three_dvd_den {q : ℚ} (hq : IsQOdd q) (h3 : ¬ 3 ∣ q.den) :
    IsCollatzAdmissible q := by
  have hinv : ∀ k : ℕ, IsQOdd (collatzNext^[k] q) ∧ ¬ 3 ∣ (collatzNext^[k] q).den := by
    intro k
    induction k with
    | zero => exact ⟨hq, h3⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hne : collatzNext^[k] q ≠ -1 / 3 := by
        intro heq
        apply ih.2
        rw [heq, neg_one_div_three_den]
      exact ⟨(collatzNext_step_spec ih.1 hne).2.2.2, not_three_dvd_den_collatzNext ih.2⟩
  refine ⟨hq, fun k heq ↦ ?_⟩
  apply (hinv k).2
  rw [heq, neg_one_div_three_den]

/-- The Collatz representation `C(q) : ℕ → ℕ+` of an admissible rational `q`, returning the
sequence of positive `2`-adic exponents `[a₁, a₂, ...]` (totalized to `1` off the admissible
locus). -/
noncomputable def collatzRep (q : ℚ) (k : ℕ) : ℕ+ :=
  ⟨max 1 (collatzExponent (collatzNext^[k] q)),
    Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩

/-- Definitional unfolding of `collatzRep`. -/
theorem collatzRep_def (q : ℚ) (k : ℕ) :
    collatzRep q k =
      ⟨max 1 (collatzExponent (collatzNext^[k] q)),
        Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩ := by
  rfl

/-- Along an admissible orbit, `(collatzRep q k : ℕ) = collatzExponent (collatzNext^[k] q)`. -/
@[simp]
theorem collatzRep_val_eq {q : ℚ} (hq : IsCollatzAdmissible q) (k : ℕ) :
    (collatzRep q k : ℕ) = collatzExponent (collatzNext^[k] q) := by
  rw [collatzRep_def]
  exact max_eq_right (hq.one_le_exponent k)

/-- Shift identity for `collatzRep`. -/
@[simp]
theorem collatzRep_succ (q : ℚ) (k : ℕ) :
    collatzRep q (k + 1) = collatzRep (collatzNext q) k := by
  apply PNat.coe_inj.mp
  simp only [collatzRep_def, Function.iterate_succ_apply]

/-- Iterated shift identity for `collatzRep`. -/
theorem collatzRep_add (q : ℚ) (m k : ℕ) :
    collatzRep q (m + k) = collatzRep (collatzNext^[m] q) k := by
  apply PNat.coe_inj.mp
  simp only [collatzRep_def, add_comm m k, Function.iterate_add_apply]

/-- Relation between consecutive iterates along an admissible orbit:
`collatzNext^[k + 1] q = (3 * collatzNext^[k] q + 1) / 2 ^ (collatzRep q k : ℕ)`. -/
theorem collatzNext_iterate_succ_eq {q : ℚ} (hq : IsCollatzAdmissible q) (k : ℕ) :
    collatzNext^[k + 1] q = (3 * collatzNext^[k] q + 1) / (2 : ℚ) ^ (collatzRep q k : ℕ) := by
  rw [Function.iterate_succ_apply', collatzNext_def, collatzRep_val_eq hq k]

/-- Every odd natural number `n` is Collatz-admissible as a rational `(n : ℚ)`. -/
theorem isCollatzAdmissible_natCast {n : ℕ} (hn : Odd n) : IsCollatzAdmissible (n : ℚ) :=
  isCollatzAdmissible_of_not_three_dvd_den (isQOdd_natCast.mpr hn) (by simp)

/-- One-step compatibility between `collatzNext` on `(n : ℚ)` and `Nat.collatzSyracuseStep` on
natural numbers `n`. -/
theorem collatzNext_natCast {n : ℕ} :
    collatzNext (n : ℚ) = (Nat.collatzSyracuseStep n : ℚ) := by
  rw [collatzNext_def, collatzExponent_def]
  have hnum : (3 * (n : ℚ) + 1).num = ((3 * n + 1 : ℕ) : ℤ) := by
    have : (3 * (n : ℚ) + 1) = ((3 * n + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [this, Rat.num_natCast]
  rw [hnum, padicValInt.of_nat]
  have hmul : 2 ^ multiplicity 2 (3 * n + 1) * Nat.collatzSyracuseStep n = 3 * n + 1 :=
    Nat.two_pow_mul_collatzSyracuseStep n
  have hmulQ : (2 : ℚ) ^ multiplicity 2 (3 * n + 1) * (Nat.collatzSyracuseStep n : ℚ) =
      3 * (n : ℚ) + 1 := by
    exact_mod_cast hmul
  rw [div_eq_iff (by positivity)]
  linarith

/-- Bridge to `PaperLib.NumberTheory.Collatz.Accelerated`:
`collatzNext^[k] (n : ℚ) = (Nat.collatzSyracuseStep^[k] n : ℚ)`. -/
theorem collatzNext_iterate_natCast (n k : ℕ) :
    collatzNext^[k] (n : ℚ) = (Nat.collatzSyracuseStep^[k] n : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, collatzNext_natCast]

/-- Bridge to `PaperLib.NumberTheory.Collatz.Accelerated`:
for odd `n`, `(collatzRep (n : ℚ) k : ℕ) = Nat.collatzExponentCode n k`. -/
theorem collatzRep_natCast {n : ℕ} (hn : Odd n) (k : ℕ) :
    (collatzRep (n : ℚ) k : ℕ) = Nat.collatzExponentCode n k := by
  rw [collatzRep_val_eq (isCollatzAdmissible_natCast hn) k, collatzExponent_def,
    collatzNext_iterate_natCast, Nat.collatzExponentCode_def]
  have h3 : 3 * (Nat.collatzSyracuseStep^[k] n : ℚ) + 1 =
      ((3 * Nat.collatzSyracuseStep^[k] n + 1 : ℕ) : ℚ) := by
    push_cast; ring
  rw [h3, Rat.num_natCast, padicValInt.of_nat]

/-- An infinite sequence `s : ℕ → ℕ+` is **absolutely periodic** (purely periodic) if there
exists a period `n ≥ 1` such that `s (k + n) = s k` for all `k`. -/
def IsAbsPeriodicSeq (s : ℕ → ℕ+) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, s (k + n) = s k

/-- Definitional unfolding of `IsAbsPeriodicSeq`. -/
theorem isAbsPeriodicSeq_def (s : ℕ → ℕ+) :
    IsAbsPeriodicSeq s = (∃ n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, s (k + n) = s k) := by
  rfl

/-- An infinite sequence `s : ℕ → ℕ+` is **eventually periodic** if there exist `m` and `n ≥ 1`
such that `s (m + k + n) = s (m + k)` for all `k`. -/
def IsEvPeriodicSeq (s : ℕ → ℕ+) : Prop :=
  ∃ m n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, s (m + k + n) = s (m + k)

/-- Definitional unfolding of `IsEvPeriodicSeq`. -/
theorem isEvPeriodicSeq_def (s : ℕ → ℕ+) :
    IsEvPeriodicSeq s = (∃ m n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, s (m + k + n) = s (m + k)) := by
  rfl

/-- Every absolutely periodic sequence is eventually periodic. -/
theorem IsAbsPeriodicSeq.isEvPeriodicSeq {s : ℕ → ℕ+} (hs : IsAbsPeriodicSeq s) :
    IsEvPeriodicSeq s := by
  obtain ⟨n, hn, hper⟩ := hs
  exact ⟨0, n, hn, fun k ↦ by simpa using hper k⟩

/-- A rational `q` is **absolutely periodic** under the Collatz algorithm if it is admissible
and `collatzNext^[n] q = q` for some `n ≥ 1`. -/
def IsAbsPeriodicRat (q : ℚ) : Prop :=
  IsCollatzAdmissible q ∧ ∃ n : ℕ, 1 ≤ n ∧ collatzNext^[n] q = q

/-- Definitional unfolding of `IsAbsPeriodicRat`. -/
theorem isAbsPeriodicRat_def (q : ℚ) :
    IsAbsPeriodicRat q = (IsCollatzAdmissible q ∧ ∃ n : ℕ, 1 ≤ n ∧ collatzNext^[n] q = q) := by
  rfl

/-- A rational `q` is **eventually periodic** under the Collatz algorithm if it is admissible
and `collatzNext^[m + n] q = collatzNext^[m] q` for some `m` and `n ≥ 1`. -/
def IsEvPeriodicRat (q : ℚ) : Prop :=
  IsCollatzAdmissible q ∧ ∃ m n : ℕ, 1 ≤ n ∧ collatzNext^[m + n] q = collatzNext^[m] q

/-- Definitional unfolding of `IsEvPeriodicRat`. -/
theorem isEvPeriodicRat_def (q : ℚ) :
    IsEvPeriodicRat q =
      (IsCollatzAdmissible q ∧ ∃ m n : ℕ, 1 ≤ n ∧ collatzNext^[m + n] q = collatzNext^[m] q) := by
  rfl

/-- Every absolutely periodic rational is eventually periodic. -/
theorem IsAbsPeriodicRat.isEvPeriodicRat {q : ℚ} (hq : IsAbsPeriodicRat q) :
    IsEvPeriodicRat q := by
  obtain ⟨hadm, n, hn, hper⟩ := hq
  exact ⟨hadm, 0, n, hn, by simpa using hper⟩

/-- If a rational orbit is eventually periodic, then its Collatz representation `collatzRep q`
is eventually periodic. -/
theorem IsEvPeriodicRat.isEvPeriodicSeq {q : ℚ} (hq : IsEvPeriodicRat q) :
    IsEvPeriodicSeq (collatzRep q) := by
  obtain ⟨_, m, n, hn, hper⟩ := hq
  refine ⟨m, n, hn, fun k ↦ ?_⟩
  have h1 : collatzRep q (m + k + n) = collatzRep (collatzNext^[m + n] q) k := by
    rw [show m + k + n = (m + n) + k by omega, collatzRep_add]
  have h2 : collatzRep q (m + k) = collatzRep (collatzNext^[m] q) k :=
    collatzRep_add q m k
  rw [h1, h2, hper]

/-- If a rational orbit is absolutely periodic, then its Collatz representation is absolutely
periodic. -/
theorem IsAbsPeriodicRat.isAbsPeriodicSeq {q : ℚ} (hq : IsAbsPeriodicRat q) :
    IsAbsPeriodicSeq (collatzRep q) := by
  obtain ⟨_, n, hn, hper⟩ := hq
  refine ⟨n, hn, fun k ↦ ?_⟩
  rw [add_comm k n, collatzRep_add, hper]

/-- Any `q ∈ QOdd` satisfying `3 * q + 1 = 2 ^ e * q` (`e ≥ 1`) is an absolutely periodic
fixed point of `collatzNext` with constant Collatz representation `fun _ ↦ e`. -/
theorem collatzRep_const_of_fixed {q : ℚ} {e : ℕ+} (hq : IsQOdd q)
    (hstep : 3 * q + 1 = (2 : ℚ) ^ (e : ℕ) * q) :
    IsAbsPeriodicRat q ∧ collatzRep q = fun _ ↦ e := by
  obtain ⟨hexp, hnext⟩ := collatzNext_of_exact e.pos hq hstep
  have hfix : ∀ k : ℕ, collatzNext^[k] q = q := fun k ↦ Function.iterate_fixed hnext k
  have hadm : IsCollatzAdmissible q := by
    refine ⟨hq, fun k hk ↦ ?_⟩
    rw [hfix k] at hk
    have hq0 : (2 : ℚ) ^ (e : ℕ) * (-1 / 3 : ℚ) = 0 := by
      calc (2 : ℚ) ^ (e : ℕ) * (-1 / 3 : ℚ) = 3 * (-1 / 3 : ℚ) + 1 := by
            rw [← hk, hstep]
        _ = 0 := by norm_num
    have hpow : (2 : ℚ) ^ (e : ℕ) ≠ 0 := by positivity
    have : (-1 / 3 : ℚ) = 0 := (mul_eq_zero.mp hq0).resolve_left hpow
    norm_num at this
  refine ⟨⟨hadm, 1, le_refl 1, by simpa using hnext⟩, ?_⟩
  funext k
  apply PNat.coe_inj.mp
  rw [collatzRep_val_eq hadm k, hfix k, hexp]

/-- Example: `1` has Collatz representation `[(2)]`, i.e., constantly `2`. -/
theorem collatzRep_one :
    IsAbsPeriodicRat (1 : ℚ) ∧ collatzRep 1 = fun _ ↦ 2 :=
  collatzRep_const_of_fixed isQOdd_one (by norm_num)

/-- Example: `-1` has Collatz representation `[(1)]`, i.e., constantly `1`. -/
theorem collatzRep_neg_one :
    IsAbsPeriodicRat (-1 : ℚ) ∧ collatzRep (-1) = fun _ ↦ 1 :=
  collatzRep_const_of_fixed isQOdd_neg_one (by norm_num)

end Papers.arxiv_2504_07970
