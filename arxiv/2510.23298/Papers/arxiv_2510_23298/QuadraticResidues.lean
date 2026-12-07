module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Florian Fürnsinn, Daniel
   Vargas-Montoya, Wadim Zudilin, "Galois Groups of Apéry-like Series Modulo Primes",
   arXiv:2510.23298, https://arxiv.org/abs/2510.23298, DOI:
   https://doi.org/10.1017/S0004972725100932. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Algebra.Group.PowerClassGroup.Basic

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Quadratic Residues, Index-2 Subgroup, and Hypergeometric Truncation

This module provides the finite-field quadratic-residue infrastructure, the unique index-2
subgroup `S` of `(ZMod p)ˣ`, modular prime residue classifiers, disproofs of a mod-5 erratum for
`-1`, and the Chu–Vandermonde evaluation of the truncated hypergeometric polynomial `g₂₇(1)`
modulo `p` used in the Galois-group classification of Apéry-like series modulo primes
(`arXiv:2510.23298`).

## Main declarations

* **Index-2 subgroup `S` of `(ZMod p)ˣ`**:
  - `squaresSubgroup`, `squaresSubgroup_def`, `squaresSubgroup_eq_range_powMonoidHom`,
    `mem_squaresSubgroup_iff`, `mem_squaresSubgroup_iff_isSquare_val`: the subgroup of squares
    `TauCeti.powerSubgroup (ZMod p)ˣ 2` (`= (powMonoidHom 2).range`) inside `(ZMod p)ˣ`.
  - `squaresSubgroup_index_eq_two`, `natCard_squaresSubgroup`, `eq_squaresSubgroup_of_natCard_eq`,
    `eq_squaresSubgroup_of_index_eq_two`, `eq_top_of_natCard_eq`,
    `neg_one_mem_squaresSubgroup_iff`, `mem_squaresSubgroup_iff_pow_div_two_eq_one`: index `2`,
    cardinality `(p - 1) / 2`, uniqueness among subgroups of `(ZMod p)ˣ`, membership of `-1`,
    and Euler's criterion.
* **Legendre & square-class characterizations in `ZMod p`**:
  - `isSquare_neg_one_iff`, `isSquare_two_iff`, `isSquare_eight_iff`, `isSquare_neg_eight_iff`,
    `isSquare_eight_div_nine_iff`, `isSquare_neg_eight_div_nine_iff`, `isSquare_one_div_nine`,
    `isSquare_neg_one_div_nine_iff`: explicit prime congruence conditions for `-1`, `2`, `8`, `-8`,
    `8 / 9`, `-8 / 9`, `1 / 9`, and `-1 / 9` to be squares in `ZMod p`.
  - `prime_mod_4_cases`, `prime_mod_6_cases`, `prime_mod_8_cases`, `prime_mod_12_cases`,
    `prime_mod_24_cases`, and modular bridges `mod_six_eq_mod_twentyFour_mod`,
    `mod_four_eq_mod_twentyFour_mod`, `mod_eight_eq_mod_twentyFour_mod`,
    `mod_six_eq_mod_twelve_mod`, `mod_four_eq_mod_twelve_mod`, `mod_four_eq_mod_eight_mod`,
    `mod_six_eq_one_iff_mod_three_eq_one`, `mod_six_eq_five_iff_mod_three_eq_two`,
    `mod_twentyFour_eq_iff_mod_six_and_mod_eight`, `mod_twelve_eq_iff_mod_six_and_mod_four`: prime
    residue classifications and CRT bridges to `p % 6`, `p % 4`, `p % 8`, and `p % 3`.
  - `not_isSquare_neg_one_iff_mod_five_at_three`, `not_isSquare_neg_one_iff_mod_five_at_five`,
    `not_isSquare_neg_one_iff_mod_five_at_eleven`, `not_forall_isSquare_neg_one_iff_mod_five`:
    disproofs of the erroneous mod-5 criterion for `-1`.
* **Chu–Vandermonde & `g₂₇(1) mod p` evaluation**:
  - `g27Coeff`, `g27Coeff_def`, `g27Coeff_zero`, `g27Coeff_succ`, `g27Poly`, `g27Poly_def`,
    `coeff_g27Poly`, `eval_g27Poly`, `eval_one_g27Poly`, `natDegree_g27Poly_lt`: the truncated
    hypergeometric series `₂F₁([1/3, 2/3], [1]; y)` modulo `p`.
  - `sum_choose_mul_choose_eq`, `choose_p_sub_one_modEq_neg_one_pow`,
    `g27Coeff_eq_of_mod_six_eq_one`, `eval_one_g27Poly_of_mod_six_eq_one`,
    `g27Coeff_eq_of_mod_six_eq_five`, `eval_one_g27Poly_of_mod_six_eq_five`: Chu–Vandermonde
    identity, `(p - 1).choose k ≡ (-1)^k (mod p)`, and `g₂₇(1) = ±1` according to `p % 6 = 1`
    or `p % 6 = 5`.

## Source correspondence

`apery.tex`:
* Introduction (L215): unique index-2 subgroup `S` (`squaresSubgroup` and cardinality/index
  lemmas).
* Lemma 7 proof (L389–405): `g27Coeff`, `g27Poly`, `sum_choose_mul_choose_eq`,
  `choose_p_sub_one_modEq_neg_one_pow`, and the evaluations `eval_one_g27Poly_of_mod_six_eq_one` /
  `eval_one_g27Poly_of_mod_six_eq_five`.
* Proposition 10 and Theorem 1 (L443–475): `isSquare_neg_one_iff`,
  `isSquare_two_iff`, `isSquare_eight_div_nine_iff`, `isSquare_neg_eight_div_nine_iff`,
  `prime_mod_24_cases`.
* Section 3.1 (L508–516): `isSquare_one_div_nine`, `isSquare_neg_one_div_nine_iff`,
  `prime_mod_12_cases`.
* Section 3.2 (L531–538): `isSquare_eight_iff`, `isSquare_neg_eight_iff`,
  `prime_mod_8_cases`.

## Formalization notes

* Section 3.2 (L531): the source claims `IsSquare (-1 : ZMod p) ↔ p % 5 = 1 ∨ p % 5 = 3`,
  confusing `mod 4` with `mod 5`. The true criterion for odd primes is `p % 4 = 1`
  (`isSquare_neg_one_iff`), and the mod-5 claim is refuted explicitly at `p = 3, 5, 11`.
* Lemma 7 proof (L403): in the case `p ≡ 2 (mod 3)` (i.e. `p % 6 = 5`), the source
  writes `(p - 1).choose ((p - 1) / 3)` where `(p - 1) / 3` is not an integer; the actual
  Chu–Vandermonde binomial coefficient is `(p - 1).choose ((2 * p - 1) / 3)` (equivalently
  `(p - 1).choose ((p - 2) / 3)`), which equals `-1` in `ZMod p`.
-/

public section

namespace Papers.arxiv_2510_23298

section SquaresSubgroup

/-- The subgroup of squares in `(ZMod p)ˣ`, defined as `TauCeti.powerSubgroup (ZMod p)ˣ 2`
(i.e. `(powMonoidHom 2).range`). For an odd prime `p`, this is the unique subgroup of `(ZMod p)ˣ`
of index `2`. -/
def squaresSubgroup (p : ℕ) [Fact p.Prime] : Subgroup (ZMod p)ˣ :=
  TauCeti.powerSubgroup (ZMod p)ˣ 2

/-- Definitional unfolding of `squaresSubgroup` in terms of `TauCeti.powerSubgroup`. -/
theorem squaresSubgroup_def (p : ℕ) [Fact p.Prime] :
    squaresSubgroup p = TauCeti.powerSubgroup (ZMod p)ˣ 2 := by rfl

/-- Identification of `squaresSubgroup` with `(powMonoidHom 2).range`. -/
theorem squaresSubgroup_eq_range_powMonoidHom (p : ℕ) [Fact p.Prime] :
    squaresSubgroup p = (powMonoidHom 2).range :=
  TauCeti.powerSubgroup_eq_range_powMonoidHom (ZMod p)ˣ 2

/-- A unit `u : (ZMod p)ˣ` lies in `squaresSubgroup p` if and only if `u` is a square in
`(ZMod p)ˣ`. -/
@[simp, grind =]
theorem mem_squaresSubgroup_iff {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    u ∈ squaresSubgroup p ↔ IsSquare u := by
  rw [squaresSubgroup_def, TauCeti.mem_powerSubgroup_iff, isSquare_iff_exists_sq]
  exact exists_congr fun v ↦ by rw [sq, eq_comm]

/-- A unit `u : (ZMod p)ˣ` lies in `squaresSubgroup p` if and only if its underlying value
`(u : ZMod p)` is a square in `ZMod p`. -/
theorem mem_squaresSubgroup_iff_isSquare_val {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    u ∈ squaresSubgroup p ↔ IsSquare (u : ZMod p) := by
  rw [mem_squaresSubgroup_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(v : ZMod p), by simp⟩
  · rintro ⟨a, ha⟩
    have ha_ne : a ≠ 0 := by
      rintro rfl
      simp only [mul_zero] at ha
      exact u.ne_zero ha
    refine ⟨Units.mk0 a ha_ne, Units.ext ?_⟩
    simpa using ha

private theorem natCard_units_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card (ZMod p)ˣ = p - 1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

/-- For an odd prime `p`, `squaresSubgroup p` has index `2` in `(ZMod p)ˣ`. -/
theorem squaresSubgroup_index_eq_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (squaresSubgroup p).index = 2 := by
  rw [squaresSubgroup_eq_range_powMonoidHom, IsCyclic.index_powMonoidHom_range,
    natCard_units_zmod]
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have h2dvd : 2 ∣ p - 1 := by omega
  exact Nat.gcd_eq_right h2dvd

/-- For an odd prime `p`, `squaresSubgroup p` has cardinality `(p - 1) / 2`. -/
theorem natCard_squaresSubgroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card (squaresSubgroup p) = (p - 1) / 2 := by
  have hmul : Nat.card (squaresSubgroup p) * (squaresSubgroup p).index = Nat.card (ZMod p)ˣ :=
    Subgroup.card_mul_index _
  rw [squaresSubgroup_index_eq_two hp2, natCard_units_zmod] at hmul
  omega

/-- For an odd prime `p`, `squaresSubgroup p` is the unique subgroup of `(ZMod p)ˣ` of cardinality
`(p - 1) / 2`. -/
theorem eq_squaresSubgroup_of_natCard_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {H : Subgroup (ZMod p)ˣ} (hH : Nat.card H = (p - 1) / 2) :
    H = squaresSubgroup p := by
  rw [IsCyclic.subgroup_eq_iff_card_eq, natCard_squaresSubgroup hp2, hH]

/-- For an odd prime `p`, `squaresSubgroup p` is the unique subgroup of `(ZMod p)ˣ` of index
`2`. -/
theorem eq_squaresSubgroup_of_index_eq_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {H : Subgroup (ZMod p)ˣ} (hH : H.index = 2) :
    H = squaresSubgroup p := by
  rw [IsCyclic.subgroup_eq_iff_index_eq, squaresSubgroup_index_eq_two hp2, hH]

/-- Any subgroup of `(ZMod p)ˣ` of cardinality `p - 1` is the whole group `⊤`. -/
theorem eq_top_of_natCard_eq {p : ℕ} [Fact p.Prime] {H : Subgroup (ZMod p)ˣ}
    (hH : Nat.card H = p - 1) : H = ⊤ :=
  Subgroup.eq_top_of_card_eq H (hH.trans (natCard_units_zmod p).symm)

/-- Euler's criterion for `squaresSubgroup p`: for an odd prime `p`, a unit `u : (ZMod p)ˣ`
is a square if and only if `u ^ ((p - 1) / 2) = 1`. -/
theorem mem_squaresSubgroup_iff_pow_div_two_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (u : (ZMod p)ˣ) :
    u ∈ squaresSubgroup p ↔ u ^ ((p - 1) / 2) = 1 := by
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
  have hdiv : p / 2 = (p - 1) / 2 := by omega
  rw [mem_squaresSubgroup_iff, isSquare_iff_exists_sq]
  simp_rw [eq_comm (a := u)]
  rw [ZMod.euler_criterion_units, hdiv]

end SquaresSubgroup

section SquareCharacterizations

private theorem zmod_natCast_ne_zero_of_prime_ne {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (hpq : p ≠ q) : (q : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hdvd ↦ hpq ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp hdvd)

private theorem isSquare_mul_sq_iff {F : Type*} [Field F] (a : F) {b : F} (hb : b ≠ 0) :
    IsSquare (a * b ^ 2) ↔ IsSquare a := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / b, ?_⟩
    rw [pow_two] at hr
    have hmul : r * r = a * (b * b) := hr.symm
    field_simp [hb]
    linear_combination -hmul
  · rintro ⟨r, rfl⟩
    exact ⟨r * b, by ring⟩

private theorem isSquare_div_sq_iff {F : Type*} [Field F] (a : F) {b : F} (hb : b ≠ 0) :
    IsSquare (a / b ^ 2) ↔ IsSquare a := by
  rw [div_eq_mul_inv, ← inv_pow]
  exact isSquare_mul_sq_iff a (inv_ne_zero hb)

/-- `-1` is a square in `ZMod p` for an odd prime `p` if and only if `p % 4 = 1`. -/
theorem isSquare_neg_one_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsSquare (-1 : ZMod p) ↔ p % 4 = 1 := by
  rw [ZMod.exists_sq_eq_neg_one_iff]
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
  omega

/-- `-1 : (ZMod p)ˣ` lies in `squaresSubgroup p` for an odd prime `p` if and only if
`p % 4 = 1`. -/
theorem neg_one_mem_squaresSubgroup_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (-1 : (ZMod p)ˣ) ∈ squaresSubgroup p ↔ p % 4 = 1 := by
  rw [mem_squaresSubgroup_iff_isSquare_val, Units.val_neg, Units.val_one,
    isSquare_neg_one_iff hp2]

/-- `2` is a square in `ZMod p` for an odd prime `p` if and only if `p % 8 = 1` or
`p % 8 = 7`. -/
theorem isSquare_two_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 :=
  ZMod.exists_sq_eq_two_iff hp2

/-- `8` is a square in `ZMod p` for an odd prime `p` if and only if `p % 8 = 1` or
`p % 8 = 7`. -/
theorem isSquare_eight_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsSquare (8 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_prime_ne Nat.prime_two hp2
  rw [show (8 : ZMod p) = 2 * 2 ^ 2 by norm_num, isSquare_mul_sq_iff _ h2, isSquare_two_iff hp2]

/-- `-8` is a square in `ZMod p` for an odd prime `p` (including `p = 3`) if and only if
`p % 8 = 1` or `p % 8 = 3`. -/
theorem isSquare_neg_eight_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsSquare (-8 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_prime_ne Nat.prime_two hp2
  rw [show (-8 : ZMod p) = -2 * 2 ^ 2 by norm_num, isSquare_mul_sq_iff _ h2,
    ZMod.exists_sq_eq_neg_two_iff hp2]

/-- `8 / 9` is a square in `ZMod p` for a prime `p ≠ 2, 3` if and only if `p % 8 = 1` or
`p % 8 = 7`. -/
theorem isSquare_eight_div_nine_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    IsSquare ((8 : ZMod p) / 9) ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  have h3 : (3 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_prime_ne Nat.prime_three hp3
  rw [show (9 : ZMod p) = 3 ^ 2 by norm_num, isSquare_div_sq_iff _ h3, isSquare_eight_iff hp2]

/-- `-8 / 9` is a square in `ZMod p` for a prime `p ≠ 2, 3` if and only if `p % 8 = 1` or
`p % 8 = 3`. -/
theorem isSquare_neg_eight_div_nine_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    IsSquare ((-8 : ZMod p) / 9) ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  have h3 : (3 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_prime_ne Nat.prime_three hp3
  rw [show (9 : ZMod p) = 3 ^ 2 by norm_num, isSquare_div_sq_iff _ h3,
    isSquare_neg_eight_iff hp2]

/-- `1 / 9` is a square in `ZMod p` for any prime `p ≠ 3`. -/
theorem isSquare_one_div_nine {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) :
    IsSquare ((1 : ZMod p) / 9) := by
  have h3 : (3 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_prime_ne Nat.prime_three hp3
  have h9 : (9 : ZMod p) ≠ 0 := by
    rw [show (9 : ZMod p) = 3 * 3 by norm_num]
    exact mul_ne_zero h3 h3
  refine ⟨(3 : ZMod p)⁻¹, ?_⟩
  field_simp [h3, h9]
  norm_num

/-- `-1 / 9` is a square in `ZMod p` for a prime `p ≠ 2, 3` if and only if `p % 4 = 1`. -/
theorem isSquare_neg_one_div_nine_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    IsSquare ((-1 : ZMod p) / 9) ↔ p % 4 = 1 := by
  have h3 : (3 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_prime_ne Nat.prime_three hp3
  rw [show (9 : ZMod p) = 3 ^ 2 by norm_num, isSquare_div_sq_iff _ h3, isSquare_neg_one_iff hp2]

end SquareCharacterizations

section PrimeResidueClassifiers

private theorem prime_not_dvd_two_of_ne {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : ¬ 2 ∣ p :=
  fun hdvd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp hdvd).symm

private theorem prime_not_dvd_three_of_ne {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) : ¬ 3 ∣ p :=
  fun hdvd ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three Fact.out).mp hdvd).symm

/-- An odd prime is congruent to `1` or `3` modulo `4`. -/
theorem prime_mod_4_cases {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have h2 := prime_not_dvd_two_of_ne hp2
  omega

/-- A prime `p ≠ 2, 3` is congruent to `1` or `5` modulo `6`. -/
theorem prime_mod_6_cases {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 := prime_not_dvd_two_of_ne hp2
  have h3 := prime_not_dvd_three_of_ne hp3
  omega

/-- An odd prime is congruent to `1`, `3`, `5`, or `7` modulo `8`. -/
theorem prime_mod_8_cases {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have h2 := prime_not_dvd_two_of_ne hp2
  omega

/-- A prime `p ≠ 2, 3` is congruent to `1`, `5`, `7`, or `11` modulo `12`. -/
theorem prime_mod_12_cases {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have h2 := prime_not_dvd_two_of_ne hp2
  have h3 := prime_not_dvd_three_of_ne hp3
  omega

/-- A prime `p ≠ 2, 3` is congruent to `1`, `5`, `7`, `11`, `13`, `17`, `19`, or `23` modulo
`24`. -/
theorem prime_mod_24_cases {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
      p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by
  have h2 := prime_not_dvd_two_of_ne hp2
  have h3 := prime_not_dvd_three_of_ne hp3
  omega

/-- Reduction modulo `6` via residue modulo `24`. -/
theorem mod_six_eq_mod_twentyFour_mod (n : ℕ) : n % 6 = (n % 24) % 6 := by omega

/-- Reduction modulo `4` via residue modulo `24`. -/
theorem mod_four_eq_mod_twentyFour_mod (n : ℕ) : n % 4 = (n % 24) % 4 := by omega

/-- Reduction modulo `8` via residue modulo `24`. -/
theorem mod_eight_eq_mod_twentyFour_mod (n : ℕ) : n % 8 = (n % 24) % 8 := by omega

/-- Reduction modulo `6` via residue modulo `12`. -/
theorem mod_six_eq_mod_twelve_mod (n : ℕ) : n % 6 = (n % 12) % 6 := by omega

/-- Reduction modulo `4` via residue modulo `12`. -/
theorem mod_four_eq_mod_twelve_mod (n : ℕ) : n % 4 = (n % 12) % 4 := by omega

/-- Reduction modulo `4` via residue modulo `8`. -/
theorem mod_four_eq_mod_eight_mod (n : ℕ) : n % 4 = (n % 8) % 4 := by omega

/-- For an odd prime `p`, `p % 6 = 1` if and only if `p % 3 = 1`. -/
theorem mod_six_eq_one_iff_mod_three_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    p % 6 = 1 ↔ p % 3 = 1 := by
  have h2 := prime_not_dvd_two_of_ne hp2
  omega

/-- For an odd prime `p`, `p % 6 = 5` if and only if `p % 3 = 2`. -/
theorem mod_six_eq_five_iff_mod_three_eq_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    p % 6 = 5 ↔ p % 3 = 2 := by
  have h2 := prime_not_dvd_two_of_ne hp2
  omega

/-- CRT bridge between `n % 24` and `(n % 6, n % 8)` for `r < 24`. -/
theorem mod_twentyFour_eq_iff_mod_six_and_mod_eight (n r : ℕ) (hr : r < 24) :
    n % 24 = r ↔ n % 6 = r % 6 ∧ n % 8 = r % 8 := by
  omega

/-- CRT bridge between `n % 12` and `(n % 6, n % 4)` for `r < 12`. -/
theorem mod_twelve_eq_iff_mod_six_and_mod_four (n r : ℕ) (hr : r < 12) :
    n % 12 = r ↔ n % 6 = r % 6 ∧ n % 4 = r % 4 := by
  omega

end PrimeResidueClassifiers

section ErratumThreeDisproofs

/-- Counterexample at `p = 3` refuting the mod-5 squareness characterization for `-1`:
`3 % 5 = 3`, yet `-1` is not a square in `ZMod 3`. -/
theorem not_isSquare_neg_one_iff_mod_five_at_three :
    Nat.Prime 3 ∧ 3 ≠ 2 ∧ ¬ (IsSquare (-1 : ZMod 3) ↔ 3 % 5 = 1 ∨ 3 % 5 = 3) := by
  refine ⟨Nat.prime_three, by decide, ?_⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [isSquare_neg_one_iff (p := 3) (by decide)]
  decide

/-- Counterexample at `p = 5` refuting the mod-5 squareness characterization for `-1`:
`5 % 5 = 0`, yet `-1 = 2 ^ 2` is a square in `ZMod 5`. -/
theorem not_isSquare_neg_one_iff_mod_five_at_five :
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ ¬ (IsSquare (-1 : ZMod 5) ↔ 5 % 5 = 1 ∨ 5 % 5 = 3) := by
  refine ⟨Nat.prime_five, by decide, ?_⟩
  intro h
  have hsq : IsSquare (-1 : ZMod 5) := ⟨2, by decide⟩
  have hmod := h.mp hsq
  revert hmod
  decide

/-- Counterexample at `p = 11` refuting the mod-5 squareness characterization for `-1`:
`11 % 5 = 1`, yet `-1` is not a square in `ZMod 11`. -/
theorem not_isSquare_neg_one_iff_mod_five_at_eleven :
    Nat.Prime 11 ∧ 11 ≠ 2 ∧ ¬ (IsSquare (-1 : ZMod 11) ↔ 11 % 5 = 1 ∨ 11 % 5 = 3) := by
  have hp11 : Nat.Prime 11 := by decide
  refine ⟨hp11, by decide, ?_⟩
  have : Fact (Nat.Prime 11) := ⟨hp11⟩
  rw [isSquare_neg_one_iff (p := 11) (by decide)]
  decide

/-- Refutation of the universally quantified mod-5 squareness claim for `-1` over odd primes. -/
theorem not_forall_isSquare_neg_one_iff_mod_five :
    ¬ (∀ p : ℕ, p.Prime → p ≠ 2 → (IsSquare (-1 : ZMod p) ↔ p % 5 = 1 ∨ p % 5 = 3)) := by
  intro h
  have h5 := not_isSquare_neg_one_iff_mod_five_at_five
  exact h5.2.2 (h 5 h5.1 h5.2.1)

end ErratumThreeDisproofs

section HypergeometricTruncation

open Polynomial

/-- Coefficients of the hypergeometric series `₂F₁([1/3, 2/3], [1]; y)` reduced modulo `p`,
defined recursively by `c₀ = 1` and
`c_{k+1} = c_k (k + 1/3)(k + 2/3) / (k + 1)²` in `ZMod p`. -/
def g27Coeff (p : ℕ) [Fact p.Prime] (k : ℕ) : ZMod p :=
  Nat.rec 1 (fun n acc ↦
    acc * ((n : ZMod p) + (3 : ZMod p)⁻¹) * ((n : ZMod p) + 2 * (3 : ZMod p)⁻¹) /
      ((n + 1 : ZMod p) ^ 2)) k

/-- Definitional unfolding of `g27Coeff`. -/
theorem g27Coeff_def (p : ℕ) [Fact p.Prime] (k : ℕ) :
    g27Coeff p k =
      Nat.rec (1 : ZMod p) (fun n acc ↦
        acc * ((n : ZMod p) + (3 : ZMod p)⁻¹) * ((n : ZMod p) + 2 * (3 : ZMod p)⁻¹) /
          ((n + 1 : ZMod p) ^ 2)) k := by rfl

/-- The constant coefficient `g27Coeff p 0` equals `1`. -/
@[simp, grind =]
theorem g27Coeff_zero {p : ℕ} [Fact p.Prime] : g27Coeff p 0 = 1 := by rfl

/-- Recurrence relation for `g27Coeff p (k + 1)`. -/
theorem g27Coeff_succ {p : ℕ} [Fact p.Prime] (k : ℕ) :
    g27Coeff p (k + 1) =
      g27Coeff p k * ((k : ZMod p) + (3 : ZMod p)⁻¹) * ((k : ZMod p) + 2 * (3 : ZMod p)⁻¹) /
        ((k + 1 : ZMod p) ^ 2) := by rfl

/-- The degree `< p` truncation of the hypergeometric series `₂F₁([1/3, 2/3], [1]; y)` over
`ZMod p`. -/
noncomputable def g27Poly (p : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  ∑ k ∈ Finset.range p, Polynomial.C (g27Coeff p k) * Polynomial.X ^ k

/-- Definitional unfolding of `g27Poly`. -/
theorem g27Poly_def (p : ℕ) [Fact p.Prime] :
    g27Poly p = ∑ k ∈ Finset.range p, Polynomial.C (g27Coeff p k) * Polynomial.X ^ k := by rfl

/-- The `k`-th coefficient of `g27Poly p` is `g27Coeff p k` for `k < p` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_g27Poly {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (g27Poly p).coeff k = if k < p then g27Coeff p k else 0 := by
  rw [g27Poly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Ne.symm hjk]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hk) hmem
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjp : j < p := Finset.mem_range.mp hj
    have hkj : k ≠ j := fun h ↦ hk (h ▸ hjp)
    simp [hkj]

/-- Evaluation of `g27Poly p` at an arbitrary element `y : ZMod p`. -/
theorem eval_g27Poly {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    (g27Poly p).eval y = ∑ k ∈ Finset.range p, g27Coeff p k * y ^ k := by
  rw [g27Poly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_C_mul, Polynomial.eval_X_pow]

/-- Evaluation of `g27Poly p` at `1` equals the sum of its coefficients over `k < p`. -/
theorem eval_one_g27Poly {p : ℕ} [Fact p.Prime] :
    (g27Poly p).eval 1 = ∑ k ∈ Finset.range p, g27Coeff p k := by
  simp [eval_g27Poly]

/-- The degree of `g27Poly p` is strictly less than `p`. -/
theorem natDegree_g27Poly_lt {p : ℕ} [Fact p.Prime] :
    (g27Poly p).natDegree < p := by
  have hp : 0 < p := Nat.Prime.pos Fact.out
  have hle : (g27Poly p).natDegree ≤ p - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_g27Poly]
    have hnot : ¬ N < p := by omega
    simp [hnot]
  omega

/-- Chu–Vandermonde identity in the symmetric product form
`∑ k ∈ range (r + 1), C(r, k) * C(s, k) = C(r + s, r)`. -/
theorem sum_choose_mul_choose_eq (r s : ℕ) :
    ∑ k ∈ Finset.range (r + 1), r.choose k * s.choose k = (r + s).choose r := by
  calc
    ∑ k ∈ Finset.range (r + 1), r.choose k * s.choose k
      = ∑ k ∈ Finset.range (r + 1), r.choose (r - k) * s.choose (r - k) :=
        (Finset.sum_range_reflect (fun k ↦ r.choose k * s.choose k) (r + 1)).symm
    _ = ∑ k ∈ Finset.range (r + 1), r.choose k * s.choose (r - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    _ = ∑ ij ∈ Finset.antidiagonal r, r.choose ij.1 * s.choose ij.2 :=
        (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ r.choose i * s.choose j) r).symm
    _ = (r + s).choose r := (Nat.add_choose_eq r s r).symm

/-- Classical binomial congruence `((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k` for `k < p`. -/
theorem choose_p_sub_one_modEq_neg_one_pow {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k < p) :
    ((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < p := Nat.lt_of_succ_lt hk
    have hih := ih hlt
    have hp_pos : 0 < p := Nat.Prime.pos Fact.out
    have hpas : p.choose (k + 1) = (p - 1).choose k + (p - 1).choose (k + 1) := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
      conv_lhs => rw [hp1, Nat.choose_succ_succ]
    have hdvd : p ∣ p.choose (k + 1) :=
      Nat.Prime.dvd_choose_self Fact.out (Nat.succ_ne_zero k) hk
    have hzero : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (p.choose (k + 1)) p).mpr hdvd
    rw [hpas, Nat.cast_add] at hzero
    have hneg : (((p - 1).choose (k + 1) : ℕ) : ZMod p) = -(((p - 1).choose k : ℕ) : ZMod p) :=
      eq_neg_of_add_eq_zero_right hzero
    rw [hneg, hih, pow_succ', neg_one_mul]

private theorem g27Coeff_eq_choose_mul_choose {p : ℕ} [Fact p.Prime] {r s : ℕ}
    (hr : (r : ZMod p) = -(3 : ZMod p)⁻¹) (hs : (s : ZMod p) = -2 * (3 : ZMod p)⁻¹) :
    ∀ k : ℕ, k < p → g27Coeff p k = ((r.choose k * s.choose k : ℕ) : ZMod p)
  | 0, _ => by simp
  | k + 1, hk => by
    have hk_lt : k < p := Nat.lt_of_succ_lt hk
    have ih := g27Coeff_eq_choose_mul_choose hr hs k hk_lt
    rw [g27Coeff_succ, ih]
    by_cases hkr : k < r
    · by_cases hks : k < s
      · have hk1_ne : (k + 1 : ZMod p) ≠ 0 := by
          have hd : ¬ p ∣ (k + 1) :=
            Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk
          simpa only [Nat.cast_add, Nat.cast_one] using
            mt (ZMod.natCast_eq_zero_iff (k + 1) p).mp hd
        have hr_eq := congrArg (fun n : ℕ ↦ (n : ZMod p)) (Nat.choose_succ_right_eq r k)
        have hs_eq := congrArg (fun n : ℕ ↦ (n : ZMod p)) (Nat.choose_succ_right_eq s k)
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hr_eq hs_eq
        rw [Nat.cast_sub hkr.le, hr] at hr_eq
        rw [Nat.cast_sub hks.le, hs] at hs_eq
        have hprod :
            ((r.choose (k + 1) * s.choose (k + 1) : ℕ) : ZMod p) * ((k + 1 : ZMod p) ^ 2) =
              ((r.choose k * s.choose k : ℕ) : ZMod p) * ((k : ZMod p) + (3 : ZMod p)⁻¹) *
                ((k : ZMod p) + 2 * (3 : ZMod p)⁻¹) := by
          calc
            ((r.choose (k + 1) * s.choose (k + 1) : ℕ) : ZMod p) * ((k + 1 : ZMod p) ^ 2)
              = ((r.choose (k + 1) : ZMod p) * ((k : ZMod p) + 1)) *
                  ((s.choose (k + 1) : ZMod p) * ((k : ZMod p) + 1)) := by
                push_cast; ring
            _ = ((r.choose k : ZMod p) * (-(3 : ZMod p)⁻¹ - (k : ZMod p))) *
                  ((s.choose k : ZMod p) * (-2 * (3 : ZMod p)⁻¹ - (k : ZMod p))) := by
                rw [hr_eq, hs_eq]
            _ = ((r.choose k * s.choose k : ℕ) : ZMod p) * ((k : ZMod p) + (3 : ZMod p)⁻¹) *
                  ((k : ZMod p) + 2 * (3 : ZMod p)⁻¹) := by
                push_cast; ring
        exact (eq_div_of_mul_eq (pow_ne_zero 2 hk1_ne) hprod).symm
      · have hsk : s ≤ k := not_lt.mp hks
        rcases eq_or_lt_of_le hsk with rfl | hsk_lt
        · rw [hs, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)]
          simp
        · rw [Nat.choose_eq_zero_of_lt hsk_lt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hsk_lt)]
          simp
    · have hrk : r ≤ k := not_lt.mp hkr
      rcases eq_or_lt_of_le hrk with rfl | hrk_lt
      · rw [hr, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)]
        simp
      · rw [Nat.choose_eq_zero_of_lt hrk_lt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hrk_lt)]
        simp

private theorem eval_one_g27Poly_of_choose_eq {p r s : ℕ} [Fact p.Prime] (hrp : r < p)
    (hsum : r + s = p - 1)
    (hcoeff : ∀ k : ℕ, k < p → g27Coeff p k = ((r.choose k * s.choose k : ℕ) : ZMod p)) :
    (g27Poly p).eval 1 = (-1 : ZMod p) ^ r := by
  rw [eval_one_g27Poly]
  calc
    ∑ k ∈ Finset.range p, g27Coeff p k
      = ∑ k ∈ Finset.range p, ((r.choose k * s.choose k : ℕ) : ZMod p) :=
        Finset.sum_congr rfl fun k hk ↦ hcoeff k (Finset.mem_range.mp hk)
    _ = ((∑ k ∈ Finset.range p, r.choose k * s.choose k : ℕ) : ZMod p) := by
        rw [Nat.cast_sum]
    _ = ((∑ k ∈ Finset.range (r + 1), r.choose k * s.choose k : ℕ) : ZMod p) := by
        congr 1
        refine (Finset.sum_subset (Finset.range_mono hrp) ?_).symm
        intro k _ hk_not
        have hrk : r < k := by
          rw [Finset.mem_range, not_lt] at hk_not
          exact hk_not
        rw [Nat.choose_eq_zero_of_lt hrk, zero_mul]
    _ = (((r + s).choose r : ℕ) : ZMod p) := by
        rw [sum_choose_mul_choose_eq]
    _ = ((p - 1).choose r : ZMod p) := by rw [hsum]
    _ = (-1 : ZMod p) ^ r := choose_p_sub_one_modEq_neg_one_pow r hrp

/-- Explicit binomial formula for `g27Coeff p k` (`k < p`) when `p % 6 = 1`:
`g27Coeff p k = C((p - 1) / 3, k) * C(2 * ((p - 1) / 3), k)` in `ZMod p`. -/
theorem g27Coeff_eq_of_mod_six_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 6 = 1) {k : ℕ}
    (hk : k < p) :
    g27Coeff p k =
      ((Nat.choose ((p - 1) / 3) k * Nat.choose (2 * ((p - 1) / 3)) k : ℕ) : ZMod p) := by
  have hp3 : p ≠ 3 := by omega
  have h3 : (3 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_prime_ne Nat.prime_three hp3
  have h3r : 3 * ((p - 1) / 3) + 1 = p := by omega
  have hr : (((p - 1) / 3 : ℕ) : ZMod p) = -(3 : ZMod p)⁻¹ := by
    have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) h3r
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      ZMod.natCast_self] at hcast
    have hmul : (3 : ZMod p) * (((p - 1) / 3 : ℕ) : ZMod p) = -1 :=
      eq_neg_of_add_eq_zero_left hcast
    rw [(eq_inv_mul_iff_mul_eq₀ h3).mpr hmul]
    ring
  have hs : ((2 * ((p - 1) / 3) : ℕ) : ZMod p) = -2 * (3 : ZMod p)⁻¹ := by
    push_cast
    rw [hr]
    ring
  exact g27Coeff_eq_choose_mul_choose hr hs k hk

/-- For primes `p ≡ 1 (mod 6)`, `(g27Poly p).eval 1 = 1` in `ZMod p`. -/
theorem eval_one_g27Poly_of_mod_six_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 6 = 1) :
    (g27Poly p).eval 1 = 1 := by
  have hrp : (p - 1) / 3 < p := by omega
  have hsum : (p - 1) / 3 + 2 * ((p - 1) / 3) = p - 1 := by omega
  rw [eval_one_g27Poly_of_choose_eq hrp hsum (fun k hk ↦ g27Coeff_eq_of_mod_six_eq_one hp hk)]
  have heven : Even ((p - 1) / 3) := ⟨(p - 1) / 6, by omega⟩
  exact heven.neg_one_pow

/-- Explicit binomial formula for `g27Coeff p k` (`k < p`) when `p % 6 = 5`:
`g27Coeff p k = C((2 * p - 1) / 3, k) * C((p - 2) / 3, k)` in `ZMod p`. -/
theorem g27Coeff_eq_of_mod_six_eq_five {p : ℕ} [Fact p.Prime] (hp : p % 6 = 5) {k : ℕ}
    (hk : k < p) :
    g27Coeff p k =
      ((Nat.choose ((2 * p - 1) / 3) k * Nat.choose ((p - 2) / 3) k : ℕ) : ZMod p) := by
  have hp3 : p ≠ 3 := by omega
  have h3 : (3 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_prime_ne Nat.prime_three hp3
  have h3r : 3 * ((2 * p - 1) / 3) + 1 = 2 * p := by omega
  have h3s : 3 * ((p - 2) / 3) + 2 = p := by omega
  have hr : (((2 * p - 1) / 3 : ℕ) : ZMod p) = -(3 : ZMod p)⁻¹ := by
    have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) h3r
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      ZMod.natCast_self, mul_zero] at hcast
    have hmul : (3 : ZMod p) * (((2 * p - 1) / 3 : ℕ) : ZMod p) = -1 :=
      eq_neg_of_add_eq_zero_left hcast
    rw [(eq_inv_mul_iff_mul_eq₀ h3).mpr hmul]
    ring
  have hs : (((p - 2) / 3 : ℕ) : ZMod p) = -2 * (3 : ZMod p)⁻¹ := by
    have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) h3s
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self] at hcast
    have hmul : (3 : ZMod p) * (((p - 2) / 3 : ℕ) : ZMod p) = -2 :=
      eq_neg_of_add_eq_zero_left hcast
    rw [(eq_inv_mul_iff_mul_eq₀ h3).mpr hmul]
    ring
  exact g27Coeff_eq_choose_mul_choose hr hs k hk

/-- For primes `p ≡ 5 (mod 6)`, `(g27Poly p).eval 1 = -1` in `ZMod p`. -/
theorem eval_one_g27Poly_of_mod_six_eq_five {p : ℕ} [Fact p.Prime] (hp : p % 6 = 5) :
    (g27Poly p).eval 1 = -1 := by
  have hrp : (2 * p - 1) / 3 < p := by omega
  have hsum : (2 * p - 1) / 3 + (p - 2) / 3 = p - 1 := by omega
  rw [eval_one_g27Poly_of_choose_eq hrp hsum (fun k hk ↦ g27Coeff_eq_of_mod_six_eq_five hp hk)]
  have hodd : Odd ((2 * p - 1) / 3) := ⟨(2 * p - 4) / 6, by omega⟩
  exact hodd.neg_one_pow

end HypergeometricTruncation

end Papers.arxiv_2510_23298
