module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jozsef Solymosi, "On the Turán number of the $G_{3\times 3}$ in linear hypergraphs",
arXiv:2504.16973v3, https://arxiv.org/abs/2504.16973. Original paper copyright (c) 2025 Jozsef
Solymosi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2504_16973.AppendixIdentities

import PaperLib.NumberTheory.LegendreSymbol.QuadraticDiffSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Appendix Counterexamples and Small-Prime Secant Verifications

Concrete machine-checked counterexamples and positive verifications on `ZMod p` for the Appendix
secant-count formulas (`main.tex`, lines 341--398) of József Solymosi,
*On the Turán number of the $G_{3\times 3}$ in linear hypergraphs* (`arXiv:2504.16973v3`):

1. **Two-point secant counts (`N_two(p)`)**:
   - `twoPointSecantCount_zmod_three_and_five`: `N_two(3) = 0` and `N_two(5) = 0`.
   - `twoPointSecantCount_zmod_seven_ne_zero`: `N_two(7) = 2 ≠ 0` (witnessed by secants through
     `{(0, 0), (1, 1)}` and `{(1, 1), (2, 4)}`), and `2 * N_two(7) = 4 ≠ 12`.
2. **Tangent-secant counts (`N_one(p)`)**:
   - `tangentSecantCount_zmod_three_ne_zero` (`3 ≡ 3 (mod 4)`, `N_one(3) = 1 ≠ 0`),
   - `tangentSecantCount_zmod_seven_ne_zero` (`7 ≡ 3 (mod 4)`, `N_one(7) = 2 ≠ 0`),
   - `tangentSecantCount_zmod_five_ne_two` (`5 ≡ 1 (mod 4)`, `N_one(5) = 1 ≠ 2`),
   - `tangentSecantCount_zmod_thirteen_ne_two` (`13 ≡ 1 (mod 4)`, `N_one(13) = 3 ≠ 2`).
3. **Total secant counts (`N(p)`)**:
   - `intersectingSecantCount_zmod_five_ne` (`N(5) = 1 ≠ 3 = (5 - 1)^2 / 16 + 2`),
   - `intersectingSecantCount_zmod_thirtyseven_ne` (`N(37) = 85 ≠ 83 = (37 - 1)^2 / 16 + 2`),
   - `intersectingSecantCount_zmod_three_and_seven` (`N(3) = 1` and `N(7) = 4`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2504_16973`:

- `twoPointSecantCount_zmod_three_and_five`, `twoPointSecantCount_zmod_seven_ne_zero`
- `tangentSecantCount_zmod_three_ne_zero`, `tangentSecantCount_zmod_seven_ne_zero`,
  `tangentSecantCount_zmod_five_ne_two`, `tangentSecantCount_zmod_thirteen_ne_two`
- `intersectingSecantCount_zmod_five_ne`, `intersectingSecantCount_zmod_thirtyseven_ne`,
  `intersectingSecantCount_zmod_three_and_seven`

## Source correspondence

- `main.tex` (Section 5, Appendix, lines 341--398):
  - Line 360 (`N_two(p) = 0`): refuted at `p = 7` (`twoPointSecantCount_zmod_seven_ne_zero`).
  - Lines 377--383 (`N_one(p)`): refuted at `p = 3, 5, 7, 13`.
  - Lines 395--396 (`N(p)`): `p ≡ 3 (mod 4)` verified at `p = 3, 7`; `p ≡ 1 (mod 4)` refuted at
    `p = 5, 37`.

## Formalization Notes

Documents concrete finite-field witnesses for all Appendix discrepancies (`main.tex`, lines
342--398); see `Papers/arxiv_2504_16973/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2504_16973

open Finset

section AppendixCounterexamples

private lemma zmod7_ord_count :
    #((univ ×ˢ univ).filter fun p : ZMod 7 × ZMod 7 ↦
      p.1 ≠ p.2 ∧ ((p.1 ^ 2 - p.2 ^ 2) ^ 2 - 4) ≠ 0 ∧
        ((p.1 ^ 2 - p.2 ^ 2) ^ 2 - 4) ^ 3 = 1) = 12 := by decide

private lemma zmod37_pow4_sum :
    (∑ x : ZMod 37,
      if x ^ 4 - 4 = 0 then (0 : ℤ) else if (x ^ 4 - 4) ^ 18 = 1 then 1 else -1) = -3 := by decide

private lemma zmod_chi8_vals :
    (ZMod.χ₈ ((3 : ℕ) : ZMod 8) = -1 ∧ ZMod.χ₈' ((3 : ℕ) : ZMod 8) = 1) ∧
      (ZMod.χ₈ ((5 : ℕ) : ZMod 8) = -1 ∧ ZMod.χ₈' ((5 : ℕ) : ZMod 8) = -1) ∧
      (ZMod.χ₈ ((7 : ℕ) : ZMod 8) = 1 ∧ ZMod.χ₈' ((7 : ℕ) : ZMod 8) = -1) ∧
      (ZMod.χ₈ ((13 : ℕ) : ZMod 8) = -1 ∧ ZMod.χ₈' ((13 : ℕ) : ZMod 8) = -1) ∧
      ZMod.χ₈ ((37 : ℕ) : ZMod 8) = -1 := by decide

private lemma zmod_secant_arith :
    ((2 : ZMod 7) = 3 ^ 2 ∧ (0 - 1 : ZMod 7) ^ 2 - 4 = 2 ^ 2 ∧
      (1 - 2 : ZMod 7) ^ 2 - 4 = 2 ^ 2 ∧ (2 : ZMod 7) ≠ 0 ∧ (1 : ZMod 7) ≠ 2) ∧
      (0 - 1 : ZMod 3) ^ 2 - 4 = 0 ∧
      ((4 : ZMod 5) = 2 ^ 2 ∧ (1 - 4 : ZMod 5) ^ 2 - 4 = 0 ∧ (1 : ZMod 5) ≠ 4) := by decide

private lemma tangentSecantCount_zmod_eq (p : ℕ) [Fact (Nat.Prime p)] (hp : p ≠ 2) :
    4 * (tangentSecantCount (ZMod p) : ℤ) =
      (p : ℤ) + 1 + ZMod.χ₈ (p : ZMod 8) + ZMod.χ₈' (p : ZMod 8) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have h4 := four_mul_tangentSecantCount hF
  rwa [quadraticChar_two hF, quadraticChar_neg_two hF, ZMod.card] at h4

/-- Small-order boundary verification for `N_two`: `twoPointSecantCount (ZMod 3) = 0` and
`twoPointSecantCount (ZMod 5) = 0` (the claim `N_two(p) = 0` first fails at `p = 7`). -/
theorem twoPointSecantCount_zmod_three_and_five :
    (have : Fact (Nat.Prime 3) := ⟨by decide⟩
     twoPointSecantCount (ZMod 3) = 0) ∧
      (have : Fact (Nat.Prime 5) := ⟨by decide⟩
       twoPointSecantCount (ZMod 5) = 0) := by
  constructor
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h := sixteen_mul_twoPointSecantCount_of_card_mod_four_eq_three (F := ZMod 3)
      (by rw [ZMod.card])
    rw [ZMod.card] at h; omega
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hF : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
    have h2 : quadraticChar (ZMod 5) 2 = -1 := by
      rw [quadraticChar_two hF, ZMod.card]; exact zmod_chi8_vals.2.1.1
    have h := sixteen_mul_twoPointSecantCount_of_card_mod_four_eq_one hF (by rw [ZMod.card])
    rw [ZMod.card, FiniteField.sum_quadraticChar_pow_four_sub_four_zmod_five_ne.1, h2] at h
    omega

/-- Counterexample at `p = 7` to `N_two(p) = 0` (`main.tex`, line 360) and to the `1/2` ordered
`(a, b)` formula (`main.tex`, line 344): `twoPointSecantCount (ZMod 7) = 2 ≠ 0`, witnessed by the
secant lines through `{(0, 0), (1, 1)}` and `{(1, 1), (2, 4)}`, while
`2 * twoPointSecantCount (ZMod 7) = 4 ≠ 12 = #{(a, b) : a ≠ b ∧ χ((a^2 - b^2)^2 - 4) = 1}`. -/
theorem twoPointSecantCount_zmod_seven_ne_zero :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    twoPointSecantCount (ZMod 7) = 2 ∧ twoPointSecantCount (ZMod 7) ≠ 0 ∧
      nonVerticalLine (0 + 1) (-(0 * 1) : ZMod 7) ∈ parabolaSecantLines (ZMod 7) ∧
      #(nonVerticalLine (0 + 1) (-(0 * 1) : ZMod 7) ∩ parabolaV2 (ZMod 7)) = 2 ∧
      nonVerticalLine (1 + 2) (-(1 * 2) : ZMod 7) ∈ parabolaSecantLines (ZMod 7) ∧
      #(nonVerticalLine (1 + 2) (-(1 * 2) : ZMod 7) ∩ parabolaV2 (ZMod 7)) = 2 ∧
      2 * twoPointSecantCount (ZMod 7) ≠
        #((univ ×ˢ univ).filter fun p : ZMod 7 × ZMod 7 ↦
          p.1 ≠ p.2 ∧ quadraticChar (ZMod 7) ((p.1 ^ 2 - p.2 ^ 2) ^ 2 - 4) = 1) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; dsimp only
  have hF : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hN2 : twoPointSecantCount (ZMod 7) = 2 := by
    have h16 := sixteen_mul_twoPointSecantCount_of_card_mod_four_eq_three (F := ZMod 7)
      (by rw [ZMod.card]); rw [ZMod.card] at h16; omega
  rcases zmod_secant_arith.1 with ⟨h2sq, hd1, hd2, h2ne, h12ne⟩
  have hsq0 : (0 : ZMod 7) ∈ squareFinset (ZMod 7) := (mem_squareFinset_iff _).mpr IsSquare.zero
  have hsq1 : (1 : ZMod 7) ∈ squareFinset (ZMod 7) := (mem_squareFinset_iff _).mpr IsSquare.one
  have hsq2 : (2 : ZMod 7) ∈ squareFinset (ZMod 7) :=
    (mem_squareFinset_iff _).mpr ⟨3, by rw [h2sq, sq]⟩
  have hL1 := nonVerticalLine_secant_mem hsq0 hsq1 (zero_ne_one : (0 : ZMod 7) ≠ 1)
  have hL2 := nonVerticalLine_secant_mem hsq1 hsq2 h12ne
  have hL1_card : #(nonVerticalLine (0 + 1) (-(0 * 1) : ZMod 7) ∩ parabolaV2 (ZMod 7)) = 2 := by
    have hc := card_inter_nonVerticalLine_parabolaV2 hF (0 : ZMod 7) 1
    rw [hd1, quadraticChar_sq_one' h2ne] at hc; omega
  have hL2_card : #(nonVerticalLine (1 + 2) (-(1 * 2) : ZMod 7) ∩ parabolaV2 (ZMod 7)) = 2 := by
    have hc := card_inter_nonVerticalLine_parabolaV2 hF (1 : ZMod 7) 2
    rw [hd2, quadraticChar_sq_one' h2ne] at hc; omega
  have hord : #((univ ×ˢ univ).filter fun p : ZMod 7 × ZMod 7 ↦
      p.1 ≠ p.2 ∧ quadraticChar (ZMod 7) ((p.1 ^ 2 - p.2 ^ 2) ^ 2 - 4) = 1) = 12 := by
    have hfilter_eq : (univ ×ˢ univ).filter (fun p : ZMod 7 × ZMod 7 ↦
        p.1 ≠ p.2 ∧ quadraticChar (ZMod 7) ((p.1 ^ 2 - p.2 ^ 2) ^ 2 - 4) = 1) =
        (univ ×ˢ univ).filter (fun p : ZMod 7 × ZMod 7 ↦
          p.1 ≠ p.2 ∧ ((p.1 ^ 2 - p.2 ^ 2) ^ 2 - 4) ≠ 0 ∧
            ((p.1 ^ 2 - p.2 ^ 2) ^ 2 - 4) ^ 3 = 1) := by
      ext p; simp only [mem_filter, mem_product, mem_univ, true_and, and_congr_right_iff]; intro _
      by_cases hz : (p.1 ^ 2 - p.2 ^ 2) ^ 2 - 4 = 0 <;>
        [simp [hz]; (rw [quadraticChar_eq_pow_of_char_ne_two hF hz, ZMod.card]; simp [hz])]
    rw [hfilter_eq, zmod7_ord_count]
  exact ⟨hN2, by omega, hL1, hL1_card, hL2, hL2_card, by omega⟩

/-- Counterexample at `p = 3` (`3 ≡ 3 (mod 4)`) to the tangent-secant claim (`main.tex`, lines
377--383): `tangentSecantCount (ZMod 3) = 1 ≠ 0`, witnessed by the secant line through `(0, 0)` and
`(1, 1)`. -/
theorem tangentSecantCount_zmod_three_ne_zero :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    3 % 4 = 3 ∧ tangentSecantCount (ZMod 3) = 1 ∧ tangentSecantCount (ZMod 3) ≠ 0 ∧
      nonVerticalLine (0 + 1) (-(0 * 1) : ZMod 3) ∈ parabolaSecantLines (ZMod 3) ∧
      #(nonVerticalLine (0 + 1) (-(0 * 1) : ZMod 3) ∩ parabolaV2 (ZMod 3)) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩; dsimp only
  have hF : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have htan : tangentSecantCount (ZMod 3) = 1 := by
    have h4 := tangentSecantCount_zmod_eq 3 (by decide)
    rw [zmod_chi8_vals.1.1, zmod_chi8_vals.1.2] at h4; omega
  have hL := nonVerticalLine_secant_mem ((mem_squareFinset_iff _).mpr IsSquare.zero)
    ((mem_squareFinset_iff _).mpr IsSquare.one) (zero_ne_one : (0 : ZMod 3) ≠ 1)
  have hL_card : #(nonVerticalLine (0 + 1) (-(0 * 1) : ZMod 3) ∩ parabolaV2 (ZMod 3)) = 1 := by
    have hc := card_inter_nonVerticalLine_parabolaV2 hF (0 : ZMod 3) 1
    rw [zmod_secant_arith.2.1, quadraticChar_zero] at hc; omega
  exact ⟨rfl, htan, by omega, hL, hL_card⟩

/-- Counterexample at `p = 7` (`7 ≡ 3 (mod 4)`) to the tangent-secant claim (`main.tex`, lines
377--383): `tangentSecantCount (ZMod 7) = 2 ≠ 0`. -/
theorem tangentSecantCount_zmod_seven_ne_zero :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    7 % 4 = 3 ∧ tangentSecantCount (ZMod 7) = 2 ∧ tangentSecantCount (ZMod 7) ≠ 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; dsimp only
  have h4 := tangentSecantCount_zmod_eq 7 (by decide)
  rw [zmod_chi8_vals.2.2.1.1, zmod_chi8_vals.2.2.1.2] at h4; exact ⟨rfl, by omega, by omega⟩

/-- Counterexample at `p = 5` (`5 ≡ 1 (mod 4)`) to the tangent-secant claim (`main.tex`, lines
377--383): `tangentSecantCount (ZMod 5) = 1 ≠ 2`, witnessed by the secant line through `(1, 1)` and
`(4, 1)`. -/
theorem tangentSecantCount_zmod_five_ne_two :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    5 % 4 = 1 ∧ tangentSecantCount (ZMod 5) = 1 ∧ tangentSecantCount (ZMod 5) ≠ 2 ∧
      nonVerticalLine (1 + 4) (-(1 * 4) : ZMod 5) ∈ parabolaSecantLines (ZMod 5) ∧
      #(nonVerticalLine (1 + 4) (-(1 * 4) : ZMod 5) ∩ parabolaV2 (ZMod 5)) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; dsimp only
  have hF : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have htan : tangentSecantCount (ZMod 5) = 1 := by
    have h4 := tangentSecantCount_zmod_eq 5 (by decide)
    rw [zmod_chi8_vals.2.1.1, zmod_chi8_vals.2.1.2] at h4; omega
  rcases zmod_secant_arith.2.2 with ⟨h4sq, hd5, h14ne⟩
  have hsq4 : (4 : ZMod 5) ∈ squareFinset (ZMod 5) :=
    (mem_squareFinset_iff _).mpr ⟨2, by rw [h4sq, sq]⟩
  have hL := nonVerticalLine_secant_mem ((mem_squareFinset_iff _).mpr IsSquare.one) hsq4 h14ne
  have hL_card : #(nonVerticalLine (1 + 4) (-(1 * 4) : ZMod 5) ∩ parabolaV2 (ZMod 5)) = 1 := by
    have hc := card_inter_nonVerticalLine_parabolaV2 hF (1 : ZMod 5) 4
    rw [hd5, quadraticChar_zero] at hc; omega
  exact ⟨rfl, htan, by omega, hL, hL_card⟩

/-- Counterexample at `p = 13` (`13 ≡ 1 (mod 4)`) to the tangent-secant claim (`main.tex`, lines
377--383): `tangentSecantCount (ZMod 13) = 3 ≠ 2`. -/
theorem tangentSecantCount_zmod_thirteen_ne_two :
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    13 % 4 = 1 ∧ tangentSecantCount (ZMod 13) = 3 ∧ tangentSecantCount (ZMod 13) ≠ 2 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩; dsimp only
  have h4 := tangentSecantCount_zmod_eq 13 (by decide)
  rw [zmod_chi8_vals.2.2.2.1.1, zmod_chi8_vals.2.2.2.1.2] at h4; exact ⟨rfl, by omega, by omega⟩

/-- Counterexample at `p = 5` (`5 ≡ 1 (mod 4)`) to `N(p) = (p - 1)^2 / 16 + 2` (`main.tex`, line
396): `intersectingSecantCount (ZMod 5) = 1 ≠ 3 = (5 - 1)^2 / 16 + 2`. -/
theorem intersectingSecantCount_zmod_five_ne :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    5 % 4 = 1 ∧ intersectingSecantCount (ZMod 5) = 1 ∧
      intersectingSecantCount (ZMod 5) ≠ (5 - 1) ^ 2 / 16 + 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; dsimp only
  have hF : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h2 : quadraticChar (ZMod 5) 2 = -1 := by
    rw [quadraticChar_two hF, ZMod.card]; exact zmod_chi8_vals.2.1.1
  have hN16 := sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_one hF (by rw [ZMod.card])
  rw [ZMod.card, FiniteField.sum_quadraticChar_pow_four_sub_four_zmod_five_ne.1, h2] at hN16
  exact ⟨rfl, by omega, by omega⟩

/-- Counterexample at `p = 37` (`37 ≡ 1 (mod 4)`) to `N(p) = (p - 1)^2 / 16 + 2` (`main.tex`, line
396): `intersectingSecantCount (ZMod 37) = 85 ≠ 83 = (37 - 1)^2 / 16 + 2`. -/
theorem intersectingSecantCount_zmod_thirtyseven_ne :
    have : Fact (Nat.Prime 37) := ⟨by decide⟩
    37 % 4 = 1 ∧ intersectingSecantCount (ZMod 37) = 85 ∧
      intersectingSecantCount (ZMod 37) ≠ (37 - 1) ^ 2 / 16 + 2 := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩; dsimp only
  have hF : ringChar (ZMod 37) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h2 : quadraticChar (ZMod 37) 2 = -1 := by
    rw [quadraticChar_two hF, ZMod.card]; exact zmod_chi8_vals.2.2.2.2
  have hsum : (∑ x : ZMod 37, quadraticChar (ZMod 37) (x ^ 4 - 4)) = -3 := by
    have hpow : ∀ x : ZMod 37, quadraticChar (ZMod 37) (x ^ 4 - 4) =
        if x ^ 4 - 4 = 0 then (0 : ℤ) else if (x ^ 4 - 4) ^ 18 = 1 then 1 else -1 := fun x ↦ by
      by_cases hz : x ^ 4 - 4 = 0 <;>
        [simp [hz]; (rw [quadraticChar_eq_pow_of_char_ne_two hF hz, ZMod.card]; simp [hz])]
    rw [sum_congr rfl fun x _ ↦ hpow x, zmod37_pow4_sum]
  have hN16 := sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_one hF (by rw [ZMod.card])
  rw [ZMod.card, hsum, h2] at hN16; exact ⟨rfl, by omega, by omega⟩

/-- Verification of the exact `p ≡ 3 (mod 4)` branch (`main.tex`, line 395) on `ZMod 3` and
`ZMod 7`: `N(3) = 1 = (3 + 1)^2 / 16` and `N(7) = 4 = (7 + 1)^2 / 16`. -/
theorem intersectingSecantCount_zmod_three_and_seven :
    (have : Fact (Nat.Prime 3) := ⟨by decide⟩
     intersectingSecantCount (ZMod 3) = (3 + 1) ^ 2 / 16) ∧
      (have : Fact (Nat.Prime 7) := ⟨by decide⟩
       intersectingSecantCount (ZMod 7) = (7 + 1) ^ 2 / 16) := by
  constructor
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h := sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_three (F := ZMod 3)
      (by rw [ZMod.card]); rw [ZMod.card] at h; omega
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have h := sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_three (F := ZMod 7)
      (by rw [ZMod.card]); rw [ZMod.card] at h; omega

end AppendixCounterexamples

end Papers.arxiv_2504_16973
