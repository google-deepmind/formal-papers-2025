module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. C. Ajeyakashi, H. S. Sumanth Bharadwaj,
   S. Chandankumar, "Extending Recent Congruence Results on $t$-Schur overpartitions",
   arXiv:2508.16346 (v1), https://arxiv.org/abs/2508.16346. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16346.ThreeDissections

import Mathlib.Tactic

/-!
# Dissections of $\overline{S_3}$, Nadji–Ahmia's Lemma, and Theorem 1.1

Formalization of the $2$-dissections (Eq. (4.38), Eq. (4.39)) and exact `6n + 1`,
`6n + 3`, `6n + 5` dissections of $\overline{S_3}$, Lemma 1.1 (Eq. (1.4) and
Eq. (1.5)), and Theorem 1.1 (Eq. (4.1), repaired Eq. (1.6), Eq. (1.7),
and Eq. (1.8)) together with the counterexample `tm1_literal_false`, from Sections 1 and 4
of K. C. Ajeyakashi, H. S. Sumanth Bharadwaj, and S. Chandankumar,
*Extending Recent Congruence Results on $t$-Schur Overpartitions* (`arXiv:2508.16346v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_16346.dissect_dissect`.
- `Papers.arxiv_2508_16346.schurOverpartitionSeries_three_two_dissect`,
  `Papers.arxiv_2508_16346.dissect_two_zero_schurOverpartitionSeries_three` (Eq. (4.38)),
  `Papers.arxiv_2508_16346.dissect_two_one_schurOverpartitionSeries_three` (Eq. (4.39)).
- `Papers.arxiv_2508_16346.dissect_six_one_schurOverpartitionSeries_three`,
  `Papers.arxiv_2508_16346.dissect_six_three_schurOverpartitionSeries_three`
  ((6, 3)-dissection, cf. Eq. (4.7)),
  `Papers.arxiv_2508_16346.dissect_six_five_schurOverpartitionSeries_three`.
- `Papers.arxiv_2508_16346.dissect_twelve_seven_schurOverpartitionSeries_three` (Eq. (1.4)),
  `Papers.arxiv_2508_16346.dissect_twelve_eleven_schurOverpartitionSeries_three` (Eq. (1.5)),
  `Papers.arxiv_2508_16346.schurOverpartitionCount_three_twelve_mul_add_seven`,
  `Papers.arxiv_2508_16346.schurOverpartitionCount_three_twelve_mul_add_eleven`.
- `Papers.arxiv_2508_16346.schurOverpartitionSeries_three_mul_expand_eq` (Eq. (4.1)),
  `Papers.arxiv_2508_16346.dissect_three_zero_schurOverpartitionSeries_three_mul`
  (repaired Eq. (1.6)),
  `Papers.arxiv_2508_16346.dissect_three_one_schurOverpartitionSeries_three_mul`
  (Eq. (1.7)),
  `Papers.arxiv_2508_16346.dissect_three_two_schurOverpartitionSeries_three_mul`
  (Eq. (1.8)),
  `Papers.arxiv_2508_16346.tm1_literal_false`.

## Source correspondence

- `t-_Schur_Overpartions.tex`: Section 1 (Lemma 1.1,
  lines 125–132; Theorem 1.1, lines 145–160) and Section 4 (lines 569–581, 769–781).

## Formalization Notes

- Eq. (1.6) (line 147) prints a spurious $f_4$ in the first numerator
  (`tm1_literal_false` shows mismatch at $\ell = 1$, $n = 4$, coefficient $22 \ne 21$).
  Repaired in `dissect_three_zero_schurOverpartitionSeries_three_mul`.
-/

public section

open QAnalogue
open PowerSeries (X C expand dissect pentagonalSeries)
open scoped Finset PowerSeries

namespace Papers.arxiv_2508_16346

/-! ### Private Helpers -/

private noncomputable def pser (R : Type*) [CommRing R] (k : ℕ) [NeZero k] : R⟦X⟧ :=
  expand k (NeZero.ne k) (pentagonalSeries R)

private lemma pser_def (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    pser R k = expand k (NeZero.ne k) (pentagonalSeries R) := rfl

private lemma isUnit_pser {R : Type*} [CommRing R] (k : ℕ) [NeZero k] : IsUnit (pser R k) := by
  rw [pser_def]; exact isUnit_expand_E k

private lemma expand_pentagonal_eq_pser {R : Type*} [CommRing R] (a : ℕ) [NeZero a] :
    expand a (NeZero.ne a) (pentagonalSeries R) = pser R a := rfl

private lemma expand_pser {R : Type*} [CommRing R] (a b : ℕ) [NeZero a] [NeZero b] :
    expand a (NeZero.ne a) (pser R b) = pser R (a * b) := by
  rw [pser_def, pser_def, expand_expand_eq']

private lemma expand_congr_nat {R : Type*} [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a = b) (f : R⟦X⟧) : expand a ha f = expand b hb f := by
  subst hab; rfl

private lemma expand_expand_congr {R : Type*} [CommRing R] {p q r : ℕ} (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) (h : p * q = r) (f : R⟦X⟧) :
    expand p hp (expand q hq f) = expand r hr f := by
  rw [expand_expand_eq' hp hq]; exact expand_congr_nat _ hr h f

private lemma cc_inv_of_cc_one {R : Type*} [CommRing R] {u : R⟦X⟧} (hu : IsUnit u)
    (hcu : PowerSeries.constantCoeff u = 1) : PowerSeries.constantCoeff (Ring.inverse u) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one, hcu, one_mul] at h; exact h

private lemma constantCoeff_pser {R : Type*} [CommRing R] (k : ℕ) [NeZero k] :
    PowerSeries.constantCoeff (pser R k) = 1 := by
  rw [pser_def, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]

private lemma mul_inv_eq_mul_inv {R : Type*} [CommRing R] {a b c d : R⟦X⟧}
    (hb : IsUnit b) (hd : IsUnit d) (h : a * d = c * b) :
    a * Ring.inverse b = c * Ring.inverse d := by
  refine (hb.mul hd).mul_right_cancel ?_
  calc a * Ring.inverse b * (b * d)
      = (a * d) * (Ring.inverse b * b) := by ring
    _ = c * (Ring.inverse d * d) * b := by
        rw [h, Ring.inverse_mul_cancel _ hb, Ring.inverse_mul_cancel _ hd]; ring
    _ = c * Ring.inverse d * (b * d) := by ring

private lemma mul_inv_mul_mul_inv {R : Type*} [CommRing R] {a b c d e f : R⟦X⟧}
    (hb : IsUnit b) (hd : IsUnit d) (hf : IsUnit f) (h : a * c * f = e * (b * d)) :
    (a * Ring.inverse b) * (c * Ring.inverse d) = e * Ring.inverse f := by
  refine (hb.mul (hd.mul hf)).mul_right_cancel ?_
  calc (a * Ring.inverse b) * (c * Ring.inverse d) * (b * (d * f))
      = (a * c * f) * ((Ring.inverse b * b) * (Ring.inverse d * d)) := by ring
    _ = e * (Ring.inverse f * f) * (b * d) := by
        rw [h, Ring.inverse_mul_cancel _ hb, Ring.inverse_mul_cancel _ hd,
          Ring.inverse_mul_cancel _ hf]; ring
    _ = e * Ring.inverse f * (b * (d * f)) := by ring

private lemma mul_inv_mul_three {R : Type*} [CommRing R] {a₁ b₁ a₂ b₂ a₃ b₃ e f : R⟦X⟧}
    (hb₁ : IsUnit b₁) (hb₂ : IsUnit b₂) (hb₃ : IsUnit b₃) (hf : IsUnit f)
    (h : a₁ * a₂ * a₃ * f = e * (b₁ * b₂ * b₃)) :
    (a₁ * Ring.inverse b₁) * (a₂ * Ring.inverse b₂) * (a₃ * Ring.inverse b₃) =
      e * Ring.inverse f := by
  refine ((hb₁.mul hb₂).mul (hb₃.mul hf)).mul_right_cancel ?_
  calc (a₁ * Ring.inverse b₁) * (a₂ * Ring.inverse b₂) * (a₃ * Ring.inverse b₃) *
        ((b₁ * b₂) * (b₃ * f))
      = (a₁ * a₂ * a₃ * f) *
          ((Ring.inverse b₁ * b₁) * (Ring.inverse b₂ * b₂) * (Ring.inverse b₃ * b₃)) := by ring
    _ = e * (Ring.inverse f * f) * (b₁ * b₂ * b₃) := by
        rw [h, Ring.inverse_mul_cancel _ hb₁, Ring.inverse_mul_cancel _ hb₂,
          Ring.inverse_mul_cancel _ hb₃, Ring.inverse_mul_cancel _ hf]; ring
    _ = e * Ring.inverse f * ((b₁ * b₂) * (b₃ * f)) := by ring

/-- Composition of power-series dissections:
`dissect a r (dissect b s f) = dissect (b * a) (b * r + s) f`. -/
theorem dissect_dissect {R : Type*} [Semiring R] (a b r s : ℕ) (f : R⟦X⟧) :
    dissect a r (dissect b s f) = dissect (b * a) (b * r + s) f := by
  ext n
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_dissect, PowerSeries.coeff_dissect,
    show b * (a * n + r) + s = b * a * n + (b * r + s) by ring]

/-! ### `2`- and `6`-Dissections of $\overline{S_3}(n)$ (Eqs. (4.38)–(4.39)) -/

section DissectionsS3

/-- `2`-dissection of `\overline{S_3}` (Section 4, lines 770–774):
`S_3 = f_4^3 f_{12}^3 (f_2^2 f_6^2 f_8 f_{24})^{-1} + 2 X f_8 f_{24} (f_2 f_6)^{-1}`. -/
theorem schurOverpartitionSeries_three_two_dissect (R : Type*) [CommRing R] :
    schurOverpartitionSeries 3 R =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) *
            expand 24 (NeZero.ne 24) (pentagonalSeries R)) +
        2 * (X * expand 8 (NeZero.ne 8) (pentagonalSeries R) *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R))) := by
  have hs3 := schurOverpartitionSeries_eq_euler_ringInverse
    (R := R) (t := 3) (by decide) (by decide)
  rw [expand_congr_nat (by omega) (NeZero.ne 12) (by decide : 4 * 3 = 12),
    expand_congr_nat (by omega) (NeZero.ne 6) (by decide : 2 * 3 = 6)] at hs3
  have h32 := expand_three_pentagonalSeries_sq_mul_inv_sq_dissect_two R
  simp only [← pser_def] at hs3 h32 ⊢
  let E1 := pentagonalSeries R
  let E2 := pser R 2; let E3 := pser R 3; let E4 := pser R 4
  let E6 := pser R 6; let E8 := pser R 8; let E12 := pser R 12; let E24 := pser R 24
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries R
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu4 : IsUnit E4 := isUnit_pser 4
  have hu6 : IsUnit E6 := isUnit_pser 6; have hu8 : IsUnit E8 := isUnit_pser 8
  have hu12 : IsUnit E12 := isUnit_pser 12; have hu24 : IsUnit E24 := isUnit_pser 24
  have hfac : schurOverpartitionSeries 3 R =
      (E2 ^ 3 * E12 * Ring.inverse (E4 * E6 ^ 3)) * (E3 ^ 2 * Ring.inverse (E1 ^ 2)) := by
    rw [hs3]
    symm
    refine mul_inv_mul_mul_inv (hu4.mul (hu6.pow 3)) (hu1.pow 2)
      (((hu1.pow 2).mul hu4).mul (hu6.pow 3)) ?_
    ring
  rw [hfac, h32, mul_add]
  congr 1
  · refine mul_inv_mul_mul_inv (hu4.mul (hu6.pow 3))
      (((hu2.pow 5).mul hu8).mul hu24)
      ((((hu2.pow 2).mul (hu6.pow 2)).mul hu8).mul hu24) ?_
    ring
  · rw [show (E2 ^ 3 * E12 * Ring.inverse (E4 * E6 ^ 3)) *
        (2 * (X * E4 * E6 ^ 2 * E8 * E24 * Ring.inverse (E2 ^ 4 * E12))) =
      2 * ((E2 ^ 3 * E12 * Ring.inverse (E4 * E6 ^ 3)) *
        (X * E4 * E6 ^ 2 * E8 * E24 * Ring.inverse (E2 ^ 4 * E12))) by ring,
      show 2 * (X * E8 * E24 * Ring.inverse (E2 * E6)) =
        2 * ((X * E8 * E24) * Ring.inverse (E2 * E6)) by ring]
    congr 1
    refine mul_inv_mul_mul_inv (hu4.mul (hu6.pow 3)) ((hu2.pow 4).mul hu12) (hu2.mul hu6) ?_
    ring

/-- Even `2`-dissection Eq. (4.38) of `\overline{S_3}`:
`dissect 2 0 (S_3) = f_2^3 f_6^3 (f_1^2 f_3^2 f_4 f_{12})^{-1}`. -/
theorem dissect_two_zero_schurOverpartitionSeries_three (R : Type*) [CommRing R] :
    dissect 2 0 (schurOverpartitionSeries 3 R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          Ring.inverse (pentagonalSeries R ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R)) := by
  have hu : IsUnit (pentagonalSeries R ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
      expand 12 (NeZero.ne 12) (pentagonalSeries R)) :=
    ((((PowerSeries.isUnit_pentagonalSeries R).pow 2).mul (isUnit_expand_E_pow 3 2)).mul
      (isUnit_expand_E 4)).mul (isUnit_expand_E 12)
  have hu2 : IsUnit (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) :=
    (PowerSeries.isUnit_pentagonalSeries R).mul (isUnit_expand_E 3)
  have h := schurOverpartitionSeries_three_two_dissect R
  have heq : schurOverpartitionSeries 3 R =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          Ring.inverse (pentagonalSeries R ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R))) +
        X * expand 2 (NeZero.ne 2) (2 * (expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R *
            expand 3 (NeZero.ne 3) (pentagonalSeries R)))) := by
    rw [h]
    simp only [map_mul, map_pow, map_ofNat, map_ringInverse_of_isUnit _ hu,
      map_ringInverse_of_isUnit _ hu2]
    simp only [expand_pentagonal_eq_pser 2, ← pser_def, expand_pser 2 2, expand_pser 2 3,
      expand_pser 2 4, expand_pser 2 6, expand_pser 2 12, Nat.reduceMul]
    ring
  exact PowerSeries.dissect_two_zero_of_eq heq

/-- Odd `2`-dissection Eq. (4.39) of `\overline{S_3}`:
`dissect 2 1 (S_3) = 2 f_4 f_{12} (f_1 f_3)^{-1}`. -/
theorem dissect_two_one_schurOverpartitionSeries_three (R : Type*) [CommRing R] :
    dissect 2 1 (schurOverpartitionSeries 3 R) =
      2 * (expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R))) := by
  have hu : IsUnit (pentagonalSeries R ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
      expand 12 (NeZero.ne 12) (pentagonalSeries R)) :=
    ((((PowerSeries.isUnit_pentagonalSeries R).pow 2).mul (isUnit_expand_E_pow 3 2)).mul
      (isUnit_expand_E 4)).mul (isUnit_expand_E 12)
  have hu2 : IsUnit (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) :=
    (PowerSeries.isUnit_pentagonalSeries R).mul (isUnit_expand_E 3)
  have h := schurOverpartitionSeries_three_two_dissect R
  have heq : schurOverpartitionSeries 3 R =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          Ring.inverse (pentagonalSeries R ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R))) +
        X * expand 2 (NeZero.ne 2) (2 * (expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R *
            expand 3 (NeZero.ne 3) (pentagonalSeries R)))) := by
    rw [h]
    simp only [map_mul, map_pow, map_ofNat, map_ringInverse_of_isUnit _ hu,
      map_ringInverse_of_isUnit _ hu2]
    simp only [expand_pentagonal_eq_pser 2, ← pser_def, expand_pser 2 2, expand_pser 2 3,
      expand_pser 2 4, expand_pser 2 6, expand_pser 2 12, Nat.reduceMul]
    ring
  exact PowerSeries.dissect_two_one_of_eq heq

private lemma dissect_two_one_schurOverpartitionSeries_three_eq_three_dissect
    (R : Type*) [CommRing R] :
    dissect 2 1 (schurOverpartitionSeries 3 R) =
      expand 3 (NeZero.ne 3) (2 * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
          Ring.inverse (pentagonalSeries R ^ 4 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2))) +
        X * expand 3 (NeZero.ne 3) (2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 5 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2))) +
        X ^ 2 * expand 3 (NeZero.ne 3) (4 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 4))) := by
  have h21 := dissect_two_one_schurOverpartitionSeries_three R
  have h41 := expand_four_mul_inv_dissect_three R
  simp only [← pser_def] at h21 h41 ⊢
  let E1 := pentagonalSeries R
  let E2 := pser R 2; let E3 := pser R 3; let E4 := pser R 4
  let E6 := pser R 6; let E9 := pser R 9; let E12 := pser R 12
  let E18 := pser R 18; let E36 := pser R 36
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries R
  have hu3 : IsUnit E3 := isUnit_pser 3; have hu4 : IsUnit E4 := isUnit_pser 4
  have hu6 : IsUnit E6 := isUnit_pser 6; have hu12 : IsUnit E12 := isUnit_pser 12
  have hu18 : IsUnit E18 := isUnit_pser 18; have hu36 : IsUnit E36 := isUnit_pser 36
  have hfac : dissect 2 1 (schurOverpartitionSeries 3 R) =
      (2 * E12 * Ring.inverse E3) * (E4 * Ring.inverse E1) := by
    rw [h21]
    rw [show 2 * (E4 * E12 * Ring.inverse (E1 * E3)) =
        (2 * E4 * E12) * Ring.inverse (E1 * E3) by ring]
    symm
    refine mul_inv_mul_mul_inv hu3 hu1 (hu1.mul hu3) ?_
    ring
  rw [hfac, h41, mul_add, mul_add]
  have h0 : (2 * E12 * Ring.inverse E3) *
        (E12 * E18 ^ 4 * Ring.inverse (E3 ^ 3 * E36 ^ 2)) =
      expand 3 (NeZero.ne 3) (2 * (E4 ^ 2 * E6 ^ 4 * Ring.inverse (E1 ^ 4 * E12 ^ 2))) := by
    have huA := (hu1.pow 4).mul (hu12.pow 2)
    rw [map_mul, map_ofNat, map_mul, map_mul, map_pow, map_pow,
      map_ringInverse_of_isUnit _ huA, map_mul, map_pow, map_pow]
    simp only [E1, E4, E6, E12, expand_pentagonal_eq_pser 3, expand_pser 3 4, expand_pser 3 6,
      expand_pser 3 12, Nat.reduceMul]
    rw [show 2 * (E12 ^ 2 * E18 ^ 4 * Ring.inverse (E3 ^ 4 * E36 ^ 2)) =
        (2 * E12 ^ 2 * E18 ^ 4) * Ring.inverse (E3 ^ 4 * E36 ^ 2) by ring]
    refine mul_inv_mul_mul_inv hu3 ((hu3.pow 3).mul (hu36.pow 2)) ((hu3.pow 4).mul (hu36.pow 2)) ?_
    ring
  have h1 : (2 * E12 * Ring.inverse E3) *
        (X * E6 ^ 2 * E9 ^ 3 * E36 * Ring.inverse (E3 ^ 4 * E18 ^ 2)) =
      X * expand 3 (NeZero.ne 3)
        (2 * (E2 ^ 2 * E3 ^ 3 * E4 * E12 * Ring.inverse (E1 ^ 5 * E6 ^ 2))) := by
    have huB := (hu1.pow 5).mul (hu6.pow 2)
    rw [map_mul, map_ofNat, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      map_ringInverse_of_isUnit _ huB, map_mul, map_pow, map_pow]
    simp only [E1, E2, E3, E4, E6, E12, expand_pentagonal_eq_pser 3, expand_pser 3 2,
      expand_pser 3 3, expand_pser 3 4, expand_pser 3 6, expand_pser 3 12, Nat.reduceMul]
    rw [show (2 * E12 * Ring.inverse E3) *
          (X * E6 ^ 2 * E9 ^ 3 * E36 * Ring.inverse (E3 ^ 4 * E18 ^ 2)) =
        X * ((2 * E12 * Ring.inverse E3) *
          (E6 ^ 2 * E9 ^ 3 * E36 * Ring.inverse (E3 ^ 4 * E18 ^ 2))) by ring,
      show 2 * (E6 ^ 2 * E9 ^ 3 * E12 * E36 * Ring.inverse (E3 ^ 5 * E18 ^ 2)) =
        (2 * E6 ^ 2 * E9 ^ 3 * E12 * E36) * Ring.inverse (E3 ^ 5 * E18 ^ 2) by ring]
    congr 1
    refine mul_inv_mul_mul_inv hu3 ((hu3.pow 4).mul (hu18.pow 2)) ((hu3.pow 5).mul (hu18.pow 2)) ?_
    ring
  have h2 : (2 * E12 * Ring.inverse E3) *
        (2 * (X ^ 2 * E6 * E18 * E36 * Ring.inverse (E3 ^ 3))) =
      X ^ 2 * expand 3 (NeZero.ne 3)
        (4 * (E2 * E4 * E6 * E12 * Ring.inverse (E1 ^ 4))) := by
    have huC := hu1.pow 4
    rw [map_mul, map_ofNat, map_mul, map_mul, map_mul, map_mul,
      map_ringInverse_of_isUnit _ huC, map_pow]
    simp only [E1, E2, E4, E6, E12, expand_pentagonal_eq_pser 3, expand_pser 3 2,
      expand_pser 3 4, expand_pser 3 6, expand_pser 3 12, Nat.reduceMul]
    rw [show (2 * E12 * Ring.inverse E3) *
          (2 * (X ^ 2 * E6 * E18 * E36 * Ring.inverse (E3 ^ 3))) =
        X ^ 2 * ((4 * E12 * Ring.inverse E3) * (E6 * E18 * E36 * Ring.inverse (E3 ^ 3))) by ring,
      show 4 * (E6 * E12 * E18 * E36 * Ring.inverse (E3 ^ 4)) =
        (4 * E6 * E12 * E18 * E36) * Ring.inverse (E3 ^ 4) by ring]
    congr 1
    refine mul_inv_mul_mul_inv hu3 (hu3.pow 3) (hu3.pow 4) ?_
    ring
  rw [h0, h1, h2]

/-- Exact `(6, 1)`-dissection of `\overline{S_3}`:
`dissect 6 1 (S_3) = 2 f_4^2 f_6^4 (f_1^4 f_{12}^2)^{-1}`. -/
theorem dissect_six_one_schurOverpartitionSeries_three (R : Type*) [CommRing R] :
    dissect 6 1 (schurOverpartitionSeries 3 R) =
      2 * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
        Ring.inverse (pentagonalSeries R ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2)) := by
  change dissect (2 * 3) (2 * 0 + 1) _ = _
  rw [← dissect_dissect]
  exact PowerSeries.dissect_three_zero_of_eq
    (dissect_two_one_schurOverpartitionSeries_three_eq_three_dissect R)

/-- Exact `(6, 3)`-dissection of `\overline{S_3}` ((6, 3)-dissection, cf. Eq. (4.7)):
`dissect 6 3 (S_3) = 2 f_2^2 f_3^3 f_4 f_{12} (f_1^5 f_6^2)^{-1}`. -/
theorem dissect_six_three_schurOverpartitionSeries_three (R : Type*) [CommRing R] :
    dissect 6 3 (schurOverpartitionSeries 3 R) =
      2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R ^ 5 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2)) := by
  change dissect (2 * 3) (2 * 1 + 1) _ = _
  rw [← dissect_dissect]
  exact PowerSeries.dissect_three_one_of_eq
    (dissect_two_one_schurOverpartitionSeries_three_eq_three_dissect R)

/-- Exact `(6, 5)`-dissection of `\overline{S_3}`:
`dissect 6 5 (S_3) = 4 f_2 f_4 f_6 f_{12} f_1^{-4}`. -/
theorem dissect_six_five_schurOverpartitionSeries_three (R : Type*) [CommRing R] :
    dissect 6 5 (schurOverpartitionSeries 3 R) =
      4 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R ^ 4)) := by
  change dissect (2 * 3) (2 * 2 + 1) _ = _
  rw [← dissect_dissect]
  exact PowerSeries.dissect_three_two_of_eq
    (dissect_two_one_schurOverpartitionSeries_three_eq_three_dissect R)

end DissectionsS3

/-! ### Lemma 1.1 (Eq. (1.4) and Eq. (1.5), lines 125–132) -/

section NadjiAhmia

/-- Lemma 1.1, Eq. (1.4):
`dissect 12 7 (S_3) = 8 f_2^4 f_3^4 f_4^4 (f_1^{10} f_6^2)^{-1}`. -/
theorem dissect_twelve_seven_schurOverpartitionSeries_three (R : Type*) [CommRing R] :
    dissect 12 7 (schurOverpartitionSeries 3 R) =
      8 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
        Ring.inverse (pentagonalSeries R ^ 10 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2)) := by
  change dissect (6 * 2) (6 * 1 + 1) _ = _
  rw [← dissect_dissect, dissect_six_one_schurOverpartitionSeries_three]
  have hu1 : IsUnit (pentagonalSeries R ^ 4) := (PowerSeries.isUnit_pentagonalSeries R).pow 4
  have hu6 : IsUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) := isUnit_expand_E_pow 6 2
  have hu12 : IsUnit (expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) :=
    isUnit_expand_E_pow 12 2
  have hu10 : IsUnit (pentagonalSeries R ^ 10) := (PowerSeries.isUnit_pentagonalSeries R).pow 10
  have hsplit : 2 * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
        Ring.inverse (pentagonalSeries R ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2)) =
      expand 2 (NeZero.ne 2) (2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2))) *
        Ring.inverse (pentagonalSeries R ^ 4) := by
    rw [map_mul, map_ofNat, map_mul, map_mul, map_pow, map_pow,
      map_ringInverse_of_isUnit _ hu6, map_pow]
    simp only [← pser_def, expand_pser 2 2, expand_pser 2 3, expand_pser 2 6, Nat.reduceMul]
    rw [show 2 * (pser R 4 ^ 2 * pser R 6 ^ 4 *
            Ring.inverse (pentagonalSeries R ^ 4 * pser R 12 ^ 2)) =
        (2 * pser R 4 ^ 2 * pser R 6 ^ 4) *
          Ring.inverse (pentagonalSeries R ^ 4 * pser R 12 ^ 2) by ring,
      show 2 * (pser R 4 ^ 2 * pser R 6 ^ 4 * Ring.inverse (pser R 12 ^ 2)) *
          Ring.inverse (pentagonalSeries R ^ 4) =
        ((2 * pser R 4 ^ 2 * pser R 6 ^ 4) * Ring.inverse (pser R 12 ^ 2)) *
          (1 * Ring.inverse (pentagonalSeries R ^ 4)) by ring]
    symm
    refine mul_inv_mul_mul_inv hu12 hu1 (hu1.mul hu12) ?_
    ring
  rw [hsplit, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    PowerSeries.dissect_two_one_inv_pentagonalSeries_pow_four, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [← pser_def]
  rw [show 2 * (pser R 2 ^ 2 * pser R 3 ^ 4 * Ring.inverse (pser R 6 ^ 2)) *
        (4 * (pser R 2 ^ 2 * pser R 4 ^ 4 * Ring.inverse (pentagonalSeries R ^ 10))) =
      ((8 * pser R 2 ^ 2 * pser R 3 ^ 4) * Ring.inverse (pser R 6 ^ 2)) *
        ((pser R 2 ^ 2 * pser R 4 ^ 4) * Ring.inverse (pentagonalSeries R ^ 10)) by ring,
    show 8 * (pser R 2 ^ 4 * pser R 3 ^ 4 * pser R 4 ^ 4 *
        Ring.inverse (pentagonalSeries R ^ 10 * pser R 6 ^ 2)) =
      (8 * pser R 2 ^ 4 * pser R 3 ^ 4 * pser R 4 ^ 4) *
        Ring.inverse (pentagonalSeries R ^ 10 * pser R 6 ^ 2) by ring]
  exact mul_inv_mul_mul_inv hu6 hu10 (hu10.mul hu6) (by ring)

/-- Lemma 1.1, Eq. (1.5):
`dissect 12 11 (S_3) = 16 f_2^3 f_3 f_4^4 f_6 f_1^{-9}`. -/
theorem dissect_twelve_eleven_schurOverpartitionSeries_three (R : Type*) [CommRing R] :
    dissect 12 11 (schurOverpartitionSeries 3 R) =
      16 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R ^ 9)) := by
  change dissect (6 * 2) (6 * 1 + 5) _ = _
  rw [← dissect_dissect, dissect_six_five_schurOverpartitionSeries_three]
  have hu1 : IsUnit (pentagonalSeries R) := PowerSeries.isUnit_pentagonalSeries R
  have hsplit : 4 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R ^ 4)) =
      expand 2 (NeZero.ne 2) (4 * (pentagonalSeries R *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R))) *
        Ring.inverse (pentagonalSeries R ^ 4) := by
    rw [map_mul, map_ofNat, map_mul, map_mul, map_mul]
    simp only [expand_pentagonal_eq_pser 2, ← pser_def, expand_pser 2 2, expand_pser 2 3,
      expand_pser 2 6, Nat.reduceMul]
    ring
  rw [hsplit, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    PowerSeries.dissect_two_one_inv_pentagonalSeries_pow_four, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [← pser_def]
  rw [show 4 * (pentagonalSeries R * pser R 2 * pser R 3 * pser R 6) *
        (4 * (pser R 2 ^ 2 * pser R 4 ^ 4 * Ring.inverse (pentagonalSeries R ^ 10))) =
      (16 * pentagonalSeries R * pser R 2 ^ 3 * pser R 3 * pser R 4 ^ 4 * pser R 6) *
        Ring.inverse (pentagonalSeries R ^ 10) by ring,
    show 16 * (pser R 2 ^ 3 * pser R 3 * pser R 4 ^ 4 * pser R 6 *
        Ring.inverse (pentagonalSeries R ^ 9)) =
      (16 * pser R 2 ^ 3 * pser R 3 * pser R 4 ^ 4 * pser R 6) *
        Ring.inverse (pentagonalSeries R ^ 9) by ring]
  exact mul_inv_eq_mul_inv (hu1.pow 10) (hu1.pow 9) (by ring)

/-- Integer coefficient identity for Eq. (1.4):
`\overline{S_3}(12n + 7) = 8 [q^n] f_2^4 f_3^4 f_4^4 (f_1^{10} f_6^2)^{-1}`. -/
theorem schurOverpartitionCount_three_twelve_mul_add_seven (n : ℕ) :
    (schurOverpartitionCount 3 (12 * n + 7) : ℤ) =
      8 * (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 4 *
        expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 4 *
        Ring.inverse (pentagonalSeries ℤ ^ 10 *
          expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 2)).coeff n := by
  have h := congrArg (PowerSeries.coeff n)
    (dissect_twelve_seven_schurOverpartitionSeries_three ℤ)
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries,
    show (8 : ℤ⟦X⟧) = C 8 by rfl, PowerSeries.coeff_C_mul] at h
  exact h

/-- Integer coefficient identity for Eq. (1.5):
`\overline{S_3}(12n + 11) = 16 [q^n] f_2^3 f_3 f_4^4 f_6 f_1^{-9}`. -/
theorem schurOverpartitionCount_three_twelve_mul_add_eleven (n : ℕ) :
    (schurOverpartitionCount 3 (12 * n + 11) : ℤ) =
      16 * (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) *
        expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
        Ring.inverse (pentagonalSeries ℤ ^ 9)).coeff n := by
  have h := congrArg (PowerSeries.coeff n)
    (dissect_twelve_eleven_schurOverpartitionSeries_three ℤ)
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries,
    show (16 : ℤ⟦X⟧) = C 16 by rfl, PowerSeries.coeff_C_mul] at h
  exact h

end NadjiAhmia

/-! ### Theorem 1.1 (Eq. (4.1)–Eq. (1.8)) and Literal Discrepancy Witness -/

section TheoremTm1

/-- `3`-dissection product identity Eq. (4.1) (Section 4, lines 574–579) for
`\overline{S_{3\ell}}` with `\ell` odd. -/
theorem schurOverpartitionSeries_three_mul_expand_eq {l : ℕ} (hl_odd : Odd l)
    (R : Type*) [CommRing R] :
    schurOverpartitionSeries (3 * l) R =
      (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3) +
        2 * (X * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 7)) +
        4 * (X ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6))) *
      (expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 36 (NeZero.ne 36) (pentagonalSeries R)) -
        2 * (X ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 36 (NeZero.ne 36) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 12 (NeZero.ne 12) (pentagonalSeries R) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R)))) *
      (expand (3 * l) (by have := hl_odd.pos; omega : 3 * l ≠ 0) (pentagonalSeries R) ^ 2 *
        expand (12 * l) (by have := hl_odd.pos; omega : 12 * l ≠ 0) (pentagonalSeries R) *
        Ring.inverse
          (expand (6 * l) (by have := hl_odd.pos; omega : 6 * l ≠ 0)
            (pentagonalSeries R) ^ 3)) := by
  have hl_pos : 0 < l := hl_odd.pos
  have h3l_odd : Odd (3 * l) := (by decide : Odd 3).mul hl_odd
  have hs := schurOverpartitionSeries_eq_euler_ringInverse (R := R) (t := 3 * l) h3l_odd
    (by omega)
  have h212 := expand_two_mul_inv_sq_dissect_three R
  have h122 := congrArg (expand 2 (NeZero.ne 2))
    (pentagonalSeries_sq_mul_inv_expand_two_dissect_three R)
  have hu2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) := isUnit_expand_E 2
  have hu18 : IsUnit (expand 18 (NeZero.ne 18) (pentagonalSeries R)) := isUnit_expand_E 18
  have hu69 : IsUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
      expand 9 (NeZero.ne 9) (pentagonalSeries R)) :=
    (isUnit_expand_E 6).mul (isUnit_expand_E 9)
  simp only [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.expand_X,
    map_ringInverse_of_isUnit _ hu2, map_ringInverse_of_isUnit _ hu18,
    map_ringInverse_of_isUnit _ hu69] at h122
  simp only [← pser_def, expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3,
    expand_pser 2 6, expand_pser 2 9, expand_pser 2 18, Nat.reduceMul] at h122
  have h4_3l : expand (4 * (3 * l)) (by omega) (pentagonalSeries R) =
      expand (12 * l) (by omega) (pentagonalSeries R) :=
    expand_congr_nat (by omega) (by omega) (by ring) _
  have h2_3l : expand (2 * (3 * l)) (by omega) (pentagonalSeries R) =
      expand (6 * l) (by omega) (pentagonalSeries R) :=
    expand_congr_nat (by omega) (by omega) (by ring) _
  rw [hs, h4_3l, h2_3l]
  simp only [← pser_def] at h212 ⊢
  rw [← h212, ← h122]
  have hu1 : IsUnit (pentagonalSeries R) := PowerSeries.isUnit_pentagonalSeries R
  have hu4 : IsUnit (pser R 4) := isUnit_pser 4
  have hu6l : IsUnit (expand (6 * l) (by omega) (pentagonalSeries R)) :=
    PowerSeries.isUnit_expand_pentagonalSeries R (by omega)
  have huD : IsUnit (pentagonalSeries R ^ 2 * pser R 4 *
      expand (6 * l) (by omega) (pentagonalSeries R) ^ 3) :=
    ((hu1.pow 2).mul hu4).mul (hu6l.pow 3)
  symm
  refine mul_inv_mul_three (hu1.pow 2) hu4 (hu6l.pow 3) huD ?_
  ring

private lemma schurOverpartitionSeries_three_mul_eq_three_dissect {l : ℕ} (hl_odd : Odd l)
    (R : Type*) [CommRing R] :
    schurOverpartitionSeries (3 * l) R =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
          expand l (by have := hl_odd.pos; omega : l ≠ 0) (pentagonalSeries R) ^ 2 *
          expand (4 * l) (by have := hl_odd.pos; omega : 4 * l ≠ 0) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 8 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) *
            expand (2 * l) (by have := hl_odd.pos; omega : 2 * l ≠ 0)
              (pentagonalSeries R) ^ 3) -
        4 * (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          expand l (by have := hl_odd.pos; omega : l ≠ 0) (pentagonalSeries R) ^ 2 *
          expand (4 * l) (by have := hl_odd.pos; omega : 4 * l ≠ 0) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 7 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand (2 * l) (by have := hl_odd.pos; omega : 2 * l ≠ 0)
              (pentagonalSeries R) ^ 3))) +
      X * expand 3 (NeZero.ne 3) (2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand l (by have := hl_odd.pos; omega : l ≠ 0) (pentagonalSeries R) ^ 2 *
          expand (4 * l) (by have := hl_odd.pos; omega : 4 * l ≠ 0) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 7 *
            expand (2 * l) (by have := hl_odd.pos; omega : 2 * l ≠ 0) (pentagonalSeries R) ^ 3 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R))) -
        8 * (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          expand l (by have := hl_odd.pos; omega : l ≠ 0) (pentagonalSeries R) ^ 2 *
          expand (4 * l) (by have := hl_odd.pos; omega : 4 * l ≠ 0) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 6 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand (2 * l) (by have := hl_odd.pos; omega : 2 * l ≠ 0)
              (pentagonalSeries R) ^ 3))) +
      X ^ 2 * expand 3 (NeZero.ne 3) (4 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
          expand l (by have := hl_odd.pos; omega : l ≠ 0) (pentagonalSeries R) ^ 2 *
          expand (4 * l) (by have := hl_odd.pos; omega : 4 * l ≠ 0) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 6 *
            expand (2 * l) (by have := hl_odd.pos; omega : 2 * l ≠ 0) (pentagonalSeries R) ^ 3 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R))) -
        2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          expand l (by have := hl_odd.pos; omega : l ≠ 0) (pentagonalSeries R) ^ 2 *
          expand (4 * l) (by have := hl_odd.pos; omega : 4 * l ≠ 0) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 8 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand (2 * l) (by have := hl_odd.pos; omega : 2 * l ≠ 0)
              (pentagonalSeries R) ^ 3))) := by
  have hl_pos : 0 < l := hl_odd.pos
  have htsp := schurOverpartitionSeries_three_mul_expand_eq hl_odd R
  simp only [← pser_def] at htsp ⊢
  let E1 := pentagonalSeries R
  let E2 := pser R 2; let E3 := pser R 3; let E4 := pser R 4
  let E6 := pser R 6; let E9 := pser R 9; let E12 := pser R 12
  let E18 := pser R 18; let E36 := pser R 36
  let El := expand l (by omega) E1
  let E2l := expand (2 * l) (by omega) E1
  let E3l := expand (3 * l) (by omega) E1
  let E4l := expand (4 * l) (by omega) E1
  let E6l := expand (6 * l) (by omega) E1
  let E12l := expand (12 * l) (by omega) E1
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries R
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu3 : IsUnit E3 := isUnit_pser 3
  have hu4 : IsUnit E4 := isUnit_pser 4; have hu6 : IsUnit E6 := isUnit_pser 6
  have hu12 : IsUnit E12 := isUnit_pser 12; have hu18 : IsUnit E18 := isUnit_pser 18
  have hu36 : IsUnit E36 := isUnit_pser 36
  have hu2l : IsUnit E2l := PowerSeries.isUnit_expand_pentagonalSeries R (by omega)
  have hu6l : IsUnit E6l := PowerSeries.isUnit_expand_pentagonalSeries R (by omega)
  let a₀' := E2 ^ 4 * E3 ^ 6 * Ring.inverse (E1 ^ 8 * E6 ^ 3)
  let a₁ := E2 ^ 3 * E3 ^ 3 * Ring.inverse (E1 ^ 7)
  let a₂ := E2 ^ 2 * E6 ^ 3 * Ring.inverse (E1 ^ 6)
  let b₀ := E6 ^ 2 * Ring.inverse E12
  let b₂ := E2 * E12 ^ 2 * Ring.inverse (E4 * E6)
  let t := El ^ 2 * E4l * Ring.inverse (E2l ^ 3)
  have he3_a0' : expand 3 (NeZero.ne 3) a₀' =
      E6 ^ 4 * E9 ^ 6 * Ring.inverse (E3 ^ 8 * E18 ^ 3) := by
    dsimp only [a₀', E1, E2, E3, E6, E9, E18]
    rw [map_mul, map_mul, map_pow, map_pow,
      map_ringInverse_of_isUnit _ ((hu1.pow 8).mul (hu6.pow 3)), map_mul, map_pow, map_pow,
      expand_pentagonal_eq_pser 3, expand_pser 3 2, expand_pser 3 3, expand_pser 3 6]
  have he3_a1 : expand 3 (NeZero.ne 3) a₁ = E6 ^ 3 * E9 ^ 3 * Ring.inverse (E3 ^ 7) := by
    dsimp only [a₁, E1, E2, E3, E6, E9]
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ (hu1.pow 7), map_pow,
      expand_pentagonal_eq_pser 3, expand_pser 3 2, expand_pser 3 3]
  have he3_a2 : expand 3 (NeZero.ne 3) a₂ = E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 6) := by
    dsimp only [a₂, E1, E2, E3, E6, E18]
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ (hu1.pow 6), map_pow,
      expand_pentagonal_eq_pser 3, expand_pser 3 2, expand_pser 3 6]
  have he3_b0 : expand 3 (NeZero.ne 3) b₀ = E18 ^ 2 * Ring.inverse E36 := by
    dsimp only [b₀, E6, E12, E18, E36]
    rw [map_mul, map_pow, map_ringInverse_of_isUnit _ hu12, expand_pser 3 6, expand_pser 3 12]
  have he3_b2 : expand 3 (NeZero.ne 3) b₂ = E6 * E36 ^ 2 * Ring.inverse (E12 * E18) := by
    dsimp only [b₂, E2, E4, E6, E12, E18, E36]
    rw [map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ (hu4.mul hu6), map_mul,
      expand_pser 3 2, expand_pser 3 12, expand_pser 3 4, expand_pser 3 6]
  have he3_t : expand 3 (NeZero.ne 3) t = E3l ^ 2 * E12l * Ring.inverse (E6l ^ 3) := by
    dsimp only [t, El, E2l, E4l, E3l, E6l, E12l, E1]
    rw [map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ (hu2l.pow 3), map_pow,
      expand_expand_congr (r := 3 * l) (NeZero.ne 3) (by omega) (by omega) (by ring),
      expand_expand_congr (r := 12 * l) (NeZero.ne 3) (by omega) (by omega) (by ring),
      expand_expand_congr (r := 6 * l) (NeZero.ne 3) (by omega) (by omega) (by ring)]
  have hX_a1 : X * E6 ^ 3 * E9 ^ 3 * Ring.inverse (E3 ^ 7) =
      X * expand 3 (NeZero.ne 3) a₁ := by
    rw [he3_a1]; ring
  have hX2_a2 : X ^ 2 * E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 6) =
      X ^ 2 * expand 3 (NeZero.ne 3) a₂ := by
    rw [he3_a2]; ring
  have hX2_b2 : X ^ 2 * E6 * E36 ^ 2 * Ring.inverse (E12 * E18) =
      X ^ 2 * expand 3 (NeZero.ne 3) b₂ := by
    rw [he3_b2]; ring
  have h0a : a₀' * b₀ * t = E2 ^ 4 * E3 ^ 6 * El ^ 2 * E4l *
      Ring.inverse (E1 ^ 8 * E6 * E12 * E2l ^ 3) :=
    mul_inv_mul_three ((hu1.pow 8).mul (hu6.pow 3)) hu12 (hu2l.pow 3)
      ((((hu1.pow 8).mul hu6).mul hu12).mul (hu2l.pow 3)) (by ring)
  have h0b : a₁ * b₂ * t = E2 ^ 4 * E3 ^ 3 * E12 ^ 2 * El ^ 2 * E4l *
      Ring.inverse (E1 ^ 7 * E4 * E6 * E2l ^ 3) :=
    mul_inv_mul_three (hu1.pow 7) (hu4.mul hu6) (hu2l.pow 3)
      ((((hu1.pow 7).mul hu4).mul hu6).mul (hu2l.pow 3)) (by ring)
  have h1a : a₁ * b₀ * t = E2 ^ 3 * E3 ^ 3 * E6 ^ 2 * El ^ 2 * E4l *
      Ring.inverse (E1 ^ 7 * E2l ^ 3 * E12) :=
    mul_inv_mul_three (hu1.pow 7) hu12 (hu2l.pow 3)
      (((hu1.pow 7).mul (hu2l.pow 3)).mul hu12) (by ring)
  have h1b : a₂ * b₂ * t = E2 ^ 3 * E6 ^ 2 * E12 ^ 2 * El ^ 2 * E4l *
      Ring.inverse (E1 ^ 6 * E4 * E2l ^ 3) :=
    mul_inv_mul_three (hu1.pow 6) (hu4.mul hu6) (hu2l.pow 3)
      (((hu1.pow 6).mul hu4).mul (hu2l.pow 3)) (by ring)
  have h2a : a₂ * b₀ * t = E2 ^ 2 * E6 ^ 5 * El ^ 2 * E4l *
      Ring.inverse (E1 ^ 6 * E2l ^ 3 * E12) :=
    mul_inv_mul_three (hu1.pow 6) hu12 (hu2l.pow 3)
      (((hu1.pow 6).mul (hu2l.pow 3)).mul hu12) (by ring)
  have h2b : a₀' * b₂ * t = E2 ^ 5 * E3 ^ 6 * E12 ^ 2 * El ^ 2 * E4l *
      Ring.inverse (E1 ^ 8 * E6 ^ 4 * E4 * E2l ^ 3) :=
    mul_inv_mul_three ((hu1.pow 8).mul (hu6.pow 3)) (hu4.mul hu6) (hu2l.pow 3)
      ((((hu1.pow 8).mul (hu6.pow 4)).mul hu4).mul (hu2l.pow 3)) (by ring)
  have h0b' : X * (a₁ * b₂ * t) = X * E2 ^ 4 * E3 ^ 3 * E12 ^ 2 * El ^ 2 * E4l *
      Ring.inverse (E1 ^ 7 * E4 * E6 * E2l ^ 3) := by
    rw [h0b]; ring
  have h1b' : X * (a₂ * b₂ * t) = X * E2 ^ 3 * E6 ^ 2 * E12 ^ 2 * El ^ 2 * E4l *
      Ring.inverse (E1 ^ 6 * E4 * E2l ^ 3) := by
    rw [h1b]; ring
  rw [htsp, ← he3_a0', hX_a1, hX2_a2, ← he3_b0, hX2_b2, ← he3_t]
  rw [show (expand 3 (NeZero.ne 3) a₀' + 2 * (X * expand 3 (NeZero.ne 3) a₁) +
          4 * (X ^ 2 * expand 3 (NeZero.ne 3) a₂)) *
        (expand 3 (NeZero.ne 3) b₀ - 2 * (X ^ 2 * expand 3 (NeZero.ne 3) b₂)) *
        expand 3 (NeZero.ne 3) t =
      expand 3 (NeZero.ne 3) (a₀' * b₀ * t - 4 * (X * (a₁ * b₂ * t))) +
        X * expand 3 (NeZero.ne 3) (2 * (a₁ * b₀ * t) - 8 * (X * (a₂ * b₂ * t))) +
        X ^ 2 * expand 3 (NeZero.ne 3) (4 * (a₂ * b₀ * t) - 2 * (a₀' * b₂ * t)) by
      simp only [map_sub, map_mul, map_ofNat, PowerSeries.expand_X]; ring]
  rw [h0a, h0b', h1a, h1b', h2a, h2b]

/-- Repaired Eq. (1.6) (Theorem 1.1, dropping the spurious `f_4` in the first numerator):
`dissect 3 0 (S_{3\ell}) = f_2^4 f_3^6 f_\ell^2 f_{4\ell} (f_1^8 f_6 f_{12} f_{2\ell}^3)^{-1}`
`- 4 X f_2^4 f_3^3 f_{12}^2 f_\ell^2 f_{4\ell} (f_1^7 f_4 f_6 f_{2\ell}^3)^{-1}`. -/
theorem dissect_three_zero_schurOverpartitionSeries_three_mul {l : ℕ} (hl_odd : Odd l)
    (R : Type*) [CommRing R] :
    dissect 3 0 (schurOverpartitionSeries (3 * l) R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
          expand l (by have := hl_odd.pos; omega : l ≠ 0) (pentagonalSeries R) ^ 2 *
          expand (4 * l) (by have := hl_odd.pos; omega : 4 * l ≠ 0) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 8 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) *
            expand (2 * l) (by have := hl_odd.pos; omega : 2 * l ≠ 0)
              (pentagonalSeries R) ^ 3) -
        4 * (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          expand l (by have := hl_odd.pos; omega : l ≠ 0) (pentagonalSeries R) ^ 2 *
          expand (4 * l) (by have := hl_odd.pos; omega : 4 * l ≠ 0) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 7 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand (2 * l) (by have := hl_odd.pos; omega : 2 * l ≠ 0)
              (pentagonalSeries R) ^ 3)) :=
  PowerSeries.dissect_three_zero_of_eq
    (schurOverpartitionSeries_three_mul_eq_three_dissect hl_odd R)

/-- Eq. (1.7) (Theorem 1.1):
`dissect 3 1 (S_{3\ell}) = 2 f_2^3 f_3^3 f_6^2 f_\ell^2 f_{4\ell} (f_1^7 f_{2\ell}^3 f_{12})^{-1}`
`- 8 X f_2^3 f_6^2 f_{12}^2 f_\ell^2 f_{4\ell} (f_1^6 f_4 f_{2\ell}^3)^{-1}`. -/
theorem dissect_three_one_schurOverpartitionSeries_three_mul {l : ℕ} (hl_odd : Odd l)
    (R : Type*) [CommRing R] :
    dissect 3 1 (schurOverpartitionSeries (3 * l) R) =
      2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand l (by have := hl_odd.pos; omega : l ≠ 0) (pentagonalSeries R) ^ 2 *
          expand (4 * l) (by have := hl_odd.pos; omega : 4 * l ≠ 0) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 7 *
            expand (2 * l) (by have := hl_odd.pos; omega : 2 * l ≠ 0) (pentagonalSeries R) ^ 3 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R))) -
        8 * (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          expand l (by have := hl_odd.pos; omega : l ≠ 0) (pentagonalSeries R) ^ 2 *
          expand (4 * l) (by have := hl_odd.pos; omega : 4 * l ≠ 0) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 6 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand (2 * l) (by have := hl_odd.pos; omega : 2 * l ≠ 0)
              (pentagonalSeries R) ^ 3)) :=
  PowerSeries.dissect_three_one_of_eq
    (schurOverpartitionSeries_three_mul_eq_three_dissect hl_odd R)

/-- Eq. (1.8) (Theorem 1.1):
`dissect 3 2 (S_{3\ell}) = 4 f_2^2 f_6^5 f_\ell^2 f_{4\ell} (f_1^6 f_{2\ell}^3 f_{12})^{-1}`
`- 2 f_2^5 f_3^6 f_{12}^2 f_\ell^2 f_{4\ell} (f_1^8 f_6^4 f_4 f_{2\ell}^3)^{-1}`. -/
theorem dissect_three_two_schurOverpartitionSeries_three_mul {l : ℕ} (hl_odd : Odd l)
    (R : Type*) [CommRing R] :
    dissect 3 2 (schurOverpartitionSeries (3 * l) R) =
      4 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
          expand l (by have := hl_odd.pos; omega : l ≠ 0) (pentagonalSeries R) ^ 2 *
          expand (4 * l) (by have := hl_odd.pos; omega : 4 * l ≠ 0) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 6 *
            expand (2 * l) (by have := hl_odd.pos; omega : 2 * l ≠ 0) (pentagonalSeries R) ^ 3 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R))) -
        2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          expand l (by have := hl_odd.pos; omega : l ≠ 0) (pentagonalSeries R) ^ 2 *
          expand (4 * l) (by have := hl_odd.pos; omega : 4 * l ≠ 0) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 8 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand (2 * l) (by have := hl_odd.pos; omega : 2 * l ≠ 0)
              (pentagonalSeries R) ^ 3)) :=
  PowerSeries.dissect_three_two_of_eq
    (schurOverpartitionSeries_three_mul_eq_three_dissect hl_odd R)

/-- Counterexample showing the literal Eq. (1.6) (source line 147, with an extra `f_4` in
the first numerator) fails at `\ell = 1`, `n = 4` (`\overline{S_3}(12) = 22 ≠ 21`, coefficient
difference `-1`). -/
theorem tm1_literal_false :
    ∃ l : ℕ, ∃ hl : Odd l, ∃ n : ℕ,
      (dissect 3 0 (schurOverpartitionSeries (3 * l) ℤ)).coeff n ≠
        (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) *
            expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 6 *
            expand l (by have := hl.pos; omega : l ≠ 0) (pentagonalSeries ℤ) ^ 2 *
            expand (4 * l) (by have := hl.pos; omega : 4 * l ≠ 0) (pentagonalSeries ℤ) *
            Ring.inverse (pentagonalSeries ℤ ^ 8 *
              expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
              expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) *
              expand (2 * l) (by have := hl.pos; omega : 2 * l ≠ 0)
                (pentagonalSeries ℤ) ^ 3) -
          4 * (X * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 4 *
            expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3 *
            expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 2 *
            expand l (by have := hl.pos; omega : l ≠ 0) (pentagonalSeries ℤ) ^ 2 *
            expand (4 * l) (by have := hl.pos; omega : 4 * l ≠ 0) (pentagonalSeries ℤ) *
            Ring.inverse (pentagonalSeries ℤ ^ 7 *
              expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) *
              expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
              expand (2 * l) (by have := hl.pos; omega : 2 * l ≠ 0)
                (pentagonalSeries ℤ) ^ 3))).coeff n := by
  refine ⟨1, ⟨0, rfl⟩, 4, ?_⟩
  have htrue := dissect_three_zero_schurOverpartitionSeries_three_mul (l := 1) ⟨0, rfl⟩ ℤ
  simp only [← pser_def] at htrue ⊢
  let E1 := pentagonalSeries ℤ
  let E1' := pser ℤ 1; let E2' := pser ℤ (2 * 1); let E4' := pser ℤ (4 * 1)
  let E2 := pser ℤ 2; let E3 := pser ℤ 3; let E4 := pser ℤ 4
  let E6 := pser ℤ 6; let E12 := pser ℤ 12
  let D1 := E1 ^ 8 * E6 * E12 * E2' ^ 3
  let T1 := E2 ^ 4 * E3 ^ 6 * E1' ^ 2 * E4' * Ring.inverse D1
  have huD1 : IsUnit D1 :=
    ((((PowerSeries.isUnit_pentagonalSeries ℤ).pow 8).mul (isUnit_pser 6)).mul
      (isUnit_pser 12)).mul ((isUnit_pser (2 * 1)).pow 3)
  have hD1_cc : PowerSeries.constantCoeff D1 = 1 := by
    dsimp only [D1, E1, E6, E12, E2']
    simp only [map_mul, map_pow, PowerSeries.constantCoeff_pentagonalSeries, constantCoeff_pser]
    norm_num
  have hT1_cc : PowerSeries.constantCoeff T1 = 1 := by
    dsimp only [T1, E2, E3, E1', E4']
    simp only [map_mul, map_pow, constantCoeff_pser, cc_inv_of_cc_one huD1 hD1_cc]
    norm_num
  have hX_T1 : (X : ℤ⟦X⟧) ∣ T1 - 1 := by
    rw [PowerSeries.X_dvd_iff, map_sub, map_one, hT1_cc, sub_self]
  have hE4_eq : E4 - 1 = expand 4 (NeZero.ne 4) (E1 - 1) := by
    dsimp only [E4, E1, pser_def]; rw [map_sub, map_one]
  have hX4_E4 : (X : ℤ⟦X⟧) ^ 4 ∣ E4 - 1 := by
    have hX1 : (X : ℤ⟦X⟧) ∣ E1 - 1 := by
      rw [PowerSeries.X_dvd_iff, map_sub, map_one, PowerSeries.constantCoeff_pentagonalSeries,
        sub_self]
    obtain ⟨q, hq⟩ := hX1
    exact ⟨expand 4 (NeZero.ne 4) q, by rw [hE4_eq, hq, map_mul, PowerSeries.expand_X]⟩
  have hE4_c4 : (E4 - 1).coeff 4 = -1 := by
    change (E4 - 1).coeff (4 * 1) = -1
    rw [hE4_eq, PowerSeries.coeff_expand_mul, map_sub, PowerSeries.coeff_one,
      ite_eq_right one_ne_zero, sub_zero]
    have h1 := PowerSeries.coeff_pentagonalSeries_pentagonal (R := ℤ) 1
    simpa [pentagonal_def] using h1
  obtain ⟨r, hr⟩ := hX_T1
  obtain ⟨s, hs⟩ := hX4_E4
  have hsub : (E2 ^ 4 * E4 * E3 ^ 6 * E1' ^ 2 * E4' * Ring.inverse D1 -
      4 * (X * E2 ^ 4 * E3 ^ 3 * E12 ^ 2 * E1' ^ 2 * E4' *
        Ring.inverse (E1 ^ 7 * E4 * E6 * E2' ^ 3))) -
      dissect 3 0 (schurOverpartitionSeries (3 * 1) ℤ) =
      X ^ 5 * (r * s) + (E4 - 1) := by
    rw [htrue]
    have hT1' : T1 = 1 + X * r := by linear_combination hr
    have hdiff : (E2 ^ 4 * E4 * E3 ^ 6 * E1' ^ 2 * E4' * Ring.inverse D1 -
        4 * (X * E2 ^ 4 * E3 ^ 3 * E12 ^ 2 * E1' ^ 2 * E4' *
          Ring.inverse (E1 ^ 7 * E4 * E6 * E2' ^ 3))) -
        (E2 ^ 4 * E3 ^ 6 * E1' ^ 2 * E4' * Ring.inverse D1 -
        4 * (X * E2 ^ 4 * E3 ^ 3 * E12 ^ 2 * E1' ^ 2 * E4' *
          Ring.inverse (E1 ^ 7 * E4 * E6 * E2' ^ 3))) =
        (E4 - 1) * T1 := by
      dsimp only [T1]; ring
    rw [hdiff, hT1', hs]; ring
  intro heq
  have h0 := congrArg (PowerSeries.coeff 4) hsub
  rw [map_sub, ← heq, sub_self, map_add, PowerSeries.coeff_X_pow_mul',
    ite_eq_right (by decide : ¬ 5 ≤ 4), zero_add, hE4_c4] at h0
  norm_num at h0

end TheoremTm1

end Papers.arxiv_2508_16346
