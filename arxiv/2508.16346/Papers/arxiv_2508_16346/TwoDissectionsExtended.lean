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

public import Papers.arxiv_2508_16346.TwoDissectionsBasic

import Mathlib.Tactic

/-!
# Extended 2-Dissection Identities

Formalization of the extended $2$-dissection identities (Eq. (2.8), Eq. (2.12),
Eq. (2.11), Eq. (2.13), and repaired Eq. (2.15)) together with the
counterexample `inv_sq_mul_expand_three_sq_literal_false` showing the literal Eq. (2.15)
third numerator `f_{16}^4` fails at $q^{20}$, from Section 2 of K. C. Ajeyakashi, H. S. Sumanth
Bharadwaj, and S. Chandankumar, *Extending Recent Congruence Results on $t$-Schur Overpartitions*
(`arXiv:2508.16346v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_16346.expand_nine_pentagonalSeries_mul_inv_dissect_two` (Eq. (2.8)).
- `Papers.arxiv_2508_16346.expand_three_pentagonalSeries_sq_mul_inv_sq_dissect_two`
  (Eq. (2.12)).
- `Papers.arxiv_2508_16346.expand_three_pentagonalSeries_mul_inv_dissect_two` (Eq. (2.11)).
- `Papers.arxiv_2508_16346.expand_three_pentagonalSeries_pow_four_mul_inv_dissect_two`
  (Eq. (2.13)).
- `Papers.arxiv_2508_16346.ringInverse_sq_mul_expand_three_sq_dissect_two`
  (repaired Eq. (2.15)),
  `Papers.arxiv_2508_16346.inv_sq_mul_expand_three_sq_literal_false`.

## Source correspondence

- `t-_Schur_Overpartions.tex`, Section 2 (`Preliminaries`,
  lines 205–209 and 237–256): Eq. (2.8), Eq. (2.11), Eq. (2.12),
  Eq. (2.13), and Eq. (2.15).

## Formalization Notes

- Eq. (2.15) (line 255) prints $f_{16}^4$ instead of $f_{16}^2$ in the third numerator
  (`inv_sq_mul_expand_three_sq_literal_false` shows mismatch at $q^{20}$: cleared-denominator
  $-551 \ne -559$, corresponding to uncleared $67948 \ne 67940$). Repaired in
  `ringInverse_sq_mul_expand_three_sq_dissect_two`.
-/

public section

open QAnalogue
open PowerSeries (X C expand rescale pentagonalSeries ramanujanPsi)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2508_16346

/-! ### Private Algebraic Helpers -/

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

private lemma rescale_neg_one_pser_even {R : Type*} [CommRing R] (k : ℕ) [NeZero k]
    (hk : Even k) : rescale (-1 : R) (pser R k) = pser R k := by
  rw [pser_def, rescale_neg_one_expand_even (NeZero.ne k) hk]

private lemma constantCoeff_pser {R : Type*} [CommRing R] (k : ℕ) [NeZero k] :
    PowerSeries.constantCoeff (pser R k) = 1 := by
  rw [pser_def, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]

private lemma expand_E_mul_expand_psi (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    pser R k * expand k (NeZero.ne k) (ramanujanPsi R) = pser R (2 * k) ^ 2 := by
  have h := congrArg (expand k (NeZero.ne k))
    (PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := R))
  rw [map_mul, map_pow, expand_mul_comm' (NeZero.ne k) (NeZero.ne 2)] at h
  simpa only [← pser_def] using h

private lemma rescale_neg_one_expand_three_mul (R : Type*) [CommRing R] :
    rescale (-1 : R) (pser R 3) * pser R 3 * pser R 12 = pser R 6 ^ 3 := by
  simpa only [← pser_def] using
    rescale_neg_one_expand_odd_mul (R := R) (show Odd 3 by decide) (NeZero.ne 3)

private lemma lift_int_eq_ext {R : Type*} [CommRing R] {f g : ℤ⟦X⟧} (h : f = g) :
    PowerSeries.map (Int.castRingHom R) f = PowerSeries.map (Int.castRingHom R) g :=
  congrArg _ h

private lemma map_pentagonal_hom_ext {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (pentagonalSeries R) = pentagonalSeries S :=
  map_pentagonalSeries_hom φ

private lemma cc_inv_of_cc_one {R : Type*} [CommRing R] {u : R⟦X⟧} (hu : IsUnit u)
    (hcu : PowerSeries.constantCoeff u = 1) : PowerSeries.constantCoeff (Ring.inverse u) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one, hcu, one_mul] at h; exact h

/-! ### Extended `2`-Dissections (Eq. (2.8) through Eq. (2.15)) -/

section ExtendedTwoDissections

/-- `2`-dissection Eq. (2.8) for `f_9 / f_1`:
`f_9 f_1^{-1} = f_{12}^3 f_{18} (f_2^2 f_6 f_{36})^{-1}`
`+ X f_4^2 f_6 f_{36} (f_2^3 f_{12})^{-1}`. -/
theorem expand_nine_pentagonalSeries_mul_inv_dissect_two (R : Type*) [CommRing R] :
    expand 9 (NeZero.ne 9) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R) =
      expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 36 (NeZero.ne 36) (pentagonalSeries R)) +
        X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 36 (NeZero.ne 36) (pentagonalSeries R) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R)) := by
  let E1 := pentagonalSeries R
  let E2 := pser R 2; let E3 := pser R 3; let E4 := pser R 4
  let E6 := pser R 6; let E9 := pser R 9; let E12 := pser R 12
  let E18 := pser R 18; let E36 := pser R 36
  have h33_3 := congrArg (expand 3 (NeZero.ne 3))
    (expand_three_pentagonalSeries_cube_mul_inv_dissect_two R)
  simp only [← pser_def, map_add, map_mul, map_pow, PowerSeries.expand_X] at h33_3
  rw [map_ringInverse_of_isUnit _ (PowerSeries.isUnit_pentagonalSeries R),
    map_ringInverse_of_isUnit _ (((isUnit_pser 2).pow 2).mul (isUnit_pser 12)),
    map_ringInverse_of_isUnit _ (isUnit_pser 4)] at h33_3
  simp only [map_mul, map_pow, expand_pentagonal_eq_pser 3, expand_pser 3 3, expand_pser 3 4,
    expand_pser 3 6, expand_pser 3 2, expand_pser 3 12] at h33_3
  have hpsi1 := ramanujanPsi_dissect_three_eq R
  have hpsi2 := congrArg (expand 2 (NeZero.ne 2)) hpsi1
  simp only [← pser_def] at hpsi1
  simp only [← pser_def, map_add, map_mul, map_pow, PowerSeries.expand_X] at hpsi2
  rw [map_ringInverse_of_isUnit _ ((isUnit_pser 3).mul (isUnit_pser 18)),
    map_ringInverse_of_isUnit _ (isUnit_pser 9)] at hpsi2
  simp only [map_mul, expand_pser 2 6, expand_pser 2 9, expand_pser 2 3,
    expand_pser 2 18] at hpsi2
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries R
  have hu2 : IsUnit (E2 ^ 2 * E6 * E36) := (((isUnit_pser 2).pow 2).mul (isUnit_pser 6)).mul
    (isUnit_pser 36)
  have hu3 : IsUnit (E2 ^ 3 * E12) := ((isUnit_pser 2).pow 3).mul (isUnit_pser 12)
  have hu3' : IsUnit E3 := isUnit_pser 3; have hu6' : IsUnit E6 := isUnit_pser 6
  have hu9' : IsUnit E9 := isUnit_pser 9; have hu12' : IsUnit E12 := isUnit_pser 12
  have hu18' : IsUnit E18 := isUnit_pser 18
  have hpsi1_c : E3 * E9 * E18 * ramanujanPsi R = E6 * E9 ^ 3 + X * E3 * E18 ^ 3 := by
    calc E3 * E9 * E18 * ramanujanPsi R
        = (E6 * E9 ^ 2 * (E3 * E18 * Ring.inverse (E3 * E18))) * E9 +
            X * E3 * E18 ^ 3 * (E9 * Ring.inverse E9) := by rw [hpsi1]; ring
      _ = E6 * E9 ^ 3 + X * E3 * E18 ^ 3 := by
          rw [Ring.mul_inverse_cancel _ (hu3'.mul hu18'), Ring.mul_inverse_cancel _ hu9']; ring
  have hpsi2_c : E6 * E18 * E36 * expand 2 (NeZero.ne 2) (ramanujanPsi R) =
      E12 * E18 ^ 3 + X ^ 2 * E6 * E36 ^ 3 := by
    calc E6 * E18 * E36 * expand 2 (NeZero.ne 2) (ramanujanPsi R)
        = (E12 * E18 ^ 2 * (E6 * E36 * Ring.inverse (E6 * E36))) * E18 +
            X ^ 2 * E6 * E36 ^ 3 * (E18 * Ring.inverse E18) := by rw [hpsi2]; ring
      _ = E12 * E18 ^ 3 + X ^ 2 * E6 * E36 ^ 3 := by
          rw [Ring.mul_inverse_cancel _ (hu6'.mul (isUnit_pser 36)),
            Ring.mul_inverse_cancel _ hu18']; ring
  have h33_c : E6 ^ 2 * E12 * E36 * E9 ^ 3 =
      E3 * E12 ^ 4 * E18 ^ 2 + X ^ 3 * E3 * E6 ^ 2 * E36 ^ 4 := by
    calc E6 ^ 2 * E12 * E36 * E9 ^ 3
        = (E9 ^ 3 * (Ring.inverse E3 * E3)) * (E6 ^ 2 * E12 * E36) := by
            rw [Ring.inverse_mul_cancel _ hu3']; ring
      _ = (E9 ^ 3 * Ring.inverse E3) * (E3 * E6 ^ 2 * E12 * E36) := by ring
      _ = E3 * E12 ^ 4 * E18 ^ 2 * ((E6 ^ 2 * E36) * Ring.inverse (E6 ^ 2 * E36)) +
            X ^ 3 * E3 * E6 ^ 2 * E36 ^ 4 * (E12 * Ring.inverse E12) := by rw [h33_3]; ring
      _ = E3 * E12 ^ 4 * E18 ^ 2 + X ^ 3 * E3 * E6 ^ 2 * E36 ^ 4 := by
          rw [Ring.mul_inverse_cancel _ ((hu6'.pow 2).mul (isUnit_pser 36)),
            Ring.mul_inverse_cancel _ hu12', mul_one, mul_one]
  have heul1 : E1 * ramanujanPsi R = E2 ^ 2 := by
    simpa only [← pser_def] using PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := R)
  have heul2 : E2 * expand 2 (NeZero.ne 2) (ramanujanPsi R) = E4 ^ 2 := expand_E_mul_expand_psi R 2
  have hstep1 : E3 * E18 * (E2 ^ 2 * E6 * E9 * E12 * E36) =
      E3 * E18 * (E1 * (E12 ^ 4 * E18 +
        X * E6 ^ 2 * E36 ^ 2 * expand 2 (NeZero.ne 2) (ramanujanPsi R))) := by
    calc E3 * E18 * (E2 ^ 2 * E6 * E9 * E12 * E36)
        = (E1 * ramanujanPsi R) * E3 * E6 * E9 * E12 * E18 * E36 := by rw [heul1]; ring
      _ = E1 * (E6 * E12 * E36 * (E3 * E9 * E18 * ramanujanPsi R)) := by ring
      _ = E1 * (E6 ^ 2 * E12 * E36 * E9 ^ 3 + X * E3 * E6 * E12 * E18 ^ 3 * E36) := by
          rw [hpsi1_c]; ring
      _ = E1 * E3 * (E12 ^ 4 * E18 ^ 2 +
            X * E6 * E36 * (E12 * E18 ^ 3 + X ^ 2 * E6 * E36 ^ 3)) := by rw [h33_c]; ring
      _ = E1 * E3 * (E12 ^ 4 * E18 ^ 2 +
            X * E6 * E36 * (E6 * E18 * E36 * expand 2 (NeZero.ne 2) (ramanujanPsi R))) := by
          rw [hpsi2_c]
      _ = _ := by ring
  have hmain : E2 ^ 3 * E6 * E9 * E12 * E36 =
      E1 * (E2 * E12 ^ 4 * E18 + X * E4 ^ 2 * E6 ^ 2 * E36 ^ 2) := by
    have h18 : E2 ^ 2 * E6 * E9 * E12 * E36 =
        E1 * (E12 ^ 4 * E18 + X * E6 ^ 2 * E36 ^ 2 * expand 2 (NeZero.ne 2) (ramanujanPsi R)) :=
      (hu3'.mul hu18').mul_left_cancel hstep1
    calc E2 ^ 3 * E6 * E9 * E12 * E36
        = E2 * (E2 ^ 2 * E6 * E9 * E12 * E36) := by ring
      _ = E1 * (E2 * E12 ^ 4 * E18 +
            X * E6 ^ 2 * E36 ^ 2 * (E2 * expand 2 (NeZero.ne 2) (ramanujanPsi R))) := by
          rw [h18]; ring
      _ = _ := by rw [heul2]; ring
  simp only [← pser_def]
  refine mul_ringInverse_eq_add_ringInverse hu1 hu2 hu3 ?_
  calc E9 * ((E2 ^ 2 * E6 * E36) * (E2 ^ 3 * E12))
      = (E2 ^ 3 * E6 * E9 * E12 * E36) * E2 ^ 2 := by ring
    _ = E1 * (E2 * E12 ^ 4 * E18 + X * E4 ^ 2 * E6 ^ 2 * E36 ^ 2) * E2 ^ 2 := by rw [hmain]
    _ = _ := by ring

/-- `2`-dissection Eq. (2.12) for `f_3^2 / f_1^2`:
`f_3^2 f_1^{-2} = f_4^4 f_6 f_{12}^2 (f_2^5 f_8 f_{24})^{-1}`
`+ 2 X f_4 f_6^2 f_8 f_{24} (f_2^4 f_{12})^{-1}`. -/
theorem expand_three_pentagonalSeries_sq_mul_inv_sq_dissect_two (R : Type*) [CommRing R] :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 * Ring.inverse (pentagonalSeries R ^ 2) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) *
            expand 24 (NeZero.ne 24) (pentagonalSeries R)) +
        2 * (X * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R))) := by
  suffices hz :
      expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 2 * Ring.inverse (pentagonalSeries ℤ ^ 2) =
        expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
            expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 2 *
            Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 5 *
              expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) *
              expand 24 (NeZero.ne 24) (pentagonalSeries ℤ)) +
          2 * (X * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) *
            expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) *
            expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) *
            Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 4 *
              expand 12 (NeZero.ne 12) (pentagonalSeries ℤ))) by
    have hu1 : IsUnit (pentagonalSeries ℤ ^ 2) := (PowerSeries.isUnit_pentagonalSeries ℤ).pow 2
    have huA : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 5 *
        expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) *
        expand 24 (NeZero.ne 24) (pentagonalSeries ℤ)) :=
      ((isUnit_expand_E_pow 2 5).mul (isUnit_expand_E 8)).mul (isUnit_expand_E 24)
    have huB : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 4 *
        expand 12 (NeZero.ne 12) (pentagonalSeries ℤ)) :=
      (isUnit_expand_E_pow 2 4).mul (isUnit_expand_E 12)
    have hm := lift_int_eq_ext (R := R) hz
    simpa only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_expand, PowerSeries.map_X,
      map_pentagonal_hom_ext, map_ringInverse_of_isUnit _ hu1, map_ringInverse_of_isUnit _ huA,
      map_ringInverse_of_isUnit _ huB] using hm
  let E1 := pentagonalSeries ℤ
  let E2 := pser ℤ 2; let E3 := pser ℤ 3; let E4 := pser ℤ 4
  let E6 := pser ℤ 6; let E8 := pser ℤ 8; let E12 := pser ℤ 12; let E24 := pser ℤ 24
  let N1 := rescale (-1 : ℤ) E1; let N3 := rescale (-1 : ℤ) E3
  let F : ℤ⟦X⟧ := E3 ^ 2 * Ring.inverse (E1 ^ 2)
  let A_t : ℤ⟦X⟧ := E4 ^ 4 * E6 * E12 ^ 2 * Ring.inverse (E2 ^ 5 * E8 * E24)
  let B_t : ℤ⟦X⟧ := E4 * E6 ^ 2 * E8 * E24 * Ring.inverse (E2 ^ 4 * E12)
  let F0 : ℤ⟦X⟧ := PowerSeries.dissect 2 0 F
  let F1 : ℤ⟦X⟧ := PowerSeries.dissect 2 1 F
  let A_d : ℤ⟦X⟧ := E2 ^ 4 * E3 * E6 ^ 2 * Ring.inverse (E1 ^ 5 * E4 * E12)
  let B_d : ℤ⟦X⟧ := E2 * E3 ^ 2 * E4 * E12 * Ring.inverse (E1 ^ 4 * E6)
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries ℤ
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu3 : IsUnit E3 := isUnit_pser 3
  have hu4 : IsUnit E4 := isUnit_pser 4; have hu6 : IsUnit E6 := isUnit_pser 6
  have hu8 : IsUnit E8 := isUnit_pser 8; have hu12 : IsUnit E12 := isUnit_pser 12
  have hu24 : IsUnit E24 := isUnit_pser 24
  have huA_d : IsUnit (E1 ^ 5 * E4 * E12) := ((hu1.pow 5).mul hu4).mul hu12
  have huB_d : IsUnit (E1 ^ 4 * E6) := (hu1.pow 4).mul hu6
  have hA_exp : expand 2 (NeZero.ne 2) A_d = A_t := by
    dsimp only [A_d, A_t]
    simp only [map_mul, map_pow]
    rw [map_ringInverse_of_isUnit _ huA_d]
    dsimp only [E1, E2, E3, E4, E6, E8, E12, E24]
    simp only [map_mul, map_pow, expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3,
      expand_pser 2 4, expand_pser 2 6, expand_pser 2 12]
  have hB_exp : expand 2 (NeZero.ne 2) B_d = B_t := by
    dsimp only [B_d, B_t]
    simp only [map_mul, map_pow]
    rw [map_ringInverse_of_isUnit _ huB_d]
    dsimp only [E1, E2, E3, E4, E6, E8, E12, E24]
    simp only [map_mul, map_pow, expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3,
      expand_pser 2 4, expand_pser 2 6, expand_pser 2 12]
  have hF_split : F = expand 2 (NeZero.ne 2) F0 + X * expand 2 (NeZero.ne 2) F1 :=
    PowerSeries.eq_expand_two_dissect_add F
  have hF_prod : F = (E3 ^ 3 * Ring.inverse E1) * Ring.inverse (E1 * E3) := by
    refine (hu1.pow 2).mul_right_cancel ?_
    calc F * E1 ^ 2 = E3 ^ 2 * (Ring.inverse (E1 ^ 2) * E1 ^ 2) := by dsimp [F]; ring
      _ = E3 ^ 2 := by rw [Ring.inverse_mul_cancel _ (hu1.pow 2), mul_one]
      _ = E3 ^ 2 * (E1 * Ring.inverse E1) * ((E1 * E3) * Ring.inverse (E1 * E3)) := by
            rw [Ring.mul_inverse_cancel _ hu1, Ring.mul_inverse_cancel _ (hu1.mul hu3),
              mul_one, mul_one]
      _ = (E3 ^ 3 * Ring.inverse E1) * Ring.inverse (E1 * E3) * E1 ^ 2 *
            (E3 * Ring.inverse E3) := by
            rw [Ring.mul_inverse_cancel _ hu3, mul_one]; ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ hu3, mul_one]
  have h33 := expand_three_pentagonalSeries_cube_mul_inv_dissect_two ℤ
  have h13 := ringInverse_pentagonalSeries_mul_expand_three_dissect_two ℤ
  simp only [← pser_def] at h33 h13
  let U0 := E4 ^ 3 * E6 ^ 2 * Ring.inverse (E2 ^ 2 * E12)
  let U1 := E12 ^ 3 * Ring.inverse E4
  let V0 := E8 ^ 2 * E12 ^ 5 * Ring.inverse (E2 ^ 2 * E4 * E6 ^ 4 * E24 ^ 2)
  let V1 := E4 ^ 5 * E24 ^ 2 * Ring.inverse (E2 ^ 4 * E6 ^ 2 * E8 ^ 2 * E12)
  let u0 := E2 ^ 3 * E3 ^ 2 * Ring.inverse (E1 ^ 2 * E6)
  let u1 := E6 ^ 3 * Ring.inverse E2
  let v0 := E4 ^ 2 * E6 ^ 5 * Ring.inverse (E1 ^ 2 * E2 * E3 ^ 4 * E12 ^ 2)
  let v1 := E2 ^ 5 * E12 ^ 2 * Ring.inverse (E1 ^ 4 * E3 ^ 2 * E4 ^ 2 * E6)
  have hu0 : IsUnit (E1 ^ 2 * E6) := (hu1.pow 2).mul hu6
  have hv0 : IsUnit (E1 ^ 2 * E2 * E3 ^ 4 * E12 ^ 2) :=
    (((hu1.pow 2).mul hu2).mul (hu3.pow 4)).mul (hu12.pow 2)
  have hv1 : IsUnit (E1 ^ 4 * E3 ^ 2 * E4 ^ 2 * E6) :=
    (((hu1.pow 4).mul (hu3.pow 2)).mul (hu4.pow 2)).mul hu6
  have hU0 : U0 = expand 2 (NeZero.ne 2) u0 := by
    dsimp only [U0, u0, E1, E2, E3, E4, E6, E12]
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ hu0, map_mul, map_pow,
      expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3, expand_pser 2 6]
  have hU1 : U1 = expand 2 (NeZero.ne 2) u1 := by
    dsimp only [U1, u1, E2, E4, E6, E12]
    rw [map_mul, map_pow, map_ringInverse_of_isUnit _ hu2, expand_pser 2 2, expand_pser 2 6]
  have hV0 : V0 = expand 2 (NeZero.ne 2) v0 := by
    dsimp only [V0, v0, E1, E2, E3, E4, E6, E8, E12, E24]
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ hv0, map_mul, map_mul,
      map_mul, map_pow, map_pow, map_pow, expand_pentagonal_eq_pser 2, expand_pser 2 2,
      expand_pser 2 3, expand_pser 2 4, expand_pser 2 6, expand_pser 2 12]
  have hV1 : V1 = expand 2 (NeZero.ne 2) v1 := by
    dsimp only [V1, v1, E1, E2, E3, E4, E6, E8, E12, E24]
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ hv1, map_mul, map_mul,
      map_mul, map_pow, map_pow, map_pow, expand_pentagonal_eq_pser 2, expand_pser 2 2,
      expand_pser 2 3, expand_pser 2 4, expand_pser 2 6, expand_pser 2 12]
  have hprod_2 : F = expand 2 (NeZero.ne 2) (u0 * v0 + X * u1 * v1) +
      X * expand 2 (NeZero.ne 2) (u0 * v1 + u1 * v0) := by
    rw [hF_prod, h33, h13]
    have hU : (E4 ^ 3 * E6 ^ 2 * Ring.inverse (E2 ^ 2 * E12) +
          X * E12 ^ 3 * Ring.inverse E4) *
        (E8 ^ 2 * E12 ^ 5 * Ring.inverse (E2 ^ 2 * E4 * E6 ^ 4 * E24 ^ 2) +
          X * E4 ^ 5 * E24 ^ 2 * Ring.inverse (E2 ^ 4 * E6 ^ 2 * E8 ^ 2 * E12)) =
        (U0 + X * U1) * (V0 + X * V1) := by
      dsimp only [U0, U1, V0, V1]; simp only [mul_assoc]
    have hU' : (U0 + X * U1) * (V0 + X * V1) =
        expand 2 (NeZero.ne 2) (u0 * v0 + X * u1 * v1) +
          X * expand 2 (NeZero.ne 2) (u0 * v1 + u1 * v0) := by
      rw [hU0, hU1, hV0, hV1, map_add, map_add, map_mul (expand 2 (NeZero.ne 2)) u0 v0,
        map_mul (expand 2 (NeZero.ne 2)) (X * u1) v1, map_mul (expand 2 (NeZero.ne 2)) X u1,
        map_mul (expand 2 (NeZero.ne 2)) u0 v1, map_mul (expand 2 (NeZero.ne 2)) u1 v0,
        PowerSeries.expand_X]
      ring
    exact hU.trans hU'
  have hF0_eq : F0 = A_d := by
    have hF0_u : F0 = u0 * v0 + X * u1 * v1 := PowerSeries.dissect_two_zero_of_eq hprod_2
    have h33_clr : E3 ^ 3 * (E2 ^ 2 * E12 * E4) =
        E1 * (E4 ^ 3 * E6 ^ 2 * E4 + X * E12 ^ 3 * E2 ^ 2 * E12) := by
      calc E3 ^ 3 * (E2 ^ 2 * E12 * E4)
          = (E3 ^ 3 * Ring.inverse E1) * E1 * (E2 ^ 2 * E12 * E4) := by
              rw [mul_assoc _ (Ring.inverse E1) E1, Ring.inverse_mul_cancel _ hu1, mul_one]
        _ = E1 * (E4 ^ 3 * E6 ^ 2 * (Ring.inverse (E2 ^ 2 * E12) * (E2 ^ 2 * E12)) * E4 +
              X * E12 ^ 3 * (Ring.inverse E4 * E4) * (E2 ^ 2 * E12)) := by
              rw [h33]; ring
        _ = _ := by
              rw [Ring.inverse_mul_cancel _ ((hu2.pow 2).mul hu12),
                Ring.inverse_mul_cancel _ hu4, mul_one, mul_one]; ring
    rw [hF0_u]
    have hinv_u0 : Ring.inverse (E1 ^ 2 * E6) * (E1 ^ 2 * E6) = 1 := Ring.inverse_mul_cancel _ hu0
    have hinv_u1 : Ring.inverse E2 * E2 = 1 := Ring.inverse_mul_cancel _ hu2
    have hinv_v0 : Ring.inverse (E1 ^ 2 * E2 * E3 ^ 4 * E12 ^ 2) *
        (E1 ^ 2 * E2 * E3 ^ 4 * E12 ^ 2) = 1 := Ring.inverse_mul_cancel _ hv0
    have hinv_v1 : Ring.inverse (E1 ^ 4 * E3 ^ 2 * E4 ^ 2 * E6) *
        (E1 ^ 4 * E3 ^ 2 * E4 ^ 2 * E6) = 1 := Ring.inverse_mul_cancel _ hv1
    have hinv_Ad : Ring.inverse (E1 ^ 5 * E4 * E12) * (E1 ^ 5 * E4 * E12) = 1 :=
      Ring.inverse_mul_cancel _ huA_d
    have hu_den : IsUnit (E1 ^ 5 * E2 * E3 ^ 4 * E4 ^ 2 * E6 * E12 ^ 2) :=
      (((((hu1.pow 5).mul hu2).mul (hu3.pow 4)).mul (hu4.pow 2)).mul hu6).mul (hu12.pow 2)
    refine hu_den.mul_right_cancel ?_
    calc (u0 * v0 + X * u1 * v1) * (E1 ^ 5 * E2 * E3 ^ 4 * E4 ^ 2 * E6 * E12 ^ 2)
        = (E1 * E2 ^ 3 * E3 ^ 2 * E4 ^ 4 * E6 ^ 5) *
            ((Ring.inverse (E1 ^ 2 * E6) * (E1 ^ 2 * E6)) *
              (Ring.inverse (E1 ^ 2 * E2 * E3 ^ 4 * E12 ^ 2) *
                (E1 ^ 2 * E2 * E3 ^ 4 * E12 ^ 2))) +
          (X * E1 * E2 ^ 5 * E3 ^ 2 * E6 ^ 3 * E12 ^ 4) *
            ((Ring.inverse E2 * E2) *
              (Ring.inverse (E1 ^ 4 * E3 ^ 2 * E4 ^ 2 * E6) *
                (E1 ^ 4 * E3 ^ 2 * E4 ^ 2 * E6))) := by
            dsimp only [u0, u1, v0, v1]; ring
      _ = E2 ^ 3 * E3 ^ 2 * E6 ^ 3 * (E1 * (E4 ^ 3 * E6 ^ 2 * E4 +
            X * E12 ^ 3 * E2 ^ 2 * E12)) := by
            rw [hinv_u0, hinv_v0, hinv_u1, hinv_v1]; ring
      _ = E2 ^ 3 * E3 ^ 2 * E6 ^ 3 * (E3 ^ 3 * (E2 ^ 2 * E12 * E4)) := by rw [← h33_clr]
      _ = (E2 ^ 4 * E3 * E6 ^ 2) * (E2 * E3 ^ 4 * E4 * E6 * E12) * 1 := by ring
      _ = A_d * (E1 ^ 5 * E2 * E3 ^ 4 * E4 ^ 2 * E6 * E12 ^ 2) := by
            rw [← hinv_Ad]; dsimp only [A_d]; ring
  have hF1_eq : F1 = 2 * B_d := by
    have hF1_u : F1 = u0 * v1 + u1 * v0 := PowerSeries.dissect_two_one_of_eq hprod_2
    have hFN : F * rescale (-1 : ℤ) F =
        expand 2 (NeZero.ne 2) (E2 ^ 2 * E3 ^ 6 * Ring.inverse (E1 ^ 6 * E6 ^ 2)) := by
      have hu1N : IsUnit (E1 ^ 2 * N1 ^ 2) := (hu1.pow 2).mul ((hu1.map _).pow 2)
      have hu212 : IsUnit (E2 ^ 6 * E12 ^ 2) := (hu2.pow 6).mul (hu12.pow 2)
      have h1alt : N1 * E1 * E4 = E2 ^ 3 := by
        simpa only [← pser_def] using rescale_neg_one_pentagonalSeries_mul ℤ
      have h3alt : N3 * E3 * E12 = E6 ^ 3 := rescale_neg_one_expand_three_mul ℤ
      have hFN_base : F * rescale (-1 : ℤ) F =
          E4 ^ 2 * E6 ^ 6 * Ring.inverse (E2 ^ 6 * E12 ^ 2) := by
        refine (hu1N.mul hu212).mul_right_cancel ?_
        have hF_neg : rescale (-1 : ℤ) F = N3 ^ 2 * Ring.inverse (N1 ^ 2) := by
          dsimp only [F]; rw [map_mul, map_pow, map_ringInverse_of_isUnit _ (hu1.pow 2), map_pow]
        calc F * rescale (-1 : ℤ) F * (E1 ^ 2 * N1 ^ 2 * (E2 ^ 6 * E12 ^ 2))
            = (E3 ^ 2 * (Ring.inverse (E1 ^ 2) * E1 ^ 2)) *
                (N3 ^ 2 * (Ring.inverse (N1 ^ 2) * N1 ^ 2)) * (E2 ^ 6 * E12 ^ 2) := by
                rw [hF_neg]; dsimp only [F]; ring
          _ = (N3 * E3 * E12) ^ 2 * (E2 ^ 3) ^ 2 := by
                rw [Ring.inverse_mul_cancel _ (hu1.pow 2),
                  Ring.inverse_mul_cancel _ ((hu1.map _).pow 2)]; ring
          _ = E6 ^ 6 * (N1 * E1 * E4) ^ 2 := by rw [h3alt, ← h1alt]; ring
          _ = E4 ^ 2 * E6 ^ 6 * (Ring.inverse (E2 ^ 6 * E12 ^ 2) * (E2 ^ 6 * E12 ^ 2)) *
                (E1 ^ 2 * N1 ^ 2) := by rw [Ring.inverse_mul_cancel _ hu212]; ring
          _ = _ := by ring
      dsimp only [E1, E2, E3, E4, E6, E12] at hFN_base ⊢
      rw [hFN_base, map_mul, map_mul, map_pow, map_pow,
        map_ringInverse_of_isUnit _ ((hu1.pow 6).mul (hu6.pow 2)), map_mul, map_pow, map_pow,
        expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3, expand_pser 2 6]
    have hF_neg_split : rescale (-1 : ℤ) F =
        expand 2 (NeZero.ne 2) F0 - X * expand 2 (NeZero.ne 2) F1 := by
      conv_lhs => rw [hF_split]
      rw [map_add, map_mul, PowerSeries.rescale_X, map_neg, map_one, neg_one_mul,
        rescale_neg_one_expand_even (NeZero.ne 2) ⟨1, rfl⟩,
        rescale_neg_one_expand_even (NeZero.ne 2) ⟨1, rfl⟩]
      ring
    have hquadF : expand 2 (NeZero.ne 2) (A_d ^ 2 - X * F1 ^ 2) =
        expand 2 (NeZero.ne 2) (E2 ^ 2 * E3 ^ 6 * Ring.inverse (E1 ^ 6 * E6 ^ 2)) := by
      rw [← hFN, map_sub, map_mul, map_pow, map_pow, PowerSeries.expand_X]
      conv_rhs => rw [hF_neg_split, hF_split, hF0_eq]
      ring
    have hN13_quad : N1 ^ 2 * N3 ^ 2 - E1 ^ 2 * E3 ^ 2 = 4 * (X * E4 ^ 2 * E12 ^ 2) := by
      let C0 := E2 * E8 ^ 2 * E12 ^ 4 * Ring.inverse (E4 ^ 2 * E6 * E24 ^ 2)
      let D0 := E4 ^ 4 * E6 * E24 ^ 2 * Ring.inverse (E2 * E8 ^ 2 * E12 ^ 2)
      have huC0 : IsUnit (E4 ^ 2 * E6 * E24 ^ 2) := ((hu4.pow 2).mul hu6).mul (hu24.pow 2)
      have huD0 : IsUnit (E2 * E8 ^ 2 * E12 ^ 2) := (hu2.mul (hu8.pow 2)).mul (hu12.pow 2)
      have hE13 : E1 * E3 = C0 - X * D0 := by
        have h := pentagonalSeries_mul_expand_three_dissect_two ℤ
        simp only [← pser_def] at h
        simpa only [C0, D0, mul_assoc] using h
      have hC0 : rescale (-1 : ℤ) C0 = C0 := by
        dsimp only [C0]
        rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huC0,
          map_mul, map_mul, map_pow, map_pow,
          rescale_neg_one_pser_even 2 (by decide), rescale_neg_one_pser_even 4 (by decide),
          rescale_neg_one_pser_even 6 (by decide), rescale_neg_one_pser_even 8 (by decide),
          rescale_neg_one_pser_even 12 (by decide), rescale_neg_one_pser_even 24 (by decide)]
      have hD0 : rescale (-1 : ℤ) D0 = D0 := by
        dsimp only [D0]
        rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huD0,
          map_mul, map_mul, map_pow, map_pow,
          rescale_neg_one_pser_even 2 (by decide), rescale_neg_one_pser_even 4 (by decide),
          rescale_neg_one_pser_even 6 (by decide), rescale_neg_one_pser_even 8 (by decide),
          rescale_neg_one_pser_even 12 (by decide), rescale_neg_one_pser_even 24 (by decide)]
      have hN13 : N1 * N3 = C0 + X * D0 := by
        have h := congrArg (rescale (-1 : ℤ)) hE13
        rw [map_mul (rescale (-1 : ℤ)) E1 E3, map_sub, hC0,
          map_mul (rescale (-1 : ℤ)) X D0, PowerSeries.rescale_X, map_neg, map_one, neg_one_mul,
          hD0, neg_mul, sub_neg_eq_add] at h
        exact h
      have hC0D0 : C0 * D0 = E4 ^ 2 * E12 ^ 2 := by
        refine (huC0.mul huD0).mul_right_cancel ?_
        calc C0 * D0 * (E4 ^ 2 * E6 * E24 ^ 2 * (E2 * E8 ^ 2 * E12 ^ 2))
            = (E2 * E8 ^ 2 * E12 ^ 4) * (E4 ^ 4 * E6 * E24 ^ 2) *
                ((Ring.inverse (E4 ^ 2 * E6 * E24 ^ 2) * (E4 ^ 2 * E6 * E24 ^ 2)) *
                  (Ring.inverse (E2 * E8 ^ 2 * E12 ^ 2) * (E2 * E8 ^ 2 * E12 ^ 2))) := by
                  dsimp only [C0, D0]; ring
          _ = E4 ^ 2 * E12 ^ 2 * (E4 ^ 2 * E6 * E24 ^ 2 * (E2 * E8 ^ 2 * E12 ^ 2)) := by
                rw [Ring.inverse_mul_cancel _ huC0, Ring.inverse_mul_cancel _ huD0]; ring
      calc N1 ^ 2 * N3 ^ 2 - E1 ^ 2 * E3 ^ 2
          = (N1 * N3) ^ 2 - (E1 * E3) ^ 2 := by ring
        _ = (C0 + X * D0) ^ 2 - (C0 - X * D0) ^ 2 := by rw [hN13, hE13]
        _ = 4 * (X * (C0 * D0)) := by ring
        _ = 4 * (X * E4 ^ 2 * E12 ^ 2) := by rw [hC0D0]; ring
    have hAdBd : A_d ^ 2 - X * (2 * B_d) ^ 2 =
        E2 ^ 2 * E3 ^ 6 * Ring.inverse (E1 ^ 6 * E6 ^ 2) := by
      have huQ : IsUnit (E1 ^ 10 * E4 ^ 2 * E6 ^ 2 * E12 ^ 2) :=
        (((hu1.pow 10).mul (hu4.pow 2)).mul (hu6.pow 2)).mul (hu12.pow 2)
      have h1alt : N1 * E1 * E4 = E2 ^ 3 := by
        simpa only [← pser_def] using rescale_neg_one_pentagonalSeries_mul ℤ
      have h3alt : N3 * E3 * E12 = E6 ^ 3 := rescale_neg_one_expand_three_mul ℤ
      refine huQ.mul_right_cancel ?_
      calc (A_d ^ 2 - X * (2 * B_d) ^ 2) * (E1 ^ 10 * E4 ^ 2 * E6 ^ 2 * E12 ^ 2)
          = (E2 ^ 8 * E3 ^ 2 * E6 ^ 6) * (Ring.inverse (E1 ^ 5 * E4 * E12) *
                (E1 ^ 5 * E4 * E12)) ^ 2 -
              4 * (X * E1 ^ 2 * E2 ^ 2 * E3 ^ 4 * E4 ^ 4 * E12 ^ 4) *
                (Ring.inverse (E1 ^ 4 * E6) * (E1 ^ 4 * E6)) ^ 2 := by
              dsimp only [A_d, B_d]; ring
        _ = E2 ^ 2 * E3 ^ 2 * ((E2 ^ 3) ^ 2 * (E6 ^ 3) ^ 2 -
              4 * (X * E1 ^ 2 * E3 ^ 2 * E4 ^ 4 * E12 ^ 4)) := by
              rw [Ring.inverse_mul_cancel _ huA_d, Ring.inverse_mul_cancel _ huB_d]; ring
        _ = E1 ^ 2 * E2 ^ 2 * E3 ^ 4 * E4 ^ 2 * E12 ^ 2 *
              (N1 ^ 2 * N3 ^ 2 - 4 * (X * E4 ^ 2 * E12 ^ 2)) := by
              rw [← h1alt, ← h3alt]; ring
        _ = E1 ^ 4 * E2 ^ 2 * E3 ^ 6 * E4 ^ 2 * E12 ^ 2 := by rw [← hN13_quad]; ring
        _ = (E2 ^ 2 * E3 ^ 6) * (Ring.inverse (E1 ^ 6 * E6 ^ 2) * (E1 ^ 6 * E6 ^ 2)) *
              (E1 ^ 4 * E4 ^ 2 * E12 ^ 2) := by
              rw [Ring.inverse_mul_cancel _ ((hu1.pow 6).mul (hu6.pow 2))]; ring
        _ = _ := by ring
    have hexp2_inj : Function.Injective (expand 2 (NeZero.ne 2) : ℤ⟦X⟧ → ℤ⟦X⟧) := by
      intro a b hab; ext n
      simpa [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (2 * n)) hab
    have hdiff : A_d ^ 2 - X * F1 ^ 2 = A_d ^ 2 - X * (2 * B_d) ^ 2 :=
      hexp2_inj (hquadF.trans (congrArg _ hAdBd.symm))
    have hsq_eq : X * ((F1 - 2 * B_d) * (F1 + 2 * B_d)) = 0 := by linear_combination -hdiff
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hsq_eq).resolve_left PowerSeries.X_ne_zero) with
      hsub | hadd
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hccE1 : PowerSeries.constantCoeff E1 = 1 := PowerSeries.constantCoeff_pentagonalSeries ℤ
      have hcc_u0 : PowerSeries.constantCoeff u0 = 1 := by
        dsimp only [u0]
        rw [map_mul, map_mul, map_pow, map_pow, constantCoeff_pser 2, constantCoeff_pser 3,
          cc_inv_of_cc_one hu0 (by rw [map_mul, map_pow, hccE1, constantCoeff_pser 6]; norm_num)]
        norm_num
      have hcc_u1 : PowerSeries.constantCoeff u1 = 1 := by
        dsimp only [u1]
        rw [map_mul, map_pow, constantCoeff_pser 6,
          cc_inv_of_cc_one hu2 (constantCoeff_pser 2)]; norm_num
      have hcc_v0 : PowerSeries.constantCoeff v0 = 1 := by
        dsimp only [v0]
        rw [map_mul, map_mul, map_pow, map_pow, constantCoeff_pser 4, constantCoeff_pser 6,
          cc_inv_of_cc_one hv0 (by
            rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
              hccE1, constantCoeff_pser 2, constantCoeff_pser 3, constantCoeff_pser 12]; norm_num)]
        norm_num
      have hcc_v1 : PowerSeries.constantCoeff v1 = 1 := by
        dsimp only [v1]
        rw [map_mul, map_mul, map_pow, map_pow, constantCoeff_pser 2, constantCoeff_pser 12,
          cc_inv_of_cc_one hv1 (by
            rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
              hccE1, constantCoeff_pser 3, constantCoeff_pser 4, constantCoeff_pser 6]; norm_num)]
        norm_num
      have hcc_Bd : PowerSeries.constantCoeff B_d = 1 := by
        dsimp only [B_d]
        rw [map_mul, map_mul, map_mul, map_mul, map_pow, constantCoeff_pser 2,
          constantCoeff_pser 3, constantCoeff_pser 4, constantCoeff_pser 12,
          cc_inv_of_cc_one huB_d
            (by rw [map_mul, map_pow, hccE1, constantCoeff_pser 6]; norm_num)]
        norm_num
      have hcc := congrArg PowerSeries.constantCoeff hadd
      have hF1_cc : PowerSeries.constantCoeff F1 = 2 := by
        rw [hF1_u, map_add, map_mul PowerSeries.constantCoeff u0 v1,
          map_mul PowerSeries.constantCoeff u1 v0, hcc_u0, hcc_v1, hcc_u1, hcc_v0]
        norm_num
      rw [map_add, hF1_cc, map_mul, map_ofNat, hcc_Bd, map_zero] at hcc
      norm_num at hcc
  calc E3 ^ 2 * Ring.inverse (E1 ^ 2)
      = expand 2 (NeZero.ne 2) F0 + X * expand 2 (NeZero.ne 2) F1 := hF_split
    _ = expand 2 (NeZero.ne 2) A_d + X * expand 2 (NeZero.ne 2) (2 * B_d) := by
        rw [hF0_eq, hF1_eq]
    _ = A_t + 2 * (X * B_t) := by rw [hA_exp, map_mul, map_ofNat, hB_exp]; ring
    _ = _ := by
        dsimp only [A_t, B_t, E2, E4, E6, E8, E12, E24]; simp only [← pser_def, mul_assoc]

/-- `2`-dissection Eq. (2.11) for `f_3 / f_1`:
`f_3 f_1^{-1} = f_4 f_6 f_{16} f_{24}^2 (f_2^2 f_8 f_{12} f_{48})^{-1}`
`+ X f_6 f_8^2 f_{48} (f_2^2 f_{16} f_{24})^{-1}`. -/
theorem expand_three_pentagonalSeries_mul_inv_dissect_two (R : Type*) [CommRing R] :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) *
            expand 48 (NeZero.ne 48) (pentagonalSeries R)) +
        X * expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 48 (NeZero.ne 48) (pentagonalSeries R) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) *
            expand 24 (NeZero.ne 24) (pentagonalSeries R)) := by
  suffices hz :
      expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) * Ring.inverse (pentagonalSeries ℤ) =
        expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) *
            expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
            expand 16 (NeZero.ne 16) (pentagonalSeries ℤ) *
            expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) ^ 2 *
            Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
              expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) *
              expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) *
              expand 48 (NeZero.ne 48) (pentagonalSeries ℤ)) +
          X * expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
            expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) ^ 2 *
            expand 48 (NeZero.ne 48) (pentagonalSeries ℤ) *
            Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
              expand 16 (NeZero.ne 16) (pentagonalSeries ℤ) *
              expand 24 (NeZero.ne 24) (pentagonalSeries ℤ)) by
    have hu1 : IsUnit (pentagonalSeries ℤ) := PowerSeries.isUnit_pentagonalSeries ℤ
    have huA : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) *
        expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) *
        expand 48 (NeZero.ne 48) (pentagonalSeries ℤ)) :=
      (((isUnit_expand_E_pow 2 2).mul (isUnit_expand_E 8)).mul (isUnit_expand_E 12)).mul
        (isUnit_expand_E 48)
    have huB : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
        expand 16 (NeZero.ne 16) (pentagonalSeries ℤ) *
        expand 24 (NeZero.ne 24) (pentagonalSeries ℤ)) :=
      ((isUnit_expand_E_pow 2 2).mul (isUnit_expand_E 16)).mul (isUnit_expand_E 24)
    have hm := lift_int_eq_ext (R := R) hz
    simpa only [map_add, map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_X,
      map_pentagonal_hom_ext, map_ringInverse_of_isUnit _ hu1, map_ringInverse_of_isUnit _ huA,
      map_ringInverse_of_isUnit _ huB] using hm
  let E1 := pentagonalSeries ℤ
  let E2 := pser ℤ 2; let E3 := pser ℤ 3; let E4 := pser ℤ 4
  let E6 := pser ℤ 6; let E8 := pser ℤ 8; let E12 := pser ℤ 12
  let E16 := pser ℤ 16; let E24 := pser ℤ 24; let E48 := pser ℤ 48
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries ℤ
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu3 : IsUnit E3 := isUnit_pser 3
  have hu4 : IsUnit E4 := isUnit_pser 4; have hu6 : IsUnit E6 := isUnit_pser 6
  have hu8 : IsUnit E8 := isUnit_pser 8; have hu12 : IsUnit E12 := isUnit_pser 12
  have hu16 : IsUnit E16 := isUnit_pser 16; have hu24 : IsUnit E24 := isUnit_pser 24
  have hu48 : IsUnit E48 := isUnit_pser 48
  let G : ℤ⟦X⟧ := E3 * Ring.inverse E1
  let e_31 : ℤ⟦X⟧ := E2 * E3 * E8 * E12 ^ 2 * Ring.inverse (E1 ^ 2 * E4 * E6 * E24)
  let o_31 : ℤ⟦X⟧ := E3 * E4 ^ 2 * E24 * Ring.inverse (E1 ^ 2 * E8 * E12)
  let E_31 : ℤ⟦X⟧ := E4 * E6 * E16 * E24 ^ 2 * Ring.inverse (E2 ^ 2 * E8 * E12 * E48)
  let O_31 : ℤ⟦X⟧ := E6 * E8 ^ 2 * E48 * Ring.inverse (E2 ^ 2 * E16 * E24)
  have hue31 : IsUnit (E1 ^ 2 * E4 * E6 * E24) := (((hu1.pow 2).mul hu4).mul hu6).mul hu24
  have huo31 : IsUnit (E1 ^ 2 * E8 * E12) := ((hu1.pow 2).mul hu8).mul hu12
  have huE31 : IsUnit (E2 ^ 2 * E8 * E12 * E48) := (((hu2.pow 2).mul hu8).mul hu12).mul hu48
  have huO31 : IsUnit (E2 ^ 2 * E16 * E24) := ((hu2.pow 2).mul hu16).mul hu24
  have hE31 : E_31 = expand 2 (NeZero.ne 2) e_31 := by
    dsimp only [E_31, e_31]
    simp only [map_mul, map_pow]
    rw [map_ringInverse_of_isUnit _ hue31]
    dsimp only [E1, E2, E3, E4, E6, E8, E12, E16, E24, E48]
    simp only [map_mul, map_pow, expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3,
      expand_pser 2 4, expand_pser 2 6, expand_pser 2 8, expand_pser 2 12, expand_pser 2 24]
  have hO31 : O_31 = expand 2 (NeZero.ne 2) o_31 := by
    dsimp only [O_31, o_31]
    simp only [map_mul, map_pow]
    rw [map_ringInverse_of_isUnit _ huo31]
    dsimp only [E1, E2, E3, E4, E6, E8, E12, E16, E24, E48]
    simp only [map_mul, map_pow, expand_pentagonal_eq_pser 2, expand_pser 2 3, expand_pser 2 4,
      expand_pser 2 8, expand_pser 2 12, expand_pser 2 24]
  have hsq : (E_31 + X * O_31) ^ 2 = G ^ 2 := by
    have hG2 : G ^ 2 =
        E4 ^ 4 * E6 * E12 ^ 2 * Ring.inverse (E2 ^ 5 * E8 * E24) +
          2 * (X * (E4 * E6 ^ 2 * E8 * E24 * Ring.inverse (E2 ^ 4 * E12))) := by
      have h32 := expand_three_pentagonalSeries_sq_mul_inv_sq_dissect_two ℤ
      simp only [← pser_def] at h32
      have hG2' : G ^ 2 = E3 ^ 2 * Ring.inverse (E1 ^ 2) := by
        refine (hu1.pow 2).mul_right_cancel ?_
        calc G ^ 2 * E1 ^ 2 = E3 ^ 2 * (Ring.inverse E1 * E1) ^ 2 := by dsimp only [G]; ring
          _ = E3 ^ 2 := by rw [Ring.inverse_mul_cancel _ hu1, one_pow, mul_one]
          _ = E3 ^ 2 * (Ring.inverse (E1 ^ 2) * E1 ^ 2) := by
                rw [Ring.inverse_mul_cancel _ (hu1.pow 2), mul_one]
          _ = _ := by ring
      rw [hG2', h32]; ring
    have hEO : E_31 * O_31 = E4 * E6 ^ 2 * E8 * E24 * Ring.inverse (E2 ^ 4 * E12) := by
      have hu24_12 : IsUnit (E2 ^ 4 * E12) := (hu2.pow 4).mul hu12
      refine ((huE31.mul huO31).mul hu24_12).mul_right_cancel ?_
      calc E_31 * O_31 * (E2 ^ 2 * E8 * E12 * E48 * (E2 ^ 2 * E16 * E24) * (E2 ^ 4 * E12))
          = (E4 * E6 * E16 * E24 ^ 2 * (Ring.inverse (E2 ^ 2 * E8 * E12 * E48) *
                (E2 ^ 2 * E8 * E12 * E48))) *
              (E6 * E8 ^ 2 * E48 * (Ring.inverse (E2 ^ 2 * E16 * E24) *
                (E2 ^ 2 * E16 * E24))) * (E2 ^ 4 * E12) := by dsimp only [E_31, O_31]; ring
        _ = E4 * E6 ^ 2 * E8 * E24 * (Ring.inverse (E2 ^ 4 * E12) * (E2 ^ 4 * E12)) *
              (E2 ^ 2 * E8 * E12 * E48 * (E2 ^ 2 * E16 * E24)) := by
              rw [Ring.inverse_mul_cancel _ huE31, Ring.inverse_mul_cancel _ huO31,
                Ring.inverse_mul_cancel _ hu24_12]; ring
        _ = _ := by ring
    have heven : e_31 ^ 2 + X * o_31 ^ 2 =
        E2 ^ 4 * E3 * E6 ^ 2 * Ring.inverse (E1 ^ 5 * E4 * E12) := by
      let N1 := rescale (-1 : ℤ) E1; let N3 := rescale (-1 : ℤ) E3
      have h13neg := congrArg (rescale (-1 : ℤ))
        (pentagonalSeries_mul_expand_three_cleared_dissect_two ℤ)
      simp only [← pser_def, map_sub, map_mul, map_pow, PowerSeries.rescale_X, map_neg, map_one,
        neg_one_mul] at h13neg
      rw [rescale_neg_one_pser_even 2 (by decide), rescale_neg_one_pser_even 4 (by decide),
        rescale_neg_one_pser_even 6 (by decide), rescale_neg_one_pser_even 8 (by decide),
        rescale_neg_one_pser_even 12 (by decide),
        rescale_neg_one_pser_even 24 (by decide)] at h13neg
      have h13neg' : N1 * N3 * (E4 ^ 2 * E6 * E24 ^ 2 * (E2 * E8 ^ 2 * E12 ^ 2)) =
          E2 ^ 2 * E8 ^ 4 * E12 ^ 6 + X * E4 ^ 6 * E6 ^ 2 * E24 ^ 4 := by
        simpa only [N1, N3, neg_mul, sub_neg_eq_add] using h13neg
      have h1alt : N1 * E1 * E4 = E2 ^ 3 := by
        simpa only [← pser_def] using rescale_neg_one_pentagonalSeries_mul ℤ
      have h3alt : N3 * E3 * E12 = E6 ^ 3 := rescale_neg_one_expand_three_mul ℤ
      have huA : IsUnit (E1 ^ 5 * E4 * E12) := ((hu1.pow 5).mul hu4).mul hu12
      have huAll : IsUnit (E1 ^ 5 * E4 ^ 2 * E6 ^ 2 * E8 ^ 2 * E12 ^ 2 * E24 ^ 2) :=
        (((((hu1.pow 5).mul (hu4.pow 2)).mul (hu6.pow 2)).mul (hu8.pow 2)).mul
          (hu12.pow 2)).mul (hu24.pow 2)
      refine huAll.mul_right_cancel ?_
      calc (e_31 ^ 2 + X * o_31 ^ 2) * (E1 ^ 5 * E4 ^ 2 * E6 ^ 2 * E8 ^ 2 * E12 ^ 2 * E24 ^ 2)
          = E1 * E2 ^ 2 * E3 ^ 2 * E8 ^ 4 * E12 ^ 6 *
              (Ring.inverse (E1 ^ 2 * E4 * E6 * E24) * (E1 ^ 2 * E4 * E6 * E24)) ^ 2 +
            X * E1 * E3 ^ 2 * E4 ^ 6 * E6 ^ 2 * E24 ^ 4 *
              (Ring.inverse (E1 ^ 2 * E8 * E12) * (E1 ^ 2 * E8 * E12)) ^ 2 := by
              dsimp only [e_31, o_31]; ring
        _ = E1 * E3 ^ 2 * (E2 ^ 2 * E8 ^ 4 * E12 ^ 6 + X * E4 ^ 6 * E6 ^ 2 * E24 ^ 4) := by
              rw [Ring.inverse_mul_cancel _ hue31, Ring.inverse_mul_cancel _ huo31]; ring
        _ = E1 * E3 ^ 2 * (N1 * N3 * (E4 ^ 2 * E6 * E24 ^ 2 * (E2 * E8 ^ 2 * E12 ^ 2))) := by
              rw [← h13neg']
        _ = (N1 * E1 * E4) * (N3 * E3 * E12) *
              (E2 * E3 * E4 * E6 * E8 ^ 2 * E12 * E24 ^ 2) := by ring
        _ = E2 ^ 4 * E3 * E4 * E6 ^ 4 * E8 ^ 2 * E12 * E24 ^ 2 := by rw [h1alt, h3alt]; ring
        _ = (E2 ^ 4 * E3 * E6 ^ 2) * (Ring.inverse (E1 ^ 5 * E4 * E12) * (E1 ^ 5 * E4 * E12)) *
              (E4 * E6 ^ 2 * E8 ^ 2 * E12 * E24 ^ 2) := by
              rw [Ring.inverse_mul_cancel _ huA]; ring
        _ = _ := by ring
    have heven2 : E_31 ^ 2 + X ^ 2 * O_31 ^ 2 =
        E4 ^ 4 * E6 * E12 ^ 2 * Ring.inverse (E2 ^ 5 * E8 * E24) := by
      have huA : IsUnit (E1 ^ 5 * E4 * E12) := ((hu1.pow 5).mul hu4).mul hu12
      have hexp_sq :
          E_31 ^ 2 + X ^ 2 * O_31 ^ 2 = expand 2 (NeZero.ne 2) (e_31 ^ 2 + X * o_31 ^ 2) := by
        simp only [hE31, hO31, map_add, map_mul, map_pow, PowerSeries.expand_X]
      rw [hexp_sq, heven]
      simp only [map_mul, map_pow]
      rw [map_ringInverse_of_isUnit _ huA]
      dsimp only [E1, E2, E3, E4, E6, E8, E12, E24]
      simp only [map_mul, map_pow, expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3,
        expand_pser 2 4, expand_pser 2 6, expand_pser 2 12]
    calc (E_31 + X * O_31) ^ 2 = (E_31 ^ 2 + X ^ 2 * O_31 ^ 2) + 2 * (X * (E_31 * O_31)) := by ring
      _ = G ^ 2 := by rw [heven2, hEO, hG2]
  have hfac : (G - (E_31 + X * O_31)) * (G + (E_31 + X * O_31)) = 0 := by linear_combination -hsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · dsimp only [G, E_31, O_31] at hsub
    simpa only [← pser_def, mul_assoc] using sub_eq_zero.mp hsub
  · exfalso
    have hccG : PowerSeries.constantCoeff G = 1 := by
      dsimp only [G]
      rw [map_mul, constantCoeff_pser 3,
        cc_inv_of_cc_one hu1 (PowerSeries.constantCoeff_pentagonalSeries ℤ), mul_one]
    have hccE31 : PowerSeries.constantCoeff E_31 = 1 := by
      dsimp only [E_31]
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, constantCoeff_pser 4, constantCoeff_pser 6,
        constantCoeff_pser 16, constantCoeff_pser 24,
        cc_inv_of_cc_one huE31 (by
          rw [map_mul, map_mul, map_mul, map_pow, constantCoeff_pser 2, constantCoeff_pser 8,
            constantCoeff_pser 12, constantCoeff_pser 48]; norm_num)]
      norm_num
    have hcc := congrArg PowerSeries.constantCoeff hadd
    rw [map_add, map_add, map_mul PowerSeries.constantCoeff X O_31, PowerSeries.constantCoeff_X,
      zero_mul, add_zero, hccG, hccE31, map_zero] at hcc
    norm_num at hcc

/-- `2`-dissection Eq. (2.13) for `f_3^4 / f_1^4`:
`f_3^4 f_1^{-4} = f_4^8 f_6^2 f_{12}^4 (f_2^{10} f_8^2 f_{24}^2)^{-1}`
`+ 4 X f_4^5 f_6^3 f_{12} f_2^{-9} + 4 X^2 f_4^2 f_6^4 f_8^2 f_{24}^2 (f_2^8 f_{12}^2)^{-1}`. -/
theorem expand_three_pentagonalSeries_pow_four_mul_inv_dissect_two (R : Type*) [CommRing R] :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 * Ring.inverse (pentagonalSeries R ^ 4) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 8 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 10 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
            expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2) +
        4 * (X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 9)) +
        4 * (X ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 8 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2)) := by
  simp only [← pser_def]
  let E1 := pentagonalSeries R
  let E2 := pser R 2; let E3 := pser R 3; let E4 := pser R 4
  let E6 := pser R 6; let E8 := pser R 8; let E12 := pser R 12; let E24 := pser R 24
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries R
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu8 : IsUnit E8 := isUnit_pser 8
  have hu12 : IsUnit E12 := isUnit_pser 12; have hu24 : IsUnit E24 := isUnit_pser 24
  have huA : IsUnit (E2 ^ 5 * E8 * E24) := ((hu2.pow 5).mul hu8).mul hu24
  have huB : IsUnit (E2 ^ 4 * E12) := (hu2.pow 4).mul hu12
  have huA2 : IsUnit (E2 ^ 10 * E8 ^ 2 * E24 ^ 2) := ((hu2.pow 10).mul (hu8.pow 2)).mul (hu24.pow 2)
  have huB2 : IsUnit (E2 ^ 8 * E12 ^ 2) := (hu2.pow 8).mul (hu12.pow 2)
  have hsq : E3 ^ 4 * Ring.inverse (E1 ^ 4) = (E3 ^ 2 * Ring.inverse (E1 ^ 2)) ^ 2 := by
    refine (hu1.pow 4).mul_right_cancel ?_
    calc E3 ^ 4 * Ring.inverse (E1 ^ 4) * E1 ^ 4
        = E3 ^ 4 * (Ring.inverse (E1 ^ 4) * E1 ^ 4) := by ring
      _ = E3 ^ 4 * (Ring.inverse (E1 ^ 2) * E1 ^ 2) ^ 2 := by
            rw [Ring.inverse_mul_cancel _ (hu1.pow 4), Ring.inverse_mul_cancel _ (hu1.pow 2)]; ring
      _ = _ := by ring
  have h32 := expand_three_pentagonalSeries_sq_mul_inv_sq_dissect_two R
  simp only [← pser_def] at h32
  have hA2 : Ring.inverse (E2 ^ 5 * E8 * E24) ^ 2 = Ring.inverse (E2 ^ 10 * E8 ^ 2 * E24 ^ 2) := by
    refine huA2.mul_right_cancel ?_
    calc Ring.inverse (E2 ^ 5 * E8 * E24) ^ 2 * (E2 ^ 10 * E8 ^ 2 * E24 ^ 2)
        = (Ring.inverse (E2 ^ 5 * E8 * E24) * (E2 ^ 5 * E8 * E24)) ^ 2 := by ring
      _ = 1 := by rw [Ring.inverse_mul_cancel _ huA, one_pow]
      _ = _ := (Ring.inverse_mul_cancel _ huA2).symm
  have hB2 : Ring.inverse (E2 ^ 4 * E12) ^ 2 = Ring.inverse (E2 ^ 8 * E12 ^ 2) := by
    refine huB2.mul_right_cancel ?_
    calc Ring.inverse (E2 ^ 4 * E12) ^ 2 * (E2 ^ 8 * E12 ^ 2)
        = (Ring.inverse (E2 ^ 4 * E12) * (E2 ^ 4 * E12)) ^ 2 := by ring
      _ = 1 := by rw [Ring.inverse_mul_cancel _ huB, one_pow]
      _ = _ := (Ring.inverse_mul_cancel _ huB2).symm
  have hAB : Ring.inverse (E2 ^ 5 * E8 * E24) * Ring.inverse (E2 ^ 4 * E12) *
      (E8 * E12 * E24) = Ring.inverse (E2 ^ 9) := by
    refine ((huA.mul huB).mul (hu2.pow 9)).mul_right_cancel ?_
    calc Ring.inverse (E2 ^ 5 * E8 * E24) * Ring.inverse (E2 ^ 4 * E12) * (E8 * E12 * E24) *
          (E2 ^ 5 * E8 * E24 * (E2 ^ 4 * E12) * E2 ^ 9)
        = (Ring.inverse (E2 ^ 5 * E8 * E24) * (E2 ^ 5 * E8 * E24)) *
            (Ring.inverse (E2 ^ 4 * E12) * (E2 ^ 4 * E12)) * (E8 * E12 * E24 * E2 ^ 9) := by ring
      _ = (Ring.inverse (E2 ^ 9) * E2 ^ 9) * (E2 ^ 5 * E8 * E24 * (E2 ^ 4 * E12)) := by
            rw [Ring.inverse_mul_cancel _ huA, Ring.inverse_mul_cancel _ huB,
              Ring.inverse_mul_cancel _ (hu2.pow 9)]; ring
      _ = _ := by ring
  rw [hsq, h32]
  calc (E4 ^ 4 * E6 * E12 ^ 2 * Ring.inverse (E2 ^ 5 * E8 * E24) +
          2 * (X * E4 * E6 ^ 2 * E8 * E24 * Ring.inverse (E2 ^ 4 * E12))) ^ 2
      = E4 ^ 8 * E6 ^ 2 * E12 ^ 4 * Ring.inverse (E2 ^ 5 * E8 * E24) ^ 2 +
          4 * (X * E4 ^ 5 * E6 ^ 3 * E12 *
            (Ring.inverse (E2 ^ 5 * E8 * E24) * Ring.inverse (E2 ^ 4 * E12) * (E8 * E12 * E24))) +
          4 * (X ^ 2 * E4 ^ 2 * E6 ^ 4 * E8 ^ 2 * E24 ^ 2 * Ring.inverse (E2 ^ 4 * E12) ^ 2) := by
          ring
    _ = _ := by rw [hA2, hAB, hB2]

/-- Repaired `2`-dissection Eq. (2.15) for `1 / (f_1^2 f_3^2)` (with `f_{16}^2` instead of
`f_{16}^4` in the third numerator):
`(f_1^2 f_3^2)^{-1} = f_8^5 f_{24}^5 (f_2^5 f_6^5 f_{16}^2 f_{48}^2)^{-1}`
`+ 2 X f_4^4 f_{12}^4 (f_2^6 f_6^6)^{-1}`
`+ 4 X^4 f_4^2 f_{12}^2 f_{16}^2 f_{48}^2 (f_2^5 f_6^5 f_8 f_{24})^{-1}`. -/
theorem ringInverse_sq_mul_expand_three_sq_dissect_two (R : Type*) [CommRing R] :
    Ring.inverse (pentagonalSeries R ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2) =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
            expand 48 (NeZero.ne 48) (pentagonalSeries R) ^ 2) +
        2 * (X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 6)) +
        4 * (X ^ 4 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
          expand 48 (NeZero.ne 48) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) *
            expand 24 (NeZero.ne 24) (pentagonalSeries R))) := by
  simp only [← pser_def]
  let E1 := pentagonalSeries R
  let E2 := pser R 2; let E3 := pser R 3; let E4 := pser R 4
  let E6 := pser R 6; let E8 := pser R 8; let E12 := pser R 12
  let E16 := pser R 16; let E24 := pser R 24; let E48 := pser R 48
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries R
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu3 : IsUnit E3 := isUnit_pser 3
  have hu4 : IsUnit E4 := isUnit_pser 4; have hu6 : IsUnit E6 := isUnit_pser 6
  have hu8 : IsUnit E8 := isUnit_pser 8; have hu12 : IsUnit E12 := isUnit_pser 12
  have hu16 : IsUnit E16 := isUnit_pser 16; have hu24 : IsUnit E24 := isUnit_pser 24
  have hu48 : IsUnit E48 := isUnit_pser 48
  have h1sq := ringInverse_pentagonalSeries_sq_dissect_two R
  have h3sq := congrArg (expand 3 (NeZero.ne 3)) h1sq
  simp only [← pser_def, map_add, map_mul, map_ofNat, map_pow, PowerSeries.expand_X] at h1sq h3sq
  rw [map_ringInverse_of_isUnit _ (hu1.pow 2),
    map_ringInverse_of_isUnit _ ((hu2.pow 5).mul (hu16.pow 2)),
    map_ringInverse_of_isUnit _ ((hu2.pow 5).mul hu8)] at h3sq
  dsimp only [E1, E2, E4, E8, E16] at h3sq
  simp only [map_mul, map_pow, expand_pentagonal_eq_pser 3, expand_pser 3 2, expand_pser 3 4,
    expand_pser 3 8, expand_pser 3 16] at h3sq
  have hprod_inv : Ring.inverse (E1 ^ 2 * E3 ^ 2) =
      Ring.inverse (E1 ^ 2) * Ring.inverse (E3 ^ 2) := by
    refine ((hu1.pow 2).mul ((hu3.pow 2).mul ((hu1.pow 2).mul (hu3.pow 2)))).mul_right_cancel ?_
    calc Ring.inverse (E1 ^ 2 * E3 ^ 2) * (E1 ^ 2 * (E3 ^ 2 * (E1 ^ 2 * E3 ^ 2)))
        = (Ring.inverse (E1 ^ 2 * E3 ^ 2) * (E1 ^ 2 * E3 ^ 2)) * (E1 ^ 2 * E3 ^ 2) := by ring
      _ = (Ring.inverse (E1 ^ 2) * E1 ^ 2) * (Ring.inverse (E3 ^ 2) * E3 ^ 2) *
            (E1 ^ 2 * E3 ^ 2) := by
            rw [Ring.inverse_mul_cancel _ ((hu1.pow 2).mul (hu3.pow 2)),
              Ring.inverse_mul_cancel _ (hu1.pow 2), Ring.inverse_mul_cancel _ (hu3.pow 2)]; ring
      _ = _ := by ring
  have hA1A3 : (E8 ^ 5 * Ring.inverse (E2 ^ 5 * E16 ^ 2)) *
        (E24 ^ 5 * Ring.inverse (E6 ^ 5 * E48 ^ 2)) =
      E8 ^ 5 * E24 ^ 5 * Ring.inverse (E2 ^ 5 * E6 ^ 5 * E16 ^ 2 * E48 ^ 2) := by
    have huL := ((hu2.pow 5).mul (hu16.pow 2)).mul ((hu6.pow 5).mul (hu48.pow 2))
    have huR := (((hu2.pow 5).mul (hu6.pow 5)).mul (hu16.pow 2)).mul (hu48.pow 2)
    refine (huL.mul huR).mul_right_cancel ?_
    calc _ = E8 ^ 5 * E24 ^ 5 *
            ((Ring.inverse (E2 ^ 5 * E16 ^ 2) * (E2 ^ 5 * E16 ^ 2)) *
              (Ring.inverse (E6 ^ 5 * E48 ^ 2) * (E6 ^ 5 * E48 ^ 2))) *
            (E2 ^ 5 * E6 ^ 5 * E16 ^ 2 * E48 ^ 2) := by ring
      _ = E8 ^ 5 * E24 ^ 5 * (Ring.inverse (E2 ^ 5 * E6 ^ 5 * E16 ^ 2 * E48 ^ 2) *
            (E2 ^ 5 * E6 ^ 5 * E16 ^ 2 * E48 ^ 2)) *
            (E2 ^ 5 * E16 ^ 2 * (E6 ^ 5 * E48 ^ 2)) := by
            rw [Ring.inverse_mul_cancel _ ((hu2.pow 5).mul (hu16.pow 2)),
              Ring.inverse_mul_cancel _ ((hu6.pow 5).mul (hu48.pow 2)),
              Ring.inverse_mul_cancel _ huR]; ring
      _ = _ := by ring
  have hB1B3 : (2 * (X * E4 ^ 2 * E16 ^ 2 * Ring.inverse (E2 ^ 5 * E8))) *
        (2 * (X ^ 3 * E12 ^ 2 * E48 ^ 2 * Ring.inverse (E6 ^ 5 * E24))) =
      4 * (X ^ 4 * E4 ^ 2 * E12 ^ 2 * E16 ^ 2 * E48 ^ 2 *
        Ring.inverse (E2 ^ 5 * E6 ^ 5 * E8 * E24)) := by
    have huL := ((hu2.pow 5).mul hu8).mul ((hu6.pow 5).mul hu24)
    have huR := (((hu2.pow 5).mul (hu6.pow 5)).mul hu8).mul hu24
    refine (huL.mul huR).mul_right_cancel ?_
    calc _ = 4 * (X ^ 4 * E4 ^ 2 * E12 ^ 2 * E16 ^ 2 * E48 ^ 2) *
            ((Ring.inverse (E2 ^ 5 * E8) * (E2 ^ 5 * E8)) *
              (Ring.inverse (E6 ^ 5 * E24) * (E6 ^ 5 * E24))) *
            (E2 ^ 5 * E6 ^ 5 * E8 * E24) := by ring
      _ = 4 * (X ^ 4 * E4 ^ 2 * E12 ^ 2 * E16 ^ 2 * E48 ^ 2 *
            (Ring.inverse (E2 ^ 5 * E6 ^ 5 * E8 * E24) * (E2 ^ 5 * E6 ^ 5 * E8 * E24))) *
            (E2 ^ 5 * E8 * (E6 ^ 5 * E24)) := by
            rw [Ring.inverse_mul_cancel _ ((hu2.pow 5).mul hu8),
              Ring.inverse_mul_cancel _ ((hu6.pow 5).mul hu24),
              Ring.inverse_mul_cancel _ huR]; ring
      _ = _ := by ring
  have hcross :
      (E8 ^ 5 * Ring.inverse (E2 ^ 5 * E16 ^ 2)) *
          (2 * (X ^ 3 * E12 ^ 2 * E48 ^ 2 * Ring.inverse (E6 ^ 5 * E24))) +
        (2 * (X * E4 ^ 2 * E16 ^ 2 * Ring.inverse (E2 ^ 5 * E8))) *
          (E24 ^ 5 * Ring.inverse (E6 ^ 5 * E48 ^ 2)) =
      2 * (X * E4 ^ 4 * E12 ^ 4 * Ring.inverse (E2 ^ 6 * E6 ^ 6)) := by
    have h13 := congrArg (expand 2 (NeZero.ne 2))
      (ringInverse_pentagonalSeries_mul_expand_three_dissect_two R)
    simp only [← pser_def, map_add, map_mul, map_pow, PowerSeries.expand_X] at h13
    rw [map_ringInverse_of_isUnit _ (hu1.mul hu3),
      map_ringInverse_of_isUnit _ ((((hu2.pow 2).mul hu4).mul (hu6.pow 4)).mul (hu24.pow 2)),
      map_ringInverse_of_isUnit _ ((((hu2.pow 4).mul (hu6.pow 2)).mul (hu8.pow 2)).mul hu12)]
      at h13
    dsimp only [E1, E2, E3, E4, E6, E8, E12, E24] at h13
    simp only [map_mul, map_pow, expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3,
      expand_pser 2 4, expand_pser 2 6, expand_pser 2 8, expand_pser 2 12,
      expand_pser 2 24] at h13
    let U := E4 ^ 2 * E8 * E12 ^ 4 * E48 ^ 2
    let V := E4 ^ 4 * E12 ^ 2 * E16 ^ 2 * E24
    have huU : IsUnit U := (((hu4.pow 2).mul hu8).mul (hu12.pow 4)).mul (hu48.pow 2)
    have huV : IsUnit V := (((hu4.pow 4).mul (hu12.pow 2)).mul (hu16.pow 2)).mul hu24
    have h13' : Ring.inverse (E2 * E6) =
        E16 ^ 2 * E24 ^ 5 * Ring.inverse U + X ^ 2 * E8 ^ 5 * E48 ^ 2 * Ring.inverse V := by
      dsimp only [E2, E4, E6, E8, E12, E16, E24, E48, U, V]
      simpa only [mul_assoc] using h13
    have hmul := congrArg
      (fun z ↦ 2 * (X * E4 ^ 4 * E12 ^ 4 * Ring.inverse (E2 ^ 5 * E6 ^ 5) * z)) h13'
    have hu26_5 : IsUnit (E2 ^ 5 * E6 ^ 5) := (hu2.pow 5).mul (hu6.pow 5)
    have hu26_6 : IsUnit (E2 ^ 6 * E6 ^ 6) := (hu2.pow 6).mul (hu6.pow 6)
    have hL_eq :
        2 * (X * E4 ^ 4 * E12 ^ 4 * Ring.inverse (E2 ^ 5 * E6 ^ 5) * Ring.inverse (E2 * E6)) =
        2 * (X * E4 ^ 4 * E12 ^ 4 * Ring.inverse (E2 ^ 6 * E6 ^ 6)) := by
      refine (hu26_5.mul ((hu2.mul hu6).mul hu26_6)).mul_right_cancel ?_
      calc _ = 2 * (X * E4 ^ 4 * E12 ^ 4) *
              ((Ring.inverse (E2 ^ 5 * E6 ^ 5) * (E2 ^ 5 * E6 ^ 5)) *
                (Ring.inverse (E2 * E6) * (E2 * E6))) * (E2 ^ 6 * E6 ^ 6) := by ring
        _ = 2 * (X * E4 ^ 4 * E12 ^ 4) *
              (Ring.inverse (E2 ^ 6 * E6 ^ 6) * (E2 ^ 6 * E6 ^ 6)) *
              (E2 ^ 5 * E6 ^ 5 * (E2 * E6)) := by
              rw [Ring.inverse_mul_cancel _ hu26_5, Ring.inverse_mul_cancel _ (hu2.mul hu6),
                Ring.inverse_mul_cancel _ hu26_6]; ring
        _ = _ := by ring
    have hR1 : 2 * (X * E4 ^ 4 * E12 ^ 4 * Ring.inverse (E2 ^ 5 * E6 ^ 5) *
          (E16 ^ 2 * E24 ^ 5 * Ring.inverse U)) =
        2 * (X * E4 ^ 2 * E16 ^ 2 * Ring.inverse (E2 ^ 5 * E8)) *
          (E24 ^ 5 * Ring.inverse (E6 ^ 5 * E48 ^ 2)) := by
      have huA := ((hu2.pow 5).mul hu8).mul ((hu6.pow 5).mul (hu48.pow 2))
      refine ((hu26_5.mul huU).mul huA).mul_right_cancel ?_
      calc _ = 2 * (X * E4 ^ 4 * E12 ^ 4 * E16 ^ 2 * E24 ^ 5) *
              ((Ring.inverse (E2 ^ 5 * E6 ^ 5) * (E2 ^ 5 * E6 ^ 5)) *
                (Ring.inverse U * U)) * (E2 ^ 5 * E8 * (E6 ^ 5 * E48 ^ 2)) := by ring
        _ = 2 * (X * E4 ^ 2 * E16 ^ 2 * E24 ^ 5) *
              ((Ring.inverse (E2 ^ 5 * E8) * (E2 ^ 5 * E8)) *
                (Ring.inverse (E6 ^ 5 * E48 ^ 2) * (E6 ^ 5 * E48 ^ 2))) *
              (E2 ^ 5 * E6 ^ 5 * U) := by
              rw [Ring.inverse_mul_cancel _ hu26_5, Ring.inverse_mul_cancel _ huU,
                Ring.inverse_mul_cancel _ ((hu2.pow 5).mul hu8),
                Ring.inverse_mul_cancel _ ((hu6.pow 5).mul (hu48.pow 2))]
              dsimp only [U]; ring
        _ = _ := by ring
    have hR2 : 2 * (X * E4 ^ 4 * E12 ^ 4 * Ring.inverse (E2 ^ 5 * E6 ^ 5) *
          (X ^ 2 * E8 ^ 5 * E48 ^ 2 * Ring.inverse V)) =
        (E8 ^ 5 * Ring.inverse (E2 ^ 5 * E16 ^ 2)) *
          (2 * (X ^ 3 * E12 ^ 2 * E48 ^ 2 * Ring.inverse (E6 ^ 5 * E24))) := by
      have huB := ((hu2.pow 5).mul (hu16.pow 2)).mul ((hu6.pow 5).mul hu24)
      refine ((hu26_5.mul huV).mul huB).mul_right_cancel ?_
      calc _ = 2 * (X ^ 3 * E4 ^ 4 * E8 ^ 5 * E12 ^ 4 * E48 ^ 2) *
              ((Ring.inverse (E2 ^ 5 * E6 ^ 5) * (E2 ^ 5 * E6 ^ 5)) *
                (Ring.inverse V * V)) * (E2 ^ 5 * E16 ^ 2 * (E6 ^ 5 * E24)) := by ring
        _ = 2 * (X ^ 3 * E8 ^ 5 * E12 ^ 2 * E48 ^ 2) *
              ((Ring.inverse (E2 ^ 5 * E16 ^ 2) * (E2 ^ 5 * E16 ^ 2)) *
                (Ring.inverse (E6 ^ 5 * E24) * (E6 ^ 5 * E24))) *
              (E2 ^ 5 * E6 ^ 5 * V) := by
              rw [Ring.inverse_mul_cancel _ hu26_5, Ring.inverse_mul_cancel _ huV,
                Ring.inverse_mul_cancel _ ((hu2.pow 5).mul (hu16.pow 2)),
                Ring.inverse_mul_cancel _ ((hu6.pow 5).mul hu24)]
              dsimp only [V]; ring
        _ = _ := by ring
    rw [hL_eq, mul_add, mul_add] at hmul
    rw [hmul, hR1, hR2, add_comm]
  rw [hprod_inv, h1sq]
  have h3sq' : Ring.inverse (E3 ^ 2) =
      E24 ^ 5 * Ring.inverse (E6 ^ 5 * E48 ^ 2) +
        2 * (X ^ 3 * E12 ^ 2 * E48 ^ 2 * Ring.inverse (E6 ^ 5 * E24)) := by
    dsimp only [E3, E6, E12, E24, E48]
    simpa only [mul_assoc] using h3sq
  rw [h3sq']
  calc (E8 ^ 5 * Ring.inverse (E2 ^ 5 * E16 ^ 2) +
          2 * (X * E4 ^ 2 * E16 ^ 2 * Ring.inverse (E2 ^ 5 * E8))) *
        (E24 ^ 5 * Ring.inverse (E6 ^ 5 * E48 ^ 2) +
          2 * (X ^ 3 * E12 ^ 2 * E48 ^ 2 * Ring.inverse (E6 ^ 5 * E24)))
      = (E8 ^ 5 * Ring.inverse (E2 ^ 5 * E16 ^ 2)) *
            (E24 ^ 5 * Ring.inverse (E6 ^ 5 * E48 ^ 2)) +
          ((E8 ^ 5 * Ring.inverse (E2 ^ 5 * E16 ^ 2)) *
              (2 * (X ^ 3 * E12 ^ 2 * E48 ^ 2 * Ring.inverse (E6 ^ 5 * E24))) +
            (2 * (X * E4 ^ 2 * E16 ^ 2 * Ring.inverse (E2 ^ 5 * E8))) *
              (E24 ^ 5 * Ring.inverse (E6 ^ 5 * E48 ^ 2))) +
          (2 * (X * E4 ^ 2 * E16 ^ 2 * Ring.inverse (E2 ^ 5 * E8))) *
            (2 * (X ^ 3 * E12 ^ 2 * E48 ^ 2 * Ring.inverse (E6 ^ 5 * E24))) := by ring
    _ = _ := by rw [hA1A3, hcross, hB1B3]

/-- Counterexample showing the literal Eq. (2.15) third numerator `f_{16}^4` (source line
255) fails at `q^{20}`: the cleared-denominator polynomials have `q^{20}`-coefficients
`-551 ≠ -559` (corresponding to `67948 ≠ 67940` in the uncleared Eq. (2.15)). -/
theorem inv_sq_mul_expand_three_sq_literal_false :
    ∃ n : ℕ,
      (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 6 *
          expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 6 *
          expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) *
          expand 16 (NeZero.ne 16) (pentagonalSeries ℤ) ^ 2 *
          expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) *
          expand 48 (NeZero.ne 48) (pentagonalSeries ℤ) ^ 2).coeff n ≠
        (pentagonalSeries ℤ ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 2 *
          (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
              expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
              expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) ^ 6 *
              expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) ^ 6 +
            2 * (X * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 4 *
              expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) *
              expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 4 *
              expand 16 (NeZero.ne 16) (pentagonalSeries ℤ) ^ 2 *
              expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) *
              expand 48 (NeZero.ne 48) (pentagonalSeries ℤ) ^ 2) +
            4 * (X ^ 4 * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
              expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 *
              expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
              expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 2 *
              expand 16 (NeZero.ne 16) (pentagonalSeries ℤ) ^ 6 *
              expand 48 (NeZero.ne 48) (pentagonalSeries ℤ) ^ 4))).coeff n := by
  refine ⟨20, ?_⟩
  simp only [← pser_def]
  let E1 := pentagonalSeries ℤ
  let E2 := pser ℤ 2; let E3 := pser ℤ 3; let E4 := pser ℤ 4
  let E6 := pser ℤ 6; let E8 := pser ℤ 8; let E12 := pser ℤ 12
  let E16 := pser ℤ 16; let E24 := pser ℤ 24; let E48 := pser ℤ 48
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries ℤ
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu3 : IsUnit E3 := isUnit_pser 3
  have hu6 : IsUnit E6 := isUnit_pser 6; have hu8 : IsUnit E8 := isUnit_pser 8
  have hu16 : IsUnit E16 := isUnit_pser 16; have hu24 : IsUnit E24 := isUnit_pser 24
  have hu48 : IsUnit E48 := isUnit_pser 48
  have hrep := ringInverse_sq_mul_expand_three_sq_dissect_two ℤ
  simp only [← pser_def] at hrep
  have hclr : E2 ^ 6 * E6 ^ 6 * E8 * E16 ^ 2 * E24 * E48 ^ 2 =
      E1 ^ 2 * E3 ^ 2 *
        (E2 * E6 * E8 ^ 6 * E24 ^ 6 +
          2 * (X * E4 ^ 4 * E8 * E12 ^ 4 * E16 ^ 2 * E24 * E48 ^ 2) +
          4 * (X ^ 4 * E2 * E4 ^ 2 * E6 * E12 ^ 2 * E16 ^ 4 * E48 ^ 4)) := by
    have hmul := congrArg (fun z ↦ E1 ^ 2 * E3 ^ 2 *
        (E2 ^ 6 * E6 ^ 6 * E8 * E16 ^ 2 * E24 * E48 ^ 2) * z) hrep
    have hu13 : IsUnit (E1 ^ 2 * E3 ^ 2) := (hu1.pow 2).mul (hu3.pow 2)
    have huA : IsUnit (E2 ^ 5 * E6 ^ 5 * E16 ^ 2 * E48 ^ 2) :=
      (((hu2.pow 5).mul (hu6.pow 5)).mul (hu16.pow 2)).mul (hu48.pow 2)
    have huB : IsUnit (E2 ^ 6 * E6 ^ 6) := (hu2.pow 6).mul (hu6.pow 6)
    have huC : IsUnit (E2 ^ 5 * E6 ^ 5 * E8 * E24) :=
      (((hu2.pow 5).mul (hu6.pow 5)).mul hu8).mul hu24
    have hL : E1 ^ 2 * E3 ^ 2 * (E2 ^ 6 * E6 ^ 6 * E8 * E16 ^ 2 * E24 * E48 ^ 2) *
          Ring.inverse (E1 ^ 2 * E3 ^ 2) =
        E2 ^ 6 * E6 ^ 6 * E8 * E16 ^ 2 * E24 * E48 ^ 2 := by
      calc _ = (E1 ^ 2 * E3 ^ 2 * Ring.inverse (E1 ^ 2 * E3 ^ 2)) *
              (E2 ^ 6 * E6 ^ 6 * E8 * E16 ^ 2 * E24 * E48 ^ 2) := by ring
        _ = _ := by rw [Ring.mul_inverse_cancel _ hu13, one_mul]
    rw [hL, mul_add, mul_add] at hmul
    rw [hmul]
    calc E1 ^ 2 * E3 ^ 2 * (E2 ^ 6 * E6 ^ 6 * E8 * E16 ^ 2 * E24 * E48 ^ 2) *
            (E8 ^ 5 * E24 ^ 5 * Ring.inverse (E2 ^ 5 * E6 ^ 5 * E16 ^ 2 * E48 ^ 2)) +
          E1 ^ 2 * E3 ^ 2 * (E2 ^ 6 * E6 ^ 6 * E8 * E16 ^ 2 * E24 * E48 ^ 2) *
            (2 * (X * E4 ^ 4 * E12 ^ 4 * Ring.inverse (E2 ^ 6 * E6 ^ 6))) +
          E1 ^ 2 * E3 ^ 2 * (E2 ^ 6 * E6 ^ 6 * E8 * E16 ^ 2 * E24 * E48 ^ 2) *
            (4 * (X ^ 4 * E4 ^ 2 * E12 ^ 2 * E16 ^ 2 * E48 ^ 2 *
              Ring.inverse (E2 ^ 5 * E6 ^ 5 * E8 * E24)))
        = E1 ^ 2 * E3 ^ 2 *
            (E2 * E6 * E8 ^ 6 * E24 ^ 6 *
                ((E2 ^ 5 * E6 ^ 5 * E16 ^ 2 * E48 ^ 2) *
                  Ring.inverse (E2 ^ 5 * E6 ^ 5 * E16 ^ 2 * E48 ^ 2)) +
              2 * (X * E4 ^ 4 * E8 * E12 ^ 4 * E16 ^ 2 * E24 * E48 ^ 2) *
                ((E2 ^ 6 * E6 ^ 6) * Ring.inverse (E2 ^ 6 * E6 ^ 6)) +
              4 * (X ^ 4 * E2 * E4 ^ 2 * E6 * E12 ^ 2 * E16 ^ 4 * E48 ^ 4) *
                ((E2 ^ 5 * E6 ^ 5 * E8 * E24) *
                  Ring.inverse (E2 ^ 5 * E6 ^ 5 * E8 * E24))) := by ring
      _ = _ := by
            rw [Ring.mul_inverse_cancel _ huA, Ring.mul_inverse_cancel _ huB,
              Ring.mul_inverse_cancel _ huC, mul_one, mul_one, mul_one]
  intro heq
  have hdiff :
      (E1 ^ 2 * E3 ^ 2 * (4 * (X ^ 4 * E2 * E4 ^ 2 * E6 * E12 ^ 2 * E16 ^ 4 * E48 ^ 4 *
        (E16 ^ 2 - 1)))).coeff 20 = 0 := by
    have hzero : E1 ^ 2 * E3 ^ 2 * (4 * (X ^ 4 * E2 * E4 ^ 2 * E6 * E12 ^ 2 * E16 ^ 4 * E48 ^ 4 *
          (E16 ^ 2 - 1))) =
        E1 ^ 2 * E3 ^ 2 * (E2 * E6 * E8 ^ 6 * E24 ^ 6 +
            2 * (X * E4 ^ 4 * E8 * E12 ^ 4 * E16 ^ 2 * E24 * E48 ^ 2) +
            4 * (X ^ 4 * E2 * E4 ^ 2 * E6 * E12 ^ 2 * E16 ^ 6 * E48 ^ 4)) -
          E2 ^ 6 * E6 ^ 6 * E8 * E16 ^ 2 * E24 * E48 ^ 2 := by
      rw [hclr]; ring
    have hcoeff := congrArg (PowerSeries.coeff 20) hzero
    rw [map_sub, ← heq, sub_self] at hcoeff
    exact hcoeff
  have hE16_eq : E16 ^ 2 - 1 = expand 16 (NeZero.ne 16) (E1 ^ 2 - 1) := by
    simp only [E16, E1, pser_def, map_sub, map_pow, map_one]
  have hE16 : (X : ℤ⟦X⟧) ^ 16 ∣ E16 ^ 2 - 1 := by
    have hX : (X : ℤ⟦X⟧) ∣ E1 ^ 2 - 1 := by
      rw [PowerSeries.X_dvd_iff, map_sub, map_pow, map_one,
        PowerSeries.constantCoeff_pentagonalSeries]
      norm_num
    obtain ⟨q, hq⟩ := hX
    refine ⟨expand 16 (NeZero.ne 16) q, ?_⟩
    rw [hE16_eq, hq, map_mul, PowerSeries.expand_X]
  have h17_one : ∀ (f : ℤ⟦X⟧), (X : ℤ⟦X⟧) ∣ f - 1 →
      ∀ {g : ℤ⟦X⟧}, (X : ℤ⟦X⟧) ^ 16 ∣ g → (X : ℤ⟦X⟧) ^ 17 ∣ f * g - g := by
    intro f ⟨q, hq⟩ g ⟨r, hr⟩
    refine ⟨q * r, ?_⟩
    have hf1 : f = 1 + X * q := by linear_combination hq
    rw [hf1, hr]; ring
  have hprod_cc : PowerSeries.constantCoeff
      (E1 ^ 2 * E3 ^ 2 * (E2 * E4 ^ 2 * E6 * E12 ^ 2 * E16 ^ 4 * E48 ^ 4)) = 1 := by
    rw [map_mul, map_mul, map_pow, map_pow, PowerSeries.constantCoeff_pentagonalSeries,
      constantCoeff_pser 3, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      map_pow, map_pow, constantCoeff_pser 2, constantCoeff_pser 4, constantCoeff_pser 6,
      constantCoeff_pser 12, constantCoeff_pser 16, constantCoeff_pser 48]
    norm_num
  have hcc1 : (X : ℤ⟦X⟧) ∣
      (E1 ^ 2 * E3 ^ 2 * (E2 * E4 ^ 2 * E6 * E12 ^ 2 * E16 ^ 4 * E48 ^ 4)) - 1 := by
    rw [PowerSeries.X_dvd_iff, map_sub, map_one, hprod_cc, sub_self]
  have h17 : (X : ℤ⟦X⟧) ^ 17 ∣
      (E1 ^ 2 * E3 ^ 2 * (E2 * E4 ^ 2 * E6 * E12 ^ 2 * E16 ^ 4 * E48 ^ 4)) * (E16 ^ 2 - 1) -
        (E16 ^ 2 - 1) :=
    h17_one _ hcc1 hE16
  have hE1_0 : E1.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact PowerSeries.constantCoeff_pentagonalSeries ℤ
  have hE1_1 : E1.coeff 1 = -1 := by
    have h := PowerSeries.coeff_pentagonalSeries_pentagonal (R := ℤ) 1
    simpa [pentagonal_def] using h
  have hE16_c4 : (E16 ^ 2 - 1).coeff 16 = -2 := by
    change (E16 ^ 2 - 1).coeff (16 * 1) = -2
    rw [hE16_eq, PowerSeries.coeff_expand_mul, map_sub,
      PowerSeries.coeff_one, ite_eq_right one_ne_zero, sub_zero, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, hE1_0, hE1_1]; norm_num
  have h20 : (E1 ^ 2 * E3 ^ 2 * (4 * (X ^ 4 * E2 * E4 ^ 2 * E6 * E12 ^ 2 * E16 ^ 4 * E48 ^ 4 *
      (E16 ^ 2 - 1)))).coeff 20 = -8 := by
    have hrew : E1 ^ 2 * E3 ^ 2 * (4 * (X ^ 4 * E2 * E4 ^ 2 * E6 * E12 ^ 2 * E16 ^ 4 * E48 ^ 4 *
          (E16 ^ 2 - 1))) =
        4 * (X ^ 4 * ((E1 ^ 2 * E3 ^ 2 * (E2 * E4 ^ 2 * E6 * E12 ^ 2 * E16 ^ 4 * E48 ^ 4)) *
            (E16 ^ 2 - 1) - (E16 ^ 2 - 1)) + X ^ 4 * (E16 ^ 2 - 1)) := by ring
    obtain ⟨w, hw⟩ := h17
    rw [hrew, hw, show (X : ℤ⟦X⟧) ^ 4 * (X ^ 17 * w) = X ^ 21 * w by ring,
      show (4 : ℤ⟦X⟧) = C 4 by rfl, PowerSeries.coeff_C_mul, map_add,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide : ¬ 21 ≤ 20), zero_add,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by decide : 4 ≤ 20), show 20 - 4 = 16 by rfl,
      hE16_c4]
    norm_num
  rw [h20] at hdiff; contradiction

end ExtendedTwoDissections

end Papers.arxiv_2508_16346
