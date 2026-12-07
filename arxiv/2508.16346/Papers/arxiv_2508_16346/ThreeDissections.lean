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

public import Papers.arxiv_2508_16346.TwoDissectionsExtended
public import PaperLib.NumberTheory.QSeries.ThetaDissection

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# 3-Dissection Identities (Eq. (2.16) through Eq. (2.21))

Formalization of Ramanujan's $\varphi$ and $\psi$ Euler-product expressions and the $3$-dissection
identities (Eq. (2.16), Eq. (2.17), Eq. (2.18), Eq. (2.20), and
Eq. (2.21)) from Section 2 of K. C. Ajeyakashi, H. S. Sumanth Bharadwaj, and
S. Chandankumar, *Extending Recent Congruence Results on $t$-Schur Overpartitions*
(`arXiv:2508.16346v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_16346.ramanujanF_X_X`,
  `Papers.arxiv_2508_16346.ramanujanPhi_eq_euler_ringInverse`,
  `Papers.arxiv_2508_16346.ramanujanPsi_eq_euler_ringInverse`.
- `Papers.arxiv_2508_16346.pentagonalSeries_sq_mul_inv_expand_two_dissect_three`
  (Eq. (2.17)),
  `Papers.arxiv_2508_16346.rescale_neg_one_ramanujanPhi_dissect_three`,
  `Papers.arxiv_2508_16346.ramanujanPhi_dissect_three`,
  `Papers.arxiv_2508_16346.pentagonalSeries_mul_expand_two_dissect_three` (Eq. (2.18)),
  `Papers.arxiv_2508_16346.expand_two_mul_inv_sq_dissect_three` (Eq. (2.16)),
  `Papers.arxiv_2508_16346.expand_two_cube_mul_inv_cube_dissect_three` (Eq. (2.20)),
  `Papers.arxiv_2508_16346.expand_four_mul_inv_dissect_three` (Eq. (2.21)).

## Source correspondence

- `t-_Schur_Overpartions.tex`: Section 2 (`Preliminaries`,
  lines 177–180 and 271–299).

## Formalization Notes

None.
-/

public section

open QAnalogue
open PowerSeries (X C expand rescale dissect pentagonalSeries ramanujanPhi ramanujanPsi)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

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

private lemma rescale_neg_one_pser_even {R : Type*} [CommRing R] (k : ℕ) [NeZero k]
    (hk : Even k) : rescale (-1 : R) (pser R k) = pser R k := by
  rw [pser_def, rescale_neg_one_expand_even (NeZero.ne k) hk]

private lemma rescale_neg_one_expand_three_mul (R : Type*) [CommRing R] :
    rescale (-1 : R) (pser R 3) * pser R 3 * pser R 12 = pser R 6 ^ 3 := by
  simpa only [← pser_def] using
    rescale_neg_one_expand_odd_mul (R := R) (show Odd 3 by decide) (NeZero.ne 3)

private lemma rescale_neg_one_expand_nine_mul (R : Type*) [CommRing R] :
    rescale (-1 : R) (pser R 9) * pser R 9 * pser R 36 = pser R 18 ^ 3 := by
  simpa only [← pser_def] using
    rescale_neg_one_expand_odd_mul (R := R) (show Odd 9 by decide) (NeZero.ne 9)

private lemma lift_int_eq_ext {R : Type*} [CommRing R] {f g : ℤ⟦X⟧} (h : f = g) :
    PowerSeries.map (Int.castRingHom R) f = PowerSeries.map (Int.castRingHom R) g :=
  congrArg _ h

private lemma map_pentagonal_hom_ext {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (pentagonalSeries R) = pentagonalSeries S :=
  map_pentagonalSeries_hom φ

private lemma constantCoeff_pser {R : Type*} [CommRing R] (k : ℕ) [NeZero k] :
    PowerSeries.constantCoeff (pser R k) = 1 := by
  rw [pser_def, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]

private lemma cc_inv_of_cc_one {R : Type*} [CommRing R] {u : R⟦X⟧} (hu : IsUnit u)
    (hcu : PowerSeries.constantCoeff u = 1) : PowerSeries.constantCoeff (Ring.inverse u) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one, hcu, one_mul] at h; exact h

private lemma eq_ringInverse_mul_of_mul_eq {R : Type*} [CommRing R] {a b c : R⟦X⟧}
    (hb : IsUnit b) (h : a * b = c) : a = c * Ring.inverse b := by
  calc a = a * (b * Ring.inverse b) := by rw [Ring.mul_inverse_cancel _ hb, mul_one]
    _ = (a * b) * Ring.inverse b := (mul_assoc a b _).symm
    _ = c * Ring.inverse b := by rw [h]

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

/-! ### Classical Theta-Function Expressions -/

section ThetaDefs

/-- Ramanujan's `φ(q) = f(q, q)` (`\varphi(q) := f(q, q)` in Section 2, line 178). -/
theorem ramanujanF_X_X (R : Type*) [CommRing R] :
    ramanujanF (X : R⟦X⟧) X = ramanujanPhi R := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [ramanujanF_eq_tsum (by simp) (by simp), PowerSeries.ramanujanPhi_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_add, Int.natAbs_natCast]
    congr 1; rcases m with _ | r
    · simp
    · have h1 := two_mul_tri_nat (r + 1); have h2 := two_mul_tri_nat r
      rw [Nat.add_sub_cancel, Nat.mul_comm (r + 1) r]
      zify at h1 h2 ⊢; linarith [show (r + 1) * (r + 1) = (r + 1 : ℤ) ^ 2 by ring]
  | negSucc m =>
    rw [jacobiTerm_negSucc, ← pow_add, Int.natAbs_negSucc]
    congr 1
    have h1 := two_mul_tri_nat m; have h2 := two_mul_tri_nat (m + 1)
    rw [show m + 2 = m + 1 + 1 by rfl]
    zify at h1 h2 ⊢; linarith

/-- Euler-product expression `φ(q) = f_2^5 / (f_1^2 f_4^2)` (Section 2, line 178). -/
theorem ramanujanPhi_eq_euler_ringInverse (R : Type*) [CommRing R] :
    ramanujanPhi R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
        Ring.inverse (pentagonalSeries R ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2) := by
  have hu := ((PowerSeries.isUnit_pentagonalSeries R).pow 2).mul (isUnit_expand_E_pow (R := R) 4 2)
  refine eq_ringInverse_mul_of_mul_eq hu ?_
  rw [← mul_assoc]
  exact PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq

/-- Euler-product expression `ψ(q) = f_2^2 / f_1` (Section 2, line 179). -/
theorem ramanujanPsi_eq_euler_ringInverse (R : Type*) [CommRing R] :
    ramanujanPsi R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 * Ring.inverse (pentagonalSeries R) := by
  refine eq_ringInverse_mul_of_mul_eq (PowerSeries.isUnit_pentagonalSeries R) ?_
  rw [mul_comm]; exact PowerSeries.pentagonalSeries_mul_ramanujanPsi

end ThetaDefs

/-! ### `3`-Dissection Identities (Eq. (2.17) through Eq. (2.21)) -/

section ThreeDissections

/-- `3`-dissection Eq. (2.17) for `f_1^2 / f_2`:
`f_1^2 f_2^{-1} = f_9^2 f_{18}^{-1} - 2 X f_3 f_{18}^2 (f_6 f_9)^{-1}`. -/
theorem pentagonalSeries_sq_mul_inv_expand_two_dissect_three (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) -
        2 * (X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R))) := by
  simp only [← pser_def]
  have h := PowerSeries.pentagonalSeries_sq_mul_expand_three_dissect (R := R)
  simp only [← pser_def, two_smul] at h
  have h2 : pentagonalSeries R ^ 2 * pser R 6 * pser R 9 * pser R 18 =
      pser R 2 * pser R 6 * pser R 9 ^ 3 - 2 * (X * pser R 2 * pser R 3 * pser R 18 ^ 3) := by
    rw [h]; ring
  have hu2 : IsUnit (pser R 2) := isUnit_pser 2
  have hu18 : IsUnit (pser R 18) := isUnit_pser 18
  have hu69 : IsUnit (pser R 6 * pser R 9) := (isUnit_pser 6).mul (isUnit_pser 9)
  refine (hu2.mul (hu18.mul hu69)).mul_right_cancel ?_
  calc pentagonalSeries R ^ 2 * Ring.inverse (pser R 2) *
        (pser R 2 * (pser R 18 * (pser R 6 * pser R 9)))
      = (pentagonalSeries R ^ 2 * pser R 6 * pser R 9 * pser R 18) *
          (Ring.inverse (pser R 2) * pser R 2) := by ring
    _ = pser R 2 * pser R 6 * pser R 9 ^ 3 - 2 * (X * pser R 2 * pser R 3 * pser R 18 ^ 3) := by
          rw [Ring.inverse_mul_cancel _ hu2, mul_one, h2]
    _ = pser R 2 * (pser R 9 ^ 2 * (Ring.inverse (pser R 18) * pser R 18) * (pser R 6 * pser R 9) -
          2 * (X * pser R 3 * pser R 18 ^ 2 *
            (Ring.inverse (pser R 6 * pser R 9) * (pser R 6 * pser R 9)) * pser R 18)) := by
          rw [Ring.inverse_mul_cancel _ hu18, Ring.inverse_mul_cancel _ hu69]; ring
    _ = _ := by ring

/-- `3`-dissection of `φ(-q)` (`rescale (-1) (ramanujanPhi R)`), noted after Eq. (2.17). -/
theorem rescale_neg_one_ramanujanPhi_dissect_three (R : Type*) [CommRing R] :
    rescale (-1 : R) (ramanujanPhi R) =
      expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) -
        2 * (X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R))) := by
  have hu2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) := isUnit_expand_E 2
  rw [← pentagonalSeries_sq_mul_inv_expand_two_dissect_three]
  exact eq_ringInverse_mul_of_mul_eq hu2 (rescale_neg_one_ramanujanPhi_mul_expand_two R)

/-- `3`-dissection of `φ(q)`:
`φ(q) = f_{18}^5 (f_9^2 f_{36}^2)^{-1} + 2 X f_6^2 f_9 f_{36} (f_3 f_{12} f_{18})^{-1}`. -/
theorem ramanujanPhi_dissect_three (R : Type*) [CommRing R] :
    ramanujanPhi R =
      expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
            expand 36 (NeZero.ne 36) (pentagonalSeries R) ^ 2) +
        2 * (X * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) *
          expand 36 (NeZero.ne 36) (pentagonalSeries R) *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R))) := by
  simp only [← pser_def]
  have h := congrArg (rescale (-1 : R))
    (PowerSeries.rescale_neg_one_ramanujanPhi_three_dissect (R := R))
  simp only [← pser_def, two_smul, map_sub, map_add, map_mul, map_pow, PowerSeries.rescale_X,
    map_neg, map_one, neg_one_mul] at h
  have hrr : rescale (-1 : R) (rescale (-1 : R) (ramanujanPhi R)) = ramanujanPhi R := by
    ext n; simp [PowerSeries.coeff_rescale]
  rw [hrr, rescale_neg_one_pser_even 6 (by decide), rescale_neg_one_pser_even 18 (by decide)] at h
  let N3 := rescale (-1 : R) (pser R 3)
  let N9 := rescale (-1 : R) (pser R 9)
  have h3 : N3 * pser R 3 * pser R 12 = pser R 6 ^ 3 := rescale_neg_one_expand_three_mul R
  have h9 : N9 * pser R 9 * pser R 36 = pser R 18 ^ 3 := rescale_neg_one_expand_nine_mul R
  have hclr : ramanujanPhi R * pser R 6 * N9 * pser R 18 =
      pser R 6 * N9 ^ 3 + 2 * (X * N3 * pser R 18 ^ 3) := by
    dsimp only [N3, N9]; linear_combination h
  have hmul := congrArg (· * (pser R 3 * pser R 9 ^ 3 * pser R 12 * pser R 36 ^ 3)) hclr
  have hL : ramanujanPhi R * pser R 6 * N9 * pser R 18 *
        (pser R 3 * pser R 9 ^ 3 * pser R 12 * pser R 36 ^ 3) =
      ramanujanPhi R * ((pser R 9 ^ 2 * pser R 36 ^ 2) * (pser R 3 * pser R 12 * pser R 18)) *
        (pser R 6 * pser R 18 ^ 3) := by
    calc _ = ramanujanPhi R * pser R 6 * (N9 * pser R 9 * pser R 36) *
          pser R 9 ^ 2 * pser R 18 * pser R 36 ^ 2 * pser R 3 * pser R 12 := by ring
      _ = _ := by rw [h9]; ring
  have hR : (pser R 6 * N9 ^ 3 + 2 * (X * N3 * pser R 18 ^ 3)) *
        (pser R 3 * pser R 9 ^ 3 * pser R 12 * pser R 36 ^ 3) =
      (pser R 18 ^ 5 * (pser R 3 * pser R 12 * pser R 18) +
        2 * (X * pser R 6 ^ 2 * pser R 9 * pser R 36) * (pser R 9 ^ 2 * pser R 36 ^ 2)) *
        (pser R 6 * pser R 18 ^ 3) := by
    calc _ = pser R 6 * (N9 * pser R 9 * pser R 36) ^ 3 * pser R 3 * pser R 12 +
          2 * (X * (N3 * pser R 3 * pser R 12) * pser R 9 ^ 3 * pser R 18 ^ 3 *
            pser R 36 ^ 3) := by ring
      _ = pser R 6 * pser R 18 ^ 9 * pser R 3 * pser R 12 +
          2 * (X * pser R 6 ^ 3 * pser R 9 ^ 3 * pser R 18 ^ 3 * pser R 36 ^ 3) := by
            rw [h3, h9]; ring
      _ = _ := by ring
  rw [hL, hR] at hmul
  have huC : IsUnit (pser R 6 * pser R 18 ^ 3) := (isUnit_pser 6).mul ((isUnit_pser 18).pow 3)
  have huA : IsUnit (pser R 9 ^ 2 * pser R 36 ^ 2) :=
    ((isUnit_pser 9).pow 2).mul ((isUnit_pser 36).pow 2)
  have huB : IsUnit (pser R 3 * pser R 12 * pser R 18) :=
    ((isUnit_pser 3).mul (isUnit_pser 12)).mul (isUnit_pser 18)
  have hmain := mul_ringInverse_eq_add_ringInverse (N := ramanujanPhi R) (U := (1 : R⟦X⟧))
    (A := pser R 18 ^ 5) (C := 2 * (X * pser R 6 ^ 2 * pser R 9 * pser R 36))
    isUnit_one huA huB (by rw [one_mul]; exact huC.mul_right_cancel hmul)
  simpa only [Ring.inverse_one, mul_one, mul_assoc] using hmain

/-- `3`-dissection Eq. (2.18) for `f_1 f_2`:
`f_1 f_2 = f_6 f_9^4 (f_3 f_{18}^2)^{-1} - X f_9 f_{18} - 2 X^2 f_3 f_{18}^4 (f_6 f_9^2)^{-1}`. -/
theorem pentagonalSeries_mul_expand_two_dissect_three (R : Type*) [CommRing R] :
    pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 4 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2) -
        X * expand 9 (NeZero.ne 9) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) -
        2 * (X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 4 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2)) := by
  have hphi := pentagonalSeries_sq_mul_inv_expand_two_dissect_three R
  have hpsi := ramanujanPsi_dissect_three_eq R
  rw [ramanujanPsi_eq_euler_ringInverse] at hpsi
  simp only [← pser_def] at hphi hpsi ⊢
  have hu1 : IsUnit (pentagonalSeries R) := PowerSeries.isUnit_pentagonalSeries R
  have hu2 : IsUnit (pser R 2) := isUnit_pser 2
  have hu3 : IsUnit (pser R 3) := isUnit_pser 3
  have hu6 : IsUnit (pser R 6) := isUnit_pser 6
  have hu9 : IsUnit (pser R 9) := isUnit_pser 9
  have hu18 : IsUnit (pser R 18) := isUnit_pser 18
  have hprod : pentagonalSeries R * pser R 2 =
      (pentagonalSeries R ^ 2 * Ring.inverse (pser R 2)) *
        (pser R 2 ^ 2 * Ring.inverse (pentagonalSeries R)) := by
    refine (hu1.mul hu2).mul_right_cancel ?_
    calc pentagonalSeries R * pser R 2 * (pentagonalSeries R * pser R 2)
        = (pentagonalSeries R ^ 2 * (Ring.inverse (pser R 2) * pser R 2)) *
            (pser R 2 ^ 2 * (Ring.inverse (pentagonalSeries R) * pentagonalSeries R)) := by
            rw [Ring.inverse_mul_cancel _ hu2, Ring.inverse_mul_cancel _ hu1]; ring
      _ = _ := by ring
  let A0 := pser R 9 ^ 2 * Ring.inverse (pser R 18)
  let A1 := pser R 3 * pser R 18 ^ 2 * Ring.inverse (pser R 6 * pser R 9)
  let B0 := pser R 6 * pser R 9 ^ 2 * Ring.inverse (pser R 3 * pser R 18)
  let B1 := pser R 18 ^ 2 * Ring.inverse (pser R 9)
  have hT0 : A0 * B0 = pser R 6 * pser R 9 ^ 4 * Ring.inverse (pser R 3 * pser R 18 ^ 2) := by
    have huA := hu18.mul (hu3.mul hu18)
    have huB := hu3.mul (hu18.pow 2)
    refine (huA.mul huB).mul_right_cancel ?_
    calc A0 * B0 * (pser R 18 * (pser R 3 * pser R 18) * (pser R 3 * pser R 18 ^ 2))
        = (pser R 6 * pser R 9 ^ 4) *
            ((Ring.inverse (pser R 18) * pser R 18) *
              (Ring.inverse (pser R 3 * pser R 18) * (pser R 3 * pser R 18))) *
            (pser R 3 * pser R 18 ^ 2) := by dsimp only [A0, B0]; ring
      _ = (pser R 6 * pser R 9 ^ 4) *
            (Ring.inverse (pser R 3 * pser R 18 ^ 2) * (pser R 3 * pser R 18 ^ 2)) *
            (pser R 18 * (pser R 3 * pser R 18)) := by
            rw [Ring.inverse_mul_cancel _ hu18, Ring.inverse_mul_cancel _ (hu3.mul hu18),
              Ring.inverse_mul_cancel _ huB]; ring
      _ = _ := by ring
  have hA0B1 : A0 * B1 = pser R 9 * pser R 18 := by
    refine (hu18.mul hu9).mul_right_cancel ?_
    calc A0 * B1 * (pser R 18 * pser R 9)
        = (pser R 9 ^ 2 * pser R 18 ^ 2) *
            ((Ring.inverse (pser R 18) * pser R 18) * (Ring.inverse (pser R 9) * pser R 9)) := by
            dsimp only [A0, B1]; ring
      _ = _ := by rw [Ring.inverse_mul_cancel _ hu18, Ring.inverse_mul_cancel _ hu9]; ring
  have hA1B0 : A1 * B0 = pser R 9 * pser R 18 := by
    refine ((hu6.mul hu9).mul (hu3.mul hu18)).mul_right_cancel ?_
    calc A1 * B0 * ((pser R 6 * pser R 9) * (pser R 3 * pser R 18))
        = (pser R 3 * pser R 6 * pser R 9 ^ 2 * pser R 18 ^ 2) *
            ((Ring.inverse (pser R 6 * pser R 9) * (pser R 6 * pser R 9)) *
              (Ring.inverse (pser R 3 * pser R 18) * (pser R 3 * pser R 18))) := by
            dsimp only [A1, B0]; ring
      _ = _ := by
            rw [Ring.inverse_mul_cancel _ (hu6.mul hu9),
              Ring.inverse_mul_cancel _ (hu3.mul hu18)]; ring
  have hT2 : A1 * B1 = pser R 3 * pser R 18 ^ 4 * Ring.inverse (pser R 6 * pser R 9 ^ 2) := by
    have huA := (hu6.mul hu9).mul hu9
    have huB := hu6.mul (hu9.pow 2)
    refine (huA.mul huB).mul_right_cancel ?_
    calc A1 * B1 * ((pser R 6 * pser R 9) * pser R 9 * (pser R 6 * pser R 9 ^ 2))
        = (pser R 3 * pser R 18 ^ 4) *
            ((Ring.inverse (pser R 6 * pser R 9) * (pser R 6 * pser R 9)) *
              (Ring.inverse (pser R 9) * pser R 9)) * (pser R 6 * pser R 9 ^ 2) := by
            dsimp only [A1, B1]; ring
      _ = (pser R 3 * pser R 18 ^ 4) *
            (Ring.inverse (pser R 6 * pser R 9 ^ 2) * (pser R 6 * pser R 9 ^ 2)) *
            ((pser R 6 * pser R 9) * pser R 9) := by
            rw [Ring.inverse_mul_cancel _ (hu6.mul hu9), Ring.inverse_mul_cancel _ hu9,
              Ring.inverse_mul_cancel _ huB]; ring
      _ = _ := by ring
  rw [hprod, hphi, hpsi]
  calc (pser R 9 ^ 2 * Ring.inverse (pser R 18) -
          2 * (X * pser R 3 * pser R 18 ^ 2 * Ring.inverse (pser R 6 * pser R 9))) *
        (pser R 6 * pser R 9 ^ 2 * Ring.inverse (pser R 3 * pser R 18) +
          X * pser R 18 ^ 2 * Ring.inverse (pser R 9))
      = A0 * B0 + X * (A0 * B1 - 2 * (A1 * B0)) - 2 * (X ^ 2 * (A1 * B1)) := by
          dsimp only [A0, A1, B0, B1]; ring
    _ = pser R 6 * pser R 9 ^ 4 * Ring.inverse (pser R 3 * pser R 18 ^ 2) -
          X * pser R 9 * pser R 18 -
          2 * (X ^ 2 * pser R 3 * pser R 18 ^ 4 * Ring.inverse (pser R 6 * pser R 9 ^ 2)) := by
          rw [hT0, hA0B1, hA1B0, hT2]; ring

private lemma cubic_euler_identity_int :
    expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 9 -
      8 * (X * pentagonalSeries ℤ ^ 3 * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
        expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 9) =
      pentagonalSeries ℤ ^ 8 * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) *
        expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 4 := by
  let P : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.X + 1
  have hd1 : (Polynomial.X + 1 : Polynomial ℤ).degree ≤ 1 :=
    (Polynomial.degree_add_le _ _).trans
      (max_le Polynomial.degree_X_le (Polynomial.degree_one_le.trans (by norm_num)))
  have hd2 : (Polynomial.X ^ 2 : Polynomial ℤ).degree = 2 := Polynomial.degree_X_pow 2
  have hdeg_lt :
      (Polynomial.X + 1 : Polynomial ℤ).degree < (Polynomial.X ^ 2 : Polynomial ℤ).degree :=
    hd1.trans_lt (by rw [hd2]; norm_num)
  have hP_monic : P.Monic := by
    rw [show P = Polynomial.X ^ 2 + (Polynomial.X + 1) by ring]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg_lt
  have hP_deg : 0 < P.degree := by
    rw [show P = Polynomial.X ^ 2 + (Polynomial.X + 1) by ring,
      Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt, hd2]
    norm_num
  let S := AdjoinRoot P
  let ι : ℤ →+* S := AdjoinRoot.of P
  let ω : S := AdjoinRoot.root P
  have hι_inj : Function.Injective ι :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos hP_monic hP_deg
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root P
    simpa [P, ι, ω] using h
  have hω3 : ω ^ 3 = 1 := sub_eq_zero.mp (by linear_combination (ω - 1) * hω2)
  let : TopologicalSpace S := ⊥; have : DiscreteTopology S := ⟨rfl⟩
  have hres_exp3 : ∀ (a : S) (_ : a ^ 3 = 1) (f : S⟦X⟧),
      rescale a (expand 3 (NeZero.ne 3) f) = expand 3 (NeZero.ne 3) f := by
    intro a ha f; ext n; rw [PowerSeries.coeff_rescale]
    by_cases hd : 3 ∣ n
    · obtain ⟨k, rfl⟩ := hd; rw [pow_mul, ha, one_pow, one_mul]
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) f hd, mul_zero]
  have hexp2_res : ∀ (a : S) (_ : a ^ 3 = 1) (f : S⟦X⟧),
      expand 2 (NeZero.ne 2) (rescale a f) = rescale (a ^ 2) (expand 2 (NeZero.ne 2) f) := by
    intro a ha f; ext n
    by_cases hd : 2 ∣ n
    · obtain ⟨k, rfl⟩ := hd
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
        PowerSeries.coeff_expand_mul, ← pow_mul, show 2 * (2 * k) = 3 * k + k by ring,
        pow_add, pow_mul, ha, one_pow, one_mul]
    · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hd, PowerSeries.coeff_rescale,
        PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) f hd, mul_zero]
  have htriple : ∀ (c : S⟦X⟧),
      (1 - c) * (1 - C ω * c) * (1 - C (ω ^ 2) * c) = 1 - c ^ 3 := by
    intro c
    have hsum1 : (1 : S⟦X⟧) + C ω + C (ω ^ 2) = 0 := by
      rw [← map_one C, ← map_add, ← map_add,
        show (1 : S) + ω + ω ^ 2 = ω ^ 2 + ω + 1 by ring, hω2, map_zero]
    have hsum2 : (C ω : S⟦X⟧) + C (ω ^ 2) + C (ω ^ 3) = 0 := by
      rw [← map_add, ← map_add, hω3, show ω + ω ^ 2 + 1 = ω ^ 2 + ω + 1 by ring, hω2, map_zero]
    have hmul3 : (C ω : S⟦X⟧) * C (ω ^ 2) = C (ω ^ 3) := by
      rw [← map_mul, show ω * ω ^ 2 = ω ^ 3 by ring]
    calc (1 - c) * (1 - C ω * c) * (1 - C (ω ^ 2) * c)
        = 1 - (1 + C ω + C (ω ^ 2)) * c +
            (C ω + C (ω ^ 2) + C ω * C (ω ^ 2)) * c ^ 2 - (C ω * C (ω ^ 2)) * c ^ 3 := by ring
      _ = 1 - c ^ 3 := by rw [hmul3, hsum1, hsum2, hω3, map_one]; ring
  have h_res_tprod_1 : ∀ (a : S) (_ : a ^ 3 = 1),
      rescale a (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 1))) =
        ∏' n : ℕ, (1 - C a * (X : S⟦X⟧) ^ (3 * n + 1)) := by
    intro a ha
    have hm : Multipliable (fun n : ℕ ↦ (1 - (X : S⟦X⟧) ^ (3 * n + 1))) :=
      (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
        fun d i hi ↦ by
          rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : S⟦X⟧) ?_)
          have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
    rw [PowerSeries.rescale_tprod hm]
    refine congrArg tprod (funext fun n ↦ ?_)
    rw [map_sub, map_one, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow C,
      pow_add, pow_one, pow_mul, ha, one_pow, one_mul]
  have h_res_tprod_2 : ∀ (a : S) (_ : a ^ 3 = 1),
      rescale a (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 2))) =
        ∏' n : ℕ, (1 - C (a ^ 2) * (X : S⟦X⟧) ^ (3 * n + 2)) := by
    intro a ha
    have hm : Multipliable (fun n : ℕ ↦ (1 - (X : S⟦X⟧) ^ (3 * n + 2))) :=
      (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
        fun d i hi ↦ by
          rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : S⟦X⟧) ?_)
          have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
    rw [PowerSeries.rescale_tprod hm]
    refine congrArg tprod (funext fun n ↦ ?_)
    rw [map_sub, map_one, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow C,
      pow_add, pow_mul, ha, one_pow, one_mul]
  let F1 := pentagonalSeries S
  let F2 := pser S 2; let F3 := pser S 3
  let F6 := pser S 6; let F9 := pser S 9; let F18 := pser S 18
  have hω2_3 : (ω ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm 2 3, pow_mul, hω3, one_pow]
  have hω4 : (ω ^ 2) ^ 2 = ω := by
    calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
  have hP1 : (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 1))) *
        rescale ω (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 1))) *
        rescale (ω ^ 2) (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 1))) =
      ∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (9 * n + 3)) := by
    rw [h_res_tprod_1 ω hω3, h_res_tprod_1 (ω ^ 2) hω2_3]
    have hdvd0 : ∀ d, ∃ B, ∀ i, B ≤ i →
        (X : S⟦X⟧) ^ (d + 1) ∣ (1 - (X : S⟦X⟧) ^ (3 * i + 1)) - 1 := fun d ↦
      ⟨d, fun i hi ↦ by rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow X (by omega))⟩
    have hdvd1 : ∀ (a : S) d, ∃ B, ∀ i, B ≤ i →
        (X : S⟦X⟧) ^ (d + 1) ∣ (1 - C a * (X : S⟦X⟧) ^ (3 * i + 1)) - 1 := fun a d ↦
      ⟨d, fun i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)⟩
    have hdvd01 : ∀ d, ∃ B, ∀ i, B ≤ i →
        (X : S⟦X⟧) ^ (d + 1) ∣
          ((1 - (X : S⟦X⟧) ^ (3 * i + 1)) * (1 - C ω * (X : S⟦X⟧) ^ (3 * i + 1))) - 1 := fun d ↦
      ⟨d, fun i hi ↦ by
        have hx : (X : S⟦X⟧) ^ (d + 1) ∣ X ^ (3 * i + 1) := pow_dvd_pow X (by omega)
        rw [show ((1 - (X : S⟦X⟧) ^ (3 * i + 1)) * (1 - C ω * (X : S⟦X⟧) ^ (3 * i + 1))) - 1 =
            X ^ (3 * i + 1) * (-1 - C ω + C ω * X ^ (3 * i + 1)) by ring]
        exact dvd_mul_of_dvd_left hx _⟩
    rw [PowerSeries.tprod_mul_tprod hdvd0 (hdvd1 ω),
      PowerSeries.tprod_mul_tprod hdvd01 (hdvd1 (ω ^ 2))]
    refine congrArg tprod (funext fun n ↦ ?_)
    rw [htriple ((X : S⟦X⟧) ^ (3 * n + 1)), ← pow_mul, show (3 * n + 1) * 3 = 9 * n + 3 by ring]
  have hP2 : (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 2))) *
        rescale ω (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 2))) *
        rescale (ω ^ 2) (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 2))) =
      ∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (9 * n + 6)) := by
    rw [h_res_tprod_2 ω hω3, h_res_tprod_2 (ω ^ 2) hω2_3, hω4]
    have hdvd0 : ∀ d, ∃ B, ∀ i, B ≤ i →
        (X : S⟦X⟧) ^ (d + 1) ∣ (1 - (X : S⟦X⟧) ^ (3 * i + 2)) - 1 := fun d ↦
      ⟨d, fun i hi ↦ by rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow X (by omega))⟩
    have hdvd1 : ∀ (a : S) d, ∃ B, ∀ i, B ≤ i →
        (X : S⟦X⟧) ^ (d + 1) ∣ (1 - C a * (X : S⟦X⟧) ^ (3 * i + 2)) - 1 := fun a d ↦
      ⟨d, fun i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)⟩
    have hdvd01 : ∀ d, ∃ B, ∀ i, B ≤ i →
        (X : S⟦X⟧) ^ (d + 1) ∣
          ((1 - (X : S⟦X⟧) ^ (3 * i + 2)) * (1 - C (ω ^ 2) * (X : S⟦X⟧) ^ (3 * i + 2))) - 1 :=
      fun d ↦ ⟨d, fun i hi ↦ by
        have hx : (X : S⟦X⟧) ^ (d + 1) ∣ X ^ (3 * i + 2) := pow_dvd_pow X (by omega)
        rw [show ((1 - (X : S⟦X⟧) ^ (3 * i + 2)) * (1 - C (ω ^ 2) * (X : S⟦X⟧) ^ (3 * i + 2))) -
              1 = X ^ (3 * i + 2) * (-1 - C (ω ^ 2) + C (ω ^ 2) * X ^ (3 * i + 2)) by ring]
        exact dvd_mul_of_dvd_left hx _⟩
    rw [PowerSeries.tprod_mul_tprod hdvd0 (hdvd1 (ω ^ 2)),
      PowerSeries.tprod_mul_tprod hdvd01 (hdvd1 ω)]
    refine congrArg tprod (funext fun n ↦ ?_)
    have heq : (1 - (X : S⟦X⟧) ^ (3 * n + 2)) * (1 - C (ω ^ 2) * X ^ (3 * n + 2)) *
          (1 - C ω * X ^ (3 * n + 2)) =
        (1 - (X : S⟦X⟧) ^ (3 * n + 2)) * (1 - C ω * X ^ (3 * n + 2)) *
          (1 - C (ω ^ 2) * X ^ (3 * n + 2)) := by ring
    rw [heq, htriple ((X : S⟦X⟧) ^ (3 * n + 2)), ← pow_mul,
      show (3 * n + 2) * 3 = 9 * n + 6 by ring]
  have h13 : (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 1))) *
        (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 2))) * F3 = F1 :=
    PowerSeries.tprod_one_sub_mod_three_mul_expand_three
  have h39 : (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (9 * n + 3))) *
        (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (9 * n + 6))) * F9 = F3 := by
    have hm1 : Multipliable (fun n : ℕ ↦ (1 - (X : S⟦X⟧) ^ (3 * n + 1))) :=
      (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
        fun d i hi ↦ by
          rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : S⟦X⟧) ?_)
          have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
    have hm2 : Multipliable (fun n : ℕ ↦ (1 - (X : S⟦X⟧) ^ (3 * n + 2))) :=
      (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
        fun d i hi ↦ by
          rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : S⟦X⟧) ?_)
          have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
    have h := congrArg (expand 3 (NeZero.ne 3)) h13
    rw [map_mul, map_mul, PowerSeries.expand_tprod hm1, PowerSeries.expand_tprod hm2] at h
    have he1 : (∏' n : ℕ, expand 3 (NeZero.ne 3) (1 - (X : S⟦X⟧) ^ (3 * n + 1))) =
        ∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (9 * n + 3)) := congrArg tprod (funext fun n ↦ by
      rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]; congr 2; ring)
    have he2 : (∏' n : ℕ, expand 3 (NeZero.ne 3) (1 - (X : S⟦X⟧) ^ (3 * n + 2))) =
        ∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (9 * n + 6)) := congrArg tprod (funext fun n ↦ by
      rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]; congr 2; ring)
    rw [he1, he2] at h
    dsimp only [F9, F3, F1] at h ⊢; rw [expand_pser 3 3] at h; exact h
  have hE1_triple : F1 * rescale ω F1 * rescale (ω ^ 2) F1 * F9 = F3 ^ 4 := by
    have hω1 := congrArg (rescale ω) h13
    have hω2' := congrArg (rescale (ω ^ 2)) h13
    have hF3_def : F3 = expand 3 (NeZero.ne 3) (pentagonalSeries S) := rfl
    rw [map_mul, map_mul, hF3_def, hres_exp3 ω hω3, ← hF3_def] at hω1
    rw [map_mul, map_mul, hF3_def, hres_exp3 (ω ^ 2) hω2_3, ← hF3_def] at hω2'
    calc F1 * rescale ω F1 * rescale (ω ^ 2) F1 * F9
        = ((∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 1))) *
              rescale ω (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 1))) *
              rescale (ω ^ 2) (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 1)))) *
            ((∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 2))) *
              rescale ω (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 2))) *
              rescale (ω ^ 2) (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (3 * n + 2)))) * F9 * F3 ^ 3 := by
            nth_rw 1 [← h13]; nth_rw 1 [← hω1]; nth_rw 1 [← hω2']; ring
      _ = ((∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (9 * n + 3))) *
            (∏' n : ℕ, (1 - (X : S⟦X⟧) ^ (9 * n + 6))) * F9) * F3 ^ 3 := by
            rw [hP1, hP2]
      _ = F3 ^ 4 := by rw [h39]; ring
  have hE2_triple : F2 * rescale ω F2 * rescale (ω ^ 2) F2 * F18 = F6 ^ 4 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) hE1_triple
    rw [map_mul, map_mul, map_mul, map_pow, hexp2_res ω hω3, hexp2_res (ω ^ 2) hω2_3, hω4] at h
    dsimp only [F1, F2, F3, F6, F9, F18] at h ⊢
    rw [expand_pentagonal_eq_pser 2, expand_pser 2 9, expand_pser 2 3] at h
    calc pser S 2 * rescale ω (pser S 2) * rescale (ω ^ 2) (pser S 2) * pser S 18
        = pser S 2 * rescale (ω ^ 2) (pser S 2) * rescale ω (pser S 2) * pser S 18 := by ring
      _ = pser S 6 ^ 4 := h
  let φm : S⟦X⟧ := F1 ^ 2 * Ring.inverse F2
  let U : S⟦X⟧ := F9 ^ 2 * Ring.inverse F18
  let V : S⟦X⟧ := F3 * F18 ^ 2 * Ring.inverse (F6 * F9)
  have huF2 : IsUnit F2 := isUnit_pser 2
  have huF6 : IsUnit F6 := isUnit_pser 6
  have huF9 : IsUnit F9 := isUnit_pser 9
  have huF18 : IsUnit F18 := isUnit_pser 18
  have huF69 : IsUnit (F6 * F9) := huF6.mul huF9
  have hφ_def : φm = U - 2 * (X * V) := by
    simpa only [← pser_def, φm, U, V, mul_assoc] using
      pentagonalSeries_sq_mul_inv_expand_two_dissect_three S
  have hU_fix : ∀ (a : S), a ^ 3 = 1 → rescale a U = U := fun a ha ↦ by
    have hU' : U = expand 3 (NeZero.ne 3) (F3 ^ 2 * Ring.inverse F6) := by
      dsimp only [U, F3, F6, F9, F18]
      rw [map_mul, map_pow, map_ringInverse_of_isUnit _ (isUnit_pser 6), expand_pser 3 3,
        expand_pser 3 6]
    rw [hU', hres_exp3 a ha]
  have hV_fix : ∀ (a : S), a ^ 3 = 1 → rescale a V = V := fun a ha ↦ by
    have hV' : V = expand 3 (NeZero.ne 3) (F1 * F6 ^ 2 * Ring.inverse (F2 * F3)) := by
      dsimp only [V, F1, F2, F3, F6, F9, F18]
      rw [map_mul, map_mul, map_pow,
        map_ringInverse_of_isUnit _ ((isUnit_pser 2).mul (isUnit_pser 3)),
        map_mul, expand_pentagonal_eq_pser 3, expand_pser 3 6, expand_pser 3 2, expand_pser 3 3]
    rw [hV', hres_exp3 a ha]
  have hφ_prod1 : φm * rescale ω φm * rescale (ω ^ 2) φm = U ^ 3 - 8 * (X ^ 3 * V ^ 3) := by
    have h1 : rescale ω φm = U - 2 * (C ω * X * V) := by
      rw [hφ_def, map_sub, hU_fix ω hω3, map_mul, map_ofNat, map_mul, PowerSeries.rescale_X,
        hV_fix ω hω3]
    have h2 : rescale (ω ^ 2) φm = U - 2 * (C (ω ^ 2) * X * V) := by
      rw [hφ_def, map_sub, hU_fix (ω ^ 2) hω2_3, map_mul, map_ofNat, map_mul,
        PowerSeries.rescale_X, hV_fix (ω ^ 2) hω2_3]
    rw [h1, h2, hφ_def]
    have hsum1 : (1 : S⟦X⟧) + C ω + C (ω ^ 2) = 0 := by
      rw [← map_one C, ← map_add, ← map_add, show (1 : S) + ω + ω ^ 2 = ω ^ 2 + ω + 1 by ring,
        hω2, map_zero]
    have hsum2 : (C ω : S⟦X⟧) + C (ω ^ 2) + C (ω ^ 3) = 0 := by
      rw [← map_add, ← map_add, hω3, show ω + ω ^ 2 + 1 = ω ^ 2 + ω + 1 by ring, hω2, map_zero]
    have hmul3 : (C ω : S⟦X⟧) * C (ω ^ 2) = C (ω ^ 3) := by
      rw [← map_mul, show ω * ω ^ 2 = ω ^ 3 by ring]
    calc (U - 2 * (X * V)) * (U - 2 * (C ω * X * V)) * (U - 2 * (C (ω ^ 2) * X * V))
        = U ^ 3 - 2 * (1 + C ω + C (ω ^ 2)) * U ^ 2 * X * V +
            4 * (C ω + C (ω ^ 2) + C ω * C (ω ^ 2)) * U * X ^ 2 * V ^ 2 -
            8 * (C ω * C (ω ^ 2)) * X ^ 3 * V ^ 3 := by ring
      _ = U ^ 3 - 8 * (X ^ 3 * V ^ 3) := by rw [hmul3, hsum1, hsum2, hω3, map_one]; ring
  have hφ_prod2 : (φm * rescale ω φm * rescale (ω ^ 2) φm) *
        (F2 * rescale ω F2 * rescale (ω ^ 2) F2) =
      (F1 * rescale ω F1 * rescale (ω ^ 2) F1) ^ 2 := by
    have hF : φm * F2 = F1 ^ 2 := by
      dsimp only [φm]
      rw [mul_assoc, Ring.inverse_mul_cancel _ huF2, mul_one]
    have hFω : rescale ω φm * rescale ω F2 = rescale ω F1 ^ 2 := by
      rw [← map_mul, hF, map_pow]
    have hFω2 : rescale (ω ^ 2) φm * rescale (ω ^ 2) F2 = rescale (ω ^ 2) F1 ^ 2 := by
      rw [← map_mul, hF, map_pow]
    calc (φm * rescale ω φm * rescale (ω ^ 2) φm) * (F2 * rescale ω F2 * rescale (ω ^ 2) F2)
        = (φm * F2) * (rescale ω φm * rescale ω F2) *
            (rescale (ω ^ 2) φm * rescale (ω ^ 2) F2) := by ring
      _ = _ := by rw [hF, hFω, hFω2]; ring
  have hcleared_3 : expand 3 (NeZero.ne 3) (PowerSeries.map ι
        (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 9 -
          8 * (X * pentagonalSeries ℤ ^ 3 * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
            expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 9))) =
      expand 3 (NeZero.ne 3) (PowerSeries.map ι
        (pentagonalSeries ℤ ^ 8 * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) *
          expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 4)) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_expand, PowerSeries.map_X,
      map_pentagonal_hom_ext, PowerSeries.expand_X]
    rw [expand_expand_eq' (NeZero.ne 3) (NeZero.ne 2),
      expand_expand_eq' (NeZero.ne 3) (NeZero.ne 3),
      expand_expand_eq' (NeZero.ne 3) (NeZero.ne 6)]
    simp only [expand_pentagonal_eq_pser 3, ← pser_def]
    change F6 ^ 4 * F9 ^ 9 - 8 * (X ^ 3 * F3 ^ 3 * F6 * F18 ^ 9) = F3 ^ 8 * F9 * F18 ^ 4
    have hmid : (U ^ 3 - 8 * (X ^ 3 * V ^ 3)) * F6 ^ 4 * F9 ^ 2 = F3 ^ 8 * F18 := by
      calc (U ^ 3 - 8 * (X ^ 3 * V ^ 3)) * F6 ^ 4 * F9 ^ 2
          = (φm * rescale ω φm * rescale (ω ^ 2) φm) *
              (F2 * rescale ω F2 * rescale (ω ^ 2) F2 * F18) * F9 ^ 2 := by
              rw [hφ_prod1, hE2_triple]
        _ = (φm * rescale ω φm * rescale (ω ^ 2) φm *
              (F2 * rescale ω F2 * rescale (ω ^ 2) F2)) * F9 ^ 2 * F18 := by ring
        _ = (F1 * rescale ω F1 * rescale (ω ^ 2) F1 * F9) ^ 2 * F18 := by rw [hφ_prod2]; ring
        _ = F3 ^ 8 * F18 := by rw [hE1_triple]; ring
    have hmid2 := congrArg (· * (F9 * F18 ^ 3)) hmid
    calc F6 ^ 4 * F9 ^ 9 - 8 * (X ^ 3 * F3 ^ 3 * F6 * F18 ^ 9)
        = F6 ^ 4 * F9 ^ 9 * (Ring.inverse F18 * F18) ^ 3 -
            8 * (X ^ 3 * F3 ^ 3 * F6 * F18 ^ 9 *
              (Ring.inverse (F6 * F9) * (F6 * F9)) ^ 3) := by
            rw [Ring.inverse_mul_cancel _ huF18, Ring.inverse_mul_cancel _ huF69]; ring
      _ = (U ^ 3 - 8 * (X ^ 3 * V ^ 3)) * F6 ^ 4 * F9 ^ 2 * (F9 * F18 ^ 3) := by
            dsimp only [U, V]; ring
      _ = F3 ^ 8 * F9 * F18 ^ 4 := by rw [hmid2]; ring
  have hexp3_inj : Function.Injective (expand 3 (NeZero.ne 3) : S⟦X⟧ → S⟦X⟧) := by
    intro a b hab; ext n
    simpa [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (3 * n)) hab
  have hmap_inj : Function.Injective (PowerSeries.map ι : ℤ⟦X⟧ → S⟦X⟧) := by
    intro a b hab; ext n
    exact hι_inj (by simpa [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hab)
  exact hmap_inj (hexp3_inj hcleared_3)

/-- `3`-dissection Eq. (2.16) for `f_2 / f_1^2`:
`f_2 f_1^{-2} = f_6^4 f_9^6 (f_3^8 f_{18}^3)^{-1} + 2 X f_6^3 f_9^3 f_3^{-7}
  + 4 X^2 f_6^2 f_{18}^3 f_3^{-6}`. -/
theorem expand_two_mul_inv_sq_dissect_three (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R ^ 2) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3) +
        2 * (X * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 7)) +
        4 * (X ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6)) := by
  have hid := congrArg (expand 3 (NeZero.ne 3)) (lift_int_eq_ext (R := R) cubic_euler_identity_int)
  simp only [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_expand, PowerSeries.map_X,
    map_pentagonal_hom_ext, PowerSeries.expand_X,
    expand_expand_eq' (NeZero.ne 3) (NeZero.ne 2),
    expand_expand_eq' (NeZero.ne 3) (NeZero.ne 3),
    expand_expand_eq' (NeZero.ne 3) (NeZero.ne 6)] at hid
  have h12 := pentagonalSeries_sq_mul_inv_expand_two_dissect_three R
  simp only [expand_pentagonal_eq_pser 3, ← pser_def] at hid h12 ⊢
  let E1 := pentagonalSeries R
  let E2 := pser R 2; let E3 := pser R 3
  let E6 := pser R 6; let E9 := pser R 9; let E18 := pser R 18
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries R
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu3 : IsUnit E3 := isUnit_pser 3
  have hu6 : IsUnit E6 := isUnit_pser 6; have hu9 : IsUnit E9 := isUnit_pser 9
  have hu18 : IsUnit E18 := isUnit_pser 18
  have hu69 : IsUnit (E6 * E9) := hu6.mul hu9
  have huA : IsUnit (E3 ^ 8 * E18 ^ 3) := (hu3.pow 8).mul (hu18.pow 3)
  have huB : IsUnit (E3 ^ 7) := hu3.pow 7
  have huC : IsUnit (E3 ^ 6) := hu3.pow 6
  let U := E9 ^ 2 * Ring.inverse E18
  let V := E3 * E18 ^ 2 * Ring.inverse (E6 * E9)
  have h12' : E1 ^ 2 = E2 * (U - 2 * (X * V)) := by
    calc E1 ^ 2 = (E1 ^ 2 * Ring.inverse E2) * E2 := by
          rw [mul_assoc, Ring.inverse_mul_cancel _ hu2, mul_one]
      _ = (E9 ^ 2 * Ring.inverse E18 - 2 * (X * E3 * E18 ^ 2 * Ring.inverse (E6 * E9))) * E2 := by
          rw [h12]
      _ = E2 * (U - 2 * (X * V)) := by dsimp only [U, V]; ring
  have hprod_UV : (U - 2 * (X * V)) * (U ^ 2 + 2 * (X * U * V) + 4 * (X ^ 2 * V ^ 2)) =
      U ^ 3 - 8 * (X ^ 3 * V ^ 3) := by ring
  have hU3_eq : (U ^ 3 - 8 * (X ^ 3 * V ^ 3)) * (E6 ^ 4 * E9 ^ 3 * E18 ^ 3) =
      E3 ^ 8 * E9 * E18 ^ 4 := by
    calc (U ^ 3 - 8 * (X ^ 3 * V ^ 3)) * (E6 ^ 4 * E9 ^ 3 * E18 ^ 3)
        = (E6 ^ 4 * E9 ^ 9 * (Ring.inverse E18 * E18) ^ 3 -
            8 * (X ^ 3 * E3 ^ 3 * E6 * E18 ^ 9 *
              (Ring.inverse (E6 * E9) * (E6 * E9)) ^ 3)) := by
            dsimp only [U, V]; ring
      _ = E6 ^ 4 * E9 ^ 9 - 8 * (X ^ 3 * E3 ^ 3 * E6 * E18 ^ 9) := by
            rw [Ring.inverse_mul_cancel _ hu18, Ring.inverse_mul_cancel _ hu69]; ring
      _ = E3 ^ 8 * E9 * E18 ^ 4 := hid
  have hu_all : IsUnit (E1 ^ 2 * E3 ^ 8 * E9 * E18 ^ 4) :=
    (((hu1.pow 2).mul (hu3.pow 8)).mul hu9).mul (hu18.pow 4)
  refine hu_all.mul_right_cancel ?_
  have hLHS : (E2 * Ring.inverse (E1 ^ 2)) * (E1 ^ 2 * E3 ^ 8 * E9 * E18 ^ 4) =
      E2 * E3 ^ 8 * E9 * E18 ^ 4 := by
    calc _ = E2 * (Ring.inverse (E1 ^ 2) * E1 ^ 2) * (E3 ^ 8 * E9 * E18 ^ 4) := by ring
      _ = _ := by rw [Ring.inverse_mul_cancel _ (hu1.pow 2), mul_one]; ring
  have hL : (E6 ^ 4 * E9 ^ 6 * Ring.inverse (E3 ^ 8 * E18 ^ 3) +
        2 * (X * E6 ^ 3 * E9 ^ 3 * Ring.inverse (E3 ^ 7)) +
        4 * (X ^ 2 * E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 6))) *
        (E3 ^ 8 * E9 * E18 ^ 4) =
      (U ^ 2 + 2 * (X * U * V) + 4 * (X ^ 2 * V ^ 2)) * (E6 ^ 4 * E9 ^ 3 * E18 ^ 3) := by
    have hL1 : (E6 ^ 4 * E9 ^ 6 * Ring.inverse (E3 ^ 8 * E18 ^ 3) +
          2 * (X * E6 ^ 3 * E9 ^ 3 * Ring.inverse (E3 ^ 7)) +
          4 * (X ^ 2 * E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 6))) *
          (E3 ^ 8 * E9 * E18 ^ 4) =
        E6 ^ 4 * E9 ^ 7 * E18 + 2 * (X * E3 * E6 ^ 3 * E9 ^ 4 * E18 ^ 4) +
          4 * (X ^ 2 * E3 ^ 2 * E6 ^ 2 * E9 * E18 ^ 7) := by
      calc _ = E6 ^ 4 * E9 ^ 7 * E18 * (Ring.inverse (E3 ^ 8 * E18 ^ 3) * (E3 ^ 8 * E18 ^ 3)) +
              2 * (X * E3 * E6 ^ 3 * E9 ^ 4 * E18 ^ 4 * (Ring.inverse (E3 ^ 7) * E3 ^ 7)) +
              4 * (X ^ 2 * E3 ^ 2 * E6 ^ 2 * E9 * E18 ^ 7 *
                (Ring.inverse (E3 ^ 6) * E3 ^ 6)) := by ring
        _ = _ := by
              rw [Ring.inverse_mul_cancel _ huA, Ring.inverse_mul_cancel _ huB,
                Ring.inverse_mul_cancel _ huC]; ring
    have hR1 : (U ^ 2 + 2 * (X * U * V) + 4 * (X ^ 2 * V ^ 2)) * (E6 ^ 4 * E9 ^ 3 * E18 ^ 3) =
        E6 ^ 4 * E9 ^ 7 * E18 + 2 * (X * E3 * E6 ^ 3 * E9 ^ 4 * E18 ^ 4) +
          4 * (X ^ 2 * E3 ^ 2 * E6 ^ 2 * E9 * E18 ^ 7) := by
      calc _ = E6 ^ 4 * E9 ^ 7 * E18 * (Ring.inverse E18 * E18) ^ 2 +
              2 * (X * E3 * E6 ^ 3 * E9 ^ 4 * E18 ^ 4 *
                (Ring.inverse E18 * E18) * (Ring.inverse (E6 * E9) * (E6 * E9))) +
              4 * (X ^ 2 * E3 ^ 2 * E6 ^ 2 * E9 * E18 ^ 7 *
                (Ring.inverse (E6 * E9) * (E6 * E9)) ^ 2) := by
            dsimp only [U, V]; ring
        _ = _ := by rw [Ring.inverse_mul_cancel _ hu18, Ring.inverse_mul_cancel _ hu69]; ring
    exact hL1.trans hR1.symm
  rw [hLHS]; symm
  calc _ = E1 ^ 2 * ((E6 ^ 4 * E9 ^ 6 * Ring.inverse (E3 ^ 8 * E18 ^ 3) +
              2 * (X * E6 ^ 3 * E9 ^ 3 * Ring.inverse (E3 ^ 7)) +
              4 * (X ^ 2 * E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 6))) *
            (E3 ^ 8 * E9 * E18 ^ 4)) := by ring
    _ = E2 * ((U - 2 * (X * V)) * (U ^ 2 + 2 * (X * U * V) + 4 * (X ^ 2 * V ^ 2))) *
          (E6 ^ 4 * E9 ^ 3 * E18 ^ 3) := by rw [hL, h12']; ring
    _ = _ := by rw [hprod_UV, mul_assoc, hU3_eq]; ring

/-- `3`-dissection Eq. (2.20) for `f_2^3 / f_1^3`:
`f_2^3 f_1^{-3} = f_6 f_3^{-1} + 3 X f_6^4 f_9^5 (f_3^8 f_{18})^{-1}`
`+ 6 X^2 f_6^3 f_9^2 f_{18}^2 f_3^{-7} + 12 X^3 f_6^2 f_{18}^5 (f_3^6 f_9)^{-1}`. -/
theorem expand_two_cube_mul_inv_cube_dissect_three (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 * Ring.inverse (pentagonalSeries R ^ 3) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R)) +
        3 * (X * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R))) +
        6 * (X ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 7)) +
        12 * (X ^ 3 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R))) := by
  have hid := congrArg (expand 3 (NeZero.ne 3)) (lift_int_eq_ext (R := R) cubic_euler_identity_int)
  simp only [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_expand, PowerSeries.map_X,
    map_pentagonal_hom_ext, PowerSeries.expand_X,
    expand_expand_eq' (NeZero.ne 3) (NeZero.ne 2),
    expand_expand_eq' (NeZero.ne 3) (NeZero.ne 3),
    expand_expand_eq' (NeZero.ne 3) (NeZero.ne 6)] at hid
  have h212 := expand_two_mul_inv_sq_dissect_three R
  have hpsi := ramanujanPsi_dissect_three_eq R
  rw [ramanujanPsi_eq_euler_ringInverse] at hpsi
  simp only [expand_pentagonal_eq_pser 3, ← pser_def] at hid h212 hpsi ⊢
  let E1 := pentagonalSeries R
  let E2 := pser R 2; let E3 := pser R 3
  let E6 := pser R 6; let E9 := pser R 9; let E18 := pser R 18
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries R
  have hu3 : IsUnit E3 := isUnit_pser 3; have hu6 : IsUnit E6 := isUnit_pser 6
  have hu9 : IsUnit E9 := isUnit_pser 9; have hu18 : IsUnit E18 := isUnit_pser 18
  have hprod : E2 ^ 3 * Ring.inverse (E1 ^ 3) =
      (E2 * Ring.inverse (E1 ^ 2)) * (E2 ^ 2 * Ring.inverse E1) := by
    refine (hu1.pow 3).mul_right_cancel ?_
    calc E2 ^ 3 * Ring.inverse (E1 ^ 3) * E1 ^ 3
        = E2 ^ 3 * (Ring.inverse (E1 ^ 3) * E1 ^ 3) := by ring
      _ = E2 ^ 3 * (Ring.inverse (E1 ^ 2) * E1 ^ 2) * (Ring.inverse E1 * E1) := by
            rw [Ring.inverse_mul_cancel _ (hu1.pow 3), Ring.inverse_mul_cancel _ (hu1.pow 2),
              Ring.inverse_mul_cancel _ hu1]; ring
      _ = _ := by ring
  let C0 := E6 ^ 4 * E9 ^ 6 * Ring.inverse (E3 ^ 8 * E18 ^ 3)
  let C1 := E6 ^ 3 * E9 ^ 3 * Ring.inverse (E3 ^ 7)
  let C2 := E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 6)
  let D0 := E6 * E9 ^ 2 * Ring.inverse (E3 * E18)
  let D1 := E18 ^ 2 * Ring.inverse E9
  have h00_21 : C0 * D0 + 4 * (X ^ 3 * (C2 * D1)) =
      E6 * Ring.inverse E3 + 12 * (X ^ 3 * E6 ^ 2 * E18 ^ 5 * Ring.inverse (E3 ^ 6 * E9)) := by
    have huA := (hu3.pow 8).mul (hu18.pow 3)
    have huB := hu3.mul hu18
    have huC := hu3.pow 6
    refine ((((hu3.pow 9).mul hu9).mul (hu18.pow 4))).mul_right_cancel ?_
    have hL : (C0 * D0 + 4 * (X ^ 3 * (C2 * D1))) * (E3 ^ 9 * E9 * E18 ^ 4) =
        E6 ^ 5 * E9 ^ 9 + 4 * (X ^ 3 * E3 ^ 3 * E6 ^ 2 * E18 ^ 9) := by
      calc _ = E6 ^ 5 * E9 ^ 9 * (Ring.inverse (E3 ^ 8 * E18 ^ 3) * (E3 ^ 8 * E18 ^ 3)) *
                (Ring.inverse (E3 * E18) * (E3 * E18)) +
              4 * (X ^ 3 * E3 ^ 3 * E6 ^ 2 * E18 ^ 9 * (Ring.inverse (E3 ^ 6) * E3 ^ 6) *
                (Ring.inverse E9 * E9)) := by dsimp only [C0, C2, D0, D1]; ring
        _ = _ := by
              rw [Ring.inverse_mul_cancel _ huA, Ring.inverse_mul_cancel _ huB,
                Ring.inverse_mul_cancel _ huC, Ring.inverse_mul_cancel _ hu9]; ring
    have hR : (E6 * Ring.inverse E3 +
            12 * (X ^ 3 * E6 ^ 2 * E18 ^ 5 * Ring.inverse (E3 ^ 6 * E9))) *
          (E3 ^ 9 * E9 * E18 ^ 4) =
        E3 ^ 8 * E6 * E9 * E18 ^ 4 + 12 * (X ^ 3 * E3 ^ 3 * E6 ^ 2 * E18 ^ 9) := by
      calc _ = E3 ^ 8 * E6 * E9 * E18 ^ 4 * (Ring.inverse E3 * E3) +
              12 * (X ^ 3 * E3 ^ 3 * E6 ^ 2 * E18 ^ 9 *
                (Ring.inverse (E3 ^ 6 * E9) * (E3 ^ 6 * E9))) := by ring
        _ = _ := by
              rw [Ring.inverse_mul_cancel _ hu3, Ring.inverse_mul_cancel _ (huC.mul hu9)]; ring
    rw [hL, hR]; linear_combination E6 * hid
  have h01 : C0 * D1 = E6 ^ 4 * E9 ^ 5 * Ring.inverse (E3 ^ 8 * E18) := by
    have huA := (hu3.pow 8).mul (hu18.pow 3)
    have huB := (hu3.pow 8).mul hu18
    refine ((huA.mul hu9).mul huB).mul_right_cancel ?_
    calc C0 * D1 * ((E3 ^ 8 * E18 ^ 3) * E9 * (E3 ^ 8 * E18))
        = E6 ^ 4 * E9 ^ 6 * E18 ^ 2 *
            ((Ring.inverse (E3 ^ 8 * E18 ^ 3) * (E3 ^ 8 * E18 ^ 3)) * (Ring.inverse E9 * E9)) *
            (E3 ^ 8 * E18) := by dsimp only [C0, D1]; ring
      _ = E6 ^ 4 * E9 ^ 5 * (Ring.inverse (E3 ^ 8 * E18) * (E3 ^ 8 * E18)) *
            ((E3 ^ 8 * E18 ^ 3) * E9) := by
            rw [Ring.inverse_mul_cancel _ huA, Ring.inverse_mul_cancel _ hu9,
              Ring.inverse_mul_cancel _ huB]; ring
      _ = _ := by ring
  have h10 : C1 * D0 = E6 ^ 4 * E9 ^ 5 * Ring.inverse (E3 ^ 8 * E18) := by
    have huA := hu3.pow 7
    have huB := hu3.mul hu18
    have huC := (hu3.pow 8).mul hu18
    refine ((huA.mul huB).mul huC).mul_right_cancel ?_
    calc C1 * D0 * (E3 ^ 7 * (E3 * E18) * (E3 ^ 8 * E18))
        = E6 ^ 4 * E9 ^ 5 *
            ((Ring.inverse (E3 ^ 7) * E3 ^ 7) * (Ring.inverse (E3 * E18) * (E3 * E18))) *
            (E3 ^ 8 * E18) := by dsimp only [C1, D0]; ring
      _ = E6 ^ 4 * E9 ^ 5 * (Ring.inverse (E3 ^ 8 * E18) * (E3 ^ 8 * E18)) *
            (E3 ^ 7 * (E3 * E18)) := by
            rw [Ring.inverse_mul_cancel _ huA, Ring.inverse_mul_cancel _ huB,
              Ring.inverse_mul_cancel _ huC]; ring
      _ = _ := by ring
  have h11 : C1 * D1 = E6 ^ 3 * E9 ^ 2 * E18 ^ 2 * Ring.inverse (E3 ^ 7) := by
    have huA := hu3.pow 7
    refine (huA.mul hu9).mul_right_cancel ?_
    calc C1 * D1 * (E3 ^ 7 * E9)
        = E6 ^ 3 * E9 ^ 3 * E18 ^ 2 * (Ring.inverse (E3 ^ 7) * E3 ^ 7) *
            (Ring.inverse E9 * E9) := by dsimp only [C1, D1]; ring
      _ = E6 ^ 3 * E9 ^ 2 * E18 ^ 2 * (Ring.inverse (E3 ^ 7) * E3 ^ 7) * E9 := by
            rw [Ring.inverse_mul_cancel _ huA, Ring.inverse_mul_cancel _ hu9]; ring
      _ = _ := by ring
  have h20 : C2 * D0 = E6 ^ 3 * E9 ^ 2 * E18 ^ 2 * Ring.inverse (E3 ^ 7) := by
    have huA := hu3.pow 6
    have huB := hu3.mul hu18
    have huC := hu3.pow 7
    refine ((huA.mul huB).mul huC).mul_right_cancel ?_
    calc C2 * D0 * (E3 ^ 6 * (E3 * E18) * E3 ^ 7)
        = E6 ^ 3 * E9 ^ 2 * E18 ^ 3 *
            ((Ring.inverse (E3 ^ 6) * E3 ^ 6) * (Ring.inverse (E3 * E18) * (E3 * E18))) *
            E3 ^ 7 := by dsimp only [C2, D0]; ring
      _ = E6 ^ 3 * E9 ^ 2 * E18 ^ 2 * (Ring.inverse (E3 ^ 7) * E3 ^ 7) *
            (E3 ^ 6 * (E3 * E18)) := by
            rw [Ring.inverse_mul_cancel _ huA, Ring.inverse_mul_cancel _ huB,
              Ring.inverse_mul_cancel _ huC]; ring
      _ = _ := by ring
  rw [hprod, h212, hpsi]
  calc (E6 ^ 4 * E9 ^ 6 * Ring.inverse (E3 ^ 8 * E18 ^ 3) +
          2 * (X * E6 ^ 3 * E9 ^ 3 * Ring.inverse (E3 ^ 7)) +
          4 * (X ^ 2 * E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 6))) *
        (E6 * E9 ^ 2 * Ring.inverse (E3 * E18) + X * E18 ^ 2 * Ring.inverse E9)
      = (C0 + 2 * (X * C1) + 4 * (X ^ 2 * C2)) * (D0 + X * D1) := by
          dsimp only [C0, C1, C2, D0, D1]; ring
    _ = (C0 * D0 + 4 * (X ^ 3 * (C2 * D1))) + X * (C0 * D1 + 2 * (C1 * D0)) +
          X ^ 2 * (2 * (C1 * D1) + 4 * (C2 * D0)) := by ring
    _ = _ := by rw [h00_21, h01, h10, h11, h20]; ring

/-- `3`-dissection Eq. (2.21) for `f_4 / f_1`:
`f_4 f_1^{-1} = f_{12} f_{18}^4 (f_3^3 f_{36}^2)^{-1}`
`+ X f_6^2 f_9^3 f_{36} (f_3^4 f_{18}^2)^{-1} + 2 X^2 f_6 f_{18} f_{36} f_3^{-3}`. -/
theorem expand_four_mul_inv_dissect_three (R : Type*) [CommRing R] :
    expand 4 (NeZero.ne 4) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R) =
      expand 12 (NeZero.ne 12) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 4 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
            expand 36 (NeZero.ne 36) (pentagonalSeries R) ^ 2) +
        X * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
          expand 36 (NeZero.ne 36) (pentagonalSeries R) *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2) +
        2 * (X ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) *
          expand 36 (NeZero.ne 36) (pentagonalSeries R) *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3)) := by
  suffices hz :
      expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) * Ring.inverse (pentagonalSeries ℤ) =
        expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) *
            expand 18 (NeZero.ne 18) (pentagonalSeries ℤ) ^ 4 *
            Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3 *
              expand 36 (NeZero.ne 36) (pentagonalSeries ℤ) ^ 2) +
          X * expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 2 *
            expand 9 (NeZero.ne 9) (pentagonalSeries ℤ) ^ 3 *
            expand 36 (NeZero.ne 36) (pentagonalSeries ℤ) *
            Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 4 *
              expand 18 (NeZero.ne 18) (pentagonalSeries ℤ) ^ 2) +
          2 * (X ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
            expand 18 (NeZero.ne 18) (pentagonalSeries ℤ) *
            expand 36 (NeZero.ne 36) (pentagonalSeries ℤ) *
            Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3)) by
    have hu1 : IsUnit (pentagonalSeries ℤ) := PowerSeries.isUnit_pentagonalSeries ℤ
    have huA : IsUnit (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3 *
        expand 36 (NeZero.ne 36) (pentagonalSeries ℤ) ^ 2) :=
      (isUnit_expand_E_pow 3 3).mul (isUnit_expand_E_pow 36 2)
    have huB : IsUnit (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 4 *
        expand 18 (NeZero.ne 18) (pentagonalSeries ℤ) ^ 2) :=
      (isUnit_expand_E_pow 3 4).mul (isUnit_expand_E_pow 18 2)
    have huC : IsUnit (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3) := isUnit_expand_E_pow 3 3
    have hm := lift_int_eq_ext (R := R) hz
    simpa only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_expand, PowerSeries.map_X,
      map_pentagonal_hom_ext, map_ringInverse_of_isUnit _ hu1, map_ringInverse_of_isUnit _ huA,
      map_ringInverse_of_isUnit _ huB, map_ringInverse_of_isUnit _ huC] using hm
  let E1 := pentagonalSeries ℤ
  let E2 := pser ℤ 2; let E3 := pser ℤ 3; let E4 := pser ℤ 4
  let E6 := pser ℤ 6; let E9 := pser ℤ 9; let E12 := pser ℤ 12
  let E18 := pser ℤ 18; let E36 := pser ℤ 36
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries ℤ
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu3 : IsUnit E3 := isUnit_pser 3
  have hu4 : IsUnit E4 := isUnit_pser 4; have hu6 : IsUnit E6 := isUnit_pser 6
  have hu9 : IsUnit E9 := isUnit_pser 9; have hu12 : IsUnit E12 := isUnit_pser 12
  have hu18 : IsUnit E18 := isUnit_pser 18; have hu36 : IsUnit E36 := isUnit_pser 36
  have heqC : E2 ^ 3 * E3 ^ 6 * E4 * E12 ^ 3 - E1 ^ 2 * E4 ^ 2 * E6 ^ 9 =
      2 * (X * E1 * E2 ^ 3 * E3 ^ 3 * E12 ^ 6) := by
    have hphi_pos := ramanujanPhi_dissect_three ℤ
    have hphi_neg := rescale_neg_one_ramanujanPhi_dissect_three ℤ
    have hf12 := congrArg (expand 2 (NeZero.ne 2))
      (pentagonalSeries_sq_mul_inv_expand_two_dissect_three ℤ)
    simp only [← pser_def, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.expand_X] at hf12
    rw [map_ringInverse_of_isUnit _ (isUnit_pser 2),
      map_ringInverse_of_isUnit _ (isUnit_pser 18),
      map_ringInverse_of_isUnit _ ((isUnit_pser 6).mul (isUnit_pser 9))] at hf12
    simp only [map_mul, expand_pser 2 2, expand_pser 2 3, expand_pser 2 6, expand_pser 2 9,
      expand_pser 2 18, Nat.reduceMul] at hf12
    simp only [← pser_def] at hphi_pos hphi_neg
    have hprod_phi : ramanujanPhi ℤ * rescale (-1 : ℤ) (ramanujanPhi ℤ) =
        (E2 ^ 2 * Ring.inverse E4) ^ 2 := by
      have hpos_m : ramanujanPhi ℤ * E1 ^ 2 * E4 ^ 2 = E2 ^ 5 :=
        PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq
      have hneg_m : rescale (-1 : ℤ) (ramanujanPhi ℤ) * E2 = E1 ^ 2 :=
        rescale_neg_one_ramanujanPhi_mul_expand_two ℤ
      refine ((hu1.pow 2).mul (hu2.mul (hu4.pow 2))).mul_right_cancel ?_
      calc ramanujanPhi ℤ * rescale (-1 : ℤ) (ramanujanPhi ℤ) * (E1 ^ 2 * (E2 * E4 ^ 2))
          = (ramanujanPhi ℤ * E1 ^ 2 * E4 ^ 2) * (rescale (-1 : ℤ) (ramanujanPhi ℤ) * E2) := by
              ring
        _ = E2 ^ 5 * E1 ^ 2 := by rw [hpos_m, hneg_m]
        _ = E2 ^ 4 * (Ring.inverse E4 * E4) ^ 2 * (E1 ^ 2 * E2) := by
              rw [Ring.inverse_mul_cancel _ hu4]; ring
        _ = _ := by ring
    let p0 := E6 ^ 5 * Ring.inverse (E3 ^ 2 * E12 ^ 2)
    let p1 := E2 ^ 2 * E3 * E12 * Ring.inverse (E1 * E4 * E6)
    let u0 := E3 ^ 2 * Ring.inverse E6
    let u1 := E1 * E6 ^ 2 * Ring.inverse (E2 * E3)
    let w0 := E6 ^ 2 * Ring.inverse E12
    let w1 := E2 * E12 ^ 2 * Ring.inverse (E4 * E6)
    have hup0 : IsUnit (E3 ^ 2 * E12 ^ 2) := (hu3.pow 2).mul (hu12.pow 2)
    have hup1 : IsUnit (E1 * E4 * E6) := (hu1.mul hu4).mul hu6
    have huu1 : IsUnit (E2 * E3) := hu2.mul hu3
    have huw1 : IsUnit (E4 * E6) := hu4.mul hu6
    have hp0 : expand 3 (NeZero.ne 3) p0 = E18 ^ 5 * Ring.inverse (E9 ^ 2 * E36 ^ 2) := by
      dsimp only [p0, E3, E6, E9, E12, E18, E36]
      rw [map_mul, map_pow, map_ringInverse_of_isUnit _ hup0, map_mul, map_pow, map_pow,
        expand_pser 3 6, expand_pser 3 3, expand_pser 3 12]
    have hp1 : expand 3 (NeZero.ne 3) p1 = E6 ^ 2 * E9 * E36 * Ring.inverse (E3 * E12 * E18) := by
      dsimp only [p1, E1, E2, E3, E4, E6, E9, E12, E18, E36]
      rw [map_mul, map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ hup1, map_mul, map_mul,
        expand_pentagonal_eq_pser 3, expand_pser 3 2, expand_pser 3 3, expand_pser 3 12,
        expand_pser 3 4, expand_pser 3 6]
    have hu0_e : expand 3 (NeZero.ne 3) u0 = E9 ^ 2 * Ring.inverse E18 := by
      dsimp only [u0, E3, E6, E9, E18]
      rw [map_mul, map_pow, map_ringInverse_of_isUnit _ hu6, expand_pser 3 3, expand_pser 3 6]
    have hu1_e : expand 3 (NeZero.ne 3) u1 = E3 * E18 ^ 2 * Ring.inverse (E6 * E9) := by
      dsimp only [u1, E1, E2, E3, E6, E9, E18]
      rw [map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ huu1, map_mul,
        expand_pentagonal_eq_pser 3, expand_pser 3 6, expand_pser 3 2, expand_pser 3 3]
    have hw0_e : expand 3 (NeZero.ne 3) w0 = E18 ^ 2 * Ring.inverse E36 := by
      dsimp only [w0, E6, E12, E18, E36]
      rw [map_mul, map_pow, map_ringInverse_of_isUnit _ hu12, expand_pser 3 6, expand_pser 3 12]
    have hw1_e : expand 3 (NeZero.ne 3) w1 = E6 * E36 ^ 2 * Ring.inverse (E12 * E18) := by
      dsimp only [w1, E2, E4, E6, E12, E18, E36]
      rw [map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ huw1, map_mul,
        expand_pser 3 2, expand_pser 3 12, expand_pser 3 4, expand_pser 3 6]
    have hL3 : ramanujanPhi ℤ * rescale (-1 : ℤ) (ramanujanPhi ℤ) =
        expand 3 (NeZero.ne 3) (p0 * u0) +
          X * expand 3 (NeZero.ne 3) (2 * (p1 * u0 - p0 * u1)) +
          X ^ 2 * expand 3 (NeZero.ne 3) (-4 * (p1 * u1)) := by
      calc ramanujanPhi ℤ * rescale (-1 : ℤ) (ramanujanPhi ℤ)
          = (expand 3 (NeZero.ne 3) p0 + 2 * (X * expand 3 (NeZero.ne 3) p1)) *
              (expand 3 (NeZero.ne 3) u0 - 2 * (X * expand 3 (NeZero.ne 3) u1)) := by
              nth_rw 1 [hphi_pos]
              rw [hphi_neg, hp0, hp1, hu0_e, hu1_e]; ring
        _ = _ := by simp only [map_mul, map_sub, map_neg, map_ofNat]; ring
    have hR3 : (E2 ^ 2 * Ring.inverse E4) ^ 2 =
        expand 3 (NeZero.ne 3) (w0 ^ 2) +
          X * expand 3 (NeZero.ne 3) (4 * (X * w1 ^ 2)) +
          X ^ 2 * expand 3 (NeZero.ne 3) (-4 * (w0 * w1)) := by
      calc (E2 ^ 2 * Ring.inverse E4) ^ 2
          = (expand 3 (NeZero.ne 3) w0 - 2 * (X ^ 2 * expand 3 (NeZero.ne 3) w1)) ^ 2 := by
              rw [hf12, hw0_e, hw1_e]; ring
        _ = _ := by
              simp only [map_mul, map_pow, map_neg, map_ofNat, PowerSeries.expand_X]; ring
    have hd1 : 2 * (p1 * u0 - p0 * u1) = 4 * (X * w1 ^ 2) := by
      have h1 := PowerSeries.dissect_three_one_of_eq hL3
      have h2 := PowerSeries.dissect_three_one_of_eq (hprod_phi.trans hR3)
      exact h1.symm.trans h2
    have hsub_eq : p1 * u0 - p0 * u1 = 2 * (X * w1 ^ 2) := by
      ext n; have hn := congrArg (PowerSeries.coeff n) hd1
      simp only [show (2 : ℤ⟦X⟧) = C 2 by rfl, show (4 : ℤ⟦X⟧) = C 4 by rfl,
        PowerSeries.coeff_C_mul] at hn ⊢
      linarith
    have hmul := congrArg (· * (E1 * E2 * E3 ^ 3 * E4 ^ 2 * E6 ^ 2 * E12 ^ 2)) hsub_eq
    calc E2 ^ 3 * E3 ^ 6 * E4 * E12 ^ 3 - E1 ^ 2 * E4 ^ 2 * E6 ^ 9
        = E2 ^ 3 * E3 ^ 6 * E4 * E12 ^ 3 *
            ((Ring.inverse (E1 * E4 * E6) * (E1 * E4 * E6)) * (Ring.inverse E6 * E6)) -
          E1 ^ 2 * E4 ^ 2 * E6 ^ 9 *
            ((Ring.inverse (E3 ^ 2 * E12 ^ 2) * (E3 ^ 2 * E12 ^ 2)) *
              (Ring.inverse (E2 * E3) * (E2 * E3))) := by
            rw [Ring.inverse_mul_cancel _ hup1, Ring.inverse_mul_cancel _ hu6,
              Ring.inverse_mul_cancel _ hup0, Ring.inverse_mul_cancel _ huu1]; ring
      _ = (p1 * u0 - p0 * u1) * (E1 * E2 * E3 ^ 3 * E4 ^ 2 * E6 ^ 2 * E12 ^ 2) := by
            dsimp only [p0, p1, u0, u1]; ring
      _ = 2 * (X * E1 * E2 ^ 3 * E3 ^ 3 * E12 ^ 6) *
            (Ring.inverse (E4 * E6) * (E4 * E6)) ^ 2 := by
            rw [hmul]; dsimp only [w1]; ring
      _ = _ := by rw [Ring.inverse_mul_cancel _ huw1]; ring
  have heq0 :
      E2 ^ 2 * E3 ^ 4 * E4 - 4 * (X * E1 * E2 ^ 2 * E3 * E12 ^ 3) = E1 ^ 4 * E4 * E6 ^ 2 := by
    have h33 := expand_three_pentagonalSeries_cube_mul_inv_dissect_two ℤ
    have hgr := pentagonalSeries_cube_mul_inv_expand_three_dissect_two ℤ
    simp only [← pser_def] at h33 hgr
    have h33c : E2 ^ 2 * E3 ^ 4 * E4 * E12 =
        E1 * E3 * E4 ^ 4 * E6 ^ 2 + X * E1 * E2 ^ 2 * E3 * E12 ^ 4 := by
      have hm := congrArg (· * (E1 * E2 ^ 2 * E3 * E4 * E12)) h33
      have hl : E3 ^ 3 * Ring.inverse E1 * (E1 * E2 ^ 2 * E3 * E4 * E12) =
          E2 ^ 2 * E3 ^ 4 * E4 * E12 := by
        calc _ = E2 ^ 2 * E3 ^ 4 * E4 * E12 * (Ring.inverse E1 * E1) := by ring
          _ = _ := by rw [Ring.inverse_mul_cancel _ hu1, mul_one]
      have hr : (E4 ^ 3 * E6 ^ 2 * Ring.inverse (E2 ^ 2 * E12) + X * E12 ^ 3 * Ring.inverse E4) *
            (E1 * E2 ^ 2 * E3 * E4 * E12) =
          E1 * E3 * E4 ^ 4 * E6 ^ 2 + X * E1 * E2 ^ 2 * E3 * E12 ^ 4 := by
        calc _ = E1 * E3 * E4 ^ 4 * E6 ^ 2 *
                (Ring.inverse (E2 ^ 2 * E12) * (E2 ^ 2 * E12)) +
              X * E1 * E2 ^ 2 * E3 * E12 ^ 4 * (Ring.inverse E4 * E4) := by ring
          _ = _ := by
                rw [Ring.inverse_mul_cancel _ ((hu2.pow 2).mul hu12),
                  Ring.inverse_mul_cancel _ hu4]; ring
      rw [hl, hr] at hm; exact hm
    have hgrc : E1 ^ 4 * E4 * E6 ^ 2 * E12 =
        E1 * E3 * E4 ^ 4 * E6 ^ 2 - 3 * (X * E1 * E2 ^ 2 * E3 * E12 ^ 4) := by
      have hm := congrArg (· * (E1 * E3 * E4 * E6 ^ 2 * E12)) hgr
      have hl : E1 ^ 3 * Ring.inverse E3 * (E1 * E3 * E4 * E6 ^ 2 * E12) =
          E1 ^ 4 * E4 * E6 ^ 2 * E12 := by
        calc _ = E1 ^ 4 * E4 * E6 ^ 2 * E12 * (Ring.inverse E3 * E3) := by ring
          _ = _ := by rw [Ring.inverse_mul_cancel _ hu3, mul_one]
      have hr : (E4 ^ 3 * Ring.inverse E12 -
            3 * (X * E2 ^ 2 * E12 ^ 3 * Ring.inverse (E4 * E6 ^ 2))) *
            (E1 * E3 * E4 * E6 ^ 2 * E12) =
          E1 * E3 * E4 ^ 4 * E6 ^ 2 - 3 * (X * E1 * E2 ^ 2 * E3 * E12 ^ 4) := by
        calc _ = E1 * E3 * E4 ^ 4 * E6 ^ 2 * (Ring.inverse E12 * E12) -
              3 * (X * E1 * E2 ^ 2 * E3 * E12 ^ 4) *
                (Ring.inverse (E4 * E6 ^ 2) * (E4 * E6 ^ 2)) := by ring
          _ = _ := by
                rw [Ring.inverse_mul_cancel _ hu12,
                  Ring.inverse_mul_cancel _ (hu4.mul (hu6.pow 2))]; ring
      rw [hl, hr] at hm; exact hm
    refine hu12.mul_right_cancel ?_
    calc (E2 ^ 2 * E3 ^ 4 * E4 - 4 * (X * E1 * E2 ^ 2 * E3 * E12 ^ 3)) * E12
        = (E2 ^ 2 * E3 ^ 4 * E4 * E12) - 4 * (X * E1 * E2 ^ 2 * E3 * E12 ^ 4) := by ring
      _ = (E1 * E3 * E4 ^ 4 * E6 ^ 2 + X * E1 * E2 ^ 2 * E3 * E12 ^ 4) -
            4 * (X * E1 * E2 ^ 2 * E3 * E12 ^ 4) := by rw [h33c]
      _ = E1 * E3 * E4 ^ 4 * E6 ^ 2 - 3 * (X * E1 * E2 ^ 2 * E3 * E12 ^ 4) := by ring
      _ = E1 ^ 4 * E4 * E6 ^ 2 * E12 := hgrc.symm
  have heqA : 2 * (E1 ^ 2 * E4 * E6 ^ 9) - E2 ^ 3 * E3 ^ 6 * E12 ^ 3 =
      E1 ^ 4 * E2 * E3 ^ 2 * E6 ^ 2 * E12 ^ 3 := by
    refine hu4.mul_left_cancel ?_
    calc E4 * (2 * (E1 ^ 2 * E4 * E6 ^ 9) - E2 ^ 3 * E3 ^ 6 * E12 ^ 3)
        = 2 * (E1 ^ 2 * E4 ^ 2 * E6 ^ 9) - E2 ^ 3 * E3 ^ 6 * E4 * E12 ^ 3 := by ring
      _ = 2 * (E2 ^ 3 * E3 ^ 6 * E4 * E12 ^ 3 - 2 * (X * E1 * E2 ^ 3 * E3 ^ 3 * E12 ^ 6)) -
            E2 ^ 3 * E3 ^ 6 * E4 * E12 ^ 3 := by
            have h' : E1 ^ 2 * E4 ^ 2 * E6 ^ 9 =
                E2 ^ 3 * E3 ^ 6 * E4 * E12 ^ 3 - 2 * (X * E1 * E2 ^ 3 * E3 ^ 3 * E12 ^ 6) := by
              linear_combination -heqC
            rw [h']
      _ = E2 * E3 ^ 2 * E12 ^ 3 *
            (E2 ^ 2 * E3 ^ 4 * E4 - 4 * (X * E1 * E2 ^ 2 * E3 * E12 ^ 3)) := by
            ring
      _ = E2 * E3 ^ 2 * E12 ^ 3 * (E1 ^ 4 * E4 * E6 ^ 2) := by rw [heq0]
      _ = E4 * (E1 ^ 4 * E2 * E3 ^ 2 * E6 ^ 2 * E12 ^ 3) := by ring
  have heq0_3 : E6 ^ 2 * E9 ^ 4 * E12 - 4 * (X ^ 3 * E3 * E6 ^ 2 * E9 * E36 ^ 3) =
      E3 ^ 4 * E12 * E18 ^ 2 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) heq0
    dsimp only [E1, E2, E3, E4, E6, E12] at h
    simp only [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.expand_X,
      expand_pentagonal_eq_pser 3, expand_pser 3 2, expand_pser 3 3, expand_pser 3 4,
      expand_pser 3 6, expand_pser 3 12] at h
    exact h
  have heqA_3 : 2 * (E3 ^ 2 * E12 * E18 ^ 9) - E6 ^ 3 * E9 ^ 6 * E36 ^ 3 =
      E3 ^ 4 * E6 * E9 ^ 2 * E18 ^ 2 * E36 ^ 3 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) heqA
    dsimp only [E1, E2, E3, E4, E6, E12] at h
    simp only [map_sub, map_mul, map_pow, map_ofNat,
      expand_pentagonal_eq_pser 3, expand_pser 3 2, expand_pser 3 3, expand_pser 3 4,
      expand_pser 3 6, expand_pser 3 12] at h
    exact h
  have hprod : E4 * Ring.inverse E1 =
      (E2 * Ring.inverse (E1 ^ 2)) * rescale (-1 : ℤ) (ramanujanPsi ℤ) := by
    let N1 := rescale (-1 : ℤ) E1
    have huN1 : IsUnit N1 := hu1.map _
    have h1alt : N1 * E1 * E4 = E2 ^ 3 := by
      simpa only [← pser_def] using rescale_neg_one_pentagonalSeries_mul ℤ
    have hpsi1 : E1 * ramanujanPsi ℤ = E2 ^ 2 := by
      simpa only [← pser_def] using PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := ℤ)
    have hpsiN : N1 * rescale (-1 : ℤ) (ramanujanPsi ℤ) = E2 ^ 2 := by
      have h := congrArg (rescale (-1 : ℤ)) hpsi1
      rw [map_mul, map_pow, rescale_neg_one_pser_even 2 (by decide)] at h
      exact h
    refine ((hu1.pow 2).mul huN1).mul_right_cancel ?_
    calc E4 * Ring.inverse E1 * (E1 ^ 2 * N1)
        = (N1 * E1 * E4) * (Ring.inverse E1 * E1) := by ring
      _ = E2 ^ 3 := by rw [h1alt, Ring.inverse_mul_cancel _ hu1, mul_one]
      _ = E2 * (N1 * rescale (-1 : ℤ) (ramanujanPsi ℤ)) * (Ring.inverse (E1 ^ 2) * E1 ^ 2) := by
            rw [hpsiN, Ring.inverse_mul_cancel _ (hu1.pow 2)]; ring
      _ = _ := by ring
  let C0 := E6 ^ 4 * E9 ^ 6 * Ring.inverse (E3 ^ 8 * E18 ^ 3)
  let C1 := E6 ^ 3 * E9 ^ 3 * Ring.inverse (E3 ^ 7)
  let C2 := E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 6)
  let B0 := E3 * E12 * E18 ^ 5 * Ring.inverse (E6 ^ 2 * E9 ^ 2 * E36 ^ 2)
  let B1 := E9 * E36 * Ring.inverse E18
  have h212 : E2 * Ring.inverse (E1 ^ 2) = C0 + 2 * (X * C1) + 4 * (X ^ 2 * C2) := by
    have h := expand_two_mul_inv_sq_dissect_three ℤ
    simpa only [← pser_def, C0, C1, C2, mul_assoc] using h
  have hpsi_neg : rescale (-1 : ℤ) (ramanujanPsi ℤ) = B0 - X * B1 := by
    let N3 := rescale (-1 : ℤ) E3
    let N9 := rescale (-1 : ℤ) E9
    have huN3 : IsUnit N3 := hu3.map _
    have huN9 : IsUnit N9 := hu9.map _
    have h3alt : N3 * E3 * E12 = E6 ^ 3 := rescale_neg_one_expand_three_mul ℤ
    have h9alt : N9 * E9 * E36 = E18 ^ 3 := rescale_neg_one_expand_nine_mul ℤ
    have huB0 : IsUnit (E6 ^ 2 * E9 ^ 2 * E36 ^ 2) :=
      ((hu6.pow 2).mul (hu9.pow 2)).mul (hu36.pow 2)
    have hpsi := congrArg (rescale (-1 : ℤ)) (ramanujanPsi_dissect_three_eq ℤ)
    simp only [← pser_def, map_add, map_mul, map_pow, PowerSeries.rescale_X, map_neg, map_one,
      neg_one_mul] at hpsi
    rw [map_ringInverse_of_isUnit _ (hu3.mul hu18), map_ringInverse_of_isUnit _ hu9,
      map_mul (rescale (-1 : ℤ)) E3 E18,
      rescale_neg_one_pser_even 6 (by decide), rescale_neg_one_pser_even 18 (by decide)] at hpsi
    have hp0 : E6 * N9 ^ 2 * Ring.inverse (N3 * E18) = B0 := by
      refine ((huN3.mul hu18).mul huB0).mul_right_cancel ?_
      calc E6 * N9 ^ 2 * Ring.inverse (N3 * E18) * ((N3 * E18) * (E6 ^ 2 * E9 ^ 2 * E36 ^ 2))
          = E6 ^ 3 * (N9 * E9 * E36) ^ 2 * (Ring.inverse (N3 * E18) * (N3 * E18)) := by ring
        _ = (N3 * E3 * E12) * E18 ^ 6 := by
              rw [h9alt, Ring.inverse_mul_cancel _ (huN3.mul hu18), ← h3alt]; ring
        _ = (E3 * E12 * E18 ^ 5) * (Ring.inverse (E6 ^ 2 * E9 ^ 2 * E36 ^ 2) *
              (E6 ^ 2 * E9 ^ 2 * E36 ^ 2)) * (N3 * E18) := by
              rw [Ring.inverse_mul_cancel _ huB0]; ring
        _ = _ := by dsimp only [B0]; ring
    have hp1 : E18 ^ 2 * Ring.inverse N9 = B1 := by
      refine (huN9.mul hu18).mul_right_cancel ?_
      calc E18 ^ 2 * Ring.inverse N9 * (N9 * E18)
          = E18 ^ 3 * (Ring.inverse N9 * N9) := by ring
        _ = N9 * E9 * E36 := by rw [Ring.inverse_mul_cancel _ huN9, mul_one, h9alt]
        _ = E9 * E36 * (Ring.inverse E18 * E18) * N9 := by
              rw [Ring.inverse_mul_cancel _ hu18, mul_one]; ring
        _ = _ := by dsimp only [B1]; ring
    rw [hpsi, hp0]
    change B0 + -X * E18 ^ 2 * Ring.inverse N9 = B0 - X * B1
    calc B0 + -X * E18 ^ 2 * Ring.inverse N9
        = B0 - X * (E18 ^ 2 * Ring.inverse N9) := by ring
      _ = B0 - X * B1 := by rw [hp1]
  have huA : IsUnit (E3 ^ 8 * E18 ^ 3) := (hu3.pow 8).mul (hu18.pow 3)
  have huB0 : IsUnit (E6 ^ 2 * E9 ^ 2 * E36 ^ 2) :=
    ((hu6.pow 2).mul (hu9.pow 2)).mul (hu36.pow 2)
  have huT0 : IsUnit (E3 ^ 3 * E36 ^ 2) := (hu3.pow 3).mul (hu36.pow 2)
  have huT1 : IsUnit (E3 ^ 4 * E18 ^ 2) := (hu3.pow 4).mul (hu18.pow 2)
  have huT2 : IsUnit (E3 ^ 3) := hu3.pow 3
  have hres0 : C0 * B0 - 4 * (X ^ 3 * (C2 * B1)) =
      E12 * E18 ^ 4 * Ring.inverse (E3 ^ 3 * E36 ^ 2) := by
    have huD : IsUnit (E3 ^ 8 * E6 ^ 2 * E9 ^ 2 * E18 ^ 3 * E36 ^ 2) :=
      ((((hu3.pow 8).mul (hu6.pow 2)).mul (hu9.pow 2)).mul (hu18.pow 3)).mul (hu36.pow 2)
    refine huD.mul_right_cancel ?_
    calc (C0 * B0 - 4 * (X ^ 3 * (C2 * B1))) * (E3 ^ 8 * E6 ^ 2 * E9 ^ 2 * E18 ^ 3 * E36 ^ 2)
        = (E6 ^ 4 * E9 ^ 6 * E3 * E12 * E18 ^ 5) *
            ((Ring.inverse (E3 ^ 8 * E18 ^ 3) * (E3 ^ 8 * E18 ^ 3)) *
              (Ring.inverse (E6 ^ 2 * E9 ^ 2 * E36 ^ 2) * (E6 ^ 2 * E9 ^ 2 * E36 ^ 2))) -
          4 * (X ^ 3 * E3 ^ 2 * E6 ^ 4 * E9 ^ 3 * E18 ^ 5 * E36 ^ 3) *
            ((Ring.inverse (E3 ^ 6) * E3 ^ 6) * (Ring.inverse E18 * E18)) := by
            dsimp only [C0, C2, B0, B1]; ring
      _ = E3 * E6 ^ 2 * E9 ^ 2 * E18 ^ 5 *
            (E6 ^ 2 * E9 ^ 4 * E12 - 4 * (X ^ 3 * E3 * E6 ^ 2 * E9 * E36 ^ 3)) := by
            rw [Ring.inverse_mul_cancel _ huA, Ring.inverse_mul_cancel _ huB0,
              Ring.inverse_mul_cancel _ (hu3.pow 6), Ring.inverse_mul_cancel _ hu18]; ring
      _ = E3 * E6 ^ 2 * E9 ^ 2 * E18 ^ 5 * (E3 ^ 4 * E12 * E18 ^ 2) := by rw [heq0_3]
      _ = E12 * E18 ^ 4 * (Ring.inverse (E3 ^ 3 * E36 ^ 2) * (E3 ^ 3 * E36 ^ 2)) *
            (E3 ^ 5 * E6 ^ 2 * E9 ^ 2 * E18 ^ 3) := by
            rw [Ring.inverse_mul_cancel _ huT0]; ring
      _ = _ := by ring
  have hres1 : 2 * (C1 * B0) - C0 * B1 =
      E6 ^ 2 * E9 ^ 3 * E36 * Ring.inverse (E3 ^ 4 * E18 ^ 2) := by
    have huD : IsUnit (E3 ^ 8 * E6 ^ 2 * E9 ^ 2 * E18 ^ 4 * E36 ^ 2) :=
      ((((hu3.pow 8).mul (hu6.pow 2)).mul (hu9.pow 2)).mul (hu18.pow 4)).mul (hu36.pow 2)
    refine huD.mul_right_cancel ?_
    calc (2 * (C1 * B0) - C0 * B1) * (E3 ^ 8 * E6 ^ 2 * E9 ^ 2 * E18 ^ 4 * E36 ^ 2)
        = (2 * (E3 ^ 2 * E6 ^ 3 * E9 ^ 3 * E12 * E18 ^ 9)) *
            ((Ring.inverse (E3 ^ 7) * E3 ^ 7) *
              (Ring.inverse (E6 ^ 2 * E9 ^ 2 * E36 ^ 2) * (E6 ^ 2 * E9 ^ 2 * E36 ^ 2))) -
          (E6 ^ 6 * E9 ^ 9 * E36 ^ 3) *
            ((Ring.inverse (E3 ^ 8 * E18 ^ 3) * (E3 ^ 8 * E18 ^ 3)) *
              (Ring.inverse E18 * E18)) := by
            dsimp only [C0, C1, B0, B1]; ring
      _ = E6 ^ 3 * E9 ^ 3 *
            (2 * (E3 ^ 2 * E12 * E18 ^ 9) - E6 ^ 3 * E9 ^ 6 * E36 ^ 3) := by
            rw [Ring.inverse_mul_cancel _ (hu3.pow 7), Ring.inverse_mul_cancel _ huB0,
              Ring.inverse_mul_cancel _ huA, Ring.inverse_mul_cancel _ hu18]; ring
      _ = E6 ^ 3 * E9 ^ 3 * (E3 ^ 4 * E6 * E9 ^ 2 * E18 ^ 2 * E36 ^ 3) := by rw [heqA_3]
      _ = E6 ^ 2 * E9 ^ 3 * E36 * (Ring.inverse (E3 ^ 4 * E18 ^ 2) * (E3 ^ 4 * E18 ^ 2)) *
            (E3 ^ 4 * E6 ^ 2 * E9 ^ 2 * E18 ^ 2 * E36 ^ 2) := by
            rw [Ring.inverse_mul_cancel _ huT1]; ring
      _ = _ := by ring
  have hres2 : 4 * (C2 * B0) - 2 * (C1 * B1) =
      2 * (E6 * E18 * E36 * Ring.inverse (E3 ^ 3)) := by
    have huD : IsUnit (E3 ^ 7 * E6 ^ 2 * E9 ^ 2 * E18 * E36 ^ 2) :=
      ((((hu3.pow 7).mul (hu6.pow 2)).mul (hu9.pow 2)).mul hu18).mul (hu36.pow 2)
    refine huD.mul_right_cancel ?_
    calc (4 * (C2 * B0) - 2 * (C1 * B1)) * (E3 ^ 7 * E6 ^ 2 * E9 ^ 2 * E18 * E36 ^ 2)
        = (4 * (E3 ^ 2 * E6 ^ 2 * E12 * E18 ^ 9)) *
            ((Ring.inverse (E3 ^ 6) * E3 ^ 6) *
              (Ring.inverse (E6 ^ 2 * E9 ^ 2 * E36 ^ 2) * (E6 ^ 2 * E9 ^ 2 * E36 ^ 2))) -
          (2 * (E6 ^ 5 * E9 ^ 6 * E36 ^ 3)) *
            ((Ring.inverse (E3 ^ 7) * E3 ^ 7) * (Ring.inverse E18 * E18)) := by
            dsimp only [C1, C2, B0, B1]; ring
      _ = 2 * E6 ^ 2 * (2 * (E3 ^ 2 * E12 * E18 ^ 9) - E6 ^ 3 * E9 ^ 6 * E36 ^ 3) := by
            rw [Ring.inverse_mul_cancel _ (hu3.pow 6), Ring.inverse_mul_cancel _ huB0,
              Ring.inverse_mul_cancel _ (hu3.pow 7), Ring.inverse_mul_cancel _ hu18]; ring
      _ = 2 * E6 ^ 2 * (E3 ^ 4 * E6 * E9 ^ 2 * E18 ^ 2 * E36 ^ 3) := by rw [heqA_3]
      _ = 2 * (E6 * E18 * E36 * (Ring.inverse (E3 ^ 3) * E3 ^ 3)) *
            (E3 ^ 4 * E6 ^ 2 * E9 ^ 2 * E18 * E36 ^ 2) := by
            rw [Ring.inverse_mul_cancel _ huT2]; ring
      _ = _ := by ring
  simp only [← pser_def]
  change E4 * Ring.inverse E1 =
    E12 * E18 ^ 4 * Ring.inverse (E3 ^ 3 * E36 ^ 2) +
      X * E6 ^ 2 * E9 ^ 3 * E36 * Ring.inverse (E3 ^ 4 * E18 ^ 2) +
      2 * (X ^ 2 * E6 * E18 * E36 * Ring.inverse (E3 ^ 3))
  rw [hprod, h212, hpsi_neg]
  calc (C0 + 2 * (X * C1) + 4 * (X ^ 2 * C2)) * (B0 - X * B1)
      = (C0 * B0 - 4 * (X ^ 3 * (C2 * B1))) + X * (2 * (C1 * B0) - C0 * B1) +
          X ^ 2 * (4 * (C2 * B0) - 2 * (C1 * B1)) := by ring
    _ = _ := by rw [hres0, hres1, hres2]; ring

end ThreeDissections

end Papers.arxiv_2508_16346
