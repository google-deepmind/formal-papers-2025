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

public import Papers.arxiv_2508_16346.NadjiAhmiaAndTm1

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Congruences Modulo $4$ and $8$ for $\overline{S_3}(n)$

Formalization of the modulo $4$ and modulo $8$ congruences Eq. (4.2), Eq. (4.3), and
Eq. (4.4) for $\overline{S_3}(n)$ together with all intermediate power-series congruences
Eq. (4.5)–Eq. (4.25) from Section 4 (lines 583–720) of K. C. Ajeyakashi,
H. S. Sumanth Bharadwaj, and S. Chandankumar, *Extending Recent Congruence Results on $t$-Schur
Overpartitions* (`arXiv:2508.16346v1`), under standard Lean axioms.

## Main declarations

- Modulo $4$ series congruences:
  `Papers.arxiv_2508_16346.schurOverpartitionSeries_three_zmod4`,
  `Papers.arxiv_2508_16346.dissect_three_zero_schurOverpartitionSeries_three_zmod4`
  (Eq. (4.5)),
  `Papers.arxiv_2508_16346.dissect_six_zero_schurOverpartitionSeries_three_zmod4`
  (Eq. (4.6)),
  `Papers.arxiv_2508_16346.dissect_six_three_schurOverpartitionSeries_three_zmod4`
  (Eq. (4.7)),
  `Papers.arxiv_2508_16346.dissect_three_two_schurOverpartitionSeries_three_zmod4`
  (Eq. (4.15)),
  `Papers.arxiv_2508_16346.dissect_six_two_schurOverpartitionSeries_three_zmod4`
  (Eq. (4.16)),
  `Papers.arxiv_2508_16346.dissect_three_one_schurOverpartitionSeries_three_zmod4`
  (Eq. (4.17)),
  `Papers.arxiv_2508_16346.dissect_six_one_schurOverpartitionSeries_three_zmod4`
  (repaired Eq. (4.19)),
  `Papers.arxiv_2508_16346.tsp3n3220x_literal_false`,
  `Papers.arxiv_2508_16346.dissect_six_four_schurOverpartitionSeries_three_zmod4`
  (Eq. (4.20)).
- Modulo $4$ headline congruences:
  `Papers.arxiv_2508_16346.schurOverpartitionCount_three_three_mul_modEq` (Eq. (4.2)),
  `Papers.arxiv_2508_16346.schurOverpartitionCount_three_two_mul_modEq`,
  `Papers.arxiv_2508_16346.schurOverpartitionCount_three_two_pow_mul_modEq` (Eq. (4.3)).
- Modulo $8$ series congruences:
  `Papers.arxiv_2508_16346.dissect_three_one_schurOverpartitionSeries_three_zmod8`
  (Eq. (4.9)),
  `Papers.arxiv_2508_16346.dissect_six_one_schurOverpartitionSeries_three_zmod8`
  (Eq. (4.10)),
  `Papers.arxiv_2508_16346.dissect_six_four_schurOverpartitionSeries_three_zmod8`
  (Eq. (4.11)),
  `Papers.arxiv_2508_16346.dissect_twelve_four_schurOverpartitionSeries_three_zmod8`
  (Eq. (4.12)),
  `Papers.arxiv_2508_16346.dissect_twelve_ten_schurOverpartitionSeries_three_zmod8`
  (Eq. (4.13)),
  `Papers.arxiv_2508_16346.dissect_twentyFour_sixteen_schurOverpartitionSeries_three_zmod8`
  (lines 644–647),
  `Papers.arxiv_2508_16346.dissect_three_two_schurOverpartitionSeries_three_zmod8`
  (Eq. (4.22)),
  `Papers.arxiv_2508_16346.dissect_six_five_schurOverpartitionSeries_three_zmod8`
  (Eq. (4.23)),
  `Papers.arxiv_2508_16346.dissect_six_two_schurOverpartitionSeries_three_zmod8`
  (Eq. (4.24)),
  `Papers.arxiv_2508_16346.dissect_twelve_eight_schurOverpartitionSeries_three_zmod8`
  (repaired Eq. (4.25)),
  `Papers.arxiv_2508_16346.tsp3n2new3_literal_false`.
- Modulo $8$ headline congruence:
  `Papers.arxiv_2508_16346.schurOverpartitionCount_three_twentyFour_add_sixteen_modEq`
  (Eq. (4.14)),
  `Papers.arxiv_2508_16346.schurOverpartitionCount_three_two_pow_even_add_modEq`
  (Eq. (4.4)).

## Source correspondence

- `t-_Schur_Overpartions.tex`: Section 4, Theorem at lines
  583–592 (Eq. (4.2), Eq. (4.3), Eq. (4.4)) and its proof at lines 594–720.

## Formalization Notes

- Eq. (4.19) (line 675) prints $2 f_2^4 \equiv 2 f_8 \pmod{4}$ for
  $\sum_{n \ge 0} \overline{S_3}(6n + 1) q^n$; the actual reduction modulo $4$ is
  $2 f_2^2 \equiv 2 f_4 \pmod{4}$ (`tsp3n3220x_literal_false` exhibits the mismatch at $n = 4$,
  where $\overline{S_3}(25) \equiv 2 \not\equiv 0 \pmod{4}$). Repaired in
  `dissect_six_one_schurOverpartitionSeries_three_zmod4`.
- Eq. (4.25) (line 716) prints $\overline{S_3}(12n + 6)$ instead of
  $\overline{S_3}(12n + 8)$ when extracting the $q^{2n+1}$-terms of
  $\sum_{n \ge 0} \overline{S_3}(6n + 2) q^n$ (`tsp3n2new3_literal_false` exhibits the mismatch at
  $n = 0$, where $\overline{S_3}(6) = 6 \not\equiv 2 \pmod{8}$). Repaired in
  `dissect_twelve_eight_schurOverpartitionSeries_three_zmod8`.
-/

public section

open PowerSeries (X C expand dissect pentagonalSeries)
open scoped Finset PowerSeries

namespace Papers.arxiv_2508_16346

/-! ### Private Algebraic and Modular Helpers -/

private noncomputable def pser (R : Type*) [CommRing R] (k : ℕ) [NeZero k] : R⟦X⟧ :=
  expand k (NeZero.ne k) (pentagonalSeries R)

private lemma pser_def (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    pser R k = expand k (NeZero.ne k) (pentagonalSeries R) := rfl

private lemma pser_one (R : Type*) [CommRing R] : pser R 1 = pentagonalSeries R := by
  rw [pser_def, PowerSeries.expand_one_apply]

private lemma isUnit_pser {R : Type*} [CommRing R] (k : ℕ) [NeZero k] : IsUnit (pser R k) := by
  rw [pser_def]; exact isUnit_expand_E k

private lemma expand_pentagonal_eq_pser {R : Type*} [CommRing R] (a : ℕ) [NeZero a] :
    expand a (NeZero.ne a) (pentagonalSeries R) = pser R a := rfl

private lemma expand_pser {R : Type*} [CommRing R] (a b : ℕ) [NeZero a] [NeZero b] :
    expand a (NeZero.ne a) (pser R b) = pser R (a * b) := by
  rw [pser_def, pser_def, expand_expand_eq']

private lemma expand_pser_eq {R : Type*} [CommRing R] (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (h : a * b = c) : expand a (NeZero.ne a) (pser R b) = pser R c := by
  subst h; exact expand_pser a b

private lemma expand_congr_pser {R : Type*} [CommRing R] (a b : ℕ) [NeZero b] (ha : a ≠ 0)
    (hab : a = b) : expand a ha (pentagonalSeries R) = pser R b := by
  subst hab; rfl

private lemma map_pser {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ)
    [NeZero k] : PowerSeries.map φ (pser R k) = pser S k := by
  rw [pser_def, pser_def, PowerSeries.map_expand, map_pentagonalSeries_hom]

private lemma constantCoeff_pser {R : Type*} [CommRing R] (k : ℕ) [NeZero k] :
    PowerSeries.constantCoeff (pser R k) = 1 := by
  rw [pser_def, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]

private lemma cc_inv_of_cc_one {R : Type*} [CommRing R] {u : R⟦X⟧} (hu : IsUnit u)
    (hcu : PowerSeries.constantCoeff u = 1) :
    PowerSeries.constantCoeff (Ring.inverse u) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one, hcu, one_mul] at h; exact h

private lemma frac_eq_frac {R : Type*} [CommRing R] {A B C D : R⟦X⟧}
    (huB : IsUnit B) (huD : IsUnit D) (h : A * D = C * B) :
    A * Ring.inverse B = C * Ring.inverse D := by
  refine (huB.mul huD).mul_right_cancel ?_
  calc A * Ring.inverse B * (B * D) = A * D * (Ring.inverse B * B) := by ring
    _ = C * B := by rw [h, Ring.inverse_mul_cancel _ huB, mul_one]
    _ = C * (Ring.inverse D * D) * B := by rw [Ring.inverse_mul_cancel _ huD, mul_one]
    _ = C * Ring.inverse D * (B * D) := by ring

private lemma div_mul_div_eq_div {R : Type*} [CommRing R] {A B C D E F : R⟦X⟧}
    (huB : IsUnit B) (huD : IsUnit D) (huF : IsUnit F) (h : A * C * F = E * B * D) :
    (A * Ring.inverse B) * (C * Ring.inverse D) = E * Ring.inverse F := by
  refine ((huB.mul huD).mul huF).mul_right_cancel ?_
  calc (A * Ring.inverse B) * (C * Ring.inverse D) * (B * D * F)
      = (A * C * F) * (Ring.inverse B * B) * (Ring.inverse D * D) := by ring
    _ = E * B * D := by
        rw [h, Ring.inverse_mul_cancel _ huB, Ring.inverse_mul_cancel _ huD, mul_one, mul_one]
    _ = E * (Ring.inverse F * F) * (B * D) := by
        rw [Ring.inverse_mul_cancel _ huF, mul_one, mul_assoc]
    _ = E * Ring.inverse F * (B * D * F) := by ring

private lemma frac_eq_of_eq_mul {R : Type*} [CommRing R] {A B C : R⟦X⟧}
    (huB : IsUnit B) (h : A = C * B) : A * Ring.inverse B = C := by
  rw [h, mul_assoc, Ring.mul_inverse_cancel _ huB, mul_one]

private lemma natCast_mul_eq_of_map_zmod {d m : ℕ} [NeZero m] (hd : d ∣ m)
    {f g : (ZMod m)⟦X⟧}
    (h : PowerSeries.map (ZMod.castHom hd (ZMod d)) f =
      PowerSeries.map (ZMod.castHom hd (ZMod d)) g) :
    ((m / d : ℕ) : (ZMod m)⟦X⟧) * f = ((m / d : ℕ) : (ZMod m)⟦X⟧) * g := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ← sub_eq_zero, ← map_sub] at hn
  have hdv : (d : ℤ) ∣ ((f.coeff n).val : ℤ) - (g.coeff n).val := by
    have hz : (ZMod.castHom hd (ZMod d)) (((((f.coeff n).val : ℤ) - (g.coeff n).val) : ℤ) :
        ZMod m) = 0 := by
      simpa [ZMod.natCast_zmod_val] using hn
    rw [map_intCast] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hz
  obtain ⟨t, ht⟩ := hdv
  have hmul : (((m / d : ℕ) : ℤ) * ((f.coeff n).val - (g.coeff n).val)) = (m : ℤ) * t := by
    rw [ht, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd]
  have hcast := congrArg (Int.cast : ℤ → ZMod m) hmul
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, ZMod.natCast_zmod_val,
    ZMod.natCast_self, zero_mul, mul_sub, sub_eq_zero] at hcast
  rw [← map_natCast C, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  exact hcast

private lemma two_mul_eq_of_map_zmod2 {f g : (ZMod 4)⟦X⟧}
    (h : PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) f =
      PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) g) :
    (2 : (ZMod 4)⟦X⟧) * f = 2 * g := by
  have h' := natCast_mul_eq_of_map_zmod (by decide : 2 ∣ 4) h
  rwa [show (4 / 2 : ℕ) = 2 by decide, Nat.cast_ofNat] at h'

private lemma two_mul_eq_of_map_zmod4 {f g : (ZMod 8)⟦X⟧}
    (h : PowerSeries.map (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)) f =
      PowerSeries.map (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)) g) :
    (2 : (ZMod 8)⟦X⟧) * f = 2 * g := by
  have h' := natCast_mul_eq_of_map_zmod (by decide : 4 ∣ 8) h
  rwa [show (8 / 4 : ℕ) = 2 by decide, Nat.cast_ofNat] at h'

private lemma four_mul_eq_of_map_zmod2 {f g : (ZMod 8)⟦X⟧}
    (h : PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) f =
      PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) g) :
    (4 : (ZMod 8)⟦X⟧) * f = 4 * g := by
  have h' := natCast_mul_eq_of_map_zmod (by decide : 2 ∣ 8) h
  rwa [show (8 / 2 : ℕ) = 4 by decide, Nat.cast_ofNat] at h'

private lemma pser_sq_zmod2 (k m : ℕ) [NeZero k] [NeZero m] (h : 2 * k = m) :
    pser (ZMod 2) k ^ 2 = pser (ZMod 2) m := by
  subst h; rw [pser_def, pser_def]
  simpa using PowerSeries.expand_pentagonalSeries_pow_prime_pow_zmod
    Nat.prime_two (le_refl 1) (NeZero.ne k) 1

private lemma pentagonal_sq_zmod2 :
    pentagonalSeries (ZMod 2) ^ 2 = pser (ZMod 2) 2 := by
  simpa [pser_one] using pser_sq_zmod2 1 2 rfl

private lemma pser_pow_four_zmod4 (k m : ℕ) [NeZero k] [NeZero m] (h : 2 * k = m) :
    pser (ZMod 4) k ^ 4 = pser (ZMod 4) m ^ 2 := by
  subst h; rw [pser_def, pser_def]
  simpa using PowerSeries.expand_pentagonalSeries_pow_prime_pow_zmod
    Nat.prime_two (by decide : 1 ≤ 2) (NeZero.ne k) 1

private lemma pentagonal_pow_four_zmod4 :
    pentagonalSeries (ZMod 4) ^ 4 = pser (ZMod 4) 2 ^ 2 := by
  simpa [pser_one] using pser_pow_four_zmod4 1 2 rfl

/-! ### Modulo $4$ Series Congruences and Eq. (4.2), Eq. (4.3) -/

section ModFour

/-- Generating series of $\overline{S_3}$ modulo $4$:
`S_3 = f_4 f_6 f_3^2 (f_2 f_{12} f_1^2)^{-1}` in `(ZMod 4)⟦X⟧`. -/
theorem schurOverpartitionSeries_three_zmod4 :
    schurOverpartitionSeries 3 (ZMod 4) =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) *
          pentagonalSeries (ZMod 4) ^ 2) := by
  have hs := schurOverpartitionSeries_eq_euler_ringInverse (R := ZMod 4) (t := 3)
    (by decide) (by decide)
  rw [expand_congr_pser (4 * 3) 12 _ (by decide), expand_congr_pser (2 * 3) 6 _ (by decide)] at hs
  simp only [← pser_def] at hs ⊢
  rw [hs]
  have hu1 : IsUnit (pentagonalSeries (ZMod 4)) := PowerSeries.isUnit_pentagonalSeries (ZMod 4)
  refine frac_eq_frac (((hu1.pow 2).mul (isUnit_pser 4)).mul ((isUnit_pser 6).pow 3))
    (((isUnit_pser 2).mul (isUnit_pser 12)).mul (hu1.pow 2)) ?_
  have h2 := pser_pow_four_zmod4 2 4 rfl
  have h6 := pser_pow_four_zmod4 6 12 rfl
  calc pser (ZMod 4) 2 ^ 3 * pser (ZMod 4) 3 ^ 2 * pser (ZMod 4) 12 *
        (pser (ZMod 4) 2 * pser (ZMod 4) 12 * pentagonalSeries (ZMod 4) ^ 2)
      = pser (ZMod 4) 2 ^ 4 * pser (ZMod 4) 3 ^ 2 * pser (ZMod 4) 12 ^ 2 *
          pentagonalSeries (ZMod 4) ^ 2 := by ring
    _ = pser (ZMod 4) 4 ^ 2 * pser (ZMod 4) 3 ^ 2 * pser (ZMod 4) 6 ^ 4 *
          pentagonalSeries (ZMod 4) ^ 2 := by rw [h2, ← h6]
    _ = _ := by ring

/-- Congruence Eq. (4.5) in `(ZMod 4)⟦X⟧`:
`dissect 3 0 (S_3) = f_4 f_6 f_3^2 (f_2 f_{12} f_1^2)^{-1}`. -/
theorem dissect_three_zero_schurOverpartitionSeries_three_zmod4 :
    dissect 3 0 (schurOverpartitionSeries 3 (ZMod 4)) =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) *
          pentagonalSeries (ZMod 4) ^ 2) := by
  have h := dissect_three_zero_schurOverpartitionSeries_three_mul (l := 1) ⟨0, rfl⟩ (ZMod 4)
  have h4zero : (4 : (ZMod 4)⟦X⟧) = 0 := by
    rw [show (4 : (ZMod 4)⟦X⟧) = C 4 from rfl, show (4 : ZMod 4) = 0 by decide, map_zero]
  rw [h4zero, zero_mul, sub_zero, expand_congr_pser 1 1 _ rfl,
    expand_congr_pser (2 * 1) 2 _ (by decide), expand_congr_pser (4 * 1) 4 _ (by decide),
    pser_one] at h
  simp only [show (3 * 1 : ℕ) = 3 from rfl, ← pser_def] at h ⊢
  rw [h]
  have hu1 : IsUnit (pentagonalSeries (ZMod 4)) := PowerSeries.isUnit_pentagonalSeries (ZMod 4)
  refine frac_eq_frac
    ((((hu1.pow 8).mul (isUnit_pser 6)).mul (isUnit_pser 12)).mul ((isUnit_pser 2).pow 3))
    (((isUnit_pser 2).mul (isUnit_pser 12)).mul (hu1.pow 2)) ?_
  have h1 := pentagonal_pow_four_zmod4
  have h3 := pser_pow_four_zmod4 3 6 rfl
  calc pser (ZMod 4) 2 ^ 4 * pser (ZMod 4) 3 ^ 6 * pentagonalSeries (ZMod 4) ^ 2 *
        pser (ZMod 4) 4 * (pser (ZMod 4) 2 * pser (ZMod 4) 12 * pentagonalSeries (ZMod 4) ^ 2)
      = pentagonalSeries (ZMod 4) ^ 4 * pser (ZMod 4) 2 ^ 3 * pser (ZMod 4) 2 ^ 2 *
          pser (ZMod 4) 3 ^ 2 * pser (ZMod 4) 3 ^ 4 * pser (ZMod 4) 4 * pser (ZMod 4) 12 := by
          ring
    _ = pentagonalSeries (ZMod 4) ^ 4 * pser (ZMod 4) 2 ^ 3 * pentagonalSeries (ZMod 4) ^ 4 *
          pser (ZMod 4) 3 ^ 2 * pser (ZMod 4) 6 ^ 2 * pser (ZMod 4) 4 * pser (ZMod 4) 12 := by
          rw [← h1, h3]
    _ = _ := by ring

/-- Congruence Eq. (4.2): `\overline{S_3}(3n) ≡ \overline{S_3}(n) [MOD 4]`. -/
theorem schurOverpartitionCount_three_three_mul_modEq (n : ℕ) :
    schurOverpartitionCount 3 (3 * n) ≡ schurOverpartitionCount 3 n [MOD 4] := by
  have h := congrArg (PowerSeries.coeff n)
    (dissect_three_zero_schurOverpartitionSeries_three_zmod4.trans
      schurOverpartitionSeries_three_zmod4.symm)
  rw [PowerSeries.coeff_dissect, add_zero, coeff_schurOverpartitionSeries,
    coeff_schurOverpartitionSeries, ZMod.natCast_eq_natCast_iff] at h
  exact h

private lemma dissect_three_zero_schurOverpartitionSeries_three_zmod4_two_form :
    dissect 3 0 (schurOverpartitionSeries 3 (ZMod 4)) =
      expand 2 (NeZero.ne 2) (pser (ZMod 4) 2 ^ 5 * pser (ZMod 4) 3 ^ 2 * pser (ZMod 4) 6 *
          Ring.inverse (pentagonalSeries (ZMod 4) ^ 6 * pser (ZMod 4) 4 * pser (ZMod 4) 12)) +
        X * expand 2 (NeZero.ne 2) (2 * (pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 3 ^ 3 *
          pser (ZMod 4) 4 * pser (ZMod 4) 12 *
          Ring.inverse (pentagonalSeries (ZMod 4) ^ 5 * pser (ZMod 4) 6 ^ 2))) := by
  have h30 := dissect_three_zero_schurOverpartitionSeries_three_zmod4
  have h32 := expand_three_pentagonalSeries_sq_mul_inv_sq_dissect_two (ZMod 4)
  simp only [← pser_def] at h30 h32
  let E1 := pentagonalSeries (ZMod 4)
  let E2 := pser (ZMod 4) 2; let E3 := pser (ZMod 4) 3; let E4 := pser (ZMod 4) 4
  let E6 := pser (ZMod 4) 6; let E8 := pser (ZMod 4) 8; let E12 := pser (ZMod 4) 12
  let E24 := pser (ZMod 4) 24
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries (ZMod 4)
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu4 : IsUnit E4 := isUnit_pser 4
  have hu6 : IsUnit E6 := isUnit_pser 6; have hu12 : IsUnit E12 := isUnit_pser 12
  let C0 := E2 * E3 * Ring.inverse (E1 * E6)
  let A0 := E2 ^ 4 * E3 * E6 ^ 2 * Ring.inverse (E1 ^ 5 * E4 * E12)
  let B0 := E2 * E3 ^ 2 * E4 * E12 * Ring.inverse (E1 ^ 4 * E6)
  have hC0 : expand 2 (NeZero.ne 2) C0 = E4 * E6 * Ring.inverse (E2 * E12) := by
    dsimp only [C0, E1, E2, E3, E4, E6, E12]
    rw [map_mul, map_mul, map_ringInverse_of_isUnit _ (hu1.mul hu6), map_mul,
      expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3, expand_pser 2 6]
  have hA0 : expand 2 (NeZero.ne 2) A0 = E4 ^ 4 * E6 * E12 ^ 2 *
      Ring.inverse (E2 ^ 5 * E8 * E24) := by
    dsimp only [A0, E1, E2, E3, E4, E6, E8, E12, E24]
    rw [map_mul, map_mul, map_mul, map_pow, map_pow,
      map_ringInverse_of_isUnit _ (((hu1.pow 5).mul hu4).mul hu12), map_mul, map_mul, map_pow,
      expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3, expand_pser 2 6,
      expand_pser 2 4, expand_pser 2 12]
  have hB0 : expand 2 (NeZero.ne 2) B0 = E4 * E6 ^ 2 * E8 * E24 *
      Ring.inverse (E2 ^ 4 * E12) := by
    dsimp only [B0, E1, E2, E3, E4, E6, E8, E12, E24]
    rw [map_mul, map_mul, map_mul, map_mul, map_pow,
      map_ringInverse_of_isUnit _ ((hu1.pow 4).mul hu6), map_mul, map_pow,
      expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3, expand_pser 2 4,
      expand_pser 2 12, expand_pser 2 6]
  have hfac : dissect 3 0 (schurOverpartitionSeries 3 (ZMod 4)) =
      expand 2 (NeZero.ne 2) C0 * (E3 ^ 2 * Ring.inverse (E1 ^ 2)) := by
    rw [h30, hC0]; symm
    exact div_mul_div_eq_div (hu2.mul hu12) (hu1.pow 2) ((hu2.mul hu12).mul (hu1.pow 2)) (by ring)
  have h32' : E3 ^ 2 * Ring.inverse (E1 ^ 2) =
      expand 2 (NeZero.ne 2) A0 + X * expand 2 (NeZero.ne 2) (2 * B0) := by
    rw [h32, hA0, map_mul, map_ofNat, hB0]; ring
  have hCA : C0 * A0 = E2 ^ 5 * E3 ^ 2 * E6 * Ring.inverse (E1 ^ 6 * E4 * E12) :=
    div_mul_div_eq_div (hu1.mul hu6) (((hu1.pow 5).mul hu4).mul hu12)
      (((hu1.pow 6).mul hu4).mul hu12) (by ring)
  have hCB : C0 * (2 * B0) =
      2 * (E2 ^ 2 * E3 ^ 3 * E4 * E12 * Ring.inverse (E1 ^ 5 * E6 ^ 2)) := by
    rw [show C0 * (2 * B0) = 2 * (C0 * B0) by ring]
    exact congrArg (2 * ·) (div_mul_div_eq_div (hu1.mul hu6) ((hu1.pow 4).mul hu6)
      ((hu1.pow 5).mul (hu6.pow 2)) (by ring))
  rw [hfac, h32', ← hCA, ← hCB]
  simp only [map_mul, map_ofNat]
  ring

/-- Congruence Eq. (4.6) in `(ZMod 4)⟦X⟧`:
`dissect 6 0 (S_3) = f_4 f_6 f_3^2 (f_2 f_{12} f_1^2)^{-1}`. -/
theorem dissect_six_zero_schurOverpartitionSeries_three_zmod4 :
    dissect 6 0 (schurOverpartitionSeries 3 (ZMod 4)) =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) *
          pentagonalSeries (ZMod 4) ^ 2) := by
  change dissect (3 * 2) (3 * 0 + 0) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_zero_of_eq
    dissect_three_zero_schurOverpartitionSeries_three_zmod4_two_form]
  simp only [← pser_def]
  have hu1 : IsUnit (pentagonalSeries (ZMod 4)) := PowerSeries.isUnit_pentagonalSeries (ZMod 4)
  refine frac_eq_frac (((hu1.pow 6).mul (isUnit_pser 4)).mul (isUnit_pser 12))
    (((isUnit_pser 2).mul (isUnit_pser 12)).mul (hu1.pow 2)) ?_
  have h1 := pentagonal_pow_four_zmod4
  have h2 := pser_pow_four_zmod4 2 4 rfl
  calc pser (ZMod 4) 2 ^ 5 * pser (ZMod 4) 3 ^ 2 * pser (ZMod 4) 6 *
        (pser (ZMod 4) 2 * pser (ZMod 4) 12 * pentagonalSeries (ZMod 4) ^ 2)
      = pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 2 ^ 4 *
          pser (ZMod 4) 3 ^ 2 * pser (ZMod 4) 6 * pser (ZMod 4) 12 := by ring
    _ = pentagonalSeries (ZMod 4) ^ 2 * pentagonalSeries (ZMod 4) ^ 4 * pser (ZMod 4) 4 ^ 2 *
          pser (ZMod 4) 3 ^ 2 * pser (ZMod 4) 6 * pser (ZMod 4) 12 := by rw [← h1, h2]
    _ = _ := by ring

/-- Congruence Eq. (4.7) in `(ZMod 4)⟦X⟧`:
`dissect 6 3 (S_3) = 2 f_2^2 f_3^3 f_1^{-1}`. -/
theorem dissect_six_three_schurOverpartitionSeries_three_zmod4 :
    dissect 6 3 (schurOverpartitionSeries 3 (ZMod 4)) =
      2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 2 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 4))) := by
  change dissect (3 * 2) (3 * 1 + 0) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_one_of_eq
    dissect_three_zero_schurOverpartitionSeries_three_zmod4_two_form]
  simp only [← pser_def]
  refine two_mul_eq_of_map_zmod2 ?_
  have huL : IsUnit (pentagonalSeries (ZMod 4) ^ 5 * pser (ZMod 4) 6 ^ 2) :=
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 5).mul ((isUnit_pser 6).pow 2)
  have huR : IsUnit (pentagonalSeries (ZMod 4)) := PowerSeries.isUnit_pentagonalSeries (ZMod 4)
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huL,
    map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow,
    map_ringInverse_of_isUnit _ huR, map_pentagonalSeries_hom, map_pser, map_pser, map_pser,
    map_pser, map_pser]
  refine frac_eq_frac
    (((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).pow 5).mul ((isUnit_pser 6).pow 2))
    (PowerSeries.isUnit_pentagonalSeries (ZMod 2)) ?_
  have h1 := pentagonal_sq_zmod2
  have h2 := pser_sq_zmod2 2 4 rfl
  have h6 := pser_sq_zmod2 6 12 rfl
  calc pser (ZMod 2) 2 ^ 2 * pser (ZMod 2) 3 ^ 3 * pser (ZMod 2) 4 * pser (ZMod 2) 12 *
        pentagonalSeries (ZMod 2)
      = pser (ZMod 2) 2 ^ 2 * pser (ZMod 2) 3 ^ 3 * (pentagonalSeries (ZMod 2) ^ 2) ^ 2 *
          pser (ZMod 2) 6 ^ 2 * pentagonalSeries (ZMod 2) := by rw [h1, h2, h6]
    _ = _ := by ring

/-- Congruence Eq. (4.15) in `(ZMod 4)⟦X⟧`:
`dissect 3 2 (S_3) = 2 f_6^3 f_2^{-1}`. -/
theorem dissect_three_two_schurOverpartitionSeries_three_zmod4 :
    dissect 3 2 (schurOverpartitionSeries 3 (ZMod 4)) =
      2 * (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 3 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)))) := by
  have h := dissect_three_two_schurOverpartitionSeries_three_mul (l := 1) ⟨0, rfl⟩ (ZMod 4)
  have h4zero : (4 : (ZMod 4)⟦X⟧) = 0 := by
    rw [show (4 : (ZMod 4)⟦X⟧) = C 4 from rfl, show (4 : ZMod 4) = 0 by decide, map_zero]
  have hneg2 : -(2 : (ZMod 4)⟦X⟧) = 2 := by
    rw [show (2 : (ZMod 4)⟦X⟧) = C 2 from rfl, ← map_neg]
    exact congrArg C (by decide : -(2 : ZMod 4) = 2)
  rw [h4zero, zero_mul, zero_sub, ← neg_mul, hneg2, expand_congr_pser 1 1 _ rfl,
    expand_congr_pser (2 * 1) 2 _ (by decide), expand_congr_pser (4 * 1) 4 _ (by decide),
    pser_one] at h
  simp only [show (3 * 1 : ℕ) = 3 from rfl, ← pser_def] at h ⊢
  rw [h]
  refine two_mul_eq_of_map_zmod2 ?_
  have huL : IsUnit (pentagonalSeries (ZMod 4) ^ 8 * pser (ZMod 4) 6 ^ 4 *
      pser (ZMod 4) 4 * pser (ZMod 4) 2 ^ 3) :=
    ((((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 8).mul ((isUnit_pser 6).pow 4)).mul
      (isUnit_pser 4)).mul ((isUnit_pser 2).pow 3)
  rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    map_ringInverse_of_isUnit _ huL, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
    map_mul, map_pow, map_ringInverse_of_isUnit _ (isUnit_pser 2), map_pentagonalSeries_hom,
    map_pser, map_pser, map_pser, map_pser, map_pser]
  refine frac_eq_frac
    (((((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).pow 8).mul ((isUnit_pser 6).pow 4)).mul
      (isUnit_pser 4)).mul ((isUnit_pser 2).pow 3))
    (isUnit_pser 2) ?_
  have h1 := pentagonal_sq_zmod2
  have h3 := pser_sq_zmod2 3 6 rfl
  have h6 := pser_sq_zmod2 6 12 rfl
  calc pser (ZMod 2) 2 ^ 5 * pser (ZMod 2) 3 ^ 6 * pser (ZMod 2) 12 ^ 2 *
        pentagonalSeries (ZMod 2) ^ 2 * pser (ZMod 2) 4 * pser (ZMod 2) 2
      = pser (ZMod 2) 2 ^ 5 * (pser (ZMod 2) 3 ^ 2) ^ 3 * pser (ZMod 2) 12 ^ 2 *
          pentagonalSeries (ZMod 2) ^ 2 * pser (ZMod 2) 4 * pser (ZMod 2) 2 := by ring
    _ = pser (ZMod 2) 2 ^ 5 * pser (ZMod 2) 6 ^ 3 * (pser (ZMod 2) 6 ^ 2) ^ 2 *
          pser (ZMod 2) 2 * pser (ZMod 2) 4 * pser (ZMod 2) 2 := by rw [h3, ← h6, h1]
    _ = pser (ZMod 2) 6 ^ 3 * (pser (ZMod 2) 2 ^ 4 * pser (ZMod 2) 6 ^ 4 *
          pser (ZMod 2) 4 * pser (ZMod 2) 2 ^ 3) := by ring
    _ = _ := by rw [← h1]; ring

/-- Congruence Eq. (4.16) in `(ZMod 4)⟦X⟧`:
`dissect 6 2 (S_3) = 2 f_3^3 f_1^{-1}`. -/
theorem dissect_six_two_schurOverpartitionSeries_three_zmod4 :
    dissect 6 2 (schurOverpartitionSeries 3 (ZMod 4)) =
      2 * (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 4))) := by
  change dissect (3 * 2) (3 * 0 + 2) _ = _
  rw [← dissect_dissect]
  have h := dissect_three_two_schurOverpartitionSeries_three_zmod4
  have hu1 : IsUnit (pentagonalSeries (ZMod 4)) := PowerSeries.isUnit_pentagonalSeries (ZMod 4)
  have heq : dissect 3 2 (schurOverpartitionSeries 3 (ZMod 4)) =
      expand 2 (NeZero.ne 2) (2 * (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 4)))) + X * expand 2 (NeZero.ne 2) 0 := by
    rw [h, map_zero, mul_zero, add_zero, map_mul, map_ofNat, map_mul, map_pow,
      map_ringInverse_of_isUnit _ hu1]
    simp only [← pser_def, expand_pentagonal_eq_pser 2, expand_pser_eq 2 3 6 rfl]
  exact PowerSeries.dissect_two_zero_of_eq heq

/-- Congruence Eq. (4.17) in `(ZMod 4)⟦X⟧`:
`dissect 3 1 (S_3) = 2 f_3^3 f_1^{-1}`. -/
theorem dissect_three_one_schurOverpartitionSeries_three_zmod4 :
    dissect 3 1 (schurOverpartitionSeries 3 (ZMod 4)) =
      2 * (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 4))) := by
  have h := dissect_three_one_schurOverpartitionSeries_three_mul (l := 1) ⟨0, rfl⟩ (ZMod 4)
  have h8zero : (8 : (ZMod 4)⟦X⟧) = 0 := by
    rw [show (8 : (ZMod 4)⟦X⟧) = C 8 from rfl, show (8 : ZMod 4) = 0 by decide, map_zero]
  rw [h8zero, zero_mul, sub_zero, expand_congr_pser 1 1 _ rfl,
    expand_congr_pser (2 * 1) 2 _ (by decide), expand_congr_pser (4 * 1) 4 _ (by decide),
    pser_one] at h
  simp only [show (3 * 1 : ℕ) = 3 from rfl, ← pser_def] at h ⊢
  rw [h]
  refine two_mul_eq_of_map_zmod2 ?_
  have huL : IsUnit (pentagonalSeries (ZMod 4) ^ 7 * pser (ZMod 4) 2 ^ 3 * pser (ZMod 4) 12) :=
    (((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 7).mul ((isUnit_pser 2).pow 3)).mul
      (isUnit_pser 12)
  have huR : IsUnit (pentagonalSeries (ZMod 4)) := PowerSeries.isUnit_pentagonalSeries (ZMod 4)
  rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    map_ringInverse_of_isUnit _ huL, map_mul, map_mul, map_pow, map_pow, map_mul, map_pow,
    map_ringInverse_of_isUnit _ huR, map_pentagonalSeries_hom, map_pser, map_pser, map_pser,
    map_pser, map_pser]
  refine frac_eq_frac
    ((((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).pow 7).mul ((isUnit_pser 2).pow 3)).mul
      (isUnit_pser 12))
    (PowerSeries.isUnit_pentagonalSeries (ZMod 2)) ?_
  have h1 := pentagonal_sq_zmod2
  have h2 := pser_sq_zmod2 2 4 rfl
  have h6 := pser_sq_zmod2 6 12 rfl
  calc pser (ZMod 2) 2 ^ 3 * pser (ZMod 2) 3 ^ 3 * pser (ZMod 2) 6 ^ 2 *
        pentagonalSeries (ZMod 2) ^ 2 * pser (ZMod 2) 4 * pentagonalSeries (ZMod 2)
      = pser (ZMod 2) 2 ^ 3 * pser (ZMod 2) 3 ^ 3 * pser (ZMod 2) 12 *
          pentagonalSeries (ZMod 2) ^ 2 * (pentagonalSeries (ZMod 2) ^ 2) ^ 2 *
          pentagonalSeries (ZMod 2) := by rw [h6, ← h2, ← h1]
    _ = _ := by ring

private lemma dissect_three_one_schurOverpartitionSeries_three_zmod4_two_form :
    dissect 3 1 (schurOverpartitionSeries 3 (ZMod 4)) =
      expand 2 (NeZero.ne 2) (2 * (pser (ZMod 4) 2 ^ 3 * pser (ZMod 4) 3 ^ 2 *
          Ring.inverse (pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 6))) +
        X * expand 2 (NeZero.ne 2) (2 * (pser (ZMod 4) 6 ^ 3 *
          Ring.inverse (pser (ZMod 4) 2))) := by
  rw [dissect_three_one_schurOverpartitionSeries_three_zmod4,
    expand_three_pentagonalSeries_cube_mul_inv_dissect_two (ZMod 4)]
  have huA : IsUnit (pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 6) :=
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 2).mul (isUnit_pser 6)
  rw [map_mul, map_ofNat, map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huA,
    map_mul, map_pow, map_mul, map_ofNat, map_mul, map_pow,
    map_ringInverse_of_isUnit _ (isUnit_pser 2)]
  simp only [← pser_def, expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3,
    expand_pser 2 6, Nat.reduceMul]
  ring

/-- Repaired Eq. (4.19) in `(ZMod 4)⟦X⟧`:
`dissect 6 1 (S_3) = 2 f_4` (the source prints `2 f_2^4 ≡ 2 f_8`, which fails at `n = 4`). -/
theorem dissect_six_one_schurOverpartitionSeries_three_zmod4 :
    dissect 6 1 (schurOverpartitionSeries 3 (ZMod 4)) =
      2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) := by
  change dissect (3 * 2) (3 * 0 + 1) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_zero_of_eq
    dissect_three_one_schurOverpartitionSeries_three_zmod4_two_form]
  simp only [← pser_def]
  refine two_mul_eq_of_map_zmod2 ?_
  have huL : IsUnit (pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 6) :=
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 2).mul (isUnit_pser 6)
  rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huL, map_mul, map_pow,
    map_pentagonalSeries_hom, map_pser, map_pser, map_pser, map_pser]
  refine frac_eq_of_eq_mul
    (((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).pow 2).mul (isUnit_pser 6)) ?_
  have h1 := pentagonal_sq_zmod2
  have h2 := pser_sq_zmod2 2 4 rfl
  have h3 := pser_sq_zmod2 3 6 rfl
  calc pser (ZMod 2) 2 ^ 3 * pser (ZMod 2) 3 ^ 2
      = pser (ZMod 2) 2 ^ 2 * (pser (ZMod 2) 2 * pser (ZMod 2) 6) := by rw [h3]; ring
    _ = _ := by rw [h2, ← h1]

/-- Counterexample showing literal Eq. (4.19) (source line 675, claiming
`dissect 6 1 (S_3) ≡ 2 f_8 (mod 4)`) fails at `n = 4` (`\overline{S_3}(25) ≡ 2 ≠ 0 (mod 4)`). -/
theorem tsp3n3220x_literal_false :
    ∃ n : ℕ,
      (dissect 6 1 (schurOverpartitionSeries 3 (ZMod 4))).coeff n ≠
        (2 * expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4))).coeff n := by
  refine ⟨4, ?_⟩
  rw [dissect_six_one_schurOverpartitionSeries_three_zmod4,
    show (2 : (ZMod 4)⟦X⟧) = C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  have h4 : (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4))).coeff 4 = -1 := by
    change (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4))).coeff (4 * 1) = -1
    rw [PowerSeries.coeff_expand_mul]
    simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal (R := ZMod 4) 1
  have h8 : (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4))).coeff 4 = 0 := by
    rw [PowerSeries.coeff_expand]
    exact ite_eq_right_iff.mpr (by decide)
  rw [h4, h8]
  decide

/-- Congruence Eq. (4.20) in `(ZMod 4)⟦X⟧`:
`dissect 6 4 (S_3) = 2 f_6^3 f_2^{-1}`. -/
theorem dissect_six_four_schurOverpartitionSeries_three_zmod4 :
    dissect 6 4 (schurOverpartitionSeries 3 (ZMod 4)) =
      2 * (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 3 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)))) := by
  change dissect (3 * 2) (3 * 1 + 1) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_one_of_eq
    dissect_three_one_schurOverpartitionSeries_three_zmod4_two_form]
  simp only [← pser_def]

/-- Doubling congruence modulo $4$: for all `m : ℕ`,
`\overline{S_3}(2m) ≡ \overline{S_3}(m) [MOD 4]`. -/
theorem schurOverpartitionCount_three_two_mul_modEq (m : ℕ) :
    schurOverpartitionCount 3 (2 * m) ≡ schurOverpartitionCount 3 m [MOD 4] := by
  have hm : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
  have hlt : m % 3 < 3 := Nat.mod_lt m (by decide)
  set q := m / 3
  interval_cases hr : m % 3
  · rw [hm, add_zero, show 2 * (3 * q) = 6 * q + 0 by ring]
    have h := congrArg (PowerSeries.coeff q)
      (dissect_six_zero_schurOverpartitionSeries_three_zmod4.trans
        dissect_three_zero_schurOverpartitionSeries_three_zmod4.symm)
    rw [PowerSeries.coeff_dissect, PowerSeries.coeff_dissect, add_zero,
      coeff_schurOverpartitionSeries, coeff_schurOverpartitionSeries,
      ZMod.natCast_eq_natCast_iff] at h
    simpa using h
  · rw [hm, show 2 * (3 * q + 1) = 6 * q + 2 by ring]
    have h := congrArg (PowerSeries.coeff q)
      (dissect_six_two_schurOverpartitionSeries_three_zmod4.trans
        dissect_three_one_schurOverpartitionSeries_three_zmod4.symm)
    rw [PowerSeries.coeff_dissect, PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries,
      coeff_schurOverpartitionSeries, ZMod.natCast_eq_natCast_iff] at h
    exact h
  · rw [hm, show 2 * (3 * q + 2) = 6 * q + 4 by ring]
    have h := congrArg (PowerSeries.coeff q)
      (dissect_six_four_schurOverpartitionSeries_three_zmod4.trans
        dissect_three_two_schurOverpartitionSeries_three_zmod4.symm)
    rw [PowerSeries.coeff_dissect, PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries,
      coeff_schurOverpartitionSeries, ZMod.natCast_eq_natCast_iff] at h
    exact h

private lemma schurOverpartitionCount_three_two_pow_mul_all (m α : ℕ) :
    schurOverpartitionCount 3 (2 ^ α * m) ≡ schurOverpartitionCount 3 m [MOD 4] := by
  induction α with
  | zero => simp [Nat.ModEq.refl]
  | succ α ih =>
    rw [pow_succ', mul_assoc]
    exact (schurOverpartitionCount_three_two_mul_modEq _).trans ih

/-- Congruence Eq. (4.3): for all `n α j : ℕ` with `j ≤ 2`,
`\overline{S_3}(2^α (3n + j)) ≡ \overline{S_3}(3n + j) [MOD 4]`. -/
theorem schurOverpartitionCount_three_two_pow_mul_modEq (n α j : ℕ) (hj : j ≤ 2) :
    schurOverpartitionCount 3 (2 ^ α * (3 * n + j)) ≡
      schurOverpartitionCount 3 (3 * n + j) [MOD 4] := by
  interval_cases j <;> exact schurOverpartitionCount_three_two_pow_mul_all _ α

end ModFour

/-! ### Modulo $8$ Series Congruences and Eq. (4.4) -/

section ModEight

/-- Congruence Eq. (4.9) in `(ZMod 8)⟦X⟧`:
`dissect 3 1 (S_3) = 2 f_4 f_6^2 f_3^3 (f_2^2 f_{12} f_1)^{-1}`. -/
theorem dissect_three_one_schurOverpartitionSeries_three_zmod8 :
    dissect 3 1 (schurOverpartitionSeries 3 (ZMod 8)) =
      2 * (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 3 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) *
          pentagonalSeries (ZMod 8))) := by
  have h := dissect_three_one_schurOverpartitionSeries_three_mul (l := 1) ⟨0, rfl⟩ (ZMod 8)
  have h8zero : (8 : (ZMod 8)⟦X⟧) = 0 := by
    rw [show (8 : (ZMod 8)⟦X⟧) = C 8 from rfl, show (8 : ZMod 8) = 0 by decide, map_zero]
  rw [h8zero, zero_mul, sub_zero, expand_congr_pser 1 1 _ rfl,
    expand_congr_pser (2 * 1) 2 _ (by decide), expand_congr_pser (4 * 1) 4 _ (by decide),
    pser_one] at h
  simp only [show (3 * 1 : ℕ) = 3 from rfl, ← pser_def] at h ⊢
  rw [h]
  refine two_mul_eq_of_map_zmod4 ?_
  have huL : IsUnit (pentagonalSeries (ZMod 8) ^ 7 * pser (ZMod 8) 2 ^ 3 * pser (ZMod 8) 12) :=
    (((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).pow 7).mul ((isUnit_pser 2).pow 3)).mul
      (isUnit_pser 12)
  have huR : IsUnit (pser (ZMod 8) 2 ^ 2 * pser (ZMod 8) 12 * pentagonalSeries (ZMod 8)) :=
    (((isUnit_pser 2).pow 2).mul (isUnit_pser 12)).mul
      (PowerSeries.isUnit_pentagonalSeries (ZMod 8))
  rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    map_ringInverse_of_isUnit _ huL, map_mul, map_mul, map_pow, map_pow,
    map_mul, map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huR,
    map_mul, map_mul, map_pow, map_pentagonalSeries_hom, map_pser, map_pser, map_pser,
    map_pser, map_pser]
  refine frac_eq_frac
    ((((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 7).mul ((isUnit_pser 2).pow 3)).mul
      (isUnit_pser 12))
    ((((isUnit_pser 2).pow 2).mul (isUnit_pser 12)).mul
      (PowerSeries.isUnit_pentagonalSeries (ZMod 4))) ?_
  have h1 := pentagonal_pow_four_zmod4
  calc pser (ZMod 4) 2 ^ 3 * pser (ZMod 4) 3 ^ 3 * pser (ZMod 4) 6 ^ 2 *
        pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 4 *
        (pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 12 * pentagonalSeries (ZMod 4))
      = pser (ZMod 4) 2 ^ 2 * pentagonalSeries (ZMod 4) ^ 3 * pser (ZMod 4) 2 ^ 3 *
          pser (ZMod 4) 3 ^ 3 * pser (ZMod 4) 4 * pser (ZMod 4) 6 ^ 2 * pser (ZMod 4) 12 := by
          ring
    _ = pentagonalSeries (ZMod 4) ^ 4 * pentagonalSeries (ZMod 4) ^ 3 * pser (ZMod 4) 2 ^ 3 *
          pser (ZMod 4) 3 ^ 3 * pser (ZMod 4) 4 * pser (ZMod 4) 6 ^ 2 * pser (ZMod 4) 12 := by
          rw [← h1]
    _ = _ := by ring

private lemma dissect_three_one_schurOverpartitionSeries_three_zmod8_two_form :
    dissect 3 1 (schurOverpartitionSeries 3 (ZMod 8)) =
      expand 2 (NeZero.ne 2) (2 * (pser (ZMod 8) 2 ^ 4 * pser (ZMod 8) 3 ^ 4 *
          Ring.inverse (pentagonalSeries (ZMod 8) ^ 4 * pser (ZMod 8) 6 ^ 2))) +
        X * expand 2 (NeZero.ne 2) (2 * (pser (ZMod 8) 3 ^ 2 * pser (ZMod 8) 6 ^ 2 *
          Ring.inverse (pentagonalSeries (ZMod 8) ^ 2))) := by
  have h31 := dissect_three_one_schurOverpartitionSeries_three_zmod8
  have h33 := expand_three_pentagonalSeries_cube_mul_inv_dissect_two (ZMod 8)
  simp only [← pser_def] at h31 h33
  let E1 := pentagonalSeries (ZMod 8)
  let E2 := pser (ZMod 8) 2; let E3 := pser (ZMod 8) 3; let E4 := pser (ZMod 8) 4
  let E6 := pser (ZMod 8) 6; let E12 := pser (ZMod 8) 12
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries (ZMod 8)
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu6 : IsUnit E6 := isUnit_pser 6
  have hu12 : IsUnit E12 := isUnit_pser 12
  let C0 := E2 * E3 ^ 2 * Ring.inverse (E1 ^ 2 * E6)
  let A0 := E2 ^ 3 * E3 ^ 2 * Ring.inverse (E1 ^ 2 * E6)
  let B0 := E6 ^ 3 * Ring.inverse E2
  have hC0 : expand 2 (NeZero.ne 2) C0 = E4 * E6 ^ 2 * Ring.inverse (E2 ^ 2 * E12) := by
    dsimp only [C0, E1, E2, E3, E4, E6, E12]
    rw [map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ ((hu1.pow 2).mul hu6), map_mul,
      map_pow, expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3, expand_pser 2 6]
  have hA0 : expand 2 (NeZero.ne 2) A0 = E4 ^ 3 * E6 ^ 2 * Ring.inverse (E2 ^ 2 * E12) := by
    dsimp only [A0, E1, E2, E3, E4, E6, E12]
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ ((hu1.pow 2).mul hu6),
      map_mul, map_pow, expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3,
      expand_pser 2 6]
  have hB0 : expand 2 (NeZero.ne 2) B0 = E12 ^ 3 * Ring.inverse E4 := by
    dsimp only [B0, E2, E4, E6, E12]
    rw [map_mul, map_pow, map_ringInverse_of_isUnit _ hu2, expand_pser 2 6, expand_pser 2 2]
  have hfac : dissect 3 1 (schurOverpartitionSeries 3 (ZMod 8)) =
      2 * (expand 2 (NeZero.ne 2) C0 * (E3 ^ 3 * Ring.inverse E1)) := by
    rw [h31, hC0]
    refine congrArg (2 * ·) ?_
    symm
    exact div_mul_div_eq_div ((hu2.pow 2).mul hu12) hu1 (((hu2.pow 2).mul hu12).mul hu1) (by ring)
  have h33' : E3 ^ 3 * Ring.inverse E1 =
      expand 2 (NeZero.ne 2) A0 + X * expand 2 (NeZero.ne 2) B0 := by
    rw [h33, hA0, hB0]; ring
  have hCA : C0 * A0 = E2 ^ 4 * E3 ^ 4 * Ring.inverse (E1 ^ 4 * E6 ^ 2) :=
    div_mul_div_eq_div ((hu1.pow 2).mul hu6) ((hu1.pow 2).mul hu6)
      ((hu1.pow 4).mul (hu6.pow 2)) (by ring)
  have hCB : C0 * B0 = E3 ^ 2 * E6 ^ 2 * Ring.inverse (E1 ^ 2) :=
    div_mul_div_eq_div ((hu1.pow 2).mul hu6) hu2 (hu1.pow 2) (by ring)
  rw [hfac, h33', ← hCA, ← hCB]
  simp only [map_mul, map_ofNat]
  ring

/-- Congruence Eq. (4.10) in `(ZMod 8)⟦X⟧`:
`dissect 6 1 (S_3) = 2 f_2^2`. -/
theorem dissect_six_one_schurOverpartitionSeries_three_zmod8 :
    dissect 6 1 (schurOverpartitionSeries 3 (ZMod 8)) =
      2 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 := by
  change dissect (3 * 2) (3 * 0 + 1) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_zero_of_eq
    dissect_three_one_schurOverpartitionSeries_three_zmod8_two_form]
  simp only [← pser_def]
  refine two_mul_eq_of_map_zmod4 ?_
  have huL : IsUnit (pentagonalSeries (ZMod 8) ^ 4 * pser (ZMod 8) 6 ^ 2) :=
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).pow 4).mul ((isUnit_pser 6).pow 2)
  rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huL, map_mul, map_pow,
    map_pow, map_pow, map_pentagonalSeries_hom, map_pser, map_pser, map_pser]
  refine frac_eq_of_eq_mul
    (((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 4).mul ((isUnit_pser 6).pow 2)) ?_
  have h1 := pentagonal_pow_four_zmod4
  have h3 := pser_pow_four_zmod4 3 6 rfl
  calc pser (ZMod 4) 2 ^ 4 * pser (ZMod 4) 3 ^ 4
      = pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 3 ^ 4 := by ring
    _ = pser (ZMod 4) 2 ^ 2 * pentagonalSeries (ZMod 4) ^ 4 * pser (ZMod 4) 6 ^ 2 := by
        rw [← h1, h3]
    _ = _ := by ring

/-- Congruence Eq. (4.11) in `(ZMod 8)⟦X⟧`:
`dissect 6 4 (S_3) = 2 f_3^2 f_6^2 f_1^{-2}`. -/
theorem dissect_six_four_schurOverpartitionSeries_three_zmod8 :
    dissect 6 4 (schurOverpartitionSeries 3 (ZMod 8)) =
      2 * (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2 *
        Ring.inverse (pentagonalSeries (ZMod 8) ^ 2)) := by
  change dissect (3 * 2) (3 * 1 + 1) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_one_of_eq
    dissect_three_one_schurOverpartitionSeries_three_zmod8_two_form]
  simp only [← pser_def]

private lemma dissect_six_four_schurOverpartitionSeries_three_zmod8_two_form :
    dissect 6 4 (schurOverpartitionSeries 3 (ZMod 8)) =
      expand 2 (NeZero.ne 2) (2 * (pser (ZMod 8) 2 ^ 4 * pser (ZMod 8) 3 ^ 3 *
          pser (ZMod 8) 6 ^ 2 *
          Ring.inverse (pentagonalSeries (ZMod 8) ^ 5 * pser (ZMod 8) 4 * pser (ZMod 8) 12))) +
        X * expand 2 (NeZero.ne 2) (4 * (pser (ZMod 8) 2 * pser (ZMod 8) 3 ^ 4 *
          pser (ZMod 8) 4 * pser (ZMod 8) 12 *
          Ring.inverse (pentagonalSeries (ZMod 8) ^ 4 * pser (ZMod 8) 6))) := by
  have h64 := dissect_six_four_schurOverpartitionSeries_three_zmod8
  have h32 := expand_three_pentagonalSeries_sq_mul_inv_sq_dissect_two (ZMod 8)
  simp only [← pser_def] at h64 h32
  let E1 := pentagonalSeries (ZMod 8)
  let E2 := pser (ZMod 8) 2; let E3 := pser (ZMod 8) 3; let E4 := pser (ZMod 8) 4
  let E6 := pser (ZMod 8) 6; let E8 := pser (ZMod 8) 8; let E12 := pser (ZMod 8) 12
  let E24 := pser (ZMod 8) 24
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries (ZMod 8)
  have hu4 : IsUnit E4 := isUnit_pser 4; have hu6 : IsUnit E6 := isUnit_pser 6
  have hu12 : IsUnit E12 := isUnit_pser 12
  let A0 := E2 ^ 4 * E3 * E6 ^ 2 * Ring.inverse (E1 ^ 5 * E4 * E12)
  let B0 := E2 * E3 ^ 2 * E4 * E12 * Ring.inverse (E1 ^ 4 * E6)
  have hA0 : expand 2 (NeZero.ne 2) A0 = E4 ^ 4 * E6 * E12 ^ 2 *
      Ring.inverse (E2 ^ 5 * E8 * E24) := by
    dsimp only [A0, E1, E2, E3, E4, E6, E8, E12, E24]
    rw [map_mul, map_mul, map_mul, map_pow, map_pow,
      map_ringInverse_of_isUnit _ (((hu1.pow 5).mul hu4).mul hu12), map_mul, map_mul, map_pow,
      expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3, expand_pser 2 6,
      expand_pser 2 4, expand_pser 2 12]
  have hB0 : expand 2 (NeZero.ne 2) B0 = E4 * E6 ^ 2 * E8 * E24 *
      Ring.inverse (E2 ^ 4 * E12) := by
    dsimp only [B0, E1, E2, E3, E4, E6, E8, E12, E24]
    rw [map_mul, map_mul, map_mul, map_mul, map_pow,
      map_ringInverse_of_isUnit _ ((hu1.pow 4).mul hu6), map_mul, map_pow,
      expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3, expand_pser 2 4,
      expand_pser 2 12, expand_pser 2 6]
  have hE6 : expand 2 (NeZero.ne 2) (E3 ^ 2) = E6 ^ 2 := by
    dsimp only [E3, E6]; rw [map_pow, expand_pser 2 3]
  have h32' : E3 ^ 2 * Ring.inverse (E1 ^ 2) =
      expand 2 (NeZero.ne 2) A0 + X * expand 2 (NeZero.ne 2) (2 * B0) := by
    rw [h32, hA0, map_mul, map_ofNat, hB0]; ring
  rw [h64, show 2 * (E3 ^ 2 * E6 ^ 2 * Ring.inverse (E1 ^ 2)) =
      2 * expand 2 (NeZero.ne 2) (E3 ^ 2) * (E3 ^ 2 * Ring.inverse (E1 ^ 2)) by rw [hE6]; ring,
    h32']
  have hL : 2 * (E3 ^ 2 * A0) =
      2 * (E2 ^ 4 * E3 ^ 3 * E6 ^ 2 * Ring.inverse (E1 ^ 5 * E4 * E12)) := by
    dsimp only [A0]; ring
  have hR : 2 * (E3 ^ 2 * (2 * B0)) =
      4 * (E2 * E3 ^ 4 * E4 * E12 * Ring.inverse (E1 ^ 4 * E6)) := by
    dsimp only [B0]; ring
  rw [← hL, ← hR]
  simp only [map_mul, map_ofNat]
  ring

/-- Congruence Eq. (4.12) in `(ZMod 8)⟦X⟧`:
`dissect 12 4 (S_3) = 2 f_2^2 f_6^2 f_3^3 (f_4 f_{12} f_1)^{-1}`. -/
theorem dissect_twelve_four_schurOverpartitionSeries_three_zmod8 :
    dissect 12 4 (schurOverpartitionSeries 3 (ZMod 8)) =
      2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 3 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) *
          pentagonalSeries (ZMod 8))) := by
  change dissect (6 * 2) (6 * 0 + 4) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_zero_of_eq
    dissect_six_four_schurOverpartitionSeries_three_zmod8_two_form]
  simp only [← pser_def]
  refine two_mul_eq_of_map_zmod4 ?_
  have huL : IsUnit (pentagonalSeries (ZMod 8) ^ 5 * pser (ZMod 8) 4 * pser (ZMod 8) 12) :=
    (((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).pow 5).mul (isUnit_pser 4)).mul
      (isUnit_pser 12)
  have huR : IsUnit (pser (ZMod 8) 4 * pser (ZMod 8) 12 * pentagonalSeries (ZMod 8)) :=
    ((isUnit_pser 4).mul (isUnit_pser 12)).mul (PowerSeries.isUnit_pentagonalSeries (ZMod 8))
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_ringInverse_of_isUnit _ huL,
    map_mul, map_mul, map_pow, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
    map_ringInverse_of_isUnit _ huR, map_mul, map_mul, map_pentagonalSeries_hom, map_pser,
    map_pser, map_pser, map_pser, map_pser]
  refine frac_eq_frac
    ((((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 5).mul (isUnit_pser 4)).mul
      (isUnit_pser 12))
    (((isUnit_pser 4).mul (isUnit_pser 12)).mul (PowerSeries.isUnit_pentagonalSeries (ZMod 4))) ?_
  have h1 := pentagonal_pow_four_zmod4
  calc pser (ZMod 4) 2 ^ 4 * pser (ZMod 4) 3 ^ 3 * pser (ZMod 4) 6 ^ 2 *
        (pser (ZMod 4) 4 * pser (ZMod 4) 12 * pentagonalSeries (ZMod 4))
      = pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 3 ^ 3 *
          pser (ZMod 4) 6 ^ 2 * pser (ZMod 4) 4 * pser (ZMod 4) 12 *
          pentagonalSeries (ZMod 4) := by ring
    _ = pser (ZMod 4) 2 ^ 2 * pentagonalSeries (ZMod 4) ^ 4 * pser (ZMod 4) 3 ^ 3 *
          pser (ZMod 4) 6 ^ 2 * pser (ZMod 4) 4 * pser (ZMod 4) 12 *
          pentagonalSeries (ZMod 4) := by rw [← h1]
    _ = _ := by ring

/-- Congruence Eq. (4.13) in `(ZMod 8)⟦X⟧`:
`dissect 12 10 (S_3) = 4 f_2 f_6 f_{12}`. -/
theorem dissect_twelve_ten_schurOverpartitionSeries_three_zmod8 :
    dissect 12 10 (schurOverpartitionSeries 3 (ZMod 8)) =
      4 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8))) := by
  change dissect (6 * 2) (6 * 1 + 4) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_one_of_eq
    dissect_six_four_schurOverpartitionSeries_three_zmod8_two_form]
  simp only [← pser_def]
  refine four_mul_eq_of_map_zmod2 ?_
  have huL : IsUnit (pentagonalSeries (ZMod 8) ^ 4 * pser (ZMod 8) 6) :=
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).pow 4).mul (isUnit_pser 6)
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ huL, map_mul,
    map_pow, map_mul, map_mul, map_pentagonalSeries_hom, map_pser, map_pser, map_pser,
    map_pser, map_pser]
  refine frac_eq_of_eq_mul
    (((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).pow 4).mul (isUnit_pser 6)) ?_
  have h1 := pentagonal_sq_zmod2
  have h2 := pser_sq_zmod2 2 4 rfl
  have h3 := pser_sq_zmod2 3 6 rfl
  calc pser (ZMod 2) 2 * pser (ZMod 2) 3 ^ 4 * pser (ZMod 2) 4 * pser (ZMod 2) 12
      = pser (ZMod 2) 2 * (pser (ZMod 2) 3 ^ 2) ^ 2 * pser (ZMod 2) 4 * pser (ZMod 2) 12 := by ring
    _ = pser (ZMod 2) 2 * pser (ZMod 2) 6 ^ 2 * (pentagonalSeries (ZMod 2) ^ 2) ^ 2 *
          pser (ZMod 2) 12 := by rw [h3, ← h2, ← h1]
    _ = _ := by ring

/-- Congruence lines 644–647 in `(ZMod 8)⟦X⟧`:
`dissect 24 16 (S_3) = 2 f_3^2 f_6^2 f_1^{-2}`. -/
theorem dissect_twentyFour_sixteen_schurOverpartitionSeries_three_zmod8 :
    dissect 24 16 (schurOverpartitionSeries 3 (ZMod 8)) =
      2 * (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2 *
        Ring.inverse (pentagonalSeries (ZMod 8) ^ 2)) := by
  change dissect (12 * 2) (12 * 1 + 4) _ = _
  rw [← dissect_dissect]
  have h124 := dissect_twelve_four_schurOverpartitionSeries_three_zmod8
  have h33 := expand_three_pentagonalSeries_cube_mul_inv_dissect_two (ZMod 8)
  simp only [← pser_def] at h124 h33 ⊢
  let E1 := pentagonalSeries (ZMod 8)
  let E2 := pser (ZMod 8) 2; let E3 := pser (ZMod 8) 3; let E4 := pser (ZMod 8) 4
  let E6 := pser (ZMod 8) 6; let E12 := pser (ZMod 8) 12
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries (ZMod 8)
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu4 : IsUnit E4 := isUnit_pser 4
  have hu6 : IsUnit E6 := isUnit_pser 6; have hu12 : IsUnit E12 := isUnit_pser 12
  let C0 := E1 ^ 2 * E3 ^ 2 * Ring.inverse (E2 * E6)
  let A0 := E2 ^ 3 * E3 ^ 2 * Ring.inverse (E1 ^ 2 * E6)
  let B0 := E6 ^ 3 * Ring.inverse E2
  have hC0 : expand 2 (NeZero.ne 2) C0 = E2 ^ 2 * E6 ^ 2 * Ring.inverse (E4 * E12) := by
    dsimp only [C0, E1, E2, E3, E4, E6, E12]
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ (hu2.mul hu6), map_mul,
      expand_pentagonal_eq_pser 2, expand_pser 2 3, expand_pser 2 2, expand_pser 2 6]
  have hA0 : expand 2 (NeZero.ne 2) A0 = E4 ^ 3 * E6 ^ 2 * Ring.inverse (E2 ^ 2 * E12) := by
    dsimp only [A0, E1, E2, E3, E4, E6, E12]
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ ((hu1.pow 2).mul hu6),
      map_mul, map_pow, expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3,
      expand_pser 2 6]
  have hB0 : expand 2 (NeZero.ne 2) B0 = E12 ^ 3 * Ring.inverse E4 := by
    dsimp only [B0, E2, E4, E6, E12]
    rw [map_mul, map_pow, map_ringInverse_of_isUnit _ hu2, expand_pser 2 6, expand_pser 2 2]
  have h33' : E3 ^ 3 * Ring.inverse E1 =
      expand 2 (NeZero.ne 2) A0 + X * expand 2 (NeZero.ne 2) B0 := by
    rw [h33, hA0, hB0]; ring
  have htwo : dissect 12 4 (schurOverpartitionSeries 3 (ZMod 8)) =
      expand 2 (NeZero.ne 2) (2 * (C0 * A0)) + X * expand 2 (NeZero.ne 2) (2 * (C0 * B0)) := by
    have hfac : dissect 12 4 (schurOverpartitionSeries 3 (ZMod 8)) =
        2 * (expand 2 (NeZero.ne 2) C0 * (E3 ^ 3 * Ring.inverse E1)) := by
      rw [h124, hC0]
      refine congrArg (2 * ·) ?_
      symm
      exact div_mul_div_eq_div (hu4.mul hu12) hu1 ((hu4.mul hu12).mul hu1) (by ring)
    rw [hfac, h33']
    simp only [map_mul, map_ofNat]
    ring
  rw [PowerSeries.dissect_two_one_of_eq htwo]
  have hCB : C0 * B0 = E1 ^ 2 * E3 ^ 2 * E6 ^ 2 * Ring.inverse (E2 ^ 2) :=
    div_mul_div_eq_div (hu2.mul hu6) hu2 (hu2.pow 2) (by ring)
  rw [hCB]
  refine two_mul_eq_of_map_zmod4 ?_
  dsimp only [E1, E2, E3, E6]
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
    map_ringInverse_of_isUnit _ ((isUnit_pser 2).pow 2), map_pow, map_mul, map_mul, map_pow,
    map_pow, map_ringInverse_of_isUnit _ ((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).pow 2),
    map_pow, map_pentagonalSeries_hom, map_pser, map_pser, map_pser]
  refine frac_eq_frac ((isUnit_pser 2).pow 2)
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 2) ?_
  have h1 := pentagonal_pow_four_zmod4
  calc pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 3 ^ 2 * pser (ZMod 4) 6 ^ 2 *
        pentagonalSeries (ZMod 4) ^ 2
      = pentagonalSeries (ZMod 4) ^ 4 * pser (ZMod 4) 3 ^ 2 * pser (ZMod 4) 6 ^ 2 := by ring
    _ = _ := by rw [h1]; ring

/-- Congruence Eq. (4.14):
`\overline{S_3}(24n + 16) ≡ \overline{S_3}(6n + 4) [MOD 8]`. -/
theorem schurOverpartitionCount_three_twentyFour_add_sixteen_modEq (n : ℕ) :
    schurOverpartitionCount 3 (24 * n + 16) ≡ schurOverpartitionCount 3 (6 * n + 4) [MOD 8] := by
  have h := congrArg (PowerSeries.coeff n)
    (dissect_twentyFour_sixteen_schurOverpartitionSeries_three_zmod8.trans
      dissect_six_four_schurOverpartitionSeries_three_zmod8.symm)
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries,
    coeff_schurOverpartitionSeries, ZMod.natCast_eq_natCast_iff] at h
  exact h

/-- Congruence Eq. (4.22) in `(ZMod 8)⟦X⟧`:
`dissect 3 2 (S_3) = 4 f_6^3 f_2^{-1} - 2 f_6^4 (f_1^2 f_3^2)^{-1}`. -/
theorem dissect_three_two_schurOverpartitionSeries_three_zmod8 :
    dissect 3 2 (schurOverpartitionSeries 3 (ZMod 8)) =
      4 * (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)))) -
        2 * (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4 *
          Ring.inverse (pentagonalSeries (ZMod 8) ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2)) := by
  have h := dissect_three_two_schurOverpartitionSeries_three_mul (l := 1) ⟨0, rfl⟩ (ZMod 8)
  rw [expand_congr_pser 1 1 _ rfl, expand_congr_pser (2 * 1) 2 _ (by decide),
    expand_congr_pser (4 * 1) 4 _ (by decide), pser_one] at h
  simp only [show (3 * 1 : ℕ) = 3 from rfl, ← pser_def] at h ⊢
  rw [h]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine four_mul_eq_of_map_zmod2 ?_
    have huL : IsUnit (pentagonalSeries (ZMod 8) ^ 6 * pser (ZMod 8) 2 ^ 3 * pser (ZMod 8) 12) :=
      (((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).pow 6).mul ((isUnit_pser 2).pow 3)).mul
        (isUnit_pser 12)
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      map_ringInverse_of_isUnit _ huL, map_mul, map_mul, map_pow, map_pow, map_mul, map_pow,
      map_ringInverse_of_isUnit _ (isUnit_pser 2), map_pentagonalSeries_hom, map_pser, map_pser,
      map_pser, map_pser]
    refine frac_eq_frac
      ((((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).pow 6).mul ((isUnit_pser 2).pow 3)).mul
        (isUnit_pser 12))
      (isUnit_pser 2) ?_
    have h1 := pentagonal_sq_zmod2
    have h2 := pser_sq_zmod2 2 4 rfl
    have h6 := pser_sq_zmod2 6 12 rfl
    calc pser (ZMod 2) 2 ^ 2 * pser (ZMod 2) 6 ^ 5 * pentagonalSeries (ZMod 2) ^ 2 *
          pser (ZMod 2) 4 * pser (ZMod 2) 2
        = pser (ZMod 2) 2 ^ 2 * pser (ZMod 2) 6 ^ 5 * pser (ZMod 2) 2 * pser (ZMod 2) 2 ^ 2 *
            pser (ZMod 2) 2 := by rw [h1, ← h2]
      _ = pser (ZMod 2) 6 ^ 3 * (pser (ZMod 2) 2 ^ 3 * pser (ZMod 2) 2 ^ 3 *
            pser (ZMod 2) 6 ^ 2) := by ring
      _ = _ := by rw [← h1, h6]; ring
  · refine two_mul_eq_of_map_zmod4 ?_
    have huL : IsUnit (pentagonalSeries (ZMod 8) ^ 8 * pser (ZMod 8) 6 ^ 4 * pser (ZMod 8) 4 *
        pser (ZMod 8) 2 ^ 3) :=
      ((((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).pow 8).mul ((isUnit_pser 6).pow 4)).mul
        (isUnit_pser 4)).mul ((isUnit_pser 2).pow 3)
    have huR : IsUnit (pentagonalSeries (ZMod 8) ^ 2 * pser (ZMod 8) 3 ^ 2) :=
      ((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).pow 2).mul ((isUnit_pser 3).pow 2)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      map_ringInverse_of_isUnit _ huL, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      map_mul, map_pow, map_ringInverse_of_isUnit _ huR, map_mul, map_pow, map_pow,
      map_pentagonalSeries_hom, map_pser, map_pser, map_pser, map_pser, map_pser]
    refine frac_eq_frac
      (((((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 8).mul ((isUnit_pser 6).pow 4)).mul
        (isUnit_pser 4)).mul ((isUnit_pser 2).pow 3))
      (((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 2).mul ((isUnit_pser 3).pow 2)) ?_
    have h1 := pentagonal_pow_four_zmod4
    have h3 := pser_pow_four_zmod4 3 6 rfl
    have h6 := pser_pow_four_zmod4 6 12 rfl
    calc pser (ZMod 4) 2 ^ 5 * pser (ZMod 4) 3 ^ 6 * pser (ZMod 4) 12 ^ 2 *
          pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 4 *
          (pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 3 ^ 2)
        = pentagonalSeries (ZMod 4) ^ 4 * pser (ZMod 4) 2 ^ 5 * (pser (ZMod 4) 3 ^ 4) ^ 2 *
            pser (ZMod 4) 12 ^ 2 * pser (ZMod 4) 4 := by ring
      _ = pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 2 ^ 5 * (pser (ZMod 4) 6 ^ 2) ^ 2 *
            pser (ZMod 4) 6 ^ 4 * pser (ZMod 4) 4 := by rw [h1, h3, ← h6]
      _ = pser (ZMod 4) 6 ^ 4 * ((pser (ZMod 4) 2 ^ 2) ^ 2 * pser (ZMod 4) 6 ^ 4 *
            pser (ZMod 4) 4 * pser (ZMod 4) 2 ^ 3) := by ring
      _ = _ := by rw [← h1]; ring

private lemma dissect_three_two_schurOverpartitionSeries_three_zmod8_two_form :
    dissect 3 2 (schurOverpartitionSeries 3 (ZMod 8)) =
      expand 2 (NeZero.ne 2) (4 * (pser (ZMod 8) 3 ^ 3 * Ring.inverse (pentagonalSeries (ZMod 8))) -
          2 * (pser (ZMod 8) 4 ^ 4 * pser (ZMod 8) 6 ^ 10 *
            Ring.inverse (pentagonalSeries (ZMod 8) ^ 4 * pser (ZMod 8) 2 ^ 2 *
              pser (ZMod 8) 3 ^ 4 * pser (ZMod 8) 12 ^ 4)) -
          2 * (X * pser (ZMod 8) 2 ^ 10 * pser (ZMod 8) 12 ^ 4 *
            Ring.inverse (pentagonalSeries (ZMod 8) ^ 8 * pser (ZMod 8) 4 ^ 4 *
              pser (ZMod 8) 6 ^ 2))) +
        X * expand 2 (NeZero.ne 2) (4 * (pser (ZMod 8) 2 ^ 4 * pser (ZMod 8) 6 ^ 4 *
          Ring.inverse (pentagonalSeries (ZMod 8) ^ 6 * pser (ZMod 8) 3 ^ 2))) := by
  have h32 := dissect_three_two_schurOverpartitionSeries_three_zmod8
  have h13 := ringInverse_pentagonalSeries_mul_expand_three_dissect_two (ZMod 8)
  simp only [← pser_def] at h32 h13
  let E1 := pentagonalSeries (ZMod 8)
  let E2 := pser (ZMod 8) 2; let E3 := pser (ZMod 8) 3; let E4 := pser (ZMod 8) 4
  let E6 := pser (ZMod 8) 6; let E8 := pser (ZMod 8) 8; let E12 := pser (ZMod 8) 12
  let E24 := pser (ZMod 8) 24
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries (ZMod 8)
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu3 : IsUnit E3 := isUnit_pser 3
  have hu4 : IsUnit E4 := isUnit_pser 4; have hu6 : IsUnit E6 := isUnit_pser 6
  have hu12 : IsUnit E12 := isUnit_pser 12
  let A0 := E4 ^ 2 * E6 ^ 5 * Ring.inverse (E1 ^ 2 * E2 * E3 ^ 4 * E12 ^ 2)
  let B0 := E2 ^ 5 * E12 ^ 2 * Ring.inverse (E1 ^ 4 * E3 ^ 2 * E4 ^ 2 * E6)
  have huA0 : IsUnit (E1 ^ 2 * E2 * E3 ^ 4 * E12 ^ 2) :=
    (((hu1.pow 2).mul hu2).mul (hu3.pow 4)).mul (hu12.pow 2)
  have huB0 : IsUnit (E1 ^ 4 * E3 ^ 2 * E4 ^ 2 * E6) :=
    (((hu1.pow 4).mul (hu3.pow 2)).mul (hu4.pow 2)).mul hu6
  have hA0 : expand 2 (NeZero.ne 2) A0 =
      E8 ^ 2 * E12 ^ 5 * Ring.inverse (E2 ^ 2 * E4 * E6 ^ 4 * E24 ^ 2) := by
    dsimp only [A0, E1, E2, E3, E4, E6, E8, E12, E24]
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huA0, map_mul, map_mul,
      map_mul, map_pow, map_pow, map_pow, expand_pentagonal_eq_pser 2, expand_pser 2 4,
      expand_pser 2 6, expand_pser 2 2, expand_pser 2 3, expand_pser 2 12]
  have hB0 : expand 2 (NeZero.ne 2) B0 =
      E4 ^ 5 * E24 ^ 2 * Ring.inverse (E2 ^ 4 * E6 ^ 2 * E8 ^ 2 * E12) := by
    dsimp only [B0, E1, E2, E3, E4, E6, E8, E12, E24]
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huB0, map_mul, map_mul,
      map_mul, map_pow, map_pow, map_pow, expand_pentagonal_eq_pser 2, expand_pser 2 2,
      expand_pser 2 12, expand_pser 2 3, expand_pser 2 4, expand_pser 2 6]
  have h13' : Ring.inverse (E1 * E3) =
      expand 2 (NeZero.ne 2) A0 + X * expand 2 (NeZero.ne 2) B0 := by
    rw [h13, hA0, hB0]; ring
  have hinvSq : Ring.inverse (E1 ^ 2 * E3 ^ 2) = Ring.inverse (E1 * E3) ^ 2 := by
    rw [← mul_pow, Ring.inverse_pow]
  have hF1 : expand 2 (NeZero.ne 2) (4 * (E3 ^ 3 * Ring.inverse E1)) =
      4 * (E6 ^ 3 * Ring.inverse E2) := by
    dsimp only [E1, E2, E3, E6]
    rw [map_mul, map_ofNat, map_mul, map_pow, map_ringInverse_of_isUnit _ hu1,
      expand_pentagonal_eq_pser 2, expand_pser 2 3]
  have hE64 : expand 2 (NeZero.ne 2) (E3 ^ 4) = E6 ^ 4 := by
    dsimp only [E3, E6]; rw [map_pow, expand_pser 2 3]
  have hAA : E3 ^ 4 * A0 ^ 2 =
      E4 ^ 4 * E6 ^ 10 * Ring.inverse (E1 ^ 4 * E2 ^ 2 * E3 ^ 4 * E12 ^ 4) := by
    dsimp only [A0]
    rw [mul_pow, mul_pow, Ring.inverse_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine frac_eq_frac (huA0.pow 2)
      ((((hu1.pow 4).mul (hu2.pow 2)).mul (hu3.pow 4)).mul (hu12.pow 4)) ?_
    ring
  have hBB : E3 ^ 4 * B0 ^ 2 =
      E2 ^ 10 * E12 ^ 4 * Ring.inverse (E1 ^ 8 * E4 ^ 4 * E6 ^ 2) := by
    dsimp only [B0]
    rw [mul_pow, mul_pow, Ring.inverse_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine frac_eq_frac (huB0.pow 2) (((hu1.pow 8).mul (hu4.pow 4)).mul (hu6.pow 2)) ?_
    ring
  have hAB : E3 ^ 4 * (A0 * B0) = E2 ^ 4 * E6 ^ 4 * Ring.inverse (E1 ^ 6 * E3 ^ 2) := by
    have hmul : A0 * B0 = E2 ^ 4 * E6 ^ 4 * Ring.inverse (E1 ^ 6 * E3 ^ 6) :=
      div_mul_div_eq_div huA0 huB0 ((hu1.pow 6).mul (hu3.pow 6)) (by ring)
    rw [hmul, ← mul_assoc]
    exact frac_eq_frac ((hu1.pow 6).mul (hu3.pow 6)) ((hu1.pow 6).mul (hu3.pow 2)) (by ring)
  have hneg4 : -(4 : (ZMod 8)⟦X⟧) = 4 := by
    rw [show (4 : (ZMod 8)⟦X⟧) = C 4 from rfl, ← map_neg]
    exact congrArg C (by decide : -(4 : ZMod 8) = 4)
  have hXBB : 2 * (X * E2 ^ 10 * E12 ^ 4 * Ring.inverse (E1 ^ 8 * E4 ^ 4 * E6 ^ 2)) =
      2 * (X * (E3 ^ 4 * B0 ^ 2)) := by
    rw [hBB]; ring
  have hlhs : dissect 3 2 (schurOverpartitionSeries 3 (ZMod 8)) =
      expand 2 (NeZero.ne 2) (4 * (E3 ^ 3 * Ring.inverse E1)) -
        2 * (expand 2 (NeZero.ne 2) (E3 ^ 4) *
          (expand 2 (NeZero.ne 2) A0 + X * expand 2 (NeZero.ne 2) B0) ^ 2) := by
    rw [h32, hinvSq, h13', ← hF1, ← hE64]
  rw [hlhs, ← hAA, hXBB, ← hAB]
  have hex : expand 2 (NeZero.ne 2) (4 * (E3 ^ 3 * Ring.inverse E1)) -
        2 * (expand 2 (NeZero.ne 2) (E3 ^ 4) *
          (expand 2 (NeZero.ne 2) A0 + X * expand 2 (NeZero.ne 2) B0) ^ 2) =
      expand 2 (NeZero.ne 2) (4 * (E3 ^ 3 * Ring.inverse E1) - 2 * (E3 ^ 4 * A0 ^ 2) -
          2 * (X * (E3 ^ 4 * B0 ^ 2))) +
        X * expand 2 (NeZero.ne 2) (-(4 : (ZMod 8)⟦X⟧) * (E3 ^ 4 * (A0 * B0))) := by
    simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat, PowerSeries.expand_X]
    ring
  rw [hex, hneg4]

/-- Congruence Eq. (4.23) in `(ZMod 8)⟦X⟧`:
`dissect 6 5 (S_3) = 4 f_2 f_6^3`. -/
theorem dissect_six_five_schurOverpartitionSeries_three_zmod8 :
    dissect 6 5 (schurOverpartitionSeries 3 (ZMod 8)) =
      4 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 3) := by
  change dissect (3 * 2) (3 * 1 + 2) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_one_of_eq
    dissect_three_two_schurOverpartitionSeries_three_zmod8_two_form]
  simp only [← pser_def]
  refine four_mul_eq_of_map_zmod2 ?_
  have huL : IsUnit (pentagonalSeries (ZMod 8) ^ 6 * pser (ZMod 8) 3 ^ 2) :=
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).pow 6).mul ((isUnit_pser 3).pow 2)
  rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huL, map_mul, map_pow,
    map_pow, map_mul, map_pow, map_pentagonalSeries_hom, map_pser, map_pser, map_pser]
  refine frac_eq_of_eq_mul
    (((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).pow 6).mul ((isUnit_pser 3).pow 2)) ?_
  have h1 := pentagonal_sq_zmod2
  have h3 := pser_sq_zmod2 3 6 rfl
  calc pser (ZMod 2) 2 ^ 4 * pser (ZMod 2) 6 ^ 4
      = pser (ZMod 2) 2 * pser (ZMod 2) 6 ^ 3 *
          ((pentagonalSeries (ZMod 2) ^ 2) ^ 3 * pser (ZMod 2) 3 ^ 2) := by rw [h1, h3]; ring
    _ = _ := by ring

/-- Congruence Eq. (4.24) in `(ZMod 8)⟦X⟧`:
`dissect 6 2 (S_3) = 4 f_3^3 f_1^{-1} - 2 f_4^2 - 2 X f_{24}^2 (f_2^2 f_6^2)^{-1}`. -/
theorem dissect_six_two_schurOverpartitionSeries_three_zmod8 :
    dissect 6 2 (schurOverpartitionSeries 3 (ZMod 8)) =
      4 * (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 3 *
          Ring.inverse (pentagonalSeries (ZMod 8))) -
        2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 2 -
        2 * (X * expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8)) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2)) := by
  change dissect (3 * 2) (3 * 0 + 2) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_zero_of_eq
    dissect_three_two_schurOverpartitionSeries_three_zmod8_two_form]
  simp only [← pser_def]
  have ht1 :
      2 * (pser (ZMod 8) 4 ^ 4 * pser (ZMod 8) 6 ^ 10 *
          Ring.inverse (pentagonalSeries (ZMod 8) ^ 4 * pser (ZMod 8) 2 ^ 2 *
            pser (ZMod 8) 3 ^ 4 * pser (ZMod 8) 12 ^ 4)) =
        2 * pser (ZMod 8) 4 ^ 2 := by
    refine two_mul_eq_of_map_zmod4 ?_
    have huL : IsUnit (pentagonalSeries (ZMod 8) ^ 4 * pser (ZMod 8) 2 ^ 2 *
        pser (ZMod 8) 3 ^ 4 * pser (ZMod 8) 12 ^ 4) :=
      ((((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).pow 4).mul ((isUnit_pser 2).pow 2)).mul
        ((isUnit_pser 3).pow 4)).mul ((isUnit_pser 12).pow 4)
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huL, map_mul, map_mul,
      map_mul, map_pow, map_pow, map_pow, map_pow, map_pow, map_pentagonalSeries_hom, map_pser,
      map_pser, map_pser, map_pser, map_pser]
    refine frac_eq_of_eq_mul
      (((((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 4).mul ((isUnit_pser 2).pow 2)).mul
        ((isUnit_pser 3).pow 4)).mul ((isUnit_pser 12).pow 4)) ?_
    have h1 := pentagonal_pow_four_zmod4
    have h2 := pser_pow_four_zmod4 2 4 rfl
    have h3 := pser_pow_four_zmod4 3 6 rfl
    have h6 := pser_pow_four_zmod4 6 12 rfl
    calc pser (ZMod 4) 4 ^ 4 * pser (ZMod 4) 6 ^ 10
        = pser (ZMod 4) 4 ^ 2 * pser (ZMod 4) 4 ^ 2 * pser (ZMod 4) 6 ^ 2 *
            (pser (ZMod 4) 6 ^ 4) ^ 2 := by ring
      _ = pser (ZMod 4) 4 ^ 2 * pser (ZMod 4) 2 ^ 4 * pser (ZMod 4) 3 ^ 4 *
            (pser (ZMod 4) 12 ^ 2) ^ 2 := by rw [← h2, ← h3, h6]
      _ = pser (ZMod 4) 4 ^ 2 * (pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 2 ^ 2 *
            pser (ZMod 4) 3 ^ 4 * pser (ZMod 4) 12 ^ 4) := by ring
      _ = _ := by rw [← h1]
  have ht2 :
      2 * (X * pser (ZMod 8) 2 ^ 10 * pser (ZMod 8) 12 ^ 4 *
          Ring.inverse (pentagonalSeries (ZMod 8) ^ 8 * pser (ZMod 8) 4 ^ 4 *
            pser (ZMod 8) 6 ^ 2)) =
        2 * (X * pser (ZMod 8) 24 ^ 2 *
          Ring.inverse (pser (ZMod 8) 2 ^ 2 * pser (ZMod 8) 6 ^ 2)) := by
    refine two_mul_eq_of_map_zmod4 ?_
    have huL : IsUnit (pentagonalSeries (ZMod 8) ^ 8 * pser (ZMod 8) 4 ^ 4 *
        pser (ZMod 8) 6 ^ 2) :=
      (((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).pow 8).mul ((isUnit_pser 4).pow 4)).mul
        ((isUnit_pser 6).pow 2)
    have huR : IsUnit (pser (ZMod 8) 2 ^ 2 * pser (ZMod 8) 6 ^ 2) :=
      ((isUnit_pser 2).pow 2).mul ((isUnit_pser 6).pow 2)
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huL, map_mul,
      map_mul, map_pow, map_pow, map_pow, map_mul, map_mul, map_pow,
      map_ringInverse_of_isUnit _ huR, map_mul, map_pow, map_pow, PowerSeries.map_X,
      map_pentagonalSeries_hom, map_pser, map_pser, map_pser, map_pser, map_pser]
    refine frac_eq_frac
      ((((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 8).mul ((isUnit_pser 4).pow 4)).mul
        ((isUnit_pser 6).pow 2))
      (((isUnit_pser 2).pow 2).mul ((isUnit_pser 6).pow 2)) ?_
    have h1 := pentagonal_pow_four_zmod4
    have h2 := pser_pow_four_zmod4 2 4 rfl
    have h12 := pser_pow_four_zmod4 12 24 rfl
    calc X * pser (ZMod 4) 2 ^ 10 * pser (ZMod 4) 12 ^ 4 *
          (pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 6 ^ 2)
        = X * pser (ZMod 4) 12 ^ 4 * (pser (ZMod 4) 2 ^ 2) ^ 2 * (pser (ZMod 4) 2 ^ 4) ^ 2 *
            pser (ZMod 4) 6 ^ 2 := by ring
      _ = X * pser (ZMod 4) 24 ^ 2 * (pentagonalSeries (ZMod 4) ^ 4) ^ 2 *
            (pser (ZMod 4) 4 ^ 2) ^ 2 * pser (ZMod 4) 6 ^ 2 := by rw [h12, ← h1, h2]
      _ = _ := by ring
  rw [ht1, ht2]

/-- Repaired Eq. (4.25) in `(ZMod 8)⟦X⟧`:
`dissect 12 8 (S_3) = 4 f_6^3 f_2^{-1} - 2 f_6^4 (f_1^2 f_3^2)^{-1}`.
(The source prints `12n + 6` instead of `12n + 8`; see `tsp3n2new3_literal_false`.) -/
theorem dissect_twelve_eight_schurOverpartitionSeries_three_zmod8 :
    dissect 12 8 (schurOverpartitionSeries 3 (ZMod 8)) =
      4 * (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)))) -
        2 * (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4 *
          Ring.inverse (pentagonalSeries (ZMod 8) ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2)) := by
  change dissect (6 * 2) (6 * 1 + 2) _ = _
  rw [← dissect_dissect]
  have h62 := dissect_six_two_schurOverpartitionSeries_three_zmod8
  have h33 := expand_three_pentagonalSeries_cube_mul_inv_dissect_two (ZMod 8)
  simp only [← pser_def] at h62 h33 ⊢
  let E1 := pentagonalSeries (ZMod 8)
  let E2 := pser (ZMod 8) 2; let E3 := pser (ZMod 8) 3
  let E6 := pser (ZMod 8) 6; let E12 := pser (ZMod 8) 12
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries (ZMod 8)
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu3 : IsUnit E3 := isUnit_pser 3
  have hu6 : IsUnit E6 := isUnit_pser 6
  have htwo : dissect 6 2 (schurOverpartitionSeries 3 (ZMod 8)) =
      expand 2 (NeZero.ne 2) (4 * (E2 ^ 3 * E3 ^ 2 * Ring.inverse (E1 ^ 2 * E6)) - 2 * E2 ^ 2) +
        X * expand 2 (NeZero.ne 2) (4 * (E6 ^ 3 * Ring.inverse E2) -
          2 * (E12 ^ 2 * Ring.inverse (E1 ^ 2 * E3 ^ 2))) := by
    rw [h62, h33]
    simp only [map_sub, map_mul, map_pow, map_ofNat,
      map_ringInverse_of_isUnit _ ((hu1.pow 2).mul hu6),
      map_ringInverse_of_isUnit _ hu2,
      map_ringInverse_of_isUnit _ ((hu1.pow 2).mul (hu3.pow 2))]
    simp only [E1, E2, E3, E6, E12, expand_pentagonal_eq_pser 2,
      expand_pser_eq 2 2 4 rfl, expand_pser_eq 2 3 6 rfl,
      expand_pser_eq 2 6 12 rfl, expand_pser_eq 2 12 24 rfl]
    ring
  rw [PowerSeries.dissect_two_one_of_eq htwo]
  refine congrArg (4 * (E6 ^ 3 * Ring.inverse E2) - ·) ?_
  refine two_mul_eq_of_map_zmod4 ?_
  dsimp only [E1, E3, E6, E12]
  rw [map_mul, map_pow, map_mul, map_pow, map_pser, map_pser, ← pser_pow_four_zmod4 6 12 rfl]

private lemma coeff_mul_zero {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ f.coeff i * g.coeff j)]
  simp

private lemma coeff_mul_one {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ f.coeff i * g.coeff j)]
  simp [Finset.sum_range_succ]

private lemma coeff_mul_two {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    (f * g).coeff 2 =
      f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ f.coeff i * g.coeff j)]
  simp [Finset.sum_range_succ]

private lemma coeff_mul_three {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    (f * g).coeff 3 = f.coeff 0 * g.coeff 3 + f.coeff 1 * g.coeff 2 +
      f.coeff 2 * g.coeff 1 + f.coeff 3 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ f.coeff i * g.coeff j)]
  simp [Finset.sum_range_succ]

private lemma coeff_pser_zmod8 (k n : ℕ) [NeZero k] :
    (pser (ZMod 8) k).coeff n =
      if k ∣ n then (pentagonalSeries (ZMod 8)).coeff (n / k) else 0 := by
  rw [pser_def, PowerSeries.coeff_expand]

private lemma schurOverpartitionCount_three_six_zmod8 :
    (schurOverpartitionCount 3 6 : ZMod 8) = 6 := by
  have h20 := dissect_two_zero_schurOverpartitionSeries_three (ZMod 8)
  simp only [← pser_def] at h20
  let G := dissect 2 0 (schurOverpartitionSeries 3 (ZMod 8))
  let E1 := pentagonalSeries (ZMod 8)
  let E2 := pser (ZMod 8) 2; let E3 := pser (ZMod 8) 3; let E4 := pser (ZMod 8) 4
  let E6 := pser (ZMod 8) 6; let E12 := pser (ZMod 8) 12
  let D := E1 ^ 2 * E3 ^ 2 * E4 * E12
  have huD : IsUnit D :=
    ((((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).pow 2).mul ((isUnit_pser 3).pow 2)).mul
      (isUnit_pser 4)).mul (isUnit_pser 12)
  have hGD : G * D = E2 ^ 3 * E6 ^ 3 := by
    dsimp only [G, D, E1, E2, E3, E4, E6, E12]
    rw [h20, mul_assoc, Ring.inverse_mul_cancel _ huD, mul_one]
  have hc10 : E1.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_pentagonalSeries]
  have hc11 : E1.coeff 1 = -1 := by
    simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal (R := ZMod 8) 1
  have hc12 : E1.coeff 2 = -1 := by
    simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal (R := ZMod 8) (-1)
  have hc13 : E1.coeff 3 = 0 := by
    refine PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 8) ?_
    rintro ⟨m, hm⟩
    rw [pentagonal_def] at hm
    have hlo : 6 ≤ m * (3 * m - 1) := by omega
    have hhi : m * (3 * m - 1) ≤ 7 := by omega
    have h1 : m ≤ 2 := by nlinarith
    have h2 : -2 ≤ m := by nlinarith
    interval_cases m <;> omega
  have hE2 : E2.coeff 0 = 1 ∧ E2.coeff 1 = 0 ∧ E2.coeff 2 = -1 ∧ E2.coeff 3 = 0 :=
    ⟨by simp [E2, coeff_pser_zmod8], by simp [E2, coeff_pser_zmod8],
      by simpa [E2, coeff_pser_zmod8] using hc11, by simp [E2, coeff_pser_zmod8]⟩
  have hE3 : E3.coeff 0 = 1 ∧ E3.coeff 1 = 0 ∧ E3.coeff 2 = 0 ∧ E3.coeff 3 = -1 :=
    ⟨by simp [E3, coeff_pser_zmod8], by simp [E3, coeff_pser_zmod8],
      by simp [E3, coeff_pser_zmod8], by simpa [E3, coeff_pser_zmod8] using hc11⟩
  have hE4 : E4.coeff 0 = 1 ∧ E4.coeff 1 = 0 ∧ E4.coeff 2 = 0 ∧ E4.coeff 3 = 0 :=
    ⟨by simp [E4, coeff_pser_zmod8], by simp [E4, coeff_pser_zmod8],
      by simp [E4, coeff_pser_zmod8], by simp [E4, coeff_pser_zmod8]⟩
  have hE6 : E6.coeff 0 = 1 ∧ E6.coeff 1 = 0 ∧ E6.coeff 2 = 0 ∧ E6.coeff 3 = 0 :=
    ⟨by simp [E6, coeff_pser_zmod8], by simp [E6, coeff_pser_zmod8],
      by simp [E6, coeff_pser_zmod8], by simp [E6, coeff_pser_zmod8]⟩
  have hE12 : E12.coeff 0 = 1 ∧ E12.coeff 1 = 0 ∧ E12.coeff 2 = 0 ∧ E12.coeff 3 = 0 :=
    ⟨by simp [E12, coeff_pser_zmod8], by simp [E12, coeff_pser_zmod8],
      by simp [E12, coeff_pser_zmod8], by simp [E12, coeff_pser_zmod8]⟩
  have hD0 : D.coeff 0 = 1 := by
    simp [D, pow_two, coeff_mul_zero, hc10, hE3.1, hE4.1, hE12.1]
  have hD1 : D.coeff 1 = 6 := by
    simp only [D, pow_two, coeff_mul_one, coeff_mul_zero, hc10, hc11, hE3.1, hE3.2.1,
      hE4.1, hE4.2.1, hE12.1, hE12.2.1]
    decide
  have hD2 : D.coeff 2 = 7 := by
    simp only [D, pow_two, coeff_mul_two, coeff_mul_one, coeff_mul_zero, hc10, hc11, hc12,
      hE3.1, hE3.2.1, hE3.2.2.1, hE4.1, hE4.2.1, hE4.2.2.1, hE12.1, hE12.2.1, hE12.2.2.1]
    decide
  have hD3 : D.coeff 3 = 0 := by
    simp only [D, pow_two, coeff_mul_three, coeff_mul_two, coeff_mul_one, coeff_mul_zero,
      hc10, hc11, hc12, hc13, hE3.1, hE3.2.1, hE3.2.2.1, hE3.2.2.2,
      hE4.1, hE4.2.1, hE4.2.2.1, hE4.2.2.2, hE12.1, hE12.2.1, hE12.2.2.1, hE12.2.2.2]
    decide
  have hR0 : (E2 ^ 3 * E6 ^ 3).coeff 0 = 1 := by
    simp [pow_succ, pow_zero, one_mul, coeff_mul_zero, hE2.1, hE6.1]
  have hR1 : (E2 ^ 3 * E6 ^ 3).coeff 1 = 0 := by
    simp [pow_succ, pow_zero, one_mul, coeff_mul_one, coeff_mul_zero, hE2.1, hE2.2.1, hE6.1,
      hE6.2.1]
  have hR2 : (E2 ^ 3 * E6 ^ 3).coeff 2 = 5 := by
    simp only [pow_succ, pow_zero, one_mul, coeff_mul_two, coeff_mul_one, coeff_mul_zero,
      hE2.1, hE2.2.1, hE2.2.2.1, hE6.1, hE6.2.1, hE6.2.2.1]
    decide
  have hR3 : (E2 ^ 3 * E6 ^ 3).coeff 3 = 0 := by
    simp only [pow_succ, pow_zero, one_mul, coeff_mul_three, coeff_mul_two, coeff_mul_one,
      coeff_mul_zero, hE2.1, hE2.2.1, hE2.2.2.1, hE2.2.2.2, hE6.1, hE6.2.1, hE6.2.2.1, hE6.2.2.2]
    decide
  have h8 : (8 : ZMod 8) = 0 := by decide
  have hG0 : G.coeff 0 = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) hGD
    rw [coeff_mul_zero, hD0, mul_one, hR0] at h0; exact h0
  have hG1 : G.coeff 1 = 2 := by
    have h1 := congrArg (PowerSeries.coeff 1) hGD
    rw [coeff_mul_one, hG0, hD1, hD0, hR1] at h1; linear_combination h1 - h8
  have hG2 : G.coeff 2 = 2 := by
    have h2 := congrArg (PowerSeries.coeff 2) hGD
    rw [coeff_mul_two, hG0, hG1, hD2, hD1, hD0, hR2] at h2; linear_combination h2 - 2 * h8
  have hG3 : G.coeff 3 = 6 := by
    have h3 := congrArg (PowerSeries.coeff 3) hGD
    rw [coeff_mul_three, hG0, hG1, hG2, hD3, hD2, hD1, hD0, hR3] at h3
    linear_combination h3 - 4 * h8
  have hG3' : G.coeff 3 = (schurOverpartitionCount 3 6 : ZMod 8) := by
    dsimp only [G]
    rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries]
  exact hG3'.symm.trans hG3

/-- Counterexample showing literal Eq. (4.25) (source line 716, printing `12n + 6`
instead of `12n + 8`) fails at `n = 0`: `\overline{S_3}(6) = 6 ≠ 2` in `ZMod 8`. -/
theorem tsp3n2new3_literal_false :
    ∃ n : ℕ,
      (dissect 12 6 (schurOverpartitionSeries 3 (ZMod 8))).coeff n ≠
        (4 * (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 3 *
            Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)))) -
          2 * (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4 *
            Ring.inverse (pentagonalSeries (ZMod 8) ^ 2 *
              expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2))).coeff n := by
  refine ⟨0, ?_⟩
  simp only [← pser_def]
  rw [PowerSeries.coeff_dissect, mul_zero, zero_add, coeff_schurOverpartitionSeries,
    schurOverpartitionCount_three_six_zmod8, map_sub,
    show (4 : (ZMod 8)⟦X⟧) = C 4 from rfl, show (2 : (ZMod 8)⟦X⟧) = C 2 from rfl,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul, map_pow, constantCoeff_pser 6,
    cc_inv_of_cc_one (isUnit_pser 2) (constantCoeff_pser 2),
    map_mul, map_pow, constantCoeff_pser 6,
    cc_inv_of_cc_one
      (((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).pow 2).mul ((isUnit_pser 3).pow 2))
      (by rw [map_mul, map_pow, map_pow, PowerSeries.constantCoeff_pentagonalSeries,
            constantCoeff_pser 3]; decide)]
  decide

private lemma four_pow_mul_three_add_two (n β : ℕ) :
    ∃ m : ℕ, 4 ^ β * (3 * n + 2) = 3 * m + 2 := by
  induction β with
  | zero => exact ⟨n, by ring⟩
  | succ β ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨4 * m + 2, ?_⟩
    rw [pow_succ', mul_assoc, hm]; ring

/-- Congruence Eq. (4.4): for all `n β j : ℕ` with `j ≤ 1` (generalizing the paper's
`β ≥ 1` to all `β ≥ 0`),
`\overline{S_3}(2^{2β + j}(3n + 2)) ≡ \overline{S_3}(2^j (3n + 2)) [MOD 8]`. -/
theorem schurOverpartitionCount_three_two_pow_even_add_modEq (n β j : ℕ) (hj : j ≤ 1) :
    schurOverpartitionCount 3 (2 ^ (2 * β + j) * (3 * n + 2)) ≡
      schurOverpartitionCount 3 (2 ^ j * (3 * n + 2)) [MOD 8] := by
  have h128 : ∀ m : ℕ,
      schurOverpartitionCount 3 (12 * m + 8) ≡ schurOverpartitionCount 3 (3 * m + 2) [MOD 8] := by
    intro m
    have h := congrArg (PowerSeries.coeff m)
      (dissect_twelve_eight_schurOverpartitionSeries_three_zmod8.trans
        dissect_three_two_schurOverpartitionSeries_three_zmod8.symm)
    rw [PowerSeries.coeff_dissect, PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries,
      coeff_schurOverpartitionSeries, ZMod.natCast_eq_natCast_iff] at h
    exact h
  induction β with
  | zero => simp [Nat.ModEq.refl]
  | succ β ih =>
    obtain ⟨m, hm⟩ := four_pow_mul_three_add_two n β
    have hpow : 2 ^ (2 * β) = 4 ^ β := by
      rw [pow_mul]; norm_num
    interval_cases j
    · rw [add_zero] at ih ⊢
      have heq1 : 2 ^ (2 * (β + 1)) * (3 * n + 2) = 12 * m + 8 := by
        rw [show 2 * (β + 1) = 2 * β + 2 by ring, pow_add, hpow,
          show 4 ^ β * 2 ^ 2 * (3 * n + 2) = 4 * (4 ^ β * (3 * n + 2)) by ring, hm]
        ring
      have heq2 : 2 ^ (2 * β) * (3 * n + 2) = 3 * m + 2 := by rw [hpow, hm]
      rw [heq1]
      exact (h128 m).trans (heq2 ▸ ih)
    · have heq1 : 2 ^ (2 * (β + 1) + 1) * (3 * n + 2) = 24 * m + 16 := by
        rw [show 2 * (β + 1) + 1 = 2 * β + 3 by ring, pow_add, hpow,
          show 4 ^ β * 2 ^ 3 * (3 * n + 2) = 8 * (4 ^ β * (3 * n + 2)) by ring, hm]
        ring
      have heq2 : 2 ^ (2 * β + 1) * (3 * n + 2) = 6 * m + 4 := by
        rw [pow_add, hpow, show 4 ^ β * 2 ^ 1 * (3 * n + 2) = 2 * (4 ^ β * (3 * n + 2)) by ring,
          hm]
        ring
      rw [heq1]
      exact (schurOverpartitionCount_three_twentyFour_add_sixteen_modEq m).trans (heq2 ▸ ih)

end ModEight

end Papers.arxiv_2508_16346
