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

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Basic Congruences and Dissections for $\overline{S_9}(n)$ and $\overline{S_t^r}(n)$

Formalization of the general $2^{\zeta + 1}$-congruence Eq. (3.1) for
$\overline{S_t^r}(n)$, the $6$-dissections Eq. (3.4)–Eq. (3.6) (together with the
repaired Eq. (3.8) and counterexample `tsp91_literal_false`), and the congruences
Eq. (3.9)–Eq. (3.12) modulo $8$, $16$, and $32$ with all intermediate `ZMod`
series identities Eq. (3.13)–Eq. (3.20) from Section 3 of
K. C. Ajeyakashi, H. S. Sumanth Bharadwaj, and S. Chandankumar, *Extending Recent Congruence
Results on $t$-Schur Overpartitions* (`arXiv:2508.16346v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_16346.schurOverpartitionTupleSeries_two_pow_mul_add_zmod`,
  `Papers.arxiv_2508_16346.schurOverpartitionTupleCount_two_pow_mul_add_modEq` (Eq. (3.1)).
- `Papers.arxiv_2508_16346.schurOverpartitionSeries_nine` (Eq. (3.7)),
  `Papers.arxiv_2508_16346.dissect_two_one_schurOverpartitionSeries_nine` (repaired
  Eq. (3.8)), `Papers.arxiv_2508_16346.schurOverpartitionCount_nine_one`,
  `Papers.arxiv_2508_16346.tsp91_literal_false`.
- `Papers.arxiv_2508_16346.dissect_six_one_schurOverpartitionSeries_nine` (Eq. (3.4)),
  `Papers.arxiv_2508_16346.dissect_six_three_schurOverpartitionSeries_nine` (Eq. (3.5)),
  `Papers.arxiv_2508_16346.dissect_six_five_schurOverpartitionSeries_nine` (Eq. (3.6)).
- `Papers.arxiv_2508_16346.dissect_six_one_schurOverpartitionSeries_nine_zmod8`
  (Eq. (3.13)),
  `Papers.arxiv_2508_16346.dissect_six_five_schurOverpartitionSeries_nine_zmod16`
  (Eq. (3.14)),
  `Papers.arxiv_2508_16346.dissect_six_three_schurOverpartitionSeries_nine_zmod16`
  (Eq. (3.15)),
  `Papers.arxiv_2508_16346.dissect_eighteen_three_schurOverpartitionSeries_nine_zmod16`
  (Eq. (3.16)),
  `Papers.arxiv_2508_16346.dissect_eighteen_nine_schurOverpartitionSeries_nine_zmod16`
  (Eq. (3.17)),
  `Papers.arxiv_2508_16346.dissect_eighteen_fifteen_schurOverpartitionSeries_nine_zmod16`
  (Eq. (3.18)),
  `Papers.arxiv_2508_16346.dissect_six_five_schurOverpartitionSeries_nine_zmod32`
  (Eq. (3.19)),
  `Papers.arxiv_2508_16346.dissect_twelve_eleven_schurOverpartitionSeries_nine_zmod32`
  (Eq. (3.20)).
- `Papers.arxiv_2508_16346.schurOverpartitionCount_nine_twelve_add_seven_modEq`
  (Eq. (3.9)),
  `Papers.arxiv_2508_16346.schurOverpartitionCount_nine_six_add_three_modEq` (Eq. (3.10)),
  `Papers.arxiv_2508_16346.schurOverpartitionCount_nine_six_add_five_modEq` (Eq. (3.11)),
  `Papers.arxiv_2508_16346.schurOverpartitionCount_nine_twentyFour_add_twentyThree_modEq`
  (Eq. (3.12)).

## Source correspondence

- `t-_Schur_Overpartions.tex`: Section 3 (lines 353–431,
  Eq. (3.1), Eq. (3.4)–Eq. (3.8), Eq. (3.9)–Eq. (3.20)).

## Formalization Notes

- Eq. (3.8) omits a factor of `2` on the right-hand side (`tsp91_literal_false` shows that
  literal Eq. (3.8) fails at `n = 0`: `schurOverpartitionCount 9 1 = 2 ≠ 1`). Repaired in
  `dissect_two_one_schurOverpartitionSeries_nine`.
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

private lemma isUnit_pser {R : Type*} [CommRing R] (k : ℕ) [NeZero k] : IsUnit (pser R k) := by
  rw [pser_def]; exact isUnit_expand_E k

private lemma expand_pentagonal_eq_pser {R : Type*} [CommRing R] (a : ℕ) [NeZero a] :
    expand a (NeZero.ne a) (pentagonalSeries R) = pser R a := rfl

private lemma expand_pser {R : Type*} [CommRing R] (a b : ℕ) [NeZero a] [NeZero b] :
    expand a (NeZero.ne a) (pser R b) = pser R (a * b) := by
  rw [pser_def, pser_def, expand_expand_eq']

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

private lemma dissect_dissect {R : Type*} [Semiring R] (a b r₁ r₂ : ℕ) (f : R⟦X⟧) :
    dissect a r₁ (dissect b r₂ f) = dissect (b * a) (b * r₁ + r₂) f := by
  ext n; simp only [PowerSeries.coeff_dissect]; congr 1
  rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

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
    _ = (E * B * D) := by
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

private lemma pser_sq_zmod2 (k : ℕ) [NeZero k] :
    pser (ZMod 2) k ^ 2 = pser (ZMod 2) (2 * k) := by
  rw [pser_def, pser_def]
  simpa using PowerSeries.expand_pentagonalSeries_pow_prime_pow_zmod
    Nat.prime_two (le_refl 1) (NeZero.ne k) 1

private lemma pser_pow_four_zmod4 (k : ℕ) [NeZero k] :
    pser (ZMod 4) k ^ 4 = pser (ZMod 4) (2 * k) ^ 2 := by
  rw [pser_def, pser_def]
  simpa using PowerSeries.expand_pentagonalSeries_pow_prime_pow_zmod
    Nat.prime_two (by decide : 1 ≤ 2) (NeZero.ne k) 1

/-! ### General $2^{\zeta + 1}$-Congruence (Eq. (3.1)) -/

section MainCongruence

/-- Series-level congruence Eq. (3.1) modulo `2 ^ (ζ + 1)` for `r`-tuples of `t`-Schur
overpartitions. Holds for all `ζ η m : ℕ` (generalizing the paper's `ζ, η ≥ 1`). -/
theorem schurOverpartitionTupleSeries_two_pow_mul_add_zmod {t : ℕ} (ht_odd : Odd t)
    (ht : 3 ≤ t) (ζ η m : ℕ) :
    schurOverpartitionTupleSeries t (2 ^ ζ * m + η) (ZMod (2 ^ (ζ + 1))) =
      schurOverpartitionTupleSeries t η (ZMod (2 ^ (ζ + 1))) := by
  set R := ZMod (2 ^ (ζ + 1))
  have ht0 : t ≠ 0 := by omega
  have hbt := fun {k : ℕ} (hk : k ≠ 0) ↦
    PowerSeries.expand_pentagonalSeries_pow_prime_pow_zmod
      Nat.prime_two (Nat.succ_pos ζ) hk 1
  have h1 : pentagonalSeries R ^ 2 ^ (ζ + 1) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 ^ ζ := by
    simpa [PowerSeries.expand_one_apply] using hbt (k := 1) one_ne_zero
  have h2 : expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 ^ (ζ + 1) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 ^ ζ := by
    simpa using hbt (k := 2) (NeZero.ne 2)
  have ht1 : expand t (by omega) (pentagonalSeries R) ^ 2 ^ (ζ + 1) =
      expand (2 * t) (by omega) (pentagonalSeries R) ^ 2 ^ ζ := by
    simpa [mul_comm t 2] using hbt (k := t) ht0
  have ht2 : expand (2 * t) (by omega) (pentagonalSeries R) ^ 2 ^ (ζ + 1) =
      expand (4 * t) (by omega) (pentagonalSeries R) ^ 2 ^ ζ := by
    simpa [show 2 * (2 * t) = 4 * t by ring] using hbt (k := 2 * t) (by omega)
  have heul := congrArg (· ^ 2 ^ ζ) (schurOverpartitionSeries_mul_euler ht_odd ht R)
  have hpow :
      (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand (2 * t) (by omega) (pentagonalSeries R) ^ 3) ^ 2 ^ ζ =
        (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand t (by omega) (pentagonalSeries R) ^ 2 *
          expand (4 * t) (by omega) (pentagonalSeries R)) ^ 2 ^ ζ := by
    have he1 : (pentagonalSeries R ^ 2) ^ 2 ^ ζ = pentagonalSeries R ^ 2 ^ (ζ + 1) := by
      rw [← pow_mul, ← pow_succ']
    have he2 : (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2) ^ 2 ^ ζ =
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 ^ (ζ + 1) := by
      rw [← pow_mul, ← pow_succ']
    have het : (expand t (by omega) (pentagonalSeries R) ^ 2) ^ 2 ^ ζ =
        expand t (by omega) (pentagonalSeries R) ^ 2 ^ (ζ + 1) := by
      rw [← pow_mul, ← pow_succ']
    have he2t : (expand (2 * t) (by omega) (pentagonalSeries R) ^ 2) ^ 2 ^ ζ =
        expand (2 * t) (by omega) (pentagonalSeries R) ^ 2 ^ (ζ + 1) := by
      rw [← pow_mul, ← pow_succ']
    calc (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand (2 * t) (by omega) (pentagonalSeries R) ^ 3) ^ 2 ^ ζ
        = (pentagonalSeries R ^ 2) ^ 2 ^ ζ *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 ^ ζ *
            ((expand (2 * t) (by omega) (pentagonalSeries R) ^ 2) ^ 2 ^ ζ *
              expand (2 * t) (by omega) (pentagonalSeries R) ^ 2 ^ ζ) := by
            simp only [mul_pow, show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one]
      _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 ^ ζ *
            expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 ^ (ζ + 1) *
            (expand (4 * t) (by omega) (pentagonalSeries R) ^ 2 ^ ζ *
              expand t (by omega) (pentagonalSeries R) ^ 2 ^ (ζ + 1)) := by
            rw [he1, he2t, h1, ← h2, ← ht1, ← ht2]
      _ = (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
            expand t (by omega) (pentagonalSeries R) ^ 2 *
            expand (4 * t) (by omega) (pentagonalSeries R)) ^ 2 ^ ζ := by
            rw [← he2, ← het]
            simp only [mul_pow, show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one]; ring
  have hu : IsUnit ((pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
      expand (2 * t) (by omega) (pentagonalSeries R) ^ 3) ^ 2 ^ ζ) :=
    ((((PowerSeries.isUnit_pentagonalSeries R).pow 2).mul (isUnit_expand_E 4)).mul
      ((PowerSeries.isUnit_expand_pentagonalSeries R (by omega : 2 * t ≠ 0)).pow 3)).pow _
  have hS : schurOverpartitionSeries t R ^ 2 ^ ζ = 1 := by
    refine hu.mul_right_cancel ?_
    calc schurOverpartitionSeries t R ^ 2 ^ ζ *
          (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand (2 * t) (by omega) (pentagonalSeries R) ^ 3) ^ 2 ^ ζ
        = (schurOverpartitionSeries t R * pentagonalSeries R ^ 2 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand (2 * t) (by omega) (pentagonalSeries R) ^ 3) ^ 2 ^ ζ := by
            simp only [mul_pow]; ring
      _ = _ := by rw [heul, hpow, one_mul]
  rw [schurOverpartitionTupleSeries_eq_pow, schurOverpartitionTupleSeries_eq_pow,
    pow_add _ (2 ^ ζ * m) η, pow_mul, hS, one_pow, one_mul]

/-- Congruence Eq. (3.1): for odd `t ≥ 3` and all `ζ η m n : ℕ` (generalizing the
paper's `ζ, η ≥ 1`), `\overline{S_t^{2^ζ m + η}}(n) ≡ \overline{S_t^η}(n) [MOD 2 ^ (ζ + 1)]`. -/
theorem schurOverpartitionTupleCount_two_pow_mul_add_modEq (t : ℕ) (ht_odd : Odd t)
    (ht : 3 ≤ t) (ζ η m n : ℕ) :
    schurOverpartitionTupleCount t (2 ^ ζ * m + η) n ≡
      schurOverpartitionTupleCount t η n [MOD 2 ^ (ζ + 1)] := by
  have h := congrArg (PowerSeries.coeff n)
    (schurOverpartitionTupleSeries_two_pow_mul_add_zmod ht_odd ht ζ η m)
  rw [coeff_schurOverpartitionTupleSeries, coeff_schurOverpartitionTupleSeries,
    ZMod.natCast_eq_natCast_iff] at h
  exact h

end MainCongruence

/-! ### Generating Series and $6$-Dissections for $\overline{S_9}(n)$ -/

section DissectionsNine

/-- Generating function Eq. (3.7) for `\overline{S_9}(n)`:
`f_2^3 f_9^2 f_{36} / (f_1^2 f_4 f_{18}^3)`. -/
theorem schurOverpartitionSeries_nine (R : Type*) [CommRing R] :
    schurOverpartitionSeries 9 R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
          expand 36 (NeZero.ne 36) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R ^ 2 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3) := by
  simpa using schurOverpartitionSeries_eq_euler_ringInverse (R := R)
    (show Odd 9 by decide) (by decide)

/-- Repaired $2$-dissection Eq. (3.8) for `\overline{S_9}(2n + 1)` (restoring the factor
of `2` omitted in the source): `dissect 2 1 (S_9) = 2 f_2 f_6^2 f_{18} / (f_1^2 f_9^2)`. -/
theorem dissect_two_one_schurOverpartitionSeries_nine (R : Type*) [CommRing R] :
    dissect 2 1 (schurOverpartitionSeries 9 R) =
      2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R ^ 2 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2)) := by
  have h9 := schurOverpartitionSeries_nine R
  have hf9 := expand_nine_pentagonalSeries_mul_inv_dissect_two R
  simp only [← pser_def] at h9 hf9 ⊢
  let E1 := pentagonalSeries R
  let E2 := pser R 2; let E3 := pser R 3; let E4 := pser R 4
  let E6 := pser R 6; let E9 := pser R 9; let E12 := pser R 12
  let E18 := pser R 18; let E36 := pser R 36
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries R
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu3 : IsUnit E3 := isUnit_pser 3
  have hu4 : IsUnit E4 := isUnit_pser 4; have hu6 : IsUnit E6 := isUnit_pser 6
  have hu9 : IsUnit E9 := isUnit_pser 9; have hu12 : IsUnit E12 := isUnit_pser 12
  have hu18 : IsUnit E18 := isUnit_pser 18; have hu36 : IsUnit E36 := isUnit_pser 36
  let C1 := E1 ^ 3 * E18 * Ring.inverse (E2 * E9 ^ 3)
  let A1 := E6 ^ 3 * E9 * Ring.inverse (E1 ^ 2 * E3 * E18)
  let B1 := E2 ^ 2 * E3 * E18 * Ring.inverse (E1 ^ 3 * E6)
  have huC1 : IsUnit (E2 * E9 ^ 3) := hu2.mul (hu9.pow 3)
  have huA1 : IsUnit (E1 ^ 2 * E3 * E18) := ((hu1.pow 2).mul hu3).mul hu18
  have huB1 : IsUnit (E1 ^ 3 * E6) := (hu1.pow 3).mul hu6
  have hC2 : expand 2 (NeZero.ne 2) C1 = E2 ^ 3 * E36 * Ring.inverse (E4 * E18 ^ 3) := by
    dsimp only [C1, E1, E2, E4, E9, E18, E36]
    rw [map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ huC1, map_mul, map_pow,
      expand_pentagonal_eq_pser 2, expand_pser 2 18, expand_pser 2 2, expand_pser 2 9]
  have hA2 : expand 2 (NeZero.ne 2) A1 = E12 ^ 3 * E18 * Ring.inverse (E2 ^ 2 * E6 * E36) := by
    dsimp only [A1, E1, E2, E3, E6, E9, E12, E18, E36]
    rw [map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ huA1, map_mul, map_mul, map_pow,
      expand_pentagonal_eq_pser 2, expand_pser 2 6, expand_pser 2 9, expand_pser 2 3,
      expand_pser 2 18]
  have hB2 : expand 2 (NeZero.ne 2) B1 = E4 ^ 2 * E6 * E36 * Ring.inverse (E2 ^ 3 * E12) := by
    dsimp only [B1, E1, E2, E3, E4, E6, E12, E18, E36]
    rw [map_mul, map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ huB1, map_mul, map_pow,
      expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3, expand_pser 2 18,
      expand_pser 2 6]
  have hsplit : schurOverpartitionSeries 9 R =
      expand 2 (NeZero.ne 2) (C1 * (A1 ^ 2 + X * B1 ^ 2)) +
        X * expand 2 (NeZero.ne 2) (2 * (C1 * A1 * B1)) := by
    have h9' : schurOverpartitionSeries 9 R =
        expand 2 (NeZero.ne 2) C1 * (E9 * Ring.inverse E1) ^ 2 := by
      rw [h9, hC2]
      symm
      calc (E2 ^ 3 * E36 * Ring.inverse (E4 * E18 ^ 3)) * (E9 * Ring.inverse E1) ^ 2
          = (E2 ^ 3 * E36 * Ring.inverse (E4 * E18 ^ 3)) * (E9 ^ 2 * Ring.inverse (E1 ^ 2)) := by
              rw [mul_pow, Ring.inverse_pow]
        _ = _ := by
              refine div_mul_div_eq_div (hu4.mul (hu18.pow 3)) (hu1.pow 2)
                (((hu1.pow 2).mul hu4).mul (hu18.pow 3)) ?_
              ring
    have hf9' : E9 * Ring.inverse E1 =
        expand 2 (NeZero.ne 2) A1 + X * expand 2 (NeZero.ne 2) B1 := by
      rw [hf9, hA2, hB2]; ring
    rw [h9', hf9']
    simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X]
    ring
  rw [PowerSeries.dissect_two_one_of_eq hsplit]
  have hsimp : C1 * A1 * B1 = E2 * E6 ^ 2 * E18 * Ring.inverse (E1 ^ 2 * E9 ^ 2) := by
    dsimp only [C1, A1, B1]
    refine (((huC1.mul huA1).mul huB1).mul ((hu1.pow 2).mul (hu9.pow 2))).mul_right_cancel ?_
    calc (E1 ^ 3 * E18 * Ring.inverse (E2 * E9 ^ 3)) *
          (E6 ^ 3 * E9 * Ring.inverse (E1 ^ 2 * E3 * E18)) *
          (E2 ^ 2 * E3 * E18 * Ring.inverse (E1 ^ 3 * E6)) *
          ((E2 * E9 ^ 3) * (E1 ^ 2 * E3 * E18) * (E1 ^ 3 * E6) * (E1 ^ 2 * E9 ^ 2))
        = (E1 ^ 3 * E2 ^ 2 * E3 * E6 ^ 3 * E9 * E18 ^ 2) *
            ((Ring.inverse (E2 * E9 ^ 3) * (E2 * E9 ^ 3)) *
              (Ring.inverse (E1 ^ 2 * E3 * E18) * (E1 ^ 2 * E3 * E18)) *
              (Ring.inverse (E1 ^ 3 * E6) * (E1 ^ 3 * E6))) * (E1 ^ 2 * E9 ^ 2) := by ring
      _ = (E2 * E6 ^ 2 * E18) *
            (Ring.inverse (E1 ^ 2 * E9 ^ 2) * (E1 ^ 2 * E9 ^ 2)) *
            ((E2 * E9 ^ 3) * (E1 ^ 2 * E3 * E18) * (E1 ^ 3 * E6)) := by
            rw [Ring.inverse_mul_cancel _ huC1, Ring.inverse_mul_cancel _ huA1,
              Ring.inverse_mul_cancel _ huB1, Ring.inverse_mul_cancel _ ((hu1.pow 2).mul
              (hu9.pow 2))]; ring
      _ = _ := by ring
  rw [hsimp]

/-- Exact value `\overline{S_9}(1) = 2`. -/
theorem schurOverpartitionCount_nine_one : schurOverpartitionCount 9 1 = 2 := by
  have h := congrArg (PowerSeries.coeff 0) (dissect_two_one_schurOverpartitionSeries_nine ℤ)
  simp only [← pser_def] at h
  rw [PowerSeries.coeff_dissect, mul_zero, zero_add, coeff_schurOverpartitionSeries,
    show (2 : ℤ⟦X⟧) = C 2 by rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, map_mul, map_pow,
    constantCoeff_pser 2, constantCoeff_pser 6, constantCoeff_pser 18,
    cc_inv_of_cc_one
      (((PowerSeries.isUnit_pentagonalSeries ℤ).pow 2).mul ((isUnit_pser 9).pow 2))
      (by rw [map_mul, map_pow, map_pow, PowerSeries.constantCoeff_pentagonalSeries,
            constantCoeff_pser 9]; norm_num)] at h
  norm_num at h; exact_mod_cast h

/-- Counterexample showing literal Eq. (3.8) (missing the factor `2`) fails at `n = 0`:
`\overline{S_9}(1) = 2 ≠ 1`. -/
theorem tsp91_literal_false :
    ∃ n : ℕ,
      (dissect 2 1 (schurOverpartitionSeries 9 ℤ)).coeff n ≠
        (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
          expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 2 *
          expand 18 (NeZero.ne 18) (pentagonalSeries ℤ) *
          Ring.inverse (pentagonalSeries ℤ ^ 2 *
            expand 9 (NeZero.ne 9) (pentagonalSeries ℤ) ^ 2)).coeff n := by
  refine ⟨0, ?_⟩
  simp only [← pser_def]
  rw [PowerSeries.coeff_dissect, mul_zero, zero_add, coeff_schurOverpartitionSeries,
    schurOverpartitionCount_nine_one, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
    map_mul, map_pow, constantCoeff_pser 2, constantCoeff_pser 6, constantCoeff_pser 18,
    cc_inv_of_cc_one
      (((PowerSeries.isUnit_pentagonalSeries ℤ).pow 2).mul ((isUnit_pser 9).pow 2))
      (by rw [map_mul, map_pow, map_pow, PowerSeries.constantCoeff_pentagonalSeries,
            constantCoeff_pser 9]; norm_num)]
  norm_num

private lemma dissect_two_one_schurOverpartitionSeries_nine_three_form (R : Type*) [CommRing R] :
    dissect 2 1 (schurOverpartitionSeries 9 R) =
      expand 3 (NeZero.ne 3) (2 * (pser R 2 ^ 6 * pser R 3 ^ 4 *
          Ring.inverse (pentagonalSeries R ^ 8 * pser R 6 ^ 2))) +
        X * expand 3 (NeZero.ne 3) (4 * (pser R 2 ^ 5 * pser R 3 * pser R 6 *
          Ring.inverse (pentagonalSeries R ^ 7))) +
        X ^ 2 * expand 3 (NeZero.ne 3) (8 * (pser R 2 ^ 4 * pser R 6 ^ 4 *
          Ring.inverse (pentagonalSeries R ^ 6 * pser R 3 ^ 2))) := by
  have htsp := dissect_two_one_schurOverpartitionSeries_nine R
  have hf2 := expand_two_mul_inv_sq_dissect_three R
  simp only [← pser_def] at htsp hf2
  let E1 := pentagonalSeries R
  let E2 := pser R 2; let E3 := pser R 3; let E6 := pser R 6
  let E9 := pser R 9; let E18 := pser R 18
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries R
  have hu2 : IsUnit E2 := isUnit_pser 2; have hu3 : IsUnit E3 := isUnit_pser 3
  have hu6 : IsUnit E6 := isUnit_pser 6; have hu9 : IsUnit E9 := isUnit_pser 9
  have hu18 : IsUnit E18 := isUnit_pser 18
  let D := E2 ^ 2 * E6 * Ring.inverse (E3 ^ 2)
  let G0 := E2 ^ 4 * E3 ^ 6 * Ring.inverse (E1 ^ 8 * E6 ^ 3)
  let G1 := 2 * (E2 ^ 3 * E3 ^ 3 * Ring.inverse (E1 ^ 7))
  let G2 := 4 * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (E1 ^ 6))
  have hD : expand 3 (NeZero.ne 3) D = E6 ^ 2 * E18 * Ring.inverse (E9 ^ 2) := by
    dsimp only [D, E2, E3, E6, E9, E18]
    rw [map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ (hu3.pow 2), map_pow,
      expand_pser 3 2, expand_pser 3 6, expand_pser 3 3]
  have hG0 : expand 3 (NeZero.ne 3) G0 = E6 ^ 4 * E9 ^ 6 * Ring.inverse (E3 ^ 8 * E18 ^ 3) := by
    dsimp only [G0, E1, E2, E3, E6, E9, E18]
    rw [map_mul, map_mul, map_pow, map_pow,
      map_ringInverse_of_isUnit _ ((hu1.pow 8).mul (hu6.pow 3)), map_mul, map_pow, map_pow,
      expand_pentagonal_eq_pser 3, expand_pser 3 2, expand_pser 3 3, expand_pser 3 6]
  have hG1 : expand 3 (NeZero.ne 3) G1 = 2 * (E6 ^ 3 * E9 ^ 3 * Ring.inverse (E3 ^ 7)) := by
    dsimp only [G1, E1, E2, E3, E6, E9]
    rw [map_mul, map_ofNat, map_mul, map_mul, map_pow, map_pow,
      map_ringInverse_of_isUnit _ (hu1.pow 7), map_pow, expand_pentagonal_eq_pser 3,
      expand_pser 3 2, expand_pser 3 3]
  have hG2 : expand 3 (NeZero.ne 3) G2 = 4 * (E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 6)) := by
    dsimp only [G2, E1, E2, E3, E6, E18]
    rw [map_mul, map_ofNat, map_mul, map_mul, map_pow, map_pow,
      map_ringInverse_of_isUnit _ (hu1.pow 6), map_pow, expand_pentagonal_eq_pser 3,
      expand_pser 3 2, expand_pser 3 6]
  have hprod : 2 * (E2 * E6 ^ 2 * E18 * Ring.inverse (E1 ^ 2 * E9 ^ 2)) =
      2 * (expand 3 (NeZero.ne 3) D * (E2 * Ring.inverse (E1 ^ 2))) := by
    refine congrArg (2 * ·) ?_
    rw [hD]; symm
    refine div_mul_div_eq_div (hu9.pow 2) (hu1.pow 2) ((hu1.pow 2).mul (hu9.pow 2)) ?_
    ring
  have hterm0 : 2 * (D * G0) = 2 * (E2 ^ 6 * E3 ^ 4 * Ring.inverse (E1 ^ 8 * E6 ^ 2)) := by
    refine congrArg (2 * ·) ?_
    dsimp only [D, G0]
    refine div_mul_div_eq_div (hu3.pow 2) ((hu1.pow 8).mul (hu6.pow 3))
      ((hu1.pow 8).mul (hu6.pow 2)) ?_
    ring
  have hterm1 : 2 * (D * G1) = 4 * (E2 ^ 5 * E3 * E6 * Ring.inverse (E1 ^ 7)) := by
    rw [show 2 * (D * G1) = 4 * (D * (E2 ^ 3 * E3 ^ 3 * Ring.inverse (E1 ^ 7))) by
        dsimp only [G1]; ring]
    refine congrArg (4 * ·) ?_
    dsimp only [D]
    refine div_mul_div_eq_div (hu3.pow 2) (hu1.pow 7) (hu1.pow 7) ?_
    ring
  have hterm2 : 2 * (D * G2) = 8 * (E2 ^ 4 * E6 ^ 4 * Ring.inverse (E1 ^ 6 * E3 ^ 2)) := by
    rw [show 2 * (D * G2) = 8 * (D * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (E1 ^ 6))) by
        dsimp only [G2]; ring]
    refine congrArg (8 * ·) ?_
    dsimp only [D]
    refine div_mul_div_eq_div (hu3.pow 2) (hu1.pow 6) ((hu1.pow 6).mul (hu3.pow 2)) ?_
    ring
  have hf2' : E2 * Ring.inverse (E1 ^ 2) =
      expand 3 (NeZero.ne 3) G0 + X * expand 3 (NeZero.ne 3) G1 +
        X ^ 2 * expand 3 (NeZero.ne 3) G2 := by
    rw [hf2, hG0, hG1, hG2]; ring
  rw [htsp, hprod, hf2', ← hterm0, ← hterm1, ← hterm2]
  simp only [map_mul, map_ofNat]
  ring

/-- `6`-dissection Eq. (3.4): `dissect 6 1 (S_9) = 2 f_2^6 f_3^4 / (f_1^8 f_6^2)`. -/
theorem dissect_six_one_schurOverpartitionSeries_nine (R : Type*) [CommRing R] :
    dissect 6 1 (schurOverpartitionSeries 9 R) =
      2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
        Ring.inverse (pentagonalSeries R ^ 8 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2)) := by
  rw [show dissect 6 1 (schurOverpartitionSeries 9 R) =
      dissect 3 0 (dissect 2 1 (schurOverpartitionSeries 9 R)) from
    (dissect_dissect 3 2 0 1 _).symm]
  simpa only [← pser_def] using
    PowerSeries.dissect_three_zero_of_eq
      (dissect_two_one_schurOverpartitionSeries_nine_three_form R)

/-- `6`-dissection Eq. (3.5): `dissect 6 3 (S_9) = 4 f_2^5 f_3 f_6 / f_1^7`. -/
theorem dissect_six_three_schurOverpartitionSeries_nine (R : Type*) [CommRing R] :
    dissect 6 3 (schurOverpartitionSeries 9 R) =
      4 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R ^ 7)) := by
  rw [show dissect 6 3 (schurOverpartitionSeries 9 R) =
      dissect 3 1 (dissect 2 1 (schurOverpartitionSeries 9 R)) from
    (dissect_dissect 3 2 1 1 _).symm]
  simpa only [← pser_def] using
    PowerSeries.dissect_three_one_of_eq
      (dissect_two_one_schurOverpartitionSeries_nine_three_form R)

/-- `6`-dissection Eq. (3.6): `dissect 6 5 (S_9) = 8 f_2^4 f_6^4 / (f_1^6 f_3^2)`. -/
theorem dissect_six_five_schurOverpartitionSeries_nine (R : Type*) [CommRing R] :
    dissect 6 5 (schurOverpartitionSeries 9 R) =
      8 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
        Ring.inverse (pentagonalSeries R ^ 6 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2)) := by
  rw [show dissect 6 5 (schurOverpartitionSeries 9 R) =
      dissect 3 2 (dissect 2 1 (schurOverpartitionSeries 9 R)) from
    (dissect_dissect 3 2 2 1 _).symm]
  simpa only [← pser_def] using
    PowerSeries.dissect_three_two_of_eq
      (dissect_two_one_schurOverpartitionSeries_nine_three_form R)

end DissectionsNine

/-! ### Intermediate `ZMod` Dissections and Headline Congruences for $\overline{S_9}(n)$ -/

section ZModCongruencesNine

/-- Congruence Eq. (3.13) in `(ZMod 8)⟦X⟧`: `dissect 6 1 (S_9) = 2 f_2^2`. -/
theorem dissect_six_one_schurOverpartitionSeries_nine_zmod8 :
    dissect 6 1 (schurOverpartitionSeries 9 (ZMod 8)) =
      2 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 := by
  rw [dissect_six_one_schurOverpartitionSeries_nine]
  simp only [← pser_def]
  have hmod :
      PowerSeries.map (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4))
          (pser (ZMod 8) 2 ^ 6 * pser (ZMod 8) 3 ^ 4 *
            Ring.inverse (pentagonalSeries (ZMod 8) ^ 8 * pser (ZMod 8) 6 ^ 2)) =
        PowerSeries.map (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4))
          (pser (ZMod 8) 2 ^ 2) := by
    have hu : IsUnit (pentagonalSeries (ZMod 8) ^ 8 * pser (ZMod 8) 6 ^ 2) :=
      ((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).pow 8).mul ((isUnit_pser 6).pow 2)
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ hu, map_mul, map_pow,
      map_pow, map_pow, map_pentagonalSeries_hom, map_pser, map_pser, map_pser]
    refine frac_eq_of_eq_mul
      (((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 8).mul ((isUnit_pser 6).pow 2)) ?_
    have h1 : pentagonalSeries (ZMod 4) ^ 4 = pser (ZMod 4) 2 ^ 2 := by
      simpa [pser_def, PowerSeries.expand_one] using pser_pow_four_zmod4 1
    have h3 := pser_pow_four_zmod4 3
    calc pser (ZMod 4) 2 ^ 6 * pser (ZMod 4) 3 ^ 4
        = pser (ZMod 4) 2 ^ 2 * (pser (ZMod 4) 2 ^ 2) ^ 2 * pser (ZMod 4) 3 ^ 4 := by ring
      _ = pser (ZMod 4) 2 ^ 2 * (pentagonalSeries (ZMod 4) ^ 4) ^ 2 * pser (ZMod 4) 6 ^ 2 := by
          rw [← h1, h3]
      _ = _ := by ring
  simpa using natCast_mul_eq_of_map_zmod (by decide : 4 ∣ 8) hmod

/-- Congruence Eq. (3.14) in `(ZMod 16)⟦X⟧`: `dissect 6 5 (S_9) = 8 f_2 f_6^3`. -/
theorem dissect_six_five_schurOverpartitionSeries_nine_zmod16 :
    dissect 6 5 (schurOverpartitionSeries 9 (ZMod 16)) =
      8 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 3) := by
  rw [dissect_six_five_schurOverpartitionSeries_nine]
  simp only [← pser_def]
  have hmod :
      PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 16) (ZMod 2))
          (pser (ZMod 16) 2 ^ 4 * pser (ZMod 16) 6 ^ 4 *
            Ring.inverse (pentagonalSeries (ZMod 16) ^ 6 * pser (ZMod 16) 3 ^ 2)) =
        PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 16) (ZMod 2))
          (pser (ZMod 16) 2 * pser (ZMod 16) 6 ^ 3) := by
    have hu : IsUnit (pentagonalSeries (ZMod 16) ^ 6 * pser (ZMod 16) 3 ^ 2) :=
      ((PowerSeries.isUnit_pentagonalSeries (ZMod 16)).pow 6).mul ((isUnit_pser 3).pow 2)
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ hu, map_mul, map_pow,
      map_pow, map_mul, map_pow, map_pentagonalSeries_hom, map_pser, map_pser, map_pser]
    refine frac_eq_of_eq_mul
      (((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).pow 6).mul ((isUnit_pser 3).pow 2)) ?_
    have h1 : pentagonalSeries (ZMod 2) ^ 2 = pser (ZMod 2) 2 := by
      simpa [pser_def, PowerSeries.expand_one] using pser_sq_zmod2 1
    have h3 := pser_sq_zmod2 3
    calc pser (ZMod 2) 2 ^ 4 * pser (ZMod 2) 6 ^ 4
        = pser (ZMod 2) 2 * pser (ZMod 2) 6 ^ 3 *
            ((pentagonalSeries (ZMod 2) ^ 2) ^ 3 * pser (ZMod 2) 3 ^ 2) := by
            rw [h1, h3]; ring
      _ = _ := by ring
  simpa using natCast_mul_eq_of_map_zmod (by decide : 2 ∣ 16) hmod

/-- Congruence Eq. (3.15) in `(ZMod 16)⟦X⟧`:
`dissect 6 3 (S_9) = 4 f_2^3 f_3 f_6 / f_1^3`. -/
theorem dissect_six_three_schurOverpartitionSeries_nine_zmod16 :
    dissect 6 3 (schurOverpartitionSeries 9 (ZMod 16)) =
      4 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) *
        Ring.inverse (pentagonalSeries (ZMod 16) ^ 3)) := by
  rw [dissect_six_three_schurOverpartitionSeries_nine]
  simp only [← pser_def]
  have hmod :
      PowerSeries.map (ZMod.castHom (by decide : 4 ∣ 16) (ZMod 4))
          (pser (ZMod 16) 2 ^ 5 * pser (ZMod 16) 3 * pser (ZMod 16) 6 *
            Ring.inverse (pentagonalSeries (ZMod 16) ^ 7)) =
        PowerSeries.map (ZMod.castHom (by decide : 4 ∣ 16) (ZMod 4))
          (pser (ZMod 16) 2 ^ 3 * pser (ZMod 16) 3 * pser (ZMod 16) 6 *
            Ring.inverse (pentagonalSeries (ZMod 16) ^ 3)) := by
    have hu7 : IsUnit (pentagonalSeries (ZMod 16) ^ 7) :=
      (PowerSeries.isUnit_pentagonalSeries (ZMod 16)).pow 7
    have hu3 : IsUnit (pentagonalSeries (ZMod 16) ^ 3) :=
      (PowerSeries.isUnit_pentagonalSeries (ZMod 16)).pow 3
    rw [map_mul, map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ hu7, map_pow, map_mul,
      map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ hu3, map_pow,
      map_pentagonalSeries_hom, map_pser, map_pser, map_pser]
    refine frac_eq_frac ((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 7)
      ((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 3) ?_
    have h1 : pentagonalSeries (ZMod 4) ^ 4 = pser (ZMod 4) 2 ^ 2 := by
      simpa [pser_def, PowerSeries.expand_one] using pser_pow_four_zmod4 1
    calc pser (ZMod 4) 2 ^ 5 * pser (ZMod 4) 3 * pser (ZMod 4) 6 * pentagonalSeries (ZMod 4) ^ 3
        = pser (ZMod 4) 2 ^ 3 * (pentagonalSeries (ZMod 4) ^ 4) * pser (ZMod 4) 3 *
            pser (ZMod 4) 6 * pentagonalSeries (ZMod 4) ^ 3 := by rw [h1]; ring
      _ = _ := by ring
  simpa using natCast_mul_eq_of_map_zmod (by decide : 4 ∣ 16) hmod

private lemma dissect_six_three_schurOverpartitionSeries_nine_zmod16_three_form :
    dissect 6 3 (schurOverpartitionSeries 9 (ZMod 16)) =
      expand 3 (NeZero.ne 3) (4 * pser (ZMod 16) 2 ^ 2) +
        X * expand 3 (NeZero.ne 3) (12 * (pser (ZMod 16) 2 ^ 5 * pser (ZMod 16) 3 ^ 5 *
          Ring.inverse (pentagonalSeries (ZMod 16) ^ 7 * pser (ZMod 16) 6))) +
        X ^ 2 * expand 3 (NeZero.ne 3) (24 * (pser (ZMod 16) 2 ^ 4 * pser (ZMod 16) 3 ^ 2 *
          pser (ZMod 16) 6 ^ 2 * Ring.inverse (pentagonalSeries (ZMod 16) ^ 6))) := by
  have h63 := dissect_six_three_schurOverpartitionSeries_nine_zmod16
  have h23 := expand_two_cube_mul_inv_cube_dissect_three (ZMod 16)
  simp only [← pser_def] at h63 h23
  let E1 := pentagonalSeries (ZMod 16)
  let E2 := pser (ZMod 16) 2; let E3 := pser (ZMod 16) 3; let E6 := pser (ZMod 16) 6
  let E9 := pser (ZMod 16) 9; let E18 := pser (ZMod 16) 18
  have hu1 : IsUnit E1 := PowerSeries.isUnit_pentagonalSeries (ZMod 16)
  have hu3 : IsUnit E3 := isUnit_pser 3; have hu6 : IsUnit E6 := isUnit_pser 6
  have hu9 : IsUnit E9 := isUnit_pser 9; have hu18 : IsUnit E18 := isUnit_pser 18
  let E := E1 * E2
  let H0 := E2 * Ring.inverse E1
  let H1 := 3 * (E2 ^ 4 * E3 ^ 5 * Ring.inverse (E1 ^ 8 * E6))
  let H2 := 6 * (E2 ^ 3 * E3 ^ 2 * E6 ^ 2 * Ring.inverse (E1 ^ 7))
  let H3 := 12 * (E2 ^ 2 * E6 ^ 5 * Ring.inverse (E1 ^ 6 * E3))
  have hE : expand 3 (NeZero.ne 3) E = E3 * E6 := by
    dsimp only [E, E1, E2, E3, E6]
    rw [map_mul, expand_pentagonal_eq_pser 3, expand_pser 3 2]
  have hH0 : expand 3 (NeZero.ne 3) H0 = E6 * Ring.inverse E3 := by
    dsimp only [H0, E1, E2, E3, E6]
    rw [map_mul, map_ringInverse_of_isUnit _ hu1, expand_pentagonal_eq_pser 3, expand_pser 3 2]
  have hH1 : expand 3 (NeZero.ne 3) H1 = 3 * (E6 ^ 4 * E9 ^ 5 * Ring.inverse (E3 ^ 8 * E18)) := by
    dsimp only [H1, E1, E2, E3, E6, E9, E18]
    rw [map_mul, map_ofNat, map_mul, map_mul, map_pow, map_pow,
      map_ringInverse_of_isUnit _ ((hu1.pow 8).mul hu6), map_mul, map_pow,
      expand_pentagonal_eq_pser 3, expand_pser 3 2, expand_pser 3 3, expand_pser 3 6]
  have hH2 : expand 3 (NeZero.ne 3) H2 =
      6 * (E6 ^ 3 * E9 ^ 2 * E18 ^ 2 * Ring.inverse (E3 ^ 7)) := by
    dsimp only [H2, E1, E2, E3, E6, E9, E18]
    rw [map_mul, map_ofNat, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      map_ringInverse_of_isUnit _ (hu1.pow 7), map_pow, expand_pentagonal_eq_pser 3,
      expand_pser 3 2, expand_pser 3 3, expand_pser 3 6]
  have hH3 : expand 3 (NeZero.ne 3) H3 = 12 * (E6 ^ 2 * E18 ^ 5 * Ring.inverse (E3 ^ 6 * E9)) := by
    dsimp only [H3, E1, E2, E3, E6, E9, E18]
    rw [map_mul, map_ofNat, map_mul, map_mul, map_pow, map_pow,
      map_ringInverse_of_isUnit _ ((hu1.pow 6).mul hu3), map_mul, map_pow,
      expand_pentagonal_eq_pser 3, expand_pser 3 2, expand_pser 3 6, expand_pser 3 3]
  have hprod : 4 * (E2 ^ 3 * E3 * E6 * Ring.inverse (E1 ^ 3)) =
      4 * expand 3 (NeZero.ne 3) E * (E2 ^ 3 * Ring.inverse (E1 ^ 3)) := by
    rw [hE]; ring
  have h0 : 4 * (E * H0) = 4 * E2 ^ 2 := by
    dsimp only [E, H0]
    calc 4 * (E1 * E2 * (E2 * Ring.inverse E1)) = 4 * (E2 ^ 2 * (Ring.inverse E1 * E1)) := by ring
      _ = 4 * E2 ^ 2 := by rw [Ring.inverse_mul_cancel _ hu1, mul_one]
  have h1 : 4 * (E * H1) = 12 * (E2 ^ 5 * E3 ^ 5 * Ring.inverse (E1 ^ 7 * E6)) := by
    rw [show 4 * (E * H1) = 12 * ((E1 * E2 * (E2 ^ 4 * E3 ^ 5)) * Ring.inverse (E1 ^ 8 * E6)) by
        dsimp only [E, H1]; ring]
    refine congrArg (12 * ·) ?_
    refine frac_eq_frac ((hu1.pow 8).mul hu6) ((hu1.pow 7).mul hu6) ?_
    ring
  have h2 : 4 * (E * H2) = 24 * (E2 ^ 4 * E3 ^ 2 * E6 ^ 2 * Ring.inverse (E1 ^ 6)) := by
    rw [show 4 * (E * H2) =
        24 * ((E1 * E2 * (E2 ^ 3 * E3 ^ 2 * E6 ^ 2)) * Ring.inverse (E1 ^ 7)) by
        dsimp only [E, H2]; ring]
    refine congrArg (24 * ·) ?_
    refine frac_eq_frac (hu1.pow 7) (hu1.pow 6) ?_
    ring
  have h48 : (4 : (ZMod 16)⟦X⟧) * 12 = 0 := by
    rw [show (4 : (ZMod 16)⟦X⟧) = C 4 from rfl, show (12 : (ZMod 16)⟦X⟧) = C 12 from rfl,
      ← map_mul, show (4 : ZMod 16) * 12 = 0 by decide, map_zero]
  have h3 : 4 * (E * H3) = 0 := by
    rw [show 4 * (E * H3) = ((4 : (ZMod 16)⟦X⟧) * 12) *
        (E * (E2 ^ 2 * E6 ^ 5 * Ring.inverse (E1 ^ 6 * E3))) by
          dsimp only [H3]; ring, h48, zero_mul]
  have h23' : E2 ^ 3 * Ring.inverse (E1 ^ 3) =
      expand 3 (NeZero.ne 3) H0 + X * expand 3 (NeZero.ne 3) H1 +
        X ^ 2 * expand 3 (NeZero.ne 3) H2 + X ^ 3 * expand 3 (NeZero.ne 3) H3 := by
    rw [h23, hH0, hH1, hH2, hH3]; ring
  rw [h63, hprod, h23', ← h0, ← h1, ← h2]
  have hex : 4 * expand 3 (NeZero.ne 3) E *
      (expand 3 (NeZero.ne 3) H0 + X * expand 3 (NeZero.ne 3) H1 +
        X ^ 2 * expand 3 (NeZero.ne 3) H2 + X ^ 3 * expand 3 (NeZero.ne 3) H3) =
      expand 3 (NeZero.ne 3) (4 * (E * H0)) + X * expand 3 (NeZero.ne 3) (4 * (E * H1)) +
        X ^ 2 * expand 3 (NeZero.ne 3) (4 * (E * H2)) +
        X ^ 3 * expand 3 (NeZero.ne 3) (4 * (E * H3)) := by
    simp only [map_mul, map_ofNat]; ring
  rw [hex, h3, map_zero, mul_zero, add_zero]

/-- Congruence Eq. (3.16) in `(ZMod 16)⟦X⟧`: `dissect 18 3 (S_9) = 4 f_2^2`. -/
theorem dissect_eighteen_three_schurOverpartitionSeries_nine_zmod16 :
    dissect 18 3 (schurOverpartitionSeries 9 (ZMod 16)) =
      4 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 := by
  rw [show dissect 18 3 (schurOverpartitionSeries 9 (ZMod 16)) =
      dissect 3 0 (dissect 6 3 (schurOverpartitionSeries 9 (ZMod 16))) from
    (dissect_dissect 3 6 0 3 _).symm]
  simpa only [← pser_def] using
    PowerSeries.dissect_three_zero_of_eq
      dissect_six_three_schurOverpartitionSeries_nine_zmod16_three_form

/-- Congruence Eq. (3.17) in `(ZMod 16)⟦X⟧`:
`dissect 18 9 (S_9) = -4 f_2^3 f_3 f_6 / f_1^3`. -/
theorem dissect_eighteen_nine_schurOverpartitionSeries_nine_zmod16 :
    dissect 18 9 (schurOverpartitionSeries 9 (ZMod 16)) =
      -4 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) *
        Ring.inverse (pentagonalSeries (ZMod 16) ^ 3)) := by
  rw [show dissect 18 9 (schurOverpartitionSeries 9 (ZMod 16)) =
      dissect 3 1 (dissect 6 3 (schurOverpartitionSeries 9 (ZMod 16))) from
    (dissect_dissect 3 6 1 3 _).symm]
  have h12 := PowerSeries.dissect_three_one_of_eq
    dissect_six_three_schurOverpartitionSeries_nine_zmod16_three_form
  simp only [← pser_def]
  have hmod :
      PowerSeries.map (ZMod.castHom (by decide : 4 ∣ 16) (ZMod 4))
          (pser (ZMod 16) 2 ^ 5 * pser (ZMod 16) 3 ^ 5 *
            Ring.inverse (pentagonalSeries (ZMod 16) ^ 7 * pser (ZMod 16) 6)) =
        PowerSeries.map (ZMod.castHom (by decide : 4 ∣ 16) (ZMod 4))
          (pser (ZMod 16) 2 ^ 3 * pser (ZMod 16) 3 * pser (ZMod 16) 6 *
            Ring.inverse (pentagonalSeries (ZMod 16) ^ 3)) := by
    have huL : IsUnit (pentagonalSeries (ZMod 16) ^ 7 * pser (ZMod 16) 6) :=
      ((PowerSeries.isUnit_pentagonalSeries (ZMod 16)).pow 7).mul (isUnit_pser 6)
    have huR : IsUnit (pentagonalSeries (ZMod 16) ^ 3) :=
      (PowerSeries.isUnit_pentagonalSeries (ZMod 16)).pow 3
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huL, map_mul, map_pow,
      map_mul, map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ huR, map_pow,
      map_pentagonalSeries_hom, map_pser, map_pser, map_pser]
    refine frac_eq_frac
      (((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 7).mul (isUnit_pser 6))
      ((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 3) ?_
    have h1 : pentagonalSeries (ZMod 4) ^ 4 = pser (ZMod 4) 2 ^ 2 := by
      simpa [pser_def, PowerSeries.expand_one] using pser_pow_four_zmod4 1
    have h3 := pser_pow_four_zmod4 3
    calc pser (ZMod 4) 2 ^ 5 * pser (ZMod 4) 3 ^ 5 * pentagonalSeries (ZMod 4) ^ 3
        = pser (ZMod 4) 2 ^ 3 * (pentagonalSeries (ZMod 4) ^ 4) *
            (pser (ZMod 4) 3 * pser (ZMod 4) 6 ^ 2) * pentagonalSeries (ZMod 4) ^ 3 := by
            rw [h1, ← h3]; ring
      _ = _ := by ring
  have h4 := natCast_mul_eq_of_map_zmod (by decide : 4 ∣ 16) hmod
  have h12_eq : (12 : (ZMod 16)⟦X⟧) = -4 := by
    rw [show (12 : (ZMod 16)⟦X⟧) = C 12 from rfl, show (-4 : (ZMod 16)⟦X⟧) = C (-4) by
      rw [map_neg, map_ofNat]]
    exact congrArg C (by decide : (12 : ZMod 16) = -4)
  rw [show (16 / 4 : ℕ) = 4 by decide, Nat.cast_ofNat] at h4
  rw [h12, h12_eq, neg_mul, h4, ← neg_mul]

/-- Congruence Eq. (3.18) in `(ZMod 16)⟦X⟧`:
`dissect 18 15 (S_9) = 8 f_2 f_6^3`. -/
theorem dissect_eighteen_fifteen_schurOverpartitionSeries_nine_zmod16 :
    dissect 18 15 (schurOverpartitionSeries 9 (ZMod 16)) =
      8 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 3) := by
  rw [show dissect 18 15 (schurOverpartitionSeries 9 (ZMod 16)) =
      dissect 3 2 (dissect 6 3 (schurOverpartitionSeries 9 (ZMod 16))) from
    (dissect_dissect 3 6 2 3 _).symm]
  have h24 := PowerSeries.dissect_three_two_of_eq
    dissect_six_three_schurOverpartitionSeries_nine_zmod16_three_form
  simp only [← pser_def]
  have hmod :
      PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 16) (ZMod 2))
          (pser (ZMod 16) 2 ^ 4 * pser (ZMod 16) 3 ^ 2 * pser (ZMod 16) 6 ^ 2 *
            Ring.inverse (pentagonalSeries (ZMod 16) ^ 6)) =
        PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 16) (ZMod 2))
          (pser (ZMod 16) 2 * pser (ZMod 16) 6 ^ 3) := by
    have hu : IsUnit (pentagonalSeries (ZMod 16) ^ 6) :=
      (PowerSeries.isUnit_pentagonalSeries (ZMod 16)).pow 6
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_ringInverse_of_isUnit _ hu,
      map_pow, map_mul, map_pow, map_pentagonalSeries_hom, map_pser, map_pser, map_pser]
    refine frac_eq_of_eq_mul ((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).pow 6) ?_
    have h1 : pentagonalSeries (ZMod 2) ^ 2 = pser (ZMod 2) 2 := by
      simpa [pser_def, PowerSeries.expand_one] using pser_sq_zmod2 1
    have h3 := pser_sq_zmod2 3
    calc pser (ZMod 2) 2 ^ 4 * pser (ZMod 2) 3 ^ 2 * pser (ZMod 2) 6 ^ 2
        = pser (ZMod 2) 2 * pser (ZMod 2) 6 ^ 3 * (pentagonalSeries (ZMod 2) ^ 2) ^ 3 := by
            rw [h1, h3]; ring
      _ = _ := by ring
  have h8 := natCast_mul_eq_of_map_zmod (by decide : 2 ∣ 16) hmod
  have h24_eq : (24 : (ZMod 16)⟦X⟧) = 8 := by
    rw [show (24 : (ZMod 16)⟦X⟧) = C 24 from rfl, show (8 : (ZMod 16)⟦X⟧) = C 8 from rfl]
    exact congrArg C (by decide : (24 : ZMod 16) = 8)
  rw [h24, h24_eq]
  simpa using h8

/-- Congruence Eq. (3.19) in `(ZMod 32)⟦X⟧`:
`dissect 6 5 (S_9) = 8 f_2^2 f_6^4 / (f_1^2 f_3^2)`. -/
theorem dissect_six_five_schurOverpartitionSeries_nine_zmod32 :
    dissect 6 5 (schurOverpartitionSeries 9 (ZMod 32)) =
      8 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 32)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 32)) ^ 4 *
        Ring.inverse (pentagonalSeries (ZMod 32) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 32)) ^ 2)) := by
  rw [dissect_six_five_schurOverpartitionSeries_nine]
  simp only [← pser_def]
  have hmod :
      PowerSeries.map (ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4))
          (pser (ZMod 32) 2 ^ 4 * pser (ZMod 32) 6 ^ 4 *
            Ring.inverse (pentagonalSeries (ZMod 32) ^ 6 * pser (ZMod 32) 3 ^ 2)) =
        PowerSeries.map (ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4))
          (pser (ZMod 32) 2 ^ 2 * pser (ZMod 32) 6 ^ 4 *
            Ring.inverse (pentagonalSeries (ZMod 32) ^ 2 * pser (ZMod 32) 3 ^ 2)) := by
    have huL : IsUnit (pentagonalSeries (ZMod 32) ^ 6 * pser (ZMod 32) 3 ^ 2) :=
      ((PowerSeries.isUnit_pentagonalSeries (ZMod 32)).pow 6).mul ((isUnit_pser 3).pow 2)
    have huR : IsUnit (pentagonalSeries (ZMod 32) ^ 2 * pser (ZMod 32) 3 ^ 2) :=
      ((PowerSeries.isUnit_pentagonalSeries (ZMod 32)).pow 2).mul ((isUnit_pser 3).pow 2)
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huL, map_mul, map_pow,
      map_pow, map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huR, map_mul,
      map_pow, map_pow, map_pentagonalSeries_hom, map_pser, map_pser, map_pser]
    refine frac_eq_frac
      (((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 6).mul ((isUnit_pser 3).pow 2))
      (((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 2).mul ((isUnit_pser 3).pow 2)) ?_
    have h1 : pentagonalSeries (ZMod 4) ^ 4 = pser (ZMod 4) 2 ^ 2 := by
      simpa [pser_def, PowerSeries.expand_one] using pser_pow_four_zmod4 1
    calc pser (ZMod 4) 2 ^ 4 * pser (ZMod 4) 6 ^ 4 *
          (pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 3 ^ 2)
        = pser (ZMod 4) 2 ^ 2 * (pentagonalSeries (ZMod 4) ^ 4) * pser (ZMod 4) 6 ^ 4 *
            (pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 3 ^ 2) := by rw [h1]; ring
      _ = _ := by ring
  simpa using natCast_mul_eq_of_map_zmod (by decide : 4 ∣ 32) hmod

/-- Congruence Eq. (3.20) in `(ZMod 32)⟦X⟧`:
`dissect 12 11 (S_9) = 16 f_4 f_6^3`. -/
theorem dissect_twelve_eleven_schurOverpartitionSeries_nine_zmod32 :
    dissect 12 11 (schurOverpartitionSeries 9 (ZMod 32)) =
      16 * (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 32)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 32)) ^ 3) := by
  have h41 := dissect_six_five_schurOverpartitionSeries_nine_zmod32
  have hf32 := expand_three_pentagonalSeries_sq_mul_inv_sq_dissect_two (ZMod 32)
  simp only [← pser_def] at h41 hf32 ⊢
  have hu1 : IsUnit (pentagonalSeries (ZMod 32)) := PowerSeries.isUnit_pentagonalSeries (ZMod 32)
  have hu2 : IsUnit (pser (ZMod 32) 2) := isUnit_pser 2
  have hu3 : IsUnit (pser (ZMod 32) 3) := isUnit_pser 3
  have hu4 : IsUnit (pser (ZMod 32) 4) := isUnit_pser 4
  have hu6 : IsUnit (pser (ZMod 32) 6) := isUnit_pser 6
  have hu8 : IsUnit (pser (ZMod 32) 8) := isUnit_pser 8
  have hu12 : IsUnit (pser (ZMod 32) 12) := isUnit_pser 12
  have hu24 : IsUnit (pser (ZMod 32) 24) := isUnit_pser 24
  have hmod4 :
      PowerSeries.map (ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4))
          (pser (ZMod 32) 2 ^ 2 * pser (ZMod 32) 6 ^ 4 *
            Ring.inverse (pentagonalSeries (ZMod 32) ^ 2 * pser (ZMod 32) 3 ^ 2)) =
        PowerSeries.map (ZMod.castHom (by decide : 4 ∣ 32) (ZMod 4))
          (pser (ZMod 32) 2 ^ 2 * pser (ZMod 32) 6 ^ 2 *
            (pser (ZMod 32) 3 ^ 2 * Ring.inverse (pentagonalSeries (ZMod 32) ^ 2))) := by
    have huL : IsUnit (pentagonalSeries (ZMod 32) ^ 2 * pser (ZMod 32) 3 ^ 2) :=
      (hu1.pow 2).mul (hu3.pow 2)
    have huR : IsUnit (pentagonalSeries (ZMod 32) ^ 2) := hu1.pow 2
    rw [map_mul, map_mul, map_pow, map_pow, map_ringInverse_of_isUnit _ huL, map_mul, map_pow,
      map_pow, map_mul, map_mul, map_pow, map_pow, map_mul, map_pow,
      map_ringInverse_of_isUnit _ huR, map_pow, map_pentagonalSeries_hom, map_pser, map_pser,
      map_pser]
    have h4L : IsUnit (pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 3 ^ 2) :=
      ((PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 2).mul ((isUnit_pser 3).pow 2)
    have h4R : IsUnit (pentagonalSeries (ZMod 4) ^ 2) :=
      (PowerSeries.isUnit_pentagonalSeries (ZMod 4)).pow 2
    rw [show pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 6 ^ 2 *
        (pser (ZMod 4) 3 ^ 2 * Ring.inverse (pentagonalSeries (ZMod 4) ^ 2)) =
      (pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 6 ^ 2 * pser (ZMod 4) 3 ^ 2) *
        Ring.inverse (pentagonalSeries (ZMod 4) ^ 2) by ring]
    refine frac_eq_frac h4L h4R ?_
    have h3 := pser_pow_four_zmod4 3
    calc pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 6 ^ 4 * pentagonalSeries (ZMod 4) ^ 2
        = pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 6 ^ 2 * pser (ZMod 4) 3 ^ 4 *
            pentagonalSeries (ZMod 4) ^ 2 := by rw [h3]; ring
      _ = _ := by ring
  have h8 := natCast_mul_eq_of_map_zmod (by decide : 4 ∣ 32) hmod4
  rw [show (32 / 4 : ℕ) = 8 by decide, Nat.cast_ofNat] at h8
  rw [h8] at h41
  let A0 := pser (ZMod 32) 2 ^ 4 * pser (ZMod 32) 3 * pser (ZMod 32) 6 ^ 2 *
    Ring.inverse (pentagonalSeries (ZMod 32) ^ 5 * pser (ZMod 32) 4 * pser (ZMod 32) 12)
  let A1 := pser (ZMod 32) 2 * pser (ZMod 32) 3 ^ 2 * pser (ZMod 32) 4 * pser (ZMod 32) 12 *
    Ring.inverse (pentagonalSeries (ZMod 32) ^ 4 * pser (ZMod 32) 6)
  have hA0 : expand 2 (NeZero.ne 2) A0 =
      pser (ZMod 32) 4 ^ 4 * pser (ZMod 32) 6 * pser (ZMod 32) 12 ^ 2 *
        Ring.inverse (pser (ZMod 32) 2 ^ 5 * pser (ZMod 32) 8 * pser (ZMod 32) 24) := by
    dsimp only [A0]
    rw [map_mul, map_mul, map_mul, map_pow, map_pow,
      map_ringInverse_of_isUnit _ (((hu1.pow 5).mul hu4).mul hu12), map_mul, map_mul, map_pow,
      expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3, expand_pser 2 6,
      expand_pser 2 4, expand_pser 2 12]
  have hA1 : expand 2 (NeZero.ne 2) A1 =
      pser (ZMod 32) 4 * pser (ZMod 32) 6 ^ 2 * pser (ZMod 32) 8 * pser (ZMod 32) 24 *
        Ring.inverse (pser (ZMod 32) 2 ^ 4 * pser (ZMod 32) 12) := by
    dsimp only [A1]
    rw [map_mul, map_mul, map_mul, map_mul, map_pow,
      map_ringInverse_of_isUnit _ ((hu1.pow 4).mul hu6), map_mul, map_pow,
      expand_pentagonal_eq_pser 2, expand_pser 2 2, expand_pser 2 3, expand_pser 2 4,
      expand_pser 2 12, expand_pser 2 6]
  have hsplit : dissect 6 5 (schurOverpartitionSeries 9 (ZMod 32)) =
      expand 2 (NeZero.ne 2) (8 * (pentagonalSeries (ZMod 32) ^ 2 * pser (ZMod 32) 3 ^ 2) * A0) +
        X * expand 2 (NeZero.ne 2)
          (16 * (pentagonalSeries (ZMod 32) ^ 2 * pser (ZMod 32) 3 ^ 2 * A1)) := by
    have hf32' : pser (ZMod 32) 3 ^ 2 * Ring.inverse (pentagonalSeries (ZMod 32) ^ 2) =
        expand 2 (NeZero.ne 2) A0 + 2 * (X * expand 2 (NeZero.ne 2) A1) := by
      rw [hf32, hA0, hA1]; ring
    rw [h41, hf32']
    have hE26 : pser (ZMod 32) 2 ^ 2 * pser (ZMod 32) 6 ^ 2 =
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 32) ^ 2 * pser (ZMod 32) 3 ^ 2) := by
      rw [map_mul, map_pow, map_pow, expand_pentagonal_eq_pser 2, expand_pser 2 3]
    rw [hE26]; simp only [map_mul, map_ofNat]; ring
  have h12_11 : dissect 12 11 (schurOverpartitionSeries 9 (ZMod 32)) =
      16 * (pser (ZMod 32) 2 * pser (ZMod 32) 3 ^ 4 * pser (ZMod 32) 4 * pser (ZMod 32) 12 *
        Ring.inverse (pentagonalSeries (ZMod 32) ^ 2 * pser (ZMod 32) 6)) := by
    rw [show dissect 12 11 (schurOverpartitionSeries 9 (ZMod 32)) =
        dissect 2 1 (dissect 6 5 (schurOverpartitionSeries 9 (ZMod 32))) from
      (dissect_dissect 2 6 1 5 _).symm, PowerSeries.dissect_two_one_of_eq hsplit]
    refine congrArg (16 * ·) ?_
    dsimp only [A1]
    rw [← mul_assoc]
    refine frac_eq_frac ((hu1.pow 4).mul hu6) ((hu1.pow 2).mul hu6) ?_
    ring
  have hmod2 :
      PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 32) (ZMod 2))
          (pser (ZMod 32) 2 * pser (ZMod 32) 3 ^ 4 * pser (ZMod 32) 4 * pser (ZMod 32) 12 *
            Ring.inverse (pentagonalSeries (ZMod 32) ^ 2 * pser (ZMod 32) 6)) =
        PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 32) (ZMod 2))
          (pser (ZMod 32) 4 * pser (ZMod 32) 6 ^ 3) := by
    have huL : IsUnit (pentagonalSeries (ZMod 32) ^ 2 * pser (ZMod 32) 6) :=
      (hu1.pow 2).mul hu6
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_ringInverse_of_isUnit _ huL, map_mul,
      map_pow, map_mul, map_pow, map_pentagonalSeries_hom, map_pser, map_pser, map_pser, map_pser,
      map_pser]
    refine frac_eq_of_eq_mul
      (((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).pow 2).mul (isUnit_pser 6)) ?_
    have h1 : pentagonalSeries (ZMod 2) ^ 2 = pser (ZMod 2) 2 := by
      simpa [pser_def, PowerSeries.expand_one] using pser_sq_zmod2 1
    have h2 := pser_sq_zmod2 2
    have h3 := pser_sq_zmod2 3
    have h6 := pser_sq_zmod2 6
    calc pser (ZMod 2) 2 * pser (ZMod 2) 3 ^ 4 * pser (ZMod 2) 4 * pser (ZMod 2) 12
        = pser (ZMod 2) 2 * (pser (ZMod 2) 3 ^ 2) ^ 2 * pser (ZMod 2) 2 ^ 2 *
            pser (ZMod 2) 6 ^ 2 := by rw [← h2, ← h6]; ring
      _ = pser (ZMod 2) 2 ^ 2 * pser (ZMod 2) 6 ^ 3 *
            (pser (ZMod 2) 2 * pser (ZMod 2) 6) := by rw [h3]; ring
      _ = pser (ZMod 2) 4 * pser (ZMod 2) 6 ^ 3 *
            (pentagonalSeries (ZMod 2) ^ 2 * pser (ZMod 2) 6) := by rw [← h2, h1]
  have h16 := natCast_mul_eq_of_map_zmod (by decide : 2 ∣ 32) hmod2
  rw [show (32 / 2 : ℕ) = 16 by decide, Nat.cast_ofNat] at h16
  exact h12_11.trans h16

/-- Congruence Eq. (3.9): `\overline{S_9}(12n + 7) ≡ 0 [MOD 8]` for all `n : ℕ`. -/
theorem schurOverpartitionCount_nine_twelve_add_seven_modEq (n : ℕ) :
    schurOverpartitionCount 9 (12 * n + 7) ≡ 0 [MOD 8] := by
  have h := congrArg (dissect 2 1) dissect_six_one_schurOverpartitionSeries_nine_zmod8
  rw [dissect_dissect, show (2 : (ZMod 8)⟦X⟧) *
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 =
      expand 2 (NeZero.ne 2) (2 * pentagonalSeries (ZMod 8) ^ 2) by
        rw [map_mul, map_ofNat, map_pow],
    PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 2) (by decide) (by decide)] at h
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, map_zero,
    ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr (by simpa [mul_assoc, mul_add] using hc)

/-- Congruence Eq. (3.10):
`\overline{S_9}(6n + 3) ≡ (-1)^α \overline{S_9}(3^α (6n + 3)) [ZMOD 16]` for all `n α : ℕ`. -/
theorem schurOverpartitionCount_nine_six_add_three_modEq (n α : ℕ) :
    (schurOverpartitionCount 9 (6 * n + 3) : ℤ) ≡
      (-1 : ℤ) ^ α * (schurOverpartitionCount 9 (3 ^ α * (6 * n + 3)) : ℤ) [ZMOD 16] := by
  refine (ZMod.intCast_eq_intCast_iff _ _ 16).mp ?_
  have hstep : ∀ m : ℕ, (schurOverpartitionCount 9 (6 * m + 3) : ZMod 16) =
      -(schurOverpartitionCount 9 (18 * m + 9) : ZMod 16) := by
    intro m
    have heq : dissect 18 9 (schurOverpartitionSeries 9 (ZMod 16)) =
        -dissect 6 3 (schurOverpartitionSeries 9 (ZMod 16)) := by
      rw [dissect_eighteen_nine_schurOverpartitionSeries_nine_zmod16,
        dissect_six_three_schurOverpartitionSeries_nine_zmod16]
      ring
    have hc := congrArg (PowerSeries.coeff m) heq
    rw [PowerSeries.coeff_dissect, map_neg, PowerSeries.coeff_dissect,
      coeff_schurOverpartitionSeries, coeff_schurOverpartitionSeries] at hc
    exact neg_eq_iff_eq_neg.mp hc.symm
  induction α generalizing n with
  | zero => simp
  | succ α ih =>
    have hn : 3 ^ (α + 1) * (6 * n + 3) = 3 ^ α * (6 * (3 * n + 1) + 3) := by ring
    have ih' := ih (3 * n + 1)
    have hs := hstep n
    have h18 : 18 * n + 9 = 6 * (3 * n + 1) + 3 := by ring
    push_cast at ih' ⊢
    rw [hn, hs, h18, ih', pow_succ']
    ring

/-- Congruence Eq. (3.11):
`\overline{S_9}(6n + 5) ≡ \overline{S_9}(3^α (6n + 5)) [MOD 16]` for all `n α : ℕ`. -/
theorem schurOverpartitionCount_nine_six_add_five_modEq (n α : ℕ) :
    schurOverpartitionCount 9 (6 * n + 5) ≡
      schurOverpartitionCount 9 (3 ^ α * (6 * n + 5)) [MOD 16] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  rcases α with _ | β
  · simp
  · have h8 : ∃ c : ZMod 16, (schurOverpartitionCount 9 (6 * n + 5) : ZMod 16) = 8 * c := by
      have hc := congrArg (PowerSeries.coeff n)
        dissect_six_five_schurOverpartitionSeries_nine_zmod16
      rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries,
        show (8 : (ZMod 16)⟦X⟧) = C 8 from rfl, PowerSeries.coeff_C_mul] at hc
      exact ⟨_, hc⟩
    have h1 : (schurOverpartitionCount 9 (6 * n + 5) : ZMod 16) =
        (schurOverpartitionCount 9 (18 * n + 15) : ZMod 16) := by
      have heq : dissect 6 5 (schurOverpartitionSeries 9 (ZMod 16)) =
          dissect 18 15 (schurOverpartitionSeries 9 (ZMod 16)) :=
        dissect_six_five_schurOverpartitionSeries_nine_zmod16.trans
          dissect_eighteen_fifteen_schurOverpartitionSeries_nine_zmod16.symm
      have hc := congrArg (PowerSeries.coeff n) heq
      simpa only [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries] using hc
    have h914 := (ZMod.intCast_eq_intCast_iff _ _ 16).mpr
      (schurOverpartitionCount_nine_six_add_three_modEq (3 * n + 2) β)
    have hpow : 3 ^ (β + 1) * (6 * n + 5) = 3 ^ β * (6 * (3 * n + 2) + 3) := by ring
    have h18 : 18 * n + 15 = 6 * (3 * n + 2) + 3 := by ring
    push_cast at h914
    have hmul := congrArg (fun z : ZMod 16 ↦ (-1 : ZMod 16) ^ β * z) h914
    rw [← mul_assoc, ← mul_pow, show (-1 : ZMod 16) * (-1) = 1 by ring, one_pow, one_mul] at hmul
    obtain ⟨c, hc⟩ := h8
    have hneg8 : ∀ k : ℕ, (-1 : ZMod 16) ^ k * 8 = 8 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_assoc, ih]; decide
    rw [hpow, ← hmul, ← h18, ← h1, hc, ← mul_assoc, hneg8]

/-- Congruence Eq. (3.12): `\overline{S_9}(24n + 23) ≡ 0 [MOD 32]` for all `n : ℕ`. -/
theorem schurOverpartitionCount_nine_twentyFour_add_twentyThree_modEq (n : ℕ) :
    schurOverpartitionCount 9 (24 * n + 23) ≡ 0 [MOD 32] := by
  have h := congrArg (dissect 2 1) dissect_twelve_eleven_schurOverpartitionSeries_nine_zmod32
  rw [dissect_dissect, show (16 : (ZMod 32)⟦X⟧) *
      (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 32)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 32)) ^ 3) =
      expand 2 (NeZero.ne 2) (16 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 32)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 32)) ^ 3)) by
      simp only [map_mul, map_ofNat, map_pow, expand_expand_eq'],
    PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 2) (by decide) (by decide)] at h
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, map_zero,
    ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr (by simpa [mul_assoc, mul_add] using hc)

end ZModCongruencesNine

end Papers.arxiv_2508_16346
