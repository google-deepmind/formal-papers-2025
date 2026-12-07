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
# Congruences Modulo $4, 8, 9, 12, 16, 24$ for $\overline{S_3}(n)$ and Theorem Eq. (4.76)

Formalization of Section 4 of K. C. Ajeyakashi, H. S. Sumanth Bharadwaj, and S. Chandankumar,
*Extending Recent Congruence Results on $t$-Schur Overpartitions* (`arXiv:2508.16346v1`), under
standard Lean axioms. All declarations live in `namespace Papers.arxiv_2508_16346`.

## Main declarations

- Exact $4$- and $12$-dissections: `dissect_four_zero_schurOverpartitionSeries_three` (repaired
  Eq. (4.41)), `s35n_literal_false`, `dissect_four_two_schurOverpartitionSeries_three`,
  `dissect_twelve_{two,six,ten}_schurOverpartitionSeries_three` (Eq. (4.42)–Eq. (4.51)).
- Mod-$4$ results: `schurOverpartitionCount_three_two_pow_two_mul_modEq` (Eq. (4.26)),
  `schurOverpartitionCount_three_three_pow_odd_modEq` (Eq. (4.27)),
  `schurOverpartitionCount_three_thirtyTwo_add_twenty_modEq` (Eq. (4.28)),
  `schurOverpartitionCount_three_ninetySix_add_sixteen_mul_add_twelve_modEq` (repaired
  Eq. (4.29)), `res23_literal_false`,
  `schurOverpartitionCount_three_twentyFour_add_six_mul_add_one_modEq` (Eq. (4.73)),
  plus all intermediate `ZMod 4` dissections.
- Mod-$8, 9, 12, 16, 24$ dissections and congruences:
  `dissect_twentyFour_six_schurOverpartitionSeries_three_zmod8` (repaired Eq. (4.54)),
  `s37n2_middle_literal_false`, `schurOverpartitionCount_three_fortyEight_add_fortySix_modEq`
  (Eq. (4.35)), `schurOverpartitionCount_three_three_pow_twelve_add_six_mod12`
  (Eq. (4.31)), `schurOverpartitionCount_three_fortyEight_add_{thirty,fortyTwo}_mod12`,
  `schurOverpartitionCount_three_oneFortyFour_add_mod12` (Eq. (4.32)),
  `schurOverpartitionCount_three_twentyFour_add_twentyTwo_mod24` (Eq. (4.36)),
  `dissect_fortyEight_ten_schurOverpartitionSeries_three_zmod24` (Eq. (4.67)),
  `schurOverpartitionCount_three_three_pow_twelve_add_six_mod9` (Eq. (4.30)).
- Tuple identity: `schurOverpartitionTupleCount_three_two_two_mul_add_one` (Eq. (4.76)).

## Source correspondence

- `t-_Schur_Overpartions.tex`: Section 4, lines 745–958.

## Formalization Notes

- Discrepancies witnessed and repaired: Eq. (4.41) (`s35n_literal_false`, $q^2 f_8^2$ vs $q f_8^4$),
  Eq. (4.29) (`res23_literal_false`, $96n+16j+12$ vs $96n+12j+12$ at $n=1,j=3$), and
  Eq. (4.54) (`s37n2_middle_literal_false`, repeated middle expression mod $8$).
-/

public section

open QAnalogue
open PowerSeries (X C expand dissect pentagonalSeries ramanujanPsi)
open scoped Finset PowerSeries

namespace Papers.arxiv_2508_16346

/-! ### Private Algebraic and Modular Helpers -/

private noncomputable def pser (R : Type*) [CommRing R] (k : ℕ) [NeZero k] : R⟦X⟧ :=
  expand k (NeZero.ne k) (pentagonalSeries R)

private lemma pser_def (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    pser R k = expand k (NeZero.ne k) (pentagonalSeries R) := rfl

private lemma isUnit_E1 {R : Type*} [CommRing R] : IsUnit (pentagonalSeries R) :=
  PowerSeries.isUnit_pentagonalSeries R

private lemma isUnit_pser {R : Type*} [CommRing R] (k : ℕ) [NeZero k] : IsUnit (pser R k) := by
  rw [pser_def]; exact isUnit_expand_E k

private lemma expand_E1 {R : Type*} [CommRing R] (a : ℕ) [NeZero a] :
    expand a (NeZero.ne a) (pentagonalSeries R) = pser R a := rfl

private lemma expand_pser {R : Type*} [CommRing R] (a b : ℕ) [NeZero a] [NeZero b] :
    expand a (NeZero.ne a) (pser R b) = pser R (a * b) := by
  rw [pser_def, pser_def, expand_expand_eq']

private lemma expand_ringInverse {R : Type*} [CommRing R] (k : ℕ) [NeZero k] {u : R⟦X⟧}
    (hu : IsUnit u) :
    expand k (NeZero.ne k) (Ring.inverse u) = Ring.inverse (expand k (NeZero.ne k) u) :=
  map_ringInverse_of_isUnit (expand k (NeZero.ne k)) hu

private lemma map_ringInverse_ps {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {u : R⟦X⟧}
    (hu : IsUnit u) :
    PowerSeries.map φ (Ring.inverse u) = Ring.inverse (PowerSeries.map φ u) :=
  map_ringInverse_of_isUnit (PowerSeries.map φ) hu

private lemma map_pser {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ)
    [NeZero k] : PowerSeries.map φ (pser R k) = pser S k := by
  rw [pser_def, pser_def, PowerSeries.map_expand, map_pentagonalSeries_hom]

private lemma map_ramanujanPsi_hom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (ramanujanPsi R) = ramanujanPsi S := by
  rw [ramanujanPsi_eq_euler_ringInverse, ramanujanPsi_eq_euler_ringInverse, map_mul, map_pow,
    PowerSeries.map_expand, map_pentagonalSeries_hom, map_ringInverse_ps φ isUnit_E1,
    map_pentagonalSeries_hom]

private lemma constantCoeff_pser {R : Type*} [CommRing R] (k : ℕ) [NeZero k] :
    PowerSeries.constantCoeff (pser R k) = 1 := by
  rw [pser_def, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]

private lemma cc_inv_of_cc_one {R : Type*} [CommRing R] {u : R⟦X⟧} (hu : IsUnit u)
    (hcu : PowerSeries.constantCoeff u = 1) : PowerSeries.constantCoeff (Ring.inverse u) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one, hcu, one_mul] at h; exact h

private lemma frac_eq_frac {R : Type*} [CommRing R] {A B C D : R⟦X⟧}
    (huB : IsUnit B) (huD : IsUnit D) (h : A * D = C * B) :
    A * Ring.inverse B = C * Ring.inverse D := by
  refine (huB.mul huD).mul_right_cancel ?_
  calc A * Ring.inverse B * (B * D) = A * D * (Ring.inverse B * B) := by ring
    _ = C * (Ring.inverse D * D) * B := by
        rw [h, Ring.inverse_mul_cancel _ huB, Ring.inverse_mul_cancel _ huD]; ring
    _ = C * Ring.inverse D * (B * D) := by ring

private lemma div_mul_div_eq_div {R : Type*} [CommRing R] {A B C D E F : R⟦X⟧}
    (huB : IsUnit B) (huD : IsUnit D) (huF : IsUnit F) (h : A * C * F = E * B * D) :
    (A * Ring.inverse B) * (C * Ring.inverse D) = E * Ring.inverse F := by
  refine ((huB.mul huD).mul huF).mul_right_cancel ?_
  calc (A * Ring.inverse B) * (C * Ring.inverse D) * (B * D * F)
      = (A * C * F) * (Ring.inverse B * B) * (Ring.inverse D * D) := by ring
    _ = E * (Ring.inverse F * F) * (B * D) := by
        rw [h, Ring.inverse_mul_cancel _ huB, Ring.inverse_mul_cancel _ huD,
          Ring.inverse_mul_cancel _ huF]; ring
    _ = E * Ring.inverse F * (B * D * F) := by ring

private lemma frac_eq_of_eq_mul {R : Type*} [CommRing R] {A B C : R⟦X⟧}
    (huB : IsUnit B) (h : A = C * B) : A * Ring.inverse B = C := by
  rw [h, mul_assoc, Ring.mul_inverse_cancel _ huB, mul_one]

private lemma mul_frac_eq_mul_frac {R : Type*} [CommRing R] {p q r s b d : R⟦X⟧}
    (hb : IsUnit b) (hd : IsUnit d) (h : p * q * d = r * s * b) :
    p * (q * Ring.inverse b) = r * (s * Ring.inverse d) := by
  rw [← mul_assoc, ← mul_assoc]; exact frac_eq_frac hb hd h

private lemma mul_mul_frac_eq {R : Type*} [CommRing R] {p a q x r s b d : R⟦X⟧}
    (hb : IsUnit b) (hd : IsUnit d) (h : p * a * q * d = x * r * s * b) :
    p * (a * (q * Ring.inverse b)) = x * (r * (s * Ring.inverse d)) := by
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]; exact frac_eq_frac hb hd h

private lemma frac_mul_scalar_frac {R : Type*} [CommRing R] {a b s c d t e f : R⟦X⟧}
    (hb : IsUnit b) (hd : IsUnit d) (hf : IsUnit f) (h : a * s * c * f = t * e * b * d) :
    (a * Ring.inverse b) * (s * (c * Ring.inverse d)) = t * (e * Ring.inverse f) := by
  rw [show (a * Ring.inverse b) * (s * (c * Ring.inverse d)) =
      ((a * s) * Ring.inverse b) * (c * Ring.inverse d) by ring,
    show t * (e * Ring.inverse f) = (t * e) * Ring.inverse f by ring]
  exact div_mul_div_eq_div hb hd hf h

private lemma frac_mul_scalar_frac_X {R : Type*} [CommRing R] {a b s c d x t e f : R⟦X⟧}
    (hb : IsUnit b) (hd : IsUnit d) (hf : IsUnit f) (h : a * s * c * f = x * t * e * b * d) :
    (a * Ring.inverse b) * (s * (c * Ring.inverse d)) = x * (t * (e * Ring.inverse f)) := by
  rw [show (a * Ring.inverse b) * (s * (c * Ring.inverse d)) =
      ((a * s) * Ring.inverse b) * (c * Ring.inverse d) by ring,
    show x * (t * (e * Ring.inverse f)) = (x * t * e) * Ring.inverse f by ring]
  exact div_mul_div_eq_div hb hd hf h

private lemma mul_eq_of_map_zmod {d m : ℕ} [NeZero m] (hd : d ∣ m) (k : ℕ)
    (hk : m ∣ d * k) {f g : (ZMod m)⟦X⟧}
    (h : PowerSeries.map (ZMod.castHom hd (ZMod d)) f =
      PowerSeries.map (ZMod.castHom hd (ZMod d)) g) :
    (k : (ZMod m)⟦X⟧) * f = (k : (ZMod m)⟦X⟧) * g := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ← sub_eq_zero, ← map_sub] at hn
  have hdv : (d : ℤ) ∣ ((f.coeff n).val : ℤ) - (g.coeff n).val := by
    have hz : (ZMod.castHom hd (ZMod d)) (((((f.coeff n).val : ℤ) - (g.coeff n).val) : ℤ) :
        ZMod m) = 0 := by simpa [ZMod.natCast_zmod_val] using hn
    rw [map_intCast] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hz
  obtain ⟨t, ht⟩ := hdv; obtain ⟨q, hq⟩ := hk
  have hmul : ((k : ℤ) * ((f.coeff n).val - (g.coeff n).val)) = (m : ℤ) * (q * t) := by
    rw [ht, show (k : ℤ) * ((d : ℤ) * t) = ((d * k : ℕ) : ℤ) * t by push_cast; ring, hq]
    push_cast; ring
  have hcast := congrArg (Int.cast : ℤ → ZMod m) hmul
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, ZMod.natCast_zmod_val,
    ZMod.natCast_self, zero_mul, mul_sub, sub_eq_zero] at hcast
  rw [← map_natCast C, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]; exact hcast

private lemma pser_sq_zmod2 (k : ℕ) [NeZero k] : pser (ZMod 2) k ^ 2 = pser (ZMod 2) (2 * k) := by
  rw [pser_def, pser_def]
  simpa using PowerSeries.expand_pentagonalSeries_pow_prime_pow_zmod
    Nat.prime_two (le_refl 1) (NeZero.ne k) 1

private lemma E1_sq_zmod2 : pentagonalSeries (ZMod 2) ^ 2 = pser (ZMod 2) 2 := by
  simpa [pser_def, PowerSeries.expand_one] using pser_sq_zmod2 1

private lemma pser_pow4_zmod4 (k : ℕ) [NeZero k] :
    pser (ZMod 4) k ^ 4 = pser (ZMod 4) (2 * k) ^ 2 := by
  rw [pser_def, pser_def]
  simpa using PowerSeries.expand_pentagonalSeries_pow_prime_pow_zmod
    Nat.prime_two (by decide : 1 ≤ 2) (NeZero.ne k) 1

private lemma E1_pow4_zmod4 : pentagonalSeries (ZMod 4) ^ 4 = pser (ZMod 4) 2 ^ 2 := by
  simpa [pser_def, PowerSeries.expand_one] using pser_pow4_zmod4 1

private lemma pser_cube_zmod3 (k : ℕ) [NeZero k] : pser (ZMod 3) k ^ 3 = pser (ZMod 3) (3 * k) := by
  rw [pser_def, pser_def]
  simpa using PowerSeries.expand_pentagonalSeries_pow_prime_pow_zmod
    Nat.prime_three (le_refl 1) (NeZero.ne k) 1

private lemma E1_cube_zmod3 : pentagonalSeries (ZMod 3) ^ 3 = pser (ZMod 3) 3 := by
  simpa [pser_def, PowerSeries.expand_one] using pser_cube_zmod3 1

private lemma modEq_zero_of_dissect_eq_zero {t m a b : ℕ}
    (h : dissect a b (schurOverpartitionSeries t (ZMod m)) = 0) (n : ℕ) :
    schurOverpartitionCount t (a * n + b) ≡ 0 [MOD m] := by
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, map_zero,
    ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

private lemma modEq_zero_of_dissect_eq_expand {t m a b k r : ℕ}
    (hk : k ≠ 0) (hr0 : 0 < r) (hrk : r < k) {g : (ZMod m)⟦X⟧}
    (h : dissect a b (schurOverpartitionSeries t (ZMod m)) = expand k hk g) (n : ℕ) :
    schurOverpartitionCount t (a * k * n + (a * r + b)) ≡ 0 [MOD m] := by
  refine modEq_zero_of_dissect_eq_zero ?_ n
  rw [← dissect_dissect, h, PowerSeries.dissect_expand_of_pos_of_lt hk hr0 hrk]

private lemma modEq_pow_mul_of_dissect_eq {t m p a b c : ℕ} (hc : p * b = a * c + b)
    (h : dissect (p * a) (p * b) (schurOverpartitionSeries t (ZMod m)) =
      dissect a b (schurOverpartitionSeries t (ZMod m))) (n α : ℕ) :
    schurOverpartitionCount t (p ^ α * (a * n + b)) ≡
      schurOverpartitionCount t (a * n + b) [MOD m] := by
  have hstep : ∀ k : ℕ, schurOverpartitionCount t (p * a * k + p * b) ≡
      schurOverpartitionCount t (a * k + b) [MOD m] := fun k ↦ by
    have hk := congrArg (PowerSeries.coeff k) h
    rw [PowerSeries.coeff_dissect, PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries,
      coeff_schurOverpartitionSeries, ZMod.natCast_eq_natCast_iff] at hk
    exact hk
  induction α generalizing n with
  | zero => rw [pow_zero, one_mul]
  | succ α ih =>
    have hmul : p * (a * n + b) = a * (p * n + c) + b := by rw [mul_add, hc]; ring
    rw [pow_succ, mul_assoc, hmul]
    exact (ih (p * n + c)).trans (by rw [← hmul, mul_add, ← mul_assoc]; exact hstep n)

private lemma coeff_one_mul {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]

private lemma coeff_one_pow_of_cc_one {R : Type*} [CommRing R] {f : R⟦X⟧}
    (h0 : f.coeff 0 = 1) (n : ℕ) : (f ^ n).coeff 1 = n * f.coeff 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk0 : (f ^ k).coeff 0 = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, h0, one_pow]
    rw [pow_succ, coeff_one_mul, hk0, h0, ih]; push_cast; ring

/-! ### Exact $4$- and $12$-Dissections of $\overline{S_3}$ (Eq. (4.41)–Eq. (4.51)) -/

section ExactDissectionsS3

private lemma dissect_two_zero_s3_two_form (R : Type*) [CommRing R] :
    dissect 2 0 (schurOverpartitionSeries 3 R) =
      expand 2 (NeZero.ne 2) (pser R 4 ^ 5 * pser R 12 ^ 5 *
          Ring.inverse (pentagonalSeries R ^ 2 * pser R 3 ^ 2 * pser R 2 * pser R 6 *
            pser R 8 ^ 2 * pser R 24 ^ 2) +
        4 * (X ^ 2 * pser R 2 * pser R 6 * pser R 8 ^ 2 * pser R 24 ^ 2 *
          Ring.inverse (pentagonalSeries R ^ 2 * pser R 3 ^ 2 * pser R 4 * pser R 12))) +
      X * expand 2 (NeZero.ne 2) (2 * (pser R 2 ^ 3 * pser R 6 ^ 3 *
          Ring.inverse (pentagonalSeries R ^ 3 * pser R 3 ^ 3))) := by
  have h20 := dissect_two_zero_schurOverpartitionSeries_three R
  have h12 := ringInverse_sq_mul_expand_three_sq_dissect_two R
  simp only [← pser_def] at h20 h12
  have huA0 := (((((isUnit_E1 (R := R) |>.pow 2).mul ((isUnit_pser 3).pow 2)).mul
    (isUnit_pser 2)).mul (isUnit_pser 6)).mul ((isUnit_pser 8).pow 2)).mul ((isUnit_pser 24).pow 2)
  have huA2 := (((isUnit_E1 (R := R) |>.pow 2).mul ((isUnit_pser 3).pow 2)).mul
    (isUnit_pser 4)).mul (isUnit_pser 12)
  have huB1 := (isUnit_E1 (R := R) |>.pow 3).mul ((isUnit_pser 3).pow 3)
  have hu412 := (isUnit_pser (R := R) 4).mul (isUnit_pser 12)
  have hfac : dissect 2 0 (schurOverpartitionSeries 3 R) =
      (pser R 2 ^ 3 * pser R 6 ^ 3 * Ring.inverse (pser R 4 * pser R 12)) *
        (1 * Ring.inverse (pentagonalSeries R ^ 2 * pser R 3 ^ 2)) := by
    rw [h20]; symm
    exact div_mul_div_eq_div hu412 ((isUnit_E1.pow 2).mul ((isUnit_pser 3).pow 2)) huA2 (by ring)
  rw [hfac, one_mul, h12, mul_add, mul_add, map_add, add_right_comm]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp only [map_mul, map_pow, expand_ringInverse 2 huA0, expand_E1 2, expand_pser 2 2,
      expand_pser 2 3, expand_pser 2 4, expand_pser 2 6, expand_pser 2 8, expand_pser 2 12,
      expand_pser 2 24, Nat.reduceMul]
    exact div_mul_div_eq_div hu412
      (((((isUnit_pser 2).pow 5).mul ((isUnit_pser 6).pow 5)).mul ((isUnit_pser 16).pow 2)).mul
        ((isUnit_pser 48).pow 2))
      (((((((isUnit_pser 2).pow 2).mul ((isUnit_pser 6).pow 2)).mul (isUnit_pser 4)).mul
        (isUnit_pser 12)).mul ((isUnit_pser 16).pow 2)).mul ((isUnit_pser 48).pow 2)) (by ring)
  · simp only [map_mul, map_ofNat, map_pow, PowerSeries.expand_X, expand_ringInverse 2 huA2,
      expand_E1 2, expand_pser 2 2, expand_pser 2 3, expand_pser 2 4, expand_pser 2 6,
      expand_pser 2 8, expand_pser 2 12, expand_pser 2 24, Nat.reduceMul]
    exact frac_mul_scalar_frac hu412
      (((((isUnit_pser 2).pow 5).mul ((isUnit_pser 6).pow 5)).mul (isUnit_pser 8)).mul
        (isUnit_pser 24))
      (((((isUnit_pser 2).pow 2).mul ((isUnit_pser 6).pow 2)).mul (isUnit_pser 8)).mul
        (isUnit_pser 24)) (by ring)
  · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 huB1, expand_E1 2,
      expand_pser 2 2, expand_pser 2 3, expand_pser 2 6, Nat.reduceMul]
    exact frac_mul_scalar_frac_X hu412 (((isUnit_pser 2).pow 6).mul ((isUnit_pser 6).pow 6))
      (((isUnit_pser 2).pow 3).mul ((isUnit_pser 6).pow 3)) (by ring)

/-- Repaired `(4, 0)`-dissection Eq. (4.41) of `\overline{S_3}` (with `X^2` and `f_8^2` in
the second term instead of `X` and `f_8^4`). -/
theorem dissect_four_zero_schurOverpartitionSeries_three (R : Type*) [CommRing R] :
    dissect 4 0 (schurOverpartitionSeries 3 R) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 5 *
          Ring.inverse (pentagonalSeries R ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
            expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2) +
        4 * (X ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
          Ring.inverse (pentagonalSeries R ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R))) := by
  change dissect (2 * 2) (2 * 0 + 0) _ = _; rw [← dissect_dissect]
  simpa only [← pser_def] using
    PowerSeries.dissect_two_zero_of_eq (dissect_two_zero_s3_two_form R)

/-- Counterexample showing literal Eq. (4.41) fails at `n = 1` (difference `4`). -/
theorem s35n_literal_false :
    ∃ n : ℕ,
      (dissect 4 0 (schurOverpartitionSeries 3 ℤ)).coeff n ≠
        (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 5 *
            expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 5 *
            Ring.inverse (pentagonalSeries ℤ ^ 2 *
              expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 2 *
              expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
              expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
              expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) ^ 2 *
              expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) ^ 2) +
          4 * (X * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
            expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
            expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) ^ 4 *
            expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) ^ 2 *
            Ring.inverse (pentagonalSeries ℤ ^ 2 *
              expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 2 *
              expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) *
              expand 12 (NeZero.ne 12) (pentagonalSeries ℤ)))).coeff n := by
  refine ⟨1, ?_⟩
  rw [dissect_four_zero_schurOverpartitionSeries_three]; simp only [← pser_def]; intro h
  set A := pser ℤ 4 ^ 5 * pser ℤ 12 ^ 5 *
    Ring.inverse (pentagonalSeries ℤ ^ 2 * pser ℤ 3 ^ 2 * pser ℤ 2 * pser ℤ 6 *
      pser ℤ 8 ^ 2 * pser ℤ 24 ^ 2)
  set D := pentagonalSeries ℤ ^ 2 * pser ℤ 3 ^ 2 * pser ℤ 4 * pser ℤ 12
  have hsub : (4 * (X * (pser ℤ 2 * pser ℤ 6 * pser ℤ 8 ^ 2 * pser ℤ 24 ^ 2 *
      (pser ℤ 8 ^ 2 - X) * Ring.inverse D))).coeff 1 = 0 := by
    rw [show 4 * (X * (pser ℤ 2 * pser ℤ 6 * pser ℤ 8 ^ 2 * pser ℤ 24 ^ 2 *
          (pser ℤ 8 ^ 2 - X) * Ring.inverse D)) =
        (A + 4 * (X * pser ℤ 2 * pser ℤ 6 * pser ℤ 8 ^ 4 * pser ℤ 24 ^ 2 * Ring.inverse D)) -
        (A + 4 * (X ^ 2 * pser ℤ 2 * pser ℤ 6 * pser ℤ 8 ^ 2 * pser ℤ 24 ^ 2 * Ring.inverse D))
          by ring, map_sub, ← h, sub_self]
  have hccD : PowerSeries.constantCoeff (Ring.inverse D) = 1 :=
    cc_inv_of_cc_one
      ((((isUnit_E1.pow 2).mul ((isUnit_pser 3).pow 2)).mul (isUnit_pser 4)).mul (isUnit_pser 12))
      (by simp only [D, map_mul, map_pow, PowerSeries.constantCoeff_pentagonalSeries,
            constantCoeff_pser]; norm_num)
  rw [show (4 : ℤ⟦X⟧) = C 4 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff] at hsub
  simp only [map_mul, map_sub, map_pow, PowerSeries.constantCoeff_X, constantCoeff_pser,
    hccD] at hsub
  norm_num at hsub

/-- Exact `(4, 2)`-dissection Eq. (4.42) of `\overline{S_3}`:
`dissect 4 2 (S_3) = 2 f_2^3 f_6^3 (f_1^3 f_3^3)^{-1}`. -/
theorem dissect_four_two_schurOverpartitionSeries_three (R : Type*) [CommRing R] :
    dissect 4 2 (schurOverpartitionSeries 3 R) =
      2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        Ring.inverse (pentagonalSeries R ^ 3 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3)) := by
  change dissect (2 * 2) (2 * 1 + 0) _ = _; rw [← dissect_dissect]
  simpa only [← pser_def] using
    PowerSeries.dissect_two_one_of_eq (dissect_two_zero_s3_two_form R)

private lemma dissect_four_two_s3_three_form (R : Type*) [CommRing R] :
    dissect 4 2 (schurOverpartitionSeries 3 R) =
      expand 3 (NeZero.ne 3) (2 * (pser R 2 ^ 4 * Ring.inverse (pentagonalSeries R ^ 4)) +
          24 * (X * pser R 2 ^ 5 * pser R 6 ^ 5 *
            Ring.inverse (pentagonalSeries R ^ 9 * pser R 3))) +
        X * expand 3 (NeZero.ne 3) (6 * (pser R 2 ^ 7 * pser R 3 ^ 5 *
          Ring.inverse (pentagonalSeries R ^ 11 * pser R 6))) +
        X ^ 2 * expand 3 (NeZero.ne 3) (12 * (pser R 2 ^ 6 * pser R 3 ^ 2 * pser R 6 ^ 2 *
          Ring.inverse (pentagonalSeries R ^ 10))) := by
  have h42 := dissect_four_two_schurOverpartitionSeries_three R
  have h23 := expand_two_cube_mul_inv_cube_dissect_three R
  simp only [← pser_def] at h42 h23
  let E1 := pentagonalSeries R
  let E2 := pser R 2; let E3 := pser R 3; let E6 := pser R 6
  let D := E2 ^ 3 * Ring.inverse (E1 ^ 3)
  let H0 := E2 * Ring.inverse E1
  let H1 := 3 * (E2 ^ 4 * E3 ^ 5 * Ring.inverse (E1 ^ 8 * E6))
  let H2 := 6 * (E2 ^ 3 * E3 ^ 2 * E6 ^ 2 * Ring.inverse (E1 ^ 7))
  let H3 := 12 * (E2 ^ 2 * E6 ^ 5 * Ring.inverse (E1 ^ 6 * E3))
  have hD : expand 3 (NeZero.ne 3) D = E6 ^ 3 * Ring.inverse (E3 ^ 3) := by
    simp only [D, E1, E2, E3, E6, map_mul, map_pow, expand_ringInverse 3 (isUnit_E1.pow 3),
      expand_E1 3, expand_pser 3 2, Nat.reduceMul]
  have h23' : E2 ^ 3 * Ring.inverse (E1 ^ 3) =
      expand 3 (NeZero.ne 3) H0 + X * expand 3 (NeZero.ne 3) H1 +
        X ^ 2 * expand 3 (NeZero.ne 3) H2 + X ^ 3 * expand 3 (NeZero.ne 3) H3 := by
    rw [h23]
    simp only [H0, H1, H2, H3, E1, E2, E3, E6, map_mul, map_ofNat, map_pow,
      expand_ringInverse 3 isUnit_E1, expand_ringInverse 3 (isUnit_E1.pow 7),
      expand_ringInverse 3 ((isUnit_E1.pow 8).mul (isUnit_pser 6)),
      expand_ringInverse 3 ((isUnit_E1.pow 6).mul (isUnit_pser 3)),
      expand_E1 3, expand_pser 3 2, expand_pser 3 3, expand_pser 3 6, Nat.reduceMul]; ring
  have hfac : dissect 4 2 (schurOverpartitionSeries 3 R) =
      2 * expand 3 (NeZero.ne 3) D * (E2 ^ 3 * Ring.inverse (E1 ^ 3)) := by
    rw [h42, hD, mul_assoc (2 : R⟦X⟧)]; refine congrArg ((2 : R⟦X⟧) * ·) ?_; symm
    exact div_mul_div_eq_div ((isUnit_pser 3).pow 3) (isUnit_E1.pow 3)
      ((isUnit_E1.pow 3).mul ((isUnit_pser 3).pow 3)) (by ring)
  have h0 : 2 * (D * H0) = 2 * (E2 ^ 4 * Ring.inverse (E1 ^ 4)) :=
    congrArg ((2 : R⟦X⟧) * ·)
      (div_mul_div_eq_div (isUnit_E1.pow 3) isUnit_E1 (isUnit_E1.pow 4) (by ring))
  have h3 : 2 * (X * (D * H3)) = 24 * (X * E2 ^ 5 * E6 ^ 5 * Ring.inverse (E1 ^ 9 * E3)) := by
    rw [show 2 * (X * (D * H3)) = D * (24 * X * (E2 ^ 2 * E6 ^ 5 * Ring.inverse (E1 ^ 6 * E3)))
        by dsimp only [H3]; ring]
    exact frac_mul_scalar_frac (isUnit_E1.pow 3) ((isUnit_E1.pow 6).mul (isUnit_pser 3))
      ((isUnit_E1.pow 9).mul (isUnit_pser 3)) (by ring)
  have h1 : 2 * (D * H1) = 6 * (E2 ^ 7 * E3 ^ 5 * Ring.inverse (E1 ^ 11 * E6)) := by
    rw [show 2 * (D * H1) = D * (6 * (E2 ^ 4 * E3 ^ 5 * Ring.inverse (E1 ^ 8 * E6)))
        by dsimp only [H1]; ring]
    exact frac_mul_scalar_frac (isUnit_E1.pow 3) ((isUnit_E1.pow 8).mul (isUnit_pser 6))
      ((isUnit_E1.pow 11).mul (isUnit_pser 6)) (by ring)
  have h2 : 2 * (D * H2) = 12 * (E2 ^ 6 * E3 ^ 2 * E6 ^ 2 * Ring.inverse (E1 ^ 10)) := by
    rw [show 2 * (D * H2) = D * (12 * (E2 ^ 3 * E3 ^ 2 * E6 ^ 2 * Ring.inverse (E1 ^ 7)))
        by dsimp only [H2]; ring]
    exact frac_mul_scalar_frac (isUnit_E1.pow 3) (isUnit_E1.pow 7) (isUnit_E1.pow 10) (by ring)
  rw [hfac, h23', ← h0, ← h3, ← h1, ← h2]
  simp only [map_add, map_mul, map_ofNat, PowerSeries.expand_X]; ring

/-- Exact `(12, 2)`-dissection Eq. (4.49) of `\overline{S_3}`. -/
theorem dissect_twelve_two_schurOverpartitionSeries_three (R : Type*) [CommRing R] :
    dissect 12 2 (schurOverpartitionSeries 3 R) =
      2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          Ring.inverse (pentagonalSeries R ^ 4)) +
        24 * (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
          Ring.inverse (pentagonalSeries R ^ 9 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R))) := by
  change dissect (4 * 3) (4 * 0 + 2) _ = _; rw [← dissect_dissect]
  simpa only [← pser_def] using
    PowerSeries.dissect_three_zero_of_eq (dissect_four_two_s3_three_form R)

/-- Exact `(12, 6)`-dissection Eq. (4.50) of `\overline{S_3}`. -/
theorem dissect_twelve_six_schurOverpartitionSeries_three (R : Type*) [CommRing R] :
    dissect 12 6 (schurOverpartitionSeries 3 R) =
      6 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 7 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 5 *
        Ring.inverse (pentagonalSeries R ^ 11 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R))) := by
  change dissect (4 * 3) (4 * 1 + 2) _ = _; rw [← dissect_dissect]
  simpa only [← pser_def] using
    PowerSeries.dissect_three_one_of_eq (dissect_four_two_s3_three_form R)

/-- Exact `(12, 10)`-dissection Eq. (4.51) of `\overline{S_3}`. -/
theorem dissect_twelve_ten_schurOverpartitionSeries_three (R : Type*) [CommRing R] :
    dissect 12 10 (schurOverpartitionSeries 3 R) =
      12 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 10)) := by
  change dissect (4 * 3) (4 * 2 + 2) _ = _; rw [← dissect_dissect]
  simpa only [← pser_def] using
    PowerSeries.dissect_three_two_of_eq (dissect_four_two_s3_three_form R)

end ExactDissectionsS3

/-! ### Congruences Modulo $4$ (Eq. (4.26), Eq. (4.27), Eq. (4.28), Eq. (4.29)) -/

section Mod4Results

/-- Congruence Eq. (4.44) in `(ZMod 4)⟦X⟧`:
`dissect 2 0 (S_3) = f_4 f_{12} (f_2 f_6 f_1^2 f_3^2)^{-1}`. -/
theorem dissect_two_zero_schurOverpartitionSeries_three_zmod4 :
    dissect 2 0 (schurOverpartitionSeries 3 (ZMod 4)) =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
          pentagonalSeries (ZMod 4) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2) := by
  rw [dissect_two_zero_schurOverpartitionSeries_three]; simp only [← pser_def]
  refine frac_eq_frac
    ((((isUnit_E1.pow 2).mul ((isUnit_pser 3).pow 2)).mul (isUnit_pser 4)).mul (isUnit_pser 12))
    ((((isUnit_pser 2).mul (isUnit_pser 6)).mul (isUnit_E1.pow 2)).mul ((isUnit_pser 3).pow 2)) ?_
  calc pser (ZMod 4) 2 ^ 3 * pser (ZMod 4) 6 ^ 3 *
        (pser (ZMod 4) 2 * pser (ZMod 4) 6 * pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 3 ^ 2)
      = pser (ZMod 4) 2 ^ 4 * pser (ZMod 4) 6 ^ 4 *
          (pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 3 ^ 2) := by ring
    _ = _ := by rw [pser_pow4_zmod4 2, pser_pow4_zmod4 6]; ring

/-- Congruence Eq. (4.43) in `(ZMod 4)⟦X⟧`:
`dissect 4 0 (S_3) = f_4 f_{12} (f_2 f_6 f_1^2 f_3^2)^{-1}`. -/
theorem dissect_four_zero_schurOverpartitionSeries_three_zmod4 :
    dissect 4 0 (schurOverpartitionSeries 3 (ZMod 4)) =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
          pentagonalSeries (ZMod 4) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2) := by
  rw [dissect_four_zero_schurOverpartitionSeries_three]; simp only [← pser_def]
  have h4 : (4 : (ZMod 4)⟦X⟧) = 0 := by
    rw [show (4 : (ZMod 4)⟦X⟧) = C 4 from rfl, show (4 : ZMod 4) = 0 by decide, map_zero]
  rw [h4, zero_mul, add_zero]
  refine frac_eq_frac
    ((((((isUnit_E1.pow 2).mul ((isUnit_pser 3).pow 2)).mul (isUnit_pser 2)).mul
      (isUnit_pser 6)).mul ((isUnit_pser 8).pow 2)).mul ((isUnit_pser 24).pow 2))
    ((((isUnit_pser 2).mul (isUnit_pser 6)).mul (isUnit_E1.pow 2)).mul ((isUnit_pser 3).pow 2)) ?_
  calc pser (ZMod 4) 4 ^ 5 * pser (ZMod 4) 12 ^ 5 *
        (pser (ZMod 4) 2 * pser (ZMod 4) 6 * pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 3 ^ 2)
      = pser (ZMod 4) 4 * pser (ZMod 4) 12 * pser (ZMod 4) 4 ^ 4 * pser (ZMod 4) 12 ^ 4 *
          (pser (ZMod 4) 2 * pser (ZMod 4) 6 * pentagonalSeries (ZMod 4) ^ 2 *
            pser (ZMod 4) 3 ^ 2) := by ring
    _ = _ := by rw [pser_pow4_zmod4 4, pser_pow4_zmod4 12]; ring

/-- Congruence Eq. (4.26): `\overline{S_3}(2^α (2n)) ≡ \overline{S_3}(2n) [MOD 4]`. -/
theorem schurOverpartitionCount_three_two_pow_two_mul_modEq (n α : ℕ) :
    schurOverpartitionCount 3 (2 ^ α * (2 * n)) ≡ schurOverpartitionCount 3 (2 * n) [MOD 4] := by
  simpa only [add_zero] using modEq_pow_mul_of_dissect_eq (t := 3) (m := 4) (p := 2) (a := 2)
    (b := 0) (c := 0) rfl
    (dissect_four_zero_schurOverpartitionSeries_three_zmod4.trans
      dissect_two_zero_schurOverpartitionSeries_three_zmod4.symm) n α

/-- Congruence Eq. (4.40) in `(ZMod 4)⟦X⟧`: `dissect 2 1 (S_3) = 2 f_4 f_3^3 f_1^{-1}`. -/
theorem dissect_two_one_schurOverpartitionSeries_three_zmod4 :
    dissect 2 1 (schurOverpartitionSeries 3 (ZMod 4)) =
      2 * (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 4))) := by
  rw [dissect_two_one_schurOverpartitionSeries_three]; simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 4) 2 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ (isUnit_E1.mul (isUnit_pser 3)),
    map_ringInverse_ps _ isUnit_E1, map_pentagonalSeries_hom, map_pser]
  refine frac_eq_frac (isUnit_E1.mul (isUnit_pser 3)) isUnit_E1 ?_
  calc pser (ZMod 2) 4 * pser (ZMod 2) 12 * pentagonalSeries (ZMod 2)
      = pser (ZMod 2) 4 * (pser (ZMod 2) 3 ^ 2) ^ 2 * pentagonalSeries (ZMod 2) := by
          rw [← pser_sq_zmod2 6, ← pser_sq_zmod2 3]
    _ = _ := by ring

private lemma dissect_two_one_s3_zmod4_two_form :
    dissect 2 1 (schurOverpartitionSeries 3 (ZMod 4)) =
      expand 2 (NeZero.ne 2) (2 * (pser (ZMod 4) 2 ^ 4 * pser (ZMod 4) 3 ^ 2 *
          Ring.inverse (pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 6))) +
        X * expand 2 (NeZero.ne 2) (2 * pser (ZMod 4) 6 ^ 3) := by
  have h21 := dissect_two_one_schurOverpartitionSeries_three_zmod4
  have h33 := expand_three_pentagonalSeries_cube_mul_inv_dissect_two (ZMod 4)
  simp only [← pser_def] at h21 h33
  rw [h21, show 2 * (pser (ZMod 4) 4 * pser (ZMod 4) 3 ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 4))) =
      2 * pser (ZMod 4) 4 * (pser (ZMod 4) 3 ^ 3 * Ring.inverse (pentagonalSeries (ZMod 4)))
        by ring, h33, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 ((isUnit_E1.pow 2).mul
      (isUnit_pser 6)), expand_E1 2, expand_pser 2 2, expand_pser 2 3, expand_pser 2 6,
      Nat.reduceMul]; ring
  · simp only [map_mul, map_ofNat, map_pow, expand_pser 2 6, Nat.reduceMul]
    rw [show 2 * pser (ZMod 4) 4 * (X * pser (ZMod 4) 12 ^ 3 * Ring.inverse (pser (ZMod 4) 4)) =
        X * (2 * pser (ZMod 4) 12 ^ 3) * (pser (ZMod 4) 4 * Ring.inverse (pser (ZMod 4) 4)) by ring,
      Ring.mul_inverse_cancel _ (isUnit_pser 4), mul_one]

/-- Congruence Eq. (4.68) in `(ZMod 4)⟦X⟧`: `dissect 4 1 (S_3) = 2 f_4 f_2`. -/
theorem dissect_four_one_schurOverpartitionSeries_three_zmod4 :
    dissect 4 1 (schurOverpartitionSeries 3 (ZMod 4)) =
      2 * (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4))) := by
  change dissect (2 * 2) (2 * 0 + 1) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_zero_of_eq dissect_two_one_s3_zmod4_two_form]
  simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 4) 2 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ ((isUnit_E1.pow 2).mul (isUnit_pser 6)),
    map_pentagonalSeries_hom, map_pser]
  refine frac_eq_of_eq_mul ((isUnit_E1.pow 2).mul (isUnit_pser 6)) ?_
  calc pser (ZMod 2) 2 ^ 4 * pser (ZMod 2) 3 ^ 2
      = pser (ZMod 2) 2 ^ 2 * pser (ZMod 2) 2 * (pser (ZMod 2) 2 * pser (ZMod 2) 6) := by
          rw [pser_sq_zmod2 3]; ring
    _ = _ := by rw [← pser_sq_zmod2 2, ← E1_sq_zmod2]

/-- Congruence Eq. (4.69) in `(ZMod 4)⟦X⟧`: `dissect 4 3 (S_3) = 2 f_6^3`. -/
theorem dissect_four_three_schurOverpartitionSeries_three_zmod4 :
    dissect 4 3 (schurOverpartitionSeries 3 (ZMod 4)) =
      2 * expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 3 := by
  change dissect (2 * 2) (2 * 1 + 1) _ = _; rw [← dissect_dissect]
  simpa only [← pser_def] using
    PowerSeries.dissect_two_one_of_eq dissect_two_one_s3_zmod4_two_form

/-- Congruence Eq. (4.70) in `(ZMod 4)⟦X⟧`: `dissect 6 1 (S_3) = 2 f_4`
(alternative derivation used for Eq. (4.72) and Eq. (4.73)). -/
theorem dissect_six_one_schurOverpartitionSeries_three_zmod4_alt :
    dissect 6 1 (schurOverpartitionSeries 3 (ZMod 4)) =
      2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) := by
  rw [dissect_six_one_schurOverpartitionSeries_three]; simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 4) 2 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ ((isUnit_E1.pow 4).mul
    ((isUnit_pser 12).pow 2)), map_pentagonalSeries_hom, map_pser]
  refine frac_eq_of_eq_mul ((isUnit_E1.pow 4).mul ((isUnit_pser 12).pow 2)) ?_
  calc pser (ZMod 2) 4 ^ 2 * pser (ZMod 2) 6 ^ 4
      = pser (ZMod 2) 4 * (pser (ZMod 2) 2 ^ 2 * (pser (ZMod 2) 6 ^ 2) ^ 2) := by
          rw [← pser_sq_zmod2 2]; ring
    _ = _ := by rw [← E1_sq_zmod2, pser_sq_zmod2 6]; ring

/-- Congruence Eq. (4.71) in `(ZMod 4)⟦X⟧`:
`dissect 6 3 (S_3) = 2 f_4 f_3^3 f_1^{-1}`. -/
theorem dissect_six_three_schurOverpartitionSeries_three_zmod4_f4 :
    dissect 6 3 (schurOverpartitionSeries 3 (ZMod 4)) =
      2 * (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 4))) := by
  rw [dissect_six_three_schurOverpartitionSeries_three]; simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 4) 2 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ ((isUnit_E1.pow 5).mul ((isUnit_pser 6).pow 2)),
    map_ringInverse_ps _ isUnit_E1, map_pentagonalSeries_hom, map_pser]
  refine frac_eq_frac ((isUnit_E1.pow 5).mul ((isUnit_pser 6).pow 2)) isUnit_E1 ?_
  calc pser (ZMod 2) 2 ^ 2 * pser (ZMod 2) 3 ^ 3 * pser (ZMod 2) 4 * pser (ZMod 2) 12 *
        pentagonalSeries (ZMod 2)
      = pser (ZMod 2) 4 * pser (ZMod 2) 3 ^ 3 *
          ((pentagonalSeries (ZMod 2) ^ 2) ^ 2 * pentagonalSeries (ZMod 2) *
            pser (ZMod 2) 6 ^ 2) := by
          rw [E1_sq_zmod2, pser_sq_zmod2 2, pser_sq_zmod2 6]; ring
    _ = _ := by ring

/-- Congruence Eq. (4.72) in `(ZMod 4)⟦X⟧`: `dissect 24 1 (S_3) = 2 f_1`. -/
theorem dissect_twentyFour_one_schurOverpartitionSeries_three_zmod4 :
    dissect 24 1 (schurOverpartitionSeries 3 (ZMod 4)) = 2 * pentagonalSeries (ZMod 4) := by
  change dissect (6 * 4) (6 * 0 + 1) _ = _
  rw [← dissect_dissect, dissect_six_one_schurOverpartitionSeries_three_zmod4_alt,
    show 2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) =
      expand 4 (NeZero.ne 4) (2 * pentagonalSeries (ZMod 4)) by rw [map_mul, map_ofNat],
    PowerSeries.dissect_expand_zero]

/-- Congruence Eq. (4.73): for `1 ≤ j ≤ 3`, `\overline{S_3}(24n + 6j + 1) ≡ 0 [MOD 4]`. -/
theorem schurOverpartitionCount_three_twentyFour_add_six_mul_add_one_modEq (n j : ℕ)
    (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    schurOverpartitionCount 3 (24 * n + 6 * j + 1) ≡ 0 [MOD 4] := by
  have h := modEq_zero_of_dissect_eq_expand (t := 3) (m := 4) (a := 6) (b := 1) (k := 4) (r := j)
    (NeZero.ne 4) (by omega) (by omega) (g := 2 * pentagonalSeries (ZMod 4))
    (by rw [dissect_six_one_schurOverpartitionSeries_three_zmod4_alt, map_mul, map_ofNat]) n
  simpa only [show 6 * 4 * n + (6 * j + 1) = 24 * n + 6 * j + 1 by ring] using h

/-- Congruence Eq. (4.27): `\overline{S_3}(3^α (2n + 1)) ≡ \overline{S_3}(2n + 1) [MOD 4]`. -/
theorem schurOverpartitionCount_three_three_pow_odd_modEq (n α : ℕ) :
    schurOverpartitionCount 3 (3 ^ α * (2 * n + 1)) ≡
      schurOverpartitionCount 3 (2 * n + 1) [MOD 4] :=
  modEq_pow_mul_of_dissect_eq (t := 3) (m := 4) (p := 3) (a := 2) (b := 1) (c := 1) rfl
    (dissect_six_three_schurOverpartitionSeries_three_zmod4_f4.trans
      dissect_two_one_schurOverpartitionSeries_three_zmod4.symm) n α

/-- Congruence Eq. (4.46) in `(ZMod 4)⟦X⟧`:
`dissect 8 4 (S_3) = 2 f_2^2 f_6^2 (f_1 f_3)^{-1}`. -/
theorem dissect_eight_four_schurOverpartitionSeries_three_zmod4 :
    dissect 8 4 (schurOverpartitionSeries 3 (ZMod 4)) =
      2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 2 *
        Ring.inverse (pentagonalSeries (ZMod 4) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)))) := by
  have h40 := dissect_four_zero_schurOverpartitionSeries_three_zmod4
  have h12 := ringInverse_sq_mul_expand_three_sq_dissect_two (ZMod 4)
  simp only [← pser_def] at h40 h12 ⊢
  have h4z : (4 : (ZMod 4)⟦X⟧) = 0 := by
    rw [show (4 : (ZMod 4)⟦X⟧) = C 4 from rfl, show (4 : ZMod 4) = 0 by decide, map_zero]
  rw [h4z, zero_mul, add_zero] at h12
  have hu26 := (isUnit_pser (R := ZMod 4) 2).mul (isUnit_pser 6)
  have huE := (((isUnit_E1 (R := ZMod 4) |>.pow 6).mul ((isUnit_pser 3).pow 6)).mul
    ((isUnit_pser 8).pow 2)).mul ((isUnit_pser 24).pow 2)
  have huO := (isUnit_E1 (R := ZMod 4) |>.pow 7).mul ((isUnit_pser 3).pow 7)
  have hsplit : dissect 4 0 (schurOverpartitionSeries 3 (ZMod 4)) =
      expand 2 (NeZero.ne 2) (pser (ZMod 4) 2 * pser (ZMod 4) 6 * pser (ZMod 4) 4 ^ 5 *
          pser (ZMod 4) 12 ^ 5 * Ring.inverse (pentagonalSeries (ZMod 4) ^ 6 *
            pser (ZMod 4) 3 ^ 6 * pser (ZMod 4) 8 ^ 2 * pser (ZMod 4) 24 ^ 2)) +
        X * expand 2 (NeZero.ne 2) (2 * (pser (ZMod 4) 2 ^ 5 * pser (ZMod 4) 6 ^ 5 *
          Ring.inverse (pentagonalSeries (ZMod 4) ^ 7 * pser (ZMod 4) 3 ^ 7))) := by
    have hfac : dissect 4 0 (schurOverpartitionSeries 3 (ZMod 4)) =
        (pser (ZMod 4) 4 * pser (ZMod 4) 12 * Ring.inverse (pser (ZMod 4) 2 * pser (ZMod 4) 6)) *
          (1 * Ring.inverse (pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 3 ^ 2)) := by
      rw [h40]; symm
      exact div_mul_div_eq_div hu26 ((isUnit_E1.pow 2).mul ((isUnit_pser 3).pow 2))
        ((hu26.mul (isUnit_E1.pow 2)).mul ((isUnit_pser 3).pow 2)) (by ring)
    rw [hfac, one_mul, h12, mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [map_mul, map_pow, expand_ringInverse 2 huE, expand_E1 2, expand_pser 2 2,
        expand_pser 2 3, expand_pser 2 4, expand_pser 2 6, expand_pser 2 8, expand_pser 2 12,
        expand_pser 2 24, Nat.reduceMul]
      exact div_mul_div_eq_div hu26
        (((((isUnit_pser 2).pow 5).mul ((isUnit_pser 6).pow 5)).mul ((isUnit_pser 16).pow 2)).mul
          ((isUnit_pser 48).pow 2))
        (((((isUnit_pser 2).pow 6).mul ((isUnit_pser 6).pow 6)).mul ((isUnit_pser 16).pow 2)).mul
          ((isUnit_pser 48).pow 2)) (by ring)
    · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 huO, expand_E1 2,
        expand_pser 2 2, expand_pser 2 3, expand_pser 2 6, Nat.reduceMul]
      exact frac_mul_scalar_frac_X hu26 (((isUnit_pser 2).pow 6).mul ((isUnit_pser 6).pow 6))
        (((isUnit_pser 2).pow 7).mul ((isUnit_pser 6).pow 7)) (by ring)
  change dissect (4 * 2) (4 * 1 + 0) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_one_of_eq hsplit]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 4) 2 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ huO,
    map_ringInverse_ps _ (isUnit_E1.mul (isUnit_pser 3)), map_pentagonalSeries_hom, map_pser]
  refine frac_eq_frac ((isUnit_E1.pow 7).mul ((isUnit_pser 3).pow 7))
    (isUnit_E1.mul (isUnit_pser 3)) ?_
  calc pser (ZMod 2) 2 ^ 5 * pser (ZMod 2) 6 ^ 5 * (pentagonalSeries (ZMod 2) * pser (ZMod 2) 3)
      = pser (ZMod 2) 2 ^ 2 * pser (ZMod 2) 6 ^ 2 *
          ((pentagonalSeries (ZMod 2) ^ 2) ^ 3 * pentagonalSeries (ZMod 2) *
            ((pser (ZMod 2) 3 ^ 2) ^ 3 * pser (ZMod 2) 3)) := by
          rw [E1_sq_zmod2, pser_sq_zmod2 3]; ring
    _ = _ := by ring

private lemma dissect_eight_four_s3_zmod4_two_form :
    dissect 8 4 (schurOverpartitionSeries 3 (ZMod 4)) =
      expand 2 (NeZero.ne 2) (2 * (pser (ZMod 4) 4 ^ 2 * pser (ZMod 4) 6 ^ 5 *
          Ring.inverse (pser (ZMod 4) 2 * pser (ZMod 4) 3 ^ 2 * pser (ZMod 4) 12 ^ 2))) +
        X * expand 2 (NeZero.ne 2) (2 * (pser (ZMod 4) 2 ^ 5 * pser (ZMod 4) 12 ^ 2 *
          Ring.inverse (pentagonalSeries (ZMod 4) ^ 2 * pser (ZMod 4) 4 ^ 2 *
            pser (ZMod 4) 6))) := by
  have h84 := dissect_eight_four_schurOverpartitionSeries_three_zmod4
  have h13 := ringInverse_pentagonalSeries_mul_expand_three_dissect_two (ZMod 4)
  simp only [← pser_def] at h84 h13
  rw [h84, show 2 * (pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 6 ^ 2 *
        Ring.inverse (pentagonalSeries (ZMod 4) * pser (ZMod 4) 3)) =
      2 * pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 6 ^ 2 *
        Ring.inverse (pentagonalSeries (ZMod 4) * pser (ZMod 4) 3) by ring, h13, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hu := ((isUnit_pser (R := ZMod 4) 2).mul ((isUnit_pser 3).pow 2)).mul
      ((isUnit_pser 12).pow 2)
    simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 hu, expand_pser 2 2,
      expand_pser 2 3, expand_pser 2 4, expand_pser 2 6, expand_pser 2 12, Nat.reduceMul]
    exact mul_frac_eq_mul_frac
      (((((isUnit_pser 2).pow 2).mul (isUnit_pser 4)).mul ((isUnit_pser 6).pow 4)).mul
        ((isUnit_pser 24).pow 2))
      (((isUnit_pser 4).mul ((isUnit_pser 6).pow 2)).mul ((isUnit_pser 24).pow 2)) (by ring)
  · have hu := ((isUnit_E1 (R := ZMod 4) |>.pow 2).mul ((isUnit_pser 4).pow 2)).mul (isUnit_pser 6)
    simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 hu, expand_E1 2, expand_pser 2 2,
      expand_pser 2 4, expand_pser 2 6, expand_pser 2 12, Nat.reduceMul]
    rw [← mul_assoc X 2]
    exact mul_frac_eq_mul_frac
      (((((isUnit_pser 2).pow 4).mul ((isUnit_pser 6).pow 2)).mul ((isUnit_pser 8).pow 2)).mul
        (isUnit_pser 12))
      ((((isUnit_pser 2).pow 2).mul ((isUnit_pser 8).pow 2)).mul (isUnit_pser 12)) (by ring)

/-- Congruence Eq. (4.47) in `(ZMod 4)⟦X⟧`: `dissect 16 4 (S_3) = 2 f_4^2 f_2^{-1}`. -/
theorem dissect_sixteen_four_schurOverpartitionSeries_three_zmod4 :
    dissect 16 4 (schurOverpartitionSeries 3 (ZMod 4)) =
      2 * (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)))) := by
  change dissect (8 * 2) (8 * 0 + 4) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_zero_of_eq dissect_eight_four_s3_zmod4_two_form]
  simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 4) 2 (by decide) ?_
  have huL := ((isUnit_pser (R := ZMod 4) 2).mul ((isUnit_pser 3).pow 2)).mul
    ((isUnit_pser 12).pow 2)
  simp only [map_mul, map_pow, map_ringInverse_ps _ huL, map_ringInverse_ps _ (isUnit_pser 2),
    map_pser]
  refine frac_eq_frac (((isUnit_pser 2).mul ((isUnit_pser 3).pow 2)).mul ((isUnit_pser 12).pow 2))
    (isUnit_pser 2) ?_
  calc pser (ZMod 2) 4 ^ 2 * pser (ZMod 2) 6 ^ 5 * pser (ZMod 2) 2
      = pser (ZMod 2) 4 ^ 2 * (pser (ZMod 2) 2 * pser (ZMod 2) 6 * (pser (ZMod 2) 6 ^ 2) ^ 2)
        := by ring
    _ = _ := by rw [pser_sq_zmod2 6, ← pser_sq_zmod2 3]

/-- Congruence Eq. (4.48) in `(ZMod 4)⟦X⟧`: `dissect 16 12 (S_3) = 2 f_6^3`. -/
theorem dissect_sixteen_twelve_schurOverpartitionSeries_three_zmod4 :
    dissect 16 12 (schurOverpartitionSeries 3 (ZMod 4)) =
      2 * expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 3 := by
  change dissect (8 * 2) (8 * 1 + 4) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_one_of_eq dissect_eight_four_s3_zmod4_two_form]
  simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 4) 2 (by decide) ?_
  have huL := ((isUnit_E1 (R := ZMod 4) |>.pow 2).mul ((isUnit_pser 4).pow 2)).mul (isUnit_pser 6)
  simp only [map_mul, map_pow, map_ringInverse_ps _ huL, map_pentagonalSeries_hom, map_pser]
  refine frac_eq_of_eq_mul (((isUnit_E1.pow 2).mul ((isUnit_pser 4).pow 2)).mul (isUnit_pser 6)) ?_
  calc pser (ZMod 2) 2 ^ 5 * pser (ZMod 2) 12 ^ 2
      = pser (ZMod 2) 2 * (pser (ZMod 2) 2 ^ 2) ^ 2 * (pser (ZMod 2) 6 ^ 2) ^ 2 := by
          rw [← pser_sq_zmod2 6]; ring
    _ = _ := by rw [pser_sq_zmod2 2, ← E1_sq_zmod2]; ring

/-- Congruence Eq. (4.28): `\overline{S_3}(32n + 20) ≡ 0 [MOD 4]`. -/
theorem schurOverpartitionCount_three_thirtyTwo_add_twenty_modEq (n : ℕ) :
    schurOverpartitionCount 3 (32 * n + 20) ≡ 0 [MOD 4] := by
  have h := modEq_zero_of_dissect_eq_expand (t := 3) (m := 4) (a := 16) (b := 4) (k := 2) (r := 1)
    (NeZero.ne 2) (by decide) (by decide)
    (g := 2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 2 *
      Ring.inverse (pentagonalSeries (ZMod 4))))
    (by
      rw [dissect_sixteen_four_schurOverpartitionSeries_three_zmod4]
      simp only [← pser_def, map_mul, map_ofNat, map_pow, expand_ringInverse 2 isUnit_E1,
        expand_E1 2, expand_pser 2 2, Nat.reduceMul]) n
  simpa only [show 16 * 2 * n + (16 * 1 + 4) = 32 * n + 20 by ring] using h

/-- Repaired congruence Eq. (4.29) (with `16 * j` instead of `12 * j`):
for `1 ≤ j ≤ 5`, `\overline{S_3}(96n + 16j + 12) ≡ 0 [MOD 4]`. -/
theorem schurOverpartitionCount_three_ninetySix_add_sixteen_mul_add_twelve_modEq (n j : ℕ)
    (hj1 : 1 ≤ j) (hj5 : j ≤ 5) :
    schurOverpartitionCount 3 (96 * n + 16 * j + 12) ≡ 0 [MOD 4] := by
  have h := modEq_zero_of_dissect_eq_expand (t := 3) (m := 4) (a := 16) (b := 12) (k := 6) (r := j)
    (NeZero.ne 6) (by omega) (by omega) (g := 2 * pentagonalSeries (ZMod 4) ^ 3)
    (by rw [dissect_sixteen_twelve_schurOverpartitionSeries_three_zmod4, map_mul, map_ofNat,
      map_pow]) n
  simpa only [show 16 * 6 * n + (16 * j + 12) = 96 * n + 16 * j + 12 by ring] using h

end Mod4Results

/-! ### Congruences Modulo $8, 16, 12, 24, 9$ (Eq. (4.52)–Eq. (4.30)) -/

section Mod8To24Results

/-- Congruence Eq. (4.52) in `(ZMod 8)⟦X⟧`: `dissect 12 2 (S_3) = 2 f_2^2`. -/
theorem dissect_twelve_two_schurOverpartitionSeries_three_zmod8 :
    dissect 12 2 (schurOverpartitionSeries 3 (ZMod 8)) =
      2 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 := by
  rw [dissect_twelve_two_schurOverpartitionSeries_three]; simp only [← pser_def]
  have h24 : (24 : (ZMod 8)⟦X⟧) = 0 := by
    rw [show (24 : (ZMod 8)⟦X⟧) = C 24 from rfl, show (24 : ZMod 8) = 0 by decide, map_zero]
  rw [h24, zero_mul, add_zero]
  refine mul_eq_of_map_zmod (by decide : 4 ∣ 8) 2 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ (isUnit_E1.pow 4),
    map_pentagonalSeries_hom, map_pser]
  refine frac_eq_of_eq_mul (isUnit_E1.pow 4) ?_
  rw [E1_pow4_zmod4]; ring

/-- Unnumbered congruence after Eq. (4.52): `\overline{S_3}(24n + 14) ≡ 0 [MOD 8]`. -/
theorem schurOverpartitionCount_three_twentyFour_add_fourteen_modEq (n : ℕ) :
    schurOverpartitionCount 3 (24 * n + 14) ≡ 0 [MOD 8] := by
  have h := modEq_zero_of_dissect_eq_expand (t := 3) (m := 8) (a := 12) (b := 2) (k := 2) (r := 1)
    (NeZero.ne 2) (by decide) (by decide) (g := 2 * pentagonalSeries (ZMod 8) ^ 2)
    (by rw [dissect_twelve_two_schurOverpartitionSeries_three_zmod8, map_mul, map_ofNat, map_pow]) n
  simpa only [show 12 * 2 * n + (12 * 1 + 2) = 24 * n + 14 by ring] using h

/-- Congruence Eq. (4.53) in `(ZMod 8)⟦X⟧`:
`dissect 12 6 (S_3) = 6 f_2^3 f_6 f_3 f_1^{-3}`. -/
theorem dissect_twelve_six_schurOverpartitionSeries_three_zmod8 :
    dissect 12 6 (schurOverpartitionSeries 3 (ZMod 8)) =
      6 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 3 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) *
        Ring.inverse (pentagonalSeries (ZMod 8) ^ 3)) := by
  rw [dissect_twelve_six_schurOverpartitionSeries_three]; simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 4 ∣ 8) 6 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ ((isUnit_E1.pow 11).mul (isUnit_pser 6)),
    map_ringInverse_ps _ (isUnit_E1.pow 3), map_pentagonalSeries_hom, map_pser]
  refine frac_eq_frac ((isUnit_E1.pow 11).mul (isUnit_pser 6)) (isUnit_E1.pow 3) ?_
  calc pser (ZMod 4) 2 ^ 7 * pser (ZMod 4) 3 ^ 5 * pentagonalSeries (ZMod 4) ^ 3
      = pser (ZMod 4) 2 ^ 3 * (pser (ZMod 4) 2 ^ 2) ^ 2 * pser (ZMod 4) 3 *
          pser (ZMod 4) 3 ^ 4 * pentagonalSeries (ZMod 4) ^ 3 := by ring
    _ = _ := by rw [← E1_pow4_zmod4, pser_pow4_zmod4 3]; ring

/-- Repaired congruence Eq. (4.54) in `(ZMod 8)⟦X⟧`:
`dissect 24 6 (S_3) = 6 ψ(q) f_1^3`. -/
theorem dissect_twentyFour_six_schurOverpartitionSeries_three_zmod8 :
    dissect 24 6 (schurOverpartitionSeries 3 (ZMod 8)) =
      6 * (ramanujanPsi (ZMod 8) * pentagonalSeries (ZMod 8) ^ 3) := by
  have h126 := dissect_twelve_six_schurOverpartitionSeries_three_zmod8
  have hf3 := expand_three_pentagonalSeries_mul_inv_cube_dissect_two (ZMod 8)
  simp only [← pser_def] at h126 hf3
  have huE := (isUnit_E1 (R := ZMod 8) |>.pow 6).mul ((isUnit_pser 6).pow 2)
  have hsplit : dissect 12 6 (schurOverpartitionSeries 3 (ZMod 8)) =
      expand 2 (NeZero.ne 2) (6 * (pser (ZMod 8) 2 ^ 6 * pser (ZMod 8) 3 ^ 4 *
          Ring.inverse (pentagonalSeries (ZMod 8) ^ 6 * pser (ZMod 8) 6 ^ 2))) +
        X * expand 2 (NeZero.ne 2) (18 * (pser (ZMod 8) 2 ^ 2 * pser (ZMod 8) 3 ^ 2 *
          pser (ZMod 8) 6 ^ 2 * Ring.inverse (pentagonalSeries (ZMod 8) ^ 4))) := by
    rw [h126, show 6 * (pser (ZMod 8) 2 ^ 3 * pser (ZMod 8) 6 * pser (ZMod 8) 3 *
          Ring.inverse (pentagonalSeries (ZMod 8) ^ 3)) =
        6 * pser (ZMod 8) 2 ^ 3 * pser (ZMod 8) 6 *
          (pser (ZMod 8) 3 * Ring.inverse (pentagonalSeries (ZMod 8) ^ 3)) by ring, hf3, mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 huE, expand_E1 2,
        expand_pser 2 2, expand_pser 2 3, expand_pser 2 6, Nat.reduceMul]
      exact mul_frac_eq_mul_frac (((isUnit_pser 2).pow 9).mul ((isUnit_pser 12).pow 2))
        (((isUnit_pser 2).pow 6).mul ((isUnit_pser 12).pow 2)) (by ring)
    · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 (isUnit_E1.pow 4),
        expand_E1 2, expand_pser 2 2, expand_pser 2 3, expand_pser 2 6, Nat.reduceMul]
      exact mul_mul_frac_eq ((isUnit_pser 2).pow 7) ((isUnit_pser 2).pow 4) (by ring)
  change dissect (12 * 2) (12 * 0 + 6) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_zero_of_eq hsplit]
  refine mul_eq_of_map_zmod (by decide : 4 ∣ 8) 6 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ huE, map_ramanujanPsi_hom,
    map_pentagonalSeries_hom, map_pser]
  refine frac_eq_of_eq_mul ((isUnit_E1.pow 6).mul ((isUnit_pser 6).pow 2)) ?_
  have hpsi : pentagonalSeries (ZMod 4) * ramanujanPsi (ZMod 4) = pser (ZMod 4) 2 ^ 2 := by
    simpa only [← pser_def] using PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := ZMod 4)
  calc pser (ZMod 4) 2 ^ 6 * pser (ZMod 4) 3 ^ 4
      = pser (ZMod 4) 2 ^ 2 * (pser (ZMod 4) 2 ^ 2) ^ 2 * pser (ZMod 4) 3 ^ 4 := by ring
    _ = (pentagonalSeries (ZMod 4) * ramanujanPsi (ZMod 4)) *
          (pentagonalSeries (ZMod 4) ^ 4) ^ 2 * pser (ZMod 4) 6 ^ 2 := by
          nth_rw 1 [← hpsi]; rw [← E1_pow4_zmod4, pser_pow4_zmod4 3]
    _ = _ := by ring

/-- Counterexample showing the middle expression `6 f_2^3 f_6 f_3 f_1^{-3}` printed in
Eq. (4.54) differs from `6 ψ(q) f_1^3` in `(ZMod 8)⟦X⟧` at `coeff 1` (`2 ≠ 4`). -/
theorem s37n2_middle_literal_false :
    ∃ n : ℕ,
      (6 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) *
          Ring.inverse (pentagonalSeries (ZMod 8) ^ 3))).coeff n ≠
        (6 * (ramanujanPsi (ZMod 8) * pentagonalSeries (ZMod 8) ^ 3)).coeff n := by
  refine ⟨1, ?_⟩; simp only [← pser_def]
  set A := 6 * (pser (ZMod 8) 2 ^ 3 * pser (ZMod 8) 6 * pser (ZMod 8) 3 *
    Ring.inverse (pentagonalSeries (ZMod 8) ^ 3))
  set B := 6 * (ramanujanPsi (ZMod 8) * pentagonalSeries (ZMod 8) ^ 3)
  intro h1
  have hE1_0 : (pentagonalSeries (ZMod 8)).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact PowerSeries.constantCoeff_pentagonalSeries _
  have hE1_1 : (pentagonalSeries (ZMod 8)).coeff 1 = -1 := by
    simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal (R := ZMod 8) 1
  have hp_0 : ∀ k : ℕ, [NeZero k] → (pser (ZMod 8) k).coeff 0 = 1 := fun k _ ↦ by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact constantCoeff_pser k
  have hp_1 : ∀ k : ℕ, [NeZero k] → 2 ≤ k → (pser (ZMod 8) k).coeff 1 = 0 := fun k _ hk ↦ by
    rw [pser_def]
    exact PowerSeries.coeff_expand_of_not_dvd k (NeZero.ne k) _ fun hd ↦ by
      have := Nat.le_of_dvd (by decide) hd; omega
  have hpsi : pentagonalSeries (ZMod 8) * ramanujanPsi (ZMod 8) = pser (ZMod 8) 2 ^ 2 := by
    simpa only [← pser_def] using PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := ZMod 8)
  have hAB0 : (A - B).coeff 0 = 0 := by
    have hB : B = 6 * (pser (ZMod 8) 2 ^ 2 * pentagonalSeries (ZMod 8) ^ 2) := by
      dsimp only [B]; rw [← hpsi]; ring
    have hinv0 : PowerSeries.constantCoeff (Ring.inverse (pentagonalSeries (ZMod 8) ^ 3)) = 1 :=
      cc_inv_of_cc_one (isUnit_E1.pow 3)
        (by rw [map_pow, PowerSeries.constantCoeff_pentagonalSeries, one_pow])
    rw [map_sub, hB, PowerSeries.coeff_zero_eq_constantCoeff]
    dsimp only [A]
    simp only [map_mul, map_ofNat, map_pow, PowerSeries.constantCoeff_pentagonalSeries,
      constantCoeff_pser, hinv0]; ring
  have hmul0 : ((A - B) * pentagonalSeries (ZMod 8) ^ 3).coeff 1 = 0 := by
    rw [coeff_one_mul, hAB0, map_sub, h1, sub_self]; ring
  have hmul_eq : (A - B) * pentagonalSeries (ZMod 8) ^ 3 =
      6 * (pser (ZMod 8) 2 ^ 3 * pser (ZMod 8) 6 * pser (ZMod 8) 3 -
        pser (ZMod 8) 2 ^ 2 * pentagonalSeries (ZMod 8) ^ 5) := by
    calc (A - B) * pentagonalSeries (ZMod 8) ^ 3
        = 6 * (pser (ZMod 8) 2 ^ 3 * pser (ZMod 8) 6 * pser (ZMod 8) 3 *
            (Ring.inverse (pentagonalSeries (ZMod 8) ^ 3) * pentagonalSeries (ZMod 8) ^ 3) -
            (pentagonalSeries (ZMod 8) * ramanujanPsi (ZMod 8)) *
              pentagonalSeries (ZMod 8) ^ 5) := by dsimp only [A, B]; ring
      _ = _ := by rw [Ring.inverse_mul_cancel _ (isUnit_E1.pow 3), hpsi, mul_one]
  rw [hmul_eq, show (6 : (ZMod 8)⟦X⟧) = C 6 from rfl, PowerSeries.coeff_C_mul, map_sub,
    coeff_one_mul, coeff_one_mul, coeff_one_mul, coeff_one_pow_of_cc_one (hp_0 2) 3,
    coeff_one_pow_of_cc_one (hp_0 2) 2, coeff_one_pow_of_cc_one hE1_0 5, hp_1 2 (by decide),
    hp_1 6 (by decide), hp_1 3 (by decide), hE1_1] at hmul0
  have hc22 : (pser (ZMod 8) 2 ^ 2).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, constantCoeff_pser 2, one_pow]
  rw [hc22] at hmul0
  simp only [mul_zero, zero_mul, add_zero] at hmul0
  revert hmul0; decide

/-- Congruence Eq. (4.55) in `(ZMod 16)⟦X⟧`:
`dissect 12 10 (S_3) = 12 f_2^2 f_6^2 f_3^2 f_1^{-2}`. -/
theorem dissect_twelve_ten_schurOverpartitionSeries_three_zmod16 :
    dissect 12 10 (schurOverpartitionSeries 3 (ZMod 16)) =
      12 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 2 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 2 *
        Ring.inverse (pentagonalSeries (ZMod 16) ^ 2)) := by
  rw [dissect_twelve_ten_schurOverpartitionSeries_three]; simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 4 ∣ 16) 12 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ (isUnit_E1.pow 10),
    map_ringInverse_ps _ (isUnit_E1.pow 2), map_pentagonalSeries_hom, map_pser]
  refine frac_eq_frac (isUnit_E1.pow 10) (isUnit_E1.pow 2) ?_
  calc pser (ZMod 4) 2 ^ 6 * pser (ZMod 4) 3 ^ 2 * pser (ZMod 4) 6 ^ 2 *
        pentagonalSeries (ZMod 4) ^ 2
      = pser (ZMod 4) 2 ^ 2 * (pser (ZMod 4) 2 ^ 2) ^ 2 * pser (ZMod 4) 6 ^ 2 *
          pser (ZMod 4) 3 ^ 2 * pentagonalSeries (ZMod 4) ^ 2 := by ring
    _ = _ := by rw [← E1_pow4_zmod4]; ring

/-- Congruence Eq. (4.56) in `(ZMod 16)⟦X⟧`:
`dissect 24 22 (S_3) = 8 f_2^2 f_6^3`. -/
theorem dissect_twentyFour_twentyTwo_schurOverpartitionSeries_three_zmod16 :
    dissect 24 22 (schurOverpartitionSeries 3 (ZMod 16)) =
      8 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 3) := by
  have h1210 := dissect_twelve_ten_schurOverpartitionSeries_three_zmod16
  have hf32 := expand_three_pentagonalSeries_sq_mul_inv_sq_dissect_two (ZMod 16)
  simp only [← pser_def] at h1210 hf32 ⊢
  have huE := ((isUnit_E1 (R := ZMod 16) |>.pow 3).mul (isUnit_pser 4)).mul (isUnit_pser 12)
  have huO := (isUnit_E1 (R := ZMod 16) |>.pow 2).mul (isUnit_pser 6)
  have hsplit : dissect 12 10 (schurOverpartitionSeries 3 (ZMod 16)) =
      expand 2 (NeZero.ne 2) (12 * (pser (ZMod 16) 2 ^ 4 * pser (ZMod 16) 3 ^ 3 *
          pser (ZMod 16) 6 ^ 2 * Ring.inverse (pentagonalSeries (ZMod 16) ^ 3 *
            pser (ZMod 16) 4 * pser (ZMod 16) 12))) +
        X * expand 2 (NeZero.ne 2) (24 * (pser (ZMod 16) 2 * pser (ZMod 16) 3 ^ 4 *
          pser (ZMod 16) 4 * pser (ZMod 16) 12 *
          Ring.inverse (pentagonalSeries (ZMod 16) ^ 2 * pser (ZMod 16) 6))) := by
    rw [h1210, show 12 * (pser (ZMod 16) 2 ^ 2 * pser (ZMod 16) 6 ^ 2 * pser (ZMod 16) 3 ^ 2 *
          Ring.inverse (pentagonalSeries (ZMod 16) ^ 2)) =
        12 * pser (ZMod 16) 2 ^ 2 * pser (ZMod 16) 6 ^ 2 *
          (pser (ZMod 16) 3 ^ 2 * Ring.inverse (pentagonalSeries (ZMod 16) ^ 2)) by ring,
      hf32, mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 huE, expand_E1 2,
        expand_pser 2 2, expand_pser 2 3, expand_pser 2 4, expand_pser 2 6, expand_pser 2 12,
        Nat.reduceMul]
      exact mul_frac_eq_mul_frac ((((isUnit_pser 2).pow 5).mul (isUnit_pser 8)).mul
        (isUnit_pser 24)) ((((isUnit_pser 2).pow 3).mul (isUnit_pser 8)).mul (isUnit_pser 24))
        (by ring)
    · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 huO, expand_E1 2,
        expand_pser 2 2, expand_pser 2 3, expand_pser 2 4, expand_pser 2 6, expand_pser 2 12,
        Nat.reduceMul]
      exact mul_mul_frac_eq (((isUnit_pser 2).pow 4).mul (isUnit_pser 12))
        (((isUnit_pser 2).pow 2).mul (isUnit_pser 12)) (by ring)
  have h24_8 : (24 : (ZMod 16)⟦X⟧) = 8 := by
    rw [show (24 : (ZMod 16)⟦X⟧) = C 24 from rfl, show (8 : (ZMod 16)⟦X⟧) = C 8 from rfl]
    exact congrArg C (by decide : (24 : ZMod 16) = 8)
  change dissect (12 * 2) (12 * 1 + 10) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_one_of_eq hsplit, h24_8]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 16) 8 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ huO, map_pentagonalSeries_hom, map_pser]
  refine frac_eq_of_eq_mul ((isUnit_E1.pow 2).mul (isUnit_pser 6)) ?_
  calc pser (ZMod 2) 2 * pser (ZMod 2) 3 ^ 4 * pser (ZMod 2) 4 * pser (ZMod 2) 12
      = pser (ZMod 2) 2 * (pser (ZMod 2) 3 ^ 2) ^ 2 * pser (ZMod 2) 2 ^ 2 *
          pser (ZMod 2) 6 ^ 2 := by rw [← pser_sq_zmod2 2, ← pser_sq_zmod2 6]; ring
    _ = pser (ZMod 2) 2 ^ 2 * pser (ZMod 2) 6 ^ 3 * (pser (ZMod 2) 2 * pser (ZMod 2) 6) := by
          rw [pser_sq_zmod2 3]; ring
    _ = _ := by rw [← E1_sq_zmod2]

/-- Congruence Eq. (4.35): `\overline{S_3}(48n + 46) ≡ 0 [MOD 16]`. -/
theorem schurOverpartitionCount_three_fortyEight_add_fortySix_modEq (n : ℕ) :
    schurOverpartitionCount 3 (48 * n + 46) ≡ 0 [MOD 16] := by
  have h := modEq_zero_of_dissect_eq_expand (t := 3) (m := 16) (a := 24) (b := 22) (k := 2) (r := 1)
    (NeZero.ne 2) (by decide) (by decide)
    (g := 8 * (pentagonalSeries (ZMod 16) ^ 2 *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 3))
    (by
      rw [dissect_twentyFour_twentyTwo_schurOverpartitionSeries_three_zmod16]
      simp only [← pser_def, map_mul, map_ofNat, map_pow, expand_E1 2, expand_pser 2 3,
        Nat.reduceMul]) n
  simpa only [show 24 * 2 * n + (24 * 1 + 22) = 48 * n + 46 by ring] using h

/-- Congruence Eq. (4.57) in `(ZMod 12)⟦X⟧`:
`dissect 12 6 (S_3) = 6 f_2^2 f_3^3 f_1^{-1}`. -/
theorem dissect_twelve_six_schurOverpartitionSeries_three_zmod12 :
    dissect 12 6 (schurOverpartitionSeries 3 (ZMod 12)) =
      6 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 12)) ^ 2 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 12)) ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 12))) := by
  rw [dissect_twelve_six_schurOverpartitionSeries_three]; simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 12) 6 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ ((isUnit_E1.pow 11).mul (isUnit_pser 6)),
    map_ringInverse_ps _ isUnit_E1, map_pentagonalSeries_hom, map_pser]
  refine frac_eq_frac ((isUnit_E1.pow 11).mul (isUnit_pser 6)) isUnit_E1 ?_
  calc pser (ZMod 2) 2 ^ 7 * pser (ZMod 2) 3 ^ 5 * pentagonalSeries (ZMod 2)
      = pser (ZMod 2) 2 ^ 2 * pser (ZMod 2) 3 ^ 3 *
          ((pentagonalSeries (ZMod 2) ^ 2) ^ 5 * pentagonalSeries (ZMod 2) *
            pser (ZMod 2) 3 ^ 2) := by rw [E1_sq_zmod2]; ring
    _ = _ := by rw [pser_sq_zmod2 3]; ring

private lemma dissect_twelve_six_s3_zmod12_three_form :
    dissect 12 6 (schurOverpartitionSeries 3 (ZMod 12)) =
      expand 3 (NeZero.ne 3) (6 * (pentagonalSeries (ZMod 12) ^ 2 * pser (ZMod 12) 2 *
          pser (ZMod 12) 3 ^ 2 * Ring.inverse (pser (ZMod 12) 6))) +
        X * expand 3 (NeZero.ne 3) (6 * (pentagonalSeries (ZMod 12) ^ 3 * pser (ZMod 12) 6 ^ 2 *
          Ring.inverse (pser (ZMod 12) 3))) +
        X ^ 2 * expand 3 (NeZero.ne 3) 0 := by
  have h126 := dissect_twelve_six_schurOverpartitionSeries_three_zmod12
  have hpsi3 := ramanujanPsi_dissect_three_eq (ZMod 12)
  rw [ramanujanPsi_eq_euler_ringInverse] at hpsi3
  simp only [← pser_def] at h126 hpsi3
  rw [h126, show 6 * (pser (ZMod 12) 2 ^ 2 * pser (ZMod 12) 3 ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 12))) =
      6 * pser (ZMod 12) 3 ^ 3 * (pser (ZMod 12) 2 ^ 2 *
        Ring.inverse (pentagonalSeries (ZMod 12))) by ring, hpsi3, mul_add, map_zero, mul_zero,
    add_zero]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 3 (isUnit_pser 6), expand_E1 3,
      expand_pser 3 2, expand_pser 3 3, expand_pser 3 6, Nat.reduceMul]
    exact mul_frac_eq_mul_frac ((isUnit_pser 3).mul (isUnit_pser 18)) (isUnit_pser 18) (by ring)
  · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 3 (isUnit_pser 3), expand_E1 3,
      expand_pser 3 3, expand_pser 3 6, Nat.reduceMul]; ring

/-- Congruence Eq. (4.58) in `(ZMod 12)⟦X⟧`: `dissect 36 6 (S_3) = 6 ψ(q) f_1`. -/
theorem dissect_thirtySix_six_schurOverpartitionSeries_three_zmod12 :
    dissect 36 6 (schurOverpartitionSeries 3 (ZMod 12)) =
      6 * (ramanujanPsi (ZMod 12) * pentagonalSeries (ZMod 12)) := by
  change dissect (12 * 3) (12 * 0 + 6) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_three_zero_of_eq
    dissect_twelve_six_s3_zmod12_three_form]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 12) 6 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ (isUnit_pser 6), map_ramanujanPsi_hom,
    map_pentagonalSeries_hom, map_pser]
  refine frac_eq_of_eq_mul (isUnit_pser 6) ?_
  have hpsi : pentagonalSeries (ZMod 2) * ramanujanPsi (ZMod 2) = pser (ZMod 2) 2 ^ 2 := by
    simpa only [← pser_def] using PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := ZMod 2)
  calc pentagonalSeries (ZMod 2) ^ 2 * pser (ZMod 2) 2 * pser (ZMod 2) 3 ^ 2
      = pser (ZMod 2) 2 ^ 2 * pser (ZMod 2) 6 := by rw [E1_sq_zmod2, pser_sq_zmod2 3]; ring
    _ = _ := by rw [← hpsi]; ring

/-- Congruence Eq. (4.59) in `(ZMod 12)⟦X⟧`:
`dissect 36 18 (S_3) = 6 f_2^2 f_3^3 f_1^{-1}`. -/
theorem dissect_thirtySix_eighteen_schurOverpartitionSeries_three_zmod12 :
    dissect 36 18 (schurOverpartitionSeries 3 (ZMod 12)) =
      6 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 12)) ^ 2 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 12)) ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 12))) := by
  change dissect (12 * 3) (12 * 1 + 6) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_three_one_of_eq
    dissect_twelve_six_s3_zmod12_three_form]
  simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 12) 6 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ (isUnit_pser 3),
    map_ringInverse_ps _ isUnit_E1, map_pentagonalSeries_hom, map_pser]
  refine frac_eq_frac (isUnit_pser 3) isUnit_E1 ?_
  calc pentagonalSeries (ZMod 2) ^ 3 * pser (ZMod 2) 6 ^ 2 * pentagonalSeries (ZMod 2)
      = (pentagonalSeries (ZMod 2) ^ 2) ^ 2 * (pser (ZMod 2) 3 ^ 2) ^ 2 := by
          rw [← pser_sq_zmod2 3]; ring
    _ = _ := by rw [E1_sq_zmod2]; ring

/-- Unnumbered congruence after Eq. (4.59): `\overline{S_3}(36n + 30) ≡ 0 [MOD 12]`. -/
theorem schurOverpartitionCount_three_thirtySix_add_thirty_mod12 (n : ℕ) :
    schurOverpartitionCount 3 (36 * n + 30) ≡ 0 [MOD 12] := by
  refine modEq_zero_of_dissect_eq_zero ?_ n
  change dissect (12 * 3) (12 * 2 + 6) _ = 0; rw [← dissect_dissect]
  exact PowerSeries.dissect_three_two_of_eq dissect_twelve_six_s3_zmod12_three_form

/-- Congruence Eq. (4.31):
`\overline{S_3}(3^α (12n + 6)) ≡ \overline{S_3}(12n + 6) [MOD 12]`. -/
theorem schurOverpartitionCount_three_three_pow_twelve_add_six_mod12 (n α : ℕ) :
    schurOverpartitionCount 3 (3 ^ α * (12 * n + 6)) ≡
      schurOverpartitionCount 3 (12 * n + 6) [MOD 12] :=
  modEq_pow_mul_of_dissect_eq (t := 3) (m := 12) (p := 3) (a := 12) (b := 6) (c := 1) rfl
    (dissect_thirtySix_eighteen_schurOverpartitionSeries_three_zmod12.trans
      dissect_twelve_six_schurOverpartitionSeries_three_zmod12.symm) n α

private lemma dissect_twelve_six_s3_zmod12_two_form :
    dissect 12 6 (schurOverpartitionSeries 3 (ZMod 12)) =
      expand 2 (NeZero.ne 2) (6 * (pser (ZMod 12) 2 ^ 3 * pser (ZMod 12) 3 ^ 2 *
          Ring.inverse (pser (ZMod 12) 6))) +
        X * expand 2 (NeZero.ne 2) (6 * (pentagonalSeries (ZMod 12) ^ 2 * pser (ZMod 12) 6 ^ 3 *
          Ring.inverse (pser (ZMod 12) 2))) := by
  have h126 := dissect_twelve_six_schurOverpartitionSeries_three_zmod12
  have h33 := expand_three_pentagonalSeries_cube_mul_inv_dissect_two (ZMod 12)
  simp only [← pser_def] at h126 h33
  rw [h126, show 6 * (pser (ZMod 12) 2 ^ 2 * pser (ZMod 12) 3 ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 12))) =
      6 * pser (ZMod 12) 2 ^ 2 * (pser (ZMod 12) 3 ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 12))) by ring, h33, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 (isUnit_pser 6), expand_pser 2 2,
      expand_pser 2 3, expand_pser 2 6, Nat.reduceMul]
    exact mul_frac_eq_mul_frac (((isUnit_pser 2).pow 2).mul (isUnit_pser 12)) (isUnit_pser 12)
      (by ring)
  · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 (isUnit_pser 2), expand_E1 2,
      expand_pser 2 2, expand_pser 2 6, Nat.reduceMul]; ring

/-- Congruence Eq. (4.62) in `(ZMod 12)⟦X⟧`: `dissect 24 6 (S_3) = 6 f_2^3`. -/
theorem dissect_twentyFour_six_schurOverpartitionSeries_three_zmod12 :
    dissect 24 6 (schurOverpartitionSeries 3 (ZMod 12)) =
      6 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 12)) ^ 3 := by
  change dissect (12 * 2) (12 * 0 + 6) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_zero_of_eq dissect_twelve_six_s3_zmod12_two_form]
  simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 12) 6 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ (isUnit_pser 6), map_pser]
  refine frac_eq_of_eq_mul (isUnit_pser 6) ?_; rw [pser_sq_zmod2 3]

/-- Congruence Eq. (4.63) in `(ZMod 12)⟦X⟧`: `dissect 24 18 (S_3) = 6 f_6^3`. -/
theorem dissect_twentyFour_eighteen_schurOverpartitionSeries_three_zmod12 :
    dissect 24 18 (schurOverpartitionSeries 3 (ZMod 12)) =
      6 * expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 12)) ^ 3 := by
  change dissect (12 * 2) (12 * 1 + 6) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_one_of_eq dissect_twelve_six_s3_zmod12_two_form]
  simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 12) 6 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ (isUnit_pser 2), map_pentagonalSeries_hom,
    map_pser]
  refine frac_eq_of_eq_mul (isUnit_pser 2) ?_; rw [E1_sq_zmod2]; ring

/-- Counterexample showing literal Eq. (4.29) (`96n + 12j + 12`) fails at `n = 1, j = 3`
(`96 * 1 + 12 * 3 + 12 = 144`, where `\overline{S_3}(144) ≡ \overline{S_3}(18) ≡ 2 [MOD 4]`). -/
theorem res23_literal_false :
    ∃ n j : ℕ, 1 ≤ n ∧ 1 ≤ j ∧ j ≤ 5 ∧
      ¬ (schurOverpartitionCount 3 (96 * n + 12 * j + 12) ≡ 0 [MOD 4]) := by
  refine ⟨1, 3, by decide, by decide, by decide, ?_⟩
  have h144 : schurOverpartitionCount 3 144 ≡ schurOverpartitionCount 3 18 [MOD 4] := by
    simpa using schurOverpartitionCount_three_two_pow_two_mul_modEq 9 3
  have h18_mod12 : schurOverpartitionCount 3 18 ≡ 6 [MOD 12] := by
    have hc := congrArg (PowerSeries.coeff 0)
      dissect_twentyFour_eighteen_schurOverpartitionSeries_three_zmod12
    rw [PowerSeries.coeff_dissect, mul_zero, zero_add, coeff_schurOverpartitionSeries,
      show (6 : (ZMod 12)⟦X⟧) = C 6 from rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← pser_def, constantCoeff_pser 6,
      one_pow, mul_one] at hc
    exact (ZMod.natCast_eq_natCast_iff _ _ 12).mp hc
  have h18_mod4 : schurOverpartitionCount 3 18 ≡ 2 [MOD 4] :=
    (h18_mod12.of_dvd (by decide : 4 ∣ 12)).trans (by decide : 6 ≡ 2 [MOD 4])
  intro h0
  exact (by decide : ¬ (2 ≡ 0 [MOD 4]))
    (h18_mod4.symm.trans (h144.symm.trans (by simpa using h0)))

/-- Congruence Eq. (4.64):
`\overline{S_3}(48n + 6) ≡ \overline{S_3}(3^β (48n + 6)) [MOD 12]`. -/
theorem schurOverpartitionCount_three_fortyEight_add_six_three_pow_mod12 (n β : ℕ) :
    schurOverpartitionCount 3 (48 * n + 6) ≡
      schurOverpartitionCount 3 (3 ^ β * (48 * n + 6)) [MOD 12] := by
  have h := schurOverpartitionCount_three_three_pow_twelve_add_six_mod12 (4 * n) β
  simpa only [show 12 * (4 * n) + 6 = 48 * n + 6 by ring] using h.symm

/-- Congruence Eq. (4.33): `\overline{S_3}(48n + 30) ≡ 0 [MOD 12]`. -/
theorem schurOverpartitionCount_three_fortyEight_add_thirty_mod12 (n : ℕ) :
    schurOverpartitionCount 3 (48 * n + 30) ≡ 0 [MOD 12] := by
  have h := modEq_zero_of_dissect_eq_expand (t := 3) (m := 12) (a := 24) (b := 6) (k := 2) (r := 1)
    (NeZero.ne 2) (by decide) (by decide) (g := 6 * pentagonalSeries (ZMod 12) ^ 3)
    (by rw [dissect_twentyFour_six_schurOverpartitionSeries_three_zmod12, map_mul, map_ofNat,
      map_pow]) n
  simpa only [show 24 * 2 * n + (24 * 1 + 6) = 48 * n + 30 by ring] using h

/-- Congruence Eq. (4.34): `\overline{S_3}(48n + 42) ≡ 0 [MOD 12]`. -/
theorem schurOverpartitionCount_three_fortyEight_add_fortyTwo_mod12 (n : ℕ) :
    schurOverpartitionCount 3 (48 * n + 42) ≡ 0 [MOD 12] := by
  have h := modEq_zero_of_dissect_eq_expand (t := 3) (m := 12) (a := 24) (b := 18) (k := 2) (r := 1)
    (NeZero.ne 2) (by decide) (by decide)
    (g := 6 * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 12)) ^ 3)
    (by
      rw [dissect_twentyFour_eighteen_schurOverpartitionSeries_three_zmod12]
      simp only [← pser_def, map_mul, map_ofNat, map_pow, expand_pser 2 3, Nat.reduceMul]) n
  simpa only [show 24 * 2 * n + (24 * 1 + 18) = 48 * n + 42 by ring] using h

/-- Congruence Eq. (4.32): for `1 ≤ i ≤ 5`,
`\overline{S_3}(144n + 24i + 18) ≡ 0 [MOD 12]`. -/
theorem schurOverpartitionCount_three_oneFortyFour_add_mod12 (n i : ℕ)
    (hi1 : 1 ≤ i) (hi5 : i ≤ 5) :
    schurOverpartitionCount 3 (144 * n + 24 * i + 18) ≡ 0 [MOD 12] := by
  have h := modEq_zero_of_dissect_eq_expand (t := 3) (m := 12) (a := 24) (b := 18) (k := 6) (r := i)
    (NeZero.ne 6) (by omega) (by omega) (g := 6 * pentagonalSeries (ZMod 12) ^ 3)
    (by rw [dissect_twentyFour_eighteen_schurOverpartitionSeries_three_zmod12, map_mul, map_ofNat,
      map_pow]) n
  simpa only [show 24 * 6 * n + (24 * i + 18) = 144 * n + 24 * i + 18 by ring] using h

/-- Congruence Eq. (4.65) in `(ZMod 24)⟦X⟧`: `dissect 12 10 (S_3) = 12 f_2 f_6^3`. -/
theorem dissect_twelve_ten_schurOverpartitionSeries_three_zmod24 :
    dissect 12 10 (schurOverpartitionSeries 3 (ZMod 24)) =
      12 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 24)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 24)) ^ 3) := by
  rw [dissect_twelve_ten_schurOverpartitionSeries_three]; simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 24) 12 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ (isUnit_E1.pow 10),
    map_pentagonalSeries_hom, map_pser]
  refine frac_eq_of_eq_mul (isUnit_E1.pow 10) ?_
  calc pser (ZMod 2) 2 ^ 6 * pser (ZMod 2) 3 ^ 2 * pser (ZMod 2) 6 ^ 2
      = pser (ZMod 2) 2 * pser (ZMod 2) 6 ^ 3 * (pentagonalSeries (ZMod 2) ^ 2) ^ 5 := by
          rw [E1_sq_zmod2, pser_sq_zmod2 3]; ring
    _ = _ := by ring

/-- Congruence Eq. (4.36): `\overline{S_3}(24n + 22) ≡ 0 [MOD 24]`. -/
theorem schurOverpartitionCount_three_twentyFour_add_twentyTwo_mod24 (n : ℕ) :
    schurOverpartitionCount 3 (24 * n + 22) ≡ 0 [MOD 24] := by
  have h := modEq_zero_of_dissect_eq_expand (t := 3) (m := 24) (a := 12) (b := 10) (k := 2) (r := 1)
    (NeZero.ne 2) (by decide) (by decide)
    (g := 12 * (pentagonalSeries (ZMod 24) *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 24)) ^ 3))
    (by
      rw [dissect_twelve_ten_schurOverpartitionSeries_three_zmod24]
      simp only [← pser_def, map_mul, map_ofNat, map_pow, expand_E1 2, expand_pser 2 3,
        Nat.reduceMul]) n
  simpa only [show 12 * 2 * n + (12 * 1 + 10) = 24 * n + 22 by ring] using h

/-- Congruence Eq. (4.66) in `(ZMod 24)⟦X⟧`:
`dissect 24 10 (S_3) = 12 f_2 f_3^3 f_1^{-1}`. -/
theorem dissect_twentyFour_ten_schurOverpartitionSeries_three_zmod24 :
    dissect 24 10 (schurOverpartitionSeries 3 (ZMod 24)) =
      12 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 24)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 24)) ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 24))) := by
  change dissect (12 * 2) (12 * 0 + 10) _ = _
  rw [← dissect_dissect, dissect_twelve_ten_schurOverpartitionSeries_three_zmod24,
    show 12 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 24)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 24)) ^ 3) =
      expand 2 (NeZero.ne 2) (12 * (pentagonalSeries (ZMod 24) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 24)) ^ 3)) by
      simp only [← pser_def, map_mul, map_ofNat, map_pow, expand_E1 2, expand_pser 2 3,
        Nat.reduceMul], PowerSeries.dissect_expand_zero]
  simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 24) 12 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ isUnit_E1, map_pentagonalSeries_hom, map_pser]
  symm; refine frac_eq_of_eq_mul isUnit_E1 ?_; rw [← E1_sq_zmod2]; ring

/-- Congruence Eq. (4.67) in `(ZMod 24)⟦X⟧`: `dissect 48 10 (S_3) = 12 ψ(q) f_2`. -/
theorem dissect_fortyEight_ten_schurOverpartitionSeries_three_zmod24 :
    dissect 48 10 (schurOverpartitionSeries 3 (ZMod 24)) =
      12 * (ramanujanPsi (ZMod 24) * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 24))) := by
  have h2410 := dissect_twentyFour_ten_schurOverpartitionSeries_three_zmod24
  have h33 := expand_three_pentagonalSeries_cube_mul_inv_dissect_two (ZMod 24)
  simp only [← pser_def] at h2410 h33 ⊢
  have hu16 := isUnit_E1 (R := ZMod 24) |>.mul (isUnit_pser 6)
  have hsplit : dissect 24 10 (schurOverpartitionSeries 3 (ZMod 24)) =
      expand 2 (NeZero.ne 2) (12 * (pser (ZMod 24) 2 ^ 3 * pser (ZMod 24) 3 ^ 2 *
          Ring.inverse (pentagonalSeries (ZMod 24) * pser (ZMod 24) 6))) +
        X * expand 2 (NeZero.ne 2) (12 * (pentagonalSeries (ZMod 24) * pser (ZMod 24) 6 ^ 3 *
          Ring.inverse (pser (ZMod 24) 2))) := by
    rw [h2410, show 12 * (pser (ZMod 24) 2 * pser (ZMod 24) 3 ^ 3 *
          Ring.inverse (pentagonalSeries (ZMod 24))) =
        12 * pser (ZMod 24) 2 * (pser (ZMod 24) 3 ^ 3 *
          Ring.inverse (pentagonalSeries (ZMod 24))) by ring, h33, mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 hu16, expand_E1 2,
        expand_pser 2 2, expand_pser 2 3, expand_pser 2 6, Nat.reduceMul]
      exact mul_frac_eq_mul_frac (((isUnit_pser 2).pow 2).mul (isUnit_pser 12))
        ((isUnit_pser 2).mul (isUnit_pser 12)) (by ring)
    · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 (isUnit_pser 2), expand_E1 2,
        expand_pser 2 2, expand_pser 2 6, Nat.reduceMul]; ring
  change dissect (24 * 2) (24 * 0 + 10) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_zero_of_eq hsplit]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 24) 12 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ hu16, map_ramanujanPsi_hom,
    map_pentagonalSeries_hom, map_pser]
  refine frac_eq_of_eq_mul (isUnit_E1.mul (isUnit_pser 6)) ?_
  have hpsi : pentagonalSeries (ZMod 2) * ramanujanPsi (ZMod 2) = pser (ZMod 2) 2 ^ 2 := by
    simpa only [← pser_def] using PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := ZMod 2)
  calc pser (ZMod 2) 2 ^ 3 * pser (ZMod 2) 3 ^ 2
      = pser (ZMod 2) 2 ^ 2 * pser (ZMod 2) 2 * pser (ZMod 2) 6 := by rw [pser_sq_zmod2 3]; ring
    _ = _ := by rw [← hpsi]; ring

/-- Congruence Eq. (4.74) in `(ZMod 9)⟦X⟧`:
`dissect 12 6 (S_3) = 6 f_1 f_2 f_3 f_6`. -/
theorem dissect_twelve_six_schurOverpartitionSeries_three_zmod9 :
    dissect 12 6 (schurOverpartitionSeries 3 (ZMod 9)) =
      6 * (pentagonalSeries (ZMod 9) *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 9)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 9)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 9))) := by
  rw [dissect_twelve_six_schurOverpartitionSeries_three]; simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 3 ∣ 9) 6 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ ((isUnit_E1.pow 11).mul (isUnit_pser 6)),
    map_pentagonalSeries_hom, map_pser]
  refine frac_eq_of_eq_mul ((isUnit_E1.pow 11).mul (isUnit_pser 6)) ?_
  calc pser (ZMod 3) 2 ^ 7 * pser (ZMod 3) 3 ^ 5
      = pser (ZMod 3) 2 * (pser (ZMod 3) 2 ^ 3) ^ 2 * pser (ZMod 3) 3 *
          pser (ZMod 3) 3 ^ 4 := by ring
    _ = _ := by rw [pser_cube_zmod3 2, ← E1_cube_zmod3]; ring

/-- Congruence Eq. (4.75) in `(ZMod 9)⟦X⟧`:
`dissect 36 18 (S_3) = -6 f_1 f_2 f_3 f_6`. -/
theorem dissect_thirtySix_eighteen_schurOverpartitionSeries_three_zmod9 :
    dissect 36 18 (schurOverpartitionSeries 3 (ZMod 9)) =
      -6 * (pentagonalSeries (ZMod 9) *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 9)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 9)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 9))) := by
  have h126 := dissect_twelve_six_schurOverpartitionSeries_three_zmod9
  have hf12 := pentagonalSeries_mul_expand_two_dissect_three (ZMod 9)
  simp only [← pser_def] at h126 hf12 ⊢
  have hu0 := isUnit_E1 (R := ZMod 9) |>.mul ((isUnit_pser 6).pow 2)
  have hu2 := (isUnit_pser (R := ZMod 9) 2).mul ((isUnit_pser 3).pow 2)
  have hsplit : dissect 12 6 (schurOverpartitionSeries 3 (ZMod 9)) =
      expand 3 (NeZero.ne 3) (6 * (pentagonalSeries (ZMod 9) * pser (ZMod 9) 2 *
          (pser (ZMod 9) 2 * pser (ZMod 9) 3 ^ 4 *
            Ring.inverse (pentagonalSeries (ZMod 9) * pser (ZMod 9) 6 ^ 2)))) +
        X * expand 3 (NeZero.ne 3) (-6 * (pentagonalSeries (ZMod 9) * pser (ZMod 9) 2 *
          pser (ZMod 9) 3 * pser (ZMod 9) 6)) +
        X ^ 2 * expand 3 (NeZero.ne 3) (-12 * (pentagonalSeries (ZMod 9) * pser (ZMod 9) 2 *
          (pentagonalSeries (ZMod 9) * pser (ZMod 9) 6 ^ 4 *
            Ring.inverse (pser (ZMod 9) 2 * pser (ZMod 9) 3 ^ 2)))) := by
    simp only [map_mul, map_neg, map_ofNat, map_pow, expand_ringInverse 3 hu0,
      expand_ringInverse 3 hu2, expand_E1 3, expand_pser 3 2, expand_pser 3 3, expand_pser 3 6,
      Nat.reduceMul]
    rw [h126, show 6 * (pentagonalSeries (ZMod 9) * pser (ZMod 9) 2 * pser (ZMod 9) 3 *
          pser (ZMod 9) 6) =
        6 * pser (ZMod 9) 3 * pser (ZMod 9) 6 *
          (pentagonalSeries (ZMod 9) * pser (ZMod 9) 2) by ring, hf12]
    ring
  change dissect (12 * 3) (12 * 1 + 6) _ = _; rw [← dissect_dissect]
  exact PowerSeries.dissect_three_one_of_eq hsplit

/-- Congruence Eq. (4.30):
`\overline{S_3}(3^α (12n + 6)) ≡ (-1)^α \overline{S_3}(12n + 6) [ZMOD 9]`. -/
theorem schurOverpartitionCount_three_three_pow_twelve_add_six_mod9 (n α : ℕ) :
    (schurOverpartitionCount 3 (3 ^ α * (12 * n + 6)) : ℤ) ≡
      (-1 : ℤ) ^ α * (schurOverpartitionCount 3 (12 * n + 6) : ℤ) [ZMOD 9] := by
  refine (ZMod.intCast_eq_intCast_iff _ _ 9).mp ?_
  have hstep : ∀ m : ℕ, (schurOverpartitionCount 3 (36 * m + 18) : ZMod 9) =
      -(schurOverpartitionCount 3 (12 * m + 6) : ZMod 9) := fun m ↦ by
    have heq : dissect 36 18 (schurOverpartitionSeries 3 (ZMod 9)) =
        -dissect 12 6 (schurOverpartitionSeries 3 (ZMod 9)) := by
      rw [dissect_thirtySix_eighteen_schurOverpartitionSeries_three_zmod9,
        dissect_twelve_six_schurOverpartitionSeries_three_zmod9]; ring
    have hc := congrArg (PowerSeries.coeff m) heq
    rw [PowerSeries.coeff_dissect, map_neg, PowerSeries.coeff_dissect,
      coeff_schurOverpartitionSeries, coeff_schurOverpartitionSeries] at hc
    exact hc
  induction α generalizing n with
  | zero => simp
  | succ α ih =>
    have ih' := ih (3 * n + 1); push_cast at ih' ⊢
    rw [show 3 ^ (α + 1) * (12 * n + 6) = 3 ^ α * (12 * (3 * n + 1) + 6) by ring, ih',
      show 12 * (3 * n + 1) + 6 = 36 * n + 18 by ring, hstep n, pow_succ']; ring

end Mod8To24Results

/-! ### Tuple Identity Theorem Eq. (4.76) -/

section TupleIdentity

/-- Generating function Eq. (4.77) for `\overline{S_3^2}(n)`:
`f_3^4 f_2^6 f_{12}^2 / (f_1^4 f_4^2 f_6^6)`. -/
theorem schurOverpartitionTupleSeries_three_two (R : Type*) [CommRing R] :
    schurOverpartitionTupleSeries 3 2 R =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 4 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 6) := by
  rw [schurOverpartitionTupleSeries_eq_pow]
  have hs3 := schurOverpartitionSeries_eq_euler_ringInverse (R := R) (t := 3)
    (by decide) (by decide)
  rw [show expand (4 * 3) (by decide) (pentagonalSeries R) =
        expand 12 (NeZero.ne 12) (pentagonalSeries R) by rfl,
      show expand (2 * 3) (by decide) (pentagonalSeries R) =
        expand 6 (NeZero.ne 6) (pentagonalSeries R) by rfl] at hs3
  rw [hs3]; simp only [← pser_def]
  have huA := ((isUnit_E1 (R := R) |>.pow 2).mul (isUnit_pser 4)).mul ((isUnit_pser 6).pow 3)
  have huB :=
    ((isUnit_E1 (R := R) |>.pow 4).mul ((isUnit_pser 4).pow 2)).mul ((isUnit_pser 6).pow 6)
  rw [mul_pow, Ring.inverse_pow]
  exact frac_eq_frac (huA.pow 2) huB (by ring)

/-- Odd `2`-dissection Eq. (4.78) of `\overline{S_3^2}`:
`dissect 2 1 (S_3^2) = 4 f_2^3 f_6^3 (f_1^3 f_3^3)^{-1}`. -/
theorem dissect_two_one_schurOverpartitionTupleSeries_three_two (R : Type*) [CommRing R] :
    dissect 2 1 (schurOverpartitionTupleSeries 3 2 R) =
      4 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        Ring.inverse (pentagonalSeries R ^ 3 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3)) := by
  have hts := schurOverpartitionTupleSeries_three_two R
  have hf34 := expand_three_pentagonalSeries_pow_four_mul_inv_dissect_two R
  simp only [← pser_def] at hts hf34 ⊢
  have hu46 := ((isUnit_pser (R := R) 4).pow 2).mul ((isUnit_pser 6).pow 6)
  have huE0 := (((isUnit_E1 (R := R) |>.pow 4).mul ((isUnit_pser 3).pow 4)).mul
    ((isUnit_pser 4).pow 2)).mul ((isUnit_pser 12).pow 2)
  have huO := (isUnit_E1 (R := R) |>.pow 3).mul ((isUnit_pser 3).pow 3)
  have huE2 := (isUnit_E1 (R := R) |>.pow 2).mul ((isUnit_pser 3).pow 2)
  refine PowerSeries.dissect_two_one_of_eq (g := pser R 2 ^ 6 * pser R 6 ^ 6 *
      Ring.inverse (pentagonalSeries R ^ 4 * pser R 3 ^ 4 * pser R 4 ^ 2 * pser R 12 ^ 2) +
      4 * (X * pser R 4 ^ 2 * pser R 12 ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 2 * pser R 3 ^ 2))) ?_
  have hfac : schurOverpartitionTupleSeries 3 2 R =
      (pser R 2 ^ 6 * pser R 12 ^ 2 * Ring.inverse (pser R 4 ^ 2 * pser R 6 ^ 6)) *
        (pser R 3 ^ 4 * Ring.inverse (pentagonalSeries R ^ 4)) := by
    rw [hts]; symm
    exact div_mul_div_eq_div hu46 (isUnit_E1.pow 4)
      (((isUnit_E1.pow 4).mul ((isUnit_pser 4).pow 2)).mul ((isUnit_pser 6).pow 6)) (by ring)
  rw [hfac, hf34, mul_add, mul_add, map_add, add_right_comm]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp only [map_mul, map_pow, expand_ringInverse 2 huE0, expand_E1 2, expand_pser 2 2,
      expand_pser 2 3, expand_pser 2 4, expand_pser 2 6, expand_pser 2 12, Nat.reduceMul]
    exact div_mul_div_eq_div hu46
      ((((isUnit_pser 2).pow 10).mul ((isUnit_pser 8).pow 2)).mul ((isUnit_pser 24).pow 2))
      (((((isUnit_pser 2).pow 4).mul ((isUnit_pser 6).pow 4)).mul ((isUnit_pser 8).pow 2)).mul
        ((isUnit_pser 24).pow 2)) (by ring)
  · simp only [map_mul, map_ofNat, map_pow, PowerSeries.expand_X, expand_ringInverse 2 huE2,
      expand_E1 2, expand_pser 2 3, expand_pser 2 4, expand_pser 2 12, Nat.reduceMul]
    exact frac_mul_scalar_frac hu46 (((isUnit_pser 2).pow 8).mul ((isUnit_pser 12).pow 2))
      (((isUnit_pser 2).pow 2).mul ((isUnit_pser 6).pow 2)) (by ring)
  · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 huO, expand_E1 2,
      expand_pser 2 2, expand_pser 2 3, expand_pser 2 6, Nat.reduceMul]
    exact frac_mul_scalar_frac_X hu46 ((isUnit_pser 2).pow 9)
      (((isUnit_pser 2).pow 3).mul ((isUnit_pser 6).pow 3)) (by ring)

/-- Theorem Eq. (4.76): `\overline{S_3^2}(2n + 1) = 2 \overline{S_3}(4n + 2)` for all `n`. -/
theorem schurOverpartitionTupleCount_three_two_two_mul_add_one (n : ℕ) :
    schurOverpartitionTupleCount 3 2 (2 * n + 1) = 2 * schurOverpartitionCount 3 (4 * n + 2) := by
  have heq : dissect 2 1 (schurOverpartitionTupleSeries 3 2 ℤ) =
      2 * dissect 4 2 (schurOverpartitionSeries 3 ℤ) := by
    rw [dissect_two_one_schurOverpartitionTupleSeries_three_two,
      dissect_four_two_schurOverpartitionSeries_three]; ring
  have hc := congrArg (PowerSeries.coeff n) heq
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionTupleSeries,
    show (2 : ℤ⟦X⟧) = C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_dissect,
    coeff_schurOverpartitionSeries] at hc
  exact_mod_cast hc

end TupleIdentity

end Papers.arxiv_2508_16346
