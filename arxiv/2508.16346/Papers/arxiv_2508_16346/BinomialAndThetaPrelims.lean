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

public import Papers.arxiv_2508_16346.GeneratingSeries

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic

/-!
# Binomial Congruences and Quadratic Theta Identities

Formalization of the binomial congruence Eq. (2.5) (`map_expand_pentagonalSeries_pow_eq_zmod`,
`expand_pentagonalSeries_pow_modEq_zmod`, and its `ZMod` specializations), elementary `Ring.inverse`
and `expand`/`rescale` identities, and the two-dimensional triangular/quadratic series identities
(`ramanujanPsi_mul_expand_three_ramanujanPsi`,
`ramanujanPsi_mul_expand_three_pentagonalSeries_cube`,
`expand_three_ramanujanPsi_mul_pentagonalSeries_cube`) supporting the `2`- and `3`-dissections in
Section 2 of K. C. Ajeyakashi, H. S. Sumanth Bharadwaj, and S. Chandankumar,
*Extending Recent Congruence Results on $t$-Schur Overpartitions* (`arXiv:2508.16346v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_16346.map_expand_pentagonalSeries_pow_eq_zmod`,
  `Papers.arxiv_2508_16346.expand_pentagonalSeries_pow_modEq_zmod`,
  `Papers.arxiv_2508_16346.zsmul_map_eq_zmod_mul`,
  `Papers.arxiv_2508_16346.map_expand_pentagonalSeries_two_zmod2`,
  `Papers.arxiv_2508_16346.map_expand_pentagonalSeries_two_sq_zmod4`,
  `Papers.arxiv_2508_16346.map_expand_pentagonalSeries_two_pow4_zmod8`,
  `Papers.arxiv_2508_16346.map_expand_pentagonalSeries_two_pow8_zmod16`,
  `Papers.arxiv_2508_16346.map_expand_pentagonalSeries_two_pow16_zmod32`,
  `Papers.arxiv_2508_16346.map_expand_pentagonalSeries_three_zmod3`,
  `Papers.arxiv_2508_16346.map_expand_pentagonalSeries_three_cube_zmod9`,
  `Papers.arxiv_2508_16346.three_smul_expand_pentagonalSeries_zmod12`,
  `Papers.arxiv_2508_16346.three_smul_expand_pentagonalSeries_zmod24`.
- `Papers.arxiv_2508_16346.map_pentagonalSeries_hom`,
  `Papers.arxiv_2508_16346.map_ringInverse_of_isUnit`,
  `Papers.arxiv_2508_16346.expand_expand_eq'`,
  `Papers.arxiv_2508_16346.expand_mul_comm'`,
  `Papers.arxiv_2508_16346.rescale_neg_one_expand_even`,
  `Papers.arxiv_2508_16346.mul_ringInverse_eq_add_ringInverse`,
  `Papers.arxiv_2508_16346.ringInverse_eq_add_ringInverse`,
  `Papers.arxiv_2508_16346.isUnit_expand_E`,
  `Papers.arxiv_2508_16346.isUnit_expand_E_pow`.
- `Papers.arxiv_2508_16346.rescale_neg_one_pentagonalSeries_mul`,
  `Papers.arxiv_2508_16346.rescale_neg_one_expand_odd_mul`,
  `Papers.arxiv_2508_16346.rescale_neg_one_ramanujanPhi_mul_expand_two`,
  `Papers.arxiv_2508_16346.ramanujanPsi_mul_expand_three_ramanujanPsi`,
  `Papers.arxiv_2508_16346.ramanujanPsi_mul_expand_three_pentagonalSeries_cube`,
  `Papers.arxiv_2508_16346.expand_three_ramanujanPsi_mul_pentagonalSeries_cube`.

## Source correspondence

- `t-_Schur_Overpartions.tex`, Section 2 (`Preliminaries`,
  lines 182–187 Eq. (2.5) and theta-function prerequisites for Eq. (2.6)–Eq. (2.14)).

## Formalization Notes

- Section 2 proof prose (`t-_Schur_Overpartions.tex`, line 222) prints
  $(-q; -q)_\infty = f_2^3 / (f_1 f_4^4)$ instead of $f_2^3 / (f_1 f_4)$; the true identity
  `f_1(-X) * f_1(X) * f_4(X) = f_2(X)^3` is proved in `rescale_neg_one_pentagonalSeries_mul`.
-/

public section

open PowerSeries (X C expand rescale dissect pentagonalSeries ramanujanPhi ramanujanPsi
  jacobiCubeSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2508_16346

/-! ### Power Series Homomorphism, Expansion, and `Ring.inverse` Helpers -/

section SeriesAlgebra

/-- Mapping `pentagonalSeries R` along a ring homomorphism `R →+* S` yields `pentagonalSeries S`. -/
theorem map_pentagonalSeries_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero R hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma map_ramanujanPhi_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (ramanujanPhi R) = ramanujanPhi S := by
  ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_ramanujanPhi, PowerSeries.coeff_ramanujanPhi]
  split_ifs <;> simp [map_ofNat]

private lemma map_ramanujanPsi_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (ramanujanPsi R) = ramanujanPsi S := by
  ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_ramanujanPsi, PowerSeries.coeff_ramanujanPsi]
  dsimp only; split_ifs <;> simp

private lemma map_rescale_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R)
    (φ : R⟦X⟧) : PowerSeries.map f (rescale a φ) = rescale (f a) (PowerSeries.map f φ) := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    PowerSeries.coeff_map, map_mul, map_pow]

/-- Ring homomorphisms preserve `Ring.inverse` on units. -/
theorem map_ringInverse_of_isUnit {A B F : Type*} [Ring A] [Ring B] [FunLike F A B]
    [RingHomClass F A B] (f : F) {u : A} (hu : IsUnit u) :
    f (Ring.inverse u) = Ring.inverse (f u) := by
  have huB : IsUnit (f u) := hu.map f
  calc f (Ring.inverse u)
      = f (Ring.inverse u) * (f u * Ring.inverse (f u)) := by
          rw [Ring.mul_inverse_cancel _ huB, mul_one]
    _ = f (Ring.inverse u * u) * Ring.inverse (f u) := by rw [← mul_assoc, ← map_mul]
    _ = Ring.inverse (f u) := by rw [Ring.inverse_mul_cancel _ hu, map_one, one_mul]

/-- Composition `expand p (expand q f) = expand (p * q) f`. -/
theorem expand_expand_eq' {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) : expand p hp (expand q hq f) = expand (p * q) (mul_ne_zero hp hq) f := by
  ext n; by_cases h : p * q ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_expand_mul, mul_assoc, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h]; by_cases hp' : p ∣ n
    · obtain ⟨r, rfl⟩ := hp'; rw [PowerSeries.coeff_expand_mul]
      exact PowerSeries.coeff_expand_of_not_dvd q hq f fun ⟨k, hk⟩ ↦ h ⟨k, by rw [hk, mul_assoc]⟩
    · exact PowerSeries.coeff_expand_of_not_dvd p hp _ hp'

/-- Commutativity `expand p (expand q f) = expand (q * p) f`. -/
theorem expand_mul_comm' {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) : expand p hp (expand q hq f) = expand (q * p) (mul_ne_zero hq hp) f := by
  rw [expand_expand_eq']; have h : p * q = q * p := mul_comm p q
  generalize mul_ne_zero hp hq = h1; generalize mul_ne_zero hq hp = h2
  revert h1 h2; rw [h]; intro h1 h2; rfl

/-- Rescaling by `-1` fixes even expansions `expand m f`. -/
theorem rescale_neg_one_expand_even {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0)
    (heven : Even m) (f : R⟦X⟧) : rescale (-1 : R) (expand m hm f) = expand m hm f := by
  ext n; rw [PowerSeries.coeff_rescale]
  by_cases hd : m ∣ n
  · obtain ⟨k, rfl⟩ := hd; rw [PowerSeries.coeff_expand_mul]
    have he : Even (m * k) := heven.mul_right k
    rw [he.neg_one_pow, one_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd m hm f hd, mul_zero]

private lemma eq_ringInverse_of_mul_eq {R : Type*} [CommRing R] {a b c : R⟦X⟧}
    (hb : IsUnit b) (h : a * b = c) : a = c * Ring.inverse b := by
  calc a = a * (b * Ring.inverse b) := by rw [Ring.mul_inverse_cancel _ hb, mul_one]
    _ = (a * b) * Ring.inverse b := (mul_assoc a b _).symm
    _ = c * Ring.inverse b := by rw [h]

/-- Cross-multiplication criterion
`N * Ring.inverse U = A * Ring.inverse B + C * Ring.inverse D`. -/
theorem mul_ringInverse_eq_add_ringInverse {R : Type*} [CommRing R] {N U A B C D : R⟦X⟧}
    (hU : IsUnit U) (hB : IsUnit B) (hD : IsUnit D)
    (h : N * (B * D) = U * (A * D + C * B)) :
    N * Ring.inverse U = A * Ring.inverse B + C * Ring.inverse D := by
  refine (hU.mul (hB.mul hD)).mul_right_cancel ?_
  calc N * Ring.inverse U * (U * (B * D))
      = N * (B * D) * (Ring.inverse U * U) := by ring
    _ = U * (A * D + C * B) := by rw [h, Ring.inverse_mul_cancel _ hU, mul_one]
    _ = U * (A * (Ring.inverse B * B) * D + C * (Ring.inverse D * D) * B) := by
          rw [Ring.inverse_mul_cancel _ hB, Ring.inverse_mul_cancel _ hD]; ring
    _ = (A * Ring.inverse B + C * Ring.inverse D) * (U * (B * D)) := by ring

/-- Cross-multiplication criterion `Ring.inverse U = A * Ring.inverse B + C * Ring.inverse D`. -/
theorem ringInverse_eq_add_ringInverse {R : Type*} [CommRing R] {U A B C D : R⟦X⟧}
    (hU : IsUnit U) (hB : IsUnit B) (hD : IsUnit D)
    (h : B * D = U * (A * D + C * B)) :
    Ring.inverse U = A * Ring.inverse B + C * Ring.inverse D := by
  simpa using mul_ringInverse_eq_add_ringInverse (N := 1) hU hB hD (by simpa using h)

private lemma lift_int_eq {R : Type*} [CommRing R] {f g : ℤ⟦X⟧} (h : f = g) :
    PowerSeries.map (Int.castRingHom R) f = PowerSeries.map (Int.castRingHom R) g :=
  congrArg _ h

/-- Unit certificate for `expand k (pentagonalSeries R)`. -/
theorem isUnit_expand_E {R : Type*} [CommRing R] (k : ℕ) [NeZero k] :
    IsUnit (expand k (NeZero.ne k) (pentagonalSeries R)) :=
  PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne k)

/-- Unit certificate for `expand k (pentagonalSeries R) ^ m`. -/
theorem isUnit_expand_E_pow {R : Type*} [CommRing R] (k m : ℕ) [NeZero k] :
    IsUnit (expand k (NeZero.ne k) (pentagonalSeries R) ^ m) :=
  (isUnit_expand_E (R := R) k).pow m

end SeriesAlgebra

/-! ### Binomial Congruence (Eq. (2.5), Section 2) -/

section BinomialCongruence

private lemma zmod_pow_prime_eq_expand {p : ℕ} [Fact (Nat.Prime p)] (F : (ZMod p)⟦X⟧) :
    F ^ p = expand p (Fact.out : Nat.Prime p).ne_zero F := by
  have hp : Nat.Prime p := Fact.out
  have hchar : CharP (ZMod p)⟦X⟧ p :=
    (RingHom.charP_iff (PowerSeries.C (R := ZMod p)) PowerSeries.C_injective p).mp inferInstance
  ext n
  have hdvd : (X : (ZMod p)⟦X⟧) ^ (n + 1) ∣ F - (F.trunc (n + 1) : (ZMod p)⟦X⟧) := by
    rw [PowerSeries.X_pow_dvd_iff]; intro k hk
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hk, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  have hF : F = (F.trunc (n + 1) : (ZMod p)⟦X⟧) + X ^ (n + 1) * Q := by rw [← hQ]; ring
  have hpow : F ^ p = (F.trunc (n + 1) : (ZMod p)⟦X⟧) ^ p +
      X ^ (p * (n + 1)) * Q ^ p := by
    calc F ^ p = ((F.trunc (n + 1) : (ZMod p)⟦X⟧) + X ^ (n + 1) * Q) ^ p := by rw [← hF]
      _ = (F.trunc (n + 1) : (ZMod p)⟦X⟧) ^ p + X ^ (p * (n + 1)) * Q ^ p := by
        rw [add_pow_char, mul_pow, ← pow_mul, mul_comm (n + 1) p]
  have hlt : n < p * (n + 1) := by nlinarith [hp.two_le]
  have hzero : PowerSeries.coeff n ((X : (ZMod p)⟦X⟧) ^ (p * (n + 1)) * Q ^ p) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have htrunc_pow : ((F.trunc (n + 1) : (ZMod p)⟦X⟧) ^ p) =
      ((F.trunc (n + 1) ^ p : Polynomial (ZMod p)) : (ZMod p)⟦X⟧) := by
    rw [Polynomial.coe_pow]
  have hpoly_frob : ∀ P : Polynomial (ZMod p), P ^ p = Polynomial.expand (ZMod p) p P := by
    intro P; induction P using Polynomial.induction_on' with
    | add P Q ihP ihQ => rw [add_pow_char, map_add, ihP, ihQ]
    | monomial i a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← Polynomial.C_pow, ZMod.pow_card,
        ← pow_mul, mul_comm i p, map_mul, Polynomial.expand_C, map_pow, Polynomial.expand_X,
        ← pow_mul]
  rw [hpow, map_add, hzero, add_zero, htrunc_pow, hpoly_frob]
  by_cases hpn : p ∣ n
  · obtain ⟨k, rfl⟩ := hpn
    rw [PowerSeries.coeff_expand_mul, Polynomial.coeff_coe, Polynomial.coeff_expand hp.pos,
      ite_eq_left (dvd_mul_right p k), Nat.mul_div_cancel_left k hp.pos,
      PowerSeries.coeff_trunc, ite_eq_left (by nlinarith [hp.two_le])]
  · rw [PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero F hpn, Polynomial.coeff_coe,
      Polynomial.coeff_expand hp.pos, ite_eq_right hpn]

private lemma zmod_prime_pow_lift {p l : ℕ} (hl : 1 ≤ l) {A B : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom (ZMod (p ^ l))) A =
      PowerSeries.map (Int.castRingHom (ZMod (p ^ l))) B) :
    PowerSeries.map (Int.castRingHom (ZMod (p ^ (l + 1)))) (A ^ p) =
      PowerSeries.map (Int.castRingHom (ZMod (p ^ (l + 1)))) (B ^ p) := by
  have hdvd : ∀ n : ℕ, ((p ^ l : ℕ) : ℤ) ∣ (A - B).coeff n := fun n ↦ by
    have hn := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ← sub_eq_zero, ← map_sub] at hn
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
  choose g hg using hdvd
  have hAB : A = B + C ((p ^ l : ℕ) : ℤ) * PowerSeries.mk g := by
    ext n; have h1 := hg n; rw [map_sub] at h1
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]; linarith
  rw [hAB, add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one, add_comm _ (B ^ p), map_add, map_sum, Finset.sum_eq_zero, add_zero]
  intro k hk; rw [Finset.mem_range] at hk
  rcases eq_or_lt_of_le (by omega : 1 ≤ p - k) with h1eq | h1gt
  · obtain rfl : k = p - 1 := by omega
    rw [show p - (p - 1) = 1 by omega, pow_one,
      Nat.choose_symm (by omega : 1 ≤ p), Nat.choose_one_right, map_mul, map_mul, map_mul,
      PowerSeries.map_C]
    have hpC : (PowerSeries.map (Int.castRingHom (ZMod (p ^ (l + 1))))) (p : ℤ⟦X⟧) =
        C ((Int.castRingHom (ZMod (p ^ (l + 1)))) (p : ℤ)) := by ext n; simp
    have hz : (C ((Int.castRingHom (ZMod (p ^ (l + 1)))) ((p ^ (l + 1) : ℕ) : ℤ)) :
        (ZMod (p ^ (l + 1)))⟦X⟧) = 0 := by rw [map_natCast, ZMod.natCast_self, map_zero]
    have hpow : ((p ^ l : ℕ) : ℤ) * (p : ℤ) = ((p ^ (l + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [hpC]
    calc _ = (C ((Int.castRingHom (ZMod (p ^ (l + 1)))) ((p ^ l : ℕ) : ℤ)) *
              C ((Int.castRingHom (ZMod (p ^ (l + 1)))) (p : ℤ))) *
            ((PowerSeries.map (Int.castRingHom (ZMod (p ^ (l + 1))))) (B ^ (p - 1)) *
              (PowerSeries.map (Int.castRingHom (ZMod (p ^ (l + 1))))) (PowerSeries.mk g)) := by
            ring
      _ = 0 := by
          rw [← PowerSeries.map_C, ← PowerSeries.map_C, ← map_mul, ← map_mul, hpow,
            PowerSeries.map_C, hz, zero_mul]
  · have hdiv : p ^ (l + 1) ∣ (p ^ l) ^ (p - k) := by
      rw [← pow_mul]; exact pow_dvd_pow p (by nlinarith)
    have hz : (Int.castRingHom (ZMod (p ^ (l + 1)))) (((p ^ l : ℕ) : ℤ) ^ (p - k)) = 0 := by
      rw [← Nat.cast_pow]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (l + 1))).mpr (by exact_mod_cast hdiv)
    rw [mul_pow, ← map_pow, map_mul, map_mul, map_mul, PowerSeries.map_C, hz, map_zero,
      zero_mul, mul_zero, zero_mul]

/-- Binomial congruence Eq. (2.5) in `(ZMod (p ^ l))⟦X⟧`: for any prime `p`, `l ≥ 1`, and
`m ≥ 1`, `E(X^{pm})^{p^{l-1}} = E(X^m)^{p^l}` modulo `p^l`. -/
theorem map_expand_pentagonalSeries_pow_eq_zmod {p : ℕ} [Fact (Nat.Prime p)] {l m : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) :
    PowerSeries.map (Int.castRingHom (ZMod (p ^ l)))
        (expand (p * m) (Nat.mul_ne_zero (Fact.out : Nat.Prime p).ne_zero (by omega))
          (pentagonalSeries ℤ) ^ (p ^ (l - 1))) =
      PowerSeries.map (Int.castRingHom (ZMod (p ^ l)))
        (expand m (by omega) (pentagonalSeries ℤ) ^ (p ^ l)) := by
  induction l, hl using Nat.le_induction with
  | base =>
    simp only [tsub_self, pow_zero, pow_one, map_pow, PowerSeries.map_expand,
      map_pentagonalSeries_hom]
    symm; rw [pow_one, zmod_pow_prime_eq_expand, expand_expand_eq']
  | succ l hl ih =>
    have hstep := zmod_prime_pow_lift hl ih
    rw [← pow_mul, ← pow_succ, ← pow_mul, ← pow_succ] at hstep
    rwa [show l + 1 - 1 = l - 1 + 1 by omega]

/-- Coefficient-level binomial congruence Eq. (2.5) over `ℤ`: for any prime `p`, `l ≥ 1`,
`m ≥ 1`, and `n : ℕ`, `[X^n] E(X^{pm})^{p^{l-1}} ≡ [X^n] E(X^m)^{p^l} [ZMOD p^l]`. -/
theorem expand_pentagonalSeries_pow_modEq_zmod {p : ℕ} [Fact (Nat.Prime p)] {l m : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (n : ℕ) :
    ((expand (p * m) (Nat.mul_ne_zero (Fact.out : Nat.Prime p).ne_zero (by omega))
        (pentagonalSeries ℤ) ^ (p ^ (l - 1))).coeff n) ≡
      ((expand m (by omega) (pentagonalSeries ℤ) ^ (p ^ l)).coeff n) [ZMOD (p ^ l : ℤ)] := by
  have h := congrArg (PowerSeries.coeff n) (map_expand_pentagonalSeries_pow_eq_zmod (p := p) hl hm)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ← sub_eq_zero, ← map_sub] at h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ l)).mp h
  push_cast at hd
  exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hd)

/-- Scaling helper for `ZMod` congruences: if `f ≡ g (mod b)` then `a • f ≡ a • g (mod a * b)`. -/
theorem zsmul_map_eq_zmod_mul {a b : ℕ} {f g : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom (ZMod b)) f =
      PowerSeries.map (Int.castRingHom (ZMod b)) g) :
    PowerSeries.map (Int.castRingHom (ZMod (a * b))) ((a : ℤ) • f) =
      PowerSeries.map (Int.castRingHom (ZMod (a * b))) ((a : ℤ) • g) := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ← sub_eq_zero, ← map_sub] at hn
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mp hn
  have h1 : (PowerSeries.coeff n) ((a : ℤ) • f) - (PowerSeries.coeff n) ((a : ℤ) • g) =
      (a : ℤ) * ((PowerSeries.coeff n) f - (PowerSeries.coeff n) g) := by
    simp [zsmul_eq_mul, mul_sub]
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ← sub_eq_zero, ← map_sub, h1]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (a * b)).mpr ⟨q, ?_⟩
  push_cast; rw [hq]; ring

/-- Specialization `E(X^{2m}) = E(X^m)^2` in `(ZMod 2)⟦X⟧`. -/
theorem map_expand_pentagonalSeries_two_zmod2 {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.map (Int.castRingHom (ZMod 2))
        (expand (2 * m) (by omega) (pentagonalSeries ℤ)) =
      PowerSeries.map (Int.castRingHom (ZMod 2))
        (expand m (by omega) (pentagonalSeries ℤ) ^ 2) := by
  simpa using map_expand_pentagonalSeries_pow_eq_zmod (p := 2) (l := 1) le_rfl hm

/-- Specialization `E(X^{2m})^2 = E(X^m)^4` in `(ZMod 4)⟦X⟧`. -/
theorem map_expand_pentagonalSeries_two_sq_zmod4 {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.map (Int.castRingHom (ZMod 4))
        (expand (2 * m) (by omega) (pentagonalSeries ℤ) ^ 2) =
      PowerSeries.map (Int.castRingHom (ZMod 4))
        (expand m (by omega) (pentagonalSeries ℤ) ^ 4) := by
  simpa using map_expand_pentagonalSeries_pow_eq_zmod (p := 2) (l := 2) (by decide) hm

/-- Specialization `E(X^{2m})^4 = E(X^m)^8` in `(ZMod 8)⟦X⟧`. -/
theorem map_expand_pentagonalSeries_two_pow4_zmod8 {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.map (Int.castRingHom (ZMod 8))
        (expand (2 * m) (by omega) (pentagonalSeries ℤ) ^ 4) =
      PowerSeries.map (Int.castRingHom (ZMod 8))
        (expand m (by omega) (pentagonalSeries ℤ) ^ 8) := by
  simpa using map_expand_pentagonalSeries_pow_eq_zmod (p := 2) (l := 3) (by decide) hm

/-- Specialization `E(X^{2m})^8 = E(X^m)^{16}` in `(ZMod 16)⟦X⟧`. -/
theorem map_expand_pentagonalSeries_two_pow8_zmod16 {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.map (Int.castRingHom (ZMod 16))
        (expand (2 * m) (by omega) (pentagonalSeries ℤ) ^ 8) =
      PowerSeries.map (Int.castRingHom (ZMod 16))
        (expand m (by omega) (pentagonalSeries ℤ) ^ 16) := by
  simpa using map_expand_pentagonalSeries_pow_eq_zmod (p := 2) (l := 4) (by decide) hm

/-- Specialization `E(X^{2m})^{16} = E(X^m)^{32}` in `(ZMod 32)⟦X⟧`. -/
theorem map_expand_pentagonalSeries_two_pow16_zmod32 {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.map (Int.castRingHom (ZMod 32))
        (expand (2 * m) (by omega) (pentagonalSeries ℤ) ^ 16) =
      PowerSeries.map (Int.castRingHom (ZMod 32))
        (expand m (by omega) (pentagonalSeries ℤ) ^ 32) := by
  simpa using map_expand_pentagonalSeries_pow_eq_zmod (p := 2) (l := 5) (by decide) hm

/-- Specialization `E(X^{3m}) = E(X^m)^3` in `(ZMod 3)⟦X⟧`. -/
theorem map_expand_pentagonalSeries_three_zmod3 {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.map (Int.castRingHom (ZMod 3))
        (expand (3 * m) (by omega) (pentagonalSeries ℤ)) =
      PowerSeries.map (Int.castRingHom (ZMod 3))
        (expand m (by omega) (pentagonalSeries ℤ) ^ 3) := by
  simpa using map_expand_pentagonalSeries_pow_eq_zmod (p := 3) (l := 1) le_rfl hm

/-- Specialization `E(X^{3m})^3 = E(X^m)^9` in `(ZMod 9)⟦X⟧`. -/
theorem map_expand_pentagonalSeries_three_cube_zmod9 {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.map (Int.castRingHom (ZMod 9))
        (expand (3 * m) (by omega) (pentagonalSeries ℤ) ^ 3) =
      PowerSeries.map (Int.castRingHom (ZMod 9))
        (expand m (by omega) (pentagonalSeries ℤ) ^ 9) := by
  simpa using map_expand_pentagonalSeries_pow_eq_zmod (p := 3) (l := 2) (by decide) hm

/-- Specialization `3 • E(X^{2m})^2 = 3 • E(X^m)^4` in `(ZMod 12)⟦X⟧`. -/
theorem three_smul_expand_pentagonalSeries_zmod12 {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.map (Int.castRingHom (ZMod 12))
        ((3 : ℤ) • expand (2 * m) (by omega) (pentagonalSeries ℤ) ^ 2) =
      PowerSeries.map (Int.castRingHom (ZMod 12))
        ((3 : ℤ) • expand m (by omega) (pentagonalSeries ℤ) ^ 4) :=
  zsmul_map_eq_zmod_mul (a := 3) (b := 4) (map_expand_pentagonalSeries_two_sq_zmod4 hm)

/-- Specialization `3 • E(X^{2m})^4 = 3 • E(X^m)^8` in `(ZMod 24)⟦X⟧`. -/
theorem three_smul_expand_pentagonalSeries_zmod24 {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.map (Int.castRingHom (ZMod 24))
        ((3 : ℤ) • expand (2 * m) (by omega) (pentagonalSeries ℤ) ^ 4) =
      PowerSeries.map (Int.castRingHom (ZMod 24))
        ((3 : ℤ) • expand m (by omega) (pentagonalSeries ℤ) ^ 8) :=
  zsmul_map_eq_zmod_mul (a := 3) (b := 8) (map_expand_pentagonalSeries_two_pow4_zmod8 hm)

end BinomialCongruence

/-! ### Alternating Product and Two-Dimensional Quadratic Theta Identities -/

section ThetaIdentities

/-- Euler's alternating pentagonal identity `f_1(-X) * f_1(X) * f_4(X) = f_2(X)^3`. -/
theorem rescale_neg_one_pentagonalSeries_mul (R : Type*) [CommRing R] :
    rescale (-1 : R) (pentagonalSeries R) * pentagonalSeries R *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set E4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  have h1 := PowerSeries.tprod_one_add_odd_mul_expand_two (R := R)
  have h2 := PowerSeries.tprod_one_sub_odd_mul_expand_two (R := R)
  have h3 := PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd (R := R)
  have h4 := PowerSeries.tprod_one_sub_four_add_two_mul_expand_four (R := R)
  calc rescale (-1 : R) (pentagonalSeries R) * pentagonalSeries R * E4
      = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) * E2) *
          ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * E2) * E4 := by
          rw [← h1]; congr 2; exact h2.symm
    _ = (((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)))) * E4) * E2 ^ 2 := by ring
    _ = E2 ^ 3 := by rw [h3, h4]; ring

private lemma rescale_neg_one_expand_odd {R : Type*} [CommRing R] {k : ℕ} (hk : Odd k)
    (hk0 : k ≠ 0) (f : R⟦X⟧) :
    rescale (-1 : R) (expand k hk0 f) = expand k hk0 (rescale (-1 : R) f) := by
  ext n; rw [PowerSeries.coeff_rescale]
  by_cases hd : k ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale]
    congr 1; rw [pow_mul, hk.neg_one_pow]
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk0 _ hd,
      PowerSeries.coeff_expand_of_not_dvd k hk0 _ hd, mul_zero]

/-- Alternating odd-index Euler-product identity `f_k(-X) * f_k(X) * f_{4k}(X) = f_{2k}(X)^3` for
odd `k ≥ 1`. -/
theorem rescale_neg_one_expand_odd_mul {R : Type*} [CommRing R] {k : ℕ} (hk : Odd k)
    (hk0 : k ≠ 0) :
    rescale (-1 : R) (expand k hk0 (pentagonalSeries R)) *
        expand k hk0 (pentagonalSeries R) *
        expand (4 * k) (mul_ne_zero (NeZero.ne 4) hk0) (pentagonalSeries R) =
      expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk0) (pentagonalSeries R) ^ 3 := by
  have h := congrArg (expand k hk0) (rescale_neg_one_pentagonalSeries_mul R)
  rw [map_mul, map_mul, map_pow, ← rescale_neg_one_expand_odd hk hk0,
    expand_mul_comm' hk0 (NeZero.ne 4), expand_mul_comm' hk0 (NeZero.ne 2)] at h
  exact h

/-- Gauss's alternating theta-pentagonal relation `φ(-X) * f_2(X) = f_1(X)^2`. -/
theorem rescale_neg_one_ramanujanPhi_mul_expand_two (R : Type*) [CommRing R] :
    rescale (-1 : R) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R ^ 2 := by
  set E1 := pentagonalSeries R
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set E4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  have hphi := congrArg (rescale (-1 : R))
    (PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R))
  rw [map_mul, map_mul, map_pow, map_pow, map_pow,
    rescale_neg_one_expand_even (NeZero.ne 4) ⟨2, rfl⟩,
    rescale_neg_one_expand_even (NeZero.ne 2) ⟨1, rfl⟩] at hphi
  have halt := rescale_neg_one_pentagonalSeries_mul R
  have hmul : (rescale (-1 : R) (ramanujanPhi R) * E2) * (E2 ^ 5 * E4 ^ 2) =
      E1 ^ 2 * (E2 ^ 5 * E4 ^ 2) := by
    calc (rescale (-1 : R) (ramanujanPhi R) * E2) * (E2 ^ 5 * E4 ^ 2)
        = (rescale (-1 : R) (ramanujanPhi R) * rescale (-1 : R) E1 ^ 2 * E4 ^ 2) *
            (E1 ^ 2 * E4 ^ 2) := by
            have halt2 := congrArg (· ^ 2) halt
            dsimp only [E1, E2, E4] at halt2 ⊢
            calc (rescale (-1 : R) (ramanujanPhi R) * E2) * (E2 ^ 5 * E4 ^ 2)
                = rescale (-1 : R) (ramanujanPhi R) * (E2 ^ 3) ^ 2 * E4 ^ 2 := by ring
              _ = rescale (-1 : R) (ramanujanPhi R) *
                    (rescale (-1 : R) E1 * E1 * E4) ^ 2 * E4 ^ 2 := by rw [← halt2]
              _ = _ := by ring
      _ = E2 ^ 5 * E1 ^ 2 * E4 ^ 2 := by rw [hphi]; dsimp only [E1, E2, E4]; ring
      _ = E1 ^ 2 * (E2 ^ 5 * E4 ^ 2) := by ring
  exact (((isUnit_expand_E (R := R) 2).pow 5).mul
    ((isUnit_expand_E (R := R) 4).pow 2)).mul_right_cancel hmul

private def intTri (m : ℤ) : ℤ := m * (m + 1) / 2

private lemma two_mul_intTri (m : ℤ) : 2 * intTri m = m * (m + 1) := by
  unfold intTri
  have heven : (2 : ℤ) ∣ m * (m + 1) := by
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  rw [mul_comm]; exact Int.ediv_mul_cancel heven

private lemma intTri_nonneg (m : ℤ) : 0 ≤ intTri m := by
  have := two_mul_intTri m
  rcases le_or_gt 0 m with hm | hm
  · linarith [mul_nonneg hm (by omega : 0 ≤ m + 1)]
  · linarith [mul_nonneg_of_nonpos_of_nonpos hm.le (by omega : m + 1 ≤ 0)]

private lemma intTri_neg_sub_one (m : ℤ) : intTri (-1 - m) = intTri m := by
  have := two_mul_intTri (-1 - m); have := two_mul_intTri m
  linarith [show (-1 - m) * (-1 - m + 1) = m * (m + 1) by ring]

private lemma intTri_natCast (n : ℕ) : intTri (n : ℤ) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  have := two_mul_intTri (n : ℤ)
  have h2 : 2 * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    exact_mod_cast Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  linarith

private lemma bound_of_intTri_le {m : ℤ} {n : ℕ} (h : intTri m ≤ (n : ℤ)) :
    -2 * (n : ℤ) - 2 ≤ m ∧ m ≤ 2 * (n : ℤ) + 2 := by
  have := two_mul_intTri m
  rcases le_or_gt 0 m with hm | hm <;> constructor <;> nlinarith

private lemma bound_of_sq_le {r : ℤ} {n : ℕ} (h : r ^ 2 ≤ (n : ℤ)) :
    -2 * (n : ℤ) - 2 ≤ r ∧ r ≤ 2 * (n : ℤ) + 2 := by
  rcases le_or_gt 0 r with hr | hr <;> constructor <;> nlinarith

private lemma sum_Icc_intTri_eq (n B : ℕ) (hB : n < B) (w : ℤ → ℤ)
    (hw : ∀ k : ℕ, w (-1 - (k : ℤ)) = w k) :
    (∑ m ∈ Finset.Icc (-(B : ℤ)) B, if intTri m = (n : ℤ) then w m else 0) =
      2 * (@dite _ (∃ k : ℕ, k * (k + 1) / 2 = n) (Classical.propDecidable _)
        (fun h ↦ w ((Classical.choose h : ℕ) : ℤ)) (fun _ ↦ 0)) := by
  classical
  have hsplit : Finset.Icc (-(B : ℤ)) B =
      (Finset.range (B + 1)).image (fun u : ℕ ↦ (u : ℤ)) ∪
        (Finset.range B).image (fun u : ℕ ↦ (-1 - (u : ℤ))) := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
    · rcases le_or_gt 0 z with hz | hz
      · exact Or.inl ⟨z.toNat, by omega, by omega⟩
      · exact Or.inr ⟨(-1 - z).toNat, by omega, by omega⟩
    · rintro (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range (B + 1)).image (fun u : ℕ ↦ (u : ℤ)))
      ((Finset.range B).image (fun u : ℕ ↦ (-1 - (u : ℤ)))) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_image]
    rintro _ ⟨u, _, rfl⟩ ⟨v, _, h⟩; omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h),
    Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hpos : ∀ N : ℕ, n < N →
      (∑ u ∈ Finset.range N, if intTri (u : ℤ) = (n : ℤ) then w (u : ℤ) else 0) =
        @dite _ (∃ k : ℕ, k * (k + 1) / 2 = n) (Classical.propDecidable _)
          (fun h ↦ w ((Classical.choose h : ℕ) : ℤ)) (fun _ ↦ 0) := by
    intro N hN; simp_rw [intTri_natCast, Nat.cast_inj]; split_ifs with h
    · set k := Classical.choose h; have hk : k * (k + 1) / 2 = n := Classical.choose_spec h
      have := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro b _ hbk; simp only [ite_eq_right_iff]; intro hbn
        have := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self b)
        exfalso; apply hbk; nlinarith
      · intro hnk; exact absurd (Finset.mem_range.mpr (by nlinarith)) hnk
    · rw [Finset.sum_eq_zero]; intro b _; simp only [ite_eq_right_iff]
      intro hbn; exact absurd ⟨b, hbn⟩ h
  simp_rw [intTri_neg_sub_one, hw]
  rw [hpos (B + 1) (by omega), hpos B hB, two_mul]

private lemma two_mul_coeff_of_intTri (n B : ℕ) (hB : n < B) (f : ℤ⟦X⟧) (w : ℤ → ℤ)
    (hw : ∀ k : ℕ, w (-1 - (k : ℤ)) = w k)
    (htri : ∀ k : ℕ, f.coeff (k * (k + 1) / 2) = w k)
    (hnot : ∀ m : ℕ, (∀ k : ℕ, k * (k + 1) / 2 ≠ m) → f.coeff m = 0) :
    2 * f.coeff n =
      ∑ m ∈ Finset.Icc (-(B : ℤ)) B, if intTri m = (n : ℤ) then w m else 0 := by
  classical
  rw [sum_Icc_intTri_eq n B hB w hw]; split_ifs with h
  · have hcf := htri (Classical.choose h); rw [Classical.choose_spec h] at hcf; rw [hcf]
  · rw [hnot n (fun k hk ↦ h ⟨k, hk⟩), mul_zero]

private lemma two_mul_coeff_ramanujanPsi (n B : ℕ) (hB : n < B) :
    2 * (ramanujanPsi ℤ).coeff n =
      ∑ m ∈ Finset.Icc (-(B : ℤ)) B, if intTri m = (n : ℤ) then (1 : ℤ) else 0 :=
  two_mul_coeff_of_intTri n B hB _ _ (fun _ ↦ rfl)
    (fun k ↦ PowerSeries.coeff_ramanujanPsi_tri (R := ℤ) k)
    (fun _ hm ↦ PowerSeries.coeff_ramanujanPsi_eq_zero (R := ℤ) hm)

private lemma two_mul_coeff_jacobiCubeSeries (n B : ℕ) (hB : n < B) :
    2 * (jacobiCubeSeries ℤ).coeff n =
      ∑ m ∈ Finset.Icc (-(B : ℤ)) B,
        if intTri m = (n : ℤ) then (-1 : ℤ) ^ m.natAbs * (2 * m + 1) else 0 :=
  two_mul_coeff_of_intTri n B hB _ _
    (fun u ↦ by have : (-1 - (u : ℤ)).natAbs = u + 1 := by omega
                rw [this, Int.natAbs_natCast, pow_succ]; ring)
    (fun k ↦ by
      simpa only [Int.natAbs_natCast] using PowerSeries.coeff_jacobiCubeSeries_tri (R := ℤ) k)
    (fun _ hm ↦ PowerSeries.coeff_jacobiCubeSeries_eq_zero (R := ℤ) hm)

private lemma coeff_ramanujanPhi_eq_sum (n B : ℕ) (hB : n ≤ B) :
    (ramanujanPhi ℤ).coeff n =
      ∑ r ∈ Finset.Icc (-(B : ℤ)) B, if r ^ 2 = (n : ℤ) then (1 : ℤ) else 0 := by
  have hsplit : Finset.Icc (-(B : ℤ)) B =
      (Finset.range (B + 1)).image (fun u : ℕ ↦ (u : ℤ)) ∪
        (Finset.Ico 1 (B + 1)).image (fun u : ℕ ↦ -(u : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
    · rcases le_or_gt 0 z with hz | hz
      · exact Or.inl ⟨z.toNat, by omega, by omega⟩
      · exact Or.inr ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨u, _, rfl⟩ | ⟨u, ⟨_, _⟩, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range (B + 1)).image (fun u : ℕ ↦ (u : ℤ)))
      ((Finset.Ico 1 (B + 1)).image (fun u : ℕ ↦ -(u : ℤ))) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_image, Finset.mem_Ico]
    rintro _ ⟨u, _, rfl⟩ ⟨v, ⟨_, _⟩, h⟩; omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h),
    Finset.sum_image (fun a _ b _ h ↦ by omega)]
  by_cases hn0 : n = 0
  · subst hn0
    rw [PowerSeries.coeff_ramanujanPhi_zero, Nat.cast_zero, Finset.sum_eq_single 0] <;> simp
  · by_cases hsq : ∃ s : ℕ, s ^ 2 = n
    · obtain ⟨s, rfl⟩ := hsq
      have hs0 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hn0)
      rw [PowerSeries.coeff_ramanujanPhi_sq (R := ℤ) hs0.ne']
      have hpos : ∀ S : Finset ℕ, s ∈ S →
          (∑ u ∈ S, if ((u : ℤ)) ^ 2 = ((s ^ 2 : ℕ) : ℤ) then (1 : ℤ) else 0) = 1 := by
        intro S hsS; rw [Finset.sum_eq_single s]
        · simp
        · intro b _ hbs; simp only [ite_eq_right_iff]; intro h
          have : b ^ 2 = s ^ 2 := by exact_mod_cast h
          exact absurd ((sq_eq_sq₀ (Nat.zero_le b) (Nat.zero_le s)).mp this) hbs
        · intro hns; exact absurd hsS hns
      simp_rw [neg_sq]
      rw [hpos _ (Finset.mem_range.mpr (by nlinarith)),
        hpos _ (Finset.mem_Ico.mpr ⟨hs0, by nlinarith⟩)]; norm_num
    · rw [PowerSeries.coeff_ramanujanPhi_eq_zero (R := ℤ) (fun ⟨s, hs⟩ ↦ hsq ⟨s, by rw [hs, sq]⟩)]
      have hzero : ∀ S : Finset ℕ,
          (∑ u ∈ S, if ((u : ℤ)) ^ 2 = (n : ℤ) then (1 : ℤ) else 0) = 0 := by
        intro S; apply Finset.sum_eq_zero; intro u _; simp only [ite_eq_right_iff]; intro h
        exact absurd ⟨u, by exact_mod_cast h⟩ hsq
      simp_rw [neg_sq]; rw [hzero, hzero, add_zero]

private lemma coeff_rescale_neg_one_ramanujanPhi_eq_sum (n B : ℕ) (hB : n ≤ B) :
    (rescale (-1 : ℤ) (ramanujanPhi ℤ)).coeff n =
      ∑ r ∈ Finset.Icc (-(B : ℤ)) B, if r ^ 2 = (n : ℤ) then (-1 : ℤ) ^ r.natAbs else 0 := by
  rw [PowerSeries.coeff_rescale, coeff_ramanujanPhi_eq_sum n B hB, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _; split_ifs with hr
  · have hna : r.natAbs ^ 2 = n :=
      Nat.cast_injective
        (by rw [Nat.cast_pow, Int.natAbs_sq]; exact hr : ((r.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ))
    rw [mul_one, ← hna, sq, pow_mul]
    rcases Nat.even_or_odd r.natAbs with he | ho
    · simp [he.neg_one_pow]
    · simp [ho.neg_one_pow]
  · rw [mul_zero]

private lemma coeff_expand_mul_expand_eq_sum {f g : ℤ⟦X⟧} {c d n B : ℕ} (hc : c ≠ 0) (hd : d ≠ 0)
    (u v : ℤ → ℤ) (hu0 : ∀ r, 0 ≤ u r) (hv0 : ∀ s, 0 ≤ v s) (F G : ℤ → ℤ)
    (hf : ∀ a ≤ n,
      f.coeff a = ∑ r ∈ Finset.Icc (-(B : ℤ)) B, if u r = (a : ℤ) then F r else 0)
    (hg : ∀ b ≤ n,
      g.coeff b = ∑ s ∈ Finset.Icc (-(B : ℤ)) B, if v s = (b : ℤ) then G s else 0) :
    (expand c hc f * expand d hd g).coeff n =
      ∑ r ∈ Finset.Icc (-(B : ℤ)) B, ∑ s ∈ Finset.Icc (-(B : ℤ)) B,
        if (c : ℤ) * u r + (d : ℤ) * v s = (n : ℤ) then F r * G s else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∀ a ∈ Finset.range (n + 1),
      (expand c hc f).coeff a * (expand d hd g).coeff (n - a) =
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        if c * p + d * q = n ∧ c * p = a then f.coeff p * g.coeff q else 0 := by
    intro a ha; rw [Finset.mem_range] at ha
    by_cases hca : c ∣ a
    · obtain ⟨p, rfl⟩ := hca; have hcpos := Nat.pos_of_ne_zero hc
      have hp_le : p ≤ n := by have := Nat.le_mul_of_pos_left p hcpos; omega
      rw [PowerSeries.coeff_expand_mul, Finset.sum_eq_single p]
      · by_cases hdb : d ∣ (n - c * p)
        · obtain ⟨q, hq⟩ := hdb; have hdpos := Nat.pos_of_ne_zero hd
          have hq_le : q ≤ n := by have := Nat.le_mul_of_pos_left q hdpos; omega
          rw [hq, PowerSeries.coeff_expand_mul, Finset.sum_eq_single q]
          · simp [show c * p + d * q = n by omega]
          · intro q' _ hq'; simp only [ite_eq_right_iff]; rintro ⟨h, _⟩
            exact absurd (Nat.eq_of_mul_eq_mul_left hdpos (by omega : d * q' = d * q)) hq'
          · intro hnq; exact absurd (Finset.mem_range.mpr (by omega)) hnq
        · rw [PowerSeries.coeff_expand_of_not_dvd d hd _ hdb, mul_zero, Finset.sum_eq_zero]
          intro q _; simp only [ite_eq_right_iff]; rintro ⟨h, _⟩; exact absurd ⟨q, by omega⟩ hdb
      · intro p' _ hp'; rw [Finset.sum_eq_zero]; intro q _; simp only [ite_eq_right_iff]
        rintro ⟨_, h⟩; exact absurd (Nat.eq_of_mul_eq_mul_left hcpos h) hp'
      · intro hnp; exact absurd (Finset.mem_range.mpr (by omega)) hnp
    · rw [PowerSeries.coeff_expand_of_not_dvd c hc _ hca, zero_mul, Finset.sum_eq_zero]
      intro p _; rw [Finset.sum_eq_zero]; intro q _; simp only [ite_eq_right_iff]; rintro ⟨_, h⟩
      exact absurd ⟨p, h.symm⟩ hca
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ p ∈ Finset.range (n + 1),
      (∑ a ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        if c * p + d * q = n ∧ c * p = a then f.coeff p * g.coeff q else 0) =
      ∑ q ∈ Finset.range (n + 1), if c * p + d * q = n then f.coeff p * g.coeff q else 0 := by
    intro p _; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _
    by_cases h : c * p + d * q = n
    · rw [Finset.sum_eq_single (c * p)]
      · simp [h]
      · intro a _ ha; simp [ha.symm]
      · intro hna; exact absurd (Finset.mem_range.mpr (by omega)) hna
    · simp [h]
  rw [Finset.sum_congr rfl h2]
  have hfg : ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (n + 1),
      (if c * p + d * q = n then f.coeff p * g.coeff q else 0) =
      ∑ r ∈ Finset.Icc (-(B : ℤ)) B, ∑ s ∈ Finset.Icc (-(B : ℤ)) B,
        if c * p + d * q = n ∧ u r = (p : ℤ) ∧ v s = (q : ℤ) then F r * G s else 0 := by
    intro p hp q hq; rw [Finset.mem_range] at hp hq; split_ifs with hpq
    · rw [hf p (by omega), hg q (by omega), Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      by_cases hur : u r = (p : ℤ) <;> by_cases hvs : v s = (q : ℤ) <;> simp [hpq, hur, hvs]
    · simp [hpq]
  rw [Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl (hfg p hp)]
  conv_lhs =>
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro s _
  have hur0 := hu0 r; have hvs0 := hv0 s
  by_cases htot : (c : ℤ) * u r + (d : ℤ) * v s = (n : ℤ)
  · have hcpos : (1 : ℤ) ≤ c := by exact_mod_cast Nat.pos_of_ne_zero hc
    have hdpos : (1 : ℤ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd
    have hup_le : u r ≤ (n : ℤ) := by nlinarith
    have hvq_le : v s ≤ (n : ℤ) := by nlinarith
    have hcd : c * (u r).toNat + d * (v s).toNat = n := by
      zify; rw [Int.toNat_of_nonneg hur0, Int.toNat_of_nonneg hvs0]; exact htot
    rw [Finset.sum_eq_single (u r).toNat]
    · rw [Finset.sum_eq_single (v s).toNat]
      · simp [hcd, htot, Int.toNat_of_nonneg hur0, Int.toNat_of_nonneg hvs0]
      · intro q _ hq; simp only [ite_eq_right_iff]; rintro ⟨_, _, h3⟩; omega
      · intro hnq; exact absurd (Finset.mem_range.mpr (by omega)) hnq
    · intro p _ hp; rw [Finset.sum_eq_zero]; intro q _; simp only [ite_eq_right_iff]
      rintro ⟨_, h2, _⟩; omega
    · intro hnp; exact absurd (Finset.mem_range.mpr (by omega)) hnp
  · simp only [htot, ↓reduceIte]; apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero
    intro q _; simp only [ite_eq_right_iff]; rintro ⟨h1, h2, h3⟩
    zify at h1; rw [← h2, ← h3] at h1; exact absurd h1 htot

private lemma sum_filter_Icc2_bij {B : ℤ} (P Q : ℤ × ℤ → Prop) [DecidablePred P] [DecidablePred Q]
    (f g : ℤ × ℤ → ℤ) (fwd bwd : ℤ × ℤ → ℤ × ℤ)
    (hfwd : ∀ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B, P p →
      fwd p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B ∧
        Q (fwd p) ∧ bwd (fwd p) = p ∧ f p = g (fwd p))
    (hbwd : ∀ q ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B, Q q →
      bwd q ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B ∧ P (bwd q) ∧ fwd (bwd q) = q) :
    (∑ p ∈ (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter P, f p) =
      ∑ q ∈ (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter Q, g q := by
  refine Finset.sum_nbij fwd ?_ ?_ ?_ ?_
  · intro p hp; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h3, h4, _, _⟩ := hfwd p h1 h2; exact Finset.mem_filter.mpr ⟨h3, h4⟩
  · intro p1 hp1 p2 hp2 h; obtain ⟨h1a, h1b⟩ := Finset.mem_filter.mp hp1
    obtain ⟨h2a, h2b⟩ := Finset.mem_filter.mp hp2
    rw [← (hfwd p1 h1a h1b).2.2.1, ← (hfwd p2 h2a h2b).2.2.1, h]
  · intro q hq; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    obtain ⟨h3, h4, hf⟩ := hbwd q h1 h2; exact ⟨bwd q, Finset.mem_filter.mpr ⟨h3, h4⟩, hf⟩
  · intro p hp; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp; exact (hfwd p h1 h2).2.2.2

private lemma two_dim_tri_quad_sum (n : ℕ) (w : ℤ → ℤ → ℤ) (hw : ∀ m k : ℤ, w m (-1 - k) = w m k) :
    let B : ℤ := 8 * (n : ℤ) + 12
    (∑ m ∈ Finset.Icc (-B) B, ∑ k ∈ Finset.Icc (-B) B,
      if intTri m + 3 * intTri k = (n : ℤ) then w m k else 0) =
    2 * (∑ r ∈ Finset.Icc (-B) B, ∑ s ∈ Finset.Icc (-B) B,
      if 4 * intTri r + 6 * s ^ 2 = (n : ℤ) then w (r + 3 * s) (r - s) else 0) +
    2 * (∑ r ∈ Finset.Icc (-B) B, ∑ s ∈ Finset.Icc (-B) B,
      if 2 * (r + 1) ^ 2 + 12 * intTri s + 1 = (n : ℤ) then w (r + 3 * s + 2) (r - s) else 0) := by
  intro B; set I := Finset.Icc (-B) B
  have hquad0 : ∀ r s : ℤ, intTri (r + 3 * s) + 3 * intTri (r - s) = 4 * intTri r + 6 * s ^ 2 := by
    intro r s; linarith [two_mul_intTri (r + 3 * s), two_mul_intTri (r - s), two_mul_intTri r,
      show (r + 3 * s) * (r + 3 * s + 1) + 3 * ((r - s) * (r - s + 1)) =
        4 * (r * (r + 1)) + 12 * s ^ 2 by ring]
  have hquad2 : ∀ r s : ℤ,
      intTri (r + 3 * s + 2) + 3 * intTri (r - s) = 2 * (r + 1) ^ 2 + 12 * intTri s + 1 := by
    intro r s; linarith [two_mul_intTri (r + 3 * s + 2), two_mul_intTri (r - s), two_mul_intTri s,
      show (r + 3 * s + 2) * (r + 3 * s + 3) + 3 * ((r - s) * (r - s + 1)) =
        4 * (r + 1) ^ 2 + 12 * (s * (s + 1)) + 2 by ring]
  have hpart : (∑ m ∈ I, ∑ k ∈ I, if intTri m + 3 * intTri k = (n : ℤ) then w m k else 0) =
      (∑ p ∈ (I ×ˢ I).filter
        (fun p ↦ p.1 % 2 = p.2 % 2 ∧ intTri p.1 + 3 * intTri p.2 = (n : ℤ)), w p.1 p.2) +
      (∑ p ∈ (I ×ˢ I).filter
        (fun p ↦ p.1 % 2 ≠ p.2 % 2 ∧ intTri p.1 + 3 * intTri p.2 = (n : ℤ)), w p.1 p.2) := by
    rw [← Finset.sum_product']; simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _; by_cases hp : p.1 % 2 = p.2 % 2 <;> simp [hp]
  have hodd_eq :
      (∑ p ∈ (I ×ˢ I).filter
        (fun p ↦ p.1 % 2 ≠ p.2 % 2 ∧ intTri p.1 + 3 * intTri p.2 = (n : ℤ)), w p.1 p.2) =
      ∑ p ∈ (I ×ˢ I).filter
        (fun p ↦ p.1 % 2 = p.2 % 2 ∧ intTri p.1 + 3 * intTri p.2 = (n : ℤ)), w p.1 p.2 := by
    refine sum_filter_Icc2_bij _ _ _ _ (fun p ↦ (p.1, -1 - p.2)) (fun p ↦ (p.1, -1 - p.2)) ?_ ?_
    · intro p hp ⟨hpm, htri⟩; simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
      have := intTri_nonneg p.1; have := intTri_nonneg p.2
      have hk := bound_of_intTri_le (by omega : intTri p.2 ≤ (n : ℤ))
      refine ⟨⟨hp.1, by omega, by omega⟩, ⟨by omega, ?_⟩, ?_, (hw p.1 p.2).symm⟩
      · rwa [intTri_neg_sub_one]
      · ext
        · rfl
        · dsimp; omega
    · intro q hq ⟨hqm, htri⟩; simp only [Finset.mem_product, Finset.mem_Icc] at hq ⊢
      have := intTri_nonneg q.1; have := intTri_nonneg q.2
      have hk := bound_of_intTri_le (by omega : intTri q.2 ≤ (n : ℤ))
      refine ⟨⟨hq.1, by omega, by omega⟩, ⟨by omega, ?_⟩, ?_⟩
      · rwa [intTri_neg_sub_one]
      · ext
        · rfl
        · dsimp; omega
  have heven_split :
      (∑ p ∈ (I ×ˢ I).filter
        (fun p ↦ p.1 % 2 = p.2 % 2 ∧ intTri p.1 + 3 * intTri p.2 = (n : ℤ)), w p.1 p.2) =
      (∑ p ∈ (I ×ˢ I).filter (fun p ↦
        (p.1 % 2 = p.2 % 2 ∧ (p.1 + 3 * p.2) % 4 = 0) ∧
          intTri p.1 + 3 * intTri p.2 = (n : ℤ)), w p.1 p.2) +
      (∑ p ∈ (I ×ˢ I).filter (fun p ↦
        (p.1 % 2 = p.2 % 2 ∧ (p.1 + 3 * p.2) % 4 ≠ 0) ∧
          intTri p.1 + 3 * intTri p.2 = (n : ℤ)), w p.1 p.2) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _
    by_cases h1 : p.1 % 2 = p.2 % 2 <;> by_cases h4 : (p.1 + 3 * p.2) % 4 = 0 <;> simp [h1, h4]
  have hS0 :
      (∑ p ∈ (I ×ˢ I).filter (fun p ↦
        (p.1 % 2 = p.2 % 2 ∧ (p.1 + 3 * p.2) % 4 = 0) ∧
          intTri p.1 + 3 * intTri p.2 = (n : ℤ)), w p.1 p.2) =
      ∑ p ∈ (I ×ˢ I).filter (fun p ↦ 4 * intTri p.1 + 6 * p.2 ^ 2 = (n : ℤ)),
        w (p.1 + 3 * p.2) (p.1 - p.2) := by
    refine sum_filter_Icc2_bij _ _ _ _
      (fun p ↦ ((p.1 + 3 * p.2) / 4, (p.1 - p.2) / 4)) (fun q ↦ (q.1 + 3 * q.2, q.1 - q.2)) ?_ ?_
    · intro p _ ⟨⟨hpm, hp4⟩, htri⟩; simp only [Finset.mem_product, Finset.mem_Icc]
      have h1 : (p.1 + 3 * p.2) / 4 + 3 * ((p.1 - p.2) / 4) = p.1 := by omega
      have h2 : (p.1 + 3 * p.2) / 4 - (p.1 - p.2) / 4 = p.2 := by omega
      have hq : 4 * intTri ((p.1 + 3 * p.2) / 4) + 6 * ((p.1 - p.2) / 4) ^ 2 = (n : ℤ) := by
        rw [← hquad0, h1, h2]; exact htri
      have := intTri_nonneg ((p.1 + 3 * p.2) / 4)
      have : 0 ≤ ((p.1 - p.2) / 4) ^ 2 := sq_nonneg _
      have hr := bound_of_intTri_le (by omega : intTri ((p.1 + 3 * p.2) / 4) ≤ (n : ℤ))
      have hs := bound_of_sq_le (by omega : ((p.1 - p.2) / 4) ^ 2 ≤ (n : ℤ))
      refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, hq, by ext <;> dsimp <;> omega, ?_⟩
      congr 1 <;> omega
    · intro q _ hq_eq; simp only [Finset.mem_product, Finset.mem_Icc]
      have := intTri_nonneg q.1; have : 0 ≤ q.2 ^ 2 := sq_nonneg _
      have hr := bound_of_intTri_le (by omega : intTri q.1 ≤ (n : ℤ))
      have hs := bound_of_sq_le (by omega : q.2 ^ 2 ≤ (n : ℤ))
      refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ?_⟩,
        by ext <;> dsimp <;> omega⟩
      rwa [hquad0]
  have hS2 :
      (∑ p ∈ (I ×ˢ I).filter (fun p ↦
        (p.1 % 2 = p.2 % 2 ∧ (p.1 + 3 * p.2) % 4 ≠ 0) ∧
          intTri p.1 + 3 * intTri p.2 = (n : ℤ)), w p.1 p.2) =
      ∑ p ∈ (I ×ˢ I).filter (fun p ↦ 2 * (p.1 + 1) ^ 2 + 12 * intTri p.2 + 1 = (n : ℤ)),
        w (p.1 + 3 * p.2 + 2) (p.1 - p.2) := by
    refine sum_filter_Icc2_bij _ _ _ _
      (fun p ↦ ((p.1 + 3 * p.2 - 2) / 4, (p.1 - p.2 - 2) / 4))
      (fun q ↦ (q.1 + 3 * q.2 + 2, q.1 - q.2)) ?_ ?_
    · intro p _ ⟨⟨hpm, hp4⟩, htri⟩; simp only [Finset.mem_product, Finset.mem_Icc]
      have h1 : (p.1 + 3 * p.2 - 2) / 4 + 3 * ((p.1 - p.2 - 2) / 4) + 2 = p.1 := by omega
      have h2 : (p.1 + 3 * p.2 - 2) / 4 - (p.1 - p.2 - 2) / 4 = p.2 := by omega
      have hq :
          2 * ((p.1 + 3 * p.2 - 2) / 4 + 1) ^ 2 + 12 * intTri ((p.1 - p.2 - 2) / 4) + 1 =
            (n : ℤ) := by
        rw [← hquad2, h1, h2]; exact htri
      have := intTri_nonneg ((p.1 - p.2 - 2) / 4)
      have : 0 ≤ ((p.1 + 3 * p.2 - 2) / 4 + 1) ^ 2 := sq_nonneg _
      have hr := bound_of_sq_le (by omega : ((p.1 + 3 * p.2 - 2) / 4 + 1) ^ 2 ≤ (n : ℤ))
      have hs := bound_of_intTri_le (by omega : intTri ((p.1 - p.2 - 2) / 4) ≤ (n : ℤ))
      refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, hq, by ext <;> dsimp <;> omega, ?_⟩
      congr 1 <;> omega
    · intro q _ hq_eq; simp only [Finset.mem_product, Finset.mem_Icc]
      have := intTri_nonneg q.2; have : 0 ≤ (q.1 + 1) ^ 2 := sq_nonneg _
      have hr := bound_of_sq_le (by omega : (q.1 + 1) ^ 2 ≤ (n : ℤ))
      have hs := bound_of_intTri_le (by omega : intTri q.2 ≤ (n : ℤ))
      refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ?_⟩,
        by ext <;> dsimp <;> omega⟩
      rwa [hquad2]
  rw [hpart, hodd_eq, heven_split, hS0, hS2, ← Finset.sum_product', Finset.sum_filter,
    ← Finset.sum_product', Finset.sum_filter]; ring

private lemma sum_Icc_shift_one {B : ℤ} (hB : 0 ≤ B) (f : ℤ → ℤ) (hfB : f (B + 1) = 0)
    (hfNegB : f (-B) = 0) :
    (∑ r ∈ Finset.Icc (-B) B, f (r + 1)) = ∑ u ∈ Finset.Icc (-B) B, f u := by
  have h1 : Finset.Icc (-B) B = insert B (Finset.Icc (-B) (B - 1)) := by ext; simp; omega
  have h2 : Finset.Icc (-B) B = insert (-B) (Finset.Icc (-B + 1) B) := by ext; simp; omega
  conv_lhs => rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hfB, zero_add]
  conv_rhs => rw [h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hfNegB, zero_add]
  refine Finset.sum_nbij (fun r ↦ r + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro r hr; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ h; dsimp at h; omega
  · intro u hu; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hu
    exact ⟨u - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩

private lemma sum_Icc_neg_odd_cancel (B : ℤ) (f : ℤ → ℤ) (hf : ∀ s : ℤ, f (-s) = -f s) :
    (∑ s ∈ Finset.Icc (-B) B, f s) = 0 := by
  have h : (∑ s ∈ Finset.Icc (-B) B, f s) = ∑ s ∈ Finset.Icc (-B) B, f (-s) := by
    refine Finset.sum_nbij (fun s ↦ -s) ?_ ?_ ?_ (fun s _ ↦ by rw [neg_neg])
    · intro s hs; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h; dsimp at h; omega
    · intro s hs; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
      exact ⟨-s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
  simp_rw [hf, Finset.sum_neg_distrib] at h; omega

private lemma sum_Icc_neg_two_sub_cancel {B : ℤ} (hB : 2 ≤ B) (f : ℤ → ℤ)
    (hf1 : f B = 0) (hf2 : f (B - 1) = 0) (hf : ∀ r : ℤ, f (-2 - r) = -f r) :
    (∑ r ∈ Finset.Icc (-B) B, f r) = 0 := by
  have hsplit : Finset.Icc (-B) B = insert B (insert (B - 1) (Finset.Icc (-B) (B - 2))) := by
    ext; simp; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    hf1, zero_add, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hf2, zero_add]
  have h : (∑ r ∈ Finset.Icc (-B) (B - 2), f r) = ∑ r ∈ Finset.Icc (-B) (B - 2), f (-2 - r) := by
    refine Finset.sum_nbij (fun r ↦ -2 - r) ?_ ?_ ?_ (fun r _ ↦ by congr 1; omega)
    · intro r hr; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h; dsimp at h; omega
    · intro r hr; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hr
      exact ⟨-2 - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
  simp_rw [hf, Finset.sum_neg_distrib] at h; omega

private lemma expand_C_mul (c : ℕ) (hc : c ≠ 0) (r : ℤ) (f : ℤ⟦X⟧) :
    expand c hc (C r * f) = C r * expand c hc f := by
  rw [map_mul, PowerSeries.expand_C]

private lemma two_dim_tri_quad_series (f g P0 P1 Q0 Q1 : ℤ⟦X⟧) (F G H0 K0 H1 K1 : ℤ → ℤ)
    (hf : ∀ n B : ℕ, n < B → 2 * f.coeff n =
      ∑ r ∈ Finset.Icc (-(B : ℤ)) B, if intTri r = (n : ℤ) then F r else 0)
    (hg : ∀ n B : ℕ, n < B → 2 * g.coeff n =
      ∑ s ∈ Finset.Icc (-(B : ℤ)) B, if intTri s = (n : ℤ) then G s else 0)
    (hP0 : ∀ n B : ℕ, n < B → 2 * P0.coeff n =
      ∑ r ∈ Finset.Icc (-(B : ℤ)) B, if intTri r = (n : ℤ) then H0 r else 0)
    (hP1 : ∀ n B : ℕ, n ≤ B → P1.coeff n =
      ∑ s ∈ Finset.Icc (-(B : ℤ)) B, if s ^ 2 = (n : ℤ) then K0 s else 0)
    (hQ0 : ∀ n B : ℕ, n ≤ B → Q0.coeff n =
      ∑ r ∈ Finset.Icc (-(B : ℤ)) B, if r ^ 2 = (n : ℤ) then H1 r else 0)
    (hQ1 : ∀ n B : ℕ, n < B → 2 * Q1.coeff n =
      ∑ s ∈ Finset.Icc (-(B : ℤ)) B, if intTri s = (n : ℤ) then K1 s else 0)
    (hw : ∀ m k : ℤ, F m * G (-1 - k) = F m * G k)
    (hmatch0 : ∀ (n B : ℕ) (r : ℤ),
      (∑ s ∈ Finset.Icc (-(B : ℤ)) B,
        if 4 * intTri r + 6 * s ^ 2 = (n : ℤ) then F (r + 3 * s) * G (r - s) else 0) =
      ∑ s ∈ Finset.Icc (-(B : ℤ)) B, if 4 * intTri r + 6 * s ^ 2 = (n : ℤ) then H0 r * K0 s else 0)
    (hmatch2 : ∀ (n B : ℕ), 8 * n + 12 ≤ B → ∀ s : ℤ,
      (∑ r ∈ Finset.Icc (-(B : ℤ)) B,
        if 2 * (r + 1) ^ 2 + 12 * intTri s + 1 = (n : ℤ) then
          F (r + 3 * s + 2) * G (r - s) else 0) =
      ∑ r ∈ Finset.Icc (-(B : ℤ)) B,
        if 2 * (r + 1) ^ 2 + 12 * intTri s + 1 = (n : ℤ) then H1 (r + 1) * K1 s else 0) :
    f * expand 3 (NeZero.ne 3) g =
      expand 6 (NeZero.ne 6) P1 * expand 4 (NeZero.ne 4) P0 +
        X * expand 2 (NeZero.ne 2) Q0 * expand 12 (NeZero.ne 12) Q1 := by
  ext n; refine Int.eq_of_mul_eq_mul_left (by decide : (4 : ℤ) ≠ 0) ?_
  set B : ℕ := 8 * n + 12
  have hI : Finset.Icc (-(8 * (n : ℤ) + 12)) (8 * (n : ℤ) + 12) = Finset.Icc (-(B : ℤ)) B := rfl
  have h2d := two_dim_tri_quad_sum n (fun m k ↦ F m * G k) hw; dsimp only at h2d; rw [hI] at h2d
  have hL : (expand 1 (NeZero.ne 1) (C 2 * f) * expand 3 (NeZero.ne 3) (C 2 * g)).coeff n =
      4 * (f * expand 3 (NeZero.ne 3) g).coeff n := by
    have he1 : expand 1 (NeZero.ne 1) (C 2 * f) = C 2 * f := by ext; simp
    rw [he1, expand_C_mul, ← mul_assoc, mul_right_comm (C 2), mul_assoc, ← map_mul,
      show (2 : ℤ) * 2 = 4 by norm_num, PowerSeries.coeff_C_mul]
  rw [← hL, coeff_expand_mul_expand_eq_sum (NeZero.ne 1) (NeZero.ne 3)
      intTri intTri intTri_nonneg intTri_nonneg F G
      (fun a ha ↦ by rw [PowerSeries.coeff_C_mul]; exact hf a B (by omega))
      (fun b hb ↦ by rw [PowerSeries.coeff_C_mul]; exact hg b B (by omega))]
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, h2d]
  have hR1 : 4 * (expand 6 (NeZero.ne 6) P1 * expand 4 (NeZero.ne 4) P0).coeff n =
      2 * ∑ r ∈ Finset.Icc (-(B : ℤ)) B, ∑ s ∈ Finset.Icc (-(B : ℤ)) B,
        if 4 * intTri r + 6 * s ^ 2 = (n : ℤ) then F (r + 3 * s) * G (r - s) else 0 := by
    have he : (expand 4 (NeZero.ne 4) (C 2 * P0) * expand 6 (NeZero.ne 6) P1).coeff n =
        2 * (expand 6 (NeZero.ne 6) P1 * expand 4 (NeZero.ne 4) P0).coeff n := by
      rw [expand_C_mul, mul_comm, mul_left_comm _ (C 2), PowerSeries.coeff_C_mul]
    rw [show (4 : ℤ) * _ = 2 * (2 * _) by ring, ← he,
      coeff_expand_mul_expand_eq_sum (NeZero.ne 4) (NeZero.ne 6)
        intTri (fun s ↦ s ^ 2) intTri_nonneg (fun _ ↦ sq_nonneg _) H0 K0
        (fun a ha ↦ by rw [PowerSeries.coeff_C_mul]; exact hP0 a B (by omega))
        (fun b hb ↦ hP1 b B (by omega))]
    simp only [Nat.cast_ofNat]; congr 1
    exact Finset.sum_congr rfl fun r _ ↦ (hmatch0 n B r).symm
  rw [map_add, mul_add, hR1]; congr 1
  rcases n with _ | n
  · rw [mul_assoc, PowerSeries.coeff_zero_X_mul, mul_zero]; refine mul_eq_zero_of_right 2 ?_
    apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro s _
    have := sq_nonneg (r + 1); have := intTri_nonneg s
    simp only [Nat.cast_zero, ite_eq_right_iff]; omega
  · rw [mul_assoc, PowerSeries.coeff_succ_X_mul]
    have he : (expand 2 (NeZero.ne 2) Q0 * expand 12 (NeZero.ne 12) (C 2 * Q1)).coeff n =
        2 * (expand 2 (NeZero.ne 2) Q0 * expand 12 (NeZero.ne 12) Q1).coeff n := by
      rw [expand_C_mul, mul_left_comm _ (C 2), PowerSeries.coeff_C_mul]
    rw [show (4 : ℤ) * _ = 2 * (2 * _) by ring, ← he,
      coeff_expand_mul_expand_eq_sum (NeZero.ne 2) (NeZero.ne 12)
        (fun u ↦ u ^ 2) intTri (fun _ ↦ sq_nonneg _) intTri_nonneg H1 K1
        (fun a ha ↦ hQ0 a B (by omega))
        (fun b hb ↦ by rw [PowerSeries.coeff_C_mul]; exact hQ1 b B (by omega))]
    simp only [Nat.cast_ofNat]; congr 1; rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; symm
    apply Finset.sum_congr rfl; intro s _
    rw [hmatch2 (n + 1) B (by omega) s]; symm
    rw [← sum_Icc_shift_one (by omega : (0 : ℤ) ≤ B)
      (fun u ↦ if 2 * u ^ 2 + 12 * intTri s = (n : ℤ) then H1 u * K1 s else 0)
      (by have := intTri_nonneg s; have : ((B : ℤ) + 1) ^ 2 > (n : ℤ) := by
            nlinarith [show (B : ℤ) ≥ 8 * n + 20 by push_cast [B]; omega]
          simp only [ite_eq_right_iff]; omega)
      (by have := intTri_nonneg s; have : (-(B : ℤ)) ^ 2 > (n : ℤ) := by
            nlinarith [show (B : ℤ) ≥ 8 * n + 20 by push_cast [B]; omega]
          simp only [ite_eq_right_iff]; omega)]
    apply Finset.sum_congr rfl; intro r _; congr 1; apply propext; push_cast; omega

private lemma neg_one_pow_natAbs_eq_of_mod {a b : ℤ} (h : a.natAbs % 2 = b.natAbs % 2) :
    (-1 : ℤ) ^ a.natAbs = (-1 : ℤ) ^ b.natAbs := by
  rcases Nat.even_or_odd b.natAbs with he | ho
  · have he' : Even a.natAbs := by rw [Nat.even_iff] at he ⊢; omega
    rw [he.neg_one_pow, he'.neg_one_pow]
  · have ho' : Odd a.natAbs := by rw [Nat.odd_iff] at ho ⊢; omega
    rw [ho.neg_one_pow, ho'.neg_one_pow]

private lemma neg_one_pow_natAbs_eq_neg_succ (r : ℤ) :
    (-1 : ℤ) ^ r.natAbs = -((-1 : ℤ) ^ (r + 1).natAbs) := by
  rcases Nat.even_or_odd r.natAbs with he | ho
  · have ho' : Odd (r + 1).natAbs := by rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
    rw [he.neg_one_pow, ho'.neg_one_pow]; ring
  · have he' : Even (r + 1).natAbs := by rw [Nat.odd_iff] at ho; rw [Nat.even_iff]; omega
    rw [ho.neg_one_pow, he'.neg_one_pow]

private lemma neg_one_pow_natAbs_sub (r s : ℤ) :
    (-1 : ℤ) ^ (r - s).natAbs = (-1 : ℤ) ^ r.natAbs * (-1 : ℤ) ^ s.natAbs := by
  rcases Nat.even_or_odd r.natAbs with hr | hr <;> rcases Nat.even_or_odd s.natAbs with hs | hs
  · have hrs : Even (r - s).natAbs := by rw [Nat.even_iff] at hr hs ⊢; omega
    simp [hr.neg_one_pow, hs.neg_one_pow, hrs.neg_one_pow]
  · have hrs : Odd (r - s).natAbs := by
      rw [Nat.even_iff] at hr; rw [Nat.odd_iff] at hs ⊢; omega
    simp [hr.neg_one_pow, hs.neg_one_pow, hrs.neg_one_pow]
  · have hrs : Odd (r - s).natAbs := by
      rw [Nat.odd_iff] at hr; rw [Nat.even_iff] at hs; rw [Nat.odd_iff]; omega
    simp [hr.neg_one_pow, hs.neg_one_pow, hrs.neg_one_pow]
  · have hrs : Even (r - s).natAbs := by rw [Nat.odd_iff] at hr hs; rw [Nat.even_iff]; omega
    simp [hr.neg_one_pow, hs.neg_one_pow, hrs.neg_one_pow]

private lemma sum_Icc_s_odd_zero (n B : ℕ) (r c : ℤ) :
    (∑ s ∈ Finset.Icc (-(B : ℤ)) B,
      if 4 * intTri r + 6 * s ^ 2 = (n : ℤ) then
        (-1 : ℤ) ^ r.natAbs * (-1 : ℤ) ^ s.natAbs * (c * s) else 0) = 0 := by
  refine sum_Icc_neg_odd_cancel B _ fun s ↦ ?_
  simp only [neg_sq, Int.natAbs_neg]; split_ifs <;> ring

private lemma sum_Icc_r_odd_zero (n B : ℕ) (hB : (2 : ℤ) ≤ B)
    (hBn : (n : ℤ) < (B : ℤ) ^ 2) (s : ℤ) :
    (∑ r ∈ Finset.Icc (-(B : ℤ)) B,
      if 2 * (r + 1) ^ 2 + 12 * intTri s + 1 = (n : ℤ) then
        (-1 : ℤ) ^ r.natAbs * (-1 : ℤ) ^ s.natAbs * (2 * (r + 1)) else 0) = 0 := by
  refine sum_Icc_neg_two_sub_cancel hB _ ?_ ?_ fun r ↦ ?_
  · have := intTri_nonneg s; simp only [ite_eq_right_iff]; intro; nlinarith
  · have := intTri_nonneg s; simp only [ite_eq_right_iff]; intro; nlinarith
  · have hsq : (-2 - r + 1) ^ 2 = (r + 1) ^ 2 := by ring
    rw [hsq, neg_one_pow_natAbs_eq_of_mod (show (-2 - r).natAbs % 2 = r.natAbs % 2 by omega)]
    split_ifs <;> ring

/-- Theta identity `\psi(q)\psi(q^3) = \varphi(q^6)\psi(q^4) + q\varphi(q^2)\psi(q^{12})`. -/
theorem ramanujanPsi_mul_expand_three_ramanujanPsi (R : Type*) [CommRing R] :
    ramanujanPsi R * expand 3 (NeZero.ne 3) (ramanujanPsi R) =
      expand 6 (NeZero.ne 6) (ramanujanPhi R) * expand 4 (NeZero.ne 4) (ramanujanPsi R) +
        X * expand 2 (NeZero.ne 2) (ramanujanPhi R) *
          expand 12 (NeZero.ne 12) (ramanujanPsi R) := by
  suffices hz : ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) =
      expand 6 (NeZero.ne 6) (ramanujanPhi ℤ) * expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) +
        X * expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) * expand 12 (NeZero.ne 12) (ramanujanPsi ℤ) by
    simpa only [map_mul, map_add, PowerSeries.map_expand, PowerSeries.map_X,
      map_ramanujanPsi_hom, map_ramanujanPhi_hom] using lift_int_eq (R := R) hz
  exact two_dim_tri_quad_series _ _ _ _ _ _ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ 1) (fun _ ↦ 1) two_mul_coeff_ramanujanPsi two_mul_coeff_ramanujanPsi
    two_mul_coeff_ramanujanPsi coeff_ramanujanPhi_eq_sum coeff_ramanujanPhi_eq_sum
    two_mul_coeff_ramanujanPsi (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

/-- Theta-cube identity `\psi(q) f_3^3 = \varphi(-q^6) f_4^3 + q \varphi(-q^2) f_{12}^3`. -/
theorem ramanujanPsi_mul_expand_three_pentagonalSeries_cube (R : Type*) [CommRing R] :
    ramanujanPsi R * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 =
      expand 6 (NeZero.ne 6) (rescale (-1 : R) (ramanujanPhi R)) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 +
        X * expand 2 (NeZero.ne 2) (rescale (-1 : R) (ramanujanPhi R)) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 := by
  suffices hz : ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3 =
      expand 6 (NeZero.ne 6) (rescale (-1 : ℤ) (ramanujanPhi ℤ)) *
          expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 3 +
        X * expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (ramanujanPhi ℤ)) *
          expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 3 by
    simpa only [map_mul, map_add, map_pow, PowerSeries.map_expand, PowerSeries.map_X,
      map_ramanujanPsi_hom, map_ramanujanPhi_hom, map_rescale_hom, map_neg, map_one,
      map_pentagonalSeries_hom] using lift_int_eq (R := R) hz
  simp only [← map_pow, PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
  let c3 : ℤ → ℤ := fun k ↦ (-1 : ℤ) ^ k.natAbs * (2 * k + 1)
  let cs : ℤ → ℤ := fun s ↦ (-1 : ℤ) ^ s.natAbs
  refine two_dim_tri_quad_series _ _ _ _ _ _ (fun _ ↦ 1) c3 c3 cs cs c3
    two_mul_coeff_ramanujanPsi two_mul_coeff_jacobiCubeSeries two_mul_coeff_jacobiCubeSeries
    coeff_rescale_neg_one_ramanujanPhi_eq_sum coeff_rescale_neg_one_ramanujanPhi_eq_sum
    two_mul_coeff_jacobiCubeSeries ?_ ?_ ?_
  · intro _ k; dsimp only [c3]
    rw [neg_one_pow_natAbs_eq_of_mod (show (-1 - k).natAbs % 2 = (k + 1).natAbs % 2 by omega),
      neg_one_pow_natAbs_eq_neg_succ k]; ring
  · intro n B r
    rw [← add_zero (∑ s ∈ Finset.Icc (-(B : ℤ)) B,
        if 4 * intTri r + 6 * s ^ 2 = (n : ℤ) then c3 r * cs s else 0),
      ← sum_Icc_s_odd_zero n B r (-2), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _; by_cases h : 4 * intTri r + 6 * s ^ 2 = (n : ℤ)
    · dsimp only [c3, cs]; simp only [h, ↓reduceIte, neg_one_pow_natAbs_sub]; ring
    · simp [h]
  · intro n B hB s
    rw [← add_zero (∑ r ∈ Finset.Icc (-(B : ℤ)) B,
        if 2 * (r + 1) ^ 2 + 12 * intTri s + 1 = (n : ℤ) then cs (r + 1) * c3 s else 0),
      ← sum_Icc_r_odd_zero n B (by omega)
        (by nlinarith [show (B : ℤ) ≥ 8 * n + 12 by exact_mod_cast hB]) s,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _
    by_cases h : 2 * (r + 1) ^ 2 + 12 * intTri s + 1 = (n : ℤ)
    · dsimp only [c3, cs]
      simp only [h, ↓reduceIte, neg_one_pow_natAbs_sub, neg_one_pow_natAbs_eq_neg_succ r]; ring
    · simp [h]

/-- Theta-cube identity `\psi(q^3) f_1^3 = \varphi(-q^6) f_4^3 - 3 q \varphi(-q^2) f_{12}^3`. -/
theorem expand_three_ramanujanPsi_mul_pentagonalSeries_cube (R : Type*) [CommRing R] :
    expand 3 (NeZero.ne 3) (ramanujanPsi R) * pentagonalSeries R ^ 3 =
      expand 6 (NeZero.ne 6) (rescale (-1 : R) (ramanujanPhi R)) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 -
        3 * (X * expand 2 (NeZero.ne 2) (rescale (-1 : R) (ramanujanPhi R)) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3) := by
  suffices hz : expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) * pentagonalSeries ℤ ^ 3 =
      expand 6 (NeZero.ne 6) (rescale (-1 : ℤ) (ramanujanPhi ℤ)) *
          expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 3 +
        X * expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (ramanujanPhi ℤ)) *
          expand 12 (NeZero.ne 12) (C (-3) * pentagonalSeries ℤ ^ 3) by
    have h_eq : expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) * pentagonalSeries ℤ ^ 3 =
        expand 6 (NeZero.ne 6) (rescale (-1 : ℤ) (ramanujanPhi ℤ)) *
            expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 3 -
          3 * (X * expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (ramanujanPhi ℤ)) *
            expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 3) := by
      rw [hz, expand_C_mul]; ring_nf; simp [sub_eq_add_neg, mul_assoc, mul_comm]
    simpa only [map_mul, map_sub, map_pow, PowerSeries.map_expand, PowerSeries.map_X,
      map_ramanujanPsi_hom, map_ramanujanPhi_hom, map_rescale_hom, map_neg, map_one,
      map_pentagonalSeries_hom, map_ofNat] using lift_int_eq (R := R) h_eq
  simp only [← map_pow, PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]; rw [mul_comm]
  let c3 : ℤ → ℤ := fun k ↦ (-1 : ℤ) ^ k.natAbs * (2 * k + 1)
  let cs : ℤ → ℤ := fun s ↦ (-1 : ℤ) ^ s.natAbs
  refine two_dim_tri_quad_series _ _ _ _ _ _ c3 (fun _ ↦ 1) c3 cs cs (fun s ↦ -3 * c3 s)
    two_mul_coeff_jacobiCubeSeries two_mul_coeff_ramanujanPsi two_mul_coeff_jacobiCubeSeries
    coeff_rescale_neg_one_ramanujanPhi_eq_sum coeff_rescale_neg_one_ramanujanPhi_eq_sum
    (fun n B hB ↦ by
      rw [PowerSeries.coeff_C_mul, show 2 * (-3 * _) = -3 * (2 * _) by ring,
        two_mul_coeff_jacobiCubeSeries n B hB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring)
    (fun _ _ ↦ rfl) ?_ ?_
  · intro n B r
    rw [← add_zero (∑ s ∈ Finset.Icc (-(B : ℤ)) B,
        if 4 * intTri r + 6 * s ^ 2 = (n : ℤ) then c3 r * cs s else 0),
      ← sum_Icc_s_odd_zero n B r 6, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _; by_cases h : 4 * intTri r + 6 * s ^ 2 = (n : ℤ)
    · dsimp only [c3, cs]; simp only [h, ↓reduceIte]
      rw [neg_one_pow_natAbs_eq_of_mod (show (r + 3 * s).natAbs % 2 = (r - s).natAbs % 2 by omega),
        neg_one_pow_natAbs_sub]; ring
    · simp [h]
  · intro n B hB s
    rw [← add_zero (∑ r ∈ Finset.Icc (-(B : ℤ)) B,
        if 2 * (r + 1) ^ 2 + 12 * intTri s + 1 = (n : ℤ) then cs (r + 1) * (-3 * c3 s) else 0),
      ← sum_Icc_r_odd_zero n B (by omega)
        (by nlinarith [show (B : ℤ) ≥ 8 * n + 12 by exact_mod_cast hB]) s,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _
    by_cases h : 2 * (r + 1) ^ 2 + 12 * intTri s + 1 = (n : ℤ)
    · dsimp only [c3, cs]; simp only [h, ↓reduceIte]
      rw [neg_one_pow_natAbs_eq_of_mod
          (show (r + 3 * s + 2).natAbs % 2 = (r - s).natAbs % 2 by omega),
        neg_one_pow_natAbs_sub, neg_one_pow_natAbs_eq_neg_succ r]; ring
    · simp [h]

end ThetaIdentities

end Papers.arxiv_2508_16346
