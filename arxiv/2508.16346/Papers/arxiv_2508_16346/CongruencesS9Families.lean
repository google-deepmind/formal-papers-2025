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

public import Papers.arxiv_2508_16346.CongruencesS9Basic
public import Papers.arxiv_2508_16346.QuadraticVanishing

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Infinite Prime Families of Congruences for $\overline{S_9}(n)$ and $\overline{S_9^r}(n)$

Formalization of the six infinite prime-family congruence theorems for $\overline{S_9}(n)$
(modulo $3$) and $\overline{S_9^r}(n)$ (modulo $8$, $16$, and $32$), together with their
intermediate modular $q$-series reductions, from Section 3 of K. C. Ajeyakashi, H. S. Sumanth
Bharadwaj, and S. Chandankumar, *Extending Recent Congruence Results on $t$-Schur Overpartitions*
(`arXiv:2508.16346v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_16346.dissect_six_one_schurOverpartitionSeries_nine_zmod3`
  (Eq. (3.22)),
- `Papers.arxiv_2508_16346.schurOverpartitionCount_nine_six_p_family_mod3`
  (Theorem 3.4, Eq. (3.21)),
- `Papers.arxiv_2508_16346.dissect_six_three_schurOverpartitionSeries_nine_zmod3`
  (Eq. (3.35)),
- `Papers.arxiv_2508_16346.schurOverpartitionCount_nine_six_three_p_family_mod3`
  (Eq. (3.34)),
- `Papers.arxiv_2508_16346.dissect_twentyFour_eleven_schurOverpartitionSeries_nine_zmod32`,
  `Papers.arxiv_2508_16346.dissect_twentyFour_eleven_schurOverpartitionTupleSeries_nine_zmod32`
  (Eq. (3.37)),
- `Papers.arxiv_2508_16346.schurOverpartitionTupleCount_nine_twentyFour_eleven_p_family_mod32`
  (Theorem 3.6, Eq. (3.36)),
- `Papers.arxiv_2508_16346.schurOverpartitionTupleCount_nine_eighteen_three_p_family_mod16`
  (Theorem 3.7, Eq. (3.38)),
- `Papers.arxiv_2508_16346.dissect_twelve_five_schurOverpartitionSeries_nine_zmod16`,
  `Papers.arxiv_2508_16346.dissect_twelve_five_schurOverpartitionTupleSeries_nine_zmod16`
  (Eq. (3.40)),
- `Papers.arxiv_2508_16346.schurOverpartitionTupleCount_nine_twelve_five_p_family_mod16`
  (Theorem 3.8, Eq. (3.39)),
- `Papers.arxiv_2508_16346.schurOverpartitionTupleCount_nine_six_one_p_family_mod8`
  (Eq. (3.41)).

## Source correspondence

- `t-_Schur_Overpartions.tex`: Section 3,
  Theorem 3.4 (Eq. (3.21), Eq. (3.22)), Eq. (3.34) (Eq. (3.35)),
  Theorems 3.6–3.8 (Eqs. (3.36), (3.38), (3.39)) (Eq. (3.37), Eq. (3.16), Eq. (3.40)),
  and Eq. (3.41) (Eq. (3.13)).

## Formalization Notes

None.
-/

public section

open PowerSeries (C expand dissect pentagonalSeries ramanujanPsi jacobiCubeSeries)
open scoped PowerSeries

namespace Papers.arxiv_2508_16346

/-! ### Private Helpers -/

private lemma dissect_dissect' {R : Type*} [Semiring R] (a b r₁ r₂ : ℕ) (f : R⟦X⟧) :
    dissect a r₁ (dissect b r₂ f) = dissect (b * a) (b * r₁ + r₂) f := by
  ext n; simp only [PowerSeries.coeff_dissect]; congr 1
  rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private lemma dissect_expand_zero' {R : Type*} [CommRing R] {a : ℕ} (ha : a ≠ 0) (f : R⟦X⟧) :
    dissect a 0 (expand a ha f) = f := by
  ext n; rw [PowerSeries.coeff_dissect, add_zero, PowerSeries.coeff_expand_mul]

private lemma frac_eq_of_eq_mul' {R : Type*} [CommRing R] {A B C : R⟦X⟧}
    (huB : IsUnit B) (h : A = C * B) : A * Ring.inverse B = C := by
  rw [h, mul_assoc, Ring.mul_inverse_cancel _ huB, mul_one]

private lemma map_ramanujanPsi_hom' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (ramanujanPsi R) = ramanujanPsi S := by
  ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_ramanujanPsi, PowerSeries.coeff_ramanujanPsi]
  dsimp only; split_ifs <;> simp

private lemma expand_pentagonal_cube_zmod3 (k : ℕ) [NeZero k] :
    expand k (NeZero.ne k) (pentagonalSeries (ZMod 3)) ^ 3 =
      expand (3 * k) (mul_ne_zero (NeZero.ne 3) (NeZero.ne k)) (pentagonalSeries (ZMod 3)) := by
  simpa using PowerSeries.expand_pentagonalSeries_pow_prime_pow_zmod
    Nat.prime_three (le_refl 1) (NeZero.ne k) 1

private lemma twentyFour_dvd_prime_sq_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    24 ∣ p ^ 2 - 1 := by
  have h2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h3 : p % 3 ≠ 0 := fun h ↦
    absurd (hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)) (by omega)
  have h6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have := Nat.mod_lt p (by decide : 0 < 6); interval_cases h : p % 6 <;> omega
  set q := p / 6
  rcases h6 with h | h
  · have hq : p = 6 * q + 1 := by omega
    obtain ⟨k, hk⟩ : 2 ∣ q * (3 * q + 1) := by
      rcases Nat.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (3 * q + 1), by rw [hm]; ring⟩
      · exact ⟨q * (3 * m + 2), by rw [show 3 * q + 1 = 2 * (3 * m + 2) by omega]; ring⟩
    have hp_sq : p ^ 2 = 12 * (q * (3 * q + 1)) + 1 := by rw [hq]; ring
    rw [hk] at hp_sq; exact ⟨k, by omega⟩
  · have hq : p = 6 * q + 5 := by omega
    obtain ⟨k, hk⟩ : 2 ∣ (q + 1) * (3 * q + 2) := by
      rcases Nat.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨(q + 1) * (3 * m + 1), by rw [show 3 * q + 2 = 2 * (3 * m + 1) by omega]; ring⟩
      · exact ⟨(m + 1) * (3 * q + 2), by rw [show q + 1 = 2 * (m + 1) by omega]; ring⟩
    have hp_sq : p ^ 2 = 12 * ((q + 1) * (3 * q + 2)) + 1 := by rw [hq]; ring
    rw [hk] at hp_sq; exact ⟨k, by omega⟩

private lemma twentyFour_dvd_prime_pow_even_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (k : ℕ) :
    24 ∣ p ^ (2 * k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : p ^ (2 * (k + 1)) - 1 = p ^ 2 * (p ^ (2 * k) - 1) + (p ^ 2 - 1) := by
      zify [Nat.one_le_pow (2 * k) p hp.pos, Nat.one_le_pow 2 p hp.pos,
        Nat.one_le_pow (2 * (k + 1)) p hp.pos]
      ring
    rw [h1]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (twentyFour_dvd_prime_sq_sub_one hp hp5)

private lemma idx_six_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (α n i : ℕ) :
    6 * (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 6) + 1 =
      6 * p ^ (2 * α + 2) * n + (6 * i + p) * p ^ (2 * α + 1) := by
  have hdvd : 6 ∣ p ^ (2 * α + 2) - 1 :=
    dvd_trans (by decide : 6 ∣ 24)
      (by simpa [mul_add] using twentyFour_dvd_prime_pow_even_sub_one hp hp5 (α + 1))
  have hmul : 6 * ((p ^ (2 * α + 2) - 1) / 6) = p ^ (2 * α + 2) - 1 :=
    Nat.mul_div_cancel' hdvd
  have hge : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ p hp.pos
  have hpow : (p : ℤ) ^ (2 * α + 2) = (p : ℤ) * (p : ℤ) ^ (2 * α + 1) := by rw [pow_succ']
  zify [hge] at hmul ⊢
  linear_combination hmul + hpow

private lemma idx_six_three {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (α n i : ℕ) :
    6 * (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 2) + 3 =
      6 * p ^ (2 * α + 2) * n + (6 * i + 3 * p) * p ^ (2 * α + 1) := by
  have hdvd : 2 ∣ p ^ (2 * α + 2) - 1 :=
    dvd_trans (by decide : 2 ∣ 24)
      (by simpa [mul_add] using twentyFour_dvd_prime_pow_even_sub_one hp hp5 (α + 1))
  have hmul : 2 * ((p ^ (2 * α + 2) - 1) / 2) = p ^ (2 * α + 2) - 1 :=
    Nat.mul_div_cancel' hdvd
  have hge : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ p hp.pos
  have hpow : (p : ℤ) ^ (2 * α + 2) = (p : ℤ) * (p : ℤ) ^ (2 * α + 1) := by rw [pow_succ']
  zify [hge] at hmul ⊢
  linear_combination 3 * hmul + 3 * hpow

private lemma idx_twentyFour_eleven {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (α n i : ℕ) :
    24 * (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i +
        (2 + 9) * (p ^ (2 * α + 2) - 1) / 24) + 11 =
      24 * p ^ (2 * α + 2) * n + (24 * i + 11 * p) * p ^ (2 * α + 1) := by
  have hdvd : 24 ∣ p ^ (2 * α + 2) - 1 := by
    simpa [mul_add] using twentyFour_dvd_prime_pow_even_sub_one hp hp5 (α + 1)
  have hmul : 24 * ((2 + 9) * (p ^ (2 * α + 2) - 1) / 24) = 11 * (p ^ (2 * α + 2) - 1) := by
    rw [show 2 + 9 = 11 by rfl, Nat.mul_div_cancel' (dvd_mul_of_dvd_right hdvd 11)]
  have hge : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ p hp.pos
  have hpow : (p : ℤ) ^ (2 * α + 2) = (p : ℤ) * (p : ℤ) ^ (2 * α + 1) := by rw [pow_succ']
  zify [hge] at hmul ⊢
  linear_combination hmul + 11 * hpow

private lemma idx_eighteen_three {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (α n i : ℕ) :
    18 * (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 6) + 3 =
      18 * p ^ (2 * α + 2) * n + 3 * (6 * i + p) * p ^ (2 * α + 1) := by
  have h6 := idx_six_one hp hp5 α n i
  zify at h6 ⊢
  linear_combination 3 * h6

private lemma idx_twelve_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (α n i : ℕ) :
    12 * (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i +
        (1 + 9) * (p ^ (2 * α + 2) - 1) / 24) + 5 =
      12 * p ^ (2 * α + 2) * n + (12 * i + 5 * p) * p ^ (2 * α + 1) := by
  obtain ⟨c, hc⟩ := by
    simpa [mul_add] using twentyFour_dvd_prime_pow_even_sub_one hp hp5 (α + 1)
  have hdiv : (1 + 9) * (p ^ (2 * α + 2) - 1) / 24 = 10 * c := by
    rw [hc, show (1 + 9) * (24 * c) = 24 * (10 * c) by ring, Nat.mul_div_right _ (by decide)]
  have hge : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ p hp.pos
  have hpow : (p : ℤ) ^ (2 * α + 2) = (p : ℤ) * (p : ℤ) ^ (2 * α + 1) := by rw [pow_succ']
  rw [hdiv]
  zify [hge] at hc ⊢
  linear_combination -5 * hc + 5 * hpow

private lemma zmod_mul_eq_zero_of_two_dvd {m n : ℕ} (hmn : 2 * m = n) {a : ℤ} (h2 : (2 : ℤ) ∣ a) :
    (m : ZMod n) * (Int.castRingHom (ZMod n) a) = 0 := by
  subst hmn
  obtain ⟨t, rfl⟩ := h2
  calc (m : ZMod (2 * m)) * (Int.castRingHom (ZMod (2 * m)) (2 * t))
      = ((2 * m : ℕ) : ZMod (2 * m)) * (t : ZMod (2 * m)) := by
          rw [map_mul, map_ofNat, eq_intCast, Nat.cast_mul, Nat.cast_ofNat]; ring
    _ = 0 := by rw [ZMod.natCast_self, zero_mul]

/-! ### Prime-Family Congruences Modulo $3$ for $\overline{S_9}(n)$ -/

section ModThreeFamilies

/-- Modular $6$-dissection in `(ZMod 3)⟦X⟧`:
`dissect 6 1 (schurOverpartitionSeries 9 (ZMod 3)) = 2 * (f_1 * f_3)`. -/
theorem dissect_six_one_schurOverpartitionSeries_nine_zmod3 :
    dissect 6 1 (schurOverpartitionSeries 9 (ZMod 3)) =
      2 * (pentagonalSeries (ZMod 3) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3))) := by
  rw [dissect_six_one_schurOverpartitionSeries_nine (ZMod 3)]
  refine congrArg (2 * ·) ?_
  have hu1 : IsUnit (pentagonalSeries (ZMod 3)) := PowerSeries.isUnit_pentagonalSeries (ZMod 3)
  have hu6 : IsUnit (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3))) := isUnit_expand_E 6
  refine frac_eq_of_eq_mul' ((hu1.pow 8).mul (hu6.pow 2)) ?_
  have h1 : pentagonalSeries (ZMod 3) ^ 3 = expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) := by
    simpa [PowerSeries.expand_one] using expand_pentagonal_cube_zmod3 1
  have h2 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 3 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) := expand_pentagonal_cube_zmod3 2
  calc expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 6 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) ^ 4
      = (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 3) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) ^ 3 := by ring
    _ = expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) *
          (pentagonalSeries (ZMod 3) ^ 3) ^ 3 := by rw [h2, ← h1]
    _ = pentagonalSeries (ZMod 3) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) *
          (pentagonalSeries (ZMod 3) ^ 8 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 2) := by ring

/-- Infinite prime family of congruences modulo `3` for `\overline{S_9}`:
for prime `p ≥ 5` with `legendreSym p (-3) = -1` and `1 ≤ i < p`,
`\overline{S_9}(6 p^{2α+2} n + (6i + p) p^{2α+1}) ≡ 0 [MOD 3]`. -/
theorem schurOverpartitionCount_nine_six_p_family_mod3 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hleg : legendreSym p (-3) = -1) (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionCount 9 (6 * p ^ (2 * α + 2) * n + (6 * i + p) * p ^ (2 * α + 1)) ≡
      0 [MOD 3] := by
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 6
  rw [← idx_six_one Fact.out hp5 α n i]
  have hvan := coeff_E1_E3_vanish_p hp5 hleg α n i hi1 hip
  have hmap : pentagonalSeries (ZMod 3) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) =
      PowerSeries.map (Int.castRingHom (ZMod 3))
        (pentagonalSeries ℤ * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) := by
    rw [map_mul, PowerSeries.map_expand, map_pentagonalSeries_hom]
  have hc := congrArg (PowerSeries.coeff N) dissect_six_one_schurOverpartitionSeries_nine_zmod3
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (2 : (ZMod 3)⟦X⟧) = C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    hvan, map_zero, mul_zero, ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

/-- Modular $6$-dissection in `(ZMod 3)⟦X⟧`:
`dissect 6 3 (schurOverpartitionSeries 9 (ZMod 3)) = 4 * (ψ(q) * ψ(q^3))`. -/
theorem dissect_six_three_schurOverpartitionSeries_nine_zmod3 :
    dissect 6 3 (schurOverpartitionSeries 9 (ZMod 3)) =
      4 * (ramanujanPsi (ZMod 3) *
        expand 3 (NeZero.ne 3) (ramanujanPsi (ZMod 3))) := by
  rw [dissect_six_three_schurOverpartitionSeries_nine (ZMod 3)]
  refine congrArg (4 * ·) ?_
  have hu1 : IsUnit (pentagonalSeries (ZMod 3)) := PowerSeries.isUnit_pentagonalSeries (ZMod 3)
  have hu3 : IsUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3))) := isUnit_expand_E 3
  refine frac_eq_of_eq_mul' (hu1.pow 7) ?_
  refine hu3.mul_right_cancel ?_
  have h1 : pentagonalSeries (ZMod 3) ^ 3 = expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) := by
    simpa [PowerSeries.expand_one] using expand_pentagonal_cube_zmod3 1
  have h2 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 3 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) := expand_pentagonal_cube_zmod3 2
  have hpsi1 := pentagonalSeries_sq_eq_ramanujanPsi_mul (ZMod 3)
  have hpsi3 : expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 2 =
      expand 3 (NeZero.ne 3) (ramanujanPsi (ZMod 3)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) := by
    have h := congrArg (expand 3 (NeZero.ne 3)) hpsi1
    rw [map_pow, map_mul, expand_expand_eq'] at h
    exact h
  calc expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 5 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3))
      = expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 2 *
          (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 3 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3))) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) ^ 2 := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 2 *
          (pentagonalSeries (ZMod 3) ^ 3) ^ 2 := by rw [h2, ← h1]; ring
    _ = (ramanujanPsi (ZMod 3) * pentagonalSeries (ZMod 3)) *
          (expand 3 (NeZero.ne 3) (ramanujanPsi (ZMod 3)) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3))) *
          (pentagonalSeries (ZMod 3) ^ 3) ^ 2 := by rw [hpsi1, hpsi3]
    _ = ramanujanPsi (ZMod 3) * expand 3 (NeZero.ne 3) (ramanujanPsi (ZMod 3)) *
          pentagonalSeries (ZMod 3) ^ 7 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) := by ring

/-- Infinite prime family of congruences modulo `3` for `\overline{S_9}`:
for prime `p ≡ 5 [MOD 6]` and `1 ≤ i < p`,
`\overline{S_9}(6 p^{2α+2} n + (6i + 3p) p^{2α+1}) ≡ 0 [MOD 3]`. -/
theorem schurOverpartitionCount_nine_six_three_p_family_mod3 {p : ℕ} [Fact p.Prime]
    (hp6 : p % 6 = 5) (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionCount 9 (6 * p ^ (2 * α + 2) * n + (6 * i + 3 * p) * p ^ (2 * α + 1)) ≡
      0 [MOD 3] := by
  obtain ⟨hp5, hleg⟩ := legendreSym_neg_three_of_mod_six_eq_five hp6
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 2
  rw [← idx_six_three Fact.out hp5 α n i]
  have hvan := coeff_psi1_psi3_vanish_p hp5 hleg α n i hi1 hip
  have hmap : ramanujanPsi (ZMod 3) * expand 3 (NeZero.ne 3) (ramanujanPsi (ZMod 3)) =
      PowerSeries.map (Int.castRingHom (ZMod 3))
        (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) := by
    rw [map_mul, PowerSeries.map_expand, map_ramanujanPsi_hom']
  have hc := congrArg (PowerSeries.coeff N) dissect_six_three_schurOverpartitionSeries_nine_zmod3
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (4 : (ZMod 3)⟦X⟧) = C 4 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    hvan, map_zero, mul_zero, ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

end ModThreeFamilies

/-! ### Prime-Family Congruences Modulo $8$, $16$, and $32$ for $\overline{S_9^r}(n)$ -/

section ModTwoPowerFamilies

/-- Modular $24$-dissection in `(ZMod 32)⟦X⟧`:
`dissect 24 11 (schurOverpartitionSeries 9 (ZMod 32)) = 16 * (f_2 * f_3^3)`. -/
theorem dissect_twentyFour_eleven_schurOverpartitionSeries_nine_zmod32 :
    dissect 24 11 (schurOverpartitionSeries 9 (ZMod 32)) =
      16 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 32)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 32)) ^ 3) := by
  have h := congrArg (dissect 2 0) dissect_twelve_eleven_schurOverpartitionSeries_nine_zmod32
  rw [dissect_dissect'] at h
  have hrhs : (16 : (ZMod 32)⟦X⟧) *
      (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 32)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 32)) ^ 3) =
      expand 2 (NeZero.ne 2)
        (16 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 32)) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 32)) ^ 3)) := by
    simp only [map_mul, map_ofNat, map_pow, expand_expand_eq']
  rw [hrhs, dissect_expand_zero'] at h
  simpa using h

/-- Tuple-series $24$-dissection in `(ZMod 32)⟦X⟧` for `(16 * m + 1)`-tuples:
`dissect 24 11 (schurOverpartitionTupleSeries 9 (16 * m + 1) (ZMod 32)) = 16 * (f_2 * f_3^3)`. -/
theorem dissect_twentyFour_eleven_schurOverpartitionTupleSeries_nine_zmod32 (m : ℕ) :
    dissect 24 11 (schurOverpartitionTupleSeries 9 (16 * m + 1) (ZMod 32)) =
      16 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 32)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 32)) ^ 3) := by
  have h := schurOverpartitionTupleSeries_two_pow_mul_add_zmod (t := 9) ⟨4, rfl⟩ (by decide) 4 1 m
  rw [show 2 ^ 4 = 16 by decide, show 2 ^ (4 + 1) = 32 by decide] at h
  rw [h, schurOverpartitionTupleSeries_eq_pow, pow_one,
    dissect_twentyFour_eleven_schurOverpartitionSeries_nine_zmod32]

/-- Infinite prime family of congruences modulo `32` for `\overline{S_9^{16m + 1}}`:
for prime `p ≥ 5` with `legendreSym p (-18) = -1` and `1 ≤ i < p`,
`\overline{S_9^{16m + 1}}(24 p^{2α+2} n + (24i + 11p) p^{2α+1}) ≡ 0 [MOD 32]`. -/
theorem schurOverpartitionTupleCount_nine_twentyFour_eleven_p_family_mod32 {p : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hleg : legendreSym p (-18) = -1) (α n m i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionTupleCount 9 (16 * m + 1)
        (24 * p ^ (2 * α + 2) * n + (24 * i + 11 * p) * p ^ (2 * α + 1)) ≡ 0 [MOD 32] := by
  set K := 24 * p ^ (2 * α + 2) * n + (24 * i + 11 * p) * p ^ (2 * α + 1)
  have hred : schurOverpartitionTupleCount 9 (16 * m + 1) K ≡
      schurOverpartitionCount 9 K [MOD 32] := by
    simpa [schurOverpartitionTupleCount_one] using
      schurOverpartitionTupleCount_two_pow_mul_add_modEq 9 ⟨4, rfl⟩ (by decide) 4 1 m K
  refine hred.trans ?_
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (2 + 9) * (p ^ (2 * α + 2) - 1) / 24
  have hK : 24 * N + 11 = K := idx_twentyFour_eleven Fact.out hp5 α n i
  rw [← hK]
  have hvan : PowerSeries.coeff N
      (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
        expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) = 0 :=
    coeff_E_mul_psi3_vanish_p (d := 2) (NeZero.ne 2) hp5 (by simpa using hleg) α n i hi1 hip
  have hmod2 : PowerSeries.coeff N
      (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3) ≡ 0 [ZMOD 2] := by
    rw [← map_pow, PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries ℤ, ← hvan]
    exact coeff_mul_expand_jacobiCubeSeries_modEq_two
      (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) (NeZero.ne 3) N
  have hdvd2 : (2 : ℤ) ∣ PowerSeries.coeff N
      (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3) :=
    Int.modEq_zero_iff_dvd.mp hmod2
  have hmap : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 32)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 32)) ^ 3 =
      PowerSeries.map (Int.castRingHom (ZMod 32))
        (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
          expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3) := by
    rw [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_expand, map_pentagonalSeries_hom]
  have hc := congrArg (PowerSeries.coeff N)
    dissect_twentyFour_eleven_schurOverpartitionSeries_nine_zmod32
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (16 : (ZMod 32)⟦X⟧) = C 16 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map] at hc
  rw [← Nat.cast_ofNat (n := 16), zmod_mul_eq_zero_of_two_dvd (m := 16) (n := 32) rfl hdvd2,
    ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

/-- Infinite prime family of congruences modulo `16` for `\overline{S_9^{8m + 1}}`:
for prime `p ≥ 5` with `legendreSym p (-3) = -1` and `1 ≤ i < p`,
`\overline{S_9^{8m + 1}}(18 p^{2α+2} n + 3(6i + p) p^{2α+1}) ≡ 0 [MOD 16]`. -/
theorem schurOverpartitionTupleCount_nine_eighteen_three_p_family_mod16 {p : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hleg : legendreSym p (-3) = -1) (α n m i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionTupleCount 9 (8 * m + 1)
        (18 * p ^ (2 * α + 2) * n + 3 * (6 * i + p) * p ^ (2 * α + 1)) ≡ 0 [MOD 16] := by
  set K := 18 * p ^ (2 * α + 2) * n + 3 * (6 * i + p) * p ^ (2 * α + 1)
  have hred : schurOverpartitionTupleCount 9 (8 * m + 1) K ≡
      schurOverpartitionCount 9 K [MOD 16] := by
    simpa [schurOverpartitionTupleCount_one] using
      schurOverpartitionTupleCount_two_pow_mul_add_modEq 9 ⟨4, rfl⟩ (by decide) 3 1 m K
  refine hred.trans ?_
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 6
  have hK : 18 * N + 3 = K := idx_eighteen_three Fact.out hp5 α n i
  rw [← hK]
  have hvan := coeff_E2_sq_vanish_p hp5 hleg α n i hi1 hip
  have hmap : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 =
      PowerSeries.map (Int.castRingHom (ZMod 16))
        (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) := by
    rw [map_pow, PowerSeries.map_expand, map_pentagonalSeries_hom]
  have hc := congrArg (PowerSeries.coeff N)
    dissect_eighteen_three_schurOverpartitionSeries_nine_zmod16
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (4 : (ZMod 16)⟦X⟧) = C 4 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    hvan, map_zero, mul_zero, ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

/-- Modular $12$-dissection in `(ZMod 16)⟦X⟧`:
`dissect 12 5 (schurOverpartitionSeries 9 (ZMod 16)) = 8 * (f_1 * f_3^3)`. -/
theorem dissect_twelve_five_schurOverpartitionSeries_nine_zmod16 :
    dissect 12 5 (schurOverpartitionSeries 9 (ZMod 16)) =
      8 * (pentagonalSeries (ZMod 16) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 3) := by
  have h := congrArg (dissect 2 0) dissect_six_five_schurOverpartitionSeries_nine_zmod16
  rw [dissect_dissect'] at h
  have hrhs : (8 : (ZMod 16)⟦X⟧) *
      (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 3) =
      expand 2 (NeZero.ne 2)
        (8 * (pentagonalSeries (ZMod 16) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 3)) := by
    simp only [map_mul, map_ofNat, map_pow, expand_expand_eq']
  rw [hrhs, dissect_expand_zero'] at h
  simpa using h

/-- Tuple-series $12$-dissection in `(ZMod 16)⟦X⟧` for `(8 * m + 1)`-tuples:
`dissect 12 5 (schurOverpartitionTupleSeries 9 (8 * m + 1) (ZMod 16)) = 8 * (f_1 * f_3^3)`. -/
theorem dissect_twelve_five_schurOverpartitionTupleSeries_nine_zmod16 (m : ℕ) :
    dissect 12 5 (schurOverpartitionTupleSeries 9 (8 * m + 1) (ZMod 16)) =
      8 * (pentagonalSeries (ZMod 16) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 3) := by
  have h := schurOverpartitionTupleSeries_two_pow_mul_add_zmod (t := 9) ⟨4, rfl⟩ (by decide) 3 1 m
  rw [show 2 ^ 3 = 8 by decide, show 2 ^ (3 + 1) = 16 by decide] at h
  rw [h, schurOverpartitionTupleSeries_eq_pow, pow_one,
    dissect_twelve_five_schurOverpartitionSeries_nine_zmod16]

/-- Infinite prime family of congruences modulo `16` for `\overline{S_9^{8m + 1}}`:
for prime `p ≥ 5` with `legendreSym p (-9) = -1` and `1 ≤ i < p`,
`\overline{S_9^{8m + 1}}(12 p^{2α+2} n + (12i + 5p) p^{2α+1}) ≡ 0 [MOD 16]`. -/
theorem schurOverpartitionTupleCount_nine_twelve_five_p_family_mod16 {p : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hleg : legendreSym p (-9) = -1) (α n m i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionTupleCount 9 (8 * m + 1)
        (12 * p ^ (2 * α + 2) * n + (12 * i + 5 * p) * p ^ (2 * α + 1)) ≡ 0 [MOD 16] := by
  set K := 12 * p ^ (2 * α + 2) * n + (12 * i + 5 * p) * p ^ (2 * α + 1)
  have hred : schurOverpartitionTupleCount 9 (8 * m + 1) K ≡
      schurOverpartitionCount 9 K [MOD 16] := by
    simpa [schurOverpartitionTupleCount_one] using
      schurOverpartitionTupleCount_two_pow_mul_add_modEq 9 ⟨4, rfl⟩ (by decide) 3 1 m K
  refine hred.trans ?_
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (1 + 9) * (p ^ (2 * α + 2) - 1) / 24
  have hK : 12 * N + 5 = K := idx_twelve_five Fact.out hp5 α n i
  rw [← hK]
  have hvan : PowerSeries.coeff N
      (pentagonalSeries ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) = 0 := by
    simpa only [PowerSeries.expand_one, AlgHom.coe_id, id_eq] using
      coeff_E_mul_psi3_vanish_p (d := 1) one_ne_zero hp5 (by simpa using hleg) α n i hi1 hip
  have hmod2 : PowerSeries.coeff N
      (pentagonalSeries ℤ * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3) ≡ 0 [ZMOD 2] := by
    rw [← map_pow, PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries ℤ, ← hvan]
    exact coeff_mul_expand_jacobiCubeSeries_modEq_two (pentagonalSeries ℤ) (NeZero.ne 3) N
  have hdvd2 : (2 : ℤ) ∣ PowerSeries.coeff N
      (pentagonalSeries ℤ * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3) :=
    Int.modEq_zero_iff_dvd.mp hmod2
  have hmap : pentagonalSeries (ZMod 16) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 3 =
      PowerSeries.map (Int.castRingHom (ZMod 16))
        (pentagonalSeries ℤ * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3) := by
    rw [map_mul, map_pow, PowerSeries.map_expand, map_pentagonalSeries_hom]
  have hc := congrArg (PowerSeries.coeff N)
    dissect_twelve_five_schurOverpartitionSeries_nine_zmod16
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (8 : (ZMod 16)⟦X⟧) = C 8 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map] at hc
  rw [← Nat.cast_ofNat (n := 8), zmod_mul_eq_zero_of_two_dvd (m := 8) (n := 16) rfl hdvd2,
    ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

/-- Infinite prime family of congruences modulo `8` for `\overline{S_9^{4m + 1}}`:
for prime `p ≥ 5` with `legendreSym p (-3) = -1` and `1 ≤ i < p`,
`\overline{S_9^{4m + 1}}(6 p^{2α+2} n + (6i + p) p^{2α+1}) ≡ 0 [MOD 8]`. -/
theorem schurOverpartitionTupleCount_nine_six_one_p_family_mod8 {p : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hleg : legendreSym p (-3) = -1) (α n m i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionTupleCount 9 (4 * m + 1)
        (6 * p ^ (2 * α + 2) * n + (6 * i + p) * p ^ (2 * α + 1)) ≡ 0 [MOD 8] := by
  set K := 6 * p ^ (2 * α + 2) * n + (6 * i + p) * p ^ (2 * α + 1)
  have hred : schurOverpartitionTupleCount 9 (4 * m + 1) K ≡
      schurOverpartitionCount 9 K [MOD 8] := by
    simpa [schurOverpartitionTupleCount_one] using
      schurOverpartitionTupleCount_two_pow_mul_add_modEq 9 ⟨4, rfl⟩ (by decide) 2 1 m K
  refine hred.trans ?_
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 6
  have hK : 6 * N + 1 = K := idx_six_one Fact.out hp5 α n i
  rw [← hK]
  have hvan := coeff_E2_sq_vanish_p hp5 hleg α n i hi1 hip
  have hmap : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 =
      PowerSeries.map (Int.castRingHom (ZMod 8))
        (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) := by
    rw [map_pow, PowerSeries.map_expand, map_pentagonalSeries_hom]
  have hc := congrArg (PowerSeries.coeff N)
    dissect_six_one_schurOverpartitionSeries_nine_zmod8
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (2 : (ZMod 8)⟦X⟧) = C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    hvan, map_zero, mul_zero, ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

end ModTwoPowerFamilies

end Papers.arxiv_2508_16346
