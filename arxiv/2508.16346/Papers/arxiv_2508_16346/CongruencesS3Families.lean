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
public import Papers.arxiv_2508_16346.CongruencesS3Mod4And8
public import Papers.arxiv_2508_16346.CongruencesS3Mod12And24
public import Papers.arxiv_2508_16346.QuadraticVanishing

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Infinite Prime Families of Congruences for $\overline{S_3}(n)$ and $\overline{S_3^r}(n)$

Formalization of all eight infinite prime-family congruence theorems for $\overline{S_3}(n)$
(modulo $12$, $24$, and $32$) and $\overline{S_3^r}(n)$ (modulo $8$, $16$, and $32$), together
with their intermediate modular $q$-series reductions and the counterexample and sharp repair for
Theorem 4.4 (Eq. (4.79)), from Section 4 (lines 960–1264) of K. C. Ajeyakashi, H. S. Sumanth
Bharadwaj, and S. Chandankumar, *Extending Recent Congruence Results on $t$-Schur Overpartitions*
(`arXiv:2508.16346v1`), under standard Lean axioms.

## Main declarations

- Repaired Theorem 4.4 (Eq. (4.79)) and counterexamples:
  `Papers.arxiv_2508_16346.dissect_twelve_eleven_schurOverpartitionSeries_three_zmod32`
  (repaired Eq. (4.80)), `Papers.arxiv_2508_16346.s55_literal_false`,
  `Papers.arxiv_2508_16346.dissect_twentyFour_eleven_schurOverpartitionSeries_three_zmod32`
  (repaired Eq. (4.81)), `Papers.arxiv_2508_16346.d42_literal_false`,
  `Papers.arxiv_2508_16346.schurOverpartitionTupleCount_three_twentyFour_eleven_p_family_mod32`,
  `Papers.arxiv_2508_16346.d41_literal_false`.
- Theorem 4.5 (Eqs. (4.92), (4.93), series Eqs. (4.94)–(4.96)):
  `Papers.arxiv_2508_16346.dissect_twelve_seven_schurOverpartitionSeries_three_zmod32`
  (Eq. (4.94)),
  `Papers.arxiv_2508_16346.dissect_twentyFour_seven_schurOverpartitionSeries_three_zmod32`
  (Eq. (4.95)),
  `Papers.arxiv_2508_16346.dissect_twentyFour_nineteen_schurOverpartitionSeries_three_zmod32`
  (Eq. (4.96)),
  `Papers.arxiv_2508_16346.schurOverpartitionCount_three_twentyFour_seven_p_family_mod32`,
  `Papers.arxiv_2508_16346.schurOverpartitionTupleCount_three_twentyFour_nineteen_p_family_mod32`.
- Theorem 4.6 (Eq. (4.97)):
  `Papers.arxiv_2508_16346.schurOverpartitionCount_three_fortyEight_ten_p_family_mod24`.
- Theorem 4.7 (Eq. (4.98), series Eq. (4.99)):
  `Papers.arxiv_2508_16346.dissect_fortyEight_twentyTwo_schurOverpartitionSeries_three_zmod16`,
  `Papers.arxiv_2508_16346.schurOverpartitionTupleCount_three_fortyEight_twentyTwo_p_family_mod16`.
- Theorem 4.8 (Eq. (4.100)):
  `Papers.arxiv_2508_16346.schurOverpartitionCount_three_thirtySix_six_p_family_mod12`.
- Theorem 4.9 (Eq. (4.101), series Eq. (4.102)):
  `Papers.arxiv_2508_16346.dissect_fortyEight_six_schurOverpartitionSeries_three_zmod12`,
  `Papers.arxiv_2508_16346.schurOverpartitionCount_three_fortyEight_six_p_family_mod12`.
- Theorem 4.10 (Eq. (4.103)):
  `Papers.arxiv_2508_16346.schurOverpartitionTupleCount_three_six_one_p_family_mod8`.
- Theorem 4.11 (Eq. (4.104)):
  `Papers.arxiv_2508_16346.schurOverpartitionTupleCount_three_twentyFour_six_p_family_mod8`.

## Source correspondence

- `t-_Schur_Overpartions.tex`: Section 4, lines 960–1264.

## Formalization Notes

- In the proof of Theorem 4.4 (Eq. (4.79), lines 960–1021), Eq. (4.80) (line 970) drops
  a factor of $f_8$ when reducing Eq. (1.5) modulo $32$ (`s55_literal_false` witnesses the
  mismatch at $n = 8$, difference $16$), causing Eq. (4.81) (line 974) to display
  $16 \psi(q) f_4$ instead of $16 \psi(q) f_8$ (`d42_literal_false` at $n = 4$) and the theorem
  statement Eq. (4.79) to assert vanishing on $24 p^{2\alpha+2} n + (24i + 7p) p^{2\alpha+1} + 4$
  with $p \equiv 5 \pmod{6}$ rather than $24 p^{2\alpha+2} n + (24i + 11p) p^{2\alpha+1}$ with
  $\left(\frac{-6}{p}\right) = -1$. `d41_literal_false` refutes the printed formula at
  $p = 5, m = 0, \alpha = 0, n = 0, i = 2$ (argument $419$, where
  $\overline{S_3}(419) \equiv 16 \not\equiv 0 \pmod{32}$), while
  `schurOverpartitionTupleCount_three_twentyFour_eleven_p_family_mod32` proves the sharp repair.
-/

public section

open PowerSeries (X C expand dissect pentagonalSeries ramanujanPsi jacobiCubeSeries)
open scoped Finset PowerSeries

namespace Papers.arxiv_2508_16346

/-! ### Private Modular Series and Arithmetic Helpers -/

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
  ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_ramanujanPsi, PowerSeries.coeff_ramanujanPsi]
  dsimp only; split_ifs <;> simp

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

private lemma frac_eq_of_eq_mul {R : Type*} [CommRing R] {A B C : R⟦X⟧}
    (huB : IsUnit B) (h : A = C * B) : A * Ring.inverse B = C := by
  rw [h, mul_assoc, Ring.mul_inverse_cancel _ huB, mul_one]

private lemma mul_frac_eq_mul_frac {R : Type*} [CommRing R] {p q r s b d : R⟦X⟧}
    (hb : IsUnit b) (hd : IsUnit d) (h : p * q * d = r * s * b) :
    p * (q * Ring.inverse b) = r * (s * Ring.inverse d) := by
  rw [← mul_assoc, ← mul_assoc]; exact frac_eq_frac hb hd h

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

private lemma zmod_mul_eq_zero_of_two_dvd {m n : ℕ} (hmn : 2 * m = n) {a : ℤ} (h2 : (2 : ℤ) ∣ a) :
    (m : ZMod n) * (Int.castRingHom (ZMod n) a) = 0 := by
  subst hmn
  obtain ⟨t, rfl⟩ := h2
  calc (m : ZMod (2 * m)) * (Int.castRingHom (ZMod (2 * m)) (2 * t))
      = ((2 * m : ℕ) : ZMod (2 * m)) * (t : ZMod (2 * m)) := by
          rw [map_mul, map_ofNat, eq_intCast, Nat.cast_mul, Nat.cast_ofNat]; ring
    _ = 0 := by rw [ZMod.natCast_self, zero_mul]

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

private lemma idx_mul_add_div24 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (A B r α n i : ℕ)
    (hAB : A * B = 24 * r) :
    A * (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + B * (p ^ (2 * α + 2) - 1) / 24) + r =
      A * p ^ (2 * α + 2) * n + (A * i + r * p) * p ^ (2 * α + 1) := by
  obtain ⟨c, hc⟩ := by
    simpa [mul_add] using twentyFour_dvd_prime_pow_even_sub_one hp hp5 (α + 1)
  have hdiv : B * (p ^ (2 * α + 2) - 1) / 24 = B * c := by
    rw [hc, show B * (24 * c) = 24 * (B * c) by ring, Nat.mul_div_right _ (by decide)]
  rw [hdiv]
  have hge : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ p hp.pos
  have hpow : (p : ℤ) ^ (2 * α + 2) = (p : ℤ) * (p : ℤ) ^ (2 * α + 1) := by rw [pow_succ']
  zify [hge] at hc ⊢
  zify at hAB
  linear_combination (c : ℤ) * hAB - (r : ℤ) * hc + (r : ℤ) * hpow

private lemma idx_mul_add_div {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (A D q r α n i : ℕ)
    (hDq : D * q = 24) (hA : A = r * D) :
    A * (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / D) + r =
      A * p ^ (2 * α + 2) * n + (A * i + r * p) * p ^ (2 * α + 1) := by
  obtain ⟨c, hc⟩ := by
    simpa [mul_add] using twentyFour_dvd_prime_pow_even_sub_one hp hp5 (α + 1)
  have hDpos : 0 < D := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hDq
  have hdiv : (p ^ (2 * α + 2) - 1) / D = q * c := by
    rw [hc, ← hDq, show D * q * c = D * (q * c) by ring, Nat.mul_div_right _ hDpos]
  rw [hdiv, hA]
  have hge : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ p hp.pos
  have hpow : (p : ℤ) ^ (2 * α + 2) = (p : ℤ) * (p : ℤ) ^ (2 * α + 1) := by rw [pow_succ']
  zify [hge] at hc ⊢
  zify at hDq
  linear_combination (r : ℤ) * (c : ℤ) * hDq - (r : ℤ) * hc + (r : ℤ) * hpow

/-! ### Theorem 4.4 (Eq. (4.79)) — Repaired Series, Sharp Family, and Counterexamples -/

section TheoremReff

/-- Repaired Eq. (4.80) in `(ZMod 32)⟦X⟧`:
`dissect 12 11 (S_3) = 16 f_2^3 f_3^3 f_8 f_1^{-1}` (source Eq. (4.80) omits `f_8`). -/
theorem dissect_twelve_eleven_schurOverpartitionSeries_three_zmod32 :
    dissect 12 11 (schurOverpartitionSeries 3 (ZMod 32)) =
      16 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 32)) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 32)) ^ 3 *
        expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 32)) *
        Ring.inverse (pentagonalSeries (ZMod 32))) := by
  rw [dissect_twelve_eleven_schurOverpartitionSeries_three]; simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 32) 16 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ (isUnit_E1.pow 9),
    map_ringInverse_ps _ isUnit_E1, map_pentagonalSeries_hom, map_pser]
  refine frac_eq_frac (isUnit_E1.pow 9) isUnit_E1 ?_
  calc pser (ZMod 2) 2 ^ 3 * pser (ZMod 2) 3 * pser (ZMod 2) 4 ^ 4 * pser (ZMod 2) 6 *
        pentagonalSeries (ZMod 2)
      = pser (ZMod 2) 2 ^ 3 * pser (ZMod 2) 3 * (pser (ZMod 2) 4 ^ 2) ^ 2 *
          pser (ZMod 2) 3 ^ 2 * pentagonalSeries (ZMod 2) := by
          rw [pser_sq_zmod2 3]; ring
    _ = pser (ZMod 2) 2 ^ 3 * pser (ZMod 2) 3 ^ 3 * pser (ZMod 2) 8 *
          ((pser (ZMod 2) 4 ^ 2) * pentagonalSeries (ZMod 2)) := by
          rw [pser_sq_zmod2 4]; ring
    _ = pser (ZMod 2) 2 ^ 3 * pser (ZMod 2) 3 ^ 3 * pser (ZMod 2) 8 *
          pentagonalSeries (ZMod 2) ^ 9 := by
          rw [← pser_sq_zmod2 2, ← E1_sq_zmod2]; ring

/-- Counterexample showing literal Eq. (4.80) (source line 970, omitting `f_8`) fails modulo
`32` at `n = 8` (difference `16`). -/
theorem s55_literal_false :
    ∃ n : ℕ,
      (dissect 12 11 (schurOverpartitionSeries 3 (ZMod 32))).coeff n ≠
        (16 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 32)) ^ 3 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 32)) ^ 3 *
          Ring.inverse (pentagonalSeries (ZMod 32)))).coeff n := by
  refine ⟨8, ?_⟩
  rw [dissect_twelve_eleven_schurOverpartitionSeries_three_zmod32]; simp only [← pser_def]
  set A := pser (ZMod 32) 2 ^ 3 * pser (ZMod 32) 3 ^ 3 * Ring.inverse (pentagonalSeries (ZMod 32))
  intro heq
  have hdiff : (16 * (A * (1 - pser (ZMod 32) 8))).coeff 8 = 0 := by
    have hsub : 16 * (A * (1 - pser (ZMod 32) 8)) =
        16 * A - 16 * (pser (ZMod 32) 2 ^ 3 * pser (ZMod 32) 3 ^ 3 * pser (ZMod 32) 8 *
          Ring.inverse (pentagonalSeries (ZMod 32))) := by dsimp only [A]; ring
    rw [hsub, map_sub, heq, sub_self]
  have hA0 : A.coeff 0 = 1 := by
    have hinv0 : PowerSeries.constantCoeff (Ring.inverse (pentagonalSeries (ZMod 32))) = 1 :=
      cc_inv_of_cc_one isUnit_E1 (PowerSeries.constantCoeff_pentagonalSeries _)
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [A, map_mul, map_pow, constantCoeff_pser 2, constantCoeff_pser 3, hinv0]; decide
  have hE8_0 : (pser (ZMod 32) 8).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact constantCoeff_pser 8
  have hE8_lt : ∀ k : ℕ, 1 ≤ k → k < 8 → (pser (ZMod 32) 8).coeff k = 0 := fun k hk1 hk8 ↦ by
    rw [pser_def]
    exact PowerSeries.coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ fun hd ↦ by
      have := Nat.le_of_dvd hk1 hd; omega
  have hE8_8 : (pser (ZMod 32) 8).coeff 8 = -1 := by
    change (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 32))).coeff (8 * 1) = -1
    rw [PowerSeries.coeff_expand_mul]
    simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal (R := ZMod 32) 1
  rw [show (16 : (ZMod 32)⟦X⟧) = C 16 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ A.coeff i * (1 - pser (ZMod 32) 8).coeff j),
    Finset.sum_eq_single 0] at hdiff
  · rw [hA0, show 8 - 0 = 8 by rfl, map_sub, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (by decide), hE8_8] at hdiff
    revert hdiff; decide
  · intro i hi hi0
    rw [Finset.mem_range] at hi
    rw [map_sub, PowerSeries.coeff_one]
    split_ifs with h
    · rw [h, hE8_0, sub_self, mul_zero]
    · rw [zero_sub, hE8_lt (8 - i) (by omega) (by omega), neg_zero, mul_zero]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by decide))

/-- Repaired Eq. (4.81) in `(ZMod 32)⟦X⟧`:
`dissect 24 11 (S_3) = 16 ψ(q) f_8` (source Eq. (4.81) prints `16 ψ(q) f_4`). -/
theorem dissect_twentyFour_eleven_schurOverpartitionSeries_three_zmod32 :
    dissect 24 11 (schurOverpartitionSeries 3 (ZMod 32)) =
      16 * (ramanujanPsi (ZMod 32) * expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 32))) := by
  have h1211 := dissect_twelve_eleven_schurOverpartitionSeries_three_zmod32
  have h33 := expand_three_pentagonalSeries_cube_mul_inv_dissect_two (ZMod 32)
  simp only [← pser_def] at h1211 h33 ⊢
  have huA := ((isUnit_E1 (R := ZMod 32) |>.pow 2).mul (isUnit_pser 6))
  have hsplit : dissect 12 11 (schurOverpartitionSeries 3 (ZMod 32)) =
      expand 2 (NeZero.ne 2) (16 * (pentagonalSeries (ZMod 32) ^ 3 * pser (ZMod 32) 2 ^ 3 *
          pser (ZMod 32) 3 ^ 2 * pser (ZMod 32) 4 *
          Ring.inverse (pentagonalSeries (ZMod 32) ^ 2 * pser (ZMod 32) 6))) +
        X * expand 2 (NeZero.ne 2) (16 * (pentagonalSeries (ZMod 32) * pser (ZMod 32) 2 *
          pser (ZMod 32) 4 * pser (ZMod 32) 6 ^ 3 * Ring.inverse (pser (ZMod 32) 2))) := by
    rw [h1211, show 16 * (pser (ZMod 32) 2 ^ 3 * pser (ZMod 32) 3 ^ 3 * pser (ZMod 32) 8 *
          Ring.inverse (pentagonalSeries (ZMod 32))) =
        16 * pser (ZMod 32) 2 ^ 3 * pser (ZMod 32) 8 *
          (pser (ZMod 32) 3 ^ 3 * Ring.inverse (pentagonalSeries (ZMod 32))) by ring, h33, mul_add]
    congr 1
    · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 huA, expand_E1 2,
        expand_pser 2 2, expand_pser 2 3, expand_pser 2 4, expand_pser 2 6, Nat.reduceMul]
      ring
    · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 (isUnit_pser 2), expand_E1 2,
        expand_pser 2 2, expand_pser 2 4, expand_pser 2 6, Nat.reduceMul]
      rw [show 16 * pser (ZMod 32) 2 ^ 3 * pser (ZMod 32) 8 *
            (X * pser (ZMod 32) 12 ^ 3 * Ring.inverse (pser (ZMod 32) 4)) =
          X * (16 * (pser (ZMod 32) 2 ^ 3 * pser (ZMod 32) 8 * pser (ZMod 32) 12 ^ 3 *
            Ring.inverse (pser (ZMod 32) 4))) by ring,
        show X * (16 * (pser (ZMod 32) 2 * pser (ZMod 32) 4 * pser (ZMod 32) 8 *
            pser (ZMod 32) 12 ^ 3 * Ring.inverse (pser (ZMod 32) 4))) =
          X * (16 * (pser (ZMod 32) 2 * pser (ZMod 32) 4 * pser (ZMod 32) 8 *
            pser (ZMod 32) 12 ^ 3 * Ring.inverse (pser (ZMod 32) 4))) from rfl]
      refine congrArg (X * ·) (mul_eq_of_map_zmod (by decide : 2 ∣ 32) 16 (by decide) ?_)
      simp only [map_mul, map_pow, map_ringInverse_ps _ (isUnit_pser 4), map_pser]
      refine congrArg (· * Ring.inverse (pser (ZMod 2) 4)) ?_
      rw [show pser (ZMod 2) 2 ^ 3 = pser (ZMod 2) 2 * pser (ZMod 2) 2 ^ 2 by ring,
        pser_sq_zmod2 2]
  change dissect (12 * 2) (12 * 0 + 11) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_zero_of_eq hsplit]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 32) 16 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ huA, map_ramanujanPsi_hom,
    map_pentagonalSeries_hom, map_pser]
  refine frac_eq_of_eq_mul ((isUnit_E1.pow 2).mul (isUnit_pser 6)) ?_
  have hpsi : pentagonalSeries (ZMod 2) * ramanujanPsi (ZMod 2) = pser (ZMod 2) 2 ^ 2 := by
    simpa only [← pser_def] using PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := ZMod 2)
  calc pentagonalSeries (ZMod 2) ^ 3 * pser (ZMod 2) 2 ^ 3 * pser (ZMod 2) 3 ^ 2 * pser (ZMod 2) 4
      = pentagonalSeries (ZMod 2) ^ 2 * (pentagonalSeries (ZMod 2) * pser (ZMod 2) 2 ^ 2) *
          pser (ZMod 2) 2 * pser (ZMod 2) 6 * pser (ZMod 2) 4 := by
          rw [pser_sq_zmod2 3]; ring
    _ = ramanujanPsi (ZMod 2) * (pentagonalSeries (ZMod 2) ^ 2 * pser (ZMod 2) 2 *
          pser (ZMod 2) 4) * (pentagonalSeries (ZMod 2) ^ 2 * pser (ZMod 2) 6) := by
          rw [← hpsi]; ring
    _ = ramanujanPsi (ZMod 2) * pser (ZMod 2) 8 *
          (pentagonalSeries (ZMod 2) ^ 2 * pser (ZMod 2) 6) := by
          rw [E1_sq_zmod2, show pser (ZMod 2) 2 * pser (ZMod 2) 2 = pser (ZMod 2) 2 ^ 2 by ring,
            pser_sq_zmod2 2, show pser (ZMod 2) 4 * pser (ZMod 2) 4 = pser (ZMod 2) 4 ^ 2 by ring,
            pser_sq_zmod2 4]

/-- Counterexample showing literal Eq. (4.81) (source line 974, claiming
`dissect 24 11 (S_3) ≡ 16 ψ(q) f_4 (mod 32)`) fails at `n = 4` (where LHS is `0` and RHS is
`16` in `ZMod 32`). -/
theorem d42_literal_false :
    ∃ n : ℕ,
      (dissect 24 11 (schurOverpartitionSeries 3 (ZMod 32))).coeff n ≠
        (16 * (ramanujanPsi (ZMod 32) *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 32)))).coeff n := by
  refine ⟨4, ?_⟩
  rw [dissect_twentyFour_eleven_schurOverpartitionSeries_three_zmod32,
    show (16 : (ZMod 32)⟦X⟧) = C 16 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  have hpsi4 : (ramanujanPsi (ZMod 32)).coeff 4 = 0 :=
    PowerSeries.coeff_ramanujanPsi_eq_zero (ZMod 32) fun k hk ↦ by
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      rw [hk] at h2
      rcases lt_or_ge k 3 with hk3 | hk3
      · interval_cases k <;> simp_all
      · nlinarith
  have hpsi0 : (ramanujanPsi (ZMod 32)).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_ramanujanPsi]
  have hE8_lt : ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 32))).coeff k = 0 := fun k hk1 hk4 ↦
    PowerSeries.coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ fun hd ↦ by
      have := Nat.le_of_dvd hk1 hd; omega
  have hE4_lt : ∀ k : ℕ, 1 ≤ k → k < 4 →
      (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 32))).coeff k = 0 := fun k hk1 hk4 ↦
    PowerSeries.coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ fun hd ↦ by
      have := Nat.le_of_dvd hk1 hd; omega
  have hE4_4 : (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 32))).coeff 4 = -1 := by
    change (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 32))).coeff (4 * 1) = -1
    rw [PowerSeries.coeff_expand_mul]
    simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal (R := ZMod 32) 1
  have hL : (ramanujanPsi (ZMod 32) *
      expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 32))).coeff 4 = 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (ramanujanPsi (ZMod 32)).coeff i *
        (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 32))).coeff j)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rcases eq_or_ne k 4 with rfl | hk4
    · rw [hpsi4, zero_mul]
    · rw [hE8_lt (4 - k) (by omega) (by omega), mul_zero]
  have hR : (ramanujanPsi (ZMod 32) *
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 32))).coeff 4 = -1 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (ramanujanPsi (ZMod 32)).coeff i *
        (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 32))).coeff j),
      Finset.sum_eq_single 0]
    · rw [hpsi0, show 4 - 0 = 4 by rfl, hE4_4, one_mul]
    · intro k hk hk0
      rw [Finset.mem_range] at hk
      rcases eq_or_ne k 4 with rfl | hk4
      · rw [hpsi4, zero_mul]
      · rw [hE4_lt (4 - k) (by omega) (by omega), mul_zero]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by decide))
  rw [hL, hR]
  decide

/-- Sharp repair of Theorem 4.4 (Eq. (4.79)): for prime `p ≥ 5` with `legendreSym p (-6) = -1`
and `1 ≤ i < p`,
`\overline{S_3^{16m + 1}}(24 p^{2α+2} n + (24i + 11p) p^{2α+1}) ≡ 0 [MOD 32]`. -/
theorem schurOverpartitionTupleCount_three_twentyFour_eleven_p_family_mod32
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hleg : legendreSym p (-6) = -1)
    (α n m i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionTupleCount 3 (16 * m + 1)
        (24 * p ^ (2 * α + 2) * n + (24 * i + 11 * p) * p ^ (2 * α + 1)) ≡ 0 [MOD 32] := by
  set K := 24 * p ^ (2 * α + 2) * n + (24 * i + 11 * p) * p ^ (2 * α + 1)
  have hred : schurOverpartitionTupleCount 3 (16 * m + 1) K ≡
      schurOverpartitionCount 3 K [MOD 32] := by
    simpa [schurOverpartitionTupleCount_one] using
      schurOverpartitionTupleCount_two_pow_mul_add_modEq 3 ⟨1, rfl⟩ (le_refl 3) 4 1 m K
  refine hred.trans ?_
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (3 + 8) * (p ^ (2 * α + 2) - 1) / 24
  have hK : 24 * N + 11 = K :=
    idx_mul_add_div24 Fact.out hp5 24 (3 + 8) 11 α n i (by decide)
  rw [← hK]
  have hleg24 : legendreSym p (-3 * (8 : ℤ)) = -1 := by
    simpa using (legendreSym_neg_twentyFour_eq hp5).trans hleg
  have hvan := coeff_psi_mul_E_vanish_p (d := 8) (NeZero.ne 8) hp5 hleg24 α n i hi1 hip
  have hmap : ramanujanPsi (ZMod 32) * expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 32)) =
      PowerSeries.map (Int.castRingHom (ZMod 32))
        (ramanujanPsi ℤ * expand 8 (NeZero.ne 8) (pentagonalSeries ℤ)) := by
    rw [map_mul, PowerSeries.map_expand, map_ramanujanPsi_hom, map_pentagonalSeries_hom]
  have hc := congrArg (PowerSeries.coeff N)
    dissect_twentyFour_eleven_schurOverpartitionSeries_three_zmod32
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (16 : (ZMod 32)⟦X⟧) = C 16 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    hvan, map_zero, mul_zero, ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

/-- Counterexample refuting the literal printed Theorem 4.4 (Eq. (4.79), source line 963):
at `p = 5`, `m = 0`, `α = 0`, `n = 0`, `i = 2`, the argument is `419` and
`\overline{S_3}(419) ≡ 16 ≢ 0 [MOD 32]`. -/
theorem d41_literal_false :
    ∃ p : ℕ, p.Prime ∧ p % 6 = 5 ∧ ∃ m α n i : ℕ, 1 ≤ i ∧ i ≤ p - 1 ∧
      ¬ (schurOverpartitionTupleCount 3 (16 * m + 1)
        (24 * p ^ (2 * α + 2) * n + (24 * i + 7 * p) * p ^ (2 * α + 1) + 4) ≡ 0 [MOD 32]) := by
  refine ⟨5, Nat.prime_five, rfl, 0, 0, 0, 2, by decide, by decide, ?_⟩
  norm_num only
  rw [schurOverpartitionTupleCount_one]
  intro hmod
  have hz : (schurOverpartitionCount 3 419 : ZMod 32) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 32).mpr (Nat.modEq_zero_iff_dvd.mp hmod)
  have hc := congrArg (PowerSeries.coeff 17)
    dissect_twentyFour_eleven_schurOverpartitionSeries_three_zmod32
  rw [PowerSeries.coeff_dissect, show 24 * 17 + 11 = 419 by decide,
    coeff_schurOverpartitionSeries, hz, show (16 : (ZMod 32)⟦X⟧) = C 16 from rfl,
    PowerSeries.coeff_C_mul] at hc
  have hpsi1 : (ramanujanPsi (ZMod 32)).coeff 1 = 1 := by
    simpa using PowerSeries.coeff_ramanujanPsi_tri (R := ZMod 32) 1
  have hpsi9 : (ramanujanPsi (ZMod 32)).coeff 9 = 0 :=
    PowerSeries.coeff_ramanujanPsi_eq_zero (ZMod 32) fun k hk ↦ by
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      rw [hk] at h2
      rcases lt_or_ge k 4 with hk4 | hk4
      · interval_cases k <;> simp_all
      · nlinarith
  have hpsi17 : (ramanujanPsi (ZMod 32)).coeff 17 = 0 :=
    PowerSeries.coeff_ramanujanPsi_eq_zero (ZMod 32) fun k hk ↦ by
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      rw [hk] at h2
      rcases lt_or_ge k 6 with hk6 | hk6
      · interval_cases k <;> simp_all
      · nlinarith
  have hE8_16 : (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 32))).coeff 16 = -1 := by
    change (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 32))).coeff (8 * 2) = -1
    rw [PowerSeries.coeff_expand_mul]
    simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal (R := ZMod 32) (-1)
  have hmul : (ramanujanPsi (ZMod 32) *
      expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 32))).coeff 17 = -1 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (ramanujanPsi (ZMod 32)).coeff i *
        (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 32))).coeff j),
      Finset.sum_eq_single 1]
    · rw [hpsi1, show 17 - 1 = 16 by rfl, hE8_16, one_mul]
    · intro k hk hk1
      rw [Finset.mem_range] at hk
      by_cases hd : 8 ∣ 17 - k
      · have hk_cases : k = 9 ∨ k = 17 := by omega
        rcases hk_cases with rfl | rfl
        · rw [hpsi9, zero_mul]
        · rw [hpsi17, zero_mul]
      · rw [PowerSeries.coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ hd, mul_zero]
    · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by decide))
  rw [hmul] at hc
  revert hc; decide

end TheoremReff

/-! ### Theorems Eq. (4.92) and Eq. (4.93) (Lines 1023–1048) -/

section TheoremsD141

/-- Congruence Eq. (4.94) in `(ZMod 32)⟦X⟧`:
`dissect 12 7 (S_3) = 8 f_8^2 f_1^{-2}`. -/
theorem dissect_twelve_seven_schurOverpartitionSeries_three_zmod32 :
    dissect 12 7 (schurOverpartitionSeries 3 (ZMod 32)) =
      8 * (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 32)) ^ 2 *
        Ring.inverse (pentagonalSeries (ZMod 32) ^ 2)) := by
  rw [dissect_twelve_seven_schurOverpartitionSeries_three]; simp only [← pser_def]
  refine mul_eq_of_map_zmod (by decide : 4 ∣ 32) 8 (by decide) ?_
  simp only [map_mul, map_pow,
    map_ringInverse_ps _ ((isUnit_E1.pow 10).mul ((isUnit_pser 6).pow 2)),
    map_ringInverse_ps _ (isUnit_E1.pow 2), map_pentagonalSeries_hom, map_pser]
  refine frac_eq_frac ((isUnit_E1.pow 10).mul ((isUnit_pser 6).pow 2)) (isUnit_E1.pow 2) ?_
  calc pser (ZMod 4) 2 ^ 4 * pser (ZMod 4) 3 ^ 4 * pser (ZMod 4) 4 ^ 4 *
        pentagonalSeries (ZMod 4) ^ 2
      = pser (ZMod 4) 4 ^ 4 * (pser (ZMod 4) 2 ^ 4 * pentagonalSeries (ZMod 4) ^ 2 *
          pser (ZMod 4) 3 ^ 4) := by ring
    _ = pser (ZMod 4) 8 ^ 2 * (pentagonalSeries (ZMod 4) ^ 10 * pser (ZMod 4) 6 ^ 2) := by
          rw [pser_pow4_zmod4 4, show pser (ZMod 4) 2 ^ 4 = (pser (ZMod 4) 2 ^ 2) ^ 2 by ring,
            ← E1_pow4_zmod4, pser_pow4_zmod4 3]
          ring

/-- Congruence Eq. (4.95) in `(ZMod 32)⟦X⟧`:
`dissect 24 7 (S_3) = 8 ψ(q) f_4`. -/
theorem dissect_twentyFour_seven_schurOverpartitionSeries_three_zmod32 :
    dissect 24 7 (schurOverpartitionSeries 3 (ZMod 32)) =
      8 * (ramanujanPsi (ZMod 32) * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 32))) := by
  have h127 := dissect_twelve_seven_schurOverpartitionSeries_three_zmod32
  have hf12 := ringInverse_pentagonalSeries_sq_dissect_two (ZMod 32)
  simp only [← pser_def] at h127 hf12 ⊢
  have huE' := (isUnit_E1 (R := ZMod 32) |>.pow 5).mul ((isUnit_pser 8).pow 2)
  have huO' := (isUnit_E1 (R := ZMod 32) |>.pow 5).mul (isUnit_pser 4)
  have hsplit : dissect 12 7 (schurOverpartitionSeries 3 (ZMod 32)) =
      expand 2 (NeZero.ne 2) (8 * (pser (ZMod 32) 4 ^ 7 *
          Ring.inverse (pentagonalSeries (ZMod 32) ^ 5 * pser (ZMod 32) 8 ^ 2))) +
        X * expand 2 (NeZero.ne 2) (16 * (pser (ZMod 32) 4 ^ 2 * pser (ZMod 32) 2 ^ 2 *
          pser (ZMod 32) 8 ^ 2 *
          Ring.inverse (pentagonalSeries (ZMod 32) ^ 5 * pser (ZMod 32) 4))) := by
    rw [h127, hf12, mul_add, mul_add]
    congr 1
    · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 huE', expand_E1 2,
        expand_pser 2 4, expand_pser 2 8, Nat.reduceMul]
      ring
    · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 huO', expand_E1 2,
        expand_pser 2 2, expand_pser 2 4, expand_pser 2 8, Nat.reduceMul]
      ring
  change dissect (12 * 2) (12 * 0 + 7) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_zero_of_eq hsplit]
  refine mul_eq_of_map_zmod (by decide : 4 ∣ 32) 8 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ huE', map_ramanujanPsi_hom,
    map_pentagonalSeries_hom, map_pser]
  refine frac_eq_of_eq_mul ((isUnit_E1.pow 5).mul ((isUnit_pser 8).pow 2)) ?_
  have hpsi : pentagonalSeries (ZMod 4) * ramanujanPsi (ZMod 4) = pser (ZMod 4) 2 ^ 2 := by
    simpa only [← pser_def] using PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := ZMod 4)
  calc pser (ZMod 4) 4 ^ 7
      = pser (ZMod 4) 4 ^ 2 * pser (ZMod 4) 4 * pser (ZMod 4) 4 ^ 4 := by ring
    _ = pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 2 ^ 2 * pser (ZMod 4) 4 * pser (ZMod 4) 8 ^ 2 := by
          rw [← pser_pow4_zmod4 2, pser_pow4_zmod4 4]; ring
    _ = (pentagonalSeries (ZMod 4) * ramanujanPsi (ZMod 4)) *
          pentagonalSeries (ZMod 4) ^ 4 * pser (ZMod 4) 4 * pser (ZMod 4) 8 ^ 2 := by
          nth_rw 1 [← hpsi]; rw [← E1_pow4_zmod4]
    _ = _ := by ring

/-- Congruence Eq. (4.96) in `(ZMod 32)⟦X⟧`:
`dissect 24 19 (S_3) = 16 ψ(q) f_{16}`. -/
theorem dissect_twentyFour_nineteen_schurOverpartitionSeries_three_zmod32 :
    dissect 24 19 (schurOverpartitionSeries 3 (ZMod 32)) =
      16 * (ramanujanPsi (ZMod 32) * expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 32))) := by
  have h127 := dissect_twelve_seven_schurOverpartitionSeries_three_zmod32
  have hf12 := ringInverse_pentagonalSeries_sq_dissect_two (ZMod 32)
  simp only [← pser_def] at h127 hf12 ⊢
  have huE' := (isUnit_E1 (R := ZMod 32) |>.pow 5).mul ((isUnit_pser 8).pow 2)
  have huO' := (isUnit_E1 (R := ZMod 32) |>.pow 5).mul (isUnit_pser 4)
  have hsplit : dissect 12 7 (schurOverpartitionSeries 3 (ZMod 32)) =
      expand 2 (NeZero.ne 2) (8 * (pser (ZMod 32) 4 ^ 7 *
          Ring.inverse (pentagonalSeries (ZMod 32) ^ 5 * pser (ZMod 32) 8 ^ 2))) +
        X * expand 2 (NeZero.ne 2) (16 * (pser (ZMod 32) 4 ^ 2 * pser (ZMod 32) 2 ^ 2 *
          pser (ZMod 32) 8 ^ 2 *
          Ring.inverse (pentagonalSeries (ZMod 32) ^ 5 * pser (ZMod 32) 4))) := by
    rw [h127, hf12, mul_add, mul_add]
    congr 1
    · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 huE', expand_E1 2,
        expand_pser 2 4, expand_pser 2 8, Nat.reduceMul]
      ring
    · simp only [map_mul, map_ofNat, map_pow, expand_ringInverse 2 huO', expand_E1 2,
        expand_pser 2 2, expand_pser 2 4, expand_pser 2 8, Nat.reduceMul]
      ring
  change dissect (12 * 2) (12 * 1 + 7) _ = _
  rw [← dissect_dissect, PowerSeries.dissect_two_one_of_eq hsplit]
  refine mul_eq_of_map_zmod (by decide : 2 ∣ 32) 16 (by decide) ?_
  simp only [map_mul, map_pow, map_ringInverse_ps _ huO', map_ramanujanPsi_hom,
    map_pentagonalSeries_hom, map_pser]
  refine frac_eq_of_eq_mul ((isUnit_E1.pow 5).mul (isUnit_pser 4)) ?_
  have hpsi : pentagonalSeries (ZMod 2) * ramanujanPsi (ZMod 2) = pser (ZMod 2) 2 ^ 2 := by
    simpa only [← pser_def] using PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := ZMod 2)
  calc pser (ZMod 2) 4 ^ 2 * pser (ZMod 2) 2 ^ 2 * pser (ZMod 2) 8 ^ 2
      = pser (ZMod 2) 4 ^ 2 * pser (ZMod 2) 4 * pser (ZMod 2) 16 := by
          rw [pser_sq_zmod2 2, pser_sq_zmod2 8]
    _ = ramanujanPsi (ZMod 2) * pser (ZMod 2) 16 *
          (pentagonalSeries (ZMod 2) * (pentagonalSeries (ZMod 2) ^ 2) ^ 2 * pser (ZMod 2) 4) := by
          rw [E1_sq_zmod2, pser_sq_zmod2 2]
          calc pser (ZMod 2) 4 ^ 2 * pser (ZMod 2) 4 * pser (ZMod 2) 16
              = pser (ZMod 2) 16 * (pser (ZMod 2) 2 ^ 2 * pser (ZMod 2) 4 * pser (ZMod 2) 4) := by
                  rw [pser_sq_zmod2 2]; ring
            _ = _ := by rw [← hpsi]; ring
    _ = _ := by ring

/-- Infinite prime family Eq. (4.92) modulo `32` for `\overline{S_3}`:
for prime `p ≡ 5 [MOD 6]` and `1 ≤ i < p`,
`\overline{S_3}(24 p^{2α+2} n + (24i + 7p) p^{2α+1}) ≡ 0 [MOD 32]`. -/
theorem schurOverpartitionCount_three_twentyFour_seven_p_family_mod32 {p : ℕ} [Fact p.Prime]
    (hp6 : p % 6 = 5) (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionCount 3 (24 * p ^ (2 * α + 2) * n + (24 * i + 7 * p) * p ^ (2 * α + 1)) ≡
      0 [MOD 32] := by
  obtain ⟨hp5, hleg3⟩ := legendreSym_neg_three_of_mod_six_eq_five hp6
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (3 + 4) * (p ^ (2 * α + 2) - 1) / 24
  rw [← idx_mul_add_div24 Fact.out hp5 24 (3 + 4) 7 α n i (by decide)]
  have hleg12 : legendreSym p (-3 * (4 : ℤ)) = -1 := by
    simpa using (legendreSym_neg_twelve_eq hp5).trans hleg3
  have hvan := coeff_psi_mul_E_vanish_p (d := 4) (NeZero.ne 4) hp5 hleg12 α n i hi1 hip
  have hmap : ramanujanPsi (ZMod 32) * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 32)) =
      PowerSeries.map (Int.castRingHom (ZMod 32))
        (ramanujanPsi ℤ * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) := by
    rw [map_mul, PowerSeries.map_expand, map_ramanujanPsi_hom, map_pentagonalSeries_hom]
  have hc := congrArg (PowerSeries.coeff N)
    dissect_twentyFour_seven_schurOverpartitionSeries_three_zmod32
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (8 : (ZMod 32)⟦X⟧) = C 8 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    hvan, map_zero, mul_zero, ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

/-- Infinite prime family Eq. (4.93) modulo `32` for `\overline{S_3^{16m + 1}}`:
for prime `p ≡ 5 [MOD 6]` and `1 ≤ i < p`,
`\overline{S_3^{16m + 1}}(24 p^{2α+2} n + (24i + 19p) p^{2α+1}) ≡ 0 [MOD 32]`. -/
theorem schurOverpartitionTupleCount_three_twentyFour_nineteen_p_family_mod32
    {p : ℕ} [Fact p.Prime] (hp6 : p % 6 = 5) (α n m i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionTupleCount 3 (16 * m + 1)
        (24 * p ^ (2 * α + 2) * n + (24 * i + 19 * p) * p ^ (2 * α + 1)) ≡ 0 [MOD 32] := by
  set K := 24 * p ^ (2 * α + 2) * n + (24 * i + 19 * p) * p ^ (2 * α + 1)
  have hred : schurOverpartitionTupleCount 3 (16 * m + 1) K ≡
      schurOverpartitionCount 3 K [MOD 32] := by
    simpa [schurOverpartitionTupleCount_one] using
      schurOverpartitionTupleCount_two_pow_mul_add_modEq 3 ⟨1, rfl⟩ (le_refl 3) 4 1 m K
  refine hred.trans ?_
  obtain ⟨hp5, hleg3⟩ := legendreSym_neg_three_of_mod_six_eq_five hp6
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (3 + 16) * (p ^ (2 * α + 2) - 1) / 24
  have hK : 24 * N + 19 = K :=
    idx_mul_add_div24 Fact.out hp5 24 (3 + 16) 19 α n i (by decide)
  rw [← hK]
  have hleg48 : legendreSym p (-3 * (16 : ℤ)) = -1 := by
    simpa using (legendreSym_neg_fortyEight_eq hp5).trans hleg3
  have hvan := coeff_psi_mul_E_vanish_p (d := 16) (NeZero.ne 16) hp5 hleg48 α n i hi1 hip
  have hmap : ramanujanPsi (ZMod 32) * expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 32)) =
      PowerSeries.map (Int.castRingHom (ZMod 32))
        (ramanujanPsi ℤ * expand 16 (NeZero.ne 16) (pentagonalSeries ℤ)) := by
    rw [map_mul, PowerSeries.map_expand, map_ramanujanPsi_hom, map_pentagonalSeries_hom]
  have hc := congrArg (PowerSeries.coeff N)
    dissect_twentyFour_nineteen_schurOverpartitionSeries_three_zmod32
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (16 : (ZMod 32)⟦X⟧) = C 16 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    hvan, map_zero, mul_zero, ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

end TheoremsD141

/-! ### Remaining Prime-Family Congruences Modulo $24$, $16$, $12$, and $8$ (Lines 1049–1264) -/

section RemainingFamilies

/-- Infinite prime family Eq. (4.97) modulo `24` for `\overline{S_3}`:
for prime `p ≥ 5` with `legendreSym p (-6) = -1` and `1 ≤ i < p`,
`\overline{S_3}(48 p^{2α+2} n + 2(24i + 5p) p^{2α+1}) ≡ 0 [MOD 24]`. -/
theorem schurOverpartitionCount_three_fortyEight_ten_p_family_mod24 {p : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hleg : legendreSym p (-6) = -1) (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionCount 3
        (48 * p ^ (2 * α + 2) * n + 2 * (24 * i + 5 * p) * p ^ (2 * α + 1)) ≡ 0 [MOD 24] := by
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (3 + 2) * (p ^ (2 * α + 2) - 1) / 24
  have hidx := idx_mul_add_div24 Fact.out hp5 48 (3 + 2) 10 α n i (by decide)
  rw [show 2 * (24 * i + 5 * p) * p ^ (2 * α + 1) = (48 * i + 10 * p) * p ^ (2 * α + 1) by ring,
    ← hidx]
  have hvan := coeff_psi_mul_E_vanish_p (d := 2) (NeZero.ne 2) hp5 (by simpa using hleg)
    α n i hi1 hip
  have hmap : ramanujanPsi (ZMod 24) * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 24)) =
      PowerSeries.map (Int.castRingHom (ZMod 24))
        (ramanujanPsi ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) := by
    rw [map_mul, PowerSeries.map_expand, map_ramanujanPsi_hom, map_pentagonalSeries_hom]
  have hc := congrArg (PowerSeries.coeff N)
    dissect_fortyEight_ten_schurOverpartitionSeries_three_zmod24
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (12 : (ZMod 24)⟦X⟧) = C 12 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    hvan, map_zero, mul_zero, ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

/-- Congruence Eq. (4.99) in `(ZMod 16)⟦X⟧`:
`dissect 48 22 (S_3) = 8 f_2 f_3^3`. -/
theorem dissect_fortyEight_twentyTwo_schurOverpartitionSeries_three_zmod16 :
    dissect 48 22 (schurOverpartitionSeries 3 (ZMod 16)) =
      8 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 3) := by
  have h24 := dissect_twentyFour_twentyTwo_schurOverpartitionSeries_three_zmod16
  have hmod2 : (8 : (ZMod 16)⟦X⟧) *
      (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 3) =
      expand 2 (NeZero.ne 2) (8 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 3)) := by
    simp only [← pser_def, map_mul, map_ofNat, map_pow, expand_pser 2 2, expand_pser 2 3,
      Nat.reduceMul]
    refine mul_eq_of_map_zmod (by decide : 2 ∣ 16) 8 (by decide) ?_
    simp only [map_mul, map_pow, map_pser, ← pser_sq_zmod2 2]
  rw [hmod2] at h24
  have h := congrArg (dissect 2 0) h24
  rw [dissect_dissect, PowerSeries.dissect_expand_zero] at h
  simpa using h

/-- Infinite prime family Theorem 4.7 (Eq. (4.98), lines 1058–1071) modulo `16` for
`\overline{S_3^{8m + 1}}`: for prime `p ≥ 5` with `legendreSym p (-18) = -1` and `1 ≤ i < p`,
`\overline{S_3^{8m + 1}}(48 p^{2α+2} n + 2(24i + 11p) p^{2α+1}) ≡ 0 [MOD 16]`. -/
theorem schurOverpartitionTupleCount_three_fortyEight_twentyTwo_p_family_mod16
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hleg : legendreSym p (-18) = -1)
    (α n m i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionTupleCount 3 (8 * m + 1)
        (48 * p ^ (2 * α + 2) * n + 2 * (24 * i + 11 * p) * p ^ (2 * α + 1)) ≡ 0 [MOD 16] := by
  set K := 48 * p ^ (2 * α + 2) * n + 2 * (24 * i + 11 * p) * p ^ (2 * α + 1)
  have hred : schurOverpartitionTupleCount 3 (8 * m + 1) K ≡
      schurOverpartitionCount 3 K [MOD 16] := by
    simpa [schurOverpartitionTupleCount_one] using
      schurOverpartitionTupleCount_two_pow_mul_add_modEq 3 ⟨1, rfl⟩ (le_refl 3) 3 1 m K
  refine hred.trans ?_
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (2 + 9) * (p ^ (2 * α + 2) - 1) / 24
  have hidx := idx_mul_add_div24 Fact.out hp5 48 (2 + 9) 22 α n i (by decide)
  have hK : 48 * N + 22 = K := by
    rw [hidx]; dsimp only [K]; ring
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
  have hmap : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 3 =
      PowerSeries.map (Int.castRingHom (ZMod 16))
        (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
          expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3) := by
    rw [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_expand, map_pentagonalSeries_hom]
  have hc := congrArg (PowerSeries.coeff N)
    dissect_fortyEight_twentyTwo_schurOverpartitionSeries_three_zmod16
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (8 : (ZMod 16)⟦X⟧) = C 8 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map] at hc
  rw [← Nat.cast_ofNat (n := 8), zmod_mul_eq_zero_of_two_dvd (m := 8) (n := 16) rfl hdvd2,
    ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

/-- Infinite prime family Eq. (4.100) modulo `12` for `\overline{S_3}`:
for prime `p ≡ 5 [MOD 6]` and `1 ≤ i < p`,
`\overline{S_3}(36 p^{2α+2} n + 6(6i + p) p^{2α+1}) ≡ 0 [MOD 12]`.
(`p % 6 = 5` implies `legendreSym p (-3) = -1`, subsuming the condition in Eq. (4.100).) -/
theorem schurOverpartitionCount_three_thirtySix_six_p_family_mod12 {p : ℕ} [Fact p.Prime]
    (hp6 : p % 6 = 5) (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionCount 3
        (36 * p ^ (2 * α + 2) * n + 6 * (6 * i + p) * p ^ (2 * α + 1)) ≡ 0 [MOD 12] := by
  obtain ⟨hp5, hleg3⟩ := legendreSym_neg_three_of_mod_six_eq_five hp6
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (3 + 1) * (p ^ (2 * α + 2) - 1) / 24
  have hidx := idx_mul_add_div24 Fact.out hp5 36 (3 + 1) 6 α n i (by decide)
  rw [show 6 * (6 * i + p) * p ^ (2 * α + 1) = (36 * i + 6 * p) * p ^ (2 * α + 1) by ring,
    ← hidx]
  have hvan : PowerSeries.coeff N (ramanujanPsi ℤ * pentagonalSeries ℤ) = 0 := by
    simpa only [PowerSeries.expand_one, AlgHom.coe_id, id_eq] using
      coeff_psi_mul_E_vanish_p (d := 1) one_ne_zero hp5 (by simpa using hleg3) α n i hi1 hip
  have hmap : ramanujanPsi (ZMod 12) * pentagonalSeries (ZMod 12) =
      PowerSeries.map (Int.castRingHom (ZMod 12)) (ramanujanPsi ℤ * pentagonalSeries ℤ) := by
    rw [map_mul, map_ramanujanPsi_hom, map_pentagonalSeries_hom]
  have hc := congrArg (PowerSeries.coeff N)
    dissect_thirtySix_six_schurOverpartitionSeries_three_zmod12
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (6 : (ZMod 12)⟦X⟧) = C 6 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    hvan, map_zero, mul_zero, ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

/-- Congruence Eq. (4.102) in `(ZMod 12)⟦X⟧`:
`dissect 48 6 (S_3) = 6 f_1^3`. -/
theorem dissect_fortyEight_six_schurOverpartitionSeries_three_zmod12 :
    dissect 48 6 (schurOverpartitionSeries 3 (ZMod 12)) = 6 * pentagonalSeries (ZMod 12) ^ 3 := by
  have h := congrArg (dissect 2 0) dissect_twentyFour_six_schurOverpartitionSeries_three_zmod12
  rw [dissect_dissect, show (6 : (ZMod 12)⟦X⟧) *
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 12)) ^ 3 =
      expand 2 (NeZero.ne 2) (6 * pentagonalSeries (ZMod 12) ^ 3) by
        rw [map_mul, map_ofNat, map_pow],
    PowerSeries.dissect_expand_zero] at h
  simpa using h

/-- Infinite prime family Eq. (4.101) modulo `12` for `\overline{S_3}`:
for any prime `p ≥ 5` and `1 ≤ i < p`,
`\overline{S_3}(48 p^{2α+2} n + 6(8i + p) p^{2α+1}) ≡ 0 [MOD 12]`.
(Strictly generalizes Eq. (4.101) by dropping the unnecessary `legendreSym p (-1) = -1`.) -/
theorem schurOverpartitionCount_three_fortyEight_six_p_family_mod12 {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionCount 3
        (48 * p ^ (2 * α + 2) * n + 6 * (8 * i + p) * p ^ (2 * α + 1)) ≡ 0 [MOD 12] := by
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 8
  have hidx := idx_mul_add_div hp hp5 48 8 3 6 α n i (by decide) (by decide)
  rw [show 6 * (8 * i + p) * p ^ (2 * α + 1) = (48 * i + 6 * p) * p ^ (2 * α + 1) by ring,
    ← hidx]
  have hvan := coeff_E1_cube_vanish_p hp (by omega : 3 ≤ p) α n i hi1 hip
  have hmap : pentagonalSeries (ZMod 12) ^ 3 =
      PowerSeries.map (Int.castRingHom (ZMod 12)) (pentagonalSeries ℤ ^ 3) := by
    rw [map_pow, map_pentagonalSeries_hom]
  have hc := congrArg (PowerSeries.coeff N)
    dissect_fortyEight_six_schurOverpartitionSeries_three_zmod12
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (6 : (ZMod 12)⟦X⟧) = C 6 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    hvan, map_zero, mul_zero, ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

/-- Infinite prime family Eq. (4.103) modulo `8` for `\overline{S_3^{4m + 1}}`:
for prime `p ≡ 5 [MOD 6]` and `1 ≤ i < p`,
`\overline{S_3^{4m + 1}}(6 p^{2α+2} n + (6i + p) p^{2α+1}) ≡ 0 [MOD 8]`. -/
theorem schurOverpartitionTupleCount_three_six_one_p_family_mod8 {p : ℕ} [Fact p.Prime]
    (hp6 : p % 6 = 5) (α n m i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionTupleCount 3 (4 * m + 1)
        (6 * p ^ (2 * α + 2) * n + (6 * i + p) * p ^ (2 * α + 1)) ≡ 0 [MOD 8] := by
  set K := 6 * p ^ (2 * α + 2) * n + (6 * i + p) * p ^ (2 * α + 1)
  have hred : schurOverpartitionTupleCount 3 (4 * m + 1) K ≡
      schurOverpartitionCount 3 K [MOD 8] := by
    simpa [schurOverpartitionTupleCount_one] using
      schurOverpartitionTupleCount_two_pow_mul_add_modEq 3 ⟨1, rfl⟩ (le_refl 3) 2 1 m K
  refine hred.trans ?_
  obtain ⟨hp5, hleg3⟩ := legendreSym_neg_three_of_mod_six_eq_five hp6
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 6
  have hK : 6 * N + 1 = K := by
    rw [idx_mul_add_div Fact.out hp5 6 6 4 1 α n i (by decide) (by decide)]
    dsimp only [K]; ring
  rw [← hK]
  have hvan := coeff_E2_sq_vanish_p hp5 hleg3 α n i hi1 hip
  have hmap : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 =
      PowerSeries.map (Int.castRingHom (ZMod 8))
        (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) := by
    rw [map_pow, PowerSeries.map_expand, map_pentagonalSeries_hom]
  have hc := congrArg (PowerSeries.coeff N) dissect_six_one_schurOverpartitionSeries_three_zmod8
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (2 : (ZMod 8)⟦X⟧) = C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    hvan, map_zero, mul_zero, ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

/-- Infinite prime family Theorem 4.11 (Eq. (4.104), lines 1254–1263) modulo `8` for
`\overline{S_3^{4m + 1}}`: for prime `p ≥ 5` with `legendreSym p (-1) = -1` and `1 ≤ i < p`,
`\overline{S_3^{4m + 1}}(24 p^{2α+2} n + 6(4i + p) p^{2α+1}) ≡ 0 [MOD 8]`. -/
theorem schurOverpartitionTupleCount_three_twentyFour_six_p_family_mod8 {p : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hleg : legendreSym p (-1) = -1) (α n m i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    schurOverpartitionTupleCount 3 (4 * m + 1)
        (24 * p ^ (2 * α + 2) * n + 6 * (4 * i + p) * p ^ (2 * α + 1)) ≡ 0 [MOD 8] := by
  set K := 24 * p ^ (2 * α + 2) * n + 6 * (4 * i + p) * p ^ (2 * α + 1)
  have hred : schurOverpartitionTupleCount 3 (4 * m + 1) K ≡
      schurOverpartitionCount 3 K [MOD 8] := by
    simpa [schurOverpartitionTupleCount_one] using
      schurOverpartitionTupleCount_two_pow_mul_add_modEq 3 ⟨1, rfl⟩ (le_refl 3) 2 1 m K
  refine hred.trans ?_
  set N := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 4
  have hidx := idx_mul_add_div Fact.out hp5 24 4 6 6 α n i (by decide) (by decide)
  have hK : 24 * N + 6 = K := by
    rw [hidx]; dsimp only [K]; ring
  rw [← hK]
  have hvan := coeff_psi_mul_E1_cube_vanish_p (by omega : 3 ≤ p) hleg α n i hi1 hip
  have hmap : ramanujanPsi (ZMod 8) * pentagonalSeries (ZMod 8) ^ 3 =
      PowerSeries.map (Int.castRingHom (ZMod 8))
        (ramanujanPsi ℤ * pentagonalSeries ℤ ^ 3) := by
    rw [map_mul, map_pow, map_ramanujanPsi_hom, map_pentagonalSeries_hom]
  have hc := congrArg (PowerSeries.coeff N)
    dissect_twentyFour_six_schurOverpartitionSeries_three_zmod8
  rw [PowerSeries.coeff_dissect, coeff_schurOverpartitionSeries, hmap,
    show (6 : (ZMod 8)⟦X⟧) = C 6 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    hvan, map_zero, mul_zero, ZMod.natCast_eq_zero_iff] at hc
  exact Nat.modEq_zero_iff_dvd.mpr hc

end RemainingFamilies

end Papers.arxiv_2508_16346
