module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabi Biswas, Nipen Saikia, "Some New
   Congruences and Partition-Theoretic Interpretations for the Coefficients of Some
   Rogers-Ramanujan Type Identities", arXiv:2507.10020v1, https://arxiv.org/abs/2507.10020v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10020.Defs

/-!
# Binomial Congruences and $2$-Dissections for $G_2(q)$ and $H(q)$ (`arXiv:2507.10020`)

Binomial power-series congruences and exact $2$-dissections for Sabi Biswas and Nipen Saikia,
*Some New Congruences and Partition-Theoretic Interpretations for the Coefficients of Some
Rogers-Ramanujan Type Identities* (`arXiv:2507.10020`), proved under standard Lean axioms:

* Congruence closure of `SeriesCongMod` under `Ring.inverse` (`SeriesCongMod.ringInverse`),
  characteristic-$2$ Frobenius expansion `seriesCongMod_two_expand_two_sq`, binomial
  $\ell_m$-power congruences `\eqref{lm1}` (`ell_two_mul_pow_congr_two`) and `\eqref{lm2}`
  (`ell_two_mul_pow_congr_four`), and unit-inverse algebra helpers (`unit_inv_mul_inv`,
  `unit_pow_mul_inv_one`, `unit_inv_mul_inv_one`).
* Exact $2$-dissection of $\ell_1^{-2}$ (`ringInverse_ell_one_sq_eq_dissect`) and derived
  dissections/congruences `\eqref{a32}`, `\eqref{a33}`, `\eqref{a40}`, `\eqref{a43}` for $G_2(q)$
  and $H(q)$.

## Source correspondence

Section 2 (`\eqref{lm1}`, `\eqref{lm2}`), Section 3 (`\eqref{a32}`, `\eqref{a33}`), and Section 4
(`\eqref{a40}`, `\eqref{a43}`) of `Rogers-Ramanujan-identities.tex`
(`arXiv:2507.10020`).

-/

@[expose] public section

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_10020

attribute [local irreducible] ell

/-! ### Part 1: Congruence Closure for Inverses and Binomial $\ell_m$-Power Congruences -/

section BinomialCongruences

/-- Congruence modulo `M` is preserved by `Ring.inverse` on units in `ℤ⟦X⟧`. -/
theorem SeriesCongMod.ringInverse {M : ℤ} {a b : ℤ⟦X⟧} (ha : IsUnit a) (hb : IsUnit b)
    (h : SeriesCongMod M a b) : SeriesCongMod M (Ring.inverse a) (Ring.inverse b) := by
  have hid : Ring.inverse a - Ring.inverse b = Ring.inverse a * (b - a) * Ring.inverse b := by
    calc Ring.inverse a - Ring.inverse b
        = Ring.inverse a * (b * Ring.inverse b) - (Ring.inverse a * a) * Ring.inverse b := by
            rw [Ring.mul_inverse_cancel _ hb, Ring.inverse_mul_cancel _ ha, mul_one, one_mul]
      _ = Ring.inverse a * (b - a) * Ring.inverse b := by ring
  have hba : SeriesCongMod M (b - a) 0 := by
    simpa only [sub_self] using h.symm.sub (SeriesCongMod.refl M a)
  have hmul := ((SeriesCongMod.refl M (Ring.inverse a)).mul hba).mul
    (SeriesCongMod.refl M (Ring.inverse b))
  rw [mul_zero, zero_mul, ← hid] at hmul
  intro n
  have hn := hmul n
  rw [map_sub, map_zero, Int.modEq_zero_iff_dvd] at hn
  exact (Int.modEq_iff_dvd.mpr hn).symm

/-- Lifting a congruence modulo `2` to squares modulo `4`. -/
theorem SeriesCongMod.sq_of_two {a b : ℤ⟦X⟧} (h : SeriesCongMod 2 a b) :
    SeriesCongMod 4 (a ^ 2) (b ^ 2) := by
  have hid : b ^ 2 - a ^ 2 = (b - a) ^ 2 + C 2 * (a * (b - a)) := by
    rw [map_ofNat]; ring
  have hba : SeriesCongMod 2 (b - a) 0 := by
    simpa only [sub_self] using h.symm.sub (SeriesCongMod.refl 2 a)
  intro n
  rw [Int.modEq_iff_dvd]
  have hn := congrArg (coeff n) hid
  simp only [map_sub, map_add, coeff_C_mul] at hn
  rw [hn, sq, coeff_mul]
  refine dvd_add (Finset.dvd_sum fun p _ ↦ ?_) ?_
  · obtain ⟨u, hu⟩ := Int.modEq_zero_iff_dvd.mp (by simpa using hba p.1)
    obtain ⟨v, hv⟩ := Int.modEq_zero_iff_dvd.mp (by simpa using hba p.2)
    simp only [map_sub] at hu hv ⊢
    exact ⟨u * v, by rw [hu, hv]; ring⟩
  · have hmul : SeriesCongMod 2 (a * (b - a)) 0 := by
      simpa only [mul_zero] using (SeriesCongMod.refl 2 a).mul hba
    obtain ⟨w, hw⟩ := Int.modEq_zero_iff_dvd.mp (by simpa using hmul n)
    exact ⟨w, by rw [hw]; ring⟩

/-- Scaling a congruence modulo `M` by an integer `c` gives a congruence modulo `c * M` for
`c • f` and `c • g`. -/
theorem SeriesCongMod.smul_left {M : ℤ} (c : ℤ) {f g : ℤ⟦X⟧} (h : SeriesCongMod M f g) :
    SeriesCongMod (c * M) (c • f) (c • g) := fun n ↦ by
  change (c • f.coeff n) ≡ (c • g.coeff n) [ZMOD c * M]
  rw [zsmul_eq_mul, zsmul_eq_mul, Int.modEq_iff_dvd]
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (h n)
  exact ⟨k, by linear_combination c * hk⟩

/-- Scaling a congruence modulo `M` by a natural `c` gives a congruence modulo `(c : ℤ) * M`. -/
theorem SeriesCongMod.nsmul_left {M : ℤ} (c : ℕ) {f g : ℤ⟦X⟧} (h : SeriesCongMod M f g) :
    SeriesCongMod ((c : ℤ) * M) (c • f) (c • g) := by
  simpa only [natCast_zsmul] using h.smul_left (c : ℤ)

private lemma two_dvd_sq_sub_self (x : ℤ) : (2 : ℤ) ∣ x ^ 2 - x := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨2 * k ^ 2 - k, by ring⟩
  · exact ⟨2 * k ^ 2 + k, by ring⟩

/-- Frobenius expansion modulo `2`: `expand 2 _ f ≡ f ^ 2 [ZMOD 2]` for every `f : ℤ⟦X⟧`. -/
theorem seriesCongMod_two_expand_two_sq (f : ℤ⟦X⟧) :
    SeriesCongMod 2 (expand 2 (NeZero.ne 2) f) (f ^ 2) := by
  intro n
  rw [Int.modEq_iff_dvd, sq, coeff_mul]
  set s := Finset.antidiagonal n
  set sEq := s.filter fun p : ℕ × ℕ ↦ p.1 = p.2
  set sLt := s.filter fun p : ℕ × ℕ ↦ p.1 < p.2
  set sGt := s.filter fun p : ℕ × ℕ ↦ p.2 < p.1
  have hsplit : ∑ p ∈ s, f.coeff p.1 * f.coeff p.2 =
      (∑ p ∈ sEq, f.coeff p.1 * f.coeff p.2) +
        ((∑ p ∈ sLt, f.coeff p.1 * f.coeff p.2) +
          (∑ p ∈ sGt, f.coeff p.1 * f.coeff p.2)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not s (fun p : ℕ × ℕ ↦ p.1 = p.2)
      (fun p ↦ f.coeff p.1 * f.coeff p.2)).symm
    have h2 : ∑ p ∈ s.filter (fun p : ℕ × ℕ ↦ ¬ p.1 = p.2), f.coeff p.1 * f.coeff p.2 =
        (∑ p ∈ sLt, f.coeff p.1 * f.coeff p.2) +
          (∑ p ∈ sGt, f.coeff p.1 * f.coeff p.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s.filter fun p : ℕ × ℕ ↦ ¬ p.1 = p.2)
        (fun p : ℕ × ℕ ↦ p.1 < p.2)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp only [sLt, Finset.mem_filter]; constructor
        · rintro ⟨⟨hp, _⟩, hlt⟩; exact ⟨hp, hlt⟩
        · rintro ⟨hp, hlt⟩; exact ⟨⟨hp, Nat.ne_of_lt hlt⟩, hlt⟩
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp only [sGt, Finset.mem_filter]; constructor
        · rintro ⟨⟨hp, hne⟩, hnlt⟩; exact ⟨hp, lt_of_le_of_ne (Nat.not_lt.mp hnlt) (Ne.symm hne)⟩
        · rintro ⟨hp, hgt⟩; exact ⟨⟨hp, Nat.ne_of_gt hgt⟩, Nat.not_lt.mpr (Nat.le_of_lt hgt)⟩
    linarith
  have hswap : ∑ p ∈ sGt, f.coeff p.1 * f.coeff p.2 = ∑ p ∈ sLt, f.coeff p.1 * f.coeff p.2 := by
    refine Finset.sum_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1))
      (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun p _ ↦ mul_comm _ _)
    · simp only [sGt, sLt, s, Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · simp only [sGt, sLt, s, Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢
      exact ⟨by omega, hp.2⟩
  rw [hsplit, hswap, ← two_mul]
  have hdiag : (2 : ℤ) ∣ (∑ p ∈ sEq, f.coeff p.1 * f.coeff p.2) -
      (expand 2 (NeZero.ne 2) f).coeff n := by
    by_cases hn : 2 ∣ n
    · obtain ⟨k, rfl⟩ := hn
      rw [coeff_expand_mul]
      have hseq : sEq = {(k, k)} := by
        ext p; simp only [sEq, s, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton]
        constructor
        · rintro ⟨hadd, heq⟩; ext <;> omega
        · rintro rfl; exact ⟨by omega, rfl⟩
      rw [hseq, Finset.sum_singleton, ← sq]
      exact two_dvd_sq_sub_self (f.coeff k)
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) f hn]
      have hseq : sEq = ∅ := by
        ext p; simp only [sEq, s, Finset.mem_filter, Finset.mem_antidiagonal, Finset.notMem_empty,
          iff_false, not_and]
        intro hadd heq; exact hn ⟨p.1, by omega⟩
      rw [hseq, Finset.sum_empty, sub_zero]
      exact dvd_zero 2
  obtain ⟨u, hu⟩ := hdiag
  exact ⟨u + ∑ p ∈ sLt, f.coeff p.1 * f.coeff p.2, by linarith⟩

/-- Binomial congruence `\eqref{lm1}`: $\ell_{2k}^m \equiv \ell_k^{2m} \pmod{2}$. -/
theorem ell_two_mul_pow_congr_two (k : ℕ) (hk : k ≠ 0) (m : ℕ) :
    SeriesCongMod 2 (ell (2 * k) (mul_ne_zero (NeZero.ne 2) hk) ℤ ^ m)
      (ell k hk ℤ ^ (2 * m)) := by
  rw [← expand_ell (NeZero.ne 2) hk ℤ, pow_mul]
  exact (seriesCongMod_two_expand_two_sq (ell k hk ℤ)).pow m

/-- Binomial congruence `\eqref{lm2}`: $\ell_{2k}^{2m} \equiv \ell_k^{4m} \pmod{4}$. -/
theorem ell_two_mul_pow_congr_four (k : ℕ) (hk : k ≠ 0) (m : ℕ) :
    SeriesCongMod 4 (ell (2 * k) (mul_ne_zero (NeZero.ne 2) hk) ℤ ^ (2 * m))
      (ell k hk ℤ ^ (4 * m)) := by
  rw [← expand_ell (NeZero.ne 2) hk ℤ, pow_mul, show 4 * m = 2 * (2 * m) by ring, pow_mul, pow_mul]
  exact ((seriesCongMod_two_expand_two_sq (ell k hk ℤ)).sq_of_two).pow m

end BinomialCongruences

/-! ### Part 2: Unit-Algebra Helpers and Exact $2$-Dissection of $\ell_1^{-2}$ -/

section UnitAlgebra
variable {R : Type*} [CommRing R]

lemma ringInverse_mul_unit {a b : R⟦X⟧} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse a * Ring.inverse b := by
  have hmul : (a * b) * (Ring.inverse a * Ring.inverse b) = 1 := by
    calc (a * b) * (Ring.inverse a * Ring.inverse b)
        = (a * Ring.inverse a) * (b * Ring.inverse b) := by ring
      _ = 1 := by rw [Ring.mul_inverse_cancel _ ha, Ring.mul_inverse_cancel _ hb, mul_one]
  calc Ring.inverse (a * b)
      = Ring.inverse (a * b) * ((a * b) * (Ring.inverse a * Ring.inverse b)) := by
          rw [hmul, mul_one]
    _ = (Ring.inverse (a * b) * (a * b)) * (Ring.inverse a * Ring.inverse b) := by ring
    _ = Ring.inverse a * Ring.inverse b := by
          rw [Ring.inverse_mul_cancel _ (ha.mul hb), one_mul]

lemma ringInverse_pow_unit {a : R⟦X⟧} (ha : IsUnit a) (k : ℕ) :
    Ring.inverse (a ^ k) = Ring.inverse a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ringInverse_mul_unit (ha.pow k) ha, ih]

lemma expand_ringInverse_unit {k : ℕ} (hk : k ≠ 0) {a : R⟦X⟧} (ha : IsUnit a) :
    expand k hk (Ring.inverse a) = Ring.inverse (expand k hk a) := by
  have he : IsUnit (expand k hk a) := (expand k hk).isUnit_map ha
  calc expand k hk (Ring.inverse a)
      = expand k hk (Ring.inverse a) * (expand k hk a * Ring.inverse (expand k hk a)) := by
          rw [Ring.mul_inverse_cancel _ he, mul_one]
    _ = expand k hk (Ring.inverse a * a) * Ring.inverse (expand k hk a) := by
          rw [map_mul, mul_assoc]
    _ = Ring.inverse (expand k hk a) := by
          rw [Ring.inverse_mul_cancel _ ha, map_one, one_mul]

lemma unit_pow_mul_inv_le {u : R⟦X⟧} (hu : IsUnit u) {a b : ℕ} (hab : b ≤ a) :
    u ^ a * Ring.inverse (u ^ b) = u ^ (a - b) := by
  conv_lhs => rw [show a = (a - b) + b by omega, pow_add]
  rw [mul_assoc, Ring.mul_inverse_cancel _ (hu.pow b), mul_one]

lemma unit_pow_mul_inv_ge {u : R⟦X⟧} (hu : IsUnit u) {a b : ℕ} (hab : a ≤ b) :
    u ^ a * Ring.inverse (u ^ b) = Ring.inverse (u ^ (b - a)) := by
  conv_lhs => rw [show b = a + (b - a) by omega, pow_add]
  rw [ringInverse_mul_unit (hu.pow a) (hu.pow (b - a)), ← mul_assoc,
    Ring.mul_inverse_cancel _ (hu.pow a), one_mul]

lemma unit_inv_mul_inv {u : R⟦X⟧} (hu : IsUnit u) (a b : ℕ) :
    Ring.inverse (u ^ a) * Ring.inverse (u ^ b) = Ring.inverse (u ^ (a + b)) := by
  rw [pow_add, ringInverse_mul_unit (hu.pow a) (hu.pow b)]

lemma unit_pow_mul_inv_one {u : R⟦X⟧} (hu : IsUnit u) {a : ℕ} (ha : 1 ≤ a) :
    u ^ a * Ring.inverse u = u ^ (a - 1) := by
  simpa using unit_pow_mul_inv_le hu ha

lemma unit_inv_mul_inv_one {u : R⟦X⟧} (hu : IsUnit u) (a : ℕ) :
    Ring.inverse (u ^ a) * Ring.inverse u = Ring.inverse (u ^ (a + 1)) := by
  simpa using unit_inv_mul_inv hu a 1

end UnitAlgebra

section EllExpandHelpers

lemma expand_ell_to {k m r : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (hkm : k * m = r)
    (R : Type*) [CommRing R] :
    expand k hk (ell m hm R) = ell r hr R := by
  rw [expand_ell hk hm R]; exact ell_congr (mul_ne_zero hk hm) hr hkm R

lemma expand_ell_pow {k m r : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (hkm : k * m = r)
    (e : ℕ) : expand k hk (ell m hm ℤ ^ e) = ell r hr ℤ ^ e := by
  rw [map_pow, expand_ell_to hk hm hr hkm ℤ]

lemma expand_inv_ell_pow {k m r : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0)
    (hkm : k * m = r) (e : ℕ) :
    expand k hk (Ring.inverse (ell m hm ℤ ^ e)) = Ring.inverse (ell r hr ℤ ^ e) := by
  rw [expand_ringInverse_unit hk ((isUnit_ell m hm ℤ).pow e), expand_ell_pow hk hm hr hkm e]

lemma dissect_nsmul (m r c : ℕ) (f : ℤ⟦X⟧) :
    dissect m r (c • f) = c • dissect m r f := by ext n; simp

end EllExpandHelpers

section DissectEllOneSq

/-- Exact $2$-dissection of $\ell_1^{-2}$ in `ℤ⟦X⟧`:
$\ell_1^{-2} = \frac{\ell_8^5}{\ell_2^5 \ell_{16}^2} +
2 q \frac{\ell_4^2 \ell_{16}^2}{\ell_2^5 \ell_8}$. -/
theorem ringInverse_ell_one_sq_eq_dissect :
    Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) =
      ell 8 (NeZero.ne 8) ℤ ^ 5 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5) *
          Ring.inverse (ell 16 (NeZero.ne 16) ℤ ^ 2) +
        2 • (X * (ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 16 (NeZero.ne 16) ℤ ^ 2 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5) *
          Ring.inverse (ell 8 (NeZero.ne 8) ℤ))) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have hphi4 : expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) =
      ell 8 (NeZero.ne 8) ℤ ^ 5 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) *
        Ring.inverse (ell 16 (NeZero.ne 16) ℤ ^ 2) := by
    rw [ramanujanPhi_eq_ell_quot, map_mul, map_mul,
      expand_ell_pow (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl 5,
      expand_inv_ell_pow (NeZero.ne 4) one_ne_zero (NeZero.ne 4) rfl 2,
      expand_inv_ell_pow (NeZero.ne 4) (NeZero.ne 4) (NeZero.ne 16) rfl 2]
  have hpsi8 : expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) =
      ell 16 (NeZero.ne 16) ℤ ^ 2 * Ring.inverse (ell 8 (NeZero.ne 8) ℤ) := by
    rw [ramanujanPsi_eq_ell_quot, map_mul,
      expand_ell_pow (NeZero.ne 8) (NeZero.ne 2) (NeZero.ne 16) rfl 2,
      expand_ringInverse_unit (NeZero.ne 8) (isUnit_ell 1 one_ne_zero ℤ),
      expand_ell_to (NeZero.ne 8) one_ne_zero (NeZero.ne 8) rfl ℤ]
  have hphi := ramanujanPhi_eq_expand_four_add (R := ℤ)
  rw [hphi4, hpsi8, ramanujanPhi_eq_ell_quot] at hphi
  have h2 : ell 2 (NeZero.ne 2) ℤ ^ 5 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5) = 1 :=
    Ring.mul_inverse_cancel _ (hu2.pow 5)
  have h4 : Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) * ell 4 (NeZero.ne 4) ℤ ^ 2 = 1 :=
    Ring.inverse_mul_cancel _ (hu4.pow 2)
  have hinv : Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) =
      (ell 2 (NeZero.ne 2) ℤ ^ 5 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)) *
      ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5) := by
    calc Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)
        = (1 : ℤ⟦X⟧) * 1 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) := by rw [one_mul, one_mul]
      _ = (ell 2 (NeZero.ne 2) ℤ ^ 5 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5)) *
            (Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) * ell 4 (NeZero.ne 4) ℤ ^ 2) *
            Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) := by rw [h2, h4]
      _ = _ := by
            generalize Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5) = ia
            generalize Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) = ib
            generalize Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) = ic
            generalize ell 2 (NeZero.ne 2) ℤ = e2; generalize ell 4 (NeZero.ne 4) ℤ = e4; ring
  rw [hinv, hphi, add_mul, add_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · calc (ell 8 (NeZero.ne 8) ℤ ^ 5 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) *
            Ring.inverse (ell 16 (NeZero.ne 16) ℤ ^ 2)) *
          ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5)
        = (ell 8 (NeZero.ne 8) ℤ ^ 5 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5) *
            Ring.inverse (ell 16 (NeZero.ne 16) ℤ ^ 2)) *
          (Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) * ell 4 (NeZero.ne 4) ℤ ^ 2) := by
            generalize Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5) = ia
            generalize Ring.inverse (ell 16 (NeZero.ne 16) ℤ ^ 2) = ib
            generalize Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) = ic
            generalize ell 8 (NeZero.ne 8) ℤ = e8; generalize ell 4 (NeZero.ne 4) ℤ = e4; ring
      _ = _ := by rw [h4, mul_one]
  · rw [smul_mul_assoc, smul_mul_assoc]
    refine congrArg (2 • ·) ?_
    generalize Ring.inverse (ell 8 (NeZero.ne 8) ℤ) = ic
    generalize Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5) = id
    generalize ell 4 (NeZero.ne 4) ℤ = e4; generalize ell 16 (NeZero.ne 16) ℤ = e16
    generalize (X : ℤ⟦X⟧) = x; ring

private lemma expand_two_dissect_ell_one_sq :
    expand 2 (NeZero.ne 2) (ell 4 (NeZero.ne 4) ℤ ^ 5 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)) +
      X * expand 2 (NeZero.ne 2) (2 • (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ))) =
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) := by
  rw [ringInverse_ell_one_sq_eq_dissect, map_mul, map_mul,
    expand_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 5,
    expand_inv_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 5,
    expand_inv_ell_pow (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl 2,
    map_nsmul, map_mul, map_mul, map_mul,
    expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 2,
    expand_ell_pow (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl 2,
    expand_inv_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 5,
    expand_ringInverse_unit (NeZero.ne 2) (isUnit_ell 4 (NeZero.ne 4) ℤ),
    expand_ell_to (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl ℤ,
    mul_smul_comm]

/-- Even $2$-dissection component of $\ell_1^{-2}$:
$\mathrm{dissect}_{2, 0}(\ell_1^{-2}) = \frac{\ell_4^5}{\ell_1^5 \ell_8^2}$. -/
theorem dissect_two_zero_ringInverse_ell_one_sq :
    dissect 2 0 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) =
      ell 4 (NeZero.ne 4) ℤ ^ 5 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) *
        Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2) :=
  dissect_two_zero_of_eq expand_two_dissect_ell_one_sq.symm

/-- Odd $2$-dissection component of $\ell_1^{-2}$:
$\mathrm{dissect}_{2, 1}(\ell_1^{-2}) = 2 \frac{\ell_2^2 \ell_8^2}{\ell_1^5 \ell_4}$. -/
theorem dissect_two_one_ringInverse_ell_one_sq :
    dissect 2 1 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) =
      2 • (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) :=
  dissect_two_one_of_eq expand_two_dissect_ell_one_sq.symm

private lemma hSeries_factor :
    hSeries = expand 2 (NeZero.ne 2)
      (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) := by
  rw [hSeries_eq_ell, map_mul, map_mul,
    expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ,
    expand_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 2,
    expand_ringInverse_unit (NeZero.ne 2) (isUnit_ell 2 (NeZero.ne 2) ℤ),
    expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ]; ring

/-- Even $2$-dissection of $H(q)$ (`\eqref{a40}`):
$\sum_{n=0}^{\infty} h(2n) q^n = \frac{\ell_4^7}{\ell_1^4 \ell_2 \ell_8^2}$. -/
theorem dissect_two_zero_hSeries :
    dissect 2 0 hSeries = ell 4 (NeZero.ne 4) ℤ ^ 7 *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
      Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  rw [hSeries_factor, dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_two_zero_ringInverse_ell_one_sq]
  have h1 : ell 1 one_ne_zero ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) =
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) := by
    simpa using unit_pow_mul_inv_ge hu1 (by decide : 1 ≤ 5)
  rw [← h1]; ring

/-- Odd $2$-dissection of $H(q)$ (`\eqref{a43}`):
$\sum_{n=0}^{\infty} h(2n+1) q^n = 2 \frac{\ell_2 \ell_4 \ell_8^2}{\ell_1^4}$. -/
theorem dissect_two_one_hSeries :
    dissect 2 1 hSeries = 2 • (ell 2 (NeZero.ne 2) ℤ * ell 4 (NeZero.ne 4) ℤ *
      ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  rw [hSeries_factor, dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_two_one_ringInverse_ell_one_sq, mul_smul_comm]
  refine congrArg (2 • ·) ?_
  have h1 : ell 1 one_ne_zero ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) =
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) := by
    simpa using unit_pow_mul_inv_ge hu1 (by decide : 1 ≤ 5)
  have h2 : ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
      ell 2 (NeZero.ne 2) ℤ := by simpa using unit_pow_mul_inv_one hu2 (by decide : 1 ≤ 2)
  have h4 : ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) =
      ell 4 (NeZero.ne 4) ℤ := by simpa using unit_pow_mul_inv_one hu4 (by decide : 1 ≤ 2)
  rw [← h1]
  calc (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) *
        (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ))
      = (ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) *
          (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) *
          ell 8 (NeZero.ne 8) ℤ ^ 2 *
          (ell 1 one_ne_zero ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 5)) := by ring
    _ = _ := by rw [h2, h4]

private lemma gSeries_two_factor :
    gSeries 2 (NeZero.ne 2) = expand 2 (NeZero.ne 2)
      (ell 2 (NeZero.ne 2) ℤ ^ 5 * Ring.inverse (ell 1 one_ne_zero ℤ) *
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)) *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) := by
  rw [gSeries_two_eq_ell, map_mul, map_mul,
    expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 5,
    expand_ringInverse_unit (NeZero.ne 2) (isUnit_ell 1 one_ne_zero ℤ),
    expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ,
    expand_inv_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 2]; ring

private lemma dissect_two_zero_gSeries_two_eq :
    dissect 2 0 (gSeries 2 (NeZero.ne 2)) =
      ell 2 (NeZero.ne 2) ℤ ^ 5 * ell 4 (NeZero.ne 4) ℤ ^ 3 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 6) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  rw [gSeries_two_factor, dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_two_zero_ringInverse_ell_one_sq]
  have h1 : Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) =
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 6) := by rw [mul_comm, unit_inv_mul_inv_one hu1 5]
  have h4 : ell 4 (NeZero.ne 4) ℤ ^ 5 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) =
      ell 4 (NeZero.ne 4) ℤ ^ 3 := unit_pow_mul_inv_le hu4 (by decide)
  rw [← h1, ← h4]; ring

private lemma dissect_two_one_gSeries_two_eq :
    dissect 2 1 (gSeries 2 (NeZero.ne 2)) =
      2 • (ell 2 (NeZero.ne 2) ℤ ^ 7 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 6) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 3)) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  rw [gSeries_two_factor, dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_two_one_ringInverse_ell_one_sq, mul_smul_comm]
  refine congrArg (2 • ·) ?_
  have h1 : Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) =
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 6) := by rw [mul_comm, unit_inv_mul_inv_one hu1 5]
  have h4 : Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) =
      Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 3) := unit_inv_mul_inv_one hu4 2
  rw [← h1, ← h4]; ring

private lemma dissect_two_one_ringInverse_ell_one_pow_six :
    dissect 2 1 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 6)) =
      6 • (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 4 (NeZero.ne 4) ℤ ^ 9 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 15) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)) +
      8 • (X * (ell 2 (NeZero.ne 2) ℤ ^ 6 * ell 8 (NeZero.ne 8) ℤ ^ 6 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 15) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 3))) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have hu8 := isUnit_ell 8 (NeZero.ne 8) ℤ
  set A : ℤ⟦X⟧ := ell 4 (NeZero.ne 4) ℤ ^ 5 *
    Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)
  set B : ℤ⟦X⟧ := ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
    Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)
  have h6 : Ring.inverse (ell 1 one_ne_zero ℤ ^ 6) =
      expand 2 (NeZero.ne 2) (A ^ 3 + 12 • (X * (A * B ^ 2))) +
        X * expand 2 (NeZero.ne 2) (6 • (A ^ 2 * B) + 8 • (X * B ^ 3)) := by
    have hpow : Ring.inverse (ell 1 one_ne_zero ℤ ^ 6) =
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, ringInverse_pow_unit (hu1.pow 2) 3]
    have h12 : Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) =
        expand 2 (NeZero.ne 2) A + X * (2 • expand 2 (NeZero.ne 2) B) := by
      rw [← map_nsmul]; exact expand_two_dissect_ell_one_sq.symm
    have hX : expand 2 (NeZero.ne 2) (X : ℤ⟦X⟧) = X ^ 2 := expand_X (p := 2) (NeZero.ne 2)
    have hR : expand 2 (NeZero.ne 2) (A ^ 3 + 12 • (X * (A * B ^ 2))) +
        X * expand 2 (NeZero.ne 2) (6 • (A ^ 2 * B) + 8 • (X * B ^ 3)) =
        (expand 2 (NeZero.ne 2) A ^ 3 +
          12 • (X ^ 2 * (expand 2 (NeZero.ne 2) A * expand 2 (NeZero.ne 2) B ^ 2))) +
        X * (6 • (expand 2 (NeZero.ne 2) A ^ 2 * expand 2 (NeZero.ne 2) B) +
          8 • (X ^ 2 * expand 2 (NeZero.ne 2) B ^ 3)) := by
      simp only [map_add, map_mul, map_pow, map_nsmul, hX]
    rw [hpow, h12, hR]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hi1 : Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) ^ 3 =
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 15) := by
    rw [ringInverse_pow_unit hu1 5, ← pow_mul, ← ringInverse_pow_unit hu1 15]
  rw [dissect_two_one_of_eq h6]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg (6 • ·) ?_
    dsimp only [A, B]
    have h4 : ell 4 (NeZero.ne 4) ℤ ^ 10 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) =
        ell 4 (NeZero.ne 4) ℤ ^ 9 := unit_pow_mul_inv_one hu4 (by decide)
    have h8 : Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2) ^ 2 * ell 8 (NeZero.ne 8) ℤ ^ 2 =
        Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2) := by
      rw [sq (Ring.inverse _), mul_assoc, Ring.inverse_mul_cancel _ (hu8.pow 2), mul_one]
    rw [← hi1, ← h4]; nth_rw 2 [← h8]; ring
  · refine congrArg (fun z ↦ 8 • (X * z)) ?_
    dsimp only [B]
    have hi4 : Ring.inverse (ell 4 (NeZero.ne 4) ℤ) ^ 3 =
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 3) := (ringInverse_pow_unit hu4 3).symm
    rw [← hi1, ← hi4]; ring

/-- Congruence `\eqref{a32}`:
$\sum_{n=0}^{\infty} g_2(8n+2) q^n \equiv 6 \frac{\ell_2^7}{\ell_4^2} \pmod{4}$. -/
theorem dissect_two_zero_dissect_two_one_dissect_two_zero_gSeries_two :
    SeriesCongMod 4
      (dissect 2 0 (dissect 2 1 (dissect 2 0 (gSeries 2 (NeZero.ne 2)))))
      (6 • (ell 2 (NeZero.ne 2) ℤ ^ 7 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2))) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have hfact : dissect 2 0 (gSeries 2 (NeZero.ne 2)) =
      expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ ^ 5 * ell 2 (NeZero.ne 2) ℤ ^ 3 *
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)) *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 6) := by
    rw [dissect_two_zero_gSeries_two_eq, map_mul, map_mul,
      expand_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 5,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 3,
      expand_inv_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 2]; ring
  have hmod2 : SeriesCongMod 2
      (ell 2 (NeZero.ne 2) ℤ ^ 5 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 10)) 1 := by
    have hinv := SeriesCongMod.ringInverse (hu1.pow 10) (hu2.pow 5)
      (ell_two_mul_pow_congr_two 1 one_ne_zero 5).symm
    have hmul := (SeriesCongMod.refl 2 (ell 2 (NeZero.ne 2) ℤ ^ 5)).mul hinv
    rwa [Ring.mul_inverse_cancel _ (hu2.pow 5)] at hmul
  have hterm1 : SeriesCongMod 4
      (6 • ((ell 1 one_ne_zero ℤ ^ 5 * ell 2 (NeZero.ne 2) ℤ ^ 3 *
          Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)) *
        (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 4 (NeZero.ne 4) ℤ ^ 9 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 15) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2))))
      (6 • (ell 4 (NeZero.ne 4) ℤ ^ 7 * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2))) := by
    have heq : (ell 1 one_ne_zero ℤ ^ 5 * ell 2 (NeZero.ne 2) ℤ ^ 3 *
          Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)) *
        (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 4 (NeZero.ne 4) ℤ ^ 9 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 15) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)) =
        (ell 2 (NeZero.ne 2) ℤ ^ 5 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 10)) *
          (ell 4 (NeZero.ne 4) ℤ ^ 7 * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)) := by
      rw [← unit_pow_mul_inv_ge hu1 (by decide : 5 ≤ 15),
        ← unit_pow_mul_inv_le hu4 (by decide : 2 ≤ 9)]; ring
    rw [heq]
    have hmul2 := hmod2.mul
      (SeriesCongMod.refl 2 (ell 4 (NeZero.ne 4) ℤ ^ 7 * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)))
    rw [one_mul] at hmul2
    exact (hmul2.nsmul_left 6).of_dvd_mod (by decide : (4 : ℤ) ∣ 6 * 2)
  have hterm2 : SeriesCongMod 4
      (8 • ((ell 1 one_ne_zero ℤ ^ 5 * ell 2 (NeZero.ne 2) ℤ ^ 3 *
          Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)) *
        (X * (ell 2 (NeZero.ne 2) ℤ ^ 6 * ell 8 (NeZero.ne 8) ℤ ^ 6 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 15) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 3)))))
      0 := fun n ↦ by
    rw [Int.modEq_iff_dvd, map_zero, zero_sub, map_nsmul, nsmul_eq_mul]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (by decide : (4 : ℤ) ∣ 8) _)
  have hcomb : SeriesCongMod 4
      (dissect 2 1 (dissect 2 0 (gSeries 2 (NeZero.ne 2))))
      (expand 2 (NeZero.ne 2)
        (6 • (ell 2 (NeZero.ne 2) ℤ ^ 7 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)))) := by
    rw [hfact, dissect_expand_mul (NeZero.ne 2) (by decide),
      dissect_two_one_ringInverse_ell_one_pow_six, mul_add, mul_smul_comm, mul_smul_comm]
    have hsum := hterm1.add hterm2
    rw [add_zero] at hsum
    rw [map_nsmul, map_mul,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 7,
      expand_inv_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 2]
    exact hsum
  simpa only [dissect_expand_zero] using hcomb.dissect 2 0

/-- Congruence `\eqref{a33}`:
$\sum_{n=0}^{\infty} g_2(4n+3) q^n \equiv 4 \frac{\ell_4^{11}}{\ell_2^5 \ell_8^2} \pmod{8}$. -/
theorem dissect_two_one_dissect_two_one_gSeries_two :
    SeriesCongMod 8
      (dissect 2 1 (dissect 2 1 (gSeries 2 (NeZero.ne 2))))
      (4 • (ell 4 (NeZero.ne 4) ℤ ^ 11 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5) *
        Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2))) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hfact : dissect 2 1 (gSeries 2 (NeZero.ne 2)) =
      2 • (expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ ^ 7 * ell 4 (NeZero.ne 4) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3)) *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 6)) := by
    rw [dissect_two_one_gSeries_two_eq]
    refine congrArg (2 • ·) ?_
    rw [map_mul, map_mul,
      expand_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 7,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 2,
      expand_inv_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 3]; ring
  rw [hfact, dissect_nsmul, dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_two_one_ringInverse_ell_one_pow_six, mul_add, smul_add, mul_smul_comm, mul_smul_comm,
    ← mul_nsmul, ← mul_nsmul]
  have hmod2 : SeriesCongMod 2
      (Ring.inverse (ell 1 one_ne_zero ℤ ^ 8) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ))
      (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5)) := by
    have hinv := SeriesCongMod.ringInverse (hu1.pow 8) (hu2.pow 4)
      (ell_two_mul_pow_congr_two 1 one_ne_zero 4).symm
    have hmul := hinv.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 2 (NeZero.ne 2) ℤ)))
    rwa [unit_inv_mul_inv_one hu2 4] at hmul
  have heq : (ell 1 one_ne_zero ℤ ^ 7 * ell 4 (NeZero.ne 4) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3)) *
      (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 4 (NeZero.ne 4) ℤ ^ 9 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 15) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)) =
      ell 4 (NeZero.ne 4) ℤ ^ 11 *
        (Ring.inverse (ell 1 one_ne_zero ℤ ^ 8) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) *
        Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2) := by
    have h2 : ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3) =
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) := by
      simpa using unit_pow_mul_inv_ge hu2 (by decide : 2 ≤ 3)
    rw [← unit_pow_mul_inv_ge hu1 (by decide : 7 ≤ 15), ← h2]; ring
  rw [heq]
  have h12 : SeriesCongMod 8
      (12 • (ell 4 (NeZero.ne 4) ℤ ^ 11 *
        (Ring.inverse (ell 1 one_ne_zero ℤ ^ 8) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) *
        Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)))
      (4 • (ell 4 (NeZero.ne 4) ℤ ^ 11 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5) *
        Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2))) := by
    have hprod2 := ((SeriesCongMod.refl 2 (ell 4 (NeZero.ne 4) ℤ ^ 11)).mul hmod2).mul
      (SeriesCongMod.refl 2 (Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)))
    refine ((hprod2.nsmul_left 12).of_dvd_mod (by decide : (8 : ℤ) ∣ 12 * 2)).trans fun n ↦ ?_
    rw [Int.modEq_iff_dvd, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    set c := (ell 4 (NeZero.ne 4) ℤ ^ 11 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5) *
      Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)).coeff n
    exact ⟨-c, by ring⟩
  have h16 : SeriesCongMod 8
      (16 • ((ell 1 one_ne_zero ℤ ^ 7 * ell 4 (NeZero.ne 4) ℤ ^ 2 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3)) *
        (X * (ell 2 (NeZero.ne 2) ℤ ^ 6 * ell 8 (NeZero.ne 8) ℤ ^ 6 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 15) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 3)))))
      0 := fun n ↦ by
    rw [Int.modEq_iff_dvd, map_zero, zero_sub, map_nsmul, nsmul_eq_mul]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (by decide : (8 : ℤ) ∣ 16) _)
  simpa only [add_zero] using h12.add h16

end DissectEllOneSq

end Papers.arxiv_2507_10020
