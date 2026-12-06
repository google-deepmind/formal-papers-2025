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

public import Papers.arxiv_2507_10020.DissectionsHT

/-!
# Dissections and Modular Congruences for $S(q)$ (`arXiv:2507.10020`)

Exact and modular $2$-, $3$-, $6$-, and $12$-dissections of the generating series $S(q)$ from
Section 4 (`\eqref{30}`–`\eqref{47}`) of Sabi Biswas and Nipen Saikia, *Some New Congruences and
Partition-Theoretic Interpretations for the Coefficients of Some Rogers-Ramanujan Type Identities*
(`arXiv:2507.10020`), proved under standard Lean axioms:

* Odd $2$-dissection `\eqref{30}` (`dissect_two_one_sSeries`) and its exact $3$-dissection
  `\eqref{31}` (`dissect_two_one_sSeries_eq_three_dissect`).
* $6$- and $12$-dissections modulo $16$ (`\eqref{33}` `dissect_six_one_sSeries_congr_sixteen` and
  `\eqref{47}` `dissect_twelve_seven_sSeries_congr_sixteen`).
* $6$- and $12$-dissections modulo $8$ (`\eqref{34}` `dissect_six_five_sSeries_congr_eight`,
  `\eqref{35}` `dissect_twelve_five_sSeries_congr_eight`, and `\eqref{s1}`
  `dissect_twelve_eleven_sSeries_congr_eight`).
* $6$-dissection modulo $8$ (`dissect_six_three_sSeries_congr_eight`) and its modulo-$4$
  reduction `\eqref{36}` (`dissect_six_three_sSeries_congr_four`).

## Source correspondence

Section 4 (`\eqref{30}`, `\eqref{31}`, `\eqref{33}`, `\eqref{34}`, `\eqref{35}`, `\eqref{s1}`,
`\eqref{36}`, `\eqref{47}`) of `Rogers-Ramanujan-identities.tex`
(`arXiv:2507.10020`).

-/

public section

open PowerSeries QAnalogue
open scoped Finset PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_10020

attribute [local irreducible] ell

/-! ### Part 1: Private Dissection Composition and Expansion Helpers -/

section Helpers

private lemma dissect_comp (a r b s : ℕ) (f : ℤ⟦X⟧) :
    dissect a r (dissect b s f) = dissect (b * a) (b * r + s) f := by
  ext n
  simp only [coeff_dissect]
  congr 1
  ring

private lemma expand_comm (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (f : ℤ⟦X⟧) :
    expand a ha (expand b hb f) = expand b hb (expand a ha f) := by
  ext n
  by_cases hab : a * b ∣ n
  · obtain ⟨k, rfl⟩ := hab
    calc (expand a ha (expand b hb f)).coeff (a * b * k)
        = (expand a ha (expand b hb f)).coeff (a * (b * k)) := by rw [mul_assoc]
      _ = (expand b hb f).coeff (b * k) := coeff_expand_mul ..
      _ = f.coeff k := coeff_expand_mul ..
      _ = (expand a ha f).coeff (a * k) := (coeff_expand_mul ..).symm
      _ = (expand b hb (expand a ha f)).coeff (b * (a * k)) := (coeff_expand_mul ..).symm
      _ = _ := by rw [← mul_assoc, mul_comm b a]
  · have hl : (expand a ha (expand b hb f)).coeff n = 0 := by
      by_cases ha' : a ∣ n
      · obtain ⟨r, rfl⟩ := ha'; rw [coeff_expand_mul]
        exact coeff_expand_of_not_dvd b hb f fun ⟨k, hk⟩ ↦ hab ⟨k, by rw [hk, mul_assoc]⟩
      · exact coeff_expand_of_not_dvd a ha _ ha'
    have hr : (expand b hb (expand a ha f)).coeff n = 0 := by
      by_cases hb' : b ∣ n
      · obtain ⟨r, rfl⟩ := hb'; rw [coeff_expand_mul]
        exact coeff_expand_of_not_dvd a ha f fun ⟨k, hk⟩ ↦ hab ⟨k, by rw [hk]; ring⟩
      · exact coeff_expand_of_not_dvd b hb _ hb'
    rw [hl, hr]

private lemma dissect_two_one_expand_three (f : ℤ⟦X⟧) :
    dissect 2 1 (expand 3 (NeZero.ne 3) f) = X * expand 3 (NeZero.ne 3) (dissect 2 1 f) := by
  have heq : expand 3 (NeZero.ne 3) f =
      expand 2 (NeZero.ne 2) (expand 3 (NeZero.ne 3) (dissect 2 0 f)) +
        X * expand 2 (NeZero.ne 2) (X * expand 3 (NeZero.ne 3) (dissect 2 1 f)) := by
    conv_lhs => rw [eq_expand_two_dissect_add f]
    rw [map_add, map_mul, expand_X, expand_comm 3 2 (NeZero.ne 3) (NeZero.ne 2),
      expand_comm 3 2 (NeZero.ne 3) (NeZero.ne 2),
      show (X : ℤ⟦X⟧) ^ 3 = X * expand 2 (NeZero.ne 2) X by rw [expand_X]; ring,
      mul_assoc, ← map_mul]
  exact dissect_two_one_of_eq heq

end Helpers

/-! ### Part 2: Odd $2$-Dissection `\eqref{30}` and Exact $3$-Dissection `\eqref{31}` -/

section DissectionsS23

/-- Odd $2$-dissection of $S(q)$ (`\eqref{30}`):
$\sum_{n=0}^{\infty} s(2n+1) q^n = 2 q \frac{\ell_2 \ell_{24}^2}{\ell_1^2 \ell_{12}}$. -/
theorem dissect_two_one_sSeries :
    dissect 2 1 sSeries = 2 • (X * (ell 2 (NeZero.ne 2) ℤ * ell 24 (NeZero.ne 24) ℤ ^ 2 *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ))) := by
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hfac : sSeries =
      expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ * ell 3 (NeZero.ne 3) ℤ ^ 5 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2)) *
        expand 3 (NeZero.ne 3) (Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) := by
    rw [sSeries_eq_ell, map_mul, map_mul, map_mul,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl 5,
      expand_inv_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 2,
      expand_inv_ell_pow (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl 2,
      expand_inv_ell_pow (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl 2]
    ring
  rw [hfac, dissect_expand_mul (NeZero.ne 2) (by decide), dissect_two_one_expand_three,
    dissect_two_one_ringInverse_ell_one_sq, map_nsmul, map_mul, map_mul, map_mul,
    expand_ell_pow (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl 2,
    expand_ell_pow (NeZero.ne 3) (NeZero.ne 8) (NeZero.ne 24) rfl 2,
    expand_inv_ell_pow (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl 5,
    expand_ringInverse_unit (NeZero.ne 3) (isUnit_ell 4 (NeZero.ne 4) ℤ),
    expand_ell_to (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl ℤ,
    mul_smul_comm, mul_smul_comm]
  refine congrArg (2 • ·) ?_
  have h3c : ell 3 (NeZero.ne 3) ℤ ^ 5 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 5) = 1 :=
    Ring.mul_inverse_cancel _ (hu3.pow 5)
  have h6c : Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2) * ell 6 (NeZero.ne 6) ℤ ^ 2 = 1 :=
    Ring.inverse_mul_cancel _ (hu6.pow 2)
  calc (ell 2 (NeZero.ne 2) ℤ * ell 3 (NeZero.ne 3) ℤ ^ 5 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2)) *
        (X * (ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 24 (NeZero.ne 24) ℤ ^ 2 *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 5) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)))
      = X * (ell 2 (NeZero.ne 2) ℤ * ell 24 (NeZero.ne 24) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ) *
          (ell 3 (NeZero.ne 3) ℤ ^ 5 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 5)) *
          (Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2) * ell 6 (NeZero.ne 6) ℤ ^ 2)) := by ring
    _ = _ := by rw [h3c, h6c, mul_one, mul_one]

/-- Exact $3$-dissection of $\sum_{n=0}^{\infty} s(2n+1) q^n$ (`\eqref{31}`):
$\sum_{n=0}^{\infty} s(2n+1) q^n =
2 q \frac{\ell_6^4 \ell_9^6 \ell_{24}^2}{\ell_3^8 \ell_{12} \ell_{18}^3} +
4 q^2 \frac{\ell_6^3 \ell_9^3 \ell_{24}^2}{\ell_3^7 \ell_{12}} +
8 q^3 \frac{\ell_6^2 \ell_{18}^3 \ell_{24}^2}{\ell_3^6 \ell_{12}}$. -/
theorem dissect_two_one_sSeries_eq_three_dissect :
    dissect 2 1 sSeries =
      2 • (X * (ell 6 (NeZero.ne 6) ℤ ^ 4 * ell 9 (NeZero.ne 9) ℤ ^ 6 *
          ell 24 (NeZero.ne 24) ℤ ^ 2 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ ^ 3))) +
        4 • (X ^ 2 * (ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 9 (NeZero.ne 9) ℤ ^ 3 *
          ell 24 (NeZero.ne 24) ℤ ^ 2 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 7) *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ))) +
        8 • (X ^ 3 * (ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 18 (NeZero.ne 18) ℤ ^ 3 *
          ell 24 (NeZero.ne 24) ℤ ^ 2 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 6) *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ))) := by
  rw [dissect_two_one_sSeries]
  have hfac : ell 2 (NeZero.ne 2) ℤ * ell 24 (NeZero.ne 24) ℤ ^ 2 *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ) =
      (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) *
        (ell 24 (NeZero.ne 24) ℤ ^ 2 * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) := by ring
  rw [hfac, ell_two_mul_inv_ell_one_sq_eq_dissect, add_mul, add_mul, mul_add, mul_add,
    smul_add, smul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine congrArg (2 • ·) ?_; ring
  · simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  · simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

private lemma dissect_two_one_sSeries_three_dissect_expand :
    dissect 2 1 sSeries =
      expand 3 (NeZero.ne 3) (8 • (X * (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 3 *
          ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 6) *
          Ring.inverse (ell 4 (NeZero.ne 4) ℤ)))) +
        X * expand 3 (NeZero.ne 3) (2 • (ell 2 (NeZero.ne 2) ℤ ^ 4 * ell 3 (NeZero.ne 3) ℤ ^ 6 *
          ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 8) *
          Ring.inverse (ell 4 (NeZero.ne 4) ℤ) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 3))) +
        X ^ 2 * expand 3 (NeZero.ne 3) (4 • (ell 2 (NeZero.ne 2) ℤ ^ 3 *
          ell 3 (NeZero.ne 3) ℤ ^ 3 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 7) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ))) := by
  rw [dissect_two_one_sSeries_eq_three_dissect]
  have h0 : expand 3 (NeZero.ne 3) (8 • (X * (ell 2 (NeZero.ne 2) ℤ ^ 2 *
      ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 6) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)))) =
      8 • (X ^ 3 * (ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 18 (NeZero.ne 18) ℤ ^ 3 *
        ell 24 (NeZero.ne 24) ℤ ^ 2 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 6) *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ))) := by
    rw [map_nsmul, map_mul, expand_X, map_mul, map_mul, map_mul, map_mul,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl 2,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl 3,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 8) (NeZero.ne 24) rfl 2,
      expand_inv_ell_pow (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl 6,
      expand_ringInverse_unit (NeZero.ne 3) (isUnit_ell 4 (NeZero.ne 4) ℤ),
      expand_ell_to (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl ℤ]
  have h1 : X * expand 3 (NeZero.ne 3) (2 • (ell 2 (NeZero.ne 2) ℤ ^ 4 *
      ell 3 (NeZero.ne 3) ℤ ^ 6 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 8) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
      Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 3))) =
      2 • (X * (ell 6 (NeZero.ne 6) ℤ ^ 4 * ell 9 (NeZero.ne 9) ℤ ^ 6 *
        ell 24 (NeZero.ne 24) ℤ ^ 2 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ ^ 3))) := by
    rw [map_nsmul, map_mul, map_mul, map_mul, map_mul, map_mul,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl 4,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl 6,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 8) (NeZero.ne 24) rfl 2,
      expand_inv_ell_pow (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl 8,
      expand_ringInverse_unit (NeZero.ne 3) (isUnit_ell 4 (NeZero.ne 4) ℤ),
      expand_ell_to (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl ℤ,
      expand_inv_ell_pow (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl 3,
      mul_smul_comm]
  have h2 : X ^ 2 * expand 3 (NeZero.ne 3) (4 • (ell 2 (NeZero.ne 2) ℤ ^ 3 *
      ell 3 (NeZero.ne 3) ℤ ^ 3 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 7) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ))) =
      4 • (X ^ 2 * (ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 9 (NeZero.ne 9) ℤ ^ 3 *
        ell 24 (NeZero.ne 24) ℤ ^ 2 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 7) *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ))) := by
    rw [map_nsmul, map_mul, map_mul, map_mul, map_mul,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl 3,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl 3,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 8) (NeZero.ne 24) rfl 2,
      expand_inv_ell_pow (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl 7,
      expand_ringInverse_unit (NeZero.ne 3) (isUnit_ell 4 (NeZero.ne 4) ℤ),
      expand_ell_to (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl ℤ,
      mul_smul_comm]
  rw [h0, h1, h2]; ring

end DissectionsS23

/-! ### Part 3: Dissections Modulo $16$ (`\eqref{33}` and `\eqref{47}`) -/

section DissectionsSMod16

/-- Congruence `\eqref{33}`:
$\sum_{n=0}^{\infty} s(6n+1) q^n \equiv 8 q \frac{\ell_6^3 \ell_8^2}{\ell_2 \ell_4} \pmod{16}$. -/
theorem dissect_six_one_sSeries_congr_sixteen :
    SeriesCongMod 16 (dissect 6 1 sSeries)
      (8 • (X * (ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)))) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have h61 : dissect 6 1 sSeries =
      8 • (X * (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 3 *
        ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 6) *
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ))) := by
    rw [show dissect 6 1 sSeries = dissect 3 0 (dissect 2 1 sSeries) by
        rw [dissect_comp],
      dissect_three_zero_of_eq dissect_two_one_sSeries_three_dissect_expand]
  rw [h61]
  have h1inv : SeriesCongMod 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 6))
      (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3)) :=
    (ell_inv_pow_congr_two 1 one_ne_zero 3).symm
  have h23 : ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3) =
      Ring.inverse (ell 2 (NeZero.ne 2) ℤ) := by
    simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_ge hu2 (by decide : 2 ≤ 3)
  have heq : X * (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 3 *
        ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 6) *
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) =
      (X * ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 3 *
        ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 6) := by ring
  rw [heq]
  have hprod := (SeriesCongMod.refl 2 (X * ell 2 (NeZero.ne 2) ℤ ^ 2 *
      ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
      Ring.inverse (ell 4 (NeZero.ne 4) ℤ))).mul h1inv
  have heqR : (X * ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 3 *
        ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3) =
      X * (ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) := by
    calc (X * ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 3 *
          ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3)
        = X * (ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
            (ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3)) *
            Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) := by ring
      _ = _ := by rw [h23]
  rw [heqR] at hprod
  exact (hprod.nsmul_left 8).of_dvd_mod (by decide : (16 : ℤ) ∣ 8 * 2)

/-- Congruence `\eqref{47}`:
$\sum_{n=0}^{\infty} s(12n+7) q^n \equiv 8 \frac{\ell_4^5 \ell_6^2}{\ell_2^3 \ell_{12}} +
8 q \frac{\ell_4 \ell_{12}^3}{\ell_2} \pmod{16}$. -/
theorem dissect_twelve_seven_sSeries_congr_sixteen :
    SeriesCongMod 16 (dissect 12 7 sSeries)
      (8 • (ell 4 (NeZero.ne 4) ℤ ^ 5 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) +
        8 • (X * (ell 4 (NeZero.ne 4) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 3 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ)))) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have h12_7 : dissect 12 7 sSeries = dissect 2 1 (dissect 6 1 sSeries) := by
    rw [dissect_comp]
  have hd := dissect_six_one_sSeries_congr_sixteen.dissect 2 1
  rw [← h12_7] at hd
  have hdis : dissect 2 1 (8 • (X * (ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
      Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)))) =
      8 • (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
        (ell 3 (NeZero.ne 3) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ))) := by
    have hexp : X * (ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) =
        X * expand 2 (NeZero.ne 2) (ell 4 (NeZero.ne 4) ℤ ^ 2 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
          (ell 3 (NeZero.ne 3) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ))) := by
      rw [map_mul, map_mul, map_mul,
        expand_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 2,
        expand_ringInverse_unit (NeZero.ne 2) hu2,
        expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ,
        expand_ell_pow (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl 3,
        expand_ringInverse_unit (NeZero.ne 2) (isUnit_ell 1 one_ne_zero ℤ),
        expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ]
      ring
    rw [dissect_nsmul, hexp, ← pow_one (X : ℤ⟦X⟧), dissect_X_pow_mul, dissect_expand_zero]
  rw [hdis, ell_three_cube_mul_inv_ell_one_eq_dissect, mul_add, smul_add] at hd
  have hL : ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
      (ell 4 (NeZero.ne 4) ℤ ^ 3 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) =
      ell 4 (NeZero.ne 4) ℤ ^ 5 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ) := by
    have h2 : Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3) := unit_inv_mul_inv_one hu2 2
    rw [← h2]; ring
  have hR : ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
      (X * (ell 12 (NeZero.ne 12) ℤ ^ 3 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ))) =
      X * (ell 4 (NeZero.ne 4) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 3 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) := by
    have h4 : ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) =
        ell 4 (NeZero.ne 4) ℤ := by
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_one hu4 (by decide : 1 ≤ 2)
    calc ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
          (X * (ell 12 (NeZero.ne 12) ℤ ^ 3 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)))
        = X * ((ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) *
            ell 12 (NeZero.ne 12) ℤ ^ 3 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) := by ring
      _ = _ := by rw [h4]
  rwa [hL, hR] at hd

end DissectionsSMod16

/-! ### Part 4: Dissections Modulo $8$ and $4$ (`\eqref{34}`--`\eqref{36}`) -/

section DissectionsSMod84

/-- Congruence `\eqref{34}`:
$\sum_{n=0}^{\infty} s(6n+5) q^n \equiv 4 \frac{\ell_4^2 \ell_6^2 \ell_8^2}{\ell_2^2 \ell_{12}} +
4 q \frac{\ell_8^2 \ell_{12}^3}{\ell_4^2} \pmod{8}$. -/
theorem dissect_six_five_sSeries_congr_eight :
    SeriesCongMod 8 (dissect 6 5 sSeries)
      (4 • (ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
          ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) +
        4 • (X * (ell 8 (NeZero.ne 8) ℤ ^ 2 * ell 12 (NeZero.ne 12) ℤ ^ 3 *
          Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)))) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have h65 : dissect 6 5 sSeries =
      4 • (ell 2 (NeZero.ne 2) ℤ ^ 3 * ell 3 (NeZero.ne 3) ℤ ^ 3 *
        ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 7) *
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) := by
    rw [show dissect 6 5 sSeries = dissect 3 2 (dissect 2 1 sSeries) by
        rw [dissect_comp],
      dissect_three_two_of_eq dissect_two_one_sSeries_three_dissect_expand]
  rw [h65]
  have h21 : SeriesCongMod 2
      (ell 2 (NeZero.ne 2) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 6)) 1 := by
    simpa using ell_two_mul_inv_pow_congr_two 1 one_ne_zero 3
  have hi17 : Ring.inverse (ell 1 one_ne_zero ℤ ^ 6) * Ring.inverse (ell 1 one_ne_zero ℤ) =
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 7) := unit_inv_mul_inv_one hu1 6
  have hfac : ell 2 (NeZero.ne 2) ℤ ^ 3 * ell 3 (NeZero.ne 3) ℤ ^ 3 *
      ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 7) *
      Ring.inverse (ell 4 (NeZero.ne 4) ℤ) =
      (ell 2 (NeZero.ne 2) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 6)) *
        (ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
          (ell 3 (NeZero.ne 3) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ))) := by
    rw [← hi17]; ring
  rw [hfac]
  have hmod2 := h21.mul (SeriesCongMod.refl 2 (ell 8 (NeZero.ne 8) ℤ ^ 2 *
    Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
    (ell 3 (NeZero.ne 3) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ))))
  rw [one_mul] at hmod2
  have h8 := (hmod2.nsmul_left 4).of_dvd_mod (by decide : (8 : ℤ) ∣ 4 * 2)
  have hL : ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
      (ell 4 (NeZero.ne 4) ℤ ^ 3 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) =
      ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
        ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ) := by
    have h4 : ell 4 (NeZero.ne 4) ℤ ^ 3 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) =
        ell 4 (NeZero.ne 4) ℤ ^ 2 := by
      simpa only [Nat.reduceSubDiff] using unit_pow_mul_inv_one hu4 (by decide : 1 ≤ 3)
    calc ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
          (ell 4 (NeZero.ne 4) ℤ ^ 3 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
            Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ))
        = (ell 4 (NeZero.ne 4) ℤ ^ 3 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) *
            ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
            Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
            Ring.inverse (ell 12 (NeZero.ne 12) ℤ) := by ring
      _ = _ := by rw [h4]
  have hR : ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
      (X * (ell 12 (NeZero.ne 12) ℤ ^ 3 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ))) =
      X * (ell 8 (NeZero.ne 8) ℤ ^ 2 * ell 12 (NeZero.ne 12) ℤ ^ 3 *
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)) := by
    have h4 : Ring.inverse (ell 4 (NeZero.ne 4) ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) =
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) := by
      simpa only [sq] using (ringInverse_pow_unit hu4 2).symm
    calc ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
          (X * (ell 12 (NeZero.ne 12) ℤ ^ 3 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)))
        = X * (ell 8 (NeZero.ne 8) ℤ ^ 2 * ell 12 (NeZero.ne 12) ℤ ^ 3 *
            (Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
              Ring.inverse (ell 4 (NeZero.ne 4) ℤ))) := by ring
      _ = _ := by rw [h4]
  have hRHS : 4 • (ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
        (ell 3 (NeZero.ne 3) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ))) =
      4 • (ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
          ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) +
        4 • (X * (ell 8 (NeZero.ne 8) ℤ ^ 2 * ell 12 (NeZero.ne 12) ℤ ^ 3 *
          Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2))) := by
    rw [ell_three_cube_mul_inv_ell_one_eq_dissect, mul_add, hL, hR, smul_add]
  rwa [hRHS] at h8

private lemma dissect_six_five_expand_two :
    4 • (ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
        ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) +
      4 • (X * (ell 8 (NeZero.ne 8) ℤ ^ 2 * ell 12 (NeZero.ne 12) ℤ ^ 3 *
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2))) =
      expand 2 (NeZero.ne 2) (4 • (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ ^ 2 *
          ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ))) +
        X * expand 2 (NeZero.ne 2) (4 • (ell 4 (NeZero.ne 4) ℤ ^ 2 *
          ell 6 (NeZero.ne 6) ℤ ^ 3 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2))) := by
  rw [map_nsmul, map_mul, map_mul, map_mul, map_mul,
    expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 2,
    expand_ell_pow (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl 2,
    expand_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 2,
    expand_inv_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 2,
    expand_ringInverse_unit (NeZero.ne 2) (isUnit_ell 6 (NeZero.ne 6) ℤ),
    expand_ell_to (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl ℤ,
    map_nsmul, map_mul, map_mul,
    expand_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 2,
    expand_ell_pow (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl 3,
    expand_inv_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 2,
    mul_smul_comm]

/-- Congruence `\eqref{35}`:
$\sum_{n=0}^{\infty} s(12n+5) q^n \equiv 4 \ell_2 \ell_8 \pmod{8}$. -/
theorem dissect_twelve_five_sSeries_congr_eight :
    SeriesCongMod 8 (dissect 12 5 sSeries)
      (4 • (ell 2 (NeZero.ne 2) ℤ * ell 8 (NeZero.ne 8) ℤ)) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have h12_5 : dissect 12 5 sSeries = dissect 2 0 (dissect 6 5 sSeries) := by
    rw [dissect_comp]
  have hd := dissect_six_five_sSeries_congr_eight.dissect 2 0
  rw [← h12_5, dissect_two_zero_of_eq dissect_six_five_expand_two] at hd
  refine hd.trans ?_
  have h21 : SeriesCongMod 2
      (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) 1 := by
    simpa using ell_two_mul_inv_pow_congr_two 1 one_ne_zero 1
  have h36 : SeriesCongMod 2
      (ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) 1 := by
    have hinv : SeriesCongMod 2 (Ring.inverse (ell 6 (NeZero.ne 6) ℤ))
        (Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2)) := by
      simpa using ell_inv_pow_congr_two 3 (NeZero.ne 3) 1
    have hm := (SeriesCongMod.refl 2 (ell 3 (NeZero.ne 3) ℤ ^ 2)).mul hinv
    rwa [Ring.mul_inverse_cancel _ (hu3.pow 2)] at hm
  have h48 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ ^ 2) (ell 8 (NeZero.ne 8) ℤ) := by
    simpa using (ell_two_mul_pow_congr_two 4 (NeZero.ne 4) 1).symm
  have hfac : ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ ^ 2 *
      ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
      Ring.inverse (ell 6 (NeZero.ne 6) ℤ) =
      ell 2 (NeZero.ne 2) ℤ *
        (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) *
        (ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) *
        ell 4 (NeZero.ne 4) ℤ ^ 2 := by ring
  rw [hfac]
  have hmul := (((SeriesCongMod.refl 2 (ell 2 (NeZero.ne 2) ℤ)).mul h21).mul h36).mul h48
  rw [mul_one, mul_one] at hmul
  exact (hmul.nsmul_left 4).of_dvd_mod (by decide : (8 : ℤ) ∣ 4 * 2)

/-- Congruence `\eqref{s1}`:
$\sum_{n=0}^{\infty} s(12n+11) q^n \equiv 4 \frac{\ell_4^2 \ell_6^3}{\ell_2^2} \pmod{8}$. -/
theorem dissect_twelve_eleven_sSeries_congr_eight :
    SeriesCongMod 8 (dissect 12 11 sSeries)
      (4 • (ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 3 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2))) := by
  have h12_11 : dissect 12 11 sSeries = dissect 2 1 (dissect 6 5 sSeries) := by
    rw [dissect_comp]
  have hd := dissect_six_five_sSeries_congr_eight.dissect 2 1
  rwa [← h12_11, dissect_two_one_of_eq dissect_six_five_expand_two] at hd

/-- Modulo-$8$ $6$-dissection of $S(q)$ at residue $3$:
$\sum_{n=0}^{\infty} s(6n+3) q^n \equiv 2 \psi(q^4) \varphi(-q^3) \pmod{8}$. -/
theorem dissect_six_three_sSeries_congr_eight :
    SeriesCongMod 8 (dissect 6 3 sSeries)
      (2 • (expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) *
        expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)))) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have h63 : dissect 6 3 sSeries =
      2 • (ell 2 (NeZero.ne 2) ℤ ^ 4 * ell 3 (NeZero.ne 3) ℤ ^ 6 *
        ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 8) *
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 3)) := by
    rw [show dissect 6 3 sSeries = dissect 3 1 (dissect 2 1 sSeries) by
        rw [dissect_comp],
      dissect_three_one_of_eq dissect_two_one_sSeries_three_dissect_expand]
  rw [h63]
  have h21 : SeriesCongMod 4
      (ell 2 (NeZero.ne 2) ℤ ^ 4 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 8)) 1 := by
    have h4 : SeriesCongMod 4 (ell 2 (NeZero.ne 2) ℤ ^ 4) (ell 1 one_ne_zero ℤ ^ 8) := by
      simpa using ell_two_mul_pow_congr_four 1 one_ne_zero 2
    have hm := h4.mul (SeriesCongMod.refl 4 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 8)))
    rwa [Ring.mul_inverse_cancel _ (hu1.pow 8)] at hm
  have h36 : SeriesCongMod 4
      (ell 3 (NeZero.ne 3) ℤ ^ 4 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2)) 1 := by
    have hinv : SeriesCongMod 4 (Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2))
        (Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 4)) := by
      simpa using ell_inv_pow_congr_four 3 (NeZero.ne 3) 1
    have hm := (SeriesCongMod.refl 4 (ell 3 (NeZero.ne 3) ℤ ^ 4)).mul hinv
    rwa [Ring.mul_inverse_cancel _ (hu3.pow 4)] at hm
  have hrhs : expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) *
      expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ)) =
      ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
        (ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) := by
    rw [ramanujanPsi_eq_ell_quot, rescale_neg_one_ramanujanPhi_eq_ell_quot,
      map_mul, map_mul,
      expand_ell_pow (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl 2,
      expand_ringInverse_unit (NeZero.ne 4) hu1,
      expand_ell_to (NeZero.ne 4) one_ne_zero (NeZero.ne 4) rfl ℤ,
      expand_ell_pow (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl 2,
      expand_ringInverse_unit (NeZero.ne 3) (isUnit_ell 2 (NeZero.ne 2) ℤ),
      expand_ell_to (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl ℤ]
  have hfac : ell 2 (NeZero.ne 2) ℤ ^ 4 * ell 3 (NeZero.ne 3) ℤ ^ 6 *
      ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 8) *
      Ring.inverse (ell 4 (NeZero.ne 4) ℤ) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 3) =
      (ell 2 (NeZero.ne 2) ℤ ^ 4 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 8)) *
        (ell 3 (NeZero.ne 3) ℤ ^ 4 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2)) *
        (ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
          (ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ))) := by
    have h6 : Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) =
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 3) := unit_inv_mul_inv_one hu6 2
    rw [← h6]; ring
  rw [hfac, hrhs]
  have hmul := (h21.mul h36).mul (SeriesCongMod.refl 4
    (ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
      (ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ))))
  rw [one_mul, one_mul] at hmul
  exact (hmul.nsmul_left 2).of_dvd_mod (by decide : (8 : ℤ) ∣ 2 * 4)

/-- Congruence `\eqref{36}`:
$\sum_{n=0}^{\infty} s(6n+3) q^n \equiv 2 \psi(q^4) \pmod{4}$. -/
theorem dissect_six_three_sSeries_congr_four :
    SeriesCongMod 4 (dissect 6 3 sSeries)
      (2 • expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hphi2 : SeriesCongMod 2 (rescale (-1) (ramanujanPhi ℤ)) 1 := by
    rw [rescale_neg_one_ramanujanPhi_eq_ell_quot]
    have h12 : SeriesCongMod 2 (ell 1 one_ne_zero ℤ ^ 2) (ell 2 (NeZero.ne 2) ℤ) := by
      simpa using (ell_two_mul_pow_congr_two 1 one_ne_zero 1).symm
    have hm := h12.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 2 (NeZero.ne 2) ℤ)))
    rwa [Ring.mul_inverse_cancel _ hu2] at hm
  have hexp3 : SeriesCongMod 2 (expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ))) 1 := by
    simpa only [map_one] using hphi2.expand 3 (NeZero.ne 3)
  have hmul2 := (SeriesCongMod.refl 2 (expand 4 (NeZero.ne 4) (ramanujanPsi ℤ))).mul hexp3
  rw [mul_one] at hmul2
  have h4 := (hmul2.nsmul_left 2).of_dvd_mod (by decide : (4 : ℤ) ∣ 2 * 2)
  exact (dissect_six_three_sSeries_congr_eight.of_dvd_mod (by decide : (4 : ℤ) ∣ 8)).trans h4

end DissectionsSMod84

end Papers.arxiv_2507_10020
