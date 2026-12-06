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

public import Papers.arxiv_2507_10020.LemmaTwoThree
public import Papers.arxiv_2507_10020.LemmaTwoThreeC18

/-!
# Three-Dissections for $H(q)$ and $T(q)$ (`arXiv:2507.10020`)

Exact and modular $3$-dissections of the generating series $H(q)$ and $T(q)$ for Sabi Biswas and
Nipen Saikia, *Some New Congruences and Partition-Theoretic Interpretations for the Coefficients of
Some Rogers-Ramanujan Type Identities* (`arXiv:2507.10020`), Section 4, proved under standard Lean
axioms:

* Three-dissection projection lemmas (`dissect_three_zero_of_eq`, `dissect_three_one_of_eq`,
  `dissect_three_two_of_eq`) and modular $\ell_m$-reduction helpers.
* $3$-dissection congruences `\eqref{a41}` (`dissect_three_one_dissect_two_one_hSeries`) and
  `\eqref{a42}` (`dissect_three_two_dissect_two_one_hSeries`) for $H(q)$.
* Exact $3$-dissection (repaired `\eqref{11}`, `tSeries_eq_three_dissect`) and modular
  reductions `dissect_three_zero_tSeries_congr_two`, `dissect_three_one_tSeries_congr_four`, and
  `dissect_three_two_tSeries_congr_eight` for $T(q)$.

## Source correspondence

Section 4 (`\eqref{a41}`, `\eqref{a42}`, `\eqref{11}`) of
`Rogers-Ramanujan-identities.tex` (`arXiv:2507.10020`).

## Formalization notes

* Equation `\eqref{11}` in the source misprints $\ell_6^3$ instead of $\ell_{18}^3$ in the
  denominator of its first term; `tSeries_eq_three_dissect` proves the repaired identity with
  $\ell_{18}^3$, and `Errata.lean` refutes the literal printed form at $q^6$.
-/

@[expose] public section

open PowerSeries QAnalogue
open scoped Finset PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_10020

attribute [local irreducible] ell

/-! ### Part 1: Three-Dissection Projections and Modular $\ell_m$-Reduction Helpers -/

section DissectHelpers

lemma dissect_three_zero_of_eq {f g₀ g₁ g₂ : ℤ⟦X⟧}
    (heq : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) :
    dissect 3 0 f = g₀ := by
  rw [heq, dissect_add, dissect_add, dissect_expand_zero]
  have h1 : dissect 3 0 (X * expand 3 (NeZero.ne 3) g₁) = 0 := by
    ext n; rw [coeff_dissect, map_zero, ← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul']
    split_ifs with hle
    · exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) g₁ fun ⟨k, hk⟩ ↦ by omega
    · rfl
  have h2 : dissect 3 0 (X ^ 2 * expand 3 (NeZero.ne 3) g₂) = 0 := by
    ext n; rw [coeff_dissect, map_zero, coeff_X_pow_mul']
    split_ifs with hle
    · exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) g₂ fun ⟨k, hk⟩ ↦ by omega
    · rfl
  rw [h1, h2, add_zero, add_zero]

lemma dissect_three_one_of_eq {f g₀ g₁ g₂ : ℤ⟦X⟧}
    (heq : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) :
    dissect 3 1 f = g₁ := by
  rw [heq, dissect_add, dissect_add,
    dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide), zero_add]
  have h1 : dissect 3 1 (X * expand 3 (NeZero.ne 3) g₁) = g₁ := by
    have h := dissect_X_pow_mul 3 1 (expand 3 (NeZero.ne 3) g₁)
    rwa [pow_one, dissect_expand_zero] at h
  have h2 : dissect 3 1 (X ^ 2 * expand 3 (NeZero.ne 3) g₂) = 0 := by
    ext n; rw [coeff_dissect, map_zero, coeff_X_pow_mul']
    split_ifs with hle
    · exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) g₂ fun ⟨k, hk⟩ ↦ by omega
    · rfl
  rw [h1, h2, add_zero]

lemma dissect_three_two_of_eq {f g₀ g₁ g₂ : ℤ⟦X⟧}
    (heq : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) :
    dissect 3 2 f = g₂ := by
  rw [heq, dissect_add, dissect_add,
    dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide), zero_add]
  have h1 : dissect 3 2 (X * expand 3 (NeZero.ne 3) g₁) = 0 := by
    ext n; rw [coeff_dissect, map_zero, ← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul']
    split_ifs with hle
    · exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) g₁ fun ⟨k, hk⟩ ↦ by omega
    · rfl
  have h2 : dissect 3 2 (X ^ 2 * expand 3 (NeZero.ne 3) g₂) = g₂ := by
    rw [dissect_X_pow_mul, dissect_expand_zero]
  rw [h1, h2, zero_add]

lemma ell_inv_pow_congr_two (k : ℕ) (hk : k ≠ 0) (m : ℕ) :
    SeriesCongMod 2 (Ring.inverse (ell (2 * k) (mul_ne_zero (NeZero.ne 2) hk) ℤ ^ m))
      (Ring.inverse (ell k hk ℤ ^ (2 * m))) :=
  SeriesCongMod.ringInverse ((isUnit_ell _ _ ℤ).pow m) ((isUnit_ell _ _ ℤ).pow (2 * m))
    (ell_two_mul_pow_congr_two k hk m)

lemma ell_inv_pow_congr_four (k : ℕ) (hk : k ≠ 0) (m : ℕ) :
    SeriesCongMod 4 (Ring.inverse (ell (2 * k) (mul_ne_zero (NeZero.ne 2) hk) ℤ ^ (2 * m)))
      (Ring.inverse (ell k hk ℤ ^ (4 * m))) :=
  SeriesCongMod.ringInverse ((isUnit_ell _ _ ℤ).pow (2 * m)) ((isUnit_ell _ _ ℤ).pow (4 * m))
    (ell_two_mul_pow_congr_four k hk m)

lemma ell_two_mul_inv_pow_congr_two (k : ℕ) (hk : k ≠ 0) (m : ℕ) :
    SeriesCongMod 2
      (ell (2 * k) (mul_ne_zero (NeZero.ne 2) hk) ℤ ^ m *
        Ring.inverse (ell k hk ℤ ^ (2 * m))) 1 := by
  have hu := (isUnit_ell k hk ℤ).pow (2 * m)
  have h := (ell_two_mul_pow_congr_two k hk m).mul
    (SeriesCongMod.refl 2 (Ring.inverse (ell k hk ℤ ^ (2 * m))))
  rwa [Ring.mul_inverse_cancel _ hu] at h

lemma ell_four_mul_inv_one_pow_four_congr_two :
    SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)) 1 := by
  have h1 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ) (ell 2 (NeZero.ne 2) ℤ ^ 2) := by
    simpa using ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 1
  have h2 : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 2) (ell 1 one_ne_zero ℤ ^ 4) := by
    simpa using ell_two_mul_pow_congr_two 1 one_ne_zero 2
  have hu1 := (isUnit_ell 1 one_ne_zero ℤ).pow 4
  have h := (h1.trans h2).mul (SeriesCongMod.refl 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)))
  rwa [Ring.mul_inverse_cancel _ hu1] at h

lemma ramanujanPsi_congr_two_ell_one_cube :
    SeriesCongMod 2 (ramanujanPsi ℤ) (ell 1 one_ne_zero ℤ ^ 3) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  rw [ramanujanPsi_eq_ell_quot]
  have h1 : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 2) (ell 1 one_ne_zero ℤ ^ 4) := by
    simpa using ell_two_mul_pow_congr_two 1 one_ne_zero 2
  have h := h1.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 1 one_ne_zero ℤ)))
  have hpow : ell 1 one_ne_zero ℤ ^ 4 * Ring.inverse (ell 1 one_ne_zero ℤ) =
      ell 1 one_ne_zero ℤ ^ 3 := by
    simpa only [Nat.reduceSubDiff] using unit_pow_mul_inv_one hu1 (by decide : 1 ≤ 4)
  rwa [hpow] at h

lemma ramanujanPsi_expand_congr_two (k : ℕ) (hk : k ≠ 0) :
    SeriesCongMod 2 (expand k hk (ramanujanPsi ℤ)) (ell k hk ℤ ^ 3) := by
  have h := ramanujanPsi_congr_two_ell_one_cube.expand k hk
  rwa [expand_ell_pow hk one_ne_zero hk (mul_one k) 3] at h

end DissectHelpers

/-! ### Part 2: Three-Dissections `\eqref{a41}` and `\eqref{a42}` for $H(q)$ -/

section DissectionsH

private lemma dissect_two_one_hSeries_congr_four :
    SeriesCongMod 4 (dissect 2 1 hSeries) (2 • (ell 2 (NeZero.ne 2) ℤ ^ 9)) := by
  rw [dissect_two_one_hSeries]
  have h4 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)) 1 :=
    ell_four_mul_inv_one_pow_four_congr_two
  have h8 : SeriesCongMod 2 (ell 8 (NeZero.ne 8) ℤ ^ 2) (ell 2 (NeZero.ne 2) ℤ ^ 8) := by
    have ha : SeriesCongMod 2 (ell 8 (NeZero.ne 8) ℤ ^ 2) (ell 4 (NeZero.ne 4) ℤ ^ 4) := by
      simpa using ell_two_mul_pow_congr_two 4 (NeZero.ne 4) 2
    have hb : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ ^ 4) (ell 2 (NeZero.ne 2) ℤ ^ 8) := by
      simpa using ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 4
    exact ha.trans hb
  have heq : ell 2 (NeZero.ne 2) ℤ * ell 4 (NeZero.ne 4) ℤ *
      ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) =
      ell 2 (NeZero.ne 2) ℤ *
        (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)) *
        ell 8 (NeZero.ne 8) ℤ ^ 2 := by ring
  rw [heq]
  have hmul := ((SeriesCongMod.refl 2 (ell 2 (NeZero.ne 2) ℤ)).mul h4).mul h8
  rw [mul_one, ← pow_succ'] at hmul
  exact (hmul.nsmul_left 2).of_dvd_mod (by decide : (4 : ℤ) ∣ 2 * 2)

private lemma ell_one_pow_nine_congr_two :
    SeriesCongMod 2 (ell 1 one_ne_zero ℤ ^ 9)
      (expand 3 (NeZero.ne 3) ((ell 2 (NeZero.ne 2) ℤ * ell 3 (NeZero.ne 3) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) ^ 3) +
        X * expand 3 (NeZero.ne 3) (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ ^ 3 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) +
        X ^ 2 * expand 3 (NeZero.ne 3) (ell 2 (NeZero.ne 2) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 3 *
          Ring.inverse (ell 1 one_ne_zero ℤ)) +
        X ^ 3 * expand 3 (NeZero.ne 3) (ell 6 (NeZero.ne 6) ℤ ^ 6 *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 3))) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hu9 := isUnit_ell 9 (NeZero.ne 9) ℤ
  have hu18 := isUnit_ell 18 (NeZero.ne 18) ℤ
  have h12 : SeriesCongMod 2 (ell 1 one_ne_zero ℤ ^ 12) (ell 2 (NeZero.ne 2) ℤ ^ 6) := by
    simpa using (ell_two_mul_pow_congr_two 1 one_ne_zero 6).symm
  have h9 : ell 1 one_ne_zero ℤ ^ 9 =
      ell 1 one_ne_zero ℤ ^ 12 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 3) := by
    symm; exact unit_pow_mul_inv_le hu1 (by decide : 3 ≤ 12)
  have hstep1 : SeriesCongMod 2 (ell 1 one_ne_zero ℤ ^ 9)
      ((ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ)) ^ 3) := by
    rw [h9]
    have hm := h12.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 3)))
    have hpow : ell 2 (NeZero.ne 2) ℤ ^ 6 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 3) =
        (ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ)) ^ 3 := by
      rw [mul_pow, ← pow_mul, ringInverse_pow_unit hu1 3]
    rwa [hpow] at hm
  set A0 : ℤ⟦X⟧ := ell 6 (NeZero.ne 6) ℤ * ell 9 (NeZero.ne 9) ℤ ^ 2 *
    Ring.inverse (ell 3 (NeZero.ne 3) ℤ) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)
  set A1 : ℤ⟦X⟧ := ell 18 (NeZero.ne 18) ℤ ^ 2 * Ring.inverse (ell 9 (NeZero.ne 9) ℤ)
  have hcube : (A0 + X * A1) ^ 3 =
      A0 ^ 3 + X ^ 3 * A1 ^ 3 + 3 • (X * (A0 ^ 2 * A1) + X ^ 2 * (A0 * A1 ^ 2)) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hmod2 : SeriesCongMod 2 ((A0 + X * A1) ^ 3)
      (A0 ^ 3 + X * (A0 ^ 2 * A1) + X ^ 2 * (A0 * A1 ^ 2) + X ^ 3 * A1 ^ 3) := by
    rw [hcube]
    intro n; rw [Int.modEq_iff_dvd]
    rw [← map_sub]
    set S := X * (A0 ^ 2 * A1) + X ^ 2 * (A0 * A1 ^ 2)
    have heq : (A0 ^ 3 + X * (A0 ^ 2 * A1) + X ^ 2 * (A0 * A1 ^ 2) + X ^ 3 * A1 ^ 3) -
        (A0 ^ 3 + X ^ 3 * A1 ^ 3 + 3 • S) = -(2 • S) := by
      dsimp only [S]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    rw [heq, map_neg, map_nsmul, nsmul_eq_mul]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (by decide : (2 : ℤ) ∣ 2) _)
  have hA0_exp : A0 = expand 3 (NeZero.ne 3)
      (ell 2 (NeZero.ne 2) ℤ * ell 3 (NeZero.ne 3) ℤ ^ 2 *
        Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) := by
    dsimp only [A0]; rw [map_mul, map_mul, map_mul,
      expand_ell_to (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl ℤ,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl 2,
      expand_ringInverse_unit (NeZero.ne 3) hu1,
      expand_ell_to (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl ℤ,
      expand_ringInverse_unit (NeZero.ne 3) hu6,
      expand_ell_to (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl ℤ]
  have hA02A1 : A0 ^ 2 * A1 = expand 3 (NeZero.ne 3)
      (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ ^ 3 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) := by
    have hsimp : A0 ^ 2 * A1 = ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 9 (NeZero.ne 9) ℤ ^ 3 *
        Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2) := by
      dsimp only [A0, A1]
      have h9s : ell 9 (NeZero.ne 9) ℤ ^ 4 * Ring.inverse (ell 9 (NeZero.ne 9) ℤ) =
          ell 9 (NeZero.ne 9) ℤ ^ 3 := by
        simpa only [Nat.reduceSubDiff] using unit_pow_mul_inv_one hu9 (by decide : 1 ≤ 4)
      have h18s : Ring.inverse (ell 18 (NeZero.ne 18) ℤ) ^ 2 * ell 18 (NeZero.ne 18) ℤ ^ 2 = 1 := by
        rw [← ringInverse_pow_unit hu18 2, Ring.inverse_mul_cancel _ (hu18.pow 2)]
      calc (ell 6 (NeZero.ne 6) ℤ * ell 9 (NeZero.ne 9) ℤ ^ 2 *
              Ring.inverse (ell 3 (NeZero.ne 3) ℤ) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)) ^ 2 *
            (ell 18 (NeZero.ne 18) ℤ ^ 2 * Ring.inverse (ell 9 (NeZero.ne 9) ℤ))
          = ell 6 (NeZero.ne 6) ℤ ^ 2 *
              (ell 9 (NeZero.ne 9) ℤ ^ 4 * Ring.inverse (ell 9 (NeZero.ne 9) ℤ)) *
              (Ring.inverse (ell 3 (NeZero.ne 3) ℤ) ^ 2) *
              (Ring.inverse (ell 18 (NeZero.ne 18) ℤ) ^ 2 * ell 18 (NeZero.ne 18) ℤ ^ 2) := by
            ring
        _ = _ := by rw [h9s, h18s, mul_one, ← ringInverse_pow_unit hu3 2]
    rw [hsimp, map_mul, map_mul,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl 2,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl 3,
      expand_inv_ell_pow (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl 2]
  have hA0A12 : A0 * A1 ^ 2 = expand 3 (NeZero.ne 3)
      (ell 2 (NeZero.ne 2) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 3 *
        Ring.inverse (ell 1 one_ne_zero ℤ)) := by
    have hsimp : A0 * A1 ^ 2 = ell 6 (NeZero.ne 6) ℤ * ell 18 (NeZero.ne 18) ℤ ^ 3 *
        Ring.inverse (ell 3 (NeZero.ne 3) ℤ) := by
      dsimp only [A0, A1]
      have h9s : ell 9 (NeZero.ne 9) ℤ ^ 2 * Ring.inverse (ell 9 (NeZero.ne 9) ℤ) ^ 2 = 1 := by
        rw [← ringInverse_pow_unit hu9 2, Ring.mul_inverse_cancel _ (hu9.pow 2)]
      have h18s : Ring.inverse (ell 18 (NeZero.ne 18) ℤ) * ell 18 (NeZero.ne 18) ℤ ^ 4 =
          ell 18 (NeZero.ne 18) ℤ ^ 3 := by
        rw [mul_comm]; simpa only [Nat.reduceSubDiff] using
          unit_pow_mul_inv_one hu18 (by decide : 1 ≤ 4)
      calc (ell 6 (NeZero.ne 6) ℤ * ell 9 (NeZero.ne 9) ℤ ^ 2 *
              Ring.inverse (ell 3 (NeZero.ne 3) ℤ) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)) *
            (ell 18 (NeZero.ne 18) ℤ ^ 2 * Ring.inverse (ell 9 (NeZero.ne 9) ℤ)) ^ 2
          = ell 6 (NeZero.ne 6) ℤ *
              (Ring.inverse (ell 18 (NeZero.ne 18) ℤ) * ell 18 (NeZero.ne 18) ℤ ^ 4) *
              Ring.inverse (ell 3 (NeZero.ne 3) ℤ) *
              (ell 9 (NeZero.ne 9) ℤ ^ 2 * Ring.inverse (ell 9 (NeZero.ne 9) ℤ) ^ 2) := by ring
        _ = _ := by rw [h9s, h18s, mul_one]
    rw [hsimp, map_mul, map_mul,
      expand_ell_to (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl ℤ,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl 3,
      expand_ringInverse_unit (NeZero.ne 3) hu1,
      expand_ell_to (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl ℤ]
  have hA13 : A1 ^ 3 = expand 3 (NeZero.ne 3)
      (ell 6 (NeZero.ne 6) ℤ ^ 6 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 3)) := by
    have hsimp : A1 ^ 3 = ell 18 (NeZero.ne 18) ℤ ^ 6 *
        Ring.inverse (ell 9 (NeZero.ne 9) ℤ ^ 3) := by
      dsimp only [A1]; rw [mul_pow, ← pow_mul, ringInverse_pow_unit hu9 3]
    rw [hsimp, map_mul,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl 6,
      expand_inv_ell_pow (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl 3]
  have hmod2' : SeriesCongMod 2
      ((ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ)) ^ 3)
      (A0 ^ 3 + X * (A0 ^ 2 * A1) + X ^ 2 * (A0 * A1 ^ 2) + X ^ 3 * A1 ^ 3) := by
    rw [ell_two_sq_mul_inv_ell_one_eq_dissect]; exact hmod2
  have hres := hstep1.trans hmod2'
  rwa [hA02A1, hA0A12, hA13, hA0_exp, ← map_pow] at hres

private lemma ell_two_pow_nine_three_dissect :
    SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 9)
      (expand 3 (NeZero.ne 3)
        (expand 2 (NeZero.ne 2) ((ell 2 (NeZero.ne 2) ℤ * ell 3 (NeZero.ne 3) ℤ ^ 2 *
            Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) ^ 3) +
          X ^ 2 * expand 2 (NeZero.ne 2) (ell 6 (NeZero.ne 6) ℤ ^ 6 *
            Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 3))) +
      X * expand 3 (NeZero.ne 3)
        (X * expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 3 *
          Ring.inverse (ell 1 one_ne_zero ℤ))) +
      X ^ 2 * expand 3 (NeZero.ne 3)
        (expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ ^ 3 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)))) := by
  have h9 : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 9)
      (expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ ^ 9)) := by
    rw [expand_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 9]
  have h2 := h9.trans (ell_one_pow_nine_congr_two.expand 2 (NeZero.ne 2))
  have hX : expand 2 (NeZero.ne 2) (X : ℤ⟦X⟧) = X ^ 2 := expand_X (p := 2) (NeZero.ne 2)
  have hcomm : ∀ G : ℤ⟦X⟧, expand 2 (NeZero.ne 2) (expand 3 (NeZero.ne 3) G) =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) G) := fun G ↦ by
    ext n; by_cases h6 : 6 ∣ n
    · obtain ⟨k, rfl⟩ := h6
      have hk2 : 6 * k = 2 * (3 * k) := by omega
      have hk3 : 6 * k = 3 * (2 * k) := by omega
      calc (expand 2 (NeZero.ne 2) (expand 3 (NeZero.ne 3) G)).coeff (6 * k)
          = (expand 2 (NeZero.ne 2) (expand 3 (NeZero.ne 3) G)).coeff (2 * (3 * k)) := by
            rw [hk2]
        _ = (expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) G)).coeff (3 * (2 * k)) := by
            rw [coeff_expand_mul, coeff_expand_mul, coeff_expand_mul, coeff_expand_mul]
        _ = _ := by rw [← hk3]
    · have hl : (expand 2 (NeZero.ne 2) (expand 3 (NeZero.ne 3) G)).coeff n = 0 := by
        by_cases h2' : 2 ∣ n
        · obtain ⟨r, rfl⟩ := h2'; rw [coeff_expand_mul]
          exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) G fun ⟨k, hk⟩ ↦ h6 ⟨k, by omega⟩
        · exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2'
      have hr : (expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) G)).coeff n = 0 := by
        by_cases h3' : 3 ∣ n
        · obtain ⟨r, rfl⟩ := h3'; rw [coeff_expand_mul]
          exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) G fun ⟨k, hk⟩ ↦ h6 ⟨k, by omega⟩
        · exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ h3'
      rw [hl, hr]
  refine h2.trans fun n ↦ ?_
  congr 2
  simp only [map_add, map_mul, map_pow, hX, hcomm,
    show expand 3 (NeZero.ne 3) (X : ℤ⟦X⟧) = X ^ 3 by exact expand_X (p := 3) (NeZero.ne 3)]
  ring

/-- Congruence `\eqref{a41}`:
$\sum_{n=0}^{\infty} h(6n+3) q^n \equiv 2 q \frac{\ell_4 \ell_6^2 \ell_{24}^2}{\ell_2 \ell_{12}^2}
\pmod{4}$. -/
theorem dissect_three_one_dissect_two_one_hSeries :
    SeriesCongMod 4
      (dissect 3 1 (dissect 2 1 hSeries))
      (2 • (X * (ell 4 (NeZero.ne 4) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 2 *
        ell 24 (NeZero.ne 24) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)))) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu12 := isUnit_ell 12 (NeZero.ne 12) ℤ
  have hd31_raw : SeriesCongMod 4
      (dissect 3 1 (dissect 2 1 hSeries))
      (2 • (X * expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 3 *
        Ring.inverse (ell 1 one_ne_zero ℤ)))) := by
    refine (dissect_two_one_hSeries_congr_four.dissect 3 1).trans ?_
    rw [dissect_nsmul]
    have h := (ell_two_pow_nine_three_dissect.dissect 3 1).nsmul_left 2
    rw [dissect_three_one_of_eq rfl] at h
    exact h.of_dvd_mod (by decide : (4 : ℤ) ∣ 2 * 2)
  have hsimp : X * expand 2 (NeZero.ne 2)
      (ell 2 (NeZero.ne 2) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ)) =
      X * (ell 4 (NeZero.ne 4) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 3 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) := by
    rw [map_mul, map_mul,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl 3,
      expand_ringInverse_unit (NeZero.ne 2) hu1,
      expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ]
  rw [hsimp] at hd31_raw
  refine hd31_raw.trans ?_
  have h12 : SeriesCongMod 2 (ell 12 (NeZero.ne 12) ℤ ^ 5)
      (ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 24 (NeZero.ne 24) ℤ ^ 2) := by
    have ha : SeriesCongMod 2 (ell 12 (NeZero.ne 12) ℤ ^ 5)
        (ell 12 (NeZero.ne 12) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 4) := by
      rw [← pow_succ']
    have hb : SeriesCongMod 2 (ell 12 (NeZero.ne 12) ℤ) (ell 6 (NeZero.ne 6) ℤ ^ 2) := by
      simpa using ell_two_mul_pow_congr_two 6 (NeZero.ne 6) 1
    have hc : SeriesCongMod 2 (ell 12 (NeZero.ne 12) ℤ ^ 4) (ell 24 (NeZero.ne 24) ℤ ^ 2) := by
      simpa using (ell_two_mul_pow_congr_two 12 (NeZero.ne 12) 2).symm
    exact ha.trans (hb.mul hc)
  have hprod2 : SeriesCongMod 2
      (X * (ell 4 (NeZero.ne 4) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 3 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ)))
      (X * (ell 4 (NeZero.ne 4) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 2 *
        ell 24 (NeZero.ne 24) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2))) := by
    have hmul := (SeriesCongMod.refl 2 (X * ell 4 (NeZero.ne 4) ℤ *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2))).mul h12
    have hL : X * ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2) * ell 12 (NeZero.ne 12) ℤ ^ 5 =
        X * (ell 4 (NeZero.ne 4) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 3 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) := by
      have hs : Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2) * ell 12 (NeZero.ne 12) ℤ ^ 5 =
          ell 12 (NeZero.ne 12) ℤ ^ 3 := by
        rw [mul_comm]; simpa only [Nat.reduceSubDiff] using
          unit_pow_mul_inv_le hu12 (by decide : 2 ≤ 5)
      calc X * ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
              Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2) * ell 12 (NeZero.ne 12) ℤ ^ 5
          = X * ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
              (Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2) * ell 12 (NeZero.ne 12) ℤ ^ 5) := by
            ring
        _ = _ := by rw [hs]; ring
    rw [hL] at hmul
    refine hmul.trans fun n ↦ ?_
    congr 2; ring
  exact (hprod2.nsmul_left 2).of_dvd_mod (by decide : (4 : ℤ) ∣ 2 * 2)

/-- Congruence `\eqref{a42}`:
$\sum_{n=0}^{\infty} h(6n+5) q^n \equiv 2 \frac{\ell_2^2 \ell_{12}^2}{\ell_6} \pmod{4}$. -/
theorem dissect_three_two_dissect_two_one_hSeries :
    SeriesCongMod 4
      (dissect 3 2 (dissect 2 1 hSeries))
      (2 • (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 12 (NeZero.ne 12) ℤ ^ 2 *
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ))) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hd32_raw : SeriesCongMod 4
      (dissect 3 2 (dissect 2 1 hSeries))
      (2 • expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ ^ 3 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2))) := by
    refine (dissect_two_one_hSeries_congr_four.dissect 3 2).trans ?_
    rw [dissect_nsmul]
    have h := (ell_two_pow_nine_three_dissect.dissect 3 2).nsmul_left 2
    rw [dissect_three_two_of_eq rfl] at h
    exact h.of_dvd_mod (by decide : (4 : ℤ) ∣ 2 * 2)
  have hsimp : expand 2 (NeZero.ne 2)
      (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ ^ 3 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) =
      ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 3 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) := by
    rw [map_mul, map_mul,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 2,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl 3,
      expand_inv_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 2]
  rw [hsimp] at hd32_raw
  refine hd32_raw.trans ?_
  have h4 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ ^ 2) (ell 2 (NeZero.ne 2) ℤ ^ 4) := by
    simpa using ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 2
  have h6 : SeriesCongMod 2 (ell 6 (NeZero.ne 6) ℤ ^ 4) (ell 12 (NeZero.ne 12) ℤ ^ 2) := by
    simpa using (ell_two_mul_pow_congr_two 6 (NeZero.ne 6) 2).symm
  have hprod2 : SeriesCongMod 2
      (ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 3 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2))
      (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 12 (NeZero.ne 12) ℤ ^ 2 *
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) := by
    have hmul := (h4.mul h6).mul
      (SeriesCongMod.refl 2 (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ)))
    have hL : ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
        (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) =
        ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 3 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) := by
      have hs : ell 6 (NeZero.ne 6) ℤ ^ 4 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) =
          ell 6 (NeZero.ne 6) ℤ ^ 3 := by
        simpa only [Nat.reduceSubDiff] using unit_pow_mul_inv_one hu6 (by decide : 1 ≤ 4)
      calc ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
              (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ))
          = ell 4 (NeZero.ne 4) ℤ ^ 2 *
              (ell 6 (NeZero.ne 6) ℤ ^ 4 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) *
              Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) := by ring
        _ = _ := by rw [hs]
    have hR : ell 2 (NeZero.ne 2) ℤ ^ 4 * ell 12 (NeZero.ne 12) ℤ ^ 2 *
        (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) =
        ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 12 (NeZero.ne 12) ℤ ^ 2 *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := by
      have hs : ell 2 (NeZero.ne 2) ℤ ^ 4 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) =
          ell 2 (NeZero.ne 2) ℤ ^ 2 := by
        simpa only [Nat.reduceSubDiff] using unit_pow_mul_inv_le hu2 (by decide : 2 ≤ 4)
      calc ell 2 (NeZero.ne 2) ℤ ^ 4 * ell 12 (NeZero.ne 12) ℤ ^ 2 *
              (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ))
          = (ell 2 (NeZero.ne 2) ℤ ^ 4 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) *
              ell 12 (NeZero.ne 12) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := by ring
        _ = _ := by rw [hs]
    rwa [hL, hR] at hmul
  exact (hprod2.nsmul_left 2).of_dvd_mod (by decide : (4 : ℤ) ∣ 2 * 2)

end DissectionsH

/-! ### Part 3: Three-Dissections `\eqref{11}` for $T(q)$ -/

section DissectionsT

/-- Exact $3$-dissection of $T(q)$ (repaired `\eqref{11}`, with $\ell_{18}^3$ for $\ell_6^3$):
$T(q) = \frac{\ell_6^3 \ell_9^6 \ell_{12}}{\ell_3^7 \ell_{18}^3} +
2 q \frac{\ell_6^2 \ell_9^3 \ell_{12}}{\ell_3^6} +
4 q^2 \frac{\ell_6 \ell_{12} \ell_{18}^3}{\ell_3^5}$. -/
theorem tSeries_eq_three_dissect :
    tSeries =
      ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 9 (NeZero.ne 9) ℤ ^ 6 * ell 12 (NeZero.ne 12) ℤ *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 7) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ ^ 3) +
        2 • (X * (ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 9 (NeZero.ne 9) ℤ ^ 3 *
          ell 12 (NeZero.ne 12) ℤ * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 6))) +
        4 • (X ^ 2 * (ell 6 (NeZero.ne 6) ℤ * ell 12 (NeZero.ne 12) ℤ *
          ell 18 (NeZero.ne 18) ℤ ^ 3 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 5))) := by
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  rw [tSeries_eq_ell]
  have hfac : ell 2 (NeZero.ne 2) ℤ * ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) =
      (ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) *
        (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) := by ring
  rw [hfac, ell_two_mul_inv_ell_one_sq_eq_dissect, mul_add, mul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · have h3 : ell 3 (NeZero.ne 3) ℤ * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) =
        Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 7) := by
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_ge hu3 (by decide : 1 ≤ 8)
    have h6 : Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * ell 6 (NeZero.ne 6) ℤ ^ 4 =
        ell 6 (NeZero.ne 6) ℤ ^ 3 := by
      rw [mul_comm]
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_one hu6 (by decide : 1 ≤ 4)
    calc ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) *
            (ell 6 (NeZero.ne 6) ℤ ^ 4 * ell 9 (NeZero.ne 9) ℤ ^ 6 *
              Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) *
              Ring.inverse (ell 18 (NeZero.ne 18) ℤ ^ 3))
        = (Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * ell 6 (NeZero.ne 6) ℤ ^ 4) *
            ell 9 (NeZero.ne 9) ℤ ^ 6 * ell 12 (NeZero.ne 12) ℤ *
            (ell 3 (NeZero.ne 3) ℤ * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8)) *
            Ring.inverse (ell 18 (NeZero.ne 18) ℤ ^ 3) := by ring
      _ = _ := by rw [h3, h6]
  · rw [mul_smul_comm]
    refine congrArg (2 • ·) ?_
    have h3 : ell 3 (NeZero.ne 3) ℤ * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 7) =
        Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 6) := by
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_ge hu3 (by decide : 1 ≤ 7)
    have h6 : Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * ell 6 (NeZero.ne 6) ℤ ^ 3 =
        ell 6 (NeZero.ne 6) ℤ ^ 2 := by
      rw [mul_comm]
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_one hu6 (by decide : 1 ≤ 3)
    calc ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) *
            (X * (ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 9 (NeZero.ne 9) ℤ ^ 3 *
              Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 7)))
        = X * ((Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * ell 6 (NeZero.ne 6) ℤ ^ 3) *
            ell 9 (NeZero.ne 9) ℤ ^ 3 * ell 12 (NeZero.ne 12) ℤ *
            (ell 3 (NeZero.ne 3) ℤ * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 7))) := by ring
      _ = _ := by rw [h3, h6]
  · rw [mul_smul_comm]
    refine congrArg (4 • ·) ?_
    have h3 : ell 3 (NeZero.ne 3) ℤ * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 6) =
        Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 5) := by
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_ge hu3 (by decide : 1 ≤ 6)
    have h6 : Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * ell 6 (NeZero.ne 6) ℤ ^ 2 =
        ell 6 (NeZero.ne 6) ℤ := by
      rw [mul_comm]
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_one hu6 (by decide : 1 ≤ 2)
    calc ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) *
            (X ^ 2 * (ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 18 (NeZero.ne 18) ℤ ^ 3 *
              Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 6)))
        = X ^ 2 * ((Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * ell 6 (NeZero.ne 6) ℤ ^ 2) *
            ell 12 (NeZero.ne 12) ℤ * ell 18 (NeZero.ne 18) ℤ ^ 3 *
            (ell 3 (NeZero.ne 3) ℤ * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 6))) := by ring
      _ = _ := by rw [h3, h6]

private lemma tSeries_three_dissect_expand :
    tSeries =
      expand 3 (NeZero.ne 3) (ell 2 (NeZero.ne 2) ℤ ^ 3 * ell 3 (NeZero.ne 3) ℤ ^ 6 *
          ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 7) *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 3)) +
        X * expand 3 (NeZero.ne 3) (2 • (ell 2 (NeZero.ne 2) ℤ ^ 2 *
          ell 3 (NeZero.ne 3) ℤ ^ 3 * ell 4 (NeZero.ne 4) ℤ *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 6))) +
        X ^ 2 * expand 3 (NeZero.ne 3) (4 • (ell 2 (NeZero.ne 2) ℤ *
          ell 4 (NeZero.ne 4) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 3 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 5))) := by
  rw [tSeries_eq_three_dissect, map_mul, map_mul, map_mul, map_mul,
    map_nsmul, map_mul, map_mul, map_mul,
    map_nsmul, map_mul, map_mul, map_mul,
    expand_ell_pow (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl 3,
    expand_ell_pow (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl 6,
    expand_ell_to (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl ℤ,
    expand_inv_ell_pow (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl 7,
    expand_inv_ell_pow (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl 3,
    expand_ell_pow (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl 2,
    expand_ell_pow (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl 3,
    expand_inv_ell_pow (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl 6,
    expand_ell_to (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl ℤ,
    expand_ell_pow (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl 3,
    expand_inv_ell_pow (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl 5,
    mul_smul_comm, mul_smul_comm]

/-- $3$-dissection congruence for $T(q)$ (`\eqref{11}`, residue $0$):
$\sum_{n=0}^{\infty} t(3n) q^n \equiv \psi(q) \pmod{2}$. -/
theorem dissect_three_zero_tSeries_congr_two :
    SeriesCongMod 2 (dissect 3 0 tSeries) (ramanujanPsi ℤ) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  rw [dissect_three_zero_of_eq tSeries_three_dissect_expand, ramanujanPsi_eq_ell_quot]
  have h36 : SeriesCongMod 2
      (ell 3 (NeZero.ne 3) ℤ ^ 6 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 3)) 1 := by
    have hinv := SeriesCongMod.ringInverse ((hu6.pow 3)) ((hu3.pow 6))
      (by simpa using ell_two_mul_pow_congr_two 3 (NeZero.ne 3) 3)
    have hm := (SeriesCongMod.refl 2 (ell 3 (NeZero.ne 3) ℤ ^ 6)).mul hinv
    rwa [Ring.mul_inverse_cancel _ (hu3.pow 6)] at hm
  have h24 : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 3 * ell 4 (NeZero.ne 4) ℤ)
      (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 1 one_ne_zero ℤ ^ 6) := by
    have h4 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ) (ell 1 one_ne_zero ℤ ^ 4) := by
      have ha : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ) (ell 2 (NeZero.ne 2) ℤ ^ 2) := by
        simpa using ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 1
      have hb : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 2) (ell 1 one_ne_zero ℤ ^ 4) := by
        simpa using ell_two_mul_pow_congr_two 1 one_ne_zero 2
      exact ha.trans hb
    have h2 : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 3)
        (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 1 one_ne_zero ℤ ^ 2) := by
      have ha : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ) (ell 1 one_ne_zero ℤ ^ 2) := by
        simpa using ell_two_mul_pow_congr_two 1 one_ne_zero 1
      have hm := (SeriesCongMod.refl 2 (ell 2 (NeZero.ne 2) ℤ ^ 2)).mul ha
      rwa [← pow_succ] at hm
    have hm := h2.mul h4
    rwa [mul_assoc, ← pow_add] at hm
  have heq : ell 2 (NeZero.ne 2) ℤ ^ 3 * ell 3 (NeZero.ne 3) ℤ ^ 6 *
      ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 7) *
      Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 3) =
      (ell 2 (NeZero.ne 2) ℤ ^ 3 * ell 4 (NeZero.ne 4) ℤ) *
        (ell 3 (NeZero.ne 3) ℤ ^ 6 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 3)) *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 7) := by ring
  rw [heq]
  have hmul := (h24.mul h36).mul (SeriesCongMod.refl 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 7)))
  rw [mul_one] at hmul
  have hs : ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 1 one_ne_zero ℤ ^ 6 *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 7) =
      ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ) := by
    rw [mul_assoc]; simpa only [Nat.reduceSubDiff, pow_one] using
      congrArg (ell 2 (NeZero.ne 2) ℤ ^ 2 * ·) (unit_pow_mul_inv_ge hu1 (by decide : 6 ≤ 7))
  rwa [hs] at hmul

/-- $3$-dissection congruence for $T(q)$ (`\eqref{11}`, residue $1$):
$\sum_{n=0}^{\infty} t(3n+1) q^n \equiv 2 \ell_2 \psi(q^3) \pmod{4}$. -/
theorem dissect_three_one_tSeries_congr_four :
    SeriesCongMod 4 (dissect 3 1 tSeries)
      (2 • (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  rw [dissect_three_one_of_eq tSeries_three_dissect_expand]
  have h4 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ) (ell 2 (NeZero.ne 2) ℤ ^ 2) := by
    simpa using ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 1
  have h1 : SeriesCongMod 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 6))
      (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3)) :=
    (ell_inv_pow_congr_two 1 one_ne_zero 3).symm
  have hpsi : SeriesCongMod 2 (ell 3 (NeZero.ne 3) ℤ ^ 3)
      (expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) :=
    (ramanujanPsi_expand_congr_two 3 (NeZero.ne 3)).symm
  have heq : ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ ^ 3 *
      ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 6) =
      (ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 6)) *
        ell 4 (NeZero.ne 4) ℤ * ell 3 (NeZero.ne 3) ℤ ^ 3 := by ring
  rw [heq]
  have hmul := (((SeriesCongMod.refl 2 (ell 2 (NeZero.ne 2) ℤ ^ 2)).mul h1).mul h4).mul hpsi
  have hs : ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3) *
      ell 2 (NeZero.ne 2) ℤ ^ 2 = ell 2 (NeZero.ne 2) ℤ := by
    have ha : ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3) =
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) := by
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_ge hu2 (by decide : 2 ≤ 3)
    have hb : ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
        ell 2 (NeZero.ne 2) ℤ := by
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_one hu2 (by decide : 1 ≤ 2)
    rw [ha, mul_comm, hb]
  rw [hs] at hmul
  exact (hmul.nsmul_left 2).of_dvd_mod (by decide : (4 : ℤ) ∣ 2 * 2)

/-- $3$-dissection congruence for $T(q)$ (`\eqref{11}`, residue $2$):
$\sum_{n=0}^{\infty} t(3n+2) q^n \equiv 4 \ell_1 \psi(q^6) \pmod{8}$. -/
theorem dissect_three_two_tSeries_congr_eight :
    SeriesCongMod 8 (dissect 3 2 tSeries)
      (4 • (ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ))) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  rw [dissect_three_two_of_eq tSeries_three_dissect_expand]
  have h24 : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ * ell 4 (NeZero.ne 4) ℤ)
      (ell 1 one_ne_zero ℤ ^ 6) := by
    have ha : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ) (ell 1 one_ne_zero ℤ ^ 2) := by
      simpa using ell_two_mul_pow_congr_two 1 one_ne_zero 1
    have hb : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ) (ell 1 one_ne_zero ℤ ^ 4) := by
      have h1 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ) (ell 2 (NeZero.ne 2) ℤ ^ 2) := by
        simpa using ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 1
      have h2 : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 2) (ell 1 one_ne_zero ℤ ^ 4) := by
        simpa using ell_two_mul_pow_congr_two 1 one_ne_zero 2
      exact h1.trans h2
    have hm := ha.mul hb
    rwa [← pow_add] at hm
  have hpsi : SeriesCongMod 2 (ell 6 (NeZero.ne 6) ℤ ^ 3)
      (expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)) :=
    (ramanujanPsi_expand_congr_two 6 (NeZero.ne 6)).symm
  have heq : ell 2 (NeZero.ne 2) ℤ * ell 4 (NeZero.ne 4) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 3 *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) =
      (ell 2 (NeZero.ne 2) ℤ * ell 4 (NeZero.ne 4) ℤ) *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * ell 6 (NeZero.ne 6) ℤ ^ 3 := by ring
  rw [heq]
  have hmul := (h24.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 5)))).mul hpsi
  have hs : ell 1 one_ne_zero ℤ ^ 6 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) =
      ell 1 one_ne_zero ℤ := by
    simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_le hu1 (by decide : 5 ≤ 6)
  rw [hs] at hmul
  exact (hmul.nsmul_left 4).of_dvd_mod (by decide : (8 : ℤ) ∣ 4 * 2)

end DissectionsT

end Papers.arxiv_2507_10020
