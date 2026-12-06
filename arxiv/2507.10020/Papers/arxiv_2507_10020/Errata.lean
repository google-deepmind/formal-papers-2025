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
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Papers.arxiv_2507_10020.DissectionsHT
import Papers.arxiv_2507_10020.DissectionsM
import Papers.arxiv_2507_10020.DissectionsS

/-!
# Source Discrepancy Counterexamples (`arXiv:2507.10020`)

Compiling Lean 4 counterexamples to literal printed equations in Section 4 of Sabi Biswas and
Nipen Saikia, *Some New Congruences and Partition-Theoretic Interpretations for the Coefficients of
Some Rogers-Ramanujan Type Identities* (`arXiv:2507.10020`), under all standing paper assumptions
and standard Lean axioms:

* `erratum_eq_11_counterexample` (`\eqref{11}`): denominator misprints $\ell_6^3$ for
  $\ell_{18}^3$, refuted at $q^6$.
* `erratum_eq_15_counterexample` (`\eqref{15}`): wrong modulo-$2$ quotient for
  $\sum m(2n+1)q^n$, refuted at $n = 4$.
* `erratum_eq_m1_counterexample` (`\eqref{m1}`): missing factor $4$ in $q$ ($\ell_1$ for
  $\ell_4$), refuted at $n = 1$.
* `erratum_eq_m2_counterexample` (`\eqref{m2}`): wrong step-$8p$ congruence, refuted at $p = 5$,
  $n = 0$.
* `erratum_eq_12_counterexample` (`\eqref{12}`): literal $m(8 p^2 n + 8 p j + (p^2+2)/3) \equiv
  0 \pmod 2$, refuted at $p = 11$, $j = 5$, $n = 0$.
* `erratum_eq_39_counterexample` (`\eqref{39}`): misprints $3 \cdot p^{2\alpha}$ for
  $5 \cdot p^{2\alpha}$, refuted at $\alpha = 0$, $p = 7$, $n = 0$.
* `erratum_eq_40_counterexample` (`\eqref{40}`): misprints $3 \cdot p^{2\alpha+2}$ for
  $5 \cdot p^{2\alpha+2}$, refuted at $\alpha = 0$, $p = 11$, $j = 2$, $n = 0$.

## Source correspondence

Section 4 (`\eqref{11}`, `\eqref{12}`, `\eqref{15}`, `\eqref{m1}`, `\eqref{m2}`, `\eqref{39}`,
`\eqref{40}`) of `Rogers-Ramanujan-identities.tex`
(`arXiv:2507.10020`).

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

open PowerSeries QAnalogue
open scoped Finset PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_10020

attribute [local irreducible] ell

/-! ### Private Coefficient Helpers -/

section Helpers

private lemma ell_coeff_zero (m : ℕ) (hm : m ≠ 0) : (ell m hm ℤ).coeff 0 = 1 := by
  rw [coeff_zero_eq_constantCoeff, constantCoeff_ell]

private lemma ell_one_coeff_one : (ell 1 one_ne_zero ℤ).coeff 1 = -1 := by
  have hp : pentagonal 1 = 1 := by rw [pentagonal_def]; decide
  rw [ell_one, ← hp, coeff_pentagonalSeries_pentagonal]
  rfl

private lemma ell_one_coeff_fifteen : (ell 1 one_ne_zero ℤ).coeff 15 = -1 := by
  have hp : pentagonal (-3) = 15 := by rw [pentagonal_def]; decide
  rw [ell_one, ← hp, coeff_pentagonalSeries_pentagonal]
  rfl

private lemma expand_ell_one_pow (m : ℕ) (hm : m ≠ 0) (k : ℕ) :
    ell m hm ℤ ^ k = expand m hm (ell 1 one_ne_zero ℤ ^ k) :=
  (expand_ell_pow hm one_ne_zero hm (mul_one m) k).symm

private lemma ell_four_coeff_one : (ell 4 (NeZero.ne 4) ℤ).coeff 1 = 0 := by
  rw [ell_def 4]
  exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide)

private lemma ell_four_coeff_four : (ell 4 (NeZero.ne 4) ℤ).coeff 4 = -1 := by
  have h4 : (ell 4 (NeZero.ne 4) ℤ).coeff (4 * 1) = (ell 1 one_ne_zero ℤ).coeff 1 := by
    rw [ell_def 4, coeff_expand_mul, ← ell_one ℤ]
  exact h4.trans ell_one_coeff_one

end Helpers

/-! ### Section 4 Counterexamples -/

section Counterexamples

/-- Counterexample to literal `\eqref{11}` (first-term denominator misprints $\ell_6^3$ instead
of $\ell_{18}^3$), witnessed at coefficient $q^6$. -/
theorem erratum_eq_11_counterexample :
    tSeries ≠
      (ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 9 (NeZero.ne 9) ℤ ^ 6 * ell 12 (NeZero.ne 12) ℤ *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 7) *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 3)) +
        2 • (X * (ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 9 (NeZero.ne 9) ℤ ^ 3 *
          ell 12 (NeZero.ne 12) ℤ * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 6))) +
        4 • (X ^ 2 * (ell 6 (NeZero.ne 6) ℤ * ell 12 (NeZero.ne 12) ℤ *
          ell 18 (NeZero.ne 18) ℤ ^ 3 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 5))) := by
  intro heq
  rw [tSeries_eq_three_dissect] at heq
  have h1 := add_right_cancel (add_right_cancel heq)
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hu9 := isUnit_ell 9 (NeZero.ne 9) ℤ
  have hu12 := isUnit_ell 12 (NeZero.ne 12) ℤ
  have hu18 := isUnit_ell 18 (NeZero.ne 18) ℤ
  have hu3inv : IsUnit (Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 7)) :=
    IsUnit.of_mul_eq_one_right _ (Ring.mul_inverse_cancel _ (hu3.pow 7))
  have huU : IsUnit (ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 9 (NeZero.ne 9) ℤ ^ 6 *
      ell 12 (NeZero.ne 12) ℤ * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 7)) :=
    (((hu6.pow 3).mul (hu9.pow 6)).mul hu12).mul hu3inv
  have hinv : Ring.inverse (ell 18 (NeZero.ne 18) ℤ ^ 3) =
      Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 3) :=
    huU.mul_left_cancel h1
  have hpow_eq : ell 6 (NeZero.ne 6) ℤ ^ 3 = ell 18 (NeZero.ne 18) ℤ ^ 3 := by
    have hmul := congrArg (fun z ↦ ell 18 (NeZero.ne 18) ℤ ^ 3 * z * ell 6 (NeZero.ne 6) ℤ ^ 3)
      hinv
    rw [Ring.mul_inverse_cancel _ (hu18.pow 3), one_mul, mul_assoc,
      Ring.inverse_mul_cancel _ (hu6.pow 3), mul_one] at hmul
    exact hmul
  have hc6 := congrArg (coeff 6) hpow_eq
  have hR : (ell 18 (NeZero.ne 18) ℤ ^ 3).coeff 6 = 0 := by
    rw [expand_ell_one_pow 18 (NeZero.ne 18) 3]
    exact coeff_expand_of_not_dvd 18 (NeZero.ne 18) _ (by decide)
  have hL : (ell 6 (NeZero.ne 6) ℤ ^ 3).coeff 6 = -3 := by
    rw [expand_ell_one_pow 6 (NeZero.ne 6) 3]
    rw [show (expand 6 (NeZero.ne 6) (ell 1 one_ne_zero ℤ ^ 3)).coeff 6 =
        (ell 1 one_ne_zero ℤ ^ 3).coeff 1 from coeff_expand_mul 6 (NeZero.ne 6) _ 1]
    set e := ell 1 one_ne_zero ℤ
    have hcube : e ^ 3 = e * (e * e) := by ring
    have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    have hsq0 : (e * e).coeff 0 = 1 := by
      rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_ell, mul_one]
    have hsq1 : (e * e).coeff 1 = -2 := by
      rw [coeff_mul, ha1, Finset.sum_pair (by decide)]
      rw [ell_coeff_zero 1 one_ne_zero, ell_one_coeff_one]
      norm_num
    rw [hcube, coeff_mul, ha1, Finset.sum_pair (by decide)]
    rw [ell_coeff_zero 1 one_ne_zero, ell_one_coeff_one, hsq0, hsq1]
    norm_num
  omega

/-- Counterexample to literal `\eqref{15}` ($\sum_{n=0}^{\infty} m(2n+1)q^n \not\equiv
\frac{\ell_4^2 \ell_6^4}{\ell_2^2 \ell_{12}^2} \pmod{2}$), witnessed at $n = 4$. -/
theorem erratum_eq_15_counterexample :
    ¬ SeriesCongMod 2 (dissect 2 1 mSeries)
        (ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)) := by
  intro h
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hu12 := isUnit_ell 12 (NeZero.ne 12) ℤ
  have h42 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2))
      1 := by
    have ha : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ) (ell 2 (NeZero.ne 2) ℤ ^ 2) := by
      simpa using ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 1
    have hm := ha.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)))
    rwa [Ring.mul_inverse_cancel _ (hu2.pow 2)] at hm
  have h612 : SeriesCongMod 2
      (ell 6 (NeZero.ne 6) ℤ ^ 4 * Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)) 1 := by
    have hinv : SeriesCongMod 2 (Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2))
        (Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 4)) := by
      refine SeriesCongMod.ringInverse (hu12.pow 2) (hu6.pow 4) ?_
      simpa using ell_two_mul_pow_congr_two 6 (NeZero.ne 6) 2
    have hm := (SeriesCongMod.refl 2 (ell 6 (NeZero.ne 6) ℤ ^ 4)).mul hinv
    rwa [Ring.mul_inverse_cancel _ (hu6.pow 4)] at hm
  have hR : SeriesCongMod 2
      (ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2))
      (ell 4 (NeZero.ne 4) ℤ) := by
    have hfac : ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2) =
        ell 4 (NeZero.ne 4) ℤ *
          (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) *
          (ell 6 (NeZero.ne 6) ℤ ^ 4 * Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)) := by ring
    rw [hfac]
    have hm := ((SeriesCongMod.refl 2 (ell 4 (NeZero.ne 4) ℤ)).mul h42).mul h612
    rwa [mul_one, mul_one] at hm
  have h9L : (dissect 2 1 mSeries).coeff 4 ≡ 0 [ZMOD 2] := by
    have h8 := dissect_eight_one_mSeries_congr_two 1
    rw [coeff_dissect, ell_four_coeff_one] at h8
    rw [coeff_dissect, show 2 * 4 + 1 = 8 * 1 + 1 by rfl]
    exact h8
  have h9R : (dissect 2 1 mSeries).coeff 4 ≡ -1 [ZMOD 2] := by
    have hc := (h.trans hR) 4
    rwa [ell_four_coeff_four] at hc
  have hbad : (0 : ℤ) ≡ -1 [ZMOD 2] := h9L.symm.trans h9R
  exact absurd hbad (by decide)

/-- Counterexample to literal `\eqref{m1}` ($\sum_{n=0}^{\infty} m(8n+1)q^n \not\equiv
\ell_1 \pmod{2}$), witnessed at $n = 1$. -/
theorem erratum_eq_m1_counterexample :
    ¬ SeriesCongMod 2 (dissect 8 1 mSeries) (ell 1 one_ne_zero ℤ) := by
  intro h
  have hL : (dissect 8 1 mSeries).coeff 1 ≡ 0 [ZMOD 2] := by
    have h8 := dissect_eight_one_mSeries_congr_two 1
    rwa [ell_four_coeff_one] at h8
  have hR : (dissect 8 1 mSeries).coeff 1 ≡ -1 [ZMOD 2] := by
    have hc := h 1
    rwa [ell_one_coeff_one] at hc
  have hbad : (0 : ℤ) ≡ -1 [ZMOD 2] := hL.symm.trans hR
  exact absurd hbad (by decide)

/-- Counterexample to literal `\eqref{m2}` at $p = 5$ and $n = 0$: $m(9) \equiv 0 \pmod{2}$
while $(\pm \ell_5)[q^0] = \pm 1$. -/
theorem erratum_eq_m2_counterexample :
    ∃ p : ℕ, ∃ hp : p.Prime, 5 ≤ p ∧
      ∀ σ : ℤˣ,
        ¬ SeriesCongMod 2
            (PowerSeries.mk fun n ↦ mCoeff (8 * p * n + (p ^ 2 + 2) / 3))
            (σ • ell p hp.ne_zero ℤ) := by
  refine ⟨5, by decide, by decide, fun σ h ↦ ?_⟩
  have h0 := h 0
  have h9 : mCoeff 9 ≡ 0 [ZMOD 2] := by
    have h8 := dissect_eight_one_mSeries_congr_two 1
    rw [coeff_dissect, ← mCoeff_def] at h8
    rwa [ell_four_coeff_one] at h8
  simp only [mul_zero, zero_add, show (5 ^ 2 + 2) / 3 = 9 by decide, coeff_mk] at h0
  rw [Units.smul_def, map_zsmul, zsmul_eq_mul, ell_coeff_zero 5 (NeZero.ne 5), mul_one] at h0
  have hbad : (0 : ℤ) ≡ (σ : ℤ) [ZMOD 2] := h9.symm.trans h0
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact absurd hbad (by decide)
  · exact absurd hbad (by decide)

/-- Counterexample to literal `\eqref{12}` ($m(8 p^2 n + 8 p j + (p^2+2)/3) \equiv 0 \pmod{2}$),
witnessed at $p = 11$, $j = 5$, $n = 0$ ($m(481) \equiv 1 \pmod{2}$). -/
theorem erratum_eq_12_counterexample :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ p - 1 ∧ ∃ n : ℕ,
      ¬ (mCoeff (8 * p ^ 2 * n + 8 * p * j + (p ^ 2 + 2) / 3) ≡ 0 [ZMOD 2]) := by
  refine ⟨11, by decide, by decide, 5, by decide, by decide, 0, ?_⟩
  have h481 : 8 * 11 ^ 2 * 0 + 8 * 11 * 5 + (11 ^ 2 + 2) / 3 = 32 * 15 + 1 := by decide
  rw [h481]
  have hc := dissect_thirtyTwo_one_mSeries_congr_two 15
  rw [coeff_dissect, ← mCoeff_def, ell_one_coeff_fifteen] at hc
  intro h0
  have hbad : (-1 : ℤ) ≡ 0 [ZMOD 2] := hc.symm.trans h0
  exact absurd hbad (by decide)

/-- Counterexample to literal `\eqref{39}` (which misprints $3 \cdot p^{2\alpha}$ instead of
$5 \cdot p^{2\alpha}$), witnessed at $\alpha = 0$, $p = 7$, $n = 0$ ($s(3) \equiv 2 \pmod{4}$). -/
theorem erratum_eq_39_counterexample :
    ∃ α : ℕ, ∃ p : ℕ, ∃ hp : p.Prime, 5 ≤ p ∧ @legendreSym p ⟨hp⟩ (-1) = -1 ∧
      ¬ SeriesCongMod 8
          (PowerSeries.mk fun n ↦ sCoeff (24 * p ^ (2 * α) * n + 3 * p ^ (2 * α)))
          (4 • (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ)) := by
  have hp : (7 : ℕ).Prime := by decide
  have hleg : @legendreSym 7 ⟨hp⟩ (-1) = -1 := by
    have : Fact (7 : ℕ).Prime := ⟨hp⟩
    rw [legendreSym.at_neg_one (by decide)]
    decide
  refine ⟨0, 7, hp, by decide, hleg, fun h ↦ ?_⟩
  have h0 := (h 0).of_dvd (by decide : (4 : ℤ) ∣ 8)
  have hconst : (4 • (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ)).coeff 0 = 4 := by
    rw [map_nsmul, nsmul_eq_mul, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_ell,
      constantCoeff_ell]
    norm_num
  have hs3 : sCoeff 3 ≡ 2 [ZMOD 4] := by
    have hc := dissect_six_three_sSeries_congr_four 0
    rw [coeff_dissect, mul_zero, zero_add, ← sCoeff_def] at hc
    have hpsi : (2 • expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)).coeff 0 = 2 := by
      rw [map_nsmul, nsmul_eq_mul, coeff_zero_eq_constantCoeff, constantCoeff_expand,
        constantCoeff_ramanujanPsi]
      norm_num
    rwa [hpsi] at hc
  simp only [mul_zero, pow_zero, mul_one, coeff_mk, hconst] at h0
  have hbad : (2 : ℤ) ≡ 4 [ZMOD 4] := hs3.symm.trans h0
  exact absurd hbad (by decide)

/-- Counterexample to literal `\eqref{40}` (which misprints $3 \cdot p^{2\alpha+2}$ instead of
$5 \cdot p^{2\alpha+2}$), witnessed at $\alpha = 0$, $p = 11$, $j = 2$, $n = 0$
($s(891) \equiv 4 \pmod{8}$). -/
theorem erratum_eq_40_counterexample :
    ∃ α : ℕ, ∃ p : ℕ, ∃ hp : p.Prime, 5 ≤ p ∧ @legendreSym p ⟨hp⟩ (-1) = -1 ∧
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ p - 1 ∧ ∃ n : ℕ,
        ¬ (sCoeff (24 * p ^ (2 * α + 2) * n + 24 * p ^ (2 * α + 1) * j + 3 * p ^ (2 * α + 2)) ≡
            0 [ZMOD 8]) := by
  have hp : (11 : ℕ).Prime := by decide
  have hleg : @legendreSym 11 ⟨hp⟩ (-1) = -1 := by
    have : Fact (11 : ℕ).Prime := ⟨hp⟩
    rw [legendreSym.at_neg_one (by decide)]
    decide
  refine ⟨0, 11, hp, by decide, hleg, 2, by decide, by decide, 0, ?_⟩
  have h891 : 24 * 11 ^ (2 * 0 + 2) * 0 + 24 * 11 ^ (2 * 0 + 1) * 2 + 3 * 11 ^ (2 * 0 + 2) =
      6 * 148 + 3 := by decide
  rw [h891]
  have hs := dissect_six_three_sSeries_congr_eight 148
  rw [coeff_dissect, ← sCoeff_def, map_nsmul, nsmul_eq_mul] at hs
  have hcoeff148 :
      (expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) *
        expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ))).coeff 148 = 2 := by
    rw [coeff_mul]
    have hsum : (∑ x ∈ Finset.antidiagonal 148,
        (expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)).coeff x.1 *
          (expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ))).coeff x.2) =
        (expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)).coeff 40 *
          (expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ))).coeff 108 := by
      refine Finset.sum_eq_single (40, 108) ?_ ?_
      · rintro ⟨u, v⟩ huv hne
        rw [Finset.mem_antidiagonal] at huv
        by_cases hu : 4 ∣ u
        · by_cases hv : 3 ∣ v
          · obtain ⟨a', rfl⟩ := hu
            obtain ⟨b', rfl⟩ := hv
            rw [coeff_expand_mul, coeff_expand_mul, coeff_rescale]
            by_cases hsq : IsSquare b'
            · obtain ⟨m, rfl⟩ := hsq
              have hm4 : (m * m) % 4 = 0 := by omega
              have hm_le : m ≤ 7 := by nlinarith
              have hnot_tri : ∀ a : ℕ, (a = 37 ∨ a = 34 ∨ a = 25) →
                  ∀ k : ℕ, k * (k + 1) / 2 ≠ a := by
                intro a ha k hk
                by_cases hk8 : k ≤ 8
                · interval_cases k <;> omega
                · have : 45 ≤ k * (k + 1) / 2 := by
                    have h90 : 90 ≤ k * (k + 1) := by nlinarith
                    omega
                  omega
              have hm_even : m = 0 ∨ m = 2 ∨ m = 4 ∨ m = 6 := by
                interval_cases m <;> simp_all
              rcases hm_even with rfl | rfl | rfl | rfl
              · have ha' : a' = 37 := by omega
                rw [ha', coeff_ramanujanPsi_eq_zero ℤ (hnot_tri 37 (Or.inl rfl)), zero_mul]
              · have ha' : a' = 34 := by omega
                rw [ha', coeff_ramanujanPsi_eq_zero ℤ (hnot_tri 34 (Or.inr (Or.inl rfl))),
                  zero_mul]
              · have ha' : a' = 25 := by omega
                rw [ha', coeff_ramanujanPsi_eq_zero ℤ (hnot_tri 25 (Or.inr (Or.inr rfl))),
                  zero_mul]
              · exfalso; apply hne; ext <;> omega
            · rw [coeff_ramanujanPhi_eq_zero ℤ hsq, mul_zero, mul_zero]
          · rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hv, mul_zero]
        · rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ hu, zero_mul]
      · intro hmem; exfalso; exact hmem (by decide)
    rw [hsum]
    have h40 : (expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)).coeff 40 = 1 := by
      rw [show (40 : ℕ) = 4 * (4 * (4 + 1) / 2) by decide, coeff_expand_mul,
        coeff_ramanujanPsi_tri]
    have h108 : (expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi ℤ))).coeff 108 = 2 := by
      rw [show (108 : ℕ) = 3 * 6 ^ 2 by decide, coeff_expand_mul, coeff_rescale,
        coeff_ramanujanPhi_sq ℤ (by decide : 6 ≠ 0)]
      norm_num
    rw [h40, h108]
    norm_num
  rw [hcoeff148] at hs
  intro h0
  have hbad : (4 : ℤ) ≡ 0 [ZMOD 8] := hs.symm.trans h0
  exact absurd hbad (by decide)

end Counterexamples

end Papers.arxiv_2507_10020
