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

public import Papers.arxiv_2507_10020.CuiGuInduction
import Papers.arxiv_2507_10020.DissectionsM
import Papers.arxiv_2507_10020.DissectionsR
import Papers.arxiv_2507_10020.DissectionsS

/-!
# Infinite Families and Congruences for $M(q)$, $R(q)$, and $S(q)$ (`arXiv:2507.10020`)

Congruences and infinite congruence families modulo powers of $2$ for the generating series
coefficients $m(n)$, $r(n)$, and $s(n)$ of Sabi Biswas and Nipen Saikia, *Some New Congruences and
Partition-Theoretic Interpretations for the Coefficients of Some Rogers-Ramanujan Type Identities*
(`arXiv:2507.10020`), Section 4, proved under standard Lean axioms:

* $M(q)$: `mCoeff_four_add_three_mod_two`, `mCoeff_sixteen_add_nine_mod_two`,
  `theorem_4_4_i_diag_repaired`, `theorem_4_4_i_off_repaired`,
  `theorem_4_4_ii_diag` (`\eqref{13}`), `theorem_4_4_ii_off` (`\eqref{14}`).
* $R(q)$: `theorem_4_5_i_diag` (`\eqref{17}`), `theorem_4_5_i_off` (`\eqref{18}`),
  `theorem_4_5_ii_diag` (`\eqref{19}`), `theorem_4_5_ii_off` (`\eqref{20}`),
  `theorem_4_5_iii_diag` (`\eqref{21}`), `theorem_4_5_iii_off` (`\eqref{22}`).
* $S(q)$: `theorem_4_6_26` (`\eqref{26}`), `theorem_4_6_27` (`\eqref{27}`),
  `theorem_4_6_28` (`\eqref{28}`), `theorem_4_6_29` (`\eqref{29}`),
  `theorem_4_7_i_diag_repaired`, `theorem_4_7_i_off_repaired`,
  `theorem_4_7_ii_diag` (`\eqref{41}`), `theorem_4_7_ii_off` (`\eqref{42}`),
  `theorem_4_7_iii_diag` (`\eqref{43}`), `theorem_4_7_iii_off` (`\eqref{44}`),
  `theorem_4_7_iv_diag` (`\eqref{45}`), `theorem_4_7_iv_off` (`\eqref{46}`).

## Source correspondence

Section 4 (`\eqref{12}`–`\eqref{47}`) of
`Rogers-Ramanujan-identities.tex` (`arXiv:2507.10020`).

## Formalization notes

* `\eqref{12}` (with `\eqref{15}`, `\eqref{m1}`, `\eqref{m2}`) fails as printed due to a wrong
  modulo-$2$ expression in `\eqref{15}` and the missing factor of $4$; `theorem_4_4_i_diag_repaired`
  and `theorem_4_4_i_off_repaired` give the true modulo-$2$ infinite family at step $32$.
* `\eqref{39}` and `\eqref{40}` misprint $3 \cdot p^{2\alpha}$ and $3 \cdot p^{2\alpha+2}$ in
  place of $5 \cdot p^{2\alpha}$ and $5 \cdot p^{2\alpha+2}$; `theorem_4_7_i_diag_repaired` and
  `theorem_4_7_i_off_repaired` formalize the true $24 p^{2\alpha} n + 5 p^{2\alpha}$ family.
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_10020

attribute [local irreducible] ell

/-! ### Private Helpers -/

section Helpers

private lemma dissect_comp (a r b s : ℕ) (f : ℤ⟦X⟧) :
    dissect a r (dissect b s f) = dissect (b * a) (b * r + s) f :=
  dissect_dissect a r b s f

private lemma dissect_eq_mk_mCoeff (m r : ℕ) :
    dissect m r mSeries = PowerSeries.mk fun n ↦ mCoeff (m * n + r) := by
  ext n; simp [mCoeff_def]

private lemma dissect_eq_mk_rCoeff (m r : ℕ) :
    dissect m r rSeries = PowerSeries.mk fun n ↦ rCoeff (m * n + r) := by
  ext n; simp [rCoeff_def]

private lemma dissect_eq_mk_sCoeff (m r : ℕ) :
    dissect m r sSeries = PowerSeries.mk fun n ↦ sCoeff (m * n + r) := by
  ext n; simp [sCoeff_def]

private lemma C_two_mul (f : ℤ⟦X⟧) : C 2 * f = 2 • f := by
  simp only [nsmul_eq_mul, Nat.cast_ofNat, map_ofNat]

private lemma C_four_mul (f : ℤ⟦X⟧) : C 4 * f = 4 • f := by
  simp only [nsmul_eq_mul, Nat.cast_ofNat, map_ofNat]

private lemma C_eight_mul (f : ℤ⟦X⟧) : C 8 * f = 8 • f := by
  simp only [nsmul_eq_mul, Nat.cast_ofNat, map_ofNat]

private lemma C_natCast_mul_eq_nsmul (c : ℕ) (f : ℤ⟦X⟧) : C (c : ℤ) * f = c • f := by
  ext n; simp [nsmul_eq_mul]

private lemma seriesCongMod_two_mul_units_pow (c : ℕ) (u : ℤˣ) (α : ℕ) (F : ℤ⟦X⟧) :
    SeriesCongMod (2 * (c : ℤ)) (C ((c : ℤ) * ((u : ℤ) ^ α)) * F) (c • F) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [Units.val_one, one_pow, mul_one, C_natCast_mul_eq_nsmul]
    exact SeriesCongMod.refl _ _
  · rcases neg_one_pow_eq_or ℤ α with h | h
    · simp only [Units.val_neg, Units.val_one, h, mul_one, C_natCast_mul_eq_nsmul]
      exact SeriesCongMod.refl _ _
    · intro n
      rw [Units.val_neg, Units.val_one, h, mul_neg_one, coeff_C_mul, map_nsmul, nsmul_eq_mul,
        Int.modEq_iff_dvd]
      exact ⟨F.coeff n, by ring⟩

private lemma prime_pow_sub_one_mul_div_24 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (α : ℕ) :
    ∃ q : ℕ, p ^ (2 * α) = 24 * q + 1 := by
  obtain ⟨q, hq⟩ := prime_sq_sub_one_dvd_pow_sub_one hp (twentyFour_dvd_prime_sq_sub_one hp hp5) α
  have hp1 : 1 ≤ p ^ (2 * α) := Nat.one_le_pow _ _ hp.pos
  exact ⟨q, by omega⟩

private lemma legendreSym_neg_four_of_neg_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-1) = -1) : @legendreSym p ⟨hp⟩ (-4) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h4 : (-4 : ℤ) = -1 * (2 : ℤ) ^ 2 := by norm_num
  rw [h4, legendreSym.mul, sq (2 : ℤ), legendreSym.mul, ← sq, legendreSym.sq_one]
  · simpa using hleg
  · intro h2
    have := Int.le_of_dvd (by decide) ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h2)
    omega

private lemma dissect_two_zero_X_mul_expand_two (f : ℤ⟦X⟧) :
    dissect 2 0 (X * expand 2 (NeZero.ne 2) f) = 0 := by
  ext n
  rw [coeff_dissect, map_zero, ← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul']
  split_ifs with hle
  · exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) f fun ⟨k, hk⟩ ↦ by omega
  · rfl

end Helpers

/-! ### Section 4: $M(q)$ Congruences -/

section Theorem44

/-- Vanishing modulo $2$ of $m(4n+3)$ for all $n \in \mathbb{N}$. -/
theorem mCoeff_four_add_three_mod_two (n : ℕ) : mCoeff (4 * n + 3) ≡ 0 [ZMOD 2] := by
  simpa [mCoeff_def] using dissect_four_three_mSeries_congr_two n

/-- Vanishing modulo $2$ of $m(16n+9)$ for all $n \in \mathbb{N}$. -/
theorem mCoeff_sixteen_add_nine_mod_two (n : ℕ) : mCoeff (16 * n + 9) ≡ 0 [ZMOD 2] := by
  simpa [mCoeff_def] using dissect_sixteen_nine_mSeries_congr_two n

private lemma m_thirtyTwo_add_one_base :
    SeriesCongMod 2 (PowerSeries.mk fun n ↦ mCoeff (32 * n + 1)) (C 1 * ell 1 one_ne_zero ℤ) := by
  have h := dissect_thirtyTwo_one_mSeries_congr_two
  rw [dissect_eq_mk_mCoeff] at h
  simpa using h

/-- Repaired diagonal congruence modulo $2$ for $m(n)$ (corrected `\eqref{12}`): for all
$\alpha \ge 0$ and every prime $p \ge 5$,
$\sum_{n=0}^{\infty} m(32 p^{2\alpha} n + (4 p^{2\alpha} - 1)/3) q^n \equiv \ell_1 \pmod{2}$. -/
theorem theorem_4_4_i_diag_repaired (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    SeriesCongMod 2
      (PowerSeries.mk fun n ↦
        mCoeff (32 * p ^ (2 * α) * n + (4 * p ^ (2 * α) - 1) / 3))
      (ell 1 one_ne_zero ℤ) := by
  have hind := induct_ell_single hp hp5 m_thirtyTwo_add_one_base α
  have hsgn := seriesCongMod_two_mul_units_pow 1 (cuiGuPivot p).negOnePow α
    (ell 1 one_ne_zero ℤ)
  have hcomb : SeriesCongMod 2
      (PowerSeries.mk fun n ↦
        mCoeff (32 * p ^ (2 * α) * n + 1 + 32 * (p ^ (2 * α) - 1) / 24))
      (ell 1 one_ne_zero ℤ) := by
    refine hind.trans ?_
    simpa only [Nat.cast_one, one_mul, one_smul, show (2 : ℤ) * 1 = 2 by norm_num] using hsgn
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  have hidx : ∀ n, 32 * p ^ (2 * α) * n + 1 + 32 * (p ^ (2 * α) - 1) / 24 =
      32 * p ^ (2 * α) * n + (4 * p ^ (2 * α) - 1) / 3 := fun n ↦ by omega
  simpa only [hidx] using hcomb

/-- Repaired off-diagonal vanishing modulo $2$ for $m(n)$ (corrected `\eqref{12}`): for all
$\alpha \ge 0$, every prime $p \ge 5$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$m(32 p^{2\alpha+2} n + 32 p^{2\alpha+1} j + (4 p^{2\alpha+2} - 1)/3) \equiv 0 \pmod{2}$. -/
theorem theorem_4_4_i_off_repaired (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    mCoeff
        (32 * p ^ (2 * α + 2) * n + 32 * p ^ (2 * α + 1) * j + (4 * p ^ (2 * α + 2) - 1) / 3) ≡
      0 [ZMOD 2] := by
  have hind := induct_ell_single_coeff_zero hp hp5 m_thirtyTwo_add_one_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 32 * p ^ (2 * α + 2) * n + 32 * p ^ (2 * α + 1) * j + 1 +
        32 * (p ^ (2 * α + 2) - 1) / 24 =
      32 * p ^ (2 * α + 2) * n + 32 * p ^ (2 * α + 1) * j +
        (4 * p ^ (2 * α + 2) - 1) / 3 := by omega
  rwa [hidx] at hind

private lemma m_sixteen_add_three_base :
    SeriesCongMod 8 (PowerSeries.mk fun n ↦ mCoeff (16 * n + 3))
      (C 4 * ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ) := by
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hu12 := isUnit_ell 12 (NeZero.ne 12) ℤ
  have h48 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ ^ 2) (ell 8 (NeZero.ne 8) ℤ) := by
    simpa using (ell_two_mul_pow_congr_two 4 (NeZero.ne 4) 1).symm
  have h612 : SeriesCongMod 2
      (ell 6 (NeZero.ne 6) ℤ ^ 4 * Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)) 1 := by
    have hinv : SeriesCongMod 2 (Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2))
        (Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 4)) := by
      refine SeriesCongMod.ringInverse (hu12.pow 2) (hu6.pow 4) ?_
      simpa using ell_two_mul_pow_congr_two 6 (NeZero.ne 6) 2
    have hm := (SeriesCongMod.refl 2 (ell 6 (NeZero.ne 6) ℤ ^ 4)).mul hinv
    rwa [Ring.mul_inverse_cancel _ (hu6.pow 4)] at hm
  have hprod2 : SeriesCongMod 2
      (ell 2 (NeZero.ne 2) ℤ * ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2))
      (expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ)) := by
    have hfac : ell 2 (NeZero.ne 2) ℤ * ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2) =
        ell 2 (NeZero.ne 2) ℤ * ell 4 (NeZero.ne 4) ℤ ^ 2 *
          (ell 6 (NeZero.ne 6) ℤ ^ 4 * Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)) := by ring
    rw [hfac]
    have hm := ((SeriesCongMod.refl 2 (ell 2 (NeZero.ne 2) ℤ)).mul h48).mul h612
    have hexp : expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ) =
        ell 2 (NeZero.ne 2) ℤ * ell 8 (NeZero.ne 8) ℤ := by
      rw [map_mul, expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ,
        expand_ell_to (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl ℤ]
    rwa [mul_one, ← hexp] at hm
  have h83 := dissect_eight_three_mSeries_congr_eight.trans
    ((hprod2.nsmul_left 4).of_dvd_mod (by decide : (8 : ℤ) ∣ 4 * 2))
  have hd := h83.dissect 2 0
  rw [dissect_comp, dissect_nsmul, dissect_expand_zero, dissect_eq_mk_mCoeff] at hd
  rw [C_four_mul, smul_mul_assoc]
  simpa only [show ∀ n, 8 * 2 * n + (8 * 0 + 3) = 16 * n + 3 from fun n ↦ by omega] using hd

/-- Diagonal congruence modulo $8$ for $m(n)$ (`\eqref{13}`): for all $\alpha \ge 0$ and every
prime $p \ge 5$ with $\left(\frac{-1}{p}\right) = -1$,
$\sum_{n=0}^{\infty} m(16 p^{2\alpha} n + (10 p^{2\alpha} - 1)/3) q^n \equiv
4 \ell_1 \ell_4 \pmod{8}$. -/
theorem theorem_4_4_ii_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-1) = -1) :
    SeriesCongMod 8
      (PowerSeries.mk fun n ↦
        mCoeff (16 * p ^ (2 * α) * n + (10 * p ^ (2 * α) - 1) / 3))
      (4 • (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ)) := by
  have hind := induct_ell_ell hp hp5 one_ne_zero (NeZero.ne 4) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    (by simpa using legendreSym_neg_four_of_neg_one hp hp5 hleg) m_sixteen_add_three_base α
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  rw [C_four_mul, smul_mul_assoc] at hind
  simpa only [show ∀ n, 16 * p ^ (2 * α) * n + 3 + 16 * (1 + 4) * (p ^ (2 * α) - 1) / 24 =
      16 * p ^ (2 * α) * n + (10 * p ^ (2 * α) - 1) / 3 from fun n ↦ by omega] using hind

/-- Off-diagonal vanishing modulo $8$ for $m(n)$ (`\eqref{14}`): for all $\alpha \ge 0$, every
prime $p \ge 5$ with $\left(\frac{-1}{p}\right) = -1$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$m(16 p^{2\alpha+2} n + 16 p^{2\alpha+1} j + (10 p^{2\alpha+2} - 1)/3) \equiv 0 \pmod{8}$. -/
theorem theorem_4_4_ii_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-1) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    mCoeff
        (16 * p ^ (2 * α + 2) * n + 16 * p ^ (2 * α + 1) * j + (10 * p ^ (2 * α + 2) - 1) / 3) ≡
      0 [ZMOD 8] := by
  have hind := induct_ell_ell_coeff_zero hp hp5 one_ne_zero (NeZero.ne 4)
    (Or.inr (Or.inr ⟨rfl, rfl⟩))
    (by simpa using legendreSym_neg_four_of_neg_one hp hp5 hleg)
    m_sixteen_add_three_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 16 * p ^ (2 * α + 2) * n + 16 * p ^ (2 * α + 1) * j + 3 +
        16 * (1 + 4) * (p ^ (2 * α + 2) - 1) / 24 =
      16 * p ^ (2 * α + 2) * n + 16 * p ^ (2 * α + 1) * j +
        (10 * p ^ (2 * α + 2) - 1) / 3 := by omega
  rwa [hidx] at hind

end Theorem44

/-! ### Section 4: $R(q)$ Congruences -/

section Theorem45

private lemma r_eight_add_two_base :
    SeriesCongMod 4 (PowerSeries.mk fun n ↦ rCoeff (8 * n + 2))
      (C 2 * ell 1 one_ne_zero ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) := by
  have h := dissect_eight_two_rSeries_congr_four
  rw [dissect_eq_mk_rCoeff] at h
  rw [C_two_mul, smul_mul_assoc]
  exact h

/-- Diagonal congruence modulo $4$ for $r(n)$ (`\eqref{17}`): for all $\alpha \ge 0$ and every
prime $p \ge 5$ with $\left(\frac{-6}{p}\right) = -1$,
$\sum_{n=0}^{\infty} r(8 p^{2\alpha} n + (7 p^{2\alpha} - 1)/3) q^n \equiv
2 \ell_1 \psi(q^2) \pmod{4}$. -/
theorem theorem_4_5_i_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-6) = -1) :
    SeriesCongMod 4
      (PowerSeries.mk fun n ↦
        rCoeff (8 * p ^ (2 * α) * n + (7 * p ^ (2 * α) - 1) / 3))
      (2 • (ell 1 one_ne_zero ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ))) := by
  have hind := induct_ell_psi hp hp5 one_ne_zero (NeZero.ne 2)
    (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (by simpa using hleg) r_eight_add_two_base α
  have hsgn := seriesCongMod_two_mul_units_pow 2 (cuiGuPivot p).negOnePow α
    (ell 1 one_ne_zero ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ))
  have hcomb : SeriesCongMod 4
      (PowerSeries.mk fun n ↦
        rCoeff (8 * p ^ (2 * α) * n + 2 + 8 * (1 + 3 * 2) * (p ^ (2 * α) - 1) / 24))
      (2 • (ell 1 one_ne_zero ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ))) := by
    refine hind.trans ?_
    simpa only [mul_assoc, Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 by norm_num] using hsgn
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  have hidx : ∀ n, 8 * p ^ (2 * α) * n + 2 + 8 * (1 + 3 * 2) * (p ^ (2 * α) - 1) / 24 =
      8 * p ^ (2 * α) * n + (7 * p ^ (2 * α) - 1) / 3 := fun n ↦ by omega
  simpa only [hidx] using hcomb

/-- Off-diagonal vanishing modulo $4$ for $r(n)$ (`\eqref{18}`): for all $\alpha \ge 0$, every
prime $p \ge 5$ with $\left(\frac{-6}{p}\right) = -1$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$r(8 p^{2\alpha+2} n + 8 p^{2\alpha+1} j + (7 p^{2\alpha+2} - 1)/3) \equiv 0 \pmod{4}$. -/
theorem theorem_4_5_i_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-6) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    rCoeff
        (8 * p ^ (2 * α + 2) * n + 8 * p ^ (2 * α + 1) * j + (7 * p ^ (2 * α + 2) - 1) / 3) ≡
      0 [ZMOD 4] := by
  have hind := induct_ell_psi_coeff_zero hp hp5 one_ne_zero (NeZero.ne 2)
    (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (by simpa using hleg) r_eight_add_two_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 8 * p ^ (2 * α + 2) * n + 8 * p ^ (2 * α + 1) * j + 2 +
        8 * (1 + 3 * 2) * (p ^ (2 * α + 2) - 1) / 24 =
      8 * p ^ (2 * α + 2) * n + 8 * p ^ (2 * α + 1) * j +
        (7 * p ^ (2 * α + 2) - 1) / 3 := by omega
  rwa [hidx] at hind

private lemma r_sixteen_add_three_base :
    SeriesCongMod 4 (PowerSeries.mk fun n ↦ rCoeff (16 * n + 3))
      (C 2 * ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ) := by
  have h := dissect_sixteen_three_rSeries_congr_four
  rw [dissect_eq_mk_rCoeff] at h
  rw [C_two_mul, smul_mul_assoc]
  exact h

/-- Diagonal congruence modulo $4$ for $r(n)$ (`\eqref{19}`): for all $\alpha \ge 0$ and every
prime $p \ge 5$ with $\left(\frac{-1}{p}\right) = -1$,
$\sum_{n=0}^{\infty} r(16 p^{2\alpha} n + (10 p^{2\alpha} - 1)/3) q^n \equiv
2 \ell_1 \ell_4 \pmod{4}$. -/
theorem theorem_4_5_ii_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-1) = -1) :
    SeriesCongMod 4
      (PowerSeries.mk fun n ↦
        rCoeff (16 * p ^ (2 * α) * n + (10 * p ^ (2 * α) - 1) / 3))
      (2 • (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ)) := by
  have hind := induct_ell_ell hp hp5 one_ne_zero (NeZero.ne 4) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    (by simpa using legendreSym_neg_four_of_neg_one hp hp5 hleg) r_sixteen_add_three_base α
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  rw [C_two_mul, smul_mul_assoc] at hind
  simpa only [show ∀ n, 16 * p ^ (2 * α) * n + 3 + 16 * (1 + 4) * (p ^ (2 * α) - 1) / 24 =
      16 * p ^ (2 * α) * n + (10 * p ^ (2 * α) - 1) / 3 from fun n ↦ by omega] using hind

/-- Off-diagonal vanishing modulo $4$ for $r(n)$ (`\eqref{20}`): for all $\alpha \ge 0$, every
prime $p \ge 5$ with $\left(\frac{-1}{p}\right) = -1$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$r(16 p^{2\alpha+2} n + 16 p^{2\alpha+1} j + (10 p^{2\alpha+2} - 1)/3) \equiv 0 \pmod{4}$. -/
theorem theorem_4_5_ii_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-1) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    rCoeff
        (16 * p ^ (2 * α + 2) * n + 16 * p ^ (2 * α + 1) * j + (10 * p ^ (2 * α + 2) - 1) / 3) ≡
      0 [ZMOD 4] := by
  have hind := induct_ell_ell_coeff_zero hp hp5 one_ne_zero (NeZero.ne 4)
    (Or.inr (Or.inr ⟨rfl, rfl⟩))
    (by simpa using legendreSym_neg_four_of_neg_one hp hp5 hleg)
    r_sixteen_add_three_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 16 * p ^ (2 * α + 2) * n + 16 * p ^ (2 * α + 1) * j + 3 +
        16 * (1 + 4) * (p ^ (2 * α + 2) - 1) / 24 =
      16 * p ^ (2 * α + 2) * n + 16 * p ^ (2 * α + 1) * j +
        (10 * p ^ (2 * α + 2) - 1) / 3 := by omega
  rwa [hidx] at hind

private lemma r_sixteen_add_seven_base :
    SeriesCongMod 4 (PowerSeries.mk fun n ↦ rCoeff (16 * n + 7))
      (C 2 * ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) := by
  have h := dissect_sixteen_seven_rSeries_congr_four
  rw [dissect_eq_mk_rCoeff] at h
  rw [C_two_mul, smul_mul_assoc]
  exact h

/-- Diagonal congruence modulo $4$ for $r(n)$ (`\eqref{21}`): for all $\alpha \ge 0$ and every
prime $p \ge 5$ with $\left(\frac{-2}{p}\right) = -1$,
$\sum_{n=0}^{\infty} r(16 p^{2\alpha} n + (22 p^{2\alpha} - 1)/3) q^n \equiv
2 \ell_2 \psi(q^3) \pmod{4}$. -/
theorem theorem_4_5_iii_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-2) = -1) :
    SeriesCongMod 4
      (PowerSeries.mk fun n ↦
        rCoeff (16 * p ^ (2 * α) * n + (22 * p ^ (2 * α) - 1) / 3))
      (2 • (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
  have hind := induct_ell_psi hp hp5 (NeZero.ne 2) (NeZero.ne 3)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simpa using hleg) r_sixteen_add_seven_base α
  have hsgn := seriesCongMod_two_mul_units_pow 2 (cuiGuPivot p).negOnePow α
    (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))
  have hcomb : SeriesCongMod 4
      (PowerSeries.mk fun n ↦
        rCoeff (16 * p ^ (2 * α) * n + 7 + 16 * (2 + 3 * 3) * (p ^ (2 * α) - 1) / 24))
      (2 • (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
    refine hind.trans ?_
    simpa only [mul_assoc, Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 by norm_num] using hsgn
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  have hidx : ∀ n, 16 * p ^ (2 * α) * n + 7 + 16 * (2 + 3 * 3) * (p ^ (2 * α) - 1) / 24 =
      16 * p ^ (2 * α) * n + (22 * p ^ (2 * α) - 1) / 3 := fun n ↦ by omega
  simpa only [hidx] using hcomb

/-- Off-diagonal vanishing modulo $4$ for $r(n)$ (`\eqref{22}`): for all $\alpha \ge 0$, every
prime $p \ge 5$ with $\left(\frac{-2}{p}\right) = -1$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$r(16 p^{2\alpha+2} n + 16 p^{2\alpha+1} j + (22 p^{2\alpha+2} - 1)/3) \equiv 0 \pmod{4}$. -/
theorem theorem_4_5_iii_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-2) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    rCoeff
        (16 * p ^ (2 * α + 2) * n + 16 * p ^ (2 * α + 1) * j + (22 * p ^ (2 * α + 2) - 1) / 3) ≡
      0 [ZMOD 4] := by
  have hind := induct_ell_psi_coeff_zero hp hp5 (NeZero.ne 2) (NeZero.ne 3)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simpa using hleg) r_sixteen_add_seven_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 16 * p ^ (2 * α + 2) * n + 16 * p ^ (2 * α + 1) * j + 7 +
        16 * (2 + 3 * 3) * (p ^ (2 * α + 2) - 1) / 24 =
      16 * p ^ (2 * α + 2) * n + 16 * p ^ (2 * α + 1) * j +
        (22 * p ^ (2 * α + 2) - 1) / 3 := by omega
  rwa [hidx] at hind

end Theorem45

/-! ### Section 4: Individual $S(q)$ Congruences -/

section Theorem46

/-- Vanishing modulo $4$ for $s(24n + i)$ (`\eqref{26}`): for $i \in \{9, 15, 21\}$ and all
$n \in \mathbb{N}$, $s(24n + i) \equiv 0 \pmod{4}$. -/
theorem theorem_4_6_26 {i : ℕ} (hi : i = 9 ∨ i = 15 ∨ i = 21) (n : ℕ) :
    sCoeff (24 * n + i) ≡ 0 [ZMOD 4] := by
  rcases hi with rfl | rfl | rfl
  · have h := dissect_six_three_sSeries_congr_four.dissect 4 1
    rw [dissect_comp, dissect_nsmul,
      dissect_expand_of_pos_of_lt (NeZero.ne 4) (by decide) (by decide), smul_zero] at h
    simpa [sCoeff_def] using h n
  · have h := dissect_six_three_sSeries_congr_four.dissect 4 2
    rw [dissect_comp, dissect_nsmul,
      dissect_expand_of_pos_of_lt (NeZero.ne 4) (by decide) (by decide), smul_zero] at h
    simpa [sCoeff_def] using h n
  · have h := dissect_six_three_sSeries_congr_four.dissect 4 3
    rw [dissect_comp, dissect_nsmul,
      dissect_expand_of_pos_of_lt (NeZero.ne 4) (by decide) (by decide), smul_zero] at h
    simpa [sCoeff_def] using h n

/-- Vanishing modulo $8$ for $s(24n + 23)$ (`\eqref{27}`) for all $n \in \mathbb{N}$. -/
theorem theorem_4_6_27 (n : ℕ) : sCoeff (24 * n + 23) ≡ 0 [ZMOD 8] := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have h := dissect_twelve_eleven_sSeries_congr_eight.dissect 2 1
  have hexp : ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 3 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) =
      expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ ^ 3 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) := by
    rw [map_mul, map_mul,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 2,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl 3,
      expand_inv_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 2]
  rw [dissect_comp, dissect_nsmul, hexp,
    dissect_expand_of_pos_of_lt (NeZero.ne 2) (by decide) (by decide), smul_zero] at h
  simpa [sCoeff_def] using h n

/-- Vanishing modulo $8$ for $s(24n + 17)$ (`\eqref{28}`) for all $n \in \mathbb{N}$. -/
theorem theorem_4_6_28 (n : ℕ) : sCoeff (24 * n + 17) ≡ 0 [ZMOD 8] := by
  have h := dissect_twelve_five_sSeries_congr_eight.dissect 2 1
  have hexp : ell 2 (NeZero.ne 2) ℤ * ell 8 (NeZero.ne 8) ℤ =
      expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ) := by
    rw [map_mul, expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl ℤ]
  rw [dissect_comp, dissect_nsmul, hexp,
    dissect_expand_of_pos_of_lt (NeZero.ne 2) (by decide) (by decide), smul_zero] at h
  simpa [sCoeff_def] using h n

/-- Vanishing modulo $16$ for $s(12n + 1)$ (`\eqref{29}`) for all $n \in \mathbb{N}$. -/
theorem theorem_4_6_29 (n : ℕ) : sCoeff (12 * n + 1) ≡ 0 [ZMOD 16] := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have h := dissect_six_one_sSeries_congr_sixteen.dissect 2 0
  have hexp : ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) =
      expand 2 (NeZero.ne 2) (ell 3 (NeZero.ne 3) ℤ ^ 3 * ell 4 (NeZero.ne 4) ℤ ^ 2 *
        Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) := by
    rw [map_mul, map_mul, map_mul,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl 3,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 2,
      expand_ringInverse_unit (NeZero.ne 2) hu1,
      expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ,
      expand_ringInverse_unit (NeZero.ne 2) hu2,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ]
  rw [dissect_comp, dissect_nsmul, hexp, dissect_two_zero_X_mul_expand_two, smul_zero] at h
  simpa [sCoeff_def] using h n

end Theorem46

/-! ### Section 4: Infinite Families of Congruences for $S(q)$ -/

section Theorem47

private lemma s_twentyFour_add_five_base :
    SeriesCongMod 8 (PowerSeries.mk fun n ↦ sCoeff (24 * n + 5))
      (C 4 * ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ) := by
  have h := dissect_twelve_five_sSeries_congr_eight.dissect 2 0
  have hexp : ell 2 (NeZero.ne 2) ℤ * ell 8 (NeZero.ne 8) ℤ =
      expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ) := by
    rw [map_mul, expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl ℤ]
  rw [dissect_comp, dissect_nsmul, hexp, dissect_expand_zero, dissect_eq_mk_sCoeff] at h
  rw [C_four_mul, smul_mul_assoc]
  simpa only [show ∀ n, 12 * 2 * n + (12 * 0 + 5) = 24 * n + 5 from fun n ↦ by omega] using h

/-- Repaired diagonal congruence modulo $8$ for $s(n)$ (corrected `\eqref{39}`): for all
$\alpha \ge 0$ and every prime $p \ge 5$ with $\left(\frac{-1}{p}\right) = -1$,
$\sum_{n=0}^{\infty} s(24 p^{2\alpha} n + 5 p^{2\alpha}) q^n \equiv 4 \ell_1 \ell_4 \pmod{8}$. -/
theorem theorem_4_7_i_diag_repaired (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-1) = -1) :
    SeriesCongMod 8
      (PowerSeries.mk fun n ↦ sCoeff (24 * p ^ (2 * α) * n + 5 * p ^ (2 * α)))
      (4 • (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ)) := by
  have hind := induct_ell_ell hp hp5 one_ne_zero (NeZero.ne 4) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    (by simpa using legendreSym_neg_four_of_neg_one hp hp5 hleg) s_twentyFour_add_five_base α
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  rw [C_four_mul, smul_mul_assoc] at hind
  simpa only [show ∀ n, 24 * p ^ (2 * α) * n + 5 + 24 * (1 + 4) * (p ^ (2 * α) - 1) / 24 =
      24 * p ^ (2 * α) * n + 5 * p ^ (2 * α) from fun n ↦ by omega] using hind

/-- Repaired off-diagonal vanishing modulo $8$ for $s(n)$ (corrected `\eqref{40}`): for all
$\alpha \ge 0$, every prime $p \ge 5$ with $\left(\frac{-1}{p}\right) = -1$, $1 \le j \le p - 1$,
and $n \in \mathbb{N}$,
$s(24 p^{2\alpha+2} n + 24 p^{2\alpha+1} j + 5 p^{2\alpha+2}) \equiv 0 \pmod{8}$. -/
theorem theorem_4_7_i_off_repaired (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-1) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    sCoeff (24 * p ^ (2 * α + 2) * n + 24 * p ^ (2 * α + 1) * j + 5 * p ^ (2 * α + 2)) ≡
      0 [ZMOD 8] := by
  have hind := induct_ell_ell_coeff_zero hp hp5 one_ne_zero (NeZero.ne 4)
    (Or.inr (Or.inr ⟨rfl, rfl⟩))
    (by simpa using legendreSym_neg_four_of_neg_one hp hp5 hleg)
    s_twentyFour_add_five_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 24 * p ^ (2 * α + 2) * n + 24 * p ^ (2 * α + 1) * j + 5 +
        24 * (1 + 4) * (p ^ (2 * α + 2) - 1) / 24 =
      24 * p ^ (2 * α + 2) * n + 24 * p ^ (2 * α + 1) * j + 5 * p ^ (2 * α + 2) := by omega
  rwa [hidx] at hind

private lemma s_twentyFour_add_eleven_base :
    SeriesCongMod 8 (PowerSeries.mk fun n ↦ sCoeff (24 * n + 11))
      (C 4 * ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have h12_11 := dissect_twelve_eleven_sSeries_congr_eight
  have h21 :
      SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) 1 := by
    have ha : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ) (ell 1 one_ne_zero ℤ ^ 2) := by
      simpa using ell_two_mul_pow_congr_two 1 one_ne_zero 1
    have hm := ha.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)))
    rwa [Ring.mul_inverse_cancel _ (hu1.pow 2)] at hm
  have hpsi3 : SeriesCongMod 2 (ell 3 (NeZero.ne 3) ℤ ^ 3)
      (expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) :=
    (ramanujanPsi_expand_congr_two 3 (NeZero.ne 3)).symm
  have hprod2 : SeriesCongMod 2
      (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ ^ 3 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2))
      (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) := by
    have hfac : ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ ^ 3 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) =
        ell 2 (NeZero.ne 2) ℤ *
          (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) *
          ell 3 (NeZero.ne 3) ℤ ^ 3 := by ring
    rw [hfac]
    have hm := ((SeriesCongMod.refl 2 (ell 2 (NeZero.ne 2) ℤ)).mul h21).mul hpsi3
    rwa [mul_one] at hm
  have hexp : ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 3 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) =
      expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ ^ 3 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) := by
    rw [map_mul, map_mul,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 2,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl 3,
      expand_inv_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 2]
  have hd := h12_11.dissect 2 0
  rw [dissect_comp, dissect_nsmul, hexp, dissect_expand_zero, dissect_eq_mk_sCoeff] at hd
  have h8 := hd.trans ((hprod2.nsmul_left 4).of_dvd_mod (by decide : (8 : ℤ) ∣ 4 * 2))
  simpa only [show ∀ n, 12 * 2 * n + (12 * 0 + 11) = 24 * n + 11 from fun n ↦ by omega,
    C_four_mul, smul_mul_assoc] using h8

/-- Diagonal congruence modulo $8$ for $s(n)$ (`\eqref{41}`): for all $\alpha \ge 0$ and every
prime $p \ge 5$ with $\left(\frac{-2}{p}\right) = -1$,
$\sum_{n=0}^{\infty} s(24 p^{2\alpha} n + 11 p^{2\alpha}) q^n \equiv
4 \ell_2 \psi(q^3) \pmod{8}$. -/
theorem theorem_4_7_ii_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-2) = -1) :
    SeriesCongMod 8
      (PowerSeries.mk fun n ↦ sCoeff (24 * p ^ (2 * α) * n + 11 * p ^ (2 * α)))
      (4 • (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
  have hind := induct_ell_psi hp hp5 (NeZero.ne 2) (NeZero.ne 3)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simpa using hleg) s_twentyFour_add_eleven_base α
  have hsgn := seriesCongMod_two_mul_units_pow 4 (cuiGuPivot p).negOnePow α
    (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))
  have hcomb : SeriesCongMod 8
      (PowerSeries.mk fun n ↦
        sCoeff (24 * p ^ (2 * α) * n + 11 + 24 * (2 + 3 * 3) * (p ^ (2 * α) - 1) / 24))
      (4 • (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
    refine hind.trans ?_
    simpa only [mul_assoc, Nat.cast_ofNat, show (2 : ℤ) * 4 = 8 by norm_num] using hsgn
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  have hidx : ∀ n, 24 * p ^ (2 * α) * n + 11 + 24 * (2 + 3 * 3) * (p ^ (2 * α) - 1) / 24 =
      24 * p ^ (2 * α) * n + 11 * p ^ (2 * α) := fun n ↦ by omega
  simpa only [hidx] using hcomb

/-- Off-diagonal vanishing modulo $8$ for $s(n)$ (`\eqref{42}`): for all $\alpha \ge 0$, every
prime $p \ge 5$ with $\left(\frac{-2}{p}\right) = -1$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$s(24 p^{2\alpha+2} n + 24 p^{2\alpha+1} j + 11 p^{2\alpha+2}) \equiv 0 \pmod{8}$. -/
theorem theorem_4_7_ii_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-2) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    sCoeff (24 * p ^ (2 * α + 2) * n + 24 * p ^ (2 * α + 1) * j + 11 * p ^ (2 * α + 2)) ≡
      0 [ZMOD 8] := by
  have hind := induct_ell_psi_coeff_zero hp hp5 (NeZero.ne 2) (NeZero.ne 3)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simpa using hleg)
    s_twentyFour_add_eleven_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 24 * p ^ (2 * α + 2) * n + 24 * p ^ (2 * α + 1) * j + 11 +
        24 * (2 + 3 * 3) * (p ^ (2 * α + 2) - 1) / 24 =
      24 * p ^ (2 * α + 2) * n + 24 * p ^ (2 * α + 1) * j + 11 * p ^ (2 * α + 2) := by omega
  rwa [hidx] at hind

private lemma s_twentyFour_add_seven_base :
    SeriesCongMod 16 (PowerSeries.mk fun n ↦ sCoeff (24 * n + 7))
      (C 8 * ell 1 one_ne_zero ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hd := dissect_twelve_seven_sSeries_congr_sixteen.dissect 2 0
  have hexp0 : ell 4 (NeZero.ne 4) ℤ ^ 5 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ) =
      expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ ^ 5 * ell 3 (NeZero.ne 3) ℤ ^ 2 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 3) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) := by
    rw [map_mul, map_mul, map_mul,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 5,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl 2,
      expand_inv_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 3,
      expand_ringInverse_unit (NeZero.ne 2) hu6,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl ℤ]
  have hexp1 : ell 4 (NeZero.ne 4) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 3 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
      expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 3 *
        Ring.inverse (ell 1 one_ne_zero ℤ)) := by
    rw [map_mul, map_mul,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl 3,
      expand_ringInverse_unit (NeZero.ne 2) hu1,
      expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ]
  rw [dissect_comp, dissect_add, dissect_nsmul, dissect_nsmul, hexp0, hexp1,
    dissect_expand_zero, dissect_two_zero_X_mul_expand_two, smul_zero, add_zero,
    dissect_eq_mk_sCoeff] at hd
  have h24 : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4))
      1 := by
    have ha : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 2) (ell 1 one_ne_zero ℤ ^ 4) := by
      simpa using ell_two_mul_pow_congr_two 1 one_ne_zero 2
    have hm := ha.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)))
    rwa [Ring.mul_inverse_cancel _ (hu1.pow 4)] at hm
  have h36 : SeriesCongMod 2 (ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ))
      1 := by
    have hinv : SeriesCongMod 2 (Ring.inverse (ell 6 (NeZero.ne 6) ℤ))
        (Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2)) := by
      refine SeriesCongMod.ringInverse (isUnit_ell 6 (NeZero.ne 6) ℤ) (hu3.pow 2) ?_
      simpa using ell_two_mul_pow_congr_two 3 (NeZero.ne 3) 1
    have hm := (SeriesCongMod.refl 2 (ell 3 (NeZero.ne 3) ℤ ^ 2)).mul hinv
    rwa [Ring.mul_inverse_cancel _ (hu3.pow 2)] at hm
  have hpsi2 : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 3)
      (expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) :=
    (ramanujanPsi_expand_congr_two 2 (NeZero.ne 2)).symm
  have hprod2 : SeriesCongMod 2
      (ell 2 (NeZero.ne 2) ℤ ^ 5 * ell 3 (NeZero.ne 3) ℤ ^ 2 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 3) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ))
      (ell 1 one_ne_zero ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) := by
    have h13 : ell 1 one_ne_zero ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) =
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 3) := by
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_ge hu1 (by decide : 1 ≤ 4)
    have hfac : ell 2 (NeZero.ne 2) ℤ ^ 5 * ell 3 (NeZero.ne 3) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 3) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) =
        ell 1 one_ne_zero ℤ *
          (ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)) *
          (ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) *
          ell 2 (NeZero.ne 2) ℤ ^ 3 := by
      calc _ = ell 2 (NeZero.ne 2) ℤ ^ 2 *
            (ell 1 one_ne_zero ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)) *
            (ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) *
            ell 2 (NeZero.ne 2) ℤ ^ 3 := by rw [h13]; ring
        _ = _ := by ring
    rw [hfac]
    have hm := (((SeriesCongMod.refl 2 (ell 1 one_ne_zero ℤ)).mul h24).mul h36).mul hpsi2
    rwa [mul_one, mul_one] at hm
  have h16 := hd.trans ((hprod2.nsmul_left 8).of_dvd_mod (by decide : (16 : ℤ) ∣ 8 * 2))
  simpa only [show ∀ n, 12 * 2 * n + (12 * 0 + 7) = 24 * n + 7 from fun n ↦ by omega,
    C_eight_mul, smul_mul_assoc] using h16

/-- Diagonal congruence modulo $16$ for $s(n)$ (`\eqref{43}`): for all $\alpha \ge 0$ and every
prime $p \ge 5$ with $\left(\frac{-6}{p}\right) = -1$,
$\sum_{n=0}^{\infty} s(24 p^{2\alpha} n + 7 p^{2\alpha}) q^n \equiv
8 \ell_1 \psi(q^2) \pmod{16}$. -/
theorem theorem_4_7_iii_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-6) = -1) :
    SeriesCongMod 16
      (PowerSeries.mk fun n ↦ sCoeff (24 * p ^ (2 * α) * n + 7 * p ^ (2 * α)))
      (8 • (ell 1 one_ne_zero ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ))) := by
  have hind := induct_ell_psi hp hp5 one_ne_zero (NeZero.ne 2)
    (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (by simpa using hleg) s_twentyFour_add_seven_base α
  have hsgn := seriesCongMod_two_mul_units_pow 8 (cuiGuPivot p).negOnePow α
    (ell 1 one_ne_zero ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ))
  have hcomb : SeriesCongMod 16
      (PowerSeries.mk fun n ↦
        sCoeff (24 * p ^ (2 * α) * n + 7 + 24 * (1 + 3 * 2) * (p ^ (2 * α) - 1) / 24))
      (8 • (ell 1 one_ne_zero ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ))) := by
    refine hind.trans ?_
    simpa only [mul_assoc, Nat.cast_ofNat, show (2 : ℤ) * 8 = 16 by norm_num] using hsgn
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  have hidx : ∀ n, 24 * p ^ (2 * α) * n + 7 + 24 * (1 + 3 * 2) * (p ^ (2 * α) - 1) / 24 =
      24 * p ^ (2 * α) * n + 7 * p ^ (2 * α) := fun n ↦ by omega
  simpa only [hidx] using hcomb

/-- Off-diagonal vanishing modulo $16$ for $s(n)$ (`\eqref{44}`): for all $\alpha \ge 0$, every
prime $p \ge 5$ with $\left(\frac{-6}{p}\right) = -1$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$s(24 p^{2\alpha+2} n + 24 p^{2\alpha+1} j + 7 p^{2\alpha+2}) \equiv 0 \pmod{16}$. -/
theorem theorem_4_7_iii_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-6) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    sCoeff (24 * p ^ (2 * α + 2) * n + 24 * p ^ (2 * α + 1) * j + 7 * p ^ (2 * α + 2)) ≡
      0 [ZMOD 16] := by
  have hind := induct_ell_psi_coeff_zero hp hp5 one_ne_zero (NeZero.ne 2)
    (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (by simpa using hleg)
    s_twentyFour_add_seven_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 24 * p ^ (2 * α + 2) * n + 24 * p ^ (2 * α + 1) * j + 7 +
        24 * (1 + 3 * 2) * (p ^ (2 * α + 2) - 1) / 24 =
      24 * p ^ (2 * α + 2) * n + 24 * p ^ (2 * α + 1) * j + 7 * p ^ (2 * α + 2) := by omega
  rwa [hidx] at hind

private lemma s_twentyFour_add_nineteen_base :
    SeriesCongMod 16 (PowerSeries.mk fun n ↦ sCoeff (24 * n + 19))
      (C 8 * ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hd := dissect_twelve_seven_sSeries_congr_sixteen.dissect 2 1
  have hexp0 : ell 4 (NeZero.ne 4) ℤ ^ 5 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ) =
      expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ ^ 5 * ell 3 (NeZero.ne 3) ℤ ^ 2 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 3) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) := by
    rw [map_mul, map_mul, map_mul,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 5,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl 2,
      expand_inv_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 3,
      expand_ringInverse_unit (NeZero.ne 2) hu6,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl ℤ]
  have hexp1 : ell 4 (NeZero.ne 4) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 3 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
      expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 3 *
        Ring.inverse (ell 1 one_ne_zero ℤ)) := by
    rw [map_mul, map_mul,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl 3,
      expand_ringInverse_unit (NeZero.ne 2) hu1,
      expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ]
  rw [dissect_comp, dissect_add, dissect_nsmul, dissect_nsmul, hexp0, hexp1,
    dissect_expand_of_pos_of_lt (NeZero.ne 2) (by decide) (by decide), smul_zero, zero_add,
    ← pow_one (X : ℤ⟦X⟧), dissect_X_pow_mul, dissect_expand_zero, dissect_eq_mk_sCoeff] at hd
  have h21 :
      SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) 1 := by
    have ha : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ) (ell 1 one_ne_zero ℤ ^ 2) := by
      simpa using ell_two_mul_pow_congr_two 1 one_ne_zero 1
    have hm := ha.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)))
    rwa [Ring.mul_inverse_cancel _ (hu1.pow 2)] at hm
  have hpsi6 : SeriesCongMod 2 (ell 6 (NeZero.ne 6) ℤ ^ 3)
      (expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)) :=
    (ramanujanPsi_expand_congr_two 6 (NeZero.ne 6)).symm
  have hprod2 : SeriesCongMod 2
      (ell 2 (NeZero.ne 2) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ))
      (ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)) := by
    have h12 : ell 1 one_ne_zero ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) =
        Ring.inverse (ell 1 one_ne_zero ℤ) := by
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_ge hu1 (by decide : 1 ≤ 2)
    have hfac : ell 2 (NeZero.ne 2) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 3 *
          Ring.inverse (ell 1 one_ne_zero ℤ) =
        ell 1 one_ne_zero ℤ *
          (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) *
          ell 6 (NeZero.ne 6) ℤ ^ 3 := by
      calc _ = ell 2 (NeZero.ne 2) ℤ *
            (ell 1 one_ne_zero ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) *
            ell 6 (NeZero.ne 6) ℤ ^ 3 := by rw [h12]; ring
        _ = _ := by ring
    rw [hfac]
    have hm := ((SeriesCongMod.refl 2 (ell 1 one_ne_zero ℤ)).mul h21).mul hpsi6
    rwa [mul_one] at hm
  have h16 := hd.trans ((hprod2.nsmul_left 8).of_dvd_mod (by decide : (16 : ℤ) ∣ 8 * 2))
  simpa only [show ∀ n, 12 * 2 * n + (12 * 1 + 7) = 24 * n + 19 from fun n ↦ by omega,
    C_eight_mul, smul_mul_assoc] using h16

/-- Diagonal congruence modulo $16$ for $s(n)$ (`\eqref{45}`): for all $\alpha \ge 0$ and every
prime $p \ge 5$ with $\left(\frac{-18}{p}\right) = -1$,
$\sum_{n=0}^{\infty} s(24 p^{2\alpha} n + 19 p^{2\alpha}) q^n \equiv
8 \ell_1 \psi(q^6) \pmod{16}$. -/
theorem theorem_4_7_iv_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-18) = -1) :
    SeriesCongMod 16
      (PowerSeries.mk fun n ↦ sCoeff (24 * p ^ (2 * α) * n + 19 * p ^ (2 * α)))
      (8 • (ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ))) := by
  have hind := induct_ell_psi hp hp5 one_ne_zero (NeZero.ne 6)
    (Or.inl ⟨rfl, rfl, rfl⟩) (by simpa using hleg) s_twentyFour_add_nineteen_base α
  have hsgn := seriesCongMod_two_mul_units_pow 8 (cuiGuPivot p).negOnePow α
    (ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ))
  have hcomb : SeriesCongMod 16
      (PowerSeries.mk fun n ↦
        sCoeff (24 * p ^ (2 * α) * n + 19 + 24 * (1 + 3 * 6) * (p ^ (2 * α) - 1) / 24))
      (8 • (ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ))) := by
    refine hind.trans ?_
    simpa only [mul_assoc, Nat.cast_ofNat, show (2 : ℤ) * 8 = 16 by norm_num] using hsgn
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  have hidx : ∀ n, 24 * p ^ (2 * α) * n + 19 + 24 * (1 + 3 * 6) * (p ^ (2 * α) - 1) / 24 =
      24 * p ^ (2 * α) * n + 19 * p ^ (2 * α) := fun n ↦ by omega
  simpa only [hidx] using hcomb

/-- Off-diagonal vanishing modulo $16$ for $s(n)$ (`\eqref{46}`): for all $\alpha \ge 0$, every
prime $p \ge 5$ with $\left(\frac{-18}{p}\right) = -1$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$s(24 p^{2\alpha+2} n + 24 p^{2\alpha+1} j + 19 p^{2\alpha+2}) \equiv 0 \pmod{16}$. -/
theorem theorem_4_7_iv_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-18) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    sCoeff (24 * p ^ (2 * α + 2) * n + 24 * p ^ (2 * α + 1) * j + 19 * p ^ (2 * α + 2)) ≡
      0 [ZMOD 16] := by
  have hind := induct_ell_psi_coeff_zero hp hp5 one_ne_zero (NeZero.ne 6)
    (Or.inl ⟨rfl, rfl, rfl⟩) (by simpa using hleg)
    s_twentyFour_add_nineteen_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 24 * p ^ (2 * α + 2) * n + 24 * p ^ (2 * α + 1) * j + 19 +
        24 * (1 + 3 * 6) * (p ^ (2 * α + 2) - 1) / 24 =
      24 * p ^ (2 * α + 2) * n + 24 * p ^ (2 * α + 1) * j + 19 * p ^ (2 * α + 2) := by omega
  rwa [hidx] at hind

end Theorem47

end Papers.arxiv_2507_10020
