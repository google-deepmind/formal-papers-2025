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
public import Papers.arxiv_2507_10020.CuiGuInduction

/-!
# Infinite Families of Congruences for $G_2(q)$, $H(q)$, and $T(q)$ (`arXiv:2507.10020`)

Infinite families of congruences modulo powers of $2$ for the generating series coefficients
$g_2(n)$ (Section 3, Theorem 3.2), $h(n)$ (Section 4, Theorem 4.2), and $t(n)$ (Section 4,
Theorem 4.3) of Sabi Biswas and Nipen Saikia, *Some New Congruences and Partition-Theoretic
Interpretations for the Coefficients of Some Rogers-Ramanujan Type Identities* (`arXiv:2507.10020`),
proved under standard Lean axioms:

* `theorem_3_2_i_diag` (`\eqref{a29}`), `theorem_3_2_i_off` (`\eqref{a30}`),
  `theorem_3_2_ii_diag` (`\eqref{a31}`), `theorem_3_2_ii_off` (`\eqref{32}`).
* `theorem_4_2_i_diag` (`\eqref{a34}`), `theorem_4_2_i_off` (`\eqref{a35}`),
  `theorem_4_2_ii_diag` (`\eqref{a36}`), `theorem_4_2_ii_off` (`\eqref{a37}`),
  `theorem_4_2_iii_diag` (`\eqref{a38}`), `theorem_4_2_iii_off` (`\eqref{a39}`),
  `theorem_4_2_iv_diag` (`\eqref{2}`), `theorem_4_2_iv_off` (`\eqref{3}`).
* `theorem_4_3_i_diag` (`\eqref{4}`), `theorem_4_3_i_off` (`\eqref{5}`),
  `theorem_4_3_ii_diag` (`\eqref{6}`), `theorem_4_3_ii_off` (`\eqref{7}`),
  `theorem_4_3_iii_diag` (`\eqref{8}`), `theorem_4_3_iii_off` (`\eqref{9}`).

## Source correspondence

Section 3 (`Theorem~\ref{thm1}`, `\eqref{a29}`–`\eqref{32}`) and Section 4 (`Theorem~\ref{thm4}`–
`Theorem 4.3`, `\eqref{a34}`–`\eqref{9}`) of
`Rogers-Ramanujan-identities.tex` (`arXiv:2507.10020`).

-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_10020

attribute [local irreducible] ell

/-! ### Private Helpers -/

section Helpers

private lemma dissect_comp (a r b s : ℕ) (f : ℤ⟦X⟧) :
    dissect a r (dissect b s f) = dissect (b * a) (b * r + s) f := by
  ext n; simp only [coeff_dissect]; congr 1; ring

private lemma dissect_eq_mk_gCoeff (m r : ℕ) :
    dissect m r (gSeries 2 (NeZero.ne 2)) =
      PowerSeries.mk fun n ↦ gCoeff 2 (NeZero.ne 2) (m * n + r) := by
  ext n; simp [gCoeff_def]

private lemma dissect_eq_mk_hCoeff (m r : ℕ) :
    dissect m r hSeries = PowerSeries.mk fun n ↦ hCoeff (m * n + r) := by
  ext n; simp [hCoeff_def]

private lemma dissect_eq_mk_tCoeff (m r : ℕ) :
    dissect m r tSeries = PowerSeries.mk fun n ↦ tCoeff (m * n + r) := by
  ext n; simp [tCoeff_def]

private lemma C_two_mul (f : ℤ⟦X⟧) : C 2 * f = 2 • f := by
  rw [map_ofNat, two_nsmul, two_mul]

private lemma C_four_mul (f : ℤ⟦X⟧) : C 4 * f = 4 • f := by
  simp only [nsmul_eq_mul, Nat.cast_ofNat, map_ofNat]

private lemma C_one_mul (f : ℤ⟦X⟧) : C 1 * f = f := by
  rw [map_one, one_mul]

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

private lemma prime_pow_sub_one_mul_div_8 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (α : ℕ) :
    ∃ q : ℕ, p ^ (2 * α) = 8 * q + 1 := by
  obtain ⟨q, hq⟩ := prime_sq_sub_one_dvd_pow_sub_one hp
    (eight_dvd_prime_sq_sub_one hp (by omega)) α
  have hp1 : 1 ≤ p ^ (2 * α) := Nat.one_le_pow _ _ hp.pos
  exact ⟨q, by omega⟩

end Helpers

/-! ### Section 3: Theorem 3.2 (`G_2(q)`) -/

section Theorem32

private lemma g2_sixteen_add_two_base :
    SeriesCongMod 4 (PowerSeries.mk fun n ↦ gCoeff 2 (NeZero.ne 2) (16 * n + 2))
      (C 2 * ramanujanPsi ℤ) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have h82 : SeriesCongMod 4 (dissect 8 2 (gSeries 2 (NeZero.ne 2)))
      (2 • expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) := by
    have hinv : SeriesCongMod 2 (Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2))
        (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 4)) := by
      simpa using ell_inv_pow_congr_two 2 (NeZero.ne 2) 2
    have hprod2 : SeriesCongMod 2
        (ell 2 (NeZero.ne 2) ℤ ^ 7 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2))
        (expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) := by
      have hm := (SeriesCongMod.refl 2 (ell 2 (NeZero.ne 2) ℤ ^ 7)).mul hinv
      have hs : ell 2 (NeZero.ne 2) ℤ ^ 7 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 4) =
          ell 2 (NeZero.ne 2) ℤ ^ 3 := by
        simpa only [Nat.reduceSubDiff] using unit_pow_mul_inv_le hu2 (by decide : 4 ≤ 7)
      rw [hs] at hm
      exact hm.trans (ramanujanPsi_expand_congr_two 2 (NeZero.ne 2)).symm
    have h6_eq_2 : SeriesCongMod 4
        (6 • (ell 2 (NeZero.ne 2) ℤ ^ 7 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)))
        (2 • (ell 2 (NeZero.ne 2) ℤ ^ 7 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2))) := fun n ↦ by
      rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, Int.modEq_iff_dvd]
      exact ⟨-(ell 2 (NeZero.ne 2) ℤ ^ 7 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)).coeff n,
        by ring⟩
    have hraw := dissect_two_zero_dissect_two_one_dissect_two_zero_gSeries_two
    rw [dissect_comp, dissect_comp] at hraw
    exact (hraw.trans h6_eq_2).trans
      ((hprod2.nsmul_left 2).of_dvd_mod (by decide : (4 : ℤ) ∣ 2 * 2))
  have hd := h82.dissect 2 0
  rw [dissect_comp, dissect_nsmul, dissect_expand_zero, dissect_eq_mk_gCoeff] at hd
  have hidx : ∀ n, 8 * 2 * n + (8 * 0 + 2) = 16 * n + 2 := fun n ↦ by omega
  simpa only [hidx, C_two_mul] using hd

/-- Diagonal congruence modulo $4$ for $g_2(n)$ (`\eqref{a29}`): for all $\alpha \ge 0$ and every
prime $p \ge 3$,
$\sum_{n=0}^{\infty} g_2(16 p^{2\alpha} n + 2 p^{2\alpha}) q^n \equiv 2 \psi(q) \pmod{4}$. -/
theorem theorem_3_2_i_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    SeriesCongMod 4
      (PowerSeries.mk fun n ↦
        gCoeff 2 (NeZero.ne 2) (16 * p ^ (2 * α) * n + 2 * p ^ (2 * α)))
      (2 • ramanujanPsi ℤ) := by
  have hind := induct_psi_single hp (by omega) g2_sixteen_add_two_base α
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_8 hp hp3 α
  have hidx : ∀ n, 16 * p ^ (2 * α) * n + 2 + 16 * (p ^ (2 * α) - 1) / 8 =
      16 * p ^ (2 * α) * n + 2 * p ^ (2 * α) := fun n ↦ by omega
  simpa only [hidx, C_two_mul] using hind

/-- Off-diagonal vanishing modulo $4$ for $g_2(n)$ (`\eqref{a30}`): for all $\alpha \ge 0$, every
prime $p \ge 3$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$g_2(16 p^{2\alpha+2} n + 16 p^{2\alpha+1} j + 2 p^{2\alpha+2}) \equiv 0 \pmod{4}$. -/
theorem theorem_3_2_i_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    gCoeff 2 (NeZero.ne 2)
        (16 * p ^ (2 * α + 2) * n + 16 * p ^ (2 * α + 1) * j + 2 * p ^ (2 * α + 2)) ≡
      0 [ZMOD 4] := by
  have hind := induct_psi_single_coeff_zero hp (by omega) g2_sixteen_add_two_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_8 hp hp3 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 16 * p ^ (2 * α + 2) * n + 16 * p ^ (2 * α + 1) * j + 2 +
        16 * (p ^ (2 * α + 2) - 1) / 8 =
      16 * p ^ (2 * α + 2) * n + 16 * p ^ (2 * α + 1) * j + 2 * p ^ (2 * α + 2) := by omega
  rwa [hidx] at hind

private lemma g2_eight_add_three_base :
    SeriesCongMod 8 (PowerSeries.mk fun n ↦ gCoeff 2 (NeZero.ne 2) (8 * n + 3))
      (C 4 * ell 1 one_ne_zero ℤ * ell 8 (NeZero.ne 8) ℤ) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have h43 : SeriesCongMod 8 (dissect 4 3 (gSeries 2 (NeZero.ne 2)))
      (4 • expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ * ell 8 (NeZero.ne 8) ℤ)) := by
    have h11 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ ^ 11) (ell 2 (NeZero.ne 2) ℤ ^ 22) := by
      simpa using ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 11
    have h8 : SeriesCongMod 2 (Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2))
        (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 8)) := by
      have ha : SeriesCongMod 2 (Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2))
          (Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 4)) := by
        simpa using ell_inv_pow_congr_two 4 (NeZero.ne 4) 2
      have hb : SeriesCongMod 2 (Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 4))
          (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 8)) := by
        simpa using ell_inv_pow_congr_two 2 (NeZero.ne 2) 4
      exact ha.trans hb
    have h29 : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 9)
        (expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ * ell 8 (NeZero.ne 8) ℤ)) := by
      have ha : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 8) (ell 16 (NeZero.ne 16) ℤ) := by
        have h24 : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 8) (ell 4 (NeZero.ne 4) ℤ ^ 4) := by
          simpa using (ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 4).symm
        have h48 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ ^ 4) (ell 8 (NeZero.ne 8) ℤ ^ 2) := by
          simpa using (ell_two_mul_pow_congr_two 4 (NeZero.ne 4) 2).symm
        have h816 : SeriesCongMod 2 (ell 8 (NeZero.ne 8) ℤ ^ 2) (ell 16 (NeZero.ne 16) ℤ) := by
          simpa using (ell_two_mul_pow_congr_two 8 (NeZero.ne 8) 1).symm
        exact (h24.trans h48).trans h816
      have hm := (SeriesCongMod.refl 2 (ell 2 (NeZero.ne 2) ℤ)).mul ha
      have hL : ell 2 (NeZero.ne 2) ℤ * ell 2 (NeZero.ne 2) ℤ ^ 8 =
          ell 2 (NeZero.ne 2) ℤ ^ 9 := by ring
      have hR : expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ * ell 8 (NeZero.ne 8) ℤ) =
          ell 2 (NeZero.ne 2) ℤ * ell 16 (NeZero.ne 16) ℤ := by
        rw [map_mul, expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ,
          expand_ell_to (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl ℤ]
      rwa [hL, ← hR] at hm
    have hm := (h11.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5)))).mul h8
    have hs : ell 2 (NeZero.ne 2) ℤ ^ 22 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 5) *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 8) = ell 2 (NeZero.ne 2) ℤ ^ 9 := by
      rw [mul_assoc, unit_inv_mul_inv hu2 5 8]
      simpa only [Nat.reduceSubDiff] using unit_pow_mul_inv_le hu2 (by decide : 13 ≤ 22)
    rw [hs] at hm
    have hraw := dissect_two_one_dissect_two_one_gSeries_two
    rw [dissect_comp] at hraw
    exact hraw.trans (((hm.trans h29).nsmul_left 4).of_dvd_mod (by decide : (8 : ℤ) ∣ 4 * 2))
  have hd := h43.dissect 2 0
  rw [dissect_comp, dissect_nsmul, dissect_expand_zero, dissect_eq_mk_gCoeff] at hd
  rw [C_four_mul, smul_mul_assoc]
  simpa only [show ∀ n, 4 * 2 * n + (4 * 0 + 3) = 8 * n + 3 from fun n ↦ by omega] using hd

/-- Diagonal congruence modulo $8$ for $g_2(n)$ (`\eqref{a31}`): for all $\alpha \ge 0$ and every
prime $p \ge 5$ with $\left(\frac{-8}{p}\right) = -1$,
$\sum_{n=0}^{\infty} g_2(8 p^{2\alpha} n + 3 p^{2\alpha}) q^n \equiv 4 \ell_1 \ell_8 \pmod{8}$. -/
theorem theorem_3_2_ii_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-8) = -1) :
    SeriesCongMod 8
      (PowerSeries.mk fun n ↦
        gCoeff 2 (NeZero.ne 2) (8 * p ^ (2 * α) * n + 3 * p ^ (2 * α)))
      (4 • (ell 1 one_ne_zero ℤ * ell 8 (NeZero.ne 8) ℤ)) := by
  have hind := induct_ell_ell hp hp5 one_ne_zero (NeZero.ne 8) (Or.inl ⟨rfl, rfl⟩)
    (by simpa using hleg) g2_eight_add_three_base α
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  rw [C_four_mul, smul_mul_assoc] at hind
  simpa only [show ∀ n, 8 * p ^ (2 * α) * n + 3 + 8 * (1 + 8) * (p ^ (2 * α) - 1) / 24 =
      8 * p ^ (2 * α) * n + 3 * p ^ (2 * α) from fun n ↦ by omega] using hind

/-- Off-diagonal vanishing modulo $8$ for $g_2(n)$ (`\eqref{32}`): for all $\alpha \ge 0$, every
prime $p \ge 5$ with $\left(\frac{-8}{p}\right) = -1$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$g_2(8 p^{2\alpha+2} n + 8 p^{2\alpha+1} j + 3 p^{2\alpha+2}) \equiv 0 \pmod{8}$. -/
theorem theorem_3_2_ii_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-8) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    gCoeff 2 (NeZero.ne 2)
        (8 * p ^ (2 * α + 2) * n + 8 * p ^ (2 * α + 1) * j + 3 * p ^ (2 * α + 2)) ≡
      0 [ZMOD 8] := by
  have hind := induct_ell_ell_coeff_zero hp hp5 one_ne_zero (NeZero.ne 8) (Or.inl ⟨rfl, rfl⟩)
    (by simpa using hleg) g2_eight_add_three_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 8 * p ^ (2 * α + 2) * n + 8 * p ^ (2 * α + 1) * j + 3 +
        8 * (1 + 8) * (p ^ (2 * α + 2) - 1) / 24 =
      8 * p ^ (2 * α + 2) * n + 8 * p ^ (2 * α + 1) * j + 3 * p ^ (2 * α + 2) := by omega
  rwa [hidx] at hind

end Theorem32

/-! ### Section 4: Theorem 4.2 (`H(q)`) -/

section Theorem42

private lemma h_four_add_zero_base :
    SeriesCongMod 4 (PowerSeries.mk fun n ↦ hCoeff (4 * n + 0))
      (C 1 * ell 1 one_ne_zero ℤ * ell 2 (NeZero.ne 2) ℤ) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have h20 : SeriesCongMod 4 (dissect 2 0 hSeries)
      (expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ * ell 2 (NeZero.ne 2) ℤ)) := by
    rw [dissect_two_zero_hSeries]
    have h1 : SeriesCongMod 4 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 4))
        (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) :=
      (ell_inv_pow_congr_four 1 one_ne_zero 1).symm
    have h8 : SeriesCongMod 4 (Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2))
        (Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 4)) := by
      simpa using ell_inv_pow_congr_four 4 (NeZero.ne 4) 1
    have hm1 := (((SeriesCongMod.refl 4 (ell 4 (NeZero.ne 4) ℤ ^ 7)).mul h1).mul
      (SeriesCongMod.refl 4 (Ring.inverse (ell 2 (NeZero.ne 2) ℤ)))).mul h8
    have h47 : ell 4 (NeZero.ne 4) ℤ ^ 7 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 4) =
        ell 4 (NeZero.ne 4) ℤ * ell 4 (NeZero.ne 4) ℤ ^ 2 := by
      calc _ = ell 4 (NeZero.ne 4) ℤ ^ 7 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 4) := rfl
        _ = ell 4 (NeZero.ne 4) ℤ ^ 3 := unit_pow_mul_inv_le hu4 (by decide : 4 ≤ 7)
        _ = _ := by ring
    have h23 : Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3) := unit_inv_mul_inv_one hu2 2
    have hL : ell 4 (NeZero.ne 4) ℤ ^ 7 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 4) =
        ell 4 (NeZero.ne 4) ℤ *
          (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3)) := by
      calc _ = (ell 4 (NeZero.ne 4) ℤ ^ 7 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 4)) *
              (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
                Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) := by ring
        _ = _ := by rw [h47, h23]; ring
    rw [hL] at hm1
    have h42 : SeriesCongMod 4 (ell 4 (NeZero.ne 4) ℤ ^ 2) (ell 2 (NeZero.ne 2) ℤ ^ 4) := by
      simpa using ell_two_mul_pow_congr_four 2 (NeZero.ne 2) 1
    have hm2 := (SeriesCongMod.refl 4 (ell 4 (NeZero.ne 4) ℤ)).mul
      (h42.mul (SeriesCongMod.refl 4 (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3))))
    have h243 : ell 2 (NeZero.ne 2) ℤ ^ 4 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 3) =
        ell 2 (NeZero.ne 2) ℤ := by
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_le hu2 (by decide : 3 ≤ 4)
    have hexp : expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ * ell 2 (NeZero.ne 2) ℤ) =
        ell 2 (NeZero.ne 2) ℤ * ell 4 (NeZero.ne 4) ℤ := by
      rw [map_mul, expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ,
        expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ]
    rw [h243, mul_comm (ell 4 (NeZero.ne 4) ℤ) (ell 2 (NeZero.ne 2) ℤ), ← hexp] at hm2
    exact hm1.trans hm2
  have hd := h20.dissect 2 0
  rw [dissect_comp, dissect_expand_zero, dissect_eq_mk_hCoeff] at hd
  rw [C_one_mul]
  simpa only [show ∀ n, 2 * 2 * n + (2 * 0 + 0) = 4 * n + 0 from fun n ↦ by omega] using hd

/-- Diagonal congruence modulo $4$ for $h(n)$ (`\eqref{a34}`): for all $\alpha \ge 0$ and every
prime $p \ge 5$ with $\left(\frac{-2}{p}\right) = -1$,
$\sum_{n=0}^{\infty} h(4 p^{2\alpha} n + (p^{2\alpha} - 1)/2) q^n \equiv \ell_1 \ell_2 \pmod{4}$.
-/
theorem theorem_4_2_i_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-2) = -1) :
    SeriesCongMod 4
      (PowerSeries.mk fun n ↦
        hCoeff (4 * p ^ (2 * α) * n + (p ^ (2 * α) - 1) / 2))
      (ell 1 one_ne_zero ℤ * ell 2 (NeZero.ne 2) ℤ) := by
  have hind := induct_ell_ell hp hp5 one_ne_zero (NeZero.ne 2) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (by simpa using hleg) h_four_add_zero_base α
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  have hidx : ∀ n, 4 * p ^ (2 * α) * n + 0 + 4 * (1 + 2) * (p ^ (2 * α) - 1) / 24 =
      4 * p ^ (2 * α) * n + (p ^ (2 * α) - 1) / 2 := fun n ↦ by omega
  simpa only [hidx, map_one, one_mul] using hind

/-- Off-diagonal vanishing modulo $4$ for $h(n)$ (`\eqref{a35}`): for all $\alpha \ge 0$, every
prime $p \ge 5$ with $\left(\frac{-2}{p}\right) = -1$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$h(4 p^{2\alpha+2} n + 4 p^{2\alpha+1} j + (p^{2\alpha+2} - 1)/2) \equiv 0 \pmod{4}$. -/
theorem theorem_4_2_i_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-2) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    hCoeff (4 * p ^ (2 * α + 2) * n + 4 * p ^ (2 * α + 1) * j + (p ^ (2 * α + 2) - 1) / 2) ≡
      0 [ZMOD 4] := by
  have hind := induct_ell_ell_coeff_zero hp hp5 one_ne_zero (NeZero.ne 2)
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by simpa using hleg) h_four_add_zero_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  have hidx : 4 * p ^ (2 * α + 2) * n + 4 * p ^ (2 * α + 1) * j + 0 +
        4 * (1 + 2) * (p ^ (2 * α + 2) - 1) / 24 =
      4 * p ^ (2 * α + 2) * n + 4 * p ^ (2 * α + 1) * j + (p ^ (2 * α + 2) - 1) / 2 := by omega
  rwa [hidx] at hind

private lemma h_twelve_add_nine_base :
    SeriesCongMod 4 (PowerSeries.mk fun n ↦ hCoeff (12 * n + 9))
      (C 2 * ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu12 := isUnit_ell 12 (NeZero.ne 12) ℤ
  have h63 : SeriesCongMod 4 (dissect 6 3 hSeries)
      (2 • (X * expand 2 (NeZero.ne 2)
        (ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)))) := by
    have h42 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ))
        (ell 2 (NeZero.ne 2) ℤ) := by
      have ha : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ) (ell 2 (NeZero.ne 2) ℤ ^ 2) := by
        simpa using ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 1
      have hm := ha.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 2 (NeZero.ne 2) ℤ)))
      have hs : ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
          ell 2 (NeZero.ne 2) ℤ := by
        simpa only [Nat.reduceSubDiff, pow_one] using
          unit_pow_mul_inv_one hu2 (by decide : 1 ≤ 2)
      rwa [hs] at hm
    have h624 : SeriesCongMod 2
        (ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 24 (NeZero.ne 24) ℤ ^ 2 *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2))
        (expand 12 (NeZero.ne 12) (ramanujanPsi ℤ)) := by
      have ha : SeriesCongMod 2 (ell 6 (NeZero.ne 6) ℤ ^ 2) (ell 12 (NeZero.ne 12) ℤ) := by
        simpa using (ell_two_mul_pow_congr_two 6 (NeZero.ne 6) 1).symm
      have hb : SeriesCongMod 2 (ell 24 (NeZero.ne 24) ℤ ^ 2) (ell 12 (NeZero.ne 12) ℤ ^ 4) := by
        simpa using ell_two_mul_pow_congr_two 12 (NeZero.ne 12) 2
      have hm := (ha.mul hb).mul
        (SeriesCongMod.refl 2 (Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)))
      have hs : ell 12 (NeZero.ne 12) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 4 *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2) = ell 12 (NeZero.ne 12) ℤ ^ 3 := by
        rw [← pow_succ']
        simpa only [Nat.reduceSubDiff] using unit_pow_mul_inv_le hu12 (by decide : 2 ≤ 5)
      rw [hs] at hm
      exact hm.trans (ramanujanPsi_expand_congr_two 12 (NeZero.ne 12)).symm
    have hm := (SeriesCongMod.refl 2 (X : ℤ⟦X⟧)).mul (h42.mul h624)
    have hfac : X * (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
          (ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 24 (NeZero.ne 24) ℤ ^ 2 *
            Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2))) =
        X * (ell 4 (NeZero.ne 4) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 2 *
          ell 24 (NeZero.ne 24) ℤ ^ 2 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)) := by
      ring
    have hexp : X * (ell 2 (NeZero.ne 2) ℤ * expand 12 (NeZero.ne 12) (ramanujanPsi ℤ)) =
        X * expand 2 (NeZero.ne 2)
          (ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)) := by
      rw [map_mul, expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ, ← expand_mul]
    rw [hfac, hexp] at hm
    have hraw := dissect_three_one_dissect_two_one_hSeries
    rw [dissect_comp] at hraw
    exact hraw.trans ((hm.nsmul_left 2).of_dvd_mod (by decide : (4 : ℤ) ∣ 2 * 2))
  have hd := h63.dissect 2 1
  rw [dissect_comp, dissect_nsmul, ← pow_one (X : ℤ⟦X⟧), dissect_X_pow_mul, dissect_expand_zero,
    dissect_eq_mk_hCoeff] at hd
  rw [C_two_mul, smul_mul_assoc]
  simpa only [show ∀ n, 6 * 2 * n + (6 * 1 + 3) = 12 * n + 9 from fun n ↦ by omega] using hd

/-- Diagonal congruence modulo $4$ for $h(n)$ (`\eqref{a36}`): for all $\alpha \ge 0$ and every
prime $p \ge 5$ with $\left(\frac{-18}{p}\right) = -1$,
$\sum_{n=0}^{\infty} h(12 p^{2\alpha} n + (19 p^{2\alpha} - 1)/2) q^n \equiv
2 \ell_1 \psi(q^6) \pmod{4}$. -/
theorem theorem_4_2_ii_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-18) = -1) :
    SeriesCongMod 4
      (PowerSeries.mk fun n ↦
        hCoeff (12 * p ^ (2 * α) * n + (19 * p ^ (2 * α) - 1) / 2))
      (2 • (ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ))) := by
  have hind := induct_ell_psi hp hp5 one_ne_zero (NeZero.ne 6) (Or.inl ⟨rfl, rfl, rfl⟩)
    (by simpa using hleg) h_twelve_add_nine_base α
  have hsgn := seriesCongMod_two_mul_units_pow 2 (cuiGuPivot p).negOnePow α
    (ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ))
  have hcomb : SeriesCongMod 4
      (PowerSeries.mk fun n ↦
        hCoeff (12 * p ^ (2 * α) * n + 9 + 12 * (1 + 3 * 6) * (p ^ (2 * α) - 1) / 24))
      (2 • (ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ))) := by
    refine hind.trans ?_
    simpa only [mul_assoc, Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 by norm_num] using hsgn
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  have hidx : ∀ n, 12 * p ^ (2 * α) * n + 9 + 12 * (1 + 3 * 6) * (p ^ (2 * α) - 1) / 24 =
      12 * p ^ (2 * α) * n + (19 * p ^ (2 * α) - 1) / 2 := fun n ↦ by omega
  simpa only [hidx] using hcomb

/-- Off-diagonal vanishing modulo $4$ for $h(n)$ (`\eqref{a37}`): for all $\alpha \ge 0$, every
prime $p \ge 5$ with $\left(\frac{-18}{p}\right) = -1$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$h(12 p^{2\alpha+2} n + 12 p^{2\alpha+1} j + (19 p^{2\alpha+2} - 1)/2) \equiv 0 \pmod{4}$. -/
theorem theorem_4_2_ii_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-18) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    hCoeff
        (12 * p ^ (2 * α + 2) * n + 12 * p ^ (2 * α + 1) * j + (19 * p ^ (2 * α + 2) - 1) / 2) ≡
      0 [ZMOD 4] := by
  have hind := induct_ell_psi_coeff_zero hp hp5 one_ne_zero (NeZero.ne 6)
    (Or.inl ⟨rfl, rfl, rfl⟩) (by simpa using hleg) h_twelve_add_nine_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 12 * p ^ (2 * α + 2) * n + 12 * p ^ (2 * α + 1) * j + 9 +
        12 * (1 + 3 * 6) * (p ^ (2 * α + 2) - 1) / 24 =
      12 * p ^ (2 * α + 2) * n + 12 * p ^ (2 * α + 1) * j +
        (19 * p ^ (2 * α + 2) - 1) / 2 := by omega
  rwa [hidx] at hind

private lemma h_twelve_add_five_base :
    SeriesCongMod 4 (PowerSeries.mk fun n ↦ hCoeff (12 * n + 5))
      (C 2 * ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) := by
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have h65 : SeriesCongMod 4 (dissect 6 5 hSeries)
      (2 • expand 2 (NeZero.ne 2)
        (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
    have h24 : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 2) (ell 4 (NeZero.ne 4) ℤ) := by
      simpa using (ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 1).symm
    have h126 : SeriesCongMod 2
        (ell 12 (NeZero.ne 12) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ))
        (expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)) := by
      have ha : SeriesCongMod 2 (ell 12 (NeZero.ne 12) ℤ ^ 2) (ell 6 (NeZero.ne 6) ℤ ^ 4) := by
        simpa using ell_two_mul_pow_congr_two 6 (NeZero.ne 6) 2
      have hm := ha.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 6 (NeZero.ne 6) ℤ)))
      have hs : ell 6 (NeZero.ne 6) ℤ ^ 4 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) =
          ell 6 (NeZero.ne 6) ℤ ^ 3 := by
        simpa only [Nat.reduceSubDiff] using unit_pow_mul_inv_one hu6 (by decide : 1 ≤ 4)
      rw [hs] at hm
      exact hm.trans (ramanujanPsi_expand_congr_two 6 (NeZero.ne 6)).symm
    have hm := h24.mul h126
    have hfac : ell 2 (NeZero.ne 2) ℤ ^ 2 *
          (ell 12 (NeZero.ne 12) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) =
        ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 12 (NeZero.ne 12) ℤ ^ 2 *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := by ring
    have hexp : ell 4 (NeZero.ne 4) ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) =
        expand 2 (NeZero.ne 2)
          (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) := by
      rw [map_mul, expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ, ← expand_mul]
    rw [hfac, hexp] at hm
    have hraw := dissect_three_two_dissect_two_one_hSeries
    rw [dissect_comp] at hraw
    exact hraw.trans ((hm.nsmul_left 2).of_dvd_mod (by decide : (4 : ℤ) ∣ 2 * 2))
  have hd := h65.dissect 2 0
  rw [dissect_comp, dissect_nsmul, dissect_expand_zero, dissect_eq_mk_hCoeff] at hd
  rw [C_two_mul, smul_mul_assoc]
  simpa only [show ∀ n, 6 * 2 * n + (6 * 0 + 5) = 12 * n + 5 from fun n ↦ by omega] using hd

/-- Diagonal congruence modulo $4$ for $h(n)$ (`\eqref{a38}`): for all $\alpha \ge 0$ and every
prime $p \ge 5$ with $\left(\frac{-2}{p}\right) = -1$,
$\sum_{n=0}^{\infty} h(12 p^{2\alpha} n + (11 p^{2\alpha} - 1)/2) q^n \equiv
2 \ell_2 \psi(q^3) \pmod{4}$. -/
theorem theorem_4_2_iii_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-2) = -1) :
    SeriesCongMod 4
      (PowerSeries.mk fun n ↦
        hCoeff (12 * p ^ (2 * α) * n + (11 * p ^ (2 * α) - 1) / 2))
      (2 • (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
  have hind := induct_ell_psi hp hp5 (NeZero.ne 2) (NeZero.ne 3)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simpa using hleg) h_twelve_add_five_base α
  have hsgn := seriesCongMod_two_mul_units_pow 2 (cuiGuPivot p).negOnePow α
    (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))
  have hcomb : SeriesCongMod 4
      (PowerSeries.mk fun n ↦
        hCoeff (12 * p ^ (2 * α) * n + 5 + 12 * (2 + 3 * 3) * (p ^ (2 * α) - 1) / 24))
      (2 • (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
    refine hind.trans ?_
    simpa only [mul_assoc, Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 by norm_num] using hsgn
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  have hidx : ∀ n, 12 * p ^ (2 * α) * n + 5 + 12 * (2 + 3 * 3) * (p ^ (2 * α) - 1) / 24 =
      12 * p ^ (2 * α) * n + (11 * p ^ (2 * α) - 1) / 2 := fun n ↦ by omega
  simpa only [hidx] using hcomb

/-- Off-diagonal vanishing modulo $4$ for $h(n)$ (`\eqref{a39}`): for all $\alpha \ge 0$, every
prime $p \ge 5$ with $\left(\frac{-2}{p}\right) = -1$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$h(12 p^{2\alpha+2} n + 12 p^{2\alpha+1} j + (11 p^{2\alpha+2} - 1)/2) \equiv 0 \pmod{4}$. -/
theorem theorem_4_2_iii_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-2) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    hCoeff
        (12 * p ^ (2 * α + 2) * n + 12 * p ^ (2 * α + 1) * j + (11 * p ^ (2 * α + 2) - 1) / 2) ≡
      0 [ZMOD 4] := by
  have hind := induct_ell_psi_coeff_zero hp hp5 (NeZero.ne 2) (NeZero.ne 3)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simpa using hleg) h_twelve_add_five_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 12 * p ^ (2 * α + 2) * n + 12 * p ^ (2 * α + 1) * j + 5 +
        12 * (2 + 3 * 3) * (p ^ (2 * α + 2) - 1) / 24 =
      12 * p ^ (2 * α + 2) * n + 12 * p ^ (2 * α + 1) * j +
        (11 * p ^ (2 * α + 2) - 1) / 2 := by omega
  rwa [hidx] at hind

private lemma h_four_add_one_base :
    SeriesCongMod 8 (PowerSeries.mk fun n ↦ hCoeff (4 * n + 1))
      (C 2 * ramanujanPsi ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have h21 : SeriesCongMod 8 (dissect 2 1 hSeries)
      (2 • expand 2 (NeZero.ne 2) (ramanujanPsi ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ))) := by
    have hinv : SeriesCongMod 4 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 4))
        (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) :=
      (ell_inv_pow_congr_four 1 one_ne_zero 1).symm
    have hm := (SeriesCongMod.refl 4 (ell 2 (NeZero.ne 2) ℤ * ell 4 (NeZero.ne 4) ℤ *
        ell 8 (NeZero.ne 8) ℤ ^ 2)).mul hinv
    have h22 : ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) =
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) := by
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_ge hu2 (by decide : 1 ≤ 2)
    have hL : (ell 2 (NeZero.ne 2) ℤ * ell 4 (NeZero.ne 4) ℤ * ell 8 (NeZero.ne 8) ℤ ^ 2) *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) =
        ell 4 (NeZero.ne 4) ℤ * ell 8 (NeZero.ne 8) ℤ ^ 2 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ) := by
      rw [← h22]; ring
    have hexp : ell 4 (NeZero.ne 4) ℤ * ell 8 (NeZero.ne 8) ℤ ^ 2 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
        expand 2 (NeZero.ne 2) (ramanujanPsi ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) := by
      have hpsi2 : expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) =
          ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) := by
        rw [ramanujanPsi_eq_ell_quot, map_mul,
          expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 2,
          expand_ringInverse_unit (NeZero.ne 2) hu1,
          expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ]
      have hpsi4 : expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) =
          ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) := by
        rw [ramanujanPsi_eq_ell_quot, map_mul,
          expand_ell_pow (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl 2,
          expand_ringInverse_unit (NeZero.ne 4) hu1,
          expand_ell_to (NeZero.ne 4) one_ne_zero (NeZero.ne 4) rfl ℤ]
      rw [map_mul, ← expand_mul, hpsi2, hpsi4]
      have h4 : ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) =
          ell 4 (NeZero.ne 4) ℤ := by
        simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_one hu4 (by decide : 1 ≤ 2)
      calc ell 4 (NeZero.ne 4) ℤ * ell 8 (NeZero.ne 8) ℤ ^ 2 *
              Ring.inverse (ell 2 (NeZero.ne 2) ℤ)
          = (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) *
              ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) := by rw [h4]
        _ = (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) *
              (ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) := by ring
    rw [hL, hexp] at hm
    rw [dissect_two_one_hSeries]
    exact (hm.nsmul_left 2).of_dvd_mod (by decide : (8 : ℤ) ∣ 2 * 4)
  have hd := h21.dissect 2 0
  rw [dissect_comp, dissect_nsmul, dissect_expand_zero, dissect_eq_mk_hCoeff] at hd
  rw [C_two_mul, smul_mul_assoc]
  simpa only [show ∀ n, 2 * 2 * n + (2 * 0 + 1) = 4 * n + 1 from fun n ↦ by omega] using hd

/-- Diagonal congruence modulo $8$ for $h(n)$ (`\eqref{2}`): for all $\alpha \ge 0$ and every prime
$p \ge 3$ with $\left(\frac{-2}{p}\right) = -1$,
$\sum_{n=0}^{\infty} h(4 p^{2\alpha} n + (3 p^{2\alpha} - 1)/2) q^n \equiv
2 \psi(q) \psi(q^2) \pmod{8}$. -/
theorem theorem_4_2_iv_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-2) = -1) :
    SeriesCongMod 8
      (PowerSeries.mk fun n ↦
        hCoeff (4 * p ^ (2 * α) * n + (3 * p ^ (2 * α) - 1) / 2))
      (2 • (ramanujanPsi ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ))) := by
  have hind := induct_psi_psi hp (by omega) hleg h_four_add_one_base α
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_8 hp hp3 α
  rw [C_two_mul, smul_mul_assoc] at hind
  simpa only [show ∀ n, 4 * p ^ (2 * α) * n + 1 + 3 * 4 * (p ^ (2 * α) - 1) / 8 =
      4 * p ^ (2 * α) * n + (3 * p ^ (2 * α) - 1) / 2 from fun n ↦ by omega] using hind

/-- Off-diagonal vanishing modulo $8$ for $h(n)$ (`\eqref{3}`): for all $\alpha \ge 0$, every prime
$p \ge 3$ with $\left(\frac{-2}{p}\right) = -1$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$h(4 p^{2\alpha+2} n + 4 p^{2\alpha+1} j + (3 p^{2\alpha+2} - 1)/2) \equiv 0 \pmod{8}$. -/
theorem theorem_4_2_iv_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-2) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    hCoeff (4 * p ^ (2 * α + 2) * n + 4 * p ^ (2 * α + 1) * j + (3 * p ^ (2 * α + 2) - 1) / 2) ≡
      0 [ZMOD 8] := by
  have hind := induct_psi_psi_coeff_zero hp (by omega) hleg h_four_add_one_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_8 hp hp3 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 4 * p ^ (2 * α + 2) * n + 4 * p ^ (2 * α + 1) * j + 1 +
        3 * 4 * (p ^ (2 * α + 2) - 1) / 8 =
      4 * p ^ (2 * α + 2) * n + 4 * p ^ (2 * α + 1) * j + (3 * p ^ (2 * α + 2) - 1) / 2 := by
    omega
  rwa [hidx] at hind

end Theorem42

/-! ### Section 4: $T(q)$ Congruences -/

section Theorem43

private lemma t_three_add_zero_base :
    SeriesCongMod 2 (PowerSeries.mk fun n ↦ tCoeff (3 * n + 0)) (C 1 * ramanujanPsi ℤ) := by
  have h := dissect_three_zero_tSeries_congr_two
  rw [dissect_eq_mk_tCoeff] at h
  simpa using h

/-- Diagonal congruence modulo $2$ for $t(n)$ (`\eqref{4}`): for all $\alpha \ge 0$ and every prime
$p \ge 3$, $\sum_{n=0}^{\infty} t(3 p^{2\alpha} n + (3 p^{2\alpha} - 3)/8) q^n \equiv
\psi(q) \pmod{2}$. -/
theorem theorem_4_3_i_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    SeriesCongMod 2
      (PowerSeries.mk fun n ↦
        tCoeff (3 * p ^ (2 * α) * n + (3 * p ^ (2 * α) - 3) / 8))
      (ramanujanPsi ℤ) := by
  have hind := induct_psi_single hp (by omega) t_three_add_zero_base α
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_8 hp hp3 α
  have hidx : ∀ n, 3 * p ^ (2 * α) * n + 0 + 3 * (p ^ (2 * α) - 1) / 8 =
      3 * p ^ (2 * α) * n + (3 * p ^ (2 * α) - 3) / 8 := fun n ↦ by omega
  simpa only [hidx, map_one, one_mul] using hind

/-- Off-diagonal vanishing modulo $2$ for $t(n)$ (`\eqref{5}`): for all $\alpha \ge 0$, every prime
$p \ge 3$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$t(3 p^{2\alpha+2} n + 3 p^{2\alpha+1} j + (3 p^{2\alpha+2} - 3)/8) \equiv 0 \pmod{2}$. -/
theorem theorem_4_3_i_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    tCoeff (3 * p ^ (2 * α + 2) * n + 3 * p ^ (2 * α + 1) * j + (3 * p ^ (2 * α + 2) - 3) / 8) ≡
      0 [ZMOD 2] := by
  have hind := induct_psi_single_coeff_zero hp (by omega) t_three_add_zero_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_8 hp hp3 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 3 * p ^ (2 * α + 2) * n + 3 * p ^ (2 * α + 1) * j + 0 +
        3 * (p ^ (2 * α + 2) - 1) / 8 =
      3 * p ^ (2 * α + 2) * n + 3 * p ^ (2 * α + 1) * j + (3 * p ^ (2 * α + 2) - 3) / 8 := by
    omega
  rwa [hidx] at hind

private lemma t_three_add_one_base :
    SeriesCongMod 4 (PowerSeries.mk fun n ↦ tCoeff (3 * n + 1))
      (C 2 * ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) := by
  have h := dissect_three_one_tSeries_congr_four
  rw [dissect_eq_mk_tCoeff] at h
  rw [C_two_mul, smul_mul_assoc]
  exact h

/-- Diagonal congruence modulo $4$ for $t(n)$ (`\eqref{6}`): for all $\alpha \ge 0$ and every prime
$p \ge 5$ with $\left(\frac{-2}{p}\right) = -1$,
$\sum_{n=0}^{\infty} t(3 p^{2\alpha} n + (11 p^{2\alpha} - 3)/8) q^n \equiv
2 \ell_2 \psi(q^3) \pmod{4}$. -/
theorem theorem_4_3_ii_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-2) = -1) :
    SeriesCongMod 4
      (PowerSeries.mk fun n ↦
        tCoeff (3 * p ^ (2 * α) * n + (11 * p ^ (2 * α) - 3) / 8))
      (2 • (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
  have hind := induct_ell_psi hp hp5 (NeZero.ne 2) (NeZero.ne 3)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simpa using hleg) t_three_add_one_base α
  have hsgn := seriesCongMod_two_mul_units_pow 2 (cuiGuPivot p).negOnePow α
    (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))
  have hcomb : SeriesCongMod 4
      (PowerSeries.mk fun n ↦
        tCoeff (3 * p ^ (2 * α) * n + 1 + 3 * (2 + 3 * 3) * (p ^ (2 * α) - 1) / 24))
      (2 • (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
    refine hind.trans ?_
    simpa only [mul_assoc, Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 by norm_num] using hsgn
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  have hidx : ∀ n, 3 * p ^ (2 * α) * n + 1 + 3 * (2 + 3 * 3) * (p ^ (2 * α) - 1) / 24 =
      3 * p ^ (2 * α) * n + (11 * p ^ (2 * α) - 3) / 8 := fun n ↦ by omega
  simpa only [hidx] using hcomb

/-- Off-diagonal vanishing modulo $4$ for $t(n)$ (`\eqref{7}`): for all $\alpha \ge 0$, every prime
$p \ge 5$ with $\left(\frac{-2}{p}\right) = -1$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$t(3 p^{2\alpha+2} n + 3 p^{2\alpha+1} j + (11 p^{2\alpha+2} - 3)/8) \equiv 0 \pmod{4}$. -/
theorem theorem_4_3_ii_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-2) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    tCoeff
        (3 * p ^ (2 * α + 2) * n + 3 * p ^ (2 * α + 1) * j + (11 * p ^ (2 * α + 2) - 3) / 8) ≡
      0 [ZMOD 4] := by
  have hind := induct_ell_psi_coeff_zero hp hp5 (NeZero.ne 2) (NeZero.ne 3)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simpa using hleg) t_three_add_one_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 3 * p ^ (2 * α + 2) * n + 3 * p ^ (2 * α + 1) * j + 1 +
        3 * (2 + 3 * 3) * (p ^ (2 * α + 2) - 1) / 24 =
      3 * p ^ (2 * α + 2) * n + 3 * p ^ (2 * α + 1) * j +
        (11 * p ^ (2 * α + 2) - 3) / 8 := by omega
  rwa [hidx] at hind

private lemma t_three_add_two_base :
    SeriesCongMod 8 (PowerSeries.mk fun n ↦ tCoeff (3 * n + 2))
      (C 4 * ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)) := by
  have h := dissect_three_two_tSeries_congr_eight
  rw [dissect_eq_mk_tCoeff] at h
  rw [C_four_mul, smul_mul_assoc]
  exact h

/-- Diagonal congruence modulo $8$ for $t(n)$ (`\eqref{8}`): for all $\alpha \ge 0$ and every prime
$p \ge 5$ with $\left(\frac{-18}{p}\right) = -1$,
$\sum_{n=0}^{\infty} t(3 p^{2\alpha} n + (19 p^{2\alpha} - 3)/8) q^n \equiv
4 \ell_1 \psi(q^6) \pmod{8}$. -/
theorem theorem_4_3_iii_diag (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-18) = -1) :
    SeriesCongMod 8
      (PowerSeries.mk fun n ↦
        tCoeff (3 * p ^ (2 * α) * n + (19 * p ^ (2 * α) - 3) / 8))
      (4 • (ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ))) := by
  have hind := induct_ell_psi hp hp5 one_ne_zero (NeZero.ne 6) (Or.inl ⟨rfl, rfl, rfl⟩)
    (by simpa using hleg) t_three_add_two_base α
  have hsgn := seriesCongMod_two_mul_units_pow 4 (cuiGuPivot p).negOnePow α
    (ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ))
  have hcomb : SeriesCongMod 8
      (PowerSeries.mk fun n ↦
        tCoeff (3 * p ^ (2 * α) * n + 2 + 3 * (1 + 3 * 6) * (p ^ (2 * α) - 1) / 24))
      (4 • (ell 1 one_ne_zero ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ))) := by
    refine hind.trans ?_
    simpa only [mul_assoc, Nat.cast_ofNat, show (2 : ℤ) * 4 = 8 by norm_num] using hsgn
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 α
  have hidx : ∀ n, 3 * p ^ (2 * α) * n + 2 + 3 * (1 + 3 * 6) * (p ^ (2 * α) - 1) / 24 =
      3 * p ^ (2 * α) * n + (19 * p ^ (2 * α) - 3) / 8 := fun n ↦ by omega
  simpa only [hidx] using hcomb

/-- Off-diagonal vanishing modulo $8$ for $t(n)$ (`\eqref{9}`): for all $\alpha \ge 0$, every prime
$p \ge 5$ with $\left(\frac{-18}{p}\right) = -1$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$,
$t(3 p^{2\alpha+2} n + 3 p^{2\alpha+1} j + (19 p^{2\alpha+2} - 3)/8) \equiv 0 \pmod{8}$. -/
theorem theorem_4_3_iii_off (α : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hleg : @legendreSym p ⟨hp⟩ (-18) = -1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    tCoeff
        (3 * p ^ (2 * α + 2) * n + 3 * p ^ (2 * α + 1) * j + (19 * p ^ (2 * α + 2) - 3) / 8) ≡
      0 [ZMOD 8] := by
  have hind := induct_ell_psi_coeff_zero hp hp5 one_ne_zero (NeZero.ne 6)
    (Or.inl ⟨rfl, rfl, rfl⟩) (by simpa using hleg) t_three_add_two_base α hj1 hjp n
  obtain ⟨q, hq⟩ := prime_pow_sub_one_mul_div_24 hp hp5 (α + 1)
  rw [show 2 * (α + 1) = 2 * α + 2 by omega] at hq
  have hidx : 3 * p ^ (2 * α + 2) * n + 3 * p ^ (2 * α + 1) * j + 2 +
        3 * (1 + 3 * 6) * (p ^ (2 * α + 2) - 1) / 24 =
      3 * p ^ (2 * α + 2) * n + 3 * p ^ (2 * α + 1) * j +
        (19 * p ^ (2 * α + 2) - 3) / 8 := by omega
  rwa [hidx] at hind

end Theorem43

end Papers.arxiv_2507_10020
