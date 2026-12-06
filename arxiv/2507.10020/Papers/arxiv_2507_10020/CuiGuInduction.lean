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

public import Papers.arxiv_2507_10020.CuiGuDissections
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Inductive Congruence Engines for `arXiv:2507.10020`

Quadratic non-residue divisibility, two-factor prime dissections, and inductive congruence
engines over $\alpha \ge 0$ for Sabi Biswas and Nipen Saikia, *Some New Congruences and
Partition-Theoretic Interpretations for the Coefficients of Some Rogers-Ramanujan Type
Identities* (`arXiv:2507.10020`), Sections 3–4 (`Theorem~\ref{thm1}`, `Theorem~\ref{thm4}`–
`Theorem 4.7`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_10020.legendreSym_neg_eq_neg_one_dvd_both`.
* `Papers.arxiv_2507_10020.induct_psi_single`,
  `Papers.arxiv_2507_10020.induct_ell_single`,
  `Papers.arxiv_2507_10020.induct_ell_ell`,
  `Papers.arxiv_2507_10020.induct_ell_psi`,
  `Papers.arxiv_2507_10020.induct_psi_psi`
  (and `*_coeff_zero` corollaries).
-/

@[expose] public section

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_10020

/-! ### Legendre Symbol Non-Residue Divisibility and Two-Factor Dissections -/

section LegendreAndProducts

private lemma legendreSym_neg_eq_neg_one_dvd_both_odd {p : ℕ} (hp : p.Prime)
    {D x y : ℤ} (hleg : @legendreSym p ⟨hp⟩ (-D) = -1) (hdvd : (p : ℤ) ∣ x ^ 2 + D * y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hy : (p : ℤ) ∣ y := by
    by_contra hny
    have hy0 : (y : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hsum : ((x ^ 2 + D * y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at hsum
    have hsq : IsSquare (((-D : ℤ) : ZMod p)) := by
      refine ⟨(x : ZMod p) * (y : ZMod p)⁻¹, ?_⟩
      push_cast
      have h1 : (D : ZMod p) * (y : ZMod p) ^ 2 = -(x : ZMod p) ^ 2 :=
        eq_neg_of_add_eq_zero_right hsum
      calc -(D : ZMod p)
          = -(D : ZMod p) * ((y : ZMod p) ^ 2 * ((y : ZMod p)⁻¹) ^ 2) := by
              rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow, mul_one]
        _ = -((D : ZMod p) * (y : ZMod p) ^ 2) * ((y : ZMod p)⁻¹) ^ 2 := by ring
        _ = (x : ZMod p) ^ 2 * ((y : ZMod p)⁻¹) ^ 2 := by rw [h1, neg_neg]
        _ = (x : ZMod p) * (y : ZMod p)⁻¹ * ((x : ZMod p) * (y : ZMod p)⁻¹) := by ring
    exact ((legendreSym.eq_neg_one_iff p).mp hleg) hsq
  refine ⟨?_, hy⟩
  have hdvd_x2 : (p : ℤ) ∣ x ^ 2 := by
    simpa using dvd_sub hdvd (dvd_mul_of_dvd_right (dvd_pow hy two_ne_zero) D)
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd_x2

/-- If $p$ is prime and $\left(\frac{-D}{p}\right) = -1$, then $p \mid x^2 + D y^2$ implies
$p \mid x$ and $p \mid y$. -/
theorem legendreSym_neg_eq_neg_one_dvd_both {p : ℕ} (hp : p.Prime)
    {D x y : ℤ} (hleg : @legendreSym p ⟨hp⟩ (-D) = -1) (hdvd : (p : ℤ) ∣ x ^ 2 + D * y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y :=
  legendreSym_neg_eq_neg_one_dvd_both_odd hp hleg hdvd

private lemma ell_pair_not_modEq {p a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hab : (a = 1 ∧ b = 8) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4))
    (hleg : @legendreSym p ⟨hp⟩ (-((b / a : ℕ) : ℤ)) = -1)
    {t m : ℤ} (ht : t ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2))
    (hm : m ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2))
    (hne : t ≠ cuiGuPivot p ∨ m ≠ cuiGuPivot p) :
    ¬ (((a : ℤ) * ((3 * t ^ 2 + t) / 2) + (b : ℤ) * ((3 * m ^ 2 + m) / 2)) ≡
        (((a + b) * (p ^ 2 - 1) / 24 : ℕ) : ℤ) [ZMOD p]) := by
  intro hmod
  obtain ⟨kp, hkp⟩ := hp.odd_of_ne_two (by omega)
  have hkpz : (p : ℤ) = 2 * (kp : ℤ) + 1 := by exact_mod_cast hkp
  rw [Finset.mem_Icc] at ht hm
  have hlot : -3 * (p : ℤ) < 6 * t + 1 := by omega
  have hhit : 6 * t + 1 < 3 * (p : ℤ) := by omega
  have hlom : -3 * (p : ℤ) < 6 * m + 1 := by omega
  have hhim : 6 * m + 1 < 3 * (p : ℤ) := by omega
  have h24z : (24 : ℤ) * (((a + b) * (p ^ 2 - 1) / 24 : ℕ) : ℤ) =
      ((a : ℤ) + b) * ((p : ℤ) ^ 2 - 1) := by
    have h := Nat.mul_div_cancel'
      (dvd_mul_of_dvd_right (twentyFour_dvd_prime_sq_sub_one hp hp5) (a + b))
    have hz : (24 : ℤ) * (((a + b) * (p ^ 2 - 1) / 24 : ℕ) : ℤ) =
        (((a + b) * (p ^ 2 - 1) : ℕ) : ℤ) := by exact_mod_cast h
    rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (Nat.one_le_pow 2 p hp.pos),
      Nat.cast_pow, Nat.cast_one] at hz
  have ht2 := two_mul_pent t; have hm2 := two_mul_pent m
  rw [Int.modEq_iff_dvd] at hmod; obtain ⟨q, hq⟩ := hmod
  have hdvd3 : (p : ℤ) ∣
      3 * ((a : ℤ) * (6 * t + 1) ^ 2 + (b : ℤ) * (6 * m + 1) ^ 2 - ((a : ℤ) + b) * (p : ℤ) ^ 2) :=
    ⟨-72 * q, by linear_combination -72 * hq + 3 * h24z - 36 * (a : ℤ) * ht2 - 36 * (b : ℤ) * hm2⟩
  have hp3 : ¬ ((p : ℤ) ∣ 3) := fun hd ↦ by have := Int.le_of_dvd (by decide) hd; omega
  have hdvd_comb := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hdvd3).resolve_left hp3
  have hdvd_sum : (p : ℤ) ∣ (a : ℤ) * (6 * t + 1) ^ 2 + (b : ℤ) * (6 * m + 1) ^ 2 := by
    simpa using dvd_add hdvd_comb
      (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) two_ne_zero) ((a : ℤ) + b))
  have hboth : (p : ℤ) ∣ 6 * t + 1 ∧ (p : ℤ) ∣ 6 * m + 1 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Nat.div_one, Nat.cast_ofNat, Nat.cast_one, one_mul] at hleg hdvd_sum
      exact legendreSym_neg_eq_neg_one_dvd_both hp hleg hdvd_sum
    · simp only [Nat.div_one, Nat.cast_ofNat, Nat.cast_one, one_mul] at hleg hdvd_sum
      exact legendreSym_neg_eq_neg_one_dvd_both hp hleg hdvd_sum
    · have hleg1 : @legendreSym p ⟨hp⟩ (-1) = -1 := by
        have : Fact p.Prime := ⟨hp⟩
        have h4 : (-((4 / 1 : ℕ) : ℤ)) = -1 * (2 : ℤ) ^ 2 := by norm_num
        rw [h4, legendreSym.mul, sq (2 : ℤ), legendreSym.mul, ← sq, legendreSym.sq_one] at hleg
        · simpa using hleg
        · intro h2
          have := Int.le_of_dvd (by decide) ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h2)
          omega
      simp only [Nat.cast_ofNat, Nat.cast_one, one_mul] at hdvd_sum
      have hb := legendreSym_neg_eq_neg_one_dvd_both hp hleg1
        (by convert hdvd_sum using 1; ring : (p : ℤ) ∣ (6 * t + 1) ^ 2 + 1 * (2 * (6 * m + 1)) ^ 2)
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hb.2 with h2 | hm'
      · exfalso; have := Int.le_of_dvd (by decide) h2; omega
      · exact ⟨hb.1, hm'⟩
  have h6p := six_mul_cuiGuPivot_add_one hp hp5
  obtain ⟨qt, hqt⟩ := hboth.1; obtain ⟨qm, hqm⟩ := hboth.2
  have hqt1 : -2 ≤ qt := by nlinarith
  have hqt2 : qt ≤ 2 := by nlinarith
  have hqm1 : -2 ≤ qm := by nlinarith
  have hqm2 : qm ≤ 2 := by nlinarith
  rcases hne with hne_t | hne_m
  · interval_cases qt <;> (try simp at hqt) <;> split_ifs at h6p <;> omega
  · interval_cases qm <;> (try simp at hqm) <;> split_ifs at h6p <;> omega

private lemma dissect_prime_ell_mul_ell {p a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : (a = 1 ∧ b = 8) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4))
    (hleg : @legendreSym p ⟨hp⟩ (-((b / a : ℕ) : ℤ)) = -1) :
    dissect p ((a + b) * (p ^ 2 - 1) / 24) (ell a ha ℤ * ell b hb ℤ) =
      expand p hp.ne_zero (ell a ha ℤ * ell b hb ℤ) := by
  let S := (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase (cuiGuPivot p)
  let A : ℤ → ℤ⟦X⟧ := fun t ↦ t.negOnePow • ((X : ℤ⟦X⟧) ^ (a * ((3 * t ^ 2 + t) / 2).toNat) *
    expand p hp.ne_zero (expand a ha (thetaF (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) + (6 * t + 1)) / 2).toNat)
      (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) - (6 * t + 1)) / 2).toNat))))
  let B : ℤ → ℤ⟦X⟧ := fun m ↦ m.negOnePow • ((X : ℤ⟦X⟧) ^ (b * ((3 * m ^ 2 + m) / 2).toNat) *
    expand p hp.ne_zero (expand b hb (thetaF (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) + (6 * m + 1)) / 2).toNat)
      (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) - (6 * m + 1)) / 2).toNat))))
  let Da : ℤ⟦X⟧ := (cuiGuPivot p).negOnePow •
    ((X : ℤ⟦X⟧) ^ (a * ((p ^ 2 - 1) / 24)) * expand p hp.ne_zero (expand p hp.ne_zero (ell a ha ℤ)))
  let Db : ℤ⟦X⟧ := (cuiGuPivot p).negOnePow •
    ((X : ℤ⟦X⟧) ^ (b * ((p ^ 2 - 1) / 24)) * expand p hp.ne_zero (expand p hp.ne_zero (ell b hb ℤ)))
  have hcast : (((p ^ 2 - 1 : ℕ) : ℤ) / 24) = ((p ^ 2 - 1) / 24 : ℤ) := by
    zify [Nat.one_le_pow 2 p hp.pos]
  conv_lhs => rw [ell_eq_sum_expand_add hp hp5 ha, ell_eq_sum_expand_add hp hp5 hb]
  change dissect p ((a + b) * (p ^ 2 - 1) / 24) (((∑ t ∈ S, A t) + Da) * ((∑ m ∈ S, B m) + Db)) = _
  rw [dissect_sum_add_mul_sum_add S S A B Da Db p ((a + b) * (p ^ 2 - 1) / 24)
    (fun t ht m hm ↦ ?_) (fun t ht ↦ ?_) (fun m hm ↦ ?_)]
  · dsimp only [Da, Db]
    have hexp : a * ((p ^ 2 - 1) / 24) + b * ((p ^ 2 - 1) / 24) = (a + b) * (p ^ 2 - 1) / 24 := by
      rw [← add_mul, Nat.mul_div_assoc (a + b) (twentyFour_dvd_prime_sq_sub_one hp hp5)]
    have hsq : (cuiGuPivot p).negOnePow * (cuiGuPivot p).negOnePow = 1 := by ext; simp [← sq]
    rw [smul_mul_smul_comm, hsq, one_smul, X_pow_mul_expand_mul_X_pow_mul_expand,
      hexp, ← map_mul, dissect_X_pow_mul_expand_self hp.ne_zero]
  · rw [Finset.mem_erase] at ht hm; dsimp only [A, B]
    rw [smul_mul_smul_comm, dissect_units_smul, X_pow_mul_expand_mul_X_pow_mul_expand,
      dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero ?_ _, smul_zero]
    push_cast; rw [Int.toNat_of_nonneg (pent_nonneg t), Int.toNat_of_nonneg (pent_nonneg m)]
    exact ell_pair_not_modEq hp hp5 hab hleg ht.2 hm.2 (Or.inl ht.1)
  · rw [Finset.mem_erase] at ht; dsimp only [A, Db]
    rw [smul_mul_smul_comm, dissect_units_smul, X_pow_mul_expand_mul_X_pow_mul_expand,
      dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero ?_ _, smul_zero]
    push_cast; rw [Int.toNat_of_nonneg (pent_nonneg t), hcast, ← pentagonal_cuiGuPivot hp hp5]
    exact ell_pair_not_modEq hp hp5 hab hleg ht.2 (cuiGuPivot_mem_Icc hp hp5) (Or.inl ht.1)
  · rw [Finset.mem_erase] at hm; dsimp only [Da, B]
    rw [smul_mul_smul_comm, dissect_units_smul, X_pow_mul_expand_mul_X_pow_mul_expand,
      dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero ?_ _, smul_zero]
    push_cast; rw [Int.toNat_of_nonneg (pent_nonneg m), hcast, ← pentagonal_cuiGuPivot hp hp5]
    exact ell_pair_not_modEq hp hp5 hab hleg (cuiGuPivot_mem_Icc hp hp5) hm.2 (Or.inr hm.1)

private lemma ell_psi_not_modEq {p a b : ℕ} {D : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hab : (a = 1 ∧ b = 6 ∧ D = 18) ∨ (a = 2 ∧ b = 3 ∧ D = 2) ∨ (a = 1 ∧ b = 2 ∧ D = 6))
    (hleg : @legendreSym p ⟨hp⟩ (-D) = -1)
    {t : ℤ} {m : ℕ} (hm : m ≤ (p - 3) / 2) :
    ¬ (((a : ℤ) * ((3 * t ^ 2 + t) / 2) + (b : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ)) ≡
        (((a + 3 * b) * (p ^ 2 - 1) / 24 : ℕ) : ℤ) [ZMOD p]) := by
  intro hmod
  have h24z : (24 : ℤ) * (((a + 3 * b) * (p ^ 2 - 1) / 24 : ℕ) : ℤ) =
      ((a : ℤ) + 3 * b) * ((p : ℤ) ^ 2 - 1) := by
    have h := Nat.mul_div_cancel'
      (dvd_mul_of_dvd_right (twentyFour_dvd_prime_sq_sub_one hp hp5) (a + 3 * b))
    have hz : (24 : ℤ) * (((a + 3 * b) * (p ^ 2 - 1) / 24 : ℕ) : ℤ) =
        (((a + 3 * b) * (p ^ 2 - 1) : ℕ) : ℤ) := by exact_mod_cast h
    rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (Nat.one_le_pow 2 p hp.pos), Nat.cast_pow, Nat.cast_one] at hz
  have ht2 := two_mul_pent t
  have hm2 : (2 : ℤ) * (((m * (m + 1) / 2 : ℕ) : ℤ)) = (m : ℤ) * ((m : ℤ) + 1) := by
    exact_mod_cast two_mul_nat_tri m
  rw [Int.modEq_iff_dvd] at hmod; obtain ⟨q, hq⟩ := hmod
  have hdvd3 : (p : ℤ) ∣ 3 * ((a : ℤ) * (6 * t + 1) ^ 2 + 3 * (b : ℤ) * (2 * (m : ℤ) + 1) ^ 2 -
      ((a : ℤ) + 3 * b) * (p : ℤ) ^ 2) :=
    ⟨-72 * q, by linear_combination -72 * hq + 3 * h24z - 36 * (a : ℤ) * ht2 - 36 * (b : ℤ) * hm2⟩
  have hp3 : ¬ ((p : ℤ) ∣ 3) := fun hd ↦ by have := Int.le_of_dvd (by decide) hd; omega
  have hdvd_comb := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hdvd3).resolve_left hp3
  have hdvd_sum : (p : ℤ) ∣ (a : ℤ) * (6 * t + 1) ^ 2 + 3 * (b : ℤ) * (2 * (m : ℤ) + 1) ^ 2 := by
    simpa using dvd_add hdvd_comb
      (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) two_ne_zero) ((a : ℤ) + 3 * b))
  have hdiv_m : (p : ℤ) ∣ 2 * (m : ℤ) + 1 := by
    rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hdvd_sum
      exact (legendreSym_neg_eq_neg_one_dvd_both hp hleg (by simpa using hdvd_sum)).2
    · simp only [Nat.cast_ofNat] at hdvd_sum
      have hb := legendreSym_neg_eq_neg_one_dvd_both hp hleg
        (by convert hdvd_sum using 1; ring :
          (p : ℤ) ∣ (3 * (2 * (m : ℤ) + 1)) ^ 2 + 2 * (6 * t + 1) ^ 2)
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hb.1 with h3 | hm'
      · exfalso; have := Int.le_of_dvd (by decide) h3; omega
      · exact hm'
    · simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hdvd_sum
      exact (legendreSym_neg_eq_neg_one_dvd_both hp hleg (by simpa using hdvd_sum)).2
  obtain ⟨qm, hqm⟩ := hdiv_m
  have hpos : (0 : ℤ) < 2 * (m : ℤ) + 1 := by omega
  have hlt : 2 * (m : ℤ) + 1 < (p : ℤ) := by omega
  have : 0 < qm := by nlinarith
  have : qm < 1 := by nlinarith
  omega

private lemma dissect_prime_ell_mul_expand_psi {p a b : ℕ} {D : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : (a = 1 ∧ b = 6 ∧ D = 18) ∨ (a = 2 ∧ b = 3 ∧ D = 2) ∨ (a = 1 ∧ b = 2 ∧ D = 6))
    (hleg : @legendreSym p ⟨hp⟩ (-D) = -1) :
    dissect p ((a + 3 * b) * (p ^ 2 - 1) / 24) (ell a ha ℤ * expand b hb (ramanujanPsi ℤ)) =
      (cuiGuPivot p).negOnePow •
        expand p hp.ne_zero (ell a ha ℤ * expand b hb (ramanujanPsi ℤ)) := by
  let S := (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase (cuiGuPivot p)
  let R := Finset.range ((p - 1) / 2)
  let A : ℤ → ℤ⟦X⟧ := fun t ↦ t.negOnePow • ((X : ℤ⟦X⟧) ^ (a * ((3 * t ^ 2 + t) / 2).toNat) *
    expand p hp.ne_zero (expand a ha (thetaF (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) + (6 * t + 1)) / 2).toNat)
      (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) - (6 * t + 1)) / 2).toNat))))
  let B : ℕ → ℤ⟦X⟧ := fun m ↦ (X : ℤ⟦X⟧) ^ (b * (m * (m + 1) / 2)) *
    expand p hp.ne_zero (expand b hb (thetaF ((X : ℤ⟦X⟧) ^ ((p + (2 * m + 1)) / 2))
      ((X : ℤ⟦X⟧) ^ ((p - (2 * m + 1)) / 2))))
  let Da : ℤ⟦X⟧ := (cuiGuPivot p).negOnePow •
    ((X : ℤ⟦X⟧) ^ (a * ((p ^ 2 - 1) / 24)) * expand p hp.ne_zero (expand p hp.ne_zero (ell a ha ℤ)))
  let Db : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ (b * ((p ^ 2 - 1) / 8)) *
    expand p hp.ne_zero (expand p hp.ne_zero (expand b hb (ramanujanPsi ℤ)))
  have h24 := twentyFour_dvd_prime_sq_sub_one hp hp5
  have hcast : (((p ^ 2 - 1 : ℕ) : ℤ) / 24) = ((p ^ 2 - 1) / 24 : ℤ) := by
    zify [Nat.one_le_pow 2 p hp.pos]
  have hshift :
      a * ((p ^ 2 - 1) / 24) + b * ((p ^ 2 - 1) / 8) = (a + 3 * b) * (p ^ 2 - 1) / 24 := by
    have h24' : (p ^ 2 - 1) / 8 = 3 * ((p ^ 2 - 1) / 24) := by
      have := Nat.mul_div_cancel' h24; omega
    rw [h24', Nat.mul_div_assoc (a + 3 * b) h24]; ring
  conv_lhs =>
    rw [ell_eq_sum_expand_add hp hp5 ha, expand_ramanujanPsi_eq_sum_expand_add hp (by omega) hb]
  change dissect p ((a + 3 * b) * (p ^ 2 - 1) / 24)
    (((∑ t ∈ S, A t) + Da) * ((∑ m ∈ R, B m) + Db)) = _
  rw [dissect_sum_add_mul_sum_add S R A B Da Db p ((a + 3 * b) * (p ^ 2 - 1) / 24)
    (fun t ht m hm ↦ ?_) (fun t ht ↦ ?_) (fun m hm ↦ ?_)]
  · dsimp only [Da, Db]
    rw [smul_mul_assoc, dissect_units_smul, X_pow_mul_expand_mul_X_pow_mul_expand,
      hshift, ← map_mul, dissect_X_pow_mul_expand_self hp.ne_zero]
  · rw [Finset.mem_erase] at ht; rw [Finset.mem_range] at hm; dsimp only [A, B]
    rw [smul_mul_assoc, dissect_units_smul, X_pow_mul_expand_mul_X_pow_mul_expand,
      dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero ?_ _, smul_zero]
    push_cast; rw [Int.toNat_of_nonneg (pent_nonneg t)]
    exact ell_psi_not_modEq hp hp5 hab hleg (by omega)
  · rw [Finset.mem_erase] at ht; dsimp only [A, Db]
    rw [smul_mul_assoc, dissect_units_smul, X_pow_mul_expand_mul_X_pow_mul_expand,
      dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero ?_ _, smul_zero]
    intro hmod; rw [← hshift] at hmod; push_cast at hmod
    rw [Int.toNat_of_nonneg (pent_nonneg t), Int.modEq_iff_dvd] at hmod
    have ha_dvd : (p : ℤ) ∣ (a : ℤ) * ((((p ^ 2 - 1 : ℕ) : ℤ) / 24) - (3 * t ^ 2 + t) / 2) := by
      convert hmod using 1; ring
    have ha_cop : ¬ ((p : ℤ) ∣ (a : ℤ)) := by
      rcases hab with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
        (intro hd; have := Int.le_of_dvd (by decide) hd; omega)
    have hp_dvd := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp ha_dvd).resolve_left ha_cop
    rw [hcast] at hp_dvd
    exact pentagonal_not_modEq_p hp hp5 ht.2 ht.1 (Int.modEq_iff_dvd.mpr hp_dvd)
  · rw [Finset.mem_range] at hm; dsimp only [Da, B]
    rw [smul_mul_assoc, dissect_units_smul, X_pow_mul_expand_mul_X_pow_mul_expand,
      dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero ?_ _, smul_zero]
    push_cast; rw [hcast, ← pentagonal_cuiGuPivot hp hp5]
    exact ell_psi_not_modEq hp hp5 hab hleg (by omega)

private lemma psi_pair_not_modEq {p t m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hleg : @legendreSym p ⟨hp⟩ (-2) = -1) (ht : t ≤ (p - 3) / 2) :
    ¬ (((t * (t + 1) / 2 + 2 * (m * (m + 1) / 2) : ℕ) : ℤ) ≡
        ((3 * (p ^ 2 - 1) / 8 : ℕ) : ℤ) [ZMOD p]) := by
  intro hmod
  have hp3 := odd_prime_ge_three hp hp2
  have h8z : (8 : ℤ) * ((3 * (p ^ 2 - 1) / 8 : ℕ) : ℤ) = 3 * ((p : ℤ) ^ 2 - 1) := by
    have h := Nat.mul_div_cancel' (dvd_mul_of_dvd_right (eight_dvd_prime_sq_sub_one hp hp2) 3)
    have hz : (8 : ℤ) * ((3 * (p ^ 2 - 1) / 8 : ℕ) : ℤ) = ((3 * (p ^ 2 - 1) : ℕ) : ℤ) := by
      exact_mod_cast h
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (Nat.one_le_pow 2 p hp.pos),
      Nat.cast_pow, Nat.cast_one] at hz
  have ht2 : (2 : ℤ) * (((t * (t + 1) / 2 : ℕ) : ℤ)) = (t : ℤ) * ((t : ℤ) + 1) := by
    exact_mod_cast two_mul_nat_tri t
  have hm2 : (2 : ℤ) * (((m * (m + 1) / 2 : ℕ) : ℤ)) = (m : ℤ) * ((m : ℤ) + 1) := by
    exact_mod_cast two_mul_nat_tri m
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.modEq_iff_dvd] at hmod; obtain ⟨q, hq⟩ := hmod
  have hdvd_comb :
      (p : ℤ) ∣ ((2 * (t : ℤ) + 1) ^ 2 + 2 * (2 * (m : ℤ) + 1) ^ 2 - 3 * (p : ℤ) ^ 2) :=
    ⟨-8 * q, by linear_combination -8 * hq + h8z - 4 * ht2 - 8 * hm2⟩
  have hdvd_sum : (p : ℤ) ∣ (2 * (t : ℤ) + 1) ^ 2 + 2 * (2 * (m : ℤ) + 1) ^ 2 := by
    simpa using dvd_add hdvd_comb (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) two_ne_zero) 3)
  obtain ⟨qt, hqt⟩ := (legendreSym_neg_eq_neg_one_dvd_both_odd hp hleg hdvd_sum).1
  have hpos : (0 : ℤ) < 2 * (t : ℤ) + 1 := by omega
  have hlt : 2 * (t : ℤ) + 1 < (p : ℤ) := by omega
  have : 0 < qt := by nlinarith
  have : qt < 1 := by nlinarith
  omega

private lemma dissect_prime_psi_mul_expand_two_psi {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hleg : @legendreSym p ⟨hp⟩ (-2) = -1) :
    dissect p (3 * (p ^ 2 - 1) / 8) (ramanujanPsi ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) =
      expand p hp.ne_zero (ramanujanPsi ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) := by
  have hp3 := odd_prime_ge_three hp hp2
  let R := Finset.range ((p - 1) / 2)
  let A : ℕ → ℤ⟦X⟧ := fun t ↦ (X : ℤ⟦X⟧) ^ (t * (t + 1) / 2) * expand p hp.ne_zero
    (thetaF ((X : ℤ⟦X⟧) ^ ((p + (2 * t + 1)) / 2)) ((X : ℤ⟦X⟧) ^ ((p - (2 * t + 1)) / 2)))
  let B : ℕ → ℤ⟦X⟧ := fun m ↦ (X : ℤ⟦X⟧) ^ (2 * (m * (m + 1) / 2)) * expand p hp.ne_zero
    (expand 2 (NeZero.ne 2) (thetaF ((X : ℤ⟦X⟧) ^ ((p + (2 * m + 1)) / 2))
      ((X : ℤ⟦X⟧) ^ ((p - (2 * m + 1)) / 2))))
  let Da : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ ((p ^ 2 - 1) / 8) *
    expand p hp.ne_zero (expand p hp.ne_zero (ramanujanPsi ℤ))
  let Db : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ (2 * ((p ^ 2 - 1) / 8)) *
    expand p hp.ne_zero (expand p hp.ne_zero (expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)))
  have hcast8 : (((p ^ 2 - 1) / 8 : ℕ) : ℤ) = ((p ^ 2 - 1) / 8 : ℤ) := by
    zify [Nat.one_le_pow 2 p hp.pos]
  have hcast_t : ∀ t : ℕ, (((t * (t + 1) / 2 : ℕ) : ℤ)) = (t * (t + 1) / 2 : ℤ) := fun t ↦ by
    push_cast; rfl
  have hshift : (p ^ 2 - 1) / 8 + 2 * ((p ^ 2 - 1) / 8) = 3 * (p ^ 2 - 1) / 8 := by
    rw [Nat.mul_div_assoc 3 (eight_dvd_prime_sq_sub_one hp hp2)]; omega
  have h1 := ramanujanPsi_eq_sum_expand_add hp hp2
  have h2 := expand_ramanujanPsi_eq_sum_expand_add hp hp2 (NeZero.ne 2)
  have hprod_eq : dissect p (3 * (p ^ 2 - 1) / 8)
      (ramanujanPsi ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) =
        dissect p (3 * (p ^ 2 - 1) / 8) (((∑ t ∈ R, A t) + Da) * ((∑ m ∈ R, B m) + Db)) := by
    congr 1; nth_rw 1 [h1]; rw [h2]
  rw [hprod_eq, dissect_sum_add_mul_sum_add R R A B Da Db p (3 * (p ^ 2 - 1) / 8)
    (fun t ht m hm ↦ ?_) (fun t ht ↦ ?_) (fun m hm ↦ ?_)]
  · dsimp only [Da, Db]
    rw [X_pow_mul_expand_mul_X_pow_mul_expand, hshift, ← map_mul,
      dissect_X_pow_mul_expand_self hp.ne_zero]
  · rw [Finset.mem_range] at ht hm; dsimp only [A, B]; rw [X_pow_mul_expand_mul_X_pow_mul_expand]
    exact dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero
      (psi_pair_not_modEq hp hp2 hleg (by omega)) _
  · rw [Finset.mem_range] at ht; dsimp only [A, Db]; rw [X_pow_mul_expand_mul_X_pow_mul_expand]
    refine dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero (fun hmod ↦ ?_) _
    simp only [← hshift, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.modEq_iff_dvd] at hmod
    have hdvd : (p : ℤ) ∣ (((p ^ 2 - 1) / 8 : ℤ) - (t * (t + 1) / 2 : ℤ)) := by
      rw [← hcast8, ← hcast_t]; convert hmod using 1; ring
    exact tri_not_modEq_p hp hp2 (by omega) (Int.modEq_iff_dvd.mpr hdvd)
  · rw [Finset.mem_range] at hm; dsimp only [Da, B]; rw [X_pow_mul_expand_mul_X_pow_mul_expand]
    refine dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero (fun hmod ↦ ?_) _
    simp only [← hshift, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.modEq_iff_dvd] at hmod
    have h2dvd : (p : ℤ) ∣ 2 * (((p ^ 2 - 1) / 8 : ℤ) - (m * (m + 1) / 2 : ℤ)) := by
      rw [← hcast8, ← hcast_t]; convert hmod using 1; ring
    have h2cop : ¬ ((p : ℤ) ∣ 2) := fun hd ↦ by have := Int.le_of_dvd (by decide) hd; omega
    have hdvd := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h2dvd).resolve_left h2cop
    exact tri_not_modEq_p hp hp2 (by omega) (Int.modEq_iff_dvd.mpr hdvd)

end LegendreAndProducts

/-! ### General Inductive Congruence Engines (`α : ℕ`) -/

section InductiveEngines

private lemma induct_of_dissect_dvd {f : ℕ → ℤ} {M c σ : ℤ} {d k A B : ℕ} {p : ℕ}
    (hp : p.Prime) (hd : d ∣ p ^ 2 - 1) {F : ℤ⟦X⟧}
    (hdis : dissect p (k * (p ^ 2 - 1) / d) F = C σ * expand p hp.ne_zero F)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B)) (C c * F)) (α : ℕ) :
    SeriesCongMod M
      (mk fun n ↦ f (A * p ^ (2 * α) * n + B + k * A * (p ^ (2 * α) - 1) / d))
      (C (c * σ ^ α) * F) ∧
    ∀ {j : ℕ}, 1 ≤ j → j ≤ p - 1 → ∀ n : ℕ,
      f (A * p ^ (2 * α + 2) * n + A * p ^ (2 * α + 1) * j + B +
        k * A * (p ^ (2 * α + 2) - 1) / d) ≡ 0 [ZMOD M] := by
  induction α with
  | zero =>
    have h0 : SeriesCongMod M
        (mk fun n ↦ f (A * p ^ (2 * 0) * n + B + k * A * (p ^ (2 * 0) - 1) / d))
        (C (c * σ ^ 0) * F) := by simpa using hbase
    refine ⟨h0, fun {j} hj1 hjp n ↦ ?_⟩
    have hc := (seriesCongMod_step_of_dissect hp.ne_zero h0 hdis).2 hj1 hjp n
    rwa [index_step_of_dvd hp hd k A B 0 n j] at hc
  | succ α ih =>
    have hstep := seriesCongMod_step_of_dissect hp.ne_zero ih.1 hdis
    have h0 : SeriesCongMod M
        (mk fun n ↦ f (A * p ^ (2 * (α + 1)) * n + B + k * A * (p ^ (2 * (α + 1)) - 1) / d))
        (C (c * σ ^ (α + 1)) * F) := by
      intro n
      have hc := hstep.1 n; simp only [coeff_mk] at hc ⊢
      have hidx := index_step_of_dvd hp hd k A B α n 0
      simp only [mul_zero, add_zero, show 2 * (α + 1) = 2 * α + 2 by omega] at hidx ⊢
      rw [hidx] at hc
      have hσ : C (c * σ ^ α * σ) * F = C (c * σ ^ (α + 1)) * F := by rw [pow_succ, ← mul_assoc]
      exact hσ ▸ hc
    refine ⟨h0, fun {j} hj1 hjp n ↦ ?_⟩
    have hc := (seriesCongMod_step_of_dissect hp.ne_zero h0 hdis).2 hj1 hjp n
    rwa [index_step_of_dvd hp hd k A B (α + 1) n j] at hc

private lemma induct_psi_single_aux {f : ℕ → ℤ} {M c : ℤ} {A B p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B)) (C c * ramanujanPsi ℤ)) (α : ℕ) :
    SeriesCongMod M (mk fun n ↦ f (A * p ^ (2 * α) * n + B + A * (p ^ (2 * α) - 1) / 8))
      (C c * ramanujanPsi ℤ) ∧
    ∀ {j : ℕ}, 1 ≤ j → j ≤ p - 1 → ∀ n : ℕ,
      f (A * p ^ (2 * α + 2) * n + A * p ^ (2 * α + 1) * j + B +
        A * (p ^ (2 * α + 2) - 1) / 8) ≡ 0 [ZMOD M] := by
  have h := induct_of_dissect_dvd (k := 1) (σ := 1) hp (eight_dvd_prime_sq_sub_one hp hp2)
    (by rw [one_mul, map_one, one_mul]; exact dissect_prime_ramanujanPsi_diag hp hp2) hbase α
  simpa only [one_mul, one_pow, mul_one] using h

/-- Inductive $\psi(q)$ congruence engine for any odd prime $p$ and $\alpha \ge 0$. -/
theorem induct_psi_single {f : ℕ → ℤ} {M c : ℤ} {A B : ℕ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B)) (C c * ramanujanPsi ℤ)) (α : ℕ) :
    SeriesCongMod M (mk fun n ↦ f (A * p ^ (2 * α) * n + B + A * (p ^ (2 * α) - 1) / 8))
      (C c * ramanujanPsi ℤ) :=
  (induct_psi_single_aux hp hp2 hbase α).1

/-- Off-diagonal vanishing corollary of `induct_psi_single` for $1 \le j \le p - 1$. -/
theorem induct_psi_single_coeff_zero {f : ℕ → ℤ} {M c : ℤ} {A B : ℕ} {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B)) (C c * ramanujanPsi ℤ))
    (α : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    f (A * p ^ (2 * α + 2) * n + A * p ^ (2 * α + 1) * j + B +
      A * (p ^ (2 * α + 2) - 1) / 8) ≡ 0 [ZMOD M] :=
  (induct_psi_single_aux hp hp2 hbase α).2 hj1 hjp n

private lemma induct_ell_single_aux {f : ℕ → ℤ} {M c : ℤ} {A B p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B)) (C c * ell 1 one_ne_zero ℤ)) (α : ℕ) :
    SeriesCongMod M (mk fun n ↦ f (A * p ^ (2 * α) * n + B + A * (p ^ (2 * α) - 1) / 24))
      (C (c * ((cuiGuPivot p).negOnePow : ℤ) ^ α) * ell 1 one_ne_zero ℤ) ∧
    ∀ {j : ℕ}, 1 ≤ j → j ≤ p - 1 → ∀ n : ℕ,
      f (A * p ^ (2 * α + 2) * n + A * p ^ (2 * α + 1) * j + B +
        A * (p ^ (2 * α + 2) - 1) / 24) ≡ 0 [ZMOD M] := by
  have h := induct_of_dissect_dvd (k := 1) hp (twentyFour_dvd_prime_sq_sub_one hp hp5)
    (by rw [one_mul, dissect_prime_ell_one_diag hp hp5, units_smul_eq_C_mul]) hbase α
  simpa only [one_mul] using h

/-- Inductive $\ell_1$ congruence engine for any prime $p \ge 5$ and $\alpha \ge 0$. -/
theorem induct_ell_single {f : ℕ → ℤ} {M c : ℤ} {A B : ℕ} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B)) (C c * ell 1 one_ne_zero ℤ)) (α : ℕ) :
    SeriesCongMod M (mk fun n ↦ f (A * p ^ (2 * α) * n + B + A * (p ^ (2 * α) - 1) / 24))
      (C (c * ((cuiGuPivot p).negOnePow : ℤ) ^ α) * ell 1 one_ne_zero ℤ) :=
  (induct_ell_single_aux hp hp5 hbase α).1

/-- Off-diagonal vanishing corollary of `induct_ell_single` for $1 \le j \le p - 1$. -/
theorem induct_ell_single_coeff_zero {f : ℕ → ℤ} {M c : ℤ} {A B : ℕ} {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B)) (C c * ell 1 one_ne_zero ℤ))
    (α : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    f (A * p ^ (2 * α + 2) * n + A * p ^ (2 * α + 1) * j + B +
      A * (p ^ (2 * α + 2) - 1) / 24) ≡ 0 [ZMOD M] :=
  (induct_ell_single_aux hp hp5 hbase α).2 hj1 hjp n

private lemma induct_ell_ell_aux {f : ℕ → ℤ} {M c : ℤ} {A B a b p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : (a = 1 ∧ b = 8) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4))
    (hleg : @legendreSym p ⟨hp⟩ (-((b / a : ℕ) : ℤ)) = -1)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B)) (C c * ell a ha ℤ * ell b hb ℤ))
    (α : ℕ) :
    SeriesCongMod M (mk fun n ↦ f (A * p ^ (2 * α) * n + B + (a + b) * A * (p ^ (2 * α) - 1) / 24))
      (C (c * 1 ^ α) * (ell a ha ℤ * ell b hb ℤ)) ∧
    ∀ {j : ℕ}, 1 ≤ j → j ≤ p - 1 → ∀ n : ℕ,
      f (A * p ^ (2 * α + 2) * n + A * p ^ (2 * α + 1) * j + B +
        (a + b) * A * (p ^ (2 * α + 2) - 1) / 24) ≡ 0 [ZMOD M] :=
  induct_of_dissect_dvd hp (twentyFour_dvd_prime_sq_sub_one hp hp5)
    (by rw [dissect_prime_ell_mul_ell hp hp5 ha hb hab hleg, map_one, one_mul])
    (fun n ↦ by simpa [mul_assoc] using hbase n) α

/-- Inductive $\ell_a \ell_b$ congruence engine for $(a, b) \in \{(1, 8), (1, 2), (1, 4)\}$ and
primes $p \ge 5$ with $\left(\frac{-b/a}{p}\right) = -1$. -/
theorem induct_ell_ell {f : ℕ → ℤ} {M c : ℤ} {A B a b : ℕ} {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : (a = 1 ∧ b = 8) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4))
    (hleg : @legendreSym p ⟨hp⟩ (-((b / a : ℕ) : ℤ)) = -1)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B)) (C c * ell a ha ℤ * ell b hb ℤ))
    (α : ℕ) :
    SeriesCongMod M (mk fun n ↦ f (A * p ^ (2 * α) * n + B + A * (a + b) * (p ^ (2 * α) - 1) / 24))
      (C c * ell a ha ℤ * ell b hb ℤ) := by
  have h := (induct_ell_ell_aux hp hp5 ha hb hab hleg hbase α).1
  intro n; simpa [mul_assoc, mul_comm (a + b) A] using h n

/-- Off-diagonal vanishing corollary of `induct_ell_ell` for $1 \le j \le p - 1$. -/
theorem induct_ell_ell_coeff_zero {f : ℕ → ℤ} {M c : ℤ} {A B a b : ℕ} {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : (a = 1 ∧ b = 8) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4))
    (hleg : @legendreSym p ⟨hp⟩ (-((b / a : ℕ) : ℤ)) = -1)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B)) (C c * ell a ha ℤ * ell b hb ℤ))
    (α : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    f (A * p ^ (2 * α + 2) * n + A * p ^ (2 * α + 1) * j + B +
      A * (a + b) * (p ^ (2 * α + 2) - 1) / 24) ≡ 0 [ZMOD M] := by
  simpa [mul_comm (a + b) A] using (induct_ell_ell_aux hp hp5 ha hb hab hleg hbase α).2 hj1 hjp n

private lemma induct_ell_psi_aux {f : ℕ → ℤ} {M c D : ℤ} {A B a b p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : (a = 1 ∧ b = 6 ∧ D = 18) ∨ (a = 2 ∧ b = 3 ∧ D = 2) ∨ (a = 1 ∧ b = 2 ∧ D = 6))
    (hleg : @legendreSym p ⟨hp⟩ (-D) = -1)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B))
      (C c * ell a ha ℤ * expand b hb (ramanujanPsi ℤ))) (α : ℕ) :
    SeriesCongMod M
      (mk fun n ↦ f (A * p ^ (2 * α) * n + B + (a + 3 * b) * A * (p ^ (2 * α) - 1) / 24))
      (C (c * ((cuiGuPivot p).negOnePow : ℤ) ^ α) *
        (ell a ha ℤ * expand b hb (ramanujanPsi ℤ))) ∧
    ∀ {j : ℕ}, 1 ≤ j → j ≤ p - 1 → ∀ n : ℕ,
      f (A * p ^ (2 * α + 2) * n + A * p ^ (2 * α + 1) * j + B +
        (a + 3 * b) * A * (p ^ (2 * α + 2) - 1) / 24) ≡ 0 [ZMOD M] :=
  induct_of_dissect_dvd hp (twentyFour_dvd_prime_sq_sub_one hp hp5)
    (by rw [dissect_prime_ell_mul_expand_psi hp hp5 ha hb hab hleg, units_smul_eq_C_mul])
    (fun n ↦ by simpa [mul_assoc] using hbase n) α

/-- Inductive $\ell_a \psi(q^b)$ congruence engine for $(a, b) \in \{(1, 6), (2, 3), (1, 2)\}$ and
primes $p \ge 5$ with $\left(\frac{-D}{p}\right) = -1$ ($D = 18, 2, 6$ respectively). -/
theorem induct_ell_psi {f : ℕ → ℤ} {M c D : ℤ} {A B a b : ℕ} {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : (a = 1 ∧ b = 6 ∧ D = 18) ∨ (a = 2 ∧ b = 3 ∧ D = 2) ∨ (a = 1 ∧ b = 2 ∧ D = 6))
    (hleg : @legendreSym p ⟨hp⟩ (-D) = -1)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B))
      (C c * ell a ha ℤ * expand b hb (ramanujanPsi ℤ))) (α : ℕ) :
    SeriesCongMod M
      (mk fun n ↦ f (A * p ^ (2 * α) * n + B + A * (a + 3 * b) * (p ^ (2 * α) - 1) / 24))
      (C (c * ((cuiGuPivot p).negOnePow : ℤ) ^ α) *
        ell a ha ℤ * expand b hb (ramanujanPsi ℤ)) := by
  have h := (induct_ell_psi_aux hp hp5 ha hb hab hleg hbase α).1
  intro n; simpa [mul_assoc, mul_comm (a + 3 * b) A] using h n

/-- Off-diagonal vanishing corollary of `induct_ell_psi` for $1 \le j \le p - 1$. -/
theorem induct_ell_psi_coeff_zero {f : ℕ → ℤ} {M c D : ℤ} {A B a b : ℕ} {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : (a = 1 ∧ b = 6 ∧ D = 18) ∨ (a = 2 ∧ b = 3 ∧ D = 2) ∨ (a = 1 ∧ b = 2 ∧ D = 6))
    (hleg : @legendreSym p ⟨hp⟩ (-D) = -1)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B))
      (C c * ell a ha ℤ * expand b hb (ramanujanPsi ℤ)))
    (α : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    f (A * p ^ (2 * α + 2) * n + A * p ^ (2 * α + 1) * j + B +
      A * (a + 3 * b) * (p ^ (2 * α + 2) - 1) / 24) ≡ 0 [ZMOD M] := by
  simpa [mul_comm (a + 3 * b) A] using
    (induct_ell_psi_aux hp hp5 ha hb hab hleg hbase α).2 hj1 hjp n

private lemma induct_psi_psi_aux {f : ℕ → ℤ} {M c : ℤ} {A B p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hleg : @legendreSym p ⟨hp⟩ (-2) = -1)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B))
      (C c * ramanujanPsi ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ))) (α : ℕ) :
    SeriesCongMod M (mk fun n ↦ f (A * p ^ (2 * α) * n + B + 3 * A * (p ^ (2 * α) - 1) / 8))
      (C (c * 1 ^ α) * (ramanujanPsi ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ))) ∧
    ∀ {j : ℕ}, 1 ≤ j → j ≤ p - 1 → ∀ n : ℕ,
      f (A * p ^ (2 * α + 2) * n + A * p ^ (2 * α + 1) * j + B +
        3 * A * (p ^ (2 * α + 2) - 1) / 8) ≡ 0 [ZMOD M] :=
  induct_of_dissect_dvd hp (eight_dvd_prime_sq_sub_one hp hp2)
    (by rw [dissect_prime_psi_mul_expand_two_psi hp hp2 hleg, map_one, one_mul])
    (fun n ↦ by simpa [mul_assoc] using hbase n) α

/-- Inductive $\psi(q) \psi(q^2)$ congruence engine for any odd prime $p$ with
$\left(\frac{-2}{p}\right) = -1$. -/
theorem induct_psi_psi {f : ℕ → ℤ} {M c : ℤ} {A B : ℕ} {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hleg : @legendreSym p ⟨hp⟩ (-2) = -1)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B))
      (C c * ramanujanPsi ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ))) (α : ℕ) :
    SeriesCongMod M (mk fun n ↦ f (A * p ^ (2 * α) * n + B + 3 * A * (p ^ (2 * α) - 1) / 8))
      (C c * ramanujanPsi ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) := by
  have h := (induct_psi_psi_aux hp hp2 hleg hbase α).1
  intro n; simpa [mul_assoc] using h n

/-- Off-diagonal vanishing corollary of `induct_psi_psi` for $1 \le j \le p - 1$. -/
theorem induct_psi_psi_coeff_zero {f : ℕ → ℤ} {M c : ℤ} {A B : ℕ} {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hleg : @legendreSym p ⟨hp⟩ (-2) = -1)
    (hbase : SeriesCongMod M (mk fun n ↦ f (A * n + B))
      (C c * ramanujanPsi ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)))
    (α : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    f (A * p ^ (2 * α + 2) * n + A * p ^ (2 * α + 1) * j + B +
      3 * A * (p ^ (2 * α + 2) - 1) / 8) ≡ 0 [ZMOD M] :=
  (induct_psi_psi_aux hp hp2 hleg hbase α).2 hj1 hjp n

end InductiveEngines

end Papers.arxiv_2507_10020
