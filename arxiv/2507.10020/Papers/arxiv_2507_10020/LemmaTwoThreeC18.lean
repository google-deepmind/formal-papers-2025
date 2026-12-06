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

public import Papers.arxiv_2507_10020.Dissections
public import Papers.arxiv_2507_10020.CuiGuDissections
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.NoncommRing

/-!
# Three-Dissection Identity $\eqref{c18}$ of Lemma 2.3 (`arXiv:2507.10020`)

Exact $3$-dissection of $\ell_2 / \ell_1^2$ from Lemma 2.3 of Sabi Biswas and Nipen Saikia,
*Some New Congruences and Partition-Theoretic Interpretations for the Coefficients of Some
Rogers-Ramanujan Type Identities* (`arXiv:2507.10020`), proved under standard Lean axioms:

* `\eqref{c18}` (`ell_two_mul_inv_ell_one_sq_eq_dissect`):
  $\frac{\ell_2}{\ell_1^2} = \frac{\ell_6^4 \ell_9^6}{\ell_3^8 \ell_{18}^3} +
  2 q \frac{\ell_6^3 \ell_9^3}{\ell_3^7} + 4 q^2 \frac{\ell_6^2 \ell_{18}^3}{\ell_3^6}$.

## Source correspondence

Section 2, Lemma 2.3 (`\eqref{c18}`) and Section 4 (`\eqref{31}`) of
`Rogers-Ramanujan-identities.tex` (`arXiv:2507.10020`).
-/

@[expose] public section

open PowerSeries QAnalogue
open scoped Finset PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_10020

attribute [local irreducible] ell

private lemma neg_one_pow_nat (n : ℕ) : (-1 : ℤ) ^ n = ((n : ℤ).negOnePow : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, pow_succ', ih]; ring

private lemma neg_one_pow_natAbs (k : ℤ) : (-1 : ℤ) ^ k.natAbs = (k.negOnePow : ℤ) := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, Int.natAbs_natCast, neg_one_pow_nat]
  | negSucc n =>
    rw [Int.negSucc_eq, Int.natAbs_neg, ← Nat.cast_succ, Int.natAbs_natCast,
      Int.negOnePow_neg, neg_one_pow_nat]

/-! ### Part 1: Auxiliary $3$-Dissection of $\varphi(-q)$ -/

private lemma dvd_one_sub_X_pow_mul_succ {m : ℕ} (hm : m ≠ 0) :
    ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1))) - 1 := by
  intro d; refine ⟨d + 1, fun i hi ↦ ?_⟩
  have h2 : i ≤ m * i := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hm)
  have h3 : m * (i + 1) = m * i + m := by ring
  rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))

private lemma ell_split_six (m : ℕ) (hm : m ≠ 0) :
    ell m hm ℤ =
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * m * n + m))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * m * n + 2 * m))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * m * n + 3 * m))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * m * n + 4 * m))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * m * n + 5 * m))) *
        ell (6 * m) (mul_ne_zero (NeZero.ne 6) hm) ℤ := by
  have hs6 := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (by decide : 6 ≠ 0)
    (dvd_one_sub_X_pow_mul_succ hm)
  rw [← ell_eq_tprod m hm,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hs6
  have hr0 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (6 * n + 0 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * m * n + m)) := by congr 1; funext n; congr 2; ring
  have hr1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (6 * n + 1 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * m * n + 2 * m)) := by congr 1; funext n; congr 2; ring
  have hr2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (6 * n + 2 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * m * n + 3 * m)) := by congr 1; funext n; congr 2; ring
  have hr3 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (6 * n + 3 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * m * n + 4 * m)) := by congr 1; funext n; congr 2; ring
  have hr4 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (6 * n + 4 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * m * n + 5 * m)) := by congr 1; funext n; congr 2; ring
  have hr5 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (6 * n + 5 + 1)))) =
      ell (6 * m) (mul_ne_zero (NeZero.ne 6) hm) ℤ := by
    rw [ell_eq_tprod (6 * m) (mul_ne_zero (NeZero.ne 6) hm)]; congr 1; funext n; congr 2; ring
  rwa [hr0, hr1, hr2, hr3, hr4, hr5] at hs6

private lemma ell_split_three (m : ℕ) (hm : m ≠ 0) :
    ell m hm ℤ =
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * m * n + m))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * m * n + 2 * m))) *
        ell (3 * m) (mul_ne_zero (NeZero.ne 3) hm) ℤ := by
  have hs3 := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (by decide : 3 ≠ 0)
    (dvd_one_sub_X_pow_mul_succ hm)
  rw [← ell_eq_tprod m hm,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hs3
  have ha0 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (3 * n + 0 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * m * n + m)) := by congr 1; funext n; congr 2; ring
  have ha1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (3 * n + 1 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * m * n + 2 * m)) := by congr 1; funext n; congr 2; ring
  have ha2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (3 * n + 2 + 1)))) =
      ell (3 * m) (mul_ne_zero (NeZero.ne 3) hm) ℤ := by
    rw [ell_eq_tprod (3 * m) (mul_ne_zero (NeZero.ne 3) hm)]; congr 1; funext n; congr 2; ring
  rwa [ha0, ha1, ha2] at hs3

private lemma ell_split_two (m : ℕ) (hm : m ≠ 0) :
    ell m hm ℤ =
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * m * n + m))) *
        ell (2 * m) (mul_ne_zero (NeZero.ne 2) hm) ℤ := by
  have hs2 := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (by decide : 2 ≠ 0)
    (dvd_one_sub_X_pow_mul_succ hm)
  rw [← ell_eq_tprod m hm, Finset.prod_range_succ, Finset.prod_range_one] at hs2
  have hb0 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (2 * n + 0 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * m * n + m)) := by congr 1; funext n; congr 2; ring
  have hb1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (2 * n + 1 + 1)))) =
      ell (2 * m) (mul_ne_zero (NeZero.ne 2) hm) ℤ := by
    rw [ell_eq_tprod (2 * m) (mul_ne_zero (NeZero.ne 2) hm)]; congr 1; funext n; congr 2; ring
  rwa [hb0, hb1] at hs2

private lemma thetaF_neg_X_fifteen_neg_X_cube_eq_ell :
    thetaF (-(X : ℤ⟦X⟧) ^ 15) (-(X : ℤ⟦X⟧) ^ 3) =
      ell 3 (NeZero.ne 3) ℤ * ell 18 (NeZero.ne 18) ℤ ^ 2 *
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ) := by
  rw [thetaF_eq_tprod (by simp) (by simp),
    show (-(X : ℤ⟦X⟧) ^ 15) * (-(X : ℤ⟦X⟧) ^ 3) = (X : ℤ⟦X⟧) ^ 18 by ring]
  have h18 : (∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 18) ^ (n + 1))) = ell 18 (NeZero.ne 18) ℤ := by
    rw [ell_eq_tprod 18 (NeZero.ne 18)]; congr 1; funext n; rw [← pow_mul]
  have hp15 : (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 15) * ((X : ℤ⟦X⟧) ^ 18) ^ n)) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (18 * n + 15)) := by
    congr 1; funext n; rw [← pow_mul, neg_mul, ← pow_add, sub_eq_add_neg]; congr 3; ring
  have hp3 : (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 3) * ((X : ℤ⟦X⟧) ^ 18) ^ n)) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (18 * n + 3)) := by
    congr 1; funext n; rw [← pow_mul, neg_mul, ← pow_add, sub_eq_add_neg]; congr 3; ring
  have hs6 := ell_split_six 3 (NeZero.ne 3)
  have hs3 := ell_split_three 6 (NeZero.ne 6)
  have hs2 := ell_split_two 9 (NeZero.ne 9)
  rw [h18, hp15, hp3, mul_assoc]
  generalize (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (18 * n + 3))) = q3 at hs6 ⊢
  generalize (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (18 * n + 6))) = q6 at hs6 hs3 ⊢
  generalize (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (18 * n + 9))) = q9 at hs6 hs2 ⊢
  generalize (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (18 * n + 12))) = q12 at hs6 hs3 ⊢
  generalize (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (18 * n + 15))) = q15 at hs6 ⊢
  have h18_eq : ell 3 (NeZero.ne 3) ℤ * ell 18 (NeZero.ne 18) ℤ =
      q15 * q3 * ell 6 (NeZero.ne 6) ℤ * ell 9 (NeZero.ne 9) ℤ := by
    calc ell 3 (NeZero.ne 3) ℤ * ell 18 (NeZero.ne 18) ℤ
        = (q3 * q6 * q9 * q12 * q15 * ell 18 (NeZero.ne 18) ℤ) * ell 18 (NeZero.ne 18) ℤ := by
          rw [hs6]
      _ = q15 * q3 * (q6 * q12 * ell 18 (NeZero.ne 18) ℤ) * (q9 * ell 18 (NeZero.ne 18) ℤ) := by
          ring
      _ = _ := by rw [← hs3, ← hs2]
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hu9 := isUnit_ell 9 (NeZero.ne 9) ℤ
  calc ell 18 (NeZero.ne 18) ℤ * (q15 * q3)
      = (q15 * q3 * ell 6 (NeZero.ne 6) ℤ * ell 9 (NeZero.ne 9) ℤ) *
          ell 18 (NeZero.ne 18) ℤ *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ) := by
        calc ell 18 (NeZero.ne 18) ℤ * (q15 * q3)
            = (ell 18 (NeZero.ne 18) ℤ * (q15 * q3)) *
                (ell 6 (NeZero.ne 6) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) *
                (ell 9 (NeZero.ne 9) ℤ * Ring.inverse (ell 9 (NeZero.ne 9) ℤ)) := by
              rw [Ring.mul_inverse_cancel _ hu6, Ring.mul_inverse_cancel _ hu9]; ring
          _ = _ := by ring
    _ = _ := by rw [← h18_eq]; ring

private def modThreeIntEquiv : (ℤ ⊕ ℤ) ⊕ ℤ ≃ ℤ where
  toFun
    | Sum.inl (Sum.inl m) => 3 * m
    | Sum.inl (Sum.inr m) => 3 * m + 1
    | Sum.inr m => 3 * m - 1
  invFun k :=
    if k % 3 = 0 then Sum.inl (Sum.inl (k / 3))
    else if k % 3 = 1 then Sum.inl (Sum.inr ((k - 1) / 3))
    else Sum.inr ((k + 1) / 3)
  left_inv x := by
    rcases x with (m | m) | m <;> dsimp only
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (3 * m) % 3 = 0) h)]
      simp only [Sum.inl.injEq]; omega
    · have h0 : ¬(3 * m + 1) % 3 = 0 := by omega
      have h1 : (3 * m + 1) % 3 = 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      simp only [Sum.inl.injEq, Sum.inr.injEq]; omega
    · have h0 : ¬(3 * m - 1) % 3 = 0 := by omega
      have h1 : ¬(3 * m - 1) % 3 = 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      simp only [Sum.inr.injEq]; omega
  right_inv k := by
    dsimp only
    have hdiv := Int.mul_ediv_add_emod k 3
    have hdiv1 := Int.mul_ediv_add_emod (k - 1) 3
    have hdiv2 := Int.mul_ediv_add_emod (k + 1) 3
    by_cases h0 : k % 3 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]; dsimp only [Sum.elim_inl]; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      by_cases h1 : k % 3 = 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
        dsimp only [Sum.elim_inl, Sum.elim_inr]; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]; dsimp only [Sum.elim_inr]; omega

private lemma hasSum_phi_neg_mod0 :
    HasSum (fun m : ℤ ↦ (3 * m).negOnePow • (X : ℤ⟦X⟧) ^ (3 * m).natAbs ^ 2)
      (ell 9 (NeZero.ne 9) ℤ ^ 2 * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)) := by
  have he := hasSum_expand (hasSum_rescale (hasSum_ramanujanPhi (R := ℤ)) (-1)) 9 (NeZero.ne 9)
  rw [rescale_neg_one_ramanujanPhi_eq_ell_quot, map_mul,
    expand_ell_pow (NeZero.ne 9) one_ne_zero (NeZero.ne 9) rfl 2,
    expand_ringInverse_unit (NeZero.ne 9) (isUnit_ell 2 (NeZero.ne 2) ℤ),
    expand_ell_to (NeZero.ne 9) (NeZero.ne 2) (NeZero.ne 18) rfl ℤ] at he
  refine he.congr_fun fun m ↦ ?_
  have hsign : (3 * m).negOnePow = m.negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨m, by ring⟩
  rw [units_smul_eq_C_mul, hsign, map_pow, rescale_X, map_neg, map_one, neg_one_mul, neg_pow,
    map_mul, map_pow, show expand 9 (NeZero.ne 9) (-1 : ℤ⟦X⟧) = -1 by simp,
    map_pow, expand_X, ← pow_mul, ← neg_one_pow_natAbs m, map_pow, map_neg, map_one]
  have hpow9 : (3 * m).natAbs ^ 2 = 9 * m.natAbs ^ 2 := by
    rw [Int.natAbs_mul]; change (3 * m.natAbs) ^ 2 = 9 * m.natAbs ^ 2; ring
  have hpar : (-1 : ℤ⟦X⟧) ^ (m.natAbs ^ 2) = (-1 : ℤ⟦X⟧) ^ m.natAbs := by
    have hm2 : Even (m.natAbs ^ 2) ↔ Even m.natAbs :=
      Nat.even_pow.trans (and_iff_left two_ne_zero)
    rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]
    simp only [hm2]
  rw [hpar, hpow9]

private lemma hasSum_phi_neg_mod1 :
    HasSum (fun m : ℤ ↦ (3 * m + 1).negOnePow • (X : ℤ⟦X⟧) ^ (3 * m + 1).natAbs ^ 2)
      (-(X * (ell 3 (NeZero.ne 3) ℤ * ell 18 (NeZero.ne 18) ℤ ^ 2 *
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ)))) := by
  rw [← thetaF_neg_X_fifteen_neg_X_cube_eq_ell]
  have hj := hasSum_jacobiTerm (by simp : constantCoeff (-(X : ℤ⟦X⟧) ^ 15) = 0)
    (by simp : constantCoeff (-(X : ℤ⟦X⟧) ^ 3) = 0)
  rw [thetaF_def, hj.tsum_eq]
  refine (hj.mul_left (X : ℤ⟦X⟧)).neg.congr_fun fun m ↦ ?_
  have hsign : (3 * m + 1).negOnePow = -m.negOnePow := by
    rw [Int.negOnePow_add, Int.negOnePow_one, mul_neg_one, neg_inj, Int.negOnePow_eq_iff]
    exact ⟨m, by ring⟩
  have hm_sign : (-1 : ℤ⟦X⟧) ^ m.natAbs = C (m.negOnePow : ℤ) := by
    rw [← neg_one_pow_natAbs m, map_pow, map_neg, map_one]
  rw [jacobiTerm_neg_neg, hm_sign, units_smul_eq_C_mul, hsign, Units.val_neg, map_neg, neg_mul,
    neg_inj]
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add,
      ← mul_assoc (X : ℤ⟦X⟧)]
    rw [mul_comm (X : ℤ⟦X⟧) (C _), mul_assoc (C _), ← pow_succ']; congr 2
    have h1' : 2 * (n * (n + 1) / 2) = n * (n + 1) := two_mul_nat_tri n
    have h2' : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      cases n with | zero => simp | succ k =>
        simp only [Nat.add_sub_cancel, mul_comm (k + 1)]; exact two_mul_nat_tri k
    have habs : (3 * (n : ℤ) + 1).natAbs = 3 * n + 1 := by
      exact_mod_cast Int.natAbs_natCast (3 * n + 1)
    rw [habs]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel] at h2' ⊢
      ring_nf at h1' h2' ⊢; omega
  | negSucc n =>
    simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add, ← mul_assoc (X : ℤ⟦X⟧)]
    rw [mul_comm (X : ℤ⟦X⟧) (C _), mul_assoc (C _), ← pow_succ']; congr 2
    have h1' : 2 * (n * (n + 1) / 2) = n * (n + 1) := two_mul_nat_tri n
    have h2' : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := by
      have h := two_mul_nat_tri (n + 1); rwa [show n + 1 + 1 = n + 2 by omega] at h
    have habs : (3 * Int.negSucc n + 1).natAbs = 3 * n + 2 := by
      rw [Int.negSucc_eq,
        show 3 * (-((n : ℤ) + 1)) + 1 = -((3 * n + 2 : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_neg, Int.natAbs_natCast]
    rw [habs]
    ring_nf at h1' h2' ⊢; omega

private lemma hasSum_phi_neg_mod2 :
    HasSum (fun m : ℤ ↦ (3 * m - 1).negOnePow • (X : ℤ⟦X⟧) ^ (3 * m - 1).natAbs ^ 2)
      (-(X * (ell 3 (NeZero.ne 3) ℤ * ell 18 (NeZero.ne 18) ℤ ^ 2 *
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ)))) := by
  refine ((Equiv.neg ℤ).hasSum_iff.mpr hasSum_phi_neg_mod1).congr_fun fun m ↦ ?_
  simp only [Function.comp_def, Equiv.neg_apply]
  have hneg : 3 * -m + 1 = -(3 * m - 1) := by ring
  rw [hneg, Int.negOnePow_neg, Int.natAbs_neg]

private lemma hasSum_coeff_eq_sum_Icc {g : ℤ → ℤ⟦X⟧} {A : ℤ⟦X⟧} (hg : HasSum g A) (d : ℕ)
    (hvan : ∀ k : ℤ, k ∉ Finset.Icc (-(d : ℤ)) d → (g k).coeff d = 0) :
    A.coeff d = ∑ k ∈ Finset.Icc (-(d : ℤ)) d, (g k).coeff d :=
  (hg.map (PowerSeries.coeff d) (WithPiTopology.continuous_coeff ℤ d)).unique
    (hasSum_sum_of_ne_finset_zero hvan)

private lemma phi_neg_term_coeff_zero_of_not_mem_Icc (d : ℕ) {k : ℤ}
    (hk : k ∉ Finset.Icc (-(d : ℤ)) d) :
    ((k.negOnePow • (X : ℤ⟦X⟧) ^ k.natAbs ^ 2).coeff d) = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rw [units_smul_eq_C_mul, coeff_C_mul, coeff_X_pow]
  have hne : d ≠ k.natAbs ^ 2 := by
    have h1 : d < k.natAbs := by omega
    have h2 : k.natAbs ≤ k.natAbs ^ 2 := Nat.le_self_pow two_ne_zero _
    omega
  simp [hne]

-- Three-dissection of φ(-q) via Jacobi triple product and mod-3 integer partitioning.
private lemma rescale_neg_one_ramanujanPhi_eq_dissect_three :
    ell 1 one_ne_zero ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
      ell 9 (NeZero.ne 9) ℤ ^ 2 * Ring.inverse (ell 18 (NeZero.ne 18) ℤ) -
        2 • (X * (ell 3 (NeZero.ne 3) ℤ * ell 18 (NeZero.ne 18) ℤ ^ 2 *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ))) := by
  rw [← rescale_neg_one_ramanujanPhi_eq_ell_quot]
  have hphi := hasSum_rescale (hasSum_ramanujanPhi (R := ℤ)) (-1)
  let F : ℤ → ℤ⟦X⟧ := fun k ↦ k.negOnePow • (X : ℤ⟦X⟧) ^ k.natAbs ^ 2
  have hphi_re : HasSum F (rescale (-1) (ramanujanPhi ℤ)) := by
    refine hphi.congr_fun fun k ↦ ?_
    have hpar : (-1 : ℤ⟦X⟧) ^ (k.natAbs ^ 2) = (-1 : ℤ⟦X⟧) ^ k.natAbs := by
      have hm2 : Even (k.natAbs ^ 2) ↔ Even k.natAbs :=
        Nat.even_pow.trans (and_iff_left two_ne_zero)
      rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]; simp only [hm2]
    dsimp only [F]
    rw [map_pow, rescale_X, map_neg, map_one, neg_one_mul, neg_pow, hpar, units_smul_eq_C_mul,
      ← neg_one_pow_natAbs k, map_pow, map_neg, map_one]
  refine PowerSeries.ext fun d ↦ ?_
  set S := Finset.Icc (-(d : ℤ)) d
  have hL : (rescale (-1) (ramanujanPhi ℤ)).coeff d = ∑ k ∈ S, (F k).coeff d :=
    hasSum_coeff_eq_sum_Icc hphi_re d fun k hk ↦ phi_neg_term_coeff_zero_of_not_mem_Icc d hk
  have h0 : (ell 9 (NeZero.ne 9) ℤ ^ 2 * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)).coeff d =
      ∑ m ∈ S, (F (3 * m)).coeff d :=
    hasSum_coeff_eq_sum_Icc hasSum_phi_neg_mod0 d fun m hm ↦
      phi_neg_term_coeff_zero_of_not_mem_Icc d fun hm3 ↦ hm (by
        simp only [Finset.mem_Icc] at hm3 ⊢; omega)
  have h1 : (-(X * (ell 3 (NeZero.ne 3) ℤ * ell 18 (NeZero.ne 18) ℤ ^ 2 *
      Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ)))).coeff d =
      ∑ m ∈ S, (F (3 * m + 1)).coeff d :=
    hasSum_coeff_eq_sum_Icc hasSum_phi_neg_mod1 d fun m hm ↦
      phi_neg_term_coeff_zero_of_not_mem_Icc d fun hm3 ↦ hm (by
        simp only [Finset.mem_Icc] at hm3 ⊢; omega)
  have h2 : (-(X * (ell 3 (NeZero.ne 3) ℤ * ell 18 (NeZero.ne 18) ℤ ^ 2 *
      Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ)))).coeff d =
      ∑ m ∈ S, (F (3 * m - 1)).coeff d :=
    hasSum_coeff_eq_sum_Icc hasSum_phi_neg_mod2 d fun m hm ↦
      phi_neg_term_coeff_zero_of_not_mem_Icc d fun hm3 ↦ hm (by
        simp only [Finset.mem_Icc] at hm3 ⊢; omega)
  set S3 := Finset.Icc (-(3 * (d : ℤ) + 1)) (3 * (d : ℤ) + 1)
  have hS_eq_S3 : ∑ k ∈ S, (F k).coeff d = ∑ k ∈ S3, (F k).coeff d :=
    Finset.sum_subset (fun k hk ↦ by simp only [S, S3, Finset.mem_Icc] at hk ⊢; omega)
      fun k _ hkS ↦ phi_neg_term_coeff_zero_of_not_mem_Icc d hkS
  have hsplit : ∑ k ∈ S3, (F k).coeff d =
      (∑ k ∈ S3.filter fun k ↦ k % 3 = 0, (F k).coeff d) +
      ((∑ k ∈ S3.filter fun k ↦ k % 3 = 1, (F k).coeff d) +
       (∑ k ∈ S3.filter fun k ↦ k % 3 = 2, (F k).coeff d)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S3 (fun k : ℤ ↦ k % 3 = 0)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (S3.filter fun k : ℤ ↦ ¬ k % 3 = 0)
      (fun k : ℤ ↦ k % 3 = 1)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hk, _⟩, h1'⟩; exact ⟨hk, h1'⟩
      · rintro ⟨hk, h1'⟩; exact ⟨⟨hk, by omega⟩, h1'⟩
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hk, h0'⟩, h1'⟩; exact ⟨hk, by omega⟩
      · rintro ⟨hk, h2'⟩; exact ⟨⟨hk, by omega⟩, by omega⟩
  have hb0 : ∑ m ∈ S, (F (3 * m)).coeff d =
      ∑ k ∈ S3.filter fun k ↦ k % 3 = 0, (F k).coeff d :=
    Finset.sum_nbij' (fun m ↦ 3 * m) (fun k ↦ k / 3)
      (fun m hm ↦ by simp only [S, S3, Finset.mem_Icc, Finset.mem_filter] at hm ⊢; omega)
      (fun k hk ↦ by simp only [S, S3, Finset.mem_Icc, Finset.mem_filter] at hk ⊢; omega)
      (fun m _ ↦ by omega)
      (fun k hk ↦ by simp only [Finset.mem_filter] at hk; omega)
      (fun _ _ ↦ rfl)
  have hb1 : ∑ m ∈ S, (F (3 * m + 1)).coeff d =
      ∑ k ∈ S3.filter fun k ↦ k % 3 = 1, (F k).coeff d :=
    Finset.sum_nbij' (fun m ↦ 3 * m + 1) (fun k ↦ (k - 1) / 3)
      (fun m hm ↦ by simp only [S, S3, Finset.mem_Icc, Finset.mem_filter] at hm ⊢; omega)
      (fun k hk ↦ by simp only [S, S3, Finset.mem_Icc, Finset.mem_filter] at hk ⊢; omega)
      (fun m _ ↦ by omega)
      (fun k hk ↦ by simp only [Finset.mem_filter] at hk; omega)
      (fun _ _ ↦ rfl)
  have hb2 : ∑ m ∈ S, (F (3 * m - 1)).coeff d =
      ∑ k ∈ S3.filter fun k ↦ k % 3 = 2, (F k).coeff d :=
    Finset.sum_nbij' (fun m ↦ 3 * m - 1) (fun k ↦ (k + 1) / 3)
      (fun m hm ↦ by simp only [S, S3, Finset.mem_Icc, Finset.mem_filter] at hm ⊢; omega)
      (fun k hk ↦ by simp only [S, S3, Finset.mem_Icc, Finset.mem_filter] at hk ⊢; omega)
      (fun m _ ↦ by omega)
      (fun k hk ↦ by simp only [Finset.mem_filter] at hk; omega)
      (fun _ _ ↦ rfl)
  rw [hL, hS_eq_S3, hsplit, ← hb0, ← hb1, ← hb2, ← h0, ← h1, ← h2,
    map_sub, two_nsmul, sub_eq_add_neg, map_add, map_neg]
  ring

/-! ### Part 2: Matrix Cube-Root Twist and Identity $\eqref{c18}$ -/

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℤ

private def omega : Mat2 := !![0, -1; 1, -1]

private lemma omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma omega_cube : omega ^ 3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma omega_comm_map (f : ℤ⟦X⟧) :
    C omega * PowerSeries.map (Int.castRingHom Mat2) f =
      PowerSeries.map (Int.castRingHom Mat2) f * C omega := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [coeff_C_mul, coeff_mul_C, coeff_map, eq_intCast]
  exact (Int.cast_commute (PowerSeries.coeff n f) omega).symm

private lemma mat2_cube_prod {a b : Mat2⟦X⟧}
    (ha : C omega * a = a * C omega) (hb : C omega * b = b * C omega) (hab : a * b = b * a) :
    (a + b) * (a + C omega * b) * (a + C (omega ^ 2) * b) = a ^ 3 + b ^ 3 := by
  have ha2 : C (omega ^ 2) * a = a * C (omega ^ 2) := by
    rw [map_pow, sq, mul_assoc, ha, ← mul_assoc, ha, mul_assoc]
  have hb2 : C (omega ^ 2) * b = b * C (omega ^ 2) := by
    rw [map_pow, sq, mul_assoc, hb, ← mul_assoc, hb, mul_assoc]
  have h1 : (a + b) * (a + C omega * b) =
      a ^ 2 + (1 + C omega) * (a * b) + C omega * b ^ 2 := by
    calc (a + b) * (a + C omega * b)
        = a * a + a * (C omega * b) + b * a + b * (C omega * b) := by noncomm_ring
      _ = a ^ 2 + (C omega * a) * b + a * b + (b * C omega) * b := by
          rw [sq, ← mul_assoc a (C omega) b, ← ha, hab, mul_assoc b (C omega) b]
      _ = a ^ 2 + (1 + C omega) * (a * b) + C omega * b ^ 2 := by
          rw [← hb, sq b]; noncomm_ring
  have h2 : (a ^ 2 + (1 + C omega) * (a * b) + C omega * b ^ 2) * (a + C (omega ^ 2) * b) =
      a ^ 3 + C (omega ^ 2 + omega + 1) * (a ^ 2 * b) +
        C (omega * (omega ^ 2 + omega + 1)) * (a * b ^ 2) + C (omega ^ 3) * b ^ 3 := by
    have h1w : (1 + C omega) * a = a * (1 + C omega) := by
      calc (1 + C omega) * a = a + C omega * a := by noncomm_ring
        _ = a + a * C omega := by rw [ha]
        _ = a * (1 + C omega) := by noncomm_ring
    calc (a ^ 2 + (1 + C omega) * (a * b) + C omega * b ^ 2) * (a + C (omega ^ 2) * b)
        = a ^ 2 * a + a ^ 2 * (C (omega ^ 2) * b) + ((1 + C omega) * a) * (b * a) +
            (1 + C omega) * (a * (b * C (omega ^ 2))) * b +
            (C omega * (b ^ 2 * a)) + (C omega * b ^ 2) * (C (omega ^ 2) * b) := by
          noncomm_ring
      _ = a ^ 3 + C (omega ^ 2) * (a ^ 2 * b) + (1 + C omega) * (a ^ 2 * b) +
            (1 + C omega) * C (omega ^ 2) * (a * b ^ 2) +
            C omega * (a * b ^ 2) + (C omega * C (omega ^ 2)) * b ^ 3 := by
          have ha_sq2 : a ^ 2 * C (omega ^ 2) = C (omega ^ 2) * a ^ 2 := by
            rw [sq, mul_assoc, ← ha2, ← mul_assoc, ← ha2, mul_assoc]
          have hb2_w2 : b ^ 2 * C (omega ^ 2) = C (omega ^ 2) * b ^ 2 := by
            rw [sq, mul_assoc, ← hb2, ← mul_assoc, ← hb2, mul_assoc]
          have hb2_a : b ^ 2 * a = a * b ^ 2 := by
            rw [sq, mul_assoc, ← hab, ← mul_assoc, ← hab, mul_assoc]
          rw [show a ^ 2 * a = a ^ 3 by rw [← pow_succ],
            ← mul_assoc (a ^ 2) (C (omega ^ 2)) b, ha_sq2, mul_assoc (C (omega ^ 2)),
            h1w, ← hab, ← mul_assoc (a * (1 + C omega)) a b, ← h1w,
            mul_assoc (1 + C omega) a a, ← sq, mul_assoc (1 + C omega) (a ^ 2) b,
            ← hb2, ← mul_assoc a (C (omega ^ 2)) b, ← ha2, mul_assoc (C (omega ^ 2)) a b,
            ← mul_assoc (1 + C omega), ← mul_assoc (1 + C omega) (C (omega ^ 2)) (a * b),
            mul_assoc ((1 + C omega) * C (omega ^ 2)) (a * b) b,
            mul_assoc a b b, ← sq,
            hb2_a, ← mul_assoc (C omega * b ^ 2), mul_assoc (C omega) (b ^ 2), hb2_w2,
            ← mul_assoc (C omega) (C (omega ^ 2)), mul_assoc (C omega * C (omega ^ 2)) (b ^ 2) b,
            show b ^ 2 * b = b ^ 3 by rw [← pow_succ]]
      _ = a ^ 3 + C (omega ^ 2 + omega + 1) * (a ^ 2 * b) +
            C (omega * (omega ^ 2 + omega + 1)) * (a * b ^ 2) + C (omega ^ 3) * b ^ 3 := by
          simp only [map_add, map_mul, map_pow, map_one]; noncomm_ring
  rw [h1, h2, omega_sq_add_omega_add_one, omega_cube, mul_zero, map_zero, zero_mul, zero_mul,
    map_one, one_mul, add_zero, add_zero]

private lemma mat2_one_sub_prod (n : ℕ) :
    (1 - (X : Mat2⟦X⟧) ^ n) * (1 - C omega * (X : Mat2⟦X⟧) ^ n) *
        (1 - C (omega ^ 2) * (X : Mat2⟦X⟧) ^ n) =
      1 - (X : Mat2⟦X⟧) ^ (3 * n) := by
  have hx : C omega * (X : Mat2⟦X⟧) ^ n = (X : Mat2⟦X⟧) ^ n * C omega :=
    PowerSeries.ext fun d ↦ by simp [coeff_C_mul, coeff_mul_C]
  have h := mat2_cube_prod (a := (1 : Mat2⟦X⟧)) (b := -(X : Mat2⟦X⟧) ^ n)
    (by simp) (by rw [mul_neg, neg_mul, hx]) (by simp)
  have hb3 : (-(X : Mat2⟦X⟧) ^ n) ^ 3 = -(X : Mat2⟦X⟧) ^ (3 * n) := by
    rw [pow_three, neg_mul, mul_neg, neg_mul, neg_neg, ← pow_add, ← pow_add,
      show n + (n + n) = 3 * n by omega]
  rw [mul_neg, mul_neg, ← sub_eq_add_neg (1 : Mat2⟦X⟧), ← sub_eq_add_neg (1 : Mat2⟦X⟧),
    one_pow, hb3, ← sub_eq_add_neg] at h
  exact h

/-- Ring homomorphism `ℤ⟦X⟧ →+* Mat2⟦X⟧` twisting the `n`-th coefficient by `c ^ n`. -/
private noncomputable def twist (c : Mat2) : ℤ⟦X⟧ →+* Mat2⟦X⟧ where
  toFun f := PowerSeries.mk fun n ↦ c ^ n * ((PowerSeries.coeff n f : ℤ) : Mat2)
  map_one' := PowerSeries.ext fun n ↦ by
    cases n with
    | zero => simp [PowerSeries.coeff_mk]
    | succ k => simp [PowerSeries.coeff_mk]
  map_mul' f g := PowerSeries.ext fun n ↦ by
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hadd : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
    rw [← hadd, pow_add, Int.cast_mul]
    have hc := Int.cast_commute (PowerSeries.coeff k.1 f) (c ^ k.2)
    calc c ^ k.1 * c ^ k.2 *
          (((PowerSeries.coeff k.1 f : ℤ) : Mat2) * ((PowerSeries.coeff k.2 g : ℤ) : Mat2))
        = c ^ k.1 * (c ^ k.2 * ((PowerSeries.coeff k.1 f : ℤ) : Mat2)) *
            ((PowerSeries.coeff k.2 g : ℤ) : Mat2) := by noncomm_ring
      _ = c ^ k.1 * (((PowerSeries.coeff k.1 f : ℤ) : Mat2) * c ^ k.2) *
            ((PowerSeries.coeff k.2 g : ℤ) : Mat2) := by rw [← hc.eq]
      _ = c ^ k.1 * ((PowerSeries.coeff k.1 f : ℤ) : Mat2) *
            (c ^ k.2 * ((PowerSeries.coeff k.2 g : ℤ) : Mat2)) := by noncomm_ring
  map_zero' := PowerSeries.ext fun n ↦ by simp [PowerSeries.coeff_mk]
  map_add' f g := PowerSeries.ext fun n ↦ by simp [PowerSeries.coeff_mk, mul_add]

private noncomputable def mat2Cast : ℤ⟦X⟧ →+* Mat2⟦X⟧ :=
  PowerSeries.map (Int.castRingHom Mat2)

private lemma coeff_mat2Cast (f : ℤ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (mat2Cast f) = ((PowerSeries.coeff n f : ℤ) : Mat2) := by
  simp [mat2Cast, coeff_map, eq_intCast]

private lemma mat2Cast_X : mat2Cast (X : ℤ⟦X⟧) = (X : Mat2⟦X⟧) := by
  ext d; simp [coeff_mat2Cast, PowerSeries.coeff_X]

private lemma coeff_twist (c : Mat2) (f : ℤ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (twist c f) = c ^ n * ((PowerSeries.coeff n f : ℤ) : Mat2) := by
  dsimp only [twist]; simp [PowerSeries.coeff_mk]

private lemma twist_X (c : Mat2) : twist c X = C c * X :=
  PowerSeries.ext fun n ↦ by
    cases n with
    | zero => simp [coeff_twist]
    | succ k =>
      cases k with
      | zero => simp [coeff_twist]
      | succ m => simp [coeff_twist, PowerSeries.coeff_X]

private lemma twist_expand_three (c : Mat2) (hc : c ^ 3 = 1) (g : ℤ⟦X⟧) :
    twist c (expand 3 (NeZero.ne 3) g) =
      mat2Cast (expand 3 (NeZero.ne 3) g) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_twist, coeff_mat2Cast]
  by_cases h3 : 3 ∣ n
  · obtain ⟨k, rfl⟩ := h3
    rw [pow_mul, hc, one_pow, one_mul]
  · rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) g h3, Int.cast_zero, mul_zero]

private lemma twist_comm_mat2Cast (c : Mat2) (f g : ℤ⟦X⟧) :
    mat2Cast f * twist c g = twist c g * mat2Cast f := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [PowerSeries.coeff_mul, coeff_mat2Cast, coeff_twist]
  refine Finset.sum_nbij' (fun k ↦ (k.2, k.1)) (fun k ↦ (k.2, k.1))
    (fun k hk ↦ Finset.mem_antidiagonal.mpr (add_comm k.1 k.2 ▸ Finset.mem_antidiagonal.mp hk))
    (fun k hk ↦ Finset.mem_antidiagonal.mpr (add_comm k.1 k.2 ▸ Finset.mem_antidiagonal.mp hk))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun k _ ↦ ?_
  dsimp only
  exact (Int.cast_commute (PowerSeries.coeff k.1 f)
    (c ^ k.2 * ((PowerSeries.coeff k.2 g : ℤ) : Mat2))).eq

private lemma twist_comm_twist (c₁ c₂ : Mat2) (hc : c₁ * c₂ = c₂ * c₁) (f g : ℤ⟦X⟧) :
    twist c₁ f * twist c₂ g = twist c₂ g * twist c₁ f := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [PowerSeries.coeff_mul, coeff_twist]
  refine Finset.sum_nbij' (fun k ↦ (k.2, k.1)) (fun k ↦ (k.2, k.1))
    (fun k hk ↦ Finset.mem_antidiagonal.mpr (add_comm k.1 k.2 ▸ Finset.mem_antidiagonal.mp hk))
    (fun k hk ↦ Finset.mem_antidiagonal.mpr (add_comm k.1 k.2 ▸ Finset.mem_antidiagonal.mp hk))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun k _ ↦ ?_
  dsimp only
  have hc1 := Int.cast_commute (PowerSeries.coeff k.1 f) (c₂ ^ k.2)
  have hc2 := Int.cast_commute (PowerSeries.coeff k.2 g) (c₁ ^ k.1)
  have hfg : ((PowerSeries.coeff k.1 f : ℤ) : Mat2) * ((PowerSeries.coeff k.2 g : ℤ) : Mat2) =
      ((PowerSeries.coeff k.2 g : ℤ) : Mat2) * ((PowerSeries.coeff k.1 f : ℤ) : Mat2) :=
    (Int.cast_commute (PowerSeries.coeff k.1 f)
      ((PowerSeries.coeff k.2 g : ℤ) : Mat2)).eq
  have hpow : c₁ ^ k.1 * c₂ ^ k.2 = c₂ ^ k.2 * c₁ ^ k.1 := by
    induction k.1 with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, (Commute.pow_right hc k.2).eq, mul_assoc]
  calc c₁ ^ k.1 * ((PowerSeries.coeff k.1 f : ℤ) : Mat2) *
        (c₂ ^ k.2 * ((PowerSeries.coeff k.2 g : ℤ) : Mat2))
      = c₁ ^ k.1 * (((PowerSeries.coeff k.1 f : ℤ) : Mat2) * c₂ ^ k.2) *
          ((PowerSeries.coeff k.2 g : ℤ) : Mat2) := by noncomm_ring
    _ = (c₁ ^ k.1 * c₂ ^ k.2) *
          (((PowerSeries.coeff k.1 f : ℤ) : Mat2) *
            ((PowerSeries.coeff k.2 g : ℤ) : Mat2)) := by rw [hc1.eq]; noncomm_ring
    _ = (c₂ ^ k.2 * c₁ ^ k.1) *
          (((PowerSeries.coeff k.2 g : ℤ) : Mat2) *
            ((PowerSeries.coeff k.1 f : ℤ) : Mat2)) := by rw [hpow, hfg]
    _ = c₂ ^ k.2 * (c₁ ^ k.1 * ((PowerSeries.coeff k.2 g : ℤ) : Mat2)) *
          ((PowerSeries.coeff k.1 f : ℤ) : Mat2) := by noncomm_ring
    _ = c₂ ^ k.2 * ((PowerSeries.coeff k.2 g : ℤ) : Mat2) *
          (c₁ ^ k.1 * ((PowerSeries.coeff k.1 f : ℤ) : Mat2)) := by rw [← hc2.eq]; noncomm_ring

private noncomputable def mat2SeqProd (a : ℕ → Mat2⟦X⟧) : ℕ → Mat2⟦X⟧
  | 0 => 1
  | n + 1 => mat2SeqProd a n * a n

private lemma mat2SeqProd_comm_right {a : ℕ → Mat2⟦X⟧} {y : Mat2⟦X⟧}
    (hcomm : ∀ i, a i * y = y * a i) (n : ℕ) :
    mat2SeqProd a n * y = y * mat2SeqProd a n := by
  induction n with
  | zero => simp [mat2SeqProd]
  | succ k ih =>
    calc mat2SeqProd a (k + 1) * y
        = mat2SeqProd a k * (a k * y) := by simp only [mat2SeqProd, mul_assoc]
      _ = mat2SeqProd a k * (y * a k) := by rw [hcomm k]
      _ = (mat2SeqProd a k * y) * a k := by simp only [mul_assoc]
      _ = y * mat2SeqProd a (k + 1) := by rw [ih, mat2SeqProd, mul_assoc]

private lemma mat2SeqProd_mul {a b : ℕ → Mat2⟦X⟧}
    (hcomm : ∀ i j, a i * b j = b j * a i) (n : ℕ) :
    mat2SeqProd a n * mat2SeqProd b n = mat2SeqProd (fun i ↦ a i * b i) n := by
  induction n with
  | zero => simp [mat2SeqProd]
  | succ k ih =>
    simp only [mat2SeqProd]
    have h1 := mat2SeqProd_comm_right (fun j ↦ (hcomm k j).symm) k
    calc (mat2SeqProd a k * a k) * (mat2SeqProd b k * b k)
        = mat2SeqProd a k * ((a k * mat2SeqProd b k) * b k) := by simp only [mul_assoc]
      _ = mat2SeqProd a k * ((mat2SeqProd b k * a k) * b k) := by rw [← h1]
      _ = (mat2SeqProd a k * mat2SeqProd b k) * (a k * b k) := by simp only [mul_assoc]
      _ = _ := by rw [ih]

private lemma mat2SeqProd_three_group (a : ℕ → Mat2⟦X⟧) (n : ℕ) :
    mat2SeqProd a (3 * n) =
      mat2SeqProd (fun k ↦ a (3 * k) * a (3 * k + 1) * a (3 * k + 2)) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : 3 * (k + 1) = (3 * k + 2) + 1 := by ring
    have h2 : 3 * k + 2 = (3 * k + 1) + 1 := by ring
    rw [h1, mat2SeqProd, h2, mat2SeqProd, mat2SeqProd, ih, mat2SeqProd]
    noncomm_ring

private lemma X_pow_dvd_mat2SeqProd_step {a : ℕ → Mat2⟦X⟧}
    (ha : ∀ i, (X : Mat2⟦X⟧) ^ (i + 1) ∣ a i - 1) {k n : ℕ} (hkn : k ≤ n) :
    (X : Mat2⟦X⟧) ^ (k + 1) ∣ mat2SeqProd a n - mat2SeqProd a k := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · simp
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hid : mat2SeqProd a (m + 1) - mat2SeqProd a k =
          (mat2SeqProd a m - mat2SeqProd a k) + mat2SeqProd a m * (a m - 1) := by
        simp only [mat2SeqProd]; noncomm_ring
      have hcommX : (X : Mat2⟦X⟧) ^ (k + 1) * mat2SeqProd a m =
          mat2SeqProd a m * (X : Mat2⟦X⟧) ^ (k + 1) := by
        have hX : (X : Mat2⟦X⟧) * mat2SeqProd a m = mat2SeqProd a m * (X : Mat2⟦X⟧) := by
          ext d; cases d <;> simp
        exact (Commute.pow_left hX (k + 1)).eq
      obtain ⟨q, hq⟩ := dvd_trans (pow_dvd_pow (X : Mat2⟦X⟧) (by omega : k + 1 ≤ m + 1)) (ha m)
      rw [hid]
      refine dvd_add (ih hkm) ⟨mat2SeqProd a m * q, ?_⟩
      rw [hq, ← mul_assoc, ← hcommX, mul_assoc]

private lemma coeff_mat2SeqProd_eq {a : ℕ → Mat2⟦X⟧}
    (ha : ∀ i, (X : Mat2⟦X⟧) ^ (i + 1) ∣ a i - 1) {d n : ℕ} (hdn : d < n) :
    PowerSeries.coeff d (mat2SeqProd a n) =
      PowerSeries.coeff d (mat2SeqProd a (d + 1)) := by
  obtain ⟨q, hq⟩ := X_pow_dvd_mat2SeqProd_step ha (Nat.succ_le_of_lt hdn)
  have heq : mat2SeqProd a n = mat2SeqProd a (d + 1) + (X : Mat2⟦X⟧) ^ (d + 2) * q := by
    calc mat2SeqProd a n = mat2SeqProd a (d + 1) + (mat2SeqProd a n - mat2SeqProd a (d + 1)) := by
          noncomm_ring
      _ = _ := by rw [hq]
  have hzero : PowerSeries.coeff d ((X : Mat2⟦X⟧) ^ (d + 2) * q) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hadd := Finset.mem_antidiagonal.mp hk
    rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun _ ↦ by omega), zero_mul]
  rw [heq, map_add, hzero, add_zero]

private noncomputable def mat2InfProd (a : ℕ → Mat2⟦X⟧) : Mat2⟦X⟧ :=
  PowerSeries.mk fun d ↦ PowerSeries.coeff d (mat2SeqProd a (d + 1))

private lemma coeff_mat2InfProd_of_lt {a : ℕ → Mat2⟦X⟧}
    (ha : ∀ i, (X : Mat2⟦X⟧) ^ (i + 1) ∣ a i - 1) {d n : ℕ} (hdn : d < n) :
    PowerSeries.coeff d (mat2InfProd a) = PowerSeries.coeff d (mat2SeqProd a n) := by
  rw [mat2InfProd, coeff_mk, coeff_mat2SeqProd_eq ha hdn]

private lemma mat2InfProd_mul {a b : ℕ → Mat2⟦X⟧}
    (ha : ∀ i, (X : Mat2⟦X⟧) ^ (i + 1) ∣ a i - 1)
    (hb : ∀ i, (X : Mat2⟦X⟧) ^ (i + 1) ∣ b i - 1)
    (hcomm : ∀ i j, a i * b j = b j * a i) :
    mat2InfProd a * mat2InfProd b = mat2InfProd (fun i ↦ a i * b i) := by
  have hab : ∀ i, (X : Mat2⟦X⟧) ^ (i + 1) ∣ a i * b i - 1 := fun i ↦ by
    have hid : a i * b i - 1 = (a i - 1) * b i + (b i - 1) := by noncomm_ring
    rw [hid]; exact dvd_add (dvd_mul_of_dvd_left (ha i) _) (hb i)
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_mat2InfProd_of_lt hab (Nat.lt_succ_self d), ← mat2SeqProd_mul hcomm (d + 1),
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : k.1 < d + 1 :=
    Nat.lt_succ_of_le ((Finset.mem_antidiagonal.mp hk) ▸ Nat.le_add_right k.1 k.2)
  have hk2 : k.2 < d + 1 :=
    Nat.lt_succ_of_le ((Finset.mem_antidiagonal.mp hk) ▸ Nat.le_add_left k.2 k.1)
  rw [coeff_mat2InfProd_of_lt ha hk1, coeff_mat2InfProd_of_lt hb hk2]

private lemma mat2InfProd_three_split {a : ℕ → Mat2⟦X⟧}
    (ha : ∀ i, (X : Mat2⟦X⟧) ^ (i + 1) ∣ a i - 1) :
    mat2InfProd a =
      mat2InfProd (fun k ↦ a (3 * k) * a (3 * k + 1) * a (3 * k + 2)) := by
  have ha3 : ∀ k, (X : Mat2⟦X⟧) ^ (k + 1) ∣ a (3 * k) * a (3 * k + 1) * a (3 * k + 2) - 1 := by
    intro k
    set u := a (3 * k); set v := a (3 * k + 1); set w := a (3 * k + 2)
    have hid : u * v * w - 1 = (u - 1) * (v * w) + (v - 1) * w + (w - 1) := by noncomm_ring
    rw [hid]
    exact dvd_add (dvd_add
      (dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ (by omega : k + 1 ≤ 3 * k + 1)) (ha _)) _)
      (dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ (by omega : k + 1 ≤ 3 * k + 2)) (ha _)) _))
      (dvd_trans (pow_dvd_pow _ (by omega : k + 1 ≤ 3 * k + 3)) (ha _))
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_mat2InfProd_of_lt ha (by omega : d < 3 * (d + 1)),
    coeff_mat2InfProd_of_lt ha3 (Nat.lt_succ_self d), mat2SeqProd_three_group]

private lemma mat2Cast_tprod_one_sub_eq_mat2InfProd {m : ℕ} (hm : m ≠ 0) :
    mat2Cast (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (n + 1)))) =
      mat2InfProd fun n ↦ mat2Cast (1 - (X : ℤ⟦X⟧) ^ (m * (n + 1))) := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hpZ : HasProd (fun n ↦ 1 - (X : ℤ⟦X⟧) ^ (m * (n + 1))) _ :=
    WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
      fun d i (hi : i ∉ Finset.range (d + 1)) ↦ by
        have h1 : d + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
        have h2 : i ≤ m * i := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hm)
        have h3 : m * (i + 1) = m * i + m := by ring
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_mat2Cast, hpZ.tprod_eq, coeff_mk, mat2InfProd, coeff_mk]
  have hfin : ∀ N : ℕ,
      mat2Cast (∏ i ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1)))) =
      mat2SeqProd (fun n ↦ mat2Cast (1 - (X : ℤ⟦X⟧) ^ (m * (n + 1)))) N := by
    intro N; induction N with
    | zero => simp [mat2SeqProd]
    | succ k ih => rw [Finset.prod_range_succ, map_mul, ih, mat2SeqProd]
  rw [← hfin (d + 1), coeff_mat2Cast]

private lemma twist_tprod_one_sub_eq_mat2InfProd (c : Mat2) {m : ℕ} (hm : m ≠ 0) :
    twist c (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (n + 1)))) =
      mat2InfProd fun n ↦ twist c (1 - (X : ℤ⟦X⟧) ^ (m * (n + 1))) := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hpZ : HasProd (fun n ↦ 1 - (X : ℤ⟦X⟧) ^ (m * (n + 1))) _ :=
    WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
      fun d i (hi : i ∉ Finset.range (d + 1)) ↦ by
        have h1 : d + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
        have h2 : i ≤ m * i := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hm)
        have h3 : m * (i + 1) = m * i + m := by ring
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_twist, hpZ.tprod_eq, coeff_mk, mat2InfProd, coeff_mk]
  have hfin : ∀ N : ℕ,
      twist c (∏ i ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1)))) =
      mat2SeqProd (fun n ↦ twist c (1 - (X : ℤ⟦X⟧) ^ (m * (n + 1)))) N := by
    intro N; induction N with
    | zero => simp [mat2SeqProd]
    | succ k ih => rw [Finset.prod_range_succ, map_mul, ih, mat2SeqProd]
  rw [← hfin (d + 1), coeff_twist]

private lemma ell_twist_cube_prod_of_not_dvd {m : ℕ} (hm : m ≠ 0) (hm3 : ¬ (3 ∣ m)) :
    mat2Cast (ell m hm ℤ) * twist omega (ell m hm ℤ) * twist (omega ^ 2) (ell m hm ℤ) =
      mat2Cast (ell (3 * m) (mul_ne_zero (NeZero.ne 3) hm) ℤ ^ 4 *
        Ring.inverse (ell (9 * m) (mul_ne_zero (NeZero.ne 9) hm) ℤ)) := by
  have hpow_mul : ∀ (c : Mat2) (k : ℕ),
      (C c * (X : Mat2⟦X⟧)) ^ k = C (c ^ k) * (X : Mat2⟦X⟧) ^ k := by
    intro c k; induction k with
    | zero => simp
    | succ a ih =>
      calc (C c * (X : Mat2⟦X⟧)) ^ (a + 1)
          = (C c * (X : Mat2⟦X⟧)) ^ a * (C c * (X : Mat2⟦X⟧)) := pow_succ _ a
        _ = (C (c ^ a) * (X : Mat2⟦X⟧) ^ a) * (C c * (X : Mat2⟦X⟧)) := by rw [ih]
        _ = C (c ^ a) * ((X : Mat2⟦X⟧) ^ a * C c) * (X : Mat2⟦X⟧) := by simp only [mul_assoc]
        _ = C (c ^ a) * (C c * (X : Mat2⟦X⟧) ^ a) * (X : Mat2⟦X⟧) := by
            have hcx' : (X : Mat2⟦X⟧) ^ a * C c = C c * (X : Mat2⟦X⟧) ^ a :=
              PowerSeries.ext fun d ↦ by simp [coeff_C_mul, coeff_mul_C]
            rw [hcx']
        _ = (C (c ^ a) * C c) * ((X : Mat2⟦X⟧) ^ a * (X : Mat2⟦X⟧)) := by simp only [mul_assoc]
        _ = C (c ^ (a + 1)) * (X : Mat2⟦X⟧) ^ (a + 1) := by
            rw [← map_mul, ← pow_succ, ← pow_succ]
  have hcomm_CX : ∀ (c : Mat2) (k : ℕ), C c * (X : Mat2⟦X⟧) ^ k = (X : Mat2⟦X⟧) ^ k * C c :=
    fun c k ↦ PowerSeries.ext fun d ↦ by simp [coeff_C_mul, coeff_mul_C]
  have ha_dvd : ∀ i : ℕ, (X : Mat2⟦X⟧) ^ (i + 1) ∣
      mat2Cast (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1))) - 1 := by
    intro i
    have h2 : i + 1 ≤ m * (i + 1) := Nat.le_mul_of_pos_left (i + 1) (Nat.pos_of_ne_zero hm)
    rw [map_sub, map_one, map_pow, mat2Cast_X, sub_sub_cancel_left]
    exact dvd_neg.mpr (pow_dvd_pow _ h2)
  have hb_dvd : ∀ i : ℕ, (X : Mat2⟦X⟧) ^ (i + 1) ∣
      twist omega (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1))) - 1 := by
    intro i
    have h2 : i + 1 ≤ m * (i + 1) := Nat.le_mul_of_pos_left (i + 1) (Nat.pos_of_ne_zero hm)
    rw [map_sub, map_one, map_pow, twist_X, hpow_mul, sub_sub_cancel_left, hcomm_CX]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow (X : Mat2⟦X⟧) h2) _)
  have hc_dvd : ∀ i : ℕ, (X : Mat2⟦X⟧) ^ (i + 1) ∣
      twist (omega ^ 2) (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1))) - 1 := by
    intro i
    have h2 : i + 1 ≤ m * (i + 1) := Nat.le_mul_of_pos_left (i + 1) (Nat.pos_of_ne_zero hm)
    rw [map_sub, map_one, map_pow, twist_X, hpow_mul, sub_sub_cancel_left, hcomm_CX]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow (X : Mat2⟦X⟧) h2) _)
  have hhab_dvd : ∀ i : ℕ, (X : Mat2⟦X⟧) ^ (i + 1) ∣
      (mat2Cast (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1))) *
        twist omega (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1)))) - 1 := by
    intro i
    have hid : mat2Cast (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1))) *
        twist omega (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1))) - 1 =
      (mat2Cast (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1))) - 1) *
        twist omega (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1))) +
      (twist omega (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1))) - 1) := by noncomm_ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left (ha_dvd i) _) (hb_dvd i)
  have hw_comm12 : omega * omega ^ 2 = omega ^ 2 * omega := by rw [sq, ← mul_assoc]
  have h12 := mat2InfProd_mul ha_dvd hb_dvd fun i j ↦ twist_comm_mat2Cast omega _ _
  have h123 := mat2InfProd_mul hhab_dvd hc_dvd fun i j ↦ by
    rw [mul_assoc, twist_comm_twist omega (omega ^ 2) hw_comm12, ← mul_assoc,
      twist_comm_mat2Cast (omega ^ 2), mul_assoc]
  rw [ell_eq_tprod m hm, mat2Cast_tprod_one_sub_eq_mat2InfProd hm,
    twist_tprod_one_sub_eq_mat2InfProd omega hm,
    twist_tprod_one_sub_eq_mat2InfProd (omega ^ 2) hm, h12, h123]
  have htriple_dvd : ∀ i : ℕ, (X : Mat2⟦X⟧) ^ (i + 1) ∣
      (mat2Cast (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1))) *
        twist omega (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1))) *
        twist (omega ^ 2) (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1)))) - 1 := by
    intro i
    set u := mat2Cast (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1)))
    set v := twist omega (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1)))
    set w := twist (omega ^ 2) (1 - (X : ℤ⟦X⟧) ^ (m * (i + 1)))
    have hid : u * v * w - 1 = (u - 1) * (v * w) + (v - 1) * w + (w - 1) := by noncomm_ring
    rw [hid]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (ha_dvd i) _)
      (dvd_mul_of_dvd_left (hb_dvd i) _)) (hc_dvd i)
  rw [mat2InfProd_three_split htriple_dvd]
  have hterm_not3 : ∀ n : ℕ, ¬ (3 ∣ n) →
      mat2Cast (1 - (X : ℤ⟦X⟧) ^ n) *
        twist omega (1 - (X : ℤ⟦X⟧) ^ n) *
        twist (omega ^ 2) (1 - (X : ℤ⟦X⟧) ^ n) =
      mat2Cast (1 - (X : ℤ⟦X⟧) ^ (3 * n)) := by
    intro n hn3
    simp only [map_sub, map_one, map_pow, twist_X, mat2Cast_X]
    rw [← map_pow C omega 2, hpow_mul, hpow_mul]
    have hrem : n % 3 = 1 ∨ n % 3 = 2 := by omega
    have hdiv := Nat.div_add_mod n 3
    rcases hrem with hr | hr
    · have hw1 : omega ^ n = omega := by
        rw [← hdiv, hr, pow_add, pow_mul, omega_cube, one_pow, one_mul, pow_one]
      have hw2 : (omega ^ 2) ^ n = omega ^ 2 := by
        rw [← pow_mul, mul_comm 2 n, pow_mul, hw1]
      rw [hw1, hw2]; exact mat2_one_sub_prod n
    · have hw1 : omega ^ n = omega ^ 2 := by
        rw [← hdiv, hr, pow_add, pow_mul, omega_cube, one_pow, one_mul]
      have hw2 : (omega ^ 2) ^ n = omega := by
        rw [← pow_mul, mul_comm 2 n, pow_mul, hw1, ← pow_mul,
          show 2 * 2 = 3 + 1 by decide, pow_add, omega_cube, one_mul, pow_one]
      rw [hw1, hw2]
      have hx1 : C omega * (X : Mat2⟦X⟧) ^ n = (X : Mat2⟦X⟧) ^ n * C omega :=
        PowerSeries.ext fun d ↦ by simp [coeff_C_mul, coeff_mul_C]
      have hx2 : C (omega ^ 2) * (X : Mat2⟦X⟧) ^ n = (X : Mat2⟦X⟧) ^ n * C (omega ^ 2) := by
        rw [map_pow, sq, mul_assoc, hx1, ← mul_assoc, hx1, mul_assoc]
      have hw12 : C omega * C (omega ^ 2) = C (omega ^ 2) * C omega := by
        rw [← map_mul, ← map_mul, sq, ← mul_assoc]
      have hcomm : (1 - C (omega ^ 2) * (X : Mat2⟦X⟧) ^ n) * (1 - C omega * (X : Mat2⟦X⟧) ^ n) =
          (1 - C omega * (X : Mat2⟦X⟧) ^ n) * (1 - C (omega ^ 2) * (X : Mat2⟦X⟧) ^ n) := by
        calc (1 - C (omega ^ 2) * (X : Mat2⟦X⟧) ^ n) * (1 - C omega * (X : Mat2⟦X⟧) ^ n)
            = 1 - C (omega ^ 2) * (X : Mat2⟦X⟧) ^ n - C omega * (X : Mat2⟦X⟧) ^ n +
                C (omega ^ 2) * ((X : Mat2⟦X⟧) ^ n * C omega) * (X : Mat2⟦X⟧) ^ n := by
              noncomm_ring
          _ = 1 - C omega * (X : Mat2⟦X⟧) ^ n - C (omega ^ 2) * (X : Mat2⟦X⟧) ^ n +
                C omega * ((X : Mat2⟦X⟧) ^ n * C (omega ^ 2)) * (X : Mat2⟦X⟧) ^ n := by
              rw [← hx1, ← hx2, ← mul_assoc (C (omega ^ 2)), ← hw12, mul_assoc (C omega)]
              noncomm_ring
          _ = (1 - C omega * (X : Mat2⟦X⟧) ^ n) * (1 - C (omega ^ 2) * (X : Mat2⟦X⟧) ^ n) := by
              noncomm_ring
      rw [mul_assoc, hcomm, ← mul_assoc]; exact mat2_one_sub_prod n
  have hterm_3 : ∀ r : ℕ,
      mat2Cast (1 - (X : ℤ⟦X⟧) ^ (3 * r)) *
        twist omega (1 - (X : ℤ⟦X⟧) ^ (3 * r)) *
        twist (omega ^ 2) (1 - (X : ℤ⟦X⟧) ^ (3 * r)) =
      mat2Cast ((1 - (X : ℤ⟦X⟧) ^ (3 * r)) ^ 3) := by
    intro r
    have heq1 : twist omega (1 - (X : ℤ⟦X⟧) ^ (3 * r)) =
        mat2Cast (1 - (X : ℤ⟦X⟧) ^ (3 * r)) := by
      refine PowerSeries.ext fun d ↦ ?_
      rw [coeff_twist, coeff_mat2Cast, map_sub]
      simp only [PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      by_cases hd0 : d = 0
      · subst hd0; simp
      · by_cases hdr : d = 3 * r
        · subst hdr; simp [pow_mul, omega_cube]
        · simp [hd0, hdr]
    have heq2 : twist (omega ^ 2) (1 - (X : ℤ⟦X⟧) ^ (3 * r)) =
        mat2Cast (1 - (X : ℤ⟦X⟧) ^ (3 * r)) := by
      refine PowerSeries.ext fun d ↦ ?_
      rw [coeff_twist, coeff_mat2Cast, map_sub]
      simp only [PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      by_cases hd0 : d = 0
      · subst hd0; simp
      · by_cases hdr : d = 3 * r
        · subst hdr
          have hw2_cube : (omega ^ 2) ^ (3 * r) = 1 := by
            rw [← pow_mul, show 2 * (3 * r) = 3 * (2 * r) by omega, pow_mul, omega_cube, one_pow]
          simp [hd0, hw2_cube]
        · simp [hd0, hdr]
    rw [heq1, heq2, map_pow]; noncomm_ring
  have hfun : (fun k : ℕ ↦ mat2Cast (1 - (X : ℤ⟦X⟧) ^ (m * (3 * k + 0 + 1))) *
      twist omega (1 - (X : ℤ⟦X⟧) ^ (m * (3 * k + 0 + 1))) *
      twist (omega ^ 2) (1 - (X : ℤ⟦X⟧) ^ (m * (3 * k + 0 + 1))) *
      (mat2Cast (1 - (X : ℤ⟦X⟧) ^ (m * (3 * k + 1 + 1))) *
        twist omega (1 - (X : ℤ⟦X⟧) ^ (m * (3 * k + 1 + 1))) *
        twist (omega ^ 2) (1 - (X : ℤ⟦X⟧) ^ (m * (3 * k + 1 + 1)))) *
      (mat2Cast (1 - (X : ℤ⟦X⟧) ^ (m * (3 * k + 2 + 1))) *
        twist omega (1 - (X : ℤ⟦X⟧) ^ (m * (3 * k + 2 + 1))) *
        twist (omega ^ 2) (1 - (X : ℤ⟦X⟧) ^ (m * (3 * k + 2 + 1))))) =
      fun k : ℕ ↦ mat2Cast
        ((1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 1))) *
          (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 2))) *
          (1 - (X : ℤ⟦X⟧) ^ (3 * m * (k + 1))) ^ 3) := by
    funext k
    have hnd0 : ¬ (3 ∣ m * (3 * k + 0 + 1)) := fun hd ↦ by
      rcases Nat.prime_three.dvd_mul.mp hd with h | h
      · exact hm3 h
      · omega
    have hnd1 : ¬ (3 ∣ m * (3 * k + 1 + 1)) := fun hd ↦ by
      rcases Nat.prime_three.dvd_mul.mp hd with h | h
      · exact hm3 h
      · omega
    have heq2 : m * (3 * k + 2 + 1) = 3 * (m * (k + 1)) := by ring
    rw [hterm_not3 _ hnd0, hterm_not3 _ hnd1, heq2, hterm_3 (m * (k + 1)), ← map_mul, ← map_mul]
    congr 1; ring
  rw [hfun]
  have hs3 := ell_split_three (3 * m) (mul_ne_zero (NeZero.ne 3) hm)
  have hu9 := isUnit_ell (9 * m) (mul_ne_zero (NeZero.ne 9) hm) ℤ
  have hpair : (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 1)))) *
      (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 2)))) =
      ell (3 * m) (mul_ne_zero (NeZero.ne 3) hm) ℤ *
        Ring.inverse (ell (9 * m) (mul_ne_zero (NeZero.ne 9) hm) ℤ) := by
    have hs3' : (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 1)))) *
        (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 2)))) *
        ell (9 * m) (mul_ne_zero (NeZero.ne 9) hm) ℤ =
        ell (3 * m) (mul_ne_zero (NeZero.ne 3) hm) ℤ := by
      have ha : (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * (3 * m) * k + 3 * m))) =
          ∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 1))) :=
        congrArg tprod (funext fun k ↦ by congr 2; ring)
      have hb : (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * (3 * m) * k + 2 * (3 * m)))) =
          ∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 2))) :=
        congrArg tprod (funext fun k ↦ by congr 2; ring)
      have hell9 : ell (3 * (3 * m)) (mul_ne_zero (NeZero.ne 3) (mul_ne_zero (NeZero.ne 3) hm)) ℤ =
          ell (9 * m) (mul_ne_zero (NeZero.ne 9) hm) ℤ := ell_congr _ _ (by ring) ℤ
      rw [ha, hb, hell9] at hs3
      exact hs3.symm
    calc ((∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 1)))) *
          (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 2)))))
        = ((∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 1)))) *
            (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 2)))) *
            ell (9 * m) (mul_ne_zero (NeZero.ne 9) hm) ℤ) *
            Ring.inverse (ell (9 * m) (mul_ne_zero (NeZero.ne 9) hm) ℤ) := by
          rw [mul_assoc, Ring.mul_inverse_cancel _ hu9, mul_one]
      _ = _ := by rw [hs3']
  have hprodZ : (∏' k : ℕ, ((1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 1))) *
      (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 2))) *
      (1 - (X : ℤ⟦X⟧) ^ (3 * m * (k + 1))) ^ 3)) =
      ell (3 * m) (mul_ne_zero (NeZero.ne 3) hm) ℤ ^ 4 *
        Ring.inverse (ell (9 * m) (mul_ne_zero (NeZero.ne 9) hm) ℤ) := by
    let : TopologicalSpace ℤ := ⊥
    have : DiscreteTopology ℤ := ⟨rfl⟩
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hd1 : ∀ d, ∃ B, ∀ i, B ≤ i →
        (X : ℤ⟦X⟧) ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 1))) - 1 := by
      intro d; refine ⟨d + 1, fun i hi ↦ ?_⟩
      have hle : d + 1 ≤ 3 * m * (3 * i + 1) := by nlinarith
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ hle)
    have hd2 : ∀ d, ∃ B, ∀ i, B ≤ i →
        (X : ℤ⟦X⟧) ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 2))) - 1 := by
      intro d; refine ⟨d + 1, fun i hi ↦ ?_⟩
      have hle : d + 1 ≤ 3 * m * (3 * i + 2) := by nlinarith
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ hle)
    have hd12 : ∀ d, ∃ B, ∀ i, B ≤ i →
        (X : ℤ⟦X⟧) ^ (d + 1) ∣
          (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 1))) *
            (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 2))) - 1 := by
      intro d
      obtain ⟨B1, hB1⟩ := hd1 d; obtain ⟨B2, hB2⟩ := hd2 d
      refine ⟨max B1 B2, fun i hi ↦ ?_⟩
      have h1' := hB1 i (le_trans (le_max_left B1 B2) hi)
      have h2' := hB2 i (le_trans (le_max_right B1 B2) hi)
      have hid : (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 1))) *
          (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 2))) - 1 =
          ((1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 1))) - 1) *
            (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 2))) +
          ((1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 2))) - 1) := by ring
      rw [hid]; exact dvd_add (dvd_mul_of_dvd_left h1' _) h2'
    have hd3 : ∀ d, ∃ B, ∀ i, B ≤ i →
        (X : ℤ⟦X⟧) ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) - 1 := by
      intro d; refine ⟨d + 1, fun i hi ↦ ?_⟩
      have hle : d + 1 ≤ 3 * m * (i + 1) := by nlinarith
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ hle)
    have hd3_cube : ∀ d, ∃ B, ∀ i, B ≤ i →
        (X : ℤ⟦X⟧) ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) ^ 3 - 1 := by
      intro d
      obtain ⟨B3, hB3⟩ := hd3 d
      refine ⟨B3, fun i hi ↦ ?_⟩
      have hid : (1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) ^ 3 - 1 =
          ((1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) - 1) *
            ((1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) ^ 2 +
              (1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) + 1) := by ring
      rw [hid]; exact dvd_mul_of_dvd_left (hB3 i hi) _
    have hp3 : HasProd (fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) _ :=
      WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
        fun d i (hi : i ∉ Finset.range (d + 1)) ↦ by
          have hle : d + 1 ≤ 3 * m * (i + 1) := by
            have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); nlinarith
          rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ hle)
    rw [← tprod_mul_tprod hd12 hd3_cube, ← tprod_mul_tprod hd1 hd2,
      (hp3.pow 3).tprod_eq, ← hp3.tprod_eq,
      ← ell_eq_tprod (3 * m) (mul_ne_zero (NeZero.ne 3) hm), hpair]; ring
  rw [← hprodZ]
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm
  have hpZ : HasProd (fun i ↦ (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 1))) *
      (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 2))) *
      (1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) ^ 3) _ :=
    WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
      fun d i (hi : i ∉ Finset.range (d + 1)) ↦ by
      have h1 : d + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      have hle1 : d + 1 ≤ 3 * m * (3 * i + 1) := by nlinarith
      have hle2 : d + 1 ≤ 3 * m * (3 * i + 2) := by nlinarith
      have hle3 : d + 1 ≤ 3 * m * (i + 1) := by nlinarith
      have hid : (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 1))) *
          (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 2))) *
          (1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) ^ 3 - 1 =
          ((1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 1))) - 1) *
            ((1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 2))) *
              (1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) ^ 3) +
          ((1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 2))) - 1) *
            (1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) ^ 3 +
          ((1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) - 1) *
            ((1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) ^ 2 +
              (1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) + 1) := by ring
      rw [hid, sub_sub_cancel_left, sub_sub_cancel_left, sub_sub_cancel_left]
      exact dvd_add (dvd_add
        (dvd_mul_of_dvd_left (dvd_neg.mpr (pow_dvd_pow _ hle1)) _)
        (dvd_mul_of_dvd_left (dvd_neg.mpr (pow_dvd_pow _ hle2)) _))
        (dvd_mul_of_dvd_left (dvd_neg.mpr (pow_dvd_pow _ hle3)) _)
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_mat2Cast, hpZ.tprod_eq, coeff_mk, mat2InfProd, coeff_mk]
  have hfin : ∀ N : ℕ,
      mat2Cast (∏ i ∈ Finset.range N,
        ((1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 1))) *
          (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * i + 2))) *
          (1 - (X : ℤ⟦X⟧) ^ (3 * m * (i + 1))) ^ 3)) =
      mat2SeqProd (fun k ↦ mat2Cast
        ((1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 1))) *
          (1 - (X : ℤ⟦X⟧) ^ (3 * m * (3 * k + 2))) *
          (1 - (X : ℤ⟦X⟧) ^ (3 * m * (k + 1))) ^ 3)) N := by
    intro N; induction N with
    | zero => simp [mat2SeqProd]
    | succ k ih => rw [Finset.prod_range_succ, map_mul, ih, mat2SeqProd]
  rw [← hfin (d + 1), coeff_mat2Cast]

private lemma c18_cube_identity :
    let U : ℤ⟦X⟧ := ell 9 (NeZero.ne 9) ℤ ^ 2 * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)
    let V : ℤ⟦X⟧ := ell 3 (NeZero.ne 3) ℤ * ell 18 (NeZero.ne 18) ℤ ^ 2 *
      Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ)
    U ^ 3 - 8 • (X ^ 3 * V ^ 3) =
      ell 3 (NeZero.ne 3) ℤ ^ 8 * ell 18 (NeZero.ne 18) ℤ *
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 4) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ ^ 2) := by
  intro U V
  have hUV : ell 1 one_ne_zero ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
      U + (-2 : ℤ) • (X * V) := by
    rw [rescale_neg_one_ramanujanPhi_eq_dissect_three, sub_eq_add_neg]
    congr 1
    simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]; ring
  let F0 : ℤ⟦X⟧ := ell 1 one_ne_zero ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)
  have hUV_E : mat2Cast F0 = mat2Cast U + (-2 : ℤ) • (X * mat2Cast V) := by
    have hm := congrArg mat2Cast hUV
    simpa only [F0, map_add, map_mul, map_zsmul, mat2Cast_X] using hm
  have hU3 : expand 3 (NeZero.ne 3)
      (ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) = U := by
    dsimp only [U]
    rw [map_mul,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl 2,
      expand_ringInverse_unit (NeZero.ne 3) (isUnit_ell 6 (NeZero.ne 6) ℤ),
      expand_ell_to (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl ℤ]
  have hV3 : expand 3 (NeZero.ne 3)
      (ell 1 one_ne_zero ℤ * ell 6 (NeZero.ne 6) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ)) = V := by
    dsimp only [V]
    rw [map_mul, map_mul, map_mul,
      expand_ell_to (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl ℤ,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl 2,
      expand_ringInverse_unit (NeZero.ne 3) (isUnit_ell 2 (NeZero.ne 2) ℤ),
      expand_ringInverse_unit (NeZero.ne 3) (isUnit_ell 3 (NeZero.ne 3) ℤ),
      expand_ell_to (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl ℤ,
      expand_ell_to (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl ℤ]
  have hXV1 : twist omega ((X : ℤ⟦X⟧) * V) = (C omega * X) * mat2Cast V := by
    rw [map_mul, twist_X, ← hV3, twist_expand_three omega omega_cube, hV3]
  have hXV2 : twist (omega ^ 2) ((X : ℤ⟦X⟧) * V) =
      (C (omega ^ 2) * X) * mat2Cast V := by
    have hw2_cube : (omega ^ 2) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm 2 3, pow_mul, omega_cube, one_pow]
    rw [map_mul, twist_X, ← hV3, twist_expand_three (omega ^ 2) hw2_cube, hV3]
  have hres_w1 : twist omega F0 =
      mat2Cast U + C omega * ((-2 : ℤ) • (X * mat2Cast V)) := by
    have hm := congrArg (twist omega) hUV
    rw [map_add, ← hU3, twist_expand_three omega omega_cube, hU3, map_zsmul, hXV1] at hm
    rw [hm, mul_smul_comm, mul_assoc]
  have hres_w2 : twist (omega ^ 2) F0 =
      mat2Cast U + C (omega ^ 2) * ((-2 : ℤ) • (X * mat2Cast V)) := by
    have hw2_cube : (omega ^ 2) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm 2 3, pow_mul, omega_cube, one_pow]
    have hm := congrArg (twist (omega ^ 2)) hUV
    rw [map_add, ← hU3, twist_expand_three (omega ^ 2) hw2_cube, hU3, map_zsmul, hXV2] at hm
    rw [hm, mul_smul_comm, mul_assoc]
  have hU_comm : C omega * mat2Cast U = mat2Cast U * C omega := omega_comm_map U
  have hV_comm : C omega * ((-2 : ℤ) • (X * mat2Cast V)) =
      ((-2 : ℤ) • (X * mat2Cast V)) * C omega := by
    rw [mul_smul_comm, smul_mul_assoc (-2 : ℤ) (X * mat2Cast V) (C omega)]
    refine congrArg (fun z : Mat2⟦X⟧ ↦ (-2 : ℤ) • z) ?_
    have hx : C omega * (X : Mat2⟦X⟧) = (X : Mat2⟦X⟧) * C omega :=
      PowerSeries.ext fun d ↦ by
        simp only [coeff_C_mul, coeff_mul_C, PowerSeries.coeff_X]
        split_ifs <;> simp
    have hv : C omega * mat2Cast V = mat2Cast V * C omega := omega_comm_map V
    rw [← mul_assoc, hx, mul_assoc, hv, ← mul_assoc]
  have hUV_comm : mat2Cast U * ((-2 : ℤ) • (X * mat2Cast V)) =
      ((-2 : ℤ) • (X * mat2Cast V)) * mat2Cast U := by
    have h1 : mat2Cast U * (X * mat2Cast V) = (X * mat2Cast V) * mat2Cast U := by
      have hx : (X : Mat2⟦X⟧) = mat2Cast X := mat2Cast_X.symm
      rw [hx, ← map_mul mat2Cast X V, ← map_mul mat2Cast U (X * V),
        ← map_mul mat2Cast (X * V) U, mul_comm U]
    rw [mul_smul_comm, h1, ← smul_mul_assoc (-2 : ℤ) (X * mat2Cast V) (mat2Cast U)]
  have hprod_lhs :
      mat2Cast F0 * twist omega F0 * twist (omega ^ 2) F0 =
        mat2Cast (U ^ 3 - 8 • (X ^ 3 * V ^ 3)) := by
    have hcubeZ : U ^ 3 + ((-2 : ℤ) • (X * V)) ^ 3 = U ^ 3 - 8 • (X ^ 3 * V ^ 3) := by
      simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]; ring
    have hterm : (-2 : ℤ) • (X * mat2Cast V) = mat2Cast ((-2 : ℤ) • (X * V)) := by
      have hx : (X : Mat2⟦X⟧) = mat2Cast X := mat2Cast_X.symm
      rw [hx, ← map_mul mat2Cast X V, ← map_zsmul mat2Cast (-2 : ℤ) (X * V)]
    rw [hUV_E, hres_w1, hres_w2, mat2_cube_prod hU_comm hV_comm hUV_comm, hterm, ← map_pow,
      ← map_pow, ← map_add, hcubeZ]
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hu18 := isUnit_ell 18 (NeZero.ne 18) ℤ
  have h1_cube := ell_twist_cube_prod_of_not_dvd one_ne_zero (by decide)
  have h2_cube := ell_twist_cube_prod_of_not_dvd (NeZero.ne 2) (by decide)
  have hw_comm12 : omega * omega ^ 2 = omega ^ 2 * omega := by rw [sq, ← mul_assoc]
  have h_num : mat2Cast (ell 1 one_ne_zero ℤ) ^ 2 *
      twist omega (ell 1 one_ne_zero ℤ) ^ 2 *
      twist (omega ^ 2) (ell 1 one_ne_zero ℤ) ^ 2 =
      mat2Cast (ell 3 (NeZero.ne 3) ℤ ^ 8 * Ring.inverse (ell 9 (NeZero.ne 9) ℤ ^ 2)) := by
    set a0 := mat2Cast (ell 1 one_ne_zero ℤ)
    set a1 := twist omega (ell 1 one_ne_zero ℤ)
    set a2 := twist (omega ^ 2) (ell 1 one_ne_zero ℤ)
    have ha01 : a0 * a1 = a1 * a0 := twist_comm_mat2Cast omega _ _
    have ha02 : a0 * a2 = a2 * a0 := twist_comm_mat2Cast (omega ^ 2) _ _
    have ha12 : a1 * a2 = a2 * a1 := twist_comm_twist omega (omega ^ 2) hw_comm12 _ _
    have hsq : a0 ^ 2 * a1 ^ 2 * a2 ^ 2 = (a0 * a1 * a2) ^ 2 := by
      calc a0 ^ 2 * a1 ^ 2 * a2 ^ 2
          = ((a0 * a0) * (a1 * a1)) * (a2 * a2) := by simp only [sq]
        _ = (a0 * (a0 * a1) * a1) * (a2 * a2) := by simp only [mul_assoc]
        _ = (a0 * (a1 * a0) * a1) * (a2 * a2) := by rw [ha01]
        _ = (a0 * a1 * (a0 * a1)) * (a2 * a2) := by simp only [mul_assoc]
        _ = a0 * a1 * ((a0 * a1) * a2) * a2 := by simp only [mul_assoc]
        _ = a0 * a1 * (a0 * (a1 * a2)) * a2 := by simp only [mul_assoc]
        _ = a0 * a1 * (a0 * (a2 * a1)) * a2 := by rw [ha12]
        _ = a0 * a1 * ((a0 * a2) * a1) * a2 := by simp only [mul_assoc]
        _ = a0 * a1 * ((a2 * a0) * a1) * a2 := by rw [ha02]
        _ = (a0 * a1 * a2) ^ 2 := by simp only [sq, mul_assoc]
    rw [hsq, h1_cube, ← map_pow]
    congr 1
    have h31 : ell (3 * 1) (mul_ne_zero (NeZero.ne 3) one_ne_zero) ℤ = ell 3 (NeZero.ne 3) ℤ := rfl
    have h91 : ell (9 * 1) (mul_ne_zero (NeZero.ne 9) one_ne_zero) ℤ = ell 9 (NeZero.ne 9) ℤ := rfl
    rw [mul_pow, ← pow_mul, ← ringInverse_pow_unit (isUnit_ell (9 * 1) _ ℤ) 2, h31, h91]
  have hF0_mul : F0 * ell 2 (NeZero.ne 2) ℤ = ell 1 one_ne_zero ℤ ^ 2 := by
    dsimp only [F0]; rw [mul_assoc, Ring.inverse_mul_cancel _ hu2, mul_one]
  have hprod_mul_D :
      (mat2Cast F0 * twist omega F0 * twist (omega ^ 2) F0) *
        mat2Cast (ell (3 * 2) (mul_ne_zero (NeZero.ne 3) (NeZero.ne 2)) ℤ ^ 4 *
          Ring.inverse (ell (9 * 2) (mul_ne_zero (NeZero.ne 9) (NeZero.ne 2)) ℤ)) =
      mat2Cast (ell 3 (NeZero.ne 3) ℤ ^ 8 * Ring.inverse (ell 9 (NeZero.ne 9) ℤ ^ 2)) := by
    rw [← h2_cube]
    set f0 := mat2Cast F0
    set f1 := twist omega F0
    set f2 := twist (omega ^ 2) F0
    set d0 := mat2Cast (ell 2 (NeZero.ne 2) ℤ)
    set d1 := twist omega (ell 2 (NeZero.ne 2) ℤ)
    set d2 := twist (omega ^ 2) (ell 2 (NeZero.ne 2) ℤ)
    have hf1_d0 : f1 * d0 = d0 * f1 := (twist_comm_mat2Cast omega _ _).symm
    have hf2_d0 : f2 * d0 = d0 * f2 := (twist_comm_mat2Cast (omega ^ 2) _ _).symm
    have hf2_d1 : f2 * d1 = d1 * f2 := (twist_comm_twist omega (omega ^ 2) hw_comm12 _ _).symm
    have hrearr : (f0 * f1 * f2) * (d0 * d1 * d2) = (f0 * d0) * (f1 * d1) * (f2 * d2) := by
      calc (f0 * f1 * f2) * (d0 * d1 * d2)
          = f0 * f1 * (f2 * d0) * d1 * d2 := by simp only [mul_assoc]
        _ = f0 * (f1 * d0) * f2 * d1 * d2 := by rw [hf2_d0]; simp only [mul_assoc]
        _ = (f0 * d0) * f1 * (f2 * d1) * d2 := by rw [hf1_d0]; simp only [mul_assoc]
        _ = (f0 * d0) * (f1 * d1) * (f2 * d2) := by rw [hf2_d1]; simp only [mul_assoc]
    have hfd0 : f0 * d0 = mat2Cast (ell 1 one_ne_zero ℤ) ^ 2 := by
      dsimp only [f0, d0]; rw [← map_mul, hF0_mul, map_pow]
    have hfd1 : f1 * d1 = twist omega (ell 1 one_ne_zero ℤ) ^ 2 := by
      dsimp only [f1, d1]; rw [← map_mul, hF0_mul, map_pow]
    have hfd2 : f2 * d2 = twist (omega ^ 2) (ell 1 one_ne_zero ℤ) ^ 2 := by
      dsimp only [f2, d2]; rw [← map_mul, hF0_mul, map_pow]
    rw [hrearr, hfd0, hfd1, hfd2, h_num]
  have hprod_rhs :
      mat2Cast F0 * twist omega F0 * twist (omega ^ 2) F0 =
        mat2Cast (ell 3 (NeZero.ne 3) ℤ ^ 8 * ell 18 (NeZero.ne 18) ℤ *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 4) *
          Ring.inverse (ell 9 (NeZero.ne 9) ℤ ^ 2)) := by
    have hmul := congrArg (· * mat2Cast (ell 18 (NeZero.ne 18) ℤ *
      Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 4))) hprod_mul_D
    rw [mul_assoc, ← map_mul mat2Cast, ← map_mul mat2Cast] at hmul
    have hcancel : (ell (3 * 2) (mul_ne_zero (NeZero.ne 3) (NeZero.ne 2)) ℤ ^ 4 *
          Ring.inverse (ell (9 * 2) (mul_ne_zero (NeZero.ne 9) (NeZero.ne 2)) ℤ)) *
        (ell 18 (NeZero.ne 18) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 4)) = 1 := by
      have h6 : ell (3 * 2) (mul_ne_zero (NeZero.ne 3) (NeZero.ne 2)) ℤ =
          ell 6 (NeZero.ne 6) ℤ := rfl
      have h18 : ell (9 * 2) (mul_ne_zero (NeZero.ne 9) (NeZero.ne 2)) ℤ =
          ell 18 (NeZero.ne 18) ℤ := rfl
      rw [h6, h18]
      calc (ell 6 (NeZero.ne 6) ℤ ^ 4 * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)) *
            (ell 18 (NeZero.ne 18) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 4))
          = (ell 6 (NeZero.ne 6) ℤ ^ 4 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 4)) *
              (Ring.inverse (ell 18 (NeZero.ne 18) ℤ) * ell 18 (NeZero.ne 18) ℤ) := by ring
        _ = 1 := by
            rw [Ring.mul_inverse_cancel _ (hu6.pow 4), Ring.inverse_mul_cancel _ hu18, mul_one]
    rw [hcancel, map_one, mul_one] at hmul
    rw [hmul]
    refine congrArg mat2Cast ?_; ring
  rw [hprod_lhs] at hprod_rhs
  refine PowerSeries.ext fun n ↦ ?_
  have hn := congrArg (PowerSeries.coeff n) hprod_rhs
  rw [coeff_mat2Cast, coeff_mat2Cast] at hn
  exact congr_fun₂ hn 0 0

/-- Three-dissection identity `\eqref{c18}`:
$\frac{\ell_2}{\ell_1^2} = \frac{\ell_6^4 \ell_9^6}{\ell_3^8 \ell_{18}^3} +
2 q \frac{\ell_6^3 \ell_9^3}{\ell_3^7} + 4 q^2 \frac{\ell_6^2 \ell_{18}^3}{\ell_3^6}$. -/
theorem ell_two_mul_inv_ell_one_sq_eq_dissect :
    ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) =
      ell 6 (NeZero.ne 6) ℤ ^ 4 * ell 9 (NeZero.ne 9) ℤ ^ 6 *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) *
          Ring.inverse (ell 18 (NeZero.ne 18) ℤ ^ 3) +
        2 • (X * (ell 6 (NeZero.ne 6) ℤ ^ 3 * ell 9 (NeZero.ne 9) ℤ ^ 3 *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 7))) +
        4 • (X ^ 2 * (ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 18 (NeZero.ne 18) ℤ ^ 3 *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 6))) := by
  let U : ℤ⟦X⟧ := ell 9 (NeZero.ne 9) ℤ ^ 2 * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)
  let V : ℤ⟦X⟧ := ell 3 (NeZero.ne 3) ℤ * ell 18 (NeZero.ne 18) ℤ ^ 2 *
    Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ)
  have hUV : ell 1 one_ne_zero ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
      U + (-2 : ℤ) • (X * V) := by
    rw [rescale_neg_one_ramanujanPhi_eq_dissect_three, sub_eq_add_neg]
    congr 1
    simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]; ring
  have hcube : U ^ 3 - 8 • (X ^ 3 * V ^ 3) =
      ell 3 (NeZero.ne 3) ℤ ^ 8 * ell 18 (NeZero.ne 18) ℤ *
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 4) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ ^ 2) :=
    c18_cube_identity
  have hfac : U ^ 3 - 8 • (X ^ 3 * V ^ 3) =
      (U + (-2 : ℤ) • (X * V)) * (U ^ 2 + 2 • (X * (U * V)) + 4 • (X ^ 2 * V ^ 2)) := by
    simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]; ring
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hu9 := isUnit_ell 9 (NeZero.ne 9) ℤ
  have hu18 := isUnit_ell 18 (NeZero.ne 18) ℤ
  have hstep1 : (ell 1 one_ne_zero ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) *
      (U ^ 2 + 2 • (X * (U * V)) + 4 • (X ^ 2 * V ^ 2)) =
      ell 3 (NeZero.ne 3) ℤ ^ 8 * ell 18 (NeZero.ne 18) ℤ *
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 4) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ ^ 2) := by
    rw [hUV, ← hfac, hcube]
  have hstep2 := congrArg (· * (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
    ell 6 (NeZero.ne 6) ℤ ^ 4 * ell 9 (NeZero.ne 9) ℤ ^ 2 *
    Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ))) hstep1
  have hL_cancel : ((ell 1 one_ne_zero ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) *
        (U ^ 2 + 2 • (X * (U * V)) + 4 • (X ^ 2 * V ^ 2))) *
      (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
        ell 6 (NeZero.ne 6) ℤ ^ 4 * ell 9 (NeZero.ne 9) ℤ ^ 2 *
        Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)) =
      (U ^ 2 + 2 • (X * (U * V)) + 4 • (X ^ 2 * V ^ 2)) *
        (ell 6 (NeZero.ne 6) ℤ ^ 4 * ell 9 (NeZero.ne 9) ℤ ^ 2 *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)) := by
    calc _ = (ell 1 one_ne_zero ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) *
          (Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * ell 2 (NeZero.ne 2) ℤ) *
          (U ^ 2 + 2 • (X * (U * V)) + 4 • (X ^ 2 * V ^ 2)) *
          (ell 6 (NeZero.ne 6) ℤ ^ 4 * ell 9 (NeZero.ne 9) ℤ ^ 2 *
            Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)) := by
          ring
      _ = _ := by
          rw [Ring.mul_inverse_cancel _ (hu1.pow 2), Ring.inverse_mul_cancel _ hu2,
            one_mul, one_mul]
  have hR_cancel : (ell 3 (NeZero.ne 3) ℤ ^ 8 * ell 18 (NeZero.ne 18) ℤ *
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 4) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ ^ 2)) *
      (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
        ell 6 (NeZero.ne 6) ℤ ^ 4 * ell 9 (NeZero.ne 9) ℤ ^ 2 *
        Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)) =
      ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) := by
    calc _ = (ell 3 (NeZero.ne 3) ℤ ^ 8 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8)) *
          (ell 18 (NeZero.ne 18) ℤ * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)) *
          (Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 4) * ell 6 (NeZero.ne 6) ℤ ^ 4) *
          (Ring.inverse (ell 9 (NeZero.ne 9) ℤ ^ 2) * ell 9 (NeZero.ne 9) ℤ ^ 2) *
          (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) := by ring
      _ = _ := by
          rw [Ring.mul_inverse_cancel _ (hu3.pow 8), Ring.mul_inverse_cancel _ hu18,
            Ring.inverse_mul_cancel _ (hu6.pow 4), Ring.inverse_mul_cancel _ (hu9.pow 2)]; ring
  rw [hL_cancel, hR_cancel] at hstep2
  rw [← hstep2, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (congrArg (2 • ·) ?_)) (congrArg (4 • ·) ?_)
  · dsimp only [U]
    rw [mul_pow, ← ringInverse_pow_unit hu18 2]
    calc (ell 9 (NeZero.ne 9) ℤ ^ 2) ^ 2 * Ring.inverse (ell 18 (NeZero.ne 18) ℤ ^ 2) *
          (ell 6 (NeZero.ne 6) ℤ ^ 4 * ell 9 (NeZero.ne 9) ℤ ^ 2 *
            Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ))
        = ell 6 (NeZero.ne 6) ℤ ^ 4 * (ell 9 (NeZero.ne 9) ℤ ^ 2) ^ 2 * ell 9 (NeZero.ne 9) ℤ ^ 2 *
            Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) *
            (Ring.inverse (ell 18 (NeZero.ne 18) ℤ) *
              Ring.inverse (ell 18 (NeZero.ne 18) ℤ ^ 2)) := by
          ring
      _ = _ := by
          rw [mul_comm (Ring.inverse (ell 18 (NeZero.ne 18) ℤ)), unit_inv_mul_inv_one hu18 2]; ring
  · dsimp only [U, V]
    have h3 : ell 3 (NeZero.ne 3) ℤ * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) =
        Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 7) := by
      simpa using unit_pow_mul_inv_ge hu3 (by decide : 1 ≤ 8)
    have h6 : Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * ell 6 (NeZero.ne 6) ℤ ^ 4 =
        ell 6 (NeZero.ne 6) ℤ ^ 3 := by
      rw [mul_comm]; exact unit_pow_mul_inv_one hu6 (by decide)
    have h9 : ell 9 (NeZero.ne 9) ℤ ^ 2 * Ring.inverse (ell 9 (NeZero.ne 9) ℤ) *
        ell 9 (NeZero.ne 9) ℤ ^ 2 = ell 9 (NeZero.ne 9) ℤ ^ 3 := by
      rw [unit_pow_mul_inv_one hu9 (by decide)]; ring
    have h18 : Ring.inverse (ell 18 (NeZero.ne 18) ℤ) * ell 18 (NeZero.ne 18) ℤ ^ 2 *
        Ring.inverse (ell 18 (NeZero.ne 18) ℤ) = 1 := by
      calc _ = (Ring.inverse (ell 18 (NeZero.ne 18) ℤ) * ell 18 (NeZero.ne 18) ℤ) *
            (ell 18 (NeZero.ne 18) ℤ * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)) := by ring
        _ = 1 := by rw [Ring.inverse_mul_cancel _ hu18, Ring.mul_inverse_cancel _ hu18, mul_one]
    calc X * (ell 9 (NeZero.ne 9) ℤ ^ 2 * Ring.inverse (ell 18 (NeZero.ne 18) ℤ) *
          (ell 3 (NeZero.ne 3) ℤ * ell 18 (NeZero.ne 18) ℤ ^ 2 *
            Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ))) *
        (ell 6 (NeZero.ne 6) ℤ ^ 4 * ell 9 (NeZero.ne 9) ℤ ^ 2 *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ))
      _ = X * (Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * ell 6 (NeZero.ne 6) ℤ ^ 4) *
            (ell 9 (NeZero.ne 9) ℤ ^ 2 * Ring.inverse (ell 9 (NeZero.ne 9) ℤ) *
              ell 9 (NeZero.ne 9) ℤ ^ 2) *
            (ell 3 (NeZero.ne 3) ℤ * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8)) *
            (Ring.inverse (ell 18 (NeZero.ne 18) ℤ) * ell 18 (NeZero.ne 18) ℤ ^ 2 *
              Ring.inverse (ell 18 (NeZero.ne 18) ℤ)) := by ring
      _ = _ := by rw [h6, h9, h3, h18, mul_one]; ring
  · dsimp only [V]
    have h3 : ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) =
        Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 6) := by
      simpa using unit_pow_mul_inv_ge hu3 (by decide : 2 ≤ 8)
    have h6 : Ring.inverse (ell 6 (NeZero.ne 6) ℤ) ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 =
        ell 6 (NeZero.ne 6) ℤ ^ 2 := by
      rw [← ringInverse_pow_unit hu6 2, mul_comm]
      simpa using unit_pow_mul_inv_le hu6 (by decide : 2 ≤ 4)
    have h9 : Ring.inverse (ell 9 (NeZero.ne 9) ℤ) ^ 2 * ell 9 (NeZero.ne 9) ℤ ^ 2 = 1 := by
      rw [← ringInverse_pow_unit hu9 2]; exact Ring.inverse_mul_cancel _ (hu9.pow 2)
    have h18 : ell 18 (NeZero.ne 18) ℤ ^ 4 * Ring.inverse (ell 18 (NeZero.ne 18) ℤ) =
        ell 18 (NeZero.ne 18) ℤ ^ 3 := unit_pow_mul_inv_one hu18 (by decide)
    calc X ^ 2 * (ell 3 (NeZero.ne 3) ℤ * ell 18 (NeZero.ne 18) ℤ ^ 2 *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * Ring.inverse (ell 9 (NeZero.ne 9) ℤ)) ^ 2 *
        (ell 6 (NeZero.ne 6) ℤ ^ 4 * ell 9 (NeZero.ne 9) ℤ ^ 2 *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ))
      _ = X ^ 2 * (Ring.inverse (ell 6 (NeZero.ne 6) ℤ) ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4) *
            (ell 18 (NeZero.ne 18) ℤ ^ 4 * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)) *
            (ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 8)) *
            (Ring.inverse (ell 9 (NeZero.ne 9) ℤ) ^ 2 * ell 9 (NeZero.ne 9) ℤ ^ 2) := by ring
      _ = _ := by rw [h6, h18, h3, h9, mul_one]; ring

end Papers.arxiv_2507_10020
