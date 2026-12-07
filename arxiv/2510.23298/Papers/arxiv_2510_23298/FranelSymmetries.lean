module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Florian Fürnsinn, Daniel
   Vargas-Montoya, Wadim Zudilin, "Galois Groups of Apéry-like Series Modulo Primes",
   arXiv:2510.23298, https://arxiv.org/abs/2510.23298, DOI:
   https://doi.org/10.1017/S0004972725100932. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23298.Franel
public import Papers.arxiv_2510_23298.QuadraticResidues
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hypergeometric Identity and Möbius Symmetries of `H_p`

This module formalizes under standard Lean axioms the formal power series hypergeometric relation
`(1 - 2x) h(x) = g_1(x^2 / (1 - 2x)^3)`, the evaluation `H_p(-1) = ±1` according to `p mod 6`,
the palindromic Almkvist–Zudilin symmetry of `H_p` for odd primes `p`, and the homogenized Apéry
Möbius symmetry `H_p(x) = H_p(-1) * aperyMobiusPoly p` for primes `p ≥ 5` (`arXiv:2510.23298`).

## Main declarations

* **Hypergeometric identity & evaluation at `-1`**:
  - `oneSubTwoXInvZ`, `franelHypSubstZ`, `hasSubst_franelHypSubstZ`,
    `one_sub_two_X_mul_franelSeriesZ_eq_subst`: formal identity
    `(1 - 2X) * franelSeriesZ = azMidSeriesZ.subst (X^2 / (1 - 2X)^3)` over `ℤ⟦X⟧`.
  - `HPoly_eval_neg_one_eq_g27Poly_eval_one`, `HPoly_eval_neg_one_of_mod_six_eq_one`,
    `HPoly_eval_neg_one_of_mod_six_eq_five`: evaluation `(HPoly p).eval (-1) = ±1` for `p ≠ 2, 3`.
* **Polynomial symmetries of `H_p`**:
  - `HPoly_az_palindromic`, `HPoly_az_revPoly_eq`: `(HPoly p).coeff (p - 1 - m) * (-8)^m =
    (HPoly p).coeff m` for all odd primes `p` and `m < p`.
  - `aperyMobiusPoly`, `aperyMobiusPoly_def`, `HPoly_eq_eval_neg_one_mul_aperyMobiusPoly`:
    homogenized polynomial form of `H_p = ± σ(H_p) * (X + 1)^{p - 1}` for `p ≥ 5`.

## Source correspondence

`apery.tex`:
* Section 2, Lemma 7 (L370–405): `one_sub_two_X_mul_franelSeriesZ_eq_subst`,
  `HPoly_eval_neg_one_eq_g27Poly_eval_one`, `HPoly_eval_neg_one_of_mod_six_eq_one`,
  `HPoly_eval_neg_one_of_mod_six_eq_five`, `aperyMobiusPoly`,
  `HPoly_eq_eval_neg_one_mul_aperyMobiusPoly`.
* Section 3.2 (L531): `HPoly_az_palindromic`, `HPoly_az_revPoly_eq`.
-/

public section

namespace Papers.arxiv_2510_23298

open Polynomial PowerSeries

section HypergeometricAndSymmetries

private theorem zmod_ne_zero_of_prime_ne {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hdvd ↦ hpq ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp hdvd)

private theorem coeff_X_pow_mul_ps {R : Type*} [CommRing R] :
    ∀ (k n : ℕ) (f : R⟦X⟧),
      PowerSeries.coeff n ((PowerSeries.X : R⟦X⟧) ^ k * f) =
        if k ≤ n then PowerSeries.coeff (n - k) f else 0
  | 0, n, f => by simp
  | k + 1, 0, f => by
    rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  | k + 1, m + 1, f => by
    rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, coeff_X_pow_mul_ps k m f]
    by_cases h : k ≤ m
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd (by omega : k + 1 ≤ m + 1) hn,
        show m + 1 - (k + 1) = m - k by omega]
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn h,
        ite_eq_right_iff.mpr fun hn ↦ False.elim (h (by omega))]

/-- The unit `(1 - 2X)⁻¹` in `ℤ⟦X⟧`. -/
noncomputable def oneSubTwoXInvZ : ℤ⟦X⟧ :=
  PowerSeries.invOfUnit (1 - 2 * PowerSeries.X) 1

/-- `(1 - 2X) * oneSubTwoXInvZ = 1` in `ℤ⟦X⟧`. -/
theorem mul_oneSubTwoXInvZ : (1 - 2 * PowerSeries.X : ℤ⟦X⟧) * oneSubTwoXInvZ = 1 :=
  PowerSeries.mul_invOfUnit (1 - 2 * PowerSeries.X) 1 (by simp)

/-- `oneSubTwoXInvZ * (1 - 2X) = 1` in `ℤ⟦X⟧`. -/
theorem oneSubTwoXInvZ_mul : oneSubTwoXInvZ * (1 - 2 * PowerSeries.X : ℤ⟦X⟧) = 1 :=
  PowerSeries.invOfUnit_mul (1 - 2 * PowerSeries.X) 1 (by simp)

/-- Constant coefficient of `oneSubTwoXInvZ` is `1`. -/
@[simp, grind =]
theorem constantCoeff_oneSubTwoXInvZ : PowerSeries.constantCoeff oneSubTwoXInvZ = 1 := by
  have h := congrArg PowerSeries.constantCoeff mul_oneSubTwoXInvZ
  simpa using h

/-- The series `z(X) = X^2 / (1 - 2X)^3` in `ℤ⟦X⟧` appearing in the hypergeometric identity for
the Franel series. -/
noncomputable def franelHypSubstZ : ℤ⟦X⟧ :=
  PowerSeries.X ^ 2 * oneSubTwoXInvZ ^ 3

/-- Definitional unfolding of `franelHypSubstZ`. -/
theorem franelHypSubstZ_def : franelHypSubstZ = PowerSeries.X ^ 2 * oneSubTwoXInvZ ^ 3 := by rfl

/-- Constant coefficient of `franelHypSubstZ` is `0`. -/
@[simp, grind =]
theorem constantCoeff_franelHypSubstZ : PowerSeries.constantCoeff franelHypSubstZ = 0 := by
  simp [franelHypSubstZ_def]

/-- `franelHypSubstZ` satisfies `PowerSeries.HasSubst`. -/
theorem hasSubst_franelHypSubstZ : PowerSeries.HasSubst franelHypSubstZ :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_franelHypSubstZ

private theorem azMidCoeff_succ_rel (k : ℕ) :
    ((k + 1 : ℕ) : ℤ) ^ 2 * (azMidCoeff (k + 1) : ℤ) =
      3 * (3 * (k : ℤ) + 1) * (3 * (k : ℤ) + 2) * (azMidCoeff k : ℤ) := by
  have h1 := congrArg (fun n : ℕ ↦ (n : ℤ)) (azMidCoeff_mul_factorial_cube (k + 1))
  have h0 := congrArg (fun n : ℕ ↦ (n : ℤ)) (azMidCoeff_mul_factorial_cube k)
  have hf1 : ((k + 1).factorial : ℤ) = ((k + 1 : ℕ) : ℤ) * (k.factorial : ℤ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hf3 : ((3 * (k + 1)).factorial : ℤ) =
      ((3 * k + 3 : ℕ) : ℤ) * ((3 * k + 2 : ℕ) : ℤ) * ((3 * k + 1 : ℕ) : ℤ) *
        ((3 * k).factorial : ℤ) := by
    rw [show 3 * (k + 1) = 3 * k + 3 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast; ring
  push_cast at h1 h0
  rw [hf1, hf3, ← h0] at h1
  have hmul : ((k + 1 : ℕ) : ℤ) * (k.factorial : ℤ) ^ 3 *
      (((k + 1 : ℕ) : ℤ) ^ 2 * (azMidCoeff (k + 1) : ℤ) -
        3 * (3 * (k : ℤ) + 1) * (3 * (k : ℤ) + 2) * (azMidCoeff k : ℤ)) = 0 := by
    push_cast at h1 ⊢; linear_combination h1
  have hfac_ne : ((k + 1 : ℕ) : ℤ) * (k.factorial : ℤ) ^ 3 ≠ 0 :=
    mul_ne_zero (by positivity) (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hfac_ne)

private theorem azMidSeriesZ_ode :
    (PowerSeries.X * (1 - 27 * PowerSeries.X) : ℤ⟦X⟧) * d⁄dX (d⁄dX azMidSeriesZ) +
      (1 - 54 * PowerSeries.X) * d⁄dX azMidSeriesZ - 6 * azMidSeriesZ = 0 := by
  ext n
  have hexp :
      (PowerSeries.X * (1 - 27 * PowerSeries.X) : ℤ⟦X⟧) * d⁄dX (d⁄dX azMidSeriesZ) +
        (1 - 54 * PowerSeries.X) * d⁄dX azMidSeriesZ - 6 * azMidSeriesZ =
      PowerSeries.X ^ 1 * d⁄dX (d⁄dX azMidSeriesZ) -
        27 * (PowerSeries.X ^ 2 * d⁄dX (d⁄dX azMidSeriesZ)) + d⁄dX azMidSeriesZ -
        54 * (PowerSeries.X ^ 1 * d⁄dX azMidSeriesZ) - 6 * azMidSeriesZ := by ring
  rw [hexp, map_zero]
  simp only [map_sub, map_add, PowerSeries.coeff_ofNat_mul, coeff_X_pow_mul_ps]
  rcases n with _ | _ | m
  · simp [PowerSeries.coeff_derivative, azMidCoeff_zero, azMidCoeff_one]
  · simp only [show (1 : ℕ) ≤ 1 from le_rfl, show ¬(2 ≤ 1) by decide, ↓reduceIte, Nat.sub_self,
      PowerSeries.coeff_derivative, coeff_azMidSeriesZ]
    have h1 := azMidCoeff_succ_rel 1
    push_cast at h1 ⊢; linear_combination h1
  · have h1 : 1 ≤ m + 2 := by omega
    have h2 : 2 ≤ m + 2 := by omega
    simp only [h1, h2, ↓reduceIte, show m + 2 - 1 = m + 1 by omega,
      show m + 2 - 2 = m by omega, PowerSeries.coeff_derivative, coeff_azMidSeriesZ]
    have hm := azMidCoeff_succ_rel (m + 2)
    push_cast at hm ⊢; linear_combination hm

private theorem deriv_oneSubTwoXInvZ : d⁄dX oneSubTwoXInvZ = 2 * oneSubTwoXInvZ ^ 2 := by
  have hd := congrArg (d⁄dX) mul_oneSubTwoXInvZ
  rw [PowerSeries.derivative_one, Derivation.leibniz, map_sub, PowerSeries.derivative_one,
    Derivation.leibniz, PowerSeries.derivative_X,
    show d⁄dX (2 : ℤ⟦X⟧) = 0 from PowerSeries.derivative_C (r := (2 : ℤ))] at hd
  simp only [smul_eq_mul] at hd
  calc d⁄dX oneSubTwoXInvZ
      = oneSubTwoXInvZ * ((1 - 2 * PowerSeries.X) * d⁄dX oneSubTwoXInvZ) := by
          rw [← mul_assoc, oneSubTwoXInvZ_mul, one_mul]
    _ = 2 * oneSubTwoXInvZ ^ 2 := by linear_combination oneSubTwoXInvZ * hd

/-- Formal power series identity `(1 - 2X) * franelSeriesZ = azMidSeriesZ(X^2 / (1 - 2X)^3)`
over `ℤ⟦X⟧` (`h = g(y) / (1 - 2x)` in `apery.tex`, L395). -/
theorem one_sub_two_X_mul_franelSeriesZ_eq_subst :
    (1 - 2 * PowerSeries.X : ℤ⟦X⟧) * franelSeriesZ = azMidSeriesZ.subst franelHypSubstZ := by
  set inv : ℤ⟦X⟧ := oneSubTwoXInvZ
  have hinv_r : (1 - 2 * PowerSeries.X : ℤ⟦X⟧) * inv = 1 := mul_oneSubTwoXInvZ
  have hinv_l : inv * (1 - 2 * PowerSeries.X : ℤ⟦X⟧) = 1 := oneSubTwoXInvZ_mul
  have hd_inv : d⁄dX inv = 2 * inv ^ 2 := deriv_oneSubTwoXInvZ
  let G0 : ℤ⟦X⟧ := azMidSeriesZ.subst franelHypSubstZ
  let G1 : ℤ⟦X⟧ := (d⁄dX azMidSeriesZ).subst franelHypSubstZ
  let G2 : ℤ⟦X⟧ := (d⁄dX (d⁄dX azMidSeriesZ)).subst franelHypSubstZ
  let u : ℤ⟦X⟧ := inv * G0
  suffices hu_eq : u = franelSeriesZ by
    rw [← hu_eq]; dsimp [u]; rw [← mul_assoc, hinv_r, one_mul]
  refine eq_franelSeriesZ_of_ode ?_ ?_
  · dsimp [u, G0, inv]
    have hcG0 : PowerSeries.constantCoeff (azMidSeriesZ.subst franelHypSubstZ) = 1 := by
      change MvPowerSeries.constantCoeff (azMidSeriesZ.subst franelHypSubstZ) = 1
      rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero constantCoeff_franelHypSubstZ,
        constantCoeff_azMidSeriesZ, map_one]
    rw [map_mul, constantCoeff_oneSubTwoXInvZ, hcG0, mul_one]
  · have hd_pow : ∀ k : ℕ, d⁄dX (inv ^ (k + 1)) = 2 * ((k + 1 : ℕ) : ℤ) * inv ^ (k + 2) :=
      fun k ↦ by rw [PowerSeries.derivative_pow, hd_inv]; push_cast; ring
    have hd_z : d⁄dX franelHypSubstZ =
        (2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * inv ^ 4 := by
      change d⁄dX (PowerSeries.X ^ 2 * inv ^ 3) = _
      rw [Derivation.leibniz, hd_pow 2, PowerSeries.derivative_pow, PowerSeries.derivative_X,
        smul_eq_mul, smul_eq_mul]
      have hpad : inv ^ 3 = (1 - 2 * PowerSeries.X) * inv ^ 4 := by
        calc inv ^ 3 = ((1 - 2 * PowerSeries.X) * inv) * inv ^ 3 := by rw [hinv_r, one_mul]
          _ = (1 - 2 * PowerSeries.X) * inv ^ 4 := by ring
      rw [hpad]; push_cast; ring
    have hd2_z : d⁄dX (d⁄dX franelHypSubstZ) =
        (2 + 16 * PowerSeries.X + 8 * PowerSeries.X ^ 2) * inv ^ 5 := by
      rw [hd_z, Derivation.leibniz, hd_pow 3, smul_eq_mul, smul_eq_mul]
      have hpoly : d⁄dX (2 * PowerSeries.X + 2 * PowerSeries.X ^ 2 : ℤ⟦X⟧) =
          2 + 4 * PowerSeries.X := by
        rw [map_add, Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_X,
          PowerSeries.derivative_pow, PowerSeries.derivative_X,
          show d⁄dX (2 : ℤ⟦X⟧) = 0 from PowerSeries.derivative_C (r := (2 : ℤ))]
        simp only [smul_eq_mul]; push_cast; ring
      have hpad : inv ^ 4 = (1 - 2 * PowerSeries.X) * inv ^ 5 := by
        calc inv ^ 4 = ((1 - 2 * PowerSeries.X) * inv) * inv ^ 4 := by rw [hinv_r, one_mul]
          _ = (1 - 2 * PowerSeries.X) * inv ^ 5 := by ring
      rw [hpoly, hpad]; push_cast; ring
    have hd_G0 : d⁄dX G0 = G1 * d⁄dX franelHypSubstZ :=
      PowerSeries.derivative_subst hasSubst_franelHypSubstZ
    have hd_G1 : d⁄dX G1 = G2 * d⁄dX franelHypSubstZ :=
      PowerSeries.derivative_subst hasSubst_franelHypSubstZ
    have hd_u : d⁄dX u = 2 * inv ^ 2 * G0 + (2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) *
        inv ^ 5 * G1 := by
      dsimp [u]
      rw [Derivation.leibniz, hd_G0, hd_inv, hd_z, smul_eq_mul, smul_eq_mul]; ring
    have hd2_u : d⁄dX (d⁄dX u) =
        8 * inv ^ 3 * G0 + (2 + 24 * PowerSeries.X + 16 * PowerSeries.X ^ 2) * inv ^ 6 * G1 +
          (2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) ^ 2 * inv ^ 9 * G2 := by
      rw [hd_u, map_add]
      have ht1 : d⁄dX (2 * inv ^ 2 * G0) =
          8 * inv ^ 3 * G0 + 2 * inv ^ 2 * (G1 * ((2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) *
            inv ^ 4)) := by
        rw [mul_assoc 2, Derivation.leibniz, Derivation.leibniz, hd_G0, hd_z, hd_pow 1,
          show d⁄dX (2 : ℤ⟦X⟧) = 0 from PowerSeries.derivative_C (r := (2 : ℤ))]
        simp only [smul_eq_mul]; push_cast; ring
      have ht2 : d⁄dX ((2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * inv ^ 5 * G1) =
          d⁄dX (d⁄dX franelHypSubstZ * inv) * G1 +
            (2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) ^ 2 * inv ^ 9 * G2 := by
        have heq : (2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * inv ^ 5 =
            d⁄dX franelHypSubstZ * inv := by rw [hd_z]; ring
        rw [heq, Derivation.leibniz, hd_G1, hd_z, smul_eq_mul, smul_eq_mul]; ring
      have ht3 : d⁄dX (d⁄dX franelHypSubstZ * inv) =
          (2 + 20 * PowerSeries.X + 12 * PowerSeries.X ^ 2) * inv ^ 6 := by
        rw [Derivation.leibniz, hd_inv, hd2_z, hd_z, smul_eq_mul, smul_eq_mul]; ring
      rw [ht1, ht2, ht3]; ring
    have hg_sub : franelHypSubstZ * (1 - 27 * franelHypSubstZ) * G2 +
        (1 - 54 * franelHypSubstZ) * G1 - 6 * G0 = 0 := by
      have h := congrArg (PowerSeries.substAlgHom hasSubst_franelHypSubstZ) azMidSeriesZ_ode
      simp only [map_sub, map_add, map_mul, map_one, map_ofNat, map_zero,
        PowerSeries.substAlgHom_X] at h
      rw [PowerSeries.coe_substAlgHom] at h
      exact h
    have hz_clear : (1 - 2 * PowerSeries.X) ^ 3 * franelHypSubstZ = PowerSeries.X ^ 2 := by
      rw [franelHypSubstZ_def]
      calc (1 - 2 * PowerSeries.X) ^ 3 * (PowerSeries.X ^ 2 * inv ^ 3)
          = PowerSeries.X ^ 2 * ((1 - 2 * PowerSeries.X) * inv) ^ 3 := by ring
        _ = PowerSeries.X ^ 2 := by rw [hinv_r, one_pow, mul_one]
    have hg_poly :
        PowerSeries.X ^ 2 * ((1 - 2 * PowerSeries.X) ^ 3 - 27 * PowerSeries.X ^ 2) * G2 +
          (1 - 2 * PowerSeries.X) ^ 3 *
            ((1 - 2 * PowerSeries.X) ^ 3 - 54 * PowerSeries.X ^ 2) * G1 -
          6 * (1 - 2 * PowerSeries.X) ^ 6 * G0 = 0 := by
      have hmul := congrArg (fun S : ℤ⟦X⟧ ↦ (1 - 2 * PowerSeries.X) ^ 6 * S) hg_sub
      rw [mul_zero] at hmul
      calc PowerSeries.X ^ 2 * ((1 - 2 * PowerSeries.X) ^ 3 - 27 * PowerSeries.X ^ 2) * G2 +
            (1 - 2 * PowerSeries.X) ^ 3 *
              ((1 - 2 * PowerSeries.X) ^ 3 - 54 * PowerSeries.X ^ 2) * G1 -
            6 * (1 - 2 * PowerSeries.X) ^ 6 * G0
          = ((1 - 2 * PowerSeries.X) ^ 3 * franelHypSubstZ) *
              ((1 - 2 * PowerSeries.X) ^ 3 - 27 * ((1 - 2 * PowerSeries.X) ^ 3 *
                franelHypSubstZ)) * G2 +
            (1 - 2 * PowerSeries.X) ^ 3 *
              ((1 - 2 * PowerSeries.X) ^ 3 - 54 * ((1 - 2 * PowerSeries.X) ^ 3 *
                franelHypSubstZ)) * G1 -
            6 * (1 - 2 * PowerSeries.X) ^ 6 * G0 := by rw [hz_clear]
        _ = (1 - 2 * PowerSeries.X) ^ 6 *
              (franelHypSubstZ * (1 - 27 * franelHypSubstZ) * G2 +
                (1 - 54 * franelHypSubstZ) * G1 - 6 * G0) := by ring
        _ = 0 := hmul
    have hkill : (1 - 2 * PowerSeries.X : ℤ⟦X⟧) ^ 9 *
        (((franelODEP2 : ℤ[X]) : ℤ⟦X⟧) * d⁄dX (d⁄dX u) +
          ((franelODEP1 : ℤ[X]) : ℤ⟦X⟧) * d⁄dX u +
          ((franelODEP0 : ℤ[X]) : ℤ⟦X⟧) * u) = 0 := by
      have hp_cancel : ∀ a b : ℕ, a + b = 9 →
          (1 - 2 * PowerSeries.X : ℤ⟦X⟧) ^ 9 * inv ^ a = (1 - 2 * PowerSeries.X) ^ b := by
        intro a b hab
        rw [← hab, pow_add, mul_comm ((1 - 2 * PowerSeries.X) ^ a), mul_assoc, ← mul_pow,
          hinv_r, one_pow, mul_one]
      have hp2 : ((franelODEP2 : ℤ[X]) : ℤ⟦X⟧) =
          PowerSeries.X * (PowerSeries.X + 1) * (8 * PowerSeries.X - 1) := by
        change Polynomial.coeToPowerSeries.ringHom franelODEP2 = _
        simp only [franelODEP2_def, map_mul, map_add, map_sub, map_one, map_ofNat]
        rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
      have hp1 : ((franelODEP1 : ℤ[X]) : ℤ⟦X⟧) =
          24 * PowerSeries.X ^ 2 + 14 * PowerSeries.X - 1 := by
        change Polynomial.coeToPowerSeries.ringHom franelODEP1 = _
        simp only [franelODEP1_def, map_mul, map_add, map_sub, map_one, map_ofNat, map_pow]
        rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
      have hp0 : ((franelODEP0 : ℤ[X]) : ℤ⟦X⟧) = 8 * PowerSeries.X + 2 := by
        change Polynomial.coeToPowerSeries.ringHom franelODEP0 = _
        simp only [franelODEP0_def, map_mul, map_add, map_ofNat]
        rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
      dsimp [u]
      rw [hd2_u, hd_u, hp2, hp1, hp0]
      have h9 := hp_cancel 9 0 (by omega)
      have h6 := hp_cancel 6 3 (by omega)
      have h5 := hp_cancel 5 4 (by omega)
      have h3 := hp_cancel 3 6 (by omega)
      have h2 := hp_cancel 2 7 (by omega)
      have h1 := hp_cancel 1 8 (by omega)
      calc (1 - 2 * PowerSeries.X : ℤ⟦X⟧) ^ 9 *
            (PowerSeries.X * (PowerSeries.X + 1) * (8 * PowerSeries.X - 1) *
              (8 * inv ^ 3 * G0 + (2 + 24 * PowerSeries.X + 16 * PowerSeries.X ^ 2) * inv ^ 6 * G1 +
                (2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) ^ 2 * inv ^ 9 * G2) +
              (24 * PowerSeries.X ^ 2 + 14 * PowerSeries.X - 1) *
                (2 * inv ^ 2 * G0 + (2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * inv ^ 5 * G1) +
              (8 * PowerSeries.X + 2) * (inv * G0))
          = PowerSeries.X * (PowerSeries.X + 1) * (8 * PowerSeries.X - 1) *
              (8 * ((1 - 2 * PowerSeries.X) ^ 9 * inv ^ 3) * G0 +
                (2 + 24 * PowerSeries.X + 16 * PowerSeries.X ^ 2) *
                  ((1 - 2 * PowerSeries.X) ^ 9 * inv ^ 6) * G1 +
                (2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) ^ 2 *
                  ((1 - 2 * PowerSeries.X) ^ 9 * inv ^ 9) * G2) +
              (24 * PowerSeries.X ^ 2 + 14 * PowerSeries.X - 1) *
                (2 * ((1 - 2 * PowerSeries.X) ^ 9 * inv ^ 2) * G0 +
                  (2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) *
                    ((1 - 2 * PowerSeries.X) ^ 9 * inv ^ 5) * G1) +
              (8 * PowerSeries.X + 2) * (((1 - 2 * PowerSeries.X) ^ 9 * inv ^ 1) * G0) := by ring
        _ = (-4 * PowerSeries.X * (PowerSeries.X + 1)) *
              (PowerSeries.X ^ 2 * ((1 - 2 * PowerSeries.X) ^ 3 - 27 * PowerSeries.X ^ 2) * G2 +
                (1 - 2 * PowerSeries.X) ^ 3 *
                  ((1 - 2 * PowerSeries.X) ^ 3 - 54 * PowerSeries.X ^ 2) * G1 -
                6 * (1 - 2 * PowerSeries.X) ^ 6 * G0) := by
              rw [h9, h6, h5, h3, h2, h1]; ring
        _ = 0 := by rw [hg_poly, mul_zero]
    have hunit : IsUnit (1 - 2 * PowerSeries.X : ℤ⟦X⟧) :=
      ⟨⟨1 - 2 * PowerSeries.X, inv, hinv_r, hinv_l⟩, rfl⟩
    exact (hunit.pow 9).mul_right_eq_zero.mp hkill

private theorem g27Coeff_eq_azMidCoeff_mul_inv_pow {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) :
    ∀ k : ℕ, k < p → g27Coeff p k = (azMidCoeff k : ZMod p) * (27 : ZMod p)⁻¹ ^ k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := g27Coeff_eq_azMidCoeff_mul_inv_pow hp3 k (Nat.lt_of_succ_lt hk)
    have h3 : (3 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_three hp3
    have h27 : (27 : ZMod p) = (3 : ZMod p) ^ 3 := by norm_num
    have hk1_ne : (k + 1 : ZMod p) ≠ 0 := by
      have hd : ¬ p ∣ (k + 1) := Nat.not_dvd_of_pos_of_lt k.succ_pos hk
      rw [show ((k : ZMod p) + 1) = ((k + 1 : ℕ) : ZMod p) by push_cast; ring]
      exact mt (ZMod.natCast_eq_zero_iff (k + 1) p).mp hd
    have hrel := congrArg (fun x : ℤ ↦ (x : ZMod p)) (azMidCoeff_succ_rel k)
    push_cast at hrel
    rw [g27Coeff_succ, ih, div_eq_iff (pow_ne_zero 2 hk1_ne)]
    calc (azMidCoeff k : ZMod p) * (27 : ZMod p)⁻¹ ^ k * ((k : ZMod p) + (3 : ZMod p)⁻¹) *
          ((k : ZMod p) + 2 * (3 : ZMod p)⁻¹)
        = (27 : ZMod p)⁻¹ ^ k * (3 : ZMod p)⁻¹ ^ 3 *
            (3 * (3 * (k : ZMod p) + 1) * (3 * (k : ZMod p) + 2) * (azMidCoeff k : ZMod p)) := by
          field_simp [h3]
      _ = (27 : ZMod p)⁻¹ ^ k * (27 : ZMod p)⁻¹ *
            ((k + 1 : ZMod p) ^ 2 * (azMidCoeff (k + 1) : ZMod p)) := by
          rw [← hrel, h27, ← inv_pow (3 : ZMod p) 3]
      _ = (azMidCoeff (k + 1) : ZMod p) * (27 : ZMod p)⁻¹ ^ (k + 1) * (k + 1 : ZMod p) ^ 2 := by
          rw [pow_succ]; ring

/-- For any prime `p ≠ 3`, `(HPoly p).eval (-1) = (g27Poly p).eval 1` in `ZMod p`. -/
theorem HPoly_eval_neg_one_eq_g27Poly_eval_one {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) :
    (HPoly p).eval (-1) = (g27Poly p).eval 1 := by
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let zp : (ZMod p)⟦X⟧ := PowerSeries.map φ franelHypSubstZ
  have hzp0 : PowerSeries.constantCoeff zp = 0 := by
    dsimp [zp]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_franelHypSubstZ, map_zero]
  have hhas_zp : PowerSeries.HasSubst zp := PowerSeries.HasSubst.of_constantCoeff_zero' hzp0
  let invp : (ZMod p)⟦X⟧ := PowerSeries.map φ oneSubTwoXInvZ
  have hinvp_r : (1 - 2 * PowerSeries.X : (ZMod p)⟦X⟧) * invp = 1 := by
    have h := congrArg (PowerSeries.map φ) mul_oneSubTwoXInvZ
    simpa [invp, map_ofNat] using h
  have hzp_eq : zp = PowerSeries.X ^ 2 * invp ^ 3 := by
    dsimp [zp]; rw [franelHypSubstZ_def]; simp [invp]
  have hsub_p : (1 - 2 * PowerSeries.X : (ZMod p)⟦X⟧) * franelSeries p =
      (azMidSeries p).subst zp := by
    have h := congrArg (PowerSeries.map φ) one_sub_two_X_mul_franelSeriesZ_eq_subst
    have hm : PowerSeries.map φ (azMidSeriesZ.subst franelHypSubstZ) =
        (azMidSeriesZ.map φ).subst (franelHypSubstZ.map φ) :=
      PowerSeries.map_subst (h := φ) hasSubst_franelHypSubstZ azMidSeriesZ
    rw [map_mul, hm] at h
    simpa [franelSeries_def, azMidSeries_def, zp, map_ofNat] using h
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp_pos
  have htrunc_eq :
      ((HPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧) =
        (1 - 2 * PowerSeries.X : (ZMod p)⟦X⟧) ^ (p - 1) *
          ((azMidPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧).subst zp := by
    have hlhs : (1 - 2 * PowerSeries.X : (ZMod p)⟦X⟧) * franelSeries p =
        (1 - 2 * PowerSeries.X) * ((HPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧) *
          franelSeries p ^ p := by
      conv_lhs => rw [franelSeries_eq_HPoly_mul_pow p]
      ring
    have hrhs : (azMidSeries p).subst zp =
        ((azMidPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧).subst zp *
          (1 - 2 * PowerSeries.X) ^ p * franelSeries p ^ p := by
      conv_lhs => rw [azMidSeries_eq_azMidPoly_mul_pow p]
      rw [PowerSeries.subst_mul hhas_zp, PowerSeries.subst_pow hhas_zp, ← hsub_p, mul_pow]
      ring
    rw [hlhs] at hsub_p
    have heq1 := hsub_p.trans hrhs
    have hunit_f : IsUnit (franelSeries p) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr
        (by rw [constantCoeff_franelSeries]; exact isUnit_one)
    have heq2 : (1 - 2 * PowerSeries.X : (ZMod p)⟦X⟧) * ((HPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧) =
        (1 - 2 * PowerSeries.X) * ((1 - 2 * PowerSeries.X) ^ (p - 1) *
          ((azMidPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧).subst zp) := by
      have hc := (hunit_f.pow p).mul_right_cancel heq1
      have hp_pow : (1 - 2 * PowerSeries.X : (ZMod p)⟦X⟧) ^ (p - 1) *
          (1 - 2 * PowerSeries.X) = (1 - 2 * PowerSeries.X) ^ p := by
        rw [← pow_succ, hp1]
      rw [← hp_pow] at hc
      linear_combination hc
    have hunit_12 : IsUnit (1 - 2 * PowerSeries.X : (ZMod p)⟦X⟧) :=
      ⟨⟨1 - 2 * PowerSeries.X, invp, hinvp_r, by rw [mul_comm]; exact hinvp_r⟩, rfl⟩
    exact hunit_12.mul_left_cancel heq2
  let P_rhs : (ZMod p)[X] := ∑ k ∈ Finset.range p,
    Polynomial.C (azMidCoeff k : ZMod p) * Polynomial.X ^ (2 * k) *
      ((1 - 2 * Polynomial.X) ^ 3) ^ (p - 1 - k)
  have hpoly_ps :
      (((1 - 2 * Polynomial.X) ^ (2 * (p - 1)) * HPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧) =
        (P_rhs : (ZMod p)⟦X⟧) := by
    have haz_sum : azMidPoly p = ∑ k ∈ Finset.range p,
        Polynomial.C (azMidCoeff k : ZMod p) * Polynomial.X ^ k := by
      ext k
      rw [coeff_azMidPoly, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hkp
      · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk])
          (fun hm ↦ absurd (Finset.mem_range.mpr hkp) hm)]
        simp
      · exact (Finset.sum_eq_zero fun j hj ↦ by
          have : k ≠ j := fun h ↦ hkp (h ▸ Finset.mem_range.mp hj)
          simp [this]).symm
    have hsub_aeval : ((azMidPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧).subst zp =
        ∑ k ∈ Finset.range p, PowerSeries.C (azMidCoeff k : ZMod p) * zp ^ k := by
      rw [PowerSeries.subst_coe hhas_zp, haz_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    have hlhs_coe :
        (((1 - 2 * Polynomial.X) ^ (2 * (p - 1)) * HPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧) =
          (1 - 2 * PowerSeries.X) ^ (2 * (p - 1)) * ((HPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧) := by
      change Polynomial.coeToPowerSeries.ringHom (_ * HPoly p) = _
      simp only [map_mul, map_pow, map_sub, map_one, map_ofNat]
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X]
    have hrhs_coe : (P_rhs : (ZMod p)⟦X⟧) =
        ∑ k ∈ Finset.range p,
          PowerSeries.C (azMidCoeff k : ZMod p) * PowerSeries.X ^ (2 * k) *
            ((1 - 2 * PowerSeries.X) ^ 3) ^ (p - 1 - k) := by
      change Polynomial.coeToPowerSeries.ringHom
        (∑ k ∈ Finset.range p, Polynomial.C (azMidCoeff k : ZMod p) * Polynomial.X ^ (2 * k) *
          ((1 - 2 * Polynomial.X) ^ 3) ^ (p - 1 - k)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_mul, map_pow, map_sub, map_one, map_ofNat]
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, Polynomial.coe_X]
    rw [hlhs_coe, hrhs_coe, htrunc_eq, hsub_aeval]
    calc (1 - 2 * PowerSeries.X : (ZMod p)⟦X⟧) ^ (2 * (p - 1)) *
          ((1 - 2 * PowerSeries.X) ^ (p - 1) *
            ∑ k ∈ Finset.range p, PowerSeries.C (azMidCoeff k : ZMod p) * zp ^ k)
        = ∑ k ∈ Finset.range p,
            PowerSeries.C (azMidCoeff k : ZMod p) *
              (((1 - 2 * PowerSeries.X) ^ 3) ^ (p - 1) * zp ^ k) := by
          rw [← mul_assoc, ← pow_add, show 2 * (p - 1) + (p - 1) = 3 * (p - 1) by omega,
            pow_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ Finset.range p,
            PowerSeries.C (azMidCoeff k : ZMod p) * PowerSeries.X ^ (2 * k) *
              ((1 - 2 * PowerSeries.X) ^ 3) ^ (p - 1 - k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkle : k ≤ p - 1 := by have := Finset.mem_range.mp hk; omega
          have hk_split : p - 1 = (p - 1 - k) + k := (Nat.sub_add_cancel hkle).symm
          rw [hzp_eq]
          calc PowerSeries.C (azMidCoeff k : ZMod p) *
                (((1 - 2 * PowerSeries.X) ^ 3) ^ (p - 1) * (PowerSeries.X ^ 2 * invp ^ 3) ^ k)
              = PowerSeries.C (azMidCoeff k : ZMod p) * (PowerSeries.X ^ 2) ^ k *
                  (((1 - 2 * PowerSeries.X) ^ 3) ^ (p - 1 - k) *
                    (((1 - 2 * PowerSeries.X) * invp) ^ (3 * k))) := by
                conv_lhs => rw [hk_split, pow_add]
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow]
                ring
            _ = PowerSeries.C (azMidCoeff k : ZMod p) * PowerSeries.X ^ (2 * k) *
                  ((1 - 2 * PowerSeries.X) ^ 3) ^ (p - 1 - k) := by
                rw [hinvp_r, one_pow, mul_one, ← pow_mul]
  have hpoly : (1 - 2 * Polynomial.X) ^ (2 * (p - 1)) * HPoly p = P_rhs :=
    Polynomial.coe_inj.mp hpoly_ps
  have hev := congrArg (Polynomial.eval (-1 : ZMod p)) hpoly
  have h3 : (3 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_three hp3
  have h3_pow : (3 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h3
  have h27 : (27 : ZMod p) ≠ 0 := by
    rw [show (27 : ZMod p) = (3 : ZMod p) ^ 3 by norm_num]; exact pow_ne_zero 3 h3
  have h27_pow : (27 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h27
  have hev_12 : Polynomial.eval (-1 : ZMod p) (1 - 2 * Polynomial.X) = 3 := by
    simp; norm_num
  rw [Polynomial.eval_mul, Polynomial.eval_pow, hev_12, mul_comm 2 (p - 1), pow_mul, h3_pow,
    one_pow, one_mul] at hev
  rw [hev, eval_one_g27Poly]
  dsimp [P_rhs]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ p - 1 := by have := Finset.mem_range.mp hk; omega
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_pow, hev_12,
    pow_mul (-1 : ZMod p) 2 k, neg_one_sq, one_pow, mul_one,
    show (3 : ZMod p) ^ 3 = 27 by norm_num,
    g27Coeff_eq_azMidCoeff_mul_inv_pow hp3 k (Finset.mem_range.mp hk)]
  have hinv_pow : (27 : ZMod p) ^ (p - 1 - k) = (27 : ZMod p)⁻¹ ^ k := by
    apply mul_right_cancel₀ (pow_ne_zero k h27)
    rw [← pow_add, Nat.sub_add_cancel hkle, h27_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero k h27)]
  rw [hinv_pow]

/-- For primes `p ≡ 1 (mod 6)`, `(HPoly p).eval (-1) = 1`. -/
theorem HPoly_eval_neg_one_of_mod_six_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 6 = 1) :
    (HPoly p).eval (-1) = 1 := by
  rw [HPoly_eval_neg_one_eq_g27Poly_eval_one (by omega), eval_one_g27Poly_of_mod_six_eq_one hp]

/-- For primes `p ≡ 5 (mod 6)`, `(HPoly p).eval (-1) = -1`. -/
theorem HPoly_eval_neg_one_of_mod_six_eq_five {p : ℕ} [Fact p.Prime] (hp : p % 6 = 5) :
    (HPoly p).eval (-1) = -1 := by
  rw [HPoly_eval_neg_one_eq_g27Poly_eval_one (by omega), eval_one_g27Poly_of_mod_six_eq_five hp]

/-- Palindromic symmetry of `HPoly p` for any odd prime `p`:
`(HPoly p).coeff (p - 1 - m) * (-8)^m = (HPoly p).coeff m` for all `m < p`. -/
theorem HPoly_az_palindromic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ m : ℕ, m < p →
      (HPoly p).coeff (p - 1 - m) * (-8 : ZMod p) ^ m = (HPoly p).coeff m := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hp3_le : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le; omega
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmp
    rcases m with _ | m'
    · rw [Nat.sub_zero, pow_zero, mul_one, coeff_HPoly,
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_lt hp_pos zero_lt_one) h,
        franelCoeff_p_sub_one_zmod hp2, HPoly_coeff_zero]
    · rcases m' with _ | k
      · have hrec := congrArg (fun x : ℤ ↦ (x : ZMod p))
          (franelCoeff_recurrence (p - 1) (by omega))
        rw [Nat.sub_add_cancel hp_pos] at hrec
        push_cast at hrec
        rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self] at hrec
        have hb_last : (franelCoeff (p - 1) : ZMod p) = 1 := franelCoeff_p_sub_one_zmod hp2
        rw [hb_last] at hrec
        rw [pow_one, coeff_HPoly,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega : p - 1 - 1 < p) h,
          HPoly_coeff_one (by omega)]
        linear_combination hrec
      · have hk1_lt : k + 1 < p := by omega
        have hk_lt : k < p := by omega
        have ih1 := ih (k + 1) (by omega) hk1_lt
        have ih0 := ih k (by omega) hk_lt
        set j : ℕ := p - 1 - (k + 1)
        have hj1 : 1 ≤ j := by omega
        have hj_succ : j + 1 = p - 1 - k := by omega
        have hj_pred : j - 1 = p - 1 - (k + 2) := by omega
        have hrec_hi := congrArg (fun x : ℤ ↦ (x : ZMod p)) (franelCoeff_recurrence j hj1)
        have hrec_lo := congrArg (fun x : ℤ ↦ (x : ZMod p))
          (franelCoeff_recurrence (k + 1) (by omega))
        rw [hj_succ, hj_pred] at hrec_hi
        rw [show k + 1 - 1 = k by omega] at hrec_lo
        push_cast at hrec_hi hrec_lo
        have hj_cast : (j : ZMod p) = -(((k + 1 : ℕ) : ZMod p) + 1) := by
          have hj_add : j + (k + 2) = p := by omega
          have hc := congrArg (fun n : ℕ ↦ (n : ZMod p)) hj_add
          rw [Nat.cast_add, ZMod.natCast_self] at hc
          push_cast at hc ⊢; linear_combination hc
        rw [hj_cast] at hrec_hi
        rw [coeff_HPoly, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j < p) h,
          coeff_HPoly, ite_eq_left_iff.mpr fun h ↦ absurd hk1_lt h] at ih1
        rw [coeff_HPoly, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : p - 1 - k < p) h,
          coeff_HPoly, ite_eq_left_iff.mpr fun h ↦ absurd hk_lt h] at ih0
        rw [coeff_HPoly, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : p - 1 - (k + 2) < p) h,
          coeff_HPoly, ite_eq_left_iff.mpr fun h ↦ absurd hmp h]
        have hmul : (((k + 1 : ℕ) : ZMod p) + 1) ^ 2 *
            ((franelCoeff (p - 1 - (k + 2)) : ZMod p) * (-8 : ZMod p) ^ (k + 2) -
              (franelCoeff (k + 2) : ZMod p)) = 0 := by
          have hpow1 : (-8 : ZMod p) ^ (k + 1) = (-8) * (-8 : ZMod p) ^ k := by rw [pow_succ']
          have hpow2 : (-8 : ZMod p) ^ (k + 2) = (-8) ^ 2 * (-8 : ZMod p) ^ k := by
            rw [pow_add]; ring
          rw [hpow1] at ih1
          rw [hpow2]
          push_cast at hrec_hi hrec_lo ih1 ih0 ⊢
          linear_combination (-8 : ZMod p) ^ (k + 1) * hrec_hi - hrec_lo +
            (7 * ((k : ZMod p) + 1) ^ 2 + 7 * ((k : ZMod p) + 1) + 2) * ih1 +
            8 * ((k : ZMod p) + 1) ^ 2 * ih0
        have hnz : (((k + 1 : ℕ) : ZMod p) + 1) ≠ 0 := by
          have hd : ¬ p ∣ (k + 2) := Nat.not_dvd_of_pos_of_lt (by omega) hmp
          rw [show (((k + 1 : ℕ) : ZMod p) + 1) = ((k + 2 : ℕ) : ZMod p) by push_cast; ring]
          exact mt (ZMod.natCast_eq_zero_iff (k + 2) p).mp hd
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hnz))

/-- Polynomial form of the Almkvist–Zudilin symmetry `H_p = σ_ξ(H_p) * X^{p-1}` for any odd prime
`p`. -/
theorem HPoly_az_revPoly_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ k ∈ Finset.range p,
      Polynomial.C ((HPoly p).coeff k * (-8 : ZMod p)⁻¹ ^ k) * Polynomial.X ^ (p - 1 - k)) =
      HPoly p := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have h8 : (-8 : ZMod p) ≠ 0 :=
    neg_ne_zero.mpr (by
      rw [show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]
      exact pow_ne_zero 3 (zmod_ne_zero_of_prime_ne Nat.prime_two hp2))
  have h8_pow : (-8 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h8
  ext m
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hmp : m < p
  · rw [Finset.sum_eq_single (p - 1 - m)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m = p - 1 - (p - 1 - m)) h]
      have hpal := HPoly_az_palindromic hp2 m hmp
      have hinv : (-8 : ZMod p)⁻¹ ^ (p - 1 - m) = (-8 : ZMod p) ^ m := by
        apply mul_right_cancel₀ (pow_ne_zero (p - 1 - m) h8)
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h8), ← pow_add,
          show m + (p - 1 - m) = p - 1 by omega, h8_pow]
      rw [hinv, hpal]
    · intro k hk hne
      have hkp : k < p := Finset.mem_range.mp hk
      have hne' : m ≠ p - 1 - k := fun heq ↦ hne (by omega)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne'
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (have : NeZero p := ⟨hp_pos.ne'⟩; natDegree_HPoly_lt) (not_lt.mp hmp))]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hmp (by omega))

private noncomputable def mobiusHomog (p m : ℕ) (Q : (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ n ∈ Finset.range (m + 1),
    Polynomial.C (Q.coeff n) *
      (Polynomial.C (8 : ZMod p)⁻¹ - Polynomial.X) ^ n * (Polynomial.X + 1) ^ (m - n)

/-- Homogenized polynomial form `∑_{n=0}^{p-1} b_n (1/8 - X)^n (X + 1)^{p-1-n}` of
`σ(H_p) * (X + 1)^{p-1}` in `(ZMod p)[X]`. -/
noncomputable def aperyMobiusPoly (p : ℕ) : (ZMod p)[X] :=
  mobiusHomog p (p - 1) (HPoly p)

/-- Definitional unfolding of `aperyMobiusPoly`. -/
theorem aperyMobiusPoly_def (p : ℕ) :
    aperyMobiusPoly p = ∑ n ∈ Finset.range p,
      Polynomial.C ((HPoly p).coeff n) *
        (Polynomial.C (8 : ZMod p)⁻¹ - Polynomial.X) ^ n * (Polynomial.X + 1) ^ (p - 1 - n) := by
  by_cases hp0 : p = 0
  · subst hp0; simp [aperyMobiusPoly, mobiusHomog, coeff_HPoly]
  · rw [aperyMobiusPoly, mobiusHomog, Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0)]

private theorem mobiusHomog_natDegree_le {p m : ℕ} (Q : (ZMod p)[X]) :
    (mobiusHomog p m Q).natDegree ≤ m := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
  have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hdU : (Polynomial.C (8 : ZMod p)⁻¹ - Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) Polynomial.natDegree_X_le)
  have hdV : (Polynomial.X + (1 : (ZMod p)[X])).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le Polynomial.natDegree_X_le (by simp))
  have hUn : ((Polynomial.C (8 : ZMod p)⁻¹ - Polynomial.X) ^ n).natDegree ≤ n :=
    Polynomial.natDegree_pow_le.trans (by nlinarith)
  have hVn : ((Polynomial.X + (1 : (ZMod p)[X])) ^ (m - n)).natDegree ≤ m - n :=
    Polynomial.natDegree_pow_le.trans (by nlinarith)
  have h1 :
      (Polynomial.C (Q.coeff n) * (Polynomial.C (8 : ZMod p)⁻¹ - Polynomial.X) ^ n).natDegree ≤ n :=
    Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, zero_add]; exact hUn)
  exact (Polynomial.natDegree_mul_le.trans (add_le_add h1 hVn)).trans (by omega)

private theorem mobiusHomog_deriv {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (Q : (ZMod p)[X])
    (hm : 1 ≤ m) :
    (Polynomial.X + 1) * Polynomial.derivative (mobiusHomog p m Q) =
      Polynomial.C (m : ZMod p) * mobiusHomog p m Q -
        Polynomial.C (9 * (8 : ZMod p)⁻¹) * mobiusHomog p (m - 1) (Polynomial.derivative Q) := by
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]
    exact pow_ne_zero 3 (zmod_ne_zero_of_prime_ne Nat.prime_two hp2)
  let U : (ZMod p)[X] := Polynomial.C (8 : ZMod p)⁻¹ - Polynomial.X
  let V : (ZMod p)[X] := Polynomial.X + 1
  have hdU : Polynomial.derivative U = -1 := by
    dsimp [U]; rw [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X,
      zero_sub]
  have hdV : Polynomial.derivative V = 1 := by
    dsimp [V]; rw [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_one,
      add_zero]
  have hUV : U + V = Polynomial.C (9 * (8 : ZMod p)⁻¹) := by
    dsimp [U, V]
    have h8i : (8 : ZMod p)⁻¹ + 1 = 9 * (8 : ZMod p)⁻¹ := by field_simp [h8]; norm_num
    rw [← h8i, map_add, map_one]; ring
  have hterm : ∀ n : ℕ, n ≤ m →
      V * Polynomial.derivative (U ^ n * V ^ (m - n)) =
        Polynomial.C (m : ZMod p) * (U ^ n * V ^ (m - n)) -
          (if n = 0 then 0
            else Polynomial.C ((n : ZMod p) * (9 * (8 : ZMod p)⁻¹)) *
              U ^ (n - 1) * V ^ (m - 1 - (n - 1))) := by
    intro n hnm
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [pow_zero, one_mul, Nat.sub_zero, ↓reduceIte, sub_zero]
      rw [Polynomial.derivative_pow, hdV, mul_one]
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    · rw [ite_eq_right hn0, Polynomial.derivative_mul, Polynomial.derivative_pow, hdU,
        show m - 1 - (n - 1) = m - n by omega]
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.derivative_one, mul_zero, add_zero]
        have hV_eq : V = Polynomial.C (9 * (8 : ZMod p)⁻¹) - U := by
          linear_combination hUV
        conv_lhs => rw [hV_eq]
        obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; push_cast
        simp only [map_add, map_one, map_mul]; ring
      · rw [Polynomial.derivative_pow, hdV, mul_one]
        obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
        have hmn_pos : 1 ≤ m - (j + 1) := by omega
        have hVpow : V * V ^ (m - (j + 1) - 1) = V ^ (m - (j + 1)) := by
          rw [← pow_succ', Nat.sub_add_cancel hmn_pos]
        have hUV_sub : V = Polynomial.C (9 * (8 : ZMod p)⁻¹) - U := by linear_combination hUV
        have hcast_sub : (((m - (j + 1) : ℕ) : ZMod p)) =
            (m : ZMod p) - ((j + 1 : ℕ) : ZMod p) := Nat.cast_sub hlt.le
        simp only [Nat.add_sub_cancel]
        calc V * (Polynomial.C ((j + 1 : ℕ) : ZMod p) * U ^ j * -1 * V ^ (m - (j + 1)) +
              U ^ (j + 1) * (Polynomial.C (((m - (j + 1) : ℕ) : ZMod p)) *
                V ^ (m - (j + 1) - 1)))
            = Polynomial.C (((m - (j + 1) : ℕ) : ZMod p)) * U ^ (j + 1) *
                (V * V ^ (m - (j + 1) - 1)) -
              Polynomial.C ((j + 1 : ℕ) : ZMod p) * U ^ j * V * V ^ (m - (j + 1)) := by ring
          _ = Polynomial.C ((m : ZMod p) - ((j + 1 : ℕ) : ZMod p)) * U ^ (j + 1) *
                V ^ (m - (j + 1)) -
              Polynomial.C ((j + 1 : ℕ) : ZMod p) * U ^ j *
                (Polynomial.C (9 * (8 : ZMod p)⁻¹) - U) * V ^ (m - (j + 1)) := by
              rw [hVpow, hcast_sub, ← hUV_sub]
          _ = Polynomial.C (m : ZMod p) * (U ^ (j + 1) * V ^ (m - (j + 1))) -
              Polynomial.C (((j + 1 : ℕ) : ZMod p) * (9 * (8 : ZMod p)⁻¹)) * U ^ j *
                V ^ (m - (j + 1)) := by
              simp only [map_sub, map_mul]; ring
  change V * Polynomial.derivative (∑ n ∈ Finset.range (m + 1),
      Polynomial.C (Q.coeff n) * U ^ n * V ^ (m - n)) = _
  rw [map_sum, Finset.mul_sum]
  have hsum_split :
      ∑ n ∈ Finset.range (m + 1),
        V * Polynomial.derivative (Polynomial.C (Q.coeff n) * U ^ n * V ^ (m - n)) =
      Polynomial.C (m : ZMod p) * mobiusHomog p m Q -
        ∑ n ∈ Finset.range (m + 1),
          Polynomial.C (Q.coeff n) *
            (if n = 0 then 0
              else Polynomial.C ((n : ZMod p) * (9 * (8 : ZMod p)⁻¹)) *
                U ^ (n - 1) * V ^ (m - 1 - (n - 1))) := by
    rw [mobiusHomog, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [mul_assoc (Polynomial.C (Q.coeff n)), Polynomial.derivative_C_mul,
      ← mul_assoc V, mul_comm V, mul_assoc (Polynomial.C (Q.coeff n)), hterm n hnm]
    ring
  rw [hsum_split]
  congr 1
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte, mul_zero, add_zero]
  rw [mobiusHomog, Finset.mul_sum, Nat.sub_add_cancel hm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, Polynomial.coeff_derivative]
  push_cast
  simp only [map_mul, map_add, map_one]
  dsimp [U, V]; ring

private theorem mobiusHomog_mul_UV {p m a b : ℕ} (Q : (ZMod p)[X]) (hdeg : Q.natDegree ≤ m) :
    (Polynomial.C (8 : ZMod p)⁻¹ - Polynomial.X) ^ a * (Polynomial.X + 1) ^ b *
      mobiusHomog p m Q =
      mobiusHomog p (m + a + b) (Polynomial.X ^ a * Q) := by
  let U : (ZMod p)[X] := Polynomial.C (8 : ZMod p)⁻¹ - Polynomial.X
  let V : (ZMod p)[X] := Polynomial.X + 1
  change U ^ a * V ^ b * (∑ n ∈ Finset.range (m + 1),
      Polynomial.C (Q.coeff n) * U ^ n * V ^ (m - n)) =
    ∑ k ∈ Finset.range (m + a + b + 1),
      Polynomial.C ((Polynomial.X ^ a * Q).coeff k) * U ^ k * V ^ (m + a + b - k)
  rw [Finset.mul_sum]
  have hshift :
      ∑ k ∈ Finset.range (m + a + b + 1),
        Polynomial.C ((Polynomial.X ^ a * Q).coeff k) * U ^ k * V ^ (m + a + b - k) =
      ∑ k ∈ Finset.range (a + (m + b + 1)),
        Polynomial.C ((Polynomial.X ^ a * Q).coeff k) * U ^ k * V ^ (m + a + b - k) := by
    rw [show m + a + b + 1 = a + (m + b + 1) by omega]
  have hbot : ∑ k ∈ Finset.range a,
      Polynomial.C ((Polynomial.X ^ a * Q).coeff k) * U ^ k * V ^ (m + a + b - k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Polynomial.coeff_X_pow_mul']
    simp [not_le.mpr (Finset.mem_range.mp hk)]
  conv_rhs => rw [hshift, Finset.sum_range_add, hbot, zero_add]
  refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans
    (Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnot ↦ ?_)
  · have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [add_comm a n, Polynomial.coeff_X_pow_mul,
      show m + a + b - (n + a) = (m - n) + b by omega,
      pow_add U n a, pow_add V (m - n) b]
    ring
  · have hmn : m < n := not_lt.mp (Finset.mem_range.not.mp hnot)
    rw [add_comm a n, Polynomial.coeff_X_pow_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hmn), map_zero,
      zero_mul, zero_mul]

/-- Polynomial form of the Apéry symmetry (Lemma 7, `apery.tex:370–376`):
for every prime `p ≥ 5` (`p ≠ 2, 3`), `HPoly p = C ((HPoly p).eval (-1)) * aperyMobiusPoly p`. -/
theorem HPoly_eq_eval_neg_one_mul_aperyMobiusPoly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) :
    HPoly p = Polynomial.C ((HPoly p).eval (-1)) * aperyMobiusPoly p := by
  have hp5 : 5 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    by_contra hlt; interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · exact absurd (Fact.out : Nat.Prime 4) (by decide)
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]
    exact pow_ne_zero 3 (zmod_ne_zero_of_prime_ne Nat.prime_two hp2)
  let U : (ZMod p)[X] := Polynomial.C (8 : ZMod p)⁻¹ - Polynomial.X
  let V : (ZMod p)[X] := Polynomial.X + 1
  let G : (ZMod p)[X] := aperyMobiusPoly p
  let M1 : (ZMod p)[X] := mobiusHomog p (p - 2) (Polynomial.derivative (HPoly p))
  let M2 : (ZMod p)[X] :=
    mobiusHomog p (p - 3) (Polynomial.derivative (Polynomial.derivative (HPoly p)))
  have hm1_cast : (((p - 1 : ℕ) : ZMod p)) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, zero_sub, Nat.cast_one]
  have hm2_cast : (((p - 2 : ℕ) : ZMod p)) = -2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ p), ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
  have hdG : V * Polynomial.derivative G =
      -G - Polynomial.C (9 * (8 : ZMod p)⁻¹) * M1 := by
    have h := mobiusHomog_deriv hp2 (HPoly p) (by omega : 1 ≤ p - 1)
    rw [hm1_cast, show p - 1 - 1 = p - 2 by omega] at h
    change V * Polynomial.derivative G = Polynomial.C (-1 : ZMod p) * G - _ at h
    rw [map_neg, map_one, neg_one_mul] at h
    exact h
  have hdM1 : V * Polynomial.derivative M1 =
      -2 * M1 - Polynomial.C (9 * (8 : ZMod p)⁻¹) * M2 := by
    have h := mobiusHomog_deriv hp2 (Polynomial.derivative (HPoly p)) (by omega : 1 ≤ p - 2)
    rw [hm2_cast, show p - 2 - 1 = p - 3 by omega] at h
    change V * Polynomial.derivative M1 = Polynomial.C (-2 : ZMod p) * M1 - _ at h
    rw [map_neg, map_ofNat] at h
    linear_combination h
  have h2_ne : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h64_ne : (64 : ZMod p) ≠ 0 := by
    rw [show (64 : ZMod p) = (8 : ZMod p) ^ 2 by norm_num]; exact pow_ne_zero 2 h8
  have hd2G : V ^ 2 * Polynomial.derivative (Polynomial.derivative G) =
      2 * G + Polynomial.C (9 * (2 : ZMod p)⁻¹) * M1 +
        Polynomial.C (81 * (64 : ZMod p)⁻¹) * M2 := by
    have hd_prod := congrArg (fun P : (ZMod p)[X] ↦ V * Polynomial.derivative P) hdG
    have hdV : Polynomial.derivative V = 1 := by
      dsimp [V]; rw [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_one,
        add_zero]
    rw [Polynomial.derivative_mul, hdV, one_mul, Polynomial.derivative_sub,
      Polynomial.derivative_neg, Polynomial.derivative_C_mul] at hd_prod
    have hc_rel1 : (2 : ZMod p) * (9 * (8 : ZMod p)⁻¹) + 2 * (9 * (8 : ZMod p)⁻¹) =
        9 * (2 : ZMod p)⁻¹ := by field_simp [h8, h2_ne]; norm_num
    have hc_rel2 : (9 * (8 : ZMod p)⁻¹) * (9 * (8 : ZMod p)⁻¹) = 81 * (64 : ZMod p)⁻¹ := by
      field_simp [h8, h64_ne]; norm_num
    have step1 : V ^ 2 * Polynomial.derivative (Polynomial.derivative G) =
        -2 * (V * Polynomial.derivative G) -
          Polynomial.C (9 * (8 : ZMod p)⁻¹) * (V * Polynomial.derivative M1) := by
      linear_combination hd_prod
    rw [step1, hdG, hdM1]
    calc -2 * (-G - Polynomial.C (9 * (8 : ZMod p)⁻¹) * M1) -
          Polynomial.C (9 * (8 : ZMod p)⁻¹) * (-2 * M1 - Polynomial.C (9 * (8 : ZMod p)⁻¹) * M2)
        = 2 * G + Polynomial.C (2 * (9 * (8 : ZMod p)⁻¹) + 2 * (9 * (8 : ZMod p)⁻¹)) * M1 +
            Polynomial.C ((9 * (8 : ZMod p)⁻¹) * (9 * (8 : ZMod p)⁻¹)) * M2 := by
          simp only [map_add, map_mul, map_ofNat]; ring
      _ = 2 * G + Polynomial.C (9 * (2 : ZMod p)⁻¹) * M1 +
            Polynomial.C (81 * (64 : ZMod p)⁻¹) * M2 := by rw [hc_rel1, hc_rel2]
  have hdeg0 : (HPoly p).natDegree ≤ p - 1 := (HPoly_natDegree_eq hp2).le
  have hdeg1 : (Polynomial.derivative (HPoly p)).natDegree ≤ p - 2 := by
    have hlt := Polynomial.natDegree_derivative_lt
      (by rw [HPoly_natDegree_eq hp2]; omega : (HPoly p).natDegree ≠ 0)
    rw [HPoly_natDegree_eq hp2] at hlt; omega
  have hdeg2 : (Polynomial.derivative (Polynomial.derivative (HPoly p))).natDegree ≤ p - 3 := by
    by_cases hd0 : (Polynomial.derivative (HPoly p)).natDegree = 0
    · rw [Polynomial.derivative_of_natDegree_zero hd0]; simp
    · have hlt := Polynomial.natDegree_derivative_lt hd0; omega
  have h8U : Polynomial.C (8 : ZMod p) * U = 1 - 8 * Polynomial.X := by
    dsimp [U]
    rw [mul_sub, ← Polynomial.C_mul, mul_inv_cancel₀ h8, map_one, map_ofNat]
  have hcM2 : Polynomial.C (81 * (64 : ZMod p)⁻¹) * (Polynomial.X * (8 * Polynomial.X - 1)) =
      8 * U ^ 3 + 7 * U ^ 2 * V - U * V ^ 2 := by
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero 3 h8))
    have hlhs : Polynomial.C ((8 : ZMod p) ^ 3) *
        (Polynomial.C (81 * (64 : ZMod p)⁻¹) * (Polynomial.X * (8 * Polynomial.X - 1))) =
        8 * 81 * Polynomial.X * (8 * Polynomial.X - 1) := by
      have hc : (8 : ZMod p) ^ 3 * (81 * (64 : ZMod p)⁻¹) = 8 * 81 := by
        field_simp [h8, h64_ne]; norm_num
      calc Polynomial.C ((8 : ZMod p) ^ 3) *
            (Polynomial.C (81 * (64 : ZMod p)⁻¹) * (Polynomial.X * (8 * Polynomial.X - 1)))
          = Polynomial.C ((8 : ZMod p) ^ 3 * (81 * (64 : ZMod p)⁻¹)) *
              (Polynomial.X * (8 * Polynomial.X - 1)) := by rw [← mul_assoc, ← Polynomial.C_mul]
        _ = 8 * 81 * Polynomial.X * (8 * Polynomial.X - 1) := by
              rw [hc, map_mul, map_ofNat, map_ofNat]; ring
    have hrhs : Polynomial.C ((8 : ZMod p) ^ 3) * (8 * U ^ 3 + 7 * U ^ 2 * V - U * V ^ 2) =
        8 * (Polynomial.C (8 : ZMod p) * U) ^ 3 +
          7 * 8 * (Polynomial.C (8 : ZMod p) * U) ^ 2 * V -
          8 ^ 2 * (Polynomial.C (8 : ZMod p) * U) * V ^ 2 := by
      simp only [map_pow, map_ofNat]; ring
    rw [hlhs, hrhs, h8U]; dsimp [V]; ring
  have hcM1 : Polynomial.C (9 * (2 : ZMod p)⁻¹) * (Polynomial.X * (8 * Polynomial.X - 1)) -
      Polynomial.C (9 * (8 : ZMod p)⁻¹) * franelODEP1 =
      24 * U ^ 2 + 14 * U * V - V ^ 2 := by
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 h8))
    have hc1 : (8 : ZMod p) ^ 2 * (9 * (2 : ZMod p)⁻¹) = 288 := by
      field_simp [h2_ne]; norm_num
    have hc2 : (8 : ZMod p) ^ 2 * (9 * (8 : ZMod p)⁻¹) = 72 := by
      field_simp [h8]; norm_num
    have hlhs : Polynomial.C ((8 : ZMod p) ^ 2) *
        (Polynomial.C (9 * (2 : ZMod p)⁻¹) * (Polynomial.X * (8 * Polynomial.X - 1)) -
          Polynomial.C (9 * (8 : ZMod p)⁻¹) * franelODEP1) =
        288 * (Polynomial.X * (8 * Polynomial.X - 1)) - 72 * franelODEP1 := by
      rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, hc1,
        ← mul_assoc (Polynomial.C ((8 : ZMod p) ^ 2)), ← Polynomial.C_mul, hc2,
        map_ofNat, map_ofNat]
    have hrhs : Polynomial.C ((8 : ZMod p) ^ 2) * (24 * U ^ 2 + 14 * U * V - V ^ 2) =
        24 * (Polynomial.C (8 : ZMod p) * U) ^ 2 +
          14 * 8 * (Polynomial.C (8 : ZMod p) * U) * V - 64 * V ^ 2 := by
      simp only [map_pow, map_ofNat]; ring
    rw [hlhs, hrhs, h8U, franelODEP1_def]; dsimp [V]; ring
  have hcM0 : 2 * (Polynomial.X * (8 * Polynomial.X - 1)) - franelODEP1 + V * franelODEP0 =
      8 * U + 2 * V := by
    have h8U' : 8 * U = 1 - 8 * Polynomial.X := by simpa [map_ofNat] using h8U
    rw [h8U', franelODEP1_def, franelODEP0_def]; dsimp [V]; ring
  have hm_lin : ∀ m : ℕ, ∀ A B : (ZMod p)[X],
      mobiusHomog p m A + mobiusHomog p m B = mobiusHomog p m (A + B) := by
    intro m A B
    simp only [mobiusHomog, ← Finset.sum_add_distrib, Polynomial.coeff_add, map_add]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hm_scale : ∀ (m : ℕ) (c : ZMod p) (A : (ZMod p)[X]),
      Polynomial.C c * mobiusHomog p m A = mobiusHomog p m (Polynomial.C c * A) := by
    intro m c A
    simp only [mobiusHomog, Finset.mul_sum, Polynomial.coeff_C_mul, map_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hm_zero : mobiusHomog p p 0 = 0 := by simp [mobiusHomog]
  have hV_ode : V * (franelODEP2 * Polynomial.derivative (Polynomial.derivative G) +
      franelODEP1 * Polynomial.derivative G + franelODEP0 * G) = 0 := by
    have hp2_V : (franelODEP2 : (ZMod p)[X]) = Polynomial.X * (8 * Polynomial.X - 1) * V := by
      rw [franelODEP2_def]; dsimp [V]; ring
    have step1 : V * (franelODEP2 * Polynomial.derivative (Polynomial.derivative G) +
        franelODEP1 * Polynomial.derivative G + franelODEP0 * G) =
        (Polynomial.C (81 * (64 : ZMod p)⁻¹) * (Polynomial.X * (8 * Polynomial.X - 1))) * M2 +
        (Polynomial.C (9 * (2 : ZMod p)⁻¹) * (Polynomial.X * (8 * Polynomial.X - 1)) -
          Polynomial.C (9 * (8 : ZMod p)⁻¹) * franelODEP1) * M1 +
        (2 * (Polynomial.X * (8 * Polynomial.X - 1)) - franelODEP1 + V * franelODEP0) * G := by
      calc V * (franelODEP2 * Polynomial.derivative (Polynomial.derivative G) +
              franelODEP1 * Polynomial.derivative G + franelODEP0 * G)
          = Polynomial.X * (8 * Polynomial.X - 1) *
              (V ^ 2 * Polynomial.derivative (Polynomial.derivative G)) +
            franelODEP1 * (V * Polynomial.derivative G) + V * franelODEP0 * G := by
            rw [hp2_V]; ring
        _ = (Polynomial.C (81 * (64 : ZMod p)⁻¹) * (Polynomial.X * (8 * Polynomial.X - 1))) * M2 +
            (Polynomial.C (9 * (2 : ZMod p)⁻¹) * (Polynomial.X * (8 * Polynomial.X - 1)) -
              Polynomial.C (9 * (8 : ZMod p)⁻¹) * franelODEP1) * M1 +
            (2 * (Polynomial.X * (8 * Polynomial.X - 1)) - franelODEP1 + V * franelODEP0) * G := by
            rw [hd2G, hdG]; ring
    rw [step1, hcM2, hcM1, hcM0]
    let H := HPoly p
    let dH := Polynomial.derivative H
    let d2H := Polynomial.derivative dH
    have u30 : U ^ 3 * mobiusHomog p (p - 3) d2H = mobiusHomog p p (Polynomial.X ^ 3 * d2H) := by
      simpa [show p - 3 + 3 = p by omega] using mobiusHomog_mul_UV (a := 3) (b := 0) d2H hdeg2
    have u21 : U ^ 2 * V * mobiusHomog p (p - 3) d2H =
        mobiusHomog p p (Polynomial.X ^ 2 * d2H) := by
      simpa [show p - 3 + 2 + 1 = p by omega] using mobiusHomog_mul_UV (a := 2) (b := 1) d2H hdeg2
    have u12 : U * V ^ 2 * mobiusHomog p (p - 3) d2H = mobiusHomog p p (Polynomial.X * d2H) := by
      simpa [show p - 3 + 1 + 2 = p by omega] using mobiusHomog_mul_UV (a := 1) (b := 2) d2H hdeg2
    have v20 : U ^ 2 * mobiusHomog p (p - 2) dH = mobiusHomog p p (Polynomial.X ^ 2 * dH) := by
      simpa [show p - 2 + 2 = p by omega] using mobiusHomog_mul_UV (a := 2) (b := 0) dH hdeg1
    have v11 : U * V * mobiusHomog p (p - 2) dH = mobiusHomog p p (Polynomial.X * dH) := by
      simpa [show p - 2 + 1 + 1 = p by omega] using mobiusHomog_mul_UV (a := 1) (b := 1) dH hdeg1
    have v02 : V ^ 2 * mobiusHomog p (p - 2) dH = mobiusHomog p p dH := by
      simpa [show p - 2 + 0 + 2 = p by omega] using mobiusHomog_mul_UV (a := 0) (b := 2) dH hdeg1
    have w10 : U * mobiusHomog p (p - 1) H = mobiusHomog p p (Polynomial.X * H) := by
      simpa [show p - 1 + 1 = p by omega] using mobiusHomog_mul_UV (a := 1) (b := 0) H hdeg0
    have w01 : V * mobiusHomog p (p - 1) H = mobiusHomog p p H := by
      simpa [show p - 1 + 0 + 1 = p by omega] using mobiusHomog_mul_UV (a := 0) (b := 1) H hdeg0
    change (8 * U ^ 3 + 7 * U ^ 2 * V - U * V ^ 2) * mobiusHomog p (p - 3) d2H +
        (24 * U ^ 2 + 14 * U * V - V ^ 2) * mobiusHomog p (p - 2) dH +
        (8 * U + 2 * V) * mobiusHomog p (p - 1) H = 0
    have hexp :
        (8 * U ^ 3 + 7 * U ^ 2 * V - U * V ^ 2) * mobiusHomog p (p - 3) d2H +
          (24 * U ^ 2 + 14 * U * V - V ^ 2) * mobiusHomog p (p - 2) dH +
          (8 * U + 2 * V) * mobiusHomog p (p - 1) H =
        Polynomial.C 8 * (U ^ 3 * mobiusHomog p (p - 3) d2H) +
          Polynomial.C 7 * (U ^ 2 * V * mobiusHomog p (p - 3) d2H) +
          Polynomial.C (-1) * (U * V ^ 2 * mobiusHomog p (p - 3) d2H) +
          Polynomial.C 24 * (U ^ 2 * mobiusHomog p (p - 2) dH) +
          Polynomial.C 14 * (U * V * mobiusHomog p (p - 2) dH) +
          Polynomial.C (-1) * (V ^ 2 * mobiusHomog p (p - 2) dH) +
          Polynomial.C 8 * (U * mobiusHomog p (p - 1) H) +
          Polynomial.C 2 * (V * mobiusHomog p (p - 1) H) := by
      simp only [map_neg, map_one, map_ofNat]; ring
    rw [hexp, u30, u21, u12, v20, v11, v02, w10, w01]
    simp only [hm_scale, hm_lin]
    have hsum_ode :
        Polynomial.C 8 * (Polynomial.X ^ 3 * d2H) + Polynomial.C 7 * (Polynomial.X ^ 2 * d2H) +
          Polynomial.C (-1) * (Polynomial.X * d2H) + Polynomial.C 24 * (Polynomial.X ^ 2 * dH) +
          Polynomial.C 14 * (Polynomial.X * dH) + Polynomial.C (-1) * dH +
          Polynomial.C 8 * (Polynomial.X * H) + Polynomial.C 2 * H =
        franelODEP2 * d2H + franelODEP1 * dH + franelODEP0 * H := by
      rw [franelODEP2_def, franelODEP1_def, franelODEP0_def]
      simp only [map_neg, map_one, map_ofNat]; ring
    rw [hsum_ode, show franelODEP2 * d2H + franelODEP1 * dH + franelODEP0 * H = 0 from HPoly_ode p,
      hm_zero]
  have hV_ne : V ≠ 0 := Polynomial.X_add_C_ne_zero 1
  have hG_ode : franelODEP2 * Polynomial.derivative (Polynomial.derivative G) +
      franelODEP1 * Polynomial.derivative G + franelODEP0 * G = 0 :=
    (mul_eq_zero.mp hV_ode).resolve_left hV_ne
  have hG_deg : G.natDegree < p :=
    lt_of_le_of_lt (mobiusHomog_natDegree_le (HPoly p)) (by omega)
  have hG_eq := eq_C_mul_HPoly_of_ode hG_deg hG_ode
  have hG_neg1 : G.eval (-1) = 1 := by
    rw [show G = aperyMobiusPoly p from rfl, aperyMobiusPoly_def, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single (p - 1)]
    · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        sub_neg_eq_add, coeff_HPoly, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : p - 1 < p) h,
        franelCoeff_p_sub_one_zmod hp2, one_mul]
      have h9 : (8 : ZMod p)⁻¹ + 1 ≠ 0 := by
        have h3 : (3 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_three hp3
        have h9' : (9 : ZMod p) ≠ 0 := by
          rw [show (9 : ZMod p) = (3 : ZMod p) ^ 2 by norm_num]; exact pow_ne_zero 2 h3
        intro hz
        have := congrArg (fun x : ZMod p ↦ 8 * x) hz
        rw [mul_add, mul_inv_cancel₀ h8, mul_one, mul_zero] at this
        exact h9' (by linear_combination this)
      exact ZMod.pow_card_sub_one_eq_one h9
    · intro n hn hne
      have hlt : n < p - 1 := by have := Finset.mem_range.mp hn; omega
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, neg_add_cancel, zero_pow (by omega : p - 1 - n ≠ 0), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hev_rel := congrArg (Polynomial.eval (-1)) hG_eq
  rw [hG_neg1, Polynomial.eval_mul, Polynomial.eval_C] at hev_rel
  have hev_sq : (HPoly p).eval (-1) * (HPoly p).eval (-1) = 1 := by
    rcases prime_mod_6_cases hp2 hp3 with h6 | h6
    · rw [HPoly_eval_neg_one_of_mod_six_eq_one h6, mul_one]
    · rw [HPoly_eval_neg_one_of_mod_six_eq_five h6]; norm_num
  have hc0 : G.coeff 0 = (HPoly p).eval (-1) := by
    calc G.coeff 0 = G.coeff 0 * ((HPoly p).eval (-1) * (HPoly p).eval (-1)) := by
          rw [hev_sq, mul_one]
      _ = (G.coeff 0 * (HPoly p).eval (-1)) * (HPoly p).eval (-1) := by ring
      _ = 1 * (HPoly p).eval (-1) := by rw [← hev_rel]
      _ = (HPoly p).eval (-1) := one_mul _
  rw [hc0] at hG_eq
  calc HPoly p = Polynomial.C ((HPoly p).eval (-1) * (HPoly p).eval (-1)) * HPoly p := by
        rw [hev_sq, map_one, one_mul]
    _ = Polynomial.C ((HPoly p).eval (-1)) * (Polynomial.C ((HPoly p).eval (-1)) * HPoly p) := by
        rw [map_mul, mul_assoc]
    _ = Polynomial.C ((HPoly p).eval (-1)) * G := by rw [← hG_eq]

end HypergeometricAndSymmetries

end Papers.arxiv_2510_23298
