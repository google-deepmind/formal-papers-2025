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

public import Papers.arxiv_2510_23298.Recurrences
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Franel Differential Equation and Non-Power Theorem for `H_p`

This module formalizes under standard Lean axioms the second-order linear differential equation for
the Franel generating series `h` and its modulo-`p` truncation `H_p`, together with the non-power
theorem for `H_p` when `p ≥ 5` and the `p = 3` counterexample (`arXiv:2510.23298`).

## Main declarations

* **Franel differential equation (`franelODEP2`, `franelODEP1`, `franelODEP0`)**:
  - `franelSeriesZ_ode`, `eq_franelSeriesZ_of_ode`, `franelSeries_ode`, `HPoly_ode`,
    `eq_C_mul_HPoly_of_ode`: the Picard–Fuchs differential equation
    `x(x + 1)(8x - 1) h'' + (24x^2 + 14x - 1) h' + (8x + 2) h = 0` over `ℤ⟦X⟧`, `(ZMod p)⟦X⟧`,
    and `(ZMod p)[X]`, together with uniqueness of solutions.
* **Non-power theorem for `H_p` (`p ≥ 5`) & `p = 3` disproof**:
  - `exists_HPoly_eq_pow_at_three`, `not_forall_odd_prime_HPoly_not_pow`: disproof of the unguarded
    non-power claim at the odd prime `p = 3`, where `H_3(x) = (x + 1)^2`.
  - `exists_irreducible_dvd_HPoly_not_dvd_odeP2`, `HPoly_not_eq_pow`, `HPoly_ratFunc_not_eq_pow`:
    sharp `p ≠ 3` proof that `H_p` has an irreducible factor outside `{0, -1, 1/8}` and is not an
    `n`-th power in `(ZMod p)[X]` or `RatFunc (ZMod p)` for any `n ≥ 2`.

## Source correspondence

`apery.tex`:
* Section 2, Equation (1) (L339–341): `franelSeriesZ_ode`, `franelSeries_ode`, `HPoly_ode`.
* Section 2, non-power lemma (L334–349): `HPoly_not_eq_pow`, `HPoly_ratFunc_not_eq_pow`,
  `exists_HPoly_eq_pow_at_three`, `not_forall_odd_prime_HPoly_not_pow`.

## Formalization notes

* Section 2 (L318, L334–336): the section fixes an odd prime `p`, but at `p = 3` one has
  `H_3(x) = x^2 + 2x + 1 = (x + 1)^2`, which is a square (`n = 2`) in `𝔽_3[x]`
  (`exists_HPoly_eq_pow_at_three`, `not_forall_odd_prime_HPoly_not_pow`). Excluding `p = 3`
  restores the statement (`HPoly_not_eq_pow`, `HPoly_ratFunc_not_eq_pow`).
-/

public section

namespace Papers.arxiv_2510_23298

open Polynomial PowerSeries

section FranelODE

/-- Leading polynomial `x(x + 1)(8x - 1) = 8x^3 + 7x^2 - x` of the Franel differential equation. -/
noncomputable def franelODEP2 {R : Type*} [Ring R] : R[X] :=
  Polynomial.X * (Polynomial.X + 1) * (8 * Polynomial.X - 1)

/-- Definitional unfolding of `franelODEP2`. -/
theorem franelODEP2_def {R : Type*} [Ring R] :
    (franelODEP2 : R[X]) = Polynomial.X * (Polynomial.X + 1) * (8 * Polynomial.X - 1) := by rfl

/-- First-derivative polynomial `24x^2 + 14x - 1` of the Franel differential equation. -/
noncomputable def franelODEP1 {R : Type*} [Ring R] : R[X] :=
  24 * Polynomial.X ^ 2 + 14 * Polynomial.X - 1

/-- Definitional unfolding of `franelODEP1`. -/
theorem franelODEP1_def {R : Type*} [Ring R] :
    (franelODEP1 : R[X]) = 24 * Polynomial.X ^ 2 + 14 * Polynomial.X - 1 := by rfl

/-- Zeroth-order polynomial `8x + 2` of the Franel differential equation. -/
noncomputable def franelODEP0 {R : Type*} [Ring R] : R[X] :=
  8 * Polynomial.X + 2

/-- Definitional unfolding of `franelODEP0`. -/
theorem franelODEP0_def {R : Type*} [Ring R] :
    (franelODEP0 : R[X]) = 8 * Polynomial.X + 2 := by rfl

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

private theorem coeff_franelODE_ps {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n
        (((franelODEP2 : R[X]) : R⟦X⟧) * d⁄dX (d⁄dX f) +
          ((franelODEP1 : R[X]) : R⟦X⟧) * d⁄dX f +
          ((franelODEP0 : R[X]) : R⟦X⟧) * f) =
      if n = 0 then -PowerSeries.coeff 1 f + 2 * PowerSeries.coeff 0 f
      else -((n + 1 : R) ^ 2) * PowerSeries.coeff (n + 1) f +
        (7 * (n : R) ^ 2 + 7 * (n : R) + 2) * PowerSeries.coeff n f +
        8 * (n : R) ^ 2 * PowerSeries.coeff (n - 1) f := by
  have hp2 : ((franelODEP2 : R[X]) : R⟦X⟧) =
      8 * PowerSeries.X ^ 3 + 7 * PowerSeries.X ^ 2 - PowerSeries.X := by
    change Polynomial.coeToPowerSeries.ringHom franelODEP2 = _
    simp only [franelODEP2_def, map_mul, map_add, map_sub, map_one, map_ofNat]
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]; ring
  have hp1 : ((franelODEP1 : R[X]) : R⟦X⟧) =
      24 * PowerSeries.X ^ 2 + 14 * PowerSeries.X - 1 := by
    change Polynomial.coeToPowerSeries.ringHom franelODEP1 = _
    simp only [franelODEP1_def, map_mul, map_add, map_sub, map_one, map_ofNat, map_pow]
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have hp0 : ((franelODEP0 : R[X]) : R⟦X⟧) = 8 * PowerSeries.X + 2 := by
    change Polynomial.coeToPowerSeries.ringHom franelODEP0 = _
    simp only [franelODEP0_def, map_mul, map_add, map_ofNat]
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [hp2, hp1, hp0]
  have expand_lhs :
      (8 * PowerSeries.X ^ 3 + 7 * PowerSeries.X ^ 2 - PowerSeries.X) * d⁄dX (d⁄dX f) +
        (24 * PowerSeries.X ^ 2 + 14 * PowerSeries.X - 1) * d⁄dX f +
        (8 * PowerSeries.X + 2) * f =
      8 * (PowerSeries.X ^ 3 * d⁄dX (d⁄dX f)) + 7 * (PowerSeries.X ^ 2 * d⁄dX (d⁄dX f)) -
        PowerSeries.X ^ 1 * d⁄dX (d⁄dX f) + 24 * (PowerSeries.X ^ 2 * d⁄dX f) +
        14 * (PowerSeries.X ^ 1 * d⁄dX f) - d⁄dX f + 8 * (PowerSeries.X ^ 1 * f) + 2 * f := by ring
  rw [expand_lhs]
  simp only [map_add, map_sub, PowerSeries.coeff_ofNat_mul, coeff_X_pow_mul_ps]
  rcases n with _ | _ | _ | m
  · simp [PowerSeries.coeff_derivative]
  · simp only [↓reduceIte, Nat.reduceLeDiff, Nat.sub_self, PowerSeries.coeff_derivative]
    push_cast; ring
  · simp only [↓reduceIte, Nat.reduceLeDiff, Nat.sub_self, show 2 - 1 = 1 by rfl,
      PowerSeries.coeff_derivative]
    push_cast; ring
  · have h3 : 3 ≤ m + 3 := by omega
    have h2 : 2 ≤ m + 3 := by omega
    have h1 : 1 ≤ m + 3 := by omega
    have hne : m + 3 ≠ 0 := by omega
    simp only [h3, h2, h1, hne, ↓reduceIte, show m + 3 - 3 = m by omega,
      show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega,
      PowerSeries.coeff_derivative]
    push_cast; ring

/-- The Franel generating series `franelSeriesZ` over `ℤ` satisfies the second-order Picard–Fuchs
differential equation `x(x + 1)(8x - 1) h'' + (24x^2 + 14x - 1) h' + (8x + 2) h = 0`. -/
theorem franelSeriesZ_ode :
    ((franelODEP2 : ℤ[X]) : ℤ⟦X⟧) * d⁄dX (d⁄dX franelSeriesZ) +
      ((franelODEP1 : ℤ[X]) : ℤ⟦X⟧) * d⁄dX franelSeriesZ +
      ((franelODEP0 : ℤ[X]) : ℤ⟦X⟧) * franelSeriesZ = 0 := by
  ext n
  rw [coeff_franelODE_ps, map_zero]
  split_ifs with hn
  · subst hn; simp [franelCoeff_zero, franelCoeff_one]
  · simp only [coeff_franelSeriesZ]
    linear_combination -(franelCoeff_recurrence n (Nat.pos_of_ne_zero hn))

/-- Any integer formal power series `u : ℤ⟦X⟧` with constant coefficient `1` satisfying the Franel
differential equation equals `franelSeriesZ`. -/
theorem eq_franelSeriesZ_of_ode {u : ℤ⟦X⟧} (hu0 : PowerSeries.constantCoeff u = 1)
    (hode : ((franelODEP2 : ℤ[X]) : ℤ⟦X⟧) * d⁄dX (d⁄dX u) +
      ((franelODEP1 : ℤ[X]) : ℤ⟦X⟧) * d⁄dX u +
      ((franelODEP0 : ℤ[X]) : ℤ⟦X⟧) * u = 0) :
    u = franelSeriesZ := by
  have hc : ∀ n : ℕ, PowerSeries.coeff n u = franelCoeff n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | m
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, hu0, franelCoeff_zero]
      · rcases m with _ | k
        · have h0 := congrArg (PowerSeries.coeff 0) hode
          rw [coeff_franelODE_ps, map_zero] at h0
          simp only [↓reduceIte, PowerSeries.coeff_zero_eq_constantCoeff, hu0] at h0
          rw [franelCoeff_one]
          linarith
        · have hm := congrArg (PowerSeries.coeff (k + 1)) hode
          rw [coeff_franelODE_ps, map_zero, ite_eq_right (Nat.succ_ne_zero k)] at hm
          simp only [Nat.add_sub_cancel] at hm
          rw [ih (k + 1) (by omega), ih k (by omega)] at hm
          have hrec := franelCoeff_recurrence (k + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hrec
          have hmul : ((k + 1 + 1 : ℕ) : ℤ) ^ 2 *
              (PowerSeries.coeff (k + 2) u - franelCoeff (k + 2)) = 0 := by
            push_cast at hm hrec ⊢
            linear_combination -hm - hrec
          have hnz : ((k + 1 + 1 : ℕ) : ℤ) ^ 2 ≠ 0 := by positivity
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hnz)
  ext n
  rw [hc n, coeff_franelSeriesZ]

/-- Reduction modulo `p` of the Franel differential equation in `(ZMod p)⟦X⟧`. -/
theorem franelSeries_ode (p : ℕ) :
    ((franelODEP2 : (ZMod p)[X]) : (ZMod p)⟦X⟧) * d⁄dX (d⁄dX (franelSeries p)) +
      ((franelODEP1 : (ZMod p)[X]) : (ZMod p)⟦X⟧) * d⁄dX (franelSeries p) +
      ((franelODEP0 : (ZMod p)[X]) : (ZMod p)⟦X⟧) * franelSeries p = 0 := by
  ext n
  rw [coeff_franelODE_ps, map_zero]
  have hZ := congrArg (fun x : ℤ ↦ (x : ZMod p))
    (congrArg (PowerSeries.coeff n) franelSeriesZ_ode)
  rw [coeff_franelODE_ps] at hZ
  simp only [map_zero, coeff_franelSeriesZ, coeff_franelSeries] at hZ ⊢
  split_ifs with hn <;> simp only [hn, ↓reduceIte] at hZ <;> push_cast at hZ <;> exact hZ

private theorem derivative_pow_p_zmod {p : ℕ} [Fact p.Prime] (f : (ZMod p)⟦X⟧) :
    d⁄dX (f ^ p) = 0 := by
  rw [PowerSeries.derivative_pow, show (p : (ZMod p)⟦X⟧) = PowerSeries.C (p : ZMod p) from
    (map_natCast PowerSeries.C p).symm, ZMod.natCast_self, map_zero, zero_mul, zero_mul]

/-- The truncated Franel polynomial `HPoly p` satisfies the polynomial Franel differential equation
in `(ZMod p)[X]`. -/
theorem HPoly_ode (p : ℕ) [Fact p.Prime] :
    franelODEP2 * Polynomial.derivative (Polynomial.derivative (HPoly p)) +
      franelODEP1 * Polynomial.derivative (HPoly p) +
      franelODEP0 * HPoly p = 0 := by
  have hp_eq := franelSeries_eq_HPoly_mul_pow p
  have hd1 : d⁄dX (franelSeries p) =
      ((Polynomial.derivative (HPoly p) : (ZMod p)[X]) : (ZMod p)⟦X⟧) * franelSeries p ^ p := by
    conv_lhs => rw [hp_eq]
    rw [Derivation.leibniz, derivative_pow_p_zmod, smul_zero, zero_add, PowerSeries.derivative_coe,
      smul_eq_mul, mul_comm]
  have hd2 : d⁄dX (d⁄dX (franelSeries p)) =
      ((Polynomial.derivative (Polynomial.derivative (HPoly p)) : (ZMod p)[X]) : (ZMod p)⟦X⟧) *
        franelSeries p ^ p := by
    rw [hd1, Derivation.leibniz, derivative_pow_p_zmod, smul_zero, zero_add,
      PowerSeries.derivative_coe, smul_eq_mul, mul_comm]
  have hd0 : ((franelODEP0 : (ZMod p)[X]) : (ZMod p)⟦X⟧) * franelSeries p =
      ((franelODEP0 : (ZMod p)[X]) : (ZMod p)⟦X⟧) * ((HPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧) *
        franelSeries p ^ p := by
    conv_lhs => rw [hp_eq]
    ring
  have hode := franelSeries_ode p
  rw [hd2, hd1, hd0] at hode
  set Q : (ZMod p)[X] :=
    franelODEP2 * Polynomial.derivative (Polynomial.derivative (HPoly p)) +
      franelODEP1 * Polynomial.derivative (HPoly p) + franelODEP0 * HPoly p
  have hfact : ((Q : (ZMod p)[X]) : (ZMod p)⟦X⟧) * franelSeries p ^ p = 0 := by
    dsimp [Q]; push_cast; linear_combination hode
  have hunit : IsUnit (franelSeries p) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_franelSeries]; exact isUnit_one)
  have hQ_ps : ((Q : (ZMod p)[X]) : (ZMod p)⟦X⟧) = 0 :=
    (hunit.pow p).mul_left_eq_zero.mp hfact
  exact Polynomial.coe_inj.mp (by simpa using hQ_ps)

/-- Uniqueness of degree-`< p` polynomial solutions of the Franel differential equation modulo a
prime `p`: any `P : (ZMod p)[X]` with `P.natDegree < p` solving the ODE equals
`C(P.coeff 0) * H_p`. -/
theorem eq_C_mul_HPoly_of_ode {p : ℕ} [Fact p.Prime] {P : (ZMod p)[X]} (hdeg : P.natDegree < p)
    (hode : franelODEP2 * Polynomial.derivative (Polynomial.derivative P) +
      franelODEP1 * Polynomial.derivative P + franelODEP0 * P = 0) :
    P = Polynomial.C (P.coeff 0) * HPoly p := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hode_ps : (((franelODEP2 : (ZMod p)[X]) : (ZMod p)⟦X⟧) * d⁄dX (d⁄dX (P : (ZMod p)⟦X⟧)) +
      ((franelODEP1 : (ZMod p)[X]) : (ZMod p)⟦X⟧) * d⁄dX (P : (ZMod p)⟦X⟧) +
      ((franelODEP0 : (ZMod p)[X]) : (ZMod p)⟦X⟧) * (P : (ZMod p)⟦X⟧)) = 0 := by
    rw [PowerSeries.derivative_coe, PowerSeries.derivative_coe]
    exact_mod_cast hode
  have hH_ps := franelSeries_ode p
  have hc : ∀ n : ℕ, n < p → P.coeff n = P.coeff 0 * (HPoly p).coeff n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hnp
      rcases n with _ | m
      · rw [HPoly_coeff_zero, mul_one]
      · rcases m with _ | k
        · have hP0 := congrArg (PowerSeries.coeff 0) hode_ps
          have hH0 := congrArg (PowerSeries.coeff 0) hH_ps
          rw [coeff_franelODE_ps, map_zero] at hP0 hH0
          simp only [↓reduceIte, Polynomial.coeff_coe, coeff_franelSeries,
            franelCoeff_zero, franelCoeff_one] at hP0 hH0
          push_cast at hH0
          rw [coeff_HPoly, ite_eq_left_iff.mpr fun h ↦ absurd hnp h, franelCoeff_one]
          push_cast
          linear_combination -hP0 + P.coeff 0 * hH0
        · have hPm := congrArg (PowerSeries.coeff (k + 1)) hode_ps
          have hHm := congrArg (PowerSeries.coeff (k + 1)) hH_ps
          rw [coeff_franelODE_ps, map_zero, ite_eq_right (Nat.succ_ne_zero k)] at hPm hHm
          simp only [Nat.add_sub_cancel, Polynomial.coeff_coe, coeff_franelSeries] at hPm hHm
          have hk1_lt : k + 1 < p := by omega
          have hk_lt : k < p := by omega
          have ih1 := ih (k + 1) (by omega) hk1_lt
          have ih0 := ih k (by omega) hk_lt
          rw [coeff_HPoly, ite_eq_left_iff.mpr fun h ↦ absurd hk1_lt h] at ih1
          rw [coeff_HPoly, ite_eq_left_iff.mpr fun h ↦ absurd hk_lt h] at ih0
          rw [ih1, ih0] at hPm
          rw [coeff_HPoly, ite_eq_left_iff.mpr fun h ↦ absurd hnp h]
          have hmul : (((k + 1 : ℕ) : ZMod p) + 1) ^ 2 *
              (P.coeff (k + 2) - P.coeff 0 * (franelCoeff (k + 2) : ZMod p)) = 0 := by
            linear_combination -hPm + P.coeff 0 * hHm
          have hnz : (((k + 1 : ℕ) : ZMod p) + 1) ≠ 0 := by
            have hd : ¬ p ∣ (k + 2) := Nat.not_dvd_of_pos_of_lt (by omega) hnp
            rw [show (((k + 1 : ℕ) : ZMod p) + 1) = ((k + 2 : ℕ) : ZMod p) by push_cast; ring]
            exact mt (ZMod.natCast_eq_zero_iff (k + 2) p).mp hd
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hnz))
  ext n
  rw [Polynomial.coeff_C_mul]
  by_cases hnp : n < p
  · exact hc n hnp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (not_lt.mp hnp)),
      coeff_HPoly, ite_eq_right_iff.mpr fun h ↦ absurd h hnp, mul_zero]

end FranelODE

section NonPowerHPoly

/-- Counterexample at the odd prime `p = 3`: `HPoly 3 = (X + 1)^2` is a `2`-nd power in
`(ZMod 3)[X]`. -/
theorem exists_HPoly_eq_pow_at_three :
    Nat.Prime 3 ∧ 3 ≠ 2 ∧ ∃ (n : ℕ) (B : (ZMod 3)[X]), 2 ≤ n ∧ HPoly 3 = B ^ n :=
  ⟨Nat.prime_three, by decide, 2, Polynomial.X + 1, le_rfl, HPoly_three_eq⟩

/-- Refutation of the unguarded statement that `HPoly p` is never an `n`-th power (`n ≥ 2`) for any
odd prime `p`. -/
theorem not_forall_odd_prime_HPoly_not_pow :
    ¬ (∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ n : ℕ, 2 ≤ n → ∀ B : (ZMod p)[X], B ^ n ≠ HPoly p) := by
  intro h
  exact h 3 Nat.prime_three (by decide) 2 le_rfl (Polynomial.X + 1) HPoly_three_eq.symm

private theorem zmod_ne_zero_of_prime_ne {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hdvd ↦ hpq ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp hdvd)

private theorem deriv_linear_pow {R : Type*} [CommRing R] (a : R) (r : ℕ) :
    (Polynomial.X - Polynomial.C a) * Polynomial.derivative ((Polynomial.X - Polynomial.C a) ^ r) =
      Polynomial.C (r : R) * (Polynomial.X - Polynomial.C a) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one, mul_add, ← mul_assoc, ih]
    push_cast; simp only [map_add, map_one]; ring

private theorem deriv_two_linear_pow {R : Type*} [CommRing R] (a b : R) (r s : ℕ) :
    (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      Polynomial.derivative ((Polynomial.X - Polynomial.C a) ^ r *
        (Polynomial.X - Polynomial.C b) ^ s) =
      (Polynomial.C (r : R) * (Polynomial.X - Polynomial.C b) +
        Polynomial.C (s : R) * (Polynomial.X - Polynomial.C a)) *
        ((Polynomial.X - Polynomial.C a) ^ r * (Polynomial.X - Polynomial.C b) ^ s) := by
  have ha := deriv_linear_pow a r
  have hb := deriv_linear_pow b s
  rw [Polynomial.derivative_mul]
  linear_combination (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C b) ^ s * ha +
    (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C a) ^ r * hb

private theorem HPoly_ne_two_linear_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (r s : ℕ) (hrs : r + s = p - 1) :
    HPoly p ≠ (Polynomial.X - Polynomial.C (8 : ZMod p)⁻¹) ^ r * (Polynomial.X + 1) ^ s := by
  intro hEq
  have hp5 : 5 ≤ p := by
    have hp_ge := (Fact.out : p.Prime).two_le
    by_contra hlt; interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · exact absurd (Fact.out : Nat.Prime 4) (by decide)
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]
    exact pow_ne_zero 3 (zmod_ne_zero_of_prime_ne Nat.prime_two hp2)
  have h1 : Polynomial.X + (1 : (ZMod p)[X]) = Polynomial.X - Polynomial.C (-1 : ZMod p) := by
    rw [map_neg, map_one, sub_neg_eq_add]
  have hd := deriv_two_linear_pow (8 : ZMod p)⁻¹ (-1 : ZMod p) r s
  rw [← h1, ← hEq] at hd
  have hd8 := congrArg (fun Q : (ZMod p)[X] ↦ Polynomial.C (8 : ZMod p) * Q) hd
  have h8lin : Polynomial.C (8 : ZMod p) * (Polynomial.X - Polynomial.C (8 : ZMod p)⁻¹) =
      8 * Polynomial.X - 1 := by
    rw [mul_sub, ← Polynomial.C_mul, mul_inv_cancel₀ h8, map_one, map_ofNat]
  have hrs_zmod : (s : ZMod p) = -1 - (r : ZMod p) := by
    have hc := congrArg (fun n : ℕ ↦ (n : ZMod p)) hrs
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, zero_sub,
      Nat.cast_one] at hc
    linear_combination hc
  have hrel : (8 * Polynomial.X ^ 2 + 7 * Polynomial.X - 1) * Polynomial.derivative (HPoly p) =
      (Polynomial.C (9 * (r : ZMod p) + 1) - 8 * Polynomial.X) * HPoly p := by
    have hlhs : Polynomial.C (8 : ZMod p) *
        ((Polynomial.X - Polynomial.C (8 : ZMod p)⁻¹) * (Polynomial.X + 1) *
          Polynomial.derivative (HPoly p)) =
        (8 * Polynomial.X ^ 2 + 7 * Polynomial.X - 1) * Polynomial.derivative (HPoly p) := by
      calc Polynomial.C (8 : ZMod p) *
            ((Polynomial.X - Polynomial.C (8 : ZMod p)⁻¹) * (Polynomial.X + 1) *
              Polynomial.derivative (HPoly p))
          = (Polynomial.C (8 : ZMod p) * (Polynomial.X - Polynomial.C (8 : ZMod p)⁻¹)) *
              (Polynomial.X + 1) * Polynomial.derivative (HPoly p) := by ring
        _ = (8 * Polynomial.X - 1) * (Polynomial.X + 1) * Polynomial.derivative (HPoly p) := by
              rw [h8lin]
        _ = (8 * Polynomial.X ^ 2 + 7 * Polynomial.X - 1) * Polynomial.derivative (HPoly p) := by
              ring
    have hrhs : Polynomial.C (8 : ZMod p) *
        ((Polynomial.C (r : ZMod p) * (Polynomial.X + 1) +
          Polynomial.C (s : ZMod p) * (Polynomial.X - Polynomial.C (8 : ZMod p)⁻¹)) * HPoly p) =
        (Polynomial.C (9 * (r : ZMod p) + 1) - 8 * Polynomial.X) * HPoly p := by
      calc Polynomial.C (8 : ZMod p) *
            ((Polynomial.C (r : ZMod p) * (Polynomial.X + 1) +
              Polynomial.C (s : ZMod p) * (Polynomial.X - Polynomial.C (8 : ZMod p)⁻¹)) * HPoly p)
          = (Polynomial.C (8 : ZMod p) * Polynomial.C (r : ZMod p) * (Polynomial.X + 1) +
              Polynomial.C (s : ZMod p) *
                (Polynomial.C (8 : ZMod p) * (Polynomial.X - Polynomial.C (8 : ZMod p)⁻¹))) *
              HPoly p := by ring
        _ = (Polynomial.C (8 : ZMod p) * Polynomial.C (r : ZMod p) * (Polynomial.X + 1) +
              Polynomial.C (s : ZMod p) * (8 * Polynomial.X - 1)) * HPoly p := by rw [h8lin]
        _ = (Polynomial.C (9 * (r : ZMod p) + 1) - 8 * Polynomial.X) * HPoly p := by
              rw [hrs_zmod]; simp only [map_sub, map_add, map_mul, map_neg, map_one, map_ofNat]
              ring
    rw [← hlhs, ← hrhs, hd8]
  have : NeZero p := ⟨by omega⟩
  have hp1_lt : 1 < p := by omega
  have hc0 := congrArg (fun Q : (ZMod p)[X] ↦ Q.coeff 0) hrel
  have hc1 := congrArg (fun Q : (ZMod p)[X] ↦ Q.coeff 1) hrel
  have hd_c0 : (Polynomial.derivative (HPoly p)).coeff 0 = 2 := by
    rw [Polynomial.coeff_derivative, HPoly_coeff_one hp1_lt]; norm_num
  have hd_c1 : (Polynomial.derivative (HPoly p)).coeff 1 = 20 := by
    rw [Polynomial.coeff_derivative, HPoly_coeff_two (by omega)]; norm_num
  have hmul_c0 : ∀ (A B : (ZMod p)[X]), (A * B).coeff 0 = A.coeff 0 * B.coeff 0 :=
    fun A B ↦ Polynomial.mul_coeff_zero A B
  have hmul_c1 : ∀ (A B : (ZMod p)[X]), (A * B).coeff 1 =
      A.coeff 0 * B.coeff 1 + A.coeff 1 * B.coeff 0 := fun A B ↦ by
    rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
    simp
  rw [hmul_c0, hmul_c0] at hc0
  rw [hmul_c1, hmul_c1] at hc1
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_C,
    ↓reduceIte, hd_c0, hd_c1, HPoly_coeff_zero, HPoly_coeff_one hp1_lt] at hc0 hc1
  norm_num at hc0 hc1
  have h6 : (6 : ZMod p) = 0 := by linear_combination hc1 - 2 * hc0
  have h23 : (2 : ZMod p) * (3 : ZMod p) = 0 := by linear_combination h6
  exact mul_ne_zero (zmod_ne_zero_of_prime_ne Nat.prime_two hp2)
    (zmod_ne_zero_of_prime_ne Nat.prime_three hp3) h23

private theorem monic_eq_two_linear_pow_of_irreducible_dvd {K : Type*} [Field K] {a b : K} :
    ∀ (d : ℕ) {Q : K[X]}, Q.Monic → Q.natDegree = d →
      (∀ q : K[X], Irreducible q → q ∣ Q →
        q ∣ (Polynomial.X - Polynomial.C a) ∨ q ∣ (Polynomial.X - Polynomial.C b)) →
      ∃ r s : ℕ, r + s = d ∧
        Q = (Polynomial.X - Polynomial.C a) ^ r * (Polynomial.X - Polynomial.C b) ^ s
  | 0, Q, hQ, hd0, _ =>
    ⟨0, 0, rfl, by rw [Polynomial.eq_one_of_monic_natDegree_zero hQ hd0]; simp⟩
  | d + 1, Q, hQ, hd, hall => by
    have hnu : ¬ IsUnit Q := Polynomial.not_isUnit_of_natDegree_pos Q (by omega)
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hQ.ne_zero
    have hlin_irr : ∀ c : K, Irreducible (Polynomial.X - Polynomial.C c) :=
      fun c ↦ Polynomial.irreducible_X_sub_C c
    rcases hall q hq_irr hq_dvd with hqa | hqb
    · have hassoc : Associated q (Polynomial.X - Polynomial.C a) :=
        hq_irr.associated_of_dvd (hlin_irr a) hqa
      have hdvd_lin : (Polynomial.X - Polynomial.C a) ∣ Q := hassoc.symm.dvd.trans hq_dvd
      obtain ⟨Q₁, hQ₁⟩ := hdvd_lin
      have hm_lin : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
      have hQ₁_monic : Q₁.Monic := by
        have hm := hQ; rw [hQ₁] at hm; exact hm_lin.of_mul_monic_left hm
      have hQ₁_deg : Q₁.natDegree = d := by
        have hdeg := Polynomial.natDegree_mul hm_lin.ne_zero hQ₁_monic.ne_zero
        rw [← hQ₁, hd, Polynomial.natDegree_X_sub_C] at hdeg; omega
      obtain ⟨r, s, hrs, hQ₁_eq⟩ := monic_eq_two_linear_pow_of_irreducible_dvd d hQ₁_monic hQ₁_deg
        (fun q' hq' hd' ↦ hall q' hq' (hd'.trans ⟨_, by rw [hQ₁, mul_comm]⟩))
      exact ⟨r + 1, s, by omega, by rw [hQ₁, hQ₁_eq, pow_succ']; ring⟩
    · have hassoc : Associated q (Polynomial.X - Polynomial.C b) :=
        hq_irr.associated_of_dvd (hlin_irr b) hqb
      have hdvd_lin : (Polynomial.X - Polynomial.C b) ∣ Q := hassoc.symm.dvd.trans hq_dvd
      obtain ⟨Q₁, hQ₁⟩ := hdvd_lin
      have hm_lin : (Polynomial.X - Polynomial.C b).Monic := Polynomial.monic_X_sub_C b
      have hQ₁_monic : Q₁.Monic := by
        have hm := hQ; rw [hQ₁] at hm; exact hm_lin.of_mul_monic_left hm
      have hQ₁_deg : Q₁.natDegree = d := by
        have hdeg := Polynomial.natDegree_mul hm_lin.ne_zero hQ₁_monic.ne_zero
        rw [← hQ₁, hd, Polynomial.natDegree_X_sub_C] at hdeg; omega
      obtain ⟨r, s, hrs, hQ₁_eq⟩ := monic_eq_two_linear_pow_of_irreducible_dvd d hQ₁_monic hQ₁_deg
        (fun q' hq' hd' ↦ hall q' hq' (hd'.trans ⟨_, by rw [hQ₁, mul_comm]⟩))
      exact ⟨r, s + 1, by omega, by rw [hQ₁, hQ₁_eq, pow_succ']; ring⟩

/-- For every prime `p ≥ 5`, `HPoly p` has an irreducible factor in `(ZMod p)[X]` not dividing
`franelODEP2 = x(x + 1)(8x - 1)`. -/
theorem exists_irreducible_dvd_HPoly_not_dvd_odeP2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) :
    ∃ q : (ZMod p)[X], Irreducible q ∧ q ∣ HPoly p ∧ ¬ q ∣ franelODEP2 := by
  by_contra hnot
  push Not at hnot
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]
    exact pow_ne_zero 3 (zmod_ne_zero_of_prime_ne Nat.prime_two hp2)
  have hall : ∀ q : (ZMod p)[X], Irreducible q → q ∣ HPoly p →
      q ∣ (Polynomial.X - Polynomial.C (8 : ZMod p)⁻¹) ∨
        q ∣ (Polynomial.X - Polynomial.C (-1 : ZMod p)) := by
    intro q hq_irr hq_dvd
    have hp2_fact : (franelODEP2 : (ZMod p)[X]) =
        Polynomial.C (8 : ZMod p) * Polynomial.X * (Polynomial.X + 1) *
          (Polynomial.X - Polynomial.C (8 : ZMod p)⁻¹) := by
      rw [franelODEP2_def]
      have h8lin : 8 * Polynomial.X - (1 : (ZMod p)[X]) =
          Polynomial.C (8 : ZMod p) * (Polynomial.X - Polynomial.C (8 : ZMod p)⁻¹) := by
        rw [mul_sub, ← Polynomial.C_mul, mul_inv_cancel₀ h8, map_one, map_ofNat]
      rw [h8lin]; ring
    have hdvd_p2 := hnot q hq_irr hq_dvd
    rw [hp2_fact] at hdvd_p2
    have hqp : Prime q := hq_irr.prime
    rcases hqp.dvd_or_dvd hdvd_p2 with hd123 | hd4
    · rcases hqp.dvd_or_dvd hd123 with hd12 | hd3
      · rcases hqp.dvd_or_dvd hd12 with hd1 | hdX
        · exact absurd (isUnit_of_dvd_unit hd1 (Polynomial.isUnit_C.mpr h8.isUnit))
            hq_irr.not_isUnit
        · exfalso
          have hassoc : Associated q Polynomial.X :=
            hq_irr.associated_of_dvd Polynomial.irreducible_X hdX
          obtain ⟨R, hR⟩ := hassoc.symm.dvd.trans hq_dvd
          have hev := congrArg (Polynomial.eval 0) hR
          simp [HPoly_eval_zero] at hev
      · right; rwa [map_neg, map_one, sub_neg_eq_add]
    · exact Or.inl hd4
  obtain ⟨r, s, hrs, hEq⟩ := monic_eq_two_linear_pow_of_irreducible_dvd (p - 1)
    (HPoly_monic hp2) (HPoly_natDegree_eq hp2) hall
  rw [map_neg, map_one, sub_neg_eq_add] at hEq
  exact HPoly_ne_two_linear_pow hp2 hp3 r s hrs hEq

private theorem exists_pow_mul_not_dvd {K : Type*} [Field K] {q : K[X]} (hq : Irreducible q) :
    ∀ (d : ℕ) {P : K[X]}, P ≠ 0 → P.natDegree ≤ d →
      ∃ (m : ℕ) (R : K[X]), P = q ^ m * R ∧ ¬ q ∣ R
  | d, P, hP0, hdeg => by
    by_cases hdvd : q ∣ P
    · obtain ⟨P₁, rfl⟩ := hdvd
      have hP₁0 : P₁ ≠ 0 := right_ne_zero_of_mul hP0
      have hq_deg : 0 < q.natDegree := hq.natDegree_pos
      have hm_deg := Polynomial.natDegree_mul hq.ne_zero hP₁0
      cases d with
      | zero => omega
      | succ d' =>
        obtain ⟨m, R, hR, hnd⟩ := exists_pow_mul_not_dvd hq d' hP₁0 (by omega)
        exact ⟨m + 1, R, by rw [hR, pow_succ']; ring, hnd⟩
    · exact ⟨0, P, by simp, hdvd⟩

private theorem second_deriv_pow_mul {R : Type*} [CommRing R] (q S : R[X]) {m : ℕ} (hm : 2 ≤ m) :
    ∃ T : R[X], Polynomial.derivative (Polynomial.derivative (q ^ m * S)) =
      Polynomial.C ((m : R) * ((m : R) - 1)) * q ^ (m - 2) * (Polynomial.derivative q) ^ 2 * S +
        q ^ (m - 1) * T := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hd1 : Polynomial.derivative (q ^ (k + 2) * S) =
      Polynomial.C ((k + 2 : ℕ) : R) * q ^ (k + 1) * Polynomial.derivative q * S +
        q ^ (k + 2) * Polynomial.derivative S := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, show k + 2 - 1 = k + 1 by omega]
  refine ⟨Polynomial.C ((k + 2 : ℕ) : R) *
      (Polynomial.derivative (Polynomial.derivative q) * S +
        2 * Polynomial.derivative q * Polynomial.derivative S) +
      q * Polynomial.derivative (Polynomial.derivative S), ?_⟩
  have hsplit1 : Polynomial.C ((k + 2 : ℕ) : R) * q ^ (k + 1) * Polynomial.derivative q * S =
      Polynomial.C ((k + 2 : ℕ) : R) * (q ^ (k + 1) * (Polynomial.derivative q * S)) := by ring
  rw [hd1, Polynomial.derivative_add, hsplit1, Polynomial.derivative_C_mul,
    Polynomial.derivative_mul, Polynomial.derivative_pow, show k + 1 - 1 = k by omega,
    Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_pow,
    show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  push_cast; simp only [map_mul, map_sub, map_add, map_one, map_ofNat]; ring

/-- For any prime `p ≥ 5` (`p ≠ 2, 3`) and `n ≥ 2`, `HPoly p` is not an `n`-th power in
`(ZMod p)[X]`. -/
theorem HPoly_not_eq_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) {n : ℕ}
    (hn : 2 ≤ n) (B : (ZMod p)[X]) : B ^ n ≠ HPoly p := by
  intro hBn
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hH0 : HPoly p ≠ 0 := (HPoly_monic hp2).ne_zero
  obtain ⟨q, hq_irr, hq_dvd, hq_not_p2⟩ := exists_irreducible_dvd_HPoly_not_dvd_odeP2 hp2 hp3
  have hqp : Prime q := hq_irr.prime
  have hqB : q ∣ B := hqp.dvd_of_dvd_pow (hBn.symm ▸ hq_dvd)
  obtain ⟨m, R, hHR, hq_not_R⟩ :=
    exists_pow_mul_not_dvd hq_irr (p - 1) hH0 (HPoly_natDegree_eq hp2).le
  have hR0 : R ≠ 0 := right_ne_zero_of_mul (hHR ▸ hH0)
  have hm2 : 2 ≤ m := by
    have hq2 : q ^ 2 ∣ HPoly p := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [← hBn, pow_add]
      exact (pow_dvd_pow_of_dvd hqB 2).trans (dvd_mul_left (B ^ 2) (B ^ k))
    rw [hHR] at hq2
    rcases m with _ | _ | m'
    · simp only [pow_zero, one_mul] at hq2
      exact absurd ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2) hq_not_R
    · simp only [Nat.zero_add, pow_one, sq] at hq2
      exact absurd ((mul_dvd_mul_iff_left hq_irr.ne_zero).mp hq2) hq_not_R
    · omega
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hdeg_eq : m * q.natDegree + R.natDegree = p - 1 := by
    have hm := Polynomial.natDegree_mul (pow_ne_zero m hq_irr.ne_zero) hR0
    rw [← hHR, HPoly_natDegree_eq hp2, Polynomial.natDegree_pow'
      (pow_ne_zero m (Polynomial.leadingCoeff_ne_zero.mpr hq_irr.ne_zero))] at hm
    omega
  have hq_deg_pos : 0 < q.natDegree := hq_irr.natDegree_pos
  have hm_le : m ≤ p - 1 := by nlinarith
  have hq_deg_lt : q.natDegree < p := by
    have := Nat.mul_le_mul_right q.natDegree hm2; omega
  have hq_deriv_ne : Polynomial.derivative q ≠ 0 := by
    intro hd0
    have hcd := congrArg (fun P : (ZMod p)[X] ↦ P.coeff (q.natDegree - 1)) hd0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
      Nat.sub_add_cancel hq_deg_pos] at hcd
    have hc_zmod : (q.natDegree : ZMod p) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff q.natDegree p).mp
        (Nat.not_dvd_of_pos_of_lt hq_deg_pos hq_deg_lt)
    have hlc_ne : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_irr.ne_zero
    exact mul_ne_zero hlc_ne hc_zmod (by simpa [Nat.cast_sub hq_deg_pos] using hcd)
  have hq_not_dq : ¬ q ∣ Polynomial.derivative q := fun hdvd ↦ by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hq_deriv_ne
    have hlt := Polynomial.natDegree_derivative_lt hq_deg_pos.ne'
    omega
  obtain ⟨T₂, hT₂⟩ := second_deriv_pow_mul q R hm2
  have hd1 : Polynomial.derivative (HPoly p) =
      q ^ (m - 1) * (Polynomial.C (m : ZMod p) * Polynomial.derivative q * R +
        q * Polynomial.derivative R) := by
    rw [hHR, Polynomial.derivative_mul, Polynomial.derivative_pow]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]; ring
  have hode := HPoly_ode p
  rw [← hHR] at hT₂
  have hsub : q ^ (m - 2) *
      (Polynomial.C ((m : ZMod p) * ((m : ZMod p) - 1)) * franelODEP2 *
        (Polynomial.derivative q) ^ 2 * R +
      q * (franelODEP2 * T₂ + franelODEP1 *
        (Polynomial.C (m : ZMod p) * Polynomial.derivative q * R + q * Polynomial.derivative R) +
        franelODEP0 * (q * R))) = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    simp only [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega] at hT₂ hd1 ⊢
    calc q ^ k *
          (Polynomial.C (((k + 2 : ℕ) : ZMod p) * (((k + 2 : ℕ) : ZMod p) - 1)) * franelODEP2 *
            (Polynomial.derivative q) ^ 2 * R +
          q * (franelODEP2 * T₂ + franelODEP1 *
            (Polynomial.C ((k + 2 : ℕ) : ZMod p) * Polynomial.derivative q * R +
              q * Polynomial.derivative R) +
            franelODEP0 * (q * R)))
        = franelODEP2 * (Polynomial.C (((k + 2 : ℕ) : ZMod p) * (((k + 2 : ℕ) : ZMod p) - 1)) *
            q ^ k * (Polynomial.derivative q) ^ 2 * R + q ^ (k + 1) * T₂) +
          franelODEP1 * (q ^ (k + 1) *
            (Polynomial.C ((k + 2 : ℕ) : ZMod p) * Polynomial.derivative q * R +
              q * Polynomial.derivative R)) +
          franelODEP0 * (q ^ (k + 2) * R) := by ring
      _ = franelODEP2 * Polynomial.derivative (Polynomial.derivative (HPoly p)) +
          franelODEP1 * Polynomial.derivative (HPoly p) + franelODEP0 * HPoly p := by
            rw [← hT₂, ← hd1, ← hHR]
      _ = 0 := hode
  have hinner := (mul_eq_zero.mp hsub).resolve_left (pow_ne_zero _ hq_irr.ne_zero)
  have hqdvd_prod : q ∣ Polynomial.C ((m : ZMod p) * ((m : ZMod p) - 1)) * franelODEP2 *
      (Polynomial.derivative q) ^ 2 * R := by
    refine ⟨-(franelODEP2 * T₂ + franelODEP1 *
      (Polynomial.C (m : ZMod p) * Polynomial.derivative q * R + q * Polynomial.derivative R) +
      franelODEP0 * (q * R)), ?_⟩
    linear_combination hinner
  have hm_nz : (m : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff m p).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hm1_nz : (m : ZMod p) - 1 ≠ 0 := by
    have hcast : ((m - 1 : ℕ) : ZMod p) = (m : ZMod p) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [← hcast]
    exact mt (ZMod.natCast_eq_zero_iff (m - 1) p).mp
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hc_unit : IsUnit (Polynomial.C ((m : ZMod p) * ((m : ZMod p) - 1))) :=
    Polynomial.isUnit_C.mpr (mul_ne_zero hm_nz hm1_nz).isUnit
  rcases hqp.dvd_or_dvd hqdvd_prod with hd123 | hdR
  · rcases hqp.dvd_or_dvd hd123 with hd12 | hddq2
    · rcases hqp.dvd_or_dvd hd12 with hdc | hdp2
      · exact hq_irr.not_isUnit (isUnit_of_dvd_unit hdc hc_unit)
      · exact hq_not_p2 hdp2
    · exact hq_not_dq (hqp.dvd_of_dvd_pow hddq2)
  · exact hq_not_R hdR

/-- For any prime `p ≥ 5` (`p ≠ 2, 3`) and `n ≥ 2`, `HPoly p` is not an `n`-th power in the
rational function field `RatFunc (ZMod p)`. -/
theorem HPoly_ratFunc_not_eq_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) {n : ℕ}
    (hn : 2 ≤ n) (b : RatFunc (ZMod p)) :
    b ^ n ≠ algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) := by
  intro hb
  have hint : IsIntegral (ZMod p)[X] (b ^ n) := by rw [hb]; exact isIntegral_algebraMap
  obtain ⟨B, hB⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := (ZMod p)[X]) (K := RatFunc (ZMod p)) (by omega : 0 < n) hint
  have hBn : B ^ n = HPoly p :=
    IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)) (by rw [map_pow, hB, hb])
  exact HPoly_not_eq_pow hp2 hp3 hn B hBn

end NonPowerHPoly


end Papers.arxiv_2510_23298
