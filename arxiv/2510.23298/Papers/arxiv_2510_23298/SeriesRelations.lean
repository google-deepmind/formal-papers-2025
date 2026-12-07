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

public import Papers.arxiv_2510_23298.FranelSymmetries

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Apéry, Domb, and Almkvist–Zudilin Formal Power-Series Substitutions

This module formalizes under standard Lean axioms the formal power-series identities expressing the
Apéry, Domb, and Almkvist–Zudilin generating series as rational pullbacks of `franelSeriesZ ^ 2`
over `ℤ⟦X⟧` and their reductions modulo `p` (`arXiv:2510.23298`).

## Main declarations

* **Third-order Euler differential equations**:
  - `eulerOp`, `eulerODE3`: formal Euler operator `X * d⁄dX` and general 3rd-order Euler operator.
  - `aperySeriesZ_eulerODE`, `dombSeriesZ_eulerODE`, `azSeriesZ_eulerODE`: Picard–Fuchs differential
    equations over `ℤ⟦X⟧` derived from the three-term recurrences in `Recurrences.lean`.
* **Rational formal power-series substitutions over `ℤ` and `ZMod p`**:
  - `aperySubstZ`, `dombSubstZ`, `azSubstZ`, `aperySeriesZ_subst`, `dombSeriesZ_subst`,
    `azSeriesZ_subst`: exact pullback identities over `ℤ⟦X⟧`.
  - `aperySubst`, `dombSubst`, `azSubst`, `aperySubst_spec`, `dombSubst_spec`, `azSubst_spec`,
    `aperySeries_subst`, `dombSeries_subst`, `azSeries_subst`: modulo-`p` substitutions and clearing
    identities.

## Source correspondence

`apery.tex`:
* Section 1 (L241–243, L272–277) & Section 2 (L319–320): formal substitution
  `t = x(1 - 8x) / (1 + x)` and identity `f_α(t) = (1 + x) h(x)^2`.
* Section 3.1 (L500): substitution `t_δ = x(1 + x) / (1 - 8x)` and identity
  `f_δ(t_δ) = (1 - 8x) h(x)^2`.
* Section 3.2 (L531): substitution `t_ξ = x / ((1 + x)(1 - 8x))` and identity
  `f_ξ(t_ξ) = (1 + x)(1 - 8x) h(x)^2`.
-/

public section

namespace Papers.arxiv_2510_23298

open Polynomial PowerSeries

section EulerODEAndSubstitutions

/-- The formal Euler differential operator `X * d⁄dX` on `R⟦X⟧`. -/
noncomputable def eulerOp {R : Type*} [CommRing R] (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.X * d⁄dX f

/-- Definitional unfolding of `eulerOp`. -/
theorem eulerOp_def {R : Type*} [CommRing R] (f : R⟦X⟧) :
    eulerOp f = PowerSeries.X * d⁄dX f := by rfl

/-- The `n`-th coefficient of `eulerOp f` is `n * coeff n f`. -/
@[simp, grind =]
theorem coeff_eulerOp {R : Type*} [CommRing R] (n : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff n (eulerOp f) = (n : R) * PowerSeries.coeff n f := by
  rw [eulerOp_def]
  rcases n with _ | m
  · rw [PowerSeries.coeff_zero_X_mul, Nat.cast_zero, zero_mul]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

/-- General third-order integer Euler operator associated with a three-term Apéry-like
recurrence. -/
noncomputable def eulerODE3 (c3 c2 c1 c0 d2 : ℤ) (f : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  let f1 := eulerOp f
  let f2 := eulerOp f1
  let f3 := eulerOp f2
  f3 + PowerSeries.X * (PowerSeries.C c3 * f3 + PowerSeries.C c2 * f2 +
    PowerSeries.C c1 * f1 + PowerSeries.C c0 * f) +
    PowerSeries.C d2 * PowerSeries.X ^ 2 * (f3 + 3 * f2 + 3 * f1 + f)

/-- Definitional unfolding of `eulerODE3`. -/
theorem eulerODE3_def (c3 c2 c1 c0 d2 : ℤ) (f : ℤ⟦X⟧) :
    eulerODE3 c3 c2 c1 c0 d2 f =
      eulerOp (eulerOp (eulerOp f)) +
        PowerSeries.X * (PowerSeries.C c3 * eulerOp (eulerOp (eulerOp f)) +
          PowerSeries.C c2 * eulerOp (eulerOp f) +
          PowerSeries.C c1 * eulerOp f + PowerSeries.C c0 * f) +
        PowerSeries.C d2 * PowerSeries.X ^ 2 *
          (eulerOp (eulerOp (eulerOp f)) + 3 * eulerOp (eulerOp f) +
            3 * eulerOp f + f) := by rfl

private theorem coeff_eulerODE3 (c3 c2 c1 c0 d2 : ℤ) (f : ℤ⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (eulerODE3 c3 c2 c1 c0 d2 f) =
      if k = 0 then 0
      else if k = 1 then PowerSeries.coeff 1 f + c0 * PowerSeries.coeff 0 f
      else
        let n := k - 1
        ((n + 1 : ℤ) ^ 3) * PowerSeries.coeff (n + 1) f +
          (c3 * (n : ℤ) ^ 3 + c2 * (n : ℤ) ^ 2 + c1 * (n : ℤ) + c0) *
            PowerSeries.coeff n f +
          d2 * (n : ℤ) ^ 3 * PowerSeries.coeff (n - 1) f := by
  have hX2 : ∀ (m : ℕ) (g : ℤ⟦X⟧),
      PowerSeries.coeff m (PowerSeries.X ^ 2 * g) =
        if 2 ≤ m then PowerSeries.coeff (m - 2) g else 0 := by
    intro m g
    rcases m with _ | _ | j
    · rw [sq, mul_assoc, PowerSeries.coeff_zero_X_mul]; simp
    · rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]; simp
    · rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]; simp
  rw [eulerODE3_def]
  have hrw : PowerSeries.C d2 * PowerSeries.X ^ 2 *
      (eulerOp (eulerOp (eulerOp f)) + 3 * eulerOp (eulerOp f) + 3 * eulerOp f + f) =
      PowerSeries.C d2 * (PowerSeries.X ^ 2 *
        (eulerOp (eulerOp (eulerOp f)) + 3 * eulerOp (eulerOp f) + 3 * eulerOp f + f)) := by ring
  rw [hrw]
  rcases k with _ | _ | m
  · simp only [↓reduceIte, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, hX2,
      show ¬(2 ≤ 0) by decide, mul_zero, zero_mul, add_zero, coeff_eulerOp, Nat.cast_zero]
  · simp only [show ¬(1 = 0) by decide, ↓reduceIte, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, hX2, show ¬(2 ≤ 1) by decide, mul_zero, add_zero,
      coeff_eulerOp, Nat.cast_zero]
    ring
  · have h1 : m + 2 ≠ 0 := by omega
    have h2 : m + 2 ≠ 1 := by omega
    have hge : 2 ≤ m + 2 := by omega
    simp only [h1, h2, hge, ↓reduceIte, show m + 2 - 1 = m + 1 by omega,
      show m + 2 - 2 = m by omega, show m + 1 - 1 = m by omega,
      map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_ofNat_mul, hX2, coeff_eulerOp]
    push_cast; ring

/-- Third-order Euler differential equation satisfied by `aperySeriesZ`. -/
theorem aperySeriesZ_eulerODE : eulerODE3 (-34) (-51) (-27) (-5) 1 aperySeriesZ = 0 := by
  ext k
  rw [coeff_eulerODE3, map_zero]
  rcases k with _ | _ | m
  · simp
  · simp [aperyCoeff_zero, aperyCoeff_one]
  · simp only [show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, ↓reduceIte,
      show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, coeff_aperySeriesZ]
    have hrec := aperyCoeff_recurrence (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrec
    push_cast at hrec ⊢
    linear_combination hrec

/-- Third-order Euler differential equation satisfied by `dombSeriesZ`. -/
theorem dombSeriesZ_eulerODE : eulerODE3 20 30 18 4 64 dombSeriesZ = 0 := by
  ext k
  rw [coeff_eulerODE3, map_zero]
  rcases k with _ | _ | m
  · simp
  · simp [dombCoeff_zero, dombCoeff_one]
  · simp only [show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, ↓reduceIte,
      show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, coeff_dombSeriesZ]
    have hrec := dombCoeff_recurrence (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrec
    push_cast at hrec ⊢
    linear_combination hrec

/-- Third-order Euler differential equation satisfied by `azSeriesZ`. -/
theorem azSeriesZ_eulerODE : eulerODE3 14 21 13 3 81 azSeriesZ = 0 := by
  ext k
  rw [coeff_eulerODE3, map_zero]
  rcases k with _ | _ | m
  · simp
  · simp [azCoeff_zero, azCoeff_one]
  · simp only [show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, ↓reduceIte,
      show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, coeff_azSeriesZ]
    have hrec := azCoeff_recurrence (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrec
    push_cast at hrec ⊢
    linear_combination hrec

private noncomputable def pulledEulerOp (t v : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  t * PowerSeries.invOfUnit (d⁄dX t) 1 * d⁄dX v

private noncomputable def pulledEulerODE3 (t : ℤ⟦X⟧) (c3 c2 c1 c0 d2 : ℤ) (v : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  let v1 := pulledEulerOp t v
  let v2 := pulledEulerOp t v1
  let v3 := pulledEulerOp t v2
  v3 + t * (PowerSeries.C c3 * v3 + PowerSeries.C c2 * v2 +
    PowerSeries.C c1 * v1 + PowerSeries.C c0 * v) +
    PowerSeries.C d2 * t ^ 2 * (v3 + 3 * v2 + 3 * v1 + v)

private theorem pulledEulerOp_sub (t u v : ℤ⟦X⟧) :
    pulledEulerOp t (u - v) = pulledEulerOp t u - pulledEulerOp t v := by
  simp only [pulledEulerOp, map_sub]; ring

private theorem pulledEulerODE3_sub (t : ℤ⟦X⟧) (c3 c2 c1 c0 d2 : ℤ) (u v : ℤ⟦X⟧) :
    pulledEulerODE3 t c3 c2 c1 c0 d2 (u - v) =
      pulledEulerODE3 t c3 c2 c1 c0 d2 u - pulledEulerODE3 t c3 c2 c1 c0 d2 v := by
  simp only [pulledEulerODE3, pulledEulerOp_sub]; ring

private theorem pulledEulerOp_subst {t : ℤ⟦X⟧} (ht0 : PowerSeries.constantCoeff t = 0)
    (ht1 : PowerSeries.coeff 1 t = 1) (f : ℤ⟦X⟧) :
    pulledEulerOp t (f.subst t) = (eulerOp f).subst t := by
  have ht : PowerSeries.HasSubst t := PowerSeries.HasSubst.of_constantCoeff_zero' ht0
  have hdt0 : PowerSeries.constantCoeff (d⁄dX t) = (1 : ℤˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative, zero_add, ht1]
    simp
  have hinv : d⁄dX t * PowerSeries.invOfUnit (d⁄dX t) 1 = 1 :=
    PowerSeries.mul_invOfUnit (d⁄dX t) 1 hdt0
  rw [pulledEulerOp, PowerSeries.derivative_subst ht, eulerOp_def, PowerSeries.subst_mul ht,
    PowerSeries.subst_X ht]
  calc t * PowerSeries.invOfUnit (d⁄dX t) 1 * ((d⁄dX f).subst t * d⁄dX t)
      = t * (d⁄dX f).subst t * (d⁄dX t * PowerSeries.invOfUnit (d⁄dX t) 1) := by ring
    _ = t * (d⁄dX f).subst t := by rw [hinv, mul_one]

private theorem pulledEulerODE3_subst {t : ℤ⟦X⟧} (ht0 : PowerSeries.constantCoeff t = 0)
    (ht1 : PowerSeries.coeff 1 t = 1) (c3 c2 c1 c0 d2 : ℤ) {f : ℤ⟦X⟧}
    (hf : eulerODE3 c3 c2 c1 c0 d2 f = 0) :
    pulledEulerODE3 t c3 c2 c1 c0 d2 (f.subst t) = 0 := by
  have ht : PowerSeries.HasSubst t := PowerSeries.HasSubst.of_constantCoeff_zero' ht0
  have h := congrArg (PowerSeries.substAlgHom ht) hf
  simp only [eulerODE3_def, map_add, map_mul, map_pow, map_ofNat, map_zero,
    PowerSeries.substAlgHom_X] at h
  have hC : ∀ a : ℤ, PowerSeries.substAlgHom ht (PowerSeries.C a) = PowerSeries.C a := fun a ↦ by
    rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_C]
    rfl
  rw [hC, hC, hC, hC, hC] at h
  simp only [PowerSeries.coe_substAlgHom] at h
  rw [pulledEulerODE3, pulledEulerOp_subst ht0 ht1, pulledEulerOp_subst ht0 ht1,
    pulledEulerOp_subst ht0 ht1]
  exact h

private theorem eq_of_pulledEulerODE3 {t u g : ℤ⟦X⟧} (ht0 : PowerSeries.constantCoeff t = 0)
    (ht1 : PowerSeries.coeff 1 t = 1) (c3 c2 c1 c0 d2 : ℤ)
    (h0 : PowerSeries.constantCoeff u = PowerSeries.constantCoeff g)
    (hu : pulledEulerODE3 t c3 c2 c1 c0 d2 u = 0)
    (hg : pulledEulerODE3 t c3 c2 c1 c0 d2 g = 0) : u = g := by
  let D := u - g
  have hD_ode : pulledEulerODE3 t c3 c2 c1 c0 d2 D = 0 := by
    rw [pulledEulerODE3_sub, hu, hg, sub_zero]
  have hD0 : PowerSeries.coeff 0 D = 0 := by
    simp [D, PowerSeries.coeff_zero_eq_constantCoeff, h0]
  let tShift : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) t
  have ht_eq : t = PowerSeries.X * tShift := by
    ext n; rcases n with _ | k
    · simp [ht0]
    · simp [tShift, PowerSeries.coeff_succ_X_mul]
  let W : ℤ⟦X⟧ := tShift * PowerSeries.invOfUnit (d⁄dX t) 1
  have hW_eq : t * PowerSeries.invOfUnit (d⁄dX t) 1 = PowerSeries.X * W := by
    dsimp [W]; rw [ht_eq]; ring
  have hdt0 : PowerSeries.constantCoeff (d⁄dX t) = (1 : ℤˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative, zero_add, ht1]
    simp
  have hinv_c0 : PowerSeries.constantCoeff (PowerSeries.invOfUnit (d⁄dX t) 1) = 1 := by simp
  have hW0 : PowerSeries.coeff 0 W = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hinv_c0, mul_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [tShift, ht1]
  have hlow_op : ∀ (n : ℕ) (v : ℤ⟦X⟧), (∀ m < n, PowerSeries.coeff m v = 0) →
      (∀ m < n, PowerSeries.coeff m (pulledEulerOp t v) = 0) ∧
        PowerSeries.coeff n (pulledEulerOp t v) = (n : ℤ) * PowerSeries.coeff n v := by
    intro n v hv
    have hop : pulledEulerOp t v = PowerSeries.X * (W * d⁄dX v) := by
      rw [pulledEulerOp, hW_eq]; ring
    rw [hop]
    rcases n with _ | k
    · exact ⟨fun m hm ↦ by omega, by simp [PowerSeries.coeff_zero_X_mul]⟩
    · refine ⟨fun m hm ↦ ?_, ?_⟩
      · rcases m with _ | j
        · exact PowerSeries.coeff_zero_X_mul _
        · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab ↦ ?_
          have hlt : ab.2 + 1 < k + 1 := by
            have := Finset.mem_antidiagonal.mp hab; omega
          rw [PowerSeries.coeff_derivative, hv (ab.2 + 1) hlt, zero_mul, mul_zero]
      · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, Finset.sum_eq_single (0, k)]
        · rw [hW0, one_mul, PowerSeries.coeff_derivative]; push_cast; ring
        · intro ab hab hne
          have hlt : ab.2 + 1 < k + 1 := by
            have hsum := Finset.mem_antidiagonal.mp hab
            have : ab.2 ≠ k := fun h2 ↦ hne (Prod.ext (by omega) h2)
            omega
          rw [PowerSeries.coeff_derivative, hv (ab.2 + 1) hlt, zero_mul, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hnot
  have hlow_mul : ∀ (n : ℕ) (v : ℤ⟦X⟧), (∀ m < n, PowerSeries.coeff m v = 0) →
      PowerSeries.coeff n (t * v) = 0 := by
    intro n v hv
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    rcases eq_or_ne ab.1 0 with ha0 | ha0
    · rw [ha0, PowerSeries.coeff_zero_eq_constantCoeff, ht0, zero_mul]
    · rw [hv ab.2 (by omega), mul_zero]
  have hall : ∀ n m : ℕ, m < n → PowerSeries.coeff m D = 0 := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ q ih =>
      rcases q with _ | r
      · intro m hm
        have : m = 0 := by omega
        subst this; exact hD0
      · intro m hm
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
        · exact ih m hlt
        · have h1 := hlow_op (r + 1) D ih
          have h2 := hlow_op (r + 1) (pulledEulerOp t D) h1.1
          have h3 := hlow_op (r + 1) (pulledEulerOp t (pulledEulerOp t D)) h2.1
          set E : ℤ⟦X⟧ :=
            (PowerSeries.C c3 * pulledEulerOp t (pulledEulerOp t (pulledEulerOp t D)) +
              PowerSeries.C c2 * pulledEulerOp t (pulledEulerOp t D) +
              PowerSeries.C c1 * pulledEulerOp t D + PowerSeries.C c0 * D) +
            PowerSeries.C d2 * t *
              (pulledEulerOp t (pulledEulerOp t (pulledEulerOp t D)) +
                3 * pulledEulerOp t (pulledEulerOp t D) + 3 * pulledEulerOp t D + D)
          have hE_low : ∀ k < r + 1, PowerSeries.coeff k E = 0 := by
            intro k hk
            have ht_part : ∀ v : ℤ⟦X⟧, (∀ j < r + 1, PowerSeries.coeff j v = 0) →
                PowerSeries.coeff k (t * v) = 0 := fun v hv ↦ by
              rw [PowerSeries.coeff_mul]
              exact Finset.sum_eq_zero fun ab hab ↦ by
                have := Finset.mem_antidiagonal.mp hab
                exact mul_eq_zero_of_right _ (hv ab.2 (by omega))
            dsimp [E]
            rw [map_add, map_add, map_add, map_add, PowerSeries.coeff_C_mul,
              PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
              mul_assoc (PowerSeries.C d2), PowerSeries.coeff_C_mul,
              h3.1 k hk, h2.1 k hk, h1.1 k hk, ih k hk,
              ht_part _ (fun j hj ↦ by
                simp [h3.1 j hj, h2.1 j hj, h1.1 j hj, ih j hj])]
            ring
          have hode_eq : pulledEulerODE3 t c3 c2 c1 c0 d2 D =
              pulledEulerOp t (pulledEulerOp t (pulledEulerOp t D)) + t * E := by
            dsimp [pulledEulerODE3, E]; ring
          have hc := congrArg (PowerSeries.coeff (r + 1)) hD_ode
          rw [hode_eq, map_add, map_zero, hlow_mul (r + 1) E hE_low, add_zero,
            h3.2, h2.2, h1.2] at hc
          have hcube : ((r + 1 : ℕ) : ℤ) ^ 3 * PowerSeries.coeff (r + 1) D = 0 := by
            linear_combination hc
          have hnz : ((r + 1 : ℕ) : ℤ) ^ 3 ≠ 0 :=
            pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r))
          exact (mul_eq_zero.mp hcube).resolve_left hnz
  ext k
  have hk := hall (k + 1) k (Nat.lt_succ_self k)
  dsimp [D] at hk
  rw [map_sub] at hk
  exact sub_eq_zero.mp hk

private noncomputable def franelA : ℤ[X] :=
  Polynomial.X * (1 + Polynomial.X) * (1 - 8 * Polynomial.X)

private noncomputable def evalJet (U : ℤ[X] × ℤ[X] × ℤ[X]) : ℤ⟦X⟧ :=
  ((U.1 : ℤ[X]) : ℤ⟦X⟧) * franelSeriesZ ^ 2 +
    ((U.2.1 : ℤ[X]) : ℤ⟦X⟧) * franelSeriesZ * d⁄dX franelSeriesZ +
    ((U.2.2 : ℤ[X]) : ℤ⟦X⟧) * (d⁄dX franelSeriesZ) ^ 2

private noncomputable def jetAdd (U V : ℤ[X] × ℤ[X] × ℤ[X]) : ℤ[X] × ℤ[X] × ℤ[X] :=
  (U.1 + V.1, U.2.1 + V.2.1, U.2.2 + V.2.2)

private noncomputable def jetSub (U V : ℤ[X] × ℤ[X] × ℤ[X]) : ℤ[X] × ℤ[X] × ℤ[X] :=
  (U.1 - V.1, U.2.1 - V.2.1, U.2.2 - V.2.2)

private noncomputable def jetScale (P : ℤ[X]) (U : ℤ[X] × ℤ[X] × ℤ[X]) : ℤ[X] × ℤ[X] × ℤ[X] :=
  (P * U.1, P * U.2.1, P * U.2.2)

private noncomputable def jetStep (U : ℤ[X] × ℤ[X] × ℤ[X]) : ℤ[X] × ℤ[X] × ℤ[X] :=
  (franelA * Polynomial.derivative U.1 + franelODEP0 * U.2.1,
   franelA * (2 * U.1 + Polynomial.derivative U.2.1) + franelODEP1 * U.2.1 +
     2 * franelODEP0 * U.2.2,
   franelA * (U.2.1 + Polynomial.derivative U.2.2) + 2 * franelODEP1 * U.2.2)

private theorem evalJet_add (U V : ℤ[X] × ℤ[X] × ℤ[X]) :
    evalJet (jetAdd U V) = evalJet U + evalJet V := by
  dsimp [evalJet, jetAdd]; push_cast; ring

private theorem evalJet_sub (U V : ℤ[X] × ℤ[X] × ℤ[X]) :
    evalJet (jetSub U V) = evalJet U - evalJet V := by
  dsimp [evalJet, jetSub]; push_cast; ring

private theorem evalJet_scale (P : ℤ[X]) (U : ℤ[X] × ℤ[X] × ℤ[X]) :
    evalJet (jetScale P U) = (P : ℤ⟦X⟧) * evalJet U := by
  dsimp [evalJet, jetScale]; push_cast; ring

private theorem franelA_mul_deriv_evalJet (U : ℤ[X] × ℤ[X] × ℤ[X]) :
    ((franelA : ℤ[X]) : ℤ⟦X⟧) * d⁄dX (evalJet U) = evalJet (jetStep U) := by
  have hA_eq : ((franelA : ℤ[X]) : ℤ⟦X⟧) = -((franelODEP2 : ℤ[X]) : ℤ⟦X⟧) := by
    have hpoly : (franelA : ℤ[X]) = -franelODEP2 := by
      rw [franelA, franelODEP2_def]; ring
    rw [hpoly, Polynomial.coe_neg]
  have hode : ((franelA : ℤ[X]) : ℤ⟦X⟧) * d⁄dX (d⁄dX franelSeriesZ) =
      ((franelODEP1 : ℤ[X]) : ℤ⟦X⟧) * d⁄dX franelSeriesZ +
        ((franelODEP0 : ℤ[X]) : ℤ⟦X⟧) * franelSeriesZ := by
    rw [hA_eq]; linear_combination -franelSeriesZ_ode
  dsimp [evalJet, jetStep]
  rw [map_add, map_add, Derivation.leibniz,
    mul_assoc ((U.2.1 : ℤ[X]) : ℤ⟦X⟧), Derivation.leibniz, Derivation.leibniz,
    Derivation.leibniz, PowerSeries.derivative_coe, PowerSeries.derivative_coe,
    PowerSeries.derivative_coe, PowerSeries.derivative_pow, PowerSeries.derivative_pow]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  push_cast
  have h2_coe : ((2 : ℤ[X]) : ℤ⟦X⟧) = 2 := map_ofNat Polynomial.coeToPowerSeries.ringHom 2
  rw [h2_coe]
  linear_combination
    (((U.2.1 : ℤ[X]) : ℤ⟦X⟧) * franelSeriesZ +
      2 * ((U.2.2 : ℤ[X]) : ℤ⟦X⟧) * d⁄dX franelSeriesZ) * hode

private theorem subst_eq_rho_mul_franelSeriesZ_sq {num_t den_t ρ : ℤ[X]} {c3 c2 c1 c0 d2 : ℤ}
    {F : ℤ⟦X⟧} (hA : num_t * den_t = franelA) (hden0 : den_t.coeff 0 = 1)
    (hnum0 : num_t.coeff 0 = 0) (hnum1 : num_t.coeff 1 = 1) (hρ0 : ρ.coeff 0 = 1)
    (hF0 : PowerSeries.constantCoeff F = 1) (hF_ode : eulerODE3 c3 c2 c1 c0 d2 F = 0)
    (hjet :
      let B := Polynomial.derivative num_t * den_t - num_t * Polynomial.derivative den_t
      let U0 : ℤ[X] × ℤ[X] × ℤ[X] := (ρ, 0, 0)
      let U1 := jetStep U0
      let U2 := jetSub (jetScale B (jetStep U1)) (jetScale (franelA * Polynomial.derivative B) U1)
      let U3 := jetSub (jetScale B (jetStep U2))
        (jetScale (3 * franelA * Polynomial.derivative B) U2)
      jetAdd (jetAdd (jetScale (den_t ^ 2) U3)
        (jetScale (num_t * den_t)
          (jetAdd (jetAdd (jetAdd (jetScale (Polynomial.C c3) U3)
            (jetScale (Polynomial.C c2 * B ^ 2) U2))
            (jetScale (Polynomial.C c1 * B ^ 4) U1))
            (jetScale (Polynomial.C c0 * B ^ 5) U0))))
        (jetScale (Polynomial.C d2 * num_t ^ 2)
          (jetAdd (jetAdd (jetAdd U3 (jetScale (3 * B ^ 2) U2))
            (jetScale (3 * B ^ 4) U1)) (jetScale (B ^ 5) U0))) = (0, 0, 0)) :
    F.subst ((num_t : ℤ⟦X⟧) * PowerSeries.invOfUnit (den_t : ℤ⟦X⟧) 1) =
      (ρ : ℤ⟦X⟧) * franelSeriesZ ^ 2 := by
  let inv_den : ℤ⟦X⟧ := PowerSeries.invOfUnit (den_t : ℤ⟦X⟧) 1
  let t : ℤ⟦X⟧ := (num_t : ℤ⟦X⟧) * inv_den
  have hden_cc : PowerSeries.constantCoeff (den_t : ℤ⟦X⟧) = (1 : ℤˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, hden0]
    rfl
  have hden_inv : (den_t : ℤ⟦X⟧) * inv_den = 1 :=
    PowerSeries.mul_invOfUnit (den_t : ℤ⟦X⟧) 1 hden_cc
  have hinv_cc : PowerSeries.constantCoeff inv_den = 1 := by simp [inv_den]
  have ht0 : PowerSeries.constantCoeff t = 0 := by
    dsimp [t]
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, hnum0, zero_mul]
  have ht1 : PowerSeries.coeff 1 t = 1 := by
    dsimp [t]
    rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
    simp [Polynomial.coeff_coe, hnum0, hnum1, PowerSeries.coeff_zero_eq_constantCoeff, hinv_cc]
  let B : ℤ[X] := Polynomial.derivative num_t * den_t - num_t * Polynomial.derivative den_t
  have hB0 : B.coeff 0 = 1 := by
    simp [B, Polynomial.mul_coeff_zero, Polynomial.coeff_derivative, hnum1, hden0, hnum0]
  have hB_cc : PowerSeries.constantCoeff (B : ℤ⟦X⟧) = (1 : ℤˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, hB0]
    rfl
  let inv_B : ℤ⟦X⟧ := PowerSeries.invOfUnit (B : ℤ⟦X⟧) 1
  have hB_inv : (B : ℤ⟦X⟧) * inv_B = 1 :=
    PowerSeries.mul_invOfUnit (B : ℤ⟦X⟧) 1 hB_cc
  have hdt_cc : PowerSeries.constantCoeff (d⁄dX t) = (1 : ℤˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative, zero_add, ht1]
    simp
  have hdt_inv : d⁄dX t * PowerSeries.invOfUnit (d⁄dX t) 1 = 1 :=
    PowerSeries.mul_invOfUnit (d⁄dX t) 1 hdt_cc
  have hden_t : (den_t : ℤ⟦X⟧) * t = (num_t : ℤ⟦X⟧) := by
    dsimp [t]; rw [← mul_assoc, mul_comm (den_t : ℤ⟦X⟧) (num_t : ℤ⟦X⟧), mul_assoc, hden_inv,
      mul_one]
  have hdt_rel : (den_t : ℤ⟦X⟧) ^ 2 * d⁄dX t = (B : ℤ⟦X⟧) := by
    have hd := congrArg (d⁄dX) hden_t
    rw [Derivation.leibniz, PowerSeries.derivative_coe, PowerSeries.derivative_coe,
      smul_eq_mul, smul_eq_mul] at hd
    dsimp [B]; push_cast
    calc (den_t : ℤ⟦X⟧) ^ 2 * d⁄dX t
        = (den_t : ℤ⟦X⟧) * ((den_t : ℤ⟦X⟧) * d⁄dX t + t * (Polynomial.derivative den_t : ℤ⟦X⟧)) -
            ((den_t : ℤ⟦X⟧) * t) * (Polynomial.derivative den_t : ℤ⟦X⟧) := by ring
      _ = (Polynomial.derivative num_t : ℤ⟦X⟧) * (den_t : ℤ⟦X⟧) -
            (num_t : ℤ⟦X⟧) * (Polynomial.derivative den_t : ℤ⟦X⟧) := by
          rw [hd, hden_t]; ring
  have hratio : t * PowerSeries.invOfUnit (d⁄dX t) 1 = (franelA : ℤ⟦X⟧) * inv_B := by
    have hunit_B : IsUnit (B : ℤ⟦X⟧) :=
      ⟨⟨(B : ℤ⟦X⟧), inv_B, hB_inv, by rw [mul_comm]; exact hB_inv⟩, rfl⟩
    have hunit_dt : IsUnit (d⁄dX t) :=
      ⟨⟨d⁄dX t, PowerSeries.invOfUnit (d⁄dX t) 1, hdt_inv, by rw [mul_comm]; exact hdt_inv⟩, rfl⟩
    apply hunit_B.mul_left_cancel
    apply hunit_dt.mul_left_cancel
    calc d⁄dX t * ((B : ℤ⟦X⟧) * (t * PowerSeries.invOfUnit (d⁄dX t) 1))
        = (B : ℤ⟦X⟧) * t * (d⁄dX t * PowerSeries.invOfUnit (d⁄dX t) 1) := by ring
      _ = ((den_t : ℤ⟦X⟧) ^ 2 * d⁄dX t) * t := by rw [hdt_inv, mul_one, ← hdt_rel]
      _ = d⁄dX t * (((num_t : ℤ⟦X⟧) * (den_t : ℤ⟦X⟧)) * ((B : ℤ⟦X⟧) * inv_B)) := by
          rw [hB_inv, mul_one]
          calc (den_t : ℤ⟦X⟧) ^ 2 * d⁄dX t * t
              = d⁄dX t * ((den_t : ℤ⟦X⟧) * ((den_t : ℤ⟦X⟧) * t)) := by ring
            _ = d⁄dX t * ((num_t : ℤ⟦X⟧) * (den_t : ℤ⟦X⟧)) := by rw [hden_t]; ring
      _ = d⁄dX t * ((B : ℤ⟦X⟧) * ((franelA : ℤ⟦X⟧) * inv_B)) := by
          rw [← Polynomial.coe_mul, hA]; ring
  have hop_B : ∀ w : ℤ⟦X⟧, (B : ℤ⟦X⟧) * pulledEulerOp t w = (franelA : ℤ⟦X⟧) * d⁄dX w := fun w ↦ by
    rw [pulledEulerOp, hratio]
    calc (B : ℤ⟦X⟧) * ((franelA : ℤ⟦X⟧) * inv_B * d⁄dX w)
        = ((B : ℤ⟦X⟧) * inv_B) * (franelA : ℤ⟦X⟧) * d⁄dX w := by ring
      _ = (franelA : ℤ⟦X⟧) * d⁄dX w := by rw [hB_inv, one_mul]
  let U0 : ℤ[X] × ℤ[X] × ℤ[X] := (ρ, 0, 0)
  let U1 := jetStep U0
  let U2 := jetSub (jetScale B (jetStep U1)) (jetScale (franelA * Polynomial.derivative B) U1)
  let U3 := jetSub (jetScale B (jetStep U2)) (jetScale (3 * franelA * Polynomial.derivative B) U2)
  let g : ℤ⟦X⟧ := (ρ : ℤ⟦X⟧) * franelSeriesZ ^ 2
  have hg_U0 : g = evalJet U0 := by dsimp [g, evalJet, U0]; simp
  have hg_U1 : (B : ℤ⟦X⟧) * pulledEulerOp t g = evalJet U1 := by
    rw [hop_B, hg_U0, franelA_mul_deriv_evalJet]
  have hg_U2 : (B : ℤ⟦X⟧) ^ 3 * pulledEulerOp t (pulledEulerOp t g) = evalJet U2 := by
    have hd := congrArg (fun S : ℤ⟦X⟧ ↦ (franelA : ℤ⟦X⟧) * d⁄dX S) hg_U1
    rw [Derivation.leibniz, PowerSeries.derivative_coe, smul_eq_mul, smul_eq_mul,
      franelA_mul_deriv_evalJet] at hd
    dsimp [U2]
    rw [evalJet_sub, evalJet_scale, evalJet_scale, Polynomial.coe_mul, ← hg_U1]
    have h2 := hop_B (pulledEulerOp t g)
    linear_combination (B : ℤ⟦X⟧) ^ 2 * h2 + (B : ℤ⟦X⟧) * hd
  have hg_U3 : (B : ℤ⟦X⟧) ^ 5 * pulledEulerOp t (pulledEulerOp t (pulledEulerOp t g)) =
      evalJet U3 := by
    have hd := congrArg (fun S : ℤ⟦X⟧ ↦ (franelA : ℤ⟦X⟧) * d⁄dX S) hg_U2
    rw [Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_coe,
      smul_eq_mul, smul_eq_mul, franelA_mul_deriv_evalJet] at hd
    dsimp [U3]
    have h3_coe : ((3 : ℤ[X]) : ℤ⟦X⟧) = 3 := map_ofNat Polynomial.coeToPowerSeries.ringHom 3
    rw [evalJet_sub, evalJet_scale, evalJet_scale, Polynomial.coe_mul, Polynomial.coe_mul,
      h3_coe, ← hg_U2]
    have h3 := hop_B (pulledEulerOp t (pulledEulerOp t g))
    simp only [Nat.cast_ofNat] at hd
    linear_combination (B : ℤ⟦X⟧) ^ 4 * h3 + (B : ℤ⟦X⟧) * hd
  have hg_ode : pulledEulerODE3 t c3 c2 c1 c0 d2 g = 0 := by
    have hunit_d : IsUnit (den_t : ℤ⟦X⟧) :=
      ⟨⟨(den_t : ℤ⟦X⟧), inv_den, hden_inv, by rw [mul_comm]; exact hden_inv⟩, rfl⟩
    have hunit_B : IsUnit (B : ℤ⟦X⟧) :=
      ⟨⟨(B : ℤ⟦X⟧), inv_B, hB_inv, by rw [mul_comm]; exact hB_inv⟩, rfl⟩
    apply (hunit_d.pow 2).mul_right_eq_zero.mp
    apply (hunit_B.pow 5).mul_right_eq_zero.mp
    have hjet0 : evalJet
        (jetAdd (jetAdd (jetScale (den_t ^ 2) U3)
          (jetScale (num_t * den_t)
            (jetAdd (jetAdd (jetAdd (jetScale (Polynomial.C c3) U3)
              (jetScale (Polynomial.C c2 * B ^ 2) U2))
              (jetScale (Polynomial.C c1 * B ^ 4) U1))
              (jetScale (Polynomial.C c0 * B ^ 5) U0))))
          (jetScale (Polynomial.C d2 * num_t ^ 2)
            (jetAdd (jetAdd (jetAdd U3 (jetScale (3 * B ^ 2) U2))
              (jetScale (3 * B ^ 4) U1)) (jetScale (B ^ 5) U0)))) = 0 := by
      have h0 := congrArg evalJet hjet
      have hz : evalJet (0, 0, 0) = 0 := by dsimp [evalJet]; simp
      exact h0.trans hz
    simp only [evalJet_add, evalJet_scale, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C] at hjet0
    rw [← hg_U3, ← hg_U2, ← hg_U1, ← hg_U0] at hjet0
    have ht2 : (den_t : ℤ⟦X⟧) ^ 2 * t ^ 2 = (num_t : ℤ⟦X⟧) ^ 2 := by
      calc (den_t : ℤ⟦X⟧) ^ 2 * t ^ 2 = ((den_t : ℤ⟦X⟧) * t) ^ 2 := by ring
        _ = (num_t : ℤ⟦X⟧) ^ 2 := by rw [hden_t]
    have ht1_mul : (den_t : ℤ⟦X⟧) ^ 2 * t = (num_t : ℤ⟦X⟧) * (den_t : ℤ⟦X⟧) := by
      calc (den_t : ℤ⟦X⟧) ^ 2 * t = (den_t : ℤ⟦X⟧) * ((den_t : ℤ⟦X⟧) * t) := by ring
        _ = (num_t : ℤ⟦X⟧) * (den_t : ℤ⟦X⟧) := by rw [hden_t]; ring
    dsimp [pulledEulerODE3]
    calc (B : ℤ⟦X⟧) ^ 5 * ((den_t : ℤ⟦X⟧) ^ 2 *
          (pulledEulerOp t (pulledEulerOp t (pulledEulerOp t g)) +
            t * (PowerSeries.C c3 * pulledEulerOp t (pulledEulerOp t (pulledEulerOp t g)) +
              PowerSeries.C c2 * pulledEulerOp t (pulledEulerOp t g) +
              PowerSeries.C c1 * pulledEulerOp t g + PowerSeries.C c0 * g) +
            PowerSeries.C d2 * t ^ 2 *
              (pulledEulerOp t (pulledEulerOp t (pulledEulerOp t g)) +
                3 * pulledEulerOp t (pulledEulerOp t g) + 3 * pulledEulerOp t g + g)))
        = (den_t : ℤ⟦X⟧) ^ 2 * ((B : ℤ⟦X⟧) ^ 5 *
            pulledEulerOp t (pulledEulerOp t (pulledEulerOp t g))) +
          ((den_t : ℤ⟦X⟧) ^ 2 * t) *
            (PowerSeries.C c3 * ((B : ℤ⟦X⟧) ^ 5 *
              pulledEulerOp t (pulledEulerOp t (pulledEulerOp t g))) +
             PowerSeries.C c2 * (B : ℤ⟦X⟧) ^ 2 *
               ((B : ℤ⟦X⟧) ^ 3 * pulledEulerOp t (pulledEulerOp t g)) +
             PowerSeries.C c1 * (B : ℤ⟦X⟧) ^ 4 * ((B : ℤ⟦X⟧) * pulledEulerOp t g) +
             PowerSeries.C c0 * (B : ℤ⟦X⟧) ^ 5 * g) +
          PowerSeries.C d2 * ((den_t : ℤ⟦X⟧) ^ 2 * t ^ 2) *
            (((B : ℤ⟦X⟧) ^ 5 * pulledEulerOp t (pulledEulerOp t (pulledEulerOp t g))) +
             (3 : ℤ⟦X⟧) * (B : ℤ⟦X⟧) ^ 2 *
               ((B : ℤ⟦X⟧) ^ 3 * pulledEulerOp t (pulledEulerOp t g)) +
             (3 : ℤ⟦X⟧) * (B : ℤ⟦X⟧) ^ 4 * ((B : ℤ⟦X⟧) * pulledEulerOp t g) +
             (B : ℤ⟦X⟧) ^ 5 * g) := by ring
      _ = 0 := by
          rw [ht1_mul, ht2]
          have h3_coe : ((3 : ℤ[X]) : ℤ⟦X⟧) = (3 : ℤ⟦X⟧) :=
            map_ofNat Polynomial.coeToPowerSeries.ringHom 3
          rw [h3_coe] at hjet0
          linear_combination hjet0
  have hsub0 : PowerSeries.constantCoeff (F.subst t) = PowerSeries.constantCoeff g := by
    have hcF : PowerSeries.constantCoeff (F.subst t) = 1 := by
      change MvPowerSeries.constantCoeff (F.subst t) = 1
      rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero ht0, hF0, map_one]
    have hcg : PowerSeries.constantCoeff g = 1 := by
      dsimp [g]
      rw [map_mul, map_pow, constantCoeff_franelSeriesZ, one_pow, mul_one,
        ← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, hρ0]
    rw [hcF, hcg]
  exact eq_of_pulledEulerODE3 ht0 ht1 c3 c2 c1 c0 d2 hsub0
    (pulledEulerODE3_subst ht0 ht1 c3 c2 c1 c0 d2 hF_ode) hg_ode

/-- Formal Apéry substitution `t(X) = X(1 - 8X) / (1 + X)` in `ℤ⟦X⟧`. -/
noncomputable def aperySubstZ : ℤ⟦X⟧ :=
  ((Polynomial.X * (1 - 8 * Polynomial.X) : ℤ[X]) : ℤ⟦X⟧) *
    PowerSeries.invOfUnit ((1 + Polynomial.X : ℤ[X]) : ℤ⟦X⟧) 1

/-- Definitional unfolding of `aperySubstZ`. -/
theorem aperySubstZ_def :
    aperySubstZ = ((Polynomial.X * (1 - 8 * Polynomial.X) : ℤ[X]) : ℤ⟦X⟧) *
      PowerSeries.invOfUnit ((1 + Polynomial.X : ℤ[X]) : ℤ⟦X⟧) 1 := by rfl

/-- Formal Domb substitution `t_δ(X) = X(1 + X) / (1 - 8X)` in `ℤ⟦X⟧`. -/
noncomputable def dombSubstZ : ℤ⟦X⟧ :=
  ((Polynomial.X * (1 + Polynomial.X) : ℤ[X]) : ℤ⟦X⟧) *
    PowerSeries.invOfUnit ((1 - 8 * Polynomial.X : ℤ[X]) : ℤ⟦X⟧) 1

/-- Definitional unfolding of `dombSubstZ`. -/
theorem dombSubstZ_def :
    dombSubstZ = ((Polynomial.X * (1 + Polynomial.X) : ℤ[X]) : ℤ⟦X⟧) *
      PowerSeries.invOfUnit ((1 - 8 * Polynomial.X : ℤ[X]) : ℤ⟦X⟧) 1 := by rfl

/-- Formal Almkvist–Zudilin substitution `t_ξ(X) = X / ((1 + X)(1 - 8X))` in `ℤ⟦X⟧`. -/
noncomputable def azSubstZ : ℤ⟦X⟧ :=
  ((Polynomial.X : ℤ[X]) : ℤ⟦X⟧) *
    PowerSeries.invOfUnit (((1 + Polynomial.X) * (1 - 8 * Polynomial.X) : ℤ[X]) : ℤ⟦X⟧) 1

/-- Definitional unfolding of `azSubstZ`. -/
theorem azSubstZ_def :
    azSubstZ = ((Polynomial.X : ℤ[X]) : ℤ⟦X⟧) *
      PowerSeries.invOfUnit (((1 + Polynomial.X) * (1 - 8 * Polynomial.X) : ℤ[X]) : ℤ⟦X⟧) 1 := by
  rfl

private noncomputable def eulerJetExplicit (n₂ d₁ d₂ c3 c2 c1 c0 e2 : ℤ[X]) :
    ℤ[X] × ℤ[X] × ℤ[X] :=
  let num_t : ℤ[X] := Polynomial.X + n₂ * Polynomial.X ^ 2
  let den_t : ℤ[X] := 1 + d₁ * Polynomial.X + d₂ * Polynomial.X ^ 2
  let dNum : ℤ[X] := 1 + 2 * n₂ * Polynomial.X
  let dDen : ℤ[X] := d₁ + 2 * d₂ * Polynomial.X
  let B : ℤ[X] := dNum * den_t - num_t * dDen
  let dB : ℤ[X] := 2 * n₂ * den_t - 2 * num_t * d₂
  let ddB : ℤ[X] := 2 * n₂ * dDen - 2 * dNum * d₂
  let A : ℤ[X] := Polynomial.X * (1 + Polynomial.X) * (1 - 8 * Polynomial.X)
  let dA : ℤ[X] := 1 - 14 * Polynomial.X - 24 * Polynomial.X ^ 2
  let ddA : ℤ[X] := -14 - 48 * Polynomial.X
  let P0 : ℤ[X] := 8 * Polynomial.X + 2
  let P1 : ℤ[X] := 24 * Polynomial.X ^ 2 + 14 * Polynomial.X - 1
  let U0 : ℤ[X] × ℤ[X] × ℤ[X] := (den_t, 0, 0)
  let U1 : ℤ[X] × ℤ[X] × ℤ[X] := (A * dDen, 2 * A * den_t, 0)
  let dU1 : ℤ[X] × ℤ[X] × ℤ[X] :=
    (dA * dDen + 2 * A * d₂, 2 * (dA * den_t + A * dDen), 0)
  let ddU1_1 : ℤ[X] := ddA * dDen + 4 * dA * d₂
  let ddU1_2 : ℤ[X] := 2 * (ddA * den_t + 2 * dA * dDen + 2 * A * d₂)
  let S1 : ℤ[X] × ℤ[X] × ℤ[X] :=
    (A * dU1.1 + P0 * U1.2.1, A * (2 * U1.1 + dU1.2.1) + P1 * U1.2.1, A * U1.2.1)
  let dS1 : ℤ[X] × ℤ[X] × ℤ[X] :=
    (dA * dU1.1 + A * ddU1_1 + 8 * U1.2.1 + P0 * dU1.2.1,
     dA * (2 * U1.1 + dU1.2.1) + A * (2 * dU1.1 + ddU1_2) +
       (48 * Polynomial.X + 14) * U1.2.1 + P1 * dU1.2.1,
     dA * U1.2.1 + A * dU1.2.1)
  let U2 := jetSub (jetScale B S1) (jetScale (A * dB) U1)
  let dU2 := jetSub (jetAdd (jetScale dB S1) (jetScale B dS1))
    (jetAdd (jetScale (dA * dB + A * ddB) U1) (jetScale (A * dB) dU1))
  let S2 : ℤ[X] × ℤ[X] × ℤ[X] :=
    (A * dU2.1 + P0 * U2.2.1,
     A * (2 * U2.1 + dU2.2.1) + P1 * U2.2.1 + 2 * P0 * U2.2.2,
     A * (U2.2.1 + dU2.2.2) + 2 * P1 * U2.2.2)
  let U3 := jetSub (jetScale B S2) (jetScale (3 * A * dB) U2)
  jetAdd (jetAdd (jetScale (den_t ^ 2) U3)
    (jetScale (num_t * den_t)
      (jetAdd (jetAdd (jetAdd (jetScale c3 U3)
        (jetScale (c2 * B ^ 2) U2))
        (jetScale (c1 * B ^ 4) U1))
        (jetScale (c0 * B ^ 5) U0))))
    (jetScale (e2 * num_t ^ 2)
      (jetAdd (jetAdd (jetAdd U3 (jetScale (3 * B ^ 2) U2))
        (jetScale (3 * B ^ 4) U1)) (jetScale (B ^ 5) U0)))

private theorem eulerJet_eq_of_quad {num_t den_t : ℤ[X]} {n₂ d₁ d₂ c3 c2 c1 c0 e2 : ℤ}
    (hnum : num_t = Polynomial.X + Polynomial.C n₂ * Polynomial.X ^ 2)
    (hden : den_t = 1 + Polynomial.C d₁ * Polynomial.X + Polynomial.C d₂ * Polynomial.X ^ 2)
    (hexp : eulerJetExplicit (n₂ : ℤ[X]) (d₁ : ℤ[X]) (d₂ : ℤ[X])
      (c3 : ℤ[X]) (c2 : ℤ[X]) (c1 : ℤ[X]) (c0 : ℤ[X]) (e2 : ℤ[X]) = (0, 0, 0)) :
    let B := Polynomial.derivative num_t * den_t - num_t * Polynomial.derivative den_t
    let U0 : ℤ[X] × ℤ[X] × ℤ[X] := (den_t, 0, 0)
    let U1 := jetStep U0
    let U2 := jetSub (jetScale B (jetStep U1)) (jetScale (franelA * Polynomial.derivative B) U1)
    let U3 := jetSub (jetScale B (jetStep U2))
      (jetScale (3 * franelA * Polynomial.derivative B) U2)
    jetAdd (jetAdd (jetScale (den_t ^ 2) U3)
      (jetScale (num_t * den_t)
        (jetAdd (jetAdd (jetAdd (jetScale (Polynomial.C c3) U3)
          (jetScale (Polynomial.C c2 * B ^ 2) U2))
          (jetScale (Polynomial.C c1 * B ^ 4) U1))
          (jetScale (Polynomial.C c0 * B ^ 5) U0))))
      (jetScale (Polynomial.C e2 * num_t ^ 2)
        (jetAdd (jetAdd (jetAdd U3 (jetScale (3 * B ^ 2) U2))
          (jetScale (3 * B ^ 4) U1)) (jetScale (B ^ 5) U0))) = (0, 0, 0) := by
  have hC : ∀ z : ℤ, Polynomial.C z = (z : ℤ[X]) := fun z ↦ by simp
  rw [hC] at hnum
  rw [hC, hC] at hden
  subst hnum hden
  set num_e : ℤ[X] := Polynomial.X + (n₂ : ℤ[X]) * Polynomial.X ^ 2
  set den_e : ℤ[X] := 1 + (d₁ : ℤ[X]) * Polynomial.X + (d₂ : ℤ[X]) * Polynomial.X ^ 2
  set dNum : ℤ[X] := 1 + 2 * (n₂ : ℤ[X]) * Polynomial.X
  set dDen : ℤ[X] := (d₁ : ℤ[X]) + 2 * (d₂ : ℤ[X]) * Polynomial.X
  set B_e : ℤ[X] := dNum * den_e - num_e * dDen
  set dB_e : ℤ[X] := 2 * (n₂ : ℤ[X]) * den_e - 2 * num_e * (d₂ : ℤ[X])
  set ddB_e : ℤ[X] := 2 * (n₂ : ℤ[X]) * dDen - 2 * dNum * (d₂ : ℤ[X])
  set dA : ℤ[X] := 1 - 14 * Polynomial.X - 24 * Polynomial.X ^ 2
  set ddA : ℤ[X] := -14 - 48 * Polynomial.X
  have hd_num : Polynomial.derivative num_e = dNum := by
    dsimp [num_e, dNum]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow_succ, Polynomial.derivative_intCast, Polynomial.derivative_X,
      Nat.cast_one, Int.reduceAdd, pow_one, map_ofNat]
    ring
  have hd_den : Polynomial.derivative den_e = dDen := by
    dsimp [den_e, dDen]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow_succ, Polynomial.derivative_intCast, Polynomial.derivative_X,
      Polynomial.derivative_one, Nat.cast_one, Int.reduceAdd, pow_one, map_ofNat]
    ring
  have hB_eq : Polynomial.derivative num_e * den_e - num_e * Polynomial.derivative den_e = B_e := by
    rw [hd_num, hd_den]
  have hd_dNum : Polynomial.derivative dNum = 2 * (n₂ : ℤ[X]) := by
    dsimp [dNum]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_one,
      Polynomial.derivative_ofNat, Polynomial.derivative_intCast, Polynomial.derivative_X]
    ring
  have hd_dDen : Polynomial.derivative dDen = 2 * (d₂ : ℤ[X]) := by
    dsimp [dDen]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_ofNat, Polynomial.derivative_intCast, Polynomial.derivative_X]
    ring
  have hd_B : Polynomial.derivative B_e = dB_e := by
    dsimp [B_e, dB_e]
    rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
      hd_num, hd_den, hd_dNum, hd_dDen]
    ring
  have hd_dB : Polynomial.derivative dB_e = ddB_e := by
    dsimp [dB_e, ddB_e]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      Polynomial.derivative_intCast, hd_num, hd_den]
    ring
  have hd_A : Polynomial.derivative franelA = dA := by
    dsimp [franelA, dA]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_one, Polynomial.derivative_ofNat, Polynomial.derivative_X]
    ring
  have hd_dA : Polynomial.derivative dA = ddA := by
    dsimp [dA, ddA]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow_succ, Polynomial.derivative_one, Polynomial.derivative_ofNat,
      Polynomial.derivative_X, Nat.cast_one, Int.reduceAdd, pow_one, map_ofNat]
    ring
  have hd_P0 : Polynomial.derivative (franelODEP0 : ℤ[X]) = 8 := by
    rw [franelODEP0_def]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      Polynomial.derivative_X]
    ring
  have hd_P1 : Polynomial.derivative (franelODEP1 : ℤ[X]) = 48 * Polynomial.X + 14 := by
    rw [franelODEP1_def]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow_succ, Polynomial.derivative_one, Polynomial.derivative_ofNat,
      Polynomial.derivative_X, Nat.cast_one, Int.reduceAdd, pow_one, map_ofNat]
    ring
  set U1_e : ℤ[X] × ℤ[X] × ℤ[X] := (franelA * dDen, 2 * franelA * den_e, 0)
  set dU1_e : ℤ[X] × ℤ[X] × ℤ[X] :=
    (dA * dDen + 2 * franelA * (d₂ : ℤ[X]), 2 * (dA * den_e + franelA * dDen), 0)
  set ddU1_1 : ℤ[X] := ddA * dDen + 4 * dA * (d₂ : ℤ[X])
  set ddU1_2 : ℤ[X] := 2 * (ddA * den_e + 2 * dA * dDen + 2 * franelA * (d₂ : ℤ[X]))
  have hU1 : jetStep (den_e, 0, 0) = U1_e :=
    Prod.ext (by dsimp [jetStep, U1_e]; rw [hd_den, mul_zero, add_zero])
      (Prod.ext
        (by dsimp [jetStep, U1_e]; rw [Polynomial.derivative_zero]; ring)
        (by dsimp [jetStep, U1_e]; rw [Polynomial.derivative_zero]; ring))
  have hd_U1_1 : Polynomial.derivative U1_e.1 = dU1_e.1 := by
    dsimp [U1_e, dU1_e]; rw [Polynomial.derivative_mul, hd_A, hd_dDen]; ring
  have hd_U1_2 : Polynomial.derivative U1_e.2.1 = dU1_e.2.1 := by
    dsimp [U1_e, dU1_e]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_ofNat, hd_A, hd_den]; ring
  have hdd_U1_1 : Polynomial.derivative dU1_e.1 = ddU1_1 := by
    dsimp [dU1_e, ddU1_1]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      Polynomial.derivative_intCast, hd_A, hd_dA, hd_dDen]; ring
  have hdd_U1_2 : Polynomial.derivative dU1_e.2.1 = ddU1_2 := by
    dsimp [dU1_e, ddU1_2]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      hd_A, hd_dA, hd_den, hd_dDen]; ring
  set S1_e : ℤ[X] × ℤ[X] × ℤ[X] :=
    (franelA * dU1_e.1 + franelODEP0 * U1_e.2.1,
     franelA * (2 * U1_e.1 + dU1_e.2.1) + franelODEP1 * U1_e.2.1,
     franelA * U1_e.2.1)
  have hS1 : jetStep U1_e = S1_e := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      { dsimp [jetStep, S1_e]
        simp only [hd_U1_1, hd_U1_2, show U1_e.2.2 = 0 from rfl, Polynomial.derivative_zero,
          mul_zero, add_zero] }
  set dS1_e : ℤ[X] × ℤ[X] × ℤ[X] :=
    (dA * dU1_e.1 + franelA * ddU1_1 + 8 * U1_e.2.1 + franelODEP0 * dU1_e.2.1,
     dA * (2 * U1_e.1 + dU1_e.2.1) + franelA * (2 * dU1_e.1 + ddU1_2) +
       (48 * Polynomial.X + 14) * U1_e.2.1 + franelODEP1 * dU1_e.2.1,
     dA * U1_e.2.1 + franelA * dU1_e.2.1)
  have hd_S1_1 : Polynomial.derivative S1_e.1 = dS1_e.1 := by
    dsimp [S1_e, dS1_e]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, hd_A, hdd_U1_1, hd_P0,
      hd_U1_2]; ring
  have hd_S1_2 : Polynomial.derivative S1_e.2.1 = dS1_e.2.1 := by
    dsimp [S1_e, dS1_e]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      hd_A, hd_U1_1, hdd_U1_2, hd_P1, hd_U1_2]; ring
  have hd_S1_3 : Polynomial.derivative S1_e.2.2 = dS1_e.2.2 := by
    dsimp [S1_e, dS1_e]; rw [Polynomial.derivative_mul, hd_A, hd_U1_2]
  set U2_e := jetSub (jetScale B_e S1_e) (jetScale (franelA * dB_e) U1_e)
  set dU2_e := jetSub (jetAdd (jetScale dB_e S1_e) (jetScale B_e dS1_e))
    (jetAdd (jetScale (dA * dB_e + franelA * ddB_e) U1_e) (jetScale (franelA * dB_e) dU1_e))
  have hd_U2_1 : Polynomial.derivative U2_e.1 = dU2_e.1 := by
    dsimp [U2_e, dU2_e, jetSub, jetAdd, jetScale]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, hd_B, hd_S1_1, hd_A, hd_dB,
      hd_U1_1]
  have hd_U2_2 : Polynomial.derivative U2_e.2.1 = dU2_e.2.1 := by
    dsimp [U2_e, dU2_e, jetSub, jetAdd, jetScale]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, hd_B, hd_S1_2, hd_A, hd_dB,
      hd_U1_2]
  have hd_U2_3 : Polynomial.derivative U2_e.2.2 = dU2_e.2.2 := by
    dsimp [U2_e, dU2_e, jetSub, jetAdd, jetScale]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, hd_B, hd_S1_3,
      show U1_e.2.2 = 0 from rfl, show dU1_e.2.2 = 0 from rfl, Polynomial.derivative_zero,
      mul_zero]
    ring
  set S2_e : ℤ[X] × ℤ[X] × ℤ[X] :=
    (franelA * dU2_e.1 + franelODEP0 * U2_e.2.1,
     franelA * (2 * U2_e.1 + dU2_e.2.1) + franelODEP1 * U2_e.2.1 + 2 * franelODEP0 * U2_e.2.2,
     franelA * (U2_e.2.1 + dU2_e.2.2) + 2 * franelODEP1 * U2_e.2.2)
  have hS2 : jetStep U2_e = S2_e :=
    Prod.ext (by dsimp [jetStep, S2_e]; rw [hd_U2_1])
      (Prod.ext (by dsimp [jetStep, S2_e]; rw [hd_U2_2])
        (by dsimp [jetStep, S2_e]; rw [hd_U2_3]))
  dsimp only
  rw [hB_eq, hd_B, hU1, hS1, show jetSub (jetScale B_e S1_e) (jetScale (franelA * dB_e) U1_e) =
    U2_e from rfl, hS2, hC c3, hC c2, hC c1, hC c0, hC e2]
  rw [← hexp]
  dsimp [eulerJetExplicit, U2_e, dU2_e, S2_e, S1_e, dS1_e, U1_e, dU1_e, ddU1_1, ddU1_2,
    B_e, dB_e, ddB_e, dNum, dDen, num_e, den_e, dA, ddA, franelA]
  rw [franelODEP1_def, franelODEP0_def]

/-- Exact formal power-series relation `f_α(X(1 - 8X) / (1 + X)) = (1 + X) h(X)^2` over `ℤ`. -/
theorem aperySeriesZ_subst :
    aperySeriesZ.subst aperySubstZ = (1 + PowerSeries.X) * franelSeriesZ ^ 2 := by
  have h := subst_eq_rho_mul_franelSeriesZ_sq
    (num_t := Polynomial.X * (1 - 8 * Polynomial.X))
    (den_t := 1 + Polynomial.X) (ρ := 1 + Polynomial.X)
    (c3 := -34) (c2 := -51) (c1 := -27) (c0 := -5) (d2 := 1)
    (by rw [franelA]; ring) (by simp) (by simp)
    (by
      have heq : (Polynomial.X * (1 - 8 * Polynomial.X) : ℤ[X]) =
          Polynomial.X - 8 * Polynomial.X ^ 2 := by ring
      rw [heq]; simp)
    (by simp) constantCoeff_aperySeriesZ aperySeriesZ_eulerODE
    (eulerJet_eq_of_quad (n₂ := -8) (d₁ := 1) (d₂ := 0)
      (by rw [map_neg, map_ofNat]; ring) (by rw [map_one, map_zero]; ring)
      (Prod.ext (by dsimp [eulerJetExplicit, jetAdd, jetSub, jetScale]; push_cast; ring)
        (Prod.ext (by dsimp [eulerJetExplicit, jetAdd, jetSub, jetScale]; push_cast; ring)
          (by dsimp [eulerJetExplicit, jetAdd, jetSub, jetScale]; push_cast; ring))))
  have hρ : ((1 + Polynomial.X : ℤ[X]) : ℤ⟦X⟧) = 1 + PowerSeries.X := by
    change Polynomial.coeToPowerSeries.ringHom (1 + Polynomial.X) = _
    rw [map_add, map_one, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rwa [← aperySubstZ_def, hρ] at h

/-- Exact formal power-series relation `f_δ(X(1 + X) / (1 - 8X)) = (1 - 8X) h(X)^2` over `ℤ`. -/
theorem dombSeriesZ_subst :
    dombSeriesZ.subst dombSubstZ = (1 - 8 * PowerSeries.X) * franelSeriesZ ^ 2 := by
  have h := subst_eq_rho_mul_franelSeriesZ_sq
    (num_t := Polynomial.X * (1 + Polynomial.X))
    (den_t := 1 - 8 * Polynomial.X) (ρ := 1 - 8 * Polynomial.X)
    (c3 := 20) (c2 := 30) (c1 := 18) (c0 := 4) (d2 := 64)
    rfl (by simp) (by simp)
    (by
      have heq : (Polynomial.X * (1 + Polynomial.X) : ℤ[X]) =
          Polynomial.X + Polynomial.X ^ 2 := by ring
      rw [heq]; simp)
    (by simp) constantCoeff_dombSeriesZ dombSeriesZ_eulerODE
    (eulerJet_eq_of_quad (n₂ := 1) (d₁ := -8) (d₂ := 0)
      (by rw [map_one]; ring) (by rw [map_neg, map_ofNat, map_zero]; ring)
      (Prod.ext (by dsimp [eulerJetExplicit, jetAdd, jetSub, jetScale]; push_cast; ring)
        (Prod.ext (by dsimp [eulerJetExplicit, jetAdd, jetSub, jetScale]; push_cast; ring)
          (by dsimp [eulerJetExplicit, jetAdd, jetSub, jetScale]; push_cast; ring))))
  have hρ : ((1 - 8 * Polynomial.X : ℤ[X]) : ℤ⟦X⟧) = 1 - 8 * PowerSeries.X := by
    change Polynomial.coeToPowerSeries.ringHom (1 - 8 * Polynomial.X : ℤ[X]) = _
    rw [map_sub, map_one, map_mul, map_ofNat, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X]
  rwa [← dombSubstZ_def, hρ] at h

/-- Exact formal power-series relation `f_ξ(X / ((1 + X)(1 - 8X))) = (1 + X)(1 - 8X) h(X)^2`
over `ℤ`. -/
theorem azSeriesZ_subst :
    azSeriesZ.subst azSubstZ =
      (1 + PowerSeries.X) * (1 - 8 * PowerSeries.X) * franelSeriesZ ^ 2 := by
  have h := subst_eq_rho_mul_franelSeriesZ_sq
    (num_t := Polynomial.X)
    (den_t := (1 + Polynomial.X) * (1 - 8 * Polynomial.X))
    (ρ := (1 + Polynomial.X) * (1 - 8 * Polynomial.X))
    (c3 := 14) (c2 := 21) (c1 := 13) (c0 := 3) (d2 := 81)
    (by rw [franelA]; ring) (by rw [Polynomial.mul_coeff_zero]; simp) (by simp) (by simp)
    (by rw [Polynomial.mul_coeff_zero]; simp) constantCoeff_azSeriesZ azSeriesZ_eulerODE
    (eulerJet_eq_of_quad (n₂ := 0) (d₁ := -7) (d₂ := -8)
      (by rw [map_zero]; ring) (by rw [map_neg, map_ofNat, map_neg, map_ofNat]; ring)
      (Prod.ext (by dsimp [eulerJetExplicit, jetAdd, jetSub, jetScale]; push_cast; ring)
        (Prod.ext (by dsimp [eulerJetExplicit, jetAdd, jetSub, jetScale]; push_cast; ring)
          (by dsimp [eulerJetExplicit, jetAdd, jetSub, jetScale]; push_cast; ring))))
  have hρ : (((1 + Polynomial.X) * (1 - 8 * Polynomial.X) : ℤ[X]) : ℤ⟦X⟧) =
      (1 + PowerSeries.X) * (1 - 8 * PowerSeries.X) := by
    change Polynomial.coeToPowerSeries.ringHom ((1 + Polynomial.X) * (1 - 8 * Polynomial.X)) = _
    rw [map_mul, map_add, map_sub, map_one, map_mul, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rwa [← azSubstZ_def, hρ] at h

/-- Modulo-`p` formal Apéry substitution `t(X) ∈ (ZMod p)⟦X⟧`. -/
noncomputable def aperySubst (p : ℕ) : (ZMod p)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod p)) aperySubstZ

/-- Definitional unfolding of `aperySubst`. -/
theorem aperySubst_def (p : ℕ) :
    aperySubst p = PowerSeries.map (Int.castRingHom (ZMod p)) aperySubstZ := by rfl

/-- Modulo-`p` formal Domb substitution `t_δ(X) ∈ (ZMod p)⟦X⟧`. -/
noncomputable def dombSubst (p : ℕ) : (ZMod p)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod p)) dombSubstZ

/-- Definitional unfolding of `dombSubst`. -/
theorem dombSubst_def (p : ℕ) :
    dombSubst p = PowerSeries.map (Int.castRingHom (ZMod p)) dombSubstZ := by rfl

/-- Modulo-`p` formal Almkvist–Zudilin substitution `t_ξ(X) ∈ (ZMod p)⟦X⟧`. -/
noncomputable def azSubst (p : ℕ) : (ZMod p)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod p)) azSubstZ

/-- Definitional unfolding of `azSubst`. -/
theorem azSubst_def (p : ℕ) :
    azSubst p = PowerSeries.map (Int.castRingHom (ZMod p)) azSubstZ := by rfl

private theorem substZ_props {num_t den_t : ℤ[X]} (hden0 : den_t.coeff 0 = 1)
    (hnum0 : num_t.coeff 0 = 0) (hnum1 : num_t.coeff 1 = 1) :
    let t := (num_t : ℤ⟦X⟧) * PowerSeries.invOfUnit (den_t : ℤ⟦X⟧) 1
    PowerSeries.constantCoeff t = 0 ∧ PowerSeries.coeff 1 t = 1 ∧
      (den_t : ℤ⟦X⟧) * t = (num_t : ℤ⟦X⟧) := by
  intro t
  have hden_cc : PowerSeries.constantCoeff (den_t : ℤ⟦X⟧) = (1 : ℤˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, hden0]
    rfl
  have hden_inv : (den_t : ℤ⟦X⟧) * PowerSeries.invOfUnit (den_t : ℤ⟦X⟧) 1 = 1 :=
    PowerSeries.mul_invOfUnit (den_t : ℤ⟦X⟧) 1 hden_cc
  have hinv_cc : PowerSeries.constantCoeff (PowerSeries.invOfUnit (den_t : ℤ⟦X⟧) 1) = 1 := by
    simp
  refine ⟨?_, ?_, ?_⟩
  · dsimp [t]
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, hnum0, zero_mul]
  · dsimp [t]
    rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
    simp [Polynomial.coeff_coe, hnum0, hnum1, PowerSeries.coeff_zero_eq_constantCoeff, hinv_cc]
  · dsimp [t]
    rw [← mul_assoc, mul_comm (den_t : ℤ⟦X⟧) (num_t : ℤ⟦X⟧), mul_assoc, hden_inv, mul_one]

private theorem map_intCast_coe_poly (p : ℕ) (P : ℤ[X]) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (P : ℤ⟦X⟧) =
      ((P.map (Int.castRingHom (ZMod p)) : (ZMod p)[X]) : (ZMod p)⟦X⟧) := by
  ext n
  rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]

/-- Constant coefficient, linear coefficient, and clearing relation for `aperySubst p`. -/
theorem aperySubst_spec (p : ℕ) :
    PowerSeries.constantCoeff (aperySubst p) = 0 ∧ PowerSeries.coeff 1 (aperySubst p) = 1 ∧
      ((1 + Polynomial.X : (ZMod p)[X]) : (ZMod p)⟦X⟧) * aperySubst p =
        ((Polynomial.X * (1 - 8 * Polynomial.X) : (ZMod p)[X]) : (ZMod p)⟦X⟧) := by
  have hp := substZ_props (num_t := Polynomial.X * (1 - 8 * Polynomial.X))
    (den_t := 1 + Polynomial.X) (by simp) (by simp)
    (by
      have heq : (Polynomial.X * (1 - 8 * Polynomial.X) : ℤ[X]) =
          Polynomial.X - 8 * Polynomial.X ^ 2 := by ring
      rw [heq]; simp)
  rw [← aperySubstZ_def] at hp
  refine ⟨?_, ?_, ?_⟩
  · rw [aperySubst_def, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hp.1, map_zero]
  · rw [aperySubst_def, PowerSeries.coeff_map, hp.2.1, map_one]
  · have hm := congrArg (PowerSeries.map (Int.castRingHom (ZMod p))) hp.2.2
    rw [map_mul, ← aperySubst_def, map_intCast_coe_poly, map_intCast_coe_poly] at hm
    simpa [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_ofNat] using hm

/-- Constant coefficient, linear coefficient, and clearing relation for `dombSubst p`. -/
theorem dombSubst_spec (p : ℕ) :
    PowerSeries.constantCoeff (dombSubst p) = 0 ∧ PowerSeries.coeff 1 (dombSubst p) = 1 ∧
      ((1 - 8 * Polynomial.X : (ZMod p)[X]) : (ZMod p)⟦X⟧) * dombSubst p =
        ((Polynomial.X * (1 + Polynomial.X) : (ZMod p)[X]) : (ZMod p)⟦X⟧) := by
  have hp := substZ_props (num_t := Polynomial.X * (1 + Polynomial.X))
    (den_t := 1 - 8 * Polynomial.X) (by simp) (by simp)
    (by
      have heq : (Polynomial.X * (1 + Polynomial.X) : ℤ[X]) =
          Polynomial.X + Polynomial.X ^ 2 := by ring
      rw [heq]; simp)
  rw [← dombSubstZ_def] at hp
  refine ⟨?_, ?_, ?_⟩
  · rw [dombSubst_def, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hp.1, map_zero]
  · rw [dombSubst_def, PowerSeries.coeff_map, hp.2.1, map_one]
  · have hm := congrArg (PowerSeries.map (Int.castRingHom (ZMod p))) hp.2.2
    rw [map_mul, ← dombSubst_def, map_intCast_coe_poly, map_intCast_coe_poly] at hm
    simpa [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_ofNat] using hm

/-- Constant coefficient, linear coefficient, and clearing relation for `azSubst p`. -/
theorem azSubst_spec (p : ℕ) :
    PowerSeries.constantCoeff (azSubst p) = 0 ∧ PowerSeries.coeff 1 (azSubst p) = 1 ∧
      (((1 + Polynomial.X) * (1 - 8 * Polynomial.X) : (ZMod p)[X]) : (ZMod p)⟦X⟧) * azSubst p =
        ((Polynomial.X : (ZMod p)[X]) : (ZMod p)⟦X⟧) := by
  have hp := substZ_props (num_t := Polynomial.X)
    (den_t := (1 + Polynomial.X) * (1 - 8 * Polynomial.X))
    (by rw [Polynomial.mul_coeff_zero]; simp) (by simp) (by simp)
  rw [← azSubstZ_def] at hp
  refine ⟨?_, ?_, ?_⟩
  · rw [azSubst_def, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hp.1, map_zero]
  · rw [azSubst_def, PowerSeries.coeff_map, hp.2.1, map_one]
  · have hm := congrArg (PowerSeries.map (Int.castRingHom (ZMod p))) hp.2.2
    rw [map_mul, ← azSubst_def, map_intCast_coe_poly, map_intCast_coe_poly] at hm
    simpa [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_ofNat] using hm

/-- Modulo-`p` Apéry series substitution `(aperySeries p).subst (aperySubst p) =
(1 + X) * franelSeries p ^ 2`. -/
theorem aperySeries_subst (p : ℕ) :
    (aperySeries p).subst (aperySubst p) =
      ((1 + Polynomial.X : (ZMod p)[X]) : (ZMod p)⟦X⟧) * franelSeries p ^ 2 := by
  let φ := Int.castRingHom (ZMod p)
  have htZ : PowerSeries.HasSubst aperySubstZ := by
    have hp := substZ_props (num_t := Polynomial.X * (1 - 8 * Polynomial.X))
      (den_t := 1 + Polynomial.X) (by simp) (by simp)
      (by
        have heq : (Polynomial.X * (1 - 8 * Polynomial.X) : ℤ[X]) =
            Polynomial.X - 8 * Polynomial.X ^ 2 := by ring
        rw [heq]; simp)
    rw [← aperySubstZ_def] at hp
    exact PowerSeries.HasSubst.of_constantCoeff_zero' hp.1
  have hm := congrArg (PowerSeries.map φ) aperySeriesZ_subst
  have hsub : PowerSeries.map φ (aperySeriesZ.subst aperySubstZ) =
      (aperySeriesZ.map φ).subst (aperySubstZ.map φ) :=
    PowerSeries.map_subst (h := φ) htZ aperySeriesZ
  rw [hsub, map_mul, map_pow] at hm
  rw [aperySeries_def, aperySubst_def, franelSeries_def, hm]
  congr 1
  have h1 : (1 + PowerSeries.X : ℤ⟦X⟧) = ((1 + Polynomial.X : ℤ[X]) : ℤ⟦X⟧) := by
    change _ = Polynomial.coeToPowerSeries.ringHom (1 + Polynomial.X)
    rw [map_add, map_one, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [h1, map_intCast_coe_poly]
  simp [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X]

/-- Modulo-`p` Domb series substitution `(dombSeries p).subst (dombSubst p) =
(1 - 8X) * franelSeries p ^ 2`. -/
theorem dombSeries_subst (p : ℕ) :
    (dombSeries p).subst (dombSubst p) =
      ((1 - 8 * Polynomial.X : (ZMod p)[X]) : (ZMod p)⟦X⟧) * franelSeries p ^ 2 := by
  let φ := Int.castRingHom (ZMod p)
  have htZ : PowerSeries.HasSubst dombSubstZ := by
    have hp := substZ_props (num_t := Polynomial.X * (1 + Polynomial.X))
      (den_t := 1 - 8 * Polynomial.X) (by simp) (by simp)
      (by
        have heq : (Polynomial.X * (1 + Polynomial.X) : ℤ[X]) =
            Polynomial.X + Polynomial.X ^ 2 := by ring
        rw [heq]; simp)
    rw [← dombSubstZ_def] at hp
    exact PowerSeries.HasSubst.of_constantCoeff_zero' hp.1
  have hm := congrArg (PowerSeries.map φ) dombSeriesZ_subst
  have hsub : PowerSeries.map φ (dombSeriesZ.subst dombSubstZ) =
      (dombSeriesZ.map φ).subst (dombSubstZ.map φ) :=
    PowerSeries.map_subst (h := φ) htZ dombSeriesZ
  rw [hsub, map_mul, map_pow] at hm
  rw [dombSeries_def, dombSubst_def, franelSeries_def, hm]
  congr 1
  have h1 : (1 - 8 * PowerSeries.X : ℤ⟦X⟧) = ((1 - 8 * Polynomial.X : ℤ[X]) : ℤ⟦X⟧) := by
    change _ = Polynomial.coeToPowerSeries.ringHom (1 - 8 * Polynomial.X : ℤ[X])
    rw [map_sub, map_one, map_mul, map_ofNat, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X]
  rw [h1, map_intCast_coe_poly]
  simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_ofNat,
    Polynomial.map_X]

/-- Modulo-`p` Almkvist–Zudilin series substitution `(azSeries p).subst (azSubst p) =
(1 + X)(1 - 8X) * franelSeries p ^ 2`. -/
theorem azSeries_subst (p : ℕ) :
    (azSeries p).subst (azSubst p) =
      (((1 + Polynomial.X) * (1 - 8 * Polynomial.X) : (ZMod p)[X]) : (ZMod p)⟦X⟧) *
        franelSeries p ^ 2 := by
  let φ := Int.castRingHom (ZMod p)
  have htZ : PowerSeries.HasSubst azSubstZ := by
    have hp := substZ_props (num_t := Polynomial.X)
      (den_t := (1 + Polynomial.X) * (1 - 8 * Polynomial.X))
      (by rw [Polynomial.mul_coeff_zero]; simp) (by simp) (by simp)
    rw [← azSubstZ_def] at hp
    exact PowerSeries.HasSubst.of_constantCoeff_zero' hp.1
  have hm := congrArg (PowerSeries.map φ) azSeriesZ_subst
  have hsub : PowerSeries.map φ (azSeriesZ.subst azSubstZ) =
      (azSeriesZ.map φ).subst (azSubstZ.map φ) :=
    PowerSeries.map_subst (h := φ) htZ azSeriesZ
  rw [hsub, map_mul, map_pow] at hm
  rw [azSeries_def, azSubst_def, franelSeries_def, hm]
  congr 1
  have h1 : ((1 + PowerSeries.X) * (1 - 8 * PowerSeries.X) : ℤ⟦X⟧) =
      (((1 + Polynomial.X) * (1 - 8 * Polynomial.X) : ℤ[X]) : ℤ⟦X⟧) := by
    change _ = Polynomial.coeToPowerSeries.ringHom ((1 + Polynomial.X) * (1 - 8 * Polynomial.X))
    rw [map_mul, map_add, map_sub, map_one, map_mul, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [h1, map_intCast_coe_poly]
  simp [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_ofNat, Polynomial.map_X]

end EulerODEAndSubstitutions

end Papers.arxiv_2510_23298
