module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlong Tang, Guoce Xin, "Meeting a
   Challenge raised by Ekhad and Zeilberger related to Stern's Triangle", arXiv:2506.13375,
   https://arxiv.org/abs/2506.13375. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2506_13375.QuadraticSeries

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Second-Order Differential Equation and 14th-Order P-Recurrence for $U_j(t)$

This module formalizes the Laurent-series differential calculus for the quadratic generating
series $X(t)$, the discriminant square root $S(t)$, and the partial-fraction component $U_j(t)$,
derives the second-order linear differential equation
$f_0(t, j) U_j(t) + f_1(t) U_j'(t) + f_2(t) U_j''(t) = 0$, extracts the exact 14th-order
P-recurrence for $u_{j, k} = [t^k] U_j(t)$, and proves uniqueness from the initial conditions
for all $j \le 0$, proved in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2506.13375».derivative_laurentT`,
  `Papers.«arxiv-2506.13375».derivative_laurentA`,
  `Papers.«arxiv-2506.13375».derivative_laurentB`,
  `Papers.«arxiv-2506.13375».derivative_laurentDelta`,
  `Papers.«arxiv-2506.13375».derivative_laurentX`,
  `Papers.«arxiv-2506.13375».derivative_seriesS_inv`: formal Laurent derivatives of $t$, $A(t)$,
  $B(t)$, $\Delta(t)$, $X(t)$, and $S(t)^{-1}$.
* `Papers.«arxiv-2506.13375».polyF0_j2`, `Papers.«arxiv-2506.13375».polyF0_c`,
  `Papers.«arxiv-2506.13375».polyF0`, `Papers.«arxiv-2506.13375».polyF1`,
  `Papers.«arxiv-2506.13375».polyF2`, `Papers.«arxiv-2506.13375».odeCoeffF0`,
  `Papers.«arxiv-2506.13375».odeCoeffF1`, `Papers.«arxiv-2506.13375».odeCoeffF2`,
  `Papers.«arxiv-2506.13375».seriesU_ode`: differential-equation coefficient polynomials and the
  second-order linear ODE satisfied by $U_j(t)$ for every $j \in \mathbb{Z}$.
* `Papers.«arxiv-2506.13375».pRecCoeff`, `Papers.«arxiv-2506.13375».pRecCoeff_zero_eq`,
  `Papers.«arxiv-2506.13375».pRecCoeff_one_eq`,
  `Papers.«arxiv-2506.13375».pRecCoeff_fourteen_eq`,
  `Papers.«arxiv-2506.13375».uCoeff_recurrence`,
  `Papers.«arxiv-2506.13375».pRecCoeff_zero_ne_zero`,
  `Papers.«arxiv-2506.13375».uCoeff_init_vanish`,
  `Papers.«arxiv-2506.13375».uCoeff_unique_of_recurrence`: the 14th-order P-recurrence for
  $u_{j, k}$, nonvanishing of its leading coefficient for $j \le 0$ and $k > -j - 1$, initial
  vanishing, uniqueness of solutions from initial data, and explicit values $u_{0, 0} = 2$ and
  $u_{0, 1} = 31 / 4$.

## Source correspondence

* Section 4.2 (`stern_s_triangle6.tex`, lines 482-499): `derivative_laurentT`,
  `derivative_laurentA`, `derivative_laurentB`, `derivative_laurentDelta`, `derivative_laurentX`,
  `derivative_seriesS_inv`, `polyF0_j2`, `polyF0_c`, `polyF0`, `polyF1`, `polyF2`, `odeCoeffF0`,
  `odeCoeffF1`, `odeCoeffF2`, `seriesU_ode`.
* Section 4.2 (`stern_s_triangle6.tex`, lines 500-510): `pRecCoeff`, `pRecCoeff_zero_eq`,
  `pRecCoeff_one_eq`, `pRecCoeff_fourteen_eq`, `uCoeff_recurrence`, `pRecCoeff_zero_ne_zero`,
  `uCoeff_init_vanish`, `uCoeff_unique_of_recurrence`, `uCoeff_zero_zero`, `uCoeff_zero_one`.

-/

public section

namespace Papers.arxiv_2506_13375

/-! ### Laurent-series polynomial embedding and derivative rules -/

private noncomputable def polyToLaurent : Polynomial ℚ →+* LaurentSeries ℚ where
  toFun p := ((p : PowerSeries ℚ) : LaurentSeries ℚ)
  map_one' := by simp
  map_mul' p q := by simp [Polynomial.coe_mul, PowerSeries.coe_mul]
  map_zero' := by simp
  map_add' p q := by simp [Polynomial.coe_add, PowerSeries.coe_add]

private lemma polyToLaurent_apply (p : Polynomial ℚ) :
    polyToLaurent p = ((p : PowerSeries ℚ) : LaurentSeries ℚ) := rfl

private lemma polyToLaurent_X : polyToLaurent Polynomial.X = laurentT := by
  rw [polyToLaurent_apply, Polynomial.coe_X, PowerSeries.coe_X, laurentT_def]

private lemma polyToLaurent_C (q : ℚ) :
    polyToLaurent (Polynomial.C q) = (q : LaurentSeries ℚ) := by
  rw [polyToLaurent_apply, Polynomial.coe_C, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
    ← Rat.cast_id q, HahnSeries.single_zero_ratCast, Rat.cast_id]

private lemma ratCast_mul_eq_smul (q : ℚ) (f : LaurentSeries ℚ) :
    (q : LaurentSeries ℚ) * f = q • f := by
  rw [← HahnSeries.single_zero_ratCast (Γ := ℤ) (R := ℚ) q, Rat.cast_id,
    ← HahnSeries.C_apply, HahnSeries.C_mul_eq_smul]

private lemma derivative_ratCast_mul (q : ℚ) (f : LaurentSeries ℚ) :
    _root_.LaurentSeries.derivative ℚ ((q : LaurentSeries ℚ) * f) =
      (q : LaurentSeries ℚ) * _root_.LaurentSeries.derivative ℚ f := by
  rw [ratCast_mul_eq_smul, ratCast_mul_eq_smul, map_smul]

private lemma derivative_coe_poly (p : Polynomial ℚ) :
    _root_.LaurentSeries.derivative ℚ ((p : PowerSeries ℚ) : LaurentSeries ℚ) =
      ((Polynomial.derivative p : PowerSeries ℚ) : LaurentSeries ℚ) := by
  rw [← PowerSeries.coe_derivative]
  congr 1
  ext n
  rw [PowerSeries.coeff_derivative, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_derivative]

private lemma derivative_polyToLaurent (p : Polynomial ℚ) :
    _root_.LaurentSeries.derivative ℚ (polyToLaurent p) =
      polyToLaurent (Polynomial.derivative p) :=
  derivative_coe_poly p

/-- Formal derivative of the indeterminate $t$ equals $1$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem derivative_laurentT : _root_.LaurentSeries.derivative ℚ laurentT = 1 := by
  rw [← polyToLaurent_X, derivative_polyToLaurent, Polynomial.derivative_X, map_one]

/-- Formal derivative of $A(t) = t^3 - 3 t^2 + t$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem derivative_laurentA :
    _root_.LaurentSeries.derivative ℚ laurentA = 3 * laurentT ^ 2 - 6 * laurentT + 1 := by
  have hA : laurentA = polyToLaurent (Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + Polynomial.X) := by
    rw [laurentA_eq]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, polyToLaurent_X]
  have hd : Polynomial.derivative
      (Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + Polynomial.X : Polynomial ℚ) =
      3 * Polynomial.X ^ 2 - 6 * Polynomial.X + 1 := by
    simp only [map_add, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_ofNat, map_natCast]
    ring
  rw [hA, derivative_polyToLaurent, hd]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, polyToLaurent_X]

/-- Formal derivative of $B(t) = 2 t^3 - 6 t^2 + 5 t - 1$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem derivative_laurentB :
    _root_.LaurentSeries.derivative ℚ laurentB = 6 * laurentT ^ 2 - 12 * laurentT + 5 := by
  have hB : laurentB =
      polyToLaurent (2 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + 5 * Polynomial.X - 1) := by
    rw [laurentB_eq]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, polyToLaurent_X]
  have hd : Polynomial.derivative
      (2 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + 5 * Polynomial.X - 1 : Polynomial ℚ) =
      6 * Polynomial.X ^ 2 - 12 * Polynomial.X + 5 := by
    simp only [map_add, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_ofNat,
      map_natCast]
    ring
  rw [hB, derivative_polyToLaurent, hd]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, polyToLaurent_X]

/-- Formal derivative of $\Delta(t) = 12 t^4 - 40 t^3 + 33 t^2 - 10 t + 1$
in $\mathbb{Q}(\!(t)\!)$. -/
theorem derivative_laurentDelta :
    _root_.LaurentSeries.derivative ℚ laurentDelta =
      48 * laurentT ^ 3 - 120 * laurentT ^ 2 + 66 * laurentT - 10 := by
  have hD : laurentDelta = polyToLaurent (12 * Polynomial.X ^ 4 - 40 * Polynomial.X ^ 3 +
      33 * Polynomial.X ^ 2 - 10 * Polynomial.X + 1) := by
    rw [laurentDelta_eq]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, polyToLaurent_X]
  have hd : Polynomial.derivative
      (12 * Polynomial.X ^ 4 - 40 * Polynomial.X ^ 3 + 33 * Polynomial.X ^ 2 -
        10 * Polynomial.X + 1 : Polynomial ℚ) =
      48 * Polynomial.X ^ 3 - 120 * Polynomial.X ^ 2 + 66 * Polynomial.X - 10 := by
    simp only [map_add, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_ofNat,
      map_natCast]
    ring
  rw [hD, derivative_polyToLaurent, hd]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, polyToLaurent_X]

private lemma derivative_one_laurent :
    _root_.LaurentSeries.derivative ℚ (1 : LaurentSeries ℚ) = 0 := by
  rw [← map_one polyToLaurent, derivative_polyToLaurent, Polynomial.derivative_one, map_zero]

private lemma derivative_zpow {f : LaurentSeries ℚ} (hf : f ≠ 0) (m : ℤ) :
    _root_.LaurentSeries.derivative ℚ (f ^ m) =
      (m : ℚ) • (f ^ (m - 1) * _root_.LaurentSeries.derivative ℚ f) := by
  have hnat : ∀ n : ℕ, _root_.LaurentSeries.derivative ℚ (f ^ n) =
      (n : ℚ) • (f ^ ((n : ℤ) - 1) * _root_.LaurentSeries.derivative ℚ f) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, derivative_one_laurent, Nat.cast_zero, zero_smul]
    | succ n ih =>
      have hpow : f ^ ((n : ℤ) - 1) * f = f ^ (n : ℤ) := by
        calc f ^ ((n : ℤ) - 1) * f
            = f ^ ((n : ℤ) - 1) * f ^ (1 : ℤ) := by rw [zpow_one]
          _ = f ^ ((n : ℤ) - 1 + 1) := (zpow_add₀ hf _ _).symm
          _ = f ^ (n : ℤ) := by congr 1; ring
      rw [pow_succ, LaurentSeries.derivative_mul, ih, smul_mul_assoc,
        mul_right_comm (f ^ ((n : ℤ) - 1)) (_root_.LaurentSeries.derivative ℚ f) f,
        hpow, zpow_natCast]
      have hsucc : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      rw [hsucc, zpow_natCast, Nat.cast_succ, add_smul, one_smul]
  cases m with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using hnat n
  | negSucc n =>
    rw [zpow_negSucc, LaurentSeries.derivative_inv, hnat (n + 1), sq,
      mul_smul_comm, ← neg_smul,
      show -(((n + 1 : ℕ) : ℚ)) = (Int.negSucc n : ℚ) by push_cast; ring]
    congr 1
    rw [← zpow_natCast f (n + 1), ← zpow_neg, ← mul_assoc, ← zpow_add₀ hf, ← zpow_add₀ hf]
    congr 1
    congr 1
    rw [Int.negSucc_eq]
    push_cast
    ring

/-- Formal derivative of the quadratic generating series $X(t)$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem derivative_laurentX :
    _root_.LaurentSeries.derivative ℚ laurentX =
      (6 * laurentT ^ 3 - 12 * laurentT ^ 2 + 6 * laurentT - 1) * laurentX /
        (laurentA * seriesS) := by
  have hden : laurentA * seriesS ≠ 0 := mul_ne_zero laurentA_ne_zero seriesS_ne_zero
  rw [eq_div_iff hden]
  have hD0 : _root_.LaurentSeries.derivative ℚ
      (laurentA * laurentX ^ 2 + laurentB * laurentX + laurentA) = 0 := by
    rw [laurentX_quad, map_zero]
  have hDexp : _root_.LaurentSeries.derivative ℚ
      (laurentA * laurentX ^ 2 + laurentB * laurentX + laurentA) =
      seriesS * _root_.LaurentSeries.derivative ℚ laurentX +
        (_root_.LaurentSeries.derivative ℚ laurentA * (laurentX ^ 2 + 1) +
          _root_.LaurentSeries.derivative ℚ laurentB * laurentX) := by
    simp only [map_add, LaurentSeries.derivative_mul, sq, seriesS_def]
    ring
  have hquad1 : laurentA * (laurentX ^ 2 + 1) = -laurentB * laurentX := by
    have hq := laurentX_quad
    linear_combination hq
  have hmulA : laurentA * (seriesS * _root_.LaurentSeries.derivative ℚ laurentX +
      (_root_.LaurentSeries.derivative ℚ laurentA * (laurentX ^ 2 + 1) +
        _root_.LaurentSeries.derivative ℚ laurentB * laurentX)) = 0 := by
    rw [← hDexp, hD0, mul_zero]
  have hlin : _root_.LaurentSeries.derivative ℚ laurentX * (laurentA * seriesS) =
      (_root_.LaurentSeries.derivative ℚ laurentA * laurentB -
        laurentA * _root_.LaurentSeries.derivative ℚ laurentB) * laurentX := by
    calc _root_.LaurentSeries.derivative ℚ laurentX * (laurentA * seriesS)
        = laurentA * (seriesS * _root_.LaurentSeries.derivative ℚ laurentX +
            (_root_.LaurentSeries.derivative ℚ laurentA * (laurentX ^ 2 + 1) +
              _root_.LaurentSeries.derivative ℚ laurentB * laurentX)) -
            _root_.LaurentSeries.derivative ℚ laurentA *
              (laurentA * (laurentX ^ 2 + 1) + laurentB * laurentX) +
            (_root_.LaurentSeries.derivative ℚ laurentA * laurentB -
              laurentA * _root_.LaurentSeries.derivative ℚ laurentB) * laurentX := by ring
      _ = (_root_.LaurentSeries.derivative ℚ laurentA * laurentB -
            laurentA * _root_.LaurentSeries.derivative ℚ laurentB) * laurentX := by
          rw [hmulA, hquad1]; ring
  rw [hlin, derivative_laurentA, derivative_laurentB, laurentA_eq, laurentB_eq]
  ring

private lemma two_laurent_ne_zero : (2 : LaurentSeries ℚ) ≠ 0 := by
  intro h
  have hc := congr_arg (fun f : LaurentSeries ℚ ↦ f.coeff 0) h
  rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := ℚ)) 2, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
  norm_num at hc

/-- Formal derivative of $S(t)^{-1}$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem derivative_seriesS_inv :
    _root_.LaurentSeries.derivative ℚ seriesS⁻¹ =
      -((24 * laurentT ^ 3 - 60 * laurentT ^ 2 + 33 * laurentT - 5) / laurentDelta) *
        seriesS⁻¹ := by
  have hSsq : _root_.LaurentSeries.derivative ℚ (seriesS ^ 2) =
      _root_.LaurentSeries.derivative ℚ laurentDelta := by
    rw [seriesS_sq]
  have h2S : 2 * seriesS * _root_.LaurentSeries.derivative ℚ seriesS =
      2 * (24 * laurentT ^ 3 - 60 * laurentT ^ 2 + 33 * laurentT - 5) := by
    calc 2 * seriesS * _root_.LaurentSeries.derivative ℚ seriesS
        = _root_.LaurentSeries.derivative ℚ (seriesS ^ 2) := by
          rw [sq, LaurentSeries.derivative_mul]; ring
      _ = _root_.LaurentSeries.derivative ℚ laurentDelta := hSsq
      _ = 2 * (24 * laurentT ^ 3 - 60 * laurentT ^ 2 + 33 * laurentT - 5) := by
          rw [derivative_laurentDelta]; ring
  have hDS : _root_.LaurentSeries.derivative ℚ seriesS =
      (24 * laurentT ^ 3 - 60 * laurentT ^ 2 + 33 * laurentT - 5) / seriesS := by
    rw [eq_div_iff seriesS_ne_zero]
    apply mul_left_cancel₀ two_laurent_ne_zero
    calc 2 * (_root_.LaurentSeries.derivative ℚ seriesS * seriesS)
        = 2 * seriesS * _root_.LaurentSeries.derivative ℚ seriesS := by ring
      _ = 2 * (24 * laurentT ^ 3 - 60 * laurentT ^ 2 + 33 * laurentT - 5) := h2S
  rw [LaurentSeries.derivative_inv, hDS, ← seriesS_sq]
  field_simp [seriesS_ne_zero]

/-! ### Differential equation polynomials and `seriesU_ode` -/

/-- The $j^2$-coefficient polynomial in $f_0(t, j)$ for the ODE satisfied by $U_j(t)$. -/
noncomputable def polyF0_j2 : Polynomial ℚ :=
  -216 * Polynomial.X ^ 12 + 1512 * Polynomial.X ^ 11 - 3672 * Polynomial.X ^ 10 +
    2052 * Polynomial.X ^ 9 + 7452 * Polynomial.X ^ 8 - 18576 * Polynomial.X ^ 7 +
    20934 * Polynomial.X ^ 6 - 14310 * Polynomial.X ^ 5 + 6390 * Polynomial.X ^ 4 -
    1889 * Polynomial.X ^ 3 + 359 * Polynomial.X ^ 2 - 40 * Polynomial.X + 2

/-- Definitional unfolding of `polyF0_j2`. -/
theorem polyF0_j2_def :
    polyF0_j2 =
      -216 * Polynomial.X ^ 12 + 1512 * Polynomial.X ^ 11 - 3672 * Polynomial.X ^ 10 +
        2052 * Polynomial.X ^ 9 + 7452 * Polynomial.X ^ 8 - 18576 * Polynomial.X ^ 7 +
        20934 * Polynomial.X ^ 6 - 14310 * Polynomial.X ^ 5 + 6390 * Polynomial.X ^ 4 -
        1889 * Polynomial.X ^ 3 + 359 * Polynomial.X ^ 2 - 40 * Polynomial.X + 2 := by rfl

/-- The $j$-independent part of $f_0(t, j)$ for the ODE satisfied by $U_j(t)$. -/
noncomputable def polyF0_c : Polynomial ℚ :=
  1440 * Polynomial.X ^ 14 - 17184 * Polynomial.X ^ 13 + 84990 * Polynomial.X ^ 12 -
    223404 * Polynomial.X ^ 11 + 325826 * Polynomial.X ^ 10 - 223518 * Polynomial.X ^ 9 -
    43256 * Polynomial.X ^ 8 + 228474 * Polynomial.X ^ 7 - 217807 * Polynomial.X ^ 6 +
    115826 * Polynomial.X ^ 5 - 38858 * Polynomial.X ^ 4 + 8326 * Polynomial.X ^ 3 -
    1087 * Polynomial.X ^ 2 + 76 * Polynomial.X - 2

/-- Definitional unfolding of `polyF0_c`. -/
theorem polyF0_c_def :
    polyF0_c =
      1440 * Polynomial.X ^ 14 - 17184 * Polynomial.X ^ 13 + 84990 * Polynomial.X ^ 12 -
        223404 * Polynomial.X ^ 11 + 325826 * Polynomial.X ^ 10 - 223518 * Polynomial.X ^ 9 -
        43256 * Polynomial.X ^ 8 + 228474 * Polynomial.X ^ 7 - 217807 * Polynomial.X ^ 6 +
        115826 * Polynomial.X ^ 5 - 38858 * Polynomial.X ^ 4 + 8326 * Polynomial.X ^ 3 -
        1087 * Polynomial.X ^ 2 + 76 * Polynomial.X - 2 := by rfl

/-- Zeroth-order ODE coefficient polynomial $f_0(t, j) = j^2 f_{0,2}(t) + f_{0,c}(t)$. -/
noncomputable def polyF0 (j : ℤ) : Polynomial ℚ :=
  Polynomial.C ((j : ℚ) ^ 2) * polyF0_j2 + polyF0_c

/-- Definitional unfolding of `polyF0`. -/
theorem polyF0_def :
    polyF0 = fun j : ℤ ↦ Polynomial.C ((j : ℚ) ^ 2) * polyF0_j2 + polyF0_c := by rfl

/-- Evaluation of `polyF0` at index $j \in \mathbb{Z}$. -/
theorem polyF0_apply (j : ℤ) :
    polyF0 j = Polynomial.C ((j : ℚ) ^ 2) * polyF0_j2 + polyF0_c := by rfl

/-- First-order ODE coefficient polynomial $f_1(t) \in \mathbb{Q}[t]$. -/
noncomputable def polyF1 : Polynomial ℚ :=
  720 * Polynomial.X ^ 15 - 8736 * Polynomial.X ^ 14 + 43218 * Polynomial.X ^ 13 -
    108906 * Polynomial.X ^ 12 + 131386 * Polynomial.X ^ 11 - 2654 * Polynomial.X ^ 10 -
    227554 * Polynomial.X ^ 9 + 356558 * Polynomial.X ^ 8 - 297431 * Polynomial.X ^ 7 +
    157649 * Polynomial.X ^ 6 - 55548 * Polynomial.X ^ 5 + 12981 * Polynomial.X ^ 4 -
    1929 * Polynomial.X ^ 3 + 164 * Polynomial.X ^ 2 - 6 * Polynomial.X

/-- Definitional unfolding of `polyF1`. -/
theorem polyF1_def :
    polyF1 =
      720 * Polynomial.X ^ 15 - 8736 * Polynomial.X ^ 14 + 43218 * Polynomial.X ^ 13 -
        108906 * Polynomial.X ^ 12 + 131386 * Polynomial.X ^ 11 - 2654 * Polynomial.X ^ 10 -
        227554 * Polynomial.X ^ 9 + 356558 * Polynomial.X ^ 8 - 297431 * Polynomial.X ^ 7 +
        157649 * Polynomial.X ^ 6 - 55548 * Polynomial.X ^ 5 + 12981 * Polynomial.X ^ 4 -
        1929 * Polynomial.X ^ 3 + 164 * Polynomial.X ^ 2 - 6 * Polynomial.X := by rfl

/-- Second-order ODE coefficient polynomial $f_2(t) \in \mathbb{Q}[t]$. -/
noncomputable def polyF2 : Polynomial ℚ :=
  72 * Polynomial.X ^ 16 - 888 * Polynomial.X ^ 15 + 4374 * Polynomial.X ^ 14 -
    10302 * Polynomial.X ^ 13 + 8086 * Polynomial.X ^ 12 + 16949 * Polynomial.X ^ 11 -
    56071 * Polynomial.X ^ 10 + 76528 * Polynomial.X ^ 9 - 63194 * Polynomial.X ^ 8 +
    34484 * Polynomial.X ^ 7 - 12758 * Polynomial.X ^ 6 + 3177 * Polynomial.X ^ 5 -
    511 * Polynomial.X ^ 4 + 48 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2

/-- Definitional unfolding of `polyF2`. -/
theorem polyF2_def :
    polyF2 =
      72 * Polynomial.X ^ 16 - 888 * Polynomial.X ^ 15 + 4374 * Polynomial.X ^ 14 -
        10302 * Polynomial.X ^ 13 + 8086 * Polynomial.X ^ 12 + 16949 * Polynomial.X ^ 11 -
        56071 * Polynomial.X ^ 10 + 76528 * Polynomial.X ^ 9 - 63194 * Polynomial.X ^ 8 +
        34484 * Polynomial.X ^ 7 - 12758 * Polynomial.X ^ 6 + 3177 * Polynomial.X ^ 5 -
        511 * Polynomial.X ^ 4 + 48 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 := by rfl

/-- Laurent-series embedding of `polyF0 j` in $\mathbb{Q}(\!(t)\!)$. -/
noncomputable def odeCoeffF0 (j : ℤ) : LaurentSeries ℚ :=
  ((polyF0 j : PowerSeries ℚ) : LaurentSeries ℚ)

/-- Definitional unfolding of `odeCoeffF0`. -/
theorem odeCoeffF0_def :
    odeCoeffF0 = fun j : ℤ ↦ ((polyF0 j : PowerSeries ℚ) : LaurentSeries ℚ) := by rfl

/-- Evaluation of `odeCoeffF0` at index $j \in \mathbb{Z}$. -/
theorem odeCoeffF0_apply (j : ℤ) :
    odeCoeffF0 j = ((polyF0 j : PowerSeries ℚ) : LaurentSeries ℚ) := by rfl

/-- Laurent-series embedding of `polyF1` in $\mathbb{Q}(\!(t)\!)$. -/
noncomputable def odeCoeffF1 : LaurentSeries ℚ :=
  ((polyF1 : PowerSeries ℚ) : LaurentSeries ℚ)

/-- Definitional unfolding of `odeCoeffF1`. -/
theorem odeCoeffF1_def : odeCoeffF1 = ((polyF1 : PowerSeries ℚ) : LaurentSeries ℚ) := by rfl

/-- Laurent-series embedding of `polyF2` in $\mathbb{Q}(\!(t)\!)$. -/
noncomputable def odeCoeffF2 : LaurentSeries ℚ :=
  ((polyF2 : PowerSeries ℚ) : LaurentSeries ℚ)

/-- Definitional unfolding of `odeCoeffF2`. -/
theorem odeCoeffF2_def : odeCoeffF2 = ((polyF2 : PowerSeries ℚ) : LaurentSeries ℚ) := by rfl

private noncomputable def pQ : Polynomial ℚ :=
  Polynomial.X ^ 2 - 3 * Polynomial.X + 1

private noncomputable def pC : Polynomial ℚ :=
  Polynomial.X ^ 3 - Polynomial.X ^ 2 - 4 * Polynomial.X + 2

private noncomputable def pKX : Polynomial ℚ :=
  6 * Polynomial.X ^ 3 - 12 * Polynomial.X ^ 2 + 6 * Polynomial.X - 1

private noncomputable def pKS : Polynomial ℚ :=
  24 * Polynomial.X ^ 3 - 60 * Polynomial.X ^ 2 + 33 * Polynomial.X - 5

private noncomputable def pDelta : Polynomial ℚ :=
  12 * Polynomial.X ^ 4 - 40 * Polynomial.X ^ 3 + 33 * Polynomial.X ^ 2 -
    10 * Polynomial.X + 1

private noncomputable def pB1Num : Polynomial ℚ :=
  48 * Polynomial.X ^ 9 - 356 * Polynomial.X ^ 8 + 859 * Polynomial.X ^ 7 -
    491 * Polynomial.X ^ 6 - 944 * Polynomial.X ^ 5 + 1542 * Polynomial.X ^ 4 -
    919 * Polynomial.X ^ 3 + 269 * Polynomial.X ^ 2 - 38 * Polynomial.X + 2

private noncomputable def pA2Num : Polynomial ℚ :=
  720 * Polynomial.X ^ 12 - 6576 * Polynomial.X ^ 11 + 22770 * Polynomial.X ^ 10 -
    34020 * Polynomial.X ^ 9 + 6556 * Polynomial.X ^ 8 + 51034 * Polynomial.X ^ 7 -
    81008 * Polynomial.X ^ 6 + 62500 * Polynomial.X ^ 5 - 28923 * Polynomial.X ^ 4 +
    8380 * Polynomial.X ^ 3 - 1485 * Polynomial.X ^ 2 + 146 * Polynomial.X - 6

private noncomputable def pB2J2Num : Polynomial ℚ :=
  432 * Polynomial.X ^ 16 - 4032 * Polynomial.X ^ 15 + 12852 * Polynomial.X ^ 14 -
    7344 * Polynomial.X ^ 13 - 52800 * Polynomial.X ^ 12 + 137796 * Polynomial.X ^ 11 -
    105300 * Polynomial.X ^ 10 - 105748 * Polynomial.X ^ 9 + 327821 * Polynomial.X ^ 8 -
    372600 * Polynomial.X ^ 7 + 257418 * Polynomial.X ^ 6 - 119548 * Polynomial.X ^ 5 +
    38349 * Polynomial.X ^ 4 - 8428 * Polynomial.X ^ 3 + 1216 * Polynomial.X ^ 2 -
    104 * Polynomial.X + 4

private noncomputable def pB2CNum : Polynomial ℚ :=
  2880 * Polynomial.X ^ 18 - 42720 * Polynomial.X ^ 17 + 262188 * Polynomial.X ^ 16 -
    834840 * Polynomial.X ^ 15 + 1326860 * Polynomial.X ^ 14 - 359088 * Polynomial.X ^ 13 -
    2325092 * Polynomial.X ^ 12 + 3652270 * Polynomial.X ^ 11 - 686410 * Polynomial.X ^ 10 -
    4289906 * Polynomial.X ^ 9 + 6596220 * Polynomial.X ^ 8 - 5237682 * Polynomial.X ^ 7 +
    2683278 * Polynomial.X ^ 6 - 942074 * Polynomial.X ^ 5 + 229752 * Polynomial.X ^ 4 -
    38368 * Polynomial.X ^ 3 + 4196 * Polynomial.X ^ 2 - 272 * Polynomial.X + 8

private lemma polyToLaurent_pQ :
    polyToLaurent pQ = laurentT ^ 2 - 3 * laurentT + 1 := by
  rw [pQ]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, polyToLaurent_X]

private lemma polyToLaurent_pC :
    polyToLaurent pC = laurentT ^ 3 - laurentT ^ 2 - 4 * laurentT + 2 := by
  rw [pC]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, polyToLaurent_X]

private lemma polyToLaurent_pDelta : polyToLaurent pDelta = laurentDelta := by
  rw [pDelta, laurentDelta_eq]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, polyToLaurent_X]

private lemma polyToLaurent_pKX :
    polyToLaurent pKX = 6 * laurentT ^ 3 - 12 * laurentT ^ 2 + 6 * laurentT - 1 := by
  rw [pKX]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, polyToLaurent_X]

private lemma polyToLaurent_pKS :
    polyToLaurent pKS = 24 * laurentT ^ 3 - 60 * laurentT ^ 2 + 33 * laurentT - 5 := by
  rw [pKS]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, polyToLaurent_X]

private lemma polyToLaurent_pQ_ne_zero : polyToLaurent pQ ≠ 0 := by
  rw [polyToLaurent_pQ]
  exact laurentT_sq_sub_three_mul_add_one_ne_zero

private lemma polyToLaurent_pC_ne_zero : polyToLaurent pC ≠ 0 := by
  rw [polyToLaurent_pC]
  exact laurentT_cubic_ne_zero

private lemma polyToLaurent_pDelta_ne_zero : polyToLaurent pDelta ≠ 0 := by
  rw [polyToLaurent_pDelta]
  exact laurentDelta_ne_zero

private lemma polyToLaurent_X_ne_zero : polyToLaurent Polynomial.X ≠ 0 := by
  rw [polyToLaurent_X]
  exact laurentT_ne_zero

private lemma deriv_pQ : Polynomial.derivative pQ = 2 * Polynomial.X - 3 := by
  rw [pQ]
  simp only [map_add, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_ofNat,
    map_natCast]
  ring

private lemma deriv_pC :
    Polynomial.derivative pC = 3 * Polynomial.X ^ 2 - 2 * Polynomial.X - 4 := by
  rw [pC]
  simp only [map_add, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_X, Polynomial.derivative_ofNat, map_natCast]
  ring

private lemma deriv_pDelta :
    Polynomial.derivative pDelta =
      48 * Polynomial.X ^ 3 - 120 * Polynomial.X ^ 2 + 66 * Polynomial.X - 10 := by
  rw [pDelta]
  simp only [map_add, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_ofNat,
    map_natCast]
  ring

private lemma deriv_pKX :
    Polynomial.derivative pKX = 18 * Polynomial.X ^ 2 - 24 * Polynomial.X + 6 := by
  rw [pKX]
  simp only [map_add, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_ofNat,
    map_natCast]
  ring

private lemma deriv_pB1Num :
    Polynomial.derivative pB1Num =
      432 * Polynomial.X ^ 8 - 2848 * Polynomial.X ^ 7 + 6013 * Polynomial.X ^ 6 -
        2946 * Polynomial.X ^ 5 - 4720 * Polynomial.X ^ 4 + 6168 * Polynomial.X ^ 3 -
        2757 * Polynomial.X ^ 2 + 538 * Polynomial.X - 38 := by
  rw [pB1Num]
  simp only [map_add, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_X, Polynomial.derivative_ofNat, map_natCast]
  ring

private lemma poly_b1_identity :
    (Polynomial.derivative (-pQ) * (Polynomial.X * pC) -
        (-pQ) * Polynomial.derivative (Polynomial.X * pC)) * pDelta +
      pQ * (Polynomial.X * pC) * pKS =
      pB1Num := by
  simp only [map_neg, Polynomial.derivative_mul, Polynomial.derivative_X, deriv_pQ, deriv_pC]
  rw [pQ, pC, pDelta, pKS, pB1Num]
  ring

private lemma poly_a2_identity :
    (Polynomial.derivative pKX * (Polynomial.X ^ 2 * pDelta * pC) -
        pKX * Polynomial.derivative (Polynomial.X ^ 2 * pDelta * pC)) * pQ -
      pKX * pB1Num * Polynomial.X =
      -(pA2Num * Polynomial.X) := by
  simp only [Polynomial.derivative_mul, Polynomial.derivative_X_pow, deriv_pKX, deriv_pDelta,
    deriv_pC, map_natCast]
  rw [pKX, pDelta, pC, pQ, pB1Num, pA2Num]
  ring

private lemma poly_b2_j2_identity :
    -(pKX ^ 2 * pDelta * pC ^ 2) = -pB2J2Num := by
  rw [pKX, pDelta, pC, pB2J2Num]
  ring

private lemma poly_b2_c_identity :
    (Polynomial.derivative pB1Num * (Polynomial.X ^ 2 * pDelta * pC ^ 2) -
        pB1Num * Polynomial.derivative (Polynomial.X ^ 2 * pDelta * pC ^ 2)) * pQ -
      pB1Num * (Polynomial.X ^ 2 * pC ^ 2) * pKS * pQ =
      -(pB2CNum * (Polynomial.X * pC)) := by
  simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
    deriv_pB1Num, deriv_pDelta, deriv_pC, map_natCast]
  rw [pB1Num, pDelta, pC, pQ, pKS, pB2CNum]
  ring

private lemma poly_a_ode_identity :
    polyF1 * (Polynomial.X * pQ * pDelta * pC) * pKX - polyF2 * pA2Num = 0 := by
  rw [polyF1_def, polyF2_def, pQ, pDelta, pC, pKX, pA2Num]
  ring

private lemma poly_b_j2_ode_identity :
    polyF0_j2 * (-(Polynomial.X ^ 2 * pQ ^ 2 * pDelta ^ 2 * pC ^ 2)) - polyF2 * pB2J2Num = 0 := by
  rw [polyF0_j2_def, polyF2_def, pQ, pDelta, pC, pB2J2Num]
  ring

private lemma poly_b_c_ode_identity :
    polyF0_c * (-(Polynomial.X ^ 2 * pQ ^ 2 * pDelta ^ 2 * pC ^ 2)) +
        polyF1 * (Polynomial.X * pQ * pDelta * pC) * pB1Num -
        polyF2 * pB2CNum = 0 := by
  rw [polyF0_c_def, polyF1_def, polyF2_def, pQ, pDelta, pC, pB1Num, pB2CNum]
  ring

private lemma derivative_div_poly (n d : Polynomial ℚ) :
    _root_.LaurentSeries.derivative ℚ (polyToLaurent n / polyToLaurent d) =
      polyToLaurent (Polynomial.derivative n * d - n * Polynomial.derivative d) /
        polyToLaurent (d ^ 2) := by
  rw [LaurentSeries.derivative_div, derivative_polyToLaurent, derivative_polyToLaurent,
    ← map_mul, ← map_mul, ← map_sub, ← map_pow]

private lemma derivative_zpow_laurentX_mul (j : ℤ) (a b : LaurentSeries ℚ) :
    _root_.LaurentSeries.derivative ℚ (laurentX ^ (-j) * (a + b * seriesS⁻¹)) =
      laurentX ^ (-j) *
        ((_root_.LaurentSeries.derivative ℚ a -
            (j : LaurentSeries ℚ) * (polyToLaurent pKX / laurentA) * b * laurentDelta⁻¹) +
          (_root_.LaurentSeries.derivative ℚ b - b * (polyToLaurent pKS / laurentDelta) -
            (j : LaurentSeries ℚ) * (polyToLaurent pKX / laurentA) * a) * seriesS⁻¹) := by
  have hSinv2 : seriesS⁻¹ * seriesS⁻¹ = laurentDelta⁻¹ := by
    rw [← mul_inv, ← sq, seriesS_sq]
  have hX1 : laurentX ^ (-j - 1) * laurentX = laurentX ^ (-j) := by
    calc laurentX ^ (-j - 1) * laurentX
        = laurentX ^ (-j - 1) * laurentX ^ (1 : ℤ) := by rw [zpow_one]
      _ = laurentX ^ (-j) := by rw [← zpow_add₀ laurentX_ne_zero, sub_add_cancel]
  have hXstep : laurentX ^ (-j - 1) * _root_.LaurentSeries.derivative ℚ laurentX =
      polyToLaurent pKX / laurentA * seriesS⁻¹ * laurentX ^ (-j) := by
    rw [derivative_laurentX, ← polyToLaurent_pKX]
    calc laurentX ^ (-j - 1) * ((polyToLaurent pKX * laurentX) / (laurentA * seriesS))
        = polyToLaurent pKX / (laurentA * seriesS) * (laurentX ^ (-j - 1) * laurentX) := by
          ring
      _ = polyToLaurent pKX / laurentA * seriesS⁻¹ * laurentX ^ (-j) := by
          rw [hX1, div_eq_mul_inv, mul_inv]
          ring
  have hXj : _root_.LaurentSeries.derivative ℚ (laurentX ^ (-j)) =
      -(j : LaurentSeries ℚ) * (polyToLaurent pKX / laurentA) * seriesS⁻¹ *
        laurentX ^ (-j) := by
    rw [derivative_zpow laurentX_ne_zero (-j), hXstep, ← ratCast_mul_eq_smul, Int.cast_neg,
      Rat.cast_neg, Rat.cast_intCast]
    ring
  rw [LaurentSeries.derivative_mul, map_add, LaurentSeries.derivative_mul, hXj,
    derivative_seriesS_inv, ← polyToLaurent_pKS]
  calc (-(j : LaurentSeries ℚ) * (polyToLaurent pKX / laurentA) * seriesS⁻¹ * laurentX ^ (-j)) *
        (a + b * seriesS⁻¹) +
      laurentX ^ (-j) * (_root_.LaurentSeries.derivative ℚ a +
        (_root_.LaurentSeries.derivative ℚ b * seriesS⁻¹ +
          b * (-(polyToLaurent pKS / laurentDelta) * seriesS⁻¹)))
      = laurentX ^ (-j) *
          ((_root_.LaurentSeries.derivative ℚ a -
              (j : LaurentSeries ℚ) * (polyToLaurent pKX / laurentA) * b *
                (seriesS⁻¹ * seriesS⁻¹)) +
            (_root_.LaurentSeries.derivative ℚ b - b * (polyToLaurent pKS / laurentDelta) -
              (j : LaurentSeries ℚ) * (polyToLaurent pKX / laurentA) * a) * seriesS⁻¹) := by
        ring
    _ = _ := by rw [hSinv2]

private noncomputable def uCompB0 : LaurentSeries ℚ :=
  polyToLaurent (-pQ) / polyToLaurent (Polynomial.X * pC)

private noncomputable def uCompA1 (j : ℤ) : LaurentSeries ℚ :=
  ((j : LaurentSeries ℚ) * polyToLaurent pKX) /
    polyToLaurent (Polynomial.X ^ 2 * pDelta * pC)

private noncomputable def uCompB1 : LaurentSeries ℚ :=
  polyToLaurent pB1Num / polyToLaurent (Polynomial.X ^ 2 * pDelta * pC ^ 2)

private noncomputable def uCompA2 (j : ℤ) : LaurentSeries ℚ :=
  -((j : LaurentSeries ℚ) * polyToLaurent pA2Num) /
    polyToLaurent (Polynomial.X ^ 3 * pQ * pDelta ^ 2 * pC ^ 2)

private noncomputable def uCompB2 (j : ℤ) : LaurentSeries ℚ :=
  -((j : LaurentSeries ℚ) ^ 2 * polyToLaurent pB2J2Num + polyToLaurent pB2CNum) /
    polyToLaurent (Polynomial.X ^ 3 * pQ * pDelta ^ 2 * pC ^ 3)

private lemma seriesU_eq_comp (j : ℤ) :
    seriesU j = laurentX ^ (-j) * (0 + uCompB0 * seriesS⁻¹) := by
  rw [seriesU_eq_zpow_mul_zero, seriesU_zero_eq_div_seriesS, zero_add, uCompB0,
    ← polyToLaurent_pQ, ← polyToLaurent_pC, ← polyToLaurent_X, map_neg, map_mul, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv]
  ring

private lemma deriv_seriesU_eq_comp (j : ℤ) :
    _root_.LaurentSeries.derivative ℚ (seriesU j) =
      laurentX ^ (-j) * (uCompA1 j + uCompB1 * seriesS⁻¹) := by
  rw [seriesU_eq_comp, derivative_zpow_laurentX_mul]
  have hX : polyToLaurent Polynomial.X ≠ 0 := polyToLaurent_X_ne_zero
  have hQ : polyToLaurent pQ ≠ 0 := polyToLaurent_pQ_ne_zero
  have hC : polyToLaurent pC ≠ 0 := polyToLaurent_pC_ne_zero
  have hD : polyToLaurent pDelta ≠ 0 := polyToLaurent_pDelta_ne_zero
  have hA : laurentA = polyToLaurent (Polynomial.X * pQ) := by
    rw [laurentA_eq_mul, map_mul, polyToLaurent_X, polyToLaurent_pQ]
  have ha1 : _root_.LaurentSeries.derivative ℚ (0 : LaurentSeries ℚ) -
      (j : LaurentSeries ℚ) * (polyToLaurent pKX / laurentA) * uCompB0 * laurentDelta⁻¹ =
      uCompA1 j := by
    rw [map_zero, zero_sub, uCompB0, uCompA1, hA, ← polyToLaurent_pDelta]
    simp only [map_neg, map_mul, map_pow]
    field_simp [hX, hQ, hC, hD]
  have hb1 : _root_.LaurentSeries.derivative ℚ uCompB0 -
      uCompB0 * (polyToLaurent pKS / laurentDelta) -
      (j : LaurentSeries ℚ) * (polyToLaurent pKX / laurentA) * 0 = uCompB1 := by
    rw [mul_zero, sub_zero, uCompB0, uCompB1, derivative_div_poly (-pQ) (Polynomial.X * pC),
      ← polyToLaurent_pDelta]
    have hpoly := congrArg polyToLaurent poly_b1_identity
    simp only [map_add, map_sub, map_mul, map_neg] at hpoly
    simp only [map_sub, map_mul, map_pow, map_neg]
    field_simp [hX, hC, hD]
    linear_combination hpoly
  rw [ha1, hb1]

private lemma deriv2_seriesU_eq_comp (j : ℤ) :
    _root_.LaurentSeries.derivative ℚ (_root_.LaurentSeries.derivative ℚ (seriesU j)) =
      laurentX ^ (-j) * (uCompA2 j + uCompB2 j * seriesS⁻¹) := by
  rw [deriv_seriesU_eq_comp, derivative_zpow_laurentX_mul]
  have hX : polyToLaurent Polynomial.X ≠ 0 := polyToLaurent_X_ne_zero
  have hQ : polyToLaurent pQ ≠ 0 := polyToLaurent_pQ_ne_zero
  have hC : polyToLaurent pC ≠ 0 := polyToLaurent_pC_ne_zero
  have hD : polyToLaurent pDelta ≠ 0 := polyToLaurent_pDelta_ne_zero
  have hA : laurentA = polyToLaurent (Polynomial.X * pQ) := by
    rw [laurentA_eq_mul, map_mul, polyToLaurent_X, polyToLaurent_pQ]
  have ha2 : _root_.LaurentSeries.derivative ℚ (uCompA1 j) -
      (j : LaurentSeries ℚ) * (polyToLaurent pKX / laurentA) * uCompB1 * laurentDelta⁻¹ =
      uCompA2 j := by
    have hda1 : _root_.LaurentSeries.derivative ℚ (uCompA1 j) =
        (j : LaurentSeries ℚ) * (polyToLaurent (Polynomial.derivative pKX *
          (Polynomial.X ^ 2 * pDelta * pC) -
          pKX * Polynomial.derivative (Polynomial.X ^ 2 * pDelta * pC)) /
          polyToLaurent ((Polynomial.X ^ 2 * pDelta * pC) ^ 2)) := by
      rw [uCompA1, mul_div_assoc, ← Rat.cast_intCast j, derivative_ratCast_mul (j : ℚ),
        Rat.cast_intCast, derivative_div_poly pKX (Polynomial.X ^ 2 * pDelta * pC)]
    rw [hda1, uCompB1, uCompA2, hA, ← polyToLaurent_pDelta]
    have hpoly := congrArg polyToLaurent poly_a2_identity
    simp only [map_sub, map_mul, map_pow, map_neg] at hpoly
    simp only [map_sub, map_mul, map_pow]
    field_simp [hX, hQ, hC, hD]
    linear_combination (j : LaurentSeries ℚ) * hpoly
  have hb2 : _root_.LaurentSeries.derivative ℚ uCompB1 -
      uCompB1 * (polyToLaurent pKS / laurentDelta) -
      (j : LaurentSeries ℚ) * (polyToLaurent pKX / laurentA) * uCompA1 j = uCompB2 j := by
    rw [uCompB1, uCompA1, uCompB2,
      derivative_div_poly pB1Num (Polynomial.X ^ 2 * pDelta * pC ^ 2),
      hA, ← polyToLaurent_pDelta]
    have hpoly1 := congrArg polyToLaurent poly_b2_j2_identity
    have hpoly2 := congrArg polyToLaurent poly_b2_c_identity
    simp only [map_mul, map_pow, map_neg] at hpoly1
    simp only [map_sub, map_mul, map_pow, map_neg] at hpoly2
    simp only [map_sub, map_mul, map_pow]
    field_simp [hX, hQ, hC, hD]
    linear_combination
      (polyToLaurent Polynomial.X * polyToLaurent pC * (j : LaurentSeries ℚ) ^ 2) * hpoly1 +
        hpoly2
  rw [ha2, hb2]

/-- Second-order linear differential equation
$f_0(t, j) U_j(t) + f_1(t) U_j'(t) + f_2(t) U_j''(t) = 0$ in $\mathbb{Q}(\!(t)\!)$. -/
theorem seriesU_ode (j : ℤ) :
    odeCoeffF0 j * seriesU j +
      odeCoeffF1 * _root_.LaurentSeries.derivative ℚ (seriesU j) +
      odeCoeffF2 * _root_.LaurentSeries.derivative ℚ
        (_root_.LaurentSeries.derivative ℚ (seriesU j)) = 0 := by
  rw [deriv2_seriesU_eq_comp, deriv_seriesU_eq_comp, seriesU_eq_comp]
  have hX : polyToLaurent Polynomial.X ≠ 0 := polyToLaurent_X_ne_zero
  have hQ : polyToLaurent pQ ≠ 0 := polyToLaurent_pQ_ne_zero
  have hC : polyToLaurent pC ≠ 0 := polyToLaurent_pC_ne_zero
  have hD : polyToLaurent pDelta ≠ 0 := polyToLaurent_pDelta_ne_zero
  have hF0 : odeCoeffF0 j =
      (j : LaurentSeries ℚ) ^ 2 * polyToLaurent polyF0_j2 + polyToLaurent polyF0_c := by
    rw [odeCoeffF0_apply, polyF0_apply, ← polyToLaurent_apply, map_add, map_mul,
      polyToLaurent_C, Rat.cast_pow, Rat.cast_intCast]
  have hF1 : odeCoeffF1 = polyToLaurent polyF1 := by rfl
  have hF2 : odeCoeffF2 = polyToLaurent polyF2 := by rfl
  have ha : odeCoeffF1 * uCompA1 j + odeCoeffF2 * uCompA2 j = 0 := by
    rw [hF1, hF2, uCompA1, uCompA2]
    have hpoly := congrArg polyToLaurent poly_a_ode_identity
    simp only [map_sub, map_mul, map_zero] at hpoly
    simp only [map_mul, map_pow]
    field_simp [hX, hQ, hC, hD]
    linear_combination (j : LaurentSeries ℚ) * hpoly
  have hb : odeCoeffF0 j * uCompB0 + odeCoeffF1 * uCompB1 + odeCoeffF2 * uCompB2 j = 0 := by
    rw [hF0, hF1, hF2, uCompB0, uCompB1, uCompB2]
    have hpoly1 := congrArg polyToLaurent poly_b_j2_ode_identity
    have hpoly2 := congrArg polyToLaurent poly_b_c_ode_identity
    simp only [map_sub, map_mul, map_pow, map_neg, map_zero] at hpoly1
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero] at hpoly2
    simp only [map_mul, map_pow, map_neg]
    field_simp [hX, hQ, hC, hD]
    linear_combination (j : LaurentSeries ℚ) ^ 2 * hpoly1 + hpoly2
  calc odeCoeffF0 j * (laurentX ^ (-j) * (0 + uCompB0 * seriesS⁻¹)) +
        odeCoeffF1 * (laurentX ^ (-j) * (uCompA1 j + uCompB1 * seriesS⁻¹)) +
        odeCoeffF2 * (laurentX ^ (-j) * (uCompA2 j + uCompB2 j * seriesS⁻¹))
      = laurentX ^ (-j) * ((odeCoeffF1 * uCompA1 j + odeCoeffF2 * uCompA2 j) +
          (odeCoeffF0 j * uCompB0 + odeCoeffF1 * uCompB1 +
            odeCoeffF2 * uCompB2 j) * seriesS⁻¹) := by ring
    _ = 0 := by rw [ha, hb]; ring

/-! ### Exact 14th-order P-recurrence for $u_{j, k}$ and uniqueness -/

/-- Exact coefficient $R_r(j, k)$ of the 14th-order P-recurrence
$\sum_{r=0}^{14} R_r(j, k) u_{j, k - r} = 0$ (zero for $r \ge 15$). -/
noncomputable def pRecCoeff (r : ℕ) (j k : ℤ) : ℚ :=
  let jq : ℚ := j
  let kq : ℚ := k
  match r with
  | 0 => 2 * jq ^ 2 - 2 * kq ^ 2 - 4 * kq - 2
  | 1 => -40 * jq ^ 2 + 48 * kq ^ 2 + 20 * kq + 8
  | 2 => 359 * jq ^ 2 - 511 * kq ^ 2 + 626 * kq - 295
  | 3 => -1889 * jq ^ 2 + 3177 * kq ^ 2 - 9258 * kq + 7507
  | 4 => 6390 * jq ^ 2 - 12758 * kq ^ 2 + 59274 * kq - 71826
  | 5 => -14310 * jq ^ 2 + 34484 * kq ^ 2 - 221675 * kq + 362101
  | 6 => 20934 * jq ^ 2 - 63194 * kq ^ 2 + 524091 * kq - 1087369
  | 7 => -18576 * jq ^ 2 + 76528 * kq ^ 2 - 791362 * kq + 2018136
  | 8 => 7452 * jq ^ 2 - 56071 * kq ^ 2 + 725653 * kq - 2259936
  | 9 => 2052 * jq ^ 2 + 16949 * kq ^ 2 - 324685 * kq + 1325778
  | 10 => -3672 * jq ^ 2 + 8086 * kq ^ 2 - 38420 * kq - 98574
  | 11 => 1512 * jq ^ 2 - 10302 * kq ^ 2 + 128040 * kq - 385302
  | 12 => -216 * jq ^ 2 + 4374 * kq ^ 2 - 66132 * kq + 248718
  | 13 => -888 * kq ^ 2 + 15240 * kq - 65232
  | 14 => 72 * kq ^ 2 - 1368 * kq + 6480
  | _ => 0

/-- Definitional unfolding of `pRecCoeff`. -/
theorem pRecCoeff_def :
    pRecCoeff = fun (r : ℕ) (j k : ℤ) ↦
      let jq : ℚ := j
      let kq : ℚ := k
      match r with
      | 0 => 2 * jq ^ 2 - 2 * kq ^ 2 - 4 * kq - 2
      | 1 => -40 * jq ^ 2 + 48 * kq ^ 2 + 20 * kq + 8
      | 2 => 359 * jq ^ 2 - 511 * kq ^ 2 + 626 * kq - 295
      | 3 => -1889 * jq ^ 2 + 3177 * kq ^ 2 - 9258 * kq + 7507
      | 4 => 6390 * jq ^ 2 - 12758 * kq ^ 2 + 59274 * kq - 71826
      | 5 => -14310 * jq ^ 2 + 34484 * kq ^ 2 - 221675 * kq + 362101
      | 6 => 20934 * jq ^ 2 - 63194 * kq ^ 2 + 524091 * kq - 1087369
      | 7 => -18576 * jq ^ 2 + 76528 * kq ^ 2 - 791362 * kq + 2018136
      | 8 => 7452 * jq ^ 2 - 56071 * kq ^ 2 + 725653 * kq - 2259936
      | 9 => 2052 * jq ^ 2 + 16949 * kq ^ 2 - 324685 * kq + 1325778
      | 10 => -3672 * jq ^ 2 + 8086 * kq ^ 2 - 38420 * kq - 98574
      | 11 => 1512 * jq ^ 2 - 10302 * kq ^ 2 + 128040 * kq - 385302
      | 12 => -216 * jq ^ 2 + 4374 * kq ^ 2 - 66132 * kq + 248718
      | 13 => -888 * kq ^ 2 + 15240 * kq - 65232
      | 14 => 72 * kq ^ 2 - 1368 * kq + 6480
      | _ => 0 := by rfl

/-- Evaluation of `pRecCoeff` at $(r, j, k)$. -/
theorem pRecCoeff_apply (r : ℕ) (j k : ℤ) :
    pRecCoeff r j k =
      let jq : ℚ := j
      let kq : ℚ := k
      match r with
      | 0 => 2 * jq ^ 2 - 2 * kq ^ 2 - 4 * kq - 2
      | 1 => -40 * jq ^ 2 + 48 * kq ^ 2 + 20 * kq + 8
      | 2 => 359 * jq ^ 2 - 511 * kq ^ 2 + 626 * kq - 295
      | 3 => -1889 * jq ^ 2 + 3177 * kq ^ 2 - 9258 * kq + 7507
      | 4 => 6390 * jq ^ 2 - 12758 * kq ^ 2 + 59274 * kq - 71826
      | 5 => -14310 * jq ^ 2 + 34484 * kq ^ 2 - 221675 * kq + 362101
      | 6 => 20934 * jq ^ 2 - 63194 * kq ^ 2 + 524091 * kq - 1087369
      | 7 => -18576 * jq ^ 2 + 76528 * kq ^ 2 - 791362 * kq + 2018136
      | 8 => 7452 * jq ^ 2 - 56071 * kq ^ 2 + 725653 * kq - 2259936
      | 9 => 2052 * jq ^ 2 + 16949 * kq ^ 2 - 324685 * kq + 1325778
      | 10 => -3672 * jq ^ 2 + 8086 * kq ^ 2 - 38420 * kq - 98574
      | 11 => 1512 * jq ^ 2 - 10302 * kq ^ 2 + 128040 * kq - 385302
      | 12 => -216 * jq ^ 2 + 4374 * kq ^ 2 - 66132 * kq + 248718
      | 13 => -888 * kq ^ 2 + 15240 * kq - 65232
      | 14 => 72 * kq ^ 2 - 1368 * kq + 6480
      | _ => 0 := by rfl

/-- Explicit leading P-recurrence coefficient $R_0(j, k) = 2 j^2 - 2 (k + 1)^2$. -/
theorem pRecCoeff_zero_eq (j k : ℤ) :
    pRecCoeff 0 j k = 2 * j ^ 2 - 2 * (k + 1) ^ 2 := by
  rw [pRecCoeff_apply]
  push_cast
  ring

/-- Explicit first sub-leading P-recurrence coefficient
$R_1(j, k) = -40 j^2 + 48 k^2 + 20 k + 8$. -/
theorem pRecCoeff_one_eq (j k : ℤ) :
    pRecCoeff 1 j k = -40 * j ^ 2 + 48 * k ^ 2 + 20 * k + 8 := by
  rw [pRecCoeff_apply]
  push_cast
  ring

/-- Explicit trailing P-recurrence coefficient $R_{14}(j, k) = 72 k^2 - 1368 k + 6480$. -/
theorem pRecCoeff_fourteen_eq (j k : ℤ) :
    pRecCoeff 14 j k = 72 * k ^ 2 - 1368 * k + 6480 := by
  rw [pRecCoeff_apply]
  push_cast
  ring

private noncomputable def f0Coeff (r : ℕ) (j : ℤ) : ℚ :=
  let jq : ℚ := j
  match r with
  | 0 => 2 * jq ^ 2 - 2
  | 1 => -40 * jq ^ 2 + 76
  | 2 => 359 * jq ^ 2 - 1087
  | 3 => -1889 * jq ^ 2 + 8326
  | 4 => 6390 * jq ^ 2 - 38858
  | 5 => -14310 * jq ^ 2 + 115826
  | 6 => 20934 * jq ^ 2 - 217807
  | 7 => -18576 * jq ^ 2 + 228474
  | 8 => 7452 * jq ^ 2 - 43256
  | 9 => 2052 * jq ^ 2 - 223518
  | 10 => -3672 * jq ^ 2 + 325826
  | 11 => 1512 * jq ^ 2 - 223404
  | 12 => -216 * jq ^ 2 + 84990
  | 13 => -17184
  | 14 => 1440
  | _ => 0

private noncomputable def f1Coeff (r : ℕ) : ℚ :=
  match r with
  | 0 => -6
  | 1 => 164
  | 2 => -1929
  | 3 => 12981
  | 4 => -55548
  | 5 => 157649
  | 6 => -297431
  | 7 => 356558
  | 8 => -227554
  | 9 => -2654
  | 10 => 131386
  | 11 => -108906
  | 12 => 43218
  | 13 => -8736
  | 14 => 720
  | _ => 0

private noncomputable def f2Coeff (r : ℕ) : ℚ :=
  match r with
  | 0 => -2
  | 1 => 48
  | 2 => -511
  | 3 => 3177
  | 4 => -12758
  | 5 => 34484
  | 6 => -63194
  | 7 => 76528
  | 8 => -56071
  | 9 => 16949
  | 10 => 8086
  | 11 => -10302
  | 12 => 4374
  | 13 => -888
  | 14 => 72
  | _ => 0

private lemma odeCoeffF0_eq_sum (j : ℤ) :
    odeCoeffF0 j = ∑ r ∈ Finset.range 15, f0Coeff r j • laurentT ^ r := by
  rw [odeCoeffF0_apply, polyF0_apply, ← polyToLaurent_apply, map_add, map_mul,
    polyToLaurent_C, polyF0_j2_def, polyF0_c_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, polyToLaurent_X]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [f0Coeff, ← HahnSeries.C_mul_eq_smul]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_intCast, map_ofNat,
    Rat.cast_pow, Rat.cast_intCast]
  ring

private lemma odeCoeffF1_eq_sum :
    odeCoeffF1 = ∑ r ∈ Finset.range 15, f1Coeff r • laurentT ^ (r + 1) := by
  rw [odeCoeffF1_def, ← polyToLaurent_apply, polyF1_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, polyToLaurent_X]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [f1Coeff, ← ratCast_mul_eq_smul]
  simp only [Rat.cast_neg, Rat.cast_ofNat]
  ring

private lemma odeCoeffF2_eq_sum :
    odeCoeffF2 = ∑ r ∈ Finset.range 15, f2Coeff r • laurentT ^ (r + 2) := by
  rw [odeCoeffF2_def, ← polyToLaurent_apply, polyF2_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, polyToLaurent_X]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [f2Coeff, ← ratCast_mul_eq_smul]
  simp only [Rat.cast_neg, Rat.cast_ofNat]
  ring

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℚ) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private lemma coeff_laurentT_pow_mul (r : ℕ) (f : LaurentSeries ℚ) (k : ℤ) :
    (laurentT ^ r * f).coeff k = f.coeff (k - (r : ℤ)) := by
  rw [laurentT_pow, HahnSeries.coeff_single_mul, one_mul]

private lemma coeff_laurentT_pow_succ_mul_deriv (r : ℕ) (f : LaurentSeries ℚ) (k : ℤ) :
    (laurentT ^ (r + 1) * _root_.LaurentSeries.derivative ℚ f).coeff k =
      ((k - (r : ℤ) : ℤ) : ℚ) * f.coeff (k - (r : ℤ)) := by
  rw [coeff_laurentT_pow_mul, Nat.cast_add, Nat.cast_one,
    show k - ((r : ℤ) + 1) = (k - (r : ℤ)) - 1 by ring,
    LaurentSeries.coeff_derivative_sub_one, zsmul_eq_mul]

private lemma coeff_laurentT_pow_succ_succ_mul_deriv2 (r : ℕ) (f : LaurentSeries ℚ) (k : ℤ) :
    (laurentT ^ (r + 2) * _root_.LaurentSeries.derivative ℚ
        (_root_.LaurentSeries.derivative ℚ f)).coeff k =
      ((k - (r : ℤ) : ℤ) : ℚ) * ((k - (r : ℤ) - 1 : ℤ) : ℚ) * f.coeff (k - (r : ℤ)) := by
  rw [coeff_laurentT_pow_mul, Nat.cast_add, Nat.cast_ofNat,
    show k - ((r : ℤ) + 2) = (k - (r : ℤ) - 1) - 1 by ring,
    LaurentSeries.coeff_derivative_sub_one, zsmul_eq_mul,
    LaurentSeries.coeff_derivative_sub_one, zsmul_eq_mul]
  ring

private lemma pRecCoeff_eq_ode_parts {r : ℕ} (hr : r < 15) (j k : ℤ) :
    f0Coeff r j + f1Coeff r * ((k - (r : ℤ) : ℤ) : ℚ) +
        f2Coeff r * (((k - (r : ℤ) : ℤ) : ℚ) * ((k - (r : ℤ) - 1 : ℤ) : ℚ)) =
      pRecCoeff r j k := by
  interval_cases r <;> (
    dsimp only [f0Coeff, f1Coeff, f2Coeff, pRecCoeff]
    push_cast
    ring)

/-- Exact 14th-order P-recurrence satisfied by $u_{j, k} = [t^k] U_j(t)$ for all
$j, k \in \mathbb{Z}$. -/
theorem uCoeff_recurrence (j k : ℤ) :
    ∑ r ∈ Finset.range 15, pRecCoeff r j k * uCoeff j (k - (r : ℤ)) = 0 := by
  have h0 : (odeCoeffF0 j * seriesU j).coeff k =
      ∑ r ∈ Finset.range 15, f0Coeff r j * uCoeff j (k - (r : ℤ)) := by
    rw [odeCoeffF0_eq_sum, Finset.sum_mul, coeff_finset_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_mul_assoc, HahnSeries.coeff_smul, smul_eq_mul, coeff_laurentT_pow_mul, uCoeff_apply]
  have h1 : (odeCoeffF1 * _root_.LaurentSeries.derivative ℚ (seriesU j)).coeff k =
      ∑ r ∈ Finset.range 15,
        f1Coeff r * ((k - (r : ℤ) : ℤ) : ℚ) * uCoeff j (k - (r : ℤ)) := by
    rw [odeCoeffF1_eq_sum, Finset.sum_mul, coeff_finset_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_mul_assoc, HahnSeries.coeff_smul, smul_eq_mul,
      coeff_laurentT_pow_succ_mul_deriv, uCoeff_apply, mul_assoc]
  have h2 : (odeCoeffF2 * _root_.LaurentSeries.derivative ℚ
        (_root_.LaurentSeries.derivative ℚ (seriesU j))).coeff k =
      ∑ r ∈ Finset.range 15,
        f2Coeff r * (((k - (r : ℤ) : ℤ) : ℚ) * ((k - (r : ℤ) - 1 : ℤ) : ℚ)) *
          uCoeff j (k - (r : ℤ)) := by
    rw [odeCoeffF2_eq_sum, Finset.sum_mul, coeff_finset_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_mul_assoc, HahnSeries.coeff_smul, smul_eq_mul,
      coeff_laurentT_pow_succ_succ_mul_deriv2, uCoeff_apply]
    ring
  have hc := congr_arg (fun f : LaurentSeries ℚ ↦ f.coeff k) (seriesU_ode j)
  rw [HahnSeries.coeff_zero, HahnSeries.coeff_add, HahnSeries.coeff_add, h0, h1, h2,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [← pRecCoeff_eq_ode_parts hr j k]
  ring

/-- Nonvanishing of the leading recurrence coefficient $R_0(j, k) \ne 0$ for all $j \le 0$
and $k > -j - 1$. -/
theorem pRecCoeff_zero_ne_zero {j k : ℤ} (hj : j ≤ 0) (hk : -j - 1 < k) :
    pRecCoeff 0 j k ≠ 0 := by
  rw [pRecCoeff_zero_eq]
  have h1 : (0 : ℚ) < (j : ℚ) + (k : ℚ) + 1 := by exact_mod_cast (by omega : 0 < j + k + 1)
  have h2 : (j : ℚ) - (k : ℚ) - 1 < 0 := by exact_mod_cast (by omega : j - k - 1 < 0)
  have hfac : (2 : ℚ) * (j : ℚ) ^ 2 - 2 * ((k : ℚ) + 1) ^ 2 =
      2 * ((j : ℚ) - (k : ℚ) - 1) * ((j : ℚ) + (k : ℚ) + 1) := by ring
  rw [hfac]
  exact mul_ne_zero (mul_ne_zero (by norm_num) h2.ne) h1.ne'

/-- Initial vanishing $u_{j, -j - r} = 0$ for every $j \in \mathbb{Z}$ and $r \ge 2$. -/
theorem uCoeff_init_vanish {j : ℤ} {r : ℕ} (hr : 2 ≤ r) : uCoeff j (-j - (r : ℤ)) = 0 :=
  uCoeff_lt (by omega)

/-- Uniqueness of solutions to the 14th-order P-recurrence for $j \le 0$ given the initial
vanishing below $-j - 1$ and the leading value $1 / 2$ at $-j - 1$. -/
theorem uCoeff_unique_of_recurrence {j : ℤ} (hj : j ≤ 0) (w : ℤ → ℚ)
    (hlt : ∀ k : ℤ, k < -j - 1 → w k = 0)
    (hlead : w (-j - 1) = 1 / 2)
    (hrec : ∀ k : ℤ, -j - 1 < k →
      ∑ r ∈ Finset.range 15, pRecCoeff r j k * w (k - (r : ℤ)) = 0) :
    ∀ k : ℤ, w k = uCoeff j k := by
  have hge : ∀ n : ℕ, w (-j + (n : ℤ)) = uCoeff j (-j + (n : ℤ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      set k : ℤ := -j + (n : ℤ)
      have hk : -j - 1 < k := by omega
      have h1 := hrec k hk
      have h2 := uCoeff_recurrence j k
      rw [Finset.sum_range_succ'] at h1 h2
      have htail :
          (∑ r ∈ Finset.range 14, pRecCoeff (r + 1) j k * w (k - ((r + 1 : ℕ) : ℤ))) =
            ∑ r ∈ Finset.range 14,
              pRecCoeff (r + 1) j k * uCoeff j (k - ((r + 1 : ℕ) : ℤ)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        set m : ℤ := k - ((r + 1 : ℕ) : ℤ)
        rcases lt_trichotomy m (-j - 1) with hm | hm | hm
        · rw [hlt m hm, uCoeff_lt hm]
        · rw [hm, hlead, uCoeff_lead]
        · have hn' : (m + j).toNat < n := by omega
          have hm_eq : m = -j + ((m + j).toNat : ℤ) := by omega
          rw [hm_eq]
          exact ih _ hn'
      have hlead_eq : pRecCoeff 0 j k * w k = pRecCoeff 0 j k * uCoeff j k := by
        rw [Nat.cast_zero, sub_zero] at h1 h2
        rw [htail] at h1
        linarith
      exact mul_left_cancel₀ (pRecCoeff_zero_ne_zero hj hk) hlead_eq
  intro k
  rcases lt_trichotomy k (-j - 1) with hk | rfl | hk
  · rw [hlt k hk, uCoeff_lt hk]
  · rw [hlead, uCoeff_lead]
  · have hk_eq : k = -j + ((k + j).toNat : ℤ) := by omega
    rw [hk_eq]
    exact hge (k + j).toNat

/-- Initial non-polar coefficient $u_{0, 0} = 2$. -/
@[simp, grind =] theorem uCoeff_zero_zero : uCoeff 0 0 = 2 := by
  have hrec := uCoeff_recurrence 0 0
  rw [Finset.sum_range_succ'] at hrec
  have htail :
      (∑ r ∈ Finset.range 14,
        pRecCoeff (r + 1) 0 0 * uCoeff 0 (0 - ((r + 1 : ℕ) : ℤ))) =
      pRecCoeff 1 0 0 * uCoeff 0 (-1) := by
    rw [Finset.sum_range_succ']
    have hrest :
        (∑ r ∈ Finset.range 13,
          pRecCoeff (r + 1 + 1) 0 0 * uCoeff 0 (0 - ((r + 1 + 1 : ℕ) : ℤ))) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [uCoeff_lt (by omega), mul_zero]
    rw [hrest, zero_add]
    norm_num
  rw [htail, Nat.cast_zero, sub_zero, pRecCoeff_zero_eq, pRecCoeff_one_eq,
    show uCoeff 0 (-1) = 1 / 2 by simpa using uCoeff_lead 0] at hrec
  norm_num at hrec
  linarith

/-- Linear coefficient $u_{0, 1} = 31 / 4$. -/
@[simp, grind =] theorem uCoeff_zero_one : uCoeff 0 1 = 31 / 4 := by
  have hrec := uCoeff_recurrence 0 1
  rw [Finset.sum_range_succ'] at hrec
  have htail :
      (∑ r ∈ Finset.range 14,
        pRecCoeff (r + 1) 0 1 * uCoeff 0 (1 - ((r + 1 : ℕ) : ℤ))) =
      pRecCoeff 1 0 1 * uCoeff 0 0 + pRecCoeff 2 0 1 * uCoeff 0 (-1) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest :
        (∑ r ∈ Finset.range 12,
          pRecCoeff (r + 1 + 1 + 1) 0 1 * uCoeff 0 (1 - ((r + 1 + 1 + 1 : ℕ) : ℤ))) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [uCoeff_lt (by omega), mul_zero]
    rw [hrest, zero_add]
    norm_num
    ring
  have hp2 : pRecCoeff 2 0 1 = -180 := by
    rw [pRecCoeff_apply]
    norm_num
  rw [htail, Nat.cast_zero, sub_zero, pRecCoeff_zero_eq, pRecCoeff_one_eq, hp2,
    uCoeff_zero_zero, show uCoeff 0 (-1) = 1 / 2 by simpa using uCoeff_lead 0] at hrec
  norm_num at hrec
  linarith

end Papers.arxiv_2506_13375
