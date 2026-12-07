module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lindsey Knowles, Cesar Ceballos, Rodrigo
   Pena, "A Single-Equation Approach to Classifying Neuronal Operational Modes",
   arXiv:2510.01386 (v2), https://arxiv.org/abs/2510.01386v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01386.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Hodgkin–Huxley Reduction, Taylor Expansion, and ODE Nondimensionalization

Formalizes the three-step reduction of the single-compartment Hodgkin–Huxley neuron model from
`arXiv:2510.01386v2`:

1. **Hodgkin–Huxley resting equilibrium**: for the single-compartment voltage
   and gating ODEs `C dV/dt = -I_L(V) + g m h (V - E_rest)`, `dx/dt = (x^\infty(V) - x) / \tau_x`,
   with leak current `I_L(V) = g_L (V - E_rest)`, the point `(E_rest, m^\infty(E_rest),
   h^\infty(E_rest))` is an equilibrium.
2. **Fast-gating polynomial reduction (`§3.1`)**: under the fast-gating limit
   `\tau_m, \tau_h \to 0` (`m = m^\infty`, `h = h^\infty`), polynomial surrogates for `m^\infty(V)`
   and `h^\infty(V)` (or composition of a quadratic in `h^\infty` with a quadratic in `V`, yielding
   degree `≤ 4` in `V` and total current degree `≤ 2n + 3` for general degree-`n` fits) produce
   a polynomial drift `P(V)` vanishing at `E_rest`.
3. **Rest-centering Taylor expansion and chain-rule nondimensionalization**: shifting `X(t) =
V(t) - E_rest` transforms
   `dV/dt = P(V) + I(t)` to `dX/dt = Q(X) + I(t)` with `c_i = P^{(i)}(E_rest) / i!`, and
   rescaling `y(s) = X(\tau s) / \Delta V` (`\Delta V = V_th - E_rest > 0`, `\tau = |c_1|⁻¹`) gives
   exact equivalence with `dy/ds = R(y(s)) + \eta(s)` (`\beta_i = c_i \tau \Delta V^{i-1}`).

## Source correspondence

* `knowles_etal.tex`: Section 2.1, Section 2.4,
  Section 3.1 (`§3.1`), Appendix A.1, Appendix A.2,
  Appendix A.3, Appendix A.4.

## Formalization Notes

* None in the Taylor expansion or nondimensionalization derivations; see
  `README.md#formalization-notes` for
  minor index-range notation typos in Appendix A.1 (`c_2` sum starting at `k = 1`, `Q(X)` missing
  `\sum`) and Appendix A.3 (`\_\infty(V)`), and for the dynamical condition in Section 2.4.
-/

public section

open Polynomial

namespace Papers.arxiv_2510_01386

/-! ### Single-compartment Hodgkin–Huxley equilibrium and fast-gating polynomial reduction -/

/-- The single-compartment Hodgkin–Huxley membrane vector field
`(g_L (E_rest - V) + g * m * h * (V - E_rest)) / C` vanishes at rest `V = E_rest`, and the
gating derivatives `(x^\infty(V) - x) / \tau_x` vanish at `x = x^\infty(V)`. -/
theorem hh_rest_equilibrium (C gL g Erest vm km vh kh tm th : ℝ) :
    (gL * (Erest - Erest) + g * hhSteadyState vm km Erest * hhSteadyState vh kh Erest *
        (Erest - Erest)) / C = 0 ∧
      (hhSteadyState vm km Erest - hhSteadyState vm km Erest) / tm = 0 ∧
      (hhSteadyState vh kh Erest - hhSteadyState vh kh Erest) / th = 0 := by
  simp

/-- Fast-gating steady-state current `I(V) = g * m^\infty(V) * h^\infty(V) * (V - E_rest)` equals
the polynomial current `polyIonicCurrent g E_rest Pm Ph` whenever `m^\infty` and `h^\infty` are
represented by `Pm` and `Ph` (`§3.1`). -/
theorem fastGating_poly_current_eq {g Erest : ℝ} {Pm Ph : Polynomial ℝ}
    {mInf hInf : ℝ → ℝ} (hm : ∀ V, mInf V = Pm.eval V) (hh : ∀ V, hInf V = Ph.eval V)
    (V : ℝ) :
    g * mInf V * hInf V * (V - Erest) = (polyIonicCurrent g Erest Pm Ph).eval V := by
  simp [hm V, hh V]

/-- Derivative of the sigmoidal steady-state gating curve `x^\infty` at half-activation
`V = V_{1/2}` is `-(4 * k)⁻¹` (`k ≠ 0`), showing that `k` controls the slope at `x^\infty = 1/2`. -/
theorem hhSteadyState_hasDerivAt_half (vHalf : ℝ) {k : ℝ} (hk : k ≠ 0) :
    HasDerivAt (hhSteadyState vHalf k) (-(4 * k)⁻¹) vHalf := by
  have hlin : HasDerivAt (fun V ↦ (V - vHalf) / k) k⁻¹ vHalf := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id vHalf).sub_const vHalf).mul_const k⁻¹
  have hexp : HasDerivAt (fun V ↦ 1 + Real.exp ((V - vHalf) / k))
      (Real.exp ((vHalf - vHalf) / k) * k⁻¹) vHalf := by
    convert (hasDerivAt_const vHalf (1 : ℝ)).add hlin.exp using 1
    ring
  have hne : 1 + Real.exp ((vHalf - vHalf) / k) ≠ 0 := by positivity
  have hinv := hexp.inv hne
  have hfn : hhSteadyState vHalf k = fun V ↦ (1 + Real.exp ((V - vHalf) / k))⁻¹ := by
    funext V
    exact hhSteadyState_def vHalf k V
  rw [hfn]
  convert hinv using 1
  simp only [sub_self, zero_div, Real.exp_zero]
  field_simp [hk]
  ring

/-- Adjusting the constant term of any drift polynomial `P(V)` to `P - C (P(E_rest))` makes
`E_rest` an exact resting equilibrium with `c_0 = 0` while preserving every coefficient of degree
`k ≥ 1`. -/
theorem adjustConstantTerm_eval_rest (Erest : ℝ) (P : Polynomial ℝ) :
    (P - C (P.eval Erest)).eval Erest = 0 ∧
      (restCenterPoly Erest (P - C (P.eval Erest))).coeff 0 = 0 ∧
      ∀ k ≥ 1, (P - C (P.eval Erest)).coeff k = P.coeff k := by
  refine ⟨by simp, by rw [restCenterPoly_coeff_zero]; simp, fun k hk ↦ ?_⟩
  have hk0 : k ≠ 0 := by omega
  simp [Polynomial.coeff_C, hk0]

/-- When `m^\infty = P_2(h^\infty)` with `deg(P_2) ≤ 2` and `h^\infty = Q_2(V)` with
`deg(Q_2) ≤ 2`, the composite activation polynomial `P_2.comp Q_2` has degree `≤ 4`, so
`I(V) = g * m(V) * h(V) * (V - E_rest)` has degree `≤ 7` (`2n + 3` for `n = 2`, `§3.1`). -/
theorem quadratic_composite_current_natDegree_le (g Erest : ℝ) (PmOfH Qh : Polynomial ℝ)
    (hm : PmOfH.natDegree ≤ 2) (hh : Qh.natDegree ≤ 2) :
    (polyIonicCurrent g Erest (PmOfH.comp Qh) Qh).natDegree ≤ 7 := by
  have hcomp : (PmOfH.comp Qh).natDegree ≤ 4 := by
    calc
      (PmOfH.comp Qh).natDegree ≤ PmOfH.natDegree * Qh.natDegree := natDegree_comp_le
      _ ≤ 2 * 2 := Nat.mul_le_mul hm hh
      _ = 4 := rfl
  have hdeg := polyIonicCurrent_natDegree_le g Erest (PmOfH.comp Qh) Qh
  omega

/-- General degree bound for `2n + 3` polynomial current reduction (`§3.1`, Eq. (11)): if `Ph`
has degree `≤ 2` and `Pm = P_n(Ph)` with `deg P_n ≤ n`, then
`deg(polyIonicCurrent g E_rest Pm Ph) ≤ 2n + 3`. -/
theorem general_composite_current_natDegree_le (g Erest : ℝ) {n : ℕ}
    (PmOfH Qh : Polynomial ℝ) (hm : PmOfH.natDegree ≤ n) (hh : Qh.natDegree ≤ 2) :
    (polyIonicCurrent g Erest (PmOfH.comp Qh) Qh).natDegree ≤ 2 * n + 3 := by
  have hcomp : (PmOfH.comp Qh).natDegree ≤ 2 * n := by
    calc
      (PmOfH.comp Qh).natDegree ≤ PmOfH.natDegree * Qh.natDegree := natDegree_comp_le
      _ ≤ n * 2 := Nat.mul_le_mul hm hh
      _ = 2 * n := Nat.mul_comm n 2
  have hdeg := polyIonicCurrent_natDegree_le g Erest (PmOfH.comp Qh) Qh
  omega

/-- Direct degree bound for `I(V) = g * m^\infty(V) * h^\infty(V) * (V - E_rest)` when
`m^\infty(V) = ∑_{k=1}^n a_k V^k` (`deg Pm ≤ n`) and `h^\infty` has degree `≤ n + 2` (or
`deg Pm ≤ 2n` and `deg Ph ≤ 2`): if `Pm.natDegree + Ph.natDegree ≤ 2 * n + 2`, then
`deg(polyIonicCurrent g E_rest Pm Ph) ≤ 2 * n + 3` (`§3.1`, Eqs. (9)–(11)). -/
theorem polyIonicCurrent_natDegree_le_two_mul_add_three (g Erest : ℝ) {n : ℕ}
    (Pm Ph : Polynomial ℝ) (hsum : Pm.natDegree + Ph.natDegree ≤ 2 * n + 2) :
    (polyIonicCurrent g Erest Pm Ph).natDegree ≤ 2 * n + 3 := by
  have hdeg := polyIonicCurrent_natDegree_le g Erest Pm Ph
  omega

/-- Explicit summation expansion of a fast-gating monomial sum
`I(V) = (∑_{k=0}^n a_k V^{k+1})(V - E_rest)` (`§3.1`, Eq. (10)): writing `Pm = ∑ k, a_k X^k`
and `Ph = X`, `polyIonicCurrent 1 E_rest Pm X` evaluates identically to
`∑_{k=0}^n a_k V^{k+1} * (V - E_rest)`. -/
theorem fastGating_monomial_sum_eq (Erest : ℝ) (n : ℕ) (a : ℕ → ℝ) (V : ℝ) :
    (polyIonicCurrent 1 Erest
      (∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (a k)) X).eval V =
      (∑ k ∈ Finset.range (n + 1), a k * V ^ (k + 1)) * (V - Erest) := by
  rw [polyIonicCurrent_eval, one_mul, Polynomial.eval_X]
  have hsum :
      (∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (a k)).eval V =
        ∑ k ∈ Finset.range (n + 1), a k * V ^ k := by
    change (Polynomial.evalRingHom V)
        (∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (a k)) = _
    rw [map_sum]
    simp [Polynomial.eval_monomial]
  rw [hsum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ, mul_assoc]

/-- Equivalence between `τ = |c_1|⁻¹` and `1 / |(restCenterPoly E_rest P).derivative.eval 0|`
(`Appendix A.4`). -/
theorem nondim_timescale_eq_inv_abs_deriv_zero (Erest : ℝ) (P : Polynomial ℝ) :
    |(restCenterPoly Erest P).coeff 1|⁻¹ =
      1 / |(restCenterPoly Erest P).derivative.eval 0| := by
  have hder : (restCenterPoly Erest P).derivative.eval 0 = (restCenterPoly Erest P).coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [hder, one_div]

/-! ### Rest-centering Taylor expansion -/

/-- Taylor shift of the polynomial drift ODE: if `V` solves
`dV/dt = P(V) + I(t)` at time `t`, then the rest-shifted coordinate `X(u) = V(u) - E_rest`
solves `dX/dt = (restCenterPoly E_rest P).eval (X(t)) + I(t)`. -/
theorem hasDerivAt_shift_eq_restCenterPoly {V I : ℝ → ℝ} {Erest t : ℝ} (P : Polynomial ℝ)
    (hV : HasDerivAt V (P.eval (V t) + I t) t) :
    HasDerivAt (fun u ↦ V u - Erest)
      ((restCenterPoly Erest P).eval (V t - Erest) + I t) t := by
  rw [restCenterPoly_eval]
  convert hV.sub (hasDerivAt_const t Erest) using 1
  ring

/-- Converse of `hasDerivAt_shift_eq_restCenterPoly`: any solution `X` of the rest-centered
polynomial ODE lifts back to a solution `V(u) = X(u) + E_rest` of the original ODE. -/
theorem hasDerivAt_unshift_of_restCenterPoly {X I : ℝ → ℝ} {Erest t : ℝ} (P : Polynomial ℝ)
    (hX : HasDerivAt X ((restCenterPoly Erest P).eval (X t) + I t) t) :
    HasDerivAt (fun u ↦ X u + Erest) (P.eval (X t + Erest) + I t) t := by
  rw [← restCenterPoly_eval_add]
  convert hX.add (hasDerivAt_const t Erest) using 1
  ring

/-- Explicit polynomial expansion `Q(X) = ∑_{i=0}^n c_i X^i` with `c_0 = 0` when `P(E_rest) = 0`. -/
theorem restCenterPoly_eval_eq_sum_from_one {Erest : ℝ} {P : Polynomial ℝ}
    (hrest : P.eval Erest = 0) (X : ℝ) :
    (restCenterPoly Erest P).eval X =
      ∑ i ∈ Finset.Icc 1 P.natDegree, (restCenterPoly Erest P).coeff i * X ^ i := by
  rw [Polynomial.eval_eq_sum_range]
  have hdeg : (restCenterPoly Erest P).natDegree = P.natDegree := by
    rw [restCenterPoly_def, Polynomial.natDegree_taylor]
  rw [hdeg]
  cases P.natDegree with
  | zero =>
    simp [hrest]
  | succ n =>
    rw [Finset.sum_range_succ']
    have hc0 : (restCenterPoly Erest P).coeff 0 = 0 := by
      simpa [restCenterPoly_coeff_zero] using hrest
    simp only [pow_zero, mul_one, hc0, add_zero]
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ h
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Explicit formula for `c_1 = P'(E_rest)` in terms of original polynomial coefficients
`∑_{k=1}^n k a_k E_rest^{k-1}`. -/
theorem restCenterPoly_coeff_one_eq_sum (Erest : ℝ) (P : Polynomial ℝ) :
    (restCenterPoly Erest P).coeff 1 =
      ∑ k ∈ Finset.Icc 1 P.natDegree, (k : ℝ) * P.coeff k * Erest ^ (k - 1) := by
  rw [restCenterPoly_coeff_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Nat.choose_one_right]

/-- Explicit formula for `c_2 = (1/2) P''(E_rest)` in terms of original coefficients
`∑_{k=2}^n (k(k-1)/2) a_k E_rest^{k-2}`. Note that the `k = 1` term in
the paper's Appendix A.1 display vanishes (`1*(1-1)/2 = 0`), so the sum cleanly starts at
`k = 2` (`README.md#formalization-notes`). -/
theorem restCenterPoly_coeff_two_eq_sum (Erest : ℝ) (P : Polynomial ℝ) :
    (restCenterPoly Erest P).coeff 2 =
      ∑ k ∈ Finset.Icc 2 P.natDegree,
        ((k * (k - 1) : ℕ) : ℝ) / 2 * P.coeff k * Erest ^ (k - 2) := by
  rw [restCenterPoly_coeff_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.choose_two_right]
  have hdvd : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
  rcases hdvd with ⟨m, hm⟩
  have hdiv : k * (k - 1) / 2 = m := by omega
  rw [hdiv, hm]
  push_cast
  ring

/-! ### Chain rule for nondimensionalization -/

/-- Forward chain-rule equivalence: if `X(t)` solves
`dX/dt = Q(X(t)) + I(t)` where `Q(0) = 0` and `\Delta V ≠ 0`, then the rescaled function
`y(s) = X(\tau * s) / \Delta V` (`\tau = |c_1|⁻¹`) satisfies
`dy/ds = (nondimPoly c_1 \Delta V Q).eval (y(s)) + nondimInput c_1 \Delta V I s`. -/
theorem hasDerivAt_nondim_of_restCentered {X I : ℝ → ℝ} {c1 dV s : ℝ}
    (hdV : dV ≠ 0) {Q : Polynomial ℝ} (hQ0 : Q.eval 0 = 0)
    (hX : HasDerivAt X (Q.eval (X (|c1|⁻¹ * s)) + I (|c1|⁻¹ * s)) (|c1|⁻¹ * s)) :
    HasDerivAt (fun u ↦ X (|c1|⁻¹ * u) / dV)
      ((nondimPoly c1 dV Q).eval (X (|c1|⁻¹ * s) / dV) + nondimInput c1 dV I s) s := by
  have hinner : HasDerivAt (fun u ↦ |c1|⁻¹ * u) |c1|⁻¹ s := by
    simpa using (hasDerivAt_id s).const_mul |c1|⁻¹
  have hcomp : HasDerivAt (fun u ↦ X (|c1|⁻¹ * u))
      ((Q.eval (X (|c1|⁻¹ * s)) + I (|c1|⁻¹ * s)) * |c1|⁻¹) s :=
    hX.comp s hinner
  have hdiv : HasDerivAt (fun u ↦ X (|c1|⁻¹ * u) / dV)
      (((Q.eval (X (|c1|⁻¹ * s)) + I (|c1|⁻¹ * s)) * |c1|⁻¹) / dV) s := by
    simpa [div_eq_mul_inv] using hcomp.mul_const dV⁻¹
  have hrhs : ((Q.eval (X (|c1|⁻¹ * s)) + I (|c1|⁻¹ * s)) * |c1|⁻¹) / dV =
      (nondimPoly c1 dV Q).eval (X (|c1|⁻¹ * s) / dV) + nondimInput c1 dV I s := by
    rw [nondimPoly_eval_eq hdV hQ0, nondimInput_def]
    have hmul : dV * (X (|c1|⁻¹ * s) / dV) = X (|c1|⁻¹ * s) := mul_div_cancel₀ _ hdV
    rw [hmul]
    ring
  rwa [hrhs] at hdiv

/-- Reverse chain-rule equivalence: any solution `y(s)` of the
nondimensionalized ODE `dy/ds = R(y(s)) + \eta(s)` transforms via
`X(t) = \Delta V * y(t / \tau)` (`\tau = |c_1|⁻¹`) into a solution of the dimensional
rest-centered ODE `dX/dt = Q(X(t)) + I(t)`. -/
theorem hasDerivAt_restCentered_of_nondim {y I : ℝ → ℝ} {c1 dV t : ℝ} (hc1 : c1 ≠ 0)
    (hdV : dV ≠ 0) {Q : Polynomial ℝ} (hQ0 : Q.eval 0 = 0)
    (hy : HasDerivAt y
      ((nondimPoly c1 dV Q).eval (y (t / |c1|⁻¹)) + nondimInput c1 dV I (t / |c1|⁻¹))
      (t / |c1|⁻¹)) :
    HasDerivAt (fun u ↦ dV * y (u / |c1|⁻¹)) (Q.eval (dV * y (t / |c1|⁻¹)) + I t) t := by
  have htau : |c1|⁻¹ ≠ 0 := inv_ne_zero (abs_ne_zero.mpr hc1)
  have hinner : HasDerivAt (fun u ↦ u / |c1|⁻¹) (|c1|⁻¹)⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (|c1|⁻¹)⁻¹
  have hcomp : HasDerivAt (fun u ↦ y (u / |c1|⁻¹))
      (((nondimPoly c1 dV Q).eval (y (t / |c1|⁻¹)) +
        nondimInput c1 dV I (t / |c1|⁻¹)) * (|c1|⁻¹)⁻¹) t :=
    hy.comp t hinner
  have hmul : HasDerivAt (fun u ↦ dV * y (u / |c1|⁻¹))
      (dV * (((nondimPoly c1 dV Q).eval (y (t / |c1|⁻¹)) +
        nondimInput c1 dV I (t / |c1|⁻¹)) * (|c1|⁻¹)⁻¹)) t :=
    hcomp.const_mul dV
  have hrhs : dV * (((nondimPoly c1 dV Q).eval (y (t / |c1|⁻¹)) +
        nondimInput c1 dV I (t / |c1|⁻¹)) * (|c1|⁻¹)⁻¹) =
      Q.eval (dV * y (t / |c1|⁻¹)) + I t := by
    rw [nondimPoly_eval_eq hdV hQ0, nondimInput_def]
    have hmul_cancel : |c1|⁻¹ * (t / |c1|⁻¹) = t := mul_div_cancel₀ t htau
    rw [hmul_cancel]
    field_simp [hdV, htau]
  rwa [hrhs] at hmul

/-- Combined rest-centering and nondimensionalization theorem: starting from a voltage
trajectory `V(t)` solving `dV/dt = P(V) + I(t)`
around an equilibrium `E_rest` (`P(E_rest) = 0`) with nonzero leak `c_1 = P'(E_rest) ≠ 0` and
positive threshold gap `\Delta V = V_th - E_rest > 0`, the dimensionless variable
`y(s) = (V(|c_1|⁻¹ * s) - E_rest) / \Delta V` solves
`dy/ds = R(y(s)) + \eta(s)` with `R(0) = 0`, `\beta_1 = ±1`, and preserved nonlinear order `m`. -/
theorem full_reduction_ode_and_normal_form {V I : ℝ → ℝ} {Erest Vth s : ℝ}
    (P : Polynomial ℝ) (hrest : P.eval Erest = 0)
    (hc1 : (restCenterPoly Erest P).coeff 1 ≠ 0) (hVth : Erest < Vth)
    (hV : HasDerivAt V (P.eval (V (|(restCenterPoly Erest P).coeff 1|⁻¹ * s)) +
      I (|(restCenterPoly Erest P).coeff 1|⁻¹ * s))
      (|(restCenterPoly Erest P).coeff 1|⁻¹ * s)) :
    let Q := restCenterPoly Erest P
    let dV := Vth - Erest
    let R := nondimPoly (Q.coeff 1) dV Q
    HasDerivAt (fun u ↦ (V (|Q.coeff 1|⁻¹ * u) - Erest) / dV)
      (R.eval ((V (|Q.coeff 1|⁻¹ * s) - Erest) / dV) + nondimInput (Q.coeff 1) dV I s) s ∧
    R.eval 0 = 0 ∧
    (R.coeff 1 = -1 ∨ R.coeff 1 = 1) ∧
    lowestNonlinearIndex R = lowestNonlinearIndex Q := by
  intro Q dV R
  have hdV_pos : 0 < dV := sub_pos.mpr hVth
  have hQ0 : Q.eval 0 = 0 := by
    change (restCenterPoly Erest P).eval 0 = 0
    rw [restCenterPoly_eval_add, zero_add, hrest]
  have hX : HasDerivAt (fun t ↦ V t - Erest)
      (Q.eval (V (|Q.coeff 1|⁻¹ * s) - Erest) + I (|Q.coeff 1|⁻¹ * s))
      (|Q.coeff 1|⁻¹ * s) :=
    hasDerivAt_shift_eq_restCenterPoly P hV
  refine ⟨hasDerivAt_nondim_of_restCentered hdV_pos.ne' hQ0 hX, nondimPoly_eval_zero _ _ _,
    ?_, lowestNonlinearIndex_nondimPoly hc1 hdV_pos Q⟩
  rw [nondimPoly_coeff]
  rcases lt_or_gt_of_ne hc1 with hneg | hpos
  · exact Or.inl (nondimCoeff_one_of_neg hneg dV)
  · exact Or.inr (nondimCoeff_one_of_pos hpos dV)

/-- Dimensionless subthreshold coordinate correspondence: for `E_rest < V_th`,
`y = (V - E_rest) / (V_th - E_rest)` lies in `[0, 1]` iff `V ∈ [E_rest, V_th]`, with `y = 0` at
rest `V = E_rest` and `y = 1` at threshold `V = V_th`. -/
theorem nondimCoord_mem_Icc_iff {Erest Vth V : ℝ} (hVth : Erest < Vth) :
    (V - Erest) / (Vth - Erest) ∈ Set.Icc (0 : ℝ) 1 ↔ V ∈ Set.Icc Erest Vth := by
  have hdV : 0 < Vth - Erest := sub_pos.mpr hVth
  simp only [Set.mem_Icc, le_div_iff₀ hdV, div_le_iff₀ hdV, zero_mul, one_mul]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

end Papers.arxiv_2510_01386
