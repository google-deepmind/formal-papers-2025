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

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Definitions for the Rest-Centered Nondimensional Polynomial Neuron Reduction

Core definitions and algebraic/analytic APIs for the single-compartment Hodgkin–Huxley
polynomial reduction of Knowles, Ceballos, and Pena (`arXiv:2510.01386v2`).

## Main declarations

* `hhSteadyState`: sigmoidal steady-state gating curve `1 / (1 + exp((V - V_{1/2}) / k))`.
* `polyIonicCurrent`: polynomial ionic current `g * Pm * Ph * (X - C E_rest)` vanishing at rest.
* `restCenterPoly`: rest-centered drift polynomial `Polynomial.taylor E_rest P`.
* `nondimCoeff`, `nondimPoly`, `nondimInput`: dimensionless polynomial drift coefficients
  `\beta_i = c_i \tau (\Delta V)^{i-1}`, polynomial `R(y)`, and rescaled drive `\eta(s)`.
* `HasNonlinearity`, `lowestNonlinearIndex`, `lowestNonlinearCoeff`: smallest nonlinear order
  `m = min { j \ge 2 : \beta_j \ne 0 }` and its coefficient `\beta_m`.

## Source correspondence

* `knowles_etal.tex`, Section 2.1,
  Section 2.4, Section 3.1, and Appendix A.1–A.4.

## Formalization Notes

* See `README.md#formalization-notes` for the global sign hypotheses added in Section 2.4
  (`R(1) > 0` and `\beta_j \ge 0` for integrators, `\beta_j \le 0` for global detectors)
  and Appendix A.1/A.3 notation normalizations.
-/

public section

open Polynomial Finset

namespace Papers.arxiv_2510_01386

/-! ### Sigmoidal steady-state gating and polynomial ionic current -/

/-- Steady-state sigmoidal activation/inactivation function
`x^\infty(V) = (1 + exp((V - V_{1/2}) / k))⁻¹`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hhSteadyState (vHalf k V : ℝ) : ℝ :=
  (1 + Real.exp ((V - vHalf) / k))⁻¹

theorem hhSteadyState_def (vHalf k V : ℝ) :
    hhSteadyState vHalf k V = (1 + Real.exp ((V - vHalf) / k))⁻¹ :=
  rfl

/-- At the half-activation potential `V = V_{1/2}`, `x^\infty(V_{1/2}) = 1 / 2`. -/
@[simp]
theorem hhSteadyState_half (vHalf k : ℝ) :
    hhSteadyState vHalf k vHalf = 1 / 2 := by
  simp [hhSteadyState_def]
  norm_num

/-- The steady-state gating curve is strictly positive everywhere. -/
theorem hhSteadyState_pos (vHalf k V : ℝ) :
    0 < hhSteadyState vHalf k V := by
  rw [hhSteadyState_def, inv_pos]
  linarith [Real.exp_pos ((V - vHalf) / k)]

/-- The steady-state gating curve is strictly bounded above by `1`. -/
theorem hhSteadyState_lt_one (vHalf k V : ℝ) :
    hhSteadyState vHalf k V < 1 := by
  rw [hhSteadyState_def, inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos ((V - vHalf) / k)]

/-- Odd reflection symmetry `x^\infty(V) + x^\infty(2 V_{1/2} - V) = 1` around `(V_{1/2}, 1/2)`. -/
theorem hhSteadyState_symm (vHalf k V : ℝ) :
    hhSteadyState vHalf k V + hhSteadyState vHalf k (2 * vHalf - V) = 1 := by
  rw [hhSteadyState_def, hhSteadyState_def]
  have harg : (2 * vHalf - V - vHalf) / k = -((V - vHalf) / k) := by ring
  rw [harg, Real.exp_neg]
  have hexp : 0 < Real.exp ((V - vHalf) / k) := Real.exp_pos _
  field_simp [hexp.ne']
  ring

/-- For positive slope factor `k > 0`, the sigmoidal gating curve is strictly decreasing. -/
theorem hhSteadyState_strictAnti {vHalf k : ℝ} (hk : 0 < k) :
    StrictAnti (hhSteadyState vHalf k) := by
  intro V₁ V₂ hV
  rw [hhSteadyState_def, hhSteadyState_def]
  have hpos : 0 < 1 + Real.exp ((V₁ - vHalf) / k) := by
    linarith [Real.exp_pos ((V₁ - vHalf) / k)]
  refine inv_strictAnti₀ hpos ?_
  gcongr

/-- For negative slope factor `k < 0`, the sigmoidal gating curve is strictly increasing. -/
theorem hhSteadyState_strictMono {vHalf k : ℝ} (hk : k < 0) :
    StrictMono (hhSteadyState vHalf k) := by
  intro V₁ V₂ hV
  rw [hhSteadyState_def, hhSteadyState_def]
  have hpos : 0 < 1 + Real.exp ((V₂ - vHalf) / k) := by
    linarith [Real.exp_pos ((V₂ - vHalf) / k)]
  refine inv_strictAnti₀ hpos ?_
  have hkinv : k⁻¹ < 0 := inv_lt_zero.mpr hk
  have hdiv : (V₂ - vHalf) / k < (V₁ - vHalf) / k := by
    simpa [div_eq_mul_inv] using mul_lt_mul_of_neg_right (sub_lt_sub_right hV vHalf) hkinv
  linarith [Real.exp_lt_exp.mpr hdiv]

/-- Polynomial ionic current `I(V) = g * Pm(V) * Ph(V) * (V - E_rest)` obtained by replacing
gating variables with voltage polynomials (`§3.1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def polyIonicCurrent (g Erest : ℝ) (Pm Ph : Polynomial ℝ) : Polynomial ℝ :=
  C g * Pm * Ph * (X - C Erest)

theorem polyIonicCurrent_def (g Erest : ℝ) (Pm Ph : Polynomial ℝ) :
    polyIonicCurrent g Erest Pm Ph = C g * Pm * Ph * (X - C Erest) :=
  rfl

/-- Evaluating `polyIonicCurrent` at any voltage `V`. -/
@[simp]
theorem polyIonicCurrent_eval (g Erest : ℝ) (Pm Ph : Polynomial ℝ) (V : ℝ) :
    (polyIonicCurrent g Erest Pm Ph).eval V =
      g * Pm.eval V * Ph.eval V * (V - Erest) := by
  simp [polyIonicCurrent_def]

/-- The polynomial ionic current vanishes at the resting potential `V = E_rest`. -/
theorem polyIonicCurrent_eval_rest (g Erest : ℝ) (Pm Ph : Polynomial ℝ) :
    (polyIonicCurrent g Erest Pm Ph).eval Erest = 0 := by
  simp

/-- Degree upper bound for the polynomial ionic current `g * Pm * Ph * (X - C E_rest)`. -/
theorem polyIonicCurrent_natDegree_le (g Erest : ℝ) (Pm Ph : Polynomial ℝ) :
    (polyIonicCurrent g Erest Pm Ph).natDegree ≤ Pm.natDegree + Ph.natDegree + 1 := by
  rw [polyIonicCurrent_def]
  calc
    (C g * Pm * Ph * (X - C Erest)).natDegree
        ≤ (C g * Pm * Ph).natDegree + (X - C Erest).natDegree := natDegree_mul_le
    _ ≤ (C g * Pm).natDegree + Ph.natDegree + 1 := by
        gcongr
        · exact natDegree_mul_le
        · simp
    _ ≤ (C g).natDegree + Pm.natDegree + Ph.natDegree + 1 := by
        gcongr
        exact natDegree_mul_le
    _ = Pm.natDegree + Ph.natDegree + 1 := by simp

/-! ### Rest-centering Taylor expansion -/

/-- Rest-centered polynomial `Q(X) = P(X + E_rest)` defined via `Polynomial.taylor`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def restCenterPoly {R : Type*} [CommRing R] (Erest : R)
    (P : Polynomial R) : Polynomial R :=
  Polynomial.taylor Erest P

theorem restCenterPoly_def {R : Type*} [CommRing R] (Erest : R) (P : Polynomial R) :
    restCenterPoly Erest P = Polynomial.taylor Erest P :=
  rfl

/-- Evaluating the rest-centered polynomial at the shifted coordinate `X = V - E_rest` recovers
`P(V)` identically. -/
@[simp]
theorem restCenterPoly_eval {R : Type*} [CommRing R] (Erest V : R) (P : Polynomial R) :
    (restCenterPoly Erest P).eval (V - Erest) = P.eval V := by
  rw [restCenterPoly_def, Polynomial.taylor_apply, Polynomial.eval_comp]
  simp

/-- Evaluating `restCenterPoly E_rest P` at `X` equals `P.eval (X + E_rest)`. -/
theorem restCenterPoly_eval_add {R : Type*} [CommRing R] (Erest X : R) (P : Polynomial R) :
    (restCenterPoly Erest P).eval X = P.eval (X + Erest) := by
  rw [restCenterPoly_def, Polynomial.taylor_apply, Polynomial.eval_comp]
  simp

/-- The `i`-th coefficient of `restCenterPoly E_rest P` is `(hasseDeriv i P).eval E_rest`. -/
@[simp]
theorem restCenterPoly_coeff_hasse {R : Type*} [CommRing R] (Erest : R) (P : Polynomial R)
    (i : ℕ) :
    (restCenterPoly Erest P).coeff i = (Polynomial.hasseDeriv i P).eval Erest := by
  rw [restCenterPoly_def, Polynomial.taylor_coeff]

/-- Constant term `c_0 = P(E_rest)`. -/
theorem restCenterPoly_coeff_zero {R : Type*} [CommRing R] (Erest : R) (P : Polynomial R) :
    (restCenterPoly Erest P).coeff 0 = P.eval Erest := by
  rw [restCenterPoly_def, Polynomial.taylor_coeff_zero]

/-- Linear rest slope `c_1 = P'(E_rest)`. -/
theorem restCenterPoly_coeff_one {R : Type*} [CommRing R] (Erest : R) (P : Polynomial R) :
    (restCenterPoly Erest P).coeff 1 = P.derivative.eval Erest := by
  rw [restCenterPoly_def, Polynomial.taylor_coeff_one]

/-- Top coefficient `c_n = P.leadingCoeff` at `n = P.natDegree`. -/
theorem restCenterPoly_coeff_natDegree {R : Type*} [CommRing R] (Erest : R) (P : Polynomial R) :
    (restCenterPoly Erest P).coeff P.natDegree = P.leadingCoeff := by
  rw [restCenterPoly_def, Polynomial.coeff_taylor_natDegree]

/-- Vanishing of `c_i` above `P.natDegree`. -/
theorem restCenterPoly_coeff_gt_natDegree {R : Type*} [CommRing R] (Erest : R) (P : Polynomial R)
    {i : ℕ} (hi : P.natDegree < i) :
    (restCenterPoly Erest P).coeff i = 0 := by
  rw [restCenterPoly_coeff_hasse, Polynomial.hasseDeriv_eq_zero_of_lt_natDegree P i hi,
    Polynomial.eval_zero]

/-- Rest equilibrium condition: `c_0 = 0 ↔ P(E_rest) = 0`. -/
theorem restCenterPoly_coeff_zero_eq_zero_iff {R : Type*} [CommRing R] (Erest : R)
    (P : Polynomial R) :
    (restCenterPoly Erest P).coeff 0 = 0 ↔ P.eval Erest = 0 := by
  rw [restCenterPoly_coeff_zero]

/-- Over a field of characteristic zero, `c_i = (i!)⁻¹ * iteratedDeriv i (P.eval) E_rest`. -/
theorem restCenterPoly_coeff_iteratedDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] (Erest : 𝕜) (P : Polynomial 𝕜) (i : ℕ) :
    (restCenterPoly Erest P).coeff i =
      ((i.factorial : 𝕜))⁻¹ * iteratedDeriv i (fun v ↦ P.eval v) Erest := by
  rw [Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv, ← restCenterPoly_coeff_hasse]
  have hfac : (i.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  field_simp [hfac]

/-- Explicit binomial coefficient sum `c_i = ∑_{k ∈ Icc i n} C(k, i) * a_k * E_rest^{k - i}`
for `n = P.natDegree`. -/
theorem restCenterPoly_coeff_sum {R : Type*} [CommRing R] (Erest : R) (P : Polynomial R) (i : ℕ) :
    (restCenterPoly Erest P).coeff i =
      ∑ k ∈ Finset.Icc i P.natDegree,
        (Nat.choose k i : R) * P.coeff k * Erest ^ (k - i) := by
  rw [restCenterPoly_coeff_hasse, Polynomial.hasseDeriv_apply, Polynomial.eval_sum,
    Polynomial.sum_def]
  simp only [Polynomial.eval_monomial]
  have hsub : P.support ⊆ Finset.range (P.natDegree + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
  rw [Finset.sum_subset hsub]
  · have hrange : Finset.range (P.natDegree + 1) =
        Finset.filter (fun k ↦ i ≤ k) (Finset.range (P.natDegree + 1)) ∪
          Finset.filter (fun k ↦ ¬ i ≤ k) (Finset.range (P.natDegree + 1)) :=
      (Finset.filter_union_filter_not_eq _ _).symm
    rw [hrange, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
    have hzero :
        ∑ k ∈ Finset.filter (fun k ↦ ¬ i ≤ k) (Finset.range (P.natDegree + 1)),
          (Nat.choose k i : R) * P.coeff k * Erest ^ (k - i) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlt : k < i := Nat.not_le.mp (Finset.mem_filter.mp hk).2
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [hzero, add_zero]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  · intro k _ hk_not
    simp [Polynomial.notMem_support_iff.mp hk_not]

/-! ### Nondimensionalization -/

/-- Dimensionless polynomial coefficients `\beta_0 = 0` and
`\beta_i = c_i * |c_1|⁻¹ * (\Delta V)^{i-1}` for `i ≥ 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nondimCoeff (c1 dV : ℝ) (Q : Polynomial ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else Q.coeff i * |c1|⁻¹ * dV ^ (i - 1)

theorem nondimCoeff_def (c1 dV : ℝ) (Q : Polynomial ℝ) (i : ℕ) :
    nondimCoeff c1 dV Q i =
      if i = 0 then 0 else Q.coeff i * |c1|⁻¹ * dV ^ (i - 1) :=
  rfl

@[simp]
theorem nondimCoeff_zero (c1 dV : ℝ) (Q : Polynomial ℝ) :
    nondimCoeff c1 dV Q 0 = 0 := by
  simp [nondimCoeff_def]

@[simp]
theorem nondimCoeff_succ (c1 dV : ℝ) (Q : Polynomial ℝ) (i : ℕ) :
    nondimCoeff c1 dV Q (i + 1) = Q.coeff (i + 1) * |c1|⁻¹ * dV ^ i := by
  simp [nondimCoeff_def]

/-- Dimensionless drift polynomial `R(y) = ∑_{i=1}^n \beta_i y^i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nondimPoly (c1 dV : ℝ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i (nondimCoeff c1 dV Q i)

theorem nondimPoly_def (c1 dV : ℝ) (Q : Polynomial ℝ) :
    nondimPoly c1 dV Q =
      ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i (nondimCoeff c1 dV Q i) :=
  rfl

/-- Dimensionless external input `\eta(s) = (\tau / \Delta V) * I(\tau * s)` with
`\tau = |c_1|⁻¹`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nondimInput (c1 dV : ℝ) (I : ℝ → ℝ) (s : ℝ) : ℝ :=
  |c1|⁻¹ / dV * I (|c1|⁻¹ * s)

theorem nondimInput_def (c1 dV : ℝ) (I : ℝ → ℝ) (s : ℝ) :
    nondimInput c1 dV I s = |c1|⁻¹ / dV * I (|c1|⁻¹ * s) :=
  rfl

/-- Coefficient extraction for `nondimPoly c1 dV Q`. -/
@[simp]
theorem nondimPoly_coeff (c1 dV : ℝ) (Q : Polynomial ℝ) (i : ℕ) :
    (nondimPoly c1 dV Q).coeff i = nondimCoeff c1 dV Q i := by
  rw [nondimPoly_def]
  change (Polynomial.lcoeff ℝ i)
      (∑ j ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial j (nondimCoeff c1 dV Q j)) =
    nondimCoeff c1 dV Q i
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hi : i < Q.natDegree + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Polynomial.coeff_monomial, hji]
    · intro hi_not
      exact False.elim (hi_not (Finset.mem_range.mpr hi))
  · have hgt : Q.natDegree < i := by omega
    rw [Finset.sum_eq_zero]
    · simp only [nondimCoeff_def]
      split_ifs with h0
      · rfl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, zero_mul]
    · intro j hj
      have hj_lt : j < Q.natDegree + 1 := Finset.mem_range.mp hj
      have hji : j ≠ i := by omega
      simp [Polynomial.coeff_monomial, hji]

/-- Evaluation of `nondimPoly` at `y = 0` is always `0`. -/
@[simp]
theorem nondimPoly_eval_zero (c1 dV : ℝ) (Q : Polynomial ℝ) :
    (nondimPoly c1 dV Q).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, nondimPoly_coeff, nondimCoeff_zero]

/-- For a rest-centered polynomial `Q` (`Q.eval 0 = 0`) and nonzero voltage scale `\Delta V ≠ 0`,
`R(y) = (|c_1|⁻¹ / \Delta V) * Q(\Delta V * y)`. -/
theorem nondimPoly_eval_eq {c1 dV : ℝ} (hdV : dV ≠ 0) {Q : Polynomial ℝ}
    (hQ0 : Q.eval 0 = 0) (y : ℝ) :
    (nondimPoly c1 dV Q).eval y = |c1|⁻¹ / dV * Q.eval (dV * y) := by
  rw [nondimPoly_def]
  change (Polynomial.evalRingHom y)
      (∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i (nondimCoeff c1 dV Q i)) =
    |c1|⁻¹ / dV * Q.eval (dV * y)
  rw [map_sum, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  simp only [Polynomial.coe_evalRingHom]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_monomial]
  cases i with
  | zero =>
    have hc0 : Q.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    simp [hc0]
  | succ k =>
    simp only [nondimCoeff_succ, mul_pow, pow_succ]
    field_simp [hdV]

/-- When `c_1 = Q.coeff 1 ≠ 0`, the linear coefficient `\beta_1 = c_1 * |c_1|⁻¹` equals `±1`. -/
theorem nondimCoeff_one_eq_div_abs (dV : ℝ) (Q : Polynomial ℝ) :
    nondimCoeff (Q.coeff 1) dV Q 1 = Q.coeff 1 / |Q.coeff 1| := by
  simp [div_eq_mul_inv]

/-- Negative rest slope `c_1 < 0` normalizes to `\beta_1 = -1`. -/
theorem nondimCoeff_one_of_neg {Q : Polynomial ℝ} (hc1 : Q.coeff 1 < 0) (dV : ℝ) :
    nondimCoeff (Q.coeff 1) dV Q 1 = -1 := by
  rw [nondimCoeff_one_eq_div_abs, abs_of_neg hc1]
  have hne : Q.coeff 1 ≠ 0 := hc1.ne
  field_simp [hne]

/-- Positive rest slope `c_1 > 0` normalizes to `\beta_1 = +1`. -/
theorem nondimCoeff_one_of_pos {Q : Polynomial ℝ} (hc1 : 0 < Q.coeff 1) (dV : ℝ) :
    nondimCoeff (Q.coeff 1) dV Q 1 = 1 := by
  rw [nondimCoeff_one_eq_div_abs, abs_of_pos hc1]
  have hne : Q.coeff 1 ≠ 0 := hc1.ne'
  field_simp [hne]

/-- Sign preservation for every `i ≥ 1` when `c_1 ≠ 0` and `\Delta V > 0`. -/
theorem nondimCoeff_pos_iff {c1 dV : ℝ} (hc1 : c1 ≠ 0) (hdV : 0 < dV)
    (Q : Polynomial ℝ) {i : ℕ} (hi : 1 ≤ i) :
    0 < nondimCoeff c1 dV Q i ↔ 0 < Q.coeff i := by
  have hi0 : i ≠ 0 := by omega
  rw [nondimCoeff_def, ite_eq_right hi0]
  have hscale : 0 < |c1|⁻¹ * dV ^ (i - 1) :=
    mul_pos (inv_pos.mpr (abs_pos.mpr hc1)) (pow_pos hdV _)
  rw [mul_assoc]
  exact mul_pos_iff_of_pos_right hscale

/-- Negative sign preservation for every `i ≥ 1` when `c_1 ≠ 0` and `\Delta V > 0`. -/
theorem nondimCoeff_neg_iff {c1 dV : ℝ} (hc1 : c1 ≠ 0) (hdV : 0 < dV)
    (Q : Polynomial ℝ) {i : ℕ} (hi : 1 ≤ i) :
    nondimCoeff c1 dV Q i < 0 ↔ Q.coeff i < 0 := by
  have hi0 : i ≠ 0 := by omega
  rw [nondimCoeff_def, ite_eq_right hi0]
  have hscale : 0 < |c1|⁻¹ * dV ^ (i - 1) :=
    mul_pos (inv_pos.mpr (abs_pos.mpr hc1)) (pow_pos hdV _)
  rw [mul_assoc]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    linarith [mul_nonneg hle hscale.le]
  · intro h
    exact mul_neg_of_neg_of_pos h hscale

/-- Zero-coefficient preservation for every `i ≥ 1` when `c_1 ≠ 0` and `\Delta V > 0`. -/
theorem nondimCoeff_eq_zero_iff {c1 dV : ℝ} (hc1 : c1 ≠ 0) (hdV : 0 < dV)
    (Q : Polynomial ℝ) {i : ℕ} (hi : 1 ≤ i) :
    nondimCoeff c1 dV Q i = 0 ↔ Q.coeff i = 0 := by
  have hi0 : i ≠ 0 := by omega
  rw [nondimCoeff_def, ite_eq_right hi0]
  have hscale : |c1|⁻¹ * dV ^ (i - 1) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (abs_ne_zero.mpr hc1)) (pow_ne_zero _ hdV.ne')
  rw [mul_assoc]
  exact mul_eq_zero_iff_right hscale

/-! ### Lowest nonlinear order `m = min { j ≥ 2 : \beta_j ≠ 0 }` -/

/-- Predicate asserting that a polynomial `R` possesses at least one nonzero nonlinear term of
degree `j ≥ 2`. -/
@[expose, nolint defsWithUnderscore]
def HasNonlinearity (R : Polynomial ℝ) : Prop :=
  ∃ j ≥ 2, R.coeff j ≠ 0

theorem hasNonlinearity_iff (R : Polynomial ℝ) :
    HasNonlinearity R ↔ ∃ j ≥ 2, R.coeff j ≠ 0 :=
  Iff.rfl

/-- Smallest nonlinear degree `m = min { j ≥ 2 : R.coeff j ≠ 0 }` when `HasNonlinearity R` holds,
and `0` otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lowestNonlinearIndex (R : Polynomial ℝ) : ℕ := by
  classical
  exact if h : HasNonlinearity R then Nat.find h else 0

/-- Lowest nonlinear coefficient `\beta_m = R.coeff (lowestNonlinearIndex R)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lowestNonlinearCoeff (R : Polynomial ℝ) : ℝ :=
  R.coeff (lowestNonlinearIndex R)

theorem lowestNonlinearCoeff_def (R : Polynomial ℝ) :
    lowestNonlinearCoeff R = R.coeff (lowestNonlinearIndex R) :=
  rfl

/-- When `HasNonlinearity R` holds, `lowestNonlinearIndex R ≥ 2`. -/
theorem lowestNonlinearIndex_ge_two {R : Polynomial ℝ} (h : HasNonlinearity R) :
    2 ≤ lowestNonlinearIndex R := by
  classical
  rw [lowestNonlinearIndex, dite_eq_left h]
  exact (Nat.find_spec h).1

/-- When `HasNonlinearity R` holds, `\beta_m ≠ 0`. -/
theorem lowestNonlinearCoeff_ne_zero {R : Polynomial ℝ} (h : HasNonlinearity R) :
    lowestNonlinearCoeff R ≠ 0 := by
  classical
  rw [lowestNonlinearCoeff_def, lowestNonlinearIndex, dite_eq_left h]
  exact (Nat.find_spec h).2

/-- Every nonlinear coefficient of degree `2 ≤ j < m` vanishes. -/
theorem coeff_eq_zero_of_lt_lowestNonlinearIndex {R : Polynomial ℝ} (h : HasNonlinearity R)
    {j : ℕ} (hj2 : 2 ≤ j) (hjm : j < lowestNonlinearIndex R) :
    R.coeff j = 0 := by
  classical
  rw [lowestNonlinearIndex, dite_eq_left h] at hjm
  by_contra hne
  exact Nat.find_min h hjm ⟨hj2, hne⟩

/-- Upper bound `lowestNonlinearIndex R ≤ j` for any `j ≥ 2` with `R.coeff j ≠ 0`. -/
theorem lowestNonlinearIndex_le {R : Polynomial ℝ} {j : ℕ} (hj2 : 2 ≤ j) (hne : R.coeff j ≠ 0) :
    lowestNonlinearIndex R ≤ j := by
  classical
  have h : HasNonlinearity R := ⟨j, hj2, hne⟩
  rw [lowestNonlinearIndex, dite_eq_left h]
  exact Nat.find_min' h ⟨hj2, hne⟩

/-- Nondimensionalization preserves `HasNonlinearity` and leaves the lowest nonlinear index `m`
unchanged (`c_1 ≠ 0`, `\Delta V > 0`). -/
theorem hasNonlinearity_nondimPoly_iff {c1 dV : ℝ} (hc1 : c1 ≠ 0) (hdV : 0 < dV)
    (Q : Polynomial ℝ) :
    HasNonlinearity (nondimPoly c1 dV Q) ↔ HasNonlinearity Q := by
  simp only [HasNonlinearity, nondimPoly_coeff]
  refine ⟨fun ⟨j, hj2, hne⟩ ↦ ⟨j, hj2, ?_⟩, fun ⟨j, hj2, hne⟩ ↦ ⟨j, hj2, ?_⟩⟩
  · have hj1 : 1 ≤ j := by omega
    exact (nondimCoeff_eq_zero_iff hc1 hdV Q hj1).not.mp hne
  · have hj1 : 1 ≤ j := by omega
    exact (nondimCoeff_eq_zero_iff hc1 hdV Q hj1).not.mpr hne

/-- Invariance of `lowestNonlinearIndex` under nondimensionalization. -/
theorem lowestNonlinearIndex_nondimPoly {c1 dV : ℝ} (hc1 : c1 ≠ 0) (hdV : 0 < dV)
    (Q : Polynomial ℝ) :
    lowestNonlinearIndex (nondimPoly c1 dV Q) = lowestNonlinearIndex Q := by
  classical
  by_cases h : HasNonlinearity Q
  · have h' : HasNonlinearity (nondimPoly c1 dV Q) :=
      (hasNonlinearity_nondimPoly_iff hc1 hdV Q).mpr h
    rw [lowestNonlinearIndex, dite_eq_left h', lowestNonlinearIndex, dite_eq_left h]
    refine Nat.find_congr' ?_
    intro j
    constructor
    · rintro ⟨hj2, hne⟩
      refine ⟨hj2, ?_⟩
      have hj1 : 1 ≤ j := by omega
      rw [nondimPoly_coeff] at hne
      exact (nondimCoeff_eq_zero_iff hc1 hdV Q hj1).not.mp hne
    · rintro ⟨hj2, hne⟩
      refine ⟨hj2, ?_⟩
      have hj1 : 1 ≤ j := by omega
      rw [nondimPoly_coeff]
      exact (nondimCoeff_eq_zero_iff hc1 hdV Q hj1).not.mpr hne
  · have h' : ¬ HasNonlinearity (nondimPoly c1 dV Q) := by
      rwa [hasNonlinearity_nondimPoly_iff hc1 hdV Q]
    rw [lowestNonlinearIndex, dite_eq_right h', lowestNonlinearIndex, dite_eq_right h]

end Papers.arxiv_2510_01386
