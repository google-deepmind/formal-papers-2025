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
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Equilibria, Stability Classification, and Operational Modes

Formalizes the dynamical-systems classification of neuronal operational modes from Sections 2.4
and 3.2 of Knowles, Ceballos, and Pena (`arXiv:2510.01386v2`) for the one-dimensional
nondimensionalized ODE `\dot{y} = R(y) + \eta`:

1. **Equilibria and linear stability**: a point `y` is an equilibrium when
   `f(y) = R(y) + \eta = 0`; `f'(y) < 0` characterizes an asymptotically stable attracting fixed
   point and `f'(y) > 0` characterizes an unstable repelling fixed point.
2. **Coincidence detector mode (Section 2.4, Figure 2(a))**: under stable negative leak
   `\beta_1 < 0` and nonpositive nonlinear terms `\beta_j \le 0`, `R(y) < 0` and `R'(y) < 0` on
   all of `(0, \infty)`, so `0` is an attracting rest point with no positive subthreshold
   equilibria and spiking requires `\eta > -R(y) > 0`. In general (`\beta_m < 0`), `R(y) < 0` and
   `R'(y) < 0` on a right neighborhood `(0, \delta)` of rest.
3. **Integrator mode (Section 2.4, Figure 2(b))**: under stable negative leak `\beta_1 < 0` and
   super-threshold lift `R(1) > 0`, `0` is locally attracting (`R(y) < 0` near `0`) and there
   exists an interior subthreshold equilibrium `y_* \in (0, 1)` where `R(y_*) = 0`, together with
   a point `y_c \in (0, 1)` where `R'(y_c) > 0`; when all nonlinear coefficients are nonnegative
   and `\beta_m > 0`, every positive equilibrium `y_* \in (0, 1)` is strictly repelling
   (`R'(y_*) > 0`).

See `Papers.arxiv_2510_01386.Perturbation` for `|\beta_m|` magnitude scaling, linear-leak
perturbations, the positive-leak calcium dichotomy, and the `README.md#formalization-notes`
counterexamples.

## Source correspondence

* `knowles_etal.tex`: Section 2.4 (`knowles_etal.tex:161-207`, Figure 2).

## Formalization Notes

* See `README.md#formalization-notes` for the counterexamples to unqualified global claims in
  Section 2.4 (`knowles_etal.tex:192`) formalized in `Papers.arxiv_2510_01386.Perturbation`.
-/

public section

open Polynomial Finset Set

namespace Papers.arxiv_2510_01386

/-! ### Equilibria and linear stability -/

/-- An equilibrium of `\dot{y} = R(y) + \eta` with constant bias `\eta`. -/
@[expose, nolint defsWithUnderscore]
def IsEquilibrium (R : Polynomial ℝ) (eta y : ℝ) : Prop :=
  R.eval y + eta = 0

theorem isEquilibrium_iff (R : Polynomial ℝ) (eta y : ℝ) :
    IsEquilibrium R eta y ↔ R.eval y + eta = 0 :=
  Iff.rfl

/-- Linear stability (attracting equilibrium): `R(y_*) + \eta = 0` and `R'(y_*) < 0`. -/
@[expose, nolint defsWithUnderscore]
def IsStableEquilibrium (R : Polynomial ℝ) (eta y : ℝ) : Prop :=
  IsEquilibrium R eta y ∧ R.derivative.eval y < 0

/-- Linear instability (repelling equilibrium): `R(y_*) + \eta = 0` and `R'(y_*) > 0`. -/
@[expose, nolint defsWithUnderscore]
def IsUnstableEquilibrium (R : Polynomial ℝ) (eta y : ℝ) : Prop :=
  IsEquilibrium R eta y ∧ 0 < R.derivative.eval y

theorem isStableEquilibrium_iff (R : Polynomial ℝ) (eta y : ℝ) :
    IsStableEquilibrium R eta y ↔ IsEquilibrium R eta y ∧ R.derivative.eval y < 0 :=
  Iff.rfl

theorem isUnstableEquilibrium_iff (R : Polynomial ℝ) (eta y : ℝ) :
    IsUnstableEquilibrium R eta y ↔ IsEquilibrium R eta y ∧ 0 < R.derivative.eval y :=
  Iff.rfl

private theorem derivative_eval_zero_eq_coeff_one (R : Polynomial ℝ) :
    R.derivative.eval 0 = R.coeff 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp

/-- Rest (`y = 0`) is always an equilibrium of the unforced reduced system (`\eta = 0`) when
`R(0) = 0`. -/
theorem rest_equilibrium_of_eval_zero {R : Polynomial ℝ} (hR0 : R.eval 0 = 0) :
    IsEquilibrium R 0 0 := by
  simp [IsEquilibrium, hR0]

/-- Stability at `y = 0` is governed by the sign of the linear coefficient `\beta_1`. -/
theorem rest_stable_of_coeff_one_neg {R : Polynomial ℝ} (hR0 : R.eval 0 = 0)
    (hb1 : R.coeff 1 < 0) :
    IsStableEquilibrium R 0 0 := by
  refine ⟨rest_equilibrium_of_eval_zero hR0, ?_⟩
  rwa [derivative_eval_zero_eq_coeff_one]

/-- Instability at `y = 0` when `\beta_1 > 0` (drive/bias current). -/
theorem rest_unstable_of_coeff_one_pos {R : Polynomial ℝ} (hR0 : R.eval 0 = 0)
    (hb1 : 0 < R.coeff 1) :
    IsUnstableEquilibrium R 0 0 := by
  refine ⟨rest_equilibrium_of_eval_zero hR0, ?_⟩
  rwa [derivative_eval_zero_eq_coeff_one]

/-- Local phase-line attraction: if `f(y_*) = 0` and `f'(y_*) < 0`, then in a
neighborhood of `y_*`, the vector field points toward `y_*` (`f(y) > 0` for `y < y_*` and
`f(y) < 0` for `y > y_*`). -/
theorem local_attraction_of_isStableEquilibrium {R : Polynomial ℝ} {eta ystar : ℝ}
    (h : IsStableEquilibrium R eta ystar) :
    ∃ δ > 0,
      (∀ y ∈ Set.Ioo (ystar - δ) ystar, 0 < R.eval y + eta) ∧
      (∀ y ∈ Set.Ioo ystar (ystar + δ), R.eval y + eta < 0) := by
  have hderiv : HasDerivAt (fun y ↦ R.eval y + eta) (R.derivative.eval ystar) ystar := by
    convert (R.hasDerivAt ystar).add (hasDerivAt_const ystar eta) using 1
    ring
  have htend := hderiv.tendsto_slope_zero
  have hev := htend.eventually (gt_mem_nhds h.2)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hball⟩
  have hzero : R.eval ystar + eta = 0 := h.1
  refine ⟨δ, hδ, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hy_ne : y - ystar ≠ 0 := sub_ne_zero.mpr hy.2.ne
    have hy_dist : dist (y - ystar) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg (sub_neg.mpr hy.2)]
      linarith [hy.1]
    have hsl := hball hy_dist hy_ne
    have hslope : (R.eval y + eta) / (y - ystar) < 0 := by
      rw [div_eq_mul_inv, mul_comm]
      simpa [slope, hzero, sub_zero, add_sub_cancel_right] using hsl
    have hneg_denom : y - ystar < 0 := sub_neg.mpr hy.2
    exact (div_neg_iff.mp hslope).elim (fun ⟨hpos, _⟩ ↦ hpos)
      fun ⟨_, hbad⟩ ↦ False.elim (hneg_denom.not_gt hbad)
  · have hy_ne : y - ystar ≠ 0 := sub_ne_zero.mpr hy.1.ne'
    have hy_dist : dist (y - ystar) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hy.1)]
      linarith [hy.2]
    have hsl := hball hy_dist hy_ne
    have hslope : (R.eval y + eta) / (y - ystar) < 0 := by
      rw [div_eq_mul_inv, mul_comm]
      simpa [slope, hzero, sub_zero, add_sub_cancel_right] using hsl
    have hpos_denom : 0 < y - ystar := sub_pos.mpr hy.1
    exact (div_neg_iff.mp hslope).elim (fun ⟨_, hbad⟩ ↦ False.elim (hpos_denom.not_gt hbad))
      fun ⟨hneg, _⟩ ↦ hneg

/-- Local phase-line repulsion: if `f(y_*) = 0` and `f'(y_*) > 0`, then in a
neighborhood of `y_*`, trajectories are pushed away from `y_*` (`f(y) < 0` for `y < y_*` and
`f(y) > 0` for `y > y_*`). -/
theorem local_repulsion_of_isUnstableEquilibrium {R : Polynomial ℝ} {eta ystar : ℝ}
    (h : IsUnstableEquilibrium R eta ystar) :
    ∃ δ > 0,
      (∀ y ∈ Set.Ioo (ystar - δ) ystar, R.eval y + eta < 0) ∧
      (∀ y ∈ Set.Ioo ystar (ystar + δ), 0 < R.eval y + eta) := by
  have hderiv : HasDerivAt (fun y ↦ R.eval y + eta) (R.derivative.eval ystar) ystar := by
    convert (R.hasDerivAt ystar).add (hasDerivAt_const ystar eta) using 1
    ring
  have htend := hderiv.tendsto_slope_zero
  have hev := htend.eventually (lt_mem_nhds h.2)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hball⟩
  have hzero : R.eval ystar + eta = 0 := h.1
  refine ⟨δ, hδ, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hy_ne : y - ystar ≠ 0 := sub_ne_zero.mpr hy.2.ne
    have hy_dist : dist (y - ystar) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg (sub_neg.mpr hy.2)]
      linarith [hy.1]
    have hsl := hball hy_dist hy_ne
    have hslope : 0 < (R.eval y + eta) / (y - ystar) := by
      rw [div_eq_mul_inv, mul_comm]
      simpa [slope, hzero, sub_zero, add_sub_cancel_right] using hsl
    have hneg_denom : y - ystar < 0 := sub_neg.mpr hy.2
    exact (div_pos_iff.mp hslope).elim (fun ⟨_, hbad⟩ ↦ False.elim (hneg_denom.not_gt hbad))
      fun ⟨hneg, _⟩ ↦ hneg
  · have hy_ne : y - ystar ≠ 0 := sub_ne_zero.mpr hy.1.ne'
    have hy_dist : dist (y - ystar) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hy.1)]
      linarith [hy.2]
    have hsl := hball hy_dist hy_ne
    have hslope : 0 < (R.eval y + eta) / (y - ystar) := by
      rw [div_eq_mul_inv, mul_comm]
      simpa [slope, hzero, sub_zero, add_sub_cancel_right] using hsl
    have hpos_denom : 0 < y - ystar := sub_pos.mpr hy.1
    exact (div_pos_iff.mp hslope).elim (fun ⟨hpos, _⟩ ↦ hpos)
      fun ⟨_, hbad⟩ ↦ False.elim (hpos_denom.not_gt hbad)

/-! ### Expansion above `lowestNonlinearIndex` and coincidence detectors -/

/-- Exact decomposition of a normalized drift polynomial `R(y)` (`R(0) = 0`) around its lowest
nonlinear term `m = lowestNonlinearIndex R`:
`R(y) = \beta_1 y + \beta_m y^m + \sum_{j = m + 1}^{\deg R} \beta_j y^j`. -/
theorem eval_eq_linear_add_lowest_add_tail {R : Polynomial ℝ} (hR0 : R.eval 0 = 0)
    (hnl : HasNonlinearity R) (y : ℝ) :
    R.eval y =
      R.coeff 1 * y +
        lowestNonlinearCoeff R * y ^ lowestNonlinearIndex R +
        ∑ j ∈ Finset.Icc (lowestNonlinearIndex R + 1) R.natDegree, R.coeff j * y ^ j := by
  set m := lowestNonlinearIndex R
  have hm2 : 2 ≤ m := lowestNonlinearIndex_ge_two hnl
  have hm_le : m ≤ R.natDegree := by
    by_contra hlt
    push Not at hlt
    exact lowestNonlinearCoeff_ne_zero hnl (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
  rw [Polynomial.eval_eq_sum_range]
  have hc0 : R.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hsplit : Finset.range (R.natDegree + 1) =
      ({0, 1} ∪ Finset.Ico 2 m) ∪ ({m} ∪ Finset.Icc (m + 1) R.natDegree) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico,
      Finset.mem_Icc, Finset.mem_range]
    omega
  have hdisj1 : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 m) := by
    rw [Finset.disjoint_left]
    intro j hj hji
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_Ico] at hji
    omega
  have hdisj2 : Disjoint ({m} : Finset ℕ) (Finset.Icc (m + 1) R.natDegree) := by
    rw [Finset.disjoint_left]
    intro j hj hji
    simp only [Finset.mem_singleton] at hj
    simp only [Finset.mem_Icc] at hji
    omega
  have hdisj12 : Disjoint ({0, 1} ∪ Finset.Ico 2 m : Finset ℕ)
      ({m} ∪ Finset.Icc (m + 1) R.natDegree) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Ico, Finset.mem_Icc] at hj1 hj2
    omega
  rw [hsplit, Finset.sum_union hdisj12, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have h01 : ∑ j ∈ ({0, 1} : Finset ℕ), R.coeff j * y ^ j = R.coeff 1 * y := by
    rw [Finset.sum_pair (by omega), pow_zero, mul_one, hc0, zero_add, pow_one]
  have hmid : ∑ j ∈ Finset.Ico 2 m, R.coeff j * y ^ j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_mem := Finset.mem_Ico.mp hj
    rw [coeff_eq_zero_of_lt_lowestNonlinearIndex hnl hj_mem.1 hj_mem.2, zero_mul]
  rw [h01, hmid, add_zero, Finset.sum_singleton, lowestNonlinearCoeff_def]
  ring

/-- **Coincidence detector mode (Section 2.4, Figure 2(a))**: when `R(0) = 0`, `\beta_1 < 0`,
and every nonlinear coefficient `\beta_j ≤ 0` (`j ≥ 2`), the drift `R(y)` and its derivative
`R'(y)` are strictly negative on all of `(0, \infty)` (in particular on `(0, 1]`), and firing
(`\dot{y} > 0`) requires an external input `\eta > -R(y) > 0`. -/
theorem detector_mode_of_nonpos_nonlinear {R : Polynomial ℝ} (hR0 : R.eval 0 = 0)
    (hb1 : R.coeff 1 < 0) (hnl_nonpos : ∀ j ≥ 2, R.coeff j ≤ 0) {y : ℝ} (hy : 0 < y) :
    R.eval y < 0 ∧
      R.derivative.eval y < 0 ∧
      (∀ eta : ℝ, 0 < R.eval y + eta → -R.eval y < eta) := by
  have hc0 : R.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have htail_le : ∑ j ∈ Finset.Icc 2 R.natDegree, R.coeff j * y ^ j ≤ 0 := by
    refine Finset.sum_nonpos fun j hj ↦ ?_
    exact mul_nonpos_of_nonpos_of_nonneg (hnl_nonpos j (Finset.mem_Icc.mp hj).1)
      (pow_nonneg hy.le j)
  have hR_eval : R.eval y = R.coeff 1 * y + ∑ j ∈ Finset.Icc 2 R.natDegree, R.coeff j * y ^ j := by
    rw [Polynomial.eval_eq_sum_range]
    rcases Nat.lt_trichotomy R.natDegree 1 with hd0 | hd1 | hd2
    · have hd_eq : R.natDegree = 0 := by omega
      have hc1_zero : R.coeff 1 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hsub : Finset.Icc 2 R.natDegree = ∅ := by
        ext j
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hsub]
      simp [hd_eq, hc0, hc1_zero]
    · have hsub : Finset.Icc 2 R.natDegree = ∅ := by
        ext j
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hsub]
      simp [hd1, hc0, Finset.sum_range_succ]
    · have hsplit : Finset.range (R.natDegree + 1) =
          {0, 1} ∪ Finset.Icc 2 R.natDegree := by
        ext j
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc, Finset.mem_range]
        omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 R.natDegree) := by
        rw [Finset.disjoint_left]
        intro j hj hji
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_Icc] at hji
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by omega), pow_zero, mul_one,
        hc0, zero_add, pow_one]
  have hR_neg : R.eval y < 0 := by
    rw [hR_eval]
    linarith [mul_neg_of_neg_of_pos hb1 hy]
  refine ⟨hR_neg, ?_, fun eta heta ↦ by linarith⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
  have hderiv0 : R.derivative.coeff 0 = R.coeff 1 := by simp [Polynomial.coeff_derivative]
  have hderiv_nonpos : ∀ k ≥ 1, R.derivative.coeff k ≤ 0 := by
    intro k hk
    rw [Polynomial.coeff_derivative]
    have hk2 : 2 ≤ k + 1 := by omega
    exact mul_nonpos_of_nonpos_of_nonneg (hnl_nonpos (k + 1) hk2) (by positivity)
  have hsplit : ∑ k ∈ Finset.range R.derivative.natDegree,
      R.derivative.coeff (k + 1) * y ^ (k + 1) ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    exact mul_nonpos_of_nonpos_of_nonneg (hderiv_nonpos (k + 1) (by omega))
      (pow_nonneg hy.le _)
  have hcoeff0 : R.derivative.coeff 0 * y ^ 0 = R.coeff 1 := by simp [hderiv0]
  rw [hcoeff0]
  linarith

/-- Under `\beta_1 < 0`, regardless of higher-order nonlinear terms, there exists an interval
`(0, \delta)` on which `R(y) < 0` and `R'(y) < 0`. Moreover, if the lowest
nonlinear coefficient is negative (`\beta_m < 0`), then `R(y) < \beta_1 y` and `R'(y) < \beta_1`
on a right neighborhood `(0, \delta)` of rest (see also `nonlinear_deviation_sign_near_rest` in
`Perturbation.lean`). -/
theorem detector_local_attracting_near_rest {R : Polynomial ℝ} (hR0 : R.eval 0 = 0)
    (hb1 : R.coeff 1 < 0) :
    ∃ δ > 0, ∀ y ∈ Set.Ioo 0 δ, R.eval y < 0 ∧ R.derivative.eval y < 0 := by
  have hst := rest_stable_of_coeff_one_neg hR0 hb1
  rcases local_attraction_of_isStableEquilibrium hst with ⟨δ₁, hδ₁, _, hRneg⟩
  have hcont : Continuous (fun y ↦ R.derivative.eval y) := R.derivative.continuous
  have hder0 : R.derivative.eval 0 < 0 := by
    rwa [derivative_eval_zero_eq_coeff_one]
  have hev : ∀ᶠ y in nhds 0, R.derivative.eval y < 0 :=
    hcont.continuousAt.tendsto.eventually (gt_mem_nhds hder0)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ₂, hδ₂, hball⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ⟨?_, ?_⟩⟩
  · have hy1 : y ∈ Set.Ioo (0 : ℝ) (0 + δ₁) := by
      refine ⟨hy.1, ?_⟩
      have hle : min δ₁ δ₂ ≤ 0 + δ₁ := by
        rw [zero_add]
        exact min_le_left δ₁ δ₂
      exact lt_of_lt_of_le hy.2 hle
    simpa using hRneg y hy1
  · have hy2 : dist y 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
      exact lt_of_lt_of_le hy.2 (min_le_right _ _)
    exact hball hy2

/-! ### Integrator mode and interior equilibria (Section 2.4, Figure 2(b)) -/

/-- **Integrator mode (Section 2.4, Figure 2(b))**: when `R(0) = 0`, `\beta_1 < 0` (stable leak),
and `R(1) > 0` (positive nonlinearity lifts the drift polynomial above zero before threshold
`y = 1`):
1. The minimal positive root `y_* \in (0, 1)` satisfies `IsEquilibrium R 0 y_*`, `R(y) < 0` for
   all `y \in (0, y_*)`, and `0 \le R'(y_*)` (a non-attracting crossing equilibrium).
2. In addition, there exists a point `y_c \in (0, y_*) \subseteq (0, 1)` with `R'(y_c) > 0`.
3. Whenever `R'(y_*) \ne 0` (transverse crossing, e.g. whenever all nonlinear terms
   `\beta_j \ge 0`), `y_*` is strictly an unstable repellor `IsUnstableEquilibrium R 0 y_*`
   (`R'(y_*) > 0`) with a neighborhood where `R > 0` to the right of `y_*`. -/
theorem integrator_interior_equilibrium_and_pos_slope {R : Polynomial ℝ} (hR0 : R.eval 0 = 0)
    (hb1 : R.coeff 1 < 0) (hR1 : 0 < R.eval 1) :
    (∃ ystar ∈ Set.Ioo (0 : ℝ) 1, IsEquilibrium R 0 ystar ∧ 0 ≤ R.derivative.eval ystar ∧
      (∀ y ∈ Set.Ioo 0 ystar, R.eval y < 0) ∧
      (R.derivative.eval ystar ≠ 0 → IsUnstableEquilibrium R 0 ystar)) ∧
      (∃ yc ∈ Set.Ioo (0 : ℝ) 1, 0 < R.derivative.eval yc) := by
  have hcont : Continuous (fun y ↦ R.eval y) := R.continuous
  rcases detector_local_attracting_near_rest hR0 hb1 with ⟨δ, hδ, hloc⟩
  let y₀ : ℝ := min (δ / 2) (1 / 2)
  have hy₀_pos : 0 < y₀ := lt_min (half_pos hδ) (by norm_num)
  have hy₀_lt_one : y₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hy₀_lt_δ : y₀ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hRy₀ : R.eval y₀ < 0 := (hloc y₀ ⟨hy₀_pos, hy₀_lt_δ⟩).1
  let S : Set ℝ := { y ∈ Set.Icc y₀ 1 | 0 ≤ R.eval y }
  have hS_ne : S.Nonempty := ⟨1, ⟨⟨hy₀_lt_one.le, le_rfl⟩, hR1.le⟩⟩
  have hS_bdd : BddBelow S := ⟨0, fun y hy ↦ hy₀_pos.le.trans hy.1.1⟩
  let ystar := sInf S
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le continuous_const hcont)
  have hystar_mem : ystar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hystar_pos : 0 < ystar := lt_of_lt_of_le hy₀_pos hystar_mem.1.1
  have hystar_lt_one : ystar < 1 := by
    have hlt1 : ∀ᶠ y in nhds 1, 0 < R.eval y :=
      hcont.continuousAt.tendsto.eventually (lt_mem_nhds hR1)
    rw [Metric.eventually_nhds_iff] at hlt1
    rcases hlt1 with ⟨ε, hε, hball⟩
    let z := max y₀ (1 - ε / 2)
    have hz_lt : z < 1 := max_lt hy₀_lt_one (by linarith)
    have hz_dist : dist z 1 < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz_lt)]
      linarith [le_max_right y₀ (1 - ε / 2)]
    have hzS : z ∈ S := ⟨⟨le_max_left _ _, hz_lt.le⟩, (hball hz_dist).le⟩
    exact lt_of_le_of_lt (csInf_le hS_bdd hzS) hz_lt
  have hystar_eq_zero : R.eval ystar = 0 := by
    refine le_antisymm ?_ hystar_mem.2
    by_contra hpos
    push Not at hpos
    have hne : ystar ≠ y₀ := by
      intro heq
      rw [heq] at hpos
      linarith
    have hy₀_lt_ystar : y₀ < ystar := lt_of_le_of_ne hystar_mem.1.1 hne.symm
    have hev : ∀ᶠ y in nhds ystar, 0 < R.eval y :=
      hcont.continuousAt.tendsto.eventually (lt_mem_nhds hpos)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨ε, hε, hball⟩
    let z := max y₀ (ystar - ε / 2)
    have hz_lt : z < ystar := max_lt hy₀_lt_ystar (by linarith)
    have hz_dist : dist z ystar < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz_lt)]
      linarith [le_max_right y₀ (ystar - ε / 2)]
    have hzS : z ∈ S :=
      ⟨⟨le_max_left _ _, hz_lt.le.trans hystar_mem.1.2⟩, (hball hz_dist).le⟩
    exact (csInf_le hS_bdd hzS).not_gt hz_lt
  have hneg_below : ∀ y ∈ Set.Ioo 0 ystar, R.eval y < 0 := by
    intro y hy
    rcases lt_or_ge y y₀ with hy_lt | hy_ge
    · exact (hloc y ⟨hy.1, hy_lt.trans hy₀_lt_δ⟩).1
    · by_contra hle
      push Not at hle
      have hyS : y ∈ S := ⟨⟨hy_ge, hy.2.le.trans hystar_mem.1.2⟩, hle⟩
      exact (csInf_le hS_bdd hyS).not_gt hy.2
  have hder_nonneg : 0 ≤ R.derivative.eval ystar := by
    by_contra hneg
    push Not at hneg
    have heq_ystar : IsEquilibrium R 0 ystar := by simp [IsEquilibrium, hystar_eq_zero]
    rcases local_attraction_of_isStableEquilibrium ⟨heq_ystar, hneg⟩ with ⟨δ', hδ', hpos_left, _⟩
    let z := max (ystar / 2) (ystar - δ' / 2)
    have hz_pos : 0 < z := lt_of_lt_of_le (half_pos hystar_pos) (le_max_left _ _)
    have hz_lt : z < ystar := max_lt (half_lt_self hystar_pos) (by linarith)
    have hz_in_delta : z ∈ Set.Ioo (ystar - δ') ystar :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hz_lt⟩
    have hz_pos_val : 0 < R.eval z := by simpa using hpos_left z hz_in_delta
    have hz_neg_val : R.eval z < 0 := hneg_below z ⟨hz_pos, hz_lt⟩
    linarith
  have hy₀_lt_ystar : y₀ < ystar := by
    refine lt_of_le_of_ne hystar_mem.1.1 ?_
    intro heq
    rw [← heq] at hystar_eq_zero
    linarith
  have hmvt : ∃ yc ∈ Set.Ioo y₀ ystar,
      R.derivative.eval yc = (R.eval ystar - R.eval y₀) / (ystar - y₀) :=
    exists_hasDerivAt_eq_slope (fun y ↦ R.eval y) (fun y ↦ R.derivative.eval y)
      hy₀_lt_ystar hcont.continuousOn (fun y _ ↦ R.hasDerivAt y)
  rcases hmvt with ⟨yc, hyc, hyc_eq⟩
  have hderiv_pos : 0 < R.derivative.eval yc := by
    rw [hyc_eq, hystar_eq_zero, zero_sub]
    exact div_pos (neg_pos.mpr hRy₀) (sub_pos.mpr hy₀_lt_ystar)
  refine ⟨⟨ystar, ⟨hystar_pos, hystar_lt_one⟩, by simp [IsEquilibrium, hystar_eq_zero],
    hder_nonneg, hneg_below, fun hne ↦ ⟨by simp [IsEquilibrium, hystar_eq_zero],
      lt_of_le_of_ne hder_nonneg hne.symm⟩⟩,
    ⟨yc, ⟨hy₀_pos.trans hyc.1, hyc.2.trans hystar_lt_one⟩, hderiv_pos⟩⟩

/-- In the integrator regime with all nonlinear coefficients `\beta_j ≥ 0` (`j ≥ 2`) and
`\beta_m > 0`, any positive equilibrium `y_* \in (0, 1)` (`R(y_*) = 0`) is strictly repelling
(`R'(y_*) > 0`) (Section 2.4, Figure 2(b)). -/
theorem integrator_repelling_equilibrium_of_nonneg_tail {R : Polynomial ℝ} (hR0 : R.eval 0 = 0)
    (hnl : HasNonlinearity R)
    (hnl_nonneg : ∀ j ≥ 2, 0 ≤ R.coeff j) (hbm_pos : 0 < lowestNonlinearCoeff R)
    {ystar : ℝ} (hystar : ystar ∈ Set.Ioo (0 : ℝ) 1) (heq : R.eval ystar = 0) :
    IsUnstableEquilibrium R 0 ystar := by
  refine ⟨by simp [IsEquilibrium, heq], ?_⟩
  set m := lowestNonlinearIndex R
  have hm2 : 2 ≤ m := lowestNonlinearIndex_ge_two hnl
  have hm_ge2 : (m : ℝ) ≥ 2 := by exact_mod_cast hm2
  have hy_pos : 0 < ystar := hystar.1
  have hsum_R : R.eval ystar =
      R.coeff 1 * ystar + lowestNonlinearCoeff R * ystar ^ m +
        ∑ j ∈ Finset.Icc (m + 1) R.natDegree, R.coeff j * ystar ^ j :=
    eval_eq_linear_add_lowest_add_tail hR0 hnl ystar
  have hsum_dR : ystar * R.derivative.eval ystar =
      R.coeff 1 * ystar + (m : ℝ) * lowestNonlinearCoeff R * ystar ^ m +
        ∑ j ∈ Finset.Icc (m + 1) R.natDegree, (j : ℝ) * R.coeff j * ystar ^ j := by
    have hderiv_eval : ystar * R.derivative.eval ystar =
        ∑ j ∈ Finset.range (R.natDegree + 1), (j : ℝ) * R.coeff j * ystar ^ j := by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      rcases Nat.eq_zero_or_pos R.natDegree with hd0 | hdpos
      · have hdeg0 : R.derivative.natDegree = 0 := by
          have := Polynomial.natDegree_derivative_le R
          omega
        have hc0' : R.derivative.coeff 0 = 0 := by
          rw [Polynomial.coeff_derivative]
          have hc1_zero : R.coeff 1 = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [hc1_zero]
        simp [hd0, hdeg0, hc0']
      · have hsplit_d : Finset.range (R.natDegree + 1) =
            {0} ∪ Finset.Icc 1 R.natDegree := by
          ext j
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, Finset.mem_range]
          omega
        have hdisj0 : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 R.natDegree) := by
          rw [Finset.disjoint_left]
          intro j hj hji
          simp only [Finset.mem_singleton] at hj
          simp only [Finset.mem_Icc] at hji
          omega
        rw [hsplit_d, Finset.sum_union hdisj0, Finset.sum_singleton]
        simp only [Nat.cast_zero, zero_mul, pow_zero, zero_add]
        have hsum_deriv :
            ∑ k ∈ Finset.range (R.derivative.natDegree + 1),
              ystar * (R.derivative.coeff k * ystar ^ k) =
            ∑ k ∈ Finset.range R.natDegree,
              ystar * (R.derivative.coeff k * ystar ^ k) := by
          have hdeg_le : R.derivative.natDegree + 1 ≤ R.natDegree := by
            have := Polynomial.natDegree_derivative_le R
            rcases Nat.eq_zero_or_pos R.derivative.natDegree with h0 | hpos
            · omega
            · have hlt : R.derivative.natDegree < R.natDegree := by
                have := Polynomial.natDegree_derivative_lt (by omega : R.natDegree ≠ 0)
                exact this
              omega
          rw [← Finset.sum_subset (Finset.range_mono hdeg_le)]
          intro k hk hk_not
          have hk_gt : R.derivative.natDegree < k := by
            simp only [Finset.mem_range] at hk hk_not
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, zero_mul, mul_zero]
        rw [hsum_deriv]
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_range] at hk
          simp only [Finset.mem_Icc]
          omega
        · intro k₁ _ k₂ _ h
          omega
        · intro b hb
          simp only [Finset.mem_Icc] at hb
          exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _
          rw [Polynomial.coeff_derivative]
          push_cast
          ring
    rw [hderiv_eval]
    have hm_le : m ≤ R.natDegree := by
      by_contra hlt
      push Not at hlt
      exact lowestNonlinearCoeff_ne_zero hnl (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
    have hsplit : Finset.range (R.natDegree + 1) =
        ({0, 1} ∪ Finset.Ico 2 m) ∪ ({m} ∪ Finset.Icc (m + 1) R.natDegree) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico,
        Finset.mem_Icc, Finset.mem_range]
      omega
    have hdisj1 : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 m) := by
      rw [Finset.disjoint_left]
      intro j hj hji
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_Ico] at hji
      omega
    have hdisj2 : Disjoint ({m} : Finset ℕ) (Finset.Icc (m + 1) R.natDegree) := by
      rw [Finset.disjoint_left]
      intro j hj hji
      simp only [Finset.mem_singleton] at hj
      simp only [Finset.mem_Icc] at hji
      omega
    have hdisj12 : Disjoint ({0, 1} ∪ Finset.Ico 2 m : Finset ℕ)
        ({m} ∪ Finset.Icc (m + 1) R.natDegree) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ico, Finset.mem_Icc] at hj1 hj2
      omega
    rw [hsplit, Finset.sum_union hdisj12, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have h01 : ∑ j ∈ ({0, 1} : Finset ℕ), (j : ℝ) * R.coeff j * ystar ^ j =
        R.coeff 1 * ystar := by
      rw [Finset.sum_pair (by omega)]
      simp
    have hmid : ∑ j ∈ Finset.Ico 2 m, (j : ℝ) * R.coeff j * ystar ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_mem := Finset.mem_Ico.mp hj
      rw [coeff_eq_zero_of_lt_lowestNonlinearIndex hnl hj_mem.1 hj_mem.2, mul_zero, zero_mul]
    rw [h01, hmid, add_zero, Finset.sum_singleton, lowestNonlinearCoeff_def]
    ring
  have hpos_prod : 0 < ystar * R.derivative.eval ystar := by
    have hsub_sum :
        ∑ j ∈ Finset.Icc (m + 1) R.natDegree, (j : ℝ) * R.coeff j * ystar ^ j -
          ∑ j ∈ Finset.Icc (m + 1) R.natDegree, R.coeff j * ystar ^ j =
        ∑ j ∈ Finset.Icc (m + 1) R.natDegree, ((j : ℝ) - 1) * R.coeff j * ystar ^ j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hdiff : ystar * R.derivative.eval ystar - R.eval ystar =
        ((m : ℝ) - 1) * lowestNonlinearCoeff R * ystar ^ m +
          ∑ j ∈ Finset.Icc (m + 1) R.natDegree,
            ((j : ℝ) - 1) * R.coeff j * ystar ^ j := by
      rw [hsum_dR, hsum_R]
      linarith [hsub_sum]
    rw [heq, sub_zero] at hdiff
    have hmain : 0 < ((m : ℝ) - 1) * lowestNonlinearCoeff R * ystar ^ m :=
      mul_pos (mul_pos (by linarith) hbm_pos) (pow_pos hy_pos m)
    have htail : 0 ≤ ∑ j ∈ Finset.Icc (m + 1) R.natDegree,
        ((j : ℝ) - 1) * R.coeff j * ystar ^ j := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hj1 : m + 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_real : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      have hj2 : 2 ≤ j := by omega
      exact mul_nonneg (mul_nonneg (by linarith) (hnl_nonneg j hj2)) (pow_nonneg hy_pos.le j)
    linarith
  exact (mul_pos_iff.mp hpos_prod).elim (fun ⟨_, h⟩ ↦ h) fun ⟨hbad, _⟩ ↦
    False.elim (hy_pos.not_gt hbad)

/-- Combined integrator theorem under nonnegative nonlinear coefficients (`\beta_j \ge 0` for
`j \ge 2`): when `R(0) = 0`, `\beta_1 < 0`, and `R(1) > 0`, there exists a strictly repelling
interior equilibrium `y_* \in (0, 1)` (`IsUnstableEquilibrium R 0 y_*`) with `R(y) < 0` on
`(0, y_*)`. -/
theorem integrator_repelling_equilibrium_exists_of_nonneg_tail {R : Polynomial ℝ}
    (hR0 : R.eval 0 = 0) (hb1 : R.coeff 1 < 0) (hnl_nonneg : ∀ j ≥ 2, 0 ≤ R.coeff j)
    (hR1 : 0 < R.eval 1) :
    ∃ ystar ∈ Set.Ioo (0 : ℝ) 1,
      IsUnstableEquilibrium R 0 ystar ∧ (∀ y ∈ Set.Ioo 0 ystar, R.eval y < 0) := by
  have hc0 : R.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hnl : HasNonlinearity R := by
    by_contra hno
    have hcoeff0 : ∀ j ≥ 2, R.coeff j = 0 := by
      intro j hj
      by_contra hne
      exact hno ⟨j, hj, hne⟩
    have hsum : R.eval 1 = R.coeff 1 := by
      rw [Polynomial.eval_eq_sum_range]
      rcases Nat.lt_trichotomy R.natDegree 1 with hd0 | hd1 | hd2
      · have hd_eq : R.natDegree = 0 := by omega
        have hc1_zero : R.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hd_eq, hc0, hc1_zero]
      · simp [hd1, hc0, Finset.sum_range_succ]
      · have hsplit : Finset.range (R.natDegree + 1) =
            {0, 1} ∪ Finset.Icc 2 R.natDegree := by
          ext j
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_Icc, Finset.mem_range]
          omega
        have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 R.natDegree) := by
          rw [Finset.disjoint_left]
          intro j hj hji
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_Icc] at hji
          omega
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by omega)]
        have htail : ∑ j ∈ Finset.Icc 2 R.natDegree, R.coeff j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          exact hcoeff0 j (Finset.mem_Icc.mp hj).1
        simp [hc0, htail]
    linarith
  have hbm_pos : 0 < lowestNonlinearCoeff R := by
    have hne : lowestNonlinearCoeff R ≠ 0 := lowestNonlinearCoeff_ne_zero hnl
    have hge : 0 ≤ lowestNonlinearCoeff R := by
      rw [lowestNonlinearCoeff_def]
      exact hnl_nonneg _ (lowestNonlinearIndex_ge_two hnl)
    exact lt_of_le_of_ne hge hne.symm
  rcases integrator_interior_equilibrium_and_pos_slope hR0 hb1 hR1 with
    ⟨⟨ystar, hystar, heq, _, hneg, _⟩, _⟩
  have heq_eval : R.eval ystar = 0 := by
    rw [isEquilibrium_iff, add_zero] at heq
    exact heq
  exact ⟨ystar, hystar,
    integrator_repelling_equilibrium_of_nonneg_tail hR0 hnl hnl_nonneg hbm_pos hystar heq_eval,
    hneg⟩

end Papers.arxiv_2510_01386
