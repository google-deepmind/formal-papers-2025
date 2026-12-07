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

public import Papers.arxiv_2510_01386.OperationalModes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Linear Perturbations, Curvature Magnitude Scaling, and Positive-Leak Regimes

Formalizes the perturbation, scaling, and channel-type results from Sections 2.4 and 3.2 of
Knowles, Ceballos, and Pena (`arXiv:2510.01386v2`):

1. **Curvature magnitude scaling**: the `m`-th derivative at rest satisfies
   `|R^{(m)}(0)| = m! |\beta_m|`, strictly increasing with `|\beta_m|`.
2. **Lowest nonlinear deviation sign**: near rest (`y ∈ (0, \delta)`),
   `R(y) - \beta_1 y` and `R'(y) - \beta_1` take the exact sign of `\beta_m`.
3. **Hyperbolic equilibrium persistence**: perturbing the linear leak coefficient
   `\beta_1` (`R + d X`) leaves all nonlinear coefficients `j ≥ 2` fixed, shifts `R'(y)`
   uniformly by `d`, and preserves every simple equilibrium (`R'(y_*) ≠ 0`) and its stability
   type for small perturbations.
4. **Positive-leak integrator dichotomy (Section 3.2, Figure 5(b))**: when `\beta_1 > 0`
   (bias/drive current, calcium channel) and `R(1) < 0` (`\beta_m < 0`), rest becomes unstable
   (`R'(0) > 0`) and an interior attracting equilibrium appears in `(0, 1)`.
5. **Section 2.4 discrepancy counterexamples (`README.md#formalization-notes`)**: explicit
   polynomial counterexamples demonstrating necessity of the global threshold and tail-sign
   conditions in `OperationalModes.lean`.

## Source correspondence

* `knowles_etal.tex`: Section 2.4, Section 3.2 (`knowles_etal.tex:263-283`, Figure 5), and
  Section 4.

## Formalization Notes

* See `README.md#formalization-notes` for `errata_counterexample_small_positive_beta2`,
  `counterexample_detector_pos_higher_order`, and `counterexample_integrator_neg_higher_order`.
-/

public section

open Polynomial Finset Set

namespace Papers.arxiv_2510_01386

/-! ### Magnitude monotonicity and lowest nonlinear deviation -/

/-- Increasing `|\beta_m|` strictly increases the magnitude of the `m`-th derivative at rest,
`|R^{(m)}(0)| = m! |\beta_m|` (Section 2.4: larger `|\beta_m|` strengthens curvature). -/
theorem abs_iteratedDeriv_rest_eq_factorial_mul_abs_lowest {R : Polynomial ℝ} :
    |iteratedDeriv (lowestNonlinearIndex R) (fun y ↦ R.eval y) 0| =
      ((lowestNonlinearIndex R).factorial : ℝ) * |lowestNonlinearCoeff R| := by
  rw [Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv,
    ← Polynomial.taylor_coeff 0 R (lowestNonlinearIndex R), Polynomial.taylor_zero]
  simp [abs_mul, lowestNonlinearCoeff_def]

/-- Strict monotonicity of the `m`-th derivative magnitude with respect to `|\beta_m|`. -/
theorem abs_iteratedDeriv_rest_lt_of_abs_lowest_lt {R₁ R₂ : Polynomial ℝ}
    (hm : lowestNonlinearIndex R₁ = lowestNonlinearIndex R₂)
    (habs : |lowestNonlinearCoeff R₁| < |lowestNonlinearCoeff R₂|) :
    |iteratedDeriv (lowestNonlinearIndex R₁) (fun y ↦ R₁.eval y) 0| <
      |iteratedDeriv (lowestNonlinearIndex R₂) (fun y ↦ R₂.eval y) 0| := by
  rw [abs_iteratedDeriv_rest_eq_factorial_mul_abs_lowest,
    abs_iteratedDeriv_rest_eq_factorial_mul_abs_lowest, hm]
  have hfac : (0 : ℝ) < ((lowestNonlinearIndex R₂).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact mul_lt_mul_of_pos_left habs hfac

/-- Perturbing the linear leak term `\beta_1` (`R + C (\Delta \beta_1) * X`) preserves all
nonlinear terms `j ≥ 2`, while shifting `R'(y)` uniformly by `d`. -/
theorem perturbLinear_coeff_ge_two_and_deriv (R : Polynomial ℝ) (d : ℝ) :
    (∀ j ≥ 2, (R + C d * X).coeff j = R.coeff j) ∧
      (∀ y : ℝ, (R + C d * X).derivative.eval y = R.derivative.eval y + d) := by
  refine ⟨fun j hj ↦ ?_, fun y ↦ by simp [Polynomial.derivative_add]⟩
  have hj1 : j ≠ 1 := by omega
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, ite_eq_right hj1, add_zero]

/-- **Sign of the lowest nonlinear deviation near rest**: for any polynomial
`R(y)` with `R(0) = 0` and lowest nonlinear order `m ≥ 2` (`\beta_m = lowestNonlinearCoeff R`),
there exists `δ > 0` such that on `(0, δ)`:
* if `\beta_m > 0`, then both `R(y) > \beta_1 y` and `R'(y) > \beta_1`;
* if `\beta_m < 0`, then both `R(y) < \beta_1 y` and `R'(y) < \beta_1`. -/
theorem nonlinear_deviation_sign_near_rest {R : Polynomial ℝ} (hR0 : R.eval 0 = 0)
    (hnl : HasNonlinearity R) :
    ∃ δ > 0, ∀ y ∈ Set.Ioo (0 : ℝ) δ,
      (0 < lowestNonlinearCoeff R →
        R.coeff 1 * y < R.eval y ∧ R.coeff 1 < R.derivative.eval y) ∧
      (lowestNonlinearCoeff R < 0 →
        R.eval y < R.coeff 1 * y ∧ R.derivative.eval y < R.coeff 1) := by
  set m := lowestNonlinearIndex R
  have hm2 : 2 ≤ m := lowestNonlinearIndex_ge_two hnl
  let T : Polynomial ℝ :=
    ∑ j ∈ Finset.Icc m R.natDegree, Polynomial.monomial (j - m) (R.coeff j)
  let Td : Polynomial ℝ :=
    ∑ j ∈ Finset.Icc m R.natDegree, Polynomial.monomial (j - m) ((j : ℝ) * R.coeff j)
  have hT_eval : ∀ y : ℝ, R.eval y - R.coeff 1 * y = y ^ m * T.eval y := by
    intro y
    have hdec := eval_eq_linear_add_lowest_add_tail hR0 hnl y
    have hsplit : Finset.Icc m R.natDegree = {m} ∪ Finset.Icc (m + 1) R.natDegree := by
      ext j
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      have hm_le : m ≤ R.natDegree := by
        by_contra hlt
        push Not at hlt
        exact lowestNonlinearCoeff_ne_zero hnl (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
      omega
    have hdisj : Disjoint ({m} : Finset ℕ) (Finset.Icc (m + 1) R.natDegree) := by
      rw [Finset.disjoint_left]
      intro j hj hji
      simp only [Finset.mem_singleton] at hj
      simp only [Finset.mem_Icc] at hji
      omega
    have hTeval' : y ^ m * T.eval y =
        lowestNonlinearCoeff R * y ^ m +
          ∑ j ∈ Finset.Icc (m + 1) R.natDegree, R.coeff j * y ^ j := by
      dsimp [T]
      have hsum_eval :
          (∑ j ∈ Finset.Icc m R.natDegree, Polynomial.monomial (j - m) (R.coeff j)).eval y =
          ∑ j ∈ Finset.Icc m R.natDegree, (Polynomial.monomial (j - m) (R.coeff j)).eval y :=
        map_sum (Polynomial.evalRingHom y)
          (fun j ↦ Polynomial.monomial (j - m) (R.coeff j)) (Finset.Icc m R.natDegree)
      rw [hsum_eval, Finset.mul_sum, hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
      simp only [Polynomial.eval_monomial, Nat.sub_self, pow_zero, mul_one,
        lowestNonlinearCoeff_def]
      have hsum_tail :
          ∑ j ∈ Finset.Icc (m + 1) R.natDegree, y ^ m * (R.coeff j * y ^ (j - m)) =
          ∑ j ∈ Finset.Icc (m + 1) R.natDegree, R.coeff j * y ^ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hmj : m ≤ j := by
          have := (Finset.mem_Icc.mp hj).1
          omega
        have hpow : y ^ m * y ^ (j - m) = y ^ j := by
          rw [← pow_add, Nat.add_sub_cancel' hmj]
        calc
          y ^ m * (R.coeff j * y ^ (j - m)) = R.coeff j * (y ^ m * y ^ (j - m)) := by ring
          _ = R.coeff j * y ^ j := by rw [hpow]
      rw [hsum_tail]
      change y ^ m * R.coeff m + _ = R.coeff m * y ^ m + _
      ring
    linarith
  have hTd_eval : ∀ y : ℝ, y ≠ 0 →
      (R.derivative.eval y - R.coeff 1) = y ^ (m - 1) * Td.eval y := by
    intro y hy0
    have hm1 : 1 ≤ m := by omega
    have hmul_y : y * (R.derivative.eval y - R.coeff 1) = y * (y ^ (m - 1) * Td.eval y) := by
      have hy_pow : y * y ^ (m - 1) = y ^ m := by
        calc
          y * y ^ (m - 1) = y ^ 1 * y ^ (m - 1) := by rw [pow_one]
          _ = y ^ (1 + (m - 1)) := by rw [← pow_add]
          _ = y ^ m := by rw [Nat.add_sub_cancel' hm1]
      have hderiv_sum : y * R.derivative.eval y =
          R.coeff 1 * y + ∑ j ∈ Finset.Icc m R.natDegree, (j : ℝ) * R.coeff j * y ^ j := by
        rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
        have hm_le : m ≤ R.natDegree := by
          by_contra hlt
          push Not at hlt
          exact lowestNonlinearCoeff_ne_zero hnl (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
        have hdeg_le : R.derivative.natDegree + 1 ≤ R.natDegree := by
          rcases Nat.eq_zero_or_pos R.derivative.natDegree with h0 | hpos
          · omega
          · have hlt := Polynomial.natDegree_derivative_lt (by omega : R.natDegree ≠ 0)
            omega
        have hsum_deriv :
            ∑ k ∈ Finset.range (R.derivative.natDegree + 1),
              y * (R.derivative.coeff k * y ^ k) =
            ∑ k ∈ Finset.range R.natDegree,
              y * (R.derivative.coeff k * y ^ k) := by
          rw [← Finset.sum_subset (Finset.range_mono hdeg_le)]
          intro k hk hk_not
          have hk_gt : R.derivative.natDegree < k := by
            simp only [Finset.mem_range] at hk hk_not
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, zero_mul, mul_zero]
        rw [hsum_deriv]
        have hbij : ∑ k ∈ Finset.range R.natDegree, y * (R.derivative.coeff k * y ^ k) =
            ∑ j ∈ Finset.Icc 1 R.natDegree, (j : ℝ) * R.coeff j * y ^ j := by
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
        rw [hbij]
        have hsplit1 : Finset.Icc 1 R.natDegree =
            ({1} ∪ Finset.Ico 2 m) ∪ Finset.Icc m R.natDegree := by
          ext j
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_Icc]
          omega
        have hdisj_a : Disjoint ({1} : Finset ℕ) (Finset.Ico 2 m) := by
          rw [Finset.disjoint_left]
          intro j hj hji
          simp only [Finset.mem_singleton] at hj
          simp only [Finset.mem_Ico] at hji
          omega
        have hdisj_b : Disjoint ({1} ∪ Finset.Ico 2 m : Finset ℕ) (Finset.Icc m R.natDegree) := by
          rw [Finset.disjoint_left]
          intro j hj hji
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hj
          simp only [Finset.mem_Icc] at hji
          omega
        rw [hsplit1, Finset.sum_union hdisj_b, Finset.sum_union hdisj_a, Finset.sum_singleton]
        have hmid : ∑ j ∈ Finset.Ico 2 m, (j : ℝ) * R.coeff j * y ^ j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_mem := Finset.mem_Ico.mp hj
          rw [coeff_eq_zero_of_lt_lowestNonlinearIndex hnl hj_mem.1 hj_mem.2, mul_zero, zero_mul]
        simp only [Nat.cast_one, one_mul, pow_one, hmid, add_zero]
      have hTdeval' : y ^ m * Td.eval y =
          ∑ j ∈ Finset.Icc m R.natDegree, (j : ℝ) * R.coeff j * y ^ j := by
        dsimp [Td]
        have hsum_eval :
            (∑ j ∈ Finset.Icc m R.natDegree,
              Polynomial.monomial (j - m) ((j : ℝ) * R.coeff j)).eval y =
            ∑ j ∈ Finset.Icc m R.natDegree,
              (Polynomial.monomial (j - m) ((j : ℝ) * R.coeff j)).eval y :=
          map_sum (Polynomial.evalRingHom y)
            (fun j ↦ Polynomial.monomial (j - m) ((j : ℝ) * R.coeff j))
            (Finset.Icc m R.natDegree)
        rw [hsum_eval, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hmj : m ≤ j := (Finset.mem_Icc.mp hj).1
        simp only [Polynomial.eval_monomial]
        have hpow : y ^ m * y ^ (j - m) = y ^ j := by
          rw [← pow_add, Nat.add_sub_cancel' hmj]
        calc
          y ^ m * ((j : ℝ) * R.coeff j * y ^ (j - m)) =
              (j : ℝ) * R.coeff j * (y ^ m * y ^ (j - m)) := by ring
          _ = (j : ℝ) * R.coeff j * y ^ j := by rw [hpow]
      calc
        y * (R.derivative.eval y - R.coeff 1) = y * R.derivative.eval y - R.coeff 1 * y := by ring
        _ = ∑ j ∈ Finset.Icc m R.natDegree, (j : ℝ) * R.coeff j * y ^ j := by
            rw [hderiv_sum]
            ring
        _ = y ^ m * Td.eval y := hTdeval'.symm
        _ = y * (y ^ (m - 1) * Td.eval y) := by rw [← hy_pow]; ring
    exact mul_left_cancel₀ hy0 hmul_y
  have hT0 : T.eval 0 = lowestNonlinearCoeff R := by
    have hm_le : m ≤ R.natDegree := by
      by_contra hlt
      push Not at hlt
      exact lowestNonlinearCoeff_ne_zero hnl (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
    dsimp [T]
    have hsum_eval :
        (∑ j ∈ Finset.Icc m R.natDegree, Polynomial.monomial (j - m) (R.coeff j)).eval 0 =
        ∑ j ∈ Finset.Icc m R.natDegree, (Polynomial.monomial (j - m) (R.coeff j)).eval 0 :=
      map_sum (Polynomial.evalRingHom 0)
        (fun j ↦ Polynomial.monomial (j - m) (R.coeff j)) (Finset.Icc m R.natDegree)
    rw [hsum_eval, Finset.sum_eq_single m]
    · simp only [Polynomial.eval_monomial, Nat.sub_self, pow_zero, mul_one,
        lowestNonlinearCoeff_def]
      rfl
    · intro j hj hjm
      have hmj : m < j := lt_of_le_of_ne (Finset.mem_Icc.mp hj).1 hjm.symm
      have hsub_ne : j - m ≠ 0 := by omega
      simp [Polynomial.eval_monomial, zero_pow hsub_ne]
    · intro hm_not
      exact False.elim (hm_not (Finset.mem_Icc.mpr ⟨le_rfl, hm_le⟩))
  have hTd0 : Td.eval 0 = (m : ℝ) * lowestNonlinearCoeff R := by
    have hm_le : m ≤ R.natDegree := by
      by_contra hlt
      push Not at hlt
      exact lowestNonlinearCoeff_ne_zero hnl (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
    dsimp [Td]
    have hsum_eval :
        (∑ j ∈ Finset.Icc m R.natDegree,
          Polynomial.monomial (j - m) ((j : ℝ) * R.coeff j)).eval 0 =
        ∑ j ∈ Finset.Icc m R.natDegree,
          (Polynomial.monomial (j - m) ((j : ℝ) * R.coeff j)).eval 0 :=
      map_sum (Polynomial.evalRingHom 0)
        (fun j ↦ Polynomial.monomial (j - m) ((j : ℝ) * R.coeff j))
        (Finset.Icc m R.natDegree)
    rw [hsum_eval, Finset.sum_eq_single m]
    · simp only [Polynomial.eval_monomial, Nat.sub_self, pow_zero, mul_one,
        lowestNonlinearCoeff_def]
      rfl
    · intro j hj hjm
      have hmj : m < j := lt_of_le_of_ne (Finset.mem_Icc.mp hj).1 hjm.symm
      have hsub_ne : j - m ≠ 0 := by omega
      simp [Polynomial.eval_monomial, zero_pow hsub_ne]
    · intro hm_not
      exact False.elim (hm_not (Finset.mem_Icc.mpr ⟨le_rfl, hm_le⟩))
  have hbm_ne : lowestNonlinearCoeff R ≠ 0 := lowestNonlinearCoeff_ne_zero hnl
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rcases lt_or_gt_of_ne hbm_ne with hbm_neg | hbm_pos
  · have hT_ev : ∀ᶠ y in nhds 0, T.eval y < 0 :=
      T.continuous.continuousAt.tendsto.eventually (gt_mem_nhds (by rwa [hT0]))
    have hTd_ev : ∀ᶠ y in nhds 0, Td.eval y < 0 :=
      Td.continuous.continuousAt.tendsto.eventually
        (gt_mem_nhds (by rw [hTd0]; exact mul_neg_of_pos_of_neg hm_pos hbm_neg))
    rw [Metric.eventually_nhds_iff] at hT_ev hTd_ev
    rcases hT_ev with ⟨δ₁, hδ₁, hball₁⟩
    rcases hTd_ev with ⟨δ₂, hδ₂, hball₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
    have hy1 : dist y 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
      exact lt_of_lt_of_le hy.2 (min_le_left _ _)
    have hy2 : dist y 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
      exact lt_of_lt_of_le hy.2 (min_le_right _ _)
    refine ⟨fun hbad ↦ False.elim (hbm_neg.not_gt hbad), fun _ ↦ ⟨?_, ?_⟩⟩
    · have hlt : R.eval y - R.coeff 1 * y < 0 := by
        rw [hT_eval y]
        exact mul_neg_of_pos_of_neg (pow_pos hy.1 m) (hball₁ hy1)
      linarith
    · have hlt : R.derivative.eval y - R.coeff 1 < 0 := by
        rw [hTd_eval y hy.1.ne']
        exact mul_neg_of_pos_of_neg (pow_pos hy.1 (m - 1)) (hball₂ hy2)
      linarith
  · have hT_ev : ∀ᶠ y in nhds 0, 0 < T.eval y :=
      T.continuous.continuousAt.tendsto.eventually (lt_mem_nhds (by rwa [hT0]))
    have hTd_ev : ∀ᶠ y in nhds 0, 0 < Td.eval y :=
      Td.continuous.continuousAt.tendsto.eventually
        (lt_mem_nhds (by rw [hTd0]; exact mul_pos hm_pos hbm_pos))
    rw [Metric.eventually_nhds_iff] at hT_ev hTd_ev
    rcases hT_ev with ⟨δ₁, hδ₁, hball₁⟩
    rcases hTd_ev with ⟨δ₂, hδ₂, hball₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
    have hy1 : dist y 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
      exact lt_of_lt_of_le hy.2 (min_le_left _ _)
    have hy2 : dist y 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
      exact lt_of_lt_of_le hy.2 (min_le_right _ _)
    refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun hbad ↦ False.elim (hbm_pos.not_gt hbad)⟩
    · have hgt : 0 < R.eval y - R.coeff 1 * y := by
        rw [hT_eval y]
        exact mul_pos (pow_pos hy.1 m) (hball₁ hy1)
      linarith
    · have hgt : 0 < R.derivative.eval y - R.coeff 1 := by
        rw [hTd_eval y hy.1.ne']
        exact mul_pos (pow_pos hy.1 (m - 1)) (hball₂ hy2)
      linarith

/-! ### Linear-term perturbation, positive-leak channels, and Section 2.4 counterexamples -/

/-- **Persistence of hyperbolic equilibria under linear perturbations**: if
`y_*` is a simple equilibrium of `R` (`R(y_*) = 0`, `R'(y_*) ≠ 0`), then for any sufficiently
small neighborhood `(y_* - ε, y_* + ε)` and all sufficiently small perturbations `|d| < δ` of
the linear leak term `R_d = R + d X`, `R_d` retains an equilibrium `y_d \in (y_* - ε, y_* + ε)`
whose linear stability sign (`R_d'(y_d) < 0` or `> 0`) agrees with `R'(y_*)`. -/
theorem hyperbolic_equilibrium_persistence {R : Polynomial ℝ} {ystar : ℝ}
    (heq : R.eval ystar = 0) (hhyp : R.derivative.eval ystar ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : ℝ, |d| < δ → ∃ yd ∈ Set.Ioo (ystar - ε) (ystar + ε),
      (R + C d * X).eval yd = 0 ∧
      (R.derivative.eval ystar < 0 → IsStableEquilibrium (R + C d * X) 0 yd) ∧
      (0 < R.derivative.eval ystar → IsUnstableEquilibrium (R + C d * X) 0 yd) := by
  have hcont_d : Continuous (fun y ↦ R.derivative.eval y) := R.derivative.continuous
  have hpos_or_neg : 0 < R.derivative.eval ystar ∨ R.derivative.eval ystar < 0 :=
    (lt_or_gt_of_ne hhyp).symm
  have hball_deriv : ∃ r > 0, r < ε ∧
      (∀ y ∈ Set.Icc (ystar - r) (ystar + r),
        (R.derivative.eval ystar < 0 → R.derivative.eval y ≤ R.derivative.eval ystar / 2) ∧
        (0 < R.derivative.eval ystar → R.derivative.eval ystar / 2 ≤ R.derivative.eval y)) := by
    rcases hpos_or_neg with hpos | hneg
    · have hev : ∀ᶠ y in nhds ystar, R.derivative.eval ystar / 2 < R.derivative.eval y :=
        hcont_d.continuousAt.tendsto.eventually (lt_mem_nhds (by linarith))
      rw [Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨ρ, hρ, hball⟩
      refine ⟨min (ρ / 2) (ε / 2), lt_min (half_pos hρ) (half_pos hε),
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε), fun y hy ↦ ?_⟩
      have hdist : dist y ystar < ρ := by
        rw [Real.dist_eq, abs_lt]
        have hr : min (ρ / 2) (ε / 2) ≤ ρ / 2 := min_le_left _ _
        constructor <;> linarith [hy.1, hy.2]
      refine ⟨fun hbad ↦ False.elim (hpos.not_gt hbad), fun _ ↦ (hball hdist).le⟩
    · have hev : ∀ᶠ y in nhds ystar, R.derivative.eval y < R.derivative.eval ystar / 2 :=
        hcont_d.continuousAt.tendsto.eventually (gt_mem_nhds (by linarith))
      rw [Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨ρ, hρ, hball⟩
      refine ⟨min (ρ / 2) (ε / 2), lt_min (half_pos hρ) (half_pos hε),
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε), fun y hy ↦ ?_⟩
      have hdist : dist y ystar < ρ := by
        rw [Real.dist_eq, abs_lt]
        have hr : min (ρ / 2) (ε / 2) ≤ ρ / 2 := min_le_left _ _
        constructor <;> linarith [hy.1, hy.2]
      refine ⟨fun _ ↦ (hball hdist).le, fun hbad ↦ False.elim (hneg.not_gt hbad)⟩
  rcases hball_deriv with ⟨r, hr_pos, hr_lt, hder_bound⟩
  let a := ystar - r
  let b := ystar + r
  have ha_lt : a < ystar := by linarith
  have hb_gt : ystar < b := by linarith
  rcases exists_hasDerivAt_eq_slope (fun y ↦ R.eval y) (fun y ↦ R.derivative.eval y)
      ha_lt R.continuous.continuousOn (fun y _ ↦ R.hasDerivAt y) with ⟨c₁, hc₁, hc₁_eq⟩
  rcases exists_hasDerivAt_eq_slope (fun y ↦ R.eval y) (fun y ↦ R.derivative.eval y)
      hb_gt R.continuous.continuousOn (fun y _ ↦ R.hasDerivAt y) with ⟨c₂, hc₂, hc₂_eq⟩
  have hc₁_mem : c₁ ∈ Set.Icc a b := ⟨hc₁.1.le, hc₁.2.le.trans (by linarith)⟩
  have hc₂_mem : c₂ ∈ Set.Icc a b := ⟨(by linarith [hc₂.1] : a ≤ c₂), hc₂.2.le⟩
  let M : ℝ := max |a| |b| + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (|R.derivative.eval ystar| / 4) (r * (|R.derivative.eval ystar| / 2) / M)
  have hδ_pos : 0 < δ := by
    have h1 : 0 < |R.derivative.eval ystar| := abs_pos.mpr hhyp
    positivity
  refine ⟨δ, hδ_pos, fun d hd ↦ ?_⟩
  have hd1 : |d| < |R.derivative.eval ystar| / 4 := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : |d| < r * (|R.derivative.eval ystar| / 2) / M := lt_of_lt_of_le hd (min_le_right _ _)
  have hdM : |d| * M < r * (|R.derivative.eval ystar| / 2) := (lt_div_iff₀ hM_pos).mp hd2
  have hda : |d * a| < r * (|R.derivative.eval ystar| / 2) := by
    rw [abs_mul]
    have haM : |a| < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left haM.le (abs_nonneg d)) hdM
  have hdb : |d * b| < r * (|R.derivative.eval ystar| / 2) := by
    rw [abs_mul]
    have hbM : |b| < M := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbM.le (abs_nonneg d)) hdM
  set Rd := R + C d * X
  have hRd_eval : ∀ y : ℝ, Rd.eval y = R.eval y + d * y := fun y ↦ by simp [Rd]
  have hRd_deriv : ∀ y : ℝ, Rd.derivative.eval y = R.derivative.eval y + d :=
    (perturbLinear_coeff_ge_two_and_deriv R d).2
  have hsign : (Rd.eval a < 0 ∧ 0 < Rd.eval b) ∨ (0 < Rd.eval a ∧ Rd.eval b < 0) := by
    rcases hpos_or_neg with hpos | hneg
    · left
      have habs_val : |R.derivative.eval ystar| = R.derivative.eval ystar := abs_of_pos hpos
      have hRa : R.eval a ≤ -(r * (R.derivative.eval ystar / 2)) := by
        have hder1 := (hder_bound c₁ hc₁_mem).2 hpos
        have hsl : R.eval a = -r * R.derivative.eval c₁ := by
          have : (R.eval ystar - R.eval a) / (ystar - a) = R.derivative.eval c₁ := hc₁_eq.symm
          rw [heq, zero_sub] at this
          have hsub : ystar - a = r := by dsimp [a]; ring
          rw [hsub] at this
          have hmul := (div_eq_iff hr_pos.ne').mp this
          linarith
        nlinarith
      have hRb : r * (R.derivative.eval ystar / 2) ≤ R.eval b := by
        have hder2 := (hder_bound c₂ hc₂_mem).2 hpos
        have hsl : R.eval b = r * R.derivative.eval c₂ := by
          have : (R.eval b - R.eval ystar) / (b - ystar) = R.derivative.eval c₂ := hc₂_eq.symm
          rw [heq, sub_zero] at this
          have hsub : b - ystar = r := by dsimp [b]; ring
          rw [hsub] at this
          have hmul := (div_eq_iff hr_pos.ne').mp this
          linarith
        nlinarith
      rw [hRd_eval a, hRd_eval b]
      rw [habs_val] at hda hdb
      exact ⟨by linarith [(abs_lt.mp hda).2], by linarith [(abs_lt.mp hdb).1]⟩
    · right
      have habs_val : |R.derivative.eval ystar| = -R.derivative.eval ystar := abs_of_neg hneg
      have hRa : r * (-R.derivative.eval ystar / 2) ≤ R.eval a := by
        have hder1 := (hder_bound c₁ hc₁_mem).1 hneg
        have hsl : R.eval a = -r * R.derivative.eval c₁ := by
          have : (R.eval ystar - R.eval a) / (ystar - a) = R.derivative.eval c₁ := hc₁_eq.symm
          rw [heq, zero_sub] at this
          have hsub : ystar - a = r := by dsimp [a]; ring
          rw [hsub] at this
          have hmul := (div_eq_iff hr_pos.ne').mp this
          linarith
        nlinarith
      have hRb : R.eval b ≤ -(r * (-R.derivative.eval ystar / 2)) := by
        have hder2 := (hder_bound c₂ hc₂_mem).1 hneg
        have hsl : R.eval b = r * R.derivative.eval c₂ := by
          have : (R.eval b - R.eval ystar) / (b - ystar) = R.derivative.eval c₂ := hc₂_eq.symm
          rw [heq, sub_zero] at this
          have hsub : b - ystar = r := by dsimp [b]; ring
          rw [hsub] at this
          have hmul := (div_eq_iff hr_pos.ne').mp this
          linarith
        nlinarith
      rw [hRd_eval a, hRd_eval b]
      rw [habs_val] at hda hdb
      exact ⟨by linarith [(abs_lt.mp hda).1], by linarith [(abs_lt.mp hdb).2]⟩
  have hroot : ∃ yd ∈ Set.Icc a b, Rd.eval yd = 0 := by
    have hab_le : a ≤ b := by dsimp [a, b]; linarith
    rcases hsign with ⟨ha_neg, hb_pos⟩ | ⟨ha_pos, hb_neg⟩
    · have hmem : (0 : ℝ) ∈ Set.Icc (Rd.eval a) (Rd.eval b) := ⟨ha_neg.le, hb_pos.le⟩
      exact intermediate_value_Icc hab_le Rd.continuous.continuousOn hmem
    · have hmem : (0 : ℝ) ∈ Set.Icc (Rd.eval b) (Rd.eval a) := ⟨hb_neg.le, ha_pos.le⟩
      exact intermediate_value_Icc' hab_le Rd.continuous.continuousOn hmem
  rcases hroot with ⟨yd, hyd_cc, hyd_eq⟩
  have hyd_ne_a : yd ≠ a := by
    intro h
    rw [h] at hyd_eq
    rcases hsign with ⟨hneg, _⟩ | ⟨hpos, _⟩ <;> linarith
  have hyd_ne_b : yd ≠ b := by
    intro h
    rw [h] at hyd_eq
    rcases hsign with ⟨_, hpos⟩ | ⟨_, hneg⟩ <;> linarith
  have hyd_oo : yd ∈ Set.Ioo (ystar - ε) (ystar + ε) := by
    have hyd_a : a < yd := lt_of_le_of_ne hyd_cc.1 hyd_ne_a.symm
    have hyd_b : yd < b := lt_of_le_of_ne hyd_cc.2 hyd_ne_b
    exact ⟨by dsimp [a] at hyd_a; linarith, by dsimp [b] at hyd_b; linarith⟩
  refine ⟨yd, hyd_oo, hyd_eq, fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  · refine ⟨(isEquilibrium_iff _ _ _).mpr (by simp [hyd_eq]), ?_⟩
    have hder := (hder_bound yd hyd_cc).1 hneg
    have hd_lt : d < -R.derivative.eval ystar / 4 := by
      have := (abs_lt.mp hd1).2
      rwa [abs_of_neg hneg] at this
    rw [hRd_deriv yd]
    linarith
  · refine ⟨(isEquilibrium_iff _ _ _).mpr (by simp [hyd_eq]), ?_⟩
    have hder := (hder_bound yd hyd_cc).2 hpos
    have hd_gt : -R.derivative.eval ystar / 4 < d := by
      have := (abs_lt.mp hd1).1
      rw [abs_of_pos hpos] at this
      linarith
    rw [hRd_deriv yd]
    linarith

/-- **Positive-leak integrator mechanism (calcium channel, Figure 5(b))**:
even when the quadratic/lowest nonlinear coefficient is negative (`R.eval 1 < 0`), a positive
linear leak/bias term `\beta_1 > 0` makes rest (`y = 0`) unstable (`R'(0) > 0`), produces positive
drift `R(y) > 0` on `(0, y_*)` driving voltage up from rest, and guarantees an interior
subthreshold equilibrium `y_* \in (0, 1)` (`R(y_*) = 0`, `R'(y_*) \le 0`, and strictly attracting
`IsStableEquilibrium R 0 y_*` whenever `R'(y_*) \ne 0`) together with a negative-slope point
`y_c \in (0, 1)` where `R'(y_c) < 0` (matching Figure 5(b)). -/
theorem positive_leak_interior_equilibrium {R : Polynomial ℝ} (hR0 : R.eval 0 = 0)
    (hb1 : 0 < R.coeff 1) (hR1 : R.eval 1 < 0) :
    IsUnstableEquilibrium R 0 0 ∧
      (∃ ystar ∈ Set.Ioo (0 : ℝ) 1, IsEquilibrium R 0 ystar ∧ R.derivative.eval ystar ≤ 0 ∧
        (∀ y ∈ Set.Ioo 0 ystar, 0 < R.eval y) ∧
        (R.derivative.eval ystar ≠ 0 → IsStableEquilibrium R 0 ystar)) ∧
      (∃ yc ∈ Set.Ioo (0 : ℝ) 1, R.derivative.eval yc < 0) := by
  have hunst : IsUnstableEquilibrium R 0 0 := rest_unstable_of_coeff_one_pos hR0 hb1
  have hneg_R : (-R).eval 0 = 0 := by simp [hR0]
  have hneg_b1 : (-R).coeff 1 < 0 := by simpa using neg_lt_zero.mpr hb1
  have hneg_R1 : 0 < (-R).eval 1 := by simpa using neg_pos.mpr hR1
  rcases integrator_interior_equilibrium_and_pos_slope hneg_R hneg_b1 hneg_R1 with
    ⟨⟨ystar, hystar, heq, hder_nonneg, hlt, htrans⟩, ⟨yc, hyc, hderiv⟩⟩
  have heq' : IsEquilibrium R 0 ystar := by
    rw [isEquilibrium_iff] at heq ⊢
    simpa using heq
  have hder_nonpos : R.derivative.eval ystar ≤ 0 := by
    rw [Polynomial.derivative_neg, Polynomial.eval_neg, Left.nonneg_neg_iff] at hder_nonneg
    exact hder_nonneg
  refine ⟨hunst, ⟨ystar, hystar, heq', hder_nonpos, fun y hy ↦ ?_, fun hne ↦ ?_⟩,
    ⟨yc, hyc, ?_⟩⟩
  · have hy_neg : (-R).eval y < 0 := hlt y hy
    rw [Polynomial.eval_neg, neg_lt_zero] at hy_neg
    exact hy_neg
  · exact ⟨heq', lt_of_le_of_ne hder_nonpos hne⟩
  · have hd_pos : 0 < (-R).derivative.eval yc := hderiv
    rw [Polynomial.derivative_neg, Polynomial.eval_neg, neg_pos] at hd_pos
    exact hd_pos

private lemma lowestNonlinear_two_of_coeff_two_ne_zero {R : Polynomial ℝ}
    (hc2 : R.coeff 2 ≠ 0) :
    HasNonlinearity R ∧ lowestNonlinearIndex R = 2 ∧ lowestNonlinearCoeff R = R.coeff 2 := by
  have hnl : HasNonlinearity R := ⟨2, le_rfl, hc2⟩
  have hm : lowestNonlinearIndex R = 2 := by
    have hge : 2 ≤ lowestNonlinearIndex R := lowestNonlinearIndex_ge_two hnl
    have hle : lowestNonlinearIndex R ≤ 2 := lowestNonlinearIndex_le le_rfl hc2
    omega
  exact ⟨hnl, hm, by rw [lowestNonlinearCoeff_def, hm]⟩

/-- **Section 2.4 counterexample (`README.md#formalization-notes`)**: in Section 2.4
(`knowles_etal.tex:192`), the paper
states without a lower bound on `\beta_m` (or `R(1) > 0`) that when `\beta_1 = -1` and
`\beta_m > 0`, `f'(y) > 0` and a repellor exists near rest on `(0, 1]`. For the genuine
polynomial `R(y) = (1/4) y^2 - y` (`R(0) = 0`, `\beta_1 = -1`, `m = 2`, `\beta_2 = 1/4 > 0`),
`R(y) < 0` and `R'(y) < 0` hold everywhere on `(0, 1]`, so no interior equilibrium or point
with `R'(y) > 0` exists in `(0, 1]`. -/
theorem errata_counterexample_small_positive_beta2 :
    let R : Polynomial ℝ := C (1 / 4 : ℝ) * X ^ 2 - X
    R.eval 0 = 0 ∧ R.coeff 1 = -1 ∧ HasNonlinearity R ∧
      lowestNonlinearIndex R = 2 ∧ lowestNonlinearCoeff R = 1 / 4 ∧
      (∀ y ∈ Set.Ioc (0 : ℝ) 1, R.eval y < 0 ∧ R.derivative.eval y < 0) := by
  intro R
  have hR0 : R.eval 0 = 0 := by simp [R]
  have hc1 : R.coeff 1 = -1 := by
    simp [R, Polynomial.coeff_X]
  have hc2 : R.coeff 2 = 1 / 4 := by
    simp [R, Polynomial.coeff_X]
  rcases lowestNonlinear_two_of_coeff_two_ne_zero (by rw [hc2]; norm_num) with ⟨hnl, hm, hbm⟩
  rw [hc2] at hbm
  refine ⟨hR0, hc1, hnl, hm, hbm, fun y hy ↦ ?_⟩
  have hval : R.eval y = (1 / 4) * y ^ 2 - y := by simp [R]
  have hdval : R.derivative.eval y = (1 / 2) * y - 1 := by
    simp only [R, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one]
    simp [Polynomial.eval_X]
    ring
  rw [hval, hdval]
  refine ⟨?_, ?_⟩
  · have hy2 : y ^ 2 ≤ y := by nlinarith [hy.1, hy.2]
    nlinarith [hy.1]
  · linarith [hy.2]

/-- **Section 2.4 detector counterexample (`README.md#formalization-notes`)**: in Section 2.4
(`knowles_etal.tex:192`), the paper claims that under `\beta_1 = -1` and `\beta_m < 0`,
`f'(y) < 0` and coincidence-detector behavior holds globally. While `R(y) < 0` and
`R'(y) < 0` hold locally near rest (`detector_local_attracting_near_rest`), positive
higher-order terms can dominate on `(0, 1]`: for `R(y) = 4 y^3 - y^2 - y` (`R(0) = 0`,
`\beta_1 = -1`, `m = 2`, `\beta_2 = -1 < 0`), `R(1) = 2 > 0`, `R'(1) = 9 > 0`, and there is a
repelling equilibrium `y_* \in (0, 1)`. Hence `detector_mode_of_nonpos_nonlinear` requires
`\forall j \ge 2, \beta_j \le 0` for its global `(0, \infty)` conclusion. -/
theorem counterexample_detector_pos_higher_order :
    let R : Polynomial ℝ := C (4 : ℝ) * X ^ 3 - X ^ 2 - X
    R.eval 0 = 0 ∧ R.coeff 1 = -1 ∧ HasNonlinearity R ∧
      lowestNonlinearIndex R = 2 ∧ lowestNonlinearCoeff R = -1 ∧
      0 < R.eval 1 ∧ 0 < R.derivative.eval 1 ∧
      ∃ ystar ∈ Set.Ioo (0 : ℝ) 1, IsUnstableEquilibrium R 0 ystar := by
  intro R
  have hR0 : R.eval 0 = 0 := by simp [R]
  have hc1 : R.coeff 1 = -1 := by simp [R, Polynomial.coeff_X]
  have hc2 : R.coeff 2 = -1 := by simp [R, Polynomial.coeff_X]
  rcases lowestNonlinear_two_of_coeff_two_ne_zero (by rw [hc2]; norm_num) with ⟨hnl, hm, hbm⟩
  rw [hc2] at hbm
  have hR1 : 0 < R.eval 1 := by simp [R]; norm_num
  have hd1 : 0 < R.derivative.eval 1 := by
    have hd : R.derivative.eval 1 = 9 := by
      simp only [R, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.derivative_X,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      norm_num
    linarith
  refine ⟨hR0, hc1, hnl, hm, hbm, hR1, hd1, ?_⟩
  rcases integrator_interior_equilibrium_and_pos_slope hR0 (by rw [hc1]; norm_num) hR1 with
    ⟨⟨ystar, hystar, heq, _, _, htrans⟩, _⟩
  refine ⟨ystar, hystar, htrans ?_⟩
  have hval : 4 * ystar ^ 3 - ystar ^ 2 - ystar = 0 := by
    rw [isEquilibrium_iff, add_zero] at heq
    simpa [R] using heq
  have hquad : 4 * ystar ^ 2 - ystar - 1 = 0 := by
    have hmul : ystar * (4 * ystar ^ 2 - ystar - 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hystar.1.ne'
  have hdval : R.derivative.eval ystar = 12 * ystar ^ 2 - 2 * ystar - 1 := by
    simp only [R, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    ring
  rw [hdval]
  nlinarith [hystar.1]

/-- **Section 2.4 integrator tail counterexample (`README.md#formalization-notes`)**: even when
`R(0) = 0`, `\beta_1 = -1`, `\beta_m > 0`, and `R(1) > 0`, negative higher-order terms can
create attracting interior equilibria in `(0, 1)`. For
`R(y) = (32/3) y^4 - 16 y^3 + (22/3) y^2 - y` (`R(0) = 0`, `\beta_1 = -1`, `m = 2`,
`\beta_2 = 22/3 > 0`, `R(1) = 1 > 0`), `y_* = 1/2 \in (0, 1)` satisfies `R(1/2) = 0` and
`R'(1/2) = -1/3 < 0` (`IsStableEquilibrium R 0 (1/2)`). Hence
`integrator_repelling_equilibrium_of_nonneg_tail` requires `\forall j \ge 2, 0 \le \beta_j` to
guarantee that every interior equilibrium in `(0, 1)` is strictly repelling. -/
theorem counterexample_integrator_neg_higher_order :
    let R : Polynomial ℝ :=
      C (32 / 3 : ℝ) * X ^ 4 - C (16 : ℝ) * X ^ 3 + C (22 / 3 : ℝ) * X ^ 2 - X
    R.eval 0 = 0 ∧ R.coeff 1 = -1 ∧ HasNonlinearity R ∧
      lowestNonlinearIndex R = 2 ∧ lowestNonlinearCoeff R = 22 / 3 ∧
      0 < R.eval 1 ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ IsStableEquilibrium R 0 (1 / 2) := by
  intro R
  have hR0 : R.eval 0 = 0 := by simp [R]
  have hc1 : R.coeff 1 = -1 := by simp [R, Polynomial.coeff_X]
  have hc2 : R.coeff 2 = 22 / 3 := by simp [R, Polynomial.coeff_X]
  rcases lowestNonlinear_two_of_coeff_two_ne_zero (by rw [hc2]; norm_num) with ⟨hnl, hm, hbm⟩
  rw [hc2] at hbm
  have hR1 : 0 < R.eval 1 := by simp [R]; norm_num
  refine ⟨hR0, hc1, hnl, hm, hbm, hR1, ⟨by norm_num, by norm_num⟩, ?_⟩
  refine ⟨(isEquilibrium_iff _ _ _).mpr ?_, ?_⟩
  · simp [R]
    norm_num
  · have hdval : R.derivative.eval (1 / 2) = -1 / 3 := by
      simp only [R, Polynomial.derivative_sub, Polynomial.derivative_add,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      norm_num
    rw [hdval]
    norm_num

/-- **Joint non-vacuity check on explicit polynomial models**:
verifies simultaneously on concrete domain polynomials that:
1. Coincidence detector `R_cd(y) = -y - 12.5 y^2 - 0.3125 y^3` satisfies `R_cd(0) = 0`,
   `\beta_1 = -1`, `\beta_2 = -12.5 < 0`, and global detector behavior on `(0, 1]`;
2. Integrator `R_int(y) = -y + 12.5 y^2 + 0.3125 y^3` satisfies `R_int(0) = 0`, `\beta_1 = -1`,
   `R_int(1) > 0`, and possesses a strictly repelling threshold equilibrium `y_* \in (0, 1)`;
3. Calcium positive-leak channel `R_ca(y) = y - 2.5 y^2` satisfies `R_ca(0) = 0`,
   `\beta_1 = +1`, `R_ca(1) < 0`, and an attracting interior equilibrium `y_* = 2/5 \in (0, 1)`. -/
theorem concrete_channel_modes_witnesses :
    let R_cd : Polynomial ℝ := -(C (5 / 16 : ℝ) * X ^ 3) - C (25 / 2 : ℝ) * X ^ 2 - X
    let R_int : Polynomial ℝ := C (5 / 16 : ℝ) * X ^ 3 + C (25 / 2 : ℝ) * X ^ 2 - X
    let R_ca : Polynomial ℝ := -(C (5 / 2 : ℝ) * X ^ 2) + X
    (R_cd.eval 0 = 0 ∧ R_cd.coeff 1 = -1 ∧ R_cd.coeff 2 < 0 ∧
        ∀ y ∈ Set.Ioc (0 : ℝ) 1, R_cd.eval y < 0 ∧ R_cd.derivative.eval y < 0) ∧
      (R_int.eval 0 = 0 ∧ R_int.coeff 1 = -1 ∧ 0 < R_int.coeff 2 ∧ 0 < R_int.eval 1 ∧
        ∃ ystar ∈ Set.Ioo (0 : ℝ) 1, IsUnstableEquilibrium R_int 0 ystar) ∧
      (R_ca.eval 0 = 0 ∧ R_ca.coeff 1 = 1 ∧ R_ca.coeff 2 < 0 ∧ R_ca.eval 1 < 0 ∧
        IsUnstableEquilibrium R_ca 0 0 ∧ IsStableEquilibrium R_ca 0 (2 / 5)) := by
  intro R_cd R_int R_ca
  have hcd0 : R_cd.eval 0 = 0 := by simp [R_cd]
  have hcd1 : R_cd.coeff 1 = -1 := by simp [R_cd, Polynomial.coeff_X]
  have hcd2 : R_cd.coeff 2 = -(25 / 2) := by simp [R_cd, Polynomial.coeff_X]
  have hint0 : R_int.eval 0 = 0 := by simp [R_int]
  have hint1 : R_int.coeff 1 = -1 := by simp [R_int, Polynomial.coeff_X]
  have hint2 : R_int.coeff 2 = 25 / 2 := by simp [R_int, Polynomial.coeff_X]
  have hint_one : 0 < R_int.eval 1 := by simp [R_int]; norm_num
  have hca0 : R_ca.eval 0 = 0 := by simp [R_ca]
  have hca1 : R_ca.coeff 1 = 1 := by simp [R_ca, Polynomial.coeff_X]
  have hca2 : R_ca.coeff 2 = -(5 / 2) := by simp [R_ca, Polynomial.coeff_X]
  have hca_one : R_ca.eval 1 < 0 := by simp [R_ca]; norm_num
  refine ⟨⟨hcd0, hcd1, by rw [hcd2]; norm_num, fun y hy ↦ ?_⟩,
    ⟨hint0, hint1, by rw [hint2]; norm_num, hint_one, ?_⟩,
    ⟨hca0, hca1, by rw [hca2]; norm_num, hca_one, rest_unstable_of_coeff_one_pos hca0
      (by rw [hca1]; norm_num), ?_⟩⟩
  · have hnonpos : ∀ j ≥ 2, R_cd.coeff j ≤ 0 := by
      intro j hj
      have hj1 : j ≠ 1 := by omega
      have hj3_or : j = 3 ∨ j = 2 ∨ (j ≠ 3 ∧ j ≠ 2) := by omega
      rcases hj3_or with rfl | rfl | ⟨h3, h2⟩
      · simp [R_cd, Polynomial.coeff_X]
        norm_num
      · rw [hcd2]
        norm_num
      · simp [R_cd, Polynomial.coeff_X, hj1.symm, h3, h2]
    have hdet := detector_mode_of_nonpos_nonlinear hcd0 (by rw [hcd1]; norm_num) hnonpos hy.1
    exact ⟨hdet.1, hdet.2.1⟩
  · rcases integrator_interior_equilibrium_and_pos_slope hint0 (by rw [hint1]; norm_num)
      hint_one with ⟨⟨ystar, hystar, heq, _, _, _⟩, _⟩
    have hnl_int : HasNonlinearity R_int := ⟨2, le_rfl, by rw [hint2]; norm_num⟩
    have hm_int : lowestNonlinearIndex R_int = 2 := by
      have hge := lowestNonlinearIndex_ge_two hnl_int
      have hle := lowestNonlinearIndex_le le_rfl (by rw [hint2]; norm_num)
      omega
    have hbm_pos : 0 < lowestNonlinearCoeff R_int := by
      rw [lowestNonlinearCoeff_def, hm_int, hint2]
      norm_num
    have hnonneg : ∀ j ≥ 2, 0 ≤ R_int.coeff j := by
      intro j hj
      have hj1 : j ≠ 1 := by omega
      have hj3_or : j = 3 ∨ j = 2 ∨ (j ≠ 3 ∧ j ≠ 2) := by omega
      rcases hj3_or with rfl | rfl | ⟨h3, h2⟩
      · simp [R_int, Polynomial.coeff_X]
        norm_num
      · rw [hint2]
        norm_num
      · simp [R_int, Polynomial.coeff_X, hj1.symm, h3, h2]
    have heq_eval : R_int.eval ystar = 0 := by
      rw [isEquilibrium_iff, add_zero] at heq
      exact heq
    exact ⟨ystar, hystar, integrator_repelling_equilibrium_of_nonneg_tail hint0 hnl_int hnonneg
      hbm_pos hystar heq_eval⟩
  · refine ⟨(isEquilibrium_iff _ _ _).mpr ?_, ?_⟩
    · simp [R_ca]
      norm_num
    · have hdval : R_ca.derivative.eval (2 / 5) = -1 := by
        simp only [R_ca, Polynomial.derivative_add, Polynomial.derivative_neg,
          Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.eval_add,
          Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        norm_num
      rw [hdval]
      norm_num

end Papers.arxiv_2510_01386
