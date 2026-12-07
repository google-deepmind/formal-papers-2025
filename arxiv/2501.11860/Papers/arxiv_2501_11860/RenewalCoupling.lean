module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Shirin Jalali,
"Bayesian Despeckling of Structured Sources", arXiv:2501.11860 (v2),
https://arxiv.org/abs/2501.11860. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2501_11860.ChiStirling
public import Papers.arxiv_2501_11860.MarkovOptimization
public import TauCeti.Probability.MarkovChain.Simulation

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2501_11860.GeometricTail

/-!
# Geometric Segment-MSE Series and Coin-Flip Run Decomposition

This module develops the geometric-weighted segment MSE series bounds and the deterministic
run decomposition of finite Bernoulli coin-flip sequences realizing a stationary 1-Markov
piecewise-constant source in Section 4 of *Bayesian Despeckling of Structured Sources*
(`arXiv:2501.11860v2`).

## Main declarations

* `Papers.arxiv_2501_11860.log_sub_quad_le`, `robbinsTailTerm`,
  `summable_speckleSegmentMSE_geom`, `summable_robbinsTailTerm_geom`,
  `tsum_speckleSegmentMSE_geom_ge`, `tsum_speckleSegmentMSE_geom_le`: geometric-weighted segment
  MSE series, exact `T = 1, 2` terms with repaired `c_1 = 3 - √(2 / π) - √π`, and Robbins lower
  and upper bounds.
* `Papers.arxiv_2501_11860.boolRuns`, `valsOfRuns`, `chainOfBool`,
  `exists_piecewiseConstSeq_chainOfBool`, `randomizedChain_eq_chainOfBool`, `weightBool`,
  `sum_weightBool_eq_one`: deterministic run decomposition and product weights of finite
  coin-flip trajectories.

## Source correspondence

* Section 4, Eq. (22) & Eq. (31) (lines 621–658, 773–776).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2501_11860

/-! ### Elementary logarithmic inequalities and geometric segment-MSE series -/

/-- For all `u ≥ 0`, `u^2 / (2 * (1 + u)) ≤ u - log (1 + u)`. -/
theorem log_sub_quad_le {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u)) ≤ u - Real.log (1 + u) := by
  let f : ℝ → ℝ := fun v ↦ v - v ^ 2 / (2 * (1 + v)) - Real.log (1 + v)
  have hderiv : ∀ v ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt f (v ^ 2 / (2 * (1 + v) ^ 2)) v := by
    intro v hv
    have hv0 : 0 ≤ v := hv.1
    have h1v : (1 : ℝ) + v ≠ 0 := by linarith
    have h1x : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 v := by
      have h := (hasDerivAt_const v (1 : ℝ)).add (hasDerivAt_id v)
      have hfn : ((fun _ : ℝ ↦ (1 : ℝ)) + id) = fun x ↦ 1 + x := rfl
      have hval : (0 : ℝ) + 1 = 1 := zero_add 1
      rwa [hfn, hval] at h
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * (1 + x)))
        ((2 * v * (2 * (1 + v)) - v ^ 2 * 2) / (2 * (1 + v)) ^ 2) v := by
      have h := (hasDerivAt_pow 2 v).div (h1x.const_mul 2) (mul_ne_zero two_ne_zero h1v)
      exact h.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + v)) v :=
      (h1x.log h1v).congr_deriv (by ring)
    have htot := ((hasDerivAt_id v).sub hd1).sub hd2
    refine htot.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · refine ContinuousOn.sub (ContinuousOn.sub continuousOn_id ?_) ?_
      · exact ContinuousOn.div (by fun_prop) (by fun_prop)
          fun v hv ↦ mul_ne_zero two_ne_zero (by linarith [hv.1])
      · exact ContinuousOn.log (by fun_prop) fun v hv ↦ by linarith [hv.1]
    · intro v hv
      exact (hderiv v (interior_subset hv)).differentiableAt.differentiableWithinAt
    · intro v hv
      have hv_mem := interior_subset hv
      rw [(hderiv v hv_mem).deriv]
      positivity
  have hle : 0 ≤ f u := by
    simpa [f] using hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  dsimp only [f] at hle
  linarith

private theorem log_one_sub_le_sub_half_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log (1 - u) ≤ -u - u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun v ↦ -v - v ^ 2 / 2 - Real.log (1 - v)
  have hderiv : ∀ v ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (v ^ 2 / (1 - v)) v := by
    intro v hv
    have hv1 : 1 - v ≠ 0 := by linarith [hv.2, hu1]
    have hd1 : HasDerivAt (fun x : ℝ ↦ -x - x ^ 2 / 2) (-1 - v) v := by
      have h := (hasDerivAt_id v).neg.sub ((hasDerivAt_pow 2 v).div_const 2)
      refine h.congr_deriv ?_
      ring
    have h1mx : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) v := by
      have h := (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)
      have hfn : ((fun _ : ℝ ↦ (1 : ℝ)) - id) = fun x ↦ 1 - x := rfl
      have hval : (0 : ℝ) - 1 = -1 := by ring
      rwa [hfn, hval] at h
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - v)⁻¹) v :=
      (h1mx.log hv1).congr_deriv (by ring)
    have htot := hd1.sub hd2
    refine htot.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · refine ContinuousOn.sub (by fun_prop) ?_
      exact ContinuousOn.log (by fun_prop) fun v hv ↦ by linarith [hv.2, hu1]
    · intro v hv
      exact (hderiv v (interior_subset hv)).differentiableAt.differentiableWithinAt
    · intro v hv
      have hv_mem := interior_subset hv
      have hv1 : 0 < 1 - v := by linarith [hv_mem.2, hu1]
      rw [(hderiv v hv_mem).deriv]
      positivity
  have hle : 0 ≤ f u := by
    simpa [f] using hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  dsimp only [f] at hle
  linarith

/-- The `T ≥ 3` normalized segment-MSE lower-bound integrand from Theorem 1
(Eq. (9)):
`T * (1 - (1 / √e) * (1 - 1 / T)^{T / 2} / (1 - 2 / T)^{(T - 1) / 2})`. -/
@[expose] noncomputable def robbinsTailTerm (T : ℕ) : ℝ :=
  (T : ℝ) * (1 - (1 / √(Real.exp 1)) *
    (1 - 1 / (T : ℝ)) ^ ((T : ℝ) / 2) / (1 - 2 / (T : ℝ)) ^ (((T : ℝ) - 1) / 2))

/-- Definitional unfolding of `robbinsTailTerm`. -/
theorem robbinsTailTerm_def (T : ℕ) :
    robbinsTailTerm T = (T : ℝ) * (1 - (1 / √(Real.exp 1)) *
      (1 - 1 / (T : ℝ)) ^ ((T : ℝ) / 2) / (1 - 2 / (T : ℝ)) ^ (((T : ℝ) - 1) / 2)) :=
  rfl

private theorem robbins_factor_le_one {m : ℕ} (hm : 3 ≤ m) :
    (1 / √(Real.exp 1)) * (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) /
      (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1m : 0 < 1 - 1 / (m : ℝ) := by
    rw [sub_pos, div_lt_one hm_pos]
    exact_mod_cast (by omega : 1 < m)
  have h2m : 0 < 1 - 2 / (m : ℝ) := by
    rw [sub_pos, div_lt_one hm_pos]
    exact_mod_cast (by omega : 2 < m)
  rcases le_or_gt 6 m with hm6 | hm6
  · have hm6r : (6 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm6
    let g : ℝ := -1 / 2 + ((m : ℝ) / 2) * Real.log (1 - 1 / (m : ℝ)) -
      (((m : ℝ) - 1) / 2) * Real.log (1 - 2 / (m : ℝ))
    have hexp_eq : (1 / √(Real.exp 1)) * (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) /
        (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) = Real.exp g := by
      dsimp only [g]
      rw [Real.exp_sub, Real.exp_add, mul_comm ((m : ℝ) / 2) _,
        mul_comm (((m : ℝ) - 1) / 2) _, Real.exp_mul, Real.exp_mul,
        Real.exp_log h1m, Real.exp_log h2m,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg,
        ← Real.exp_one_rpow (1 / 2), ← Real.sqrt_eq_rpow]
      simp_rw [← one_div]
    rw [hexp_eq, Real.exp_le_one_iff]
    have hlog1 := log_one_sub_le_sub_half_sq (u := 1 / (m : ℝ)) (by positivity)
      (by rw [div_lt_one hm_pos]; linarith)
    have hlog2 : -Real.log (1 - 2 / (m : ℝ)) ≤
        2 / ((m : ℝ) - 2) - 2 / ((m : ℝ) * ((m : ℝ) - 2)) := by
      let y : ℝ := 2 / ((m : ℝ) - 2)
      have hy0 : 0 ≤ y := div_nonneg (by norm_num) (by linarith)
      have hy_eq : 1 + y = (1 - 2 / (m : ℝ))⁻¹ := by
        dsimp only [y]
        have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
        have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
        field_simp
        ring
      have hquad_eq : y - y ^ 2 / (2 * (1 + y)) =
          2 / ((m : ℝ) - 2) - 2 / ((m : ℝ) * ((m : ℝ) - 2)) := by
        rw [hy_eq]
        dsimp only [y]
        have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
        have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
        field_simp
      have hle := log_sub_quad_le hy0
      rw [hy_eq, Real.log_inv] at hle
      rw [hy_eq] at hquad_eq
      have hsub : y - -Real.log (1 - 2 / (m : ℝ)) = y + Real.log (1 - 2 / (m : ℝ)) :=
        sub_neg_eq_add _ _
      linarith only [hle, hquad_eq, hsub]
    have hm2_pos : 0 < (m : ℝ) - 2 := by linarith
    have h1 : ((m : ℝ) / 2) * Real.log (1 - 1 / (m : ℝ)) ≤
        ((m : ℝ) / 2) * (-1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2) := by
      refine mul_le_mul_of_nonneg_left (hlog1.trans_eq ?_) (by positivity)
      ring
    have h2 : (((m : ℝ) - 1) / 2) * (-Real.log (1 - 2 / (m : ℝ))) ≤
        (((m : ℝ) - 1) / 2) * (2 / ((m : ℝ) - 2) - 2 / ((m : ℝ) * ((m : ℝ) - 2))) :=
      mul_le_mul_of_nonneg_left hlog2 (by linarith)
    have halg1 : ((m : ℝ) / 2) * (-1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2) =
        -1 / 2 - 1 / (4 * (m : ℝ)) := by
      have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp
      ring
    have halg2 : (((m : ℝ) - 1) / 2) * (2 / ((m : ℝ) - 2) - 2 / ((m : ℝ) * ((m : ℝ) - 2))) =
        1 + 1 / ((m : ℝ) * ((m : ℝ) - 2)) := by
      have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hm2 : (m : ℝ) - 2 ≠ 0 := hm2_pos.ne'
      field_simp
      ring
    have hcomb : -1 / 2 + (-1 / 2 - 1 / (4 * (m : ℝ))) + (1 + 1 / ((m : ℝ) * ((m : ℝ) - 2))) =
        (6 - (m : ℝ)) / (4 * (m : ℝ) * ((m : ℝ) - 2)) := by
      have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hm2 : (m : ℝ) - 2 ≠ 0 := hm2_pos.ne'
      field_simp
      ring
    have hnonpos : (6 - (m : ℝ)) / (4 * (m : ℝ) * ((m : ℝ) - 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    dsimp only [g]
    linarith
  · have hnonneg : 0 ≤ (1 / √(Real.exp 1)) * (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) /
        (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) := by positivity
    rw [← abs_of_nonneg hnonneg, ← sq_le_one_iff_abs_le_one]
    have hsq : ((1 / √(Real.exp 1)) * (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) /
        (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2)) ^ 2 =
        ((1 - 1 / (m : ℝ)) ^ m / (1 - 2 / (m : ℝ)) ^ (m - 1)) / Real.exp 1 := by
      have hpow1 : ((1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2)) ^ 2 = (1 - 1 / (m : ℝ)) ^ m := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1m.le,
          ← Real.rpow_natCast (1 - 1 / (m : ℝ)) m]
        congr 1
        ring
      have hpow2 : ((1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2)) ^ 2 =
          (1 - 2 / (m : ℝ)) ^ (m - 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h2m.le,
          ← Real.rpow_natCast (1 - 2 / (m : ℝ)) (m - 1)]
        congr 1
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        ring
      rw [div_pow, mul_pow, one_div, inv_pow, Real.sq_sqrt (Real.exp_pos 1).le, hpow1, hpow2]
      ring
    rw [hsq, div_le_one (Real.exp_pos 1)]
    have hexp_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hm_cases : m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hm_cases with rfl | rfl | rfl <;> norm_num <;> linarith

private theorem robbinsTailTerm_nonneg {m : ℕ} (hm : 3 ≤ m) :
    0 ≤ robbinsTailTerm m := by
  dsimp only [robbinsTailTerm]
  exact mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr (robbins_factor_le_one hm))

private theorem summable_coe_add_one_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦ ((m : ℝ) + 1) * r ^ m := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    simp only [Finset.mem_singleton] at hm
    simp [hm]
  · let c : ℝ := (r + 1) / 2
    have hc1 : c < 1 := by dsimp only [c]; linarith
    refine summable_of_ratio_norm_eventually_le (r := c) hc1 ?_
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * r ≤ (1 - r) * (N : ℝ) := by
      rcases exists_nat_ge (2 * r / (1 - r)) with ⟨N, hN⟩
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      refine ⟨N, ?_⟩
      rw [div_le_iff₀ h1r] at hN
      linarith
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hpow : r ^ (n + 1) = r * r ^ n := by rw [pow_succ']
    rw [hpow]
    have hratio : ((n + 1 : ℕ) : ℝ) + 1 ≤ c * ((n : ℝ) + 1) * (1 / r) := by
      dsimp only [c]
      have h1r : (1 - r) * (n : ℝ) ≥ 2 * r := by nlinarith
      push_cast
      field_simp [hr_pos.ne']
      nlinarith
    calc (((n + 1 : ℕ) : ℝ) + 1) * (r * r ^ n)
        ≤ (c * ((n : ℝ) + 1) * (1 / r)) * (r * r ^ n) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = c * (((n : ℝ) + 1) * r ^ n) := by
          field_simp [hr_pos.ne']

/-- Summability of `speckleSegmentMSE m` weighted by positive-support `Geometric(q_0)`. -/
theorem summable_speckleSegmentMSE_geom {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ)) :
    Summable fun m : ℕ ↦
      if 1 ≤ m then speckleSegmentMSE m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0 := by
  rcases eq_or_lt_of_le (unitInterval.le_one q₀) with hq1 | hq1
  · refine summable_of_ne_finset_zero (s := {1}) fun m hm ↦ ?_
    simp only [Finset.mem_singleton] at hm
    split_ifs with h1
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      simp [hq1]
    · rfl
  · let r : ℝ := 1 - (q₀ : ℝ)
    have hr0 : 0 ≤ r := sub_nonneg.mpr q₀.2.2
    have hr1 : r < 1 := sub_lt_self 1 hq₀
    have hmaj : Summable fun m : ℕ ↦ 2 * (q₀ : ℝ) * (((m : ℝ) + 1) * r ^ m) :=
      (summable_coe_add_one_mul_geom hr0 hr1).mul_left (2 * (q₀ : ℝ))
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hmaj
    · simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte]
      exact mul_nonneg (speckleSegmentMSE_nonneg (m + 1)) (by positivity)
    · simp only [Nat.add_sub_cancel, le_add_iff_nonneg_left, zero_le, ↓reduceIte]
      have hle := speckleSegmentMSE_le_two_mul (m + 1)
      have hfac : 0 ≤ r ^ m * (q₀ : ℝ) := by positivity
      calc speckleSegmentMSE (m + 1) * (r ^ m * (q₀ : ℝ))
          ≤ (2 * ((m + 1 : ℕ) : ℝ)) * (r ^ m * (q₀ : ℝ)) := mul_le_mul_of_nonneg_right hle hfac
        _ = 2 * (q₀ : ℝ) * (((m : ℝ) + 1) * r ^ m) := by push_cast; ring

/-- Summability of `robbinsTailTerm m` (`m ≥ 3`) weighted by `Geometric(q_0)`. -/
theorem summable_robbinsTailTerm_geom {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ)) :
    Summable fun m : ℕ ↦
      if 3 ≤ m then robbinsTailTerm m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0 := by
  have h1q : 0 ≤ 1 - (q₀ : ℝ) := sub_nonneg.mpr q₀.2.2
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
      ((summable_speckleSegmentMSE_geom hq₀).mul_left (1 / 2 : ℝ))
  · split_ifs with h3
    · exact mul_nonneg (robbinsTailTerm_nonneg h3) (by positivity)
    · exact le_rfl
  · split_ifs with h3 h1 h1
    · have hle := speckleSegmentMSE_ge_robbins h3
      dsimp only [robbinsTailTerm]
      have hfac : 0 ≤ (1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ) := by positivity
      nlinarith
    · omega
    · have hle := speckleSegmentMSE_nonneg m
      have hfac : 0 ≤ (1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ) := by positivity
      nlinarith
    · simp

/-- Repaired Theorem 1 series lower bound (Eq. (22)):
`2 (q_0 (3 - √(2/π) - √π) + q_0^2 (√π - 2) + ∑_{T ≥ 3} robbinsTailTerm T · (1 - q_0)^{T-1} q_0)
  ≤ ∑_{m ≥ 1} speckleSegmentMSE m · (1 - q_0)^{m-1} q_0`. -/
theorem tsum_speckleSegmentMSE_geom_ge {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ)) :
    2 * ((q₀ : ℝ) * (3 - √(2 / π) - √π) + (q₀ : ℝ) ^ 2 * (√π - 2) +
        ∑' m : ℕ, if 3 ≤ m then robbinsTailTerm m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ))
          else 0) ≤
      ∑' m : ℕ, if 1 ≤ m then speckleSegmentMSE m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ))
        else 0 := by
  have h1q : 0 ≤ 1 - (q₀ : ℝ) := sub_nonneg.mpr q₀.2.2
  let g : ℕ → ℝ := fun m ↦
    if 1 ≤ m then speckleSegmentMSE m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0
  let h : ℕ → ℝ := fun m ↦
    if 3 ≤ m then speckleSegmentMSE m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0
  have hg : Summable g := summable_speckleSegmentMSE_geom hq₀
  have hh : Summable h :=
    Summable.of_nonneg_of_le (fun m ↦ by
      dsimp only [h]
      split_ifs
      · exact mul_nonneg (speckleSegmentMSE_nonneg m) (by positivity)
      · exact le_rfl)
      (fun m ↦ by
        dsimp only [g, h]
        split_ifs with h3 h1 h1
        · exact le_rfl
        · omega
        · exact mul_nonneg (speckleSegmentMSE_nonneg m) (by positivity)
        · exact le_rfl) hg
  have hsplit : ∑' m : ℕ, g m = g 1 + g 2 + ∑' m : ℕ, h m := by
    have hdiff : (fun m : ℕ ↦ g m - h m) =
        fun m : ℕ ↦ (if m = 1 then g 1 else 0) + (if m = 2 then g 2 else 0) := by
      ext m
      rcases lt_trichotomy m 1 with hm0 | rfl | hm1
      · obtain rfl : m = 0 := by omega
        simp [g, h]
      · simp [g, h]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm1) with rfl | hm2
        · simp [g, h]
        · simp [g, h, show 1 ≤ m by omega, show 3 ≤ m by omega, show m ≠ 1 by omega,
            show m ≠ 2 by omega]
    have hsum_diff : ∑' m : ℕ, (g m - h m) = g 1 + g 2 := by
      have h1 : Summable fun m : ℕ ↦ if m = 1 then g 1 else 0 :=
        summable_of_ne_finset_zero (s := {1}) fun m hm ↦ by
          simp only [Finset.mem_singleton] at hm
          simp [hm]
      have h2 : Summable fun m : ℕ ↦ if m = 2 then g 2 else 0 :=
        summable_of_ne_finset_zero (s := {2}) fun m hm ↦ by
          simp only [Finset.mem_singleton] at hm
          simp [hm]
      rw [hdiff, h1.tsum_add h2, tsum_ite_eq, tsum_ite_eq]
    rw [hg.tsum_sub hh] at hsum_diff
    linarith
  have hg12 : g 1 + g 2 = 2 * ((q₀ : ℝ) * (3 - √(2 / π) - √π) + (q₀ : ℝ) ^ 2 * (√π - 2)) := by
    dsimp only [g]
    simp only [le_refl, ↓reduceIte, Nat.reduceLeDiff, Nat.sub_self, pow_zero, one_mul,
      Nat.add_one_sub_one, pow_one, speckleSegmentMSE_one, speckleSegmentMSE_two]
    ring
  have hrobbins_le : 2 * ∑' m : ℕ,
      (if 3 ≤ m then robbinsTailTerm m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0) ≤
      ∑' m : ℕ, h m := by
    rw [← tsum_mul_left]
    refine ((summable_robbinsTailTerm_geom hq₀).mul_left 2).tsum_le_tsum (fun m ↦ ?_) hh
    dsimp only [h, robbinsTailTerm]
    split_ifs with hm3
    · have hle := speckleSegmentMSE_ge_robbins hm3
      have hfac : 0 ≤ (1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ) := by positivity
      calc 2 * ((m : ℝ) * (1 - (1 / √(Real.exp 1)) * (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) /
              (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2)) *
            ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)))
          = (2 * (m : ℝ) * (1 - (1 / √(Real.exp 1)) * (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) /
              (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2))) *
            ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) := by ring
        _ ≤ speckleSegmentMSE m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) :=
            mul_le_mul_of_nonneg_right hle hfac
    · rw [mul_zero]
  change _ ≤ ∑' m : ℕ, g m
  rw [hsplit, hg12]
  linarith

/-- Upper bound `E_{T ~ Geom(q_0)}[speckleSegmentMSE T] ≤ 2 / q_0`. -/
theorem tsum_speckleSegmentMSE_geom_le {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ)) :
    (∑' m : ℕ, if 1 ≤ m then speckleSegmentMSE m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ))
        else 0) ≤ 2 / (q₀ : ℝ) := by
  have h1q : 0 ≤ 1 - (q₀ : ℝ) := sub_nonneg.mpr q₀.2.2
  have hmean : (∑' m : ℕ,
      if 1 ≤ m then (m : ℝ) * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0) =
      1 / (q₀ : ℝ) := by
    rcases eq_or_lt_of_le (unitInterval.le_one q₀) with hq1 | hq1
    · have hsupp : (∑' m : ℕ,
          if 1 ≤ m then (m : ℝ) * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0) =
          (if 1 ≤ (1 : ℕ) then ((1 : ℕ) : ℝ) * ((1 - (q₀ : ℝ)) ^ (1 - 1) * (q₀ : ℝ)) else 0) := by
        refine tsum_eq_single 1 fun m hm ↦ ?_
        split_ifs with hm1
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
          simp [hq1]
        · rfl
      rw [hsupp]
      simp [hq1]
    · let r : ℝ := 1 - (q₀ : ℝ)
      have hr0 : 0 ≤ r := sub_nonneg.mpr q₀.2.2
      have hr1 : r < 1 := sub_lt_self 1 hq₀
      have hS_summ : Summable fun m : ℕ ↦ ((m : ℝ) + 1) * r ^ m :=
        summable_coe_add_one_mul_geom hr0 hr1
      have hG_summ : Summable fun m : ℕ ↦ r ^ m :=
        summable_geometric_of_lt_one hr0 hr1
      have hrS : (∑' m : ℕ, ((m : ℝ) + 1) * r ^ (m + 1)) =
          ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m - ∑' m : ℕ, r ^ m := by
        have hsub_summ : Summable fun m : ℕ ↦ (m : ℝ) * r ^ m :=
          (hS_summ.sub hG_summ).congr fun m ↦ by ring
        have hzero : ((0 : ℕ) : ℝ) * r ^ 0 = 0 := by simp
        rw [← hS_summ.tsum_sub hG_summ]
        have hdiff_eq : (∑' m : ℕ, (((m : ℝ) + 1) * r ^ m - r ^ m)) =
            ∑' m : ℕ, (m : ℝ) * r ^ m :=
          tsum_congr fun m ↦ by ring
        rw [hdiff_eq, hsub_summ.tsum_eq_zero_add]
        simp only [hzero, zero_add]
        refine tsum_congr fun m ↦ ?_
        push_cast
        rfl
      have hS_val : ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m = 1 / ((q₀ : ℝ) ^ 2) := by
        have hr_mul : r * ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m =
            ∑' m : ℕ, ((m : ℝ) + 1) * r ^ (m + 1) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun m ↦ ?_
          rw [pow_succ']
          ring
        rw [← hr_mul, tsum_geometric_of_lt_one hr0 hr1] at hrS
        have h1mr : 1 - r = (q₀ : ℝ) := by dsimp only [r]; ring
        have hqS : (q₀ : ℝ) * ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m = 1 / (q₀ : ℝ) := by
          calc (q₀ : ℝ) * ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m
              = (1 - r) * ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m := by rw [h1mr]
            _ = ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m - r * ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m := by ring
            _ = (1 - r)⁻¹ := by linarith
            _ = 1 / (q₀ : ℝ) := by rw [h1mr, one_div]
        field_simp [hq₀.ne'] at hqS ⊢
        linarith
      have hg_summ : Summable fun m : ℕ ↦
          if 1 ≤ m then (m : ℝ) * (r ^ (m - 1) * (q₀ : ℝ)) else 0 := by
        rw [← summable_nat_add_iff 1]
        exact (hS_summ.mul_right (q₀ : ℝ)).congr fun m ↦ by simp [r]; ring
      have hzero : (if 1 ≤ (0 : ℕ) then ((0 : ℕ) : ℝ) * (r ^ (0 - 1) * (q₀ : ℝ)) else 0) = 0 := by
        simp
      rw [hg_summ.tsum_eq_zero_add]
      simp only [hzero, zero_add, le_add_iff_nonneg_left, zero_le, ↓reduceIte,
        Nat.add_sub_cancel]
      have hfac : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (r ^ m * (q₀ : ℝ))) =
          fun m : ℕ ↦ (((m : ℝ) + 1) * r ^ m) * (q₀ : ℝ) := by
        ext m; push_cast; ring
      rw [hfac, tsum_mul_right, hS_val]
      field_simp [hq₀.ne']
  have hsumm : Summable fun m : ℕ ↦
      if 1 ≤ m then 2 * ((m : ℝ) * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ))) else 0 := by
    rcases eq_or_lt_of_le (unitInterval.le_one q₀) with hq1 | hq1
    · refine summable_of_ne_finset_zero (s := {1}) fun m hm ↦ ?_
      simp only [Finset.mem_singleton] at hm
      split_ifs with h1m
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        simp [hq1]
      · rfl
    · let r : ℝ := 1 - (q₀ : ℝ)
      have hr0 : 0 ≤ r := sub_nonneg.mpr q₀.2.2
      have hr1 : r < 1 := sub_lt_self 1 hq₀
      rw [← summable_nat_add_iff 1]
      exact ((summable_coe_add_one_mul_geom hr0 hr1).mul_left (2 * (q₀ : ℝ))).congr
        fun m ↦ by simp [r]; ring
  calc (∑' m : ℕ, if 1 ≤ m then speckleSegmentMSE m * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ))
          else 0)
      ≤ ∑' m : ℕ, if 1 ≤ m then 2 * ((m : ℝ) * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ))) else 0 := by
        refine (summable_speckleSegmentMSE_geom hq₀).tsum_le_tsum (fun m ↦ ?_) hsumm
        split_ifs with hm
        · have hle := speckleSegmentMSE_le_two_mul m
          have hfac : 0 ≤ (1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ) := by positivity
          nlinarith
        · exact le_rfl
    _ = 2 * ∑' m : ℕ, if 1 ≤ m then (m : ℝ) * ((1 - (q₀ : ℝ)) ^ (m - 1) * (q₀ : ℝ)) else 0 := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        split_ifs <;> ring
    _ = 2 / (q₀ : ℝ) := by rw [hmean]; ring

/-! ### List-based coin-flip run decomposition and Markov chain realization -/

/-- Run lengths `(T_0, ..., T_k)` determined by boolean jump indicators `b : Fin m → Bool`. -/
@[expose] def boolRuns : ∀ {m : ℕ}, (Fin m → Bool) → List ℕ
  | 0, _ => [1]
  | _ + 1, b =>
    match boolRuns (fun i ↦ b i.succ) with
    | [] => [1]
    | l :: ls => if b 0 then 1 :: l :: ls else (l + 1) :: ls

/-- Segment values `(α_{τ_0}, ..., α_{τ_k})` corresponding to `boolRuns b`. -/
@[expose] def valsOfRuns : ∀ {m : ℕ}, (Fin (m + 1) → ℝ) → (Fin m → Bool) → List ℝ
  | 0, α, _ => [α 0]
  | _ + 1, α, b =>
    let tail := valsOfRuns (fun i ↦ α i.succ) (fun i ↦ b i.succ)
    if b 0 then α 0 :: tail else α 0 :: tail.tail

/-- Piecewise-constant trajectory generated by initial value `α 0`, jump indicators
`b : Fin m → Bool`, and fresh jump draws `α : Fin (m + 1) → ℝ`. -/
@[expose] def chainOfBool : ∀ {m : ℕ}, (Fin (m + 1) → ℝ) → (Fin m → Bool) → Fin (m + 1) → ℝ
  | 0, α, _, _ => α 0
  | _ + 1, α, b, i =>
    Fin.cases (α 0)
      (fun r ↦ if b 0 then chainOfBool (fun t ↦ α t.succ) (fun t ↦ b t.succ) r
        else chainOfBool (fun t ↦ if t.1 = 0 then α 0 else α t.succ) (fun t ↦ b t.succ) r) i

/-- Base case of `boolRuns` on `Fin 0 → Bool`. -/
theorem boolRuns_zero (b : Fin 0 → Bool) : boolRuns b = [1] := rfl

/-- Base case of `valsOfRuns` on `Fin 0 → Bool`. -/
theorem valsOfRuns_zero (α : Fin 1 → ℝ) (b : Fin 0 → Bool) : valsOfRuns α b = [α 0] := rfl

/-- Base case of `chainOfBool` on `Fin 0 → Bool`. -/
theorem chainOfBool_zero (α : Fin 1 → ℝ) (b : Fin 0 → Bool) (i : Fin 1) :
    chainOfBool α b i = α 0 :=
  rfl

/-- Recursive step of `chainOfBool` on `Fin (m + 2) → ℝ` at `r.succ`. -/
theorem chainOfBool_succ {m : ℕ} (α : Fin (m + 2) → ℝ) (b : Fin (m + 1) → Bool)
    (r : Fin (m + 1)) :
    chainOfBool α b r.succ =
      if b 0 then chainOfBool (fun t ↦ α t.succ) (fun t ↦ b t.succ) r
      else chainOfBool (fun t ↦ if t.1 = 0 then α 0 else α t.succ) (fun t ↦ b t.succ) r :=
  rfl

/-- Evaluation of `chainOfBool` at index `0`. -/
@[simp]
theorem chainOfBool_apply_zero {m : ℕ} (α : Fin (m + 1) → ℝ) (b : Fin m → Bool) :
    chainOfBool α b 0 = α 0 := by
  cases m <;> rfl

/-- Nonemptiness of the run-length list `boolRuns b`. -/
theorem boolRuns_ne_nil : ∀ {m : ℕ} (b : Fin m → Bool), boolRuns b ≠ []
  | 0, _ => by simp [boolRuns]
  | m + 1, b => by
    have ih := boolRuns_ne_nil (fun i ↦ b i.succ)
    dsimp only [boolRuns]
    rcases h : boolRuns (fun i ↦ b i.succ) with _ | ⟨l, ls⟩
    · exact False.elim (ih h)
    · split_ifs <;> simp

/-- Every run length in `boolRuns b` is at least `1`. -/
theorem boolRuns_pos : ∀ {m : ℕ} (b : Fin m → Bool) (len : ℕ), len ∈ boolRuns b → 1 ≤ len
  | 0, b, len, h => by
    simp [boolRuns] at h
    omega
  | m + 1, b, len, h => by
    have ih := boolRuns_pos (fun i ↦ b i.succ)
    dsimp only [boolRuns] at h
    rcases htail : boolRuns (fun i ↦ b i.succ) with _ | ⟨l, ls⟩
    · rw [htail] at h
      simp at h
      omega
    · rw [htail] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact le_rfl
        · exact ih len (htail ▸ hmem)
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact Nat.le_add_left 1 _
        · exact ih len (htail ▸ List.mem_cons_of_mem l hmem)

/-- Total length of `boolRuns b` equals `m + 1`. -/
theorem boolRuns_sum : ∀ {m : ℕ} (b : Fin m → Bool), (boolRuns b).sum = m + 1
  | 0, _ => by simp [boolRuns]
  | m + 1, b => by
    have ih := boolRuns_sum (fun i ↦ b i.succ)
    dsimp only [boolRuns]
    rcases htail : boolRuns (fun i ↦ b i.succ) with _ | ⟨l, ls⟩
    · exact False.elim (boolRuns_ne_nil _ htail)
    · rw [htail] at ih
      split_ifs <;> simp only [List.sum_cons] at ih ⊢ <;> omega

/-- Length equality between `valsOfRuns α b` and `boolRuns b`. -/
theorem valsOfRuns_length :
    ∀ {m : ℕ} (α : Fin (m + 1) → ℝ) (b : Fin m → Bool),
      (valsOfRuns α b).length = (boolRuns b).length
  | 0, _, _ => by simp [valsOfRuns, boolRuns]
  | m + 1, α, b => by
    have ih := valsOfRuns_length (fun i ↦ α i.succ) (fun i ↦ b i.succ)
    dsimp only [valsOfRuns, boolRuns]
    rcases htail : boolRuns (fun i ↦ b i.succ) with _ | ⟨l, ls⟩
    · exact False.elim (boolRuns_ne_nil _ htail)
    · rw [htail] at ih
      split_ifs <;> simp [ih]

/-- Equivalence between `Fin (boolRuns b).length` and `Fin (k + 1)` where
`k = (boolRuns b).length - 1`. -/
@[expose] def boolRunFinEquiv {m : ℕ} (b : Fin m → Bool) :
    Fin ((boolRuns b).length - 1 + 1) ≃ Fin (boolRuns b).length where
  toFun j := ⟨j.1, by
    have hpos : 0 < (boolRuns b).length := List.length_pos_iff.mpr (boolRuns_ne_nil b)
    omega⟩
  invFun j := ⟨j.1, by omega⟩
  left_inv j := by ext; rfl
  right_inv j := by ext; rfl

/-- Value preservation of `boolRunFinEquiv`. -/
@[simp]
theorem val_boolRunFinEquiv {m : ℕ} (b : Fin m → Bool)
    (j : Fin ((boolRuns b).length - 1 + 1)) :
    ((boolRunFinEquiv b j : Fin (boolRuns b).length) : ℕ) = j.1 :=
  rfl

/-- One-step recursion dichotomy for `boolRuns b` on `b : Fin (m + 1) → Bool`. -/
theorem boolRuns_succ_cases {m : ℕ} (b : Fin (m + 1) → Bool) :
    (b 0 = true ∧ boolRuns b = 1 :: boolRuns (fun i ↦ b i.succ)) ∨
      (b 0 = false ∧ ∃ l ls, boolRuns (fun i ↦ b i.succ) = l :: ls ∧
        boolRuns b = (l + 1) :: ls) := by
  cases htail : boolRuns (fun i ↦ b i.succ) with
  | nil => exact False.elim (boolRuns_ne_nil _ htail)
  | cons l ls =>
    cases hb : b 0
    · exact Or.inr ⟨rfl, l, ls, rfl, by simp [boolRuns, htail, hb]⟩
    · exact Or.inl ⟨rfl, by simp [boolRuns, htail, hb]⟩

private theorem valsOfRuns_mem_range :
    ∀ {m : ℕ} (α : Fin (m + 1) → ℝ) (b : Fin m → Bool) (v : ℝ),
      v ∈ valsOfRuns α b → ∃ i : Fin (m + 1), v = α i
  | 0, α, _, v, hv => by
    change v ∈ [α 0] at hv
    simp only [List.mem_singleton] at hv
    exact ⟨0, hv⟩
  | m + 1, α, b, v, hv => by
    dsimp only [valsOfRuns] at hv
    split_ifs at hv
    · simp only [List.mem_cons] at hv
      rcases hv with rfl | htail
      · exact ⟨0, rfl⟩
      · obtain ⟨i, hi⟩ := valsOfRuns_mem_range (fun t ↦ α t.succ) (fun t ↦ b t.succ) v htail
        exact ⟨i.succ, hi⟩
    · simp only [List.mem_cons] at hv
      rcases hv with rfl | htail
      · exact ⟨0, rfl⟩
      · have hmem : v ∈ valsOfRuns (fun t ↦ α t.succ) (fun t ↦ b t.succ) :=
          List.mem_of_mem_tail htail
        obtain ⟨i, hi⟩ := valsOfRuns_mem_range (fun t ↦ α t.succ) (fun t ↦ b t.succ) v hmem
        exact ⟨i.succ, hi⟩

private theorem segIndex_add_one_first_eq {k : ℕ} (lens₁ lens₂ : Fin (k + 1) → ℕ)
    (hl0 : lens₁ 0 = lens₂ 0 + 1) (hsucc : ∀ j : Fin k, lens₁ j.succ = lens₂ j.succ)
    (q : ℕ) : segIndex lens₁ (q + 1) = segIndex lens₂ q := by
  cases k with
  | zero =>
    ext
    simp
  | succ k' =>
    rw [segIndex_succ_step, segIndex_succ_step]
    by_cases hq : q < lens₂ 0
    · have hq1 : q + 1 < lens₁ 0 := by omega
      simp [hq, hq1]
    · have hq1 : ¬ q + 1 < lens₁ 0 := by omega
      have hsub : q + 1 - lens₁ 0 = q - lens₂ 0 := by omega
      have hfun : (fun j : Fin (k' + 1) ↦ lens₁ j.succ) = (fun j : Fin (k' + 1) ↦ lens₂ j.succ) :=
        funext hsucc
      simp [hq, hq1, hsub, hfun]

private theorem list_getElem_congr {l₁ l₂ : List ℝ} (h : l₁ = l₂) {i₁ i₂ : ℕ} (hi : i₁ = i₂)
    (p₁ : i₁ < l₁.length) (p₂ : i₂ < l₂.length) :
    l₁[i₁]'p₁ = l₂[i₂]'p₂ := by
  subst h
  subst hi
  rfl

private theorem chainOfBool_eq_piecewiseConstSeq :
    ∀ {m : ℕ} (α : Fin (m + 1) → ℝ) (b : Fin m → Bool),
      let k : ℕ := (boolRuns b).length - 1
      let e := boolRunFinEquiv b
      let lens : Fin (k + 1) → ℕ := fun j ↦ (boolRuns b)[(e j).1]'(e j).2
      let vals : Fin (k + 1) → ℝ := fun j ↦
        (valsOfRuns α b)[(e j).1]'(by rw [valsOfRuns_length]; exact (e j).2)
      chainOfBool α b = piecewiseConstSeq lens vals
  | 0, α, b => by
    ext i
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
    subst hi
    simp [chainOfBool, piecewiseConstSeq_def, valsOfRuns, boolRuns]
  | m + 1, α, b => by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨r, rfl⟩
    · have hlen_pos :
          ∀ j, 1 ≤ (boolRuns b)[(boolRunFinEquiv b j).1]'(boolRunFinEquiv b j).2 :=
        fun j ↦ boolRuns_pos b _ (List.getElem_mem _)
      let lens := fun j : Fin ((boolRuns b).length - 1 + 1) ↦
        (boolRuns b)[(boolRunFinEquiv b j).1]'(boolRunFinEquiv b j).2
      have h0 : segIndex lens 0 = 0 := segIndex_zero_of_pos lens (hlen_pos 0)
      rw [chainOfBool, Fin.cases_zero, piecewiseConstSeq_def, Fin.val_zero, h0]
      simp only [Fin.val_zero, val_boolRunFinEquiv, valsOfRuns]
      split_ifs <;> rfl
    · rw [chainOfBool, Fin.cases_succ, piecewiseConstSeq_def, Fin.val_succ]
      rcases boolRuns_succ_cases b with ⟨hb0, hruns⟩ | ⟨hb0, l, ls, htail, hruns⟩
      · simp only [hb0, ↓reduceIte]
        let α' : Fin (m + 1) → ℝ := fun t ↦ α t.succ
        let b' : Fin m → Bool := fun t ↦ b t.succ
        have ih := chainOfBool_eq_piecewiseConstSeq α' b'
        rw [ih, piecewiseConstSeq_def]
        let k' : ℕ := (boolRuns b').length - 1
        let e' := boolRunFinEquiv b'
        let lens' : Fin (k' + 1) → ℕ := fun j ↦ (boolRuns b')[(e' j).1]'(e' j).2
        let vals' : Fin (k' + 1) → ℝ := fun j ↦
          (valsOfRuns α' b')[(e' j).1]'(by rw [valsOfRuns_length]; exact (e' j).2)
        let k : ℕ := (boolRuns b).length - 1
        let e := boolRunFinEquiv b
        let lens : Fin (k + 1) → ℕ := fun j ↦ (boolRuns b)[(e j).1]'(e j).2
        let vals : Fin (k + 1) → ℝ := fun j ↦
          (valsOfRuns α b)[(e j).1]'(by rw [valsOfRuns_length]; exact (e j).2)
        change vals' (segIndex lens' r.1) = vals (segIndex lens (r.1 + 1))
        have hpos' : 0 < (boolRuns b').length := List.length_pos_iff.mpr (boolRuns_ne_nil b')
        have hlen_b : (boolRuns b).length = (boolRuns b').length + 1 := by
          simp [hruns, b']
        have hk_eq : k = k' + 1 := by
          dsimp only [k, k']
          omega
        have hk1_eq : k' + 1 + 1 = k + 1 := by omega
        let lens₁ : Fin (k' + 1 + 1) → ℕ := fun j ↦ lens (j.cast hk1_eq)
        have hlen0 : lens₁ 0 = 1 := by
          simp [lens₁, lens, e, hruns]
        have hsucc : ∀ j : Fin (k' + 1), lens₁ j.succ = lens' j := by
          intro j
          simp [lens₁, lens, lens', e, e', hruns, b']
        have hnot : ¬ r.1 + 1 < lens₁ 0 := by omega
        have hsub : r.1 + 1 - lens₁ 0 = r.1 := by omega
        have hseg1 : (segIndex lens (r.1 + 1)).1 = (segIndex lens₁ (r.1 + 1)).1 :=
          (segIndex_congr hk_eq.symm lens₁ lens (fun _ ↦ rfl) (r.1 + 1)).symm
        have hseg2 : segIndex lens₁ (r.1 + 1) = (segIndex lens' r.1).succ := by
          rw [segIndex_succ_step]
          simp only [hnot, ↓reduceIte, hsub]
          have hfun : (fun j : Fin (k' + 1) ↦ lens₁ j.succ) = lens' := funext hsucc
          rw [hfun]
        have hidx : (segIndex lens (r.1 + 1)).1 = (segIndex lens' r.1).1 + 1 := by
          rw [hseg1, hseg2, Fin.val_succ]
        simp only [vals, vals', e, e', val_boolRunFinEquiv, valsOfRuns, hb0, ↓reduceIte]
        simp_rw [hidx, List.getElem_cons_succ]
        rfl
      · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
        let α' : Fin (m + 1) → ℝ := fun t ↦ if t.1 = 0 then α 0 else α t.succ
        let b' : Fin m → Bool := fun t ↦ b t.succ
        have ih := chainOfBool_eq_piecewiseConstSeq α' b'
        rw [ih, piecewiseConstSeq_def]
        let k' : ℕ := (boolRuns b').length - 1
        let e' := boolRunFinEquiv b'
        let lens' : Fin (k' + 1) → ℕ := fun j ↦ (boolRuns b')[(e' j).1]'(e' j).2
        let vals' : Fin (k' + 1) → ℝ := fun j ↦
          (valsOfRuns α' b')[(e' j).1]'(by rw [valsOfRuns_length]; exact (e' j).2)
        let k : ℕ := (boolRuns b).length - 1
        let e := boolRunFinEquiv b
        let lens : Fin (k + 1) → ℕ := fun j ↦ (boolRuns b)[(e j).1]'(e j).2
        let vals : Fin (k + 1) → ℝ := fun j ↦
          (valsOfRuns α b)[(e j).1]'(by rw [valsOfRuns_length]; exact (e j).2)
        change vals' (segIndex lens' r.1) = vals (segIndex lens (r.1 + 1))
        have hlen_b : (boolRuns b).length = (boolRuns b').length := by
          simp [hruns, htail, b']
        have hk_eq : k = k' := by
          dsimp only [k, k']
          rw [hlen_b]
        have hk1_eq : k' + 1 = k + 1 := by omega
        let lens₁ : Fin (k' + 1) → ℕ := fun j ↦ lens (j.cast hk1_eq)
        have hlen0 : lens₁ 0 = lens' 0 + 1 := by
          simp [lens₁, lens, lens', e, e', hruns, htail, b']
        have hsucc : ∀ j : Fin k', lens₁ j.succ = lens' j.succ := by
          intro j
          simp [lens₁, lens, lens', e, e', hruns, htail, b']
        have hseg1 : (segIndex lens (r.1 + 1)).1 = (segIndex lens₁ (r.1 + 1)).1 :=
          (segIndex_congr hk_eq.symm lens₁ lens (fun _ ↦ rfl) (r.1 + 1)).symm
        have hseg2 : segIndex lens₁ (r.1 + 1) = segIndex lens' r.1 :=
          segIndex_add_one_first_eq lens₁ lens' hlen0 hsucc r.1
        have hidx : (segIndex lens (r.1 + 1)).1 = (segIndex lens' r.1).1 := by
          rw [hseg1, hseg2]
        have hvals_eq : valsOfRuns α' b' = α 0 :: (valsOfRuns (fun t ↦ α t.succ) b').tail := by
          rcases m with _ | m'
          · simp [valsOfRuns, α']
          · dsimp only [valsOfRuns]
            split_ifs with hb1 <;> simp [α']
        have hvr : valsOfRuns α b = α 0 :: (valsOfRuns (fun t ↦ α t.succ) b').tail := by
          simp [valsOfRuns, hb0, b']
        have hlist_eq : valsOfRuns α' b' = valsOfRuns α b := hvals_eq.trans hvr.symm
        dsimp only [vals, vals']
        exact list_getElem_congr hlist_eq
          (by rw [val_boolRunFinEquiv, val_boolRunFinEquiv, hidx]) _ _

private theorem isChain_ne_getElem :
    ∀ {l : List ℝ}, List.IsChain (· ≠ ·) l →
      ∀ idx : ℕ, (hidx : idx + 1 < l.length) →
        l[idx]'(Nat.lt_of_succ_lt hidx) ≠ l[idx + 1]'hidx
  | [], _, _, hidx => by simp at hidx
  | [_], _, _, hidx => by simp at hidx
  | _ :: _ :: _, h, 0, _ => (List.isChain_cons_cons.mp h).1
  | _ :: _ :: _, h, idx + 1, hidx =>
    isChain_ne_getElem (List.isChain_cons_cons.mp h).2 idx (Nat.succ_lt_succ_iff.mp hidx)

/-- When all fresh draws `α : Fin (m + 1) → ℝ` are pairwise distinct, `valsOfRuns α b` has
strictly distinct adjacent entries and `chainOfBool α b = piecewiseConstSeq lens vals`. -/
theorem exists_piecewiseConstSeq_chainOfBool {m : ℕ} (α : Fin (m + 1) → ℝ)
    (hα : Pairwise (fun i₁ i₂ : Fin (m + 1) ↦ α i₁ ≠ α i₂)) (b : Fin m → Bool) :
    let k : ℕ := (boolRuns b).length - 1
    let e := boolRunFinEquiv b
    let lens : Fin (k + 1) → ℕ := fun j ↦ (boolRuns b)[(e j).1]'(e j).2
    let vals : Fin (k + 1) → ℝ := fun j ↦
      (valsOfRuns α b)[(e j).1]'(by rw [valsOfRuns_length]; exact (e j).2)
    chainOfBool α b = piecewiseConstSeq lens vals ∧
      (∀ j, 1 ≤ lens j) ∧ (∑ j, lens j = m + 1) ∧
      (∀ j : Fin k, vals j.castSucc ≠ vals j.succ) := by
  have hadj : ∀ {m : ℕ} (α : Fin (m + 1) → ℝ)
      (hα : Pairwise (fun i₁ i₂ : Fin (m + 1) ↦ α i₁ ≠ α i₂)) (b : Fin m → Bool),
      List.IsChain (· ≠ ·) (valsOfRuns α b) := by
    intro m
    induction m with
    | zero =>
      intro α _ b
      change List.IsChain (· ≠ ·) [α 0]
      simp
    | succ m' ih =>
      intro α hα b
      let α1 : Fin (m' + 1) → ℝ := fun t ↦ α t.succ
      let b1 : Fin m' → Bool := fun t ↦ b t.succ
      have hα1 : Pairwise (fun i₁ i₂ : Fin (m' + 1) ↦ α1 i₁ ≠ α1 i₂) :=
        fun i₁ i₂ hi ↦ hα (by simpa using hi)
      have ih1 := ih α1 hα1 b1
      rcases hvl : valsOfRuns α1 b1 with _ | ⟨v0, vs⟩
      · have hlen := valsOfRuns_length α1 b1
        rw [hvl, List.length_nil] at hlen
        exact False.elim (boolRuns_ne_nil b1 (List.length_eq_zero_iff.mp hlen.symm))
      · rw [hvl] at ih1
        dsimp only [valsOfRuns]
        change List.IsChain (· ≠ ·) (if b 0 = true then α 0 :: valsOfRuns α1 b1
          else α 0 :: (valsOfRuns α1 b1).tail)
        rw [hvl]
        split_ifs with hb0
        · rw [List.isChain_cons_cons]
          refine ⟨?_, ih1⟩
          have hv0_mem : v0 ∈ valsOfRuns α1 b1 := hvl ▸ List.mem_cons_self
          obtain ⟨i, rfl⟩ := valsOfRuns_mem_range α1 b1 v0 hv0_mem
          exact hα (Fin.succ_ne_zero i).symm
        · cases vs with
          | nil =>
            change List.IsChain (· ≠ ·) [α 0]
            simp
          | cons v1 vs' =>
            simp only [List.tail_cons, List.isChain_cons_cons] at ih1 ⊢
            refine ⟨?_, ih1.2⟩
            have hv1_mem : v1 ∈ valsOfRuns α1 b1 :=
              hvl ▸ List.mem_cons_of_mem v0 List.mem_cons_self
            obtain ⟨i, rfl⟩ := valsOfRuns_mem_range α1 b1 v1 hv1_mem
            exact hα (Fin.succ_ne_zero i).symm
  intro k e lens vals
  refine ⟨chainOfBool_eq_piecewiseConstSeq α b,
    fun j ↦ boolRuns_pos b _ (List.getElem_mem _), ?_, ?_⟩
  · have hsum_list := boolRuns_sum b
    have hsum_fin : (∑ j : Fin (k + 1), lens j) =
        ∑ i : Fin (boolRuns b).length, (boolRuns b)[i.1]'i.2 :=
      Fintype.sum_equiv e _ _ fun j ↦ rfl
    rw [hsum_fin, Fin.sum_univ_getElem, hsum_list]
  · intro j
    have hchain := hadj α hα b
    have hj_lt : j.1 + 1 < (valsOfRuns α b).length := by
      rw [valsOfRuns_length]
      have hj' := j.2
      dsimp only [k] at hj'
      omega
    exact isChain_ne_getElem hchain j.1 hj_lt

private theorem randomizedChain_shift (b : ℕ → Bool) (a : ℕ → ℝ) :
    ∀ t : ℕ,
      TauCeti.Probability.randomizedChain (fun u : Bool × ℝ ↦ u.2)
        (fun x u ↦ if u.1 then u.2 else x) (fun k ↦ (b k, a k)) (t + 1) =
      TauCeti.Probability.randomizedChain (fun u : Bool × ℝ ↦ u.2)
        (fun x u ↦ if u.1 then u.2 else x)
        (fun k ↦ (b (k + 1), if k = 0 then (if b 1 then a 1 else a 0) else a (k + 1))) t
  | 0 => by
    simp [TauCeti.Probability.randomizedChain_succ, TauCeti.Probability.randomizedChain_zero]
  | t + 1 => by
    conv_lhs => rw [TauCeti.Probability.randomizedChain_succ]
    conv_rhs => rw [TauCeti.Probability.randomizedChain_succ]
    rw [randomizedChain_shift b a t]
    simp

/-- Identification of `TauCeti.Probability.randomizedChain` driven by `(b, a)` with
`chainOfBool`. -/
theorem randomizedChain_eq_chainOfBool :
    ∀ {m : ℕ} (b : ℕ → Bool) (a : ℕ → ℝ) (i : Fin (m + 1)),
      TauCeti.Probability.randomizedChain (fun u : Bool × ℝ ↦ u.2)
        (fun x u ↦ if u.1 then u.2 else x) (fun t ↦ (b t, a t)) i.1 =
      chainOfBool (fun t : Fin (m + 1) ↦ a t.1) (fun t : Fin m ↦ b (t.1 + 1)) i
  | 0, b, a, i => by
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
    subst hi
    simp [chainOfBool]
  | m + 1, b, a, i => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨r, rfl⟩
    · simp [chainOfBool]
    · simp only [chainOfBool, Fin.cases_succ, Fin.val_succ, Fin.val_zero, zero_add]
      rw [randomizedChain_shift b a r.1]
      split_ifs with hb
      · have ha_eq :
            (fun k ↦ (b (k + 1), if k = 0 then a 1 else a (k + 1))) =
            (fun k ↦ (b (k + 1), a (k + 1))) := by
          ext k <;> cases k <;> simp
        rw [ha_eq]
        exact randomizedChain_eq_chainOfBool (fun t ↦ b (t + 1)) (fun t ↦ a (t + 1)) r
      · exact randomizedChain_eq_chainOfBool (fun t ↦ b (t + 1))
          (fun t ↦ if t = 0 then a 0 else a (t + 1)) r

/-- Product probability weight of a finite coin-flip vector `b : Fin m → Bool`. -/
@[expose]
noncomputable def weightBool {m : ℕ} (q₀ : unitInterval) (b : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if b i then (q₀ : ℝ) else 1 - (q₀ : ℝ)

/-- Definitional unfolding of `weightBool`. -/
theorem weightBool_def {m : ℕ} (q₀ : unitInterval) (b : Fin m → Bool) :
    weightBool q₀ b = ∏ i : Fin m, if b i then (q₀ : ℝ) else 1 - (q₀ : ℝ) :=
  rfl

/-- Nonnegativity of `weightBool q₀ b`. -/
theorem weightBool_nonneg {m : ℕ} (q₀ : unitInterval) (b : Fin m → Bool) :
    0 ≤ weightBool q₀ b :=
  Finset.prod_nonneg fun i _ ↦ by
    split_ifs
    · exact q₀.2.1
    · exact sub_nonneg.mpr q₀.2.2

/-- Normalization of `weightBool q₀` over `Fin m → Bool`. -/
theorem sum_weightBool_eq_one :
    ∀ (m : ℕ) (q₀ : unitInterval), ∑ b : Fin m → Bool, weightBool q₀ b = 1
  | 0, q₀ => by simp [weightBool]
  | m + 1, q₀ => by
    have ih := sum_weightBool_eq_one m q₀
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun b ↦ (b 0, fun i ↦ b i.succ)
        invFun := fun p ↦ Fin.cases p.1 p.2
        left_inv := fun b ↦ by
          ext i
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp
        right_inv := fun ⟨b0, br⟩ ↦ by ext <;> simp }
    have hsum : (∑ b : Fin (m + 1) → Bool, weightBool q₀ b) =
        ∑ p : Bool × (Fin m → Bool),
          (if p.1 then (q₀ : ℝ) else 1 - (q₀ : ℝ)) * weightBool q₀ p.2 :=
      Fintype.sum_equiv e _ _ fun b ↦ Fin.prod_univ_succ _
    rw [hsum, Fintype.sum_prod_type]
    have hsum_b0 : (∑ b0 : Bool, ∑ br : Fin m → Bool,
          (if b0 then (q₀ : ℝ) else 1 - (q₀ : ℝ)) * weightBool q₀ br) =
        ∑ b0 : Bool, (if b0 then (q₀ : ℝ) else 1 - (q₀ : ℝ)) *
          ∑ br : Fin m → Bool, weightBool q₀ br :=
      Finset.sum_congr rfl fun b0 _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsum_b0]
    simp [ih]

end Papers.arxiv_2501_11860
