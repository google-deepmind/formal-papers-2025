module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12297.FDLift
public import Papers.arxiv_2509_12297.FejerKernelUniform

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries

/-!
# The Analytic Prime Indicator $\mathfrak{F}(z, q)$

Formalizes the geometric-weight Fejér--Dirichlet prime indicator $\mathfrak{F}(z, q)$ from
Section 4 and Appendices B and E of `arXiv:2509.12297v1`
(`fejer_kernel_lift.tex`), its real restriction on $\mathbb{R}$,
and the repaired global growth estimates.

## Main declarations

* `primeWeight`, `rawSum`, `fejerSum`, `primeIndicator`: geometric weights, Fejér sum
  $\mathfrak{S}(z, q)$, and prime indicator $\mathfrak{F}(z, q)$.
* `rawSumReal`, `primeIndicatorReal`, `ofReal_rawSumReal`, `ofReal_primeIndicatorReal`:
  real restrictions for $q > 1$ and complex bridges.
* `tsum_rawWeight_eq_one`, `tsum_rawWeightReal_eq_one`: weight normalization (`lem:normalization`).
* `differentiable_primeIndicator`, `orderLE_primeIndicator`, `isFiniteOrder_primeIndicator`,
  `isExponentialType1_primeIndicator`, `exists_primeIndicator_halfPlane_bound`,
  `exists_primeIndicator_radial_bound`: analyticity, order $\le 1$, exponential type, half-plane
  bound, and repaired radial bound (`thm:analyticity-growth`).
* `fejerSum_natCast`, `primeIndicator_natCast`, `primeIndicator_eq_zero_of_prime`,
  `primeIndicatorReal_pos_of_composite`, `primeIndicator_pos_of_composite`,
  `primeIndicator_eq_zero_iff_prime`: integer evaluation and prime-zero property
  (`thm:integer-prime-zero`).
* `deriv_rawSumReal_intCast`, `hasDerivAt_primeIndicatorReal_intCast`,
  `deriv_primeIndicatorReal_prime`: derivatives at integers and primes (`lem:derivative-at-prime`).
* `exists_left_companion_zero`, `exists_primeIndicator_left_companion_zero`:
  existence of a left companion zero in $(p - 1, p)$ (`thm:existence-left-companion`).

## Source correspondence (`arXiv:2509.12297v1`)

* Section 4 (`sec:prime-indicator-construction`, `thm:analyticity-growth`,
  `thm:integer-prime-zero`, `thm:existence-left-companion`), Appendix B (`app:analyticity`),
  and Appendix E (`lem:derivative-at-prime`, `lem:normalization`, `sec:companion-displacement`).

## Formalization Notes

* In `thm:analyticity-growth` (`fejer_kernel_lift.tex` L806, L815), the corrector
  $(q - 1) q \cdot q^{-z}$ grows as $q^{|x|}$ along $\mathrm{Re}\, z = x \to -\infty$, so the
  $2\pi$ strip bound holds on right half-planes $\mathrm{Re}\, z \ge x_0$ and the global radial
  exponential type is $\max(2\pi, |\log q|)$ (witnessed in `Errata.lean`).
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter Set
open scoped Topology

/-! ### Definitions, Normalization, and Real Restrictions -/

/-- Geometric prime-indicator weights $a(i) = (q - 1) q \cdot q^{-i}$ for $i \ge 2$ and
`0` for $i < 2$. -/
@[expose] noncomputable def primeWeight (q : ℂ) (i : ℕ) : ℂ :=
  if i < 2 then 0 else (q - 1) * q * q ^ (-(i : ℂ))

/-- Definitional unfolding of `primeWeight`. -/
theorem primeWeight_def (q : ℂ) (i : ℕ) :
    primeWeight q i = if i < 2 then 0 else (q - 1) * q * q ^ (-(i : ℂ)) := rfl

@[simp] theorem primeWeight_zero (q : ℂ) : primeWeight q 0 = 0 := by simp [primeWeight]

@[simp] theorem primeWeight_one (q : ℂ) : primeWeight q 1 = 0 := by simp [primeWeight]

/-- Value of `primeWeight q i` for `2 ≤ i`. -/
theorem primeWeight_of_two_le (q : ℂ) {i : ℕ} (hi : 2 ≤ i) :
    primeWeight q i = (q - 1) * q * q ^ (-(i : ℂ)) := by
  rw [primeWeight_def, ite_eq_right (by omega)]

/-- Unnormalized Fejér superposition $S_q(z) = \sum_{i \ge 2} q^{-i} \phi_i(z)$. -/
@[expose] noncomputable def rawSum (q z : ℂ) : ℂ :=
  ∑' i : ℕ, if i < 2 then 0 else q ^ (-(i : ℂ)) * fejerTerm z i

/-- Definitional unfolding of `rawSum`. -/
theorem rawSum_def (q z : ℂ) :
    rawSum q z = ∑' i : ℕ, if i < 2 then 0 else q ^ (-(i : ℂ)) * fejerTerm z i := rfl

/-- Normalized Fejér superposition $\mathfrak{S}(z, q) = (q - 1) q \, S_q(z)$. -/
@[expose] noncomputable def fejerSum (q z : ℂ) : ℂ := (q - 1) * q * rawSum q z

/-- Definitional unfolding of `fejerSum`. -/
theorem fejerSum_def (q z : ℂ) : fejerSum q z = (q - 1) * q * rawSum q z := rfl

/-- Analytic prime indicator $\mathfrak{F}(z, q) = \mathfrak{S}(z, q) - (q - 1) q \cdot q^{-z}$. -/
@[expose] noncomputable def primeIndicator (q z : ℂ) : ℂ :=
  fejerSum q z - (q - 1) * q * q ^ (-z)

/-- Definitional unfolding of `primeIndicator`. -/
theorem primeIndicator_def (q z : ℂ) :
    primeIndicator q z = fejerSum q z - (q - 1) * q * q ^ (-z) := rfl

/-- Real-axis unnormalized Fejér superposition $S_q(x) = \sum_{i \ge 2} q^{-i} \phi_i(x)$. -/
@[expose] noncomputable def rawSumReal (q x : ℝ) : ℝ :=
  ∑' i : ℕ, if i < 2 then 0 else q ^ (-(i : ℝ)) * phiReal x i

/-- Definitional unfolding of `rawSumReal`. -/
theorem rawSumReal_def (q x : ℝ) :
    rawSumReal q x = ∑' i : ℕ, if i < 2 then 0 else q ^ (-(i : ℝ)) * phiReal x i := rfl

/-- Real-axis prime indicator $\mathfrak{F}(x, q) = (q - 1) q (S_q(x) - q^{-x})$. -/
@[expose] noncomputable def primeIndicatorReal (q x : ℝ) : ℝ :=
  (q - 1) * q * (rawSumReal q x - q ^ (-x))

/-- Definitional unfolding of `primeIndicatorReal`. -/
theorem primeIndicatorReal_def (q x : ℝ) :
    primeIndicatorReal q x = (q - 1) * q * (rawSumReal q x - q ^ (-x)) := rfl

/-- `rawSum q z` expressed as an `fdLift` of the unnormalized weights `i ↦ 1_{i ≥ 2} q^{-i}`. -/
theorem rawSum_eq_fdLift (q z : ℂ) :
    rawSum q z = fdLift (fun i ↦ if i < 2 then 0 else q ^ (-(i : ℂ))) z := by
  rw [rawSum_def, fdLift_def]
  exact tsum_congr fun i ↦ by split_ifs <;> ring

/-- `fejerSum q z` equals `fdLift (primeWeight q) z`. -/
theorem fejerSum_eq_fdLift (q z : ℂ) : fejerSum q z = fdLift (primeWeight q) z := by
  rw [fejerSum_def, rawSum_def, fdLift_def, ← tsum_mul_left]
  exact tsum_congr fun i ↦ by rw [primeWeight_def]; split_ifs <;> ring

/-- Factored form $\mathfrak{F}(z, q) = (q - 1) q (S_q(z) - q^{-z})$. -/
theorem primeIndicator_eq_mul (q z : ℂ) :
    primeIndicator q z = (q - 1) * q * (rawSum q z - q ^ (-z)) := by
  rw [primeIndicator_def, fejerSum_def]; ring

private lemma ne_zero_of_one_lt_norm {q : ℂ} (hq : 1 < ‖q‖) : q ≠ 0 ∧ q - 1 ≠ 0 :=
  ⟨norm_pos_iff.mp (by linarith), fun h ↦ by
    have : ‖q‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
    linarith⟩

private lemma one_lt_norm_ofReal {q : ℝ} (hq : 1 < q) : 1 < ‖(q : ℂ)‖ := by
  simpa [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ q)] using hq

private lemma cpow_neg_natCast (q : ℂ) (i : ℕ) : q ^ (-(i : ℂ)) = (q⁻¹) ^ i := by
  rw [Complex.cpow_neg, Complex.cpow_natCast, inv_pow]

private lemma norm_cpow_neg_natCast (q : ℂ) (i : ℕ) : ‖q ^ (-(i : ℂ))‖ = (‖q‖⁻¹) ^ i := by
  rw [cpow_neg_natCast, norm_pow, norm_inv]

/-- Summability of the unnormalized weight norms for `1 < ‖q‖`. -/
theorem summable_rawWeight_norm {q : ℂ} (hq : 1 < ‖q‖) :
    Summable (fun i : ℕ ↦ ‖if i < 2 then (0 : ℂ) else q ^ (-(i : ℂ))‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (summable_geometric_of_lt_one (inv_nonneg.mpr (norm_nonneg _)) (inv_lt_one_of_one_lt₀ hq))
  split_ifs <;> [rw [norm_zero]; rw [norm_cpow_neg_natCast]]
  positivity

/-- Summability of `i ↦ ‖1_{i + 1 ≥ 2} q^{-(i + 1)}‖` for `1 < ‖q‖`. -/
theorem summable_rawWeight_norm_succ {q : ℂ} (hq : 1 < ‖q‖) :
    Summable (fun i : ℕ ↦ ‖if i + 1 < 2 then (0 : ℂ) else q ^ (-((i + 1 : ℕ) : ℂ))‖) :=
  (summable_nat_add_iff 1
    (f := fun i : ℕ ↦ ‖if i < 2 then (0 : ℂ) else q ^ (-(i : ℂ))‖)).mpr
    (summable_rawWeight_norm hq)

/-- Summability of `i ↦ ‖primeWeight q (i + 1)‖` for `1 < ‖q‖`. -/
theorem summable_norm_primeWeight_succ {q : ℂ} (hq : 1 < ‖q‖) :
    Summable (fun i : ℕ ↦ ‖primeWeight q (i + 1)‖) := by
  have h : (fun i : ℕ ↦ ‖primeWeight q (i + 1)‖) = fun i : ℕ ↦
      ‖(q - 1) * q‖ * ‖if i + 1 < 2 then (0 : ℂ) else q ^ (-((i + 1 : ℕ) : ℂ))‖ := by
    ext i; rw [primeWeight_def]; split_ifs <;> simp
  rw [h]; exact (summable_rawWeight_norm_succ hq).mul_left _

/-- Exact norm sum $\sum_{i \ge 1} |a(i)| = |q - 1| / (|q| - 1)$ for `primeWeight q`
when `1 < ‖q‖`. -/
theorem tsum_norm_primeWeight_succ {q : ℂ} (hq : 1 < ‖q‖) :
    (∑' i : ℕ, ‖primeWeight q (i + 1)‖) = ‖q - 1‖ / (‖q‖ - 1) := by
  have hq0 : 0 < ‖q‖ := by linarith
  have hq1 : ‖q‖ - 1 ≠ 0 := by linarith
  have hshift : (∑' i : ℕ, ‖primeWeight q (i + 1)‖) = ∑' i : ℕ, ‖primeWeight q i‖ := by
    have hs := (summable_norm_iff_succ (primeWeight q)).mp (summable_norm_primeWeight_succ hq)
    rw [← hs.sum_add_tsum_nat_add 1]; simp
  have hraw :
      (∑' i : ℕ, ‖if i < 2 then (0 : ℂ) else q ^ (-(i : ℂ))‖) = (‖q‖ * (‖q‖ - 1))⁻¹ := by
    rw [← (summable_rawWeight_norm hq).sum_add_tsum_nat_add 2]
    have hhead : ∑ i ∈ Finset.range 2, ‖if i < 2 then (0 : ℂ) else q ^ (-(i : ℂ))‖ = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [Finset.mem_range.mp hi]
    have htail : (fun i : ℕ ↦ ‖if i + 2 < 2 then (0 : ℂ) else q ^ (-((i + 2 : ℕ) : ℂ))‖) =
        fun i : ℕ ↦ (‖q‖⁻¹) ^ 2 * (‖q‖⁻¹) ^ i := by
      ext i; rw [ite_eq_right (by omega), norm_cpow_neg_natCast, pow_add, mul_comm]
    rw [hhead, zero_add, htail, tsum_mul_left,
      tsum_geometric_of_lt_one (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq)]
    field_simp [hq0.ne', hq1]
  have hmul : (fun i : ℕ ↦ ‖primeWeight q i‖) =
      fun i : ℕ ↦ ‖(q - 1) * q‖ * ‖if i < 2 then (0 : ℂ) else q ^ (-(i : ℂ))‖ := by
    ext i; rw [primeWeight_def]; split_ifs <;> simp
  rw [hshift, hmul, tsum_mul_left, hraw, norm_mul]
  field_simp [hq0.ne', hq1]

/-- Normalization identity (`lem:normalization`):
$(q - 1) q \sum_{i \ge 2} q^{-i} = 1$ for all $q \in \mathbb{C}$ with $|q| > 1$. -/
theorem tsum_rawWeight_eq_one {q : ℂ} (hq : 1 < ‖q‖) :
    (q - 1) * q * (∑' i : ℕ, if i < 2 then (0 : ℂ) else q ^ (-(i : ℂ))) = 1 := by
  obtain ⟨hq_ne, hq_sub⟩ := ne_zero_of_one_lt_norm hq
  have hinv_lt : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  rw [← (summable_rawWeight_norm hq).of_norm.sum_add_tsum_nat_add 2]
  have hhead : ∑ i ∈ Finset.range 2, (if i < 2 then (0 : ℂ) else q ^ (-(i : ℂ))) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [Finset.mem_range.mp hi]
  have htail : (fun i : ℕ ↦ if i + 2 < 2 then (0 : ℂ) else q ^ (-((i + 2 : ℕ) : ℂ))) =
      fun i : ℕ ↦ (q⁻¹) ^ 2 * (q⁻¹) ^ i := by
    ext i; rw [ite_eq_right (by omega), cpow_neg_natCast, pow_add, mul_comm]
  rw [hhead, zero_add, htail, tsum_mul_left, tsum_geometric_of_norm_lt_one hinv_lt]
  have h1q : 1 - q⁻¹ ≠ 0 := by
    rw [show 1 - q⁻¹ = (q - 1) / q by field_simp [hq_ne]]; exact div_ne_zero hq_sub hq_ne
  field_simp [hq_ne, hq_sub, h1q]

private lemma summable_rpow_neg_of_one_lt {q : ℝ} (hq : 1 < q) :
    Summable (fun i : ℕ ↦ q ^ (-(i : ℝ))) := by
  have hq0 : 0 < q := by linarith
  refine (summable_geometric_of_lt_one (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq)).congr
    fun i ↦ by rw [Real.rpow_neg hq0.le, Real.rpow_natCast, inv_pow]

/-- Real normalization identity: $(q - 1) q \sum_{i \ge 2} q^{-i} = 1$ for real $q > 1$. -/
theorem tsum_rawWeightReal_eq_one {q : ℝ} (hq : 1 < q) :
    (q - 1) * q * (∑' i : ℕ, if i < 2 then (0 : ℝ) else q ^ (-(i : ℝ))) = 1 := by
  have hq0 : 0 ≤ q := by linarith
  have hsum : Complex.ofReal (∑' i : ℕ, if i < 2 then (0 : ℝ) else q ^ (-(i : ℝ))) =
      ∑' i : ℕ, if i < 2 then (0 : ℂ) else (q : ℂ) ^ (-(i : ℂ)) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun i ↦ ?_
    split_ifs
    · simp
    · rw [Complex.ofReal_cpow hq0, Complex.ofReal_neg, Complex.ofReal_natCast]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    hsum, tsum_rawWeight_eq_one (one_lt_norm_ofReal hq)]

/-- Termwise summability of `rawSum q z` for `1 < ‖q‖`. -/
theorem summable_rawSum_term {q : ℂ} (hq : 1 < ‖q‖) (z : ℂ) :
    Summable (fun i : ℕ ↦ if i < 2 then 0 else q ^ (-(i : ℂ)) * fejerTerm z i) := by
  refine Summable.of_norm_bounded ((summable_rawWeight_norm hq).mul_right
      (Real.cosh (2 * π * |z.im|))) fun i ↦ ?_
  split_ifs
  · rw [norm_zero]; positivity
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_fejerTerm_le z i) (norm_nonneg _)

/-- Termwise summability of `rawSumReal q x` for `1 < q`. -/
theorem summable_rawSumReal_term {q : ℝ} (hq : 1 < q) (x : ℝ) :
    Summable (fun i : ℕ ↦ if i < 2 then 0 else q ^ (-(i : ℝ)) * phiReal x i) := by
  refine Summable.of_norm_bounded (summable_rpow_neg_of_one_lt hq) fun i ↦ ?_
  split_ifs
  · rw [norm_zero]; exact Real.rpow_nonneg (by linarith) _
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (by linarith) _) (abs_phiReal_le_one x i)

/-- Real-to-complex compatibility for `rawSumReal` when `1 < q`. -/
theorem ofReal_rawSumReal {q : ℝ} (hq : 1 < q) (x : ℝ) :
    (rawSumReal q x : ℂ) = rawSum (q : ℂ) (x : ℂ) := by
  have hq0 : 0 ≤ q := by linarith
  rw [rawSumReal_def, rawSum_def, Complex.ofReal_tsum]
  refine tsum_congr fun i ↦ ?_
  split_ifs
  · simp
  · rw [Complex.ofReal_mul, Complex.ofReal_cpow hq0, Complex.ofReal_neg, Complex.ofReal_natCast,
      ofReal_phiReal]

/-- Real-to-complex compatibility for `primeIndicatorReal` when `1 < q`. -/
theorem ofReal_primeIndicatorReal {q : ℝ} (hq : 1 < q) (x : ℝ) :
    (primeIndicatorReal q x : ℂ) = primeIndicator (q : ℂ) (x : ℂ) := by
  rw [primeIndicatorReal_def, primeIndicator_eq_mul]
  push_cast
  rw [ofReal_rawSumReal hq x, Complex.ofReal_cpow (by linarith), Complex.ofReal_neg]

/-! ### Analyticity, Order, and Growth Estimates (`thm:analyticity-growth`) -/

/-- Entireness of `rawSum q` for `1 < ‖q‖`. -/
theorem differentiable_rawSum {q : ℂ} (hq : 1 < ‖q‖) : Differentiable ℂ (rawSum q) := by
  rw [show rawSum q = fdLift (fun i ↦ if i < 2 then 0 else q ^ (-(i : ℂ))) from
    funext (rawSum_eq_fdLift q)]
  exact differentiable_fdLift (summable_rawWeight_norm_succ hq)

/-- Entireness of `fejerSum q` for `1 < ‖q‖`. -/
theorem differentiable_fejerSum {q : ℂ} (hq : 1 < ‖q‖) : Differentiable ℂ (fejerSum q) := by
  rw [show fejerSum q = fdLift (primeWeight q) from funext (fejerSum_eq_fdLift q)]
  exact differentiable_fdLift (summable_norm_primeWeight_succ hq)

/-- Entireness of `primeIndicator q` for `1 < ‖q‖` (`thm:analyticity-growth`). -/
theorem differentiable_primeIndicator {q : ℂ} (hq : 1 < ‖q‖) :
    Differentiable ℂ (primeIndicator q) := by
  obtain ⟨hq0, _⟩ := ne_zero_of_one_lt_norm hq
  rw [show primeIndicator q = fun z ↦ fejerSum q z - (q - 1) * q * q ^ (-z) from
    funext (primeIndicator_def q)]
  exact (differentiable_fejerSum hq).sub ((differentiable_id.neg.const_cpow (.inl hq0)).const_mul _)

/-- Continuity of `rawSumReal q` on `ℝ` for `1 < q`. -/
theorem continuous_rawSumReal {q : ℝ} (hq : 1 < q) : Continuous (rawSumReal q) := by
  rw [show rawSumReal q = fun x : ℝ ↦ (rawSum (q : ℂ) (x : ℂ)).re from
    funext fun x ↦ by rw [← ofReal_rawSumReal hq x, Complex.ofReal_re]]
  exact Complex.continuous_re.comp
    ((differentiable_rawSum (one_lt_norm_ofReal hq)).continuous.comp Complex.continuous_ofReal)

/-- Continuity of `primeIndicatorReal q` on `ℝ` for `1 < q`. -/
theorem continuous_primeIndicatorReal {q : ℝ} (hq : 1 < q) : Continuous (primeIndicatorReal q) := by
  rw [show primeIndicatorReal q = fun x : ℝ ↦ (primeIndicator (q : ℂ) (x : ℂ)).re from
    funext fun x ↦ by rw [← ofReal_primeIndicatorReal hq x, Complex.ofReal_re]]
  exact Complex.continuous_re.comp
    ((differentiable_primeIndicator (one_lt_norm_ofReal hq)).continuous.comp
      Complex.continuous_ofReal)

/-- `fejerSum q` has growth order at most `1` for `1 < ‖q‖`. -/
theorem orderLE_fejerSum {q : ℂ} (hq : 1 < ‖q‖) : TauCeti.OrderLE (fejerSum q) 1 := by
  rw [show fejerSum q = fdLift (primeWeight q) from funext (fejerSum_eq_fdLift q)]
  exact orderLE_fdLift (summable_norm_primeWeight_succ hq)

/-- `primeIndicator q` has growth order at most `1` for `1 < ‖q‖`
(`thm:analyticity-growth`). -/
theorem orderLE_primeIndicator {q : ℂ} (hq : 1 < ‖q‖) :
    TauCeti.OrderLE (primeIndicator q) 1 := by
  obtain ⟨hq0, _⟩ := ne_zero_of_one_lt_norm hq
  have hcorr : (fun z : ℂ ↦ (q - 1) * q * q ^ (-z)) =
      fun z : ℂ ↦ (q - 1) * q * Complex.exp (-Complex.log q * z) := by
    ext z; rw [Complex.cpow_def_of_ne_zero hq0]; ring_nf
  have hord : TauCeti.OrderLE (fun z : ℂ ↦ (q - 1) * q * q ^ (-z)) 1 :=
    hcorr ▸ (TauCeti.orderLE_cexp_mul (-Complex.log q)).const_mul ((q - 1) * q)
  rw [show primeIndicator q = fun z ↦ fejerSum q z - (q - 1) * q * q ^ (-z) from
    funext (primeIndicator_def q)]
  exact (orderLE_fejerSum hq).sub hord

/-- `primeIndicator q` has finite order for `1 < ‖q‖` (`thm:analyticity-growth`). -/
theorem isFiniteOrder_primeIndicator {q : ℂ} (hq : 1 < ‖q‖) :
    TauCeti.IsFiniteOrder (primeIndicator q) :=
  (orderLE_primeIndicator hq).isFiniteOrder

/-- `fejerSum q` is an entire function of exponential type for `1 < ‖q‖`. -/
theorem isExponentialType1_fejerSum {q : ℂ} (hq : 1 < ‖q‖) :
    Complex.IsExponentialType1 (fejerSum q) := by
  rw [show fejerSum q = fdLift (primeWeight q) from funext (fejerSum_eq_fdLift q)]
  exact isExponentialType1_fdLift (summable_norm_primeWeight_succ hq)

/-- Vertical strip cosh bound for `fejerSum q`:
$|\mathfrak{S}(x + \mathrm{i} y, q)| \le \frac{|q - 1|}{|q| - 1} \cosh(2\pi |y|)$. -/
theorem norm_fejerSum_le_cosh_im {q : ℂ} (hq : 1 < ‖q‖) (z : ℂ) :
    ‖fejerSum q z‖ ≤ (‖q - 1‖ / (‖q‖ - 1)) * Real.cosh (2 * π * |z.im|) := by
  rw [fejerSum_eq_fdLift, ← tsum_norm_primeWeight_succ hq]
  exact norm_fdLift_le (summable_norm_primeWeight_succ hq) z

/-- Vertical strip exponential bound for `fejerSum q`:
$|\mathfrak{S}(x + \mathrm{i} y, q)| \le \frac{|q - 1|}{|q| - 1} e^{2\pi |y|}$. -/
theorem norm_fejerSum_le_exp_im {q : ℂ} (hq : 1 < ‖q‖) (z : ℂ) :
    ‖fejerSum q z‖ ≤ (‖q - 1‖ / (‖q‖ - 1)) * Real.exp (2 * π * |z.im|) := by
  rw [fejerSum_eq_fdLift, ← tsum_norm_primeWeight_succ hq]
  exact norm_fdLift_le_exp_im (summable_norm_primeWeight_succ hq) z

/-- Repaired strip bound on every right half-plane $\Re z \ge x_0$ for `primeIndicator q`:
since $|\arg q| \le \pi < 2\pi$ and $|q|^{-x} \le |q|^{-x_0}$, there exists $C > 0$ such that
$|\mathfrak{F}(z, q)| \le C e^{2\pi |\Im z|}$ whenever $x_0 \le \Re z$. -/
theorem exists_primeIndicator_halfPlane_bound {q : ℂ} (hq : 1 < ‖q‖) (x₀ : ℝ) :
    ∃ C > 0, ∀ z : ℂ, x₀ ≤ z.re → ‖primeIndicator q z‖ ≤ C * Real.exp (2 * π * |z.im|) := by
  obtain ⟨hq0, hq1⟩ := ne_zero_of_one_lt_norm hq
  let C₁ : ℝ := ‖q - 1‖ / (‖q‖ - 1)
  let C₂ : ℝ := ‖(q - 1) * q‖ * ‖q‖ ^ (-x₀)
  refine ⟨C₁ + C₂, by positivity [div_pos (norm_pos_iff.mpr hq1) (by linarith : 0 < ‖q‖ - 1)],
    fun z hz ↦ ?_⟩
  rw [primeIndicator_def]
  have hsum := norm_fejerSum_le_exp_im hq z
  have hcorr : ‖(q - 1) * q * q ^ (-z)‖ ≤ C₂ * Real.exp (2 * π * |z.im|) := by
    rw [norm_mul, Complex.norm_cpow_of_ne_zero hq0 (-z), Complex.neg_re, Complex.neg_im,
      div_eq_mul_inv, ← Real.exp_neg, show -(Complex.arg q * -z.im) = Complex.arg q * z.im by ring]
    have hrpow : ‖q‖ ^ (-z.re) ≤ ‖q‖ ^ (-x₀) :=
      Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hz)
    have harg : Complex.arg q * z.im ≤ 2 * π * |z.im| := by
      have h1 := (le_abs_self (Complex.arg q * z.im)).trans_eq (abs_mul _ _)
      have h2 := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi q) (abs_nonneg z.im)
      linarith [mul_nonneg Real.pi_pos.le (abs_nonneg z.im)]
    calc ‖(q - 1) * q‖ * (‖q‖ ^ (-z.re) * Real.exp (Complex.arg q * z.im))
      _ ≤ ‖(q - 1) * q‖ * (‖q‖ ^ (-x₀) * Real.exp (2 * π * |z.im|)) := by gcongr
      _ = C₂ * Real.exp (2 * π * |z.im|) := by ring
  calc ‖fejerSum q z - (q - 1) * q * q ^ (-z)‖
    _ ≤ ‖fejerSum q z‖ + ‖(q - 1) * q * q ^ (-z)‖ := norm_sub_le _ _
    _ ≤ C₁ * Real.exp (2 * π * |z.im|) + C₂ * Real.exp (2 * π * |z.im|) := add_le_add hsum hcorr
    _ = (C₁ + C₂) * Real.exp (2 * π * |z.im|) := by ring

/-- Repaired radial exponential bound for `primeIndicator q`:
$|\mathfrak{F}(z, q)| \le C e^{\max(2\pi, \|\log q\|) \|z\|}$ for all $z \in \mathbb{C}$
(`thm:analyticity-growth`). -/
theorem exists_primeIndicator_radial_bound {q : ℂ} (hq : 1 < ‖q‖) :
    ∃ C > 0, ∀ z : ℂ,
      ‖primeIndicator q z‖ ≤ C * Real.exp (max (2 * π) ‖Complex.log q‖ * ‖z‖) := by
  obtain ⟨hq0, hq1⟩ := ne_zero_of_one_lt_norm hq
  let C₁ : ℝ := ‖q - 1‖ / (‖q‖ - 1)
  let C₂ : ℝ := ‖(q - 1) * q‖
  have hC₁ : 0 < C₁ := div_pos (norm_pos_iff.mpr hq1) (by linarith)
  refine ⟨C₁ + C₂, by positivity, fun z ↦ ?_⟩
  rw [primeIndicator_def]
  have hsum : ‖fejerSum q z‖ ≤ C₁ * Real.exp (max (2 * π) ‖Complex.log q‖ * ‖z‖) := by
    refine (norm_fejerSum_le_exp_im hq z).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁.le
    calc 2 * π * |z.im| ≤ 2 * π * ‖z‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (by positivity)
      _ ≤ max (2 * π) ‖Complex.log q‖ * ‖z‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)
  have hcorr : ‖(q - 1) * q * q ^ (-z)‖ ≤
      C₂ * Real.exp (max (2 * π) ‖Complex.log q‖ * ‖z‖) := by
    rw [norm_mul, Complex.cpow_def_of_ne_zero hq0, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    calc (Complex.log q * -z).re ≤ ‖Complex.log q * -z‖ := Complex.re_le_norm _
      _ = ‖Complex.log q‖ * ‖z‖ := by rw [norm_mul, norm_neg]
      _ ≤ max (2 * π) ‖Complex.log q‖ * ‖z‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z)
  calc ‖fejerSum q z - (q - 1) * q * q ^ (-z)‖
    _ ≤ ‖fejerSum q z‖ + ‖(q - 1) * q * q ^ (-z)‖ := norm_sub_le _ _
    _ ≤ (C₁ + C₂) * Real.exp (max (2 * π) ‖Complex.log q‖ * ‖z‖) := by
          linarith [add_le_add hsum hcorr]

/-- When $\|\log q\| \le 2\pi$, `primeIndicator q` satisfies the radial exponential-type-$2\pi$
bound $|\mathfrak{F}(z, q)| \le C e^{2\pi \|z\|}$ globally on $\mathbb{C}$. -/
theorem exists_primeIndicator_radial_bound_of_norm_log_le {q : ℂ} (hq : 1 < ‖q‖)
    (hlog : ‖Complex.log q‖ ≤ 2 * π) :
    ∃ C > 0, ∀ z : ℂ, ‖primeIndicator q z‖ ≤ C * Real.exp (2 * π * ‖z‖) := by
  obtain ⟨C, hC, hb⟩ := exists_primeIndicator_radial_bound hq
  exact ⟨C, hC, fun z ↦ by simpa [max_eq_left hlog] using hb z⟩

/-- `primeIndicator q` is an entire function of exponential type for `1 < ‖q‖`
(`thm:analyticity-growth`). -/
theorem isExponentialType1_primeIndicator {q : ℂ} (hq : 1 < ‖q‖) :
    Complex.IsExponentialType1 (primeIndicator q) := by
  rw [Complex.isExponentialType1_def]
  obtain ⟨C, hC, hb⟩ := exists_primeIndicator_radial_bound hq
  exact ⟨differentiable_primeIndicator hq, C, hC, max (2 * π) ‖Complex.log q‖,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), hb⟩

/-! ### Integer Evaluation and Prime-Zero Property (`thm:integer-prime-zero`) -/

/-- Exact divisor-sum evaluation of `fejerSum q` at positive integers $n \ge 1$:
$\mathfrak{S}(n, q) = (q - 1) q \sum_{d \mid n,\, d \ge 2} q^{-d}$. -/
theorem fejerSum_natCast (q : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    fejerSum q (n : ℂ) = (q - 1) * q * ∑ d ∈ n.divisors with 2 ≤ d, q ^ (-(d : ℂ)) := by
  rw [fejerSum_eq_fdLift, fdLift_natCast_of_pos (primeWeight q) hn, Finset.mul_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [primeWeight_def]
  split_ifs <;> first | omega | rfl

/-- Exact proper-divisor evaluation of `primeIndicator q` at integers $n \ge 2$:
$\mathfrak{F}(n, q) = (q - 1) q \sum_{d \mid n,\, 2 \le d < n} q^{-d}$. -/
theorem primeIndicator_natCast (q : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    primeIndicator q (n : ℂ) =
      (q - 1) * q * ∑ d ∈ n.divisors with 2 ≤ d ∧ d < n, q ^ (-(d : ℂ)) := by
  rw [primeIndicator_def, fejerSum_natCast q (by omega)]
  have hn_mem : n ∈ n.divisors.filter (fun d ↦ 2 ≤ d) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩, hn⟩
  have hsplit := (Finset.add_sum_erase (n.divisors.filter (fun d ↦ 2 ≤ d))
    (fun d ↦ q ^ (-(d : ℂ))) hn_mem).symm
  have herase : (n.divisors.filter (fun d ↦ 2 ≤ d)).erase n =
      n.divisors.filter (fun d ↦ 2 ≤ d ∧ d < n) := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨hne, ⟨hd, hn0⟩, hd2⟩ ↦
        ⟨⟨hd, hn0⟩, hd2, lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hne⟩,
      fun ⟨⟨hd, hn0⟩, hd2, hlt⟩ ↦ ⟨hlt.ne, ⟨hd, hn0⟩, hd2⟩⟩
  rw [hsplit, herase]
  ring

/-- Exact proper-divisor evaluation of `primeIndicatorReal q` at integers $n \ge 2$ for $q > 1$. -/
theorem primeIndicatorReal_natCast {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 2 ≤ n) :
    primeIndicatorReal q (n : ℝ) =
      (q - 1) * q * ∑ d ∈ n.divisors with 2 ≤ d ∧ d < n, q ^ (-(d : ℝ)) := by
  have hq0 : 0 ≤ q := by linarith
  apply Complex.ofReal_injective
  rw [ofReal_primeIndicatorReal hq n]
  have hC := primeIndicator_natCast (q : ℂ) hn
  simp only [Complex.ofReal_natCast] at hC ⊢
  rw [hC, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [Complex.ofReal_cpow hq0, Complex.ofReal_neg, Complex.ofReal_natCast]

/-- Prime-vanishing property (`thm:integer-prime-zero`, forward direction):
$\mathfrak{F}(p, q) = 0$ for every prime $p$ and every $q \in \mathbb{C}$. -/
theorem primeIndicator_eq_zero_of_prime (q : ℂ) {p : ℕ} (hp : p.Prime) :
    primeIndicator q (p : ℂ) = 0 := by
  rw [primeIndicator_natCast q hp.two_le]
  have hempty : (p.divisors.filter fun d ↦ 2 ≤ d ∧ d < p) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd
    rw [hp.divisors, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> omega
  simp [hempty]

/-- Real prime-vanishing property: $\mathfrak{F}(p, q) = 0$ for prime $p$ and real $q > 1$. -/
theorem primeIndicatorReal_eq_zero_of_prime {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) :
    primeIndicatorReal q (p : ℝ) = 0 := by
  apply Complex.ofReal_injective
  rw [ofReal_primeIndicatorReal hq p, Complex.ofReal_zero]
  simpa [Complex.ofReal_natCast] using primeIndicator_eq_zero_of_prime (q : ℂ) hp

/-- Strict positivity at composites (`thm:integer-prime-zero`, composite case) on $\mathbb{R}$:
$\mathfrak{F}(n, q) > 0$ for $q > 1$ and composite $n \ge 2$. -/
theorem primeIndicatorReal_pos_of_composite {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 2 ≤ n)
    (hnp : ¬ n.Prime) : 0 < primeIndicatorReal q (n : ℝ) := by
  rw [primeIndicatorReal_natCast hq hn]
  have hq0 : 0 < q := by linarith
  let d := n.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_mem : d ∈ n.divisors.filter (fun k ↦ 2 ≤ k ∧ k < n) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n, by omega⟩,
      hd_prime.two_le, lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.minFac_dvd n))
        fun h ↦ hnp (h ▸ hd_prime)⟩
  have hsum_pos : 0 < ∑ k ∈ n.divisors with 2 ≤ k ∧ k < n, q ^ (-(k : ℝ)) :=
    Finset.sum_pos' (fun k _ ↦ (Real.rpow_pos_of_pos hq0 _).le)
      ⟨d, hd_mem, Real.rpow_pos_of_pos hq0 _⟩
  exact mul_pos (mul_pos (sub_pos.mpr hq) hq0) hsum_pos

/-- Strict positivity at composites (`thm:integer-prime-zero`, composite case) for
`primeIndicator (q : ℂ) (n : ℂ)`. -/
theorem primeIndicator_pos_of_composite {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 2 ≤ n)
    (hnp : ¬ n.Prime) :
    0 < (primeIndicator (q : ℂ) (n : ℂ)).re ∧ (primeIndicator (q : ℂ) (n : ℂ)).im = 0 := by
  have hbridge : primeIndicator (q : ℂ) (n : ℂ) = (primeIndicatorReal q (n : ℝ) : ℂ) := by
    simpa [Complex.ofReal_natCast] using (ofReal_primeIndicatorReal hq n).symm
  rw [hbridge, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨primeIndicatorReal_pos_of_composite hq hn hnp, rfl⟩

/-- Integer prime-zero characterization (`thm:integer-prime-zero`) for `primeIndicatorReal`:
for real $q > 1$ and integer $n \ge 2$, $\mathfrak{F}(n, q) = 0 \iff n$ is prime. -/
theorem primeIndicatorReal_eq_zero_iff_prime {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 2 ≤ n) :
    primeIndicatorReal q (n : ℝ) = 0 ↔ n.Prime :=
  ⟨fun h0 ↦ by_contra fun hnp ↦ (primeIndicatorReal_pos_of_composite hq hn hnp).ne' h0,
    primeIndicatorReal_eq_zero_of_prime hq⟩

/-- Integer prime-zero characterization (`thm:integer-prime-zero`):
for real $q > 1$ and integer $n \ge 2$, $\mathfrak{F}(n, q) = 0 \iff n$ is prime. -/
theorem primeIndicator_eq_zero_iff_prime {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 2 ≤ n) :
    primeIndicator (q : ℂ) (n : ℂ) = 0 ↔ n.Prime := by
  have hbridge : primeIndicator (q : ℂ) (n : ℂ) = (primeIndicatorReal q (n : ℝ) : ℂ) := by
    simpa [Complex.ofReal_natCast] using (ofReal_primeIndicatorReal hq n).symm
  rw [hbridge, Complex.ofReal_eq_zero]
  exact primeIndicatorReal_eq_zero_iff_prime hq hn

/-! ### Derivatives at Integers and Primes (`lem:derivative-at-prime`) -/

/-- At every integer $m \in \mathbb{Z}$, the Fejér sum satisfies $S_q'(m) = 0$
(proved by termwise differentiation via uniform derivative bounds on $|x - m| \le 1/3$). -/
theorem hasDerivAt_rawSumReal_intCast {q : ℝ} (hq : 1 < q) (m : ℤ) :
    HasDerivAt (rawSumReal q) 0 (m : ℝ) := by
  obtain ⟨C, _, hC⟩ := abs_iteratedDeriv_phiReal_le_of_dist_le
    (ε := 1 / 3) (by norm_num) (by norm_num)
  let g : ℕ → ℝ → ℝ := fun i x ↦ if i < 2 then 0 else q ^ (-(i : ℝ)) * phiReal x i
  let g' : ℕ → ℝ → ℝ :=
    fun i x ↦ if i < 2 then 0 else q ^ (-(i : ℝ)) * deriv (fun t ↦ phiReal t i) x
  let u : ℕ → ℝ := fun i ↦ if i < 2 then 0 else C * q ^ (-(i : ℝ))
  have hu : Summable u := by
    refine Summable.of_nonneg_of_le (fun i ↦ by dsimp [u]; split_ifs <;> positivity)
      (fun i ↦ ?_) ((summable_rpow_neg_of_one_lt hq).mul_left C)
    dsimp [u]; split_ifs <;> [positivity; exact le_rfl]
  have hg : ∀ i y, y ∈ Set.Ioo ((m : ℝ) - 1 / 3) ((m : ℝ) + 1 / 3) →
      HasDerivAt (g i) (g' i y) y := fun i y _ ↦ by
    dsimp [g, g']
    split_ifs
    · exact hasDerivAt_const y 0
    · exact ((contDiff_phiReal i (n := 1)).differentiable (by decide) y).hasDerivAt.const_mul _
  have hg' : ∀ i y, y ∈ Set.Ioo ((m : ℝ) - 1 / 3) ((m : ℝ) + 1 / 3) → ‖g' i y‖ ≤ u i := by
    intro i y hy
    dsimp [g', u]
    split_ifs
    · simp
    · have hy_dist : |y - (m : ℝ)| ≤ 1 / 3 :=
        abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hbd : |deriv (fun t ↦ phiReal t i) y| ≤ C := by
        rw [← iteratedDeriv_one]; exact hC m (by omega) y hy_dist 1 (by decide)
      have hqpow : 0 ≤ q ^ (-(i : ℝ)) := by positivity
      rw [abs_mul, abs_of_nonneg hqpow, mul_comm C]
      exact mul_le_mul_of_nonneg_left hbd hqpow
  have hm_mem : (m : ℝ) ∈ Set.Ioo ((m : ℝ) - 1 / 3) ((m : ℝ) + 1 / 3) := by
    constructor <;> linarith
  have hsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hg hg' hm_mem (summable_rawSumReal_term hq (m : ℝ)) hm_mem
  have hzero : ∀ i : ℕ, g' i (m : ℝ) = 0 := fun i ↦ by
    dsimp [g']; split_ifs <;> simp [deriv_phiReal_intCast]
  simp_rw [hzero, tsum_zero] at hsum
  exact hsum

/-- First derivative of `rawSumReal q` vanishes at every integer $m \in \mathbb{Z}$. -/
theorem deriv_rawSumReal_intCast {q : ℝ} (hq : 1 < q) (m : ℤ) :
    deriv (rawSumReal q) (m : ℝ) = 0 :=
  (hasDerivAt_rawSumReal_intCast hq m).deriv

/-- Derivative of `primeIndicatorReal q` at every integer $m \in \mathbb{Z}$:
$\mathfrak{F}'(m, q) = (q - 1) q (\log q) q^{-m}$. -/
theorem hasDerivAt_primeIndicatorReal_intCast {q : ℝ} (hq : 1 < q) (m : ℤ) :
    HasDerivAt (primeIndicatorReal q) ((q - 1) * q * Real.log q * q ^ (-(m : ℝ))) (m : ℝ) := by
  have hS := hasDerivAt_rawSumReal_intCast hq m
  have hpow : HasDerivAt (fun x : ℝ ↦ q ^ (-x)) (Real.log q * (-1) * q ^ (-(m : ℝ))) (m : ℝ) :=
    (hasDerivAt_id' (m : ℝ)).neg.const_rpow (by linarith)
  rw [show primeIndicatorReal q = fun x : ℝ ↦ (q - 1) * q * (rawSumReal q x - q ^ (-x)) from
    funext (primeIndicatorReal_def q)]
  convert (hS.sub hpow).const_mul ((q - 1) * q) using 1
  ring

/-- Derivative formula $\mathfrak{F}'(m, q) = (q - 1) q (\log q) q^{-m}$ for $m \in \mathbb{Z}$
and $q > 1$. -/
theorem deriv_primeIndicatorReal_intCast {q : ℝ} (hq : 1 < q) (m : ℤ) :
    deriv (primeIndicatorReal q) (m : ℝ) = (q - 1) * q * Real.log q * q ^ (-(m : ℝ)) :=
  (hasDerivAt_primeIndicatorReal_intCast hq m).deriv

/-- Strict positivity $\mathfrak{F}'(m, q) > 0$ at every integer $m \in \mathbb{Z}$ for $q > 1$. -/
theorem deriv_primeIndicatorReal_intCast_pos {q : ℝ} (hq : 1 < q) (m : ℤ) :
    0 < deriv (primeIndicatorReal q) (m : ℝ) := by
  rw [deriv_primeIndicatorReal_intCast hq m]
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hsub : 0 < q - 1 := sub_pos.mpr hq
  positivity

/-- At any prime $p$, $\mathfrak{F}'(p, q) = (q - 1) q (\log q) q^{-p} > 0$, so $\mathfrak{F}$
is strictly negative on a left neighborhood of $p$ (`lem:derivative-at-prime`). -/
theorem deriv_primeIndicatorReal_prime {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) :
    deriv (primeIndicatorReal q) (p : ℝ) =
      (q - 1) * q * Real.log q * q ^ (-(p : ℝ)) ∧
      0 < deriv (primeIndicatorReal q) (p : ℝ) ∧
      ∃ ε > 0, ∀ x ∈ Set.Ioo ((p : ℝ) - ε) (p : ℝ), primeIndicatorReal q x < 0 := by
  have hd : HasDerivAt (primeIndicatorReal q)
      ((q - 1) * q * Real.log q * q ^ (-(p : ℝ))) (p : ℝ) := by
    simpa using hasDerivAt_primeIndicatorReal_intCast hq (p : ℤ)
  have hpos : 0 < deriv (primeIndicatorReal q) (p : ℝ) := by
    simpa using deriv_primeIndicatorReal_intCast_pos hq (p : ℤ)
  have hpos' : 0 < (q - 1) * q * Real.log q * q ^ (-(p : ℝ)) := hd.deriv ▸ hpos
  refine ⟨hd.deriv, hpos, ?_⟩
  have hev : ∀ᶠ x in 𝓝[≠] (p : ℝ), 0 < slope (primeIndicatorReal q) (p : ℝ) x :=
    hd.tendsto_slope (Ioi_mem_nhds hpos')
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  have hdist : dist x (p : ℝ) < ε := by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsl : 0 < slope (primeIndicatorReal q) (p : ℝ) x := hball hdist hx.2.ne
  rw [slope_def_field, primeIndicatorReal_eq_zero_of_prime hq hp, sub_zero, div_pos_iff] at hsl
  rcases hsl with ⟨_, hxp⟩ | ⟨hxneg, _⟩
  · linarith [hx.2]
  · exact hxneg

/-! ### Existence of Left Companion Zeros (`thm:existence-left-companion`) -/

/-- Existence of a left companion zero (`thm:existence-left-companion`):
for every $q > 1$ and every odd prime $p \ge 5$, there exists $x \in (p - 1, p)$ such that
$\mathfrak{F}(x, q) = 0$. -/
theorem exists_left_companion_zero {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ x ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ), primeIndicatorReal q x = 0 := by
  have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hnotp : ¬ (p - 1).Prime := fun hpr ↦ by
    have := hpr.eq_one_or_self_of_dvd 2 (by omega); omega
  have hleft_pos : 0 < primeIndicatorReal q ((p : ℝ) - 1) := by
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [← hcast]; exact primeIndicatorReal_pos_of_composite hq (by omega) hnotp
  obtain ⟨_, _, ε, hε, hneg⟩ := deriv_primeIndicatorReal_prime hq hp
  let b : ℝ := (p : ℝ) - min ε 1 / 2
  have hmin_pos : 0 < min ε 1 / 2 := half_pos (lt_min hε zero_lt_one)
  have hmin_le : min ε 1 / 2 ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hmin_lt_eps : min ε 1 / 2 < ε := by linarith [min_le_left ε 1]
  have hpb : (p : ℝ) - 1 < b := by dsimp [b]; linarith
  have hbp : b < (p : ℝ) := by dsimp [b]; linarith
  have hright_neg : primeIndicatorReal q b < 0 := hneg b ⟨by dsimp [b]; linarith, hbp⟩
  obtain ⟨x, hx_mem, hx0⟩ := intermediate_value_Ioo' hpb.le
    (continuous_primeIndicatorReal hq).continuousOn ⟨hright_neg, hleft_pos⟩
  exact ⟨x, ⟨hx_mem.1, hx_mem.2.trans hbp⟩, hx0⟩

/-- Complex-carrier statement of `thm:existence-left-companion`:
for every real $q > 1$ and every odd prime $p \ge 5$, there exists $x \in (p - 1, p)$ such that
$\mathfrak{F}(x, q) = 0$. -/
theorem exists_primeIndicator_left_companion_zero {q : ℝ} (hq : 1 < q) {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ x ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ), primeIndicator (q : ℂ) (x : ℂ) = 0 := by
  obtain ⟨x, hx, hx0⟩ := exists_left_companion_zero hq hp hp5
  exact ⟨x, hx, by rw [← ofReal_primeIndicatorReal hq x, hx0, Complex.ofReal_zero]⟩

end Papers.arxiv_2509_12297
