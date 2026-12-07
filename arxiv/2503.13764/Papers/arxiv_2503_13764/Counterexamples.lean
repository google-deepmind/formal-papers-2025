module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Partohaghighi, Roummel Marcia,
   YangQuan Chen, "Effective Dimension Aware Fractional-Order Stochastic Gradient Descent for
   Convex Optimization Problems", arXiv:2503.13764 (v2), https://arxiv.org/abs/2503.13764.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13764.Convergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Source Discrepancy Counterexamples and Intended-Domain Non-Vacuity Witnesses

Formal disproofs on genuine carriers supporting `README.md#formalization-notes`, together
with a concrete multi-layer intended-domain joint-satisfiability witness for the repaired
convergence theorems:

1. **Gamma Lower Bound (`not_one_le_gamma_two_sub_alpha`, `root.tex:338`)**:
   Demonstrates that $1 \le \Gamma(2 - \alpha)$ fails at $\alpha = 1/2 \in (0, 1]$ since
   $\Gamma(3/2) < 1$ (`Real.Gamma_three_div_two_lt_one`).
2. **Fractional Offset Power Exponents (`not_rpow_le_rpow_one_sub_alpha_max`,
   `not_rpow_min_le_rpow`, `root.tex:338`)**:
   Demonstrates that $(r + \delta)^{1 - \alpha} \le (\delta + R_\Delta)^{1 - \alpha_{\max}}$
   fails when $\delta + R_\Delta > 1$ and $0 < \alpha < \alpha_{\max} \le 1$ (e.g.
   $\delta = 1, R_\Delta = 1, r = 1, \alpha = 1/2, \alpha_{\max} = 1$), and that
   $\delta^{1 - \alpha_{\min}} \le (r + \delta)^{1 - \alpha}$ fails when $\delta > 1$ and
   $0 < \alpha_{\min} < \alpha \le 1$.
3. **Lemma 1 Power & Jensen Steps (`not_one_add_pow_le_one_add_pow`,
   `not_expected_one_add_pow_le_pow_expected`, `root.tex:426–429`)**:
   Disproves $(1 + x)^d \le 1 + x^d$ and $\mathbb{E}[(1 + X)^d] \le (1 + \mathbb{E}[X])^d$
   for $d \ge 2$.
4. **Lemma 2 Rescaled Constants (`not_descent_lemma_without_coeff_bounds`, `root.tex:460–507`)**:
   Demonstrates that the paper's rescaled descent inequality requires compatibility conditions
   such as `L_sm * c_Γ ^ 2 ≤ 2 * C_Δ ^ 2`.
5. **Suboptimality-vs-Gradient Sum Bound (`not_sum_suboptimality_le_weighted_grad_norm_sq`,
   `root.tex:577`)**:
   Disproves $\sum_{t=1}^T \mathbb{E}[f(\theta^t) - f(\theta^\star)] \le
   C_1 \sum_{t=1}^T \mathbb{E}[\sum_j \eta_t^j \|\nabla^j f(\theta^t)\|^2]$ on
   `LayerParamSpace (fun _ : Fin 1 ↦ 1)` for the $1$-smooth convex bounded-gradient pseudo-Huber
   objective $f(\theta) = \sqrt{\|\theta\|^2 + 1} - 1$.
6. **Unbounded Suboptimality and Direct Refutation of `root.tex:587`
   (`not_suboptimality_uniform_in_init_dist`, `not_theorem3_display_587`, `root.tex:510–593`)**:
   Shows that under convexity, $1$-smoothness, bounded gradients, and the step-size bracket alone
   (without PL/strong convexity or a bound on $\|\theta^1 - \theta^\star\|$),
   starting at $\|\theta^1\| = (2\mu_0 (C_\Delta / c_\Gamma) + 1)\sqrt{T}$ gives
   $\min_{1 \le s \le T} (f(\theta^s) - f(0)) \ge \sqrt{T + 1} - 1$ for every $T \ge 2$, and
   directly refutes the display inequality at `root.tex:587` for every valid parameter tuple
   $(C_1, C_2, \mu_0, c_\Gamma, C_\Gamma, c_\Delta, C_\Delta)$ for sufficiently large $T \ge 2$.
7. **Intended-Domain Joint Non-Vacuity Witness (`exists_nondegenerate_twoSedFosgd_pl_witness`)**:
   Constructs a genuine 2-layer, 4-dimensional (`Fin 2` layers of dimension `2`) 2SEDFOSGD
   trajectory over a non-Dirac probability space with nonzero stochastic gradient noise (`σ > 0`),
   distinct layerwise adaptive fractional orders $\alpha^0 = 9/10 \neq 17/20 = \alpha^1$, and
   strictly positive expected suboptimality, verifying convexity, smoothness, PL, unbiasedness,
   variance and gradient bounds, `IsTwoSedFosgdTrajectory`, `expected_descent_lemma`, and the
   conclusion of `min_expected_suboptimality_pl`.

## Main declarations

- `Papers.arxiv_2503_13764.not_one_le_gamma_two_sub_alpha`
- `Papers.arxiv_2503_13764.not_rpow_le_rpow_one_sub_alpha_max`
- `Papers.arxiv_2503_13764.not_rpow_min_le_rpow`
- `Papers.arxiv_2503_13764.not_one_add_pow_le_one_add_pow`
- `Papers.arxiv_2503_13764.not_expected_one_add_pow_le_pow_expected`
- `Papers.arxiv_2503_13764.not_descent_lemma_without_coeff_bounds`
- `Papers.arxiv_2503_13764.pseudoHuberObj_convex`
- `Papers.arxiv_2503_13764.pseudoHuberObj_hasLipschitzGrad`
- `Papers.arxiv_2503_13764.not_sum_suboptimality_le_weighted_grad_norm_sq`
- `Papers.arxiv_2503_13764.not_suboptimality_uniform_in_init_dist`
- `Papers.arxiv_2503_13764.not_theorem3_display_587`
- `Papers.arxiv_2503_13764.exists_nondegenerate_twoSedFosgd_pl_witness`

## Source correspondence

- `root.tex`, Assumption 5 (`line 338`), Lemma 1 (`lines 426–429`),
  Lemma 2 (`lines 460–507`), and Theorem 3 (`lines 510–593`).
-/

public section

open Filter MeasureTheory BigOperators Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2503_13764

/-! ### Counterexamples to Assumption 5 bounds (`root.tex:338`) -/

/-- **Counterexample (`root.tex:338`)**: The claim `∀ α ∈ Set.Ioc 0 1, 1 ≤ Real.Gamma (2 - α)` is
false at `α = 1 / 2`, where `Real.Gamma (2 - 1 / 2) = Real.Gamma (3 / 2) < 1`. -/
theorem not_one_le_gamma_two_sub_alpha :
    ¬ ∀ α ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ Real.Gamma (2 - α) := by
  intro h
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := h (1 / 2) hmem
  have h2 : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
  rw [h2] at h1
  linarith [Real.Gamma_three_div_two_lt_one]

/-- **Counterexample (`root.tex:338`)**: Using exponent `1 - α_max` instead of `1 - α_min` in
`C_Δ = (δ + R_Δ) ^ (1 - α_max)` violates `(r + δ) ^ (1 - α) ≤ C_Δ` when `δ + R_Δ > 1` and
`0 < α < α_max ≤ 1` (witnessed by `r = 1, R_Δ = 1, δ = 1, α = 1 / 2, α_max = 1`). -/
theorem not_rpow_le_rpow_one_sub_alpha_max :
    ∃ r R_Δ δ α α_max : ℝ,
      0 < δ ∧ 0 < R_Δ ∧ 0 ≤ r ∧ r ≤ R_Δ ∧ 0 < α ∧ α ≤ α_max ∧ α_max ≤ 1 ∧
        (δ + R_Δ) ^ (1 - α_max) < (r + δ) ^ (1 - α) := by
  refine ⟨1, 1, 1, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

/-- **Counterexample (`root.tex:338`)**: Using `c_Δ = δ ^ (1 - α_min)` violates
`c_Δ ≤ (r + δ) ^ (1 - α)` when `δ > 1` and `0 < α_min < α ≤ 1`, even with `0 < R_Δ`
(witnessed by `r = 0, R_Δ = 1, δ = 2, α_min = 1 / 2, α = 1`). -/
theorem not_rpow_min_le_rpow :
    ∃ r R_Δ δ α_min α : ℝ,
      0 < δ ∧ 0 < R_Δ ∧ 0 ≤ r ∧ r ≤ R_Δ ∧ 0 < α_min ∧ α_min ≤ α ∧ α ≤ 1 ∧
        (r + δ) ^ (1 - α) < δ ^ (1 - α_min) := by
  refine ⟨0, 1, 2, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

/-! ### Counterexamples to Lemma 1 (`root.tex:426–429`) -/

private noncomputable def boolUniformMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_boolUniform : IsProbabilityMeasure boolUniformMeasure := by
  refine ⟨?_⟩
  simp only [boolUniformMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact ENNReal.add_halves 1

private lemma isFiniteMeasure_half_dirac (b : Bool) :
    IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  norm_num

private lemma half_dirac_integrable_vec {E : Type*} [NormedAddCommGroup E]
    (b : Bool) (φ : Bool → E) :
    Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := isFiniteMeasure_half_dirac b
  exact Integrable.of_finite

private lemma half_dirac_integrable (b : Bool) (φ : Bool → ℝ) :
    Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
  half_dirac_integrable_vec b φ

private lemma boolUniform_integrable (φ : Bool → ℝ) : Integrable φ boolUniformMeasure :=
  (half_dirac_integrable true φ).add_measure (half_dirac_integrable false φ)

private lemma boolUniform_integral_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Bool → E) :
    ∫ b, φ b ∂boolUniformMeasure = (1 / 2 : ℝ) • φ true + (1 / 2 : ℝ) • φ false := by
  rw [boolUniformMeasure, integral_add_measure (half_dirac_integrable_vec true φ)
    (half_dirac_integrable_vec false φ), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  have hhalf : ENNReal.toReal (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]

private lemma boolUniform_integral (φ : Bool → ℝ) :
    ∫ b, φ b ∂boolUniformMeasure = (φ true + φ false) / 2 := by
  rw [boolUniform_integral_vec]
  simp only [smul_eq_mul]
  ring

/-- **Counterexample (`root.tex:426`)**: The inequality `(1 + x) ^ d ≤ 1 + x ^ d` fails for `x > 0`
and `d ≥ 2` (witnessed at `x = 1, d = 2`). -/
theorem not_one_add_pow_le_one_add_pow :
    ¬ ∀ (x : ℝ) (d : ℕ), 0 ≤ x → 2 ≤ d → (1 + x) ^ d ≤ 1 + x ^ d := by
  intro h
  have h1 := h 1 2 (by norm_num) (by norm_num)
  norm_num at h1

/-- **Counterexample (`root.tex:428`)**: Because `u ↦ (1 + u) ^ d` is convex for `d ≥ 2`,
Jensen's inequality runs opposite to `root.tex:428`: on `boolUniformMeasure` with `X true = 0`,
`X false = 2`, and `d = 2`, `(1 + 𝔼[X]) ^ 2 = 4 < 5 = 𝔼[(1 + X) ^ 2]`. -/
theorem not_expected_one_add_pow_le_pow_expected :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ) (d : ℕ),
      2 ≤ d ∧ (∀ ω, 0 ≤ X ω) ∧ Integrable X P ∧ Integrable (fun ω ↦ (1 + X ω) ^ d) P ∧
        (1 + ∫ ω, X ω ∂P) ^ d < ∫ ω, (1 + X ω) ^ d ∂P := by
  let X : Bool → ℝ := fun b ↦ if b then 0 else 2
  refine ⟨Bool, inferInstance, boolUniformMeasure, isProbabilityMeasure_boolUniform,
    X, 2, le_rfl, fun b ↦ by cases b <;> norm_num [X], boolUniform_integrable X,
    boolUniform_integrable _, ?_⟩
  rw [boolUniform_integral, boolUniform_integral]
  norm_num [X]

/-- Smooth convex pseudo-Huber objective $f(\theta) = \sqrt{\|\theta\|^2 + 1} - 1$ on
`LayerParamSpace d`. -/
@[expose] noncomputable def pseudoHuberObj {L : ℕ} {d : Fin L → ℕ} (x : LayerParamSpace d) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + 1) - 1

/-- Definitional unfolding of `pseudoHuberObj`. -/
lemma pseudoHuberObj_def {L : ℕ} {d : Fin L → ℕ} (x : LayerParamSpace d) :
    pseudoHuberObj x = Real.sqrt (‖x‖ ^ 2 + 1) - 1 := rfl

/-- Explicit gradient $\nabla f(\theta) = (\|\theta\|^2 + 1)^{-1/2} \theta$ of `pseudoHuberObj`. -/
@[expose] noncomputable def pseudoHuberGrad {L : ℕ} {d : Fin L → ℕ} (x : LayerParamSpace d) :
    LayerParamSpace d :=
  (Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • x

/-- Definitional unfolding of `pseudoHuberGrad`. -/
lemma pseudoHuberGrad_def {L : ℕ} {d : Fin L → ℕ} (x : LayerParamSpace d) :
    pseudoHuberGrad x = (Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • x := rfl

lemma pseudoHuberObj_nonneg {L : ℕ} {d : Fin L → ℕ} (x : LayerParamSpace d) :
    0 ≤ pseudoHuberObj x := by
  rw [pseudoHuberObj]
  have h1 : (1 : ℝ) ≤ Real.sqrt (‖x‖ ^ 2 + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [sq_nonneg ‖x‖]
  linarith

@[simp]
lemma pseudoHuberObj_zero {L : ℕ} {d : Fin L → ℕ} :
    pseudoHuberObj (0 : LayerParamSpace d) = 0 := by
  simp [pseudoHuberObj]

lemma norm_pseudoHuberGrad_lt_one {L : ℕ} {d : Fin L → ℕ} (x : LayerParamSpace d) :
    ‖pseudoHuberGrad x‖ < 1 := by
  rw [pseudoHuberGrad, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hs_pos : 0 < Real.sqrt (‖x‖ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [inv_mul_lt_one₀ hs_pos, Real.lt_sqrt (norm_nonneg _)]
  linarith

/-- `pseudoHuberObj` is globally convex on `LayerParamSpace d`. -/
lemma pseudoHuberObj_convex {L : ℕ} {d : Fin L → ℕ} :
    ConvexOn ℝ Set.univ (pseudoHuberObj (L := L) (d := d)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [pseudoHuberObj, smul_eq_mul]
  have hcs : ‖x‖ * ‖y‖ + 1 ≤ Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
    _ = a * ‖x‖ + b * ‖y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hnorm_sq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hsq : ‖a • x + b • y‖ ^ 2 + 1 ≤
      (a * Real.sqrt (‖x‖ ^ 2 + 1) + b * Real.sqrt (‖y‖ ^ 2 + 1)) ^ 2 := by
    have hrx : Real.sqrt (‖x‖ ^ 2 + 1) ^ 2 = ‖x‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hsy : Real.sqrt (‖y‖ ^ 2 + 1) ^ 2 = ‖y‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have h1 : (a * Real.sqrt (‖x‖ ^ 2 + 1) + b * Real.sqrt (‖y‖ ^ 2 + 1)) ^ 2 =
        a ^ 2 * (‖x‖ ^ 2 + 1) + b ^ 2 * (‖y‖ ^ 2 + 1) +
          2 * a * b * (Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1)) := by
      calc (a * Real.sqrt (‖x‖ ^ 2 + 1) + b * Real.sqrt (‖y‖ ^ 2 + 1)) ^ 2
        = a ^ 2 * Real.sqrt (‖x‖ ^ 2 + 1) ^ 2 + b ^ 2 * Real.sqrt (‖y‖ ^ 2 + 1) ^ 2 +
            2 * a * b * (Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1)) := by ring
      _ = _ := by rw [hrx, hsy]
    have h2 : (a * ‖x‖ + b * ‖y‖) ^ 2 + 1 =
        a ^ 2 * (‖x‖ ^ 2 + 1) + b ^ 2 * (‖y‖ ^ 2 + 1) + 2 * a * b * (‖x‖ * ‖y‖ + 1) := by
      have hab_sq : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
      linarith
    have hcross : 2 * a * b * (‖x‖ * ‖y‖ + 1) ≤
        2 * a * b * (Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    linarith
  have hsqrt : Real.sqrt (‖a • x + b • y‖ ^ 2 + 1) ≤
      a * Real.sqrt (‖x‖ ^ 2 + 1) + b * Real.sqrt (‖y‖ ^ 2 + 1) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  linarith [show a * (Real.sqrt (‖x‖ ^ 2 + 1) - 1) + b * (Real.sqrt (‖y‖ ^ 2 + 1) - 1) =
    a * Real.sqrt (‖x‖ ^ 2 + 1) + b * Real.sqrt (‖y‖ ^ 2 + 1) - (a + b) by ring]

/-- `pseudoHuberObj` is `1`-smooth (`HasLipschitzGrad 1`) with gradient
`pseudoHuberGrad`. -/
lemma pseudoHuberObj_hasLipschitzGrad {L : ℕ} {d : Fin L → ℕ} :
    TauCeti.HasLipschitzGrad 1 (pseudoHuberObj (L := L) (d := d)) pseudoHuberGrad := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hinner_fderiv :
        HasFDerivAt (fun z : LayerParamSpace d ↦ ‖z‖ ^ 2 + 1) (2 • innerSL ℝ x) x := by
      simpa using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (1 : ℝ)
    have hsqrt_fderiv := hinner_fderiv.sqrt (by positivity)
    have hcomp := hsqrt_fderiv.sub_const (1 : ℝ)
    have heq_map :
        ((1 / (2 * Real.sqrt (‖x‖ ^ 2 + 1))) • (2 • innerSL ℝ x)) =
          innerSL ℝ (pseudoHuberGrad x) := by
      ext v
      simp [pseudoHuberGrad]
      ring
    rw [heq_map] at hcomp
    exact hcomp
  · set r : ℝ := Real.sqrt (‖x‖ ^ 2 + 1)
    set s : ℝ := Real.sqrt (‖y‖ ^ 2 + 1)
    have hr_ge : 1 ≤ r := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x‖])
    have hs_ge : 1 ≤ s := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖y‖])
    have hr_sq : r ^ 2 = ‖x‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hs_sq : s ^ 2 = ‖y‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hcs : inner ℝ x y + 1 ≤ r * s := by
      have h1 : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      have h2 : ‖x‖ * ‖y‖ + 1 ≤ r * s := by
        rw [show r * s = Real.sqrt ((‖x‖ ^ 2 + 1) * (‖y‖ ^ 2 + 1)) from
          (Real.sqrt_mul (by positivity) _).symm]
        refine Real.le_sqrt_of_sq_le ?_
        nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
      linarith
    have hdiff_sq : ‖pseudoHuberGrad x - pseudoHuberGrad y‖ ^ 2 =
        r⁻¹ ^ 2 * ‖x‖ ^ 2 - 2 * r⁻¹ * s⁻¹ * inner ℝ x y + s⁻¹ ^ 2 * ‖y‖ ^ 2 := by
      rw [pseudoHuberGrad, pseudoHuberGrad, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    have hxy_sq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
    have hrs_pos : 0 < r ^ 2 * s ^ 2 := by positivity
    have hscaled : r ^ 2 * s ^ 2 * ‖pseudoHuberGrad x - pseudoHuberGrad y‖ ^ 2 =
        2 * r ^ 2 * s ^ 2 - r ^ 2 - s ^ 2 - 2 * r * s * inner ℝ x y := by
      rw [hdiff_sq]
      have hr0 : r ≠ 0 := by linarith
      have hs0 : s ≠ 0 := by linarith
      have h1 : r ^ 2 * s ^ 2 * (r⁻¹ ^ 2 * ‖x‖ ^ 2) = s ^ 2 * (r ^ 2 - 1) := by
        field_simp [hr0, hs0]
        linarith
      have h2 : r ^ 2 * s ^ 2 * (s⁻¹ ^ 2 * ‖y‖ ^ 2) = r ^ 2 * (s ^ 2 - 1) := by
        field_simp [hr0, hs0]
        linarith
      have h3 : r ^ 2 * s ^ 2 * (2 * r⁻¹ * s⁻¹ * inner ℝ x y) = 2 * r * s * inner ℝ x y := by
        field_simp [hr0, hs0]
      nlinarith
    have hscaled_xy : r ^ 2 * s ^ 2 * ‖x - y‖ ^ 2 =
        r ^ 2 * s ^ 2 * (r ^ 2 + s ^ 2 - 2 - 2 * inner ℝ x y) := by
      rw [hxy_sq]
      nlinarith
    have hrs1 : 0 ≤ r * s - 1 := by nlinarith
    have hineq_c : 2 * r * s * (r * s - 1) * inner ℝ x y ≤
        2 * r * s * (r * s - 1) * (r * s - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsq_le : ‖pseudoHuberGrad x - pseudoHuberGrad y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hgap :
          0 ≤ r ^ 2 * s ^ 2 * (‖x - y‖ ^ 2 - ‖pseudoHuberGrad x - pseudoHuberGrad y‖ ^ 2) := by
        rw [mul_sub, hscaled_xy, hscaled]
        have hid : r ^ 2 * s ^ 2 * (r ^ 2 + s ^ 2 - 2 - 2 * inner ℝ x y) -
            (2 * r ^ 2 * s ^ 2 - r ^ 2 - s ^ 2 - 2 * r * s * inner ℝ x y) =
            r ^ 2 * s ^ 2 * (r ^ 2 + s ^ 2 - 4) + (r ^ 2 + s ^ 2) -
              2 * r * s * (r * s - 1) * inner ℝ x y := by ring
        rw [hid]
        nlinarith [sq_nonneg (r - s), sq_nonneg (r * s * (r - s))]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hgap hrs_pos)
    have hnorm_le : ‖pseudoHuberGrad x - pseudoHuberGrad y‖ ≤ ‖x - y‖ := by
      nlinarith [norm_nonneg (pseudoHuberGrad x - pseudoHuberGrad y), norm_nonneg (x - y)]
    simpa only [one_mul] using hnorm_le

private noncomputable def scaledPseudoHuber
    (x : LayerParamSpace (fun _ : Fin 1 ↦ 1)) : ℝ :=
  pseudoHuberObj ((10 : ℝ) • x)

private noncomputable def scaledPseudoHuberGrad
    (x : LayerParamSpace (fun _ : Fin 1 ↦ 1)) : LayerParamSpace (fun _ : Fin 1 ↦ 1) :=
  (10 : ℝ) • pseudoHuberGrad ((10 : ℝ) • x)

private lemma scaledPseudoHuber_convex : ConvexOn ℝ Set.univ scaledPseudoHuber := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : (10 : ℝ) • (a • x + b • y) = a • ((10 : ℝ) • x) + b • ((10 : ℝ) • y) := by
    rw [smul_add, smul_comm (10 : ℝ) a, smul_comm (10 : ℝ) b]
  simpa only [scaledPseudoHuber, hlin] using
    pseudoHuberObj_convex.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma scaledPseudoHuber_smooth :
    TauCeti.HasLipschitzGrad 100 scaledPseudoHuber scaledPseudoHuberGrad := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · let E := LayerParamSpace (fun _ : Fin 1 ↦ 1)
    let T : E →L[ℝ] E := (10 : ℝ) • ContinuousLinearMap.id ℝ E
    have hbase := (pseudoHuberObj_hasLipschitzGrad (L := 1) (d := fun _ : Fin 1 ↦ 1)).hasFDerivAt
      (T x)
    have hcomp := hbase.comp x T.hasFDerivAt
    have hfun : (pseudoHuberObj ∘ T) = scaledPseudoHuber := by
      ext y
      rfl
    have hderiv : ((innerSL ℝ) (pseudoHuberGrad (T x))).comp T =
        (innerSL ℝ) (scaledPseudoHuberGrad x) := by
      ext v
      simp [T, scaledPseudoHuberGrad]
    rwa [hfun, hderiv] at hcomp
  · have hbase := (pseudoHuberObj_hasLipschitzGrad (L := 1) (d := fun _ : Fin 1 ↦ 1)).lipschitz
      ((10 : ℝ) • x) ((10 : ℝ) • y)
    rw [scaledPseudoHuberGrad, scaledPseudoHuberGrad, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    calc 10 * ‖pseudoHuberGrad ((10 : ℝ) • x) - pseudoHuberGrad ((10 : ℝ) • y)‖
        ≤ 10 * (1 * ‖(10 : ℝ) • x - (10 : ℝ) • y‖) := by gcongr
      _ = 100 * ‖x - y‖ := by
          rw [one_mul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
          ring

private lemma scaledPseudoHuber_grad_bound
    (x : LayerParamSpace (fun _ : Fin 1 ↦ 1)) :
    ‖scaledPseudoHuberGrad x‖ ≤ 10 := by
  rw [scaledPseudoHuberGrad, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hlt := norm_pseudoHuberGrad_lt_one ((10 : ℝ) • x)
  linarith

/-- **Counterexample (`root.tex:460–507`, Lemma 2)**: Dropping `L_sm / 2` in Lemma 2 fails even
under **all** standing assumptions (convexity, global minimizer at `0`, `L_sm`-smoothness, global
gradient bound `‖∇f(θ)‖ ≤ G` with `G > 0`, `σ > 0`, `0 < η ≤ 1 / L_sm`, `c_Γ = 1 / 2 ∈ [1 / 2, 1]`,
`C_Δ = 1` with `c_Γ ≤ 2 * C_Δ`, unbiased bounded-variance stochastic gradient, and non-Dirac `P`)
when `2 * C_Δ ^ 2 < L_sm * c_Γ ^ 2`: witnessed by `f(θ) = √(‖10 • θ‖^2 + 1) - 1` (`L_sm = 100`,
`G = 10`), `σ = 10`, `c_Γ = 1 / 2`, `C_Δ = 1`, `θ_curr = 0`, and `η = 1 / 100 ≤ 1 / L_sm`. -/
theorem not_descent_lemma_without_coeff_bounds :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (L_sm c_Γ C_Δ G σ : ℝ)
      (f : LayerParamSpace (fun _ : Fin 1 ↦ 1) → ℝ)
      (grad_f : LayerParamSpace (fun _ : Fin 1 ↦ 1) → LayerParamSpace (fun _ : Fin 1 ↦ 1))
      (θ_curr θ_next g_curr : Ω → LayerParamSpace (fun _ : Fin 1 ↦ 1))
      (η : Fin 1 → Ω → ℝ),
      (∃ A : Set Ω, MeasurableSet A ∧ 0 < P A ∧ P A < 1) ∧
      ConvexOn ℝ Set.univ f ∧
      (∀ x, 0 ≤ f x) ∧ f 0 = 0 ∧
      TauCeti.HasLipschitzGrad L_sm f grad_f ∧
      (∀ x, ‖grad_f x‖ ≤ G) ∧
      0 < L_sm ∧ (1 / 2 : ℝ) ≤ c_Γ ∧ c_Γ ≤ 1 ∧ 1 ≤ C_Δ ∧ c_Γ ≤ 2 * C_Δ ∧ 0 < G ∧ 0 < σ ∧
      (∀ j ω, 0 < η j ω ∧ η j ω ≤ 1 / L_sm) ∧
      (∀ ω j, (θ_next ω).ofLp j = (θ_curr ω).ofLp j - η j ω • (g_curr ω).ofLp j) ∧
      (∀ ω, ‖g_curr ω‖ ≤ G + σ) ∧
      (∀ j, ∫ ω, ((g_curr ω).ofLp j - (grad_f (θ_curr ω)).ofLp j) ∂P = 0) ∧
      (∀ j, ∫ ω, ‖(g_curr ω).ofLp j - (grad_f (θ_curr ω)).ofLp j‖ ^ 2 ∂P ≤ σ ^ 2) ∧
      Integrable (fun ω ↦ f (θ_curr ω)) P ∧
      Integrable (fun ω ↦ f (θ_next ω)) P ∧
      (∀ j, Integrable (fun ω ↦ η j ω *
        inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j)) P) ∧
      (∀ j, Integrable (fun ω ↦ (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2) P) ∧
      (∀ j, Integrable (fun ω ↦ η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2) P) ∧
      (∀ j, Integrable (fun ω ↦ (η j ω) ^ 2) P) ∧
      (∀ j, ∫ ω, η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j) ∂P =
        ∫ ω, η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 ∂P) ∧
      (∀ j, ∫ ω, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2 ∂P ≤
        ∫ ω, (η j ω) ^ 2 * (G ^ 2 + σ ^ 2) ∂P) ∧
      ∫ ω, f (θ_curr ω) ∂P -
        ∫ ω, ∑ j : Fin 1, η j ω * (c_Γ / (2 * C_Δ)) * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 ∂P +
        ∫ ω, ∑ j : Fin 1, (η j ω) ^ 2 * (C_Δ ^ 2 / c_Γ ^ 2) * (G ^ 2 + σ ^ 2) ∂P <
      ∫ ω, f (θ_next ω) ∂P := by
  let e0 : LayerParamSpace (fun _ : Fin 1 ↦ 1) :=
    WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [e0, PiLp.norm_sq_eq_of_L2]
    nlinarith [norm_nonneg e0]
  let θ_curr : Bool → LayerParamSpace (fun _ : Fin 1 ↦ 1) := fun _ ↦ 0
  let g_curr : Bool → LayerParamSpace (fun _ : Fin 1 ↦ 1) :=
    fun b ↦ if b then (10 : ℝ) • e0 else -((10 : ℝ) • e0)
  let η : Fin 1 → Bool → ℝ := fun _ _ ↦ 1 / 100
  let θ_next : Bool → LayerParamSpace (fun _ : Fin 1 ↦ 1) :=
    fun b ↦ WithLp.toLp 2 fun j ↦ (θ_curr b).ofLp j - η j b • (g_curr b).ofLp j
  have hgrad0 : ∀ b j, (scaledPseudoHuberGrad (θ_curr b)).ofLp j = 0 := by
    intro b j
    ext k
    simp [scaledPseudoHuberGrad, θ_curr, pseudoHuberGrad]
  have hgnorm_sq : ∀ (j : Fin 1) (b : Bool), ‖(g_curr b).ofLp j‖ ^ 2 = 100 := by
    intro j b
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have h1 : ‖(g_curr b).ofLp 0‖ ^ 2 = ‖g_curr b‖ ^ 2 := by
      symm
      rw [PiLp.norm_sq_eq_of_L2]
      simp
    rw [h1]
    cases b <;> simp [g_curr, norm_smul, he0_norm] <;> norm_num
  refine ⟨Bool, inferInstance, boolUniformMeasure, isProbabilityMeasure_boolUniform,
    100, 1 / 2, 1, 10, 10, scaledPseudoHuber, scaledPseudoHuberGrad,
    θ_curr, θ_next, g_curr, η,
    ?_, scaledPseudoHuber_convex, fun x ↦ pseudoHuberObj_nonneg _,
    by simp [scaledPseudoHuber], scaledPseudoHuber_smooth, scaledPseudoHuber_grad_bound,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by intro j b; simp [η],
    fun b j ↦ rfl, ?_, ?_, ?_, boolUniform_integrable _, boolUniform_integrable _,
    fun _ ↦ boolUniform_integrable _, fun _ ↦ boolUniform_integrable _,
    fun _ ↦ boolUniform_integrable _, fun _ ↦ boolUniform_integrable _,
    ?_, ?_, ?_⟩
  · refine ⟨{true}, measurableSet_singleton true, ?_, ?_⟩
    · simp [boolUniformMeasure, Measure.dirac_apply']
    · simp only [boolUniformMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton true), Set.indicator_singleton, smul_eq_mul]
      norm_num
  · intro b
    cases b <;> simp [g_curr, norm_smul, he0_norm]
  · intro j
    rw [boolUniform_integral_vec]
    simp only [hgrad0, sub_zero, g_curr, ↓reduceIte, Bool.false_eq_true, PiLp.neg_apply,
      smul_neg, add_neg_cancel]
  · intro j
    simp only [hgrad0, sub_zero, hgnorm_sq]
    rw [boolUniform_integral]
    norm_num
  · intro j
    simp [hgrad0]
  · intro j
    simp only [η, hgnorm_sq]
    rw [boolUniform_integral, boolUniform_integral]
    norm_num
  · have hcurr : ∀ b, scaledPseudoHuber (θ_curr b) = 0 := by
      intro b
      simp [scaledPseudoHuber, θ_curr]
    have hnext_val : ∀ b, scaledPseudoHuber (θ_next b) = Real.sqrt 2 - 1 := by
      intro b
      rw [scaledPseudoHuber, pseudoHuberObj_def]
      have hnorm : ‖(10 : ℝ) • θ_next b‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]
        cases b <;> simp [θ_next, θ_curr, η, g_curr, e0, EuclideanSpace.norm_eq] <;> norm_num
      rw [hnorm]
      norm_num
    simp only [hcurr, hgrad0, hnext_val, boolUniform_integral, Fin.sum_univ_one, η]
    norm_num
    have hsq2 : (1.1 : ℝ) ^ 2 < 2 := by norm_num
    have : (1.1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.1)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq2
    linarith

/-- **Counterexample (`root.tex:577`)**: The display inequality at `root.tex:577` of the paper's
proof, $\sum_{t=1}^T \mathbb{E}[f(\theta^t) - f(\theta^\star)] \le
C_1 \sum_{t=1}^T \mathbb{E}[\sum_j \eta_t^j \|\nabla^j f(\theta^t)\|^2]$,
fails for every `T ≥ 1`, every constant `C₁ > 0`, and every valid step-size bracket
`[μ_t * (c_Δ / C_Γ), μ_t * (C_Δ / c_Γ)]` along an exact gradient-descent trajectory of the
`1`-smooth convex pseudo-Huber objective `pseudoHuberObj` on
`LayerParamSpace (fun _ : Fin 1 ↦ 1)` over a non-Dirac probability space. -/
theorem not_sum_suboptimality_le_weighted_grad_norm_sq {T : ℕ} (hT : 1 ≤ T)
    {C₁ μ₀ c_Γ C_Γ c_Δ C_Δ : ℝ} (hC₁ : 0 < C₁) (hμ₀ : 0 < μ₀)
    (hcΓ : 0 < c_Γ) (_hCΓ : 0 < C_Γ) (_hcΔ : 0 < c_Δ) (hCΔ : 0 < C_Δ)
    (hbracket : c_Δ / C_Γ ≤ C_Δ / c_Γ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (θ : ℕ → Ω → LayerParamSpace (fun _ : Fin 1 ↦ 1))
      (η : ℕ → Fin 1 → Ω → ℝ),
      (∃ A : Set Ω, MeasurableSet A ∧ 0 < P A ∧ P A < 1) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ j ω,
        baseStepSize μ₀ t * (c_Δ / C_Γ) ≤ η t j ω ∧
        η t j ω ≤ baseStepSize μ₀ t * (C_Δ / c_Γ)) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ ω j,
        (θ (t + 1) ω).ofLp j = (θ t ω).ofLp j - η t j ω • (pseudoHuberGrad (θ t ω)).ofLp j) ∧
      (∀ t ∈ Finset.Icc 1 T,
        Integrable (fun ω ↦ ∑ j : Fin 1, η t j ω * ‖(pseudoHuberGrad (θ t ω)).ofLp j‖ ^ 2) P) ∧
      (∀ t ∈ Finset.Icc 1 T,
        Integrable (fun ω ↦ pseudoHuberObj (θ t ω) -
          pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1))) P) ∧
      C₁ * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ∑ j : Fin 1, η t j ω * ‖(pseudoHuberGrad (θ t ω)).ofLp j‖ ^ 2 ∂P <
        ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, (pseudoHuberObj (θ t ω) -
            pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1))) ∂P := by
  let R : ℝ := μ₀ * (C_Δ / c_Γ)
  let B : ℝ := ((T : ℝ) + C₁ + 1) * R + 2
  let mkVec : ℝ → LayerParamSpace (fun _ : Fin 1 ↦ 1) :=
    fun r ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r
  let η : ℕ → Fin 1 → Bool → ℝ := fun t _ _ ↦ baseStepSize μ₀ t * (C_Δ / c_Γ)
  let stepFn : LayerParamSpace (fun _ : Fin 1 ↦ 1) → ℕ → LayerParamSpace (fun _ : Fin 1 ↦ 1) :=
    fun x t ↦ WithLp.toLp 2 fun j : Fin 1 ↦ x.ofLp j - η t j true • (pseudoHuberGrad x).ofLp j
  let θ_det : ℕ → LayerParamSpace (fun _ : Fin 1 ↦ 1)
    | 0 => mkVec B
    | t + 1 => Nat.rec (mkVec B) (fun k acc ↦ stepFn acc (k + 1)) t
  let θ : ℕ → Bool → LayerParamSpace (fun _ : Fin 1 ↦ 1) := fun t _ ↦ θ_det t
  have hη_bounds : ∀ t ∈ Finset.Icc 1 T, ∀ j ω,
      baseStepSize μ₀ t * (c_Δ / C_Γ) ≤ η t j ω ∧
      η t j ω ≤ baseStepSize μ₀ t * (C_Δ / c_Γ) := by
    intro t _ j ω
    exact ⟨mul_le_mul_of_nonneg_left hbracket (baseStepSize_nonneg hμ₀.le t), le_rfl⟩
  have hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω j,
      (θ (t + 1) ω).ofLp j = (θ t ω).ofLp j - η t j ω • (pseudoHuberGrad (θ t ω)).ofLp j := by
    intro t ht ω j
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rfl
  have hη_le_R : ∀ t : ℕ, η t 0 true ≤ R := fun t ↦
    mul_le_mul_of_nonneg_right (baseStepSize_le_init hμ₀.le t) (by positivity)
  have hη_nonneg : ∀ t : ℕ, 0 ≤ η t 0 true := fun t ↦
    mul_nonneg (baseStepSize_nonneg hμ₀.le t) (by positivity)
  have hcoord_ge : ∀ s : ℕ, 1 ≤ s → s ≤ T →
      C₁ * R + 2 ≤ (((θ_det s).ofLp 0).ofLp 0) := by
    intro s hs1 hsT
    have hdrift : ∀ m : ℕ, 1 ≤ m → m ≤ T →
        B - ((m - 1 : ℕ) : ℝ) * R ≤ (((θ_det m).ofLp 0).ofLp 0) := by
      intro m hm1 hmT
      induction m, hm1 using Nat.le_induction with
      | base =>
        simp [θ_det, mkVec]
      | succ k hk ih =>
        have hkT : k ≤ T := by omega
        have ih' := ih hkT
        have hrec : (((θ_det (k + 1)).ofLp 0).ofLp 0) =
            (((θ_det k).ofLp 0).ofLp 0) -
              η k 0 true * (((pseudoHuberGrad (θ_det k)).ofLp 0).ofLp 0) := by
          have hs := hstep k (Finset.mem_Icc.mpr ⟨hk, hkT⟩) true 0
          have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hs
          simpa [θ] using h0
        have hg_le1 : (((pseudoHuberGrad (θ_det k)).ofLp 0).ofLp 0) ≤ 1 := by
          have habs : |(((pseudoHuberGrad (θ_det k)).ofLp 0).ofLp 0)| ≤
              ‖pseudoHuberGrad (θ_det k)‖ := by
            have h1 : |(((pseudoHuberGrad (θ_det k)).ofLp 0).ofLp 0)| ≤
                ‖(pseudoHuberGrad (θ_det k)).ofLp 0‖ :=
              PiLp.norm_apply_le ((pseudoHuberGrad (θ_det k)).ofLp 0) (0 : Fin 1)
            have h2 : ‖(pseudoHuberGrad (θ_det k)).ofLp 0‖ ≤ ‖pseudoHuberGrad (θ_det k)‖ :=
              PiLp.norm_apply_le (pseudoHuberGrad (θ_det k)) (0 : Fin 1)
            exact h1.trans h2
          exact (le_abs_self _).trans (habs.trans (norm_pseudoHuberGrad_lt_one _).le)
        have hcast : (((k + 1 - 1 : ℕ) : ℝ)) = ((k - 1 : ℕ) : ℝ) + 1 := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          simp only [Nat.add_sub_cancel]
          push_cast
          ring
        rw [hcast, hrec]
        nlinarith [hη_nonneg k, hη_le_R k]
    have hm_le : ((s - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : s - 1 ≤ T)
    have hd := hdrift s hs1 hsT
    have hR : 0 ≤ R := by positivity
    have hmul : ((s - 1 : ℕ) : ℝ) * R ≤ (T : ℝ) * R := mul_le_mul_of_nonneg_right hm_le hR
    dsimp [B] at hd
    linarith
  refine ⟨Bool, inferInstance, boolUniformMeasure, isProbabilityMeasure_boolUniform,
    θ, η, ?_, hη_bounds, hstep,
    fun _ _ ↦ boolUniform_integrable _, fun _ _ ↦ boolUniform_integrable _, ?_⟩
  · refine ⟨{true}, measurableSet_singleton true, ?_, ?_⟩
    · simp [boolUniformMeasure, Measure.dirac_apply']
    · simp only [boolUniformMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton true), Set.indicator_singleton, smul_eq_mul]
      norm_num
  · simp only [boolUniform_integral, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      pseudoHuberObj_zero, sub_zero, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ fun t ht ↦ ?_
    obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
    have hgrad_lt1 : ‖(pseudoHuberGrad (θ_det t)).ofLp 0‖ ^ 2 ≤ 1 := by
      have h1 : ‖(pseudoHuberGrad (θ_det t)).ofLp 0‖ ≤ ‖pseudoHuberGrad (θ_det t)‖ :=
        PiLp.norm_apply_le (pseudoHuberGrad (θ_det t)) (0 : Fin 1)
      have h2 : ‖(pseudoHuberGrad (θ_det t)).ofLp 0‖ ≤ 1 :=
        h1.trans (norm_pseudoHuberGrad_lt_one _).le
      nlinarith [norm_nonneg ((pseudoHuberGrad (θ_det t)).ofLp 0)]
    have hlhs_le : C₁ * (η t 0 true * ‖(pseudoHuberGrad (θ_det t)).ofLp 0‖ ^ 2) ≤ C₁ * R := by
      have h1 : η t 0 true * ‖(pseudoHuberGrad (θ_det t)).ofLp 0‖ ^ 2 ≤ R * 1 :=
        mul_le_mul (hη_le_R t) hgrad_lt1 (sq_nonneg _) (by positivity)
      nlinarith
    have hc := hcoord_ge t ht1 htT
    have hnorm_ge : C₁ * R + 2 ≤ ‖θ_det t‖ := by
      have h1 : |(((θ_det t).ofLp 0).ofLp 0)| ≤ ‖(θ_det t).ofLp 0‖ :=
        PiLp.norm_apply_le ((θ_det t).ofLp 0) (0 : Fin 1)
      have h2 : ‖(θ_det t).ofLp 0‖ ≤ ‖θ_det t‖ :=
        PiLp.norm_apply_le (θ_det t) (0 : Fin 1)
      exact hc.trans ((le_abs_self _).trans (h1.trans h2))
    have hrhs_gt : C₁ * R + 1 < pseudoHuberObj (θ_det t) := by
      rw [pseudoHuberObj]
      have hlt : ‖θ_det t‖ < Real.sqrt (‖θ_det t‖ ^ 2 + 1) := by
        rw [Real.lt_sqrt (norm_nonneg _)]
        linarith
      linarith
    have hη_eq : η t 0 false = η t 0 true := rfl
    change C₁ * ((η t 0 true * ‖(pseudoHuberGrad (θ_det t)).ofLp 0‖ ^ 2 +
        η t 0 false * ‖(pseudoHuberGrad (θ_det t)).ofLp 0‖ ^ 2) / 2) <
      (pseudoHuberObj (θ_det t) + pseudoHuberObj (θ_det t)) / 2
    rw [hη_eq]
    linarith

/-- **Counterexample (`root.tex:510–593`)**: Under the two-sided step-size bracket
`baseStepSize μ₀ t * (c_Δ / C_Γ) ≤ η t ≤ baseStepSize μ₀ t * (C_Δ / c_Γ)` and gradient norm
bound `‖pseudoHuberGrad x‖ < 1` alone (without PL/strong convexity or a bound on `‖θ 1 - θ_star‖`),
for every `T ≥ 2` there exists a deterministic trajectory starting at
`‖θ 1‖ = (2 * μ₀ * (C_Δ / c_Γ) + 1) * Real.sqrt T` (hence with initial suboptimality
`pseudoHuberObj (θ 1) - pseudoHuberObj 0 ≤ (2 * μ₀ * (C_Δ / c_Γ) + 1) * Real.sqrt T`) whose
minimum suboptimality over `1 ≤ s ≤ T` is at least `Real.sqrt (T + 1) - 1`. -/
theorem not_suboptimality_uniform_in_init_dist {T : ℕ} (hT : 2 ≤ T)
    {μ₀ c_Γ C_Γ c_Δ C_Δ : ℝ} (hμ₀ : 0 < μ₀)
    (hcΓ : 0 < c_Γ) (_hCΓ : 0 < C_Γ) (_hcΔ : 0 < c_Δ) (hCΔ : 0 < C_Δ)
    (hbracket : c_Δ / C_Γ ≤ C_Δ / c_Γ) :
    ∃ (θ : ℕ → LayerParamSpace (fun _ : Fin 1 ↦ 1)) (η : ℕ → ℝ),
      (∀ t ∈ Finset.Icc 1 T,
        baseStepSize μ₀ t * (c_Δ / C_Γ) ≤ η t ∧ η t ≤ baseStepSize μ₀ t * (C_Δ / c_Γ)) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ j : Fin 1,
        (θ (t + 1)).ofLp j = (θ t).ofLp j - η t • (pseudoHuberGrad (θ t)).ofLp j) ∧
      ‖θ 1‖ = (2 * μ₀ * (C_Δ / c_Γ) + 1) * Real.sqrt (T : ℝ) ∧
      pseudoHuberObj (θ 1) - pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1)) ≤
        (2 * μ₀ * (C_Δ / c_Γ) + 1) * Real.sqrt (T : ℝ) ∧
      Real.sqrt ((T : ℝ) + 1) - 1 ≤
        (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun s ↦ pseudoHuberObj (θ s) -
            pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1))) := by
  let R : ℝ := μ₀ * (C_Δ / c_Γ)
  let B : ℝ := (2 * R + 1) * Real.sqrt (T : ℝ)
  let mkVec : ℝ → LayerParamSpace (fun _ : Fin 1 ↦ 1) :=
    fun r ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r
  let η : ℕ → ℝ := fun t ↦ baseStepSize μ₀ t * (C_Δ / c_Γ)
  let stepFn : LayerParamSpace (fun _ : Fin 1 ↦ 1) → ℕ → LayerParamSpace (fun _ : Fin 1 ↦ 1) :=
    fun x t ↦ WithLp.toLp 2 fun j : Fin 1 ↦ x.ofLp j - η t • (pseudoHuberGrad x).ofLp j
  let θ : ℕ → LayerParamSpace (fun _ : Fin 1 ↦ 1)
    | 0 => mkVec B
    | t + 1 => Nat.rec (mkVec B) (fun k acc ↦ stepFn acc (k + 1)) t
  have hη_nonneg : ∀ t, 0 ≤ η t :=
    fun t ↦ mul_nonneg (baseStepSize_nonneg hμ₀.le t) (by positivity)
  have hstep : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin 1,
      (θ (t + 1)).ofLp j = (θ t).ofLp j - η t • (pseudoHuberGrad (θ t)).ofLp j := by
    intro t ht j
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rfl
  have hB_nonneg : 0 ≤ B := by positivity
  have hθ1_norm : ‖θ 1‖ = (2 * μ₀ * (C_Δ / c_Γ) + 1) * Real.sqrt (T : ℝ) := by
    have hsq : ‖θ 1‖ ^ 2 = B ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [θ, mkVec, PiLp.norm_sq_eq_of_L2]
    have hnormB : ‖θ 1‖ = B := by nlinarith [norm_nonneg (θ 1)]
    simpa [B, R, mul_assoc] using hnormB
  have hθ1_val : pseudoHuberObj (θ 1) -
      pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1)) ≤
      (2 * μ₀ * (C_Δ / c_Γ) + 1) * Real.sqrt (T : ℝ) := by
    rw [pseudoHuberObj_zero, sub_zero, pseudoHuberObj, hθ1_norm]
    have hB_eq : (2 * μ₀ * (C_Δ / c_Γ) + 1) * Real.sqrt (T : ℝ) = B := by
      dsimp [B, R]
      ring
    rw [hB_eq]
    have hsq_le : B ^ 2 + 1 ≤ (B + 1) ^ 2 := by nlinarith
    have hrt : Real.sqrt (B ^ 2 + 1) ≤ B + 1 :=
      (Real.sqrt_le_sqrt hsq_le).trans (by rw [Real.sqrt_sq (by linarith)])
    linarith
  -- Each step moves at most `η t`, so `B - ∑_{t=1}^{s-1} η t ≤ coord (θ s)` for all `s ≥ 1`
  have hcoord_ge : ∀ s : ℕ, 1 ≤ s → s ≤ T →
      Real.sqrt (T : ℝ) ≤ (((θ s).ofLp 0).ofLp 0) := by
    intro s hs1 hsT
    have hdrift : ∀ m : ℕ, 1 ≤ m → m ≤ T →
        B - ∑ t ∈ Finset.Icc 1 (m - 1), η t ≤ (((θ m).ofLp 0).ofLp 0) := by
      intro m hm1 hmT
      induction m, hm1 using Nat.le_induction with
      | base =>
        simp [θ, mkVec]
      | succ k hk ih =>
        have hkT : k ≤ T := by omega
        have ih' := ih hkT
        have hrec : (((θ (k + 1)).ofLp 0).ofLp 0) =
            (((θ k).ofLp 0).ofLp 0) - η k * (((pseudoHuberGrad (θ k)).ofLp 0).ofLp 0) := by
          have hs := hstep k (Finset.mem_Icc.mpr ⟨hk, hkT⟩) 0
          have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hs
          simpa using h0
        have hg_le1 : (((pseudoHuberGrad (θ k)).ofLp 0).ofLp 0) ≤ 1 := by
          have habs : |(((pseudoHuberGrad (θ k)).ofLp 0).ofLp 0)| ≤ ‖pseudoHuberGrad (θ k)‖ := by
            have h1 : |(((pseudoHuberGrad (θ k)).ofLp 0).ofLp 0)| ≤
                ‖(pseudoHuberGrad (θ k)).ofLp 0‖ :=
              PiLp.norm_apply_le ((pseudoHuberGrad (θ k)).ofLp 0) (0 : Fin 1)
            have h2 : ‖(pseudoHuberGrad (θ k)).ofLp 0‖ ≤ ‖pseudoHuberGrad (θ k)‖ :=
              PiLp.norm_apply_le (pseudoHuberGrad (θ k)) (0 : Fin 1)
            exact h1.trans h2
          exact (le_abs_self _).trans (habs.trans (norm_pseudoHuberGrad_lt_one _).le)
        have hsub_eq : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        rw [hsub_eq]
        have hsum_split : ∑ t ∈ Finset.Icc 1 k, η t =
            (∑ t ∈ Finset.Icc 1 (k - 1), η t) + η k := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [Nat.succ_sub_one]
          have hset : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hset, Finset.sum_insert (by simp), add_comm]
        rw [hsum_split, hrec]
        nlinarith [hη_nonneg k]
    have hsum_le : ∑ t ∈ Finset.Icc 1 (s - 1), η t ≤ 2 * R * Real.sqrt (T : ℝ) := by
      rcases Nat.eq_or_lt_of_le hs1 with rfl | hs2
      · simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty]
        positivity
      · have hs1' : 1 ≤ s - 1 := by omega
        calc
          ∑ t ∈ Finset.Icc 1 (s - 1), η t
            = (∑ t ∈ Finset.Icc 1 (s - 1), baseStepSize μ₀ t) * (C_Δ / c_Γ) := by
                simp only [η, ← Finset.sum_mul]
          _ ≤ (μ₀ * (2 * Real.sqrt ((s - 1 : ℕ) : ℝ) - 1)) * (C_Δ / c_Γ) :=
                mul_le_mul_of_nonneg_right (sum_baseStepSize_le hμ₀.le hs1') (by positivity)
          _ ≤ 2 * R * Real.sqrt ((s - 1 : ℕ) : ℝ) := by
                have hR : 0 ≤ R := by positivity
                nlinarith [show (μ₀ * (2 * Real.sqrt ((s - 1 : ℕ) : ℝ) - 1)) * (C_Δ / c_Γ) =
                  2 * R * Real.sqrt ((s - 1 : ℕ) : ℝ) - R by dsimp [R]; ring]
          _ ≤ 2 * R * Real.sqrt (T : ℝ) := by
                refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
                exact_mod_cast (show s - 1 ≤ T by omega)
    have hd := hdrift s hs1 hsT
    dsimp [B] at hd
    nlinarith
  refine ⟨θ, η, fun t _ ↦ ⟨mul_le_mul_of_nonneg_left hbracket (baseStepSize_nonneg hμ₀.le t),
    le_rfl⟩, hstep, hθ1_norm, hθ1_val, ?_⟩
  refine Finset.le_inf' _ _ fun s hs ↦ ?_
  obtain ⟨hs1, hsT⟩ := Finset.mem_Icc.mp hs
  have hc := hcoord_ge s hs1 hsT
  have hnorm_ge : Real.sqrt (T : ℝ) ≤ ‖θ s‖ := by
    have h1 : |(((θ s).ofLp 0).ofLp 0)| ≤ ‖(θ s).ofLp 0‖ :=
      PiLp.norm_apply_le ((θ s).ofLp 0) (0 : Fin 1)
    have h2 : ‖(θ s).ofLp 0‖ ≤ ‖θ s‖ :=
      PiLp.norm_apply_le (θ s) (0 : Fin 1)
    exact hc.trans ((le_abs_self _).trans (h1.trans h2))
  rw [pseudoHuberObj_zero, sub_zero, pseudoHuberObj]
  have hsq_ge : (T : ℝ) + 1 ≤ ‖θ s‖ ^ 2 + 1 := by
    have hsq : (Real.sqrt (T : ℝ)) ^ 2 ≤ ‖θ s‖ ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_ge 2
    rw [Real.sq_sqrt (Nat.cast_nonneg T)] at hsq
    linarith
  linarith [Real.sqrt_le_sqrt hsq_ge]

/-- **Counterexample (`root.tex:587`)**: Direct refutation of the display inequality at
`root.tex:587` of Theorem 3,
$\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f(\theta^\star)] \le
\frac{\mathbb{E}[f(\theta^1) - f(\theta^\star)] + C_2 L \mu_0^2 (1 + \ln T)}
{C_1 L \mu_0 (c_\Delta / C_\Gamma) \cdot 2 \sqrt{T}}$.
For every valid parameter tuple `(C₁, C₂, μ₀, c_Γ, C_Γ, c_Δ, C_Δ)` with `0 < C₁`, `0 ≤ C₂`,
`0 < μ₀`, `0 < c_Γ`, `0 < C_Γ`, `0 < c_Δ`, `0 < C_Δ`, and `c_Δ / C_Γ ≤ C_Δ / c_Γ`, there
exist `T ≥ 2`, a non-Dirac probability space `(Ω, P)`, and an exact gradient-descent trajectory
of the convex, `1`-smooth, bounded-gradient (`‖∇f‖ < 1`) pseudo-Huber objective `pseudoHuberObj`
on `LayerParamSpace (fun _ : Fin 1 ↦ 1)` satisfying the step-size bracket and integrability
conditions for which the right-hand side of `root.tex:587` is strictly smaller than
$\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f(0)]$. -/
theorem not_theorem3_display_587
    {C₁ C₂ μ₀ c_Γ C_Γ c_Δ C_Δ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hμ₀ : 0 < μ₀)
    (hcΓ : 0 < c_Γ) (hCΓ : 0 < C_Γ) (hcΔ : 0 < c_Δ) (hCΔ : 0 < C_Δ)
    (hbracket : c_Δ / C_Γ ≤ C_Δ / c_Γ) :
    ∃ (T : ℕ) (hT : 2 ≤ T)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (θ : ℕ → Ω → LayerParamSpace (fun _ : Fin 1 ↦ 1))
      (η : ℕ → Fin 1 → Ω → ℝ),
      (∃ A : Set Ω, MeasurableSet A ∧ 0 < P A ∧ P A < 1) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ j ω,
        baseStepSize μ₀ t * (c_Δ / C_Γ) ≤ η t j ω ∧
        η t j ω ≤ baseStepSize μ₀ t * (C_Δ / c_Γ)) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ ω j,
        (θ (t + 1) ω).ofLp j = (θ t ω).ofLp j - η t j ω • (pseudoHuberGrad (θ t ω)).ofLp j) ∧
      (∀ t ∈ Finset.Icc 1 T,
        Integrable (fun ω ↦ pseudoHuberObj (θ t ω) -
          pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1))) P) ∧
      (∫ ω, (pseudoHuberObj (θ 1 ω) -
          pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1))) ∂P +
          C₂ * (1 : ℝ) * μ₀ ^ 2 * (1 + Real.log (T : ℝ))) /
        (C₁ * (1 : ℝ) * μ₀ * (c_Δ / C_Γ) * (2 * Real.sqrt (T : ℝ))) <
      (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun s ↦ ∫ ω, (pseudoHuberObj (θ s ω) -
          pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1))) ∂P) := by
  let A : ℝ := 2 * μ₀ * (C_Δ / c_Γ) + 1
  let B : ℝ := C₂ * μ₀ ^ 2
  let D : ℝ := 2 * C₁ * μ₀ * (c_Δ / C_Γ)
  have hA : 0 < A := by positivity
  have hB : 0 ≤ B := by positivity
  have hD : 0 < D := by positivity
  let M : ℝ := (A + 2 * B) / D + 1
  have hM : 0 < M := by positivity
  let T : ℕ := max 2 (Nat.ceil (M ^ 2))
  have hT : 2 ≤ T := le_max_left _ _
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hM_le_sqrtT : M ≤ Real.sqrt (T : ℝ) := by
    have hceil : M ^ 2 ≤ (T : ℝ) :=
      (Nat.le_ceil (M ^ 2)).trans (Nat.cast_le.mpr (le_max_right 2 (Nat.ceil (M ^ 2))))
    exact Real.le_sqrt_of_sq_le hceil
  obtain ⟨θ_det, η_det, hη_det, hstep_det, _, hθ1_val, hinf_det⟩ :=
    not_suboptimality_uniform_in_init_dist hT hμ₀ hcΓ hCΓ hcΔ hCΔ hbracket
  let θ : ℕ → Bool → LayerParamSpace (fun _ : Fin 1 ↦ 1) := fun t _ ↦ θ_det t
  let η : ℕ → Fin 1 → Bool → ℝ := fun t _ _ ↦ η_det t
  refine ⟨T, hT, Bool, inferInstance, boolUniformMeasure, isProbabilityMeasure_boolUniform,
    θ, η, ?_, fun t ht _ _ ↦ hη_det t ht, fun t ht _ j ↦ hstep_det t ht j,
    fun _ _ ↦ boolUniform_integrable _, ?_⟩
  · refine ⟨{true}, measurableSet_singleton true, ?_, ?_⟩
    · simp [boolUniformMeasure, Measure.dirac_apply']
    · simp only [boolUniformMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton true), Set.indicator_singleton, smul_eq_mul]
      norm_num
  · have hlog_le : 1 + Real.log (T : ℝ) ≤ 2 * Real.sqrt (T : ℝ) := by
      have h1 : Real.log (Real.sqrt (T : ℝ)) ≤ Real.sqrt (T : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hsqrtT_pos
      have h2 : Real.log (T : ℝ) = 2 * Real.log (Real.sqrt (T : ℝ)) := by
        have hsq : (Real.sqrt (T : ℝ)) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
        rw [← hsq, Real.log_pow]
        norm_num
      linarith
    have hint_eq : ∀ s : ℕ,
        ∫ ω, (pseudoHuberObj (θ s ω) -
            pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1))) ∂boolUniformMeasure =
          pseudoHuberObj (θ_det s) -
            pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1)) := by
      intro s
      rw [boolUniform_integral]
      dsimp [θ]
      ring
    simp_rw [hint_eq]
    have hnum_le : pseudoHuberObj (θ_det 1) -
        pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1)) +
        C₂ * (1 : ℝ) * μ₀ ^ 2 * (1 + Real.log (T : ℝ)) ≤
        (A + 2 * B) * Real.sqrt (T : ℝ) := by
      have hBmul : C₂ * (1 : ℝ) * μ₀ ^ 2 * (1 + Real.log (T : ℝ)) ≤
          2 * B * Real.sqrt (T : ℝ) := by
        have hEq : C₂ * (1 : ℝ) * μ₀ ^ 2 = B := by dsimp [B]; ring
        rw [hEq]
        nlinarith [mul_le_mul_of_nonneg_left hlog_le hB]
      have hA_eq : (2 * μ₀ * (C_Δ / c_Γ) + 1) * Real.sqrt (T : ℝ) = A * Real.sqrt (T : ℝ) := rfl
      linarith [hθ1_val]
    have hden_eq : C₁ * (1 : ℝ) * μ₀ * (c_Δ / C_Γ) * (2 * Real.sqrt (T : ℝ)) =
        D * Real.sqrt (T : ℝ) := by
      dsimp [D]
      ring
    rw [hden_eq]
    have hden_pos : 0 < D * Real.sqrt (T : ℝ) := mul_pos hD hsqrtT_pos
    have hrhs_le : (pseudoHuberObj (θ_det 1) -
        pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1)) +
        C₂ * (1 : ℝ) * μ₀ ^ 2 * (1 + Real.log (T : ℝ))) / (D * Real.sqrt (T : ℝ)) ≤
        (A + 2 * B) / D := by
      calc
        (pseudoHuberObj (θ_det 1) -
            pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1)) +
            C₂ * (1 : ℝ) * μ₀ ^ 2 * (1 + Real.log (T : ℝ))) / (D * Real.sqrt (T : ℝ))
          ≤ ((A + 2 * B) * Real.sqrt (T : ℝ)) / (D * Real.sqrt (T : ℝ)) :=
              div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ = (A + 2 * B) / D := mul_div_mul_right (A + 2 * B) D hsqrtT_pos.ne'
    have hsqrt_lt : Real.sqrt (T : ℝ) < Real.sqrt ((T : ℝ) + 1) :=
      Real.sqrt_lt_sqrt hT_pos.le (by linarith)
    have hstrict : (A + 2 * B) / D < Real.sqrt ((T : ℝ) + 1) - 1 := by
      dsimp [M] at hM_le_sqrtT
      linarith
    exact lt_of_le_of_lt hrhs_le (lt_of_lt_of_le hstrict hinf_det)

/-! ### Intended-domain joint non-vacuity witness (`min_expected_suboptimality_pl`) -/

private noncomputable def witnessE00 : LayerParamSpace (fun _ : Fin 2 ↦ 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ WithLp.toLp 2 fun k : Fin 2 ↦
    if j = 0 ∧ k = 0 then (1 : ℝ) else 0

private noncomputable def witnessAlpha : ℕ → Fin 2 → ℝ := fun _ j ↦
  adaptiveFractionalOrder 1 (1 / 5) (if j = 0 then 1 else 3 / 2) 2

private noncomputable def witnessG : ℕ → Bool → LayerParamSpace (fun _ : Fin 2 ↦ 2) →
    LayerParamSpace (fun _ : Fin 2 ↦ 2)
  | 0, _, x => x
  | 1, ω, x => x + if ω then (1 / 2 : ℝ) • witnessE00 else -((1 / 2 : ℝ) • witnessE00)
  | _ + 2, _, x => x

private noncomputable def witnessTheta : ℕ → Bool → LayerParamSpace (fun _ : Fin 2 ↦ 2)
  | 0, _ => witnessE00
  | 1, ω =>
      WithLp.toLp 2 fun j : Fin 2 ↦
        (witnessTheta 0 ω).ofLp j - (1 / 10 : ℝ) • (witnessG 0 ω (witnessTheta 0 ω)).ofLp j
  | t + 2, ω =>
      WithLp.toLp 2 fun j : Fin 2 ↦
        (witnessTheta (t + 1) ω).ofLp j -
          effectiveLayerStepSize (baseStepSize (1 / 10 : ℝ) (t + 1)) (witnessAlpha (t + 1) j)
            ‖(witnessTheta (t + 1) ω).ofLp j - (witnessTheta t ω).ofLp j‖ 1 •
              (witnessG (t + 1) ω (witnessTheta (t + 1) ω)).ofLp j

/-- **Intended-Domain Joint Non-Vacuity Witness**: Instantiates the 2-layer, 4-dimensional
parameter space `LayerParamSpace (fun _ : Fin 2 ↦ 2)` over the non-Dirac probability space
`(Bool, boolUniformMeasure)` with the convex, `1`-smooth, `1`-Polyak–Łojasiewicz quadratic
objective $f(\theta) = \frac{1}{2}\|\theta\|^2$, nonzero stochastic gradient noise
(`σ = 1 / 2 > 0`), distinct layerwise 2SED-adapted fractional orders
$\alpha^0 = 9/10 \neq 17/20 = \alpha^1$, and strictly positive expected suboptimality, verifying
unbiasedness, variance and gradient bounds, `IsTwoSedFosgdTrajectory`, `expected_descent_lemma`,
and the conclusion of `min_expected_suboptimality_pl`. -/
theorem exists_nondegenerate_twoSedFosgd_pl_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (f : LayerParamSpace (fun _ : Fin 2 ↦ 2) → ℝ)
      (grad_f : LayerParamSpace (fun _ : Fin 2 ↦ 2) → LayerParamSpace (fun _ : Fin 2 ↦ 2))
      (θ : ℕ → Ω → LayerParamSpace (fun _ : Fin 2 ↦ 2))
      (g : ℕ → Ω → LayerParamSpace (fun _ : Fin 2 ↦ 2) → LayerParamSpace (fun _ : Fin 2 ↦ 2))
      (α : ℕ → Fin 2 → ℝ) (η : ℕ → Fin 2 → Ω → ℝ)
      (μ₀ δ c_Γ C_Γ c_Δ C_Δ G σ μ_pl C₁ C₂ : ℝ) (T : ℕ) (hT : 2 ≤ T),
      (∃ A : Set Ω, MeasurableSet A ∧ 0 < P A ∧ P A < 1) ∧
      0 < μ₀ ∧ 0 < δ ∧ 0 < c_Γ ∧ 0 < C_Γ ∧ 0 < c_Δ ∧ 0 < C_Δ ∧
      0 < G ∧ 0 < σ ∧ 0 < μ_pl ∧ 0 < C₁ ∧ 0 ≤ C₂ ∧
      c_Γ ≤ 2 * C_Δ ∧ (1 : ℝ) * c_Γ ^ 2 ≤ 2 * C_Δ ^ 2 ∧
      C₁ = c_Γ / (2 * C_Δ) ∧ C₂ = (C_Δ ^ 2 / c_Γ ^ 2) * (G ^ 2 + σ ^ 2) ∧
      (∀ t, α t 0 ≠ α t 1 ∧ α t 0 ∈ Set.Ioc (0 : ℝ) 1 ∧ α t 1 ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ω, IsTwoSedFosgdTrajectory (fun t ↦ θ t ω) (fun t ↦ g t ω) α μ₀ δ) ∧
      (∀ t j ω, η t j ω = effectiveLayerStepSize (baseStepSize μ₀ t) (α t j)
        ‖(θ t ω).ofLp j - (θ (t - 1) ω).ofLp j‖ δ) ∧
      ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad 1 f grad_f ∧
      (∀ x, (0 : ℝ) ≤ f x) ∧
      (∀ x, 2 * μ_pl * (f x - 0) ≤ ‖grad_f x‖ ^ 2) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ ω, ‖g t ω (θ t ω)‖ ≤ G + σ) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ j : Fin 2,
        ∫ ω, ((g t ω (θ t ω)).ofLp j - (grad_f (θ t ω)).ofLp j) ∂P = 0) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ j : Fin 2,
        ∫ ω, ‖(g t ω (θ t ω)).ofLp j - (grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P ≤ σ ^ 2) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ j ω,
        baseStepSize μ₀ t * (c_Δ / C_Γ) ≤ η t j ω ∧
        η t j ω ≤ baseStepSize μ₀ t * (C_Δ / c_Γ)) ∧
      (∀ t ∈ Finset.Icc 1 (T + 1), Integrable (fun ω ↦ f (θ t ω)) P) ∧
      (∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖grad_f (θ t ω)‖ ^ 2) P) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ j : Fin 2, Integrable (fun ω ↦ η t j ω *
        inner ℝ ((grad_f (θ t ω)).ofLp j) ((g t ω (θ t ω)).ofLp j)) P) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ j : Fin 2,
        Integrable (fun ω ↦ (η t j ω) ^ 2 * ‖(g t ω (θ t ω)).ofLp j‖ ^ 2) P) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ j : Fin 2,
        Integrable (fun ω ↦ η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2) P) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ j : Fin 2, Integrable (fun ω ↦ (η t j ω) ^ 2) P) ∧
      (∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖g t ω (θ t ω) - grad_f (θ t ω)‖ ^ 2) P) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ j : Fin 2,
        ∫ ω, η t j ω * inner ℝ ((grad_f (θ t ω)).ofLp j) ((g t ω (θ t ω)).ofLp j) ∂P =
          ∫ ω, η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ j : Fin 2,
        ∫ ω, (η t j ω) ^ 2 * ‖(g t ω (θ t ω)).ofLp j‖ ^ 2 ∂P ≤
          ∫ ω, (η t j ω) ^ 2 * (G ^ 2 + σ ^ 2) ∂P) ∧
      (∃ t ∈ Finset.Icc 1 T, ∫ ω, ‖g t ω (θ t ω) - grad_f (θ t ω)‖ ^ 2 ∂P = σ ^ 2) ∧
      (∀ t ∈ Finset.Icc 1 T,
        ∫ ω, f (θ (t + 1) ω) ∂P ≤
          ∫ ω, f (θ t ω) ∂P -
            ∫ ω, ∑ j : Fin 2, η t j ω * C₁ * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P +
            ∫ ω, ∑ j : Fin 2, (η t j ω) ^ 2 * C₂ ∂P) ∧
      0 < (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun s ↦ ∫ ω, (f (θ s ω) - 0) ∂P) ∧
      (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun s ↦ ∫ ω, (f (θ s ω) - 0) ∂P) ≤
        (∫ ω, (f (θ 1 ω) - 0) ∂P +
          C₂ * (2 : ℝ) * (C_Δ / c_Γ) ^ 2 * μ₀ ^ 2 * (1 + Real.log (T : ℝ))) /
          (4 * μ_pl * C₁ * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1)) := by
  let f : LayerParamSpace (fun _ : Fin 2 ↦ 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let grad_f : LayerParamSpace (fun _ : Fin 2 ↦ 2) → LayerParamSpace (fun _ : Fin 2 ↦ 2) :=
    fun x ↦ x
  let e00 := witnessE00
  have he00_norm_sq : ‖e00‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [e00, witnessE00]
  have he00_norm : ‖e00‖ = 1 := by nlinarith [norm_nonneg e00]
  let α := witnessAlpha
  let μ₀ : ℝ := 1 / 10
  let δ : ℝ := 1
  let c_Γ : ℝ := 1 / 2
  let C_Γ : ℝ := 1
  let c_Δ : ℝ := 1
  let C_Δ : ℝ := 3
  let G : ℝ := 2
  let σ : ℝ := 1 / 2
  let μ_pl : ℝ := 1
  let C₁ : ℝ := c_Γ / (2 * C_Δ)
  let C₂ : ℝ := (C_Δ ^ 2 / c_Γ ^ 2) * (G ^ 2 + σ ^ 2)
  let v₀ : LayerParamSpace (fun _ : Fin 2 ↦ 2) := (1 / 2 : ℝ) • e00
  have hv₀_norm : ‖v₀‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he00_norm]
    norm_num
  let g := witnessG
  let θ := witnessTheta
  let η : ℕ → Fin 2 → Bool → ℝ := fun t j ω ↦
    effectiveLayerStepSize (baseStepSize μ₀ t) (α t j)
      ‖(θ t ω).ofLp j - (θ (t - 1) ω).ofLp j‖ δ
  have hα_props : ∀ t j, α t j ∈ Set.Ioc (0 : ℝ) 1 := by
    intro t j
    fin_cases j
    · exact (adaptiveFractionalOrder_mem_Icc (by norm_num) (by norm_num) le_rfl
        (by norm_num) (by norm_num) (by norm_num)).2
    · exact (adaptiveFractionalOrder_mem_Icc (by norm_num) (by norm_num) le_rfl
        (by norm_num) (by norm_num) (by norm_num)).2
  have htraj : ∀ ω, IsTwoSedFosgdTrajectory (fun t ↦ θ t ω) (fun t ↦ g t ω) α μ₀ δ := by
    intro ω
    refine ⟨fun j ↦ rfl, fun t ht j ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rfl
  have hθ1_eq : ∀ ω, θ 1 ω = (9 / 10 : ℝ) • e00 := by
    intro ω
    ext j k
    simp only [θ, witnessTheta, witnessG, witnessE00, e00, PiLp.smul_apply, smul_eq_mul,
      PiLp.sub_apply, WithLp.ofLp_toLp]
    by_cases h : j = 0 ∧ k = 0 <;> simp [h]; norm_num
  have hθ1_norm : ∀ ω, ‖θ 1 ω‖ = 9 / 10 := by
    intro ω
    rw [hθ1_eq ω, norm_smul, Real.norm_of_nonneg (by norm_num), he00_norm]
    norm_num
  have hdiff1 : ∀ ω j, ‖(θ 1 ω).ofLp j - (θ 0 ω).ofLp j‖ ≤ 2 := by
    intro ω j
    have h1 : ‖(θ 1 ω).ofLp j - (θ 0 ω).ofLp j‖ ≤ ‖θ 1 ω - θ 0 ω‖ :=
      PiLp.norm_apply_le (θ 1 ω - θ 0 ω) j
    have hsub : θ 1 ω - θ 0 ω = -(1 / 10 : ℝ) • e00 := by
      rw [hθ1_eq ω]
      ext a b
      simp only [θ, witnessTheta, witnessE00, e00, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.neg_apply, neg_smul]
      by_cases h : a = 0 ∧ b = 0 <;> simp [h]; norm_num
    rw [hsub, norm_smul, he00_norm] at h1
    norm_num at h1
    linarith
  have hbracket : ∀ {t : ℕ} {r : ℝ}, 0 ≤ r → r ≤ 2 → ∀ j,
      baseStepSize μ₀ t * (c_Δ / C_Γ) ≤
        effectiveLayerStepSize (baseStepSize μ₀ t) (α t j) r δ ∧
      effectiveLayerStepSize (baseStepSize μ₀ t) (α t j) r δ ≤
        baseStepSize μ₀ t * (C_Δ / c_Γ) := by
    intro t r hr0 hr2 j
    have hα_mem := hα_props t j
    have hΓ := gamma_two_sub_alpha_bounds hα_mem.1 hα_mem.2
    have hΔ := fractional_offset_power_bounds (r := r) (R_Δ := 2) (δ := δ) (α := α t j)
      (by norm_num) hr0 hr2 hα_mem.1 hα_mem.2
    have hcΔ_le : c_Δ ≤ (r + δ) ^ (1 - α t j) := by
      have : min (1 : ℝ) δ = 1 := by norm_num [δ]
      linarith [hΔ.1]
    have hCΔ_ge : (r + δ) ^ (1 - α t j) ≤ C_Δ := by
      have : max (1 : ℝ) (δ + 2) = 3 := by norm_num [δ]
      linarith [hΔ.2]
    exact effectiveLayerStepSize_mem_Icc (baseStepSize_nonneg (by norm_num) t)
      (by norm_num) hΓ.1 hΓ.2 (by norm_num) hcΔ_le hCΔ_ge
  have hη1_bounds : ∀ j ω,
      baseStepSize μ₀ 1 * (c_Δ / C_Γ) ≤ η 1 j ω ∧
        η 1 j ω ≤ baseStepSize μ₀ 1 * (C_Δ / c_Γ) :=
    fun j ω ↦ hbracket (norm_nonneg _) (hdiff1 ω j) j
  have hη1_const : ∀ j ω, η 1 j ω = η 1 j true := by
    intro j ω
    simp [η, θ, witnessTheta, witnessG]
  have hg1_norm_le : ∀ ω, ‖g 1 ω (θ 1 ω)‖ ≤ 7 / 5 := by
    intro ω
    have h2 : ‖g 1 ω (θ 1 ω)‖ ≤ ‖θ 1 ω‖ + ‖if ω then v₀ else -v₀‖ := by
      simpa [g, witnessG, v₀, e00] using
        norm_add_le (θ 1 ω) (if ω then v₀ else -v₀)
    have hv : ‖if ω then v₀ else -v₀‖ = 1 / 2 := by
      cases ω <;> simp [hv₀_norm]
    linarith [hθ1_norm ω]
  have hg1_le : ∀ ω j, ‖(g 1 ω (θ 1 ω)).ofLp j‖ ≤ 7 / 5 := fun ω j ↦
    (PiLp.norm_apply_le (g 1 ω (θ 1 ω)) j).trans (hg1_norm_le ω)
  have hdiff2 : ∀ ω j, ‖(θ 2 ω).ofLp j - (θ 1 ω).ofLp j‖ ≤ 21 / 25 := by
    intro ω j
    have hrec : (θ 2 ω).ofLp j - (θ 1 ω).ofLp j =
        -(η 1 j ω • (g 1 ω (θ 1 ω)).ofLp j) := by
      have hs := (htraj ω).recurrence 1 le_rfl j
      simp only [Nat.reduceAdd, Nat.sub_self] at hs ⊢
      rw [hs]
      abel
    rw [hrec, norm_neg, norm_smul]
    have hη_nonneg : 0 ≤ η 1 j ω := by
      have h1 := (hη1_bounds j ω).1
      have h2 : 0 ≤ baseStepSize μ₀ 1 * (c_Δ / C_Γ) :=
        mul_nonneg (baseStepSize_nonneg (by norm_num) 1) (by positivity)
      linarith
    rw [Real.norm_of_nonneg hη_nonneg]
    have hη_le : η 1 j ω ≤ 3 / 5 := by
      have h1 := (hη1_bounds j ω).2
      have h2 : baseStepSize μ₀ 1 * (C_Δ / c_Γ) = 3 / 5 := by
        rw [baseStepSize_one]
        norm_num [μ₀, C_Δ, c_Γ]
      linarith
    have hg_le := hg1_le ω j
    nlinarith
  have hη_bounds : ∀ t ∈ Finset.Icc 1 2, ∀ j ω,
      baseStepSize μ₀ t * (c_Δ / C_Γ) ≤ η t j ω ∧
        η t j ω ≤ baseStepSize μ₀ t * (C_Δ / c_Γ) := by
    intro t ht j ω
    have ht' : t = 1 ∨ t = 2 := by
      rw [Finset.mem_Icc] at ht
      omega
    rcases ht' with rfl | rfl
    · exact hη1_bounds j ω
    · exact hbracket (norm_nonneg _) (by linarith [hdiff2 ω j]) j
  have hconvex : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [f, smul_eq_mul]
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hgap : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      rw [show b = 1 - a by linarith]
      ring
    linarith
  have hsmooth : TauCeti.HasLipschitzGrad 1 f grad_f :=
    TauCeti.hasLipschitzGrad_half_norm_sq (E := LayerParamSpace (fun _ : Fin 2 ↦ 2))
  have hg_bound : ∀ t ∈ Finset.Icc 1 2, ∀ ω, ‖g t ω (θ t ω)‖ ≤ G + σ := by
    intro t ht ω
    have ht' : t = 1 ∨ t = 2 := by
      rw [Finset.mem_Icc] at ht
      omega
    rcases ht' with rfl | rfl
    · dsimp [G, σ]; linarith [hg1_norm_le ω]
    · have hsub_sq : ‖θ 2 ω - θ 1 ω‖ ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have h0 : ‖(θ 2 ω - θ 1 ω).ofLp 0‖ ^ 2 ≤ (21 / 25 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hdiff2 ω 0) 2
        have h1 : ‖(θ 2 ω - θ 1 ω).ofLp 1‖ ^ 2 ≤ (21 / 25 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hdiff2 ω 1) 2
        linarith
      have hsub : ‖θ 2 ω - θ 1 ω‖ ≤ 6 / 5 := by nlinarith [norm_nonneg (θ 2 ω - θ 1 ω)]
      have hθ2 : ‖θ 2 ω‖ ≤ 21 / 10 := by
        linarith [norm_le_norm_sub_add (θ 2 ω) (θ 1 ω), hθ1_norm ω]
      simpa [g, witnessG, G, σ] using (by linarith : ‖θ 2 ω‖ ≤ 2 + 1 / 2)
  have hlayer_unbiased : ∀ t ∈ Finset.Icc 1 2, ∀ j : Fin 2,
      ∫ ω, ((g t ω (θ t ω)).ofLp j - (grad_f (θ t ω)).ofLp j) ∂boolUniformMeasure = 0 := by
    intro t ht j
    have ht' : t = 1 ∨ t = 2 := by
      rw [Finset.mem_Icc] at ht
      omega
    rcases ht' with rfl | rfl
    · rw [boolUniform_integral_vec]
      have ht_eq : (g 1 true (θ 1 true)).ofLp j - (grad_f (θ 1 true)).ofLp j = v₀.ofLp j := by
        simp [g, witnessG, grad_f, v₀, e00]
      have hf_eq : (g 1 false (θ 1 false)).ofLp j - (grad_f (θ 1 false)).ofLp j = -(v₀.ofLp j) := by
        simp [g, witnessG, grad_f, v₀, e00]
      rw [ht_eq, hf_eq, smul_neg, add_neg_cancel]
    · simp [g, witnessG, grad_f]
  have hlayer_var : ∀ t ∈ Finset.Icc 1 2, ∀ j : Fin 2,
      ∫ ω, ‖(g t ω (θ t ω)).ofLp j - (grad_f (θ t ω)).ofLp j‖ ^ 2 ∂boolUniformMeasure ≤ σ ^ 2 := by
    intro t ht j
    have ht' : t = 1 ∨ t = 2 := by
      rw [Finset.mem_Icc] at ht
      omega
    rcases ht' with rfl | rfl
    · rw [boolUniform_integral]
      have ht_eq : (g 1 true (θ 1 true)).ofLp j - (grad_f (θ 1 true)).ofLp j = v₀.ofLp j := by
        simp [g, witnessG, grad_f, v₀, e00]
      have hf_eq : (g 1 false (θ 1 false)).ofLp j - (grad_f (θ 1 false)).ofLp j = -(v₀.ofLp j) := by
        simp [g, witnessG, grad_f, v₀, e00]
      have hv_le : ‖v₀.ofLp j‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        have h1 : ‖v₀.ofLp j‖ ≤ 1 / 2 := (PiLp.norm_apply_le v₀ j).trans hv₀_norm.le
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [ht_eq, hf_eq, norm_neg]
      norm_num [σ] at hv_le ⊢
      linarith
    · simp [g, witnessG, grad_f, σ]
  have hunbiased_all : ∀ t ∈ Finset.Icc 1 2, ∀ j : Fin 2,
      ∫ ω, η t j ω * inner ℝ ((grad_f (θ t ω)).ofLp j) ((g t ω (θ t ω)).ofLp j)
          ∂boolUniformMeasure =
        ∫ ω, η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂boolUniformMeasure := by
    intro t ht j
    have ht' : t = 1 ∨ t = 2 := by
      rw [Finset.mem_Icc] at ht
      omega
    rcases ht' with rfl | rfl
    · rw [boolUniform_integral, boolUniform_integral]
      have h1 : inner ℝ ((grad_f (θ 1 true)).ofLp j) ((g 1 true (θ 1 true)).ofLp j) +
          inner ℝ ((grad_f (θ 1 false)).ofLp j) ((g 1 false (θ 1 false)).ofLp j) =
          2 * ‖(grad_f (θ 1 true)).ofLp j‖ ^ 2 := by
        simp only [grad_f, g, witnessG, hθ1_eq true, hθ1_eq false, ↓reduceIte]
        have ha : inner ℝ (((9 / 10 : ℝ) • e00).ofLp j)
            (((9 / 10 : ℝ) • e00 + v₀).ofLp j) =
            ‖((9 / 10 : ℝ) • e00).ofLp j‖ ^ 2 +
              inner ℝ (((9 / 10 : ℝ) • e00).ofLp j) (v₀.ofLp j) := by
          rw [PiLp.add_apply, inner_add_right, real_inner_self_eq_norm_sq]
        have hb : inner ℝ (((9 / 10 : ℝ) • e00).ofLp j)
            (((9 / 10 : ℝ) • e00 - v₀).ofLp j) =
            ‖((9 / 10 : ℝ) • e00).ofLp j‖ ^ 2 -
              inner ℝ (((9 / 10 : ℝ) • e00).ofLp j) (v₀.ofLp j) := by
          rw [PiLp.sub_apply, inner_sub_right, real_inner_self_eq_norm_sq]
        have hsub_eq : (((9 / 10 : ℝ) • e00 + -v₀).ofLp j) =
            (((9 / 10 : ℝ) • e00 - v₀).ofLp j) := by
          ext k; simp [sub_eq_add_neg]
        change inner ℝ (((9 / 10 : ℝ) • e00).ofLp j) (((9 / 10 : ℝ) • e00 + v₀).ofLp j) +
          inner ℝ (((9 / 10 : ℝ) • e00).ofLp j) (((9 / 10 : ℝ) • e00 + -v₀).ofLp j) =
          2 * ‖((9 / 10 : ℝ) • e00).ofLp j‖ ^ 2
        rw [hsub_eq, ha, hb]
        ring
      rw [hη1_const j false, hθ1_eq true, hθ1_eq false]
      have h1' : inner ℝ ((grad_f ((9 / 10 : ℝ) • e00)).ofLp j)
            ((g 1 true ((9 / 10 : ℝ) • e00)).ofLp j) +
          inner ℝ ((grad_f ((9 / 10 : ℝ) • e00)).ofLp j)
            ((g 1 false ((9 / 10 : ℝ) • e00)).ofLp j) =
          2 * ‖(grad_f ((9 / 10 : ℝ) • e00)).ofLp j‖ ^ 2 := by
        simpa [hθ1_eq] using h1
      rw [← mul_add, h1']
      ring
    · refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp [g, witnessG, grad_f]
  have hmoment_all : ∀ t ∈ Finset.Icc 1 2, ∀ j : Fin 2,
      ∫ ω, (η t j ω) ^ 2 * ‖(g t ω (θ t ω)).ofLp j‖ ^ 2 ∂boolUniformMeasure ≤
        ∫ ω, (η t j ω) ^ 2 * (G ^ 2 + σ ^ 2) ∂boolUniformMeasure := by
    intro t ht j
    refine integral_mono (boolUniform_integrable _) (boolUniform_integrable _) fun ω ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have ht' : t = 1 ∨ t = 2 := by
      rw [Finset.mem_Icc] at ht
      omega
    rcases ht' with rfl | rfl
    · have hsq : ‖(g 1 ω (θ 1 ω)).ofLp j‖ ^ 2 ≤ (7 / 5 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hg1_le ω j) 2
      norm_num [G, σ] at hsq ⊢
      linarith
    · have hθ2_le : ‖(θ 2 ω).ofLp j‖ ≤ 2 := by
        have h1 : ‖(θ 2 ω).ofLp j‖ ≤ ‖(θ 2 ω).ofLp j - (θ 1 ω).ofLp j‖ + ‖(θ 1 ω).ofLp j‖ :=
          norm_le_norm_sub_add _ _
        have h2 : ‖(θ 1 ω).ofLp j‖ ≤ 9 / 10 :=
          (PiLp.norm_apply_le (θ 1 ω) j).trans (hθ1_norm ω).le
        linarith [hdiff2 ω j]
      have hsq : ‖(g 2 ω (θ 2 ω)).ofLp j‖ ^ 2 ≤ 2 ^ 2 := by
        simpa [g, witnessG] using pow_le_pow_left₀ (norm_nonneg _) hθ2_le 2
      norm_num [G, σ] at hsq ⊢
      linarith
  have hvar : ∃ t ∈ Finset.Icc 1 2,
      ∫ ω, ‖g t ω (θ t ω) - grad_f (θ t ω)‖ ^ 2 ∂boolUniformMeasure = σ ^ 2 := by
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, ?_⟩
    rw [boolUniform_integral]
    have hdiff_t : ‖g 1 true (θ 1 true) - grad_f (θ 1 true)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      have h1 : g 1 true (θ 1 true) - grad_f (θ 1 true) = v₀ := by
        simp [g, witnessG, grad_f, v₀, e00]
      rw [h1, hv₀_norm]
    have hdiff_f : ‖g 1 false (θ 1 false) - grad_f (θ 1 false)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      have h1 : g 1 false (θ 1 false) - grad_f (θ 1 false) = -v₀ := by
        simp [g, witnessG, grad_f, v₀, e00]
      rw [h1, norm_neg, hv₀_norm]
    rw [hdiff_t, hdiff_f]
    norm_num [σ]
  have hdescent : ∀ t ∈ Finset.Icc 1 2,
      ∫ ω, f (θ (t + 1) ω) ∂boolUniformMeasure ≤
        ∫ ω, f (θ t ω) ∂boolUniformMeasure -
          ∫ ω, ∑ j : Fin 2, η t j ω * C₁ * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2
            ∂boolUniformMeasure +
          ∫ ω, ∑ j : Fin 2, (η t j ω) ^ 2 * C₂ ∂boolUniformMeasure := by
    intro t ht
    have hη_nn : ∀ j ω, 0 ≤ η t j ω := by
      intro j ω
      have h1 := (hη_bounds t ht j ω).1
      have h2 : 0 ≤ baseStepSize μ₀ t * (c_Δ / C_Γ) :=
        mul_nonneg (baseStepSize_nonneg (by norm_num) t) (by positivity)
      linarith
    have hd : ∫ ω, f (θ (t + 1) ω) ∂boolUniformMeasure ≤
        ∫ ω, f (θ t ω) ∂boolUniformMeasure -
          ∫ ω, ∑ j : Fin 2, η t j ω * (c_Γ / (2 * C_Δ)) * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2
            ∂boolUniformMeasure +
          ∫ ω, ∑ j : Fin 2, (η t j ω) ^ 2 * (C_Δ ^ 2 / c_Γ ^ 2) * (G ^ 2 + σ ^ 2)
            ∂boolUniformMeasure := by
      refine expected_descent_lemma (c_Γ := c_Γ) (C_Δ := C_Δ) (G := G) (σ := σ)
        hsmooth (θ t) (θ (t + 1)) (fun ω ↦ g t ω (θ t ω))
        (fun j ω ↦ η t j ω) ?_ hη_nn (by norm_num) (by norm_num) (by norm_num [c_Γ, C_Δ])
        (by norm_num [c_Γ, C_Δ]) (hunbiased_all t ht) (hmoment_all t ht)
        (boolUniform_integrable _) (boolUniform_integrable _)
        (fun _ ↦ boolUniform_integrable _) (fun _ ↦ boolUniform_integrable _)
        (fun _ ↦ boolUniform_integrable _) (fun _ ↦ boolUniform_integrable _)
      intro ω j
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      exact (htraj ω).recurrence t ht1 j
    simpa only [C₁, C₂, mul_assoc] using hd
  have hsubopt_pos : 0 < (Finset.Icc 1 2).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      (fun s ↦ ∫ ω, (f (θ s ω) - 0) ∂boolUniformMeasure) := by
    refine (Finset.lt_inf'_iff (H := (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ :
      (Finset.Icc 1 2).Nonempty))).mpr ?_
    intro s hs
    have hs' : s = 1 ∨ s = 2 := by
      rw [Finset.mem_Icc] at hs
      omega
    rcases hs' with rfl | rfl
    · rw [boolUniform_integral]
      simp only [f, sub_zero, hθ1_norm]
      norm_num
    · have hf2_pos : ∀ ω, (3 / 50 : ℝ) ^ 2 / 2 ≤ f (θ 2 ω) := by
        intro ω
        have h10 : (9 / 10 : ℝ) ≤ ‖(θ 1 ω).ofLp 0‖ := by
          have hcoord : ((θ 1 ω).ofLp 0).ofLp 0 = 9 / 10 := by
            simp [hθ1_eq ω, e00, witnessE00]
          have hle := PiLp.norm_apply_le ((θ 1 ω).ofLp 0) 0
          rw [hcoord, Real.norm_of_nonneg (by norm_num)] at hle
          exact hle
        have h20 : (3 / 50 : ℝ) ≤ ‖(θ 2 ω).ofLp 0‖ := by
          have htri : ‖(θ 1 ω).ofLp 0‖ ≤
              ‖(θ 1 ω).ofLp 0 - (θ 2 ω).ofLp 0‖ + ‖(θ 2 ω).ofLp 0‖ :=
            norm_le_norm_sub_add _ _
          rw [norm_sub_rev] at htri
          linarith [hdiff2 ω 0]
        have h2 : (3 / 50 : ℝ) ≤ ‖θ 2 ω‖ := h20.trans (PiLp.norm_apply_le (θ 2 ω) 0)
        have hsq : (3 / 50 : ℝ) ^ 2 ≤ ‖θ 2 ω‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
        dsimp [f]
        linarith
      rw [boolUniform_integral]
      simp only [sub_zero]
      linarith [hf2_pos true, hf2_pos false]
  have : IsProbabilityMeasure boolUniformMeasure := isProbabilityMeasure_boolUniform
  have hconv_pl := min_expected_suboptimality_pl (f_star := 0) (μ_pl := μ_pl) (C₁ := C₁) (C₂ := C₂)
    (μ₀ := μ₀) (c_Γ := c_Γ) (C_Γ := C_Γ) (c_Δ := c_Δ) (C_Δ := C_Δ) (T := 2)
    θ η le_rfl (by norm_num) (by norm_num [C₁, c_Γ, C_Δ]) (by norm_num [C₂, c_Γ, C_Δ, G, σ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x ↦ by dsimp [f]; positivity)
    (fun x ↦ by dsimp [f, grad_f, μ_pl]; linarith [sq_nonneg ‖x‖])
    (fun t ht j ω ↦ (hη_bounds t ht j ω).1) (fun t ht j ω ↦ (hη_bounds t ht j ω).2)
    (fun _ _ ↦ boolUniform_integrable _) (fun _ _ ↦ boolUniform_integrable _)
    (fun _ _ ↦ boolUniform_integrable _) (fun _ _ ↦ boolUniform_integrable _) hdescent
  refine ⟨Bool, inferInstance, boolUniformMeasure, isProbabilityMeasure_boolUniform,
    f, grad_f, θ, g, α, η, μ₀, δ, c_Γ, C_Γ, c_Δ, C_Δ, G, σ, μ_pl, C₁, C₂, 2, le_rfl,
    ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num [C₁, c_Γ, C_Δ],
    by norm_num [C₂, c_Γ, C_Δ, G, σ], by norm_num [c_Γ, C_Δ], by norm_num [c_Γ, C_Δ],
    rfl, rfl,
    fun t ↦ ⟨by norm_num [α, witnessAlpha, adaptiveFractionalOrder_def],
      hα_props t 0, hα_props t 1⟩,
    htraj, fun t j ω ↦ rfl, hconvex, hsmooth, fun x ↦ by dsimp [f]; positivity,
    fun x ↦ by dsimp [f, grad_f, μ_pl]; linarith [sq_nonneg ‖x‖],
    hg_bound, hlayer_unbiased, hlayer_var, hη_bounds,
    fun _ _ ↦ boolUniform_integrable _, fun _ _ ↦ boolUniform_integrable _,
    fun _ _ _ ↦ boolUniform_integrable _, fun _ _ _ ↦ boolUniform_integrable _,
    fun _ _ _ ↦ boolUniform_integrable _, fun _ _ _ ↦ boolUniform_integrable _,
    fun _ _ ↦ boolUniform_integrable _,
    hunbiased_all, hmoment_all, hvar, hdescent, hsubopt_pos, hconv_pl⟩
  · refine ⟨{true}, measurableSet_singleton true, ?_, ?_⟩
    · simp [boolUniformMeasure, Measure.dirac_apply']
    · simp only [boolUniformMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton true), Set.indicator_singleton, smul_eq_mul]
      norm_num

end Papers.arxiv_2503_13764
