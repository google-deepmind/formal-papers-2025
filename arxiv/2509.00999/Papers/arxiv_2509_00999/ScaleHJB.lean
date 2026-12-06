module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Paweł Stępniak,
   "Pricing American Options Time-Capped by a Drawdown Event", arXiv:2509.00999 (v1),
   https://arxiv.org/abs/2509.00999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00999.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Field

/-!
# Scale Functions, Smooth-Paste Conditions, and HJB Properties

Analytic and algebraic properties of the Black–Scholes $r$-scale functions $W^{(r)}, Z^{(r)}$,
auxiliary drawdown parameters $\lambda, \Delta$, optimal downward stopping barrier $a^*$,
continuation value components $V_1$–$V_8$, and piecewise candidate value function $\hat{V}$ for
Zbigniew Palmowski and Paweł Stępniak, *"Pricing American Options Time-Capped by a Drawdown
Event"* (`arXiv:2509.00999v1`).

## Main declarations

* **Scale function parameters, signs, derivatives, and transforms**:
  `scaleGamma_neg`, `one_sub_scaleGamma_pos`, `scaleConst_pos`,
  `scaleConst_mul_one_sub_scaleGamma`, `scaleW_zero`, `scaleWDeriv_zero`, `scaleZ_zero`,
  `scaleW_pos`, `scaleW_nonneg`, `scaleWDeriv_pos`, `scaleZ_gt_one`, `scaleZ_ge_one`,
  `hasDerivAt_scaleW`, `hasDerivAt_scaleWDeriv`, `hasDerivAt_scaleZ`, `deriv_scaleW_eq`,
  `deriv_scaleWDeriv_eq`, `deriv_scaleZ_eq`, `bsGenerator_scaleW_sub`, `bsGenerator_scaleZ_sub`,
  `scaleZ_eq_one_add_integral`, `integrableOn_exp_mul_scaleW`, `laplace_scaleW`,
  `exp_eq_scaleZ_add_mul_scaleW`, `scaleLambda_gt_one`, `scaleLambda_pos`, `scaleDelta_pos`,
  `exp_sub_scaleDelta_pos`, `scaleLambda_mul_scaleDelta_div`, `optimalBarrier_lt_log`,
  `exp_optimalBarrier_lt`, `exp_neg_scaleLambda_mul_sub`, `strictAntiOn_scaleZ_div_scaleW`.
* **Case-1 and Case-2 HJB, smooth-paste, normal-reflection, and global candidate properties**:
  `valueCase1_eq_linear_comb`, `valueCase1_eq_payoff_add`, `valueCase1_at_optimalBarrier`,
  `hasDerivAt_valueCase1_at_optimalBarrier`, `hasDerivAt_valueCase1_xbar`,
  `bsGenerator_valueCase1_sub`, `payoff_lt_valueCase1`, `valueComp8_at_add`,
  `valueComp8_at_log_add`, `valueComp8_pos`, `valueCase2_at_sub`, `valueCase2_at_log_add`,
  `valueCase2_at_add`, `hasDerivAt_valueCase2_xbar_diag`, `hasDerivAt_valueCase2_xbar_at_add`,
  `bsGenerator_valueCase2_sub`, `payoff_lt_valueCase2`, `contDiff_two_valueCase2`,
  `continuousOn_candidateValue`, `payoff_le_candidateValue`, `candidateValue_le_K`,
  `candidateValue_eq_payoff_iff`.
* **Benchmark parameter ordering**:
  `benchmark_log_95_le_log_100`, `benchmark_log_100_lt_optimalBarrier_add`,
  `benchmark_optimalBarrier_lt_log_95`.

## Source correspondence

* `mainrevisionarxiv.tex` (`arXiv:2509.00999v1`):
  * Equations (6)–(8), (10): `scaleGamma_neg`, `scaleConst_pos`, `optimalBarrier_lt_log`.
  * Equations (27)–(28), (35), (37), (46): `laplace_scaleW`, `scaleZ_eq_one_add_integral`,
    `bsGenerator_scaleW_sub`, `bsGenerator_scaleZ_sub`, `scaleLambda_gt_one`, `scaleDelta_pos`,
    `scaleLambda_mul_scaleDelta_div`.
  * Equations (30)–(34), (38)–(48): `valueCase1_eq_linear_comb`, `valueCase1_at_optimalBarrier`,
    `hasDerivAt_valueCase1_at_optimalBarrier`, `hasDerivAt_valueCase1_xbar`,
    `bsGenerator_valueCase1_sub`, `payoff_lt_valueCase1`.
  * Equations (50)–(58): `valueCase2_at_sub`, `valueCase2_at_add`,
    `hasDerivAt_valueCase2_xbar_diag`, `hasDerivAt_valueCase2_xbar_at_add`,
    `bsGenerator_valueCase2_sub`, `payoff_lt_valueCase2`, `contDiff_two_valueCase2`,
    `continuousOn_candidateValue`, `candidateValue_eq_payoff_iff`.
  * Section 3 (Figure 1 parameters): `benchmark_log_95_le_log_100`,
    `benchmark_log_100_lt_optimalBarrier_add`, `benchmark_optimalBarrier_lt_log_95`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Scale Function Parameters, Signs, Derivatives, and Transforms -/

section ScaleFunctions

/-- The negative characteristic root $\gamma = -2r / \sigma^2$ is strictly negative for $r > 0$
and $\sigma > 0$. -/
lemma scaleGamma_neg {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) : scaleGamma r σ < 0 := by
  rw [scaleGamma_def]; exact neg_lt_zero.mpr (div_pos (by linarith) (sq_pos_of_pos hσ))

/-- For $r > 0$ and $\sigma > 0$, $1 - \gamma > 0$. -/
lemma one_sub_scaleGamma_pos {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) : 0 < 1 - scaleGamma r σ := by
  linarith [scaleGamma_neg hr hσ]

/-- The scale constant $C = 1 / (r + \sigma^2 / 2)$ is strictly positive for $r > 0$ and
$\sigma > 0$. -/
lemma scaleConst_pos {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) : 0 < scaleConst r σ := by
  rw [scaleConst_def]; exact one_div_pos.mpr (by positivity)

/-- Algebraic identity $C (1 - \gamma) = 2 / \sigma^2$. -/
lemma scaleConst_mul_one_sub_scaleGamma {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    scaleConst r σ * (1 - scaleGamma r σ) = 2 / σ ^ 2 := by
  rw [scaleConst_def, scaleGamma_def]; field (disch := positivity)

/-- Evaluation $W^{(r)}(0) = 0$. -/
@[simp]
lemma scaleW_zero (r σ : ℝ) : scaleW r σ 0 = 0 := by simp [scaleW_def]

/-- Evaluation $W^{(r)'}(0) = 2 / \sigma^2$. -/
lemma scaleWDeriv_zero {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) : scaleWDeriv r σ 0 = 2 / σ ^ 2 := by
  rw [scaleWDeriv_def, mul_zero, Real.exp_zero, mul_one]
  exact scaleConst_mul_one_sub_scaleGamma hr hσ

/-- Evaluation $Z^{(r)}(0) = 1$. -/
lemma scaleZ_zero {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) : scaleZ r σ 0 = 1 := by
  rw [scaleZ_def, mul_zero, Real.exp_zero, mul_one]
  exact div_self (one_sub_scaleGamma_pos hr hσ).ne'

/-- Strict positivity $W^{(r)}(y) > 0$ for $y > 0$. -/
lemma scaleW_pos {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) {y : ℝ} (hy : 0 < y) :
    0 < scaleW r σ y := by
  rw [scaleW_def]
  refine mul_pos (scaleConst_pos hr hσ) (sub_pos.mpr (Real.exp_lt_exp.mpr ?_))
  nlinarith [scaleGamma_neg hr hσ]

/-- Nonnegativity $W^{(r)}(y) \ge 0$ for $y \ge 0$. -/
lemma scaleW_nonneg {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ scaleW r σ y := by
  rcases hy.eq_or_lt with rfl | hpos
  · simp [scaleW_zero]
  · exact (scaleW_pos hr hσ hpos).le

private lemma scaleW_ne_zero {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) {y : ℝ} (hy : y ≠ 0) :
    scaleW r σ y ≠ 0 := by
  rw [scaleW_def]
  refine mul_ne_zero (scaleConst_pos hr hσ).ne' (sub_ne_zero.mpr fun heq ↦ ?_)
  exact mul_ne_zero (one_sub_scaleGamma_pos hr hσ).ne' hy
    (by linear_combination Real.exp_injective heq)

/-- Strict positivity $W^{(r)'}(y) > 0$ for $y \ge 0$. -/
lemma scaleWDeriv_pos {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) :
    0 < scaleWDeriv r σ y := by
  rw [scaleWDeriv_def]
  refine mul_pos (scaleConst_pos hr hσ) ?_
  linarith [Real.one_le_exp hy,
    mul_pos (neg_pos.mpr (scaleGamma_neg hr hσ)) (Real.exp_pos (scaleGamma r σ * y))]

private lemma lt_of_hasDerivAt_pos_Ioo {f : ℝ → ℝ} (f' : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 < f' x) : f a < f b := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab hcont hderiv
  have hsub : 0 < f b - f a :=
    (div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp (hslope ▸ hpos ξ hξ)
  linarith

/-- Strict bound $Z^{(r)}(y) > 1$ for $y > 0$. -/
lemma scaleZ_gt_one {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) {y : ℝ} (hy : 0 < y) :
    1 < scaleZ r σ y := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (scaleGamma r σ * u) - scaleGamma r σ * Real.exp u
  let f' : ℝ → ℝ := fun u ↦ scaleGamma r σ * (Real.exp (scaleGamma r σ * u) - Real.exp u)
  have hf_lt : f 0 < f y := by
    refine lt_of_hasDerivAt_pos_Ioo f' hy
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        (continuous_const.mul Real.continuous_exp)).continuousOn)
      (fun u _ ↦ ?_) (fun u hu ↦ mul_pos_of_neg_of_neg (scaleGamma_neg hr hσ)
        (sub_neg.mpr (Real.exp_lt_exp.mpr (by have := hu.1; nlinarith [scaleGamma_neg hr hσ]))))
    have hval : Real.exp (scaleGamma r σ * u) * (scaleGamma r σ * 1) -
        scaleGamma r σ * Real.exp u = f' u := by dsimp only [f']; ring
    exact hval ▸ (((hasDerivAt_id u).const_mul (scaleGamma r σ)).exp).sub
      ((Real.hasDerivAt_exp u).const_mul (scaleGamma r σ))
  rw [scaleZ_def, one_lt_div (one_sub_scaleGamma_pos hr hσ)]
  simpa only [f, mul_zero, Real.exp_zero, mul_one] using hf_lt

/-- Lower bound $Z^{(r)}(y) \ge 1$ for $y \ge 0$. -/
lemma scaleZ_ge_one {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ scaleZ r σ y := by
  rcases hy.eq_or_lt with rfl | hpos
  · exact (scaleZ_zero hr hσ).ge
  · exact (scaleZ_gt_one hr hσ hpos).le

private lemma continuous_scaleW (r σ : ℝ) : Continuous (scaleW r σ) := by
  simp_rw [funext (scaleW_def r σ)]
  exact continuous_const.mul
    (Real.continuous_exp.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

private lemma continuous_scaleZ (r σ : ℝ) : Continuous (scaleZ r σ) := by
  simp_rw [funext (scaleZ_def r σ)]
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
    (continuous_const.mul Real.continuous_exp)).div_const _

/-- Pointwise derivative of $W^{(r)}$ at any $y \in \mathbb{R}$. -/
lemma hasDerivAt_scaleW (r σ y : ℝ) : HasDerivAt (scaleW r σ) (scaleWDeriv r σ y) y := by
  have h1 := ((hasDerivAt_id y).const_mul (scaleGamma r σ)).exp
  have hfn : (fun u ↦ scaleConst r σ * (Real.exp u - Real.exp (scaleGamma r σ * u))) =
      scaleW r σ := funext fun u ↦ (scaleW_def r σ u).symm
  have hd : HasDerivAt (scaleW r σ)
      (scaleConst r σ * (Real.exp y - Real.exp (scaleGamma r σ * y) * (scaleGamma r σ * 1))) y :=
    hfn ▸ ((Real.hasDerivAt_exp y).sub h1).const_mul (scaleConst r σ)
  have hval : scaleConst r σ *
      (Real.exp y - Real.exp (scaleGamma r σ * y) * (scaleGamma r σ * 1)) =
      scaleWDeriv r σ y := by rw [scaleWDeriv_def]; ring
  exact hval ▸ hd

/-- Pointwise derivative of $W^{(r)'}$ at any $y \in \mathbb{R}$. -/
lemma hasDerivAt_scaleWDeriv (r σ y : ℝ) :
    HasDerivAt (scaleWDeriv r σ) (scaleWSecondDeriv r σ y) y := by
  have h1 := (((hasDerivAt_id y).const_mul (scaleGamma r σ)).exp).const_mul (scaleGamma r σ)
  have hfn : (fun u ↦ scaleConst r σ *
      (Real.exp u - scaleGamma r σ * Real.exp (scaleGamma r σ * u))) =
      scaleWDeriv r σ := funext fun u ↦ (scaleWDeriv_def r σ u).symm
  have hd : HasDerivAt (scaleWDeriv r σ)
      (scaleConst r σ *
        (Real.exp y - scaleGamma r σ * (Real.exp (scaleGamma r σ * y) * (scaleGamma r σ * 1)))) y :=
    hfn ▸ ((Real.hasDerivAt_exp y).sub h1).const_mul (scaleConst r σ)
  have hval : scaleConst r σ *
      (Real.exp y - scaleGamma r σ * (Real.exp (scaleGamma r σ * y) * (scaleGamma r σ * 1))) =
      scaleWSecondDeriv r σ y := by rw [scaleWSecondDeriv_def]; ring
  exact hval ▸ hd

/-- Pointwise derivative $Z^{(r)'}(y) = r W^{(r)}(y)$ at any $y \in \mathbb{R}$. -/
lemma hasDerivAt_scaleZ {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (y : ℝ) :
    HasDerivAt (scaleZ r σ) (r * scaleW r σ y) y := by
  have h1 := ((hasDerivAt_id y).const_mul (scaleGamma r σ)).exp
  have h2 := (Real.hasDerivAt_exp y).const_mul (scaleGamma r σ)
  have hfn : (fun u ↦ (Real.exp (scaleGamma r σ * u) - scaleGamma r σ * Real.exp u) /
      (1 - scaleGamma r σ)) = scaleZ r σ := funext fun u ↦ (scaleZ_def r σ u).symm
  have hd : HasDerivAt (scaleZ r σ)
      ((Real.exp (scaleGamma r σ * y) * (scaleGamma r σ * 1) - scaleGamma r σ * Real.exp y) /
        (1 - scaleGamma r σ)) y := hfn ▸ (h1.sub h2).div_const (1 - scaleGamma r σ)
  have hval : (Real.exp (scaleGamma r σ * y) * (scaleGamma r σ * 1) -
      scaleGamma r σ * Real.exp y) / (1 - scaleGamma r σ) = r * scaleW r σ y := by
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    rw [scaleW_def, scaleConst_def, scaleGamma_def]
    generalize Real.exp y = ey, Real.exp (-(2 * r / σ ^ 2) * y) = egy
    field (disch := linarith)
  exact hval ▸ hd

private lemma hasDerivAt_scaleW_comp (r σ : ℝ) {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ scaleW r σ (f t)) (scaleWDeriv r σ (f x) * f') x :=
  (hasDerivAt_scaleW r σ (f x)).comp x hf

private lemma hasDerivAt_scaleWDeriv_comp (r σ : ℝ) {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ scaleWDeriv r σ (f t)) (scaleWSecondDeriv r σ (f x) * f') x :=
  (hasDerivAt_scaleWDeriv r σ (f x)).comp x hf

private lemma hasDerivAt_scaleZ_comp {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ scaleZ r σ (f t)) (r * scaleW r σ (f x) * f') x :=
  (hasDerivAt_scaleZ hr hσ (f x)).comp x hf

/-- Value of `deriv (scaleW r σ) y`. -/
lemma deriv_scaleW_eq (r σ y : ℝ) : deriv (scaleW r σ) y = scaleWDeriv r σ y :=
  (hasDerivAt_scaleW r σ y).deriv

/-- Value of `deriv (scaleWDeriv r σ) y`. -/
lemma deriv_scaleWDeriv_eq (r σ y : ℝ) : deriv (scaleWDeriv r σ) y = scaleWSecondDeriv r σ y :=
  (hasDerivAt_scaleWDeriv r σ y).deriv

/-- Value of `deriv (scaleZ r σ) y`. -/
lemma deriv_scaleZ_eq {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (y : ℝ) :
    deriv (scaleZ r σ) y = r * scaleW r σ y :=
  (hasDerivAt_scaleZ hr hσ y).deriv

/-- The first scale function satisfies $(\mathcal{L} W^{(r)} - r W^{(r)})(y) = 0$. -/
lemma bsGenerator_scaleW_sub {r σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    bsGenerator r σ (scaleW r σ) y - r * scaleW r σ y = 0 := by
  have hd1 : deriv (scaleW r σ) = scaleWDeriv r σ := funext (deriv_scaleW_eq r σ)
  rw [bsGenerator_def, hd1, deriv_scaleWDeriv_eq,
    scaleW_def, scaleWDeriv_def, scaleWSecondDeriv_def, scaleGamma_def]
  generalize Real.exp y = ey, Real.exp (-(2 * r / σ ^ 2) * y) = egy
  field (disch := positivity)

/-- The second scale function satisfies $(\mathcal{L} Z^{(r)} - r Z^{(r)})(y) = 0$. -/
lemma bsGenerator_scaleZ_sub {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (y : ℝ) :
    bsGenerator r σ (scaleZ r σ) y - r * scaleZ r σ y = 0 := by
  have hd1 : deriv (scaleZ r σ) = fun u ↦ r * scaleW r σ u := funext (deriv_scaleZ_eq hr hσ)
  have hd2 : deriv (fun u ↦ r * scaleW r σ u) y = r * scaleWDeriv r σ y :=
    ((hasDerivAt_scaleW r σ y).const_mul r).deriv
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rw [bsGenerator_def, hd1, hd2]; dsimp only
  rw [scaleW_def, scaleWDeriv_def, scaleZ_def, scaleConst_def, scaleGamma_def]
  generalize Real.exp y = ey, Real.exp (-(2 * r / σ ^ 2) * y) = egy
  field (disch := linarith)

/-- Integral representation $Z^{(r)}(y) = 1 + r \int_0^y W^{(r)}(u)\,du$. -/
lemma scaleZ_eq_one_add_integral {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (y : ℝ) :
    scaleZ r σ y = 1 + r * ∫ u in (0 : ℝ)..y, scaleW r σ u := by
  have hint : ∫ u in (0 : ℝ)..y, r * scaleW r σ u = scaleZ r σ y - scaleZ r σ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_scaleZ hr hσ u)
      ((continuous_const.mul (continuous_scaleW r σ)).intervalIntegrable 0 y)
  rw [intervalIntegral.integral_const_mul, scaleZ_zero hr hσ] at hint
  linarith

private lemma exp_neg_mul_scaleW_eq (r σ θ x : ℝ) :
    Real.exp (-θ * x) * scaleW r σ x =
      scaleConst r σ * (Real.exp ((1 - θ) * x) - Real.exp ((scaleGamma r σ - θ) * x)) := by
  have h1 : Real.exp (-θ * x) * Real.exp x = Real.exp ((1 - θ) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-θ * x) * Real.exp (scaleGamma r σ * x) =
      Real.exp ((scaleGamma r σ - θ) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [scaleW_def]
  calc Real.exp (-θ * x) * (scaleConst r σ * (Real.exp x - Real.exp (scaleGamma r σ * x)))
      = scaleConst r σ * (Real.exp (-θ * x) * Real.exp x -
          Real.exp (-θ * x) * Real.exp (scaleGamma r σ * x)) := by ring
    _ = scaleConst r σ * (Real.exp ((1 - θ) * x) - Real.exp ((scaleGamma r σ - θ) * x)) := by
        rw [h1, h2]

/-- Integrability of $x \mapsto e^{-\theta x} W^{(r)}(x)$ on $(0, \infty)$ for $\theta > 1$. -/
lemma integrableOn_exp_mul_scaleW {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) {θ : ℝ} (hθ : 1 < θ) :
    IntegrableOn (fun x ↦ Real.exp (-θ * x) * scaleW r σ x) (Set.Ioi 0) := by
  have h1 : 1 - θ < 0 := sub_neg.mpr hθ
  have h2 : scaleGamma r σ - θ < 0 :=
    sub_neg.mpr ((scaleGamma_neg hr hσ).trans (zero_lt_one.trans hθ))
  rw [show (fun x ↦ Real.exp (-θ * x) * scaleW r σ x) = _ from
    funext (exp_neg_mul_scaleW_eq r σ θ)]
  exact ((integrableOn_exp_mul_Ioi h1 0).sub (integrableOn_exp_mul_Ioi h2 0)).const_mul _

/-- Laplace transform $\int_0^\infty e^{-\theta x} W^{(r)}(x)\,dx =
\frac{1}{(r - \sigma^2 / 2)\theta + \sigma^2 \theta^2 / 2 - r}$ for $\theta > 1$. -/
lemma laplace_scaleW {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) {θ : ℝ} (hθ : 1 < θ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-θ * x) * scaleW r σ x =
      1 / ((r - σ ^ 2 / 2) * θ + (σ ^ 2 * θ ^ 2) / 2 - r) := by
  have h1 : 1 - θ < 0 := sub_neg.mpr hθ
  have h2 : scaleGamma r σ - θ < 0 :=
    sub_neg.mpr ((scaleGamma_neg hr hσ).trans (zero_lt_one.trans hθ))
  rw [show (fun x ↦ Real.exp (-θ * x) * scaleW r σ x) = _ from
    funext (exp_neg_mul_scaleW_eq r σ θ), MeasureTheory.integral_const_mul,
    integral_sub (integrableOn_exp_mul_Ioi h1 0) (integrableOn_exp_mul_Ioi h2 0),
    integral_exp_mul_Ioi h1 0, integral_exp_mul_Ioi h2 0]
  simp only [mul_zero, Real.exp_zero]
  have h1' : 1 - θ ≠ 0 := h1.ne
  have h2' : scaleGamma r σ - θ ≠ 0 := h2.ne
  have hstep : scaleConst r σ * (-1 / (1 - θ) - -1 / (scaleGamma r σ - θ)) =
      (scaleConst r σ * (1 - scaleGamma r σ)) / ((θ - 1) * (θ - scaleGamma r σ)) := by
    field (disch := linarith)
  rw [hstep, scaleConst_mul_one_sub_scaleGamma hr hσ, scaleGamma_def]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hden1 : (r - σ ^ 2 / 2) * θ + (σ ^ 2 * θ ^ 2) / 2 - r ≠ 0 := by
    rw [show (r - σ ^ 2 / 2) * θ + (σ ^ 2 * θ ^ 2) / 2 - r =
      (θ - 1) * ((σ ^ 2 / 2) * θ + r) by ring]
    exact mul_ne_zero (sub_pos.mpr hθ).ne' (by positivity)
  have hden2 : (θ - 1) * (θ - -(2 * r / σ ^ 2)) ≠ 0 := by
    rw [← scaleGamma_def]
    exact mul_ne_zero (sub_pos.mpr hθ).ne'
      (sub_pos.mpr ((scaleGamma_neg hr hσ).trans (zero_lt_one.trans hθ))).ne'
  have hden3 : θ * (2 * r - σ ^ 2 + σ ^ 2 * θ) - 2 * r ≠ 0 := by
    rw [show θ * (2 * r - σ ^ 2 + σ ^ 2 * θ) - 2 * r = (θ - 1) * (σ ^ 2 * θ + 2 * r) by ring]
    exact mul_ne_zero (sub_pos.mpr hθ).ne' (by positivity)
  field (disch := first | assumption | nlinarith)

/-- Exponential decomposition $e^y = Z^{(r)}(y) + \frac{\sigma^2}{2} W^{(r)}(y)$. -/
lemma exp_eq_scaleZ_add_mul_scaleW {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (y : ℝ) :
    Real.exp y = scaleZ r σ y + (σ ^ 2 / 2) * scaleW r σ y := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rw [scaleZ_def, scaleW_def, scaleConst_def, scaleGamma_def]
  generalize Real.exp y = ey, Real.exp (-(2 * r / σ ^ 2) * y) = egy
  field (disch := linarith)

private lemma scaleWDeriv_sub_scaleW {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (y : ℝ) :
    scaleWDeriv r σ y - scaleW r σ y = (2 / σ ^ 2) * Real.exp (scaleGamma r σ * y) := by
  rw [scaleWDeriv_def, scaleW_def, ← scaleConst_mul_one_sub_scaleGamma hr hσ]; ring

/-- The ratio $\lambda(c, r) = W^{(r)'}(c) / W^{(r)}(c)$ satisfies $\lambda(c, r) > 1$ for
$c > 0$. -/
lemma scaleLambda_gt_one {r σ c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) :
    1 < scaleLambda r σ c := by
  rw [scaleLambda_def, one_lt_div (scaleW_pos hr hσ hc)]
  have hdiff := scaleWDeriv_sub_scaleW hr hσ c
  have hpos : 0 < (2 / σ ^ 2) * Real.exp (scaleGamma r σ * c) :=
    mul_pos (div_pos two_pos (sq_pos_of_pos hσ)) (Real.exp_pos _)
  linarith

/-- Strict positivity $\lambda(c, r) > 0$ for $c > 0$. -/
lemma scaleLambda_pos {r σ c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) :
    0 < scaleLambda r σ c := zero_lt_one.trans (scaleLambda_gt_one hr hσ hc)

private lemma scaleDelta_eq {r σ c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) :
    scaleDelta r σ c = (2 / σ ^ 2) * Real.exp ((1 + scaleGamma r σ) * c) / scaleWDeriv r σ c := by
  have hWd_ne : scaleWDeriv r σ c ≠ 0 := (scaleWDeriv_pos hr hσ hc.le).ne'
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hC : scaleConst r σ * (1 - scaleGamma r σ) = 2 / σ ^ 2 :=
    scaleConst_mul_one_sub_scaleGamma hr hσ
  have hexp : Real.exp ((1 + scaleGamma r σ) * c) =
      Real.exp c * Real.exp (scaleGamma r σ * c) := by rw [add_mul, one_mul, Real.exp_add]
  have hwronsk : scaleWDeriv r σ c ^ 2 - scaleW r σ c * scaleWSecondDeriv r σ c =
      (scaleConst r σ * (1 - scaleGamma r σ)) ^ 2 * Real.exp ((1 + scaleGamma r σ) * c) := by
    rw [scaleW_def, scaleWDeriv_def, scaleWSecondDeriv_def, hexp]; ring
  rw [scaleDelta_def, scaleLambda_def, inv_div]
  have hsub : scaleWDeriv r σ c - scaleW r σ c / scaleWDeriv r σ c * scaleWSecondDeriv r σ c =
      (scaleWDeriv r σ c ^ 2 - scaleW r σ c * scaleWSecondDeriv r σ c) / scaleWDeriv r σ c := by
    field (disch := assumption)
  rw [hsub, hwronsk, hC]; field (disch := assumption)

/-- Strict positivity $\Delta(c, r) > 0$ for $c > 0$. -/
lemma scaleDelta_pos {r σ c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) :
    0 < scaleDelta r σ c := by
  rw [scaleDelta_eq hr hσ hc]
  exact div_pos (mul_pos (div_pos two_pos (sq_pos_of_pos hσ)) (Real.exp_pos _))
    (scaleWDeriv_pos hr hσ hc.le)

private lemma exp_one_sub_gamma_pos {r σ u : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hu : 0 < u) :
    0 < Real.exp ((1 - scaleGamma r σ) * u) - scaleGamma r σ -
      (1 - scaleGamma r σ) * Real.exp u := by
  let t : ℝ := 1 - scaleGamma r σ
  have ht : 1 < t := by dsimp only [t]; linarith [scaleGamma_neg hr hσ]
  let g : ℝ → ℝ := fun s ↦ Real.exp (t * s) - scaleGamma r σ - t * Real.exp s
  let g' : ℝ → ℝ := fun s ↦ t * (Real.exp (t * s) - Real.exp s)
  have hg_lt : g 0 < g u := by
    refine lt_of_hasDerivAt_pos_Ioo g' hu
      ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).sub
        (continuous_const.mul Real.continuous_exp)).continuousOn)
      (fun s _ ↦ ?_) (fun s hs ↦ ?_)
    · have h1 := ((hasDerivAt_id s).const_mul t).exp
      have h2 := (Real.hasDerivAt_exp s).const_mul t
      have hval : Real.exp (t * s) * (t * 1) - t * Real.exp s = g' s := by dsimp only [g']; ring
      exact hval ▸ (h1.sub_const (scaleGamma r σ)).sub h2
    · have hs_pos : 0 < s := hs.1
      exact mul_pos (zero_lt_one.trans ht) (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
  have hg0 : g 0 = 0 := by simp only [g, t, mul_zero, Real.exp_zero, mul_one]; ring
  simpa only [g, t, hg0] using hg_lt

private lemma scaleDelta_lt_one {r σ c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) :
    scaleDelta r σ c < 1 := by
  rw [scaleDelta_eq hr hσ hc, div_lt_one (scaleWDeriv_pos hr hσ hc.le),
    ← scaleConst_mul_one_sub_scaleGamma hr hσ, scaleWDeriv_def, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (scaleConst_pos hr hσ)
  have hpos := exp_one_sub_gamma_pos hr hσ hc
  have hexp1 : Real.exp ((1 + scaleGamma r σ) * c) =
      Real.exp c * Real.exp (scaleGamma r σ * c) := by rw [add_mul, one_mul, Real.exp_add]
  have hexp2 : Real.exp c =
      Real.exp ((1 - scaleGamma r σ) * c) * Real.exp (scaleGamma r σ * c) := by
    rw [← Real.exp_add]; congr 1; ring
  have heq : (Real.exp c - scaleGamma r σ * Real.exp (scaleGamma r σ * c)) -
      (1 - scaleGamma r σ) * Real.exp ((1 + scaleGamma r σ) * c) =
      Real.exp (scaleGamma r σ * c) *
        (Real.exp ((1 - scaleGamma r σ) * c) - scaleGamma r σ -
          (1 - scaleGamma r σ) * Real.exp c) := by rw [hexp1, hexp2]; ring
  linarith [mul_pos (Real.exp_pos (scaleGamma r σ * c)) hpos]

private lemma exp_sub_scaleDelta_eq {r σ c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) :
    Real.exp c - scaleDelta r σ c = Real.exp c / scaleLambda r σ c := by
  have hC_ne : scaleConst r σ ≠ 0 := (scaleConst_pos hr hσ).ne'
  have hdiff_ne : Real.exp c - scaleGamma r σ * Real.exp (scaleGamma r σ * c) ≠ 0 := by
    intro h0
    exact (scaleWDeriv_pos hr hσ hc.le).ne'
      (by rw [scaleWDeriv_def]; exact mul_eq_zero_of_right _ h0)
  have hexp : Real.exp ((1 + scaleGamma r σ) * c) =
      Real.exp c * Real.exp (scaleGamma r σ * c) := by rw [add_mul, one_mul, Real.exp_add]
  rw [scaleDelta_eq hr hσ hc, scaleLambda_def, ← scaleConst_mul_one_sub_scaleGamma hr hσ,
    scaleW_def, scaleWDeriv_def, hexp]
  generalize Real.exp c = ec, Real.exp (scaleGamma r σ * c) = egc at hdiff_ne ⊢
  field (disch := assumption)

/-- Strict positivity $e^c - \Delta(c, r) > 0$ for $c > 0$. -/
lemma exp_sub_scaleDelta_pos {r σ c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) :
    0 < Real.exp c - scaleDelta r σ c := by
  rw [exp_sub_scaleDelta_eq hr hσ hc]
  exact div_pos (Real.exp_pos c) (scaleLambda_pos hr hσ hc)

/-- Identity $\frac{\lambda(c, r)\Delta(c, r)}{1 - \lambda(c, r)} = -e^c$. -/
lemma scaleLambda_mul_scaleDelta_div {r σ c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) :
    scaleLambda r σ c * scaleDelta r σ c / (1 - scaleLambda r σ c) = -Real.exp c := by
  have hlam_ne : scaleLambda r σ c ≠ 0 := (scaleLambda_pos hr hσ hc).ne'
  have h1lam : 1 - scaleLambda r σ c ≠ 0 := sub_ne_zero.mpr (scaleLambda_gt_one hr hσ hc).ne
  have hmul : scaleLambda r σ c * (Real.exp c - scaleDelta r σ c) = Real.exp c := by
    rw [exp_sub_scaleDelta_eq hr hσ hc, mul_div_cancel₀ _ hlam_ne]
  rw [div_eq_iff h1lam]; linarith

private lemma optimalBarrier_ratio_bounds {r σ c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) :
    0 < (scaleGamma r σ * (Real.exp (scaleGamma r σ * c) - Real.exp c)) /
        ((1 - scaleGamma r σ) * Real.exp c) ∧
      (scaleGamma r σ * (Real.exp (scaleGamma r σ * c) - Real.exp c)) /
        ((1 - scaleGamma r σ) * Real.exp c) < 1 := by
  have hγ : scaleGamma r σ < 0 := scaleGamma_neg hr hσ
  have hexp_lt : Real.exp (scaleGamma r σ * c) < Real.exp c := Real.exp_lt_exp.mpr (by nlinarith)
  have hden_pos : 0 < (1 - scaleGamma r σ) * Real.exp c :=
    mul_pos (one_sub_scaleGamma_pos hr hσ) (Real.exp_pos c)
  refine ⟨div_pos (mul_pos_of_neg_of_neg hγ (sub_neg.mpr hexp_lt)) hden_pos,
    (div_lt_one hden_pos).mpr ?_⟩
  linarith [mul_neg_of_neg_of_pos hγ (Real.exp_pos (scaleGamma r σ * c)), Real.exp_pos c]

/-- Exponential identity for the optimal barrier $e^{a^*}$. -/
lemma exp_optimalBarrier_eq {r σ K c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    Real.exp (optimalBarrier r σ K c) =
      K * ((scaleGamma r σ * (Real.exp (scaleGamma r σ * c) - Real.exp c)) /
        ((1 - scaleGamma r σ) * Real.exp c)) ^
        (scaleW r σ c / scaleWDeriv r σ c) := by
  rw [optimalBarrier_def]
  exact Real.exp_log (mul_pos hK (Real.rpow_pos_of_pos (optimalBarrier_ratio_bounds hr hσ hc).1 _))

/-- Strict upper bound $e^{a^*} < K$ on the optimal asset-price barrier. -/
lemma exp_optimalBarrier_lt {r σ K c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    Real.exp (optimalBarrier r σ K c) < K := by
  rw [exp_optimalBarrier_eq hr hσ hK hc]
  obtain ⟨hr_pos, hr_lt⟩ := optimalBarrier_ratio_bounds hr hσ hc
  have hrpow : ((scaleGamma r σ * (Real.exp (scaleGamma r σ * c) - Real.exp c)) /
      ((1 - scaleGamma r σ) * Real.exp c)) ^ (scaleW r σ c / scaleWDeriv r σ c) < 1 :=
    Real.rpow_lt_one hr_pos.le hr_lt (div_pos (scaleW_pos hr hσ hc) (scaleWDeriv_pos hr hσ hc.le))
  nlinarith

/-- Strict upper bound $a^* < \log K$ on the optimal log-price barrier. -/
lemma optimalBarrier_lt_log {r σ K c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    optimalBarrier r σ K c < Real.log K := by
  refine Real.exp_lt_exp.mp ?_
  rw [Real.exp_log hK]
  exact exp_optimalBarrier_lt hr hσ hK hc

/-- Identity
$e^{-\lambda(c, r)(\log K - a^*)} = \frac{\gamma(e^{\gamma c} - e^c)}{(1 - \gamma)e^c}$. -/
lemma exp_neg_scaleLambda_mul_sub {r σ K c : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    Real.exp (-scaleLambda r σ c * (Real.log K - optimalBarrier r σ K c)) =
      (scaleGamma r σ * (Real.exp (scaleGamma r σ * c) - Real.exp c)) /
        ((1 - scaleGamma r σ) * Real.exp c) := by
  obtain ⟨hr_pos, _⟩ := optimalBarrier_ratio_bounds hr hσ hc
  let ratio : ℝ := (scaleGamma r σ * (Real.exp (scaleGamma r σ * c) - Real.exp c)) /
    ((1 - scaleGamma r σ) * Real.exp c)
  let p : ℝ := scaleW r σ c / scaleWDeriv r σ c
  have hlog : optimalBarrier r σ K c = Real.log K + p * Real.log ratio := by
    rw [optimalBarrier_def, Real.log_mul hK.ne' (Real.rpow_pos_of_pos hr_pos p).ne',
      Real.log_rpow hr_pos p]
  have hprod : scaleLambda r σ c * p = 1 := by
    dsimp only [p]; rw [scaleLambda_def]
    have hW : scaleW r σ c ≠ 0 := (scaleW_pos hr hσ hc).ne'
    have hWd : scaleWDeriv r σ c ≠ 0 := (scaleWDeriv_pos hr hσ hc.le).ne'
    field (disch := assumption)
  have hexp_arg : -scaleLambda r σ c * (Real.log K - optimalBarrier r σ K c) = Real.log ratio := by
    rw [hlog]
    calc -scaleLambda r σ c * (Real.log K - (Real.log K + p * Real.log ratio))
        = (scaleLambda r σ c * p) * Real.log ratio := by ring
      _ = Real.log ratio := by rw [hprod, one_mul]
  rw [hexp_arg, Real.exp_log hr_pos]

private lemma r_mul_scaleW_sq_sub_scaleZ_mul_scaleWDeriv {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (y : ℝ) :
    r * scaleW r σ y ^ 2 - scaleZ r σ y * scaleWDeriv r σ y =
      -scaleConst r σ * (1 - scaleGamma r σ) * Real.exp ((1 + scaleGamma r σ) * y) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hexp : Real.exp ((1 + scaleGamma r σ) * y) =
      Real.exp y * Real.exp (scaleGamma r σ * y) := by rw [add_mul, one_mul, Real.exp_add]
  rw [scaleW_def, scaleWDeriv_def, scaleZ_def, hexp, scaleConst_def, scaleGamma_def]
  generalize Real.exp y = ey, Real.exp (-(2 * r / σ ^ 2) * y) = egy
  field (disch := linarith)

/-- Strict monotonicity (decreasing) of $y \mapsto Z^{(r)}(y) / W^{(r)}(y)$ on $(0, \infty)$. -/
lemma strictAntiOn_scaleZ_div_scaleW {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    StrictAntiOn (fun y ↦ scaleZ r σ y / scaleW r σ y) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun y hy ↦ ?_
  · exact (continuous_scaleZ r σ).continuousOn.div (continuous_scaleW r σ).continuousOn
      fun u hu ↦ (scaleW_pos hr hσ hu).ne'
  · rw [interior_Ioi] at hy
    have hW_pos : 0 < scaleW r σ y := scaleW_pos hr hσ hy
    have hd : HasDerivAt (fun u ↦ scaleZ r σ u / scaleW r σ u)
        ((r * scaleW r σ y * scaleW r σ y - scaleZ r σ y * scaleWDeriv r σ y) /
          scaleW r σ y ^ 2) y :=
      (hasDerivAt_scaleZ hr hσ y).div (hasDerivAt_scaleW r σ y) hW_pos.ne'
    rw [hd.deriv]
    have hnum : r * scaleW r σ y * scaleW r σ y - scaleZ r σ y * scaleWDeriv r σ y =
        -scaleConst r σ * (1 - scaleGamma r σ) * Real.exp ((1 + scaleGamma r σ) * y) := by
      have h := r_mul_scaleW_sq_sub_scaleZ_mul_scaleWDeriv hr hσ y
      linarith [show r * scaleW r σ y ^ 2 = r * scaleW r σ y * scaleW r σ y by ring]
    rw [hnum]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hW_pos)
    linarith [mul_pos (mul_pos (scaleConst_pos hr hσ) (one_sub_scaleGamma_pos hr hσ))
      (Real.exp_pos ((1 + scaleGamma r σ) * y))]

private lemma scaleZ_sub_one_div_scaleW_le {r σ y c : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (hy : 0 < y) (hyc : y ≤ c) :
    (scaleZ r σ y - 1) / scaleW r σ y ≤ (scaleZ r σ c - 1) / scaleW r σ c := by
  rcases hyc.eq_or_lt with rfl | hlt
  · exact le_rfl
  · refine (lt_of_hasDerivAt_pos_Ioo
      (fun u ↦ (r * scaleW r σ u * scaleW r σ u - (scaleZ r σ u - 1) * scaleWDeriv r σ u) /
        scaleW r σ u ^ 2) hlt
      (((continuous_scaleZ r σ).sub continuous_const).continuousOn.div
        (continuous_scaleW r σ).continuousOn fun u hu ↦ (scaleW_pos hr hσ (hy.trans_le hu.1)).ne')
      (fun u hu ↦ ((hasDerivAt_scaleZ hr hσ u).sub_const 1).div (hasDerivAt_scaleW r σ u)
        (scaleW_pos hr hσ (hy.trans hu.1)).ne')
      (fun u hu ↦ ?_)).le
    have hu_pos : 0 < u := hy.trans hu.1
    have h1 := r_mul_scaleW_sq_sub_scaleZ_mul_scaleWDeriv hr hσ u
    have hexp1 : Real.exp ((1 + scaleGamma r σ) * u) =
        Real.exp u * Real.exp (scaleGamma r σ * u) := by rw [add_mul, one_mul, Real.exp_add]
    have hexp2 : Real.exp u =
        Real.exp ((1 - scaleGamma r σ) * u) * Real.exp (scaleGamma r σ * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hnum_eq : r * scaleW r σ u * scaleW r σ u - (scaleZ r σ u - 1) * scaleWDeriv r σ u =
        scaleConst r σ * Real.exp (scaleGamma r σ * u) *
          (Real.exp ((1 - scaleGamma r σ) * u) - scaleGamma r σ -
            (1 - scaleGamma r σ) * Real.exp u) := by
      calc r * scaleW r σ u * scaleW r σ u - (scaleZ r σ u - 1) * scaleWDeriv r σ u
          = (r * scaleW r σ u ^ 2 - scaleZ r σ u * scaleWDeriv r σ u) + scaleWDeriv r σ u := by ring
        _ = -scaleConst r σ * (1 - scaleGamma r σ) * Real.exp ((1 + scaleGamma r σ) * u) +
              scaleWDeriv r σ u := by rw [h1]
        _ = scaleConst r σ * Real.exp (scaleGamma r σ * u) *
              (Real.exp ((1 - scaleGamma r σ) * u) - scaleGamma r σ -
                (1 - scaleGamma r σ) * Real.exp u) := by
            rw [scaleWDeriv_def, hexp1, hexp2]; ring
    rw [hnum_eq]
    exact div_pos (mul_pos (mul_pos (scaleConst_pos hr hσ) (Real.exp_pos _))
      (exp_one_sub_gamma_pos hr hσ hu_pos)) (sq_pos_of_pos (scaleW_pos hr hσ hu_pos))

end ScaleFunctions

/-! ### 2. Case-1 and Case-2 Continuation Formulas and HJB Properties -/

section ContinuationAndHJB

private lemma valueComp5_sub_mul_scaleZ_div_scaleW {r σ K c : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    (valueComp5 r σ K c - (K - Real.exp (optimalBarrier r σ K c)) * scaleZ r σ c) /
      scaleW r σ c = -(σ ^ 2 / 2) * Real.exp (optimalBarrier r σ K c) := by
  have h1lam : 1 - scaleLambda r σ c ≠ 0 := sub_ne_zero.mpr (scaleLambda_gt_one hr hσ hc).ne
  have hlam_ne : scaleLambda r σ c ≠ 0 := (scaleLambda_pos hr hσ hc).ne'
  have hW_ne : scaleW r σ c ≠ 0 := (scaleW_pos hr hσ hc).ne'
  have hWd_ne : scaleWDeriv r σ c ≠ 0 := (scaleWDeriv_pos hr hσ hc.le).ne'
  have hC : scaleConst r σ * (1 - scaleGamma r σ) = 2 / σ ^ 2 :=
    scaleConst_mul_one_sub_scaleGamma hr hσ
  have hld : scaleLambda r σ c * scaleDelta r σ c / (1 - scaleLambda r σ c) = -Real.exp c :=
    scaleLambda_mul_scaleDelta_div hr hσ hc
  have hdel_eq : scaleDelta r σ c = Real.exp c - Real.exp c / scaleLambda r σ c := by
    have h := exp_sub_scaleDelta_eq hr hσ hc; linarith
  have hexp_sub : Real.exp (-scaleLambda r σ c * (Real.log K - optimalBarrier r σ K c)) =
      (scaleGamma r σ * (Real.exp (scaleGamma r σ * c) - Real.exp c)) /
        ((1 - scaleGamma r σ) * Real.exp c) := exp_neg_scaleLambda_mul_sub hr hσ hK hc
  have hdel_div : scaleDelta r σ c / (1 - scaleLambda r σ c) = -Real.exp c / scaleLambda r σ c := by
    field_simp [h1lam, hlam_ne] at hld ⊢; linarith
  have hv5 : valueComp5 r σ K c = scaleDelta r σ c * K -
      K * (scaleDelta r σ c / (1 - scaleLambda r σ c)) *
        Real.exp (-scaleLambda r σ c * (Real.log K - optimalBarrier r σ K c)) +
      (scaleLambda r σ c * scaleDelta r σ c / (1 - scaleLambda r σ c)) *
        Real.exp (optimalBarrier r σ K c) := by rw [valueComp5_def]; ring
  rw [hv5, hdel_div, hexp_sub, hld, hdel_eq]
  have hexp_c : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hC_ne : scaleConst r σ ≠ 0 := (scaleConst_pos hr hσ).ne'
  have h1g : 1 - scaleGamma r σ ≠ 0 := (one_sub_scaleGamma_pos hr hσ).ne'
  have hdiff_ne : Real.exp c - Real.exp (scaleGamma r σ * c) ≠ 0 := by
    intro h0; exact hW_ne (by rw [scaleW_def]; exact mul_eq_zero_of_right _ h0)
  have hnum_ne : Real.exp c - scaleGamma r σ * Real.exp (scaleGamma r σ * c) ≠ 0 := by
    intro h0; exact hWd_ne (by rw [scaleWDeriv_def]; exact mul_eq_zero_of_right _ h0)
  have hC_eq : scaleConst r σ = 2 / (σ ^ 2 * (1 - scaleGamma r σ)) := by
    field_simp [h1g, hσ2] at hC ⊢; linarith
  rw [scaleLambda_def, scaleWDeriv_def, scaleW_def, mul_div_mul_left _ _ hC_ne,
    scaleZ_def, hC_eq]
  generalize Real.exp c = ec, Real.exp (scaleGamma r σ * c) = egc,
    Real.exp (optimalBarrier r σ K c) = ea, scaleGamma r σ = γ at *
  field (disch := assumption)

/-- Linear combination representation of `valueCase1` in terms of $Z^{(r)}$ and $W^{(r)}$. -/
lemma valueCase1_eq_linear_comb {r σ K c x xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxbar : xbar ≠ optimalBarrier r σ K c) :
    valueCase1 r σ K c x xbar =
      (K - Real.exp (optimalBarrier r σ K c)) * scaleZ r σ (x - optimalBarrier r σ K c) -
        (σ ^ 2 / 2) * Real.exp (optimalBarrier r σ K c) *
          scaleW r σ (x - optimalBarrier r σ K c) := by
  let a : ℝ := optimalBarrier r σ K c
  have hWxbar : scaleW r σ (xbar - a) ≠ 0 := scaleW_ne_zero hr hσ (sub_ne_zero.mpr hxbar)
  have hWc : scaleW r σ c ≠ 0 := (scaleW_pos hr hσ hc).ne'
  have hcollapse : valueCase1 r σ K c x xbar = (K - Real.exp a) * scaleZ r σ (x - a) +
      ((valueComp5 r σ K c - (K - Real.exp a) * scaleZ r σ c) / scaleW r σ c) *
        scaleW r σ (x - a) := by
    rw [valueCase1_def, valueComp1_def, valueComp2_def, valueComp3_def, valueComp4_def]
    dsimp only [a]
    generalize scaleW r σ (xbar - optimalBarrier r σ K c) = w1, scaleW r σ c = w2 at hWxbar hWc ⊢
    field (disch := assumption)
  rw [hcollapse, valueComp5_sub_mul_scaleZ_div_scaleW hr hσ hK hc]
  dsimp only [a]; ring

/-- Payoff-plus-excess representation of `valueCase1`. -/
lemma valueCase1_eq_payoff_add {r σ K c x xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxbar : xbar ≠ optimalBarrier r σ K c) :
    valueCase1 r σ K c x xbar =
      (K - Real.exp x) + K * (scaleZ r σ (x - optimalBarrier r σ K c) - 1) := by
  let a : ℝ := optimalBarrier r σ K c
  rw [valueCase1_eq_linear_comb hr hσ hK hc hxbar]
  have hexp_x : Real.exp x = Real.exp a * Real.exp (x - a) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_x, exp_eq_scaleZ_add_mul_scaleW hr hσ (x - a)]
  dsimp only [a]; ring

/-- Continuous pasting of `valueCase1` at the optimal barrier $x = a^*$. -/
lemma valueCase1_at_optimalBarrier {r σ K c xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxbar : xbar ≠ optimalBarrier r σ K c) :
    valueCase1 r σ K c (optimalBarrier r σ K c) xbar = K - Real.exp (optimalBarrier r σ K c) := by
  rw [valueCase1_eq_linear_comb hr hσ hK hc hxbar, sub_self, scaleZ_zero hr hσ, scaleW_zero]; ring

/-- Smooth-paste condition $\frac{\partial V}{\partial x}(a^*, \overline{x}) = -e^{a^*}$ for
`valueCase1`. -/
lemma hasDerivAt_valueCase1_at_optimalBarrier {r σ K c xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxbar : xbar ≠ optimalBarrier r σ K c) :
    HasDerivAt (fun x ↦ valueCase1 r σ K c x xbar)
      (-Real.exp (optimalBarrier r σ K c)) (optimalBarrier r σ K c) := by
  let a : ℝ := optimalBarrier r σ K c
  rw [show (fun x ↦ valueCase1 r σ K c x xbar) = fun x ↦
      (K - Real.exp a) * scaleZ r σ (x - a) - (σ ^ 2 / 2) * Real.exp a * scaleW r σ (x - a) from
    funext fun x ↦ valueCase1_eq_linear_comb hr hσ hK hc hxbar]
  have hshift : HasDerivAt (fun x ↦ x - a) 1 a := (hasDerivAt_id a).sub_const a
  have hd := ((hasDerivAt_scaleZ_comp hr hσ hshift).const_mul (K - Real.exp a)).sub
    ((hasDerivAt_scaleW_comp r σ hshift).const_mul ((σ ^ 2 / 2) * Real.exp a))
  have hval : (K - Real.exp a) * (r * scaleW r σ (a - a) * 1) -
      (σ ^ 2 / 2) * Real.exp a * (scaleWDeriv r σ (a - a) * 1) = -Real.exp a := by
    rw [sub_self, scaleW_zero, scaleWDeriv_zero hr hσ]; field (disch := positivity)
  exact hval ▸ hd

/-- Normal-reflection condition $\frac{\partial V}{\partial \overline{x}}(x, \overline{x}) = 0$
for `valueCase1`. -/
lemma hasDerivAt_valueCase1_xbar {r σ K c x xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxbar : xbar ≠ optimalBarrier r σ K c) :
    HasDerivAt (fun m ↦ valueCase1 r σ K c x m) 0 xbar := by
  let a : ℝ := optimalBarrier r σ K c
  refine (hasDerivAt_const xbar ((K - Real.exp a) * scaleZ r σ (x - a) -
    (σ ^ 2 / 2) * Real.exp a * scaleW r σ (x - a))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hxbar] with m hm
  exact valueCase1_eq_linear_comb hr hσ hK hc hm

private lemma bsGenerator_linear_comb_shift {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (A B d x : ℝ) :
    bsGenerator r σ (fun u ↦ A * scaleZ r σ (u + d) + B * scaleW r σ (u + d)) x -
      r * (A * scaleZ r σ (x + d) + B * scaleW r σ (x + d)) = 0 := by
  let f : ℝ → ℝ := fun u ↦ A * scaleZ r σ (u + d) + B * scaleW r σ (u + d)
  let f₁ : ℝ → ℝ := fun u ↦ A * (r * scaleW r σ (u + d) * 1) + B * (scaleWDeriv r σ (u + d) * 1)
  let f₂ : ℝ :=
    A * (r * (scaleWDeriv r σ (x + d) * 1) * 1) + B * (scaleWSecondDeriv r σ (x + d) * 1 * 1)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (f₁ u) u := fun u ↦ by
    have hs : HasDerivAt (fun t ↦ t + d) 1 u := (hasDerivAt_id u).add_const d
    exact ((hasDerivAt_scaleZ_comp hr hσ hs).const_mul A).add
      ((hasDerivAt_scaleW_comp r σ hs).const_mul B)
  have hf₁_deriv : HasDerivAt f₁ f₂ x := by
    have hs : HasDerivAt (fun t ↦ t + d) 1 x := (hasDerivAt_id x).add_const d
    exact ((((hasDerivAt_scaleW_comp r σ hs).const_mul r).mul_const 1).const_mul A).add
      (((hasDerivAt_scaleWDeriv_comp r σ hs).mul_const 1).const_mul B)
  have hd1 : deriv f = f₁ := funext fun u ↦ (hf_deriv u).deriv
  have hd2 : deriv f₁ x = f₂ := hf₁_deriv.deriv
  have hgenZ := bsGenerator_scaleZ_sub hr hσ (x + d)
  have hgenW := bsGenerator_scaleW_sub (r := r) hσ (x + d)
  have hdZ : deriv (scaleZ r σ) = fun u ↦ r * scaleW r σ u := funext (deriv_scaleZ_eq hr hσ)
  have hdZ2 : deriv (fun u ↦ r * scaleW r σ u) (x + d) = r * scaleWDeriv r σ (x + d) :=
    ((hasDerivAt_scaleW r σ (x + d)).const_mul r).deriv
  have hdW : deriv (scaleW r σ) = scaleWDeriv r σ := funext (deriv_scaleW_eq r σ)
  rw [bsGenerator_def, hdZ, hdZ2] at hgenZ; dsimp only at hgenZ
  rw [bsGenerator_def, hdW, deriv_scaleWDeriv_eq] at hgenW
  rw [bsGenerator_def]
  rw [hd1, hd2]; dsimp only [f, f₁, f₂]
  linear_combination A * hgenZ + B * hgenW

/-- The Case-1 continuation function satisfies the Black–Scholes HJB equation
$(\mathcal{L} V - r V)(x, \overline{x}) = 0$. -/
lemma bsGenerator_valueCase1_sub {r σ K c x xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxbar : xbar ≠ optimalBarrier r σ K c) :
    bsGenerator r σ (fun u ↦ valueCase1 r σ K c u xbar) x -
      r * valueCase1 r σ K c x xbar = 0 := by
  let a : ℝ := optimalBarrier r σ K c
  have heq : (fun u ↦ valueCase1 r σ K c u xbar) =
      fun u ↦ (K - Real.exp a) * scaleZ r σ (u + (-a)) +
        (-(σ ^ 2 / 2) * Real.exp a) * scaleW r σ (u + (-a)) := by
    ext u; rw [valueCase1_eq_linear_comb hr hσ hK hc hxbar, ← sub_eq_add_neg]; dsimp only [a]; ring
  rw [heq]
  have hval := bsGenerator_linear_comb_shift hr hσ
    (K - Real.exp a) (-(σ ^ 2 / 2) * Real.exp a) (-a) x
  have hx := congrFun heq x
  rwa [← hx] at hval

/-- Evaluation $V_8(a^* + c) = V_5$. -/
lemma valueComp8_at_add {r σ K c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) :
    valueComp8 r σ K c (optimalBarrier r σ K c + c) = valueComp5 r σ K c := by
  have h1lam : 1 - scaleLambda r σ c ≠ 0 := sub_ne_zero.mpr (scaleLambda_gt_one hr hσ hc).ne
  have hld : scaleLambda r σ c * scaleDelta r σ c / (1 - scaleLambda r σ c) = -Real.exp c :=
    scaleLambda_mul_scaleDelta_div hr hσ hc
  have hld' : scaleLambda r σ c * scaleDelta r σ c = -Real.exp c * (1 - scaleLambda r σ c) :=
    (div_eq_iff h1lam).mp hld
  have hcoeff : Real.exp c - scaleDelta r σ c = -(scaleDelta r σ c / (1 - scaleLambda r σ c)) := by
    rw [← neg_div, eq_div_iff h1lam]; linear_combination hld'
  have hv5 : valueComp5 r σ K c = scaleDelta r σ c * K -
      (scaleDelta r σ c / (1 - scaleLambda r σ c)) * K *
        Real.exp (-scaleLambda r σ c * (Real.log K - optimalBarrier r σ K c)) +
      (scaleLambda r σ c * scaleDelta r σ c / (1 - scaleLambda r σ c)) *
        Real.exp (optimalBarrier r σ K c) := by rw [valueComp5_def]; dsimp only; ring
  rw [valueComp8_def]; dsimp only
  rw [show scaleLambda r σ c * (optimalBarrier r σ K c + c - Real.log K - c) =
    -scaleLambda r σ c * (Real.log K - optimalBarrier r σ K c) by ring,
    Real.exp_add, hv5, hld, hcoeff]; ring

/-- Evaluation $V_8(\log K + c) = 0$. -/
lemma valueComp8_at_log_add {K : ℝ} (hK : 0 < K) (r σ c : ℝ) :
    valueComp8 r σ K c (Real.log K + c) = 0 := by
  rw [valueComp8_def]; dsimp only
  rw [show Real.log K + c - Real.log K - c = 0 by ring, mul_zero, Real.exp_zero, Real.exp_add,
    Real.exp_log hK]; ring

private lemma hasDerivAt_valueComp8 (r σ K c m : ℝ) :
    HasDerivAt (valueComp8 r σ K c)
      (-Real.exp m +
        K * (scaleLambda r σ c * (Real.exp c - scaleDelta r σ c)) *
          Real.exp (scaleLambda r σ c * (m - Real.log K - c))) m := by
  have h1 : HasDerivAt (fun u ↦ scaleDelta r σ c * K - Real.exp u) (0 - Real.exp m) m :=
    (hasDerivAt_const m (scaleDelta r σ c * K)).sub (Real.hasDerivAt_exp m)
  have harg : HasDerivAt (fun u ↦ scaleLambda r σ c * (u - Real.log K - c))
      (scaleLambda r σ c * 1) m :=
    (((hasDerivAt_id m).sub_const (Real.log K)).sub_const c).const_mul (scaleLambda r σ c)
  have hd : HasDerivAt (valueComp8 r σ K c)
      ((0 - Real.exp m) +
        K * (Real.exp (scaleLambda r σ c * (m - Real.log K - c)) * (scaleLambda r σ c * 1)) *
          (Real.exp c - scaleDelta r σ c)) m := by
    simp_rw [funext (valueComp8_def r σ K c)]
    exact h1.add (((harg.exp).const_mul K).mul_const (Real.exp c - scaleDelta r σ c))
  have hval : (0 - Real.exp m) +
      K * (Real.exp (scaleLambda r σ c * (m - Real.log K - c)) * (scaleLambda r σ c * 1)) *
        (Real.exp c - scaleDelta r σ c) =
      -Real.exp m + K * (scaleLambda r σ c * (Real.exp c - scaleDelta r σ c)) *
        Real.exp (scaleLambda r σ c * (m - Real.log K - c)) := by ring
  exact hval ▸ hd

/-- Strict positivity $V_8(\overline{x}) > 0$ for $\overline{x} < \log K + c$. -/
lemma valueComp8_pos {r σ K c xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) (hxbar : xbar < Real.log K + c) :
    0 < valueComp8 r σ K c xbar := by
  let lam : ℝ := scaleLambda r σ c
  let del : ℝ := scaleDelta r σ c
  have hlam_gt : 1 < lam := scaleLambda_gt_one hr hσ hc
  have hld_prod : lam * (Real.exp c - del) = Real.exp c := by
    rw [exp_sub_scaleDelta_eq hr hσ hc, mul_div_cancel₀ _ (scaleLambda_pos hr hσ hc).ne']
  have hanti : StrictAntiOn (valueComp8 r σ K c) (Iic (Real.log K + c)) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic _) ?_ fun m hm ↦ ?_
    · refine Continuous.continuousOn ?_
      simp_rw [funext (valueComp8_def r σ K c)]
      exact (continuous_const.sub Real.continuous_exp).add
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_id.sub continuous_const).sub continuous_const)))).mul
          continuous_const)
    · rw [interior_Iic, mem_Iio] at hm
      rw [(hasDerivAt_valueComp8 r σ K c m).deriv]
      dsimp only [lam, del] at hld_prod ⊢
      rw [hld_prod]
      let u : ℝ := m - Real.log K - c
      have hu : u < 0 := by dsimp only [u]; linarith
      have hexp_m : Real.exp m = K * Real.exp c * Real.exp u := by
        rw [show m = Real.log K + c + u by dsimp only [u]; ring,
          Real.exp_add, Real.exp_add, Real.exp_log hK]
      rw [hexp_m]
      have hexp_lt : Real.exp (lam * u) < Real.exp u := Real.exp_lt_exp.mpr (by nlinarith)
      have hpos : 0 < K * Real.exp c := mul_pos hK (Real.exp_pos c)
      dsimp only [u] at hexp_lt; nlinarith
  rw [← valueComp8_at_log_add hK r σ c]
  exact hanti (mem_Iic.mpr hxbar.le) (mem_Iic.mpr le_rfl) hxbar

private lemma valueComp8_le_K {r σ K c xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) (hxbar : xbar ≤ Real.log K + c) :
    valueComp8 r σ K c xbar ≤ K := by
  let lam : ℝ := scaleLambda r σ c
  let del : ℝ := scaleDelta r σ c
  have hlam_gt : 1 < lam := scaleLambda_gt_one hr hσ hc
  have hdel_lt : del < 1 := scaleDelta_lt_one hr hσ hc
  let u : ℝ := xbar - Real.log K - c
  have hu : u ≤ 0 := by dsimp only [u]; linarith
  have hexp_sub : Real.exp c - del = Real.exp c / lam := exp_sub_scaleDelta_eq hr hσ hc
  have hexp_xbar : Real.exp xbar = K * Real.exp c * Real.exp u := by
    rw [show xbar = Real.log K + c + u by dsimp only [u]; ring,
      Real.exp_add, Real.exp_add, Real.exp_log hK]
  have hexp_lu : Real.exp (lam * u) / lam ≤ Real.exp u :=
    (div_le_self (Real.exp_pos _).le hlam_gt.le).trans (Real.exp_le_exp.mpr (by nlinarith))
  rw [valueComp8_def]; dsimp only [lam, del, u] at hexp_sub hexp_xbar hexp_lu ⊢
  rw [hexp_sub, hexp_xbar]
  have hterm : K * Real.exp (scaleLambda r σ c * (xbar - Real.log K - c)) *
      (Real.exp c / scaleLambda r σ c) ≤ K * Real.exp c * Real.exp (xbar - Real.log K - c) := by
    rw [show K * Real.exp (scaleLambda r σ c * (xbar - Real.log K - c)) *
        (Real.exp c / scaleLambda r σ c) =
        K * Real.exp c * (Real.exp (scaleLambda r σ c * (xbar - Real.log K - c)) /
          scaleLambda r σ c) by ring]
    exact mul_le_mul_of_nonneg_left hexp_lu (mul_pos hK (Real.exp_pos c)).le
  nlinarith

/-- Strict dominance of `valueCase1` over the immediate put payoff in the Case-1 continuation
region. -/
lemma payoff_lt_valueCase1 {r σ K c x xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (ha : optimalBarrier r σ K c < x) (hxx : x ≤ xbar)
    (hxc : xbar < optimalBarrier r σ K c + c) :
    max (K - Real.exp x) 0 < valueCase1 r σ K c x xbar := by
  let a : ℝ := optimalBarrier r σ K c
  have hxbar_ne : xbar ≠ a := (ha.trans_le hxx).ne'
  have hgt_payoff : K - Real.exp x < valueCase1 r σ K c x xbar := by
    rw [valueCase1_eq_payoff_add hr hσ hK hc hxbar_ne]
    nlinarith [scaleZ_gt_one hr hσ (sub_pos.mpr ha)]
  have hgt_zero : 0 < valueCase1 r σ K c x xbar := by
    rw [valueCase1_eq_linear_comb hr hσ hK hc hxbar_ne]
    have hy_pos : 0 < x - a := sub_pos.mpr ha
    have hW_pos : 0 < scaleW r σ (x - a) := scaleW_pos hr hσ hy_pos
    have hWc_pos : 0 < scaleW r σ c := scaleW_pos hr hσ hc
    have hratio : scaleZ r σ c / scaleW r σ c < scaleZ r σ (x - a) / scaleW r σ (x - a) :=
      strictAntiOn_scaleZ_div_scaleW hr hσ hy_pos hc (by dsimp only [a]; linarith)
    have hv5_eq : (K - Real.exp a) * (scaleZ r σ c / scaleW r σ c) -
        (σ ^ 2 / 2) * Real.exp a = valueComp5 r σ K c / scaleW r σ c := by
      have h := valueComp5_sub_mul_scaleZ_div_scaleW hr hσ hK hc
      field_simp [hWc_pos.ne'] at h ⊢; linarith
    have hv5_pos : 0 < valueComp5 r σ K c := by
      rw [← valueComp8_at_add hr hσ hc]
      exact valueComp8_pos hr hσ hK hc (by linarith [optimalBarrier_lt_log hr hσ hK hc])
    have hKa_pos : 0 < K - Real.exp a := sub_pos.mpr (exp_optimalBarrier_lt hr hσ hK hc)
    have hbracket : 0 < (K - Real.exp a) * (scaleZ r σ (x - a) / scaleW r σ (x - a)) -
        (σ ^ 2 / 2) * Real.exp a :=
      (div_pos hv5_pos hWc_pos).trans (by rw [← hv5_eq]; nlinarith)
    have hmul : (K - Real.exp a) * scaleZ r σ (x - a) -
        (σ ^ 2 / 2) * Real.exp a * scaleW r σ (x - a) =
        scaleW r σ (x - a) * ((K - Real.exp a) * (scaleZ r σ (x - a) / scaleW r σ (x - a)) -
          (σ ^ 2 / 2) * Real.exp a) := by field_simp [hW_pos.ne']
    rw [hmul]; exact mul_pos hW_pos hbracket
  exact max_lt hgt_payoff hgt_zero

/-- Continuous pasting of `valueCase2` at the drawdown boundary $x = \overline{x} - c$. -/
lemma valueCase2_at_sub {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (K c xbar : ℝ) :
    valueCase2 r σ K c (xbar - c) xbar = K - Real.exp (xbar - c) := by
  have harg : (xbar - c) + c - xbar = 0 := by ring
  rw [valueCase2_def, valueComp6_def, valueComp7_def, harg, scaleZ_zero hr hσ, scaleW_zero]; ring

/-- Vanishing of `valueCase2` along $\overline{x} = \log K + c$. -/
lemma valueCase2_at_log_add {K : ℝ} (hK : 0 < K) (r σ c x : ℝ) :
    valueCase2 r σ K c x (Real.log K + c) = 0 := by
  rw [valueCase2_def, valueComp6_def, valueComp7_def, valueComp8_at_log_add hK,
    show Real.log K + c - c = Real.log K by ring, Real.exp_log hK]; ring

/-- Continuous pasting of `valueCase2` and `valueCase1` along $\overline{x} = a^* + c$. -/
lemma valueCase2_at_add {r σ c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) (K x : ℝ) :
    valueCase2 r σ K c x (optimalBarrier r σ K c + c) =
      valueCase1 r σ K c x (optimalBarrier r σ K c + c) := by
  have hWc : scaleW r σ c ≠ 0 := (scaleW_pos hr hσ hc).ne'
  rw [valueCase2_def, valueComp6_def, valueComp7_def, valueComp8_at_add hr hσ hc,
    valueCase1_def, valueComp1_def, valueComp2_def, valueComp3_def, valueComp4_def]
  dsimp only
  rw [show x + c - (optimalBarrier r σ K c + c) = x - optimalBarrier r σ K c by ring,
    show optimalBarrier r σ K c + c - c = optimalBarrier r σ K c by ring,
    show optimalBarrier r σ K c + c - optimalBarrier r σ K c = c by ring]
  field (disch := assumption)

private lemma hasDerivAt_valueCase2_xbar {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) {c : ℝ}
    (hc : 0 < c) (K x m : ℝ) :
    HasDerivAt (fun u ↦ valueCase2 r σ K c x u)
      ((-Real.exp (m - c)) *
          (scaleZ r σ (x + c - m) - (scaleZ r σ c / scaleW r σ c) * scaleW r σ (x + c - m)) +
        (K - Real.exp (m - c)) *
          (-(r * scaleW r σ (x + c - m)) +
            (scaleZ r σ c / scaleW r σ c) * scaleWDeriv r σ (x + c - m)) +
        ((-scaleWDeriv r σ (x + c - m) / scaleW r σ c) * valueComp8 r σ K c m +
          (scaleW r σ (x + c - m) / scaleW r σ c) *
            (-Real.exp m +
              K * Real.exp c * Real.exp (scaleLambda r σ c * (m - Real.log K - c))))) m := by
  have hld_prod : scaleLambda r σ c * (Real.exp c - scaleDelta r σ c) = Real.exp c := by
    rw [exp_sub_scaleDelta_eq hr hσ hc, mul_div_cancel₀ _ (scaleLambda_pos hr hσ hc).ne']
  have hm_sub : HasDerivAt (fun u ↦ x + c - u) (0 - 1) m :=
    (hasDerivAt_const m (x + c)).sub (hasDerivAt_id m)
  have hZ_m := hasDerivAt_scaleZ_comp hr hσ hm_sub
  have hW_m := hasDerivAt_scaleW_comp r σ hm_sub
  have hK_m : HasDerivAt (fun u ↦ K - Real.exp (u - c)) (0 - Real.exp (m - c) * 1) m :=
    (hasDerivAt_const m K).sub ((hasDerivAt_id m).sub_const c).exp
  have h6 := hK_m.mul (hZ_m.sub (hW_m.const_mul (scaleZ r σ c / scaleW r σ c)))
  have h7 := hW_m.div_const (scaleW r σ c)
  have htot := h6.add (h7.mul (hasDerivAt_valueComp8 r σ K c m))
  have hval : ((0 - Real.exp (m - c) * 1) *
          (scaleZ r σ (x + c - m) - (scaleZ r σ c / scaleW r σ c) * scaleW r σ (x + c - m)) +
        (K - Real.exp (m - c)) *
          (r * scaleW r σ (x + c - m) * (0 - 1) -
            (scaleZ r σ c / scaleW r σ c) * (scaleWDeriv r σ (x + c - m) * (0 - 1)))) +
       ((scaleWDeriv r σ (x + c - m) * (0 - 1) / scaleW r σ c) * valueComp8 r σ K c m +
        (scaleW r σ (x + c - m) / scaleW r σ c) *
          (-Real.exp m +
            K * (scaleLambda r σ c * (Real.exp c - scaleDelta r σ c)) *
              Real.exp (scaleLambda r σ c * (m - Real.log K - c)))) =
      (-Real.exp (m - c)) *
          (scaleZ r σ (x + c - m) - (scaleZ r σ c / scaleW r σ c) * scaleW r σ (x + c - m)) +
        (K - Real.exp (m - c)) *
          (-(r * scaleW r σ (x + c - m)) +
            (scaleZ r σ c / scaleW r σ c) * scaleWDeriv r σ (x + c - m)) +
        ((-scaleWDeriv r σ (x + c - m) / scaleW r σ c) * valueComp8 r σ K c m +
          (scaleW r σ (x + c - m) / scaleW r σ c) *
            (-Real.exp m +
              K * Real.exp c * Real.exp (scaleLambda r σ c * (m - Real.log K - c)))) := by
    rw [hld_prod]; ring
  simp_rw [valueCase2_def, valueComp6_def, valueComp7_def]
  exact hval ▸ htot

/-- Normal-reflection condition $\frac{\partial V}{\partial \overline{x}}(x, \overline{x}) = 0$
along the diagonal $x = \overline{x}$ for `valueCase2`. -/
lemma hasDerivAt_valueCase2_xbar_diag {r σ c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c)
    (K x : ℝ) :
    HasDerivAt (fun m ↦ valueCase2 r σ K c x m) 0 x := by
  have hW_ne : scaleW r σ c ≠ 0 := (scaleW_pos hr hσ hc).ne'
  have h1lam : 1 - scaleLambda r σ c ≠ 0 := sub_ne_zero.mpr (scaleLambda_gt_one hr hσ hc).ne
  have hld_prod : scaleLambda r σ c * (Real.exp c - scaleDelta r σ c) = Real.exp c := by
    rw [exp_sub_scaleDelta_eq hr hσ hc, mul_div_cancel₀ _ (scaleLambda_pos hr hσ hc).ne']
  have hld' : scaleLambda r σ c * scaleDelta r σ c = -Real.exp c * (1 - scaleLambda r σ c) :=
    (div_eq_iff h1lam).mp (scaleLambda_mul_scaleDelta_div hr hσ hc)
  have hbracket : r * scaleW r σ c ^ 2 - scaleZ r σ c * scaleWDeriv r σ c +
      (scaleWDeriv r σ c - scaleW r σ c) * Real.exp c = 0 := by
    rw [r_mul_scaleW_sq_sub_scaleZ_mul_scaleWDeriv hr hσ c, scaleWDeriv_sub_scaleW hr hσ c,
      ← scaleConst_mul_one_sub_scaleGamma hr hσ, add_mul, one_mul, Real.exp_add]; ring
  have hbracket' : r * scaleW r σ c - scaleZ r σ c * scaleLambda r σ c +
      (scaleLambda r σ c - 1) * Real.exp c = 0 := by
    apply mul_right_cancel₀ hW_ne
    have hlam_w : scaleLambda r σ c * scaleW r σ c = scaleWDeriv r σ c := by
      rw [scaleLambda_def, div_mul_cancel₀ _ hW_ne]
    calc (r * scaleW r σ c - scaleZ r σ c * scaleLambda r σ c +
            (scaleLambda r σ c - 1) * Real.exp c) * scaleW r σ c
        = r * scaleW r σ c ^ 2 - scaleZ r σ c * (scaleLambda r σ c * scaleW r σ c) +
            (scaleLambda r σ c * scaleW r σ c - scaleW r σ c) * Real.exp c := by ring
      _ = 0 * scaleW r σ c := by rw [hlam_w, hbracket]; ring
  have hexp_xc : Real.exp (x - c) * Real.exp c = Real.exp x := by
    rw [← Real.exp_add, sub_add_cancel]
  have hd := hasDerivAt_valueCase2_xbar hr hσ hc K x x
  have hval : (-Real.exp (x - c)) *
          (scaleZ r σ (x + c - x) - (scaleZ r σ c / scaleW r σ c) * scaleW r σ (x + c - x)) +
        (K - Real.exp (x - c)) *
          (-(r * scaleW r σ (x + c - x)) +
            (scaleZ r σ c / scaleW r σ c) * scaleWDeriv r σ (x + c - x)) +
        ((-scaleWDeriv r σ (x + c - x) / scaleW r σ c) * valueComp8 r σ K c x +
          (scaleW r σ (x + c - x) / scaleW r σ c) *
            (-Real.exp x +
              K * Real.exp c * Real.exp (scaleLambda r σ c * (x - Real.log K - c)))) = 0 := by
    rw [show x + c - x = c by ring, valueComp8_def]; dsimp only
    rw [div_mul_cancel₀ _ hW_ne, div_mul_eq_mul_div, mul_div_assoc, ← scaleLambda_def, neg_div,
      ← scaleLambda_def, div_self hW_ne]
    generalize Real.exp (scaleLambda r σ c * (x - Real.log K - c)) = el at *
    generalize scaleW r σ c = wc, scaleZ r σ c = zc,
      scaleLambda r σ c = l, scaleDelta r σ c = d at hld_prod hld' hbracket' ⊢
    have h1 : l * d + Real.exp c * (1 - l) = 0 := by linarith
    have h2 : l * (Real.exp c - d) - Real.exp c = 0 := by linarith
    have h3 : Real.exp (x - c) * Real.exp c - Real.exp x = 0 := sub_eq_zero.mpr hexp_xc
    linear_combination -(K - Real.exp (x - c)) * hbracket' - K * h1 - K * el * h2 - (l - 1) * h3
  exact hval ▸ hd

/-- Smooth gluing condition $\frac{\partial V}{\partial \overline{x}}(x, a^* + c) = 0$ across
$\overline{x} = a^* + c$. -/
lemma hasDerivAt_valueCase2_xbar_at_add {r σ K c : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) (x : ℝ) :
    HasDerivAt (fun m ↦ valueCase2 r σ K c x m) 0 (optimalBarrier r σ K c + c) := by
  let a : ℝ := optimalBarrier r σ K c
  let m₀ : ℝ := a + c
  have hW_ne : scaleW r σ c ≠ 0 := (scaleW_pos hr hσ hc).ne'
  have hexp_c : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hv5 : valueComp5 r σ K c - (K - Real.exp a) * scaleZ r σ c =
      -(σ ^ 2 / 2) * Real.exp a * scaleW r σ c :=
    (div_eq_iff hW_ne).mp (valueComp5_sub_mul_scaleZ_div_scaleW hr hσ hK hc)
  have hexp_lam : K * Real.exp c * Real.exp (scaleLambda r σ c * (m₀ - Real.log K - c)) =
      K * (r * scaleW r σ c) := by
    rw [show scaleLambda r σ c * (m₀ - Real.log K - c) =
      -scaleLambda r σ c * (Real.log K - a) by dsimp only [m₀]; ring,
      exp_neg_scaleLambda_mul_sub hr hσ hK hc, scaleW_def, scaleConst_def, scaleGamma_def]
    generalize Real.exp c = ec, Real.exp (-(2 * r / σ ^ 2) * c) = egc at hexp_c ⊢
    field (disch := first | assumption | linarith)
  have hW_id : (σ ^ 2 / 2) * scaleWDeriv r σ (x - a) - scaleZ r σ (x - a) +
      scaleW r σ (x - a) * (scaleZ r σ c - Real.exp c) / scaleW r σ c +
      r * scaleW r σ (x - a) = 0 := by
    have hdiff_ne : Real.exp c - Real.exp (-(2 * r / σ ^ 2) * c) ≠ 0 := by
      intro h0; exact hW_ne (by rw [scaleW_def, scaleGamma_def]; exact mul_eq_zero_of_right _ h0)
    rw [scaleW_def, scaleWDeriv_def, scaleZ_def, scaleW_def, scaleZ_def,
      scaleConst_def, scaleGamma_def]
    generalize Real.exp c = ec, Real.exp (-(2 * r / σ ^ 2) * c) = egc,
      Real.exp (x - a) = ey, Real.exp (-(2 * r / σ ^ 2) * (x - a)) = egy at hdiff_ne ⊢
    field (disch := first | assumption | linarith)
  have hWd_coeff : (K - Real.exp a) * (scaleZ r σ c / scaleW r σ c) * scaleWDeriv r σ (x - a) -
      (scaleWDeriv r σ (x - a) / scaleW r σ c) * valueComp5 r σ K c =
      (σ ^ 2 / 2) * Real.exp a * scaleWDeriv r σ (x - a) := by
    have h1 : (K - Real.exp a) * (scaleZ r σ c / scaleW r σ c) * scaleWDeriv r σ (x - a) -
        (scaleWDeriv r σ (x - a) / scaleW r σ c) * valueComp5 r σ K c =
        -(scaleWDeriv r σ (x - a) / scaleW r σ c) *
          (valueComp5 r σ K c - (K - Real.exp a) * scaleZ r σ c) := by ring
    rw [h1, hv5]; field_simp [hW_ne]
  have hK_cancel : (scaleW r σ (x - a) / scaleW r σ c) * (K * (r * scaleW r σ c)) =
      K * (r * scaleW r σ (x - a)) := by field_simp [hW_ne]
  have hd := hasDerivAt_valueCase2_xbar hr hσ hc K x m₀
  have hval : (-Real.exp (m₀ - c)) *
          (scaleZ r σ (x + c - m₀) - (scaleZ r σ c / scaleW r σ c) * scaleW r σ (x + c - m₀)) +
        (K - Real.exp (m₀ - c)) *
          (-(r * scaleW r σ (x + c - m₀)) +
            (scaleZ r σ c / scaleW r σ c) * scaleWDeriv r σ (x + c - m₀)) +
        ((-scaleWDeriv r σ (x + c - m₀) / scaleW r σ c) * valueComp8 r σ K c m₀ +
          (scaleW r σ (x + c - m₀) / scaleW r σ c) *
            (-Real.exp m₀ +
              K * Real.exp c * Real.exp (scaleLambda r σ c * (m₀ - Real.log K - c)))) = 0 := by
    rw [show x + c - m₀ = x - a by dsimp only [m₀]; ring,
      show m₀ - c = a by dsimp only [m₀]; ring,
      valueComp8_at_add hr hσ hc, Real.exp_add a c, hexp_lam]
    calc (-Real.exp a) *
            (scaleZ r σ (x - a) - (scaleZ r σ c / scaleW r σ c) * scaleW r σ (x - a)) +
          (K - Real.exp a) *
            (-(r * scaleW r σ (x - a)) +
              (scaleZ r σ c / scaleW r σ c) * scaleWDeriv r σ (x - a)) +
          ((-scaleWDeriv r σ (x - a) / scaleW r σ c) * valueComp5 r σ K c +
            (scaleW r σ (x - a) / scaleW r σ c) *
              (-(Real.exp a * Real.exp c) + K * (r * scaleW r σ c)))
        = ((K - Real.exp a) * (scaleZ r σ c / scaleW r σ c) * scaleWDeriv r σ (x - a) -
              (scaleWDeriv r σ (x - a) / scaleW r σ c) * valueComp5 r σ K c) +
            Real.exp a * ((σ ^ 2 / 2) * scaleWDeriv r σ (x - a) - scaleZ r σ (x - a) +
              scaleW r σ (x - a) * (scaleZ r σ c - Real.exp c) / scaleW r σ c +
              r * scaleW r σ (x - a)) -
            (σ ^ 2 / 2) * Real.exp a * scaleWDeriv r σ (x - a) +
            ((scaleW r σ (x - a) / scaleW r σ c) * (K * (r * scaleW r σ c)) -
              K * (r * scaleW r σ (x - a))) := by ring
      _ = 0 := by rw [hWd_coeff, hW_id, hK_cancel]; ring
  exact hval ▸ hd

/-- The Case-2 continuation function satisfies the Black–Scholes HJB equation
$(\mathcal{L} V - r V)(x, \overline{x}) = 0$. -/
lemma bsGenerator_valueCase2_sub {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (K c x xbar : ℝ) :
    bsGenerator r σ (fun u ↦ valueCase2 r σ K c u xbar) x -
      r * valueCase2 r σ K c x xbar = 0 := by
  let A : ℝ := K - Real.exp (xbar - c)
  let B : ℝ := -(K - Real.exp (xbar - c)) * (scaleZ r σ c / scaleW r σ c) +
    valueComp8 r σ K c xbar / scaleW r σ c
  have heq : (fun u ↦ valueCase2 r σ K c u xbar) =
      fun u ↦ A * scaleZ r σ (u + (c - xbar)) + B * scaleW r σ (u + (c - xbar)) := by
    ext u; rw [valueCase2_def, valueComp6_def, valueComp7_def]; dsimp only [A, B]
    rw [show u + c - xbar = u + (c - xbar) by ring]; ring
  rw [heq]
  have hval := bsGenerator_linear_comb_shift hr hσ A B (c - xbar) x
  have hx := congrFun heq x
  rwa [← hx] at hval

/-- Strict dominance of `valueCase2` over the immediate put payoff in the Case-2 continuation
region. -/
lemma payoff_lt_valueCase2 {r σ K c x xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (ha : optimalBarrier r σ K c + c ≤ xbar) (hk : xbar < Real.log K + c)
    (hlo : xbar - c < x) (hhi : x ≤ xbar) :
    max (K - Real.exp x) 0 < valueCase2 r σ K c x xbar := by
  let y : ℝ := x + c - xbar
  have hy_pos : 0 < y := by dsimp only [y]; linarith
  have hy_le : y ≤ c := by dsimp only [y]; linarith
  have hW_pos : 0 < scaleW r σ y := scaleW_pos hr hσ hy_pos
  have hWc_pos : 0 < scaleW r σ c := scaleW_pos hr hσ hc
  have hgt_zero : 0 < valueCase2 r σ K c x xbar := by
    rw [valueCase2_def, valueComp6_def, valueComp7_def]
    change 0 < (K - Real.exp (xbar - c)) *
        (scaleZ r σ y - (scaleZ r σ c / scaleW r σ c) * scaleW r σ y) +
      (scaleW r σ y / scaleW r σ c) * valueComp8 r σ K c xbar
    have hK_sub : 0 < K - Real.exp (xbar - c) := by
      refine sub_pos.mpr ?_; rw [← Real.exp_log hK]; exact Real.exp_lt_exp.mpr (by linarith)
    have hZW_nonneg : 0 ≤ scaleZ r σ y - (scaleZ r σ c / scaleW r σ c) * scaleW r σ y := by
      have hanti : scaleZ r σ c / scaleW r σ c ≤ scaleZ r σ y / scaleW r σ y := by
        rcases hy_le.eq_or_lt with heq | hlt
        · rw [heq]
        · exact (strictAntiOn_scaleZ_div_scaleW hr hσ hy_pos hc hlt).le
      linarith [(le_div_iff₀ hW_pos).mp hanti]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hK_sub.le hZW_nonneg)
      (mul_pos (div_pos hW_pos hWc_pos) (valueComp8_pos hr hσ hK hc hk))
  have hgt_payoff : K - Real.exp x < valueCase2 r σ K c x xbar := by
    let a : ℝ := optimalBarrier r σ K c
    let lam : ℝ := scaleLambda r σ c
    let del : ℝ := scaleDelta r σ c
    let Φ : ℝ → ℝ := fun m ↦ (σ ^ 2 / 2) * Real.exp (m - c) -
      (K - Real.exp (m - c)) * (scaleZ r σ c / scaleW r σ c) +
      valueComp8 r σ K c m / scaleW r σ c
    have hld_prod : lam * (Real.exp c - del) = Real.exp c := by
      rw [exp_sub_scaleDelta_eq hr hσ hc, mul_div_cancel₀ _ (scaleLambda_pos hr hσ hc).ne']
    have hΦ_deriv : ∀ m : ℝ, HasDerivAt Φ
        (K * Real.exp c * Real.exp (lam * (m - Real.log K - c)) / scaleW r σ c) m := fun m ↦ by
      have hm_c : HasDerivAt (fun s ↦ Real.exp (s - c)) (Real.exp (m - c) * 1) m :=
        ((hasDerivAt_id m).sub_const c).exp
      have hd : HasDerivAt Φ _ m :=
        ((hm_c.const_mul (σ ^ 2 / 2)).sub
          (((hasDerivAt_const m K).sub hm_c).mul_const (scaleZ r σ c / scaleW r σ c))).add
          ((hasDerivAt_valueComp8 r σ K c m).div_const (scaleW r σ c))
      have hval : (σ ^ 2 / 2) * (Real.exp (m - c) * 1) -
          (0 - Real.exp (m - c) * 1) * (scaleZ r σ c / scaleW r σ c) +
          (-Real.exp m +
            K * (scaleLambda r σ c * (Real.exp c - scaleDelta r σ c)) *
              Real.exp (scaleLambda r σ c * (m - Real.log K - c))) / scaleW r σ c =
          K * Real.exp c * Real.exp (lam * (m - Real.log K - c)) / scaleW r σ c := by
        dsimp only [lam, del] at hld_prod ⊢
        rw [hld_prod, show Real.exp m = Real.exp (m - c) * Real.exp c by
          rw [← Real.exp_add, sub_add_cancel], exp_eq_scaleZ_add_mul_scaleW hr hσ c]
        field_simp [hWc_pos.ne']; ring
      exact hval ▸ hd
    have hΦ_mono : Monotone Φ := monotone_of_hasDerivAt_nonneg hΦ_deriv fun m ↦
      (div_pos (mul_pos (mul_pos hK (Real.exp_pos c)) (Real.exp_pos _)) hWc_pos).le
    have hΦ_at_add : Φ (a + c) = 0 := by
      dsimp only [Φ]; rw [show a + c - c = a by ring, valueComp8_at_add hr hσ hc]
      have h := valueComp5_sub_mul_scaleZ_div_scaleW hr hσ hK hc
      field_simp [hWc_pos.ne'] at h ⊢; linarith
    have hΦ_nonneg : 0 ≤ Φ xbar := hΦ_at_add ▸ hΦ_mono ha
    have hdecomp : valueCase2 r σ K c x xbar - (K - Real.exp x) =
        K * (scaleZ r σ y - 1) + Φ xbar * scaleW r σ y := by
      rw [valueCase2_def, valueComp6_def, valueComp7_def]
      change (K - Real.exp (xbar - c)) *
          (scaleZ r σ y - (scaleZ r σ c / scaleW r σ c) * scaleW r σ y) +
        (scaleW r σ y / scaleW r σ c) * valueComp8 r σ K c xbar - (K - Real.exp x) =
        K * (scaleZ r σ y - 1) + Φ xbar * scaleW r σ y
      rw [show Real.exp x = Real.exp (xbar - c) * Real.exp y by
        rw [← Real.exp_add]; congr 1; dsimp only [y]; ring,
        exp_eq_scaleZ_add_mul_scaleW hr hσ y]
      dsimp only [Φ]; ring
    linarith [mul_pos hK (sub_pos.mpr (scaleZ_gt_one hr hσ hy_pos)),
      mul_nonneg hΦ_nonneg hW_pos.le]
  exact max_lt hgt_payoff hgt_zero

/-- Smoothness ($C^2$) of the Case-2 continuation formula on $\mathbb{R}^2$. -/
lemma contDiff_two_valueCase2 (r σ K c : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2) := by
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 + c - p.2) :=
    (contDiff_fst.add contDiff_const).sub contDiff_snd
  have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.2 - c) := contDiff_snd.sub contDiff_const
  have hW : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ scaleW r σ (p.1 + c - p.2)) := by
    simp_rw [scaleW_def]; exact contDiff_const.mul (h1.exp.sub (contDiff_const.mul h1).exp)
  have hZ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ scaleZ r σ (p.1 + c - p.2)) := by
    simp_rw [scaleZ_def]
    exact ((contDiff_const.mul h1).exp.sub (contDiff_const.mul h1.exp)).div_const _
  have h6 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ valueComp6 r σ K c p.1 p.2) := by
    simp_rw [valueComp6_def]; exact (contDiff_const.sub h2.exp).mul (hZ.sub (contDiff_const.mul hW))
  have h7 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ valueComp7 r σ c p.1 p.2) := by
    simp_rw [valueComp7_def]; exact hW.div_const _
  have harg : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ scaleLambda r σ c * (p.2 - Real.log K - c)) :=
    contDiff_const.mul ((contDiff_snd.sub contDiff_const).sub contDiff_const)
  have h8 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ valueComp8 r σ K c p.2) := by
    simp_rw [valueComp8_def]
    exact (contDiff_const.sub contDiff_snd.exp).add
      ((contDiff_const.mul harg.exp).mul contDiff_const)
  simp_rw [valueCase2_def]; exact h6.add (h7.mul h8)

/-- Global continuity of the candidate value function $\hat{V}$ on $\mathcal{D}$. -/
lemma continuousOn_candidateValue {r σ K c : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    ContinuousOn (fun p : ℝ × ℝ ↦ candidateValue r σ K c p.1 p.2) continuationDomain := by
  let a : ℝ := optimalBarrier r σ K c
  let L : ℝ := Real.log K
  have haL : a < L := optimalBarrier_lt_log hr hσ hK hc
  have hcontD_eq : continuationDomain = {p : ℝ × ℝ | p.1 ≤ p.2} := by
    ext p; exact mem_continuationDomain
  have hcontD : IsClosed continuationDomain :=
    hcontD_eq ▸ isClosed_le continuous_fst continuous_snd
  let payoff : ℝ × ℝ → ℝ := fun p ↦ max (K - Real.exp p.1) 0
  let lin1 : ℝ × ℝ → ℝ := fun p ↦
    (K - Real.exp a) * scaleZ r σ (p.1 - a) - (σ ^ 2 / 2) * Real.exp a * scaleW r σ (p.1 - a)
  let case2 : ℝ × ℝ → ℝ := fun p ↦ valueCase2 r σ K c p.1 p.2
  have hpay_cont : Continuous payoff :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_fst)).max continuous_const
  have hlin1_cont : Continuous lin1 :=
    (continuous_const.mul ((continuous_scaleZ r σ).comp (continuous_fst.sub continuous_const))).sub
      (continuous_const.mul ((continuous_scaleW r σ).comp (continuous_fst.sub continuous_const)))
  have hcase2_cont : Continuous case2 := (contDiff_two_valueCase2 r σ K c).continuous
  let S₀ : Set (ℝ × ℝ) := continuationDomain ∩ {p | p.2 ≤ L + c ∧ p.1 ≤ max a (p.2 - c)}
  let S₂ : Set (ℝ × ℝ) := continuationDomain ∩ {p | p.2 ≤ a + c ∧ a ≤ p.1}
  let S₄ : Set (ℝ × ℝ) := continuationDomain ∩ {p | a + c ≤ p.2 ∧ p.2 ≤ L + c ∧ p.2 - c ≤ p.1}
  let S₅ : Set (ℝ × ℝ) := continuationDomain ∩ {p | L + c ≤ p.2}
  have hS₀_closed : IsClosed S₀ := hcontD.inter ((isClosed_le continuous_snd continuous_const).inter
    (isClosed_le continuous_fst (continuous_const.max (continuous_snd.sub continuous_const))))
  have hS₂_closed : IsClosed S₂ := hcontD.inter ((isClosed_le continuous_snd continuous_const).inter
    (isClosed_le continuous_const continuous_fst))
  have hS₄_closed : IsClosed S₄ := hcontD.inter ((isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (continuous_snd.sub continuous_const) continuous_fst)))
  have hS₅_closed : IsClosed S₅ := hcontD.inter (isClosed_le continuous_const continuous_snd)
  have hS₀ : ContinuousOn (fun p : ℝ × ℝ ↦ candidateValue r σ K c p.1 p.2) S₀ := by
    refine hpay_cont.continuousOn.congr fun ⟨x, xbar⟩ ⟨_, hxbar, hxmax⟩ ↦ ?_
    dsimp only [mem_ofPred_eq, a, L] at hxbar hxmax
    rw [candidateValue_def]
    split_ifs with h1 h2 h3 h4
    · rfl
    · exact absurd (hxmax.trans_eq (max_eq_left (by linarith))) h2
    · rfl
    · exact absurd (hxmax.trans_eq (max_eq_right (by linarith [not_lt.mp h1]))) h4
    · rfl
  have hS₂ : ContinuousOn (fun p : ℝ × ℝ ↦ candidateValue r σ K c p.1 p.2) S₂ := by
    refine hlin1_cont.continuousOn.congr fun ⟨x, xbar⟩ ⟨hxx, hxbar, hax⟩ ↦ ?_
    rw [mem_continuationDomain] at hxx
    dsimp only [mem_ofPred_eq, a] at hxbar hax
    have h_at_a : ∀ y : ℝ, optimalBarrier r σ K c = y →
        max (K - Real.exp y) 0 = lin1 (y, xbar) := by
      rintro y rfl; dsimp only [lin1]
      rw [sub_self, scaleZ_zero hr hσ, scaleW_zero, mul_one, mul_zero, sub_zero,
        max_eq_left (sub_nonneg.mpr (exp_optimalBarrier_lt hr hσ hK hc).le)]
    rw [candidateValue_def]
    split_ifs with h1 h2 h3 h4
    all_goals dsimp only at *
    · exact h_at_a x (le_antisymm h2 hax).symm
    · exact valueCase1_eq_linear_comb hr hσ hK hc (by linarith [not_le.mp h2])
    · exact h_at_a x (le_antisymm (by linarith) hax).symm
    · have hxbar_eq : xbar = optimalBarrier r σ K c + c := le_antisymm hxbar (not_lt.mp h1)
      subst hxbar_eq; rw [valueCase2_at_add hr hσ hc]
      exact valueCase1_eq_linear_comb hr hσ hK hc (by linarith)
    · linarith
  have hS₄ : ContinuousOn (fun p : ℝ × ℝ ↦ candidateValue r σ K c p.1 p.2) S₄ := by
    refine hcase2_cont.continuousOn.congr fun ⟨x, xbar⟩ ⟨_, hxbar_lo, hxbar_hi, hcx⟩ ↦ ?_
    dsimp only [mem_ofPred_eq, a, L] at hxbar_lo hxbar_hi hcx
    rw [candidateValue_def]
    split_ifs with h1 h2 h3 h4
    · linarith
    · linarith
    · have hxeq : x = xbar - c := le_antisymm h4 hcx
      subst hxeq; dsimp only [case2, payoff]; rw [valueCase2_at_sub hr hσ]
      refine max_eq_left (sub_nonneg.mpr ?_)
      rw [← Real.exp_log hK]; exact Real.exp_le_exp.mpr (by linarith)
    · rfl
    · have hxbar_eq : xbar = Real.log K + c := le_antisymm hxbar_hi (not_lt.mp h3)
      subst hxbar_eq; dsimp only [case2, payoff]; rw [valueCase2_at_log_add hK]
      refine max_eq_right (sub_nonpos.mpr ?_)
      rw [← Real.exp_log hK]; exact Real.exp_le_exp.mpr (by linarith)
  have hS₅ : ContinuousOn (fun p : ℝ × ℝ ↦ candidateValue r σ K c p.1 p.2) S₅ := by
    refine hpay_cont.continuousOn.congr fun ⟨x, xbar⟩ ⟨_, hxbar_lo⟩ ↦ ?_
    dsimp only [mem_ofPred_eq, L] at hxbar_lo
    rw [candidateValue_def]; split_ifs <;> first | rfl | linarith [haL]
  have hunion : continuationDomain = S₀ ∪ S₂ ∪ S₄ ∪ S₅ := by
    ext ⟨x, xbar⟩
    simp only [S₀, S₂, S₄, S₅, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hcont
      rcases le_or_gt xbar (a + c) with h1 | h1
      · rcases le_or_gt x a with h2 | h2
        · exact Or.inl (Or.inl (Or.inl ⟨hcont, by linarith, le_max_of_le_left h2⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hcont, h1, h2.le⟩))
      · rcases le_or_gt xbar (L + c) with h2 | h2
        · rcases le_or_gt x (xbar - c) with h3 | h3
          · exact Or.inl (Or.inl (Or.inl ⟨hcont, h2, le_max_of_le_right h3⟩))
          · exact Or.inl (Or.inr ⟨hcont, h1.le, h2, h3.le⟩)
        · exact Or.inr ⟨hcont, h2.le⟩
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  rw [hunion]
  exact ((hS₀.union_of_isClosed hS₂ hS₀_closed hS₂_closed).union_of_isClosed hS₄
    (hS₀_closed.union hS₂_closed) hS₄_closed).union_of_isClosed hS₅
    ((hS₀_closed.union hS₂_closed).union hS₄_closed) hS₅_closed

/-- Lower bound $(K - e^x)^+ \le \hat{V}(x, \overline{x})$ on $\mathcal{D}$. -/
lemma payoff_le_candidateValue {r σ K c x xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) (hxx : x ≤ xbar) :
    max (K - Real.exp x) 0 ≤ candidateValue r σ K c x xbar := by
  rw [candidateValue_def]
  split_ifs with h1 h2 h3 h4 <;>
    first | exact le_rfl | exact (payoff_lt_valueCase1 hr hσ hK hc (not_le.mp h2) hxx h1).le |
      exact (payoff_lt_valueCase2 hr hσ hK hc (not_lt.mp h1) h3 (not_le.mp h4) hxx).le

private lemma linear_comb_le_K_of_bounds {r σ K c y A B : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hy_pos : 0 < y) (hy_le : y ≤ c) (hA : A ≤ K) (hB : B ≤ K) :
    A * (scaleZ r σ y - (scaleZ r σ c / scaleW r σ c) * scaleW r σ y) +
      (scaleW r σ y / scaleW r σ c) * B ≤ K := by
  have hW_pos : 0 < scaleW r σ y := scaleW_pos hr hσ hy_pos
  have hWc_pos : 0 < scaleW r σ c := scaleW_pos hr hσ hc
  have hZW_nonneg : 0 ≤ scaleZ r σ y - (scaleZ r σ c / scaleW r σ c) * scaleW r σ y := by
    have hanti : scaleZ r σ c / scaleW r σ c ≤ scaleZ r σ y / scaleW r σ y := by
      rcases hy_le.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (strictAntiOn_scaleZ_div_scaleW hr hσ hy_pos hc hlt).le
    linarith [(le_div_iff₀ hW_pos).mp hanti]
  have hZ1_le : scaleZ r σ y + ((1 - scaleZ r σ c) / scaleW r σ c) * scaleW r σ y ≤ 1 := by
    have hmul : (scaleZ r σ y - 1) * scaleW r σ c ≤ (scaleZ r σ c - 1) * scaleW r σ y :=
      (div_le_div_iff₀ hW_pos hWc_pos).mp (scaleZ_sub_one_div_scaleW_le hr hσ hy_pos hy_le)
    have hdiv : scaleZ r σ y - 1 ≤ ((scaleZ r σ c - 1) / scaleW r σ c) * scaleW r σ y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hWc_pos]; exact hmul
    have hneg : ((1 - scaleZ r σ c) / scaleW r σ c) * scaleW r σ y =
        -(((scaleZ r σ c - 1) / scaleW r σ c) * scaleW r σ y) := by ring
    linarith
  have hstep1 := add_le_add (mul_le_mul_of_nonneg_right hA hZW_nonneg)
    (mul_le_mul_of_nonneg_left hB (div_pos hW_pos hWc_pos).le)
  have hstep2 : K * (scaleZ r σ y - (scaleZ r σ c / scaleW r σ c) * scaleW r σ y) +
      (scaleW r σ y / scaleW r σ c) * K =
      K * (scaleZ r σ y + ((1 - scaleZ r σ c) / scaleW r σ c) * scaleW r σ y) := by
    field_simp [hWc_pos.ne']; ring
  calc A * (scaleZ r σ y - (scaleZ r σ c / scaleW r σ c) * scaleW r σ y) +
        (scaleW r σ y / scaleW r σ c) * B
      ≤ K * (scaleZ r σ y + ((1 - scaleZ r σ c) / scaleW r σ c) * scaleW r σ y) := by rwa [← hstep2]
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left hZ1_le hK.le
    _ = K := mul_one K

/-- Upper bound $\hat{V}(x, \overline{x}) \le K$ on $\mathcal{D}$. -/
lemma candidateValue_le_K {r σ K c x xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) (hxx : x ≤ xbar) :
    candidateValue r σ K c x xbar ≤ K := by
  have hpay_le : max (K - Real.exp x) 0 ≤ K := max_le (by linarith [Real.exp_pos x]) hK.le
  rw [candidateValue_def]
  split_ifs with h1 h2 h3 h4
  · exact hpay_le
  · let a : ℝ := optimalBarrier r σ K c
    have ha_lt : a < x := not_le.mp h2
    have hWxbar : scaleW r σ (xbar - a) ≠ 0 :=
      scaleW_ne_zero hr hσ (sub_ne_zero.mpr (ha_lt.trans_le hxx).ne')
    have hWc : scaleW r σ c ≠ 0 := (scaleW_pos hr hσ hc).ne'
    have hrew : valueCase1 r σ K c x xbar =
        (K - Real.exp a) *
          (scaleZ r σ (x - a) - (scaleZ r σ c / scaleW r σ c) * scaleW r σ (x - a)) +
          (scaleW r σ (x - a) / scaleW r σ c) * valueComp5 r σ K c := by
      rw [valueCase1_def, valueComp1_def, valueComp2_def, valueComp3_def, valueComp4_def]
      dsimp only [a]
      generalize scaleW r σ (xbar - optimalBarrier r σ K c) = w1, scaleW r σ c = w2 at hWxbar hWc ⊢
      field (disch := assumption)
    rw [hrew]
    have hv5_le : valueComp5 r σ K c ≤ K := by
      rw [← valueComp8_at_add hr hσ hc]
      exact valueComp8_le_K hr hσ hK hc (by linarith [optimalBarrier_lt_log hr hσ hK hc])
    exact linear_comb_le_K_of_bounds hr hσ hK hc (sub_pos.mpr ha_lt)
      (by dsimp only [a]; linarith) (by linarith [Real.exp_pos a]) hv5_le
  · exact hpay_le
  · rw [valueCase2_def, valueComp6_def, valueComp7_def]
    exact linear_comb_le_K_of_bounds hr hσ hK hc (by linarith [not_le.mp h4])
      (by linarith) (by linarith [Real.exp_pos (xbar - c)])
      (valueComp8_le_K hr hσ hK hc h3.le)
  · exact hpay_le

/-- Characterization of the candidate stopping region:
$\hat{V}(x, \overline{x}) = (K - e^x)^+ \iff x \le a_0(\overline{x})$ on $\mathcal{D}$. -/
lemma candidateValue_eq_payoff_iff {r σ K c x xbar : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) (hxx : x ≤ xbar) :
    candidateValue r σ K c x xbar = max (K - Real.exp x) 0 ↔
      x ≤ optimalBoundaryFn r σ K c xbar := by
  have haL : optimalBarrier r σ K c < Real.log K := optimalBarrier_lt_log hr hσ hK hc
  rw [candidateValue_def, optimalBoundaryFn_def]
  by_cases h1 : xbar < optimalBarrier r σ K c + c
  · have hL : xbar < Real.log K + c := by linarith
    have hmax : max (optimalBarrier r σ K c) (xbar - c) = optimalBarrier r σ K c :=
      max_eq_left (by linarith)
    by_cases h2 : x ≤ optimalBarrier r σ K c
    · simp [h1, h2, hL, hmax]
    · simp [h1, h2, hL, hmax, (payoff_lt_valueCase1 hr hσ hK hc (not_le.mp h2) hxx h1).ne']
  · by_cases h2 : xbar < Real.log K + c
    · have hmax : max (optimalBarrier r σ K c) (xbar - c) = xbar - c :=
        max_eq_right (by linarith [not_lt.mp h1])
      by_cases h3 : x ≤ xbar - c
      · simp [h1, h2, h3, hmax]
      · simp [h1, h2, h3, hmax,
          (payoff_lt_valueCase2 hr hσ hK hc (not_lt.mp h1) h2 (not_le.mp h3) hxx).ne']
    · simp [h1, h2, hxx]

end ContinuationAndHJB

/-! ### 3. Benchmark Parameter Verification (Section 3) -/

section Benchmark

/-- Ordering $\log 95 \le \log 100$ for the benchmark initial state. -/
lemma benchmark_log_95_le_log_100 : Real.log 95 ≤ Real.log 100 :=
  Real.log_le_log (by norm_num) (by norm_num)

private lemma rpow_anti_of_lt_one {x p q : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hpq : p < q) :
    x ^ q < x ^ p := by
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0, Real.exp_lt_exp]
  nlinarith [Real.log_neg hx0 hx1]

private lemma benchmark_exp_optimalBarrier :
    Real.exp (optimalBarrier (1 / 10) (1 / 5) 100 (Real.log (6 / 5))) =
      100 * ((155155 : ℝ) / 279936) ^ ((31031 : ℝ) / 124781) := by
  have hγ : scaleGamma (1 / 10) (1 / 5) = -5 := by rw [scaleGamma_def]; norm_num
  have hec : Real.exp (Real.log (6 / 5)) = 6 / 5 := Real.exp_log (by norm_num)
  have hegc : Real.exp (scaleGamma (1 / 10) (1 / 5) * Real.log (6 / 5)) = (5 / 6) ^ 5 := by
    rw [hγ, show (-5 : ℝ) * Real.log (6 / 5) = -((5 : ℕ) * Real.log (6 / 5)) by norm_num,
      Real.exp_neg, Real.exp_nat_mul, hec]; norm_num
  rw [exp_optimalBarrier_eq (by norm_num) (by norm_num) (by norm_num)
    (Real.log_pos (by norm_num))]
  congr 1; congr 1
  · rw [hegc, hγ, hec]; norm_num
  · rw [scaleW_def, scaleWDeriv_def, scaleConst_def, hegc, hγ, hec]; norm_num

/-- For $r = 0.1$, $\sigma = 0.2$, $K = 100$, and $c = \log(6/5)$, $\log 100 < a^* + c$. -/
lemma benchmark_log_100_lt_optimalBarrier_add :
    Real.log 100 < optimalBarrier (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) + Real.log (6 / 5) := by
  refine Real.exp_lt_exp.mp ?_
  rw [Real.exp_log (by norm_num), Real.exp_add, benchmark_exp_optimalBarrier,
    Real.exp_log (by norm_num)]
  have hrpow1 := rpow_anti_of_lt_one (x := (155155 : ℝ) / 279936)
    (by norm_num) (by norm_num) (show (31031 : ℝ) / 124781 < 1 / 4 by norm_num)
  have hbase : ((5 : ℝ) / 6) ^ (4 : ℝ) < (155155 : ℝ) / 279936 := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have h4 : (((5 : ℝ) / 6) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) = 5 / 6 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hrpow2 : (5 : ℝ) / 6 < ((155155 : ℝ) / 279936) ^ ((1 : ℝ) / 4) := by
    rw [← h4]; exact Real.rpow_lt_rpow (by positivity) hbase (by norm_num)
  calc (100 : ℝ) = 100 * (5 / 6) * (6 / 5) := by norm_num
    _ < 100 * ((155155 : ℝ) / 279936) ^ ((31031 : ℝ) / 124781) * (6 / 5) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (hrpow2.trans hrpow1) (by norm_num))
        (by norm_num)

/-- For $r = 0.1$, $\sigma = 0.2$, $K = 100$, and $c = \log(6/5)$, $a^* < \log 95$. -/
lemma benchmark_optimalBarrier_lt_log_95 :
    optimalBarrier (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) < Real.log 95 := by
  refine Real.exp_lt_exp.mp ?_
  rw [benchmark_exp_optimalBarrier, Real.exp_log (by norm_num)]
  have hrpow1 := rpow_anti_of_lt_one (x := (155155 : ℝ) / 279936)
    (by norm_num) (by norm_num) (show (1 : ℝ) / 5 < 31031 / 124781 by norm_num)
  have hbase : (155155 : ℝ) / 279936 < ((19 : ℝ) / 20) ^ (5 : ℝ) := by
    rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have h5 : (((19 : ℝ) / 20) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) = 19 / 20 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hrpow2 : ((155155 : ℝ) / 279936) ^ ((1 : ℝ) / 5) < 19 / 20 := by
    rw [← h5]; exact Real.rpow_lt_rpow (by norm_num) hbase (by norm_num)
  calc 100 * ((155155 : ℝ) / 279936) ^ ((31031 : ℝ) / 124781)
      < 100 * (19 / 20) := mul_lt_mul_of_pos_left (hrpow1.trans hrpow2) (by norm_num)
    _ = 95 := by norm_num
end Benchmark
end Papers.arxiv_2509_00999
