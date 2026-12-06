module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maroussia Slavtchova-Bojkova, Penka
   Mayster, "Transformation of the discrete stable process via branching reproduction
   environment", arXiv:2503.23180, https://arxiv.org/abs/2503.23180. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2503_23180.Components
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Probability Generating Function of the Discrete-Stable Branching-Immigration Process

This module formalizes under standard Lean axioms the probability generating function analysis,
series representations, partial differential equation, and classical distributional bridges of
Maroussia Slavtchova-Bojkova and Penka Mayster, *"Transformation of the discrete stable process via
branching reproduction environment"*, `arXiv:2503.23180v1`:

1. **Equal-index explicit generating function ($\beta = \gamma$)**: exact evaluation
   $\Phi(t, s) = (1 / B(t, s))^{\theta A}$ (`transformedPGF_eq_of_eq`, `transformedPGF_self_eq`) for
   all $s \le 1$, together with the extinction probability $\Phi(t, 0)$ at $s = 0$.
2. **Unequal-index closed-form generating function ($\beta \ne \gamma$)**: closed-form expression
   `closedFormPGF` and equality
   $\Phi(t, s) = \exp\left(\frac{-\theta A (1 - s)^\gamma}{(1 - s)^\beta}
   \frac{B(t, s)^{1 - \delta} - 1}{1 - \delta}\right)$ for $s < 1$
   (`transformedPGF_eq_closedFormPGF`, `transformedPGF_eq_of_ne`).
3. **Binomial power-series expansion and convergence radius**: series coefficient
   `transformedSeriesTerm`, summability inside $|x| < 1$ (`summable_transformedSeriesTerm`),
   antiderivative binomial identity (`hasSum_pow_mul_descFactorial_div_factorial`), power-series
   representation of $\Phi(t, s)$ under $\frac{t (1 - s)^\beta}{A} < 1$
   (`transformedPGF_eq_exp_series`), and divergence counterexamples when
   $\frac{t (1 - s)^\beta}{A} > 1$ (`not_summable_transformedSeries_of_one_lt`,
   `not_summable_transformedSeries_counterexample`,
   `transformedPGF_ne_exp_series_counterexample`).
4. **Continuity and boundary limit as $s \to 1$**: continuity of $\Phi(t, \cdot)$ on $(-\infty, 1]$
   and $[-1, 1]$ (`continuousOn_transformedPGF_Iic`, `continuousOn_transformedPGF_Icc`) and left
   boundary limit $\lim_{s \to 1^-} \Phi(t, s) = 1$ (`tendsto_transformedPGF_nhdsLT_one`).
5. **Partial differential equation**: exact time and space derivatives of `closedFormPGF` and
   `transformedPGF`, establishing $\partial_t \Phi(t, s) = -\varphi(s) \Phi(t, s) + f(s) \partial_s
   \Phi(t, s)$ both for `closedFormPGF` when $\beta \ne \gamma$ (`deriv_time_closedFormPGF_eq`) and
   uniformly for `transformedPGF` across all $\gamma, \beta > 0$ (`deriv_time_transformedPGF_eq`).
6. **Classical bridges**: compound negative-binomial--Sibuya discrete Linnik measure
   `discreteLinnikLaw` realizing $\Phi(t, s)$ when $\gamma = \beta$ (`pgf_discreteLinnikLaw`),
   classical $\gamma = \beta \to 1^-$ limits to the negative-binomial law, binary birth-death
   offspring PGF $\frac{1}{2} + \frac{s^2}{2}$, and homogeneous Poisson PGF, and the Gauss
   hypergeometric representation via ${}_2F_1(1, \delta; 2; -t(1-s)^\beta / A)$
   (`transformedPGF_eq_exp_hypergeometric`).

## Main declarations

- `Papers.«arxiv-2503.23180».transformedPGF_eq_of_eq`,
  `Papers.«arxiv-2503.23180».transformedPGF_self_eq`
- `Papers.«arxiv-2503.23180».closedFormPGF`,
  `Papers.«arxiv-2503.23180».transformedPGF_eq_closedFormPGF`,
  `Papers.«arxiv-2503.23180».transformedPGF_eq_of_ne`
- `Papers.«arxiv-2503.23180».transformedSeriesTerm`,
  `Papers.«arxiv-2503.23180».summable_transformedSeriesTerm`,
  `Papers.«arxiv-2503.23180».hasSum_pow_mul_descFactorial_div_factorial`,
  `Papers.«arxiv-2503.23180».hasSum_transformedSeriesTerm`,
  `Papers.«arxiv-2503.23180».transformedPGF_eq_exp_series`,
  `Papers.«arxiv-2503.23180».not_summable_transformedSeries_of_one_lt`,
  `Papers.«arxiv-2503.23180».not_summable_transformedSeries_counterexample`,
  `Papers.«arxiv-2503.23180».transformedPGF_ne_exp_series_counterexample`
- `Papers.«arxiv-2503.23180».continuousOn_transformedPGF_Iic`,
  `Papers.«arxiv-2503.23180».continuousOn_transformedPGF_Icc`,
  `Papers.«arxiv-2503.23180».tendsto_transformedPGF_nhdsLT_one`
- `Papers.«arxiv-2503.23180».hasDerivAt_time_transformedPGF`,
  `Papers.«arxiv-2503.23180».hasDerivAt_space_transformedPGF`,
  `Papers.«arxiv-2503.23180».deriv_time_closedFormPGF_eq`,
  `Papers.«arxiv-2503.23180».deriv_time_transformedPGF_eq`
- `Papers.«arxiv-2503.23180».discreteLinnikLaw`,
  `Papers.«arxiv-2503.23180».isProbabilityMeasure_discreteLinnikLaw`,
  `Papers.«arxiv-2503.23180».pgf_discreteLinnikLaw`,
  `Papers.«arxiv-2503.23180».discreteLinnikLaw_one_eq_negativeBinomialMeasure`,
  `Papers.«arxiv-2503.23180».tendsto_transformedPGF_diag_nhdsLT_one`,
  `Papers.«arxiv-2503.23180».tendsto_offspringPGF_nhdsLT_one`,
  `Papers.«arxiv-2503.23180».tendsto_discreteStablePGF_nhdsLT_one`,
  `Papers.«arxiv-2503.23180».transformedPGF_eq_exp_hypergeometric`

## Source correspondence

- `main.tex`, Section 1.2 (lines 130–135), Section 2 (lines 147–205,
  Theorem 1, Eq. (6)–(7), and Lemma 1), and Section 3 (lines 209–211).

## Formalization notes

- In `arXiv:2503.23180v1`, Section 2, Theorem 1(ii), p. 4 (line 169, Eq. (7)), the series
  expansion is stated without repeating the convergence-radius condition
  $\frac{t (1 - s)^\beta}{A} < 1$ noted in its proof on p. 4 (line 190). When
  $\frac{t (1 - s)^\beta}{A} > 1$ (which occurs under the paper's standing assumptions, e.g., at
  $\beta = 1/2$, $\gamma = 1/4$, $K = 3$, $t = 2$, $s = 0$), the series diverges; see
  `transformedPGF_eq_exp_series`, `not_summable_transformedSeries_of_one_lt`,
  `not_summable_transformedSeries_counterexample`, and
  `transformedPGF_ne_exp_series_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology intervalIntegral

namespace Papers.arxiv_2503_23180

/-! ### 1. Equal-index explicit generating function ($\beta = \gamma$) -/

section EqualIndex

private theorem one_sub_mbpPGF_rpow_eq {γ β K u s : ℝ} (hβ : 0 < β) (hK : 0 < K) (hu : 0 ≤ u)
    (hs : s ≤ 1) :
    (1 - mbpPGF β K u s) ^ γ =
      (1 - s) ^ γ * branchingAux β K u s ^ (-rateRatio γ β) := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs
  have hBu : 0 < branchingAux β K u s := branchingAux_pos hβ hK hu hs
  rw [mbpPGF_def, sub_sub_cancel, Real.mul_rpow h1s (Real.rpow_nonneg hBu.le _),
    ← Real.rpow_mul hBu.le, rateRatio_def, show (-1 / β) * γ = -(γ / β) by ring]

private theorem one_sub_mbpPGF_rpow_self_eq {β K u s : ℝ} (hβ : 0 < β) (hK : 0 < K) (hu : 0 ≤ u)
    (hs : s ≤ 1) :
    (1 - mbpPGF β K u s) ^ β = (1 - s) ^ β / branchingAux β K u s := by
  have hBu : 0 < branchingAux β K u s := branchingAux_pos hβ hK hu hs
  rw [one_sub_mbpPGF_rpow_eq hβ hK hu hs, (rateRatio_eq_one_iff hβ).mpr rfl, Real.rpow_neg_one,
    div_eq_mul_inv]

/-- Explicit generating function in the equal-index regime $\beta = \gamma$: for $\beta > 0$,
$K > 0$, $t \ge 0$, $s \le 1$, and $\beta = \gamma$,
$\Phi(t, s) = (1 / B(t, s))^{\theta A}$. -/
theorem transformedPGF_eq_of_eq {θ γ β K t s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t)
    (hs : s ≤ 1) (hβγ : β = γ) :
    transformedPGF θ γ β K t s =
      (1 / branchingAux β K t s) ^ (θ * branchingScale β K) := by
  subst hβγ
  rcases hs.eq_or_lt with rfl | hslt
  · rw [transformedPGF_one_right hβ, branchingAux_one_right hβ, div_one, Real.one_rpow]
  · have hA : branchingScale β K ≠ 0 := branchingScale_ne_zero hβ hK
    have hBt : 0 < branchingAux β K t s := branchingAux_pos hβ hK ht hslt.le
    have hftc : (∫ u in (0 : ℝ)..t, (1 - mbpPGF β K u s) ^ β) =
        branchingScale β K * Real.log (branchingAux β K t s) -
          branchingScale β K * Real.log (branchingAux β K 0 s) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ branchingScale β K * Real.log (branchingAux β K u s)) (fun u hu ↦ ?_)
        (intervalIntegrable_one_sub_mbpPGF_rpow hβ hβ hK ht hslt.le)
      rw [uIcc_of_le ht] at hu
      have hBu : 0 < branchingAux β K u s := branchingAux_pos hβ hK hu.1 hslt.le
      have hlog := (hasDerivAt_time_branchingAux β K u s).log hBu.ne'
      refine (hlog.const_mul (branchingScale β K)).congr_deriv ?_
      rw [one_sub_mbpPGF_rpow_self_eq hβ hK hu.1 hslt.le]
      field_simp [hA, hBu.ne']
    rw [branchingAux_zero_time, Real.log_one, mul_zero, sub_zero] at hftc
    rw [transformedPGF_def, hftc, Real.rpow_def_of_pos (one_div_pos.mpr hBt), one_div,
      Real.log_inv]
    congr 1; ring

/-- Explicit diagonal generating function formula for $\gamma = \beta$:
$\Phi(t, s) = \left(\frac{1}{1 + t (1 - s)^\beta / A}\right)^{\theta A}$. -/
theorem transformedPGF_self_eq {θ β K t s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t)
    (hs : s ≤ 1) :
    transformedPGF θ β β K t s =
      (1 / (1 + t * (1 - s) ^ β / branchingScale β K)) ^ (θ * branchingScale β K) := by
  rw [transformedPGF_eq_of_eq hβ hK ht hs rfl, branchingAux_def]

/-- Extinction probability at $s = 0$ in the equal-index regime $\beta = \gamma$:
$\Phi(t, 0) = \left(\frac{1}{1 + t / A}\right)^{\theta A}$. -/
theorem transformedPGF_zero_right_of_eq {θ γ β K t : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t)
    (hβγ : β = γ) :
    transformedPGF θ γ β K t 0 =
      (1 / (1 + t / branchingScale β K)) ^ (θ * branchingScale β K) := by
  rw [transformedPGF_eq_of_eq hβ hK ht zero_le_one hβγ, branchingAux_zero_right]

end EqualIndex

/-! ### 2. Unequal-index closed-form generating function ($\beta \ne \gamma$) -/

section ClosedForm

/-- Closed-form expression for the transformed generating function in the unequal-index regime
$\beta \ne \gamma$:
$\exp\left(\frac{-\theta A (1 - s)^\gamma}{(1 - s)^\beta} \frac{B(t, s)^{1 - \delta} - 1}
{1 - \delta}\right)$. -/
@[nolint defsWithUnderscore]
def closedFormPGF (θ γ β K t s : ℝ) : ℝ :=
  Real.exp ((-θ * branchingScale β K * (1 - s) ^ γ / (1 - s) ^ β) *
    ((branchingAux β K t s ^ (1 - rateRatio γ β) - 1) / (1 - rateRatio γ β)))

/-- Definitional unfolding of `closedFormPGF`. -/
theorem closedFormPGF_def (θ γ β K t s : ℝ) :
    closedFormPGF θ γ β K t s =
      Real.exp ((-θ * branchingScale β K * (1 - s) ^ γ / (1 - s) ^ β) *
        ((branchingAux β K t s ^ (1 - rateRatio γ β) - 1) / (1 - rateRatio γ β))) := (rfl)

/-- At $t = 0$, `closedFormPGF` evaluates to $1$. -/
@[simp, grind =]
theorem closedFormPGF_zero_time (θ γ β K s : ℝ) : closedFormPGF θ γ β K 0 s = 1 := by
  simp [closedFormPGF_def]

/-- Strict positivity of `closedFormPGF`. -/
theorem closedFormPGF_pos (θ γ β K t s : ℝ) : 0 < closedFormPGF θ γ β K t s := Real.exp_pos _

/-- Evaluation of `closedFormPGF` at $s = 0$:
$\exp\left(-\frac{\theta A}{1 - \delta}\left((1 + t / A)^{1 - \delta} - 1\right)\right)$. -/
theorem closedFormPGF_zero_right (θ γ β K t : ℝ) :
    closedFormPGF θ γ β K t 0 =
      Real.exp ((-θ * branchingScale β K / (1 - rateRatio γ β)) *
        ((1 + t / branchingScale β K) ^ (1 - rateRatio γ β) - 1)) := by
  rw [closedFormPGF_def, branchingAux_zero_right]
  simp only [sub_zero, Real.one_rpow, mul_one, div_one]
  congr 1; ring

/-- Equality of the integral generating function `transformedPGF` and `closedFormPGF` for
$\gamma > 0$, $\beta > 0$, $\beta \ne \gamma$, $K > 0$, $t \ge 0$, and $s < 1$. -/
theorem transformedPGF_eq_closedFormPGF {θ γ β K t s : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hβγ : β ≠ γ) (hK : 0 < K) (ht : 0 ≤ t) (hs : s < 1) :
    transformedPGF θ γ β K t s = closedFormPGF θ γ β K t s := by
  have hA : branchingScale β K ≠ 0 := branchingScale_ne_zero hβ hK
  have h1sβ : (1 - s) ^ β ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hs) β).ne'
  have h1δ : 1 - rateRatio γ β ≠ 0 := one_sub_rateRatio_ne_zero hβ hβγ
  have hftc : (∫ u in (0 : ℝ)..t, (1 - mbpPGF β K u s) ^ γ) =
      (branchingScale β K * (1 - s) ^ γ / (1 - s) ^ β) *
        ((branchingAux β K t s ^ (1 - rateRatio γ β) - 1) / (1 - rateRatio γ β)) -
      (branchingScale β K * (1 - s) ^ γ / (1 - s) ^ β) *
        ((branchingAux β K 0 s ^ (1 - rateRatio γ β) - 1) / (1 - rateRatio γ β)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ (branchingScale β K * (1 - s) ^ γ / (1 - s) ^ β) *
        ((branchingAux β K u s ^ (1 - rateRatio γ β) - 1) / (1 - rateRatio γ β)))
      (fun u hu ↦ ?_) (intervalIntegrable_one_sub_mbpPGF_rpow hγ hβ hK ht hs.le)
    rw [uIcc_of_le ht] at hu
    have hBu : 0 < branchingAux β K u s := branchingAux_pos hβ hK hu.1 hs.le
    have hrpow := (hasDerivAt_time_branchingAux β K u s).rpow_const
      (p := 1 - rateRatio γ β) (Or.inl hBu.ne')
    have hprim := (((hrpow.sub_const 1).div_const (1 - rateRatio γ β)).const_mul
      (branchingScale β K * (1 - s) ^ γ / (1 - s) ^ β))
    refine hprim.congr_deriv ?_
    rw [one_sub_mbpPGF_rpow_eq hβ hK hu.1 hs.le,
      show 1 - rateRatio γ β - 1 = -rateRatio γ β by ring]
    field_simp [hA, h1sβ, h1δ]
  rw [branchingAux_zero_time, Real.one_rpow, sub_self, zero_div, mul_zero, sub_zero] at hftc
  rw [transformedPGF_def, closedFormPGF_def, hftc]
  congr 1; ring

/-- Explicit closed-form formula for `transformedPGF` when $\beta \ne \gamma$ and $s < 1$. -/
theorem transformedPGF_eq_of_ne {θ γ β K t s : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hβγ : β ≠ γ)
    (hK : 0 < K) (ht : 0 ≤ t) (hs : s < 1) :
    transformedPGF θ γ β K t s =
      Real.exp ((-θ * branchingScale β K * (1 - s) ^ γ / (1 - s) ^ β) *
        ((branchingAux β K t s ^ (1 - rateRatio γ β) - 1) / (1 - rateRatio γ β))) :=
  transformedPGF_eq_closedFormPGF hγ hβ hβγ hK ht hs

/-- Extinction probability at $s = 0$ in the unequal-index regime $\beta \ne \gamma$:
$\Phi(t, 0) = \exp\left(-\frac{\theta A}{1 - \delta}\left((1 + t / A)^{1 - \delta} - 1\right)
\right)$. -/
theorem transformedPGF_zero_right_of_ne {θ γ β K t : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hβγ : β ≠ γ) (hK : 0 < K) (ht : 0 ≤ t) :
    transformedPGF θ γ β K t 0 =
      Real.exp ((-θ * branchingScale β K / (1 - rateRatio γ β)) *
        ((1 + t / branchingScale β K) ^ (1 - rateRatio γ β) - 1)) := by
  rw [transformedPGF_eq_closedFormPGF hγ hβ hβγ hK ht zero_lt_one, closedFormPGF_zero_right]

end ClosedForm

/-! ### 3. Power-series expansion and convergence-radius counterexamples -/

section SeriesExpansion

/-- The $k$-th series summand (corresponding to index $j = k + 2 \ge 2$)
$x^{k+1} \frac{[-\delta]_{(k+1)\downarrow}}{(k + 2)!}$ in the power-series expansion of
$\log \Phi(t, s)$. -/
@[nolint defsWithUnderscore]
def transformedSeriesTerm (δ x : ℝ) (k : ℕ) : ℝ :=
  x ^ (k + 1) * descFactorial (-δ) (k + 1) / ((k + 2).factorial : ℝ)

/-- Definitional unfolding of `transformedSeriesTerm`. -/
theorem transformedSeriesTerm_def (δ x : ℝ) (k : ℕ) :
    transformedSeriesTerm δ x k =
      x ^ (k + 1) * descFactorial (-δ) (k + 1) / ((k + 2).factorial : ℝ) := (rfl)

/-- At $x = 0$, every term of `transformedSeriesTerm` vanishes. -/
@[simp, grind =]
theorem transformedSeriesTerm_zero_right (δ : ℝ) (k : ℕ) : transformedSeriesTerm δ 0 k = 0 := by
  simp [transformedSeriesTerm_def]

/-- Rising-factorial representation of `transformedSeriesTerm`:
$x^{k+1} \frac{[-\delta]_{(k+1)\downarrow}}{(k + 2)!} =
(-1)^{k+1} x^{k+1} \frac{[\delta]_{(k+1)\uparrow}}{(k + 2)!}$. -/
theorem transformedSeriesTerm_eq_ascFactorial (δ x : ℝ) (k : ℕ) :
    transformedSeriesTerm δ x k =
      (-1 : ℝ) ^ (k + 1) * x ^ (k + 1) * ascFactorial δ (k + 1) / ((k + 2).factorial : ℝ) := by
  rw [transformedSeriesTerm_def, descFactorial_neg_eq]; ring

private theorem hasSum_binomial_descFactorial (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ n * descFactorial a n / (n.factorial : ℝ)) ((1 + x) ^ a) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one, Real.norm_eq_abs]
  have hraw := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hmem
  rw [zero_add] at hraw
  refine hraw.congr_fun fun n ↦ ?_
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    ← descFactorial_div_factorial_eq_choose]
  ring

/-- Absolute summability of `transformedSeriesTerm δ x` inside the open unit disk $|x| < 1$. -/
theorem summable_transformedSeriesTerm (δ : ℝ) {x : ℝ} (hx : |x| < 1) :
    Summable (transformedSeriesTerm δ x) := by
  have hbin : Summable (fun k : ℕ ↦ x ^ (k + 1) * descFactorial (-δ) (k + 1) /
      ((k + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr (hasSum_binomial_descFactorial (-δ) hx).summable
  refine Summable.of_norm_bounded hbin.norm fun k ↦ ?_
  rw [transformedSeriesTerm_def, norm_div, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  have hfac_le : (((k + 1).factorial : ℕ) : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ (k + 1))
  exact div_le_div_of_nonneg_left (norm_nonneg _) hfac_pos hfac_le

/-- Binomial antiderivative power-series identity for $1 - \delta \ne 0$ and $|x| < 1$:
$\sum_{j=0}^\infty x^{j+1} \frac{[-\delta]_{j\downarrow}}{(j + 1)!} =
\frac{(1 + x)^{1 - \delta} - 1}{1 - \delta}$. -/
theorem hasSum_pow_mul_descFactorial_div_factorial {δ x : ℝ} (hδ : 1 - δ ≠ 0) (hx : |x| < 1) :
    HasSum (fun j : ℕ ↦ x ^ (j + 1) * descFactorial (-δ) j / ((j + 1).factorial : ℝ))
      (((1 + x) ^ (1 - δ) - 1) / (1 - δ)) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_binomial_descFactorial (1 - δ) hx)
  simp only [Finset.sum_range_one, pow_zero, descFactorial_zero, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_one] at hshift
  refine (hshift.div_const (1 - δ)).congr_fun fun j ↦ ?_
  rw [descFactorial_one_sub_eq_mul (Nat.le_add_left 1 j), Nat.add_sub_cancel]
  have hfac : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hδ, hfac]

/-- Exact sum of `transformedSeriesTerm δ x` for $1 - \delta \ne 0$, $x \ne 0$, and $|x| < 1$:
$\sum_{k=0}^\infty x^{k+1} \frac{[-\delta]_{(k+1)\downarrow}}{(k + 2)!} =
\frac{(1 + x)^{1 - \delta} - 1}{x (1 - \delta)} - 1$. -/
theorem hasSum_transformedSeriesTerm {δ x : ℝ} (hδ : 1 - δ ≠ 0) (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum (transformedSeriesTerm δ x) (((1 + x) ^ (1 - δ) - 1) / (x * (1 - δ)) - 1) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_pow_mul_descFactorial_div_factorial hδ hx)
  simp only [Finset.sum_range_one, zero_add, pow_one, descFactorial_zero, Nat.factorial_one,
    Nat.cast_one, mul_one, div_one] at hshift
  have hdiv := hshift.div_const x
  have hrhs : (((1 + x) ^ (1 - δ) - 1) / (1 - δ) - x) / x =
      ((1 + x) ^ (1 - δ) - 1) / (x * (1 - δ)) - 1 := by
    field_simp [hδ, hx0]
  rw [hrhs] at hdiv
  refine hdiv.congr_fun fun k ↦ ?_
  rw [transformedSeriesTerm_def, pow_succ' x (k + 1)]
  have hfac : (((k + 2).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hx0, hfac]

/-- Power-series representation of `transformedPGF` in the unequal-index regime $\beta \ne \gamma$
under the convergence-radius condition $\frac{t (1 - s)^\beta}{A} < 1$: for $\gamma > 0$,
$\beta > 0$, $\beta \ne \gamma$, $K > 0$, $t \ge 0$, $s \le 1$, and
$\frac{t (1 - s)^\beta}{A} < 1$,
$\Phi(t, s) = \exp\left(-\theta t (1 - s)^\gamma \left(1 + \sum_{k=0}^\infty
\left(\frac{(1 - s)^\beta t}{A}\right)^{k+1} \frac{[-\delta]_{(k+1)\downarrow}}{(k + 2)!}\right)
\right)$. -/
theorem transformedPGF_eq_exp_series {θ γ β K t s : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hβγ : β ≠ γ)
    (hK : 0 < K) (ht : 0 ≤ t) (hs : s ≤ 1)
    (hconv : t * (1 - s) ^ β / branchingScale β K < 1) :
    transformedPGF θ γ β K t s =
      Real.exp (-θ * t * (1 - s) ^ γ *
        (1 + ∑' k : ℕ, ((1 - s) ^ β * t / branchingScale β K) ^ (k + 1) *
          descFactorial (-rateRatio γ β) (k + 1) / ((k + 2).factorial : ℝ))) := by
  rcases hs.eq_or_lt with rfl | hslt
  · simp [transformedPGF_one_right hγ, Real.zero_rpow hγ.ne']
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  · have hA : 0 < branchingScale β K := branchingScale_pos hβ hK
    have h1s : 0 < 1 - s := sub_pos.mpr hslt
    have h1sβ : 0 < (1 - s) ^ β := Real.rpow_pos_of_pos h1s β
    have h1δ : 1 - rateRatio γ β ≠ 0 := one_sub_rateRatio_ne_zero hβ hβγ
    let x : ℝ := (1 - s) ^ β * t / branchingScale β K
    have hx_eq : x = t * (1 - s) ^ β / branchingScale β K := by dsimp [x]; ring
    have hx_pos : 0 < x := div_pos (mul_pos h1sβ htpos) hA
    have hx_abs : |x| < 1 := by rw [abs_of_pos hx_pos, hx_eq]; exact hconv
    have htsum : (∑' k : ℕ, x ^ (k + 1) *
        descFactorial (-rateRatio γ β) (k + 1) / ((k + 2).factorial : ℝ)) =
        ((1 + x) ^ (1 - rateRatio γ β) - 1) / (x * (1 - rateRatio γ β)) - 1 :=
      (hasSum_transformedSeriesTerm h1δ hx_pos.ne' hx_abs).tsum_eq
    have h1x : 1 + x = branchingAux β K t s := by rw [hx_eq, branchingAux_def]
    rw [transformedPGF_eq_of_ne hγ hβ hβγ hK htpos.le hslt]
    change _ = Real.exp (-θ * t * (1 - s) ^ γ *
      (1 + ∑' k : ℕ, x ^ (k + 1) * descFactorial (-rateRatio γ β) (k + 1) /
        ((k + 2).factorial : ℝ)))
    rw [htsum, add_sub_cancel, h1x]
    congr 1
    dsimp [x]
    field_simp [hA.ne', h1sβ.ne', htpos.ne', h1δ]

private theorem mul_factorial_le_ascFactorial_succ {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    δ * (k.factorial : ℝ) ≤ ascFactorial δ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascFactorial_succ, Nat.factorial_succ, Nat.cast_mul]
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ δ + ((k + 1 : ℕ) : ℝ) := by linarith
    calc
      δ * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) =
          (δ * (k.factorial : ℝ)) * ((k + 1 : ℕ) : ℝ) := by ring
      _ ≤ ascFactorial δ (k + 1) * (δ + ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul ih hk_le (Nat.cast_nonneg _) (ascFactorial_pos hδ (k + 1)).le

/-- Outside the closed unit disk ($x > 1$), the unequal-index power series diverges for every
$\delta > 0$. -/
theorem not_summable_transformedSeries_of_one_lt {δ x : ℝ} (hδ : 0 < δ) (hx : 1 < x) :
    ¬ Summable (fun k : ℕ ↦
        x ^ (k + 1) * descFactorial (-δ) (k + 1) / ((k + 2).factorial : ℝ)) := by
  intro hsum
  have hx0 : 0 < x := zero_lt_one.trans hx
  have htend : Tendsto
      (fun k : ℕ ↦ ‖x ^ (k + 1) * descFactorial (-δ) (k + 1) / ((k + 2).factorial : ℝ)‖)
      atTop (𝓝 0) := hsum.norm.tendsto_atTop_zero
  have hpow : Tendsto (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) ^ 2 / x ^ (k + 2))) atTop (𝓝 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt 2 hx).comp (tendsto_add_atTop_nat 2)
  have hprod : Tendsto
      (fun k : ℕ ↦ ‖x ^ (k + 1) * descFactorial (-δ) (k + 1) / ((k + 2).factorial : ℝ)‖ *
        (((k + 2 : ℕ) : ℝ) ^ 2 / x ^ (k + 2)))
      atTop (𝓝 0) := by
    simpa using htend.mul hpow
  have hlower : ∀ k : ℕ, δ / x ≤
      ‖x ^ (k + 1) * descFactorial (-δ) (k + 1) / ((k + 2).factorial : ℝ)‖ *
        (((k + 2 : ℕ) : ℝ) ^ 2 / x ^ (k + 2)) := fun k ↦ by
    have hasc : 0 < ascFactorial δ (k + 1) := ascFactorial_pos hδ (k + 1)
    have hnorm : ‖x ^ (k + 1) * descFactorial (-δ) (k + 1) / ((k + 2).factorial : ℝ)‖ =
        x ^ (k + 1) * ascFactorial δ (k + 1) / ((k + 2).factorial : ℝ) := by
      rw [descFactorial_neg_eq, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg,
        norm_one, one_pow, one_mul, Real.norm_of_nonneg hx0.le, Real.norm_of_nonneg hasc.le,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
    rw [hnorm]
    have hfac_eq : (((k + 2).factorial : ℕ) : ℝ) =
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
      push_cast; ring
    have hk_sq : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by push_cast; linarith) (Nat.cast_nonneg _)
    have hnum : δ * (((k + 2).factorial : ℕ) : ℝ) ≤
        ascFactorial δ (k + 1) * ((k + 2 : ℕ) : ℝ) ^ 2 := by
      calc
        δ * (((k + 2).factorial : ℕ) : ℝ) =
            (δ * (k.factorial : ℝ)) * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          rw [hfac_eq]; ring
        _ ≤ ascFactorial δ (k + 1) * ((k + 2 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul (mul_factorial_le_ascFactorial_succ hδ k) hk_sq (by positivity) hasc.le
    have hfac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (k + 2))
    rw [pow_succ x (k + 1)]
    have hsimp : (x ^ (k + 1) * ascFactorial δ (k + 1) / ((k + 2).factorial : ℝ)) *
        (((k + 2 : ℕ) : ℝ) ^ 2 / (x ^ (k + 1) * x)) =
        (ascFactorial δ (k + 1) * ((k + 2 : ℕ) : ℝ) ^ 2) /
          (((k + 2).factorial : ℝ) * x) := by
      have hxpow1 : x ^ (k + 1) ≠ 0 := (pow_pos hx0 (k + 1)).ne'
      field_simp [hfac_pos.ne', hx0.ne', hxpow1]
    rw [hsimp, div_le_div_iff₀ hx0 (mul_pos hfac_pos hx0)]
    nlinarith
  have hle : δ / x ≤ 0 := ge_of_tendsto' hprod hlower
  linarith [div_pos hδ hx0]

/-- Divergence of `transformedSeriesTerm δ x` when $\delta > 0$ and $x > 1$. -/
theorem not_summable_transformedSeriesTerm_of_one_lt {δ x : ℝ} (hδ : 0 < δ) (hx : 1 < x) :
    ¬ Summable (transformedSeriesTerm δ x) :=
  not_summable_transformedSeries_of_one_lt hδ hx

/-- Standing-assumption counterexample at $\beta = 1/2$, $\gamma = 1/4$, $K = 3$, $t = 2$,
$s = 0$ (satisfying $0 < \gamma < 1$, $0 < \beta < 1$, $\beta \ne \gamma$, $K > 0$, $t > 0$, and
$|s| \le 1$, with $\frac{(1 - s)^\beta t}{A} = 2 > 1$) showing that the series in the unequal-index
expansion is not summable without the convergence-radius hypothesis
$\frac{t (1 - s)^\beta}{A} < 1$. -/
theorem not_summable_transformedSeries_counterexample :
    ¬ Summable (fun k : ℕ ↦
        (((1 : ℝ) - 0) ^ (1 / 2 : ℝ) * 2 / branchingScale (1 / 2) 3) ^ (k + 1) *
          descFactorial (-rateRatio (1 / 4) (1 / 2)) (k + 1) / ((k + 2).factorial : ℝ)) := by
  have hx : ((1 : ℝ) - 0) ^ (1 / 2 : ℝ) * 2 / branchingScale (1 / 2) 3 = 2 := by
    rw [branchingScale_def]; norm_num
  have hδ : rateRatio (1 / 4 : ℝ) (1 / 2) = 1 / 2 := by
    rw [rateRatio_def]; norm_num
  rw [hx, hδ]
  exact not_summable_transformedSeries_of_one_lt (by norm_num) (by norm_num)

/-- At $\theta = 1$, $\gamma = 1/4$, $\beta = 1/2$, $K = 3$, $t = 2$, $s = 0$, the left- and
right-hand sides of the power-series formula disagree even under totalized `tsum` evaluation. -/
theorem transformedPGF_ne_exp_series_counterexample :
    transformedPGF 1 (1 / 4) (1 / 2) 3 2 0 ≠
      Real.exp (-1 * 2 * ((1 : ℝ) - 0) ^ (1 / 4 : ℝ) *
        (1 + ∑' k : ℕ, (((1 : ℝ) - 0) ^ (1 / 2 : ℝ) * 2 / branchingScale (1 / 2) 3) ^ (k + 1) *
          descFactorial (-rateRatio (1 / 4) (1 / 2)) (k + 1) / ((k + 2).factorial : ℝ))) := by
  rw [tsum_eq_zero_of_not_summable not_summable_transformedSeries_counterexample,
    transformedPGF_zero_right_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
  have hA : branchingScale (1 / 2 : ℝ) 3 = 1 := by rw [branchingScale_def]; norm_num
  have hδ : rateRatio (1 / 4 : ℝ) (1 / 2) = 1 / 2 := by rw [rateRatio_def]; norm_num
  rw [hA, hδ]
  intro heq
  have hexp := Real.exp_injective heq
  have h3 : ((1 : ℝ) + 2 / 1) ^ ((1 : ℝ) - 1 / 2) = (3 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
  have hrhs : -1 * 2 * ((1 : ℝ) - 0) ^ (1 / 4 : ℝ) * (1 + 0) = -2 := by norm_num
  rw [h3, hrhs] at hexp
  have h3_eq : (3 : ℝ) ^ (1 / 2 : ℝ) = 2 := by linarith
  have hsq : ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = (2 : ℝ) ^ (2 : ℕ) := by rw [h3_eq]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at hsq
  norm_num at hsq

end SeriesExpansion

/-! ### 4. Continuity and boundary limit as $s \to 1$ -/

section BoundaryLimit

/-- Continuity of `s ↦ transformedPGF θ γ β K t s` on $(-\infty, 1]$ for $\gamma > 0$, $\beta > 0$,
$K > 0$, and $t \ge 0$. -/
theorem continuousOn_transformedPGF_Iic {θ γ β K t : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hK : 0 < K)
    (ht : 0 ≤ t) : ContinuousOn (transformedPGF θ γ β K t) (Iic 1) := by
  intro s₀ (hs₀ : s₀ ≤ 1)
  have hmem : Icc (s₀ - 1) 1 ∈ 𝓝[Iic 1] s₀ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ici (s₀ - 1), Ici_mem_nhds (by linarith), fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
  have hint_cont : ContinuousWithinAt
      (fun s : ℝ ↦ ∫ u in (0 : ℝ)..t, (1 - mbpPGF β K u s) ^ γ) (Iic 1) s₀ := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _ ↦ (2 - s₀) ^ γ) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ 1)
      rw [Set.uIoc_of_le ht]
      exact (intervalIntegrable_one_sub_mbpPGF_rpow hγ hβ hK ht hs).1.aestronglyMeasurable
    · filter_upwards [hmem] with s hs
      refine Eventually.of_forall fun u hu ↦ ?_
      rw [Set.uIoc_of_le ht] at hu
      have hnonneg : 0 ≤ 1 - mbpPGF β K u s := one_sub_mbpPGF_nonneg hβ hK hu.1.le hs.2
      have hB : 1 ≤ branchingAux β K u s := one_le_branchingAux hβ hK hu.1.le hs.2
      have hpow_le : branchingAux β K u s ^ (-1 / β) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hB
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ.le)
      have h1F_le : 1 - mbpPGF β K u s ≤ 2 - s₀ := by
        rw [mbpPGF_def, sub_sub_cancel]
        have hmul : (1 - s) * branchingAux β K u s ^ (-1 / β) ≤ (1 - s) * 1 :=
          mul_le_mul_of_nonneg_left hpow_le (sub_nonneg.mpr hs.2)
        linarith [hs.1]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnonneg γ)]
      exact Real.rpow_le_rpow hnonneg h1F_le hγ.le
    · refine Eventually.of_forall fun u hu ↦ ?_
      rw [Set.uIoc_of_le ht] at hu
      have hsub_cont : ContinuousOn (fun s : ℝ ↦ 1 - s) (Iic 1) :=
        continuousOn_const.sub continuousOn_id
      have hB_cont : ContinuousOn (fun s : ℝ ↦ branchingAux β K u s) (Iic 1) := by
        simp_rw [branchingAux_def]
        exact continuousOn_const.add (((continuousOn_const.mul
          (hsub_cont.rpow_const fun _ _ ↦ Or.inr hβ.le))).div_const _)
      have h1F_cont : ContinuousOn (fun s : ℝ ↦ 1 - mbpPGF β K u s) (Iic 1) := by
        simp_rw [mbpPGF_def, sub_sub_cancel]
        exact hsub_cont.mul (hB_cont.rpow_const fun s (hs : s ≤ 1) ↦
          Or.inl (branchingAux_pos hβ hK hu.1.le hs).ne')
      exact (h1F_cont.rpow_const fun _ _ ↦ Or.inr hγ.le) s₀ hs₀
  have hmul_cont : ContinuousWithinAt
      (fun s : ℝ ↦ (-θ) * ∫ u in (0 : ℝ)..t, (1 - mbpPGF β K u s) ^ γ) (Iic 1) s₀ :=
    continuousWithinAt_const.mul hint_cont
  have hexp_cont := Real.continuous_exp.continuousAt.comp_continuousWithinAt hmul_cont
  rwa [funext (transformedPGF_def θ γ β K t)]

/-- Continuity of `s ↦ transformedPGF θ γ β K t s` on $[-1, 1]$ for $\gamma > 0$, $\beta > 0$,
$K > 0$, and $t \ge 0$. -/
theorem continuousOn_transformedPGF_Icc {θ γ β K t : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hK : 0 < K)
    (ht : 0 ≤ t) : ContinuousOn (transformedPGF θ γ β K t) (Icc (-1) 1) :=
  (continuousOn_transformedPGF_Iic hγ hβ hK ht).mono Icc_subset_Iic_self

/-- Boundary limit $\lim_{s \to 1, s \le 1} \Phi(t, s) = 1$ for fixed $t \ge 0$. -/
theorem tendsto_transformedPGF_nhdsLE_one {θ γ β K t : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hK : 0 < K)
    (ht : 0 ≤ t) : Tendsto (transformedPGF θ γ β K t) (𝓝[≤] 1) (𝓝 1) := by
  have hcont := (continuousOn_transformedPGF_Iic (θ := θ) hγ hβ hK ht 1 le_rfl).tendsto
  rwa [transformedPGF_one_right hγ] at hcont

/-- Left-hand boundary limit $\lim_{s \to 1^-} \Phi(t, s) = 1$ for fixed $t \ge 0$. -/
theorem tendsto_transformedPGF_nhdsLT_one {θ γ β K t : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hK : 0 < K)
    (ht : 0 ≤ t) : Tendsto (transformedPGF θ γ β K t) (𝓝[<] 1) (𝓝 1) :=
  (tendsto_transformedPGF_nhdsLE_one hγ hβ hK ht).mono_left (nhdsWithin_mono 1 Iio_subset_Iic_self)

end BoundaryLimit

/-! ### 5. Partial differential equation for $\Phi(t, s)$ -/

section PDE

/-- Time derivative of `u ↦ transformedPGF θ γ β K u s` for $\gamma > 0$, $\beta > 0$, $K > 0$,
$t \ge 0$, and $s \le 1$:
$\partial_t \Phi(t, s) = -\theta (1 - F(t, s))^\gamma \Phi(t, s)$. -/
theorem hasDerivAt_time_transformedPGF {θ γ β K t s : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hK : 0 < K)
    (ht : 0 ≤ t) (hs : s ≤ 1) :
    HasDerivAt (fun u ↦ transformedPGF θ γ β K u s)
      (-θ * (1 - mbpPGF β K t s) ^ γ * transformedPGF θ γ β K t s) t := by
  let S : Set ℝ := {u : ℝ | 0 < branchingAux β K u s}
  have hB_cont : Continuous (fun u : ℝ ↦ branchingAux β K u s) := by
    simp_rw [branchingAux_def]; fun_prop
  have hS_open : IsOpen S := isOpen_lt continuous_const hB_cont
  have htS : t ∈ S := branchingAux_pos hβ hK ht hs
  have hS_nhds : S ∈ 𝓝 t := hS_open.mem_nhds htS
  have hcont_S : ContinuousOn (fun u : ℝ ↦ (1 - mbpPGF β K u s) ^ γ) S := by
    have h1F : ContinuousOn (fun u : ℝ ↦ 1 - mbpPGF β K u s) S := by
      simp_rw [mbpPGF_def, sub_sub_cancel]
      exact continuousOn_const.mul (hB_cont.continuousOn.rpow_const fun u (hu : 0 < _) ↦
        Or.inl hu.ne')
    exact h1F.rpow_const fun _ _ ↦ Or.inr hγ.le
  have hcontAt : ContinuousAt (fun u : ℝ ↦ (1 - mbpPGF β K u s) ^ γ) t :=
    hcont_S.continuousAt hS_nhds
  have hint_deriv : HasDerivAt (fun u ↦ ∫ v in (0 : ℝ)..u, (1 - mbpPGF β K v s) ^ γ)
      ((1 - mbpPGF β K t s) ^ γ) t :=
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_one_sub_mbpPGF_rpow hγ hβ hK ht hs)
      (hcont_S.stronglyMeasurableAtFilter hS_open t htS) hcontAt
  have hexp := (hint_deriv.const_mul (-θ)).exp
  simpa only [transformedPGF_def, mul_comm (Real.exp _) _] using hexp

/-- Pointwise time `deriv` of `transformedPGF`. -/
theorem deriv_time_transformedPGF {θ γ β K t s : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hK : 0 < K)
    (ht : 0 ≤ t) (hs : s ≤ 1) :
    deriv (fun u ↦ transformedPGF θ γ β K u s) t =
      -θ * (1 - mbpPGF β K t s) ^ γ * transformedPGF θ γ β K t s :=
  (hasDerivAt_time_transformedPGF hγ hβ hK ht hs).deriv

/-- Time derivative of `u ↦ closedFormPGF θ γ β K u s` for $\beta > 0$, $\beta \ne \gamma$,
$K > 0$, $t \ge 0$, and $s < 1$. -/
theorem hasDerivAt_time_closedFormPGF {θ γ β K t s : ℝ} (hβ : 0 < β) (hβγ : β ≠ γ) (hK : 0 < K)
    (ht : 0 ≤ t) (hs : s < 1) :
    HasDerivAt (fun u ↦ closedFormPGF θ γ β K u s)
      (-θ * (1 - mbpPGF β K t s) ^ γ * closedFormPGF θ γ β K t s) t := by
  have hA : branchingScale β K ≠ 0 := branchingScale_ne_zero hβ hK
  have h1sβ : (1 - s) ^ β ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hs) β).ne'
  have h1δ : 1 - rateRatio γ β ≠ 0 := one_sub_rateRatio_ne_zero hβ hβγ
  have hBt : 0 < branchingAux β K t s := branchingAux_pos hβ hK ht hs.le
  have hrpow := (hasDerivAt_time_branchingAux β K t s).rpow_const
    (p := 1 - rateRatio γ β) (Or.inl hBt.ne')
  have harg := (((hrpow.sub_const 1).div_const (1 - rateRatio γ β)).const_mul
    (-θ * branchingScale β K * (1 - s) ^ γ / (1 - s) ^ β))
  refine harg.exp.congr_deriv ?_
  rw [← closedFormPGF_def, one_sub_mbpPGF_rpow_eq hβ hK ht hs.le,
    show 1 - rateRatio γ β - 1 = -rateRatio γ β by ring]
  field_simp [hA, h1sβ, h1δ]

/-- Pointwise time `deriv` of `closedFormPGF`. -/
theorem deriv_time_closedFormPGF {θ γ β K t s : ℝ} (hβ : 0 < β) (hβγ : β ≠ γ) (hK : 0 < K)
    (ht : 0 ≤ t) (hs : s < 1) :
    deriv (fun u ↦ closedFormPGF θ γ β K u s) t =
      -θ * (1 - mbpPGF β K t s) ^ γ * closedFormPGF θ γ β K t s :=
  (hasDerivAt_time_closedFormPGF hβ hβγ hK ht hs).deriv

/-- Space derivative of `closedFormPGF θ γ β K t` at $s < 1$ for $\beta > 0$, $\beta \ne \gamma$,
$K > 0$, and $t \ge 0$:
$\partial_s \Phi(t, s) = \theta A \beta (1 - s)^{\gamma - \beta - 1} (1 - B(t, s)^{-\delta})
\Phi(t, s)$. -/
theorem hasDerivAt_space_closedFormPGF {θ γ β K t s : ℝ} (hβ : 0 < β) (hβγ : β ≠ γ) (hK : 0 < K)
    (ht : 0 ≤ t) (hs : s < 1) :
    HasDerivAt (closedFormPGF θ γ β K t)
      (θ * branchingScale β K * β * (1 - s) ^ (γ - β - 1) *
        (1 - branchingAux β K t s ^ (-rateRatio γ β)) * closedFormPGF θ γ β K t s) s := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hA : branchingScale β K ≠ 0 := branchingScale_ne_zero hβ hK
  have h1δ : 1 - rateRatio γ β ≠ 0 := one_sub_rateRatio_ne_zero hβ hβγ
  have hBt : 0 < branchingAux β K t s := branchingAux_pos hβ hK ht hs.le
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
  have hd_ratio : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (γ - β))
      (-1 * (γ - β) * (1 - s) ^ (γ - β - 1)) s :=
    hsub.rpow_const (Or.inl h1s.ne')
  have hd_Bpow : HasDerivAt (fun x : ℝ ↦ branchingAux β K t x ^ (1 - rateRatio γ β) - 1)
      ((-t * β * (1 - s) ^ (β - 1) / branchingScale β K) * (1 - rateRatio γ β) *
        branchingAux β K t s ^ (-rateRatio γ β)) s := by
    simpa [show 1 - rateRatio γ β - 1 = -rateRatio γ β by ring] using
      ((hasDerivAt_space_branchingAux (β := β) (K := K) (t := t) hs).rpow_const
        (p := 1 - rateRatio γ β) (Or.inl hBt.ne')).sub_const 1
  let g : ℝ → ℝ := fun x ↦ (-θ * branchingScale β K / (1 - rateRatio γ β)) *
    ((1 - x) ^ (γ - β) * (branchingAux β K t x ^ (1 - rateRatio γ β) - 1))
  have hd_exp : HasDerivAt (fun x ↦ Real.exp (g x))
      (Real.exp (g s) * ((-θ * branchingScale β K / (1 - rateRatio γ β)) *
        ((-1 * (γ - β) * (1 - s) ^ (γ - β - 1)) *
          (branchingAux β K t s ^ (1 - rateRatio γ β) - 1) +
        (1 - s) ^ (γ - β) * ((-t * β * (1 - s) ^ (β - 1) / branchingScale β K) *
          (1 - rateRatio γ β) * branchingAux β K t s ^ (-rateRatio γ β))))) s :=
    ((hd_ratio.mul hd_Bpow).const_mul (-θ * branchingScale β K / (1 - rateRatio γ β))).exp
  have heq : (fun x ↦ Real.exp (g x)) =ᶠ[𝓝 s] closedFormPGF θ γ β K t := by
    filter_upwards [Iio_mem_nhds hs] with x (hx : x < 1)
    dsimp [g]
    rw [closedFormPGF_def, Real.rpow_sub (sub_pos.mpr hx)]
    congr 1; ring
  refine (hd_exp.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hg_s : Real.exp (g s) = closedFormPGF θ γ β K t s := heq.self_of_nhds
  have hpow_comb : (1 - s) ^ (γ - β) * (1 - s) ^ (β - 1) = (1 - s) ^ (γ - 1) := by
    rw [← Real.rpow_add h1s]; congr 1; ring
  have hpow_split : (1 - s) ^ (γ - 1) = (1 - s) ^ (γ - β - 1) * (1 - s) ^ β := by
    rw [← Real.rpow_add h1s]; congr 1; ring
  have hB_split : branchingAux β K t s ^ (1 - rateRatio γ β) =
      branchingAux β K t s * branchingAux β K t s ^ (-rateRatio γ β) := by
    rw [show 1 - rateRatio γ β = 1 + -rateRatio γ β by ring, Real.rpow_add hBt, Real.rpow_one]
  have hγβ' : -1 * (γ - β) = β * (1 - rateRatio γ β) := by
    rw [rateRatio_def]; field_simp [hβ.ne']; ring
  have hmid : (1 - s) ^ (γ - β) *
      ((-t * β * (1 - s) ^ (β - 1) / branchingScale β K) * (1 - rateRatio γ β) *
        branchingAux β K t s ^ (-rateRatio γ β)) =
      -t * β * (1 - rateRatio γ β) * ((1 - s) ^ (γ - β - 1) * (1 - s) ^ β) /
        branchingScale β K * branchingAux β K t s ^ (-rateRatio γ β) := by
    rw [← hpow_split, ← hpow_comb]; ring
  rw [hg_s, hγβ', hmid, hB_split, branchingAux_def]
  field_simp [hA, h1δ]; ring

/-- Pointwise space `deriv` of `closedFormPGF` at $s < 1$. -/
theorem deriv_space_closedFormPGF {θ γ β K t s : ℝ} (hβ : 0 < β) (hβγ : β ≠ γ) (hK : 0 < K)
    (ht : 0 ≤ t) (hs : s < 1) :
    deriv (closedFormPGF θ γ β K t) s =
      θ * branchingScale β K * β * (1 - s) ^ (γ - β - 1) *
        (1 - branchingAux β K t s ^ (-rateRatio γ β)) * closedFormPGF θ γ β K t s :=
  (hasDerivAt_space_closedFormPGF hβ hβγ hK ht hs).deriv

/-- Partial differential equation for `closedFormPGF` when $\beta \ne \gamma$ and $s < 1$:
$\partial_t \Phi(t, s) = -\varphi(s) \Phi(t, s) + f(s) \partial_s \Phi(t, s)$. -/
theorem deriv_time_closedFormPGF_eq {θ γ β K t s : ℝ} (hβ : 0 < β) (hβγ : β ≠ γ) (hK : 0 < K)
    (ht : 0 ≤ t) (hs : s < 1) :
    deriv (fun u ↦ closedFormPGF θ γ β K u s) t =
      -immInfGen θ γ s * closedFormPGF θ γ β K t s +
        branchingInfGen β K s * deriv (closedFormPGF θ γ β K t) s := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hA : branchingScale β K ≠ 0 := branchingScale_ne_zero hβ hK
  rw [deriv_time_closedFormPGF hβ hβγ hK ht hs, deriv_space_closedFormPGF hβ hβγ hK ht hs,
    one_sub_mbpPGF_rpow_eq hβ hK ht hs.le, immInfGen_eq,
    branchingInfGen_eq_div_branchingScale hβ hK]
  have hpow : (1 - s) ^ (1 + β) * (1 - s) ^ (γ - β - 1) = (1 - s) ^ γ := by
    rw [← Real.rpow_add h1s]; congr 1; ring
  have hterm : ((1 - s) ^ (1 + β) / (branchingScale β K * β)) *
      (θ * branchingScale β K * β * (1 - s) ^ (γ - β - 1) *
        (1 - branchingAux β K t s ^ (-rateRatio γ β)) * closedFormPGF θ γ β K t s) =
      θ * ((1 - s) ^ (1 + β) * (1 - s) ^ (γ - β - 1)) *
        (1 - branchingAux β K t s ^ (-rateRatio γ β)) * closedFormPGF θ γ β K t s := by
    field_simp [hA, hβ.ne']
  rw [hterm, hpow]; ring

/-- Space derivative of `transformedPGF θ γ β K t` at $s < 1$ for all $\gamma > 0$, $\beta > 0$,
$K > 0$, and $t \ge 0$:
$\partial_s \Phi(t, s) = \theta A \beta (1 - s)^{\gamma - \beta - 1} (1 - B(t, s)^{-\delta})
\Phi(t, s)$. -/
theorem hasDerivAt_space_transformedPGF {θ γ β K t s : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hK : 0 < K)
    (ht : 0 ≤ t) (hs : s < 1) :
    HasDerivAt (transformedPGF θ γ β K t)
      (θ * branchingScale β K * β * (1 - s) ^ (γ - β - 1) *
        (1 - branchingAux β K t s ^ (-rateRatio γ β)) * transformedPGF θ γ β K t s) s := by
  by_cases hβγ : β = γ
  · subst hβγ
    have h1s : 0 < 1 - s := sub_pos.mpr hs
    have hA : branchingScale β K ≠ 0 := branchingScale_ne_zero hβ hK
    have hBt : 0 < branchingAux β K t s := branchingAux_pos hβ hK ht hs.le
    have heq : (fun x ↦ branchingAux β K t x ^ (-(θ * branchingScale β K))) =ᶠ[𝓝 s]
        transformedPGF θ β β K t := by
      filter_upwards [Iio_mem_nhds hs] with x (hx : x < 1)
      have hBx : 0 < branchingAux β K t x := branchingAux_pos hβ hK ht hx.le
      rw [transformedPGF_eq_of_eq hβ hK ht hx.le rfl, one_div, Real.inv_rpow hBx.le,
        Real.rpow_neg hBx.le]
    have hd_diag := (hasDerivAt_space_branchingAux (β := β) (K := K) (t := t) hs).rpow_const
      (p := -(θ * branchingScale β K)) (Or.inl hBt.ne')
    refine (hd_diag.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    have hval : branchingAux β K t s ^ (-(θ * branchingScale β K)) =
        transformedPGF θ β β K t s := heq.self_of_nhds
    have hpow_B : branchingAux β K t s ^ (-(θ * branchingScale β K) - 1) =
        branchingAux β K t s ^ (-(θ * branchingScale β K)) * (branchingAux β K t s)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hBt, Real.rpow_neg_one]
    have hpow_s : (1 - s) ^ (β - 1) = (1 - s) ^ (β - β - 1) * (1 - s) ^ β := by
      rw [← Real.rpow_add h1s]; congr 1; ring
    rw [hpow_B, hval, (rateRatio_eq_one_iff hβ).mpr rfl, Real.rpow_neg_one, hpow_s]
    have h1B : 1 - (branchingAux β K t s)⁻¹ =
        (t * (1 - s) ^ β / branchingScale β K) * (branchingAux β K t s)⁻¹ := by
      have hsubB : branchingAux β K t s - 1 = t * (1 - s) ^ β / branchingScale β K := by
        rw [branchingAux_def]; ring
      rw [← hsubB]; field_simp [hBt.ne']
    rw [h1B]
    field_simp [hA]
  · have heq : closedFormPGF θ γ β K t =ᶠ[𝓝 s] transformedPGF θ γ β K t := by
      filter_upwards [Iio_mem_nhds hs] with x (hx : x < 1)
      exact (transformedPGF_eq_closedFormPGF hγ hβ hβγ hK ht hx).symm
    rw [transformedPGF_eq_closedFormPGF hγ hβ hβγ hK ht hs]
    exact (hasDerivAt_space_closedFormPGF hβ hβγ hK ht hs).congr_of_eventuallyEq heq.symm

/-- Pointwise space `deriv` of `transformedPGF` at $s < 1$. -/
theorem deriv_space_transformedPGF {θ γ β K t s : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hK : 0 < K)
    (ht : 0 ≤ t) (hs : s < 1) :
    deriv (transformedPGF θ γ β K t) s =
      θ * branchingScale β K * β * (1 - s) ^ (γ - β - 1) *
        (1 - branchingAux β K t s ^ (-rateRatio γ β)) * transformedPGF θ γ β K t s :=
  (hasDerivAt_space_transformedPGF hγ hβ hK ht hs).deriv

/-- Partial differential equation for `transformedPGF` across all parameter regimes $\gamma > 0$,
$\beta > 0$, $K > 0$, $t \ge 0$, and $s < 1$:
$\partial_t \Phi(t, s) = -\varphi(s) \Phi(t, s) + f(s) \partial_s \Phi(t, s)$. -/
theorem deriv_time_transformedPGF_eq {θ γ β K t s : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hK : 0 < K)
    (ht : 0 ≤ t) (hs : s < 1) :
    deriv (fun u ↦ transformedPGF θ γ β K u s) t =
      -immInfGen θ γ s * transformedPGF θ γ β K t s +
        branchingInfGen β K s * deriv (transformedPGF θ γ β K t) s := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hA : branchingScale β K ≠ 0 := branchingScale_ne_zero hβ hK
  rw [deriv_time_transformedPGF hγ hβ hK ht hs.le, deriv_space_transformedPGF hγ hβ hK ht hs,
    one_sub_mbpPGF_rpow_eq hβ hK ht hs.le, immInfGen_eq,
    branchingInfGen_eq_div_branchingScale hβ hK]
  have hpow : (1 - s) ^ (1 + β) * (1 - s) ^ (γ - β - 1) = (1 - s) ^ γ := by
    rw [← Real.rpow_add h1s]; congr 1; ring
  have hterm : ((1 - s) ^ (1 + β) / (branchingScale β K * β)) *
      (θ * branchingScale β K * β * (1 - s) ^ (γ - β - 1) *
        (1 - branchingAux β K t s ^ (-rateRatio γ β)) * transformedPGF θ γ β K t s) =
      θ * ((1 - s) ^ (1 + β) * (1 - s) ^ (γ - β - 1)) *
        (1 - branchingAux β K t s ^ (-rateRatio γ β)) * transformedPGF θ γ β K t s := by
    field_simp [hA, hβ.ne']
  rw [hterm, hpow]; ring

end PDE

/-! ### 6. Discrete Linnik law, classical $\beta = \gamma \to 1$ limits, and Gauss ${}_2F_1$ -/

section ClassicalBridges

/-- The discrete Linnik probability distribution on $\mathbb{N}$ associated with the equal-index
regime $\gamma = \beta \in (0, 1]$ at time $t$, constructed as the compound random sum of a
negative-binomial distribution with shape $\theta A$ and success probability $(1 + t / A)^{-1}$ by
independent Sibuya summands $\Pi(\beta)$. -/
@[nolint defsWithUnderscore]
def discreteLinnikLaw (θ β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (t : ℝ) : Measure ℕ :=
  ProbabilityTheory.compoundRandomSumMeasure
    (TauCeti.Probability.negativeBinomialMeasure (θ * branchingScale β K)
      ((1 + t / branchingScale β K)⁻¹))
    (sibuyaLaw β hβ0 hβ1)

/-- Definitional unfolding of `discreteLinnikLaw`. -/
theorem discreteLinnikLaw_def (θ β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (t : ℝ) :
    discreteLinnikLaw θ β K hβ0 hβ1 t =
      ProbabilityTheory.compoundRandomSumMeasure
        (TauCeti.Probability.negativeBinomialMeasure (θ * branchingScale β K)
          ((1 + t / branchingScale β K)⁻¹))
        (sibuyaLaw β hβ0 hβ1) := (rfl)

/-- For $\theta \ge 0$, $0 < \beta \le 1$, $K > 0$, and $t \ge 0$, `discreteLinnikLaw` is a
probability measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_discreteLinnikLaw {θ β K t : ℝ} (hθ : 0 ≤ θ) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hK : 0 < K) (ht : 0 ≤ t) :
    IsProbabilityMeasure (discreteLinnikLaw θ β K hβ0 hβ1 t) := by
  have hA : 0 < branchingScale β K := branchingScale_pos hβ0 hK
  have hr : 0 ≤ θ * branchingScale β K := mul_nonneg hθ hA.le
  have hp0 : 0 < (1 + t / branchingScale β K)⁻¹ := inv_pos.mpr (by positivity)
  have hp1 : (1 + t / branchingScale β K)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (div_nonneg ht hA.le))
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.negativeBinomialMeasure (θ * branchingScale β K)
        ((1 + t / branchingScale β K)⁻¹)) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp0 hp1
  rw [discreteLinnikLaw_def]; infer_instance

/-- At time $t = 0$ (for $\theta \ge 0$, $K > 0$), `discreteLinnikLaw` is the point mass
$\delta_0$. -/
theorem discreteLinnikLaw_zero_time {θ β K : ℝ} (hθ : 0 ≤ θ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hK : 0 < K) : discreteLinnikLaw θ β K hβ0 hβ1 0 = Measure.dirac 0 := by
  have hr : 0 ≤ θ * branchingScale β K := mul_nonneg hθ (branchingScale_pos hβ0 hK).le
  rw [discreteLinnikLaw_def, zero_div, add_zero, inv_one,
    TauCeti.Probability.negativeBinomialMeasure_eq_dirac_of_successProbability_eq_one hr,
    ProbabilityTheory.compoundRandomSumMeasure_dirac_left, Measure.convolutionPower_zero]

/-- Probability generating function of `discreteLinnikLaw` on $[-1, 1]$: for $\theta \ge 0$,
$0 < \beta \le 1$, $K > 0$, $t \ge 0$, and $s \in [-1, 1]$,
$G_{\mathrm{Linnik}}(s) = \Phi_{\theta, \beta, \beta, K}(t, s)$. -/
theorem pgf_discreteLinnikLaw {θ β K t s : ℝ} (hθ : 0 ≤ θ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hK : 0 < K) (ht : 0 ≤ t) (hs : s ∈ Icc (-1) 1) :
    TauCeti.Probability.pgf id (discreteLinnikLaw θ β K hβ0 hβ1 t) s =
      transformedPGF θ β β K t s := by
  have hA : 0 < branchingScale β K := branchingScale_pos hβ0 hK
  let p : ℝ := (1 + t / branchingScale β K)⁻¹
  have hp0 : 0 < p := inv_pos.mpr (by positivity)
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (div_nonneg ht hA.le))
  rcases hθ.eq_or_lt with rfl | hθ_pos
  · rw [discreteLinnikLaw_def, zero_mul,
      TauCeti.Probability.negativeBinomialMeasure_zero hp0 hp1,
      ProbabilityTheory.compoundRandomSumMeasure_dirac_left, Measure.convolutionPower_zero,
      transformedPGF_eq_of_eq hβ0 hK ht hs.2 rfl, zero_mul, Real.rpow_zero,
      TauCeti.Probability.pgf_def]
    simp
  · have hr : 0 < θ * branchingScale β K := mul_pos hθ_pos hA
    let _ : IsProbabilityMeasure
        (TauCeti.Probability.negativeBinomialMeasure (θ * branchingScale β K) p) :=
      TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr.le hp0 hp1
    have hdom : |(1 - p) * TauCeti.Probability.pgf id (sibuyaLaw β hβ0 hβ1) s| < 1 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (ProbabilityTheory.abs_pgf_le_one _ (abs_le.mpr hs)) (sub_nonneg.mpr hp1)) (by linarith)
    rw [discreteLinnikLaw_def]
    change TauCeti.Probability.pgf id
      (ProbabilityTheory.compoundRandomSumMeasure
        (TauCeti.Probability.negativeBinomialMeasure (θ * branchingScale β K) p)
        (sibuyaLaw β hβ0 hβ1)) s = _
    rw [ProbabilityTheory.pgf_compoundRandomSumMeasure _ _ hs,
      TauCeti.Probability.pgf_negativeBinomialMeasure hr hp0 hp1 hdom, Real.rpow_eq_pow,
      pgf_sibuyaLaw hβ0 hβ1 hs, transformedPGF_eq_of_eq hβ0 hK ht hs.2 rfl]
    congr 1
    have hB : 0 < branchingAux β K t s := branchingAux_pos hβ0 hK ht hs.2
    have hden1 : 1 + t / branchingScale β K ≠ 0 := by positivity
    rw [sibuyaPGF_def, branchingAux_def]
    dsimp [p]
    field_simp [hA.ne', hden1, hB.ne']; ring

/-- At the classical boundary $\beta = 1$, the discrete Linnik distribution reduces directly to the
negative-binomial distribution with shape $\theta A$ and success probability $(1 + t / A)^{-1}$. -/
theorem discreteLinnikLaw_one_eq_negativeBinomialMeasure (θ K t : ℝ) :
    discreteLinnikLaw θ 1 K zero_lt_one le_rfl t =
      TauCeti.Probability.negativeBinomialMeasure (θ * branchingScale 1 K)
        ((1 + t / branchingScale 1 K)⁻¹) := by
  rw [discreteLinnikLaw_def, sibuyaLaw_one_eq_dirac,
    ProbabilityTheory.compoundRandomSumMeasure_dirac_one_right]

/-- Diagonal classical limit $\Phi_{\theta, \beta, \beta, K}(t, s) \to
\Phi_{\theta, 1, 1, K}(t, s)$ as $\beta \to 1^-$ for $K > 0$, $t \ge 0$, and $s \le 1$. -/
theorem tendsto_transformedPGF_diag_nhdsLT_one {θ K t s : ℝ} (hK : 0 < K) (ht : 0 ≤ t)
    (hs : s ≤ 1) :
    Tendsto (fun β ↦ transformedPGF θ β β K t s) (𝓝[<] 1) (𝓝 (transformedPGF θ 1 1 K t s)) := by
  rcases hs.eq_or_lt with rfl | hslt
  · rw [transformedPGF_one_right zero_lt_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with β (hβ : 0 < β)
    exact (transformedPGF_one_right hβ).symm
  · have h1s : 0 < 1 - s := sub_pos.mpr hslt
    have hA_cont : ContinuousAt (fun β : ℝ ↦ branchingScale β K) 1 := by
      simp_rw [branchingScale_def]
      exact continuousAt_const.add continuousAt_id |>.div
        (continuousAt_const.mul continuousAt_id) (by positivity)
    have hA1 : 0 < branchingScale 1 K := branchingScale_pos zero_lt_one hK
    have hB_cont : ContinuousAt (fun β : ℝ ↦ 1 + t * (1 - s) ^ β / branchingScale β K) 1 :=
      continuousAt_const.add (((continuousAt_const.mul
        (Real.continuousAt_const_rpow h1s.ne')).div hA_cont hA1.ne'))
    have hB1 : 0 < 1 + t * (1 - s) ^ (1 : ℝ) / branchingScale 1 K := by
      rw [← branchingAux_def]; exact branchingAux_pos zero_lt_one hK ht hslt.le
    have hbase_cont : ContinuousAt
        (fun β : ℝ ↦ 1 / (1 + t * (1 - s) ^ β / branchingScale β K)) 1 :=
      continuousAt_const.div hB_cont hB1.ne'
    have hbase1 : 0 < 1 / (1 + t * (1 - s) ^ (1 : ℝ) / branchingScale 1 K) :=
      one_div_pos.mpr hB1
    have hfull_cont : ContinuousAt
        (fun β : ℝ ↦ (1 / (1 + t * (1 - s) ^ β / branchingScale β K)) ^
          (θ * branchingScale β K)) 1 :=
      hbase_cont.rpow (continuousAt_const.mul hA_cont) (Or.inl hbase1.ne')
    rw [transformedPGF_self_eq zero_lt_one hK ht hslt.le]
    refine (hfull_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with β (hβ : 0 < β)
    exact (transformedPGF_self_eq hβ hK ht hslt.le).symm

/-- At $\beta = 1$, the offspring generating function reduces to the binary linear birth-death
polynomial $h_1(s) = \frac{1}{2} + \frac{s^2}{2}$. -/
theorem offspringPGF_one_left (s : ℝ) : offspringPGF 1 s = 1 / 2 + s ^ 2 / 2 := by
  rw [offspringPGF_def, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  ring

/-- Classical limit $h_\beta(s) \to \frac{1}{2} + \frac{s^2}{2}$ of the offspring PGF as
$\beta \to 1^-$ for $s \le 1$. -/
theorem tendsto_offspringPGF_nhdsLT_one {s : ℝ} (hs : s ≤ 1) :
    Tendsto (fun β ↦ offspringPGF β s) (𝓝[<] 1) (𝓝 (1 / 2 + s ^ 2 / 2)) := by
  rw [← offspringPGF_one_left]
  rcases hs.eq_or_lt with rfl | hslt
  · rw [offspringPGF_one (by norm_num)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with β (hβ : 0 < β)
    exact (offspringPGF_one (by linarith)).symm
  · have h1s : 0 < 1 - s := sub_pos.mpr hslt
    have hcont : ContinuousAt (fun β : ℝ ↦ offspringPGF β s) 1 := by
      simp_rw [offspringPGF_def]
      exact continuousAt_const.add (((Real.continuousAt_const_rpow h1s.ne').comp
        (continuousAt_const.add continuousAt_id)).div
        (continuousAt_const.add continuousAt_id) (by norm_num))
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- At $\gamma = 1$, the discrete-stable PGF reduces to the homogeneous Poisson PGF
$G_{\theta, 1}(t, s) = \exp(-\theta t (1 - s))$. -/
theorem discreteStablePGF_one_left (θ t s : ℝ) :
    discreteStablePGF θ 1 t s = Real.exp (-θ * t * (1 - s)) := by
  rw [discreteStablePGF_def, Real.rpow_one]

/-- Classical Poisson limit $G_{\theta, \gamma}(t, s) \to \exp(-\theta t (1 - s))$ as
$\gamma \to 1^-$ for $s \le 1$. -/
theorem tendsto_discreteStablePGF_nhdsLT_one {θ t s : ℝ} (hs : s ≤ 1) :
    Tendsto (fun γ ↦ discreteStablePGF θ γ t s) (𝓝[<] 1) (𝓝 (Real.exp (-θ * t * (1 - s)))) := by
  rw [← discreteStablePGF_one_left]
  rcases hs.eq_or_lt with rfl | hslt
  · rw [discreteStablePGF_one_right zero_lt_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with γ (hγ : 0 < γ)
    exact (discreteStablePGF_one_right hγ).symm
  · have h1s : 0 < 1 - s := sub_pos.mpr hslt
    have hcont : ContinuousAt (fun γ : ℝ ↦ discreteStablePGF θ γ t s) 1 := by
      simp_rw [discreteStablePGF_def]
      exact Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Real.continuousAt_const_rpow h1s.ne'))
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

private theorem ascPochhammer_eval_one_eq_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval 1 = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring

private theorem ascPochhammer_eval_two_eq_succ_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval 2 = ((n + 1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (n + 1), Nat.cast_mul]
    push_cast; ring

/-- Power-series bridge between ${}_2F_1(1, \delta; 2; -x)$ and `transformedSeriesTerm` on
$|x| < 1$:
${}_2F_1(1, \delta; 2; -x) = 1 + \sum_{k=0}^\infty x^{k+1}
\frac{[-\delta]_{(k+1)\downarrow}}{(k + 2)!}$. -/
theorem ordinaryHypergeometric_one_two_neg_eq_one_add_tsum (δ : ℝ) {x : ℝ} (hx : |x| < 1) :
    ₂F₁ (1 : ℝ) δ (2 : ℝ) (-x) = 1 + ∑' k : ℕ, transformedSeriesTerm δ x k := by
  let g : ℕ → ℝ := fun n ↦
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval 1 * (ascPochhammer ℝ n).eval δ *
      ((ascPochhammer ℝ n).eval 2)⁻¹) * (-x) ^ n
  have hg_succ : ∀ k : ℕ, g (k + 1) = transformedSeriesTerm δ x k := fun k ↦ by
    dsimp [g]
    rw [ascPochhammer_eval_one_eq_factorial, ascPochhammer_eval_two_eq_succ_factorial,
      ← ascFactorial_def, transformedSeriesTerm_eq_ascFactorial, neg_eq_neg_one_mul x, mul_pow]
    have hfac1 : (((k + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : (((k + 2).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac1, hfac2]
  have hg0 : g 0 = 1 := by simp [g]
  have hg_sum : Summable g :=
    (summable_nat_add_iff 1).mp ((summable_transformedSeriesTerm δ hx).congr
      fun k ↦ (hg_succ k).symm)
  rw [ordinaryHypergeometric_eq_tsum]
  change ∑' n : ℕ, g n = _
  rw [hg_sum.tsum_eq_zero_add, hg0]
  congr 1
  exact tsum_congr hg_succ

/-- Algebraic evaluation of ${}_2F_1(1, \delta; 2; -x)$ for $1 - \delta \ne 0$, $x \ne 0$, and
$|x| < 1$:
${}_2F_1(1, \delta; 2; -x) = \frac{(1 + x)^{1 - \delta} - 1}{x (1 - \delta)}$. -/
theorem ordinaryHypergeometric_one_two_neg_eq_div {δ x : ℝ} (hδ : 1 - δ ≠ 0) (hx0 : x ≠ 0)
    (hx : |x| < 1) :
    ₂F₁ (1 : ℝ) δ (2 : ℝ) (-x) = ((1 + x) ^ (1 - δ) - 1) / (x * (1 - δ)) := by
  rw [ordinaryHypergeometric_one_two_neg_eq_one_add_tsum δ hx,
    (hasSum_transformedSeriesTerm hδ hx0 hx).tsum_eq, add_sub_cancel]

/-- Gauss hypergeometric function representation of `transformedPGF` in the unequal-index regime
$\beta \ne \gamma$ for $\frac{t (1 - s)^\beta}{A} < 1$:
$\Phi(t, s) = \exp\left(-\theta t (1 - s)^\gamma \, {}_2F_1\left(1, \delta; 2;
-\frac{t (1 - s)^\beta}{A}\right)\right)$. -/
theorem transformedPGF_eq_exp_hypergeometric {θ γ β K t s : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hβγ : β ≠ γ) (hK : 0 < K) (ht : 0 ≤ t) (hs : s ≤ 1)
    (hconv : t * (1 - s) ^ β / branchingScale β K < 1) :
    transformedPGF θ γ β K t s =
      Real.exp (-θ * t * (1 - s) ^ γ *
        ₂F₁ (1 : ℝ) (rateRatio γ β) (2 : ℝ) (-(t * (1 - s) ^ β / branchingScale β K))) := by
  have hx_nonneg : 0 ≤ t * (1 - s) ^ β / branchingScale β K :=
    div_nonneg (mul_nonneg ht (Real.rpow_nonneg (sub_nonneg.mpr hs) β))
      (branchingScale_pos hβ hK).le
  have hx_abs : |t * (1 - s) ^ β / branchingScale β K| < 1 := by
    rwa [abs_of_nonneg hx_nonneg]
  rw [transformedPGF_eq_exp_series hγ hβ hβγ hK ht hs hconv,
    ordinaryHypergeometric_one_two_neg_eq_one_add_tsum (rateRatio γ β) hx_abs]
  congr 3
  exact tsum_congr fun k ↦ by
    rw [transformedSeriesTerm_def, show (1 - s) ^ β * t = t * (1 - s) ^ β by ring]

end ClassicalBridges

end Papers.arxiv_2503_23180

end

end
