module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Christian Fiedler,
   "Fuk-Nagaev inequality in smooth Banach spaces: Optimum bounds for distributions of
   heavy-tailed martingales", arXiv:2512.10012v2, https://arxiv.org/abs/2512.10012v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.TwoSmooth
public import Papers.arxiv_2512_10012.ChernoffOptimization
public import Papers.arxiv_2512_10012.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Source Discrepancy Witnesses (arXiv:2512.10012v2)

Formal Lean 4 witnesses backing the items documented under `## Formalization Notes` in
`Papers/arxiv_2512_10012/README.md` for Mollenhauer–Fiedler (2025), *"Fuk–Nagaev inequality in
smooth Banach spaces"* (`arXiv:2512.10012v2`):

1. **Section 2 (lines 229–235)**: Under Definition 2.1 (`‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 +
   2 * D * ‖y‖ ^ 2`), the optimal smoothness constant for `L ^ p` (`2 ≤ p < ∞`) is `p - 1` rather
   than `√(p - 1)`; at `p = 4` on `Lp ℝ 4 (uniformOn univ)` over `Fin 2`, `(2, √(4 - 1))`-smoothness
   fails while `(2, 4 - 1)`-smoothness holds.
2. **Section 4.1 (line 740)**: Truncating a centered increment `ξ` at level `L > 0` via
   `hardTrunc L ξ` (or `clampedTrunc L ξ`) without subtracting its conditional expectation need not
   preserve mean zero, so the uncentered truncated partial sums do not in general form a
   martingale.
3. **Section 4.4 (lines 1173 & 1415–1416)**: Substituting $\alpha_{q,D} = D^2 \min\{1/q, 1/5\} + 1$
   into $\frac{1}{2q} + \alpha_{q,D} + \mathbf{1}_{q > 3}\frac{D^2 q}{3}$ strictly exceeds
   $c_{q,D} = \frac{1}{2q} + \min\{1/q, 1/5\} + 1 + \mathbf{1}_{q > 3}\frac{D^2 q}{3}$ whenever
   $q > 0$ and $D > 1$ (whereas $D = 1$ recovers $c_{q,1}$); concretely at $q = 5/2$ and $D = 3$,
   `fnConst (5 / 2) 3 = 7 / 5 < 9 / 5 = fnLinConst (5 / 2) 3 < 3 = fnSmoothConst (5 / 2) 3`.
   (Nevertheless, Theorem 2.2 / Corollary 2.3 hold unconditionally verbatim with `fnConst q D`
   for all `2 < q`, `1 ≤ D` via `SmallQBounds.lean` and `MainTheorems.lean`.)
4. **Section 3.1 (lines 649–663)**: The symmetrization bound
   $\mathbb{E}[d(Z, \hat{Z})^p] \leq 2^p \mathbb{E}[\|Z\|^p]$ requires $p \geq 1$; at $p = 1/2$ it
   fails on a two-point space, so applying it with exponent $2\alpha$ genuinely requires
   $2\alpha \geq 1$.

## Main declarations

* `Papers.arxiv_2512_10012.lp_four_not_twoSmooth_sqrt_three`
* `Papers.arxiv_2512_10012.lp_four_twoSmooth_three`
* `Papers.arxiv_2512_10012.exists_centered_rv_trunc_integral_ne_zero`
* `Papers.arxiv_2512_10012.fnConst_lt_fnSmoothConst_of_one_lt`
* `Papers.arxiv_2512_10012.fnAlphaConst_add_ne_fnConst_of_one_lt`
* `Papers.arxiv_2512_10012.fnConst_fnLinConst_fnSmoothConst_five_div_two_three`
* `Papers.arxiv_2512_10012.exists_rv_dist_rpow_gt_two_pow_mul_norm_rpow_half`

## Source correspondence

* `main.tex` (Section 2, lines 229–235; Section 3.1, lines 649–663;
  Section 4.1, line 740; Section 4.4, lines 1173 & 1415–1416).
-/

public section

namespace Papers.arxiv_2512_10012

open MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal Topology

local instance instFactOneLeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- On `Lp ℝ 4 (uniformOn (Set.univ : Set (Fin 2)))`, `(2, √(4 - 1))`-smoothness under
Definition 2.1 (`NormedSpace.IsTwoSmoothWith`) fails. -/
theorem lp_four_not_twoSmooth_sqrt_three :
    ¬ IsTwoSmoothWith (Lp ℝ 4 (uniformOn (Set.univ : Set (Fin 2)))) (Real.sqrt (4 - 1)) := by
  have h41 : (4 : ℝ) - 1 = 3 := by norm_num
  rw [h41]
  exact Lp.not_isTwoSmoothWith_four_sqrt_three

/-- On `Lp ℝ 4 (uniformOn (Set.univ : Set (Fin 2)))`, `(2, 4 - 1)`-smoothness under
Definition 2.1 (`NormedSpace.IsTwoSmoothWith`) holds. -/
theorem lp_four_twoSmooth_three :
    IsTwoSmoothWith (Lp ℝ 4 (uniformOn (Set.univ : Set (Fin 2)))) (4 - 1) := by
  have h41 : (4 : ℝ) - 1 = 3 := by norm_num
  rw [h41]
  exact Lp.isTwoSmoothWith_four_three

/-- There exists a probability space `(Bool, P)` and a centered real random variable `ξ`
(`∫ ω, ξ ω ∂P = 0`) such that neither `hardTrunc 1 (ξ ω)` nor `clampedTrunc 1 (ξ ω)` has zero
expectation (`∫ ω, hardTrunc 1 (ξ ω) ∂P = 3 / 4 ≠ 0` and
`∫ ω, clampedTrunc 1 (ξ ω) ∂P = 1 / 2 ≠ 0`). -/
theorem exists_centered_rv_trunc_integral_ne_zero :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (ξ : Bool → ℝ),
      Measurable ξ ∧ (∫ ω, ξ ω ∂P = 0) ∧
        (∫ ω, hardTrunc 1 (ξ ω) ∂P ≠ 0) ∧
        (∫ ω, clampedTrunc 1 (ξ ω) ∂P ≠ 0) := by
  let P : Measure Bool := (3 / 4 : ℝ≥0∞) • Measure.dirac true +
    (1 / 4 : ℝ≥0∞) • Measure.dirac false
  have hP_univ : P Set.univ = 1 := by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  let ξ : Bool → ℝ := fun b ↦ cond b 1 (-3)
  have hP_true : P.real {true} = 3 / 4 := by
    rw [measureReal_def]
    simp only [P, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton true), Set.mem_singleton_iff,
      Bool.false_eq_true, not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem,
      smul_eq_mul, mul_zero, add_zero]
    norm_num
  have hP_false : P.real {false} = 1 / 4 := by
    rw [measureReal_def]
    simp only [P, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton false), Set.mem_singleton_iff,
      Bool.true_eq_false, not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem,
      smul_eq_mul, mul_zero, zero_add]
    norm_num
  have hint_bool : ∀ g : Bool → ℝ, ∫ b, g b ∂P = (3 / 4) * g true + (1 / 4) * g false := by
    intro g
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, smul_eq_mul, smul_eq_mul,
      hP_true, hP_false]
  refine ⟨P, hP_prob, ξ, measurable_of_finite ξ, ?_, ?_, ?_⟩
  · rw [hint_bool]; simp [ξ]; norm_num
  · rw [hint_bool]
    have ht : hardTrunc 1 (ξ true) = 1 := by simp [ξ, hardTrunc_def]
    have hf : hardTrunc 1 (ξ false) = 0 := by
      rw [hardTrunc_def, ite_eq_right (by simp [ξ])]
    rw [ht, hf]; norm_num
  · rw [hint_bool]
    have ht : clampedTrunc 1 (ξ true) = 1 := by simp [ξ, clampedTrunc_def]
    have hf : clampedTrunc 1 (ξ false) = -1 := by
      rw [clampedTrunc_def]
      have hnorm : ‖ξ false‖ = 3 := by simp [ξ]
      rw [hnorm, min_eq_right (by norm_num)]
      simp [ξ]
    rw [ht, hf]; norm_num

/-- For every `0 < q` and `1 < D`, the Fuk–Nagaev constant `fnConst q D` is strictly smaller than
`fnSmoothConst q D`, since `1 < D ^ 2` and `0 < min (1 / q) (1 / 5)`. -/
theorem fnConst_lt_fnSmoothConst_of_one_lt {q D : ℝ} (hq : 0 < q) (hD : 1 < D) :
    fnConst q D < fnSmoothConst q D := by
  rw [fnConst_def, fnSmoothConst_def]
  have hD2 : 1 < D ^ 2 := by nlinarith
  have hmin : 0 < min (1 / q) (1 / 5) := lt_min (by positivity) (by norm_num)
  nlinarith

/-- For every `0 < q` and `1 < D`, substituting `fnAlphaConst q D = D ^ 2 * min (1 / q) (1 / 5) + 1`
into `1 / (2 * q) + fnAlphaConst q D + (if 3 < q then D ^ 2 * q / 3 else 0)` does not equal
`fnConst q D`. -/
theorem fnAlphaConst_add_ne_fnConst_of_one_lt {q D : ℝ} (hq : 0 < q) (hD : 1 < D) :
    1 / (2 * q) + fnAlphaConst q D + (if 3 < q then D ^ 2 * q / 3 else 0) ≠ fnConst q D := by
  rw [← fnSmoothConst_eq_add_fnAlphaConst]
  exact (fnConst_lt_fnSmoothConst_of_one_lt hq hD).ne'

/-- Concrete witness at `q = 5 / 2` and `D = 3`: `fnConst (5 / 2) 3 = 7 / 5`,
`fnLinConst (5 / 2) 3 = 9 / 5`, and `fnSmoothConst (5 / 2) 3 = 3`, so both the linear-in-`D`
constant and the quadratic-in-`D` constant strictly exceed `fnConst (5 / 2) 3`. -/
theorem fnConst_fnLinConst_fnSmoothConst_five_div_two_three :
    fnConst (5 / 2) 3 = 7 / 5 ∧ fnLinConst (5 / 2) 3 = 9 / 5 ∧
      fnSmoothConst (5 / 2) 3 = 3 := by
  rw [fnConst_def, fnLinConst_def, fnSmoothConst_def]
  have hnot : ¬ ((3 : ℝ) < 5 / 2) := by norm_num
  have hmin : min (1 / (5 / 2 : ℝ)) (1 / 5) = 1 / 5 := by
    rw [min_eq_right (by norm_num)]
  simp only [hnot, ↓reduceIte, hmin]
  norm_num

/-- For `p = 1 / 2 < 1`, the inequality `E[d(Z, Z') ^ p] ≤ 2 ^ p * E[‖Z‖ ^ p]` for i.i.d. copies
`Z, Z'` fails: on `(Bool, P)` with `P {true} = 1 / 4`, `P {false} = 3 / 4`, and `Z = 1_{true}`,
`2 ^ (1 / 2) * E[‖Z‖ ^ (1 / 2)] = 2 ^ (1 / 2) / 4 < 3 / 8 = E[d(Z, Z') ^ (1 / 2)]`. -/
theorem exists_rv_dist_rpow_gt_two_pow_mul_norm_rpow_half :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (Z : Bool → ℝ),
      Measurable Z ∧
      (2 : ℝ) ^ (1 / 2 : ℝ) * ∫ ω, ‖Z ω‖ ^ (1 / 2 : ℝ) ∂P <
        ∫ q : Bool × Bool, dist (Z q.1) (Z q.2) ^ (1 / 2 : ℝ) ∂(P.prod P) := by
  let P : Measure Bool := (1 / 4 : ℝ≥0∞) • Measure.dirac true +
    (3 / 4 : ℝ≥0∞) • Measure.dirac false
  have hP_univ : P Set.univ = 1 := by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  let Z : Bool → ℝ := fun b ↦ cond b 1 0
  have hP_true : P.real {true} = 1 / 4 := by
    rw [measureReal_def]
    simp only [P, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton true), Set.mem_singleton_iff,
      Bool.false_eq_true, not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem,
      smul_eq_mul, mul_zero, add_zero]
    norm_num
  have hP_false : P.real {false} = 3 / 4 := by
    rw [measureReal_def]
    simp only [P, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton false), Set.mem_singleton_iff,
      Bool.true_eq_false, not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem,
      smul_eq_mul, mul_zero, zero_add]
    norm_num
  have hint_bool : ∀ g : Bool → ℝ, ∫ b, g b ∂P = (1 / 4) * g true + (3 / 4) * g false := by
    intro g
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, smul_eq_mul, smul_eq_mul,
      hP_true, hP_false]
  refine ⟨P, hP_prob, Z, measurable_of_finite Z, ?_⟩
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hlhs : ∫ ω, ‖Z ω‖ ^ (1 / 2 : ℝ) ∂P = 1 / 4 := by
    rw [hint_bool]
    simp only [Z, Bool.cond_true, Bool.cond_false, norm_one, norm_zero, Real.one_rpow,
      Real.zero_rpow hhalf]
    norm_num
  have hrhs : ∫ q : Bool × Bool, dist (Z q.1) (Z q.2) ^ (1 / 2 : ℝ) ∂(P.prod P) = 3 / 8 := by
    rw [integral_prod _ Integrable.of_finite]
    simp only [hint_bool, Z, Bool.cond_true, Bool.cond_false, dist_self, dist_zero_right,
      dist_zero_left, norm_one, Real.one_rpow, Real.zero_rpow hhalf]
    norm_num
  rw [hlhs, hrhs]
  have hsqrt : (2 : ℝ) ^ (1 / 2 : ℝ) < 3 / 2 := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : Real.sqrt 2 < Real.sqrt (9 / 4) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt (9 / 4) = 3 / 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    linarith
  linarith

end Papers.arxiv_2512_10012
