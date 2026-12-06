module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Seliutin, "On differentiation with
   respect to filters", arXiv:2506.17751v1, https://arxiv.org/abs/2506.17751. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17751.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2506_17751.CalculusRules
import Papers.arxiv_2506_17751.Examples

/-!
# Filter Differentiation: Source Discrepancy Counterexamples

Formalizes concrete Lean counterexamples witnessing three source discrepancies in Dmytro Seliutin,
*"On differentiation with respect to filters"* (`arXiv:2506.17751v1`):

1. **Section 3 (punctured neighborhood base center)**: `puncturedFilter x₀` (`𝓝[≠] x₀`) applied
   to the increment difference quotient `h ↦ (f (x₀ + h) - f x₀) / h` evaluates the slope of `f`
   near `2 * x₀` rather than `x₀`. Using `f(x) = x ^ 2` at `x₀ = 1`, `deriv f 1 = 2`, whereas
   `filterDeriv f 1 (puncturedFilter 1) = 3`.
2. **Section 4, Theorem 4.1 (missing differentiability hypotheses)**: the linearity identity for
   `α f + β g` requires `f` and `g` to be `F`-differentiable at `x₀`: with `f(x) = x + |x|`,
   `g(x) = -|x|`, `α = 1`, `β = 1`, `x₀ = 0`, and `F = puncturedFilter 0`, `f + g = id` is
   everywhere `F`-differentiable (`filterDeriv (f + g) 0 F = 1`), whereas neither `f` nor `g` is
   `F`-differentiable at `0` (so even under totalized `filterDeriv`,
   `filterDeriv (f + g) 0 F = 1 ≠ 0 = filterDeriv f 0 F + filterDeriv g 0 F`).
3. **Section 4, Theorem 4.3 (quotient-rule numerator typo)**: in both the statement of Theorem 4.3
   and the last line of its proof, the second numerator term is written `(dg/dF)(x₀) · g(x₀)`
   instead of `(dg/dF)(x₀) · f(x₀)`. Taking `f(x) = 1`, `g(x) = x + 2`, `x₀ = 0`, and
   `F = puncturedFilter 0`, `f` and `g` are `F`-differentiable at `0`, `g` is `F`-continuous at
   `0`, and `g(0) = 2 ≠ 0`; the true filter derivative of `f / g` at `0` is `-1 / 4`, whereas the
   source formula evaluates to `(0 · 2 - 1 · 2) / 2 ^ 2 = -1 / 2 ≠ -1 / 4`.

## Main declarations

* `Papers.arxiv_2506_17751.erratum_puncturedFilter_shift_counterexample`: `f(x) = x^2` at
  `x₀ = 1` has `deriv f 1 = 2` while `D_1(f, h)` converges along `puncturedFilter 1` to `3 ≠ 2`.
* `Papers.arxiv_2506_17751.erratum_linearity_missing_diff_counterexample`: `f(x) = x + |x|` and
  `g(x) = -|x|` at `x₀ = 0` along `puncturedFilter 0` have `HasFilterDerivAt (1*f + 1*g) 1 0 F`
  while neither `f` nor `g` is `F`-differentiable at `0`.
* `Papers.arxiv_2506_17751.erratum_quotient_numerator_counterexample`: `f(x) = 1` and
  `g(x) = x + 2` at `x₀ = 0` along `puncturedFilter 0` satisfy `HasFilterDerivAt f 0 0 F`,
  `HasFilterDerivAt g 1 0 F`, `FilterContinuousAt g 0 F`, and `g 0 ≠ 0`, yet the true filter
  derivative `-1/4` differs from the printed quotient-rule formula `(0·2 - 1·2)/2^2 = -1/2`.

## Source correspondence

* `README.md#formalization-notes`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2506_17751

section ErrataCounterexamples

/-- **Discrepancy 1 (punctured neighborhood base center)**: For `f(x) = x ^ 2` and `x₀ = 1`, the
classical derivative is `2`, whereas `filterDiffQuot f 1 h` converges along `puncturedFilter 1`
(`𝓝[≠] 1`) to `3 ≠ 2`. -/
theorem erratum_puncturedFilter_shift_counterexample :
    HasDerivAt (fun x : ℝ ↦ x ^ 2) 2 1 ∧
      HasFilterDerivAt (fun x : ℝ ↦ x ^ 2) 3 1 (puncturedFilter 1) ∧
      filterDeriv (fun x : ℝ ↦ x ^ 2) 1 (puncturedFilter 1) ≠ deriv (fun x : ℝ ↦ x ^ 2) 1 := by
  have : (puncturedFilter (1 : ℝ)).NeBot := neBot_puncturedFilter 1
  have hderiv : HasDerivAt (fun x : ℝ ↦ x ^ 2) 2 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ))
  have hquot :
      filterDiffQuot (fun x : ℝ ↦ x ^ 2) 1 = fun h : ℝ ↦ (h ^ 2 + 2 * h) / h := by
    ext h
    simp only [filterDiffQuot_apply]
    ring
  have hfderiv : HasFilterDerivAt (fun x : ℝ ↦ x ^ 2) 3 1 (puncturedFilter 1) := by
    rw [hasFilterDerivAt_iff, hquot, puncturedFilter_eq_nhdsNE]
    have ht : Filter.Tendsto (fun h : ℝ ↦ h + 2) (𝓝[≠] (1 : ℝ)) (𝓝 (1 + 2)) :=
      (continuous_id.add continuous_const).continuousWithinAt
    norm_num at ht
    refine ht.congr' ?_
    have hne : ∀ᶠ h in 𝓝[≠] (1 : ℝ), h ≠ 0 := by
      have hmem : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ 𝓝 (1 : ℝ) := isOpen_compl_singleton.mem_nhds one_ne_zero
      exact nhdsWithin_le_nhds hmem
    filter_upwards [hne] with h hh
    field_simp [hh]
  refine ⟨hderiv, hfderiv, ?_⟩
  rw [hfderiv.filterDeriv, hderiv.deriv]
  norm_num

/-- **Discrepancy 2 (missing differentiability hypotheses in linearity)**: `f(x) = x + |x|` and
`g(x) = -|x|` at `x₀ = 0` along `puncturedFilter 0` fail to be `F`-differentiable at `0`, even
though `1 * f + 1 * g = id` is `F`-differentiable at `0` with derivative `1` (and even under
totalized `filterDeriv`, `1 ≠ 1 * 0 + 1 * 0`). -/
theorem erratum_linearity_missing_diff_counterexample :
    let F := puncturedFilter 0
    let f : ℝ → ℝ := fun x ↦ x + |x|
    let g : ℝ → ℝ := fun x ↦ -|x|
    HasFilterDerivAt (fun x ↦ 1 * f x + 1 * g x) 1 0 F ∧
      ¬ FilterDifferentiableAt f 0 F ∧ ¬ FilterDifferentiableAt g 0 F ∧
      filterDeriv (fun x ↦ 1 * f x + 1 * g x) 0 F ≠
        1 * filterDeriv f 0 F + 1 * filterDeriv g 0 F := by
  intro F f g
  have : F.NeBot := neBot_puncturedFilter 0
  have hid : HasFilterDerivAt (fun x : ℝ ↦ x) 1 0 F :=
    hasDerivAt_iff_hasFilterDerivAt_puncturedFilter_zero.mp (hasDerivAt_id (0 : ℝ))
  have hsum : (fun x : ℝ ↦ 1 * f x + 1 * g x) = fun x ↦ x := by
    ext x
    simp [f, g]
  have h1 : HasFilterDerivAt (fun x ↦ 1 * f x + 1 * g x) 1 0 F := by
    rw [hsum]
    exact hid
  have hnf : ¬ FilterDifferentiableAt f 0 F := by
    rintro ⟨f', hf'⟩
    have habs : HasFilterDerivAt (abs : ℝ → ℝ) (f' - 1) 0 F := by
      have hsub := hf'.sub hid
      have heq : (fun x : ℝ ↦ f x - x) = (abs : ℝ → ℝ) := by
        ext x
        simp [f]
      simpa [heq] using hsub
    exact not_filterDifferentiableAt_abs_zero_punctured ⟨f' - 1, habs⟩
  have hng : ¬ FilterDifferentiableAt g 0 F := by
    rintro ⟨g', hg'⟩
    have habs : HasFilterDerivAt (abs : ℝ → ℝ) (-g') 0 F := by
      have hneg := hg'.neg
      simpa [g] using hneg
    exact not_filterDifferentiableAt_abs_zero_punctured ⟨-g', habs⟩
  refine ⟨h1, hnf, hng, ?_⟩
  rw [h1.filterDeriv, filterDeriv_eq_zero_of_not_filterDifferentiableAt hnf,
    filterDeriv_eq_zero_of_not_filterDifferentiableAt hng]
  norm_num

/-- **Discrepancy 3 (quotient-rule numerator typo)**: For `f(x) = 1` and `g(x) = x + 2` at `x₀ = 0`
along `F = puncturedFilter 0`, `f` and `g` have `F`-derivatives `df/dF(0) = 0` and `dg/dF(0) = 1`,
`g` is `F`-continuous at `0`, and `g(0) = 2 ≠ 0`, yet `d(f/g)/dF(0) = -1/4`, whereas
`(f' * g(0) - g' * g(0)) / g(0)^2` evaluates to `-1/2 ≠ -1/4`. -/
theorem erratum_quotient_numerator_counterexample :
    let F := puncturedFilter 0
    let f : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun x ↦ x + 2
    HasFilterDerivAt f 0 0 F ∧
      HasFilterDerivAt g 1 0 F ∧
      FilterContinuousAt g 0 F ∧
      g 0 ≠ 0 ∧
      HasFilterDerivAt (fun x ↦ f x / g x) (-(1 / 4 : ℝ)) 0 F ∧
      filterDeriv (fun x ↦ f x / g x) 0 F ≠
        (filterDeriv f 0 F * g 0 - filterDeriv g 0 F * g 0) / (g 0) ^ 2 := by
  intro F f g
  have : F.NeBot := neBot_puncturedFilter 0
  have hf : HasFilterDerivAt f 0 0 F := hasFilterDerivAt_const 1 0 F
  have hg : HasFilterDerivAt g 1 0 F := by
    rw [hasFilterDerivAt_iff]
    refine tendsto_const_nhds.congr' ?_
    have hne : ∀ᶠ h in F, h ≠ 0 := by
      change (({(0 : ℝ)}ᶜ : Set ℝ)) ∈ puncturedFilter 0
      rw [puncturedFilter_eq_nhdsNE]
      exact self_mem_nhdsWithin
    filter_upwards [hne] with h hh
    simp [g, filterDiffQuot_apply, div_self hh]
  have hgc : FilterContinuousAt g 0 F := by
    have hcont : ContinuousAt g 0 := (continuous_id.add continuous_const).continuousAt
    exact filterContinuousAt_of_continuousAt hcont (by
      change puncturedFilter 0 ≤ 𝓝 0
      rw [puncturedFilter_eq_nhdsNE]
      exact nhdsWithin_le_nhds)
  have hg0 : g 0 ≠ 0 := by norm_num [g]
  have hdiv : HasFilterDerivAt (fun x ↦ f x / g x) (-(1 / 4 : ℝ)) 0 F := by
    have hq := hf.div hg hgc hg0
    convert hq using 2
    norm_num [f, g]
  refine ⟨hf, hg, hgc, hg0, hdiv, ?_⟩
  rw [hdiv.filterDeriv, hf.filterDeriv, hg.filterDeriv]
  norm_num [g]

end ErrataCounterexamples

end Papers.arxiv_2506_17751
