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

import Mathlib.Tactic.Ring

/-!
# Filter Differentiation: Calculus Rules (Linearity, Product, and Quotient)

Formalizes Section 4 of Dmytro Seliutin, *"On differentiation with respect to filters"*
(`arXiv:2506.17751v1`): linearity and homogeneity of the filter derivative, the Leibniz product
rule under `FilterContinuousAt`, its asymmetry remark (only one factor needs `F`-continuity), and
the quotient rule under `FilterContinuousAt g x₀ F` and `g x₀ ≠ 0` (together with the corrected
numerator `f'(x₀) g(x₀) - g'(x₀) f(x₀)`).

## Main declarations

* `Papers.arxiv_2506_17751.hasFilterDerivAt_const`,
  `Papers.arxiv_2506_17751.HasFilterDerivAt.const_smul`,
  `Papers.arxiv_2506_17751.HasFilterDerivAt.add`,
  `Papers.arxiv_2506_17751.HasFilterDerivAt.linear_comb`,
  `Papers.arxiv_2506_17751.filterDeriv_linear_comb`: Theorem 4.1 (linearity and
  homogeneity).
* `Papers.arxiv_2506_17751.HasFilterDerivAt.mul`,
  `Papers.arxiv_2506_17751.HasFilterDerivAt.mul_of_filterContinuousAt_left`,
  `Papers.arxiv_2506_17751.FilterDifferentiableAt.mul`,
  `Papers.arxiv_2506_17751.filterDeriv_mul`: Theorem 4.2 (product rule) and its
  single-factor continuity refinement (Remark 4.1).
* `Papers.arxiv_2506_17751.HasFilterDerivAt.div`,
  `Papers.arxiv_2506_17751.filterDeriv_div`: Theorem 4.3 (quotient rule with
  corrected numerator `f'(x₀) g(x₀) - g'(x₀) f(x₀)`).

## Source correspondence

* `Diff_Filter.tex`:
  * Section 4, Theorem 4.1 (`\alpha f + \beta g`): `HasFilterDerivAt.linear_comb`,
    `filterDeriv_linear_comb`.
  * Section 4, Theorem 4.2 and Remark 4.1 (product rule): `HasFilterDerivAt.mul`,
    `HasFilterDerivAt.mul_of_filterContinuousAt_left`, `FilterDifferentiableAt.mul`,
    `filterDeriv_mul`.
  * Section 4, Theorem 4.3 (quotient rule): `HasFilterDerivAt.div`, `filterDeriv_div`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2506_17751

section LinearityRules

/-- The filter derivative of a constant function `fun _ ↦ c` vanishes along any filter `F`. -/
theorem hasFilterDerivAt_const (c x₀ : ℝ) (F : Filter ℝ) :
    HasFilterDerivAt (fun _ ↦ c) 0 x₀ F := by
  rw [hasFilterDerivAt_iff]
  have heq : filterDiffQuot (fun _ ↦ c) x₀ = fun _ ↦ 0 := by
    ext h
    simp [filterDiffQuot_apply]
  rw [heq]
  exact tendsto_const_nhds

/-- Constant scalar multiple rule for `HasFilterDerivAt`. -/
theorem HasFilterDerivAt.const_smul {f : ℝ → ℝ} {f' x₀ : ℝ} {F : Filter ℝ}
    (hf : HasFilterDerivAt f f' x₀ F) (α : ℝ) :
    HasFilterDerivAt (fun x ↦ α * f x) (α * f') x₀ F := by
  rw [hasFilterDerivAt_iff] at hf ⊢
  have heq : filterDiffQuot (fun x ↦ α * f x) x₀ = fun h ↦ α * filterDiffQuot f x₀ h := by
    ext h
    simp only [filterDiffQuot_apply]
    ring
  rw [heq]
  exact tendsto_const_nhds.mul hf

/-- Negation rule for `HasFilterDerivAt`. -/
theorem HasFilterDerivAt.neg {f : ℝ → ℝ} {f' x₀ : ℝ} {F : Filter ℝ}
    (hf : HasFilterDerivAt f f' x₀ F) :
    HasFilterDerivAt (fun x ↦ -f x) (-f') x₀ F := by
  simpa using hf.const_smul (-1)

/-- Addition rule for `HasFilterDerivAt`. -/
theorem HasFilterDerivAt.add {f g : ℝ → ℝ} {f' g' x₀ : ℝ} {F : Filter ℝ}
    (hf : HasFilterDerivAt f f' x₀ F) (hg : HasFilterDerivAt g g' x₀ F) :
    HasFilterDerivAt (fun x ↦ f x + g x) (f' + g') x₀ F := by
  rw [hasFilterDerivAt_iff] at hf hg ⊢
  have heq :
      filterDiffQuot (fun x ↦ f x + g x) x₀ =
        fun h ↦ filterDiffQuot f x₀ h + filterDiffQuot g x₀ h := by
    ext h
    simp only [filterDiffQuot_apply]
    ring
  rw [heq]
  exact hf.add hg

/-- Subtraction rule for `HasFilterDerivAt`. -/
theorem HasFilterDerivAt.sub {f g : ℝ → ℝ} {f' g' x₀ : ℝ} {F : Filter ℝ}
    (hf : HasFilterDerivAt f f' x₀ F) (hg : HasFilterDerivAt g g' x₀ F) :
    HasFilterDerivAt (fun x ↦ f x - g x) (f' - g') x₀ F := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Linearity and homogeneity of the filter derivative: for `α, β ∈ ℝ`, if `f` and `g` have
filter derivatives `f'` and `g'` at `x₀` along `F`, then `fun x ↦ α * f x + β * g x` has filter
derivative `α * f' + β * g'` at `x₀` along `F`. -/
theorem HasFilterDerivAt.linear_comb {f g : ℝ → ℝ} {f' g' x₀ : ℝ} {F : Filter ℝ}
    (hf : HasFilterDerivAt f f' x₀ F) (hg : HasFilterDerivAt g g' x₀ F) (α β : ℝ) :
    HasFilterDerivAt (fun x ↦ α * f x + β * g x) (α * f' + β * g') x₀ F :=
  (hf.const_smul α).add (hg.const_smul β)

/-- `FilterDifferentiableAt` version of linearity and homogeneity. -/
theorem FilterDifferentiableAt.linear_comb {f g : ℝ → ℝ} {x₀ : ℝ} {F : Filter ℝ}
    (hf : FilterDifferentiableAt f x₀ F) (hg : FilterDifferentiableAt g x₀ F) (α β : ℝ) :
    FilterDifferentiableAt (fun x ↦ α * f x + β * g x) x₀ F :=
  (hf.hasFilterDerivAt.linear_comb hg.hasFilterDerivAt α β).filterDifferentiableAt

/-- Totalized `filterDeriv` linearity and homogeneity for any proper (`Filter.NeBot`) filter `F`:
if `f` and `g` are `F`-differentiable at `x₀`, then
`filterDeriv (fun x ↦ α * f x + β * g x) x₀ F = α * filterDeriv f x₀ F + β * filterDeriv g x₀ F`. -/
theorem filterDeriv_linear_comb {f g : ℝ → ℝ} {x₀ : ℝ} {F : Filter ℝ} [F.NeBot]
    (hf : FilterDifferentiableAt f x₀ F) (hg : FilterDifferentiableAt g x₀ F) (α β : ℝ) :
    filterDeriv (fun x ↦ α * f x + β * g x) x₀ F =
      α * filterDeriv f x₀ F + β * filterDeriv g x₀ F :=
  (hf.hasFilterDerivAt.linear_comb hg.hasFilterDerivAt α β).filterDeriv

end LinearityRules

section ProductRule

/-- Product rule for filter differentiation requiring `FilterContinuousAt` only on the second
factor `g`: if `f` and `g` have filter derivatives `f'` and `g'` at `x₀` along `F` and `g` is
`F`-continuous at `x₀`, then `f * g` has filter derivative `f' * g x₀ + g' * f x₀` at `x₀` along
`F`. -/
theorem HasFilterDerivAt.mul
    {f g : ℝ → ℝ} {f' g' x₀ : ℝ} {F : Filter ℝ}
    (hf : HasFilterDerivAt f f' x₀ F) (hg : HasFilterDerivAt g g' x₀ F)
    (hgc : FilterContinuousAt g x₀ F) :
    HasFilterDerivAt (fun x ↦ f x * g x) (f' * g x₀ + g' * f x₀) x₀ F := by
  rw [hasFilterDerivAt_iff] at hf hg ⊢
  rw [filterContinuousAt_iff] at hgc
  have hlim :
      Filter.Tendsto
        (fun h : ℝ ↦ g (x₀ + h) * filterDiffQuot f x₀ h + f x₀ * filterDiffQuot g x₀ h)
        F (𝓝 (g x₀ * f' + f x₀ * g')) :=
    (hgc.mul hf).add (tendsto_const_nhds.mul hg)
  have heq :
      filterDiffQuot (fun x ↦ f x * g x) x₀ =
        fun h : ℝ ↦ g (x₀ + h) * filterDiffQuot f x₀ h + f x₀ * filterDiffQuot g x₀ h := by
    ext h
    simp only [filterDiffQuot_apply]
    ring
  rw [heq]
  simpa [mul_comm, add_comm] using hlim

/-- Symmetric product rule requiring `FilterContinuousAt` only on the first factor `f`. -/
theorem HasFilterDerivAt.mul_of_filterContinuousAt_left
    {f g : ℝ → ℝ} {f' g' x₀ : ℝ} {F : Filter ℝ}
    (hf : HasFilterDerivAt f f' x₀ F) (hg : HasFilterDerivAt g g' x₀ F)
    (hfc : FilterContinuousAt f x₀ F) :
    HasFilterDerivAt (fun x ↦ f x * g x) (f' * g x₀ + g' * f x₀) x₀ F := by
  have h := hg.mul hf hfc
  simpa [mul_comm, add_comm] using h

/-- `FilterDifferentiableAt` version of the product rule (requiring `F`-continuity of `g`). -/
theorem FilterDifferentiableAt.mul {f g : ℝ → ℝ} {x₀ : ℝ} {F : Filter ℝ}
    (hf : FilterDifferentiableAt f x₀ F) (hg : FilterDifferentiableAt g x₀ F)
    (hgc : FilterContinuousAt g x₀ F) :
    FilterDifferentiableAt (fun x ↦ f x * g x) x₀ F :=
  (hf.hasFilterDerivAt.mul hg.hasFilterDerivAt hgc).filterDifferentiableAt

/-- Totalized `filterDeriv` formulation of the product rule for a proper filter `F`. -/
theorem filterDeriv_mul {f g : ℝ → ℝ} {x₀ : ℝ} {F : Filter ℝ} [F.NeBot]
    (hf : FilterDifferentiableAt f x₀ F) (hg : FilterDifferentiableAt g x₀ F)
    (hgc : FilterContinuousAt g x₀ F) :
    filterDeriv (fun x ↦ f x * g x) x₀ F =
      filterDeriv f x₀ F * g x₀ + filterDeriv g x₀ F * f x₀ :=
  (hf.hasFilterDerivAt.mul hg.hasFilterDerivAt hgc).filterDeriv

end ProductRule

section QuotientRule

/-- Quotient rule for filter differentiation: if `f` and `g` have filter derivatives `f'` and
`g'` at `x₀` along `F`, `g` is `F`-continuous at `x₀`, and `g x₀ ≠ 0`, then `fun x ↦ f x / g x`
has filter derivative `(f' * g x₀ - g' * f x₀) / (g x₀) ^ 2` at `x₀` along `F`. Note that
`g (x₀ + h) ≠ 0` holds `F`-eventually from `FilterContinuousAt g x₀ F` and `g x₀ ≠ 0`. -/
theorem HasFilterDerivAt.div {f g : ℝ → ℝ} {f' g' x₀ : ℝ} {F : Filter ℝ}
    (hf : HasFilterDerivAt f f' x₀ F) (hg : HasFilterDerivAt g g' x₀ F)
    (hgc : FilterContinuousAt g x₀ F) (hg0 : g x₀ ≠ 0) :
    HasFilterDerivAt (fun x ↦ f x / g x)
      ((f' * g x₀ - g' * f x₀) / (g x₀) ^ 2) x₀ F := by
  rw [hasFilterDerivAt_iff] at hf hg ⊢
  rw [filterContinuousAt_iff] at hgc
  have hden : Filter.Tendsto (fun h : ℝ ↦ g x₀ * g (x₀ + h)) F (𝓝 (g x₀ * g x₀)) :=
    tendsto_const_nhds.mul hgc
  have hden_ne : g x₀ * g x₀ ≠ 0 := mul_ne_zero hg0 hg0
  have hnum :
      Filter.Tendsto
        (fun h : ℝ ↦ g x₀ * filterDiffQuot f x₀ h - f x₀ * filterDiffQuot g x₀ h)
        F (𝓝 (g x₀ * f' - f x₀ * g')) :=
    (tendsto_const_nhds.mul hf).sub (tendsto_const_nhds.mul hg)
  have hdiv :
      Filter.Tendsto
        (fun h : ℝ ↦
          (g x₀ * filterDiffQuot f x₀ h - f x₀ * filterDiffQuot g x₀ h) /
            (g x₀ * g (x₀ + h)))
        F (𝓝 ((g x₀ * f' - f x₀ * g') / (g x₀ * g x₀))) :=
    hnum.div hden hden_ne
  have hg_ev : ∀ᶠ h in F, g (x₀ + h) ≠ 0 := hgc.eventually_ne hg0
  have hlim_eq :
      (g x₀ * f' - f x₀ * g') / (g x₀ * g x₀) = (f' * g x₀ - g' * f x₀) / (g x₀) ^ 2 := by
    ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hg_ev] with h hh
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  · simp only [filterDiffQuot_apply]
    field_simp [hg0, hh, hh0]
    ring

/-- `FilterDifferentiableAt` version of the quotient rule. -/
theorem FilterDifferentiableAt.div {f g : ℝ → ℝ} {x₀ : ℝ} {F : Filter ℝ}
    (hf : FilterDifferentiableAt f x₀ F) (hg : FilterDifferentiableAt g x₀ F)
    (hgc : FilterContinuousAt g x₀ F) (hg0 : g x₀ ≠ 0) :
    FilterDifferentiableAt (fun x ↦ f x / g x) x₀ F :=
  (hf.hasFilterDerivAt.div hg.hasFilterDerivAt hgc hg0).filterDifferentiableAt

/-- Totalized `filterDeriv` formulation of the quotient rule for a proper filter `F`. -/
theorem filterDeriv_div {f g : ℝ → ℝ} {x₀ : ℝ} {F : Filter ℝ} [F.NeBot]
    (hf : FilterDifferentiableAt f x₀ F) (hg : FilterDifferentiableAt g x₀ F)
    (hgc : FilterContinuousAt g x₀ F) (hg0 : g x₀ ≠ 0) :
    filterDeriv (fun x ↦ f x / g x) x₀ F =
      (filterDeriv f x₀ F * g x₀ - filterDeriv g x₀ F * f x₀) / (g x₀) ^ 2 :=
  (hf.hasFilterDerivAt.div hg.hasFilterDerivAt hgc hg0).filterDeriv

end QuotientRule

end Papers.arxiv_2506_17751
