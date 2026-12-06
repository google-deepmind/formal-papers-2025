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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Bases.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Filter Differentiation: Core Definitions and Classical Derivative Bridge

Formalizes Sections 2 and 3 of Dmytro Seliutin, *"On differentiation with respect to filters"*
(`arXiv:2506.17751v1`): difference quotients `D_{x₀}(f, h)`, differentiation with respect to a
filter `F` on `ℝ`, uniqueness of filter derivatives for proper (`Filter.NeBot`) filters,
`F`-continuity at a point, punctured neighborhood filter bases `B_δ(x₀) = (x₀ - δ, x₀ + δ) \ {x₀}`,
and the identification of the classical derivative at `x₀` with the filter derivative along the
punctured neighborhood filter at `0`.

## Main declarations

* `Papers.arxiv_2506_17751.filterDiffQuot`: the difference quotient
  `h ↦ (1 / h) * (f (x₀ + h) - f x₀)`.
* `Papers.arxiv_2506_17751.HasFilterDerivAt`,
  `Papers.arxiv_2506_17751.FilterDifferentiableAt`,
  `Papers.arxiv_2506_17751.filterDeriv`: filter differentiability and the value `df/dF(x₀)`.
* `Papers.arxiv_2506_17751.FilterContinuousAt`: `F`-continuity `lim_{h → F} f (a + h) = f a`.
* `Papers.arxiv_2506_17751.puncturedBall`, `Papers.arxiv_2506_17751.isBasis_puncturedBall`,
  `Papers.arxiv_2506_17751.puncturedFilter`,
  `Papers.arxiv_2506_17751.puncturedFilter_eq_nhdsNE`: punctured neighborhood filter base and
  generated filter `F_{x₀}`.
* `Papers.arxiv_2506_17751.hasDerivAt_iff_hasFilterDerivAt_puncturedFilter_zero`,
  `Papers.arxiv_2506_17751.differentiableAt_iff_filterDifferentiableAt_puncturedFilter_zero`,
  `Papers.arxiv_2506_17751.deriv_eq_filterDeriv_puncturedFilter_zero`: recovery of classical
  differentiability and `deriv f x₀` via the increment filter `puncturedFilter 0` (`𝓝[≠] 0`).

## Source correspondence

* `Diff_Filter.tex`:
  * Section 2 (filter bases and convergence): `Filter.IsBasis`, `Filter.Tendsto`.
  * Section 3, display `D_{x₀}(f, h)` and Definition 1: `filterDiffQuot`,
    `HasFilterDerivAt`, `FilterDifferentiableAt`, `filterDeriv`.
  * Section 3, punctured neighborhood base `(x₀ - δ, x₀ + δ) \ {x₀}` and classical derivative
    recovery: `puncturedBall`, `isBasis_puncturedBall`, `puncturedFilter`,
    `hasDerivAt_iff_hasFilterDerivAt_puncturedFilter_zero`,
    `hasDerivAt_iff_tendsto_slope_puncturedFilter`.
  * Section 4, Definition 2 (`F`-continuity): `FilterContinuousAt`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2506_17751

section CoreDefinitions

/-- The difference quotient `D_{x₀}(f, h) = (1 / h) * (f (x₀ + h) - f x₀)` of `f : ℝ → ℝ` at
`x₀` with increment `h`. By Mathlib's totalized division, `filterDiffQuot f x₀ 0 = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def filterDiffQuot (f : ℝ → ℝ) (x₀ h : ℝ) : ℝ :=
  (1 / h) * (f (x₀ + h) - f x₀)

/-- Definitional unfolding of `filterDiffQuot`. -/
theorem filterDiffQuot_def (f : ℝ → ℝ) (x₀ h : ℝ) :
    filterDiffQuot f x₀ h = (1 / h) * (f (x₀ + h) - f x₀) := by
  rfl

/-- Evaluation lemma for `filterDiffQuot`. -/
@[simp, grind =]
theorem filterDiffQuot_apply (f : ℝ → ℝ) (x₀ h : ℝ) :
    filterDiffQuot f x₀ h = (f (x₀ + h) - f x₀) / h := by
  simp [filterDiffQuot, div_eq_inv_mul]

/-- At increment `h = 0`, the difference quotient vanishes under totalized division. -/
theorem filterDiffQuot_zero (f : ℝ → ℝ) (x₀ : ℝ) :
    filterDiffQuot f x₀ 0 = 0 := by
  simp [filterDiffQuot]

/-- `f : ℝ → ℝ` has derivative `f'` at `x₀` with respect to the filter `F` if the difference
quotient `filterDiffQuot f x₀` converges to `f'` along `F`. -/
@[nolint defsWithUnderscore]
def HasFilterDerivAt (f : ℝ → ℝ) (f' x₀ : ℝ) (F : Filter ℝ) : Prop :=
  Filter.Tendsto (filterDiffQuot f x₀) F (𝓝 f')

/-- Unfolding characterization of `HasFilterDerivAt`. -/
@[simp, grind =]
theorem hasFilterDerivAt_iff (f : ℝ → ℝ) (f' x₀ : ℝ) (F : Filter ℝ) :
    HasFilterDerivAt f f' x₀ F ↔ Filter.Tendsto (filterDiffQuot f x₀) F (𝓝 f') := by
  rfl

/-- Uniqueness of the filter derivative for any proper (`Filter.NeBot`) filter `F`. -/
theorem HasFilterDerivAt.unique {f : ℝ → ℝ} {f₁' f₂' x₀ : ℝ} {F : Filter ℝ} [F.NeBot]
    (h₁ : HasFilterDerivAt f f₁' x₀ F) (h₂ : HasFilterDerivAt f f₂' x₀ F) : f₁' = f₂' :=
  tendsto_nhds_unique h₁ h₂

/-- Monotonicity of `HasFilterDerivAt` under refinement of the filter `F`. -/
theorem HasFilterDerivAt.mono {f : ℝ → ℝ} {f' x₀ : ℝ} {F₁ F₂ : Filter ℝ}
    (h : HasFilterDerivAt f f' x₀ F₂) (hF : F₁ ≤ F₂) :
    HasFilterDerivAt f f' x₀ F₁ :=
  Filter.Tendsto.mono_left h hF

/-- Congruence of `HasFilterDerivAt` for functions agreeing at `x₀` and eventually at `x₀ + h`
along `F`. -/
theorem HasFilterDerivAt.congr_eventuallyEq {f g : ℝ → ℝ} {f' x₀ : ℝ} {F : Filter ℝ}
    (hf : HasFilterDerivAt f f' x₀ F) (heq : ∀ᶠ h in F, f (x₀ + h) = g (x₀ + h))
    (hx₀ : f x₀ = g x₀) :
    HasFilterDerivAt g f' x₀ F := by
  rw [hasFilterDerivAt_iff] at hf ⊢
  refine hf.congr' ?_
  filter_upwards [heq] with h hh
  simp [hh, hx₀]

/-- `f : ℝ → ℝ` is differentiable at `x₀` with respect to `F` if it admits a filter derivative at
`x₀` along `F`. -/
@[expose, nolint defsWithUnderscore]
def FilterDifferentiableAt (f : ℝ → ℝ) (x₀ : ℝ) (F : Filter ℝ) : Prop :=
  ∃ f' : ℝ, HasFilterDerivAt f f' x₀ F

/-- Unfolding characterization of `FilterDifferentiableAt`. -/
@[simp, grind =]
theorem filterDifferentiableAt_iff (f : ℝ → ℝ) (x₀ : ℝ) (F : Filter ℝ) :
    FilterDifferentiableAt f x₀ F ↔ ∃ f' : ℝ, HasFilterDerivAt f f' x₀ F := by
  rfl

/-- Extracting `FilterDifferentiableAt` from `HasFilterDerivAt`. -/
theorem HasFilterDerivAt.filterDifferentiableAt {f : ℝ → ℝ} {f' x₀ : ℝ} {F : Filter ℝ}
    (h : HasFilterDerivAt f f' x₀ F) : FilterDifferentiableAt f x₀ F :=
  ⟨f', h⟩

/-- The derivative `df/dF(x₀)` of `f` at `x₀` with respect to `F`, or `0` when `f` is not
`F`-differentiable at `x₀`. -/
@[nolint defsWithUnderscore]
noncomputable def filterDeriv (f : ℝ → ℝ) (x₀ : ℝ) (F : Filter ℝ) : ℝ := by
  classical exact if h : FilterDifferentiableAt f x₀ F then h.choose else 0

/-- Explicit `if`-`then`-`else` unfolding formula for `filterDeriv`. -/
theorem filterDeriv_def (f : ℝ → ℝ) (x₀ : ℝ) (F : Filter ℝ)
    [Decidable (FilterDifferentiableAt f x₀ F)] :
    filterDeriv f x₀ F = if h : FilterDifferentiableAt f x₀ F then h.choose else 0 := by
  unfold filterDeriv
  classical exact dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- If `f` has filter derivative `f'` at `x₀` along a proper filter `F`, then
`filterDeriv f x₀ F = f'`. -/
theorem HasFilterDerivAt.filterDeriv {f : ℝ → ℝ} {f' x₀ : ℝ} {F : Filter ℝ} [F.NeBot]
    (h : HasFilterDerivAt f f' x₀ F) :
    filterDeriv f x₀ F = f' := by
  classical
  have hd : FilterDifferentiableAt f x₀ F := ⟨f', h⟩
  rw [filterDeriv_def, dite_eq_left hd]
  exact hd.choose_spec.unique h

/-- If `f` is `F`-differentiable at `x₀`, then it has `filterDeriv f x₀ F` as its filter
derivative at `x₀` along `F`. -/
theorem FilterDifferentiableAt.hasFilterDerivAt {f : ℝ → ℝ} {x₀ : ℝ} {F : Filter ℝ}
    (h : FilterDifferentiableAt f x₀ F) :
    HasFilterDerivAt f (filterDeriv f x₀ F) x₀ F := by
  classical
  rw [filterDeriv_def, dite_eq_left h]
  exact h.choose_spec

/-- Outside `FilterDifferentiableAt`, `filterDeriv` takes the default value `0`. -/
theorem filterDeriv_eq_zero_of_not_filterDifferentiableAt {f : ℝ → ℝ} {x₀ : ℝ} {F : Filter ℝ}
    (h : ¬ FilterDifferentiableAt f x₀ F) :
    filterDeriv f x₀ F = 0 := by
  classical
  rw [filterDeriv_def, dite_eq_right h]

/-- `f : ℝ → ℝ` is `F`-continuous at `a` if `f (a + h)` converges to `f a` as `h` tends along
`F`. -/
@[nolint defsWithUnderscore]
def FilterContinuousAt (f : ℝ → ℝ) (a : ℝ) (F : Filter ℝ) : Prop :=
  Filter.Tendsto (fun h : ℝ ↦ f (a + h)) F (𝓝 (f a))

/-- Unfolding characterization of `FilterContinuousAt`. -/
@[simp, grind =]
theorem filterContinuousAt_iff (f : ℝ → ℝ) (a : ℝ) (F : Filter ℝ) :
    FilterContinuousAt f a F ↔ Filter.Tendsto (fun h : ℝ ↦ f (a + h)) F (𝓝 (f a)) := by
  rfl

/-- Classical continuity at `a` implies `F`-continuity at `a` whenever `F ≤ 𝓝 0`. -/
theorem filterContinuousAt_of_continuousAt {f : ℝ → ℝ} {a : ℝ} {F : Filter ℝ}
    (hf : ContinuousAt f a) (hF : F ≤ 𝓝 0) :
    FilterContinuousAt f a F := by
  have hadd : Filter.Tendsto (fun h : ℝ ↦ a + h) F (𝓝 (a + 0)) :=
    (tendsto_const_nhds.add (tendsto_id.mono_left hF))
  rw [add_zero] at hadd
  exact hf.tendsto.comp hadd

/-- For filters `F ≤ 𝓝 0`, `F`-differentiability at `x₀` automatically implies `F`-continuity
at `x₀`. -/
theorem HasFilterDerivAt.filterContinuousAt_of_le_nhds {f : ℝ → ℝ} {f' x₀ : ℝ} {F : Filter ℝ}
    (hf : HasFilterDerivAt f f' x₀ F) (hF : F ≤ 𝓝 0) :
    FilterContinuousAt f x₀ F := by
  have hmul : Filter.Tendsto (fun h : ℝ ↦ h * filterDiffQuot f x₀ h) F (𝓝 (0 * f')) :=
    (tendsto_id.mono_left hF).mul hf
  rw [zero_mul] at hmul
  have hsub : Filter.Tendsto (fun h : ℝ ↦ f (x₀ + h) - f x₀) F (𝓝 0) := by
    refine hmul.congr' ?_
    filter_upwards with h
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · rw [filterDiffQuot_apply, mul_div_cancel₀ _ hh]
  have hadd : Filter.Tendsto (fun h : ℝ ↦ (f (x₀ + h) - f x₀) + f x₀) F (𝓝 (0 + f x₀)) :=
    hsub.add tendsto_const_nhds
  simpa [FilterContinuousAt] using hadd

end CoreDefinitions

section PuncturedFilterAndClassicalBridge

/-- The punctured `δ`-neighborhood `(x₀ - δ, x₀ + δ) \ {x₀}` of `x₀ : ℝ`. -/
@[nolint defsWithUnderscore]
def puncturedBall (x₀ δ : ℝ) : Set ℝ :=
  Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}

/-- Definitional unfolding of `puncturedBall`. -/
theorem puncturedBall_def (x₀ δ : ℝ) :
    puncturedBall x₀ δ = Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀} := by
  rfl

/-- Membership characterization for `puncturedBall`. -/
@[simp, grind =]
theorem mem_puncturedBall_iff {x₀ δ x : ℝ} :
    x ∈ puncturedBall x₀ δ ↔ (x₀ - δ < x ∧ x < x₀ + δ) ∧ x ≠ x₀ := by
  simp [puncturedBall, Set.mem_Ioo, Set.mem_singleton_iff]

/-- For every `δ > 0`, `puncturedBall x₀ δ` is nonempty (hence not equal to `∅`). -/
theorem nonempty_puncturedBall {x₀ δ : ℝ} (hδ : 0 < δ) :
    (puncturedBall x₀ δ).Nonempty :=
  ⟨x₀ + δ / 2, by
    rw [mem_puncturedBall_iff]
    refine ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩

/-- The family `(puncturedBall x₀ δ)_{δ > 0}` forms a filter basis on `ℝ`. -/
theorem isBasis_puncturedBall (x₀ : ℝ) :
    Filter.IsBasis (fun δ : ℝ ↦ 0 < δ) (puncturedBall x₀) where
  nonempty := ⟨1, zero_lt_one⟩
  inter {δ₁ δ₂} hδ₁ hδ₂ := by
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro x hx
    rw [mem_puncturedBall_iff] at hx
    simp only [Set.mem_inter_iff, mem_puncturedBall_iff]
    have hm₁ : min δ₁ δ₂ ≤ δ₁ := min_le_left δ₁ δ₂
    have hm₂ : min δ₁ δ₂ ≤ δ₂ := min_le_right δ₁ δ₂
    exact ⟨⟨⟨by linarith, by linarith⟩, hx.2⟩, ⟨⟨by linarith, by linarith⟩, hx.2⟩⟩

/-- The filter `F_{x₀}` generated by the punctured neighborhood basis
`(puncturedBall x₀ δ)_{δ > 0}`. -/
@[nolint defsWithUnderscore]
def puncturedFilter (x₀ : ℝ) : Filter ℝ :=
  (isBasis_puncturedBall x₀).filter

/-- Definitional unfolding of `puncturedFilter`. -/
theorem puncturedFilter_def (x₀ : ℝ) :
    puncturedFilter x₀ = (isBasis_puncturedBall x₀).filter := by
  rfl

/-- The empty set does not belong to the punctured neighborhood filter basis. -/
theorem empty_notMem_puncturedFilterBasis (x₀ : ℝ) :
    (∅ : Set ℝ) ∉ (isBasis_puncturedBall x₀).filterBasis := by
  rintro ⟨δ, hδ, hEq⟩
  obtain ⟨x, hx⟩ := nonempty_puncturedBall (x₀ := x₀) hδ
  rw [hEq] at hx
  exact hx

/-- `puncturedFilter x₀` is a proper (`Filter.NeBot`) filter for every `x₀ : ℝ`. -/
theorem neBot_puncturedFilter (x₀ : ℝ) : (puncturedFilter x₀).NeBot := by
  rw [puncturedFilter_def, Filter.neBot_iff, Ne, ← Filter.empty_mem_iff_bot,
    (isBasis_puncturedBall x₀).mem_filter_iff]
  rintro ⟨δ, hδ, hsub⟩
  obtain ⟨x, hx⟩ := nonempty_puncturedBall (x₀ := x₀) hδ
  exact hsub hx

/-- `puncturedFilter x₀` coincides with Mathlib's punctured neighborhood filter `𝓝[≠] x₀`. -/
theorem puncturedFilter_eq_nhdsNE (x₀ : ℝ) :
    puncturedFilter x₀ = 𝓝[≠] x₀ := by
  have h1 : (puncturedFilter x₀).HasBasis (fun δ : ℝ ↦ 0 < δ) (puncturedBall x₀) :=
    (isBasis_puncturedBall x₀).hasBasis
  have h2 : (𝓝[≠] x₀).HasBasis (fun δ : ℝ ↦ 0 < δ) (puncturedBall x₀) := by
    have hb := Metric.nhds_basis_ball (x := x₀)
    have hw := hb.inf_principal ({x₀}ᶜ : Set ℝ)
    have heq : (fun δ : ℝ ↦ Metric.ball x₀ δ ∩ {x₀}ᶜ) = puncturedBall x₀ := by
      ext δ x
      rw [puncturedBall_def, Real.ball_eq_Ioo, Set.sdiff_eq]
    rw [heq] at hw
    exact hw
  exact h1.eq_of_same_basis h2

/-- Classical differentiability of `f` at `x₀` with derivative `f'` is equivalent to
`HasFilterDerivAt f f' x₀ (puncturedFilter 0)`. -/
theorem hasDerivAt_iff_hasFilterDerivAt_puncturedFilter_zero
    {f : ℝ → ℝ} {f' x₀ : ℝ} :
    HasDerivAt f f' x₀ ↔ HasFilterDerivAt f f' x₀ (puncturedFilter 0) := by
  rw [hasDerivAt_iff_tendsto_slope_zero, hasFilterDerivAt_iff, puncturedFilter_eq_nhdsNE]
  refine ⟨fun h ↦ h.congr (fun t ↦ ?_), fun h ↦ h.congr (fun t ↦ ?_)⟩
  · simp [smul_eq_mul, div_eq_inv_mul, filterDiffQuot_apply]
  · simp [smul_eq_mul, div_eq_inv_mul, filterDiffQuot_apply]

/-- Classical `DifferentiableAt ℝ f x₀` is equivalent to `FilterDifferentiableAt` along
`puncturedFilter 0`. -/
theorem differentiableAt_iff_filterDifferentiableAt_puncturedFilter_zero
    {f : ℝ → ℝ} {x₀ : ℝ} :
    DifferentiableAt ℝ f x₀ ↔ FilterDifferentiableAt f x₀ (puncturedFilter 0) := by
  constructor
  · intro hd
    exact ⟨_, hasDerivAt_iff_hasFilterDerivAt_puncturedFilter_zero.mp hd.hasDerivAt⟩
  · rintro ⟨f', hf'⟩
    exact (hasDerivAt_iff_hasFilterDerivAt_puncturedFilter_zero.mpr hf').differentiableAt

/-- Classical `deriv f x₀` coincides with `filterDeriv f x₀ (puncturedFilter 0)`. -/
theorem deriv_eq_filterDeriv_puncturedFilter_zero (f : ℝ → ℝ) (x₀ : ℝ) :
    deriv f x₀ = filterDeriv f x₀ (puncturedFilter 0) := by
  have : (puncturedFilter (0 : ℝ)).NeBot := neBot_puncturedFilter 0
  rcases Classical.em (DifferentiableAt ℝ f x₀) with hd | hnd
  · have h1 : HasFilterDerivAt f (deriv f x₀) x₀ (puncturedFilter 0) :=
      hasDerivAt_iff_hasFilterDerivAt_puncturedFilter_zero.mp hd.hasDerivAt
    exact h1.filterDeriv.symm
  · have hnd' : ¬ FilterDifferentiableAt f x₀ (puncturedFilter 0) := by
      rwa [← differentiableAt_iff_filterDifferentiableAt_puncturedFilter_zero]
    rw [deriv_zero_of_not_differentiableAt hnd,
      filterDeriv_eq_zero_of_not_filterDifferentiableAt hnd']

/-- If one evaluates the unshifted difference quotient `x ↦ (f x - f x₀) / (x - x₀)` instead of
`D_{x₀}(f, h)`, then convergence along `puncturedFilter x₀` is equivalent to `HasDerivAt f f' x₀`.
-/
theorem hasDerivAt_iff_tendsto_slope_puncturedFilter {f : ℝ → ℝ} {f' x₀ : ℝ} :
    HasDerivAt f f' x₀ ↔
      Filter.Tendsto (fun x : ℝ ↦ (f x - f x₀) / (x - x₀)) (puncturedFilter x₀) (𝓝 f') := by
  rw [hasDerivAt_iff_tendsto_slope, puncturedFilter_eq_nhdsNE]
  refine ⟨fun h ↦ h.congr (fun x ↦ ?_), fun h ↦ h.congr (fun x ↦ ?_)⟩
  · simp [slope_def_field]
  · simp [slope_def_field]

end PuncturedFilterAndClassicalBridge

end Papers.arxiv_2506_17751
