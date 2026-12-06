module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
public import Papers.arxiv_2503_07134.HalfLineSpaces
public import Papers.arxiv_2503_07134.PiecewiseSpaces

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.IntervalIntegral
import TauCeti.MeasureTheory.VectorMeasure.RiemannSums
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Topology.Order.ProjIcc

/-!
# Volterra–Stieltjes Integration for Half-Open `PC₁([a, b), F)` Integrators

This module formalizes the Stieltjes integration framework for piecewise-continuous integrands and
half-open piecewise-`C¹` integrators (`PC₁([a, b), F)`) from Nico Tauchnitz's *Optimal control
problems with free right end point* (`arXiv:2503.07134`), using canonical `TauCeti` vector
measures (`BoundedVariationOn.vectorMeasureIcc`).

## Main declarations

### Finite-horizon Stieltjes measure decomposition

- `IsPiecewiseC1HalfOpen.tendsto_nhdsLT_of_witness`,
  `IsPiecewiseC1HalfOpen.leftLim_eq_of_witness`, `IsPiecewiseC1HalfOpen.tendsto_nhdsLT_leftLim`,
  `IsPiecewiseC1HalfOpen.continuousWithinAt_Icc`: left limits at `b` and right continuity on
  `[a, b]`.
- `IsPiecewiseC1HalfOpen.pwDeriv_eqOn_Ico`, `IsPiecewiseC1HalfOpen.pwDeriv_ae_eq`,
  `IsPiecewiseC1HalfOpen.intervalIntegrable_pwDeriv`,
  `IsPiecewiseC1HalfOpen.pwDeriv_bddAbove_norm`: piecewise derivative agreement and integrability.
- `IsPiecewiseC1HalfOpen.vectorMeasureIcc_eq_add_of_witness`,
  `IsPiecewiseC1HalfOpen.vectorMeasureIcc_eq_add`,
  `IsPiecewiseC1HalfOpen.vectorMeasureIcc_eq_add_dirac`: exact decomposition into an absolutely
  continuous Lebesgue density part `(volume.restrict (Ioc a b)).withDensityᵥ (pwDeriv g b)` plus
  a terminal jump atom at `b`.

### `StieltjesIGL` integration formula, linearity, bounds, and specializations

- `IsPiecewiseC1HalfOpen.integrable_of_bound`,
  `IsPiecewiseC1HalfOpen.integrableOn_of_bound`,
  `IsPiecewiseContinuousOn.integrable_vectorMeasureIcc`,
  `IsPiecewiseContinuousOn.integrableOn_vectorMeasureIcc`,
  `IsPiecewiseContinuousOn.intervalIntegrable_bilin_pwDeriv`: integrability helpers.
- `stieltjes_integral_Ioc_eq`, `stieltjes_integral_Ioc_eq_ite`, `stieltjes_integral_Ioc_right`,
  `stieltjes_integral_Icc_eq`, `stieltjesIGL_bilin`,
  `stieltjes_integral_Ioc_eq_of_isPiecewiseC1On`: general bilinear `StieltjesIGL` integration
  formulas.
- `stieltjesIGL`, `stieltjesIGL_Ioc`, `stieltjesIGL_Ioc_ite`: scalar `ContinuousLinearMap.mul ℝ ℝ`
  specializations.
- `stieltjes_inner_Ioc_eq`, `stieltjes_inner_Ioc_eq_ite`, `stieltjes_inner_Ioc_a_b`: inner-product
  (`innerSL ℝ`) specializations.
- `stieltjes_clm_Ioc_eq`, `stieltjes_clm_Ioc_eq_ite`, `stieltjes_apply_Ioc_eq`,
  `stieltjes_lsmul_Ioc_eq`, `stieltjes_lsmul_flip_Ioc_eq`: linear-operator and scalar-action
  specializations.
- `stieltjes_integral_Ioc_const`, `stieltjes_integral_Ioc_const_of_le`, `stieltjes_mul_Ioc_const`,
  `stieltjes_inner_Ioc_const`: constant-integrand increment formulas.
- `stieltjes_integral_Ioc_congr`, `stieltjes_integral_Ioc_add`, `stieltjes_integral_Ioc_sub`,
  `stieltjes_integral_Ioc_neg`, `stieltjes_integral_Ioc_smul`,
  `stieltjes_integral_Ioc_add_adjacent`, `norm_stieltjes_integral_Ioc_le`,
  `stieltjes_integral_Ioc_mono`, `stieltjes_integral_Ioc_continuousOn_Ico`,
  `stieltjes_integral_Ioc_intervalIntegrable`: linearity, interval additivity, norm bounds, scalar
  monotonicity, and primitive continuity.

### Riemann–Stieltjes tagged sums and Stieltjes Fubini identity

- `IsPiecewiseC1HalfOpen.tendsto_sum_tagged_sub_of_continuousOn`,
  `IsPiecewiseC1HalfOpen.tendsto_sum_tagged_sub_of_isPiecewiseContinuousOn`,
  `IsPiecewiseC1HalfOpen.tendsto_sum_tagged_sub_mul_of_isPiecewiseContinuousOn`: Riemann–Stieltjes
  tagged-sum convergence as partition mesh tends to `0`.
- `aestronglyMeasurable_prod_of_caratheodory`, `stieltjes_integral_fubini_triangle`,
  `stieltjes_integral_fubini_triangle_of_continuousOn`,
  `stieltjes_integral_fubini_triangle_of_isPiecewiseContinuousOn`,
  `stieltjes_inner_fubini_triangle`,
  `stieltjes_inner_fubini_triangle_of_isPiecewiseContinuousOn`: Stieltjes triangle Fubini swap.

## Source correspondence

- `5-1-Vorbereitungen.tex` (`StieltjesIGL`, lines 24–42):
  `IsPiecewiseC1HalfOpen.vectorMeasureIcc_eq_add_of_witness`,
  `IsPiecewiseC1HalfOpen.tendsto_sum_tagged_sub_of_isPiecewiseContinuousOn`,
  `stieltjesIGL`, `stieltjesIGL_bilin`.
- `5-2-PMP.tex`, `5-4-Beweis.tex`: `stieltjes_inner_Ioc_eq`, `stieltjes_clm_Ioc_eq`,
  `stieltjes_integral_Ioc_eq_of_isPiecewiseC1On`.
- `5-6-Arrow.tex` (lines 85–115): `stieltjes_integral_fubini_triangle`,
  `stieltjes_inner_fubini_triangle_of_isPiecewiseContinuousOn`, `stieltjes_inner_Ioc_const`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Function

namespace Papers.arxiv_2503_07134

private lemma tendsto_nhdsLT_of_continuousWithinAt_Icc_vs {F : Type*} [TopologicalSpace F]
    {g : ℝ → F} {a b : ℝ} (hab : a < b) (hb : ContinuousWithinAt g (Icc a b) b) :
    Tendsto g (𝓝[<] b) (𝓝 (g b)) := by
  refine hb.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
    (tendsto_id.mono_left nhdsWithin_le_nhds) ?_)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with u hua hub
  exact ⟨hua.le, hub.le⟩

private lemma withDensityᵥ_dirac_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (b : ℝ) (v : F) :
    (Measure.dirac b).withDensityᵥ (fun _ ↦ v) = VectorMeasure.dirac b v := by
  ext s hs
  rw [withDensityᵥ_apply (integrable_const v) hs, setIntegral_const]
  by_cases hb : b ∈ s <;> simp [hb, hs]

private lemma restrict_withDensityᵥ_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν : Measure ℝ} {h : ℝ → F} (hh : Integrable h ν) {s : Set ℝ} (hs : MeasurableSet s) :
    (ν.withDensityᵥ h).restrict s = (ν.restrict s).withDensityᵥ h := by
  ext t ht
  rw [VectorMeasure.restrict_apply _ hs ht, withDensityᵥ_apply hh (ht.inter hs),
    withDensityᵥ_apply hh.restrict ht, Measure.restrict_restrict ht, Set.inter_comm]

private lemma dirac_integrable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {b : ℝ} {v : F} (f : ℝ → E) : (VectorMeasure.dirac b v).Integrable f := by
  rw [VectorMeasure.Integrable, VectorMeasure.variation_dirac]
  refine (integrable_const (f b)).smul_measure ENNReal.coe_ne_top |>.congr ?_
  exact Measure.ae_smul_measure ((ae_eq_dirac f).mono fun _ hx ↦ hx.symm) _

/-! ### Finite-horizon Stieltjes measure decomposition -/

section Decomposition

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g g₀ : ℝ → F} {a b : ℝ}

/-- If `g₀` is a `TauCeti.IsPiecewiseC1On` witness for `g ∈ PC₁([a, b), F)` with `a < b`, then
`g t → g₀ b` as `t → b⁻`. -/
theorem IsPiecewiseC1HalfOpen.tendsto_nhdsLT_of_witness (hab : a < b)
    (hg₀ : TauCeti.IsPiecewiseC1On g₀ a b) (heq : EqOn g g₀ (Ico a b)) :
    Tendsto g (𝓝[<] b) (𝓝 (g₀ b)) := by
  refine (tendsto_nhdsLT_of_continuousWithinAt_Icc_vs hab
    ((uIcc_of_le hab.le ▸ hg₀.continuousOn) b (right_mem_Icc.mpr hab.le))).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with u hua hub
  exact (heq ⟨hua.le, hub⟩).symm

/-- For any `TauCeti.IsPiecewiseC1On` witness `g₀` of `g ∈ PC₁([a, b), F)` (`a < b`), the strict
left limit `Function.leftLim g b` equals `g₀ b`. -/
theorem IsPiecewiseC1HalfOpen.leftLim_eq_of_witness (hab : a < b)
    (hg₀ : TauCeti.IsPiecewiseC1On g₀ a b) (heq : EqOn g g₀ (Ico a b)) :
    Function.leftLim g b = g₀ b := by
  have : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hab⟩
  exact leftLim_eq_of_tendsto (IsPiecewiseC1HalfOpen.tendsto_nhdsLT_of_witness hab hg₀ heq)

/-- Any `g ∈ PC₁([a, b), F)` (`a < b`) converges to `Function.leftLim g b` as `t → b⁻`. -/
theorem IsPiecewiseC1HalfOpen.tendsto_nhdsLT_leftLim (hg : IsPiecewiseC1HalfOpen g a b)
    (hab : a < b) : Tendsto g (𝓝[<] b) (𝓝 (Function.leftLim g b)) := by
  obtain ⟨g₀, hg₀, heq⟩ := hg
  rw [IsPiecewiseC1HalfOpen.leftLim_eq_of_witness hab hg₀ heq]
  exact IsPiecewiseC1HalfOpen.tendsto_nhdsLT_of_witness hab hg₀ heq

/-- Every `g ∈ PC₁([a, b), F)` (`a ≤ b`) is right-continuous within `[x, b]` at each `x ∈ [a, b]`.
-/
theorem IsPiecewiseC1HalfOpen.continuousWithinAt_Icc (hg : IsPiecewiseC1HalfOpen g a b)
    (hab : a ≤ b) : ∀ x ∈ Icc a b, ContinuousWithinAt g (Icc x b) x := by
  intro x hx
  rcases hx.2.eq_or_lt with rfl | hxb
  · rw [Icc_self]; exact continuousWithinAt_singleton
  · refine (hg.continuousOn_Ico x ⟨hx.1, hxb⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxb), self_mem_nhdsWithin] with u hub hu
    exact ⟨hx.1.trans hu.1, hub⟩

/-- On `[a, b)`, `pwDeriv g b` agrees with `pwDeriv g₀ b` for any `PC₁([a, b), F)` witness `g₀`. -/
theorem IsPiecewiseC1HalfOpen.pwDeriv_eqOn_Ico (heq : EqOn g g₀ (Ico a b)) :
    EqOn (pwDeriv g b) (pwDeriv g₀ b) (Ico a b) := by
  intro t ht
  rw [pwDeriv_of_lt ht.2, pwDeriv_of_lt ht.2,
    ← derivWithin_inter (Iio_mem_nhds ht.2) (f := g),
    ← derivWithin_inter (Iio_mem_nhds ht.2) (f := g₀)]
  exact derivWithin_congr (fun u hu ↦ heq ⟨ht.1.trans hu.1, hu.2⟩) (heq ht)

/-- On `(a, b]`, `pwDeriv g b` agrees `volume`-a.e. with `pwDeriv g₀ b`. -/
theorem IsPiecewiseC1HalfOpen.pwDeriv_ae_eq (heq : EqOn g g₀ (Ico a b)) :
    pwDeriv g b =ᵐ[volume.restrict (Ioc a b)] pwDeriv g₀ b := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact IsPiecewiseC1HalfOpen.pwDeriv_eqOn_Ico heq (Ioo_subset_Ico_self ht)

/-- For `g ∈ PC₁([a, b), F)` (`a < b`), `pwDeriv g b` is interval-integrable on `a..b`. -/
theorem IsPiecewiseC1HalfOpen.intervalIntegrable_pwDeriv (hg : IsPiecewiseC1HalfOpen g a b)
    (hab : a < b) : IntervalIntegrable (pwDeriv g b) volume a b := by
  obtain ⟨g₀, hg₀, heq⟩ := hg
  have hint := (isPiecewiseContinuousOn_pwDeriv hg₀ hab.le).intervalIntegrable hab.le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le] at hint ⊢
  exact hint.congr_fun_ae (IsPiecewiseC1HalfOpen.pwDeriv_ae_eq heq).symm

/-- For `g ∈ PC₁([a, b), F)` (`a < b`), `‖pwDeriv g b t‖` is uniformly bounded on `[a, b)`. -/
theorem IsPiecewiseC1HalfOpen.pwDeriv_bddAbove_norm (hg : IsPiecewiseC1HalfOpen g a b)
    (hab : a < b) : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ico a b, ‖pwDeriv g b t‖ ≤ L := by
  obtain ⟨g₀, hg₀, heq⟩ := hg
  obtain ⟨L, hL⟩ := (isPiecewiseContinuousOn_pwDeriv hg₀ hab.le).bddAbove_norm
  refine ⟨max L 0, le_max_right _ _, fun t ht ↦ ?_⟩
  rw [IsPiecewiseC1HalfOpen.pwDeriv_eqOn_Ico heq ht]
  exact (hL ⟨t, Ico_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _)

private lemma pwDeriv_intervalIntegral_eq_sub [CompleteSpace F]
    (hg₀ : TauCeti.IsPiecewiseC1On g₀ a b) {x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    ∫ t in a..x, pwDeriv g₀ b t = g₀ x - g₀ a := by
  have hab : a ≤ b := hax.trans hxb
  have hcont : ContinuousOn g₀ (Icc a x) :=
    (uIcc_of_le hab ▸ hg₀.continuousOn).mono (Icc_subset_Icc_right hxb)
  have hint : IntervalIntegrable (pwDeriv g₀ b) volume a x :=
    ((isPiecewiseContinuousOn_pwDeriv hg₀ hab).intervalIntegrable hab).mono_set
      (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl ⟨hax, hxb⟩)))
  have hderiv : ∀ t ∈ Ioo a x, HasDerivWithinAt g₀ (pwDeriv g₀ b t) (Ioi t) t := by
    intro t ht
    have ht_Ico : t ∈ Ico a b := ⟨ht.1.le, ht.2.trans_le hxb⟩
    rw [pwDeriv_of_lt ht_Ico.2]
    exact (((tauCeti_isPiecewiseC1On_iff_pwDeriv hab).mp hg₀).2.1 t ht_Ico).hasDerivWithinAt.mono
      Ioi_subset_Ici_self
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hax hcont hderiv hint

/-- **Finite-horizon Stieltjes measure decomposition** (witness form) for `g ∈ PC₁([a, b), F)` with
`a < b`: `(hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le` splits as the sum of the
Lebesgue-density vector measure of `pwDeriv g₀ b` on `(a, b]` and the Dirac jump at `b`. -/
theorem IsPiecewiseC1HalfOpen.vectorMeasureIcc_eq_add_of_witness [CompleteSpace F]
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) (hg₀ : TauCeti.IsPiecewiseC1On g₀ a b)
    (heq : EqOn g g₀ (Ico a b)) :
    (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le =
      (volume.restrict (Ioc a b)).withDensityᵥ (pwDeriv g₀ b) +
        (Measure.dirac b).withDensityᵥ (fun _ ↦ g b - g₀ b) := by
  have hpw_int : Integrable (pwDeriv g₀ b) (volume.restrict (Ioc a b)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      ((isPiecewiseContinuousOn_pwDeriv hg₀ hab.le).intervalIntegrable hab.le)
  symm
  refine ((hg.boundedVariationOn hab.le).eq_vectorMeasureIcc_iff hab.le
    (hg.continuousWithinAt_Icc hab.le) _).mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext s hs
    rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hs, add_apply, add_apply,
      withDensityᵥ_apply hpw_int (hs.inter measurableSet_Ioc), withDensityᵥ_apply hpw_int hs,
      withDensityᵥ_dirac_const]
    have hdir : VectorMeasure.dirac b (g b - g₀ b) (s ∩ Ioc a b) =
        VectorMeasure.dirac b (g b - g₀ b) s := by
      by_cases hbs : b ∈ s
      · rw [VectorMeasure.dirac_apply_of_mem (hs.inter measurableSet_Ioc) ⟨hbs, hab, le_rfl⟩,
          VectorMeasure.dirac_apply_of_mem hs hbs]
      · rw [VectorMeasure.dirac_apply_of_notMem (fun (h : b ∈ s ∩ Ioc a b) ↦ hbs h.1),
          VectorMeasure.dirac_apply_of_notMem hbs]
    rw [hdir, Measure.restrict_restrict (hs.inter measurableSet_Ioc), Measure.restrict_restrict hs,
      Set.inter_assoc, Set.inter_self]
  · rw [add_apply, withDensityᵥ_apply hpw_int measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hx.2),
      ← intervalIntegral.integral_of_le hx.1, pwDeriv_intervalIntegral_eq_sub hg₀ hx.1 hx.2,
      withDensityᵥ_dirac_const]
    have hga : g₀ a = g a := (heq (left_mem_Ico.mpr hab)).symm
    rcases hx.2.eq_or_lt with rfl | hxb
    · rw [VectorMeasure.dirac_apply_of_mem measurableSet_Ioc ⟨hab, le_rfl⟩, hga]; abel
    · rw [VectorMeasure.dirac_apply_of_notMem (fun (h : b ∈ Ioc a x) ↦ hxb.not_ge h.2), add_zero,
        hga, (heq ⟨hx.1, hxb⟩).symm]

/-- **Finite-horizon Stieltjes measure decomposition** for `g ∈ PC₁([a, b), F)` (`a < b`):
`(hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le` equals the sum of
`(volume.restrict (Ioc a b)).withDensityᵥ (pwDeriv g b)` and the Dirac jump at `b`. -/
theorem IsPiecewiseC1HalfOpen.vectorMeasureIcc_eq_add [CompleteSpace F]
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) :
    (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le =
      (volume.restrict (Ioc a b)).withDensityᵥ (pwDeriv g b) +
        (Measure.dirac b).withDensityᵥ (fun _ ↦ g b - Function.leftLim g b) := by
  obtain ⟨g₀, hg₀, heq⟩ := id hg
  rw [hg.vectorMeasureIcc_eq_add_of_witness hab hg₀ heq,
    IsPiecewiseC1HalfOpen.leftLim_eq_of_witness hab hg₀ heq,
    WithDensityᵥEq.congr_ae (IsPiecewiseC1HalfOpen.pwDeriv_ae_eq heq).symm]

/-- Dirac-measure form of the finite-horizon Stieltjes measure decomposition for
`g ∈ PC₁([a, b), F)`. -/
theorem IsPiecewiseC1HalfOpen.vectorMeasureIcc_eq_add_dirac [CompleteSpace F]
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) :
    (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le =
      (volume.restrict (Ioc a b)).withDensityᵥ (pwDeriv g b) +
        VectorMeasure.dirac b (g b - Function.leftLim g b) := by
  rw [hg.vectorMeasureIcc_eq_add hab, withDensityᵥ_dirac_const]

end Decomposition

/-! ### Integrability, `StieltjesIGL`, linearity, bounds, and specializations -/

section StieltjesIGLSection

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {f f₁ f₂ : ℝ → E} {g : ℝ → F} {a b c d : ℝ}

omit [NormedSpace ℝ E] [CompleteSpace G] in
/-- Any bounded `volume.restrict (Ioc a b)`-a.e.-strongly-measurable function is integrable against
the finite-horizon Stieltjes vector measure of `g ∈ PC₁([a, b), F)`. -/
theorem IsPiecewiseC1HalfOpen.integrable_of_bound (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioc a b)))
    {C : ℝ} (hf_bdd : ∀ t ∈ Ioc a b, ‖f t‖ ≤ C) :
    ((hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le).Integrable f := by
  rw [hg.vectorMeasureIcc_eq_add_dirac hab]
  refine VectorMeasure.Integrable.add_vectorMeasure ?_ (dirac_integrable f)
  refine VectorMeasure.integrable_withDensityᵥ_of_bound hf_meas C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hf_bdd t ht

omit [NormedSpace ℝ E] [CompleteSpace G] in
/-- Any function `f` that is `AEStronglyMeasurable` on `Ioc c b` (`a ≤ c`) and bounded there is
`IntegrableOn` `(Ioc c b)` against the Stieltjes vector measure of `g ∈ PC₁([a, b), F)`. -/
theorem IsPiecewiseC1HalfOpen.integrableOn_of_bound (hg : IsPiecewiseC1HalfOpen g a b)
    (hab : a < b) (hc : a ≤ c) (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioc c b)))
    {C : ℝ} (hf_bdd : ∀ t ∈ Ioc c b, ‖f t‖ ≤ C) :
    ((hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le).IntegrableOn f (Ioc c b) := by
  have hsub : Ioc c b ⊆ Ioc a b := Ioc_subset_Ioc_left hc
  let f₀ : ℝ → E := (Ioc c b).indicator f
  have hf₀_meas : AEStronglyMeasurable f₀ (volume.restrict (Ioc a b)) := by
    have heq : Measure.restrict (volume.restrict (Ioc a b)) (Ioc c b) =
        volume.restrict (Ioc c b) := by
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr (heq ▸ hf_meas)
  have hf₀_bdd : ∀ t ∈ Ioc a b, ‖f₀ t‖ ≤ max C 0 := fun t _ ↦ by
    by_cases ht : t ∈ Ioc c b
    · simp only [f₀, Set.indicator_of_mem ht]; exact (hf_bdd t ht).trans (le_max_left _ _)
    · simp [f₀, ht]
  have hint := (hg.integrable_of_bound hab hf₀_meas hf₀_bdd).integrableOn (s := Ioc c b)
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
    VectorMeasure.variation_restrict measurableSet_Ioc] at hint ⊢
  exact hint.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
    Set.indicator_of_mem ht f)

omit [NormedSpace ℝ E] [CompleteSpace G] in
/-- Every piecewise-continuous function on `[a, b]` is integrable against the Stieltjes vector
measure of `g ∈ PC₁([a, b), F)`. -/
theorem IsPiecewiseContinuousOn.integrable_vectorMeasureIcc (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) :
    ((hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le).Integrable f := by
  obtain ⟨C, hC⟩ := hf.bddAbove_norm
  exact hg.integrable_of_bound hab
    (hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    fun t ht ↦ hC ⟨t, Ioc_subset_Icc_self ht, rfl⟩

omit [NormedSpace ℝ E] [CompleteSpace G] in
/-- Every piecewise-continuous function on `[a, b]` is integrable on any set `s` against the
Stieltjes vector measure of `g ∈ PC₁([a, b), F)`. -/
theorem IsPiecewiseContinuousOn.integrableOn_vectorMeasureIcc
    (hf : IsPiecewiseContinuousOn f a b) (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b)
    (s : Set ℝ) :
    ((hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le).IntegrableOn f s :=
  (hf.integrable_vectorMeasureIcc hg hab).integrableOn

omit [CompleteSpace F] [CompleteSpace G] in
/-- For `f ∈ PC([a, b], E)` and `g ∈ PC₁([a, b), F)` (`a < b`), the paired integrand
`t ↦ B (f t) (pwDeriv g b t)` is interval-integrable on `c..d` for any `c, d ∈ [a, b]`. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable_bilin_pwDeriv (B : E →L[ℝ] F →L[ℝ] G)
    (hf : IsPiecewiseContinuousOn f a b) (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b)
    {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    IntervalIntegrable (fun t ↦ B (f t) (pwDeriv g b t)) volume c d := by
  obtain ⟨g₀, hg₀, heq⟩ := id hg
  have hpw := isPiecewiseContinuousOn_pwDeriv hg₀ hab.le
  obtain ⟨Cf, hCf⟩ := hf.bddAbove_norm
  obtain ⟨Cg, hCg⟩ := hpw.bddAbove_norm
  have hf_m : AEStronglyMeasurable f (volume.restrict (Ioc a b)) :=
    hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hpw_m : AEStronglyMeasurable (pwDeriv g b) (volume.restrict (Ioc a b)) :=
    (hpw.aestronglyMeasurable.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).congr
      (IsPiecewiseC1HalfOpen.pwDeriv_ae_eq heq).symm
  have hint_ab : IntervalIntegrable (fun t ↦ B (f t) (pwDeriv g b t)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    refine Integrable.of_bound (B.aestronglyMeasurable_comp₂ hf_m hpw_m)
      (‖B‖ * max Cf 0 * max Cg 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (IsPiecewiseC1HalfOpen.pwDeriv_ae_eq heq).symm] with t ht heq_t
    have hle_f : ‖f t‖ ≤ max Cf 0 := (hCf ⟨t, Ioc_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _)
    have hle_g : ‖pwDeriv g b t‖ ≤ max Cg 0 := by
      rw [← heq_t]; exact (hCg ⟨t, Ioc_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _)
    exact (B.le_opNorm₂ _ _).trans (by gcongr)
  exact hint_ab.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (.inl hc)) (mem_uIcc.mpr (.inl hd)))

private lemma variation_vectorMeasureIcc_add_dirac_zero (hg : IsPiecewiseC1HalfOpen g a b)
    (hab : a < b) {s : Set ℝ} (hbs : b ∉ s) :
    ((hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le).variation s ≤
      ((volume.restrict (Ioc a b)).withDensityᵥ (pwDeriv g b)).variation s := by
  rw [hg.vectorMeasureIcc_eq_add_dirac hab]
  have hdir : (VectorMeasure.dirac b (g b - Function.leftLim g b)).variation s = 0 := by
    rw [VectorMeasure.variation_dirac, smul_apply, smul_eq_mul, Measure.dirac_apply,
      Set.indicator_of_notMem hbs, mul_zero]
  exact (VectorMeasure.variation_add_le s : _).trans_eq (by rw [add_apply, hdir, add_zero])

omit [CompleteSpace G] in
private lemma stieltjes_integral_Ioc_ac_eq {g₀ : ℝ → F}
    (hab : a < b) (hg₀ : TauCeti.IsPiecewiseC1On g₀ a b)
    (heq : EqOn g g₀ (Ico a b)) {c : ℝ} (hc : c ∈ Icc a b)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioc c b)))
    {C : ℝ} (hf_bdd : ∀ t ∈ Ioc c b, ‖f t‖ ≤ C) :
    ∫ᵛ t in Ioc c b, f t ∂[B; (volume.restrict (Ioc a b)).withDensityᵥ (pwDeriv g₀ b)] =
      ∫ t in c..b, B (f t) (pwDeriv g b t) := by
  have hsub : Ioc c b ⊆ Ioc a b := Ioc_subset_Ioc_left hc.1
  have hpw_ab : Integrable (pwDeriv g₀ b) (volume.restrict (Ioc a b)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      ((isPiecewiseContinuousOn_pwDeriv hg₀ hab.le).intervalIntegrable hab.le)
  have hpw_int : Integrable (pwDeriv g₀ b) (volume.restrict (Ioc c b)) :=
    hpw_ab.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hres : ((volume.restrict (Ioc a b)).withDensityᵥ (pwDeriv g₀ b)).restrict (Ioc c b) =
      (volume.restrict (Ioc c b)).withDensityᵥ (pwDeriv g₀ b) := by
    rw [restrict_withDensityᵥ_integrable hpw_ab measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
  have hf_int : ((volume.restrict (Ioc c b)).withDensityᵥ (pwDeriv g₀ b)).Integrable f := by
    refine VectorMeasure.integrable_withDensityᵥ_of_bound hf_meas C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hf_bdd t ht
  rw [hres, VectorMeasure.integral_withDensityᵥ B hpw_int hf_int,
    intervalIntegral.integral_of_le hc.2]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [(ae_mono (Measure.restrict_mono hsub le_rfl))
    (IsPiecewiseC1HalfOpen.pwDeriv_ae_eq heq)] with t ht
  rw [ht]

/-- **Main Stieltjes integration formula (`StieltjesIGL`, general bilinear pairing)** on `(c, b]`
for `c ∈ [a, b)`: for `f ∈ PC([a, b], E)` and `g ∈ PC₁([a, b), F)` (`a < b`),
`∫ᵛ t in Ioc c b, f t ∂[B; μ_g]` equals
`(∫ t in c..b, B (f t) (pwDeriv g b t)) + B (f b) (g b - Function.leftLim g b)`. -/
theorem stieltjes_integral_Ioc_eq (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) {c : ℝ} (hc : c ∈ Ico a b) :
    ∫ᵛ t in Ioc c b, f t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ t in c..b, B (f t) (pwDeriv g b t)) + B (f b) (g b - Function.leftLim g b) := by
  obtain ⟨g₀, hg₀, heq⟩ := id hg
  obtain ⟨C, hC⟩ := hf.bddAbove_norm
  have hsub : Ioc c b ⊆ Ioc a b := Ioc_subset_Ioc_left hc.1
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioc c b)) :=
    hf.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (hsub.trans Ioc_subset_Icc_self) le_rfl)
  have hf_bdd : ∀ t ∈ Ioc c b, ‖f t‖ ≤ C := fun t ht ↦ hC ⟨t, Ioc_subset_Icc_self (hsub ht), rfl⟩
  let μ_ac := (volume.restrict (Ioc a b)).withDensityᵥ (pwDeriv g₀ b)
  let μ_jump := (Measure.dirac b).withDensityᵥ (fun _ ↦ g b - g₀ b)
  have hpw_ab : Integrable (pwDeriv g₀ b) (volume.restrict (Ioc a b)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      ((isPiecewiseContinuousOn_pwDeriv hg₀ hab.le).intervalIntegrable hab.le)
  have hac_int : μ_ac.IntegrableOn f (Ioc c b) := by
    have hres : μ_ac.restrict (Ioc c b) = (volume.restrict (Ioc c b)).withDensityᵥ (pwDeriv g₀ b) :=
      by
      rw [restrict_withDensityᵥ_integrable hpw_ab measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
    rw [VectorMeasure.IntegrableOn, hres]
    refine VectorMeasure.integrable_withDensityᵥ_of_bound hf_meas C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hf_bdd t ht
  have hjump_int : μ_jump.IntegrableOn f (Ioc c b) := by
    change (μ_jump.restrict (Ioc c b)).Integrable f
    rw [show μ_jump = VectorMeasure.dirac b (g b - g₀ b) from withDensityᵥ_dirac_const b _]
    exact (dirac_integrable f).restrict
  rw [hg.vectorMeasureIcc_eq_add_of_witness hab hg₀ heq, VectorMeasure.restrict_add,
    VectorMeasure.integral_add_vectorMeasure hac_int hjump_int,
    stieltjes_integral_Ioc_ac_eq hab hg₀ heq (Ico_subset_Icc_self hc) hf_meas hf_bdd,
    IsPiecewiseC1HalfOpen.leftLim_eq_of_witness hab hg₀ heq]
  congr 1
  simp only [μ_jump, withDensityᵥ_dirac_const, VectorMeasure.setIntegral_dirac measurableSet_Ioc]
  split_ifs with hmem
  · rfl
  · exact (hmem ⟨hc.2, le_rfl⟩).elim

omit [CompleteSpace G] in
/-- At `c = b`, the open-left integral over `Ioc b b = ∅` vanishes. -/
theorem stieltjes_integral_Ioc_right (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) :
    ∫ᵛ t in Ioc b b, f t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] = 0 := by
  simp

/-- Full `[a, b]`-endpoint version of `StieltjesIGL` on `(c, b]` for `c ∈ [a, b]`, splitting `c < b`
and `c = b`. -/
theorem stieltjes_integral_Ioc_eq_ite (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) {c : ℝ} (hc : c ∈ Icc a b) :
    ∫ᵛ t in Ioc c b, f t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ t in c..b, B (f t) (pwDeriv g b t)) +
        if c < b then B (f b) (g b - Function.leftLim g b) else 0 := by
  rcases hc.2.eq_or_lt with hcb_eq | hcb
  · rw [hcb_eq]; simp
  · rw [ite_eq_left hcb]; exact stieltjes_integral_Ioc_eq hf hg hab ⟨hc.1, hcb⟩

/-- Closed-interval `[c, b]` version of `StieltjesIGL` for every `c ∈ [a, b]`. -/
theorem stieltjes_integral_Icc_eq (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) {c : ℝ} (hc : c ∈ Icc a b) :
    ∫ᵛ t in Icc c b, f t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ t in c..b, B (f t) (pwDeriv g b t)) + B (f b) (g b - Function.leftLim g b) := by
  have hint := hf.integrable_vectorMeasureIcc hg hab
  rcases hc.2.eq_or_lt with hcb_eq | hcb
  · rw [hcb_eq, Icc_self, VectorMeasure.integral_singleton, intervalIntegral.integral_same,
      zero_add]
    have hb_eq : (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le {b} =
        g b - Function.leftLim g b := by
      have hb0 : (volume.restrict (Ioc a b)) {b} = 0 := by simp
      rw [hg.vectorMeasureIcc_eq_add_dirac hab, add_apply,
        withDensityᵥ_apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
          (hg.intervalIntegrable_pwDeriv hab)) (measurableSet_singleton b),
        Measure.restrict_singleton, hb0, zero_smul, integral_zero_measure, zero_add,
        VectorMeasure.dirac_apply_of_mem (measurableSet_singleton b) rfl]
    rw [hb_eq]
  · have hcc : Icc c b = {c} ∪ Ioc c b := by
      ext x; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]; grind
    rw [hcc, VectorMeasure.setIntegral_union (by simp) (measurableSet_singleton c)
      measurableSet_Ioc hint.integrableOn hint.integrableOn]
    have hzero : ∫ᵛ t in {c}, f t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
        0 := by
      refine VectorMeasure.setIntegral_of_variation_apply_eq_zero f ?_
      have h1 : ((volume.restrict (Ioc a b)).withDensityᵥ (pwDeriv g b)).variation {c} = 0 :=
        Measure.variation_withDensityᵥ_absolutelyContinuous _ _
          (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (by simp)) zero_le)
      exact le_antisymm
        ((variation_vectorMeasureIcc_add_dirac_zero hg hab (by simp [hcb.ne.symm])).trans_eq h1)
        zero_le
    rw [hzero, zero_add]
    exact stieltjes_integral_Ioc_eq hf hg hab ⟨hc.1, hcb⟩

/-- General bilinear `StieltjesIGL` formula on `(a, b]`. -/
theorem stieltjesIGL_bilin (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) :
    ∫ᵛ t in Ioc a b, f t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ t in a..b, B (f t) (pwDeriv g b t)) + B (f b) (g b - Function.leftLim g b) :=
  stieltjes_integral_Ioc_eq hf hg hab (left_mem_Ico.mpr hab)

/-- When the integrator is continuous on all of `[a, b]` (`TauCeti.IsPiecewiseC1On g a b`), the
jump term at `b` vanishes and `StieltjesIGL` reduces to the Bochner integral against `pwDeriv g b`.
-/
theorem stieltjes_integral_Ioc_eq_of_isPiecewiseC1On (hf : IsPiecewiseContinuousOn f a b)
    (hg : TauCeti.IsPiecewiseC1On g a b) (hab : a < b) {c : ℝ} (hc : c ∈ Icc a b) :
    ∫ᵛ t in Ioc c b, f t ∂[B;
      (IsPiecewiseC1HalfOpen.boundedVariationOn ⟨g, hg, eqOn_refl _ _⟩ hab.le).vectorMeasureIcc
        hab.le] =
      ∫ t in c..b, B (f t) (pwDeriv g b t) := by
  have hg' : IsPiecewiseC1HalfOpen g a b := ⟨g, hg, eqOn_refl _ _⟩
  rw [stieltjes_integral_Ioc_eq_ite hf hg' hab hc,
    IsPiecewiseC1HalfOpen.leftLim_eq_of_witness hab hg (eqOn_refl _ _), sub_self, map_zero,
    ite_self, add_zero]

/-- **Scalar `StieltjesIGL`** on `(a, b]`: for `f ∈ PC([a, b], ℝ)` and `g ∈ PC₁([a, b), ℝ)`
with `a < b`, evaluates the Riemann–Stieltjes integral via `pwDeriv g b` and the right-endpoint
jump at `b`. -/
theorem stieltjesIGL {f g : ℝ → ℝ} (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) :
    ∫ᵛ t in Ioc a b, f t ∂[ContinuousLinearMap.mul ℝ ℝ;
      (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ t in a..b, f t * pwDeriv g b t) + f b * (g b - Function.leftLim g b) :=
  stieltjesIGL_bilin hf hg hab

/-- Scalar `StieltjesIGL` on `(c, b]` for `c ∈ [a, b)`. -/
theorem stieltjesIGL_Ioc {f g : ℝ → ℝ} (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) {c : ℝ} (hc : c ∈ Ico a b) :
    ∫ᵛ t in Ioc c b, f t ∂[ContinuousLinearMap.mul ℝ ℝ;
      (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ t in c..b, f t * pwDeriv g b t) + f b * (g b - Function.leftLim g b) :=
  stieltjes_integral_Ioc_eq hf hg hab hc

/-- Scalar `StieltjesIGL` on `(c, b]` for `c ∈ [a, b]`, splitting `c < b` vs `c = b`. -/
theorem stieltjesIGL_Ioc_ite {f g : ℝ → ℝ} (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) {c : ℝ} (hc : c ∈ Icc a b) :
    ∫ᵛ t in Ioc c b, f t ∂[ContinuousLinearMap.mul ℝ ℝ;
      (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ t in c..b, f t * pwDeriv g b t) +
        if c < b then f b * (g b - Function.leftLim g b) else 0 :=
  stieltjes_integral_Ioc_eq_ite hf hg hab hc

/-- **Inner-product Stieltjes integration formula** on `(c, b]` (`c ∈ [a, b)`). -/
theorem stieltjes_inner_Ioc_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f g : ℝ → H} (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) {c : ℝ} (hc : c ∈ Ico a b) :
    ∫ᵛ t in Ioc c b, f t ∂[innerSL ℝ;
      (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ t in c..b, inner ℝ (f t) (pwDeriv g b t)) + inner ℝ (f b) (g b - Function.leftLim g b) :=
  stieltjes_integral_Ioc_eq hf hg hab hc

/-- Inner-product Stieltjes integration formula on `(c, b]` for `c ∈ [a, b]`. -/
theorem stieltjes_inner_Ioc_eq_ite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f g : ℝ → H} (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) {c : ℝ} (hc : c ∈ Icc a b) :
    ∫ᵛ t in Ioc c b, f t ∂[innerSL ℝ;
      (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ t in c..b, inner ℝ (f t) (pwDeriv g b t)) +
        if c < b then inner ℝ (f b) (g b - Function.leftLim g b) else 0 :=
  stieltjes_integral_Ioc_eq_ite hf hg hab hc

/-- Inner-product Stieltjes integration formula on `(a, b]`. -/
theorem stieltjes_inner_Ioc_a_b {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f g : ℝ → H} (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) :
    ∫ᵛ t in Ioc a b, f t ∂[innerSL ℝ;
      (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ t in a..b, inner ℝ (f t) (pwDeriv g b t)) + inner ℝ (f b) (g b - Function.leftLim g b) :=
  stieltjes_inner_Ioc_eq hf hg hab (left_mem_Ico.mpr hab)

/-- **Linear-operator Stieltjes integration formula** for an operator-valued integrand
`L : ℝ → (F →L[ℝ] G)` paired against `p ∈ PC₁([a, b), F)` via
`ContinuousLinearMap.id ℝ (F →L[ℝ] G)` (equivalently `(ContinuousLinearMap.apply ℝ G).flip`). -/
theorem stieltjes_clm_Ioc_eq {L : ℝ → F →L[ℝ] G} {p : ℝ → F}
    (hL : IsPiecewiseContinuousOn L a b) (hp : IsPiecewiseC1HalfOpen p a b) (hab : a < b)
    {c : ℝ} (hc : c ∈ Ico a b) :
    ∫ᵛ τ in Ioc c b, L τ ∂[ContinuousLinearMap.id ℝ (F →L[ℝ] G);
      (hp.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ τ in c..b, L τ (pwDeriv p b τ)) + L b (p b - Function.leftLim p b) :=
  stieltjes_integral_Ioc_eq hL hp hab hc

/-- Linear-operator Stieltjes integration formula on `(c, b]` for `c ∈ [a, b]`. -/
theorem stieltjes_clm_Ioc_eq_ite {L : ℝ → F →L[ℝ] G} {p : ℝ → F}
    (hL : IsPiecewiseContinuousOn L a b) (hp : IsPiecewiseC1HalfOpen p a b) (hab : a < b)
    {c : ℝ} (hc : c ∈ Icc a b) :
    ∫ᵛ τ in Ioc c b, L τ ∂[ContinuousLinearMap.id ℝ (F →L[ℝ] G);
      (hp.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ τ in c..b, L τ (pwDeriv p b τ)) +
        if c < b then L b (p b - Function.leftLim p b) else 0 :=
  stieltjes_integral_Ioc_eq_ite hL hp hab hc

/-- Evaluation-pairing Stieltjes integration formula for a vector integrand `v : ℝ → E` paired
against an operator-valued integrator `L ∈ PC₁([a, b), E →L[ℝ] G)`. -/
theorem stieltjes_apply_Ioc_eq {v : ℝ → E} {L : ℝ → E →L[ℝ] G}
    (hv : IsPiecewiseContinuousOn v a b) (hL : IsPiecewiseC1HalfOpen L a b) (hab : a < b)
    {c : ℝ} (hc : c ∈ Ico a b) :
    ∫ᵛ τ in Ioc c b, v τ ∂[ContinuousLinearMap.apply ℝ G;
      (hL.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ τ in c..b, pwDeriv L b τ (v τ)) + (L b - Function.leftLim L b) (v b) :=
  stieltjes_integral_Ioc_eq hv hL hab hc

/-- Scalar-integrand / vector-integrator `StieltjesIGL` (`∂•`). -/
theorem stieltjes_lsmul_Ioc_eq {φ : ℝ → ℝ} (hφ : IsPiecewiseContinuousOn φ a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) {c : ℝ} (hc : c ∈ Ico a b) :
    ∫ᵛ t in Ioc c b, φ t ∂•((hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le) =
      (∫ t in c..b, φ t • pwDeriv g b t) + φ b • (g b - Function.leftLim g b) :=
  stieltjes_integral_Ioc_eq hφ hg hab hc

/-- Vector-integrand / scalar-integrator `StieltjesIGL` (`∂<•`). -/
theorem stieltjes_lsmul_flip_Ioc_eq {f : ℝ → G} {g : ℝ → ℝ} (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) {c : ℝ} (hc : c ∈ Ico a b) :
    ∫ᵛ t in Ioc c b, f t ∂[(ContinuousLinearMap.lsmul ℝ ℝ).flip;
      (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ t in c..b, pwDeriv g b t • f t) + (g b - Function.leftLim g b) • f b :=
  stieltjes_integral_Ioc_eq hf hg hab hc

/-- **Constant-integrand Stieltjes increment formula** on `(c, b]` for every `c ∈ [a, b]`. -/
theorem stieltjes_integral_Ioc_const (hg : IsPiecewiseC1HalfOpen g a b) (hab : a ≤ b)
    {c : ℝ} (hc : c ∈ Icc a b) (v₀ : E) :
    ∫ᵛ _ in Ioc c b, v₀ ∂[B; (hg.boundedVariationOn hab).vectorMeasureIcc hab] =
      B v₀ (g b - g c) := by
  rw [VectorMeasure.setIntegral_const, BoundedVariationOn.vectorMeasureIcc_Ioc _ hab
    (hg.continuousWithinAt_Icc hab c hc) (hg.continuousWithinAt_Icc hab b (right_mem_Icc.mpr hab))
    hc (right_mem_Icc.mpr hab) hc.2]

/-- Constant-integrand Stieltjes increment formula on `(c, d]` for `c ≤ d` in `[a, b]`. -/
theorem stieltjes_integral_Ioc_const_of_le (hg : IsPiecewiseC1HalfOpen g a b) (hab : a ≤ b)
    {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) (v₀ : E) :
    ∫ᵛ _ in Ioc c d, v₀ ∂[B; (hg.boundedVariationOn hab).vectorMeasureIcc hab] =
      B v₀ (g d - g c) := by
  rw [VectorMeasure.setIntegral_const, BoundedVariationOn.vectorMeasureIcc_Ioc _ hab
    (hg.continuousWithinAt_Icc hab c hc) (hg.continuousWithinAt_Icc hab d hd) hc hd hcd]

/-- Constant-integrand scalar Stieltjes increment formula on `(c, b]`. -/
theorem stieltjes_mul_Ioc_const {g : ℝ → ℝ} (hg : IsPiecewiseC1HalfOpen g a b) (hab : a ≤ b)
    {c : ℝ} (hc : c ∈ Icc a b) (v₀ : ℝ) :
    ∫ᵛ _ in Ioc c b, v₀ ∂[ContinuousLinearMap.mul ℝ ℝ;
      (hg.boundedVariationOn hab).vectorMeasureIcc hab] =
      v₀ * (g b - g c) :=
  stieltjes_integral_Ioc_const hg hab hc v₀

/-- Constant-integrand inner-product Stieltjes increment formula on `(c, b]`. -/
theorem stieltjes_inner_Ioc_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {g : ℝ → H} (hg : IsPiecewiseC1HalfOpen g a b) (hab : a ≤ b)
    {c : ℝ} (hc : c ∈ Icc a b) (v₀ : H) :
    ∫ᵛ _ in Ioc c b, v₀ ∂[innerSL ℝ; (hg.boundedVariationOn hab).vectorMeasureIcc hab] =
      inner ℝ v₀ (g b - g c) :=
  stieltjes_integral_Ioc_const hg hab hc v₀

omit [CompleteSpace G] in
/-- Congruence of the finite-horizon Stieltjes integral on `Ioc c d` under `EqOn`. -/
theorem stieltjes_integral_Ioc_congr (hg : IsPiecewiseC1HalfOpen g a b) (hab : a ≤ b)
    (heq : EqOn f₁ f₂ (Ioc c d)) :
    ∫ᵛ t in Ioc c d, f₁ t ∂[B; (hg.boundedVariationOn hab).vectorMeasureIcc hab] =
      ∫ᵛ t in Ioc c d, f₂ t ∂[B; (hg.boundedVariationOn hab).vectorMeasureIcc hab] :=
  VectorMeasure.setIntegral_congr_fun heq

omit [CompleteSpace G] in
/-- Additivity of the finite-horizon Stieltjes integral in the integrand on `Ioc c b`. -/
theorem stieltjes_integral_Ioc_add (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b)
    (h₁ : IsPiecewiseContinuousOn f₁ a b) (h₂ : IsPiecewiseContinuousOn f₂ a b) :
    ∫ᵛ t in Ioc c b, f₁ t + f₂ t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ᵛ t in Ioc c b, f₁ t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le]) +
        ∫ᵛ t in Ioc c b, f₂ t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] :=
  VectorMeasure.integral_fun_add (h₁.integrableOn_vectorMeasureIcc hg hab _)
    (h₂.integrableOn_vectorMeasureIcc hg hab _)

omit [CompleteSpace G] in
/-- Linearity (subtraction) of the finite-horizon Stieltjes integral in the integrand. -/
theorem stieltjes_integral_Ioc_sub (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b)
    (h₁ : IsPiecewiseContinuousOn f₁ a b) (h₂ : IsPiecewiseContinuousOn f₂ a b) :
    ∫ᵛ t in Ioc c b, f₁ t - f₂ t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
      (∫ᵛ t in Ioc c b, f₁ t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le]) -
        ∫ᵛ t in Ioc c b, f₂ t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] :=
  VectorMeasure.integral_fun_sub (h₁.integrableOn_vectorMeasureIcc hg hab _)
    (h₂.integrableOn_vectorMeasureIcc hg hab _)

omit [CompleteSpace G] in
/-- Negation linearity of the finite-horizon Stieltjes integral in the integrand. -/
theorem stieltjes_integral_Ioc_neg (hg : IsPiecewiseC1HalfOpen g a b) (hab : a ≤ b) :
    ∫ᵛ t in Ioc c d, -f t ∂[B; (hg.boundedVariationOn hab).vectorMeasureIcc hab] =
      -∫ᵛ t in Ioc c d, f t ∂[B; (hg.boundedVariationOn hab).vectorMeasureIcc hab] :=
  VectorMeasure.integral_fun_neg _ _ f

omit [CompleteSpace G] in
/-- Scalar-multiplication linearity of the finite-horizon Stieltjes integral in the integrand. -/
theorem stieltjes_integral_Ioc_smul (hg : IsPiecewiseC1HalfOpen g a b) (hab : a ≤ b) (r : ℝ) :
    ∫ᵛ t in Ioc c d, r • f t ∂[B; (hg.boundedVariationOn hab).vectorMeasureIcc hab] =
      r • ∫ᵛ t in Ioc c d, f t ∂[B; (hg.boundedVariationOn hab).vectorMeasureIcc hab] :=
  VectorMeasure.integral_fun_smul _ _ r f

omit [CompleteSpace G] in
/-- Interval additivity of the finite-horizon Stieltjes integral across `c ≤ d ≤ b`. -/
theorem stieltjes_integral_Ioc_add_adjacent (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) (hcd : c ≤ d) (hdb : d ≤ b) :
    (∫ᵛ t in Ioc c d, f t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le]) +
        (∫ᵛ t in Ioc d b, f t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le]) =
      ∫ᵛ t in Ioc c b, f t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] := by
  have hint := hf.integrable_vectorMeasureIcc hg hab
  rw [← VectorMeasure.setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    measurableSet_Ioc hint.integrableOn hint.integrableOn, Ioc_union_Ioc_eq_Ioc hcd hdb]

omit [CompleteSpace G] in
/-- Norm bound for the finite-horizon Stieltjes integral on `Ioc c b` (`c ∈ [a, b]`) in terms of
`pwDeriv g b` and the terminal jump at `b`. -/
theorem norm_stieltjes_integral_Ioc_le (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b)
    {c : ℝ} (hc : c ∈ Icc a b) {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ t ∈ Ioc c b, ‖f t‖ ≤ C) :
    ‖∫ᵛ t in Ioc c b, f t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le]‖ ≤
      C * ‖B‖ * ((∫ t in c..b, ‖pwDeriv g b t‖) +
        if c < b then ‖g b - Function.leftLim g b‖ else 0) := by
  have hle := VectorMeasure.norm_setIntegral_le_of_norm_le_const (B := B)
    (μ := (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le) (s := Ioc c b) hf_bdd
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (norm_nonneg B)))
  have hpw_int : Integrable (pwDeriv g b) (volume.restrict (Ioc a b)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp (hg.intervalIntegrable_pwDeriv hab)
  have hvar : ((hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le).variation (Ioc c b) ≤
      ENNReal.ofReal ((∫ t in c..b, ‖pwDeriv g b t‖) +
        if c < b then ‖g b - Function.leftLim g b‖ else 0) := by
    rw [hg.vectorMeasureIcc_eq_add_dirac hab]
    refine (VectorMeasure.variation_add_le (Ioc c b) : _).trans ?_
    rw [add_apply, Measure.variation_withDensityᵥ hpw_int,
      MeasureTheory.withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc_left hc.1),
      VectorMeasure.variation_dirac, smul_apply, smul_eq_mul]
    have hpw_sub : Integrable (pwDeriv g b) (volume.restrict (Ioc c b)) :=
      hpw_int.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left hc.1) le_rfl)
    have h1 : ∫⁻ t in Ioc c b, ‖pwDeriv g b t‖ₑ =
        ENNReal.ofReal (∫ t in c..b, ‖pwDeriv g b t‖) := by
      rw [intervalIntegral.integral_of_le hc.2, ← ofReal_integral_norm_eq_lintegral_eNorm hpw_sub]
    have h2 : ‖g b - Function.leftLim g b‖ₑ * Measure.dirac b (Ioc c b) =
        ENNReal.ofReal (if c < b then ‖g b - Function.leftLim g b‖ else 0) := by
      by_cases hcb : c < b
      · simp [hcb, ofReal_norm]
      · simp [hcb]
    rw [h1, h2, ← ENNReal.ofReal_add (intervalIntegral.integral_nonneg hc.2 fun _ _ ↦ norm_nonneg _)
      (by split_ifs <;> positivity)]
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg
    (intervalIntegral.integral_nonneg hc.2 fun _ _ ↦ norm_nonneg _)
    (by split_ifs <;> positivity)) hvar

/-- Monotonicity of the scalar Stieltjes integral on `Ioc c b` when the integrator `g : ℝ → ℝ` is
monotone on `[a, b]`. -/
theorem stieltjes_integral_Ioc_mono {f₁ f₂ g : ℝ → ℝ}
    (h₁ : IsPiecewiseContinuousOn f₁ a b) (h₂ : IsPiecewiseContinuousOn f₂ a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hg_mono : MonotoneOn g (Icc a b))
    (hab : a < b) {c : ℝ} (hc : c ∈ Icc a b) (hle : ∀ t ∈ Ioc c b, f₁ t ≤ f₂ t) :
    ∫ᵛ t in Ioc c b, f₁ t ∂[ContinuousLinearMap.mul ℝ ℝ;
      (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] ≤
      ∫ᵛ t in Ioc c b, f₂ t ∂[ContinuousLinearMap.mul ℝ ℝ;
        (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] := by
  rw [stieltjesIGL_Ioc_ite h₁ hg hab hc, stieltjesIGL_Ioc_ite h₂ hg hab hc]
  have hint₁ := (h₁.intervalIntegrable_bilin_pwDeriv (ContinuousLinearMap.mul ℝ ℝ) hg hab hc
    (right_mem_Icc.mpr hab.le))
  have hint₂ := (h₂.intervalIntegrable_bilin_pwDeriv (ContinuousLinearMap.mul ℝ ℝ) hg hab hc
    (right_mem_Icc.mpr hab.le))
  have hpw_nn : ∀ t ∈ Ioo a b, 0 ≤ pwDeriv g b t := by
    intro t ht
    rw [pwDeriv_of_lt ht.2, ← derivWithin_inter (Iio_mem_nhds ht.2)]
    have hsub : Ici t ∩ Iio b ⊆ Icc a b := fun u hu ↦ ⟨ht.1.le.trans hu.1, hu.2.le⟩
    exact (hg_mono.mono hsub).derivWithin_nonneg
  have hjump_nn : 0 ≤ g b - Function.leftLim g b := by
    rw [sub_nonneg]
    refine le_of_tendsto (hg.tendsto_nhdsLT_leftLim hab) ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with u hua hub
    exact hg_mono ⟨hua.le, hub.le⟩ (right_mem_Icc.mpr hab.le) hub.le
  refine add_le_add ?_ ?_
  · rw [intervalIntegral.integral_of_le hc.2, intervalIntegral.integral_of_le hc.2,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc.2 |>.mp hint₁).mono_set
        Ioo_subset_Ioc_self)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc.2 |>.mp hint₂).mono_set
        Ioo_subset_Ioc_self)
      measurableSet_Ioo fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_right (hle t (Ioo_subset_Ioc_self ht))
      (hpw_nn t ⟨hc.1.trans_lt ht.1, ht.2⟩)
  · split_ifs with hcb
    · exact mul_le_mul_of_nonneg_right (hle b ⟨hcb, le_rfl⟩) hjump_nn
    · exact le_rfl

omit [CompleteSpace G] in
private lemma continuousOn_intervalIntegral_right {φ : ℝ → G} (hab : a ≤ b)
    (hint : IntervalIntegrable φ volume a b) :
    ContinuousOn (fun c ↦ ∫ t in c..b, φ t) (Icc a b) := by
  have heq : ∀ c ∈ Icc a b, ∫ t in c..b, φ t = (∫ t in a..b, φ t) - ∫ t in a..c, φ t := by
    intro c hc
    have h1 := hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl hc)))
    have h2 := hint.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (.inl hc)) right_mem_uIcc)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
  exact (continuousOn_const.sub
    (uIcc_of_le hab ▸ intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc)).congr
    heq

/-- Continuity in the lower endpoint `c ∈ [a, b)` of `c ↦ ∫ᵛ t in Ioc c b, f t ∂[B; μ_g]`. -/
theorem stieltjes_integral_Ioc_continuousOn_Ico (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) :
    ContinuousOn (fun c ↦ ∫ᵛ t in Ioc c b, f t ∂[B;
      (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le]) (Ico a b) := by
  have hcont_int := continuousOn_intervalIntegral_right hab.le
    (hf.intervalIntegrable_bilin_pwDeriv B hg hab
      (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le))
  refine ((hcont_int.mono Ico_subset_Icc_self).add
    (continuousOn_const (c := B (f b) (g b - Function.leftLim g b)))).congr fun c hc ↦ ?_
  exact stieltjes_integral_Ioc_eq hf hg hab hc

/-- Interval-integrability of `c ↦ ∫ᵛ t in Ioc c b, f t ∂[B; μ_g]` on `a..b`. -/
theorem stieltjes_integral_Ioc_intervalIntegrable (hf : IsPiecewiseContinuousOn f a b)
    (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b) :
    IntervalIntegrable (fun c ↦ ∫ᵛ t in Ioc c b, f t ∂[B;
      (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le]) volume a b := by
  have hcont_rhs : ContinuousOn
      (fun c ↦ (∫ t in c..b, B (f t) (pwDeriv g b t)) + B (f b) (g b - Function.leftLim g b))
      (Icc a b) :=
    (continuousOn_intervalIntegral_right hab.le (hf.intervalIntegrable_bilin_pwDeriv B hg hab
      (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le))).add continuousOn_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
  refine (hcont_rhs.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun_ae ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with c hc
  exact (stieltjes_integral_Ioc_eq hf hg hab (Ioo_subset_Ico_self hc)).symm

end StieltjesIGLSection

/-! ### Riemann–Stieltjes tagged-sum convergence -/

section RiemannSumsSection

variable {E F G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {f : ℝ → E} {g : ℝ → F} {a b : ℝ}

/-- Convergence of tagged Riemann–Stieltjes sums for a continuous integrand `f` on `[a, b]` and
an integrator `g ∈ PC₁([a, b), F)` (`a < b`). -/
theorem IsPiecewiseC1HalfOpen.tendsto_sum_tagged_sub_of_continuousOn
    (hf : ContinuousOn f (Icc a b)) (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b)
    (B : E →L[ℝ] F →L[ℝ] G) {l : Filter ι} {n : ι → ℕ} {τ ξ : ι → ℕ → ℝ}
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)))
    {δ : ι → ℝ} (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      B (f (ξ k i)) (g (τ k (i + 1)) - g (τ k i))) l
        (𝓝 ((∫ t in a..b, B (f t) (pwDeriv g b t)) + B (f b) (g b - Function.leftLim g b))) := by
  let g_ext : ℝ → F := Set.IccExtend hab.le (g ∘ Subtype.val)
  have hg_ext : BoundedVariationOn g_ext univ := (hg.boundedVariationOn hab.le).IccExtend hab.le
  have hgr : ∀ x ∈ Icc a b, ContinuousWithinAt g_ext (Ici x) x := fun x _ ↦
    TauCeti.continuousWithinAt_IccExtend_Ici hab.le
      (fun hx ↦ hg.continuousWithinAt_Icc hab.le x (Ico_subset_Icc_self hx))
  have htend := BoundedVariationOn.tendsto_sum_tagged_sub hg_ext hf hgr B hτ h₀ hn hξ hmesh hδ
  have hcell (k : ι) (i : ℕ) (hi : i ≤ n k) : τ k i ∈ Icc a b := by
    simpa only [h₀ k, hn k] using (hτ k).mapsTo_Icc ⟨Nat.zero_le i, hi⟩
  have heq_lhs (k : ι) :
      (∑ i ∈ Finset.range (n k), B (f (ξ k i)) (g_ext (τ k (i + 1)) - g_ext (τ k i))) =
        ∑ i ∈ Finset.range (n k), B (f (ξ k i)) (g (τ k (i + 1)) - g (τ k i)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp only [g_ext]
    rw [IccExtend_of_mem hab.le (g ∘ Subtype.val) (hcell k (i + 1) (Finset.mem_range.mp hi)),
      IccExtend_of_mem hab.le (g ∘ Subtype.val) (hcell k i (Finset.mem_range.mp hi).le)]
    rfl
  have heq_rhs : ∫ᵛ x in Ioc a b, f x ∂[B; hg_ext.vectorMeasure] =
      (∫ t in a..b, B (f t) (pwDeriv g b t)) + B (f b) (g b - Function.leftLim g b) := by
    have hμ : (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le =
        hg_ext.vectorMeasure.restrict (Ioc a b) :=
      (hg.boundedVariationOn hab.le).vectorMeasureIcc_def hab.le
    rw [← stieltjesIGL_bilin (isPiecewiseContinuousOn_of_continuousOn hf) hg hab, hμ,
      hg_ext.vectorMeasure.restrict_restrict measurableSet_Ioc measurableSet_Ioc, inter_self]
  simpa only [heq_lhs, heq_rhs] using htend

/-- **Convergence of tagged Riemann–Stieltjes sums** for any piecewise-continuous integrand
`f ∈ PC([a, b], E)` and half-open piecewise-`C¹` integrator `g ∈ PC₁([a, b), F)` (`a < b`). -/
theorem IsPiecewiseC1HalfOpen.tendsto_sum_tagged_sub_of_isPiecewiseContinuousOn
    (hf : IsPiecewiseContinuousOn f a b) (hg : IsPiecewiseC1HalfOpen g a b) (hab : a < b)
    (B : E →L[ℝ] F →L[ℝ] G) {l : Filter ι} {n : ι → ℕ} {τ ξ : ι → ℕ → ℝ}
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)))
    {δ : ι → ℝ} (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      B (f (ξ k i)) (g (τ k (i + 1)) - g (τ k i))) l
        (𝓝 ((∫ t in a..b, B (f t) (pwDeriv g b t)) + B (f b) (g b - Function.leftLim g b))) := by
  classical
  have hfi := hf.integrable_vectorMeasureIcc hg hab
  obtain ⟨M₀, hM₀⟩ := hf.bddAbove_norm
  let μ := (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le
  have heq_rhs : ∫ᵛ x in Ioc a b, f x ∂[B; μ] =
      (∫ t in a..b, B (f t) (pwDeriv g b t)) + B (f b) (g b - Function.leftLim g b) :=
    stieltjesIGL_bilin hf hg hab
  obtain ⟨S, hS, hf_cont, _⟩ := id hf
  by_cases hS_empty : S = ∅
  · subst hS_empty
    exact hg.tendsto_sum_tagged_sub_of_continuousOn (fun t ht ↦ hf_cont t ⟨ht, by simp⟩)
      hab B hτ h₀ hn hξ hmesh hδ
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
  rw [← heq_rhs, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := max M₀ 0
  have hM_bdd : ∀ t ∈ Icc a b, ‖f t‖ ≤ M := fun t ht ↦ (hM₀ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  obtain ⟨L, hL_nonneg, hL⟩ := hg.pwDeriv_bddAbove_norm hab
  let r₀ : ℝ := (S.image fun s ↦ min (s - a) (b - s)).min' (hS_ne.image _)
  have hr₀ : 0 < r₀ := by
    rw [Finset.lt_min'_iff]
    rintro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    exact lt_min (sub_pos.mpr (hS hs).1) (sub_pos.mpr (hS hs).2)
  let denom : ℝ := (2 * M + 1) * (‖B‖ + 1) * (L + 1) * (4 * (S.card : ℝ) + 1)
  have hdenom_pos : 0 < denom := by positivity
  let r₁ : ℝ := min (r₀ / 3) ((ε / 4) / denom)
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hs_bds : ∀ s ∈ S, a < s - 2 * r₁ ∧ s + 2 * r₁ < b := fun s hs ↦ by
    have hle : r₀ ≤ min (s - a) (b - s) := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hs)
    have hr₁_r₀ : 2 * r₁ < r₀ := by linarith [min_le_left (r₀ / 3) ((ε / 4) / denom)]
    exact ⟨by linarith [hr₁_r₀.trans_le (hle.trans (min_le_left _ _))],
      by linarith [hr₁_r₀.trans_le (hle.trans (min_le_right _ _))]⟩
  let K : Set ℝ := Icc a b \ ⋃ s ∈ S, Ioo (s - r₁) (s + r₁)
  have hK_cont : ContinuousOn f K := fun x hx ↦
    (hf_cont x ⟨hx.1, fun hxS ↦
      hx.2 (Set.mem_iUnion₂.mpr ⟨x, hxS, by linarith, by linarith⟩)⟩).mono Set.sdiff_subset
  let C_var : ℝ := ‖B‖ * μ.variation.real (Ioc a b) + 1
  have hC_var_pos : 0 < C_var := by positivity
  obtain ⟨d, hd_pos, hosc_K⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.diff (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)).uniformContinuousOn_of_continuous
      hK_cont) ((ε / 2) / C_var) (by positivity)
  filter_upwards [hδ.eventually (gt_mem_nhds (lt_min hr₁_pos hd_pos))] with k hk
  have hk_r₁ : δ k < r₁ := hk.trans_le (min_le_left _ _)
  have hk_d : δ k < d := hk.trans_le (min_le_right _ _)
  have hcell (i : ℕ) (hi : i ≤ n k) : τ k i ∈ Icc a b := by
    simpa only [h₀ k, hn k] using (hτ k).mapsTo_Icc ⟨Nat.zero_le i, hi⟩
  have heq_sum :
      (∑ i ∈ Finset.range (n k), B (f (ξ k i)) (g (τ k (i + 1)) - g (τ k i))) =
        ∑ i ∈ Finset.range (n k), B (f (ξ k i)) (μ (Ioc (τ k i) (τ k (i + 1)))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [BoundedVariationOn.vectorMeasureIcc_Ioc _ hab.le
      (hg.continuousWithinAt_Icc hab.le _ (hcell i hi'.le))
      (hg.continuousWithinAt_Icc hab.le _ (hcell (i + 1) hi'))
      (hcell i hi'.le) (hcell (i + 1) hi') ((hτ k) (Nat.le_succ i))]
  have hcover : (⋃ i ∈ Finset.range (n k), Ioc (τ k i) (τ k (i + 1))) = Ioc a b := by
    rw [← h₀ k, ← hn k]; simpa [Finset.mem_range] using (hτ k).biUnion_Ico_Ioc_map_succ 0 (n k)
  have hdisj : Set.Pairwise ↑(Finset.range (n k)) (Disjoint on fun i ↦ Ioc (τ k i) (τ k (i + 1))) :=
    (hτ k).pairwise_disjoint_on_Ioc_succ.set_pairwise _
  have hfi_cell (i : ℕ) (hi : i ∈ Finset.range (n k)) :
      μ.IntegrableOn f (Ioc (τ k i) (τ k (i + 1))) := hfi.integrableOn
  rw [dist_eq_norm, heq_sum, ← hcover,
    VectorMeasure.setIntegral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc) hdisj hfi_cell,
    ← Finset.sum_sub_distrib]
  let P (i : ℕ) : Prop := ∃ s ∈ S, ¬ Disjoint (Icc (τ k i) (τ k (i + 1))) (Icc (s - r₁) (s + r₁))
  let bad := (Finset.range (n k)).filter P
  let good := (Finset.range (n k)).filter (fun i ↦ ¬ P i)
  have herr_norm :
      ‖∑ i ∈ Finset.range (n k), (B (f (ξ k i)) (μ (Ioc (τ k i) (τ k (i + 1)))) -
          ∫ᵛ x in Ioc (τ k i) (τ k (i + 1)), f x ∂[B; μ])‖ ≤
        (∑ i ∈ good, ‖B (f (ξ k i)) (μ (Ioc (τ k i) (τ k (i + 1)))) -
          ∫ᵛ x in Ioc (τ k i) (τ k (i + 1)), f x ∂[B; μ]‖) +
        ∑ i ∈ bad, ‖B (f (ξ k i)) (μ (Ioc (τ k i) (τ k (i + 1)))) -
          ∫ᵛ x in Ioc (τ k i) (τ k (i + 1)), f x ∂[B; μ]‖ :=
    (norm_sum_le _ _).trans_eq (by rw [add_comm, Finset.sum_filter_add_sum_filter_not])
  have hgood_bound :
      ∑ i ∈ good, ‖B (f (ξ k i)) (μ (Ioc (τ k i) (τ k (i + 1)))) -
          ∫ᵛ x in Ioc (τ k i) (τ k (i + 1)), f x ∂[B; μ]‖ < ε / 2 := by
    have hcell_bound : ∀ i ∈ good,
        ‖B (f (ξ k i)) (μ (Ioc (τ k i) (τ k (i + 1)))) -
          ∫ᵛ x in Ioc (τ k i) (τ k (i + 1)), f x ∂[B; μ]‖ ≤
          ((ε / 2) / C_var) * ‖B‖ * μ.variation.real (Ioc (τ k i) (τ k (i + 1))) := by
      intro i hi
      obtain ⟨hi_range, hi_good⟩ := Finset.mem_filter.mp hi
      have hi_lt := Finset.mem_range.mp hi_range
      have hsub_K : Icc (τ k i) (τ k (i + 1)) ⊆ K := fun x hx ↦
        ⟨⟨(hcell i hi_lt.le).1.trans hx.1, hx.2.trans (hcell (i + 1) hi_lt).2⟩, fun hxU ↦ by
          obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hxU
          exact hi_good ⟨s, hs, Set.not_disjoint_iff.mpr ⟨x, hx, Ioo_subset_Icc_self hxs⟩⟩⟩
      rw [← VectorMeasure.setIntegral_const,
        ← VectorMeasure.integral_sub (integrable_const _) (hfi_cell i hi_range)]
      refine VectorMeasure.norm_setIntegral_le_of_norm_le_const fun x hx ↦ ?_
      dsimp only [Pi.sub_apply]
      rw [← dist_eq_norm]
      refine (hosc_K _ (hsub_K (hξ k i hi_lt)) _ (hsub_K (Ioc_subset_Icc_self hx)) ?_).le
      rw [Real.dist_eq, abs_lt]
      have hlen := (hmesh k i hi_lt).trans_lt hk_d
      constructor <;> linarith [(hξ k i hi_lt).1, (hξ k i hi_lt).2, hx.1, hx.2]
    calc ∑ i ∈ good, _ ≤ ∑ i ∈ good, ((ε / 2) / C_var) * ‖B‖ *
            μ.variation.real (Ioc (τ k i) (τ k (i + 1))) := Finset.sum_le_sum hcell_bound
      _ = ((ε / 2) / C_var) * ‖B‖ * ∑ i ∈ good, μ.variation.real (Ioc (τ k i) (τ k (i + 1))) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ((ε / 2) / C_var) * ‖B‖ *
            ∑ i ∈ Finset.range (n k), μ.variation.real (Ioc (τ k i) (τ k (i + 1))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun i ↦ ¬ P i) (Finset.range (n k)))
            fun _ _ _ ↦ measureReal_nonneg) (by positivity)
      _ = ((ε / 2) / C_var) * (‖B‖ * μ.variation.real (Ioc a b)) := by
          rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)
            (fun _ _ ↦ measure_ne_top _ _), hcover, mul_assoc]
      _ < ε / 2 := by rw [div_mul_eq_mul_div, div_lt_iff₀ hC_var_pos]; dsimp [C_var]; nlinarith
  have hbad_bound :
      ∑ i ∈ bad, ‖B (f (ξ k i)) (μ (Ioc (τ k i) (τ k (i + 1)))) -
          ∫ᵛ x in Ioc (τ k i) (τ k (i + 1)), f x ∂[B; μ]‖ < ε / 2 := by
    have hcell_bound : ∀ i ∈ bad,
        ‖B (f (ξ k i)) (μ (Ioc (τ k i) (τ k (i + 1)))) -
          ∫ᵛ x in Ioc (τ k i) (τ k (i + 1)), f x ∂[B; μ]‖ ≤
          (2 * M) * ‖B‖ * μ.variation.real (Ioc (τ k i) (τ k (i + 1))) := by
      intro i hi
      have hi_range := (Finset.mem_filter.mp hi).1
      have hi_lt := Finset.mem_range.mp hi_range
      rw [← VectorMeasure.setIntegral_const,
        ← VectorMeasure.integral_sub (integrable_const _) (hfi_cell i hi_range)]
      refine VectorMeasure.norm_setIntegral_le_of_norm_le_const fun x hx ↦ ?_
      have hξ_ab : ξ k i ∈ Icc a b := ⟨(hcell i hi_lt.le).1.trans (hξ k i hi_lt).1,
        (hξ k i hi_lt).2.trans (hcell (i + 1) hi_lt).2⟩
      have hx_ab : x ∈ Icc a b :=
        ⟨(hcell i hi_lt.le).1.trans hx.1.le, hx.2.trans (hcell (i + 1) hi_lt).2⟩
      exact (norm_sub_le _ _).trans (by linarith [hM_bdd _ hξ_ab, hM_bdd _ hx_ab])
    let U_bad : Set ℝ := ⋃ i ∈ bad, Ioc (τ k i) (τ k (i + 1))
    have hbad_sub : U_bad ⊆ ⋃ s ∈ S, Ioo (s - 2 * r₁) (s + 2 * r₁) := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨hi_range, s, hs, hnot⟩ := Finset.mem_filter.mp hi
      obtain ⟨y, hy1, hy2⟩ := Set.not_disjoint_iff.mp hnot
      have hlen := (hmesh k i (Finset.mem_range.mp hi_range)).trans_lt hk_r₁
      exact Set.mem_iUnion₂.mpr ⟨s, hs,
        by linarith [hxi.1, hxi.2, hy1.1, hy1.2, hy2.1],
        by linarith [hxi.1, hxi.2, hy1.1, hy1.2, hy2.2]⟩
    have hbad_Ioo : U_bad ⊆ Ioo a b := fun x hx ↦ by
      obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp (hbad_sub hx)
      exact ⟨(hs_bds s hs).1.trans hxs.1, hxs.2.trans (hs_bds s hs).2⟩
    have hU_var : μ.variation U_bad ≤ ENNReal.ofReal (L * (4 * (S.card : ℝ) * r₁)) := by
      have hU_meas : MeasurableSet U_bad :=
        Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc
      have hpw_int : Integrable (pwDeriv g b) (volume.restrict (Ioc a b)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
          (hg.intervalIntegrable_pwDeriv hab)
      have hac_le : ((volume.restrict (Ioc a b)).withDensityᵥ (pwDeriv g b)).variation U_bad ≤
          ENNReal.ofReal L * volume U_bad := by
        rw [Measure.variation_withDensityᵥ hpw_int, MeasureTheory.withDensity_apply _ hU_meas,
          Measure.restrict_restrict hU_meas,
          inter_eq_left.mpr (hbad_Ioo.trans Ioo_subset_Ioc_self)]
        calc ∫⁻ x in U_bad, ‖pwDeriv g b x‖ₑ ∂volume
            ≤ ∫⁻ _ in U_bad, ENNReal.ofReal L ∂volume := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem hU_meas] with x hx
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hL x (Ioo_subset_Ico_self (hbad_Ioo hx)))
          _ = ENNReal.ofReal L * volume U_bad := by
              rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      have hvol_le : volume U_bad ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal (4 * r₁) := by
        refine (measure_mono hbad_sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
        have hterm : ∀ s ∈ S, volume (Ioo (s - 2 * r₁) (s + 2 * r₁)) = ENNReal.ofReal (4 * r₁) :=
          fun s _ ↦ by rw [Real.volume_Ioo]; congr 1; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      calc μ.variation U_bad
          ≤ ((volume.restrict (Ioc a b)).withDensityᵥ (pwDeriv g b)).variation U_bad :=
            variation_vectorMeasureIcc_add_dirac_zero hg hab fun hb ↦ (hbad_Ioo hb).2.ne rfl
        _ ≤ ENNReal.ofReal L * volume U_bad := hac_le
        _ ≤ ENNReal.ofReal L * ((S.card : ℝ≥0∞) * ENNReal.ofReal (4 * r₁)) := by gcongr
        _ = ENNReal.ofReal (L * (4 * (S.card : ℝ) * r₁)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_mul hL_nonneg]
            congr 1; ring
    have hU_real : μ.variation.real U_bad ≤ L * (4 * (S.card : ℝ) * r₁) := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hU_var
    calc ∑ i ∈ bad, _ ≤ ∑ i ∈ bad, (2 * M) * ‖B‖ *
            μ.variation.real (Ioc (τ k i) (τ k (i + 1))) := Finset.sum_le_sum hcell_bound
      _ = (2 * M) * ‖B‖ * ∑ i ∈ bad, μ.variation.real (Ioc (τ k i) (τ k (i + 1))) := by
          simp_rw [Finset.mul_sum]
      _ = (2 * M) * ‖B‖ * μ.variation.real U_bad := by
          rw [measureReal_biUnion_finset (hdisj.mono (Finset.filter_subset P (Finset.range (n k))))
            (fun _ _ ↦ measurableSet_Ioc) (fun _ _ ↦ measure_ne_top _ _)]
      _ ≤ (2 * M) * ‖B‖ * (L * (4 * (S.card : ℝ) * r₁)) := by gcongr
      _ ≤ denom * r₁ := by
          have hM1 : 2 * M ≤ 2 * M + 1 := by linarith
          have hB1 : ‖B‖ ≤ ‖B‖ + 1 := by linarith
          have hL1 : L ≤ L + 1 := by linarith
          have hS1 : 4 * (S.card : ℝ) ≤ 4 * (S.card : ℝ) + 1 := by linarith
          have hmul : (2 * M) * ‖B‖ * L * (4 * (S.card : ℝ)) ≤ denom := by dsimp [denom]; gcongr
          calc (2 * M) * ‖B‖ * (L * (4 * (S.card : ℝ) * r₁))
              = ((2 * M) * ‖B‖ * L * (4 * (S.card : ℝ))) * r₁ := by ring
            _ ≤ denom * r₁ := by gcongr
      _ ≤ denom * ((ε / 4) / denom) := by gcongr; exact min_le_right _ _
      _ = ε / 4 := mul_div_cancel₀ _ hdenom_pos.ne'
      _ < ε / 2 := by linarith
  exact herr_norm.trans_lt (add_lt_add hgood_bound hbad_bound |>.trans_eq (add_halves ε))

/-- Scalar specialization (`ContinuousLinearMap.mul ℝ ℝ`) of Riemann–Stieltjes tagged-sum
convergence on `[a, b]` for `f ∈ PC([a, b], ℝ)` and `g ∈ PC₁([a, b), ℝ)`. -/
theorem IsPiecewiseC1HalfOpen.tendsto_sum_tagged_sub_mul_of_isPiecewiseContinuousOn
    {f g : ℝ → ℝ} (hf : IsPiecewiseContinuousOn f a b) (hg : IsPiecewiseC1HalfOpen g a b)
    (hab : a < b) {l : Filter ι} {n : ι → ℕ} {τ ξ : ι → ℕ → ℝ}
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)))
    {δ : ι → ℝ} (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      f (ξ k i) * (g (τ k (i + 1)) - g (τ k i))) l
        (𝓝 ((∫ t in a..b, f t * pwDeriv g b t) + f b * (g b - Function.leftLim g b))) :=
  hg.tendsto_sum_tagged_sub_of_isPiecewiseContinuousOn hf hab (ContinuousLinearMap.mul ℝ ℝ)
    hτ h₀ hn hξ hmesh hδ

end RiemannSumsSection

/-! ### Stieltjes Fubini / triangle swap identity -/

section CaratheodorySection

/-- Carathéodory joint measurability on `(Ioc a b) × (Ioc a b)`: if `ψ τ` is a.e. strongly
measurable for each `τ ∈ Ioc a b`, and `τ ↦ ψ τ t` is continuous on `[a, b]` for a.e.
`t ∈ Ioc a b`, then `Function.uncurry ψ` is a.e. strongly measurable on the product measure. -/
theorem aestronglyMeasurable_prod_of_caratheodory {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ → E}
    (hslice : ∀ τ ∈ Ioc a b, AEStronglyMeasurable (ψ τ) (volume.restrict (Ioc a b)))
    (hcont : ∀ᵐ t ∂(volume.restrict (Ioc a b)), ContinuousOn (fun τ ↦ ψ τ t) (Icc a b)) :
    AEStronglyMeasurable (Function.uncurry ψ)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
  let μ_vol : Measure ℝ := volume.restrict (Ioc a b)
  let tgrid (n k : ℕ) : ℝ := a + (k : ℝ) * ((b - a) / ((n : ℝ) + 1))
  let P (n : ℕ) (k : Fin (n + 1)) : Set ℝ := Ioc (tgrid n k.val) (tgrid n (k.val + 1))
  let c (n : ℕ) (k : Fin (n + 1)) : ℝ := tgrid n (k.val + 1)
  have ht_mono (n : ℕ) : Monotone (tgrid n) := fun i j hij ↦ by dsimp [tgrid]; gcongr
  have hc_mem (n : ℕ) (k : Fin (n + 1)) : c n k ∈ Ioc a b := by
    dsimp [c, tgrid]
    have hpos : 0 < (b - a) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hab) (by positivity)
    have h1 : a < a + ((k.val + 1 : ℕ) : ℝ) * ((b - a) / ((n : ℝ) + 1)) := by
      have : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by positivity
      linarith [mul_pos this hpos]
    have h2 : a + ((k.val + 1 : ℕ) : ℝ) * ((b - a) / ((n : ℝ) + 1)) ≤ b := by
      have hle : ((k.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (k.isLt : k.val + 1 ≤ n + 1)
      calc a + ((k.val + 1 : ℕ) : ℝ) * ((b - a) / ((n : ℝ) + 1))
          ≤ a + ((n : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) := by gcongr
        _ = b := by field_simp; ring
    exact ⟨h1, h2⟩
  let ψn (n : ℕ) (τ t : ℝ) : E :=
    ∑ k : Fin (n + 1), (P n k).indicator (fun _ ↦ ψ (c n k) t) τ
  have hψn_meas (n : ℕ) : AEStronglyMeasurable (Function.uncurry (ψn n)) (μ_vol.prod μ_vol) :=
    MeasureTheory.aestronglyMeasurable_uncurry_sum_indicator
      (fun _ ↦ measurableSet_Ioc) (fun k ↦ hslice (c n k) (hc_mem n k))
  have ht0 (n : ℕ) : tgrid n 0 = a := by simp [tgrid]
  have htn (n : ℕ) : tgrid n (n + 1) = b := by dsimp [tgrid]; push_cast; field_simp; ring
  have hlim : ∀ᵐ p ∂(μ_vol.prod μ_vol),
      Tendsto (fun n ↦ Function.uncurry (ψn n) p) atTop (𝓝 (Function.uncurry ψ p)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae hcont] with ⟨τ, t⟩ hp1 hp2
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (hp2 τ (Ioc_subset_Icc_self hp1)) ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ_pos (sub_pos.mpr hab))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hcover : (⋃ k : Fin (n + 1), P n k) = Ioc a b := by
      have hcov := (ht_mono n).biUnion_Ico_Ioc_map_succ 0 (n + 1)
      rw [ht0 n, htn n] at hcov
      rw [← hcov]
      ext x
      simp only [mem_iUnion, mem_Ico, zero_le, true_and, P]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.val, k.isLt, hk⟩, fun ⟨i, hi, hxi⟩ ↦ ⟨⟨i, hi⟩, hxi⟩⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcover ▸ hp1)
    have hdisj : Pairwise (Disjoint on P n) := fun i j hij ↦
      (ht_mono n).pairwise_disjoint_on_Ioc_succ (Fin.val_ne_of_ne hij)
    have hsum_eq : ψn n τ t = ψ (c n k) t := by
      dsimp only [ψn]
      rw [Finset.sum_eq_single k]
      · exact Set.indicator_of_mem hk _
      · intro j _ hjk; exact Set.indicator_of_notMem ((hdisj hjk).notMem_of_mem_right hk) _
      · simp
    rw [Function.uncurry_apply_pair, hsum_eq]
    refine hδ (Ioc_subset_Icc_self (hc_mem n k)) ?_
    rw [Real.dist_eq, abs_lt]
    have hdiff : c n k - tgrid n k.val = (b - a) / ((n : ℝ) + 1) := by
      dsimp [c, tgrid]; push_cast; ring
    have hstep : (b - a) / ((n : ℝ) + 1) < δ := by
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ n + 1))
      calc (b - a) / ((n : ℝ) + 1)
          = (b - a) * (1 / ((n : ℝ) + 1)) := by ring
        _ ≤ (b - a) * (1 / ((N : ℝ) + 1)) := by gcongr
        _ < (b - a) * (δ / (b - a)) := by gcongr
        _ = δ := mul_div_cancel₀ _ (sub_pos.mpr hab).ne'
    constructor <;> linarith [hk.1, hk.2]
  exact aestronglyMeasurable_of_tendsto_ae atTop hψn_meas hlim

end CaratheodorySection

section StieltjesFubiniSection

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {g : ℝ → F} {a b : ℝ}

/-- **Stieltjes Fubini / triangle swap identity** for a bounded product-measurable kernel
`ψ : ℝ → ℝ → E` with interval-integrable terminal slice `ψ b` against a half-open piecewise-`C¹`
integrator `g ∈ PC₁([a, b), F)`. -/
theorem stieltjes_integral_fubini_triangle (hab : a < b) (hg : IsPiecewiseC1HalfOpen g a b)
    (B : E →L[ℝ] F →L[ℝ] G) {ψ : ℝ → ℝ → E}
    (hψ_meas : AEStronglyMeasurable (Function.uncurry ψ)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))))
    (hψ_bdd : ∃ C, ∀ τ ∈ Ioc a b, ∀ t ∈ Ioc a b, ‖ψ τ t‖ ≤ C)
    (hψ_b : IntervalIntegrable (fun t ↦ ψ b t) volume a b) :
    ∫ t in a..b,
        (∫ᵛ τ in Ioc t b, ψ τ t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le]) =
      ∫ᵛ τ in Ioc a b, (∫ s in a..τ, ψ τ s) ∂[B;
        (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] := by
  obtain ⟨g₀, hg₀, heq⟩ := id hg
  obtain ⟨C₀, hC₀⟩ := hψ_bdd
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hC : ∀ τ ∈ Ioc a b, ∀ t ∈ Ioc a b, ‖ψ τ t‖ ≤ C := fun τ hτ t ht ↦
    (hC₀ τ hτ t ht).trans (le_max_left _ _)
  let μ_vol : Measure ℝ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μ_vol :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have hprod_mem : ∀ᵐ p : ℝ × ℝ ∂(μ_vol.prod μ_vol), p.1 ∈ Ioc a b ∧ p.2 ∈ Ioc a b := by
    dsimp [μ_vol]; rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hψ_int : Integrable (Function.uncurry ψ) (μ_vol.prod μ_vol) :=
    Integrable.of_bound hψ_meas C (hprod_mem.mono fun p hp ↦ hC p.1 hp.1 p.2 hp.2)
  let K : ℝ → ℝ → E := fun τ t ↦ if t ≤ τ then ψ τ t else 0
  have htri_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hK_int : Integrable (Function.uncurry K) (μ_vol.prod μ_vol) := by
    have hK_eq : Function.uncurry K =
        Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (Function.uncurry ψ) := by
      ext ⟨τ, t⟩; simp [K, Set.indicator]
    rw [hK_eq]
    exact hψ_int.indicator htri_meas
  have hpw_pc := isPiecewiseContinuousOn_pwDeriv hg₀ hab.le
  obtain ⟨L₀, hL₀⟩ := hpw_pc.bddAbove_norm
  let L : ℝ := max L₀ 0
  have hpw_bdd : ∀ τ ∈ Ioc a b, ‖pwDeriv g₀ b τ‖ ≤ L := fun τ hτ ↦
    (hL₀ ⟨τ, Ioc_subset_Icc_self hτ, rfl⟩).trans (le_max_left _ _)
  have hpw_int : Integrable (pwDeriv g₀ b) μ_vol :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp (hpw_pc.intervalIntegrable hab.le)
  let Φ : ℝ → ℝ → G := fun τ t ↦ B (ψ τ t) (pwDeriv g₀ b τ)
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (μ_vol.prod μ_vol) :=
    B.aestronglyMeasurable_comp₂ hψ_meas hpw_int.aestronglyMeasurable.comp_fst
  let K_G : ℝ → ℝ → G := fun τ t ↦ if t ≤ τ then Φ τ t else 0
  have hKG_int : Integrable (Function.uncurry K_G) (μ_vol.prod μ_vol) := by
    have hKG_eq : Function.uncurry K_G =
        Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (Function.uncurry Φ) := by
      ext ⟨τ, t⟩; simp [K_G, Set.indicator]
    rw [hKG_eq]
    refine Integrable.of_bound (hΦ_meas.indicator htri_meas) (‖B‖ * C * L) ?_
    filter_upwards [hprod_mem] with p hp
    simp only [Set.indicator, mem_ofPred_eq]
    split_ifs with hle
    · calc ‖Φ p.1 p.2‖ ≤ ‖B‖ * ‖ψ p.1 p.2‖ * ‖pwDeriv g₀ b p.1‖ := B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * C * L := by
          gcongr
          · exact hC p.1 hp.1 p.2 hp.2
          · exact hpw_bdd p.1 hp.1
    · rw [norm_zero]; positivity
  let μ_ac := μ_vol.withDensityᵥ (pwDeriv g₀ b)
  let μ_jump := VectorMeasure.dirac b (g b - g₀ b)
  have hμ_eq : (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le = μ_ac + μ_jump := by
    rw [IsPiecewiseC1HalfOpen.vectorMeasureIcc_eq_add_of_witness hg hab hg₀ heq,
      withDensityᵥ_dirac_const]
  have h_swap := MeasureTheory.integral_integral_swap hKG_int
  have hψb_int : Integrable (fun t ↦ ψ b t) μ_vol :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hψ_b
  have h_lhs_ae : (fun t ↦ ∫ᵛ τ in Ioc t b, ψ τ t ∂[B;
      (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le]) =ᵐ[μ_vol]
      fun t ↦ (∫ τ in Ioc a b, K_G τ t) + B (ψ b t) (g b - g₀ b) := by
    have ht_lt_b : ∀ᵐ t ∂μ_vol, t < b := by
      dsimp only [μ_vol]
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using ht.2
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ht_lt_b, hψ_int.prod_left_ae] with
        t ht htb ht_int
    have hsub : Ioc t b ⊆ Ioc a b := Ioc_subset_Ioc_left ht.1.le
    have ht_meas : AEStronglyMeasurable (fun τ ↦ ψ τ t) (volume.restrict (Ioc t b)) :=
      ht_int.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hres_ac : μ_ac.restrict (Ioc t b) = (volume.restrict (Ioc t b)).withDensityᵥ (pwDeriv g₀ b)
        := by
      rw [restrict_withDensityᵥ_integrable hpw_int measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
    have hτ_int : ((volume.restrict (Ioc t b)).withDensityᵥ (pwDeriv g₀ b)).Integrable
        (fun τ ↦ ψ τ t) := by
      refine VectorMeasure.integrable_withDensityᵥ_of_bound ht_meas C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact hC τ (hsub hτ) t ht
    have hac_int : μ_ac.IntegrableOn (fun τ ↦ ψ τ t) (Ioc t b) := by
      rw [VectorMeasure.IntegrableOn, hres_ac]; exact hτ_int
    rw [hμ_eq, VectorMeasure.restrict_add, VectorMeasure.integral_add_vectorMeasure hac_int
      (dirac_integrable (fun τ ↦ ψ τ t)).restrict]
    congr 1
    · rw [hres_ac, VectorMeasure.integral_withDensityᵥ B
        (hpw_int.mono_measure (Measure.restrict_mono hsub le_rfl)) hτ_int]
      have hset_eq : (Ioc t b) =ᵐ[volume] (Ioc a b ∩ Ici t) := by
        rw [show Ioc a b ∩ Ici t = Icc t b by
          ext τ
          simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
          constructor <;> intro h <;> grind]
        exact Ioc_ae_eq_Icc
      rw [setIntegral_congr_set hset_eq, ← setIntegral_indicator measurableSet_Ici]
      rfl
    · rw [VectorMeasure.setIntegral_dirac measurableSet_Ioc]
      split_ifs with hmem
      · rfl
      · exact (hmem ⟨htb, le_rfl⟩).elim
  have h_lhs_eq :
      (∫ t in a..b, ∫ᵛ τ in Ioc t b, ψ τ t ∂[B;
          (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le]) =
        (∫ t in Ioc a b, ∫ τ in Ioc a b, K_G τ t) + B (∫ t in a..b, ψ b t) (g b - g₀ b) := by
    have hKG_r : Integrable (fun t ↦ ∫ τ in Ioc a b, K_G τ t) μ_vol := hKG_int.integral_prod_right
    rw [intervalIntegral.integral_of_le hab.le, integral_congr_ae h_lhs_ae]
    change (∫ t, (∫ τ in Ioc a b, K_G τ t) + (B.flip (g b - g₀ b)) (ψ b t) ∂μ_vol) = _
    rw [integral_add hKG_r ((B.flip (g b - g₀ b)).integrable_comp hψb_int),
      ContinuousLinearMap.integral_comp_comm (B.flip (g b - g₀ b)) hψb_int,
      intervalIntegral.integral_of_le hab.le]
    rfl
  let F : ℝ → E := fun τ ↦ ∫ s in a..τ, ψ τ s
  have hF_meas : AEStronglyMeasurable F μ_vol := by
    refine hK_int.integral_prod_left.aestronglyMeasurable.congr (EventuallyEq.symm ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hmin : Ioc a b ∩ Iic τ = Ioc a τ := by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iic]; constructor <;> intro h <;> grind
    dsimp [F]
    rw [intervalIntegral.integral_of_le hτ.1.le, ← hmin, ← setIntegral_indicator measurableSet_Iic]
    rfl
  have hF_bdd : ∀ τ ∈ Ioc a b, ‖F τ‖ ≤ C * (b - a) := fun τ hτ ↦ by
    dsimp [F]
    rw [intervalIntegral.integral_of_le hτ.1.le]
    have hvol : volume (Ioc a τ) < ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    refine (norm_setIntegral_le_of_norm_le_const hvol
      fun s hs ↦ hC τ hτ s ⟨hs.1, hs.2.trans hτ.2⟩).trans ?_
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hτ.1.le)]
    exact mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hC_nonneg
  have hres_ab : μ_ac.restrict (Ioc a b) = μ_ac :=
    restrict_withDensityᵥ_integrable hpw_int measurableSet_Ioc |>.trans
      (by rw [Measure.restrict_restrict measurableSet_Ioc, inter_self])
  have hF_ac_int : μ_ac.IntegrableOn F (Ioc a b) := by
    rw [VectorMeasure.IntegrableOn, hres_ab]
    refine VectorMeasure.integrable_withDensityᵥ_of_bound hF_meas (C * (b - a)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ using hF_bdd τ hτ
  have h_rhs_ae : (fun τ ↦ B (F τ) (pwDeriv g₀ b τ)) =ᵐ[μ_vol]
      fun τ ↦ ∫ t in Ioc a b, K_G τ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hψ_int.prod_right_ae] with τ hτ hτ_int
    have hτ_int_sub : Integrable (fun s ↦ ψ τ s) (volume.restrict (Ioc a τ)) :=
      hτ_int.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hτ.2) le_rfl)
    have hmin : Ioc a b ∩ Iic τ = Ioc a τ := by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iic]; constructor <;> intro h <;> grind
    have heq_B : B (F τ) (pwDeriv g₀ b τ) =
        (B.flip (pwDeriv g₀ b τ)) (∫ s in Ioc a τ, ψ τ s) := by
      dsimp [F]; rw [intervalIntegral.integral_of_le hτ.1.le]
    rw [heq_B, ← ContinuousLinearMap.integral_comp_comm _ hτ_int_sub,
      ← hmin, ← setIntegral_indicator measurableSet_Iic]
    rfl
  have h_rhs_eq :
      ∫ᵛ τ in Ioc a b, F τ ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] =
        (∫ τ in Ioc a b, ∫ t in Ioc a b, K_G τ t) + B (∫ s in a..b, ψ b s) (g b - g₀ b) := by
    have hF_ac : μ_ac.Integrable F := hF_ac_int.mono_measure (by rw [hres_ab])
    rw [hμ_eq, VectorMeasure.restrict_add, VectorMeasure.integral_add_vectorMeasure hF_ac_int
      (dirac_integrable F).restrict, hres_ab, VectorMeasure.integral_withDensityᵥ B hpw_int hF_ac,
      integral_congr_ae h_rhs_ae, VectorMeasure.setIntegral_dirac measurableSet_Ioc]
    split_ifs with hmem
    · rfl
    · exact (hmem ⟨hab, le_rfl⟩).elim
  rw [h_lhs_eq, h_rhs_eq, h_swap]

/-- Jointly continuous specialization of `stieltjes_integral_fubini_triangle` on `[a, b] × [a, b]`.
-/
theorem stieltjes_integral_fubini_triangle_of_continuousOn (hab : a < b)
    (hg : IsPiecewiseC1HalfOpen g a b) (B : E →L[ℝ] F →L[ℝ] G) {ψ : ℝ → ℝ → E}
    (hψ_cont : ContinuousOn (Function.uncurry ψ) (Icc a b ×ˢ Icc a b)) :
    ∫ t in a..b,
        (∫ᵛ τ in Ioc t b, ψ τ t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le]) =
      ∫ᵛ τ in Ioc a b, (∫ s in a..τ, ψ τ s) ∂[B;
        (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] := by
  have hK : IsCompact (Icc a b ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hψ_meas : AEStronglyMeasurable (Function.uncurry ψ)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact hψ_cont.aestronglyMeasurable_of_subset_isCompact hK
      (measurableSet_Ioc.prod measurableSet_Ioc)
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hψ_cont).isBounded.exists_norm_le
  have hψ_bdd : ∃ C, ∀ τ ∈ Ioc a b, ∀ t ∈ Ioc a b, ‖ψ τ t‖ ≤ C :=
    ⟨C, fun τ hτ t ht ↦ hC _ ⟨(τ, t), ⟨Ioc_subset_Icc_self hτ, Ioc_subset_Icc_self ht⟩, rfl⟩⟩
  have hψ_b : IntervalIntegrable (fun t ↦ ψ b t) volume a b := by
    have hb_cont : ContinuousOn (fun t ↦ ψ b t) (Icc a b) :=
      hψ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨right_mem_Icc.mpr hab.le, ht⟩
    exact (uIcc_of_le hab.le ▸ hb_cont).intervalIntegrable
  exact stieltjes_integral_fubini_triangle hab hg B hψ_meas hψ_bdd hψ_b

/-- Piecewise-continuous specialization of `stieltjes_integral_fubini_triangle`: holds whenever
each slice `ψ τ` is piecewise continuous on `[a, b]`, `τ ↦ ψ τ t` is continuous on `[a, b]` for
a.e. `t ∈ (a, b]`, and `ψ` is bounded on `(a, b] × (a, b]`. -/
theorem stieltjes_integral_fubini_triangle_of_isPiecewiseContinuousOn (hab : a < b)
    (hg : IsPiecewiseC1HalfOpen g a b) (B : E →L[ℝ] F →L[ℝ] G) {ψ : ℝ → ℝ → E}
    (hψ_pc : ∀ τ ∈ Ioc a b, IsPiecewiseContinuousOn (ψ τ) a b)
    (hψ_cont : ∀ᵐ t ∂(volume.restrict (Ioc a b)), ContinuousOn (fun τ ↦ ψ τ t) (Icc a b))
    (hψ_bdd : ∃ C, ∀ τ ∈ Ioc a b, ∀ t ∈ Ioc a b, ‖ψ τ t‖ ≤ C) :
    ∫ t in a..b,
        (∫ᵛ τ in Ioc t b, ψ τ t ∂[B; (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le]) =
      ∫ᵛ τ in Ioc a b, (∫ s in a..τ, ψ τ s) ∂[B;
        (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] := by
  have hslice : ∀ τ ∈ Ioc a b, AEStronglyMeasurable (ψ τ) (volume.restrict (Ioc a b)) :=
    fun τ hτ ↦ (hψ_pc τ hτ).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  exact stieltjes_integral_fubini_triangle hab hg B
    (aestronglyMeasurable_prod_of_caratheodory hab hslice hψ_cont) hψ_bdd
    ((hψ_pc b (right_mem_Ioc.mpr hab)).intervalIntegrable hab.le)

/-- Inner-product specialization of `stieltjes_integral_fubini_triangle`. -/
theorem stieltjes_inner_fubini_triangle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hab : a < b) {g : ℝ → H} (hg : IsPiecewiseC1HalfOpen g a b)
    {ψ : ℝ → ℝ → H}
    (hψ_meas : AEStronglyMeasurable (Function.uncurry ψ)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))))
    (hψ_bdd : ∃ C, ∀ τ ∈ Ioc a b, ∀ t ∈ Ioc a b, ‖ψ τ t‖ ≤ C)
    (hψ_b : IntervalIntegrable (fun t ↦ ψ b t) volume a b) :
    ∫ t in a..b,
        (∫ᵛ τ in Ioc t b, ψ τ t ∂[innerSL ℝ;
          (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le]) =
      ∫ᵛ τ in Ioc a b, (∫ s in a..τ, ψ τ s) ∂[innerSL ℝ;
        (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] :=
  stieltjes_integral_fubini_triangle hab hg (innerSL ℝ) hψ_meas hψ_bdd hψ_b

/-- Inner-product piecewise-continuous specialization of `stieltjes_integral_fubini_triangle`. -/
theorem stieltjes_inner_fubini_triangle_of_isPiecewiseContinuousOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (hab : a < b) {g : ℝ → H}
    (hg : IsPiecewiseC1HalfOpen g a b) {ψ : ℝ → ℝ → H}
    (hψ_pc : ∀ τ ∈ Ioc a b, IsPiecewiseContinuousOn (ψ τ) a b)
    (hψ_cont : ∀ᵐ t ∂(volume.restrict (Ioc a b)), ContinuousOn (fun τ ↦ ψ τ t) (Icc a b))
    (hψ_bdd : ∃ C, ∀ τ ∈ Ioc a b, ∀ t ∈ Ioc a b, ‖ψ τ t‖ ≤ C) :
    ∫ t in a..b,
        (∫ᵛ τ in Ioc t b, ψ τ t ∂[innerSL ℝ;
          (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le]) =
      ∫ᵛ τ in Ioc a b, (∫ s in a..τ, ψ τ s) ∂[innerSL ℝ;
        (hg.boundedVariationOn hab.le).vectorMeasureIcc hab.le] :=
  stieltjes_integral_fubini_triangle_of_isPiecewiseContinuousOn hab hg (innerSL ℝ) hψ_pc
    hψ_cont hψ_bdd

end StieltjesFubiniSection

end Papers.arxiv_2503_07134
