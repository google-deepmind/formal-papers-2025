module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Dynamics of rotationally invariant polynomial root sets under iterated differentiations",
   arXiv:2506.06263, https://arxiv.org/abs/2506.06263. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2506_06263.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


/-!
# Counterexamples to Literal Domain-Swap Typos in the Main Theorem

Formalizes explicit counterexamples on canonical `Mathlib` and `TauCeti` carriers disproving two
literal domain-swap typographical errors in the main theorem of Galligo, Najnudel, and Vu
(`arXiv:2506.06263v2`, `Dynamicsofrootsets.tex`), while verifying all standing hypotheses of the
paper:

1. **Swapped CDF bijection domain/codomain**: With $\nu_0 = \mathrm{Unif}([0, 2])$ ($A = 2 > 0$),
   $\nu_0$ is compactly supported on $[0, 2] \subseteq \mathbb{R}_+$ and its distribution function
   $\Psi_0(x) = \nu_0([0, x])$ is continuous on $\mathbb{R}$, strictly increasing on $[0, 2]$,
   and a bijection $[0, 2] \to [0, 1]$, whereas the literal source statement claims a bijection
   $[0, 1] \to [0, 2]$ (and $[0, 1 - t] \to [0, 2(1 - t)]$ at $t = 1 / 2$).
2. **Truncated $C^1$ density domain $(0, 1)$ instead of $(0, A)$**: With $A = 2 > 0$ and the
   continuous, strictly positive piecewise-linear probability density
   $\psi_0(x) = \frac{3}{8} + \frac{|x - 1|}{4}$ on $(0, 2)$, $\psi_0$ is $C^1$ on $(0, 1)$,
   yet at $t = 0$ the radial density $\psi(x, 0) = \psi_0(x)$ fails to be differentiable at
   $x = 1 \in (0, 2)$, so $(t, x) \mapsto \psi(x, t)$ is not $C^1$ on
   $\{(t, x) \in [0, 1) \times \mathbb{R} : x \in (0, 2(1 - t))\}$.

## Main declarations

- `Papers.arxiv_2506_06263.erratumUnifTwo`,
  `Papers.arxiv_2506_06263.erratum1_literal_bijection_false`,
  `Papers.arxiv_2506_06263.erratum1_literal_bijection_time_t_false`:
  the uniform law on $[0, 2]$ and disproofs of the literal $[0, 1] \to [0, 2]$ and
  $[0, 1 - t] \to [0, 2(1 - t)]$ bijection claims.
- `Papers.arxiv_2506_06263.erratumKinkDensity`,
  `Papers.arxiv_2506_06263.erratumKinkMeasure`,
  `Papers.arxiv_2506_06263.erratum2_literal_density_not_contDiff`:
  the kinked density $\frac{3}{8} + \frac{|x - 1|}{4}$ on $(0, 2)$ and disproof of global $C^1$
  regularity of $\psi$ on $\{(t, x) : 0 \le t < 1,\, 0 < x < 2(1 - t)\}$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_06263

/-! ### Counterexample 1: Swapped bijection domain `[0, 1] → [0, A]` -/

section ErratumOne

/-- The uniform probability measure $\nu_0 = \mathrm{Unif}([0, 2])$ on $\mathbb{R}_+$ with upper
support endpoint $A = 2 > 0$. -/
def erratumUnifTwo : ProbabilityMeasure ℝ :=
  ⟨TauCeti.Probability.uniformMeasure 0 2,
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)⟩

/-- Definitional unfolding of `erratumUnifTwo`. -/
theorem erratumUnifTwo_def :
    erratumUnifTwo =
      ⟨TauCeti.Probability.uniformMeasure 0 2,
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)⟩ := (rfl)

/-- Underlying measure of `erratumUnifTwo`. -/
@[simp]
theorem erratumUnifTwo_toMeasure :
    (erratumUnifTwo : Measure ℝ) = TauCeti.Probability.uniformMeasure 0 2 := (rfl)

/-- `erratumUnifTwo` assigns zero mass to $(-\infty, 0)$. -/
theorem erratumUnifTwo_Iio_zero : (erratumUnifTwo : Measure ℝ) (Set.Iio 0) = 0 := by
  have hae : ∀ᵐ x ∂(erratumUnifTwo : Measure ℝ), x ∈ Set.Ioc (0 : ℝ) 2 :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hnull : (erratumUnifTwo : Measure ℝ) (Set.Ioc (0 : ℝ) 2)ᶜ = 0 := ae_iff.mp hae
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt]
  exact Or.inl (le_of_lt hx)

/-- `erratumUnifTwo` assigns zero mass to $(2, \infty)$. -/
theorem erratumUnifTwo_Ioi_two : (erratumUnifTwo : Measure ℝ) (Set.Ioi 2) = 0 := by
  have hae : ∀ᵐ x ∂(erratumUnifTwo : Measure ℝ), x ∈ Set.Ioc (0 : ℝ) 2 :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hnull : (erratumUnifTwo : Measure ℝ) (Set.Ioc (0 : ℝ) 2)ᶜ = 0 := ae_iff.mp hae
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_le]
  exact Or.inr hx

/-- Explicit piecewise formula for the cumulative distribution function of `erratumUnifTwo`. -/
theorem erratumUnifTwo_cdf_apply (x : ℝ) :
    (erratumUnifTwo : Measure ℝ).real (Set.Iic x) =
      if x ≤ 0 then 0 else if 2 ≤ x then 1 else x / 2 := by
  rw [← cdf_eq_real, erratumUnifTwo_toMeasure,
    TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 2)]
  simp

/-- On `[0, 2]`, the cumulative distribution function of `erratumUnifTwo` equals `x / 2`. -/
theorem erratumUnifTwo_cdf_eq_half_mul {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    (erratumUnifTwo : Measure ℝ).real (Set.Iic x) = x / 2 := by
  rw [erratumUnifTwo_cdf_apply]
  split_ifs with h1 h2
  · have hx0 : x = 0 := le_antisymm h1 hx.1
    subst hx0
    norm_num
  · have hx2 : x = 2 := le_antisymm hx.2 h2
    subst hx2
    norm_num
  · rfl

/-- The cumulative distribution function of `erratumUnifTwo` is continuous on `ℝ`. -/
theorem continuous_erratumUnifTwo_cdf :
    Continuous (fun x ↦ (erratumUnifTwo : Measure ℝ).real (Set.Iic x)) := by
  have hpiece : (fun x : ℝ ↦ (erratumUnifTwo : Measure ℝ).real (Set.Iic x)) =
      fun x ↦ if x ≤ 0 then 0 else if 2 ≤ x then 1 else x / 2 :=
    funext erratumUnifTwo_cdf_apply
  rw [hpiece]
  refine Continuous.if_le continuous_const
    (Continuous.if_le continuous_const (continuous_id.div_const 2)
      continuous_const continuous_id (fun _ h ↦ by linarith))
    continuous_id continuous_const fun x hx ↦ ?_
  split_ifs with h2
  · linarith
  · linarith

/-- The cumulative distribution function of `erratumUnifTwo` is strictly increasing on `[0, 2]`. -/
theorem strictMonoOn_erratumUnifTwo_cdf :
    StrictMonoOn (fun x ↦ (erratumUnifTwo : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 2) := by
  intro x hx y hy hxy
  dsimp only
  rw [erratumUnifTwo_cdf_eq_half_mul hx, erratumUnifTwo_cdf_eq_half_mul hy]
  linarith

/-- Repaired bijection domain: the cumulative distribution function of `erratumUnifTwo` is a
bijection from `[0, 2]` onto `[0, 1]`. -/
theorem bijOn_erratumUnifTwo_cdf :
    Set.BijOn (fun x ↦ (erratumUnifTwo : Measure ℝ).real (Set.Iic x))
      (Set.Icc 0 2) (Set.Icc 0 1) := by
  refine ⟨fun x hx ↦ ?_, strictMonoOn_erratumUnifTwo_cdf.injOn, fun y hy ↦ ?_⟩
  · dsimp only
    rw [erratumUnifTwo_cdf_eq_half_mul hx]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · refine ⟨2 * y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    dsimp only
    rw [erratumUnifTwo_cdf_eq_half_mul ⟨by linarith [hy.1], by linarith [hy.2]⟩]
    ring

/-- Disproof of the literal `t = 0` bijection claim `[0, 1] → [0, A]` for `A = 2`: since
$\Psi_0(1) = 1 / 2$, the target value $2 \in [0, 2]$ has no preimage in $[0, 1]$. -/
theorem erratum1_literal_bijection_false :
    ¬ Set.BijOn (fun x ↦ (erratumUnifTwo : Measure ℝ).real (Set.Iic x))
      (Set.Icc 0 1) (Set.Icc 0 2) := by
  intro hbij
  rcases hbij.2.2 (by norm_num : (2 : ℝ) ∈ Set.Icc 0 2) with ⟨x, hx, hfx⟩
  dsimp only at hfx
  have hx2 : x ∈ Set.Icc (0 : ℝ) 2 := ⟨hx.1, by linarith [hx.2]⟩
  rw [erratumUnifTwo_cdf_eq_half_mul hx2] at hfx
  linarith [hx.2]

/-- Disproof of the literal time-`t` bijection claim `[0, 1 - t] → [0, A(1 - t)]` at `t = 1 / 2`
and `A = 2`: every value of $(1 - t)\nu_t([0, x])$ is at most $1 - t = 1 / 2$, whereas the
right endpoint of $[0, 2(1 - t)]$ equals $1$. -/
theorem erratum1_literal_bijection_time_t_false :
    ¬ Set.BijOn
      (fun x ↦ (1 - (1 / 2 : ℝ)) *
        (limitingRadialLaw erratumUnifTwo (by norm_num : (1 / 2 : ℝ) < 1) : Measure ℝ).real
          (Set.Iic x))
      (Set.Icc 0 (1 - (1 / 2 : ℝ))) (Set.Icc 0 (2 * (1 - (1 / 2 : ℝ)))) := by
  intro hbij
  rcases hbij.2.2 (by norm_num : 2 * (1 - (1 / 2 : ℝ)) ∈ Set.Icc 0 (2 * (1 - (1 / 2 : ℝ))))
    with ⟨x, _, hfx⟩
  dsimp only at hfx
  have hprob :
      (limitingRadialLaw erratumUnifTwo (by norm_num : (1 / 2 : ℝ) < 1) : Measure ℝ).real
        (Set.Iic x) ≤ 1 := by
    rw [Measure.real_def]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  linarith

end ErratumOne

/-! ### Counterexample 2: Truncated `C^1` regularity assumption on `(0, 1)` instead of `(0, A)` -/

section ErratumTwo

/-- Piecewise-linear density $\psi_0(x) = \frac{3}{8} + \frac{|x - 1|}{4}$ on $(0, 2)$, which is
smooth on $(0, 1)$ and $(1, 2)$ but has a corner at $x = 1 \in (0, 2)$. -/
def erratumKinkDensity (x : ℝ) : ℝ := 3 / 8 + |x - 1| / 4

/-- Definitional unfolding of `erratumKinkDensity`. -/
theorem erratumKinkDensity_def (x : ℝ) :
    erratumKinkDensity x = 3 / 8 + |x - 1| / 4 := (rfl)

/-- For `x ≤ 1`, `erratumKinkDensity x = 5 / 8 - x / 4`. -/
theorem erratumKinkDensity_of_le_one {x : ℝ} (hx : x ≤ 1) :
    erratumKinkDensity x = 5 / 8 - x / 4 := by
  rw [erratumKinkDensity_def, abs_of_nonpos (sub_nonpos.mpr hx)]
  ring

/-- For `1 ≤ x`, `erratumKinkDensity x = 1 / 8 + x / 4`. -/
theorem erratumKinkDensity_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    erratumKinkDensity x = 1 / 8 + x / 4 := by
  rw [erratumKinkDensity_def, abs_of_nonneg (sub_nonneg.mpr hx)]
  ring

/-- `erratumKinkDensity` is non-negative everywhere on `ℝ`. -/
theorem erratumKinkDensity_nonneg (x : ℝ) : 0 ≤ erratumKinkDensity x := by
  rw [erratumKinkDensity_def]
  have habs : 0 ≤ |x - 1| := abs_nonneg _
  linarith

/-- `erratumKinkDensity` is strictly positive everywhere on `ℝ` (hence on `(0, 2)`). -/
theorem erratumKinkDensity_pos (x : ℝ) : 0 < erratumKinkDensity x := by
  rw [erratumKinkDensity_def]
  have habs : 0 ≤ |x - 1| := abs_nonneg _
  linarith

/-- `erratumKinkDensity` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_erratumKinkDensity : Continuous erratumKinkDensity := by
  have heq : erratumKinkDensity = fun x : ℝ ↦ 3 / 8 + |x - 1| / 4 := (rfl)
  rw [heq]
  fun_prop

/-- `erratumKinkDensity` is continuous on `(0, 2)`. -/
theorem continuousOn_erratumKinkDensity : ContinuousOn erratumKinkDensity (Set.Ioo 0 2) :=
  continuous_erratumKinkDensity.continuousOn

/-- `erratumKinkDensity` is continuously differentiable on `(0, 1)`. -/
theorem contDiffOn_erratumKinkDensity_Ioo_zero_one :
    ContDiffOn ℝ 1 erratumKinkDensity (Set.Ioo 0 1) := by
  have hlin : ContDiffOn ℝ 1 (fun x : ℝ ↦ 5 / 8 - x / 4) (Set.Ioo 0 1) := by
    fun_prop
  exact hlin.congr fun x hx ↦ erratumKinkDensity_of_le_one hx.2.le

/-- Interval integral of `erratumKinkDensity` over `[0, x]` for `x ≤ 1`. -/
theorem intervalIntegral_erratumKinkDensity_left {x : ℝ} (hx : x ≤ 1) :
    ∫ y in (0 : ℝ)..x, erratumKinkDensity y = 5 / 8 * x - x ^ 2 / 8 := by
  have hcongr : Set.EqOn erratumKinkDensity (fun y : ℝ ↦ 5 / 8 - y / 4) (Set.uIcc 0 x) := by
    intro y hy
    have hy1 : y ≤ 1 := by
      rcases Set.mem_uIcc.mp hy with ⟨_, hyx⟩ | ⟨_, hy0⟩
      · exact hyx.trans hx
      · exact hy0.trans (by norm_num)
    exact erratumKinkDensity_of_le_one hy1
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id,
    smul_eq_mul, sub_zero, zero_pow (by norm_num : 2 ≠ 0)]
  ring

/-- Interval integral of `erratumKinkDensity` over `[1, x]` for `1 ≤ x`. -/
theorem intervalIntegral_erratumKinkDensity_right {x : ℝ} (hx : 1 ≤ x) :
    ∫ y in (1 : ℝ)..x, erratumKinkDensity y = 1 / 8 * (x - 1) + (x ^ 2 - 1) / 8 := by
  have hcongr : Set.EqOn erratumKinkDensity (fun y : ℝ ↦ 1 / 8 + y / 4) (Set.uIcc 1 x) := by
    intro y hy
    have hy1 : 1 ≤ y := by
      rcases Set.mem_uIcc.mp hy with ⟨hy1, _⟩ | ⟨hyx, _⟩
      · exact hy1
      · exact hx.trans hyx
    exact erratumKinkDensity_of_one_le hy1
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id,
    smul_eq_mul, one_pow]
  ring

/-- Total integral of `erratumKinkDensity` on `(0, 2]` equals `1`. -/
theorem setIntegral_erratumKinkDensity_Ioc_zero_two :
    ∫ x in Set.Ioc (0 : ℝ) 2, erratumKinkDensity x = 1 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_erratumKinkDensity.intervalIntegrable 0 1)
      (continuous_erratumKinkDensity.intervalIntegrable 1 2),
    intervalIntegral_erratumKinkDensity_left le_rfl,
    intervalIntegral_erratumKinkDensity_right (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num

/-- Unnormalized measure on `ℝ` with density `erratumKinkDensity` on `(0, 2]`. -/
def erratumKinkRawMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioc 0 2)).withDensity (fun x ↦ ENNReal.ofReal (erratumKinkDensity x))

/-- Definitional unfolding of `erratumKinkRawMeasure`. -/
theorem erratumKinkRawMeasure_def :
    erratumKinkRawMeasure =
      (volume.restrict (Set.Ioc 0 2)).withDensity
        (fun x ↦ ENNReal.ofReal (erratumKinkDensity x)) := (rfl)

/-- `erratumKinkRawMeasure` has total mass `1` and is therefore a probability measure. -/
theorem isProbabilityMeasure_erratumKinkRawMeasure :
    IsProbabilityMeasure erratumKinkRawMeasure where
  measure_univ := by
    rw [erratumKinkRawMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (continuous_erratumKinkDensity.integrableOn_Ioc)
        (Filter.Eventually.of_forall erratumKinkDensity_nonneg),
      setIntegral_erratumKinkDensity_Ioc_zero_two, ENNReal.ofReal_one]

/-- Probability measure $\nu_0$ on $\mathbb{R}_+$ with density `erratumKinkDensity` on $(0, 2)$. -/
def erratumKinkMeasure : ProbabilityMeasure ℝ :=
  ⟨erratumKinkRawMeasure, isProbabilityMeasure_erratumKinkRawMeasure⟩

/-- Definitional unfolding of `erratumKinkMeasure`. -/
theorem erratumKinkMeasure_def :
    erratumKinkMeasure = ⟨erratumKinkRawMeasure, isProbabilityMeasure_erratumKinkRawMeasure⟩ :=
  (rfl)

/-- Underlying measure of `erratumKinkMeasure`. -/
@[simp]
theorem erratumKinkMeasure_toMeasure :
    (erratumKinkMeasure : Measure ℝ) = erratumKinkRawMeasure := (rfl)

/-- `erratumKinkMeasure` assigns zero mass to $(-\infty, 0)$. -/
theorem erratumKinkMeasure_Iio_zero : (erratumKinkMeasure : Measure ℝ) (Set.Iio 0) = 0 := by
  rw [erratumKinkMeasure_toMeasure, erratumKinkRawMeasure_def,
    withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hemp : Set.Iio (0 : ℝ) ∩ Set.Ioc 0 2 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hx0 hx0'
    linarith
  simp [hemp]

/-- `erratumKinkMeasure` assigns zero mass to $(2, \infty)$. -/
theorem erratumKinkMeasure_Ioi_two : (erratumKinkMeasure : Measure ℝ) (Set.Ioi 2) = 0 := by
  rw [erratumKinkMeasure_toMeasure, erratumKinkRawMeasure_def,
    withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hemp : Set.Ioi (2 : ℝ) ∩ Set.Ioc 0 2 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hx2 _ hx2'
    linarith
  simp [hemp]

/-- At `t = 0`, `limitingRadialLaw erratumKinkMeasure` coincides with `erratumKinkMeasure`. -/
theorem limitingRadialLaw_erratumKinkMeasure_zero (ht0 : (0 : ℝ) < 1) :
    (limitingRadialLaw erratumKinkMeasure ht0 : Measure ℝ) = (erratumKinkMeasure : Measure ℝ) := by
  rw [limitingRadialLaw_def, ProbabilityMeasure.toMeasure_map, unifInterval_def,
    ProbabilityMeasure.coe_mk]
  have hmap : (fun x : ℝ ↦ (1 - (0 : ℝ) / x) * (erratumKinkMeasure : Measure ℝ).quantile x) =
      (erratumKinkMeasure : Measure ℝ).quantile := by
    ext x
    simp
  rw [hmap, TauCeti.Probability.uniformMeasure_eq_smul]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, Measure.map_quantile_volume_Ioo]

/-- Exact formula for the CDF of `erratumKinkMeasure` on `[0, 2]`. -/
theorem erratumKinkMeasure_cdf_eq {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    (erratumKinkMeasure : Measure ℝ).real (Set.Iic x) =
      if x ≤ 1 then 5 / 8 * x - x ^ 2 / 8 else 1 / 4 + x / 8 + x ^ 2 / 8 := by
  have hinter : Set.Iic x ∩ Set.Ioc (0 : ℝ) 2 = Set.Ioc 0 x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨hyx, hy0, _⟩ ↦ ⟨hy0, hyx⟩, fun ⟨hy0, hyx⟩ ↦ ⟨hyx, hy0, hyx.trans hx2⟩⟩
  rw [erratumKinkMeasure_toMeasure, erratumKinkRawMeasure_def, Measure.real_def,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hinter,
    ← ofReal_integral_eq_lintegral_ofReal
      (continuous_erratumKinkDensity.integrableOn_Ioc)
      (Filter.Eventually.of_forall erratumKinkDensity_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
      fun y _ ↦ erratumKinkDensity_nonneg y),
    ← intervalIntegral.integral_of_le hx0]
  split_ifs with hx1
  · exact intervalIntegral_erratumKinkDensity_left hx1
  · push Not at hx1
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (continuous_erratumKinkDensity.intervalIntegrable 0 1)
        (continuous_erratumKinkDensity.intervalIntegrable 1 x),
      intervalIntegral_erratumKinkDensity_left le_rfl,
      intervalIntegral_erratumKinkDensity_right hx1.le]
    ring

/-- The derivative of `y ↦ (erratumKinkMeasure : Measure ℝ).real (Set.Iic y)` equals
`erratumKinkDensity x` at every `x ∈ (0, 2)`. -/
theorem hasDerivAt_erratumKinkMeasure_cdf {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    HasDerivAt (fun y ↦ (erratumKinkMeasure : Measure ℝ).real (Set.Iic y))
      (erratumKinkDensity x) x := by
  have hcdf : ∀ᶠ y in 𝓝 x, (erratumKinkMeasure : Measure ℝ).real (Set.Iic y) =
      if y ≤ 1 then 5 / 8 * y - y ^ 2 / 8 else 1 / 4 + y / 8 + y ^ 2 / 8 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact erratumKinkMeasure_cdf_eq hy.1.le hy.2.le
  refine HasDerivAt.congr_of_eventuallyEq ?_ hcdf
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · rw [erratumKinkDensity_of_le_one hx1.le]
    have hev : ∀ᶠ y in 𝓝 x,
        (if y ≤ 1 then 5 / 8 * y - y ^ 2 / 8 else 1 / 4 + y / 8 + y ^ 2 / 8) =
          5 / 8 * y - y ^ 2 / 8 := by
      filter_upwards [Iio_mem_nhds hx1] with y hy
      exact ite_eq_left_iff.mpr fun h ↦ absurd hy.le h
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert ((hasDerivAt_id x).const_mul (5 / 8 : ℝ)).sub
      ((hasDerivAt_pow 2 x).div_const 8) using 1
    · ext y
      simp [mul_comm]
    · simp only [Nat.cast_ofNat]
      ring
  · rw [erratumKinkDensity_of_le_one le_rfl]
    norm_num
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope : ∀ᶠ y in 𝓝[≠] (1 : ℝ),
        slope (fun z : ℝ ↦ if z ≤ 1 then 5 / 8 * z - z ^ 2 / 8 else 1 / 4 + z / 8 + z ^ 2 / 8)
          (1 : ℝ) y = 3 / 8 + |y - 1| / 8 := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field]
      simp only [le_refl, ↓reduceIte]
      split_ifs with hy1
      · have hne : y - 1 ≠ 0 := sub_ne_zero.mpr hy
        rw [abs_of_nonpos (sub_nonpos.mpr hy1)]
        field_simp [hne]
        ring
      · push Not at hy1
        have hne : y - 1 ≠ 0 := sub_ne_zero.mpr hy
        rw [abs_of_nonneg (sub_nonneg.mpr hy1.le)]
        field_simp [hne]
        ring
    rw [tendsto_congr' hslope]
    have hcont : Continuous (fun y : ℝ ↦ 3 / 8 + |y - 1| / 8) := by fun_prop
    simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  · rw [erratumKinkDensity_of_one_le hx1.le]
    have hev : ∀ᶠ y in 𝓝 x,
        (if y ≤ 1 then 5 / 8 * y - y ^ 2 / 8 else 1 / 4 + y / 8 + y ^ 2 / 8) =
          1 / 4 + y / 8 + y ^ 2 / 8 := by
      filter_upwards [Ioi_mem_nhds hx1] with y hy
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hy)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert (((hasDerivAt_id x).div_const 8).const_add (1 / 4 : ℝ)).add
      ((hasDerivAt_pow 2 x).div_const 8) using 1
    · ext y
      simp
    · simp only [Nat.cast_ofNat]
      ring

/-- Candidate time-`t` radial density
$\psi(x, t) = \frac{\partial}{\partial x}\bigl((1 - t)\nu_t([0, x])\bigr)$ for `t < 1`
(extended by `0` for `1 ≤ t`). -/
def erratumKinkTimeDensity (x t : ℝ) : ℝ :=
  if ht1 : t < 1 then
    deriv (fun y ↦ (1 - t) *
      (limitingRadialLaw erratumKinkMeasure ht1 : Measure ℝ).real (Set.Iic y)) x
  else 0

/-- At `t = 0`, `erratumKinkTimeDensity x 0` equals `erratumKinkDensity x` for all `x ∈ (0, 2)`. -/
theorem erratumKinkTimeDensity_zero_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    erratumKinkTimeDensity x 0 = erratumKinkDensity x := by
  simp only [erratumKinkTimeDensity, zero_lt_one, ↓reduceDIte]
  have hfn : (fun y ↦ (1 - (0 : ℝ)) *
      (limitingRadialLaw erratumKinkMeasure (by norm_num : (0 : ℝ) < 1) : Measure ℝ).real
        (Set.Iic y)) =
      fun y ↦ (erratumKinkMeasure : Measure ℝ).real (Set.Iic y) := by
    ext y
    rw [limitingRadialLaw_erratumKinkMeasure_zero (by norm_num : (0 : ℝ) < 1)]
    ring
  rw [hfn]
  exact (hasDerivAt_erratumKinkMeasure_cdf hx).deriv

/-- `erratumKinkDensity` is not differentiable at `x = 1`. -/
theorem not_differentiableAt_erratumKinkDensity_one :
    ¬ DifferentiableAt ℝ erratumKinkDensity 1 := by
  intro hdiff
  have habs : DifferentiableAt ℝ (fun z : ℝ ↦ |z|) 0 := by
    have hcomp : DifferentiableAt ℝ (fun z : ℝ ↦ 4 * (erratumKinkDensity (z + 1) - 3 / 8)) 0 := by
      have hshift : DifferentiableAt ℝ (fun z : ℝ ↦ z + 1) 0 :=
        differentiableAt_id.add (differentiableAt_const 1)
      have hdiff0 : DifferentiableAt ℝ erratumKinkDensity ((fun z : ℝ ↦ z + 1) 0) := by
        simpa using hdiff
      have h1 : DifferentiableAt ℝ (fun z : ℝ ↦ erratumKinkDensity (z + 1)) 0 :=
        DifferentiableAt.comp (g := erratumKinkDensity) (f := fun z : ℝ ↦ z + 1) 0 hdiff0 hshift
      exact (h1.sub (differentiableAt_const (3 / 8 : ℝ))).const_mul 4
    have heq : (fun z : ℝ ↦ 4 * (erratumKinkDensity (z + 1) - 3 / 8)) = fun z : ℝ ↦ |z| := by
      ext z
      rw [erratumKinkDensity_def]
      simp only [add_sub_cancel_right]
      ring
    rwa [heq] at hcomp
  have hd := habs.hasDerivAt
  have hd_pos : HasDerivWithinAt (fun z : ℝ ↦ |z|) 1 (Set.Ioi 0) 0 := by
    refine (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun z hz ↦ abs_of_pos hz) (by simp)
  have hd_neg : HasDerivWithinAt (fun z : ℝ ↦ |z|) (-1) (Set.Iio 0) 0 := by
    refine (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt.congr (fun z hz ↦ abs_of_neg hz) (by simp)
  have hd1 : deriv (fun z : ℝ ↦ |z|) 0 = 1 := by
    have hclm := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq hd.hasDerivWithinAt hd_pos
    simpa using DFunLike.congr_fun hclm 1
  have hd2 : deriv (fun z : ℝ ↦ |z|) 0 = -1 := by
    have hclm := (uniqueDiffWithinAt_Iio (0 : ℝ)).eq hd.hasDerivWithinAt hd_neg
    simpa using DFunLike.congr_fun hclm 1
  linarith

/-- Disproof of the literal `C^1` density regularity claim on
$\{(t, x) \in [0, 1) \times \mathbb{R} : x \in (0, A(1 - t))\}$ for $A = 2$:
although `erratumKinkDensity` is $C^1$ on $(0, 1)$, restricting $(t, x) \mapsto \psi(x, t)$ to
the slice $\{0\} \times (0, 2)$ recovers `erratumKinkDensity`, which fails to be differentiable
at $x = 1 \in (0, 2)$. -/
theorem erratum2_literal_density_not_contDiff :
    ¬ ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ erratumKinkTimeDensity p.2 p.1)
      {p : ℝ × ℝ | p.1 ∈ Set.Ico 0 1 ∧ p.2 ∈ Set.Ioo 0 (2 * (1 - p.1))} := by
  intro hcd
  let slice : ℝ → ℝ × ℝ := fun x ↦ (0, x)
  have hmaps : Set.MapsTo slice (Set.Ioo (0 : ℝ) 2)
      {p : ℝ × ℝ | p.1 ∈ Set.Ico 0 1 ∧ p.2 ∈ Set.Ioo 0 (2 * (1 - p.1))} := by
    intro x hx
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    simpa [slice] using hx
  have hslice_cd : ContDiffOn ℝ 1 slice (Set.Ioo (0 : ℝ) 2) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hcomp_cd : ContDiffOn ℝ 1 ((fun p : ℝ × ℝ ↦ erratumKinkTimeDensity p.2 p.1) ∘ slice)
      (Set.Ioo (0 : ℝ) 2) :=
    hcd.comp hslice_cd hmaps
  have hdiff_on : DifferentiableOn ℝ ((fun p : ℝ × ℝ ↦ erratumKinkTimeDensity p.2 p.1) ∘ slice)
      (Set.Ioo (0 : ℝ) 2) :=
    hcomp_cd.differentiableOn (by norm_num)
  have hdiff_at : DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦ erratumKinkTimeDensity p.2 p.1) ∘ slice)
      1 :=
    hdiff_on.differentiableAt (isOpen_Ioo.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioo 0 2))
  have hev : ((fun p : ℝ × ℝ ↦ erratumKinkTimeDensity p.2 p.1) ∘ slice) =ᶠ[𝓝 (1 : ℝ)]
      erratumKinkDensity := by
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioo 0 2)] with x hx
    exact erratumKinkTimeDensity_zero_eq hx
  exact not_differentiableAt_erratumKinkDensity_one (hdiff_at.congr_of_eventuallyEq hev.symm)

end ErratumTwo

end Papers.arxiv_2506_06263
