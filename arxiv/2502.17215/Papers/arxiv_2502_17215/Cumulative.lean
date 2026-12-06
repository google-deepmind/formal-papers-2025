module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shital Saha, Suchandan Kayal, "Multivariate
   R\'enyi inaccuracy measures based on copulas: properties and application", arXiv:2502.17215v1,
   https://arxiv.org/abs/2502.17215. Original paper copyright (c) 2025 Shital Saha, Suchandan
   Kayal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Archimedean.AliMikhailHaq
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2502_17215.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Multivariate Cumulative Copula Rényi Inaccuracy, Example 3.1, and Proposition 3.1

This module formalizes the first part of Section 3 of Saha and Kayal, *Multivariate Rényi
inaccuracy measures based on copulas: properties and application* (arXiv:2502.17215v1):

1. **Definitions (`eq2.1`, `eq2.2`, `eq2.3`, `eq1.25`)**: `ccri`, `ccre`, `cci`, the identical
   marginal simplification `ccri_eq_of_map_eval_eq`, and the identical-law reduction
   `ccri_self_eq_ccre` together with sign properties of `ccre` (`ccre_nonneg_of_one_lt`,
   `ccre_pos_of_one_lt`, `ccre_neg_of_lt_one`, `ccre_nonpos_of_lt_one`).
2. **Example 3.1 (FGM and AMH copulas with exponential marginals, `eq3.4*`, `eq3.5*`)**:
   explicit bivariate evaluations `ccri_fgm_amh_exp_eq` and `cci_fgm_amh_exp_eq` using
   `MultivariateCopula.fgm` and `Copula.aliMikhailHaq` (matching the sign convention
   `C^{AMH}_α(u, v) = uv / (1 - α(1 - u)(1 - v))`).
3. **Proposition 3.1 (Fréchet–Hoeffding bounds under independence and PRHR marginals, `eq3.6*`)**:
   exact Beta and rational evaluations (`frechetLower_bivariate_integral_eq`,
   `frechetUpper_bivariate_integral_eq`), the counterexample `prop3_1_counterexample` to the
   compiled source statement, and the sharp repaired bounds (`prop3_1_repaired_of_one_lt`,
   `prop3_1_repaired_of_lt_one`).

## Main declarations

* `Papers.«arxiv-2502.17215».ccri`, `Papers.«arxiv-2502.17215».ccre`,
  `Papers.«arxiv-2502.17215».cci`, `Papers.«arxiv-2502.17215».ccri_eq_of_map_eval_eq`,
  `Papers.«arxiv-2502.17215».ccri_self_eq_ccre`, `Papers.«arxiv-2502.17215».ccre_pos_of_one_lt`,
  `Papers.«arxiv-2502.17215».ccre_neg_of_lt_one`,
  `Papers.«arxiv-2502.17215».ccre_nonpos_of_lt_one`.
* `Papers.«arxiv-2502.17215».amhCopula`, `Papers.«arxiv-2502.17215».ccri_fgm_amh_exp_eq`,
  `Papers.«arxiv-2502.17215».cci_fgm_amh_exp_eq`,
  `Papers.«arxiv-2502.17215».exists_measure_sklarCopula_expMeasure`.
* `Papers.«arxiv-2502.17215».prop3_1_xi`, `Papers.«arxiv-2502.17215».prop3_1_psiStar_paper`,
  `Papers.«arxiv-2502.17215».prop3_1_lowerIntegral`,
  `Papers.«arxiv-2502.17215».frechetLower_bivariate_integral_eq`,
  `Papers.«arxiv-2502.17215».frechetUpper_bivariate_integral_eq`,
  `Papers.«arxiv-2502.17215».prop3_1_counterexample`,
  `Papers.«arxiv-2502.17215».prop3_1_repaired_of_one_lt`,
  `Papers.«arxiv-2502.17215».prop3_1_repaired_of_lt_one`.

## Source correspondence

* Section 3 (`eq2.1`–`eq2.3`, `eq1.25`): `ccri`, `ccre`, `cci`, `ccri_eq_of_map_eval_eq`,
  `ccri_self_eq_ccre`, `ccre_nonneg_of_one_lt`, `ccre_pos_of_one_lt`, `ccre_neg_of_lt_one`,
  `ccre_nonpos_of_lt_one`.
* Example 3.1 (`eq3.4*`, `eq3.5*`): `amhCopula`, `ccri_fgm_amh_exp_eq`, `cci_fgm_amh_exp_eq`,
  `exists_measure_sklarCopula_expMeasure`.
* Proposition 3.1 (`eq3.6*`): `prop3_1_counterexample`, `prop3_1_repaired_of_one_lt`,
  `prop3_1_repaired_of_lt_one`.

## Formalization notes

* **Proposition 3.1 (`eq3.6*`)**: the compiled source swaps `ξ(γ, α, β)` (which actually equals
  the upper-bound integral over `min(u, v)`) and `ψ*(γ, α, β)` (the lower-bound integral over
  `max(u + v - 1, 0)`), omits `+ B((γ - 1)α + 1, (γ - 1)β + 3) / (((γ - 1)β + 1)((γ - 1)β + 2))`
  from the `max(u + v - 1, 0)` integral, and requires the domain condition `(γ - 1)α > -1` and
  `(γ - 1)β > -1` for the closed-form Beta/rational expressions when `γ < 1`. Witnessed in
  `prop3_1_counterexample` and repaired in `prop3_1_repaired_of_one_lt` and
  `prop3_1_repaired_of_lt_one`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2502_17215

/-! ### 1. Multivariate Cumulative Copula Rényi Inaccuracy, Entropy, and CCI -/

/-- Multivariate cumulative copula Rényi inaccuracy (`CCRI`) between `d`-dimensional
probability measures `μ` and `ν`. -/
@[nolint defsWithUnderscore]
def ccri {d : ℕ} (γ : ℝ) (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] : ℝ :=
  cubeRenyiInaccuracy γ (multivariateSklarCopula μ)
    (fun u ↦ multivariateSklarCopula ν
      (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i))))

theorem ccri_def {d : ℕ} (γ : ℝ) (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] :
    ccri γ μ ν = cubeRenyiInaccuracy γ (multivariateSklarCopula μ)
      (fun u ↦ multivariateSklarCopula ν
        (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)))) := (rfl)

/-- Multivariate cumulative copula Rényi entropy (`CCRE`). -/
@[nolint defsWithUnderscore]
def ccre {d : ℕ} (γ : ℝ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] : ℝ :=
  cubeRenyiInaccuracy γ (multivariateSklarCopula μ) (multivariateSklarCopula μ)

theorem ccre_def {d : ℕ} (γ : ℝ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    ccre γ μ = cubeRenyiInaccuracy γ (multivariateSklarCopula μ) (multivariateSklarCopula μ) :=
  (rfl)

/-- Multivariate cumulative copula Kerridge inaccuracy (`CCI`). -/
@[nolint defsWithUnderscore]
def cci {d : ℕ} (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] : ℝ :=
  cubeKerridgeInaccuracy (multivariateSklarCopula μ)
    (fun u ↦ multivariateSklarCopula ν
      (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i))))

theorem cci_def {d : ℕ} (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] :
    cci μ ν = cubeKerridgeInaccuracy (multivariateSklarCopula μ)
      (fun u ↦ multivariateSklarCopula ν
        (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)))) := (rfl)

/-- When `μ` and `ν` have identical univariate marginals, `ccri γ μ ν` reduces to the copula-only
Rényi inaccuracy `cubeRenyiInaccuracy γ (multivariateSklarCopula μ) (multivariateSklarCopula ν)`. -/
theorem ccri_eq_of_map_eval_eq {d : ℕ} (γ : ℝ) {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i)) :
    ccri γ μ ν = cubeRenyiInaccuracy γ (multivariateSklarCopula μ) (multivariateSklarCopula ν) := by
  rw [ccri_def, cubeRenyiInaccuracy_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def,
    cubeRenyiIntegral_def]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_pi_unitInterval (d := d)] with u hu
  have harg : (fun i : Fin d ↦
      cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i))) = u := by
    ext i
    rw [← hmarg i]
    have _ : IsProbabilityMeasure (μ.map (fun y : Fin d → ℝ ↦ y i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    rw [coe_cdfUnit, Measure.cdf_quantile_of_noAtoms _ (hu i).1 (hu i).2]
  rw [harg]

/-- Identical-law specialization: `CCRI_γ(μ, μ) = CCRE_γ(μ)`. -/
theorem ccri_self_eq_ccre {d : ℕ} (γ : ℝ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    ccri γ μ μ = ccre γ μ :=
  ccri_eq_of_map_eval_eq γ fun _ ↦ rfl

/-- Measurability of the coordinatewise quantile-CDF bridge `u ↦ (G_i(F_i⁻¹(u_i)))_i`. -/
theorem measurable_cdfUnit_quantile {d : ℕ} (μ ν : Measure (Fin d → ℝ)) :
    Measurable (fun u : Fin d → unitInterval ↦
      fun i : Fin d ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i))) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hcdf_meas : Measurable (cdf (ν.map (fun y : Fin d → ℝ ↦ y i))) :=
    (monotone_cdf _).measurable
  have hq_meas :
      Measurable (fun u : unitInterval ↦ (μ.map (fun y : Fin d → ℝ ↦ y i)).quantile u) :=
    (Measure.measurable_quantile _).comp measurable_subtype_coe
  have hfn : (fun u : Fin d → unitInterval ↦ cdfUnit (ν.map fun y ↦ y i)
      ((μ.map fun y ↦ y i).quantile (u i))) =
      fun u : Fin d → unitInterval ↦
        ⟨cdf (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)),
          cdf_nonneg _ _, cdf_le_one _ _⟩ :=
    funext fun u ↦ cdfUnit_def _ _
  rw [hfn]
  exact Measurable.subtype_mk
    (hcdf_meas.comp (hq_meas.comp (measurable_pi_apply (X := fun _ : Fin d ↦ unitInterval) i)))

theorem measurable_sklar_quantile {d : ℕ} (μ ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure ν] [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] :
    Measurable (fun u : Fin d → unitInterval ↦ multivariateSklarCopula ν
      (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)))) :=
  (multivariateSklarCopula ν).continuous.measurable.comp (measurable_cdfUnit_quantile μ ν)

/-- Unconditional integrability of the `CCRI` integrand whenever `1 < γ`. -/
theorem integrable_ccri_of_one_lt {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] :
    Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula μ u *
        multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume :=
  integrable_mul_rpow_of_one_lt hγ
    (multivariateSklarCopula μ).continuous.measurable.aemeasurable
    (measurable_sklar_quantile μ ν).aemeasurable
    (ae_of_all _ fun _ ↦ by rw [multivariateSklarCopula_apply]; exact ⟨measureReal_nonneg,
      measureReal_le_one⟩)
    (ae_of_all _ fun _ ↦ by rw [multivariateSklarCopula_apply]; exact ⟨measureReal_nonneg,
      measureReal_le_one⟩)

/-- Every PRHR exponent `β` relating a CDF `cdf ρ` to an atomless probability CDF `cdf μ` is
strictly positive. -/
theorem pos_of_cdf_eq_rpow {μ ρ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {β : ℝ} (h : ∀ t : ℝ, cdf ρ t = cdf μ t ^ β) : 0 < β := by
  by_contra hle
  rcases lt_or_eq_of_le (not_lt.mp hle) with hneg | rfl
  · have hhalf : cdf μ (μ.quantile (1 / 2 : ℝ)) = 1 / 2 :=
      Measure.cdf_quantile_of_noAtoms μ (by norm_num) (by norm_num)
    have hgt : 1 < cdf ρ (μ.quantile (1 / 2 : ℝ)) := by
      rw [h, hhalf]
      exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num) hneg
    linarith [cdf_le_one ρ (μ.quantile (1 / 2 : ℝ))]
  · have hconst : ⇑(cdf ρ) = fun _ ↦ (1 : ℝ) := funext fun t ↦ by rw [h t, Real.rpow_zero]
    have ht0 : Tendsto (cdf ρ) atBot (𝓝 0) := tendsto_cdf_atBot ρ
    rw [hconst] at ht0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht0)

/-- Every non-degenerate sub-cube `[a, b]^d ⊆ [0, 1]^d` (`0 ≤ a < b ≤ 1`) has strictly positive
product Lebesgue measure. -/
theorem pos_volume_pi_Icc_of_lt {d : ℕ} {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hb1 : b ≤ 1) :
    0 < (volume : Measure (Fin d → unitInterval))
      (Set.univ.pi fun _ : Fin d ↦
        Set.Icc (⟨a, ⟨ha0, hab.le.trans hb1⟩⟩ : unitInterval)
          (⟨b, ⟨ha0.trans hab.le, hb1⟩⟩ : unitInterval)) := by
  have hvol : (volume : Measure (Fin d → unitInterval)) = Measure.pi (fun _ : Fin d ↦ volume) := rfl
  rw [hvol, Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro _ _
  rw [unitInterval.volume_Icc]
  simp [hab]

private lemma frechetLowerFun_pos_on_high_cube {d : ℕ} [NeZero d] (u : Fin d → unitInterval)
    (hu : ∀ i, 1 - 1 / (2 * (d : ℝ)) ≤ (u i : ℝ)) :
    0 < frechetLowerFun d u := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [frechetLowerFun_def, lt_max_iff]
  left
  have hsum : (d : ℝ) - 1 / 2 ≤ ∑ i : Fin d, (u i : ℝ) := by
    calc (d : ℝ) - 1 / 2 = ∑ _i : Fin d, (1 - 1 / (2 * (d : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hd.ne']
      _ ≤ ∑ i : Fin d, (u i : ℝ) := Finset.sum_le_sum fun i _ ↦ hu i
  linarith

private lemma copula_pos_on_high_cube {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (u : Fin d → unitInterval) (hu : ∀ i, 1 - 1 / (2 * (d : ℝ)) ≤ (u i : ℝ)) :
    0 < C u :=
  (frechetLowerFun_pos_on_high_cube u hu).trans_le (C.frechetLowerFun_le u)

private lemma ccri_cube_integral_pos_of_copula {d : ℕ} [NeZero d] (γ : ℝ)
    (C₁ C₂ : MultivariateCopula d)
    (hint : Integrable (fun u : Fin d → unitInterval ↦ C₁ u * C₂ u ^ (γ - 1)) volume) :
    0 < cubeRenyiIntegral γ C₁ C₂ := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let a : ℝ := 1 - 1 / (2 * (d : ℝ))
  have ha0 : 0 ≤ a := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
    simp only [a, sub_nonneg, div_le_one (by linarith : (0 : ℝ) < 2 * d)]; linarith
  have ha1 : a < 1 := by simp only [a, sub_lt_self_iff]; positivity
  refine cubeRenyiIntegral_pos_of_mem_set γ hint (ae_of_all _ fun u ↦ C₁.nonneg u)
    (ae_of_all _ fun u ↦ C₂.nonneg u) (pos_volume_pi_Icc_of_lt ha0 ha1 le_rfl)
    fun u hu ↦ ?_
  have hu' : ∀ i, a ≤ (u i : ℝ) := fun i ↦ (hu i trivial).1
  exact ⟨copula_pos_on_high_cube C₁ u hu', copula_pos_on_high_cube C₂ u hu'⟩

/-- Under PRHR marginals `H_i = F_i^{β_i}`, the `CCRI` inner integral is strictly positive whenever
integrable. -/
theorem cubeRenyiIntegral_ccri_pos_of_cdf_rpow {d : ℕ} (γ : ℝ) {β : Fin d → ℝ}
    (μ ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hH : ∀ (i : Fin d) (t : ℝ), cdf (ρ.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ β i)
    (hint : Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula μ u *
        multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume) :
    0 < cubeRenyiIntegral γ (multivariateSklarCopula μ)
      (fun u ↦ multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i)))) := by
  cases d with
  | zero =>
    have h1 : ∀ (ν : Measure (Fin 0 → ℝ)) [IsProbabilityMeasure ν]
        [∀ i : Fin 0, NullSingletonClass (ν.map (fun x ↦ x i))] (u : Fin 0 → unitInterval),
        multivariateSklarCopula ν u = 1 := fun ν _ _ u ↦ by
      simp [multivariateSklarCopula_apply, Measure.real]
    rw [cubeRenyiIntegral_def]
    simp [h1, Measure.real]
  | succ n =>
    have hβ_pos (i : Fin (n + 1)) : 0 < β i := by
      have _ : IsProbabilityMeasure (μ.map (fun y : Fin (n + 1) → ℝ ↦ y i)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr
          inferInstance
      have _ : IsProbabilityMeasure (ρ.map (fun y : Fin (n + 1) → ℝ ↦ y i)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr
          inferInstance
      exact pos_of_cdf_eq_rpow (hH i)
    let c : ℝ := 1 - 1 / (2 * ((n + 1 : ℕ) : ℝ))
    have hc0 : 0 < c := by
      have hd1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      simp only [c, sub_pos, div_lt_one (by linarith : (0 : ℝ) < 2 * (n + 1 : ℕ))]; linarith
    have hc1 : c < 1 := by simp only [c, sub_lt_self_iff]; positivity
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦ max 1 (β i)
    have hB1 : 1 ≤ B := le_trans (le_max_left 1 (β 0))
      (Finset.le_sup' (fun i : Fin (n + 1) ↦ max 1 (β i)) (Finset.mem_univ 0))
    have hB0 : 0 < B := zero_lt_one.trans_le hB1
    let a : ℝ := c ^ B⁻¹
    let b : ℝ := (1 + a) / 2
    have ha0 : 0 < a := Real.rpow_pos_of_pos hc0 _
    have ha1 : a < 1 := Real.rpow_lt_one hc0.le hc1 (inv_pos.mpr hB0)
    have hab : a < b := by dsimp [b]; linarith
    have hb1 : b < 1 := by dsimp [b]; linarith
    refine cubeRenyiIntegral_pos_of_mem_set γ hint
      (ae_of_all _ fun u ↦ (multivariateSklarCopula μ).nonneg u)
      (ae_of_all _ fun _ ↦ (multivariateSklarCopula ρ).nonneg _)
      (pos_volume_pi_Icc_of_lt ha0.le hab hb1.le) fun u hu ↦ ?_
    have hca : c ≤ a := by
      calc c = (c ^ B⁻¹) ^ B := (Real.rpow_inv_rpow hc0.le hB0.ne').symm
        _ ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le hB1
        _ = a := Real.rpow_one a
    have hu_ge_c : ∀ i, c ≤ (u i : ℝ) := fun i ↦ hca.trans (hu i trivial).1
    refine ⟨copula_pos_on_high_cube (multivariateSklarCopula μ) u hu_ge_c,
      copula_pos_on_high_cube (multivariateSklarCopula ρ) _ fun i ↦ ?_⟩
    have hua : a ≤ (u i : ℝ) := (hu i trivial).1
    have hub : (u i : ℝ) ≤ b := (hu i trivial).2
    have hu_in : (u i : ℝ) ∈ Set.Ioo 0 1 := ⟨ha0.trans_le hua, hub.trans_lt hb1⟩
    have _ : IsProbabilityMeasure (μ.map (fun y : Fin (n + 1) → ℝ ↦ y i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    rw [coe_cdfUnit, hH i, Measure.cdf_quantile_of_noAtoms _ hu_in.1 hu_in.2]
    have hβ_le_B : β i ≤ B := le_trans (le_max_right 1 (β i))
      (Finset.le_sup' (fun j : Fin (n + 1) ↦ max 1 (β j)) (Finset.mem_univ i))
    calc c = a ^ B := by dsimp [a]; exact (Real.rpow_inv_rpow hc0.le hB0.ne').symm
      _ ≤ (u i : ℝ) ^ B := Real.rpow_le_rpow ha0.le hua hB0.le
      _ ≤ (u i : ℝ) ^ β i := Real.rpow_le_rpow_of_exponent_ge hu_in.1 hu_in.2.le hβ_le_B

/-- Under identical univariate marginals, the `CCRI` inner integral is strictly positive whenever
integrable. -/
theorem cubeRenyiIntegral_ccri_pos_of_map_eval_eq {d : ℕ} (γ : ℝ)
    {μ ρ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ρ.map (fun x ↦ x i))
    (hint : Integrable (fun u : Fin d → unitInterval ↦
      multivariateSklarCopula μ u *
        multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume) :
    0 < cubeRenyiIntegral γ (multivariateSklarCopula μ)
      (fun u ↦ multivariateSklarCopula ρ (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i)))) :=
  cubeRenyiIntegral_ccri_pos_of_cdf_rpow γ (β := fun _ ↦ 1) μ ρ
    (fun i t ↦ by rw [← hmarg i, Real.rpow_one]) hint

private lemma mul_rpow_sub_one_eq_rpow {γ x : ℝ} (hγ0 : 0 < γ) (hx : 0 ≤ x) :
    x * x ^ (γ - 1) = x ^ γ := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [zero_mul, Real.zero_rpow hγ0.ne']
  · calc x * x ^ (γ - 1) = x ^ (1 : ℝ) * x ^ (γ - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (γ - 1)) := (Real.rpow_add hpos _ _).symm
      _ = x ^ γ := by ring_nf

/-- Unconditional integrability of `u ↦ C u * C u ^ (γ - 1)` on `[0, 1]^d` for every copula `C`
(`d ≥ 1`) and `0 < γ`. -/
theorem integrable_copula_self_mul_rpow_of_pos {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 < γ)
    (C : MultivariateCopula d) :
    Integrable (fun u : Fin d → unitInterval ↦ C u * C u ^ (γ - 1)) volume := by
  have heq : (fun u : Fin d → unitInterval ↦ C u * C u ^ (γ - 1)) = fun u ↦ C u ^ γ :=
    funext fun u ↦ mul_rpow_sub_one_eq_rpow hγ0 (C.nonneg u)
  rw [heq]
  refine Integrable.of_bound
    (C.continuous.rpow_const fun _ ↦ Or.inr hγ0.le).aestronglyMeasurable 1 (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (C.nonneg u) _)]
  exact Real.rpow_le_one (C.nonneg u) (C.le_one u) hγ0.le

/-- For every `d`-copula `C` (`d ≥ 1`) and `0 < γ`, `cubeRenyiIntegral γ C C ∈ (0, 1)`. -/
theorem cubeRenyiIntegral_copula_self_mem_Ioo {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 < γ)
    (C : MultivariateCopula d) :
    0 < cubeRenyiIntegral γ C C ∧ cubeRenyiIntegral γ C C < 1 := by
  have hint := integrable_copula_self_mul_rpow_of_pos hγ0 C
  refine ⟨ccri_cube_integral_pos_of_copula γ C C hint, ?_⟩
  have hdiff_pos : 0 < ∫ u : Fin d → unitInterval, (1 - C u * C u ^ (γ - 1)) := by
    have hnn : ∀ u : Fin d → unitInterval, 0 ≤ 1 - C u * C u ^ (γ - 1) := fun u ↦ by
      rw [mul_rpow_sub_one_eq_rpow hγ0 (C.nonneg u)]
      exact sub_nonneg.mpr (Real.rpow_le_one (C.nonneg u) (C.le_one u) hγ0.le)
    have hhalf_lt : 0 < (volume : Measure (Fin d → unitInterval))
        (Set.univ.pi fun _ : Fin d ↦
          Set.Iic (⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ : unitInterval)) := by
      have hvol : (volume : Measure (Fin d → unitInterval)) =
          Measure.pi (fun _ : Fin d ↦ volume) := rfl
      rw [hvol, Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro _ _; rw [unitInterval.volume_Iic]; simp
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnn) ((integrable_const 1).sub hint)]
    refine hhalf_lt.trans_le (measure_mono fun u hu ↦ ?_)
    have hCu : C u ≤ 1 / 2 :=
      (C.le_frechetUpper u).trans (by
        rw [MultivariateCopula.frechetUpper_apply]
        exact (Finset.inf'_le _ (Finset.mem_univ ⟨0, NeZero.pos d⟩)).trans (hu _ trivial))
    rw [Function.mem_support, mul_rpow_sub_one_eq_rpow hγ0 (C.nonneg u)]
    exact (sub_pos.mpr (Real.rpow_lt_one (C.nonneg u) (hCu.trans_lt (by norm_num)) hγ0)).ne'
  rw [integral_sub (integrable_const 1) hint, integral_const] at hdiff_pos
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
    sub_pos] at hdiff_pos
  rwa [cubeRenyiIntegral_def]

/-- Strict positivity of `CCRE_γ(μ)` for `γ > 1` and `d ≥ 1`. -/
theorem ccre_pos_of_one_lt {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 1 < γ)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    0 < ccre γ μ := by
  obtain ⟨hpos, hlt1⟩ :=
    cubeRenyiIntegral_copula_self_mem_Ioo (zero_lt_one.trans hγ) (multivariateSklarCopula μ)
  rw [ccre_def, cubeRenyiInaccuracy_def]
  exact mul_pos_of_neg_of_neg (renyiFactor_neg_of_one_lt hγ) (Real.log_neg hpos hlt1)

/-- Nonnegativity of `CCRE_γ(μ)` for `γ > 1` and `d ≥ 1`. -/
theorem ccre_nonneg_of_one_lt {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 1 < γ)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    0 ≤ ccre γ μ :=
  (ccre_pos_of_one_lt hγ μ).le

/-- Strict negativity of `CCRE_γ(μ)` for `0 < γ < 1` and `d ≥ 1`. -/
theorem ccre_neg_of_lt_one {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    ccre γ μ < 0 := by
  obtain ⟨hpos, hlt1⟩ :=
    cubeRenyiIntegral_copula_self_mem_Ioo hγ0 (multivariateSklarCopula μ)
  rw [ccre_def, cubeRenyiInaccuracy_def]
  exact mul_neg_of_pos_of_neg (renyiFactor_pos_of_lt_one hγ1) (Real.log_neg hpos hlt1)

/-- Nonpositivity of `CCRE_γ(μ)` for `0 < γ < 1` and `d ≥ 1`. -/
theorem ccre_nonpos_of_lt_one {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    ccre γ μ ≤ 0 :=
  (ccre_neg_of_lt_one hγ0 hγ1 μ).le

/-! ### 2. Example 3.1: FGM and Ali–Mikhail–Haq Copulas with Exponential Marginals -/

/-- The **Ali–Mikhail–Haq (`AMH`) copula** with positive-denomination parameter convention
`C^{AMH}_α(u, v) = u v / (1 - α (1 - u)(1 - v))` for `α ∈ [-1, 1]`. -/
@[nolint defsWithUnderscore]
def amhCopula (α : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) : MultivariateCopula 2 :=
  MultivariateCopula.equivBivariate.symm
    (Copula.aliMikhailHaq (-α) ⟨by linarith [hα.2], by linarith [hα.1]⟩)

theorem amhCopula_def (α : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    amhCopula α hα = MultivariateCopula.equivBivariate.symm
      (Copula.aliMikhailHaq (-α) ⟨by linarith [hα.2], by linarith [hα.1]⟩) := (rfl)

theorem amhCopula_apply (α : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) (u : Fin 2 → unitInterval) :
    amhCopula α hα u =
      ((u 0 : ℝ) * u 1) / (1 - α * (1 - (u 0 : ℝ)) * (1 - (u 1 : ℝ))) := by
  rw [amhCopula, MultivariateCopula.equivBivariate_symm_apply]
  exact (Copula.aliMikhailHaq_apply (-α) _ (u 0) (u 1)).trans (by ring)

/-- Linear lower bound `min lam 1 * u ≤ 1 - (1 - u) ^ lam` on `[0, 1]` for `0 < lam`. -/
theorem one_sub_rpow_ge_min_mul {lam u : ℝ} (hlam : 0 < lam) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    min lam 1 * u ≤ 1 - (1 - u) ^ lam := by
  have h1u0 : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have h1u1 : 1 - u ≤ 1 := sub_le_self 1 hu0
  rcases le_total lam 1 with hle | hge
  · rw [min_eq_left hle]
    have hgm := Real.geom_mean_le_arith_mean2_weighted hlam.le (sub_nonneg.mpr hle) h1u0
      zero_le_one (add_sub_cancel lam 1)
    rw [Real.one_rpow, mul_one] at hgm
    linarith
  · rw [min_eq_right hge]
    have hrpow : (1 - u) ^ lam ≤ 1 - u := Real.rpow_le_self_of_le_one h1u0 h1u1 hge
    linarith

/-- Elementary bound `-t * Real.log t ≤ 1` for `0 < t`. -/
theorem neg_mul_log_le_one {t : ℝ} (ht0 : 0 < t) : -t * Real.log t ≤ 1 := by
  have hlog : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
  rw [Real.log_inv] at hlog
  have hmul : t * (-Real.log t) ≤ t * (t⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog ht0.le
  rw [mul_sub, mul_inv_cancel₀ ht0.ne', mul_one] at hmul
  linarith

private lemma fgm_amh_exp_pointwise_bounds {θ α lam₁ lam₂ u v : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    let c : ℝ := min lam₁ 1 * min lam₂ 1 / 2
    let F : ℝ := u * v * (1 + θ * (1 - u) * (1 - v))
    let A : ℝ := ((1 - (1 - u) ^ lam₁) * (1 - (1 - v) ^ lam₂)) /
      (1 - α * (1 - u) ^ lam₁ * (1 - v) ^ lam₂)
    0 < c ∧ 0 ≤ F ∧ F ≤ 2 * (u * v) ∧ c * (u * v) ≤ A ∧ A ≤ 1 := by
  intro c F A
  have hc₁ : 0 < min lam₁ 1 := lt_min hlam₁ zero_lt_one
  have hc₂ : 0 < min lam₂ 1 := lt_min hlam₂ zero_lt_one
  have hc_pos : 0 < c := div_pos (mul_pos hc₁ hc₂) two_pos
  have hw_nn : 0 ≤ (1 - u) * (1 - v) :=
    mul_nonneg (sub_nonneg.mpr hu.2.le) (sub_nonneg.mpr hv.2.le)
  have hw_le1 : (1 - u) * (1 - v) ≤ 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
  have hθw_ge : -((1 - u) * (1 - v)) ≤ θ * (1 - u) * (1 - v) := by
    have h := mul_le_mul_of_nonneg_right hθ.1 hw_nn; linarith
  have hθw_le : θ * (1 - u) * (1 - v) ≤ (1 - u) * (1 - v) := by
    have h := mul_le_mul_of_nonneg_right hθ.2 hw_nn; linarith
  have hF0 : 0 ≤ F := mul_nonneg (mul_nonneg hu.1.le hv.1.le) (by linarith)
  have hF2 : F ≤ 2 * (u * v) :=
    (mul_le_mul_of_nonneg_left (by linarith : 1 + θ * (1 - u) * (1 - v) ≤ 2)
      (mul_nonneg hu.1.le hv.1.le)).trans_eq (mul_comm _ _)
  have ha_ge : min lam₁ 1 * u ≤ 1 - (1 - u) ^ lam₁ :=
    one_sub_rpow_ge_min_mul hlam₁ hu.1.le hu.2.le
  have hb_ge : min lam₂ 1 * v ≤ 1 - (1 - v) ^ lam₂ :=
    one_sub_rpow_ge_min_mul hlam₂ hv.1.le hv.2.le
  have ha_pos : 0 < 1 - (1 - u) ^ lam₁ := (mul_pos hc₁ hu.1).trans_le ha_ge
  have hb_pos : 0 < 1 - (1 - v) ^ lam₂ := (mul_pos hc₂ hv.1).trans_le hb_ge
  have ha_le1 : 1 - (1 - u) ^ lam₁ ≤ 1 :=
    sub_le_self 1 (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
  have hb_le1 : 1 - (1 - v) ^ lam₂ ≤ 1 :=
    sub_le_self 1 (Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) _)
  let pt : Fin 2 → unitInterval :=
    ![⟨1 - (1 - u) ^ lam₁, ha_pos.le, ha_le1⟩, ⟨1 - (1 - v) ^ lam₂, hb_pos.le, hb_le1⟩]
  have hA_eq : A = amhCopula α hα pt := by
    rw [amhCopula_apply]
    simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, sub_sub_cancel]; rfl
  have hA_le1 : A ≤ 1 := hA_eq ▸ (amhCopula α hα).le_one pt
  have hz_pos : 0 < (1 - u) ^ lam₁ * (1 - v) ^ lam₂ :=
    mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _) (Real.rpow_pos_of_pos (sub_pos.mpr hv.2) _)
  have hz_lt1 : (1 - u) ^ lam₁ * (1 - v) ^ lam₂ < 1 := by
    have h1 := Real.rpow_lt_one (sub_nonneg.mpr hu.2.le) (sub_lt_self 1 hu.1) hlam₁
    have h2 := Real.rpow_lt_one (sub_nonneg.mpr hv.2.le) (sub_lt_self 1 hv.1) hlam₂
    nlinarith [Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) lam₁,
      Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) lam₂]
  have hd_pos : 0 < 1 - α * (1 - u) ^ lam₁ * (1 - v) ^ lam₂ := by
    have h := mul_le_mul_of_nonneg_right hα.2 hz_pos.le; linarith
  have hd_le2 : 1 - α * (1 - u) ^ lam₁ * (1 - v) ^ lam₂ ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hα.1 hz_pos.le; linarith
  have hnum_ge : (min lam₁ 1 * u) * (min lam₂ 1 * v) ≤
      (1 - (1 - u) ^ lam₁) * (1 - (1 - v) ^ lam₂) :=
    mul_le_mul ha_ge hb_ge (mul_nonneg hc₂.le hv.1.le) ha_pos.le
  have hA_ge : c * (u * v) ≤ A := by
    calc c * (u * v) = ((min lam₁ 1 * u) * (min lam₂ 1 * v)) / 2 := by dsimp only [c]; ring
      _ ≤ ((1 - (1 - u) ^ lam₁) * (1 - (1 - v) ^ lam₂)) / 2 :=
        div_le_div_of_nonneg_right hnum_ge zero_le_two
      _ ≤ A := div_le_div_of_nonneg_left (mul_nonneg ha_pos.le hb_pos.le) hd_pos hd_le2
  exact ⟨hc_pos, hF0, hF2, hA_ge, hA_le1⟩

/-- Explicit double-integral evaluation of `CCRI_γ(μ, ν)` (`0 < γ`) when `μ` has bivariate FGM
copula `θ ∈ [-1, 1]` with `Exp(1)` marginals and `ν` has AMH copula `α ∈ [-1, 1]` with
`Exp(λ₁), Exp(λ₂)` marginals (`λ₁, λ₂ > 0`). -/
theorem ccri_fgm_amh_exp_eq {γ θ α lam₁ lam₂ : ℝ} (hγ : 0 < γ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hCμ : multivariateSklarCopula μ = MultivariateCopula.fgm θ hθ)
    (hCν : multivariateSklarCopula ν = amhCopula α hα)
    (hF₀ : μ.map (fun x ↦ x 0) = expMeasure 1) (hF₁ : μ.map (fun x ↦ x 1) = expMeasure 1)
    (hG₀ : ν.map (fun x ↦ x 0) = expMeasure lam₁) (hG₁ : ν.map (fun x ↦ x 1) = expMeasure lam₂) :
    ccri γ μ ν = renyiFactor γ * Real.log (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (u * v * (1 + θ * (1 - u) * (1 - v))) *
        (((1 - (1 - u) ^ lam₁) * (1 - (1 - v) ^ lam₂)) /
          (1 - α * (1 - u) ^ lam₁ * (1 - v) ^ lam₂)) ^ (γ - 1)) := by
  let g : ℝ → ℝ → ℝ := fun u v ↦
    (u * v * (1 + θ * (1 - u) * (1 - v))) *
      (((1 - (1 - u) ^ lam₁) * (1 - (1 - v) ^ lam₂)) /
        (1 - α * (1 - u) ^ lam₁ * (1 - v) ^ lam₂)) ^ (γ - 1)
  rw [ccri_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def, hCμ, hCν]
  congr 2
  have hcongr : (fun p : Fin 2 → unitInterval ↦
      MultivariateCopula.fgm θ hθ p *
        amhCopula α hα (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (p i))) ^ (γ - 1)) =ᵐ[volume]
      (fun p : Fin 2 → unitInterval ↦ g (p 0) (p 1)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with p hp
    have hq₀ : (cdfUnit (ν.map fun y ↦ y 0) ((μ.map fun y ↦ y 0).quantile (p 0)) : ℝ) =
        1 - (1 - (p 0 : ℝ)) ^ lam₁ := by
      rw [hG₀, hF₀]; exact cdfUnit_expMeasure_quantile_one hlam₁ (hp 0)
    have hq₁ : (cdfUnit (ν.map fun y ↦ y 1) ((μ.map fun y ↦ y 1).quantile (p 1)) : ℝ) =
        1 - (1 - (p 1 : ℝ)) ^ lam₂ := by
      rw [hG₁, hF₁]; exact cdfUnit_expMeasure_quantile_one hlam₂ (hp 1)
    rw [MultivariateCopula.fgm_apply, amhCopula_apply, hq₀, hq₁]
    simp only [Fin.prod_univ_two, g]
    have hs₀ : 1 - (1 - (1 - (p 0 : ℝ)) ^ lam₁) = (1 - (p 0 : ℝ)) ^ lam₁ := by ring
    have hs₁ : 1 - (1 - (1 - (p 1 : ℝ)) ^ lam₂) = (1 - (p 1 : ℝ)) ^ lam₂ := by ring
    rw [hs₀, hs₁]; ring_nf
  have hΦ_meas : AEStronglyMeasurable (fun p : Fin 2 → unitInterval ↦
      MultivariateCopula.fgm θ hθ p *
        amhCopula α hα (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (p i))) ^ (γ - 1)) volume :=
    ((MultivariateCopula.fgm θ hθ).continuous.measurable.mul
      (((amhCopula α hα).continuous.measurable.comp
        (measurable_cdfUnit_quantile μ ν)).pow_const _)).aestronglyMeasurable
  let c : ℝ := min lam₁ 1 * min lam₂ 1 / 2
  have hint_g : Integrable (fun p : Fin 2 → unitInterval ↦ g (p 0) (p 1)) volume := by
    refine Integrable.of_bound (hΦ_meas.congr hcongr) (max 2 (2 * c ^ (γ - 1))) ?_
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with p hp
    obtain ⟨hc_pos, hF0, hF2, hA_ge, hA_le1⟩ :=
      fgm_amh_exp_pointwise_bounds hθ hα hlam₁ hlam₂ (hp 0) (hp 1)
    have huv_pos : 0 < (p 0 : ℝ) * p 1 := mul_pos (hp 0).1 (hp 1).1
    have huv_le1 : (p 0 : ℝ) * p 1 ≤ 1 := by
      nlinarith [(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2]
    have hcuv_pos : 0 < c * ((p 0 : ℝ) * p 1) := mul_pos hc_pos huv_pos
    have hA_pos : 0 < (((1 - (1 - (p 0 : ℝ)) ^ lam₁) * (1 - (1 - (p 1 : ℝ)) ^ lam₂)) /
        (1 - α * (1 - (p 0 : ℝ)) ^ lam₁ * (1 - (p 1 : ℝ)) ^ lam₂)) := hcuv_pos.trans_le hA_ge
    rw [Real.norm_of_nonneg (mul_nonneg hF0 (Real.rpow_nonneg hA_pos.le _))]
    rcases le_or_gt 1 γ with hγ1 | hγ1
    · have hrp : (((1 - (1 - (p 0 : ℝ)) ^ lam₁) * (1 - (1 - (p 1 : ℝ)) ^ lam₂)) /
          (1 - α * (1 - (p 0 : ℝ)) ^ lam₁ * (1 - (p 1 : ℝ)) ^ lam₂)) ^ (γ - 1) ≤ 1 :=
        Real.rpow_le_one hA_pos.le hA_le1 (sub_nonneg.mpr hγ1)
      have hle2 : g (p 0) (p 1) ≤ 2 :=
        (mul_le_of_le_one_right hF0 hrp).trans (hF2.trans (by linarith))
      exact hle2.trans (le_max_left _ _)
    · have hrp : (((1 - (1 - (p 0 : ℝ)) ^ lam₁) * (1 - (1 - (p 1 : ℝ)) ^ lam₂)) /
          (1 - α * (1 - (p 0 : ℝ)) ^ lam₁ * (1 - (p 1 : ℝ)) ^ lam₂)) ^ (γ - 1) ≤
          c ^ (γ - 1) * ((p 0 : ℝ) * p 1) ^ (γ - 1) :=
        (Real.rpow_le_rpow_of_nonpos hcuv_pos hA_ge (sub_nonpos.mpr hγ1.le)).trans_eq
          (Real.mul_rpow hc_pos.le huv_pos.le)
      have hprod : g (p 0) (p 1) ≤ 2 * c ^ (γ - 1) * ((p 0 : ℝ) * p 1) ^ γ := by
        calc g (p 0) (p 1)
            ≤ (2 * ((p 0 : ℝ) * p 1)) * (c ^ (γ - 1) * ((p 0 : ℝ) * p 1) ^ (γ - 1)) :=
              mul_le_mul hF2 hrp (Real.rpow_nonneg hA_pos.le _) (by positivity)
          _ = 2 * c ^ (γ - 1) * (((p 0 : ℝ) * p 1) ^ (1 : ℝ) * ((p 0 : ℝ) * p 1) ^ (γ - 1)) := by
              rw [Real.rpow_one]; ring
          _ = 2 * c ^ (γ - 1) * ((p 0 : ℝ) * p 1) ^ γ := by
              rw [← Real.rpow_add huv_pos]; ring_nf
      have hle_c : g (p 0) (p 1) ≤ 2 * c ^ (γ - 1) :=
        hprod.trans ((mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one huv_pos.le huv_le1 hγ.le)))
      exact hle_c.trans (le_max_right _ _)
  rw [integral_congr_ae hcongr, integral_cube_two hint_g]

/-- Explicit double-integral evaluation of `CCI(μ, ν)` when `μ` has bivariate FGM copula
`θ ∈ [-1, 1]` with `Exp(1)` marginals and `ν` has AMH copula `α ∈ [-1, 1]` with
`Exp(λ₁), Exp(λ₂)` marginals (`λ₁, λ₂ > 0`). -/
theorem cci_fgm_amh_exp_eq {θ α lam₁ lam₂ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hCμ : multivariateSklarCopula μ = MultivariateCopula.fgm θ hθ)
    (hCν : multivariateSklarCopula ν = amhCopula α hα)
    (hF₀ : μ.map (fun x ↦ x 0) = expMeasure 1) (hF₁ : μ.map (fun x ↦ x 1) = expMeasure 1)
    (hG₀ : ν.map (fun x ↦ x 0) = expMeasure lam₁) (hG₁ : ν.map (fun x ↦ x 1) = expMeasure lam₂) :
    cci μ ν = -∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (u * v * (1 + θ * (1 - u) * (1 - v))) *
        Real.log (((1 - (1 - u) ^ lam₁) * (1 - (1 - v) ^ lam₂)) /
          (1 - α * (1 - u) ^ lam₁ * (1 - v) ^ lam₂)) := by
  let g : ℝ → ℝ → ℝ := fun u v ↦
    (u * v * (1 + θ * (1 - u) * (1 - v))) *
      Real.log (((1 - (1 - u) ^ lam₁) * (1 - (1 - v) ^ lam₂)) /
        (1 - α * (1 - u) ^ lam₁ * (1 - v) ^ lam₂))
  rw [cci_def, cubeKerridgeInaccuracy_def, hCμ, hCν]
  congr 1
  have hcongr : (fun p : Fin 2 → unitInterval ↦
      MultivariateCopula.fgm θ hθ p *
        Real.log (amhCopula α hα (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (p i))))) =ᵐ[volume]
      (fun p : Fin 2 → unitInterval ↦ g (p 0) (p 1)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with p hp
    have hq₀ : (cdfUnit (ν.map fun y ↦ y 0) ((μ.map fun y ↦ y 0).quantile (p 0)) : ℝ) =
        1 - (1 - (p 0 : ℝ)) ^ lam₁ := by
      rw [hG₀, hF₀]; exact cdfUnit_expMeasure_quantile_one hlam₁ (hp 0)
    have hq₁ : (cdfUnit (ν.map fun y ↦ y 1) ((μ.map fun y ↦ y 1).quantile (p 1)) : ℝ) =
        1 - (1 - (p 1 : ℝ)) ^ lam₂ := by
      rw [hG₁, hF₁]; exact cdfUnit_expMeasure_quantile_one hlam₂ (hp 1)
    rw [MultivariateCopula.fgm_apply, amhCopula_apply, hq₀, hq₁]
    simp only [Fin.prod_univ_two, g]
    have hs₀ : 1 - (1 - (1 - (p 0 : ℝ)) ^ lam₁) = (1 - (p 0 : ℝ)) ^ lam₁ := by ring
    have hs₁ : 1 - (1 - (1 - (p 1 : ℝ)) ^ lam₂) = (1 - (p 1 : ℝ)) ^ lam₂ := by ring
    rw [hs₀, hs₁]; ring_nf
  have hΨ_meas : AEStronglyMeasurable (fun p : Fin 2 → unitInterval ↦
      MultivariateCopula.fgm θ hθ p *
        Real.log (amhCopula α hα (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (p i))))) volume :=
    ((MultivariateCopula.fgm θ hθ).continuous.measurable.mul
      (Real.measurable_log.comp ((amhCopula α hα).continuous.measurable.comp
        (measurable_cdfUnit_quantile μ ν)))).aestronglyMeasurable
  let c : ℝ := min lam₁ 1 * min lam₂ 1 / 2
  have hint_g : Integrable (fun p : Fin 2 → unitInterval ↦ g (p 0) (p 1)) volume := by
    refine Integrable.of_bound (hΨ_meas.congr hcongr) (2 * |Real.log c| + 4) ?_
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with p hp
    obtain ⟨hc_pos, hF0, hF2, hA_ge, hA_le1⟩ :=
      fgm_amh_exp_pointwise_bounds hθ hα hlam₁ hlam₂ (hp 0) (hp 1)
    have hu0 := (hp 0).1; have hu1 := (hp 0).2
    have hv0 := (hp 1).1; have hv1 := (hp 1).2
    have hcuv_pos : 0 < c * ((p 0 : ℝ) * p 1) := mul_pos hc_pos (mul_pos hu0 hv0)
    have hA_pos : 0 < (((1 - (1 - (p 0 : ℝ)) ^ lam₁) * (1 - (1 - (p 1 : ℝ)) ^ lam₂)) /
        (1 - α * (1 - (p 0 : ℝ)) ^ lam₁ * (1 - (p 1 : ℝ)) ^ lam₂)) := hcuv_pos.trans_le hA_ge
    have hlogA_le : Real.log (((1 - (1 - (p 0 : ℝ)) ^ lam₁) * (1 - (1 - (p 1 : ℝ)) ^ lam₂)) /
        (1 - α * (1 - (p 0 : ℝ)) ^ lam₁ * (1 - (p 1 : ℝ)) ^ lam₂)) ≤ 0 :=
      Real.log_nonpos hA_pos.le hA_le1
    have hlogA_ge : Real.log (c * ((p 0 : ℝ) * p 1)) ≤
        Real.log (((1 - (1 - (p 0 : ℝ)) ^ lam₁) * (1 - (1 - (p 1 : ℝ)) ^ lam₂)) /
          (1 - α * (1 - (p 0 : ℝ)) ^ lam₁ * (1 - (p 1 : ℝ)) ^ lam₂)) :=
      Real.log_le_log hcuv_pos hA_ge
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hF0, abs_of_nonpos hlogA_le]
    have hmul_le : ((p 0 : ℝ) * p 1 * (1 + θ * (1 - p 0) * (1 - p 1))) *
        (-Real.log (((1 - (1 - (p 0 : ℝ)) ^ lam₁) * (1 - (1 - (p 1 : ℝ)) ^ lam₂)) /
          (1 - α * (1 - (p 0 : ℝ)) ^ lam₁ * (1 - (p 1 : ℝ)) ^ lam₂))) ≤
        (2 * ((p 0 : ℝ) * p 1)) * (-Real.log (c * ((p 0 : ℝ) * p 1))) :=
      mul_le_mul hF2 (neg_le_neg hlogA_ge) (neg_nonneg.mpr hlogA_le) (by positivity)
    rw [Real.log_mul hc_pos.ne' (mul_pos hu0 hv0).ne', Real.log_mul hu0.ne' hv0.ne'] at hmul_le
    have hsplit : (2 * ((p 0 : ℝ) * p 1)) * (-(Real.log c + (Real.log (p 0) + Real.log (p 1)))) =
        2 * ((p 0 : ℝ) * p 1) * (-Real.log c) + 2 * (p 1 : ℝ) * (-(p 0 : ℝ) * Real.log (p 0)) +
          2 * (p 0 : ℝ) * (-(p 1 : ℝ) * Real.log (p 1)) := by ring
    rw [hsplit] at hmul_le
    have huv_le1 : (p 0 : ℝ) * p 1 ≤ 1 := by nlinarith
    have hlogc : -Real.log c ≤ |Real.log c| := neg_le_abs _
    have ht1 : 2 * ((p 0 : ℝ) * p 1) * (-Real.log c) ≤ 2 * |Real.log c| := by
      nlinarith [abs_nonneg (Real.log c)]
    have hulog0 : 0 ≤ -(p 0 : ℝ) * Real.log (p 0) := by
      nlinarith [Real.log_neg hu0 hu1]
    have hvlog0 : 0 ≤ -(p 1 : ℝ) * Real.log (p 1) := by
      nlinarith [Real.log_neg hv0 hv1]
    have ht2 : 2 * (p 1 : ℝ) * (-(p 0 : ℝ) * Real.log (p 0)) ≤ 2 := by
      nlinarith [neg_mul_log_le_one hu0]
    have ht3 : 2 * (p 0 : ℝ) * (-(p 1 : ℝ) * Real.log (p 1)) ≤ 2 := by
      nlinarith [neg_mul_log_le_one hv0]
    linarith
  rw [integral_congr_ae hcongr, integral_cube_two hint_g]

private lemma expQuantile_le_iff_of_mem_Ioo {r u x : ℝ} (hr : 0 < r) (hu : u ∈ Set.Ioo 0 1) :
    -Real.log (1 - u) / r ≤ x ↔ u ≤ 1 - Real.exp (-(r * x)) := by
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  calc -Real.log (1 - u) / r ≤ x
      ↔ -Real.log (1 - u) ≤ x * r := div_le_iff₀ hr
    _ ↔ -(r * x) ≤ Real.log (1 - u) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    _ ↔ Real.exp (-(r * x)) ≤ Real.exp (Real.log (1 - u)) := Real.exp_le_exp.symm
    _ ↔ Real.exp (-(r * x)) ≤ 1 - u := by rw [Real.exp_log hu1]
    _ ↔ u ≤ 1 - Real.exp (-(r * x)) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma map_unitUniformMeasure_expQuantile {r : ℝ} (hr : 0 < r) :
    unitUniformMeasure.map (fun u : ℝ ↦ -Real.log (1 - u) / r) = expMeasure r := by
  let φ : ℝ → ℝ := fun u ↦ -Real.log (1 - u) / r
  have hφ : Measurable φ :=
    (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.div_const r
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have _ : IsProbabilityMeasure (unitUniformMeasure.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun x ↦
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  change (unitUniformMeasure.map φ).real (Set.Iic x) = (expMeasure r).real (Set.Iic x)
  rw [map_measureReal_apply hφ measurableSet_Iic, ← cdf_eq_real, cdf_expMeasure_eq hr]
  rcases lt_or_ge x 0 with hx | hx
  · rw [ite_eq_right hx.not_ge]
    have hpre : (φ ⁻¹' Set.Iic x) ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
        Set.mem_empty_iff_false, iff_false, not_and, φ]
      intro hle hu0 hu1
      have hpos : 0 < -Real.log (1 - u) / r :=
        div_pos (neg_pos.mpr (Real.log_neg (sub_pos.mpr hu1) (sub_lt_self 1 hu0))) hr
      linarith
    rw [unitUniformMeasure_eq_Ioo, measureReal_def,
      Measure.restrict_apply (hφ measurableSet_Iic), hpre, measure_empty, ENNReal.toReal_zero]
  · rw [ite_eq_left hx]
    let w : ℝ := 1 - Real.exp (-(r * x))
    have hexp_le : Real.exp (-(r * x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hx))
    have hw0 : 0 ≤ w := sub_nonneg.mpr hexp_le
    have hw1 : w < 1 := sub_lt_self 1 (Real.exp_pos _)
    have hpre : (φ ⁻¹' Set.Iic x) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 w := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc,
        φ]
      exact ⟨fun ⟨hle, hu⟩ ↦ ⟨hu.1, (expQuantile_le_iff_of_mem_Ioo hr hu).mp hle⟩,
        fun ⟨hu0, huw⟩ ↦ ⟨(expQuantile_le_iff_of_mem_Ioo hr ⟨hu0, huw.trans_lt hw1⟩).mpr huw,
          hu0, huw.trans_lt hw1⟩⟩
    rw [unitUniformMeasure_eq_Ioo, measureReal_def,
      Measure.restrict_apply (hφ measurableSet_Iic), hpre, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal hw0]

/-- Joint realizability of any `d`-copula `C` (`d ≥ 1`) with arbitrary exponential marginals
`Exp(lam i)` (`lam i > 0`): there exists a probability measure `π` on `Fin d → ℝ` with atomless
marginals `π.map (· i) = expMeasure (lam i)` and `multivariateSklarCopula π = C`. -/
theorem exists_measure_sklarCopula_expMeasure {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) :
    ∃ (π : Measure (Fin d → ℝ)) (_ : IsProbabilityMeasure π)
      (_ : ∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))),
      multivariateSklarCopula π = C ∧ ∀ i : Fin d, π.map (fun x ↦ x i) = expMeasure (lam i) := by
  let φ : Fin d → ℝ → ℝ := fun i u ↦ -Real.log (1 - u) / lam i
  have hφ_meas : ∀ i, Measurable (φ i) := fun i ↦
    (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.div_const (lam i)
  have hΦ_meas : Measurable (fun (u : Fin d → ℝ) (i : Fin d) ↦ φ i (u i)) :=
    measurable_pi_iff.mpr fun i ↦ (hφ_meas i).comp (measurable_pi_apply i)
  let π : Measure (Fin d → ℝ) := C.measure.map (fun u i ↦ φ i (u i))
  have _ : IsProbabilityMeasure π := isProbabilityMeasure_map_pi_map C.measure hφ_meas
  have hmarg : ∀ i : Fin d, π.map (fun x ↦ x i) = expMeasure (lam i) := fun i ↦ by
    calc π.map (fun x ↦ x i)
        = C.measure.map (φ i ∘ fun u : Fin d → ℝ ↦ u i) :=
          Measure.map_map (measurable_pi_apply i) hΦ_meas
      _ = (C.measure.map (fun u : Fin d → ℝ ↦ u i)).map (φ i) :=
          (Measure.map_map (hφ_meas i) (measurable_pi_apply i)).symm
      _ = unitUniformMeasure.map (φ i) := by rw [C.map_eval_measure i]
      _ = expMeasure (lam i) := map_unitUniformMeasure_expQuantile (hlam i)
  have _ : ∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i)) := fun i ↦ by
    rw [hmarg i]; infer_instance
  refine ⟨π, inferInstance, inferInstance,
    (eq_multivariateSklarCopula_of_measureReal_Iic_eq π fun x ↦ ?_).symm, hmarg⟩
  rw [map_measureReal_apply hΦ_meas measurableSet_Iic]
  by_cases hneg : ∃ i, x i < 0
  · obtain ⟨i₀, hxi₀⟩ := hneg
    have hzero_lhs : C.measure.real ((fun u i ↦ φ i (u i)) ⁻¹' Set.Iic x) = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (t := {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1}ᶜ) ?_
        (ae_iff.mp C.ae_mem_Ioo_measure)
      intro u hu hmem
      have hpos : 0 < φ i₀ (u i₀) :=
        div_pos (neg_pos.mpr (Real.log_neg (sub_pos.mpr (hmem i₀).2)
          (sub_lt_self 1 (hmem i₀).1))) (hlam i₀)
      exact absurd (hu i₀) (by linarith)
    have hzero_rhs : C (fun i ↦ cdfUnit (π.map fun y ↦ y i) (x i)) = 0 := by
      refine C.map_eq_zero_of_apply_eq_zero (i := i₀) (Subtype.ext ?_)
      rw [coe_cdfUnit, hmarg i₀, cdf_expMeasure_eq (hlam i₀), ite_eq_right hxi₀.not_ge]; rfl
    rw [hzero_lhs, hzero_rhs]
  · have hx : ∀ i, 0 ≤ x i := fun i ↦ not_lt.mp fun hi ↦ hneg ⟨i, hi⟩
    let v : Fin d → unitInterval := fun i ↦ cdfUnit (π.map fun y ↦ y i) (x i)
    have hv_coe (i : Fin d) : (v i : ℝ) = 1 - Real.exp (-(lam i * x i)) := by
      rw [coe_cdfUnit, hmarg i, cdf_expMeasure_eq (hlam i), ite_eq_left (hx i)]
    have hae : ((fun u i ↦ φ i (u i)) ⁻¹' Set.Iic x : Set (Fin d → ℝ)) =ᵐ[C.measure]
        {u : Fin d → ℝ | ∀ i ∈ (Finset.univ : Finset (Fin d)), u i ≤ (v i : ℝ)} := by
      filter_upwards [C.ae_mem_Ioo_measure] with u hu
      change (∀ i, φ i (u i) ≤ x i) ↔
        (∀ i ∈ (Finset.univ : Finset (Fin d)), u i ≤ (v i : ℝ))
      refine ⟨fun h i _ ↦ ?_, fun h i ↦ ?_⟩
      · rw [hv_coe i]
        exact (expQuantile_le_iff_of_mem_Ioo (hlam i) (hu i)).mp (h i)
      · rw [expQuantile_le_iff_of_mem_Ioo (hlam i) (hu i), ← hv_coe i]
        exact h i (Finset.mem_univ i)
    rw [measureReal_congr hae, C.measureReal_sublevel_le Finset.univ v]
    simp [v]

/-! ### 3. Proposition 3.1: Fréchet–Hoeffding Bounds, Source Counterexample, and Sharp Repair -/

/-- Rational upper-bound Fréchet–Hoeffding integral formula `ξ(γ, α, β)`, equal to
`∫₀¹ ∫₀¹ min(u, v) (u^α v^β)^{γ - 1} dv du`. -/
@[nolint defsWithUnderscore] def prop3_1_xi (γ α β : ℝ) : ℝ :=
  ((γ - 1) * (α + β) + 4) /
    (((γ - 1) * (α + β) + 3) * ((γ - 1) * α + 2) * ((γ - 1) * β + 2))

theorem prop3_1_xi_def (γ α β : ℝ) :
    prop3_1_xi γ α β = ((γ - 1) * (α + β) + 4) /
      (((γ - 1) * (α + β) + 3) * ((γ - 1) * α + 2) * ((γ - 1) * β + 2)) := (rfl)

/-- Rational summand `ψ*(γ, α, β)` in the lower-bound Fréchet–Hoeffding integral decomposition. -/
@[nolint defsWithUnderscore] def prop3_1_psiStar_paper (γ α β : ℝ) : ℝ :=
  ((γ - 1) ^ 2 * α * β + (γ - 1) * (α + β)) /
    (((γ - 1) * α + 1) * ((γ - 1) * β + 1) * ((γ - 1) * α + 2) * ((γ - 1) * β + 2))

theorem prop3_1_psiStar_paper_def (γ α β : ℝ) :
    prop3_1_psiStar_paper γ α β = ((γ - 1) ^ 2 * α * β + (γ - 1) * (α + β)) /
      (((γ - 1) * α + 1) * ((γ - 1) * β + 1) * ((γ - 1) * α + 2) * ((γ - 1) * β + 2)) := (rfl)

/-- Exact value of the lower-bound Fréchet–Hoeffding integral
`∫₀¹ ∫₀¹ max(u + v - 1, 0) (u^α v^β)^{γ - 1} dv du`, equal to
`ψ*(γ, α, β) + B((γ - 1) α + 1, (γ - 1) β + 3) / (((γ - 1) β + 1)((γ - 1) β + 2))`. -/
@[nolint defsWithUnderscore] def prop3_1_lowerIntegral (γ α β : ℝ) : ℝ :=
  prop3_1_psiStar_paper γ α β +
    beta ((γ - 1) * α + 1) ((γ - 1) * β + 3) /
      (((γ - 1) * β + 1) * ((γ - 1) * β + 2))

theorem prop3_1_lowerIntegral_def (γ α β : ℝ) :
    prop3_1_lowerIntegral γ α β = prop3_1_psiStar_paper γ α β +
      beta ((γ - 1) * α + 1) ((γ - 1) * β + 3) /
        (((γ - 1) * β + 1) * ((γ - 1) * β + 2)) := (rfl)

/-- Exact Beta evaluation of the Fréchet–Hoeffding lower-bound integral
`∫₀¹ ∫₀¹ max(u + v - 1, 0) u^r v^s dv du`. -/
theorem frechetLower_bivariate_integral_eq {r s : ℝ} (hr : -1 < r) (hs : -1 < s) :
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, max (u + v - 1) 0 * (u ^ r * v ^ s) =
      (r * s + r + s) / ((r + 1) * (s + 1) * (r + 2) * (s + 2)) +
        beta (r + 1) (s + 3) / ((s + 1) * (s + 2)) := by
  have hr1 : 0 < r + 1 := by linarith
  have hs1 : 0 < s + 1 := by linarith
  have hr2 : -1 < r + 1 := by linarith
  have hs2 : -1 < s + 1 := by linarith
  have hinner (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
      ∫ v in (0 : ℝ)..1, max (u + v - 1) 0 * (u ^ r * v ^ s) =
        u ^ r / (s + 2) - (u ^ r - u ^ (r + 1)) / (s + 1) -
          u ^ r * (1 - u) ^ (s + 2) / (s + 2) +
          u ^ r * (1 - u) ^ (s + 2) / (s + 1) := by
    have h1u0 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    have h1u1 : 1 - u ≤ 1 := sub_le_self 1 hu.1.le
    have hsub_uIcc : Set.uIcc (1 - u) 1 ⊆ Set.uIcc 0 1 :=
      Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨h1u0, h1u1⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨zero_le_one, le_rfl⟩))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (f := fun v : ℝ ↦ max (u + v - 1) 0 * (u ^ r * v ^ s)) (a := 0) (b := 1 - u) (c := 1)
    have hleft_int : IntervalIntegrable
        (fun v : ℝ ↦ max (u + v - 1) 0 * (u ^ r * v ^ s)) volume 0 (1 - u) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1u0]
      refine (integrableOn_zero (μ := volume) (s := Set.Ioc 0 (1 - u))).congr_fun
        (fun v hv ↦ ?_) measurableSet_Ioc
      rw [max_eq_right (by linarith [hv.2]), zero_mul]
    have hint1 : IntervalIntegrable (fun v : ℝ ↦ u ^ r * v ^ (s + 1)) volume (1 - u) 1 :=
      ((intervalIntegral.intervalIntegrable_rpow' hs2).mono_set hsub_uIcc).const_mul _
    have hint2 : IntervalIntegrable (fun v : ℝ ↦ (u - 1) * u ^ r * v ^ s) volume (1 - u) 1 :=
      ((intervalIntegral.intervalIntegrable_rpow' hs).mono_set hsub_uIcc).const_mul _
    have hright_int : IntervalIntegrable
        (fun v : ℝ ↦ max (u + v - 1) 0 * (u ^ r * v ^ s)) volume (1 - u) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1u1]
      have hadd := (intervalIntegrable_iff_integrableOn_Ioc_of_le h1u1).mp (hint1.add hint2)
      refine hadd.congr_fun (fun v hv ↦ ?_) measurableSet_Ioc
      dsimp only
      have hpos_v : 0 < v := (sub_pos.mpr hu.2).trans hv.1
      rw [max_eq_left (by linarith [hv.1]), show v ^ (s + 1) = v * v ^ s by
        rw [Real.rpow_add_one hpos_v.ne', mul_comm]]
      ring
    have hzero : ∫ v in (0 : ℝ)..(1 - u), max (u + v - 1) 0 * (u ^ r * v ^ s) = 0 := by
      rw [intervalIntegral.integral_of_le h1u0]
      refine setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ ?_
      rw [max_eq_right (by linarith [hv.2]), zero_mul]
    rw [← hsplit hleft_int hright_int, hzero, zero_add]
    have hcongr : ∀ᵐ v : ℝ ∂volume, v ∈ Set.uIoc (1 - u) 1 →
        max (u + v - 1) 0 * (u ^ r * v ^ s) = u ^ r * v ^ (s + 1) + (u - 1) * u ^ r * v ^ s := by
      refine ae_of_all _ fun v hv ↦ ?_
      rw [Set.uIoc_of_le h1u1] at hv
      have hpos_v : 0 < v := (sub_pos.mpr hu.2).trans hv.1
      rw [max_eq_left (by linarith [hv.1]), show v ^ (s + 1) = v * v ^ s by
        rw [Real.rpow_add_one hpos_v.ne', mul_comm]]
      ring
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      _root_.integral_rpow (Or.inl hs2), _root_.integral_rpow (Or.inl hs),
      Real.one_rpow, Real.one_rpow]
    have hus2 : s + 1 + 1 = s + 2 := by ring
    have hus1 : (1 - u) ^ (s + 1) * (1 - u) = (1 - u) ^ (s + 2) := by
      rw [← Real.rpow_add_one (sub_pos.mpr hu.2).ne']; ring_nf
    have hur1 : u ^ r * u = u ^ (r + 1) := by rw [← Real.rpow_add_one hu.1.ne']
    rw [hus2]
    calc u ^ r * ((1 - (1 - u) ^ (s + 2)) / (s + 2)) +
          (u - 1) * u ^ r * ((1 - (1 - u) ^ (s + 1)) / (s + 1))
        = u ^ r / (s + 2) - (u ^ r - u ^ r * u) / (s + 1) -
            u ^ r * (1 - u) ^ (s + 2) / (s + 2) +
            u ^ r * ((1 - u) ^ (s + 1) * (1 - u)) / (s + 1) := by ring
      _ = u ^ r / (s + 2) - (u ^ r - u ^ (r + 1)) / (s + 1) -
            u ^ r * (1 - u) ^ (s + 2) / (s + 2) +
            u ^ r * (1 - u) ^ (s + 2) / (s + 1) := by rw [hur1, hus1]
  have hcongr_outer : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, max (u + v - 1) 0 * (u ^ r * v ^ s) =
      ∫ u in (0 : ℝ)..1,
        (u ^ r / (s + 2) - (u ^ r - u ^ (r + 1)) / (s + 1) -
          u ^ r * (1 - u) ^ (s + 2) / (s + 2) +
          u ^ r * (1 - u) ^ (s + 2) / (s + 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with u hu1 hu
    exact hinner u ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
  have hB_int : IntervalIntegrable (fun u : ℝ ↦ u ^ r * (1 - u) ^ (s + 2)) volume 0 1 := by
    simpa only [add_sub_cancel_right, show (s + 3) - 1 = s + 2 by ring] using
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := r + 1) (b := s + 3) hr1 (by linarith)
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hr_int : IntervalIntegrable (fun u : ℝ ↦ u ^ r) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hr1_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (r + 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hr2
  have hB_val : ∫ u in (0 : ℝ)..1, u ^ r * (1 - u) ^ (s + 2) = beta (r + 1) (s + 3) := by
    simpa only [add_sub_cancel_right, show (s + 3) - 1 = s + 2 by ring] using
      TauCeti.integral_rpow_mul_one_sub_rpow (a := r + 1) (b := s + 3) hr1 (by linarith)
  have hval_r : ∫ u in (0 : ℝ)..1, u ^ r = 1 / (r + 1) := by
    rw [_root_.integral_rpow (Or.inl hr), Real.one_rpow, Real.zero_rpow hr1.ne', sub_zero, one_div]
  have hval_r1 : ∫ u in (0 : ℝ)..1, u ^ (r + 1) = 1 / (r + 2) := by
    rw [_root_.integral_rpow (Or.inl hr2), Real.one_rpow, Real.zero_rpow (by linarith),
      sub_zero, one_div]
    ring_nf
  have hstep1 : IntervalIntegrable
      (fun u : ℝ ↦ u ^ r / (s + 2) - (u ^ r - u ^ (r + 1)) / (s + 1)) volume 0 1 :=
    (hr_int.div_const (s + 2)).sub ((hr_int.sub hr1_int).div_const (s + 1))
  have hstep2 : IntervalIntegrable
      (fun u : ℝ ↦ u ^ r * (1 - u) ^ (s + 2) / (s + 2)) volume 0 1 := hB_int.div_const (s + 2)
  have hstep3 : IntervalIntegrable
      (fun u : ℝ ↦ u ^ r * (1 - u) ^ (s + 2) / (s + 1)) volume 0 1 := hB_int.div_const (s + 1)
  have hstep_sub : IntervalIntegrable (fun u : ℝ ↦ u ^ r / (s + 2)) volume 0 1 :=
    hr_int.div_const (s + 2)
  have hstep_sub2 : IntervalIntegrable
      (fun u : ℝ ↦ (u ^ r - u ^ (r + 1)) / (s + 1)) volume 0 1 :=
    (hr_int.sub hr1_int).div_const (s + 1)
  rw [hcongr_outer, intervalIntegral.integral_add (hstep1.sub hstep2) hstep3,
    intervalIntegral.integral_sub hstep1 hstep2,
    intervalIntegral.integral_sub hstep_sub hstep_sub2,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_sub hr_int hr1_int, hval_r, hval_r1, hB_val]
  have hr1_ne : r + 1 ≠ 0 := hr1.ne'
  have hs1_ne : s + 1 ≠ 0 := hs1.ne'
  have hr2_ne : r + 2 ≠ 0 := by linarith
  have hs2_ne : s + 2 ≠ 0 := by linarith
  field_simp [hr1_ne, hs1_ne, hr2_ne, hs2_ne]
  ring

/-- Exact rational evaluation of the Fréchet–Hoeffding upper-bound integral
`∫₀¹ ∫₀¹ min(u, v) u^r v^s dv du = (r + s + 4) / ((r + s + 3)(r + 2)(s + 2))`. -/
theorem frechetUpper_bivariate_integral_eq {r s : ℝ} (hr : -1 < r) (hs : -1 < s) :
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, min u v * (u ^ r * v ^ s) =
      (r + s + 4) / ((r + s + 3) * (r + 2) * (s + 2)) := by
  have hr1 : 0 < r + 1 := by linarith
  have hs1 : 0 < s + 1 := by linarith
  have hr2 : -1 < r + 1 := by linarith
  have hs2 : -1 < s + 1 := by linarith
  have hrs2 : -1 < r + s + 2 := by linarith
  have hinner (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
      ∫ v in (0 : ℝ)..1, min u v * (u ^ r * v ^ s) =
        u ^ (r + s + 2) / (s + 2) + (u ^ (r + 1) - u ^ (r + s + 2)) / (s + 1) := by
    have hsub1 : Set.uIcc 0 u ⊆ Set.uIcc 0 1 :=
      Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, zero_le_one⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨hu.1.le, hu.2.le⟩))
    have hsub2 : Set.uIcc u 1 ⊆ Set.uIcc 0 1 :=
      Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hu.1.le, hu.2.le⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨zero_le_one, le_rfl⟩))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (f := fun v : ℝ ↦ min u v * (u ^ r * v ^ s)) (a := 0) (b := u) (c := 1)
    have hleft_int : IntervalIntegrable (fun v : ℝ ↦ min u v * (u ^ r * v ^ s)) volume 0 u := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1.le]
      have h0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1.le).mp
        (((intervalIntegral.intervalIntegrable_rpow' hs2).mono_set hsub1).const_mul (u ^ r))
      refine h0.congr_fun (fun v hv ↦ ?_) measurableSet_Ioc
      dsimp only
      rw [min_eq_right hv.2, show v ^ (s + 1) = v * v ^ s by
        rw [Real.rpow_add_one hv.1.ne', mul_comm]]
      ring
    have hright_int : IntervalIntegrable (fun v : ℝ ↦ min u v * (u ^ r * v ^ s)) volume u 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.2.le]
      have h0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.2.le).mp
        (((intervalIntegral.intervalIntegrable_rpow' hs).mono_set hsub2).const_mul (u ^ (r + 1)))
      refine h0.congr_fun (fun v hv ↦ ?_) measurableSet_Ioc
      dsimp only
      rw [min_eq_left hv.1.le, show u ^ (r + 1) = u * u ^ r by
        rw [Real.rpow_add_one hu.1.ne', mul_comm]]
      ring
    rw [← hsplit hleft_int hright_int]
    have hcongr1 : ∀ᵐ v : ℝ ∂volume, v ∈ Set.uIoc 0 u →
        min u v * (u ^ r * v ^ s) = u ^ r * v ^ (s + 1) := by
      refine ae_of_all _ fun v hv ↦ ?_
      rw [Set.uIoc_of_le hu.1.le] at hv
      rw [min_eq_right hv.2, show v ^ (s + 1) = v * v ^ s by
        rw [Real.rpow_add_one hv.1.ne', mul_comm]]
      ring
    have hcongr2 : ∀ᵐ v : ℝ ∂volume, v ∈ Set.uIoc u 1 →
        min u v * (u ^ r * v ^ s) = u ^ (r + 1) * v ^ s := by
      refine ae_of_all _ fun v hv ↦ ?_
      rw [Set.uIoc_of_le hu.2.le] at hv
      rw [min_eq_left hv.1.le, show u ^ (r + 1) = u * u ^ r by
        rw [Real.rpow_add_one hu.1.ne', mul_comm]]
      ring
    rw [intervalIntegral.integral_congr_ae hcongr1, intervalIntegral.integral_congr_ae hcongr2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      _root_.integral_rpow (Or.inl hs2), _root_.integral_rpow (Or.inl hs),
      Real.zero_rpow (by linarith), Real.one_rpow, sub_zero, show s + 1 + 1 = s + 2 by ring]
    have hurs2 : u ^ r * u ^ (s + 2) = u ^ (r + s + 2) := by
      rw [← Real.rpow_add hu.1]; ring_nf
    have hurs1 : u ^ (r + 1) * u ^ (s + 1) = u ^ (r + s + 2) := by
      rw [← Real.rpow_add hu.1]; ring_nf
    calc u ^ r * (u ^ (s + 2) / (s + 2)) + u ^ (r + 1) * ((1 - u ^ (s + 1)) / (s + 1))
        = (u ^ r * u ^ (s + 2)) / (s + 2) +
            (u ^ (r + 1) - u ^ (r + 1) * u ^ (s + 1)) / (s + 1) := by ring
      _ = u ^ (r + s + 2) / (s + 2) + (u ^ (r + 1) - u ^ (r + s + 2)) / (s + 1) := by
          rw [hurs2, hurs1]
  have hcongr_outer : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, min u v * (u ^ r * v ^ s) =
      ∫ u in (0 : ℝ)..1,
        (u ^ (r + s + 2) / (s + 2) + (u ^ (r + 1) - u ^ (r + s + 2)) / (s + 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with u hu1 hu
    exact hinner u ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
  have hrs_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (r + s + 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hrs2
  have hr1_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (r + 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hr2
  have hval_rs : ∫ u in (0 : ℝ)..1, u ^ (r + s + 2) = 1 / (r + s + 3) := by
    rw [_root_.integral_rpow (Or.inl hrs2), Real.one_rpow, Real.zero_rpow (by linarith),
      sub_zero, one_div]; ring_nf
  have hval_r1 : ∫ u in (0 : ℝ)..1, u ^ (r + 1) = 1 / (r + 2) := by
    rw [_root_.integral_rpow (Or.inl hr2), Real.one_rpow, Real.zero_rpow (by linarith),
      sub_zero, one_div]; ring_nf
  have hstep1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (r + s + 2) / (s + 2)) volume 0 1 :=
    hrs_int.div_const (s + 2)
  have hstep2 : IntervalIntegrable
      (fun u : ℝ ↦ (u ^ (r + 1) - u ^ (r + s + 2)) / (s + 1)) volume 0 1 :=
    (hr1_int.sub hrs_int).div_const (s + 1)
  rw [hcongr_outer, intervalIntegral.integral_add hstep1 hstep2,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_sub hr1_int hrs_int, hval_rs, hval_r1]
  have hs1_ne : s + 1 ≠ 0 := hs1.ne'
  have hs2_ne : s + 2 ≠ 0 := by linarith
  have hr2_ne : r + 2 ≠ 0 := by linarith
  have hrs3_ne : r + s + 3 ≠ 0 := by linarith
  field_simp [hs1_ne, hs2_ne, hr2_ne, hrs3_ne]
  ring

private lemma fin_inf'_two_eq (u : Fin 2 → unitInterval) :
    (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦ (u i : ℝ)) =
      min (u 0 : ℝ) (u 1 : ℝ) := by
  refine le_antisymm ?_ ?_
  · exact le_min (Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.inf'_le _ (Finset.mem_univ 1))
  · exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ by
      fin_cases i
      · exact min_le_left _ _
      · exact min_le_right _ _

private lemma frechet_prhr_integrable_setup {γ α β : ℝ}
    (hr : -1 < (γ - 1) * α) (hs : -1 < (γ - 1) * β)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hYind : multivariateSklarCopula ν = MultivariateCopula.indep 2)
    (hprhr₀ : ∀ t, cdf (ν.map fun y ↦ y 0) t = cdf (μ.map fun y ↦ y 0) t ^ α)
    (hprhr₁ : ∀ t, cdf (ν.map fun y ↦ y 1) t = cdf (μ.map fun y ↦ y 1) t ^ β) :
    (fun u : Fin 2 → unitInterval ↦
      multivariateSklarCopula ν
        (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1))
      =ᵐ[volume]
      (fun u : Fin 2 → unitInterval ↦ ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1)) ∧
    Integrable (fun u : Fin 2 → unitInterval ↦
      max ((u 0 : ℝ) + (u 1 : ℝ) - 1) 0 * ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1)) volume ∧
    Integrable (fun u : Fin 2 → unitInterval ↦
      min (u 0 : ℝ) (u 1 : ℝ) * ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1)) volume := by
  have hcongr : (fun u : Fin 2 → unitInterval ↦
      multivariateSklarCopula ν
        (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1))
      =ᵐ[volume]
      (fun u : Fin 2 → unitInterval ↦ ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu
    have hq (i : Fin 2) (a : ℝ)
        (ha : ∀ t, cdf (ν.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ a) :
        (cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)) : ℝ) =
          (u i : ℝ) ^ a := by
      have _ : IsProbabilityMeasure (μ.map (fun y : Fin 2 → ℝ ↦ y i)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr
          inferInstance
      rw [coe_cdfUnit, ha, Measure.cdf_quantile_of_noAtoms _ (hu i).1 (hu i).2]
    rw [hYind, MultivariateCopula.indep_apply, Fin.prod_univ_two, hq 0 α hprhr₀, hq 1 β hprhr₁]
  have hint_prod : Integrable (fun u : Fin 2 → unitInterval ↦
      (u 0 : ℝ) ^ ((γ - 1) * α) * (u 1 : ℝ) ^ ((γ - 1) * β)) volume := by
    have h0 : Integrable (fun p : unitInterval ↦ (p : ℝ) ^ ((γ - 1) * α)) volume := by
      rw [integrable_unitInterval_iff_integrableOn_Ioc (f := fun t : ℝ ↦ t ^ ((γ - 1) * α)),
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' hr
    have h1 : Integrable (fun p : unitInterval ↦ (p : ℝ) ^ ((γ - 1) * β)) volume := by
      rw [integrable_unitInterval_iff_integrableOn_Ioc (f := fun t : ℝ ↦ t ^ ((γ - 1) * β)),
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' hs
    have hmp := (volume_preserving_finTwoArrow unitInterval).symm
    have hprod : Integrable (fun p : unitInterval × unitInterval ↦
        (p.1 : ℝ) ^ ((γ - 1) * α) * (p.2 : ℝ) ^ ((γ - 1) * β)) volume := h0.mul_prod h1
    have heq : (fun p : unitInterval × unitInterval ↦
        (p.1 : ℝ) ^ ((γ - 1) * α) * (p.2 : ℝ) ^ ((γ - 1) * β)) =
        (fun u : Fin 2 → unitInterval ↦
          (u 0 : ℝ) ^ ((γ - 1) * α) * (u 1 : ℝ) ^ ((γ - 1) * β)) ∘
        ⇑(MeasurableEquiv.finTwoArrow (α := unitInterval)).symm := by
      ext p; simp [MeasurableEquiv.finTwoArrow]
    rw [heq] at hprod
    exact (hmp.integrable_comp_emb
      (MeasurableEquiv.finTwoArrow (α := unitInterval)).symm.measurableEmbedding).mp hprod
  have hprod_eq : (fun u : Fin 2 → unitInterval ↦
      ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1)) =ᵐ[volume]
      (fun u : Fin 2 → unitInterval ↦ (u 0 : ℝ) ^ ((γ - 1) * α) * (u 1 : ℝ) ^ ((γ - 1) * β)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu
    rw [Real.mul_rpow (Real.rpow_nonneg (hu 0).1.le _) (Real.rpow_nonneg (hu 1).1.le _),
      ← Real.rpow_mul (hu 0).1.le, ← Real.rpow_mul (hu 1).1.le, mul_comm α, mul_comm β]
  have hint_rhs : Integrable (fun u : Fin 2 → unitInterval ↦
      ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1)) volume :=
    hint_prod.congr hprod_eq.symm
  have hmeas_max : AEStronglyMeasurable (fun u : Fin 2 → unitInterval ↦
      max ((u 0 : ℝ) + (u 1 : ℝ) - 1) 0 * ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1)) volume := by
    refine (Continuous.aestronglyMeasurable ?_).mul hint_rhs.aestronglyMeasurable
    exact (((continuous_subtype_val.comp (continuous_apply 0)).add
      (continuous_subtype_val.comp (continuous_apply 1))).sub continuous_const).max
      continuous_const
  have hmeas_min : AEStronglyMeasurable (fun u : Fin 2 → unitInterval ↦
      min (u 0 : ℝ) (u 1 : ℝ) * ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1)) volume :=
    ((continuous_subtype_val.comp (continuous_apply 0)).min
      (continuous_subtype_val.comp (continuous_apply 1))).aestronglyMeasurable.mul
      hint_rhs.aestronglyMeasurable
  have hint_max : Integrable (fun u : Fin 2 → unitInterval ↦
      max ((u 0 : ℝ) + (u 1 : ℝ) - 1) 0 * ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1)) volume := by
    refine hint_rhs.mono' hmeas_max (ae_of_all _ fun u ↦ ?_)
    have hb0 : 0 ≤ max ((u 0 : ℝ) + (u 1 : ℝ) - 1) 0 := le_max_right _ _
    have hb1 : max ((u 0 : ℝ) + (u 1 : ℝ) - 1) 0 ≤ 1 :=
      max_le (by linarith [(u 0).2.2, (u 1).2.2]) zero_le_one
    have hp : 0 ≤ ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1) :=
      Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (u 0).2.1 _) (Real.rpow_nonneg (u 1).2.1 _)) _
    rw [Real.norm_of_nonneg (mul_nonneg hb0 hp)]
    exact mul_le_of_le_one_left hp hb1
  have hint_min : Integrable (fun u : Fin 2 → unitInterval ↦
      min (u 0 : ℝ) (u 1 : ℝ) * ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1)) volume := by
    refine hint_rhs.mono' hmeas_min (ae_of_all _ fun u ↦ ?_)
    have hb0 : 0 ≤ min (u 0 : ℝ) (u 1 : ℝ) := le_min (u 0).2.1 (u 1).2.1
    have hb1 : min (u 0 : ℝ) (u 1 : ℝ) ≤ 1 := min_le_of_left_le (u 0).2.2
    have hp : 0 ≤ ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1) :=
      Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (u 0).2.1 _) (Real.rpow_nonneg (u 1).2.1 _)) _
    rw [Real.norm_of_nonneg (mul_nonneg hb0 hp)]
    exact mul_le_of_le_one_left hp hb1
  exact ⟨hcongr, hint_max, hint_min⟩

private lemma prop3_1_common_bounds {γ α β : ℝ} (hr : -1 < (γ - 1) * α) (hs : -1 < (γ - 1) * β)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hYind : multivariateSklarCopula ν = MultivariateCopula.indep 2)
    (hprhr₀ : ∀ t, cdf (ν.map fun y ↦ y 0) t = cdf (μ.map fun y ↦ y 0) t ^ α)
    (hprhr₁ : ∀ t, cdf (ν.map fun y ↦ y 1) t = cdf (μ.map fun y ↦ y 1) t ^ β) :
    let K : (Fin 2 → unitInterval) → ℝ := fun u ↦ multivariateSklarCopula ν
      (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)))
    let W : (Fin 2 → unitInterval) → ℝ := fun u ↦ max ((u 0 : ℝ) + (u 1 : ℝ) - 1) 0
    let M : (Fin 2 → unitInterval) → ℝ := fun u ↦ min (u 0 : ℝ) (u 1 : ℝ)
    Integrable (fun u ↦ W u * K u ^ (γ - 1)) volume ∧
      Integrable (fun u ↦ multivariateSklarCopula μ u * K u ^ (γ - 1)) volume ∧
      Integrable (fun u ↦ M u * K u ^ (γ - 1)) volume ∧
      0 < cubeRenyiIntegral γ W K ∧
      0 < cubeRenyiIntegral γ (multivariateSklarCopula μ) K ∧
      (∀ u, W u ≤ multivariateSklarCopula μ u) ∧
      (∀ u, multivariateSklarCopula μ u ≤ M u) ∧
      cubeRenyiInaccuracy γ W K = renyiFactor γ * Real.log (prop3_1_lowerIntegral γ α β) ∧
      cubeRenyiInaccuracy γ M K = renyiFactor γ * Real.log (prop3_1_xi γ α β) := by
  intro K W M
  obtain ⟨hcongr, hint_max, hint_min⟩ :=
    frechet_prhr_integrable_setup hr hs μ ν hYind hprhr₀ hprhr₁
  have hint_W_K : Integrable (fun u ↦ W u * K u ^ (γ - 1)) volume := by
    refine hint_max.congr ?_
    filter_upwards [hcongr] with u hu; dsimp only [W, K]; rw [hu]
  have hint_M_K : Integrable (fun u ↦ M u * K u ^ (γ - 1)) volume := by
    refine hint_min.congr ?_
    filter_upwards [hcongr] with u hu; dsimp only [M, K]; rw [hu]
  have hle_W : ∀ u : Fin 2 → unitInterval, W u ≤ multivariateSklarCopula μ u := fun u ↦ by
    have h := (multivariateSklarCopula μ).frechetLowerFun_le u
    rw [frechetLowerFun_def, Fin.sum_univ_two] at h
    simpa only [W, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num] using h
  have hle_M : ∀ u : Fin 2 → unitInterval, multivariateSklarCopula μ u ≤ M u := fun u ↦ by
    have h := (multivariateSklarCopula μ).le_frechetUpper u
    rw [MultivariateCopula.frechetUpper_apply, fin_inf'_two_eq] at h
    exact h
  have hint_C_K : Integrable (fun u ↦ multivariateSklarCopula μ u * K u ^ (γ - 1)) volume := by
    have hKmeas : Measurable K := measurable_sklar_quantile μ ν
    refine hint_M_K.mono' ((multivariateSklarCopula μ).continuous.measurable.mul
        (hKmeas.pow_const _)).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    have hC0 : 0 ≤ multivariateSklarCopula μ u := (multivariateSklarCopula μ).nonneg u
    have hK0 : 0 ≤ K u ^ (γ - 1) :=
      Real.rpow_nonneg ((multivariateSklarCopula ν).nonneg _) _
    rw [Real.norm_of_nonneg (mul_nonneg hC0 hK0)]
    exact mul_le_mul_of_nonneg_right (hle_M u) hK0
  have hpos_W : 0 < cubeRenyiIntegral γ W K := by
    refine cubeRenyiIntegral_pos_of_mem_set γ hint_W_K (ae_of_all _ fun _ ↦ le_max_right _ _)
      (ae_of_all _ fun _ ↦ (multivariateSklarCopula ν).nonneg _)
      (pos_volume_pi_Icc_of_lt (a := 3 / 4) (b := 7 / 8)
        (by norm_num) (by norm_num) (by norm_num)) fun u hu ↦ ?_
    have h0 : (3 / 4 : ℝ) ≤ u 0 := (hu 0 trivial).1
    have h1 : (3 / 4 : ℝ) ≤ u 1 := (hu 1 trivial).1
    have hpos_W_max : (1 / 2 : ℝ) ≤ W u := by
      simp only [W]; exact le_max_of_le_left (by linarith)
    have hK_pos : 0 < K u := by
      have hq (i : Fin 2) (a : ℝ)
          (ha : ∀ t, cdf (ν.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ a) :
          0 < (cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)) : ℝ) := by
        have _ : IsProbabilityMeasure (μ.map (fun y : Fin 2 → ℝ ↦ y i)) :=
          (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr
            inferInstance
        have hui := hu i trivial
        have hlo : (0 : ℝ) < u i := lt_of_lt_of_le (by norm_num) hui.1
        have hhi : (u i : ℝ) < 1 := lt_of_le_of_lt hui.2 (by norm_num)
        rw [coe_cdfUnit, ha, Measure.cdf_quantile_of_noAtoms _ hlo hhi]
        exact Real.rpow_pos_of_pos hlo _
      simpa only [K, hYind, MultivariateCopula.indep_apply, Fin.prod_univ_two] using
        mul_pos (hq 0 α hprhr₀) (hq 1 β hprhr₁)
    exact ⟨lt_of_lt_of_le (by norm_num) hpos_W_max, hK_pos⟩
  have hpos_C : 0 < cubeRenyiIntegral γ (multivariateSklarCopula μ) K := by
    rw [cubeRenyiIntegral_def] at hpos_W ⊢
    exact hpos_W.trans_le (integral_mono_ae hint_W_K hint_C_K (ae_of_all _ fun u ↦
      mul_le_mul_of_nonneg_right (hle_W u)
        (Real.rpow_nonneg ((multivariateSklarCopula ν).nonneg _) _)))
  have hW_eq :
      cubeRenyiInaccuracy γ W K = renyiFactor γ * Real.log (prop3_1_lowerIntegral γ α β) := by
    let gW : ℝ → ℝ → ℝ := fun u v ↦ max (u + v - 1) 0 * (u ^ ((γ - 1) * α) * v ^ ((γ - 1) * β))
    have hcongr2 : (fun u : Fin 2 → unitInterval ↦ W u * K u ^ (γ - 1)) =ᵐ[volume]
        (fun u : Fin 2 → unitInterval ↦ gW (u 0) (u 1)) := by
      filter_upwards [hcongr, ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu hu01
      dsimp only [W, K, gW]; rw [hu, Real.mul_rpow (Real.rpow_nonneg (hu01 0).1.le _)
        (Real.rpow_nonneg (hu01 1).1.le _), ← Real.rpow_mul (hu01 0).1.le,
        ← Real.rpow_mul (hu01 1).1.le, mul_comm α, mul_comm β]
    have hint_gW : Integrable (fun u : Fin 2 → unitInterval ↦ gW (u 0) (u 1)) volume := by
      refine hint_max.congr ?_
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu01
      dsimp only [gW]
      rw [Real.mul_rpow (Real.rpow_nonneg (hu01 0).1.le _) (Real.rpow_nonneg (hu01 1).1.le _),
        ← Real.rpow_mul (hu01 0).1.le, ← Real.rpow_mul (hu01 1).1.le, mul_comm α, mul_comm β]
    rw [cubeRenyiInaccuracy_def, cubeRenyiIntegral_def, integral_congr_ae hcongr2,
      integral_cube_two hint_gW, frechetLower_bivariate_integral_eq hr hs]
    simp only [prop3_1_lowerIntegral, prop3_1_psiStar_paper]; ring_nf
  have hM_eq : cubeRenyiInaccuracy γ M K = renyiFactor γ * Real.log (prop3_1_xi γ α β) := by
    let gM : ℝ → ℝ → ℝ := fun u v ↦ min u v * (u ^ ((γ - 1) * α) * v ^ ((γ - 1) * β))
    have hcongr2 : (fun u : Fin 2 → unitInterval ↦ M u * K u ^ (γ - 1)) =ᵐ[volume]
        (fun u : Fin 2 → unitInterval ↦ gM (u 0) (u 1)) := by
      filter_upwards [hcongr, ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu hu01
      dsimp only [M, K, gM]; rw [hu, Real.mul_rpow (Real.rpow_nonneg (hu01 0).1.le _)
        (Real.rpow_nonneg (hu01 1).1.le _), ← Real.rpow_mul (hu01 0).1.le,
        ← Real.rpow_mul (hu01 1).1.le, mul_comm α, mul_comm β]
    have hint_gM : Integrable (fun u : Fin 2 → unitInterval ↦ gM (u 0) (u 1)) volume := by
      refine hint_min.congr ?_
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu01
      dsimp only [gM]
      rw [Real.mul_rpow (Real.rpow_nonneg (hu01 0).1.le _) (Real.rpow_nonneg (hu01 1).1.le _),
        ← Real.rpow_mul (hu01 0).1.le, ← Real.rpow_mul (hu01 1).1.le, mul_comm α, mul_comm β]
    rw [cubeRenyiInaccuracy_def, cubeRenyiIntegral_def, integral_congr_ae hcongr2,
      integral_cube_two hint_gM, frechetUpper_bivariate_integral_eq hr hs]
    simp only [prop3_1_xi]; ring_nf
  exact ⟨hint_W_K, hint_C_K, hint_M_K, hpos_W, hpos_C, hle_W, hle_M, hW_eq, hM_eq⟩

/-- Bivariate Fréchet–Hoeffding bounds on `CCRI_γ(μ, ν)` for `γ > 1` when `ν` has independent
coordinates with PRHR marginals `G₁ = F₁^α` and `G₂ = F₂^β` (`α, β > 0`). -/
theorem prop3_1_repaired_of_one_lt {γ α β : ℝ} (hγ : 1 < γ) (hα : 0 < α) (hβ : 0 < β)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hYind : multivariateSklarCopula ν = MultivariateCopula.indep 2)
    (hprhr₀ : ∀ t, cdf (ν.map fun y ↦ y 0) t = cdf (μ.map fun y ↦ y 0) t ^ α)
    (hprhr₁ : ∀ t, cdf (ν.map fun y ↦ y 1) t = cdf (μ.map fun y ↦ y 1) t ^ β) :
    renyiFactor γ * Real.log (prop3_1_xi γ α β) ≤ ccri γ μ ν ∧
      ccri γ μ ν ≤ renyiFactor γ * Real.log (prop3_1_lowerIntegral γ α β) := by
  have hr : -1 < (γ - 1) * α := by linarith [mul_pos (sub_pos.mpr hγ) hα]
  have hs : -1 < (γ - 1) * β := by linarith [mul_pos (sub_pos.mpr hγ) hβ]
  obtain ⟨hint_W, hint_C, hint_M, hpos_W, hpos_C, hle_W, hle_M, hW_eq, hM_eq⟩ :=
    prop3_1_common_bounds hr hs μ ν hYind hprhr₀ hprhr₁
  rw [ccri_def]
  exact ⟨hM_eq ▸ cubeRenyiInaccuracy_le_of_left_le_of_one_lt hγ hint_C hint_M hpos_C
      (ae_of_all _ fun _ ↦ (multivariateSklarCopula ν).nonneg _) (ae_of_all _ hle_M),
    hW_eq ▸ cubeRenyiInaccuracy_le_of_left_le_of_one_lt hγ hint_W hint_C hpos_W
      (ae_of_all _ fun _ ↦ (multivariateSklarCopula ν).nonneg _) (ae_of_all _ hle_W)⟩

/-- Bivariate Fréchet–Hoeffding bounds on `CCRI_γ(μ, ν)` for `γ < 1` under the closed-form
Beta-domain conditions `-1 < (γ - 1) * α` and `-1 < (γ - 1) * β` when `ν` has independent
coordinates with PRHR marginals `G₁ = F₁^α` and `G₂ = F₂^β`. -/
theorem prop3_1_repaired_of_lt_one {γ α β : ℝ} (hγ1 : γ < 1)
    (hr : -1 < (γ - 1) * α) (hs : -1 < (γ - 1) * β)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hYind : multivariateSklarCopula ν = MultivariateCopula.indep 2)
    (hprhr₀ : ∀ t, cdf (ν.map fun y ↦ y 0) t = cdf (μ.map fun y ↦ y 0) t ^ α)
    (hprhr₁ : ∀ t, cdf (ν.map fun y ↦ y 1) t = cdf (μ.map fun y ↦ y 1) t ^ β) :
    renyiFactor γ * Real.log (prop3_1_lowerIntegral γ α β) ≤ ccri γ μ ν ∧
      ccri γ μ ν ≤ renyiFactor γ * Real.log (prop3_1_xi γ α β) := by
  obtain ⟨hint_W, hint_C, hint_M, hpos_W, hpos_C, hle_W, hle_M, hW_eq, hM_eq⟩ :=
    prop3_1_common_bounds hr hs μ ν hYind hprhr₀ hprhr₁
  rw [ccri_def]
  exact ⟨hW_eq ▸ cubeRenyiInaccuracy_le_of_left_le_of_lt_one hγ1 hint_W hint_C hpos_W
      (ae_of_all _ fun _ ↦ (multivariateSklarCopula ν).nonneg _) (ae_of_all _ hle_W),
    hM_eq ▸ cubeRenyiInaccuracy_le_of_left_le_of_lt_one hγ1 hint_C hint_M hpos_C
      (ae_of_all _ fun _ ↦ (multivariateSklarCopula ν).nonneg _) (ae_of_all _ hle_M)⟩

/-- `Beta(2, 1)` probability measure on `[0, 1]` with density `2t dt`. -/
@[nolint defsWithUnderscore] def beta21Measure : Measure ℝ :=
  (volume : Measure ℝ).withDensity
    (fun t : ℝ ↦ if t ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (2 * t) else 0)

theorem beta21Measure_isProbability : IsProbabilityMeasure beta21Measure := by
  refine ⟨?_⟩
  rw [beta21Measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hsp : ∫⁻ t : ℝ, (if t ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (2 * t) else 0) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * t) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht0
    by_cases ht1 : t ∈ Set.Icc (0 : ℝ) 1
    · simp [ht1, Set.mem_Ioc, lt_of_le_of_ne ht1.1 (Ne.symm ht0), ht1.2]
    · simp [ht1, show t ∉ Set.Ioc (0 : ℝ) 1 from fun h ↦ ht1 ⟨h.1.le, h.2⟩]
  have hint2 : IntegrableOn (fun t : ℝ ↦ 2 * t) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_id).const_mul 2)
  rw [hsp, ← ofReal_integral_eq_lintegral_ofReal hint2
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ mul_nonneg zero_le_two ht.1.le),
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_id]; norm_num

theorem beta21Measure_nullSingleton : NullSingletonClass beta21Measure := by
  refine ⟨fun x ↦ ?_⟩
  rw [beta21Measure, withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
    lintegral_smul_measure, measure_singleton]; simp

theorem cdf_beta21Measure (t : ℝ) :
    cdf beta21Measure t = cdf unitUniformMeasure t ^ (2 : ℝ) := by
  have _ : IsProbabilityMeasure beta21Measure := beta21Measure_isProbability
  rw [cdf_eq_real, cdf_eq_real]
  rcases le_or_gt t 0 with ht0 | ht0
  · have h0_ρ : beta21Measure.real (Set.Iic t) = 0 := by
      rw [measureReal_def, beta21Measure, withDensity_apply _ measurableSet_Iic,
        ENNReal.toReal_eq_zero_iff]
      left
      refine (MeasureTheory.lintegral_eq_zero_iff
        (Measurable.ite (p := (· ∈ Set.Icc (0 : ℝ) 1)) measurableSet_Icc
          ((measurable_const.mul measurable_id').ennreal_ofReal) measurable_const)).mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      by_cases hx_mem : x ∈ Set.Icc (0 : ℝ) 1
      · simp [le_antisymm (hx.trans ht0) hx_mem.1]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hx_mem
    rw [h0_ρ, ← cdf_eq_real, cdf_unitUniformMeasure, min_eq_left (ht0.trans zero_le_one),
      max_eq_left ht0]; norm_num
  · rcases le_or_gt 1 t with ht1 | ht1
    · have h1_ρ : beta21Measure.real (Set.Iic t) = 1 := by
        refine le_antisymm measureReal_le_one ?_
        have hint2 : IntegrableOn (fun x : ℝ ↦ 2 * x) (Set.Ioc 0 1) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            ((intervalIntegral.intervalIntegrable_id).const_mul 2)
        have h1' : beta21Measure.real (Set.Icc (0 : ℝ) 1) = 1 := by
          rw [measureReal_def, beta21Measure, withDensity_apply _ measurableSet_Icc,
            Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
            setLIntegral_congr_fun measurableSet_Ioc
              (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1.le, hx.2⟩ h),
            ← ofReal_integral_eq_lintegral_ofReal hint2
              (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
                mul_nonneg zero_le_two hx.1.le),
            ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
            integral_id]; norm_num
        exact h1' ▸ measureReal_mono fun x hx ↦ hx.2.trans ht1
      rw [h1_ρ, ← cdf_eq_real, cdf_unitUniformMeasure, min_eq_right ht1,
        max_eq_right zero_le_one]; norm_num
    · have ht_U : unitUniformMeasure.real (Set.Iic t) = t := by
        rw [← cdf_eq_real, cdf_unitUniformMeasure, min_eq_left ht1.le, max_eq_right ht0.le]
      have ht_ρ : beta21Measure.real (Set.Iic t) = t ^ 2 := by
        rw [measureReal_def, beta21Measure, withDensity_apply _ measurableSet_Iic]
        have hinter : ∫⁻ x in Set.Iic t,
            (if x ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (2 * x) else 0) =
            ∫⁻ x in Set.Ioc 0 t, ENNReal.ofReal (2 * x) := by
          rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
          by_cases hx_iic : x ∈ Set.Iic t
          · rw [Set.indicator_of_mem hx_iic]
            rcases lt_trichotomy x 0 with hx_lt | rfl | hx_pos
            · rw [ite_eq_right_iff.mpr fun (h : x ∈ Set.Icc (0 : ℝ) 1) ↦ absurd h.1 hx_lt.not_ge,
                Set.indicator_of_notMem (s := Set.Ioc 0 t) fun h ↦ hx_lt.not_gt h.1]
            · simp
            · rw [ite_eq_left_iff.mpr fun (h : x ∉ Set.Icc (0 : ℝ) 1) ↦
                  absurd ⟨hx_pos.le, hx_iic.trans ht1.le⟩ h,
                Set.indicator_of_mem (s := Set.Ioc 0 t) ⟨hx_pos, hx_iic⟩]
          · rw [Set.indicator_of_notMem hx_iic,
              Set.indicator_of_notMem (s := Set.Ioc 0 t) fun h ↦ hx_iic h.2]
        have hint2 : IntegrableOn (fun x : ℝ ↦ 2 * x) (Set.Ioc 0 t) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le).mp
            ((intervalIntegral.intervalIntegrable_id).const_mul 2)
        rw [hinter, ← ofReal_integral_eq_lintegral_ofReal hint2
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ mul_nonneg zero_le_two hx.1.le),
          ← intervalIntegral.integral_of_le ht0.le, intervalIntegral.integral_const_mul,
          integral_id, zero_pow two_ne_zero, sub_zero, show (2 : ℝ) * (t ^ 2 / 2) = t ^ 2 by ring,
          ENNReal.toReal_ofReal (sq_nonneg t)]
      rw [ht_ρ, ht_U, Real.rpow_two]

/-- Counterexample showing that for `μ = (frechetUpper 2).measure` and `ν = (Beta(2, 1))²`
(`γ = 2, α = 2, β = 2`), `ccri 2 μ ν = -log(1/14) < -log(1/18) = ψ(2) log(ψ*(2, 2, 2))`. -/
theorem prop3_1_counterexample :
    ∃ (μ ν : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))),
      multivariateSklarCopula ν = MultivariateCopula.indep 2 ∧
      (∀ t, cdf (ν.map fun y ↦ y 0) t = cdf (μ.map fun y ↦ y 0) t ^ (2 : ℝ)) ∧
      (∀ t, cdf (ν.map fun y ↦ y 1) t = cdf (μ.map fun y ↦ y 1) t ^ (2 : ℝ)) ∧
      ccri 2 μ ν < renyiFactor 2 * Real.log (prop3_1_psiStar_paper 2 2 2) := by
  let _ : IsProbabilityMeasure beta21Measure := beta21Measure_isProbability
  let _ : NullSingletonClass beta21Measure := beta21Measure_nullSingleton
  let Cμ : MultivariateCopula 2 := MultivariateCopula.frechetUpper 2
  let μ : Measure (Fin 2 → ℝ) := Cμ.measure
  let ν : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ beta21Measure)
  have hCμ : multivariateSklarCopula μ = MultivariateCopula.frechetUpper 2 := by simp [μ, Cμ]
  have hCν : multivariateSklarCopula ν = MultivariateCopula.indep 2 := by simp [ν]
  have hcdf (i : Fin 2) (t : ℝ) :
      cdf (ν.map fun y ↦ y i) t = cdf (μ.map fun y ↦ y i) t ^ (2 : ℝ) := by
    have hmapν : ν.map (fun y : Fin 2 → ℝ ↦ y i) = beta21Measure := by
      change (Measure.pi fun _ : Fin 2 ↦ beta21Measure).map (Function.eval i) = beta21Measure
      rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]
    rw [hmapν, Cμ.map_eval_measure i]; exact cdf_beta21Measure t
  obtain ⟨hcongr, _, hint_min⟩ :=
    frechet_prhr_integrable_setup (γ := 2) (α := 2) (β := 2) (by norm_num) (by norm_num)
      μ ν hCν (hcdf 0) (hcdf 1)
  have hccri_eq : ccri 2 μ ν = renyiFactor 2 * Real.log (prop3_1_xi 2 2 2) := by
    let gM : ℝ → ℝ → ℝ := fun u v ↦ min u v * (u ^ (2 : ℝ) * v ^ (2 : ℝ))
    rw [ccri_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def]
    congr 2
    have hcongr2 : (fun u : Fin 2 → unitInterval ↦
        multivariateSklarCopula μ u * multivariateSklarCopula ν
          (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
            ((μ.map fun y ↦ y i).quantile (u i))) ^ ((2 : ℝ) - 1)) =ᵐ[volume]
        (fun u : Fin 2 → unitInterval ↦ gM (u 0) (u 1)) := by
      filter_upwards [hcongr, ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu _
      rw [hu, hCμ, MultivariateCopula.frechetUpper_apply, fin_inf'_two_eq]
      dsimp only [gM]; norm_num
    have hint_gM : Integrable (fun u : Fin 2 → unitInterval ↦ gM (u 0) (u 1)) volume := by
      refine hint_min.congr ?_
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u _
      dsimp only [gM]; norm_num
    rw [integral_congr_ae hcongr2, integral_cube_two hint_gM,
      frechetUpper_bivariate_integral_eq (r := 2) (s := 2) (by norm_num) (by norm_num)]
    simp only [prop3_1_xi]; norm_num
  refine ⟨μ, ν, inferInstance, inferInstance, inferInstance, inferInstance, hCν, hcdf 0, hcdf 1, ?_⟩
  rw [hccri_eq, show prop3_1_xi 2 2 2 = 1 / 14 by simp [prop3_1_xi]; norm_num,
    show prop3_1_psiStar_paper 2 2 2 = 1 / 18 by simp [prop3_1_psiStar_paper]; norm_num,
    show renyiFactor 2 = -1 by rw [renyiFactor_def]; norm_num]
  linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 18) (by norm_num : (1 / 18 : ℝ) < 1 / 14)]

end Papers.arxiv_2502_17215
