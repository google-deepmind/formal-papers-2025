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

public import Papers.arxiv_2502_17215.Basic
public import Papers.arxiv_2502_17215.Cumulative

import PaperLib.Probability.Copula.Archimedean.StrictLaplace
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multivariate Co-Copula and Dual Copula Rényi Inaccuracy Measures

This module formalizes Section 5 of Saha and Kayal, *Multivariate Rényi inaccuracy measures based
on copulas: properties and application* (arXiv:2502.17215v1):

1. **Measures (`eq5.1`–`eq5.2`)**: `coCri`, `coCre`, `dcri`, and `dcre`, with identical-law and
   identical-marginal specializations (`coCri_self_eq_coCre`, `dcri_self_eq_dcre`,
   `coCri_eq_of_map_eval_eq`, `dcri_eq_of_map_eval_eq`) and unconditional integrability for `γ > 1`
   (`integrable_coCri_of_one_lt`, `integrable_dcri_of_one_lt`).
2. **Bivariate Joe copula and Example 5.1 (`eq5.5*`, `eq5.6*`)**: construction of `joeCopula2` for
   `θ ≥ 1` via `IsStrictLaplaceGenerator` and `Copula.ofStrictLaplace`, co-copula and dual copula
   evaluations for `joeCopula2` and `amhCopula`, explicit integral identities `coCri_joe_amh_exp_eq`
   and `dcri_joe_amh_exp_eq` for all `γ > 0`, and witnesses `example5_1_eq5_6_sign_erratum` and
   `example5_1_dcri_counterexample` for the denominator sign in `eq5.6*`.
3. **Lower-orthant comparisons for `CoCRI` (Propositions 5.1–5.2)**:
   `prop5_1_of_one_lt_of_map_eval_eq`, `prop5_1_repaired_of_lt_one_of_map_eval_eq`, `prop5_2`,
   plus `prop5_1_A_counterexample` (unconstrained marginals) and `prop5_1_B_counterexample`
   (`0 < γ < 1`).
4. **Upper-orthant comparisons for `DCRI` (Propositions 5.3–5.4)**:
   `prop5_3_of_one_lt`, `prop5_3_of_lt_one`, and `prop5_4`.

## Main declarations

* `Papers.«arxiv-2502.17215».coCri`, `Papers.«arxiv-2502.17215».coCre`,
  `Papers.«arxiv-2502.17215».dcri`, `Papers.«arxiv-2502.17215».dcre`,
  `Papers.«arxiv-2502.17215».integrable_coCri_of_one_lt`,
  `Papers.«arxiv-2502.17215».integrable_dcri_of_one_lt`.
* `Papers.«arxiv-2502.17215».joeGen`, `Papers.«arxiv-2502.17215».isStrictLaplaceGenerator_joeGen`,
  `Papers.«arxiv-2502.17215».joeCopula2`, `Papers.«arxiv-2502.17215».joeCopula2_apply`,
  `Papers.«arxiv-2502.17215».coCri_joe_amh_exp_eq`,
  `Papers.«arxiv-2502.17215».dcri_joe_amh_exp_eq`,
  `Papers.«arxiv-2502.17215».example5_1_eq5_6_sign_erratum`,
  `Papers.«arxiv-2502.17215».example5_1_dcri_counterexample`.
* `Papers.«arxiv-2502.17215».prop5_1_of_one_lt_of_map_eval_eq`,
  `Papers.«arxiv-2502.17215».prop5_1_repaired_of_lt_one_of_map_eval_eq`,
  `Papers.«arxiv-2502.17215».prop5_1_A_counterexample`,
  `Papers.«arxiv-2502.17215».prop5_1_B_counterexample`,
  `Papers.«arxiv-2502.17215».prop5_2`,
  `Papers.«arxiv-2502.17215».prop5_3_of_one_lt`,
  `Papers.«arxiv-2502.17215».prop5_3_of_lt_one`,
  `Papers.«arxiv-2502.17215».prop5_4`.

## Source correspondence

* Section 5 (`eq5.1`–`eq5.2`): `coCri`, `dcri`, `coCre`, `dcre`, `coCri_eq_of_map_eval_eq`,
  `dcri_eq_of_map_eval_eq`, `coCri_self_eq_coCre`, `dcri_self_eq_dcre`.
* Example 5.1 (`eq5.5*`, `eq5.6*`): `joeCopula2`, `coCri_joe_amh_exp_eq`, `dcri_joe_amh_exp_eq`,
  `example5_1_dcri_counterexample`.
* Propositions 5.1–5.4:
  `prop5_1_of_one_lt_of_map_eval_eq`, `prop5_1_repaired_of_lt_one_of_map_eval_eq`,
  `prop5_1_A_counterexample`, `prop5_1_B_counterexample`, `prop5_2`, `prop5_3_of_one_lt`,
  `prop5_3_of_lt_one`, `prop5_4`.

## Formalization notes

* In `Example 5.1` (`eq5.6*`), the AMH dual copula denominator is printed as
  `1 + α (1 - u)^{λ₁} (1 - v)^{λ₂}`; since `C_Y(u, v) = u v / (1 - α (1 - u) (1 - v))`, the
  exact denominator is `1 - α (1 - u)^{λ₁} (1 - v)^{λ₂}` (`example5_1_eq5_6_sign_erratum`,
  `example5_1_dcri_counterexample`).
* In Proposition 5.1 (`CoCRI` under `X ≤_{LO} Y`), Part `(A)` (`γ > 1`) fails without equal
  marginals when `CoCRI` is evaluated via `G ∘ F⁻¹` as defined in (`eq5.1`)
  (`prop5_1_A_counterexample`), and Part `(B)` (`0 < γ < 1`) has the reversed inequality even
  under equal marginals (`prop5_1_B_counterexample`, repaired in
  `prop5_1_repaired_of_lt_one_of_map_eval_eq`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2502_17215

/-! ### 1. MCoCRI, MCoCRE, MDCRI, and MDCRE Definitions and Basic Identities -/

/-- Multivariate co-copula Rényi inaccuracy:
`CoCRI_γ(μ, ν) = ψ(γ) log ∫_{[0, 1]^d} C^*_μ(u) {C^*_ν(G(F⁻¹(u)))}^{γ - 1} du`. -/
@[nolint defsWithUnderscore]
def coCri {d : ℕ} (γ : ℝ) (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] : ℝ :=
  cubeRenyiInaccuracy γ (coCopula (multivariateSklarCopula μ))
    (fun u ↦ coCopula (multivariateSklarCopula ν)
      (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i))))

theorem coCri_def {d : ℕ} (γ : ℝ) (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] :
    coCri γ μ ν = cubeRenyiInaccuracy γ (coCopula (multivariateSklarCopula μ))
      (fun u ↦ coCopula (multivariateSklarCopula ν)
        (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)))) := (rfl)

/-- Multivariate co-copula Rényi entropy `CoCRE_γ(μ) = ψ(γ) log ∫ (C^*_μ(u))^γ du`. -/
@[nolint defsWithUnderscore]
def coCre {d : ℕ} (γ : ℝ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] : ℝ :=
  cubeRenyiInaccuracy γ (coCopula (multivariateSklarCopula μ))
    (coCopula (multivariateSklarCopula μ))

theorem coCre_def {d : ℕ} (γ : ℝ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    coCre γ μ = cubeRenyiInaccuracy γ (coCopula (multivariateSklarCopula μ))
      (coCopula (multivariateSklarCopula μ)) := (rfl)

/-- Multivariate dual copula Rényi inaccuracy:
`DCRI_γ(μ, ν) = ψ(γ) log ∫_{[0, 1]^d} C̃_μ(u) {C̃_ν(G(F⁻¹(u)))}^{γ - 1} du`. -/
@[nolint defsWithUnderscore]
def dcri {d : ℕ} (γ : ℝ) (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] : ℝ :=
  cubeRenyiInaccuracy γ (dualCopula (multivariateSklarCopula μ))
    (fun u ↦ dualCopula (multivariateSklarCopula ν)
      (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i))))

theorem dcri_def {d : ℕ} (γ : ℝ) (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] :
    dcri γ μ ν = cubeRenyiInaccuracy γ (dualCopula (multivariateSklarCopula μ))
      (fun u ↦ dualCopula (multivariateSklarCopula ν)
        (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)))) := (rfl)

/-- Multivariate dual copula Rényi entropy `DCRE_γ(μ) = ψ(γ) log ∫ (C̃_μ(u))^γ du`. -/
@[nolint defsWithUnderscore]
def dcre {d : ℕ} (γ : ℝ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] : ℝ :=
  cubeRenyiInaccuracy γ (dualCopula (multivariateSklarCopula μ))
    (dualCopula (multivariateSklarCopula μ))

theorem dcre_def {d : ℕ} (γ : ℝ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    dcre γ μ = cubeRenyiInaccuracy γ (dualCopula (multivariateSklarCopula μ))
      (dualCopula (multivariateSklarCopula μ)) := (rfl)

/-- Marginal equality simplification for `coCri`. -/
theorem coCri_eq_of_map_eval_eq {d : ℕ} (γ : ℝ) {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i)) :
    coCri γ μ ν = cubeRenyiInaccuracy γ (coCopula (multivariateSklarCopula μ))
      (coCopula (multivariateSklarCopula ν)) := by
  rw [coCri_def, cubeRenyiInaccuracy_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def,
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

/-- Identical-law specialization for `coCri`. -/
theorem coCri_self_eq_coCre {d : ℕ} (γ : ℝ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    coCri γ μ μ = coCre γ μ :=
  coCri_eq_of_map_eval_eq γ fun _ ↦ rfl

/-- Marginal equality simplification for `dcri`. -/
theorem dcri_eq_of_map_eval_eq {d : ℕ} (γ : ℝ) {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i)) :
    dcri γ μ ν = cubeRenyiInaccuracy γ (dualCopula (multivariateSklarCopula μ))
      (dualCopula (multivariateSklarCopula ν)) := by
  rw [dcri_def, cubeRenyiInaccuracy_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def,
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

/-- Identical-law specialization for `dcri`. -/
theorem dcri_self_eq_dcre {d : ℕ} (γ : ℝ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    dcri γ μ μ = dcre γ μ :=
  dcri_eq_of_map_eval_eq γ fun _ ↦ rfl

private lemma coCopula_sklar_nonneg {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    (u : Fin d → unitInterval) : 0 ≤ coCopula (multivariateSklarCopula μ) u := by
  rw [coCopula_def, multivariateSklarCopula_apply]; exact sub_nonneg.mpr measureReal_le_one

private lemma coCopula_sklar_le_one {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    (u : Fin d → unitInterval) : coCopula (multivariateSklarCopula μ) u ≤ 1 := by
  rw [coCopula_def, multivariateSklarCopula_apply]; exact sub_le_self _ measureReal_nonneg

private lemma dualCopula_sklar_nonneg {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    (u : Fin d → unitInterval) : 0 ≤ dualCopula (multivariateSklarCopula μ) u := by
  cases d with
  | zero =>
    rw [dualCopula_def, MultivariateCopula.survival_apply, hyperrectVol_def,
      show (Finset.univ : Finset (Finset (Fin 0))) = {∅} by decide, Finset.sum_singleton]
    simp [multivariateSklarCopula_apply]
  | succ n =>
    rw [dualCopula_def]; exact sub_nonneg.mpr ((multivariateSklarCopula μ).survival.le_one _)

private lemma dualCopula_sklar_le_one {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    (u : Fin d → unitInterval) : dualCopula (multivariateSklarCopula μ) u ≤ 1 := by
  cases d with
  | zero =>
    rw [dualCopula_def, MultivariateCopula.survival_apply, hyperrectVol_def,
      show (Finset.univ : Finset (Finset (Fin 0))) = {∅} by decide, Finset.sum_singleton]
    simp [multivariateSklarCopula_apply]
  | succ n =>
    rw [dualCopula_def]; exact sub_le_self _ ((multivariateSklarCopula μ).survival.nonneg _)

/-- Unconditional integrability of the `CoCRI` integrand whenever `1 < γ`. -/
theorem integrable_coCri_of_one_lt {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] :
    Integrable (fun u : Fin d → unitInterval ↦
      coCopula (multivariateSklarCopula μ) u *
        coCopula (multivariateSklarCopula ν) (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume :=
  integrable_mul_rpow_of_one_lt hγ
    (measurable_coCopula _).aemeasurable
    ((measurable_coCopula _).comp (measurable_cdfUnit_quantile μ ν)).aemeasurable
    (ae_of_all _ fun _ ↦ ⟨coCopula_sklar_nonneg _ _, coCopula_sklar_le_one _ _⟩)
    (ae_of_all _ fun _ ↦ ⟨coCopula_sklar_nonneg _ _, coCopula_sklar_le_one _ _⟩)

/-- Unconditional integrability of the `DCRI` integrand whenever `1 < γ`. -/
theorem integrable_dcri_of_one_lt {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] :
    Integrable (fun u : Fin d → unitInterval ↦
      dualCopula (multivariateSklarCopula μ) u *
        dualCopula (multivariateSklarCopula ν) (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume :=
  integrable_mul_rpow_of_one_lt hγ
    (measurable_dualCopula _).aemeasurable
    ((measurable_dualCopula _).comp (measurable_cdfUnit_quantile μ ν)).aemeasurable
    (ae_of_all _ fun _ ↦ ⟨dualCopula_sklar_nonneg _ _, dualCopula_sklar_le_one _ _⟩)
    (ae_of_all _ fun _ ↦ ⟨dualCopula_sklar_nonneg _ _, dualCopula_sklar_le_one _ _⟩)

/-! ### 2. Bivariate Joe Copula and Example 5.1 (`eq5.5*` and `eq5.6*`) -/

/-- Strict Laplace generator of the Joe copula family (`θ ≥ 1`):
`ψ_θ(s) = 1 - (1 - e^{-s})^{1/θ}`. -/
@[nolint defsWithUnderscore] def joeGen (θ s : ℝ) : ℝ := 1 - (1 - Real.exp (-s)) ^ (1 / θ)

theorem joeGen_def (θ s : ℝ) : joeGen θ s = 1 - (1 - Real.exp (-s)) ^ (1 / θ) := (rfl)

/-- For every `θ ≥ 1`, `joeGen θ` is a strict Laplace-type generator on `[0, ∞)`. -/
theorem isStrictLaplaceGenerator_joeGen {θ : ℝ} (hθ : 1 ≤ θ) :
    IsStrictLaplaceGenerator (joeGen θ) := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  have hinv_pos : 0 < 1 / θ := one_div_pos.mpr hθ_pos
  have hinv_le : 1 / θ ≤ 1 := div_le_one_of_le₀ hθ hθ_pos.le
  rw [isStrictLaplaceGenerator_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [joeGen_def, neg_zero, Real.exp_zero, sub_self,
      Real.zero_rpow (one_div_ne_zero hθ_pos.ne'), sub_zero]
  · have hexp : Tendsto (fun s : ℝ ↦ 1 - Real.exp (-s)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero
    have hrpow : Tendsto (fun s : ℝ ↦ (1 - Real.exp (-s)) ^ (1 / θ)) atTop
        (𝓝 ((1 : ℝ) ^ (1 / θ))) :=
      (hexp.mono_right (by simp)).rpow_const (Or.inl (by norm_num))
    rw [show joeGen θ = fun s : ℝ ↦ 1 - (1 - Real.exp (-s)) ^ (1 / θ) from rfl]
    convert tendsto_const_nhds.sub hrpow; norm_num
  · exact (continuous_const.sub ((continuous_const.sub
      (Real.continuous_exp.comp continuous_neg)).rpow_const
      fun _ ↦ Or.inr hinv_pos.le)).continuousOn
  · intro s₁ hs₁ s₂ _ hlt
    have hnn : 0 ≤ 1 - Real.exp (-s₁) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs₁))
    have hlt_exp : 1 - Real.exp (-s₁) < 1 - Real.exp (-s₂) :=
      sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg hlt)) 1
    have hrpow : (1 - Real.exp (-s₁)) ^ (1 / θ) < (1 - Real.exp (-s₂)) ^ (1 / θ) :=
      Real.rpow_lt_rpow hnn hlt_exp hinv_pos
    simp only [joeGen_def]; linarith
  · have hcont : ContinuousOn (joeGen θ) (Set.Ici 0) :=
      (continuous_const.sub ((continuous_const.sub
        (Real.continuous_exp.comp continuous_neg)).rpow_const
        fun _ ↦ Or.inr hinv_pos.le)).continuousOn
    let jd : ℝ → ℝ := fun s ↦ -(1 / θ) * ((1 - Real.exp (-s)) ^ (1 / θ - 1) * Real.exp (-s))
    have hderiv (s : ℝ) (hs : s ∈ interior (Set.Ici (0 : ℝ))) :
        HasDerivAt (joeGen θ) (jd s) s := by
      rw [interior_Ici] at hs
      have hexp_lt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
      have hpos_base : 0 < 1 - Real.exp (-s) := sub_pos.mpr hexp_lt
      have hbase : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-s)) s := by
        simpa using ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_sub (1 : ℝ)
      have hrpow := hbase.rpow_const (p := 1 / θ) (Or.inl hpos_base.ne')
      have hsub := hrpow.const_sub (1 : ℝ)
      have hjd : -(Real.exp (-s) * (1 / θ) * (1 - Real.exp (-s)) ^ (1 / θ - 1)) = jd s := by
        dsimp only [jd]; ring
      exact hjd ▸ hsub
    have hdiff : DifferentiableOn ℝ (joeGen θ) (interior (Set.Ici 0)) :=
      fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn (deriv (joeGen θ)) (interior (Set.Ici 0)) := by
      intro s₁ hs₁ s₂ hs₂ hle
      rw [(hderiv s₁ hs₁).deriv, (hderiv s₂ hs₂).deriv]
      rw [interior_Ici] at hs₁ hs₂
      have hexp₁ : Real.exp (-s₁) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs₁)
      have hpos₁ : 0 < 1 - Real.exp (-s₁) := sub_pos.mpr hexp₁
      have hexp_le : Real.exp (-s₂) ≤ Real.exp (-s₁) := Real.exp_le_exp.mpr (neg_le_neg hle)
      have hbase_le : 1 - Real.exp (-s₁) ≤ 1 - Real.exp (-s₂) := sub_le_sub_left hexp_le 1
      have hrpow_le :
          (1 - Real.exp (-s₂)) ^ (1 / θ - 1) ≤ (1 - Real.exp (-s₁)) ^ (1 / θ - 1) :=
        Real.rpow_le_rpow_of_nonpos hpos₁ hbase_le (sub_nonpos.mpr hinv_le)
      have hprod_le : (1 - Real.exp (-s₂)) ^ (1 / θ - 1) * Real.exp (-s₂) ≤
          (1 - Real.exp (-s₁)) ^ (1 / θ - 1) * Real.exp (-s₁) :=
        mul_le_mul hrpow_le hexp_le (Real.exp_pos _).le (Real.rpow_nonneg hpos₁.le _)
      exact mul_le_mul_of_nonpos_left hprod_le (neg_nonpos.mpr hinv_pos.le)
    exact MonotoneOn.convexOn_of_deriv (convex_Ici 0) hcont hdiff hmono

private lemma strictLaplaceInv_joeGen {θ : ℝ} (hθ : 1 ≤ θ) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    strictLaplaceInv (joeGen θ) u = -Real.log (1 - (1 - u) ^ θ) := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  have h1u0 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have h1u1 : 1 - u < 1 := sub_lt_self 1 hu.1
  have hrpow_lt : (1 - u) ^ θ < 1 := Real.rpow_lt_one h1u0 h1u1 hθ_pos
  have hrpow_nn : 0 ≤ (1 - u) ^ θ := Real.rpow_nonneg h1u0 _
  have harg_pos : 0 < 1 - (1 - u) ^ θ := sub_pos.mpr hrpow_lt
  have harg_le : 1 - (1 - u) ^ θ ≤ 1 := sub_le_self 1 hrpow_nn
  let s := -Real.log (1 - (1 - u) ^ θ)
  have hs0 : 0 ≤ s := neg_nonneg.mpr (Real.log_nonpos harg_pos.le harg_le)
  have hval : joeGen θ s = u := by
    simp only [joeGen_def, s, neg_neg, Real.exp_log harg_pos]
    rw [show 1 - (1 - (1 - u) ^ θ) = (1 - u) ^ θ by ring,
      ← Real.rpow_mul h1u0, mul_one_div_cancel hθ_pos.ne', Real.rpow_one]
    ring
  have hres := strictLaplaceInv_apply_self (isStrictLaplaceGenerator_joeGen hθ) hs0
  rwa [hval] at hres

/-- Bivariate Joe copula (`θ ≥ 1`):
`C^{Joe}_θ(u, v) = 1 - (1 - [1 - (1 - u)^θ] [1 - (1 - v)^θ])^{1/θ}`. -/
@[nolint defsWithUnderscore] def joeCopula2 (θ : ℝ) (hθ : 1 ≤ θ) : MultivariateCopula 2 :=
  MultivariateCopula.equivBivariate.symm
    (Copula.ofStrictLaplace (joeGen θ) (isStrictLaplaceGenerator_joeGen hθ))

theorem joeCopula2_def (θ : ℝ) (hθ : 1 ≤ θ) :
    joeCopula2 θ hθ = MultivariateCopula.equivBivariate.symm
      (Copula.ofStrictLaplace (joeGen θ) (isStrictLaplaceGenerator_joeGen hθ)) := (rfl)

/-- Closed-form evaluation of `joeCopula2` on `[0, 1]^2`. -/
theorem joeCopula2_apply (θ : ℝ) (hθ : 1 ≤ θ) (u : Fin 2 → unitInterval) :
    joeCopula2 θ hθ u =
      1 - (1 - (1 - (1 - (u 0 : ℝ)) ^ θ) * (1 - (1 - (u 1 : ℝ)) ^ θ)) ^ (1 / θ) := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  rw [joeCopula2_def, MultivariateCopula.equivBivariate_symm_apply,
    Copula.ofStrictLaplace_apply]
  rcases eq_or_lt_of_le (u 0).2.1 with h0 | hu0
  · simp [← h0, strictArchimedeanOp_def, Real.one_rpow]
  · rcases eq_or_lt_of_le (u 1).2.1 with h1 | hu1
    · simp [← h1, strictArchimedeanOp_def, Real.one_rpow]
    · have ha0 : 0 < 1 - (1 - (u 0 : ℝ)) ^ θ :=
        sub_pos.mpr (Real.rpow_lt_one (sub_nonneg.mpr (u 0).2.2) (sub_lt_self 1 hu0) hθ_pos)
      have ha1 : 0 < 1 - (1 - (u 1 : ℝ)) ^ θ :=
        sub_pos.mpr (Real.rpow_lt_one (sub_nonneg.mpr (u 1).2.2) (sub_lt_self 1 hu1) hθ_pos)
      rw [strictArchimedeanOp_of_pos _ hu0 hu1,
        strictLaplaceInv_joeGen hθ ⟨hu0, (u 0).2.2⟩,
        strictLaplaceInv_joeGen hθ ⟨hu1, (u 1).2.2⟩,
        joeGen_def]
      rw [show -(-Real.log (1 - (1 - (u 0 : ℝ)) ^ θ) + -Real.log (1 - (1 - (u 1 : ℝ)) ^ θ)) =
          Real.log (1 - (1 - (u 0 : ℝ)) ^ θ) + Real.log (1 - (1 - (u 1 : ℝ)) ^ θ) by ring,
        Real.exp_add, Real.exp_log ha0, Real.exp_log ha1]

/-- Exact co-copula formula for `joeCopula2`:
`C^*_{Joe, θ}(u, v) = [1 - (1 - u^θ)(1 - v^θ)]^{1/θ}`. -/
theorem coCopula_joeCopula2 (θ : ℝ) (hθ : 1 ≤ θ) (u : Fin 2 → unitInterval) :
    coCopula (joeCopula2 θ hθ) u =
      (1 - (1 - (u 0 : ℝ) ^ θ) * (1 - (u 1 : ℝ) ^ θ)) ^ (1 / θ) := by
  rw [coCopula_def, joeCopula2_apply]
  simp only [unitInterval.coe_symm_eq, sub_sub_cancel]

/-- Exact dual copula formula for `joeCopula2`:
`C̃_{Joe, θ}(u, v) = u + v - 1 + [1 - (1 - (1 - u)^θ)(1 - (1 - v)^θ)]^{1/θ}`. -/
theorem dualCopula_joeCopula2 (θ : ℝ) (hθ : 1 ≤ θ) (u : Fin 2 → unitInterval) :
    dualCopula (joeCopula2 θ hθ) u =
      (u 0 : ℝ) + (u 1 : ℝ) - 1 +
        (1 - (1 - (1 - (u 0 : ℝ)) ^ θ) * (1 - (1 - (u 1 : ℝ)) ^ θ)) ^ (1 / θ) := by
  have hu_eq : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  rw [hu_eq, dualCopula_two_eq, Copula.dual_apply, MultivariateCopula.equivBivariate_apply,
    joeCopula2_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Exact co-copula formula for `amhCopula`. -/
theorem coCopula_amhCopula {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (u : Fin 2 → unitInterval) :
    coCopula (amhCopula α hα) u =
      1 - ((1 - (u 0 : ℝ)) * (1 - (u 1 : ℝ))) / (1 - α * (u 0 : ℝ) * (u 1 : ℝ)) := by
  rw [coCopula_def, amhCopula_apply α hα]
  simp only [unitInterval.coe_symm_eq, sub_sub_cancel]

/-- Exact dual copula formula for `amhCopula`. -/
theorem dualCopula_amhCopula {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (u : Fin 2 → unitInterval) :
    dualCopula (amhCopula α hα) u =
      (u 0 : ℝ) + (u 1 : ℝ) -
        ((u 0 : ℝ) * (u 1 : ℝ)) / (1 - α * (1 - (u 0 : ℝ)) * (1 - (u 1 : ℝ))) := by
  have hu_eq : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  rw [hu_eq, dualCopula_two_eq, Copula.dual_apply, MultivariateCopula.equivBivariate_apply,
    amhCopula_apply α hα]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma coCopula_frechetUpper_two_apply (u : Fin 2 → unitInterval) :
    coCopula (MultivariateCopula.frechetUpper 2) u = max (u 0 : ℝ) (u 1 : ℝ) := by
  rw [coCopula_frechetUpper]
  refine le_antisymm ?_ ?_
  · exact (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
  · exact max_le (Finset.le_sup' (fun i : Fin 2 ↦ (u i : ℝ)) (Finset.mem_univ 0))
      (Finset.le_sup' (fun i : Fin 2 ↦ (u i : ℝ)) (Finset.mem_univ 1))

private lemma max_le_coCopula_two (C : MultivariateCopula 2) (w : Fin 2 → unitInterval) :
    max (w 0 : ℝ) (w 1 : ℝ) ≤ coCopula C w :=
  (coCopula_frechetUpper_two_apply w).symm.trans_le (coCopula_anti_copula C.le_frechetUpper w)

private lemma coCopula_two_le_add (C : MultivariateCopula 2) (w : Fin 2 → unitInterval) :
    coCopula C w ≤ (w 0 : ℝ) + (w 1 : ℝ) := by
  have hlow := C.frechetLowerFun_le (fun i ↦ unitInterval.symm (w i))
  rw [frechetLowerFun_def, Fin.sum_univ_two, unitInterval.coe_symm_eq,
    unitInterval.coe_symm_eq, Nat.cast_ofNat] at hlow
  have hle := (le_max_left _ 0).trans hlow
  rw [coCopula_def]
  linarith

private lemma max_le_dualCopula_two (C : MultivariateCopula 2) (w : Fin 2 → unitInterval) :
    max (w 0 : ℝ) (w 1 : ℝ) ≤ dualCopula C w := by
  rw [dualCopula_eq_coCopula_survival]; exact max_le_coCopula_two C.survival w

private lemma dualCopula_two_le_add (C : MultivariateCopula 2) (w : Fin 2 → unitInterval) :
    dualCopula C w ≤ (w 0 : ℝ) + (w 1 : ℝ) := by
  rw [dualCopula_eq_coCopula_survival]; exact coCopula_two_le_add C.survival w

private lemma integrable_coCopula_two_exp {γ lam₁ lam₂ : ℝ} (hγ : 0 < γ)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (C₁ C₂ : MultivariateCopula 2)
    (μ ν : Measure (Fin 2 → ℝ))
    (hF₀ : μ.map (fun x ↦ x 0) = expMeasure 1) (hF₁ : μ.map (fun x ↦ x 1) = expMeasure 1)
    (hG₀ : ν.map (fun x ↦ x 0) = expMeasure lam₁) (hG₁ : ν.map (fun x ↦ x 1) = expMeasure lam₂) :
    Integrable (fun p : Fin 2 → unitInterval ↦
      coCopula C₁ p *
        coCopula C₂ (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (p i))) ^ (γ - 1)) volume := by
  have hmeas : AEStronglyMeasurable (fun p : Fin 2 → unitInterval ↦
      coCopula C₁ p * coCopula C₂ (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (p i))) ^ (γ - 1)) volume :=
    ((measurable_coCopula C₁).mul
      (((measurable_coCopula C₂).comp
        (measurable_cdfUnit_quantile μ ν)).pow_const _)).aestronglyMeasurable
  let c : ℝ := min (min lam₁ 1) (min lam₂ 1)
  have hc : 0 < c := lt_min (lt_min hlam₁ zero_lt_one) (lt_min hlam₂ zero_lt_one)
  refine Integrable.of_bound hmeas (max 1 (2 * c ^ (γ - 1))) ?_
  filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with p hp
  let m : ℝ := max (p 0 : ℝ) (p 1 : ℝ)
  have hm_pos : 0 < m := lt_max_of_lt_left (hp 0).1
  have hm_lt1 : m < 1 := max_lt (hp 0).2 (hp 1).2
  let w : Fin 2 → unitInterval :=
    fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (p i))
  have hw₀ : c * (p 0 : ℝ) ≤ (w 0 : ℝ) := by
    have hq : (w 0 : ℝ) = 1 - (1 - (p 0 : ℝ)) ^ lam₁ := by
      dsimp only [w]; rw [hG₀, hF₀]; exact cdfUnit_expMeasure_quantile_one hlam₁ (hp 0)
    rw [hq]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hp 0).1.le).trans
      (one_sub_rpow_ge_min_mul hlam₁ (hp 0).1.le (hp 0).2.le)
  have hw₁ : c * (p 1 : ℝ) ≤ (w 1 : ℝ) := by
    have hq : (w 1 : ℝ) = 1 - (1 - (p 1 : ℝ)) ^ lam₂ := by
      dsimp only [w]; rw [hG₁, hF₁]; exact cdfUnit_expMeasure_quantile_one hlam₂ (hp 1)
    rw [hq]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hp 1).1.le).trans
      (one_sub_rpow_ge_min_mul hlam₂ (hp 1).1.le (hp 1).2.le)
  have hcm_le : c * m ≤ max (w 0 : ℝ) (w 1 : ℝ) := by
    rcases max_choice (p 0 : ℝ) (p 1 : ℝ) with hm | hm <;> dsimp only [m] <;> rw [hm]
    · exact hw₀.trans (le_max_left _ _)
    · exact hw₁.trans (le_max_right _ _)
  have hA_ge : c * m ≤ coCopula C₂ w := hcm_le.trans (max_le_coCopula_two C₂ w)
  have hcm_pos : 0 < c * m := mul_pos hc hm_pos
  have hA_pos : 0 < coCopula C₂ w := hcm_pos.trans_le hA_ge
  have hA_le1 : coCopula C₂ w ≤ 1 := coCopula_le_one C₂ w
  have hJ_nn : 0 ≤ coCopula C₁ p := coCopula_nonneg C₁ p
  have hJ_le2m : coCopula C₁ p ≤ 2 * m := by
    have hadd := coCopula_two_le_add C₁ p
    have h0 : (p 0 : ℝ) ≤ m := le_max_left _ _
    have h1 : (p 1 : ℝ) ≤ m := le_max_right _ _
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg hJ_nn (Real.rpow_nonneg hA_pos.le _))]
  rcases le_or_gt 1 γ with hγ1 | hγ1
  · have hrp : coCopula C₂ w ^ (γ - 1) ≤ 1 :=
      Real.rpow_le_one hA_pos.le hA_le1 (sub_nonneg.mpr hγ1)
    exact ((mul_le_of_le_one_right hJ_nn hrp).trans (coCopula_le_one C₁ p)).trans (le_max_left _ _)
  · have hrp : coCopula C₂ w ^ (γ - 1) ≤ c ^ (γ - 1) * m ^ (γ - 1) :=
      (Real.rpow_le_rpow_of_nonpos hcm_pos hA_ge (sub_nonpos.mpr hγ1.le)).trans_eq
        (Real.mul_rpow hc.le hm_pos.le)
    have hprod : coCopula C₁ p * coCopula C₂ w ^ (γ - 1) ≤ 2 * c ^ (γ - 1) * m ^ γ := by
      calc coCopula C₁ p * coCopula C₂ w ^ (γ - 1)
          ≤ (2 * m) * (c ^ (γ - 1) * m ^ (γ - 1)) :=
            mul_le_mul hJ_le2m hrp (Real.rpow_nonneg hA_pos.le _) (by positivity)
        _ = 2 * c ^ (γ - 1) * (m ^ (1 : ℝ) * m ^ (γ - 1)) := by rw [Real.rpow_one]; ring
        _ = 2 * c ^ (γ - 1) * m ^ γ := by rw [← Real.rpow_add hm_pos]; ring_nf
    have hle_c : coCopula C₁ p * coCopula C₂ w ^ (γ - 1) ≤ 2 * c ^ (γ - 1) :=
      hprod.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hm_pos.le hm_lt1.le hγ.le) (by positivity)).trans_eq (mul_one _))
    exact hle_c.trans (le_max_right _ _)

/-- Explicit double-integral evaluation of `CoCRI_γ(μ, ν)` (`0 < γ`) when `μ` has bivariate Joe
copula `θ ≥ 1` with `Exp(1)` marginals and `ν` has AMH copula `α ∈ [-1, 1]` with
`Exp(λ₁), Exp(λ₂)` marginals (`λ₁, λ₂ > 0`). -/
theorem coCri_joe_amh_exp_eq {γ θ α lam₁ lam₂ : ℝ} (hγ : 0 < γ) (hθ : 1 ≤ θ)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hCμ : multivariateSklarCopula μ = joeCopula2 θ hθ)
    (hCν : multivariateSklarCopula ν = amhCopula α hα)
    (hF₀ : μ.map (fun x ↦ x 0) = expMeasure 1) (hF₁ : μ.map (fun x ↦ x 1) = expMeasure 1)
    (hG₀ : ν.map (fun x ↦ x 0) = expMeasure lam₁) (hG₁ : ν.map (fun x ↦ x 1) = expMeasure lam₂) :
    coCri γ μ ν = renyiFactor γ * Real.log (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (1 - (1 - u ^ θ) * (1 - v ^ θ)) ^ (1 / θ) *
        (1 - ((1 - u) ^ lam₁ * (1 - v) ^ lam₂) /
          (1 - α * (1 - (1 - u) ^ lam₁) * (1 - (1 - v) ^ lam₂))) ^ (γ - 1)) := by
  let g : ℝ → ℝ → ℝ := fun u v ↦
    (1 - (1 - u ^ θ) * (1 - v ^ θ)) ^ (1 / θ) *
      (1 - ((1 - u) ^ lam₁ * (1 - v) ^ lam₂) /
        (1 - α * (1 - (1 - u) ^ lam₁) * (1 - (1 - v) ^ lam₂))) ^ (γ - 1)
  rw [coCri_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def, hCμ, hCν]
  congr 2
  have hcongr : (fun p : Fin 2 → unitInterval ↦
      coCopula (joeCopula2 θ hθ) p *
        coCopula (amhCopula α hα) (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (p i))) ^ (γ - 1)) =ᵐ[volume]
      (fun p : Fin 2 → unitInterval ↦ g (p 0) (p 1)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with p hp
    have hq₀ : (cdfUnit (ν.map fun y ↦ y 0) ((μ.map fun y ↦ y 0).quantile (p 0)) : ℝ) =
        1 - (1 - (p 0 : ℝ)) ^ lam₁ := by
      rw [hG₀, hF₀]; exact cdfUnit_expMeasure_quantile_one hlam₁ (hp 0)
    have hq₁ : (cdfUnit (ν.map fun y ↦ y 1) ((μ.map fun y ↦ y 1).quantile (p 1)) : ℝ) =
        1 - (1 - (p 1 : ℝ)) ^ lam₂ := by
      rw [hG₁, hF₁]; exact cdfUnit_expMeasure_quantile_one hlam₂ (hp 1)
    rw [coCopula_joeCopula2, coCopula_amhCopula hα, hq₀, hq₁]
    simp only [g, sub_sub_cancel]
  have hint_g : Integrable (fun p : Fin 2 → unitInterval ↦ g (p 0) (p 1)) volume :=
    (integrable_coCopula_two_exp hγ hlam₁ hlam₂ (joeCopula2 θ hθ) (amhCopula α hα)
      μ ν hF₀ hF₁ hG₀ hG₁).congr hcongr
  rw [integral_congr_ae hcongr, integral_cube_two hint_g]

/-- Explicit double-integral evaluation of `DCRI_γ(μ, ν)` (`0 < γ`) when `μ` has bivariate Joe
copula `θ ≥ 1` with `Exp(1)` marginals and `ν` has AMH copula `α ∈ [-1, 1]` with
`Exp(λ₁), Exp(λ₂)` marginals (`λ₁, λ₂ > 0`), with exact AMH dual-copula denominator
`1 - α (1 - u)^{λ₁} (1 - v)^{λ₂}`. -/
theorem dcri_joe_amh_exp_eq {γ θ α lam₁ lam₂ : ℝ} (hγ : 0 < γ) (hθ : 1 ≤ θ)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hCμ : multivariateSklarCopula μ = joeCopula2 θ hθ)
    (hCν : multivariateSklarCopula ν = amhCopula α hα)
    (hF₀ : μ.map (fun x ↦ x 0) = expMeasure 1) (hF₁ : μ.map (fun x ↦ x 1) = expMeasure 1)
    (hG₀ : ν.map (fun x ↦ x 0) = expMeasure lam₁) (hG₁ : ν.map (fun x ↦ x 1) = expMeasure lam₂) :
    dcri γ μ ν = renyiFactor γ * Real.log (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (u + v - 1 + (1 - (1 - (1 - u) ^ θ) * (1 - (1 - v) ^ θ)) ^ (1 / θ)) *
        (2 - (1 - u) ^ lam₁ - (1 - v) ^ lam₂ -
          ((1 - (1 - u) ^ lam₁) * (1 - (1 - v) ^ lam₂)) /
            (1 - α * (1 - u) ^ lam₁ * (1 - v) ^ lam₂)) ^ (γ - 1)) := by
  let g : ℝ → ℝ → ℝ := fun u v ↦
    (u + v - 1 + (1 - (1 - (1 - u) ^ θ) * (1 - (1 - v) ^ θ)) ^ (1 / θ)) *
      (2 - (1 - u) ^ lam₁ - (1 - v) ^ lam₂ -
        ((1 - (1 - u) ^ lam₁) * (1 - (1 - v) ^ lam₂)) /
          (1 - α * (1 - u) ^ lam₁ * (1 - v) ^ lam₂)) ^ (γ - 1)
  rw [dcri_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def, hCμ, hCν]
  congr 2
  have hcongr : (fun p : Fin 2 → unitInterval ↦
      dualCopula (joeCopula2 θ hθ) p *
        dualCopula (amhCopula α hα) (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (p i))) ^ (γ - 1)) =ᵐ[volume]
      (fun p : Fin 2 → unitInterval ↦ g (p 0) (p 1)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with p hp
    have hq₀ : (cdfUnit (ν.map fun y ↦ y 0) ((μ.map fun y ↦ y 0).quantile (p 0)) : ℝ) =
        1 - (1 - (p 0 : ℝ)) ^ lam₁ := by
      rw [hG₀, hF₀]; exact cdfUnit_expMeasure_quantile_one hlam₁ (hp 0)
    have hq₁ : (cdfUnit (ν.map fun y ↦ y 1) ((μ.map fun y ↦ y 1).quantile (p 1)) : ℝ) =
        1 - (1 - (p 1 : ℝ)) ^ lam₂ := by
      rw [hG₁, hF₁]; exact cdfUnit_expMeasure_quantile_one hlam₂ (hp 1)
    rw [dualCopula_joeCopula2, dualCopula_amhCopula hα, hq₀, hq₁]
    simp only [g, sub_sub_cancel]
    ring_nf
  have hint_Φ : Integrable (fun p : Fin 2 → unitInterval ↦
      dualCopula (joeCopula2 θ hθ) p *
        dualCopula (amhCopula α hα) (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (p i))) ^ (γ - 1)) volume := by
    simp_rw [dualCopula_eq_coCopula_survival]
    exact integrable_coCopula_two_exp hγ hlam₁ hlam₂ (joeCopula2 θ hθ).survival
      (amhCopula α hα).survival μ ν hF₀ hF₁ hG₀ hG₁
  have hint_g : Integrable (fun p : Fin 2 → unitInterval ↦ g (p 0) (p 1)) volume :=
    hint_Φ.congr hcongr
  rw [integral_congr_ae hcongr, integral_cube_two hint_g]

/-- Pointwise witness for the AMH dual-copula denominator sign: at `α = 1/2`, `u = v = 1/2`, and
`λ₁ = λ₂ = 1`, `dualCopula (amhCopula (1/2) _) u` equals `5/7`, whereas replacing `-` by `+` in
the denominator yields `7/9`. -/
theorem example5_1_eq5_6_sign_erratum :
    let u : Fin 2 → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    dualCopula (amhCopula (1 / 2) (by norm_num)) u ≠
      2 - (1 - (u 0 : ℝ)) ^ (1 : ℝ) - (1 - (u 1 : ℝ)) ^ (1 : ℝ) -
        ((1 - (1 - (u 0 : ℝ)) ^ (1 : ℝ)) * (1 - (1 - (u 1 : ℝ)) ^ (1 : ℝ))) /
          (1 + (1 / 2 : ℝ) * (1 - (u 0 : ℝ)) ^ (1 : ℝ) * (1 - (u 1 : ℝ)) ^ (1 : ℝ)) := by
  intro u
  rw [dualCopula_amhCopula (α := 1 / 2) (by norm_num) u]
  simp [u]; norm_num

private lemma integral_pos_and_lt_of_ae {d : ℕ} {f g : (Fin d → unitInterval) → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hae : ∀ᵐ u ∂volume, 0 < f u ∧ f u < g u) :
    0 < (∫ u, f u) ∧ (∫ u, f u) < ∫ u, g u := by
  have h1 := cubeRenyiIntegral_pos_of_ae_pos (γ := 2) (K₁ := f) (K₂ := fun _ ↦ 1)
    (by simpa using hf) (hae.mono fun _ h ↦ h.1) (ae_of_all _ fun _ ↦ one_pos)
  have h2 := cubeRenyiIntegral_pos_of_ae_pos (γ := 2) (K₁ := fun u ↦ g u - f u) (K₂ := fun _ ↦ 1)
    (by simpa [Pi.sub_def] using hg.sub hf) (hae.mono fun _ h ↦ sub_pos.mpr h.2)
    (ae_of_all _ fun _ ↦ one_pos)
  simp only [cubeRenyiIntegral_def, Real.one_rpow, mul_one] at h1 h2
  rw [integral_sub hg hf, sub_pos] at h2
  exact ⟨h1, h2⟩

private def dcriSignIntegrandMinus (u v : ℝ) : ℝ :=
  (u + v - 1 + (1 - (1 - (1 - u) ^ (1 : ℝ)) * (1 - (1 - v) ^ (1 : ℝ))) ^ (1 / (1 : ℝ))) *
    (2 - (1 - u) ^ (1 : ℝ) - (1 - v) ^ (1 : ℝ) -
      ((1 - (1 - u) ^ (1 : ℝ)) * (1 - (1 - v) ^ (1 : ℝ))) /
        (1 - (1 / 2 : ℝ) * (1 - u) ^ (1 : ℝ) * (1 - v) ^ (1 : ℝ))) ^ ((2 : ℝ) - 1)

private def dcriSignIntegrandPlus (u v : ℝ) : ℝ :=
  (u + v - 1 + (1 - (1 - (1 - u) ^ (1 : ℝ)) * (1 - (1 - v) ^ (1 : ℝ))) ^ (1 / (1 : ℝ))) *
    (2 - (1 - u) ^ (1 : ℝ) - (1 - v) ^ (1 : ℝ) -
      ((1 - (1 - u) ^ (1 : ℝ)) * (1 - (1 - v) ^ (1 : ℝ))) /
        (1 + (1 / 2 : ℝ) * (1 - u) ^ (1 : ℝ) * (1 - v) ^ (1 : ℝ))) ^ ((2 : ℝ) - 1)

private lemma dcriSignIntegrand_eq (u v : ℝ) :
    dcriSignIntegrandMinus u v =
        (u + v - u * v) * (u + v - (u * v) / (1 - (1 / 2 : ℝ) * (1 - u) * (1 - v))) ∧
      dcriSignIntegrandPlus u v =
        (u + v - u * v) * (u + v - (u * v) / (1 + (1 / 2 : ℝ) * (1 - u) * (1 - v))) := by
  dsimp only [dcriSignIntegrandMinus, dcriSignIntegrandPlus]
  rw [one_div_one, show (2 : ℝ) - 1 = 1 by norm_num]
  simp only [Real.rpow_one]
  exact ⟨by ring, by ring⟩

private lemma dcriSignIntegrand_integrable_and_lt :
    Integrable (fun p : Fin 2 → unitInterval ↦ dcriSignIntegrandMinus (p 0) (p 1)) volume ∧
    Integrable (fun p : Fin 2 → unitInterval ↦ dcriSignIntegrandPlus (p 0) (p 1)) volume ∧
    0 < (∫ p : Fin 2 → unitInterval, dcriSignIntegrandMinus (p 0) (p 1)) ∧
    (∫ p : Fin 2 → unitInterval, dcriSignIntegrandMinus (p 0) (p 1)) <
      ∫ p : Fin 2 → unitInterval, dcriSignIntegrandPlus (p 0) (p 1) := by
  have hden_m (p : Fin 2 → unitInterval) :
      0 < 1 - (1 / 2 : ℝ) * (1 - (p 0 : ℝ)) * (1 - (p 1 : ℝ)) := by
    have hw : (1 - (p 0 : ℝ)) * (1 - (p 1 : ℝ)) ≤ 1 := by
      nlinarith [(p 0).2.1, (p 0).2.2, (p 1).2.1, (p 1).2.2]
    linarith
  have hden_p (p : Fin 2 → unitInterval) :
      1 ≤ 1 + (1 / 2 : ℝ) * (1 - (p 0 : ℝ)) * (1 - (p 1 : ℝ)) := by
    have hw := mul_nonneg (sub_nonneg.mpr (p 0).2.2) (sub_nonneg.mpr (p 1).2.2)
    linarith
  have hcu : Continuous (fun p : Fin 2 → unitInterval ↦ (p 0 : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply 0)
  have hcv : Continuous (fun p : Fin 2 → unitInterval ↦ (p 1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply 1)
  have hcont_m : Continuous
      (fun p : Fin 2 → unitInterval ↦ dcriSignIntegrandMinus (p 0) (p 1)) := by
    simp_rw [(dcriSignIntegrand_eq _ _).1]
    refine ((hcu.add hcv).sub (hcu.mul hcv)).mul
      ((hcu.add hcv).sub ((hcu.mul hcv).div ?_ fun p ↦ (hden_m p).ne'))
    exact continuous_const.sub
      ((continuous_const.mul (continuous_const.sub hcu)).mul (continuous_const.sub hcv))
  have hcont_p : Continuous
      (fun p : Fin 2 → unitInterval ↦ dcriSignIntegrandPlus (p 0) (p 1)) := by
    simp_rw [(dcriSignIntegrand_eq _ _).2]
    refine ((hcu.add hcv).sub (hcu.mul hcv)).mul ((hcu.add hcv).sub
      ((hcu.mul hcv).div ?_ fun p ↦ (zero_lt_one.trans_le (hden_p p)).ne'))
    exact continuous_const.add
      ((continuous_const.mul (continuous_const.sub hcu)).mul (continuous_const.sub hcv))
  have hint_m : Integrable (fun p : Fin 2 → unitInterval ↦
      dcriSignIntegrandMinus (p 0) (p 1)) volume :=
    hcont_m.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_p : Integrable (fun p : Fin 2 → unitInterval ↦
      dcriSignIntegrandPlus (p 0) (p 1)) volume :=
    hcont_p.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hint_m, hint_p, integral_pos_and_lt_of_ae hint_m hint_p ?_⟩
  filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with p hp
  rw [(dcriSignIntegrand_eq _ _).1, (dcriSignIntegrand_eq _ _).2]
  have hu0 : 0 < (p 0 : ℝ) := (hp 0).1
  have hu1 : 0 < 1 - (p 0 : ℝ) := sub_pos.mpr (hp 0).2
  have hv0 : 0 < (p 1 : ℝ) := (hp 1).1
  have hv1 : 0 < 1 - (p 1 : ℝ) := sub_pos.mpr (hp 1).2
  have hJ : 0 < (p 0 : ℝ) + p 1 - (p 0 : ℝ) * p 1 := by nlinarith
  have hd := hden_m p
  have hnum : 0 < ((p 0 : ℝ) + p 1) * (1 - (1 / 2 : ℝ) * (1 - p 0) * (1 - p 1)) -
      (p 0 : ℝ) * p 1 := by
    have hid : ((p 0 : ℝ) + p 1) * (1 - (1 / 2 : ℝ) * (1 - p 0) * (1 - p 1)) - (p 0 : ℝ) * p 1 =
        ((p 0 : ℝ) + p 1 + (p 0 : ℝ) ^ 2 * (1 - p 1) + (p 1 : ℝ) ^ 2 * (1 - p 0)) / 2 := by ring
    rw [hid]; positivity
  have hA0 : 0 < (p 0 : ℝ) + p 1 - ((p 0 : ℝ) * p 1) /
      (1 - (1 / 2 : ℝ) * (1 - p 0) * (1 - p 1)) := by
    rw [sub_pos, div_lt_iff₀ hd]; linarith
  have hden_lt : 1 - (1 / 2 : ℝ) * (1 - p 0) * (1 - p 1) <
      1 + (1 / 2 : ℝ) * (1 - p 0) * (1 - p 1) := by
    have hw : 0 < (1 - (p 0 : ℝ)) * (1 - p 1) := mul_pos hu1 hv1
    linarith
  have hdiv_lt := div_lt_div_of_pos_left (mul_pos hu0 hv0) hd hden_lt
  exact ⟨mul_pos hJ hA0, mul_lt_mul_of_pos_left (by linarith) hJ⟩

/-- Measure-level witness for the AMH dual-copula denominator sign in `DCRI`: there exist
probability measures `μ, ν : Measure (Fin 2 → ℝ)` with atomless `Exp(1)` marginals,
`multivariateSklarCopula μ = joeCopula2 1 le_rfl`, and
`multivariateSklarCopula ν = amhCopula (1 / 2) _` (`γ = 2`) for which `dcri 2 μ ν` strictly
exceeds — hence does not equal — the integral formula with `+` in the AMH denominator. -/
theorem example5_1_dcri_counterexample :
    let hα : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    ∃ (μ ν : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))),
      multivariateSklarCopula μ = joeCopula2 1 le_rfl ∧
      multivariateSklarCopula ν = amhCopula (1 / 2) hα ∧
      (∀ i : Fin 2, μ.map (fun x ↦ x i) = expMeasure 1) ∧
      (∀ i : Fin 2, ν.map (fun x ↦ x i) = expMeasure 1) ∧
      renyiFactor 2 * Real.log (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        (u + v - 1 +
          (1 - (1 - (1 - u) ^ (1 : ℝ)) * (1 - (1 - v) ^ (1 : ℝ))) ^ (1 / (1 : ℝ))) *
          (2 - (1 - u) ^ (1 : ℝ) - (1 - v) ^ (1 : ℝ) -
            ((1 - (1 - u) ^ (1 : ℝ)) * (1 - (1 - v) ^ (1 : ℝ))) /
              (1 + (1 / 2 : ℝ) * (1 - u) ^ (1 : ℝ) * (1 - v) ^ (1 : ℝ))) ^ ((2 : ℝ) - 1)) <
        dcri 2 μ ν := by
  intro hα
  obtain ⟨μ, hμ_prob, hμ_atom, hCμ, hF⟩ :=
    exists_measure_sklarCopula_expMeasure (joeCopula2 1 le_rfl)
      (lam := fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_pos)
  obtain ⟨ν, hν_prob, hν_atom, hCν, hG⟩ :=
    exists_measure_sklarCopula_expMeasure (amhCopula (1 / 2) hα)
      (lam := fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_pos)
  have _ : IsProbabilityMeasure μ := hμ_prob
  have _ : IsProbabilityMeasure ν := hν_prob
  have _ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)) := hμ_atom
  have _ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i)) := hν_atom
  obtain ⟨hint_m, hint_p, hint_pos, hdiff_pos⟩ := dcriSignIntegrand_integrable_and_lt
  have hdcri : dcri 2 μ ν = renyiFactor 2 *
      Real.log (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, dcriSignIntegrandMinus u v) :=
    dcri_joe_amh_exp_eq two_pos le_rfl hα one_pos one_pos μ ν hCμ hCν (hF 0) (hF 1) (hG 0) (hG 1)
  refine ⟨μ, ν, hμ_prob, hν_prob, hμ_atom, hν_atom, hCμ, hCν, hF, hG, ?_⟩
  change renyiFactor 2 *
      Real.log (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, dcriSignIntegrandPlus u v) < dcri 2 μ ν
  rw [hdcri, ← integral_cube_two hint_m, ← integral_cube_two hint_p,
    show renyiFactor 2 = -1 by rw [renyiFactor_def]; norm_num]
  have hlog := Real.log_lt_log hint_pos hdiff_pos
  linarith

/-! ### 3. Lower-Orthant and Upper-Orthant Comparisons (Propositions 5.1–5.4) -/

/-- Right-argument lower-orthant monotonicity of `CoCRI_γ` for `γ > 1` under equal univariate
marginals: if `μ ≤_{LO} ν` and `μ_i = ν_i`, then `coCri γ ρ ν ≤ coCri γ ρ μ`. -/
theorem prop5_1_of_one_lt_of_map_eval_eq {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXY : LowerOrthantLe μ ν) (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i))
    (hposX : 0 < cubeRenyiIntegral γ (coCopula (multivariateSklarCopula ρ))
      (fun u ↦ coCopula (multivariateSklarCopula μ) (fun i ↦ cdfUnit (μ.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))))) :
    coCri γ ρ ν ≤ coCri γ ρ μ := by
  have hintX := integrable_coCri_of_one_lt hγ ρ μ
  have hintY := integrable_coCri_of_one_lt hγ ρ ν
  have hKeq (u : Fin d → unitInterval) :
      coCopula (multivariateSklarCopula ν) (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))) =
      coCopula (multivariateSklarCopula ν) (fun i ↦ cdfUnit (μ.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))) := by
    congr 2; ext i; rw [hmarg i]
  rw [coCri_def, coCri_def]
  simp_rw [hKeq] at hintY ⊢
  exact cubeRenyiInaccuracy_le_of_right_le_of_one_lt hγ hintX hintY hposX
    (ae_of_all _ fun _ ↦ coCopula_sklar_nonneg _ _)
    (ae_of_all _ fun _ ↦ coCopula_sklar_nonneg _ _)
    (ae_of_all _ fun u ↦ hXY.coCopula_le_of_map_eval_eq hmarg _)

/-- Right-argument lower-orthant monotonicity of `CoCRI_γ` for `γ < 1` under equal univariate
marginals: if `μ ≤_{LO} ν` and `μ_i = ν_i`, then `coCri γ ρ ν ≤ coCri γ ρ μ`. -/
theorem prop5_1_repaired_of_lt_one_of_map_eval_eq {d : ℕ} {γ : ℝ} (hγ : γ < 1)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXY : LowerOrthantLe μ ν) (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i))
    (hintX : Integrable (fun u : Fin d → unitInterval ↦
      coCopula (multivariateSklarCopula ρ) u *
        coCopula (multivariateSklarCopula μ) (fun i ↦ cdfUnit (μ.map fun y ↦ y i)
          ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintY : Integrable (fun u : Fin d → unitInterval ↦
      coCopula (multivariateSklarCopula ρ) u *
        coCopula (multivariateSklarCopula ν) (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposY : 0 < cubeRenyiIntegral γ (coCopula (multivariateSklarCopula ρ))
      (fun u ↦ coCopula (multivariateSklarCopula ν) (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i)))))
    (hposX_ae : ∀ᵐ u : Fin d → unitInterval ∂volume,
      0 < coCopula (multivariateSklarCopula μ) (fun i ↦ cdfUnit (μ.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i)))) :
    coCri γ ρ ν ≤ coCri γ ρ μ := by
  have hKeq (u : Fin d → unitInterval) :
      coCopula (multivariateSklarCopula ν) (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))) =
      coCopula (multivariateSklarCopula ν) (fun i ↦ cdfUnit (μ.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))) := by
    congr 2; ext i; rw [hmarg i]
  rw [coCri_def, coCri_def]
  simp_rw [hKeq] at hintY hposY ⊢
  exact cubeRenyiInaccuracy_le_of_right_le_of_lt_one hγ hintX hintY hposY
    (ae_of_all _ fun _ ↦ coCopula_sklar_nonneg _ _) hposX_ae
    (ae_of_all _ fun u ↦ hXY.coCopula_le_of_map_eval_eq hmarg _)

/-- Left-argument lower-orthant monotonicity of `CoCRI_γ` under equal univariate marginals:
if `μ ≤_{LO} ν` and `μ_i = ν_i`, then `coCri γ ν ρ ≤ coCri γ μ ρ` for `γ > 1` and
`coCri γ μ ρ ≤ coCri γ ν ρ` for `γ < 1`. -/
theorem prop5_2 {d : ℕ} {γ : ℝ}
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXY : LowerOrthantLe μ ν) (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i))
    (hintX : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      coCopula (multivariateSklarCopula μ) u *
        coCopula (multivariateSklarCopula ρ) (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      coCopula (multivariateSklarCopula ν) u *
        coCopula (multivariateSklarCopula ρ) (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
          ((ν.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposX : 0 < cubeRenyiIntegral γ (coCopula (multivariateSklarCopula μ))
      (fun u ↦ coCopula (multivariateSklarCopula ρ) (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i))))) :
    (1 < γ → coCri γ ν ρ ≤ coCri γ μ ρ) ∧ (γ < 1 → coCri γ μ ρ ≤ coCri γ ν ρ) := by
  have hKeq (u : Fin d → unitInterval) :
      coCopula (multivariateSklarCopula ρ) (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i))) =
      coCopula (multivariateSklarCopula ρ) (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((ν.map fun y ↦ y i).quantile (u i))) := by
    congr 2; ext i; rw [hmarg i]
  rw [coCri_def, coCri_def]
  simp_rw [← hKeq]
  refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_⟩
  · have hintX' := integrable_coCri_of_one_lt hγ μ ρ
    have hintY' := integrable_coCri_of_one_lt hγ ν ρ
    simp_rw [← hKeq] at hintY'
    exact cubeRenyiInaccuracy_le_of_left_le_of_one_lt hγ hintX' hintY' hposX
      (ae_of_all _ fun _ ↦ coCopula_sklar_nonneg _ _)
      (ae_of_all _ fun u ↦ hXY.coCopula_le_of_map_eval_eq hmarg u)
  · have hintX' := hintX hγ
    have hintY' := hintY hγ
    simp_rw [← hKeq] at hintY'
    exact cubeRenyiInaccuracy_le_of_left_le_of_lt_one hγ hintX' hintY' hposX
      (ae_of_all _ fun _ ↦ coCopula_sklar_nonneg _ _)
      (ae_of_all _ fun u ↦ hXY.coCopula_le_of_map_eval_eq hmarg u)

private lemma upperOrthant_dualCopula_quantile_le {d : ℕ}
    {μ ν ρ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hXY : UpperOrthantLe μ ν) (u : Fin d → unitInterval) :
    dualCopula (multivariateSklarCopula ν) (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))) ≤
      dualCopula (multivariateSklarCopula μ) (fun i ↦ cdfUnit (μ.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))) := by
  let x : Fin d → ℝ := fun i ↦ (ρ.map fun y ↦ y i).quantile (u i)
  have hsym (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
      [∀ i : Fin d, NullSingletonClass (π.map (fun y ↦ y i))] :
      dualCopula (multivariateSklarCopula π) (fun i ↦ cdfUnit (π.map fun y ↦ y i) (x i)) =
        1 - jointSurvivalPi π x := by
    rw [dualCopula_def, ← survivalSklarCopula_def, jointSurvivalPi_eq_survivalSklarCopula]
    congr 2; ext i; exact congrArg Subtype.val (survivalUnit_eq_symm_cdfUnit _ _).symm
  rw [hsym ν, hsym μ, upperOrthantLe_def] at *; exact sub_le_sub_left (hXY x) 1

/-- Right-argument upper-orthant monotonicity of `DCRI_γ` for `γ > 1`:
if `μ ≤_{UO} ν`, then `dcri γ ρ μ ≤ dcri γ ρ ν`. -/
theorem prop5_3_of_one_lt {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXY : UpperOrthantLe μ ν)
    (hposY : 0 < cubeRenyiIntegral γ (dualCopula (multivariateSklarCopula ρ))
      (fun u ↦ dualCopula (multivariateSklarCopula ν) (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i))))) :
    dcri γ ρ μ ≤ dcri γ ρ ν := by
  have hintX := integrable_dcri_of_one_lt hγ ρ μ
  have hintY := integrable_dcri_of_one_lt hγ ρ ν
  rw [dcri_def, dcri_def]
  exact cubeRenyiInaccuracy_le_of_right_le_of_one_lt hγ hintY hintX hposY
    (ae_of_all _ fun _ ↦ dualCopula_sklar_nonneg _ _)
    (ae_of_all _ fun _ ↦ dualCopula_sklar_nonneg _ _)
    (ae_of_all _ fun u ↦ upperOrthant_dualCopula_quantile_le hXY u)

/-- Right-argument upper-orthant monotonicity of `DCRI_γ` for `γ < 1`:
if `μ ≤_{UO} ν`, then `dcri γ ρ μ ≤ dcri γ ρ ν`. -/
theorem prop5_3_of_lt_one {d : ℕ} {γ : ℝ} (hγ : γ < 1)
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXY : UpperOrthantLe μ ν)
    (hintX : Integrable (fun u : Fin d → unitInterval ↦
      dualCopula (multivariateSklarCopula ρ) u *
        dualCopula (multivariateSklarCopula μ) (fun i ↦ cdfUnit (μ.map fun y ↦ y i)
          ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintY : Integrable (fun u : Fin d → unitInterval ↦
      dualCopula (multivariateSklarCopula ρ) u *
        dualCopula (multivariateSklarCopula ν) (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
          ((ρ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposX : 0 < cubeRenyiIntegral γ (dualCopula (multivariateSklarCopula ρ))
      (fun u ↦ dualCopula (multivariateSklarCopula μ) (fun i ↦ cdfUnit (μ.map fun y ↦ y i)
        ((ρ.map fun y ↦ y i).quantile (u i)))))
    (hposY_ae : ∀ᵐ u : Fin d → unitInterval ∂volume,
      0 < dualCopula (multivariateSklarCopula ν) (fun i ↦ cdfUnit (ν.map fun y ↦ y i)
         ((ρ.map fun y ↦ y i).quantile (u i)))) :
    dcri γ ρ μ ≤ dcri γ ρ ν := by
  rw [dcri_def, dcri_def]
  exact cubeRenyiInaccuracy_le_of_right_le_of_lt_one hγ hintY hintX hposX
    (ae_of_all _ fun _ ↦ dualCopula_sklar_nonneg _ _) hposY_ae
    (ae_of_all _ fun u ↦ upperOrthant_dualCopula_quantile_le hXY u)

/-- Left-argument upper-orthant monotonicity of `DCRI_γ` under equal univariate marginals:
if `μ ≤_{UO} ν` and `μ_i = ν_i`, then `dcri γ μ ρ ≤ dcri γ ν ρ` for `γ > 1` and
`dcri γ ν ρ ≤ dcri γ μ ρ` for `γ < 1`. -/
theorem prop5_4 {d : ℕ} {γ : ℝ}
    (μ ν ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hXY : UpperOrthantLe μ ν) (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i))
    (hintX : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      dualCopula (multivariateSklarCopula μ) u *
        dualCopula (multivariateSklarCopula ρ) (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
          ((μ.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hintY : γ < 1 → Integrable (fun u : Fin d → unitInterval ↦
      dualCopula (multivariateSklarCopula ν) u *
        dualCopula (multivariateSklarCopula ρ) (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
          ((ν.map fun y ↦ y i).quantile (u i))) ^ (γ - 1)) volume)
    (hposY : 0 < cubeRenyiIntegral γ (dualCopula (multivariateSklarCopula ν))
      (fun u ↦ dualCopula (multivariateSklarCopula ρ) (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((ν.map fun y ↦ y i).quantile (u i))))) :
    (1 < γ → dcri γ μ ρ ≤ dcri γ ν ρ) ∧ (γ < 1 → dcri γ ν ρ ≤ dcri γ μ ρ) := by
  have hKeq (u : Fin d → unitInterval) :
      dualCopula (multivariateSklarCopula ρ) (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((μ.map fun y ↦ y i).quantile (u i))) =
      dualCopula (multivariateSklarCopula ρ) (fun i ↦ cdfUnit (ρ.map fun y ↦ y i)
        ((ν.map fun y ↦ y i).quantile (u i))) := by
    congr 2; ext i; rw [hmarg i]
  rw [dcri_def, dcri_def]
  simp_rw [← hKeq] at hposY ⊢
  refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_⟩
  · have hintX' := integrable_dcri_of_one_lt hγ μ ρ
    have hintY' := integrable_dcri_of_one_lt hγ ν ρ
    simp_rw [← hKeq] at hintY'
    exact cubeRenyiInaccuracy_le_of_left_le_of_one_lt hγ hintY' hintX' hposY
      (ae_of_all _ fun _ ↦ dualCopula_sklar_nonneg _ _)
      (ae_of_all _ fun u ↦ hXY.dualCopula_le_of_map_eval_eq hmarg u)
  · have hintX' := hintX hγ
    have hintY' := hintY hγ
    simp_rw [← hKeq] at hintY'
    exact cubeRenyiInaccuracy_le_of_left_le_of_lt_one hγ hintY' hintX' hposY
      (ae_of_all _ fun _ ↦ dualCopula_sklar_nonneg _ _)
      (ae_of_all _ fun u ↦ hXY.dualCopula_le_of_map_eval_eq hmarg u)

/-! ### 4. Counterexamples to Propositions 5.1(A) and 5.1(B) -/

private lemma coCopula_indep_two_apply (u : Fin 2 → unitInterval) :
    coCopula (MultivariateCopula.indep 2) u = 1 - (1 - (u 0 : ℝ)) * (1 - (u 1 : ℝ)) := by
  rw [coCopula_def, MultivariateCopula.indep_apply, Fin.prod_univ_two,
    unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]

private lemma pi_beta21_map_eval (i : Fin 2) :
    (Measure.pi fun _ : Fin 2 ↦ beta21Measure).map (fun y : Fin 2 → ℝ ↦ y i) = beta21Measure := by
  have _ : IsProbabilityMeasure beta21Measure := beta21Measure_isProbability
  change (Measure.pi fun _ : Fin 2 ↦ beta21Measure).map (Function.eval i) = beta21Measure
  rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]

private lemma lowerOrthantLe_indep_pi_beta21 :
    LowerOrthantLe (MultivariateCopula.indep 2).measure
      (Measure.pi fun _ : Fin 2 ↦ beta21Measure) := by
  have _ : IsProbabilityMeasure beta21Measure := beta21Measure_isProbability
  have _ : NullSingletonClass beta21Measure := beta21Measure_nullSingleton
  let μ := (MultivariateCopula.indep 2).measure
  let ν := Measure.pi (fun _ : Fin 2 ↦ beta21Measure)
  rw [lowerOrthantLe_def]
  intro x
  rw [jointCdfPi_def, jointCdfPi_def, measureReal_Iic_eq_multivariateSklarCopula,
    measureReal_Iic_eq_multivariateSklarCopula]
  have hCμ : multivariateSklarCopula μ = MultivariateCopula.indep 2 := by simp [μ]
  have hCν : multivariateSklarCopula ν = MultivariateCopula.indep 2 := by simp [ν]
  rw [hCμ, hCν, MultivariateCopula.indep_apply, MultivariateCopula.indep_apply,
    Fin.prod_univ_two, Fin.prod_univ_two]
  have hle (i : Fin 2) :
      (cdfUnit (ν.map fun y ↦ y i) (x i) : ℝ) ≤ (cdfUnit (μ.map fun y ↦ y i) (x i) : ℝ) := by
    rw [coe_cdfUnit, coe_cdfUnit, pi_beta21_map_eval i,
      (MultivariateCopula.indep 2).map_eval_measure i, cdf_beta21Measure]
    simpa only [Real.rpow_two, pow_one] using
      pow_le_pow_of_le_one (cdf_nonneg _ _) (cdf_le_one _ _) (by norm_num : 1 ≤ 2)
  exact mul_le_mul (hle 0) (hle 1) (unitInterval.nonneg _) (unitInterval.nonneg _)

private lemma prop5_1_A_integral_pos_and_lt :
    let Kμ : (Fin 2 → unitInterval) → ℝ := coCopula (MultivariateCopula.indep 2)
    let Kν : (Fin 2 → unitInterval) → ℝ := fun u ↦ 1 - (1 - (u 0 : ℝ) ^ 2) * (1 - (u 1 : ℝ) ^ 2)
    0 < (∫ u : Fin 2 → unitInterval, Kμ u * Kν u ^ ((2 : ℝ) - 1)) ∧
      (∫ u : Fin 2 → unitInterval, Kμ u * Kν u ^ ((2 : ℝ) - 1)) <
        ∫ u : Fin 2 → unitInterval, Kμ u * Kμ u ^ ((2 : ℝ) - 1) := by
  intro Kμ Kν
  have hKμ_cont : Continuous Kμ := continuous_coCopula _
  have hKν_cont : Continuous Kν :=
    continuous_const.sub ((continuous_const.sub
      ((continuous_subtype_val.comp (continuous_apply 0)).pow 2)).mul
      (continuous_const.sub ((continuous_subtype_val.comp (continuous_apply 1)).pow 2)))
  have hKν_mem (u : Fin 2 → unitInterval) : Kν u ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ 1 - (u 0 : ℝ) ^ 2 := sub_nonneg.mpr (by nlinarith [(u 0).2.1, (u 0).2.2])
    have h1 : 0 ≤ 1 - (u 1 : ℝ) ^ 2 := sub_nonneg.mpr (by nlinarith [(u 1).2.1, (u 1).2.2])
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left h1 (sub_le_self _ (sq_nonneg _))).trans
      (sub_le_self _ (sq_nonneg _))), sub_le_self _ (mul_nonneg h0 h1)⟩
  have hKμ_mem (u : Fin 2 → unitInterval) : Kμ u ∈ Set.Icc (0 : ℝ) 1 := coCopula_mem_Icc _ u
  have hintX : Integrable (fun u : Fin 2 → unitInterval ↦ Kμ u * Kμ u ^ ((2 : ℝ) - 1)) volume :=
    integrable_mul_rpow_of_one_lt (by norm_num) hKμ_cont.aemeasurable hKμ_cont.aemeasurable
      (ae_of_all _ hKμ_mem) (ae_of_all _ hKμ_mem)
  have hintY : Integrable (fun u : Fin 2 → unitInterval ↦ Kμ u * Kν u ^ ((2 : ℝ) - 1)) volume :=
    integrable_mul_rpow_of_one_lt (by norm_num) hKμ_cont.aemeasurable hKν_cont.aemeasurable
      (ae_of_all _ hKμ_mem) (ae_of_all _ hKν_mem)
  refine integral_pos_and_lt_of_ae hintY hintX ?_
  filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu
  have hu0 : (u 0 : ℝ) ^ 2 < (u 0 : ℝ) := by nlinarith [(hu 0).1, (hu 0).2]
  have hu1 : (u 1 : ℝ) ^ 2 < (u 1 : ℝ) := by nlinarith [(hu 1).1, (hu 1).2]
  have hlt_K : Kν u < Kμ u := by
    dsimp only [Kμ, Kν]; rw [coCopula_indep_two_apply]
    have hmul : (1 - (u 0 : ℝ)) * (1 - (u 1 : ℝ)) < (1 - (u 0 : ℝ) ^ 2) * (1 - (u 1 : ℝ) ^ 2) :=
      mul_lt_mul' (by linarith) (by linarith) (sub_nonneg.mpr (hu 1).2.le) (by linarith [(hu 0).2])
    linarith
  have hKμ_pos : 0 < Kμ u := by
    dsimp only [Kμ]; rw [coCopula_indep_two_apply]
    have h1 : (1 - (u 0 : ℝ)) * (1 - (u 1 : ℝ)) < 1 := by
      nlinarith [(hu 0).1, (hu 0).2, (hu 1).1, (hu 1).2]
    linarith
  have hKν_pos : 0 < Kν u := by
    dsimp only [Kν]
    have h1 : (1 - (u 0 : ℝ) ^ 2) * (1 - (u 1 : ℝ) ^ 2) < 1 := by
      nlinarith [sq_pos_of_pos (hu 0).1, sq_pos_of_pos (hu 1).1, hu0, hu1, (hu 0).2, (hu 1).2]
    linarith
  refine ⟨mul_pos hKμ_pos (Real.rpow_pos_of_pos hKν_pos _), ?_⟩
  rw [show ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one, Real.rpow_one]
  exact mul_lt_mul_of_pos_left hlt_K hKμ_pos

/-- Counterexample to right-argument lower-orthant monotonicity of `CoCRI_γ` (`γ > 1`) without
equal univariate marginals: taking `μ = ρ = (indep 2).measure` and `ν = (Beta(2, 1))^2` at
`γ = 2` gives `μ ≤_{LO} ν` yet `coCri 2 ρ μ < coCri 2 ρ ν`. -/
theorem prop5_1_A_counterexample :
    ∃ (μ ν ρ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : IsProbabilityMeasure ρ)
      (_ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ρ.map (fun x ↦ x i))),
      LowerOrthantLe μ ν ∧ coCri 2 ρ μ < coCri 2 ρ ν := by
  have _ : IsProbabilityMeasure beta21Measure := beta21Measure_isProbability
  have _ : NullSingletonClass beta21Measure := beta21Measure_nullSingleton
  let μ := (MultivariateCopula.indep 2).measure
  let ν := Measure.pi (fun _ : Fin 2 ↦ beta21Measure)
  let Kμ : (Fin 2 → unitInterval) → ℝ := coCopula (MultivariateCopula.indep 2)
  let Kν : (Fin 2 → unitInterval) → ℝ := fun u ↦ 1 - (1 - (u 0 : ℝ) ^ 2) * (1 - (u 1 : ℝ) ^ 2)
  obtain ⟨hpos_intY, hint_lt⟩ := prop5_1_A_integral_pos_and_lt
  have hcoCri_μ : coCri 2 μ μ = renyiFactor 2 *
      Real.log (∫ u : Fin 2 → unitInterval, Kμ u * Kμ u ^ ((2 : ℝ) - 1)) := by
    rw [coCri_eq_of_map_eval_eq 2 (fun _ ↦ rfl), cubeRenyiInaccuracy_def, cubeRenyiIntegral_def]
    simp only [μ, multivariateSklarCopula_measure]; rfl
  have hcoCri_ν : coCri 2 μ ν = renyiFactor 2 *
      Real.log (∫ u : Fin 2 → unitInterval, Kμ u * Kν u ^ ((2 : ℝ) - 1)) := by
    rw [coCri_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu
    have hq (i : Fin 2) :
        (cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)) : ℝ) = (u i : ℝ) ^ 2 := by
      rw [coe_cdfUnit, pi_beta21_map_eval i, (MultivariateCopula.indep 2).map_eval_measure i,
        cdf_beta21Measure, Measure.cdf_quantile_of_noAtoms _ (hu i).1 (hu i).2]
      norm_num
    have hCμ : multivariateSklarCopula μ = MultivariateCopula.indep 2 := by simp [μ]
    have hCν : multivariateSklarCopula ν = MultivariateCopula.indep 2 := by simp [ν]
    rw [hCμ, hCν, coCopula_indep_two_apply]
    simp only [Kμ, Kν, coCopula_indep_two_apply, hq 0, hq 1]
  refine ⟨μ, ν, μ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, lowerOrthantLe_indep_pi_beta21, ?_⟩
  rw [hcoCri_μ, hcoCri_ν, show renyiFactor 2 = -1 by rw [renyiFactor_def]; norm_num]
  have hlog := Real.log_lt_log hpos_intY hint_lt
  linarith

private lemma prop5_1_B_integrable_and_lt :
    let Kμ : (Fin 2 → unitInterval) → ℝ := coCopula (MultivariateCopula.frechetUpper 2)
    let Kν : (Fin 2 → unitInterval) → ℝ := coCopula (MultivariateCopula.indep 2)
    0 < (∫ u : Fin 2 → unitInterval, Kν u * Kν u ^ ((1 / 2 : ℝ) - 1)) ∧
      (∫ u : Fin 2 → unitInterval, Kν u * Kν u ^ ((1 / 2 : ℝ) - 1)) <
        ∫ u : Fin 2 → unitInterval, Kν u * Kμ u ^ ((1 / 2 : ℝ) - 1) := by
  intro Kμ Kν
  have hKν_mem (u : Fin 2 → unitInterval) : Kν u ∈ Set.Icc (0 : ℝ) 1 := coCopula_mem_Icc _ u
  have hint_half : Integrable (fun u : Fin 2 → unitInterval ↦ (u 0 : ℝ) ^ (-1 / 2 : ℝ)) volume := by
    have h0 : Integrable (fun p : unitInterval ↦ (p : ℝ) ^ (-1 / 2 : ℝ)) volume := by
      rw [integrable_unitInterval_iff_integrableOn_Ioc (f := fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)),
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin 2 ↦ (volume : Measure unitInterval)) 0).integrable_comp_of_integrable h0
  have hintX : Integrable (fun u : Fin 2 → unitInterval ↦
      Kν u * Kμ u ^ ((1 / 2 : ℝ) - 1)) volume := by
    have hmeas : AEStronglyMeasurable
        (fun u : Fin 2 → unitInterval ↦ Kν u * Kμ u ^ ((1 / 2 : ℝ) - 1)) volume :=
      ((measurable_coCopula _).mul ((measurable_coCopula _).pow_const _)).aestronglyMeasurable
    refine hint_half.mono' hmeas ?_
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu
    have hKμ_pos : 0 < Kμ u := by
      rw [show Kμ u = max (u 0 : ℝ) (u 1 : ℝ) from coCopula_frechetUpper_two_apply u]
      exact lt_max_of_lt_left (hu 0).1
    have hpow_le : Kμ u ^ ((1 / 2 : ℝ) - 1) ≤ (u 0 : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [show ((1 / 2 : ℝ) - 1) = -1 / 2 by norm_num,
        show Kμ u = max (u 0 : ℝ) (u 1 : ℝ) from coCopula_frechetUpper_two_apply u]
      exact Real.rpow_le_rpow_of_nonpos (hu 0).1 (le_max_left _ _) (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (hKν_mem u).1 (Real.rpow_nonneg hKμ_pos.le _))]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hKμ_pos.le _) (hKν_mem u).2).trans hpow_le
  have hintY : Integrable (fun u : Fin 2 → unitInterval ↦
      Kν u * Kν u ^ ((1 / 2 : ℝ) - 1)) volume := by
    have hcont : Continuous (fun u : Fin 2 → unitInterval ↦ Kν u ^ (1 / 2 : ℝ)) :=
      (continuous_coCopula _).rpow_const fun _ ↦ Or.inr (by norm_num)
    refine (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr ?_
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu
    have hKν_pos : 0 < Kν u := by
      rw [show Kν u = 1 - (1 - (u 0 : ℝ)) * (1 - (u 1 : ℝ)) from coCopula_indep_two_apply u]
      have h1 : (1 - (u 0 : ℝ)) * (1 - (u 1 : ℝ)) < 1 := by
        nlinarith [(hu 0).1, (hu 0).2, (hu 1).1, (hu 1).2]
      linarith
    calc Kν u ^ (1 / 2 : ℝ) = Kν u ^ ((1 : ℝ) + ((1 / 2 : ℝ) - 1)) := by ring_nf
      _ = Kν u * Kν u ^ ((1 / 2 : ℝ) - 1) := by rw [Real.rpow_add hKν_pos, Real.rpow_one]
  refine integral_pos_and_lt_of_ae hintY hintX ?_
  filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu
  have hKμ_pos : 0 < Kμ u := by
    rw [show Kμ u = max (u 0 : ℝ) (u 1 : ℝ) from coCopula_frechetUpper_two_apply u]
    exact lt_max_of_lt_left (hu 0).1
  have hKν_pos : 0 < Kν u := by
    rw [show Kν u = 1 - (1 - (u 0 : ℝ)) * (1 - (u 1 : ℝ)) from coCopula_indep_two_apply u]
    have h1 : (1 - (u 0 : ℝ)) * (1 - (u 1 : ℝ)) < 1 := by
      nlinarith [(hu 0).1, (hu 0).2, (hu 1).1, (hu 1).2]
    linarith
  have hlt_K : Kμ u < Kν u := by
    rw [show Kμ u = max (u 0 : ℝ) (u 1 : ℝ) from coCopula_frechetUpper_two_apply u,
      show Kν u = 1 - (1 - (u 0 : ℝ)) * (1 - (u 1 : ℝ)) from coCopula_indep_two_apply u]
    exact max_lt (by nlinarith [(hu 0).1, (hu 0).2, (hu 1).1, (hu 1).2])
      (by nlinarith [(hu 0).1, (hu 0).2, (hu 1).1, (hu 1).2])
  have hrpow_lt : Kν u ^ ((1 / 2 : ℝ) - 1) < Kμ u ^ ((1 / 2 : ℝ) - 1) :=
    Real.rpow_lt_rpow_of_neg hKμ_pos hlt_K (by norm_num)
  exact ⟨mul_pos hKν_pos (Real.rpow_pos_of_pos hKν_pos _), mul_lt_mul_of_pos_left hrpow_lt hKν_pos⟩

/-- Counterexample showing that for `0 < γ < 1` and equal univariate marginals, `μ ≤_{LO} ν`
implies `coCri γ ρ ν < coCri γ ρ μ` rather than the reversed inequality: taking
`μ = (frechetUpper 2).measure` and `ν = ρ = (indep 2).measure` at `γ = 1/2` gives
`coCri (1 / 2) ρ ν < coCri (1 / 2) ρ μ`. -/
theorem prop5_1_B_counterexample :
    ∃ (μ ν ρ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : IsProbabilityMeasure ρ)
      (_ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ρ.map (fun x ↦ x i))),
      LowerOrthantLe μ ν ∧ (∀ i : Fin 2, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i)) ∧
      coCri (1 / 2 : ℝ) ρ ν < coCri (1 / 2 : ℝ) ρ μ := by
  let μ := (MultivariateCopula.frechetUpper 2).measure
  let ν := (MultivariateCopula.indep 2).measure
  have hmarg : ∀ i : Fin 2, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i) := fun i ↦ by
    rw [(MultivariateCopula.frechetUpper 2).map_eval_measure i,
      (MultivariateCopula.indep 2).map_eval_measure i]
  have hLO : LowerOrthantLe μ ν := by
    rw [lowerOrthantLe_def]
    intro x
    rw [jointCdfPi_def, jointCdfPi_def, measureReal_Iic_eq_multivariateSklarCopula,
      measureReal_Iic_eq_multivariateSklarCopula]
    have hCμ : multivariateSklarCopula μ = MultivariateCopula.frechetUpper 2 := by simp [μ]
    have hCν : multivariateSklarCopula ν = MultivariateCopula.indep 2 := by simp [ν]
    have harg : (fun i : Fin 2 ↦ cdfUnit (ν.map fun y ↦ y i) (x i)) =
        (fun i : Fin 2 ↦ cdfUnit (μ.map fun y ↦ y i) (x i)) := by ext i; rw [hmarg i]
    rw [hCμ, hCν, harg]
    exact (MultivariateCopula.indep 2).le_frechetUpper _
  let Kμ : (Fin 2 → unitInterval) → ℝ := coCopula (MultivariateCopula.frechetUpper 2)
  let Kν : (Fin 2 → unitInterval) → ℝ := coCopula (MultivariateCopula.indep 2)
  obtain ⟨hpos_intY, hint_lt⟩ := prop5_1_B_integrable_and_lt
  have hcoCri_ν : coCri (1 / 2 : ℝ) ν ν = renyiFactor (1 / 2 : ℝ) *
      Real.log (∫ u : Fin 2 → unitInterval, Kν u * Kν u ^ ((1 / 2 : ℝ) - 1)) := by
    rw [coCri_eq_of_map_eval_eq (1 / 2 : ℝ) (fun _ ↦ rfl), cubeRenyiInaccuracy_def,
      cubeRenyiIntegral_def]
    simp only [ν, multivariateSklarCopula_measure]; rfl
  have hcoCri_μ : coCri (1 / 2 : ℝ) ν μ = renyiFactor (1 / 2 : ℝ) *
      Real.log (∫ u : Fin 2 → unitInterval, Kν u * Kμ u ^ ((1 / 2 : ℝ) - 1)) := by
    rw [coCri_eq_of_map_eval_eq (1 / 2 : ℝ) (fun i ↦ (hmarg i).symm), cubeRenyiInaccuracy_def,
      cubeRenyiIntegral_def]
    simp only [μ, ν, multivariateSklarCopula_measure]; rfl
  refine ⟨μ, ν, ν, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hLO, hmarg, ?_⟩
  rw [hcoCri_ν, hcoCri_μ, show renyiFactor (1 / 2 : ℝ) = 2 by rw [renyiFactor_def]; norm_num]
  have hlog := Real.log_lt_log hpos_intY hint_lt
  linarith

end Papers.arxiv_2502_17215
