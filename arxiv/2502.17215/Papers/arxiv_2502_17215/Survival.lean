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

public import Papers.arxiv_2502_17215.SurvivalExample41

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Multivariate Survival Copula Rényi Inaccuracy, Example 4.1, Propositions 4.1–4.2

This module formalizes the first part of Section 4 of Saha and Kayal, *Multivariate Rényi
inaccuracy measures based on copulas: properties and application* (arXiv:2502.17215v1):

1. **Definitions (`eq4.1`–`eq4.3`, `eq1.26`)**: `scri`, `scre`, `sci`, the identical marginal
   simplification `scri_eq_of_map_eval_eq`, the identical-law reduction `scri_self_eq_scre`,
   unconditional integrability for `γ > 1` (`integrable_scri_of_one_lt`), positivity of the inner
   integral under proportional survival marginals
   (`cubeRenyiIntegral_scri_pos_of_survivalFun_rpow`), and unconditional sign properties
   `scre_nonneg_of_one_lt`, `scre_pos_of_one_lt`, `scre_neg_of_lt_one`, `scre_nonpos_of_lt_one`.
2. **Example 4.1 (FGM and AMH survival copulas with exponential marginals, `eq4.4*`, `eq4.5*`)**:
   exact integrability characterization `integrable_scri_fgm_amh_exp_iff` via
   `scriFgmAmhIntegrableCond`, non-integrability witness `example4_1_not_integrable`, and
   explicit bivariate evaluations `scri_fgm_amh_exp_eq`, `scri_fgm_amh_exp_eq_of_one_le`
   (unconditional for `1 ≤ γ`), `scri_fgm_amh_exp_eq_of_neg_one_lt_alpha`, and `sci_fgm_amh_exp_eq`.
3. **Proposition 4.1 (Fréchet–Hoeffding bounds under survival copula independence and PRHR
   survival marginals)**: exact evaluation `prop4_1_varphi_paper` vs `prop3_1_lowerIntegral`,
   the counterexample `prop4_1_counterexample`, and the sharp repaired bounds
   `prop4_1_repaired_of_one_lt` and `prop4_1_repaired_of_lt_one`.
4. **Proposition 4.2 (`prop4_2_scri_eq_ccri`, `prop4_2_of_common_box_support`)**: equality
   `SCRI_γ(X, Y) = CCRI_γ(X, Y)` for radially symmetric random vectors sharing a common center
   `a : Fin d → ℝ` or a common bounded open-box support `∏ i, (a_i - c_i, a_i + c_i)`.

## Main declarations

* `Papers.arxiv_2502_17215.scri`, `Papers.arxiv_2502_17215.scre`,
  `Papers.arxiv_2502_17215.sci`, `Papers.arxiv_2502_17215.scri_eq_of_map_eval_eq`,
  `Papers.arxiv_2502_17215.scri_self_eq_scre`,
  `Papers.arxiv_2502_17215.integrable_scri_of_one_lt`,
  `Papers.arxiv_2502_17215.pos_of_survivalFun_eq_rpow`,
  `Papers.arxiv_2502_17215.cubeRenyiIntegral_scri_pos_of_survivalFun_rpow`,
  `Papers.arxiv_2502_17215.cubeRenyiIntegral_scri_pos_of_map_eval_eq`,
  `Papers.arxiv_2502_17215.scre_nonneg_of_one_lt`,
  `Papers.arxiv_2502_17215.scre_pos_of_one_lt`,
  `Papers.arxiv_2502_17215.scre_neg_of_lt_one`,
  `Papers.arxiv_2502_17215.scre_nonpos_of_lt_one`.
* `Papers.arxiv_2502_17215.survival_amhCopula_apply`,
  `Papers.arxiv_2502_17215.scriFgmAmhIntegrableCond`,
  `Papers.arxiv_2502_17215.integrable_scri_fgm_amh_exp_iff`,
  `Papers.arxiv_2502_17215.example4_1_not_integrable`,
  `Papers.arxiv_2502_17215.scri_fgm_amh_exp_eq`,
  `Papers.arxiv_2502_17215.scri_fgm_amh_exp_eq_of_one_le`,
  `Papers.arxiv_2502_17215.scri_fgm_amh_exp_eq_of_neg_one_lt_alpha`,
  `Papers.arxiv_2502_17215.sci_fgm_amh_exp_eq`.
* `Papers.arxiv_2502_17215.prop4_1_phi_paper`,
  `Papers.arxiv_2502_17215.prop4_1_varphi_paper`,
  `Papers.arxiv_2502_17215.prop4_1_counterexample`,
  `Papers.arxiv_2502_17215.prop4_1_repaired_of_one_lt`,
  `Papers.arxiv_2502_17215.prop4_1_repaired_of_lt_one`.
* `Papers.arxiv_2502_17215.prop4_2_scri_eq_ccri`,
  `Papers.arxiv_2502_17215.isRadiallySymmetricLaw_center_eq_of_box_support`,
  `Papers.arxiv_2502_17215.prop4_2_of_common_box_support`.

## Source correspondence

* Section 4 (`eq4.1`–`eq4.3`, `eq1.26`): `scri`, `scre`, `sci`, `scri_eq_of_map_eval_eq`,
  `scri_self_eq_scre`, `scre_nonneg_of_one_lt`, `scre_pos_of_one_lt`, `scre_neg_of_lt_one`,
  `scre_nonpos_of_lt_one`.
* Example 4.1 (`eq4.4*`, `eq4.5*`): `survival_amhCopula_apply`, `scriFgmAmhIntegrableCond`,
  `integrable_scri_fgm_amh_exp_iff`, `example4_1_not_integrable`, `scri_fgm_amh_exp_eq`,
  `scri_fgm_amh_exp_eq_of_one_le`, `scri_fgm_amh_exp_eq_of_neg_one_lt_alpha`, `sci_fgm_amh_exp_eq`.
* Proposition 4.1: `prop4_1_counterexample`, `prop4_1_repaired_of_one_lt`,
  `prop4_1_repaired_of_lt_one`.
* Proposition 4.2: `prop4_2_scri_eq_ccri`, `prop4_2_of_common_box_support`.

## Formalization notes

* **Example 4.1 (`eq4.4*`)**: for `γ ≥ 1`, the double integral converges unconditionally; for
  `0 < γ < 1`, convergence holds iff `scriFgmAmhIntegrableCond γ θ α lam₁ lam₂` holds
  (`-2 < (γ - 1) * lam₁` and `-2 < (γ - 1) * lam₂`, together with the joint origin condition when
  `α = -1`). Outside this boundary (e.g. `γ = 1/2, α = 0, lam₁ = 4`), the integral diverges
  (`example4_1_not_integrable`).
* **Proposition 4.1**: the compiled source swaps `ϕ(γ, α, β)` (which equals the upper-bound
  integral over `min(u, v)`) and `φ(γ, α, β)` (the lower-bound integral over `max(u + v - 1, 0)`),
  replaces `(γ - 1)β + 3` by `(γ - 1)β + 2` in the first Beta term
  `-B((γ - 1)α + 1, (γ - 1)β + 2) / ((γ - 1)β + 2)` of `φ`, and omits the Beta-domain
  conditions `(γ - 1)α > -1` and `(γ - 1)β > -1` for the closed-form expressions when `γ < 1`.
  Witnessed in `prop4_1_counterexample` and repaired in `prop4_1_repaired_of_one_lt` and
  `prop4_1_repaired_of_lt_one`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2502_17215

/-! ### 1. Multivariate Survival Copula Rényi Inaccuracy, Entropy, and SCI -/

/-- Multivariate survival copula Rényi inaccuracy (`SCRI`) between `d`-dimensional
probability measures `μ` and `ν`. -/
@[nolint defsWithUnderscore]
def scri {d : ℕ} (γ : ℝ) (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] : ℝ :=
  cubeRenyiInaccuracy γ (survivalSklarCopula μ)
    (fun u ↦ survivalSklarCopula ν
      (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))))

theorem scri_def {d : ℕ} (γ : ℝ) (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] :
    scri γ μ ν = cubeRenyiInaccuracy γ (survivalSklarCopula μ)
      (fun u ↦ survivalSklarCopula ν
        (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))) := (rfl)

/-- Multivariate survival copula Rényi entropy (`SCRE`). -/
@[nolint defsWithUnderscore]
def scre {d : ℕ} (γ : ℝ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] : ℝ :=
  cubeRenyiInaccuracy γ (survivalSklarCopula μ) (survivalSklarCopula μ)

theorem scre_def {d : ℕ} (γ : ℝ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    scre γ μ = cubeRenyiInaccuracy γ (survivalSklarCopula μ) (survivalSklarCopula μ) := (rfl)

/-- Multivariate survival copula Kerridge inaccuracy (`SCI`). -/
@[nolint defsWithUnderscore]
def sci {d : ℕ} (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] : ℝ :=
  cubeKerridgeInaccuracy (survivalSklarCopula μ)
    (fun u ↦ survivalSklarCopula ν
      (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))))

theorem sci_def {d : ℕ} (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] :
    sci μ ν = cubeKerridgeInaccuracy (survivalSklarCopula μ)
      (fun u ↦ survivalSklarCopula ν
        (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))) := (rfl)

/-- When `μ` and `ν` have identical univariate marginals, `scri γ μ ν` reduces to the copula-only
Rényi inaccuracy `cubeRenyiInaccuracy γ (survivalSklarCopula μ) (survivalSklarCopula ν)`. -/
theorem scri_eq_of_map_eval_eq {d : ℕ} (γ : ℝ) {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i)) :
    scri γ μ ν = cubeRenyiInaccuracy γ (survivalSklarCopula μ) (survivalSklarCopula ν) := by
  rw [scri_def, cubeRenyiInaccuracy_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def,
    cubeRenyiIntegral_def]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_pi_unitInterval (d := d)] with u hu
  have harg : (fun i : Fin d ↦ survivalUnit (ν.map fun y ↦ y i)
      (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) = u := by
    ext i
    rw [← hmarg i]
    have _ : IsProbabilityMeasure (μ.map (fun y : Fin d → ℝ ↦ y i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    rw [coe_survivalUnit, survivalFun_def,
      show survivalFun (μ.map fun y ↦ y i) = fun s ↦ 1 - cdf (μ.map fun y ↦ y i) s from
        funext (survivalFun_def _), genInvSurvival_one_sub_cdf,
      Measure.cdf_quantile_of_noAtoms _ (sub_pos.mpr (hu i).2) (sub_lt_self 1 (hu i).1)]
    ring
  rw [harg]

/-- Identical-law specialization: `SCRI_γ(μ, μ) = SCRE_γ(μ)`. -/
theorem scri_self_eq_scre {d : ℕ} (γ : ℝ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    scri γ μ μ = scre γ μ :=
  scri_eq_of_map_eval_eq γ fun _ ↦ rfl

theorem measurable_survivalSklar_genInv {d : ℕ} (μ ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure ν] [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] :
    Measurable (fun u : Fin d → unitInterval ↦ survivalSklarCopula ν
      (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))) := by
  refine (survivalSklarCopula ν).continuous.measurable.comp ?_
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hsurv_meas : Measurable (survivalFun (ν.map (fun y : Fin d → ℝ ↦ y i))) :=
    (antitone_survivalFun _).measurable
  have hg_meas : Measurable (fun u : unitInterval ↦
      genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u : ℝ)) := by
    have heq : (fun u : unitInterval ↦
        genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u : ℝ)) =
        fun u : unitInterval ↦ (μ.map fun y ↦ y i).quantile (1 - (u : ℝ)) := by
      ext u
      rw [show survivalFun (μ.map fun y ↦ y i) = fun s ↦ 1 - cdf (μ.map fun y ↦ y i) s from
        funext (survivalFun_def _), genInvSurvival_one_sub_cdf]
    rw [heq]
    exact (Measure.measurable_quantile _).comp (measurable_const.sub measurable_subtype_coe)
  have hfn : (fun u : Fin d → unitInterval ↦ survivalUnit (ν.map fun y ↦ y i)
      (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) =
      fun u : Fin d → unitInterval ↦
        ⟨survivalFun (ν.map fun y ↦ y i)
            (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)),
          survivalFun_nonneg _ _, survivalFun_le_one _ _⟩ :=
    funext fun u ↦ survivalUnit_def _ _
  rw [hfn]
  exact Measurable.subtype_mk
    (hsurv_meas.comp (hg_meas.comp (measurable_pi_apply (X := fun _ : Fin d ↦ unitInterval) i)))

theorem survivalSklarCopula_mem_Icc {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    (u : Fin d → unitInterval) : survivalSklarCopula μ u ∈ Set.Icc (0 : ℝ) 1 := by
  cases d with
  | zero =>
    rw [survivalSklarCopula_apply, hyperrectVol_def,
      show (Finset.univ : Finset (Finset (Fin 0))) = {∅} by decide, Finset.sum_singleton]
    simp [multivariateSklarCopula_apply, Measure.real]
  | succ n => exact (survivalSklarCopula μ).mem_Icc u

/-- Unconditional integrability of the `SCRI` integrand whenever `1 < γ`. -/
theorem integrable_scri_of_one_lt {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))] :
    Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula μ u *
        survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume :=
  integrable_mul_rpow_of_one_lt hγ
    (survivalSklarCopula μ).continuous.measurable.aemeasurable
    (measurable_survivalSklar_genInv μ ν).aemeasurable
    (ae_of_all _ fun u ↦ survivalSklarCopula_mem_Icc μ u)
    (ae_of_all _ fun _ ↦ survivalSklarCopula_mem_Icc ν _)

/-- Every proportional hazard exponent `β` relating `survivalFun ρ` to an atomless probability
survival function `survivalFun μ` is strictly positive. -/
theorem pos_of_survivalFun_eq_rpow {μ ρ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {β : ℝ}
    (h : ∀ t : ℝ, survivalFun ρ t = survivalFun μ t ^ β) : 0 < β := by
  by_contra hle
  rcases lt_or_eq_of_le (not_lt.mp hle) with hneg | rfl
  · have hhalf : survivalFun μ (μ.quantile (1 / 2 : ℝ)) = 1 / 2 := by
      rw [survivalFun_def, Measure.cdf_quantile_of_noAtoms μ (by norm_num) (by norm_num)]
      norm_num
    have hgt : 1 < survivalFun ρ (μ.quantile (1 / 2 : ℝ)) := by
      rw [h, hhalf]
      exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num) hneg
    linarith [survivalFun_le_one ρ (μ.quantile (1 / 2 : ℝ))]
  · have hconst : ⇑(cdf ρ) = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
      have ht := h t
      rw [Real.rpow_zero, survivalFun_def] at ht
      linarith
    have ht1 : Tendsto (cdf ρ) atTop (𝓝 1) := (isCdf_cdf ρ).tendsto_atTop
    rw [hconst] at ht1
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht1)

private lemma frechetLowerFun_pos_on_high_cube' {d : ℕ} [NeZero d] (u : Fin d → unitInterval)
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

/-- Under proportional survival marginals `H̄_i = F̄_i^{β_i}`, the `SCRI` inner integral is strictly
positive whenever integrable. -/
theorem cubeRenyiIntegral_scri_pos_of_survivalFun_rpow {d : ℕ} (γ : ℝ) {β : Fin d → ℝ}
    (μ ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hH : ∀ (i : Fin d) (t : ℝ),
      survivalFun (ρ.map fun y ↦ y i) t = survivalFun (μ.map fun y ↦ y i) t ^ β i)
    (hint : Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula μ u *
        survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume) :
    0 < cubeRenyiIntegral γ (survivalSklarCopula μ)
      (fun u ↦ survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))) := by
  cases d with
  | zero =>
    have h1 : ∀ (ν : Measure (Fin 0 → ℝ)) [IsProbabilityMeasure ν]
        [∀ i : Fin 0, NullSingletonClass (ν.map (fun x ↦ x i))] (u : Fin 0 → unitInterval),
        survivalSklarCopula ν u = 1 := fun ν _ _ u ↦ by
      rw [survivalSklarCopula_apply, hyperrectVol_def,
        show (Finset.univ : Finset (Finset (Fin 0))) = {∅} by decide, Finset.sum_singleton]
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
      exact pos_of_survivalFun_eq_rpow (hH i)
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
      (ae_of_all _ fun u ↦ (survivalSklarCopula μ).nonneg u)
      (ae_of_all _ fun _ ↦ (survivalSklarCopula ρ).nonneg _)
      (pos_volume_pi_Icc_of_lt ha0.le hab hb1.le) fun u hu ↦ ?_
    have hca : c ≤ a := by
      calc c = (c ^ B⁻¹) ^ B := (Real.rpow_inv_rpow hc0.le hB0.ne').symm
        _ ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le hB1
        _ = a := Real.rpow_one a
    have hu_ge_c : ∀ i, c ≤ (u i : ℝ) := fun i ↦ hca.trans (hu i trivial).1
    refine ⟨(frechetLowerFun_pos_on_high_cube' u hu_ge_c).trans_le
        ((survivalSklarCopula μ).frechetLowerFun_le u),
      (frechetLowerFun_pos_on_high_cube' _ fun i ↦ ?_).trans_le
        ((survivalSklarCopula ρ).frechetLowerFun_le _)⟩
    have hua : a ≤ (u i : ℝ) := (hu i trivial).1
    have hub : (u i : ℝ) ≤ b := (hu i trivial).2
    have hu_in : (u i : ℝ) ∈ Set.Ioo 0 1 := ⟨ha0.trans_le hua, hub.trans_lt hb1⟩
    have _ : IsProbabilityMeasure (μ.map (fun y : Fin (n + 1) → ℝ ↦ y i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    rw [coe_survivalUnit, hH i, survivalFun_def,
      show survivalFun (μ.map fun y ↦ y i) = fun s ↦ 1 - cdf (μ.map fun y ↦ y i) s from
        funext (survivalFun_def _), genInvSurvival_one_sub_cdf,
      Measure.cdf_quantile_of_noAtoms _ (sub_pos.mpr hu_in.2) (sub_lt_self 1 hu_in.1),
      show 1 - (1 - (u i : ℝ)) = (u i : ℝ) by ring]
    have hβ_le_B : β i ≤ B := le_trans (le_max_right 1 (β i))
      (Finset.le_sup' (fun j : Fin (n + 1) ↦ max 1 (β j)) (Finset.mem_univ i))
    calc c = a ^ B := by dsimp [a]; exact (Real.rpow_inv_rpow hc0.le hB0.ne').symm
      _ ≤ (u i : ℝ) ^ B := Real.rpow_le_rpow ha0.le hua hB0.le
      _ ≤ (u i : ℝ) ^ β i := Real.rpow_le_rpow_of_exponent_ge hu_in.1 hu_in.2.le hβ_le_B

/-- Under identical univariate marginals, the `SCRI` inner integral is strictly positive whenever
integrable. -/
theorem cubeRenyiIntegral_scri_pos_of_map_eval_eq {d : ℕ} (γ : ℝ)
    {μ ρ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ρ.map (fun x ↦ x i))]
    (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ρ.map (fun x ↦ x i))
    (hint : Integrable (fun u : Fin d → unitInterval ↦
      survivalSklarCopula μ u *
        survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) volume) :
    0 < cubeRenyiIntegral γ (survivalSklarCopula μ)
      (fun u ↦ survivalSklarCopula ρ (fun i ↦ survivalUnit (ρ.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))) :=
  cubeRenyiIntegral_scri_pos_of_survivalFun_rpow γ (β := fun _ ↦ 1) μ ρ
    (fun i t ↦ by rw [← hmarg i, Real.rpow_one]) hint

/-- Nonnegativity of `SCRE_γ(μ)` for `γ > 1` and `d ≥ 1`. -/
theorem scre_nonneg_of_one_lt {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 1 < γ)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    0 ≤ scre γ μ := by
  obtain ⟨hpos, hlt1⟩ :=
    cubeRenyiIntegral_copula_self_mem_Ioo (zero_lt_one.trans hγ) (survivalSklarCopula μ)
  rw [scre_def, cubeRenyiInaccuracy_def]
  exact (mul_pos_of_neg_of_neg (renyiFactor_neg_of_one_lt hγ) (Real.log_neg hpos hlt1)).le

/-- Strict positivity of `SCRE_γ(μ)` for `γ > 1` and `d ≥ 1`. -/
theorem scre_pos_of_one_lt {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 1 < γ)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    0 < scre γ μ := by
  obtain ⟨hpos, hlt1⟩ :=
    cubeRenyiIntegral_copula_self_mem_Ioo (zero_lt_one.trans hγ) (survivalSklarCopula μ)
  rw [scre_def, cubeRenyiInaccuracy_def]
  exact mul_pos_of_neg_of_neg (renyiFactor_neg_of_one_lt hγ) (Real.log_neg hpos hlt1)

/-- Strict negativity of `SCRE_γ(μ)` for `0 < γ < 1` and `d ≥ 1`. -/
theorem scre_neg_of_lt_one {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    scre γ μ < 0 := by
  obtain ⟨hpos, hlt1⟩ :=
    cubeRenyiIntegral_copula_self_mem_Ioo hγ0 (survivalSklarCopula μ)
  rw [scre_def, cubeRenyiInaccuracy_def]
  exact mul_neg_of_pos_of_neg (renyiFactor_pos_of_lt_one hγ1) (Real.log_neg hpos hlt1)

/-- Nonpositivity of `SCRE_γ(μ)` for `0 < γ < 1` and `d ≥ 1`. -/
theorem scre_nonpos_of_lt_one {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] :
    scre γ μ ≤ 0 :=
  (scre_neg_of_lt_one hγ0 hγ1 μ).le

/-! ### 2. Example 4.1: FGM and Ali–Mikhail–Haq Survival Copulas -/

/-- Explicit double-integral evaluation of `SCRI_γ(X, Y)` for an FGM copula `θ ∈ [-1, 1]` with
`Exp(1)` marginals and an AMH copula `α ∈ [-1, 1]` with `Exp(λ₁), Exp(λ₂)` marginals
(`λ₁, λ₂ > 0`) under the exact integrability condition `scriFgmAmhIntegrableCond`. -/
theorem scri_fgm_amh_exp_eq {γ θ α lam₁ lam₂ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hcond : scriFgmAmhIntegrableCond γ θ α lam₁ lam₂)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hCμ : multivariateSklarCopula μ = MultivariateCopula.fgm θ hθ)
    (hCν : multivariateSklarCopula ν = amhCopula α hα)
    (hF₀ : μ.map (fun x ↦ x 0) = expMeasure 1) (hF₁ : μ.map (fun x ↦ x 1) = expMeasure 1)
    (hG₀ : ν.map (fun x ↦ x 0) = expMeasure lam₁) (hG₁ : ν.map (fun x ↦ x 1) = expMeasure lam₂) :
    scri γ μ ν = renyiFactor γ * Real.log (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (u * v * (1 + θ * (1 - u) * (1 - v))) *
        ((u ^ lam₁ * v ^ lam₂ * (1 - α * (u ^ lam₁ + v ^ lam₂ - 1))) /
          (1 - α * u ^ lam₁ * v ^ lam₂)) ^ (γ - 1)) := by
  let g : ℝ → ℝ → ℝ := fun u v ↦
    (u * v * (1 + θ * (1 - u) * (1 - v))) *
      ((u ^ lam₁ * v ^ lam₂ * (1 - α * (u ^ lam₁ + v ^ lam₂ - 1))) /
        (1 - α * u ^ lam₁ * v ^ lam₂)) ^ (γ - 1)
  have hSμ : survivalSklarCopula μ = MultivariateCopula.fgm θ hθ := by
    rw [survivalSklarCopula_def, hCμ, MultivariateCopula.survival_fgm]; congr 1; ring
  have hSν : survivalSklarCopula ν = (amhCopula α hα).survival := by
    rw [survivalSklarCopula_def, hCν]
  rw [scri_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def, hSμ, hSν]
  congr 2
  have hcongr : (fun p : Fin 2 → unitInterval ↦
      MultivariateCopula.fgm θ hθ p *
        (amhCopula α hα).survival (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (p i))) ^ (γ - 1)) =ᵐ[volume]
      (fun p : Fin 2 → unitInterval ↦ g (p 0) (p 1)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with p hp
    have hq₀ : (survivalUnit (ν.map fun y ↦ y 0)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y 0)) (p 0)) : ℝ) =
        (p 0 : ℝ) ^ lam₁ := by
      rw [hG₀, hF₀]; exact survivalUnit_expMeasure_genInvSurvival_one hlam₁ (hp 0)
    have hq₁ : (survivalUnit (ν.map fun y ↦ y 1)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y 1)) (p 1)) : ℝ) =
        (p 1 : ℝ) ^ lam₂ := by
      rw [hG₁, hF₁]; exact survivalUnit_expMeasure_genInvSurvival_one hlam₂ (hp 1)
    have hlt0 : (p 0 : ℝ) ^ lam₁ < 1 := Real.rpow_lt_one (hp 0).1.le (hp 0).2 hlam₁
    have hlt1 : (p 1 : ℝ) ^ lam₂ < 1 := Real.rpow_lt_one (hp 1).1.le (hp 1).2 hlam₂
    have hpos0 : 0 ≤ (p 0 : ℝ) ^ lam₁ := Real.rpow_nonneg (hp 0).1.le _
    have hpos1 : 0 ≤ (p 1 : ℝ) ^ lam₂ := Real.rpow_nonneg (hp 1).1.le _
    have hprod_lt : (p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂ < 1 := by nlinarith
    have hden : 1 - α * (p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂ ≠ 0 := by
      have : α * ((p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂) < 1 := by
        nlinarith [hα.1, hα.2, mul_nonneg hpos0 hpos1]
      linarith
    rw [MultivariateCopula.fgm_apply, survival_amhCopula_apply hα (by rwa [hq₀, hq₁]), hq₀, hq₁]
    simp only [Fin.prod_univ_two, g]; ring_nf
  have hint_g : Integrable (fun p : Fin 2 → unitInterval ↦ g (p 0) (p 1)) volume :=
    (integrable_scri_fgm_amh_exp_iff hθ hα hlam₁ hlam₂).mpr hcond
  rw [integral_congr_ae hcongr, integral_cube_two hint_g]

/-- Unconditional double-integral evaluation of `SCRI_γ(X, Y)` for `1 ≤ γ` under the FGM–AMH
exponential setup. -/
theorem scri_fgm_amh_exp_eq_of_one_le {γ θ α lam₁ lam₂ : ℝ} (hγ : 1 ≤ γ)
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hCμ : multivariateSklarCopula μ = MultivariateCopula.fgm θ hθ)
    (hCν : multivariateSklarCopula ν = amhCopula α hα)
    (hF₀ : μ.map (fun x ↦ x 0) = expMeasure 1) (hF₁ : μ.map (fun x ↦ x 1) = expMeasure 1)
    (hG₀ : ν.map (fun x ↦ x 0) = expMeasure lam₁) (hG₁ : ν.map (fun x ↦ x 1) = expMeasure lam₂) :
    scri γ μ ν = renyiFactor γ * Real.log (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (u * v * (1 + θ * (1 - u) * (1 - v))) *
        ((u ^ lam₁ * v ^ lam₂ * (1 - α * (u ^ lam₁ + v ^ lam₂ - 1))) /
          (1 - α * u ^ lam₁ * v ^ lam₂)) ^ (γ - 1)) :=
  scri_fgm_amh_exp_eq hθ hα hlam₁ hlam₂ (scriFgmAmhIntegrableCond_of_one_le hγ)
    μ ν hCμ hCν hF₀ hF₁ hG₀ hG₁

/-- Sharp double-integral evaluation of `SCRI_γ(X, Y)` for `-1 < α ≤ 1` under `-2 < (γ - 1) * lam₁`
and `-2 < (γ - 1) * lam₂`. -/
theorem scri_fgm_amh_exp_eq_of_neg_one_lt_alpha {γ θ α lam₁ lam₂ : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hα : α ∈ Set.Ioc (-1 : ℝ) 1)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hγ₁ : -2 < (γ - 1) * lam₁) (hγ₂ : -2 < (γ - 1) * lam₂)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hCμ : multivariateSklarCopula μ = MultivariateCopula.fgm θ hθ)
    (hCν : multivariateSklarCopula ν = amhCopula α ⟨hα.1.le, hα.2⟩)
    (hF₀ : μ.map (fun x ↦ x 0) = expMeasure 1) (hF₁ : μ.map (fun x ↦ x 1) = expMeasure 1)
    (hG₀ : ν.map (fun x ↦ x 0) = expMeasure lam₁) (hG₁ : ν.map (fun x ↦ x 1) = expMeasure lam₂) :
    scri γ μ ν = renyiFactor γ * Real.log (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (u * v * (1 + θ * (1 - u) * (1 - v))) *
        ((u ^ lam₁ * v ^ lam₂ * (1 - α * (u ^ lam₁ + v ^ lam₂ - 1))) /
          (1 - α * u ^ lam₁ * v ^ lam₂)) ^ (γ - 1)) :=
  scri_fgm_amh_exp_eq hθ ⟨hα.1.le, hα.2⟩ hlam₁ hlam₂
    (scriFgmAmhIntegrableCond_of_neg_one_lt_alpha hα.1 hγ₁ hγ₂) μ ν hCμ hCν hF₀ hF₁ hG₀ hG₁


/-- Explicit double-integral evaluation of `SCI(X, Y)` under the FGM–AMH exponential setup. -/
theorem sci_fgm_amh_exp_eq {θ α lam₁ lam₂ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hCμ : multivariateSklarCopula μ = MultivariateCopula.fgm θ hθ)
    (hCν : multivariateSklarCopula ν = amhCopula α hα)
    (hF₀ : μ.map (fun x ↦ x 0) = expMeasure 1) (hF₁ : μ.map (fun x ↦ x 1) = expMeasure 1)
    (hG₀ : ν.map (fun x ↦ x 0) = expMeasure lam₁) (hG₁ : ν.map (fun x ↦ x 1) = expMeasure lam₂) :
    sci μ ν = -∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (u * v * (1 + θ * (1 - u) * (1 - v))) *
        Real.log ((u ^ lam₁ * v ^ lam₂ * (1 - α * (u ^ lam₁ + v ^ lam₂ - 1))) /
          (1 - α * u ^ lam₁ * v ^ lam₂)) := by
  let g : ℝ → ℝ → ℝ := fun u v ↦
    (u * v * (1 + θ * (1 - u) * (1 - v))) *
      Real.log ((u ^ lam₁ * v ^ lam₂ * (1 - α * (u ^ lam₁ + v ^ lam₂ - 1))) /
        (1 - α * u ^ lam₁ * v ^ lam₂))
  have hSμ : survivalSklarCopula μ = MultivariateCopula.fgm θ hθ := by
    rw [survivalSklarCopula_def, hCμ, MultivariateCopula.survival_fgm]; congr 1; ring
  have hSν : survivalSklarCopula ν = (amhCopula α hα).survival := by
    rw [survivalSklarCopula_def, hCν]
  rw [sci_def, cubeKerridgeInaccuracy_def, hSμ, hSν]
  congr 1
  have hcongr : (fun p : Fin 2 → unitInterval ↦
      MultivariateCopula.fgm θ hθ p *
        Real.log ((amhCopula α hα).survival (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (p i))))) =ᵐ[volume]
      (fun p : Fin 2 → unitInterval ↦ g (p 0) (p 1)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with p hp
    have hq₀ : (survivalUnit (ν.map fun y ↦ y 0)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y 0)) (p 0)) : ℝ) =
        (p 0 : ℝ) ^ lam₁ := by
      rw [hG₀, hF₀]; exact survivalUnit_expMeasure_genInvSurvival_one hlam₁ (hp 0)
    have hq₁ : (survivalUnit (ν.map fun y ↦ y 1)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y 1)) (p 1)) : ℝ) =
        (p 1 : ℝ) ^ lam₂ := by
      rw [hG₁, hF₁]; exact survivalUnit_expMeasure_genInvSurvival_one hlam₂ (hp 1)
    have hlt0 : (p 0 : ℝ) ^ lam₁ < 1 := Real.rpow_lt_one (hp 0).1.le (hp 0).2 hlam₁
    have hlt1 : (p 1 : ℝ) ^ lam₂ < 1 := Real.rpow_lt_one (hp 1).1.le (hp 1).2 hlam₂
    have hpos0 : 0 ≤ (p 0 : ℝ) ^ lam₁ := Real.rpow_nonneg (hp 0).1.le _
    have hpos1 : 0 ≤ (p 1 : ℝ) ^ lam₂ := Real.rpow_nonneg (hp 1).1.le _
    have hprod_lt : (p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂ < 1 := by nlinarith
    have hden : 1 - α * (p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂ ≠ 0 := by
      have : α * ((p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂) < 1 := by
        nlinarith [hα.1, hα.2, mul_nonneg hpos0 hpos1]
      linarith
    rw [MultivariateCopula.fgm_apply, survival_amhCopula_apply hα (by rwa [hq₀, hq₁]), hq₀, hq₁]
    simp only [Fin.prod_univ_two, g]; ring_nf
  have hS_meas : Measurable (fun p : Fin 2 → unitInterval ↦
      (amhCopula α hα).survival (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (p i)))) :=
    hSν ▸ measurable_survivalSklar_genInv μ ν
  have hΨ_meas : AEStronglyMeasurable (fun p : Fin 2 → unitInterval ↦
      MultivariateCopula.fgm θ hθ p *
        Real.log ((amhCopula α hα).survival (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (p i))))) volume :=
    ((MultivariateCopula.fgm θ hθ).continuous.measurable.mul
      (Real.measurable_log.comp hS_meas)).aestronglyMeasurable
  have hint_g : Integrable (fun p : Fin 2 → unitInterval ↦ g (p 0) (p 1)) volume := by
    refine Integrable.of_bound (hΨ_meas.congr hcongr) (4 * (lam₁ + lam₂)) ?_
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with p hp
    obtain ⟨hF0, hF2, hS_ge, hS_le1⟩ :=
      surv_fgm_amh_exp_pointwise_bounds hθ hα hlam₁ hlam₂ (hp 0) (hp 1)
    have hu0 := (hp 0).1; have hu1 := (hp 0).2
    have hv0 := (hp 1).1; have hv1 := (hp 1).2
    have hu_rp : 0 < (p 0 : ℝ) ^ (2 * lam₁) := Real.rpow_pos_of_pos hu0 _
    have hv_rp : 0 < (p 1 : ℝ) ^ (2 * lam₂) := Real.rpow_pos_of_pos hv0 _
    have hlow_pos : 0 < (p 0 : ℝ) ^ (2 * lam₁) * (p 1 : ℝ) ^ (2 * lam₂) := mul_pos hu_rp hv_rp
    have hS_pos : 0 < (((p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂ *
        (1 - α * ((p 0 : ℝ) ^ lam₁ + (p 1 : ℝ) ^ lam₂ - 1))) /
        (1 - α * (p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂)) := hlow_pos.trans_le hS_ge
    have hlogS_le : Real.log (((p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂ *
        (1 - α * ((p 0 : ℝ) ^ lam₁ + (p 1 : ℝ) ^ lam₂ - 1))) /
        (1 - α * (p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂)) ≤ 0 :=
      Real.log_nonpos hS_pos.le hS_le1
    have hlogS_ge : Real.log ((p 0 : ℝ) ^ (2 * lam₁) * (p 1 : ℝ) ^ (2 * lam₂)) ≤
        Real.log (((p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂ *
          (1 - α * ((p 0 : ℝ) ^ lam₁ + (p 1 : ℝ) ^ lam₂ - 1))) /
          (1 - α * (p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂)) :=
      Real.log_le_log hlow_pos hS_ge
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hF0, abs_of_nonpos hlogS_le]
    have hmul_le : ((p 0 : ℝ) * p 1 * (1 + θ * (1 - p 0) * (1 - p 1))) *
        (-Real.log (((p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂ *
          (1 - α * ((p 0 : ℝ) ^ lam₁ + (p 1 : ℝ) ^ lam₂ - 1))) /
          (1 - α * (p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂))) ≤
        (2 * ((p 0 : ℝ) * p 1)) *
          (-Real.log ((p 0 : ℝ) ^ (2 * lam₁) * (p 1 : ℝ) ^ (2 * lam₂))) :=
      mul_le_mul hF2 (neg_le_neg hlogS_ge) (neg_nonneg.mpr hlogS_le) (by positivity)
    rw [Real.log_mul hu_rp.ne' hv_rp.ne', Real.log_rpow hu0, Real.log_rpow hv0] at hmul_le
    have hsplit : (2 * ((p 0 : ℝ) * p 1)) *
        (-(2 * lam₁ * Real.log (p 0) + 2 * lam₂ * Real.log (p 1))) =
        4 * lam₁ * (p 1 : ℝ) * (-(p 0 : ℝ) * Real.log (p 0)) +
          4 * lam₂ * (p 0 : ℝ) * (-(p 1 : ℝ) * Real.log (p 1)) := by ring
    rw [hsplit] at hmul_le
    have hulog0 : 0 ≤ -(p 0 : ℝ) * Real.log (p 0) := by nlinarith [Real.log_neg hu0 hu1]
    have hvlog0 : 0 ≤ -(p 1 : ℝ) * Real.log (p 1) := by nlinarith [Real.log_neg hv0 hv1]
    have h1 : (p 1 : ℝ) * (-(p 0 : ℝ) * Real.log (p 0)) ≤ 1 := by
      nlinarith [neg_mul_log_le_one hu0]
    have h2 : (p 0 : ℝ) * (-(p 1 : ℝ) * Real.log (p 1)) ≤ 1 := by
      nlinarith [neg_mul_log_le_one hv0]
    have ht1 : 4 * lam₁ * (p 1 : ℝ) * (-(p 0 : ℝ) * Real.log (p 0)) ≤ 4 * lam₁ := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * lam₁); linarith
    have ht2 : 4 * lam₂ * (p 0 : ℝ) * (-(p 1 : ℝ) * Real.log (p 1)) ≤ 4 * lam₂ := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * lam₂); linarith
    linarith
  rw [integral_congr_ae hcongr, integral_cube_two hint_g]

/-! ### 3. Proposition 4.1: Fréchet–Hoeffding Bounds for SCRI and Counterexample -/

/-- Rational upper-bound Fréchet–Hoeffding integral expression `ϕ(γ, α, β)`. -/
@[nolint defsWithUnderscore] def prop4_1_phi_paper (γ α β : ℝ) : ℝ := prop3_1_xi γ α β

theorem prop4_1_phi_paper_def (γ α β : ℝ) :
    prop4_1_phi_paper γ α β = prop3_1_xi γ α β := (rfl)

/-- Un-repaired `φ(γ, α, β)` Beta-function combination (with `(γ - 1)β + 2` in place of
`(γ - 1)β + 3` in the first Beta term). -/
@[nolint defsWithUnderscore] def prop4_1_varphi_paper (γ α β : ℝ) : ℝ :=
  let r := (γ - 1) * α
  let s := (γ - 1) * β
  (r * s + r + s) / ((r + 1) * (s + 1) * (r + 2) * (s + 2)) -
    beta (r + 1) (s + 2) / (s + 2) +
    (beta (r + 1) (s + 2) - beta (r + 2) (s + 2)) / (s + 1)

theorem prop4_1_varphi_paper_def (γ α β : ℝ) :
    prop4_1_varphi_paper γ α β =
      let r := (γ - 1) * α
      let s := (γ - 1) * β
      (r * s + r + s) / ((r + 1) * (s + 1) * (r + 2) * (s + 2)) -
        beta (r + 1) (s + 2) / (s + 2) +
        (beta (r + 1) (s + 2) - beta (r + 2) (s + 2)) / (s + 1) := (rfl)

private lemma fin_inf'_two_eq' (u : Fin 2 → unitInterval) :
    (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦ (u i : ℝ)) =
      min (u 0 : ℝ) (u 1 : ℝ) := by
  refine le_antisymm ?_ ?_
  · exact le_min (Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.inf'_le _ (Finset.mem_univ 1))
  · exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ by
      fin_cases i
      · exact min_le_left _ _
      · exact min_le_right _ _

private lemma surv_frechet_integrable_setup {γ α β : ℝ}
    (hr : -1 < (γ - 1) * α) (hs : -1 < (γ - 1) * β)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hYind : survivalSklarCopula ν = MultivariateCopula.indep 2)
    (hprhr₀ : ∀ t, survivalFun (ν.map fun y ↦ y 0) t = survivalFun (μ.map fun y ↦ y 0) t ^ α)
    (hprhr₁ : ∀ t, survivalFun (ν.map fun y ↦ y 1) t = survivalFun (μ.map fun y ↦ y 1) t ^ β) :
    (fun u : Fin 2 → unitInterval ↦
      survivalSklarCopula ν
        (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) =ᵐ[volume]
      (fun u : Fin 2 → unitInterval ↦ ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1)) ∧
    Integrable (fun u : Fin 2 → unitInterval ↦
      max ((u 0 : ℝ) + (u 1 : ℝ) - 1) 0 * ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1)) volume ∧
    Integrable (fun u : Fin 2 → unitInterval ↦
      min (u 0 : ℝ) (u 1 : ℝ) * ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1)) volume := by
  have hcongr : (fun u : Fin 2 → unitInterval ↦
      survivalSklarCopula ν
        (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ (γ - 1)) =ᵐ[volume]
      (fun u : Fin 2 → unitInterval ↦ ((u 0 : ℝ) ^ α * (u 1 : ℝ) ^ β) ^ (γ - 1)) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu
    have hq (i : Fin 2) (a : ℝ)
        (ha : ∀ t, survivalFun (ν.map fun y ↦ y i) t = survivalFun (μ.map fun y ↦ y i) t ^ a) :
        (survivalUnit (ν.map fun y ↦ y i)
          (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)) : ℝ) = (u i : ℝ) ^ a := by
      have _ : IsProbabilityMeasure (μ.map (fun y : Fin 2 → ℝ ↦ y i)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr
          inferInstance
      rw [coe_survivalUnit, ha, survivalFun_def,
        show survivalFun (μ.map fun y ↦ y i) = fun s ↦ 1 - cdf (μ.map fun y ↦ y i) s from
          funext (survivalFun_def _), genInvSurvival_one_sub_cdf,
        Measure.cdf_quantile_of_noAtoms _ (sub_pos.mpr (hu i).2) (sub_lt_self 1 (hu i).1)]
      ring_nf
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

private lemma prop4_1_common_bounds {γ α β : ℝ} (hr : -1 < (γ - 1) * α) (hs : -1 < (γ - 1) * β)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hYind : survivalSklarCopula ν = MultivariateCopula.indep 2)
    (hprhr₀ : ∀ t, survivalFun (ν.map fun y ↦ y 0) t = survivalFun (μ.map fun y ↦ y 0) t ^ α)
    (hprhr₁ : ∀ t, survivalFun (ν.map fun y ↦ y 1) t = survivalFun (μ.map fun y ↦ y 1) t ^ β) :
    let K : (Fin 2 → unitInterval) → ℝ := fun u ↦ survivalSklarCopula ν
      (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)))
    let W : (Fin 2 → unitInterval) → ℝ := fun u ↦ max ((u 0 : ℝ) + (u 1 : ℝ) - 1) 0
    let M : (Fin 2 → unitInterval) → ℝ := fun u ↦ min (u 0 : ℝ) (u 1 : ℝ)
    Integrable (fun u ↦ W u * K u ^ (γ - 1)) volume ∧
      Integrable (fun u ↦ survivalSklarCopula μ u * K u ^ (γ - 1)) volume ∧
      Integrable (fun u ↦ M u * K u ^ (γ - 1)) volume ∧
      0 < cubeRenyiIntegral γ W K ∧
      0 < cubeRenyiIntegral γ (survivalSklarCopula μ) K ∧
      (∀ u, W u ≤ survivalSklarCopula μ u) ∧
      (∀ u, survivalSklarCopula μ u ≤ M u) ∧
      cubeRenyiInaccuracy γ W K = renyiFactor γ * Real.log (prop3_1_lowerIntegral γ α β) ∧
      cubeRenyiInaccuracy γ M K = renyiFactor γ * Real.log (prop3_1_xi γ α β) := by
  intro K W M
  obtain ⟨hcongr, hint_max, hint_min⟩ :=
    surv_frechet_integrable_setup hr hs μ ν hYind hprhr₀ hprhr₁
  have hint_W_K : Integrable (fun u ↦ W u * K u ^ (γ - 1)) volume := by
    refine hint_max.congr ?_
    filter_upwards [hcongr] with u hu; dsimp only [W, K]; rw [hu]
  have hint_M_K : Integrable (fun u ↦ M u * K u ^ (γ - 1)) volume := by
    refine hint_min.congr ?_
    filter_upwards [hcongr] with u hu; dsimp only [M, K]; rw [hu]
  have hle_W : ∀ u : Fin 2 → unitInterval, W u ≤ survivalSklarCopula μ u := fun u ↦ by
    have h := (survivalSklarCopula μ).frechetLowerFun_le u
    rw [frechetLowerFun_def, Fin.sum_univ_two] at h
    simpa only [W, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num] using h
  have hle_M : ∀ u : Fin 2 → unitInterval, survivalSklarCopula μ u ≤ M u := fun u ↦ by
    have h := (survivalSklarCopula μ).le_frechetUpper u
    rw [MultivariateCopula.frechetUpper_apply, fin_inf'_two_eq'] at h
    exact h
  have hint_C_K : Integrable (fun u ↦ survivalSklarCopula μ u * K u ^ (γ - 1)) volume := by
    have hKmeas : Measurable K := measurable_survivalSklar_genInv μ ν
    refine hint_M_K.mono' ((survivalSklarCopula μ).continuous.measurable.mul
        (hKmeas.pow_const _)).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    have hC0 : 0 ≤ survivalSklarCopula μ u := (survivalSklarCopula μ).nonneg u
    have hK0 : 0 ≤ K u ^ (γ - 1) :=
      Real.rpow_nonneg ((survivalSklarCopula ν).nonneg _) _
    rw [Real.norm_of_nonneg (mul_nonneg hC0 hK0)]
    exact mul_le_mul_of_nonneg_right (hle_M u) hK0
  have hpos_W : 0 < cubeRenyiIntegral γ W K := by
    refine cubeRenyiIntegral_pos_of_mem_set γ hint_W_K (ae_of_all _ fun _ ↦ le_max_right _ _)
      (ae_of_all _ fun _ ↦ (survivalSklarCopula ν).nonneg _)
      (pos_volume_pi_Icc_of_lt (a := 3 / 4) (b := 7 / 8)
        (by norm_num) (by norm_num) (by norm_num)) fun u hu ↦ ?_
    have h0 : (3 / 4 : ℝ) ≤ u 0 := (hu 0 trivial).1
    have h1 : (3 / 4 : ℝ) ≤ u 1 := (hu 1 trivial).1
    have hpos_W_max : (1 / 2 : ℝ) ≤ W u := by
      simp only [W]; exact le_max_of_le_left (by linarith)
    have hK_pos : 0 < K u := by
      have hq (i : Fin 2) (a : ℝ)
          (ha : ∀ t, survivalFun (ν.map fun y ↦ y i) t = survivalFun (μ.map fun y ↦ y i) t ^ a) :
          0 < (survivalUnit (ν.map fun y ↦ y i)
            (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i)) : ℝ) := by
        have _ : IsProbabilityMeasure (μ.map (fun y : Fin 2 → ℝ ↦ y i)) :=
          (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr
            inferInstance
        have hui := hu i trivial
        have hlo : (0 : ℝ) < u i := lt_of_lt_of_le (by norm_num) hui.1
        have hhi : (u i : ℝ) < 1 := lt_of_le_of_lt hui.2 (by norm_num)
        rw [coe_survivalUnit, ha, survivalFun_def,
          show survivalFun (μ.map fun y ↦ y i) = fun s ↦ 1 - cdf (μ.map fun y ↦ y i) s from
            funext (survivalFun_def _), genInvSurvival_one_sub_cdf,
          Measure.cdf_quantile_of_noAtoms _ (sub_pos.mpr hhi) (sub_lt_self 1 hlo)]
        rw [show 1 - (1 - (u i : ℝ)) = (u i : ℝ) by ring]
        exact Real.rpow_pos_of_pos hlo _
      simpa only [K, hYind, MultivariateCopula.indep_apply, Fin.prod_univ_two] using
        mul_pos (hq 0 α hprhr₀) (hq 1 β hprhr₁)
    exact ⟨lt_of_lt_of_le (by norm_num) hpos_W_max, hK_pos⟩
  have hpos_C : 0 < cubeRenyiIntegral γ (survivalSklarCopula μ) K := by
    rw [cubeRenyiIntegral_def] at hpos_W ⊢
    exact hpos_W.trans_le (integral_mono_ae hint_W_K hint_C_K (ae_of_all _ fun u ↦
      mul_le_mul_of_nonneg_right (hle_W u)
        (Real.rpow_nonneg ((survivalSklarCopula ν).nonneg _) _)))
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
      integral_cube_two hint_gW, frechetLower_bivariate_integral_eq hr hs,
      prop3_1_lowerIntegral_def, prop3_1_psiStar_paper_def]
    ring_nf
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
      integral_cube_two hint_gM, frechetUpper_bivariate_integral_eq hr hs, prop3_1_xi_def]
    ring_nf
  exact ⟨hint_W_K, hint_C_K, hint_M_K, hpos_W, hpos_C, hle_W, hle_M, hW_eq, hM_eq⟩

/-- Sharp Fréchet–Hoeffding bounds on `SCRI_γ(X, Y)` for `γ > 1` when `Y₁, Y₂` are independent
with proportional hazard survival marginals `Ḡ₁ = F̄₁^α` and `Ḡ₂ = F̄₂^β` (`α, β > 0`). -/
theorem prop4_1_repaired_of_one_lt {γ α β : ℝ} (hγ : 1 < γ) (hα : 0 < α) (hβ : 0 < β)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hYind : survivalSklarCopula ν = MultivariateCopula.indep 2)
    (hprhr₀ : ∀ t, survivalFun (ν.map fun y ↦ y 0) t = survivalFun (μ.map fun y ↦ y 0) t ^ α)
    (hprhr₁ : ∀ t, survivalFun (ν.map fun y ↦ y 1) t = survivalFun (μ.map fun y ↦ y 1) t ^ β) :
    renyiFactor γ * Real.log (prop3_1_xi γ α β) ≤ scri γ μ ν ∧
      scri γ μ ν ≤ renyiFactor γ * Real.log (prop3_1_lowerIntegral γ α β) := by
  have hr : -1 < (γ - 1) * α := by linarith [mul_pos (sub_pos.mpr hγ) hα]
  have hs : -1 < (γ - 1) * β := by linarith [mul_pos (sub_pos.mpr hγ) hβ]
  obtain ⟨hint_W, hint_C, hint_M, hpos_W, hpos_C, hle_W, hle_M, hW_eq, hM_eq⟩ :=
    prop4_1_common_bounds hr hs μ ν hYind hprhr₀ hprhr₁
  rw [scri_def]
  exact ⟨hM_eq ▸ cubeRenyiInaccuracy_le_of_left_le_of_one_lt hγ hint_C hint_M hpos_C
      (ae_of_all _ fun _ ↦ (survivalSklarCopula ν).nonneg _) (ae_of_all _ hle_M),
    hW_eq ▸ cubeRenyiInaccuracy_le_of_left_le_of_one_lt hγ hint_W hint_C hpos_W
      (ae_of_all _ fun _ ↦ (survivalSklarCopula ν).nonneg _) (ae_of_all _ hle_W)⟩

/-- Sharp Fréchet–Hoeffding bounds on `SCRI_γ(X, Y)` for `γ < 1` under the closed-form
Beta-domain conditions `-1 < (γ - 1) * α` and `-1 < (γ - 1) * β` when `Y₁, Y₂` are independent
with `Ḡ₁ = F̄₁^α` and `Ḡ₂ = F̄₂^β`. -/
theorem prop4_1_repaired_of_lt_one {γ α β : ℝ} (hγ1 : γ < 1)
    (hr : -1 < (γ - 1) * α) (hs : -1 < (γ - 1) * β)
    (μ ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))]
    (hYind : survivalSklarCopula ν = MultivariateCopula.indep 2)
    (hprhr₀ : ∀ t, survivalFun (ν.map fun y ↦ y 0) t = survivalFun (μ.map fun y ↦ y 0) t ^ α)
    (hprhr₁ : ∀ t, survivalFun (ν.map fun y ↦ y 1) t = survivalFun (μ.map fun y ↦ y 1) t ^ β) :
    renyiFactor γ * Real.log (prop3_1_lowerIntegral γ α β) ≤ scri γ μ ν ∧
      scri γ μ ν ≤ renyiFactor γ * Real.log (prop3_1_xi γ α β) := by
  obtain ⟨hint_W, hint_C, hint_M, hpos_W, hpos_C, hle_W, hle_M, hW_eq, hM_eq⟩ :=
    prop4_1_common_bounds hr hs μ ν hYind hprhr₀ hprhr₁
  rw [scri_def]
  exact ⟨hW_eq ▸ cubeRenyiInaccuracy_le_of_left_le_of_lt_one hγ1 hint_W hint_C hpos_W
      (ae_of_all _ fun _ ↦ (survivalSklarCopula ν).nonneg _) (ae_of_all _ hle_W),
    hM_eq ▸ cubeRenyiInaccuracy_le_of_left_le_of_lt_one hγ1 hint_C hint_M hpos_C
      (ae_of_all _ fun _ ↦ (survivalSklarCopula ν).nonneg _) (ae_of_all _ hle_M)⟩

/-- `Beta(1, 2)` probability measure on `[0, 1]` obtained by reflecting `beta21Measure` via
`t ↦ 1 - t`, with survival function `(1 - t)^2` on `[0, 1]`. -/
@[nolint defsWithUnderscore] def beta12Measure : Measure ℝ := beta21Measure.map (fun t : ℝ ↦ 1 - t)

theorem beta12Measure_isProbability : IsProbabilityMeasure beta12Measure := by
  have _ : IsProbabilityMeasure beta21Measure := beta21Measure_isProbability
  have hm : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

theorem beta12Measure_nullSingleton : NullSingletonClass beta12Measure := by
  have _ : NullSingletonClass beta21Measure := beta21Measure_nullSingleton
  have hm : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
  refine ⟨fun x ↦ ?_⟩
  rw [beta12Measure, Measure.map_apply hm (measurableSet_singleton x)]
  have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' {x} = {1 - x} := by
    ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [hpre, measure_singleton]

theorem survivalFun_beta12Measure (t : ℝ) :
    survivalFun beta12Measure t = survivalFun unitUniformMeasure t ^ (2 : ℝ) := by
  have _ : IsProbabilityMeasure beta21Measure := beta21Measure_isProbability
  have _ : NullSingletonClass beta21Measure := beta21Measure_nullSingleton
  have _ : IsProbabilityMeasure beta12Measure := beta12Measure_isProbability
  have hm : Measurable (fun z : ℝ ↦ 1 - z) := measurable_const.sub measurable_id
  have h1 : survivalFun beta12Measure t = beta12Measure.real (Set.Ioi t) :=
    survivalFun_eq_measureReal_Ioi beta12Measure t
  have h2 : beta12Measure.real (Set.Ioi t) = beta21Measure.real (Set.Iic (1 - t)) := by
    rw [beta12Measure, map_measureReal_apply hm measurableSet_Ioi]
    have hpre : (fun z : ℝ ↦ 1 - z) ⁻¹' Set.Ioi t = Set.Iio (1 - t) := by
      ext z; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [hpre]
    refine measureReal_eq_measureReal_of_null_sdiff Set.Iio_subset_Iic_self ?_
    rw [show Set.Iic (1 - t) \ Set.Iio (1 - t) = {1 - t} by
      ext z; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2), fun h ↦ ⟨h.le, not_lt.mpr h.ge⟩⟩]
    simp [measureReal_def, measure_singleton]
  have h3 : survivalFun unitUniformMeasure t = cdf unitUniformMeasure (1 - t) := by
    rw [survivalFun_def, cdf_unitUniformMeasure, cdf_unitUniformMeasure]
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [min_eq_left (ht0.trans zero_le_one), max_eq_left ht0, min_eq_right (by linarith),
        max_eq_right zero_le_one]; norm_num
    · rcases le_or_gt 1 t with ht1 | ht1
      · rw [min_eq_right ht1, max_eq_right zero_le_one, min_eq_left (by linarith),
          max_eq_left (by linarith)]; norm_num
      · rw [min_eq_left ht1.le, max_eq_right ht0.le, min_eq_left (by linarith),
          max_eq_right (by linarith)]
  rw [h1, h2, ← cdf_eq_real, cdf_beta21Measure, h3]

/-- Counterexample showing that at `γ = 2, α = 2, β = 2`, taking `X = (M₂).measure`
(`Unif(0, 1)` marginals) and `Y = (Beta(1, 2))^2` (`Ḡ_i(t) = F̄_i(t)^2`) yields
`SCRI_2(X, Y) = log 14 < log(1008 / 55) = ψ(2) log(φ(2, 2, 2))`. -/
theorem prop4_1_counterexample :
    ∃ (μ ν : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : ∀ i : Fin 2, NullSingletonClass (μ.map (fun x ↦ x i)))
      (_ : ∀ i : Fin 2, NullSingletonClass (ν.map (fun x ↦ x i))),
      survivalSklarCopula ν = MultivariateCopula.indep 2 ∧
      (∀ t, survivalFun (ν.map fun y ↦ y 0) t = survivalFun (μ.map fun y ↦ y 0) t ^ (2 : ℝ)) ∧
      (∀ t, survivalFun (ν.map fun y ↦ y 1) t = survivalFun (μ.map fun y ↦ y 1) t ^ (2 : ℝ)) ∧
      scri 2 μ ν < renyiFactor 2 * Real.log (prop4_1_varphi_paper 2 2 2) := by
  have _ : IsProbabilityMeasure beta12Measure := beta12Measure_isProbability
  have _ : NullSingletonClass beta12Measure := beta12Measure_nullSingleton
  let Cμ : MultivariateCopula 2 := MultivariateCopula.frechetUpper 2
  let μ : Measure (Fin 2 → ℝ) := Cμ.measure
  let ν : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ beta12Measure)
  have hSμ : survivalSklarCopula μ = MultivariateCopula.frechetUpper 2 := by
    rw [survivalSklarCopula_def, show multivariateSklarCopula μ = Cμ by simp [μ, Cμ]]
    exact MultivariateCopula.survival_frechetUpper 2
  have hSν : survivalSklarCopula ν = MultivariateCopula.indep 2 := by
    rw [survivalSklarCopula_def,
      show multivariateSklarCopula ν = MultivariateCopula.indep 2 by simp [ν]]
    exact MultivariateCopula.survival_indep 2
  have hsurv₀ :
      ∀ t, survivalFun (ν.map fun y ↦ y 0) t = survivalFun (μ.map fun y ↦ y 0) t ^ (2 : ℝ) := by
    intro t
    have hmapν : ν.map (fun y : Fin 2 → ℝ ↦ y 0) = beta12Measure := by
      change (Measure.pi fun _ : Fin 2 ↦ beta12Measure).map (Function.eval 0) = beta12Measure
      rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]
    have hmapμ : μ.map (fun y : Fin 2 → ℝ ↦ y 0) = unitUniformMeasure := Cμ.map_eval_measure 0
    rw [hmapν, hmapμ]; exact survivalFun_beta12Measure t
  have hsurv₁ :
      ∀ t, survivalFun (ν.map fun y ↦ y 1) t = survivalFun (μ.map fun y ↦ y 1) t ^ (2 : ℝ) := by
    intro t
    have hmapν : ν.map (fun y : Fin 2 → ℝ ↦ y 1) = beta12Measure := by
      change (Measure.pi fun _ : Fin 2 ↦ beta12Measure).map (Function.eval 1) = beta12Measure
      rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]
    have hmapμ : μ.map (fun y : Fin 2 → ℝ ↦ y 1) = unitUniformMeasure := Cμ.map_eval_measure 1
    rw [hmapν, hmapμ]; exact survivalFun_beta12Measure t
  obtain ⟨hcongr, _, hint_min⟩ :=
    surv_frechet_integrable_setup (γ := 2) (α := 2) (β := 2) (by norm_num) (by norm_num)
      μ ν hSν hsurv₀ hsurv₁
  have hscri_eq : scri 2 μ ν = renyiFactor 2 * Real.log (prop3_1_xi 2 2 2) := by
    let gM : ℝ → ℝ → ℝ := fun u v ↦ min u v * (u ^ (2 : ℝ) * v ^ (2 : ℝ))
    rw [scri_def, cubeRenyiInaccuracy_def, cubeRenyiIntegral_def]
    congr 2
    have hcongr2 : (fun u : Fin 2 → unitInterval ↦
        survivalSklarCopula μ u * survivalSklarCopula ν
          (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
            (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) ^ ((2 : ℝ) - 1)) =ᵐ[volume]
        (fun u : Fin 2 → unitInterval ↦ gM (u 0) (u 1)) := by
      filter_upwards [hcongr, ae_mem_Ioo_pi_unitInterval (d := 2)] with u hu _
      rw [hu, hSμ, MultivariateCopula.frechetUpper_apply, fin_inf'_two_eq']
      dsimp only [gM]; norm_num
    have hint_gM : Integrable (fun u : Fin 2 → unitInterval ↦ gM (u 0) (u 1)) volume := by
      refine hint_min.congr ?_
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with u _
      dsimp only [gM]; norm_num
    rw [integral_congr_ae hcongr2, integral_cube_two hint_gM,
      frechetUpper_bivariate_integral_eq (r := 2) (s := 2) (by norm_num) (by norm_num),
      prop3_1_xi_def]
    norm_num
  have hb14 : beta 1 4 = 1 / 4 := by rw [beta_one_left (by norm_num)]
  have hb24 : beta 2 4 = 1 / 20 := by
    have h := beta_add_one_left (a := (1 : ℝ)) (b := 4) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) + 1 = 2 by norm_num, hb14] at h; linarith
  have hb34 : beta 3 4 = 1 / 60 := by
    have h := beta_add_one_left (a := (2 : ℝ)) (b := 4) (by norm_num) (by norm_num)
    rw [show (2 : ℝ) + 1 = 3 by norm_num, hb24] at h; linarith
  have hb44 : beta 4 4 = 1 / 140 := by
    have h := beta_add_one_left (a := (3 : ℝ)) (b := 4) (by norm_num) (by norm_num)
    rw [show (3 : ℝ) + 1 = 4 by norm_num, hb34] at h; linarith
  have hphi_val : prop4_1_varphi_paper 2 2 2 = 55 / 1008 := by
    rw [prop4_1_varphi_paper_def]
    norm_num [show ((2 : ℝ) - 1) * 2 + 1 = 3 by norm_num,
      show ((2 : ℝ) - 1) * 2 + 2 = 4 by norm_num, hb34, hb44]
  have hxi_val : prop3_1_xi 2 2 2 = 1 / 14 := by rw [prop3_1_xi_def]; norm_num
  have hrf : renyiFactor 2 = -1 := by rw [renyiFactor_def]; norm_num
  refine ⟨μ, ν, inferInstance, inferInstance, inferInstance, inferInstance, hSν, hsurv₀, hsurv₁, ?_⟩
  rw [hscri_eq, hxi_val, hphi_val, hrf]
  have hlog : Real.log (55 / 1008 : ℝ) < Real.log (1 / 14 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-! ### 4. Proposition 4.2: Radial Symmetry Implies `SCRI_γ(X, Y) = CCRI_γ(X, Y)` -/

/-- If `μ` and `ν` are radially symmetric about a common center `a : Fin d → ℝ`
(`IsRadiallySymmetricLaw μ a` and `IsRadiallySymmetricLaw ν a`), then their survival and
cumulative copula Rényi inaccuracies coincide: `SCRI_γ(μ, ν) = CCRI_γ(μ, ν)`. -/
theorem prop4_2_scri_eq_ccri {d : ℕ} (γ : ℝ) {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    {a : Fin d → ℝ} (hμ : IsRadiallySymmetricLaw μ a) (hν : IsRadiallySymmetricLaw ν a) :
    scri γ μ ν = ccri γ μ ν := by
  rw [scri_def, ccri_def, cubeRenyiInaccuracy_def, cubeRenyiInaccuracy_def,
    cubeRenyiIntegral_def, cubeRenyiIntegral_def]
  rw [hμ.survivalSklarCopula_eq, hν.survivalSklarCopula_eq]
  congr 2
  refine integral_congr_ae ?_
  have hae_ref : ∀ᵐ u : Fin d → unitInterval ∂volume, ∀ i : Fin d,
      (u i : ℝ) ∈ Set.Ioo 0 1 ∧
        (μ.map fun y ↦ y i).quantile (1 - (u i : ℝ)) =
          2 * a i - (μ.map fun y ↦ y i).quantile (u i) := by
    rw [ae_all_iff]
    intro i
    have _ : IsProbabilityMeasure (μ.map (fun y : Fin d → ℝ ↦ y i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    exact (measurePreserving_eval (fun _ : Fin d ↦ (volume : Measure unitInterval))
      i).quasiMeasurePreserving.ae (ae_quantile_one_sub_eq_of_map_reflect (hμ.map_eval i))
  filter_upwards [hae_ref] with u hu
  have harg : (fun i : Fin d ↦ survivalUnit (ν.map fun y ↦ y i)
      (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) =
      (fun i : Fin d ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i))) := by
    ext i
    rw [coe_survivalUnit, coe_cdfUnit]
    · have hqi := (hu i).2
      rw [show survivalFun (μ.map fun y ↦ y i) = fun s ↦ 1 - cdf (μ.map fun y ↦ y i) s from
          funext (survivalFun_def _), genInvSurvival_one_sub_cdf, hqi,
        hν.survivalFun_two_mul_sub i]
  rw [harg]

/-- If `μ` is radially symmetric about `b : Fin d → ℝ` and has open-box support
`S = ∏ i, (a i - c i, a i + c i)` (`c i > 0`) — meaning `μ Sᶜ = 0` and every open set meeting `S`
has positive `μ`-measure — then the symmetry center `b` equals `a`. -/
theorem isRadiallySymmetricLaw_center_eq_of_box_support {d : ℕ} {μ : Measure (Fin d → ℝ)}
    {a b c : Fin d → ℝ} (hc : ∀ i, 0 < c i) (hμ : IsRadiallySymmetricLaw μ b)
    (hsupp_out : μ (Set.univ.pi fun i ↦ Set.Ioo (a i - c i) (a i + c i))ᶜ = 0)
    (hsupp_in : ∀ U : Set (Fin d → ℝ), IsOpen U →
      (U ∩ Set.univ.pi fun i ↦ Set.Ioo (a i - c i) (a i + c i)).Nonempty → μ U ≠ 0) :
    b = a := by
  let S : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Set.Ioo (a i - c i) (a i + c i)
  let R : (Fin d → ℝ) → (Fin d → ℝ) := fun x j ↦ 2 * b j - x j
  have hR_meas : Measurable R :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.sub (measurable_pi_apply j)
  have href : μ.map R = μ := (isRadiallySymmetricLaw_iff_map_reflect μ b).mp hμ
  ext i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let lo : ℝ := max (a i - c i) (2 * b i - (a i - c i))
    have hlo_lt : lo < a i + c i := max_lt (by linarith [hc i]) (by linarith)
    let U : Set (Fin d → ℝ) := (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Ioo lo (a i + c i)
    have hU_open : IsOpen U := isOpen_Ioo.preimage (continuous_apply i)
    have hU_ne : (U ∩ S).Nonempty := by
      refine ⟨Function.update a i ((lo + (a i + c i)) / 2), ?_, ?_⟩
      · simp only [U, Set.mem_preimage, Function.update_self, Set.mem_Ioo]
        exact ⟨by linarith, by linarith⟩
      · intro j _
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, Set.mem_Ioo]
          exact ⟨by linarith [le_max_left (a j - c j) (2 * b j - (a j - c j))], by linarith⟩
        · simp only [Function.update_of_ne hj, Set.mem_Ioo]
          exact ⟨by linarith [hc j], by linarith [hc j]⟩
    have hU_zero : μ U = 0 := by
      rw [← href, Measure.map_apply hR_meas hU_open.measurableSet]
      refine measure_mono_null (t := Sᶜ) (fun y hy hyS ↦ ?_) hsupp_out
      have hyU : lo < 2 * b i - y i := hy.1
      have h2 : 2 * b i - (a i - c i) < 2 * b i - y i :=
        (le_max_right (a i - c i) _).trans_lt hyU
      have hyi : a i - c i < y i := (hyS i trivial).1
      linarith
    exact hsupp_in U hU_open hU_ne hU_zero
  · let hi : ℝ := min (a i + c i) (2 * b i - (a i + c i))
    have hlt_hi : a i - c i < hi := lt_min (by linarith [hc i]) (by linarith)
    let U : Set (Fin d → ℝ) := (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Ioo (a i - c i) hi
    have hU_open : IsOpen U := isOpen_Ioo.preimage (continuous_apply i)
    have hU_ne : (U ∩ S).Nonempty := by
      refine ⟨Function.update a i (((a i - c i) + hi) / 2), ?_, ?_⟩
      · simp only [U, Set.mem_preimage, Function.update_self, Set.mem_Ioo]
        exact ⟨by linarith, by linarith⟩
      · intro j _
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, Set.mem_Ioo]
          exact ⟨by linarith, by linarith [min_le_left (a j + c j) (2 * b j - (a j + c j))]⟩
        · simp only [Function.update_of_ne hj, Set.mem_Ioo]
          exact ⟨by linarith [hc j], by linarith [hc j]⟩
    have hU_zero : μ U = 0 := by
      rw [← href, Measure.map_apply hR_meas hU_open.measurableSet]
      refine measure_mono_null (t := Sᶜ) (fun y hy hyS ↦ ?_) hsupp_out
      have hyU : 2 * b i - y i < hi := hy.2
      have h2 : 2 * b i - y i < 2 * b i - (a i + c i) :=
        hyU.trans_le (min_le_right (a i + c i) _)
      have hyi : y i < a i + c i := (hyS i trivial).2
      linarith
    exact hsupp_in U hU_open hU_ne hU_zero

/-- If `μ` and `ν` share the open-box support `S = ∏ i, (a i - c i, a i + c i)` (`c i > 0`) and
are radially symmetric (`∃ b, IsRadiallySymmetricLaw μ b` and `∃ b', IsRadiallySymmetricLaw ν b'`),
then both symmetry centers equal `a` and `SCRI_γ(μ, ν) = CCRI_γ(μ, ν)`. -/
theorem prop4_2_of_common_box_support {d : ℕ} (γ : ℝ) {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    {a c : Fin d → ℝ} (hc : ∀ i, 0 < c i)
    (hμ_out : μ (Set.univ.pi fun i ↦ Set.Ioo (a i - c i) (a i + c i))ᶜ = 0)
    (hμ_in : ∀ U : Set (Fin d → ℝ), IsOpen U →
      (U ∩ Set.univ.pi fun i ↦ Set.Ioo (a i - c i) (a i + c i)).Nonempty → μ U ≠ 0)
    (hν_out : ν (Set.univ.pi fun i ↦ Set.Ioo (a i - c i) (a i + c i))ᶜ = 0)
    (hν_in : ∀ U : Set (Fin d → ℝ), IsOpen U →
      (U ∩ Set.univ.pi fun i ↦ Set.Ioo (a i - c i) (a i + c i)).Nonempty → ν U ≠ 0)
    (hμ_sym : ∃ b : Fin d → ℝ, IsRadiallySymmetricLaw μ b)
    (hν_sym : ∃ b' : Fin d → ℝ, IsRadiallySymmetricLaw ν b') :
    scri γ μ ν = ccri γ μ ν := by
  obtain ⟨b, hb⟩ := hμ_sym
  obtain ⟨b', hb'⟩ := hν_sym
  rw [isRadiallySymmetricLaw_center_eq_of_box_support hc hb hμ_out hμ_in] at hb
  rw [isRadiallySymmetricLaw_center_eq_of_box_support hc hb' hν_out hν_in] at hb'
  exact prop4_2_scri_eq_ccri γ hb hb'

end Papers.arxiv_2502_17215
