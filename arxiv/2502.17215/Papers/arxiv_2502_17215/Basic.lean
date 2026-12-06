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

public import PaperLib.Probability.Cdf.SurvivalInverse
public import PaperLib.Probability.Copula.DiagonalTail
public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.Copula.Multivariate.Basic
public import PaperLib.Probability.Copula.Multivariate.FrechetLower
public import PaperLib.Probability.Copula.Multivariate.Measure
public import PaperLib.Probability.Copula.Multivariate.Survival
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Probability.Distributions.Exponential.Quantile

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Density

/-!
# Background Inaccuracy Functionals, Multivariate Survival Sklar, Co-Copulas, and Comparison Engine

This module provides the shared analytic and multivariate copula foundations for Saha and Kayal,
*Multivariate Rényi inaccuracy measures based on copulas: properties and application*
(arXiv:2502.17215v1):

1. **Background inaccuracy and entropy functionals (`eq1.1`–`eq1.8`)**: `renyiFactor γ = (1 - γ)⁻¹`,
   `kerridgeInaccuracy`, `shannonEntropyDensity`, `renyiEntropyDensity`, `nathRenyiInaccuracy`,
   `cumResidualInaccuracy`, `cumPastInaccuracy`, `jointCdfPi`, `jointSurvivalPi`,
   `multivariateCumResidualInaccuracy`, and `multivariateCumPastInaccuracy`.
2. **Multivariate survival Sklar theorem, co-copula, and dual copula**: `survivalSklarCopula`,
   `existsUnique_multivariateCopula_jointSurvivalPi`, `coCopula`, `dualCopula`, their exceedance
   probabilities, and bivariate bridges via `MultivariateCopula.equivBivariate`.
3. **Multivariate radial symmetry and orthant orders**: `IsRadiallySymmetricLaw`, its equivalence
   with `jointCdfPi x = jointSurvivalPi (2 * a - x)`, quantile reflection identities,
   `LowerOrthantLe`, and `UpperOrthantLe` with Sklar copula comparison lemmas.
4. **Core copula Rényi inaccuracy kernel and calculus engine**: `cubeRenyiIntegral`,
   `cubeRenyiInaccuracy`, `cubeKerridgeInaccuracy`, comparison and scaling theorems for `γ > 1` and
   `0 < γ < 1`, coordinate power-substitution change of variables on `Fin d → unitInterval`,
   2D/3D interval-integral bridges, and exponential marginal helpers.

## Main declarations

* `Papers.«arxiv-2502.17215».renyiFactor`, `Papers.«arxiv-2502.17215».kerridgeInaccuracy`,
  `Papers.«arxiv-2502.17215».nathRenyiInaccuracy`,
  `Papers.«arxiv-2502.17215».cumResidualInaccuracy`,
  `Papers.«arxiv-2502.17215».cumPastInaccuracy`,
  `Papers.«arxiv-2502.17215».multivariateCumResidualInaccuracy`,
  `Papers.«arxiv-2502.17215».multivariateCumPastInaccuracy`.
* `Papers.«arxiv-2502.17215».survivalSklarCopula`,
  `Papers.«arxiv-2502.17215».jointSurvivalPi_eq_survivalSklarCopula`,
  `Papers.«arxiv-2502.17215».coCopula`, `Papers.«arxiv-2502.17215».dualCopula`.
* `Papers.«arxiv-2502.17215».IsRadiallySymmetricLaw`,
  `Papers.«arxiv-2502.17215».LowerOrthantLe`, `Papers.«arxiv-2502.17215».UpperOrthantLe`.
* `Papers.«arxiv-2502.17215».cubeRenyiInaccuracy`,
  `Papers.«arxiv-2502.17215».integral_cube_comp_rpow`,
  `Papers.«arxiv-2502.17215».integral_cube_two`, `Papers.«arxiv-2502.17215».integral_cube_three`.

## Source correspondence

* Section 1 (`eq1.1`–`eq1.8`): `renyiFactor`, `kerridgeInaccuracy`, `shannonEntropyDensity`,
  `renyiEntropyDensity`, `nathRenyiInaccuracy`, `cumResidualInaccuracy`, `cumPastInaccuracy`,
  `multivariateCumResidualInaccuracy`, `multivariateCumPastInaccuracy`.
* Section 2: `survivalSklarCopula`, `coCopula`, `dualCopula`, `IsRadiallySymmetricLaw`,
  `LowerOrthantLe`, `UpperOrthantLe`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2502_17215

/-! ### 1. Background Inaccuracy and Entropy Functionals (`eq1.1`–`eq1.8`) -/

section BackgroundInaccuracy

/-- The Rényi inaccuracy scaling factor `ψ(γ) = (1 - γ)⁻¹`. -/
@[nolint defsWithUnderscore] def renyiFactor (γ : ℝ) : ℝ := (1 - γ)⁻¹
theorem renyiFactor_def (γ : ℝ) : renyiFactor γ = (1 - γ)⁻¹ := (rfl)
theorem renyiFactor_eq_one_div (γ : ℝ) : renyiFactor γ = 1 / (1 - γ) := (one_div _).symm
theorem renyiFactor_pos_of_lt_one {γ : ℝ} (hγ : γ < 1) : 0 < renyiFactor γ :=
  inv_pos.mpr (sub_pos.mpr hγ)
theorem renyiFactor_neg_of_one_lt {γ : ℝ} (hγ : 1 < γ) : renyiFactor γ < 0 :=
  inv_neg''.mpr (sub_neg.mpr hγ)
theorem renyiFactor_mul_log_le_of_one_lt {γ I₁ I₂ : ℝ} (hγ : 1 < γ) (hI₁ : 0 < I₁)
    (hle : I₁ ≤ I₂) : renyiFactor γ * Real.log I₂ ≤ renyiFactor γ * Real.log I₁ :=
  mul_le_mul_of_nonpos_left (Real.log_le_log hI₁ hle) (renyiFactor_neg_of_one_lt hγ).le
theorem renyiFactor_mul_log_le_of_lt_one {γ I₁ I₂ : ℝ} (hγ : γ < 1) (hI₁ : 0 < I₁)
    (hle : I₁ ≤ I₂) : renyiFactor γ * Real.log I₁ ≤ renyiFactor γ * Real.log I₂ :=
  mul_le_mul_of_nonneg_left (Real.log_le_log hI₁ hle) (renyiFactor_pos_of_lt_one hγ).le

/-- Kerridge inaccuracy `-∫_{x > 0} f(x) log g(x) dx`. -/
@[nolint defsWithUnderscore] def kerridgeInaccuracy (f g : ℝ → ℝ) : ℝ :=
  -∫ x in Set.Ioi (0 : ℝ), f x * Real.log (g x)

theorem kerridgeInaccuracy_def (f g : ℝ → ℝ) :
    kerridgeInaccuracy f g = -∫ x in Set.Ioi (0 : ℝ), f x * Real.log (g x) := (rfl)

/-- Differential Shannon entropy `-∫_{x > 0} f(x) log f(x) dx`. -/
@[nolint defsWithUnderscore] def shannonEntropyDensity (f : ℝ → ℝ) : ℝ :=
  -∫ x in Set.Ioi (0 : ℝ), f x * Real.log (f x)

theorem shannonEntropyDensity_def (f : ℝ → ℝ) :
    shannonEntropyDensity f = -∫ x in Set.Ioi (0 : ℝ), f x * Real.log (f x) := (rfl)

@[simp]
theorem kerridgeInaccuracy_self (f : ℝ → ℝ) :
    kerridgeInaccuracy f f = shannonEntropyDensity f := (rfl)

/-- Expectation representation `I(X, Y) = E_{f_X}[-log f_Y(X)]` when `μ` has density `f` on
`(0, ∞)`. -/
theorem kerridgeInaccuracy_eq_integral_neg_log {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hμ : μ = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf : AEMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))))
    (hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f) :
    kerridgeInaccuracy f g = ∫ x, -Real.log (g x) ∂μ := by
  rw [kerridgeInaccuracy_def, hμ, TauCeti.Probability.integral_withDensity_ofReal hf hnn,
    ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [smul_eq_mul])

/-- Differential Rényi entropy `ψ(γ) log ∫_{x > 0} f(x)^γ dx`. -/
@[nolint defsWithUnderscore] def renyiEntropyDensity (γ : ℝ) (f : ℝ → ℝ) : ℝ :=
  renyiFactor γ * Real.log (∫ x in Set.Ioi (0 : ℝ), f x ^ γ)

/-- Nath's Rényi inaccuracy measure `ψ(γ) log ∫_{x > 0} f(x) g(x)^{γ - 1} dx`. -/
@[nolint defsWithUnderscore] def nathRenyiInaccuracy (γ : ℝ) (f g : ℝ → ℝ) : ℝ :=
  renyiFactor γ * Real.log (∫ x in Set.Ioi (0 : ℝ), f x * g x ^ (γ - 1))

private lemma mul_rpow_sub_one_eq_rpow {x γ : ℝ} (hx : 0 ≤ x) (hγ : γ ≠ 0) :
    x * x ^ (γ - 1) = x ^ γ := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.zero_rpow hγ]
  · calc x * x ^ (γ - 1) = x ^ (1 : ℝ) * x ^ (γ - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (γ - 1)) := (Real.rpow_add hpos 1 (γ - 1)).symm
      _ = x ^ γ := by ring_nf

theorem nathRenyiInaccuracy_self {γ : ℝ} (hγ : γ ≠ 0) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x) :
    nathRenyiInaccuracy γ f f = renyiEntropyDensity γ f := by
  rw [nathRenyiInaccuracy, renyiEntropyDensity]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ mul_rpow_sub_one_eq_rpow (hf x hx) hγ

/-- Univariate cumulative residual Rényi inaccuracy `CRI_γ(μ, ν)` on `(0, ∞)`. -/
@[nolint defsWithUnderscore] def cumResidualInaccuracy (γ : ℝ) (μ ν : Measure ℝ) : ℝ :=
  renyiFactor γ * Real.log (∫ x in Set.Ioi (0 : ℝ), survivalFun μ x * survivalFun ν x ^ (γ - 1))

/-- Univariate cumulative residual Rényi entropy `ψ(γ) log ∫_{x > 0} S_μ(x)^γ dx`. -/
@[nolint defsWithUnderscore] def cumResidualEntropy (γ : ℝ) (μ : Measure ℝ) : ℝ :=
  renyiFactor γ * Real.log (∫ x in Set.Ioi (0 : ℝ), survivalFun μ x ^ γ)

theorem cumResidualInaccuracy_self {γ : ℝ} (hγ : γ ≠ 0) (μ : Measure ℝ) :
    cumResidualInaccuracy γ μ μ = cumResidualEntropy γ μ := by
  rw [cumResidualInaccuracy, cumResidualEntropy]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
    mul_rpow_sub_one_eq_rpow (survivalFun_nonneg μ x) hγ

/-- Univariate cumulative past Rényi inaccuracy `CRI^*_γ(μ, ν)` on `(0, ∞)`. -/
@[nolint defsWithUnderscore] def cumPastInaccuracy (γ : ℝ) (μ ν : Measure ℝ) : ℝ :=
  renyiFactor γ * Real.log (∫ x in Set.Ioi (0 : ℝ), cdf μ x * cdf ν x ^ (γ - 1))

/-- Univariate cumulative past Rényi entropy `ψ(γ) log ∫_{x > 0} F_μ(x)^γ dx`. -/
@[nolint defsWithUnderscore] def cumPastEntropy (γ : ℝ) (μ : Measure ℝ) : ℝ :=
  renyiFactor γ * Real.log (∫ x in Set.Ioi (0 : ℝ), cdf μ x ^ γ)

theorem cumPastInaccuracy_self {γ : ℝ} (hγ : γ ≠ 0) (μ : Measure ℝ) :
    cumPastInaccuracy γ μ μ = cumPastEntropy γ μ := by
  rw [cumPastInaccuracy, cumPastEntropy]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
    mul_rpow_sub_one_eq_rpow (cdf_nonneg μ x) hγ

/-- Multivariate joint cumulative distribution function `F_μ(x) = μ.real {y | ∀ i, y i ≤ x i}`
on `Fin d → ℝ`. -/
@[nolint defsWithUnderscore]
def jointCdfPi {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ := μ.real (Set.Iic x)
theorem jointCdfPi_def {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    jointCdfPi μ x = μ.real (Set.Iic x) := (rfl)
theorem jointCdfPi_nonneg {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    0 ≤ jointCdfPi μ x := measureReal_nonneg
theorem jointCdfPi_le_one {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (x : Fin d → ℝ) : jointCdfPi μ x ≤ 1 := measureReal_le_one
theorem jointCdfPi_mono {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] {x y : Fin d → ℝ}
    (hxy : x ≤ y) : jointCdfPi μ x ≤ jointCdfPi μ y :=
  measureReal_mono (Set.Iic_subset_Iic.mpr hxy)

@[simp]
theorem jointCdfPi_pi {d : ℕ} (μ : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (x : Fin d → ℝ) : jointCdfPi (Measure.pi μ) x = ∏ i : Fin d, cdf (μ i) (x i) := by
  have hset : Set.Iic x = Set.univ.pi fun i ↦ Set.Iic (x i) := by ext y; simp
  rw [jointCdfPi_def, hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← measureReal_def, ← cdf_eq_real]

/-- Multivariate joint survival function `S_μ(x) = μ.real {y | ∀ i, x i < y i}` on
`Fin d → ℝ`. -/
@[nolint defsWithUnderscore]
def jointSurvivalPi {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  μ.real {y : Fin d → ℝ | ∀ i, x i < y i}
theorem jointSurvivalPi_def {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    jointSurvivalPi μ x = μ.real {y : Fin d → ℝ | ∀ i, x i < y i} := (rfl)
theorem jointSurvivalPi_nonneg {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    0 ≤ jointSurvivalPi μ x := measureReal_nonneg
theorem jointSurvivalPi_le_one {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (x : Fin d → ℝ) : jointSurvivalPi μ x ≤ 1 := measureReal_le_one
theorem jointSurvivalPi_anti {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] {x y : Fin d → ℝ}
    (hxy : x ≤ y) : jointSurvivalPi μ y ≤ jointSurvivalPi μ x :=
  measureReal_mono fun _ hz i ↦ (hxy i).trans_lt (hz i)

@[simp]
theorem jointSurvivalPi_pi {d : ℕ} (μ : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (x : Fin d → ℝ) :
    jointSurvivalPi (Measure.pi μ) x = ∏ i : Fin d, survivalFun (μ i) (x i) := by
  have hset : {y : Fin d → ℝ | ∀ i, x i < y i} = Set.univ.pi fun i ↦ Set.Ioi (x i) := by
    ext y; simp
  rw [jointSurvivalPi_def, hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← measureReal_def, ← survivalFun_eq_measureReal_Ioi]

/-- Bivariate identification of `jointCdfPi` with `ProbabilityTheory.jointCdf`. -/
theorem jointCdfPi_eq_jointCdf (π : Measure (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    jointCdfPi π x = jointCdf (π.map MeasurableEquiv.finTwoArrow) (x 0) (x 1) := by
  rw [jointCdfPi_def, jointCdf_def,
    map_measureReal_apply MeasurableEquiv.finTwoArrow.measurable
      (measurableSet_Iic.prod measurableSet_Iic)]
  congr 1; ext y; simp [MeasurableEquiv.finTwoArrow, Pi.le_def, Fin.forall_fin_two]

/-- Bivariate identification of `jointSurvivalPi` with `ProbabilityTheory.jointSurvival`. -/
theorem jointSurvivalPi_eq_jointSurvival (π : Measure (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    jointSurvivalPi π x = jointSurvival (π.map MeasurableEquiv.finTwoArrow) (x 0) (x 1) := by
  rw [jointSurvivalPi_def, jointSurvival_def,
    map_measureReal_apply MeasurableEquiv.finTwoArrow.measurable
      (measurableSet_Ioi.prod measurableSet_Ioi)]
  congr 1; ext y; simp [MeasurableEquiv.finTwoArrow, Fin.forall_fin_two]

/-- Multivariate cumulative residual Rényi inaccuracy `MCRI_γ(μ, ν)` on `(0, ∞)^d`. -/
@[nolint defsWithUnderscore]
def multivariateCumResidualInaccuracy {d : ℕ} (γ : ℝ) (μ ν : Measure (Fin d → ℝ)) : ℝ :=
  renyiFactor γ *
    Real.log (∫ x in {x : Fin d → ℝ | ∀ i, 0 < x i},
      jointSurvivalPi μ x * jointSurvivalPi ν x ^ (γ - 1))

/-- Multivariate cumulative past Rényi inaccuracy `MCRI^*_γ(μ, ν)` on `(0, ∞)^d`. -/
@[nolint defsWithUnderscore]
def multivariateCumPastInaccuracy {d : ℕ} (γ : ℝ) (μ ν : Measure (Fin d → ℝ)) : ℝ :=
  renyiFactor γ *
    Real.log (∫ x in {x : Fin d → ℝ | ∀ i, 0 < x i},
      jointCdfPi μ x * jointCdfPi ν x ^ (γ - 1))

end BackgroundInaccuracy

/-! ### 2. Multivariate Survival Sklar's Theorem, Co-Copulas, and Dual Copulas -/

section SurvivalSklarAndCoDual

private lemma dense_range_pi_fun {d : ℕ} {f : Fin d → ℝ → unitInterval}
    (hf : ∀ i, Dense (Set.range (f i))) :
    Dense (Set.range (fun (x : Fin d → ℝ) (i : Fin d) ↦ f i (x i))) := by
  have hpi : Set.range (fun (x : Fin d → ℝ) (i : Fin d) ↦ f i (x i)) =
      Set.pi Set.univ (fun i : Fin d ↦ Set.range (f i)) := by
    ext u; simp only [Set.mem_range, Set.mem_univ_pi]
    exact ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, congrFun hx i⟩,
      fun h ↦ by choose x hx using h; exact ⟨x, funext hx⟩⟩
  rw [hpi]; exact dense_pi Set.univ fun i _ ↦ hf i

/-- **Multivariate survival Sklar copula** `(multivariateSklarCopula π).survival`. -/
@[nolint defsWithUnderscore]
def survivalSklarCopula {d : ℕ} (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))] : MultivariateCopula d :=
  (multivariateSklarCopula π).survival

theorem survivalSklarCopula_def {d : ℕ} (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))] :
    survivalSklarCopula π = (multivariateSklarCopula π).survival := (rfl)

@[simp, grind =]
theorem survivalSklarCopula_apply {d : ℕ} (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))] (u : Fin d → unitInterval) :
    survivalSklarCopula π u =
      hyperrectVol (multivariateSklarCopula π) (fun i ↦ unitInterval.symm (u i)) 1 :=
  (multivariateSklarCopula π).survival_apply u

@[simp]
theorem survivalSklarCopula_survival {d : ℕ} (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))] :
    (survivalSklarCopula π).survival = multivariateSklarCopula π :=
  (multivariateSklarCopula π).survival_survival

/-- **Multivariate survival Sklar representation**. -/
theorem jointSurvivalPi_eq_survivalSklarCopula {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))]
    (x : Fin d → ℝ) :
    jointSurvivalPi π x =
      survivalSklarCopula π (fun i ↦ survivalUnit (π.map fun y ↦ y i) (x i)) := by
  let μ : Fin d → Measure ℝ := fun i ↦ π.map (fun y ↦ y i)
  let Y : Fin d → (Fin d → ℝ) → ℝ := fun i y ↦ cdf (μ i) (y i)
  have hY : ∀ i, Measurable (Y i) := fun i ↦
    (monotone_cdf _).measurable.comp (measurable_pi_apply i)
  let a : Fin d → unitInterval := fun i ↦ cdfUnit (μ i) (x i)
  have ha1 : a ≤ (1 : Fin d → unitInterval) := fun _ ↦ unitInterval.le_one'
  have hsymm : (fun i ↦ unitInterval.symm (survivalUnit (μ i) (x i))) = a :=
    funext fun i ↦ symm_survivalUnit (μ i) (x i)
  have hfun : (multivariateSklarCopula π : (Fin d → unitInterval) → ℝ) =
      fun u ↦ π.real {y : Fin d → ℝ | ∀ i, Y i y ≤ u i} := by
    ext u; rw [multivariateSklarCopula_apply]; congr 1; ext y; simp only [Set.mem_ofPred_eq]
    exact forall_congr' fun i ↦ by rw [← Subtype.coe_le_coe, coe_cdfUnit]
  rw [survivalSklarCopula_apply, hsymm, hfun, hyperrectVol_measureReal_sublevel π Y hY ha1,
    jointSurvivalPi_def]
  let S : Set (Fin d → ℝ) := {y | ∀ i, (a i : ℝ) < Y i y ∧ Y i y ≤ (1 : unitInterval)}
  let T : Set (Fin d → ℝ) := {y | ∀ i, x i < y i}
  refine (measureReal_eq_measureReal_of_null_sdiff (s := S) (t := T) ?_ ?_).symm
  · intro y hy i
    have hlt : cdf (μ i) (x i) < cdf (μ i) (y i) := by
      simpa only [a, Y, coe_cdfUnit] using (hy i).1
    exact not_le.mp fun hyx ↦ hlt.not_ge (monotone_cdf _ hyx)
  · rw [measureReal_eq_zero_iff]
    let P (i : Fin d) : Set ℝ := {z : ℝ | x i < z ∧ cdf (μ i) (x i) = cdf (μ i) z}
    have hsub : T \ S ⊆ ⋃ i : Fin d, (fun y : Fin d → ℝ ↦ y i) ⁻¹' P i := by
      intro y ⟨hyT, hyS⟩
      obtain ⟨i, hi⟩ : ∃ i, ¬ ((a i : ℝ) < Y i y ∧ Y i y ≤ (1 : unitInterval)) := by
        by_contra h; exact hyS fun i ↦ not_not.mp (not_exists.mp h i)
      have hle_cdf : Y i y ≤ (a i : ℝ) := not_lt.mp fun hlt ↦ hi ⟨hlt, cdf_le_one _ _⟩
      have hge_cdf : (a i : ℝ) ≤ Y i y := by
        simpa only [a, Y, coe_cdfUnit] using monotone_cdf (μ i) (hyT i).le
      refine Set.mem_iUnion.mpr ⟨i, hyT i, ?_⟩
      simpa only [a, Y, coe_cdfUnit] using le_antisymm hge_cdf hle_cdf
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    have hPi_meas : MeasurableSet (P i) :=
      measurableSet_Ioi.inter (measurableSet_eq_fun measurable_const (monotone_cdf _).measurable)
    have _ : IsProbabilityMeasure (μ i) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    rw [← Measure.map_apply (measurable_pi_apply i) hPi_meas]; exact Measure.measure_plateau_eq_zero

/-- **Uniqueness of the multivariate survival copula**. -/
theorem eq_survivalSklarCopula_of_jointSurvivalPi_eq {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))]
    {C : MultivariateCopula d}
    (hC : ∀ x : Fin d → ℝ,
      jointSurvivalPi π x = C (fun i ↦ survivalUnit (π.map fun y ↦ y i) (x i))) :
    C = survivalSklarCopula π := by
  have hd_range := dense_range_pi_fun (d := d)
    (f := fun i x ↦ survivalUnit (π.map fun y ↦ y i) x) fun i ↦ by
      have _ : IsProbabilityMeasure (π.map (fun y : Fin d → ℝ ↦ y i)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr
          inferInstance
      exact dense_range_survivalUnit _
  have hfun : (C : (Fin d → unitInterval) → ℝ) = survivalSklarCopula π := by
    refine Continuous.ext_on hd_range C.continuous (survivalSklarCopula π).continuous ?_
    rintro _ ⟨x, rfl⟩; rw [← hC x, jointSurvivalPi_eq_survivalSklarCopula π x]
  exact MultivariateCopula.ext fun u ↦ congrFun hfun u

/-- **Multivariate survival Sklar representation and uniqueness theorem**. -/
theorem existsUnique_multivariateCopula_jointSurvivalPi {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))] :
    ∃! C : MultivariateCopula d, ∀ x : Fin d → ℝ,
      jointSurvivalPi π x = C (fun i ↦ survivalUnit (π.map fun y ↦ y i) (x i)) :=
  ⟨survivalSklarCopula π, jointSurvivalPi_eq_survivalSklarCopula π,
    fun _ hC ↦ eq_survivalSklarCopula_of_jointSurvivalPi_eq π hC⟩

@[simp]
theorem survivalSklarCopula_pi {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] :
    survivalSklarCopula (Measure.pi μ) = MultivariateCopula.indep d := by
  rw [survivalSklarCopula_def, multivariateSklarCopula_pi, MultivariateCopula.survival_indep]

@[simp]
theorem survivalSklarCopula_measure {d : ℕ} [NeZero d] (C : MultivariateCopula d) :
    survivalSklarCopula C.measure = C.survival := by
  rw [survivalSklarCopula_def, multivariateSklarCopula_measure]

/-- Bivariate identification of `survivalSklarCopula` with `ProbabilityTheory.survivalCopula`. -/
theorem equivBivariate_survivalSklarCopula (π : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure π]
    [∀ i : Fin 2, NullSingletonClass (π.map (fun x ↦ x i))] :
    MultivariateCopula.equivBivariate (survivalSklarCopula π) =
      @survivalCopula (π.map MeasurableEquiv.finTwoArrow) inferInstance
        (by rw [Measure.fst, Measure.map_map measurable_fst MeasurableEquiv.finTwoArrow.measurable]
            exact inferInstanceAs (NullSingletonClass (π.map (fun x ↦ x 0))))
        (by rw [Measure.snd, Measure.map_map measurable_snd MeasurableEquiv.finTwoArrow.measurable]
            exact inferInstanceAs (NullSingletonClass (π.map (fun x ↦ x 1)))) := by
  let ν : Measure (ℝ × ℝ) := π.map MeasurableEquiv.finTwoArrow
  have hfst : ν.fst = π.map (fun x ↦ x 0) := by
    rw [Measure.fst, Measure.map_map measurable_fst MeasurableEquiv.finTwoArrow.measurable]; rfl
  have hsnd : ν.snd = π.map (fun x ↦ x 1) := by
    rw [Measure.snd, Measure.map_map measurable_snd MeasurableEquiv.finTwoArrow.measurable]; rfl
  let _ : NullSingletonClass ν.fst := hfst ▸ inferInstance
  let _ : NullSingletonClass ν.snd := hsnd ▸ inferInstance
  refine eq_survivalCopula_of_jointSurvival_eq ν fun x y ↦ ?_
  have hjoint := jointSurvivalPi_eq_survivalSklarCopula π ![x, y]
  rw [jointSurvivalPi_eq_jointSurvival] at hjoint
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hjoint
  rw [hjoint, MultivariateCopula.equivBivariate_apply]
  congr 1; ext i; fin_cases i <;> simp [hfst, hsnd]
/-- The **multivariate co-copula** `C^*(u) = 1 - C(1 - u)`. -/
@[nolint defsWithUnderscore]
def coCopula {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) : ℝ :=
  1 - C (fun i ↦ unitInterval.symm (u i))
theorem coCopula_def {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    coCopula C u = 1 - C (fun i ↦ unitInterval.symm (u i)) := (rfl)
/-- The **multivariate dual copula** `C̃(u) = 1 - Ĉ(1 - u)`. -/
@[nolint defsWithUnderscore]
def dualCopula {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) : ℝ :=
  1 - C.survival (fun i ↦ unitInterval.symm (u i))
theorem dualCopula_def {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    dualCopula C u = 1 - C.survival (fun i ↦ unitInterval.symm (u i)) := (rfl)
theorem coCopula_eq_dualCopula_survival {d : ℕ} (C : MultivariateCopula d)
    (u : Fin d → unitInterval) : coCopula C u = dualCopula C.survival u := by
  rw [coCopula_def, dualCopula_def, C.survival_survival]
theorem dualCopula_eq_coCopula_survival {d : ℕ} (C : MultivariateCopula d)
    (u : Fin d → unitInterval) : dualCopula C u = coCopula C.survival u := (rfl)
theorem coCopula_mem_Icc {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (u : Fin d → unitInterval) : coCopula C u ∈ Set.Icc 0 1 :=
  let h := C.mem_Icc (fun i ↦ unitInterval.symm (u i)); ⟨sub_nonneg.mpr h.2, sub_le_self 1 h.1⟩
theorem coCopula_nonneg {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (u : Fin d → unitInterval) : 0 ≤ coCopula C u := (coCopula_mem_Icc C u).1
theorem coCopula_le_one {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (u : Fin d → unitInterval) : coCopula C u ≤ 1 := (coCopula_mem_Icc C u).2
theorem dualCopula_mem_Icc {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (u : Fin d → unitInterval) : dualCopula C u ∈ Set.Icc 0 1 := coCopula_mem_Icc C.survival u
theorem dualCopula_nonneg {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (u : Fin d → unitInterval) : 0 ≤ dualCopula C u := (dualCopula_mem_Icc C u).1
theorem dualCopula_le_one {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (u : Fin d → unitInterval) : dualCopula C u ≤ 1 := (dualCopula_mem_Icc C u).2
theorem continuous_coCopula {d : ℕ} (C : MultivariateCopula d) : Continuous (coCopula C) :=
  continuous_const.sub (C.continuous.comp
    (continuous_pi fun i ↦ unitInterval.continuous_symm.comp (continuous_apply i)))
theorem continuous_dualCopula {d : ℕ} (C : MultivariateCopula d) : Continuous (dualCopula C) :=
  continuous_coCopula C.survival
@[fun_prop] theorem measurable_coCopula {d : ℕ} (C : MultivariateCopula d) :
    Measurable (coCopula C) := (continuous_coCopula C).measurable
@[fun_prop] theorem measurable_dualCopula {d : ℕ} (C : MultivariateCopula d) :
    Measurable (dualCopula C) := (continuous_dualCopula C).measurable
theorem coCopula_mono {d : ℕ} (C : MultivariateCopula d) {u v : Fin d → unitInterval}
    (huv : u ≤ v) : coCopula C u ≤ coCopula C v :=
  sub_le_sub_left (C.mono fun i ↦ unitInterval.symm_le_symm.mpr (huv i)) 1
theorem dualCopula_mono {d : ℕ} (C : MultivariateCopula d) {u v : Fin d → unitInterval}
    (huv : u ≤ v) : dualCopula C u ≤ dualCopula C v := coCopula_mono C.survival huv
theorem coCopula_anti_copula {d : ℕ} {C₁ C₂ : MultivariateCopula d} (h : C₁ ≤ C₂)
    (u : Fin d → unitInterval) : coCopula C₂ u ≤ coCopula C₁ u :=
  sub_le_sub_left (h (fun i ↦ unitInterval.symm (u i))) 1
theorem dualCopula_anti_survival {d : ℕ} {C₁ C₂ : MultivariateCopula d}
    (h : C₁.survival ≤ C₂.survival) (u : Fin d → unitInterval) :
    dualCopula C₂ u ≤ dualCopula C₁ u := coCopula_anti_copula h u

@[simp]
theorem coCopula_indep (d : ℕ) (u : Fin d → unitInterval) :
    coCopula (MultivariateCopula.indep d) u = 1 - ∏ i : Fin d, (1 - (u i : ℝ)) := by
  simp [coCopula_def, unitInterval.coe_symm_eq]

@[simp]
theorem dualCopula_indep (d : ℕ) (u : Fin d → unitInterval) :
    dualCopula (MultivariateCopula.indep d) u = 1 - ∏ i : Fin d, (1 - (u i : ℝ)) := by
  rw [dualCopula_eq_coCopula_survival, MultivariateCopula.survival_indep, coCopula_indep]

@[simp]
theorem coCopula_frechetUpper (d : ℕ) [NeZero d] (u : Fin d → unitInterval) :
    coCopula (MultivariateCopula.frechetUpper d) u =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ (u i : ℝ) := by
  rw [coCopula_def, MultivariateCopula.frechetUpper_apply]
  refine le_antisymm ?_ ?_
  · rw [sub_le_iff_le_add]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Fin d ↦ (unitInterval.symm (u i) : ℝ))
    have hsup : (u i₀ : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ (u i : ℝ) :=
      Finset.le_sup' (fun i : Fin d ↦ (u i : ℝ)) (Finset.mem_univ i₀)
    rw [hi₀, unitInterval.coe_symm_eq]; linarith
  · rw [Finset.sup'_le_iff]
    intro i _
    have hle := Finset.inf'_le (fun j : Fin d ↦ (unitInterval.symm (u j) : ℝ)) (Finset.mem_univ i)
    rw [unitInterval.coe_symm_eq] at hle; linarith

@[simp]
theorem dualCopula_frechetUpper (d : ℕ) [NeZero d] (u : Fin d → unitInterval) :
    dualCopula (MultivariateCopula.frechetUpper d) u =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ (u i : ℝ) := by
  rw [dualCopula_eq_coCopula_survival, MultivariateCopula.survival_frechetUpper,
    coCopula_frechetUpper]

theorem coCopula_two_eq (C : MultivariateCopula 2) (u v : unitInterval) :
    coCopula C ![u, v] = (MultivariateCopula.equivBivariate C).coCopula u v := by
  rw [coCopula_def, Copula.coCopula_apply, MultivariateCopula.equivBivariate_apply]
  congr 2; ext i; fin_cases i <;> rfl

theorem dualCopula_two_eq (C : MultivariateCopula 2) (u v : unitInterval) :
    dualCopula C ![u, v] = (MultivariateCopula.equivBivariate C).dual u v := by
  have harg : (fun i : Fin 2 ↦ unitInterval.symm (![u, v] i)) =
      ![unitInterval.symm u, unitInterval.symm v] := by ext i; fin_cases i <;> rfl
  rw [dualCopula_def, harg, ← MultivariateCopula.equivBivariate_apply,
    MultivariateCopula.equivBivariate_survival, Copula.survival_apply, Copula.dual_apply,
    unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, unitInterval.symm_symm,
    unitInterval.symm_symm]; ring

theorem not_isMultivariateCopula_coCopula {d : ℕ} [d.AtLeastTwo] (C : MultivariateCopula d) :
    ¬ IsMultivariateCopula d (coCopula C) := fun h ↦ by
  have hd2 : 2 ≤ d := Nat.AtLeastTwo.prop
  let u : Fin d → unitInterval := Function.update (fun _ ↦ 0) ⟨0, by omega⟩ 1
  have hu1 : u ⟨1, by omega⟩ = 0 := by simp [u, Fin.ext_iff]
  have hzero := (isMultivariateCopula_iff.mp h).1 u ⟨⟨1, by omega⟩, hu1⟩
  have hsymm : (fun i : Fin d ↦ unitInterval.symm (u i)) =
      Function.update (fun _ ↦ 1) ⟨0, by omega⟩ 0 := by
    ext i
    rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi0
    · simp [u]
    · simp only [u, Function.update_of_ne hi0, unitInterval.symm_zero]
  have hone : coCopula C u = 1 := by
    rw [coCopula_def, hsymm, C.map_update_zero, sub_zero]
  exact one_ne_zero (hone.symm.trans hzero)

theorem not_isMultivariateCopula_dualCopula {d : ℕ} [d.AtLeastTwo] (C : MultivariateCopula d) :
    ¬ IsMultivariateCopula d (dualCopula C) :=
  not_isMultivariateCopula_coCopula C.survival

/-- Probabilistic interpretation of `coCopula`. -/
theorem measureReal_exists_gt_eq_coCopula {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))]
    (x : Fin d → ℝ) :
    π.real {y : Fin d → ℝ | ∃ i, x i < y i} =
      coCopula (multivariateSklarCopula π)
        (fun i ↦ survivalUnit (π.map fun y ↦ y i) (x i)) := by
  have hcompl : {y : Fin d → ℝ | ∃ i, x i < y i} = (Set.Iic x)ᶜ := by
    ext y; simp [Set.mem_Iic, Pi.le_def]
  have harg : (fun i : Fin d ↦ unitInterval.symm (survivalUnit (π.map fun y ↦ y i) (x i))) =
      fun i ↦ cdfUnit (π.map fun y ↦ y i) (x i) :=
    funext fun i ↦ symm_survivalUnit _ _
  rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iic,
    measureReal_Iic_eq_multivariateSklarCopula π x, coCopula_def, harg]

/-- Probabilistic interpretation of `dualCopula`. -/
theorem measureReal_exists_lt_eq_dualCopula {d : ℕ} (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))]
    (x : Fin d → ℝ) :
    π.real {y : Fin d → ℝ | ∃ i, y i < x i} =
      dualCopula (multivariateSklarCopula π)
        (fun i ↦ cdfUnit (π.map fun y ↦ y i) (x i)) := by
  let S : Set (Fin d → ℝ) := {y | ∀ i, x i < y i}
  let T : Set (Fin d → ℝ) := {y | ∀ i, x i ≤ y i}
  have hT_meas : MeasurableSet T := by
    have heq : T = ⋂ i : Fin d, (fun y : Fin d → ℝ ↦ y i) ⁻¹' Set.Ici (x i) := by ext; simp [T]
    rw [heq]; exact MeasurableSet.iInter fun i ↦ measurableSet_Ici.preimage (measurable_pi_apply i)
  have hnull : π (T \ S) = 0 := by
    have hsub : T \ S ⊆ ⋃ i : Fin d, (fun y : Fin d → ℝ ↦ y i) ⁻¹' {x i} := by
      intro y ⟨hyT, hyS⟩
      obtain ⟨i, hi⟩ : ∃ i, ¬ x i < y i := by
        by_contra h; exact hyS fun i ↦ not_not.mp (not_exists.mp h i)
      exact Set.mem_iUnion.mpr ⟨i, le_antisymm (not_lt.mp hi) (hyT i)⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _), measure_singleton]
  have hST : π.real S = π.real T :=
    measureReal_eq_measureReal_of_null_sdiff (s := S) (t := T) (fun _ hy i ↦ (hy i).le)
      (by rw [measureReal_eq_zero_iff]; exact hnull)
  have hcompl : {y : Fin d → ℝ | ∃ i, y i < x i} = Tᶜ := by ext y; simp [T]
  have harg : (fun i : Fin d ↦ unitInterval.symm (cdfUnit (π.map fun y ↦ y i) (x i))) =
      fun i ↦ survivalUnit (π.map fun y ↦ y i) (x i) :=
    funext fun i ↦ (survivalUnit_eq_symm_cdfUnit _ _).symm
  rw [hcompl, probReal_compl_eq_one_sub hT_meas, ← hST, ← jointSurvivalPi_def,
    jointSurvivalPi_eq_survivalSklarCopula π x, dualCopula_def, survivalSklarCopula_def, harg]

end SurvivalSklarAndCoDual

/-! ### 3. Multivariate Radial Symmetry and Orthant Orders -/

section RadialSymmetryAndOrders

/-- Radial symmetry of `μ` about `a : Fin d → ℝ`. -/
@[nolint defsWithUnderscore]
def IsRadiallySymmetricLaw {d : ℕ} (μ : Measure (Fin d → ℝ)) (a : Fin d → ℝ) : Prop :=
  μ.map (fun x i ↦ x i - a i) = μ.map (fun x i ↦ a i - x i)

theorem isRadiallySymmetricLaw_def {d : ℕ} (μ : Measure (Fin d → ℝ)) (a : Fin d → ℝ) :
    IsRadiallySymmetricLaw μ a ↔ μ.map (fun x i ↦ x i - a i) = μ.map (fun x i ↦ a i - x i) :=
  Iff.rfl

private def shiftAddEquiv {d : ℕ} (a : Fin d → ℝ) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) where
  toFun x i := x i + a i
  invFun x i := x i - a i
  left_inv x := funext fun i ↦ add_sub_cancel_right (x i) (a i)
  right_inv x := funext fun i ↦ sub_add_cancel (x i) (a i)
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add measurable_const
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).sub measurable_const

theorem isRadiallySymmetricLaw_iff_map_reflect {d : ℕ} (μ : Measure (Fin d → ℝ))
    (a : Fin d → ℝ) :
    IsRadiallySymmetricLaw μ a ↔ μ.map (fun x i ↦ 2 * a i - x i) = μ := by
  let e := shiftAddEquiv a
  have h1 : (fun x : Fin d → ℝ ↦ fun i ↦ x i - a i) = e.symm := rfl
  have h2 : (fun x : Fin d → ℝ ↦ fun i ↦ 2 * a i - x i) = e ∘ (fun x i ↦ a i - x i) := by
    ext x i; simp [e, shiftAddEquiv]; ring
  have hmeas_sub : Measurable (fun (x : Fin d → ℝ) (i : Fin d) ↦ a i - x i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
  rw [isRadiallySymmetricLaw_def]
  constructor
  · intro h
    have hmap := congrArg (Measure.map e) h
    rw [h1, Measure.map_map e.measurable e.symm.measurable,
      show (e ∘ e.symm : (Fin d → ℝ) → Fin d → ℝ) = id from funext e.right_inv,
      Measure.map_id, Measure.map_map e.measurable hmeas_sub, ← h2] at hmap
    exact hmap.symm
  · intro h
    have hmap := congrArg (Measure.map e.symm) h
    have hmeas_ref : Measurable (fun (x : Fin d → ℝ) (i : Fin d) ↦ 2 * a i - x i) :=
      measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
    rw [Measure.map_map e.symm.measurable hmeas_ref] at hmap
    have hcomp : (fun x : Fin d → ℝ ↦ e.symm (fun i ↦ 2 * a i - x i)) = fun x i ↦ a i - x i := by
      ext y i; simp [e, shiftAddEquiv]; ring
    change Measure.map (fun x : Fin d → ℝ ↦ e.symm (fun i ↦ 2 * a i - x i)) μ =
      Measure.map e.symm μ at hmap
    rw [hcomp] at hmap
    exact hmap.symm

theorem IsRadiallySymmetricLaw.map_eval {d : ℕ} {μ : Measure (Fin d → ℝ)} {a : Fin d → ℝ}
    (h : IsRadiallySymmetricLaw μ a) (i : Fin d) :
    (μ.map (fun x ↦ x i)).map (fun t ↦ 2 * a i - t) = μ.map (fun x ↦ x i) := by
  have href := (isRadiallySymmetricLaw_iff_map_reflect μ a).mp h
  have hmeas_ref : Measurable (fun (x : Fin d → ℝ) (j : Fin d) ↦ 2 * a j - x j) :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.sub (measurable_pi_apply j)
  have hmeas_t : Measurable (fun t : ℝ ↦ 2 * a i - t) := measurable_const.sub measurable_id
  rw [Measure.map_map hmeas_t (measurable_pi_apply i)]
  have hcomp : ((fun t : ℝ ↦ 2 * a i - t) ∘ fun x : Fin d → ℝ ↦ x i) =
      (fun x : Fin d → ℝ ↦ x i) ∘ (fun x j ↦ 2 * a j - x j) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) hmeas_ref, href]

theorem cdf_two_mul_sub_of_map_reflect {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {c : ℝ} (hν : ν.map (fun t ↦ 2 * c - t) = ν) (t : ℝ) :
    cdf ν (2 * c - t) = survivalFun ν t := by
  have hmeas : Measurable (fun x : ℝ ↦ 2 * c - x) := measurable_const.sub measurable_id
  calc cdf ν (2 * c - t)
      = (ν.map (fun x : ℝ ↦ 2 * c - x)).real (Set.Iic (2 * c - t)) := by rw [hν, cdf_eq_real]
    _ = ν.real ((fun x : ℝ ↦ 2 * c - x) ⁻¹' Set.Iic (2 * c - t)) :=
          map_measureReal_apply hmeas measurableSet_Iic
    _ = ν.real (Set.Ici t) := by
          congr 1; ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    _ = ν.real (Set.Ioi t) :=
          (measureReal_eq_measureReal_of_null_sdiff Set.Ioi_subset_Ici_self (by
            have hd : Set.Ici t \ Set.Ioi t = {t} := by ext x; simp [le_antisymm_iff]
            rw [hd, measureReal_def, measure_singleton, ENNReal.toReal_zero])).symm
    _ = survivalFun ν t := (survivalFun_eq_measureReal_Ioi ν t).symm

theorem survivalFun_two_mul_sub_of_map_reflect {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {c : ℝ} (hν : ν.map (fun t ↦ 2 * c - t) = ν) (t : ℝ) :
    survivalFun ν (2 * c - t) = cdf ν t := by
  have h := cdf_two_mul_sub_of_map_reflect hν (2 * c - t)
  rw [show 2 * c - (2 * c - t) = t by ring] at h; exact h.symm

theorem IsRadiallySymmetricLaw.cdf_two_mul_sub {d : ℕ} {μ : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    {a : Fin d → ℝ} (h : IsRadiallySymmetricLaw μ a) (i : Fin d) (t : ℝ) :
    cdf (μ.map (fun x ↦ x i)) (2 * a i - t) = survivalFun (μ.map (fun x ↦ x i)) t := by
  have _ : IsProbabilityMeasure (μ.map (fun x : Fin d → ℝ ↦ x i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  exact cdf_two_mul_sub_of_map_reflect (h.map_eval i) t

theorem IsRadiallySymmetricLaw.survivalFun_two_mul_sub {d : ℕ} {μ : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    {a : Fin d → ℝ} (h : IsRadiallySymmetricLaw μ a) (i : Fin d) (t : ℝ) :
    survivalFun (μ.map (fun x ↦ x i)) (2 * a i - t) = cdf (μ.map (fun x ↦ x i)) t := by
  have _ : IsProbabilityMeasure (μ.map (fun x : Fin d → ℝ ↦ x i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  exact survivalFun_two_mul_sub_of_map_reflect (h.map_eval i) t

theorem isRadiallySymmetricLaw_iff_jointCdfPi_eq_jointSurvivalPi {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] (a : Fin d → ℝ) :
    IsRadiallySymmetricLaw μ a ↔
      ∀ x : Fin d → ℝ, jointCdfPi μ x = jointSurvivalPi μ (fun i ↦ 2 * a i - x i) := by
  let R : (Fin d → ℝ) → (Fin d → ℝ) := fun x i ↦ 2 * a i - x i
  have hR_meas : Measurable R :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
  have hR_prob : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR_meas.aemeasurable).mpr inferInstance
  have hnull_Iic (x : Fin d → ℝ) :
      μ.real {y : Fin d → ℝ | ∀ i, R x i ≤ y i} = μ.real {y : Fin d → ℝ | ∀ i, R x i < y i} := by
    refine (measureReal_eq_measureReal_of_null_sdiff
      (s := {y : Fin d → ℝ | ∀ i, R x i < y i})
      (t := {y : Fin d → ℝ | ∀ i, R x i ≤ y i}) (fun _ hy i ↦ (hy i).le) ?_).symm
    rw [measureReal_eq_zero_iff]
    have hsub : {y : Fin d → ℝ | ∀ i, R x i ≤ y i} \ {y : Fin d → ℝ | ∀ i, R x i < y i} ⊆
        ⋃ i : Fin d, (fun y : Fin d → ℝ ↦ y i) ⁻¹' {R x i} := by
      intro y ⟨hy1, hy2⟩
      obtain ⟨i, hi⟩ : ∃ i, ¬ R x i < y i := by
        by_contra h; exact hy2 fun i ↦ not_not.mp (not_exists.mp h i)
      exact Set.mem_iUnion.mpr ⟨i, le_antisymm (not_lt.mp hi) (hy1 i)⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _), measure_singleton]
  have hmap_Iic (x : Fin d → ℝ) : (μ.map R).real (Set.Iic x) = jointSurvivalPi μ (R x) := by
    rw [map_measureReal_apply hR_meas measurableSet_Iic]
    have hpre : R ⁻¹' Set.Iic x = {y : Fin d → ℝ | ∀ i, R x i ≤ y i} := by
      ext y; simp only [Set.mem_preimage, Set.mem_Iic, Pi.le_def, R]
      exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hpre, hnull_Iic x, jointSurvivalPi_def]
  rw [isRadiallySymmetricLaw_iff_map_reflect]
  constructor
  · intro h x; rw [jointCdfPi_def]; conv_lhs => rw [← h]; exact hmap_Iic x
  · intro h
    refine eq_of_forall_measureReal_Iic_eq fun x ↦ ?_
    rw [hmap_Iic x, ← h x, jointCdfPi_def]

theorem isRadiallySymmetricLaw_iff_jointCdfPi_add_eq_jointSurvivalPi_sub {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))] (a : Fin d → ℝ) :
    IsRadiallySymmetricLaw μ a ↔
      ∀ x : Fin d → ℝ, jointCdfPi μ (a + x) = jointSurvivalPi μ (a - x) := by
  rw [isRadiallySymmetricLaw_iff_jointCdfPi_eq_jointSurvivalPi]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hax := h (a + x)
    rwa [show (fun i ↦ 2 * a i - (a + x) i) = a - x by
      ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring] at hax
  · have hxa := h (x - a)
    rwa [show a + (x - a) = x by ext i; simp,
      show a - (x - a) = fun i ↦ 2 * a i - x i by
        ext i; simp only [Pi.sub_apply]; ring] at hxa

theorem IsRadiallySymmetricLaw.survivalSklarCopula_eq {d : ℕ} {μ : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    {a : Fin d → ℝ} (h : IsRadiallySymmetricLaw μ a) :
    survivalSklarCopula μ = multivariateSklarCopula μ := by
  refine (eq_survivalSklarCopula_of_jointSurvivalPi_eq μ fun x ↦ ?_).symm
  have hsym := (isRadiallySymmetricLaw_iff_jointCdfPi_eq_jointSurvivalPi μ a).mp h
    (fun i ↦ 2 * a i - x i)
  have href : (fun i : Fin d ↦ 2 * a i - (2 * a i - x i)) = x := funext fun i ↦ by ring
  rw [href] at hsym
  rw [← hsym, jointCdfPi_def, measureReal_Iic_eq_multivariateSklarCopula]
  congr 1; ext i
  have hprob : IsProbabilityMeasure (μ.map (fun y : Fin d → ℝ ↦ y i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  exact (coe_cdfUnit _ _).trans
    ((h.cdf_two_mul_sub i (x i)).trans (coe_survivalUnit _ _).symm)

theorem quantile_one_sub_eq_of_map_reflect {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {c u : ℝ} (hν : ν.map (fun t ↦ 2 * c - t) = ν)
    (hu0 : 0 < u) (hu1 : u < 1) :
    ν.quantile (1 - u) = 2 * c - ν.upperQuantile u := by
  have hcont : Continuous (cdf ν) := Measure.continuous_cdf_of_noAtoms ν
  have hcdf : IsCdf (cdf ν) := isCdf_cdf ν
  have hset : {t : ℝ | 1 - u ≤ cdf ν t} = Set.Ici (2 * c - ν.upperQuantile u) := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    have h1 : 1 - u ≤ cdf ν t ↔ cdf ν (2 * c - t) ≤ u := by
      rw [cdf_two_mul_sub_of_map_reflect hν t, survivalFun_def]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [h1, ← upperInvCdf_cdf_eq_upperQuantile ν hu0 hu1, ← hcdf.le_upperInvCdf_iff hcont hu0 hu1]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [Measure.quantile_def, hset, csInf_Ici]

theorem ae_quantile_eq_upperQuantile (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : ∀ᵐ u : unitInterval ∂volume, ν.quantile u = ν.upperQuantile u := by
  let S : Set unitInterval :=
    {u : unitInterval | (u : ℝ) ∈ Set.Ioo 0 1 ∧ ν.quantile u ≠ ν.upperQuantile u}
  have hsub : S ⊆ Subtype.val ⁻¹' (Set.range (fun q : ℚ ↦ cdf ν q)) := by
    rintro u ⟨⟨hu0, hu1⟩, hne⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (lt_of_le_of_ne (Measure.quantile_le_upperQuantile ν hu0 hu1) hne)
    have h1 : (u : ℝ) ≤ cdf ν q := (Measure.quantile_le_iff ν hu0 hu1).mp hq1.le
    have h2 : cdf ν q ≤ (u : ℝ) := by
      have hr : ν.real (Set.Iio q) ≤ u := (Measure.le_upperQuantile_iff ν hu0 hu1).mp hq2.le
      rwa [measureReal_congr (Iio_ae_eq_Iic (μ := ν)), ← cdf_eq_real] at hr
    exact ⟨q, le_antisymm h2 h1⟩
  have hcount : (Subtype.val ⁻¹' (Set.range (fun q : ℚ ↦ cdf ν q)) : Set unitInterval).Countable :=
    (Set.countable_range _).preimage Subtype.coe_injective
  have hnull : (volume : Measure unitInterval) S = 0 :=
    measure_mono_null hsub (hcount.measure_zero (volume : Measure unitInterval))
  have hae_ioo : ∀ᵐ u : unitInterval ∂volume, (u : ℝ) ∈ Set.Ioo 0 1 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : unitInterval)),
      compl_mem_ae_iff.mpr (measure_singleton (1 : unitInterval))] with u hu0 hu1
    exact ⟨lt_of_le_of_ne u.2.1 (fun h ↦ hu0 (Subtype.ext h.symm)),
      lt_of_le_of_ne u.2.2 (fun h ↦ hu1 (Subtype.ext h))⟩
  filter_upwards [hae_ioo, compl_mem_ae_iff.mpr hnull] with u hu hnotS
  by_contra hne; exact hnotS ⟨hu, hne⟩

theorem ae_quantile_one_sub_eq_of_map_reflect {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {c : ℝ} (hν : ν.map (fun t ↦ 2 * c - t) = ν) :
    ∀ᵐ u : unitInterval ∂volume,
      (u : ℝ) ∈ Set.Ioo 0 1 ∧ ν.quantile (1 - (u : ℝ)) = 2 * c - ν.quantile u := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : unitInterval)),
    compl_mem_ae_iff.mpr (measure_singleton (1 : unitInterval)),
    ae_quantile_eq_upperQuantile ν] with u hu0 hu1 hqu
  have hu0' : (0 : ℝ) < u := lt_of_le_of_ne u.2.1 (fun h ↦ hu0 (Subtype.ext h.symm))
  have hu1' : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun h ↦ hu1 (Subtype.ext h))
  exact ⟨⟨hu0', hu1'⟩, (quantile_one_sub_eq_of_map_reflect hν hu0' hu1').trans (by rw [hqu])⟩

theorem product_isRadiallySymmetricLaw_zero {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, (μ i).IsNegInvariant] :
    IsRadiallySymmetricLaw (Measure.pi μ) 0 := by
  rw [isRadiallySymmetricLaw_iff_map_reflect]
  have href_eq : (fun (x : Fin d → ℝ) (i : Fin d) ↦ 2 * (0 : Fin d → ℝ) i - x i) =
      fun x i ↦ -x i := by ext x i; simp
  rw [href_eq, Measure.pi_map_pi fun i ↦ measurable_neg.aemeasurable]
  exact congrArg Measure.pi (funext fun i ↦ (μ i).neg_eq_self)

/-- **Lower orthant order** `X ≤_{LO} Y`: `F_X(x) ≥ F_Y(x)` for all `x : Fin d → ℝ`. -/
@[nolint defsWithUnderscore] def LowerOrthantLe {d : ℕ} (μ ν : Measure (Fin d → ℝ)) : Prop :=
  ∀ x : Fin d → ℝ, jointCdfPi ν x ≤ jointCdfPi μ x

theorem lowerOrthantLe_def {d : ℕ} (μ ν : Measure (Fin d → ℝ)) :
    LowerOrthantLe μ ν ↔ ∀ x : Fin d → ℝ, jointCdfPi ν x ≤ jointCdfPi μ x := Iff.rfl

theorem lowerOrthantLe_refl {d : ℕ} (μ : Measure (Fin d → ℝ)) : LowerOrthantLe μ μ := fun _ ↦ le_rfl

theorem lowerOrthantLe_trans {d : ℕ} {μ ν ρ : Measure (Fin d → ℝ)} (h₁ : LowerOrthantLe μ ν)
    (h₂ : LowerOrthantLe ν ρ) : LowerOrthantLe μ ρ := fun x ↦ (h₂ x).trans (h₁ x)

/-- **Upper orthant order** `X ≤_{UO} Y`: `S_X(x) ≤ S_Y(x)` for all `x : Fin d → ℝ`. -/
@[nolint defsWithUnderscore] def UpperOrthantLe {d : ℕ} (μ ν : Measure (Fin d → ℝ)) : Prop :=
  ∀ x : Fin d → ℝ, jointSurvivalPi μ x ≤ jointSurvivalPi ν x

theorem upperOrthantLe_def {d : ℕ} (μ ν : Measure (Fin d → ℝ)) :
    UpperOrthantLe μ ν ↔ ∀ x : Fin d → ℝ, jointSurvivalPi μ x ≤ jointSurvivalPi ν x := Iff.rfl

theorem upperOrthantLe_refl {d : ℕ} (μ : Measure (Fin d → ℝ)) : UpperOrthantLe μ μ := fun _ ↦ le_rfl

theorem upperOrthantLe_trans {d : ℕ} {μ ν ρ : Measure (Fin d → ℝ)} (h₁ : UpperOrthantLe μ ν)
    (h₂ : UpperOrthantLe ν ρ) : UpperOrthantLe μ ρ := fun x ↦ (h₁ x).trans (h₂ x)

theorem LowerOrthantLe.sklarCopula_apply_le {d : ℕ} {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (h : LowerOrthantLe μ ν) (x : Fin d → ℝ) :
    multivariateSklarCopula ν (fun i ↦ cdfUnit (ν.map fun y ↦ y i) (x i)) ≤
      multivariateSklarCopula μ (fun i ↦ cdfUnit (μ.map fun y ↦ y i) (x i)) := by
  have hx := h x
  rwa [jointCdfPi_def, jointCdfPi_def, measureReal_Iic_eq_multivariateSklarCopula,
    measureReal_Iic_eq_multivariateSklarCopula] at hx

theorem LowerOrthantLe.sklarCopula_quantile_le {d : ℕ} {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (h : LowerOrthantLe μ ν) {u : Fin d → unitInterval}
    (hu : ∀ i, (u i : ℝ) ∈ Set.Ioo 0 1) :
    multivariateSklarCopula ν
        (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i))) ≤
      multivariateSklarCopula μ u := by
  have hx := h.sklarCopula_apply_le (fun i ↦ (μ.map fun y ↦ y i).quantile (u i))
  have hcdf : (fun i : Fin d ↦
      cdfUnit (μ.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i))) = u := by
    ext i
    have _ : IsProbabilityMeasure (μ.map (fun y : Fin d → ℝ ↦ y i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    rw [coe_cdfUnit, Measure.cdf_quantile_of_noAtoms _ (hu i).1 (hu i).2]
  rwa [hcdf] at hx

theorem LowerOrthantLe.sklarCopula_le_of_map_eval_eq {d : ℕ} {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (h : LowerOrthantLe μ ν) (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i)) :
    multivariateSklarCopula ν ≤ multivariateSklarCopula μ := by
  intro u
  let Φ : (Fin d → ℝ) → (Fin d → unitInterval) := fun x i ↦ cdfUnit (μ.map fun y ↦ y i) (x i)
  have hd_range := dense_range_pi_fun (d := d)
    (f := fun i x ↦ cdfUnit (μ.map fun y ↦ y i) x) fun i ↦ by
      have _ : IsProbabilityMeasure (μ.map (fun y : Fin d → ℝ ↦ y i)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr
          inferInstance
      exact dense_range_cdfUnit _
  have hle_on : Set.range Φ ⊆
      {v : Fin d → unitInterval | multivariateSklarCopula ν v ≤ multivariateSklarCopula μ v} := by
    rintro _ ⟨x, rfl⟩; simpa [Φ, hmarg] using h.sklarCopula_apply_le x
  exact (hd_range.closure_eq ▸ closure_minimal hle_on
    (isClosed_le (multivariateSklarCopula ν).continuous (multivariateSklarCopula μ).continuous))
    (Set.mem_univ u)

theorem LowerOrthantLe.coCopula_le_of_map_eval_eq {d : ℕ} {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (h : LowerOrthantLe μ ν) (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i))
    (u : Fin d → unitInterval) :
    coCopula (multivariateSklarCopula μ) u ≤ coCopula (multivariateSklarCopula ν) u :=
  coCopula_anti_copula (h.sklarCopula_le_of_map_eval_eq hmarg) u

theorem UpperOrthantLe.survivalSklarCopula_apply_le {d : ℕ} {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (h : UpperOrthantLe μ ν) (x : Fin d → ℝ) :
    survivalSklarCopula μ (fun i ↦ survivalUnit (μ.map fun y ↦ y i) (x i)) ≤
      survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i) (x i)) := by
  have hx := h x
  rwa [jointSurvivalPi_eq_survivalSklarCopula, jointSurvivalPi_eq_survivalSklarCopula] at hx

theorem UpperOrthantLe.survivalSklarCopula_quantile_le {d : ℕ} {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (h : UpperOrthantLe μ ν) {u : Fin d → unitInterval}
    (hu : ∀ i, (u i : ℝ) ∈ Set.Ioo 0 1) :
    survivalSklarCopula μ u ≤
      survivalSklarCopula ν (fun i ↦ survivalUnit (ν.map fun y ↦ y i)
        (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) := by
  have hx := h.survivalSklarCopula_apply_le
    (fun i ↦ genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))
  have hsurv : (fun i : Fin d ↦ survivalUnit (μ.map fun y ↦ y i)
      (genInvSurvival (survivalFun (μ.map fun y ↦ y i)) (u i))) = u := by
    ext i
    have _ : IsProbabilityMeasure (μ.map (fun y : Fin d → ℝ ↦ y i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    rw [coe_survivalUnit, survivalFun_def,
      show survivalFun (μ.map fun y ↦ y i) = fun s ↦ 1 - cdf (μ.map fun y ↦ y i) s from
        funext (survivalFun_def _), genInvSurvival_one_sub_cdf,
      Measure.cdf_quantile_of_noAtoms _ (sub_pos.mpr (hu i).2) (sub_lt_self 1 (hu i).1)]
    ring
  rwa [hsurv] at hx

theorem UpperOrthantLe.survivalSklarCopula_le_of_map_eval_eq {d : ℕ} {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (h : UpperOrthantLe μ ν) (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i)) :
    survivalSklarCopula μ ≤ survivalSklarCopula ν := by
  intro u
  let Ψ : (Fin d → ℝ) → (Fin d → unitInterval) :=
    fun x i ↦ survivalUnit (μ.map fun y ↦ y i) (x i)
  have hd_range := dense_range_pi_fun (d := d)
    (f := fun i x ↦ survivalUnit (μ.map fun y ↦ y i) x) fun i ↦ by
      have _ : IsProbabilityMeasure (μ.map (fun y : Fin d → ℝ ↦ y i)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr
          inferInstance
      exact dense_range_survivalUnit _
  have hle_on : Set.range Ψ ⊆
      {v : Fin d → unitInterval | survivalSklarCopula μ v ≤ survivalSklarCopula ν v} := by
    rintro _ ⟨x, rfl⟩; simpa [Ψ, hmarg] using h.survivalSklarCopula_apply_le x
  exact (hd_range.closure_eq ▸ closure_minimal hle_on
    (isClosed_le (survivalSklarCopula μ).continuous (survivalSklarCopula ν).continuous))
    (Set.mem_univ u)

theorem UpperOrthantLe.dualCopula_quantile_le {d : ℕ} {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (h : UpperOrthantLe μ ν) {u : Fin d → unitInterval}
    (hu : ∀ i, (u i : ℝ) ∈ Set.Ioo 0 1) :
    dualCopula (multivariateSklarCopula ν)
        (fun i ↦ cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i))) ≤
      dualCopula (multivariateSklarCopula μ) u := by
  have hx := h.survivalSklarCopula_apply_le (fun i ↦ (μ.map fun y ↦ y i).quantile (u i))
  have hsym1 : (fun i : Fin d ↦
      unitInterval.symm (cdfUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)))) =
      fun i ↦ survivalUnit (ν.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)) :=
    funext fun i ↦ (survivalUnit_eq_symm_cdfUnit _ _).symm
  have hsym2 : (fun i : Fin d ↦ unitInterval.symm (u i)) =
      fun i ↦ survivalUnit (μ.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)) := by
    ext i
    have _ : IsProbabilityMeasure (μ.map (fun y : Fin d → ℝ ↦ y i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    have hcdf : cdfUnit (μ.map fun y ↦ y i) ((μ.map fun y ↦ y i).quantile (u i)) = u i :=
      Subtype.ext (by rw [coe_cdfUnit, Measure.cdf_quantile_of_noAtoms _ (hu i).1 (hu i).2])
    rw [survivalUnit_eq_symm_cdfUnit, hcdf]
  rw [dualCopula_def, dualCopula_def, hsym1, hsym2]; exact sub_le_sub_left hx 1

theorem UpperOrthantLe.dualCopula_le_of_map_eval_eq {d : ℕ} {μ ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i : Fin d, NullSingletonClass (μ.map (fun x ↦ x i))]
    [∀ i : Fin d, NullSingletonClass (ν.map (fun x ↦ x i))]
    (h : UpperOrthantLe μ ν) (hmarg : ∀ i : Fin d, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i))
    (u : Fin d → unitInterval) :
    dualCopula (multivariateSklarCopula ν) u ≤ dualCopula (multivariateSklarCopula μ) u :=
  dualCopula_anti_survival (h.survivalSklarCopula_le_of_map_eval_eq hmarg) u

end RadialSymmetryAndOrders

/-! ### 4. Copula Rényi Inaccuracy Kernel, Comparison Engine, and Calculus Helpers -/

section CoreKernelAndCalculus

/-- Unnormalized Rényi inaccuracy integral `∫ K₁(u) K₂(u)^{γ - 1} du` over `[0, 1]^d`. -/
@[nolint defsWithUnderscore]
def cubeRenyiIntegral {d : ℕ} (γ : ℝ) (K₁ K₂ : (Fin d → unitInterval) → ℝ) : ℝ :=
  ∫ u : Fin d → unitInterval, K₁ u * K₂ u ^ (γ - 1)

theorem cubeRenyiIntegral_def {d : ℕ} (γ : ℝ) (K₁ K₂ : (Fin d → unitInterval) → ℝ) :
    cubeRenyiIntegral γ K₁ K₂ = ∫ u : Fin d → unitInterval, K₁ u * K₂ u ^ (γ - 1) := (rfl)

/-- Rényi inaccuracy `ψ(γ) log ∫ K₁(u) K₂(u)^{γ - 1} du` on `[0, 1]^d`. -/
@[nolint defsWithUnderscore]
def cubeRenyiInaccuracy {d : ℕ} (γ : ℝ) (K₁ K₂ : (Fin d → unitInterval) → ℝ) : ℝ :=
  renyiFactor γ * Real.log (cubeRenyiIntegral γ K₁ K₂)

theorem cubeRenyiInaccuracy_def {d : ℕ} (γ : ℝ) (K₁ K₂ : (Fin d → unitInterval) → ℝ) :
    cubeRenyiInaccuracy γ K₁ K₂ = renyiFactor γ * Real.log (cubeRenyiIntegral γ K₁ K₂) := (rfl)

/-- Kerridge inaccuracy `-∫ K₁(u) log K₂(u) du` on `[0, 1]^d`. -/
@[nolint defsWithUnderscore]
def cubeKerridgeInaccuracy {d : ℕ} (K₁ K₂ : (Fin d → unitInterval) → ℝ) : ℝ :=
  -∫ u : Fin d → unitInterval, K₁ u * Real.log (K₂ u)

theorem cubeKerridgeInaccuracy_def {d : ℕ} (K₁ K₂ : (Fin d → unitInterval) → ℝ) :
    cubeKerridgeInaccuracy K₁ K₂ = -∫ u : Fin d → unitInterval, K₁ u * Real.log (K₂ u) := (rfl)

theorem ae_mem_Ioo_unitInterval : ∀ᵐ u : unitInterval ∂volume, (u : ℝ) ∈ Set.Ioo 0 1 := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : unitInterval)),
    compl_mem_ae_iff.mpr (measure_singleton (1 : unitInterval))] with u hu0 hu1
  exact ⟨lt_of_le_of_ne u.2.1 (fun h ↦ hu0 (Subtype.ext h.symm)),
    lt_of_le_of_ne u.2.2 (fun h ↦ hu1 (Subtype.ext h))⟩

theorem ae_mem_Ioo_pi_unitInterval {d : ℕ} :
    ∀ᵐ u : Fin d → unitInterval ∂volume, ∀ i : Fin d, (u i : ℝ) ∈ Set.Ioo 0 1 :=
  ae_all_iff.mpr fun i ↦ (MeasureTheory.measurePreserving_eval
    (fun _ : Fin d ↦ (volume : Measure unitInterval)) i).quasiMeasurePreserving.ae
    ae_mem_Ioo_unitInterval

theorem integrable_mul_rpow_of_one_lt {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {K₁ K₂ : (Fin d → unitInterval) → ℝ} (hK₁ : AEMeasurable K₁ volume)
    (hK₂ : AEMeasurable K₂ volume)
    (hb₁ : ∀ᵐ u ∂volume, K₁ u ∈ Set.Icc 0 1) (hb₂ : ∀ᵐ u ∂volume, K₂ u ∈ Set.Icc 0 1) :
    Integrable (fun u : Fin d → unitInterval ↦ K₁ u * K₂ u ^ (γ - 1)) volume := by
  refine Integrable.of_bound (hK₁.mul (hK₂.pow_const _)).aestronglyMeasurable 1 ?_
  filter_upwards [hb₁, hb₂] with u hu₁ hu₂
  have hp : 0 ≤ K₂ u ^ (γ - 1) := Real.rpow_nonneg hu₂.1 _
  rw [Real.norm_of_nonneg (mul_nonneg hu₁.1 hp)]
  exact (mul_le_of_le_one_left hp hu₁.2).trans (Real.rpow_le_one hu₂.1 hu₂.2 (sub_nonneg.mpr hγ.le))

theorem cubeRenyiIntegral_nonneg {d : ℕ} {γ : ℝ} {K₁ K₂ : (Fin d → unitInterval) → ℝ}
    (hK₁ : ∀ᵐ u ∂volume, 0 ≤ K₁ u) (hK₂ : ∀ᵐ u ∂volume, 0 ≤ K₂ u) :
    0 ≤ cubeRenyiIntegral γ K₁ K₂ := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hK₁, hK₂] with u hu₁ hu₂; exact mul_nonneg hu₁ (Real.rpow_nonneg hu₂ _)

theorem cubeRenyiIntegral_pos_of_ae_pos {d : ℕ} (γ : ℝ) {K₁ K₂ : (Fin d → unitInterval) → ℝ}
    (hint : Integrable (fun u : Fin d → unitInterval ↦ K₁ u * K₂ u ^ (γ - 1)) volume)
    (hK₁ : ∀ᵐ u ∂volume, 0 < K₁ u) (hK₂ : ∀ᵐ u ∂volume, 0 < K₂ u) :
    0 < cubeRenyiIntegral γ K₁ K₂ := by
  rw [cubeRenyiIntegral_def, integral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsupp : ∀ᵐ u : Fin d → unitInterval ∂volume,
        u ∈ Function.support fun u ↦ K₁ u * K₂ u ^ (γ - 1) := by
      filter_upwards [hK₁, hK₂] with u hu₁ hu₂; exact (mul_pos hu₁ (Real.rpow_pos_of_pos hu₂ _)).ne'
    have hfull : (volume : Measure (Fin d → unitInterval))
        (Function.support fun u ↦ K₁ u * K₂ u ^ (γ - 1)) = 1 :=
      (measure_univ (μ := (volume : Measure (Fin d → unitInterval)))) ▸
        measure_congr (ae_eq_univ.mpr hsupp)
    rw [hfull]; exact zero_lt_one
  · filter_upwards [hK₁, hK₂] with u hu₁ hu₂; exact mul_nonneg hu₁.le (Real.rpow_nonneg hu₂.le _)

theorem cubeRenyiIntegral_pos_of_mem_set {d : ℕ} (γ : ℝ) {K₁ K₂ : (Fin d → unitInterval) → ℝ}
    (hint : Integrable (fun u : Fin d → unitInterval ↦ K₁ u * K₂ u ^ (γ - 1)) volume)
    (hK₁ : ∀ᵐ u ∂volume, 0 ≤ K₁ u) (hK₂ : ∀ᵐ u ∂volume, 0 ≤ K₂ u)
    {s : Set (Fin d → unitInterval)} (hs : 0 < volume s) (hpos : ∀ u ∈ s, 0 < K₁ u ∧ 0 < K₂ u) :
    0 < cubeRenyiIntegral γ K₁ K₂ := by
  rw [cubeRenyiIntegral_def, integral_pos_iff_support_of_nonneg_ae _ hint]
  · exact hs.trans_le (measure_mono fun u hu ↦
      (mul_pos (hpos u hu).1 (Real.rpow_pos_of_pos (hpos u hu).2 _)).ne')
  · filter_upwards [hK₁, hK₂] with u hu₁ hu₂; exact mul_nonneg hu₁ (Real.rpow_nonneg hu₂ _)

private lemma cubeRenyiIntegral_mono_left {d : ℕ} {γ : ℝ} {K₁ K₁' K₂ : (Fin d → unitInterval) → ℝ}
    (hint₁ : Integrable (fun u ↦ K₁ u * K₂ u ^ (γ - 1)) volume)
    (hint₁' : Integrable (fun u ↦ K₁' u * K₂ u ^ (γ - 1)) volume)
    (hK₂ : ∀ᵐ u ∂volume, 0 ≤ K₂ u) (hle : ∀ᵐ u ∂volume, K₁ u ≤ K₁' u) :
    cubeRenyiIntegral γ K₁ K₂ ≤ cubeRenyiIntegral γ K₁' K₂ := by
  refine integral_mono_ae hint₁ hint₁' ?_
  filter_upwards [hK₂, hle] with u hu₂ hu_le
  exact mul_le_mul_of_nonneg_right hu_le (Real.rpow_nonneg hu₂ _)

theorem cubeRenyiInaccuracy_le_of_left_le_of_one_lt {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {K₁ K₁' K₂ : (Fin d → unitInterval) → ℝ}
    (hint₁ : Integrable (fun u ↦ K₁ u * K₂ u ^ (γ - 1)) volume)
    (hint₁' : Integrable (fun u ↦ K₁' u * K₂ u ^ (γ - 1)) volume)
    (hpos : 0 < cubeRenyiIntegral γ K₁ K₂)
    (hK₂ : ∀ᵐ u ∂volume, 0 ≤ K₂ u) (hle : ∀ᵐ u ∂volume, K₁ u ≤ K₁' u) :
    cubeRenyiInaccuracy γ K₁' K₂ ≤ cubeRenyiInaccuracy γ K₁ K₂ :=
  renyiFactor_mul_log_le_of_one_lt hγ hpos (cubeRenyiIntegral_mono_left hint₁ hint₁' hK₂ hle)

theorem cubeRenyiInaccuracy_le_of_left_le_of_lt_one {d : ℕ} {γ : ℝ} (hγ : γ < 1)
    {K₁ K₁' K₂ : (Fin d → unitInterval) → ℝ}
    (hint₁ : Integrable (fun u ↦ K₁ u * K₂ u ^ (γ - 1)) volume)
    (hint₁' : Integrable (fun u ↦ K₁' u * K₂ u ^ (γ - 1)) volume)
    (hpos : 0 < cubeRenyiIntegral γ K₁ K₂)
    (hK₂ : ∀ᵐ u ∂volume, 0 ≤ K₂ u) (hle : ∀ᵐ u ∂volume, K₁ u ≤ K₁' u) :
    cubeRenyiInaccuracy γ K₁ K₂ ≤ cubeRenyiInaccuracy γ K₁' K₂ :=
  renyiFactor_mul_log_le_of_lt_one hγ hpos (cubeRenyiIntegral_mono_left hint₁ hint₁' hK₂ hle)

theorem cubeRenyiInaccuracy_le_of_right_le_of_one_lt {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {K₁ K₂ K₂' : (Fin d → unitInterval) → ℝ}
    (hint₂ : Integrable (fun u ↦ K₁ u * K₂ u ^ (γ - 1)) volume)
    (hint₂' : Integrable (fun u ↦ K₁ u * K₂' u ^ (γ - 1)) volume)
    (hpos : 0 < cubeRenyiIntegral γ K₁ K₂)
    (hK₁ : ∀ᵐ u ∂volume, 0 ≤ K₁ u) (hK₂ : ∀ᵐ u ∂volume, 0 ≤ K₂ u)
    (hle : ∀ᵐ u ∂volume, K₂ u ≤ K₂' u) :
    cubeRenyiInaccuracy γ K₁ K₂' ≤ cubeRenyiInaccuracy γ K₁ K₂ := by
  refine renyiFactor_mul_log_le_of_one_lt hγ hpos (integral_mono_ae hint₂ hint₂' ?_)
  filter_upwards [hK₁, hK₂, hle] with u hu₁ hu₂ hu_le
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu₂ hu_le (sub_nonneg.mpr hγ.le)) hu₁

theorem cubeRenyiInaccuracy_le_of_right_le_of_lt_one {d : ℕ} {γ : ℝ} (hγ : γ < 1)
    {K₁ K₂ K₂' : (Fin d → unitInterval) → ℝ}
    (hint₂ : Integrable (fun u ↦ K₁ u * K₂ u ^ (γ - 1)) volume)
    (hint₂' : Integrable (fun u ↦ K₁ u * K₂' u ^ (γ - 1)) volume)
    (hpos : 0 < cubeRenyiIntegral γ K₁ K₂')
    (hK₁ : ∀ᵐ u ∂volume, 0 ≤ K₁ u) (hK₂ : ∀ᵐ u ∂volume, 0 < K₂ u)
    (hle : ∀ᵐ u ∂volume, K₂ u ≤ K₂' u) :
    cubeRenyiInaccuracy γ K₁ K₂' ≤ cubeRenyiInaccuracy γ K₁ K₂ := by
  refine renyiFactor_mul_log_le_of_lt_one hγ hpos (integral_mono_ae hint₂' hint₂ ?_)
  filter_upwards [hK₁, hK₂, hle] with u hu₁ hu₂ hu_le
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu₂ hu_le (sub_nonpos.mpr hγ.le)) hu₁

theorem cubeRenyiInaccuracy_const_mul {d : ℕ} (γ : ℝ) {c : ℝ} (hc : 0 < c)
    {L₁ K₂ : (Fin d → unitInterval) → ℝ} (hpos : 0 < cubeRenyiIntegral γ L₁ K₂) :
    cubeRenyiInaccuracy γ (fun u ↦ c * L₁ u) K₂ =
      cubeRenyiInaccuracy γ L₁ K₂ + renyiFactor γ * Real.log c := by
  have hint_eq : cubeRenyiIntegral γ (fun u ↦ c * L₁ u) K₂ = c * cubeRenyiIntegral γ L₁ K₂ := by
    rw [cubeRenyiIntegral_def, cubeRenyiIntegral_def, ← integral_const_mul]; congr 1; ext u; ring
  rw [cubeRenyiInaccuracy_def, cubeRenyiInaccuracy_def, hint_eq, Real.log_mul hc.ne' hpos.ne']; ring

theorem cubeRenyiInaccuracy_add_log_le_of_one_lt {d : ℕ} {γ c : ℝ} (hγ : 1 < γ) (hc : 0 < c)
    {L₁ K₁ K₂ : (Fin d → unitInterval) → ℝ}
    (hintL : Integrable (fun u ↦ L₁ u * K₂ u ^ (γ - 1)) volume)
    (hintK : Integrable (fun u ↦ K₁ u * K₂ u ^ (γ - 1)) volume)
    (hposL : 0 < cubeRenyiIntegral γ L₁ K₂)
    (hK₂ : ∀ᵐ u ∂volume, 0 ≤ K₂ u) (hle : ∀ᵐ u ∂volume, L₁ u ≤ K₁ u) :
    cubeRenyiInaccuracy γ K₁ K₂ + renyiFactor γ * Real.log c ≤
      cubeRenyiInaccuracy γ (fun u ↦ c * L₁ u) K₂ := by
  rw [cubeRenyiInaccuracy_const_mul γ hc hposL]
  linarith [cubeRenyiInaccuracy_le_of_left_le_of_one_lt hγ hintL hintK hposL hK₂ hle]

theorem cubeRenyiInaccuracy_le_add_log_of_lt_one {d : ℕ} {γ c : ℝ} (hγ : γ < 1) (hc : 0 < c)
    {L₁ K₁ K₂ : (Fin d → unitInterval) → ℝ}
    (hintL : Integrable (fun u ↦ L₁ u * K₂ u ^ (γ - 1)) volume)
    (hintK : Integrable (fun u ↦ K₁ u * K₂ u ^ (γ - 1)) volume)
    (hposL : 0 < cubeRenyiIntegral γ L₁ K₂)
    (hK₂ : ∀ᵐ u ∂volume, 0 ≤ K₂ u) (hle : ∀ᵐ u ∂volume, L₁ u ≤ K₁ u) :
    cubeRenyiInaccuracy γ (fun u ↦ c * L₁ u) K₂ ≤
      cubeRenyiInaccuracy γ K₁ K₂ + renyiFactor γ * Real.log c := by
  rw [cubeRenyiInaccuracy_const_mul γ hc hposL]
  linarith [cubeRenyiInaccuracy_le_of_left_le_of_lt_one hγ hintL hintK hposL hK₂ hle]

theorem cubeRenyiInaccuracy_le_add_log_of_one_lt {d : ℕ} {γ c : ℝ} (hγ : 1 < γ) (hc : 0 < c)
    {L₁ K₁ K₂ : (Fin d → unitInterval) → ℝ}
    (hintK : Integrable (fun u ↦ K₁ u * K₂ u ^ (γ - 1)) volume)
    (hintL : Integrable (fun u ↦ L₁ u * K₂ u ^ (γ - 1)) volume)
    (hposK : 0 < cubeRenyiIntegral γ K₁ K₂)
    (hK₂ : ∀ᵐ u ∂volume, 0 ≤ K₂ u) (hle : ∀ᵐ u ∂volume, K₁ u ≤ L₁ u) :
    cubeRenyiInaccuracy γ (fun u ↦ c * L₁ u) K₂ ≤
      cubeRenyiInaccuracy γ K₁ K₂ + renyiFactor γ * Real.log c := by
  rw [cubeRenyiInaccuracy_const_mul γ hc
    (hposK.trans_le (cubeRenyiIntegral_mono_left hintK hintL hK₂ hle))]
  linarith [cubeRenyiInaccuracy_le_of_left_le_of_one_lt hγ hintK hintL hposK hK₂ hle]

theorem cubeRenyiInaccuracy_add_log_le_of_lt_one {d : ℕ} {γ c : ℝ} (hγ : γ < 1) (hc : 0 < c)
    {L₁ K₁ K₂ : (Fin d → unitInterval) → ℝ}
    (hintK : Integrable (fun u ↦ K₁ u * K₂ u ^ (γ - 1)) volume)
    (hintL : Integrable (fun u ↦ L₁ u * K₂ u ^ (γ - 1)) volume)
    (hposK : 0 < cubeRenyiIntegral γ K₁ K₂)
    (hK₂ : ∀ᵐ u ∂volume, 0 ≤ K₂ u) (hle : ∀ᵐ u ∂volume, K₁ u ≤ L₁ u) :
    cubeRenyiInaccuracy γ K₁ K₂ + renyiFactor γ * Real.log c ≤
      cubeRenyiInaccuracy γ (fun u ↦ c * L₁ u) K₂ := by
  rw [cubeRenyiInaccuracy_const_mul γ hc
    (hposK.trans_le (cubeRenyiIntegral_mono_left hintK hintL hK₂ hle))]
  linarith [cubeRenyiInaccuracy_le_of_left_le_of_lt_one hγ hintK hintL hposK hK₂ hle]

/-- Power map `p ↦ clamp_{[0,1]}(p^a)` on `unitInterval`. -/
@[nolint defsWithUnderscore]
def rpowUnit (a : ℝ) (p : unitInterval) : unitInterval := Set.projIcc 0 1 zero_le_one ((p : ℝ) ^ a)

@[simp]
theorem coe_rpowUnit_of_nonneg {a : ℝ} (ha : 0 ≤ a) (p : unitInterval) :
    (rpowUnit a p : ℝ) = (p : ℝ) ^ a := by
  rw [rpowUnit, Set.coe_projIcc, min_eq_right (Real.rpow_le_one p.2.1 p.2.2 ha),
    max_eq_right (Real.rpow_nonneg p.2.1 a)]

@[fun_prop]
theorem measurable_rpowUnit (a : ℝ) : Measurable (rpowUnit a) :=
  (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
    (measurable_subtype_coe.pow_const a)

theorem rpowUnit_mono {a : ℝ} (ha : 0 ≤ a) {p q : unitInterval} (hpq : p ≤ q) :
    rpowUnit a p ≤ rpowUnit a q := by
  rw [← Subtype.coe_le_coe, coe_rpowUnit_of_nonneg ha, coe_rpowUnit_of_nonneg ha]
  exact Real.rpow_le_rpow p.2.1 hpq ha

theorem rpowUnit_le_self {a : ℝ} (ha : 1 ≤ a) (p : unitInterval) : rpowUnit a p ≤ p := by
  rw [← Subtype.coe_le_coe, coe_rpowUnit_of_nonneg (zero_le_one.trans ha)]
  exact Real.rpow_le_self_of_le_one p.2.1 p.2.2 ha

theorem self_le_rpowUnit {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (p : unitInterval) :
    p ≤ rpowUnit a p := by
  rw [← Subtype.coe_le_coe, coe_rpowUnit_of_nonneg ha0]
  exact Real.self_le_rpow_of_le_one p.2.1 p.2.2 ha1

private lemma setLIntegral_rpow_unitInterval {a : ℝ} (ha : 0 < a) (x : unitInterval) :
    ∫⁻ p : unitInterval in Set.Iic x, ENNReal.ofReal (a * (p : ℝ) ^ (a - 1)) =
      ENNReal.ofReal ((x : ℝ) ^ a) := by
  let g : ℝ → ℝ := fun t ↦ a * t ^ (a - 1)
  have hint : IntegrableOn g (Set.Ioc 0 (x : ℝ)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le x.2.1]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul a
  have hval : ∫ t in Set.Ioc 0 (x : ℝ), g t = (x : ℝ) ^ a := by
    rw [← intervalIntegral.integral_of_le x.2.1, intervalIntegral.integral_const_mul,
      _root_.integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero,
      div_eq_mul_inv, mul_comm ((x : ℝ) ^ a), ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (x : ℝ))] g :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      mul_nonneg ha.le (Real.rpow_nonneg ht.1.le _)
  have himg : Subtype.val '' Set.Iic x = Set.Icc (0 : ℝ) (x : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_Iic, Set.mem_Icc, Subtype.exists]
    exact ⟨fun ⟨b, hb, hbt, hEq⟩ ↦ ⟨hEq ▸ hb.1, hEq ▸ hbt⟩,
      fun ⟨h0, hx⟩ ↦ ⟨t, ⟨h0, hx.trans x.2.2⟩, hx, rfl⟩⟩
  rw [unitInterval.volume_def]
  have hsub := setLIntegral_subtype (μ := (volume : Measure ℝ)) (s := (I : Set ℝ))
    measurableSet_Icc (Set.Iic x) (fun t : ℝ ↦ ENNReal.ofReal (a * t ^ (a - 1)))
  rw [himg] at hsub
  rw [hsub, setLIntegral_congr Ioc_ae_eq_Icc.symm,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, hval]

private noncomputable def rpowMeasure (a : ℝ) : Measure unitInterval :=
  (volume : Measure unitInterval).withDensity fun p ↦ ENNReal.ofReal (a * (p : ℝ) ^ (a - 1))

private lemma isProbabilityMeasure_rpowMeasure {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (rpowMeasure a) := by
  refine ⟨?_⟩
  rw [rpowMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← setLIntegral_univ,
    show (Set.univ : Set unitInterval) = Set.Iic 1 from Set.ext fun p ↦ ⟨fun _ ↦ p.2.2,
      fun _ ↦ Set.mem_univ _⟩, setLIntegral_rpow_unitInterval ha 1]
  simp

private lemma map_rpowUnit_rpowMeasure {a : ℝ} (ha : 0 < a) :
    (rpowMeasure a).map (rpowUnit a) = volume := by
  let _ : IsProbabilityMeasure (rpowMeasure a) := isProbabilityMeasure_rpowMeasure ha
  refine unitInterval.measurableEmbedding_coe.map_injective ?_
  rw [Measure.map_map unitInterval.measurableEmbedding_coe.measurable (measurable_rpowUnit a)]
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rcases lt_or_ge t 0 with ht0 | ht0
  · have hpre1 : ((Subtype.val ∘ rpowUnit a) ⁻¹' Set.Iic t : Set unitInterval) = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp ↦ ht0.not_ge ((rpowUnit a p).2.1.trans hp)
    have hpre2 : (Subtype.val ⁻¹' Set.Iic t : Set unitInterval) = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp ↦ ht0.not_ge (p.2.1.trans hp)
    rw [Measure.map_apply (unitInterval.measurableEmbedding_coe.measurable.comp
        (measurable_rpowUnit a)) measurableSet_Iic,
      Measure.map_apply unitInterval.measurableEmbedding_coe.measurable measurableSet_Iic,
      hpre1, hpre2, measure_empty, measure_empty]
  · rcases le_or_gt 1 t with ht1 | ht1
    · have hpre1 : ((Subtype.val ∘ rpowUnit a) ⁻¹' Set.Iic t : Set unitInterval) = Set.univ :=
        Set.eq_univ_of_forall fun p ↦ (rpowUnit a p).2.2.trans ht1
      have hpre2 : (Subtype.val ⁻¹' Set.Iic t : Set unitInterval) = Set.univ :=
        Set.eq_univ_of_forall fun p ↦ p.2.2.trans ht1
      rw [Measure.map_apply (unitInterval.measurableEmbedding_coe.measurable.comp
          (measurable_rpowUnit a)) measurableSet_Iic,
        Measure.map_apply unitInterval.measurableEmbedding_coe.measurable measurableSet_Iic,
        hpre1, hpre2, measure_univ, measure_univ]
    · let y : unitInterval :=
        ⟨t ^ a⁻¹, Real.rpow_nonneg ht0 _, Real.rpow_le_one ht0 ht1.le (inv_nonneg.mpr ha.le)⟩
      have hpre1 : ((Subtype.val ∘ rpowUnit a) ⁻¹' Set.Iic t : Set unitInterval) = Set.Iic y := by
        ext p; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Iic,
          coe_rpowUnit_of_nonneg ha.le, ← Subtype.coe_le_coe]
        calc (p : ℝ) ^ a ≤ t ↔ (p : ℝ) ^ a ≤ (t ^ a⁻¹) ^ a := by rw [Real.rpow_inv_rpow ht0 ha.ne']
          _ ↔ (p : ℝ) ≤ t ^ a⁻¹ := Real.rpow_le_rpow_iff p.2.1 (Real.rpow_nonneg ht0 _) ha
      have hpre2 : (Subtype.val ⁻¹' Set.Iic t : Set unitInterval) = Set.Iic ⟨t, ht0, ht1.le⟩ := rfl
      rw [Measure.map_apply (unitInterval.measurableEmbedding_coe.measurable.comp
          (measurable_rpowUnit a)) measurableSet_Iic,
        Measure.map_apply unitInterval.measurableEmbedding_coe.measurable measurableSet_Iic,
        hpre1, hpre2, rpowMeasure, withDensity_apply _ measurableSet_Iic,
        setLIntegral_rpow_unitInterval ha y, unitInterval.volume_Iic]
      simp [y, Real.rpow_inv_rpow ht0 ha.ne']

private lemma rpowMeasure_pi_eq {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) :
    Measure.pi (fun i : Fin d ↦ rpowMeasure (α i)) =
      (volume : Measure (Fin d → unitInterval)).withDensity
        (fun p ↦ ENNReal.ofReal (∏ i : Fin d, α i * (p i : ℝ) ^ (α i - 1))) := by
  have hmeas_f : ∀ i : Fin d, Measurable fun p : unitInterval ↦
      ENNReal.ofReal (α i * (p : ℝ) ^ (α i - 1)) := fun i ↦
    (measurable_const.mul (measurable_subtype_coe.pow_const _)).ennreal_ofReal
  have _ (i : Fin d) : IsProbabilityMeasure (rpowMeasure (α i)) :=
    isProbabilityMeasure_rpowMeasure (hα i)
  refine (TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure unitInterval))
    hmeas_f).trans ?_
  congr 1; ext p
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦
    mul_nonneg (hα i).le (Real.rpow_nonneg (p i).2.1 _)).symm

private lemma map_rpow_pi {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) :
    (Measure.pi fun i : Fin d ↦ rpowMeasure (α i)).map
      (fun (p : Fin d → unitInterval) (i : Fin d) ↦ rpowUnit (α i) (p i)) = volume := by
  have _ (i : Fin d) : IsProbabilityMeasure (rpowMeasure (α i)) :=
    isProbabilityMeasure_rpowMeasure (hα i)
  rw [Measure.pi_map_pi fun i ↦ (measurable_rpowUnit (α i)).aemeasurable]
  exact congrArg Measure.pi (funext fun i ↦ map_rpowUnit_rpowMeasure (hα i))

private lemma aemeasurable_prod_rpow {d : ℕ} (α : Fin d → ℝ) :
    AEMeasurable (fun p : Fin d → unitInterval ↦ ∏ i : Fin d, α i * (p i : ℝ) ^ (α i - 1))
      volume :=
  (Finset.measurable_prod _ fun i _ ↦ measurable_const.mul
    ((measurable_subtype_coe.comp (measurable_pi_apply i)).pow_const _)).aemeasurable

private lemma nonneg_ae_prod_rpow {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) :
    0 ≤ᵐ[(volume : Measure (Fin d → unitInterval))]
      fun p : Fin d → unitInterval ↦ ∏ i : Fin d, α i * (p i : ℝ) ^ (α i - 1) :=
  ae_of_all _ fun p ↦ Finset.prod_nonneg fun i _ ↦
    mul_nonneg (hα i).le (Real.rpow_nonneg (p i).2.1 _)

/-- Coordinatewise power change of variables preserves integrability on `Fin d → unitInterval`. -/
theorem integrable_cube_comp_rpow_iff {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    {Φ : (Fin d → unitInterval) → ℝ} (hΦ : AEStronglyMeasurable Φ volume) :
    Integrable Φ (volume : Measure (Fin d → unitInterval)) ↔
      Integrable (fun p : Fin d → unitInterval ↦
        (∏ i : Fin d, α i * (p i : ℝ) ^ (α i - 1)) * Φ (fun i ↦ rpowUnit (α i) (p i)))
        volume := by
  have hT : Measurable (fun (p : Fin d → unitInterval) (i : Fin d) ↦ rpowUnit (α i) (p i)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_rpowUnit (α i)).comp (measurable_pi_apply i)
  have hmap := map_rpow_pi hα
  conv_lhs => rw [← hmap]
  rw [integrable_map_measure (hmap ▸ hΦ) hT.aemeasurable, rpowMeasure_pi_eq hα,
    TauCeti.Probability.integrable_withDensity_ofReal_iff (aemeasurable_prod_rpow α)
      (nonneg_ae_prod_rpow hα)]
  simp only [Function.comp_def, smul_eq_mul]

/-- Coordinatewise power change of variables on `Fin d → unitInterval`. -/
theorem integral_cube_comp_rpow {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    {Φ : (Fin d → unitInterval) → ℝ} (hΦ : AEStronglyMeasurable Φ volume) :
    ∫ u : Fin d → unitInterval, Φ u =
      ∫ p : Fin d → unitInterval,
        (∏ i : Fin d, α i * (p i : ℝ) ^ (α i - 1)) * Φ (fun i ↦ rpowUnit (α i) (p i)) := by
  have hT : Measurable (fun (p : Fin d → unitInterval) (i : Fin d) ↦ rpowUnit (α i) (p i)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_rpowUnit (α i)).comp (measurable_pi_apply i)
  have hmap := map_rpow_pi hα
  conv_lhs => rw [← hmap]
  rw [integral_map hT.aemeasurable (hmap ▸ hΦ), rpowMeasure_pi_eq hα,
    TauCeti.Probability.integral_withDensity_ofReal (aemeasurable_prod_rpow α)
      (nonneg_ae_prod_rpow hα)]
  simp only [smul_eq_mul]

theorem quantile_of_cdf_eq_rpow {ρ μ : Measure ℝ} {α w : ℝ} (hα : 0 < α)
    (hw0 : 0 < w) (h : ∀ t, cdf ρ t = cdf μ t ^ α) :
    ρ.quantile w = μ.quantile (w ^ α⁻¹) := by
  refine Measure.quantile_eq_of_le_cdf_iff ρ μ fun t ↦ ?_
  rw [h t]
  calc w ≤ cdf μ t ^ α ↔ (w ^ α⁻¹) ^ α ≤ cdf μ t ^ α := by rw [Real.rpow_inv_rpow hw0.le hα.ne']
    _ ↔ w ^ α⁻¹ ≤ cdf μ t := Real.rpow_le_rpow_iff (Real.rpow_nonneg hw0.le _) (cdf_nonneg μ t) hα

theorem genInvSurvival_of_survivalFun_eq_rpow {ρ μ : Measure ℝ} {α w : ℝ} (hα : 0 < α)
    (hw0 : 0 < w) (h : ∀ t, survivalFun ρ t = survivalFun μ t ^ α) :
    genInvSurvival (survivalFun ρ) w = genInvSurvival (survivalFun μ) (w ^ α⁻¹) := by
  rw [genInvSurvival_eq_sInf, genInvSurvival_eq_sInf]
  congr 1; ext t; simp only [Set.mem_ofPred_eq, h t]
  calc survivalFun μ t ^ α ≤ w ↔ survivalFun μ t ^ α ≤ (w ^ α⁻¹) ^ α := by
        rw [Real.rpow_inv_rpow hw0.le hα.ne']
    _ ↔ survivalFun μ t ≤ w ^ α⁻¹ :=
        Real.rpow_le_rpow_iff (survivalFun_nonneg μ t) (Real.rpow_nonneg hw0.le _) hα

theorem integral_cube_two {g : ℝ → ℝ → ℝ}
    (hg : Integrable (fun u : Fin 2 → unitInterval ↦ g (u 0) (u 1)) volume) :
    ∫ u : Fin 2 → unitInterval, g (u 0) (u 1) = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y := by
  have hmp := (volume_preserving_finTwoArrow unitInterval).symm
  have hg' : Integrable (fun p : unitInterval × unitInterval ↦ g p.1 p.2) volume :=
    hmp.integrable_comp_of_integrable hg
  calc ∫ u : Fin 2 → unitInterval, g (u 0) (u 1)
      = ∫ p : unitInterval × unitInterval, g p.1 p.2 := by
          rw [← hmp.integral_comp']
          exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [MeasurableEquiv.finTwoArrow])
    _ = ∫ x : unitInterval, ∫ y : unitInterval, g x y := integral_prod _ hg'
    _ = ∫ x : unitInterval, ∫ y in (0 : ℝ)..1, g x y :=
          integral_congr_ae (ae_of_all _ fun x ↦
            (TauCeti.intervalIntegral_eq_integral_unitInterval (fun y ↦ g x y)).symm)
    _ = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y :=
          (TauCeti.intervalIntegral_eq_integral_unitInterval
            (fun x ↦ ∫ y in (0 : ℝ)..1, g x y)).symm

theorem integral_cube_three {g : ℝ → ℝ → ℝ → ℝ}
    (hg : Integrable (fun u : Fin 3 → unitInterval ↦ g (u 0) (u 1) (u 2)) volume) :
    ∫ u : Fin 3 → unitInterval, g (u 0) (u 1) (u 2) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, g x y z := by
  let F : (Fin 3 → unitInterval) → ℝ := fun u ↦ g (u 0) (u 1) (u 2)
  let ν : Measure unitInterval := volume
  let ν₂ : Measure (Fin 2 → unitInterval) := Measure.pi fun _ ↦ ν
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ ν) 0).symm
  have hg_cons : Integrable (fun p : unitInterval × (Fin 2 → unitInterval) ↦ F (Fin.cons p.1 p.2))
      (ν.prod ν₂) := by
    have hcomp : (fun p : unitInterval × (Fin 2 → unitInterval) ↦ F (Fin.cons p.1 p.2)) =
        F ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ unitInterval) 0).symm := by
      ext p; simp
    rw [hcomp]; exact hmp.integrable_comp_of_integrable hg
  have hpi : (volume : Measure (Fin 2 → unitInterval)) = ν₂ := rfl
  have hae : ∀ᵐ x : unitInterval ∂volume,
      Integrable (fun w : Fin 2 → unitInterval ↦ g x (w 0) (w 1)) volume := by
    filter_upwards [hg_cons.prod_right_ae] with x hx; exact hpi ▸ hx
  have hswap : ∫ w : Fin 2 → unitInterval, ∫ x : unitInterval, F (Fin.cons x w) ∂ν ∂ν₂ =
      ∫ x : unitInterval, ∫ w : Fin 2 → unitInterval, F (Fin.cons x w) ∂ν₂ ∂ν :=
    (integral_integral_swap (hg_cons : Integrable
      (Function.uncurry (fun (x : unitInterval) (w : Fin 2 → unitInterval) ↦ F (Fin.cons x w)))
      (ν.prod ν₂))).symm
  calc ∫ u : Fin 3 → unitInterval, g (u 0) (u 1) (u 2)
      = ∫ w : Fin 2 → unitInterval, ∫ x : unitInterval, F (Fin.cons x w) ∂ν ∂ν₂ := by
          change ∫ u, F u ∂Measure.pi (fun _ : Fin 3 ↦ ν) = _
          exact Measure.integral_pi_fin_succ_eq_integral_integral_finCons ν F hg_cons
    _ = ∫ x : unitInterval, ∫ w : Fin 2 → unitInterval, F (Fin.cons x w) := hswap
    _ = ∫ x : unitInterval, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, g x y z :=
          integral_congr_ae (hae.mono fun x hx ↦ integral_cube_two hx)
    _ = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, g x y z :=
          (TauCeti.intervalIntegral_eq_integral_unitInterval
            (fun x ↦ ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, g x y z)).symm

theorem integrable_unitInterval_iff_integrableOn_Ioc {f : ℝ → ℝ} :
    Integrable (fun u : unitInterval ↦ f u) volume ↔ IntegrableOn f (Set.Ioc (0 : ℝ) 1) := by
  have h1 : Integrable (fun u : unitInterval ↦ f u) volume ↔
      IntegrableOn f (Set.Icc (0 : ℝ) 1) :=
    unitInterval.measurePreserving_coe.integrable_comp_emb
      unitInterval.measurableEmbedding_coe (g := f)
  rw [h1, integrableOn_Icc_iff_integrableOn_Ioc]

theorem integrable_cube_two_of_tonelli {g : ℝ → ℝ → ℝ}
    (hm : AEStronglyMeasurable (fun u : Fin 2 → unitInterval ↦ g (u 0) (u 1)) volume)
    (hinner : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      IntegrableOn (fun y ↦ g x y) (Set.Ioc (0 : ℝ) 1))
    (houter : IntegrableOn (fun x ↦ ∫ y in (0 : ℝ)..1, |g x y|) (Set.Ioc (0 : ℝ) 1)) :
    Integrable (fun u : Fin 2 → unitInterval ↦ g (u 0) (u 1)) volume := by
  have hmp := (volume_preserving_finTwoArrow unitInterval).symm
  rw [← hmp.integrable_comp_emb
    (MeasurableEquiv.finTwoArrow (α := unitInterval)).symm.measurableEmbedding]
  have hm' : AEStronglyMeasurable (fun p : unitInterval × unitInterval ↦ g p.1 p.2) volume := by
    have hcomp : (fun p : unitInterval × unitInterval ↦ g p.1 p.2) =
        (fun u ↦ g (u 0) (u 1)) ∘ (MeasurableEquiv.finTwoArrow (α := unitInterval)).symm := by
      ext p; simp [MeasurableEquiv.finTwoArrow]
    rw [hcomp]; exact hm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hvol : (volume : Measure (unitInterval × unitInterval)) = volume.prod volume := rfl
  have heq : ((fun u : Fin 2 → unitInterval ↦ g (u 0) (u 1)) ∘
      ⇑(MeasurableEquiv.finTwoArrow (α := unitInterval)).symm) =
      fun p : unitInterval × unitInterval ↦ g p.1 p.2 := by
    ext p; simp [MeasurableEquiv.finTwoArrow]
  rw [heq, hvol, integrable_prod_iff hm']
  refine ⟨?_, ?_⟩
  · have hae_icc : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        IntegrableOn (fun y ↦ g x y) (Set.Ioc (0 : ℝ) 1) := by
      rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    filter_upwards [unitInterval.measurePreserving_coe.quasiMeasurePreserving.ae hae_icc] with x hx
    simpa only [Function.uncurry] using integrable_unitInterval_iff_integrableOn_Ioc.mpr hx
  · rw [← integrable_unitInterval_iff_integrableOn_Ioc] at houter
    refine houter.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [TauCeti.intervalIntegral_eq_integral_unitInterval (fun y ↦ |g x y|)]
    simp [Real.norm_eq_abs]

theorem cdf_expMeasure_quantile_expMeasure {lam₁ lam₂ u : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (hu : u ∈ Set.Ioo 0 1) :
    cdf (expMeasure lam₁) ((expMeasure lam₂).quantile u) = 1 - (1 - u) ^ (lam₁ / lam₂) := by
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hq : 0 ≤ -Real.log (1 - u) / lam₂ :=
    div_nonneg (neg_nonneg.mpr (Real.log_neg hu1 (by linarith [hu.1])).le) h₂.le
  rw [TauCeti.Probability.quantile_expMeasure h₂ hu, cdf_expMeasure_eq h₁, ite_eq_left hq,
    show -(lam₁ * (-Real.log (1 - u) / lam₂)) = Real.log (1 - u) * (lam₁ / lam₂) by ring,
    ← Real.rpow_def_of_pos hu1]

theorem cdfUnit_expMeasure_quantile_one {lam : ℝ} (hlam : 0 < lam) {u : unitInterval}
    (hu : (u : ℝ) ∈ Set.Ioo 0 1) :
    (cdfUnit (expMeasure lam) ((expMeasure 1).quantile u) : ℝ) = 1 - (1 - (u : ℝ)) ^ lam := by
  rw [coe_cdfUnit, cdf_expMeasure_quantile_expMeasure hlam one_pos hu, div_one]

/-- Exponential generalized survival inverse: `-log u / r`. -/
theorem genInvSurvival_expMeasure {r u : ℝ} (hr : 0 < r) (hu : u ∈ Set.Ioo 0 1) :
    genInvSurvival (survivalFun (expMeasure r)) u = -Real.log u / r := by
  rw [show survivalFun (expMeasure r) = fun s ↦ 1 - cdf (expMeasure r) s from
      funext (survivalFun_def _), genInvSurvival_one_sub_cdf,
    TauCeti.Probability.quantile_expMeasure hr ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩,
    sub_sub_cancel]

theorem survivalFun_expMeasure_genInvSurvival_expMeasure {lam₁ lam₂ u : ℝ} (h₁ : 0 < lam₁)
    (h₂ : 0 < lam₂) (hu : u ∈ Set.Ioo 0 1) :
    survivalFun (expMeasure lam₁) (genInvSurvival (survivalFun (expMeasure lam₂)) u) =
      u ^ (lam₁ / lam₂) := by
  have hq : 0 ≤ -Real.log u / lam₂ :=
    div_nonneg (neg_nonneg.mpr (Real.log_neg hu.1 hu.2).le) h₂.le
  rw [genInvSurvival_expMeasure h₂ hu, survivalFun_expMeasure_of_nonneg h₁ hq,
    show -lam₁ * (-Real.log u / lam₂) = Real.log u * (lam₁ / lam₂) by ring,
    ← Real.rpow_def_of_pos hu.1]

theorem survivalUnit_expMeasure_genInvSurvival_one {lam : ℝ} (hlam : 0 < lam) {u : unitInterval}
    (hu : (u : ℝ) ∈ Set.Ioo 0 1) :
    (survivalUnit (expMeasure lam) (genInvSurvival (survivalFun (expMeasure 1)) u) : ℝ) =
      (u : ℝ) ^ lam := by
  rw [coe_survivalUnit, survivalFun_expMeasure_genInvSurvival_expMeasure hlam one_pos hu, div_one]

theorem cdf_expMeasure_genInvSurvival_one {lam : ℝ} (hlam : 0 < lam) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) :
    cdf (expMeasure lam) (genInvSurvival (survivalFun (expMeasure 1)) u) = 1 - u ^ lam := by
  have h := survivalFun_expMeasure_genInvSurvival_expMeasure hlam one_pos hu
  rw [survivalFun_def, div_one] at h; linarith

theorem survivalFun_expMeasure_quantile_one {lam : ℝ} (hlam : 0 < lam) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) :
    survivalFun (expMeasure lam) ((expMeasure 1).quantile u) = (1 - u) ^ lam := by
  rw [survivalFun_def, cdf_expMeasure_quantile_expMeasure hlam one_pos hu, div_one]; ring
end CoreKernelAndCalculus
end Papers.arxiv_2502_17215
