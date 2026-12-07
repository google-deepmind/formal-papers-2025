module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Acero, Isabel Molina, J. Miguel
   Marín, "Small Area Estimation of General Indicators in Off-Census Years", arXiv:2510.10812
   (v2), https://arxiv.org/abs/2510.10812. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.MeanSquareError
public import PaperLib.Statistics.SurveySampling.DesignCovariance
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Conditional
public import TauCeti.Analysis.Convex.FiniteMean

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Small Area Estimation Models, Additive Indicators, and Best Predictors

Formalization of Sections 2–4 (together with the Hájek survey-best area-mean representation of
Section 5) of William Acero, Isabel Molina, and J. Miguel Marín,
*"Small Area Estimation of General Indicators in Off-Census Years"* (`arXiv:2510.10812v2`),
under standard Lean axioms.

## Main declarations

* Area and sample averages (`areaMean`, `areaCovariateMean`, `sampleComplement`, `IsAreaSample`,
  `sampleMean`, `sampleCovariateMean`).
* Two-level mixed models (`IsTwoLevelModel`), logistic GLMM specialization (`logisticProb`,
  `logisticUnitProb`, `bernoulliDensity`, `logisticKernel`, `IsLogisticGLMM`), and
  Nested Error Regression models (`nerKernel`, `IsAreaNERModel`, `IsNERModel`) with Gaussian
  product-space witness (`nerProductMeasure`, `isAreaNERModel_nerProductMeasure`).
* Additive and FGT poverty indicators (`areaAdditiveIndicator`, `fgtUnit`, `fgtIndicator`,
  `fgtPovertyRate`, `fgtPovertyGap`, `fgtTransformedUnit`).
* Best, Empirical Best, Census Best, Census EB, outdated-census, and Survey Best/EB predictors
  (`unitBestPred`, `bestPredictor`, `bestPredictor_ae_eq_condExp`, `bestPredictor_mse_le`,
  `empiricalBestPredictor`, `censusBestPredictor`, `censusEB`, `censusDriftVec`, `cboPredictor`,
  `surveyWeightsTotal`, `surveyBestPredictor`, `surveyEB`, `integral_surveyEB_eq_censusEB`).
* NER shrinkage and area-mean predictors (`nerShrinkage`, `nerUnitMeanPred`, `cbMeanPredictor`,
  `cboMeanPredictor`, `sbMeanPredictor`, `hajekCovariateMean`).

## Source correspondence

Source file: `Survey_Methodology.tex` (`arXiv:2510.10812v2`).

* Section 2, `\label{surveydata}`: `areaMean`, `areaCovariateMean`,
  `sampleComplement`, `IsAreaSample`, `sampleMean`, `sampleCovariateMean`, `IsTwoLevelModel`,
  `logisticProb`, `logisticUnitProb`, `bernoulliDensity`, `logisticKernel`, `IsLogisticGLMM`,
  `nerKernel`, `IsAreaNERModel`, `IsNERModel`, `nerProductMeasure`,
  `isAreaNERModel_nerProductMeasure`, `areaAdditiveIndicator`, `fgtUnit`, `fgtIndicator`,
  `fgtPovertyRate`, `fgtPovertyGap`, `fgtTransformedUnit`.
* Section 3, `\label{CBomean}`:
  `sampleObsSigma`, `unitBestPred`, `bestPredictor`, `bestPredictor_ae_eq_condExp`,
  `bestPredictor_mse_le`, `bestPredictor_mse_eq_iff`, `empiricalBestPredictor`,
  `censusBestPredictor`, `censusEB`, `censusDriftVec`, `cboPredictor`, `nerShrinkage`,
  `nerUnitMeanPred`, `cbMeanPredictor`, `cboMeanPredictor`.
* Section 4,
  `\label{SEBunbiased}` and Section 5 `\label{SBmean}`: `surveyWeightsTotal`,
  `surveyBestPredictor`, `surveyEB`, `integral_surveyEB_eq_censusEB`, `sbMeanPredictor`,
  `hajekCovariateMean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10812

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal ProbabilityTheory

/-! ### 1. Finite-population areas, samples, and averages -/

section PopulationAndSamples

/-- Finite-population mean `N⁻¹ ∑ i, y i` on an area `U`, defined via `TauCeti.finiteMean`. -/
noncomputable def areaMean {U : Type*} [Fintype U] (y : U → ℝ) : ℝ :=
  TauCeti.finiteMean ℝ y

/-- Definitional unfolding of `areaMean`. -/
theorem areaMean_def {U : Type*} [Fintype U] (y : U → ℝ) :
    areaMean y = TauCeti.finiteMean ℝ y := by rfl

/-- Explicit inverse-cardinality sum formula for `areaMean`. -/
theorem areaMean_eq_inv_mul_sum {U : Type*} [Fintype U] (y : U → ℝ) :
    areaMean y = (Fintype.card U : ℝ)⁻¹ * ∑ i : U, y i := by
  rw [areaMean_def, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]

/-- The area mean of the zero function is `0`. -/
@[simp, grind =]
theorem areaMean_zero {U : Type*} [Fintype U] : areaMean (0 : U → ℝ) = 0 := by
  simp [areaMean_eq_inv_mul_sum]

/-- The area mean of a constant function on a nonempty area is that constant. -/
theorem areaMean_const {U : Type*} [Fintype U] [Nonempty U] (c : ℝ) :
    areaMean (fun _ : U ↦ c) = c := by
  have hne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [areaMean_eq_inv_mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hne, one_mul]

/-- Additivity of `areaMean`. -/
@[simp, grind =]
theorem areaMean_add {U : Type*} [Fintype U] (y₁ y₂ : U → ℝ) :
    areaMean (y₁ + y₂) = areaMean y₁ + areaMean y₂ := by
  simp only [areaMean_eq_inv_mul_sum, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of `areaMean`. -/
@[simp, grind =]
theorem areaMean_sub {U : Type*} [Fintype U] (y₁ y₂ : U → ℝ) :
    areaMean (y₁ - y₂) = areaMean y₁ - areaMean y₂ := by
  simp only [areaMean_eq_inv_mul_sum, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `areaMean`. -/
@[simp, grind =]
theorem areaMean_smul {U : Type*} [Fintype U] (c : ℝ) (y : U → ℝ) :
    areaMean (c • y) = c * areaMean y := by
  simp only [areaMean_eq_inv_mul_sum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Finite-population mean covariate vector `X̄_d = N_d⁻¹ ∑ i, x_i` in `Fin p → ℝ`. -/
noncomputable def areaCovariateMean {U : Type*} [Fintype U] {p : ℕ}
    (x : U → Fin p → ℝ) : Fin p → ℝ :=
  TauCeti.finiteMean ℝ x

/-- Definitional unfolding of `areaCovariateMean`. -/
theorem areaCovariateMean_def {U : Type*} [Fintype U] {p : ℕ} (x : U → Fin p → ℝ) :
    areaCovariateMean x = TauCeti.finiteMean ℝ x := by rfl

/-- Coordinatewise formula for `areaCovariateMean`. -/
@[simp, grind =]
theorem areaCovariateMean_apply {U : Type*} [Fintype U] {p : ℕ}
    (x : U → Fin p → ℝ) (j : Fin p) :
    areaCovariateMean x j = areaMean (fun i ↦ x i j) := by
  rw [areaCovariateMean_def, TauCeti.finiteMean_eq_inv_smul_sum, areaMean_eq_inv_mul_sum,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- Dot product with `areaCovariateMean` equals the area mean of unit dot products. -/
theorem areaCovariateMean_dotProduct {U : Type*} [Fintype U] {p : ℕ}
    (x : U → Fin p → ℝ) (β : Fin p → ℝ) :
    areaCovariateMean x ⬝ᵥ β = areaMean (fun i ↦ x i ⬝ᵥ β) := by
  simp_rw [dotProduct, areaCovariateMean_apply, areaMean_eq_inv_mul_sum, mul_assoc,
    Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Subtractivity of `areaCovariateMean`. -/
@[simp, grind =]
theorem areaCovariateMean_sub {U : Type*} [Fintype U] {p : ℕ} (x₁ x₂ : U → Fin p → ℝ) :
    areaCovariateMean (x₁ - x₂) = areaCovariateMean x₁ - areaCovariateMean x₂ := by
  ext j; simp only [areaCovariateMean_apply, Pi.sub_apply]
  exact areaMean_sub (fun i ↦ x₁ i j) (fun i ↦ x₂ i j)

/-- Out-of-sample unit set `c_d = U_d \ s_d`. -/
def sampleComplement {U : Type*} [Fintype U] [DecidableEq U] (s : Finset U) : Finset U :=
  Finset.univ \ s

/-- Definitional unfolding of `sampleComplement`. -/
theorem sampleComplement_def {U : Type*} [Fintype U] [DecidableEq U] (s : Finset U) :
    sampleComplement s = Finset.univ \ s := by rfl

/-- Membership characterization of `sampleComplement`. -/
@[simp, grind =]
theorem mem_sampleComplement {U : Type*} [Fintype U] [DecidableEq U] (s : Finset U) (i : U) :
    i ∈ sampleComplement s ↔ i ∉ s := by
  simp [sampleComplement_def]

/-- `s` and `sampleComplement s` are disjoint. -/
theorem disjoint_sampleComplement {U : Type*} [Fintype U] [DecidableEq U] (s : Finset U) :
    Disjoint s (sampleComplement s) := by
  rw [sampleComplement_def]; exact Finset.disjoint_sdiff

/-- Cardinality of `sampleComplement s` is `N_d - n_d`. -/
theorem card_sampleComplement {U : Type*} [Fintype U] [DecidableEq U] (s : Finset U) :
    (sampleComplement s).card = Fintype.card U - s.card := by
  rw [sampleComplement_def, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ]

/-- Splitting a finite-population sum over `s` and `sampleComplement s`. -/
theorem sum_sample_add_complement {U : Type*} [Fintype U] [DecidableEq U]
    (s : Finset U) (f : U → ℝ) :
    (∑ i ∈ s, f i) + ∑ i ∈ sampleComplement s, f i = ∑ i : U, f i := by
  rw [sampleComplement_def, add_comm]; exact Finset.sum_sdiff (Finset.subset_univ s)

/-- Condition that `s` is a nontrivial strict subsample of `U`: `0 < n_d < N_d`. -/
def IsAreaSample {U : Type*} [Fintype U] (s : Finset U) : Prop :=
  0 < s.card ∧ s.card < Fintype.card U

/-- Definitional unfolding of `IsAreaSample`. -/
theorem isAreaSample_def {U : Type*} [Fintype U] (s : Finset U) :
    IsAreaSample s = (0 < s.card ∧ s.card < Fintype.card U) := by rfl

/-- Characterization of `IsAreaSample`. -/
@[simp, grind =]
theorem isAreaSample_iff {U : Type*} [Fintype U] (s : Finset U) :
    IsAreaSample s ↔ 0 < s.card ∧ s.card < Fintype.card U := by rfl

/-- An `IsAreaSample` has nonempty sample set `s`. -/
theorem IsAreaSample.sample_nonempty {U : Type*} [Fintype U] {s : Finset U}
    (hs : IsAreaSample s) : s.Nonempty :=
  Finset.card_pos.mp hs.1

/-- An `IsAreaSample` has nonempty out-of-sample complement `c_d`. -/
theorem IsAreaSample.complement_nonempty {U : Type*} [Fintype U] [DecidableEq U]
    {s : Finset U} (hs : IsAreaSample s) : (sampleComplement s).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.card_eq_zero, card_sampleComplement]
  have hlt : s.card < Fintype.card U := hs.2
  omega

/-- An area admitting an `IsAreaSample` is nonempty. -/
theorem IsAreaSample.area_nonempty {U : Type*} [Fintype U] {s : Finset U}
    (hs : IsAreaSample s) : Nonempty U :=
  ⟨hs.sample_nonempty.choose⟩

/-- Sample mean `ȳ_s = n_s⁻¹ ∑_{i ∈ s} y_i`. -/
noncomputable def sampleMean {U : Type*} (s : Finset U) (y : U → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, y i

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def {U : Type*} (s : Finset U) (y : U → ℝ) :
    sampleMean s y = (s.card : ℝ)⁻¹ * ∑ i ∈ s, y i := by rfl

/-- The sample mean over `∅` is `0`. -/
@[simp, grind =]
theorem sampleMean_empty {U : Type*} (y : U → ℝ) : sampleMean (∅ : Finset U) y = 0 := by
  simp [sampleMean_def]

/-- The sample mean of the zero function is `0`. -/
@[simp, grind =]
theorem sampleMean_zero {U : Type*} (s : Finset U) : sampleMean s (0 : U → ℝ) = 0 := by
  simp [sampleMean_def]

/-- The sample mean of a constant over a nonempty sample is that constant. -/
theorem sampleMean_const {U : Type*} {s : Finset U} (hs : s.Nonempty) (c : ℝ) :
    sampleMean s (fun _ ↦ c) = c := by
  have hne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne'
  rw [sampleMean_def, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Additivity of `sampleMean`. -/
@[simp, grind =]
theorem sampleMean_add {U : Type*} (s : Finset U) (y₁ y₂ : U → ℝ) :
    sampleMean s (y₁ + y₂) = sampleMean s y₁ + sampleMean s y₂ := by
  simp only [sampleMean_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of `sampleMean`. -/
@[simp, grind =]
theorem sampleMean_sub {U : Type*} (s : Finset U) (y₁ y₂ : U → ℝ) :
    sampleMean s (y₁ - y₂) = sampleMean s y₁ - sampleMean s y₂ := by
  simp only [sampleMean_def, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `sampleMean`. -/
@[simp, grind =]
theorem sampleMean_smul {U : Type*} (s : Finset U) (c : ℝ) (y : U → ℝ) :
    sampleMean s (c • y) = c * sampleMean s y := by
  simp only [sampleMean_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Sample mean over `Finset.univ` equals `areaMean`. -/
@[simp, grind =]
theorem sampleMean_univ {U : Type*} [Fintype U] (y : U → ℝ) :
    sampleMean Finset.univ y = areaMean y := by
  rw [sampleMean_def, Finset.card_univ, areaMean_eq_inv_mul_sum]

/-- Sample mean covariate vector `x̄_s = n_s⁻¹ ∑_{i ∈ s} x_i`. -/
noncomputable def sampleCovariateMean {U : Type*} {p : ℕ}
    (s : Finset U) (x : U → Fin p → ℝ) : Fin p → ℝ :=
  (s.card : ℝ)⁻¹ • ∑ i ∈ s, x i

/-- Definitional unfolding of `sampleCovariateMean`. -/
theorem sampleCovariateMean_def {U : Type*} {p : ℕ} (s : Finset U) (x : U → Fin p → ℝ) :
    sampleCovariateMean s x = (s.card : ℝ)⁻¹ • ∑ i ∈ s, x i := by rfl

/-- Coordinatewise formula for `sampleCovariateMean`. -/
@[simp, grind =]
theorem sampleCovariateMean_apply {U : Type*} {p : ℕ}
    (s : Finset U) (x : U → Fin p → ℝ) (j : Fin p) :
    sampleCovariateMean s x j = sampleMean s (fun i ↦ x i j) := by
  rw [sampleCovariateMean_def, sampleMean_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- Dot product with `sampleCovariateMean` equals the sample mean of unit dot products. -/
theorem sampleCovariateMean_dotProduct {U : Type*} {p : ℕ}
    (s : Finset U) (x : U → Fin p → ℝ) (β : Fin p → ℝ) :
    sampleCovariateMean s x ⬝ᵥ β = sampleMean s (fun i ↦ x i ⬝ᵥ β) := by
  simp_rw [dotProduct, sampleCovariateMean_apply, sampleMean_def, mul_assoc,
    Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Sample covariate mean over `Finset.univ` equals `areaCovariateMean`. -/
@[simp, grind =]
theorem sampleCovariateMean_univ {U : Type*} [Fintype U] {p : ℕ} (x : U → Fin p → ℝ) :
    sampleCovariateMean Finset.univ x = areaCovariateMean x := by
  ext j; simp

end PopulationAndSamples

/-! ### 2. Two-level mixed models, logistic GLMM, and Nested Error Regression -/

section Models

/-- General two-level hierarchical model:
`u_d` are i.i.d. with distribution `f₂ θ₂`, and given `u_d`, unit responses `y_{di}` are
conditionally independent with conditional distribution `f₁ θ₁ x_{di}`. -/
structure IsTwoLevelModel {Ω Θ₁ Θ₂ Δ : Type*} {U : Δ → Type*} {p : ℕ}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f₁ : Θ₁ → (Fin p → ℝ) → Kernel ℝ ℝ) (f₂ : Θ₂ → Measure ℝ)
    (θ₁ : Θ₁) (θ₂ : Θ₂) (x : (d : Δ) → U d → Fin p → ℝ)
    (u : Δ → Ω → ℝ) (y : (d : Δ) → U d → Ω → ℝ) : Prop where
  f₁_markov : ∀ d i, IsMarkovKernel (f₁ θ₁ (x d i))
  u_meas : ∀ d, Measurable (u d)
  y_meas : ∀ d i, Measurable (y d i)
  u_law : ∀ d, HasLaw (u d) (f₂ θ₂) P
  u_indep : iIndepFun u P
  y_condIndep : ∀ d,
    iCondIndepFun (MeasurableSpace.comap (u d) inferInstance) (u_meas d).comap_le
      (fun i ↦ y d i) P
  y_condLaw : ∀ d i, condDistrib (y d i) (u d) P =ᵐ[f₂ θ₂] f₁ θ₁ (x d i)
  area_indep : iIndepFun (fun d ω ↦ (u d ω, fun i : U d ↦ y d i ω)) P

/-- Logistic link probability `p_{di} = exp(x_{di}^t β + u_d) / (1 + exp(x_{di}^t β + u_d))`. -/
noncomputable def logisticProb {p : ℕ} (x β : Fin p → ℝ) (u : ℝ) : ℝ :=
  Real.exp (x ⬝ᵥ β + u) / (1 + Real.exp (x ⬝ᵥ β + u))

/-- Definitional unfolding of `logisticProb`. -/
theorem logisticProb_def {p : ℕ} (x β : Fin p → ℝ) (u : ℝ) :
    logisticProb x β u = Real.exp (x ⬝ᵥ β + u) / (1 + Real.exp (x ⬝ᵥ β + u)) := by rfl

/-- `logisticProb` is strictly positive. -/
theorem logisticProb_pos {p : ℕ} (x β : Fin p → ℝ) (u : ℝ) : 0 < logisticProb x β u := by
  rw [logisticProb_def]; positivity

/-- `logisticProb` is strictly less than `1`. -/
theorem logisticProb_lt_one {p : ℕ} (x β : Fin p → ℝ) (u : ℝ) : logisticProb x β u < 1 := by
  rw [logisticProb_def, div_lt_one (by positivity)]; linarith

/-- Complement probability `1 - logisticProb x β u = (1 + exp(x ⬝ᵥ β + u))⁻¹`. -/
theorem one_sub_logisticProb {p : ℕ} (x β : Fin p → ℝ) (u : ℝ) :
    1 - logisticProb x β u = (1 + Real.exp (x ⬝ᵥ β + u))⁻¹ := by
  have hden : 1 + Real.exp (x ⬝ᵥ β + u) ≠ 0 := by positivity
  rw [logisticProb_def]; field_simp [hden]; ring

/-- Measurability of `u ↦ logisticProb x β u`. -/
theorem measurable_logisticProb {p : ℕ} (x β : Fin p → ℝ) : Measurable (logisticProb x β) := by
  unfold logisticProb; fun_prop

/-- Logistic link probability bundled in the canonical `unitInterval`. -/
noncomputable def logisticUnitProb {p : ℕ} (x β : Fin p → ℝ) (u : ℝ) : unitInterval :=
  ⟨logisticProb x β u, ⟨(logisticProb_pos x β u).le, (logisticProb_lt_one x β u).le⟩⟩

/-- Underlying real value of `logisticUnitProb`. -/
@[simp, grind =]
theorem coe_logisticUnitProb {p : ℕ} (x β : Fin p → ℝ) (u : ℝ) :
    (logisticUnitProb x β u : ℝ) = logisticProb x β u := by rfl

/-- Bernoulli probability mass formula `q^y (1 - q)^(1 - y)` for `y ∈ {0, 1}`. -/
noncomputable def bernoulliDensity (q y : ℝ) : ℝ := q ^ y * (1 - q) ^ (1 - y)

/-- Definitional unfolding of `bernoulliDensity`. -/
theorem bernoulliDensity_def (q y : ℝ) :
    bernoulliDensity q y = q ^ y * (1 - q) ^ (1 - y) := by rfl

/-- At `y = 1`, `bernoulliDensity q 1 = q`. -/
@[simp, grind =]
theorem bernoulliDensity_one (q : ℝ) : bernoulliDensity q 1 = q := by simp [bernoulliDensity_def]

/-- At `y = 0`, `bernoulliDensity q 0 = 1 - q`. -/
@[simp, grind =]
theorem bernoulliDensity_zero (q : ℝ) : bernoulliDensity q 0 = 1 - q := by
  simp [bernoulliDensity_def]

/-- `bernoulliDensity q y ≥ 0` whenever `q ∈ [0, 1]`. -/
theorem bernoulliDensity_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (y : ℝ) :
    0 ≤ bernoulliDensity q y := by
  rw [bernoulliDensity_def]
  exact mul_nonneg (Real.rpow_nonneg hq0 y) (Real.rpow_nonneg (sub_nonneg.mpr hq1) (1 - y))

/-- Markov kernel `u ↦ ProbabilityTheory.bernoulliMeasure 1 0 (logisticUnitProb x β u)` for the
logistic GLMM. -/
noncomputable def logisticKernel {p : ℕ} (β x : Fin p → ℝ) : Kernel ℝ ℝ where
  toFun u := bernoulliMeasure (1 : ℝ) (0 : ℝ) (logisticUnitProb x β u)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hprob := measurable_logisticProb x β
    have hdir : ∀ u : ℝ,
        bernoulliMeasure (1 : ℝ) (0 : ℝ) (logisticUnitProb x β u) s =
          ENNReal.ofReal (logisticProb x β u) * Measure.dirac (1 : ℝ) s +
            ENNReal.ofReal (1 - logisticProb x β u) * Measure.dirac (0 : ℝ) s := fun u ↦ by
      rw [bernoulliMeasure_def, add_apply, smul_apply, smul_apply, ENNReal.smul_def,
        ENNReal.smul_def, ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq]
      rfl
    simp_rw [hdir]
    fun_prop

/-- Application formula for `logisticKernel` in terms of `ProbabilityTheory.bernoulliMeasure`. -/
@[simp, grind =]
theorem logisticKernel_apply {p : ℕ} (β x : Fin p → ℝ) (u : ℝ) :
    logisticKernel β x u = bernoulliMeasure (1 : ℝ) (0 : ℝ) (logisticUnitProb x β u) := by rfl

/-- Explicit Dirac-sum representation of `logisticKernel β x u`. -/
theorem logisticKernel_eq_dirac_sum {p : ℕ} (β x : Fin p → ℝ) (u : ℝ) :
    logisticKernel β x u =
      ENNReal.ofReal (logisticProb x β u) • Measure.dirac 1 +
        ENNReal.ofReal (1 - logisticProb x β u) • Measure.dirac 0 := by
  ext s hs
  rw [logisticKernel_apply, bernoulliMeasure_def, add_apply, add_apply, smul_apply, smul_apply,
    smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
    ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq]
  rfl

/-- On `{0, 1}`, the real singleton probability of `logisticKernel β x u` equals
`bernoulliDensity (logisticProb x β u) y`. -/
theorem logisticKernel_real_singleton {p : ℕ} (β x : Fin p → ℝ) (u : ℝ) {y : ℝ}
    (hy : y = 0 ∨ y = 1) :
    (logisticKernel β x u).real {y} = bernoulliDensity (logisticProb x β u) y := by
  rw [logisticKernel_apply]
  rcases hy with rfl | rfl
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (MeasurableSet.singleton (0 : ℝ))
      (by norm_num) rfl, coe_logisticUnitProb, bernoulliDensity_zero]
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton (1 : ℝ))
      rfl (by norm_num), coe_logisticUnitProb, bernoulliDensity_one]

/-- `logisticKernel β x` is a Markov kernel. -/
theorem isMarkovKernel_logisticKernel {p : ℕ} (β x : Fin p → ℝ) :
    IsMarkovKernel (logisticKernel β x) :=
  ⟨fun u ↦ inferInstanceAs
    (IsProbabilityMeasure (bernoulliMeasure (1 : ℝ) (0 : ℝ) (logisticUnitProb x β u)))⟩

/-- Logistic linear mixed model specialization of `IsTwoLevelModel` with binary responses
`y_{di} ∈ {0, 1}` and Gaussian area effects `u_d ~ N(0, σ_u^2)`. -/
structure IsLogisticGLMM {Ω Δ : Type*} {U : Δ → Type*} {p : ℕ}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (β : Fin p → ℝ) (σuSq : ℝ) (x : (d : Δ) → U d → Fin p → ℝ)
    (u : Δ → Ω → ℝ) (y : (d : Δ) → U d → Ω → ℝ) : Prop where
  σu_pos : 0 < σuSq
  y_binary : ∀ d i ω, y d i ω = 0 ∨ y d i ω = 1
  twoLevel : IsTwoLevelModel P (fun b xᵢ ↦ logisticKernel b xᵢ)
    (fun v ↦ gaussianReal 0 v) β σuSq.toNNReal x u y

/-- Gaussian conditional Markov kernel `u ↦ N(x_i^t β + u, v_e)` for the NER model. -/
noncomputable def nerKernel {p : ℕ} (β : Fin p → ℝ) (vₑ : ℝ≥0) (xᵢ : Fin p → ℝ) :
    Kernel ℝ ℝ where
  toFun u := gaussianReal (xᵢ ⬝ᵥ β + u) vₑ
  measurable' := measurable_gaussianReal.comp
    (by fun_prop : Measurable fun u : ℝ ↦ (xᵢ ⬝ᵥ β + u, vₑ))

/-- Application formula for `nerKernel`. -/
@[simp, grind =]
theorem nerKernel_apply {p : ℕ} (β : Fin p → ℝ) (vₑ : ℝ≥0) (xᵢ : Fin p → ℝ) (u : ℝ) :
    nerKernel β vₑ xᵢ u = gaussianReal (xᵢ ⬝ᵥ β + u) vₑ := by rfl

/-- `nerKernel β vₑ xᵢ` is a Markov kernel. -/
theorem isMarkovKernel_nerKernel {p : ℕ} (β : Fin p → ℝ) (vₑ : ℝ≥0) (xᵢ : Fin p → ℝ) :
    IsMarkovKernel (nerKernel β vₑ xᵢ) :=
  ⟨fun u ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal (xᵢ ⬝ᵥ β + u) vₑ))⟩

/-- Single-area Nested Error Linear Regression (NER) model (Battese–Harter–Fuller):
`y_i = x_i^t β + u + e_i`, with `u ~ N(0, σ_u^2)`, `e_i ~ N(0, σ_e^2)`, `σ_u^2 > 0`, `σ_e^2 > 0`,
and mutual independence `iIndepFun` of `(u, (e_i)_{i ∈ U})`. -/
structure IsAreaNERModel {Ω U : Type*} [MeasurableSpace Ω] {p : ℕ}
    (P : Measure Ω) (x : U → Fin p → ℝ) (β : Fin p → ℝ) (σuSq σeSq : ℝ)
    (u : Ω → ℝ) (e y : U → Ω → ℝ) : Prop where
  σu_pos : 0 < σuSq
  σe_pos : 0 < σeSq
  model_eq : ∀ i ω, y i ω = x i ⬝ᵥ β + u ω + e i ω
  u_law : HasLaw u (gaussianReal 0 σuSq.toNNReal) P
  e_law : ∀ i, HasLaw (e i) (gaussianReal 0 σeSq.toNNReal) P
  indep_ue : iIndepFun (Option.elim · u e : Option U → Ω → ℝ) P

namespace IsAreaNERModel

variable {Ω U : Type*} [MeasurableSpace Ω] {p : ℕ} {P : Measure Ω}
  {x : U → Fin p → ℝ} {β : Fin p → ℝ} {σuSq σeSq : ℝ}
  {u : Ω → ℝ} {e y : U → Ω → ℝ}

/-- An area NER model induces a probability measure on `Ω`. -/
theorem isProbabilityMeasure (h : IsAreaNERModel P x β σuSq σeSq u e y) :
    IsProbabilityMeasure P :=
  h.u_law.isProbabilityMeasure

/-- `u` and `e i` are independent under `P`. -/
theorem indepFun_u_e (h : IsAreaNERModel P x β σuSq σeSq u e y) (i : U) : u ⟂ᵢ[P] e i :=
  (h.indep_ue.indepFun (i := some i) (j := none) (Option.some_ne_none i)).symm

/-- Distinct unit errors `e i` and `e j` (`i ≠ j`) are independent under `P`. -/
theorem indepFun_e_e (h : IsAreaNERModel P x β σuSq σeSq u e y) {i j : U} (hij : i ≠ j) :
    e i ⟂ᵢ[P] e j :=
  h.indep_ue.indepFun (i := some i) (j := some j) (fun h' ↦ hij (Option.some.inj h'))

/-- `u` belongs to `L²(P)`. -/
theorem u_memLp (h : IsAreaNERModel P x β σuSq σeSq u e y) : MemLp u 2 P :=
  h.u_law.memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)

/-- Each `e i` belongs to `L²(P)`. -/
theorem e_memLp (h : IsAreaNERModel P x β σuSq σeSq u e y) (i : U) : MemLp (e i) 2 P :=
  (h.e_law i).memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)

/-- Each `y i` belongs to `L²(P)`. -/
theorem y_memLp (h : IsAreaNERModel P x β σuSq σeSq u e y) (i : U) : MemLp (y i) 2 P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hy : y i = (fun _ ↦ x i ⬝ᵥ β) + u + e i := funext (h.model_eq i)
  rw [hy]
  exact ((memLp_const (x i ⬝ᵥ β)).add h.u_memLp).add (h.e_memLp i)

/-- `u` is integrable under `P`. -/
theorem u_integrable (h : IsAreaNERModel P x β σuSq σeSq u e y) : Integrable u P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure; exact h.u_memLp.integrable one_le_two

/-- Each `e i` is integrable under `P`. -/
theorem e_integrable (h : IsAreaNERModel P x β σuSq σeSq u e y) (i : U) : Integrable (e i) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact (h.e_memLp i).integrable one_le_two

/-- Each `y i` is integrable under `P`. -/
theorem y_integrable (h : IsAreaNERModel P x β σuSq σeSq u e y) (i : U) : Integrable (y i) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact (h.y_memLp i).integrable one_le_two

/-- `E[u] = 0`. -/
theorem u_integral_eq_zero (h : IsAreaNERModel P x β σuSq σeSq u e y) : ∫ ω, u ω ∂P = 0 := by
  rw [h.u_law.integral_eq, integral_id_gaussianReal]

/-- `E[e i] = 0`. -/
theorem e_integral_eq_zero (h : IsAreaNERModel P x β σuSq σeSq u e y) (i : U) :
    ∫ ω, e i ω ∂P = 0 := by
  rw [(h.e_law i).integral_eq, integral_id_gaussianReal]

/-- `E[y i] = x i ⬝ᵥ β`. -/
theorem y_integral_eq (h : IsAreaNERModel P x β σuSq σeSq u e y) (i : U) :
    ∫ ω, y i ω ∂P = x i ⬝ᵥ β := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h1 : Integrable (fun ω ↦ x i ⬝ᵥ β + u ω) P :=
    (integrable_const (x i ⬝ᵥ β)).add h.u_integrable
  simp_rw [h.model_eq i]
  rw [integral_add h1 (h.e_integrable i), integral_add (integrable_const _) h.u_integrable,
    integral_const, probReal_univ, one_smul, h.u_integral_eq_zero, h.e_integral_eq_zero,
    add_zero, add_zero]

/-- `Var[u; P] = σ_u^2`. -/
theorem u_variance_eq (h : IsAreaNERModel P x β σuSq σeSq u e y) : Var[u; P] = σuSq := by
  rw [h.u_law.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ h.σu_pos.le]

/-- `Var[e i; P] = σ_e^2`. -/
theorem e_variance_eq (h : IsAreaNERModel P x β σuSq σeSq u e y) (i : U) :
    Var[e i; P] = σeSq := by
  rw [(h.e_law i).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ h.σe_pos.le]

/-- `cov[u, e i; P] = 0`. -/
theorem cov_u_e_eq_zero (h : IsAreaNERModel P x β σuSq σeSq u e y) (i : U) :
    cov[u, e i; P] = 0 :=
  (h.indepFun_u_e i).covariance_eq_zero h.u_memLp (h.e_memLp i)

/-- `cov[e i, e j; P] = 0` for `i ≠ j`. -/
theorem cov_e_e_eq_zero (h : IsAreaNERModel P x β σuSq σeSq u e y) {i j : U} (hij : i ≠ j) :
    cov[e i, e j; P] = 0 :=
  (h.indepFun_e_e hij).covariance_eq_zero (h.e_memLp i) (h.e_memLp j)

/-- `Var[y i; P] = σ_u^2 + σ_e^2`. -/
theorem y_variance_eq (h : IsAreaNERModel P x β σuSq σeSq u e y) (i : U) :
    Var[y i; P] = σuSq + σeSq := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hy : y i = fun ω ↦ x i ⬝ᵥ β + (u + e i) ω := by ext ω; simp [h.model_eq i ω]; ring
  rw [hy, variance_const_add (h.u_memLp.add (h.e_memLp i)).aestronglyMeasurable,
    variance_add h.u_memLp (h.e_memLp i), h.u_variance_eq, h.cov_u_e_eq_zero,
    h.e_variance_eq, mul_zero, add_zero]

/-- `cov[y i, y j; P] = σ_u^2` for `i ≠ j`. -/
theorem y_covariance_eq (h : IsAreaNERModel P x β σuSq σeSq u e y) {i j : U} (hij : i ≠ j) :
    cov[y i, y j; P] = σuSq := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hyi : y i = fun ω ↦ x i ⬝ᵥ β + (u + e i) ω := by ext ω; simp [h.model_eq i ω]; ring
  have hyj : y j = fun ω ↦ x j ⬝ᵥ β + (u + e j) ω := by ext ω; simp [h.model_eq j ω]; ring
  rw [hyi, hyj, covariance_const_add_left (h.u_integrable.add (h.e_integrable i)),
    covariance_const_add_right (h.u_integrable.add (h.e_integrable j)),
    covariance_add_left h.u_memLp (h.e_memLp i) (h.u_memLp.add (h.e_memLp j)),
    covariance_add_right h.u_memLp h.u_memLp (h.e_memLp j),
    covariance_add_right (h.e_memLp i) h.u_memLp (h.e_memLp j),
    covariance_self h.u_memLp.aemeasurable, h.u_variance_eq, h.cov_u_e_eq_zero j,
    covariance_comm (e i) u, h.cov_u_e_eq_zero i, h.cov_e_e_eq_zero hij]
  ring

/-- Sample-mean residual identity `ȳ_s - x̄_s^t β = u + ē_s`. -/
theorem sampleMean_sub_dotProduct (h : IsAreaNERModel P x β σuSq σeSq u e y)
    {s : Finset U} (hs : s.Nonempty) (ω : Ω) :
    sampleMean s (fun i ↦ y i ω) - sampleCovariateMean s x ⬝ᵥ β =
      u ω + sampleMean s (fun i ↦ e i ω) := by
  rw [sampleCovariateMean_dotProduct]
  have hy : (fun i ↦ y i ω) = (fun i ↦ x i ⬝ᵥ β) + (fun _ ↦ u ω) + (fun i ↦ e i ω) := by
    ext i; exact h.model_eq i ω
  rw [hy, sampleMean_add, sampleMean_add, sampleMean_const hs]; ring

/-- Area-mean residual identity `Ȳ_d - X̄_d^t β = u + Ē_d`. -/
theorem areaMean_sub_dotProduct [Fintype U] [Nonempty U]
    (h : IsAreaNERModel P x β σuSq σeSq u e y) (ω : Ω) :
    areaMean (fun i ↦ y i ω) - areaCovariateMean x ⬝ᵥ β =
      u ω + areaMean (fun i ↦ e i ω) := by
  rw [areaCovariateMean_dotProduct]
  have hy : (fun i ↦ y i ω) = (fun i ↦ x i ⬝ᵥ β) + (fun _ ↦ u ω) + (fun i ↦ e i ω) := by
    ext i; exact h.model_eq i ω
  rw [hy, areaMean_add, areaMean_add, areaMean_const]; ring

/-- Conditional distribution of `y i` given `u` is almost surely
`nerKernel β σeSq.toNNReal (x i)`. -/
theorem condDistrib_y_ae_eq_nerKernel (h : IsAreaNERModel P x β σuSq σeSq u e y)
    (hu : Measurable u) (he : ∀ i, Measurable (e i)) (i : U) :
    have : IsProbabilityMeasure P := h.isProbabilityMeasure
    condDistrib (y i) u P =ᵐ[gaussianReal 0 σuSq.toNNReal] nerKernel β σeSq.toNNReal (x i) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  let μu : Measure ℝ := gaussianReal 0 σuSq.toNNReal
  let μe : Measure ℝ := gaussianReal 0 σeSq.toNNReal
  let κ := nerKernel β σeSq.toNNReal (x i)
  have : IsMarkovKernel κ := isMarkovKernel_nerKernel β σeSq.toNNReal (x i)
  have hy_meas : Measurable (y i) := by
    have hy : y i = fun ω ↦ x i ⬝ᵥ β + u ω + e i ω := funext (h.model_eq i)
    rw [hy]; fun_prop
  have hcomp : P.map (fun ω ↦ (u ω, y i ω)) = (P.map u) ⊗ₘ κ := by
    let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, x i ⬝ᵥ β + q.1 + q.2)
    have hφ : Measurable φ := by fun_prop
    have hmap_ue : P.map (fun ω ↦ (u ω, e i ω)) = μu.prod μe := by
      rw [(h.indepFun_u_e i).map_prod_eq_prod_map_map hu.aemeasurable (he i).aemeasurable,
        h.u_law.map_eq, (h.e_law i).map_eq]
    have hcomp_eq : (fun ω ↦ (u ω, y i ω)) = φ ∘ (fun ω ↦ (u ω, e i ω)) := by
      ext ω <;> simp [φ, h.model_eq i ω]
    rw [hcomp_eq, ← Measure.map_map hφ (hu.prodMk (he i)), hmap_ue, h.u_law.map_eq]
    ext s hs
    rw [Measure.map_apply hφ hs, Measure.prod_apply (hs.preimage hφ), Measure.compProd_apply hs]
    congr with u₀
    have hmap_e : μe.map (fun e₀ ↦ (x i ⬝ᵥ β + u₀) + e₀) = κ u₀ := by
      dsimp only [κ, μe]; rw [nerKernel_apply, gaussianReal_map_const_add, zero_add]
    rw [← hmap_e, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    rfl
  rw [← h.u_law.map_eq]
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hu hy_meas hcomp

end IsAreaNERModel

/-- Multi-area Nested Error Linear Regression (NER) model:
`y_{di} = x_{di}^t β + u_d + e_{di}` across areas `d : Δ` with all `u_d ~ N(0, σ_u^2)` and
`e_{di} ~ N(0, σ_e^2)` mutually independent. -/
structure IsNERModel {Ω Δ : Type*} {U : Δ → Type*} [MeasurableSpace Ω] {p : ℕ}
    (P : Measure Ω) (x : (d : Δ) → U d → Fin p → ℝ) (β : Fin p → ℝ) (σuSq σeSq : ℝ)
    (u : Δ → Ω → ℝ) (e y : (d : Δ) → U d → Ω → ℝ) : Prop where
  σu_pos : 0 < σuSq
  σe_pos : 0 < σeSq
  model_eq : ∀ d i ω, y d i ω = x d i ⬝ᵥ β + u d ω + e d i ω
  u_law : ∀ d, HasLaw (u d) (gaussianReal 0 σuSq.toNNReal) P
  e_law : ∀ d i, HasLaw (e d i) (gaussianReal 0 σeSq.toNNReal) P
  indep_all : iIndepFun
    (fun idx : (d : Δ) × Option (U d) ↦ Option.elim idx.2 (u idx.1) (e idx.1)) P

namespace IsNERModel

variable {Ω Δ : Type*} {U : Δ → Type*} [MeasurableSpace Ω] {p : ℕ} {P : Measure Ω}
  {x : (d : Δ) → U d → Fin p → ℝ} {β : Fin p → ℝ} {σuSq σeSq : ℝ}
  {u : Δ → Ω → ℝ} {e y : (d : Δ) → U d → Ω → ℝ}

/-- Projecting a multi-area NER model onto area `d` yields an `IsAreaNERModel`. -/
theorem toArea (h : IsNERModel P x β σuSq σeSq u e y) (d : Δ) :
    IsAreaNERModel P (x d) β σuSq σeSq (u d) (e d) (y d) where
  σu_pos := h.σu_pos
  σe_pos := h.σe_pos
  model_eq := h.model_eq d
  u_law := h.u_law d
  e_law := h.e_law d
  indep_ue := by
    classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let g : Option (U d) → (d' : Δ) × Option (U d') := fun o ↦ ⟨d, o⟩
    have hinj : Function.Injective g := fun _ _ ho ↦ by cases ho; rfl
    let sets' : (idx : (d' : Δ) × Option (U d')) → Set ℝ :=
      fun idx ↦ if h' : idx.1 = d then sets (h' ▸ idx.2) else Set.univ
    have hmeas' : ∀ idx ∈ S.image g, MeasurableSet (sets' idx) := by
      rintro idx hidx
      rcases Finset.mem_image.mp hidx with ⟨o, ho, rfl⟩
      dsimp only [g, sets']
      split_ifs
      · exact hsets o ho
      · exact MeasurableSet.univ
    have hpre : (⋂ o ∈ S, (Option.elim o (u d) (e d)) ⁻¹' sets o) =
        ⋂ idx ∈ S.image g, (fun idx ω ↦ Option.elim idx.2 (u idx.1) (e idx.1) ω) idx ⁻¹'
          sets' idx := by
      ext ω; simp [g, sets']
    rw [hpre, h.indep_all.measure_inter_preimage_eq_mul (S.image g) hmeas',
      Finset.prod_image (fun a _ b _ hab ↦ hinj hab)]
    refine Finset.prod_congr rfl fun o _ ↦ ?_; simp [g, sets']

/-- The area random effects `u_d` are mutually independent across areas. -/
theorem u_indep (h : IsNERModel P x β σuSq σeSq u e y) : iIndepFun u P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let g : Δ → (d : Δ) × Option (U d) := fun d ↦ ⟨d, none⟩
  have hinj : Function.Injective g := fun _ _ hd ↦ by cases hd; rfl
  let sets' : (idx : (d : Δ) × Option (U d)) → Set ℝ := fun idx ↦ sets idx.1
  have hmeas' : ∀ idx ∈ S.image g, MeasurableSet (sets' idx) := by
    rintro idx hidx; rcases Finset.mem_image.mp hidx with ⟨d, hd, rfl⟩; exact hsets d hd
  have hpre : (⋂ d ∈ S, u d ⁻¹' sets d) =
      ⋂ idx ∈ S.image g, (fun idx ω ↦ Option.elim idx.2 (u idx.1) (e idx.1) ω) idx ⁻¹'
        sets' idx := by
    ext ω; simp [g, sets']
  rw [hpre, h.indep_all.measure_inter_preimage_eq_mul (S.image g) hmeas',
    Finset.prod_image (fun a _ b _ hab ↦ hinj hab)]
  rfl

end IsNERModel

/-- Canonical Gaussian product probability measure on `ℝ × (Fin N → ℝ)` for an area NER model
with variances `σuSq` and `σeSq`. -/
noncomputable def nerProductMeasure (N : ℕ) (σuSq σeSq : ℝ) : Measure (ℝ × (Fin N → ℝ)) :=
  (gaussianReal 0 σuSq.toNNReal).prod
    (Measure.pi fun _ : Fin N ↦ gaussianReal 0 σeSq.toNNReal)

/-- Definitional unfolding of `nerProductMeasure`. -/
theorem nerProductMeasure_def (N : ℕ) (σuSq σeSq : ℝ) :
    nerProductMeasure N σuSq σeSq =
      (gaussianReal 0 σuSq.toNNReal).prod
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 σeSq.toNNReal) := by rfl

/-- `nerProductMeasure N σuSq σeSq` is a probability measure. -/
theorem isProbabilityMeasure_nerProductMeasure (N : ℕ) (σuSq σeSq : ℝ) :
    IsProbabilityMeasure (nerProductMeasure N σuSq σeSq) := by
  rw [nerProductMeasure_def]; infer_instance

/-- **Joint non-vacuity witness**: for any `N : ℕ`, `p : ℕ`, covariates `x`, coefficients `β`,
and `σuSq > 0`, `σeSq > 0`, the concrete product measure `nerProductMeasure N σuSq σeSq` on
`ℝ × (Fin N → ℝ)` satisfies `IsAreaNERModel`. -/
theorem isAreaNERModel_nerProductMeasure {N p : ℕ} (x : Fin N → Fin p → ℝ) (β : Fin p → ℝ)
    {σuSq σeSq : ℝ} (hσu : 0 < σuSq) (hσe : 0 < σeSq) :
    IsAreaNERModel (nerProductMeasure N σuSq σeSq) x β σuSq σeSq
      (fun ω ↦ ω.1) (fun i ω ↦ ω.2 i) (fun i ω ↦ x i ⬝ᵥ β + ω.1 + ω.2 i) := by
  have : IsProbabilityMeasure (nerProductMeasure N σuSq σeSq) :=
    isProbabilityMeasure_nerProductMeasure N σuSq σeSq
  let μu : Measure ℝ := gaussianReal 0 σuSq.toNNReal
  let μe : Measure ℝ := gaussianReal 0 σeSq.toNNReal
  refine
    { σu_pos := hσu
      σe_pos := hσe
      model_eq := fun _ _ ↦ rfl
      u_law := (measurePreserving_fst (μ := μu) (ν := Measure.pi fun _ : Fin N ↦ μe)).hasLaw
      e_law := fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ μe) i).comp_hasLaw
        (measurePreserving_snd (μ := μu) (ν := Measure.pi fun _ : Fin N ↦ μe)).hasLaw
      indep_ue := ?_ }
  let g : Option (Fin N) → ℝ × (Fin N → ℝ) → ℝ :=
    fun idx ↦ Option.elim idx (fun ω ↦ ω.1) (fun i ω ↦ ω.2 i)
  have hg_meas : ∀ idx : Option (Fin N), Measurable (g idx) := by
    intro idx; cases idx with
    | none => exact measurable_fst
    | some i => exact (measurable_pi_apply i).comp measurable_snd
  change iIndepFun g (nerProductMeasure N σuSq σeSq)
  rw [iIndepFun_iff_map_fun_eq_pi_map fun idx ↦ (hg_meas idx).aemeasurable]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : (fun ω idx ↦ g idx ω) ⁻¹' Set.univ.pi s =
      (s none) ×ˢ Set.univ.pi (fun i : Fin N ↦ s (some i)) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, g]
    exact ⟨fun hω ↦ ⟨hω none, fun i ↦ hω (some i)⟩,
      fun ⟨h1, h2⟩ idx ↦ Option.recOn idx h1 h2⟩
  have hnone : (nerProductMeasure N σuSq σeSq).map (g none) = μu :=
    (measurePreserving_fst (μ := μu) (ν := Measure.pi fun _ : Fin N ↦ μe)).map_eq
  have hsome : ∀ i : Fin N, (nerProductMeasure N σuSq σeSq).map (g (some i)) = μe := fun i ↦
    ((measurePreserving_eval (fun _ : Fin N ↦ μe) i).comp
      (measurePreserving_snd (μ := μu) (ν := Measure.pi fun _ : Fin N ↦ μe))).map_eq
  rw [Measure.map_apply (measurable_pi_iff.mpr hg_meas) (MeasurableSet.univ_pi hs), hpre,
    Fintype.prod_option, hnone]
  simp_rw [hsome]
  rw [nerProductMeasure_def, Measure.prod_prod, Measure.pi_pi]

end Models

/-! ### 3. Additive indicators and FGT poverty indicators -/

section Indicators

/-- General additive area indicator `δ_d = N_d⁻¹ ∑_{i=1}^{N_d} h(y_{di})`. -/
noncomputable def areaAdditiveIndicator {U : Type*} [Fintype U]
    (h : ℝ → ℝ) (y : U → ℝ) : ℝ :=
  areaMean (fun i ↦ h (y i))

/-- Definitional unfolding of `areaAdditiveIndicator`. -/
theorem areaAdditiveIndicator_def {U : Type*} [Fintype U] (h : ℝ → ℝ) (y : U → ℝ) :
    areaAdditiveIndicator h y = areaMean (fun i ↦ h (y i)) := by rfl

/-- Explicit inverse-cardinality sum formula for `areaAdditiveIndicator`. -/
theorem areaAdditiveIndicator_eq_inv_mul_sum {U : Type*} [Fintype U] (h : ℝ → ℝ) (y : U → ℝ) :
    areaAdditiveIndicator h y = (Fintype.card U : ℝ)⁻¹ * ∑ i : U, h (y i) :=
  areaMean_eq_inv_mul_sum (fun i ↦ h (y i))

/-- For `h = id`, `areaAdditiveIndicator id y` is `areaMean y`. -/
@[simp, grind =]
theorem areaAdditiveIndicator_id {U : Type*} [Fintype U] (y : U → ℝ) :
    areaAdditiveIndicator id y = areaMean y := by rfl

/-- Unit-level Foster–Greer–Thorbecke (FGT) contribution `((z - zVal) / z)^α * I(zVal < z)`. -/
noncomputable def fgtUnit (z α zVal : ℝ) : ℝ :=
  if zVal < z then ((z - zVal) / z) ^ α else 0

/-- Definitional unfolding of `fgtUnit`. -/
theorem fgtUnit_def (z α zVal : ℝ) :
    fgtUnit z α zVal = if zVal < z then ((z - zVal) / z) ^ α else 0 := by rfl

/-- Value of `fgtUnit` below the poverty line `z`. -/
theorem fgtUnit_of_lt {z α zVal : ℝ} (h : zVal < z) :
    fgtUnit z α zVal = ((z - zVal) / z) ^ α :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- `fgtUnit` vanishes at or above the poverty line `z`. -/
theorem fgtUnit_of_le {z α zVal : ℝ} (h : z ≤ zVal) : fgtUnit z α zVal = 0 :=
  ite_eq_right_iff.mpr fun hlt ↦ absurd hlt h.not_gt

/-- At `α = 0`, `fgtUnit z 0 zVal` is the poverty-incidence indicator `I(zVal < z)`. -/
@[simp, grind =]
theorem fgtUnit_zero_alpha (z zVal : ℝ) :
    fgtUnit z 0 zVal = if zVal < z then 1 else 0 := by simp [fgtUnit_def]

/-- At `α = 1`, `fgtUnit z 1 zVal` is the relative poverty gap `(z - zVal) / z` when `zVal < z`. -/
@[simp, grind =]
theorem fgtUnit_one_alpha (z zVal : ℝ) :
    fgtUnit z 1 zVal = if zVal < z then (z - zVal) / z else 0 := by simp [fgtUnit_def]

/-- Nonnegativity of `fgtUnit` for positive poverty line `z > 0`. -/
theorem fgtUnit_nonneg {z : ℝ} (hz : 0 < z) (α zVal : ℝ) : 0 ≤ fgtUnit z α zVal := by
  rw [fgtUnit_def]
  split_ifs with h
  · exact Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr h.le) hz.le) α
  · exact le_rfl

/-- `fgtUnit z 0 zVal ≤ 1`. -/
theorem fgtUnit_zero_alpha_le_one (z zVal : ℝ) : fgtUnit z 0 zVal ≤ 1 := by
  rw [fgtUnit_zero_alpha]; split_ifs <;> norm_num

/-- Measurability of `fgtUnit z α`. -/
theorem measurable_fgtUnit (z α : ℝ) : Measurable (fgtUnit z α) := by
  unfold fgtUnit
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ measurable_const
  fun_prop

/-- Area FGT poverty indicator `F_{α,d}`. -/
noncomputable def fgtIndicator {U : Type*} [Fintype U] (z α : ℝ) (zVals : U → ℝ) : ℝ :=
  areaAdditiveIndicator (fgtUnit z α) zVals

/-- Definitional unfolding of `fgtIndicator`. -/
theorem fgtIndicator_def {U : Type*} [Fintype U] (z α : ℝ) (zVals : U → ℝ) :
    fgtIndicator z α zVals = areaAdditiveIndicator (fgtUnit z α) zVals := by rfl

/-- Nonnegativity of `fgtIndicator` for positive poverty line `z > 0`. -/
theorem fgtIndicator_nonneg {U : Type*} [Fintype U] {z : ℝ} (hz : 0 < z)
    (α : ℝ) (zVals : U → ℝ) : 0 ≤ fgtIndicator z α zVals := by
  rw [fgtIndicator_def, areaAdditiveIndicator_eq_inv_mul_sum]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ fgtUnit_nonneg hz α (zVals i))

/-- Area poverty rate `F_{0,d}` (`α = 0`). -/
noncomputable def fgtPovertyRate {U : Type*} [Fintype U] (z : ℝ) (zVals : U → ℝ) : ℝ :=
  fgtIndicator z 0 zVals

/-- Definitional unfolding of `fgtPovertyRate`. -/
theorem fgtPovertyRate_def {U : Type*} [Fintype U] (z : ℝ) (zVals : U → ℝ) :
    fgtPovertyRate z zVals = fgtIndicator z 0 zVals := by rfl

/-- Poverty rate equals the fraction of area units strictly below `z`. -/
theorem fgtPovertyRate_eq_card_filter_div {U : Type*} [Fintype U] (z : ℝ) (zVals : U → ℝ) :
    fgtPovertyRate z zVals =
      ((@Finset.filter U (fun i ↦ zVals i < z) (Classical.decPred _) Finset.univ).card : ℝ) /
        (Fintype.card U : ℝ) := by
  classical
  rw [fgtPovertyRate_def, fgtIndicator_def, areaAdditiveIndicator_eq_inv_mul_sum]
  simp only [fgtUnit_zero_alpha, Finset.sum_boole, div_eq_inv_mul]

/-- Nonnegativity of `fgtPovertyRate`. -/
theorem fgtPovertyRate_nonneg {U : Type*} [Fintype U] {z : ℝ} (hz : 0 < z) (zVals : U → ℝ) :
    0 ≤ fgtPovertyRate z zVals :=
  fgtIndicator_nonneg hz 0 zVals

/-- `fgtPovertyRate ≤ 1`. -/
theorem fgtPovertyRate_le_one {U : Type*} [Fintype U] (z : ℝ) (zVals : U → ℝ) :
    fgtPovertyRate z zVals ≤ 1 := by
  rw [fgtPovertyRate_def, fgtIndicator_def, areaAdditiveIndicator_eq_inv_mul_sum]
  rcases Nat.eq_zero_or_pos (Fintype.card U) with h0 | hpos
  · simp [h0]
  · calc (Fintype.card U : ℝ)⁻¹ * ∑ i : U, fgtUnit z 0 (zVals i)
        ≤ (Fintype.card U : ℝ)⁻¹ * ∑ _i : U, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ fgtUnit_zero_alpha_le_one z _)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 1 := by
          have hne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
          simp [inv_mul_cancel₀ hne]

/-- Area poverty gap `F_{1,d}` (`α = 1`). -/
noncomputable def fgtPovertyGap {U : Type*} [Fintype U] (z : ℝ) (zVals : U → ℝ) : ℝ :=
  fgtIndicator z 1 zVals

/-- Definitional unfolding of `fgtPovertyGap`. -/
theorem fgtPovertyGap_def {U : Type*} [Fintype U] (z : ℝ) (zVals : U → ℝ) :
    fgtPovertyGap z zVals = fgtIndicator z 1 zVals := by rfl

/-- Explicit sum representation of `fgtPovertyGap`. -/
theorem fgtPovertyGap_eq {U : Type*} [Fintype U] (z : ℝ) (zVals : U → ℝ) :
    fgtPovertyGap z zVals =
      (Fintype.card U : ℝ)⁻¹ * ∑ i : U, (if zVals i < z then (z - zVals i) / z else 0) := by
  rw [fgtPovertyGap_def, fgtIndicator_def, areaAdditiveIndicator_eq_inv_mul_sum]
  simp only [fgtUnit_one_alpha]

/-- Nonnegativity of `fgtPovertyGap` for `z > 0`. -/
theorem fgtPovertyGap_nonneg {U : Type*} [Fintype U] {z : ℝ} (hz : 0 < z) (zVals : U → ℝ) :
    0 ≤ fgtPovertyGap z zVals :=
  fgtIndicator_nonneg hz 1 zVals

/-- Transformed-scale FGT unit contribution `((z - g⁻¹(y)) / z)^α * I(y < g(z))`. -/
noncomputable def fgtTransformedUnit (z α : ℝ) (g gInv : ℝ → ℝ) (yVal : ℝ) : ℝ :=
  if yVal < g z then ((z - gInv yVal) / z) ^ α else 0

/-- Definitional unfolding of `fgtTransformedUnit`. -/
theorem fgtTransformedUnit_def (z α : ℝ) (g gInv : ℝ → ℝ) (yVal : ℝ) :
    fgtTransformedUnit z α g gInv yVal =
      if yVal < g z then ((z - gInv yVal) / z) ^ α else 0 := by rfl

/-- Compatibility of `fgtTransformedUnit` with `fgtUnit` under strictly increasing `g`. -/
theorem fgtTransformedUnit_comp (z α : ℝ) {g gInv : ℝ → ℝ}
    (hg : StrictMono g) (hinv : ∀ v, gInv (g v) = v) (zVal : ℝ) :
    fgtTransformedUnit z α g gInv (g zVal) = fgtUnit z α zVal := by
  simp only [fgtTransformedUnit_def, fgtUnit_def, hg.lt_iff_lt, hinv]

/-- `fgtIndicator` equals `areaAdditiveIndicator (fgtTransformedUnit ...)` on `g ∘ zVals`. -/
theorem fgtIndicator_eq_areaAdditiveIndicator_transformed {U : Type*} [Fintype U]
    (z α : ℝ) {g gInv : ℝ → ℝ} (hg : StrictMono g) (hinv : ∀ v, gInv (g v) = v)
    (zVals : U → ℝ) :
    areaAdditiveIndicator (fgtTransformedUnit z α g gInv) (g ∘ zVals) =
      fgtIndicator z α zVals := by
  rw [fgtIndicator_def, areaAdditiveIndicator_def, areaAdditiveIndicator_def]
  congr 1; ext i; exact fgtTransformedUnit_comp z α hg hinv (zVals i)

/-- Measurability of `fgtTransformedUnit z α g gInv` whenever `gInv` is measurable. -/
theorem measurable_fgtTransformedUnit (z α : ℝ) (g : ℝ → ℝ) {gInv : ℝ → ℝ}
    (hgInv : Measurable gInv) :
    Measurable (fgtTransformedUnit z α g gInv) := by
  unfold fgtTransformedUnit
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ measurable_const
  fun_prop

end Indicators

/-! ### 4. Best, Empirical Best, Census Best, and Survey Best predictors -/

section Predictors

/-- σ-algebra generated by the observed sample responses `{y_i : i ∈ s}`. -/
@[instance_reducible]
def sampleObsSigma {Ω U : Type*} (s : Finset U) (y : U → Ω → ℝ) : MeasurableSpace Ω :=
  ⨆ i : s, MeasurableSpace.comap (y i.1) inferInstance

/-- `sampleObsSigma s y` is a sub-σ-algebra of the ambient measurable space. -/
theorem sampleObsSigma_le {Ω U : Type*} {m₀ : MeasurableSpace Ω}
    {s : Finset U} {y : U → Ω → ℝ} (hy : ∀ i ∈ s, Measurable (y i)) :
    sampleObsSigma s y ≤ m₀ :=
  iSup_le fun i ↦ (hy i.1 i.2).comap_le

/-- Composition `ω ↦ h (y i ω)` is `sampleObsSigma s y`-measurable for `i ∈ s`. -/
theorem measurable_comp_sampleObsSigma {Ω U : Type*} {s : Finset U} {y : U → Ω → ℝ}
    {h : ℝ → ℝ} (hh : Measurable h) {i : U} (hi : i ∈ s) :
    Measurable[sampleObsSigma s y] (fun ω ↦ h (y i ω)) :=
  hh.comp (Measurable.of_comap_le (le_iSup (fun j : s ↦ MeasurableSpace.comap (y j.1) inferInstance)
    ⟨i, hi⟩))

/-- Measure-theoretic unit best predictor `δ̃_{di}^B = E[h(y_{di}) | m_s]`. -/
noncomputable def unitBestPred {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) (m_s : MeasurableSpace Ω) (h : ℝ → ℝ) (y_i : Ω → ℝ) : Ω → ℝ :=
  P[fun ω ↦ h (y_i ω) | m_s]

/-- Definitional unfolding of `unitBestPred`. -/
theorem unitBestPred_def {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) (m_s : MeasurableSpace Ω) (h : ℝ → ℝ) (y_i : Ω → ℝ) :
    unitBestPred P m_s h y_i = P[fun ω ↦ h (y_i ω) | m_s] := by rfl

/-- `unitBestPred P m_s h y_i` is `m_s`-strongly measurable. -/
theorem stronglyMeasurable_unitBestPred {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) (m_s : MeasurableSpace Ω) (h : ℝ → ℝ) (y_i : Ω → ℝ) :
    StronglyMeasurable[m_s] (unitBestPred P m_s h y_i) :=
  stronglyMeasurable_condExp

/-- `unitBestPred P m_s h y_i` belongs to `L²(P)` whenever `h ∘ y_i ∈ L²(P)`. -/
theorem memLp_unitBestPred {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {m_s : MeasurableSpace Ω} {h : ℝ → ℝ} {y_i : Ω → ℝ}
    (hy : MemLp (fun ω ↦ h (y_i ω)) 2 P) :
    MemLp (unitBestPred P m_s h y_i) 2 P :=
  hy.condExp one_le_two

/-- Measure-theoretic Best Predictor of `δ_d`:
`δ̃_d^B = N_d⁻¹ (∑_{i ∈ s_d} h(y_{di}) + ∑_{i ∈ c_d} unitBestPred P m_s h (y_{di}))`. -/
noncomputable def bestPredictor {Ω U : Type*} [Fintype U] [DecidableEq U]
    {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω) (m_s : MeasurableSpace Ω)
    (s : Finset U) (h : ℝ → ℝ) (y : U → Ω → ℝ) (ω : Ω) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ *
    (∑ i ∈ s, h (y i ω) + ∑ i ∈ sampleComplement s, unitBestPred P m_s h (y i) ω)

/-- Definitional unfolding of `bestPredictor`. -/
theorem bestPredictor_def {Ω U : Type*} [Fintype U] [DecidableEq U]
    {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω) (m_s : MeasurableSpace Ω)
    (s : Finset U) (h : ℝ → ℝ) (y : U → Ω → ℝ) (ω : Ω) :
    bestPredictor P m_s s h y ω =
      (Fintype.card U : ℝ)⁻¹ *
        (∑ i ∈ s, h (y i ω) +
          ∑ i ∈ sampleComplement s, unitBestPred P m_s h (y i) ω) := by rfl

/-- When `s = univ`, `bestPredictor` equals `δ_d`. -/
theorem bestPredictor_univ {Ω U : Type*} [Fintype U] [DecidableEq U]
    {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω) (m_s : MeasurableSpace Ω)
    (h : ℝ → ℝ) (y : U → Ω → ℝ) (ω : Ω) :
    bestPredictor P m_s Finset.univ h y ω = areaAdditiveIndicator h (fun i ↦ y i ω) := by
  rw [bestPredictor_def, sampleComplement_def, Finset.sdiff_self, Finset.sum_empty, add_zero,
    areaAdditiveIndicator_eq_inv_mul_sum]

/-- When `s = ∅`, `bestPredictor` equals the area mean of unit best predictors. -/
theorem bestPredictor_empty {Ω U : Type*} [Fintype U] [DecidableEq U]
    {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω) (m_s : MeasurableSpace Ω)
    (h : ℝ → ℝ) (y : U → Ω → ℝ) (ω : Ω) :
    bestPredictor P m_s ∅ h y ω = areaMean (fun i ↦ unitBestPred P m_s h (y i) ω) := by
  rw [bestPredictor_def, Finset.sum_empty, zero_add, sampleComplement_def, Finset.sdiff_empty,
    areaMean_eq_inv_mul_sum]

/-- **Conditional-expectation identity for the Best Predictor**:
`bestPredictor` agrees `P`-a.e. with `E[δ_d | m_s]`. -/
theorem bestPredictor_ae_eq_condExp {Ω U : Type*} [Fintype U] [DecidableEq U]
    {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsFiniteMeasure P]
    {m_s : MeasurableSpace Ω} (hm : m_s ≤ m₀) {s : Finset U} {h : ℝ → ℝ} {y : U → Ω → ℝ}
    (hs_meas : ∀ i ∈ s, AEStronglyMeasurable[m_s] (fun ω ↦ h (y i ω)) P)
    (hy_int : ∀ i : U, Integrable (fun ω ↦ h (y i ω)) P) :
    bestPredictor P m_s s h y =ᵐ[P] P[fun ω ↦ areaAdditiveIndicator h (fun i ↦ y i ω) | m_s] := by
  have htarget : (fun ω ↦ areaAdditiveIndicator h (fun i ↦ y i ω)) =
      (Fintype.card U : ℝ)⁻¹ •
        ((∑ i ∈ s, fun ω ↦ h (y i ω)) + ∑ i ∈ sampleComplement s, fun ω ↦ h (y i ω)) := by
    ext ω
    simp only [areaAdditiveIndicator_eq_inv_mul_sum, Pi.smul_apply, Pi.add_apply,
      Finset.sum_apply, smul_eq_mul]
    rw [sum_sample_add_complement s (fun i ↦ h (y i ω))]
  have hce_s : P[∑ i ∈ s, fun ω ↦ h (y i ω) | m_s] =ᵐ[P] ∑ i ∈ s, fun ω ↦ h (y i ω) := by
    refine (condExp_finsetSum (fun i _ ↦ hy_int i) m_s).trans ?_
    have hpt : ∀ i ∈ (s : Set U), P[fun ω ↦ h (y i ω) | m_s] =ᵐ[P] fun ω ↦ h (y i ω) :=
      fun i hi ↦ condExp_of_aestronglyMeasurable' hm (hs_meas i hi) (hy_int i)
    filter_upwards [(ae_ball_iff (Finset.countable_toSet s)).mpr hpt] with ω hω
    simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun i hi ↦ hω i hi
  have hce_c : P[∑ i ∈ sampleComplement s, fun ω ↦ h (y i ω) | m_s] =ᵐ[P]
      ∑ i ∈ sampleComplement s, unitBestPred P m_s h (y i) :=
    condExp_finsetSum (fun i _ ↦ hy_int i) m_s
  rw [htarget]
  have hce := (condExp_smul (Fintype.card U : ℝ)⁻¹ _ m_s).trans
    ((condExp_add (integrable_finsetSum' s fun i _ ↦ hy_int i)
      (integrable_finsetSum' (sampleComplement s) fun i _ ↦ hy_int i) m_s).const_smul _)
  filter_upwards [hce, hce_s, hce_c] with ω hω hωs hωc
  rw [hω, Pi.smul_apply, Pi.add_apply, hωs, hωc, bestPredictor_def]
  simp only [Finset.sum_apply, smul_eq_mul, unitBestPred_def]

private lemma bestPredictor_mse_setup {Ω U : Type*} [Fintype U] [DecidableEq U]
    {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsFiniteMeasure P]
    {m_s : MeasurableSpace Ω} (hm : m_s ≤ m₀) {s : Finset U} {h : ℝ → ℝ} {y : U → Ω → ℝ}
    (hs_meas : ∀ i ∈ s, AEStronglyMeasurable[m_s] (fun ω ↦ h (y i ω)) P)
    (hy_mem : ∀ i : U, MemLp (fun ω ↦ h (y i ω)) 2 P) (Z : Ω → ℝ) :
    MemLp (fun ω ↦ areaAdditiveIndicator h (fun i ↦ y i ω)) 2 P ∧
      bestPredictor P m_s s h y =ᵐ[P]
        P[fun ω ↦ areaAdditiveIndicator h (fun i ↦ y i ω) | m_s] ∧
      (∫ ω, (bestPredictor P m_s s h y ω - areaAdditiveIndicator h (fun i ↦ y i ω)) ^ 2 ∂P =
        ∫ ω, (areaAdditiveIndicator h (fun i ↦ y i ω) -
          P[fun ω' ↦ areaAdditiveIndicator h (fun i ↦ y i ω') | m_s] ω) ^ 2 ∂P) ∧
      (∫ ω, (Z ω - areaAdditiveIndicator h (fun i ↦ y i ω)) ^ 2 ∂P =
        ∫ ω, (areaAdditiveIndicator h (fun i ↦ y i ω) - Z ω) ^ 2 ∂P) := by
  have hy_int : ∀ i : U, Integrable (fun ω ↦ h (y i ω)) P :=
    fun i ↦ (hy_mem i).integrable one_le_two
  have hδ_mem : MemLp (fun ω ↦ areaAdditiveIndicator h (fun i ↦ y i ω)) 2 P := by
    have hfun : (fun ω ↦ areaAdditiveIndicator h (fun i ↦ y i ω)) =
        (Fintype.card U : ℝ)⁻¹ • ∑ i : U, fun ω ↦ h (y i ω) := by
      ext ω; simp [areaAdditiveIndicator_eq_inv_mul_sum]
    rw [hfun]; exact (memLp_finsetSum' Finset.univ fun i _ ↦ hy_mem i).const_smul _
  have hae := bestPredictor_ae_eq_condExp hm hs_meas hy_int
  refine ⟨hδ_mem, hae, ?_, integral_congr_ae (.of_forall fun ω ↦ sub_sq_comm _ _)⟩
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω; rw [hω, sub_sq_comm]

/-- **MSE optimality of the Best Predictor**: `bestPredictor` minimizes the model MSE
`E_y[(δ̃_d - δ_d)^2]` over all `m_s`-measurable `L²(P)` predictors `Z`. -/
theorem bestPredictor_mse_le {Ω U : Type*} [Fintype U] [DecidableEq U]
    {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsFiniteMeasure P]
    {m_s : MeasurableSpace Ω} (hm : m_s ≤ m₀) {s : Finset U} {h : ℝ → ℝ} {y : U → Ω → ℝ}
    (hs_meas : ∀ i ∈ s, AEStronglyMeasurable[m_s] (fun ω ↦ h (y i ω)) P)
    (hy_mem : ∀ i : U, MemLp (fun ω ↦ h (y i ω)) 2 P)
    {Z : Ω → ℝ} (hZm : AEStronglyMeasurable[m_s] Z P) (hZ : MemLp Z 2 P) :
    ∫ ω, (bestPredictor P m_s s h y ω - areaAdditiveIndicator h (fun i ↦ y i ω)) ^ 2 ∂P ≤
      ∫ ω, (Z ω - areaAdditiveIndicator h (fun i ↦ y i ω)) ^ 2 ∂P := by
  obtain ⟨hδ_mem, _, h1, h2⟩ := bestPredictor_mse_setup hm hs_meas hy_mem Z
  rw [h1, h2]
  exact ProbabilityTheory.integral_sub_condExp_sq_le hm hδ_mem hZm hZ

/-- Almost-everywhere uniqueness of the MSE-optimal predictor among `m_s`-measurable `L²(P)`
predictors. -/
theorem bestPredictor_mse_eq_iff {Ω U : Type*} [Fintype U] [DecidableEq U]
    {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsFiniteMeasure P]
    {m_s : MeasurableSpace Ω} (hm : m_s ≤ m₀) {s : Finset U} {h : ℝ → ℝ} {y : U → Ω → ℝ}
    (hs_meas : ∀ i ∈ s, AEStronglyMeasurable[m_s] (fun ω ↦ h (y i ω)) P)
    (hy_mem : ∀ i : U, MemLp (fun ω ↦ h (y i ω)) 2 P)
    {Z : Ω → ℝ} (hZm : AEStronglyMeasurable[m_s] Z P) (hZ : MemLp Z 2 P) :
    ∫ ω, (Z ω - areaAdditiveIndicator h (fun i ↦ y i ω)) ^ 2 ∂P =
      ∫ ω, (bestPredictor P m_s s h y ω -
          areaAdditiveIndicator h (fun i ↦ y i ω)) ^ 2 ∂P ↔
        Z =ᵐ[P] bestPredictor P m_s s h y := by
  obtain ⟨hδ_mem, hae, h1, h2⟩ := bestPredictor_mse_setup hm hs_meas hy_mem Z
  rw [h1, h2, integral_sub_sq_eq_condExp_iff hm hδ_mem hZm hZ]
  exact ⟨fun hZeq ↦ hZeq.trans hae.symm, fun hZeq ↦ hZeq.trans hae⟩

/-- Empirical Best (EB) predictor
`δ̂_d^{EB} = N_d⁻¹ (∑_{i ∈ s_d} δ_{di} + ∑_{i ∈ c_d} δ̂_{di}^{EB})`. -/
noncomputable def empiricalBestPredictor {U : Type*} [Fintype U] [DecidableEq U]
    (s : Finset U) (δ_obs unitEB : U → ℝ) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ * (∑ i ∈ s, δ_obs i + ∑ i ∈ sampleComplement s, unitEB i)

/-- Definitional unfolding of `empiricalBestPredictor`. -/
theorem empiricalBestPredictor_def {U : Type*} [Fintype U] [DecidableEq U]
    (s : Finset U) (δ_obs unitEB : U → ℝ) :
    empiricalBestPredictor s δ_obs unitEB =
      (Fintype.card U : ℝ)⁻¹ * (∑ i ∈ s, δ_obs i + ∑ i ∈ sampleComplement s, unitEB i) := by rfl

/-- Census Best (CB) predictor `δ̃_d^{CB} = N_d⁻¹ ∑_{i=1}^{N_d} δ̃_{di}^B`. -/
noncomputable def censusBestPredictor {U : Type*} [Fintype U] (unitBP : U → ℝ) : ℝ :=
  TauCeti.finiteMean ℝ unitBP

/-- Definitional unfolding of `censusBestPredictor`. -/
theorem censusBestPredictor_def {U : Type*} [Fintype U] (unitBP : U → ℝ) :
    censusBestPredictor unitBP = TauCeti.finiteMean ℝ unitBP := by rfl

/-- `censusBestPredictor` agrees with `areaMean`. -/
theorem censusBestPredictor_eq_areaMean {U : Type*} [Fintype U] (unitBP : U → ℝ) :
    censusBestPredictor unitBP = areaMean unitBP := by rfl

/-- Census Empirical Best (CEB) predictor `δ̂_d^{CEB} = N_d⁻¹ ∑_{i=1}^{N_d} δ̂_{di}^{EB}`. -/
noncomputable def censusEB {U : Type*} [Fintype U] (unitEB : U → ℝ) : ℝ :=
  censusBestPredictor unitEB

/-- Definitional unfolding of `censusEB`. -/
theorem censusEB_def {U : Type*} [Fintype U] (unitEB : U → ℝ) :
    censusEB unitEB = censusBestPredictor unitEB := by rfl

/-- Exact difference between EB and CEB:
`δ̂_d^{EB} - δ̂_d^{CEB} = N_d⁻¹ ∑_{i ∈ s_d} (δ_{di} - δ̂_{di}^{EB})`. -/
theorem empiricalBestPredictor_sub_censusEB {U : Type*} [Fintype U] [DecidableEq U]
    (s : Finset U) (δ_obs unitEB : U → ℝ) :
    empiricalBestPredictor s δ_obs unitEB - censusEB unitEB =
      (Fintype.card U : ℝ)⁻¹ * ∑ i ∈ s, (δ_obs i - unitEB i) := by
  rw [empiricalBestPredictor_def, censusEB_def, censusBestPredictor_eq_areaMean,
    areaMean_eq_inv_mul_sum, ← sum_sample_add_complement s unitEB]
  simp only [Finset.sum_sub_distrib]; ring

/-- Sampling-fraction bound: `|δ̂_d^{EB} - δ̂_d^{CEB}| ≤ (n_d / N_d) * M` when
`|δ_{di} - δ̂_{di}^{EB}| ≤ M` on `s`. -/
theorem abs_empiricalBestPredictor_sub_censusEB_le {U : Type*} [Fintype U] [DecidableEq U]
    (s : Finset U) (δ_obs unitEB : U → ℝ) {M : ℝ} (hM : ∀ i ∈ s, |δ_obs i - unitEB i| ≤ M) :
    |empiricalBestPredictor s δ_obs unitEB - censusEB unitEB| ≤
      ((s.card : ℝ) / (Fintype.card U : ℝ)) * M := by
  rw [empiricalBestPredictor_sub_censusEB, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc |∑ i ∈ s, (δ_obs i - unitEB i)|
      ≤ ∑ i ∈ s, |δ_obs i - unitEB i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, M := Finset.sum_le_sum hM
    _ = (s.card : ℝ) * M := by simp [nsmul_eq_mul]

/-- Outdated-census covariate drift vector `b_{di} = x_{di} - x_{di}^o`. -/
def censusDriftVec {U : Type*} {p : ℕ} (x x_old : U → Fin p → ℝ) (i : U) : Fin p → ℝ :=
  x i - x_old i

/-- Definitional unfolding of `censusDriftVec`. -/
theorem censusDriftVec_def {U : Type*} {p : ℕ} (x x_old : U → Fin p → ℝ) (i : U) :
    censusDriftVec x x_old i = x i - x_old i := by rfl

/-- Coordinatewise formula for `censusDriftVec`. -/
@[simp, grind =]
theorem censusDriftVec_apply {U : Type*} {p : ℕ} (x x_old : U → Fin p → ℝ) (i : U) (j : Fin p) :
    censusDriftVec x x_old i j = x i j - x_old i j := by rfl

/-- Mean drift vector `b̄_d` equals `X̄_d - X̄_d^o`. -/
theorem areaCovariateMean_censusDriftVec {U : Type*} [Fintype U] {p : ℕ}
    (x x_old : U → Fin p → ℝ) :
    areaCovariateMean (censusDriftVec x x_old) =
      areaCovariateMean x - areaCovariateMean x_old := by
  have h : censusDriftVec x x_old = x - x_old := by ext i j; simp [censusDriftVec_apply]
  rw [h, areaCovariateMean_sub]

/-- Outdated-census CB predictor `δ̃_d^{CBo}` evaluated at `x_old`. -/
noncomputable def cboPredictor {U : Type*} [Fintype U] {p : ℕ}
    (unitPred : (Fin p → ℝ) → ℝ) (x_old : U → Fin p → ℝ) : ℝ :=
  censusBestPredictor (fun i ↦ unitPred (x_old i))

/-- Definitional unfolding of `cboPredictor`. -/
theorem cboPredictor_def {U : Type*} [Fintype U] {p : ℕ}
    (unitPred : (Fin p → ℝ) → ℝ) (x_old : U → Fin p → ℝ) :
    cboPredictor unitPred x_old = censusBestPredictor (fun i ↦ unitPred (x_old i)) := by rfl

/-- Total survey weight `w_{d·}' = ∑_{i ∈ s_d'} w_{di}'`. -/
def surveyWeightsTotal {U : Type*} (w : U → ℝ) (s' : Finset U) : ℝ := ∑ i ∈ s', w i

/-- Definitional unfolding of `surveyWeightsTotal`. -/
theorem surveyWeightsTotal_def {U : Type*} (w : U → ℝ) (s' : Finset U) :
    surveyWeightsTotal w s' = ∑ i ∈ s', w i := by rfl

/-- `surveyWeightsTotal` over `∅` is `0`. -/
@[simp, grind =]
theorem surveyWeightsTotal_empty {U : Type*} (w : U → ℝ) :
    surveyWeightsTotal w (∅ : Finset U) = 0 := by simp [surveyWeightsTotal_def]

/-- Survey Best (SB) predictor `δ̃_d^{SB} = (w_{d·}')⁻¹ ∑_{i ∈ s_d'} w_{di}' δ̃_{di}^B`. -/
noncomputable def surveyBestPredictor {U : Type*} (w : U → ℝ) (s' : Finset U)
    (unitBP : U → ℝ) : ℝ :=
  (surveyWeightsTotal w s')⁻¹ * ∑ i ∈ s', w i * unitBP i

/-- Definitional unfolding of `surveyBestPredictor`. -/
theorem surveyBestPredictor_def {U : Type*} (w : U → ℝ) (s' : Finset U) (unitBP : U → ℝ) :
    surveyBestPredictor w s' unitBP =
      (surveyWeightsTotal w s')⁻¹ * ∑ i ∈ s', w i * unitBP i := by rfl

/-- `surveyBestPredictor` vanishes on the zero predictor. -/
@[simp, grind =]
theorem surveyBestPredictor_zero {U : Type*} (w : U → ℝ) (s' : Finset U) :
    surveyBestPredictor w s' 0 = 0 := by simp [surveyBestPredictor_def]

/-- `surveyBestPredictor` vanishes on the empty sample `∅`. -/
@[simp, grind =]
theorem surveyBestPredictor_empty {U : Type*} (w : U → ℝ) (unitBP : U → ℝ) :
    surveyBestPredictor w (∅ : Finset U) unitBP = 0 := by simp [surveyBestPredictor_def]

/-- Additivity of `surveyBestPredictor` in the unit predictor. -/
@[simp, grind =]
theorem surveyBestPredictor_add {U : Type*} (w : U → ℝ) (s' : Finset U)
    (unitBP₁ unitBP₂ : U → ℝ) :
    surveyBestPredictor w s' (unitBP₁ + unitBP₂) =
      surveyBestPredictor w s' unitBP₁ + surveyBestPredictor w s' unitBP₂ := by
  simp only [surveyBestPredictor_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `surveyBestPredictor`. -/
@[simp, grind =]
theorem surveyBestPredictor_smul {U : Type*} (w : U → ℝ) (s' : Finset U)
    (c : ℝ) (unitBP : U → ℝ) :
    surveyBestPredictor w s' (c • unitBP) = c * surveyBestPredictor w s' unitBP := by
  simp only [surveyBestPredictor_def, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ (by ring : w i * (c * unitBP i) = c * (w i * unitBP i)),
    ← Finset.mul_sum]; ring

/-- Constant invariance of `surveyBestPredictor` when `w_{d·}' ≠ 0`. -/
theorem surveyBestPredictor_const {U : Type*} {w : U → ℝ} {s' : Finset U}
    (hw : surveyWeightsTotal w s' ≠ 0) (c : ℝ) :
    surveyBestPredictor w s' (fun _ ↦ c) = c := by
  rw [surveyBestPredictor_def, ← Finset.sum_mul, ← surveyWeightsTotal_def, ← mul_assoc,
    inv_mul_cancel₀ hw, one_mul]

/-- When `s' = univ` and `w = 1`, `surveyBestPredictor` coincides with `censusBestPredictor`. -/
theorem surveyBestPredictor_univ_ones {U : Type*} [Fintype U] (unitBP : U → ℝ) :
    surveyBestPredictor (fun _ ↦ 1) Finset.univ unitBP = censusBestPredictor unitBP := by
  rw [surveyBestPredictor_def, surveyWeightsTotal_def, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, censusBestPredictor_eq_areaMean, areaMean_eq_inv_mul_sum]
  simp

/-- Survey Empirical Best (SEB) predictor `δ̂_d^{SEB}`. -/
noncomputable def surveyEB {U : Type*} (w : U → ℝ) (s' : Finset U) (unitEB : U → ℝ) : ℝ :=
  surveyBestPredictor w s' unitEB

/-- Definitional unfolding of `surveyEB`. -/
theorem surveyEB_def {U : Type*} (w : U → ℝ) (s' : Finset U) (unitEB : U → ℝ) :
    surveyEB w s' unitEB = surveyBestPredictor w s' unitEB := by rfl

/-- `surveyBestPredictor` coincides pointwise with `ProbabilityTheory.hajekMeanEst`. -/
theorem surveyBestPredictor_eq_hajekMeanEst {Ω' U : Type*}
    (w : Ω' → U → ℝ) (S' : Ω' → Finset U) (unitBP : U → ℝ) (ω : Ω') :
    surveyBestPredictor (w ω) (S' ω) unitBP = hajekMeanEst w S' unitBP ω := by
  rw [surveyBestPredictor_def, surveyWeightsTotal_def, hajekMeanEst_apply]

/-- Under self-weighted sampling (`w_{d·}' = N_d`) with weights `(π_i')⁻¹`,
`surveyBestPredictor` equals `N_d⁻¹` times `ProbabilityTheory.horvitzThompsonEst`. -/
theorem surveyBestPredictor_inv_inclusionProb_eq_horvitzThompsonEst_div
    {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (unitBP : U → ℝ) (ω : Ω')
    (hself : surveyWeightsTotal (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω) =
      (Fintype.card U : ℝ)) :
    surveyBestPredictor (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω) unitBP =
      (Fintype.card U : ℝ)⁻¹ * horvitzThompsonEst P_s' S' unitBP ω := by
  rw [surveyBestPredictor_eq_hajekMeanEst (fun _ i ↦ (inclusionProb P_s' S' i)⁻¹) S' unitBP ω]
  rw [surveyWeightsTotal_def] at hself
  exact hajekMeanEst_eq_horvitzThompsonEst_div P_s' S' unitBP hself

/-- **Design unbiasedness of the SEB predictor under self-weighted sampling**:
`E_{s'}[δ̂_d^{SEB}] = δ̂_d^{CEB}` when `w_{d·}' = N_d` `P_{s'}`-a.e. and `π_{di}' > 0`. -/
theorem integral_surveyEB_eq_censusEB {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    {P_s' : Measure Ω'} [IsProbabilityMeasure P_s'] {S' : Ω' → Finset U} (unitEB : U → ℝ)
    (hS' : ∀ i, MeasurableSet {ω | i ∈ S' ω})
    (hπ : ∀ i, unitEB i ≠ 0 → 0 < inclusionProb P_s' S' i)
    (hself : ∀ᵐ ω ∂P_s',
      surveyWeightsTotal (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω) = (Fintype.card U : ℝ)) :
    ∫ ω, surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω) unitEB ∂P_s' =
      censusEB unitEB := by
  have hcongr : ∫ ω, surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω) unitEB ∂P_s' =
      ∫ ω, (Fintype.card U : ℝ)⁻¹ * horvitzThompsonEst P_s' S' unitEB ω ∂P_s' := by
    refine integral_congr_ae ?_
    filter_upwards [hself] with ω hω
    exact surveyBestPredictor_inv_inclusionProb_eq_horvitzThompsonEst_div P_s' S' unitEB ω hω
  rw [hcongr, integral_const_mul, integral_horvitzThompsonEst hS' hπ, censusEB_def,
    censusBestPredictor_eq_areaMean, areaMean_eq_inv_mul_sum]

end Predictors

/-! ### 5. NER shrinkage and area-mean predictor specializations -/

section NERAreaMeans

/-- NER shrinkage factor `γ_d = σ_u^2 / (σ_u^2 + σ_e^2 / n_d)`. -/
noncomputable def nerShrinkage (σuSq σeSq : ℝ) (n : ℕ) : ℝ :=
  σuSq / (σuSq + σeSq / (n : ℝ))

/-- Definitional unfolding of `nerShrinkage`. -/
theorem nerShrinkage_def (σuSq σeSq : ℝ) (n : ℕ) :
    nerShrinkage σuSq σeSq n = σuSq / (σuSq + σeSq / (n : ℝ)) := by rfl

/-- Nonnegativity of `nerShrinkage` for nonnegative variance components. -/
theorem nerShrinkage_nonneg {σuSq σeSq : ℝ} (hu : 0 ≤ σuSq) (he : 0 ≤ σeSq) (n : ℕ) :
    0 ≤ nerShrinkage σuSq σeSq n := by rw [nerShrinkage_def]; positivity

/-- Positivity of `nerShrinkage` when `σ_u^2 > 0`, `σ_e^2 ≥ 0`. -/
theorem nerShrinkage_pos {σuSq σeSq : ℝ} (hu : 0 < σuSq) (he : 0 ≤ σeSq) (n : ℕ) :
    0 < nerShrinkage σuSq σeSq n := by rw [nerShrinkage_def]; positivity

/-- `nerShrinkage < 1` when `σ_u^2 > 0`, `σ_e^2 > 0`, and `n > 0`. -/
theorem nerShrinkage_lt_one {σuSq σeSq : ℝ} (hu : 0 < σuSq) (he : 0 < σeSq)
    {n : ℕ} (hn : 0 < n) : nerShrinkage σuSq σeSq n < 1 := by
  rw [nerShrinkage_def, div_lt_one (by positivity)]
  linarith [div_pos he (Nat.cast_pos.mpr hn)]

/-- `nerShrinkage ≤ 1` for nonnegative variance components. -/
theorem nerShrinkage_le_one {σuSq σeSq : ℝ} (hu : 0 ≤ σuSq) (he : 0 ≤ σeSq) (n : ℕ) :
    nerShrinkage σuSq σeSq n ≤ 1 := by
  rw [nerShrinkage_def]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · rw [div_le_one (by positivity)]; linarith [div_nonneg he (Nat.cast_nonneg n)]

/-- Complement identity `1 - γ_d = (σ_e^2 / n_d) / (σ_u^2 + σ_e^2 / n_d)`. -/
theorem one_sub_nerShrinkage {σuSq σeSq : ℝ} (hu : 0 < σuSq) (he : 0 ≤ σeSq) (n : ℕ) :
    1 - nerShrinkage σuSq σeSq n = (σeSq / (n : ℝ)) / (σuSq + σeSq / (n : ℝ)) := by
  have hden : σuSq + σeSq / (n : ℝ) ≠ 0 := by positivity
  rw [nerShrinkage_def]; field_simp [hden]; ring

/-- Key variance-shrinkage balance identity `σ_u^2 (1 - γ_d) = γ_d (σ_e^2 / n_d)`. -/
theorem nerShrinkage_key_id {σuSq σeSq : ℝ} (hu : 0 < σuSq) (he : 0 ≤ σeSq) (n : ℕ) :
    σuSq * (1 - nerShrinkage σuSq σeSq n) = nerShrinkage σuSq σeSq n * (σeSq / (n : ℝ)) := by
  rw [one_sub_nerShrinkage hu he n, nerShrinkage_def]; ring

/-- Unit-level NER linear best predictor `x_i^t β + γ_d (ȳ_s - x̄_s^t β)`. -/
noncomputable def nerUnitMeanPred {p : ℕ} (x_i xBarS : Fin p → ℝ) (yBarS : ℝ)
    (β : Fin p → ℝ) (γ : ℝ) : ℝ :=
  x_i ⬝ᵥ β + γ * (yBarS - xBarS ⬝ᵥ β)

/-- Definitional unfolding of `nerUnitMeanPred`. -/
theorem nerUnitMeanPred_def {p : ℕ} (x_i xBarS : Fin p → ℝ) (yBarS : ℝ)
    (β : Fin p → ℝ) (γ : ℝ) :
    nerUnitMeanPred x_i xBarS yBarS β γ = x_i ⬝ᵥ β + γ * (yBarS - xBarS ⬝ᵥ β) := by rfl

/-- CB area-mean predictor `Ỹ_d^{CB} = X̄_d^t β + γ_d (ȳ_s - x̄_s^t β)`. -/
noncomputable def cbMeanPredictor {p : ℕ} (xBarD xBarS : Fin p → ℝ) (yBarS : ℝ)
    (β : Fin p → ℝ) (γ : ℝ) : ℝ :=
  xBarD ⬝ᵥ β + γ * (yBarS - xBarS ⬝ᵥ β)

/-- Definitional unfolding of `cbMeanPredictor`. -/
theorem cbMeanPredictor_def {p : ℕ} (xBarD xBarS : Fin p → ℝ) (yBarS : ℝ)
    (β : Fin p → ℝ) (γ : ℝ) :
    cbMeanPredictor xBarD xBarS yBarS β γ = xBarD ⬝ᵥ β + γ * (yBarS - xBarS ⬝ᵥ β) := by rfl

/-- Outdated-census CB area-mean predictor `Ỹ_d^{CBo} = (X̄_d^o)^t β + γ_d (ȳ_s - x̄_s^t β)`. -/
noncomputable def cboMeanPredictor {p : ℕ} (xBarDOld xBarS : Fin p → ℝ) (yBarS : ℝ)
    (β : Fin p → ℝ) (γ : ℝ) : ℝ :=
  xBarDOld ⬝ᵥ β + γ * (yBarS - xBarS ⬝ᵥ β)

/-- Definitional unfolding of `cboMeanPredictor`. -/
theorem cboMeanPredictor_def {p : ℕ} (xBarDOld xBarS : Fin p → ℝ) (yBarS : ℝ)
    (β : Fin p → ℝ) (γ : ℝ) :
    cboMeanPredictor xBarDOld xBarS yBarS β γ =
      xBarDOld ⬝ᵥ β + γ * (yBarS - xBarS ⬝ᵥ β) := by rfl

/-- SB area-mean predictor `Ỹ_d^{SB} = X̃_{ds'}^t β + γ_d (ȳ_s - x̄_s^t β)`. -/
noncomputable def sbMeanPredictor {p : ℕ} (xTildeDS' xBarS : Fin p → ℝ) (yBarS : ℝ)
    (β : Fin p → ℝ) (γ : ℝ) : ℝ :=
  xTildeDS' ⬝ᵥ β + γ * (yBarS - xBarS ⬝ᵥ β)

/-- Definitional unfolding of `sbMeanPredictor`. -/
theorem sbMeanPredictor_def {p : ℕ} (xTildeDS' xBarS : Fin p → ℝ) (yBarS : ℝ)
    (β : Fin p → ℝ) (γ : ℝ) :
    sbMeanPredictor xTildeDS' xBarS yBarS β γ =
      xTildeDS' ⬝ᵥ β + γ * (yBarS - xBarS ⬝ᵥ β) := by rfl

/-- Hájek weighted covariate mean estimator
`X̃_{ds'} = (w_{d·}')⁻¹ ∑_{i ∈ s_d'} w_{di}' x_{di}`. -/
noncomputable def hajekCovariateMean {U : Type*} {p : ℕ} (w : U → ℝ) (s' : Finset U)
    (x : U → Fin p → ℝ) : Fin p → ℝ :=
  (surveyWeightsTotal w s')⁻¹ • ∑ i ∈ s', w i • x i

/-- Definitional unfolding of `hajekCovariateMean`. -/
theorem hajekCovariateMean_def {U : Type*} {p : ℕ} (w : U → ℝ) (s' : Finset U)
    (x : U → Fin p → ℝ) :
    hajekCovariateMean w s' x = (surveyWeightsTotal w s')⁻¹ • ∑ i ∈ s', w i • x i := by rfl

/-- Coordinatewise formula for `hajekCovariateMean`. -/
@[simp, grind =]
theorem hajekCovariateMean_apply {U : Type*} {p : ℕ} (w : U → ℝ) (s' : Finset U)
    (x : U → Fin p → ℝ) (j : Fin p) :
    hajekCovariateMean w s' x j = surveyBestPredictor w s' (fun i ↦ x i j) := by
  simp only [hajekCovariateMean_def, surveyBestPredictor_def, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]

/-- Dot product with `hajekCovariateMean` equals `surveyBestPredictor` of unit dot products. -/
theorem hajekCovariateMean_dotProduct {U : Type*} {p : ℕ} (w : U → ℝ) (s' : Finset U)
    (x : U → Fin p → ℝ) (β : Fin p → ℝ) :
    hajekCovariateMean w s' x ⬝ᵥ β = surveyBestPredictor w s' (fun i ↦ x i ⬝ᵥ β) := by
  calc hajekCovariateMean w s' x ⬝ᵥ β
      = ∑ j : Fin p, (surveyWeightsTotal w s')⁻¹ * ((∑ i ∈ s', w i * x i j) * β j) := by
          simp only [dotProduct, hajekCovariateMean_apply, surveyBestPredictor_def, mul_assoc]
    _ = (surveyWeightsTotal w s')⁻¹ * ∑ j : Fin p, ∑ i ∈ s', w i * (x i j * β j) := by
          rw [← Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    _ = (surveyWeightsTotal w s')⁻¹ * ∑ i ∈ s', w i * ∑ j : Fin p, x i j * β j := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = surveyBestPredictor w s' (fun i ↦ x i ⬝ᵥ β) := by
          simp only [surveyBestPredictor_def, dotProduct]

/-- Averaging `nerUnitMeanPred` over the census `U` reproduces `cbMeanPredictor`. -/
theorem censusBestPredictor_nerUnitMeanPred {U : Type*} [Fintype U] [Nonempty U] {p : ℕ}
    (x : U → Fin p → ℝ) (xBarS : Fin p → ℝ) (yBarS : ℝ) (β : Fin p → ℝ) (γ : ℝ) :
    censusBestPredictor (fun i ↦ nerUnitMeanPred (x i) xBarS yBarS β γ) =
      cbMeanPredictor (areaCovariateMean x) xBarS yBarS β γ := by
  rw [censusBestPredictor_eq_areaMean, cbMeanPredictor_def, areaCovariateMean_dotProduct]
  have hfun : (fun i ↦ nerUnitMeanPred (x i) xBarS yBarS β γ) =
      (fun i ↦ x i ⬝ᵥ β) + fun _ ↦ γ * (yBarS - xBarS ⬝ᵥ β) := by
    ext i; rw [nerUnitMeanPred_def]; rfl
  rw [hfun, areaMean_add, areaMean_const]

/-- Averaging `nerUnitMeanPred` over the outdated census `x_old` reproduces `cboMeanPredictor`. -/
theorem censusBestPredictor_nerUnitMeanPred_old {U : Type*} [Fintype U] [Nonempty U] {p : ℕ}
    (x_old : U → Fin p → ℝ) (xBarS : Fin p → ℝ) (yBarS : ℝ) (β : Fin p → ℝ) (γ : ℝ) :
    censusBestPredictor (fun i ↦ nerUnitMeanPred (x_old i) xBarS yBarS β γ) =
      cboMeanPredictor (areaCovariateMean x_old) xBarS yBarS β γ :=
  censusBestPredictor_nerUnitMeanPred x_old xBarS yBarS β γ

/-- Survey-weighted averaging of `nerUnitMeanPred` over `s'` reproduces `sbMeanPredictor`. -/
theorem surveyBestPredictor_nerUnitMeanPred {U : Type*} {p : ℕ} {w : U → ℝ} {s' : Finset U}
    (hw : surveyWeightsTotal w s' ≠ 0) (x : U → Fin p → ℝ) (xBarS : Fin p → ℝ)
    (yBarS : ℝ) (β : Fin p → ℝ) (γ : ℝ) :
    surveyBestPredictor w s' (fun i ↦ nerUnitMeanPred (x i) xBarS yBarS β γ) =
      sbMeanPredictor (hajekCovariateMean w s' x) xBarS yBarS β γ := by
  rw [sbMeanPredictor_def, hajekCovariateMean_dotProduct]
  have hfun : (fun i ↦ nerUnitMeanPred (x i) xBarS yBarS β γ) =
      (fun i ↦ x i ⬝ᵥ β) + fun _ ↦ γ * (yBarS - xBarS ⬝ᵥ β) := by
    ext i; rw [nerUnitMeanPred_def]; rfl
  rw [hfun, surveyBestPredictor_add, surveyBestPredictor_const hw]

/-- Exact difference between `cboMeanPredictor` and `cbMeanPredictor`:
`Ỹ_d^{CBo} - Ỹ_d^{CB} = - b̄_d^t β`. -/
theorem cboMeanPredictor_sub_cbMeanPredictor {U : Type*} [Fintype U] {p : ℕ}
    (x x_old : U → Fin p → ℝ) (xBarS : Fin p → ℝ) (yBarS : ℝ) (β : Fin p → ℝ) (γ : ℝ) :
    cboMeanPredictor (areaCovariateMean x_old) xBarS yBarS β γ -
      cbMeanPredictor (areaCovariateMean x) xBarS yBarS β γ =
      -(areaCovariateMean (censusDriftVec x x_old) ⬝ᵥ β) := by
  rw [cboMeanPredictor_def, cbMeanPredictor_def, areaCovariateMean_censusDriftVec]
  simp only [sub_dotProduct]; ring

/-- Exact difference between `sbMeanPredictor` and `cbMeanPredictor`:
`Ỹ_d^{SB} - Ỹ_d^{CB} = (X̃_{ds'} - X̄_d)^t β`. -/
theorem sbMeanPredictor_sub_cbMeanPredictor {p : ℕ}
    (xTildeDS' xBarD xBarS : Fin p → ℝ) (yBarS : ℝ) (β : Fin p → ℝ) (γ : ℝ) :
    sbMeanPredictor xTildeDS' xBarS yBarS β γ - cbMeanPredictor xBarD xBarS yBarS β γ =
      (xTildeDS' - xBarD) ⬝ᵥ β := by
  rw [sbMeanPredictor_def, cbMeanPredictor_def, sub_dotProduct]; ring

end NERAreaMeans

end Papers.arxiv_2510_10812
