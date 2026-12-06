module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Ye, Josef Dick, Xiaoqun Wang, "A
   median QMC method for unbounded integrands over $$\mathbb {R}^{s}$$ in weighted unanchored
   Sobolev spaces", arXiv:2503.05334, https://arxiv.org/abs/2503.05334, DOI:
   https://doi.org/10.1007/s00211-026-01548-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.WalshBasis
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Weighted Unanchored Sobolev Spaces over `ℝ^s`

This module formalizes the probability density setup, inverse transform sampling, the stronger
weight condition, the weighted unanchored Sobolev space `WeightedSobolevSpace`, its reproducing
kernel Hilbert space (`RKHS`) structure, and the `L^2` embedding bound of Gilbert, Kuo, and Sloan
for the Nichols--Kuo unanchored Sobolev space over `ℝ^s`.

## Main declarations

- `Papers.«arxiv-2503.05334».IsProbDensity`, `Papers.«arxiv-2503.05334».densityMeasure`,
  `Papers.«arxiv-2503.05334».prodDensityMeasure`, `Papers.«arxiv-2503.05334».invTransform`:
  univariate and product probability measures from a density `φ` and componentwise inverse CDF
  transport from `[0, 1]^s` to `ℝ^s`.
- `Papers.«arxiv-2503.05334».IsPositiveWeight`, `Papers.«arxiv-2503.05334».IsPositiveWeights`,
  `Papers.«arxiv-2503.05334».StrongerCondition`, `Papers.«arxiv-2503.05334».sobolevL2Const`,
  `Papers.«arxiv-2503.05334».etaFactor`: weight regularity, the stronger tail-integrability
  condition, the 1D embedding constants `C(φ, ψ_j)`, and kernel factor `η_j`.
- `Papers.«arxiv-2503.05334».WeightedSobolevSpace`,
  `Papers.«arxiv-2503.05334».sobolevKernel`,
  `Papers.«arxiv-2503.05334».integralRepresenter`: Hilbert space and `RKHS` structure on the
  weighted unanchored Sobolev space, plus the Riesz representer for `I_φ`.
- `Papers.«arxiv-2503.05334».sobolevTerm`,
  `Papers.«arxiv-2503.05334».l2_norm_sq_le_weightedSobolev`:
  ANOVA kernel decomposition and the `L^2` embedding bound.

## References

- Z. Ye, J. Dick, X. Wang, *A median QMC method for unbounded integrands over `ℝ^s` in weighted
  unanchored Sobolev spaces*, arXiv:2503.05334.
- A. D. Gilbert, F. Y. Kuo, I. H. Sloan, *Equivalence between Sobolev spaces of first-order
  dominating mixed smoothness and unanchored ANOVA spaces on `ℝ^d`*, Math. Comp. 91 (2022).
-/

public section

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2503_05334

/-! ### Part 1: Density, Product Density, CDF & Inverse Transform -/

/-- A univariate probability density `φ : ℝ → ℝ`: nonnegative, measurable, with unit integral. -/
class IsProbDensity (φ : ℝ → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ φ y
  measurable : Measurable φ
  integral_eq_one : ∫ y, φ y = 1

/-- The univariate measure on `ℝ` with Lebesgue density `φ`. -/
@[nolint defsWithUnderscore]
def densityMeasure (φ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (φ y)

lemma densityMeasure_def (φ : ℝ → ℝ) :
    densityMeasure φ = volume.withDensity fun y ↦ ENNReal.ofReal (φ y) := by rfl

/-- The `s`-fold product measure on `Fin s → ℝ` induced by `densityMeasure φ`. -/
@[nolint defsWithUnderscore]
def prodDensityMeasure (s : ℕ) (φ : ℝ → ℝ) : Measure (Fin s → ℝ) :=
  Measure.pi fun _ : Fin s ↦ densityMeasure φ

lemma prodDensityMeasure_def (s : ℕ) (φ : ℝ → ℝ) :
    prodDensityMeasure s φ = Measure.pi fun _ : Fin s ↦ densityMeasure φ := by rfl

/-- Componentwise inverse CDF map sending `[0, 1]^s` to `ℝ^s`. -/
@[nolint defsWithUnderscore]
def invTransform {s : ℕ} (φ : ℝ → ℝ) (x : Fin s → ℝ) : Fin s → ℝ :=
  fun j ↦ (densityMeasure φ).quantile (x j)

lemma invTransform_def {s : ℕ} (φ : ℝ → ℝ) (x : Fin s → ℝ) :
    invTransform φ x = fun j ↦ (densityMeasure φ).quantile (x j) := by rfl

@[simp]
lemma invTransform_apply {s : ℕ} (φ : ℝ → ℝ) (x : Fin s → ℝ) (j : Fin s) :
    invTransform φ x j = (densityMeasure φ).quantile (x j) := by rfl

lemma integrable_of_probDensity (φ : ℝ → ℝ) [IsProbDensity φ] : Integrable φ := by
  by_contra h
  have hz : ∫ y, φ y = 0 := integral_undef h
  linarith [IsProbDensity.integral_eq_one (φ := φ)]

instance isProbabilityMeasure_densityMeasure (φ : ℝ → ℝ) [IsProbDensity φ] :
    IsProbabilityMeasure (densityMeasure φ) := by
  refine ⟨?_⟩
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_probDensity φ)
      (ae_of_all _ (IsProbDensity.nonneg (φ := φ))),
    IsProbDensity.integral_eq_one (φ := φ), ENNReal.ofReal_one]

instance isProbabilityMeasure_prodDensityMeasure (s : ℕ) (φ : ℝ → ℝ) [IsProbDensity φ] :
    IsProbabilityMeasure (prodDensityMeasure s φ) := by
  rw [prodDensityMeasure_def]
  infer_instance

instance nullSingletonClass_densityMeasure (φ : ℝ → ℝ) :
    NullSingletonClass (densityMeasure φ) := by
  rw [densityMeasure_def]
  infer_instance

lemma continuous_cdf_densityMeasure (φ : ℝ → ℝ) [IsProbDensity φ] :
    Continuous (cdf (densityMeasure φ)) :=
  Measure.continuous_cdf_of_noAtoms (densityMeasure φ)

lemma cdf_densityMeasure_nonneg (φ : ℝ → ℝ) (y : ℝ) :
    0 ≤ cdf (densityMeasure φ) y :=
  cdf_nonneg (densityMeasure φ) y

lemma cdf_densityMeasure_le_one (φ : ℝ → ℝ) (y : ℝ) :
    cdf (densityMeasure φ) y ≤ 1 :=
  cdf_le_one (densityMeasure φ) y

lemma cdf_densityMeasure_eq_integral_Iic (φ : ℝ → ℝ) [IsProbDensity φ] (y : ℝ) :
    cdf (densityMeasure φ) y = ∫ t in Iic y, φ t := by
  rw [cdf_eq_real, densityMeasure_def]
  exact TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (IsProbDensity.nonneg (φ := φ))) measurableSet_Iic
    (IsProbDensity.measurable (φ := φ)).aemeasurable

private lemma volume_restrict_halfOpenUnitCube (s : ℕ) :
    (volume : Measure (Fin s → ℝ)).restrict (QMC.halfOpenUnitCube s) =
      Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) := by
  have hpi : (volume : Measure (Fin s → ℝ)).restrict (QMC.halfOpenUnitCube s) =
      Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1) := by
    change (Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ)).restrict
      (QMC.halfOpenUnitCube s) = _
    rw [QMC.halfOpenUnitCube_def, Measure.restrict_pi_pi]
  rw [hpi]
  congr 1
  funext _
  exact (Measure.restrict_congr_set (Ioo_ae_eq_Ico (μ := (volume : Measure ℝ)))).symm

private lemma volume_restrict_unitCube (s : ℕ) :
    (volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s) =
      Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) := by
  have hpi : (volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s) =
      Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) := by
    change (Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ)).restrict (QMC.unitCube s) = _
    rw [QMC.unitCube_def, Measure.restrict_pi_pi]
  rw [hpi]
  congr 1
  funext _
  exact (Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))).symm

lemma measurePreserving_invTransform (s : ℕ) (φ : ℝ → ℝ) [IsProbDensity φ] :
    MeasurePreserving (invTransform φ)
      ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) (prodDensityMeasure s φ) := by
  rw [volume_restrict_unitCube, prodDensityMeasure_def]
  exact measurePreserving_pi _ _ fun _ ↦ Measure.measurePreserving_quantile _

lemma measurePreserving_invTransform_halfOpenUnitCube (s : ℕ) (φ : ℝ → ℝ) [IsProbDensity φ] :
    MeasurePreserving (invTransform φ)
      ((volume : Measure (Fin s → ℝ)).restrict (QMC.halfOpenUnitCube s))
      (prodDensityMeasure s φ) := by
  rw [volume_restrict_halfOpenUnitCube, prodDensityMeasure_def]
  exact measurePreserving_pi _ _ fun _ ↦ Measure.measurePreserving_quantile _

private lemma lintegral_fin_nat_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    [∀ i, MeasurableSpace (E i)] {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    have hprod_meas : Measurable (fun y : (i : Fin n) → E (Fin.succAbove 0 i) ↦
        ∏ i : Fin n, f (Fin.succAbove 0 i) (y i)) :=
      Finset.measurable_prod _ fun i _ ↦ (hf _).comp (measurable_pi_apply i)
    calc
      ∫⁻ x : (i : Fin (n + 1)) → E i, ∏ i, f i (x i) ∂(Measure.pi μ)
          = ∫⁻ x : E 0 × ((i : Fin n) → E (Fin.succAbove 0 i)),
              f 0 x.1 * ∏ i : Fin n, f (Fin.succAbove 0 i) (x.2 i)
              ∂((μ 0).prod (Measure.pi fun i ↦ μ (Fin.succAbove 0 i))) := by
        rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
        refine lintegral_congr fun x ↦ ?_
        change (∏ i : Fin (n + 1), f i ((MeasurableEquiv.piFinSuccAbove E 0).symm x i)) =
          f 0 x.1 * ∏ i : Fin n, f (Fin.succAbove 0 i) (x.2 i)
        rw [Fin.prod_univ_succ]
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ]
        rfl
      _ = (∫⁻ x, f 0 x ∂μ 0) *
            ∫⁻ y : (i : Fin n) → E (Fin.succAbove 0 i),
              ∏ i : Fin n, f (Fin.succAbove 0 i) (y i)
              ∂(Measure.pi fun i ↦ μ (Fin.succAbove 0 i)) :=
        lintegral_prod_mul (hf 0).aemeasurable hprod_meas.aemeasurable
      _ = (∫⁻ x, f 0 x ∂μ 0) *
            ∏ i : Fin n, ∫⁻ x : E (Fin.succAbove 0 i), f (Fin.succAbove 0 i) x
              ∂(μ (Fin.succAbove 0 i)) := by
        rw [ih (fun i ↦ f (Fin.succAbove 0 i)) (fun i ↦ hf (Fin.succAbove 0 i))]
      _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
        rw [Fin.prod_univ_succ]
        rfl

private lemma lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : ι) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : ι) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft μ e
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hfun : (fun x : (i : Fin (Fintype.card ι)) → E (e i) ↦
      ∏ i : ι, f i ((MeasurableEquiv.piCongrLeft E e x) i)) =
      fun x : (i : Fin (Fintype.card ι)) → E (e i) ↦ ∏ i, f (e i) (x i) := by
    ext x
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [hfun, lintegral_fin_nat_prod_eq_prod (fun i ↦ f (e i)) (fun i ↦ hf (e i))]
  exact e.prod_comp (fun i ↦ ∫⁻ x, f i x ∂(μ i))

private lemma pi_withDensity_ofReal_eq {ι : Type*} [Fintype ι]
    (w : ι → ℝ → ℝ) (hw_nn : ∀ i y, 0 ≤ w i y) (hw_meas : ∀ i, Measurable (w i)) :
    Measure.pi (fun i : ι ↦ volume.withDensity fun y ↦ ENNReal.ofReal (w i y)) =
      volume.withDensity fun y : ι → ℝ ↦ ENNReal.ofReal (∏ i : ι, w i (y i)) := by
  refine Measure.pi_eq (μ := fun i : ι ↦ volume.withDensity fun y ↦ ENNReal.ofReal (w i y))
    (μ' := volume.withDensity fun y : ι → ℝ ↦ ENNReal.ofReal (∏ i : ι, w i (y i)))
    fun s hs ↦ ?_
  rw [withDensity_apply _ (.univ_pi hs)]
  have hprod : (fun y : ι → ℝ ↦ ENNReal.ofReal (∏ i : ι, w i (y i))) =
      fun y : ι → ℝ ↦ ∏ i : ι, ENNReal.ofReal (w i (y i)) := by
    ext y
    exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hw_nn i (y i)
  rw [hprod]
  change ∫⁻ y : ι → ℝ, ∏ i : ι, ENNReal.ofReal (w i (y i))
      ∂((Measure.pi fun _ : ι ↦ volume).restrict (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  rw [lintegral_fintype_prod_eq_prod (μ := fun i : ι ↦ (volume : Measure ℝ).restrict (s i))
    (fun i y ↦ ENNReal.ofReal (w i y)) (fun i ↦ (hw_meas i).ennreal_ofReal)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (withDensity_apply _ (hs i)).symm

lemma prodDensityMeasure_eq_withDensity (s : ℕ) (φ : ℝ → ℝ) [IsProbDensity φ] :
    prodDensityMeasure s φ =
      volume.withDensity fun y : Fin s → ℝ ↦ ENNReal.ofReal (∏ j : Fin s, φ (y j)) := by
  rw [prodDensityMeasure_def]
  exact pi_withDensity_ofReal_eq (fun _ ↦ φ)
    (fun _ y ↦ IsProbDensity.nonneg (φ := φ) y)
    (fun _ ↦ IsProbDensity.measurable (φ := φ))

lemma integral_prodDensityMeasure_eq_unitCube {s : ℕ} {φ : ℝ → ℝ} [IsProbDensity φ]
    {f : (Fin s → ℝ) → ℝ} (hf : AEStronglyMeasurable f (prodDensityMeasure s φ)) :
    ∫ y, f y ∂(prodDensityMeasure s φ) = ∫ x in QMC.unitCube s, f (invTransform φ x) := by
  have hmp := measurePreserving_invTransform s φ
  calc
    ∫ y, f y ∂(prodDensityMeasure s φ)
        = ∫ y, f y ∂(((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)).map
            (invTransform φ)) := by rw [hmp.map_eq]
    _ = ∫ x in QMC.unitCube s, f (invTransform φ x) :=
      integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf)

lemma integral_prodDensityMeasure_eq_halfOpenUnitCube {s : ℕ} {φ : ℝ → ℝ} [IsProbDensity φ]
    {f : (Fin s → ℝ) → ℝ} (hf : AEStronglyMeasurable f (prodDensityMeasure s φ)) :
    ∫ y, f y ∂(prodDensityMeasure s φ) =
      ∫ x in QMC.halfOpenUnitCube s, f (invTransform φ x) := by
  have hmp := measurePreserving_invTransform_halfOpenUnitCube s φ
  calc
    ∫ y, f y ∂(prodDensityMeasure s φ)
        = ∫ y, f y ∂(((volume : Measure (Fin s → ℝ)).restrict (QMC.halfOpenUnitCube s)).map
            (invTransform φ)) := by rw [hmp.map_eq]
    _ = ∫ x in QMC.halfOpenUnitCube s, f (invTransform φ x) :=
      integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf)

/-! ### Part 2: Stronger Condition and 1D Embedding Constants -/

/-- Each coordinate weight function `ψ_j : ℝ → ℝ` is strictly positive and measurable. -/
class IsPositiveWeight {s : ℕ} (ψ : Fin s → ℝ → ℝ) : Prop where
  pos : ∀ j y, 0 < ψ j y
  measurable : ∀ j, Measurable (ψ j)

/-- Each subset weight parameter `γ_u` is strictly positive. -/
class IsPositiveWeights {s : ℕ} (γ : Finset (Fin s) → ℝ) : Prop where
  pos : ∀ u, 0 < γ u

/-- The stronger condition of Gilbert--Kuo--Sloan (2022) ensuring that the unanchored weighted
Sobolev space embeds continuously into `L^2` with respect to the product density. -/
class StrongerCondition {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ) : Prop where
  integrableOn_Iic : ∀ (j : Fin s) (c : ℝ),
    IntegrableOn (fun y ↦ cdf (densityMeasure φ) y / (ψ j y) ^ 2) (Iic c) volume
  integrableOn_Ici : ∀ (j : Fin s) (c : ℝ),
    IntegrableOn (fun y ↦ (1 - cdf (densityMeasure φ) y) / (ψ j y) ^ 2) (Ici c) volume

lemma strongerCondition_iff {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ) :
    StrongerCondition φ ψ ↔
      ∀ (j : Fin s) (c : ℝ),
        IntegrableOn (fun y ↦ cdf (densityMeasure φ) y / (ψ j y) ^ 2) (Iic c) volume ∧
        IntegrableOn (fun y ↦ (1 - cdf (densityMeasure φ) y) / (ψ j y) ^ 2) (Ici c) volume :=
  ⟨fun h j c ↦ ⟨h.integrableOn_Iic j c, h.integrableOn_Ici j c⟩,
    fun h ↦ ⟨fun j c ↦ (h j c).1, fun j c ↦ (h j c).2⟩⟩

/-- Univariate `L^2` embedding constant `C(φ, ψ_j) = ∫ Φ(y)(1 - Φ(y)) / ψ_j(y)^2 dy`. -/
@[nolint defsWithUnderscore]
def sobolevL2Const (φ ψj : ℝ → ℝ) : ℝ :=
  ∫ y, cdf (densityMeasure φ) y * (1 - cdf (densityMeasure φ) y) / (ψj y) ^ 2

lemma sobolevL2Const_def (φ ψj : ℝ → ℝ) :
    sobolevL2Const φ ψj =
      ∫ y, cdf (densityMeasure φ) y * (1 - cdf (densityMeasure φ) y) / (ψj y) ^ 2 := by rfl

lemma sobolevL2Const_nonneg (φ ψj : ℝ → ℝ) : 0 ≤ sobolevL2Const φ ψj := by
  refine integral_nonneg fun y ↦ div_nonneg ?_ (sq_nonneg _)
  exact mul_nonneg (cdf_densityMeasure_nonneg φ y)
    (sub_nonneg.mpr (cdf_densityMeasure_le_one φ y))

lemma integrable_sobolevL2Const {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) :
    Integrable (fun y ↦ cdf (densityMeasure φ) y * (1 - cdf (densityMeasure φ) y) /
      (ψ j y) ^ 2) := by
  have hm : AEStronglyMeasurable
      (fun y ↦ cdf (densityMeasure φ) y * (1 - cdf (densityMeasure φ) y) / (ψ j y) ^ 2)
      volume := by
    refine (((continuous_cdf_densityMeasure φ).measurable.mul
      (measurable_const.sub (continuous_cdf_densityMeasure φ).measurable)).div
      ((IsPositiveWeight.measurable (ψ := ψ) j).pow_const 2)).aestronglyMeasurable
  rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  refine integrableOn_union.mpr ⟨?_, ?_⟩
  · refine (StrongerCondition.integrableOn_Iic (φ := φ) (ψ := ψ) j 0).mono' hm.restrict ?_
    filter_upwards with y
    have h0 : 0 ≤ cdf (densityMeasure φ) y := cdf_densityMeasure_nonneg φ y
    have h1 : cdf (densityMeasure φ) y ≤ 1 := cdf_densityMeasure_le_one φ y
    have hψ : 0 ≤ (ψ j y) ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) hψ)]
    refine div_le_div_of_nonneg_right ?_ hψ
    nlinarith
  · refine (StrongerCondition.integrableOn_Ici (φ := φ) (ψ := ψ) j 0).mono' hm.restrict ?_
    filter_upwards with y
    have h0 : 0 ≤ cdf (densityMeasure φ) y := cdf_densityMeasure_nonneg φ y
    have h1 : cdf (densityMeasure φ) y ≤ 1 := cdf_densityMeasure_le_one φ y
    have hψ : 0 ≤ (ψ j y) ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) hψ)]
    refine div_le_div_of_nonneg_right ?_ hψ
    nlinarith

lemma integrableOn_inv_sq_Icc {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [StrongerCondition φ ψ] (j : Fin s) (a b : ℝ) :
    IntegrableOn (fun y ↦ (ψ j y) ^ (-2 : ℤ)) (Icc a b) volume := by
  have h1 : IntegrableOn (fun y ↦ cdf (densityMeasure φ) y / (ψ j y) ^ 2) (Icc a b) volume :=
    (StrongerCondition.integrableOn_Iic (φ := φ) (ψ := ψ) j b).mono_set Icc_subset_Iic_self
  have h2 : IntegrableOn (fun y ↦ (1 - cdf (densityMeasure φ) y) / (ψ j y) ^ 2)
      (Icc a b) volume :=
    (StrongerCondition.integrableOn_Ici (φ := φ) (ψ := ψ) j a).mono_set Icc_subset_Ici_self
  refine (h1.add h2).congr_fun (fun y _ ↦ ?_) measurableSet_Icc
  simp only [Pi.add_apply, zpow_neg, zpow_two]
  ring

private def kerFactor1D (φ ψj : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (cdf (densityMeasure φ) t - if x ≤ t then 1 else 0) / (ψj t) ^ 2

private lemma measurable_kerFactor1D {φ ψj : ℝ → ℝ} [IsProbDensity φ]
    (hψ : Measurable ψj) (x : ℝ) : Measurable (kerFactor1D φ ψj x) := by
  have hind : Measurable (fun t : ℝ ↦ if x ≤ t then (1 : ℝ) else 0) :=
    measurable_const.ite measurableSet_Ici measurable_const
  exact (((continuous_cdf_densityMeasure φ).measurable.sub hind).div (hψ.pow_const 2))

lemma integrable_kernelFactor_sq_div {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) (x : ℝ) :
    Integrable (fun t ↦ (cdf (densityMeasure φ) t - if x ≤ t then 1 else 0) ^ 2 /
      (ψ j t) ^ 2) := by
  have hm : AEStronglyMeasurable
      (fun t ↦ (cdf (densityMeasure φ) t - if x ≤ t then 1 else 0) ^ 2 / (ψ j t) ^ 2) volume := by
    have hind : Measurable (fun t : ℝ ↦ if x ≤ t then (1 : ℝ) else 0) :=
      measurable_const.ite measurableSet_Ici measurable_const
    exact ((((continuous_cdf_densityMeasure φ).measurable.sub hind).pow_const 2).div
      ((IsPositiveWeight.measurable (ψ := ψ) j).pow_const 2)).aestronglyMeasurable
  have huniv : Iio x ∪ Ici x = (Set.univ : Set ℝ) := Iio_union_Ici
  rw [← integrableOn_univ, ← huniv]
  refine integrableOn_union.mpr ⟨?_, ?_⟩
  · refine ((StrongerCondition.integrableOn_Iic (φ := φ) (ψ := ψ) j x).mono_set
        Iio_subset_Iic_self).mono' hm.restrict ?_
    refine (ae_restrict_iff' measurableSet_Iio).mpr (ae_of_all _ fun t ht ↦ ?_)
    have hlt : ¬ x ≤ t := not_le.mpr (mem_Iio.mp ht)
    have h0 : 0 ≤ cdf (densityMeasure φ) t := cdf_densityMeasure_nonneg φ t
    have h1 : cdf (densityMeasure φ) t ≤ 1 := cdf_densityMeasure_le_one φ t
    have hψ : 0 ≤ (ψ j t) ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hψ),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), sub_zero]
    exact div_le_div_of_nonneg_right (by nlinarith) hψ
  · refine (StrongerCondition.integrableOn_Ici (φ := φ) (ψ := ψ) j x).mono' hm.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun t ht ↦ ?_)
    have hle : x ≤ t := mem_Ici.mp ht
    have h0 : 0 ≤ cdf (densityMeasure φ) t := cdf_densityMeasure_nonneg φ t
    have h1 : cdf (densityMeasure φ) t ≤ 1 := cdf_densityMeasure_le_one φ t
    have hψ : 0 ≤ (ψ j t) ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hψ),
      ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
    exact div_le_div_of_nonneg_right (by nlinarith) hψ

lemma integrable_kernelFactor_mul_div {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) (x y : ℝ) :
    Integrable (fun t ↦
      (cdf (densityMeasure φ) t - if x ≤ t then 1 else 0) *
      (cdf (densityMeasure φ) t - if y ≤ t then 1 else 0) / (ψ j t) ^ 2) := by
  have hx := integrable_kernelFactor_sq_div (φ := φ) (ψ := ψ) j x
  have hy := integrable_kernelFactor_sq_div (φ := φ) (ψ := ψ) j y
  have hm : AEStronglyMeasurable (fun t ↦
      (cdf (densityMeasure φ) t - if x ≤ t then 1 else 0) *
      (cdf (densityMeasure φ) t - if y ≤ t then 1 else 0) / (ψ j t) ^ 2) volume := by
    have h1 : Measurable (fun t : ℝ ↦ if x ≤ t then (1 : ℝ) else 0) :=
      measurable_const.ite measurableSet_Ici measurable_const
    have h2 : Measurable (fun t : ℝ ↦ if y ≤ t then (1 : ℝ) else 0) :=
      measurable_const.ite measurableSet_Ici measurable_const
    exact ((((continuous_cdf_densityMeasure φ).measurable.sub h1).mul
      ((continuous_cdf_densityMeasure φ).measurable.sub h2)).div
      ((IsPositiveWeight.measurable (ψ := ψ) j).pow_const 2)).aestronglyMeasurable
  refine (hx.add hy).mono' hm (ae_of_all _ fun t ↦ ?_)
  have hψ : 0 ≤ (ψ j t) ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hψ]
  set a := cdf (densityMeasure φ) t - if x ≤ t then 1 else 0
  set b := cdf (densityMeasure φ) t - if y ≤ t then 1 else 0
  have hab : |a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  exact (div_le_div_of_nonneg_right hab hψ).trans_eq (add_div _ _ _)

/-- Univariate reproducing kernel factor `η_j(x, y)` for the unanchored Sobolev space. -/
@[nolint defsWithUnderscore]
def etaFactor (φ ψj : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ t, (cdf (densityMeasure φ) t - if x ≤ t then 1 else 0) *
    (cdf (densityMeasure φ) t - if y ≤ t then 1 else 0) / (ψj t) ^ 2

lemma etaFactor_def (φ ψj : ℝ → ℝ) (x y : ℝ) :
    etaFactor φ ψj x y =
      ∫ t, (cdf (densityMeasure φ) t - if x ≤ t then 1 else 0) *
        (cdf (densityMeasure φ) t - if y ≤ t then 1 else 0) / (ψj t) ^ 2 := by rfl

lemma etaFactor_symm (φ ψj : ℝ → ℝ) (x y : ℝ) :
    etaFactor φ ψj x y = etaFactor φ ψj y x := by
  simp only [etaFactor_def]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  ring

lemma etaFactor_self_nonneg (φ ψj : ℝ → ℝ) (x : ℝ) :
    0 ≤ etaFactor φ ψj x x := by
  refine integral_nonneg fun t ↦ div_nonneg ?_ (sq_nonneg _)
  rw [← sq]
  exact sq_nonneg _

lemma etaFactor_eq_l2_inner {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    (j : Fin s) (x y : ℝ) :
    etaFactor φ (ψ j) x y =
      ∫ t, ((cdf (densityMeasure φ) t - if x ≤ t then 1 else 0) / ψ j t) *
        ((cdf (densityMeasure φ) t - if y ≤ t then 1 else 0) / ψ j t) := by
  rw [etaFactor_def]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  ring

/-! ### Part 3: Sobolev Kernel, RKHS Structure, and Integral Representer -/

/-- Reproducing kernel `K(x, y) = ∑_{u ⊆ {1:s}} γ_u ∏_{j ∈ u} η_j(x_j, y_j)` of the weighted
unanchored Sobolev space. -/
@[nolint defsWithUnderscore]
def sobolevKernel {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ)
    (x y : Fin s → ℝ) : ℝ :=
  ∑ u : Finset (Fin s), γ u * ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j)

lemma sobolevKernel_def {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ)
    (x y : Fin s → ℝ) :
    sobolevKernel φ ψ γ x y =
      ∑ u : Finset (Fin s), γ u * ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j) := by rfl

lemma sobolevKernel_symm {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ)
    (x y : Fin s → ℝ) : sobolevKernel φ ψ γ x y = sobolevKernel φ ψ γ y x := by
  simp only [sobolevKernel_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ etaFactor_symm φ (ψ j) (x j) (y j)

/-- Hilbert-space feature map for a coordinate subset `u` and point `x`: in `L^2(ℝ^{|u|}, volume)`.
For each `j ∈ u`, the `j`-th factor is `(Φ(t_j) - 1_{[x_j, ∞)}(t_j)) / ψ_j(t_j)`. -/
private def kerFeature1D (φ ψj : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (cdf (densityMeasure φ) t - if x ≤ t then 1 else 0) / ψj t

private lemma memLp_kerFeature1D {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (j : Fin s) (x : ℝ) : MemLp (kerFeature1D φ (ψ j) x) 2 volume := by
  have hind : Measurable (fun t : ℝ ↦ if x ≤ t then (1 : ℝ) else 0) :=
    measurable_const.ite measurableSet_Ici measurable_const
  have hm : AEStronglyMeasurable (kerFeature1D φ (ψ j) x) volume :=
    (((continuous_cdf_densityMeasure φ).measurable.sub hind).div
      (IsPositiveWeight.measurable (ψ := ψ) j)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  refine (integrable_kernelFactor_sq_div (φ := φ) (ψ := ψ) j x).congr
    (ae_of_all _ fun t ↦ ?_)
  simp [kerFeature1D, div_pow]

/-- Operator-valued kernel matrix on `(Fin s → ℝ)` with values in `ℝ →L[ℝ] ℝ`. -/
@[nolint defsWithUnderscore]
def sobolevKernelMatrix {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ) :
    Matrix (Fin s → ℝ) (Fin s → ℝ) (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y ↦ sobolevKernel φ ψ γ x y • ContinuousLinearMap.id ℝ ℝ

@[simp]
lemma sobolevKernelMatrix_apply {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) (x y : Fin s → ℝ) (v : ℝ) :
    sobolevKernelMatrix φ ψ γ x y v = sobolevKernel φ ψ γ x y * v := by
  simp [sobolevKernelMatrix]

private lemma prod_etaFactor_sum_nonneg {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (u : Finset (Fin s)) (vv : (Fin s → ℝ) →₀ ℝ) :
    0 ≤ vv.sum fun x wx ↦ vv.sum fun y wy ↦
      wx * wy * ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j) := by
  let μu : Measure (u → ℝ) := Measure.pi fun _ : u ↦ volume
  have hL2 : ∀ (x : Fin s → ℝ), MemLp (fun t : u → ℝ ↦ ∏ j : u,
      kerFeature1D φ (ψ j.1) (x j.1) (t j)) 2 μu := by
    intro x
    have h1 : ∀ j : u, Integrable (fun y : ℝ ↦ (kerFeature1D φ (ψ j.1) (x j.1) y) ^ 2) :=
      fun j ↦ (memLp_kerFeature1D j.1 (x j.1)).integrable_sq
    have hprod_int : Integrable (fun t : u → ℝ ↦
        ∏ j : u, (kerFeature1D φ (ψ j.1) (x j.1) (t j)) ^ 2) μu :=
      Integrable.fintype_prod_dep h1
    have hmeas : AEStronglyMeasurable (fun t : u → ℝ ↦
        ∏ j : u, kerFeature1D φ (ψ j.1) (x j.1) (t j)) μu := by
      refine (Finset.measurable_prod Finset.univ fun j _ ↦ ?_).aestronglyMeasurable
      have hind : Measurable (fun y : ℝ ↦ if x j.1 ≤ y then (1 : ℝ) else 0) :=
        measurable_const.ite measurableSet_Ici measurable_const
      exact ((((continuous_cdf_densityMeasure φ).measurable.sub hind).div
        (IsPositiveWeight.measurable (ψ := ψ) j.1)).comp (measurable_pi_apply j))
    rw [memLp_two_iff_integrable_sq hmeas]
    refine hprod_int.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [Finset.prod_pow (s := Finset.univ) (n := 2)
      (f := fun j : u ↦ kerFeature1D φ (ψ j.1) (x j.1) (t j))]
  let L : (u → ℝ) → ℝ := fun t ↦
    ∑ x ∈ vv.support, vv x * ∏ j : u, kerFeature1D φ (ψ j.1) (x j.1) (t j)
  have hL_mem : MemLp L 2 μu :=
    memLp_finsetSum _ fun x _ ↦ (hL2 x).const_mul (vv x)
  have _ : Integrable (fun t ↦ L t ^ 2) μu := hL_mem.integrable_sq
  have hint_xy : ∀ x y : Fin s → ℝ, Integrable (fun t : u → ℝ ↦ ∏ j : u,
      kerFeature1D φ (ψ j.1) (x j.1) (t j) *
        kerFeature1D φ (ψ j.1) (y j.1) (t j)) μu := fun x y ↦ by
    change Integrable (fun t : u → ℝ ↦ ∏ j : u,
        kerFeature1D φ (ψ j.1) (x j.1) (t j) * kerFeature1D φ (ψ j.1) (y j.1) (t j))
      (Measure.pi fun _ : u ↦ (volume : Measure ℝ))
    refine Integrable.fintype_prod_dep (𝕜 := ℝ) (E := fun _ : u ↦ ℝ)
      (f := fun j r ↦ kerFeature1D φ (ψ j.1) (x j.1) r * kerFeature1D φ (ψ j.1) (y j.1) r)
      (μ := fun _ : u ↦ (volume : Measure ℝ)) fun j ↦ ?_
    exact (integrable_kernelFactor_mul_div (φ := φ) (ψ := ψ) j.1 (x j.1) (y j.1)).congr
      (ae_of_all _ fun r ↦ by simp [kerFeature1D]; ring)
  have hsum_eq : (vv.sum fun x wx ↦ vv.sum fun y wy ↦
      wx * wy * ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j)) = ∫ t, L t ^ 2 ∂μu := by
    have hexpand : ∀ t : u → ℝ, L t ^ 2 =
        ∑ x ∈ vv.support, ∑ y ∈ vv.support,
          (vv x * vv y) * ∏ j : u,
            kerFeature1D φ (ψ j.1) (x j.1) (t j) * kerFeature1D φ (ψ j.1) (y j.1) (t j) := by
      intro t
      dsimp [L]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hpm : (∏ j : u, kerFeature1D φ (ψ j.1) (x j.1) (t j)) *
          (∏ j : u, kerFeature1D φ (ψ j.1) (y j.1) (t j)) =
          ∏ j : u, kerFeature1D φ (ψ j.1) (x j.1) (t j) *
            kerFeature1D φ (ψ j.1) (y j.1) (t j) :=
        (Finset.prod_mul_distrib).symm
      calc
        (vv x * ∏ j : u, kerFeature1D φ (ψ j.1) (x j.1) (t j)) *
            (vv y * ∏ j : u, kerFeature1D φ (ψ j.1) (y j.1) (t j))
            = (vv x * vv y) * ((∏ j : u, kerFeature1D φ (ψ j.1) (x j.1) (t j)) *
                (∏ j : u, kerFeature1D φ (ψ j.1) (y j.1) (t j))) := by ring
        _ = (vv x * vv y) * ∏ j : u, kerFeature1D φ (ψ j.1) (x j.1) (t j) *
              kerFeature1D φ (ψ j.1) (y j.1) (t j) := by rw [hpm]
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun x _ ↦
      integrable_finsetSum _ fun y _ ↦ (hint_xy x y).const_mul (vv x * vv y)]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_finsetSum _ fun y _ ↦ (hint_xy x y).const_mul (vv x * vv y), Finsupp.sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    have hprod : (∫ t : u → ℝ, ∏ j : u,
        kerFeature1D φ (ψ j.1) (x j.1) (t j) *
          kerFeature1D φ (ψ j.1) (y j.1) (t j) ∂μu) =
        ∏ j : u, ∫ r, kerFeature1D φ (ψ j.1) (x j.1) r *
          kerFeature1D φ (ψ j.1) (y j.1) r := by
      change (∫ t : u → ℝ, ∏ j : u,
          kerFeature1D φ (ψ j.1) (x j.1) (t j) *
            kerFeature1D φ (ψ j.1) (y j.1) (t j)
          ∂(Measure.pi fun _ : u ↦ (volume : Measure ℝ))) = _
      exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : u ↦ ℝ)
        (μ := fun _ : u ↦ (volume : Measure ℝ))
        (fun j r ↦ kerFeature1D φ (ψ j.1) (x j.1) r * kerFeature1D φ (ψ j.1) (y j.1) r)
    rw [hprod]
    have hattach : (∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j)) =
        ∏ j : u, etaFactor φ (ψ j.1) (x j.1) (y j.1) :=
      (Finset.prod_attach u fun j ↦ etaFactor φ (ψ j) (x j) (y j)).symm
    rw [hattach]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [etaFactor_eq_l2_inner]
    rfl
  rw [hsum_eq]
  exact integral_nonneg fun t ↦ sq_nonneg _

lemma posSemidef_sobolevKernelMatrix {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    (sobolevKernelMatrix φ ψ γ).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y
    simp [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
      sobolevKernelMatrix, sobolevKernel_symm, ContinuousLinearMap.adjoint_id]
  · simp only [RCLike.re_to_real, sobolevKernelMatrix_apply, inner, star_trivial]
    have hsplit : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
        w' * (sobolevKernel φ ψ γ x' x * w)) =
        ∑ u : Finset (Fin s), γ u *
          (vv.sum fun x wx ↦ vv.sum fun y wy ↦
            wx * wy * ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j)) := by
      simp_rw [Finsupp.sum]
      calc
        ∑ x ∈ vv.support, ∑ y ∈ vv.support, vv y * (sobolevKernel φ ψ γ y x * vv x) =
            ∑ x ∈ vv.support, ∑ y ∈ vv.support, ∑ u : Finset (Fin s),
              γ u * (vv x * vv y * ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j)) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [sobolevKernel_def, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hp : (∏ j ∈ u, etaFactor φ (ψ j) (y j) (x j)) =
              ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j) :=
            Finset.prod_congr rfl fun j _ ↦ etaFactor_symm φ (ψ j) (y j) (x j)
          rw [hp]
          ring
        _ = ∑ x ∈ vv.support, ∑ u : Finset (Fin s), ∑ y ∈ vv.support,
              γ u * (vv x * vv y * ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j)) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
        _ = ∑ u : Finset (Fin s), ∑ x ∈ vv.support, ∑ y ∈ vv.support,
              γ u * (vv x * vv y * ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j)) := by
          exact Finset.sum_comm
        _ = ∑ u : Finset (Fin s), γ u *
              ∑ x ∈ vv.support, ∑ y ∈ vv.support,
                vv x * vv y * ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
    rw [hsplit]
    exact Finset.sum_nonneg fun u _ ↦
      mul_nonneg (IsPositiveWeights.pos (γ := γ) u).le
        (prod_etaFactor_sum_nonneg u vv)

instance factPosSemidefSobolevKernelMatrix {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    Fact (sobolevKernelMatrix φ ψ γ).PosSemidef :=
  ⟨posSemidef_sobolevKernelMatrix φ ψ γ⟩

/-- The weighted unanchored Sobolev space `F` over `ℝ^s`, realized as the reproducing kernel
Hilbert space `RKHS.OfKernel` generated by the Nichols--Kuo kernel `sobolevKernelMatrix φ ψ γ`. -/
@[nolint defsWithUnderscore]
abbrev WeightedSobolevSpace {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ)
    [Fact (sobolevKernelMatrix φ ψ γ).PosSemidef] :=
  RKHS.OfKernel (sobolevKernelMatrix φ ψ γ)

lemma kernel_weightedSobolevSpace {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    RKHS.kernel (WeightedSobolevSpace φ ψ γ) = sobolevKernelMatrix φ ψ γ :=
  RKHS.OfKernel.kernel_ofKernel

/-- Point evaluation bound in the weighted unanchored Sobolev space:
`|f(y)| ≤ ‖f‖_F * √K(y, y)`. -/
lemma abs_apply_le_norm_mul_sqrt_kernel {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ]
    (f : WeightedSobolevSpace φ ψ γ) (y : Fin s → ℝ) :
    |f y| ≤ ‖f‖ * √(sobolevKernel φ ψ γ y y) := by
  have h := RKHS.norm_apply_le f y
  rw [Real.norm_eq_abs, kernel_weightedSobolevSpace] at h
  have hdiag : ‖sobolevKernelMatrix φ ψ γ y y‖ = sobolevKernel φ ψ γ y y := by
    have hnn : 0 ≤ sobolevKernel φ ψ γ y y := by
      refine Finset.sum_nonneg fun u _ ↦ mul_nonneg
        (IsPositiveWeights.pos (γ := γ) u).le
        (Finset.prod_nonneg fun j _ ↦ etaFactor_self_nonneg φ (ψ j) (y j))
    have heq : sobolevKernelMatrix φ ψ γ y y =
        sobolevKernel φ ψ γ y y • ContinuousLinearMap.id ℝ ℝ := rfl
    rw [heq, norm_smul, Real.norm_of_nonneg hnn]
    simp [ContinuousLinearMap.norm_id]
  simpa [hdiag] using h

/-! ### Part 4: Gilbert--Kuo--Sloan `L^2` Embedding & Integral Representer -/

/-- The finite positive constant in the Gilbert--Kuo--Sloan (2022) `L^2(ℝ^s, φ)` embedding
bound for the weighted unanchored Sobolev space:
`M = ∑_{u ⊆ {1:s}} γ_u ∏_{j ∈ u} C(φ, ψ_j)`. -/
@[nolint defsWithUnderscore]
def sobolevL2EmbeddingConst {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) : ℝ :=
  ∑ u : Finset (Fin s), γ u * ∏ j ∈ u, sobolevL2Const φ (ψ j)

lemma sobolevL2EmbeddingConst_def {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) :
    sobolevL2EmbeddingConst φ ψ γ =
      ∑ u : Finset (Fin s), γ u * ∏ j ∈ u, sobolevL2Const φ (ψ j) := by rfl

lemma sobolevL2EmbeddingConst_pos {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsPositiveWeights γ] :
    0 < sobolevL2EmbeddingConst φ ψ γ := by
  rw [sobolevL2EmbeddingConst_def]
  have hsingle : 0 < γ ∅ * ∏ j ∈ (∅ : Finset (Fin s)), sobolevL2Const φ (ψ j) := by
    rw [Finset.prod_empty, mul_one]
    exact IsPositiveWeights.pos (γ := γ) ∅
  refine lt_of_lt_of_le hsingle ?_
  exact Finset.single_le_sum (f := fun u : Finset (Fin s) ↦ γ u * ∏ j ∈ u, sobolevL2Const φ (ψ j))
    (fun u _ ↦ mul_nonneg (IsPositiveWeights.pos (γ := γ) u).le
      (Finset.prod_nonneg fun j _ ↦ sobolevL2Const_nonneg φ (ψ j)))
    (Finset.mem_univ (∅ : Finset (Fin s)))

private lemma indicator_Iic_compl_add (c1 c2 t : ℝ) :
    (fun y : ℝ ↦ if y ≤ t then c1 else c2) =
      fun y ↦ (Iic t).indicator (fun _ ↦ c1) y + (Iic t)ᶜ.indicator (fun _ ↦ c2) y := by
  ext y
  by_cases hy : y ≤ t
  · have hmem : y ∈ Iic t := mem_Iic.mpr hy
    have hnot : y ∉ (Iic t)ᶜ := fun h ↦ h hmem
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), indicator_of_mem hmem,
      indicator_of_notMem hnot, add_zero]
  · have hnot : y ∉ Iic t := fun h ↦ hy (mem_Iic.mp h)
    have hmem : y ∈ (Iic t)ᶜ := mem_compl hnot
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), indicator_of_notMem hnot,
      indicator_of_mem hmem, zero_add]

lemma integral_etaFactor_diag_density {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) :
    Integrable (fun y ↦ etaFactor φ (ψ j) y y) (densityMeasure φ) ∧
      ∫ y, etaFactor φ (ψ j) y y ∂(densityMeasure φ) = sobolevL2Const φ (ψ j) := by
  let f : ℝ × ℝ → ℝ := fun p ↦
    (cdf (densityMeasure φ) p.2 - if p.1 ≤ p.2 then 1 else 0) ^ 2 / (ψ j p.2) ^ 2
  have hle_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hf_meas : Measurable f := by
    have hind : Measurable (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then (1 : ℝ) else 0) :=
      measurable_const.ite hle_set measurable_const
    exact ((((continuous_cdf_densityMeasure φ).measurable.comp measurable_snd).sub hind).pow_const
      2).div (((IsPositiveWeight.measurable (ψ := ψ) j).comp measurable_snd).pow_const 2)
  have hf_nn : ∀ p : ℝ × ℝ, 0 ≤ f p := fun p ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have htonelli : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (f p) ∂((densityMeasure φ).prod volume) =
      ∫⁻ t, ∫⁻ y, ENNReal.ofReal (f (y, t)) ∂(densityMeasure φ) ∂volume :=
    lintegral_prod_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p))
      (hf_meas.ennreal_ofReal.aemeasurable)
  have hinner_eq : ∀ t : ℝ, ∫⁻ y, ENNReal.ofReal (f (y, t)) ∂(densityMeasure φ) =
      ENNReal.ofReal
        (cdf (densityMeasure φ) t * (1 - cdf (densityMeasure φ) t) / (ψ j t) ^ 2) := by
    intro t
    have hind_y : (fun y ↦ f (y, t)) =
        fun y ↦ (Iic t).indicator (fun _ ↦ (cdf (densityMeasure φ) t - 1) ^ 2 / (ψ j t) ^ 2) y +
          (Iic t)ᶜ.indicator (fun _ ↦ (cdf (densityMeasure φ) t) ^ 2 / (ψ j t) ^ 2) y := by
      rw [← indicator_Iic_compl_add]
      ext y
      by_cases hy : y ≤ t
      · simp [f, hy]
      · simp [f, hy]
    have hm1 : Measurable (fun y ↦
        ENNReal.ofReal ((Iic t).indicator
          (fun _ ↦ (cdf (densityMeasure φ) t - 1) ^ 2 / (ψ j t) ^ 2) y)) :=
      (measurable_const.indicator measurableSet_Iic).ennreal_ofReal
    have hof : (fun y ↦ ENNReal.ofReal (f (y, t))) =
        fun y ↦ ENNReal.ofReal ((Iic t).indicator
          (fun _ ↦ (cdf (densityMeasure φ) t - 1) ^ 2 / (ψ j t) ^ 2) y) +
        ENNReal.ofReal ((Iic t)ᶜ.indicator
          (fun _ ↦ (cdf (densityMeasure φ) t) ^ 2 / (ψ j t) ^ 2) y) := by
      ext y
      rw [congrFun hind_y y, ENNReal.ofReal_add]
      · exact indicator_nonneg (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) _
      · exact indicator_nonneg (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) _
    rw [hof, lintegral_add_left hm1]
    have hl1 : ∫⁻ y, ENNReal.ofReal ((Iic t).indicator
          (fun _ ↦ (cdf (densityMeasure φ) t - 1) ^ 2 / (ψ j t) ^ 2) y) ∂(densityMeasure φ) =
        ENNReal.ofReal ((cdf (densityMeasure φ) t - 1) ^ 2 / (ψ j t) ^ 2) *
          (densityMeasure φ) (Iic t) := by
      have hind_of : (fun y ↦ ENNReal.ofReal ((Iic t).indicator
          (fun _ ↦ (cdf (densityMeasure φ) t - 1) ^ 2 / (ψ j t) ^ 2) y)) =
          (Iic t).indicator (fun _ ↦
            ENNReal.ofReal ((cdf (densityMeasure φ) t - 1) ^ 2 / (ψ j t) ^ 2)) := by
        ext y
        by_cases hy : y ∈ Iic t
        · simp [indicator_of_mem hy]
        · simp [indicator_of_notMem hy]
      rw [hind_of, lintegral_indicator measurableSet_Iic, setLIntegral_const]
    have hl2 : ∫⁻ y, ENNReal.ofReal ((Iic t)ᶜ.indicator
          (fun _ ↦ (cdf (densityMeasure φ) t) ^ 2 / (ψ j t) ^ 2) y) ∂(densityMeasure φ) =
        ENNReal.ofReal ((cdf (densityMeasure φ) t) ^ 2 / (ψ j t) ^ 2) *
          (densityMeasure φ) (Iic t)ᶜ := by
      have hind_of : (fun y ↦ ENNReal.ofReal ((Iic t)ᶜ.indicator
          (fun _ ↦ (cdf (densityMeasure φ) t) ^ 2 / (ψ j t) ^ 2) y)) =
          (Iic t)ᶜ.indicator (fun _ ↦
            ENNReal.ofReal ((cdf (densityMeasure φ) t) ^ 2 / (ψ j t) ^ 2)) := by
        ext y
        by_cases hy : y ∈ (Iic t)ᶜ
        · rw [indicator_of_mem hy, indicator_of_mem hy]
        · rw [indicator_of_notMem hy, indicator_of_notMem hy, ENNReal.ofReal_zero]
      rw [hind_of, lintegral_indicator measurableSet_Iic.compl, setLIntegral_const]
    rw [hl1, hl2]
    have hm_Iic : (densityMeasure φ) (Iic t) = ENNReal.ofReal (cdf (densityMeasure φ) t) := by
      rw [cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hm_compl : (densityMeasure φ) (Iic t)ᶜ =
        ENNReal.ofReal (1 - cdf (densityMeasure φ) t) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (densityMeasure φ) (Iic t)ᶜ),
        ← measureReal_def, measureReal_compl measurableSet_Iic,
        measureReal_def, measure_univ, ENNReal.toReal_one, ← cdf_eq_real]
    rw [hm_Iic, hm_compl, ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (sq_nonneg _)),
      ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (sq_nonneg _)),
      ← ENNReal.ofReal_add (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
          (cdf_densityMeasure_nonneg φ t))
        (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
          (sub_nonneg.mpr (cdf_densityMeasure_le_one φ t)))]
    congr 1
    ring
  have hconst_int := integrable_sobolevL2Const (φ := φ) (ψ := ψ) j
  have hlin_fin : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (f p) ∂((densityMeasure φ).prod volume) < ⊤ := by
    rw [htonelli]
    simp_rw [hinner_eq]
    have hnn_const : ∀ t, 0 ≤ cdf (densityMeasure φ) t *
        (1 - cdf (densityMeasure φ) t) / (ψ j t) ^ 2 := fun t ↦
      div_nonneg (mul_nonneg (cdf_densityMeasure_nonneg φ t)
        (sub_nonneg.mpr (cdf_densityMeasure_le_one φ t))) (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hconst_int (ae_of_all _ hnn_const)]
    exact ENNReal.ofReal_lt_top
  have hf_int : Integrable f ((densityMeasure φ).prod volume) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun p : ℝ × ℝ ↦ ‖f p‖ₑ) = fun p ↦ ENNReal.ofReal (f p) := by
      ext p
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn p)]
    rw [heq]
    exact hlin_fin
  have hmargin : Integrable (fun y ↦ ∫ t, f (y, t)) (densityMeasure φ) :=
    hf_int.integral_prod_left
  have hfun_eta : (fun y ↦ etaFactor φ (ψ j) y y) = fun y ↦ ∫ t, f (y, t) := by
    ext y
    rw [etaFactor_def]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp [f]
    ring
  refine ⟨hfun_eta ▸ hmargin, ?_⟩
  rw [hfun_eta, ← integral_prod f hf_int, integral_prod_symm f hf_int, sobolevL2Const_def]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have hind_y : (fun y ↦ f (y, t)) =
      fun y ↦ (Iic t).indicator (fun _ ↦ (cdf (densityMeasure φ) t - 1) ^ 2 / (ψ j t) ^ 2) y +
        (Iic t)ᶜ.indicator (fun _ ↦ (cdf (densityMeasure φ) t) ^ 2 / (ψ j t) ^ 2) y := by
    rw [← indicator_Iic_compl_add]
    ext y
    by_cases hy : y ≤ t
    · simp [f, hy]
    · simp [f, hy]
  dsimp only
  rw [hind_y, integral_add]
  · rw [integral_indicator measurableSet_Iic, integral_indicator measurableSet_Iic.compl]
    simp only [setIntegral_const, smul_eq_mul]
    have hμ1 : (densityMeasure φ).real (Iic t) = cdf (densityMeasure φ) t :=
      (cdf_eq_real (densityMeasure φ) t).symm
    have hμ2 : (densityMeasure φ).real (Iic t)ᶜ = 1 - cdf (densityMeasure φ) t := by
      rw [measureReal_compl measurableSet_Iic, measureReal_def, measure_univ, ENNReal.toReal_one,
        hμ1]
    rw [hμ1, hμ2]
    ring
  · exact (integrableOn_const (C := (cdf (densityMeasure φ) t - 1) ^ 2 / (ψ j t) ^ 2)
      (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Iic
  · exact (integrableOn_const (C := (cdf (densityMeasure φ) t) ^ 2 / (ψ j t) ^ 2)
      (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Iic.compl

lemma integrable_etaFactor_diag_prodDensity {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (u : Finset (Fin s)) :
    Integrable (fun y : Fin s → ℝ ↦ ∏ j ∈ u, etaFactor φ (ψ j) (y j) (y j))
      (prodDensityMeasure s φ) ∧
      ∫ y : Fin s → ℝ, (∏ j ∈ u, etaFactor φ (ψ j) (y j) (y j))
        ∂(prodDensityMeasure s φ) = ∏ j ∈ u, sobolevL2Const φ (ψ j) := by
  let g : Fin s → ℝ → ℝ := fun j r ↦
    if j ∈ u then etaFactor φ (ψ j) r r else 1
  have hfactor : (fun y : Fin s → ℝ ↦ ∏ j ∈ u, etaFactor φ (ψ j) (y j) (y j)) =
      fun y : Fin s → ℝ ↦ ∏ j : Fin s, g j (y j) := by
    ext y
    rw [← Finset.prod_filter (p := fun j ↦ j ∈ u)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hg_int : ∀ j : Fin s, Integrable (g j) (densityMeasure φ) := by
    intro j
    by_cases hj : j ∈ u
    · simpa [g, hj] using (integral_etaFactor_diag_density (φ := φ) (ψ := ψ) j).1
    · simp only [g, hj, ↓reduceIte]
      exact integrable_const (1 : ℝ)
  have hprod_int : Integrable (fun y : Fin s → ℝ ↦ ∏ j : Fin s, g j (y j))
      (prodDensityMeasure s φ) := by
    rw [prodDensityMeasure_def]
    exact Integrable.fintype_prod_dep hg_int
  refine ⟨hfactor ▸ hprod_int, ?_⟩
  rw [hfactor, prodDensityMeasure_def, integral_fintype_prod_eq_prod]
  have heq : (∏ j : Fin s, ∫ r, g j r ∂(densityMeasure φ)) =
      ∏ j : Fin s, if j ∈ u then sobolevL2Const φ (ψ j) else 1 := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ u
    · simp [g, hj, (integral_etaFactor_diag_density (φ := φ) (ψ := ψ) j).2]
    · simp [g, hj]
  rw [heq]
  simp only [Finset.prod_ite_mem, Finset.univ_inter]

lemma integrable_sobolevKernel_diag_prodDensity {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [StrongerCondition φ ψ] :
    Integrable (fun y : Fin s → ℝ ↦ sobolevKernel φ ψ γ y y) (prodDensityMeasure s φ) ∧
      ∫ y : Fin s → ℝ, sobolevKernel φ ψ γ y y ∂(prodDensityMeasure s φ) =
        sobolevL2EmbeddingConst φ ψ γ := by
  have hterm : ∀ u : Finset (Fin s), Integrable
      (fun y : Fin s → ℝ ↦ γ u * ∏ j ∈ u, etaFactor φ (ψ j) (y j) (y j))
      (prodDensityMeasure s φ) := fun u ↦
    (integrable_etaFactor_diag_prodDensity (φ := φ) (ψ := ψ) u).1.const_mul (γ u)
  have hsum : (fun y : Fin s → ℝ ↦ sobolevKernel φ ψ γ y y) =
      fun y ↦ ∑ u : Finset (Fin s), γ u * ∏ j ∈ u, etaFactor φ (ψ j) (y j) (y j) := rfl
  refine ⟨integrable_finsetSum _ fun u _ ↦ hterm u, ?_⟩
  rw [hsum, integral_finsetSum _ fun u _ ↦ hterm u, sobolevL2EmbeddingConst_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_const_mul, (integrable_etaFactor_diag_prodDensity (φ := φ) (ψ := ψ) u).2]

private lemma measurable_etaFactor_right {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] (j : Fin s) (x : ℝ) :
    Measurable (fun y : ℝ ↦ etaFactor φ (ψ j) x y) := by
  have hle_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦
      (cdf (densityMeasure φ) p.2 - if x ≤ p.2 then 1 else 0) *
      (cdf (densityMeasure φ) p.2 - if p.1 ≤ p.2 then 1 else 0) / (ψ j p.2) ^ 2) := by
    have hx_ind : Measurable (fun p : ℝ × ℝ ↦ if x ≤ p.2 then (1 : ℝ) else 0) :=
      (measurable_const.ite measurableSet_Ici measurable_const).comp measurable_snd
    have hy_ind : Measurable (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then (1 : ℝ) else 0) :=
      measurable_const.ite hle_set measurable_const
    have hcdf : Measurable (fun p : ℝ × ℝ ↦ cdf (densityMeasure φ) p.2) :=
      (continuous_cdf_densityMeasure φ).measurable.comp measurable_snd
    exact ((hcdf.sub hx_ind).mul (hcdf.sub hy_ind)).div
      (((IsPositiveWeight.measurable (ψ := ψ) j).comp measurable_snd).pow_const 2)
  simpa only [etaFactor_def] using hf_meas.stronglyMeasurable.integral_prod_right'.measurable

lemma aestronglyMeasurable_weightedSobolevSpace {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ]
    (f : WeightedSobolevSpace φ ψ γ) :
    AEStronglyMeasurable f (prodDensityMeasure s φ) := by
  let _ : Fact (sobolevKernelMatrix φ ψ γ).PosSemidef :=
    factPosSemidefSobolevKernelMatrix φ ψ γ
  have hkern_meas : ∀ x : Fin s → ℝ,
      Measurable (fun y : Fin s → ℝ ↦ sobolevKernel φ ψ γ x y) := by
    intro x
    refine Finset.measurable_sum _ fun u _ ↦ measurable_const.mul ?_
    exact Finset.measurable_prod _ fun j _ ↦
      (measurable_etaFactor_right (φ := φ) (ψ := ψ) j (x j)).comp (measurable_pi_apply j)
  have hkerFun_meas : ∀ (x : Fin s → ℝ) (v : ℝ),
      AEStronglyMeasurable (RKHS.kerFun (WeightedSobolevSpace φ ψ γ) x v)
        (prodDensityMeasure s φ) := by
    intro x v
    have heq : ⇑(RKHS.kerFun (WeightedSobolevSpace φ ψ γ) x v) =
        fun y ↦ v * sobolevKernel φ ψ γ x y := by
      ext y
      rw [RKHS.kerFun_apply, kernel_weightedSobolevSpace, sobolevKernelMatrix_apply,
        sobolevKernel_symm, mul_comm]
    rw [heq]
    exact (measurable_const.mul (hkern_meas x)).aestronglyMeasurable
  have hspan_meas : ∀ g ∈ Submodule.span ℝ
      {RKHS.kerFun (WeightedSobolevSpace φ ψ γ) x v | (x : Fin s → ℝ) (v : ℝ)},
      AEStronglyMeasurable g (prodDensityMeasure s φ) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨x, v, rfl⟩
      exact hkerFun_meas x v
    | zero =>
      rw [RKHS.coe_zero]
      exact aestronglyMeasurable_const
    | add a b _ _ ha hb =>
      rw [RKHS.coe_add]
      exact ha.add hb
    | smul c a _ ha =>
      rw [RKHS.coe_smul]
      exact ha.const_mul c
  have hf_mem : f ∈ closure (Submodule.span ℝ
      {RKHS.kerFun (WeightedSobolevSpace φ ψ γ) x v | (x : Fin s → ℝ) (v : ℝ)} :
      Set (WeightedSobolevSpace φ ψ γ)) := by
    have hdense := RKHS.kerFun_dense (𝕜 := ℝ) (H := WeightedSobolevSpace φ ψ γ)
    change f ∈ (Submodule.topologicalClosure (Submodule.span ℝ
      {RKHS.kerFun (WeightedSobolevSpace φ ψ γ) x v | (x : Fin s → ℝ) (v : ℝ)}))
    rw [hdense]
    trivial
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hf_mem
  have hpt : ∀ᵐ y ∂(prodDensityMeasure s φ),
      Filter.Tendsto (fun n ↦ (seq n) y) Filter.atTop (nhds (f y)) := by
    refine ae_of_all _ fun y ↦ ?_
    exact ((RKHS.continuous_eval_const (𝕜 := ℝ) (H := WeightedSobolevSpace φ ψ γ) y).tendsto
      f).comp hseq_lim
  exact aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun n ↦ hspan_meas (seq n) (hseq_mem n))
    hpt

/-- **Gilbert--Kuo--Sloan `L^2` embedding theorem** for the weighted unanchored Sobolev space
`WeightedSobolevSpace φ ψ γ`: every `f ∈ F` is square-integrable with respect to
`prodDensityMeasure s φ` and satisfies
`∫ f(y)^2 ∏ φ(y_j) dy ≤ sobolevL2EmbeddingConst φ ψ γ * ‖f‖_F^2`. -/
theorem memLp_two_weightedSobolevSpace {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ]
    (f : WeightedSobolevSpace φ ψ γ) :
    MemLp f 2 (prodDensityMeasure s φ) := by
  let _ : Fact (sobolevKernelMatrix φ ψ γ).PosSemidef :=
    factPosSemidefSobolevKernelMatrix φ ψ γ
  rw [memLp_two_iff_integrable_sq (aestronglyMeasurable_weightedSobolevSpace f)]
  have hdiag_int := (integrable_sobolevKernel_diag_prodDensity φ ψ γ).1.const_mul (‖f‖ ^ 2)
  refine hdiag_int.mono' ((aestronglyMeasurable_weightedSobolevSpace f).pow 2)
    (ae_of_all _ fun y ↦ ?_)
  have hpt := abs_apply_le_norm_mul_sqrt_kernel f y
  have hnn : 0 ≤ sobolevKernel φ ψ γ y y := by
    refine Finset.sum_nonneg fun u _ ↦ mul_nonneg (IsPositiveWeights.pos (γ := γ) u).le
      (Finset.prod_nonneg fun j _ ↦ etaFactor_self_nonneg φ (ψ j) (y j))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    (f y) ^ 2 = |f y| ^ 2 := (sq_abs _).symm
    _ ≤ (‖f‖ * √(sobolevKernel φ ψ γ y y)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hpt 2
    _ = ‖f‖ ^ 2 * sobolevKernel φ ψ γ y y := by
      rw [mul_pow, Real.sq_sqrt hnn]

theorem l2_norm_sq_le_weightedSobolev {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ]
    (f : WeightedSobolevSpace φ ψ γ) :
    ∫ y, (f y) ^ 2 ∂(prodDensityMeasure s φ) ≤
      sobolevL2EmbeddingConst φ ψ γ * ‖f‖ ^ 2 := by
  let _ : Fact (sobolevKernelMatrix φ ψ γ).PosSemidef :=
    factPosSemidefSobolevKernelMatrix φ ψ γ
  have hker_int := integrable_sobolevKernel_diag_prodDensity φ ψ γ
  have hf2 : Integrable (fun y ↦ (f y) ^ 2) (prodDensityMeasure s φ) :=
    (memLp_two_weightedSobolevSpace f).integrable_sq
  calc
    ∫ y, (f y) ^ 2 ∂(prodDensityMeasure s φ)
        ≤ ∫ y, ‖f‖ ^ 2 * sobolevKernel φ ψ γ y y ∂(prodDensityMeasure s φ) := by
      refine integral_mono hf2 (hker_int.1.const_mul (‖f‖ ^ 2)) fun y ↦ ?_
      have hpt := abs_apply_le_norm_mul_sqrt_kernel f y
      have hnn : 0 ≤ sobolevKernel φ ψ γ y y := by
        refine Finset.sum_nonneg fun u _ ↦ mul_nonneg (IsPositiveWeights.pos (γ := γ) u).le
          (Finset.prod_nonneg fun j _ ↦ etaFactor_self_nonneg φ (ψ j) (y j))
      calc
        (f y) ^ 2 = |f y| ^ 2 := (sq_abs _).symm
        _ ≤ (‖f‖ * √(sobolevKernel φ ψ γ y y)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hpt 2
        _ = ‖f‖ ^ 2 * sobolevKernel φ ψ γ y y := by rw [mul_pow, Real.sq_sqrt hnn]
    _ = ‖f‖ ^ 2 * ∫ y, sobolevKernel φ ψ γ y y ∂(prodDensityMeasure s φ) :=
      integral_const_mul _ _
    _ = sobolevL2EmbeddingConst φ ψ γ * ‖f‖ ^ 2 := by rw [hker_int.2, mul_comm]

theorem integrable_weightedSobolevSpace {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ]
    (f : WeightedSobolevSpace φ ψ γ) :
    Integrable f (prodDensityMeasure s φ) :=
  ((memLp_two_weightedSobolevSpace f).mono_exponent (p := 1) (q := 2) (by norm_num)).integrable
    le_rfl

theorem integrable_comp_invTransform_weightedSobolevSpace {s : ℕ} {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ]
    (f : WeightedSobolevSpace φ ψ γ) :
    IntegrableOn (fun x ↦ f (invTransform φ x)) (QMC.unitCube s) volume := by
  have hmp := measurePreserving_invTransform s φ
  exact hmp.integrable_comp_of_integrable (integrable_weightedSobolevSpace f)

/-- Continuous linear integration functional `I_φ(f) = ∫ f(y) ∏ φ(y_j) dy` on
`WeightedSobolevSpace φ ψ γ`, bundled by continuity from the `L^2` embedding bound. -/
@[nolint defsWithUnderscore]
def sobolevIntegralCLM {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    WeightedSobolevSpace φ ψ γ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ y, f y ∂(prodDensityMeasure s φ)
      map_add' := fun f g ↦ by
        simp only [RKHS.coe_add, Pi.add_apply]
        exact integral_add (integrable_weightedSobolevSpace f)
          (integrable_weightedSobolevSpace g)
      map_smul' := fun c f ↦ by
        simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c f }
    (√(sobolevL2EmbeddingConst φ ψ γ))
    fun f ↦ by
      let _ : Fact (sobolevKernelMatrix φ ψ γ).PosSemidef :=
        factPosSemidefSobolevKernelMatrix φ ψ γ
      have hf2 := memLp_two_weightedSobolevSpace f
      have hone2 : MemLp (fun _ : Fin s → ℝ ↦ (1 : ℝ)) 2 (prodDensityMeasure s φ) :=
        memLp_const (1 : ℝ)
      have hpq : (2 : ℝ).HolderConjugate 2 :=
        Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have hholder := integral_mul_norm_le_Lp_mul_Lq hpq
        (by simpa using hf2) (by simpa using hone2)
      have hleft : |∫ y, f y ∂(prodDensityMeasure s φ)| ≤
          ∫ y, ‖f y‖ * ‖(1 : ℝ)‖ ∂(prodDensityMeasure s φ) := by
        calc
          |∫ y, f y ∂(prodDensityMeasure s φ)|
              = ‖∫ y, f y ∂(prodDensityMeasure s φ)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ y, ‖f y‖ ∂(prodDensityMeasure s φ) := norm_integral_le_integral_norm _
          _ = ∫ y, ‖f y‖ * ‖(1 : ℝ)‖ ∂(prodDensityMeasure s φ) := by simp
      have h1_int : ∫ y : Fin s → ℝ, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂(prodDensityMeasure s φ) = 1 := by
        simp [measureReal_def]
      have hright : (∫ y, ‖f y‖ ^ (2 : ℝ) ∂(prodDensityMeasure s φ)) ^ (1 / (2 : ℝ)) *
          (∫ y : Fin s → ℝ, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂(prodDensityMeasure s φ)) ^ (1 / (2 : ℝ)) =
          √(∫ y, (f y) ^ 2 ∂(prodDensityMeasure s φ)) := by
        rw [h1_int, Real.one_rpow, mul_one, Real.sqrt_eq_rpow]
        refine congrArg (· ^ (1 / (2 : ℝ))) ?_
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        have hsq : ‖f y‖ ^ (2 : ℝ) = (f y) ^ 2 := by
          rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
        exact hsq
      have hsq : |∫ y, f y ∂(prodDensityMeasure s φ)| ≤
          √(∫ y, (f y) ^ 2 ∂(prodDensityMeasure s φ)) :=
        hleft.trans (hholder.trans_eq hright)
      have hemb := Real.sqrt_le_sqrt (l2_norm_sq_le_weightedSobolev f)
      rw [Real.sqrt_mul (sobolevL2EmbeddingConst_pos φ ψ γ).le,
        Real.sqrt_sq (norm_nonneg _)] at hemb
      rw [Real.norm_eq_abs]
      exact hsq.trans hemb

@[simp]
lemma sobolevIntegralCLM_apply {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ]
    (f : WeightedSobolevSpace φ ψ γ) :
    sobolevIntegralCLM φ ψ γ f = ∫ y, f y ∂(prodDensityMeasure s φ) := by rfl

/-- Riesz representer `h_* ∈ WeightedSobolevSpace φ ψ γ` of the integration functional
`I_φ` (`sobolevIntegralCLM`). -/
@[nolint defsWithUnderscore]
def integralRepresenter {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    WeightedSobolevSpace φ ψ γ :=
  (InnerProductSpace.toDual ℝ (WeightedSobolevSpace φ ψ γ)).symm (sobolevIntegralCLM φ ψ γ)

lemma integralRepresenter_inner {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ]
    (f : WeightedSobolevSpace φ ψ γ) :
    ⟪integralRepresenter φ ψ γ, f⟫_ℝ = ∫ y, f y ∂(prodDensityMeasure s φ) := by
  let _ : Fact (sobolevKernelMatrix φ ψ γ).PosSemidef :=
    factPosSemidefSobolevKernelMatrix φ ψ γ
  rw [integralRepresenter, InnerProductSpace.toDual_symm_apply]
  rfl

lemma integralRepresenter_norm_le {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    ‖integralRepresenter φ ψ γ‖ ≤ √(sobolevL2EmbeddingConst φ ψ γ) := by
  let _ : Fact (sobolevKernelMatrix φ ψ γ).PosSemidef :=
    factPosSemidefSobolevKernelMatrix φ ψ γ
  rw [integralRepresenter, LinearIsometryEquiv.norm_map]
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Explicit Riesz representer identity: `h_*(y) = ∫ K(y, x) ∏ φ(x_j) dx`. -/
lemma integralRepresenter_apply {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ]
    (y : Fin s → ℝ) :
    integralRepresenter φ ψ γ y = ∫ x, sobolevKernel φ ψ γ y x ∂(prodDensityMeasure s φ) := by
  let _ : Fact (sobolevKernelMatrix φ ψ γ).PosSemidef :=
    factPosSemidefSobolevKernelMatrix φ ψ γ
  have h1 : integralRepresenter φ ψ γ y =
      ⟪RKHS.kerFun (WeightedSobolevSpace φ ψ γ) y 1, integralRepresenter φ ψ γ⟫_ℝ := by
    rw [RKHS.kerFun_inner, real_inner_comm]
    simp
  rw [h1, real_inner_comm, integralRepresenter_inner]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [RKHS.kerFun_apply, kernel_weightedSobolevSpace, sobolevKernelMatrix_apply,
    sobolevKernel_symm, mul_one]

/-! ### Part 5: ANOVA Term Decomposition and Canonical Instantiation -/

/-- The coordinatewise subset-`u` ANOVA kernel `K_u(x, y) = γ_u ∏_{j ∈ u} η_j(x_j, y_j)`
as a positive-semidefinite operator-valued kernel matrix on `(Fin s → ℝ)`. -/
@[nolint defsWithUnderscore]
def sobolevTermKernelMatrix {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) (u : Finset (Fin s)) :
    Matrix (Fin s → ℝ) (Fin s → ℝ) (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y ↦
    (γ u * ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j)) • ContinuousLinearMap.id ℝ ℝ

@[simp]
lemma sobolevTermKernelMatrix_apply {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) (u : Finset (Fin s)) (x y : Fin s → ℝ) (v : ℝ) :
    sobolevTermKernelMatrix φ ψ γ u x y v =
      (γ u * ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j)) * v := by
  simp [sobolevTermKernelMatrix]

lemma posSemidef_sobolevTermKernelMatrix {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) (u : Finset (Fin s)) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    (sobolevTermKernelMatrix φ ψ γ u).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
      sobolevTermKernelMatrix, Matrix.of_apply, ContinuousLinearMap.adjoint_id,
      star_smul, star_trivial]
    have hp : (∏ j ∈ u, etaFactor φ (ψ j) (y j) (x j)) =
        ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j) :=
      Finset.prod_congr rfl fun j _ ↦ etaFactor_symm φ (ψ j) (y j) (x j)
    simp [hp]
  · simp only [RCLike.re_to_real, sobolevTermKernelMatrix_apply, inner, star_trivial]
    have hsplit : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
        w' * ((γ u * ∏ j ∈ u, etaFactor φ (ψ j) (x' j) (x j)) * w)) =
        γ u * (vv.sum fun x wx ↦ vv.sum fun y wy ↦
          wx * wy * ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j)) := by
      simp_rw [Finsupp.sum]
      calc
        ∑ x ∈ vv.support, ∑ y ∈ vv.support,
            vv y * ((γ u * ∏ j ∈ u, etaFactor φ (ψ j) (y j) (x j)) * vv x) =
            ∑ x ∈ vv.support, ∑ y ∈ vv.support,
              γ u * (vv x * vv y * ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j)) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          have hp : (∏ j ∈ u, etaFactor φ (ψ j) (y j) (x j)) =
              ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j) :=
            Finset.prod_congr rfl fun j _ ↦ etaFactor_symm φ (ψ j) (y j) (x j)
          rw [hp]
          ring
        _ = γ u * ∑ x ∈ vv.support, ∑ y ∈ vv.support,
              vv x * vv y * ∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
    rw [hsplit]
    exact mul_nonneg (IsPositiveWeights.pos (γ := γ) u).le
      (prod_etaFactor_sum_nonneg u vv)

instance factPosSemidefSobolevTermKernelMatrix {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) (u : Finset (Fin s)) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    Fact (sobolevTermKernelMatrix φ ψ γ u).PosSemidef :=
  ⟨posSemidef_sobolevTermKernelMatrix φ ψ γ u⟩

/-- The `u`-th unanchored ANOVA component Hilbert space `F_u` generated by
`K_u(x, y) = γ_u ∏_{j ∈ u} η_j(x_j, y_j)`. -/
@[nolint defsWithUnderscore]
abbrev sobolevTerm {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) (u : Finset (Fin s))
    [Fact (sobolevTermKernelMatrix φ ψ γ u).PosSemidef] :=
  RKHS.OfKernel (sobolevTermKernelMatrix φ ψ γ u)

/-- Sum decomposition of the Sobolev reproducing kernel over all coordinate subsets
`u : Finset (Fin s)`: `K = ∑ u, K_u`. -/
lemma sobolevKernelMatrix_eq_sum {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) :
    sobolevKernelMatrix φ ψ γ = ∑ u : Finset (Fin s), sobolevTermKernelMatrix φ ψ γ u := by
  ext x y
  simp [sobolevKernelMatrix, sobolevTermKernelMatrix, sobolevKernel_def, Matrix.sum_apply,
    Finset.sum_smul]

/-- Canonical non-degenerate benchmark witness: the uniform density `φ = 1_{[0,1]}` with
unit weight `ψ_j(y) = 1` satisfies `IsProbDensity`, `IsPositiveWeight`, `StrongerCondition`,
and positive `sobolevL2EmbeddingConst`. -/
@[nolint defsWithUnderscore]
def uniformDensity : ℝ → ℝ :=
  (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)

lemma isProbDensity_uniformDensity : IsProbDensity uniformDensity where
  nonneg y := indicator_nonneg (fun _ _ ↦ zero_le_one) y
  measurable := measurable_const.indicator measurableSet_Icc
  integral_eq_one := by
    rw [uniformDensity, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le zero_le_one]
    norm_num

lemma isPositiveWeight_constOne (s : ℕ) : IsPositiveWeight (fun (_ : Fin s) (_ : ℝ) ↦ (1 : ℝ)) where
  pos _ _ := zero_lt_one
  measurable _ := measurable_const

lemma isPositiveWeights_constOne (s : ℕ) :
    IsPositiveWeights (fun (_ : Finset (Fin s)) ↦ (1 : ℝ)) where
  pos _ := zero_lt_one

lemma strongerCondition_uniformDensity_constOne (s : ℕ) :
    StrongerCondition uniformDensity (fun (_ : Fin s) (_ : ℝ) ↦ (1 : ℝ)) where
  integrableOn_Iic _ c := by
    let _ : IsProbDensity uniformDensity := isProbDensity_uniformDensity
    have hc_meas : Measurable
        (fun y : ℝ ↦ cdf (densityMeasure uniformDensity) y / (1 : ℝ) ^ 2) :=
      (continuous_cdf_densityMeasure uniformDensity).measurable.div measurable_const
    have hzero_Iic : IntegrableOn
        (fun y : ℝ ↦ cdf (densityMeasure uniformDensity) y / (1 : ℝ) ^ 2) (Iic 0) volume := by
      refine (integrableOn_zero :
          IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Iic (0 : ℝ)) volume).congr_fun
        (fun y hy ↦ ?_) measurableSet_Iic
      have hcdf0 : cdf (densityMeasure uniformDensity) y = 0 := by
        rw [cdf_densityMeasure_eq_integral_Iic, uniformDensity]
        have hsub : Iic y ∩ Icc (0 : ℝ) 1 ⊆ {0} := fun t ⟨ht1, ht2⟩ ↦
          le_antisymm (le_trans ht1 (mem_Iic.mp hy)) ht2.1
        have hnull : (volume : Measure ℝ) (Iic y ∩ Icc (0 : ℝ) 1) = 0 :=
          measure_mono_null hsub (measure_singleton 0)
        rw [← integral_indicator measurableSet_Iic, integral_eq_zero_of_ae]
        have hcomp : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Iic y ∩ Icc (0 : ℝ) 1 := by
          rw [ae_iff]
          simpa only [not_not, Set.ofPred_mem_eq] using hnull
        filter_upwards [hcomp] with t ht
        by_cases hty : t ∈ Iic y
        · have htcc : t ∉ Icc (0 : ℝ) 1 := fun hcc ↦ ht ⟨hty, hcc⟩
          simp [hty, htcc]
        · simp [hty]
      simp [hcdf0]
    have hbdd_Icc : IntegrableOn
        (fun y : ℝ ↦ cdf (densityMeasure uniformDensity) y / (1 : ℝ) ^ 2)
        (Icc 0 (max 0 c)) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne)).mono'
        hc_meas.aestronglyMeasurable.restrict ?_
      filter_upwards with y
      rw [one_pow, div_one, Real.norm_of_nonneg (cdf_densityMeasure_nonneg uniformDensity y)]
      exact cdf_densityMeasure_le_one uniformDensity y
    refine (hzero_Iic.union hbdd_Icc).mono_set ?_
    intro y hy
    rcases le_or_gt y 0 with hy0 | hy0
    · exact Or.inl hy0
    · exact Or.inr ⟨hy0.le, le_trans (mem_Iic.mp hy) (le_max_right 0 c)⟩
  integrableOn_Ici _ c := by
    let _ : IsProbDensity uniformDensity := isProbDensity_uniformDensity
    have hc_meas : Measurable
        (fun y : ℝ ↦ (1 - cdf (densityMeasure uniformDensity) y) / (1 : ℝ) ^ 2) :=
      (measurable_const.sub (continuous_cdf_densityMeasure uniformDensity).measurable).div
        measurable_const
    have hzero_Ici : IntegrableOn
        (fun y : ℝ ↦ (1 - cdf (densityMeasure uniformDensity) y) / (1 : ℝ) ^ 2)
        (Ici 1) volume := by
      refine (integrableOn_zero :
          IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici (1 : ℝ)) volume).congr_fun
        (fun y hy ↦ ?_) measurableSet_Ici
      have hcdf1 : cdf (densityMeasure uniformDensity) y = 1 := by
        rw [cdf_densityMeasure_eq_integral_Iic]
        have hsub : Icc (0 : ℝ) 1 ⊆ Iic y := fun t ht ↦ le_trans ht.2 (mem_Ici.mp hy)
        have hinter : ∫ t in Iic y, uniformDensity t = ∫ t, uniformDensity t := by
          rw [← integral_indicator measurableSet_Iic]
          congr 1
          ext t
          by_cases ht : t ∈ Iic y
          · simp [ht]
          · have ht_not : t ∉ Icc (0 : ℝ) 1 := fun h ↦ ht (hsub h)
            simp [ht, uniformDensity, ht_not]
        rw [hinter]
        exact isProbDensity_uniformDensity.integral_eq_one
      simp [hcdf1]
    have hbdd_Icc : IntegrableOn
        (fun y : ℝ ↦ (1 - cdf (densityMeasure uniformDensity) y) / (1 : ℝ) ^ 2)
        (Icc (min 1 c) 1) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne)).mono'
        hc_meas.aestronglyMeasurable.restrict ?_
      filter_upwards with y
      rw [one_pow, div_one,
        Real.norm_of_nonneg (sub_nonneg.mpr (cdf_densityMeasure_le_one uniformDensity y))]
      linarith [cdf_densityMeasure_nonneg uniformDensity y]
    refine (hzero_Ici.union hbdd_Icc).mono_set ?_
    intro y hy
    rcases le_or_gt 1 y with hy1 | hy1
    · exact Or.inl hy1
    · exact Or.inr ⟨le_trans (min_le_right 1 c) (mem_Ici.mp hy), hy1.le⟩

end Papers.arxiv_2503_05334
