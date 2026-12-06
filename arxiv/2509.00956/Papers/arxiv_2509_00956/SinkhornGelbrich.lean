module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Cescon, Andrea Martin, Giancarlo
   Ferrari-Trecate, "On the Global Optimality of Linear Policies for Sinkhorn Distributionally
   Robust Linear Quadratic Control", arXiv:2509.00956 (v1), https://arxiv.org/abs/2509.00956.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.BuresFixedPoint
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Sinkhorn Discrepancy and Entropy-Regularized Gelbrich Divergence

This module formalizes the Sinkhorn discrepancy, its reference-measure decomposition, the
entropy-regularized Gelbrich divergence between positive-definite covariance matrices, and the
exact Gaussian optimal coupling and lower bound for general zero-mean distributions, under standard
Lean axioms.

## Main definitions

* `Papers.«arxiv-2509.00956».sinkhornCost` and
  `Papers.«arxiv-2509.00956».sinkhornDiscrepancy`: the entropic transport cost with reference
  `μ.prod ν` and its infimum over couplings `TauCeti.IsCoupling γ P Q`.
* `Papers.«arxiv-2509.00956».gelbrichD` and
  `Papers.«arxiv-2509.00956».entropyRegGelbrich`: the regularized Bures matrix `D_ε` and the
  entropy-regularized Gelbrich divergence `G_ε(S₁, S₂)` relative to reference covariance `S`.
* `Papers.«arxiv-2509.00956».gelbrichX` and
  `Papers.«arxiv-2509.00956».optimalSinkhornCoupling`: the optimal cross-covariance gain `X_ε`
  and joint Gaussian coupling between `N(0, S₁)` and `N(0, S₂)`.

## Main statements

* `Papers.«arxiv-2509.00956».klDiv_coupling_prod_eq_add`,
  `Papers.«arxiv-2509.00956».sinkhornCost_ref_change`, and
  `Papers.«arxiv-2509.00956».sinkhornDiscrepancy_ref_change`: relative-entropy and Sinkhorn
  reference-change identities.
* `Papers.«arxiv-2509.00956».isCoupling_optimalSinkhornCoupling`,
  `Papers.«arxiv-2509.00956».sinkhornCost_optimalSinkhornCoupling`, and
  `Papers.«arxiv-2509.00956».sinkhornDiscrepancy_gaussian_eq`: Gaussian coupling optimality and
  exact evaluation of the Sinkhorn discrepancy on centered Gaussians.
* `Papers.«arxiv-2509.00956».entropyRegGelbrich_nonneg` and
  `Papers.«arxiv-2509.00956».entropyRegGelbrich_le_sinkhornDiscrepancy`: nonnegativity of the
  entropy-regularized Gelbrich divergence and lower bound for arbitrary zero-mean second-moment
  distributions.

## Source correspondence

* Eq. (1) and Remark 1: `sinkhornCost`,
  `sinkhornDiscrepancy`, `klDiv_coupling_prod_eq_add`, `sinkhornCost_ref_change`,
  `sinkhornDiscrepancy_ref_change`.
* Definition 3 and Eq. (2): `gelbrichD`,
  `entropyRegGelbrich`, `entropyRegGelbrich_zero`, `entropyRegGelbrich_nonneg`.
* Proposition 1: `gelbrichX`, `optimalSinkhornCoupling`,
  `isCoupling_optimalSinkhornCoupling`, `sinkhornCost_optimalSinkhornCoupling`,
  `sinkhornDiscrepancy_gaussian_eq`.
* Proposition 3: `gelbrich_quadratic_pointwise`,
  `sinkhornCost_eq_mul_klDiv_add_entropyRegGelbrich`,
  `entropyRegGelbrich_le_sinkhornDiscrepancy`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2509_00956

/-! ### 1. Sinkhorn Cost, Discrepancy, and Reference-Change Identity -/

section SinkhornDefinitions

variable {d : ℕ}

/-- The entropic optimal transport objective with quadratic cost `‖x - y‖²` and regularization
weight `ε` against reference product measure `μ.prod ν`. -/
def sinkhornCost (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ) +
    ENNReal.ofReal ε * InformationTheory.klDiv γ (μ.prod ν)

/-- Definitional unfolding of `sinkhornCost`. -/
theorem sinkhornCost_def (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    sinkhornCost μ ν ε γ =
      (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ) +
        ENNReal.ofReal ε * InformationTheory.klDiv γ (μ.prod ν) := by
  rw [sinkhornCost]

/-- Evaluation of `sinkhornCost` on a joint measure `γ`. -/
@[simp, grind =]
theorem sinkhornCost_apply (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    sinkhornCost μ ν ε γ =
      (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ) +
        ENNReal.ofReal ε * InformationTheory.klDiv γ (μ.prod ν) := by
  rw [sinkhornCost]

/-- The Sinkhorn discrepancy between `P` and `Q` with regularization parameter `ε` and reference
measures `μ` and `ν`, defined as the infimum of `sinkhornCost μ ν ε γ` over couplings
`TauCeti.IsCoupling γ P Q`. -/
def sinkhornDiscrepancy (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  sInf { c : ℝ≥0∞ | ∃ γ, TauCeti.IsCoupling γ P Q ∧ c = sinkhornCost μ ν ε γ }

/-- Definitional unfolding of `sinkhornDiscrepancy`. -/
theorem sinkhornDiscrepancy_def (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    sinkhornDiscrepancy μ ν ε P Q =
      sInf { c : ℝ≥0∞ | ∃ γ, TauCeti.IsCoupling γ P Q ∧ c = sinkhornCost μ ν ε γ } := by
  rw [sinkhornDiscrepancy]

/-- Every coupling of `P` and `Q` upper-bounds `sinkhornDiscrepancy μ ν ε P Q`. -/
theorem sinkhornDiscrepancy_le_of_isCoupling
    {μ ν P Q : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.IsCoupling γ P Q) (ε : ℝ) :
    sinkhornDiscrepancy μ ν ε P Q ≤ sinkhornCost μ ν ε γ :=
  sInf_le ⟨γ, hγ, rfl⟩

/-- A lower bound valid on all couplings of `P` and `Q` lower-bounds `sinkhornDiscrepancy`. -/
theorem le_sinkhornDiscrepancy {μ ν P Q : Measure (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {a : ℝ≥0∞} (h : ∀ γ, TauCeti.IsCoupling γ P Q → a ≤ sinkhornCost μ ν ε γ) :
    a ≤ sinkhornDiscrepancy μ ν ε P Q := by
  refine le_sInf ?_
  rintro c ⟨γ, hγ, rfl⟩
  exact h γ hγ

/-- For any coupling `γ` of probability measures `P` and `Q`, the relative entropy
`klDiv γ (μ.prod ν)` splits into `klDiv γ (P.prod Q) + klDiv (P.prod Q) (μ.prod ν)`. -/
theorem klDiv_coupling_prod_eq_add
    {P Q μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hγ : TauCeti.IsCoupling γ P Q) :
    InformationTheory.klDiv γ (μ.prod ν) =
      InformationTheory.klDiv γ (P.prod Q) +
        InformationTheory.klDiv (P.prod Q) (μ.prod ν) := by
  have := hγ.isProbabilityMeasure
  rw [InformationTheory.klDiv_prod_eq_mutualInfo_add, InformationTheory.mutualInfo_def,
    hγ.fst_eq, hγ.snd_eq, add_assoc, TauCeti.klDiv_prod_prod_eq_add (by simp)]
  simp

/-- Reference-change decomposition of `sinkhornCost`: for any coupling `γ` of probability measures
`P` and `Q`, `sinkhornCost μ ν ε γ` decomposes as `sinkhornCost P Q ε γ` plus
`ENNReal.ofReal ε * klDiv (P.prod Q) (μ.prod ν)`. -/
theorem sinkhornCost_ref_change
    {P Q μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hγ : TauCeti.IsCoupling γ P Q) (ε : ℝ) :
    sinkhornCost μ ν ε γ =
      sinkhornCost P Q ε γ +
        ENNReal.ofReal ε * InformationTheory.klDiv (P.prod Q) (μ.prod ν) := by
  rw [sinkhornCost_def, sinkhornCost_def, klDiv_coupling_prod_eq_add hγ, mul_add, add_assoc]

/-- Reference-change decomposition of `sinkhornDiscrepancy` for probability measures. -/
theorem sinkhornDiscrepancy_ref_change
    {P Q μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ε : ℝ) :
    sinkhornDiscrepancy μ ν ε P Q =
      sinkhornDiscrepancy P Q ε P Q +
        ENNReal.ofReal ε * InformationTheory.klDiv (P.prod Q) (μ.prod ν) := by
  set K := ENNReal.ofReal ε * InformationTheory.klDiv (P.prod Q) (μ.prod ν)
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ hfin ↦ ?_
    have hne : sinkhornDiscrepancy P Q ε P Q ≠ ⊤ :=
      (lt_of_le_of_lt le_self_add hfin).ne
    obtain ⟨c, ⟨γ, hγ, rfl⟩, hc⟩ := sInf_lt_iff.1
      (ENNReal.lt_add_right hne (ENNReal.coe_ne_zero.2 hδ.ne'))
    calc sinkhornDiscrepancy μ ν ε P Q
        ≤ sinkhornCost μ ν ε γ := sinkhornDiscrepancy_le_of_isCoupling hγ ε
      _ = sinkhornCost P Q ε γ + K := sinkhornCost_ref_change hγ ε
      _ ≤ (sinkhornDiscrepancy P Q ε P Q + δ) + K := add_le_add_left hc.le K
      _ = sinkhornDiscrepancy P Q ε P Q + K + δ := by ac_rfl
  · exact le_sinkhornDiscrepancy fun γ hγ ↦ by
      rw [sinkhornCost_ref_change hγ ε]
      exact add_le_add_left (sinkhornDiscrepancy_le_of_isCoupling hγ ε) K

end SinkhornDefinitions

/-! ### 2. Entropy-Regularized Gelbrich Matrix and Divergence -/

section GelbrichDefinition

open scoped ContinuousFunctionalCalculus

variable {d : ℕ}

/-- The regularized Bures matrix
`D_ε = (S₁^{1/2} S₂ S₁^{1/2} + (ε² / 16) I)^{1/2}`. -/
def gelbrichD (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ +
    (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `gelbrichD`. -/
theorem gelbrichD_def (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    gelbrichD S₁ S₂ ε =
      CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ +
        (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [gelbrichD]

/-- The entropy-regularized Gelbrich divergence `G_ε(S₁, S₂)` between positive-definite
covariances `S₁` and `S₂` with reference covariance `S` and regularization parameter `ε`. -/
def entropyRegGelbrich (S S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) : ℝ :=
  S₁.trace + S₂.trace - 2 * (gelbrichD S₁ S₂ ε).trace +
    (ε / 2) * (S⁻¹ * S₂).trace +
    (ε / 2) * Real.log (S.det / S₂.det) +
    (ε / 2) * Real.log ((2 / ε) ^ d *
      (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det)

/-- Definitional unfolding of `entropyRegGelbrich`. -/
theorem entropyRegGelbrich_def (S S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    entropyRegGelbrich S S₁ S₂ ε =
      S₁.trace + S₂.trace - 2 * (gelbrichD S₁ S₂ ε).trace +
        (ε / 2) * (S⁻¹ * S₂).trace +
        (ε / 2) * Real.log (S.det / S₂.det) +
        (ε / 2) * Real.log ((2 / ε) ^ d *
          (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) := by
  rw [entropyRegGelbrich]

/-- At `ε = 0`, `entropyRegGelbrich` reduces to the squared Gelbrich distance
`Tr(S₁) + Tr(S₂) - 2 Tr((S₁^{1/2} S₂ S₁^{1/2})^{1/2})`. -/
@[simp]
theorem entropyRegGelbrich_zero (S S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    entropyRegGelbrich S S₁ S₂ 0 =
      S₁.trace + S₂.trace - 2 * (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace := by
  simp [entropyRegGelbrich_def, gelbrichD_def]

private lemma posDef_cfcSqrt {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp
    ⟨CFC.sqrt_nonneg A, hA.isStrictlyPositive.isUnit_cfcSqrt A⟩

private lemma posSemidef_gelbrichD (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    (gelbrichD S₁ S₂ ε).PosSemidef := by
  rw [gelbrichD_def]
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

private lemma isHermitian_gelbrichD (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    (gelbrichD S₁ S₂ ε).IsHermitian :=
  (posSemidef_gelbrichD S₁ S₂ ε).isHermitian

private lemma posDef_gelbrichD_inner {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (ε : ℝ) :
    (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ +
      (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hR₁ : (CFC.sqrt S₁).IsHermitian := (posDef_cfcSqrt hS₁).isHermitian
  have hunit : IsUnit (CFC.sqrt S₁) := hS₁.isStrictlyPositive.isUnit_cfcSqrt S₁
  have hstar : star (CFC.sqrt S₁) = CFC.sqrt S₁ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR₁.eq
  have hsand : (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁).PosDef := by
    simpa only [hstar] using
      (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr hS₂
  exact hsand.add_posSemidef (Matrix.PosSemidef.one.smul (by positivity))

private lemma posDef_gelbrichD {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (ε : ℝ) :
    (gelbrichD S₁ S₂ ε).PosDef := by
  rw [gelbrichD_def]
  exact posDef_cfcSqrt (posDef_gelbrichD_inner hS₁ hS₂ ε)

private lemma gelbrichD_mul_self {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (ε : ℝ) :
    gelbrichD S₁ S₂ ε * gelbrichD S₁ S₂ ε =
      CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ +
        (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [gelbrichD_def]
  exact CFC.sqrt_mul_sqrt_self _ (posDef_gelbrichD_inner hS₁ hS₂ ε).posSemidef.nonneg

private lemma posDef_gelbrichD_sub_quarter_smul {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 ≤ ε) :
    (gelbrichD S₁ S₂ ε - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hR₁ : (CFC.sqrt S₁).IsHermitian := (posDef_cfcSqrt hS₁).isHermitian
  have hunit₁ : IsUnit (CFC.sqrt S₁) := hS₁.isStrictlyPositive.isUnit_cfcSqrt S₁
  have hstar : star (CFC.sqrt S₁) = CFC.sqrt S₁ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR₁.eq
  have hsand : (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁).PosDef := by
    simpa only [hstar] using
      (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit₁).mpr hS₂
  have hle_in : algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) (ε ^ 2 / 16) ≤
      CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ + (ε ^ 2 / 16) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact le_add_of_nonneg_left hsand.posSemidef.nonneg
  have hle_D : (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ gelbrichD S₁ S₂ ε := by
    have hsqrt_eq : √(ε ^ 2 / 16) = ε / 4 := by
      rw [show ε ^ 2 / 16 = (ε / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [← Algebra.algebraMap_eq_smul_one, ← hsqrt_eq, gelbrichD_def]
    exact CFC.algebraMap_le_sqrt hle_in
  have hdiff_mul : (gelbrichD S₁ S₂ ε - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ := by
    set D := gelbrichD S₁ S₂ ε
    have hDsq := gelbrichD_mul_self hS₁ hS₂ ε
    calc (D - (ε / 4) • 1) * (D + (ε / 4) • 1)
        = D * D - (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
          module
      _ = CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ := by rw [hDsq, add_sub_cancel_right]
  have hdet_ne : (gelbrichD S₁ S₂ ε - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≠ 0 := by
    intro hzero
    have hprod : (gelbrichD S₁ S₂ ε - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det *
        (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det =
        (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁).det := by
      rw [← Matrix.det_mul, hdiff_mul]
    rw [hzero, zero_mul] at hprod
    exact hsand.det_pos.ne' hprod.symm
  exact Matrix.isStrictlyPositive_iff_posDef.mp
    ⟨sub_nonneg.mpr hle_D, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)⟩

private lemma posDef_gelbrichD_add_quarter_smul {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 ≤ ε) :
    (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  (posDef_gelbrichD hS₁ hS₂ ε).add_posSemidef
    (Matrix.PosSemidef.one.smul (by positivity))

end GelbrichDefinition

/-! ### 3. Optimal Gaussian Coupling and Gelbrich Lower Bound -/

section OptimalGaussianCoupling

variable {d : ℕ}

/-- The cross-covariance gain matrix
`X_ε = S₁^{-1/2} (D_ε - (ε / 4) I) S₁^{-1/2}` between `N(0, S₁)` and `N(0, S₂)`. -/
def gelbrichX (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (CFC.sqrt S₁)⁻¹ * (gelbrichD S₁ S₂ ε - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
    (CFC.sqrt S₁)⁻¹

/-- Definitional unfolding of `gelbrichX`. -/
theorem gelbrichX_def (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    gelbrichX S₁ S₂ ε =
      (CFC.sqrt S₁)⁻¹ * (gelbrichD S₁ S₂ ε - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        (CFC.sqrt S₁)⁻¹ := by
  rw [gelbrichX]

/-- The optimal Sinkhorn coupling between `N(0, S₁)` and `N(0, S₂)`, defined as the pushforward
under `EuclideanSpace.sumEquivProd` of the centered multivariate Gaussian on `Fin d ⊕ Fin d`
with block covariance `[S₁, S₁ X_ε; X_ε S₁, S₂]`. -/
def optimalSinkhornCoupling (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (multivariateGaussian 0
    (Matrix.fromBlocks S₁ (S₁ * gelbrichX S₁ S₂ ε)
      (gelbrichX S₁ S₂ ε * S₁) S₂)).map EuclideanSpace.sumEquivProd

/-- Definitional unfolding of `optimalSinkhornCoupling`. -/
theorem optimalSinkhornCoupling_def (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    optimalSinkhornCoupling S₁ S₂ ε =
      (multivariateGaussian 0
        (Matrix.fromBlocks S₁ (S₁ * gelbrichX S₁ S₂ ε)
          (gelbrichX S₁ S₂ ε * S₁) S₂)).map EuclideanSpace.sumEquivProd := by
  rw [optimalSinkhornCoupling]

private lemma isHermitian_gelbrichX {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef)
    (S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    (gelbrichX S₁ S₂ ε).IsHermitian := by
  rw [gelbrichX_def]
  have hR₁inv : (CFC.sqrt S₁)⁻¹.IsHermitian := (posDef_cfcSqrt hS₁).inv.isHermitian
  have hmid : (gelbrichD S₁ S₂ ε - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian :=
    (isHermitian_gelbrichD S₁ S₂ ε).sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
  have hres := Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt S₁)⁻¹ hmid
  have hct : (CFC.sqrt S₁)⁻¹ᴴ = (CFC.sqrt S₁)⁻¹ := hR₁inv.eq
  rwa [hct] at hres

private lemma posDef_gelbrichX {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 ≤ ε) :
    (gelbrichX S₁ S₂ ε).PosDef := by
  rw [gelbrichX_def]
  have hR₁inv : (CFC.sqrt S₁)⁻¹.IsHermitian := (posDef_cfcSqrt hS₁).inv.isHermitian
  have hunit : IsUnit (CFC.sqrt S₁)⁻¹ := (posDef_cfcSqrt hS₁).inv.isUnit
  have hres := (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr
    (posDef_gelbrichD_sub_quarter_smul hS₁ hS₂ hε)
  have hstar : star (CFC.sqrt S₁)⁻¹ = (CFC.sqrt S₁)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose]
    exact hR₁inv.eq
  rwa [hstar] at hres

private lemma mul_gelbrichX {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef)
    (S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    S₁ * gelbrichX S₁ S₂ ε =
      CFC.sqrt S₁ * (gelbrichD S₁ S₂ ε - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        (CFC.sqrt S₁)⁻¹ := by
  have hR₁ : (CFC.sqrt S₁).PosDef := posDef_cfcSqrt hS₁
  have hsq : CFC.sqrt S₁ * CFC.sqrt S₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  have hmul : CFC.sqrt S₁ * (CFC.sqrt S₁)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR₁.det_pos.ne')
  rw [gelbrichX_def]
  conv_lhs => lhs; rw [← hsq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt S₁) (CFC.sqrt S₁)⁻¹, hmul, Matrix.one_mul]

private lemma trace_mul_gelbrichX {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef)
    (S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    (S₁ * gelbrichX S₁ S₂ ε).trace = (gelbrichD S₁ S₂ ε).trace - (ε / 4) * d := by
  have hR₁ : (CFC.sqrt S₁).PosDef := posDef_cfcSqrt hS₁
  have hinv : (CFC.sqrt S₁)⁻¹ * CFC.sqrt S₁ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR₁.det_pos.ne')
  rw [mul_gelbrichX hS₁, Matrix.trace_mul_cycle, hinv, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin]

private lemma gelbrichX_mul_mul_gelbrichX {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (ε : ℝ) :
    gelbrichX S₁ S₂ ε * S₁ * gelbrichX S₁ S₂ ε = S₂ - (ε / 2) • gelbrichX S₁ S₂ ε := by
  have hR₁ : (CFC.sqrt S₁).PosDef := posDef_cfcSqrt hS₁
  have hsq : CFC.sqrt S₁ * CFC.sqrt S₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  have hmul : CFC.sqrt S₁ * (CFC.sqrt S₁)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR₁.det_pos.ne')
  have hinv : (CFC.sqrt S₁)⁻¹ * CFC.sqrt S₁ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR₁.det_pos.ne')
  set D := gelbrichD S₁ S₂ ε
  set R₁ := CFC.sqrt S₁
  have hDsq : D * D = R₁ * S₂ * R₁ + (ε ^ 2 / 16) • 1 := gelbrichD_mul_self hS₁ hS₂ ε
  have hmid : (D - (ε / 4) • 1) * (D - (ε / 4) • 1) =
      R₁ * S₂ * R₁ - (ε / 2) • (D - (ε / 4) • 1) := by
    calc (D - (ε / 4) • 1) * (D - (ε / 4) • 1)
        = D * D - (ε / 2) • D + (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
          module
      _ = (R₁ * S₂ * R₁ + (ε ^ 2 / 16) • 1) - (ε / 2) • D + (ε ^ 2 / 16) • 1 := by rw [hDsq]
      _ = R₁ * S₂ * R₁ - (ε / 2) • (D - (ε / 4) • 1) := by
          rw [smul_sub, smul_smul]
          module
  calc gelbrichX S₁ S₂ ε * S₁ * gelbrichX S₁ S₂ ε
      = (R₁⁻¹ * (D - (ε / 4) • 1) * R₁⁻¹) * (R₁ * R₁) *
          (R₁⁻¹ * (D - (ε / 4) • 1) * R₁⁻¹) := by
          conv_lhs => lhs; rhs; rw [← hsq]
          rw [gelbrichX_def]
    _ = R₁⁻¹ * ((D - (ε / 4) • 1) * (R₁⁻¹ * R₁) * (R₁ * R₁⁻¹) *
          (D - (ε / 4) • 1)) * R₁⁻¹ := by simp only [Matrix.mul_assoc]
    _ = R₁⁻¹ * ((D - (ε / 4) • 1) * (D - (ε / 4) • 1)) * R₁⁻¹ := by
          rw [hinv, Matrix.mul_one, hmul, Matrix.mul_one]
    _ = R₁⁻¹ * (R₁ * S₂ * R₁ - (ε / 2) • (D - (ε / 4) • 1)) * R₁⁻¹ := by rw [hmid]
    _ = (R₁⁻¹ * R₁) * S₂ * (R₁ * R₁⁻¹) -
          (ε / 2) • (R₁⁻¹ * (D - (ε / 4) • 1) * R₁⁻¹) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
    _ = S₂ - (ε / 2) • gelbrichX S₁ S₂ ε := by
          rw [hinv, hmul, Matrix.one_mul, Matrix.mul_one, gelbrichX_def]

private lemma posSemidef_fromBlocks_gelbrichX {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 ≤ ε) :
    (Matrix.fromBlocks S₁ (S₁ * gelbrichX S₁ S₂ ε)
      (gelbrichX S₁ S₂ ε * S₁) S₂).PosSemidef := by
  let _ : Invertible S₁ := hS₁.isUnit.invertible
  have hX : (gelbrichX S₁ S₂ ε).IsHermitian := isHermitian_gelbrichX hS₁ S₂ ε
  have hsym : (S₁ * gelbrichX S₁ S₂ ε)ᴴ = gelbrichX S₁ S₂ ε * S₁ := by
    rw [Matrix.conjTranspose_mul, hX.eq, hS₁.isHermitian.eq]
  rw [← hsym, Matrix.PosDef.fromBlocks₁₁ _ _ hS₁, hsym]
  have hschur : S₂ - (gelbrichX S₁ S₂ ε * S₁) * S₁⁻¹ * (S₁ * gelbrichX S₁ S₂ ε) =
      (ε / 2) • gelbrichX S₁ S₂ ε := by
    rw [Matrix.mul_assoc (gelbrichX S₁ S₂ ε) S₁ S₁⁻¹,
      Matrix.mul_nonsing_inv S₁ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne'),
      Matrix.mul_one, ← Matrix.mul_assoc, gelbrichX_mul_mul_gelbrichX hS₁ hS₂ ε, sub_sub_cancel]
  rw [hschur]
  exact (posDef_gelbrichX hS₁ hS₂ hε).posSemidef.smul (by positivity)

private lemma posDef_fromBlocks_gelbrichX {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (Matrix.fromBlocks S₁ (S₁ * gelbrichX S₁ S₂ ε)
      (gelbrichX S₁ S₂ ε * S₁) S₂).PosDef := by
  have hpsd := posSemidef_fromBlocks_gelbrichX hS₁ hS₂ hε.le
  refine hpsd.posDef_iff_det_ne_zero.mpr ?_
  let _ : Invertible S₁ := hS₁.isUnit.invertible
  rw [Matrix.det_fromBlocks₁₁]
  have hschur : S₂ - (gelbrichX S₁ S₂ ε * S₁) * ⅟S₁ * (S₁ * gelbrichX S₁ S₂ ε) =
      (ε / 2) • gelbrichX S₁ S₂ ε := by
    rw [Matrix.invOf_eq_nonsing_inv, Matrix.mul_assoc (gelbrichX S₁ S₂ ε) S₁ S₁⁻¹,
      Matrix.mul_nonsing_inv S₁ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne'),
      Matrix.mul_one, ← Matrix.mul_assoc, gelbrichX_mul_mul_gelbrichX hS₁ hS₂ ε, sub_sub_cancel]
  rw [hschur]
  exact mul_ne_zero hS₁.det_pos.ne'
    ((posDef_gelbrichX hS₁ hS₂ hε.le).smul (by positivity)).det_pos.ne'

private lemma det_fromBlocks_gelbrichX {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (Matrix.fromBlocks S₁ (S₁ * gelbrichX S₁ S₂ ε)
      (gelbrichX S₁ S₂ ε * S₁) S₂).det *
      ((2 / ε) ^ d * (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) =
      S₁.det * S₂.det := by
  let _ : Invertible S₁ := hS₁.isUnit.invertible
  have hsq : CFC.sqrt S₁ * CFC.sqrt S₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  have hdetR₁ : (CFC.sqrt S₁).det * (CFC.sqrt S₁).det = S₁.det := by
    rw [← Matrix.det_mul, hsq]
  have hXdet : (gelbrichX S₁ S₂ ε).det =
      S₁.det⁻¹ * (gelbrichD S₁ S₂ ε - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
    rw [gelbrichX_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv']
    calc (CFC.sqrt S₁).det⁻¹ * (gelbrichD S₁ S₂ ε - (ε / 4) • 1).det * (CFC.sqrt S₁).det⁻¹
        = ((CFC.sqrt S₁).det * (CFC.sqrt S₁).det)⁻¹ *
            (gelbrichD S₁ S₂ ε - (ε / 4) • 1).det := by ring
      _ = S₁.det⁻¹ * (gelbrichD S₁ S₂ ε - (ε / 4) • 1).det := by rw [hdetR₁]
  have hdiff_mul : (gelbrichD S₁ S₂ ε - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ := by
    set D := gelbrichD S₁ S₂ ε
    have hDsq := gelbrichD_mul_self hS₁ hS₂ ε
    calc (D - (ε / 4) • 1) * (D + (ε / 4) • 1)
        = D * D - (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
          module
      _ = CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ := by rw [hDsq, add_sub_cancel_right]
  have hdet_prod : (gelbrichD S₁ S₂ ε - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det *
      (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det = S₁.det * S₂.det := by
    rw [← Matrix.det_mul, hdiff_mul, Matrix.det_mul, Matrix.det_mul]
    calc (CFC.sqrt S₁).det * S₂.det * (CFC.sqrt S₁).det
        = ((CFC.sqrt S₁).det * (CFC.sqrt S₁).det) * S₂.det := by ring
      _ = S₁.det * S₂.det := by rw [hdetR₁]
  have hschur : S₂ - (gelbrichX S₁ S₂ ε * S₁) * ⅟S₁ * (S₁ * gelbrichX S₁ S₂ ε) =
      (ε / 2) • gelbrichX S₁ S₂ ε := by
    rw [Matrix.invOf_eq_nonsing_inv, Matrix.mul_assoc (gelbrichX S₁ S₂ ε) S₁ S₁⁻¹,
      Matrix.mul_nonsing_inv S₁ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne'),
      Matrix.mul_one, ← Matrix.mul_assoc, gelbrichX_mul_mul_gelbrichX hS₁ hS₂ ε, sub_sub_cancel]
  rw [Matrix.det_fromBlocks₁₁, hschur, Matrix.det_smul, Fintype.card_fin, hXdet]
  have hS₁ne : S₁.det ≠ 0 := hS₁.det_pos.ne'
  have hεne : ε ≠ 0 := hε.ne'
  calc S₁.det * ((ε / 2) ^ d * (S₁.det⁻¹ * (gelbrichD S₁ S₂ ε - (ε / 4) • 1).det)) *
        ((2 / ε) ^ d * (gelbrichD S₁ S₂ ε + (ε / 4) • 1).det)
      = (S₁.det * S₁.det⁻¹) * ((ε / 2) * (2 / ε)) ^ d *
          ((gelbrichD S₁ S₂ ε - (ε / 4) • 1).det *
            (gelbrichD S₁ S₂ ε + (ε / 4) • 1).det) := by
          rw [mul_pow (ε / 2) (2 / ε) d]
          ring
    _ = 1 * 1 ^ d * (S₁.det * S₂.det) := by
          rw [mul_inv_cancel₀ hS₁ne, show (ε / 2) * (2 / ε) = 1 by field_simp, hdet_prod]
    _ = S₁.det * S₂.det := by simp

private lemma inv_fromBlocks_gelbrichX {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (Matrix.fromBlocks S₁ (S₁ * gelbrichX S₁ S₂ ε)
      (gelbrichX S₁ S₂ ε * S₁) S₂)⁻¹ =
      Matrix.fromBlocks (S₁⁻¹ + (2 / ε) • gelbrichX S₁ S₂ ε)
        (-(2 / ε) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (-(2 / ε) • (1 : Matrix (Fin d) (Fin d) ℝ))
        ((2 / ε) • (gelbrichX S₁ S₂ ε)⁻¹) := by
  set X := gelbrichX S₁ S₂ ε
  have hX : X.PosDef := posDef_gelbrichX hS₁ hS₂ hε.le
  have hS₁mul : S₁ * S₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S₁ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne')
  have hXmul : X * X⁻¹ = 1 :=
    Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hX.det_pos.ne')
  have hXSX : X * S₁ * X = S₂ - (ε / 2) • X := gelbrichX_mul_mul_gelbrichX hS₁ hS₂ ε
  have hεne : ε ≠ 0 := hε.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc S₁ * (S₁⁻¹ + (2 / ε) • X) + S₁ * X * (-(2 / ε) • 1)
        = (S₁ * S₁⁻¹ + (2 / ε) • (S₁ * X)) - (2 / ε) • (S₁ * X) := by
          simp only [neg_smul, Matrix.mul_neg, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
          module
      _ = 1 := by rw [hS₁mul, add_sub_cancel_right]
  · calc S₁ * (-(2 / ε) • 1) + S₁ * X * ((2 / ε) • X⁻¹)
        = -(2 / ε) • S₁ + (2 / ε) • (S₁ * (X * X⁻¹)) := by
          simp only [neg_smul, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
      _ = -(2 / ε) • S₁ + (2 / ε) • S₁ := by rw [hXmul, Matrix.mul_one]
      _ = 0 := by simp [neg_smul]
  · calc X * S₁ * (S₁⁻¹ + (2 / ε) • X) + S₂ * (-(2 / ε) • 1)
        = X * (S₁ * S₁⁻¹) + (2 / ε) • (X * S₁ * X) - (2 / ε) • S₂ := by
          simp only [neg_smul, Matrix.mul_neg, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
            Matrix.mul_assoc]
          module
      _ = X + (2 / ε) • (S₂ - (ε / 2) • X) - (2 / ε) • S₂ := by
          rw [hS₁mul, Matrix.mul_one, hXSX]
      _ = X + ((2 / ε) • S₂ - ((2 / ε) * (ε / 2)) • X) - (2 / ε) • S₂ := by
          rw [smul_sub, smul_smul]
      _ = 0 := by
          rw [show (2 / ε) * (ε / 2) = 1 by field_simp, one_smul]
          module
  · calc X * S₁ * (-(2 / ε) • 1) + S₂ * ((2 / ε) • X⁻¹)
        = -(2 / ε) • (X * S₁) + (2 / ε) • ((X * S₁ * X + (ε / 2) • X) * X⁻¹) := by
          have hS₂ : S₂ = X * S₁ * X + (ε / 2) • X := by rw [hXSX]; abel
          conv_rhs => rw [← hS₂]
          simp only [neg_smul, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one]
      _ = -(2 / ε) • (X * S₁) + (2 / ε) • (X * S₁ * (X * X⁻¹) + (ε / 2) • (X * X⁻¹)) := by
          simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = -(2 / ε) • (X * S₁) + ((2 / ε) • (X * S₁) + ((2 / ε) * (ε / 2)) • 1) := by
          rw [hXmul, Matrix.mul_one, smul_add, smul_smul]
      _ = 1 := by
          rw [show (2 / ε) * (ε / 2) = 1 by field_simp, one_smul]
          module

private lemma fst_map_sumEquivProd_multivariateGaussian
    {A B C D : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : (Matrix.fromBlocks A B C D).PosSemidef) :
    ((multivariateGaussian 0 (Matrix.fromBlocks A B C D)).map
      EuclideanSpace.sumEquivProd).fst = multivariateGaussian 0 A := by
  have he : (Prod.fst ∘ (EuclideanSpace.sumEquivProd :
      EuclideanSpace ℝ (Fin d ⊕ Fin d) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
      (Matrix.fromCols (1 : Matrix (Fin d) (Fin d) ℝ) 0).toEuclideanLin := by
    ext z i
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply]
  have hcov : Matrix.fromCols (1 : Matrix (Fin d) (Fin d) ℝ) 0 *
      Matrix.fromBlocks A B C D *
      (Matrix.fromCols (1 : Matrix (Fin d) (Fin d) ℝ) 0)ᵀ = A := by
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [Measure.fst, Measure.map_map measurable_fst EuclideanSpace.sumEquivProd.continuous.measurable,
    he]
  simpa [hcov] using TauCeti.Probability.map_affine_multivariateGaussian 0 hΓ
    (Matrix.fromCols (1 : Matrix (Fin d) (Fin d) ℝ) 0) 0

private lemma snd_map_sumEquivProd_multivariateGaussian
    {A B C D : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : (Matrix.fromBlocks A B C D).PosSemidef) :
    ((multivariateGaussian 0 (Matrix.fromBlocks A B C D)).map
      EuclideanSpace.sumEquivProd).snd = multivariateGaussian 0 D := by
  have he : (Prod.snd ∘ (EuclideanSpace.sumEquivProd :
      EuclideanSpace ℝ (Fin d ⊕ Fin d) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
      (Matrix.fromCols (0 : Matrix (Fin d) (Fin d) ℝ) 1).toEuclideanLin := by
    ext z i
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply]
  have hcov : Matrix.fromCols (0 : Matrix (Fin d) (Fin d) ℝ) 1 *
      Matrix.fromBlocks A B C D *
      (Matrix.fromCols (0 : Matrix (Fin d) (Fin d) ℝ) 1)ᵀ = D := by
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [Measure.snd, Measure.map_map measurable_snd EuclideanSpace.sumEquivProd.continuous.measurable,
    he]
  simpa [hcov] using TauCeti.Probability.map_affine_multivariateGaussian 0 hΓ
    (Matrix.fromCols (0 : Matrix (Fin d) (Fin d) ℝ) 1) 0

/-- For positive-definite `S₁` and `S₂` and `0 ≤ ε`, `optimalSinkhornCoupling S₁ S₂ ε` is a
coupling of `multivariateGaussian 0 S₁` and `multivariateGaussian 0 S₂`. -/
theorem isCoupling_optimalSinkhornCoupling {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 ≤ ε) :
    TauCeti.IsCoupling (optimalSinkhornCoupling S₁ S₂ ε)
      (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) := by
  have hΓ := posSemidef_fromBlocks_gelbrichX hS₁ hS₂ hε
  rw [optimalSinkhornCoupling_def]
  exact ⟨fst_map_sumEquivProd_multivariateGaussian hΓ,
    snd_map_sumEquivProd_multivariateGaussian hΓ⟩

private lemma posDef_fromBlocks_zero {S₁ S : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS : S.PosDef) :
    (Matrix.fromBlocks S₁ (0 : Matrix (Fin d) (Fin d) ℝ) 0 S).PosDef := by
  let _ : Invertible S₁ := hS₁.isUnit.invertible
  have hpsd : (Matrix.fromBlocks S₁ (0 : Matrix (Fin d) (Fin d) ℝ) 0 S).PosSemidef := by
    have h0 : (0 : Matrix (Fin d) (Fin d) ℝ)ᴴ = 0 := Matrix.conjTranspose_zero
    have h0_eq : Matrix.fromBlocks S₁ (0 : Matrix (Fin d) (Fin d) ℝ) 0 S =
        Matrix.fromBlocks S₁ (0 : Matrix (Fin d) (Fin d) ℝ)
          (0 : Matrix (Fin d) (Fin d) ℝ)ᴴ S := by rw [h0]
    rw [h0_eq, Matrix.PosDef.fromBlocks₁₁ _ _ hS₁]
    simpa using hS.posSemidef
  refine hpsd.posDef_iff_det_ne_zero.mpr ?_
  rw [Matrix.det_fromBlocks_zero₁₂]
  exact mul_ne_zero hS₁.det_pos.ne' hS.det_pos.ne'

private lemma map_sumEquivProd_fromBlocks_zero {S₁ S : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS : S.PosDef) :
    (multivariateGaussian 0
      (Matrix.fromBlocks S₁ (0 : Matrix (Fin d) (Fin d) ℝ) 0 S)).map
      EuclideanSpace.sumEquivProd =
      (multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S) := by
  have hΓ := posDef_fromBlocks_zero hS₁ hS
  have hind : IndepFun
      (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).1)
      (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S)) :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hΓ.posSemidef).2 rfl
  have h1 : HasLaw
      (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).1)
      (multivariateGaussian 0 S₁)
      (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S)) := by
    refine ⟨by fun_prop, ?_⟩
    have hfst := fst_map_sumEquivProd_multivariateGaussian hΓ.posSemidef
    rwa [Measure.fst, Measure.map_map measurable_fst
      EuclideanSpace.sumEquivProd.continuous.measurable] at hfst
  have h2 : HasLaw
      (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian 0 S)
      (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S)) := by
    refine ⟨by fun_prop, ?_⟩
    have hsnd := snd_map_sumEquivProd_multivariateGaussian hΓ.posSemidef
    rwa [Measure.snd, Measure.map_map measurable_snd
      EuclideanSpace.sumEquivProd.continuous.measurable] at hsnd
  exact (hind.hasLaw_prod h1 h2).map_eq

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (φ : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (μ.map φ) (ν.map φ) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν φ.measurable) ?_
  simpa [Measure.map_map φ.symm.measurable φ.measurable] using
    InformationTheory.klDiv_map_le (μ.map φ) (ν.map φ) φ.symm.measurable

private lemma inner_fromBlocks_toEuclideanLin
    (A B C D : Matrix (Fin d) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    ⟪z, (Matrix.fromBlocks A B C D).toEuclideanLin z⟫ =
      ⟪(EuclideanSpace.sumEquivProd z).1, A.toEuclideanLin (EuclideanSpace.sumEquivProd z).1⟫ +
      ⟪(EuclideanSpace.sumEquivProd z).1, B.toEuclideanLin (EuclideanSpace.sumEquivProd z).2⟫ +
      ⟪(EuclideanSpace.sumEquivProd z).2, C.toEuclideanLin (EuclideanSpace.sumEquivProd z).1⟫ +
      ⟪(EuclideanSpace.sumEquivProd z).2, D.toEuclideanLin (EuclideanSpace.sumEquivProd z).2⟫ := by
  have hinner : ∀ {m : Type} [Fintype m] (u v : EuclideanSpace ℝ m),
      ⟪u, v⟫ = ∑ i, u i * v i := by
    intro m _ u v
    simp [PiLp.inner_apply, mul_comm]
  have happly : ∀ {m : Type} [Fintype m] [DecidableEq m]
      (M : Matrix m m ℝ) (u : EuclideanSpace ℝ m) (i : m),
      (M.toEuclideanLin u) i = ∑ j, M i j * u j := fun {m} _ _ M u i ↦ rfl
  rw [hinner, hinner, hinner, hinner, hinner]
  simp_rw [happly, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  have h1 : ∀ i, (EuclideanSpace.sumEquivProd z).1 i = z (Sum.inl i) := fun _ ↦ rfl
  have h2 : ∀ j, (EuclideanSpace.sumEquivProd z).2 j = z (Sum.inr j) := fun _ ↦ rfl
  simp_rw [h1, h2]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]

private lemma inv_fromBlocks_zero {S₁ S : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS : S.PosDef) :
    (Matrix.fromBlocks S₁ (0 : Matrix (Fin d) (Fin d) ℝ) 0 S)⁻¹ =
      Matrix.fromBlocks S₁⁻¹ 0 0 S⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_nonsing_inv S₁ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne'),
    Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]

/-- Pointwise quadratic decomposition of the entropic transport integrand plus the Gaussian
log-likelihood ratio between `N(0, Γ₀)` and `N(0, Γ_p)`. -/
theorem gelbrich_quadratic_pointwise
    {S S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    let e := (EuclideanSpace.sumEquivProd :
      EuclideanSpace ℝ (Fin d ⊕ Fin d) ≃L[ℝ]
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    let Γ₀ := Matrix.fromBlocks S₁ (S₁ * gelbrichX S₁ S₂ ε)
      (gelbrichX S₁ S₂ ε * S₁) S₂
    let Γp := Matrix.fromBlocks S₁ (0 : Matrix (Fin d) (Fin d) ℝ) 0 S
    let B₁ : Matrix (Fin d) (Fin d) ℝ := 1 - gelbrichX S₁ S₂ ε
    let B₂ : Matrix (Fin d) (Fin d) ℝ :=
      S⁻¹ + (2 / ε) • (1 : Matrix (Fin d) (Fin d) ℝ) - (2 / ε) • (gelbrichX S₁ S₂ ε)⁻¹
    let cdet : ℝ := 2⁻¹ * (Real.log (S.det / S₂.det) +
      Real.log ((2 / ε) ^ d *
        (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det))
    ‖(e z).1 - (e z).2‖ ^ 2 / ε +
      2⁻¹ * (Real.log (Γp.det / Γ₀.det) -
        ⟪z, Γ₀⁻¹.toEuclideanLin z⟫ + ⟪z, Γp⁻¹.toEuclideanLin z⟫) =
      cdet + ε⁻¹ * ⟪(e z).1, B₁.toEuclideanLin (e z).1⟫ +
        2⁻¹ * ⟪(e z).2, B₂.toEuclideanLin (e z).2⟫ := by
  intro e Γ₀ Γp B₁ B₂ cdet
  set x := (e z).1
  set y := (e z).2
  set X := gelbrichX S₁ S₂ ε
  have hX : X.PosDef := posDef_gelbrichX hS₁ hS₂ hε.le
  have hD : (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    posDef_gelbrichD_add_quarter_smul hS₁ hS₂ hε.le
  have hdet_eq : Γp.det / Γ₀.det =
      (S.det / S₂.det) * ((2 / ε) ^ d *
        (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) := by
    have h1 : Γp.det = S₁.det * S.det := by simp [Γp]
    have h2 := det_fromBlocks_gelbrichX hS₁ hS₂ hε
    have hS₂ne : S₂.det ≠ 0 := hS₂.det_pos.ne'
    have hΓ₀ne : Γ₀.det ≠ 0 := (posDef_fromBlocks_gelbrichX hS₁ hS₂ hε).det_pos.ne'
    calc Γp.det / Γ₀.det
        = (S₁.det * S.det) / Γ₀.det := by rw [h1]
      _ = (S.det / S₂.det) * ((S₁.det * S₂.det) / Γ₀.det) := by
          field_simp
      _ = (S.det / S₂.det) * ((2 / ε) ^ d *
            (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) := by
          rw [← h2, mul_div_cancel_left₀ _ hΓ₀ne]
  have hlog : Real.log (Γp.det / Γ₀.det) =
      Real.log (S.det / S₂.det) +
      Real.log ((2 / ε) ^ d *
        (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) := by
    rw [hdet_eq, Real.log_mul (div_pos hS.det_pos hS₂.det_pos).ne'
      (mul_pos (pow_pos (div_pos two_pos hε) d) hD.det_pos).ne']
  have hone : ∀ u : EuclideanSpace ℝ (Fin d),
      (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin u = u := by
    intro u
    ext i
    simp [Matrix.toEuclideanLin]
  have hzero : ∀ u : EuclideanSpace ℝ (Fin d),
      (0 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin u = 0 := by
    intro u
    ext i
    simp [Matrix.toEuclideanLin]
  have hq0 : ⟪z, Γ₀⁻¹.toEuclideanLin z⟫ =
      ⟪x, S₁⁻¹.toEuclideanLin x⟫ + (2 / ε) * ⟪x, X.toEuclideanLin x⟫ -
        (4 / ε) * ⟪x, y⟫ + (2 / ε) * ⟪y, X⁻¹.toEuclideanLin y⟫ := by
    rw [inv_fromBlocks_gelbrichX hS₁ hS₂ hε, inner_fromBlocks_toEuclideanLin]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hone,
      inner_add_right, inner_smul_right]
    dsimp only [e, x, y, X]
    rw [real_inner_comm (EuclideanSpace.sumEquivProd z).2 (EuclideanSpace.sumEquivProd z).1]
    ring
  have hqp : ⟪z, Γp⁻¹.toEuclideanLin z⟫ =
      ⟪x, S₁⁻¹.toEuclideanLin x⟫ + ⟪y, S⁻¹.toEuclideanLin y⟫ := by
    rw [inv_fromBlocks_zero hS₁ hS, inner_fromBlocks_toEuclideanLin]
    simp only [hzero, inner_zero_right, add_zero]
    rfl
  have hnorm : ‖x - y‖ ^ 2 = ⟪x, x⟫ - 2 * ⟪x, y⟫ + ⟪y, y⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm y x]
    ring
  have hB₁ : ⟪x, B₁.toEuclideanLin x⟫ = ⟪x, x⟫ - ⟪x, X.toEuclideanLin x⟫ := by
    simp only [B₁, X, map_sub, LinearMap.sub_apply, hone, inner_sub_right]
  have hB₂ : ⟪y, B₂.toEuclideanLin y⟫ =
      ⟪y, S⁻¹.toEuclideanLin y⟫ + (2 / ε) * ⟪y, y⟫ - (2 / ε) * ⟪y, X⁻¹.toEuclideanLin y⟫ := by
    simp only [B₂, X, map_sub, map_add, map_smul, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, hone, inner_sub_right,
      inner_add_right, inner_smul_right]
  rw [hlog, hq0, hqp, hnorm, hB₁, hB₂]
  dsimp only [cdet]
  have hεne : ε ≠ 0 := hε.ne'
  field_simp
  ring

private lemma gelbrich_quadratic_integral
    {S S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 < ε)
    {γt : Measure (EuclideanSpace ℝ (Fin d ⊕ Fin d))} [IsProbabilityMeasure γt]
    (h1 : γt.map (fun z ↦ (EuclideanSpace.sumEquivProd z).1) = multivariateGaussian 0 S₁)
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (h2 : γt.map (fun z ↦ (EuclideanSpace.sumEquivProd z).2) = Q)
    (hQ2 : MemLp id 2 Q) (hQ0 : ∫ y, y ∂Q = 0) (hQcov : TauCeti.covMatrix Q = S₂) :
    let e := (EuclideanSpace.sumEquivProd :
      EuclideanSpace ℝ (Fin d ⊕ Fin d) ≃L[ℝ]
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    let B₁ : Matrix (Fin d) (Fin d) ℝ := 1 - gelbrichX S₁ S₂ ε
    let B₂ : Matrix (Fin d) (Fin d) ℝ :=
      S⁻¹ + (2 / ε) • (1 : Matrix (Fin d) (Fin d) ℝ) - (2 / ε) • (gelbrichX S₁ S₂ ε)⁻¹
    let cdet : ℝ := 2⁻¹ * (Real.log (S.det / S₂.det) +
      Real.log ((2 / ε) ^ d *
        (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det))
    let g : EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ :=
      fun z ↦ cdet + ε⁻¹ * ⟪(e z).1, B₁.toEuclideanLin (e z).1⟫ +
        2⁻¹ * ⟪(e z).2, B₂.toEuclideanLin (e z).2⟫
    Integrable g γt ∧ ∫ z, g z ∂γt = entropyRegGelbrich S S₁ S₂ ε / ε := by
  intro e B₁ B₂ cdet g
  set X := gelbrichX S₁ S₂ ε
  have hX : X.PosDef := posDef_gelbrichX hS₁ hS₂ hε.le
  have hB₁sym : B₁.IsHermitian := Matrix.isHermitian_one.sub (isHermitian_gelbrichX hS₁ S₂ ε)
  have hB₂sym : B₂.IsHermitian :=
    (hS.inv.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))).sub
      (hX.inv.isHermitian.smul (IsSelfAdjoint.all _))
  have hm₁ : AEMeasurable (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (e z).1) γt :=
    e.continuous.fst.aemeasurable
  have hm₂ : AEMeasurable (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (e z).2) γt :=
    e.continuous.snd.aemeasurable
  have hint1 : Integrable (fun z ↦ ⟪(e z).1, B₁.toEuclideanLin (e z).1⟫) γt := by
    have hi : Integrable
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x - 0, B₁.toEuclideanLin (x - 0)⟫)
        (multivariateGaussian 0 S₁) :=
      InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
        IsGaussian.memLp_two_id B₁ 0
    simp only [sub_zero] at hi
    rw [← h1] at hi
    exact (integrable_map_measure hi.aestronglyMeasurable hm₁).mp hi
  have hint2 : Integrable (fun z ↦ ⟪(e z).2, B₂.toEuclideanLin (e z).2⟫) γt := by
    have hi : Integrable
        (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y - 0, B₂.toEuclideanLin (y - 0)⟫) Q :=
      InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hQ2 B₂ 0
    simp only [sub_zero] at hi
    rw [← h2] at hi
    exact (integrable_map_measure hi.aestronglyMeasurable hm₂).mp hi
  refine ⟨((integrable_const cdet).add (hint1.const_mul _)).add (hint2.const_mul _), ?_⟩
  have heq1 : ∫ z, ⟪(e z).1, B₁.toEuclideanLin (e z).1⟫ ∂γt = (B₁ * S₁).trace := by
    have hmap : ∫ z, ⟪(e z).1, B₁.toEuclideanLin (e z).1⟫ ∂γt =
        ∫ x, ⟪x - 0, B₁.toEuclideanLin (x - 0)⟫ ∂(multivariateGaussian 0 S₁) := by
      rw [← h1, integral_map hm₁ (by fun_prop)]
      simp
    rw [hmap, InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
      IsGaussian.memLp_two_id hB₁sym 0, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS₁.posSemidef]
    simp
  have heq2 : ∫ z, ⟪(e z).2, B₂.toEuclideanLin (e z).2⟫ ∂γt = (B₂ * S₂).trace := by
    have hmap : ∫ z, ⟪(e z).2, B₂.toEuclideanLin (e z).2⟫ ∂γt =
        ∫ y, ⟪y - 0, B₂.toEuclideanLin (y - 0)⟫ ∂Q := by
      rw [← h2, integral_map hm₂ (by fun_prop)]
      simp
    rw [hmap, InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add hQ2 hB₂sym 0,
      hQ0, hQcov]
    simp
  have htr1 : (B₁ * S₁).trace = S₁.trace - (gelbrichD S₁ S₂ ε).trace + (ε / 4) * d := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_mul_comm X S₁,
      trace_mul_gelbrichX hS₁ S₂ ε]
    ring
  have hXinvS₂ : (X⁻¹ * S₂).trace = (gelbrichD S₁ S₂ ε).trace + (ε / 4) * d := by
    have hXinv : X⁻¹ * X = 1 :=
      Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX.det_pos.ne')
    have hXSX : X * S₁ * X = S₂ - (ε / 2) • X := gelbrichX_mul_mul_gelbrichX hS₁ hS₂ ε
    have hS₂eq : S₂ = X * S₁ * X + (ε / 2) • X := by rw [hXSX]; abel
    have hmul : X⁻¹ * S₂ = S₁ * X + (ε / 2) • 1 := by
      conv_lhs => rw [hS₂eq]
      rw [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hXinv, Matrix.one_mul]
    rw [hmul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      Fintype.card_fin, trace_mul_gelbrichX hS₁ S₂ ε]
    ring
  have htr2 : (B₂ * S₂).trace =
      (S⁻¹ * S₂).trace + (2 / ε) * S₂.trace -
        (2 / ε) * ((gelbrichD S₁ S₂ ε).trace + (ε / 4) * d) := by
    simp only [B₂, X, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hXinvS₂]
  have hsum1 : Integrable (fun z ↦ cdet + ε⁻¹ * ⟪(e z).1, B₁.toEuclideanLin (e z).1⟫) γt :=
    (integrable_const cdet).add (hint1.const_mul _)
  have hsum2 : Integrable (fun z ↦ 2⁻¹ * ⟪(e z).2, B₂.toEuclideanLin (e z).2⟫) γt :=
    hint2.const_mul _
  have hint1' : Integrable (fun z ↦ ε⁻¹ * ⟪(e z).1, B₁.toEuclideanLin (e z).1⟫) γt :=
    hint1.const_mul _
  dsimp only [g]
  rw [integral_add hsum1 hsum2, integral_add (integrable_const cdet) hint1',
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    heq1, heq2, htr1, htr2]
  simp only [cdet, entropyRegGelbrich_def]
  have hεne : ε ≠ 0 := hε.ne'
  field_simp
  ring

private lemma entropyRegGelbrich_pos_div {S S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ entropyRegGelbrich S S₁ S₂ ε / ε := by
  set e := (EuclideanSpace.sumEquivProd :
    EuclideanSpace ℝ (Fin d ⊕ Fin d) ≃L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  set Γ₀ := Matrix.fromBlocks S₁ (S₁ * gelbrichX S₁ S₂ ε) (gelbrichX S₁ S₂ ε * S₁) S₂
  set Γp := Matrix.fromBlocks S₁ (0 : Matrix (Fin d) (Fin d) ℝ) 0 S
  have hΓ₀ := posDef_fromBlocks_gelbrichX hS₁ hS₂ hε
  have hΓp := posDef_fromBlocks_zero hS₁ hS
  set G₀ := multivariateGaussian 0 Γ₀
  set Gp := multivariateGaussian 0 Γp
  have h1 : G₀.map (fun z ↦ (e z).1) = multivariateGaussian 0 S₁ := by
    have h := fst_map_sumEquivProd_multivariateGaussian hΓ₀.posSemidef
    rwa [Measure.fst, Measure.map_map measurable_fst e.continuous.measurable] at h
  have h2 : G₀.map (fun z ↦ (e z).2) = multivariateGaussian 0 S₂ := by
    have h := snd_map_sumEquivProd_multivariateGaussian hΓ₀.posSemidef
    rwa [Measure.snd, Measure.map_map measurable_snd e.continuous.measurable] at h
  obtain ⟨hg_int, hg_eq⟩ := gelbrich_quadratic_integral hS hS₁ hS₂ hε h1 h2
    IsGaussian.memLp_two_id integral_id_multivariateGaussian
    (TauCeti.Probability.covMatrix_multivariateGaussian 0 hS₂.posSemidef)
  rw [← hg_eq]
  have hac : G₀ ≪ Gp :=
    InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian 0 0 hΓ₀ hΓp
  have hllr_int : Integrable (llr G₀ Gp) G₀ :=
    InformationTheory.integrable_llr_multivariateGaussian 0 0 hΓ₀ hΓp
  have hf_int : Integrable (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ ‖(e z).1 - (e z).2‖ ^ 2 / ε)
      G₀ := by
    have hsum : Integrable (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
        ‖(e z).1 - (e z).2‖ ^ 2 / ε + llr G₀ Gp z) G₀ := by
      refine (integrable_congr ?_).mpr hg_int
      filter_upwards [InformationTheory.llr_multivariateGaussian_ae 0 0 hΓ₀ hΓp] with z hz
      simp only [sub_zero] at hz
      rw [hz]
      have hpt := gelbrich_quadratic_pointwise hS hS₁ hS₂ hε z
      dsimp only [e, Γ₀, Γp] at hpt ⊢
      exact hpt
    exact (integrable_add_iff_integrable_left' hllr_int).1 hsum
  have hae : (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
      ‖(e z).1 - (e z).2‖ ^ 2 / ε + llr G₀ Gp z) =ᵐ[G₀]
      fun z ↦ 2⁻¹ * (Real.log (S.det / S₂.det) +
        Real.log ((2 / ε) ^ d *
          (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det)) +
      ε⁻¹ * ⟪(e z).1, (1 - gelbrichX S₁ S₂ ε).toEuclideanLin (e z).1⟫ +
      2⁻¹ * ⟪(e z).2, (S⁻¹ + (2 / ε) • (1 : Matrix (Fin d) (Fin d) ℝ) -
        (2 / ε) • (gelbrichX S₁ S₂ ε)⁻¹).toEuclideanLin (e z).2⟫ := by
    filter_upwards [InformationTheory.llr_multivariateGaussian_ae 0 0 hΓ₀ hΓp] with z hz
    simp only [sub_zero] at hz
    rw [hz]
    have hpt := gelbrich_quadratic_pointwise hS hS₁ hS₂ hε z
    dsimp only [e, Γ₀, Γp] at hpt ⊢
    exact hpt
  rw [← integral_congr_ae hae, integral_add hf_int hllr_int]
  have hf_nn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin d ⊕ Fin d) , ‖(e z).1 - (e z).2‖ ^ 2 / ε ∂G₀ :=
    integral_nonneg fun z ↦ by positivity
  have hllr_nn : 0 ≤ ∫ z, llr G₀ Gp z ∂G₀ := by
    have h := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac hllr_int
    simpa using h
  linarith

/-- Exact decomposition of `sinkhornCost` into `ε * KL(γ ‖ γ₀)` plus `entropyRegGelbrich`
for any coupling `γ` whose second marginal `Q` has covariance `S₂`. -/
theorem sinkhornCost_eq_mul_klDiv_add_entropyRegGelbrich
    {S S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 < ε)
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) (hQ0 : ∫ x, x ∂Q = 0) (hQcov : TauCeti.covMatrix Q = S₂)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.IsCoupling γ (multivariateGaussian 0 S₁) Q) :
    sinkhornCost (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε γ =
      ENNReal.ofReal ε * InformationTheory.klDiv γ (optimalSinkhornCoupling S₁ S₂ ε) +
        ENNReal.ofReal (entropyRegGelbrich S S₁ S₂ ε) := by
  have hGdiv_nn : 0 ≤ entropyRegGelbrich S S₁ S₂ ε / ε :=
    entropyRegGelbrich_pos_div hS hS₁ hS₂ hε
  set e := (EuclideanSpace.sumEquivProd :
    EuclideanSpace ℝ (Fin d ⊕ Fin d) ≃L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  set eMeas : EuclideanSpace ℝ (Fin d ⊕ Fin d) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    e.toHomeomorph.toMeasurableEquiv
  set Γ₀ := Matrix.fromBlocks S₁ (S₁ * gelbrichX S₁ S₂ ε) (gelbrichX S₁ S₂ ε * S₁) S₂
  set Γp := Matrix.fromBlocks S₁ (0 : Matrix (Fin d) (Fin d) ℝ) 0 S
  have hΓ₀ := posDef_fromBlocks_gelbrichX hS₁ hS₂ hε
  have hΓp := posDef_fromBlocks_zero hS₁ hS
  set G₀ := multivariateGaussian 0 Γ₀
  set Gp := multivariateGaussian 0 Γp
  set γt := γ.map eMeas.symm
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have : IsProbabilityMeasure γt :=
    ⟨by rw [Measure.map_apply eMeas.symm.measurable MeasurableSet.univ]; simp⟩
  have hγ_eq : γ = γt.map eMeas := by
    rw [Measure.map_map eMeas.measurable eMeas.symm.measurable]
    simp
  have hγ₀_eq : optimalSinkhornCoupling S₁ S₂ ε = G₀.map eMeas := by
    rw [optimalSinkhornCoupling_def]
    rfl
  have hprod_eq : (multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S) = Gp.map eMeas :=
    (map_sumEquivProd_fromBlocks_zero hS₁ hS).symm
  have hkl_p : InformationTheory.klDiv γ ((multivariateGaussian 0 S₁).prod
      (multivariateGaussian 0 S)) = InformationTheory.klDiv γt Gp := by
    rw [hγ_eq, hprod_eq, klDiv_map_measurableEquiv eMeas]
  have hkl_0 : InformationTheory.klDiv γ (optimalSinkhornCoupling S₁ S₂ ε) =
      InformationTheory.klDiv γt G₀ := by
    rw [hγ_eq, hγ₀_eq, klDiv_map_measurableEquiv eMeas]
  set f : EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ := fun z ↦ ‖(e z).1 - (e z).2‖ ^ 2 / ε
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦ by positivity
  have hf_cont : Continuous f := by fun_prop
  have hwas : (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ) =
      ENNReal.ofReal ε * ∫⁻ z, ENNReal.ofReal (f z) ∂γt := by
    rw [hγ_eq, lintegral_map (by fun_prop) eMeas.measurable,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun z ↦ ?_
    change ENNReal.ofReal (‖(e z).1 - (e z).2‖ ^ 2) =
      ENNReal.ofReal ε * ENNReal.ofReal (‖(e z).1 - (e z).2‖ ^ 2 / ε)
    rw [← ENNReal.ofReal_mul hε.le, mul_div_cancel₀ _ hε.ne']
  have hG_eq : ENNReal.ofReal (entropyRegGelbrich S S₁ S₂ ε) =
      ENNReal.ofReal ε * ENNReal.ofReal (entropyRegGelbrich S S₁ S₂ ε / ε) := by
    rw [← ENNReal.ofReal_mul hε.le, mul_div_cancel₀ _ hε.ne']
  rw [sinkhornCost_def, hwas, hkl_p, hkl_0, hG_eq, ← mul_add, ← mul_add]
  congr 1
  by_cases hγGp : γt ≪ Gp
  swap
  · have hγG₀ : ¬ γt ≪ G₀ := fun h ↦
      hγGp (h.trans
        (InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian
          0 0 hΓ₀ hΓp))
    simp [InformationTheory.klDiv_of_not_ac hγGp, InformationTheory.klDiv_of_not_ac hγG₀]
  have hγG₀ : γt ≪ G₀ := hγGp.trans
    (InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian 0 0 hΓp hΓ₀)
  have h1 : γt.map (fun z ↦ (e z).1) = multivariateGaussian 0 S₁ := by
    have hm1 : (fun z ↦ (e z).1) = Prod.fst ∘ eMeas := rfl
    rw [hm1, ← Measure.map_map measurable_fst eMeas.measurable, ← hγ_eq, ← Measure.fst, hγ.fst_eq]
  have h2 : γt.map (fun z ↦ (e z).2) = Q := by
    have hm2 : (fun z ↦ (e z).2) = Prod.snd ∘ eMeas := rfl
    rw [hm2, ← Measure.map_map measurable_snd eMeas.measurable, ← hγ_eq, ← Measure.snd, hγ.snd_eq]
  obtain ⟨hg_int, hg_eq⟩ := gelbrich_quadratic_integral hS hS₁ hS₂ hε h1 h2 hQ2 hQ0 hQcov
  have hchain : (fun z ↦ f z + llr γt Gp z) =ᵐ[γt]
      fun z ↦ llr γt G₀ z +
        (2⁻¹ * (Real.log (S.det / S₂.det) +
          Real.log ((2 / ε) ^ d *
            (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det)) +
        ε⁻¹ * ⟪(e z).1, (1 - gelbrichX S₁ S₂ ε).toEuclideanLin (e z).1⟫ +
        2⁻¹ * ⟪(e z).2, (S⁻¹ + (2 / ε) • (1 : Matrix (Fin d) (Fin d) ℝ) -
          (2 / ε) • (gelbrichX S₁ S₂ ε)⁻¹).toEuclideanLin (e z).2⟫) := by
    filter_upwards [TauCeti.llr_add_llr hγG₀ hγGp, hγG₀.ae_le
        (InformationTheory.llr_multivariateGaussian_ae 0 0 hΓ₀ hΓp)] with z hadd hgauss
    have hadd' : llr γt Gp z = llr γt G₀ z + llr G₀ Gp z := hadd.symm
    simp only [sub_zero] at hgauss
    rw [hadd', hgauss]
    have hpt := gelbrich_quadratic_pointwise hS hS₁ hS₂ hε z
    dsimp only [e, Γ₀, Γp] at hpt ⊢
    linarith
  by_cases hint₀ : Integrable (llr γt G₀) γt
  · have hsum_int : Integrable (fun z ↦ f z + llr γt Gp z) γt :=
      (integrable_congr hchain).mpr (hint₀.add hg_int)
    have hintp : Integrable (llr γt Gp) γt := by
      refine TauCeti.integrable_llr_of_ae_le hγGp hsum_int (.of_forall fun z ↦ ?_)
      exact le_add_of_nonneg_left (hf_nn z)
    have hintf : Integrable f γt :=
      (integrable_add_iff_integrable_left' hintp).1 hsum_int
    have hP := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hγGp hintp
    have hG := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hγG₀ hint₀
    simp only [probReal_univ, add_sub_cancel_right] at hP hG
    rw [InformationTheory.klDiv_of_ac_of_integrable hγGp hintp,
      InformationTheory.klDiv_of_ac_of_integrable hγG₀ hint₀,
      probReal_univ, probReal_univ, probReal_univ, add_sub_cancel_right, add_sub_cancel_right,
      ← ofReal_integral_eq_lintegral_ofReal hintf (.of_forall hf_nn),
      ← hg_eq, ← ENNReal.ofReal_add (integral_nonneg hf_nn) hP,
      ← ENNReal.ofReal_add hG (hg_eq ▸ hGdiv_nn),
      ← integral_add hintf hintp, ← integral_add hint₀ hg_int]
    exact congrArg ENNReal.ofReal (integral_congr_ae hchain)
  · rw [InformationTheory.klDiv_of_not_integrable hint₀, top_add]
    have htop : (∫⁻ z, ENNReal.ofReal (f z) ∂γt) + InformationTheory.klDiv γt Gp = ⊤ := by
      rw [ENNReal.add_eq_top]
      by_cases hintp : Integrable (llr γt Gp) γt
      · left
        by_contra hne
        have hintf : Integrable f γt :=
          (lintegral_ofReal_ne_top_iff_integrable hf_cont.aestronglyMeasurable
            (.of_forall hf_nn)).1 hne
        have hsum_int : Integrable (fun z ↦
            llr γt G₀ z +
              (2⁻¹ * (Real.log (S.det / S₂.det) +
                Real.log ((2 / ε) ^ d *
                  (gelbrichD S₁ S₂ ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det)) +
              ε⁻¹ * ⟪(e z).1, (1 - gelbrichX S₁ S₂ ε).toEuclideanLin (e z).1⟫ +
              2⁻¹ * ⟪(e z).2, (S⁻¹ + (2 / ε) • (1 : Matrix (Fin d) (Fin d) ℝ) -
                (2 / ε) • (gelbrichX S₁ S₂ ε)⁻¹).toEuclideanLin (e z).2⟫)) γt :=
          (integrable_congr hchain).mp (hintf.add hintp)
        exact hint₀ ((integrable_add_iff_integrable_left' hg_int).1 hsum_int)
      · right
        exact InformationTheory.klDiv_of_not_integrable hintp
    exact htop

private lemma sinkhornCost_optimalSinkhornCoupling_zero
    {S S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    sinkhornCost (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) 0
      (optimalSinkhornCoupling S₁ S₂ 0) =
      ENNReal.ofReal (entropyRegGelbrich S S₁ S₂ 0) := by
  set e := (EuclideanSpace.sumEquivProd :
    EuclideanSpace ℝ (Fin d ⊕ Fin d) ≃L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  set Γ₀ := Matrix.fromBlocks S₁ (S₁ * gelbrichX S₁ S₂ 0) (gelbrichX S₁ S₂ 0 * S₁) S₂
  have hΓ₀ := posSemidef_fromBlocks_gelbrichX hS₁ hS₂ le_rfl
  rw [sinkhornCost_def, ENNReal.ofReal_zero, zero_mul, add_zero, optimalSinkhornCoupling_def,
    lintegral_map (by fun_prop) e.continuous.measurable]
  set Q : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks 1 (-1) (-1) 1
  have hQsym : Q.IsHermitian := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Q, Matrix.one_apply, eq_comm]
  have hone : ∀ u : EuclideanSpace ℝ (Fin d),
      (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin u = u := by
    intro u
    ext i
    simp [Matrix.toEuclideanLin]
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d ⊕ Fin d),
      ‖(e z).1 - (e z).2‖ ^ 2 = ⟪z - 0, Q.toEuclideanLin (z - 0)⟫ := by
    intro z
    simp only [sub_zero, Q, inner_fromBlocks_toEuclideanLin, map_neg, LinearMap.neg_apply, hone,
      inner_neg_right, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
    dsimp only [e]
    rw [real_inner_comm (EuclideanSpace.sumEquivProd z).2 (EuclideanSpace.sumEquivProd z).1]
    ring
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
      ‖(e z).1 - (e z).2‖ ^ 2) (multivariateGaussian 0 Γ₀) := by
    have hi := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 Γ₀)) Q 0
    simpa only [← hpt] using hi
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  congr 1
  simp_rw [hpt]
  rw [InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
    IsGaussian.memLp_two_id hQsym 0, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hΓ₀]
  simp only [sub_zero, map_zero, inner_zero_right, add_zero]
  have htr : (Q * Γ₀).trace =
      S₁.trace + S₂.trace - 2 * (S₁ * gelbrichX S₁ S₂ 0).trace := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
      Matrix.neg_apply, Matrix.one_mul, Matrix.neg_mul]
    have h1 : ∑ i : Fin d, (gelbrichX S₁ S₂ 0 * S₁) i i = (S₁ * gelbrichX S₁ S₂ 0).trace :=
      Matrix.trace_mul_comm _ _
    have h2 : ∑ i : Fin d, (S₁ * gelbrichX S₁ S₂ 0) i i = (S₁ * gelbrichX S₁ S₂ 0).trace := rfl
    simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, h1, h2]
    have htr1 : ∑ i : Fin d, S₁ i i = S₁.trace := rfl
    have htr2 : ∑ i : Fin d, S₂ i i = S₂.trace := rfl
    rw [htr1, htr2]
    ring
  rw [htr, trace_mul_gelbrichX hS₁ S₂ 0]
  simp [entropyRegGelbrich_zero, gelbrichD_def]

/-- The optimal Sinkhorn coupling achieves `ENNReal.ofReal (entropyRegGelbrich S S₁ S₂ ε)`. -/
theorem sinkhornCost_optimalSinkhornCoupling
    {S S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 ≤ ε) :
    sinkhornCost (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε
      (optimalSinkhornCoupling S₁ S₂ ε) =
      ENNReal.ofReal (entropyRegGelbrich S S₁ S₂ ε) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · exact sinkhornCost_optimalSinkhornCoupling_zero hS₁ hS₂
  · have : IsProbabilityMeasure (optimalSinkhornCoupling S₁ S₂ ε) :=
      (isCoupling_optimalSinkhornCoupling hS₁ hS₂ hε).isProbabilityMeasure
    have h := sinkhornCost_eq_mul_klDiv_add_entropyRegGelbrich hS hS₁ hS₂ hε_pos
      IsGaussian.memLp_two_id integral_id_multivariateGaussian
      (TauCeti.Probability.covMatrix_multivariateGaussian 0 hS₂.posSemidef)
      (isCoupling_optimalSinkhornCoupling hS₁ hS₂ hε)
    rw [h, InformationTheory.klDiv_self, mul_zero, zero_add]

/-- For positive-definite `S`, `S₁`, `S₂` and `0 ≤ ε`, `entropyRegGelbrich S S₁ S₂ ε` is
nonnegative. -/
theorem entropyRegGelbrich_nonneg {S S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ entropyRegGelbrich S S₁ S₂ ε := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rw [entropyRegGelbrich_zero]
    set X := gelbrichX S₁ S₂ 0
    have htr_D : (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace = (S₁ * X).trace := by
      have h := trace_mul_gelbrichX hS₁ S₂ 0
      simpa [gelbrichD_def, X] using h.symm
    have hΓ := posSemidef_fromBlocks_gelbrichX hS₁ hS₂ le_rfl
    set G := Matrix.fromBlocks S₁ (S₁ * X) (X * S₁) S₂
    set M : Matrix (Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromCols 1 (-1)
    have hconj : (M * G * Mᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hΓ.mul_mul_conjTranspose_same M
    have htr_nonneg := hconj.trace_nonneg
    have hmul_eq : M * G * Mᵀ = S₁ - X * S₁ - S₁ * X + S₂ := by
      ext i j
      simp [M, G, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      ring
    rw [hmul_eq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_comm X S₁, ← htr_D] at htr_nonneg
    linarith
  · have hdiv := entropyRegGelbrich_pos_div hS hS₁ hS₂ hε_pos
    rw [div_eq_mul_inv] at hdiv
    exact (mul_nonneg_iff.mp hdiv).elim (fun h ↦ h.1)
      (fun h ↦ absurd (inv_pos.2 hε_pos) (not_lt.2 h.2))

private lemma entropyRegGelbrich_le_sinkhornDiscrepancy_zero
    {S S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef)
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) (hQ0 : ∫ x, x ∂Q = 0) (hQcov : (TauCeti.covMatrix Q).PosDef) :
    ENNReal.ofReal (entropyRegGelbrich S S₁ (TauCeti.covMatrix Q) 0) ≤
      sinkhornDiscrepancy (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) 0
        (multivariateGaussian 0 S₁) Q := by
  refine le_sinkhornDiscrepancy fun γ hγ ↦ ?_
  rw [sinkhornCost_def, ENNReal.ofReal_zero, zero_mul, add_zero]
  by_cases htop : (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ) = ⊤
  · rw [htop]
    exact le_top
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1 - p.2‖ ^ 2) γ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (.of_forall fun _ ↦ sq_nonneg _)).1 htop
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set S₂ := TauCeti.covMatrix Q
  set X := gelbrichX S₁ S₂ 0
  have hX : X.PosDef := posDef_gelbrichX hS₁ hQcov le_rfl
  have hXinv : X⁻¹ * X = 1 :=
    Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX.det_pos.ne')
  have hXSX : X * S₁ * X = S₂ := by simpa using gelbrichX_mul_mul_gelbrichX hS₁ hQcov 0
  have hS₂_eq : X⁻¹ * S₂ = S₁ * X := by
    rw [← hXSX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hXinv, Matrix.one_mul]
  let B₁ : Matrix (Fin d) (Fin d) ℝ := 1 - X
  let B₂ : Matrix (Fin d) (Fin d) ℝ := 1 - X⁻¹
  have hB₁sym : B₁.IsHermitian := Matrix.isHermitian_one.sub (isHermitian_gelbrichX hS₁ S₂ 0)
  have hB₂sym : B₂.IsHermitian := Matrix.isHermitian_one.sub hX.inv.isHermitian
  have hone : ∀ u : EuclideanSpace ℝ (Fin d),
      (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin u = u := by
    intro u
    ext i
    simp [Matrix.toEuclideanLin]
  have hpt : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ⟪p.1, B₁.toEuclideanLin p.1⟫ + ⟪p.2, B₂.toEuclideanLin p.2⟫ ≤ ‖p.1 - p.2‖ ^ 2 := by
    intro p
    have hR : (CFC.sqrt X).PosDef := posDef_cfcSqrt hX
    have hRsym : (CFC.sqrt X).IsHermitian := hR.isHermitian
    have hRinv_sym : (CFC.sqrt X)⁻¹.IsHermitian := hRsym.inv
    have hRsq : CFC.sqrt X * CFC.sqrt X = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
    have hRmul : CFC.sqrt X * (CFC.sqrt X)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR.det_pos.ne')
    have hRinv_sq : (CFC.sqrt X)⁻¹ * (CFC.sqrt X)⁻¹ = X⁻¹ := by
      rw [← Matrix.mul_inv_rev, hRsq]
    have h1 : ⟪(CFC.sqrt X).toEuclideanLin p.1, (CFC.sqrt X).toEuclideanLin p.1⟫ =
        ⟪p.1, X.toEuclideanLin p.1⟫ := by
      have h := Matrix.inner_toEuclideanLin_toEuclideanLin
        (CFC.sqrt X) (1 : Matrix (Fin d) (Fin d) ℝ) p.1
      rw [hone, hRsym.eq, Matrix.mul_one, hRsq] at h
      exact h
    have h2 : ⟪(CFC.sqrt X)⁻¹.toEuclideanLin p.2, (CFC.sqrt X)⁻¹.toEuclideanLin p.2⟫ =
        ⟪p.2, X⁻¹.toEuclideanLin p.2⟫ := by
      have h := Matrix.inner_toEuclideanLin_toEuclideanLin
        (CFC.sqrt X)⁻¹ (1 : Matrix (Fin d) (Fin d) ℝ) p.2
      rw [hone, hRinv_sym.eq, Matrix.mul_one, hRinv_sq] at h
      exact h
    have h12 : ⟪(CFC.sqrt X).toEuclideanLin p.1, (CFC.sqrt X)⁻¹.toEuclideanLin p.2⟫ =
        ⟪p.1, p.2⟫ := by
      have hcomp : (CFC.sqrt X).toEuclideanLin ∘ₗ (CFC.sqrt X)⁻¹.toEuclideanLin =
          (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin := by
        ext u i
        simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec, hRmul]
      have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (CFC.sqrt X)
      rw [hRsym.eq] at hadj
      rw [← LinearMap.adjoint_inner_right, ← hadj, ← LinearMap.comp_apply, hcomp, hone]
    have hcomm : ⟪(CFC.sqrt X)⁻¹.toEuclideanLin p.2, (CFC.sqrt X).toEuclideanLin p.1⟫ =
        ⟪p.1, p.2⟫ := (real_inner_comm _ _).trans h12
    have hsq_nn : 0 ≤ ‖(CFC.sqrt X).toEuclideanLin p.1 - (CFC.sqrt X)⁻¹.toEuclideanLin p.2‖ ^ 2 :=
      sq_nonneg _
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      h1, h2, h12, hcomm, real_inner_comm p.2 p.1] at hsq_nn
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm p.2 p.1]
    simp only [B₁, B₂, map_sub, LinearMap.sub_apply, hone, inner_sub_right]
    linarith
  have hm₁ : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1)
      γ := measurable_fst.aemeasurable
  have hm₂ : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2)
      γ := measurable_snd.aemeasurable
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪p.1, B₁.toEuclideanLin p.1⟫) γ := by
    have hi := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S₁)) B₁ 0
    simp only [sub_zero] at hi
    rw [← hγ.fst_eq, Measure.fst] at hi
    exact (integrable_map_measure hi.aestronglyMeasurable hm₁).mp hi
  have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪p.2, B₂.toEuclideanLin p.2⟫) γ := by
    have hi := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hQ2 B₂ 0
    simp only [sub_zero] at hi
    rw [← hγ.snd_eq, Measure.snd] at hi
    exact (integrable_map_measure hi.aestronglyMeasurable hm₂).mp hi
  have hmono := integral_mono (hint1.add hint2) hint hpt
  have heq1 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ⟪p.1, B₁.toEuclideanLin p.1⟫ ∂γ = (B₁ * S₁).trace := by
    have hmap : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ⟪p.1, B₁.toEuclideanLin p.1⟫ ∂γ =
        ∫ x, ⟪x - 0, B₁.toEuclideanLin (x - 0)⟫ ∂(multivariateGaussian 0 S₁) := by
      rw [← hγ.fst_eq, Measure.fst, integral_map hm₁ (by fun_prop)]
      simp
    rw [hmap, InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
      IsGaussian.memLp_two_id hB₁sym 0, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS₁.posSemidef]
    simp
  have heq2 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ⟪p.2, B₂.toEuclideanLin p.2⟫ ∂γ = (B₂ * S₂).trace := by
    have hmap : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ⟪p.2, B₂.toEuclideanLin p.2⟫ ∂γ =
        ∫ y, ⟪y - 0, B₂.toEuclideanLin (y - 0)⟫ ∂Q := by
      rw [← hγ.snd_eq, Measure.snd, integral_map hm₂ (by fun_prop)]
      simp
    rw [hmap, InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add hQ2 hB₂sym 0,
      hQ0]
    simp [S₂]
  rw [Pi.add_def, integral_add hint1 hint2, heq1, heq2] at hmono
  have htr : (B₁ * S₁).trace + (B₂ * S₂).trace = entropyRegGelbrich S S₁ S₂ 0 := by
    simp only [B₁, B₂, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_mul_comm X S₁, hS₂_eq]
    have htrX : (S₁ * X).trace = (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace := by
      have h := trace_mul_gelbrichX hS₁ S₂ 0
      simpa [gelbrichD_def, X] using h
    rw [entropyRegGelbrich_zero, htrX]
    ring
  linarith

/-- **Gelbrich lower bound for Sinkhorn discrepancy**: for any zero-mean probability measure `Q`
on `EuclideanSpace ℝ (Fin d)` with finite second moment and positive-definite covariance matrix,
`ENNReal.ofReal (entropyRegGelbrich S S₁ (TauCeti.covMatrix Q) ε)` lower-bounds
`sinkhornDiscrepancy (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε
  (multivariateGaussian 0 S₁) Q`. -/
theorem entropyRegGelbrich_le_sinkhornDiscrepancy
    {S S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) {ε : ℝ} (hε : 0 ≤ ε)
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ2 : MemLp id 2 Q) (hQ0 : ∫ x, x ∂Q = 0) (hQcov : (TauCeti.covMatrix Q).PosDef) :
    ENNReal.ofReal (entropyRegGelbrich S S₁ (TauCeti.covMatrix Q) ε) ≤
      sinkhornDiscrepancy (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε
        (multivariateGaussian 0 S₁) Q := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · exact entropyRegGelbrich_le_sinkhornDiscrepancy_zero hS₁ hQ2 hQ0 hQcov
  · refine le_sinkhornDiscrepancy fun γ hγ ↦ ?_
    rw [sinkhornCost_eq_mul_klDiv_add_entropyRegGelbrich hS hS₁ hQcov hε_pos hQ2 hQ0 rfl hγ]
    exact le_add_self

/-- **Exact Gaussian Sinkhorn discrepancy**: for positive-definite `S`, `S₁`, `S₂` and `0 ≤ ε`,
the Sinkhorn discrepancy between `multivariateGaussian 0 S₁` and `multivariateGaussian 0 S₂`
with reference `multivariateGaussian 0 S` equals `ENNReal.ofReal (entropyRegGelbrich S S₁ S₂ ε)`. -/
theorem sinkhornDiscrepancy_gaussian_eq
    {S S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {ε : ℝ} (hε : 0 ≤ ε) :
    sinkhornDiscrepancy (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε
      (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) =
      ENNReal.ofReal (entropyRegGelbrich S S₁ S₂ ε) := by
  refine le_antisymm ?_ ?_
  · calc sinkhornDiscrepancy (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε
          (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂)
        ≤ sinkhornCost (multivariateGaussian 0 S₁) (multivariateGaussian 0 S) ε
            (optimalSinkhornCoupling S₁ S₂ ε) :=
          sinkhornDiscrepancy_le_of_isCoupling (isCoupling_optimalSinkhornCoupling hS₁ hS₂ hε) ε
      _ = ENNReal.ofReal (entropyRegGelbrich S S₁ S₂ ε) :=
          sinkhornCost_optimalSinkhornCoupling hS hS₁ hS₂ hε
  · have h := entropyRegGelbrich_le_sinkhornDiscrepancy hS hS₁ hε
      (Q := multivariateGaussian 0 S₂) IsGaussian.memLp_two_id
      integral_id_multivariateGaussian
      (by simpa [TauCeti.Probability.covMatrix_multivariateGaussian 0 hS₂.posSemidef] using hS₂)
    simpa [TauCeti.Probability.covMatrix_multivariateGaussian 0 hS₂.posSemidef] using h

end OptimalGaussianCoupling

attribute [nolint defsWithUnderscore] sinkhornCost sinkhornDiscrepancy gelbrichD entropyRegGelbrich
  gelbrichX optimalSinkhornCoupling

end Papers.arxiv_2509_00956
