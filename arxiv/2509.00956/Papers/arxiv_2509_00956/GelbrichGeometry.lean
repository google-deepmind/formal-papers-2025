module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Cescon, Andrea Martin, Giancarlo
   Ferrari-Trecate, "On the Global Optimality of Linear Policies for Sinkhorn Distributionally
   Robust Linear Quadratic Control", arXiv:2509.00956 (v2), https://arxiv.org/abs/2509.00956.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2509_00956.GelbrichAmbiguity

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt

/-!
# Convexity and Compactness of the Entropy-Regularized Gelbrich Covariance Set

This module establishes Lemma 1 of arXiv:2509.00956v2: for any
positive-definite reference and nominal covariance matrices `S ≻ 0` and `S₁ ≻ 0` and any
regularization parameter `ε > 0` and radius `ρ ≥ 0`, the positive-definite Gelbrich covariance
set `D = {M ≻ 0 : G_ε(S₁, M) ≤ ρ}` is convex and compact, and admits uniform positive-definite
lower and trace upper bounds.

## Main statements

* `Papers.«arxiv-2509.00956».convex_gelbrichMatrixSet`: convexity of `gelbrichMatrixSet S S₁ ε ρ`.
* `Papers.«arxiv-2509.00956».exists_trace_upperBound_gelbrichMatrixSet`: uniform trace upper
  bound on `gelbrichMatrixSet S S₁ ε ρ`.
* `Papers.«arxiv-2509.00956».exists_posDef_lowerBound_gelbrichMatrixSet`: uniform positive
  definiteness lower bound on `gelbrichMatrixSet S S₁ ε ρ`.
* `Papers.«arxiv-2509.00956».isCompact_gelbrichMatrixSet`: compactness of
  `gelbrichMatrixSet S S₁ ε ρ`.

## Source correspondence

* Lemma 1: `convex_gelbrichMatrixSet`,
  `exists_trace_upperBound_gelbrichMatrixSet`, `exists_posDef_lowerBound_gelbrichMatrixSet`,
  `isCompact_gelbrichMatrixSet`.
-/

public section

namespace Papers.arxiv_2509_00956

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

section Convexity

variable {d : ℕ}

private lemma covMatrix_nnreal_smul_add
    {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁2 : MemLp id 2 Q₁) (hQ₂2 : MemLp id 2 Q₂)
    (hQ₁0 : ∫ x, x ∂Q₁ = 0) (hQ₂0 : ∫ x, x ∂Q₂ = 0)
    {a b : ℝ≥0} (hab : a + b = 1) :
    TauCeti.covMatrix (a • Q₁ + b • Q₂) =
      (a : ℝ) • TauCeti.covMatrix Q₁ + (b : ℝ) • TauCeti.covMatrix Q₂ := by
  have : IsProbabilityMeasure (a • Q₁ + b • Q₂) := ⟨by simp [← ENNReal.coe_add, hab]⟩
  have hQ₁coord : ∀ i : Fin d,
      MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ (z : Fin d → ℝ) i) 2 Q₁ := fun i ↦
    hQ₁2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hQ₂coord : ∀ i : Fin d,
      MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ (z : Fin d → ℝ) i) 2 Q₂ := fun i ↦
    hQ₂2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hint_Q₁ : ∀ i j : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z : Fin d → ℝ) i * (z : Fin d → ℝ) j) Q₁ :=
    fun i j ↦ (hQ₁coord i).integrable_mul (hQ₁coord j)
  have hint_Q₂ : ∀ i j : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z : Fin d → ℝ) i * (z : Fin d → ℝ) j) Q₂ :=
    fun i j ↦ (hQ₂coord i).integrable_mul (hQ₂coord j)
  have hint_Q₁1 : ∀ i : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z : Fin d → ℝ) i) Q₁ :=
    fun i ↦ (hQ₁coord i).integrable one_le_two
  have hint_Q₂1 : ∀ i : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z : Fin d → ℝ) i) Q₂ :=
    fun i ↦ (hQ₂coord i).integrable one_le_two
  have hmean₁ : ∀ i : Fin d,
      (∫ z : EuclideanSpace ℝ (Fin d), (z : Fin d → ℝ) i ∂Q₁) = 0 := by
    intro i
    have h := (EuclideanSpace.proj i).integral_comp_comm (hQ₁2.integrable one_le_two)
    change (∫ z : EuclideanSpace ℝ (Fin d), (z : Fin d → ℝ) i ∂Q₁) =
      (EuclideanSpace.proj i) (∫ x, x ∂Q₁) at h
    rw [h, hQ₁0, map_zero]
  have hmean₂ : ∀ i : Fin d,
      (∫ z : EuclideanSpace ℝ (Fin d), (z : Fin d → ℝ) i ∂Q₂) = 0 := by
    intro i
    have h := (EuclideanSpace.proj i).integral_comp_comm (hQ₂2.integrable one_le_two)
    change (∫ z : EuclideanSpace ℝ (Fin d), (z : Fin d → ℝ) i ∂Q₂) =
      (EuclideanSpace.proj i) (∫ x, x ∂Q₂) at h
    rw [h, hQ₂0, map_zero]
  have hsum_id : MemLp id 2 (a • Q₁ + b • Q₂) := by
    rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable]
    have h1 := (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp hQ₁2
    have h2 := (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp hQ₂2
    exact (h1.smul_measure ENNReal.coe_ne_top).add_measure (h2.smul_measure ENNReal.coe_ne_top)
  have hsum_mem : ∀ k : Fin d,
      MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ (z : Fin d → ℝ) k) 2 (a • Q₁ + b • Q₂) :=
    fun k ↦ hsum_id.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  ext i j
  simp only [TauCeti.covMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hint_Q₁a : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (z : Fin d → ℝ) i * (z : Fin d → ℝ) j)
      ((a : ℝ≥0∞) • Q₁) := (hint_Q₁ i j).smul_measure ENNReal.coe_ne_top
  have hint_Q₂b : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (z : Fin d → ℝ) i * (z : Fin d → ℝ) j)
      ((b : ℝ≥0∞) • Q₂) := (hint_Q₂ i j).smul_measure ENNReal.coe_ne_top
  have hint_Q₁1a : ∀ k : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z : Fin d → ℝ) k) ((a : ℝ≥0∞) • Q₁) :=
    fun k ↦ (hint_Q₁1 k).smul_measure ENNReal.coe_ne_top
  have hint_Q₂1b : ∀ k : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z : Fin d → ℝ) k) ((b : ℝ≥0∞) • Q₂) :=
    fun k ↦ (hint_Q₂1 k).smul_measure ENNReal.coe_ne_top
  have hq_eq : (a • Q₁ + b • Q₂ : Measure (EuclideanSpace ℝ (Fin d))) =
      (a : ℝ≥0∞) • Q₁ + (b : ℝ≥0∞) • Q₂ := rfl
  rw [hq_eq, covariance_eq_sub ?_ ?_,
    covariance_eq_sub (hQ₁coord i) (hQ₁coord j),
    covariance_eq_sub (hQ₂coord i) (hQ₂coord j)]
  · simp only [Pi.mul_apply]
    rw [integral_add_measure hint_Q₁a hint_Q₂b,
      integral_add_measure (hint_Q₁1a i) (hint_Q₂1b i),
      integral_add_measure (hint_Q₁1a j) (hint_Q₂1b j)]
    simp only [integral_smul_measure, ENNReal.coe_toReal]
    rw [hmean₁ i, hmean₁ j, hmean₂ i, hmean₂ j]
    ring
  · simpa [hq_eq] using hsum_mem i
  · simpa [hq_eq] using hsum_mem j

/-- Lemma 1 (Part 1): for `0 ≤ ε` and `0 ≤ ρ`,
`gelbrichMatrixSet S S₁ ε ρ` is convex. -/
theorem convex_gelbrichMatrixSet {S S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) {ε ρ : ℝ} (hε : 0 ≤ ε) (_hρ : 0 ≤ ρ) :
    Convex ℝ (gelbrichMatrixSet S S₁ ε ρ) := by
  intro M₁ hM₁ M₂ hM₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hM₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simpa [ha1] using hM₁
  rcases hM₁ with ⟨hM₁pos, hM₁le⟩
  rcases hM₂ with ⟨hM₂pos, hM₂le⟩
  have hMpos : (a • M₁ + b • M₂).PosDef :=
    (hM₁pos.smul ha_pos).add_posSemidef (hM₂pos.posSemidef.smul hb)
  refine ⟨hMpos, ?_⟩
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := NNReal.coe_inj.mp hab
  set P := multivariateGaussian 0 S₁
  set Q₁ := multivariateGaussian 0 M₁
  set Q₂ := multivariateGaussian 0 M₂
  set Q := a' • Q₁ + b' • Q₂
  have hQprob : IsProbabilityMeasure Q :=
    ⟨by simp [Q, ← ENNReal.coe_add, hab']⟩
  have hQ2 : MemLp id 2 Q := by
    rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable]
    have h1 := (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp
      (IsGaussian.memLp_two_id (μ := Q₁))
    have h2 := (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp
      (IsGaussian.memLp_two_id (μ := Q₂))
    exact (h1.smul_measure ENNReal.coe_ne_top).add_measure (h2.smul_measure ENNReal.coe_ne_top)
  have hQ0 : ∫ x, x ∂Q = 0 := by
    have hi1 : Integrable id (a' • Q₁) :=
      (IsGaussian.memLp_two_id (μ := Q₁)).integrable one_le_two |>.smul_measure
        ENNReal.coe_ne_top
    have hi2 : Integrable id (b' • Q₂) :=
      (IsGaussian.memLp_two_id (μ := Q₂)).integrable one_le_two |>.smul_measure
        ENNReal.coe_ne_top
    calc ∫ x, x ∂Q
        = ∫ x, id x ∂(a' • Q₁ + b' • Q₂) := rfl
      _ = ∫ x, id x ∂(a' • Q₁) + ∫ x, id x ∂(b' • Q₂) := integral_add_measure hi1 hi2
      _ = a' • ∫ x, id x ∂Q₁ + b' • ∫ x, id x ∂Q₂ := by simp
      _ = 0 := by
          have hm1 : ∫ x : EuclideanSpace ℝ (Fin d), id x ∂Q₁ = 0 :=
            integral_id_multivariateGaussian
          have hm2 : ∫ x : EuclideanSpace ℝ (Fin d), id x ∂Q₂ = 0 :=
            integral_id_multivariateGaussian
          rw [hm1, hm2, smul_zero, smul_zero, add_zero]
  have hQcov : TauCeti.covMatrix Q = a • M₁ + b • M₂ := by
    have h1 : TauCeti.covMatrix Q₁ = M₁ :=
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hM₁pos.posSemidef
    have h2 : TauCeti.covMatrix Q₂ = M₂ :=
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hM₂pos.posSemidef
    have hm1 : ∫ x : EuclideanSpace ℝ (Fin d), x ∂Q₁ = 0 :=
      integral_id_multivariateGaussian
    have hm2 : ∫ x : EuclideanSpace ℝ (Fin d), x ∂Q₂ = 0 :=
      integral_id_multivariateGaussian
    have hcm := covMatrix_nnreal_smul_add
      (IsGaussian.memLp_two_id (μ := Q₁)) (IsGaussian.memLp_two_id (μ := Q₂))
      hm1 hm2 hab'
    change TauCeti.covMatrix (a' • Q₁ + b' • Q₂) = a • M₁ + b • M₂
    rw [hcm]
    change a • TauCeti.covMatrix Q₁ + b • TauCeti.covMatrix Q₂ = a • M₁ + b • M₂
    rw [h1, h2]
  set γ₁ := optimalSinkhornCoupling S₁ M₁ ε
  set γ₂ := optimalSinkhornCoupling S₁ M₂ ε
  have hγ₁ := isCoupling_optimalSinkhornCoupling hS₁ hM₁pos hε
  have hγ₂ := isCoupling_optimalSinkhornCoupling hS₁ hM₂pos hε
  have : IsProbabilityMeasure γ₁ := hγ₁.isProbabilityMeasure
  have : IsProbabilityMeasure γ₂ := hγ₂.isProbabilityMeasure
  set γ := a' • γ₁ + b' • γ₂
  have hγ : TauCeti.IsCoupling γ P Q := by
    refine ⟨?_, ?_⟩
    · change Measure.fst (a' • γ₁ + b' • γ₂) = P
      rw [Measure.fst, Measure.map_add, Measure.map_smul, Measure.map_smul]
      · change a' • Measure.fst γ₁ + b' • Measure.fst γ₂ = P
        rw [hγ₁.fst_eq, hγ₂.fst_eq, ← add_smul, hab', one_smul]
      · exact measurable_fst.aemeasurable
      · exact measurable_fst.aemeasurable
      · exact measurable_fst
    · change Measure.snd (a' • γ₁ + b' • γ₂) = Q
      rw [Measure.snd, Measure.map_add, Measure.map_smul, Measure.map_smul]
      · change a' • Measure.snd γ₁ + b' • Measure.snd γ₂ = a' • Q₁ + b' • Q₂
        rw [hγ₁.snd_eq, hγ₂.snd_eq]
      · exact measurable_snd.aemeasurable
      · exact measurable_snd.aemeasurable
      · exact measurable_snd
  have hQcovPos : (TauCeti.covMatrix Q).PosDef := by
    rw [hQcov]
    exact hMpos
  have hgelb := entropyRegGelbrich_le_sinkhornDiscrepancy hS hS₁ hε hQ2 hQ0 hQcovPos
  rw [hQcov] at hgelb
  have hsink := sinkhornDiscrepancy_le_of_isCoupling hγ ε (μ := P)
    (ν := multivariateGaussian 0 S)
  have hcost_le : sinkhornCost P (multivariateGaussian 0 S) ε γ ≤
      ENNReal.ofReal a * sinkhornCost P (multivariateGaussian 0 S) ε γ₁ +
        ENNReal.ofReal b * sinkhornCost P (multivariateGaussian 0 S) ε γ₂ := by
    simp only [sinkhornCost_def]
    have ha_eq : (a' : ℝ≥0∞) = ENNReal.ofReal a := ENNReal.ofReal_coe_nnreal.symm
    have hb_eq : (b' : ℝ≥0∞) = ENNReal.ofReal b := ENNReal.ofReal_coe_nnreal.symm
    have hwas : (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ) =
        ENNReal.ofReal a * (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ₁) +
          ENNReal.ofReal b * (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ₂) := by
      simp only [γ, lintegral_add_measure, lintegral_smul_measure]
      change (a' : ℝ≥0∞) * _ + (b' : ℝ≥0∞) * _ = ENNReal.ofReal a * _ + ENNReal.ofReal b * _
      rw [ha_eq, hb_eq]
    have hkl : InformationTheory.klDiv γ (P.prod (multivariateGaussian 0 S)) ≤
        ENNReal.ofReal a * InformationTheory.klDiv γ₁ (P.prod (multivariateGaussian 0 S)) +
          ENNReal.ofReal b * InformationTheory.klDiv γ₂ (P.prod (multivariateGaussian 0 S)) := by
      have hkl' := InformationTheory.klDiv_smul_add_smul_le_add
        (μ₁ := γ₁) (μ₂ := γ₂)
        (ν₁ := P.prod (multivariateGaussian 0 S))
        (ν₂ := P.prod (multivariateGaussian 0 S)) hab'
      have hnu : a' • (P.prod (multivariateGaussian 0 S)) +
          b' • (P.prod (multivariateGaussian 0 S)) = P.prod (multivariateGaussian 0 S) := by
        rw [← add_smul, hab', one_smul]
      rw [hnu] at hkl'
      change InformationTheory.klDiv γ (P.prod (multivariateGaussian 0 S)) ≤
        (a' : ℝ≥0∞) * InformationTheory.klDiv γ₁ (P.prod (multivariateGaussian 0 S)) +
          (b' : ℝ≥0∞) * InformationTheory.klDiv γ₂ (P.prod (multivariateGaussian 0 S)) at hkl'
      rwa [ha_eq, hb_eq] at hkl'
    calc (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ) +
          ENNReal.ofReal ε * InformationTheory.klDiv γ (P.prod (multivariateGaussian 0 S))
        ≤ (ENNReal.ofReal a * (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ₁) +
            ENNReal.ofReal b * (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ₂)) +
            ENNReal.ofReal ε *
              (ENNReal.ofReal a * InformationTheory.klDiv γ₁ (P.prod (multivariateGaussian 0 S)) +
                ENNReal.ofReal b *
                  InformationTheory.klDiv γ₂ (P.prod (multivariateGaussian 0 S))) :=
          add_le_add hwas.le (mul_le_mul_of_nonneg_left hkl (by positivity))
      _ = ENNReal.ofReal a * ((∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ₁) +
            ENNReal.ofReal ε * InformationTheory.klDiv γ₁ (P.prod (multivariateGaussian 0 S))) +
            ENNReal.ofReal b * ((∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂γ₂) +
            ENNReal.ofReal ε * InformationTheory.klDiv γ₂ (P.prod (multivariateGaussian 0 S))) := by
          ring
  rw [sinkhornCost_optimalSinkhornCoupling hS hS₁ hM₁pos hε,
    sinkhornCost_optimalSinkhornCoupling hS hS₁ hM₂pos hε] at hcost_le
  have h1nn := entropyRegGelbrich_nonneg hS hS₁ hM₁pos hε
  have h2nn := entropyRegGelbrich_nonneg hS hS₁ hM₂pos hε
  have htot : ENNReal.ofReal (entropyRegGelbrich S S₁ (a • M₁ + b • M₂) ε) ≤
      ENNReal.ofReal (a * entropyRegGelbrich S S₁ M₁ ε + b * entropyRegGelbrich S S₁ M₂ ε) := by
    refine hgelb.trans (hsink.trans (hcost_le.trans ?_))
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (mul_nonneg ha h1nn) (mul_nonneg hb h2nn)]
  have hle_real := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (mul_nonneg ha h1nn) (mul_nonneg hb h2nn))).mp htot
  calc entropyRegGelbrich S S₁ (a • M₁ + b • M₂) ε
      ≤ a * entropyRegGelbrich S S₁ M₁ ε + b * entropyRegGelbrich S S₁ M₂ ε := hle_real
    _ ≤ a * ρ + b * ρ :=
        add_le_add (mul_le_mul_of_nonneg_left hM₁le ha) (mul_le_mul_of_nonneg_left hM₂le hb)
    _ = (a + b) * ρ := by ring
    _ = ρ := by rw [hab, one_mul]

end Convexity

section Compactness

variable {d : ℕ}

private lemma isHermitian_cfcSqrt {A : Matrix (Fin d) (Fin d) ℝ} :
    (CFC.sqrt A).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian

private lemma posSemidef_cfcSqrt {A : Matrix (Fin d) (Fin d) ℝ} :
    (CFC.sqrt A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)

private lemma posSemidef_conj_cfcSqrt {S₁ M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    (CFC.sqrt S₁ * M * CFC.sqrt S₁).PosSemidef := by
  have hR₁ : (CFC.sqrt S₁)ᴴ = CFC.sqrt S₁ := isHermitian_cfcSqrt.eq
  have h := hM.mul_mul_conjTranspose_same (CFC.sqrt S₁)
  rwa [hR₁] at h

private lemma dotProduct_self_nonneg (x : Fin d → ℝ) : 0 ≤ star x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ by simp only [star_trivial]; exact mul_self_nonneg (x i)

private lemma inner_toEuclideanLin_eq_dotProduct {M : Matrix (Fin d) (Fin d) ℝ} (x : Fin d → ℝ) :
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    ⟪u, M.toEuclideanLin u⟫ = star x ⬝ᵥ M *ᵥ x := by
  intro u
  simp only [u, star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply', conj_trivial, dotProduct, mulVec]

private lemma inner_self_toLp_eq_dotProduct (x : Fin d → ℝ) :
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    ⟪u, u⟫ = star x ⬝ᵥ x := by
  intro u
  simp only [u, star_trivial, PiLp.inner_apply, RCLike.inner_apply', conj_trivial, dotProduct]

private lemma dotProduct_mulVec_eigenbasis {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (x : Fin d → ℝ) :
    let b := hM.eigenvectorBasis
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    star x ⬝ᵥ x = ∑ i : Fin d, ⟪b i, u⟫ ^ 2 ∧
      star x ⬝ᵥ M *ᵥ x = ∑ i : Fin d, hM.eigenvalues i * ⟪b i, u⟫ ^ 2 := by
  intro b u
  have hnorm : star x ⬝ᵥ x = ∑ i : Fin d, ⟪b i, u⟫ ^ 2 := by
    have h1 : ⟪u, u⟫ = star x ⬝ᵥ x := inner_self_toLp_eq_dotProduct x
    have h2 : ∑ i : Fin d, ⟪b i, u⟫ ^ 2 = ‖u‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right u
    have h3 : ‖u‖ ^ 2 = ⟪u, u⟫ := (real_inner_self_eq_norm_sq u).symm
    exact h1.symm.trans (h3.symm.trans h2.symm)
  refine ⟨hnorm, ?_⟩
  have hrepr : ∑ i : Fin d, ⟪b i, u⟫ • b i = u := b.sum_repr' u
  have hMu : M.toEuclideanLin u =
      ∑ i : Fin d, (hM.eigenvalues i * ⟪b i, u⟫) • b i := by
    calc M.toEuclideanLin u
        = M.toEuclideanLin (∑ i : Fin d, ⟪b i, u⟫ • b i) := by rw [hrepr]
      _ = ∑ i : Fin d, M.toEuclideanLin (⟪b i, u⟫ • b i) := map_sum _ _ _
      _ = ∑ i : Fin d, (hM.eigenvalues i * ⟪b i, u⟫) • b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul]
          have heig : M.toEuclideanLin (b i) = hM.eigenvalues i • b i := by
            ext j
            exact congrFun (hM.mulVec_eigenvectorBasis i) j
          rw [heig, smul_smul, mul_comm]
  calc star x ⬝ᵥ M *ᵥ x
      = ⟪u, M.toEuclideanLin u⟫ := (inner_toEuclideanLin_eq_dotProduct x).symm
    _ = ⟪∑ i : Fin d, ⟪b i, u⟫ • b i, ∑ i : Fin d, (hM.eigenvalues i * ⟪b i, u⟫) • b i⟫ := by
        rw [hrepr, hMu]
    _ = ∑ i : Fin d, hM.eigenvalues i * ⟪b i, u⟫ ^ 2 := by
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, conj_trivial]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

private lemma trace_mul_nonneg_of_posSemidef {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hpsd : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := posSemidef_conj_cfcSqrt hB
  have htr : (A * B).trace = (CFC.sqrt A * B * CFC.sqrt A).trace := by
    calc (A * B).trace
        = (CFC.sqrt A * CFC.sqrt A * B).trace := by rw [hsq]
      _ = (CFC.sqrt A * (CFC.sqrt A * B)).trace := by rw [Matrix.mul_assoc]
      _ = (CFC.sqrt A * B * CFC.sqrt A).trace := Matrix.trace_mul_comm _ _
  rw [htr]
  exact Finset.sum_nonneg fun i _ ↦ hpsd.diag_nonneg

private lemma posSemidef_trace_smul_one_sub {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) :
    (A.trace • (1 : Matrix (Fin d) (Fin d) ℝ) - A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub hA.isHermitian, fun x ↦ ?_⟩
  set Y := CFC.sqrt A
  have hYsym : Y.IsHermitian := isHermitian_cfcSqrt
  have hYsq : Y * Y = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hquad : star x ⬝ᵥ A *ᵥ x = ∑ i : Fin d, (Y *ᵥ x) i ^ 2 := by
    have h1 : star x ⬝ᵥ A *ᵥ x = (Y *ᵥ x) ⬝ᵥ (Y *ᵥ x) := by
      rw [← hYsq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1
      ext i
      simp only [vecMul, mulVec, dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hji : Y j i = Y i j :=
        congrArg (fun Z : Matrix (Fin d) (Fin d) ℝ ↦ Z i j) hYsym.eq
      rw [hji, mul_comm]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hcs : ∑ i : Fin d, (Y *ᵥ x) i ^ 2 ≤ A.trace * (star x ⬝ᵥ x) := by
    calc ∑ i : Fin d, (Y *ᵥ x) i ^ 2
        = ∑ i : Fin d, (∑ j : Fin d, Y i j * x j) ^ 2 := rfl
      _ ≤ ∑ i : Fin d, (∑ j : Fin d, Y i j ^ 2) * (∑ j : Fin d, x j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Y i) x
      _ = (∑ i : Fin d, ∑ j : Fin d, Y i j ^ 2) * (∑ j : Fin d, x j ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = A.trace * (star x ⬝ᵥ x) := by
          congr 1
          · rw [← hYsq, Matrix.trace]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.diag_apply, Matrix.mul_apply, sq]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hji : Y j i = Y i j :=
              congrArg (fun Z : Matrix (Fin d) (Fin d) ℝ ↦ Z i j) hYsym.eq
            rw [hji]
          · simp [dotProduct, sq]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith

private lemma trace_mul_le_trace_mul_trace {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A * B).trace ≤ A.trace * B.trace := by
  have hnn := trace_mul_nonneg_of_posSemidef (posSemidef_trace_smul_one_sub hA) hB
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul] at hnn
  linarith

private lemma trace_cfcSqrt_le {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosSemidef) :
    (CFC.sqrt X).trace ≤ Real.sqrt (d * X.trace) := by
  set Y := CFC.sqrt X
  have hY : Y.PosSemidef := posSemidef_cfcSqrt
  have hYsq : Y * Y = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ)) Y.diag
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have htr_sq : (∑ i : Fin d, Y.diag i ^ 2) ≤ X.trace := by
    rw [← hYsq, Matrix.trace]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, sq]
    refine Finset.single_le_sum (f := fun j : Fin d ↦ Y i j * Y j i)
      (fun j _ ↦ ?_) (Finset.mem_univ i)
    have hsym : Y j i = Y i j :=
      congrArg (fun Z : Matrix (Fin d) (Fin d) ℝ ↦ Z i j) hY.isHermitian.eq
    rw [hsym]
    exact mul_self_nonneg (Y i j)
  have hsq_le : Y.trace ^ 2 ≤ d * X.trace := by
    calc Y.trace ^ 2 = (∑ i : Fin d, Y.diag i) ^ 2 := rfl
      _ ≤ d * ∑ i : Fin d, Y.diag i ^ 2 := hcs
      _ ≤ d * X.trace := mul_le_mul_of_nonneg_left htr_sq (Nat.cast_nonneg d)
  exact Real.le_sqrt_of_sq_le hsq_le

private lemma eigenvector_dotProduct_self {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (i : Fin d) :
    star ⇑(hM.eigenvectorBasis i) ⬝ᵥ ⇑(hM.eigenvectorBasis i) = 1 := by
  have h1 : ⟪hM.eigenvectorBasis i, hM.eigenvectorBasis i⟫ = 1 := by
    rw [orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal i i]
    simp
  exact (inner_self_toLp_eq_dotProduct ⇑(hM.eigenvectorBasis i)).symm.trans h1

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_nn := hf a (Finset.mem_insert_self a s)
      have ha_le := hfg a (Finset.mem_insert_self a s)
      have hs_nn := Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hs_le := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma det_gelbrichD_add_quarter_ge {S₁ M : Matrix (Fin d) (Fin d) ℝ}
    (_hS₁ : S₁.PosDef) (hM : M.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (ε / 2) ^ d ≤ (gelbrichD S₁ M ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
  set B := gelbrichD S₁ M ε
  have hB : B.PosSemidef := by
    dsimp only [B]
    rw [gelbrichD_def]
    exact posSemidef_cfcSqrt
  set A := B + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA : A.PosDef := by
    rw [show A = (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ) + B from add_comm _ _]
    exact (Matrix.PosDef.one.smul (by positivity : (0 : ℝ) < ε / 4)).add_posSemidef hB
  have hXpsd : (CFC.sqrt S₁ * M * CFC.sqrt S₁ +
      (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    (posSemidef_conj_cfcSqrt hM.posSemidef).add (Matrix.PosSemidef.one.smul (by positivity))
  have hB2_eq : B * B = CFC.sqrt S₁ * M * CFC.sqrt S₁ +
      (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    dsimp only [B]
    rw [gelbrichD_def]
    exact CFC.sqrt_mul_sqrt_self _ hXpsd.nonneg
  have heigA : ∀ i : Fin d, ε / 2 ≤ hA.isHermitian.eigenvalues i := by
    intro i
    let v : Fin d → ℝ := ⇑(hA.isHermitian.eigenvectorBasis i)
    have hv_norm : star v ⬝ᵥ v = 1 := eigenvector_dotProduct_self hA.isHermitian i
    have hv_eig : A *ᵥ v = (hA.isHermitian.eigenvalues i) • v :=
      hA.isHermitian.mulVec_eigenvectorBasis i
    have hv_eigB : B *ᵥ v = (hA.isHermitian.eigenvalues i - ε / 4) • v := by
      have h1 : B *ᵥ v + (ε / 4) • v = (hA.isHermitian.eigenvalues i) • v := by
        simpa only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv_eig
      ext j
      have hj := congrFun h1 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    have hv_B2 : (B * B) *ᵥ v = (hA.isHermitian.eigenvalues i - ε / 4) ^ 2 • v := by
      rw [← Matrix.mulVec_mulVec, hv_eigB, Matrix.mulVec_smul, hv_eigB, smul_smul, sq]
    have h1 : (hA.isHermitian.eigenvalues i - ε / 4) ^ 2 = star v ⬝ᵥ (B * B) *ᵥ v := by
      rw [hv_B2, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    have hquad_pos : 0 ≤ star v ⬝ᵥ (CFC.sqrt S₁ * M * CFC.sqrt S₁) *ᵥ v :=
      (posSemidef_conj_cfcSqrt hM.posSemidef).dotProduct_mulVec_nonneg v
    have h2 : (ε / 4) ^ 2 ≤ star v ⬝ᵥ (B * B) *ᵥ v := by
      rw [hB2_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
      linarith [show (ε / 4) ^ 2 = ε ^ 2 / 16 by ring]
    have h3 : 0 ≤ hA.isHermitian.eigenvalues i - ε / 4 := by
      have hquad : star v ⬝ᵥ B *ᵥ v = hA.isHermitian.eigenvalues i - ε / 4 := by
        rw [hv_eigB, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
      linarith [hB.dotProduct_mulVec_nonneg v]
    nlinarith
  have hdetA : A.det = ∏ i : Fin d, hA.isHermitian.eigenvalues i := by
    simpa using hA.isHermitian.det_eq_prod_eigenvalues
  calc (ε / 2) ^ d
      = ∏ _ : Fin d, (ε / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin d, hA.isHermitian.eigenvalues i :=
        prod_le_prod_of_nonneg Finset.univ _ _ (fun _ _ ↦ by positivity) fun i _ ↦ heigA i
    _ = A.det := hdetA.symm

private lemma det_le_trace_pow_of_posDef {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    M.det ≤ M.trace ^ d := by
  have hdet : M.det = ∏ i : Fin d, hM.isHermitian.eigenvalues i := by
    simpa using hM.isHermitian.det_eq_prod_eigenvalues
  have htr : M.trace = ∑ i : Fin d, hM.isHermitian.eigenvalues i := by
    simpa using hM.isHermitian.trace_eq_sum_eigenvalues
  calc M.det = ∏ i : Fin d, hM.isHermitian.eigenvalues i := hdet
    _ ≤ ∏ _ : Fin d, M.trace := by
        refine prod_le_prod_of_nonneg Finset.univ _ _
          (fun i _ ↦ (hM.eigenvalues_pos i).le) fun i _ ↦ ?_
        rw [htr]
        exact Finset.single_le_sum (fun j _ ↦ (hM.eigenvalues_pos j).le) (Finset.mem_univ i)
    _ = M.trace ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma dotProduct_mulVec_bounds_of_hermitian {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) {δ R : ℝ} (hlo : ∀ i : Fin d, δ ≤ hM.eigenvalues i)
    (hhi : ∀ i : Fin d, hM.eigenvalues i ≤ R) (x : Fin d → ℝ) :
    δ * (star x ⬝ᵥ x) ≤ star x ⬝ᵥ M *ᵥ x ∧ star x ⬝ᵥ M *ᵥ x ≤ R * (star x ⬝ᵥ x) := by
  obtain ⟨hnorm, hquad⟩ := dotProduct_mulVec_eigenbasis hM x
  rw [hnorm, hquad, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hhi i) (sq_nonneg _)⟩

private lemma entry_abs_le_of_dotProduct_le {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) {R : ℝ} (hR : 0 ≤ R)
    (hle : ∀ x : Fin d → ℝ, 0 ≤ star x ⬝ᵥ M *ᵥ x ∧ star x ⬝ᵥ M *ᵥ x ≤ R * (star x ⬝ᵥ x))
    (i j : Fin d) : |M i j| ≤ R := by
  let ei : Fin d → ℝ := fun k ↦ if k = i then 1 else 0
  let ej : Fin d → ℝ := fun k ↦ if k = j then 1 else 0
  have hquad_e : ∀ a b : Fin d, star (fun k : Fin d ↦ if k = a then (1 : ℝ) else 0) ⬝ᵥ
      M *ᵥ (fun k : Fin d ↦ if k = b then (1 : ℝ) else 0) = M a b := by
    intro a b
    simp [dotProduct, mulVec, star_trivial]
  have hnorm_e : ∀ a b : Fin d, star (fun k : Fin d ↦ if k = a then (1 : ℝ) else 0) ⬝ᵥ
      (fun k : Fin d ↦ if k = b then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
    intro a b
    by_cases hab : a = b <;> simp [dotProduct, star_trivial, hab, ne_comm]
  have hplus := hle (ei + ej)
  have hminus := hle (ei - ej)
  have hii := (hle ei).1
  have hjj := (hle ej).1
  have hsym : M j i = M i j := by simpa using (hM.apply j i).symm
  have hq1 : star (ei + ej) ⬝ᵥ M *ᵥ (ei + ej) = M i i + 2 * M i j + M j j := by
    simp only [star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    rw [hquad_e i i, hquad_e i j, hquad_e j i, hquad_e j j, hsym]
    ring
  have hq2 : star (ei - ej) ⬝ᵥ M *ᵥ (ei - ej) = M i i - 2 * M i j + M j j := by
    simp only [star_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    rw [hquad_e i i, hquad_e i j, hquad_e j i, hquad_e j j, hsym]
    ring
  have h1 : star (ei + ej) ⬝ᵥ (ei + ej) ≤ 4 := by
    simp only [star_add, dotProduct_add, add_dotProduct]
    rw [hnorm_e i i, hnorm_e i j, hnorm_e j i, hnorm_e j j]
    split_ifs <;> norm_num
  have h2 : star (ei - ej) ⬝ᵥ (ei - ej) ≤ 4 := by
    simp only [star_sub, dotProduct_sub, sub_dotProduct]
    rw [hnorm_e i i, hnorm_e i j, hnorm_e j i, hnorm_e j j]
    split_ifs <;> norm_num
  have hdi : star ei ⬝ᵥ M *ᵥ ei = M i i := hquad_e i i
  have hdj : star ej ⬝ᵥ M *ᵥ ej = M j j := hquad_e j j
  rw [hq1] at hplus
  rw [hq2] at hminus
  rw [hdi] at hii
  rw [hdj] at hjj
  rw [abs_le]
  constructor <;> nlinarith

/-- Uniform trace upper bound on `gelbrichMatrixSet S S₁ ε ρ` when `0 < ε`. -/
theorem exists_trace_upperBound_gelbrichMatrixSet {S S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ M ∈ gelbrichMatrixSet S S₁ ε ρ, M.trace ≤ R := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨1, zero_lt_one, fun M _ ↦ by simp⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hS1_tr : 0 ≤ S₁.trace := hS₁.posSemidef.trace_nonneg
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set a : ℝ := ε * d + 1
  have ha : 0 < a := by positivity
  set C0 : ℝ := ρ - S₁.trace - (ε / 2) * Real.log S.det
  set C1 : ℝ := (ε * d / 2) * (Real.log a - 1)
  set A1 : ℝ := d * (S₁.trace + 1)
  have hA1 : 0 < A1 := by positivity
  set B0 : ℝ := d * (ε ^ 2 / 16)
  have hB0 : 0 ≤ B0 := by positivity
  set R : ℝ := max 1 (4 * (C0 + C1 + 4 * A1 + B0 / 4 + 1))
  refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun M hM ↦ ?_⟩
  rcases hM with ⟨hMpos, hMle⟩
  set t := M.trace
  have ht : 0 < t := hMpos.trace_pos
  have hSM : 0 ≤ (S⁻¹ * M).trace :=
    trace_mul_nonneg_of_posSemidef hS.inv.posSemidef hMpos.posSemidef
  have hXpsd : (CFC.sqrt S₁ * M * CFC.sqrt S₁ +
      (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    (posSemidef_conj_cfcSqrt hMpos.posSemidef).add (Matrix.PosSemidef.one.smul (by positivity))
  have hD_le : (gelbrichD S₁ M ε).trace ≤ Real.sqrt (d * (S₁.trace * t + B0)) := by
    rw [gelbrichD_def]
    refine (trace_cfcSqrt_le hXpsd).trans (Real.sqrt_le_sqrt ?_)
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      Fintype.card_fin, B0]
    have htr_mul : (CFC.sqrt S₁ * M * CFC.sqrt S₁).trace ≤ S₁.trace * t := by
      rw [Matrix.trace_mul_comm (CFC.sqrt S₁ * M) (CFC.sqrt S₁), ← Matrix.mul_assoc,
        CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg]
      exact trace_mul_le_trace_mul_trace hS₁.posSemidef hMpos.posSemidef
    nlinarith
  have hD_amgm : 2 * (gelbrichD S₁ M ε).trace ≤ 4 * A1 + (t + B0) / 4 := by
    have hprod : d * (S₁.trace * t + B0) ≤ A1 * (t + B0) := by
      dsimp only [A1]
      have h1 : (d : ℝ) * S₁.trace ≤ d * (S₁.trace + 1) := by linarith
      have h2 : (d : ℝ) ≤ d * (S₁.trace + 1) := by linarith [mul_nonneg hd_nn hS1_tr]
      nlinarith [ht.le, hB0]
    have hsqrt_le : Real.sqrt (d * (S₁.trace * t + B0)) ≤ Real.sqrt A1 * Real.sqrt (t + B0) := by
      rw [← Real.sqrt_mul hA1.le]
      exact Real.sqrt_le_sqrt hprod
    have hsq := sq_nonneg (2 * Real.sqrt A1 - Real.sqrt (t + B0) / 2)
    have h1 : Real.sqrt A1 ^ 2 = A1 := Real.sq_sqrt hA1.le
    have h2 : Real.sqrt (t + B0) ^ 2 = t + B0 := Real.sq_sqrt (by linarith)
    nlinarith
  have hlogD_nn : 0 ≤ Real.log ((2 / ε) ^ d *
      (gelbrichD S₁ M ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) := by
    refine Real.log_nonneg ?_
    have hge := det_gelbrichD_add_quarter_ge hS₁ hMpos hε
    calc (1 : ℝ) = (2 / ε) ^ d * (ε / 2) ^ d := by
          rw [← mul_pow, show (2 / ε) * (ε / 2) = 1 by field_simp, one_pow]
      _ ≤ (2 / ε) ^ d * (gelbrichD S₁ M ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
          mul_le_mul_of_nonneg_left hge (by positivity)
  have hdetM_le : M.det ≤ t ^ d := det_le_trace_pow_of_posDef hMpos
  have hlogM_le : Real.log M.det ≤ d * Real.log t := by
    rw [← Real.log_pow]
    exact Real.log_le_log hMpos.det_pos hdetM_le
  have hlogt_le : (ε * d / 2) * Real.log t ≤ t / 2 + C1 := by
    have hlog_div : Real.log (t / a) ≤ t / a - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ht ha)
    rw [Real.log_div ht.ne' ha.ne'] at hlog_div
    have h1 : Real.log t ≤ t / a - 1 + Real.log a := by linarith
    have hcoeff_nn : 0 ≤ ε * d / 2 := by positivity
    have hcoeff_le : (ε * d / 2) / a ≤ 1 / 2 := by
      rw [div_le_div_iff₀ ha zero_lt_two]
      simp only [a]
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hcoeff_nn
    have hta : (ε * d / 2) * (t / a) ≤ t / 2 := by
      have heq : (ε * d / 2) * (t / a) = ((ε * d / 2) / a) * t := by ring
      rw [heq]
      nlinarith
    have hC1 : (ε * d / 2) * (-1 + Real.log a) = C1 := by
      simp only [C1]
      ring
    linarith
  have hlog_split : Real.log (S.det / M.det) = Real.log S.det - Real.log M.det :=
    Real.log_div hS.det_pos.ne' hMpos.det_pos.ne'
  rw [entropyRegGelbrich_def, hlog_split] at hMle
  have hquarter : t / 4 ≤ C0 + C1 + 4 * A1 + B0 / 4 + 1 := by
    simp only [C0]
    nlinarith [mul_nonneg (by positivity : 0 ≤ ε / 2) hSM,
      mul_nonneg (by positivity : 0 ≤ ε / 2) hlogD_nn]
  exact le_trans (by linarith) (le_max_right _ _)

/-- Uniform positive-definite lower bound on `gelbrichMatrixSet S S₁ ε ρ` when `0 < ε`. -/
theorem exists_posDef_lowerBound_gelbrichMatrixSet {S S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M ∈ gelbrichMatrixSet S S₁ ε ρ,
      ∀ x : Fin d → ℝ, δ * (star x ⬝ᵥ x) ≤ star x ⬝ᵥ M *ᵥ x := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨1, zero_lt_one, fun M _ x ↦ by simp⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  obtain ⟨R, hRpos, hR⟩ := exists_trace_upperBound_gelbrichMatrixSet hS hS₁ hε ρ
  set CD : ℝ := Real.sqrt (d * (S₁.trace * R + d * (ε ^ 2 / 16)))
  set L0 : ℝ := (2 / ε) * (S₁.trace - 2 * CD + (ε / 2) * Real.log S.det - ρ)
  set δdet : ℝ := Real.exp L0
  have hδdet : 0 < δdet := Real.exp_pos L0
  set δ : ℝ := δdet / R ^ (d - 1)
  have hδ : 0 < δ := div_pos hδdet (pow_pos hRpos (d - 1))
  refine ⟨δ, hδ, fun M hM x ↦ ?_⟩
  rcases hM with ⟨hMpos, hMle⟩
  have hMt : M.trace ≤ R := hR M ⟨hMpos, hMle⟩
  have hSM : 0 ≤ (S⁻¹ * M).trace :=
    trace_mul_nonneg_of_posSemidef hS.inv.posSemidef hMpos.posSemidef
  have hXpsd : (CFC.sqrt S₁ * M * CFC.sqrt S₁ +
      (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    (posSemidef_conj_cfcSqrt hMpos.posSemidef).add (Matrix.PosSemidef.one.smul (by positivity))
  have hD_le : (gelbrichD S₁ M ε).trace ≤ CD := by
    rw [gelbrichD_def]
    refine (trace_cfcSqrt_le hXpsd).trans (Real.sqrt_le_sqrt ?_)
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      Fintype.card_fin]
    have htr_mul : (CFC.sqrt S₁ * M * CFC.sqrt S₁).trace ≤ S₁.trace * M.trace := by
      rw [Matrix.trace_mul_comm (CFC.sqrt S₁ * M) (CFC.sqrt S₁), ← Matrix.mul_assoc,
        CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg]
      exact trace_mul_le_trace_mul_trace hS₁.posSemidef hMpos.posSemidef
    have h1 : S₁.trace * M.trace ≤ S₁.trace * R :=
      mul_le_mul_of_nonneg_left hMt hS₁.posSemidef.trace_nonneg
    nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have hlogD_nn : 0 ≤ Real.log ((2 / ε) ^ d *
      (gelbrichD S₁ M ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) := by
    refine Real.log_nonneg ?_
    have hge := det_gelbrichD_add_quarter_ge hS₁ hMpos hε
    calc (1 : ℝ) = (2 / ε) ^ d * (ε / 2) ^ d := by
          rw [← mul_pow, show (2 / ε) * (ε / 2) = 1 by field_simp, one_pow]
      _ ≤ (2 / ε) ^ d * (gelbrichD S₁ M ε + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
          mul_le_mul_of_nonneg_left hge (by positivity)
  have hlog_split : Real.log (S.det / M.det) = Real.log S.det - Real.log M.det :=
    Real.log_div hS.det_pos.ne' hMpos.det_pos.ne'
  rw [entropyRegGelbrich_def, hlog_split] at hMle
  have hlogM_ge : L0 ≤ Real.log M.det := by
    have h1 : S₁.trace - 2 * CD + (ε / 2) * Real.log S.det - ρ ≤ (ε / 2) * Real.log M.det := by
      nlinarith [hMpos.trace_pos, mul_nonneg (by positivity : 0 ≤ ε / 2) hSM,
        mul_nonneg (by positivity : 0 ≤ ε / 2) hlogD_nn]
    rw [← div_le_iff₀' (half_pos hε)] at h1
    calc L0 = (S₁.trace - 2 * CD + (ε / 2) * Real.log S.det - ρ) / (ε / 2) := by
          simp only [L0]; ring
      _ ≤ Real.log M.det := h1
  have hdetM_ge : δdet ≤ M.det := by
    rw [← Real.exp_log hMpos.det_pos]
    exact Real.exp_le_exp.mpr hlogM_ge
  have heig_hi : ∀ i : Fin d, hMpos.isHermitian.eigenvalues i ≤ R := fun i ↦ by
    have h1 : hMpos.isHermitian.eigenvalues i ≤ M.trace := by
      rw [hMpos.isHermitian.trace_eq_sum_eigenvalues]
      exact Finset.single_le_sum (fun j _ ↦ (hMpos.eigenvalues_pos j).le) (Finset.mem_univ i)
    exact h1.trans hMt
  have heig_lo : ∀ i : Fin d, δ ≤ hMpos.isHermitian.eigenvalues i := by
    intro i
    have hdet : M.det = ∏ j : Fin d, hMpos.isHermitian.eigenvalues j := by
      simpa using hMpos.isHermitian.det_eq_prod_eigenvalues
    have hprod_le : M.det ≤ hMpos.isHermitian.eigenvalues i * R ^ (d - 1) := by
      rw [hdet, ← Finset.mul_prod_erase Finset.univ hMpos.isHermitian.eigenvalues
        (Finset.mem_univ i)]
      refine mul_le_mul_of_nonneg_left ?_ (hMpos.eigenvalues_pos i).le
      calc ∏ j ∈ Finset.univ.erase i, hMpos.isHermitian.eigenvalues j
          ≤ ∏ _ ∈ Finset.univ.erase i, R :=
            prod_le_prod_of_nonneg (Finset.univ.erase i) _ _
              (fun j _ ↦ (hMpos.eigenvalues_pos j).le) fun j _ ↦ heig_hi j
        _ = R ^ (Finset.univ.erase i).card := by rw [Finset.prod_const]
        _ = R ^ (d - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    rw [div_le_iff₀ (pow_pos hRpos (d - 1))]
    exact hdetM_ge.trans hprod_le
  exact (dotProduct_mulVec_bounds_of_hermitian hMpos.isHermitian heig_lo heig_hi x).1

private lemma isClosed_isHermitian_fst :
    IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ | p.1.IsHermitian} := by
  have heq : {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ | p.1.IsHermitian} =
      {p | ∀ i j : Fin d, p.1 j i = p.1 i j} := by
    ext p
    exact ⟨fun h i j ↦ by simpa using (h.apply j i).symm,
      fun h ↦ by ext i j; simp [h i j]⟩
  have hcont : ∀ i j : Fin d,
      Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦ p.1 i j) :=
    fun i j ↦ (continuous_apply_apply i j).comp continuous_fst
  rw [heq, Set.ofPred_forall]
  refine isClosed_iInter fun i ↦ ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_eq (hcont j i) (hcont i j)

private lemma isClosed_isHermitian_snd :
    IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ | p.2.IsHermitian} := by
  have heq : {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ | p.2.IsHermitian} =
      {p | ∀ i j : Fin d, p.2 j i = p.2 i j} := by
    ext p
    exact ⟨fun h i j ↦ by simpa using (h.apply j i).symm,
      fun h ↦ by ext i j; simp [h i j]⟩
  have hcont : ∀ i j : Fin d,
      Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦ p.2 i j) :=
    fun i j ↦ (continuous_apply_apply i j).comp continuous_snd
  rw [heq, Set.ofPred_forall]
  refine isClosed_iInter fun i ↦ ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_eq (hcont j i) (hcont i j)

private lemma isCompact_gelbrichPairSet
    {S S₁ : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {ε : ℝ} (hε : 0 < ε) (ρ : ℝ)
    {δ R RE δdet : ℝ} (hδpos : 0 < δ) (hRpos : 0 < R) (hREpos : 0 < RE) (hδdet : 0 < δdet)
    (R₁ : Matrix (Fin d) (Fin d) ℝ) :
    IsCompact {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
      p.1.IsHermitian ∧ p.2.IsHermitian ∧
      (∀ x : Fin d → ℝ, δ * (star x ⬝ᵥ x) ≤ star x ⬝ᵥ p.1 *ᵥ x) ∧
      (∀ x : Fin d → ℝ, star x ⬝ᵥ p.1 *ᵥ x ≤ R * (star x ⬝ᵥ x)) ∧
      (∀ x : Fin d → ℝ, 0 ≤ star x ⬝ᵥ p.2 *ᵥ x) ∧
      (∀ x : Fin d → ℝ, star x ⬝ᵥ p.2 *ᵥ x ≤ RE * (star x ⬝ᵥ x)) ∧
      p.2 * p.2 = R₁ * p.1 * R₁ + (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      δdet ≤ p.1.det ∧
      (ε / 4) ^ d ≤ (p.2 + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ∧
      S₁.trace + p.1.trace - 2 * p.2.trace + (ε / 2) * (S⁻¹ * p.1).trace +
        (ε / 2) * Real.log (S.det / p.1.det) +
        (ε / 2) * Real.log ((2 / ε) ^ d *
          (p.2 + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) ≤ ρ} := by
  let K0 : Set (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :=
    {p | p.1.IsHermitian ∧ p.2.IsHermitian ∧
      (∀ x : Fin d → ℝ, δ * (star x ⬝ᵥ x) ≤ star x ⬝ᵥ p.1 *ᵥ x) ∧
      (∀ x : Fin d → ℝ, star x ⬝ᵥ p.1 *ᵥ x ≤ R * (star x ⬝ᵥ x)) ∧
      (∀ x : Fin d → ℝ, 0 ≤ star x ⬝ᵥ p.2 *ᵥ x) ∧
      (∀ x : Fin d → ℝ, star x ⬝ᵥ p.2 *ᵥ x ≤ RE * (star x ⬝ᵥ x)) ∧
      p.2 * p.2 = R₁ * p.1 * R₁ + (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      δdet ≤ p.1.det ∧
      (ε / 4) ^ d ≤ (p.2 + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det}
  have hquad1 : ∀ x : Fin d → ℝ, Continuous
      (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦ star x ⬝ᵥ p.1 *ᵥ x) := by
    intro x
    simp only [dotProduct, mulVec, star_trivial]
    fun_prop
  have hquad2 : ∀ x : Fin d → ℝ, Continuous
      (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦ star x ⬝ᵥ p.2 *ᵥ x) := by
    intro x
    simp only [dotProduct, mulVec, star_trivial]
    fun_prop
  have hK0_closed : IsClosed K0 := by
    have h3 : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
        ∀ x : Fin d → ℝ, δ * (star x ⬝ᵥ x) ≤ star x ⬝ᵥ p.1 *ᵥ x} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_le continuous_const (hquad1 x)
    have h4 : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
        ∀ x : Fin d → ℝ, star x ⬝ᵥ p.1 *ᵥ x ≤ R * (star x ⬝ᵥ x)} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_le (hquad1 x) continuous_const
    have h5 : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
        ∀ x : Fin d → ℝ, 0 ≤ star x ⬝ᵥ p.2 *ᵥ x} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_le continuous_const (hquad2 x)
    have h6 : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
        ∀ x : Fin d → ℝ, star x ⬝ᵥ p.2 *ᵥ x ≤ RE * (star x ⬝ᵥ x)} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_le (hquad2 x) continuous_const
    have h7 : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
        p.2 * p.2 = R₁ * p.1 * R₁ + (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ)} :=
      isClosed_eq (continuous_snd.mul continuous_snd)
        (((continuous_const.mul continuous_fst).mul continuous_const).add continuous_const)
    have h8 : IsClosed
        {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ | δdet ≤ p.1.det} :=
      isClosed_le continuous_const continuous_fst.matrix_det
    have h9 : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
        (ε / 4) ^ d ≤ (p.2 + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det} :=
      isClosed_le continuous_const (continuous_snd.add continuous_const).matrix_det
    exact isClosed_isHermitian_fst.inter (isClosed_isHermitian_snd.inter
      (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter (h8.inter h9)))))))
  let g : (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) → ℝ :=
    fun p ↦ S₁.trace + p.1.trace - 2 * p.2.trace + (ε / 2) * (S⁻¹ * p.1).trace +
      (ε / 2) * Real.log (S.det / p.1.det) +
      (ε / 2) * Real.log ((2 / ε) ^ d *
        (p.2 + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det)
  have hdet1_pos : ∀ p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ,
      p ∈ K0 → 0 < p.1.det := fun p hp ↦ lt_of_lt_of_le hδdet hp.2.2.2.2.2.2.2.1
  have hdet2_pos : ∀ p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ,
      p ∈ K0 → 0 < (p.2 + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
    fun p hp ↦ lt_of_lt_of_le (pow_pos (by positivity) d) hp.2.2.2.2.2.2.2.2
  have hg_cont : ContinuousOn g K0 := by
    refine (((((continuousOn_const.add continuous_fst.matrix_trace.continuousOn).sub
      (continuousOn_const.mul continuous_snd.matrix_trace.continuousOn)).add
      (continuousOn_const.mul (continuous_const.mul continuous_fst).matrix_trace.continuousOn)).add
      (continuousOn_const.mul (ContinuousOn.log
        (continuousOn_const.div continuous_fst.matrix_det.continuousOn fun p hp ↦
          (hdet1_pos p hp).ne')
        fun p hp ↦ (div_pos hS.det_pos (hdet1_pos p hp)).ne'))).add
      (continuousOn_const.mul (ContinuousOn.log
        (continuousOn_const.mul (continuous_snd.add continuous_const).matrix_det.continuousOn)
        fun p hp ↦ (mul_pos (pow_pos (div_pos two_pos hε) d) (hdet2_pos p hp)).ne')))
  have hDtilde_eq : {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
      p.1.IsHermitian ∧ p.2.IsHermitian ∧
      (∀ x : Fin d → ℝ, δ * (star x ⬝ᵥ x) ≤ star x ⬝ᵥ p.1 *ᵥ x) ∧
      (∀ x : Fin d → ℝ, star x ⬝ᵥ p.1 *ᵥ x ≤ R * (star x ⬝ᵥ x)) ∧
      (∀ x : Fin d → ℝ, 0 ≤ star x ⬝ᵥ p.2 *ᵥ x) ∧
      (∀ x : Fin d → ℝ, star x ⬝ᵥ p.2 *ᵥ x ≤ RE * (star x ⬝ᵥ x)) ∧
      p.2 * p.2 = R₁ * p.1 * R₁ + (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      δdet ≤ p.1.det ∧
      (ε / 4) ^ d ≤ (p.2 + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ∧
      S₁.trace + p.1.trace - 2 * p.2.trace + (ε / 2) * (S⁻¹ * p.1).trace +
        (ε / 2) * Real.log (S.det / p.1.det) +
        (ε / 2) * Real.log ((2 / ε) ^ d *
          (p.2 + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) ≤ ρ} =
      K0 ∩ g ⁻¹' Set.Iic ρ := by
    ext p
    simp only [K0, g, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
    tauto
  rw [hDtilde_eq]
  have hclosed : IsClosed (K0 ∩ g ⁻¹' Set.Iic ρ) :=
    hg_cont.preimage_isClosed_of_isClosed hK0_closed isClosed_Iic
  set Bbox : Set (Matrix (Fin d) (Fin d) ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-max R RE) (max R RE)
  have hbox_compact : IsCompact Bbox :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : K0 ∩ g ⁻¹' Set.Iic ρ ⊆ Bbox ×ˢ Bbox := by
    rintro p ⟨⟨h1, h2, hlo1, hhi1, hlo2, hhi2, _⟩, _⟩
    have hb1 : ∀ x : Fin d → ℝ,
        0 ≤ star x ⬝ᵥ p.1 *ᵥ x ∧ star x ⬝ᵥ p.1 *ᵥ x ≤ R * (star x ⬝ᵥ x) := fun x ↦
      ⟨le_trans (mul_nonneg hδpos.le (dotProduct_self_nonneg x)) (hlo1 x), hhi1 x⟩
    have hb2 : ∀ x : Fin d → ℝ,
        0 ≤ star x ⬝ᵥ p.2 *ᵥ x ∧ star x ⬝ᵥ p.2 *ᵥ x ≤ RE * (star x ⬝ᵥ x) :=
      fun x ↦ ⟨hlo2 x, hhi2 x⟩
    refine ⟨?_, ?_⟩
    · intro i _ j _
      rw [Set.mem_Icc, ← abs_le]
      exact (entry_abs_le_of_dotProduct_le h1 hRpos.le hb1 i j).trans (le_max_left _ _)
    · intro i _ j _
      rw [Set.mem_Icc, ← abs_le]
      exact (entry_abs_le_of_dotProduct_le h2 hREpos.le hb2 i j).trans (le_max_right _ _)
  exact IsCompact.of_isClosed_subset (hbox_compact.prod hbox_compact) hclosed hsub

/-- Lemma 1 (Part 2): for `0 < ε`,
`gelbrichMatrixSet S S₁ ε ρ` is compact. -/
theorem isCompact_gelbrichMatrixSet {S S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) :
    IsCompact (gelbrichMatrixSet S S₁ ε ρ) := by
  by_cases hd : d = 0
  · subst hd
    exact Set.Subsingleton.isCompact fun _ _ _ _ ↦ Subsingleton.elim _ _
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  obtain ⟨R, hRpos, hR⟩ := exists_trace_upperBound_gelbrichMatrixSet hS hS₁ hε ρ
  obtain ⟨δ, hδpos, hδ⟩ := exists_posDef_lowerBound_gelbrichMatrixSet hS hS₁ hε ρ
  set R₁ := CFC.sqrt S₁
  have hR₁sq : R₁ * R₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  set RE : ℝ := S₁.trace * R + d * (ε ^ 2 / 16) + 1
  have hREpos : 0 < RE := by
    have := hS₁.posSemidef.trace_nonneg
    positivity
  set δdet : ℝ := δ ^ d
  have hδdet : 0 < δdet := pow_pos hδpos d
  set Dtilde : Set (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :=
    {p | p.1.IsHermitian ∧ p.2.IsHermitian ∧
      (∀ x : Fin d → ℝ, δ * (star x ⬝ᵥ x) ≤ star x ⬝ᵥ p.1 *ᵥ x) ∧
      (∀ x : Fin d → ℝ, star x ⬝ᵥ p.1 *ᵥ x ≤ R * (star x ⬝ᵥ x)) ∧
      (∀ x : Fin d → ℝ, 0 ≤ star x ⬝ᵥ p.2 *ᵥ x) ∧
      (∀ x : Fin d → ℝ, star x ⬝ᵥ p.2 *ᵥ x ≤ RE * (star x ⬝ᵥ x)) ∧
      p.2 * p.2 = R₁ * p.1 * R₁ + (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      δdet ≤ p.1.det ∧
      (ε / 4) ^ d ≤ (p.2 + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ∧
      S₁.trace + p.1.trace - 2 * p.2.trace + (ε / 2) * (S⁻¹ * p.1).trace +
        (ε / 2) * Real.log (S.det / p.1.det) +
        (ε / 2) * Real.log ((2 / ε) ^ d *
          (p.2 + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) ≤ ρ}
  have himg : Prod.fst '' Dtilde = gelbrichMatrixSet S S₁ ε ρ := by
    ext M
    simp only [Set.mem_image, Prod.exists, mem_gelbrichMatrixSet, Dtilde, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, E, hmem, ha⟩
      subst ha
      have hM1 : a.IsHermitian := hmem.1
      have hE2 : E.IsHermitian := hmem.2.1
      have hMlo : ∀ x : Fin d → ℝ, δ * (star x ⬝ᵥ x) ≤ star x ⬝ᵥ a *ᵥ x := hmem.2.2.1
      have hElo : ∀ x : Fin d → ℝ, 0 ≤ star x ⬝ᵥ E *ᵥ x := hmem.2.2.2.2.1
      have hEsq : E * E = R₁ * a * R₁ + (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
        hmem.2.2.2.2.2.2.1
      have hg : S₁.trace + a.trace - 2 * E.trace + (ε / 2) * (S⁻¹ * a).trace +
          (ε / 2) * Real.log (S.det / a.det) +
          (ε / 2) * Real.log ((2 / ε) ^ d *
            (E + (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) ≤ ρ :=
        hmem.2.2.2.2.2.2.2.2.2
      have hMpos : a.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨hM1, fun x hx ↦ ?_⟩
        have hxx : 0 < star x ⬝ᵥ x := by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
          have hnn : ∀ j : Fin d, 0 ≤ star x j * x j := fun j ↦ by
            simp only [star_trivial]
            exact mul_self_nonneg (x j)
          have hpos_i : 0 < star x i * x i := by
            simp only [star_trivial]
            exact mul_self_pos.mpr hi
          exact Finset.sum_pos' (fun j _ ↦ hnn j) ⟨i, Finset.mem_univ i, hpos_i⟩
        exact lt_of_lt_of_le (mul_pos hδpos hxx) (hMlo x)
      have hEpsd : E.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        exact ⟨hE2, hElo⟩
      have hEeq : E = gelbrichD S₁ a ε := by
        rw [gelbrichD_def, ← hEsq]
        exact (CFC.sqrt_mul_self E hEpsd.nonneg).symm
      rw [hEeq] at hg
      refine ⟨hMpos, ?_⟩
      simpa [entropyRegGelbrich_def] using hg
    · rintro ⟨hMpos, hMle⟩
      have hEpsd : (gelbrichD S₁ M ε).PosSemidef := by
        rw [gelbrichD_def]
        exact posSemidef_cfcSqrt
      have hMt : M.trace ≤ R := hR M ⟨hMpos, hMle⟩
      have heig_hi : ∀ i : Fin d, hMpos.isHermitian.eigenvalues i ≤ R := fun i ↦ by
        have htr : M.trace = ∑ j : Fin d, hMpos.isHermitian.eigenvalues j := by
          simpa using hMpos.isHermitian.trace_eq_sum_eigenvalues
        have h1 : hMpos.isHermitian.eigenvalues i ≤ M.trace := by
          rw [htr]
          exact Finset.single_le_sum (fun j _ ↦ (hMpos.eigenvalues_pos j).le) (Finset.mem_univ i)
        exact h1.trans hMt
      have hMhi : ∀ x : Fin d → ℝ, star x ⬝ᵥ M *ᵥ x ≤ R * (star x ⬝ᵥ x) := fun x ↦
        (dotProduct_mulVec_bounds_of_hermitian hMpos.isHermitian
          (fun i ↦ (hMpos.eigenvalues_pos i).le) heig_hi x).2
      have hXpsd : (CFC.sqrt S₁ * M * CFC.sqrt S₁ +
          (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        (posSemidef_conj_cfcSqrt hMpos.posSemidef).add (Matrix.PosSemidef.one.smul (by positivity))
      have hEsq : gelbrichD S₁ M ε * gelbrichD S₁ M ε =
          R₁ * M * R₁ + (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [gelbrichD_def]
        exact CFC.sqrt_mul_sqrt_self _ hXpsd.nonneg
      have hEhi : ∀ x : Fin d → ℝ,
          star x ⬝ᵥ (gelbrichD S₁ M ε) *ᵥ x ≤ RE * (star x ⬝ᵥ x) := by
        intro x
        set E := gelbrichD S₁ M ε
        have htrE2 : (E * E).trace ≤ RE := by
          have htr_mul : (R₁ * M * R₁).trace ≤ S₁.trace * M.trace := by
            calc (R₁ * M * R₁).trace
                = (R₁ * R₁ * M).trace := by
                  rw [Matrix.trace_mul_comm (R₁ * M) R₁, ← Matrix.mul_assoc]
              _ = (S₁ * M).trace := by rw [hR₁sq]
              _ ≤ S₁.trace * M.trace :=
                  trace_mul_le_trace_mul_trace hS₁.posSemidef hMpos.posSemidef
          have h2 : S₁.trace * M.trace ≤ S₁.trace * R :=
            mul_le_mul_of_nonneg_left hMt hS₁.posSemidef.trace_nonneg
          calc (E * E).trace
              = (R₁ * M * R₁ + (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ)).trace := by
                rw [hEsq]
            _ = (R₁ * M * R₁).trace + (ε ^ 2 / 16) * d := by
                simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
            _ ≤ S₁.trace * R + d * (ε ^ 2 / 16) := by linarith
            _ ≤ RE := by dsimp only [RE]; linarith
        have hE2psd : (E * E).PosSemidef := by
          have h : (E * (1 : Matrix (Fin d) (Fin d) ℝ) * Eᴴ).PosSemidef :=
            Matrix.PosSemidef.one.mul_mul_conjTranspose_same E
          rwa [Matrix.mul_one, hEpsd.isHermitian.eq] at h
        let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
        let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (E *ᵥ x)
        have huw : ⟪u, w⟫ = star x ⬝ᵥ E *ᵥ x := inner_toEuclideanLin_eq_dotProduct x
        have hww : star x ⬝ᵥ (E * E) *ᵥ x = ⟪w, w⟫ := by
          have h1 : star x ⬝ᵥ (E * E) *ᵥ x = star (E *ᵥ x) ⬝ᵥ (E *ᵥ x) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            congr 1
            ext i
            simp only [vecMul, mulVec, dotProduct, star_trivial]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hji : E j i = E i j :=
              congrArg (fun Z : Matrix (Fin d) (Fin d) ℝ ↦ Z i j) hEpsd.isHermitian.eq
            rw [hji, mul_comm]
          exact h1.trans (inner_self_toLp_eq_dotProduct (E *ᵥ x)).symm
        have hE2_le : star x ⬝ᵥ (E * E) *ᵥ x ≤ RE * (star x ⬝ᵥ x) := by
          have hsub := (posSemidef_trace_smul_one_sub hE2psd).dotProduct_mulVec_nonneg x
          simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_sub, dotProduct_smul, smul_eq_mul] at hsub
          have hxx : 0 ≤ star x ⬝ᵥ x := dotProduct_self_nonneg x
          nlinarith
        have hcs : (star x ⬝ᵥ E *ᵥ x) ^ 2 ≤ (star x ⬝ᵥ x) * (RE * (star x ⬝ᵥ x)) := by
          have h1 : ⟪u, w⟫ * ⟪u, w⟫ ≤ ⟪u, u⟫ * ⟪w, w⟫ := real_inner_mul_inner_self_le u w
          have huu : ⟪u, u⟫ = star x ⬝ᵥ x := inner_self_toLp_eq_dotProduct x
          rw [huw, huu, ← hww, ← sq] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hE2_le (dotProduct_self_nonneg x))
        have hsq : (star x ⬝ᵥ E *ᵥ x) ^ 2 ≤ (RE * (star x ⬝ᵥ x)) ^ 2 := by
          have hxx : 0 ≤ star x ⬝ᵥ x := dotProduct_self_nonneg x
          have hRE1 : 1 ≤ RE := by
            dsimp only [RE]
            linarith [mul_nonneg hS₁.posSemidef.trace_nonneg hRpos.le,
              show (0 : ℝ) ≤ d * (ε ^ 2 / 16) by positivity]
          nlinarith [sq_nonneg (star x ⬝ᵥ x)]
        have hRExx : 0 ≤ RE * (star x ⬝ᵥ x) :=
          mul_nonneg hREpos.le (dotProduct_self_nonneg x)
        nlinarith [abs_le_of_sq_le_sq' hsq hRExx]
      have hdetM_ge : δdet ≤ M.det := by
        have hdet : M.det = ∏ i : Fin d, hMpos.isHermitian.eigenvalues i := by
          simpa using hMpos.isHermitian.det_eq_prod_eigenvalues
        have hlo_eig : ∀ i : Fin d, δ ≤ hMpos.isHermitian.eigenvalues i := fun i ↦ by
          let v : Fin d → ℝ := ⇑(hMpos.isHermitian.eigenvectorBasis i)
          have hv_eig : M *ᵥ v = (hMpos.isHermitian.eigenvalues i) • v :=
            hMpos.isHermitian.mulVec_eigenvectorBasis i
          have hv_norm : star v ⬝ᵥ v = 1 := eigenvector_dotProduct_self hMpos.isHermitian i
          have hlo := hδ M ⟨hMpos, hMle⟩ v
          rw [hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, mul_one] at hlo
          exact hlo
        calc δdet = δ ^ d := rfl
          _ = ∏ _ : Fin d, δ := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ i : Fin d, hMpos.isHermitian.eigenvalues i :=
              prod_le_prod_of_nonneg Finset.univ _ _ (fun _ _ ↦ hδpos.le) fun i _ ↦ hlo_eig i
          _ = M.det := hdet.symm
      have hdetD_ge : (ε / 4) ^ d ≤ (gelbrichD S₁ M ε +
          (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
        refine le_trans ?_ (det_gelbrichD_add_quarter_ge hS₁ hMpos hε)
        exact pow_le_pow_left₀ (by positivity) (by linarith) d
      refine ⟨M, gelbrichD S₁ M ε, ⟨hMpos.isHermitian, hEpsd.isHermitian, hδ M ⟨hMpos, hMle⟩,
        hMhi, fun x ↦ hEpsd.dotProduct_mulVec_nonneg x, hEhi, hEsq, hdetM_ge, hdetD_ge, ?_⟩, rfl⟩
      simpa [entropyRegGelbrich_def] using hMle
  rw [← himg]
  exact IsCompact.image
    (isCompact_gelbrichPairSet hS hε ρ hδpos hRpos hREpos hδdet R₁) continuous_fst

end Compactness

end
end Papers.arxiv_2509_00956
