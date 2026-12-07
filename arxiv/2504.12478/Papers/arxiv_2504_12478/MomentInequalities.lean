module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Diaconu, "Moment Inequalities for
   Suprema of Gaussian Random Processes", arXiv:2504.12478, https://arxiv.org/abs/2504.12478.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.HasLaw

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.CovarianceBilin
import Papers.arxiv_2504_12478.GaussianCorrelation
import Papers.arxiv_2504_12478.SmoothMaxApprox
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Moment Inequalities for Suprema of Gaussian Random Processes

This module formalizes Theorem 1 (`\label{extsudfer}`, `\eqref{strcondd}`), its arbitrary index-set
extension (Section 1), the variance-condition reformulation `\eqref{condd}`, and the Corollary
and Remark of Section 2 of Simona Diaconu, *Moment Inequalities for Suprema of
Gaussian Random Processes* (`arXiv:2504.12478v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_12478.moment_sup_abs_le_of_cov_le` and
  `moment_sup_abs_process_le_of_cov_le`: **Theorem 1** for general centered multivariate
  Gaussian vectors and centered Gaussian
  processes indexed by `Fin k` (`k ≥ 1`) under
  `2 |Σ^X_{ij} - Σ^Y_{ij}| ≤ Σ^Y_{ii} - Σ^X_{ii} + Σ^Y_{jj} - Σ^X_{jj}`.
* `Papers.arxiv_2504_12478.sSup_finset_moment_sup_abs_le_of_cov_le`: extension of Theorem 1 to
  arbitrary index sets `T` via finite subsets (Section 1).
* `Papers.arxiv_2504_12478.sq_sub_integral_le_iff_cov_le`: algebraic equivalence `\eqref{condd}`
  between `𝔼[(X_i - X_j)^2] ≤ 𝔼[(Y_i - Y_j)^2]` and
  `2 (Σ^Y_{ij} - Σ^X_{ij}) ≤ Σ^Y_{ii} - Σ^X_{ii} + Σ^Y_{jj} - Σ^X_{jj}`.
* `moment_sup_abs_le_of_sq_sub_le`: **Corollary** of Section 2 bounding `𝔼[(max_i |X_i|)^m]`
  under the Sudakov–Fernique increment condition.
* `Papers.arxiv_2504_12478.stdGaussian_abs_moment_mul_le_moment_sup_abs` and
  `Papers.arxiv_2504_12478.moment_sup_abs_le_two_pow_mul_of_var_le`: **Remark** of Section 2
  comparing `𝔼[(max_i |Y_i|)^m]` with `(max_i √𝔼[Y_i^2])^m 𝔼[|g|^m]` and yielding the
  multiplicative factor `2^{m - 1} (2^{m / 2} + 1)`.

## Source correspondence

* Section 1 (`\label{extsudfer}`, `\eqref{strcondd}`, and arbitrary-`T` supremum extension):
  `moment_sup_abs_le_of_cov_le`, `moment_sup_abs_process_le_of_cov_le`,
  `sSup_finset_moment_sup_abs_le_of_cov_le`.
* Section 2 (`\label{sect1}`, `\eqref{condd}`, Corollary, and Remark):
  `sq_sub_integral_le_iff_cov_le`, `moment_sup_abs_le_of_sq_sub_le`,
  `stdGaussian_abs_moment_mul_le_moment_sup_abs`, `moment_sup_abs_le_two_pow_mul_of_var_le`.

## Formalization Notes

* None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Topology Matrix MatrixOrder ENNReal RealInnerProductSpace

namespace Papers.arxiv_2504_12478

/-! ### 1. Gaussian Perturbation Laws and Process Extraction Helpers -/

/-- All-ones `k × k` real matrix `J_{ij} = 1`. -/
def onesMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `onesMatrix`. -/
theorem onesMatrix_apply (k : ℕ) (i j : Fin k) : onesMatrix k i j = 1 := by rfl

/-- The all-ones matrix `onesMatrix k` is positive semidefinite. -/
theorem onesMatrix_posSemidef (k : ℕ) : (onesMatrix k).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; simp [onesMatrix]
  · simp only [star_trivial, onesMatrix_apply, mul_one]
    have heq : (x.sum fun _ xi ↦ x.sum fun _ xj ↦ xi * xj) =
        (x.sum fun _ xi ↦ xi) * (x.sum fun _ xj ↦ xj) := by
      simp [Finsupp.mul_sum, mul_comm]
    rw [heq]
    exact mul_self_nonneg _

/-- Adding an independent standard Gaussian perturbation `ε • ξ` to `X ~ N(0, SX)` yields
`X + ε • ξ ~ N(0, SX + ε^2 • 1)`. -/
private lemma hasLaw_add_smul_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X ξ : Ω → EuclideanSpace ℝ (Fin k)}
    {SX : Matrix (Fin k) (Fin k) ℝ} (hSX : SX.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 SX) P)
    (hξ : HasLaw ξ (multivariateGaussian 0 1) P)
    (hindep : IndepFun X ξ P) (ε : ℝ) :
    HasLaw (fun ω ↦ X ω + ε • ξ ω) (multivariateGaussian 0 (SX + ε ^ 2 • 1)) P where
  aemeasurable := hX.aemeasurable.add (hξ.aemeasurable.const_smul ε)
  map_eq := by
    have : IsProbabilityMeasure P := hX.isProbabilityMeasure
    let L : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) →L[ℝ]
        EuclideanSpace ℝ (Fin k) :=
      ContinuousLinearMap.fst ℝ _ _ + ε • ContinuousLinearMap.snd ℝ _ _
    have hpair : HasGaussianLaw (fun ω ↦ (X ω, ξ ω)) P :=
      hindep.hasGaussianLaw hX.hasGaussianLaw hξ.hasGaussianLaw
    have hfn : (fun ω ↦ X ω + ε • ξ ω) = fun ω ↦ L (X ω, ξ ω) := by
      ext ω; simp [L]
    have hgauss : IsGaussian (P.map (fun ω ↦ X ω + ε • ξ ω)) := by
      rw [hfn]; exact (hpair.map_fun L).isGaussian_map
    have hS_psd : (SX + ε ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef :=
      hSX.add (Matrix.PosSemidef.one.smul (sq_nonneg ε))
    have hintX : Integrable X P := by
      have hm1 : Integrable (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
          (multivariateGaussian 0 SX) := IsGaussian.integrable_id
      have hm2 : Integrable (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
          (P.map X) := by rwa [hX.map_eq]
      exact (integrable_map_measure hm2.aestronglyMeasurable hX.aemeasurable).mp hm2
    have hintξ : Integrable ξ P := by
      have hm1 : Integrable (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
          (multivariateGaussian 0 1) := IsGaussian.integrable_id
      have hm2 : Integrable (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
          (P.map ξ) := by rwa [hξ.map_eq]
      exact (integrable_map_measure hm2.aestronglyMeasurable hξ.aemeasurable).mp hm2
    apply IsGaussian.ext
    · change ∫ x, id x ∂P.map (fun ω ↦ X ω + ε • ξ ω) = _
      have hm_sum : AEStronglyMeasurable (fun ω ↦ X ω + ε • ξ ω) P :=
        hX.aemeasurable.aestronglyMeasurable.add (hξ.aemeasurable.aestronglyMeasurable.const_smul ε)
      rw [integral_map hm_sum.aemeasurable aestronglyMeasurable_id]
      simp only [id_eq, integral_id_multivariateGaussian]
      have hint_add := integral_add hintX (hintξ.smul ε)
      have hint_sm := integral_smul ε ξ (μ := P)
      dsimp only [Pi.add_apply, Pi.smul_apply] at hint_add
      have h0X : ∫ ω, X ω ∂P = 0 := by
        change ∫ ω, id (X ω) ∂P = 0
        rw [← integral_map hX.aemeasurable aestronglyMeasurable_id, hX.map_eq]
        exact integral_id_multivariateGaussian'
      have h0ξ : ∫ ω, ξ ω ∂P = 0 := by
        change ∫ ω, id (ξ ω) ∂P = 0
        rw [← integral_map hξ.aemeasurable aestronglyMeasurable_id, hξ.map_eq]
        exact integral_id_multivariateGaussian'
      rw [hint_add, hint_sm, h0X, h0ξ, smul_zero, add_zero]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
        fun i j ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov, covariance_map, covarianceBilin_multivariateGaussian hS_psd]
      · have hproj (r : Fin k) :
            (fun u : EuclideanSpace ℝ (Fin k) ↦
              ⟪(EuclideanSpace.basisFun (Fin k) ℝ).toBasis r, u⟫) ∘
              (fun ω ↦ X ω + ε • ξ ω) =
            (fun ω ↦ X ω r) + (fun ω ↦ ε * ξ ω r) := by
          ext ω; simp [PiLp.inner_apply]
        have hXm (r : Fin k) : MemLp (fun ω ↦ X ω r) 2 P :=
          memLp_two_coord_of_hasLaw_multivariateGaussian hX r
        have hξm (r : Fin k) : MemLp (fun ω ↦ ξ ω r) 2 P :=
          memLp_two_coord_of_hasLaw_multivariateGaussian hξ r
        have hind_ij (a b : Fin k) : IndepFun (fun ω ↦ X ω a) (fun ω ↦ ξ ω b) P :=
          hindep.comp (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable
            (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable
        have hcovX : cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] = SX i j := by
          have hm_i : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) (P.map X) :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
          have hm_j : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) (P.map X) :=
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
          change cov[(fun x : EuclideanSpace ℝ (Fin k) ↦ x i) ∘ X,
            (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) ∘ X; P] = SX i j
          rw [← covariance_map hm_i hm_j hX.aemeasurable, hX.map_eq,
            covariance_eval_multivariateGaussian hSX]
        have hcovξ : cov[fun ω ↦ ξ ω i, fun ω ↦ ξ ω j; P] =
            (1 : Matrix (Fin k) (Fin k) ℝ) i j := by
          have hm_i : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) (P.map ξ) :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
          have hm_j : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) (P.map ξ) :=
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
          change cov[(fun x : EuclideanSpace ℝ (Fin k) ↦ x i) ∘ ξ,
            (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) ∘ ξ; P] = _
          rw [← covariance_map hm_i hm_j hξ.aemeasurable, hξ.map_eq,
            covariance_eval_multivariateGaussian Matrix.PosSemidef.one]
        rw [hproj i, hproj j,
          covariance_add_left (hXm i) ((hξm i).const_mul ε)
            ((hXm j).add ((hξm j).const_mul ε)),
          covariance_add_right (hXm i) (hXm j) ((hξm j).const_mul ε),
          covariance_add_right ((hξm i).const_mul ε) (hXm j) ((hξm j).const_mul ε)]
        simp only [covariance_const_mul_left, covariance_const_mul_right,
          (hind_ij i j).covariance_eq_zero (hXm i) (hξm j),
          (hind_ij j i).symm.covariance_eq_zero (hξm i) (hXm j),
          hcovX, hcovξ, EuclideanSpace.basisFun_toBasis]
        simp [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero]
        ring
      · exact Measurable.aestronglyMeasurable (by fun_prop)
      · exact Measurable.aestronglyMeasurable (by fun_prop)
      · exact hX.aemeasurable.add (hξ.aemeasurable.const_smul ε)
      · exact IsGaussian.memLp_two_id

/-- Adding a common scalar Gaussian `σ * g` to every coordinate of `Y ~ N(0, SY)` yields
`Y + (σ * g) • 1 ~ N(0, SY + σ^2 • onesMatrix k)`. -/
private lemma hasLaw_add_smul_ones_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin k)} {g : Ω → ℝ}
    {SY : Matrix (Fin k) (Fin k) ℝ} (hSY : SY.PosSemidef)
    (hY : HasLaw Y (multivariateGaussian 0 SY) P)
    (hg : HasLaw g (gaussianReal 0 1) P)
    (hindep : IndepFun Y g P) (σ : ℝ) :
    HasLaw (fun ω ↦ Y ω + (σ * g ω) • WithLp.toLp 2 (fun _ : Fin k ↦ (1 : ℝ)))
      (multivariateGaussian 0 (SY + σ ^ 2 • onesMatrix k)) P where
  aemeasurable := hY.aemeasurable.add ((hg.aemeasurable.const_mul σ).smul_const _)
  map_eq := by
    have : IsProbabilityMeasure P := hY.isProbabilityMeasure
    let oneVec : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ : Fin k ↦ (1 : ℝ))
    let L : EuclideanSpace ℝ (Fin k) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      ContinuousLinearMap.fst ℝ _ _ +
        (σ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) ℝ).smulRight oneVec
    have hpair : HasGaussianLaw (fun ω ↦ (Y ω, g ω)) P :=
      hindep.hasGaussianLaw hY.hasGaussianLaw hg.hasGaussianLaw
    have hfn : (fun ω ↦ Y ω + (σ * g ω) • oneVec) = fun ω ↦ L (Y ω, g ω) := by
      ext ω r; simp [L, mul_smul]
    have hgauss : IsGaussian (P.map (fun ω ↦ Y ω + (σ * g ω) • oneVec)) := by
      rw [hfn]; exact (hpair.map_fun L).isGaussian_map
    have hS_psd : (SY + σ ^ 2 • onesMatrix k).PosSemidef :=
      hSY.add ((onesMatrix_posSemidef k).smul (sq_nonneg σ))
    have hintY : Integrable Y P := by
      have hm1 : Integrable (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
          (multivariateGaussian 0 SY) := IsGaussian.integrable_id
      have hm2 : Integrable (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
          (P.map Y) := by rwa [hY.map_eq]
      exact (integrable_map_measure hm2.aestronglyMeasurable hY.aemeasurable).mp hm2
    have hintg : Integrable g P := by
      have hm1 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := IsGaussian.integrable_id
      have hm2 : Integrable (id : ℝ → ℝ) (P.map g) := by rwa [hg.map_eq]
      exact (integrable_map_measure hm2.aestronglyMeasurable hg.aemeasurable).mp hm2
    apply IsGaussian.ext
    · change ∫ x, id x ∂P.map (fun ω ↦ Y ω + (σ * g ω) • oneVec) = _
      have hm_sum : AEStronglyMeasurable (fun ω ↦ Y ω + (σ * g ω) • oneVec) P :=
        hY.aemeasurable.aestronglyMeasurable.add
          ((hg.aemeasurable.aestronglyMeasurable.const_mul σ).smul_const oneVec)
      rw [integral_map hm_sum.aemeasurable aestronglyMeasurable_id]
      simp only [id_eq, integral_id_multivariateGaussian]
      have hint_add := integral_add hintY ((hintg.const_mul σ).smul_const oneVec)
      have hint_sm1 := integral_smul_const (fun ω ↦ σ * g ω) oneVec (μ := P)
      have hint_sm2 := integral_const_mul σ g (μ := P)
      have h0Y : ∫ ω, Y ω ∂P = 0 := by
        change ∫ ω, id (Y ω) ∂P = 0
        rw [← integral_map hY.aemeasurable aestronglyMeasurable_id, hY.map_eq]
        exact integral_id_multivariateGaussian'
      have h0g : ∫ ω, g ω ∂P = 0 := by
        change ∫ ω, id (g ω) ∂P = 0
        rw [← integral_map hg.aemeasurable aestronglyMeasurable_id, hg.map_eq]
        simp
      rw [hint_add, hint_sm1, hint_sm2, h0Y, h0g, mul_zero, zero_smul, add_zero]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
        fun i j ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov, covariance_map, covarianceBilin_multivariateGaussian hS_psd]
      · have hproj (r : Fin k) :
            (fun u : EuclideanSpace ℝ (Fin k) ↦
              ⟪(EuclideanSpace.basisFun (Fin k) ℝ).toBasis r, u⟫) ∘
              (fun ω ↦ Y ω + (σ * g ω) • oneVec) =
            (fun ω ↦ Y ω r) + (fun ω ↦ σ * g ω) := by
          ext ω; simp [PiLp.inner_apply, oneVec]
        have hYm (r : Fin k) : MemLp (fun ω ↦ Y ω r) 2 P :=
          memLp_two_coord_of_hasLaw_multivariateGaussian hY r
        have hgm : MemLp g 2 P := by
          have hm1 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
          have hm2 : MemLp (id : ℝ → ℝ) 2 (P.map g) := by rwa [hg.map_eq]
          exact (memLp_map_measure_iff hm2.aestronglyMeasurable hg.aemeasurable).mp hm2
        have hind_r (r : Fin k) : IndepFun (fun ω ↦ Y ω r) g P :=
          hindep.comp (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable measurable_id
        have hcovY : cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P] = SY i j := by
          have hm_i : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) (P.map Y) :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
          have hm_j : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) (P.map Y) :=
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
          change cov[(fun x : EuclideanSpace ℝ (Fin k) ↦ x i) ∘ Y,
            (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) ∘ Y; P] = SY i j
          rw [← covariance_map hm_i hm_j hY.aemeasurable, hY.map_eq,
            covariance_eval_multivariateGaussian hSY]
        have hcovg : cov[g, g; P] = 1 := by
          change cov[id ∘ g, id ∘ g; P] = 1
          rw [← covariance_map aestronglyMeasurable_id aestronglyMeasurable_id hg.aemeasurable,
            hg.map_eq, covariance_self measurable_id.aemeasurable, variance_id_gaussianReal]
          simp
        rw [hproj i, hproj j,
          covariance_add_left (hYm i) (hgm.const_mul σ) ((hYm j).add (hgm.const_mul σ)),
          covariance_add_right (hYm i) (hYm j) (hgm.const_mul σ),
          covariance_add_right (hgm.const_mul σ) (hYm j) (hgm.const_mul σ)]
        simp only [covariance_const_mul_left, covariance_const_mul_right,
          (hind_r i).covariance_eq_zero (hYm i) hgm,
          (hind_r j).symm.covariance_eq_zero hgm (hYm j),
          hcovY, hcovg, EuclideanSpace.basisFun_toBasis]
        simp [Matrix.mulVec, dotProduct, onesMatrix_apply, mul_ite, mul_one, mul_zero]
        ring
      · exact Measurable.aestronglyMeasurable (by fun_prop)
      · exact Measurable.aestronglyMeasurable (by fun_prop)
      · exact hY.aemeasurable.add ((hg.aemeasurable.const_mul σ).smul_const _)
      · exact IsGaussian.memLp_two_id

/-- Extract a centered multivariate Gaussian vector `Z : Ω → EuclideanSpace ℝ (Fin k)` from a
centered `IsGaussianProcess X P` on `Fin k`. -/
private lemma hasLaw_toEuclidean_of_centered_process
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {X : Fin k → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hmean : ∀ i : Fin k, ∫ ω, X i ω ∂P = 0) :
    let Z : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ WithLp.toLp 2 (fun i : Fin k ↦ X i ω)
    HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (P.map Z))) P ∧
      (TauCeti.covMatrix (P.map Z)).PosSemidef := by
  classical
  intro Z
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hsub := hX.hasGaussianLaw (Finset.univ : Finset (Fin k))
  let e : (Finset.univ : Finset (Fin k)) ≃ Fin k := Equiv.subtypeUnivEquiv Finset.mem_univ
  let L : (Finset.univ → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin k ↦ ContinuousLinearMap.proj (e.symm i)
  have hcomp : HasGaussianLaw (fun ω ↦ L (Finset.univ.restrict (X · ω))) P := hsub.map_fun L
  have hfn : (fun ω ↦ L (Finset.univ.restrict (X · ω))) = fun ω (i : Fin k) ↦ X i ω := by
    ext ω i; simp [L, e]
  rw [hfn] at hcomp
  have hZ_gauss : HasGaussianLaw Z P :=
    hcomp.map_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.toContinuousLinearMap
  have : IsGaussian (P.map Z) := hZ_gauss.isGaussian_map
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) 2 (P.map Z) :=
    IsGaussian.memLp_two_id
  have hpsd : (TauCeti.covMatrix (P.map Z)).PosSemidef :=
    TauCeti.posSemidef_covMatrix (P.map Z) hmem
  have hmean_map : (P.map Z)[id] = 0 := by
    rw [integral_map hZ_gauss.aemeasurable aestronglyMeasurable_id]
    have hintZ : Integrable Z P :=
      (integrable_map_measure IsGaussian.integrable_id.aestronglyMeasurable
        hZ_gauss.aemeasurable).mp IsGaussian.integrable_id
    ext i
    have hi := ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hintZ).symm
    simpa [Z, hmean i] using hi
  refine ⟨⟨hZ_gauss.aemeasurable, ?_⟩, hpsd⟩
  apply IsGaussian.ext
  · rw [hmean_map, integral_id_multivariateGaussian']
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov hmem, covarianceBilin_multivariateGaussian hpsd]
    have hproj (r : Fin k) :
        (fun u : EuclideanSpace ℝ (Fin k) ↦
          ⟪(EuclideanSpace.basisFun (Fin k) ℝ).toBasis r, u⟫) =
        fun u : EuclideanSpace ℝ (Fin k) ↦ u r := by
      ext u; simp [PiLp.inner_apply]
    rw [hproj i, hproj j, ← TauCeti.covMatrix_apply]
    simp [EuclideanSpace.basisFun_toBasis, Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero]

/-- Entry of `TauCeti.covMatrix (P.map Z)` for a centered Gaussian vector equals `𝔼[Z_i Z_j]`. -/
private lemma covMatrix_map_apply_eq_integral_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin k)} (hZ : HasGaussianLaw Z P)
    (hmean : ∀ i : Fin k, ∫ ω, Z ω i ∂P = 0) (i j : Fin k) :
    TauCeti.covMatrix (P.map Z) i j = ∫ ω, Z ω i * Z ω j ∂P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have : IsGaussian (P.map Z) := hZ.isGaussian_map
  have hmem_id : MemLp (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) 2 (P.map Z) :=
    IsGaussian.memLp_two_id
  have hmemZ : MemLp Z 2 P :=
    (memLp_map_measure_iff hmem_id.aestronglyMeasurable hZ.aemeasurable).mp hmem_id
  have hi : MemLp (fun ω ↦ Z ω i) 2 P :=
    hmemZ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hj : MemLp (fun ω ↦ Z ω j) 2 P :=
    hmemZ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  have hm_i : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) (P.map Z) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
  have hm_j : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) (P.map Z) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
  have hcomp : cov[fun x : EuclideanSpace ℝ (Fin k) ↦ x i,
      fun x : EuclideanSpace ℝ (Fin k) ↦ x j; P.map Z] =
      cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] :=
    covariance_map hm_i hm_j hZ.aemeasurable
  rw [TauCeti.covMatrix_apply, hcomp, covariance_eq_sub hi hj]
  simp [hmean i, hmean j]

/-- Integrability of `(max_i |Z_i|)^m` (`m > 0`) for any multivariate Gaussian vector `Z`. -/
private lemma integrable_sup_abs_rpow_of_hasLaw_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} [NeZero k] {Z : Ω → EuclideanSpace ℝ (Fin k)}
    {S : Matrix (Fin k) (Fin k) ℝ} (hZ : HasLaw Z (multivariateGaussian 0 S) P)
    {m : ℝ} (hm_pos : 0 < m) :
    Integrable (fun ω ↦ (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Z ω i|) ^ m) P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  let r : ℕ := Nat.ceil m
  have hr_ge : m ≤ (r : ℝ) := Nat.le_ceil m
  have hmem_Z : MemLp Z (r : ENNReal) P := by
    have hm_id : MemLp (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
        (r : ENNReal) (multivariateGaussian 0 S) :=
      IsGaussian.memLp_id (multivariateGaussian 0 S) (r : ENNReal) (ENNReal.natCast_ne_top r)
    have hm_map : MemLp (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
        (r : ENNReal) (P.map Z) := by rwa [hZ.map_eq]
    exact (memLp_map_measure_iff hm_map.aestronglyMeasurable hZ.aemeasurable).mp hm_map
  have hint_norm : Integrable (fun ω ↦ ‖Z ω‖ ^ r) P := hmem_Z.integrable_norm_pow'
  have hcont : Continuous
      (fun v : EuclideanSpace ℝ (Fin k) ↦
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |v i|) ^ m) :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs).rpow_const fun _ ↦ Or.inr hm_pos.le
  refine (integrable_const (1 : ℝ) |>.add hint_norm).mono'
    (hcont.aestronglyMeasurable.comp_aemeasurable hZ.aemeasurable) (ae_of_all _ fun ω ↦ ?_)
  set Mz : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Z ω i|
  have hMz_nn : 0 ≤ Mz := le_trans (abs_nonneg (Z ω 0))
    (Finset.le_sup' (fun i ↦ |Z ω i|) (Finset.mem_univ 0))
  have hMz_le_norm : Mz ≤ ‖Z ω‖ :=
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ PiLp.norm_apply_le (Z ω) i
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hMz_nn _)]
  dsimp only [Pi.add_apply]
  rcases le_total Mz 1 with hle1 | hge1
  · have : Mz ^ m ≤ 1 := Real.rpow_le_one hMz_nn hle1 hm_pos.le
    linarith [pow_nonneg (norm_nonneg (Z ω)) r]
  · have h1 : Mz ^ m ≤ Mz ^ (r : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hr_ge
    rw [Real.rpow_natCast] at h1
    have h2 : Mz ^ r ≤ ‖Z ω‖ ^ r := pow_le_pow_left₀ hMz_nn hMz_le_norm r
    linarith

/-! ### 2. Theorem 1 and Arbitrary Index Set Extension -/

/-- **Theorem 1, multivariate Gaussian form.** Let `X ~ N(0, Σ^X)` and
`Y ~ N(0, Σ^Y)` in `EuclideanSpace ℝ (Fin k)` (`k ≥ 1`) satisfy
`2 |Σ^X_{ij} - Σ^Y_{ij}| ≤ Σ^Y_{ii} - Σ^X_{ii} + Σ^Y_{jj} - Σ^X_{jj}` for all `i, j`. Then for
every `m ≥ 1`, `𝔼[(max_i |X_i|)^m] ≤ 𝔼[(max_i |Y_i|)^m]`. -/
theorem moment_sup_abs_le_of_cov_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {k : ℕ} [NeZero k]
    {X : Ω → EuclideanSpace ℝ (Fin k)} {Y : Ω' → EuclideanSpace ℝ (Fin k)}
    {SX SY : Matrix (Fin k) (Fin k) ℝ}
    (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 SX) P)
    (hY : HasLaw Y (multivariateGaussian 0 SY) P')
    (hcond : ∀ i j : Fin k,
      2 * |SX i j - SY i j| ≤ SY i i - SX i i + SY j j - SX j j)
    {m : ℝ} (hm : 1 ≤ m) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |X ω i|) ^ m ∂P ≤
      ∫ ω', (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y ω' i|) ^ m ∂P' := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  have hm_pos : 0 < m := by linarith
  -- Construct canonical independent copies `(X₀, Y₀, ξ₀)` on the product space.
  let E := EuclideanSpace ℝ (Fin k)
  let μX : Measure E := multivariateGaussian 0 SX
  let μY : Measure E := multivariateGaussian 0 SY
  let μξ : Measure E := multivariateGaussian 0 1
  let P₀ : Measure (E × E × E) := μX.prod (μY.prod μξ)
  let X₀ : E × E × E → E := fun q ↦ q.1
  let Y₀ : E × E × E → E := fun q ↦ q.2.1
  let ξ₀ : E × E × E → E := fun q ↦ q.2.2
  have hX₀ : HasLaw X₀ μX P₀ := measurePreserving_fst.hasLaw
  have hYZ₀ : HasLaw (Prod.snd : E × E × E → E × E) (μY.prod μξ) P₀ := measurePreserving_snd.hasLaw
  have hY₀ : HasLaw Y₀ μY P₀ := measurePreserving_fst.hasLaw.comp hYZ₀
  have hξ₀ : HasLaw ξ₀ μξ P₀ := measurePreserving_snd.hasLaw.comp hYZ₀
  have hind_fst_snd : IndepFun X₀ (Prod.snd : E × E × E → E × E) P₀ :=
    (indepFun_iff_hasLaw_prodMk_prod hX₀ hYZ₀).2 HasLaw.id
  have hind_Xξ : IndepFun X₀ ξ₀ P₀ := hind_fst_snd.comp measurable_id measurable_snd
  have hind_Yξ : IndepFun Y₀ ξ₀ P₀ :=
    (indepFun_iff_hasLaw_prodMk_prod hY₀ hξ₀).2 ⟨by fun_prop, measurePreserving_snd.map_eq⟩
  -- Step 1: For every `ε > 0`, `𝔼[(max_i |X₀_i + ε ξ₀_i|)^m] ≤ 𝔼[(max_i |Y₀_i + ε ξ₀_i|)^m]`.
  have hpert (ε : ℝ) (hε : 0 < ε) :
      ∫ q, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |(X₀ q + ε • ξ₀ q) i|) ^ m ∂P₀ ≤
        ∫ q, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |(Y₀ q + ε • ξ₀ q) i|) ^ m ∂P₀ := by
    let SXε : Matrix (Fin k) (Fin k) ℝ := SX + ε ^ 2 • 1
    let SYε : Matrix (Fin k) (Fin k) ℝ := SY + ε ^ 2 • 1
    have hSXε_psd : SXε.PosSemidef := hSX.add (Matrix.PosSemidef.one.smul (sq_nonneg ε))
    have hSYε_psd : SYε.PosSemidef := hSY.add (Matrix.PosSemidef.one.smul (sq_nonneg ε))
    let P₁ : Measure (E × E) := (multivariateGaussian 0 SXε).prod (multivariateGaussian 0 SYε)
    have hU : HasLaw (Prod.fst : E × E → E) (multivariateGaussian 0 SXε) P₁ :=
      measurePreserving_fst.hasLaw
    have hV : HasLaw (Prod.snd : E × E → E) (multivariateGaussian 0 SYε) P₁ :=
      measurePreserving_snd.hasLaw
    have hind_UV : IndepFun (Prod.fst : E × E → E) (Prod.snd : E × E → E) P₁ :=
      (indepFun_iff_hasLaw_prodMk_prod hU hV).2 HasLaw.id
    have hlaw_Xε := hasLaw_add_smul_multivariateGaussian hSX hX₀ hξ₀ hind_Xξ ε
    have hlaw_Yε := hasLaw_add_smul_multivariateGaussian hSY hY₀ hξ₀ hind_Yξ ε
    let supPow : E → ℝ := fun v ↦ (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |v i|) ^ m
    have hsup_meas : Measurable supPow :=
      ((Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs).rpow_const
        fun _ ↦ Or.inr hm_pos.le).measurable
    have hXε_eq :
        (∫ q, supPow (X₀ q + ε • ξ₀ q) ∂P₀) = ∫ z : E × E, supPow z.1 ∂P₁ := by
      rw [← integral_map hlaw_Xε.aemeasurable hsup_meas.aestronglyMeasurable, hlaw_Xε.map_eq,
        ← integral_map hU.aemeasurable hsup_meas.aestronglyMeasurable, hU.map_eq]
    have hYε_eq :
        (∫ q, supPow (Y₀ q + ε • ξ₀ q) ∂P₀) = ∫ z : E × E, supPow z.2 ∂P₁ := by
      rw [← integral_map hlaw_Yε.aemeasurable hsup_meas.aestronglyMeasurable, hlaw_Yε.map_eq,
        ← integral_map hV.aemeasurable hsup_meas.aestronglyMeasurable, hV.map_eq]
    rw [hXε_eq, hYε_eq]
    have hcov_U (i j : Fin k) :
        cov[fun z : E × E ↦ (z.1 : EuclideanSpace ℝ (Fin k)) i,
            fun z : E × E ↦ (z.1 : EuclideanSpace ℝ (Fin k)) j; P₁] = SXε i j := by
      have hm_i : AEStronglyMeasurable (fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) i)
          (P₁.map Prod.fst) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      have hm_j : AEStronglyMeasurable (fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) j)
          (P₁.map Prod.fst) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
      change cov[(fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) i) ∘ Prod.fst,
        (fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) j) ∘ Prod.fst; P₁] = SXε i j
      rw [← covariance_map hm_i hm_j hU.aemeasurable, hU.map_eq,
        covariance_eval_multivariateGaussian hSXε_psd]
    have hcov_V (i j : Fin k) :
        cov[fun z : E × E ↦ (z.2 : EuclideanSpace ℝ (Fin k)) i,
            fun z : E × E ↦ (z.2 : EuclideanSpace ℝ (Fin k)) j; P₁] = SYε i j := by
      have hm_i : AEStronglyMeasurable (fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) i)
          (P₁.map Prod.snd) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      have hm_j : AEStronglyMeasurable (fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) j)
          (P₁.map Prod.snd) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
      change cov[(fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) i) ∘ Prod.snd,
        (fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) j) ∘ Prod.snd; P₁] = SYε i j
      rw [← covariance_map hm_i hm_j hV.aemeasurable, hV.map_eq,
        covariance_eval_multivariateGaussian hSYε_psd]
    have hm_U (r : Fin k) :
        AEMeasurable (fun z : E × E ↦ (z.1 : EuclideanSpace ℝ (Fin k)) r) P₁ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp continuous_fst).aemeasurable
    have hm_V (r : Fin k) :
        AEMeasurable (fun z : E × E ↦ (z.2 : EuclideanSpace ℝ (Fin k)) r) P₁ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp continuous_snd).aemeasurable
    have hvar_U (i : Fin k) : 0 < Var[fun z : E × E ↦ (z.1 : EuclideanSpace ℝ (Fin k)) i; P₁] := by
      rw [← covariance_self (hm_U i), hcov_U i i]
      have hdiag : 0 ≤ SX i i := hSX.diag_nonneg
      simp only [SXε, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]
      positivity
    have hvar_V (i : Fin k) : 0 < Var[fun z : E × E ↦ (z.2 : EuclideanSpace ℝ (Fin k)) i; P₁] := by
      rw [← covariance_self (hm_V i), hcov_V i i]
      have hdiag : 0 ≤ SY i i := hSY.diag_nonneg
      simp only [SYε, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]
      positivity
    have hcorr_U (i j : Fin k) (hij : i ≠ j) :
        |corr (fun z : E × E ↦ (z.1 : EuclideanSpace ℝ (Fin k)) i)
              (fun z : E × E ↦ (z.1 : EuclideanSpace ℝ (Fin k)) j) P₁| < 1 := by
      have : IsProbabilityMeasure P := hX.isProbabilityMeasure
      rw [corr_def, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
        ← covariance_self (hm_U i), ← covariance_self (hm_U j),
        hcov_U i j, hcov_U i i, hcov_U j j]
      simp only [SXε, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        Matrix.one_apply_eq, smul_eq_mul, mul_zero, mul_one, add_zero]
      rw [div_lt_one (Real.sqrt_pos.mpr (mul_pos (by
        have := hSX.diag_nonneg (i := i); positivity) (by
        have := hSX.diag_nonneg (i := j); positivity)))]
      have hcs_mat : SX i j ^ 2 ≤ SX i i * SX j j := by
        have hcs := sq_cov_le_mul_variance
          (memLp_two_coord_of_hasLaw_multivariateGaussian hX i)
          (memLp_two_coord_of_hasLaw_multivariateGaussian hX j)
        have hcov_X (a b : Fin k) : cov[fun ω ↦ X ω a, fun ω ↦ X ω b; P] = SX a b := by
          have hm_a : AEStronglyMeasurable (fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) a)
              (P.map X) :=
            (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.aestronglyMeasurable
          have hm_b : AEStronglyMeasurable (fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) b)
              (P.map X) :=
            (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.aestronglyMeasurable
          change cov[(fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) a) ∘ X,
            (fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) b) ∘ X; P] = SX a b
          rw [← covariance_map hm_a hm_b hX.aemeasurable, hX.map_eq,
            covariance_eval_multivariateGaussian hSX]
        rw [← covariance_self (memLp_two_coord_of_hasLaw_multivariateGaussian hX i).aemeasurable,
          ← covariance_self (memLp_two_coord_of_hasLaw_multivariateGaussian hX j).aemeasurable,
          hcov_X i j, hcov_X i i, hcov_X j j] at hcs
        exact hcs
      have hstrict_sq : |SX i j| ^ 2 < (SX i i + ε ^ 2) * (SX j j + ε ^ 2) := by
        rw [sq_abs]
        have hd_i : 0 ≤ SX i i := hSX.diag_nonneg
        have hd_j : 0 ≤ SX j j := hSX.diag_nonneg
        nlinarith [sq_pos_of_pos hε]
      calc
        |SX i j| = √(|SX i j| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ < √((SX i i + ε ^ 2) * (SX j j + ε ^ 2)) := Real.sqrt_lt_sqrt (sq_nonneg _) hstrict_sq
    have hcorr_V (i j : Fin k) (hij : i ≠ j) :
        |corr (fun z : E × E ↦ (z.2 : EuclideanSpace ℝ (Fin k)) i)
              (fun z : E × E ↦ (z.2 : EuclideanSpace ℝ (Fin k)) j) P₁| < 1 := by
      have : IsProbabilityMeasure P' := hY.isProbabilityMeasure
      rw [corr_def, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
        ← covariance_self (hm_V i), ← covariance_self (hm_V j),
        hcov_V i j, hcov_V i i, hcov_V j j]
      simp only [SYε, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        Matrix.one_apply_eq, smul_eq_mul, mul_zero, mul_one, add_zero]
      rw [div_lt_one (Real.sqrt_pos.mpr (mul_pos (by
        have := hSY.diag_nonneg (i := i); positivity) (by
        have := hSY.diag_nonneg (i := j); positivity)))]
      have hcs_mat : SY i j ^ 2 ≤ SY i i * SY j j := by
        have hcs := sq_cov_le_mul_variance
          (memLp_two_coord_of_hasLaw_multivariateGaussian hY i)
          (memLp_two_coord_of_hasLaw_multivariateGaussian hY j)
        have hcov_Y (a b : Fin k) : cov[fun ω' ↦ Y ω' a, fun ω' ↦ Y ω' b; P'] = SY a b := by
          have hm_a : AEStronglyMeasurable (fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) a)
              (P'.map Y) :=
            (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.aestronglyMeasurable
          have hm_b : AEStronglyMeasurable (fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) b)
              (P'.map Y) :=
            (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.aestronglyMeasurable
          change cov[(fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) a) ∘ Y,
            (fun x : E ↦ (x : EuclideanSpace ℝ (Fin k)) b) ∘ Y; P'] = SY a b
          rw [← covariance_map hm_a hm_b hY.aemeasurable, hY.map_eq,
            covariance_eval_multivariateGaussian hSY]
        rw [← covariance_self (memLp_two_coord_of_hasLaw_multivariateGaussian hY i).aemeasurable,
          ← covariance_self (memLp_two_coord_of_hasLaw_multivariateGaussian hY j).aemeasurable,
          hcov_Y i j, hcov_Y i i, hcov_Y j j] at hcs
        exact hcs
      have hstrict_sq : |SY i j| ^ 2 < (SY i i + ε ^ 2) * (SY j j + ε ^ 2) := by
        rw [sq_abs]
        have hd_i : 0 ≤ SY i i := hSY.diag_nonneg
        have hd_j : 0 ≤ SY j j := hSY.diag_nonneg
        nlinarith [sq_pos_of_pos hε]
      calc
        |SY i j| = √(|SY i j| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ < √((SY i i + ε ^ 2) * (SY j j + ε ^ 2)) := Real.sqrt_lt_sqrt (sq_nonneg _) hstrict_sq
    refine moment_sup_abs_le_of_nondeg_indep hSXε_psd hSYε_psd hU hV hind_UV
      hvar_U hvar_V hcorr_U hcorr_V (fun i j ↦ ?_) hm
    have hc := hcond i j
    simp only [SXε, SYε, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      add_sub_add_right_eq_sub]
    linarith
  -- Step 2: Let `ε_n = 1 / (n + 1) → 0` and apply Dominated Convergence Theorem.
  have htend_pert (Z : E × E × E → E) {S : Matrix (Fin k) (Fin k) ℝ}
      (hZ : HasLaw Z (multivariateGaussian 0 S) P₀) :
      Tendsto (fun n : ℕ ↦
        ∫ q, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
          |(Z q + (1 / ((n : ℝ) + 1)) • ξ₀ q) i|) ^ m ∂P₀)
        atTop (𝓝 (∫ q, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Z q i|) ^ m ∂P₀)) := by
    let bound : E × E × E → ℝ := fun q ↦
      (2 : ℝ) ^ m * ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Z q i|) ^ m +
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |ξ₀ q i|) ^ m)
    have hbound_int : Integrable bound P₀ :=
      ((integrable_sup_abs_rpow_of_hasLaw_multivariateGaussian hZ hm_pos).add
        (integrable_sup_abs_rpow_of_hasLaw_multivariateGaussian hξ₀ hm_pos)).const_mul _
    have hcont_sup : Continuous
        (fun v : E ↦ (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |v i|) ^ m) :=
      (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs).rpow_const fun _ ↦ Or.inr hm_pos.le
    refine tendsto_integral_of_dominated_convergence bound
      (fun n ↦ hcont_sup.aestronglyMeasurable.comp_aemeasurable
        (hZ.aemeasurable.add (hξ₀.aemeasurable.const_smul (1 / ((n : ℝ) + 1)))))
      hbound_int (fun n ↦ ae_of_all _ fun q ↦ ?_) (ae_of_all _ fun q ↦ ?_)
    · set a : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Z q i|
      set b : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |ξ₀ q i|
      have ha_nn : 0 ≤ a := le_trans (abs_nonneg (Z q 0))
        (Finset.le_sup' (fun i ↦ |Z q i|) (Finset.mem_univ 0))
      have hb_nn : 0 ≤ b := le_trans (abs_nonneg (ξ₀ q 0))
        (Finset.le_sup' (fun i ↦ |ξ₀ q i|) (Finset.mem_univ 0))
      have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun i ↦
          |(Z q + (1 / ((n : ℝ) + 1)) • ξ₀ q) i|) ≤ a + b := by
        refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
        have hcoord : (Z q + (1 / ((n : ℝ) + 1)) • ξ₀ q) i =
            Z q i + 1 / ((n : ℝ) + 1) * ξ₀ q i := rfl
        rw [hcoord]
        have hε_le : |1 / ((n : ℝ) + 1)| ≤ 1 := by
          rw [abs_of_pos (by positivity)]
          exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        calc
          |Z q i + 1 / ((n : ℝ) + 1) * ξ₀ q i|
              ≤ |Z q i| + |1 / ((n : ℝ) + 1) * ξ₀ q i| := abs_add_le _ _
          _ = |Z q i| + |1 / ((n : ℝ) + 1)| * |ξ₀ q i| := by rw [abs_mul]
          _ ≤ a + 1 * b := add_le_add (Finset.le_sup' (fun j ↦ |Z q j|) (Finset.mem_univ i))
              (mul_le_mul hε_le (Finset.le_sup' (fun j ↦ |ξ₀ q j|) (Finset.mem_univ i))
                (abs_nonneg _) zero_le_one)
          _ = a + b := by ring
      have hnonneg : 0 ≤ (Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦
          |(Z q + (1 / ((n : ℝ) + 1)) • ξ₀ q) i|) :=
        le_trans (abs_nonneg _)
          (Finset.le_sup' (fun i : Fin k ↦ |(Z q + (1 / ((n : ℝ) + 1)) • ξ₀ q) i|)
            (Finset.mem_univ 0))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnonneg _)]
      have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
      calc
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦
            |(Z q + (1 / ((n : ℝ) + 1)) • ξ₀ q) i|) ^ m
            ≤ (a + b) ^ m := Real.rpow_le_rpow hnonneg hsup_le hm_pos.le
        _ ≤ (2 * max a b) ^ m := Real.rpow_le_rpow (add_nonneg ha_nn hb_nn) hmax hm_pos.le
        _ = (2 : ℝ) ^ m * (max a b) ^ m :=
          Real.mul_rpow (by norm_num) (le_trans ha_nn (le_max_left _ _))
        _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
          rcases le_total a b with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha_nn m]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb_nn m]
    · have hvec : Tendsto (fun n : ℕ ↦ Z q + (1 / ((n : ℝ) + 1)) • ξ₀ q) atTop (𝓝 (Z q)) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [Function.comp_def, one_div] using
            (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have hsm :
            Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • (ξ₀ q : EuclideanSpace ℝ (Fin k)))
              atTop (𝓝 ((0 : ℝ) • (ξ₀ q : EuclideanSpace ℝ (Fin k)))) :=
          h0.smul (tendsto_const_nhds (x := (ξ₀ q : EuclideanSpace ℝ (Fin k))))
        have hadd := (tendsto_const_nhds (x := (Z q : EuclideanSpace ℝ (Fin k)))).add hsm
        rwa [zero_smul, add_zero] at hadd
      exact hcont_sup.continuousAt.tendsto.comp hvec
  let supPow : E → ℝ := fun v ↦ (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |v i|) ^ m
  have hsup_meas : Measurable supPow :=
    ((Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs).rpow_const
      fun _ ↦ Or.inr hm_pos.le).measurable
  have hX_eq : (∫ ω, supPow (X ω) ∂P) = ∫ q, supPow (X₀ q) ∂P₀ := by
    rw [← integral_map hX.aemeasurable hsup_meas.aestronglyMeasurable, hX.map_eq,
      ← integral_map hX₀.aemeasurable hsup_meas.aestronglyMeasurable, hX₀.map_eq]
  have hY_eq : (∫ ω', supPow (Y ω') ∂P') = ∫ q, supPow (Y₀ q) ∂P₀ := by
    rw [← integral_map hY.aemeasurable hsup_meas.aestronglyMeasurable, hY.map_eq,
      ← integral_map hY₀.aemeasurable hsup_meas.aestronglyMeasurable, hY₀.map_eq]
  rw [hX_eq, hY_eq]
  exact le_of_tendsto_of_tendsto (htend_pert X₀ hX₀) (htend_pert Y₀ hY₀)
    (Eventually.of_forall fun n ↦ hpert (1 / ((n : ℝ) + 1)) (by positivity))

/-- **Theorem 1, centered Gaussian process form.** Let `(X i)` and `(Y i)` be
centered Gaussian processes indexed by `Fin k` (`k ≥ 1`) satisfying
`2 |𝔼[X_i X_j] - 𝔼[Y_i Y_j]| ≤ 𝔼[Y_i^2] - 𝔼[X_i^2] + 𝔼[Y_j^2] - 𝔼[X_j^2]` for all `i, j`. Then
for all `m ≥ 1`, `𝔼[(max_i |X_i|)^m] ≤ 𝔼[(max_i |Y_i|)^m]`. -/
theorem moment_sup_abs_process_le_of_cov_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {k : ℕ} [NeZero k]
    {X : Fin k → Ω → ℝ} {Y : Fin k → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hmeanX : ∀ i : Fin k, ∫ ω, X i ω ∂P = 0)
    (hmeanY : ∀ i : Fin k, ∫ ω', Y i ω' ∂P' = 0)
    (hcond : ∀ i j : Fin k,
      2 * |(∫ ω, X i ω * X j ω ∂P) - (∫ ω', Y i ω' * Y j ω' ∂P')| ≤
        (∫ ω', Y i ω' ^ 2 ∂P') - (∫ ω, X i ω ^ 2 ∂P) +
          ((∫ ω', Y j ω' ^ 2 ∂P') - (∫ ω, X j ω ^ 2 ∂P)))
    {m : ℝ} (hm : 1 ≤ m) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |X i ω|) ^ m ∂P ≤
      ∫ ω', (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y i ω'|) ^ m ∂P' := by
  let ZX : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)
  let ZY : Ω' → EuclideanSpace ℝ (Fin k) := fun ω' ↦ WithLp.toLp 2 (fun i ↦ Y i ω')
  obtain ⟨hZX_law, hSX_psd⟩ := hasLaw_toEuclidean_of_centered_process hX hmeanX
  obtain ⟨hZY_law, hSY_psd⟩ := hasLaw_toEuclidean_of_centered_process hY hmeanY
  have hZX_gauss : HasGaussianLaw ZX P := hZX_law.hasGaussianLaw
  have hZY_gauss : HasGaussianLaw ZY P' := hZY_law.hasGaussianLaw
  refine moment_sup_abs_le_of_cov_le hSX_psd hSY_psd hZX_law hZY_law (fun i j ↦ ?_) hm
  rw [covMatrix_map_apply_eq_integral_mul hZX_gauss hmeanX,
    covMatrix_map_apply_eq_integral_mul hZY_gauss hmeanY,
    covMatrix_map_apply_eq_integral_mul hZX_gauss hmeanX,
    covMatrix_map_apply_eq_integral_mul hZY_gauss hmeanY,
    covMatrix_map_apply_eq_integral_mul hZX_gauss hmeanX,
    covMatrix_map_apply_eq_integral_mul hZY_gauss hmeanY]
  have hc := hcond i j
  simp only [ZX, ZY, sq] at hc ⊢
  linarith

/-- **Arbitrary index set extension of Theorem 1** (Section 1, supremum over finite subsets):
for centered Gaussian processes `(X t)_{t ∈ T}` and `(Y t)_{t ∈ T}` indexed by an arbitrary type
`T` satisfying `2 |𝔼[X_s X_t] - 𝔼[Y_s Y_t]| ≤ 𝔼[Y_s^2] - 𝔼[X_s^2] + 𝔼[Y_t^2] - 𝔼[X_t^2]`
for all `s, t : T`, the supremum over all nonempty finite subsets `S : Finset T` of
`𝔼[(max_{s ∈ S} |X_s|)^m]` is at most the corresponding supremum for `Y` (whenever the right-hand
side is bounded above). -/
theorem sSup_finset_moment_sup_abs_le_of_cov_le
    {Ω Ω' T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hmeanX : ∀ t : T, ∫ ω, X t ω ∂P = 0)
    (hmeanY : ∀ t : T, ∫ ω', Y t ω' ∂P' = 0)
    (hcond : ∀ s t : T,
      2 * |(∫ ω, X s ω * X t ω ∂P) - (∫ ω', Y s ω' * Y t ω' ∂P')| ≤
        (∫ ω', Y s ω' ^ 2 ∂P') - (∫ ω, X s ω ^ 2 ∂P) +
          ((∫ ω', Y t ω' ^ 2 ∂P') - (∫ ω, X t ω ^ 2 ∂P)))
    {m : ℝ} (hm : 1 ≤ m)
    (hbdd : BddAbove {v : ℝ | ∃ (S : Finset T) (hS : S.Nonempty),
      v = ∫ ω', (S.sup' hS fun t ↦ |Y t ω'|) ^ m ∂P'}) :
    sSup {v : ℝ | ∃ (S : Finset T) (hS : S.Nonempty),
        v = ∫ ω, (S.sup' hS fun t ↦ |X t ω|) ^ m ∂P} ≤
      sSup {v : ℝ | ∃ (S : Finset T) (hS : S.Nonempty),
        v = ∫ ω', (S.sup' hS fun t ↦ |Y t ω'|) ^ m ∂P'} := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · have hemp : {v : ℝ | ∃ (S : Finset T) (hS : S.Nonempty),
        v = ∫ ω, (S.sup' hS fun t ↦ |X t ω|) ^ m ∂P} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro S hS _; obtain ⟨t, _⟩ := hS; exact IsEmpty.false t
    have hemp' : {v : ℝ | ∃ (S : Finset T) (hS : S.Nonempty),
        v = ∫ ω', (S.sup' hS fun t ↦ |Y t ω'|) ^ m ∂P'} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro S hS _; obtain ⟨t, _⟩ := hS; exact IsEmpty.false t
    rw [hemp, hemp']
  · obtain ⟨t₀⟩ := hT
    have hne : {v : ℝ | ∃ (S : Finset T) (hS : S.Nonempty),
        v = ∫ ω, (S.sup' hS fun t ↦ |X t ω|) ^ m ∂P}.Nonempty :=
      ⟨_, {t₀}, Finset.singleton_nonempty t₀, rfl⟩
    refine csSup_le hne ?_
    rintro v ⟨S, hS, rfl⟩
    let k : ℕ := S.card
    have hk_pos : 0 < k := Finset.card_pos.mpr hS
    have : NeZero k := ⟨hk_pos.ne'⟩
    have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk_pos
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hsub := moment_sup_abs_process_le_of_cov_le
      (hX.comp_right fun i : Fin k ↦ (e i).1)
      (hY.comp_right fun i : Fin k ↦ (e i).1)
      (fun i ↦ hmeanX (e i).1) (fun i ↦ hmeanY (e i).1)
      (fun i j ↦ hcond (e i).1 (e j).1) hm
    have hsupX (ω : Ω) : S.sup' hS (fun t ↦ |X t ω|) =
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin k ↦ |X (e i).1 ω|) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hS _ fun t ht ↦ ?_
        let i : Fin k := e.symm ⟨t, ht⟩
        have hi : (e i).1 = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
        exact hi ▸ Finset.le_sup' (fun j : Fin k ↦ |X (e j).1 ω|) (Finset.mem_univ i)
      · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
          Finset.le_sup' (fun t ↦ |X t ω|) (e i).2
    have hsupY (ω' : Ω') : S.sup' hS (fun t ↦ |Y t ω'|) =
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin k ↦ |Y (e i).1 ω'|) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hS _ fun t ht ↦ ?_
        let i : Fin k := e.symm ⟨t, ht⟩
        have hi : (e i).1 = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
        exact hi ▸ Finset.le_sup' (fun j : Fin k ↦ |Y (e j).1 ω'|) (Finset.mem_univ i)
      · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
          Finset.le_sup' (fun t ↦ |Y t ω'|) (e i).2
    have hsub' : ∫ ω, (S.sup' hS fun t ↦ |X t ω|) ^ m ∂P ≤
        ∫ ω', (S.sup' hS fun t ↦ |Y t ω'|) ^ m ∂P' := by
      simpa only [Function.comp_apply, hsupX, hsupY] using hsub
    exact hsub'.trans (le_csSup hbdd ⟨S, hS, rfl⟩)

/-! ### 3. Section 2: `\eqref{condd}`, Corollary, and Remark -/

/-- **Equation `\eqref{condd}` (Section 2).** For centered Gaussian processes `(X i)` and `(Y i)`,
`𝔼[(X_i - X_j)^2] ≤ 𝔼[(Y_i - Y_j)^2]` is equivalent to
`2 (Σ^Y_{ij} - Σ^X_{ij}) ≤ Σ^Y_{ii} - Σ^X_{ii} + Σ^Y_{jj} - Σ^X_{jj}`. -/
theorem sq_sub_integral_le_iff_cov_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {k : ℕ}
    {X : Fin k → Ω → ℝ} {Y : Fin k → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (i j : Fin k) :
    (∫ ω, (X i ω - X j ω) ^ 2 ∂P ≤ ∫ ω', (Y i ω' - Y j ω') ^ 2 ∂P') ↔
      2 * ((∫ ω', Y i ω' * Y j ω' ∂P') - (∫ ω, X i ω * X j ω ∂P)) ≤
        (∫ ω', Y i ω' ^ 2 ∂P') - (∫ ω, X i ω ^ 2 ∂P) +
          ((∫ ω', Y j ω' ^ 2 ∂P') - (∫ ω, X j ω ^ 2 ∂P)) := by
  have hmemX (r : Fin k) : MemLp (X r) 2 P := by
    have : IsGaussian (P.map (X r)) := (hX.hasGaussianLaw_eval r).isGaussian_map
    have hm1 : MemLp (id : ℝ → ℝ) 2 (P.map (X r)) := IsGaussian.memLp_two_id
    exact (memLp_map_measure_iff hm1.aestronglyMeasurable
      (hX.hasGaussianLaw_eval r).aemeasurable).mp hm1
  have hmemY (r : Fin k) : MemLp (Y r) 2 P' := by
    have : IsGaussian (P'.map (Y r)) := (hY.hasGaussianLaw_eval r).isGaussian_map
    have hm1 : MemLp (id : ℝ → ℝ) 2 (P'.map (Y r)) := IsGaussian.memLp_two_id
    exact (memLp_map_measure_iff hm1.aestronglyMeasurable
      (hY.hasGaussianLaw_eval r).aemeasurable).mp hm1
  have hXi2 : Integrable (fun ω ↦ X i ω ^ 2) P := (hmemX i).integrable_norm_rpow two_ne_zero
    ENNReal.ofNat_ne_top |>.congr (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hXj2 : Integrable (fun ω ↦ X j ω ^ 2) P := (hmemX j).integrable_norm_rpow two_ne_zero
    ENNReal.ofNat_ne_top |>.congr (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hXij : Integrable (fun ω ↦ X i ω * X j ω) P := (hmemX i).integrable_mul (hmemX j)
  have hYi2 : Integrable (fun ω' ↦ Y i ω' ^ 2) P' := (hmemY i).integrable_norm_rpow two_ne_zero
    ENNReal.ofNat_ne_top |>.congr (ae_of_all _ fun ω' ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hYj2 : Integrable (fun ω' ↦ Y j ω' ^ 2) P' := (hmemY j).integrable_norm_rpow two_ne_zero
    ENNReal.ofNat_ne_top |>.congr (ae_of_all _ fun ω' ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hYij : Integrable (fun ω' ↦ Y i ω' * Y j ω') P' := (hmemY i).integrable_mul (hmemY j)
  have hexpX : ∫ ω, (X i ω - X j ω) ^ 2 ∂P =
      (∫ ω, X i ω ^ 2 ∂P) + (∫ ω, X j ω ^ 2 ∂P) - 2 * (∫ ω, X i ω * X j ω ∂P) := by
    have hfun : (fun ω ↦ (X i ω - X j ω) ^ 2) =
        fun ω ↦ (X i ω ^ 2 + X j ω ^ 2) - 2 * (X i ω * X j ω) := by ext ω; ring
    rw [hfun]
    have hint_sub := integral_sub (hXi2.add hXj2) (hXij.const_mul 2)
    have hint_sum12 := integral_add hXi2 hXj2
    have hint_mul := integral_const_mul (2 : ℝ) (fun ω ↦ X i ω * X j ω) (μ := P)
    dsimp only [Pi.add_apply, Pi.sub_apply] at hint_sub hint_sum12
    linarith
  have hexpY : ∫ ω', (Y i ω' - Y j ω') ^ 2 ∂P' =
      (∫ ω', Y i ω' ^ 2 ∂P') + (∫ ω', Y j ω' ^ 2 ∂P') - 2 * (∫ ω', Y i ω' * Y j ω' ∂P') := by
    have hfun : (fun ω' ↦ (Y i ω' - Y j ω') ^ 2) =
        fun ω' ↦ (Y i ω' ^ 2 + Y j ω' ^ 2) - 2 * (Y i ω' * Y j ω') := by ext ω'; ring
    rw [hfun]
    have hint_sub := integral_sub (hYi2.add hYj2) (hYij.const_mul 2)
    have hint_sum12 := integral_add hYi2 hYj2
    have hint_mul := integral_const_mul (2 : ℝ) (fun ω' ↦ Y i ω' * Y j ω') (μ := P')
    dsimp only [Pi.add_apply, Pi.sub_apply] at hint_sub hint_sum12
    linarith
  rw [hexpX, hexpY]
  constructor <;> intro h <;> linarith

/-- **Corollary (Section 2).** Let `(X i)` and `(Y i)` be centered Gaussian
processes indexed by `Fin k` (`k ≥ 1`) with `𝔼[(X_i - X_j)^2] ≤ 𝔼[(Y_i - Y_j)^2]` for all `i, j`.
Then for all `m ≥ 1`,
`𝔼[(max_i |X_i|)^m] ≤ 2^{m - 1} * (σ^m * 𝔼[|g|^m] + 𝔼[(max_i |Y_i|)^m])`
where `g ~ N(0, 1)` and `σ = max_i √(𝔼[X_i^2] + 𝔼[Y_i^2])`. -/
theorem moment_sup_abs_le_of_sq_sub_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {k : ℕ} [NeZero k]
    {X : Fin k → Ω → ℝ} {Y : Fin k → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hmeanX : ∀ i : Fin k, ∫ ω, X i ω ∂P = 0)
    (hmeanY : ∀ i : Fin k, ∫ ω', Y i ω' ∂P' = 0)
    (hinc : ∀ i j : Fin k,
      ∫ ω, (X i ω - X j ω) ^ 2 ∂P ≤ ∫ ω', (Y i ω' - Y j ω') ^ 2 ∂P')
    {m : ℝ} (hm : 1 ≤ m) :
    let σ : ℝ := Finset.univ.sup' Finset.univ_nonempty
      fun i : Fin k ↦ √((∫ ω, X i ω ^ 2 ∂P) + (∫ ω', Y i ω' ^ 2 ∂P'))
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |X i ω|) ^ m ∂P ≤
      (2 : ℝ) ^ (m - 1) *
        (σ ^ m * (∫ z : ℝ, |z| ^ m ∂gaussianReal 0 1) +
          ∫ ω', (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y i ω'|) ^ m ∂P') := by
  intro σ
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure P' := hY.isProbabilityMeasure
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  have hm_pos : 0 < m := by linarith
  let ZX : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)
  let ZY : Ω' → EuclideanSpace ℝ (Fin k) := fun ω' ↦ WithLp.toLp 2 (fun i ↦ Y i ω')
  obtain ⟨hZX_law, hSX_psd⟩ := hasLaw_toEuclidean_of_centered_process hX hmeanX
  obtain ⟨hZY_law, hSY_psd⟩ := hasLaw_toEuclidean_of_centered_process hY hmeanY
  set SX := TauCeti.covMatrix (P.map ZX)
  set SY := TauCeti.covMatrix (P'.map ZY)
  have hSX_entry (i j : Fin k) : SX i j = ∫ ω, X i ω * X j ω ∂P :=
    covMatrix_map_apply_eq_integral_mul hZX_law.hasGaussianLaw hmeanX i j
  have hSY_entry (i j : Fin k) : SY i j = ∫ ω', Y i ω' * Y j ω' ∂P' :=
    covMatrix_map_apply_eq_integral_mul hZY_law.hasGaussianLaw hmeanY i j
  have hσ_nn : 0 ≤ σ := le_trans (Real.sqrt_nonneg _)
    (Finset.le_sup' (fun i ↦ √((∫ ω, X i ω ^ 2 ∂P) + (∫ ω', Y i ω' ^ 2 ∂P')))
      (Finset.mem_univ 0))
  -- Construct `Ỹ = ZY + (σ * g) • 1` on `EuclideanSpace ℝ (Fin k) × ℝ`.
  let E := EuclideanSpace ℝ (Fin k)
  let P₁ : Measure (E × ℝ) := (multivariateGaussian 0 SY).prod (gaussianReal 0 1)
  let Y₁ : E × ℝ → E := Prod.fst
  let g₁ : E × ℝ → ℝ := Prod.snd
  have hY₁ : HasLaw Y₁ (multivariateGaussian 0 SY) P₁ := measurePreserving_fst.hasLaw
  have hg₁ : HasLaw g₁ (gaussianReal 0 1) P₁ := measurePreserving_snd.hasLaw
  have hind_Yg : IndepFun Y₁ g₁ P₁ := (indepFun_iff_hasLaw_prodMk_prod hY₁ hg₁).2 HasLaw.id
  let oneVec : E := WithLp.toLp 2 (fun _ : Fin k ↦ (1 : ℝ))
  let Ytilde : E × ℝ → E := fun q ↦ Y₁ q + (σ * g₁ q) • oneVec
  have hYtilde_law : HasLaw Ytilde (multivariateGaussian 0 (SY + σ ^ 2 • onesMatrix k)) P₁ :=
    hasLaw_add_smul_ones_multivariateGaussian hSY_psd hY₁ hg₁ hind_Yg σ
  have hSYt_psd : (SY + σ ^ 2 • onesMatrix k).PosSemidef :=
    hSY_psd.add ((onesMatrix_posSemidef k).smul (sq_nonneg σ))
  -- Verify `2 |SX i j - (SY + σ^2 J) i j| ≤ (SY + σ^2 J) i i - SX i i + (SY + σ^2 J) j j - SX j j`.
  have hcond_tilde (i j : Fin k) :
      2 * |SX i j - (SY + σ ^ 2 • onesMatrix k) i j| ≤
        (SY + σ ^ 2 • onesMatrix k) i i - SX i i +
          (SY + σ ^ 2 • onesMatrix k) j j - SX j j := by
    have hσ2_ge_i : (∫ ω, X i ω ^ 2 ∂P) + (∫ ω', Y i ω' ^ 2 ∂P') ≤ σ ^ 2 := by
      have h1 : √((∫ ω, X i ω ^ 2 ∂P) + (∫ ω', Y i ω' ^ 2 ∂P')) ≤ σ :=
        Finset.le_sup' (fun r ↦ √((∫ ω, X r ω ^ 2 ∂P) + (∫ ω', Y r ω' ^ 2 ∂P')))
          (Finset.mem_univ i)
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _))] at h2
    have hσ2_ge_j : (∫ ω, X j ω ^ 2 ∂P) + (∫ ω', Y j ω' ^ 2 ∂P') ≤ σ ^ 2 := by
      have h1 : √((∫ ω, X j ω ^ 2 ∂P) + (∫ ω', Y j ω' ^ 2 ∂P')) ≤ σ :=
        Finset.le_sup' (fun r ↦ √((∫ ω, X r ω ^ 2 ∂P) + (∫ ω', Y r ω' ^ 2 ∂P')))
          (Finset.mem_univ j)
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _))] at h2
    have hcs_X : 2 * |SX i j| ≤ SX i i + SX j j := by
      have h : 0 ≤ ∫ ω, (X i ω - X j ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
      have h2 : 0 ≤ ∫ ω, (X i ω + X j ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
      have hmemX (r : Fin k) : MemLp (X r) 2 P := by
        have : IsGaussian (P.map (X r)) := (hX.hasGaussianLaw_eval r).isGaussian_map
        have hm1 : MemLp (id : ℝ → ℝ) 2 (P.map (X r)) := IsGaussian.memLp_two_id
        exact (memLp_map_measure_iff hm1.aestronglyMeasurable
          (hX.hasGaussianLaw_eval r).aemeasurable).mp hm1
      have hXi2 : Integrable (fun ω ↦ X i ω ^ 2) P := (hmemX i).integrable_norm_rpow two_ne_zero
        ENNReal.ofNat_ne_top |>.congr (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
      have hXj2 : Integrable (fun ω ↦ X j ω ^ 2) P := (hmemX j).integrable_norm_rpow two_ne_zero
        ENNReal.ofNat_ne_top |>.congr (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
      have hXij : Integrable (fun ω ↦ X i ω * X j ω) P := (hmemX i).integrable_mul (hmemX j)
      have hneg : 0 ≤ (∫ ω, X i ω ^ 2 ∂P) + (∫ ω, X j ω ^ 2 ∂P) - 2 * (∫ ω, X i ω * X j ω ∂P) := by
        have hfun : (fun ω ↦ (X i ω - X j ω) ^ 2) =
            fun ω ↦ (X i ω ^ 2 + X j ω ^ 2) - 2 * (X i ω * X j ω) := by ext ω; ring
        rw [hfun] at h
        have hint_sub := integral_sub (hXi2.add hXj2) (hXij.const_mul 2)
        have hint_sum12 := integral_add hXi2 hXj2
        have hint_mul := integral_const_mul (2 : ℝ) (fun ω ↦ X i ω * X j ω) (μ := P)
        dsimp only [Pi.add_apply, Pi.sub_apply] at hint_sub hint_sum12
        linarith
      have hpos : 0 ≤ (∫ ω, X i ω ^ 2 ∂P) + (∫ ω, X j ω ^ 2 ∂P) + 2 * (∫ ω, X i ω * X j ω ∂P) := by
        have hfun : (fun ω ↦ (X i ω + X j ω) ^ 2) =
            fun ω ↦ (X i ω ^ 2 + X j ω ^ 2) + 2 * (X i ω * X j ω) := by ext ω; ring
        rw [hfun] at h2
        have hint_sum := integral_add (hXi2.add hXj2) (hXij.const_mul 2)
        have hint_sum12 := integral_add hXi2 hXj2
        have hint_mul := integral_const_mul (2 : ℝ) (fun ω ↦ X i ω * X j ω) (μ := P)
        dsimp only [Pi.add_apply] at hint_sum hint_sum12
        linarith
      rw [hSX_entry i j, hSX_entry i i, hSX_entry j j]
      simp only [sq] at hneg hpos
      have habs : |∫ ω, X i ω * X j ω ∂P| ≤
          ((∫ ω, X i ω * X i ω ∂P) + ∫ ω, X j ω * X j ω ∂P) / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hcs_Y : 2 * |SY i j| ≤ SY i i + SY j j := by
      have h : 0 ≤ ∫ ω', (Y i ω' - Y j ω') ^ 2 ∂P' := integral_nonneg fun ω' ↦ sq_nonneg _
      have h2 : 0 ≤ ∫ ω', (Y i ω' + Y j ω') ^ 2 ∂P' := integral_nonneg fun ω' ↦ sq_nonneg _
      have hmemY (r : Fin k) : MemLp (Y r) 2 P' := by
        have : IsGaussian (P'.map (Y r)) := (hY.hasGaussianLaw_eval r).isGaussian_map
        have hm1 : MemLp (id : ℝ → ℝ) 2 (P'.map (Y r)) := IsGaussian.memLp_two_id
        exact (memLp_map_measure_iff hm1.aestronglyMeasurable
          (hY.hasGaussianLaw_eval r).aemeasurable).mp hm1
      have hYi2 : Integrable (fun ω' ↦ Y i ω' ^ 2) P' := (hmemY i).integrable_norm_rpow two_ne_zero
        ENNReal.ofNat_ne_top |>.congr (ae_of_all _ fun ω' ↦ by simp [Real.norm_eq_abs, sq_abs])
      have hYj2 : Integrable (fun ω' ↦ Y j ω' ^ 2) P' := (hmemY j).integrable_norm_rpow two_ne_zero
        ENNReal.ofNat_ne_top |>.congr (ae_of_all _ fun ω' ↦ by simp [Real.norm_eq_abs, sq_abs])
      have hYij : Integrable (fun ω' ↦ Y i ω' * Y j ω') P' := (hmemY i).integrable_mul (hmemY j)
      have hneg : 0 ≤ (∫ ω', Y i ω' ^ 2 ∂P') + (∫ ω', Y j ω' ^ 2 ∂P') -
          2 * (∫ ω', Y i ω' * Y j ω' ∂P') := by
        have hfun : (fun ω' ↦ (Y i ω' - Y j ω') ^ 2) =
            fun ω' ↦ (Y i ω' ^ 2 + Y j ω' ^ 2) - 2 * (Y i ω' * Y j ω') := by ext ω'; ring
        rw [hfun] at h
        have hint_sub := integral_sub (hYi2.add hYj2) (hYij.const_mul 2)
        have hint_sum12 := integral_add hYi2 hYj2
        have hint_mul := integral_const_mul (2 : ℝ) (fun ω' ↦ Y i ω' * Y j ω') (μ := P')
        dsimp only [Pi.add_apply, Pi.sub_apply] at hint_sub hint_sum12
        linarith
      have hpos : 0 ≤ (∫ ω', Y i ω' ^ 2 ∂P') + (∫ ω', Y j ω' ^ 2 ∂P') +
          2 * (∫ ω', Y i ω' * Y j ω' ∂P') := by
        have hfun : (fun ω' ↦ (Y i ω' + Y j ω') ^ 2) =
            fun ω' ↦ (Y i ω' ^ 2 + Y j ω' ^ 2) + 2 * (Y i ω' * Y j ω') := by ext ω'; ring
        rw [hfun] at h2
        have hint_sum := integral_add (hYi2.add hYj2) (hYij.const_mul 2)
        have hint_sum12 := integral_add hYi2 hYj2
        have hint_mul := integral_const_mul (2 : ℝ) (fun ω' ↦ Y i ω' * Y j ω') (μ := P')
        dsimp only [Pi.add_apply] at hint_sum hint_sum12
        linarith
      rw [hSY_entry i j, hSY_entry i i, hSY_entry j j]
      simp only [sq] at hneg hpos
      have habs : |∫ ω', Y i ω' * Y j ω' ∂P'| ≤
          ((∫ ω', Y i ω' * Y i ω' ∂P') + ∫ ω', Y j ω' * Y j ω' ∂P') / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hnonneg_diff : 0 ≤ SY i j + σ ^ 2 - SX i j := by
      have hd_i : SX i i + SY i i ≤ σ ^ 2 := by
        rw [hSX_entry i i, hSY_entry i i]; simpa only [sq] using hσ2_ge_i
      have hd_j : SX j j + SY j j ≤ σ ^ 2 := by
        rw [hSX_entry j j, hSY_entry j j]; simpa only [sq] using hσ2_ge_j
      have h1 := (abs_le.mp (by linarith [abs_nonneg (SX i j)] :
        |SX i j| ≤ (SX i i + SX j j) / 2)).2
      have h2 := (abs_le.mp (by linarith [abs_nonneg (SY i j)] :
        |SY i j| ≤ (SY i i + SY j j) / 2)).1
      linarith
    have hcond_orig := (sq_sub_integral_le_iff_cov_le hX hY i j).mp (hinc i j)
    simp only [sq] at hcond_orig
    rw [← hSX_entry i j, ← hSY_entry i j, ← hSX_entry i i, ← hSY_entry i i,
      ← hSX_entry j j, ← hSY_entry j j] at hcond_orig
    simp only [Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul, mul_one]
    rw [abs_sub_comm, abs_of_nonneg hnonneg_diff]
    linarith
  have hthm1 := moment_sup_abs_le_of_cov_le hSX_psd hSYt_psd hZX_law hYtilde_law hcond_tilde hm
  -- Pointwise bound: `(max_i |Ytilde_i|)^m ≤ 2^{m - 1} * (σ^m |g|^m + (max_i |Y₁_i|)^m)`.
  have hint_g_abs : Integrable (fun q : E × ℝ ↦ |g₁ q| ^ m) P₁ := by
    let r : ℕ := Nat.ceil m
    have hr_ge : m ≤ (r : ℝ) := Nat.le_ceil m
    have hmem_g : MemLp g₁ (r : ENNReal) P₁ := by
      have hm1 : MemLp (id : ℝ → ℝ) (r : ENNReal) (gaussianReal 0 1) :=
        IsGaussian.memLp_id (gaussianReal 0 1) (r : ENNReal) (ENNReal.natCast_ne_top r)
      have hm2 : MemLp (id : ℝ → ℝ) (r : ENNReal) (P₁.map g₁) := by rwa [hg₁.map_eq]
      exact (memLp_map_measure_iff hm2.aestronglyMeasurable hg₁.aemeasurable).mp hm2
    have hint_norm : Integrable (fun q : E × ℝ ↦ ‖g₁ q‖ ^ r) P₁ := hmem_g.integrable_norm_pow'
    have hcont : Continuous (fun z : ℝ ↦ |z| ^ m) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hm_pos.le
    refine (integrable_const (1 : ℝ) |>.add hint_norm).mono'
      (hcont.aestronglyMeasurable.comp_aemeasurable hg₁.aemeasurable) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    dsimp only [Pi.add_apply]
    rcases le_total |g₁ q| 1 with hle1 | hge1
    · have : |g₁ q| ^ m ≤ 1 := Real.rpow_le_one (abs_nonneg _) hle1 hm_pos.le
      linarith [pow_nonneg (norm_nonneg (g₁ q)) r]
    · have h1 : |g₁ q| ^ m ≤ |g₁ q| ^ (r : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hr_ge
      rw [Real.rpow_natCast] at h1
      have hnorm : ‖g₁ q‖ ^ r = |g₁ q| ^ r := by rw [Real.norm_eq_abs]
      linarith
  have hint_Y₁_sup :
      Integrable (fun q : E × ℝ ↦
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y₁ q i|) ^ m) P₁ :=
    integrable_sup_abs_rpow_of_hasLaw_multivariateGaussian hY₁ hm_pos
  have hint_Ytilde :
      Integrable (fun q : E × ℝ ↦
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Ytilde q i|) ^ m) P₁ :=
    integrable_sup_abs_rpow_of_hasLaw_multivariateGaussian hYtilde_law hm_pos
  have hconvex_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (a + b) ^ m ≤ (2 : ℝ) ^ (m - 1) * (a ^ m + b ^ m) := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ m) :=
      convexOn_rpow hm
    have hmid := hconv.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at hmid
    have h1 : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
    rw [h1, Real.div_rpow (add_nonneg ha hb) (by norm_num)] at hmid
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := Real.rpow_pos_of_pos (by norm_num) m
    have hmul := (div_le_iff₀ h2m_pos).mp hmid
    have hpow_sub : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by
      rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring
    calc
      (a + b) ^ m ≤ (1 / 2 * a ^ m + 1 / 2 * b ^ m) * (2 : ℝ) ^ m := hmul
      _ = (1 / 2 * a ^ m + 1 / 2 * b ^ m) * ((2 : ℝ) ^ (m - 1) * 2) := by rw [hpow_sub]
      _ = (2 : ℝ) ^ (m - 1) * (a ^ m + b ^ m) := by ring
  have hpointwise (q : E × ℝ) :
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Ytilde q i|) ^ m ≤
        (2 : ℝ) ^ (m - 1) *
          (σ ^ m * |g₁ q| ^ m +
            (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y₁ q i|) ^ m) := by
    set MY : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦ |Y₁ q i|
    have hMY_nn : 0 ≤ MY := le_trans (abs_nonneg (Y₁ q 0))
      (Finset.le_sup' (fun i : Fin k ↦ |Y₁ q i|) (Finset.mem_univ 0))
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦ |Ytilde q i|) ≤
        σ * |g₁ q| + MY := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      have hcoord : (Ytilde q : EuclideanSpace ℝ (Fin k)) i =
          (Y₁ q : EuclideanSpace ℝ (Fin k)) i + σ * g₁ q := by
        dsimp only [Ytilde, oneVec]
        rw [PiLp.add_apply, PiLp.smul_apply]
        simp [smul_eq_mul]
      rw [hcoord]
      have hi_le : |(Y₁ q : EuclideanSpace ℝ (Fin k)) i| ≤ MY :=
        Finset.le_sup' (fun j : Fin k ↦ |Y₁ q j|) (Finset.mem_univ i)
      calc
        |(Y₁ q : EuclideanSpace ℝ (Fin k)) i + σ * g₁ q|
            ≤ |(Y₁ q : EuclideanSpace ℝ (Fin k)) i| + |σ * g₁ q| := abs_add_le _ _
        _ = |(Y₁ q : EuclideanSpace ℝ (Fin k)) i| + σ * |g₁ q| := by
            rw [abs_mul, abs_of_nonneg hσ_nn]
        _ ≤ σ * |g₁ q| + MY := by linarith
    have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦ |Ytilde q i| :=
      le_trans (abs_nonneg (Ytilde q 0))
        (Finset.le_sup' (fun i : Fin k ↦ |Ytilde q i|) (Finset.mem_univ 0))
    calc
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦ |Ytilde q i|) ^ m
          ≤ (σ * |g₁ q| + MY) ^ m := Real.rpow_le_rpow hnonneg hsup_le hm_pos.le
      _ ≤ (2 : ℝ) ^ (m - 1) * ((σ * |g₁ q|) ^ m + MY ^ m) :=
        hconvex_pow (mul_nonneg hσ_nn (abs_nonneg _)) hMY_nn
      _ = (2 : ℝ) ^ (m - 1) * (σ ^ m * |g₁ q| ^ m + MY ^ m) := by
        rw [Real.mul_rpow hσ_nn (abs_nonneg _)]
  have hint_bound :
      ∫ q : E × ℝ, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Ytilde q i|) ^ m ∂P₁ ≤
        (2 : ℝ) ^ (m - 1) *
          (σ ^ m * (∫ q : E × ℝ, |g₁ q| ^ m ∂P₁) +
            ∫ q : E × ℝ, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y₁ q i|) ^ m ∂P₁) := by
    have h1 := integral_mono hint_Ytilde
      (((hint_g_abs.const_mul (σ ^ m)).add hint_Y₁_sup).const_mul ((2 : ℝ) ^ (m - 1))) hpointwise
    have hint_add1 := integral_add (hint_g_abs.const_mul (σ ^ m)) hint_Y₁_sup
    have hint_cm1 := integral_const_mul ((2 : ℝ) ^ (m - 1))
      ((fun q ↦ σ ^ m * |g₁ q| ^ m) +
        fun q ↦ (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y₁ q i|) ^ m) (μ := P₁)
    have hint_cm2 := integral_const_mul (σ ^ m) (fun q ↦ |g₁ q| ^ m) (μ := P₁)
    dsimp only [Pi.add_apply] at h1 hint_add1 hint_cm1
    rw [hint_cm1, hint_add1, hint_cm2] at h1
    exact h1
  have hg_int_eq : (∫ q : E × ℝ, |g₁ q| ^ m ∂P₁) = ∫ z : ℝ, |z| ^ m ∂gaussianReal 0 1 := by
    have hmeas : Measurable (fun z : ℝ ↦ |z| ^ m) :=
      continuous_abs.measurable.pow_const m
    rw [← integral_map hg₁.aemeasurable hmeas.aestronglyMeasurable, hg₁.map_eq]
  have hY_int_eq :
      (∫ q : E × ℝ, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y₁ q i|) ^ m ∂P₁) =
        ∫ ω', (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y i ω'|) ^ m ∂P' := by
    let supPow : E → ℝ := fun v ↦ (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |v i|) ^ m
    have hmeas : Measurable supPow :=
      ((Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs).rpow_const
        fun _ ↦ Or.inr hm_pos.le).measurable
    rw [← integral_map hY₁.aemeasurable hmeas.aestronglyMeasurable, hY₁.map_eq,
      ← integral_map hZY_law.aemeasurable hmeas.aestronglyMeasurable, hZY_law.map_eq]
  rw [hg_int_eq, hY_int_eq] at hint_bound
  exact hthm1.trans hint_bound

/-- **Remark (Section 2), first inequality.** For every centered Gaussian process `(Y i)` indexed
by `Fin k` (`k ≥ 1`) and `m ≥ 1`,
`(max_i √𝔼[Y_i^2])^m * 𝔼[|g|^m] ≤ 𝔼[(max_i |Y_i|)^m]` for `g ~ N(0, 1)`. -/
theorem stdGaussian_abs_moment_mul_le_moment_sup_abs
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {k : ℕ} [NeZero k] {Y : Fin k → Ω' → ℝ}
    (hY : IsGaussianProcess Y P')
    (hmeanY : ∀ i : Fin k, ∫ ω', Y i ω' ∂P' = 0)
    {m : ℝ} (hm : 1 ≤ m) :
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦ √(∫ ω', Y i ω' ^ 2 ∂P')) ^ m *
        (∫ z : ℝ, |z| ^ m ∂gaussianReal 0 1) ≤
      ∫ ω', (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y i ω'|) ^ m ∂P' := by
  have : IsProbabilityMeasure P' := hY.isProbabilityMeasure
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  have hm_pos : 0 < m := by linarith
  let ZY : Ω' → EuclideanSpace ℝ (Fin k) := fun ω' ↦ WithLp.toLp 2 (fun i ↦ Y i ω')
  obtain ⟨hZY_law, hSY_psd⟩ := hasLaw_toEuclidean_of_centered_process hY hmeanY
  set SY := TauCeti.covMatrix (P'.map ZY)
  have hSY_entry (i j : Fin k) : SY i j = ∫ ω', Y i ω' * Y j ω' ∂P' :=
    covMatrix_map_apply_eq_integral_mul hZY_law.hasGaussianLaw hmeanY i j
  have hint_Y_sup :
      Integrable (fun ω' ↦ (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y i ω'|) ^ m) P' :=
    integrable_sup_abs_rpow_of_hasLaw_multivariateGaussian hZY_law hm_pos
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin k ↦ √(∫ ω', Y i ω' ^ 2 ∂P'))
  rw [hi₀]
  have hlaw_i₀ : HasLaw (Y i₀) (gaussianReal 0 (SY i₀ i₀).toNNReal) P' := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin k)))
      hSY_psd (i := i₀)
    have hfn : Y i₀ = (EuclideanSpace.proj (𝕜 := ℝ) i₀) ∘ ZY := rfl
    refine ⟨(hY.hasGaussianLaw_eval i₀).aemeasurable, ?_⟩
    rw [hfn, ← AEMeasurable.map_map_of_aemeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous.measurable.aemeasurable
      hZY_law.aemeasurable, hZY_law.map_eq]
    simpa using hmp.map_eq
  have hscale :
      (gaussianReal 0 (SY i₀ i₀).toNNReal) =
        (gaussianReal 0 1).map (fun z : ℝ ↦ √(SY i₀ i₀) * z) := by
    have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : NNReal)) (√(SY i₀ i₀))
    simp only [mul_zero, mul_one] at h1
    convert h1.symm using 2
    ext
    have hdiag_nn : 0 ≤ SY i₀ i₀ := hSY_psd.diag_nonneg
    simp [Real.sq_sqrt hdiag_nn, hdiag_nn]
  have hmeas_pow : Measurable (fun z : ℝ ↦ |z| ^ m) :=
    continuous_abs.measurable.pow_const m
  have hmom_i₀ :
      ∫ ω', |Y i₀ ω'| ^ m ∂P' =
        (√(∫ ω', Y i₀ ω' ^ 2 ∂P')) ^ m * (∫ z : ℝ, |z| ^ m ∂gaussianReal 0 1) := by
    rw [← integral_map hlaw_i₀.aemeasurable hmeas_pow.aestronglyMeasurable, hlaw_i₀.map_eq,
      hscale, integral_map (measurable_const_mul _).aemeasurable hmeas_pow.aestronglyMeasurable]
    have hdiag_eq : SY i₀ i₀ = ∫ ω', Y i₀ ω' ^ 2 ∂P' := by
      rw [hSY_entry i₀ i₀]; simp only [sq]
    rw [hdiag_eq]
    have hfn : (fun z : ℝ ↦ |√(∫ ω', Y i₀ ω' ^ 2 ∂P') * z| ^ m) =
        fun z : ℝ ↦ (√(∫ ω', Y i₀ ω' ^ 2 ∂P')) ^ m * |z| ^ m := by
      ext z
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg z)]
    rw [hfn, integral_const_mul]
  rw [← hmom_i₀]
  have hint_Yi₀ : Integrable (fun ω' ↦ |Y i₀ ω'| ^ m) P' := by
    refine hint_Y_sup.mono' (continuous_abs.measurable.pow_const m |>.aestronglyMeasurable
      |>.comp_aemeasurable (hY.hasGaussianLaw_eval i₀).aemeasurable) (ae_of_all _ fun ω' ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) m)]
    exact Real.rpow_le_rpow (abs_nonneg _)
      (Finset.le_sup' (fun i : Fin k ↦ |Y i ω'|) (Finset.mem_univ i₀)) hm_pos.le
  exact integral_mono hint_Yi₀ hint_Y_sup fun ω' ↦
    Real.rpow_le_rpow (abs_nonneg _)
      (Finset.le_sup' (fun i : Fin k ↦ |Y i ω'|) (Finset.mem_univ i₀)) hm_pos.le

/-- **Remark (Section 2), second inequality.** Under the hypotheses of the Corollary, if in
addition `max_i 𝔼[X_i^2] ≤ max_i 𝔼[Y_i^2]`, then
`𝔼[(max_i |X_i|)^m] ≤ 2^{m - 1} (2^{m / 2} + 1) * 𝔼[(max_i |Y_i|)^m]`. -/
theorem moment_sup_abs_le_two_pow_mul_of_var_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {k : ℕ} [NeZero k]
    {X : Fin k → Ω → ℝ} {Y : Fin k → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hmeanX : ∀ i : Fin k, ∫ ω, X i ω ∂P = 0)
    (hmeanY : ∀ i : Fin k, ∫ ω', Y i ω' ∂P' = 0)
    (hinc : ∀ i j : Fin k,
      ∫ ω, (X i ω - X j ω) ^ 2 ∂P ≤ ∫ ω', (Y i ω' - Y j ω') ^ 2 ∂P')
    (hvar_le :
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦ ∫ ω, X i ω ^ 2 ∂P) ≤
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦ ∫ ω', Y i ω' ^ 2 ∂P')
    {m : ℝ} (hm : 1 ≤ m) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |X i ω|) ^ m ∂P ≤
      (2 : ℝ) ^ (m - 1) * ((2 : ℝ) ^ (m / 2) + 1) *
        ∫ ω', (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y i ω'|) ^ m ∂P' := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  have hm_pos : 0 < m := by linarith
  set σ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun i : Fin k ↦ √((∫ ω, X i ω ^ 2 ∂P) + (∫ ω', Y i ω' ^ 2 ∂P'))
  set τ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun i : Fin k ↦ √(∫ ω', Y i ω' ^ 2 ∂P')
  have hτ_nn : 0 ≤ τ := le_trans (Real.sqrt_nonneg _)
    (Finset.le_sup' (fun i ↦ √(∫ ω', Y i ω' ^ 2 ∂P')) (Finset.mem_univ 0))
  have hσ_nn : 0 ≤ σ := le_trans (Real.sqrt_nonneg _)
    (Finset.le_sup' (fun i ↦ √((∫ ω, X i ω ^ 2 ∂P) + (∫ ω', Y i ω' ^ 2 ∂P')))
      (Finset.mem_univ 0))
  have hσ_le : σ ≤ √2 * τ := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hXi_le : (∫ ω, X i ω ^ 2 ∂P) ≤
        Finset.univ.sup' Finset.univ_nonempty fun r ↦ ∫ ω', Y r ω' ^ 2 ∂P' :=
      (Finset.le_sup' (fun r ↦ ∫ ω, X r ω ^ 2 ∂P) (Finset.mem_univ i)).trans hvar_le
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun r : Fin k ↦ ∫ ω', Y r ω' ^ 2 ∂P')
    have hYr₀_le_τ : √(∫ ω', Y r₀ ω' ^ 2 ∂P') ≤ τ :=
      Finset.le_sup' (fun r ↦ √(∫ ω', Y r ω' ^ 2 ∂P')) (Finset.mem_univ r₀)
    have hYr₀_sq : (∫ ω', Y r₀ ω' ^ 2 ∂P') ≤ τ ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hYr₀_le_τ 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at h
    have hYi_sq : (∫ ω', Y i ω' ^ 2 ∂P') ≤ τ ^ 2 := by
      rw [hr₀] at hXi_le
      have h := Finset.le_sup' (fun r ↦ ∫ ω', Y r ω' ^ 2 ∂P') (Finset.mem_univ i)
      rw [hr₀] at h
      exact h.trans hYr₀_sq
    have hXi_sq : (∫ ω, X i ω ^ 2 ∂P) ≤ τ ^ 2 := by
      rw [hr₀] at hXi_le; exact hXi_le.trans hYr₀_sq
    calc
      √((∫ ω, X i ω ^ 2 ∂P) + (∫ ω', Y i ω' ^ 2 ∂P'))
          ≤ √(2 * τ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = √2 * √(τ ^ 2) := Real.sqrt_mul (by norm_num) (τ ^ 2)
      _ = √2 * τ := by rw [Real.sqrt_sq hτ_nn]
  have hσ_pow : σ ^ m ≤ (2 : ℝ) ^ (m / 2) * τ ^ m := by
    calc
      σ ^ m ≤ (√2 * τ) ^ m := Real.rpow_le_rpow hσ_nn hσ_le hm_pos.le
      _ = (√2) ^ m * τ ^ m := Real.mul_rpow (Real.sqrt_nonneg _) hτ_nn
      _ = (2 : ℝ) ^ (m / 2) * τ ^ m := by
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
        ring_nf
  have hcor := moment_sup_abs_le_of_sq_sub_le hX hY hmeanX hmeanY hinc hm
  have hrem := stdGaussian_abs_moment_mul_le_moment_sup_abs hY hmeanY hm
  have hg_nn : 0 ≤ ∫ z : ℝ, |z| ^ m ∂gaussianReal 0 1 :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have h1 : σ ^ m * (∫ z : ℝ, |z| ^ m ∂gaussianReal 0 1) ≤
      (2 : ℝ) ^ (m / 2) * (τ ^ m * (∫ z : ℝ, |z| ^ m ∂gaussianReal 0 1)) := by
    calc
      σ ^ m * (∫ z : ℝ, |z| ^ m ∂gaussianReal 0 1)
          ≤ ((2 : ℝ) ^ (m / 2) * τ ^ m) * (∫ z : ℝ, |z| ^ m ∂gaussianReal 0 1) :=
        mul_le_mul_of_nonneg_right hσ_pow hg_nn
      _ = (2 : ℝ) ^ (m / 2) * (τ ^ m * (∫ z : ℝ, |z| ^ m ∂gaussianReal 0 1)) := by ring
  have h2 : σ ^ m * (∫ z : ℝ, |z| ^ m ∂gaussianReal 0 1) ≤
      (2 : ℝ) ^ (m / 2) *
        ∫ ω', (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y i ω'|) ^ m ∂P' :=
    h1.trans (mul_le_mul_of_nonneg_left hrem (Real.rpow_nonneg (by norm_num) _))
  calc
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |X i ω|) ^ m ∂P
        ≤ (2 : ℝ) ^ (m - 1) *
            (σ ^ m * (∫ z : ℝ, |z| ^ m ∂gaussianReal 0 1) +
              ∫ ω', (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y i ω'|) ^ m ∂P') := hcor
    _ ≤ (2 : ℝ) ^ (m - 1) *
          ((2 : ℝ) ^ (m / 2) *
              (∫ ω', (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y i ω'|) ^ m ∂P') +
            ∫ ω', (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y i ω'|) ^ m ∂P') := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
      linarith
    _ = (2 : ℝ) ^ (m - 1) * ((2 : ℝ) ^ (m / 2) + 1) *
          ∫ ω', (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |Y i ω'|) ^ m ∂P' := by ring

end Papers.arxiv_2504_12478
