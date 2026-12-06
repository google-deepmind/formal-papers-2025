module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour Jamoussi, Giuseppe Serra, Photios A.
   Stavrou, Marios Kountouris, "Cost-Free Personalization via Information-Geometric Projection
   in Bayesian Federated Learning", arXiv:2509.10132 (v1), https://arxiv.org/abs/2509.10132v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10132.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FrechetMean
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.FixedPoint
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Wasserstein-2 Barycentric Aggregation and Information-Geometric Personalization

Closed-form Wasserstein-2 aggregation and personalization theory of Jamoussi, Serra, Stavrou, and
Kountouris (`arXiv:2509.10132v1`) on canonical `MeasureTheory`, `ProbabilityTheory`, and `TauCeti`
optimal-transport carriers under standard Lean axioms:

1. **Squared 2-Wasserstein divergence and mean-field formula**: `w2SqDiv`, `cfc_sqrt_meanFieldCov`,
   `w2BaryCov_meanFieldCov`, `w2BaryGaussian_mem_meanFieldFamily`, `posDef_eaaCov`,
   `eaaGaussian_mem_meanFieldFamily`, and `w2SqDiv_meanFieldGaussian`.
2. **`N`-client Wasserstein-2 barycenter optimality, commuting SPD generalization, and uniqueness**:
   sum-of-squares identity `barycenterObj_w2SqDiv_meanFieldGaussian_eq`,
   `isDBarycenter_w2BaryGaussian_meanField`, `isDBarycenter_w2BaryGaussian_meanField_iff`,
   `isDBarycenter_w2BaryGaussian_prob`, `isDBarycenter_w2BaryGaussian_prob_iff`,
   `posDef_w2BaryCov`, `isDBarycenter_w2BaryCov_prob_of_commute`, and
   `isDBarycenter_w2BaryCov_prob_of_commute_iff`.
3. **Personalization, constant-speed geodesic, deterministic limit, and non-commuting erratum**:
   `w2PersonalizeGaussian`, `isProjectionSolution_w2PersonalizeGaussian_meanField_iff`,
   `isProjectionSolution_w2PersonalizeGaussian_prob`,
   `isProjectionSolution_w2PersonalizeGaussian_zero_of_ge`,
   `wassersteinEDist_w2PersonalizeGaussian_add`, `tendsto_w2BaryCov_scale_zero`,
   `tendsto_wassersteinEDist_w2BaryGaussian_dirac`, `exists_fin2_w2Personalization_witness`, and
   `erratum_w2BaryCov_noncommuting_not_isDBarycenter`.

## Source correspondence

* `main.tex:169-179`, `main.tex:695`: `cfc_sqrt_meanFieldCov`,
  `w2BaryCov_meanFieldCov`, `w2BaryGaussian_mem_meanFieldFamily`, `posDef_eaaCov`,
  `eaaGaussian_mem_meanFieldFamily`, `w2SqDiv_meanFieldGaussian`,
  `isDBarycenter_w2BaryGaussian_meanField_iff`, `isDBarycenter_w2BaryGaussian_prob`,
  `isDBarycenter_w2BaryGaussian_prob_iff`, `posDef_w2BaryCov`,
  `isDBarycenter_w2BaryCov_prob_of_commute`, `isDBarycenter_w2BaryCov_prob_of_commute_iff`
* `main.tex:217-219`, `main.tex:239-263`:
  `w2PersonalizeGaussian`, `isProjectionSolution_w2PersonalizeGaussian_meanField_iff`,
  `isProjectionSolution_w2PersonalizeGaussian_prob`, `wassersteinEDist_w2PersonalizeGaussian_add`,
  `tendsto_wassersteinEDist_w2PersonalizeGaussian_local`
* `main.tex:665` (Appendix D.2): `w2BaryMean_eq_eaaMean`, `tendsto_w2BaryCov_scale_zero`,
  `tendsto_wassersteinEDist_w2BaryGaussian_dirac`

## Formalization Notes

* `main.tex:695` (Appendix E.1): writes the closed-form covariance
  $\Sigma_{W_2^2} = (\sum_{k=1}^N w_k \Sigma_k^{1/2})^2$ for general Gaussian distributions without
  restating Assumption 1 or pairwise commutativity of $\{\Sigma_k\}_{k=1}^N$. For pairwise-commuting
  positive definite covariances (`isDBarycenter_w2BaryCov_prob_of_commute_iff`), `w2BaryCov w S`
  solves the Bures–Wasserstein fixed-point equation and yields the unique `w2SqDiv`-barycenter over
  all Borel probability laws; for non-commuting $2 \times 2$ positive definite covariances,
  `erratum_w2BaryCov_noncommuting_not_isDBarycenter` refutes `IsDBarycenter` (see
  `README.md#formalization-notes` §6).
-/

public section
noncomputable section
namespace Papers.arxiv_2509_10132

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Squared 2-Wasserstein divergence and mean-field Gaussian formula -/

/-- Squared quadratic Wasserstein divergence `W₂(μ, ν)²` on a pseudo-extended-metric space. -/
@[nolint defsWithUnderscore]
def w2SqDiv {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] (μ ν : Measure X) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)

/-- Pointwise evaluation of `w2SqDiv`. -/
@[simp, grind =] theorem w2SqDiv_apply {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (μ ν : Measure X) : w2SqDiv μ ν = TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by rfl

/-- Unapplied defining equation for `w2SqDiv`. -/
theorem w2SqDiv_def {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] :
    w2SqDiv (X := X) = fun μ ν ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by rfl

private lemma w2SqDiv_self {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] [MeasurableEq X]
    (μ : Measure X) : w2SqDiv μ μ = 0 := by
  rw [w2SqDiv_apply, TauCeti.wassersteinEDist_self, ENNReal.zero_rpow_of_pos zero_lt_two]

private lemma w2SqDiv_comm {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (μ ν : Measure X) :
    w2SqDiv μ ν = w2SqDiv ν μ := by
  rw [w2SqDiv_apply, w2SqDiv_apply, TauCeti.wassersteinEDist_comm hd]

private lemma wassersteinEDist_eq_rpow_w2SqDiv {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] (μ ν : Measure X) :
    TauCeti.wassersteinEDist 2 μ ν = w2SqDiv μ ν ^ (1 / 2 : ℝ) := by
  rw [w2SqDiv_apply, ← ENNReal.rpow_mul]; norm_num

private lemma w2SqDiv_eq_zero_iff {X : Type*} [PseudoEMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] :
    w2SqDiv μ ν = 0 ↔ μ = ν := by
  rw [w2SqDiv_apply, ENNReal.rpow_eq_zero_iff]
  simp only [zero_lt_two, not_lt_of_gt, and_false, or_false, and_true]
  exact TauCeti.wassersteinEDist_eq_zero_iff two_ne_zero ENNReal.ofNat_ne_top μ ν

private lemma isProjectionSolution_self_iff_of_le {X : Type*} [PseudoEMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {M : Set (Measure X)}
    (hM : ∀ q ∈ M, IsProbabilityMeasure q) {p_g p_k : Measure X} (hg : p_g ∈ M) {r_k : ℝ}
    (hrad : w2SqDiv p_g p_k ≤ ENNReal.ofReal r_k) (q : Measure X) :
    IsProjectionSolution w2SqDiv M p_g p_k r_k q ↔ q = p_g := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq.symm ▸ isProjectionSolution_iff.mpr
    ⟨mem_localSphere_iff.mpr ⟨hg, hrad⟩, fun _ _ ↦ by rw [w2SqDiv_self]; exact zero_le⟩⟩
  obtain ⟨hq_sph, hopt⟩ := isProjectionSolution_iff.mp hq
  have := hM q (mem_localSphere_iff.mp hq_sph).1
  have hle := hopt p_g (mem_localSphere_iff.mpr ⟨hg, hrad⟩)
  rwa [w2SqDiv_self, nonpos_iff_eq_zero, w2SqDiv_eq_zero_iff] at hle

/-- Strict positivity of `w2BaryStd w σ` under normalized weights and positive client scales. -/
theorem w2BaryStd_pos {κ ι : Type*} [Fintype κ] {w : κ → ℝ} {σ : κ → ι → ℝ}
    (hw : IsSimplexWeights w) (hσ : ∀ k i, 0 < σ k i) (i : ι) : 0 < w2BaryStd w σ i := by
  obtain ⟨k₀, hk₀⟩ := hw.exists_pos; rw [w2BaryStd_apply]
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg ((isSimplexWeights_iff.mp hw).1 k) (hσ k i).le)
    ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (hσ k₀ i)⟩

private lemma w2BaryStd_mul_scale {κ ι : Type*} [Fintype κ] (w : κ → ℝ) (c : ℝ) (σ : κ → ι → ℝ)
    (i : ι) : w2BaryStd w (fun k j ↦ c * σ k j) i = c * w2BaryStd w σ i := by
  simp only [w2BaryStd_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive definiteness of `eaaCov w S` for positive definite client covariances `S k`. -/
theorem posDef_eaaCov {κ ι : Type*} [Fintype κ] [Finite ι] {w : κ → ℝ}
    (hw : IsSimplexWeights w) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef) :
    (eaaCov w S).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨k₀, hk₀⟩ := hw.exists_pos
  rw [eaaCov_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  exact ((hS k₀).smul hk₀).add_posSemidef (Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg
    fun k _ ↦ smul_nonneg ((isSimplexWeights_iff.mp hw).1 k) (hS k).posSemidef.nonneg))

/-- Exact coincidence of the Wasserstein-2 barycenter mean and the empirical arithmetic mean. -/
theorem w2BaryMean_eq_eaaMean {κ ι : Type*} [Fintype κ] (w : κ → ℝ)
    (μ : κ → EuclideanSpace ℝ ι) : w2BaryMean w μ = eaaMean w μ := by
  rw [w2BaryMean_def, eaaMean_def]

private lemma norm_sq_euclidean {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖x i‖)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma weighted_pi_sq_decomp {κ ι : Type*} [Fintype κ] [Fintype ι] {w : κ → ℝ}
    (hw : IsSimplexWeights w) (a : ι → ℝ) (b : κ → ι → ℝ) :
    ∑ k, w k * (∑ i, (a i - b k i) ^ 2) = (∑ i, (a i - ∑ k, w k * b k i) ^ 2) +
      ∑ k, w k * ∑ i, ((∑ j, w j * b j i) - b k i) ^ 2 := by
  have h1d (i : ι) : ∑ k, w k * (a i - b k i) ^ 2 =
      (a i - ∑ k, w k * b k i) ^ 2 + ∑ k, w k * ((∑ j, w j * b j i) - b k i) ^ 2 := by
    set bar : ℝ := ∑ k, w k * b k i
    have hexp (k : κ) : w k * (a i - b k i) ^ 2 = w k * (a i - bar) ^ 2 +
        (2 * (a i - bar) * (w k * bar - w k * b k i) + w k * (bar - b k i) ^ 2) := by ring
    simp_rw [hexp]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, (isSimplexWeights_iff.mp hw).2,
      one_mul, one_mul]; dsimp [bar]; ring
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [h1d]
  rw [Finset.sum_add_distrib, Finset.sum_comm]

private lemma fin2_pos_pair {ι : Type*} {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i)
    (hσ_k : ∀ i, 0 < σ_k i) (j : Fin 2) (i : ι) : 0 < ![σ_g, σ_k] j i := by
  fin_cases j <;> [exact hσ_g i; exact hσ_k i]

section MeanFieldSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuous-functional-calculus square root of `meanFieldCov σ` for nonnegative `σ`. -/
theorem cfc_sqrt_meanFieldCov {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    CFC.sqrt (meanFieldCov σ) = Matrix.diagonal σ := by
  rw [CFC.sqrt_eq_iff (meanFieldCov σ) (Matrix.diagonal σ) (posSemidef_meanFieldCov σ).nonneg
      (PosSemidef.diagonal hσ).nonneg, meanFieldCov_def, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, sq]

private lemma cfc_sqrt_sandwich_meanFieldCov {σ₁ σ₂ : ι → ℝ} (hσ₁ : ∀ i, 0 ≤ σ₁ i)
    (hσ₂ : ∀ i, 0 ≤ σ₂ i) :
    CFC.sqrt (CFC.sqrt (meanFieldCov σ₁) * meanFieldCov σ₂ * CFC.sqrt (meanFieldCov σ₁)) =
      Matrix.diagonal fun i ↦ σ₁ i * σ₂ i := by
  have hsand : CFC.sqrt (meanFieldCov σ₁) * meanFieldCov σ₂ * CFC.sqrt (meanFieldCov σ₁) =
      meanFieldCov fun i ↦ σ₁ i * σ₂ i := by
    rw [cfc_sqrt_meanFieldCov hσ₁, meanFieldCov_def, meanFieldCov_def,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j; · subst hij; simp; ring
    · simp [hij]
  rw [hsand, cfc_sqrt_meanFieldCov fun i ↦ mul_nonneg (hσ₁ i) (hσ₂ i)]

/-- Matrix `W₂` covariance `(∑ k, w k • (S k)^(1/2))²` equals `meanFieldCov (w2BaryStd w σ)`. -/
theorem w2BaryCov_meanFieldCov {κ : Type*} [Fintype κ] (w : κ → ℝ) {σ : κ → ι → ℝ}
    (hσ : ∀ k i, 0 ≤ σ k i) :
    w2BaryCov w (fun k ↦ meanFieldCov (σ k)) = meanFieldCov (w2BaryStd w σ) := by
  rw [w2BaryCov_def]
  have hsum : ∑ k, w k • CFC.sqrt (meanFieldCov (σ k)) = Matrix.diagonal (w2BaryStd w σ) := by
    simp_rw [fun k ↦ cfc_sqrt_meanFieldCov (hσ k)]
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.sum_apply, w2BaryStd_apply]
  rw [hsum, sq, Matrix.diagonal_mul_diagonal, meanFieldCov_def]
  ext i j; by_cases hij : i = j <;> simp [hij, sq]

/-- Closure of `meanFieldFamily ι` under `w2BaryGaussian`. -/
theorem w2BaryGaussian_mem_meanFieldFamily {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsSimplexWeights w) (μ : κ → EuclideanSpace ℝ ι) {σ : κ → ι → ℝ}
    (hσ : ∀ k i, 0 < σ k i) : w2BaryGaussian w μ σ ∈ meanFieldFamily ι := by
  rw [w2BaryGaussian_def]
  exact meanFieldGaussian_mem_meanFieldFamily (w2BaryMean w μ) (w2BaryStd_pos hw hσ)

/-- Closure of `meanFieldFamily ι` under empirical arithmetic aggregation `eaaGaussian`. -/
theorem eaaGaussian_mem_meanFieldFamily {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsSimplexWeights w) (μ : κ → EuclideanSpace ℝ ι) {σ : κ → ι → ℝ}
    (hσ : ∀ k i, 0 < σ k i) :
    eaaGaussian w μ (fun k ↦ meanFieldCov (σ k)) ∈ meanFieldFamily ι := by
  obtain ⟨k₀, hk₀⟩ := hw.exists_pos
  have hs (i : ι) : 0 < ∑ k, w k * (σ k i) ^ 2 := Finset.sum_pos'
    (fun k _ ↦ mul_nonneg ((isSimplexWeights_iff.mp hw).1 k) (sq_nonneg (σ k i)))
    ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (sq_pos_of_pos (hσ k₀ i))⟩
  have hcov : eaaCov w (fun k ↦ meanFieldCov (σ k)) =
      meanFieldCov fun i ↦ Real.sqrt (∑ k, w k * (σ k i) ^ 2) := by
    ext i j; by_cases hij : i = j; · subst hij; simp [Real.sq_sqrt (hs i).le]
    · simp [hij]
  rw [eaaGaussian_def, hcov, ← meanFieldGaussian_def]
  exact meanFieldGaussian_mem_meanFieldFamily (eaaMean w μ) fun i ↦ Real.sqrt_pos.mpr (hs i)

/-- Closed-form squared 2-Wasserstein divergence between mean-field Gaussians. -/
theorem w2SqDiv_meanFieldGaussian (μ₁ μ₂ : EuclideanSpace ℝ ι) {σ₁ σ₂ : ι → ℝ}
    (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ i, 0 ≤ σ₂ i) :
    w2SqDiv (meanFieldGaussian μ₁ σ₁) (meanFieldGaussian μ₂ σ₂) =
      ENNReal.ofReal (‖μ₁ - μ₂‖ ^ 2 + ∑ i, (σ₁ i - σ₂ i) ^ 2) := by
  rw [w2SqDiv_apply, meanFieldGaussian_def, meanFieldGaussian_def,
    TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two
      (posDef_meanFieldCov fun i ↦ (hσ₁ i).ne') (posSemidef_meanFieldCov σ₂),
    TauCeti.gaussianWassersteinSq_def, cfc_sqrt_sandwich_meanFieldCov (fun i ↦ (hσ₁ i).le) hσ₂,
    meanFieldCov_def, meanFieldCov_def, Matrix.trace_diagonal, Matrix.trace_diagonal,
    Matrix.trace_diagonal]
  congr 1
  have htr : (∑ i, (σ₁ i) ^ 2) + (∑ i, (σ₂ i) ^ 2) - 2 * ∑ i, σ₁ i * σ₂ i =
      ∑ i, (σ₁ i - σ₂ i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma w2SqDiv_meanFieldGaussian_of_pos_right (μ₁ μ₂ : EuclideanSpace ℝ ι) {σ₁ σ₂ : ι → ℝ}
    (hσ₁ : ∀ i, 0 ≤ σ₁ i) (hσ₂ : ∀ i, 0 < σ₂ i) :
    w2SqDiv (meanFieldGaussian μ₁ σ₁) (meanFieldGaussian μ₂ σ₂) =
      ENNReal.ofReal (‖μ₁ - μ₂‖ ^ 2 + ∑ i, (σ₁ i - σ₂ i) ^ 2) := by
  rw [w2SqDiv_comm measurable_edist, w2SqDiv_meanFieldGaussian μ₂ μ₁ hσ₂ hσ₁, norm_sub_rev]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma wassersteinEDist_two_meanFieldGaussian (μ₁ μ₂ : EuclideanSpace ℝ ι) {σ₁ σ₂ : ι → ℝ}
    (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ i, 0 ≤ σ₂ i) :
    TauCeti.wassersteinEDist 2 (meanFieldGaussian μ₁ σ₁) (meanFieldGaussian μ₂ σ₂) =
      ENNReal.ofReal (Real.sqrt (‖μ₁ - μ₂‖ ^ 2 + ∑ i, (σ₁ i - σ₂ i) ^ 2)) := by
  rw [wassersteinEDist_eq_rpow_w2SqDiv, w2SqDiv_meanFieldGaussian μ₁ μ₂ hσ₁ hσ₂,
    ENNReal.ofReal_rpow_of_nonneg
      (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity),
    Real.sqrt_eq_rpow]

/-! ### 2. Exact `N`-client Wasserstein-2 barycenter optimality and uniqueness -/

/-- Exact sum-of-squares decomposition of `barycenterObj w2SqDiv` at `meanFieldGaussian m s`. -/
theorem barycenterObj_w2SqDiv_meanFieldGaussian_eq {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsSimplexWeights w) (μ : κ → EuclideanSpace ℝ ι) {σ : κ → ι → ℝ}
    (hσ : ∀ k i, 0 < σ k i) (m : EuclideanSpace ℝ ι) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    barycenterObj w2SqDiv (fun k ↦ meanFieldGaussian (μ k) (σ k)) w (meanFieldGaussian m s) =
      barycenterObj w2SqDiv (fun k ↦ meanFieldGaussian (μ k) (σ k)) w (w2BaryGaussian w μ σ) +
        ENNReal.ofReal (‖m - w2BaryMean w μ‖ ^ 2 + ∑ i, (s i - w2BaryStd w σ i) ^ 2) := by
  obtain ⟨hw_nn, _⟩ := isSimplexWeights_iff.mp hw
  have hsum_eq (a : EuclideanSpace ℝ ι) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
      barycenterObj w2SqDiv (fun k ↦ meanFieldGaussian (μ k) (σ k)) w (meanFieldGaussian a t) =
        ENNReal.ofReal (∑ k, w k * (‖a - μ k‖ ^ 2 + ∑ i, (t i - σ k i) ^ 2)) := by
    rw [barycenterObj_apply, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg (hw_nn k) (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [w2SqDiv_meanFieldGaussian_of_pos_right a (μ k) ht (hσ k), ENNReal.ofReal_mul (hw_nn k)]
  rw [hsum_eq m hs, w2BaryGaussian_def,
    hsum_eq (w2BaryMean w μ) (fun i ↦ (w2BaryStd_pos hw hσ i).le), ← ENNReal.ofReal_add
      (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hw_nn k) (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  congr 1; simp_rw [norm_sq_euclidean, PiLp.sub_apply, w2BaryMean_apply, w2BaryStd_apply, mul_add,
    Finset.sum_add_distrib, weighted_pi_sq_decomp hw (fun i ↦ m i) (fun k i ↦ μ k i),
    weighted_pi_sq_decomp hw s σ]; ring

/-- `w2BaryGaussian w μ σ` is a weighted `w2SqDiv`-barycenter on `meanFieldFamily ι`. -/
theorem isDBarycenter_w2BaryGaussian_meanField {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsSimplexWeights w) (μ : κ → EuclideanSpace ℝ ι) {σ : κ → ι → ℝ}
    (hσ : ∀ k i, 0 < σ k i) :
    IsDBarycenter w2SqDiv (meanFieldFamily ι) (fun k ↦ meanFieldGaussian (μ k) (σ k)) w
      (w2BaryGaussian w μ σ) := by
  rw [isDBarycenter_iff]; refine ⟨w2BaryGaussian_mem_meanFieldFamily hw μ hσ, fun q hq ↦ ?_⟩
  obtain ⟨m, s, hs, rfl⟩ := mem_meanFieldFamily_iff.mp hq
  rw [barycenterObj_w2SqDiv_meanFieldGaussian_eq hw μ hσ m fun i ↦ (hs i).le]; exact le_self_add

/-- Optimality and strict uniqueness of `w2BaryGaussian w μ σ` on `meanFieldFamily ι`. -/
theorem isDBarycenter_w2BaryGaussian_meanField_iff {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsSimplexWeights w) (μ : κ → EuclideanSpace ℝ ι) {σ : κ → ι → ℝ}
    (hσ : ∀ k i, 0 < σ k i) (q : Measure (EuclideanSpace ℝ ι)) :
    IsDBarycenter w2SqDiv (meanFieldFamily ι) (fun k ↦ meanFieldGaussian (μ k) (σ k)) w q ↔
      q = w2BaryGaussian w μ σ := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ isDBarycenter_w2BaryGaussian_meanField hw μ hσ⟩
  obtain ⟨hq_mem, hmin⟩ := isDBarycenter_iff.mp hq
  obtain ⟨m, s, hs, rfl⟩ := mem_meanFieldFamily_iff.mp hq_mem
  have hle := hmin (w2BaryGaussian w μ σ) (w2BaryGaussian_mem_meanFieldFamily hw μ hσ)
  rw [barycenterObj_w2SqDiv_meanFieldGaussian_eq hw μ hσ m fun i ↦ (hs i).le] at hle
  have hfin : barycenterObj w2SqDiv (fun k ↦ meanFieldGaussian (μ k) (σ k)) w
      (w2BaryGaussian w μ σ) ≠ ⊤ := by
    rw [barycenterObj_apply, w2BaryGaussian_def]
    refine ne_of_lt (ENNReal.sum_lt_top.mpr fun k _ ↦ ?_)
    rw [w2SqDiv_meanFieldGaussian _ _ (w2BaryStd_pos hw hσ) fun i ↦ (hσ k i).le]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hnp : ‖m - w2BaryMean w μ‖ ^ 2 + ∑ i, (s i - w2BaryStd w σ i) ^ 2 ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp
      ((ENNReal.add_le_add_iff_left hfin).mp (by simpa using hle)))
  have hnn : 0 ≤ ∑ i, (s i - w2BaryStd w σ i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm : m = w2BaryMean w μ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg ‖m - w2BaryMean w μ‖]) (sq_nonneg _))))
  have hs_sum : ∑ i, (s i - w2BaryStd w σ i) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg ‖m - w2BaryMean w μ‖]) hnn
  have hs_eq : s = w2BaryStd w σ := funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hs_sum i (Finset.mem_univ i)))
  rw [hm, hs_eq, w2BaryGaussian_def]

/-- Global optimality of `w2BaryGaussian w μ σ` over all Borel probability measures. -/
theorem isDBarycenter_w2BaryGaussian_prob {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsSimplexWeights w) (μ : κ → EuclideanSpace ℝ ι) {σ : κ → ι → ℝ}
    (hσ : ∀ k i, 0 < σ k i) :
    IsDBarycenter w2SqDiv {q : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure q}
      (fun k ↦ meanFieldGaussian (μ k) (σ k)) w (w2BaryGaussian w μ σ) := by
  obtain ⟨hw_nn, hw_sum⟩ := isSimplexWeights_iff.mp hw
  let w' : κ → ℝ≥0 := fun k ↦ Real.toNNReal (w k)
  have hw'_coe (k : κ) : (w' k : ℝ) = w k := Real.coe_toNNReal (w k) (hw_nn k)
  have hw' : ∑ k, w' k = 1 := by ext; push_cast; simp_rw [hw'_coe]; exact hw_sum
  set s := w2BaryStd w σ; have hs : ∀ i, 0 < s i := w2BaryStd_pos hw hσ
  have hS : (meanFieldCov s).PosDef := posDef_meanFieldCov fun i ↦ (hs i).ne'
  let p : κ → Measure (EuclideanSpace ℝ ι) := fun k ↦ meanFieldGaussian (μ k) (σ k)
  have hfix : meanFieldCov s = ∑ k, (w' k : ℝ) • CFC.sqrt
      (CFC.sqrt (meanFieldCov s) * TauCeti.covMatrix (p k) * CFC.sqrt (meanFieldCov s)) := by
    simp_rw [p, covMatrix_meanFieldGaussian,
      cfc_sqrt_sandwich_meanFieldCov (fun i ↦ (hs i).le) (fun i ↦ (hσ _ i).le), hw'_coe]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [meanFieldCov_apply_same, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      calc (s i) ^ 2 = s i * w2BaryStd w σ i := by rw [sq]
        _ = ∑ k, w k * (s i * σ k i) := by rw [← w2BaryStd_mul_scale, w2BaryStd_apply]
    · simp [hij, Matrix.sum_apply]
  rw [isDBarycenter_iff]
  refine ⟨by rw [Set.mem_ofPred, w2BaryGaussian_def]; infer_instance, fun q hq ↦ ?_⟩
  rw [Set.mem_ofPred] at hq
  have hkey := TauCeti.sum_mul_ofReal_gaussianWassersteinSq_le hw'
    (μ := p) (fun _ ↦ IsGaussian.memLp_two_id) hS hfix q
  simp only [p, integral_id_meanFieldGaussian, covMatrix_meanFieldGaussian, hw'_coe,
    ← w2BaryMean_def] at hkey
  rw [barycenterObj_apply, barycenterObj_apply]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
    (hkey.trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)))
  · rw [w2BaryGaussian_def, w2SqDiv_apply, meanFieldGaussian_def, meanFieldGaussian_def,
      TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two hS (posSemidef_meanFieldCov _)]
    rfl
  · rw [w2SqDiv_apply, ENNReal.rpow_two]; rfl

private lemma dotProduct_self_pos_of_ne_zero {ι₀ : Type*} [Fintype ι₀] {v : ι₀ → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v v := by
  have hne : ∃ i, v i ≠ 0 := not_forall.mp fun hall ↦ hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

private lemma posDef_mul_self_real {ι₀ : Type*} [Fintype ι₀] {B : Matrix ι₀ ι₀ ℝ}
    (hB : B.PosDef) : (B * B).PosDef := by
  have hB_tr : Bᵀ = B := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian
  have hsym : (B * B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hB_tr]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  have hBx : B *ᵥ x ≠ 0 := fun h0 ↦ by
    have hp := hB.dotProduct_mulVec_pos hx
    rw [h0, dotProduct_zero] at hp; exact lt_irrefl 0 hp
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hB_tr]
  exact dotProduct_self_pos_of_ne_zero hBx

private lemma posSemidef_mul_of_comm_sq_roots {ι₀ : Type*} [Fintype ι₀] {A B R Q : Matrix ι₀ ι₀ ℝ}
    (hR : R.PosSemidef) (hQ : Q.PosSemidef) (hRA : R * R = A) (hQB : Q * Q = B)
    (hRQ : R * Q = Q * R) : (A * B).PosSemidef := by
  have hR_tr : Rᵀ = R := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian
  have hQ_tr : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  have hRQ_conj : (R * Q)ᴴ = R * Q := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hQ_tr, hR_tr, hRQ.symm]
  have hsq : A * B = (R * Q)ᴴ * (R * Q) := by
    calc A * B = (R * R) * (Q * Q) := by rw [hRA, hQB]
      _ = R * (R * Q) * Q := by simp only [mul_assoc]
      _ = R * (Q * R) * Q := by rw [hRQ]
      _ = (R * Q) * (R * Q) := by simp only [mul_assoc]
      _ = (R * Q)ᴴ * (R * Q) := by rw [hRQ_conj]
  rw [hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self (R * Q)

/-- Positive definiteness of `w2BaryCov w S` for positive definite client covariances `S k`. -/
theorem posDef_w2BaryCov {κ : Type*} [Fintype κ] {w : κ → ℝ} (hw : IsSimplexWeights w)
    {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef) : (w2BaryCov w S).PosDef := by
  classical
  obtain ⟨k₀, hk₀⟩ := hw.exists_pos
  have hRk₀_pd : (CFC.sqrt (S k₀)).PosDef := by
    set R := CFC.sqrt (S k₀)
    set Q := CFC.sqrt R
    have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (S k₀))
    have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)
    have hQ_tr : Qᵀ = Q := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hQ_psd.isHermitian
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hR_psd.isHermitian fun x hx ↦ ?_
    have hQR : Q * Q = R := CFC.sqrt_mul_sqrt_self R hR_psd.nonneg
    have hRA : R * R = S k₀ := CFC.sqrt_mul_sqrt_self (S k₀) (hS k₀).posSemidef.nonneg
    rw [star_trivial, ← hQR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hQ_tr]
    refine dotProduct_self_pos_of_ne_zero fun hQx ↦ ?_
    have hRx : R *ᵥ x = 0 := by rw [← hQR, ← Matrix.mulVec_mulVec, hQx, Matrix.mulVec_zero]
    have hAx : S k₀ *ᵥ x = 0 := by rw [← hRA, ← Matrix.mulVec_mulVec, hRx, Matrix.mulVec_zero]
    have hpos := (hS k₀).dotProduct_mulVec_pos hx
    rw [hAx, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hB : (∑ k, w k • CFC.sqrt (S k)).PosDef := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    exact (hRk₀_pd.smul hk₀).add_posSemidef
      (Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun k _ ↦
        smul_nonneg ((isSimplexWeights_iff.mp hw).1 k) (CFC.sqrt_nonneg (S k))))
  rw [w2BaryCov_def, sq]
  exact posDef_mul_self_real hB

private lemma bures_fixedPoint_w2BaryCov_of_commute {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsSimplexWeights w) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef)
    (hcomm : ∀ j k, S j * S k = S k * S j) :
    w2BaryCov w S = ∑ k, w k • CFC.sqrt (CFC.sqrt (w2BaryCov w S) * S k *
      CFC.sqrt (w2BaryCov w S)) := by
  obtain ⟨hw_nn, _⟩ := isSimplexWeights_iff.mp hw
  have hsqrt_comm {A D : Matrix ι ι ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef)
      (hAD : A * D = D * A) : CFC.sqrt A * CFC.sqrt D = CFC.sqrt D * CFC.sqrt A := by
    have hA_cfc : CFC.sqrt A = cfc Real.sqrt A := by
      rw [CFC.sqrt_eq_real_sqrt A hA.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
    have hD_cfc : CFC.sqrt D = cfc Real.sqrt D := by
      rw [CFC.sqrt_eq_real_sqrt D hD.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
    have hstep1 : cfc Real.sqrt A * D = D * cfc Real.sqrt A :=
      hA.isHermitian.cfc_mul_eq_mul_cfc (V := D) hA.isHermitian hAD Real.sqrt
    have hstep2 : cfc Real.sqrt D * cfc Real.sqrt A = cfc Real.sqrt A * cfc Real.sqrt D :=
      hD.isHermitian.cfc_mul_eq_mul_cfc (V := cfc Real.sqrt A) hD.isHermitian hstep1.symm Real.sqrt
    rw [hA_cfc, hD_cfc, hstep2]
  set B := ∑ j, w j • CFC.sqrt (S j)
  have hB_psd : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (Finset.sum_nonneg fun j _ ↦ smul_nonneg (hw_nn j) (CFC.sqrt_nonneg (S j)))
  have hsqrtM : CFC.sqrt (w2BaryCov w S) = B := by
    rw [w2BaryCov_def, sq, CFC.sqrt_mul_self B hB_psd.nonneg]
  have hB_comm (k : κ) : B * CFC.sqrt (S k) = CFC.sqrt (S k) * B := by
    simp only [B, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (w j • ·)
      (hsqrt_comm (hS j).posSemidef (hS k).posSemidef (hcomm j k))
  have hterm (k : κ) : CFC.sqrt (B * S k * B) = B * CFC.sqrt (S k) := by
    have hRk_psd : (CFC.sqrt (S k)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (S k))
    have hprod_psd : (B * CFC.sqrt (S k)).PosSemidef :=
      posSemidef_mul_of_comm_sq_roots
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B))
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (CFC.sqrt (S k))))
        (CFC.sqrt_mul_sqrt_self B hB_psd.nonneg)
        (CFC.sqrt_mul_sqrt_self (CFC.sqrt (S k)) hRk_psd.nonneg)
        (hsqrt_comm hB_psd hRk_psd (hB_comm k))
    have hSk_sq : CFC.sqrt (S k) * CFC.sqrt (S k) = S k :=
      CFC.sqrt_mul_sqrt_self (S k) (hS k).posSemidef.nonneg
    have hcomm_BS : B * S k = S k * B := by
      calc B * S k = B * (CFC.sqrt (S k) * CFC.sqrt (S k)) := by rw [hSk_sq]
        _ = (B * CFC.sqrt (S k)) * CFC.sqrt (S k) := by rw [mul_assoc]
        _ = (CFC.sqrt (S k) * B) * CFC.sqrt (S k) := by rw [hB_comm k]
        _ = CFC.sqrt (S k) * (CFC.sqrt (S k) * B) := by rw [mul_assoc, ← hB_comm k]
        _ = S k * B := by rw [← mul_assoc, hSk_sq]
    have hsq_eq : (B * CFC.sqrt (S k)) * (B * CFC.sqrt (S k)) = B * S k * B := by
      calc (B * CFC.sqrt (S k)) * (B * CFC.sqrt (S k))
          = B * (CFC.sqrt (S k) * B) * CFC.sqrt (S k) := by simp only [mul_assoc]
        _ = B * (B * CFC.sqrt (S k)) * CFC.sqrt (S k) := by rw [← hB_comm k]
        _ = B * (B * (CFC.sqrt (S k) * CFC.sqrt (S k))) := by simp only [mul_assoc]
        _ = B * (B * S k) := by rw [hSk_sq]
        _ = B * (S k * B) := by rw [hcomm_BS]
        _ = B * S k * B := (mul_assoc B (S k) B).symm
    rw [← hsq_eq, CFC.sqrt_mul_self _ hprod_psd.nonneg]
  calc w2BaryCov w S = B * B := by rw [w2BaryCov_def, sq]
    _ = B * ∑ k, w k • CFC.sqrt (S k) := rfl
    _ = ∑ k, w k • (B * CFC.sqrt (S k)) := by simp_rw [Finset.mul_sum, Algebra.mul_smul_comm]
    _ = ∑ k, w k • CFC.sqrt (CFC.sqrt (w2BaryCov w S) * S k * CFC.sqrt (w2BaryCov w S)) := by
        simp_rw [hsqrtM, hterm]

/-- Global optimality of `multivariateGaussian (w2BaryMean w μ) (w2BaryCov w S)` over all Borel
probability measures when the positive definite client covariances `S k` pairwise commute. -/
theorem isDBarycenter_w2BaryCov_prob_of_commute {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsSimplexWeights w) (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosDef) (hcomm : ∀ j k, S j * S k = S k * S j) :
    IsDBarycenter w2SqDiv {q : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure q}
      (fun k ↦ multivariateGaussian (μ k) (S k)) w
      (multivariateGaussian (w2BaryMean w μ) (w2BaryCov w S)) := by
  obtain ⟨hw_nn, hw_sum⟩ := isSimplexWeights_iff.mp hw
  let w' : κ → ℝ≥0 := fun k ↦ Real.toNNReal (w k)
  have hw'_coe (k : κ) : (w' k : ℝ) = w k := Real.coe_toNNReal (w k) (hw_nn k)
  have hw'_enn (k : κ) : (w' k : ℝ≥0∞) = ENNReal.ofReal (w k) := by
    rw [← ENNReal.ofReal_coe_nnreal, hw'_coe]
  have hw' : ∑ k, w' k = 1 := by ext; push_cast; simp_rw [hw'_coe]; exact hw_sum
  have hM : (w2BaryCov w S).PosDef := posDef_w2BaryCov hw hS
  let p : κ → Measure (EuclideanSpace ℝ ι) := fun k ↦ multivariateGaussian (μ k) (S k)
  have hfix : w2BaryCov w S = ∑ k, (w' k : ℝ) • CFC.sqrt
      (CFC.sqrt (w2BaryCov w S) * TauCeti.covMatrix (p k) * CFC.sqrt (w2BaryCov w S)) := by
    simp_rw [p, fun k ↦ TauCeti.Probability.covMatrix_multivariateGaussian (μ k)
      (hS k).posSemidef, hw'_coe]
    exact bures_fixedPoint_w2BaryCov_of_commute hw hS hcomm
  rw [isDBarycenter_iff]
  refine ⟨by rw [Set.mem_ofPred]; infer_instance, fun q hq ↦ ?_⟩
  rw [Set.mem_ofPred] at hq
  have hkey := TauCeti.sum_mul_ofReal_gaussianWassersteinSq_le hw'
    (μ := p) (fun _ ↦ IsGaussian.memLp_two_id) hM hfix q
  simp only [p, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian _ (hS _).posSemidef, hw'_coe,
    ← w2BaryMean_def] at hkey
  rw [barycenterObj_apply, barycenterObj_apply]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
    (hkey.trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)))
  · rw [w2SqDiv_apply, TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two hM
      (hS k).posSemidef, hw'_enn]
  · rw [w2SqDiv_apply, ENNReal.rpow_two, hw'_enn]

/-- Global optimality and strict uniqueness of
`multivariateGaussian (w2BaryMean w μ) (w2BaryCov w S)` over all Borel probability measures when
the positive definite covariances `S k` pairwise commute. -/
theorem isDBarycenter_w2BaryCov_prob_of_commute_iff {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsSimplexWeights w) (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosDef) (hcomm : ∀ j k, S j * S k = S k * S j)
    (q : Measure (EuclideanSpace ℝ ι)) :
    IsDBarycenter w2SqDiv {q : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure q}
        (fun k ↦ multivariateGaussian (μ k) (S k)) w q ↔
      q = multivariateGaussian (w2BaryMean w μ) (w2BaryCov w S) := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ isDBarycenter_w2BaryCov_prob_of_commute hw μ hS hcomm⟩
  obtain ⟨hq_prob, hq_min⟩ := isDBarycenter_iff.mp hq
  rw [Set.mem_ofPred] at hq_prob
  obtain ⟨hw_nn, hw_sum⟩ := isSimplexWeights_iff.mp hw
  obtain ⟨k₀, hk₀⟩ := hw.exists_pos
  let w' : κ → ℝ≥0 := fun k ↦ Real.toNNReal (w k)
  have hw'_coe (k : κ) : (w' k : ℝ) = w k := Real.coe_toNNReal (w k) (hw_nn k)
  have hw'_enn (k : κ) : (w' k : ℝ≥0∞) = ENNReal.ofReal (w k) := by
    rw [← ENNReal.ofReal_coe_nnreal, hw'_coe]
  have hw' : ∑ k, w' k = 1 := by ext; push_cast; simp_rw [hw'_coe]; exact hw_sum
  have hk₀' : w' k₀ ≠ 0 := fun h0 ↦ hk₀.ne' (by rw [← hw'_coe k₀, h0, NNReal.coe_zero])
  have hM : (w2BaryCov w S).PosDef := posDef_w2BaryCov hw hS
  have hfix : w2BaryCov w S = ∑ k, (w' k : ℝ) • CFC.sqrt
      (CFC.sqrt (w2BaryCov w S) * S k * CFC.sqrt (w2BaryCov w S)) := by
    simp_rw [hw'_coe]; exact bures_fixedPoint_w2BaryCov_of_commute hw hS hcomm
  set pStar := multivariateGaussian (w2BaryMean w μ) (w2BaryCov w S)
  have hpStar_fin :
      barycenterObj w2SqDiv (fun k ↦ multivariateGaussian (μ k) (S k)) w pStar ≠ ⊤ := by
    rw [barycenterObj_apply]
    refine ne_of_lt (ENNReal.sum_lt_top.mpr fun k _ ↦ ?_)
    rw [w2SqDiv_apply, TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two hM
      (hS k).posSemidef]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hq_le : barycenterObj w2SqDiv (fun k ↦ multivariateGaussian (μ k) (S k)) w q ≤
      barycenterObj w2SqDiv (fun k ↦ multivariateGaussian (μ k) (S k)) w pStar :=
    hq_min pStar (by rw [Set.mem_ofPred]; infer_instance)
  have hq_fin : ∑ k, (w' k : ℝ≥0∞) *
      TauCeti.wassersteinEDist 2 q (multivariateGaussian (μ k) (S k)) ^ (2 : ℝ) ≠ ⊤ := by
    have heq : (∑ k, (w' k : ℝ≥0∞) *
        TauCeti.wassersteinEDist 2 q (multivariateGaussian (μ k) (S k)) ^ (2 : ℝ)) =
        barycenterObj w2SqDiv (fun k ↦ multivariateGaussian (μ k) (S k)) w q := by
      rw [barycenterObj_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hw'_enn, w2SqDiv_apply]
    rw [heq]; exact ne_of_lt (lt_of_le_of_lt hq_le (lt_top_iff_ne_top.mpr hpStar_fin))
  have hmom₀ : TauCeti.HasFiniteMoment 2 (multivariateGaussian (μ k₀) (S k₀)) := by
    simpa [TauCeti.Probability.gaussianWassersteinLaw_coe] using
      (TauCeti.Probability.gaussianWassersteinLaw (μ k₀) (S k₀)).hasFiniteMoment
  have hmom_q : TauCeti.HasFiniteMoment 2 q :=
    TauCeti.hasFiniteMoment_of_sum_mul_wassersteinEDist_rpow_ne_top measurable_edist
      (Finset.mem_univ k₀) (ENNReal.coe_ne_zero.mpr hk₀') hmom₀ zero_lt_two hq_fin
  let zq : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι) :=
    TauCeti.WassersteinSpace.mk ⟨q, hq_prob⟩ hmom_q
  have hzq_coe : ((zq : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι)) = q :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  have hfrechet : TauCeti.IsFrechetBarycenter 2
      (∑ k, w' k • Measure.dirac (TauCeti.Probability.gaussianWassersteinLaw (μ k) (S k))) zq := by
    rw [TauCeti.WassersteinSpace.isFrechetBarycenter_sum_smul_dirac_iff_isMinOn
      (p := 2) ENNReal.ofNat_ne_top, isMinOn_univ_iff]
    intro z
    have hz_prob : IsProbabilityMeasure
        ((z : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) :=
      (z : ProbabilityMeasure (EuclideanSpace ℝ ι)).prop
    have hz_ge := hq_min _ hz_prob
    simpa only [barycenterObj_apply, w2SqDiv_apply, hw'_enn, hzq_coe,
      TauCeti.Probability.gaussianWassersteinLaw_coe, ENNReal.toReal_ofNat] using hz_ge
  have huniq := TauCeti.Probability.frechetBarycenters_sum_smul_dirac_multivariateGaussian
    hw' μ (fun k ↦ (hS k).posSemidef) hk₀' (hS k₀) hM hfix
  have hmem : zq ∈ TauCeti.frechetBarycenters 2
      (∑ k, w' k • Measure.dirac (TauCeti.Probability.gaussianWassersteinLaw (μ k) (S k))) :=
    TauCeti.mem_frechetBarycenters.mpr hfrechet
  rw [huniq, Set.mem_singleton_iff] at hmem
  have hmeas := congrArg
    (fun ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι) ↦
      ((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι))) hmem
  simpa only [hzq_coe, TauCeti.Probability.gaussianWassersteinLaw_coe, hw'_coe,
    ← w2BaryMean_def] using hmeas

/-- Global optimality and strict uniqueness of `w2BaryGaussian w μ σ` over all Borel probability
measures. -/
theorem isDBarycenter_w2BaryGaussian_prob_iff {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsSimplexWeights w) (μ : κ → EuclideanSpace ℝ ι) {σ : κ → ι → ℝ}
    (hσ : ∀ k i, 0 < σ k i) (q : Measure (EuclideanSpace ℝ ι)) :
    IsDBarycenter w2SqDiv {q : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure q}
        (fun k ↦ meanFieldGaussian (μ k) (σ k)) w q ↔
      q = w2BaryGaussian w μ σ := by
  have hcomm (j k : κ) : meanFieldCov (σ j) * meanFieldCov (σ k) =
      meanFieldCov (σ k) * meanFieldCov (σ j) := by
    simp only [meanFieldCov_def, Matrix.diagonal_mul_diagonal]
    ext i l; by_cases hil : i = l <;> simp [hil, mul_comm]
  have hcov : w2BaryGaussian w μ σ =
      multivariateGaussian (w2BaryMean w μ) (w2BaryCov w fun k ↦ meanFieldCov (σ k)) := by
    rw [w2BaryGaussian_def, meanFieldGaussian_def,
      w2BaryCov_meanFieldCov w fun k i ↦ (hσ k i).le]
  simp_rw [meanFieldGaussian_def, hcov]
  exact isDBarycenter_w2BaryCov_prob_of_commute_iff hw μ
    (fun k ↦ posDef_meanFieldCov fun i ↦ (hσ k i).ne') hcomm q

/-! ### 3. Personalization bijection, constant-speed geodesic, and deterministic limit -/

/-- Closed-form Wasserstein-2 personalized posterior interpolating global and local posteriors. -/
@[nolint defsWithUnderscore]
def w2PersonalizeGaussian (lam : ℝ) (μ_g μ_k : EuclideanSpace ℝ ι) (σ_g σ_k : ι → ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  w2BaryGaussian ![globalWeight lam, localWeight lam] ![μ_g, μ_k] ![σ_g, σ_k]

/-- Pointwise defining formula for `w2PersonalizeGaussian`. -/
@[simp, grind =] theorem w2PersonalizeGaussian_apply (lam : ℝ) (μ_g μ_k : EuclideanSpace ℝ ι)
    (σ_g σ_k : ι → ℝ) : w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k =
      w2BaryGaussian ![globalWeight lam, localWeight lam] ![μ_g, μ_k] ![σ_g, σ_k] := by rfl

/-- Unapplied defining equation for `w2PersonalizeGaussian`. -/
theorem w2PersonalizeGaussian_def : w2PersonalizeGaussian (ι := ι) = fun lam μ_g μ_k σ_g σ_k ↦
    w2BaryGaussian ![globalWeight lam, localWeight lam] ![μ_g, μ_k] ![σ_g, σ_k] := by rfl

/-- Explicit `meanFieldGaussian` representation of `w2PersonalizeGaussian`. -/
theorem w2PersonalizeGaussian_eq_meanFieldGaussian (lam : ℝ) (μ_g μ_k : EuclideanSpace ℝ ι)
    (σ_g σ_k : ι → ℝ) : w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k =
      meanFieldGaussian (globalWeight lam • μ_g + localWeight lam • μ_k)
        (fun i ↦ globalWeight lam * σ_g i + localWeight lam * σ_k i) := by
  rw [w2PersonalizeGaussian_apply, w2BaryGaussian_def]; congr 1
  · rw [w2BaryMean_def, Fin.sum_univ_two]; rfl
  · ext i; rw [w2BaryStd_apply, Fin.sum_univ_two]; rfl

/-- Every `w2PersonalizeGaussian` is a Borel probability measure. -/
instance instIsProbabilityMeasureW2PersonalizeGaussian (lam : ℝ) (μ_g μ_k : EuclideanSpace ℝ ι)
    (σ_g σ_k : ι → ℝ) : IsProbabilityMeasure (w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k) := by
  rw [w2PersonalizeGaussian_eq_meanFieldGaussian]; infer_instance

/-- At `lam = 0`, `w2PersonalizeGaussian` coincides with the global posterior. -/
theorem w2PersonalizeGaussian_zero (μ_g μ_k : EuclideanSpace ℝ ι) (σ_g σ_k : ι → ℝ) :
    w2PersonalizeGaussian 0 μ_g μ_k σ_g σ_k = meanFieldGaussian μ_g σ_g := by
  rw [w2PersonalizeGaussian_eq_meanFieldGaussian]; simp

private lemma fin2_gaussian_pair (μ_g μ_k : EuclideanSpace ℝ ι) (σ_g σ_k : ι → ℝ) :
    (fun j : Fin 2 ↦ meanFieldGaussian (![μ_g, μ_k] j) (![σ_g, σ_k] j)) =
      ![meanFieldGaussian μ_g σ_g, meanFieldGaussian μ_k σ_k] := by
  ext j : 1; fin_cases j <;> rfl

/-- Membership of `w2PersonalizeGaussian` in `meanFieldFamily ι` for `0 ≤ lam`. -/
theorem w2PersonalizeGaussian_mem_meanFieldFamily {lam : ℝ} (hlam : 0 ≤ lam)
    (μ_g μ_k : EuclideanSpace ℝ ι) {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i)
    (hσ_k : ∀ i, 0 < σ_k i) : w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k ∈ meanFieldFamily ι :=
  w2BaryGaussian_mem_meanFieldFamily (isSimplexWeights_twoPointWeights hlam) ![μ_g, μ_k]
    (fin2_pos_pair hσ_g hσ_k)

/-- Two-point `w2SqDiv`-barycenter optimality of `w2PersonalizeGaussian` on `meanFieldFamily ι`. -/
theorem isTwoPointBarycenter_w2PersonalizeGaussian_meanField {lam : ℝ} (hlam : 0 ≤ lam)
    (μ_g μ_k : EuclideanSpace ℝ ι) {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i)
    (hσ_k : ∀ i, 0 < σ_k i) :
    IsTwoPointBarycenter w2SqDiv (meanFieldFamily ι) (meanFieldGaussian μ_g σ_g)
      (meanFieldGaussian μ_k σ_k) (globalWeight lam) (localWeight lam)
      (w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k) := by
  rw [isTwoPointBarycenter_def, w2PersonalizeGaussian_apply, ← fin2_gaussian_pair]
  exact isDBarycenter_w2BaryGaussian_meanField (isSimplexWeights_twoPointWeights hlam) ![μ_g, μ_k]
    (fin2_pos_pair hσ_g hσ_k)

/-- Two-point `w2SqDiv`-barycenter optimality of `w2PersonalizeGaussian` over probability laws. -/
theorem isTwoPointBarycenter_w2PersonalizeGaussian_prob {lam : ℝ} (hlam : 0 ≤ lam)
    (μ_g μ_k : EuclideanSpace ℝ ι) {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i)
    (hσ_k : ∀ i, 0 < σ_k i) :
    IsTwoPointBarycenter w2SqDiv {q : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure q}
      (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k) (globalWeight lam) (localWeight lam)
      (w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k) := by
  rw [isTwoPointBarycenter_def, w2PersonalizeGaussian_apply, ← fin2_gaussian_pair]
  exact isDBarycenter_w2BaryGaussian_prob (isSimplexWeights_twoPointWeights hlam) ![μ_g, μ_k]
    (fin2_pos_pair hσ_g hσ_k)

private lemma wassersteinEDist_convex_meanField {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (μ₁ μ₂ : EuclideanSpace ℝ ι) {σ₁ σ₂ : ι → ℝ} (hσ₁ : ∀ i, 0 < σ₁ i)
    (hσ₂ : ∀ i, 0 < σ₂ i) :
    TauCeti.wassersteinEDist 2 (meanFieldGaussian μ₂ σ₂)
        (meanFieldGaussian (a • μ₁ + b • μ₂) (fun i ↦ a * σ₁ i + b * σ₂ i)) =
      ENNReal.ofReal a *
        TauCeti.wassersteinEDist 2 (meanFieldGaussian μ₂ σ₂) (meanFieldGaussian μ₁ σ₁) := by
  have hb_eq : b = 1 - a := by linarith
  rw [wassersteinEDist_two_meanFieldGaussian μ₂ _ hσ₂
      (fun i ↦ add_nonneg (mul_nonneg ha (hσ₁ i).le) (mul_nonneg hb (hσ₂ i).le)),
    wassersteinEDist_two_meanFieldGaussian μ₂ μ₁ hσ₂ fun i ↦ (hσ₁ i).le, ← ENNReal.ofReal_mul ha]
  congr 1
  have hvec : μ₂ - (a • μ₁ + b • μ₂) = a • (μ₂ - μ₁) := by
    rw [hb_eq, sub_smul, one_smul, smul_sub]; abel
  have hstd (i : ι) : (σ₂ i - (a * σ₁ i + b * σ₂ i)) ^ 2 = a ^ 2 * (σ₂ i - σ₁ i) ^ 2 := by
    rw [hb_eq]; ring
  rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hstd, ← Finset.mul_sum, ← mul_add]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

private lemma wassersteinEDist_w2PersonalizeGaussian_local {lam : ℝ} (hlam : 0 ≤ lam)
    (μ_g μ_k : EuclideanSpace ℝ ι) {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i)
    (hσ_k : ∀ i, 0 < σ_k i) :
    TauCeti.wassersteinEDist 2 (meanFieldGaussian μ_k σ_k)
        (w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k) = ENNReal.ofReal (globalWeight lam) *
        TauCeti.wassersteinEDist 2 (meanFieldGaussian μ_k σ_k) (meanFieldGaussian μ_g σ_g) := by
  rw [w2PersonalizeGaussian_eq_meanFieldGaussian]
  exact wassersteinEDist_convex_meanField (globalWeight_nonneg hlam) (localWeight_nonneg hlam)
    (globalWeight_add_localWeight (by linarith)) μ_g μ_k hσ_g hσ_k

/-- Constant-speed metric geodesic additivity of `w2PersonalizeGaussian` for `0 ≤ lam`. -/
theorem wassersteinEDist_w2PersonalizeGaussian_add {lam : ℝ} (hlam : 0 ≤ lam)
    (μ_g μ_k : EuclideanSpace ℝ ι) {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i)
    (hσ_k : ∀ i, 0 < σ_k i) :
    TauCeti.wassersteinEDist 2 (meanFieldGaussian μ_k σ_k)
        (w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k) +
      TauCeti.wassersteinEDist 2 (w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k)
        (meanFieldGaussian μ_g σ_g) =
      TauCeti.wassersteinEDist 2 (meanFieldGaussian μ_k σ_k) (meanFieldGaussian μ_g σ_g) := by
  have hg : TauCeti.wassersteinEDist 2 (w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k)
      (meanFieldGaussian μ_g σ_g) = ENNReal.ofReal (localWeight lam) *
        TauCeti.wassersteinEDist 2 (meanFieldGaussian μ_k σ_k) (meanFieldGaussian μ_g σ_g) := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist, w2PersonalizeGaussian_eq_meanFieldGaussian,
      add_comm (globalWeight lam • μ_g)]; simp_rw [add_comm (globalWeight lam * _)]
    rw [wassersteinEDist_convex_meanField (localWeight_nonneg hlam) (globalWeight_nonneg hlam)
      ((add_comm _ _).trans (globalWeight_add_localWeight (by linarith))) μ_k μ_g hσ_k hσ_g,
      TauCeti.wassersteinEDist_comm measurable_edist 2 (meanFieldGaussian μ_g σ_g)]
  rw [wassersteinEDist_w2PersonalizeGaussian_local hlam μ_g μ_k hσ_g hσ_k, hg, ← add_mul,
    ← ENNReal.ofReal_add (globalWeight_nonneg hlam) (localWeight_nonneg hlam),
    globalWeight_add_localWeight (by linarith), ENNReal.ofReal_one, one_mul]

/-- As `lam → ∞`, `w2PersonalizeGaussian lam` converges in `W₂` to the local posterior. -/
theorem tendsto_wassersteinEDist_w2PersonalizeGaussian_local (μ_g μ_k : EuclideanSpace ℝ ι)
    {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i) (hσ_k : ∀ i, 0 < σ_k i) :
    Tendsto (fun lam : ℝ ↦ TauCeti.wassersteinEDist 2 (w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k)
        (meanFieldGaussian μ_k σ_k)) atTop (nhds 0) := by
  have hD : TauCeti.wassersteinEDist 2 (meanFieldGaussian μ_k σ_k)
      (meanFieldGaussian μ_g σ_g) ≠ ⊤ := by
    rw [wassersteinEDist_two_meanFieldGaussian μ_k μ_g hσ_k fun i ↦ (hσ_g i).le]
    exact ENNReal.ofReal_ne_top
  have hreal : Tendsto globalWeight atTop (nhds 0) := (funext globalWeight_apply) ▸
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have henn : Tendsto (fun lam : ℝ ↦ ENNReal.ofReal (globalWeight lam)) atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hmul : Tendsto (fun lam : ℝ ↦ ENNReal.ofReal (globalWeight lam) *
      TauCeti.wassersteinEDist 2 (meanFieldGaussian μ_k σ_k) (meanFieldGaussian μ_g σ_g))
      atTop (nhds 0) := by simpa only [zero_mul] using ENNReal.Tendsto.mul_const henn (Or.inr hD)
  refine hmul.congr' ?_; filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
  rw [TauCeti.wassersteinEDist_comm measurable_edist 2 (w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k),
    wassersteinEDist_w2PersonalizeGaussian_local hlam μ_g μ_k hσ_g hσ_k]

/-- Active-sphere boundary formula for `lam = Real.sqrt ((w2SqDiv p_g p_k).toReal / r_k) - 1`. -/
theorem w2SqDiv_w2PersonalizeGaussian_eq_ofReal_radius (μ_g μ_k : EuclideanSpace ℝ ι)
    {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i) (hσ_k : ∀ i, 0 < σ_k i) {r_k : ℝ} (hr_pos : 0 < r_k)
    (hr_le : r_k ≤ (w2SqDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k)).toReal) :
    let lam :=
      Real.sqrt ((w2SqDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k)).toReal / r_k) - 1
    0 ≤ lam ∧ w2SqDiv (w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k) (meanFieldGaussian μ_k σ_k) =
      ENNReal.ofReal r_k := by
  intro lam; set dSq := (w2SqDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k)).toReal
  have hdSq_pos : 0 < dSq := lt_of_lt_of_le hr_pos hr_le
  have hsqrt_ge : 1 ≤ Real.sqrt (dSq / r_k) := by
    simpa using Real.sqrt_le_sqrt ((one_le_div hr_pos).mpr hr_le)
  have hlam : 0 ≤ lam := by dsimp [lam]; linarith
  have hw_fin : w2SqDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k) ≠ ⊤ := by
    rw [w2SqDiv_meanFieldGaussian μ_g μ_k hσ_g fun i ↦ (hσ_k i).le]; exact ENNReal.ofReal_ne_top
  refine ⟨hlam, ?_⟩; rw [w2SqDiv_comm measurable_edist, w2SqDiv_apply,
    wassersteinEDist_w2PersonalizeGaussian_local hlam μ_g μ_k hσ_g hσ_k,
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← w2SqDiv_apply, w2SqDiv_comm measurable_edist,
    ← ENNReal.ofReal_toReal hw_fin, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (globalWeight_nonneg hlam) 2, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1; have hlam1 : lam + 1 = Real.sqrt (dSq / r_k) := by dsimp [lam]; ring
  rw [globalWeight_apply, hlam1, inv_pow, Real.sq_sqrt (div_nonneg hdSq_pos.le hr_pos.le)]
  change (dSq / r_k)⁻¹ * dSq = r_k; field_simp [hdSq_pos.ne', hr_pos.ne']

/-- Active-sphere projection optimality over all Borel probability measures. -/
theorem isProjectionSolution_w2PersonalizeGaussian_prob (μ_g μ_k : EuclideanSpace ℝ ι)
    {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i) (hσ_k : ∀ i, 0 < σ_k i) {r_k : ℝ} (hr_pos : 0 < r_k)
    (hr_le : r_k ≤ (w2SqDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k)).toReal) :
    let lam :=
      Real.sqrt ((w2SqDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k)).toReal / r_k) - 1
    IsProjectionSolution w2SqDiv {q : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure q}
      (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k) r_k
      (w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k) := by
  intro lam
  obtain ⟨hlam, hrad⟩ :=
    w2SqDiv_w2PersonalizeGaussian_eq_ofReal_radius μ_g μ_k hσ_g hσ_k hr_pos hr_le
  set pStar := w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k; rw [isProjectionSolution_iff]
  refine ⟨mem_localSphere_iff.mpr ⟨inferInstance, hrad.le⟩, fun q hq ↦ ?_⟩
  obtain ⟨hq_prob, hq_rad⟩ := mem_localSphere_iff.mp hq; rw [Set.mem_ofPred] at hq_prob
  have hW_fin : TauCeti.wassersteinEDist 2 (meanFieldGaussian μ_k σ_k) pStar ≠ ⊤ := by
    rw [wassersteinEDist_eq_rpow_w2SqDiv, w2SqDiv_comm measurable_edist, hrad]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hW_le : TauCeti.wassersteinEDist 2 (meanFieldGaussian μ_k σ_k) q ≤
      TauCeti.wassersteinEDist 2 (meanFieldGaussian μ_k σ_k) pStar := by
    rw [wassersteinEDist_eq_rpow_w2SqDiv, wassersteinEDist_eq_rpow_w2SqDiv,
      w2SqDiv_comm measurable_edist _ q, w2SqDiv_comm measurable_edist _ pStar, hrad]
    exact ENNReal.rpow_le_rpow hq_rad (by positivity)
  have htri : TauCeti.wassersteinEDist 2 (meanFieldGaussian μ_k σ_k) pStar +
      TauCeti.wassersteinEDist 2 pStar (meanFieldGaussian μ_g σ_g) ≤
      TauCeti.wassersteinEDist 2 (meanFieldGaussian μ_k σ_k) pStar +
        TauCeti.wassersteinEDist 2 q (meanFieldGaussian μ_g σ_g) := by
    rw [wassersteinEDist_w2PersonalizeGaussian_add hlam μ_g μ_k hσ_g hσ_k]
    exact (TauCeti.wassersteinEDist_triangle measurable_edist one_le_two _ q _).trans
      (add_le_add hW_le le_rfl)
  rw [w2SqDiv_apply, w2SqDiv_apply]
  exact ENNReal.rpow_le_rpow ((ENNReal.add_le_add_iff_left hW_fin).mp htri) zero_le_two

/-- Active-sphere projection optimality and strict uniqueness on `meanFieldFamily ι`. -/
theorem isProjectionSolution_w2PersonalizeGaussian_meanField_iff (μ_g μ_k : EuclideanSpace ℝ ι)
    {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i) (hσ_k : ∀ i, 0 < σ_k i) {r_k : ℝ} (hr_pos : 0 < r_k)
    (hr_le : r_k ≤ (w2SqDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k)).toReal)
    (q : Measure (EuclideanSpace ℝ ι)) :
    let lam :=
      Real.sqrt ((w2SqDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k)).toReal / r_k) - 1
    IsProjectionSolution w2SqDiv (meanFieldFamily ι) (meanFieldGaussian μ_g σ_g)
        (meanFieldGaussian μ_k σ_k) r_k q ↔
      q = w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k := by
  intro lam
  obtain ⟨hlam, hrad⟩ :=
    w2SqDiv_w2PersonalizeGaussian_eq_ofReal_radius μ_g μ_k hσ_g hσ_k hr_pos hr_le
  have hprob := isProjectionSolution_iff.mp
    (isProjectionSolution_w2PersonalizeGaussian_prob μ_g μ_k hσ_g hσ_k hr_pos hr_le)
  have hpStar_mem := mem_localSphere_iff.mpr
    ⟨w2PersonalizeGaussian_mem_meanFieldFamily hlam μ_g μ_k hσ_g hσ_k, hrad.le⟩
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · obtain ⟨hq_sph, hq_opt⟩ := isProjectionSolution_iff.mp hq
    obtain ⟨hq_mf, hq_rad⟩ := mem_localSphere_iff.mp hq_sph
    have hq_le := hq_opt _ hpStar_mem
    have hbary_pStar := isTwoPointBarycenter_iff.mp
      (isTwoPointBarycenter_w2PersonalizeGaussian_meanField hlam μ_g μ_k hσ_g hσ_k)
    have hq_bary : IsDBarycenter w2SqDiv (meanFieldFamily ι)
        (fun j : Fin 2 ↦ meanFieldGaussian (![μ_g, μ_k] j) (![σ_g, σ_k] j))
        ![globalWeight lam, localWeight lam] q := by
      rw [fin2_gaussian_pair, ← isTwoPointBarycenter_def, isTwoPointBarycenter_iff]
      exact ⟨hq_mf, fun q' hq' ↦
        (add_le_add (by gcongr) (by rw [hrad]; gcongr)).trans (hbary_pStar.2 q' hq')⟩
    exact (isDBarycenter_w2BaryGaussian_meanField_iff (isSimplexWeights_twoPointWeights hlam)
      ![μ_g, μ_k] (fin2_pos_pair hσ_g hσ_k) q).mp hq_bary
  · subst hq; refine isProjectionSolution_iff.mpr ⟨hpStar_mem, fun q' hq' ↦ ?_⟩
    obtain ⟨hq'_mf, hq'_rad⟩ := mem_localSphere_iff.mp hq'
    obtain ⟨_, _, _, rfl⟩ := mem_meanFieldFamily_iff.mp hq'_mf
    exact hprob.2 _ (mem_localSphere_iff.mpr ⟨inferInstance, hq'_rad⟩)

/-- Inactive-sphere regime `(w2SqDiv p_g p_k).toReal ≤ r_k`: `lam = 0` is the unique projection. -/
theorem isProjectionSolution_w2PersonalizeGaussian_zero_of_ge (μ_g μ_k : EuclideanSpace ℝ ι)
    {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i) (hσ_k : ∀ i, 0 < σ_k i) {r_k : ℝ}
    (hr_ge : (w2SqDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k)).toReal ≤ r_k) :
    (∀ q, IsProjectionSolution w2SqDiv (meanFieldFamily ι) (meanFieldGaussian μ_g σ_g)
        (meanFieldGaussian μ_k σ_k) r_k q ↔ q = w2PersonalizeGaussian 0 μ_g μ_k σ_g σ_k) ∧
    (∀ q, IsProjectionSolution w2SqDiv {q : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure q}
        (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k) r_k q ↔
      q = w2PersonalizeGaussian 0 μ_g μ_k σ_g σ_k) := by
  have hw_fin : w2SqDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k) ≠ ⊤ := by
    rw [w2SqDiv_meanFieldGaussian μ_g μ_k hσ_g fun i ↦ (hσ_k i).le]; exact ENNReal.ofReal_ne_top
  have hrad_g :
      w2SqDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k) ≤ ENNReal.ofReal r_k := by
    rw [← ENNReal.ofReal_toReal hw_fin]; exact ENNReal.ofReal_le_ofReal hr_ge
  rw [w2PersonalizeGaussian_zero]
  exact ⟨isProjectionSolution_self_iff_of_le
      (fun _ hq ↦ by obtain ⟨_, _, _, rfl⟩ := mem_meanFieldFamily_iff.mp hq; infer_instance)
      (meanFieldGaussian_mem_meanFieldFamily μ_g hσ_g) hrad_g,
    isProjectionSolution_self_iff_of_le (M := {q | IsProbabilityMeasure q}) (fun _ hq ↦ hq)
      inferInstance hrad_g⟩

/-! ### 4. Deterministic vanishing-variance limit -/

/-- Vanishing-scale convergence of `w2BaryCov` to `0` as `ε → 0` (`0 < ε`). -/
theorem tendsto_w2BaryCov_scale_zero {κ : Type*} [Fintype κ] (w : κ → ℝ) {σ : κ → ι → ℝ}
    (hσ : ∀ k i, 0 ≤ σ k i) :
    Tendsto (fun ε : ℝ ↦ w2BaryCov w (fun k ↦ meanFieldCov (fun i ↦ ε * σ k i)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h0 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hsmul : Tendsto (fun ε : ℝ ↦ (ε ^ 2) • meanFieldCov (w2BaryStd w σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using h0.smul_const (meanFieldCov (w2BaryStd w σ))
  refine hsmul.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [w2BaryCov_meanFieldCov w fun k i ↦ mul_nonneg hε.le (hσ k i)]
  ext i j; by_cases hij : i = j
  · subst hij; simp only [meanFieldCov_apply_same, Matrix.smul_apply, smul_eq_mul,
      w2BaryStd_mul_scale, mul_pow]
  · simp [hij]

/-- Deterministic limit: `w2BaryGaussian` converges in `W₂` to `Measure.dirac (eaaMean w μ)`. -/
theorem tendsto_wassersteinEDist_w2BaryGaussian_dirac {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : IsSimplexWeights w) (μ : κ → EuclideanSpace ℝ ι) {σ : κ → ι → ℝ}
    (hσ : ∀ k i, 0 < σ k i) :
    Tendsto (fun ε : ℝ ↦ TauCeti.wassersteinEDist 2 (w2BaryGaussian w μ (fun k i ↦ ε * σ k i))
        (Measure.dirac (eaaMean w μ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  set C := Real.sqrt (∑ i, (w2BaryStd w σ i) ^ 2)
  have hreal : Tendsto (fun ε : ℝ ↦ ε * C) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [id_eq, zero_mul] using
      ((tendsto_id (x := nhds (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const C
  have henn : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (ε * C)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine henn.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε hε
  have hdirac : Measure.dirac (eaaMean w μ) = meanFieldGaussian (w2BaryMean w μ) (fun _ ↦ 0) := by
    have hcov0 : meanFieldCov (fun _ : ι ↦ (0 : ℝ)) = 0 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [w2BaryMean_eq_eaaMean, meanFieldGaussian_def, hcov0,
      TauCeti.Probability.multivariateGaussian_zero_right]
  rw [hdirac, w2BaryGaussian_def, wassersteinEDist_two_meanFieldGaussian _ _
    (w2BaryStd_pos hw fun k i ↦ mul_pos hε (hσ k i)) fun _ ↦ le_rfl]; congr 1
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    sub_zero, w2BaryStd_mul_scale, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]

end MeanFieldSpace

/-! ### 5. Concrete `Fin 2` intended-domain non-vacuity witness -/

/-- Concrete `Fin 2` mean-field Gaussians jointly witnessing active sphere projection, positive
multiplier, strict interpolation, two-point barycenter optimality, and geodesic additivity. -/
theorem exists_fin2_w2Personalization_witness :
    ∃ (μ_g μ_k : EuclideanSpace ℝ (Fin 2)) (σ_g σ_k : Fin 2 → ℝ) (r_k lam : ℝ),
      let p_g := meanFieldGaussian μ_g σ_g
      let p_k := meanFieldGaussian μ_k σ_k
      let p_gk := w2PersonalizeGaussian lam μ_g μ_k σ_g σ_k
      p_g ∈ meanFieldFamily (Fin 2) ∧ p_k ∈ meanFieldFamily (Fin 2) ∧
        μ_g ≠ μ_k ∧ σ_g ≠ σ_k ∧ p_g ≠ p_k ∧ 0 < r_k ∧
        ENNReal.ofReal r_k < w2SqDiv p_g p_k ∧ 0 < lam ∧ p_gk ≠ p_g ∧ p_gk ≠ p_k ∧
        IsProjectionSolution w2SqDiv (meanFieldFamily (Fin 2)) p_g p_k r_k p_gk ∧
        IsProjectionSolution w2SqDiv {q : Measure (EuclideanSpace ℝ (Fin 2)) |
          IsProbabilityMeasure q} p_g p_k r_k p_gk ∧
        IsTwoPointBarycenter w2SqDiv (meanFieldFamily (Fin 2)) p_g p_k
          (globalWeight lam) (localWeight lam) p_gk ∧
        TauCeti.wassersteinEDist 2 p_k p_gk + TauCeti.wassersteinEDist 2 p_gk p_g =
          TauCeti.wassersteinEDist 2 p_k p_g := by
  let μ_g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let μ_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  let σ_g : Fin 2 → ℝ := ![1, 4]; let σ_k : Fin 2 → ℝ := ![3, 2]
  have hσ_g (i : Fin 2) : 0 < σ_g i := by fin_cases i <;> norm_num [σ_g]
  have hσ_k (i : Fin 2) : 0 < σ_k i := by fin_cases i <;> norm_num [σ_k]
  have hw2 : w2SqDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k) =
      ENNReal.ofReal 16 := by
    rw [w2SqDiv_meanFieldGaussian μ_g μ_k hσ_g fun i ↦ (hσ_k i).le]
    congr 1; rw [norm_sq_euclidean, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [μ_g, μ_k, σ_g, σ_k]
  have htoReal : (w2SqDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k)).toReal = 16 := by
    rw [hw2, ENNReal.toReal_ofReal (by positivity)]
  have hlam_eq : Real.sqrt
      ((w2SqDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k)).toReal / 4) - 1 = 1 := by
    rw [htoReal, show (16 : ℝ) / 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]; norm_num
  have hpos1 (i : Fin 2) : 0 < globalWeight 1 * σ_g i + localWeight 1 * σ_k i := by
    fin_cases i <;> norm_num [globalWeight_apply, localWeight_apply, σ_g, σ_k]
  have hne0 {u v : EuclideanSpace ℝ (Fin 2)} (huv : u 0 ≠ v 0) : u ≠ v :=
    fun h ↦ huv (congrArg (fun x ↦ x 0) h)
  refine ⟨μ_g, μ_k, σ_g, σ_k, 4, 1, meanFieldGaussian_mem_meanFieldFamily μ_g hσ_g,
    meanFieldGaussian_mem_meanFieldFamily μ_k hσ_k, hne0 (by norm_num [μ_g, μ_k]),
    fun h ↦ by have h0 := congrFun h 0; norm_num [σ_g, σ_k] at h0,
    fun h ↦ hne0 (by norm_num [μ_g, μ_k]) ((meanFieldGaussian_inj hσ_g hσ_k).mp h).1, by positivity,
    by rw [hw2]; exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by norm_num),
    by positivity,
    fun h ↦ by
      rw [w2PersonalizeGaussian_eq_meanFieldGaussian] at h
      exact hne0 (by norm_num [globalWeight_apply, localWeight_apply, μ_g, μ_k])
        ((meanFieldGaussian_inj hpos1 hσ_g).mp h).1,
    fun h ↦ by
      rw [w2PersonalizeGaussian_eq_meanFieldGaussian] at h
      exact hne0 (by norm_num [globalWeight_apply, localWeight_apply, μ_g, μ_k])
        ((meanFieldGaussian_inj hpos1 hσ_k).mp h).1,
    (hlam_eq ▸ isProjectionSolution_w2PersonalizeGaussian_meanField_iff μ_g μ_k hσ_g hσ_k
      (by positivity : (0 : ℝ) < 4) (by rw [htoReal]; norm_num) _).mpr rfl,
    hlam_eq ▸ isProjectionSolution_w2PersonalizeGaussian_prob μ_g μ_k hσ_g hσ_k
      (by positivity : (0 : ℝ) < 4) (by rw [htoReal]; norm_num),
    isTwoPointBarycenter_w2PersonalizeGaussian_meanField zero_le_one μ_g μ_k hσ_g hσ_k,
    wassersteinEDist_w2PersonalizeGaussian_add zero_le_one μ_g μ_k hσ_g hσ_k⟩

/-! ### 6. Non-commuting covariance counterexample (`main.tex:695`, `README.md#formalization-notes`
§6) -/

/-- For non-commuting $2 \times 2$ positive definite Gaussian covariances `S 0` and `S 1`, the
formula `w2BaryCov w S = (∑ k, w k • (S k)^(1/2))²` of `main.tex:695` fails the Bures–Wasserstein
fixed-point equation and `multivariateGaussian (w2BaryMean w μ) (w2BaryCov w S)` is neither a
`w2SqDiv`-barycenter over all Borel probability measures nor over centered nondegenerate Gaussian
laws. -/
theorem erratum_w2BaryCov_noncommuting_not_isDBarycenter :
    ∃ (w : Fin 2 → ℝ) (μ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsSimplexWeights w ∧ (∀ k, (S k).PosDef) ∧ S 0 * S 1 ≠ S 1 * S 0 ∧
        w2BaryCov w S ≠ ∑ k, w k • CFC.sqrt
          (CFC.sqrt (w2BaryCov w S) * S k * CFC.sqrt (w2BaryCov w S)) ∧
        ¬ IsDBarycenter w2SqDiv {q : Measure (EuclideanSpace ℝ (Fin 2)) | IsProbabilityMeasure q}
          (fun k ↦ multivariateGaussian (μ k) (S k)) w
          (multivariateGaussian (w2BaryMean w μ) (w2BaryCov w S)) ∧
        ¬ IsDBarycenter w2SqDiv
          {q : Measure (EuclideanSpace ℝ (Fin 2)) | ∃ (m : EuclideanSpace ℝ (Fin 2))
            (C : Matrix (Fin 2) (Fin 2) ℝ), C.PosDef ∧ q = multivariateGaussian m C}
          (fun k ↦ multivariateGaussian (μ k) (S k)) w
          (multivariateGaussian (w2BaryMean w μ) (w2BaryCov w S)) := by
  let w : Fin 2 → ℝ := ![2⁻¹, 2⁻¹]
  let μ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 4]
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • !![5, 3; 3, 5]
  let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![S₀, S₁]
  have hw : IsSimplexWeights w := by
    rw [isSimplexWeights_iff]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [w], ?_⟩
    rw [Fin.sum_univ_two]; norm_num [w]
  have hpd_2x2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hsym : A 0 1 = A 1 0) (ha : 0 < A 0 0)
      (hdet : 0 < A 0 0 * A 1 1 - A 0 1 ^ 2) : A.PosDef := by
    have hherm : A.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hsym]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
    have hexp : dotProduct (star x) (A *ᵥ x) =
        A 0 0 * (x 0 + (A 0 1 / A 0 0) * x 1) ^ 2 +
          ((A 0 0 * A 1 1 - A 0 1 ^ 2) / A 0 0) * (x 1) ^ 2 := by
      rw [star_trivial, Matrix.dotProduct_mulVec]
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hsym]
      have ha0 : A 0 0 ≠ 0 := ha.ne'
      field_simp [ha0]; ring
    rw [hexp]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hx1]; simp only [mul_zero, add_zero, zero_pow two_ne_zero]
      positivity
    · have hterm2 : 0 < ((A 0 0 * A 1 1 - A 0 1 ^ 2) / A 0 0) * (x 1) ^ 2 :=
        mul_pos (div_pos hdet ha) (sq_pos_of_ne_zero hx1)
      linarith [mul_nonneg ha.le (sq_nonneg (x 0 + (A 0 1 / A 0 0) * x 1))]
  have hS₀ : S₀.PosDef := hpd_2x2 (by norm_num [S₀]) (by norm_num [S₀]) (by norm_num [S₀])
  have hS₁ : S₁.PosDef := hpd_2x2 (by norm_num [S₁]) (by norm_num [S₁]) (by norm_num [S₁])
  have hS (k : Fin 2) : (S k).PosDef := by fin_cases k <;> [exact hS₀; exact hS₁]
  have hnoncomm : S 0 * S 1 ≠ S 1 * S 0 := by
    intro h
    have h01 := congrArg (fun X ↦ X 0 1) h
    norm_num [S, S₀, S₁, Matrix.mul_apply, Fin.sum_univ_two] at h01
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
  let R₁ : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • !![3, 1; 1, 3]
  have hR₀_pd : R₀.PosDef := hpd_2x2 (by norm_num [R₀]) (by norm_num [R₀]) (by norm_num [R₀])
  have hR₁_pd : R₁.PosDef := hpd_2x2 (by norm_num [R₁]) (by norm_num [R₁]) (by norm_num [R₁])
  have hsqrt₀ : CFC.sqrt S₀ = R₀ := by
    rw [CFC.sqrt_eq_iff S₀ R₀ hS₀.posSemidef.nonneg hR₀_pd.posSemidef.nonneg]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [S₀, R₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hsqrt₁ : CFC.sqrt S₁ = R₁ := by
    rw [CFC.sqrt_eq_iff S₁ R₁ hS₁.posSemidef.nonneg hR₁_pd.posSemidef.nonneg]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [S₁, R₁, Matrix.mul_apply, Fin.sum_univ_two]
  let B : Matrix (Fin 2) (Fin 2) ℝ := (4⁻¹ : ℝ) • !![5, 1; 1, 7]
  have hB_eq : ∑ k, w k • CFC.sqrt (S k) = B := by
    rw [Fin.sum_univ_two]; dsimp [S]; rw [hsqrt₀, hsqrt₁]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [w, R₀, R₁, B]
  have hB_pd : B.PosDef := hpd_2x2 (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
  set M := w2BaryCov w S
  have hM_pd : M.PosDef := posDef_w2BaryCov hw hS
  have hM_eq : M = (8⁻¹ : ℝ) • !![13, 6; 6, 25] := by
    rw [show M = w2BaryCov w S from rfl, w2BaryCov_def, hB_eq, sq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hsqrtM : CFC.sqrt M = B := by
    rw [show M = B * B by rw [show M = w2BaryCov w S from rfl, w2BaryCov_def, hB_eq, sq],
      CFC.sqrt_mul_self B hB_pd.posSemidef.nonneg]
  have hM_tr : M.trace = 19 / 4 := by rw [hM_eq, Matrix.trace_fin_two]; norm_num
  have hpsd_sqrt_trace {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosSemidef)
      (htr : A.trace = 113 / 8) (hdet : A.det = (17 / 4) ^ 2) :
      (CFC.sqrt A).trace = Real.sqrt (181 / 8) := by
    set Q := CFC.sqrt A
    have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    have hQQ : Q * Q = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
    have hQ_sym : Q 1 0 = Q 0 1 := by
      have hh := hQ_psd.isHermitian
      have h10 := congrArg (fun X ↦ X 0 1) hh
      simpa [Matrix.conjTranspose_apply] using h10
    have hQ00 : 0 ≤ Q 0 0 := hQ_psd.diag_nonneg
    have hQ11 : 0 ≤ Q 1 1 := hQ_psd.diag_nonneg
    have hQdet_nn : 0 ≤ Q.det := hQ_psd.det_nonneg
    have hQdet_sq : Q.det ^ 2 = (17 / 4) ^ 2 := by rw [sq, ← Matrix.det_mul, hQQ, hdet]
    have hQdet : Q.det = 17 / 4 := by nlinarith
    have htr_id : Q.trace ^ 2 = (Q * Q).trace + 2 * Q.det := by
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hQ_sym]; ring
    have hQtr_sq : Q.trace ^ 2 = 181 / 8 := by rw [htr_id, hQQ, htr, hQdet]; norm_num
    have hQtr_nn : 0 ≤ Q.trace := by rw [Matrix.trace_fin_two]; linarith
    rw [← Real.sqrt_sq hQtr_nn, hQtr_sq]
  have hBS₀B_psd : (B * S₀ * B).PosSemidef := by
    have hB_conj : Bᴴ = B := hB_pd.isHermitian
    rw [show B * S₀ * B = Bᴴ * S₀ * B by rw [hB_conj]]
    exact hS₀.posSemidef.conjTranspose_mul_mul_same B
  have hBS₁B_psd : (B * S₁ * B).PosSemidef := by
    have hB_conj : Bᴴ = B := hB_pd.isHermitian
    rw [show B * S₁ * B = Bᴴ * S₁ * B by rw [hB_conj]]
    exact hS₁.posSemidef.conjTranspose_mul_mul_same B
  have hBS₀B_eq : B * S₀ * B = (16⁻¹ : ℝ) • !![29, 33; 33, 197] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [B, S₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hBS₁B_eq : B * S₁ * B = (32⁻¹ : ℝ) • !![160, 168; 168, 292] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [B, S₁, Matrix.mul_apply, Fin.sum_univ_two]
  have htr_sqrt₀ : (CFC.sqrt (B * S₀ * B)).trace = Real.sqrt (181 / 8) :=
    hpsd_sqrt_trace hBS₀B_psd
      (by rw [hBS₀B_eq, Matrix.trace_fin_two]; norm_num)
      (by rw [hBS₀B_eq, Matrix.det_fin_two]; norm_num)
  have htr_sqrt₁ : (CFC.sqrt (B * S₁ * B)).trace = Real.sqrt (181 / 8) :=
    hpsd_sqrt_trace hBS₁B_psd
      (by rw [hBS₁B_eq, Matrix.trace_fin_two]; norm_num)
      (by rw [hBS₁B_eq, Matrix.det_fin_two]; norm_num)
  have hnot_fix : M ≠ ∑ k, w k • CFC.sqrt (CFC.sqrt M * S k * CFC.sqrt M) := by
    intro hfix
    have htr_eq := congrArg Matrix.trace hfix
    rw [Fin.sum_univ_two, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hsqrtM] at htr_eq
    dsimp [S, w] at htr_eq
    rw [htr_sqrt₀, htr_sqrt₁, hM_tr] at htr_eq
    have hsq_eq : (19 / 4 : ℝ) ^ 2 = (Real.sqrt (181 / 8)) ^ 2 := by
      have hsimp : (19 / 4 : ℝ) = Real.sqrt (181 / 8) := by linarith
      rw [hsimp]
    rw [Real.sq_sqrt (by positivity)] at hsq_eq
    norm_num at hsq_eq
  let t : ℝ := 723 / 722
  let C : Matrix (Fin 2) (Fin 2) ℝ := (t ^ 2) • M
  have ht_pos : 0 < t := by norm_num [t]
  have hC_pd : C.PosDef := hM_pd.smul (sq_pos_of_pos ht_pos)
  have hsqrtC : CFC.sqrt C = t • B := by
    rw [CFC.sqrt_eq_iff C (t • B) hC_pd.posSemidef.nonneg
      (smul_nonneg ht_pos.le hB_pd.posSemidef.nonneg)]
    dsimp [C]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← sq,
      show M = B * B by rw [show M = w2BaryCov w S from rfl, w2BaryCov_def, hB_eq, sq]]
  have hsqrt_sandC (k : Fin 2) :
      CFC.sqrt (CFC.sqrt C * S k * CFC.sqrt C) = t • CFC.sqrt (B * S k * B) := by
    have hBSkB_psd : (B * S k * B).PosSemidef := by
      fin_cases k <;> [exact hBS₀B_psd; exact hBS₁B_psd]
    have hsand_eq : CFC.sqrt C * S k * CFC.sqrt C = (t ^ 2) • (B * S k * B) := by
      rw [hsqrtC, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        smul_smul, ← sq, mul_assoc]
    rw [hsand_eq, CFC.sqrt_eq_iff _ _ (smul_nonneg (sq_nonneg t) hBSkB_psd.nonneg)
      (smul_nonneg ht_pos.le (CFC.sqrt_nonneg _)), Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, ← sq, CFC.sqrt_mul_sqrt_self _ hBSkB_psd.nonneg]
  have hmean0 : w2BaryMean w μ = 0 := by simp [w2BaryMean_def, μ]
  have hS₁_tr : S₁.trace = 5 := by rw [Matrix.trace_fin_two]; norm_num [S₁]
  have hobj_lt : barycenterObj w2SqDiv (fun k ↦ multivariateGaussian (μ k) (S k)) w
      (multivariateGaussian 0 C) <
      barycenterObj w2SqDiv (fun k ↦ multivariateGaussian (μ k) (S k)) w
        (multivariateGaussian (w2BaryMean w μ) M) := by
    have hobj_formula (D : Matrix (Fin 2) (Fin 2) ℝ) (hD : D.PosDef) :
        barycenterObj w2SqDiv (fun k ↦ multivariateGaussian (μ k) (S k)) w
          (multivariateGaussian 0 D) =
          ENNReal.ofReal (2⁻¹ * TauCeti.gaussianWassersteinSq 0 0 D S₀ +
            2⁻¹ * TauCeti.gaussianWassersteinSq 0 0 D S₁) := by
      rw [barycenterObj_apply, Fin.sum_univ_two]
      dsimp [w, μ, S]
      rw [w2SqDiv_apply, w2SqDiv_apply,
        TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two hD hS₀.posSemidef,
        TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two hD hS₁.posSemidef,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity)
          (TauCeti.gaussianWassersteinSq_nonneg hD hS₀.posSemidef 0 0))
          (mul_nonneg (by positivity)
            (TauCeti.gaussianWassersteinSq_nonneg hD hS₁.posSemidef 0 0))]
    rw [hmean0, hobj_formula C hC_pd, hobj_formula M hM_pd]
    refine (ENNReal.ofReal_lt_ofReal_iff ?_).mpr ?_
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by positivity)
          (TauCeti.gaussianWassersteinSq_nonneg hM_pd hS₀.posSemidef 0 0))
        (by
          refine mul_pos (by positivity) ?_
          rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero,
            zero_add, hsqrtM, hS₁_tr, hM_tr, htr_sqrt₁]
          have hlt_sq : (2 * Real.sqrt (181 / 8)) ^ 2 < (19 / 4 + 5 : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
          nlinarith [Real.sqrt_nonneg (181 / 8)])
    · have hC0 : (CFC.sqrt (CFC.sqrt C * S₀ * CFC.sqrt C)).trace = t * Real.sqrt (181 / 8) := by
        have hs0 : CFC.sqrt (CFC.sqrt C * S₀ * CFC.sqrt C) = t • CFC.sqrt (B * S₀ * B) :=
          hsqrt_sandC 0
        rw [hs0, Matrix.trace_smul, smul_eq_mul, htr_sqrt₀]
      have hC1 : (CFC.sqrt (CFC.sqrt C * S₁ * CFC.sqrt C)).trace = t * Real.sqrt (181 / 8) := by
        have hs1 : CFC.sqrt (CFC.sqrt C * S₁ * CFC.sqrt C) = t • CFC.sqrt (B * S₁ * B) :=
          hsqrt_sandC 1
        rw [hs1, Matrix.trace_smul, smul_eq_mul, htr_sqrt₁]
      have hCtr : C.trace = t ^ 2 * (19 / 4) := by
        dsimp [C]; rw [Matrix.trace_smul, smul_eq_mul, hM_tr]
      simp only [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero,
        zero_add, hCtr, hC0, hC1, hsqrtM, htr_sqrt₀, htr_sqrt₁, hM_tr]
      have hsqrt_gt : (1445 / 152 : ℝ) < 2 * Real.sqrt (181 / 8) := by
        have hsq_lt : (1445 / 152 : ℝ) ^ 2 < (2 * Real.sqrt (181 / 8)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
        nlinarith [Real.sqrt_nonneg (181 / 8)]
      dsimp [t]
      linarith
  have hnot_gauss : ¬ IsDBarycenter w2SqDiv
      {q : Measure (EuclideanSpace ℝ (Fin 2)) | ∃ (m : EuclideanSpace ℝ (Fin 2))
        (D : Matrix (Fin 2) (Fin 2) ℝ), D.PosDef ∧ q = multivariateGaussian m D}
      (fun k ↦ multivariateGaussian (μ k) (S k)) w
      (multivariateGaussian (w2BaryMean w μ) M) := by
    intro hbary
    have hle := (isDBarycenter_iff.mp hbary).2 (multivariateGaussian 0 C) ⟨0, C, hC_pd, rfl⟩
    exact not_lt_of_ge hle hobj_lt
  have hnot_prob : ¬ IsDBarycenter w2SqDiv
      {q : Measure (EuclideanSpace ℝ (Fin 2)) | IsProbabilityMeasure q}
      (fun k ↦ multivariateGaussian (μ k) (S k)) w
      (multivariateGaussian (w2BaryMean w μ) M) := by
    intro hbary
    have hle := (isDBarycenter_iff.mp hbary).2 (multivariateGaussian 0 C)
      (by rw [Set.mem_ofPred]; infer_instance)
    exact not_lt_of_ge hle hobj_lt
  exact ⟨w, μ, S, hw, hS, hnoncomm, hnot_fix, hnot_prob, hnot_gauss⟩

end Papers.arxiv_2509_10132
end
end
