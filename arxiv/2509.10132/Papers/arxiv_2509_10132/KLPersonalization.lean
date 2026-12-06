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

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

/-!
# Reverse Kullback–Leibler Barycenters, Personalization, and Deterministic Limit

This module formalizes the reverse Kullback–Leibler Gaussian barycenter, personalized
information-geometric projection, and deterministic-limit results of Jamoussi, Serra, Stavrou, and
Kountouris (`arXiv:2509.10132v1`) under standard Lean axioms (for the general measure-theoretic
reverse-KL log-opinion pool and exponential-family natural-parameter averaging of Appendix E.1, see
`Papers.arxiv_2509_10132.ForwardKLMerging`):

1. **Reverse KL barycenter closed-form optimality and uniqueness**: positive definiteness of
   `rklBaryPrecision` and `rklBaryCov`, preservation of `meanFieldFamily`, the exact weighted
   Pythagorean identity on all Borel probability measures, and global uniqueness of
   `rklBaryGaussian` over `{q | IsProbabilityMeasure q}` and `meanFieldFamily`.
2. **Reverse KL personalization and deterministic limit**: closed-form personalized posterior
   `rklPersonalizeGaussian`, unique two-point barycenter and constrained projection optimality,
   continuous surjectivity of the KL radius map on `(0, KL(p_g ‖ p_k)]` yielding unique
   personalized projections for every `r_k > 0`, measure-level `W₂` convergence to
   `Measure.dirac (eaaMean w μ)` in the isotropic deterministic limit
   (`tendsto_wassersteinEDist_rklBaryGaussian_dirac_isotropic`), and a heterogeneous vanishing
   variance counterexample showing failure of arithmetic averaging in general.

## Main declarations

* `Papers.arxiv_2509_10132.rklBaryStd`, `Papers.arxiv_2509_10132.posDef_rklBaryPrecision`,
  `Papers.arxiv_2509_10132.posDef_rklBaryCov`,
  `Papers.arxiv_2509_10132.rklBaryGaussian_mem_meanFieldFamily`,
  `Papers.arxiv_2509_10132.barycenterObj_klDiv_multivariateGaussian_eq_add`,
  `Papers.arxiv_2509_10132.isDBarycenter_rklBaryGaussian_prob_iff`,
  `Papers.arxiv_2509_10132.isDBarycenter_rklBaryGaussian_meanFieldFamily_iff`
* `Papers.arxiv_2509_10132.rklPersonalizeGaussian`,
  `Papers.arxiv_2509_10132.isTwoPointBarycenter_rklPersonalizeGaussian_prob_iff`,
  `Papers.arxiv_2509_10132.isProjectionSolution_rklPersonalizeGaussian_prob_iff`,
  `Papers.arxiv_2509_10132.isProjectionSolution_rklPersonalizeGaussian_meanFieldFamily_iff`,
  `Papers.arxiv_2509_10132.exists_rklPersonalizeGaussian_isProjectionSolution_of_pos`
* `Papers.arxiv_2509_10132.rklBaryCov_isotropic`,
  `Papers.arxiv_2509_10132.tendsto_rklBaryCov_isotropic`,
  `Papers.arxiv_2509_10132.rklBaryMean_isotropic`,
  `Papers.arxiv_2509_10132.tendsto_wassersteinEDist_rklBaryGaussian_dirac_isotropic`,
  `Papers.arxiv_2509_10132.erratum_rkl_heterogeneous_vanishing_variance_ne_eaaMean`

## Source correspondence

* `main.tex:180-185` & `main.tex:694`:
  `posDef_rklBaryPrecision`, `posDef_rklBaryCov`, `rklBaryGaussian_mem_meanFieldFamily`,
  `barycenterObj_klDiv_multivariateGaussian_eq_add`, `isDBarycenter_rklBaryGaussian_prob_iff`,
  `isDBarycenter_rklBaryGaussian_meanFieldFamily_iff`
* `main.tex:239-263`:
  `rklPersonalizeGaussian`, `isTwoPointBarycenter_rklPersonalizeGaussian_prob_iff`,
  `isProjectionSolution_rklPersonalizeGaussian_prob_iff`,
  `isProjectionSolution_rklPersonalizeGaussian_meanFieldFamily_iff`,
  `exists_rklPersonalizeGaussian_isProjectionSolution_of_pos`
* `main.tex:665`:
  `rklBaryCov_isotropic`, `tendsto_rklBaryCov_isotropic`, `rklBaryMean_isotropic`,
  `tendsto_wassersteinEDist_rklBaryGaussian_dirac_isotropic`,
  `erratum_rkl_heterogeneous_vanishing_variance_ne_eaaMean`

## Formalization Notes

* `main.tex:665` states that both `W2B` and `RKLB` reduce to simple arithmetic averaging in the
  deterministic limit as posterior variances vanish. Under equal isotropic covariances
  `(σ ^ 2) • 1`, `rklBaryMean = eaaMean` and `rklBaryGaussian` converges in `W₂` to
  `Measure.dirac (eaaMean w μ)` (`tendsto_wassersteinEDist_rklBaryGaussian_dirac_isotropic`).
  However, under heterogeneous vanishing variances `ε * σ₀ k`, `rklBaryMean` remains
  precision-weighted (`erratum_rkl_heterogeneous_vanishing_variance_ne_eaaMean`, `1 / 5 ≠ 1 / 2`
  for all `ε ≠ 0`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_10132

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter Set
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

private lemma isDBarycenter_subset_iff {α κ : Type*} [Fintype κ] {D : α → α → ℝ≥0∞}
    {M P : Set α} (hMP : M ⊆ P) {p : κ → α} {w : κ → ℝ} {qStar : α} (hqStar : qStar ∈ M)
    (huniq : ∀ q, IsDBarycenter D P p w q ↔ q = qStar) {q : α} :
    IsDBarycenter D M p w q ↔ q = qStar := by
  have hP := isDBarycenter_iff.mp ((huniq qStar).mpr rfl)
  refine ⟨fun h ↦ (huniq q).mp (isDBarycenter_iff.mpr ⟨hMP (isDBarycenter_iff.mp h).1,
    fun r hr ↦ ((isDBarycenter_iff.mp h).2 qStar hqStar).trans (hP.2 r hr)⟩),
    fun h ↦ h ▸ isDBarycenter_iff.mpr ⟨hqStar, fun r hr ↦ hP.2 r (hMP hr)⟩⟩

private lemma isProjectionSolution_subset_iff {α : Type*} {D : α → α → ℝ≥0∞}
    {M P : Set α} (hMP : M ⊆ P) {p_g p_k : α} {r_k : ℝ} {qStar : α} (hqStar : qStar ∈ M)
    (huniq : ∀ q, IsProjectionSolution D P p_g p_k r_k q ↔ q = qStar) {q : α} :
    IsProjectionSolution D M p_g p_k r_k q ↔ q = qStar := by
  have hP := isProjectionSolution_iff.mp ((huniq qStar).mpr rfl)
  have hsub : localSphere D M p_k r_k ⊆ localSphere D P p_k r_k := fun x hx ↦
    mem_localSphere_iff.mpr ⟨hMP (mem_localSphere_iff.mp hx).1, (mem_localSphere_iff.mp hx).2⟩
  have hmem : qStar ∈ localSphere D M p_k r_k :=
    mem_localSphere_iff.mpr ⟨hqStar, (mem_localSphere_iff.mp hP.1).2⟩
  refine ⟨fun h ↦ (huniq q).mp (isProjectionSolution_iff.mpr
    ⟨hsub (isProjectionSolution_iff.mp h).1,
      fun r hr ↦ ((isProjectionSolution_iff.mp h).2 qStar hmem).trans (hP.2 r hr)⟩),
    fun h ↦ h ▸ isProjectionSolution_iff.mpr ⟨hmem, fun r hr ↦ hP.2 r (hsub hr)⟩⟩

/-! ### 1. Reverse KL barycenter closed-form optimality and uniqueness -/

section ReverseKLStd

variable {κ ι : Type*} [Fintype κ]

private lemma posDef_finset_sum_smul [Finite ι] {w : κ → ℝ} (hw : IsSimplexWeights w)
    {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).PosDef) :
    (∑ k, w k • A k).PosDef := by
  let _ := Fintype.ofFinite ι
  obtain ⟨hw0, _⟩ := isSimplexWeights_iff.mp hw
  have hHerm : (∑ k, w k • A k).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simpa using congrArg (w k * ·) ((hA k).isHermitian.apply i j)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  simp only [star_trivial, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]
  obtain ⟨k₀, hk₀⟩ := hw.exists_pos
  exact Finset.sum_pos'
    (fun k _ ↦ mul_nonneg (hw0 k) (by simpa using (hA k).posSemidef.dotProduct_mulVec_nonneg x))
    ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (by simpa using (hA k₀).dotProduct_mulVec_pos hx)⟩

/-- Per-coordinate standard deviation `√((∑ k, w k * (σ k i)⁻²)⁻¹)` of the reverse-KL barycenter
of mean-field Gaussian distributions. -/
@[nolint defsWithUnderscore]
def rklBaryStd (w : κ → ℝ) (σ : κ → ι → ℝ) : ι → ℝ :=
  fun i ↦ Real.sqrt ((∑ k, w k * ((σ k i) ^ 2)⁻¹)⁻¹)

/-- Coordinate evaluation of `rklBaryStd`. -/
@[simp, grind =]
theorem rklBaryStd_apply (w : κ → ℝ) (σ : κ → ι → ℝ) (i : ι) :
    rklBaryStd w σ i = Real.sqrt ((∑ k, w k * ((σ k i) ^ 2)⁻¹)⁻¹) := by rfl

/-- Unapplied defining equation for `rklBaryStd`. -/
theorem rklBaryStd_def (w : κ → ℝ) (σ : κ → ι → ℝ) :
    rklBaryStd w σ = fun i ↦ Real.sqrt ((∑ k, w k * ((σ k i) ^ 2)⁻¹)⁻¹) := by rfl

/-- Strict positivity of `rklBaryStd w σ i` for simplex weights `w` and nonzero scales `σ`. -/
theorem rklBaryStd_pos {w : κ → ℝ} (hw : IsSimplexWeights w) {σ : κ → ι → ℝ}
    (hσ : ∀ k i, σ k i ≠ 0) (i : ι) : 0 < rklBaryStd w σ i := by
  obtain ⟨hw0, _⟩ := isSimplexWeights_iff.mp hw
  obtain ⟨k₀, hk₀⟩ := hw.exists_pos
  rw [rklBaryStd_apply]
  exact Real.sqrt_pos.mpr (inv_pos.mpr (Finset.sum_pos'
    (fun k _ ↦ mul_nonneg (hw0 k) (inv_nonneg.mpr (sq_nonneg _)))
    ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (inv_pos.mpr (sq_pos_of_ne_zero (hσ k₀ i)))⟩))

end ReverseKLStd

section ReverseKLBarycenter

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

private lemma inv_diagonal_eq {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, hd, Matrix.one_apply]

/-- Positive definiteness of `rklBaryPrecision w S` for normalized weights `w` and
positive-definite client covariances `S`. -/
theorem posDef_rklBaryPrecision {w : κ → ℝ} (hw : IsSimplexWeights w)
    {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef) :
    (rklBaryPrecision w S).PosDef := by
  rw [rklBaryPrecision_def]; exact posDef_finset_sum_smul hw fun k ↦ (hS k).inv

/-- Positive definiteness of `rklBaryCov w S` for normalized weights `w` and
positive-definite client covariances `S`. -/
theorem posDef_rklBaryCov {w : κ → ℝ} (hw : IsSimplexWeights w)
    {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef) :
    (rklBaryCov w S).PosDef := by
  rw [rklBaryCov_def, ← rklBaryPrecision_def]; exact (posDef_rklBaryPrecision hw hS).inv

/-- For diagonal covariances `meanFieldCov (σ k)` with nonzero scales, `rklBaryCov` reduces to
`meanFieldCov (rklBaryStd w σ)`. -/
theorem rklBaryCov_meanFieldCov {w : κ → ℝ} (hw : IsSimplexWeights w) {σ : κ → ι → ℝ}
    (hσ : ∀ k i, σ k i ≠ 0) :
    rklBaryCov w (fun k ↦ meanFieldCov (σ k)) = meanFieldCov (rklBaryStd w σ) := by
  obtain ⟨hw0, _⟩ := isSimplexWeights_iff.mp hw
  have hprec : rklBaryPrecision w (fun k ↦ meanFieldCov (σ k)) =
      Matrix.diagonal (fun i ↦ ∑ k, w k * ((σ k i) ^ 2)⁻¹) := by
    have hinv : ∀ k, (meanFieldCov (σ k))⁻¹ = Matrix.diagonal (fun l ↦ ((σ k l) ^ 2)⁻¹) :=
      fun k ↦ by rw [meanFieldCov_def]; exact inv_diagonal_eq fun l ↦ pow_ne_zero 2 (hσ k l)
    ext i j; rw [rklBaryPrecision_apply]; by_cases hij : i = j <;> simp [hinv, hij]
  have hd_pos : ∀ i, 0 < ∑ k, w k * ((σ k i) ^ 2)⁻¹ := fun i ↦ by
    obtain ⟨k₀, hk₀⟩ := hw.exists_pos
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hw0 k) (inv_nonneg.mpr (sq_nonneg _)))
      ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (inv_pos.mpr (sq_pos_of_ne_zero (hσ k₀ i)))⟩
  rw [rklBaryCov_def, ← rklBaryPrecision_def, hprec, inv_diagonal_eq fun i ↦ (hd_pos i).ne',
    meanFieldCov_def]
  ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, rklBaryStd_apply]
    exact (Real.sq_sqrt (inv_nonneg.mpr (hd_pos i).le)).symm
  · simp [hij]

/-- Closed-form mean-field representation of `rklBaryGaussian` for diagonal client covariances. -/
theorem rklBaryGaussian_meanFieldCov {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) {σ : κ → ι → ℝ} (hσ : ∀ k i, σ k i ≠ 0) :
    rklBaryGaussian w μ (fun k ↦ meanFieldCov (σ k)) =
      meanFieldGaussian (rklBaryMean w μ (fun k ↦ meanFieldCov (σ k))) (rklBaryStd w σ) := by
  rw [rklBaryGaussian_def, rklBaryCov_meanFieldCov hw hσ, meanFieldGaussian_def]

/-- Closure of `meanFieldFamily ι` under `rklBaryGaussian`. -/
theorem rklBaryGaussian_mem_meanFieldFamily {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) {σ : κ → ι → ℝ} (hσ : ∀ k i, 0 < σ k i) :
    rklBaryGaussian w μ (fun k ↦ meanFieldCov (σ k)) ∈ meanFieldFamily ι := by
  rw [rklBaryGaussian_meanFieldCov hw μ fun k i ↦ (hσ k i).ne']
  exact meanFieldGaussian_mem_meanFieldFamily _ fun i ↦
    rklBaryStd_pos hw (fun k l ↦ (hσ k l).ne') i

private lemma mul_le_klFun_add_exp (u y : ℝ) (hu : 0 ≤ u) :
    u * y ≤ klFun u + Real.exp y := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp only [zero_mul, klFun_zero]; positivity
  · have hexp := Real.add_one_le_exp (y - Real.log u)
    rw [Real.exp_sub, Real.exp_log hu_pos, le_div_iff₀ hu_pos] at hexp
    rw [klFun_apply]; nlinarith [Real.exp_pos y]

private lemma memLp_two_of_klDiv_multivariateGaussian_ne_top
    {q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure q]
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hfin : klDiv q (multivariateGaussian m S) ≠ ⊤) :
    MemLp id 2 q := by
  obtain ⟨hqG, hint_llr⟩ := klDiv_ne_top_iff.mp hfin
  have hint_kl := (integrable_klFun_rnDeriv_iff hqG).mpr hint_llr
  obtain ⟨C, hC, hint_exp⟩ := IsGaussian.exists_integrable_exp_sq (multivariateGaussian m S)
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  have hint_prod : Integrable
      (fun x ↦ (q.rnDeriv (multivariateGaussian m S) x).toReal • (C * ‖x‖ ^ 2))
      (multivariateGaussian m S) := by
    refine (hint_kl.add hint_exp).mono ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact (Measure.measurable_rnDeriv q _).ennreal_toReal.aestronglyMeasurable.smul
        (continuous_const.mul (continuous_norm.pow 2)).aestronglyMeasurable
    · have hnn : 0 ≤ (q.rnDeriv (multivariateGaussian m S) x).toReal * (C * ‖x‖ ^ 2) := by
        positivity
      have hrhs : 0 ≤ klFun (q.rnDeriv (multivariateGaussian m S) x).toReal +
          Real.exp (C * ‖x‖ ^ 2) :=
        add_nonneg (klFun_nonneg ENNReal.toReal_nonneg) (Real.exp_pos _).le
      simp only [Real.norm_eq_abs, smul_eq_mul, Pi.add_apply, abs_of_nonneg hnn,
        abs_of_nonneg hrhs]
      exact mul_le_klFun_add_exp _ _ ENNReal.toReal_nonneg
  let _ := Measure.haveLebesgueDecomposition_of_finiteMeasure (μ := q)
    (ν := multivariateGaussian m S)
  simpa [inv_mul_cancel_left₀ hC.ne'] using ((integrable_rnDeriv_smul_iff hqG).mp hint_prod
    ).const_mul C⁻¹

private lemma rkl_weighted_quadratic_const {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef)
    (x : EuclideanSpace ℝ ι) :
    ∑ k, w k * (2⁻¹ * (Real.log ((S k).det / (rklBaryCov w S).det) -
        ⟪x - rklBaryMean w μ S, (rklBaryCov w S)⁻¹.toEuclideanLin (x - rklBaryMean w μ S)⟫ +
        ⟪x - μ k, (S k)⁻¹.toEuclideanLin (x - μ k)⟫)) =
      ∑ k, w k * (2⁻¹ * (Real.log ((S k).det / (rklBaryCov w S).det) +
        ⟪rklBaryMean w μ S - μ k, (S k)⁻¹.toEuclideanLin (rklBaryMean w μ S - μ k)⟫)) := by
  obtain ⟨_, hw1⟩ := isSimplexWeights_iff.mp hw
  set mStar := rklBaryMean w μ S
  set Λ := rklBaryPrecision w S
  have hΛ : Λ.PosDef := posDef_rklBaryPrecision hw hS
  have hΛ_unit : IsUnit Λ.det := isUnit_iff_ne_zero.mpr hΛ.det_pos.ne'
  have hcov_eq : rklBaryCov w S = Λ⁻¹ := by rw [rklBaryCov_def, ← rklBaryPrecision_def]
  have hSStar_inv : (rklBaryCov w S)⁻¹ = Λ := by
    rw [hcov_eq, Matrix.nonsing_inv_nonsing_inv Λ hΛ_unit]
  have hΛ_lin : ∀ v, Λ.toEuclideanLin v = ∑ k, w k • (S k)⁻¹.toEuclideanLin v := fun v ↦ by
    rw [show Λ = ∑ k, w k • (S k)⁻¹ from rklBaryPrecision_def w S, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, LinearMap.smul_apply]
  have hΛ_mStar : Λ.toEuclideanLin mStar = ∑ k, w k • (S k)⁻¹.toEuclideanLin (μ k) := by
    rw [show mStar = _ from rklBaryMean_def w μ S, hcov_eq, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv Λ hΛ_unit, Matrix.toLpLin_one,
      LinearMap.id_apply]
  set y := x - mStar
  have hexp : ∀ k, ⟪x - μ k, (S k)⁻¹.toEuclideanLin (x - μ k)⟫ =
      ⟪y, (S k)⁻¹.toEuclideanLin y⟫ + 2 * ⟪y, (S k)⁻¹.toEuclideanLin (mStar - μ k)⟫ +
        ⟪mStar - μ k, (S k)⁻¹.toEuclideanLin (mStar - μ k)⟫ := fun k ↦ by
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hS k).inv.isHermitian
    have hx : x - μ k = y + (mStar - μ k) := by dsimp [y]; abel
    have hcross := (real_inner_comm ((S k)⁻¹.toEuclideanLin y) (mStar - μ k)).trans
      (hsym y (mStar - μ k))
    rw [hx, map_add, inner_add_left, inner_add_right, inner_add_right, hcross]; ring
  have hquad : ∑ k, w k * ⟪y, (S k)⁻¹.toEuclideanLin y⟫ = ⟪y, Λ.toEuclideanLin y⟫ := by
    rw [hΛ_lin y, inner_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right]
  have hlin0 : ∑ k, w k * ⟪y, (S k)⁻¹.toEuclideanLin (mStar - μ k)⟫ = 0 := by
    have h0 : ∑ k, w k • (S k)⁻¹.toEuclideanLin (mStar - μ k) = 0 := by
      simp only [map_sub, smul_sub, Finset.sum_sub_distrib, ← hΛ_lin mStar, hΛ_mStar, sub_self]
    calc ∑ k, w k * ⟪y, (S k)⁻¹.toEuclideanLin (mStar - μ k)⟫
        = ⟪y, ∑ k, w k • (S k)⁻¹.toEuclideanLin (mStar - μ k)⟫ := by
          rw [inner_sum]; exact Finset.sum_congr rfl fun k _ ↦ (inner_smul_right _ _ _).symm
      _ = 0 := by rw [h0, inner_zero_right]
  have hconst_quad : ∑ k, w k * ⟪y, (rklBaryCov w S)⁻¹.toEuclideanLin y⟫ =
      ⟪y, Λ.toEuclideanLin y⟫ := by rw [hSStar_inv, ← Finset.sum_mul, hw1, one_mul]
  have hsplit : ∀ k, w k * (2⁻¹ * (Real.log ((S k).det / (rklBaryCov w S).det) -
        ⟪y, (rklBaryCov w S)⁻¹.toEuclideanLin y⟫ +
        ⟪x - μ k, (S k)⁻¹.toEuclideanLin (x - μ k)⟫)) =
      w k * (2⁻¹ * (Real.log ((S k).det / (rklBaryCov w S).det) +
        ⟪mStar - μ k, (S k)⁻¹.toEuclideanLin (mStar - μ k)⟫)) +
      2⁻¹ * (w k * ⟪y, (S k)⁻¹.toEuclideanLin y⟫ -
        w k * ⟪y, (rklBaryCov w S)⁻¹.toEuclideanLin y⟫) +
      w k * ⟪y, (S k)⁻¹.toEuclideanLin (mStar - μ k)⟫ := fun k ↦ by rw [hexp k]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hquad, hconst_quad, hlin0]
  ring

/-- Finiteness of the reverse-KL barycenter objective evaluated at `rklBaryGaussian w μ S`. -/
theorem barycenterObj_klDiv_rklBaryGaussian_ne_top {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef) :
    barycenterObj klDiv (fun k ↦ multivariateGaussian (μ k) (S k)) w
      (rklBaryGaussian w μ S) ≠ ⊤ := by
  rw [barycenterObj_apply, rklBaryGaussian_def]
  exact (ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (klDiv_multivariateGaussian_ne_top (posDef_rklBaryCov hw hS) (hS k)).lt_top).ne

/-- Weighted reverse-KL Pythagorean identity on the space of all Borel probability measures. -/
theorem barycenterObj_klDiv_multivariateGaussian_eq_add {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef)
    (q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q] :
    barycenterObj klDiv (fun k ↦ multivariateGaussian (μ k) (S k)) w q =
      klDiv q (rklBaryGaussian w μ S) +
        barycenterObj klDiv (fun k ↦ multivariateGaussian (μ k) (S k)) w
          (rklBaryGaussian w μ S) := by
  obtain ⟨hw0, hw1⟩ := isSimplexWeights_iff.mp hw
  set mStar := rklBaryMean w μ S
  set SStar := rklBaryCov w S
  have hSStar : SStar.PosDef := posDef_rklBaryCov hw hS
  set pStar := multivariateGaussian mStar SStar
  rw [rklBaryGaussian_def]
  change barycenterObj klDiv _ w q = klDiv q pStar + barycenterObj klDiv _ w pStar
  set p : κ → Measure (EuclideanSpace ℝ ι) := fun k ↦ multivariateGaussian (μ k) (S k)
  set C := ∑ k, w k * (2⁻¹ * (Real.log ((S k).det / SStar.det) +
    ⟪mStar - μ k, (S k)⁻¹.toEuclideanLin (mStar - μ k)⟫))
  have hpStar_vol := multivariateGaussian_absolutelyContinuous_volume mStar hSStar
  have hllr_vol : (fun x ↦ ∑ k, w k * llr pStar (p k) x) =ᵐ[volume] fun _ ↦ C := by
    filter_upwards [eventually_all.mpr fun k ↦
      llr_multivariateGaussian_ae_volume mStar (μ k) hSStar (hS k)] with x hx
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [hx k]]
    exact rkl_weighted_quadratic_const hw μ hS x
  have hint_llr_pStar : ∀ (hqv : q ≪ volume) (hq2 : MemLp id 2 q) (k : κ),
      Integrable (llr pStar (p k)) q := fun hqv hq2 k ↦
    (integrable_congr (hqv.ae_le
      (llr_multivariateGaussian_ae_volume mStar (μ k) hSStar (hS k)))).mpr
      ((((integrable_const _).sub
        (integrable_inner_toEuclideanLin_sub_of_memLp_two hq2 SStar⁻¹ mStar)).add
        (integrable_inner_toEuclideanLin_sub_of_memLp_two hq2 (S k)⁻¹ (μ k))).const_mul _)
  by_cases hfin : klDiv q pStar = ⊤
  · rw [hfin, top_add, barycenterObj_apply]
    by_contra hsum_ne
    obtain ⟨k₀, hk₀⟩ := hw.exists_pos
    have hterm_lt : ENNReal.ofReal (w k₀) * klDiv q (p k₀) < ⊤ :=
      lt_of_le_of_lt (Finset.single_le_sum (f := fun k ↦ ENNReal.ofReal (w k) * klDiv q (p k))
        (fun _ _ ↦ zero_le) (Finset.mem_univ k₀)) (lt_top_iff_ne_top.mpr hsum_ne)
    have hk₀_fin : klDiv q (p k₀) ≠ ⊤ := fun htop ↦ by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk₀).ne'] at hterm_lt
      exact lt_irrefl ⊤ hterm_lt
    obtain ⟨hqp₀, hint_qp₀⟩ := klDiv_ne_top_iff.mp hk₀_fin
    have hqpStar : q ≪ pStar := hqp₀.trans
      (multivariateGaussian_absolutelyContinuous_multivariateGaussian (μ k₀) mStar (hS k₀) hSStar)
    have hllr_p_q := hint_llr_pStar (hqpStar.trans hpStar_vol)
      (memLp_two_of_klDiv_multivariateGaussian_ne_top hk₀_fin) k₀
    exact (klDiv_ne_top hqpStar ((integrable_add_iff_integrable_left' hllr_p_q).mp
      ((integrable_congr (TauCeti.llr_add_llr hqpStar hqp₀)).mpr hint_qp₀))) hfin
  · obtain ⟨hqpStar, hint_qStar⟩ := klDiv_ne_top_iff.mp hfin
    have hpStar_pk : ∀ k, pStar ≪ p k := fun k ↦
      multivariateGaussian_absolutelyContinuous_multivariateGaussian mStar (μ k) hSStar (hS k)
    have hq_pk : ∀ k, q ≪ p k := fun k ↦ hqpStar.trans (hpStar_pk k)
    have hint_pStar_q : ∀ k, Integrable (llr pStar (p k)) q :=
      hint_llr_pStar (hqpStar.trans hpStar_vol)
        (memLp_two_of_klDiv_multivariateGaussian_ne_top hfin)
    have hint_q_pk : ∀ k, Integrable (llr q (p k)) q := fun k ↦
      (integrable_congr (TauCeti.llr_add_llr hqpStar (hq_pk k))).mp
        (hint_qStar.add (hint_pStar_q k))
    have htoReal_q : ∀ k, (klDiv q (p k)).toReal =
        (klDiv q pStar).toReal + ∫ x, llr pStar (p k) x ∂q := fun k ↦ by
      rw [toReal_klDiv_of_measure_eq (hq_pk k) (by simp),
        toReal_klDiv_of_measure_eq hqpStar (by simp),
        ← integral_congr_ae (TauCeti.llr_add_llr hqpStar (hq_pk k)),
        Pi.add_def, integral_add hint_qStar (hint_pStar_q k)]
    have hsum_int : ∀ (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν],
        ν ≪ volume → (∀ k, Integrable (llr pStar (p k)) ν) →
        ∑ k, w k * ∫ x, llr pStar (p k) x ∂ν = C := fun ν _ hνv hint ↦ by
      calc ∑ k, w k * ∫ x, llr pStar (p k) x ∂ν
          = ∫ x, (∑ k, w k * llr pStar (p k) x) ∂ν := by
            rw [integral_finsetSum _ fun k _ ↦ (hint k).const_mul _]
            exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
        _ = ∫ _, C ∂ν := integral_congr_ae (hνv.ae_le hllr_vol)
        _ = C := by rw [integral_const, probReal_univ, one_smul]
    have hsum_pStar : ∑ k, w k * (klDiv pStar (p k)).toReal = C := by
      rw [Finset.sum_congr rfl fun k _ ↦ by
        rw [toReal_klDiv_of_measure_eq (hpStar_pk k) (by simp)]]
      exact hsum_int pStar hpStar_vol fun k ↦
        integrable_llr_multivariateGaussian mStar (μ k) hSStar (hS k)
    have hreal_eq : ∑ k, w k * (klDiv q (p k)).toReal =
        (klDiv q pStar).toReal + ∑ k, w k * (klDiv pStar (p k)).toReal := by
      simp_rw [htoReal_q, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul,
        hsum_int q (hqpStar.trans hpStar_vol) hint_pStar_q, hsum_pStar]
    have hofReal : ∀ r : Measure (EuclideanSpace ℝ ι), (∀ k, klDiv r (p k) ≠ ⊤) →
        barycenterObj klDiv p w r = ENNReal.ofReal (∑ k, w k * (klDiv r (p k)).toReal) :=
      fun r hr ↦ by
        rw [barycenterObj_apply,
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hw0 k) ENNReal.toReal_nonneg]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [ENNReal.ofReal_mul (hw0 k), ENNReal.ofReal_toReal (hr k)]
    rw [hofReal q fun k ↦ klDiv_ne_top (hq_pk k) (hint_q_pk k),
      hofReal pStar fun k ↦ klDiv_multivariateGaussian_ne_top hSStar (hS k),
      hreal_eq, ENNReal.ofReal_add ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw0 k) ENNReal.toReal_nonneg),
      ENNReal.ofReal_toReal hfin]

/-- `rklBaryGaussian w μ S` is a reverse-KL barycenter on `{q | IsProbabilityMeasure q}`. -/
theorem isDBarycenter_rklBaryGaussian_prob {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef) :
    IsDBarycenter klDiv {q : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure q}
      (fun k ↦ multivariateGaussian (μ k) (S k)) w (rklBaryGaussian w μ S) := by
  rw [isDBarycenter_iff]
  refine ⟨by rw [rklBaryGaussian_def]; exact inferInstance, fun q hq ↦ ?_⟩
  let _ : IsProbabilityMeasure q := hq
  rw [barycenterObj_klDiv_multivariateGaussian_eq_add hw μ hS q]
  exact le_add_self

/-- Global uniqueness of the reverse-KL barycenter on `{q | IsProbabilityMeasure q}`. -/
theorem isDBarycenter_rklBaryGaussian_prob_iff {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef)
    {q : Measure (EuclideanSpace ℝ ι)} :
    IsDBarycenter klDiv {q' : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure q'}
        (fun k ↦ multivariateGaussian (μ k) (S k)) w q ↔
      q = rklBaryGaussian w μ S := by
  refine ⟨fun h ↦ ?_, fun hq ↦ hq ▸ isDBarycenter_rklBaryGaussian_prob hw μ hS⟩
  rw [isDBarycenter_iff] at h
  let _ : IsProbabilityMeasure q := h.1
  let _ : IsProbabilityMeasure (rklBaryGaussian w μ S) := by
    rw [rklBaryGaussian_def]; infer_instance
  have hle := h.2 (rklBaryGaussian w μ S) ‹_›
  rw [barycenterObj_klDiv_multivariateGaussian_eq_add hw μ hS q] at hle
  have hfin := barycenterObj_klDiv_rklBaryGaussian_ne_top hw μ hS
  nth_rw 2 [← zero_add
    (barycenterObj klDiv (fun k ↦ multivariateGaussian (μ k) (S k)) w
      (rklBaryGaussian w μ S))] at hle
  exact klDiv_eq_zero_iff.mp (nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right hfin).mp hle))

/-- Uniqueness of the reverse-KL barycenter over `meanFieldFamily ι`. -/
theorem isDBarycenter_rklBaryGaussian_meanFieldFamily_iff {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) {σ : κ → ι → ℝ} (hσ : ∀ k i, 0 < σ k i)
    {q : Measure (EuclideanSpace ℝ ι)} :
    IsDBarycenter klDiv (meanFieldFamily ι) (fun k ↦ meanFieldGaussian (μ k) (σ k)) w q ↔
      q = rklBaryGaussian w μ (fun k ↦ meanFieldCov (σ k)) := by
  have hp_eq : (fun k ↦ meanFieldGaussian (μ k) (σ k)) =
      fun k ↦ multivariateGaussian (μ k) (meanFieldCov (σ k)) :=
    funext fun k ↦ meanFieldGaussian_def (μ k) (σ k)
  rw [hp_eq]
  exact isDBarycenter_subset_iff
    (fun P hP ↦ by rcases mem_meanFieldFamily_iff.mp hP with ⟨m', σ', _, rfl⟩; infer_instance)
    (rklBaryGaussian_mem_meanFieldFamily hw μ hσ)
    (fun r ↦ isDBarycenter_rklBaryGaussian_prob_iff hw μ
      (fun k ↦ posDef_meanFieldCov fun i ↦ (hσ k i).ne'))

end ReverseKLBarycenter

/-! ### 2. Reverse KL personalization and deterministic limit -/

section ReverseKLPersonalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma meanField_subset_prob :
    meanFieldFamily ι ⊆ {q : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure q} :=
  fun _ hP ↦ by rcases mem_meanFieldFamily_iff.mp hP with ⟨m', σ', _, rfl⟩; infer_instance

/-- Closed-form personalized multivariate Gaussian posterior interpolating between global
posterior `(μ_g, S_g)` and local posterior `(μ_k, S_k)` at Lagrange multiplier `lam`. -/
@[nolint defsWithUnderscore]
def rklPersonalizeGaussian (lam : ℝ) (μ_g μ_k : EuclideanSpace ℝ ι) (S_g S_k : Matrix ι ι ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  rklBaryGaussian ![globalWeight lam, localWeight lam] ![μ_g, μ_k] ![S_g, S_k]

/-- Defining equation for `rklPersonalizeGaussian`. -/
theorem rklPersonalizeGaussian_def (lam : ℝ) (μ_g μ_k : EuclideanSpace ℝ ι)
    (S_g S_k : Matrix ι ι ℝ) :
    rklPersonalizeGaussian lam μ_g μ_k S_g S_k =
      rklBaryGaussian ![globalWeight lam, localWeight lam] ![μ_g, μ_k] ![S_g, S_k] := by rfl

/-- At `lam = 0`, `rklPersonalizeGaussian` recovers `multivariateGaussian μ_g S_g`. -/
theorem rklPersonalizeGaussian_zero (μ_g μ_k : EuclideanSpace ℝ ι) {S_g : Matrix ι ι ℝ}
    (hS_g : S_g.PosDef) (S_k : Matrix ι ι ℝ) :
    rklPersonalizeGaussian 0 μ_g μ_k S_g S_k = multivariateGaussian μ_g S_g := by
  have hunit : IsUnit S_g.det := isUnit_iff_ne_zero.mpr hS_g.det_pos.ne'
  have hprec : rklBaryPrecision ![globalWeight 0, localWeight 0] ![S_g, S_k] = S_g⁻¹ := by
    rw [rklBaryPrecision_def, Fin.sum_univ_two]; simp [globalWeight_apply, localWeight_apply]
  have hcov : rklBaryCov ![globalWeight 0, localWeight 0] ![S_g, S_k] = S_g := by
    rw [rklBaryCov_def, ← rklBaryPrecision_def, hprec, Matrix.nonsing_inv_nonsing_inv S_g hunit]
  have hmean : rklBaryMean ![globalWeight 0, localWeight 0] ![μ_g, μ_k] ![S_g, S_k] = μ_g := by
    rw [rklBaryMean_def, hcov, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      globalWeight_apply, localWeight_apply, zero_add, inv_one, zero_div, one_smul, zero_smul,
      add_zero]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv S_g hunit,
      Matrix.toLpLin_one, LinearMap.id_apply]
  rw [rklPersonalizeGaussian_def, rklBaryGaussian_def, hcov, hmean]

/-- Membership of `rklPersonalizeGaussian` in `meanFieldFamily ι` for diagonal inputs. -/
theorem rklPersonalizeGaussian_mem_meanFieldFamily {lam : ℝ} (hlam : 0 ≤ lam)
    (μ_g μ_k : EuclideanSpace ℝ ι) {σ_g σ_k : ι → ℝ}
    (hσ_g : ∀ i, 0 < σ_g i) (hσ_k : ∀ i, 0 < σ_k i) :
    rklPersonalizeGaussian lam μ_g μ_k (meanFieldCov σ_g) (meanFieldCov σ_k) ∈
      meanFieldFamily ι := by
  have hmat : ![meanFieldCov σ_g, meanFieldCov σ_k] = fun j ↦ meanFieldCov (![σ_g, σ_k] j) := by
    ext j; fin_cases j <;> rfl
  rw [rklPersonalizeGaussian_def, hmat]
  exact rklBaryGaussian_mem_meanFieldFamily (isSimplexWeights_twoPointWeights hlam) ![μ_g, μ_k]
    fun j i ↦ by fin_cases j; exacts [hσ_g i, hσ_k i]

/-- Unique two-point reverse-KL barycenter characterization on `{q | IsProbabilityMeasure q}`. -/
theorem isTwoPointBarycenter_rklPersonalizeGaussian_prob_iff {lam : ℝ} (hlam : 0 ≤ lam)
    (μ_g μ_k : EuclideanSpace ℝ ι) {S_g S_k : Matrix ι ι ℝ} (hS_g : S_g.PosDef)
    (hS_k : S_k.PosDef) {q : Measure (EuclideanSpace ℝ ι)} :
    IsTwoPointBarycenter klDiv {q' : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure q'}
        (multivariateGaussian μ_g S_g) (multivariateGaussian μ_k S_k)
        (globalWeight lam) (localWeight lam) q ↔
      q = rklPersonalizeGaussian lam μ_g μ_k S_g S_k := by
  have hp : ![multivariateGaussian μ_g S_g, multivariateGaussian μ_k S_k] =
      fun j ↦ multivariateGaussian (![μ_g, μ_k] j) (![S_g, S_k] j) := by
    ext j : 1; fin_cases j <;> rfl
  rw [isTwoPointBarycenter_def, hp, rklPersonalizeGaussian_def]
  exact isDBarycenter_rklBaryGaussian_prob_iff (isSimplexWeights_twoPointWeights hlam)
    ![μ_g, μ_k] fun j ↦ by fin_cases j; exacts [hS_g, hS_k]

/-- Unique two-point reverse-KL barycenter characterization on `meanFieldFamily ι`. -/
theorem isTwoPointBarycenter_rklPersonalizeGaussian_meanFieldFamily_iff {lam : ℝ} (hlam : 0 ≤ lam)
    (μ_g μ_k : EuclideanSpace ℝ ι) {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i)
    (hσ_k : ∀ i, 0 < σ_k i) {q : Measure (EuclideanSpace ℝ ι)} :
    IsTwoPointBarycenter klDiv (meanFieldFamily ι)
        (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k)
        (globalWeight lam) (localWeight lam) q ↔
      q = rklPersonalizeGaussian lam μ_g μ_k (meanFieldCov σ_g) (meanFieldCov σ_k) := by
  rw [isTwoPointBarycenter_def, meanFieldGaussian_def, meanFieldGaussian_def]
  exact isDBarycenter_subset_iff meanField_subset_prob
    (rklPersonalizeGaussian_mem_meanFieldFamily hlam μ_g μ_k hσ_g hσ_k)
    (fun r ↦ by
      rw [← isTwoPointBarycenter_def]
      exact isTwoPointBarycenter_rklPersonalizeGaussian_prob_iff hlam μ_g μ_k
        (posDef_meanFieldCov fun i ↦ (hσ_g i).ne') (posDef_meanFieldCov fun i ↦ (hσ_k i).ne'))

/-- Unique constrained reverse-KL projection optimality of `rklPersonalizeGaussian` on
`{q | IsProbabilityMeasure q}` at its induced radius. -/
theorem isProjectionSolution_rklPersonalizeGaussian_prob_iff {lam : ℝ} (hlam : 0 ≤ lam)
    (μ_g μ_k : EuclideanSpace ℝ ι) {S_g S_k : Matrix ι ι ℝ} (hS_g : S_g.PosDef)
    (hS_k : S_k.PosDef) {q : Measure (EuclideanSpace ℝ ι)} :
    IsProjectionSolution klDiv {q' : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure q'}
        (multivariateGaussian μ_g S_g) (multivariateGaussian μ_k S_k)
        (klDiv (rklPersonalizeGaussian lam μ_g μ_k S_g S_k)
          (multivariateGaussian μ_k S_k)).toReal q ↔
      q = rklPersonalizeGaussian lam μ_g μ_k S_g S_k := by
  set pStar := rklPersonalizeGaussian lam μ_g μ_k S_g S_k
  set p_g := multivariateGaussian μ_g S_g
  set p_k := multivariateGaussian μ_k S_k
  have hw := isSimplexWeights_twoPointWeights hlam
  have hS : ∀ j : Fin 2, (![S_g, S_k] j).PosDef := fun j ↦ by fin_cases j; exacts [hS_g, hS_k]
  have hSStar := posDef_rklBaryCov hw hS
  have hpStar_eq : pStar = multivariateGaussian
      (rklBaryMean ![globalWeight lam, localWeight lam] ![μ_g, μ_k] ![S_g, S_k])
      (rklBaryCov ![globalWeight lam, localWeight lam] ![S_g, S_k]) := by
    rw [show pStar = _ from rklPersonalizeGaussian_def _ _ _ _ _, rklBaryGaussian_def]
  let _ : IsProbabilityMeasure pStar := by rw [hpStar_eq]; infer_instance
  have hfin_g : klDiv pStar p_g ≠ ⊤ := hpStar_eq ▸ klDiv_multivariateGaussian_ne_top hSStar hS_g
  have hfin_k : klDiv pStar p_k ≠ ⊤ := hpStar_eq ▸ klDiv_multivariateGaussian_ne_top hSStar hS_k
  have hrad := ENNReal.ofReal_toReal hfin_k
  have hstep : ∀ (r : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure r],
      klDiv r p_k ≤ klDiv pStar p_k →
      klDiv pStar p_g ≤ klDiv r p_g ∧ (klDiv r p_g ≤ klDiv pStar p_g → r = pStar) :=
    fun r _ hr_rad ↦ by
      have hpyth := barycenterObj_klDiv_multivariateGaussian_eq_add hw ![μ_g, μ_k] hS r
      rw [barycenterObj_apply, barycenterObj_apply, Fin.sum_univ_two, Fin.sum_univ_two,
        ← rklPersonalizeGaussian_def] at hpyth
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hpyth
      change ENNReal.ofReal (globalWeight lam) * klDiv r p_g +
          ENNReal.ofReal (localWeight lam) * klDiv r p_k =
        klDiv r pStar + (ENNReal.ofReal (globalWeight lam) * klDiv pStar p_g +
          ENNReal.ofReal (localWeight lam) * klDiv pStar p_k) at hpyth
      have hwg_pos := ENNReal.ofReal_pos.mpr (globalWeight_pos hlam)
      have hwk_fin : ENNReal.ofReal (localWeight lam) * klDiv pStar p_k ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_k
      have hwg_fin : ENNReal.ofReal (globalWeight lam) * klDiv pStar p_g ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_g
      have hcore := (ENNReal.add_le_add_iff_right hwk_fin).mp
        (show (klDiv r pStar + ENNReal.ofReal (globalWeight lam) * klDiv pStar p_g) +
            ENNReal.ofReal (localWeight lam) * klDiv pStar p_k ≤
          ENNReal.ofReal (globalWeight lam) * klDiv r p_g +
            ENNReal.ofReal (localWeight lam) * klDiv pStar p_k by rw [add_assoc, ← hpyth]; gcongr)
      refine ⟨(ENNReal.mul_le_mul_iff_right hwg_pos.ne' ENNReal.ofReal_ne_top).mp
        (le_add_self.trans hcore), fun hle ↦ ?_⟩
      have hkl0 : klDiv r pStar + ENNReal.ofReal (globalWeight lam) * klDiv pStar p_g ≤
          0 + ENNReal.ofReal (globalWeight lam) * klDiv pStar p_g := by
        rw [zero_add]; exact hcore.trans (by gcongr)
      exact klDiv_eq_zero_iff.mp
        (nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right hwg_fin).mp hkl0))
  refine ⟨fun h ↦ ?_, fun hq ↦ ?_⟩
  · rw [isProjectionSolution_iff, mem_localSphere_iff] at h
    let _ : IsProbabilityMeasure q := h.1.1
    exact (hstep q (hrad ▸ h.1.2)).2 (h.2 pStar (mem_localSphere_iff.mpr ⟨‹_›, by rw [hrad]⟩))
  · subst hq; rw [isProjectionSolution_iff]
    refine ⟨mem_localSphere_iff.mpr ⟨‹_›, by rw [hrad]⟩, fun q' hq' ↦ ?_⟩
    rw [mem_localSphere_iff] at hq'
    let _ : IsProbabilityMeasure q' := hq'.1
    exact (hstep q' (hrad ▸ hq'.2)).1

/-- Unique constrained reverse-KL projection optimality of `rklPersonalizeGaussian` on
`meanFieldFamily ι` at its induced radius. -/
theorem isProjectionSolution_rklPersonalizeGaussian_meanFieldFamily_iff {lam : ℝ}
    (hlam : 0 ≤ lam) (μ_g μ_k : EuclideanSpace ℝ ι) {σ_g σ_k : ι → ℝ}
    (hσ_g : ∀ i, 0 < σ_g i) (hσ_k : ∀ i, 0 < σ_k i) {q : Measure (EuclideanSpace ℝ ι)} :
    IsProjectionSolution klDiv (meanFieldFamily ι)
        (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k)
        (klDiv (rklPersonalizeGaussian lam μ_g μ_k (meanFieldCov σ_g) (meanFieldCov σ_k))
          (meanFieldGaussian μ_k σ_k)).toReal q ↔
      q = rklPersonalizeGaussian lam μ_g μ_k (meanFieldCov σ_g) (meanFieldCov σ_k) := by
  rw [meanFieldGaussian_def μ_g σ_g, meanFieldGaussian_def μ_k σ_k]
  exact isProjectionSolution_subset_iff meanField_subset_prob
    (rklPersonalizeGaussian_mem_meanFieldFamily hlam μ_g μ_k hσ_g hσ_k)
    (fun r ↦ isProjectionSolution_rklPersonalizeGaussian_prob_iff hlam μ_g μ_k
      (posDef_meanFieldCov fun i ↦ (hσ_g i).ne') (posDef_meanFieldCov fun i ↦ (hσ_k i).ne'))

private def rklRadiusCoord (μ_g μ_k : EuclideanSpace ℝ ι) (σ_g σ_k : ι → ℝ)
    (i : ι) (lam : ℝ) : ℝ :=
  let τ_g := ((σ_g i) ^ 2)⁻¹
  let τ_k := ((σ_k i) ^ 2)⁻¹
  let v := (lam + 1) / (τ_g + lam * τ_k)
  Real.log ((σ_k i) ^ 2 / v) - 1 + τ_k * v +
    τ_k * (μ_k i - (τ_g * μ_g i + lam * τ_k * μ_k i) / (τ_g + lam * τ_k)) ^ 2

private lemma toReal_klDiv_rklPersonalizeGaussian_meanField_eq {lam : ℝ} (hlam : 0 ≤ lam)
    (μ_g μ_k : EuclideanSpace ℝ ι) {σ_g σ_k : ι → ℝ}
    (hσ_g : ∀ i, 0 < σ_g i) (hσ_k : ∀ i, 0 < σ_k i) :
    (klDiv (rklPersonalizeGaussian lam μ_g μ_k (meanFieldCov σ_g) (meanFieldCov σ_k))
      (meanFieldGaussian μ_k σ_k)).toReal =
      2⁻¹ * ∑ i, rklRadiusCoord μ_g μ_k σ_g σ_k i lam := by
  set τ_g : ι → ℝ := fun i ↦ ((σ_g i) ^ 2)⁻¹
  set τ_k : ι → ℝ := fun i ↦ ((σ_k i) ^ 2)⁻¹
  set v : ι → ℝ := fun i ↦ (lam + 1) / (τ_g i + lam * τ_k i)
  have hden : ∀ i, 0 < τ_g i + lam * τ_k i := fun i ↦
    add_pos_of_pos_of_nonneg (inv_pos.mpr (sq_pos_of_pos (hσ_g i)))
      (mul_nonneg hlam (inv_nonneg.mpr (sq_nonneg _)))
  have hv_pos : ∀ i, 0 < v i := fun i ↦ div_pos (by linarith) (hden i)
  have hlam1 : lam + 1 ≠ 0 := by linarith
  have hw := isSimplexWeights_twoPointWeights hlam
  have hmat : ![meanFieldCov σ_g, meanFieldCov σ_k] = fun j ↦ meanFieldCov (![σ_g, σ_k] j) := by
    ext j; fin_cases j <;> rfl
  have hcov_eq : rklBaryCov ![globalWeight lam, localWeight lam]
      ![meanFieldCov σ_g, meanFieldCov σ_k] = Matrix.diagonal v := by
    rw [hmat, rklBaryCov_meanFieldCov hw fun j i ↦ by
      fin_cases j; exacts [(hσ_g i).ne', (hσ_k i).ne'], meanFieldCov_def]
    ext i j; by_cases hij : i = j
    · subst hij
      have hp : (∑ l : Fin 2, ![globalWeight lam, localWeight lam] l *
          ((![σ_g, σ_k] l i) ^ 2)⁻¹)⁻¹ = v i := by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          globalWeight_apply, localWeight_apply, τ_g, τ_k, v]
        field_simp [hlam1, (hden i).ne']
      simp only [Matrix.diagonal_apply_eq, rklBaryStd_apply, hp, Real.sq_sqrt (hv_pos i).le]
    · simp [hij]
  set mStar := rklBaryMean ![globalWeight lam, localWeight lam] ![μ_g, μ_k]
    ![meanFieldCov σ_g, meanFieldCov σ_k]
  have hmul : ∀ (d : ι → ℝ) (u : EuclideanSpace ℝ ι) (i : ι),
      ((Matrix.diagonal d).toEuclideanLin u) i = d i * u i := fun d u i ↦ by
    rw [show ((Matrix.diagonal d).toEuclideanLin u).ofLp = (Matrix.diagonal d).mulVec u.ofLp by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin 2 2 (Matrix.diagonal d) u,
      Matrix.mulVec_diagonal]
  have hinv_g : (meanFieldCov σ_g)⁻¹ = Matrix.diagonal τ_g := by
    rw [meanFieldCov_def]; exact inv_diagonal_eq fun l ↦ (sq_pos_of_pos (hσ_g l)).ne'
  have hinv_k : (meanFieldCov σ_k)⁻¹ = Matrix.diagonal τ_k := by
    rw [meanFieldCov_def]; exact inv_diagonal_eq fun l ↦ (sq_pos_of_pos (hσ_k l)).ne'
  have hm_coord : ∀ i, mStar i = (τ_g i * μ_g i + lam * τ_k i * μ_k i) /
      (τ_g i + lam * τ_k i) := fun i ↦ by
    rw [show mStar = _ from rklBaryMean_def _ _ _, hcov_eq, hmul, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hinv_g, hinv_k, globalWeight_apply, localWeight_apply]
    change v i * ((lam + 1)⁻¹ * ((Matrix.diagonal τ_g).toEuclideanLin μ_g) i +
      lam / (lam + 1) * ((Matrix.diagonal τ_k).toEuclideanLin μ_k) i) = _
    rw [hmul, hmul]; dsimp [v]; field_simp [hlam1, (hden i).ne']
  rw [rklPersonalizeGaussian_def, rklBaryGaussian_def, hcov_eq, meanFieldGaussian_def,
    toReal_klDiv_multivariateGaussian mStar μ_k (Matrix.PosDef.diagonal hv_pos)
      (posDef_meanFieldCov fun i ↦ (hσ_k i).ne')]
  have hlog : Real.log ((meanFieldCov σ_k).det / (Matrix.diagonal v).det) =
      ∑ i, Real.log ((σ_k i) ^ 2 / v i) := by
    rw [meanFieldCov_def, Matrix.det_diagonal, Matrix.det_diagonal, ← Finset.prod_div_distrib,
      Real.log_prod fun i _ ↦ (div_pos (sq_pos_of_pos (hσ_k i)) (hv_pos i)).ne']
  have htrace : ((meanFieldCov σ_k)⁻¹ * Matrix.diagonal v).trace = ∑ i, τ_k i * v i := by
    rw [hinv_k, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hquad : ⟪μ_k - mStar, (meanFieldCov σ_k)⁻¹.toEuclideanLin (μ_k - mStar)⟫ =
      ∑ i, τ_k i * (μ_k i - mStar i) ^ 2 := by
    rw [hinv_k]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((Matrix.diagonal τ_k).toEuclideanLin (μ_k - mStar)) i * (μ_k - mStar) i = _
    rw [hmul, PiLp.sub_apply]; ring
  rw [hlog, show (Fintype.card ι : ℝ) = ∑ _ : ι, (1 : ℝ) by simp, htrace, hquad]
  congr 1; simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hm_coord i]; rfl

/-- Continuity on `[0, ∞)` of the reverse-KL local divergence radius. -/
theorem continuousOn_toReal_klDiv_rklPersonalizeGaussian (μ_g μ_k : EuclideanSpace ℝ ι)
    {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i) (hσ_k : ∀ i, 0 < σ_k i) :
    ContinuousOn (fun lam ↦
      (klDiv (rklPersonalizeGaussian lam μ_g μ_k (meanFieldCov σ_g) (meanFieldCov σ_k))
        (meanFieldGaussian μ_k σ_k)).toReal) (Ici 0) := by
  refine (ContinuousOn.const_mul ?_ 2⁻¹).congr fun lam hlam ↦
    toReal_klDiv_rklPersonalizeGaussian_meanField_eq hlam μ_g μ_k hσ_g hσ_k
  have hsum := Finset.sum_induction (s := Finset.univ) (fun i ↦ rklRadiusCoord μ_g μ_k σ_g σ_k i)
      (fun g ↦ ContinuousOn g (Ici 0)) (fun _ _ ↦ ContinuousOn.add) continuousOn_const fun i _ ↦ by
    have hden : ∀ x ∈ Ici (0 : ℝ), ((σ_g i) ^ 2)⁻¹ + x * ((σ_k i) ^ 2)⁻¹ ≠ 0 := fun x hx ↦
      (add_pos_of_pos_of_nonneg (inv_pos.mpr (sq_pos_of_pos (hσ_g i)))
        (mul_nonneg hx (inv_nonneg.mpr (sq_nonneg _)))).ne'
    have hv_cont : ContinuousOn (fun x ↦ (x + 1) / (((σ_g i) ^ 2)⁻¹ + x * ((σ_k i) ^ 2)⁻¹))
        (Ici 0) :=
      (continuousOn_id.add continuousOn_const).div
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) hden
    have hv_ne : ∀ x ∈ Ici (0 : ℝ),
        (x + 1) / (((σ_g i) ^ 2)⁻¹ + x * ((σ_k i) ^ 2)⁻¹) ≠ 0 := fun x hx ↦
      div_ne_zero (by have : 0 ≤ x := hx; linarith) (hden x hx)
    have hlog : ContinuousOn (fun x ↦
        Real.log ((σ_k i) ^ 2 / ((x + 1) / (((σ_g i) ^ 2)⁻¹ + x * ((σ_k i) ^ 2)⁻¹))))
        (Ici 0) :=
      (continuousOn_const.div hv_cont hv_ne).log fun x hx ↦
        div_ne_zero (sq_pos_of_pos (hσ_k i)).ne' (hv_ne x hx)
    have hm : ContinuousOn (fun x ↦
        (((σ_g i) ^ 2)⁻¹ * μ_g i + x * ((σ_k i) ^ 2)⁻¹ * μ_k i) /
          (((σ_g i) ^ 2)⁻¹ + x * ((σ_k i) ^ 2)⁻¹)) (Ici 0) :=
      (continuousOn_const.add ((continuousOn_id.mul continuousOn_const).mul
        continuousOn_const)).div
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) hden
    exact ((hlog.sub continuousOn_const).add (continuousOn_const.mul hv_cont)).add
      (continuousOn_const.mul ((continuousOn_const.sub hm).pow 2))
  exact hsum.congr fun x _ ↦ (Finset.sum_apply x Finset.univ _).symm

/-- Vanishing of the reverse-KL personalization radius as `lam → ∞`. -/
theorem tendsto_toReal_klDiv_rklPersonalizeGaussian_atTop (μ_g μ_k : EuclideanSpace ℝ ι)
    {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i) (hσ_k : ∀ i, 0 < σ_k i) :
    Tendsto (fun lam ↦
      (klDiv (rklPersonalizeGaussian lam μ_g μ_k (meanFieldCov σ_g) (meanFieldCov σ_k))
        (meanFieldGaussian μ_k σ_k)).toReal) atTop (nhds 0) := by
  have hev : (fun lam ↦ 2⁻¹ * ∑ i, rklRadiusCoord μ_g μ_k σ_g σ_k i lam) =ᶠ[atTop] fun lam ↦
      (klDiv (rklPersonalizeGaussian lam μ_g μ_k (meanFieldCov σ_g) (meanFieldCov σ_k))
        (meanFieldGaussian μ_k σ_k)).toReal := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    exact (toReal_klDiv_rklPersonalizeGaussian_meanField_eq hlam μ_g μ_k hσ_g hσ_k).symm
  refine Tendsto.congr' hev ?_
  suffices hsum : Tendsto (fun lam ↦ ∑ i, rklRadiusCoord μ_g μ_k σ_g σ_k i lam) atTop (nhds 0) by
    simpa using hsum.const_mul 2⁻¹
  have hind := Finset.sum_induction (s := Finset.univ) (fun i ↦ rklRadiusCoord μ_g μ_k σ_g σ_k i)
      (fun g ↦ Tendsto g atTop (nhds 0))
      (fun _ _ h1 h2 ↦ by rw [Pi.add_def]; simpa using h1.add h2)
      tendsto_const_nhds fun i _ ↦ by
    set τ_g := ((σ_g i) ^ 2)⁻¹
    set τ_k := ((σ_k i) ^ 2)⁻¹
    have hτ_g : 0 ≤ τ_g := inv_nonneg.mpr (sq_nonneg _)
    have hτ_k : 0 < τ_k := inv_pos.mpr (sq_pos_of_pos (hσ_k i))
    have hinv0 : Tendsto (fun lam : ℝ ↦ lam⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have hden_ne : ∀ {lam : ℝ}, 0 < lam → τ_g * lam⁻¹ + τ_k ≠ 0 ∧ τ_g + lam * τ_k ≠ 0 :=
      fun hlam ↦ ⟨by positivity, by positivity⟩
    have hv_lim : Tendsto (fun lam : ℝ ↦ (lam + 1) / (τ_g + lam * τ_k)) atTop
        (nhds ((σ_k i) ^ 2)) := by
      have h1 : Tendsto (fun lam : ℝ ↦ (1 + lam⁻¹) / (τ_g * lam⁻¹ + τ_k)) atTop
          (nhds ((1 + 0) / (τ_g * 0 + τ_k))) :=
        (tendsto_const_nhds.add hinv0).div
          ((hinv0.const_mul τ_g).add tendsto_const_nhds) (by linarith)
      rw [show (1 + (0 : ℝ)) / (τ_g * 0 + τ_k) = (σ_k i) ^ 2 by simp [τ_k]] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      obtain ⟨hd1, hd2⟩ := hden_ne hlam
      have hne := hlam.ne'; field_simp [hne, hd1, hd2]
    have hdiff_lim : Tendsto (fun lam : ℝ ↦
        μ_k i - (τ_g * μ_g i + lam * τ_k * μ_k i) / (τ_g + lam * τ_k)) atTop (nhds 0) := by
      have h1 : Tendsto (fun lam : ℝ ↦
          τ_g * (μ_k i - μ_g i) * lam⁻¹ / (τ_g * lam⁻¹ + τ_k)) atTop
          (nhds (τ_g * (μ_k i - μ_g i) * 0 / (τ_g * 0 + τ_k))) :=
        (hinv0.const_mul _).div ((hinv0.const_mul τ_g).add tendsto_const_nhds) (by linarith)
      simp only [mul_zero, zero_add, zero_div] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      obtain ⟨hd1, hd2⟩ := hden_ne hlam
      have hne := hlam.ne'; field_simp [hne, hd1, hd2]; ring
    have hlog_lim : Tendsto (fun lam : ℝ ↦
        Real.log ((σ_k i) ^ 2 / ((lam + 1) / (τ_g + lam * τ_k)))) atTop (nhds 0) := by
      have hq := (tendsto_const_nhds (x := (σ_k i) ^ 2)).div hv_lim (sq_pos_of_pos (hσ_k i)).ne'
      rw [div_self (sq_pos_of_pos (hσ_k i)).ne'] at hq
      have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
      rw [Real.log_one] at hl
      exact hl.congr fun _ ↦ rfl
    have htr_lim : Tendsto (fun lam : ℝ ↦ τ_k * ((lam + 1) / (τ_g + lam * τ_k))) atTop
        (nhds 1) := by
      simpa [τ_k, inv_mul_cancel₀ (sq_pos_of_pos (hσ_k i)).ne'] using hv_lim.const_mul τ_k
    have htot : Tendsto (fun x ↦
        Real.log ((σ_k i) ^ 2 / ((x + 1) / (τ_g + x * τ_k))) - 1 +
          τ_k * ((x + 1) / (τ_g + x * τ_k)) +
          τ_k * (μ_k i - (τ_g * μ_g i + x * τ_k * μ_k i) / (τ_g + x * τ_k)) ^ 2)
        atTop (nhds 0) := by
      simpa using (((hlog_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).add htr_lim).add
        ((hdiff_lim.pow 2).const_mul τ_k))
    exact htot.congr fun _ ↦ rfl
  exact hind.congr fun x ↦ Finset.sum_apply x Finset.univ _

/-- Surjectivity of the reverse-KL personalization radius onto `(0, KL(p_g ‖ p_k)]`. -/
theorem exists_lam_rklPersonalizeGaussian_eq_radius (μ_g μ_k : EuclideanSpace ℝ ι)
    {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i) (hσ_k : ∀ i, 0 < σ_k i) {r_k : ℝ}
    (hr_pos : 0 < r_k)
    (hr_le : r_k ≤ (klDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k)).toReal) :
    ∃ lam ≥ 0,
      (klDiv (rklPersonalizeGaussian lam μ_g μ_k (meanFieldCov σ_g) (meanFieldCov σ_k))
        (meanFieldGaussian μ_k σ_k)).toReal = r_k := by
  set φ : ℝ → ℝ := fun lam ↦
    (klDiv (rklPersonalizeGaussian lam μ_g μ_k (meanFieldCov σ_g) (meanFieldCov σ_k))
      (meanFieldGaussian μ_k σ_k)).toReal
  have hφ0 : φ 0 = (klDiv (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k)).toReal := by
    dsimp [φ]
    rw [rklPersonalizeGaussian_zero μ_g μ_k (posDef_meanFieldCov fun i ↦ (hσ_g i).ne') _,
      ← meanFieldGaussian_def]
  have hcont := continuousOn_toReal_klDiv_rklPersonalizeGaussian μ_g μ_k hσ_g hσ_k
  have hlim := tendsto_toReal_klDiv_rklPersonalizeGaussian_atTop μ_g μ_k hσ_g hσ_k
  obtain ⟨L, hL_lt, hL_nonneg⟩ :=
    ((hlim.eventually (gt_mem_nhds hr_pos)).and (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨lam, hlam_mem, hφ_lam⟩ := intermediate_value_Icc' hL_nonneg
    (hcont.mono Icc_subset_Ici_self) ⟨hL_lt.le, hr_le.trans_eq hφ0.symm⟩
  exact ⟨lam, hlam_mem.1, hφ_lam⟩

/-- Existence and uniqueness of closed-form reverse-KL personalization for every positive radius
`r_k > 0`, solving the constrained projection problem both over all probability measures and over
`meanFieldFamily ι`. -/
theorem exists_rklPersonalizeGaussian_isProjectionSolution_of_pos (μ_g μ_k : EuclideanSpace ℝ ι)
    {σ_g σ_k : ι → ℝ} (hσ_g : ∀ i, 0 < σ_g i) (hσ_k : ∀ i, 0 < σ_k i) {r_k : ℝ}
    (hr_pos : 0 < r_k) :
    ∃ lam ≥ 0,
      (∀ q, IsProjectionSolution klDiv
          {q' : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure q'}
          (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k) r_k q ↔
        q = rklPersonalizeGaussian lam μ_g μ_k (meanFieldCov σ_g) (meanFieldCov σ_k)) ∧
      (∀ q, IsProjectionSolution klDiv (meanFieldFamily ι)
          (meanFieldGaussian μ_g σ_g) (meanFieldGaussian μ_k σ_k) r_k q ↔
        q = rklPersonalizeGaussian lam μ_g μ_k (meanFieldCov σ_g) (meanFieldCov σ_k)) := by
  set p_g := meanFieldGaussian μ_g σ_g
  set p_k := meanFieldGaussian μ_k σ_k
  have hS_g := posDef_meanFieldCov fun i ↦ (hσ_g i).ne'
  have hS_k := posDef_meanFieldCov fun i ↦ (hσ_k i).ne'
  by_cases hr_le : r_k ≤ (klDiv p_g p_k).toReal
  · obtain ⟨lam, hlam, hrad⟩ :=
      exists_lam_rklPersonalizeGaussian_eq_radius μ_g μ_k hσ_g hσ_k hr_pos hr_le
    refine ⟨lam, hlam, fun q ↦ ?_, fun q ↦ ?_⟩
    · rw [← hrad]
      simpa [p_g, p_k, meanFieldGaussian_def] using
        isProjectionSolution_rklPersonalizeGaussian_prob_iff hlam μ_g μ_k hS_g hS_k (q := q)
    · rw [← hrad]
      exact isProjectionSolution_rklPersonalizeGaussian_meanFieldFamily_iff hlam μ_g μ_k
        hσ_g hσ_k (q := q)
  · push Not at hr_le
    have hp0 : rklPersonalizeGaussian 0 μ_g μ_k (meanFieldCov σ_g) (meanFieldCov σ_k) = p_g := by
      rw [rklPersonalizeGaussian_zero μ_g μ_k hS_g, ← meanFieldGaussian_def]
    have hfin : klDiv p_g p_k ≠ ⊤ := by
      rw [show p_g = _ from meanFieldGaussian_def _ _,
        show p_k = _ from meanFieldGaussian_def _ _]
      exact klDiv_multivariateGaussian_ne_top hS_g hS_k
    have hfeas : klDiv p_g p_k ≤ ENNReal.ofReal r_k :=
      ENNReal.ofReal_toReal hfin ▸ ENNReal.ofReal_le_ofReal hr_le.le
    have hprob : ∀ q, IsProjectionSolution klDiv
        {q' : Measure (EuclideanSpace ℝ ι) | IsProbabilityMeasure q'} p_g p_k r_k q ↔ q = p_g :=
      fun q ↦ ⟨fun h ↦ by
          rw [isProjectionSolution_iff, mem_localSphere_iff] at h
          let _ : IsProbabilityMeasure q := h.1.1
          have hle := h.2 p_g (mem_localSphere_iff.mpr ⟨inferInstance, hfeas⟩)
          rw [klDiv_self] at hle; exact klDiv_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hle),
        fun hq ↦ by
          subst hq
          exact isProjectionSolution_iff.mpr ⟨mem_localSphere_iff.mpr ⟨inferInstance, hfeas⟩,
            fun _ _ ↦ by rw [klDiv_self]; exact zero_le⟩⟩
    exact ⟨0, le_rfl, fun q ↦ by rw [hp0]; exact hprob q, fun q ↦ by
      rw [hp0]; exact isProjectionSolution_subset_iff meanField_subset_prob
        (meanFieldGaussian_mem_meanFieldFamily μ_g hσ_g) hprob⟩

end ReverseKLPersonalization

/-! #### Deterministic isotropic limit of Reverse KL aggregation -/

section DeterministicLimit

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

private lemma inv_smul_one_matrix {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_mul, one_smul]

/-- For shared isotropic covariance `(σ ^ 2) • 1` (`σ ≠ 0`), `rklBaryCov` equals `(σ ^ 2) • 1`. -/
theorem rklBaryCov_isotropic {w : κ → ℝ} (hw : IsSimplexWeights w) {σ : ℝ} (hσ : σ ≠ 0) :
    rklBaryCov w (fun _ : κ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ)) =
      (σ ^ 2) • (1 : Matrix ι ι ℝ) := by
  have hsq : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hprec : rklBaryPrecision w (fun _ : κ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ)) =
      (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [rklBaryPrecision_def]
    simp_rw [inv_smul_one_matrix hsq, ← Finset.sum_smul, (isSimplexWeights_iff.mp hw).2, one_smul]
  rw [rklBaryCov_def, ← rklBaryPrecision_def, hprec, inv_smul_one_matrix (inv_ne_zero hsq),
    inv_inv]

/-- In the vanishing-variance limit `σ → 0⁺`, `rklBaryCov` converges to `0`. -/
theorem tendsto_rklBaryCov_isotropic {w : κ → ℝ} (hw : IsSimplexWeights w) :
    Tendsto (fun σ : ℝ ↦ rklBaryCov w (fun _ : κ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hlim : Tendsto (fun σ : ℝ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    rw [show (0 : Matrix ι ι ℝ) = ((0 : ℝ) ^ 2) • (1 : Matrix ι ι ℝ) by simp]
    exact ((continuous_pow 2).smul continuous_const).continuousWithinAt.tendsto
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  exact (rklBaryCov_isotropic hw hσ.ne').symm

/-- Deterministic limit of reverse-KL aggregation: for shared isotropic covariances `(σ ^ 2) • 1`
(`σ ≠ 0`), `rklBaryMean` reduces identically to `eaaMean w μ`. -/
theorem rklBaryMean_isotropic {w : κ → ℝ} (hw : IsSimplexWeights w)
    (μ : κ → EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) :
    rklBaryMean w μ (fun _ : κ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ)) = eaaMean w μ := by
  have hsq : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hlin : ∀ (c : ℝ) (v : EuclideanSpace ℝ ι),
      (c • (1 : Matrix ι ι ℝ)).toEuclideanLin v = c • v := fun c v ↦ by
    rw [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply]
  rw [rklBaryMean_def, rklBaryCov_isotropic hw hσ, hlin, eaaMean_def]
  simp_rw [inv_smul_one_matrix hsq, hlin, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show σ ^ 2 * (w k * (σ ^ 2)⁻¹) = w k * (σ ^ 2 * (σ ^ 2)⁻¹) by ring,
    mul_inv_cancel₀ hsq, mul_one]

/-- Measure-level deterministic limit of reverse-KL aggregation: under shared isotropic
covariances `(σ ^ 2) • 1`, `rklBaryGaussian` converges in quadratic Wasserstein distance to
`Measure.dirac (eaaMean w μ)` as `σ → 0⁺`. -/
theorem tendsto_wassersteinEDist_rklBaryGaussian_dirac_isotropic {w : κ → ℝ}
    (hw : IsSimplexWeights w) (μ : κ → EuclideanSpace ℝ ι) :
    Tendsto (fun σ : ℝ ↦ TauCeti.wassersteinEDist 2
        (rklBaryGaussian w μ (fun _ : κ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ)))
        (Measure.dirac (eaaMean w μ)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  set C : ℝ := Real.sqrt (Fintype.card ι : ℝ)
  have hreal : Tendsto (fun σ : ℝ ↦ σ * C) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [id_eq, zero_mul] using
      ((tendsto_id (x := nhds (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const C
  have henn : Tendsto (fun σ : ℝ ↦ ENNReal.ofReal (σ * C)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine henn.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  have hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  rw [rklBaryGaussian_def, rklBaryMean_isotropic hw μ hσ.ne', rklBaryCov_isotropic hw hσ.ne',
    ← TauCeti.Probability.multivariateGaussian_zero_right (eaaMean w μ),
    TauCeti.wassersteinEDist_two_multivariateGaussian hS Matrix.PosSemidef.zero,
    TauCeti.gaussianWassersteinSq_def]
  congr 1
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, Matrix.trace_zero, add_zero, mul_zero, zero_mul, CFC.sqrt_zero, sub_zero,
    Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]

/-- Counterexample (`main.tex:665`): when client posterior variances vanish at heterogeneous
rates `σ k = ε * σ₀ k` (`σ₀ = ![1, 2]`, `w = ![2⁻¹, 2⁻¹]`, `μ = ![0, toLp 2 ![1]]`),
`rklBaryGaussian` stays in `meanFieldFamily (Fin 1)` for every `ε > 0`, yet `rklBaryMean` equals
`1 / 5 ≠ 1 / 2 = eaaMean` identically for every `ε ≠ 0` and therefore does not converge to
empirical arithmetic averaging as `ε → 0⁺`. -/
theorem erratum_rkl_heterogeneous_vanishing_variance_ne_eaaMean :
    let w : Fin 2 → ℝ := ![2⁻¹, 2⁻¹]
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![1]]
    let σ₀ : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 2]
    IsSimplexWeights w ∧ (∀ k i, 0 < σ₀ k i) ∧
      eaaMean w μ 0 = 1 / 2 ∧
      (∀ ε : ℝ, 0 < ε → ∀ k,
        meanFieldGaussian (μ k) (fun i ↦ ε * σ₀ k i) ∈ meanFieldFamily (Fin 1)) ∧
      (∀ ε : ℝ, ε ≠ 0 →
        rklBaryMean w μ (fun k ↦ meanFieldCov (fun i ↦ ε * σ₀ k i)) 0 = 1 / 5 ∧
        rklBaryMean w μ (fun k ↦ meanFieldCov (fun i ↦ ε * σ₀ k i)) ≠ eaaMean w μ) := by
  intro w μ σ₀
  have hw : IsSimplexWeights w := by
    rw [isSimplexWeights_iff]
    exact ⟨fun k ↦ by fin_cases k <;> norm_num [w], by rw [Fin.sum_univ_two]; norm_num [w]⟩
  have hσ₀ : ∀ k i, 0 < σ₀ k i := fun k i ↦ by fin_cases k <;> fin_cases i <;> norm_num [σ₀]
  have heaa : eaaMean w μ 0 = 1 / 2 := by
    rw [eaaMean_apply, Fin.sum_univ_two]
    norm_num [w, μ]
  refine ⟨hw, hσ₀, heaa, fun ε hε k ↦ meanFieldGaussian_mem_meanFieldFamily (μ k)
    fun i ↦ mul_pos hε (hσ₀ k i), fun ε hε ↦ ?_⟩
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have hmul : ∀ (A : Matrix (Fin 1) (Fin 1) ℝ) (u : EuclideanSpace ℝ (Fin 1)),
      (A.toEuclideanLin u) 0 = A 0 0 * u 0 := fun A u ↦ by
    have h := congrFun (Matrix.ofLp_toLpLin 2 2 A u) 0
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton] at h
    exact h
  have hinv : ∀ d : ℝ, d ≠ 0 →
      (Matrix.diagonal (fun _ : Fin 1 ↦ d))⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ d⁻¹) :=
    fun d hd ↦ inv_diagonal_eq fun _ ↦ hd
  have hS0 : (meanFieldCov (fun i ↦ ε * σ₀ 0 i))⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (ε ^ 2)⁻¹) := by
    have hd : meanFieldCov (fun i ↦ ε * σ₀ 0 i) = Matrix.diagonal (fun _ : Fin 1 ↦ ε ^ 2) := by
      ext i j; fin_cases i; fin_cases j; simp [σ₀]
    rw [hd, hinv (ε ^ 2) hε2]
  have hS1 : (meanFieldCov (fun i ↦ ε * σ₀ 1 i))⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (4 * ε ^ 2)⁻¹) := by
    have hd : meanFieldCov (fun i ↦ ε * σ₀ 1 i) =
        Matrix.diagonal (fun _ : Fin 1 ↦ 4 * ε ^ 2) := by
      ext i j; fin_cases i; fin_cases j; simp [σ₀]; ring
    rw [hd, hinv (4 * ε ^ 2) (mul_ne_zero (by norm_num) hε2)]
  have hprec : rklBaryPrecision w (fun k ↦ meanFieldCov (fun i ↦ ε * σ₀ k i)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (5 / 8) * (ε ^ 2)⁻¹) := by
    ext i j; fin_cases i; fin_cases j
    rw [rklBaryPrecision_apply, Fin.sum_univ_two, hS0, hS1]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.diagonal_apply_eq]
    field_simp [hε2]; ring
  have hcov : rklBaryCov w (fun k ↦ meanFieldCov (fun i ↦ ε * σ₀ k i)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (8 / 5) * ε ^ 2) := by
    rw [rklBaryCov_def, ← rklBaryPrecision_def, hprec,
      hinv ((5 / 8) * (ε ^ 2)⁻¹) (mul_ne_zero (by norm_num) (inv_ne_zero hε2))]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.diagonal_apply_eq]
    field_simp [hε2]
  have hmean : rklBaryMean w μ (fun k ↦ meanFieldCov (fun i ↦ ε * σ₀ k i)) 0 = 1 / 5 := by
    rw [rklBaryMean_def, hcov, hmul, Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul,
      WithLp.ofLp_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, μ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, PiLp.zero_apply, mul_zero, zero_add]
    change Matrix.diagonal (fun _ : Fin 1 ↦ 8 / 5 * ε ^ 2) 0 0 *
      (2⁻¹ * (((meanFieldCov fun i ↦ ε * σ₀ 1 i)⁻¹.toEuclideanLin (WithLp.toLp 2 ![1])) 0)) =
      1 / 5
    rw [hmul, hS1]
    have hv1 : (WithLp.toLp 2 (![1] : Fin 1 → ℝ)) 0 = 1 := by simp
    rw [hv1]
    simp only [Matrix.diagonal_apply_eq, mul_one]
    field_simp [hε2]; ring
  refine ⟨hmean, fun heq ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  rw [hmean, heaa] at h0
  norm_num at h0

end DeterministicLimit

end Papers.arxiv_2509_10132

end
