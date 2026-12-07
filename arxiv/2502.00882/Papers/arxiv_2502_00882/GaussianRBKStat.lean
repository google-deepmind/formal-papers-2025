module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "Worth
   Their Weight: Randomized and Regularized Block Kaczmarz Algorithms without Preprocessing",
   arXiv:2502.00882 (v3), https://arxiv.org/abs/2502.00882v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00882.GaussianRBKSpectral
public import Papers.arxiv_2502_00882.UniformRBK
public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
public import PaperLib.Probability.RandomMatrix.WishartSpectralTail

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.UnitarySVD
import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.MatrixNormal.Basic
import TauCeti.Probability.Moments.Covariance
import all Papers.arxiv_2502_00882.GaussianRBKSpectral

/-!
# Statistical Least Squares & Gaussian Row-Block Moment Identities (`sec:gauss_data`, App. B)

Formalizes the statistical least-squares formulation, lower-triangular
Cholesky splitting, Gaussian row-block measure equivalence, column-splitting algebra, inverse
Wishart square-integrability of `‖(Z_1 L_nᵀ)⁺‖`, and zero-bias / projection-expectation moment
identities for Gaussian Randomized Block Kaczmarz (`arXiv:2502.00882v3`, Section 4 & Appendix B).

## Main declarations

* `Papers.arxiv_2502_00882.topLeftBlock`, `Papers.arxiv_2502_00882.topRightCol`,
  `Papers.arxiv_2502_00882.gaussianStatRisk`, `Papers.arxiv_2502_00882.gaussianStatLSSol`:
  population covariance blocks, statistical least-squares objective, and unique minimizer `x^*`.
* `Papers.arxiv_2502_00882.exists_lowerTriangular_cholesky_partition`,
  `Papers.arxiv_2502_00882.statResidual_props`,
  `Papers.arxiv_2502_00882.isUniqueMin_gaussianStatRisk`: Cholesky decomposition and optimality.
* `Papers.arxiv_2502_00882.splitGaussianData`,
  `Papers.arxiv_2502_00882.gaussianRowBlockMeasure`,
  `Papers.arxiv_2502_00882.map_mul_transpose_stdGaussianMatrix_eq_gaussianRowBlockMeasure`,
  `Papers.arxiv_2502_00882.measurePreserving_splitLastCol_stdGaussianMatrix`,
  `Papers.arxiv_2502_00882.splitLastCol_algebra`: Gaussian block law and column-splitting.
* `Papers.arxiv_2502_00882.integrable_l2_opNorm_pinv_sq_stdGaussianMatrix_mul`,
  `Papers.arxiv_2502_00882.gaussianRBK_moment_conditions`: Wishart-based moment bounds.

## Source correspondence & errata

* `reblock_article.tex`: lines 380–409 & 826–860 (`v1`).
  Source discrepancies: None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Matrix TauCeti.Probability
open scoped BigOperators MatrixOrder NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2502_00882

private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Block (k n : ℕ) := Mat k n × Vec k

private lemma integrable_comp_mp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hmp : MeasurePreserving f μ ν) {g : β → E} (hg : Integrable g ν) :
    Integrable (fun x ↦ g (f x)) μ := (hmp.map_eq.symm ▸ hg).comp_measurable hmp.measurable

private lemma measurable_euclidCoord {α : Type*} [MeasurableSpace α] {n : ℕ} {f : α → Vec n}
    (hf : Measurable f) (j : Fin n) : Measurable (fun x ↦ f x j) := by
  simpa only [Function.comp_def, coordCLM_apply] using (coordCLM n j).continuous.measurable.comp hf

private lemma measurable_mat_mulVec {α : Type*} [MeasurableSpace α] {m n : ℕ} {A : α → Mat m n}
    {v : α → Vec n} (hA : Measurable A) (hv : Measurable v) :
    Measurable (fun a ↦ (A a).toEuclideanLin (v a)) :=
  measurable_euclideanSpace_iff.mpr fun _ ↦ by
    simpa [toEuclideanLin, toLpLin_apply, mulVec, dotProduct] using Finset.measurable_sum
      Finset.univ fun j _ ↦ (Matrix.measurable_apply.comp hA).mul (measurable_euclidCoord hv j)

/-- Borel measurability of entry `(i, j)` of `D.1.pinv * D.1`. -/
theorem measurable_pinv_mul_self (k n : ℕ) (i j : Fin n) :
    Measurable
      (fun D : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦ (D.1.pinv * D.1) i j) := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦
    ((Matrix.measurable_apply.comp
      ((Matrix.measurable_pinv (m := k) (n := n)).comp measurable_fst)).mul
      (Matrix.measurable_apply.comp measurable_fst))

private lemma map_stdGaussianMatrix_mul_transpose (k : ℕ) {n m : ℕ} (M : Mat m n) :
    (stdGaussianMatrix k n).map (fun Z ↦ Z * Mᵀ) =
      matrixNormalMeasure (0 : Mat k m) 1 (M * Mᵀ) := by
  rw [show (fun Z : Mat k n ↦ Z * Mᵀ) = fun Z ↦ (1 : Mat k k) * Z * Mᵀ + 0 from funext
      fun _ ↦ by simp, stdGaussianMatrix_def, map_mul_mul_add_matrixNormalMeasure 0
      PosSemidef.one PosSemidef.one 1 Mᵀ 0]
  simp

private lemma isLowerTriangular_castSucc_last {n : ℕ} {L : Mat (n + 1) (n + 1)}
    (hL : L.IsLowerTriangular) (k : Fin n) : L k.castSucc (Fin.last n) = 0 :=
  hL (OrderDual.toDual_lt_toDual.mpr (Fin.castSucc_lt_last k))

private lemma det_transpose_isUnit {n : ℕ} {L : Mat n n} (hL : IsUnit L) : IsUnit Lᵀ.det := by
  rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det L).mp hL

private lemma mulVec_transpose_cancel {n : ℕ} {L : Mat n n} (hL : IsUnit L) {x y : Fin n → ℝ}
    (h : Lᵀ *ᵥ x = Lᵀ *ᵥ y) : x = y := by
  have h1 := congrArg (Lᵀ⁻¹ *ᵥ ·) h
  rwa [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ (det_transpose_isUnit hL), one_mulVec,
    one_mulVec] at h1

private lemma integral_of_mp_gaussianReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hmp : MeasurePreserving f μ (gaussianReal 0 1)) :
    (∫ x, f x ∂μ = 0) ∧ (∫ x, f x ^ 2 ∂μ = 1) := by
  refine ⟨?_, ?_⟩
  · change ∫ x, id (f x) ∂μ = 0
    rw [← integral_map hmp.measurable.aemeasurable aestronglyMeasurable_id, hmp.map_eq]
    simp
  · change ∫ x, (fun y : ℝ ↦ y ^ 2) (f x) ∂μ = 1
    rw [← integral_map hmp.measurable.aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable, hmp.map_eq]
    simpa using integral_sq_gaussianReal 0 1

/-! ### 1. Statistical least-squares formulation (`eq:stat_ls`) -/

section StatisticalLeastSquares

/-- Top-left `n × n` covariance block `Q_n` of `Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ`. -/
def topLeftBlock {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q.submatrix Fin.castSucc Fin.castSucc

/-- Cross-covariance vector `q_{ab} = Q_{1:n, n+1}` in `EuclideanSpace ℝ (Fin n)`. -/
def topRightCol {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ Q i.castSucc (Fin.last n))

/-- Population least-squares objective `𝔼_{[aᵀ, b] ∼ N(0, Q)}[(aᵀ x - b)²]` (`eq:stat_ls`). -/
def gaussianStatRisk {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin (n + 1)),
    (∑ i : Fin n, z i.castSucc * x i - z (Fin.last n)) ^ 2 ∂(multivariateGaussian 0 Q)

/-- Statistical least-squares minimizer `x^* = Q_n⁻¹ q_{ab}` (`eq:stat_ls`). -/
def gaussianStatLSSol {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    EuclideanSpace ℝ (Fin n) := (topLeftBlock Q)⁻¹.toEuclideanLin (topRightCol Q)

/-- Top-left Cholesky factorization identity `Q_n = L_n L_nᵀ` when `Q = L Lᵀ` is lower
triangular. -/
theorem posDef_topLeft_mul_transpose {n : ℕ}
    {Q L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hL : L.IsLowerTriangular)
    (hQ : L * Lᵀ = Q) : topLeftBlock Q =
      (L.submatrix Fin.castSucc Fin.castSucc) * (L.submatrix Fin.castSucc Fin.castSucc)ᵀ := by
  rw [← hQ, topLeftBlock]; exact hL.submatrix_castLE_mul_transpose (Nat.le_succ n)

private lemma toEuclideanLin_submatrix_transpose_snoc {n : ℕ} {L : Mat (n + 1) (n + 1)}
    (hL : L.IsLowerTriangular) (u : Vec n) : (L.submatrix Fin.castSucc id)ᵀ.toEuclideanLin u =
      WithLp.toLp 2 (Fin.snoc ((L.submatrix Fin.castSucc Fin.castSucc)ᵀ.toEuclideanLin u).ofLp 0)
    := WithLp.ofLp_injective 2 <| by
  ext j; refine Fin.lastCases ?_ (fun _ ↦ by simp [toEuclideanLin, toLpLin_apply, mulVec,
    dotProduct]) j
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, Fin.snoc_last]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [isLowerTriangular_castSucc_last hL k, zero_mul]

private lemma topRightCol_eq_mulVec {n : ℕ} {Q L : Mat (n + 1) (n + 1)}
    (hL_tri : L.IsLowerTriangular) (hLL : Q = L * Lᵀ) : topRightCol Q = WithLp.toLp 2
      ((L.submatrix Fin.castSucc Fin.castSucc) *ᵥ (fun i : Fin n ↦ L (Fin.last n) i.castSucc)) :=
  WithLp.ofLp_injective 2 <| by ext i; simp only [topRightCol, WithLp.ofLp_toLp, mulVec,
    dotProduct, Matrix.submatrix_apply, hLL, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_castSucc, isLowerTriangular_castSucc_last hL_tri i, zero_mul, add_zero]

/-- Lower-triangular Cholesky factorization of `Q` inducing `L_a = [L_n, 0]` and `ℓ_bᵀ`. -/
theorem exists_lowerTriangular_cholesky_partition {n : ℕ}
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQ : Q.PosSemidef)
    (hQn : (topLeftBlock Q).PosDef) : ∃ L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ Q = L * Lᵀ ∧
        let L_n := L.submatrix Fin.castSucc Fin.castSucc
        let ℓ_b_head := WithLp.toLp 2 (fun i : Fin n ↦ L (Fin.last n) i.castSucc)
        L_n.IsLowerTriangular ∧ IsUnit L_n ∧ topLeftBlock Q = L_n * L_nᵀ ∧
          topRightCol Q = WithLp.toLp 2 (L_n *ᵥ ℓ_b_head.ofLp) := by
  obtain ⟨L, hL_tri, hdiag, hLL⟩ := hQ.exists_isLowerTriangular_mul_transpose_self
  have hLn_eq := posDef_topLeft_mul_transpose hL_tri hLL.symm
  exact ⟨L, hL_tri, hdiag, hLL, fun _ _ hij ↦ hL_tri (Fin.castSucc_lt_castSucc_iff.mpr hij),
    hQn.isUnit_of_eq_mul_transpose_self hLn_eq, hLn_eq, topRightCol_eq_mulVec hL_tri hLL⟩

/-- For `Q = L * Lᵀ` (`L_a = L.submatrix Fin.castSucc id`, `ℓ_b = row_{n+1}(L)`),
`gaussianStatRisk Q x = ‖L_aᵀ x - ℓ_b‖²` (`reblock_article.tex:841`). -/
theorem gaussianStatRisk_eq_norm_sq {n : ℕ} {Q L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : Q.PosSemidef) (hLL : Q = L * Lᵀ) (x : EuclideanSpace ℝ (Fin n)) :
    let L_a := L.submatrix Fin.castSucc id
    let ℓ_b := WithLp.toLp 2 (fun j : Fin (n + 1) ↦ L (Fin.last n) j)
    gaussianStatRisk Q x = ‖L_aᵀ.toEuclideanLin x - ℓ_b‖ ^ 2 := by
  intro L_a ℓ_b
  let ν := multivariateGaussian 0 Q
  let u : Vec (n + 1) := WithLp.toLp 2 (Fin.snoc x.ofLp (-1))
  have hdot (z : Vec (n + 1)) : ⟪u, z⟫_ℝ = ∑ i : Fin n, z i.castSucc * x i - z (Fin.last n) := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]; simp [u]; ring
  have hmean : ∫ z, ⟪u, z⟫_ℝ ∂ν = 0 := by
    simpa [ν, integral_id_multivariateGaussian] using
      (innerSL ℝ u).integral_comp_comm (IsGaussian.integrable_id (μ := ν))
  have hm2 : MemLp (fun z ↦ ⟪u, z⟫_ℝ) 2 ν := by
    simpa using IsGaussian.memLp_two_id.continuousLinearMap_comp (innerSL ℝ u)
  have hLu : WithLp.toLp 2 (Lᵀ *ᵥ u.ofLp) = L_aᵀ.toEuclideanLin x - ℓ_b :=
    WithLp.ofLp_injective 2 <| by
      ext j
      simp only [mulVec, dotProduct, Matrix.transpose_apply, toEuclideanLin, toLpLin_apply,
        PiLp.sub_apply, Fin.sum_univ_castSucc, u, L_a, ℓ_b, Matrix.submatrix_apply, id_eq,
        Fin.snoc_castSucc, Fin.snoc_last]
      ring
  have hrisk_eq : gaussianStatRisk Q x = ∫ z, ⟪u, z⟫_ℝ ^ 2 ∂ν :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; rw [hdot z])
  have hcov_eq : ∫ z, ⟪u, z⟫_ℝ ^ 2 ∂ν = covarianceBilin ν u u := by
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covariance_eq_sub hm2 hm2, hmean]
    simp only [Pi.mul_apply, sq, mul_zero, sub_zero]
  rw [hrisk_eq, hcov_eq, covarianceBilin_multivariateGaussian hQ u u, hLL, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, ← hLu, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- `gaussianStatLSSol Q` equals `(L_nᵀ)⁻¹ ℓ_{b,n}` for lower-triangular `L`. -/
theorem gaussianStatLSSol_eq_inv_transpose_mulVec {n : ℕ}
    {Q L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hL_tri : L.IsLowerTriangular) (hLL : Q = L * Lᵀ) (hQn : (topLeftBlock Q).PosDef) :
    let L_n := L.submatrix Fin.castSucc Fin.castSucc
    let ℓ_b_head := WithLp.toLp 2 (fun i : Fin n ↦ L (Fin.last n) i.castSucc)
    gaussianStatLSSol Q = (L_nᵀ)⁻¹.toEuclideanLin ℓ_b_head := by
  intro L_n ℓ_b_head
  have hQn_eq := posDef_topLeft_mul_transpose hL_tri hLL.symm
  have hdet : IsUnit L_n.det :=
    (isUnit_iff_isUnit_det L_n).mp (hQn.isUnit_of_eq_mul_transpose_self hQn_eq)
  refine WithLp.ofLp_injective 2 ?_
  change (topLeftBlock Q)⁻¹ *ᵥ (topRightCol Q).ofLp = L_nᵀ⁻¹ *ᵥ ℓ_b_head.ofLp
  rw [topRightCol_eq_mulVec hL_tri hLL, hQn_eq, Matrix.mul_inv_rev, mulVec_mulVec,
    Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- `gaussianStatLSSol Q` also equals `(L_aᵀ)⁺ ℓ_b` (`reblock_article.tex`, lines 841–844). -/
theorem gaussianStatLSSol_eq_pinv {n : ℕ} {Q L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hLL : Q = L * Lᵀ) (hQn : (topLeftBlock Q).PosDef) :
    let L_a := L.submatrix Fin.castSucc id
    let ℓ_b := WithLp.toLp 2 (fun j : Fin (n + 1) ↦ L (Fin.last n) j)
    gaussianStatLSSol Q = L_aᵀ.pinv.toEuclideanLin ℓ_b := by
  intro L_a ℓ_b
  have hLaLa : L_a * L_aᵀ = topLeftBlock Q := by
    rw [hLL]; ext i j; simp [topLeftBlock, Matrix.mul_apply, L_a]
  have hinj : Function.Injective L_aᵀ.mulVec := fun u v huv ↦ sub_eq_zero.mp <| by
    have h1 := congrArg ((L_a * L_aᵀ)⁻¹ *ᵥ ·) (by
      rw [← mulVec_mulVec, mulVec_sub, sub_eq_zero.mpr huv, mulVec_zero] :
        (L_a * L_aᵀ) *ᵥ (u - v) = 0)
    rwa [mulVec_mulVec, nonsing_inv_mul _ (hLaLa ▸ (isUnit_iff_isUnit_det _).mp hQn.isUnit),
      one_mulVec, mulVec_zero] at h1
  have hpinv_eq : L_aᵀ.pinv = (topLeftBlock Q)⁻¹ * L_a := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hLaLa] using
      pinv_eq_of_mulVec_injective hinj
  have hcol_eq : (topRightCol Q).ofLp = L_a *ᵥ ℓ_b.ofLp := funext fun i ↦ by
    simp [mulVec, dotProduct, L_a, ℓ_b, topRightCol, hLL, Matrix.mul_apply]
  refine WithLp.ofLp_injective 2 ?_
  change (topLeftBlock Q)⁻¹ *ᵥ (topRightCol Q).ofLp = L_aᵀ.pinv *ᵥ ℓ_b.ofLp
  rw [hpinv_eq, hcol_eq, mulVec_mulVec]

/-- Properties of `r̃ = ℓ_b - L_aᵀ x^*`: first `n` entries vanish, `r̃_{n+1} = L_{n+1,n+1}`,
and `‖r̃‖² = r̃_{n+1}² = gaussianStatRisk Q x^*` (`reblock_article.tex`, lines 843, 848, 884). -/
theorem statResidual_props {n : ℕ} {Q L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : Q.PosSemidef) (hL_tri : L.IsLowerTriangular) (hLL : Q = L * Lᵀ)
    (hQn : (topLeftBlock Q).PosDef) :
    let L_a := L.submatrix Fin.castSucc id
    let ℓ_b := WithLp.toLp 2 (fun j : Fin (n + 1) ↦ L (Fin.last n) j)
    let xStar := gaussianStatLSSol Q; let r_tilde := ℓ_b - L_aᵀ.toEuclideanLin xStar
    (∀ i : Fin n, r_tilde i.castSucc = 0) ∧ r_tilde (Fin.last n) = L (Fin.last n) (Fin.last n) ∧
      ‖r_tilde‖ ^ 2 = (r_tilde (Fin.last n)) ^ 2 ∧
      (r_tilde (Fin.last n)) ^ 2 = gaussianStatRisk Q xStar := by
  intro L_a ℓ_b xStar r_tilde; let L_n := L.submatrix Fin.castSucc Fin.castSucc
  let ℓ_b_head := WithLp.toLp 2 (fun i : Fin n ↦ L (Fin.last n) i.castSucc)
  have hsnoc := toEuclideanLin_submatrix_transpose_snoc hL_tri xStar
  have hcast (i : Fin n) : r_tilde i.castSucc = 0 := by
    have hmul : (L_nᵀ.toEuclideanLin xStar) i = ℓ_b_head i := by
      dsimp only [xStar]; rw [gaussianStatLSSol_eq_inv_transpose_mulVec hL_tri hLL hQn]
      change (L_nᵀ *ᵥ (L_nᵀ⁻¹ *ᵥ ℓ_b_head.ofLp)) i = ℓ_b_head i; rw [mulVec_mulVec,
        mul_nonsing_inv L_nᵀ (det_transpose_isUnit (hQn.isUnit_of_eq_mul_transpose_self
          (posDef_topLeft_mul_transpose hL_tri hLL.symm))), one_mulVec]
    dsimp only [r_tilde]; rw [PiLp.sub_apply, hsnoc]; simp only [Fin.snoc_castSucc]
    change ℓ_b i.castSucc - (L_nᵀ.toEuclideanLin xStar) i = 0; rw [hmul]; simp [ℓ_b, ℓ_b_head]
  have hnorm : ‖r_tilde‖ ^ 2 = (r_tilde (Fin.last n)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; simp [hcast, Real.norm_eq_abs, sq_abs]
  have hrisk : gaussianStatRisk Q xStar = ‖r_tilde‖ ^ 2 := by
    rw [gaussianStatRisk_eq_norm_sq hQ hLL xStar,
      show L_aᵀ.toEuclideanLin xStar - ℓ_b = -r_tilde by simp [r_tilde], norm_neg]
  exact ⟨hcast, by dsimp only [r_tilde]; rw [PiLp.sub_apply, hsnoc, WithLp.ofLp_toLp]; simp,
    hnorm, (hrisk.trans hnorm).symm⟩

/-- Exact quadratic decomposition of `gaussianStatRisk Q` around `x^* = gaussianStatLSSol Q`. -/
theorem gaussianStatRisk_eq_add_min {n : ℕ} {Q L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : Q.PosSemidef) (hL_tri : L.IsLowerTriangular) (hLL : Q = L * Lᵀ)
    (hQn : (topLeftBlock Q).PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    let L_n := L.submatrix Fin.castSucc Fin.castSucc; let xStar := gaussianStatLSSol Q
    gaussianStatRisk Q x = ‖L_nᵀ.toEuclideanLin (x - xStar)‖ ^ 2 + gaussianStatRisk Q xStar := by
  intro L_n xStar; let L_a := L.submatrix Fin.castSucc id
  let ℓ_b := WithLp.toLp 2 (fun j : Fin (n + 1) ↦ L (Fin.last n) j)
  let r_tilde := ℓ_b - L_aᵀ.toEuclideanLin xStar
  obtain ⟨hcast, _, hnorm, hrisk⟩ := statResidual_props hQ hL_tri hLL hQn
  have hsnoc := toEuclideanLin_submatrix_transpose_snoc hL_tri (x - xStar)
  have horth : ⟪L_aᵀ.toEuclideanLin (x - xStar), r_tilde⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc, hsnoc, WithLp.ofLp_toLp]
    simp only [RCLike.inner_apply, conj_trivial, Fin.snoc_castSucc, Fin.snoc_last, mul_zero,
      add_zero]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hcast i, zero_mul]
  rw [gaussianStatRisk_eq_norm_sq hQ hLL x, show L_aᵀ.toEuclideanLin x - ℓ_b =
      L_aᵀ.toEuclideanLin (x - xStar) + (-r_tilde) by simp [r_tilde], norm_add_sq_real,
    inner_neg_right, horth, neg_zero, mul_zero, add_zero, norm_neg,
    (by rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, hsnoc]
        simp [L_n] : ‖L_aᵀ.toEuclideanLin (x - xStar)‖ ^ 2 =
      ‖L_nᵀ.toEuclideanLin (x - xStar)‖ ^ 2), hnorm, hrisk]

/-- `gaussianStatLSSol Q` is the unique global minimizer of `gaussianStatRisk Q` (`eq:stat_ls`). -/
theorem isUniqueMin_gaussianStatRisk {n : ℕ} {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : Q.PosSemidef) (hQn : (topLeftBlock Q).PosDef) :
    (∀ x : EuclideanSpace ℝ (Fin n),
      gaussianStatRisk Q (gaussianStatLSSol Q) ≤ gaussianStatRisk Q x) ∧
    (∀ x : EuclideanSpace ℝ (Fin n),
      gaussianStatRisk Q x = gaussianStatRisk Q (gaussianStatLSSol Q) ↔
        x = gaussianStatLSSol Q) := by
  obtain ⟨L, hL_tri, _, hLL, _, hLn_unit, _, _⟩ := exists_lowerTriangular_cholesky_partition hQ hQn
  refine ⟨fun x ↦ (gaussianStatRisk_eq_add_min hQ hL_tri hLL hQn x).symm ▸
      le_add_of_nonneg_left (sq_nonneg _), fun x ↦ ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩⟩
  rw [gaussianStatRisk_eq_add_min hQ hL_tri hLL hQn x] at heq
  let v := (L.submatrix Fin.castSucc Fin.castSucc)ᵀ.toEuclideanLin (x - gaussianStatLSSol Q)
  have h0 : ‖v‖ = 0 := by nlinarith [sq_nonneg ‖v‖]
  exact sub_eq_zero.mp (WithLp.ofLp_injective 2 (mulVec_transpose_cancel hLn_unit
    ((congrArg WithLp.ofLp (norm_eq_zero.mp h0)).trans (mulVec_zero _).symm)))

end StatisticalLeastSquares

/-! ### 2. Gaussian row-block law, column splitting, integrability, and zero-bias -/

section RowBlockAndColumnSplit

/-- Split a `k × (n + 1)` data block `W = [A_t  b_t]` into `(A_t, b_t)`. -/
def splitGaussianData {k n : ℕ} (W : Matrix (Fin k) (Fin (n + 1)) ℝ) :
    Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) :=
  (W.submatrix id Fin.castSucc, WithLp.toLp 2 (fun i : Fin k ↦ W i (Fin.last n)))

/-- Borel measurability of `splitGaussianData`. -/
theorem measurable_splitGaussianData (k n : ℕ) :
    Measurable (splitGaussianData (k := k) (n := n)) :=
  (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply).prod
    ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply))

/-- Borel measurability of `Z ↦ splitGaussianData (Z * Lᵀ)`. -/
theorem measurable_splitMul (k : ℕ) {n : ℕ} (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Measurable (fun Z : Matrix (Fin k) (Fin (n + 1)) ℝ ↦ splitGaussianData (Z * Lᵀ)) :=
  (measurable_splitGaussianData k n).comp (continuous_id'.matrix_mul continuous_const).measurable

private lemma measurable_splitGaussian_of_rows (k n : ℕ) :
    Measurable (fun r : Fin k → Vec (n + 1) ↦ splitGaussianData (Matrix.of fun i j ↦ r i j)) :=
  (measurable_splitGaussianData k n).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr
    fun j ↦ measurable_euclidCoord (measurable_pi_apply i) j)

/-- Law of a block `(A_t, b_t)` formed by `k` independent rows drawn from `N(0, Q)`. -/
def gaussianRowBlockMeasure (k : ℕ) {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Measure (Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k)) :=
  (Measure.pi fun _ : Fin k ↦ multivariateGaussian 0 Q).map
    (fun rows ↦ splitGaussianData (Matrix.of fun i j ↦ rows i j))

/-- `gaussianRowBlockMeasure k Q` is a probability measure. -/
instance isProbabilityMeasure_gaussianRowBlockMeasure (k : ℕ) {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsProbabilityMeasure (gaussianRowBlockMeasure k Q) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_splitGaussian_of_rows k n).aemeasurable).mpr
    inferInstance

/-- Equivalence between `stdGaussianMatrix k (n + 1)` pushed by `Z ↦ splitGaussianData (Z * Lᵀ)`
and `gaussianRowBlockMeasure k Q` (as well as `matrixNormalMeasure 0 1 Q`) when `Q = L * Lᵀ`. -/
theorem map_mul_transpose_stdGaussianMatrix_eq_gaussianRowBlockMeasure (k : ℕ) {n : ℕ}
    {Q L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hLL : Q = L * Lᵀ) :
    (stdGaussianMatrix k (n + 1)).map (fun Z ↦ splitGaussianData (Z * Lᵀ)) =
      gaussianRowBlockMeasure k Q ∧
    (matrixNormalMeasure (0 : Matrix (Fin k) (Fin (n + 1)) ℝ) 1 Q).map splitGaussianData =
      gaussianRowBlockMeasure k Q := by
  let Iₙ : Mat (n + 1) (n + 1) := 1
  let rowMap : Mat k (n + 1) → Fin k → Vec (n + 1) := fun Z i ↦ WithLp.toLp 2 fun j ↦ Z i j
  let eIdx := Equiv.sigmaEquivProd (Fin k) (Fin (n + 1))
  have hrow_mp : MeasurePreserving rowMap (stdGaussianMatrix k (n + 1))
      (Measure.pi fun _ : Fin k ↦ multivariateGaussian 0 Iₙ) :=
    ((measurePreserving_pi _ _ fun _ ↦ ⟨WithLp.measurable_toLp 2 _, by rw [map_pi_eq_stdGaussian,
      multivariateGaussian_zero_one]⟩).comp ((TauCeti.measurePreserving_piCurry _).comp
      (((measurePreserving_piCongrLeft (fun _ : Fin k × Fin (n + 1) ↦ gaussianReal 0 1) eIdx).symm
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eIdx)).comp
        (measurePreserving_entry_stdGaussianMatrix k (n + 1))))).congr (measurable_pi_iff.mpr
      fun _ ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦
        Matrix.measurable_apply)) (Eventually.of_forall fun _ ↦ rfl)
  have hcomp := (measurePreserving_pi (fun _ : Fin k ↦ multivariateGaussian 0 Iₙ)
    (fun _ : Fin k ↦ multivariateGaussian 0 Q) fun _ ↦
      ⟨L.toEuclideanLin.toContinuousLinearMap.measurable, by
        simpa [Iₙ, hLL] using
          map_affine_multivariateGaussian (0 : Vec (n + 1)) PosSemidef.one L 0⟩).comp hrow_mp
  have hfn_eq : (fun Z : Mat k (n + 1) ↦ splitGaussianData (Z * Lᵀ)) =
      (fun r ↦ splitGaussianData (Matrix.of fun i j ↦ r i j)) ∘
        ((fun r i ↦ L.toEuclideanLin.toContinuousLinearMap (r i)) ∘ rowMap) := funext fun Z ↦ by
    congr 1; ext i j
    simp only [Function.comp_def, rowMap, Matrix.mul_apply, Matrix.transpose_apply, toEuclideanLin,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hlaw1 : (stdGaussianMatrix k (n + 1)).map (fun Z ↦ splitGaussianData (Z * Lᵀ)) =
      gaussianRowBlockMeasure k Q := by
    rw [hfn_eq, ← Measure.map_map (measurable_splitGaussian_of_rows k n) hcomp.measurable,
      hcomp.map_eq, gaussianRowBlockMeasure]
  exact ⟨hlaw1, by rw [← show (stdGaussianMatrix k (n + 1)).map (fun Z ↦ Z * Lᵀ) =
    matrixNormalMeasure (0 : Mat k (n + 1)) 1 Q by rw [map_stdGaussianMatrix_mul_transpose, ← hLL],
    Measure.map_map (measurable_splitGaussianData k n)
      (continuous_id'.matrix_mul continuous_const).measurable]; exact hlaw1⟩

/-- If `Z ~ stdGaussianMatrix k (n + 1)` and `Q = L * Lᵀ`, then `splitGaussianData (Z * Lᵀ)` has
law `gaussianRowBlockMeasure k Q`. -/
theorem hasLaw_splitMul {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {μ : Measure Ω}
    {Q L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hLL : Q = L * Lᵀ)
    {Z : Ω → Matrix (Fin k) (Fin (n + 1)) ℝ} (hZm : Measurable Z)
    (hZl : HasLaw Z (stdGaussianMatrix k (n + 1)) μ) :
    HasLaw (fun ω ↦ splitGaussianData (Z ω * Lᵀ)) (gaussianRowBlockMeasure k Q) μ :=
  ⟨((measurable_splitMul k L).comp hZm).aemeasurable, by rw [show (fun ω ↦ splitGaussianData
    (Z ω * Lᵀ)) = (fun M ↦ splitGaussianData (M * Lᵀ)) ∘ Z from rfl, ← Measure.map_map
    (measurable_splitMul k L) hZm, hZl.map_eq,
    (map_mul_transpose_stdGaussianMatrix_eq_gaussianRowBlockMeasure k hLL).1]⟩

/-- First `n` columns `Z_t¹` of `Z : Matrix (Fin k) (Fin (n + 1)) ℝ`. -/
def splitFirstCols {k n : ℕ} (Z : Matrix (Fin k) (Fin (n + 1)) ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  Z.submatrix id Fin.castSucc

/-- Last column `Z_t²` of `Z : Matrix (Fin k) (Fin (n + 1)) ℝ` as a `EuclideanSpace ℝ (Fin k)`. -/
def splitLastCol {k n : ℕ} (Z : Matrix (Fin k) (Fin (n + 1)) ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ Z i (Fin.last n))

private lemma measurable_splitFirstCols (k n : ℕ) :
    Measurable (splitFirstCols (k := k) (n := n)) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply

private lemma measurable_splitLastCol (k n : ℕ) : Measurable (splitLastCol (k := k) (n := n)) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)

/-- Splitting `Z ~ stdGaussianMatrix k (n + 1)` into `(Z¹, Z²)` is measure-preserving onto
`(stdGaussianMatrix k n).prod (multivariateGaussian 0 1)`; hence `Z¹` and `Z²` are independent,
`Z¹ ~ stdGaussianMatrix k n`, and `Z² ~ N(0, I_k)`. -/
theorem measurePreserving_splitLastCol_stdGaussianMatrix (k n : ℕ) :
    MeasurePreserving (fun Z : Matrix (Fin k) (Fin (n + 1)) ℝ ↦
        (splitFirstCols Z, splitLastCol Z)) (stdGaussianMatrix k (n + 1))
      ((stdGaussianMatrix k n).prod (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ))) ∧
    IndepFun (splitFirstCols (k := k) (n := n)) (splitLastCol (k := k) (n := n))
      (stdGaussianMatrix k (n + 1)) ∧ MeasurePreserving (splitFirstCols (k := k) (n := n))
      (stdGaussianMatrix k (n + 1)) (stdGaussianMatrix k n) ∧
    MeasurePreserving (splitLastCol (k := k) (n := n))
      (stdGaussianMatrix k (n + 1)) (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  have hm_tr {a b : ℕ} : Measurable (Matrix.transpose : Mat a b → _) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  have hmp_right : MeasurePreserving (fun X : Mat 1 k ↦ WithLp.toLp 2 (X 0))
      (stdGaussianMatrix 1 k) (multivariateGaussian 0 (1 : Mat k k)) :=
    ⟨(WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply), by
      rw [stdGaussianMatrix_def, show (0 : Vec k) = WithLp.toLp 2 ((0 : Mat 1 k) 0) by ext; simp]
      simpa using map_row_matrixNormalMeasure (0 : Mat 1 k) PosSemidef.one PosSemidef.one 0⟩
  have hmp_main : MeasurePreserving (fun Z : Mat k (n + 1) ↦ (splitFirstCols Z, splitLastCol Z))
      (stdGaussianMatrix k (n + 1)) ((stdGaussianMatrix k n).prod (multivariateGaussian 0
      (1 : Mat k k))) := (((⟨hm_tr, map_transpose_stdGaussianMatrix n k⟩ : MeasurePreserving
      Matrix.transpose _ _).prod hmp_right).comp ((measurePreserving_splitRows_stdGaussianMatrix
      n 1 k).comp ⟨hm_tr, map_transpose_stdGaussianMatrix k (n + 1)⟩)).congr
      ((measurable_splitFirstCols k n).prod (measurable_splitLastCol k n))
      (Eventually.of_forall fun _ ↦ Prod.ext (by ext; rfl) (by ext; rfl))
  have hmp1 := measurePreserving_fst.comp hmp_main
  have hmp2 := measurePreserving_snd.comp hmp_main
  have h1m : (stdGaussianMatrix k (n + 1)).map splitFirstCols = stdGaussianMatrix k n :=
    hmp1.map_eq
  have h2m : (stdGaussianMatrix k (n + 1)).map splitLastCol =
      multivariateGaussian 0 (1 : Mat k k) := hmp2.map_eq
  refine ⟨hmp_main, ?_, hmp1, hmp2⟩; rw [indepFun_iff_map_prod_eq_prod_map_map
    (measurable_splitFirstCols k n).aemeasurable (measurable_splitLastCol k n).aemeasurable,
    hmp_main.map_eq, ← h1m, ← h2m]

/-- Column-splitting algebra for `Z * Lᵀ`: `A_t = Z¹ L_nᵀ` and `b_t - A_t x^* = r̃_{n+1} Z²`
(`reblock_article.tex`, lines 848–849). -/
theorem splitLastCol_algebra {k n : ℕ} {Q L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : Q.PosSemidef) (hL_tri : L.IsLowerTriangular) (hLL : Q = L * Lᵀ)
    (hQn : (topLeftBlock Q).PosDef) (Z : Matrix (Fin k) (Fin (n + 1)) ℝ) :
    let L_n := L.submatrix Fin.castSucc Fin.castSucc; let L_a := L.submatrix Fin.castSucc id
    let ℓ_b := WithLp.toLp 2 (fun j : Fin (n + 1) ↦ L (Fin.last n) j)
    let xStar := gaussianStatLSSol Q; let r_tilde := ℓ_b - L_aᵀ.toEuclideanLin xStar
    (splitGaussianData (Z * Lᵀ)).1 = splitFirstCols Z * L_nᵀ ∧
    (splitGaussianData (Z * Lᵀ)).2 = WithLp.toLp 2 (Z *ᵥ ℓ_b.ofLp) ∧
    (splitGaussianData (Z * Lᵀ)).2 - (splitGaussianData (Z * Lᵀ)).1.toEuclideanLin xStar =
      r_tilde (Fin.last n) • splitLastCol Z := by
  intro L_n L_a ℓ_b xStar r_tilde
  obtain ⟨hcast, _, _, _⟩ := statResidual_props hQ hL_tri hLL hQn
  have hA : (splitGaussianData (Z * Lᵀ)).1 = splitFirstCols Z * L_nᵀ := by
    ext i r; simp [splitGaussianData, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_castSucc, splitFirstCols, L_n, isLowerTriangular_castSucc_last hL_tri r]
  have hb : (splitGaussianData (Z * Lᵀ)).2 = WithLp.toLp 2 (Z *ᵥ ℓ_b.ofLp) :=
    WithLp.ofLp_injective 2 <| by ext i; simp [splitGaussianData, Matrix.mul_apply,
      Matrix.transpose_apply, mulVec, dotProduct, ℓ_b]
  have hAx : (splitFirstCols Z * L_nᵀ).toEuclideanLin xStar = WithLp.toLp 2 (Z *ᵥ
      (L_aᵀ.toEuclideanLin xStar).ofLp) := WithLp.ofLp_injective 2 <| by
    ext i; rw [mul_toEuclideanLin_apply]; change (splitFirstCols Z *ᵥ (L_nᵀ.toEuclideanLin
      xStar).ofLp) i = (Z *ᵥ ((L.submatrix Fin.castSucc id)ᵀ.toEuclideanLin xStar).ofLp) i
    rw [toEuclideanLin_submatrix_transpose_snoc hL_tri xStar]
    simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      mul_zero, add_zero, splitFirstCols, Matrix.submatrix_apply, id_eq, L_n]
  refine ⟨hA, hb, WithLp.ofLp_injective 2 <| by
    ext i; rw [PiLp.sub_apply, hA, hb, hAx]
    change (Z *ᵥ ℓ_b.ofLp - Z *ᵥ (L_aᵀ.toEuclideanLin xStar).ofLp) i =
      r_tilde.ofLp (Fin.last n) * (splitLastCol Z).ofLp i
    rw [← mulVec_sub, show ℓ_b.ofLp - (L_aᵀ.toEuclideanLin xStar).ofLp = r_tilde.ofLp from rfl,
      mulVec, dotProduct, Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun j _ ↦ by
        rw [hcast j, mul_zero]), zero_add, mul_comm]; rfl⟩

private lemma measurable_pinv_mul_const {k n : ℕ} (M : Mat n n) :
    Measurable (fun Z : Mat k n ↦ (Z * M).pinv) :=
  (Matrix.measurable_pinv (m := k) (n := n)).comp
    (continuous_id'.matrix_mul continuous_const).measurable

section L2PinvNorm
open scoped Matrix.Norms.L2Operator

private lemma measurable_pinv_sq {k n : ℕ} (M : Mat n n) :
    Measurable (fun Z : Mat k n ↦ ‖(Z * M).pinv‖ ^ 2) :=
  ((continuous_pow 2).comp (continuous_norm (E := Mat n k))).measurable.comp
    (measurable_pinv_mul_const M)

private lemma c_smul_one_le_transpose_mul_self {n : ℕ} [NeZero n] {L : Mat n n} (hL : IsUnit L) :
    0 < (‖L⁻¹‖ ^ 2)⁻¹ ∧ (‖L⁻¹‖ ^ 2)⁻¹ • (1 : Mat n n) ≤ Lᵀ * L := by
  have hn : 0 < ‖L⁻¹‖ := by
    rw [l2_opNorm_inv_eq_inv_singularValues_pred hL]
    exact inv_pos.mpr (singularValues_pred_pos_of_isUnit hL)
  refine ⟨inv_pos.mpr (sq_pos_of_pos hn), Matrix.le_iff.mpr (posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by simp [IsHermitian, conjTranspose_eq_transpose_of_trivial], fun x ↦ ?_⟩)⟩
  let v : Vec n := WithLp.toLp 2 x; let y := L.toEuclideanLin v
  have hv_eq : v = L⁻¹.toEuclideanLin y := WithLp.ofLp_injective 2 <| by
    change x = L⁻¹ *ᵥ (L *ᵥ x)
    rw [mulVec_mulVec, nonsing_inv_mul L ((isUnit_iff_isUnit_det L).mp hL), one_mulVec]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hv_eq ▸ norm_toEuclideanLin_le L⁻¹ y) 2
  rw [mul_pow, ← inv_mul_le_iff₀ (sq_pos_of_pos hn)] at hsq
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    one_mulVec, show x ⬝ᵥ x = ‖v‖ ^ 2 by rw [← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial], show x ⬝ᵥ ((Lᵀ * L) *ᵥ x) =
      ‖y‖ ^ 2 by rw [← inner_transpose_mul_self_toEuclideanLin L v,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl]; linarith

/-- Wishart comparison bound `‖A⁺‖² ≤ c⁻¹ λ_min(B Bᵀ)⁻¹` when `c • (B Bᵀ) ≤ A Aᵀ` and both
Gram matrices are positive definite. -/
theorem l2_opNorm_pinv_sq_le_of_smul_le {k p n : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin p) ℝ} {c : ℝ} (hc : 0 < c) (hA : (A * Aᵀ).PosDef)
    (hB : (B * Bᵀ).PosDef) (hle : c • (B * Bᵀ) ≤ A * Aᵀ) :
    ‖A.pinv‖ ^ 2 ≤ c⁻¹ * (wishartMinEigenvalue (gramSym B))⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsmul_inv : (c • (B * Bᵀ))⁻¹ = c⁻¹ • (B * Bᵀ)⁻¹ := inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hB.isUnit)]
  have hnorm_le : ‖(A * Aᵀ)⁻¹‖ ≤ c⁻¹ * ‖(B * Bᵀ)⁻¹‖ := (l2OpNorm_le_of_le hA.inv.posSemidef
    (hsmul_inv ▸ (hB.smul hc).inv_le_inv hle)).trans_eq (by rw [norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr hc.le)])
  let S : Mat (m + 1) (m + 1) := CFC.sqrt (B * Bᵀ)⁻¹
  have hS_mul : Sᴴ * S = (B * Bᵀ)⁻¹ := by
    have : 0 ≤ (B * Bᵀ)⁻¹ := hB.inv.posSemidef.nonneg
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B * Bᵀ)⁻¹)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _
  have hsq := congrArg (· ^ 2) (l2_opNorm_cfcSqrt_inv_eq (W := gramSym B) hk (by simpa using hB))
  simp only [coe_gramSym, inv_pow, Real.sq_sqrt (wishartMinEigenvalue_pos (W := gramSym B)
    (by simpa using hB)).le] at hsq
  rw [show ‖A.pinv‖ ^ 2 = ‖(A * Aᵀ)⁻¹‖ by simpa using
    l2_opNorm_sq_eq_of_eq_transpose_mul_self (pinv_eq_of_posDef_mul_transpose hA).2.2.2.symm]
  refine hnorm_le.trans_eq ?_; rw [← hS_mul, l2_opNorm_conjTranspose_mul_self S, ← sq]
  exact congrArg (c⁻¹ * ·) hsq

/-- Square-integrability of `‖(Z₁ L_nᵀ)⁺‖` under `stdGaussianMatrix k n` when `1 ≤ k`,
`k + 2 ≤ n`, and `IsUnit L_n`. -/
theorem integrable_l2_opNorm_pinv_sq_stdGaussianMatrix_mul {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {L_n : Matrix (Fin n) (Fin n) ℝ} (hLn : IsUnit L_n) :
    (∀ᵐ Z₁ ∂stdGaussianMatrix k n, ((Z₁ * L_nᵀ) * (Z₁ * L_nᵀ)ᵀ).PosDef) ∧
    Integrable (fun Z₁ : Matrix (Fin k) (Fin n) ℝ ↦ ‖(Z₁ * L_nᵀ).pinv‖ ^ 2)
      (stdGaussianMatrix k n) := by
  have hk0 : NeZero k := ⟨by omega⟩; have hn0 : NeZero n := ⟨by omega⟩
  obtain ⟨hc_pos, hc_le⟩ := c_smul_one_le_transpose_mul_self hLn
  let c := (‖L_n⁻¹‖ ^ 2)⁻¹; let μ₀ := stdGaussianMatrix k n
  have hcomp_le (Z₁ : Mat k n) : c • (Z₁ * Z₁ᵀ) ≤ (Z₁ * L_nᵀ) * (Z₁ * L_nᵀ)ᵀ := by
    have hconj : (Z₁ * (L_nᵀ * L_n - c • 1) * Z₁ᴴ).PosSemidef :=
      (Matrix.le_iff.mp hc_le).mul_mul_conjTranspose_same Z₁
    rwa [Matrix.le_iff, ← show Z₁ * (L_nᵀ * L_n - c • 1) * Z₁ᴴ = (Z₁ * L_nᵀ) * (Z₁ * L_nᵀ)ᵀ -
      c • (Z₁ * Z₁ᵀ) by simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, transpose_mul,
        transpose_transpose, Matrix.mul_assoc]]
  have hae_zz := ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := n) (by omega)
  have hae_pd : ∀ᵐ Z₁ ∂μ₀, ((Z₁ * L_nᵀ) * (Z₁ * L_nᵀ)ᵀ).PosDef := by
    filter_upwards [hae_zz] with Z₁ hZ₁
    refine PosDef.of_dotProduct_mulVec_pos (by simpa only [conjTranspose_eq_transpose_of_trivial]
      using (posSemidef_self_mul_conjTranspose (Z₁ * L_nᵀ)).isHermitian) fun x hx ↦
      lt_of_lt_of_le ((hZ₁.smul hc_pos).re_dotProduct_pos hx) ?_
    simpa [star_trivial, RCLike.re_to_real, sub_mulVec, dotProduct_sub] using
      (Matrix.le_iff.mp (hcomp_le Z₁)).dotProduct_mulVec_nonneg x
  have hgram_int : Integrable (fun Z₁ ↦ c⁻¹ * (wishartMinEigenvalue (gramSym Z₁))⁻¹) μ₀ := by
    have hW := integrable_inv_minEigenvalue_nonsingularWishartMeasure (k := k) (p := n - k) hk
      (by omega)
    rw [show (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) by rw [← Nat.cast_add, Nat.add_sub_of_le
      (by omega)], ← map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (by omega)] at hW
    exact (hW.comp_measurable (measurable_gramSym k n)).const_mul c⁻¹
  refine ⟨hae_pd, hgram_int.mono' (measurable_pinv_sq L_nᵀ).aestronglyMeasurable ?_⟩
  filter_upwards [hae_zz, hae_pd] with Z₁ hZ₁ hA_pd
  simpa [c, Real.norm_of_nonneg (sq_nonneg _)] using
    l2_opNorm_pinv_sq_le_of_smul_le hk hc_pos hA_pd hZ₁ (hcomp_le Z₁)

private lemma splitLastCol_eval_moments (k n : ℕ) :
    (∀ j : Fin k, MemLp (fun Z : Mat k (n + 1) ↦ splitLastCol Z j) 2 (stdGaussianMatrix k (n + 1)))
    ∧ (∀ j : Fin k, ∫ Z : Mat k (n + 1), splitLastCol Z j ∂(stdGaussianMatrix k (n + 1)) = 0) ∧
    (∫ Z : Mat k (n + 1), ‖splitLastCol Z‖ ^ 2 ∂(stdGaussianMatrix k (n + 1)) = (k : ℝ)) := by
  let μ₁ := stdGaussianMatrix k (n + 1)
  have hmp (j : Fin k) : MeasurePreserving (fun Z : Mat k (n + 1) ↦ splitLastCol Z j) μ₁
      (gaussianReal 0 1) :=
    have h := (measurePreserving_eval_multivariateGaussian (PosSemidef.one (n := Fin k))
      (μ := (0 : Vec k)) (i := j)).comp
      (measurePreserving_splitLastCol_stdGaussianMatrix k n).2.2.2
    ⟨h.measurable, by simpa [Function.comp_def] using h.map_eq⟩
  have hmem (j : Fin k) : MemLp (fun Z : Mat k (n + 1) ↦ splitLastCol Z j) 2 μ₁ := by
    simpa only [Function.comp_def, id_eq] using (memLp_id_gaussianReal' 2 (by simp) (μ := 0)
      (v := 1)).comp_measurePreserving (hmp j)
  refine ⟨hmem, fun j ↦ (integral_of_mp_gaussianReal (hmp j)).1, ?_⟩
  rw [show (fun Z : Mat k (n + 1) ↦ ‖splitLastCol Z‖ ^ 2) = fun Z ↦ ∑ j : Fin k,
      splitLastCol Z j ^ 2 from funext fun Z ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs],
    integral_finsetSum Finset.univ fun j _ ↦ (hmem j).integrable_sq]
  simp [fun j ↦ (integral_of_mp_gaussianReal (hmp j)).2]

/-- Integrability and second-moment upper bound for
`‖(Z¹ L_nᵀ)⁺ (r_last • Z²)‖²` under `stdGaussianMatrix k (n + 1)`. -/
theorem pinv_smul_lastCol_integral_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {L_n : Matrix (Fin n) (Fin n) ℝ} (hLn : IsUnit L_n) (r_last : ℝ) :
    Integrable (fun Z : Matrix (Fin k) (Fin (n + 1)) ℝ ↦
      ‖(splitFirstCols Z * L_nᵀ).pinv.toEuclideanLin (r_last • splitLastCol Z)‖ ^ 2)
      (stdGaussianMatrix k (n + 1)) ∧
    ∫ Z : Matrix (Fin k) (Fin (n + 1)) ℝ,
      ‖(splitFirstCols Z * L_nᵀ).pinv.toEuclideanLin (r_last • splitLastCol Z)‖ ^ 2
      ∂(stdGaussianMatrix k (n + 1)) ≤
      (∫ Z₁ : Matrix (Fin k) (Fin n) ℝ,
        ‖(Z₁ * L_nᵀ).pinv‖ ^ 2 ∂(stdGaussianMatrix k n)) * (r_last ^ 2 * (k : ℝ)) := by
  have hsplit := measurePreserving_splitLastCol_stdGaussianMatrix k n
  obtain ⟨hmem_lc, _, hnorm_lc⟩ := splitLastCol_eval_moments k n
  have h1sq := integrable_comp_mp hsplit.2.2.1
    (integrable_l2_opNorm_pinv_sq_stdGaussianMatrix_mul hk hkn hLn).2
  have h2sq : Integrable (fun Z : Mat k (n + 1) ↦ r_last ^ 2 * ‖splitLastCol Z‖ ^ 2)
      (stdGaussianMatrix k (n + 1)) := by
    simpa only [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.norm_eq_abs, sq_abs] using
      integrable_finsetSum Finset.univ fun j _ ↦ (hmem_lc j).integrable_sq.const_mul (r_last ^ 2)
  have hind_sq := hsplit.2.1.comp (measurable_pinv_sq (k := k) L_nᵀ)
    ((continuous_const_mul (r_last ^ 2)).comp ((continuous_pow 2).comp continuous_norm)).measurable
  have hpt (Z : Mat k (n + 1)) : ‖(splitFirstCols Z * L_nᵀ).pinv.toEuclideanLin
      (r_last • splitLastCol Z)‖ ^ 2 ≤ ‖(splitFirstCols Z * L_nᵀ).pinv‖ ^ 2 *
        (r_last ^ 2 * ‖splitLastCol Z‖ ^ 2) := by
    simpa only [mul_pow, norm_smul, Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀
      (norm_nonneg _) (norm_toEuclideanLin_le (splitFirstCols Z * L_nᵀ).pinv
        (r_last • splitLastCol Z)) 2
  have hint_lhs := (hind_sq.integrable_mul h1sq h2sq).mono'
    (((continuous_pow 2).comp continuous_norm).measurable.comp (measurable_mat_mulVec
      ((measurable_pinv_mul_const L_nᵀ).comp (measurable_splitFirstCols k n))
      ((continuous_const_smul r_last).measurable.comp (measurable_splitLastCol k n))
      )).aestronglyMeasurable
    (Eventually.of_forall fun Z ↦ by
      dsimp only [Function.comp_def, Pi.mul_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt Z)
  refine ⟨hint_lhs, (integral_mono hint_lhs (hind_sq.integrable_mul h1sq h2sq) hpt).trans_eq ?_⟩
  rw [hind_sq.integral_mul_eq_mul_integral h1sq.aestronglyMeasurable h2sq.aestronglyMeasurable]
  simp only [Function.comp_def]; rw [integral_const_mul, hnorm_lc, ← integral_map
    hsplit.2.2.1.measurable.aemeasurable (measurable_pinv_sq (k := k) L_nᵀ).aestronglyMeasurable,
    hsplit.2.2.1.map_eq]

private lemma integral_pinv_splitFirst_smul_lastCol_eq_zero {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k + 2 ≤ n) {L_n : Mat n n} (hLn : IsUnit L_n) (r_last : ℝ) :
    Integrable (fun Z : Mat k (n + 1) ↦
      (splitFirstCols Z * L_nᵀ).pinv.toEuclideanLin (r_last • splitLastCol Z))
      (stdGaussianMatrix k (n + 1)) ∧ ∫ Z : Mat k (n + 1),
      (splitFirstCols Z * L_nᵀ).pinv.toEuclideanLin (r_last • splitLastCol Z)
      ∂(stdGaussianMatrix k (n + 1)) = 0 := by
  let μ₁ := stdGaussianMatrix k (n + 1)
  have hsplit := measurePreserving_splitLastCol_stdGaussianMatrix k n
  obtain ⟨hmem_lc, hmean_lc, _⟩ := splitLastCol_eval_moments k n
  have hg_int : Integrable (fun Z : Mat k (n + 1) ↦
      (splitFirstCols Z * L_nᵀ).pinv.toEuclideanLin (r_last • splitLastCol Z)) μ₁ :=
    ((integrable_const (1 : ℝ)).add (pinv_smul_lastCol_integral_le hk hkn hLn r_last).1).mono'
      (measurable_mat_mulVec ((measurable_pinv_mul_const L_nᵀ).comp
        (measurable_splitFirstCols k n)) ((continuous_const_smul r_last).measurable.comp
        (measurable_splitLastCol k n))).aestronglyMeasurable (Eventually.of_forall fun Z ↦ by
        dsimp; nlinarith [sq_nonneg (‖(splitFirstCols Z * L_nᵀ).pinv.toEuclideanLin
          (r_last • splitLastCol Z)‖ - 1)])
  let f₁ (i : Fin n) (j : Fin k) (Z : Mat k (n + 1)) := (splitFirstCols Z * L_nᵀ).pinv i j
  let f₂ (j : Fin k) (Z : Mat k (n + 1)) := splitLastCol Z j
  have h1_int (i : Fin n) (j : Fin k) : Integrable (f₁ i j) μ₁ :=
    integrable_comp_mp hsplit.2.2.1
      (((integrable_const (1 : ℝ)).add
        (integrable_l2_opNorm_pinv_sq_stdGaussianMatrix_mul hk hkn hLn).2).mono'
        (Matrix.measurable_apply.comp (measurable_pinv_mul_const L_nᵀ)).aestronglyMeasurable
        (Eventually.of_forall fun Z₁ ↦ (norm_apply_le_l2_opNorm _ i j).trans <| by
          dsimp; nlinarith [sq_nonneg (‖(Z₁ * L_nᵀ).pinv‖ - 1)]))
  have hind_ij (i : Fin n) (j : Fin k) : IndepFun (f₁ i j) (f₂ j) μ₁ := hsplit.2.1.comp
    ((Matrix.measurable_apply (i := i) (j := j)).comp (measurable_pinv_mul_const L_nᵀ))
    (measurable_euclidCoord measurable_id j)
  have hterm_int (i : Fin n) (j : Fin k) : Integrable (fun Z ↦ r_last * (f₁ i j Z * f₂ j Z)) μ₁ :=
    ((hind_ij i j).integrable_mul (h1_int i j) ((hmem_lc j).integrable one_le_two)).const_mul _
  refine ⟨hg_int, ?_⟩; ext i
  rw [← coordCLM_apply n i, ← (coordCLM n i).integral_comp_comm hg_int, show (fun Z ↦ coordCLM n i
      ((splitFirstCols Z * L_nᵀ).pinv.toEuclideanLin (r_last • splitLastCol Z))) = fun Z ↦
      ∑ j : Fin k, r_last * (f₁ i j Z * f₂ j Z) from funext fun Z ↦ by
        rw [coordCLM_apply]; change ((splitFirstCols Z * L_nᵀ).pinv *ᵥ
          (r_last • splitLastCol Z).ofLp) i = _; simp [f₁, f₂, mulVec, dotProduct, mul_left_comm],
    integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul, show (fun Z ↦ f₁ i j Z * f₂ j Z) = f₁ i j * f₂ j from rfl,
    (hind_ij i j).integral_mul_eq_mul_integral (h1_int i j).aestronglyMeasurable
      ((hmem_lc j).integrable one_le_two).aestronglyMeasurable, hmean_lc j, mul_zero, mul_zero]

end L2PinvNorm

private lemma stdGaussian_proj_integrable_and_eq {k n : ℕ} {Q L : Mat (n + 1) (n + 1)}
    (hQ : Q.PosSemidef) (hL_tri : L.IsLowerTriangular) (hLL : Q = L * Lᵀ)
    (hQn : (topLeftBlock Q).PosDef) (i j : Fin n) :
    let L_n := L.submatrix Fin.castSucc Fin.castSucc
    Integrable (fun Z : Mat k (n + 1) ↦ ((splitGaussianData (Z * Lᵀ)).1ᵀ * rbkMassMatrix k n
      (splitGaussianData (Z * Lᵀ)).1 * (splitGaussianData (Z * Lᵀ)).1) i j)
      (stdGaussianMatrix k (n + 1)) ∧ ∫ Z : Mat k (n + 1), ((splitGaussianData (Z * Lᵀ)).1ᵀ *
      rbkMassMatrix k n (splitGaussianData (Z * Lᵀ)).1 * (splitGaussianData (Z * Lᵀ)).1) i j
      ∂(stdGaussianMatrix k (n + 1)) = expectedGaussianProj k n L_n i j := by
  intro L_n; have hsplit := measurePreserving_splitLastCol_stdGaussianMatrix k n
  rw [show (fun Z : Mat k (n + 1) ↦ ((splitGaussianData (Z * Lᵀ)).1ᵀ * rbkMassMatrix k n
      (splitGaussianData (Z * Lᵀ)).1 * (splitGaussianData (Z * Lᵀ)).1) i j) = fun Z ↦
      projMat (splitFirstCols Z * L_nᵀ) i j from funext fun Z ↦ by rw [(splitLastCol_algebra
      hQ hL_tri hLL hQn Z).1, rbkMassMatrix_def, transpose_mul_self_mul_transpose_pinv]; rfl]
  refine ⟨integrable_comp_mp hsplit.2.2.1 (integrable_projMat_mul_transpose k n L_n i j), ?_⟩
  rw [← integral_map hsplit.2.2.1.measurable.aemeasurable
    (measurable_projMat_mul_const L_nᵀ i j).aestronglyMeasurable, hsplit.2.2.1.map_eq]; rfl

private lemma transfer_rowBlock_moment {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} {k n : ℕ} {Q L : Mat (n + 1) (n + 1)} (hLL : Q = L * Lᵀ)
    {D : Ω → Block k n} (hD_meas : Measurable D)
    (hD_law : HasLaw D (gaussianRowBlockMeasure k Q) μ) {φ : Block k n → E} (hφ : Measurable φ)
    (hZ_int : Integrable (fun Z : Mat k (n + 1) ↦ φ (splitGaussianData (Z * Lᵀ)))
      (stdGaussianMatrix k (n + 1))) :
    Integrable (fun ω ↦ φ (D ω)) μ ∧ ∫ ω, φ (D ω) ∂μ =
      ∫ Z : Mat k (n + 1), φ (splitGaussianData (Z * Lᵀ)) ∂(stdGaussianMatrix k (n + 1)) := by
  have hlaw := hD_law.map_eq.trans
    (map_mul_transpose_stdGaussianMatrix_eq_gaussianRowBlockMeasure k hLL).1.symm
  refine ⟨(integrable_map_measure (μ := μ) hφ.aestronglyMeasurable
      hD_meas.aemeasurable).mp (by rw [hlaw]; exact (integrable_map_measure
        (μ := stdGaussianMatrix k (n + 1)) hφ.aestronglyMeasurable
        (measurable_splitMul k L).aemeasurable).mpr hZ_int), ?_⟩
  rw [← integral_map hD_meas.aemeasurable hφ.aestronglyMeasurable, hlaw,
    integral_map (measurable_splitMul k L).aemeasurable hφ.aestronglyMeasurable]

private lemma measurable_rbkPinvRes (k n : ℕ) (xStar : Vec n) :
    Measurable (fun D : Block k n ↦ D.1.pinv.toEuclideanLin (D.2 - D.1.toEuclideanLin xStar)) :=
  measurable_mat_mulVec ((Matrix.measurable_pinv (m := k) (n := n)).comp measurable_fst)
    (measurable_snd.sub (measurable_mat_mulVec measurable_fst measurable_const))

/-- Borel measurability of the RBK weighted residual update step `D ↦ Aᵀ M(A)(b - A x^*)`. -/
theorem measurable_rbkBiasStep (k n : ℕ) (xStar : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun D : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
      (D.1ᵀ * rbkMassMatrix k n D.1).toEuclideanLin (D.2 - D.1.toEuclideanLin xStar)) := by
  simpa only [rbkMassMatrix_def, transpose_mul_self_mul_transpose_pinv] using
    measurable_rbkPinvRes k n xStar

/-- Borel measurability of the squared RBK residual step norm `D ↦ ‖A⁺(b - A x^*)‖²`. -/
theorem measurable_rbkVarStep (k n : ℕ) (xStar : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun D : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
      ‖D.1.pinv.toEuclideanLin (D.2 - D.1.toEuclideanLin xStar)‖ ^ 2) :=
  (continuous_norm.pow 2).measurable.comp (measurable_rbkPinvRes k n xStar)

/-- Moment, projection-expectation, zero-bias, and variance-representation conditions for any
sequence of blocks `D_seq` distributed according to `gaussianRowBlockMeasure k Q`. -/
theorem gaussianRBK_rowBlock_moment_conditions {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {Q L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : Q.PosSemidef) (hL_tri : L.IsLowerTriangular) (hLL : Q = L * Lᵀ)
    (hQn : (topLeftBlock Q).PosDef)
    {D_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k)}
    (hD_meas : ∀ t, Measurable (D_seq t))
    (hD_law : ∀ t, HasLaw (D_seq t) (gaussianRowBlockMeasure k Q) μ) :
    let L_n := L.submatrix Fin.castSucc Fin.castSucc; let xStar := gaussianStatLSSol Q
    let Pbar := expectedGaussianProj k n L_n
    let r_last := (WithLp.toLp 2 (fun j : Fin (n + 1) ↦ L (Fin.last n) j) -
      (L.submatrix Fin.castSucc id)ᵀ.toEuclideanLin xStar) (Fin.last n)
    (∀ t i j, Integrable (fun ω ↦
      ((D_seq t ω).1ᵀ * rbkMassMatrix k n (D_seq t ω).1 * (D_seq t ω).1) i j) μ) ∧
    (∀ t i j, ∫ ω, ((D_seq t ω).1ᵀ * rbkMassMatrix k n (D_seq t ω).1 * (D_seq t ω).1) i j ∂μ =
      Pbar i j) ∧
    (∀ t, Integrable (fun ω ↦ ((D_seq t ω).1ᵀ * rbkMassMatrix k n (D_seq t ω).1).toEuclideanLin
      ((D_seq t ω).2 - (D_seq t ω).1.toEuclideanLin xStar)) μ) ∧
    (∀ t, ∫ ω, ((D_seq t ω).1ᵀ * rbkMassMatrix k n (D_seq t ω).1).toEuclideanLin
      ((D_seq t ω).2 - (D_seq t ω).1.toEuclideanLin xStar) ∂μ = 0) ∧
    (∀ t, Integrable (fun ω ↦ ‖(D_seq t ω).1.pinv.toEuclideanLin
      ((D_seq t ω).2 - (D_seq t ω).1.toEuclideanLin xStar)‖ ^ 2) μ) ∧
    (∀ t, ∫ ω, ‖(D_seq t ω).1.pinv.toEuclideanLin
      ((D_seq t ω).2 - (D_seq t ω).1.toEuclideanLin xStar)‖ ^ 2 ∂μ =
      ∫ Z : Matrix (Fin k) (Fin (n + 1)) ℝ, ‖(splitFirstCols Z * L_nᵀ).pinv.toEuclideanLin
        (r_last • splitLastCol Z)‖ ^ 2 ∂(stdGaussianMatrix k (n + 1))) := by
  intro L_n xStar Pbar r_last
  have hLn_unit :=
    hQn.isUnit_of_eq_mul_transpose_self (posDef_topLeft_mul_transpose hL_tri hLL.symm)
  have hP_m (i j : Fin n) : Measurable (fun D : Block k n ↦
      (D.1ᵀ * rbkMassMatrix k n D.1 * D.1) i j) := by
    simpa only [rbkMassMatrix_def, transpose_mul_self_mul_transpose_pinv] using
      measurable_pinv_mul_self k n i j
  have hP_tr (t : ℕ) (i j : Fin n) := transfer_rowBlock_moment hLL (hD_meas t) (hD_law t)
    (hP_m i j) (stdGaussian_proj_integrable_and_eq hQ hL_tri hLL hQn i j).1
  have hbias_fn (Z : Mat k (n + 1)) : ((splitGaussianData (Z * Lᵀ)).1ᵀ * rbkMassMatrix k n
      (splitGaussianData (Z * Lᵀ)).1).toEuclideanLin ((splitGaussianData (Z * Lᵀ)).2 -
      (splitGaussianData (Z * Lᵀ)).1.toEuclideanLin xStar) = (splitFirstCols Z *
      L_nᵀ).pinv.toEuclideanLin (r_last • splitLastCol Z) := by
    have ha := splitLastCol_algebra hQ hL_tri hLL hQn Z
    rw [ha.2.2, ha.1, rbkMassMatrix_def, transpose_mul_self_mul_transpose_pinv]
  have hvar_fn (Z : Mat k (n + 1)) : ‖(splitGaussianData (Z * Lᵀ)).1.pinv.toEuclideanLin
      ((splitGaussianData (Z * Lᵀ)).2 - (splitGaussianData (Z * Lᵀ)).1.toEuclideanLin xStar)‖ ^ 2
      = ‖(splitFirstCols Z * L_nᵀ).pinv.toEuclideanLin (r_last • splitLastCol Z)‖ ^ 2 := by
    have ha := splitLastCol_algebra hQ hL_tri hLL hQn Z; rw [ha.2.2, ha.1]
  have hg_tr (t : ℕ) := transfer_rowBlock_moment hLL (hD_meas t) (hD_law t)
    (measurable_rbkBiasStep k n xStar) (by
      simp_rw [hbias_fn]; exact (integral_pinv_splitFirst_smul_lastCol_eq_zero hk hkn
        hLn_unit r_last).1)
  have hV_tr (t : ℕ) := transfer_rowBlock_moment hLL (hD_meas t) (hD_law t)
    (measurable_rbkVarStep k n xStar) (by
      simp_rw [hvar_fn]; exact (pinv_smul_lastCol_integral_le hk hkn hLn_unit r_last).1)
  refine ⟨fun t i j ↦ (hP_tr t i j).1, fun t i j ↦ (hP_tr t i j).2.trans
      (stdGaussian_proj_integrable_and_eq hQ hL_tri hLL hQn i j).2,
    fun t ↦ (hg_tr t).1, fun t ↦ (hg_tr t).2.trans (by simp_rw [hbias_fn]; exact
      (integral_pinv_splitFirst_smul_lastCol_eq_zero hk hkn hLn_unit r_last).2),
    fun t ↦ (hV_tr t).1, fun t ↦ (hV_tr t).2.trans (by simp_rw [hvar_fn])⟩

/-- All moment, projection-expectation, zero-bias, and step-variance integrability conditions for
Gaussian RBK (`reblock_article.tex`, lines 847–853). -/
theorem gaussianRBK_moment_conditions {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {Q L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : Q.PosSemidef) (hL_tri : L.IsLowerTriangular) (hLL : Q = L * Lᵀ)
    (hQn : (topLeftBlock Q).PosDef) {Z_seq : ℕ → Ω → Matrix (Fin k) (Fin (n + 1)) ℝ}
    (hind : iIndepFun Z_seq μ) (hZ_meas : ∀ t, Measurable (Z_seq t))
    (hZ_law : ∀ t, HasLaw (Z_seq t) (stdGaussianMatrix k (n + 1)) μ) :
    let L_n := L.submatrix Fin.castSucc Fin.castSucc
    let D_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) :=
      fun t ω ↦ splitGaussianData (Z_seq t ω * Lᵀ)
    let xStar := gaussianStatLSSol Q; let Pbar := expectedGaussianProj k n L_n
    (iIndepFun D_seq μ) ∧ (∀ t, Measurable (D_seq t)) ∧
    (∀ t i j, Integrable (fun ω ↦ ((D_seq t ω).1ᵀ * rbkMassMatrix k n (D_seq t ω).1 *
      (D_seq t ω).1) i j) μ) ∧ (∀ t i j, ∫ ω, ((D_seq t ω).1ᵀ * rbkMassMatrix k n
      (D_seq t ω).1 * (D_seq t ω).1) i j ∂μ = Pbar i j) ∧ (∀ t, Integrable (fun ω ↦
      ((D_seq t ω).1ᵀ * rbkMassMatrix k n (D_seq t ω).1).toEuclideanLin
      ((D_seq t ω).2 - (D_seq t ω).1.toEuclideanLin xStar)) μ) ∧ (∀ t, ∫ ω,
      ((D_seq t ω).1ᵀ * rbkMassMatrix k n (D_seq t ω).1).toEuclideanLin
      ((D_seq t ω).2 - (D_seq t ω).1.toEuclideanLin xStar) ∂μ = 0) ∧ (∀ t, Integrable (fun ω ↦
      ‖(D_seq t ω).1.pinv.toEuclideanLin ((D_seq t ω).2 - (D_seq t ω).1.toEuclideanLin xStar)‖ ^
      2) μ) := by
  intro L_n D_seq xStar Pbar
  have hD_meas (t : ℕ) : Measurable (D_seq t) := (measurable_splitMul k L).comp (hZ_meas t)
  have hm := gaussianRBK_rowBlock_moment_conditions hk hkn hQ hL_tri hLL hQn hD_meas
    fun t ↦ hasLaw_splitMul hLL (hZ_meas t) (hZ_law t)
  exact ⟨hind.comp (fun _ Z ↦ splitGaussianData (Z * Lᵀ)) (fun _ ↦ measurable_splitMul k L),
    hD_meas, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩

end RowBlockAndColumnSplit

end Papers.arxiv_2502_00882
