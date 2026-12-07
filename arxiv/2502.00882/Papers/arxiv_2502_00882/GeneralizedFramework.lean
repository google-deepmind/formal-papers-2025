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

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.PseudoinverseConditioning
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Generalized Randomized Block Least-Squares Framework (Section 2 & Appendix A)

This module formalizes the unified iterative least-squares framework of Section 2 and the
deterministic structural lemmas of Appendix A (`alg:gen`, `lemma:range`, `lemma:P`, and `lemma:res`)
from Goldshlager, Hu, and Lin (`arXiv:2502.00882v3`) using canonical `Mathlib`, `TauCeti`, and
`PaperLib` matrix, pseudoinverse, spectral, and Loewner-order carriers.

## Main declarations

* `Papers.arxiv_2502_00882.maxRowNormSq`: maximum squared Euclidean row norm `max_i ‖a_i‖^2`.
* `Papers.arxiv_2502_00882.genWeightMatrix`, `Papers.arxiv_2502_00882.genProjMatrix`,
  `Papers.arxiv_2502_00882.expectedWeightMatrix`,
  `Papers.arxiv_2502_00882.expectedProjMatrix`: step and expected weight/projection operators.
* `Papers.arxiv_2502_00882.weightedLSSol`, `Papers.arxiv_2502_00882.weightedResidual`:
  minimal-norm weighted least-squares solution `x^{(ρ)}` and residual `r^{(ρ)}`.
* `Papers.arxiv_2502_00882.genIterate`, `Papers.arxiv_2502_00882.randBlockIterate`,
  `Papers.arxiv_2502_00882.tailAverage`: generalized iterates and tail-averaged estimator.
* `Papers.arxiv_2502_00882.lsSol_mem_range_transpose`,
  `Papers.arxiv_2502_00882.weightedLSSol_mem_range_transpose`,
  `Papers.arxiv_2502_00882.genIterate_mem_range_transpose`: row-space invariance
  (`lemma:range`).
* `Papers.arxiv_2502_00882.inner_one_sub_pow_le_of_mem_range`,
  `Papers.arxiv_2502_00882.norm_one_sub_pow_le_of_mem_range`: contraction on `range(P̄)`
  (`lemma:P`).
* `Papers.arxiv_2502_00882.weightedResidual_norm_sq_le`,
  `Papers.arxiv_2502_00882.weightedLSSol_sub_lsSol_norm_le`: residual and bias bounds
  (`lemma:res`).

## Source correspondence

* `reblock_article.tex`: Section 2 and Appendix A,
  `arXiv:2502.00882v3`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix
open scoped BigOperators MatrixOrder InnerProductSpace RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2502_00882

/-! ### 1. Pseudoinverse identities, row-norm bounds, and Loewner bridge helpers -/

section Helpers

/-- Maximum squared Euclidean row norm `max_i ‖a_i‖^2` of a real matrix `A`. -/
def maxRowNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if hm : 0 < m then
    Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i : Fin m ↦ ∑ j : Fin n, (A i j) ^ 2)
  else 0

/-- Definitional expansion of `maxRowNormSq`. -/
theorem maxRowNormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    maxRowNormSq A =
      if hm : 0 < m then
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i : Fin m ↦ ∑ j : Fin n, (A i j) ^ 2)
      else 0 := by rfl

/-- `maxRowNormSq A` is nonnegative for every matrix `A`. -/
theorem maxRowNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ maxRowNormSq A := by
  rw [maxRowNormSq_def]; split_ifs with hm
  · exact (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans
      (Finset.le_sup' (fun i : Fin m ↦ ∑ j : Fin n, (A i j) ^ 2) (Finset.mem_univ ⟨0, hm⟩))
  · exact le_rfl

/-- Every row's squared Euclidean norm is bounded by `maxRowNormSq A`. -/
theorem row_norm_sq_le_maxRowNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ∑ j : Fin n, (A i j) ^ 2 ≤ maxRowNormSq A := by
  rw [maxRowNormSq_def]; split_ifs with hm
  · exact Finset.le_sup' (fun i' : Fin m ↦ ∑ j : Fin n, (A i' j) ^ 2) (Finset.mem_univ i)
  · exact absurd i.pos hm

/-- `maxRowNormSq A ≤ ‖A‖ ^ 2` for every real matrix `A`. -/
theorem maxRowNormSq_le_l2_opNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    maxRowNormSq A ≤ ‖A‖ ^ 2 := by
  rw [maxRowNormSq_def]; split_ifs with hm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    let ei : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
    have hrow : ∑ j : Fin n, (A i j) ^ 2 = ‖Aᵀ.toEuclideanLin ei‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (Aᵀ.toEuclideanLin ei) j = A i j := by
        simp [ei, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hj, Real.norm_eq_abs, sq_abs]
    rw [hrow]
    have hnorm : ‖Aᵀ.toEuclideanLin ei‖ ≤ ‖A‖ :=
      (Matrix.norm_toEuclideanLin_le Aᵀ ei).trans_eq (by
        rw [show ‖ei‖ = 1 by simp [ei, PiLp.norm_single], mul_one,
          ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose])
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  · exact sq_nonneg _

/-- Normal-equation pseudoinverse identity `Aᵀ * (A * Aᵀ).pinv = A.pinv` for real matrices. -/
theorem transpose_mul_self_mul_transpose_pinv {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    Aᵀ * (A * Aᵀ).pinv = A.pinv := by
  symm
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hB : A * Aᵀ * (A * Aᵀ).pinv * A = A := by
    ext i j
    have hmulVec (M : Matrix (Fin k) (Fin n) ℝ) : (M *ᵥ Pi.single j 1) i = M i j := by
      simp [Matrix.mulVec_single]
    have hv := congrArg (fun u : Fin k → ℝ ↦ u i)
      (Matrix.mul_mul_pinv_mul_mulVec_of_mem_range (Matrix.PosDef.one (n := Fin n)) A
        (Pi.single j 1))
    rw [Matrix.mul_one, ← Matrix.mulVec_mulVec] at hv
    have h1 : (A * Aᵀ) *ᵥ ((A * Aᵀ).pinv *ᵥ (A *ᵥ Pi.single j 1)) =
        (A * Aᵀ * (A * Aᵀ).pinv * A) *ᵥ Pi.single j 1 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1, hmulVec, hmulVec] at hv
    exact hv
  have hBt : (A * Aᵀ).pinvᵀ = (A * Aᵀ).pinv := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.pinv_conjTranspose]
    have hH : (A * Aᵀ)ᴴ = A * Aᵀ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hH]
  refine ⟨by simpa [Matrix.mul_assoc] using hB, ?_, ?_, ?_⟩
  · calc (Aᵀ * (A * Aᵀ).pinv) * A * (Aᵀ * (A * Aᵀ).pinv)
        = Aᵀ * ((A * Aᵀ).pinv * (A * Aᵀ) * (A * Aᵀ).pinv) := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * (A * Aᵀ).pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  · simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_pinv (A * Aᵀ)
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    have hsymm : (Aᵀ * (A * Aᵀ).pinv * A)ᵀ = Aᵀ * (A * Aᵀ).pinv * A := by
      simp [Matrix.transpose_mul, hBt, Matrix.mul_assoc]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using congrArg (fun M ↦ M i j) hsymm

/-- Identity `A.pinv * A * Aᵀ = Aᵀ` for real matrices, expressing `A.pinv ∘ A = id` on `range Aᵀ`.
-/
theorem pinv_mul_self_mul_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.pinv * A * Aᵀ = Aᵀ := by
  have ht : (A.pinv * A * Aᵀ)ᵀ = A := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hH : (A.pinv * A)ᵀ = A.pinv * A := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isHermitian_pinv_mul A).eq
    rw [hH, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  rw [← Matrix.transpose_transpose (A.pinv * A * Aᵀ), ht]

/-- Auxiliary eigenbasis of a real positive-semidefinite matrix `P` whose eigenvalues match
`P.toEuclideanLin.singularValues`. -/
theorem exists_orthonormalBasis_posSemidef_singularValues {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (μ : Fin n → ℝ),
      (∀ i, P.toEuclideanLin (e i) = μ i • e i) ∧
        (∀ i, 0 ≤ μ i) ∧
        (∀ i : Fin n, P.toEuclideanLin.singularValues i = μ i) := by
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hS : LinearMap.IsSymmetric P.toEuclideanLin :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hS.eigenvectorBasis hm
  let μ : Fin n → ℝ := hS.eigenvalues hm
  have heig (i : Fin n) : P.toEuclideanLin (e i) = μ i • e i :=
    hS.apply_eigenvectorBasis hm i
  have hnonneg (i : Fin n) : 0 ≤ μ i := by
    have h0 : 0 ≤ ⟪e i, P.toEuclideanLin (e i)⟫_ℝ := by
      have hdot := hP.dotProduct_mulVec_nonneg (e i).ofLp
      simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct_comm] using hdot
    rw [heig i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
      mul_one] at h0
    exact h0
  have hanti : Antitone (fun j : Fin n ↦ μ j ^ 2) := fun i j hij ↦
    pow_le_pow_left₀ (hnonneg j) (hS.eigenvalues_antitone hm hij) 2
  have hadj : LinearMap.adjoint P.toEuclideanLin = P.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hP.isHermitian.eq]
  have hgram (j : Fin n) :
      (LinearMap.adjoint P.toEuclideanLin ∘ₗ P.toEuclideanLin) (e j) = (μ j ^ 2) • e j := by
    rw [LinearMap.comp_apply, hadj, heig j, map_smul, heig j, smul_smul, ← sq]
  refine ⟨e, μ, heig, hnonneg, fun i ↦ ?_⟩
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis P.toEuclideanLin
    e hanti hgram i
  exact (sq_eq_sq₀ (P.toEuclideanLin.singularValues_nonneg i) (hnonneg i)).mp hsq

/- Note on upstream `MetricEquivalence` vs `LowRankPreconditioning` collision:
`PaperLib.Analysis.Matrix.MetricEquivalence` privately imports
`PaperLib.Analysis.Matrix.HermitianInverse` (which declares `Matrix.PosDef.maxEigenvalue_inv`),
while `PaperLib.Probability.RandomMatrix.GaussianSketchBounds` (imported in `GaussianRBKStat`)
privately imports `PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning` (which also
declares `Matrix.PosDef.maxEigenvalue_inv`). Since `Papers.arxiv_2502_00882` cannot edit
`PaperLib/` or import both simultaneously without failing the global duplicate-declaration
check, the small bridge helpers below connect `WeightedNorm` and `LowRankPreconditioning`
directly inside `Papers.arxiv_2502_00882`. -/

/-- Loewner monotonicity of Euclidean `ℓ₂` operator norm on `PosSemidef` matrices. -/
theorem l2OpNorm_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℝ} (hM : M.PosSemidef) (hle : M ≤ N) : ‖M‖ ≤ ‖N‖ := by
  have hN : N.PosSemidef := by
    simpa only [add_sub_cancel] using hM.add (Matrix.le_iff.mp hle)
  change ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖N.toEuclideanLin.toContinuousLinearMap‖
  rw [← hM.maxEigenvalue_eq_l2_opNorm, ← hN.maxEigenvalue_eq_l2_opNorm]
  exact Matrix.IsSymm.maxEigenvalue_le_of_le hM.isHermitian.isSymm hN.isHermitian.isSymm hle

/-- Upper quadratic bound `weightedNorm M x ^ 2 ≤ ‖M‖ * ‖x‖ ^ 2` for `M.PosSemidef`. -/
theorem weightedNorm_sq_le_l2_opNorm_mul_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm M x ^ 2 ≤ ‖M‖ * ‖x‖ ^ 2 := by
  rw [Matrix.weightedNorm_sq_of_posSemidef hM]
  calc ⟪x, M.toEuclideanLin x⟫_ℝ ≤ ‖x‖ * ‖M.toEuclideanLin x‖ := real_inner_le_norm x _
    _ ≤ ‖x‖ * (‖M‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le M x) (norm_nonneg x)
    _ = ‖M‖ * ‖x‖ ^ 2 := by ring

/-- Loewner upper bound `M ≤ c • 1` via Euclidean quadratic forms. -/
theorem le_smul_one_iff_forall_weightedNorm_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    M ≤ c • (1 : Matrix ι ι ℝ) ↔
      ∀ x : EuclideanSpace ℝ ι, Matrix.weightedNorm M x ^ 2 ≤ c * ‖x‖ ^ 2 := by
  have hsymm : (c • (1 : Matrix ι ι ℝ) - M).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, hM.isHermitian.isSymm.eq]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ x ↦ ?_, fun hquad ↦ ⟨hsymm, fun x ↦ ?_⟩⟩
  · have hx := hquad x.ofLp
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at hx
    have h1 : Matrix.weightedNorm M x ^ 2 = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
      rw [Matrix.weightedNorm_sq_of_posSemidef hM, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm]
      rfl
    have h2 : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [h1, h2]
    exact hx
  · have hx := hquad (WithLp.toLp 2 x)
    have h1 : Matrix.weightedNorm M (WithLp.toLp 2 x) ^ 2 = x ⬝ᵥ (M *ᵥ x) := by
      rw [Matrix.weightedNorm_sq_of_posSemidef hM, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm]
      rfl
    have h2 : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg]
    rw [h1, h2] at hx
    exact hx

/-- Inverse Euclidean operator norm `‖M⁻¹‖ = λ_min(M)⁻¹` for positive definite `M`. -/
theorem l2OpNorm_inv_eq_inv_minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ‖M⁻¹‖ = (hM.isHermitian.isSymm.minEigenvalue)⁻¹ := by
  change ‖M⁻¹.toEuclideanLin.toContinuousLinearMap‖ = _
  rw [← hM.inv.posSemidef.maxEigenvalue_eq_l2_opNorm, hM.maxEigenvalue_inv]

/-- Characterization `c ≤ λ_min(M) ↔ c • 1 ≤ M` for real symmetric `M`. -/
theorem le_minEigenvalue_iff_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {c : ℝ} {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    c ≤ hM.minEigenvalue ↔ c • (1 : Matrix ι ι ℝ) ≤ M := by
  have hsymm : (M - c • (1 : Matrix ι ι ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, hM.eq]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun hc ↦ ⟨hsymm, fun x ↦ ?_⟩, fun ⟨_, hx⟩ ↦ ?_⟩
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg]
    have hnn : 0 ≤ dotProduct x x := by
      simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    exact (mul_le_mul_of_nonneg_right hc hnn).trans (hM.minEigenvalue_mul_dotProduct_le x)
  · refine hM.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_
    have hx' := hx x
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at hx'
    exact hx'

private lemma norm_sq_le_l2_opNorm_inv_mul_weightedNorm_sq {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 ≤ ‖M⁻¹‖ * Matrix.weightedNorm M x ^ 2 := by
  have hmin_pos : 0 < hM.isHermitian.isSymm.minEigenvalue := hM.isSymm_minEigenvalue_pos
  have hray := hM.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le x.ofLp
  have h1 : Matrix.weightedNorm M x ^ 2 = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hM.posSemidef,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  have h2 : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  rw [l2OpNorm_inv_eq_inv_minEigenvalue hM, h1, h2]
  exact (le_inv_mul_iff₀ hmin_pos).mpr hray

/-- A positive-semidefinite matrix `P` satisfying `P ≤ 1` has `P.minPosSingularValue ≤ 1`. -/
theorem minPosSingularValue_le_one_of_posSemidef_le_one {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hPle : P ≤ 1) :
    P.minPosSingularValue ≤ 1 := by
  refine P.minPosSingularValue_le_opNorm.trans ?_
  have hnorm : ‖P‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := l2OpNorm_le_of_le hP hPle
  exact hnorm.trans Matrix.l2_opNorm_one_le

/-- Loewner order `M ≤ N` on Hermitian real matrices via Euclidean inner products. -/
theorem le_iff_forall_inner_toEuclideanLin_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian) :
    M ≤ N ↔
      ∀ x : EuclideanSpace ℝ ι, ⟪x, M.toEuclideanLin x⟫_ℝ ≤ ⟪x, N.toEuclideanLin x⟫_ℝ := by
  have hsymm : (N - M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hN.eq, hM.eq]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ x ↦ ?_, fun hquad ↦ ⟨hsymm, fun x ↦ ?_⟩⟩
  · have hx := hquad x.ofLp
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hx
    have hMeq : ⟪x, M.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    have hNeq : ⟪x, N.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ (N *ᵥ x.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    rwa [hMeq, hNeq]
  · have hx := hquad (WithLp.toLp 2 x)
    have hMeq : ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = x ⬝ᵥ (M *ᵥ x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    have hNeq : ⟪WithLp.toLp 2 x, N.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = x ⬝ᵥ (N *ᵥ x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    rw [hMeq, hNeq] at hx
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    exact hx

/-- Loewner monotonicity of squared weighted norms for positive-semidefinite matrices. -/
theorem weightedNorm_sq_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef) (hle : M ≤ N)
    (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm M x ^ 2 ≤ Matrix.weightedNorm N x ^ 2 := by
  rw [Matrix.weightedNorm_sq_of_posSemidef hM, Matrix.weightedNorm_sq_of_posSemidef hN]
  exact ((le_iff_forall_inner_toEuclideanLin_le hM.isHermitian hN.isHermitian).mp hle) x

end Helpers

/-! ### 2. Generalized iterative solver (`alg:gen`) -/

section GeneralizedAlg

/-- Step weight matrix `W(S) = S * M(Sᵀ A) * Sᵀ`, where `S : Matrix (Fin m) (Fin k) ℝ` encodes
`I_Sᵀ`. -/
def genWeightMatrix {m n k : ℕ} (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  S * M (Sᵀ * A) * Sᵀ

/-- Definitional expansion of `genWeightMatrix`. -/
theorem genWeightMatrix_def {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin k) ℝ) :
    genWeightMatrix M A S = S * M (Sᵀ * A) * Sᵀ := by rfl

/-- Step projection matrix `P(S) = (Sᵀ A)ᵀ * M(Sᵀ A) * (Sᵀ A)`. -/
def genProjMatrix {m n k : ℕ} (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Sᵀ * A)ᵀ * M (Sᵀ * A) * (Sᵀ * A)

/-- Definitional expansion of `genProjMatrix`. -/
theorem genProjMatrix_def {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin k) ℝ) :
    genProjMatrix M A S = (Sᵀ * A)ᵀ * M (Sᵀ * A) * (Sᵀ * A) := by rfl

/-- Matrix factorization `P(S) = Aᵀ * W(S) * A`. -/
theorem genProjMatrix_eq_transpose_mul_genWeightMatrix_mul {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin k) ℝ) :
    genProjMatrix M A S = Aᵀ * genWeightMatrix M A S * A := by
  rw [genProjMatrix_def, genWeightMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- If `M(Sᵀ A)` is positive semidefinite, then so is `genWeightMatrix M A S`. -/
theorem posSemidef_genWeightMatrix {m n k : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin m) (Fin k) ℝ}
    (hM : (M (Sᵀ * A)).PosSemidef) : (genWeightMatrix M A S).PosSemidef := by
  rw [genWeightMatrix_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.mul_mul_conjTranspose_same S

/-- If `M(Sᵀ A)` is positive semidefinite, then so is `genProjMatrix M A S`. -/
theorem posSemidef_genProjMatrix {m n k : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin m) (Fin k) ℝ}
    (hM : (M (Sᵀ * A)).PosSemidef) : (genProjMatrix M A S).PosSemidef := by
  rw [genProjMatrix_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.conjTranspose_mul_mul_same (Sᵀ * A)

/-- Expected weight matrix `W̄ = 𝔼_{S ∼ ρ}[W(S)]`. -/
def expectedWeightMatrix {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : PMF (Matrix (Fin m) (Fin k) ℝ)) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∑' S, (ρ S).toReal • genWeightMatrix M A S

/-- Definitional expansion of `expectedWeightMatrix`. -/
theorem expectedWeightMatrix_def {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : PMF (Matrix (Fin m) (Fin k) ℝ)) :
    expectedWeightMatrix M A ρ = ∑' S, (ρ S).toReal • genWeightMatrix M A S := by rfl

/-- Finite-sum form of `expectedWeightMatrix` when `ρ` has finite support. -/
theorem expectedWeightMatrix_eq_sum {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)}
    (hfin : ρ.support.Finite) :
    expectedWeightMatrix M A ρ = ∑ S ∈ hfin.toFinset, (ρ S).toReal • genWeightMatrix M A S := by
  rw [expectedWeightMatrix_def]
  exact PMF.tsum_smul_eq_sum_of_support_finite hfin _

/-- Expected projection matrix `P̄ = 𝔼_{S ∼ ρ}[P(S)]`. -/
def expectedProjMatrix {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : PMF (Matrix (Fin m) (Fin k) ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑' S, (ρ S).toReal • genProjMatrix M A S

/-- Definitional expansion of `expectedProjMatrix`. -/
theorem expectedProjMatrix_def {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : PMF (Matrix (Fin m) (Fin k) ℝ)) :
    expectedProjMatrix M A ρ = ∑' S, (ρ S).toReal • genProjMatrix M A S := by rfl

/-- Finite-sum form of `expectedProjMatrix` when `ρ` has finite support. -/
theorem expectedProjMatrix_eq_sum {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)}
    (hfin : ρ.support.Finite) :
    expectedProjMatrix M A ρ = ∑ S ∈ hfin.toFinset, (ρ S).toReal • genProjMatrix M A S := by
  rw [expectedProjMatrix_def]
  exact PMF.tsum_smul_eq_sum_of_support_finite hfin _

/-- Identity `P̄ = Aᵀ * W̄ * A` for finite-support distributions. -/
theorem expectedProjMatrix_eq_transpose_mul_expectedWeightMatrix_mul {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)}
    (hfin : ρ.support.Finite) :
    expectedProjMatrix M A ρ = Aᵀ * expectedWeightMatrix M A ρ * A := by
  rw [expectedProjMatrix_eq_sum M A hfin, expectedWeightMatrix_eq_sum M A hfin,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, genProjMatrix_eq_transpose_mul_genWeightMatrix_mul]

/-- `expectedWeightMatrix` is positive semidefinite when every `M(Sᵀ A)` on the support is. -/
theorem posSemidef_expectedWeightMatrix {m n k : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)}
    (hfin : ρ.support.Finite) (hM : ∀ S ∈ ρ.support, (M (Sᵀ * A)).PosSemidef) :
    (expectedWeightMatrix M A ρ).PosSemidef := by
  rw [expectedWeightMatrix_eq_sum M A hfin]
  refine Matrix.posSemidef_sum _ fun S hS ↦ ?_
  exact (posSemidef_genWeightMatrix (hM S (hfin.mem_toFinset.mp hS))).smul ENNReal.toReal_nonneg

/-- `expectedProjMatrix` is positive semidefinite when every `M(Sᵀ A)` on the support is. -/
theorem posSemidef_expectedProjMatrix {m n k : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)}
    (hfin : ρ.support.Finite) (hM : ∀ S ∈ ρ.support, (M (Sᵀ * A)).PosSemidef) :
    (expectedProjMatrix M A ρ).PosSemidef := by
  rw [expectedProjMatrix_eq_transpose_mul_expectedWeightMatrix_mul M A hfin]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_expectedWeightMatrix hfin hM).conjTranspose_mul_mul_same A

/-- Minimal-norm weighted least-squares solution `x^{(ρ)} = argmin_x ‖Ax - b‖_{W̄}^2`. -/
def weightedLSSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Wbar : Matrix (Fin m) (Fin m) ℝ) : EuclideanSpace ℝ (Fin n) :=
  ((CFC.sqrt Wbar * A).pinv).toEuclideanLin ((CFC.sqrt Wbar).toEuclideanLin b)

/-- Definitional expansion of `weightedLSSol`. -/
theorem weightedLSSol_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (Wbar : Matrix (Fin m) (Fin m) ℝ) :
    weightedLSSol A b Wbar =
      ((CFC.sqrt Wbar * A).pinv).toEuclideanLin ((CFC.sqrt Wbar).toEuclideanLin b) := by
  rfl

/-- Weighted residual `r^{(ρ)} = b - A x^{(ρ)}`. -/
def weightedResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Wbar : Matrix (Fin m) (Fin m) ℝ) : EuclideanSpace ℝ (Fin m) :=
  b - A.toEuclideanLin (weightedLSSol A b Wbar)

/-- Definitional expansion of `weightedResidual`. -/
theorem weightedResidual_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (Wbar : Matrix (Fin m) (Fin m) ℝ) :
    weightedResidual A b Wbar = b - A.toEuclideanLin (weightedLSSol A b Wbar) := by rfl

private lemma inner_cfcSqrt_self_eq {m : ℕ} {Wbar : Matrix (Fin m) (Fin m) ℝ}
    (hW : Wbar.PosSemidef) (y : EuclideanSpace ℝ (Fin m)) :
    ‖(CFC.sqrt Wbar).toEuclideanLin y‖ ^ 2 = ⟪y, Wbar.toEuclideanLin y⟫_ℝ := by
  have hsymm : (CFC.sqrt Wbar)ᴴ = CFC.sqrt Wbar :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Wbar)).isHermitian.eq
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hsymm, ← Matrix.mul_toEuclideanLin_apply,
    CFC.sqrt_mul_sqrt_self Wbar hW.nonneg]

/-- `weightedLSSol A b Wbar` minimizes the weighted quadratic objective `⟪Ax - b, W̄ (Ax - b)⟫`
and has minimal Euclidean norm among all minimizers. -/
theorem isLeast_weightedNormSq_weightedLSSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {Wbar : Matrix (Fin m) (Fin m) ℝ} (hW : Wbar.PosSemidef) :
    (∀ x : EuclideanSpace ℝ (Fin n),
      ⟪A.toEuclideanLin (weightedLSSol A b Wbar) - b,
          Wbar.toEuclideanLin (A.toEuclideanLin (weightedLSSol A b Wbar) - b)⟫_ℝ ≤
        ⟪A.toEuclideanLin x - b, Wbar.toEuclideanLin (A.toEuclideanLin x - b)⟫_ℝ) ∧
    (∀ x : EuclideanSpace ℝ (Fin n),
      (∀ y : EuclideanSpace ℝ (Fin n),
        ⟪A.toEuclideanLin x - b, Wbar.toEuclideanLin (A.toEuclideanLin x - b)⟫_ℝ ≤
          ⟪A.toEuclideanLin y - b, Wbar.toEuclideanLin (A.toEuclideanLin y - b)⟫_ℝ) →
      ‖weightedLSSol A b Wbar‖ ≤ ‖x‖) := by
  let A' := CFC.sqrt Wbar * A
  let b' := (CFC.sqrt Wbar).toEuclideanLin b
  have hsq (x : EuclideanSpace ℝ (Fin n)) :
      ‖A'.toEuclideanLin x - b'‖ ^ 2 =
        ⟪A.toEuclideanLin x - b, Wbar.toEuclideanLin (A.toEuclideanLin x - b)⟫_ℝ := by
    have hlin : A'.toEuclideanLin x - b' =
        (CFC.sqrt Wbar).toEuclideanLin (A.toEuclideanLin x - b) := by
      simp [A', b', Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, map_sub]
    rw [hlin, inner_cfcSqrt_self_eq hW]
  have hls : A'.IsLeastSquaresSol b' (weightedLSSol A b Wbar) := by
    simpa [weightedLSSol_def, A', b'] using Matrix.isLeastSquaresSol_pinv A' b'
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← hsq, ← hsq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hls x) 2
  · have hls_x : A'.IsLeastSquaresSol b' x := fun y ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hsq x, hsq y]
      exact hx y
    simpa [weightedLSSol_def, A', b'] using Matrix.norm_pinv_toEuclideanLin_le hls_x

/-- Weighted normal equation `Aᵀ W̄ r^{(ρ)} = 0`. -/
theorem transpose_mul_expectedWeightMatrix_mulVec_weightedResidual {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {Wbar : Matrix (Fin m) (Fin m) ℝ} (hW : Wbar.PosSemidef) :
    (Aᵀ * Wbar).toEuclideanLin (weightedResidual A b Wbar) = 0 := by
  let A' := CFC.sqrt Wbar * A
  let b' := (CFC.sqrt Wbar).toEuclideanLin b
  have hls : A'.IsLeastSquaresSol b' (weightedLSSol A b Wbar) := by
    simpa [weightedLSSol_def, A', b'] using Matrix.isLeastSquaresSol_pinv A' b'
  have hnorm := (Matrix.isLeastSquaresSol_iff_normal_eq).mp hls
  have hsqrt : (CFC.sqrt Wbar)ᴴ * CFC.sqrt Wbar = Wbar := by
    rw [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Wbar)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self Wbar hW.nonneg]
  have hleft : A'ᴴ * A' = Aᵀ * Wbar * A := by
    calc (CFC.sqrt Wbar * A)ᴴ * (CFC.sqrt Wbar * A)
        = Aᵀ * ((CFC.sqrt Wbar)ᴴ * CFC.sqrt Wbar) * A := by
          simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
      _ = Aᵀ * Wbar * A := by rw [hsqrt]
  have hright : A'ᴴ * CFC.sqrt Wbar = Aᵀ * Wbar := by
    calc (CFC.sqrt Wbar * A)ᴴ * CFC.sqrt Wbar
        = Aᵀ * ((CFC.sqrt Wbar)ᴴ * CFC.sqrt Wbar) := by
          simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
      _ = Aᵀ * Wbar := by rw [hsqrt]
  rw [weightedResidual_def, map_sub]
  have h1 : (Aᵀ * Wbar).toEuclideanLin (A.toEuclideanLin (weightedLSSol A b Wbar)) =
      (A'ᴴ * A').toEuclideanLin (weightedLSSol A b Wbar) := by
    simp only [hleft, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have h2 : (Aᵀ * Wbar).toEuclideanLin b = A'ᴴ.toEuclideanLin b' := by
    simp only [b', Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      hright]
  rw [h1, h2, hnorm, sub_self]

/-- General random-block iteration `x_{t+1} = x_t + A_tᵀ M(A_t) (b_t - A_t x_t)`. -/
def randBlockIterate {Ω : Type*} {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → Ω → EuclideanSpace ℝ (Fin n)
  | 0, _ => x₀
  | t + 1, ω =>
    let Z := Z_seq t ω
    let x := randBlockIterate M Z_seq x₀ t ω
    x + (Z.1ᵀ * M Z.1).toEuclideanLin (Z.2 - Z.1.toEuclideanLin x)

@[simp]
theorem randBlockIterate_zero {Ω : Type*} {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    randBlockIterate M Z_seq x₀ 0 ω = x₀ := by rfl

@[simp]
theorem randBlockIterate_succ {Ω : Type*} {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) (ω : Ω) :
    randBlockIterate M Z_seq x₀ (t + 1) ω =
      let Z := Z_seq t ω
      let x := randBlockIterate M Z_seq x₀ t ω
      x + (Z.1ᵀ * M Z.1).toEuclideanLin (Z.2 - Z.1.toEuclideanLin x) := by rfl

/-- Generalized iterative solver (`alg:gen`) iterates `x_t`. -/
def genIterate {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
  randBlockIterate M (fun s ω ↦ ((S_seq s ω)ᵀ * A, WithLp.toLp 2 ((S_seq s ω)ᵀ *ᵥ b.ofLp))) x₀

/-- Definitional expansion of `genIterate`. -/
theorem genIterate_def {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) :
    genIterate M A b x₀ S_seq = randBlockIterate M
      (fun s ω ↦ ((S_seq s ω)ᵀ * A, WithLp.toLp 2 ((S_seq s ω)ᵀ *ᵥ b.ofLp))) x₀ := by rfl

@[simp]
theorem genIterate_zero {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) (ω : Ω) :
    genIterate M A b x₀ S_seq 0 ω = x₀ := by rfl

@[simp]
theorem genIterate_succ {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ)
    (t : ℕ) (ω : Ω) :
    genIterate M A b x₀ S_seq (t + 1) ω =
      let S := S_seq t ω
      let x := genIterate M A b x₀ S_seq t ω
      x + ((Sᵀ * A)ᵀ * M (Sᵀ * A)).toEuclideanLin
        (WithLp.toLp 2 (Sᵀ *ᵥ b.ofLp) - (Sᵀ * A).toEuclideanLin x) := by
  rfl

/-- Centered step error decomposition `x_{t+1} - x_* = (1 - P_t)(x_t - x_*) + A_tᵀ M(A_t) r_t`. -/
theorem randBlockIterate_sub_eq {Ω : Type*} {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k))
    (x₀ xStar : EuclideanSpace ℝ (Fin n)) (t : ℕ) (ω : Ω) :
    randBlockIterate M Z_seq x₀ (t + 1) ω - xStar =
      (1 - (Z_seq t ω).1ᵀ * M (Z_seq t ω).1 * (Z_seq t ω).1).toEuclideanLin
          (randBlockIterate M Z_seq x₀ t ω - xStar) +
        ((Z_seq t ω).1ᵀ * M (Z_seq t ω).1).toEuclideanLin
          ((Z_seq t ω).2 - (Z_seq t ω).1.toEuclideanLin xStar) := by
  rw [randBlockIterate_succ]
  dsimp only
  set A_t := (Z_seq t ω).1
  set b_t := (Z_seq t ω).2
  set x_t := randBlockIterate M Z_seq x₀ t ω
  apply WithLp.ofLp_injective 2
  simp [A_t, b_t, x_t, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  abel

/-- Tail-averaged estimator `x̄_T = (T - T_b)⁻¹ ∑_{t=T_b+1}^T x_t`. -/
def tailAverage {Ω : Type*} {n : ℕ} (x : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (Tb T : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  ((T - Tb : ℕ) : ℝ)⁻¹ • ∑ t ∈ Finset.Ioc Tb T, x t ω

/-- Definitional expansion of `tailAverage`. -/
theorem tailAverage_def {Ω : Type*} {n : ℕ} (x : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (Tb T : ℕ) (ω : Ω) :
    tailAverage x Tb T ω = ((T - Tb : ℕ) : ℝ)⁻¹ • ∑ t ∈ Finset.Ioc Tb T, x t ω := by rfl

end GeneralizedAlg

/-! ### 3. Row-space invariance (`lemma:range`), contraction (`lemma:P`), and bias (`lemma:res`) -/

section DeterministicAppendixA

/-- The ordinary least-squares solution `x^* = A⁺ b` belongs to `range(Aᵀ)` (`lemma:range`). -/
theorem lsSol_mem_range_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    A.pinv.toEuclideanLin b ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  have hpinv : A.pinv = Aᵀ * (A.pinvᵀ * A.pinv) := by
    calc A.pinv = (A.pinv * A) * A.pinv := (Matrix.pinv_mul_self_mul_pinv A).symm
      _ = (A.pinv * A)ᴴ * A.pinv := by rw [(Matrix.isHermitian_pinv_mul A).eq]
      _ = Aᵀ * (A.pinvᵀ * A.pinv) := by
        simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  refine ⟨(A.pinvᵀ * A.pinv).toEuclideanLin b, ?_⟩
  conv_rhs => rw [hpinv]
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]

/-- The weighted least-squares solution `x^{(ρ)}` belongs to `range(Aᵀ)` (`lemma:range`). -/
theorem weightedLSSol_mem_range_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (Wbar : Matrix (Fin m) (Fin m) ℝ) :
    weightedLSSol A b Wbar ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [weightedLSSol_def]
  obtain ⟨y, hy⟩ := lsSol_mem_range_transpose (CFC.sqrt Wbar * A) ((CFC.sqrt Wbar).toEuclideanLin b)
  refine ⟨(CFC.sqrt Wbar)ᵀ.toEuclideanLin y, ?_⟩
  rw [← hy, Matrix.transpose_mul, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same]

/-- Row-space invariance for `alg:gen`: if `x₀ ∈ range(Aᵀ)`, then `x_t ∈ range(Aᵀ)` for all `t`
(`lemma:range`). -/
theorem genIterate_mem_range_transpose {Ω : Type*} {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℕ) (ω : Ω) :
    genIterate M A b x₀ S_seq t ω ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  induction t with
  | zero => exact hx₀
  | succ t ih =>
    rw [genIterate_succ]
    refine Submodule.add_mem _ ih ?_
    set S := S_seq t ω
    set v := WithLp.toLp 2 (Sᵀ *ᵥ b.ofLp) - (Sᵀ * A).toEuclideanLin (genIterate M A b x₀ S_seq t ω)
    have hfac : (Sᵀ * A)ᵀ * M (Sᵀ * A) = Aᵀ * (S * M (Sᵀ * A)) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    refine ⟨(S * M (Sᵀ * A)).toEuclideanLin v, ?_⟩
    rw [hfac, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]

/-- `range(P̄) ⊆ range(Aᵀ)` whenever `ρ` has finite support. -/
theorem range_expectedProjMatrix_subset_range_transpose {m n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)}
    (hfin : ρ.support.Finite) :
    LinearMap.range (expectedProjMatrix M A ρ).toEuclideanLin ≤
      LinearMap.range Aᵀ.toEuclideanLin := by
  rintro _ ⟨x, rfl⟩
  rw [expectedProjMatrix_eq_transpose_mul_expectedWeightMatrix_mul M A hfin]
  refine ⟨(expectedWeightMatrix M A ρ * A).toEuclideanLin x, ?_⟩
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.mul_assoc]

private lemma one_sub_pow_eigenbasis {n : ℕ} {Pbar : Matrix (Fin n) (Fin n) ℝ}
    {e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {μ : Fin n → ℝ}
    (heig : ∀ i, Pbar.toEuclideanLin (e i) = μ i • e i) (s : ℕ) (i : Fin n) :
    ((1 - Pbar) ^ s).toEuclideanLin (e i) = ((1 - μ i) ^ s) • e i := by
  induction s with
  | zero => simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  | succ s ih =>
    rw [pow_succ', Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    change (1 - Pbar).toEuclideanLin (((1 - Pbar) ^ s).toEuclideanLin (e i)) = _
    have h1P : (1 - Pbar).toEuclideanLin (e i) = (1 - μ i) • e i := by
      rw [sub_smul, one_smul, ← heig i]
      apply WithLp.ofLp_injective 2
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [ih, map_smul, h1P, smul_smul, ← pow_succ]

private lemma coeff_eigenbasis_eq_zero_of_eigenvalue_zero {n : ℕ} {Pbar : Matrix (Fin n) (Fin n) ℝ}
    (hP : Pbar.PosSemidef) {e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {μ : Fin n → ℝ} (heig : ∀ i, Pbar.toEuclideanLin (e i) = μ i • e i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.range Pbar.toEuclideanLin)
    {i : Fin n} (hμ : μ i = 0) : ⟪e i, x⟫_ℝ = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hP.isHermitian.eq, heig i, hμ, zero_smul, inner_zero_left]

private lemma eigenval_bounds_of_posSemidef_le_one {n : ℕ} {Pbar : Matrix (Fin n) (Fin n) ℝ}
    (hPle : Pbar ≤ 1)
    {e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {μ : Fin n → ℝ}
    (heig : ∀ i, Pbar.toEuclideanLin (e i) = μ i • e i)
    (hsv : ∀ i : Fin n, Pbar.toEuclideanLin.singularValues i = μ i)
    {i : Fin n} (hpos : 0 < μ i) :
    Pbar.minPosSingularValue ≤ μ i ∧ μ i ≤ 1 := by
  have hPne : Pbar ≠ 0 := fun h0 ↦ hpos.ne' (by simpa [h0] using (hsv i).symm)
  have hmin : Pbar.minPosSingularValue ≤ μ i := by
    rw [← hsv i]
    exact (Matrix.isLeast_minPosSingularValue hPne).2 ⟨⟨i, rfl⟩, (hsv i).symm ▸ hpos⟩
  have hle1 : μ i ≤ 1 := by
    have hquad := (Matrix.le_iff.mp hPle).dotProduct_mulVec_nonneg (e i).ofLp
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg] at hquad
    have h1 : ⟪e i, Pbar.toEuclideanLin (e i)⟫_ℝ = (e i).ofLp ⬝ᵥ (Pbar *ᵥ (e i).ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    have h2 : ⟪e i, e i⟫_ℝ = (e i).ofLp ⬝ᵥ (e i).ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [← h1, ← h2, heig i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i,
      one_pow, mul_one] at hquad
    exact hquad
  exact ⟨hmin, hle1⟩

private lemma parseval_one_sub_pow {n : ℕ} {Pbar : Matrix (Fin n) (Fin n) ℝ}
    {e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {μ : Fin n → ℝ}
    (heig : ∀ i, Pbar.toEuclideanLin (e i) = μ i • e i)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℕ) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ⟪e i, x⟫_ℝ ^ 2 ∧
    ⟪x, ((1 - Pbar) ^ s).toEuclideanLin x⟫_ℝ = ∑ i : Fin n, (1 - μ i) ^ s * ⟪e i, x⟫_ℝ ^ 2 ∧
    ‖((1 - Pbar) ^ s).toEuclideanLin x‖ ^ 2 =
      ∑ i : Fin n, ((1 - μ i) ^ s) ^ 2 * ⟪e i, x⟫_ℝ ^ 2 := by
  have hx_exp : x = ∑ i : Fin n, ⟪e i, x⟫_ℝ • e i := (e.sum_repr' x).symm
  have hlin : ((1 - Pbar) ^ s).toEuclideanLin x =
      ∑ i : Fin n, (⟪e i, x⟫_ℝ * (1 - μ i) ^ s) • e i := by
    conv_lhs => rw [hx_exp]
    simp_rw [map_sum, map_smul, one_sub_pow_eigenbasis heig s, smul_smul]
  have hon := orthonormal_iff_ite.mp e.orthonormal
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin n, ⟪e i, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hx_exp]
    simp_rw [inner_sum, sum_inner, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, hon, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ← sq]
  have hquad : ⟪x, ((1 - Pbar) ^ s).toEuclideanLin x⟫_ℝ =
      ∑ i : Fin n, (1 - μ i) ^ s * ⟪e i, x⟫_ℝ ^ 2 := by
    rw [show ⟪x, ((1 - Pbar) ^ s).toEuclideanLin x⟫_ℝ =
        ⟪∑ i : Fin n, ⟪e i, x⟫_ℝ • e i, ∑ i : Fin n, (⟪e i, x⟫_ℝ * (1 - μ i) ^ s) • e i⟫_ℝ by
      rw [← hx_exp, ← hlin]]
    simp_rw [inner_sum, sum_inner, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, hon, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlin_sq : ‖((1 - Pbar) ^ s).toEuclideanLin x‖ ^ 2 =
      ∑ i : Fin n, ((1 - μ i) ^ s) ^ 2 * ⟪e i, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hlin]
    simp_rw [inner_sum, sum_inner, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, hon, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact ⟨hnorm_sq, hquad, hlin_sq⟩

/-- Contraction bound on `range(P̄)`: `⟪x, (I - P̄)^s x⟫ ≤ (1 - α)^s ‖x‖^2` (`lemma:P`). -/
theorem inner_one_sub_pow_le_of_mem_range {n : ℕ} {Pbar : Matrix (Fin n) (Fin n) ℝ}
    (hP : Pbar.PosSemidef) (hPle : Pbar ≤ 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.range Pbar.toEuclideanLin) (s : ℕ) :
    ⟪x, ((1 - Pbar) ^ s).toEuclideanLin x⟫_ℝ ≤ (1 - Pbar.minPosSingularValue) ^ s * ‖x‖ ^ 2 := by
  obtain ⟨e, μ, heig, hnonneg, hsv⟩ := exists_orthonormalBasis_posSemidef_singularValues hP
  obtain ⟨hnorm_sq, hquad, _⟩ := parseval_one_sub_pow heig x s
  rw [hquad, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hnonneg i) with hμ0 | hμpos
  · simp [coeff_eigenbasis_eq_zero_of_eigenvalue_zero hP heig hx hμ0.symm]
  · obtain ⟨hlo, hhi⟩ := eigenval_bounds_of_posSemidef_le_one hPle heig hsv hμpos
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hhi)
      (sub_le_sub_left hlo 1) s) (sq_nonneg _)

/-- Euclidean norm contraction bound on `range(P̄)`:
`‖(I - P̄)^s x‖ ≤ (1 - α)^s ‖x‖` (`lemma:P`). -/
theorem norm_one_sub_pow_le_of_mem_range {n : ℕ} {Pbar : Matrix (Fin n) (Fin n) ℝ}
    (hP : Pbar.PosSemidef) (hPle : Pbar ≤ 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.range Pbar.toEuclideanLin) (s : ℕ) :
    ‖((1 - Pbar) ^ s).toEuclideanLin x‖ ≤ (1 - Pbar.minPosSingularValue) ^ s * ‖x‖ := by
  have hα_le : Pbar.minPosSingularValue ≤ 1 :=
    minPosSingularValue_le_one_of_posSemidef_le_one hP hPle
  have h1α : 0 ≤ (1 - Pbar.minPosSingularValue) ^ s := pow_nonneg (sub_nonneg.mpr hα_le) s
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h1α (norm_nonneg _))).mp ?_
  obtain ⟨e, μ, heig, hnonneg, hsv⟩ := exists_orthonormalBasis_posSemidef_singularValues hP
  obtain ⟨hnorm_sq, _, hlin_sq⟩ := parseval_one_sub_pow heig x s
  rw [hlin_sq, mul_pow, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hnonneg i) with hμ0 | hμpos
  · simp [coeff_eigenbasis_eq_zero_of_eigenvalue_zero hP heig hx hμ0.symm]
  · obtain ⟨hlo, hhi⟩ := eigenval_bounds_of_posSemidef_le_one hPle heig hsv hμpos
    have hpow : (1 - μ i) ^ s ≤ (1 - Pbar.minPosSingularValue) ^ s :=
      pow_le_pow_left₀ (sub_nonneg.mpr hhi) (sub_le_sub_left hlo 1) s
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hhi) s) hpow 2) (sq_nonneg _)

/-- Weighted residual norm bound `‖r^{(ρ)}‖^2 ≤ κ(W̄) * ‖r‖^2` when `W̄ ≻ 0` (`lemma:res`). -/
theorem weightedResidual_norm_sq_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {Wbar : Matrix (Fin m) (Fin m) ℝ} (hW : Wbar.PosDef) :
    ‖weightedResidual A b Wbar‖ ^ 2 ≤
      Wbar.l2CondNumber * ‖b - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖ ^ 2 := by
  by_cases hm : 0 < m
  · have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let xStar := A.pinv.toEuclideanLin b
    let xRho := weightedLSSol A b Wbar
    let r := b - A.toEuclideanLin xStar
    let rRho := weightedResidual A b Wbar
    have h1 := norm_sq_le_l2_opNorm_inv_mul_weightedNorm_sq hW rRho
    have hopt := (isLeast_weightedNormSq_weightedLSSol A b hW.posSemidef).1 xStar
    have hrRho_w : Matrix.weightedNorm Wbar rRho ^ 2 =
        ⟪A.toEuclideanLin xRho - b, Wbar.toEuclideanLin (A.toEuclideanLin xRho - b)⟫_ℝ := by
      rw [Matrix.weightedNorm_sq_of_posSemidef hW.posSemidef]
      have hneg : rRho = -(A.toEuclideanLin xRho - b) := by
        simp [rRho, weightedResidual_def, xRho]
      rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    have hr_w : Matrix.weightedNorm Wbar r ^ 2 =
        ⟪A.toEuclideanLin xStar - b, Wbar.toEuclideanLin (A.toEuclideanLin xStar - b)⟫_ℝ := by
      rw [Matrix.weightedNorm_sq_of_posSemidef hW.posSemidef]
      have hneg : r = -(A.toEuclideanLin xStar - b) := by simp [r]
      rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    have h2 : Matrix.weightedNorm Wbar rRho ^ 2 ≤ Matrix.weightedNorm Wbar r ^ 2 := by
      rw [hrRho_w, hr_w]; exact hopt
    have h3 := weightedNorm_sq_le_l2_opNorm_mul_norm_sq hW.posSemidef r
    calc ‖rRho‖ ^ 2 ≤ ‖Wbar⁻¹‖ * Matrix.weightedNorm Wbar rRho ^ 2 := h1
      _ ≤ ‖Wbar⁻¹‖ * Matrix.weightedNorm Wbar r ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ ‖Wbar⁻¹‖ * (‖Wbar‖ * ‖r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = Wbar.l2CondNumber * ‖r‖ ^ 2 := by rw [Matrix.l2CondNumber_def]; ring
  · have _ : IsEmpty (Fin m) := ⟨fun i ↦ hm (Fin.pos i)⟩
    have hr0 : weightedResidual A b Wbar = 0 := Subsingleton.elim _ _
    have hr1 : b - A.toEuclideanLin (A.pinv.toEuclideanLin b) = 0 := Subsingleton.elim _ _
    simp [hr0, hr1]

/-- Bias norm bound `‖x^{(ρ)} - x^*‖ ≤ √(κ(W̄) - 1) * ‖A⁺‖ * ‖r‖` when `W̄ ≻ 0` (`lemma:res`). -/
theorem weightedLSSol_sub_lsSol_norm_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {Wbar : Matrix (Fin m) (Fin m) ℝ} (hW : Wbar.PosDef) :
    ‖weightedLSSol A b Wbar - A.pinv.toEuclideanLin b‖ ≤
      Real.sqrt (Wbar.l2CondNumber - 1) * ‖A.pinv‖ *
        ‖b - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖ := by
  let xStar := A.pinv.toEuclideanLin b
  let xRho := weightedLSSol A b Wbar
  let r := b - A.toEuclideanLin xStar
  let rRho := weightedResidual A b Wbar
  have hsplit : rRho = A.toEuclideanLin (xStar - xRho) + r := by
    simp only [rRho, weightedResidual_def, r, xRho, xStar, map_sub]; abel
  have horth : ⟪A.toEuclideanLin (xStar - xRho), r⟫_ℝ = 0 := by
    have hnorm := (Matrix.isLeastSquaresSol_iff_normal_eq).mp (Matrix.isLeastSquaresSol_pinv A b)
    have hAr : Aᵀ.toEuclideanLin r = 0 := by
      have hnorm' : (Aᵀ * A).toEuclideanLin xStar = Aᵀ.toEuclideanLin b := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hnorm
      simp only [r, map_sub, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same] at hnorm' ⊢
      rw [hnorm', sub_self]
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hAr, inner_zero_right]
  have hpyth : ‖rRho‖ ^ 2 = ‖A.toEuclideanLin (xRho - xStar)‖ ^ 2 + ‖r‖ ^ 2 := by
    rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
      show A.toEuclideanLin (xStar - xRho) = -A.toEuclideanLin (xRho - xStar) by
        rw [← map_neg, neg_sub], norm_neg]
  have hArho : ‖A.toEuclideanLin (xRho - xStar)‖ ^ 2 ≤ (Wbar.l2CondNumber - 1) * ‖r‖ ^ 2 := by
    have hres := weightedResidual_norm_sq_le A b hW
    dsimp [rRho, r] at hres hpyth
    linarith
  have hsub_rng : xRho - xStar ∈ LinearMap.range Aᵀ.toEuclideanLin :=
    Submodule.sub_mem _ (weightedLSSol_mem_range_transpose A b Wbar) (lsSol_mem_range_transpose A b)
  have hrecov : A.pinv.toEuclideanLin (A.toEuclideanLin (xRho - xStar)) = xRho - xStar := by
    obtain ⟨y, hy⟩ := hsub_rng
    rw [← hy]
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      ← Matrix.mul_assoc, pinv_mul_self_mul_transpose]
  have hx_bound : ‖xRho - xStar‖ ≤ ‖A.pinv‖ * ‖A.toEuclideanLin (xRho - xStar)‖ := by
    conv_lhs => rw [← hrecov]
    exact Matrix.norm_toEuclideanLin_le A.pinv _
  have hA_bound :
      ‖A.toEuclideanLin (xRho - xStar)‖ ≤ Real.sqrt (Wbar.l2CondNumber - 1) * ‖r‖ := by
    by_cases hm : 0 < m
    · have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hcond : 0 ≤ Wbar.l2CondNumber - 1 :=
        sub_nonneg.mpr (Matrix.one_le_l2CondNumber hW.isUnit)
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
      rw [mul_pow, Real.sq_sqrt hcond]
      exact hArho
    · have _ : IsEmpty (Fin m) := ⟨fun i ↦ hm (Fin.pos i)⟩
      have hr0 : r = 0 := Subsingleton.elim _ _
      have hA0 : A.toEuclideanLin (xRho - xStar) = 0 := Subsingleton.elim _ _
      simp [hr0, hA0]
  calc ‖xRho - xStar‖ ≤ ‖A.pinv‖ * ‖A.toEuclideanLin (xRho - xStar)‖ := hx_bound
    _ ≤ ‖A.pinv‖ * (Real.sqrt (Wbar.l2CondNumber - 1) * ‖r‖) :=
        mul_le_mul_of_nonneg_left hA_bound (norm_nonneg _)
    _ = Real.sqrt (Wbar.l2CondNumber - 1) * ‖A.pinv‖ * ‖r‖ := by ring

end DeterministicAppendixA

end Papers.arxiv_2502_00882
