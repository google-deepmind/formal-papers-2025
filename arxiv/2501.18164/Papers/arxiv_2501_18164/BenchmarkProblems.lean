module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanata Oowada, Hideaki Iiduka, "Faster
   Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size",
   arXiv:2501.18164 (v6), https://arxiv.org/abs/2501.18164. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2501_18164.RetractionEstimator
public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
public import TauCeti.Topology.Grassmannian.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Benchmark Manifold Formulations, Sphere Retraction, Proposition 1, and Curved `S²` Witness

Formalization of Sections 4.1–4.2 (`main.tex:248–300`), Appendix C (`main.tex:505`,
Proposition 1 at `main.tex:514`), and a joint curved-`S²` non-vacuity witness for Kanata Oowada and
Hideaki Iiduka, *Faster Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch
Size*, `arXiv:2501.18164v6`, proved under standard Lean axioms:

1. **Principal component analysis on the Stiefel manifold (Section 4.1, `main.tex:248`,
   Table 3)**: column-frame linear equivalence `matrixFrameEquiv` /
   `matrixToFrame`, canonical bridge `mem_stiefelMatrixSet_iff_mem_stiefel` between
   `Matrix.stiefelMatrixSet (Fin n) (Fin r)` and `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r`,
   PCA reconstruction objectives `pcaStiefelObj` and `pcaObj` bridged to `empiricalRisk`, and
   subspace projector discrepancy `pcaSubspaceDiff`.
2. **Low-rank matrix completion on the Grassmann manifold (Section 4.2, `main.tex:273`)**:
   coordinate mask projector `lrmcMaskProj` (idempotence and self-adjointness), subspace residual
   loss `lrmcSubspaceResidualSq`, Grassmannian empirical-risk objective `lrmcGrassmannObj` on
   `TauCeti.finiteGrassmannian ℝ r n`, and full-rank frame lift `lrmcFrameResidualSq` /
   `lrmcFrameObj` on `TauCeti.finiteFullRankFrame ℝ r n` with `GL (Fin r) ℝ` action invariance.
3. **Unit-sphere projection retraction and unbounded-gradient benchmark (Appendix C,
   `main.tex:505`, Proposition 1)**: ambient normalization `sphereProjRetraction`,
   tangent-bundle lift `sphereRetraction` on `Metric.sphere (0 : E) 1` with proof of Definition 1
   (`isRetraction_sphereRetraction`), square-root inner-product objective `sphereSqrtInnerObj`,
   exact Riemannian gradient `mvfderiv_coe_mgradient_sphereSqrtInnerObj`, concrete `S¹`
   counterexample `prop11_displayed_grad_factor_counterexample` to the omitted `1/2` factor in the
   displayed intermediate formula, and Proposition 1 (`unbounded_mgradient_sphereSqrtInnerObj`).
4. **Curved `S²` joint non-vacuity witness (`s2_rsgd_nonconstant_witness`)**: simultaneous
   verification of `IsRetraction`, `IsRetractionSmooth`, `IsBoundedVarianceEstimator`, lower
   boundedness, non-constancy, non-vanishing Riemannian gradient, and strictly positive stochastic
   gradient variance on the round 2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.

## Main declarations

* `Papers.arxiv_2501_18164.matrixToFrame`,
  `Papers.arxiv_2501_18164.matrixFrameEquiv`,
  `Papers.arxiv_2501_18164.mem_stiefelMatrixSet_iff_mem_stiefel`,
  `Papers.arxiv_2501_18164.pcaStiefelObj`,
  `Papers.arxiv_2501_18164.pcaObj`,
  `Papers.arxiv_2501_18164.pcaObj_eq_empiricalRisk`,
  `Papers.arxiv_2501_18164.pcaSubspaceDiff`,
  `Papers.arxiv_2501_18164.stiefel_transpose_shape_empty_of_lt`
* `Papers.arxiv_2501_18164.lrmcMaskProj`,
  `Papers.arxiv_2501_18164.lrmcSubspaceResidualSq`,
  `Papers.arxiv_2501_18164.lrmcGrassmannObj`,
  `Papers.arxiv_2501_18164.lrmcFrameResidualSq`,
  `Papers.arxiv_2501_18164.lrmcFrameObj`,
  `Papers.arxiv_2501_18164.lrmcFrameObj_smul`
* `Papers.arxiv_2501_18164.sphereProjRetraction`,
  `Papers.arxiv_2501_18164.sphereRetraction`,
  `Papers.arxiv_2501_18164.isRetraction_sphereRetraction`,
  `Papers.arxiv_2501_18164.sphereSqrtInnerObj`,
  `Papers.arxiv_2501_18164.mvfderiv_coe_mgradient_sphereSqrtInnerObj`,
  `Papers.arxiv_2501_18164.prop11_displayed_grad_factor_counterexample`,
  `Papers.arxiv_2501_18164.unbounded_mgradient_sphereSqrtInnerObj`
* `Papers.arxiv_2501_18164.s2WitnessComp`,
  `Papers.arxiv_2501_18164.s2_rsgd_nonconstant_witness`

## Source correspondence

* Section 4.1 (`main.tex:248`) and Table 3: `matrixToFrame`,
  `mem_stiefelMatrixSet_iff_mem_stiefel`, `pcaStiefelObj`, `pcaObj`, `pcaSubspaceDiff`,
  `stiefel_transpose_shape_empty_of_lt`.
* Section 4.2 (`main.tex:273`): `lrmcMaskProj`, `lrmcSubspaceResidualSq`,
  `lrmcGrassmannObj`, `lrmcFrameResidualSq`, `lrmcFrameObj`, `lrmcFrameObj_smul`.
* Appendix C (`main.tex:505`), retraction on `S^{n-1}` and Proposition 1 (`main.tex:514`):
  `sphereRetraction`, `isRetraction_sphereRetraction`, `sphereSqrtInnerObj`,
  `mvfderiv_coe_mgradient_sphereSqrtInnerObj`, `unbounded_mgradient_sphereSqrtInnerObj`.

## Formalization notes

* In Section 4.1 (`arXiv:2501.18164v6`, line 271), the Stiefel manifold is written as
  `{U ∈ ℝ^{r × n} | Uᵀ U = I_n}` while using `U * Uᵀ * x_j` and later writing `U ∈ ℝ^{n × r}`
  (Section 4.2); for every `r < n`, no `r × n` matrix satisfies `Uᵀ * U = 1`
  (`stiefel_transpose_shape_empty_of_lt`), and `Matrix.stiefelMatrixSet (Fin n) (Fin r)`
  formalizes the well-typed `n × r` orthonormal-column manifold.
* In Appendix C (`arXiv:2501.18164v6`, lines 520–531), the displayed intermediate derivative of
  `w ↦ √|⟪x_j, w⟫|` omits the scalar factor `1 / 2` from
  `(d/du) √|u| = (1 / 2) sign(u) |u|^{-1/2}`, giving prefactor `1 / N` instead of `1 / (2 N)`
  (`prop11_displayed_grad_factor_counterexample`); the exact prefactor `1 / (2 N)` is proved in
  `mvfderiv_coe_mgradient_sphereSqrtInnerObj`, and Proposition 1
  (`unbounded_mgradient_sphereSqrtInnerObj`) holds unchanged.
-/

public section

open Bundle ContinuousLinearMap Finset Function Manifold Metric Module Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2501_18164

/-! ### 1. Section 4.1 & Table 3: PCA on the Stiefel Manifold -/

section StiefelPCA

/-- Column-frame representation sending an `n × r` real matrix `U` to its `r` column vectors in
`EuclideanSpace ℝ (Fin n)`. -/
def matrixToFrame {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    Fin r → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ U i k)

@[simp, grind =]
theorem matrixToFrame_ofLp_apply {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (k : Fin r) (i : Fin n) :
    (matrixToFrame U k).ofLp i = U i k := by
  unfold matrixToFrame; rfl

/-- Linear equivalence identifying `Matrix (Fin n) (Fin r) ℝ` with `r`-tuples of column vectors in
`EuclideanSpace ℝ (Fin n)`. -/
def matrixFrameEquiv (n r : ℕ) :
    Matrix (Fin n) (Fin r) ℝ ≃ₗ[ℝ] (Fin r → EuclideanSpace ℝ (Fin n)) where
  toFun := matrixToFrame
  invFun v := Matrix.of fun i k ↦ (v k).ofLp i
  map_add' U V := by ext k i; simp [matrixToFrame]
  map_smul' c U := by ext k i; simp [matrixToFrame]
  left_inv U := by ext i k; simp [matrixToFrame]
  right_inv v := by ext k i; simp [matrixToFrame]

@[simp]
theorem coe_matrixFrameEquiv (n r : ℕ) :
    ⇑(matrixFrameEquiv n r) = matrixToFrame (n := n) (r := r) := by
  unfold matrixFrameEquiv; rfl

@[simp]
theorem matrixFrameEquiv_symm_apply {n r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (k : Fin r) :
    (matrixFrameEquiv n r).symm v i k = (v k).ofLp i := by
  unfold matrixFrameEquiv; rfl

/-- Canonical Stiefel bridge: an `n × r` matrix `U` belongs to the canonical Stiefel matrix set
`Matrix.stiefelMatrixSet (Fin n) (Fin r)` (`Uᵀ * U = 1`) if and only if its column frame
`matrixToFrame U` belongs to `TauCeti.stiefel` in `EuclideanSpace ℝ (Fin n)`. -/
theorem mem_stiefelMatrixSet_iff_mem_stiefel {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ↔
      matrixToFrame U ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, TauCeti.mem_stiefel_iff,
    orthonormal_iff_ite, ← Matrix.ext_iff]
  refine forall₂_congr fun k l ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, matrixToFrame_ofLp_apply]
  exact Eq.congr (Finset.sum_congr rfl fun i _ ↦ mul_comm (U i k) (U i l)) rfl

/-- Action of `U * Uᵀ` on `z : EuclideanSpace ℝ (Fin n)` equals the column-frame expansion
`∑ k : Fin r, ⟪u_k, z⟫ • u_k`. -/
theorem mulVec_mul_transpose_eq_sum_inner_smul {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (WithLp.equiv 2 (Fin n → ℝ)).symm ((U * Uᵀ).mulVec z.ofLp) =
      ∑ k : Fin r, inner ℝ (matrixToFrame U k) z • matrixToFrame U k := by
  ext i
  simp only [WithLp.equiv_symm_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    matrixToFrame_ofLp_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- Principal component analysis (PCA) empirical-risk reconstruction objective directly on the
canonical Stiefel manifold `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r`:
`f(V) = N⁻¹ * ∑ j : Fin N, ‖x_j - ∑ k : Fin r, ⟪v_k, x_j⟫ • v_k‖ ^ 2`. -/
def pcaStiefelObj {N n r : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n))
    (V : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r) : ℝ :=
  empiricalRisk (fun j V' ↦ ‖x j - ∑ k : Fin r, inner ℝ (V'.1 k) (x j) • V'.1 k‖ ^ 2) V

@[simp, grind =]
theorem pcaStiefelObj_apply {N n r : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n))
    (V : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r) :
    pcaStiefelObj x V =
      empiricalRisk (fun j V' ↦ ‖x j - ∑ k : Fin r, inner ℝ (V'.1 k) (x j) • V'.1 k‖ ^ 2) V := by
  unfold pcaStiefelObj; rfl

/-- Nonnegativity of `pcaStiefelObj` on `TauCeti.stiefel`. -/
theorem pcaStiefelObj_nonneg {N n r : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n))
    (V : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r) :
    0 ≤ pcaStiefelObj x V := by
  rw [pcaStiefelObj_apply, empiricalRisk_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Matrix-form PCA reconstruction objective `f(U) = N⁻¹ * ∑ j : Fin N, ‖x_j - U Uᵀ x_j‖ ^ 2`
from Section 4.1 (`main.tex:248`). -/
def pcaObj {N n r : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n))
    (U : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N,
    ‖x j - (WithLp.equiv 2 (Fin n → ℝ)).symm ((U * Uᵀ).mulVec (x j).ofLp)‖ ^ 2

@[simp, grind =]
theorem pcaObj_def {N n r : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n))
    (U : Matrix (Fin n) (Fin r) ℝ) :
    pcaObj x U = (N : ℝ)⁻¹ * ∑ j : Fin N,
      ‖x j - (WithLp.equiv 2 (Fin n → ℝ)).symm ((U * Uᵀ).mulVec (x j).ofLp)‖ ^ 2 := by
  unfold pcaObj; rfl

/-- Identification of `pcaObj` as an instance of `empiricalRisk`. -/
theorem pcaObj_eq_empiricalRisk {N n r : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n))
    (U : Matrix (Fin n) (Fin r) ℝ) :
    pcaObj x U =
      empiricalRisk
        (fun j U' ↦ ‖x j - (WithLp.equiv 2 (Fin n → ℝ)).symm ((U' * U'ᵀ).mulVec (x j).ofLp)‖ ^ 2)
        U := by
  rw [pcaObj_def, empiricalRisk_apply]

/-- Exact agreement between `pcaStiefelObj` on `TauCeti.stiefel` and `pcaObj` on
`Matrix.stiefelMatrixSet`. -/
theorem pcaStiefelObj_mk_eq_pcaObj {N n r : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n))
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    pcaStiefelObj x ⟨matrixToFrame U, (mem_stiefelMatrixSet_iff_mem_stiefel U).mp hU⟩ =
      pcaObj x U := by
  rw [pcaStiefelObj_apply, empiricalRisk_apply, pcaObj_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mulVec_mul_transpose_eq_sum_inner_smul]

/-- Nonnegativity of the matrix PCA reconstruction objective `pcaObj`. -/
theorem pcaObj_nonneg {N n r : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n))
    (U : Matrix (Fin n) (Fin r) ℝ) :
    0 ≤ pcaObj x U :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Subspace projector discrepancy `U₁ U₁ᵀ - U₂ U₂ᵀ` comparing two Stiefel PCA solutions `U₁` and
`U₂` (Table 3, `main.tex:248`). -/
def pcaSubspaceDiff {n r : ℕ} (U₁ U₂ : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  U₁ * U₁ᵀ - U₂ * U₂ᵀ

@[simp, grind =]
theorem pcaSubspaceDiff_def {n r : ℕ} (U₁ U₂ : Matrix (Fin n) (Fin r) ℝ) :
    pcaSubspaceDiff U₁ U₂ = U₁ * U₁ᵀ - U₂ * U₂ᵀ := by
  unfold pcaSubspaceDiff; rfl

/-- The subspace projector discrepancy of a matrix with itself vanishes. -/
theorem pcaSubspaceDiff_self {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    pcaSubspaceDiff U U = 0 := by
  rw [pcaSubspaceDiff_def, sub_self]

/-- Antisymmetry of `pcaSubspaceDiff` upon swapping its two arguments. -/
theorem pcaSubspaceDiff_anticomm {n r : ℕ} (U₁ U₂ : Matrix (Fin n) (Fin r) ℝ) :
    pcaSubspaceDiff U₂ U₁ = -pcaSubspaceDiff U₁ U₂ := by
  rw [pcaSubspaceDiff_def, pcaSubspaceDiff_def, neg_sub]

/-- Disproof of the literal Section 4.1 (`main.tex:271`) matrix-shape
typo `{U ∈ ℝ^{r × n} | Uᵀ U = I_n}`: whenever `r < n`, no `r × n` real matrix `U` satisfies
`Uᵀ * U = 1`, whereas `n × r` matrices with `Uᵀ * U = 1` (`Matrix.stiefelMatrixSet (Fin n) (Fin r)`)
match `U * Uᵀ * x_j` and Section 4.2. -/
theorem stiefel_transpose_shape_empty_of_lt {r n : ℕ} (hrn : r < n)
    (U : Matrix (Fin r) (Fin n) ℝ) : Uᵀ * U ≠ 1 := by
  intro h
  have hrank_le : (Uᵀ * U).rank ≤ r := by
    refine (Matrix.rank_mul_le_right Uᵀ U).trans ?_
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_height U
  have hrank_eq : (Uᵀ * U).rank = n := by
    rw [h]
    simpa only [Fintype.card_fin] using (Matrix.rank_one (n := Fin n) (R := ℝ))
  omega

end StiefelPCA

/-! ### 2. Section 4.2: Low-Rank Matrix Completion on the Grassmann Manifold -/

section GrassmannLRMC

/-- Coordinate mask projection `P_{Ω_i}(a)` for low-rank matrix completion (LRMC), keeping the
`k`-th coordinate of `a` when `(i, k) ∈ Ω` and zeroing it otherwise. -/
def lrmcMaskProj {ι : Type*} {n : ℕ} (Ω : Set (ι × Fin n)) (i : ι)
    (a : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun k ↦ by
    classical exact if (i, k) ∈ Ω then a.ofLp k else 0)

@[simp]
theorem lrmcMaskProj_ofLp_apply {ι : Type*} {n : ℕ} (Ω : Set (ι × Fin n)) (i : ι)
    (a : EuclideanSpace ℝ (Fin n)) (k : Fin n) [Decidable ((i, k) ∈ Ω)] :
    (lrmcMaskProj Ω i a).ofLp k = if (i, k) ∈ Ω then a.ofLp k else 0 := by
  unfold lrmcMaskProj
  simp only [WithLp.equiv_symm_apply]
  congr

/-- Evaluation of `lrmcMaskProj` on `0` is `0`. -/
theorem lrmcMaskProj_zero {ι : Type*} {n : ℕ} (Ω : Set (ι × Fin n)) (i : ι) :
    lrmcMaskProj Ω i 0 = 0 := by
  classical ext k; simp [lrmcMaskProj_ofLp_apply]

/-- Linearity of `lrmcMaskProj` under negation. -/
theorem lrmcMaskProj_neg {ι : Type*} {n : ℕ} (Ω : Set (ι × Fin n)) (i : ι)
    (a : EuclideanSpace ℝ (Fin n)) :
    lrmcMaskProj Ω i (-a) = -lrmcMaskProj Ω i a := by
  classical
  ext k
  simp only [lrmcMaskProj_ofLp_apply, WithLp.ofLp_neg, Pi.neg_apply]
  split_ifs <;> ring

/-- Idempotence of the LRMC coordinate mask projection `lrmcMaskProj Ω i`. -/
@[simp]
theorem lrmcMaskProj_idem {ι : Type*} {n : ℕ} (Ω : Set (ι × Fin n)) (i : ι)
    (a : EuclideanSpace ℝ (Fin n)) :
    lrmcMaskProj Ω i (lrmcMaskProj Ω i a) = lrmcMaskProj Ω i a := by
  classical ext k; simp only [lrmcMaskProj_ofLp_apply]; split_ifs <;> rfl

/-- Self-adjointness of `lrmcMaskProj Ω i` with respect to the Euclidean inner product. -/
theorem inner_lrmcMaskProj_left {ι : Type*} {n : ℕ} (Ω : Set (ι × Fin n)) (i : ι)
    (a b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (lrmcMaskProj Ω i a) b = inner ℝ a (lrmcMaskProj Ω i b) := by
  classical
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    lrmcMaskProj_ofLp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Contractivity of `lrmcMaskProj` in squared Euclidean norm. -/
theorem norm_lrmcMaskProj_sq_le {ι : Type*} {n : ℕ} (Ω : Set (ι × Fin n)) (i : ι)
    (a : EuclideanSpace ℝ (Fin n)) :
    ‖lrmcMaskProj Ω i a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  classical
  simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.norm_eq_abs, sq_abs, lrmcMaskProj_ofLp_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero]; exact sq_nonneg _

/-- Masked subspace squared residual `inf_{w ∈ W} ‖P_{Ω_j}(w - z)‖ ^ 2` of a vector
`z : EuclideanSpace ℝ (Fin n)` relative to a subspace `W : Submodule ℝ (Fin n → ℝ)`. -/
def lrmcSubspaceResidualSq {N n : ℕ} (Ω : Set (Fin N × Fin n)) (j : Fin N)
    (z : EuclideanSpace ℝ (Fin n)) (W : Submodule ℝ (Fin n → ℝ)) : ℝ :=
  sInf ((fun w : W ↦ ‖lrmcMaskProj Ω j ((WithLp.equiv 2 (Fin n → ℝ)).symm w.1 - z)‖ ^ 2) ''
    Set.univ)

@[simp, grind =]
theorem lrmcSubspaceResidualSq_def {N n : ℕ} (Ω : Set (Fin N × Fin n)) (j : Fin N)
    (z : EuclideanSpace ℝ (Fin n)) (W : Submodule ℝ (Fin n → ℝ)) :
    lrmcSubspaceResidualSq Ω j z W =
      sInf ((fun w : W ↦ ‖lrmcMaskProj Ω j ((WithLp.equiv 2 (Fin n → ℝ)).symm w.1 - z)‖ ^ 2) ''
        Set.univ) := by
  unfold lrmcSubspaceResidualSq; rfl

private lemma bddBelow_lrmcSubspaceResidualSq_image {N n : ℕ} (Ω : Set (Fin N × Fin n))
    (j : Fin N) (z : EuclideanSpace ℝ (Fin n)) (W : Submodule ℝ (Fin n → ℝ)) :
    BddBelow ((fun w : W ↦ ‖lrmcMaskProj Ω j ((WithLp.equiv 2 (Fin n → ℝ)).symm w.1 - z)‖ ^ 2) ''
      Set.univ) :=
  ⟨0, by rintro _ ⟨w, -, rfl⟩; exact sq_nonneg _⟩

/-- Nonnegativity of `lrmcSubspaceResidualSq`. -/
theorem lrmcSubspaceResidualSq_nonneg {N n : ℕ} (Ω : Set (Fin N × Fin n)) (j : Fin N)
    (z : EuclideanSpace ℝ (Fin n)) (W : Submodule ℝ (Fin n → ℝ)) :
    0 ≤ lrmcSubspaceResidualSq Ω j z W := by
  rw [lrmcSubspaceResidualSq_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, -, rfl⟩
  exact sq_nonneg _

/-- Any candidate vector `w ∈ W` upper-bounds `lrmcSubspaceResidualSq Ω j z W`. -/
theorem lrmcSubspaceResidualSq_le_of_mem {N n : ℕ} (Ω : Set (Fin N × Fin n)) (j : Fin N)
    (z : EuclideanSpace ℝ (Fin n)) {W : Submodule ℝ (Fin n → ℝ)} {w : Fin n → ℝ} (hw : w ∈ W) :
    lrmcSubspaceResidualSq Ω j z W ≤
      ‖lrmcMaskProj Ω j ((WithLp.equiv 2 (Fin n → ℝ)).symm w - z)‖ ^ 2 := by
  rw [lrmcSubspaceResidualSq_def]
  exact csInf_le (bddBelow_lrmcSubspaceResidualSq_image Ω j z W) ⟨⟨w, hw⟩, Set.mem_univ _, rfl⟩

/-- Upper bound `lrmcSubspaceResidualSq Ω j z W ≤ ‖P_{Ω_j}(z)‖ ^ 2` obtained at `0 ∈ W`. -/
theorem lrmcSubspaceResidualSq_le_norm_sq {N n : ℕ} (Ω : Set (Fin N × Fin n)) (j : Fin N)
    (z : EuclideanSpace ℝ (Fin n)) (W : Submodule ℝ (Fin n → ℝ)) :
    lrmcSubspaceResidualSq Ω j z W ≤ ‖lrmcMaskProj Ω j z‖ ^ 2 := by
  have h0 := lrmcSubspaceResidualSq_le_of_mem Ω j z W.zero_mem
  have hz0 : (WithLp.equiv 2 (Fin n → ℝ)).symm (0 : Fin n → ℝ) = 0 := rfl
  simpa only [hz0, zero_sub, lrmcMaskProj_neg, norm_neg] using h0

/-- Exact zero residual when `z.ofLp ∈ W`. -/
theorem lrmcSubspaceResidualSq_eq_zero_of_mem {N n : ℕ} (Ω : Set (Fin N × Fin n)) (j : Fin N)
    {z : EuclideanSpace ℝ (Fin n)} {W : Submodule ℝ (Fin n → ℝ)} (hz : z.ofLp ∈ W) :
    lrmcSubspaceResidualSq Ω j z W = 0 := by
  refine le_antisymm ?_ (lrmcSubspaceResidualSq_nonneg Ω j z W)
  have hle := lrmcSubspaceResidualSq_le_of_mem Ω j z hz
  have hz_eq : (WithLp.equiv 2 (Fin n → ℝ)).symm z.ofLp = z := rfl
  rwa [hz_eq, sub_self, lrmcMaskProj_zero, norm_zero, zero_pow two_ne_zero] at hle

/-- Low-rank matrix completion (LRMC) empirical-risk objective directly on the canonical Grassmann
manifold `TauCeti.finiteGrassmannian ℝ r n` (Section 4.2, `main.tex:273`). -/
def lrmcGrassmannObj {N n r : ℕ} (Ω : Set (Fin N × Fin n))
    (z : Fin N → EuclideanSpace ℝ (Fin n)) (V : TauCeti.finiteGrassmannian ℝ r n) : ℝ :=
  empiricalRisk (fun j V' ↦ lrmcSubspaceResidualSq Ω j (z j) V'.1) V

@[simp, grind =]
theorem lrmcGrassmannObj_apply {N n r : ℕ} (Ω : Set (Fin N × Fin n))
    (z : Fin N → EuclideanSpace ℝ (Fin n)) (V : TauCeti.finiteGrassmannian ℝ r n) :
    lrmcGrassmannObj Ω z V =
      empiricalRisk (fun j V' ↦ lrmcSubspaceResidualSq Ω j (z j) V'.1) V := by
  unfold lrmcGrassmannObj; rfl

/-- Nonnegativity of the Grassmannian LRMC objective `lrmcGrassmannObj`. -/
theorem lrmcGrassmannObj_nonneg {N n r : ℕ} (Ω : Set (Fin N × Fin n))
    (z : Fin N → EuclideanSpace ℝ (Fin n)) (V : TauCeti.finiteGrassmannian ℝ r n) :
    0 ≤ lrmcGrassmannObj Ω z V := by
  rw [lrmcGrassmannObj_apply, empiricalRisk_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun j _ ↦ lrmcSubspaceResidualSq_nonneg Ω j (z j) V.1)

/-- Frame-level squared residual `⨅ a : Fin r → ℝ, ‖P_{Ω_j}(U a - z)‖ ^ 2` for a full-rank frame
`U : TauCeti.finiteFullRankFrame ℝ r n`. -/
def lrmcFrameResidualSq {N n r : ℕ} (Ω : Set (Fin N × Fin n)) (j : Fin N)
    (z : EuclideanSpace ℝ (Fin n)) (U : TauCeti.finiteFullRankFrame ℝ r n) : ℝ :=
  ⨅ a : Fin r → ℝ,
    ‖lrmcMaskProj Ω j ((WithLp.equiv 2 (Fin n → ℝ)).symm (∑ k : Fin r, a k • U.1 k) - z)‖ ^ 2

@[simp, grind =]
theorem lrmcFrameResidualSq_def {N n r : ℕ} (Ω : Set (Fin N × Fin n)) (j : Fin N)
    (z : EuclideanSpace ℝ (Fin n)) (U : TauCeti.finiteFullRankFrame ℝ r n) :
    lrmcFrameResidualSq Ω j z U =
      ⨅ a : Fin r → ℝ,
        ‖lrmcMaskProj Ω j ((WithLp.equiv 2 (Fin n → ℝ)).symm (∑ k : Fin r, a k • U.1 k) - z)‖ ^ 2 :=
  by unfold lrmcFrameResidualSq; rfl

/-- Agreement between the frame-level optimal residual `lrmcFrameResidualSq` and the subspace
residual `lrmcSubspaceResidualSq` on `TauCeti.finiteGrassmannian.frameSpan U`. -/
theorem lrmcFrameResidualSq_eq_subspaceResidualSq {N n r : ℕ} (Ω : Set (Fin N × Fin n))
    (j : Fin N) (z : EuclideanSpace ℝ (Fin n)) (U : TauCeti.finiteFullRankFrame ℝ r n) :
    lrmcFrameResidualSq Ω j z U =
      lrmcSubspaceResidualSq Ω j z (TauCeti.finiteGrassmannian.frameSpan U).1 := by
  rw [lrmcFrameResidualSq_def, lrmcSubspaceResidualSq_def, iInf]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    have hmem : (∑ k : Fin r, a k • U.1 k) ∈ (TauCeti.finiteGrassmannian.frameSpan U).1 := by
      rw [TauCeti.finiteGrassmannian.coe_frameSpan, Submodule.mem_span_range_iff_exists_fun]
      exact ⟨a, rfl⟩
    exact ⟨⟨∑ k : Fin r, a k • U.1 k, hmem⟩, rfl⟩
  · rintro ⟨⟨w, hw⟩, rfl⟩
    rw [TauCeti.finiteGrassmannian.coe_frameSpan, Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨a, rfl⟩
    exact ⟨a, rfl⟩

/-- `GL (Fin r) ℝ`-invariance of `lrmcFrameResidualSq` under change of basis of the frame. -/
theorem lrmcFrameResidualSq_smul {N n r : ℕ} (Ω : Set (Fin N × Fin n)) (j : Fin N)
    (z : EuclideanSpace ℝ (Fin n)) (A : GL (Fin r) ℝ) (U : TauCeti.finiteFullRankFrame ℝ r n) :
    lrmcFrameResidualSq Ω j z (A • U) = lrmcFrameResidualSq Ω j z U := by
  rw [lrmcFrameResidualSq_eq_subspaceResidualSq, TauCeti.finiteGrassmannian.frameSpan_smul,
    ← lrmcFrameResidualSq_eq_subspaceResidualSq]

/-- Frame-level LRMC empirical-risk objective on `TauCeti.finiteFullRankFrame ℝ r n`. -/
def lrmcFrameObj {N n r : ℕ} (Ω : Set (Fin N × Fin n))
    (z : Fin N → EuclideanSpace ℝ (Fin n)) (U : TauCeti.finiteFullRankFrame ℝ r n) : ℝ :=
  empiricalRisk (fun j U' ↦ lrmcFrameResidualSq Ω j (z j) U') U

@[simp, grind =]
theorem lrmcFrameObj_apply {N n r : ℕ} (Ω : Set (Fin N × Fin n))
    (z : Fin N → EuclideanSpace ℝ (Fin n)) (U : TauCeti.finiteFullRankFrame ℝ r n) :
    lrmcFrameObj Ω z U = empiricalRisk (fun j U' ↦ lrmcFrameResidualSq Ω j (z j) U') U := by
  unfold lrmcFrameObj; rfl

/-- Quotient factorization: `lrmcFrameObj` factors through `TauCeti.finiteGrassmannian.frameSpan` to
`lrmcGrassmannObj`. -/
theorem lrmcFrameObj_eq_lrmcGrassmannObj {N n r : ℕ} (Ω : Set (Fin N × Fin n))
    (z : Fin N → EuclideanSpace ℝ (Fin n)) (U : TauCeti.finiteFullRankFrame ℝ r n) :
    lrmcFrameObj Ω z U = lrmcGrassmannObj Ω z (TauCeti.finiteGrassmannian.frameSpan U) := by
  rw [lrmcFrameObj_apply, lrmcGrassmannObj_apply, empiricalRisk_apply, empiricalRisk_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ lrmcFrameResidualSq_eq_subspaceResidualSq Ω j (z j) U

/-- `GL (Fin r) ℝ` action invariance of the frame-level LRMC objective `lrmcFrameObj`. -/
theorem lrmcFrameObj_smul {N n r : ℕ} (Ω : Set (Fin N × Fin n))
    (z : Fin N → EuclideanSpace ℝ (Fin n)) (A : GL (Fin r) ℝ)
    (U : TauCeti.finiteFullRankFrame ℝ r n) :
    lrmcFrameObj Ω z (A • U) = lrmcFrameObj Ω z U := by
  rw [lrmcFrameObj_eq_lrmcGrassmannObj, TauCeti.finiteGrassmannian.frameSpan_smul,
    ← lrmcFrameObj_eq_lrmcGrassmannObj]

/-- Two frames in the same `GL (Fin r) ℝ` orbit have equal LRMC objective value. -/
theorem lrmcFrameObj_eq_of_mem_orbit {N n r : ℕ} (Ω : Set (Fin N × Fin n))
    (z : Fin N → EuclideanSpace ℝ (Fin n)) {U₁ U₂ : TauCeti.finiteFullRankFrame ℝ r n}
    (h : U₂ ∈ MulAction.orbit (GL (Fin r) ℝ) U₁) :
    lrmcFrameObj Ω z U₂ = lrmcFrameObj Ω z U₁ := by
  rcases h with ⟨A, rfl⟩
  exact lrmcFrameObj_smul Ω z A U₁

/-- Nonnegativity of `lrmcFrameObj`. -/
theorem lrmcFrameObj_nonneg {N n r : ℕ} (Ω : Set (Fin N × Fin n))
    (z : Fin N → EuclideanSpace ℝ (Fin n)) (U : TauCeti.finiteFullRankFrame ℝ r n) :
    0 ≤ lrmcFrameObj Ω z U := by
  rw [lrmcFrameObj_eq_lrmcGrassmannObj]
  exact lrmcGrassmannObj_nonneg Ω z _

end GrassmannLRMC

/-! ### 3. Appendix C: Unit-Sphere Projection Retraction and Proposition 1 -/

section SphereRetractionAndProp1

/-- Ambient radial normalization `R_x(d) = ‖x + d‖⁻¹ • (x + d)` onto the unit sphere. -/
def sphereProjRetraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x d : E) : E :=
  ‖x + d‖⁻¹ • (x + d)

@[simp, grind =]
theorem sphereProjRetraction_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x d : E) : sphereProjRetraction x d = ‖x + d‖⁻¹ • (x + d) := by
  unfold sphereProjRetraction; rfl

/-- Whenever `x + d ≠ 0`, `sphereProjRetraction x d` lies on `Metric.sphere (0 : E) 1`. -/
theorem sphereProjRetraction_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x d : E} (h : x + d ≠ 0) : sphereProjRetraction x d ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, sphereProjRetraction_def, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- At zero displacement `d = 0`, `sphereProjRetraction x 0 = x` for every `x` on the unit
sphere. -/
theorem sphereProjRetraction_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) : sphereProjRetraction x 0 = x := by
  rw [sphereProjRetraction_def, add_zero, mem_sphere_zero_iff_norm.mp hx, inv_one, one_smul]

private lemma hasFDerivAt_sqrt_inv_smul_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) :
    HasFDerivAt (fun w : E ↦ (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • (x + w))
      (ContinuousLinearMap.id ℝ E) 0 := by
  have hnsq : HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
    simpa using (hasFDerivAt_id (0 : E)).norm_sq
  have h1 : HasFDerivAt (fun w : E ↦ 1 + ‖w‖ ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
    simpa using hnsq.const_add (1 : ℝ)
  have hsqrt : HasFDerivAt (fun w : E ↦ Real.sqrt (1 + ‖w‖ ^ 2)) (0 : E →L[ℝ] ℝ) 0 := by
    have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt 1)) (1 + ‖(0 : E)‖ ^ 2) := by
      simpa using Real.hasDerivAt_sqrt one_ne_zero
    simpa [Function.comp_def] using hs.comp_hasFDerivAt (0 : E) h1
  have hinv : HasFDerivAt (fun w : E ↦ (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) (0 : E →L[ℝ] ℝ) 0 := by
    have hi : HasDerivAt Inv.inv (-(1 ^ 2)⁻¹) (Real.sqrt (1 + ‖(0 : E)‖ ^ 2)) := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    simpa [Function.comp_def] using hi.comp_hasFDerivAt (0 : E) hsqrt
  have hlin : HasFDerivAt (fun w : E ↦ x + w) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (0 : E)).const_add x
  refine (hinv.smul hlin).congr_fderiv ?_
  ext u
  simp

section SphereManifoldRetraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)]

/-- Pythagorean squared-norm identity `‖(x : E) + d‖ ^ 2 = 1 + ‖v‖ ^ 2` for every point `x` on the
unit sphere and tangent vector `v : TangentSpace (𝓡 n) x` with ambient pushforward `d`. -/
theorem norm_add_mvfderiv_coe_sphere_sq
    (x : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) x) :
    ‖(x : E) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) x v‖ ^ 2 = 1 + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_eq_of_mem_sphere x, one_pow,
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere x v, mul_zero, add_zero,
    ← TauCeti.norm_tangentSpace_sphere x v]

private lemma norm_add_mvfderiv_coe_sphere_eq_sqrt
    (x : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) x) :
    ‖(x : E) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) x v‖ =
      Real.sqrt (1 + ‖v‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_add_mvfderiv_coe_sphere_sq n]

/-- For every point `x : Metric.sphere (0 : E) 1` and every tangent vector `v`, `(x : E) + d ≠ 0`
with zero domain restriction. -/
theorem add_mvfderiv_coe_sphere_ne_zero
    (x : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) x) :
    (x : E) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) x v ≠ 0 := by
  refine norm_ne_zero_iff.mp ?_
  rw [norm_add_mvfderiv_coe_sphere_eq_sqrt n]
  exact Real.sqrt_ne_zero'.mpr (by positivity)

/-- Projection retraction `R_x(v) = (x + d_v) / ‖x + d_v‖` on the unit round sphere
`Metric.sphere (0 : E) 1` (Appendix C, `main.tex:505, 513`). -/
def sphereRetraction
    (x : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) x) : Metric.sphere (0 : E) 1 :=
  ⟨sphereProjRetraction (x : E) (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) x v),
    sphereProjRetraction_mem_sphere (add_mvfderiv_coe_sphere_ne_zero n x v)⟩

@[simp, grind =]
theorem coe_sphereRetraction
    (x : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) x) :
    (sphereRetraction n x v : E) =
      sphereProjRetraction (x : E) (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) x v) := by
  unfold sphereRetraction; rfl

/-- First retraction property for `sphereRetraction`: `sphereRetraction n x 0 = x`. -/
theorem sphereRetraction_zero (x : Metric.sphere (0 : E) 1) :
    sphereRetraction n x (0 : TangentSpace (𝓡 n) x) = x := by
  apply Subtype.ext
  rw [coe_sphereRetraction, ContinuousLinearMap.map_zero]
  exact sphereProjRetraction_zero x.2

private lemma contDiff_coe_comp_sphereRetraction (x : Metric.sphere (0 : E) 1) :
    ContDiff ℝ ∞ (fun v : TangentSpace (𝓡 n) x ↦ (sphereRetraction n x v : E)) := by
  let L : TangentSpace (𝓡 n) x →L[ℝ] E := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) x
  have hEq : (fun v : TangentSpace (𝓡 n) x ↦ (sphereRetraction n x v : E)) =
      fun v ↦ (Real.sqrt (1 + ‖L v‖ ^ 2))⁻¹ • ((x : E) + L v) := by
    ext v : 1
    rw [coe_sphereRetraction, sphereProjRetraction_def, norm_add_mvfderiv_coe_sphere_eq_sqrt n,
      TauCeti.norm_tangentSpace_sphere]
  rw [hEq]
  have h1 : ContDiff ℝ ∞ (fun v : TangentSpace (𝓡 n) x ↦ 1 + ‖L v‖ ^ 2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp L.contDiff)
  have hsqrt : ContDiff ℝ ∞ (fun v : TangentSpace (𝓡 n) x ↦ Real.sqrt (1 + ‖L v‖ ^ 2)) :=
    h1.sqrt fun v ↦ by positivity
  have hinv : ContDiff ℝ ∞ (fun v : TangentSpace (𝓡 n) x ↦ (Real.sqrt (1 + ‖L v‖ ^ 2))⁻¹) :=
    hsqrt.inv fun v ↦ Real.sqrt_ne_zero'.mpr (by positivity)
  exact hinv.smul (contDiff_const.add L.contDiff)

/-- Smoothness (`C^∞`) of the sphere projection retraction `sphereRetraction n x`. -/
theorem contMDiff_sphereRetraction (x : Metric.sphere (0 : E) 1) :
    ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) x) (𝓡 n) ∞ (sphereRetraction n x) := by
  have hfun : sphereRetraction n x =
      Set.codRestrict (fun v : TangentSpace (𝓡 n) x ↦ (sphereRetraction n x v : E))
        (Metric.sphere (0 : E) 1) (fun v ↦ (sphereRetraction n x v).2) := rfl
  rw [hfun]
  exact ContMDiff.codRestrict_sphere (n := n)
    (contDiff_coe_comp_sphereRetraction n x).contMDiff _

/-- The differential of `sphereRetraction n x` at `0` fixes every tangent vector `v`. -/
theorem mfderiv_sphereRetraction_apply_zero
    (x : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) x) :
    mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) x) (𝓡 n) (sphereRetraction n x) 0 v = v := by
  let L : TangentSpace (𝓡 n) x →L[ℝ] E := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) x
  let Φ : E → E := fun w ↦ (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • ((x : E) + w)
  have hcomp_eq : ((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereRetraction n x = Φ ∘ L := by
    ext w : 1
    dsimp only [Function.comp_apply, Φ, L]
    rw [coe_sphereRetraction, sphereProjRetraction_def, norm_add_mvfderiv_coe_sphere_eq_sqrt n,
      TauCeti.norm_tangentSpace_sphere]
  have hL_fderiv : HasFDerivAt (Φ ∘ L) L 0 := by
    have hΦ : HasFDerivAt Φ (ContinuousLinearMap.id ℝ E) (L 0) := by
      simpa only [ContinuousLinearMap.map_zero] using hasFDerivAt_sqrt_inv_smul_add (x : E)
    simpa only [ContinuousLinearMap.id_comp] using hΦ.comp (0 : TangentSpace (𝓡 n) x) L.hasFDerivAt
  have hr_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 n) x) (𝓡 n)
      (sphereRetraction n x) 0 :=
    (contMDiff_sphereRetraction n x 0).mdifferentiableAt (by simp)
  have hι_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : Metric.sphere (0 : E) 1 → E)
      (sphereRetraction n x 0) :=
    (contMDiff_coe_sphere (n := n) (m := 1)
      (sphereRetraction n x 0)).mdifferentiableAt one_ne_zero
  let v₀ : TangentSpace 𝓘(ℝ, TangentSpace (𝓡 n) x) (0 : TangentSpace (𝓡 n) x) := v
  have hchain := _root_.mvfderiv_comp_apply (0 : TangentSpace (𝓡 n) x) hι_diff hr_diff v₀
  have hmvf : mvfderiv 𝓘(ℝ, TangentSpace (𝓡 n) x) (Φ ∘ L) 0 v₀ = L v := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply (Φ ∘ L) 0 v₀, hL_fderiv.fderiv]
  rw [hcomp_eq, hmvf] at hchain
  let u : EuclideanSpace ℝ (Fin n) :=
    mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) x) (𝓡 n) (sphereRetraction n x) 0 v
  have hpt : mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E)
      (sphereRetraction n x 0) u =
      mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) x u :=
    congrArg (fun y : Metric.sphere (0 : E) 1 ↦
      mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) y u) (sphereRetraction_zero n x)
  exact injective_mvfderiv_subtypeVal_sphere x (hpt.symm.trans hchain.symm)

/-- The projection map `sphereRetraction` is a genuine manifold retraction (`IsRetraction`,
Definition 1) on the unit round sphere `Metric.sphere (0 : E) 1`. -/
theorem isRetraction_sphereRetraction :
    IsRetraction (𝓡 n) (sphereRetraction (E := E) n) := by
  rw [isRetraction_iff]
  refine ⟨sphereRetraction_zero n, fun x ↦ ?_⟩
  have hmf : mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) x) (𝓡 n) (sphereRetraction n x) 0 =
      (NormedSpace.fromTangentSpace (0 : TangentSpace (𝓡 n) x)).toContinuousLinearMap := by
    ext v
    exact mfderiv_sphereRetraction_apply_zero n x v
  rw [← hmf]
  exact ((contMDiff_sphereRetraction n x 0).mdifferentiableAt (by simp)).hasMFDerivAt

end SphereManifoldRetraction

/-- Proposed benchmark objective function on the unit sphere (Appendix C, `main.tex:505`):
`f(w) = N⁻¹ * ∑ j : Fin N, √|⟪x_j, w⟫|`. -/
def sphereSqrtInnerObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (x : Fin N → Metric.sphere (0 : E) 1) (w : Metric.sphere (0 : E) 1) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sqrt |inner ℝ (x j : E) (w : E)|

@[simp, grind =]
theorem sphereSqrtInnerObj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (x : Fin N → Metric.sphere (0 : E) 1) (w : Metric.sphere (0 : E) 1) :
    sphereSqrtInnerObj x w =
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sqrt |inner ℝ (x j : E) (w : E)| := by
  unfold sphereSqrtInnerObj; rfl

/-- Identification of `sphereSqrtInnerObj` with `empiricalRisk`. -/
theorem sphereSqrtInnerObj_eq_empiricalRisk
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (x : Fin N → Metric.sphere (0 : E) 1) (w : Metric.sphere (0 : E) 1) :
    sphereSqrtInnerObj x w =
      empiricalRisk (fun j w' ↦ Real.sqrt |inner ℝ (x j : E) (w' : E)|) w := by
  rw [sphereSqrtInnerObj_def, empiricalRisk_apply]

/-- Nonnegativity of `sphereSqrtInnerObj`. -/
theorem sphereSqrtInnerObj_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (x : Fin N → Metric.sphere (0 : E) 1) (w : Metric.sphere (0 : E) 1) :
    0 ≤ sphereSqrtInnerObj x w :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)

private lemma rpow_neg_half_eq_inv_sqrt {a : ℝ} (ha : 0 ≤ a) :
    a ^ (-(1 / 2 : ℝ)) = (Real.sqrt a)⁻¹ := by
  rw [Real.rpow_neg ha, Real.sqrt_eq_rpow]

/-- Exact derivative of `t ↦ √|t|` at any nonzero real number `u ≠ 0`:
`(d/dt) √|t||_{t=u} = 2⁻¹ * Real.sign u * |u| ^ (-(1 / 2 : ℝ))`. -/
theorem hasDerivAt_sqrt_abs {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt |t|)
      (2⁻¹ * Real.sign u * |u| ^ (-(1 / 2 : ℝ))) u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hEq : (fun t : ℝ ↦ Real.sqrt |t|) =ᶠ[𝓝 u] (fun t : ℝ ↦ Real.sqrt (-t)) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun t ht ↦ by rw [abs_of_neg ht]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-t)) ((-1 : ℝ) / (2 * Real.sqrt (-u))) u :=
      (hasDerivAt_neg u).sqrt (ne_of_gt (neg_pos.mpr hlt))
    refine (hd.congr_of_eventuallyEq hEq).congr_deriv ?_
    rw [Real.sign_of_neg hlt, abs_of_neg hlt, rpow_neg_half_eq_inv_sqrt (neg_pos.mpr hlt).le]
    ring
  · have hEq : (fun t : ℝ ↦ Real.sqrt |t|) =ᶠ[𝓝 u] Real.sqrt :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ by rw [abs_of_pos ht]
    have hd : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt (ne_of_gt hgt)
    refine (hd.congr_of_eventuallyEq hEq).congr_deriv ?_
    rw [Real.sign_of_pos hgt, abs_of_pos hgt, rpow_neg_half_eq_inv_sqrt hgt.le]
    ring

/-- Directional derivative of `sphereSqrtInnerObj x` along a tangent vector `v` at any point
`w : Metric.sphere (0 : E) 1` where `∀ j : Fin N, ⟪x j, w⟫ ≠ 0`. -/
theorem mvfderiv_sphereSqrtInnerObj
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n N : ℕ}
    (x : Fin N → Metric.sphere (0 : E) 1) (w : Metric.sphere (0 : E) 1)
    (hw : ∀ j : Fin N, inner ℝ (x j : E) (w : E) ≠ 0)
    [Fact (Module.finrank ℝ E = n + 1)] (v : TangentSpace (𝓡 n) w) :
    mvfderiv (𝓡 n) (sphereSqrtInnerObj x) w v =
      (2 * (N : ℝ))⁻¹ * ∑ j : Fin N,
        (Real.sign (inner ℝ (x j : E) (w : E)) * |inner ℝ (x j : E) (w : E)| ^ (-(1 / 2 : ℝ))) *
          inner ℝ (x j : E) (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) w v) := by
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt |t|
  let g : Fin N → Metric.sphere (0 : E) 1 → ℝ := fun j q ↦ inner ℝ (x j : E) (q : E)
  have hι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : Metric.sphere (0 : E) 1 → E) w :=
    (contMDiff_coe_sphere (n := n) (m := 1) w).mdifferentiableAt one_ne_zero
  have hg : ∀ j : Fin N, MDifferentiableAt (𝓡 n) 𝓘(ℝ) (g j) w := fun j ↦ by
    have hfun : g j = (innerSL ℝ (x j : E)) ∘ ((↑) : Metric.sphere (0 : E) 1 → E) :=
      funext fun q ↦ (innerSL_apply_apply ℝ (x j : E) (q : E)).symm
    rw [hfun]; exact (innerSL ℝ (x j : E)).mdifferentiableAt.comp w hι
  have hφg : ∀ j : Fin N, MDifferentiableAt (𝓡 n) 𝓘(ℝ) (φ ∘ g j) w := fun j ↦
    (hasDerivAt_sqrt_abs (hw j)).differentiableAt.mdifferentiableAt.comp w (hg j)
  have hobj : sphereSqrtInnerObj x =
      (N : ℝ)⁻¹ • (fun q : Metric.sphere (0 : E) 1 ↦ ∑ j : Fin N, (φ ∘ g j) q) := by
    ext q; simp [sphereSqrtInnerObj_def, φ, g]
  rw [hobj, TauCeti.mvfderiv_const_smul_field, smul_apply,
    TauCeti.mvfderiv_fun_sum (fun j _ ↦ hφg j), sum_apply, smul_eq_mul]
  have hterm : ∀ j : Fin N,
      mvfderiv (𝓡 n) (φ ∘ g j) w v =
        2⁻¹ * ((Real.sign (inner ℝ (x j : E) (w : E)) *
          |inner ℝ (x j : E) (w : E)| ^ (-(1 / 2 : ℝ))) *
          inner ℝ (x j : E) (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) w v)) := by
    intro j
    have hhd := hasDerivAt_sqrt_abs (hw j)
    rw [TauCeti.mvfderiv_scalar_comp (hg j) hhd.differentiableAt,
      smul_apply, hhd.deriv, TauCeti.mvfderiv_inner_coe_sphere, smul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Ambient Riemannian gradient formula for `sphereSqrtInnerObj x` on the unit round sphere
`Metric.sphere (0 : E) 1` at any `w` with `∀ j : Fin N, ⟪x j, w⟫ ≠ 0`:
`grad f(w) = (2 N)⁻¹ • ∑ j, sign(⟪x_j, w⟫) |⟪x_j, w⟫|^{-1/2} (x_j - ⟪x_j, w⟫ w)`. -/
theorem mvfderiv_coe_mgradient_sphereSqrtInnerObj
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n N : ℕ}
    (x : Fin N → Metric.sphere (0 : E) 1) (w : Metric.sphere (0 : E) 1)
    (hw : ∀ j : Fin N, inner ℝ (x j : E) (w : E) ≠ 0)
    [Fact (Module.finrank ℝ E = n + 1)] :
    mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) w
        (Manifold.mgradient (𝓡 n) (sphereSqrtInnerObj x) w) =
      ((2 * (N : ℝ))⁻¹) • ∑ j : Fin N,
        (Real.sign (inner ℝ (x j : E) (w : E)) * |inner ℝ (x j : E) (w : E)| ^ (-(1 / 2 : ℝ))) •
          ((x j : E) - inner ℝ (x j : E) (w : E) • (w : E)) := by
  have hw_inner : inner ℝ (w : E) (w : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere w, one_pow]
  let G : E :=
    ((2 * (N : ℝ))⁻¹) • ∑ j : Fin N,
      (Real.sign (inner ℝ (x j : E) (w : E)) * |inner ℝ (x j : E) (w : E)| ^ (-(1 / 2 : ℝ))) •
        ((x j : E) - inner ℝ (x j : E) (w : E) • (w : E))
  have hG : G ∈ (ℝ ∙ (w : E))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [G, real_inner_smul_right, inner_sum]
    suffices h0 : (∑ j : Fin N,
        (Real.sign (inner ℝ (x j : E) (w : E)) * |inner ℝ (x j : E) (w : E)| ^ (-(1 / 2 : ℝ))) *
          inner ℝ (w : E) ((x j : E) - inner ℝ (x j : E) (w : E) • (w : E))) = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_sub_right, real_inner_smul_right, hw_inner, real_inner_comm (w : E) (x j : E),
      mul_one, sub_self, mul_zero]
  let u : TangentSpace (𝓡 n) w := (TauCeti.sphereTangentEquiv w).symm ⟨G, hG⟩
  have hu : mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) w u = G := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hgrad : Manifold.mgradient (𝓡 n) (sphereSqrtInnerObj x) w = u := by
    refine (Manifold.eq_mgradient_iff.2 fun v ↦ ?_).symm
    rw [TauCeti.inner_tangentSpace_sphere, hu, mvfderiv_sphereSqrtInnerObj x w hw v]
    simp only [G, real_inner_smul_left, sum_inner, inner_sub_left,
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, sub_zero]
  rw [hgrad, hu]

/-- Genuine `S¹` counterexample to the unscaled `1 / N` prefactor in the displayed intermediate
formula of Appendix C (`arXiv:2501.18164v6`, line 531): for `n = 1`, `N = 1`, `x_0 = e_0`, and
`w = (e_0 + e_1) / √2` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, `⟪x_0, w⟫ ≠ 0` holds,
yet the true Riemannian gradient differs from the unscaled `1 / N` expression by `1 / 2`. -/
theorem prop11_displayed_grad_factor_counterexample :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
    ∃ (x : Fin 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      (∀ j : Fin 1,
        inner ℝ (x j : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) ≠ 0) ∧
      mvfderiv (𝓡 1)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) w
          (Manifold.mgradient (𝓡 1) (sphereSqrtInnerObj x) w) ≠
        (1 : ℝ)⁻¹ • ∑ j : Fin 1,
          (Real.sign (inner ℝ (x j : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2))) *
            |inner ℝ (x j : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2))| ^
              (-(1 / 2 : ℝ))) •
            ((x j : EuclideanSpace ℝ (Fin 2)) -
              inner ℝ (x j : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) •
                (w : EuclideanSpace ℝ (Fin 2))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  have horth2 := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_mem : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]; exact horth2.1 0
  let x : Fin 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun _ ↦ ⟨e₀, he₀_mem⟩
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp [s]; rw [inv_pow, Real.sq_sqrt zero_le_two]; ring
  let w_vec : EuclideanSpace ℝ (Fin 2) := s • e₀ + s • e₁
  have he₀₀ : inner ℝ e₀ e₀ = 1 := by
    simpa only [ite_true] using orthonormal_iff_ite.mp horth2 0 0
  have he₁₁ : inner ℝ e₁ e₁ = 1 := by
    simpa only [ite_true] using orthonormal_iff_ite.mp horth2 1 1
  have he₀₁ : inner ℝ e₀ e₁ = 0 := by
    simpa [e₀, e₁] using orthonormal_iff_ite.mp horth2 0 1
  have he₁₀ : inner ℝ e₁ e₀ = 0 := by rw [real_inner_comm, he₀₁]
  have hw_mem : w_vec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq]
    simp only [w_vec, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, he₀₀, he₁₁, he₀₁, he₁₀]
    linear_combination 2 * hs_sq
  let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨w_vec, hw_mem⟩
  have hxw : inner ℝ (x 0 : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) = s := by
    change inner ℝ e₀ w_vec = s
    simp only [w_vec, inner_add_right, real_inner_smul_right, he₀₀, he₀₁]
    ring
  have hw_ne : ∀ j : Fin 1,
      inner ℝ (x j : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro j; fin_cases j; rw [hxw]; exact hs_pos.ne'
  refine ⟨x, w, hw_ne, ?_⟩
  rw [mvfderiv_coe_mgradient_sphereSqrtInnerObj x w hw_ne]
  intro hEq
  let V : EuclideanSpace ℝ (Fin 2) :=
    ∑ j : Fin 1,
      (Real.sign (inner ℝ (x j : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2))) *
        |inner ℝ (x j : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2))| ^
          (-(1 / 2 : ℝ))) •
        ((x j : EuclideanSpace ℝ (Fin 2)) -
          inner ℝ (x j : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) •
            (w : EuclideanSpace ℝ (Fin 2)))
  have hEq' : ((2 * ((1 : ℕ) : ℝ))⁻¹) • V = (1 : ℝ)⁻¹ • V := hEq
  have hV_inner : inner ℝ e₁ V = -(|s| ^ (-(1 / 2 : ℝ)) * (1 / 2)) := by
    dsimp [V]
    rw [Fin.sum_univ_one, hxw, Real.sign_of_pos hs_pos, one_mul, real_inner_smul_right,
      inner_sub_right, real_inner_smul_right]
    change |s| ^ (-(1 / 2 : ℝ)) * (inner ℝ e₁ e₀ - s * inner ℝ e₁ w_vec) = _
    have he₁w : inner ℝ e₁ w_vec = s := by
      simp only [w_vec, inner_add_right, real_inner_smul_right, he₁₀, he₁₁]
      ring
    rw [he₁₀, he₁w]
    linear_combination -(|s| ^ (-(1 / 2 : ℝ))) * hs_sq
  have hV_ne : inner ℝ e₁ V ≠ 0 := by
    rw [hV_inner]
    have hrpow_pos : 0 < |s| ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (abs_pos.mpr hs_pos.ne') _
    linarith
  have h1 := congrArg (inner ℝ e₁) hEq'
  simp only [real_inner_smul_right, Nat.cast_one, mul_one, inv_one, one_mul] at h1
  exact hV_ne (by linarith)

private lemma exists_orthogonal_inner_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (x₀ e : E) (he₀ : inner ℝ x₀ e = 0) (he_ne : e ≠ 0)
    (v : Fin N → E) (hv : ∀ j : Fin N, inner ℝ x₀ (v j) = 0) (s : Finset (Fin N)) :
    ∃ u₀ : E, inner ℝ x₀ u₀ = 0 ∧ u₀ ≠ 0 ∧ ∀ j ∈ s, v j ≠ 0 → inner ℝ (v j) u₀ ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨e, he₀, he_ne, fun _ hj ↦ False.elim (notMem_empty _ hj)⟩
  | @insert k s hks ih =>
    rcases ih with ⟨u₀, hu₀_orth, hu₀_ne, hu₀_s⟩
    by_cases hvk : v k = 0 ∨ inner ℝ (v k) u₀ ≠ 0
    · refine ⟨u₀, hu₀_orth, hu₀_ne, fun j hj hvj ↦ ?_⟩
      rcases mem_insert.mp hj with rfl | hjs
      · exact hvk.resolve_left hvj
      · exact hu₀_s j hjs hvj
    · push Not at hvk
      rcases hvk with ⟨hvk_ne, hvk_orth⟩
      let f : Fin N → ℝ := fun i ↦ |-inner ℝ (v i) u₀ / inner ℝ (v i) (v k)|
      let t : ℝ := 1 + ∑ i ∈ s, f i
      have ht_ge : 1 ≤ t := by
        have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge
      let u₁ : E := u₀ + t • v k
      have hu₁_orth : inner ℝ x₀ u₁ = 0 := by
        rw [inner_add_right, real_inner_smul_right, hu₀_orth, hv k, mul_zero, add_zero]
      have hu₁_k : inner ℝ (v k) u₁ ≠ 0 := by
        rw [inner_add_right, real_inner_smul_right, hvk_orth, zero_add,
          real_inner_self_eq_norm_sq]
        exact mul_ne_zero ht_pos.ne' (sq_pos_of_pos (norm_pos_iff.mpr hvk_ne)).ne'
      have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hu₁_k (by rw [h0, inner_zero_right])
      refine ⟨u₁, hu₁_orth, hu₁_ne, fun j hj hvj ↦ ?_⟩
      rcases mem_insert.mp hj with rfl | hjs
      · exact hu₁_k
      · have hj_u₀ : inner ℝ (v j) u₀ ≠ 0 := hu₀_s j hjs hvj
        intro hEq
        rw [inner_add_right, real_inner_smul_right] at hEq
        have hjk_ne : inner ℝ (v j) (v k) ≠ 0 := fun h0 ↦
          hj_u₀ (by rw [h0, mul_zero, add_zero] at hEq; exact hEq)
        have ht_eq : t = -inner ℝ (v j) u₀ / inner ℝ (v j) (v k) := by
          rw [eq_div_iff hjk_ne]; linarith
        have hle_sum : f j ≤ ∑ i ∈ s, f i :=
          Finset.single_le_sum (f := f) (fun _ _ ↦ abs_nonneg _) hjs
        have hle_t : t ≤ f j := by dsimp [f]; simpa [ht_eq] using le_abs_self t
        linarith

private lemma exists_unit_orthogonal_avoiding
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [NeZero n] [Fact (Module.finrank ℝ E = n + 1)]
    {N : ℕ} (x : Fin N → Metric.sphere (0 : E) 1) (p : Metric.sphere (0 : E) 1) :
    ∃ u : E, ‖u‖ = 1 ∧ inner ℝ (p : E) u = 0 ∧
      ∀ j : Fin N, inner ℝ (x j : E) u = 0 →
        inner ℝ (x j : E) (p : E) ^ 2 = 1 ∧
        (x j : E) = inner ℝ (x j : E) (p : E) • (p : E) := by
  have hp_norm : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p
  have hp_inner : inner ℝ (p : E) (p : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, hp_norm, one_pow]
  let i₀ : Fin n := ⟨0, Nat.pos_of_neZero n⟩
  let v₀ : TangentSpace (𝓡 n) p := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ (1 : ℝ))
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun (congrArg WithLp.ofLp h0) i₀)
  let e_sub := TauCeti.sphereTangentEquiv (n := n) p v₀
  let e : E := (e_sub : E)
  have he_ne : e ≠ 0 := fun h0 ↦
    hv₀_ne ((TauCeti.sphereTangentEquiv (n := n) p).injective
      ((Subtype.ext h0).trans (map_zero _).symm))
  have he₀ : inner ℝ (p : E) e = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp e_sub.2
  let v : Fin N → E := fun j ↦ (x j : E) - inner ℝ (x j : E) (p : E) • (p : E)
  have hv : ∀ j : Fin N, inner ℝ (p : E) (v j) = 0 := fun j ↦ by
    rw [inner_sub_right, real_inner_smul_right, hp_inner, mul_one,
      real_inner_comm (p : E) (x j : E), sub_self]
  obtain ⟨u₀, hu₀_orth, hu₀_ne, hu₀_all⟩ :=
    exists_orthogonal_inner_ne_zero (p : E) e he₀ he_ne v hv Finset.univ
  let u : E := ‖u₀‖⁻¹ • u₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
  have hu_orth : inner ℝ (p : E) u = 0 := by rw [real_inner_smul_right, hu₀_orth, mul_zero]
  refine ⟨u, hu_norm, hu_orth, fun j hj0 ↦ ?_⟩
  have hvj_u : inner ℝ (v j) u = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hu_orth, mul_zero, sub_zero, hj0]
  have hvj_u₀ : inner ℝ (v j) u₀ = 0 := by
    rw [real_inner_smul_right] at hvj_u
    exact (mul_eq_zero.mp hvj_u).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hu₀_ne))
  have hvj_zero : v j = 0 := by_contra fun hvj_ne ↦ hu₀_all j (mem_univ j) hvj_ne hvj_u₀
  have hxj_eq : (x j : E) = inner ℝ (x j : E) (p : E) • (p : E) := sub_eq_zero.mp hvj_zero
  have hxj_sq : inner ℝ (x j : E) (p : E) ^ 2 = 1 := by
    have hnorm' : |inner ℝ (x j : E) (p : E)| = 1 := by
      have h1 := (congrArg norm hxj_eq).symm.trans (norm_eq_of_mem_sphere (x j))
      rwa [norm_smul, Real.norm_eq_abs, hp_norm, mul_one] at h1
    rw [← sq_abs, hnorm', one_pow]
  exact ⟨hxj_sq, hxj_eq⟩

/-- **Proposition 1** (Appendix C, `main.tex:514`): for any non-empty dataset
`x : Fin N → Metric.sphere (0 : E) 1` on a unit round sphere of dimension `n ≥ 1` and any bound
`B : ℝ`, there exists `w : Metric.sphere (0 : E) 1` in the smooth locus (`∀ j, ⟪x_j, w⟫ ≠ 0`) at
which `B < ‖grad f(w)‖`. -/
theorem unbounded_mgradient_sphereSqrtInnerObj
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n N : ℕ}
    (x : Fin N → Metric.sphere (0 : E) 1) (B : ℝ)
    [NeZero n] [Fact (Module.finrank ℝ E = n + 1)] [NeZero N] :
    ∃ w : Metric.sphere (0 : E) 1,
      (∀ j : Fin N, inner ℝ (x j : E) (w : E) ≠ 0) ∧
      B < ‖Manifold.mgradient (𝓡 n) (sphereSqrtInnerObj x) w‖ := by
  classical
  let j₀ : Fin N := ⟨0, Nat.pos_of_neZero N⟩
  let p : Metric.sphere (0 : E) 1 := x j₀
  have hp_norm : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p
  have hp_inner : inner ℝ (p : E) (p : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, hp_norm, one_pow]
  obtain ⟨u, hu_norm, hu_orth, hu_col⟩ := exists_unit_orthogonal_avoiding (n := n) x p
  have hu_orth' : inner ℝ u (p : E) = 0 := by rw [real_inner_comm, hu_orth]
  have hu_inner : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ inner ℝ (x j : E) u = 0)
  let Sc : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ ¬inner ℝ (x j : E) u = 0)
  have hj₀_S : j₀ ∈ S := mem_filter.mpr ⟨mem_univ j₀, hu_orth⟩
  let C_rem : ℝ := ∑ j ∈ Sc, (|inner ℝ (x j : E) u| / 4) ^ (-(1 / 2 : ℝ))
  have hC_rem_nonneg : 0 ≤ C_rem :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (by positivity) _
  let f_inv : Fin N → ℝ := fun i ↦ 4 / |inner ℝ (x i : E) u|
  let t : ℝ := 2 + (∑ j ∈ Sc, f_inv j) + (2 * (2 * (N : ℝ) * max B 0 + C_rem + 1)) ^ 2
  have ht_ge_two : 2 ≤ t := by
    have h1 : 0 ≤ ∑ j ∈ Sc, f_inv j := Finset.sum_nonneg fun _ _ ↦ by positivity
    have h2 : 0 ≤ (2 * (2 * (N : ℝ) * max B 0 + C_rem + 1)) ^ 2 := sq_nonneg _
    linarith
  have ht_pos : 0 < t := by linarith
  let c : ℝ := 1 / t
  let s : ℝ := Real.sqrt (1 - 1 / t ^ 2)
  have hc_pos : 0 < c := one_div_pos.mpr ht_pos
  have hc_le_half : c ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ht_ge_two
  have h1_sub_ge : 3 / 4 ≤ 1 - 1 / t ^ 2 := by
    have hsq : (1 / t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hc_pos.le hc_le_half 2
    rw [div_pow, one_pow] at hsq; linarith
  have hs_ge_half : 1 / 2 ≤ s := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_pos : 0 < s := by linarith
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; rw [Real.sq_sqrt (by linarith), div_pow, one_pow, add_sub_cancel]
  let w_vec : E := c • (p : E) + s • u
  have hw_norm_sq : ‖w_vec‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w_vec, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hp_inner, hu_inner, hu_orth, hu_orth']
    linear_combination hcs_sq
  have hw_mem : w_vec ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hw_norm_sq, one_pow])
  let w : Metric.sphere (0 : E) 1 := ⟨w_vec, hw_mem⟩
  let v_vec : E := s • (p : E) - c • u
  have hv_norm_sq : ‖v_vec‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v_vec, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hp_inner, hu_inner, hu_orth, hu_orth']
    linear_combination hcs_sq
  have hv_norm : ‖v_vec‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hv_norm_sq, one_pow])
  have hwv_orth : inner ℝ (w : E) v_vec = 0 := by
    change inner ℝ w_vec v_vec = 0
    simp only [w_vec, v_vec, inner_add_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hp_inner, hu_inner, hu_orth, hu_orth']
    ring
  have hw_Sc : ∀ j ∈ Sc, |inner ℝ (x j : E) u| / 4 ≤ |inner ℝ (x j : E) (w : E)| := by
    intro j hj
    have hj_pos : 0 < |inner ℝ (x j : E) u| := abs_pos.mpr (mem_filter.mp hj).2
    have ht_ge_j : 4 / |inner ℝ (x j : E) u| ≤ t := by
      have hsingle := Finset.single_le_sum (f := f_inv) (fun _ _ ↦ by positivity) hj
      have hsq : 0 ≤ (2 * (2 * (N : ℝ) * max B 0 + C_rem + 1)) ^ 2 := sq_nonneg _
      dsimp [f_inv] at hsingle; linarith
    have hc_le_j : c ≤ |inner ℝ (x j : E) u| / 4 := by
      dsimp [c]; rw [one_div_le ht_pos (div_pos hj_pos (by norm_num)), one_div_div]; exact ht_ge_j
    have hxp_le : |inner ℝ (x j : E) (p : E)| ≤ 1 := by
      calc |inner ℝ (x j : E) (p : E)| ≤ ‖(x j : E)‖ * ‖(p : E)‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [norm_eq_of_mem_sphere (x j), hp_norm, mul_one]
    have h_inner_w : inner ℝ (x j : E) (w : E) =
        s * inner ℝ (x j : E) u + c * inner ℝ (x j : E) (p : E) := by
      change inner ℝ (x j : E) (c • (p : E) + s • u) = _
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, add_comm]
    have h_tri : |s * inner ℝ (x j : E) u| - |c * inner ℝ (x j : E) (p : E)| ≤
        |inner ℝ (x j : E) (w : E)| := by
      rw [h_inner_w]
      simpa [sub_neg_eq_add, abs_neg] using
        abs_sub_abs_le_abs_sub (s * inner ℝ (x j : E) u) (-c * inner ℝ (x j : E) (p : E))
    rw [abs_mul, abs_mul, abs_of_pos hs_pos, abs_of_pos hc_pos] at h_tri
    have h1 := mul_le_mul_of_nonneg_right hs_ge_half hj_pos.le
    have h2 : c * |inner ℝ (x j : E) (p : E)| ≤ c * 1 :=
      mul_le_mul_of_nonneg_left hxp_le hc_pos.le
    linarith
  have hw_S : ∀ j ∈ S,
      inner ℝ (x j : E) (w : E) = inner ℝ (x j : E) (p : E) * c ∧
      inner ℝ (x j : E) v_vec = inner ℝ (x j : E) (p : E) * s ∧
      inner ℝ (x j : E) (p : E) ^ 2 = 1 := by
    intro j hj
    obtain ⟨hj_sq, hj_eq⟩ := hu_col j (mem_filter.mp hj).2
    let a : ℝ := inner ℝ (x j : E) (p : E)
    have hj_eq' : (x j : E) = a • (p : E) := hj_eq
    have h1 : inner ℝ (x j : E) (w : E) = a * c := by
      change inner ℝ (x j : E) (c • (p : E) + s • u) = _
      rw [hj_eq']
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, hp_inner, hu_orth]
      ring
    have h2 : inner ℝ (x j : E) v_vec = a * s := by
      change inner ℝ (x j : E) (s • (p : E) - c • u) = _
      rw [hj_eq']
      simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right, hp_inner, hu_orth]
      ring
    exact ⟨h1, h2, hj_sq⟩
  have hw_ne : ∀ j : Fin N, inner ℝ (x j : E) (w : E) ≠ 0 := by
    intro j
    by_cases hj : inner ℝ (x j : E) u = 0
    · obtain ⟨h1, _, h3⟩ := hw_S j (mem_filter.mpr ⟨mem_univ j, hj⟩)
      rw [h1]
      refine mul_ne_zero (fun h0 ↦ (zero_ne_one (α := ℝ)) ?_) hc_pos.ne'
      rwa [h0, zero_pow two_ne_zero] at h3
    · exact abs_pos.mp (lt_of_lt_of_le (div_pos (abs_pos.mpr hj) (by norm_num))
        (hw_Sc j (mem_filter.mpr ⟨mem_univ j, hj⟩)))
  refine ⟨w, hw_ne, ?_⟩
  let term : Fin N → ℝ := fun j ↦
    (Real.sign (inner ℝ (x j : E) (w : E)) * |inner ℝ (x j : E) (w : E)| ^ (-(1 / 2 : ℝ))) *
      inner ℝ (x j : E) v_vec
  have hinner_grad :
      inner ℝ (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) w
        (Manifold.mgradient (𝓡 n) (sphereSqrtInnerObj x) w)) v_vec =
        (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, term j := by
    rw [mvfderiv_coe_mgradient_sphereSqrtInnerObj x w hw_ne, real_inner_smul_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hwv_orth, mul_zero, sub_zero]
  have hterm_S : ∀ j ∈ S, term j = s * Real.sqrt t := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hw_S j hj
    dsimp [term]; rw [h1, h2]
    let a : ℝ := inner ℝ (x j : E) (p : E)
    change (Real.sign (a * c) * |a * c| ^ (-(1 / 2 : ℝ))) * (a * s) = s * Real.sqrt t
    have ha_abs : |a| = 1 :=
      (sq_eq_sq₀ (abs_nonneg a) zero_le_one).mp (by rw [sq_abs, h3, one_pow])
    have ha_ne : a ≠ 0 := abs_pos.mp (by rw [ha_abs]; exact one_pos)
    have hsign_a : Real.sign (a * c) * a = 1 := by
      rcases lt_or_gt_of_ne ha_ne with hlt | hgt
      · have ha_eq : a = -1 := by linarith [abs_of_neg hlt]
        rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hlt hc_pos), ha_eq]; ring
      · have ha_eq : a = 1 := by linarith [abs_of_pos hgt]
        rw [Real.sign_of_pos (mul_pos hgt hc_pos), ha_eq]; ring
    have habs_ac : |a * c| ^ (-(1 / 2 : ℝ)) = Real.sqrt t := by
      rw [abs_mul, ha_abs, one_mul, abs_of_pos hc_pos, rpow_neg_half_eq_inv_sqrt hc_pos.le]
      dsimp [c]; rw [one_div, Real.sqrt_inv, inv_inv]
    calc (Real.sign (a * c) * |a * c| ^ (-(1 / 2 : ℝ))) * (a * s)
        = (Real.sign (a * c) * a) * s * |a * c| ^ (-(1 / 2 : ℝ)) := by ring
      _ = s * Real.sqrt t := by rw [hsign_a, habs_ac, one_mul]
  have hsum_S : (1 / 2) * Real.sqrt t ≤ ∑ j ∈ S, term j := by
    calc (1 / 2) * Real.sqrt t ≤ s * Real.sqrt t :=
        mul_le_mul_of_nonneg_right hs_ge_half (Real.sqrt_nonneg t)
      _ = term j₀ := (hterm_S j₀ hj₀_S).symm
      _ ≤ ∑ j ∈ S, term j :=
        Finset.single_le_sum (f := term) (fun j hj ↦ by rw [hterm_S j hj]; positivity) hj₀_S
  have hterm_Sc : ∀ j ∈ Sc, -((|inner ℝ (x j : E) u| / 4) ^ (-(1 / 2 : ℝ))) ≤ term j := by
    intro j hj
    have hδ_pos : 0 < |inner ℝ (x j : E) u| / 4 :=
      div_pos (abs_pos.mpr (mem_filter.mp hj).2) (by norm_num)
    refine neg_le_of_abs_le ?_
    dsimp [term]; rw [abs_mul, abs_mul]
    have hsign_le : |Real.sign (inner ℝ (x j : E) (w : E))| ≤ 1 := by
      rcases Real.sign_apply_eq (inner ℝ (x j : E) (w : E)) with h | h | h <;> rw [h] <;> norm_num
    have hinner_le : |inner ℝ (x j : E) v_vec| ≤ 1 := by
      calc |inner ℝ (x j : E) v_vec| ≤ ‖(x j : E)‖ * ‖v_vec‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [norm_eq_of_mem_sphere (x j), hv_norm, mul_one]
    have hrpow_le : |(|inner ℝ (x j : E) (w : E)| ^ (-(1 / 2 : ℝ)))| ≤
        (|inner ℝ (x j : E) u| / 4) ^ (-(1 / 2 : ℝ)) := by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.rpow_neg (abs_nonneg _), Real.rpow_neg hδ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hδ_pos _)
        (Real.rpow_le_rpow hδ_pos.le (hw_Sc j hj) (by norm_num))
    have hprod1 : |Real.sign (inner ℝ (x j : E) (w : E))| *
        |(|inner ℝ (x j : E) (w : E)| ^ (-(1 / 2 : ℝ)))| ≤
        1 * (|inner ℝ (x j : E) u| / 4) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul hsign_le hrpow_le (abs_nonneg _) zero_le_one
    have hprod2 := mul_le_mul hprod1 hinner_le (abs_nonneg _) (by positivity)
    linarith
  have hsum_Sc : -C_rem ≤ ∑ j ∈ Sc, term j := by
    dsimp [C_rem]; rw [← sum_neg_distrib]; exact Finset.sum_le_sum hterm_Sc
  have hsum_all : (1 / 2) * Real.sqrt t - C_rem ≤ ∑ j : Fin N, term j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin N ↦ inner ℝ (x j : E) u = 0)]
    change (1 / 2) * Real.sqrt t - C_rem ≤ (∑ j ∈ S, term j) + (∑ j ∈ Sc, term j)
    linarith
  have hsqrt_t_ge : 2 * (2 * (N : ℝ) * max B 0 + C_rem + 1) ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (2 * (N : ℝ) * max B 0 + C_rem + 1))]
    refine Real.sqrt_le_sqrt ?_
    have h1 : 0 ≤ ∑ j ∈ Sc, f_inv j := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have h2N_pos : 0 < 2 * (N : ℝ) :=
    mul_pos two_pos (Nat.cast_pos.mpr (Nat.pos_of_neZero N))
  have hinner_gt : B < inner ℝ (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) w
      (Manifold.mgradient (𝓡 n) (sphereSqrtInnerObj x) w)) v_vec := by
    rw [hinner_grad, ← div_eq_inv_mul]
    exact lt_of_le_of_lt (le_max_left B 0) ((lt_div_iff₀ h2N_pos).mpr (by linarith))
  have hcs : inner ℝ (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) w
      (Manifold.mgradient (𝓡 n) (sphereSqrtInnerObj x) w)) v_vec ≤
      ‖Manifold.mgradient (𝓡 n) (sphereSqrtInnerObj x) w‖ := by
    calc inner ℝ (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) w
        (Manifold.mgradient (𝓡 n) (sphereSqrtInnerObj x) w)) v_vec
        ≤ ‖mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) w
            (Manifold.mgradient (𝓡 n) (sphereSqrtInnerObj x) w)‖ * ‖v_vec‖ :=
      real_inner_le_norm _ _
      _ = ‖Manifold.mgradient (𝓡 n) (sphereSqrtInnerObj x) w‖ := by
        rw [hv_norm, mul_one, ← TauCeti.norm_tangentSpace_sphere]
  exact lt_of_lt_of_le hinner_gt hcs

end SphereRetractionAndProp1

/-! ### 4. Curved-`S²` Joint Non-Vacuity Witness for RSGD -/

section CurvedS2Witness

/-- Two-component height-function family on the round unit 2-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`: `f_0(q) = ⟪e_0, q⟫` and `f_1(q) = ⟪e_1, q⟫`. -/
def s2WitnessComp (j : Fin 2)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  inner ℝ (EuclideanSpace.single j.castSucc 1) (q : EuclideanSpace ℝ (Fin 3))

@[simp, grind =]
theorem s2WitnessComp_apply (j : Fin 2)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    s2WitnessComp j q =
      inner ℝ (EuclideanSpace.single j.castSucc 1) (q : EuclideanSpace ℝ (Fin 3)) := by
  unfold s2WitnessComp; rfl

/-- Genuine non-constant curved-`S²` joint non-vacuity witness on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` with exponential retraction
`riemannianExp (𝓡 2) _`, uniform distribution `PMF.uniformFintype (Fin 2)`, component functions
`s2WitnessComp`, and objective `empiricalRisk s2WitnessComp`, simultaneously establishing
`IsRetraction`, `IsRetractionSmooth` (`L_r = 1`), `IsBoundedVarianceEstimator` (`σ = 1`), global
lower bound `-1`, non-constancy, non-zero Riemannian gradient, and strictly positive stochastic
gradient variance. -/
theorem s2_rsgd_nonconstant_witness :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    IsRetraction (𝓡 2) (riemannianExp (𝓡 2) S2) ∧
      IsRetractionSmooth (𝓡 2) (riemannianExp (𝓡 2) S2) (empiricalRisk s2WitnessComp) 1 ∧
      IsBoundedVarianceEstimator (𝓡 2) (PMF.uniformFintype (Fin 2))
        (empiricalRisk s2WitnessComp) s2WitnessComp 1 ∧
      (∀ q : S2, -1 ≤ empiricalRisk s2WitnessComp q) ∧
      (∃ q₁ q₂ : S2, empiricalRisk s2WitnessComp q₁ ≠ empiricalRisk s2WitnessComp q₂) ∧
      (∃ q : S2, mgradient (𝓡 2) (empiricalRisk s2WitnessComp) q ≠ 0) ∧
      (∃ q : S2,
        0 < varPiVec (PMF.uniformFintype (Fin 2))
          (fun j ↦ mgradient (𝓡 2) (s2WitnessComp j) q)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_sphere 2
  let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S2 ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (le_top : (∞ : ℕ∞ω) ≤ ω)
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)
  have hinner_single : ∀ i k : Fin 3,
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) =
        if i = k then 1 else 0 :=
    orthonormal_iff_ite.mp horth
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let a : EuclideanSpace ℝ (Fin 3) := (2 : ℝ)⁻¹ • (e₀ + e₁)
  have hf_eq : empiricalRisk s2WitnessComp =
      fun q : S2 ↦ inner ℝ a (q : EuclideanSpace ℝ (Fin 3)) := by
    ext q
    rw [empiricalRisk_apply, Fin.sum_univ_two, s2WitnessComp_apply, s2WitnessComp_apply,
      real_inner_smul_left, inner_add_left]
    rfl
  have ha_norm_sq : ‖a‖ ^ 2 = 1 / 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [a, e₀, e₁, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hinner_single]
    norm_num
  have ha_norm_le : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a]
  have hRetr : IsRetraction (𝓡 2) (riemannianExp (𝓡 2) S2) :=
    isRetraction_riemannianExp (𝓡 2) S2
  have hSmooth : IsRetractionSmooth (𝓡 2) (riemannianExp (𝓡 2) S2)
      (empiricalRisk s2WitnessComp) 1 := by
    let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) S2
    have hcomp : @CompleteSpace S2 ms.toUniformSpace :=
      (@completeSpace_iff_isComplete_univ _ ms.toUniformSpace).mpr
        (@IsCompact.isComplete _ ms.toUniformSpace (s := Set.univ) isCompact_univ)
    have hlip_a := Optimization.hasRiemannianLipschitzGrad_inner_coe_sphere (n := 2) a
    have hlip_1 : @Optimization.HasRiemannianLipschitzGrad (EuclideanSpace ℝ (Fin 2)) _ _ _
        (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _ S2 ms _ _ _ _
        (empiricalRisk s2WitnessComp) 1 := by
      rw [hf_eq]
      exact @Optimization.HasRiemannianLipschitzGrad.mono (EuclideanSpace ℝ (Fin 2)) _ _ _
        (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _ S2 ms _ _ _ _ _ _ 1 hlip_a ha_norm_le
    exact @isRetractionSmooth_riemannianExp_of_hasRiemannianLipschitzGrad
      (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _ S2 ms _ _ _ _
      inferInstance hcomp _ 1 one_pos hlip_1
  have hcomp_eq : ∀ j : Fin 2, s2WitnessComp j =
      fun y : S2 ↦ inner ℝ (EuclideanSpace.single j.castSucc 1) (y : EuclideanSpace ℝ (Fin 3)) :=
    fun j ↦ funext (s2WitnessComp_apply j)
  have hcomp_diff : ∀ j : Fin 2, MDifferentiable (𝓡 2) 𝓘(ℝ) (s2WitnessComp j) := by
    intro j
    have hfun : s2WitnessComp j =
        (innerSL ℝ (EuclideanSpace.single j.castSucc (1 : ℝ))) ∘
          ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) :=
      funext fun q ↦ (s2WitnessComp_apply j q).trans
        (innerSL_apply_apply ℝ _ (q : EuclideanSpace ℝ (Fin 3))).symm
    rw [hfun]
    exact ((innerSL ℝ (EuclideanSpace.single j.castSucc (1 : ℝ))).contDiff.contMDiff.comp
      (contMDiff_coe_sphere (n := 2) (m := 1))).mdifferentiable one_ne_zero
  have hgrad_diff_norm_sq : ∀ (j : Fin 2) (q : S2),
      ‖mgradient (𝓡 2) (s2WitnessComp j) q -
          mgradient (𝓡 2) (empiricalRisk s2WitnessComp) q‖ ^ 2 =
        1 / 2 -
          inner ℝ (EuclideanSpace.single j.castSucc (1 : ℝ) - a)
            (q : EuclideanSpace ℝ (Fin 3)) ^ 2 := by
    intro j q
    let b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single j.castSucc 1 - a
    have hb_norm_sq : ‖b‖ ^ 2 = 1 / 2 := by
      rw [← real_inner_self_eq_norm_sq]
      fin_cases j <;> {
        simp only [b, a, e₀, e₁, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, Fin.zero_eta, Fin.mk_one,
          Fin.castSucc_zero, Fin.castSucc_one, hinner_single]
        norm_num
      }
    have hsub_grad : mgradient (𝓡 2) (s2WitnessComp j) q -
        mgradient (𝓡 2) (empiricalRisk s2WitnessComp) q =
        mgradient (𝓡 2) (fun y : S2 ↦ inner ℝ b (y : EuclideanSpace ℝ (Fin 3))) q := by
      apply injective_mvfderiv_subtypeVal_sphere q
      rw [map_sub, hcomp_eq j, hf_eq,
        TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere,
        TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere,
        TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere]
      simp only [b, inner_sub_left, sub_smul]
      abel
    rw [hsub_grad, TauCeti.norm_mgradient_inner_coe_sphere_sq, hb_norm_sq]
  have hEst : IsBoundedVarianceEstimator (𝓡 2) (PMF.uniformFintype (Fin 2))
      (empiricalRisk s2WitnessComp) s2WitnessComp 1 := by
    refine isBoundedVarianceEstimator_uniformFintype s2WitnessComp hcomp_diff one_pos fun j q ↦ ?_
    rw [hgrad_diff_norm_sq j q]
    nlinarith [sq_nonneg
      (inner ℝ (EuclideanSpace.single j.castSucc (1 : ℝ) - a) (q : EuclideanSpace ℝ (Fin 3)))]
  have hLower : ∀ q : S2, -1 ≤ empiricalRisk s2WitnessComp q := by
    intro q
    rw [hf_eq]
    refine neg_le_of_abs_le ?_
    calc |inner ℝ a (q : EuclideanSpace ℝ (Fin 3))|
        ≤ ‖a‖ * ‖(q : EuclideanSpace ℝ (Fin 3))‖ := abs_real_inner_le_norm _ _
      _ = ‖a‖ := by rw [norm_eq_of_mem_sphere q, mul_one]
      _ ≤ 1 := ha_norm_le
  have he₀_mem : e₀ ∈ S2 := by rw [mem_sphere_zero_iff_norm]; exact horth.1 0
  have he₂_mem : e₂ ∈ S2 := by rw [mem_sphere_zero_iff_norm]; exact horth.1 2
  let q₀ : S2 := ⟨e₀, he₀_mem⟩
  let q₂ : S2 := ⟨e₂, he₂_mem⟩
  have ha_q₀ : inner ℝ a (q₀ : EuclideanSpace ℝ (Fin 3)) = 1 / 2 := by
    change inner ℝ a e₀ = 1 / 2
    simp only [a, e₀, e₁, inner_add_left, real_inner_smul_left, hinner_single]
    norm_num
  have ha_q₂ : inner ℝ a (q₂ : EuclideanSpace ℝ (Fin 3)) = 0 := by
    change inner ℝ a e₂ = 0
    simp only [a, e₀, e₁, e₂, inner_add_left, real_inner_smul_left, hinner_single]
    norm_num
  have hNonConst :
      ∃ q₁ q₂' : S2, empiricalRisk s2WitnessComp q₁ ≠ empiricalRisk s2WitnessComp q₂' :=
    ⟨q₀, q₂, by rw [hf_eq]; dsimp only; rw [ha_q₀, ha_q₂]; norm_num⟩
  have hGradNe : ∃ q : S2, mgradient (𝓡 2) (empiricalRisk s2WitnessComp) q ≠ 0 := by
    refine ⟨q₂, fun h0 ↦ ?_⟩
    have hsq := TauCeti.norm_mgradient_inner_coe_sphere_sq (n := 2) a q₂
    rw [← hf_eq, h0, norm_zero, zero_pow two_ne_zero, ha_norm_sq, ha_q₂] at hsq
    norm_num at hsq
  have hVarPos : ∃ q : S2,
      0 < varPiVec (PMF.uniformFintype (Fin 2))
        (fun j ↦ mgradient (𝓡 2) (s2WitnessComp j) q) := by
    refine ⟨q₂, ?_⟩
    rw [hEst.varPiVec_eq q₂, expectPi_def, Fin.sum_univ_two,
      toReal_uniformFintype_fin 2 0, toReal_uniformFintype_fin 2 1,
      hgrad_diff_norm_sq 0 q₂, hgrad_diff_norm_sq 1 q₂]
    have h0_orth : inner ℝ (EuclideanSpace.single (0 : Fin 2).castSucc (1 : ℝ) - a)
        (q₂ : EuclideanSpace ℝ (Fin 3)) = 0 := by
      change inner ℝ (e₀ - a) e₂ = 0
      simp only [a, e₀, e₁, e₂, inner_sub_left, inner_add_left, real_inner_smul_left,
        hinner_single]
      norm_num
    have h1_orth : inner ℝ (EuclideanSpace.single (1 : Fin 2).castSucc (1 : ℝ) - a)
        (q₂ : EuclideanSpace ℝ (Fin 3)) = 0 := by
      change inner ℝ (e₁ - a) e₂ = 0
      simp only [a, e₀, e₁, e₂, inner_sub_left, inner_add_left, real_inner_smul_left,
        hinner_single]
      norm_num
    rw [h0_orth, h1_orth]
    norm_num
  exact ⟨hRetr, hSmooth, hEst, hLower, hNonConst, hGradNe, hVarPos⟩

end CurvedS2Witness

end Papers.arxiv_2501_18164

end
