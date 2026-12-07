module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "A
   Sketch-and-Project Analysis of Subsampled Natural Gradient Algorithms", arXiv:2508.21022
   (v3), https://arxiv.org/abs/2508.21022v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.LinearAlgebra.Matrix.AdjugateMinor
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions for Subsampled Natural Gradient and Sketch-and-Project Analysis

This module formalizes the shared row-subsampling carriers, Tikhonov-regularized operators,
moment matrices, spectral rate constants, and sampling laws for `arXiv:2508.21022v3` under
standard Lean axioms.

## Main declarations

1. **Row mini-batches and row subsampling**: `RowBatch`, `batchEmb`, `batchSelect`, `subMat`,
   `subVec`, `fullRowBatch`.
2. **Tikhonov-regularized pseudoinverse, NGD, SNG, sketch-and-project, regularized block Kaczmarz,
   and two-mini-batch updates**: `regPinv`, `ngdObj`, `ngdStep`, `isLeast_ngdObj_ngdStep`,
   `sngStep`, `sketchProjStep`, `regBlockKaczmarzStep`, `twoBatchStep`.
3. **Expected projectors, sketch rate, preconditioner, and second-moment constants**: `regProj`,
   `expectedProj`, `sketchRate`, `expectedWeight`, `sngPrecond`, `secondMomentMat`,
   `secondMomentGamma`, `accelBeta`, `matSeminormSq`.

## Source correspondence

- `arXiv:2508.21022v3`, Section 3, Section 4, Section 6, and Appendix A.
-/

public section

namespace Papers.arxiv_2508_21022

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Row Mini-Batches and Row Subsampling -/

/-- A row mini-batch selecting `k` distinct row indices from `Fin m`. -/
@[ext]
structure RowBatch (m k : ℕ) where
  /-- Selected subset of row indices in `Fin m`. -/
  rows : Finset (Fin m)
  /-- Exact cardinality `|rows| = k`. -/
  card_eq : rows.card = k

/-- Canonical equivalence between `RowBatch m k` and `k`-element subsets of `Fin m`. -/
def rowBatchEquiv (m k : ℕ) : RowBatch m k ≃ {S : Finset (Fin m) // S.card = k} where
  toFun S := ⟨S.rows, S.card_eq⟩
  invFun S := ⟨S.1, S.2⟩
  left_inv S := by cases S; rfl
  right_inv S := by cases S; rfl

/-- Definitional expansion of `rowBatchEquiv`. -/
theorem rowBatchEquiv_def (m k : ℕ) :
    rowBatchEquiv m k =
      ⟨fun S ↦ ⟨S.rows, S.card_eq⟩, fun S ↦ ⟨S.1, S.2⟩,
        fun S ↦ by cases S; rfl, fun S ↦ by cases S; rfl⟩ := by rfl

@[simp]
theorem rowBatchEquiv_apply {m k : ℕ} (S : RowBatch m k) :
    rowBatchEquiv m k S = ⟨S.rows, S.card_eq⟩ := by rfl

@[simp]
theorem rowBatchEquiv_symm_apply {m k : ℕ} (S : {S : Finset (Fin m) // S.card = k}) :
    (rowBatchEquiv m k).symm S = ⟨S.1, S.2⟩ := by rfl

instance instDecidableEqRowBatch (m k : ℕ) : DecidableEq (RowBatch m k) :=
  fun a b ↦ decidable_of_iff (a.rows = b.rows) RowBatch.ext_iff.symm

/-- Equivalence between `RowBatch m k` and `(Finset.univ : Finset (Fin m)).powersetCard k`. -/
def rowBatchPowersetEquiv (m k : ℕ) :
    RowBatch m k ≃ ((Finset.univ : Finset (Fin m)).powersetCard k) where
  toFun S := ⟨S.rows, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.card_eq⟩⟩
  invFun S := ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
  left_inv S := by cases S; rfl
  right_inv S := by ext; rfl

instance instFintypeRowBatch (m k : ℕ) : Fintype (RowBatch m k) :=
  Fintype.ofEquiv ((Finset.univ : Finset (Fin m)).powersetCard k) (rowBatchPowersetEquiv m k).symm

/-- The number of `k`-row mini-batches from `m` rows is `m.choose k`. -/
@[simp]
theorem card_rowBatch (m k : ℕ) : Fintype.card (RowBatch m k) = m.choose k := by
  rw [Fintype.card_congr (rowBatchPowersetEquiv m k), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_fin]

/-- A `k`-row mini-batch from `m` rows exists if and only if `k ≤ m`. -/
@[simp]
theorem nonempty_rowBatch_iff {m k : ℕ} : Nonempty (RowBatch m k) ↔ k ≤ m := by
  constructor
  · rintro ⟨S⟩
    calc k = S.rows.card := S.card_eq.symm
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ S.rows
      _ = m := Finset.card_fin m
  · intro hkm
    have hcard : k ≤ (Finset.univ : Finset (Fin m)).card := by simpa using hkm
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨⟨s, hs⟩⟩

instance instMeasurableSpaceRowBatch (m k : ℕ) : MeasurableSpace (RowBatch m k) := ⊤

instance instDiscreteMeasurableSpaceRowBatch (m k : ℕ) :
    DiscreteMeasurableSpace (RowBatch m k) := ⟨fun _ ↦ trivial⟩

/-- Strict-monotone order embedding `Fin k ↪ Fin m` enumerating the rows of `S`. -/
def batchEmb {m k : ℕ} (S : RowBatch m k) : Fin k ↪ Fin m :=
  (S.rows.orderEmbOfFin S.card_eq).toEmbedding

/-- Definitional expansion of `batchEmb`. -/
theorem batchEmb_def {m k : ℕ} (S : RowBatch m k) :
    batchEmb S = (S.rows.orderEmbOfFin S.card_eq).toEmbedding := by rfl

@[simp]
theorem batchEmb_apply {m k : ℕ} (S : RowBatch m k) (i : Fin k) :
    batchEmb S i = S.rows.orderEmbOfFin S.card_eq i := by rfl

/-- Every index in `batchEmb S` belongs to `S.rows`. -/
theorem batchEmb_mem_rows {m k : ℕ} (S : RowBatch m k) (i : Fin k) :
    batchEmb S i ∈ S.rows :=
  Finset.orderEmbOfFin_mem S.rows S.card_eq i

/-- The `k × m` row-selection matrix `I_S` associated with a mini-batch `S`. -/
def batchSelect {m k : ℕ} (S : RowBatch m k) : Matrix (Fin k) (Fin m) ℝ :=
  Matrix.rowSelect (batchEmb S)

/-- Definitional expansion of `batchSelect`. -/
theorem batchSelect_def {m k : ℕ} (S : RowBatch m k) :
    batchSelect S = Matrix.rowSelect (batchEmb S) := by rfl

@[simp]
theorem batchSelect_apply {m k : ℕ} (S : RowBatch m k) (i : Fin k) (j : Fin m) :
    batchSelect S i j = if batchEmb S i = j then 1 else 0 := by rfl

/-- Row-orthonormality `I_S I_Sᵀ = I` of the row-selection matrix. -/
@[simp]
theorem batchSelect_mul_transpose_self {m k : ℕ} (S : RowBatch m k) :
    batchSelect S * (batchSelect S)ᵀ = 1 :=
  Matrix.rowSelect_mul_transpose_self (batchEmb S)

/-- Subsampled `k × n` matrix `J_S = I_S J`. -/
def subMat {m n k : ℕ} (S : RowBatch m k) (J : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin k) (Fin n) ℝ :=
  batchSelect S * J

/-- Definitional expansion of `subMat`. -/
theorem subMat_def {m n k : ℕ} (S : RowBatch m k) (J : Matrix (Fin m) (Fin n) ℝ) :
    subMat S J = batchSelect S * J := by rfl

@[simp]
theorem subMat_apply {m n k : ℕ} (S : RowBatch m k) (J : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin k) (j : Fin n) :
    subMat S J i j = J (batchEmb S i) j :=
  Matrix.rowSelect_mul_apply (batchEmb S) J i j

/-- The Gram matrix `J_S J_Sᵀ` equals the principal submatrix `(J Jᵀ)_{S,S}`. -/
theorem subMat_mul_transpose_eq_submatrix {m n k : ℕ} (S : RowBatch m k)
    (J : Matrix (Fin m) (Fin n) ℝ) :
    subMat S J * (subMat S J)ᵀ = (J * Jᵀ).submatrix (batchEmb S) (batchEmb S) := by
  rw [subMat_def, Matrix.transpose_mul, Matrix.submatrix_eq_rowSelect_mul_mul_transpose,
    ← batchSelect_def]
  simp only [Matrix.mul_assoc]

/-- Subsampled Euclidean vector `r_S = I_S r`. -/
noncomputable def subVec {m k : ℕ} (S : RowBatch m k) (r : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin k) :=
  (batchSelect S).toEuclideanLin r

/-- Definitional expansion of `subVec`. -/
theorem subVec_def {m k : ℕ} (S : RowBatch m k) (r : EuclideanSpace ℝ (Fin m)) :
    subVec S r = (batchSelect S).toEuclideanLin r := by rfl

@[simp]
theorem subVec_apply {m k : ℕ} (S : RowBatch m k) (r : EuclideanSpace ℝ (Fin m)) (i : Fin k) :
    (subVec S r).ofLp i = r.ofLp (batchEmb S i) := by
  change ((batchSelect S) *ᵥ r.ofLp) i = r.ofLp (batchEmb S i)
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (batchEmb S i)]
  · rw [batchSelect_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]
  · intro j _ hj
    rw [batchSelect_apply]
    split_ifs with h
    · exact absurd h.symm hj
    · exact zero_mul _
  · simp

@[simp]
theorem subVec_zero {m k : ℕ} (S : RowBatch m k) : subVec S 0 = 0 :=
  map_zero _

@[simp]
theorem subVec_add {m k : ℕ} (S : RowBatch m k) (x y : EuclideanSpace ℝ (Fin m)) :
    subVec S (x + y) = subVec S x + subVec S y :=
  map_add _ x y

@[simp]
theorem subVec_sub {m k : ℕ} (S : RowBatch m k) (x y : EuclideanSpace ℝ (Fin m)) :
    subVec S (x - y) = subVec S x - subVec S y :=
  map_sub _ x y

@[simp]
theorem subVec_smul {m k : ℕ} (S : RowBatch m k) (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    subVec S (c • x) = c • subVec S x :=
  map_smul _ c x

@[simp]
theorem subVec_toEuclideanLin {m n k : ℕ} (S : RowBatch m k) (J : Matrix (Fin m) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    subVec S (J.toEuclideanLin θ) = (subMat S J).toEuclideanLin θ := by
  rw [subVec_def, subMat_def, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Subsampling does not increase the squared Euclidean norm: `‖r_S‖² ≤ ‖r‖²`. -/
theorem norm_subVec_sq_le {m k : ℕ} (S : RowBatch m k) (r : EuclideanSpace ℝ (Fin m)) :
    ‖subVec S r‖ ^ 2 ≤ ‖r‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsum : (∑ i : Fin k, ‖(subVec S r).ofLp i‖ ^ 2) =
      ∑ j ∈ Finset.univ.map (batchEmb S), ‖r.ofLp j‖ ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [subVec_apply]
  rw [hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- The full mini-batch selecting all `m` rows of `Fin m`. -/
def fullRowBatch (m : ℕ) : RowBatch m m :=
  ⟨Finset.univ, Finset.card_fin m⟩

/-- Definitional expansion of `fullRowBatch`. -/
theorem fullRowBatch_def (m : ℕ) : fullRowBatch m = ⟨Finset.univ, Finset.card_fin m⟩ := by rfl

@[simp]
theorem fullRowBatch_rows (m : ℕ) : (fullRowBatch m).rows = Finset.univ := by rfl

/-- The full-batch row-selection matrix is the `m × m` identity matrix. -/
@[simp]
theorem batchSelect_fullRowBatch (m : ℕ) : batchSelect (fullRowBatch m) = 1 :=
  Matrix.rowSelect_orderEmbOfFin_univ (Finset.card_fin m)

@[simp]
theorem subMat_fullRowBatch {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    subMat (fullRowBatch m) J = J := by
  rw [subMat_def, batchSelect_fullRowBatch, Matrix.one_mul]

@[simp]
theorem subVec_fullRowBatch {m : ℕ} (r : EuclideanSpace ℝ (Fin m)) :
    subVec (fullRowBatch m) r = r := by
  rw [subVec_def, batchSelect_fullRowBatch, Matrix.toLpLin_one, LinearMap.id_apply]

/-- There is a unique `m`-row mini-batch from `m` rows, namely `fullRowBatch m`. -/
instance unique_rowBatch_self (m : ℕ) : Unique (RowBatch m m) where
  default := fullRowBatch m
  uniq S := by
    ext
    simp [Finset.eq_univ_of_card S.rows (S.card_eq.trans (Fintype.card_fin m).symm)]

/-! ### 2. Regularized Pseudoinverse, NGD, SNG, Sketch-and-Project, and Two-Mini-Batch Step -/

/-- Tikhonov-regularized pseudoinverse `A^{+(λ)} = Aᵀ (A Aᵀ + λ I)⁺`. -/
noncomputable def regPinv {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (lam : ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  Aᵀ * (A * Aᵀ + lam • 1).pinv

/-- Definitional expansion of `regPinv`. -/
theorem regPinv_def {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (lam : ℝ) :
    regPinv A lam = Aᵀ * (A * Aᵀ + lam • 1).pinv := by rfl

/-- Push-through identity `A^{+(λ)} = (Aᵀ A + λ I)⁺ Aᵀ` for `0 ≤ lam`. -/
theorem regPinv_eq_pinv_mul_transpose {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) :
    regPinv A lam = (Aᵀ * A + lam • 1).pinv * Aᵀ :=
  Matrix.transpose_mul_add_smul_pinv_eq_pinv_mul_transpose A hlam

/-- At `λ = 0`, the regularized pseudoinverse reduces to the Moore–Penrose pseudoinverse `A⁺`. -/
@[simp]
theorem regPinv_zero {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    regPinv A 0 = A.pinv := by
  rw [regPinv_eq_pinv_mul_transpose le_rfl, zero_smul, add_zero,
    Matrix.pinv_transpose_mul_self_mul_transpose]

/-- Tikhonov-regularized natural gradient subproblem objective
`‖J θ' - (J θ - η r)‖² + λ ‖θ' - θ‖²`. -/
noncomputable def ngdObj {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam η : ℝ) (θ θ' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖J.toEuclideanLin θ' - (J.toEuclideanLin θ - η • r)‖ ^ 2 + lam * ‖θ' - θ‖ ^ 2

/-- Definitional expansion of `ngdObj`. -/
theorem ngdObj_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (lam η : ℝ) (θ θ' : EuclideanSpace ℝ (Fin n)) :
    ngdObj J r lam η θ θ' =
      ‖J.toEuclideanLin θ' - (J.toEuclideanLin θ - η • r)‖ ^ 2 + lam * ‖θ' - θ‖ ^ 2 := by rfl

/-- Direct natural gradient descent update `θ - η (Jᵀ J + λ I)⁺ Jᵀ r`. -/
noncomputable def ngdStep {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam η : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  θ - η • ((Jᵀ * J + lam • 1).pinv * Jᵀ).toEuclideanLin r

/-- Definitional expansion of `ngdStep`. -/
theorem ngdStep_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (lam η : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    ngdStep J r lam η θ = θ - η • ((Jᵀ * J + lam • 1).pinv * Jᵀ).toEuclideanLin r := by rfl

@[simp]
theorem ngdStep_zero_eta {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    ngdStep J r lam 0 θ = θ := by
  simp [ngdStep_def]

/-- Adjointness of `Matrix.toEuclideanLin` with respect to transposition over `ℝ`. -/
theorem inner_toEuclideanLin_transpose_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  have hadj : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
  rw [← hadj, LinearMap.adjoint_inner_left]

private lemma normal_eq_transpose_mul_add_smul {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (Jᵀ * J + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      (Jᵀ * J + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).pinv * Jᵀ = Jᵀ := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp only [zero_smul, add_zero]
    exact Matrix.transpose_mul_self_mul_pinv_mul_transpose J
  · let N : Matrix (Fin n) (Fin n) ℝ := Jᵀ * J + lam • 1
    have hJtJ : (Jᵀ * J).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self J
    have hN_pd : N.PosDef := (Matrix.PosDef.one.smul hpos).posSemidef_add hJtJ
    have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN_pd.isUnit
    change N * N.pinv * Jᵀ = Jᵀ
    rw [Matrix.IsUnit.pinv_eq_inv hN_pd.isUnit, Matrix.mul_nonsing_inv N hN_det, Matrix.one_mul]

/-- Exact quadratic expansion of `ngdObj` around `ngdStep` for `0 ≤ lam`. -/
theorem ngdObj_eq_add_sq {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam) (η : ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin n)) :
    ngdObj J r lam η θ θ' =
      ngdObj J r lam η θ (ngdStep J r lam η θ) +
        ‖J.toEuclideanLin (θ' - ngdStep J r lam η θ)‖ ^ 2 +
        lam * ‖θ' - ngdStep J r lam η θ‖ ^ 2 := by
  let θs := ngdStep J r lam η θ
  let δs := θs - θ
  let w := θ' - θs
  have hsplit_θ : θ' - θ = δs + w := by simp [δs, w]
  have hres_s : J.toEuclideanLin θs - (J.toEuclideanLin θ - η • r) =
      J.toEuclideanLin δs + η • r := by
    simp only [δs, map_sub]
    abel
  have hres : J.toEuclideanLin θ' - (J.toEuclideanLin θ - η • r) =
      (J.toEuclideanLin δs + η • r) + J.toEuclideanLin w := by
    have h1 : θ' = θ + δs + w := by simp [δs, w]
    rw [h1, map_add, map_add]
    abel
  have hδs : δs = -(η • ((Jᵀ * J + lam • 1).pinv * Jᵀ).toEuclideanLin r) := by
    simp [δs, θs, ngdStep_def, sub_eq_add_neg]
  have hnorm_eq : (Jᵀ * J + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin δs +
      η • Jᵀ.toEuclideanLin r = 0 := by
    rw [hδs, map_neg, map_smul, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      ← Matrix.mul_assoc, normal_eq_transpose_mul_add_smul J hlam, neg_add_cancel]
  have hcross : ⟪J.toEuclideanLin δs + η • r, J.toEuclideanLin w⟫_ℝ + lam * ⟪δs, w⟫_ℝ = 0 := by
    calc ⟪J.toEuclideanLin δs + η • r, J.toEuclideanLin w⟫_ℝ + lam * ⟪δs, w⟫_ℝ
        = ⟪Jᵀ.toEuclideanLin (J.toEuclideanLin δs + η • r), w⟫_ℝ + ⟪lam • δs, w⟫_ℝ := by
          rw [inner_toEuclideanLin_transpose_left, real_inner_smul_left]
      _ = ⟪(Jᵀ * J + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin δs +
            η • Jᵀ.toEuclideanLin r, w⟫_ℝ := by
          rw [← inner_add_left]
          congr 1
          rw [map_add, map_smul, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, map_add,
            LinearMap.add_apply, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one,
            LinearMap.id_apply]
          abel
      _ = 0 := by rw [hnorm_eq, inner_zero_left]
  rw [ngdObj_def, ngdObj_def]
  change ‖J.toEuclideanLin θ' - (J.toEuclideanLin θ - η • r)‖ ^ 2 + lam * ‖θ' - θ‖ ^ 2 =
    (‖J.toEuclideanLin θs - (J.toEuclideanLin θ - η • r)‖ ^ 2 + lam * ‖δs‖ ^ 2) +
      ‖J.toEuclideanLin w‖ ^ 2 + lam * ‖w‖ ^ 2
  rw [hres, hres_s, hsplit_θ, norm_add_sq_real (J.toEuclideanLin δs + η • r),
    norm_add_sq_real δs]
  linear_combination 2 * hcross

/-- Variational optimality (`\label{eq:ngd}` = `\label{eq:ngd_direct}`): for `0 ≤ lam`,
`ngdStep J r lam η θ` minimizes `ngdObj J r lam η θ`. -/
theorem isLeast_ngdObj_ngdStep {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    IsLeast (Set.range (ngdObj J r lam η θ)) (ngdObj J r lam η θ (ngdStep J r lam η θ)) := by
  refine ⟨⟨ngdStep J r lam η θ, rfl⟩, ?_⟩
  rintro _ ⟨θ', rfl⟩
  rw [ngdObj_eq_add_sq J r hlam η θ θ']
  have h1 : 0 ≤ ‖J.toEuclideanLin (θ' - ngdStep J r lam η θ)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ lam * ‖θ' - ngdStep J r lam η θ‖ ^ 2 := mul_nonneg hlam (sq_nonneg _)
  linarith

/-- Subsampled natural gradient (SNG) update `θ - η J_S^{+(λ)} r_S`. -/
noncomputable def sngStep {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam η : ℝ) (S : RowBatch m k)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  θ - η • (regPinv (subMat S J) lam).toEuclideanLin (subVec S r)

/-- Definitional expansion of `sngStep`. -/
theorem sngStep_def {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (lam η : ℝ) (S : RowBatch m k) (θ : EuclideanSpace ℝ (Fin n)) :
    sngStep J r lam η S θ = θ - η • (regPinv (subMat S J) lam).toEuclideanLin (subVec S r) := by
  rfl

@[simp]
theorem sngStep_zero_eta {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (S : RowBatch m k)
    (θ : EuclideanSpace ℝ (Fin n)) :
    sngStep J r lam 0 S θ = θ := by
  simp [sngStep_def]

/-- Push-through equivalence between `sngStep` and `ngdStep` on `(subMat S J, subVec S r)` for
`0 ≤ lam`. -/
theorem sngStep_eq_ngdStep {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam) (η : ℝ) (S : RowBatch m k)
    (θ : EuclideanSpace ℝ (Fin n)) :
    sngStep J r lam η S θ = ngdStep (subMat S J) (subVec S r) lam η θ := by
  rw [sngStep_def, ngdStep_def, regPinv_eq_pinv_mul_transpose hlam]

/-- Variational optimality of the SNG step on the subsampled least-squares objective for
`0 ≤ lam`. -/
theorem isLeast_sngObj_sngStep {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam) (η : ℝ) (S : RowBatch m k)
    (θ : EuclideanSpace ℝ (Fin n)) :
    IsLeast (Set.range (ngdObj (subMat S J) (subVec S r) lam η θ))
      (ngdObj (subMat S J) (subVec S r) lam η θ (sngStep J r lam η S θ)) := by
  rw [sngStep_eq_ngdStep J r hlam η S θ]
  exact isLeast_ngdObj_ngdStep (subMat S J) (subVec S r) hlam η θ

/-- Standard sketch-and-project update `θ + (Ω J)⁺ (Ω b - Ω J θ)` for `J θ = b`. -/
noncomputable def sketchProjStep {m n k : ℕ} (Ω : Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  θ + (Ω * J).pinv.toEuclideanLin (Ω.toEuclideanLin b - (Ω * J).toEuclideanLin θ)

/-- Definitional expansion of `sketchProjStep`. -/
theorem sketchProjStep_def {m n k : ℕ} (Ω : Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) :
    sketchProjStep Ω J b θ =
      θ + (Ω * J).pinv.toEuclideanLin (Ω.toEuclideanLin b - (Ω * J).toEuclideanLin θ) := by rfl

/-- Regularized randomized block Kaczmarz update `θ + J_S^{+(λ)} (b_S - J_S θ)`. -/
noncomputable def regBlockKaczmarzStep {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (S : RowBatch m k)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  θ + (regPinv (subMat S J) lam).toEuclideanLin (subVec S b - (subMat S J).toEuclideanLin θ)

/-- Definitional expansion of `regBlockKaczmarzStep`. -/
theorem regBlockKaczmarzStep_def {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (S : RowBatch m k)
    (θ : EuclideanSpace ℝ (Fin n)) :
    regBlockKaczmarzStep J b lam S θ =
      θ + (regPinv (subMat S J) lam).toEuclideanLin
        (subVec S b - (subMat S J).toEuclideanLin θ) := by rfl

/-- At `λ = 0`, regularized block Kaczmarz specializes to sketch-and-project with `Ω = I_S`. -/
theorem regBlockKaczmarzStep_zero_eq_sketchProjStep {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (S : RowBatch m k) (θ : EuclideanSpace ℝ (Fin n)) :
    regBlockKaczmarzStep J b 0 S θ = sketchProjStep (batchSelect S) J b θ := by
  simp [regBlockKaczmarzStep_def, sketchProjStep_def, subMat_def, subVec_def]

/-- Applying regularized block Kaczmarz to the natural gradient subproblem `J θ' = J θ - η r`
recovers the SNG iteration `sngStep`. -/
theorem sngStep_eq_regBlockKaczmarzStep {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam η : ℝ) (S : RowBatch m k)
    (θ : EuclideanSpace ℝ (Fin n)) :
    regBlockKaczmarzStep J (J.toEuclideanLin θ - η • r) lam S θ = sngStep J r lam η S θ := by
  rw [regBlockKaczmarzStep_def, sngStep_def, subVec_sub, subVec_toEuclideanLin, subVec_smul,
    sub_sub_cancel_left, map_neg, map_smul, ← sub_eq_add_neg]

/-- Decoupled two-mini-batch natural gradient proxy `θ - η (J_{S'}ᵀ J_{S'} + λ I)⁺ J_Sᵀ r_S`. -/
noncomputable def twoBatchStep {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam η : ℝ) (S S' : RowBatch m k)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  θ - η • ((subMat S' J)ᵀ * subMat S' J + lam • 1).pinv.toEuclideanLin
    ((subMat S J)ᵀ.toEuclideanLin (subVec S r))

/-- Definitional expansion of `twoBatchStep`. -/
theorem twoBatchStep_def {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam η : ℝ) (S S' : RowBatch m k)
    (θ : EuclideanSpace ℝ (Fin n)) :
    twoBatchStep J r lam η S S' θ =
      θ - η • ((subMat S' J)ᵀ * subMat S' J + lam • 1).pinv.toEuclideanLin
        ((subMat S J)ᵀ.toEuclideanLin (subVec S r)) := by rfl

/-- When `S = S'` and `0 ≤ lam`, the two-mini-batch step coincides with the single-batch SNG
step by the Tikhonov push-through identity. -/
theorem twoBatchStep_same_eq_sngStep {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam) (η : ℝ) (S : RowBatch m k)
    (θ : EuclideanSpace ℝ (Fin n)) :
    twoBatchStep J r lam η S S θ = sngStep J r lam η S θ := by
  rw [twoBatchStep_def, sngStep_def, regPinv_eq_pinv_mul_transpose hlam, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply]

/-! ### 3. Moments, Sketch Rate, and Preconditioner -/

/-- Bochner expectation over any `PMF (RowBatch m k)` reduces to the finite sum over all
mini-batches `S : RowBatch m k`. -/
theorem integral_rowBatch_eq_sum {m k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : PMF (RowBatch m k)) (f : RowBatch m k → E) :
    ∫ S, f S ∂μ.toMeasure = ∑ S : RowBatch m k, (μ S).toReal • f S := by
  have hfin : μ.support.Finite := Set.toFinite μ.support
  rw [μ.integral_toMeasure_eq_sum_of_support_finite hfin f]
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
  have hzero : μ S = 0 := (μ.apply_eq_zero_iff S).mpr fun hm ↦ hS (hfin.mem_toFinset.mpr hm)
  simp [hzero]

/-- Positive semidefiniteness is preserved by taking the Moore–Penrose pseudoinverse. -/
theorem posSemidef_pinv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    M.pinv.PosSemidef := by
  have hpinvH : M.pinvᴴ = M.pinv := by
    rw [← Matrix.pinv_conjTranspose, hM.isHermitian.eq]
  have hfac : M.pinv = M.pinv * M * M.pinvᴴ := by
    rw [hpinvH, Matrix.pinv_mul_self_mul_pinv]
  rw [hfac]
  exact hM.mul_mul_conjTranspose_same M.pinv

private lemma posSemidef_sum_smul {ι : Type*} {n : ℕ} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (M : ι → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i ∈ s, (M i).PosSemidef) :
    (∑ i ∈ s, w i • M i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hM a (Finset.mem_insert_self a t)).smul (hw a (Finset.mem_insert_self a t))).add
      (ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hM i (Finset.mem_insert_of_mem hi)))

/-- Regularized row-space projector `P(S) = J_S^{+(λ)} J_S`. -/
noncomputable def regProj {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (S : RowBatch m k) : Matrix (Fin n) (Fin n) ℝ :=
  regPinv (subMat S J) lam * subMat S J

/-- Definitional expansion of `regProj`. -/
theorem regProj_def {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (S : RowBatch m k) :
    regProj J lam S = regPinv (subMat S J) lam * subMat S J := by rfl

/-- Positive semidefiniteness `0 ≼ P(S)` for `0 ≤ lam`. -/
theorem posSemidef_regProj {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (S : RowBatch m k) :
    (regProj J lam S).PosSemidef :=
  Matrix.posSemidef_transpose_mul_add_smul_pinv_mul (subMat S J) hlam

/-- Loewner contraction `P(S) ≼ I` (stated as `(1 - P(S)).PosSemidef`) for `0 ≤ lam`. -/
theorem posSemidef_one_sub_regProj {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (S : RowBatch m k) :
    (1 - regProj J lam S).PosSemidef :=
  Matrix.posSemidef_one_sub_transpose_mul_add_smul_pinv_mul (subMat S J) hlam

/-- Expected regularized projector `P̄ = E_{S ∼ μ}[P(S)]`. -/
noncomputable def expectedProj {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ S, regProj J lam S ∂μ.toMeasure

/-- Definitional expansion of `expectedProj`. -/
theorem expectedProj_def {m n k : ℕ} (μ : PMF (RowBatch m k)) (J : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) :
    expectedProj μ J lam = ∫ S, regProj J lam S ∂μ.toMeasure := by rfl

/-- Finite-sum representation of `expectedProj`. -/
theorem expectedProj_eq_sum {m n k : ℕ} (μ : PMF (RowBatch m k)) (J : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) :
    expectedProj μ J lam = ∑ S : RowBatch m k, (μ S).toReal • regProj J lam S :=
  integral_rowBatch_eq_sum μ (regProj J lam)

/-- Positive semidefiniteness of `expectedProj` for `0 ≤ lam`. -/
theorem posSemidef_expectedProj {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (expectedProj μ J lam).PosSemidef := by
  rw [expectedProj_eq_sum]
  exact posSemidef_sum_smul Finset.univ (fun S ↦ (μ S).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)
    (regProj J lam) (fun S _ ↦ posSemidef_regProj J hlam S)

/-- Sketch-and-project convergence rate `α = λ_min⁺(P̄)` (smallest positive singular value of the
symmetric positive-semidefinite matrix `P̄`, which equals its smallest positive eigenvalue). -/
noncomputable def sketchRate {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) : ℝ :=
  (expectedProj μ J lam).minPosSingularValue

/-- Definitional expansion of `sketchRate`. -/
theorem sketchRate_def {m n k : ℕ} (μ : PMF (RowBatch m k)) (J : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) :
    sketchRate μ J lam = (expectedProj μ J lam).minPosSingularValue := by rfl

/-- The sketch-and-project rate `sketchRate` is nonnegative. -/
theorem sketchRate_nonneg {m n k : ℕ} (μ : PMF (RowBatch m k)) (J : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) :
    0 ≤ sketchRate μ J lam :=
  (expectedProj μ J lam).minPosSingularValue_nonneg

/-- Expected sample-space weight matrix `W̄ = E_{S ∼ μ}[I_Sᵀ (J_S J_Sᵀ + λ I)⁺ I_S]`. -/
noncomputable def expectedWeight {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∫ S, (batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + lam • 1).pinv * batchSelect S ∂μ.toMeasure

/-- Definitional expansion of `expectedWeight`. -/
theorem expectedWeight_def {m n k : ℕ} (μ : PMF (RowBatch m k)) (J : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) :
    expectedWeight μ J lam =
      ∫ S, (batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + lam • 1).pinv * batchSelect S
        ∂μ.toMeasure := by rfl

/-- Finite-sum representation of `expectedWeight`. -/
theorem expectedWeight_eq_sum {m n k : ℕ} (μ : PMF (RowBatch m k)) (J : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) :
    expectedWeight μ J lam =
      ∑ S : RowBatch m k, (μ S).toReal •
        ((batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + lam • 1).pinv * batchSelect S) :=
  integral_rowBatch_eq_sum μ _

private lemma posSemidef_subMat_mul_transpose_add_smul {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (S : RowBatch m k) :
    (subMat S J * (subMat S J)ᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef := by
  have h1 : (subMat S J * (subMat S J)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self (subMat S J)ᵀ
  exact h1.add (Matrix.PosSemidef.one.smul hlam)

/-- Positive semidefiniteness of `expectedWeight` for `0 ≤ lam`. -/
theorem posSemidef_expectedWeight {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (expectedWeight μ J lam).PosSemidef := by
  rw [expectedWeight_eq_sum]
  refine posSemidef_sum_smul Finset.univ (fun S ↦ (μ S).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)
    _ fun S _ ↦ ?_
  have hpinv := posSemidef_pinv (posSemidef_subMat_mul_transpose_add_smul J hlam S)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hpinv.mul_mul_conjTranspose_same (batchSelect S)ᵀ

/-- Factorization `P̄ = Jᵀ W̄ J` relating `expectedProj` and `expectedWeight`. -/
theorem expectedProj_eq_transpose_mul_expectedWeight_mul {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    expectedProj μ J lam = Jᵀ * expectedWeight μ J lam * J := by
  rw [expectedProj_eq_sum, expectedWeight_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [regProj_def, regPinv_def, subMat_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Expectation of the SNG search direction: `E_{S ∼ μ}[J_S^{+(λ)} r_S] = Jᵀ W̄ r`. -/
theorem integral_regPinv_subVec_eq {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    ∫ S, (regPinv (subMat S J) lam).toEuclideanLin (subVec S r) ∂μ.toMeasure =
      (Jᵀ * expectedWeight μ J lam).toEuclideanLin r := by
  rw [integral_rowBatch_eq_sum, expectedWeight_eq_sum, Matrix.mul_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Matrix.mul_smul, map_smul, LinearMap.smul_apply]
  congr 1
  rw [subVec_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  congr 1
  simp only [regPinv_def, subMat_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Effective SNG preconditioner `W̃ = [(Jᵀ J)⁺]^{1/2} P̄ [(Jᵀ J)⁺]^{1/2}`. -/
noncomputable def sngPrecond {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.posSemidefRpow (1 / 2) (Jᵀ * J).pinv * expectedProj μ J lam *
    Matrix.posSemidefRpow (1 / 2) (Jᵀ * J).pinv

/-- Definitional expansion of `sngPrecond`. -/
theorem sngPrecond_def {m n k : ℕ} (μ : PMF (RowBatch m k)) (J : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) :
    sngPrecond μ J lam =
      Matrix.posSemidefRpow (1 / 2) (Jᵀ * J).pinv * expectedProj μ J lam *
        Matrix.posSemidefRpow (1 / 2) (Jᵀ * J).pinv := by rfl

/-- Positive semidefiniteness of `sngPrecond` for `0 ≤ lam`. -/
theorem posSemidef_sngPrecond {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (sngPrecond μ J lam).PosSemidef := by
  let R := Matrix.posSemidefRpow (1 / 2) (Jᵀ * J).pinv
  have hRH : Rᴴ = R := (Matrix.isHermitian_posSemidefRpow (1 / 2) (Jᵀ * J).pinv).eq
  change (R * expectedProj μ J lam * R).PosSemidef
  rw [← hRH]
  simpa only [hRH] using (posSemidef_expectedProj μ J hlam).mul_mul_conjTranspose_same R

/-- Expected second-moment matrix `E_{S ∼ μ}[I_Sᵀ (J_S^{+(λ)})ᵀ W̃⁺ J_S^{+(λ)} I_S]`. -/
noncomputable def secondMomentMat {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∫ S, (batchSelect S)ᵀ * (regPinv (subMat S J) lam)ᵀ * (sngPrecond μ J lam).pinv *
    regPinv (subMat S J) lam * batchSelect S ∂μ.toMeasure

/-- Definitional expansion of `secondMomentMat`. -/
theorem secondMomentMat_def {m n k : ℕ} (μ : PMF (RowBatch m k)) (J : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) :
    secondMomentMat μ J lam =
      ∫ S, (batchSelect S)ᵀ * (regPinv (subMat S J) lam)ᵀ * (sngPrecond μ J lam).pinv *
        regPinv (subMat S J) lam * batchSelect S ∂μ.toMeasure := by rfl

/-- Finite-sum representation of `secondMomentMat`. -/
theorem secondMomentMat_eq_sum {m n k : ℕ} (μ : PMF (RowBatch m k)) (J : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) :
    secondMomentMat μ J lam =
      ∑ S : RowBatch m k, (μ S).toReal •
        ((batchSelect S)ᵀ * (regPinv (subMat S J) lam)ᵀ * (sngPrecond μ J lam).pinv *
          regPinv (subMat S J) lam * batchSelect S) :=
  integral_rowBatch_eq_sum μ _

/-- Positive semidefiniteness of `secondMomentMat` for `0 ≤ lam`. -/
theorem posSemidef_secondMomentMat {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (secondMomentMat μ J lam).PosSemidef := by
  rw [secondMomentMat_eq_sum]
  refine posSemidef_sum_smul Finset.univ (fun S ↦ (μ S).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)
    _ fun S _ ↦ ?_
  have hW := posSemidef_pinv (posSemidef_sngPrecond μ J hlam)
  let B := regPinv (subMat S J) lam * batchSelect S
  have hBT : (batchSelect S)ᵀ * (regPinv (subMat S J) lam)ᵀ = Bᵀ := by
    simp [B, Matrix.transpose_mul]
  rw [hBT, Matrix.mul_assoc (Bᵀ * (sngPrecond μ J lam).pinv) (regPinv (subMat S J) lam)
    (batchSelect S)]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hW.mul_mul_conjTranspose_same Bᵀ

/-- Second-moment spectral norm constant `γ = ‖secondMomentMat μ J lam‖₂`. -/
noncomputable def secondMomentGamma {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) : ℝ :=
  ‖secondMomentMat μ J lam‖

/-- Definitional expansion of `secondMomentGamma`. -/
theorem secondMomentGamma_def {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    secondMomentGamma μ J lam = ‖secondMomentMat μ J lam‖ := by rfl

/-- Nonnegativity of `secondMomentGamma`. -/
theorem secondMomentGamma_nonneg {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    0 ≤ secondMomentGamma μ J lam :=
  norm_nonneg _

/-- Accelerated sketch-and-project second-moment constant
`β = ‖(P̄⁺)^{1/2} E[J_Sᵀ (J_S^{+(λ)})ᵀ P̄⁺ J_S^{+(λ)} J_S] (P̄⁺)^{1/2}‖₂`. -/
noncomputable def accelBeta {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) : ℝ :=
  ‖Matrix.posSemidefRpow (1 / 2) (expectedProj μ J lam).pinv *
    (∫ S, (subMat S J)ᵀ * (regPinv (subMat S J) lam)ᵀ * (expectedProj μ J lam).pinv *
      regPinv (subMat S J) lam * subMat S J ∂μ.toMeasure) *
    Matrix.posSemidefRpow (1 / 2) (expectedProj μ J lam).pinv‖

/-- Definitional expansion of `accelBeta`. -/
theorem accelBeta_def {m n k : ℕ} (μ : PMF (RowBatch m k)) (J : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) :
    accelBeta μ J lam =
      ‖Matrix.posSemidefRpow (1 / 2) (expectedProj μ J lam).pinv *
        (∫ S, (subMat S J)ᵀ * (regPinv (subMat S J) lam)ᵀ * (expectedProj μ J lam).pinv *
          regPinv (subMat S J) lam * subMat S J ∂μ.toMeasure) *
        Matrix.posSemidefRpow (1 / 2) (expectedProj μ J lam).pinv‖ := by rfl

/-- Nonnegativity of `accelBeta`. -/
theorem accelBeta_nonneg {m n k : ℕ} (μ : PMF (RowBatch m k)) (J : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) :
    0 ≤ accelBeta μ J lam :=
  norm_nonneg _

/-- Quadratic form `‖x‖_M² = ⟪x, M x⟫` inducing the squared matrix seminorm for `M ≽ 0`. -/
noncomputable def matSeminormSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, M.toEuclideanLin x⟫_ℝ

/-- Definitional expansion of `matSeminormSq`. -/
theorem matSeminormSq_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matSeminormSq M x = ⟪x, M.toEuclideanLin x⟫_ℝ := by rfl

@[simp]
theorem matSeminormSq_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matSeminormSq 1 x = ‖x‖ ^ 2 := by
  rw [matSeminormSq_def, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]

@[simp]
theorem matSeminormSq_zero_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matSeminormSq M 0 = 0 := by
  simp [matSeminormSq_def]

/-- Nonnegativity of `matSeminormSq M x` for positive-semidefinite `M`. -/
theorem matSeminormSq_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ matSeminormSq M x := by
  rw [matSeminormSq_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  change 0 ≤ x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)
  have h := hM.dotProduct_mulVec_nonneg x.ofLp
  rwa [star_trivial] at h

end Papers.arxiv_2508_21022
end
