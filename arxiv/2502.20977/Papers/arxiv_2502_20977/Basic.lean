module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Heikkilä, "MultiResolution Low-Rank
   Regularization of Dynamic Imaging Problems", arXiv:2502.20977 (v1),
   https://arxiv.org/abs/2502.20977, DOI: https://doi.org/10.1007/978-3-031-92366-1_6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Dynamic Image Sequences, Casorati Operator, Diagonal Operators, and GLR Functional

This module establishes the foundational Euclidean spaces and linear operators from Section 2 of
Tommi Heikkilä, *MultiResolution Low-Rank Regularization of Dynamic Imaging Problems*
(`arXiv:2502.20977v1`).

## Main declarations

* `Papers.arxiv_2502_20977.ImageFrame`, `Papers.arxiv_2502_20977.ImageSeq`: canonical
  Euclidean Hilbert spaces for `Nr × Nc` images and `T`-frame dynamic image sequences.
* `Papers.arxiv_2502_20977.blockDiagForward`,
  `Papers.arxiv_2502_20977.blockDiagForward_norm_sq`: stacked time-dependent forward operator
  and least-squares data-fidelity decomposition.
* `Papers.arxiv_2502_20977.colMajorEquiv`, `Papers.arxiv_2502_20977.casoratiOp`,
  `Papers.arxiv_2502_20977.casoratiInv`, `Papers.arxiv_2502_20977.casoratiEquiv`,
  `Papers.arxiv_2502_20977.inner_casoratiOp_eq`: column-major pixel flattening, the Casorati
  matrix operator `\mathcal{M}` and its inverse `\mathcal{M}^{-1}`, and the Frobenius inner product
  isometry identity.
* `Papers.arxiv_2502_20977.rectDiag`, `Papers.arxiv_2502_20977.hadamardMul`,
  `Papers.arxiv_2502_20977.diag_eq_hadamard_ones`,
  `Papers.arxiv_2502_20977.diagonal_eq_hadamard_ones`,
  `Papers.arxiv_2502_20977.inner_diag_eq_frobeniusBilin_diagonal`: rectangular and square
  diagonal extraction `\mathrm{diag}`, zero-padded extension, Hadamard product representations,
  and Frobenius adjointness with `\mathrm{diag}^*`.
* `Papers.arxiv_2502_20977.glrFunctional`: the global low-rank (GLR) regularization objective.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`lines 100–168`).
-/

public section

namespace Papers.arxiv_2502_20977

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Dynamic Image Sequences and Stacked Forward Operator -/

section ImageSequences

/-- Euclidean space `ℝ^{Nr × Nc}` representing a single `Nr × Nc` real image frame. -/
abbrev ImageFrame (Nr Nc : ℕ) : Type :=
  EuclideanSpace ℝ (Fin Nr × Fin Nc)

/-- Euclidean space `ℝ^{T × Nr × Nc}` representing a sequence `(f_t)_{t=1}^T` of `T` frames,
each of spatial dimensions `Nr × Nc`. -/
abbrev ImageSeq (T Nr Nc : ℕ) : Type :=
  EuclideanSpace ℝ (Fin T × Fin Nr × Fin Nc)

/-- Access pixel `(i, j)` at time frame `t` of an image sequence `f`. -/
def seqEntry {T Nr Nc : ℕ} (f : ImageSeq T Nr Nc) (t : Fin T) (i : Fin Nr) (j : Fin Nc) : ℝ :=
  WithLp.ofLp f (t, i, j)

/-- Definitional expansion of `seqEntry`. -/
theorem seqEntry_def {T Nr Nc : ℕ} (f : ImageSeq T Nr Nc) (t : Fin T) (i : Fin Nr) (j : Fin Nc) :
    seqEntry f t i j = WithLp.ofLp f (t, i, j) := by rfl

/-- Extract the `t`-th spatial frame `f_t ∈ ImageFrame Nr Nc` from a dynamic image sequence `f`. -/
def seqFrame {T Nr Nc : ℕ} (f : ImageSeq T Nr Nc) (t : Fin T) : ImageFrame Nr Nc :=
  WithLp.toLp 2 (fun p : Fin Nr × Fin Nc ↦ seqEntry f t p.1 p.2)

/-- Definitional expansion of `seqFrame`. -/
theorem seqFrame_def {T Nr Nc : ℕ} (f : ImageSeq T Nr Nc) (t : Fin T) :
    seqFrame f t = WithLp.toLp 2 (fun p : Fin Nr × Fin Nc ↦ seqEntry f t p.1 p.2) := by rfl

@[simp, grind =]
theorem seqFrame_apply {T Nr Nc : ℕ} (f : ImageSeq T Nr Nc) (t : Fin T) (p : Fin Nr × Fin Nc) :
    WithLp.ofLp (seqFrame f t) p = seqEntry f t p.1 p.2 := by rfl

/-- Assemble `T` individual image frames into a dynamic image sequence. -/
def ofFrames {T Nr Nc : ℕ} (frames : Fin T → ImageFrame Nr Nc) : ImageSeq T Nr Nc :=
  WithLp.toLp 2 (fun q : Fin T × Fin Nr × Fin Nc ↦ WithLp.ofLp (frames q.1) (q.2.1, q.2.2))

/-- Definitional expansion of `ofFrames`. -/
theorem ofFrames_def {T Nr Nc : ℕ} (frames : Fin T → ImageFrame Nr Nc) :
    ofFrames frames =
      WithLp.toLp 2 (fun q : Fin T × Fin Nr × Fin Nc ↦ WithLp.ofLp (frames q.1) (q.2.1, q.2.2)) :=
  by rfl

@[simp, grind =]
theorem seqEntry_ofFrames {T Nr Nc : ℕ} (frames : Fin T → ImageFrame Nr Nc)
    (t : Fin T) (i : Fin Nr) (j : Fin Nc) :
    seqEntry (ofFrames frames) t i j = WithLp.ofLp (frames t) (i, j) := by rfl

@[simp, grind =]
theorem seqFrame_ofFrames {T Nr Nc : ℕ} (frames : Fin T → ImageFrame Nr Nc) (t : Fin T) :
    seqFrame (ofFrames frames) t = frames t := by
  ext ⟨i, j⟩
  rfl

@[simp, grind =]
theorem ofFrames_seqFrame {T Nr Nc : ℕ} (f : ImageSeq T Nr Nc) :
    ofFrames (seqFrame f) = f := by
  ext ⟨t, i, j⟩
  rfl

/-- Inner product on `ImageSeq` decomposes as the sum of framewise Euclidean inner products. -/
theorem inner_imageSeq_eq_sum_frames {T Nr Nc : ℕ} (f g : ImageSeq T Nr Nc) :
    inner ℝ f g = ∑ t : Fin T, inner ℝ (seqFrame f t) (seqFrame g t) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ rfl

/-- Squared Euclidean norm on `ImageSeq` equals the sum of squared frame norms. -/
theorem norm_imageSeq_sq_eq_sum_frames {T Nr Nc : ℕ} (f : ImageSeq T Nr Nc) :
    ‖f‖ ^ 2 = ∑ t : Fin T, ‖seqFrame f t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_imageSeq_eq_sum_frames]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]

/-- Stacked measurement space `\bigoplus_{t=1}^T \mathbb{R}^{M_t}` for `T` time-step
measurements `m_t \in \mathbb{R}^{M_t}`. -/
abbrev MeasurementSeq {T : ℕ} (M : Fin T → ℕ) : Type :=
  EuclideanSpace ℝ (Σ t : Fin T, Fin (M t))

/-- Extract the `t`-th measurement vector `m_t ∈ EuclideanSpace ℝ (Fin (M t))`. -/
def measFrame {T : ℕ} {M : Fin T → ℕ} (m : MeasurementSeq M) (t : Fin T) :
    EuclideanSpace ℝ (Fin (M t)) :=
  WithLp.toLp 2 (fun k : Fin (M t) ↦ WithLp.ofLp m ⟨t, k⟩)

/-- Definitional expansion of `measFrame`. -/
theorem measFrame_def {T : ℕ} {M : Fin T → ℕ} (m : MeasurementSeq M) (t : Fin T) :
    measFrame m t = WithLp.toLp 2 (fun k : Fin (M t) ↦ WithLp.ofLp m ⟨t, k⟩) := by rfl

@[simp, grind =]
theorem measFrame_apply {T : ℕ} {M : Fin T → ℕ} (m : MeasurementSeq M) (t : Fin T)
    (k : Fin (M t)) :
    WithLp.ofLp (measFrame m t) k = WithLp.ofLp m ⟨t, k⟩ := by rfl

/-- Block-diagonal forward operator `\bm{\mathcal{A}} = \mathrm{diag}(\mathcal{A}_1, \dots,
\mathcal{A}_T)` applying `A t` independently at each time step `t`. -/
def blockDiagForward {T Nr Nc : ℕ} {M : Fin T → ℕ}
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t))) :
    ImageSeq T Nr Nc →ₗ[ℝ] MeasurementSeq M where
  toFun f := WithLp.toLp 2 (fun q : Σ t : Fin T, Fin (M t) ↦
    WithLp.ofLp (A q.1 (seqFrame f q.1)) q.2)
  map_add' f g := by
    ext ⟨t, k⟩
    have hf : seqFrame (f + g) t = seqFrame f t + seqFrame g t := by ext ⟨i, j⟩; rfl
    simp [hf, map_add]
  map_smul' c f := by
    ext ⟨t, k⟩
    have hf : seqFrame (c • f) t = c • seqFrame f t := by ext ⟨i, j⟩; rfl
    simp [hf, map_smul]

/-- Definitional expansion of `blockDiagForward`. -/
theorem blockDiagForward_def {T Nr Nc : ℕ} {M : Fin T → ℕ}
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t))) :
    ⇑(blockDiagForward A) =
      fun f ↦ WithLp.toLp 2 (fun q : Σ t : Fin T, Fin (M t) ↦
        WithLp.ofLp (A q.1 (seqFrame f q.1)) q.2) := by
  rfl

@[simp, grind =]
theorem blockDiagForward_apply {T Nr Nc : ℕ} {M : Fin T → ℕ}
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (f : ImageSeq T Nr Nc) (t : Fin T) (k : Fin (M t)) :
    WithLp.ofLp (blockDiagForward A f) ⟨t, k⟩ = WithLp.ofLp (A t (seqFrame f t)) k := by rfl

/-- Least-squares data-fidelity decomposition `‖\bm{\mathcal{A}}\bm{f} - \bm{m}‖_2^2 =
\sum_{t=1}^T ‖\mathcal{A}_t f_t - m_t‖_2^2`. -/
theorem blockDiagForward_norm_sq {T Nr Nc : ℕ} {M : Fin T → ℕ}
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (f : ImageSeq T Nr Nc) (m : MeasurementSeq M) :
    ‖blockDiagForward A f - m‖ ^ 2 = ∑ t : Fin T, ‖A t (seqFrame f t) - measFrame m t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

end ImageSequences

/-! ### 2. Column-Major Flattening and the Casorati Operator `\mathcal{M}` -/

section Casorati

/-- Column-major flattening equivalence `Fin Nr × Fin Nc ≃ Fin (Nr * Nc)` sending `(i, j)` to
`j * Nr + i`, matching the column-stacked image vector convention `f_t[1,1], f_t[2,1], ...,
f_t[Nr, Nc]`. -/
def colMajorEquiv (Nr Nc : ℕ) : Fin Nr × Fin Nc ≃ Fin (Nr * Nc) :=
  (Equiv.prodComm (Fin Nr) (Fin Nc)).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm Nc Nr)))

/-- Definitional expansion of `colMajorEquiv`. -/
theorem colMajorEquiv_def (Nr Nc : ℕ) :
    colMajorEquiv Nr Nc =
      (Equiv.prodComm (Fin Nr) (Fin Nc)).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm Nc Nr))) := by rfl

@[simp, grind =]
theorem colMajorEquiv_apply (Nr Nc : ℕ) (i : Fin Nr) (j : Fin Nc) :
    ((colMajorEquiv Nr Nc (i, j) : Fin (Nr * Nc)) : ℕ) = (j : ℕ) * Nr + (i : ℕ) := by
  simp [colMajorEquiv, Nat.add_comm, Nat.mul_comm]

/-- The Casorati operator `\mathcal{M} : ImageSeq T Nr Nc →ₗ[ℝ] Matrix (Fin (Nr * Nc)) (Fin T) ℝ`,
arranging each flattened frame `f_t` as the `t`-th column of an `N × T` matrix (`N = Nr * Nc`). -/
def casoratiOp (T Nr Nc : ℕ) : ImageSeq T Nr Nc →ₗ[ℝ] Matrix (Fin (Nr * Nc)) (Fin T) ℝ where
  toFun f := Matrix.of fun idx t ↦
    let p := (colMajorEquiv Nr Nc).symm idx
    seqEntry f t p.1 p.2
  map_add' f g := by ext idx t; rfl
  map_smul' c f := by ext idx t; rfl

/-- Definitional expansion of `casoratiOp`. -/
theorem casoratiOp_def (T Nr Nc : ℕ) :
    ⇑(casoratiOp T Nr Nc) = fun f ↦ Matrix.of fun idx t ↦
      let p := (colMajorEquiv Nr Nc).symm idx
      seqEntry f t p.1 p.2 := by rfl

@[simp, grind =]
theorem casoratiOp_apply {T Nr Nc : ℕ} (f : ImageSeq T Nr Nc)
    (idx : Fin (Nr * Nc)) (t : Fin T) :
    casoratiOp T Nr Nc f idx t =
      let p := (colMajorEquiv Nr Nc).symm idx
      seqEntry f t p.1 p.2 := by rfl

theorem casoratiOp_colMajor {T Nr Nc : ℕ} (f : ImageSeq T Nr Nc)
    (i : Fin Nr) (j : Fin Nc) (t : Fin T) :
    casoratiOp T Nr Nc f (colMajorEquiv Nr Nc (i, j)) t = seqEntry f t i j := by
  simp [casoratiOp_apply]

/-- The inverse Casorati operator `\mathcal{M}^{-1} : Matrix (Fin (Nr * Nc)) (Fin T) ℝ →ₗ[ℝ]
ImageSeq T Nr Nc`, reshaping the columns of an `N × T` Casorati matrix back into a `T`-frame
`Nr × Nc` image sequence. -/
def casoratiInv (T Nr Nc : ℕ) : Matrix (Fin (Nr * Nc)) (Fin T) ℝ →ₗ[ℝ] ImageSeq T Nr Nc where
  toFun F := WithLp.toLp 2 fun q : Fin T × Fin Nr × Fin Nc ↦
    F (colMajorEquiv Nr Nc (q.2.1, q.2.2)) q.1
  map_add' F G := by ext ⟨t, i, j⟩; rfl
  map_smul' c F := by ext ⟨t, i, j⟩; rfl

/-- Definitional expansion of `casoratiInv`. -/
theorem casoratiInv_def (T Nr Nc : ℕ) :
    ⇑(casoratiInv T Nr Nc) = fun F ↦ WithLp.toLp 2 fun q : Fin T × Fin Nr × Fin Nc ↦
      F (colMajorEquiv Nr Nc (q.2.1, q.2.2)) q.1 := by rfl

@[simp, grind =]
theorem seqEntry_casoratiInv {T Nr Nc : ℕ} (F : Matrix (Fin (Nr * Nc)) (Fin T) ℝ)
    (t : Fin T) (i : Fin Nr) (j : Fin Nc) :
    seqEntry (casoratiInv T Nr Nc F) t i j = F (colMajorEquiv Nr Nc (i, j)) t := by rfl

@[simp, grind =]
theorem casoratiInv_casoratiOp {T Nr Nc : ℕ} (f : ImageSeq T Nr Nc) :
    casoratiInv T Nr Nc (casoratiOp T Nr Nc f) = f := by
  ext ⟨t, i, j⟩
  simp [casoratiInv, casoratiOp, seqEntry]

@[simp, grind =]
theorem casoratiOp_casoratiInv {T Nr Nc : ℕ} (F : Matrix (Fin (Nr * Nc)) (Fin T) ℝ) :
    casoratiOp T Nr Nc (casoratiInv T Nr Nc F) = F := by
  ext idx t
  simp [casoratiOp_apply]

/-- Frobenius inner product identity:
`\langle \bm{f}, \bm{g} \rangle = \langle \mathcal{M}\bm{f}, \mathcal{M}\bm{g} \rangle_F`. -/
theorem inner_casoratiOp_eq {T Nr Nc : ℕ} (f g : ImageSeq T Nr Nc) :
    inner ℝ (casoratiOp T Nr Nc f) (casoratiOp T Nr Nc g) = inner ℝ f g := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← (colMajorEquiv Nr Nc).sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [casoratiOp_colMajor, seqEntry_def, star_trivial, mul_comm]

/-- Frobenius bilinear pairing identity
`\mathrm{frobeniusBilin}(\mathcal{M}\bm{f}, \mathcal{M}\bm{g}) = \langle \bm{f}, \bm{g} \rangle`. -/
theorem frobeniusBilin_casoratiOp_eq {T Nr Nc : ℕ} (f g : ImageSeq T Nr Nc) :
    Matrix.frobeniusBilin (Fin (Nr * Nc)) (Fin T) (casoratiOp T Nr Nc f) (casoratiOp T Nr Nc g) =
      inner ℝ f g := by
  rw [← inner_casoratiOp_eq, Matrix.frobenius_real_inner_eq_sum_mul]
  rfl

/-- The Casorati operator `\mathcal{M}` as a linear isometric equivalence onto
`Matrix (Fin (Nr * Nc)) (Fin T) ℝ` equipped with the Frobenius norm. -/
def casoratiEquiv (T Nr Nc : ℕ) : ImageSeq T Nr Nc ≃ₗᵢ[ℝ] Matrix (Fin (Nr * Nc)) (Fin T) ℝ where
  toLinearMap := casoratiOp T Nr Nc
  invFun := casoratiInv T Nr Nc
  left_inv := casoratiInv_casoratiOp
  right_inv := casoratiOp_casoratiInv
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    exact inner_casoratiOp_eq f f

/-- Definitional expansion of `casoratiEquiv`. -/
theorem casoratiEquiv_def (T Nr Nc : ℕ) :
    (casoratiEquiv T Nr Nc).toLinearMap = casoratiOp T Nr Nc := by rfl

@[simp, grind =]
theorem casoratiEquiv_apply {T Nr Nc : ℕ} (f : ImageSeq T Nr Nc) :
    casoratiEquiv T Nr Nc f = casoratiOp T Nr Nc f := by rfl

@[simp, grind =]
theorem casoratiEquiv_symm_apply {T Nr Nc : ℕ} (F : Matrix (Fin (Nr * Nc)) (Fin T) ℝ) :
    (casoratiEquiv T Nr Nc).symm F = casoratiInv T Nr Nc F := by rfl

end Casorati

/-! ### 3. Rectangular Diagonal Extraction, Hadamard Product, and Adjoint `\mathrm{diag}^*` -/

section DiagonalOperators

/-- Elementwise Hadamard product `(A \odot B)_{i, j} = A_{i, j} B_{i, j}` of two matrices. -/
def hadamardMul {m n : Type*} (A B : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ A i j * B i j

/-- Definitional expansion of `hadamardMul`. -/
theorem hadamardMul_def {m n : Type*} (A B : Matrix m n ℝ) :
    hadamardMul A B = Matrix.of fun i j ↦ A i j * B i j := by rfl

@[simp, grind =]
theorem hadamardMul_apply {m n : Type*} (A B : Matrix m n ℝ) (i : m) (j : n) :
    hadamardMul A B i j = A i j * B i j := by rfl

/-- Rectangular diagonal extraction operator
`\mathrm{diag} : \mathbb{R}^{m \times n} \to \mathbb{R}^m`, taking diagonal entries `M_{i, i}`
for `i < n` and zero-padding for `i ≥ n`. -/
def rectDiag {m n : ℕ} : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] (Fin m → ℝ) where
  toFun M i := if h : (i : ℕ) < n then M i ⟨i, h⟩ else 0
  map_add' M N := by
    ext i
    by_cases h : (i : ℕ) < n <;> simp [h]
  map_smul' c M := by
    ext i
    by_cases h : (i : ℕ) < n <;> simp [h]

/-- Definitional expansion of `rectDiag`. -/
theorem rectDiag_def {m n : ℕ} :
    ⇑(rectDiag (m := m) (n := n)) =
      fun (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) ↦
        if h : (i : ℕ) < n then M i ⟨i, h⟩ else 0 := by rfl

@[simp, grind =]
theorem rectDiag_apply_of_lt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (h : (i : ℕ) < n) :
    rectDiag M i = M i ⟨i, h⟩ := by
  simp [rectDiag, h]

@[simp, grind =]
theorem rectDiag_apply_of_ge {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (h : ¬ (i : ℕ) < n) :
    rectDiag M i = 0 := by
  simp [rectDiag, h]

/-- On square matrices `m = n = r`, `rectDiag` coincides with `Matrix.diag`. -/
@[simp, grind =]
theorem rectDiag_eq_diag {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    rectDiag M = Matrix.diag M := by
  ext i
  simp [rectDiag_apply_of_lt M i i.isLt]

/-- Hadamard-product representation `\mathrm{diag}(M) = (M \odot I)\mathbf{1}` for square
matrices. -/
theorem diag_eq_hadamard_ones {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    Matrix.diag M = (hadamardMul M (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ (fun _ ↦ 1) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Hadamard-product representation `\mathrm{diag}^*(y) = (y \mathbf{1}^T) \odot I` for
`Matrix.diagonal`. -/
theorem diagonal_eq_hadamard_ones {r : ℕ} (y : Fin r → ℝ) :
    Matrix.diagonal y =
      hadamardMul (Matrix.vecMulVec y (fun _ ↦ 1)) (1 : Matrix (Fin r) (Fin r) ℝ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal, Matrix.vecMulVec, h]

/-- Frobenius bilinear pairing
`\langle M, \mathrm{diag}^*(y) \rangle_F = \sum_i \mathrm{diag}(M)_i y_i`. -/
theorem frobeniusBilin_diagonal_right {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (y : Fin r → ℝ) :
    Matrix.frobeniusBilin (Fin r) (Fin r) M (Matrix.diagonal y) =
      ∑ i : Fin r, Matrix.diag M i * y i := by
  simp only [Matrix.frobeniusBilin_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.diag_apply]

/-- Euclidean inner product adjoint identity between `Matrix.diag` and `Matrix.diagonal`. -/
theorem inner_diag_eq_frobeniusBilin_diagonal {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℝ) (y : EuclideanSpace ℝ (Fin r)) :
    inner ℝ (WithLp.toLp 2 (Matrix.diag M)) y =
      Matrix.frobeniusBilin (Fin r) (Fin r) M (Matrix.diagonal (WithLp.ofLp y)) := by
  rw [frobeniusBilin_diagonal_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Left-inverse property `\mathrm{diag}(\mathrm{diag}^*(y)) = y`. -/
theorem diag_diagonal_eq {r : ℕ} (y : Fin r → ℝ) :
    Matrix.diag (Matrix.diagonal y) = y := by
  ext i
  simp

end DiagonalOperators

/-! ### 4. Global Low-Rank (GLR) Regularization Functional -/

section GLR

/-- Global Low-Rank (GLR) objective functional
`\mathrm{GLR}(\bm{f}) = \|\bm{\mathcal{A}}\bm{f} - \bm{m}\|_2^2 +
\lambda \|\mathcal{M}\bm{f}\|_*`. -/
noncomputable def glrFunctional {T Nr Nc : ℕ} {M : Fin T → ℕ}
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lam : ℝ) (f : ImageSeq T Nr Nc) : ℝ :=
  ‖blockDiagForward A f - m‖ ^ 2 + lam * Matrix.nuclearNorm (casoratiOp T Nr Nc f)

/-- Definitional expansion of `glrFunctional`. -/
theorem glrFunctional_def {T Nr Nc : ℕ} {M : Fin T → ℕ}
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lam : ℝ) (f : ImageSeq T Nr Nc) :
    glrFunctional A m lam f =
      ‖blockDiagForward A f - m‖ ^ 2 + lam * Matrix.nuclearNorm (casoratiOp T Nr Nc f) := by
  rfl

/-- Non-negativity of `glrFunctional` for `0 ≤ lam`. -/
theorem glrFunctional_nonneg {T Nr Nc : ℕ} {M : Fin T → ℕ}
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) {lam : ℝ} (hlam : 0 ≤ lam) (f : ImageSeq T Nr Nc) :
    0 ≤ glrFunctional A m lam f := by
  rw [glrFunctional_def]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hlam (Matrix.nuclearNorm_nonneg _))

end GLR

end Papers.arxiv_2502_20977
