module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Chen, Deliang Wei, Jiale Yao, Fang Li,
   "Tensor Completion via Monotone Inclusion: Generalized Low-Rank Priors Meet Deep Denoisers",
   arXiv:2510.12425 (v2), https://arxiv.org/abs/2510.12425v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic

/-!
# Tensor Spaces, Projections, Unfolding, and Mode Gradients

Core tensor space carriers and linear operators for `arXiv:2510.12425v2`: order-$N$ ($N \ge 3$)
real and complex Euclidean tensor spaces, face slices, face-wise matrix products, mode unfolding
and folding, circular difference matrices, mode-wise discrete gradients, observation mask
projections, and the data-consistency indicator function.

## Main declarations

* `TensorIdx`, `TensorSpace`, `ComplexTensorSpace`, `HigherMode`, `FaceIdx`, `tensorIdxEquiv`:
  canonical order-$N$ tensor index types and Frobenius Hilbert spaces `EuclideanSpace 𝕜`.
* `faceSlice`, `ofFaceSlices`, `facewiseProd`: face-slice extraction, reconstruction, and
  face-wise matrix multiplication ($\Delta$).
* `unfoldMode`, `foldMode`: mode-$d$ tensor unfolding and inverse folding.
* `diffVec`, `diffMatrix`, `modeGrad`, `modeGradAdj`, `norm_sq_modeGrad_le`: row-circulant
  circular difference matrices $\mathbf{D}_{n_d}$ and mode-$d$ gradients $\nabla_d$ satisfying
  $\|\nabla_d \mathcal{A}\|_F^2 \le 4 \|\mathcal{A}\|_F^2$.
* `maskProj`, `maskProjCompl`, `dataIndicator`: entrywise observation projection
  $\mathcal{P}_\Omega$, complementary projection $\mathcal{P}_{\Omega^\perp}$, and data
  consistency indicator $\delta_{\mathcal{Y},\Omega}$.
* `realToComplexTensor`: isometric embedding of real tensors into complex tensors.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.12425v2`):
* Section 1 (`main.tex` L88–94): `maskProj`, `maskProjCompl`.
* Table 1 (`main.tex` L138–210): `TensorSpace`, `ComplexTensorSpace`, `faceSlice`,
  `facewiseProd`, `unfoldMode`, `foldMode`, `diffMatrix`, `modeGrad`.
* Section 3 (`main.tex` L314–321): `dataIndicator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_12425

open scoped BigOperators Matrix RealInnerProductSpace

/-! ### 1. Tensor index types and Frobenius Hilbert spaces -/

/-- Multi-index type for an order-`N` tensor of shape `dims : Fin N → ℕ`. -/
abbrev TensorIdx {N : ℕ} (dims : Fin N → ℕ) := (d : Fin N) → Fin (dims d)

/-- Order-`N` real tensor space $\mathbb{V} = \mathbb{R}^{n_1 \times \cdots \times n_N}$
equipped with the Frobenius inner product and norm via `EuclideanSpace`. -/
abbrev TensorSpace {N : ℕ} (dims : Fin N → ℕ) := EuclideanSpace ℝ (TensorIdx dims)

/-- Order-`N` complex tensor space $\mathbb{C}^{n_1 \times \cdots \times n_N}$
equipped with the Hermitian Frobenius inner product and norm via `EuclideanSpace`. -/
abbrev ComplexTensorSpace {N : ℕ} (dims : Fin N → ℕ) := EuclideanSpace ℂ (TensorIdx dims)

/-- Modes from the third mode onwards ($3, \dots, N$ in 1-based indexing). -/
abbrev HigherMode (N : ℕ) := {d : Fin N // 2 ≤ d.1}

/-- Multi-index over modes $3, \dots, N$ indexing face slices of an order-`N` tensor. -/
abbrev FaceIdx {N : ℕ} (dims : Fin N → ℕ) := (d : HigherMode N) → Fin (dims d.1)

/-- Assemble a full multi-index from mode-1 index `i`, mode-2 index `j`, and face index `k`. -/
def mkTensorIdx {N : ℕ} {dims : Fin N → ℕ} (hN : 3 ≤ N)
    (i : Fin (dims ⟨0, by omega⟩)) (j : Fin (dims ⟨1, by omega⟩)) (k : FaceIdx dims) :
    TensorIdx dims := fun d ↦
  if h0 : d.1 = 0 then
    Fin.cast (congrArg dims (Fin.ext h0.symm)) i
  else if h1 : d.1 = 1 then
    Fin.cast (congrArg dims (Fin.ext h1.symm)) j
  else
    k ⟨d, by omega⟩

theorem mkTensorIdx_def {N : ℕ} {dims : Fin N → ℕ} (hN : 3 ≤ N)
    (i : Fin (dims ⟨0, by omega⟩)) (j : Fin (dims ⟨1, by omega⟩)) (k : FaceIdx dims) :
    mkTensorIdx hN i j k = fun d ↦
      if h0 : d.1 = 0 then Fin.cast (congrArg dims (Fin.ext h0.symm)) i
      else if h1 : d.1 = 1 then Fin.cast (congrArg dims (Fin.ext h1.symm)) j
      else k ⟨d, by omega⟩ := by rfl

@[simp]
theorem mkTensorIdx_zero {N : ℕ} {dims : Fin N → ℕ} (hN : 3 ≤ N)
    (i : Fin (dims ⟨0, by omega⟩)) (j : Fin (dims ⟨1, by omega⟩)) (k : FaceIdx dims) :
    mkTensorIdx hN i j k ⟨0, by omega⟩ = i := by
  simp [mkTensorIdx_def]

@[simp]
theorem mkTensorIdx_one {N : ℕ} {dims : Fin N → ℕ} (hN : 3 ≤ N)
    (i : Fin (dims ⟨0, by omega⟩)) (j : Fin (dims ⟨1, by omega⟩)) (k : FaceIdx dims) :
    mkTensorIdx hN i j k ⟨1, by omega⟩ = j := by
  simp [mkTensorIdx_def]

@[simp]
theorem mkTensorIdx_higher {N : ℕ} {dims : Fin N → ℕ} (hN : 3 ≤ N)
    (i : Fin (dims ⟨0, by omega⟩)) (j : Fin (dims ⟨1, by omega⟩)) (k : FaceIdx dims)
    (d : HigherMode N) :
    mkTensorIdx hN i j k d.1 = k d := by
  have h0 : d.1.1 ≠ 0 := by omega
  have h1 : d.1.1 ≠ 1 := by omega
  simp [mkTensorIdx_def, h0, h1]

/-- Equivalence splitting `TensorIdx dims` into `(mode-1, mode-2, face-index)` triples. -/
def tensorIdxEquiv {N : ℕ} {dims : Fin N → ℕ} (hN : 3 ≤ N) :
    (Fin (dims ⟨0, by omega⟩) × Fin (dims ⟨1, by omega⟩) × FaceIdx dims) ≃ TensorIdx dims where
  toFun p := mkTensorIdx hN p.1 p.2.1 p.2.2
  invFun idx := (idx ⟨0, by omega⟩, idx ⟨1, by omega⟩, fun d ↦ idx d.1)
  left_inv p := by
    rcases p with ⟨i, j, k⟩
    ext <;> simp
  right_inv idx := by
    funext d
    change mkTensorIdx hN (idx ⟨0, by omega⟩) (idx ⟨1, by omega⟩)
      (fun e : HigherMode N ↦ idx e.1) d = idx d
    by_cases h0 : d.1 = 0
    · rw [mkTensorIdx_def]
      simp only [h0, ↓reduceDIte]
      rcases d with ⟨dv, hdv⟩
      dsimp only at h0
      subst h0
      rfl
    · by_cases h1 : d.1 = 1
      · rw [mkTensorIdx_def]
        simp only [h1, ↓reduceDIte]
        rcases d with ⟨dv, hdv⟩
        dsimp only at h1
        subst h1
        rfl
      · have h2 : 2 ≤ d.1 := by omega
        exact mkTensorIdx_higher hN _ _ _ ⟨d, h2⟩

@[simp]
theorem tensorIdxEquiv_apply {N : ℕ} {dims : Fin N → ℕ} (hN : 3 ≤ N)
    (i : Fin (dims ⟨0, by omega⟩)) (j : Fin (dims ⟨1, by omega⟩)) (k : FaceIdx dims) :
    tensorIdxEquiv hN (i, j, k) = mkTensorIdx hN i j k := by rfl

@[simp]
theorem tensorIdxEquiv_symm_apply {N : ℕ} {dims : Fin N → ℕ} (hN : 3 ≤ N)
    (idx : TensorIdx dims) :
    (tensorIdxEquiv hN).symm idx =
      (idx ⟨0, by omega⟩, idx ⟨1, by omega⟩, fun d : HigherMode N ↦ idx d.1) := by rfl

/-! ### 2. Face slices and face-wise matrix product -/

/-- Extract the `k`-th face slice $\mathcal{A}^{(i_3 \dots i_N)}$ as an $n_1 \times n_2$ matrix. -/
def faceSlice {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (hN : 3 ≤ N)
    (A : TensorIdx dims → 𝕜) (k : FaceIdx dims) :
    Matrix (Fin (dims ⟨0, by omega⟩)) (Fin (dims ⟨1, by omega⟩)) 𝕜 :=
  Matrix.of fun i j ↦ A (mkTensorIdx hN i j k)

theorem faceSlice_def {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (hN : 3 ≤ N)
    (A : TensorIdx dims → 𝕜) (k : FaceIdx dims) :
    faceSlice hN A k = Matrix.of fun i j ↦ A (mkTensorIdx hN i j k) := by rfl

@[simp]
theorem faceSlice_apply {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (hN : 3 ≤ N)
    (A : TensorIdx dims → 𝕜) (k : FaceIdx dims)
    (i : Fin (dims ⟨0, by omega⟩)) (j : Fin (dims ⟨1, by omega⟩)) :
    faceSlice hN A k i j = A (mkTensorIdx hN i j k) := by rfl

@[simp]
theorem faceSlice_zero {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} [Zero 𝕜] (hN : 3 ≤ N)
    (k : FaceIdx dims) : faceSlice hN (0 : TensorIdx dims → 𝕜) k = 0 := by rfl

@[simp]
theorem faceSlice_add {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} [Add 𝕜] (hN : 3 ≤ N)
    (A B : TensorIdx dims → 𝕜) (k : FaceIdx dims) :
    faceSlice hN (A + B) k = faceSlice hN A k + faceSlice hN B k := by rfl

@[simp]
theorem faceSlice_sub {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} [Sub 𝕜] (hN : 3 ≤ N)
    (A B : TensorIdx dims → 𝕜) (k : FaceIdx dims) :
    faceSlice hN (A - B) k = faceSlice hN A k - faceSlice hN B k := by rfl

@[simp]
theorem faceSlice_neg {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} [Neg 𝕜] (hN : 3 ≤ N)
    (A : TensorIdx dims → 𝕜) (k : FaceIdx dims) :
    faceSlice hN (-A) k = -faceSlice hN A k := by rfl

@[simp]
theorem faceSlice_smul {N : ℕ} {dims : Fin N → ℕ} {R 𝕜 : Type*} [SMul R 𝕜] (hN : 3 ≤ N)
    (c : R) (A : TensorIdx dims → 𝕜) (k : FaceIdx dims) :
    faceSlice hN (c • A) k = c • faceSlice hN A k := by rfl

/-- Reconstruct a tensor from its family of $n_1 \times n_2$ face slices. -/
def ofFaceSlices {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (hN : 3 ≤ N)
    (S : FaceIdx dims → Matrix (Fin (dims ⟨0, by omega⟩)) (Fin (dims ⟨1, by omega⟩)) 𝕜) :
    TensorIdx dims → 𝕜 := fun idx ↦
  let p := (tensorIdxEquiv hN).symm idx
  S p.2.2 p.1 p.2.1

theorem ofFaceSlices_def {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (hN : 3 ≤ N)
    (S : FaceIdx dims → Matrix (Fin (dims ⟨0, by omega⟩)) (Fin (dims ⟨1, by omega⟩)) 𝕜) :
    ofFaceSlices hN S = fun idx ↦
      S (fun d : HigherMode N ↦ idx d.1) (idx ⟨0, by omega⟩) (idx ⟨1, by omega⟩) := by rfl

@[simp]
theorem ofFaceSlices_apply {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (hN : 3 ≤ N)
    (S : FaceIdx dims → Matrix (Fin (dims ⟨0, by omega⟩)) (Fin (dims ⟨1, by omega⟩)) 𝕜)
    (idx : TensorIdx dims) :
    ofFaceSlices hN S idx =
      S (fun d : HigherMode N ↦ idx d.1) (idx ⟨0, by omega⟩) (idx ⟨1, by omega⟩) := by rfl

@[simp]
theorem faceSlice_ofFaceSlices {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (hN : 3 ≤ N)
    (S : FaceIdx dims → Matrix (Fin (dims ⟨0, by omega⟩)) (Fin (dims ⟨1, by omega⟩)) 𝕜)
    (k : FaceIdx dims) :
    faceSlice hN (ofFaceSlices hN S) k = S k := by
  ext i j
  simp [faceSlice_apply, ofFaceSlices_apply]

@[simp]
theorem ofFaceSlices_faceSlice {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (hN : 3 ≤ N)
    (A : TensorIdx dims → 𝕜) :
    ofFaceSlices hN (faceSlice hN A) = A := by
  funext idx
  simp only [ofFaceSlices_apply, faceSlice_apply]
  exact congrArg A ((tensorIdxEquiv hN).apply_symm_apply idx)

/-- Extensionality of tensors via their face slices. -/
theorem eq_of_faceSlice_eq {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (hN : 3 ≤ N)
    {A B : TensorIdx dims → 𝕜} (h : ∀ k, faceSlice hN A k = faceSlice hN B k) : A = B := by
  rw [← ofFaceSlices_faceSlice hN A, ← ofFaceSlices_faceSlice hN B]
  congr 1; funext k; exact h k

/-- Replace the mode-1 and mode-2 dimensions of `dims` by `m₁` and `m₂`, preserving modes
$3, \dots, N$. -/
def replaceFrontDims {N : ℕ} (dims : Fin N → ℕ) (m₁ m₂ : ℕ) : Fin N → ℕ :=
  fun d ↦ if d.1 = 0 then m₁ else if d.1 = 1 then m₂ else dims d

theorem replaceFrontDims_def {N : ℕ} (dims : Fin N → ℕ) (m₁ m₂ : ℕ) (d : Fin N) :
    replaceFrontDims dims m₁ m₂ d =
      if d.1 = 0 then m₁ else if d.1 = 1 then m₂ else dims d := by rfl

@[simp]
theorem replaceFrontDims_zero {N : ℕ} (hN : 3 ≤ N) (dims : Fin N → ℕ) (m₁ m₂ : ℕ) :
    replaceFrontDims dims m₁ m₂ ⟨0, by omega⟩ = m₁ := by
  simp [replaceFrontDims_def]

@[simp]
theorem replaceFrontDims_one {N : ℕ} (hN : 3 ≤ N) (dims : Fin N → ℕ) (m₁ m₂ : ℕ) :
    replaceFrontDims dims m₁ m₂ ⟨1, by omega⟩ = m₂ := by
  simp [replaceFrontDims_def]

@[simp]
theorem replaceFrontDims_higher {N : ℕ} (dims : Fin N → ℕ) (m₁ m₂ : ℕ) (d : HigherMode N) :
    replaceFrontDims dims m₁ m₂ d.1 = dims d.1 := by
  have h0 : d.1.1 ≠ 0 := by omega
  have h1 : d.1.1 ≠ 1 := by omega
  simp [replaceFrontDims_def, h0, h1]

/-- Equivalence between `FaceIdx` of `replaceFrontDims` and `FaceIdx dims`. -/
def faceIdxReplaceEquiv {N : ℕ} (dims : Fin N → ℕ) (m₁ m₂ : ℕ) :
    FaceIdx (replaceFrontDims dims m₁ m₂) ≃ FaceIdx dims where
  toFun k d := Fin.cast (replaceFrontDims_higher dims m₁ m₂ d) (k d)
  invFun k d := Fin.cast (replaceFrontDims_higher dims m₁ m₂ d).symm (k d)
  left_inv k := by funext d; simp
  right_inv k := by funext d; simp

/-- Face-wise matrix product $\mathcal{A} \Delta \mathcal{B}$ of tensors sharing modes
$3, \dots, N$ with compatible front dimensions $(n_1, m)$ and $(m, n_2)$. -/
def facewiseProd {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} [Semiring 𝕜] (hN : 3 ≤ N)
    {n₁ m n₂ : ℕ}
    (A : TensorIdx (replaceFrontDims dims n₁ m) → 𝕜)
    (B : TensorIdx (replaceFrontDims dims m n₂) → 𝕜) :
    TensorIdx (replaceFrontDims dims n₁ n₂) → 𝕜 :=
  ofFaceSlices hN fun k ↦
    let kA := (faceIdxReplaceEquiv dims n₁ m).symm (faceIdxReplaceEquiv dims n₁ n₂ k)
    let kB := (faceIdxReplaceEquiv dims m n₂).symm (faceIdxReplaceEquiv dims n₁ n₂ k)
    let MA : Matrix (Fin n₁) (Fin m) 𝕜 :=
      (faceSlice hN A kA).submatrix (Fin.cast (replaceFrontDims_zero hN dims n₁ m).symm)
        (Fin.cast (replaceFrontDims_one hN dims n₁ m).symm)
    let MB : Matrix (Fin m) (Fin n₂) 𝕜 :=
      (faceSlice hN B kB).submatrix (Fin.cast (replaceFrontDims_zero hN dims m n₂).symm)
        (Fin.cast (replaceFrontDims_one hN dims m n₂).symm)
    (MA * MB).submatrix (Fin.cast (replaceFrontDims_zero hN dims n₁ n₂))
      (Fin.cast (replaceFrontDims_one hN dims n₁ n₂))

theorem faceSlice_facewiseProd {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} [Semiring 𝕜] (hN : 3 ≤ N)
    {n₁ m n₂ : ℕ}
    (A : TensorIdx (replaceFrontDims dims n₁ m) → 𝕜)
    (B : TensorIdx (replaceFrontDims dims m n₂) → 𝕜)
    (k : FaceIdx (replaceFrontDims dims n₁ n₂)) :
    (faceSlice hN (facewiseProd hN A B) k).submatrix
        (Fin.cast (replaceFrontDims_zero hN dims n₁ n₂).symm)
        (Fin.cast (replaceFrontDims_one hN dims n₁ n₂).symm) =
      ((faceSlice hN A
          ((faceIdxReplaceEquiv dims n₁ m).symm (faceIdxReplaceEquiv dims n₁ n₂ k))).submatrix
        (Fin.cast (replaceFrontDims_zero hN dims n₁ m).symm)
        (Fin.cast (replaceFrontDims_one hN dims n₁ m).symm)) *
      ((faceSlice hN B
          ((faceIdxReplaceEquiv dims m n₂).symm (faceIdxReplaceEquiv dims n₁ n₂ k))).submatrix
        (Fin.cast (replaceFrontDims_zero hN dims m n₂).symm)
        (Fin.cast (replaceFrontDims_one hN dims m n₂).symm)) := by
  ext i j
  simp [facewiseProd]

/-- Frobenius norm squared of a tensor equals the sum of squared entry norms across face slices. -/
theorem norm_sq_eq_sum_faceSlice {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} [RCLike 𝕜] (hN : 3 ≤ N)
    (A : EuclideanSpace 𝕜 (TensorIdx dims)) :
    ‖A‖ ^ 2 = ∑ k : FaceIdx dims, ∑ i : Fin (dims ⟨0, by omega⟩),
      ∑ j : Fin (dims ⟨1, by omega⟩), ‖faceSlice hN (WithLp.ofLp A) k i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (tensorIdxEquiv hN)]
  simp only [Fintype.sum_prod_type, tensorIdxEquiv_apply, faceSlice_apply]
  have h1 :
      (∑ i : Fin (dims ⟨0, by omega⟩), ∑ j : Fin (dims ⟨1, by omega⟩), ∑ k : FaceIdx dims,
          ‖A (mkTensorIdx hN i j k)‖ ^ 2) =
        ∑ i : Fin (dims ⟨0, by omega⟩), ∑ k : FaceIdx dims, ∑ j : Fin (dims ⟨1, by omega⟩),
          ‖A (mkTensorIdx hN i j k)‖ ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1, Finset.sum_comm]

/-! ### 3. Mode-$d$ unfolding, folding, and mode-matrix product -/

/-- Index type for all modes other than `d`. -/
abbrev OtherModeIdx {N : ℕ} (dims : Fin N → ℕ) (d : Fin N) :=
  (e : {e : Fin N // e ≠ d}) → Fin (dims e.1)

/-- Combine a mode-`d` coordinate and the remaining coordinates into a `TensorIdx dims`. -/
def insertModeIdx {N : ℕ} {dims : Fin N → ℕ} (d : Fin N)
    (a : Fin (dims d)) (rest : OtherModeIdx dims d) : TensorIdx dims :=
  fun e ↦ if h : e = d then Fin.cast (congrArg dims h.symm) a else rest ⟨e, h⟩

/-- Mode-`d` unfolding $\mathrm{unfold}_d(\mathcal{A})$ as a matrix with rows indexed by
`Fin (dims d)` and columns indexed by `OtherModeIdx dims d`. -/
def unfoldMode {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (d : Fin N) (A : TensorIdx dims → 𝕜) :
    Matrix (Fin (dims d)) (OtherModeIdx dims d) 𝕜 :=
  Matrix.of fun a rest ↦ A (insertModeIdx d a rest)

/-- Inverse mode-`d` folding $\mathrm{fold}_d(\mathbf{M})$. -/
def foldMode {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (d : Fin N)
    (M : Matrix (Fin (dims d)) (OtherModeIdx dims d) 𝕜) : TensorIdx dims → 𝕜 :=
  fun idx ↦ M (idx d) (fun e ↦ idx e.1)

@[simp]
theorem unfoldMode_apply {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (d : Fin N)
    (A : TensorIdx dims → 𝕜) (a : Fin (dims d)) (rest : OtherModeIdx dims d) :
    unfoldMode d A a rest = A (insertModeIdx d a rest) := by rfl

@[simp]
theorem foldMode_apply {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (d : Fin N)
    (M : Matrix (Fin (dims d)) (OtherModeIdx dims d) 𝕜) (idx : TensorIdx dims) :
    foldMode d M idx = M (idx d) (fun e ↦ idx e.1) := by rfl

@[simp]
theorem foldMode_unfoldMode {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (d : Fin N)
    (A : TensorIdx dims → 𝕜) : foldMode d (unfoldMode d A) = A := by
  funext idx
  simp only [foldMode_apply, unfoldMode_apply]
  congr 1; funext e
  by_cases h : e = d
  · subst h; simp [insertModeIdx]
  · simp [insertModeIdx, h]

@[simp]
theorem unfoldMode_foldMode {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} (d : Fin N)
    (M : Matrix (Fin (dims d)) (OtherModeIdx dims d) 𝕜) : unfoldMode d (foldMode d M) = M := by
  ext a rest
  simp only [unfoldMode_apply, foldMode_apply, insertModeIdx, ↓reduceDIte, Fin.cast_refl]
  congr 1
  funext e
  simp [e.2]

/-- The mode-`d` tensor-matrix product $\mathrm{fold}_d(\mathbf{F} \mathbf{A}_{(d)})$
coincides with `Matrix.modeEndo d F A`. -/
theorem foldMode_mul_unfoldMode_eq_modeEndo {N : ℕ} {dims : Fin N → ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (d : Fin N) (F : Matrix (Fin (dims d)) (Fin (dims d)) 𝕜) (A : TensorIdx dims → 𝕜) :
    foldMode d (F * unfoldMode d A) = Matrix.modeEndo d F A := by
  funext idx
  rw [foldMode_apply, Matrix.mul_apply, Matrix.modeEndo_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [unfoldMode_apply]
  congr 2
  funext e
  by_cases h : e = d
  · subst h; simp [insertModeIdx]
  · simp [insertModeIdx, h]

/-! ### 4. Circular difference matrix and mode-$d$ gradient operator -/

/-- First row `(-1, 1, 0, ..., 0)` (or `0` for `n ≤ 1`) of the circular difference matrix
$\mathbf{D}_n$. -/
def diffVec (n : ℕ) (j : Fin n) : ℝ :=
  if 1 < n then (if j.1 = 0 then -1 else if j.1 = 1 then 1 else 0) else 0

theorem diffVec_def (n : ℕ) (j : Fin n) :
    diffVec n j = if 1 < n then (if j.1 = 0 then -1 else if j.1 = 1 then 1 else 0) else 0 := by rfl

/-- The row-circulant forward difference matrix $\mathbf{D}_n$ along a mode of length `n`. -/
def diffMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.rowCirculant (diffVec n)

theorem diffMatrix_def (n : ℕ) : diffMatrix n = Matrix.rowCirculant (diffVec n) := by rfl

/-- Action of `diffMatrix n` on a vector: `(diffMatrix n *ᵥ x) i = x (i + 1) - x i`
(with cyclic indexing in `Fin n`). -/
theorem diffMatrix_mulVec_apply {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    (diffMatrix n *ᵥ x) i = x (i + 1) - x i := by
  rw [diffMatrix_def, Matrix.mulVec, dotProduct]
  by_cases hn : 1 < n
  · have hval1 : ((1 : Fin n) : ℕ) = 1 := Nat.mod_eq_of_lt hn
    have hne : i + 1 ≠ i := by
      intro h
      have h10 : (1 : Fin n) = 0 := by
        simpa using (add_left_cancel (a := i) (b := (1 : Fin n)) (c := 0) (by simpa using h))
      have hv := congrArg Fin.val h10
      rw [hval1, Fin.val_zero] at hv
      omega
    have hsum :
        ∑ j : Fin n, Matrix.rowCirculant (diffVec n) i j * x j =
          ∑ j : Fin n, (if j = i then -x j else if j = i + 1 then x j else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.rowCirculant_apply, diffVec_def]
      simp only [hn, ↓reduceIte]
      by_cases hj0 : j = i
      · subst hj0; simp
      · have hne0 : (j - i).1 ≠ 0 := by
          intro h0; exact hj0 (sub_eq_zero.mp (Fin.ext h0))
        by_cases hj1 : j = i + 1
        · subst hj1
          have hsub : i + 1 - i = (1 : Fin n) := by abel
          simp [hj0, hsub, Nat.mod_eq_of_lt hn]
        · have hne1 : (j - i).1 ≠ 1 := by
            intro h1
            apply hj1
            have hsub : j - i = (1 : Fin n) := Fin.ext (h1.trans hval1.symm)
            exact sub_eq_iff_eq_add'.mp hsub
          simp [hj0, hj1, hne0, hne1]
    rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest :
        ∑ j ∈ Finset.univ.erase i, (if j = i then -x j else if j = i + 1 then x j else 0) =
          x (i + 1) := by
      calc ∑ j ∈ Finset.univ.erase i,
              (if j = i then -x j else if j = i + 1 then x j else 0)
          = ∑ j ∈ Finset.univ.erase i, (if j = i + 1 then x j else 0) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        _ = x (i + 1) := by
            rw [Finset.sum_ite_eq']
            simp [Finset.mem_erase, hne]
    linarith [hrest]
  · have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1
    have hi : i + 1 = i := Subsingleton.elim _ _
    rw [hi, sub_self]
    simp [Matrix.rowCirculant_apply, diffVec_def]

/-- Action of `(diffMatrix n)ᵀ` on a vector: `((diffMatrix n)ᵀ *ᵥ x) i = x (i - 1) - x i`. -/
theorem diffMatrix_transpose_mulVec_apply {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    ((diffMatrix n)ᵀ *ᵥ x) i = x (i - 1) - x i := by
  rw [diffMatrix_def, Matrix.transpose_rowCirculant, Matrix.mulVec, dotProduct]
  by_cases hn : 1 < n
  · have hval1 : ((1 : Fin n) : ℕ) = 1 := Nat.mod_eq_of_lt hn
    have hne : i - 1 ≠ i := by
      intro h
      have h10 : (1 : Fin n) = 0 := by
        have := congrArg (i - ·) h
        simpa [sub_sub_cancel] using this.symm
      have hv := congrArg Fin.val h10
      rw [hval1, Fin.val_zero] at hv
      omega
    have hsum :
        ∑ j : Fin n, Matrix.circulant (diffVec n) i j * x j =
          ∑ j : Fin n, (if j = i then -x j else if j = i - 1 then x j else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.circulant_apply, diffVec_def]
      simp only [hn, ↓reduceIte]
      by_cases hj0 : j = i
      · subst hj0; simp
      · have hne0 : (i - j).1 ≠ 0 := by
          intro h0; exact hj0 (sub_eq_zero.mp (Fin.ext h0)).symm
        by_cases hj1 : j = i - 1
        · subst hj1
          have hsub : i - (i - 1) = (1 : Fin n) := by abel
          simp [hj0, hsub, Nat.mod_eq_of_lt hn]
        · have hne1 : (i - j).1 ≠ 1 := by
            intro h1
            apply hj1
            have hsub : i - j = (1 : Fin n) := Fin.ext (h1.trans hval1.symm)
            rw [sub_eq_iff_eq_add] at hsub
            rw [hsub]; abel
          simp [hj0, hj1, hne0, hne1]
    rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest :
        ∑ j ∈ Finset.univ.erase i, (if j = i then -x j else if j = i - 1 then x j else 0) =
          x (i - 1) := by
      calc ∑ j ∈ Finset.univ.erase i,
              (if j = i then -x j else if j = i - 1 then x j else 0)
          = ∑ j ∈ Finset.univ.erase i, (if j = i - 1 then x j else 0) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        _ = x (i - 1) := by
            rw [Finset.sum_ite_eq']
            simp [Finset.mem_erase, hne]
    linarith [hrest]
  · have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1
    have hi : i - 1 = i := Subsingleton.elim _ _
    rw [hi, sub_self]
    simp [Matrix.circulant_apply, diffVec_def]

/-- Mode-`d` discrete gradient operator
$\nabla_d(\mathcal{A}) = \mathcal{A} \times_d \mathbf{D}_{n_d}$ on `TensorSpace dims`. -/
noncomputable def modeGrad {N : ℕ} {dims : Fin N → ℕ} (d : Fin N) :
    TensorSpace dims →ₗ[ℝ] TensorSpace dims :=
  (WithLp.linearEquiv 2 ℝ (TensorIdx dims → ℝ)).symm.toLinearMap ∘ₗ
    Matrix.modeEndoLinearMap d (diffMatrix (dims d)) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (TensorIdx dims → ℝ)).toLinearMap

/-- Adjoint mode-`d` gradient operator $\nabla_d^\top(\mathcal{A}) =
\mathcal{A} \times_d \mathbf{D}_{n_d}^\top$. -/
noncomputable def modeGradAdj {N : ℕ} {dims : Fin N → ℕ} (d : Fin N) :
    TensorSpace dims →ₗ[ℝ] TensorSpace dims :=
  (WithLp.linearEquiv 2 ℝ (TensorIdx dims → ℝ)).symm.toLinearMap ∘ₗ
    Matrix.modeEndoLinearMap d (diffMatrix (dims d))ᵀ ∘ₗ
    (WithLp.linearEquiv 2 ℝ (TensorIdx dims → ℝ)).toLinearMap

theorem modeGrad_def {N : ℕ} {dims : Fin N → ℕ} (d : Fin N) (A : TensorSpace dims) :
    WithLp.ofLp (modeGrad d A) = Matrix.modeEndo d (diffMatrix (dims d)) (WithLp.ofLp A) := by
  simp [modeGrad]

theorem modeGradAdj_def {N : ℕ} {dims : Fin N → ℕ} (d : Fin N) (A : TensorSpace dims) :
    WithLp.ofLp (modeGradAdj d A) =
      Matrix.modeEndo d (diffMatrix (dims d))ᵀ (WithLp.ofLp A) := by
  simp [modeGradAdj]

/-- Entrywise formula for `modeGrad`:
`(modeGrad d A) idx = A (update idx d (idx d + 1)) - A idx`. -/
theorem modeGrad_apply {N : ℕ} {dims : Fin N → ℕ} (d : Fin N) [NeZero (dims d)]
    (A : TensorSpace dims) (idx : TensorIdx dims) :
    modeGrad d A idx = A (Function.update idx d (idx d + 1)) - A idx := by
  have hdef : modeGrad d A idx =
      Matrix.modeEndo d (diffMatrix (dims d)) (WithLp.ofLp A) idx :=
    congrFun (modeGrad_def d A) idx
  rw [hdef, Matrix.modeEndo_apply]
  have h := diffMatrix_mulVec_apply (fun s ↦ A (Function.update idx d s)) (idx d)
  rw [Function.update_eq_self] at h
  exact h

/-- Entrywise formula for `modeGradAdj`. -/
theorem modeGradAdj_apply {N : ℕ} {dims : Fin N → ℕ} (d : Fin N) [NeZero (dims d)]
    (A : TensorSpace dims) (idx : TensorIdx dims) :
    modeGradAdj d A idx = A (Function.update idx d (idx d - 1)) - A idx := by
  have hdef : modeGradAdj d A idx =
      Matrix.modeEndo d (diffMatrix (dims d))ᵀ (WithLp.ofLp A) idx :=
    congrFun (modeGradAdj_def d A) idx
  rw [hdef, Matrix.modeEndo_apply]
  have h := diffMatrix_transpose_mulVec_apply (fun s ↦ A (Function.update idx d s)) (idx d)
  rw [Function.update_eq_self] at h
  exact h

/-- Adjointness of `modeGrad` and `modeGradAdj` with respect to the Frobenius inner product. -/
theorem inner_modeGrad_left {N : ℕ} {dims : Fin N → ℕ} (d : Fin N) (A B : TensorSpace dims) :
    inner ℝ (modeGrad d A) B = inner ℝ A (modeGradAdj d B) := by
  have h := Matrix.frobeniusInner_modeEndo_left d (diffMatrix (dims d))
    (WithLp.ofLp A) (WithLp.ofLp B)
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.frobeniusInner_def,
    modeGrad_def, modeGradAdj_def, mul_comm] using h

/-- Frobenius norm bound for the mode-`d` gradient:
$\|\nabla_d \mathcal{A}\|_F^2 \le 4 \|\mathcal{A}\|_F^2$. -/
theorem norm_sq_modeGrad_le {N : ℕ} {dims : Fin N → ℕ} (d : Fin N) (A : TensorSpace dims) :
    ‖modeGrad d A‖ ^ 2 ≤ 4 * ‖A‖ ^ 2 := by
  by_cases hd : dims d = 0
  · have hempty : IsEmpty (TensorIdx dims) := ⟨fun idx ↦ Fin.elim0 (hd ▸ idx d)⟩
    have hA : A = 0 := Subsingleton.elim _ _
    simp [hA]
  · have : NeZero (dims d) := ⟨hd⟩
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hshift :
        ∑ idx : TensorIdx dims, (A (Function.update idx d (idx d + 1))) ^ 2 =
          ∑ idx : TensorIdx dims, (A idx) ^ 2 := by
      let e : TensorIdx dims ≃ TensorIdx dims :=
        { toFun := fun idx ↦ Function.update idx d (idx d + 1)
          invFun := fun idx ↦ Function.update idx d (idx d - 1)
          left_inv := fun idx ↦ by
            funext k
            by_cases hk : k = d
            · subst hk; simp
            · simp [hk]
          right_inv := fun idx ↦ by
            funext k
            by_cases hk : k = d
            · subst hk; simp
            · simp [hk] }
      exact Equiv.sum_comp e (fun idx ↦ (A idx) ^ 2)
    calc ∑ idx : TensorIdx dims, ‖modeGrad d A idx‖ ^ 2
        = ∑ idx : TensorIdx dims, (A (Function.update idx d (idx d + 1)) - A idx) ^ 2 := by
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, modeGrad_apply]
      _ ≤ ∑ idx : TensorIdx dims,
            (2 * (A (Function.update idx d (idx d + 1))) ^ 2 + 2 * (A idx) ^ 2) := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          nlinarith [sq_nonneg (A (Function.update idx d (idx d + 1)) + A idx)]
      _ = 2 * ∑ idx : TensorIdx dims, (A (Function.update idx d (idx d + 1))) ^ 2 +
            2 * ∑ idx : TensorIdx dims, (A idx) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 * ∑ idx : TensorIdx dims, ‖A idx‖ ^ 2 := by
          rw [hshift]
          have hnorm : ∑ idx : TensorIdx dims, (A idx) ^ 2 =
              ∑ idx : TensorIdx dims, ‖A idx‖ ^ 2 := by
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
          rw [hnorm]; ring

/-! ### 5. Observation mask projection and data-consistency indicator -/

/-- Entrywise observation projection $\mathcal{P}_\Omega$: preserves entries in `Ω` and zeroes
entries outside `Ω`. -/
noncomputable def maskProj {N : ℕ} {dims : Fin N → ℕ} (Ω : Set (TensorIdx dims)) :
    TensorSpace dims →ₗ[ℝ] TensorSpace dims where
  toFun A := WithLp.toLp 2 fun idx ↦ by classical exact if idx ∈ Ω then A idx else 0
  map_add' A B := by
    ext idx; classical
    by_cases h : idx ∈ Ω <;> simp [h]
  map_smul' c A := by
    ext idx; classical
    by_cases h : idx ∈ Ω <;> simp [h]

/-- Complementary projection $\mathcal{P}_{\Omega^\perp} := \mathcal{P}_{\Omega^c}$. -/
noncomputable def maskProjCompl {N : ℕ} {dims : Fin N → ℕ} (Ω : Set (TensorIdx dims)) :
    TensorSpace dims →ₗ[ℝ] TensorSpace dims :=
  maskProj Ωᶜ

theorem maskProj_def {N : ℕ} {dims : Fin N → ℕ} (Ω : Set (TensorIdx dims))
    (A : TensorSpace dims) (idx : TensorIdx dims) :
    maskProj Ω A idx = by classical exact if idx ∈ Ω then A idx else 0 := by rfl

@[simp]
theorem maskProj_apply_of_mem {N : ℕ} {dims : Fin N → ℕ} {Ω : Set (TensorIdx dims)}
    (A : TensorSpace dims) {idx : TensorIdx dims} (h : idx ∈ Ω) :
    maskProj Ω A idx = A idx := by
  classical simp [maskProj_def, h]

@[simp]
theorem maskProj_apply_of_notMem {N : ℕ} {dims : Fin N → ℕ} {Ω : Set (TensorIdx dims)}
    (A : TensorSpace dims) {idx : TensorIdx dims} (h : idx ∉ Ω) :
    maskProj Ω A idx = 0 := by
  classical simp [maskProj_def, h]

theorem maskProjCompl_def {N : ℕ} {dims : Fin N → ℕ} (Ω : Set (TensorIdx dims)) :
    maskProjCompl Ω = maskProj Ωᶜ := by rfl

@[simp]
theorem maskProjCompl_apply_of_mem {N : ℕ} {dims : Fin N → ℕ} {Ω : Set (TensorIdx dims)}
    (A : TensorSpace dims) {idx : TensorIdx dims} (h : idx ∈ Ω) :
    maskProjCompl Ω A idx = 0 :=
  maskProj_apply_of_notMem A (by simpa using h)

@[simp]
theorem maskProjCompl_apply_of_notMem {N : ℕ} {dims : Fin N → ℕ} {Ω : Set (TensorIdx dims)}
    (A : TensorSpace dims) {idx : TensorIdx dims} (h : idx ∉ Ω) :
    maskProjCompl Ω A idx = A idx :=
  maskProj_apply_of_mem A (by simpa using h)

@[simp]
theorem maskProj_add_maskProjCompl {N : ℕ} {dims : Fin N → ℕ} (Ω : Set (TensorIdx dims))
    (A : TensorSpace dims) :
    maskProj Ω A + maskProjCompl Ω A = A := by
  ext idx
  by_cases h : idx ∈ Ω <;> simp [h]

@[simp]
theorem maskProj_maskProj {N : ℕ} {dims : Fin N → ℕ} (Ω : Set (TensorIdx dims))
    (A : TensorSpace dims) :
    maskProj Ω (maskProj Ω A) = maskProj Ω A := by
  ext idx
  by_cases h : idx ∈ Ω <;> simp [h]

@[simp]
theorem maskProj_maskProjCompl {N : ℕ} {dims : Fin N → ℕ} (Ω : Set (TensorIdx dims))
    (A : TensorSpace dims) :
    maskProj Ω (maskProjCompl Ω A) = 0 := by
  ext idx
  by_cases h : idx ∈ Ω <;> simp [h]

/-- Affine observation constraint set $\{\mathcal{X} \in \mathbb{V} \mid
\mathcal{P}_\Omega(\mathcal{X}) = \mathcal{P}_\Omega(\mathcal{Y})\}$. -/
def obsAffineSet {N : ℕ} {dims : Fin N → ℕ} (Y : TensorSpace dims)
    (Ω : Set (TensorIdx dims)) : Set (TensorSpace dims) :=
  {X | maskProj Ω X = maskProj Ω Y}

theorem obsAffineSet_def {N : ℕ} {dims : Fin N → ℕ} (Y : TensorSpace dims)
    (Ω : Set (TensorIdx dims)) :
    obsAffineSet Y Ω = {X | maskProj Ω X = maskProj Ω Y} := by rfl

@[simp]
theorem mem_obsAffineSet_iff {N : ℕ} {dims : Fin N → ℕ} {Y X : TensorSpace dims}
    {Ω : Set (TensorIdx dims)} :
    X ∈ obsAffineSet Y Ω ↔ maskProj Ω X = maskProj Ω Y := by rfl

/-- Data-consistency indicator function $\delta_{\mathcal{Y}, \Omega} : \mathbb{V} \to
(-\infty, \infty]$, equal to $0$ on `obsAffineSet Y Ω` and $+\infty$ elsewhere. -/
noncomputable def dataIndicator {N : ℕ} {dims : Fin N → ℕ} (Y : TensorSpace dims)
    (Ω : Set (TensorIdx dims)) (X : TensorSpace dims) : EReal := by
  classical exact if X ∈ obsAffineSet Y Ω then 0 else ⊤

theorem dataIndicator_def {N : ℕ} {dims : Fin N → ℕ} (Y : TensorSpace dims)
    (Ω : Set (TensorIdx dims)) (X : TensorSpace dims) :
    dataIndicator Y Ω X = by classical exact if X ∈ obsAffineSet Y Ω then 0 else ⊤ := by rfl

@[simp]
theorem dataIndicator_of_mem {N : ℕ} {dims : Fin N → ℕ} {Y X : TensorSpace dims}
    {Ω : Set (TensorIdx dims)} (h : X ∈ obsAffineSet Y Ω) :
    dataIndicator Y Ω X = 0 := by
  classical simp [dataIndicator_def, h]

@[simp]
theorem dataIndicator_of_notMem {N : ℕ} {dims : Fin N → ℕ} {Y X : TensorSpace dims}
    {Ω : Set (TensorIdx dims)} (h : X ∉ obsAffineSet Y Ω) :
    dataIndicator Y Ω X = ⊤ := by
  classical simp [dataIndicator_def, h]

/-! ### 6. Isometric embedding of real tensors into complex tensors -/

/-- Entrywise real-to-complex embedding `TensorSpace dims →ₗ[ℝ] ComplexTensorSpace dims`. -/
noncomputable def realToComplexTensor {N : ℕ} {dims : Fin N → ℕ} :
    TensorSpace dims →ₗ[ℝ] ComplexTensorSpace dims where
  toFun A := WithLp.toLp 2 fun idx ↦ (A idx : ℂ)
  map_add' A B := by ext idx; simp
  map_smul' c A := by ext idx; simp

@[simp]
theorem realToComplexTensor_apply {N : ℕ} {dims : Fin N → ℕ} (A : TensorSpace dims)
    (idx : TensorIdx dims) :
    realToComplexTensor A idx = (A idx : ℂ) := by rfl

/-- `realToComplexTensor` preserves the Frobenius norm. -/
@[simp]
theorem norm_realToComplexTensor {N : ℕ} {dims : Fin N → ℕ} (A : TensorSpace dims) :
    ‖realToComplexTensor A‖ = ‖A‖ := by
  have hsq : ‖realToComplexTensor A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp
  nlinarith [norm_nonneg (realToComplexTensor A), norm_nonneg A]

end Papers.arxiv_2510_12425
