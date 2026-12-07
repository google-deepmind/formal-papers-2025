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

public import Papers.arxiv_2510_12425.Defs
public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import PaperLib.Analysis.Matrix.CompactSVD
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# $\mathfrak{L}$-Based Tensor Algebra, Scaled-Unitary Transforms, and t-SVD

Formalizes scaled-unitary higher-mode linear transforms $\mathfrak{L}$, conjugate-symmetric
transforms (real orthogonal/DCT and unnormalized DFT), $\mathfrak{L}$-based tensor algebra
($*_{\mathfrak{L}}$, conjugate transpose, identity, orthogonality, f-diagonality), and complex
and real $\mathfrak{L}$-based t-SVD factorizations for order-$N$ tensors ($N \ge 3$).

## Main declarations

* `ScaledUnitaryTransform`, `transformC`, `invTransformC`, `transformR`, `invTransformR`,
  `inner_transformC`, `norm_sq_transformC`, `norm_sq_transformR`: scaled-unitary transforms,
  invertibility, and Parseval/Plancherel identities.
* `ConjSymmInvolution`, `IsConjSymmetric`, `realOrthogonalTransform`, `unnormalizedDFTTransform`:
  conjugate-symmetry involutions and canonical orthogonal/DCT and unnormalized DFT instances.
* `frontFaceSlice`, `ofFrontFaceSlices`, `tProdC`, `tConjTransposeC`, `tIdC`, `IsTOrthogonalC`,
  `IsFDiagonalC`, `tProdC_assoc`, `tProdR`, `tConjTransposeR`, `tIdR`, `IsTOrthogonalR`,
  `IsFDiagonalR`: complex and real $\mathfrak{L}$-based tensor operations.
* `exists_tSVD_complex`, `exists_tSVD_complex_dims`, `exists_tSVD_real`, `exists_tSVD_real_dims`:
  complex t-SVD (all scaled-unitary $\mathfrak{L}$) and real t-SVD (all conjugate-symmetric
  $\mathfrak{L}$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.12425v2`):
* Subsection "Notations" (L212–220): `ScaledUnitaryTransform`, `transformC`, `invTransformC`,
  `transformR`, `realOrthogonalTransform`, `unnormalizedDFTTransform`.
* Definition "tensor-tensor product" (L221–226): `tProdC`, `tConjTransposeC`, `tIdC`,
  `IsTOrthogonalC`, `IsFDiagonalC`, `tProdR`, `tConjTransposeR`, `tIdR`, `IsTOrthogonalR`,
  `IsFDiagonalR`.
* Theorem "t-SVD" (L227–231): `exists_tSVD_complex`, `exists_tSVD_complex_dims`,
  `exists_tSVD_real`, `exists_tSVD_real_dims`.

## Formalization Notes

In `arXiv:2510.12425v2` (L227–229), Theorem t-SVD states that every real tensor admits a real
t-SVD for an arbitrary scaled-unitary transform $\mathfrak{L}$. For non-conjugate-symmetric
unitary transforms, the inverse transform of slicewise SVDs need not remain real; the complex
t-SVD (`exists_tSVD_complex`) holds for all scaled-unitary transforms, and the real t-SVD
(`exists_tSVD_real`) holds for all conjugate-symmetric transforms (covering DCT/orthogonal
transforms and the unnormalized DFT). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_12425

open scoped BigOperators Matrix InnerProductSpace ComplexConjugate

/-! ### 1. Scaled-unitary higher-mode linear transforms -/

/-- A scaled-unitary higher-mode linear transform $\mathfrak{L}$ on order-$N$ tensors of shape
`dims`, given on modes $d \ge 2$ by $\mathbf{U}_{n_d} = l_{n_d} \mathbf{W}_{n_d}$ with
$l_{n_d} > 0$ and $\mathbf{W}_{n_d}$ unitary. -/
structure ScaledUnitaryTransform {N : ℕ} (dims : Fin N → ℕ) where
  /-- Positive scalar factor $l_{n_d} > 0$ on each higher mode $d \ge 2$. -/
  scale : HigherMode N → ℝ
  /-- Positivity of each mode scale factor. -/
  scale_pos : ∀ d : HigherMode N, 0 < scale d
  /-- Unitary matrix $\mathbf{W}_{n_d}$ on each higher mode $d \ge 2$. -/
  unitaryMat : (d : HigherMode N) → Matrix (Fin (dims d.1)) (Fin (dims d.1)) ℂ
  /-- Right unitarity $\mathbf{W}_{n_d} \mathbf{W}_{n_d}^* = \mathbf{I}$. -/
  unitary_mul_conjTranspose : ∀ d : HigherMode N, unitaryMat d * (unitaryMat d)ᴴ = 1
  /-- Left unitarity $\mathbf{W}_{n_d}^* \mathbf{W}_{n_d} = \mathbf{I}$. -/
  conjTranspose_mul_unitary : ∀ d : HigherMode N, (unitaryMat d)ᴴ * unitaryMat d = 1

section ScaledUnitaryBasic
variable {N : ℕ} {dims : Fin N → ℕ}

/-- Mode-$d$ transform matrix $\mathbf{U}_{n_d} = l_{n_d} \mathbf{W}_{n_d}$. -/
def ScaledUnitaryTransform.transformMat (L : ScaledUnitaryTransform dims) (d : HigherMode N) :
    Matrix (Fin (dims d.1)) (Fin (dims d.1)) ℂ := (L.scale d : ℂ) • L.unitaryMat d

theorem ScaledUnitaryTransform.transformMat_def (L : ScaledUnitaryTransform dims)
    (d : HigherMode N) : L.transformMat d = (L.scale d : ℂ) • L.unitaryMat d := by rfl

/-- Mode-$d$ inverse transform matrix $\mathbf{U}_{n_d}^{-1} = l_{n_d}^{-1} \mathbf{W}_{n_d}^*$. -/
noncomputable def ScaledUnitaryTransform.invTransformMat (L : ScaledUnitaryTransform dims)
    (d : HigherMode N) : Matrix (Fin (dims d.1)) (Fin (dims d.1)) ℂ :=
  ((L.scale d)⁻¹ : ℂ) • (L.unitaryMat d)ᴴ

theorem ScaledUnitaryTransform.invTransformMat_def (L : ScaledUnitaryTransform dims)
    (d : HigherMode N) : L.invTransformMat d = ((L.scale d)⁻¹ : ℂ) • (L.unitaryMat d)ᴴ := by rfl

/-- Composite scale factor $l = \prod_{d = 3}^N l_{n_d}$ of a scaled-unitary transform. -/
def ScaledUnitaryTransform.compositeScale (L : ScaledUnitaryTransform dims) : ℝ :=
  ∏ d : HigherMode N, L.scale d

theorem ScaledUnitaryTransform.compositeScale_def (L : ScaledUnitaryTransform dims) :
    L.compositeScale = ∏ d : HigherMode N, L.scale d := by rfl

theorem ScaledUnitaryTransform.compositeScale_pos (L : ScaledUnitaryTransform dims) :
    0 < L.compositeScale := Finset.prod_pos fun d _ ↦ L.scale_pos d

theorem ScaledUnitaryTransform.compositeScale_ne_zero (L : ScaledUnitaryTransform dims) :
    L.compositeScale ≠ 0 := L.compositeScale_pos.ne'

@[simp] theorem ScaledUnitaryTransform.transformMat_mul_invTransformMat
    (L : ScaledUnitaryTransform dims) (d : HigherMode N) :
    L.transformMat d * L.invTransformMat d = 1 := by
  have hne : (L.scale d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (L.scale_pos d).ne'
  rw [transformMat_def, invTransformMat_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    L.unitary_mul_conjTranspose d, mul_inv_cancel₀ hne, one_smul]

@[simp] theorem ScaledUnitaryTransform.invTransformMat_mul_transformMat
    (L : ScaledUnitaryTransform dims) (d : HigherMode N) :
    L.invTransformMat d * L.transformMat d = 1 := by
  have hne : (L.scale d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (L.scale_pos d).ne'
  rw [transformMat_def, invTransformMat_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    L.conjTranspose_mul_unitary d, inv_mul_cancel₀ hne, one_smul]

theorem ScaledUnitaryTransform.transformMat_mul_conjTranspose (L : ScaledUnitaryTransform dims)
    (d : HigherMode N) :
    L.transformMat d * (L.transformMat d)ᴴ = ((L.scale d ^ 2 : ℝ) : ℂ) • 1 := by
  rw [transformMat_def, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, L.unitary_mul_conjTranspose d]
  congr 1; push_cast; ring

theorem ScaledUnitaryTransform.conjTranspose_mul_transformMat (L : ScaledUnitaryTransform dims)
    (d : HigherMode N) :
    (L.transformMat d)ᴴ * L.transformMat d = ((L.scale d ^ 2 : ℝ) : ℂ) • 1 := by
  rw [transformMat_def, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, L.conjTranspose_mul_unitary d]
  congr 1; push_cast; ring

private lemma submatrix_finCast_mul_eq_one {m n : ℕ} (h : m = n) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hAB : A * B = 1) : A.submatrix (Fin.cast h) (Fin.cast h) *
      B.submatrix (Fin.cast h) (Fin.cast h) = 1 := by subst h; simpa using hAB

/-- Transport a scaled-unitary transform to `replaceFrontDims dims m₁ m₂`, preserving `scale`
and `compositeScale`. -/
def ScaledUnitaryTransform.replaceFront (L : ScaledUnitaryTransform dims) (m₁ m₂ : ℕ) :
    ScaledUnitaryTransform (replaceFrontDims dims m₁ m₂) where
  scale := L.scale
  scale_pos := L.scale_pos
  unitaryMat d := (L.unitaryMat d).submatrix (Fin.cast (replaceFrontDims_higher dims m₁ m₂ d))
    (Fin.cast (replaceFrontDims_higher dims m₁ m₂ d))
  unitary_mul_conjTranspose d :=
    submatrix_finCast_mul_eq_one _ _ _ (L.unitary_mul_conjTranspose d)
  conjTranspose_mul_unitary d :=
    submatrix_finCast_mul_eq_one _ _ _ (L.conjTranspose_mul_unitary d)

@[simp] theorem ScaledUnitaryTransform.compositeScale_replaceFront
    (L : ScaledUnitaryTransform dims) (m₁ m₂ : ℕ) :
    (L.replaceFront m₁ m₂).compositeScale = L.compositeScale := by rfl

@[simp] theorem ScaledUnitaryTransform.scale_replaceFront (L : ScaledUnitaryTransform dims)
    (m₁ m₂ : ℕ) (d : HigherMode N) : (L.replaceFront m₁ m₂).scale d = L.scale d := by rfl

/-- Extend matrices on modes $d \ge 2$ to all `Fin N` by placing `1` on modes `0` and `1`. -/
def higherModeMatrices {N : ℕ} {dims : Fin N → ℕ}
    (M : (d : HigherMode N) → Matrix (Fin (dims d.1)) (Fin (dims d.1)) ℂ) (d : Fin N) :
    Matrix (Fin (dims d)) (Fin (dims d)) ℂ := if h : 2 ≤ d.1 then M ⟨d, h⟩ else 1

theorem higherModeMatrices_def {N : ℕ} {dims : Fin N → ℕ}
    (M : (d : HigherMode N) → Matrix (Fin (dims d.1)) (Fin (dims d.1)) ℂ) (d : Fin N) :
    higherModeMatrices M d = if h : 2 ≤ d.1 then M ⟨d, h⟩ else 1 := by rfl

@[simp] theorem higherModeMatrices_of_lt {N : ℕ} {dims : Fin N → ℕ}
    (M : (d : HigherMode N) → Matrix (Fin (dims d.1)) (Fin (dims d.1)) ℂ) {d : Fin N}
    (hd : d.1 < 2) : higherModeMatrices M d = 1 := by
  have hnot : ¬ (2 ≤ d.1) := by omega
  simp [higherModeMatrices_def, hnot]

@[simp] theorem higherModeMatrices_higher {N : ℕ} {dims : Fin N → ℕ}
    (M : (d : HigherMode N) → Matrix (Fin (dims d.1)) (Fin (dims d.1)) ℂ) (d : HigherMode N) :
    higherModeMatrices M d.1 = M d := by simp [higherModeMatrices_def, d.2]

private lemma higherModeMatrices_mul_cancel
    (M₁ M₂ : (d : HigherMode N) → Matrix (Fin (dims d.1)) (Fin (dims d.1)) ℂ)
    (h : ∀ d, M₁ d * M₂ d = 1) :
    (fun d ↦ higherModeMatrices M₁ d * higherModeMatrices M₂ d) = fun _ ↦ 1 := by
  funext d; by_cases hd : 2 ≤ d.1 <;> simp [higherModeMatrices_def, hd, h]

/-- Forward higher-mode linear transform $\mathfrak{L}$ on complex tensors. -/
noncomputable def transformC (L : ScaledUnitaryTransform dims) (A : ComplexTensorSpace dims) :
    ComplexTensorSpace dims :=
  WithLp.toLp 2 (Matrix.multilinearContract (higherModeMatrices L.transformMat) (WithLp.ofLp A))

theorem transformC_def (L : ScaledUnitaryTransform dims) (A : ComplexTensorSpace dims) :
    transformC L A = WithLp.toLp 2
      (Matrix.multilinearContract (higherModeMatrices L.transformMat) (WithLp.ofLp A)) := by rfl

/-- Inverse higher-mode linear transform $\mathfrak{L}^{-1}$ on complex tensors. -/
noncomputable def invTransformC (L : ScaledUnitaryTransform dims) (A : ComplexTensorSpace dims) :
    ComplexTensorSpace dims :=
  WithLp.toLp 2 (Matrix.multilinearContract (higherModeMatrices L.invTransformMat) (WithLp.ofLp A))

theorem invTransformC_def (L : ScaledUnitaryTransform dims) (A : ComplexTensorSpace dims) :
    invTransformC L A = WithLp.toLp 2
      (Matrix.multilinearContract (higherModeMatrices L.invTransformMat) (WithLp.ofLp A)) := by rfl

/-- Forward higher-mode linear transform $\mathfrak{L}$ applied to a real tensor. -/
noncomputable def transformR (L : ScaledUnitaryTransform dims) (A : TensorSpace dims) :
    ComplexTensorSpace dims := transformC L (realToComplexTensor A)

theorem transformR_def (L : ScaledUnitaryTransform dims) (A : TensorSpace dims) :
    transformR L A = transformC L (realToComplexTensor A) := by rfl

/-- Real part of the inverse higher-mode linear transform $\mathfrak{L}^{-1}$. -/
noncomputable def invTransformR (L : ScaledUnitaryTransform dims) (B : ComplexTensorSpace dims) :
    TensorSpace dims := WithLp.toLp 2 fun idx ↦ (invTransformC L B idx).re

theorem invTransformR_def (L : ScaledUnitaryTransform dims) (B : ComplexTensorSpace dims) :
    invTransformR L B = WithLp.toLp 2 fun idx ↦ (invTransformC L B idx).re := by rfl

@[simp] theorem invTransformR_apply (L : ScaledUnitaryTransform dims)
    (B : ComplexTensorSpace dims) (idx : TensorIdx dims) :
    invTransformR L B idx = (invTransformC L B idx).re := by rfl

@[simp] theorem transformC_zero (L : ScaledUnitaryTransform dims) : transformC L 0 = 0 := by
  ext idx; simp [transformC_def L]

@[simp] theorem transformC_add (L : ScaledUnitaryTransform dims) (A B : ComplexTensorSpace dims) :
    transformC L (A + B) = transformC L A + transformC L B := by
  ext idx; simp [transformC_def L, Matrix.multilinearContract_add]

@[simp] theorem transformC_sub (L : ScaledUnitaryTransform dims) (A B : ComplexTensorSpace dims) :
    transformC L (A - B) = transformC L A - transformC L B := by
  ext idx; simp [transformC_def L, Matrix.multilinearContract_sub]

@[simp] theorem transformC_neg (L : ScaledUnitaryTransform dims) (A : ComplexTensorSpace dims) :
    transformC L (-A) = -transformC L A := by
  ext idx; simp [transformC_def L, Matrix.multilinearContract_neg]

@[simp] theorem transformC_smul (L : ScaledUnitaryTransform dims) (c : ℂ)
    (A : ComplexTensorSpace dims) : transformC L (c • A) = c • transformC L A := by
  ext idx; simp [transformC_def L, Matrix.multilinearContract_smul]

@[simp] theorem invTransformC_zero (L : ScaledUnitaryTransform dims) : invTransformC L 0 = 0 := by
  ext idx; simp [invTransformC_def L]

@[simp] theorem invTransformC_add (L : ScaledUnitaryTransform dims)
    (A B : ComplexTensorSpace dims) :
    invTransformC L (A + B) = invTransformC L A + invTransformC L B := by
  ext idx; simp [invTransformC_def L, Matrix.multilinearContract_add]

@[simp] theorem invTransformC_sub (L : ScaledUnitaryTransform dims)
    (A B : ComplexTensorSpace dims) :
    invTransformC L (A - B) = invTransformC L A - invTransformC L B := by
  ext idx; simp [invTransformC_def L, Matrix.multilinearContract_sub]

@[simp] theorem invTransformC_neg (L : ScaledUnitaryTransform dims) (A : ComplexTensorSpace dims) :
    invTransformC L (-A) = -invTransformC L A := by
  ext idx; simp [invTransformC_def L, Matrix.multilinearContract_neg]

@[simp] theorem invTransformC_smul (L : ScaledUnitaryTransform dims) (c : ℂ)
    (A : ComplexTensorSpace dims) : invTransformC L (c • A) = c • invTransformC L A := by
  ext idx; simp [invTransformC_def L, Matrix.multilinearContract_smul]

@[simp] theorem transformR_zero (L : ScaledUnitaryTransform dims) : transformR L 0 = 0 := by
  simp [transformR_def L]

@[simp] theorem transformR_add (L : ScaledUnitaryTransform dims) (A B : TensorSpace dims) :
    transformR L (A + B) = transformR L A + transformR L B := by simp [transformR_def L]

@[simp] theorem transformR_sub (L : ScaledUnitaryTransform dims) (A B : TensorSpace dims) :
    transformR L (A - B) = transformR L A - transformR L B := by simp [transformR_def L]

@[simp] theorem transformR_neg (L : ScaledUnitaryTransform dims) (A : TensorSpace dims) :
    transformR L (-A) = -transformR L A := by simp [transformR_def L]

@[simp] theorem transformR_smul (L : ScaledUnitaryTransform dims) (c : ℝ) (A : TensorSpace dims) :
    transformR L (c • A) = (c : ℂ) • transformR L A := by
  have hsmul : realToComplexTensor (c • A) = (c : ℂ) • realToComplexTensor A := by ext idx; simp
  rw [transformR_def L, hsmul, transformC_smul L, transformR_def L]

@[simp] theorem invTransformC_transformC (L : ScaledUnitaryTransform dims)
    (A : ComplexTensorSpace dims) : invTransformC L (transformC L A) = A := by
  ext idx
  rw [invTransformC_def, transformC_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    Matrix.multilinearContract_multilinearContract,
    higherModeMatrices_mul_cancel _ _ L.invTransformMat_mul_transformMat,
    Matrix.multilinearContract_one]

@[simp] theorem transformC_invTransformC (L : ScaledUnitaryTransform dims)
    (A : ComplexTensorSpace dims) : transformC L (invTransformC L A) = A := by
  ext idx
  rw [transformC_def, invTransformC_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    Matrix.multilinearContract_multilinearContract,
    higherModeMatrices_mul_cancel _ _ L.transformMat_mul_invTransformMat,
    Matrix.multilinearContract_one]

theorem transformC_injective (L : ScaledUnitaryTransform dims) :
    Function.Injective (transformC L) := fun _ _ h ↦ by
  simpa only [invTransformC_transformC] using congrArg (invTransformC L) h

theorem invTransformC_injective (L : ScaledUnitaryTransform dims) :
    Function.Injective (invTransformC L) := fun _ _ h ↦ by
  simpa only [transformC_invTransformC] using congrArg (transformC L) h

private lemma prod_fin_eq_prod_higher {α : Type*} [CommMonoid α] (f : Fin N → α)
    (h01 : ∀ d : Fin N, d.1 < 2 → f d = 1) : (∏ d : Fin N, f d) = ∏ d : HigherMode N, f d.1 := by
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.filter fun d : Fin N ↦ 2 ≤ d.1))
    (fun d _ hd ↦ h01 d (by simp at hd; omega))]
  exact Finset.prod_bij (fun d hd ↦ ⟨d, (Finset.mem_filter.mp hd).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun e _ ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma inner_multilinearContract_left
    (M : (d : Fin N) → Matrix (Fin (dims d)) (Fin (dims d)) ℂ)
    (A B : ComplexTensorSpace dims) :
    ⟪WithLp.toLp 2 (Matrix.multilinearContract M (WithLp.ofLp A)), B⟫_ℂ =
      ⟪A, WithLp.toLp 2 (Matrix.multilinearContract (fun d ↦ (M d)ᴴ) (WithLp.ofLp B))⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.multilinearContract_apply, map_sum,
    map_mul, map_prod, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
  have hprod : (∏ d : Fin N, (M d)ᴴ (θ d) (ω d)) = ∏ d : Fin N, (starRingEnd ℂ) (M d (ω d) (θ d)) :=
    Finset.prod_congr rfl fun d _ ↦ by simp [Matrix.conjTranspose_apply]
  rw [hprod]; ring

/-- Complex Plancherel / Parseval inner-product identity:
$\langle \mathfrak{L}(\mathcal{A}), \mathfrak{L}(\mathcal{B}) \rangle =
l^2 \langle \mathcal{A}, \mathcal{B} \rangle$. -/
theorem inner_transformC (L : ScaledUnitaryTransform dims) (A B : ComplexTensorSpace dims) :
    ⟪transformC L A, transformC L B⟫_ℂ = ((L.compositeScale ^ 2 : ℝ) : ℂ) * ⟪A, B⟫_ℂ := by
  rw [transformC_def, transformC_def, inner_multilinearContract_left, WithLp.ofLp_toLp,
    Matrix.multilinearContract_multilinearContract]
  let sc : Fin N → ℝ := fun d ↦ if h : 2 ≤ d.1 then L.scale ⟨d, h⟩ else 1
  have hmat :
      (fun d ↦ (higherModeMatrices L.transformMat d)ᴴ * higherModeMatrices L.transformMat d) =
        fun d ↦ ((sc d ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (dims d)) (Fin (dims d)) ℂ) := by
    funext d; by_cases h : 2 ≤ d.1
    · simp only [higherModeMatrices_def, h, ↓reduceDIte, sc]
      exact L.conjTranspose_mul_transformMat ⟨d, h⟩
    · simp [higherModeMatrices_def, h, sc]
  have hprod_sc : (∏ d : Fin N, ((sc d ^ 2 : ℝ) : ℂ)) = ((L.compositeScale ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, Finset.prod_pow,
      prod_fin_eq_prod_higher sc (fun d hd ↦ by simp [sc, show ¬ 2 ≤ d.1 by omega])]
    rw [ScaledUnitaryTransform.compositeScale_def]
    congr 2; exact Finset.prod_congr rfl fun d _ ↦ by simp [sc, d.2]
  have hscale : Matrix.multilinearContract
      (fun d ↦ ((sc d ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (dims d)) (Fin (dims d)) ℂ))
      (WithLp.ofLp B) = ((L.compositeScale ^ 2 : ℝ) : ℂ) • WithLp.ofLp B := by
    funext ω; rw [Matrix.multilinearContract_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, hprod_sc, mul_assoc,
      ← Finset.mul_sum]
    have hone := congrFun (Matrix.multilinearContract_one (WithLp.ofLp B)) ω
    rw [Matrix.multilinearContract_apply] at hone; rw [hone]
  rw [hmat, hscale]
  exact inner_smul_right A B ((L.compositeScale ^ 2 : ℝ) : ℂ)

/-- Complex Parseval identity: $\|\mathfrak{L}(\mathcal{A})\|_F^2 = l^2 \|\mathcal{A}\|_F^2$. -/
theorem norm_sq_transformC (L : ScaledUnitaryTransform dims) (A : ComplexTensorSpace dims) :
    ‖transformC L A‖ ^ 2 = L.compositeScale ^ 2 * ‖A‖ ^ 2 := by
  have h := congrArg Complex.re (inner_transformC L A A)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  simpa only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re] using h

/-- Real Parseval identity: $\|\mathfrak{L}(\mathcal{A})\|_F^2 = l^2 \|\mathcal{A}\|_F^2$. -/
theorem norm_sq_transformR (L : ScaledUnitaryTransform dims) (A : TensorSpace dims) :
    ‖transformR L A‖ ^ 2 = L.compositeScale ^ 2 * ‖A‖ ^ 2 := by
  rw [transformR_def L, norm_sq_transformC L, norm_realToComplexTensor]

/-- Face-slice Parseval identity for complex tensors. -/
theorem norm_sq_transformC_eq_sum_faceSlice (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (A : ComplexTensorSpace dims) :
    L.compositeScale ^ 2 * ‖A‖ ^ 2 =
      ∑ k : FaceIdx dims, ∑ i : Fin (dims ⟨0, by omega⟩), ∑ j : Fin (dims ⟨1, by omega⟩),
        ‖faceSlice hN (WithLp.ofLp (transformC L A)) k i j‖ ^ 2 := by
  rw [← norm_sq_transformC L A, norm_sq_eq_sum_faceSlice hN]

/-- Face-slice Parseval identity for real tensors. -/
theorem norm_sq_transformR_eq_sum_faceSlice (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (A : TensorSpace dims) :
    L.compositeScale ^ 2 * ‖A‖ ^ 2 =
      ∑ k : FaceIdx dims, ∑ i : Fin (dims ⟨0, by omega⟩), ∑ j : Fin (dims ⟨1, by omega⟩),
        ‖faceSlice hN (WithLp.ofLp (transformR L A)) k i j‖ ^ 2 := by
  rw [← norm_sq_transformR L A, norm_sq_eq_sum_faceSlice hN]

private lemma faceSlice_higherModeContract_apply (hN : 3 ≤ N)
    (M : (d : HigherMode N) → Matrix (Fin (dims d.1)) (Fin (dims d.1)) ℂ)
    (A : TensorIdx dims → ℂ) (k : FaceIdx dims)
    (i : Fin (dims ⟨0, by omega⟩)) (j : Fin (dims ⟨1, by omega⟩)) :
    faceSlice hN (Matrix.multilinearContract (higherModeMatrices M) A) k i j =
      ∑ l : FaceIdx dims, (∏ d : HigherMode N, M d (k d) (l d)) * faceSlice hN A l i j := by
  rw [faceSlice_apply, Matrix.multilinearContract_apply, ← Equiv.sum_comp (tensorIdxEquiv hN)]
  simp only [Fintype.sum_prod_type, tensorIdxEquiv_apply]
  have hprod : ∀ i' j' l,
      (∏ d : Fin N, higherModeMatrices M d (mkTensorIdx hN i j k d) (mkTensorIdx hN i' j' l d)) =
      if i = i' ∧ j = j' then ∏ d : HigherMode N, M d (k d) (l d) else 0 := by
    intro i' j' l; by_cases hij : i = i' ∧ j = j'
    · rcases hij with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
      rw [prod_fin_eq_prod_higher _ fun d hd ↦ by
        rw [higherModeMatrices_of_lt _ hd]
        have heq : mkTensorIdx hN i j k d = mkTensorIdx hN i j l d := by
          rw [mkTensorIdx_def, mkTensorIdx_def]
          rcases (by omega : d.1 = 0 ∨ d.1 = 1) with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [heq, Matrix.one_apply_eq]]
      exact Finset.prod_congr rfl fun d _ ↦ by
        rw [higherModeMatrices_higher, mkTensorIdx_higher, mkTensorIdx_higher]
    · simp only [hij, ↓reduceIte]
      by_cases hi : i = i'
      · exact Finset.prod_eq_zero (Finset.mem_univ ⟨1, by omega⟩) (by
          rw [higherModeMatrices_of_lt _ (by norm_num), mkTensorIdx_one, mkTensorIdx_one,
            Matrix.one_apply_ne (fun h ↦ hij ⟨hi, h⟩)])
      · exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by
          rw [higherModeMatrices_of_lt _ (by norm_num), mkTensorIdx_zero, mkTensorIdx_zero,
            Matrix.one_apply_ne hi])
  simp_rw [hprod]
  rw [Finset.sum_eq_single i (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (fun h ↦ absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single j (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [faceSlice_apply]

/-- Explicit face-slice formula for `transformC`: modes `0` and `1` are untouched while modes
$d \ge 2$ contract against `L.transformMat d`. -/
theorem faceSlice_transformC_apply (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (A : ComplexTensorSpace dims) (k : FaceIdx dims)
    (i : Fin (dims ⟨0, by omega⟩)) (j : Fin (dims ⟨1, by omega⟩)) :
    faceSlice hN (WithLp.ofLp (transformC L A)) k i j =
      ∑ l : FaceIdx dims, (∏ d : HigherMode N, L.transformMat d (k d) (l d)) *
        faceSlice hN (WithLp.ofLp A) l i j :=
  faceSlice_higherModeContract_apply hN L.transformMat (WithLp.ofLp A) k i j

/-- Explicit face-slice formula for `invTransformC`. -/
theorem faceSlice_invTransformC_apply (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (A : ComplexTensorSpace dims) (k : FaceIdx dims)
    (i : Fin (dims ⟨0, by omega⟩)) (j : Fin (dims ⟨1, by omega⟩)) :
    faceSlice hN (WithLp.ofLp (invTransformC L A)) k i j =
      ∑ l : FaceIdx dims, (∏ d : HigherMode N, L.invTransformMat d (k d) (l d)) *
        faceSlice hN (WithLp.ofLp A) l i j :=
  faceSlice_higherModeContract_apply hN L.invTransformMat (WithLp.ofLp A) k i j

end ScaledUnitaryBasic

/-! ### 2. Conjugate-symmetric transforms and canonical examples -/

/-- A conjugate-symmetry involution on the higher modes of a scaled-unitary transform `L`. -/
structure ConjSymmInvolution {N : ℕ} {dims : Fin N → ℕ} (L : ScaledUnitaryTransform dims) where
  /-- Mode-wise row involution corresponding to complex conjugation. -/
  inv : (d : HigherMode N) → Fin (dims d.1) → Fin (dims d.1)
  /-- Involution law `inv d (inv d r) = r`. -/
  inv_involutive : ∀ (d : HigherMode N) (r : Fin (dims d.1)), inv d (inv d r) = r
  /-- Conjugate-symmetry `star (W_d r j) = W_d (inv d r) j`. -/
  star_unitaryMat : ∀ (d : HigherMode N) (r j : Fin (dims d.1)),
    star (L.unitaryMat d r j) = L.unitaryMat d (inv d r) j

/-- A scaled-unitary transform `L` is *conjugate-symmetric* if it admits a
`ConjSymmInvolution L`. -/
def IsConjSymmetric {N : ℕ} {dims : Fin N → ℕ} (L : ScaledUnitaryTransform dims) : Prop :=
  Nonempty (ConjSymmInvolution L)

theorem isConjSymmetric_def {N : ℕ} {dims : Fin N → ℕ} (L : ScaledUnitaryTransform dims) :
    IsConjSymmetric L = Nonempty (ConjSymmInvolution L) := by rfl

@[simp] theorem isConjSymmetric_iff {N : ℕ} {dims : Fin N → ℕ} (L : ScaledUnitaryTransform dims) :
    IsConjSymmetric L ↔ Nonempty (ConjSymmInvolution L) := by rfl

section ConjSymmAPI
variable {N : ℕ} {dims : Fin N → ℕ} {L : ScaledUnitaryTransform dims}

/-- Induced involution on face indices `FaceIdx dims`. -/
def ConjSymmInvolution.faceInv (σ : ConjSymmInvolution L) (k : FaceIdx dims) : FaceIdx dims :=
  fun d ↦ σ.inv d (k d)

theorem ConjSymmInvolution.faceInv_def (σ : ConjSymmInvolution L) (k : FaceIdx dims) :
    σ.faceInv k = fun d ↦ σ.inv d (k d) := by rfl

@[simp] theorem ConjSymmInvolution.faceInv_apply (σ : ConjSymmInvolution L) (k : FaceIdx dims)
    (d : HigherMode N) : σ.faceInv k d = σ.inv d (k d) := by rfl

@[simp] theorem ConjSymmInvolution.faceInv_involutive (σ : ConjSymmInvolution L)
    (k : FaceIdx dims) : σ.faceInv (σ.faceInv k) = k := by funext d; exact σ.inv_involutive d (k d)

/-- Transport a `ConjSymmInvolution` across `replaceFrontDims`. -/
def ConjSymmInvolution.replaceFront (σ : ConjSymmInvolution L) (m₁ m₂ : ℕ) :
    ConjSymmInvolution (L.replaceFront m₁ m₂) where
  inv d r := Fin.cast (replaceFrontDims_higher dims m₁ m₂ d).symm
    (σ.inv d (Fin.cast (replaceFrontDims_higher dims m₁ m₂ d) r))
  inv_involutive d r := by simp [σ.inv_involutive]
  star_unitaryMat d r j := by
    simp only [ScaledUnitaryTransform.replaceFront, Matrix.submatrix_apply, Fin.cast_cast,
      Fin.cast_refl, id_eq]
    exact σ.star_unitaryMat d _ _

theorem IsConjSymmetric.replaceFront (hL : IsConjSymmetric L) (m₁ m₂ : ℕ) :
    IsConjSymmetric (L.replaceFront m₁ m₂) := hL.elim fun σ ↦ ⟨σ.replaceFront m₁ m₂⟩

theorem ConjSymmInvolution.star_transformMat (σ : ConjSymmInvolution L) (d : HigherMode N)
    (r j : Fin (dims d.1)) : star (L.transformMat d r j) = L.transformMat d (σ.inv d r) j := by
  simp only [ScaledUnitaryTransform.transformMat_def, Matrix.smul_apply, smul_eq_mul, star_mul',
    σ.star_unitaryMat]
  rw [RCLike.star_def, Complex.conj_ofReal, mul_comm]

theorem ConjSymmInvolution.star_invTransformMat (σ : ConjSymmInvolution L) (d : HigherMode N)
    (j r : Fin (dims d.1)) :
    star (L.invTransformMat d j r) = L.invTransformMat d j (σ.inv d r) := by
  simp only [ScaledUnitaryTransform.invTransformMat_def, Matrix.smul_apply, smul_eq_mul,
    Matrix.conjTranspose_apply, star_mul', star_star]
  have h := congrArg star (σ.star_unitaryMat d r j); rw [star_star] at h
  rw [← h, RCLike.star_def, map_inv₀, Complex.conj_ofReal, mul_comm]

/-- Transform-domain face slices of any real tensor satisfy conjugate symmetry under `σ.faceInv`. -/
theorem ConjSymmInvolution.star_faceSlice_transformR (σ : ConjSymmInvolution L) (hN : 3 ≤ N)
    (A : TensorSpace dims) (k : FaceIdx dims)
    (i : Fin (dims ⟨0, by omega⟩)) (j : Fin (dims ⟨1, by omega⟩)) :
    star (faceSlice hN (WithLp.ofLp (transformR L A)) k i j) =
      faceSlice hN (WithLp.ofLp (transformR L A)) (σ.faceInv k) i j := by
  rw [transformR_def, faceSlice_transformC_apply, faceSlice_transformC_apply, RCLike.star_def,
    map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, map_prod]; congr 1
  · exact Finset.prod_congr rfl fun d _ ↦ by
      simpa only [RCLike.star_def, ConjSymmInvolution.faceInv_apply] using
        σ.star_transformMat d (k d) (l d)
  · simp [faceSlice_apply]

/-- Any complex tensor whose face slices satisfy conjugate symmetry under `σ.faceInv` has
purely real inverse transform `invTransformC L B`. -/
theorem ConjSymmInvolution.im_invTransformC_eq_zero (σ : ConjSymmInvolution L) (hN : 3 ≤ N)
    (B : ComplexTensorSpace dims)
    (hB : ∀ k i j, star (faceSlice hN (WithLp.ofLp B) k i j) =
      faceSlice hN (WithLp.ofLp B) (σ.faceInv k) i j)
    (idx : TensorIdx dims) : (invTransformC L B idx).im = 0 := by
  have hconj : star (invTransformC L B idx) = invTransformC L B idx := by
    let p := (tensorIdxEquiv hN).symm idx
    have hval : invTransformC L B idx =
        faceSlice hN (WithLp.ofLp (invTransformC L B)) p.2.2 p.1 p.2.1 := by
      rw [faceSlice_apply, ← tensorIdxEquiv_apply, (tensorIdxEquiv hN).apply_symm_apply]
    rw [hval, faceSlice_invTransformC_apply, RCLike.star_def, map_sum,
      ← Equiv.sum_comp ⟨σ.faceInv, σ.faceInv, σ.faceInv_involutive, σ.faceInv_involutive⟩]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, map_prod]; congr 1
    · exact Finset.prod_congr rfl fun d _ ↦ by
        have hs := σ.star_invTransformMat d (p.2.2 d) (σ.inv d (l d))
        rw [σ.inv_involutive] at hs
        simpa only [RCLike.star_def, Equiv.coe_fn_mk, ConjSymmInvolution.faceInv_apply] using hs
    · have hb := hB (σ.faceInv l) p.1 p.2.1; rw [σ.faceInv_involutive] at hb
      simpa only [RCLike.star_def, Equiv.coe_fn_mk] using hb
  exact Complex.conj_eq_iff_im.mp (by simpa only [RCLike.star_def] using hconj)

/-- Under slicewise conjugate symmetry, `realToComplexTensor (invTransformR L B) =
invTransformC L B`. -/
theorem ConjSymmInvolution.realToComplexTensor_invTransformR (σ : ConjSymmInvolution L)
    (hN : 3 ≤ N) (B : ComplexTensorSpace dims)
    (hB : ∀ k i j, star (faceSlice hN (WithLp.ofLp B) k i j) =
      faceSlice hN (WithLp.ofLp B) (σ.faceInv k) i j) :
    realToComplexTensor (invTransformR L B) = invTransformC L B := by
  ext idx; simp only [realToComplexTensor_apply, invTransformR_apply]
  exact Complex.ext rfl (σ.im_invTransformC_eq_zero hN B hB idx).symm

/-- Under slicewise conjugate symmetry, `transformR L (invTransformR L B) = B`. -/
theorem ConjSymmInvolution.transformR_invTransformR (σ : ConjSymmInvolution L) (hN : 3 ≤ N)
    (B : ComplexTensorSpace dims)
    (hB : ∀ k i j, star (faceSlice hN (WithLp.ofLp B) k i j) =
      faceSlice hN (WithLp.ofLp B) (σ.faceInv k) i j) :
    transformR L (invTransformR L B) = B := by
  rw [transformR_def, σ.realToComplexTensor_invTransformR hN B hB, transformC_invTransformC]

/-- Existence of a real preimage `A` with `realToComplexTensor A = invTransformC L B`. -/
theorem ConjSymmInvolution.exists_real_invTransformC (σ : ConjSymmInvolution L) (hN : 3 ≤ N)
    (B : ComplexTensorSpace dims)
    (hB : ∀ k i j, star (faceSlice hN (WithLp.ofLp B) k i j) =
      faceSlice hN (WithLp.ofLp B) (σ.faceInv k) i j) :
    ∃ A : TensorSpace dims, realToComplexTensor A = invTransformC L B :=
  ⟨invTransformR L B, σ.realToComplexTensor_invTransformR hN B hB⟩

end ConjSymmAPI

section CanonicalTransforms
variable {N : ℕ} {dims : Fin N → ℕ}

private lemma matrix_map_ofReal_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma matrix_map_ofReal_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma matrix_map_ofReal_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

/-- Real orthogonal higher-mode transform (covering identity, DCT, and orthogonal transforms). -/
def realOrthogonalTransform (scale : HigherMode N → ℝ) (hscale : ∀ d, 0 < scale d)
    (Q : (d : HigherMode N) → Matrix (Fin (dims d.1)) (Fin (dims d.1)) ℝ)
    (hQ_mul : ∀ d, Q d * (Q d)ᵀ = 1) (hQ_tmul : ∀ d, (Q d)ᵀ * Q d = 1) :
    ScaledUnitaryTransform dims where
  scale := scale
  scale_pos := hscale
  unitaryMat d := (Q d).map Complex.ofReal
  unitary_mul_conjTranspose d := by
    rw [matrix_map_ofReal_conjTranspose, matrix_map_ofReal_mul, hQ_mul d, matrix_map_ofReal_one]
  conjTranspose_mul_unitary d := by
    rw [matrix_map_ofReal_conjTranspose, matrix_map_ofReal_mul, hQ_tmul d, matrix_map_ofReal_one]

theorem compositeScale_realOrthogonalTransform_one
    (Q : (d : HigherMode N) → Matrix (Fin (dims d.1)) (Fin (dims d.1)) ℝ)
    (hQ_mul : ∀ d, Q d * (Q d)ᵀ = 1) (hQ_tmul : ∀ d, (Q d)ᵀ * Q d = 1) :
    (realOrthogonalTransform (fun _ ↦ 1) (fun _ ↦ zero_lt_one) Q hQ_mul hQ_tmul).compositeScale =
      1 := by simp [ScaledUnitaryTransform.compositeScale_def, realOrthogonalTransform]

/-- Every real orthogonal transform (in particular, DCT) is conjugate-symmetric with `inv = id`. -/
theorem isConjSymmetric_realOrthogonalTransform (scale : HigherMode N → ℝ)
    (hscale : ∀ d, 0 < scale d)
    (Q : (d : HigherMode N) → Matrix (Fin (dims d.1)) (Fin (dims d.1)) ℝ)
    (hQ_mul : ∀ d, Q d * (Q d)ᵀ = 1) (hQ_tmul : ∀ d, (Q d)ᵀ * Q d = 1) :
    IsConjSymmetric (realOrthogonalTransform scale hscale Q hQ_mul hQ_tmul) :=
  ⟨⟨fun _ ↦ id, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp [realOrthogonalTransform]⟩⟩

/-- Unnormalized DFT along higher modes $d \ge 2$:
$l_{n_d} = \sqrt{n_d}$ and $\mathbf{W}_{n_d} = \mathrm{dftMatrix}(n_d)$. -/
noncomputable def unnormalizedDFTTransform
    (hdim : ∀ d : HigherMode N, NeZero (dims d.1)) : ScaledUnitaryTransform dims where
  scale d := Real.sqrt (dims d.1)
  scale_pos d := by
    have := hdim d; exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos (dims d.1)))
  unitaryMat d := Matrix.dftMatrix (dims d.1)
  unitary_mul_conjTranspose d := by
    have := hdim d; exact Matrix.dftMatrix_mul_conjTranspose_self (dims d.1)
  conjTranspose_mul_unitary d := by
    have := hdim d; exact Matrix.dftMatrix_conjTranspose_mul_self (dims d.1)

/-- Composite scale of the unnormalized DFT: $l = \sqrt{\prod_{d = 3}^N n_d}$. -/
theorem compositeScale_unnormalizedDFTTransform
    (hdim : ∀ d : HigherMode N, NeZero (dims d.1)) :
    (unnormalizedDFTTransform hdim).compositeScale =
      Real.sqrt (∏ d : HigherMode N, (dims d.1 : ℝ)) := by
  rw [ScaledUnitaryTransform.compositeScale_def]
  exact (Real.sqrt_prod _ fun d _ ↦ Nat.cast_nonneg _).symm

private lemma star_dftMatrix_apply {n : ℕ} [NeZero n] (r j : Fin n) :
    star (Matrix.dftMatrix n r j) = Matrix.dftMatrix n (-r) j := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [Matrix.dftMatrix_apply, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← Complex.exp_conj]
  congr 1
  rw [show starRingEnd ℂ (-2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (n : ℂ)) =
      2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (n : ℂ) by
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]; ring]
  by_cases hr : (r : ℕ) = 0
  · obtain rfl : r = 0 := Fin.ext hr; simp
  · have hneg : ((-r : Fin n) : ℂ) = (n : ℂ) - (r : ℂ) := by
      have hrpos : 0 < (r : ℕ) := Nat.pos_of_ne_zero hr
      rw [Fin.val_neg' r, Nat.mod_eq_of_lt (by omega), Nat.cast_sub r.isLt.le]
    rw [hneg, show -2 * Real.pi * Complex.I * ((n : ℂ) - (r : ℂ)) * (j : ℂ) / (n : ℂ) =
        2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (n : ℂ) +
          ((-(j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hn]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The unnormalized DFT transform is conjugate-symmetric with frequency negation `r ↦ -r`. -/
theorem isConjSymmetric_unnormalizedDFTTransform
    (hdim : ∀ d : HigherMode N, NeZero (dims d.1)) :
    IsConjSymmetric (unnormalizedDFTTransform hdim) :=
  ⟨{ inv := fun d r ↦ @Neg.neg (Fin (dims d.1)) (by have := hdim d; infer_instance) r
     inv_involutive := fun d r ↦ by have := hdim d; exact neg_neg r
     star_unitaryMat := fun d r j ↦ by have := hdim d; exact star_dftMatrix_apply r j }⟩

end CanonicalTransforms

/-! ### 3. $\mathfrak{L}$-based tensor algebra (complex and real) -/

section TensorAlgebraOps
variable {N : ℕ} {dims : Fin N → ℕ}

private def faceCastEquiv (dims : Fin N → ℕ) (m₁ m₂ : ℕ) :
    FaceIdx (replaceFrontDims dims m₁ m₂) ≃ FaceIdx dims where
  toFun k d := Fin.cast (replaceFrontDims_higher dims m₁ m₂ d) (k d)
  invFun k d := Fin.cast (replaceFrontDims_higher dims m₁ m₂ d).symm (k d)
  left_inv k := by funext d; simp
  right_inv k := by funext d; simp

/-- Reindexed $n_1 \times n_2$ face slice on `replaceFrontDims dims n₁ n₂` indexed by
`FaceIdx dims`. -/
def frontFaceSlice {𝕜 : Type*} (hN : 3 ≤ N) {n₁ n₂ : ℕ}
    (A : TensorIdx (replaceFrontDims dims n₁ n₂) → 𝕜) (k : FaceIdx dims) :
    Matrix (Fin n₁) (Fin n₂) 𝕜 :=
  (faceSlice hN A ((faceCastEquiv dims n₁ n₂).symm k)).submatrix
    (Fin.cast (replaceFrontDims_zero hN dims n₁ n₂).symm)
    (Fin.cast (replaceFrontDims_one hN dims n₁ n₂).symm)

theorem frontFaceSlice_def {𝕜 : Type*} (hN : 3 ≤ N) {n₁ n₂ : ℕ}
    (A : TensorIdx (replaceFrontDims dims n₁ n₂) → 𝕜) (k : FaceIdx dims) :
    frontFaceSlice hN A k =
      (faceSlice hN A fun d ↦
          Fin.cast (replaceFrontDims_higher dims n₁ n₂ d).symm (k d)).submatrix
        (Fin.cast (replaceFrontDims_zero hN dims n₁ n₂).symm)
        (Fin.cast (replaceFrontDims_one hN dims n₁ n₂).symm) := by rfl

/-- Construct a tensor on `replaceFrontDims dims n₁ n₂` from $n_1 \times n_2$ slices indexed by
`FaceIdx dims`. -/
def ofFrontFaceSlices {𝕜 : Type*} (hN : 3 ≤ N) {n₁ n₂ : ℕ}
    (S : FaceIdx dims → Matrix (Fin n₁) (Fin n₂) 𝕜) :
    TensorIdx (replaceFrontDims dims n₁ n₂) → 𝕜 :=
  ofFaceSlices hN fun k ↦ (S (faceCastEquiv dims n₁ n₂ k)).submatrix
    (Fin.cast (replaceFrontDims_zero hN dims n₁ n₂))
    (Fin.cast (replaceFrontDims_one hN dims n₁ n₂))

@[simp] theorem frontFaceSlice_ofFrontFaceSlices {𝕜 : Type*} (hN : 3 ≤ N) {n₁ n₂ : ℕ}
    (S : FaceIdx dims → Matrix (Fin n₁) (Fin n₂) 𝕜) (k : FaceIdx dims) :
    frontFaceSlice hN (ofFrontFaceSlices hN S) k = S k := by
  ext i j; simp [frontFaceSlice, ofFrontFaceSlices]

@[simp] theorem ofFrontFaceSlices_frontFaceSlice {𝕜 : Type*} (hN : 3 ≤ N) {n₁ n₂ : ℕ}
    (A : TensorIdx (replaceFrontDims dims n₁ n₂) → 𝕜) :
    ofFrontFaceSlices hN (frontFaceSlice hN A) = A :=
  eq_of_faceSlice_eq hN fun _ ↦ by ext i j; simp [ofFrontFaceSlices, frontFaceSlice]

theorem eq_of_frontFaceSlice_eq {𝕜 : Type*} (hN : 3 ≤ N) {n₁ n₂ : ℕ}
    {A B : TensorIdx (replaceFrontDims dims n₁ n₂) → 𝕜}
    (h : ∀ k : FaceIdx dims, frontFaceSlice hN A k = frontFaceSlice hN B k) : A = B := by
  rw [← ofFrontFaceSlices_frontFaceSlice hN A, ← ofFrontFaceSlices_frontFaceSlice hN B]
  congr 1; funext k; exact h k

/-- Complex $\mathfrak{L}$-based tensor-tensor product
$\mathcal{A} *_{\mathfrak{L}} \mathcal{B} =
\mathfrak{L}^{-1}(\mathfrak{L}(\mathcal{A}) \Delta \mathfrak{L}(\mathcal{B}))$. -/
noncomputable def tProdC (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ m n₂ : ℕ}
    (A : ComplexTensorSpace (replaceFrontDims dims n₁ m))
    (B : ComplexTensorSpace (replaceFrontDims dims m n₂)) :
    ComplexTensorSpace (replaceFrontDims dims n₁ n₂) :=
  invTransformC (L.replaceFront n₁ n₂) (WithLp.toLp 2 (ofFrontFaceSlices hN fun k ↦
    frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ m) A)) k *
      frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront m n₂) B)) k))

theorem tProdC_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ m n₂ : ℕ}
    (A : ComplexTensorSpace (replaceFrontDims dims n₁ m))
    (B : ComplexTensorSpace (replaceFrontDims dims m n₂)) :
    tProdC hN L A B = invTransformC (L.replaceFront n₁ n₂) (WithLp.toLp 2 (ofFrontFaceSlices hN
      fun k ↦ frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ m) A)) k *
        frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront m n₂) B)) k)) := by rfl

theorem frontFaceSlice_transformC_tProdC (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    {n₁ m n₂ : ℕ} (A : ComplexTensorSpace (replaceFrontDims dims n₁ m))
    (B : ComplexTensorSpace (replaceFrontDims dims m n₂)) (k : FaceIdx dims) :
    frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) (tProdC hN L A B))) k =
      frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ m) A)) k *
        frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront m n₂) B)) k := by
  rw [tProdC_def hN L, transformC_invTransformC (L.replaceFront n₁ n₂), WithLp.ofLp_toLp,
    frontFaceSlice_ofFrontFaceSlices]

/-- Associativity of the complex $\mathfrak{L}$-based tensor-tensor product. -/
theorem tProdC_assoc (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ n₃ n₄ : ℕ}
    (A : ComplexTensorSpace (replaceFrontDims dims n₁ n₂))
    (B : ComplexTensorSpace (replaceFrontDims dims n₂ n₃))
    (C : ComplexTensorSpace (replaceFrontDims dims n₃ n₄)) :
    tProdC hN L (tProdC hN L A B) C = tProdC hN L A (tProdC hN L B C) := by
  apply transformC_injective (L.replaceFront n₁ n₄); apply WithLp.ofLp_injective 2
  refine eq_of_frontFaceSlice_eq hN fun k ↦ ?_
  simp only [frontFaceSlice_transformC_tProdC, Matrix.mul_assoc]

/-- Complex $\mathfrak{L}$-based conjugate transpose $\mathcal{A}^*$. -/
noncomputable def tConjTransposeC (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ : ℕ}
    (A : ComplexTensorSpace (replaceFrontDims dims n₁ n₂)) :
    ComplexTensorSpace (replaceFrontDims dims n₂ n₁) :=
  invTransformC (L.replaceFront n₂ n₁) (WithLp.toLp 2 (ofFrontFaceSlices hN fun k ↦
    (frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) A)) k)ᴴ))

theorem tConjTransposeC_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ : ℕ}
    (A : ComplexTensorSpace (replaceFrontDims dims n₁ n₂)) :
    tConjTransposeC hN L A = invTransformC (L.replaceFront n₂ n₁) (WithLp.toLp 2 (ofFrontFaceSlices
      hN fun k ↦ (frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) A)) k)ᴴ)) :=
  by rfl

theorem frontFaceSlice_transformC_tConjTransposeC (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    {n₁ n₂ : ℕ} (A : ComplexTensorSpace (replaceFrontDims dims n₁ n₂)) (k : FaceIdx dims) :
    frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₂ n₁) (tConjTransposeC hN L A))) k =
      (frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) A)) k)ᴴ := by
  rw [tConjTransposeC_def hN L, transformC_invTransformC (L.replaceFront n₂ n₁), WithLp.ofLp_toLp,
    frontFaceSlice_ofFrontFaceSlices]

/-- Complex $\mathfrak{L}$-based identity tensor $\mathcal{I}$. -/
noncomputable def tIdC (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (n : ℕ) :
    ComplexTensorSpace (replaceFrontDims dims n n) :=
  invTransformC (L.replaceFront n n)
    (WithLp.toLp 2 (ofFrontFaceSlices hN fun _ : FaceIdx dims ↦ (1 : Matrix (Fin n) (Fin n) ℂ)))

theorem tIdC_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (n : ℕ) :
    tIdC hN L n = invTransformC (L.replaceFront n n) (WithLp.toLp 2 (ofFrontFaceSlices hN
      fun _ : FaceIdx dims ↦ (1 : Matrix (Fin n) (Fin n) ℂ))) := by rfl

theorem frontFaceSlice_transformC_tIdC (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (n : ℕ)
    (k : FaceIdx dims) :
    frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n n) (tIdC hN L n))) k = 1 := by
  rw [tIdC_def hN L, transformC_invTransformC (L.replaceFront n n), WithLp.ofLp_toLp,
    frontFaceSlice_ofFrontFaceSlices]

/-- Complex $\mathfrak{L}$-orthogonality:
$\mathcal{U}^* *_{\mathfrak{L}} \mathcal{U} = \mathcal{U} *_{\mathfrak{L}} \mathcal{U}^* =
\mathcal{I}$. -/
def IsTOrthogonalC (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n : ℕ}
    (U : ComplexTensorSpace (replaceFrontDims dims n n)) : Prop :=
  tProdC hN L (tConjTransposeC hN L U) U = tIdC hN L n ∧
    tProdC hN L U (tConjTransposeC hN L U) = tIdC hN L n

theorem isTOrthogonalC_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n : ℕ}
    (U : ComplexTensorSpace (replaceFrontDims dims n n)) :
    IsTOrthogonalC hN L U = (tProdC hN L (tConjTransposeC hN L U) U = tIdC hN L n ∧
      tProdC hN L U (tConjTransposeC hN L U) = tIdC hN L n) := by rfl

/-- Characterization of $\mathfrak{L}$-orthogonality by slicewise unitarity in the transform
domain. -/
theorem isTOrthogonalC_iff_faceSlice_unitary (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n : ℕ}
    (U : ComplexTensorSpace (replaceFrontDims dims n n)) :
    IsTOrthogonalC hN L U ↔ ∀ k : FaceIdx dims,
      let M := frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n n) U)) k
      Mᴴ * M = 1 ∧ M * Mᴴ = 1 := by
  constructor
  · rintro ⟨h1, h2⟩ k
    let f := fun X ↦ frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n n) X)) k
    have h1' := congrArg f h1; have h2' := congrArg f h2
    simp only [f, frontFaceSlice_transformC_tProdC, frontFaceSlice_transformC_tConjTransposeC,
      frontFaceSlice_transformC_tIdC] at h1' h2'
    exact ⟨h1', h2'⟩
  · intro h; constructor <;>
    · apply transformC_injective (L.replaceFront n n); apply WithLp.ofLp_injective 2
      refine eq_of_frontFaceSlice_eq hN fun k ↦ ?_
      simp only [frontFaceSlice_transformC_tProdC, frontFaceSlice_transformC_tConjTransposeC,
        frontFaceSlice_transformC_tIdC]
      first | exact (h k).1 | exact (h k).2

/-- A complex tensor is *f-diagonal* if every face slice vanishes off the main diagonal. -/
def IsFDiagonalC (hN : 3 ≤ N) {n₁ n₂ : ℕ}
    (S : ComplexTensorSpace (replaceFrontDims dims n₁ n₂)) : Prop :=
  ∀ (k : FaceIdx (replaceFrontDims dims n₁ n₂))
    (i : Fin (replaceFrontDims dims n₁ n₂ ⟨0, by omega⟩))
    (j : Fin (replaceFrontDims dims n₁ n₂ ⟨1, by omega⟩)),
    i.1 ≠ j.1 → faceSlice hN (WithLp.ofLp S) k i j = 0

theorem isFDiagonalC_def (hN : 3 ≤ N) {n₁ n₂ : ℕ}
    (S : ComplexTensorSpace (replaceFrontDims dims n₁ n₂)) :
    IsFDiagonalC hN S = ∀ (k : FaceIdx (replaceFrontDims dims n₁ n₂))
      (i : Fin (replaceFrontDims dims n₁ n₂ ⟨0, by omega⟩))
      (j : Fin (replaceFrontDims dims n₁ n₂ ⟨1, by omega⟩)),
      i.1 ≠ j.1 → faceSlice hN (WithLp.ofLp S) k i j = 0 := by rfl

/-- f-diagonality is preserved and reflected by every higher-mode transform $\mathfrak{L}$. -/
theorem isFDiagonalC_iff_transformC (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ : ℕ}
    (S : ComplexTensorSpace (replaceFrontDims dims n₁ n₂)) :
    IsFDiagonalC hN S ↔ IsFDiagonalC hN (transformC (L.replaceFront n₁ n₂) S) := by
  constructor
  · intro hS k i j hij; rw [faceSlice_transformC_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hS l i j hij, mul_zero]
  · intro hS k i j hij
    rw [← invTransformC_transformC (L.replaceFront n₁ n₂) S, faceSlice_invTransformC_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hS l i j hij, mul_zero]

/-- Real $\mathfrak{L}$-based tensor-tensor product. -/
noncomputable def tProdR (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ m n₂ : ℕ}
    (A : TensorSpace (replaceFrontDims dims n₁ m))
    (B : TensorSpace (replaceFrontDims dims m n₂)) :
    TensorSpace (replaceFrontDims dims n₁ n₂) :=
  WithLp.toLp 2 fun idx ↦ (tProdC hN L (realToComplexTensor A) (realToComplexTensor B) idx).re

theorem tProdR_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ m n₂ : ℕ}
    (A : TensorSpace (replaceFrontDims dims n₁ m))
    (B : TensorSpace (replaceFrontDims dims m n₂)) :
    tProdR hN L A B = WithLp.toLp 2 fun idx ↦
      (tProdC hN L (realToComplexTensor A) (realToComplexTensor B) idx).re := by rfl

/-- Real $\mathfrak{L}$-based conjugate transpose. -/
noncomputable def tConjTransposeR (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ : ℕ}
    (A : TensorSpace (replaceFrontDims dims n₁ n₂)) :
    TensorSpace (replaceFrontDims dims n₂ n₁) :=
  WithLp.toLp 2 fun idx ↦ (tConjTransposeC hN L (realToComplexTensor A) idx).re

theorem tConjTransposeR_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ : ℕ}
    (A : TensorSpace (replaceFrontDims dims n₁ n₂)) :
    tConjTransposeR hN L A = WithLp.toLp 2 fun idx ↦
      (tConjTransposeC hN L (realToComplexTensor A) idx).re := by rfl

/-- Real $\mathfrak{L}$-based identity tensor. -/
noncomputable def tIdR (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (n : ℕ) :
    TensorSpace (replaceFrontDims dims n n) :=
  WithLp.toLp 2 fun idx ↦ (tIdC hN L n idx).re

theorem tIdR_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (n : ℕ) :
    tIdR hN L n = WithLp.toLp 2 fun idx ↦ (tIdC hN L n idx).re := by rfl

/-- Real $\mathfrak{L}$-orthogonality. -/
def IsTOrthogonalR (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n : ℕ}
    (U : TensorSpace (replaceFrontDims dims n n)) : Prop :=
  tProdR hN L (tConjTransposeR hN L U) U = tIdR hN L n ∧
    tProdR hN L U (tConjTransposeR hN L U) = tIdR hN L n

theorem isTOrthogonalR_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n : ℕ}
    (U : TensorSpace (replaceFrontDims dims n n)) :
    IsTOrthogonalR hN L U = (tProdR hN L (tConjTransposeR hN L U) U = tIdR hN L n ∧
      tProdR hN L U (tConjTransposeR hN L U) = tIdR hN L n) := by rfl

/-- A real tensor is *f-diagonal* if every face slice vanishes off the main diagonal. -/
def IsFDiagonalR (hN : 3 ≤ N) {n₁ n₂ : ℕ}
    (S : TensorSpace (replaceFrontDims dims n₁ n₂)) : Prop :=
  ∀ (k : FaceIdx (replaceFrontDims dims n₁ n₂))
    (i : Fin (replaceFrontDims dims n₁ n₂ ⟨0, by omega⟩))
    (j : Fin (replaceFrontDims dims n₁ n₂ ⟨1, by omega⟩)),
    i.1 ≠ j.1 → faceSlice hN (WithLp.ofLp S) k i j = 0

theorem isFDiagonalR_def (hN : 3 ≤ N) {n₁ n₂ : ℕ}
    (S : TensorSpace (replaceFrontDims dims n₁ n₂)) :
    IsFDiagonalR hN S = ∀ (k : FaceIdx (replaceFrontDims dims n₁ n₂))
      (i : Fin (replaceFrontDims dims n₁ n₂ ⟨0, by omega⟩))
      (j : Fin (replaceFrontDims dims n₁ n₂ ⟨1, by omega⟩)),
      i.1 ≠ j.1 → faceSlice hN (WithLp.ofLp S) k i j = 0 := by rfl

private lemma star_frontFaceSlice_transformR {L : ScaledUnitaryTransform dims}
    (σ : ConjSymmInvolution L) (hN : 3 ≤ N) {m₁ m₂ : ℕ}
    (A : TensorSpace (replaceFrontDims dims m₁ m₂)) (k : FaceIdx dims) :
    (frontFaceSlice hN (WithLp.ofLp (transformR (L.replaceFront m₁ m₂) A)) k).map (starRingEnd ℂ) =
      frontFaceSlice hN (WithLp.ofLp (transformR (L.replaceFront m₁ m₂) A)) (σ.faceInv k) := by
  ext i j
  have h := (σ.replaceFront m₁ m₂).star_faceSlice_transformR hN A
    ((faceCastEquiv dims m₁ m₂).symm k)
    (Fin.cast (replaceFrontDims_zero hN dims m₁ m₂).symm i)
    (Fin.cast (replaceFrontDims_one hN dims m₁ m₂).symm j)
  have hinv : (σ.replaceFront m₁ m₂).faceInv ((faceCastEquiv dims m₁ m₂).symm k) =
      (faceCastEquiv dims m₁ m₂).symm (σ.faceInv k) := by
    funext d; simp [faceCastEquiv, ConjSymmInvolution.replaceFront]
  rw [hinv] at h
  simpa only [frontFaceSlice, Matrix.map_apply, Matrix.submatrix_apply, RCLike.star_def] using h

private lemma realToComplexTensor_invTransformR_ofFrontFaceSlices {L : ScaledUnitaryTransform dims}
    (σ : ConjSymmInvolution L) (hN : 3 ≤ N) {m₁ m₂ : ℕ}
    (F : FaceIdx dims → Matrix (Fin m₁) (Fin m₂) ℂ)
    (hF : ∀ k, (F k).map (starRingEnd ℂ) = F (σ.faceInv k)) :
    realToComplexTensor (invTransformR (L.replaceFront m₁ m₂)
        (WithLp.toLp 2 (ofFrontFaceSlices hN F))) =
      invTransformC (L.replaceFront m₁ m₂) (WithLp.toLp 2 (ofFrontFaceSlices hN F)) :=
  (σ.replaceFront m₁ m₂).realToComplexTensor_invTransformR hN _ fun k i j ↦ by
    have hinv : faceCastEquiv dims m₁ m₂ ((σ.replaceFront m₁ m₂).faceInv k) =
        σ.faceInv (faceCastEquiv dims m₁ m₂ k) := by
      funext d; simp [faceCastEquiv, ConjSymmInvolution.replaceFront]
    simp only [ofFrontFaceSlices, faceSlice_ofFaceSlices, Matrix.submatrix_apply, hinv]
    exact congrFun (congrFun (hF (faceCastEquiv dims m₁ m₂ k)) _) _

/-- For conjugate-symmetric `L`, `tProdR` agrees with `tProdC` under `realToComplexTensor`. -/
theorem realToComplexTensor_tProdR (hN : 3 ≤ N) {L : ScaledUnitaryTransform dims}
    (hL : IsConjSymmetric L) {n₁ m n₂ : ℕ}
    (A : TensorSpace (replaceFrontDims dims n₁ m))
    (B : TensorSpace (replaceFrontDims dims m n₂)) :
    realToComplexTensor (tProdR hN L A B) =
      tProdC hN L (realToComplexTensor A) (realToComplexTensor B) := by
  rcases hL with ⟨σ⟩
  refine realToComplexTensor_invTransformR_ofFrontFaceSlices σ hN _ fun k ↦ ?_
  rw [Matrix.map_mul (f := starRingEnd ℂ), ← transformR_def, ← transformR_def,
    star_frontFaceSlice_transformR σ hN A k, star_frontFaceSlice_transformR σ hN B k]

/-- For conjugate-symmetric `L`, `tConjTransposeR` agrees with `tConjTransposeC` under
`realToComplexTensor`. -/
theorem realToComplexTensor_tConjTransposeR (hN : 3 ≤ N) {L : ScaledUnitaryTransform dims}
    (hL : IsConjSymmetric L) {n₁ n₂ : ℕ}
    (A : TensorSpace (replaceFrontDims dims n₁ n₂)) :
    realToComplexTensor (tConjTransposeR hN L A) =
      tConjTransposeC hN L (realToComplexTensor A) := by
  rcases hL with ⟨σ⟩
  refine realToComplexTensor_invTransformR_ofFrontFaceSlices σ hN _ fun k ↦ ?_
  ext i j
  have h := congrFun (congrFun (star_frontFaceSlice_transformR σ hN A k) j) i
  simp only [Matrix.map_apply, Matrix.conjTranspose_apply, transformR_def, RCLike.star_def] at h ⊢
  simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply] using congrArg (starRingEnd ℂ) h

/-- For conjugate-symmetric `L`, `tIdR` agrees with `tIdC` under `realToComplexTensor`. -/
theorem realToComplexTensor_tIdR (hN : 3 ≤ N) {L : ScaledUnitaryTransform dims}
    (hL : IsConjSymmetric L) (n : ℕ) : realToComplexTensor (tIdR hN L n) = tIdC hN L n := by
  rcases hL with ⟨σ⟩
  refine realToComplexTensor_invTransformR_ofFrontFaceSlices σ hN _ fun _ ↦ ?_
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem realToComplexTensor_injective {dims' : Fin N → ℕ} :
    Function.Injective (realToComplexTensor (dims := dims')) := fun _ _ h ↦ by
  ext idx
  simpa only [realToComplexTensor_apply, Complex.ofReal_re] using
    congrArg (fun X : ComplexTensorSpace dims' ↦ (X idx).re) h

theorem isTOrthogonalR_iff_isTOrthogonalC (hN : 3 ≤ N) {L : ScaledUnitaryTransform dims}
    (hL : IsConjSymmetric L) {n : ℕ} (U : TensorSpace (replaceFrontDims dims n n)) :
    IsTOrthogonalR hN L U ↔ IsTOrthogonalC hN L (realToComplexTensor U) := by
  rw [isTOrthogonalR_def, isTOrthogonalC_def, ← realToComplexTensor_injective.eq_iff,
    ← realToComplexTensor_injective.eq_iff, realToComplexTensor_tProdR hN hL,
    realToComplexTensor_tProdR hN hL, realToComplexTensor_tConjTransposeR hN hL,
    realToComplexTensor_tIdR hN hL]

theorem isFDiagonalR_iff_isFDiagonalC (hN : 3 ≤ N) {n₁ n₂ : ℕ}
    (S : TensorSpace (replaceFrontDims dims n₁ n₂)) :
    IsFDiagonalR hN S ↔ IsFDiagonalC hN (realToComplexTensor S) := by
  simp only [isFDiagonalR_def, isFDiagonalC_def, faceSlice_apply, realToComplexTensor_apply,
    Complex.ofReal_eq_zero]

end TensorAlgebraOps

/-! ### 4. Complex and real $\mathfrak{L}$-based t-SVD -/

section TSVDSliceHelpers

private def diagRectC {m n : ℕ} (s : Fin (min m n) → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if h : i.1 = j.1 then s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0

private lemma toEuclideanLin_coord {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin m) (Fin n) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) :
    Matrix.toEuclideanLin A x i = (A *ᵥ WithLp.ofLp x) i := rfl

private lemma toEuclideanLin_comp_apply {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin p)) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) = Matrix.toEuclideanLin (A * B) x := by
  ext i; change (A *ᵥ (B *ᵥ WithLp.ofLp x)) i = ((A * B) *ᵥ WithLp.ofLp x) i
  rw [Matrix.mulVec_mulVec]

private theorem exists_complex_matrix_svd {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (U : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin n) (Fin n) ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
        M = U * diagRectC (fun k : Fin (min m n) ↦
          ((Matrix.toEuclideanLin M).singularValues k : ℂ)) * Vᴴ := by
  let e := EuclideanSpace.basisFun (Fin n) ℂ; let f := EuclideanSpace.basisFun (Fin m) ℂ
  obtain ⟨U₀, V₀, hM⟩ :=
    (Matrix.toEuclideanLin M).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let U := U₀.toMatrix f.toBasis f.toBasis; let V₁ := V₀.toMatrix e.toBasis e.toBasis
  have hUmem := U₀.toMatrix_mem_unitaryGroup f f; have hV₁mem := V₀.toMatrix_mem_unitaryGroup e e
  have hsigma : Matrix.of (fun (j : Fin m) (i : Fin n) ↦
      if (j : ℕ) = i then ((Matrix.toEuclideanLin M).singularValues i : ℂ) else 0) =
      diagRectC fun k : Fin (min m n) ↦ ((Matrix.toEuclideanLin M).singularValues k : ℂ) := by
    ext j i; simp only [Matrix.of_apply, diagRectC]
    split_ifs with h
    · exact congrArg (fun t : ℕ ↦ ((Matrix.toEuclideanLin M).singularValues t : ℂ)) h.symm
    · rfl
  have hM' : Matrix.toEuclideanLin M = U₀.toLinearEquiv.toLinearMap ∘ₗ
      Matrix.toLin e.toBasis f.toBasis
        (diagRectC fun k : Fin (min m n) ↦ ((Matrix.toEuclideanLin M).singularValues k : ℂ)) ∘ₗ
      V₀.toLinearEquiv.toLinearMap := by rw [← hsigma]; exact hM
  have hMeq : M = U * diagRectC (fun k : Fin (min m n) ↦
      ((Matrix.toEuclideanLin M).singularValues k : ℂ)) * (V₁ᴴ)ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
    simpa only [e, f, U, V₁, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
      LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
      LinearMap.toMatrix_toLin, Matrix.mul_assoc] using
      congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hM'
  have hV1 : V₁ * V₁ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hV₁mem
  have hV2 : V₁ᴴ * V₁ = 1 := (Matrix.mem_unitaryGroup_iff').mp hV₁mem
  exact ⟨U, V₁ᴴ, (Matrix.mem_unitaryGroup_iff').mp hUmem, (Matrix.mem_unitaryGroup_iff).mp hUmem,
    by simpa only [Matrix.conjTranspose_conjTranspose] using hV1,
    by simpa only [Matrix.conjTranspose_conjTranspose] using hV2, hMeq⟩

/-- Common singular-value equality for a matrix `N` whose Gram matrix `Nᴴ * N` is intertwined with
`Mᴴ * M` by an entrywise ring homomorphism `φ : 𝕜 →+* ℂ` preserving inner products up to `φ`. -/
private theorem singularValues_eq_of_map {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (φ : 𝕜 →+* ℂ) (hφ_re : ∀ r : ℝ, φ (algebraMap ℝ 𝕜 r) = (r : ℂ))
    (hφ_star : ∀ z : 𝕜, φ (star z) = star (φ z)) (M : Matrix (Fin m) (Fin n) 𝕜) :
    (Matrix.toEuclideanLin (M.map φ)).singularValues =
      (Matrix.toEuclideanLin M).singularValues := by
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) =
      Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) := by simp [finrank_euclideanSpace]
  ext k; by_cases hk : k < Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n))
  · have : Nonempty (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)))) := ⟨⟨k, hk⟩⟩
    let Φ : EuclideanSpace 𝕜 (Fin n) → EuclideanSpace ℂ (Fin n) :=
      fun x ↦ WithLp.toLp 2 fun j ↦ φ (x j)
    let bv := fun r : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n))) ↦
      Φ ((Matrix.toEuclideanLin M).rightSingularBasis r)
    have hortho : Orthonormal ℂ bv := by
      rw [orthonormal_iff_ite]; intro k₁ k₂
      have hinner : ∀ u v : EuclideanSpace 𝕜 (Fin n), ⟪Φ u, Φ v⟫_ℂ = φ ⟪u, v⟫_𝕜 := fun u v ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, Φ, map_sum, map_mul, ← RCLike.star_def,
          hφ_star]
      rw [hinner]; by_cases h : k₁ = k₂
      · subst h; rw [inner_self_eq_norm_sq_to_K,
          ((Matrix.toEuclideanLin M).rightSingularBasis.orthonormal).1 k₁]; simp
      · simp [h, ((Matrix.toEuclideanLin M).rightSingularBasis.orthonormal).2 h]
    let b0 := basisOfOrthonormalOfCardEqFinrank hortho (by rw [Fintype.card_fin, hfin])
    let b : OrthonormalBasis (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)))) ℂ
        (EuclideanSpace ℂ (Fin n)) := b0.toOrthonormalBasis (by
      rw [show (⇑b0) = bv from funext fun r ↦ by simp [b0]]; exact hortho)
    have hgram : (M.map φ)ᴴ * M.map φ = (Mᴴ * M).map φ := by
      ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, map_sum,
        map_mul, hφ_star]
    have heig : ∀ r, (LinearMap.adjoint (Matrix.toEuclideanLin (M.map φ)) ∘ₗ
        Matrix.toEuclideanLin (M.map φ)) (b r) =
          (((Matrix.toEuclideanLin M).singularValues r ^ 2 : ℝ) : ℂ) • b r := fun r ↦ by
      have hbr : b r = bv r := by simp [b, b0]
      rw [hbr, LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        toEuclideanLin_comp_apply, hgram]
      have hMeig := (Matrix.toEuclideanLin M).adjoint_comp_self_rightSingularBasis r
      rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        toEuclideanLin_comp_apply] at hMeig
      ext j
      have hcoord := congrArg (fun v : EuclideanSpace 𝕜 (Fin n) ↦ φ (v j)) hMeig
      rw [toEuclideanLin_coord, Matrix.mulVec, dotProduct]
      simpa only [bv, Φ, toEuclideanLin_coord, Matrix.mulVec, dotProduct, Matrix.map_apply,
        PiLp.smul_apply, smul_eq_mul, map_sum, map_mul, RCLike.ofReal_eq_complex_ofReal,
        ← Algebra.algebraMap_eq_smul_one, hφ_re] using hcoord
    let T := Matrix.toEuclideanLin (M.map φ)
    have hsq := T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b
      (fun _ _ hab ↦ (Matrix.toEuclideanLin M).sq_singularValues_antitone hab) heig ⟨k, hk⟩
    exact (sq_eq_sq₀ (T.singularValues_nonneg k)
      ((Matrix.toEuclideanLin M).singularValues_nonneg k)).mp hsq
  · have hge := not_lt.mp hk
    rw [LinearMap.singularValues_of_finrank_le _ (hfin.symm ▸ hge),
      LinearMap.singularValues_of_finrank_le _ hge]

private theorem exists_real_matrix_svd_complex {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin n) (Fin n) ℂ),
      U.map (starRingEnd ℂ) = U ∧ V.map (starRingEnd ℂ) = V ∧
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      R.map Complex.ofReal = U * diagRectC (fun k : Fin (min m n) ↦
        ((Matrix.toEuclideanLin (R.map Complex.ofReal)).singularValues k : ℂ)) * Vᴴ := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD R
  have hsv : (Matrix.toEuclideanLin (R.map Complex.ofReal)).singularValues =
      (Matrix.toEuclideanLin R).singularValues :=
    singularValues_eq_of_map Complex.ofRealHom (fun _ ↦ rfl) (fun _ ↦ by simp) R
  have hS : D.sigmaMatrix.map Complex.ofReal = diagRectC fun k : Fin (min m n) ↦
      ((Matrix.toEuclideanLin (R.map Complex.ofReal)).singularValues k : ℂ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.FullSVD.sigmaMatrix_apply, diagRectC, Matrix.of_apply]
    split_ifs with h
    · rw [hD.singularValues_eq, hsv]
    · simp
  refine ⟨D.U.map Complex.ofReal, D.V.map Complex.ofReal, by ext i j; simp, by ext i j; simp,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [matrix_map_ofReal_conjTranspose, matrix_map_ofReal_mul,
      (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1, matrix_map_ofReal_one]
  · rw [matrix_map_ofReal_conjTranspose, matrix_map_ofReal_mul,
      (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hD.1, matrix_map_ofReal_one]
  · rw [matrix_map_ofReal_conjTranspose, matrix_map_ofReal_mul,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1, matrix_map_ofReal_one]
  · rw [matrix_map_ofReal_conjTranspose, matrix_map_ofReal_mul,
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hD.2.1, matrix_map_ofReal_one]
  · rw [← hS, matrix_map_ofReal_conjTranspose, matrix_map_ofReal_mul, matrix_map_ofReal_mul]
    exact congrArg (Matrix.map · Complex.ofReal) hD.2.2.2.2

end TSVDSliceHelpers

section TSVDTheorems
variable {N : ℕ} {dims : Fin N → ℕ}

/-- **Complex t-SVD (Theorem t-SVD over $\mathbb{C}$)**: for any scaled-unitary transform
$\mathfrak{L}$ and complex tensor $\mathcal{A}$ on `replaceFrontDims dims n₁ n₂`, there exist
$\mathfrak{L}$-orthogonal $\mathcal{U}, \mathcal{V}$ and f-diagonal $\mathcal{S}$ with
$\mathcal{A} = \mathcal{U} *_{\mathfrak{L}} \mathcal{S} *_{\mathfrak{L}} \mathcal{V}^*$ whose
transform-domain diagonal entries equal the singular values of the transform face slices. -/
theorem exists_tSVD_complex (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) {n₁ n₂ : ℕ}
    (A : ComplexTensorSpace (replaceFrontDims dims n₁ n₂)) :
    ∃ (U : ComplexTensorSpace (replaceFrontDims dims n₁ n₁))
      (S : ComplexTensorSpace (replaceFrontDims dims n₁ n₂))
      (V : ComplexTensorSpace (replaceFrontDims dims n₂ n₂)),
      IsTOrthogonalC hN L U ∧ IsTOrthogonalC hN L V ∧ IsFDiagonalC hN S ∧
      A = tProdC hN L (tProdC hN L U S) (tConjTransposeC hN L V) ∧
      ∀ (k : FaceIdx dims) (i : Fin (min n₁ n₂)),
        frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) S)) k
            (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i) =
          ((Matrix.toEuclideanLin (frontFaceSlice hN
              (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) A)) k)).singularValues i : ℂ) := by
  let Ahat k := frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂) A)) k
  let hsvd k := exists_complex_matrix_svd (Ahat k)
  let Uhat k := (hsvd k).choose; let Vhat k := (hsvd k).choose_spec.choose
  let Shat k := diagRectC fun i : Fin (min n₁ n₂) ↦
    ((Matrix.toEuclideanLin (Ahat k)).singularValues i : ℂ)
  have hspec k := (hsvd k).choose_spec.choose_spec
  let U := invTransformC (L.replaceFront n₁ n₁) (WithLp.toLp 2 (ofFrontFaceSlices hN Uhat))
  let S := invTransformC (L.replaceFront n₁ n₂) (WithLp.toLp 2 (ofFrontFaceSlices hN Shat))
  let V := invTransformC (L.replaceFront n₂ n₂) (WithLp.toLp 2 (ofFrontFaceSlices hN Vhat))
  refine ⟨U, S, V, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isTOrthogonalC_iff_faceSlice_unitary]
    exact fun k ↦ by simpa [U] using ⟨(hspec k).1, (hspec k).2.1⟩
  · rw [isTOrthogonalC_iff_faceSlice_unitary]
    exact fun k ↦ by simpa [V] using ⟨(hspec k).2.2.1, (hspec k).2.2.2.1⟩
  · rw [isFDiagonalC_iff_transformC hN L]
    intro k i j hij
    simp only [S, transformC_invTransformC, WithLp.ofLp_toLp, ofFrontFaceSlices,
      faceSlice_ofFaceSlices, Matrix.submatrix_apply, Shat, diagRectC, Matrix.of_apply,
      Fin.val_cast, hij, ↓reduceDIte]
  · apply transformC_injective (L.replaceFront n₁ n₂); apply WithLp.ofLp_injective 2
    refine eq_of_frontFaceSlice_eq hN fun k ↦ ?_
    simp only [frontFaceSlice_transformC_tProdC, frontFaceSlice_transformC_tConjTransposeC,
      U, S, V, transformC_invTransformC, WithLp.ofLp_toLp, frontFaceSlice_ofFrontFaceSlices]
    exact (hspec k).2.2.2.2
  · intro k i; simp [S, Shat, diagRectC, Ahat]

private theorem exists_symm_slice_svd {N n₁ n₂ : ℕ} {dims : Fin N → ℕ}
    (inv : FaceIdx dims → FaceIdx dims) (hinv : ∀ k, inv (inv k) = k)
    (Ahat : FaceIdx dims → Matrix (Fin n₁) (Fin n₂) ℂ)
    (hAhat : ∀ k, (Ahat k).map (starRingEnd ℂ) = Ahat (inv k)) :
    ∃ (Uhat : FaceIdx dims → Matrix (Fin n₁) (Fin n₁) ℂ)
      (Vhat : FaceIdx dims → Matrix (Fin n₂) (Fin n₂) ℂ),
      (∀ k, (Uhat k).map (starRingEnd ℂ) = Uhat (inv k)) ∧
      (∀ k, (Vhat k).map (starRingEnd ℂ) = Vhat (inv k)) ∧
      ∀ k, (Uhat k)ᴴ * Uhat k = 1 ∧ Uhat k * (Uhat k)ᴴ = 1 ∧
        (Vhat k)ᴴ * Vhat k = 1 ∧ Vhat k * (Vhat k)ᴴ = 1 ∧
        Ahat k = Uhat k * diagRectC (fun i : Fin (min n₁ n₂) ↦
          ((Matrix.toEuclideanLin (Ahat k)).singularValues i : ℂ)) * (Vhat k)ᴴ := by
  classical
  let Shat k := diagRectC fun i : Fin (min n₁ n₂) ↦
    ((Matrix.toEuclideanLin (Ahat k)).singularValues i : ℂ)
  have hS_symm k : (Shat k).map (starRingEnd ℂ) = Shat (inv k) := by
    have hsv : (Matrix.toEuclideanLin (Ahat (inv k))).singularValues =
        (Matrix.toEuclideanLin (Ahat k)).singularValues := by
      rw [← hAhat k]
      exact singularValues_eq_of_map (starRingEnd ℂ) (fun _ ↦ by simp) (fun _ ↦ by simp) (Ahat k)
    ext i j; simp only [Shat, diagRectC, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp [hsv]
  have hct : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ),
      (M.map (starRingEnd ℂ))ᴴ = Mᴴ.map (starRingEnd ℂ) := fun _ ↦ by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hone : ∀ {p : ℕ}, (1 : Matrix (Fin p) (Fin p) ℂ).map (starRingEnd ℂ) = 1 := fun {p} ↦ by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hreal_ex (k : FaceIdx dims) :
      ∃ p : Matrix (Fin n₁) (Fin n₁) ℂ × Matrix (Fin n₂) (Fin n₂) ℂ,
        p.1.map (starRingEnd ℂ) = p.1 ∧ p.2.map (starRingEnd ℂ) = p.2 ∧
        p.1ᴴ * p.1 = 1 ∧ p.1 * p.1ᴴ = 1 ∧ p.2ᴴ * p.2 = 1 ∧ p.2 * p.2ᴴ = 1 ∧
        ((Ahat k).map Complex.re).map Complex.ofReal = p.1 * diagRectC (fun i : Fin (min n₁ n₂) ↦
          ((Matrix.toEuclideanLin (((Ahat k).map Complex.re).map Complex.ofReal)).singularValues i :
            ℂ)) * p.2ᴴ := by
    obtain ⟨U, V, h⟩ := exists_real_matrix_svd_complex ((Ahat k).map Complex.re); exact ⟨(U, V), h⟩
  have hcplx_ex (k : FaceIdx dims) :
      ∃ p : Matrix (Fin n₁) (Fin n₁) ℂ × Matrix (Fin n₂) (Fin n₂) ℂ,
        p.1ᴴ * p.1 = 1 ∧ p.1 * p.1ᴴ = 1 ∧ p.2ᴴ * p.2 = 1 ∧ p.2 * p.2ᴴ = 1 ∧
        Ahat k = p.1 * Shat k * p.2ᴴ := by
    obtain ⟨U, V, h⟩ := exists_complex_matrix_svd (Ahat k); exact ⟨(U, V), h⟩
  let ord := Fintype.equivFin (FaceIdx dims)
  let rU k := (hreal_ex k).choose.1; let rV k := (hreal_ex k).choose.2
  let cU k := (hcplx_ex k).choose.1; let cV k := (hcplx_ex k).choose.2
  have hrspec k := (hreal_ex k).choose_spec; have hcspec k := (hcplx_ex k).choose_spec
  let Uhat k := if inv k = k then rU k else if ord k < ord (inv k) then cU k
    else (cU (inv k)).map (starRingEnd ℂ)
  let Vhat k := if inv k = k then rV k else if ord k < ord (inv k) then cV k
    else (cV (inv k)).map (starRingEnd ℂ)
  have hpick : ∀ {p : ℕ} (F G : FaceIdx dims → Matrix (Fin p) (Fin p) ℂ),
      (∀ k, (G k).map (starRingEnd ℂ) = G k) →
      ∀ k, (if inv k = k then G k else if ord k < ord (inv k) then F k
          else (F (inv k)).map (starRingEnd ℂ)).map (starRingEnd ℂ) =
        if inv (inv k) = inv k then G (inv k) else if ord (inv k) < ord (inv (inv k))
          then F (inv k) else (F (inv (inv k))).map (starRingEnd ℂ) := by
    intro p F G hG k; by_cases hfix : inv k = k
    · simp only [hfix, ↓reduceIte]; exact hG k
    · have hne : ord k ≠ ord (inv k) := fun h ↦ hfix (ord.injective h).symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [hfix, hlt, ↓reduceIte, hinv, Ne.symm hfix, not_lt.mpr hlt.le]
      · simp only [hfix, not_lt.mpr hgt.le, ↓reduceIte, hinv, Ne.symm hfix, hgt]; ext i j; simp
  refine ⟨Uhat, Vhat, hpick cU rU (fun k ↦ (hrspec k).1), hpick cV rV (fun k ↦ (hrspec k).2.1),
    fun k ↦ ?_⟩
  by_cases hfix : inv k = k
  · have hreal : ((Ahat k).map Complex.re).map Complex.ofReal = Ahat k := by
      ext i j; have h := congrFun (congrFun (hAhat k) i) j; rw [hfix] at h
      exact Complex.ext rfl (Complex.conj_eq_iff_im.mp h).symm
    have hr := hrspec k
    simp only [Uhat, Vhat, hfix, ↓reduceIte]
    refine ⟨hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, ?_⟩
    have hfac : ((Ahat k).map Complex.re).map Complex.ofReal = rU k * diagRectC (fun i :
        Fin (min n₁ n₂) ↦ ((Matrix.toEuclideanLin
          (((Ahat k).map Complex.re).map Complex.ofReal)).singularValues i : ℂ)) * (rV k)ᴴ :=
      hr.2.2.2.2.2.2
    have hEq : Ahat k = (rU k * diagRectC fun i : Fin (min n₁ n₂) ↦
        ((Matrix.toEuclideanLin (Ahat k)).singularValues i : ℂ)) * (rV k)ᴴ := by
      simpa only [hreal] using hfac
    exact hEq
  · by_cases hlt : ord k < ord (inv k)
    · simp only [Uhat, Vhat, hfix, hlt, ↓reduceIte]; exact hcspec k
    · simp only [Uhat, Vhat, hfix, hlt, ↓reduceIte]
      have hc := hcspec (inv k)
      refine ⟨by rw [hct, ← Matrix.map_mul (f := starRingEnd ℂ), hc.1, hone],
        by rw [hct, ← Matrix.map_mul (f := starRingEnd ℂ), hc.2.1, hone],
        by rw [hct, ← Matrix.map_mul (f := starRingEnd ℂ), hc.2.2.1, hone],
        by rw [hct, ← Matrix.map_mul (f := starRingEnd ℂ), hc.2.2.2.1, hone], ?_⟩
      change Ahat k =
        (cU (inv k)).map (starRingEnd ℂ) * Shat k * ((cV (inv k)).map (starRingEnd ℂ))ᴴ
      rw [show Ahat k = (Ahat (inv k)).map (starRingEnd ℂ) by rw [hAhat, hinv],
        show Shat k = (Shat (inv k)).map (starRingEnd ℂ) by rw [hS_symm, hinv],
        hct, ← Matrix.map_mul (f := starRingEnd ℂ), ← Matrix.map_mul (f := starRingEnd ℂ)]
      exact congrArg (Matrix.map · (starRingEnd ℂ)) hc.2.2.2.2

/-- **Real t-SVD (Theorem t-SVD over $\mathbb{R}$ for conjugate-symmetric $\mathfrak{L}$)**:
under `IsConjSymmetric L`, every real tensor $\mathcal{A}$ on `replaceFrontDims dims n₁ n₂`
admits real $\mathfrak{L}$-orthogonal $\mathcal{U}, \mathcal{V}$ and real f-diagonal $\mathcal{S}$
with $\mathcal{A} = \mathcal{U} *_{\mathfrak{L}} \mathcal{S} *_{\mathfrak{L}} \mathcal{V}^*$
whose transform-domain diagonal entries equal the singular values of the transform face slices. -/
theorem exists_tSVD_real (hN : 3 ≤ N) {L : ScaledUnitaryTransform dims}
    (hL : IsConjSymmetric L) {n₁ n₂ : ℕ} (A : TensorSpace (replaceFrontDims dims n₁ n₂)) :
    ∃ (U : TensorSpace (replaceFrontDims dims n₁ n₁))
      (S : TensorSpace (replaceFrontDims dims n₁ n₂))
      (V : TensorSpace (replaceFrontDims dims n₂ n₂)),
      IsTOrthogonalR hN L U ∧ IsTOrthogonalR hN L V ∧ IsFDiagonalR hN S ∧
      A = tProdR hN L (tProdR hN L U S) (tConjTransposeR hN L V) ∧
      ∀ (k : FaceIdx dims) (i : Fin (min n₁ n₂)),
        frontFaceSlice hN (WithLp.ofLp (transformR (L.replaceFront n₁ n₂) S)) k
            (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i) =
          ((Matrix.toEuclideanLin (frontFaceSlice hN
              (WithLp.ofLp (transformR (L.replaceFront n₁ n₂) A)) k)).singularValues i : ℂ) := by
  rcases hL with ⟨σ⟩; have hLs : IsConjSymmetric L := ⟨σ⟩
  let Ahat k := frontFaceSlice hN (WithLp.ofLp (transformR (L.replaceFront n₁ n₂) A)) k
  let Shat k := diagRectC fun i : Fin (min n₁ n₂) ↦
    ((Matrix.toEuclideanLin (Ahat k)).singularValues i : ℂ)
  obtain ⟨Uhat, Vhat, hU_symm, hV_symm, hsvd⟩ := exists_symm_slice_svd σ.faceInv
    σ.faceInv_involutive Ahat (star_frontFaceSlice_transformR σ hN A)
  have hS_symm k : (Shat k).map (starRingEnd ℂ) = Shat (σ.faceInv k) := by
    have hA : (Ahat k).map (starRingEnd ℂ) = Ahat (σ.faceInv k) :=
      star_frontFaceSlice_transformR σ hN A k
    have hsv : (Matrix.toEuclideanLin (Ahat (σ.faceInv k))).singularValues =
        (Matrix.toEuclideanLin (Ahat k)).singularValues := by
      rw [← hA]
      exact singularValues_eq_of_map (starRingEnd ℂ) (fun _ ↦ by simp) (fun _ ↦ by simp) (Ahat k)
    ext i j; simp only [Shat, diagRectC, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp [hsv]
  have hreal_lift : ∀ {m₁ m₂ : ℕ} (F : FaceIdx dims → Matrix (Fin m₁) (Fin m₂) ℂ),
      (∀ k, (F k).map (starRingEnd ℂ) = F (σ.faceInv k)) →
      transformR (L.replaceFront m₁ m₂)
          (invTransformR (L.replaceFront m₁ m₂) (WithLp.toLp 2 (ofFrontFaceSlices hN F))) =
        WithLp.toLp 2 (ofFrontFaceSlices hN F) := fun F hF ↦ by
    rw [transformR_def, realToComplexTensor_invTransformR_ofFrontFaceSlices σ hN F hF,
      transformC_invTransformC]
  let U := invTransformR (L.replaceFront n₁ n₁) (WithLp.toLp 2 (ofFrontFaceSlices hN Uhat))
  let S := invTransformR (L.replaceFront n₁ n₂) (WithLp.toLp 2 (ofFrontFaceSlices hN Shat))
  let V := invTransformR (L.replaceFront n₂ n₂) (WithLp.toLp 2 (ofFrontFaceSlices hN Vhat))
  have hU_tr := hreal_lift Uhat hU_symm; have hS_tr := hreal_lift Shat hS_symm
  have hV_tr := hreal_lift Vhat hV_symm
  have hUslice k : frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₁)
      (realToComplexTensor U))) k = Uhat k := by rw [← transformR_def, hU_tr]; simp
  have hSslice k : frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₁ n₂)
      (realToComplexTensor S))) k = Shat k := by rw [← transformR_def, hS_tr]; simp
  have hVslice k : frontFaceSlice hN (WithLp.ofLp (transformC (L.replaceFront n₂ n₂)
      (realToComplexTensor V))) k = Vhat k := by rw [← transformR_def, hV_tr]; simp
  refine ⟨U, S, V, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isTOrthogonalR_iff_isTOrthogonalC hN hLs, isTOrthogonalC_iff_faceSlice_unitary]
    exact fun k ↦ by simpa only [hUslice k] using ⟨(hsvd k).1, (hsvd k).2.1⟩
  · rw [isTOrthogonalR_iff_isTOrthogonalC hN hLs, isTOrthogonalC_iff_faceSlice_unitary]
    exact fun k ↦ by simpa only [hVslice k] using ⟨(hsvd k).2.2.1, (hsvd k).2.2.2.1⟩
  · rw [isFDiagonalR_iff_isFDiagonalC hN, isFDiagonalC_iff_transformC hN L, ← transformR_def, hS_tr]
    intro k i j hij
    simp only [ofFrontFaceSlices, faceSlice_ofFaceSlices, Matrix.submatrix_apply, Shat,
      diagRectC, Matrix.of_apply, Fin.val_cast, hij, ↓reduceDIte]
  · apply realToComplexTensor_injective
    rw [realToComplexTensor_tProdR hN hLs, realToComplexTensor_tProdR hN hLs,
      realToComplexTensor_tConjTransposeR hN hLs]
    apply transformC_injective (L.replaceFront n₁ n₂); apply WithLp.ofLp_injective 2
    refine eq_of_frontFaceSlice_eq hN fun k ↦ ?_
    simp only [frontFaceSlice_transformC_tProdC, frontFaceSlice_transformC_tConjTransposeC,
      hUslice, hSslice, hVslice]
    exact (hsvd k).2.2.2.2
  · intro k i; rw [transformR_def, hSslice k]; simp [Shat, diagRectC, Ahat]

/-- Dimension equality `replaceFrontDims dims (dims ⟨0, _⟩) (dims ⟨1, _⟩) = dims`. -/
theorem replaceFrontDims_self (hN : 3 ≤ N) (dims : Fin N → ℕ) :
    replaceFrontDims dims (dims ⟨0, by omega⟩) (dims ⟨1, by omega⟩) = dims := by
  funext d; rw [replaceFrontDims_def]
  by_cases h0 : d.1 = 0
  · simp only [h0, ↓reduceIte]; exact congrArg dims (Fin.ext h0.symm)
  · by_cases h1 : d.1 = 1
    · simp only [h1, ↓reduceIte]; exact congrArg dims (Fin.ext h1.symm)
    · simp [h0, h1]

/-- Convenience wrapper of `exists_tSVD_complex` directly on `ComplexTensorSpace dims`. -/
theorem exists_tSVD_complex_dims (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (A : ComplexTensorSpace dims) :
    ∃ (U : ComplexTensorSpace (replaceFrontDims dims (dims ⟨0, by omega⟩) (dims ⟨0, by omega⟩)))
      (S : ComplexTensorSpace (replaceFrontDims dims (dims ⟨0, by omega⟩) (dims ⟨1, by omega⟩)))
      (V : ComplexTensorSpace (replaceFrontDims dims (dims ⟨1, by omega⟩) (dims ⟨1, by omega⟩))),
      IsTOrthogonalC hN L U ∧ IsTOrthogonalC hN L V ∧ IsFDiagonalC hN S ∧
      (replaceFrontDims_self hN dims).symm ▸ A =
        tProdC hN L (tProdC hN L U S) (tConjTransposeC hN L V) ∧
      ∀ (k : FaceIdx dims) (i : Fin (min (dims ⟨0, by omega⟩) (dims ⟨1, by omega⟩))),
        frontFaceSlice hN (WithLp.ofLp
            (transformC (L.replaceFront (dims ⟨0, by omega⟩) (dims ⟨1, by omega⟩)) S)) k
            (Fin.castLE (min_le_left _ _) i) (Fin.castLE (min_le_right _ _) i) =
          ((Matrix.toEuclideanLin (frontFaceSlice hN (WithLp.ofLp
              (transformC (L.replaceFront (dims ⟨0, by omega⟩) (dims ⟨1, by omega⟩))
                ((replaceFrontDims_self hN dims).symm ▸ A))) k)).singularValues i : ℂ) :=
  exists_tSVD_complex hN L ((replaceFrontDims_self hN dims).symm ▸ A)

/-- Convenience wrapper of `exists_tSVD_real` directly on `TensorSpace dims`. -/
theorem exists_tSVD_real_dims (hN : 3 ≤ N) {L : ScaledUnitaryTransform dims}
    (hL : IsConjSymmetric L) (A : TensorSpace dims) :
    ∃ (U : TensorSpace (replaceFrontDims dims (dims ⟨0, by omega⟩) (dims ⟨0, by omega⟩)))
      (S : TensorSpace (replaceFrontDims dims (dims ⟨0, by omega⟩) (dims ⟨1, by omega⟩)))
      (V : TensorSpace (replaceFrontDims dims (dims ⟨1, by omega⟩) (dims ⟨1, by omega⟩))),
      IsTOrthogonalR hN L U ∧ IsTOrthogonalR hN L V ∧ IsFDiagonalR hN S ∧
      (replaceFrontDims_self hN dims).symm ▸ A =
        tProdR hN L (tProdR hN L U S) (tConjTransposeR hN L V) ∧
      ∀ (k : FaceIdx dims) (i : Fin (min (dims ⟨0, by omega⟩) (dims ⟨1, by omega⟩))),
        frontFaceSlice hN (WithLp.ofLp
            (transformR (L.replaceFront (dims ⟨0, by omega⟩) (dims ⟨1, by omega⟩)) S)) k
            (Fin.castLE (min_le_left _ _) i) (Fin.castLE (min_le_right _ _) i) =
          ((Matrix.toEuclideanLin (frontFaceSlice hN (WithLp.ofLp
              (transformR (L.replaceFront (dims ⟨0, by omega⟩) (dims ⟨1, by omega⟩))
                ((replaceFrontDims_self hN dims).symm ▸ A))) k)).singularValues i : ℂ) :=
  exists_tSVD_real hN hL ((replaceFrontDims_self hN dims).symm ▸ A)

end TSVDTheorems

end Papers.arxiv_2510_12425
