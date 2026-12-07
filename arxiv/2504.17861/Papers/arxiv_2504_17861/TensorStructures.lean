module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malihe Nobakht Kooshkghazi, Salman
   Ahmadi-Asl, Hamidreza Afshin, "Efficient iterative techniques for solving tensor problems
   with the T-product", arXiv:2504.17861v1, https://arxiv.org/abs/2504.17861. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17861.Preliminaries
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# T-Transpose, Trace, Invertibility, Parseval, T-SPD, and Orthogonal Sequences

Second half of Section 2 of *Efficient iterative techniques for solving tensor problems with
the T-product* (`arXiv:2504.17861v1`), covering tensor transpose, trace and first-slice trace,
identity and T-product inverse, Frobenius inner product and Fourier Parseval identities,
T-symmetric and T-SPD/T-SPSD tensors, vectorization-Kronecker identities, and finite-step
bounds on orthogonal and C-orthogonal tensor sequences.

## Main declarations

- **Transpose, trace, identity, and inverse**: `tTranspose`, `tTrace`, `tTrace_tProd_comm`,
  `firstSliceTrace`, `firstSliceTrace_tProd_comm`, `tIdentity`, `IsTInvertible`, `tInv`.
- **Inner product and Parseval**: `tInner_eq_sum`, `inner_eq_inv_n3_bdiag_fft3Real`,
  `norm_eq_inv_sqrt_n3_bdiag_fft3Real`, `inner_eq_firstSliceTrace`, `inner_tProd_left`,
  `inner_tProd_right`, `IsTOrthogonal`.
- **T-symmetry and positive definiteness**: `IsTSymmetric`, `IsTSymmPosDef`, `IsTSymmPosSemidef`,
  `isTSymmPosSemidef_tTranspose_tProd_self`, `IsTSymmPosDef.inner_tProd_pos`,
  `IsTSymmPosDef.isTInvertible`.
- **Vectorization and orthogonal sequences**: `vec_col_mul_transpose`,
  `vec_mul_mul_eq_kronecker_mulVec`, `IsOrthogonalTensorSeq`, `IsCOrthogonalTensorSeq`,
  `card_le_of_isFiniteOrthogonalTensorSeq`, `card_le_of_isFiniteCOrthogonalTensorSeq`,
  `not_isOrthogonalTensorSeq`, `not_isCOrthogonalTensorSeq`.

## Source correspondence

- `Revised-Final.tex`:
  - Section 2, Definitions 2.5–2.8 (lines 218–249): `tTranspose`, `tTranspose_tProd`,
    `tTrace`, `tTrace_tProd_comm`, `firstSliceTrace`, `tIdentity`, `IsTInvertible`, `tInv`.
  - Section 2, Definition 2.9 & Remark 2.10 (Eq. (2.1), lines 250–271): `tInner_eq_sum`,
    `inner_eq_inv_n3_bdiag_fft3Real`, `norm_eq_inv_sqrt_n3_bdiag_fft3Real`,
    `inner_eq_firstSliceTrace`, `inner_tProd_left`, `IsTOrthogonal`.
  - Section 2, Definitions 2.11–2.12 & Corollary 2.13 (lines 272–289): `IsTSymmetric`,
    `IsTSymmPosDef`, `IsTSymmPosSemidef`, `IsTSymmPosDef.firstSliceTrace_quad_nonneg`,
    `IsTSymmPosDef.isTInvertible`.
  - Section 2, Definitions 2.14–2.15 (lines 290–306):
    `vec_col_mul_transpose`, `vec_mul_mul_eq_kronecker_mulVec`,
    `IsOrthogonalTensorSeq`, `IsCOrthogonalTensorSeq`,
    `card_le_of_isFiniteOrthogonalTensorSeq`, `card_le_of_isFiniteCOrthogonalTensorSeq`,
    `not_isOrthogonalTensorSeq`, `not_isCOrthogonalTensorSeq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Kronecker InnerProductSpace ComplexOrder

namespace Papers.arxiv_2504_17861

/-! ### Section 2 (cont.): Transpose, trace, first-slice trace, identity, and inverse -/

/-- Tensor transpose `Cᵀ`: transposes each frontal slice and reverses slices `2..n₃` (`k ↦ -k`). -/
def tTranspose {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) : Tensor3 R n₂ n₁ n₃ :=
  tensor3OfSlices fun k ↦ (frontalSlice C (-k))ᵀ
/-- Unfolding equation for `tTranspose`. -/
theorem tTranspose_def {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    tTranspose C = tensor3OfSlices fun k ↦ (frontalSlice C (-k))ᵀ := by rfl
/-- Entry evaluation of `tTranspose`. -/
@[simp, grind =] theorem tTranspose_apply {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃)
    (i : Fin n₂) (j : Fin n₁) (k : Fin n₃) : tTranspose C (i, j, k) = C (j, i, -k) := by
  simp only [tTranspose_def, tensor3OfSlices_apply, Matrix.transpose_apply, frontalSlice_apply]
/-- Frontal slices of `tTranspose C` are `(frontalSlice C (-k))ᵀ`. -/
@[simp] theorem frontalSlice_tTranspose {R : Type*} {n₁ n₂ n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (k : Fin n₃) :
    frontalSlice (tTranspose C) k = (frontalSlice C (-k))ᵀ := by
  ext i j
  rw [frontalSlice_apply, tTranspose_apply, Matrix.transpose_apply, frontalSlice_apply]
/-- `bcirc` intertwines `tTranspose` with matrix transpose. -/
@[simp] theorem bcirc_tTranspose {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    bcirc (tTranspose C) = (bcirc C)ᵀ := by
  rw [bcirc_def, bcirc_def, Matrix.transpose_blockCirculant]
  congr 1; funext k; exact frontalSlice_tTranspose C k
/-- Involutive property `tTranspose (tTranspose C) = C`. -/
@[simp] theorem tTranspose_tTranspose {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    tTranspose (tTranspose C) = C :=
  frontalSlice_ext_iff.mpr fun _ ↦ by
    simp only [frontalSlice_tTranspose, neg_neg, Matrix.transpose_transpose]
/-- Zero preservation of `tTranspose`. -/
@[simp] theorem tTranspose_zero {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ} :
    tTranspose (0 : Tensor3 R n₁ n₂ n₃) = 0 :=
  frontalSlice_ext_iff.mpr fun _ ↦ by
    simp only [frontalSlice_tTranspose, frontalSlice_zero, Matrix.transpose_zero]
/-- Additivity of `tTranspose`. -/
theorem tTranspose_add {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ}
    (C D : Tensor3 R n₁ n₂ n₃) : tTranspose (C + D) = tTranspose C + tTranspose D :=
  frontalSlice_ext_iff.mpr fun _ ↦ by
    simp only [frontalSlice_tTranspose, frontalSlice_add, Matrix.transpose_add]
/-- Subtraction compatibility of `tTranspose`. -/
theorem tTranspose_sub {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ}
    (C D : Tensor3 R n₁ n₂ n₃) : tTranspose (C - D) = tTranspose C - tTranspose D :=
  frontalSlice_ext_iff.mpr fun _ ↦ by
    simp only [frontalSlice_tTranspose, frontalSlice_sub, Matrix.transpose_sub]
/-- Negation compatibility of `tTranspose`. -/
theorem tTranspose_neg {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    tTranspose (-C) = -tTranspose C :=
  frontalSlice_ext_iff.mpr fun _ ↦ by
    simp only [frontalSlice_tTranspose, frontalSlice_neg, Matrix.transpose_neg]
/-- Scalar-multiplication compatibility of `tTranspose`. -/
theorem tTranspose_smul {S R : Type*} [SMul S R] {n₁ n₂ n₃ : ℕ}
    (s : S) (C : Tensor3 R n₁ n₂ n₃) : tTranspose (s • C) = s • tTranspose C :=
  frontalSlice_ext_iff.mpr fun _ ↦ by
    simp only [frontalSlice_tTranspose, frontalSlice_smul, Matrix.transpose_smul]
/-- Anti-multiplicativity `(C ⋆ D)ᵀ = Dᵀ ⋆ Cᵀ` over a commutative semiring. -/
@[simp] theorem tTranspose_tProd {R : Type*} [CommSemiring R] {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (D : Tensor3 R n₂ l n₃) :
    tTranspose (tProd C D) = tProd (tTranspose D) (tTranspose C) :=
  bcirc_injective <| by
    rw [bcirc_tTranspose, bcirc_tProd, Matrix.transpose_mul, bcirc_tProd, bcirc_tTranspose,
      bcirc_tTranspose]

/-- Fourier slices of `tTranspose C` for real `C` are conjugate transposes. -/
@[simp] theorem frontalSlice_fft3Real_tTranspose {n₁ n₂ n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (k : Fin n₃) :
    frontalSlice (fft3Real (tTranspose C)) k = (frontalSlice (fft3Real C) k)ᴴ := by
  ext i j
  simp only [frontalSlice_apply, Matrix.conjTranspose_apply, fft3Real_apply, Matrix.mulVec,
    dotProduct, tube_apply, toComplex3_apply, tTranspose_apply, RCLike.star_def, map_sum, map_mul,
    Complex.conj_ofReal]
  refine (Fintype.sum_equiv (Equiv.neg (Fin n₃)) _ _ fun m ↦ ?_).symm
  simp only [Equiv.neg_apply, neg_neg, dftMatrix_neg_right, RCLike.star_def]

/-- Tensor trace `Tr(C) = ∑_{i=1}^m ∑_{k=1}^n C(i, i, k)` of an `m × m × n` tensor. -/
def tTrace {R : Type*} [AddCommMonoid R] {m n : ℕ} (C : Tensor3 R m m n) : R :=
  ∑ i : Fin m, ∑ k : Fin n, C (i, i, k)
/-- Unfolding equation for `tTrace`. -/
theorem tTrace_def {R : Type*} [AddCommMonoid R] {m n : ℕ} (C : Tensor3 R m m n) :
    tTrace C = ∑ i : Fin m, ∑ k : Fin n, C (i, i, k) := by rfl
/-- `tTrace C` equals the sum of traces of all frontal slices of `C`. -/
theorem tTrace_eq_sum_frontalSlice_trace {R : Type*} [AddCommMonoid R] {m n : ℕ}
    (C : Tensor3 R m m n) : tTrace C = ∑ k : Fin n, (frontalSlice C k).trace := by
  rw [tTrace_def, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, frontalSlice_apply]
/-- Zero preservation of `tTrace`. -/
@[simp] theorem tTrace_zero {R : Type*} [AddCommGroup R] {m n : ℕ} :
    tTrace (0 : Tensor3 R m m n) = 0 := by
  rw [tTrace_def]; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ rfl
/-- Additivity of `tTrace`. -/
theorem tTrace_add {R : Type*} [AddCommGroup R] {m n : ℕ} (C D : Tensor3 R m m n) :
    tTrace (C + D) = tTrace C + tTrace D := by
  simp only [tTrace_def, ← Finset.sum_add_distrib]; rfl
/-- Subtraction compatibility of `tTrace`. -/
theorem tTrace_sub {R : Type*} [AddCommGroup R] {m n : ℕ} (C D : Tensor3 R m m n) :
    tTrace (C - D) = tTrace C - tTrace D := by
  simp only [tTrace_def, ← Finset.sum_sub_distrib]; rfl
/-- Negation compatibility of `tTrace`. -/
theorem tTrace_neg {R : Type*} [AddCommGroup R] {m n : ℕ} (C : Tensor3 R m m n) :
    tTrace (-C) = -tTrace C := by simp only [tTrace_def, ← Finset.sum_neg_distrib]; rfl
/-- Scalar-multiplication compatibility of `tTrace`. -/
theorem tTrace_smul {S R : Type*} [AddCommMonoid R] [DistribSMul S R] {m n : ℕ}
    (s : S) (C : Tensor3 R m m n) : tTrace (s • C) = s • tTrace C := by
  simp only [tTrace_def, Finset.smul_sum]; rfl
/-- Linearity of `tTrace` on linear combinations `c • C + d • D`. -/
theorem tTrace_linear_comb {R : Type*} [Ring R] {m n : ℕ}
    (c d : R) (C D : Tensor3 R m m n) :
    tTrace (c • C + d • D) = c * tTrace C + d * tTrace D := by
  rw [tTrace_add, tTrace_smul, tTrace_smul, smul_eq_mul, smul_eq_mul]
/-- Transpose invariance of `tTrace`: `tTrace (tTranspose C) = tTrace C`. -/
@[simp] theorem tTrace_tTranspose {R : Type*} [AddCommMonoid R] {m n : ℕ} (C : Tensor3 R m m n) :
    tTrace (tTranspose C) = tTrace C := by
  rw [tTrace_def, tTrace_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_equiv (Equiv.neg (Fin n)) _ _ fun _ ↦
    tTranspose_apply C _ _ _

/-- Cyclic commutativity of `tTrace` under the T-product over a commutative semiring. -/
theorem tTrace_tProd_comm {R : Type*} [CommSemiring R] {m p n : ℕ}
    (C : Tensor3 R m p n) (D : Tensor3 R p m n) :
    tTrace (tProd C D) = tTrace (tProd D C) := by
  rw [tTrace_eq_sum_frontalSlice_trace, tTrace_eq_sum_frontalSlice_trace]
  simp_rw [frontalSlice_tProd, Matrix.trace_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    calc
      ∑ k : Fin n, ∑ s : Fin n, (frontalSlice C (k - s) * frontalSlice D s).trace =
          ∑ s : Fin n, ∑ k : Fin n, (frontalSlice C (k - s) * frontalSlice D s).trace :=
        Finset.sum_comm
      _ = ∑ s : Fin n, ∑ r : Fin n, (frontalSlice C r * frontalSlice D s).trace := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        exact (Fintype.sum_equiv (Equiv.addRight s) _ _ fun r ↦ by simp).symm
      _ = ∑ r : Fin n, ∑ s : Fin n, (frontalSlice D s * frontalSlice C r).trace := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
          Matrix.trace_mul_comm _ _
      _ = ∑ r : Fin n, ∑ u : Fin n, (frontalSlice D (u - r) * frontalSlice C r).trace := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        exact Fintype.sum_equiv (Equiv.addRight r) _ _ fun s ↦ by
          have hs : (Equiv.addRight r) s = s + r := rfl
          rw [hs, add_sub_cancel_right]
      _ = ∑ u : Fin n, ∑ r : Fin n, (frontalSlice D (u - r) * frontalSlice C r).trace :=
        Finset.sum_comm

/-- Trace `Tr(C^{(1)})` of the first frontal slice of `C`, totalized to `0` when `n₃ = 0`. -/
def firstSliceTrace {R : Type*} [AddCommMonoid R] {m n₃ : ℕ} (C : Tensor3 R m m n₃) : R :=
  if h : 0 < n₃ then (frontalSlice C ⟨0, h⟩).trace else 0
/-- Unfolding equation for `firstSliceTrace`. -/
theorem firstSliceTrace_def {R : Type*} [AddCommMonoid R] {m n₃ : ℕ} (C : Tensor3 R m m n₃) :
    firstSliceTrace C = if h : 0 < n₃ then (frontalSlice C ⟨0, h⟩).trace else 0 := by rfl
/-- For `n₃ ≠ 0`, `firstSliceTrace C` is `(frontalSlice C 0).trace`. -/
@[simp] theorem firstSliceTrace_eq_trace_zero {R : Type*} [AddCommMonoid R] {m n₃ : ℕ} [NeZero n₃]
    (C : Tensor3 R m m n₃) : firstSliceTrace C = (frontalSlice C 0).trace := by
  have h : 0 < n₃ := NeZero.pos n₃; simp only [firstSliceTrace_def, h, ↓reduceDIte]; rfl
/-- Zero preservation of `firstSliceTrace`. -/
@[simp] theorem firstSliceTrace_zero {R : Type*} [AddCommGroup R] {m n₃ : ℕ} :
    firstSliceTrace (0 : Tensor3 R m m n₃) = 0 := by
  rw [firstSliceTrace_def]; split_ifs with h <;> simp
/-- Additivity of `firstSliceTrace`. -/
theorem firstSliceTrace_add {R : Type*} [AddCommGroup R] {m n₃ : ℕ}
    (C D : Tensor3 R m m n₃) :
    firstSliceTrace (C + D) = firstSliceTrace C + firstSliceTrace D := by
  rw [firstSliceTrace_def, firstSliceTrace_def, firstSliceTrace_def]
  split_ifs with h
  · rw [frontalSlice_add, Matrix.trace_add]
  · simp
/-- Subtraction compatibility of `firstSliceTrace`. -/
theorem firstSliceTrace_sub {R : Type*} [AddCommGroup R] {m n₃ : ℕ}
    (C D : Tensor3 R m m n₃) :
    firstSliceTrace (C - D) = firstSliceTrace C - firstSliceTrace D := by
  rw [firstSliceTrace_def, firstSliceTrace_def, firstSliceTrace_def]
  split_ifs with h
  · rw [frontalSlice_sub, Matrix.trace_sub]
  · simp
/-- Negation compatibility of `firstSliceTrace`. -/
theorem firstSliceTrace_neg {R : Type*} [AddCommGroup R] {m n₃ : ℕ} (C : Tensor3 R m m n₃) :
    firstSliceTrace (-C) = -firstSliceTrace C := by
  rw [firstSliceTrace_def, firstSliceTrace_def]
  split_ifs with h
  · rw [frontalSlice_neg, Matrix.trace_neg]
  · simp
/-- Scalar-multiplication compatibility of `firstSliceTrace`. -/
theorem firstSliceTrace_smul {S R : Type*} [AddCommMonoid R] [DistribSMul S R] {m n₃ : ℕ}
    (s : S) (C : Tensor3 R m m n₃) : firstSliceTrace (s • C) = s • firstSliceTrace C := by
  rw [firstSliceTrace_def, firstSliceTrace_def]
  split_ifs with h
  · rw [frontalSlice_smul, Matrix.trace_smul]
  · simp
/-- Transpose invariance of `firstSliceTrace`. -/
@[simp] theorem firstSliceTrace_tTranspose {R : Type*} [AddCommMonoid R] {m n₃ : ℕ}
    (C : Tensor3 R m m n₃) : firstSliceTrace (tTranspose C) = firstSliceTrace C := by
  rw [firstSliceTrace_def, firstSliceTrace_def]
  split_ifs with h
  · have : NeZero n₃ := ⟨h.ne'⟩; have h0 : (⟨0, h⟩ : Fin n₃) = 0 := by rfl
    rw [h0, frontalSlice_tTranspose, neg_zero, Matrix.trace_transpose]
  · rfl
/-- Cyclic commutativity of `firstSliceTrace` under the T-product over a commutative semiring. -/
theorem firstSliceTrace_tProd_comm {R : Type*} [CommSemiring R] {m p n₃ : ℕ}
    (C : Tensor3 R m p n₃) (D : Tensor3 R p m n₃) :
    firstSliceTrace (tProd C D) = firstSliceTrace (tProd D C) := by
  rw [firstSliceTrace_def, firstSliceTrace_def]
  split_ifs with h
  · have : NeZero n₃ := ⟨h.ne'⟩; have h0 : (⟨0, h⟩ : Fin n₃) = 0 := by rfl
    rw [h0, frontalSlice_tProd, frontalSlice_tProd, Matrix.trace_sum, Matrix.trace_sum]
    refine (Fintype.sum_equiv (Equiv.neg (Fin n₃)) _ _ fun s ↦ ?_).symm
    simp only [Equiv.neg_apply, zero_sub, neg_neg]
    exact Matrix.trace_mul_comm (frontalSlice D (-s)) (frontalSlice C s)
  · rfl

/-- The identity tensor `I_{n₁ n₁ n₃}` with `1` as its `0`-th frontal slice and `0` elsewhere. -/
def tIdentity {R : Type*} [Zero R] [One R] (n₁ n₃ : ℕ) : Tensor3 R n₁ n₁ n₃ :=
  tensor3OfSlices fun k ↦ if (k : ℕ) = 0 then 1 else 0
/-- Unfolding equation for `tIdentity`. -/
theorem tIdentity_def {R : Type*} [Zero R] [One R] (n₁ n₃ : ℕ) :
    (tIdentity n₁ n₃ : Tensor3 R n₁ n₁ n₃) =
      tensor3OfSlices fun k ↦ if (k : ℕ) = 0 then 1 else 0 := by rfl
/-- Entry evaluation of `tIdentity`. -/
@[simp, grind =] theorem tIdentity_apply {R : Type*} [Zero R] [One R] (n₁ n₃ : ℕ)
    (i j : Fin n₁) (k : Fin n₃) :
    (tIdentity n₁ n₃ : Tensor3 R n₁ n₁ n₃) (i, j, k) =
      if (k : ℕ) = 0 then (if i = j then 1 else 0) else 0 := by
  rw [tIdentity_def, tensor3OfSlices_apply]; split_ifs <;> simp [Matrix.one_apply, *]
/-- Frontal slice evaluation of `tIdentity`. -/
@[simp] theorem frontalSlice_tIdentity {R : Type*} [Zero R] [One R] (n₁ n₃ : ℕ) (k : Fin n₃) :
    frontalSlice (tIdentity n₁ n₃ : Tensor3 R n₁ n₁ n₃) k = if (k : ℕ) = 0 then 1 else 0 :=
  frontalSlice_tensor3OfSlices _ k
/-- `bcirc` of `tIdentity n₁ n₃` is the identity matrix `1` for all `n₁, n₃`. -/
@[simp] theorem bcirc_tIdentity {R : Type*} [Zero R] [One R] (n₁ n₃ : ℕ) :
    bcirc (tIdentity n₁ n₃ : Tensor3 R n₁ n₁ n₃) = 1 := by
  ext ⟨p, i⟩ ⟨q, j⟩; have : NeZero n₃ := ⟨(Fin.pos p).ne'⟩
  simp only [bcirc_apply, tIdentity_apply, Matrix.one_apply, Prod.mk.injEq, Fin.val_eq_zero_iff,
    sub_eq_zero]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq]
/-- Right multiplicative identity `tProd C (tIdentity l n₃) = C`. -/
@[simp] theorem tProd_tIdentity {R : Type*} [Semiring R] {n₁ l n₃ : ℕ} (C : Tensor3 R n₁ l n₃) :
    tProd C (tIdentity l n₃) = C := bcirc_injective <| by simp
/-- Left multiplicative identity `tProd (tIdentity n₁ n₃) C = C`. -/
@[simp] theorem tIdentity_tProd {R : Type*} [Semiring R] {n₁ l n₃ : ℕ} (C : Tensor3 R n₁ l n₃) :
    tProd (tIdentity n₁ n₃) C = C := bcirc_injective <| by simp
/-- Symmetry of the identity tensor: `tTranspose (tIdentity n₁ n₃) = tIdentity n₁ n₃`. -/
@[simp] theorem tTranspose_tIdentity {R : Type*} [Zero R] [One R] (n₁ n₃ : ℕ) :
    tTranspose (tIdentity n₁ n₃ : Tensor3 R n₁ n₁ n₃) = tIdentity n₁ n₃ := by
  ext i j k; have : NeZero n₃ := ⟨(Fin.pos k).ne'⟩
  simp only [tTranspose_apply, tIdentity_apply, Fin.val_eq_zero_iff, neg_eq_zero]
  by_cases hk : k = 0 <;> by_cases hij : i = j <;> simp [hk, hij, eq_comm]
/-- Every Fourier frontal slice of `tIdentity n₁ n₃` is the identity matrix `1`. -/
@[simp] theorem frontalSlice_fft3Real_tIdentity {n₁ n₃ : ℕ} (k : Fin n₃) :
    frontalSlice (fft3Real (tIdentity n₁ n₃)) k = 1 := by
  have : NeZero n₃ := ⟨(Fin.pos k).ne'⟩
  rw [fft3Real_def, frontalSlice_fft3_eq_sum, Finset.sum_eq_single (0 : Fin n₃)]
  · ext i j; simp [dftMatrix_apply, Matrix.one_apply]
  · intro m _ hm; have hmval : (m : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr hm
    ext i j; simp [hmval]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- A square-slice tensor `C` is T-invertible if there exists `D` with `C ⋆ D = I` and
`D ⋆ C = I`. -/
def IsTInvertible {R : Type*} [Semiring R] {n₁ n₃ : ℕ} (C : Tensor3 R n₁ n₁ n₃) : Prop :=
  ∃ D : Tensor3 R n₁ n₁ n₃, tProd C D = tIdentity n₁ n₃ ∧ tProd D C = tIdentity n₁ n₃
/-- Unfolding characterization of `IsTInvertible`. -/
theorem isTInvertible_def {R : Type*} [Semiring R] {n₁ n₃ : ℕ} (C : Tensor3 R n₁ n₁ n₃) :
    IsTInvertible C ↔
      ∃ D : Tensor3 R n₁ n₁ n₃, tProd C D = tIdentity n₁ n₃ ∧ tProd D C = tIdentity n₁ n₃ :=
  Iff.rfl
/-- Characterization of `IsTInvertible`. -/
@[grind =] theorem isTInvertible_iff {R : Type*} [Semiring R] {n₁ n₃ : ℕ}
    {C : Tensor3 R n₁ n₁ n₃} :
    IsTInvertible C ↔
      ∃ D : Tensor3 R n₁ n₁ n₃, tProd C D = tIdentity n₁ n₃ ∧ tProd D C = tIdentity n₁ n₃ :=
  Iff.rfl

/-- The T-product inverse `C⁻¹` of `C`, equal to the witness of `IsTInvertible C` when `C` is
T-invertible and the zero tensor otherwise. -/
noncomputable def tInv {R : Type*} [Semiring R] {n₁ n₃ : ℕ}
    (C : Tensor3 R n₁ n₁ n₃) : Tensor3 R n₁ n₁ n₃ := by
  classical
  exact if h : IsTInvertible C then h.choose else tensor3OfFn fun _ _ _ ↦ 0

/-- Right inverse identity `tProd C (tInv C) = tIdentity n₁ n₃` for T-invertible `C`. -/
theorem IsTInvertible.tProd_tInv {R : Type*} [Semiring R] {n₁ n₃ : ℕ}
    {C : Tensor3 R n₁ n₁ n₃} (h : IsTInvertible C) : tProd C (tInv C) = tIdentity n₁ n₃ := by
  classical
  have ht : tInv C = h.choose := by simp only [tInv, h, ↓reduceDIte]
  exact ht ▸ h.choose_spec.1

/-- Left inverse identity `tProd (tInv C) C = tIdentity n₁ n₃` for T-invertible `C`. -/
theorem IsTInvertible.tInv_tProd {R : Type*} [Semiring R] {n₁ n₃ : ℕ}
    {C : Tensor3 R n₁ n₁ n₃} (h : IsTInvertible C) : tProd (tInv C) C = tIdentity n₁ n₃ := by
  classical
  have ht : tInv C = h.choose := by simp only [tInv, h, ↓reduceDIte]
  exact ht ▸ h.choose_spec.2

/-- Uniqueness of the T-product inverse for T-invertible `C`. -/
theorem IsTInvertible.tInv_unique {R : Type*} [Semiring R] {n₁ n₃ : ℕ}
    {C D : Tensor3 R n₁ n₁ n₃} (h : IsTInvertible C) (hCD : tProd C D = tIdentity n₁ n₃) :
    D = tInv C := by
  calc D = tProd (tIdentity n₁ n₃) D := (tIdentity_tProd D).symm
    _ = tProd (tProd (tInv C) C) D := by rw [h.tInv_tProd]
    _ = tProd (tInv C) (tProd C D) := (tProd_assoc (tInv C) C D).symm
    _ = tInv C := by rw [hCD, tProd_tIdentity]

/-- The identity tensor `tIdentity n₁ n₃` is T-invertible. -/
theorem isTInvertible_tIdentity {R : Type*} [Semiring R] (n₁ n₃ : ℕ) :
    IsTInvertible (tIdentity n₁ n₃ : Tensor3 R n₁ n₁ n₃) :=
  ⟨tIdentity n₁ n₃, tProd_tIdentity _, tIdentity_tProd _⟩

/-! ### Section 2 (cont.): Inner product, Frobenius norm, Parseval, and Remark 2.10 -/

/-- Entrywise triple-sum formula for the scalar inner product `⟪C, D⟫_ℝ` on `Tensor3 ℝ`. -/
theorem tInner_eq_sum {n₁ n₂ n₃ : ℕ} (C D : Tensor3 ℝ n₁ n₂ n₃) :
    ⟪C, D⟫_ℝ =
      ∑ k₁ : Fin n₁, ∑ k₂ : Fin n₂, ∑ k₃ : Fin n₃, C (k₁, k₂, k₃) * D (k₁, k₂, k₃) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₃ _ ↦ by simp [mul_comm]
/-- Squared Frobenius norm equals the self inner product `⟪C, C⟫_ℝ`. -/
theorem tNorm_sq_eq_inner {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃) : ‖C‖ ^ 2 = ⟪C, C⟫_ℝ :=
  (real_inner_self_eq_norm_sq C).symm
/-- Frobenius norm `‖C‖` equals `√⟪C, C⟫_ℝ`. -/
theorem tNorm_eq_sqrt_inner {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃) :
    ‖C‖ = Real.sqrt ⟪C, C⟫_ℝ := by rw [← tNorm_sq_eq_inner, Real.sqrt_sq (norm_nonneg C)]
/-- Entrywise triple-sum formula for the Frobenius norm `‖C‖`. -/
theorem tNorm_eq_sqrt_sum_sq {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃) :
    ‖C‖ = Real.sqrt (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₂, ∑ i₃ : Fin n₃, C (i₁, i₂, i₃) ^ 2) := by
  rw [tNorm_eq_sqrt_inner, tInner_eq_sum]; simp_rw [sq]

private lemma dftMatrix_tube_parseval {n₃ : ℕ} (u v : Fin n₃ → ℂ) :
    star (dftMatrix n₃ *ᵥ u) ⬝ᵥ (dftMatrix n₃ *ᵥ v) = (n₃ : ℂ) * (star u ⬝ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    dftMatrix_conjTranspose_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul]

/-- Fourier Parseval identity for the scalar inner product:
`(⟪C, D⟫_ℝ : ℂ) = (1 / n₃) * (star (vec (bdiag (fft3Real C))) ⬝ᵥ vec (bdiag (fft3Real D)))`. -/
theorem inner_eq_inv_n3_bdiag_fft3Real {n₁ n₂ n₃ : ℕ}
    (C D : Tensor3 ℝ n₁ n₂ n₃) :
    (⟪C, D⟫_ℝ : ℂ) =
      (1 / (n₃ : ℂ)) *
        (star (Matrix.vec (bdiag (fft3Real C))) ⬝ᵥ Matrix.vec (bdiag (fft3Real D))) := by
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · simp [tInner_eq_sum]
  · have : NeZero n₃ := ⟨hn₃.ne'⟩
    have hnne : (n₃ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn₃.ne'
    have hvec :
        star (Matrix.vec (bdiag (fft3Real C))) ⬝ᵥ Matrix.vec (bdiag (fft3Real D)) =
          ∑ k₁ : Fin n₁, ∑ k₂ : Fin n₂, ∑ k₃ : Fin n₃,
            star (fft3Real C (k₁, k₂, k₃)) * fft3Real D (k₁, k₂, k₃) := by
      rw [dotProduct, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hcollapse (q₁ : Fin n₃) (k₂ : Fin n₂) :
          ∑ p₁ : Fin n₃, ∑ k₁ : Fin n₁,
              star (Matrix.vec (bdiag (fft3Real C)) ((q₁, k₂), (p₁, k₁))) *
                Matrix.vec (bdiag (fft3Real D)) ((q₁, k₂), (p₁, k₁)) =
            ∑ k₁ : Fin n₁, star (fft3Real C (k₁, k₂, q₁)) * fft3Real D (k₁, k₂, q₁) := by
        rw [Finset.sum_eq_single q₁]
        · simp [Matrix.vec, bdiag_apply]
        · intro p₁ _ hp₁; simp [Matrix.vec, bdiag_apply, hp₁]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      simp_rw [Pi.star_apply, hcollapse]
      calc
        ∑ x : Fin n₃, ∑ y : Fin n₂, ∑ z : Fin n₁,
            star (fft3Real C (z, y, x)) * fft3Real D (z, y, x) =
          ∑ y : Fin n₂, ∑ x : Fin n₃, ∑ z : Fin n₁,
            star (fft3Real C (z, y, x)) * fft3Real D (z, y, x) := Finset.sum_comm
        _ = ∑ y : Fin n₂, ∑ z : Fin n₁, ∑ x : Fin n₃,
            star (fft3Real C (z, y, x)) * fft3Real D (z, y, x) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ z : Fin n₁, ∑ y : Fin n₂, ∑ x : Fin n₃,
            star (fft3Real C (z, y, x)) * fft3Real D (z, y, x) := Finset.sum_comm
    rw [hvec]
    have htube (k₁ : Fin n₁) (k₂ : Fin n₂) :
        ∑ k₃ : Fin n₃, star (fft3Real C (k₁, k₂, k₃)) * fft3Real D (k₁, k₂, k₃) =
          (n₃ : ℂ) * ∑ m : Fin n₃, (C (k₁, k₂, m) : ℂ) * (D (k₁, k₂, m) : ℂ) := by
      have hlhs : ∑ k₃ : Fin n₃, star (fft3Real C (k₁, k₂, k₃)) * fft3Real D (k₁, k₂, k₃) =
          star (dftMatrix n₃ *ᵥ tube (toComplex3 C) k₁ k₂) ⬝ᵥ
            (dftMatrix n₃ *ᵥ tube (toComplex3 D) k₁ k₂) := by
        simp only [dotProduct, Pi.star_apply, fft3Real_apply]
      rw [hlhs, dftMatrix_tube_parseval]; congr 1; simp [dotProduct, tube_apply]
    simp_rw [htube, ← Finset.mul_sum]
    rw [← mul_assoc, one_div, inv_mul_cancel₀ hnne, one_mul, tInner_eq_sum]; push_cast; rfl

/-- Real trace form of the Fourier Parseval identity:
`⟪C, D⟫_ℝ = (1 / n₃) * ((bdiag (fft3Real C))ᴴ * bdiag (fft3Real D)).trace.re`. -/
theorem inner_eq_inv_n3_re_trace_bdiag_fft3Real {n₁ n₂ n₃ : ℕ}
    (C D : Tensor3 ℝ n₁ n₂ n₃) :
    ⟪C, D⟫_ℝ = (1 / (n₃ : ℝ)) * ((bdiag (fft3Real C))ᴴ * bdiag (fft3Real D)).trace.re := by
  have h := congrArg Complex.re (inner_eq_inv_n3_bdiag_fft3Real C D)
  rw [Complex.ofReal_re, Matrix.star_vec_dotProduct_vec,
    show (1 / (n₃ : ℂ)) = (((1 / (n₃ : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  exact h

/-- Fourier Parseval identity for the Frobenius norm:
`‖C‖ = (1 / √n₃) * √(∑_{p, q} ‖bdiag (fft3Real C) p q‖ ^ 2)`. -/
theorem norm_eq_inv_sqrt_n3_bdiag_fft3Real {n₁ n₂ n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) :
    ‖C‖ =
      (1 / Real.sqrt n₃) *
        Real.sqrt (∑ p : Fin n₃ × Fin n₁, ∑ q : Fin n₃ × Fin n₂,
          ‖bdiag (fft3Real C) p q‖ ^ 2) := by
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · have hC : C = 0 := by ext i j k; exact k.elim0
    simp [hC]
  · have h := congrArg Complex.re (inner_eq_inv_n3_bdiag_fft3Real C C)
    have hnorm_sum :
        (star (Matrix.vec (bdiag (fft3Real C))) ⬝ᵥ Matrix.vec (bdiag (fft3Real C))).re =
          ∑ p : Fin n₃ × Fin n₁, ∑ q : Fin n₃ × Fin n₂, ‖bdiag (fft3Real C) p q‖ ^ 2 := by
      rw [dotProduct, Fintype.sum_prod_type, Complex.re_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [Pi.star_apply, Matrix.vec, RCLike.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, neg_mul, sub_neg_eq_add]
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_re, ← tNorm_sq_eq_inner,
      show (1 / (n₃ : ℂ)) = (((1 / (n₃ : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm_sum] at h
    have hsq := congrArg Real.sqrt h
    rw [Real.sqrt_sq (norm_nonneg C), Real.sqrt_mul (by positivity), one_div,
      Real.sqrt_inv, ← one_div] at hsq
    exact hsq

/-- Scalar inner product of real tensors equals the first-frontal-slice trace of `Dᵀ ⋆ C`. -/
theorem inner_eq_firstSliceTrace {n₁ n₂ n₃ : ℕ} (C D : Tensor3 ℝ n₁ n₂ n₃) :
    ⟪C, D⟫_ℝ = firstSliceTrace (tProd (tTranspose D) C) := by
  rw [firstSliceTrace_def]
  split_ifs with h
  · have : NeZero n₃ := ⟨h.ne'⟩; have h0 : (⟨0, h⟩ : Fin n₃) = 0 := by rfl
    rw [h0, tInner_eq_sum, frontalSlice_tProd, Matrix.trace_sum]
    simp_rw [Matrix.trace, Matrix.diag, Matrix.mul_apply, frontalSlice_apply, tTranspose_apply,
      zero_sub, neg_neg]
    calc
      ∑ x : Fin n₁, ∑ y : Fin n₂, ∑ z : Fin n₃, C (x, y, z) * D (x, y, z) =
        ∑ y : Fin n₂, ∑ x : Fin n₁, ∑ z : Fin n₃, C (x, y, z) * D (x, y, z) := Finset.sum_comm
      _ = ∑ y : Fin n₂, ∑ z : Fin n₃, ∑ x : Fin n₁, D (x, y, z) * C (x, y, z) := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = ∑ z : Fin n₃, ∑ y : Fin n₂, ∑ x : Fin n₁, D (x, y, z) * C (x, y, z) := Finset.sum_comm
      _ = ∑ z : Fin n₃, ∑ x : Fin n₁, ∑ y : Fin n₂, D (x, y, z) * C (x, y, z) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ z : Fin n₃, ∑ y : Fin n₂, ∑ x : Fin n₁, D (x, y, z) * C (x, y, z) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · have hn₃ : n₃ = 0 := Nat.eq_zero_of_not_pos h; subst hn₃; simp [tInner_eq_sum]

/-- For `n₃ ≠ 0`, `⟪C, D⟫_ℝ = (frontalSlice (tProd (tTranspose D) C) 0).trace`. -/
theorem inner_eq_frontalSlice_zero_trace {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (C D : Tensor3 ℝ n₁ n₂ n₃) :
    ⟪C, D⟫_ℝ = (frontalSlice (tProd (tTranspose D) C) 0).trace := by
  rw [inner_eq_firstSliceTrace, firstSliceTrace_eq_trace_zero]
/-- Squared Frobenius norm as first-slice trace `firstSliceTrace (Cᵀ ⋆ C) = ‖C‖ ^ 2`. -/
theorem firstSliceTrace_tTranspose_tProd_self {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃) :
    firstSliceTrace (tProd (tTranspose C) C) = ‖C‖ ^ 2 := by
  rw [← inner_eq_firstSliceTrace, tNorm_sq_eq_inner]
/-- Squared Frobenius norm as first-slice trace `firstSliceTrace (C ⋆ Cᵀ) = ‖C‖ ^ 2`. -/
theorem firstSliceTrace_self_tProd_tTranspose {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃) :
    firstSliceTrace (tProd C (tTranspose C)) = ‖C‖ ^ 2 := by
  rw [firstSliceTrace_tProd_comm, firstSliceTrace_tTranspose_tProd_self]
/-- Left T-product adjointness for the scalar inner product: `⟪C ⋆ X, Y⟫_ℝ = ⟪X, Cᵀ ⋆ Y⟫_ℝ`. -/
theorem inner_tProd_left {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (X : Tensor3 ℝ n₂ l n₃) (Y : Tensor3 ℝ n₁ l n₃) :
    ⟪tProd C X, Y⟫_ℝ = ⟪X, tProd (tTranspose C) Y⟫_ℝ := by
  rw [inner_eq_firstSliceTrace, inner_eq_firstSliceTrace, tTranspose_tProd,
    tTranspose_tTranspose, tProd_assoc]
/-- Right T-product adjointness for the scalar inner product: `⟪Y, C ⋆ X⟫_ℝ = ⟪Cᵀ ⋆ Y, X⟫_ℝ`. -/
theorem inner_tProd_right {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (X : Tensor3 ℝ n₂ l n₃) (Y : Tensor3 ℝ n₁ l n₃) :
    ⟪Y, tProd C X⟫_ℝ = ⟪tProd (tTranspose C) Y, X⟫_ℝ := by
  rw [real_inner_comm, inner_tProd_left, real_inner_comm]
/-- First-slice trace of `Yᵀ ⋆ C ⋆ X` equals the scalar inner product `⟪C ⋆ X, Y⟫_ℝ`. -/
theorem firstSliceTrace_quad_eq_inner {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (X : Tensor3 ℝ n₂ l n₃) (Y : Tensor3 ℝ n₁ l n₃) :
    firstSliceTrace (tProd (tProd (tTranspose Y) C) X) = ⟪tProd C X, Y⟫_ℝ := by
  rw [← tProd_assoc, ← inner_eq_firstSliceTrace]

/-- Orthogonality predicate `⟪C, D⟫_ℝ = 0` for real third-order tensors. -/
def IsTOrthogonal {n₁ n₂ n₃ : ℕ} (C D : Tensor3 ℝ n₁ n₂ n₃) : Prop := ⟪C, D⟫_ℝ = 0
/-- Unfolding characterization of `IsTOrthogonal`. -/
theorem isTOrthogonal_def {n₁ n₂ n₃ : ℕ} (C D : Tensor3 ℝ n₁ n₂ n₃) :
    IsTOrthogonal C D ↔ ⟪C, D⟫_ℝ = 0 := Iff.rfl
/-- Simp characterization of `IsTOrthogonal`. -/
@[simp, grind =] theorem isTOrthogonal_iff {n₁ n₂ n₃ : ℕ} {C D : Tensor3 ℝ n₁ n₂ n₃} :
    IsTOrthogonal C D ↔ ⟪C, D⟫_ℝ = 0 := Iff.rfl
/-- Symmetry of tensor orthogonality `IsTOrthogonal`. -/
theorem IsTOrthogonal.symm {n₁ n₂ n₃ : ℕ} {C D : Tensor3 ℝ n₁ n₂ n₃} (h : IsTOrthogonal C D) :
    IsTOrthogonal D C := by rwa [isTOrthogonal_iff, real_inner_comm]

/-! ### Section 2 (cont.): T-symmetric, T-SPD, and T-SPSD tensors -/

/-- A real tensor `C ∈ ℝ^{n × n × n₃}` is T-symmetric if `tTranspose C = C`. -/
def IsTSymmetric {n n₃ : ℕ} (C : Tensor3 ℝ n n n₃) : Prop := tTranspose C = C
/-- Unfolding characterization of `IsTSymmetric`. -/
theorem isTSymmetric_def {n n₃ : ℕ} (C : Tensor3 ℝ n n n₃) :
    IsTSymmetric C ↔ tTranspose C = C := Iff.rfl
/-- Simp characterization of `IsTSymmetric`. -/
@[simp, grind =] theorem isTSymmetric_iff {n n₃ : ℕ} {C : Tensor3 ℝ n n n₃} :
    IsTSymmetric C ↔ tTranspose C = C := Iff.rfl
/-- Self-adjointness `⟪C ⋆ X, Y⟫_ℝ = ⟪X, C ⋆ Y⟫_ℝ` of a T-symmetric tensor `C`. -/
theorem IsTSymmetric.inner_tProd_comm {n l n₃ : ℕ} {C : Tensor3 ℝ n n n₃}
    (hC : IsTSymmetric C) (X Y : Tensor3 ℝ n l n₃) :
    ⟪tProd C X, Y⟫_ℝ = ⟪X, tProd C Y⟫_ℝ := by rw [inner_tProd_left, hC]
/-- Symmetry of the bilinear first-slice trace for T-symmetric `C`. -/
theorem IsTSymmetric.firstSliceTrace_quad_comm {n l n₃ : ℕ} {C : Tensor3 ℝ n n n₃}
    (hC : IsTSymmetric C) (X Y : Tensor3 ℝ n l n₃) :
    firstSliceTrace (tProd (tProd (tTranspose X) C) Y) =
      firstSliceTrace (tProd (tProd (tTranspose Y) C) X) := by
  rw [firstSliceTrace_quad_eq_inner, firstSliceTrace_quad_eq_inner, real_inner_comm,
    hC.inner_tProd_comm]

/-- T-symmetric positive definite predicate: `C` is T-symmetric and each Fourier slice is
Hermitian positive definite. -/
def IsTSymmPosDef {n n₃ : ℕ} (C : Tensor3 ℝ n n n₃) : Prop :=
  IsTSymmetric C ∧ ∀ k : Fin n₃, (frontalSlice (fft3Real C) k).PosDef
/-- Unfolding characterization of `IsTSymmPosDef`. -/
theorem isTSymmPosDef_def {n n₃ : ℕ} (C : Tensor3 ℝ n n n₃) :
    IsTSymmPosDef C ↔ IsTSymmetric C ∧ ∀ k : Fin n₃, (frontalSlice (fft3Real C) k).PosDef :=
  Iff.rfl
/-- Characterization of `IsTSymmPosDef`. -/
@[grind =] theorem isTSymmPosDef_iff {n n₃ : ℕ} {C : Tensor3 ℝ n n n₃} :
    IsTSymmPosDef C ↔ IsTSymmetric C ∧ ∀ k : Fin n₃, (frontalSlice (fft3Real C) k).PosDef :=
  Iff.rfl
/-- Underlying T-symmetry of a T-symmetric positive definite tensor. -/
theorem IsTSymmPosDef.isTSymmetric {n n₃ : ℕ} {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) :
    IsTSymmetric C := hC.1

/-- T-symmetric positive semidefinite predicate: `C` is T-symmetric and each Fourier slice is
Hermitian positive semidefinite. -/
def IsTSymmPosSemidef {n n₃ : ℕ} (C : Tensor3 ℝ n n n₃) : Prop :=
  IsTSymmetric C ∧ ∀ k : Fin n₃, (frontalSlice (fft3Real C) k).PosSemidef
/-- Unfolding characterization of `IsTSymmPosSemidef`. -/
theorem isTSymmPosSemidef_def {n n₃ : ℕ} (C : Tensor3 ℝ n n n₃) :
    IsTSymmPosSemidef C ↔
      IsTSymmetric C ∧ ∀ k : Fin n₃, (frontalSlice (fft3Real C) k).PosSemidef := Iff.rfl
/-- Characterization of `IsTSymmPosSemidef`. -/
@[grind =] theorem isTSymmPosSemidef_iff {n n₃ : ℕ} {C : Tensor3 ℝ n n n₃} :
    IsTSymmPosSemidef C ↔
      IsTSymmetric C ∧ ∀ k : Fin n₃, (frontalSlice (fft3Real C) k).PosSemidef := Iff.rfl
/-- Every T-symmetric positive definite tensor is T-symmetric positive semidefinite. -/
theorem IsTSymmPosDef.isTSymmPosSemidef {n n₃ : ℕ} {C : Tensor3 ℝ n n n₃}
    (hC : IsTSymmPosDef C) : IsTSymmPosSemidef C := ⟨hC.1, fun k ↦ (hC.2 k).posSemidef⟩
/-- For any real tensor `C ∈ ℝ^{n₁ × n₂ × n₃}`, `Cᵀ ⋆ C` is T-symmetric positive semidefinite. -/
theorem isTSymmPosSemidef_tTranspose_tProd_self {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃) :
    IsTSymmPosSemidef (tProd (tTranspose C) C) := by
  refine ⟨by simp, fun k ↦ ?_⟩
  rw [frontalSlice_fft3Real_tProd, frontalSlice_fft3Real_tTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _
/-- Positive scalar multiple of a T-SPD tensor is T-SPD. -/
theorem IsTSymmPosDef.smul {n n₃ : ℕ} {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C)
    {c : ℝ} (hc : 0 < c) : IsTSymmPosDef (c • C) := by
  refine ⟨by rw [isTSymmetric_iff, tTranspose_smul, hC.1], fun k ↦ ?_⟩
  rw [fft3Real_smul, frontalSlice_smul]; exact (hC.2 k).smul (Complex.zero_lt_real.mpr hc)
/-- Sum of a T-SPD tensor and a T-SPSD tensor is T-SPD. -/
theorem IsTSymmPosDef.add_posSemidef {n n₃ : ℕ} {C D : Tensor3 ℝ n n n₃}
    (hC : IsTSymmPosDef C) (hD : IsTSymmPosSemidef D) : IsTSymmPosDef (C + D) := by
  refine ⟨by rw [isTSymmetric_iff, tTranspose_add, hC.1, hD.1], fun k ↦ ?_⟩
  rw [fft3Real_add, frontalSlice_add]; exact (hC.2 k).add_posSemidef (hD.2 k)

private lemma inner_tProd_eq_inv_n3_sum_re_quad {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (X : Tensor3 ℝ n l n₃) :
    ⟪tProd C X, X⟫_ℝ =
      (1 / (n₃ : ℝ)) * ∑ k : Fin n₃, ∑ j : Fin l,
        (star (fun i : Fin n ↦ frontalSlice (fft3Real X) k i j) ⬝ᵥ
          (frontalSlice (fft3Real C) k *ᵥ fun i : Fin n ↦ frontalSlice (fft3Real X) k i j)).re := by
  rw [real_inner_comm]
  have h := congrArg Complex.re (inner_eq_inv_n3_bdiag_fft3Real X (tProd C X))
  have hdot :
      star (Matrix.vec (bdiag (fft3Real X))) ⬝ᵥ Matrix.vec (bdiag (fft3Real (tProd C X))) =
        ∑ k : Fin n₃, ∑ j : Fin l,
          star (fun i : Fin n ↦ frontalSlice (fft3Real X) k i j) ⬝ᵥ
            (frontalSlice (fft3Real C) k *ᵥ fun i : Fin n ↦ frontalSlice (fft3Real X) k i j) := by
    rw [dotProduct, Fintype.sum_prod_type]
    have h1 (k : Fin n₃) (j : Fin l) :
        ∑ p : Fin n₃ × Fin n,
            star (Matrix.vec (bdiag (fft3Real X)) ((k, j), p)) *
              Matrix.vec (bdiag (fft3Real (tProd C X))) ((k, j), p) =
          star (fun i : Fin n ↦ frontalSlice (fft3Real X) k i j) ⬝ᵥ
            (frontalSlice (fft3Real C) k *ᵥ
              fun i : Fin n ↦ frontalSlice (fft3Real X) k i j) := by
      rw [bdiag_fft3Real_tProd, Fintype.sum_prod_type, Finset.sum_eq_single k]
      · simp only [Matrix.vec, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · simp [bdiag_apply, frontalSlice_apply]
        · intro r _ hr
          have hb0 : ∀ t : Fin n, bdiag (fft3Real X) (r, t) (k, j) = 0 := fun t ↦ by
            rw [bdiag_apply, ite_eq_right]; intro h; exact absurd h hr
          simp [hb0]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      · intro p _ hp
        have hb0 : ∀ i : Fin n, bdiag (fft3Real X) (p, i) (k, j) = 0 := fun i ↦ by
          rw [bdiag_apply, ite_eq_right]; intro h; exact absurd h hp
        simp [Matrix.vec, hb0]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    calc
      ∑ q : Fin n₃ × Fin l, ∑ p : Fin n₃ × Fin n,
          star (Matrix.vec (bdiag (fft3Real X)) (q, p)) *
            Matrix.vec (bdiag (fft3Real (tProd C X))) (q, p) =
        ∑ k : Fin n₃, ∑ j : Fin l, ∑ p : Fin n₃ × Fin n,
          star (Matrix.vec (bdiag (fft3Real X)) ((k, j), p)) *
            Matrix.vec (bdiag (fft3Real (tProd C X))) ((k, j), p) :=
          Fintype.sum_prod_type _
      _ = ∑ k : Fin n₃, ∑ j : Fin l,
          star (fun i : Fin n ↦ frontalSlice (fft3Real X) k i j) ⬝ᵥ
            (frontalSlice (fft3Real C) k *ᵥ fun i : Fin n ↦ frontalSlice (fft3Real X) k i j) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ h1 k j
  rw [Complex.ofReal_re,
    show (1 / (n₃ : ℂ)) = (((1 / (n₃ : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hdot] at h
  rw [h]; congr 1; rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun (k : Fin n₃) _ ↦ Complex.re_sum _ _

/-- Nonnegativity of `⟪C ⋆ X, X⟫_ℝ` for T-symmetric positive semidefinite `C`. -/
theorem IsTSymmPosSemidef.inner_tProd_nonneg {n l n₃ : ℕ} {C : Tensor3 ℝ n n n₃}
    (hC : IsTSymmPosSemidef C) (X : Tensor3 ℝ n l n₃) : 0 ≤ ⟪tProd C X, X⟫_ℝ := by
  rw [inner_tProd_eq_inv_n3_sum_re_quad]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact (Complex.nonneg_iff.mp ((hC.2 k).dotProduct_mulVec_nonneg _)).1
/-- Nonnegativity `0 ≤ firstSliceTrace ((Xᵀ ⋆ C) ⋆ X)` for T-SPD `C`. -/
theorem IsTSymmPosDef.firstSliceTrace_quad_nonneg {n l n₃ : ℕ} {C : Tensor3 ℝ n n n₃}
    (hC : IsTSymmPosDef C) (X : Tensor3 ℝ n l n₃) :
    0 ≤ firstSliceTrace (tProd (tProd (tTranspose X) C) X) := by
  rw [firstSliceTrace_quad_eq_inner]; exact hC.isTSymmPosSemidef.inner_tProd_nonneg X
/-- Nonnegativity `0 ≤ (frontalSlice ((Xᵀ ⋆ C) ⋆ X) 0).trace` for T-SPD `C` (`n₃ ≠ 0`). -/
theorem IsTSymmPosDef.frontalSlice_zero_trace_quad_nonneg {n l n₃ : ℕ} [NeZero n₃]
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (X : Tensor3 ℝ n l n₃) :
    0 ≤ (frontalSlice (tProd (tProd (tTranspose X) C) X) 0).trace := by
  rw [← firstSliceTrace_eq_trace_zero]; exact hC.firstSliceTrace_quad_nonneg X

/-- Strict positivity `0 < ⟪C ⋆ X, X⟫_ℝ` for T-SPD `C` and nonzero `X`. -/
theorem IsTSymmPosDef.inner_tProd_pos {n l n₃ : ℕ} {C : Tensor3 ℝ n n n₃}
    (hC : IsTSymmPosDef C) {X : Tensor3 ℝ n l n₃} (hX : X ≠ 0) : 0 < ⟪tProd C X, X⟫_ℝ := by
  have hn₃_pos : 0 < n₃ := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0
    apply hX; ext i j k; exact k.elim0
  have : NeZero n₃ := ⟨hn₃_pos.ne'⟩
  have hX_hat : fft3Real X ≠ 0 := fun h0 ↦ hX (fft3Real_injective (by simpa using h0))
  obtain ⟨⟨i₀, j₀, k₀⟩, hne⟩ : ∃ idx : Fin n × Fin l × Fin n₃, fft3Real X idx ≠ 0 := by
    by_contra h_all; push Not at h_all
    apply hX_hat; ext i j k; exact h_all (i, j, k)
  rw [inner_tProd_eq_inv_n3_sum_re_quad]
  refine mul_pos (by positivity) (Finset.sum_pos' (fun k _ ↦ Finset.sum_nonneg fun j _ ↦
    (Complex.nonneg_iff.mp ((hC.2 k).posSemidef.dotProduct_mulVec_nonneg _)).1) ⟨k₀,
      Finset.mem_univ _, Finset.sum_pos' (fun j _ ↦
        (Complex.nonneg_iff.mp ((hC.2 k₀).posSemidef.dotProduct_mulVec_nonneg _)).1) ⟨j₀,
          Finset.mem_univ _, ?_⟩⟩)
  have hv_ne : (fun i : Fin n ↦ frontalSlice (fft3Real X) k₀ i j₀) ≠ 0 :=
    fun hv0 ↦ hne (by rw [← frontalSlice_apply (fft3Real X) k₀ i₀ j₀]; exact congrFun hv0 i₀)
  exact (Complex.pos_iff.mp ((hC.2 k₀).dotProduct_mulVec_pos hv_ne)).1

/-- Strict positivity `0 < firstSliceTrace ((Xᵀ ⋆ C) ⋆ X)` for T-SPD `C` and nonzero `X`. -/
theorem IsTSymmPosDef.firstSliceTrace_quad_pos {n l n₃ : ℕ} {C : Tensor3 ℝ n n n₃}
    (hC : IsTSymmPosDef C) {X : Tensor3 ℝ n l n₃} (hX : X ≠ 0) :
    0 < firstSliceTrace (tProd (tProd (tTranspose X) C) X) := by
  rw [firstSliceTrace_quad_eq_inner]; exact hC.inner_tProd_pos hX

/-- `firstSliceTrace ((Xᵀ ⋆ C) ⋆ X) = 0 ↔ X = 0` for T-SPD `C`. -/
theorem IsTSymmPosDef.firstSliceTrace_quad_eq_zero_iff {n l n₃ : ℕ} {C : Tensor3 ℝ n n n₃}
    (hC : IsTSymmPosDef C) (X : Tensor3 ℝ n l n₃) :
    firstSliceTrace (tProd (tProd (tTranspose X) C) X) = 0 ↔ X = 0 :=
  ⟨fun h0 ↦ by by_contra hX; exact (hC.firstSliceTrace_quad_pos hX).ne' h0,
    fun h0 ↦ by subst h0; simp⟩

/-- T-SPD cancellation: `C ⋆ X = 0 ↔ X = 0` when `C` is T-SPD. -/
theorem IsTSymmPosDef.tProd_eq_zero_iff {n l n₃ : ℕ} {C : Tensor3 ℝ n n n₃}
    (hC : IsTSymmPosDef C) (X : Tensor3 ℝ n l n₃) : tProd C X = 0 ↔ X = 0 :=
  ⟨fun h0 ↦ (hC.firstSliceTrace_quad_eq_zero_iff X).mp (by
    rw [firstSliceTrace_quad_eq_inner, h0, inner_zero_left]),
    fun h0 ↦ by subst h0; simp⟩

/-- Every T-symmetric positive definite tensor `C` is T-invertible. -/
theorem IsTSymmPosDef.isTInvertible {n n₃ : ℕ} {C : Tensor3 ℝ n n n₃}
    (hC : IsTSymmPosDef C) : IsTInvertible C := by
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · exact ⟨0, by ext i j k; exact k.elim0, by ext i j k; exact k.elim0⟩
  · have : NeZero n₃ := ⟨hn₃.ne'⟩
    have hdet : ∀ k : Fin n₃, IsUnit (frontalSlice (fft3Real C) k).det :=
      fun k ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hC.2 k).isUnit
    let D_hat : Tensor3 ℂ n n n₃ := tensor3OfSlices fun k ↦ (frontalSlice (fft3Real C) k)⁻¹
    let D : Tensor3 ℝ n n n₃ := tensor3OfFn fun i j k ↦ (ifft3 D_hat (i, j, k)).re
    have hD_hat_conj : ∀ k : Fin n₃,
        frontalSlice D_hat (-k) = (frontalSlice D_hat k).map star := fun k ↦ by
      simp only [D_hat, frontalSlice_tensor3OfSlices, frontalSlice_fft3Real_neg]
      have hmul :
          (frontalSlice (fft3Real C) k).map star *
            (frontalSlice (fft3Real C) k)⁻¹.map star = 1 := by
        have hmap :
            (frontalSlice (fft3Real C) k * (frontalSlice (fft3Real C) k)⁻¹).map
                (starRingEnd ℂ) =
              (frontalSlice (fft3Real C) k).map (starRingEnd ℂ) *
                (frontalSlice (fft3Real C) k)⁻¹.map (starRingEnd ℂ) :=
          Matrix.map_mul
        rw [Matrix.mul_nonsing_inv _ (hdet k)] at hmap
        have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) = 1 := by
          ext a b; simp [Matrix.one_apply, apply_ite]
        rw [h1] at hmap
        exact hmap.symm
      exact Matrix.inv_eq_right_inv hmul
    have hD_complex : toComplex3 D = ifft3 D_hat := by
      ext i j k; simp only [D, toComplex3_apply, tensor3OfFn_apply]
      have hre : (ifft3 D_hat (i, j, k)).im = 0 := by
        have him : star (ifft3 D_hat (i, j, k)) = ifft3 D_hat (i, j, k) := by
          simp only [ifft3_apply, Matrix.mulVec, dotProduct, tube_apply, Matrix.smul_apply,
            Matrix.conjTranspose_apply, smul_eq_mul, star_sum, star_mul']
          refine (Fintype.sum_equiv (Equiv.neg (Fin n₃)) _ _ fun m ↦ ?_).symm
          have hdm : D_hat (i, j, -m) = star (D_hat (i, j, m)) := by
            have := congrFun (congrFun (hD_hat_conj m) i) j; simpa using this
          have hdft : dftMatrix n₃ (-m) k = star (dftMatrix n₃ m k) := by
            have h1 := dftMatrix_neg_right k (-m)
            have ht (a b : Fin n₃) : dftMatrix n₃ a b = dftMatrix n₃ b a :=
              congrFun (congrFun (dftMatrix_transpose n₃).symm a) b
            rw [ht k (-m), neg_neg, ht k m] at h1
            exact (star_eq_iff_star_eq.mp h1.symm).symm
          have hnat : star ((n₃ : ℂ)⁻¹) = (n₃ : ℂ)⁻¹ := by simp
          simp only [Equiv.neg_apply, hdm, hdft, hnat, star_star]
        exact Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using him)
      exact Complex.ext rfl hre.symm
    have hfft_D : fft3Real D = D_hat := by rw [fft3Real_def, hD_complex, fft3_ifft3]
    refine ⟨D, (eq_tProd_iff_bdiag_fft3Real.mpr ?_).symm,
      (eq_tProd_iff_bdiag_fft3Real.mpr ?_).symm⟩
    · rw [← bdiag_fft3Real_tProd, bdiag_fft3Real_tProd, hfft_D, bdiag_mul]
      rw [bdiag_def, bdiag_def]; congr 1; funext k
      rw [frontalSlice_fft3Real_tIdentity]
      simp only [D_hat, frontalSlice_tensor3OfSlices]
      exact (Matrix.mul_nonsing_inv _ (hdet k)).symm
    · rw [← bdiag_fft3Real_tProd, bdiag_fft3Real_tProd, hfft_D, bdiag_mul]
      rw [bdiag_def, bdiag_def]; congr 1; funext k
      rw [frontalSlice_fft3Real_tIdentity]
      simp only [D_hat, frontalSlice_tensor3OfSlices]
      exact (Matrix.nonsing_inv_mul _ (hdet k)).symm

/-- The identity tensor `tIdentity n n₃` is T-symmetric positive definite. -/
theorem isTSymmPosDef_tIdentity (n n₃ : ℕ) : IsTSymmPosDef (tIdentity n n₃) :=
  ⟨tTranspose_tIdentity n n₃, fun k ↦ by
    rw [frontalSlice_fft3Real_tIdentity]; exact Matrix.PosDef.one⟩

/-! ### Section 2 (cont.): Vectorization-Kronecker identities and orthogonal sequences -/

/-- `vec (a · bᵀ) = b ⊗ᵥ a` (where `a` is an `m`-vector and `b` is an `n`-vector). -/
theorem vec_col_mul_transpose {R m n : Type*} [AddCommMonoid R] [CommSemigroup R]
    (a : m → R) (b : n → R) :
    Matrix.vec (Matrix.replicateCol (Fin 1) a * (Matrix.replicateCol (Fin 1) b)ᵀ) =
      fun p : n × m ↦ b p.1 * a p.2 := by
  ext ⟨j, i⟩
  simp [Matrix.vec, Matrix.mul_apply, Matrix.replicateCol_apply, mul_comm]

/-- Kronecker-vectorization identity `vec(C · X · D) = (Dᵀ ⊗ₖ C) *ᵥ vec(X)`. -/
theorem vec_mul_mul_eq_kronecker_mulVec {R m p q n : Type*} [NonUnitalCommSemiring R]
    [Fintype p] [Fintype q] (C : Matrix m p R) (X : Matrix p q R) (D : Matrix q n R) :
    Matrix.vec (C * X * D) = (Dᵀ ⊗ₖ C) *ᵥ Matrix.vec X := by
  ext ⟨j, i⟩
  simp only [Matrix.vec, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  calc
    ∑ x : q, ∑ x_1 : p, C i x_1 * X x_1 x * D x j =
      ∑ x : q, ∑ x_1 : p, D x j * C i x_1 * X x_1 x :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ by
        simp only [mul_left_comm, mul_comm]
    _ = ∑ x : q, ∑ x_1 : p, D x j * C i x_1 * X x_1 x := by rfl

/-- Infinite orthogonal sequence predicate: `R k ≠ 0` and pairwise orthogonal (`⟪R j, R k⟫ = 0`). -/
def IsOrthogonalTensorSeq {n n₂ n₃ : ℕ} (R : ℕ → Tensor3 ℝ n n₂ n₃) : Prop :=
  (∀ k : ℕ, R k ≠ 0) ∧ ∀ j k : ℕ, j ≠ k → ⟪R j, R k⟫_ℝ = 0
/-- Unfolding characterization of `IsOrthogonalTensorSeq`. -/
theorem isOrthogonalTensorSeq_def {n n₂ n₃ : ℕ} (R : ℕ → Tensor3 ℝ n n₂ n₃) :
    IsOrthogonalTensorSeq R ↔ (∀ k : ℕ, R k ≠ 0) ∧ ∀ j k : ℕ, j ≠ k → ⟪R j, R k⟫_ℝ = 0 :=
  Iff.rfl
/-- Characterization of `IsOrthogonalTensorSeq`. -/
@[grind =] theorem isOrthogonalTensorSeq_iff {n n₂ n₃ : ℕ} {R : ℕ → Tensor3 ℝ n n₂ n₃} :
    IsOrthogonalTensorSeq R ↔ (∀ k : ℕ, R k ≠ 0) ∧ ∀ j k : ℕ, j ≠ k → ⟪R j, R k⟫_ℝ = 0 :=
  Iff.rfl

/-- Infinite `C`-orthogonal sequence predicate: `P k ≠ 0` and pairwise `C`-orthogonal. -/
def IsCOrthogonalTensorSeq {n n₂ n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (P : ℕ → Tensor3 ℝ n n₂ n₃) : Prop :=
  (∀ k : ℕ, P k ≠ 0) ∧ ∀ j k : ℕ, j ≠ k → ⟪tProd C (P j), P k⟫_ℝ = 0
/-- Unfolding characterization of `IsCOrthogonalTensorSeq`. -/
theorem isCOrthogonalTensorSeq_def {n n₂ n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (P : ℕ → Tensor3 ℝ n n₂ n₃) :
    IsCOrthogonalTensorSeq C P ↔
      (∀ k : ℕ, P k ≠ 0) ∧ ∀ j k : ℕ, j ≠ k → ⟪tProd C (P j), P k⟫_ℝ = 0 :=
  Iff.rfl
/-- Characterization of `IsCOrthogonalTensorSeq`. -/
@[grind =] theorem isCOrthogonalTensorSeq_iff {n n₂ n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} {P : ℕ → Tensor3 ℝ n n₂ n₃} :
    IsCOrthogonalTensorSeq C P ↔
      (∀ k : ℕ, P k ≠ 0) ∧ ∀ j k : ℕ, j ≠ k → ⟪tProd C (P j), P k⟫_ℝ = 0 :=
  Iff.rfl

/-- Finite pairwise orthogonal sequence predicate on `Tensor3 ℝ`. -/
def IsPairwiseTOrthogonal {n n₂ n₃ : ℕ} (R : ℕ → Tensor3 ℝ n n₂ n₃) : Prop :=
  ∀ j k : ℕ, j ≠ k → ⟪R j, R k⟫_ℝ = 0
/-- Unfolding characterization of `IsPairwiseTOrthogonal`. -/
theorem isPairwiseTOrthogonal_def {n n₂ n₃ : ℕ} (R : ℕ → Tensor3 ℝ n n₂ n₃) :
    IsPairwiseTOrthogonal R ↔ ∀ j k : ℕ, j ≠ k → ⟪R j, R k⟫_ℝ = 0 := Iff.rfl
/-- Characterization of `IsPairwiseTOrthogonal`. -/
@[grind =] theorem isPairwiseTOrthogonal_iff {n n₂ n₃ : ℕ} {R : ℕ → Tensor3 ℝ n n₂ n₃} :
    IsPairwiseTOrthogonal R ↔ ∀ j k : ℕ, j ≠ k → ⟪R j, R k⟫_ℝ = 0 := Iff.rfl

/-- Finite pairwise `C`-orthogonal sequence predicate on `Tensor3 ℝ`. -/
def IsPairwiseTCOrthogonal {n n₂ n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (P : ℕ → Tensor3 ℝ n n₂ n₃) : Prop :=
  ∀ j k : ℕ, j ≠ k → ⟪tProd C (P j), P k⟫_ℝ = 0
/-- Unfolding characterization of `IsPairwiseTCOrthogonal`. -/
theorem isPairwiseTCOrthogonal_def {n n₂ n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (P : ℕ → Tensor3 ℝ n n₂ n₃) :
    IsPairwiseTCOrthogonal C P ↔ ∀ j k : ℕ, j ≠ k → ⟪tProd C (P j), P k⟫_ℝ = 0 := Iff.rfl
/-- Characterization of `IsPairwiseTCOrthogonal`. -/
@[grind =] theorem isPairwiseTCOrthogonal_iff {n n₂ n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} {P : ℕ → Tensor3 ℝ n n₂ n₃} :
    IsPairwiseTCOrthogonal C P ↔ ∀ j k : ℕ, j ≠ k → ⟪tProd C (P j), P k⟫_ℝ = 0 := Iff.rfl

/-- Finite `Fin m`-indexed orthogonal family of nonzero tensors. -/
def IsFiniteOrthogonalTensorSeq {m n n₂ n₃ : ℕ} (R : Fin m → Tensor3 ℝ n n₂ n₃) : Prop :=
  (∀ k : Fin m, R k ≠ 0) ∧ ∀ j k : Fin m, j ≠ k → ⟪R j, R k⟫_ℝ = 0
/-- Unfolding characterization of `IsFiniteOrthogonalTensorSeq`. -/
theorem isFiniteOrthogonalTensorSeq_def {m n n₂ n₃ : ℕ} (R : Fin m → Tensor3 ℝ n n₂ n₃) :
    IsFiniteOrthogonalTensorSeq R ↔
      (∀ k : Fin m, R k ≠ 0) ∧ ∀ j k : Fin m, j ≠ k → ⟪R j, R k⟫_ℝ = 0 :=
  Iff.rfl
/-- Characterization of `IsFiniteOrthogonalTensorSeq`. -/
@[grind =] theorem isFiniteOrthogonalTensorSeq_iff {m n n₂ n₃ : ℕ}
    {R : Fin m → Tensor3 ℝ n n₂ n₃} :
    IsFiniteOrthogonalTensorSeq R ↔
      (∀ k : Fin m, R k ≠ 0) ∧ ∀ j k : Fin m, j ≠ k → ⟪R j, R k⟫_ℝ = 0 :=
  Iff.rfl

/-- Finite `Fin m`-indexed `C`-orthogonal family of nonzero tensors. -/
def IsFiniteCOrthogonalTensorSeq {m n n₂ n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (P : Fin m → Tensor3 ℝ n n₂ n₃) : Prop :=
  (∀ k : Fin m, P k ≠ 0) ∧ ∀ j k : Fin m, j ≠ k → ⟪tProd C (P j), P k⟫_ℝ = 0
/-- Unfolding characterization of `IsFiniteCOrthogonalTensorSeq`. -/
theorem isFiniteCOrthogonalTensorSeq_def {m n n₂ n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (P : Fin m → Tensor3 ℝ n n₂ n₃) :
    IsFiniteCOrthogonalTensorSeq C P ↔
      (∀ k : Fin m, P k ≠ 0) ∧ ∀ j k : Fin m, j ≠ k → ⟪tProd C (P j), P k⟫_ℝ = 0 :=
  Iff.rfl
/-- Characterization of `IsFiniteCOrthogonalTensorSeq`. -/
@[grind =] theorem isFiniteCOrthogonalTensorSeq_iff {m n n₂ n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} {P : Fin m → Tensor3 ℝ n n₂ n₃} :
    IsFiniteCOrthogonalTensorSeq C P ↔
      (∀ k : Fin m, P k ≠ 0) ∧ ∀ j k : Fin m, j ≠ k → ⟪tProd C (P j), P k⟫_ℝ = 0 :=
  Iff.rfl

/-- Finite-dimensional orthogonal bound: any `Fin m`-indexed family of pairwise orthogonal
nonzero tensors in `ℝ^{n₁ × l × n₃}` has `m ≤ n₁ * l * n₃`. -/
theorem card_le_of_isFiniteOrthogonalTensorSeq {m n₁ l n₃ : ℕ}
    (R : Fin m → Tensor3 ℝ n₁ l n₃) (hR : IsFiniteOrthogonalTensorSeq R) :
    m ≤ n₁ * l * n₃ := by
  have hli : LinearIndependent ℝ R := linearIndependent_of_ne_zero_of_inner_eq_zero hR.1 hR.2
  have hle : m ≤ Module.finrank ℝ (Tensor3 ℝ n₁ l n₃) := by
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← mul_assoc] at hle
  exact hle

/-- No infinite sequence of nonzero pairwise orthogonal tensors exists in `ℝ^{n₁ × l × n₃}`. -/
theorem not_isOrthogonalTensorSeq {n₁ l n₃ : ℕ} (R : ℕ → Tensor3 ℝ n₁ l n₃) :
    ¬ IsOrthogonalTensorSeq R := by
  intro hR
  let N := n₁ * l * n₃ + 1
  have hfin : IsFiniteOrthogonalTensorSeq (fun k : Fin N ↦ R k) :=
    ⟨fun k ↦ hR.1 k, fun j k hjk ↦ hR.2 j k (Fin.val_ne_of_ne hjk)⟩
  have hle := card_le_of_isFiniteOrthogonalTensorSeq _ hfin
  omega

/-- Finite-dimensional `C`-orthogonal bound: for T-SPD `C`, any `Fin m`-indexed family of
pairwise `C`-orthogonal nonzero tensors in `ℝ^{n × l × n₃}` has `m ≤ n * l * n₃`. -/
theorem card_le_of_isFiniteCOrthogonalTensorSeq {m n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C)
    (P : Fin m → Tensor3 ℝ n l n₃) (hP : IsFiniteCOrthogonalTensorSeq C P) :
    m ≤ n * l * n₃ := by
  have hli : LinearIndependent ℝ P := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : tProd C (∑ k : Fin m, c k • P k) = ∑ k : Fin m, c k • tProd C (P k) := by
      clear hc
      induction (Finset.univ : Finset (Fin m)) using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, tProd_add, tProd_smul, ih]
    have h0 : ⟪tProd C (∑ k : Fin m, c k • P k), P i⟫_ℝ = 0 := by
      rw [hc, tProd_zero, inner_zero_left]
    rw [hsum, sum_inner] at h0
    have hterm : ∑ k : Fin m, c k * ⟪tProd C (P k), P i⟫_ℝ = c i * ⟪tProd C (P i), P i⟫_ℝ := by
      refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ _) hi)
      rw [hP.2 k i hki, mul_zero]
    simp_rw [real_inner_smul_left] at h0
    rw [hterm] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hC.inner_tProd_pos (hP.1 i)).ne'
  have hle : m ≤ Module.finrank ℝ (Tensor3 ℝ n l n₃) := by
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← mul_assoc] at hle
  exact hle

/-- No infinite sequence of nonzero pairwise `C`-orthogonal tensors exists for T-SPD `C`. -/
theorem not_isCOrthogonalTensorSeq {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (P : ℕ → Tensor3 ℝ n l n₃) :
    ¬ IsCOrthogonalTensorSeq C P := by
  intro hP
  let N := n * l * n₃ + 1
  have hfin : IsFiniteCOrthogonalTensorSeq C (fun k : Fin N ↦ P k) :=
    ⟨fun k ↦ hP.1 k, fun j k hjk ↦ hP.2 j k (Fin.val_ne_of_ne hjk)⟩
  have hle := card_le_of_isFiniteCOrthogonalTensorSeq hC _ hfin
  omega

end Papers.arxiv_2504_17861
