module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "Universal Solution to
   Kronecker Product Decomposition", arXiv:2509.22373, https://arxiv.org/abs/2509.22373.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import PaperLib.LinearAlgebra.SemiTensorProduct.LexUnfolding
public import Papers.arxiv_2509_22373.Prerequisites.LinearAlgebra.SemiTensorProduct.HeadIndexMDA

/-!
# Preliminaries on Semi-Tensor Product, Index Monoid, and Hypermatrices

Foundational definitions and algebraic properties for left semi-tensor products (STP) of
matrices, hypervectors, swap matrices, monic Kronecker decomposition uniqueness, the
lexicographic index monoid, hypermatrix matricizations, and mode-permutation matrices,
formalized under standard Lean axioms.

## Main declarations

* Left STP of matrices: `stp`, `stp_eq_mul`, `stp_assoc`, `stp_add_left`, `stp_add_right`,
  `transpose_stp`, `isUnit_stp`, `stp_inv`, `stp_colVec_colVec`, `stp_rowVec_rowVec`.
* Hypervectors, swap matrix, and monic uniqueness: `IsHypervector`, `headIndex`, `headVal`,
  `IsMonic`, `stp_colVec_eq`, `swapMatrix`, `swapMatrixSq`, `swapMatrix_col_eq`,
  `swapMatrix_mulVec_vecKronecker`, `swapMatrix_stp_colVec`, `existsUnique_monic_decomp`,
  `span_range_eq_of_decomp_eq`.
* Index monoid and hypermatrices: `doubleIndexEncode`, `doubleIndexDecode`, `indexEncode`,
  `indexDecode`, `one_based_indexEncode_eq`, `one_based_indexDecode_eq`,
  `one_based_indexDecode_zero_eq`, `index_assoc_iso`, `IndexMonoid`, `indexMonoidEquiv`,
  `Hypermatrix`, `matricize`, `vectorForm`, and worked multidimensional examples.
* Permutation transpose and permutation matrices: `sigmaTranspose`, `permMatrix`,
  `vectorForm_sigmaTranspose`, `permMatrix_mulVec_iteratedSemiTensorVec`,
  `existsUnique_permMatrix`, and a worked three-mode permutation example.
-/

public section

namespace Matrix

export PaperLib.Matrix (kroneckerReindex kroneckerReindex_def kroneckerReindex_apply
  kroneckerReindex_apply_finProdFinEquiv smul_kroneckerReindex)

end Matrix

namespace Papers.arxiv_2509_22373

open scoped Kronecker

/-! ### 1. Left Semi-Tensor Product of Matrices -/

section MatrixSTP

variable {m n p q r s : ℕ} {R : Type*}

/-- Left semi-tensor product `A ⋉ B` of an `m × n` matrix `A` and a `p × q` matrix `B`,
defined via `t = lcm n p` as `(A ⊗ I_{t/n}) * (B ⊗ I_{t/p})`. -/
def stp [Semiring R] (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    Matrix (Fin (m * (Nat.lcm n p / n))) (Fin (q * (Nat.lcm n p / p))) R :=
  Matrix.semiTensor A B

/-- Definitional expansion of `stp`. -/
theorem stp_def [Semiring R] (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    stp A B = Matrix.semiTensor A B := by rfl

/-- Entrywise evaluation of `stp`. -/
@[simp, grind =] theorem stp_apply [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (i : Fin (m * (Nat.lcm n p / n))) (j : Fin (q * (Nat.lcm n p / p))) :
    stp A B i j = Matrix.semiTensor A B i j := by rfl

/-- When inner dimensions match (`n = p ≠ 0`), `stp` reduces to classical matrix product. -/
theorem stp_eq_mul [Semiring R] (hn : n ≠ 0)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin q) R) :
    Matrix.reindex
        (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hn), mul_one]))
        (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hn), mul_one]))
        (stp A B) = A * B :=
  Matrix.semiTensor_eq_mul hn A B

/-- Associativity of the left semi-tensor product for matrices of arbitrary dimensions. -/
theorem stp_assoc [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (C : Matrix (Fin r) (Fin s) R) :
    Matrix.reindex
        (finCongr (Matrix.semiTensor_assoc_row_eq m n p q r))
        (finCongr (Matrix.semiTensor_assoc_col_eq n p q r s))
        (stp (stp A B) C) = stp A (stp B C) :=
  Matrix.semiTensor_assoc A B C

/-- Left distributivity of `stp` over matrix addition. -/
theorem stp_add_left [Semiring R]
    (A₁ A₂ : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    stp (A₁ + A₂) B = stp A₁ B + stp A₂ B :=
  Matrix.semiTensor_add_left A₁ A₂ B

/-- Right distributivity of `stp` over matrix addition. -/
theorem stp_add_right [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) (B₁ B₂ : Matrix (Fin p) (Fin q) R) :
    stp A (B₁ + B₂) = stp A B₁ + stp A B₂ :=
  Matrix.semiTensor_add_right A B₁ B₂

/-- Transpose reversal `(A ⋉ B)ᵀ = Bᵀ ⋉ Aᵀ` up to canonical `finCongr`. -/
theorem transpose_stp [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    Matrix.reindex
        (finCongr (by rw [Nat.lcm_comm] : q * (Nat.lcm n p / p) = q * (Nat.lcm p n / p)))
        (finCongr (by rw [Nat.lcm_comm] : m * (Nat.lcm n p / n) = m * (Nat.lcm p n / n)))
        (Matrix.transpose (stp A B)) = stp (Matrix.transpose B) (Matrix.transpose A) :=
  Matrix.transpose_semiTensor A B

/-- Invertibility of the left semi-tensor product of invertible square matrices. -/
theorem isUnit_stp [CommRing R] {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin p) (Fin p) R}
    (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (Matrix.reindex
      (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left m p)))
      (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right m p)))
      (stp A B)) :=
  Matrix.isUnit_semiTensor hA hB

/-- Inverse reversal `(A ⋉ B)⁻¹ = B⁻¹ ⋉ A⁻¹` for invertible square matrices. -/
theorem stp_inv [CommRing R] {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin p) (Fin p) R}
    (hA : IsUnit A) (hB : IsUnit B) :
    (Matrix.reindex
      (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left m p)))
      (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right m p)))
      (stp A B))⁻¹ =
    Matrix.reindex
      (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_left p m)).trans (Nat.lcm_comm p m)))
      (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_right p m)).trans (Nat.lcm_comm p m)))
      (stp B⁻¹ A⁻¹) :=
  Matrix.semiTensor_inv hA hB

/-- Left STP of two column vectors (`n ≠ 0`) equals their Kronecker product `x ⊗ y`. -/
theorem stp_colVec_colVec [Semiring R] (hn : n ≠ 0) (x : Fin m → R) (y : Fin n → R) :
    Matrix.reindex
        (finCongr (by simp : m * (Nat.lcm 1 n / 1) = m * n))
        (finCongr (by rw [Nat.lcm_one_left, Nat.div_self (Nat.pos_of_ne_zero hn), mul_one]))
        (stp (Matrix.stpColMat x) (Matrix.stpColMat y)) =
      Matrix.stpColMat (Matrix.vecKronecker x y) :=
  Matrix.semiTensor_colVec_colVec hn x y

/-- Left STP of two row vectors (`m ≠ 0`) equals the reversed Kronecker product `η ⊗ ξ`. -/
theorem stp_rowVec_rowVec [CommSemiring R] (hm : m ≠ 0) (ξ : Fin m → R) (η : Fin n → R) :
    Matrix.reindex
        (finCongr (by rw [Nat.lcm_one_right, Nat.div_self (Nat.pos_of_ne_zero hm), mul_one]))
        (finCongr (by simp : n * (Nat.lcm m 1 / 1) = n * m))
        (stp (Matrix.stpRowMat ξ) (Matrix.stpRowMat η)) =
      Matrix.stpRowMat (Matrix.vecKronecker η ξ) :=
  Matrix.semiTensor_rowVec_rowVec hm ξ η

end MatrixSTP

/-! ### 2. Hypervectors, Swap Matrix, and Monic Decomposition Uniqueness -/

section HypervectorsAndSwap

/-- A vector `V : Fin (∏ s, n s) → R` is a hypervector of order `d` and dimensions `n` if it
factors as an iterated semi-tensor product `Matrix.iteratedSemiTensorVec x`. -/
def IsHypervector {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (V : Fin (∏ s, n s) → R) : Prop :=
  Matrix.IsKroneckerDecomposableVec V

/-- Definitional expansion of `IsHypervector`. -/
theorem isHypervector_def {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R] :
    IsHypervector (n := n) (R := R) = Matrix.IsKroneckerDecomposableVec := by rfl

/-- A vector is a hypervector iff it equals `Matrix.iteratedSemiTensorVec x` for some tuple `x`. -/
@[simp, grind =] theorem isHypervector_iff {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    {V : Fin (∏ s, n s) → R} :
    IsHypervector V ↔ ∃ x : (s : Fin d) → Fin (n s) → R, V = Matrix.iteratedSemiTensorVec x :=
  Matrix.isKroneckerDecomposableVec_iff

/-- Head index of a nonzero vector `V : Fin N → R`: the least index `k` where `V k ≠ 0`. -/
noncomputable def headIndex {N : ℕ} {R : Type*} [Zero R] (V : Fin N → R) (hV : V ≠ 0) : Fin N :=
  Matrix.vecHeadIndex V hV

/-- Definitional expansion of `headIndex`. -/
theorem headIndex_def {N : ℕ} {R : Type*} [Zero R] (V : Fin N → R) (hV : V ≠ 0) :
    headIndex V hV = Matrix.vecHeadIndex V hV := by rfl

/-- Head value `V (headIndex V hV)` of a nonzero vector `V : Fin N → R`. -/
noncomputable def headVal {N : ℕ} {R : Type*} [Zero R] (V : Fin N → R) (hV : V ≠ 0) : R :=
  Matrix.vecHeadVal V hV

/-- Definitional expansion of `headVal`. -/
theorem headVal_def {N : ℕ} {R : Type*} [Zero R] (V : Fin N → R) (hV : V ≠ 0) :
    headVal V hV = V (headIndex V hV) :=
  Matrix.vecHeadVal_def V hV

/-- Bridge equating `headVal` with `Matrix.vecHeadVal`. -/
theorem headVal_eq_vecHeadVal {N : ℕ} {R : Type*} [Zero R] (V : Fin N → R) (hV : V ≠ 0) :
    headVal V hV = Matrix.vecHeadVal V hV := by rfl

/-- A nonzero vector `V : Fin N → R` is monic if its head value equals `1`. -/
def IsMonic {N : ℕ} {R : Type*} [Zero R] [One R] (V : Fin N → R) (hV : V ≠ 0) : Prop :=
  headVal V hV = 1

/-- Definitional expansion of `IsMonic`. -/
theorem isMonic_def {N : ℕ} {R : Type*} [Zero R] [One R] (V : Fin N → R) (hV : V ≠ 0) :
    IsMonic V hV = (headVal V hV = 1) := by rfl

/-- Characterization of `IsMonic` as `headVal V hV = 1`. -/
@[simp, grind =] theorem isMonic_iff {N : ℕ} {R : Type*} [Zero R] [One R]
    {V : Fin N → R} (hV : V ≠ 0) :
    IsMonic V hV ↔ headVal V hV = 1 := by rfl

/-- Pseudo-commutativity of a column vector `x : Fin t → R` with a matrix `A` (`p × q`):
`x ⋉ A = (I_t ⊗ A) ⋉ x` for `t, p, q ≠ 0`. -/
theorem stp_colVec_eq {t p q : ℕ} {R : Type*} [CommSemiring R]
    (ht : t ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (x : Fin t → R) (A : Matrix (Fin p) (Fin q) R) :
    Matrix.reindex
        (finCongr (by rw [Nat.lcm_one_left, Nat.div_one, Nat.lcm_eq_left (dvd_mul_right t q),
          Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero ht hq)), mul_one]))
        (finCongr (by rw [Nat.lcm_one_left, Nat.div_self (Nat.pos_of_ne_zero hp), mul_one,
          Nat.lcm_eq_left (dvd_mul_right t q), Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero ht),
          one_mul]))
        (stp (Matrix.stpColMat x) A) =
      stp (Matrix.kroneckerReindex (1 : Matrix (Fin t) (Fin t) R) A) (Matrix.stpColMat x) :=
  Matrix.semiTensor_colVec_eq ht hp hq x A

/-- Rectangular swap matrix `W_{[m, n]}` (`(n * m) × (m * n)`). -/
def swapMatrix (m n : ℕ) (R : Type*) [Semiring R] : Matrix (Fin (n * m)) (Fin (m * n)) R :=
  Matrix.stpSwapMatrix m n R

/-- Definitional expansion of `swapMatrix`. -/
theorem swapMatrix_def (m n : ℕ) (R : Type*) [Semiring R] :
    swapMatrix m n R = Matrix.stpSwapMatrix m n R := by rfl

/-- Entrywise evaluation of `swapMatrix`. -/
@[simp, grind =] theorem swapMatrix_apply (m n : ℕ) (R : Type*) [Semiring R]
    (r : Fin (n * m)) (c : Fin (m * n)) :
    swapMatrix m n R r c =
      if (finProdFinEquiv.symm r).swap = finProdFinEquiv.symm c then 1 else 0 :=
  Matrix.stpSwapMatrix_apply m n R r c

/-- Square swap matrix `W_{[m, n]}` (`(m * n) × (m * n)`). -/
def swapMatrixSq (m n : ℕ) (R : Type*) [Semiring R] : Matrix (Fin (m * n)) (Fin (m * n)) R :=
  Matrix.stpSwapMatrixSq m n R

/-- Definitional expansion of `swapMatrixSq`. -/
theorem swapMatrixSq_def (m n : ℕ) (R : Type*) [Semiring R] :
    swapMatrixSq m n R = Matrix.stpSwapMatrixSq m n R := by rfl

/-- Entrywise evaluation of `swapMatrixSq`. -/
@[simp, grind =] theorem swapMatrixSq_apply (m n : ℕ) (R : Type*) [Semiring R]
    (r c : Fin (m * n)) :
    swapMatrixSq m n R r c = swapMatrix m n R (Fin.cast (Nat.mul_comm m n) r) c :=
  Matrix.stpSwapMatrixSq_apply m n R r c

/-- Block-column characterization `W_{[m, n]} = [I_n ⊗ δ_m^1, ..., I_n ⊗ δ_m^m]`. -/
theorem swapMatrix_col_eq (m n : ℕ) (R : Type*) [Semiring R]
    (i : Fin m) (j : Fin n) (r : Fin (n * m)) :
    swapMatrix m n R r (finProdFinEquiv (i, j)) =
      Matrix.kroneckerReindex (1 : Matrix (Fin n) (Fin n) R)
        (Matrix.stpColMat (Pi.single i (1 : R))) r (finProdFinEquiv (j, 0)) :=
  Matrix.stpSwapMatrix_col_eq_kroneckerReindex m n R i j r

/-- Matrix-vector swap action `W_{[m, n]} *ᵥ (x ⊗ y) = y ⊗ x`. -/
theorem swapMatrix_mulVec_vecKronecker {m n : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin m → R) (y : Fin n → R) :
    Matrix.mulVec (swapMatrix m n R) (Matrix.vecKronecker x y) = Matrix.vecKronecker y x :=
  Matrix.stpSwapMatrix_mulVec_vecKronecker x y

/-- Semi-tensor swap action `W_{[m, n]} ⋉ (x ⋉ y) = y ⋉ x` for nonzero dimensions `m, n`. -/
theorem swapMatrix_stp_colVec {m n : ℕ} {R : Type*} [CommSemiring R]
    (hm : m ≠ 0) (hn : n ≠ 0) (x : Fin m → R) (y : Fin n → R) :
    Matrix.reindex
        (finCongr (by simp [Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hm hn))]))
        (finCongr (by simp [Nat.div_self (Nat.pos_of_ne_zero hn),
          Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hm hn))]))
        (stp (swapMatrix m n R) (stp (Matrix.stpColMat x) (Matrix.stpColMat y))) =
      Matrix.reindex
        (finCongr (by simp : n * (Nat.lcm 1 m / 1) = n * m))
        (finCongr (by simp [Nat.div_self (Nat.pos_of_ne_zero hm)] : 1 * (Nat.lcm 1 m / m) = 1))
        (stp (Matrix.stpColMat y) (Matrix.stpColMat x)) :=
  Matrix.stpSwapMatrix_semiTensor_colVec_colVec hm hn x y

/-- Uniqueness of monic Kronecker decomposition over a field `K`: every nonzero hypervector `V`
admits a unique decomposition `V = headVal V hV • ⨂_{s} x_s` with every `x_s` monic. -/
theorem existsUnique_monic_decomp {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    {V : Fin (∏ s, n s) → K} (hV : V ≠ 0) (hdec : IsHypervector V) :
    ∃! x : (s : Fin d) → Fin (n s) → K,
      (∀ s : Fin d, ∃ hxs : x s ≠ 0, IsMonic (x s) hxs) ∧
      V = headVal V hV • Matrix.iteratedSemiTensorVec x := by
  refine ⟨Matrix.mdaMonicFactors V hV, ?_, ?_⟩
  · refine ⟨fun s ↦ ⟨Matrix.mdaMonicFactors_ne_zero hV s, ?_⟩, ?_⟩
    · rw [isMonic_iff, headVal_eq_vecHeadVal]
      exact Matrix.vecHeadVal_mdaMonicFactors hV s
    · obtain ⟨z, hz⟩ := (isHypervector_iff).mp hdec
      rw [headVal_eq_vecHeadVal]
      exact (Matrix.exists_smul_iteratedSemiTensorVec_iff_mda hV).mp ⟨1, z, by simp [hz]⟩
  · rintro y ⟨hmon, hy⟩
    obtain ⟨z, hz⟩ := (isHypervector_iff).mp hdec
    have hxV : V = headVal V hV • Matrix.iteratedSemiTensorVec (Matrix.mdaMonicFactors V hV) := by
      rw [headVal_eq_vecHeadVal]
      exact (Matrix.exists_smul_iteratedSemiTensorVec_iff_mda hV).mp ⟨1, z, by simp [hz]⟩
    have ha : headVal V hV ≠ 0 := Matrix.vecHeadVal_ne_zero hV
    have heq : Matrix.iteratedSemiTensorVec (Matrix.mdaMonicFactors V hV) =
        Matrix.iteratedSemiTensorVec y :=
      smul_right_injective _ ha (hxV.symm.trans hy)
    have hxne : Matrix.iteratedSemiTensorVec (Matrix.mdaMonicFactors V hV) ≠ 0 := fun h0 ↦
      hV (hxV.trans (by rw [h0, smul_zero]))
    obtain ⟨μ, _, hμ⟩ := (Matrix.iteratedSemiTensorVec_eq_iff_segreScaleEquiv hxne).mp heq
    funext s
    obtain ⟨hys, hmons⟩ := hmon s
    have hμs : μ s ≠ 0 := fun h0 ↦ by
      have hys0 : Matrix.mdaMonicFactors V hV s = 0 := by rw [hμ s, h0, zero_smul]
      exact Matrix.mdaMonicFactors_ne_zero hV s hys0
    have hxs := Matrix.mdaMonicFactors_ne_zero hV s
    have hμy : μ s • y s = Matrix.mdaMonicFactors V hV s := (hμ s).symm
    have hμyne : μ s • y s ≠ 0 := by rwa [hμy]
    have hv1 : headVal (μ s • y s) hμyne = 1 := by
      have hcongr : ∀ (u v : Fin (n s) → K) (hu : u ≠ 0) (hv : v ≠ 0),
          u = v → headVal u hu = headVal v hv := by
        intro u v hu hv huv; subst huv; rfl
      rw [hcongr _ _ hμyne hxs hμy, headVal_eq_vecHeadVal,
        Matrix.vecHeadVal_mdaMonicFactors hV s]
    have hv2 : headVal (μ s • y s) hμyne = μ s := by
      rw [headVal_eq_vecHeadVal, Matrix.vecHeadVal_smul hμs hys hμyne,
        ← headVal_eq_vecHeadVal, show headVal (y s) hys = 1 from hmons, mul_one]
    have hμ1 : μ s = 1 := hv2.symm.trans hv1
    rw [hμ s, hμ1, one_smul]

/-- Span invariance for uniform-dimension nonzero Kronecker decompositions over a field `K`. -/
theorem span_range_eq_of_decomp_eq {d m : ℕ} {K : Type*} [Field K]
    {x y : Fin d → Fin m → K}
    (hx : Matrix.iteratedSemiTensorVec (n := fun _ ↦ m) x ≠ 0)
    (heq : Matrix.iteratedSemiTensorVec (n := fun _ ↦ m) x =
      Matrix.iteratedSemiTensorVec (n := fun _ ↦ m) y) :
    Submodule.span K (Set.range x) = Submodule.span K (Set.range y) :=
  Matrix.span_range_eq_of_iteratedSemiTensorVec_eq hx heq

end HypervectorsAndSwap

/-! ### 3. Index Monoid and Hypermatrices -/

section IndexMonoidAndHypermatrices

/-- Double-index product bijection `Fin m × Fin n ≃ Fin (m * n)`. -/
def doubleIndexEncode (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) :=
  finProdFinEquiv

/-- Definitional expansion of `doubleIndexEncode`. -/
theorem doubleIndexEncode_def (m n : ℕ) : doubleIndexEncode m n = finProdFinEquiv := by rfl

/-- Evaluation of `doubleIndexEncode`. -/
@[simp, grind =] theorem doubleIndexEncode_apply (m n : ℕ) (p : Fin m × Fin n) :
    doubleIndexEncode m n p = finProdFinEquiv p := by rfl

/-- Inverse double-index decoding `Fin (m * n) ≃ Fin m × Fin n`. -/
def doubleIndexDecode (m n : ℕ) : Fin (m * n) ≃ Fin m × Fin n :=
  finProdFinEquiv.symm

/-- Definitional expansion of `doubleIndexDecode`. -/
theorem doubleIndexDecode_def (m n : ℕ) : doubleIndexDecode m n = finProdFinEquiv.symm := by rfl

/-- Evaluation of `doubleIndexDecode`. -/
@[simp, grind =] theorem doubleIndexDecode_apply (m n : ℕ) (k : Fin (m * n)) :
    doubleIndexDecode m n k = finProdFinEquiv.symm k := by rfl

/-- One-based double-index encoding `k = (i - 1) * n + j`. -/
theorem one_based_doubleIndexEncode {m n : ℕ} (i : Fin m) (j : Fin n) :
    (doubleIndexEncode m n (i, j)).val + 1 = ((i.val + 1) - 1) * n + (j.val + 1) :=
  Matrix.one_based_double_index_encode i j

/-- One-based double-index decoding `i = ⌊(k - 1)/n⌋ + 1` and `j = k - (i - 1) * n`. -/
theorem one_based_doubleIndexDecode {m n : ℕ} (i : Fin m) (j : Fin n) :
    i.val + 1 = (((doubleIndexEncode m n (i, j)).val + 1) - 1) / n + 1 ∧
      j.val + 1 = ((doubleIndexEncode m n (i, j)).val + 1) - ((i.val + 1) - 1) * n :=
  Matrix.one_based_double_index_decode i j

/-- Row-major multi-index encoding `((s : Fin d) → Fin (n s)) ≃ Fin (∏ s, n s)`. -/
def indexEncode {d : ℕ} (n : Fin d → ℕ) : ((s : Fin d) → Fin (n s)) ≃ Fin (∏ s, n s) :=
  Matrix.lexMultiIndexEquiv n

/-- Definitional expansion of `indexEncode`. -/
theorem indexEncode_def {d : ℕ} (n : Fin d → ℕ) :
    indexEncode n = Matrix.lexMultiIndexEquiv n := by rfl

/-- Evaluation of `indexEncode`. -/
@[simp, grind =] theorem indexEncode_apply {d : ℕ} (n : Fin d → ℕ)
    (i : (s : Fin d) → Fin (n s)) :
    indexEncode n i = Matrix.lexMultiIndexEquiv n i := by rfl

/-- Row-major multi-index decoding `Fin (∏ s, n s) ≃ ((s : Fin d) → Fin (n s))`. -/
def indexDecode {d : ℕ} (n : Fin d → ℕ) : Fin (∏ s, n s) ≃ ((s : Fin d) → Fin (n s)) :=
  (Matrix.lexMultiIndexEquiv n).symm

/-- Definitional expansion of `indexDecode`. -/
theorem indexDecode_def {d : ℕ} (n : Fin d → ℕ) :
    indexDecode n = (Matrix.lexMultiIndexEquiv n).symm := by rfl

/-- Evaluation of `indexDecode`. -/
@[simp, grind =] theorem indexDecode_apply {d : ℕ} (n : Fin d → ℕ) (j : Fin (∏ s, n s)) :
    indexDecode n j = (Matrix.lexMultiIndexEquiv n).symm j := by rfl

/-- `indexEncode` and `indexDecode` are right inverses. -/
@[grind =] theorem indexEncode_indexDecode {d : ℕ} (n : Fin d → ℕ) (j : Fin (∏ s, n s)) :
    indexEncode n (indexDecode n j) = j :=
  (Matrix.lexMultiIndexEquiv n).apply_symm_apply j

/-- `indexDecode` and `indexEncode` are left inverses. -/
@[grind =] theorem indexDecode_indexEncode {d : ℕ} (n : Fin d → ℕ)
    (i : (s : Fin d) → Fin (n s)) :
    indexDecode n (indexEncode n i) = i :=
  (Matrix.lexMultiIndexEquiv n).symm_apply_apply i

/-- One-based mixed-radix multi-index encoding formula. -/
theorem one_based_indexEncode_eq {d : ℕ} (n : Fin d → ℕ) (i : (s : Fin d) → Fin (n s)) :
    (indexEncode n i).val + 1 =
      (∑ s : Fin d, ((i s).val + 1 - 1) * Matrix.lexStride n s) + 1 := by
  simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Nat.add_sub_cancel]

/-- One-based recursive quotient decoding for mode `t.rev`. -/
theorem one_based_indexDecode_eq {d : ℕ} (n : Fin d → ℕ) (j : Fin (∏ s, n s)) (t : Fin d) :
    (indexDecode n j t.rev).val + 1 =
      Matrix.lexDecodeQuot n ((j.val + 1) - 1) t.val -
        (Matrix.lexDecodeQuot n ((j.val + 1) - 1) t.val / n t.rev) * n t.rev + 1 := by
  simp only [indexDecode_apply, Nat.add_sub_cancel]
  rw [Matrix.val_lexMultiIndexEquiv_symm_rev_eq_sub, Matrix.lexDecodeQuot_succ_of_lt n j.val t.isLt]

/-- One-based terminal quotient decoding for the leading mode `0` of order `d + 1`. -/
theorem one_based_indexDecode_zero_eq {d : ℕ} (n : Fin (d + 1) → ℕ) (j : Fin (∏ s, n s)) :
    (indexDecode n j 0).val + 1 = Matrix.lexDecodeQuot n ((j.val + 1) - 1) d + 1 := by
  simp only [indexDecode_apply, Nat.add_sub_cancel, Matrix.val_lexMultiIndexEquiv_symm_zero]

/-- Associativity order isomorphism for lexicographic index products. -/
def index_assoc_iso (m n p : ℕ) : (Fin m ×ₗ Fin n) ×ₗ Fin p ≃o Fin m ×ₗ (Fin n ×ₗ Fin p) :=
  Matrix.indexAssocOrderIso m n p

/-- Definitional expansion of `index_assoc_iso`. -/
theorem index_assoc_iso_def (m n p : ℕ) :
    index_assoc_iso m n p = Matrix.indexAssocOrderIso m n p := by rfl

/-- Evaluation of `index_assoc_iso`. -/
@[simp, grind =] theorem index_assoc_iso_apply (m n p : ℕ) (x : (Fin m ×ₗ Fin n) ×ₗ Fin p) :
    index_assoc_iso m n p x = Matrix.indexAssocOrderIso m n p x := by rfl

/-- The monoid of finite index linear-order types, multiplicatively isomorphic to `(ℕ, *, 1)`. -/
abbrev IndexMonoid : Type := Matrix.FinOrderType

/-- Multiplicative monoid isomorphism `ℕ ≃* IndexMonoid`. -/
def indexMonoidEquiv : ℕ ≃* IndexMonoid :=
  Matrix.finOrderTypeMulEquiv

/-- Definitional expansion of `indexMonoidEquiv`. -/
theorem indexMonoidEquiv_def : indexMonoidEquiv = Matrix.finOrderTypeMulEquiv := by rfl

/-- Evaluation of `indexMonoidEquiv`. -/
@[simp, grind =] theorem indexMonoidEquiv_apply (m : ℕ) :
    indexMonoidEquiv m = Matrix.finOrderTypeMulEquiv m := by rfl

/-- A hypermatrix of order `d` and dimensions `n : Fin d → ℕ` over `R` (`R^{n_1 × ... × n_d}`). -/
abbrev Hypermatrix {d : ℕ} (n : Fin d → ℕ) (R : Type*) : Type _ :=
  ((s : Fin d) → Fin (n s)) → R

/-- Definitional expansion of `Hypermatrix`. -/
theorem hypermatrix_def {d : ℕ} (n : Fin d → ℕ) (R : Type*) :
    Hypermatrix n R = (((s : Fin d) → Fin (n s)) → R) := by rfl

/-- Matrix expression `M^{j × k}(A)` of a hypermatrix `A` along a mode bipartition
`e : Fin r ⊕ Fin s ≃ Fin d`. -/
def matricize {d r s : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (e : Fin r ⊕ Fin s ≃ Fin d) (A : Hypermatrix n R) :
    Matrix (Fin (∏ i : Fin r, n (e (.inl i)))) (Fin (∏ j : Fin s, n (e (.inr j)))) R :=
  Matrix.lexMatricizeEquiv n e R A

/-- Definitional expansion of `matricize`. -/
theorem matricize_def {d r s : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (e : Fin r ⊕ Fin s ≃ Fin d) :
    matricize (n := n) (R := R) e = Matrix.lexMatricizeEquiv n e R := by rfl

/-- Evaluating `matricize e A` at the row and column encodings of `idx` recovers `A idx`. -/
theorem matricize_apply_split {d r s : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (e : Fin r ⊕ Fin s ≃ Fin d) (A : Hypermatrix n R) (idx : (t : Fin d) → Fin (n t)) :
    matricize e A
        (indexEncode _ fun i ↦ idx (e (.inl i)))
        (indexEncode _ fun j ↦ idx (e (.inr j))) = A idx :=
  Matrix.lexMatricizeEquiv_apply_split n e A idx

/-- Vector form `V(A)` of a hypermatrix `A` in row-major (alphabetic) index order. -/
def vectorForm {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix n R) : Fin (∏ s, n s) → R :=
  Matrix.lexVecEquiv n R A

/-- Definitional expansion of `vectorForm`. -/
theorem vectorForm_def {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R] :
    vectorForm (n := n) (R := R) = Matrix.lexVecEquiv n R := by rfl

/-- Entrywise evaluation of `vectorForm`. -/
@[simp, grind =] theorem vectorForm_apply {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix n R) (k : Fin (∏ s, n s)) :
    vectorForm A k = A (indexDecode n k) :=
  Matrix.lexVecEquiv_apply (R := R) n A k

/-- Evaluating `vectorForm A` at `indexEncode n i` recovers `A i`. -/
@[grind =] theorem vectorForm_indexEncode {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix n R) (i : (s : Fin d) → Fin (n s)) :
    vectorForm A (indexEncode n i) = A i :=
  Matrix.lexVecEquiv_lexMultiIndexEquiv n A i

/-- Helper tuple constructor `(i, j, k)` for 3-mode hypermatrices of shape `![n₀, n₁, n₂]`. -/
def idx3 {n₀ n₁ n₂ : ℕ} (i : Fin n₀) (j : Fin n₁) (k : Fin n₂) :
    (s : Fin 3) → Fin (![n₀, n₁, n₂] s)
  | 0 => i
  | 1 => j
  | 2 => k

/-- Definitional expansion of `idx3`. -/
theorem idx3_def {n₀ n₁ n₂ : ℕ} (i : Fin n₀) (j : Fin n₁) (k : Fin n₂) :
    idx3 i j k = fun s ↦ match s with | 0 => i | 1 => j | 2 => k := by rfl

/-- Evaluation of `idx3` on `0`. -/
@[simp, grind =] theorem idx3_zero {n₀ n₁ n₂ : ℕ} (i : Fin n₀) (j : Fin n₁) (k : Fin n₂) :
    idx3 i j k 0 = i := by rfl

/-- Evaluation of `idx3` on `1`. -/
@[simp, grind =] theorem idx3_one {n₀ n₁ n₂ : ℕ} (i : Fin n₀) (j : Fin n₁) (k : Fin n₂) :
    idx3 i j k 1 = j := by rfl

/-- Evaluation of `idx3` on `2`. -/
@[simp, grind =] theorem idx3_two {n₀ n₁ n₂ : ℕ} (i : Fin n₀) (j : Fin n₁) (k : Fin n₂) :
    idx3 i j k 2 = k := by rfl

/-- Bipartition equivalence `{0, 2} ⊔ {1} ≃ Fin 3` for the `3 × 2 × 5` matricization example. -/
def perm325 : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun := Sum.elim ![0, 2] ![1]
  invFun := ![.inl 0, .inr 0, .inl 1]
  left_inv x := by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Row dimension `15` for `M^{(i₁,i₃) × i₂}` of a `3 × 2 × 5` hypermatrix. -/
theorem prod_perm325_inl :
    (∏ i : Fin 2, (![3, 2, 5] : Fin 3 → ℕ) (perm325 (.inl i))) = 15 := by
  rw [Fin.prod_univ_two]; rfl

/-- Column dimension `2` for `M^{(i₁,i₃) × i₂}` of a `3 × 2 × 5` hypermatrix. -/
theorem prod_perm325_inr :
    (∏ j : Fin 1, (![3, 2, 5] : Fin 3 → ℕ) (perm325 (.inr j))) = 2 := by
  rw [Fin.prod_univ_one]; rfl

/-- Worked `3 × 2 × 5` index-conversion and bipartition-matricization example:
`(2,1,4) ↔ 14`, `20 ↔ (2,2,5)`, and under `{i₁, i₃} × {i₂}`, `(2,1,4) ↔ (9,1)` and
`(11,2) ↔ (3,2,1)` (1-based). -/
theorem example_three_two_five_index_and_matricize {R : Type*} [Semiring R]
    (A : Hypermatrix (![3, 2, 5] : Fin 3 → ℕ) R) :
    let n : Fin 3 → ℕ := ![3, 2, 5]
    let i₁ : (s : Fin 3) → Fin (n s) := idx3 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩
    let i₂ : (s : Fin 3) → Fin (n s) := idx3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩
    let i₃ : (s : Fin 3) → Fin (n s) := idx3 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
    (indexEncode n i₁).val + 1 = 14 ∧
      vectorForm A ⟨13, by decide⟩ = A i₁ ∧
      (∀ s : Fin 3, (indexDecode n ⟨19, by decide⟩ s).val + 1 = (![2, 2, 5] : Fin 3 → ℕ) s) ∧
      vectorForm A ⟨19, by decide⟩ = A i₂ ∧
      matricize perm325 A (Fin.cast prod_perm325_inl.symm ⟨8, by decide⟩)
          (Fin.cast prod_perm325_inr.symm ⟨0, by decide⟩) = A i₁ ∧
      matricize perm325 A (Fin.cast prod_perm325_inl.symm ⟨10, by decide⟩)
          (Fin.cast prod_perm325_inr.symm ⟨1, by decide⟩) = A i₃ := by
  intro n i₁ i₂ i₃
  have hs0 : Matrix.lexStride n 0 = 10 := by rw [Matrix.lexStride_def]; decide
  have hs1 : Matrix.lexStride n 1 = 5 := by rw [Matrix.lexStride_def]; decide
  have hs2 : Matrix.lexStride n 2 = 1 := by rw [Matrix.lexStride_def]; decide
  have h1 : (indexEncode n i₁).val = 13 := by
    simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_three,
      hs0, hs1, hs2]
    rfl
  have h2 : indexDecode n ⟨19, by decide⟩ = i₂ := by
    apply (indexEncode n).injective
    rw [indexEncode_indexDecode]
    ext
    simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_three,
      hs0, hs1, hs2]
    rfl
  have hse0 : Matrix.lexStride (fun i : Fin 2 ↦ n (perm325 (.inl i))) 0 = 5 := by
    rw [Matrix.lexStride_def]; decide
  have hse1 : Matrix.lexStride (fun i : Fin 2 ↦ n (perm325 (.inl i))) 1 = 1 := by
    rw [Matrix.lexStride_def]; decide
  have hsec : Matrix.lexStride (fun j : Fin 1 ↦ n (perm325 (.inr j))) 0 = 1 := by
    rw [Matrix.lexStride_def]; decide
  have h3r : (indexEncode (fun i : Fin 2 ↦ n (perm325 (.inl i)))
      (fun i : Fin 2 ↦ i₁ (perm325 (.inl i)))).val = 8 := by
    simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_two,
      hse0, hse1]
    rfl
  have h3c : (indexEncode (fun j : Fin 1 ↦ n (perm325 (.inr j)))
      (fun j : Fin 1 ↦ i₁ (perm325 (.inr j)))).val = 0 := by
    simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_one, hsec]
    rfl
  have h4r : (indexEncode (fun i : Fin 2 ↦ n (perm325 (.inl i)))
      (fun i : Fin 2 ↦ i₃ (perm325 (.inl i)))).val = 10 := by
    simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_two,
      hse0, hse1]
    rfl
  have h4c : (indexEncode (fun j : Fin 1 ↦ n (perm325 (.inr j)))
      (fun j : Fin 1 ↦ i₃ (perm325 (.inr j)))).val = 1 := by
    simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_one, hsec]
    rfl
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (⟨13, by decide⟩ : Fin (∏ s, n s)) = indexEncode n i₁ from Fin.ext h1.symm]
    exact vectorForm_indexEncode A _
  · intro s; rw [h2]; fin_cases s <;> decide
  · rw [vectorForm_apply, h2]
  · have hm := matricize_apply_split perm325 A i₁
    rwa [show indexEncode _ (fun i ↦ i₁ (perm325 (.inl i))) =
        Fin.cast prod_perm325_inl.symm ⟨8, by decide⟩ from Fin.ext h3r,
      show indexEncode _ (fun j ↦ i₁ (perm325 (.inr j))) =
        Fin.cast prod_perm325_inr.symm ⟨0, by decide⟩ from Fin.ext h3c] at hm
  · have hm := matricize_apply_split perm325 A i₃
    rwa [show indexEncode _ (fun i ↦ i₃ (perm325 (.inl i))) =
        Fin.cast prod_perm325_inl.symm ⟨10, by decide⟩ from Fin.ext h4r,
      show indexEncode _ (fun j ↦ i₃ (perm325 (.inr j))) =
        Fin.cast prod_perm325_inr.symm ⟨1, by decide⟩ from Fin.ext h4c] at hm

/-- Left bipartition `{0, 1} ⊔ {2} ≃ Fin 3` for the `2 × 3 × 5` matricization example. -/
def perm235Left : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun := Sum.elim ![0, 1] ![2]
  invFun := ![.inl 0, .inl 1, .inr 0]
  left_inv x := by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Right bipartition `{2, 0} ⊔ {1} ≃ Fin 3` for the `2 × 3 × 5` matricization example. -/
def perm235Right : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun := Sum.elim ![2, 0] ![1]
  invFun := ![.inl 1, .inr 0, .inl 0]
  left_inv x := by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Row dimension `6` for `M^{(i,j) × k}` of a `2 × 3 × 5` hypermatrix. -/
theorem prod_perm235Left_inl :
    (∏ i : Fin 2, (![2, 3, 5] : Fin 3 → ℕ) (perm235Left (.inl i))) = 6 := by
  rw [Fin.prod_univ_two]; rfl

/-- Column dimension `5` for `M^{(i,j) × k}` of a `2 × 3 × 5` hypermatrix. -/
theorem prod_perm235Left_inr :
    (∏ j : Fin 1, (![2, 3, 5] : Fin 3 → ℕ) (perm235Left (.inr j))) = 5 := by
  rw [Fin.prod_univ_one]; rfl

/-- Row dimension `10` for `M^{(k,i) × j}` of a `2 × 3 × 5` hypermatrix. -/
theorem prod_perm235Right_inl :
    (∏ i : Fin 2, (![2, 3, 5] : Fin 3 → ℕ) (perm235Right (.inl i))) = 10 := by
  rw [Fin.prod_univ_two]; rfl

/-- Column dimension `3` for `M^{(k,i) × j}` of a `2 × 3 × 5` hypermatrix. -/
theorem prod_perm235Right_inr :
    (∏ j : Fin 1, (![2, 3, 5] : Fin 3 → ℕ) (perm235Right (.inr j))) = 3 := by
  rw [Fin.prod_univ_one]; rfl

/-- Worked `2 × 3 × 5` matricization example verifying `M^{(i,j) × k}(A)` (`6 × 5`),
`M^{(k,i) × j}(A)` (`10 × 3`), and `V(A)` (`30 × 1`) entry-by-entry. -/
theorem example_two_three_five_matricizations {R : Type*} [Semiring R]
    (A : Hypermatrix (![2, 3, 5] : Fin 3 → ℕ) R) :
    (∀ (i : Fin 2) (j : Fin 3) (k : Fin 5),
      matricize perm235Left A
        (Fin.cast prod_perm235Left_inl.symm ⟨3 * i.val + j.val, by omega⟩)
        (Fin.cast prod_perm235Left_inr.symm k) = A (idx3 i j k)) ∧
    (∀ (i : Fin 2) (j : Fin 3) (k : Fin 5),
      matricize perm235Right A
        (Fin.cast prod_perm235Right_inl.symm ⟨2 * k.val + i.val, by omega⟩)
        (Fin.cast prod_perm235Right_inr.symm j) = A (idx3 i j k)) ∧
    (∀ (i : Fin 2) (j : Fin 3) (k : Fin 5),
      vectorForm A (Fin.cast (by decide : (30 : ℕ) = ∏ s : Fin 3, (![2, 3, 5] : Fin 3 → ℕ) s)
        ⟨15 * i.val + 5 * j.val + k.val, by omega⟩) =
        A (idx3 i j k)) := by
  refine ⟨fun i j k ↦ ?_, fun i j k ↦ ?_, fun i j k ↦ ?_⟩
  · have hm := matricize_apply_split perm235Left A (idx3 i j k)
    have hr : indexEncode (fun a : Fin 2 ↦ (![2, 3, 5] : Fin 3 → ℕ) (perm235Left (.inl a)))
        (fun a : Fin 2 ↦ idx3 i j k (perm235Left (.inl a))) =
        Fin.cast prod_perm235Left_inl.symm ⟨3 * i.val + j.val, by omega⟩ := by
      ext
      simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_two, Fin.val_cast]
      have hs0 : Matrix.lexStride
          (fun a : Fin 2 ↦ (![2, 3, 5] : Fin 3 → ℕ) (perm235Left (.inl a))) 0 = 3 := by
        rw [Matrix.lexStride_def]; decide
      have hs1 : Matrix.lexStride
          (fun a : Fin 2 ↦ (![2, 3, 5] : Fin 3 → ℕ) (perm235Left (.inl a))) 1 = 1 := by
        rw [Matrix.lexStride_def]; decide
      rw [hs0, hs1]; simp only [perm235Left, Equiv.coe_fn_mk, Sum.elim_inl,
        Matrix.cons_val_zero, Matrix.cons_val_one, idx3_zero, idx3_one, mul_one]; ring
    have hc : indexEncode (fun b : Fin 1 ↦ (![2, 3, 5] : Fin 3 → ℕ) (perm235Left (.inr b)))
        (fun b : Fin 1 ↦ idx3 i j k (perm235Left (.inr b))) =
        Fin.cast prod_perm235Left_inr.symm k := by
      ext
      simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_one, Fin.val_cast]
      have hs0 : Matrix.lexStride
          (fun b : Fin 1 ↦ (![2, 3, 5] : Fin 3 → ℕ) (perm235Left (.inr b))) 0 = 1 := by
        rw [Matrix.lexStride_def]; decide
      rw [hs0]; simp [perm235Left]
    rwa [hr, hc] at hm
  · have hm := matricize_apply_split perm235Right A (idx3 i j k)
    have hr : indexEncode (fun a : Fin 2 ↦ (![2, 3, 5] : Fin 3 → ℕ) (perm235Right (.inl a)))
        (fun a : Fin 2 ↦ idx3 i j k (perm235Right (.inl a))) =
        Fin.cast prod_perm235Right_inl.symm ⟨2 * k.val + i.val, by omega⟩ := by
      ext
      simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_two, Fin.val_cast]
      have hs0 : Matrix.lexStride
          (fun a : Fin 2 ↦ (![2, 3, 5] : Fin 3 → ℕ) (perm235Right (.inl a))) 0 = 2 := by
        rw [Matrix.lexStride_def]; decide
      have hs1 : Matrix.lexStride
          (fun a : Fin 2 ↦ (![2, 3, 5] : Fin 3 → ℕ) (perm235Right (.inl a))) 1 = 1 := by
        rw [Matrix.lexStride_def]; decide
      rw [hs0, hs1]; simp only [perm235Right, Equiv.coe_fn_mk, Sum.elim_inl,
        Matrix.cons_val_zero, Matrix.cons_val_one, idx3_two, idx3_zero, mul_one]; ring
    have hc : indexEncode (fun b : Fin 1 ↦ (![2, 3, 5] : Fin 3 → ℕ) (perm235Right (.inr b)))
        (fun b : Fin 1 ↦ idx3 i j k (perm235Right (.inr b))) =
        Fin.cast prod_perm235Right_inr.symm j := by
      ext
      simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_one, Fin.val_cast]
      have hs0 : Matrix.lexStride
          (fun b : Fin 1 ↦ (![2, 3, 5] : Fin 3 → ℕ) (perm235Right (.inr b))) 0 = 1 := by
        rw [Matrix.lexStride_def]; decide
      rw [hs0]; simp [perm235Right]
    rwa [hr, hc] at hm
  · have hv := vectorForm_indexEncode A (idx3 i j k)
    have hk : indexEncode (![2, 3, 5] : Fin 3 → ℕ) (idx3 i j k) =
        Fin.cast (by decide : (30 : ℕ) = ∏ s : Fin 3, (![2, 3, 5] : Fin 3 → ℕ) s)
          ⟨15 * i.val + 5 * j.val + k.val, by omega⟩ := by
      ext
      simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_three, Fin.val_cast]
      have hs0 : Matrix.lexStride (![2, 3, 5] : Fin 3 → ℕ) 0 = 15 := by
        rw [Matrix.lexStride_def]; decide
      have hs1 : Matrix.lexStride (![2, 3, 5] : Fin 3 → ℕ) 1 = 5 := by
        rw [Matrix.lexStride_def]; decide
      have hs2 : Matrix.lexStride (![2, 3, 5] : Fin 3 → ℕ) 2 = 1 := by
        rw [Matrix.lexStride_def]; decide
      rw [hs0, hs1, hs2]; simp only [idx3_zero, idx3_one, idx3_two, mul_one]; ring
    rwa [hk] at hv

end IndexMonoidAndHypermatrices

/-! ### 4. Permutation Transpose and Mode-Permutation Matrices -/

section SigmaTransposeAndPermMatrix

/-- The `σ`-transpose `A^σ` of a hypermatrix `A : Hypermatrix n R` along `σ`. -/
def sigmaTranspose {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin d)) (A : Hypermatrix n R) :
    Hypermatrix (fun s ↦ n (σ s)) R :=
  Matrix.permuteModes R σ A

/-- Definitional expansion of `sigmaTranspose`. -/
theorem sigmaTranspose_def {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin d)) :
    sigmaTranspose (n := n) (R := R) σ = Matrix.permuteModes R σ := by rfl

/-- Entrywise evaluation of `sigmaTranspose`. -/
@[simp, grind =] theorem sigmaTranspose_apply {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin d)) (A : Hypermatrix n R) (idx : (s : Fin d) → Fin (n (σ s))) :
    sigmaTranspose σ A idx = A (Equiv.piCongrLeft (fun s ↦ Fin (n s)) σ idx) :=
  Matrix.permuteModes_apply σ A idx

/-- The `σ`-permutation matrix `W^σ_{[n_1 × ... × n_d]}` mapping `V(A)` to `V(A^σ)`. -/
def permMatrix {d : ℕ} (n : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) (R : Type*) [Semiring R] :
    Matrix (Fin (∏ s, n (σ s))) (Fin (∏ s, n s)) R :=
  Matrix.kroneckerPermMatrix n σ R

/-- Definitional expansion of `permMatrix`. -/
theorem permMatrix_def {d : ℕ} (n : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) (R : Type*) [Semiring R] :
    permMatrix n σ R = Matrix.kroneckerPermMatrix n σ R := by rfl

/-- Entrywise evaluation of `permMatrix`. -/
@[simp, grind =] theorem permMatrix_apply {d : ℕ} (n : Fin d → ℕ) (σ : Equiv.Perm (Fin d))
    (R : Type*) [Semiring R] (r : Fin (∏ s, n (σ s))) (c : Fin (∏ s, n s)) :
    permMatrix n σ R r c = if Matrix.lexPermEquiv n σ r = c then 1 else 0 :=
  Matrix.kroneckerPermMatrix_apply (n := n) (σ := σ) (R := R) r c

/-- Vector-form transformation law `V(A^σ) = W^σ *ᵥ V(A)` under a mode permutation `σ`. -/
theorem vectorForm_sigmaTranspose {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin d)) (A : Hypermatrix n R) :
    vectorForm (sigmaTranspose σ A) = Matrix.mulVec (permMatrix n σ R) (vectorForm A) :=
  (Matrix.kroneckerPermMatrix_mulVec (n := n) σ A).symm

/-- Covariant action of `permMatrix` on iterated Kronecker vector products:
`W^σ *ᵥ (⨂_s x_s) = ⨂_s x_{σ(s)}`. -/
theorem permMatrix_mulVec_iteratedSemiTensorVec {d : ℕ} {n : Fin d → ℕ}
    (σ : Equiv.Perm (Fin d)) {R : Type*} [CommSemiring R] (x : (s : Fin d) → Fin (n s) → R) :
    Matrix.mulVec (permMatrix n σ R) (Matrix.iteratedSemiTensorVec x) =
      Matrix.iteratedSemiTensorVec (fun s ↦ x (σ s)) :=
  Matrix.kroneckerPermMatrix_mulVec_iteratedSemiTensorVec σ x

/-- Unique characterization of `permMatrix` by its action on decomposable hypervectors. -/
theorem existsUnique_permMatrix {d : ℕ} (n : Fin d → ℕ) (σ : Equiv.Perm (Fin d))
    (R : Type*) [CommSemiring R] :
    ∃! W : Matrix (Fin (∏ s, n (σ s))) (Fin (∏ s, n s)) R,
      ∀ x : (s : Fin d) → Fin (n s) → R,
        Matrix.mulVec W (Matrix.iteratedSemiTensorVec x) =
          Matrix.iteratedSemiTensorVec (fun s ↦ x (σ s)) :=
  Matrix.existsUnique_kroneckerPermMatrix n σ R

/-- Row-orthogonality `W^σ * (W^σ)ᵀ = I` of the `σ`-permutation matrix. -/
theorem permMatrix_mul_transpose {d : ℕ} (n : Fin d → ℕ) (σ : Equiv.Perm (Fin d))
    (R : Type*) [Semiring R] :
    permMatrix n σ R * Matrix.transpose (permMatrix n σ R) = 1 :=
  Matrix.kroneckerPermMatrix_mul_transpose n σ R

/-- Column-orthogonality `(W^σ)ᵀ * W^σ = I` of the `σ`-permutation matrix. -/
theorem transpose_mul_permMatrix {d : ℕ} (n : Fin d → ℕ) (σ : Equiv.Perm (Fin d))
    (R : Type*) [Semiring R] :
    Matrix.transpose (permMatrix n σ R) * permMatrix n σ R = 1 :=
  Matrix.transpose_mul_kroneckerPermMatrix n σ R

private lemma rowIdx342_formula (a : Fin 3) (b : Fin 4) (d : Fin 2)
    (hlt : 8 * a.val + 2 * b.val + d.val < 24) :
    ((![0, 12, 1, 13, 2, 14, 3, 15, 4, 16, 5, 17,
        6, 18, 7, 19, 8, 20, 9, 21, 10, 22, 11, 23] : Fin 24 → Fin 24)
      ⟨8 * a.val + 2 * b.val + d.val, hlt⟩).val = 12 * d.val + 4 * a.val + b.val := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> rfl

/-- Worked `3 × 4 × 2` permutation-matrix example for the 3-cycle `σ = (1, 3, 2)`
(`0 ↦ 2, 1 ↦ 0, 2 ↦ 1` in `Fin 3`), verifying that the 24 columns of `W^σ_{[3, 4, 2]}`
have 1-based row positions `[1, 13, 2, 14, ..., 12, 24]`. -/
theorem example_three_four_two_permMatrix (R : Type*) [Semiring R] :
    let n : Fin 3 → ℕ := ![3, 4, 2]
    let σ : Equiv.Perm (Fin 3) :=
      { toFun := ![2, 0, 1]
        invFun := ![1, 2, 0]
        left_inv := by intro i; fin_cases i <;> rfl
        right_inv := by intro i; fin_cases i <;> rfl }
    let rowIdx : Fin 24 → Fin 24 :=
      ![0, 12, 1, 13, 2, 14, 3, 15, 4, 16, 5, 17, 6, 18, 7, 19, 8, 20, 9, 21, 10, 22, 11, 23]
    (∀ c : Fin 24, (rowIdx c).val + 1 =
      (![1, 13, 2, 14, 3, 15, 4, 16, 5, 17, 6, 18,
         7, 19, 8, 20, 9, 21, 10, 22, 11, 23, 12, 24] : Fin 24 → ℕ) c) ∧
    (∀ (r : Fin (∏ s, n (σ s))) (c : Fin (∏ s, n s)),
      permMatrix n σ R r c =
        if r.val = (rowIdx ⟨c.val, c.isLt⟩).val then 1 else 0) := by
  intro n σ rowIdx
  refine ⟨fun c ↦ by fin_cases c <;> decide, fun r c ↦ ?_⟩
  rw [permMatrix_apply]
  suffices hiff : Matrix.lexPermEquiv n σ r = c ↔ r.val = (rowIdx ⟨c.val, c.isLt⟩).val by
    by_cases h : Matrix.lexPermEquiv n σ r = c
    · exact (ite_eq_left_iff.mpr fun hne ↦ absurd h hne).trans
        (ite_eq_left_iff.mpr fun hne ↦ absurd (hiff.mp h) hne).symm
    · exact (ite_eq_right_iff.mpr fun heq ↦ absurd heq h).trans
        (ite_eq_right_iff.mpr fun heq ↦ absurd (hiff.mpr heq) h).symm
  obtain ⟨ir, rfl⟩ := (indexEncode (fun s ↦ n (σ s))).surjective r
  obtain ⟨ic, rfl⟩ := (indexEncode n).surjective c
  have hperm : Matrix.lexPermEquiv n σ (indexEncode (fun s ↦ n (σ s)) ir) =
      indexEncode n (Equiv.piCongrLeft (fun s ↦ Fin (n s)) σ ir) := by
    rw [Matrix.lexPermEquiv_def, Equiv.trans_apply, Equiv.trans_apply, indexEncode_apply,
      Equiv.symm_apply_apply]; rfl
  rw [hperm, Fin.ext_iff]
  have hs_perm0 : Matrix.lexStride (fun s ↦ n (σ s)) 0 = 12 := by
    rw [Matrix.lexStride_def]; decide
  have hs_perm1 : Matrix.lexStride (fun s ↦ n (σ s)) 1 = 4 := by
    rw [Matrix.lexStride_def]; decide
  have hs_perm2 : Matrix.lexStride (fun s ↦ n (σ s)) 2 = 1 := by
    rw [Matrix.lexStride_def]; decide
  have hs0 : Matrix.lexStride n 0 = 8 := by rw [Matrix.lexStride_def]; decide
  have hs1 : Matrix.lexStride n 1 = 2 := by rw [Matrix.lexStride_def]; decide
  have hs2 : Matrix.lexStride n 2 = 1 := by rw [Matrix.lexStride_def]; decide
  have hL : (indexEncode n (Equiv.piCongrLeft (fun s ↦ Fin (n s)) σ ir)).val =
      8 * (ir 1).val + 2 * (ir 2).val + (ir 0).val := by
    simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_three,
      hs0, hs1, hs2]
    have h0 : ((Equiv.piCongrLeft (fun s ↦ Fin (n s)) σ ir) 0).val = (ir 1).val := rfl
    have h1 : ((Equiv.piCongrLeft (fun s ↦ Fin (n s)) σ ir) 1).val = (ir 2).val := rfl
    have h2 : ((Equiv.piCongrLeft (fun s ↦ Fin (n s)) σ ir) 2).val = (ir 0).val := rfl
    rw [h0, h1, h2]; ring
  have hR : (indexEncode (fun s ↦ n (σ s)) ir).val =
      12 * (ir 0).val + 4 * (ir 1).val + (ir 2).val := by
    simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_three,
      hs_perm0, hs_perm1, hs_perm2]
    ring
  have hC : (indexEncode n ic).val = 8 * (ic 0).val + 2 * (ic 1).val + (ic 2).val := by
    simp only [indexEncode_apply, Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_three,
      hs0, hs1, hs2]
    ring
  have hrow : (rowIdx ⟨(indexEncode n ic).val, (indexEncode n ic).isLt⟩).val =
      12 * (ic 2).val + 4 * (ic 0).val + (ic 1).val := by
    have hlt24 : 8 * (ic 0).val + 2 * (ic 1).val + (ic 2).val < 24 := by
      have hic0 := (ic 0).isLt; have hic1 := (ic 1).isLt; have hic2 := (ic 2).isLt
      change _ < 3 at hic0; change _ < 4 at hic1; change _ < 2 at hic2; omega
    have hfin : (⟨(indexEncode n ic).val, (indexEncode n ic).isLt⟩ : Fin 24) =
        ⟨8 * (ic 0).val + 2 * (ic 1).val + (ic 2).val, hlt24⟩ :=
      Fin.ext hC
    rw [hfin]
    exact rowIdx342_formula (ic 0) (ic 1) (ic 2) hlt24
  rw [hL]
  suffices hR' : (indexEncode (fun s ↦ n (σ s)) ir).val =
      12 * (ir 0).val + 4 * (ir 1).val + (ir 2).val ∧
      (rowIdx ⟨(indexEncode n ic).val, (indexEncode n ic).isLt⟩).val =
      12 * (ic 2).val + 4 * (ic 0).val + (ic 1).val by
    rw [hR'.1, hR'.2, hC]
    have hir0 := (ir 0).isLt; have hir1 := (ir 1).isLt; have hir2 := (ir 2).isLt
    have hic0 := (ic 0).isLt; have hic1 := (ic 1).isLt; have hic2 := (ic 2).isLt
    change _ < 2 at hir0; change _ < 3 at hir1; change _ < 4 at hir2
    change _ < 3 at hic0; change _ < 4 at hic1; change _ < 2 at hic2
    omega
  exact ⟨hR, hrow⟩

end SigmaTransposeAndPermMatrix

end Papers.arxiv_2509_22373
