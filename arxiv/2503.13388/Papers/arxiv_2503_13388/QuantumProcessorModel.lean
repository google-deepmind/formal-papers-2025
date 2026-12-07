module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio Falcó, Daniela Falcó--Pomares, and Hermann G. Matthies, "A mathematical model for a
universal digital quantum computer with an application to the Grover-Rudolph algorithm",
arXiv:2503.13388 (v5), https://arxiv.org/abs/2503.13388. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2503_13388.QuantumLaws
public import Papers.arxiv_2503_13388.TrigonometricDecomposition
public import Papers.arxiv_2503_13388.UniversalDictionary

/-!
# Quantum Processor Units, Universal Digital Quantum Computers, and Wire Dictionaries

Formalization of Sections 3.1, 3.2 (discrete evolution map), and 3.3 (wire embeddings and wire
dictionary) of Antonio Falcó, Daniela Falcó--Pomares, and Hermann G. Matthies, *"A mathematical
model for a universal digital quantum computer with an application to the Grover-Rudolph
algorithm"* (`arXiv:2503.13388v5`), proved under standard Lean axioms.

## Main declarations

- **Kronecker product properties**: `kronecker_reindex_prodAssoc`, `add_kronecker_eq`,
  `mul_kronecker_mul_eq`, `inv_kronecker_eq`, `conjTranspose_kronecker_eq`, `trace_kronecker_eq`,
  `diagonal_kronecker_diagonal_eq`, `kronecker_ketBra_reindex`.
- **Computational basis & $n$-qubit Kronecker products**: `ketBit`, `ketBasis`, `ketBits`,
  `qubitTensorVec`, `qubitTensorMat`, `qubitTensorUnitary`, `splitLsbEquiv`,
  `qubitTensorMat_succ_eq_reindex_kronecker`.
- **Single-qubit & $n$-qubit QPUs**: `IsSingleQubitQPU`, `exists_singleQubit_spectral_decomp`,
  `singleQubit_spectralEvent_conj`, `singleQubit_computational_law`,
  `singleQubit_degenerate_counterexample`, `singleQubit_pauliX_counterexample`, `IsNQubitQPU`,
  `qubitTensorMat_mem_densityMatrixOfRank_one`, `nQubitQPU_spectral_decomp`,
  `nQubitQPU_product_law`.
- **State evolution, UDQC, and Examples 1 & 2**: `stateEvolution`, `udqcInitialState`,
  `UniversalDigitalQuantumComputer`, `UniversalDigitalQuantumComputer.IsComputationalNonDegenerate`,
  `canonicalUDQC`, `example1_udqc_identity_law`, `example1_rotated_obs_counterexample`,
  `powersOfTwoStateVec`, `example2_powersOfTwo_quantumLaw`.
- **Wire embeddings & wire dictionary**: `wireEmbedding`,
  `stateEvolution_wireEmbedding_udqcInitialState`, `wireDictionary`,
  `wireDictionary_subset_elementaryQuantumGates`, `isQuantumDictionary_wireDictionary`,
  `closure_wireDictionary_eq_range_qubitTensorUnitary`,
  `range_qubitTensorUnitary_le_closure_elementaryQuantumGates`,
  `not_isUniversalDictionary_wireDictionary`.

## Source correspondence

`article_v5.tex` (`arXiv:2503.13388v5`):
- Section 3.1 (lines 643--775): single-qubit QPU, Kronecker product properties 1--7, canonical
  computational basis $\mathcal{B}_{2^n}$, and $n$-qubit QPU.
- Section 3.2 (lines 779--783, 843--868): discrete unitary state evolution $\mathcal{N}$ and
  rank preservation on $\mathcal{S}_r(\mathbb{M}_N(\mathbb{C}))$.
- Section 3.3 (lines 869--940, 982--1008): Universal Digital Quantum Computer, Examples 1--2, wire
  embeddings $w_j^{(n)}$, and wire dictionary $\mathcal{W}_{2^n}$.

## Formalization Notes

1. **Single-qubit and UDQC computational-basis measurement alignment** (`arXiv:2503.13388v5`,
   Sec. 3.1, lines 656--664 & 764--773; Sec. 3.3, Example 1, lines 918--926): for
   $A = U (\lambda_0 \ket{0}\bra{0} + \lambda_1 \ket{1}\bra{1}) U^{\star}$ with $\lambda_0 \le
   \lambda_1$, $P_{\{A = \lambda_z\}} = U \ket{z}\bra{z} U^{\star}$ when $\lambda_0 < \lambda_1$
   (`singleQubit_spectralEvent_conj`), rather than $\ket{z}\bra{z}$ unless $U$ is diagonal and
   $\lambda_0 < \lambda_1$ (`singleQubit_degenerate_counterexample`,
   `singleQubit_pauliX_counterexample`, `example1_rotated_obs_counterexample`). Computational-basis
   projectors and Born laws hold on every `IsComputationalNonDegenerate` UDQC (`canonicalUDQC n`).
-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2503_13388

/-! ### 1. Kronecker product properties -/

/-- Associativity of the Kronecker product up to `Equiv.prodAssoc` reindexing. -/
theorem kronecker_reindex_prodAssoc {m₁ n₁ m₂ n₂ m₃ n₃ R : Type*} [Semigroup R]
    (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R) (C : Matrix m₃ n₃ R) :
    Matrix.reindex (Equiv.prodAssoc m₁ m₂ m₃) (Equiv.prodAssoc n₁ n₂ n₃) ((A ⊗ₖ B) ⊗ₖ C) =
      A ⊗ₖ (B ⊗ₖ C) := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩; simp [Matrix.kroneckerMap_apply, mul_assoc]

/-- Right distributivity of the Kronecker product: `(A + B) ⊗ₖ C = A ⊗ₖ C + B ⊗ₖ C`. -/
theorem add_kronecker_eq {m n p q R : Type*} [Semiring R]
    (A B : Matrix m n R) (C : Matrix p q R) : (A + B) ⊗ₖ C = A ⊗ₖ C + B ⊗ₖ C :=
  Matrix.add_kronecker A B C

/-- Mixed-product property of the Kronecker product: `(A * B) ⊗ₖ (C * D) = (A ⊗ₖ C) * (B ⊗ₖ D)`. -/
theorem mul_kronecker_mul_eq {l m n p q r R : Type*} [Fintype m] [Fintype q] [CommSemiring R]
    (A : Matrix l m R) (B : Matrix m n R) (C : Matrix p q R) (D : Matrix q r R) :
    (A * B) ⊗ₖ (C * D) = (A ⊗ₖ C) * (B ⊗ₖ D) :=
  Matrix.mul_kronecker_mul A B C D

/-- Inverse of the Kronecker product of nonsingular square matrices: `(A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹`. -/
theorem inv_kronecker_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv A hA, Matrix.mul_nonsing_inv B hB,
    Matrix.one_kronecker_one]

/-- Conjugate transpose of a Kronecker product: `(A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ`. -/
theorem conjTranspose_kronecker_eq {m n p q : Type*} (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply]

/-- Multiplicativity of trace under Kronecker product: `(A ⊗ₖ B).trace = A.trace * B.trace`. -/
theorem trace_kronecker_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) : (A ⊗ₖ B).trace = A.trace * B.trace := by
  rw [Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum, ← Finset.sum_mul]

/-- The Kronecker product of two diagonal matrices is diagonal. -/
theorem diagonal_kronecker_diagonal_eq {m n : Type*} [DecidableEq m] [DecidableEq n]
    (d₁ : m → ℂ) (d₂ : n → ℂ) :
    Matrix.diagonal d₁ ⊗ₖ Matrix.diagonal d₂ =
      Matrix.diagonal (fun p : m × n => d₁ p.1 * d₂ p.2) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;> simp [h₁, h₂]

/-- Kronecker product of rank-one Dirac outer products reindexed along `finProdFinEquiv`. -/
theorem kronecker_ketBra_reindex {M N : ℕ} (ψ₁ φ₁ : Fin M → ℂ) (ψ₂ φ₂ : Fin N → ℂ) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv (ketBra ψ₁ φ₁ ⊗ₖ ketBra ψ₂ φ₂) =
      ketBra (fun k => ψ₁ (finProdFinEquiv.symm k).1 * ψ₂ (finProdFinEquiv.symm k).2)
        (fun k => φ₁ (finProdFinEquiv.symm k).1 * φ₂ (finProdFinEquiv.symm k).2) := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    ketBra_apply, star_mul']; ring

/-! ### 2. Computational basis and $n$-qubit Kronecker products -/

/-- Single-qubit computational basis vector `|z⟩ ∈ ℂ^2` (`z ∈ Fin 2`). -/
def ketBit (z : Fin 2) : Fin 2 → ℂ := Pi.single z 1
theorem ketBit_def (z : Fin 2) : ketBit z = Pi.single z 1 := by rfl
@[simp] theorem ketBit_apply (z w : Fin 2) : ketBit z w = if w = z then 1 else 0 := by
  rw [ketBit_def, Pi.single_apply]
theorem star_ketBit_dotProduct_ketBit (z w : Fin 2) :
    star (ketBit z) ⬝ᵥ ketBit w = if z = w then 1 else 0 := by
  fin_cases z <;> fin_cases w <;> simp [dotProduct]

/-- Computational basis vector `|b_n(k)⟩ ∈ ℂ^{2^n}` indexed by `k ∈ Fin (2 ^ n)`. -/
def ketBasis (n : ℕ) (k : Fin (2 ^ n)) : Fin (2 ^ n) → ℂ := Pi.single k 1
theorem ketBasis_def (n : ℕ) (k : Fin (2 ^ n)) : ketBasis n k = Pi.single k 1 := by rfl
@[simp] theorem ketBasis_apply (n : ℕ) (k l : Fin (2 ^ n)) :
    ketBasis n k l = if l = k then 1 else 0 := by rw [ketBasis_def, Pi.single_apply]

/-- Orthonormality of the computational basis `{|b_n(k)⟩ : k ∈ Fin (2 ^ n)}`. -/
@[simp] theorem star_ketBasis_dotProduct_ketBasis (n : ℕ) (j k : Fin (2 ^ n)) :
    star (ketBasis n j) ⬝ᵥ ketBasis n k = if j = k then 1 else 0 := by
  rw [dotProduct, Finset.sum_eq_single j (fun l _ hlj => by simp [hlj]) (by simp)]
  by_cases hjk : j = k <;> simp [hjk]

@[simp] theorem norm_toLp_ketBasis (n : ℕ) (k : Fin (2 ^ n)) :
    ‖WithLp.toLp 2 (ketBasis n k)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single k (fun l _ hlk => by simp [hlk]) (by simp)]; simp

/-- Computational basis vector `|z_1 ⋯ z_n⟩ = |b_n^{-1}(z)⟩` indexed by `z : Fin n → Fin 2`. -/
def ketBits {n : ℕ} (z : Fin n → Fin 2) : Fin (2 ^ n) → ℂ := ketBasis n ((binaryEquiv n).symm z)
theorem ketBits_def {n : ℕ} (z : Fin n → Fin 2) :
    ketBits z = ketBasis n ((binaryEquiv n).symm z) := by rfl
@[simp] theorem ketBits_binaryEquiv (n : ℕ) (k : Fin (2 ^ n)) :
    ketBits (binaryEquiv n k) = ketBasis n k := by rw [ketBits_def, Equiv.symm_apply_apply]
@[simp] theorem ketBits_zero (n : ℕ) : ketBits (0 : Fin n → Fin 2) = ketBasis n 0 := by
  rw [ketBits_def, binaryEquiv_symm_zero]
@[simp] theorem ketBits_apply {n : ℕ} (z : Fin n → Fin 2) (k : Fin (2 ^ n)) :
    ketBits z k = if binaryEquiv n k = z then 1 else 0 := by
  simp only [ketBits_def, ketBasis_apply, Equiv.eq_symm_apply]
@[simp] theorem star_ketBits_dotProduct_ketBits {n : ℕ} (z w : Fin n → Fin 2) :
    star (ketBits z) ⬝ᵥ ketBits w = if z = w then 1 else 0 := by
  simp only [ketBits_def, star_ketBasis_dotProduct_ketBasis, (binaryEquiv n).symm.injective.eq_iff]

/-- Tensor-product state vector `ψ_0 ⊗ ⋯ ⊗ ψ_{n-1} ∈ ℂ^{2^n}` of `n` single-qubit vectors. -/
def qubitTensorVec {n : ℕ} (ψ : Fin n → Fin 2 → ℂ) : Fin (2 ^ n) → ℂ :=
  fun k => ∏ j : Fin n, ψ j (binaryEquiv n k j)
@[simp] theorem qubitTensorVec_apply {n : ℕ} (ψ : Fin n → Fin 2 → ℂ) (k : Fin (2 ^ n)) :
    qubitTensorVec ψ k = ∏ j : Fin n, ψ j (binaryEquiv n k j) := by rfl

/-- The `n`-fold tensor product of `ketBit (z j)` equals `ketBits z`. -/
@[simp] theorem qubitTensorVec_ketBit {n : ℕ} (z : Fin n → Fin 2) :
    qubitTensorVec (fun j => ketBit (z j)) = ketBits z := by
  ext k; simp only [qubitTensorVec_apply, ketBit_apply, ketBits_apply]
  by_cases hkz : binaryEquiv n k = z
  · subst hkz; simp only [↓reduceIte, Finset.prod_const_one]
  · simp only [hkz, ↓reduceIte]; obtain ⟨j, hj⟩ := Function.ne_iff.mp hkz
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h => (hj h).elim)

/-- Inner product multiplicativity of `qubitTensorVec`. -/
theorem star_qubitTensorVec_dotProduct {n : ℕ} (ψ φ : Fin n → Fin 2 → ℂ) :
    star (qubitTensorVec ψ) ⬝ᵥ qubitTensorVec φ = ∏ j : Fin n, (star (ψ j) ⬝ᵥ φ j) := by
  rw [dotProduct, ← Equiv.sum_comp (binaryEquiv n).symm]
  simp only [Pi.star_apply, qubitTensorVec_apply, Equiv.apply_symm_apply, star_prod,
    ← Finset.prod_mul_distrib, dotProduct]
  exact (Fintype.prod_sum fun j b => star (ψ j b) * φ j b).symm

/-- Euclidean norm multiplicativity of `qubitTensorVec`. -/
theorem norm_toLp_qubitTensorVec {n : ℕ} (ψ : Fin n → Fin 2 → ℂ) :
    ‖WithLp.toLp 2 (qubitTensorVec ψ)‖ = ∏ j : Fin n, ‖WithLp.toLp 2 (ψ j)‖ := by
  have hsq : ‖WithLp.toLp 2 (qubitTensorVec ψ)‖ ^ 2 = (∏ j : Fin n, ‖WithLp.toLp 2 (ψ j)‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (binaryEquiv n).symm, ← Finset.prod_pow]
    simp only [qubitTensorVec_apply, Equiv.apply_symm_apply, norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum fun j b => ‖ψ j b‖ ^ 2]
    exact Finset.prod_congr rfl fun j _ => (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (ψ j))).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp hsq

/-- `n`-qubit Kronecker product matrix `M_0 ⊗ ⋯ ⊗ M_{n-1}` in `𝕄_{2^n}(ℂ)` via `binaryEquiv`. -/
def qubitTensorMat {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun k l => ∏ j : Fin n, M j (binaryEquiv n k j) (binaryEquiv n l j)
@[simp] theorem qubitTensorMat_apply {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (k l : Fin (2 ^ n)) :
    qubitTensorMat M k l = ∏ j : Fin n, M j (binaryEquiv n k j) (binaryEquiv n l j) := by rfl

/-- Equivalence `Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1))` splitting LSB from the remaining bits. -/
def splitLsbEquiv (n : ℕ) : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) where
  toFun p := (binaryEquiv (n + 1)).symm (Fin.cons p.1 (binaryEquiv n p.2))
  invFun m := (binaryEquiv (n + 1) m 0, (binaryEquiv n).symm (Fin.tail (binaryEquiv (n + 1) m)))
  left_inv := fun ⟨b, k⟩ => by
    simp only [Equiv.apply_symm_apply, Fin.cons_zero, Fin.tail_cons, Equiv.symm_apply_apply]
  right_inv m := by
    simp only [Equiv.apply_symm_apply, Fin.cons_self_tail, Equiv.symm_apply_apply]

/-- Inductive Kronecker step: `qubitTensorMat M` on `n + 1` qubits agrees with
`M 0 ⊗ₖ qubitTensorMat (Fin.tail M)` reindexed along `splitLsbEquiv n`. -/
theorem qubitTensorMat_succ_eq_reindex_kronecker {n : ℕ}
    (M : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    qubitTensorMat M = Matrix.reindex (splitLsbEquiv n) (splitLsbEquiv n)
      (M 0 ⊗ₖ qubitTensorMat (Fin.tail M)) := by
  ext k l
  simp only [qubitTensorMat_apply, Matrix.reindex_apply, Matrix.submatrix_apply, splitLsbEquiv,
    Equiv.coe_fn_symm_mk, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply, Fin.tail]
  exact Fin.prod_univ_succ _

@[simp] theorem qubitTensorMat_one (n : ℕ) :
    qubitTensorMat (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext k l; simp only [qubitTensorMat_apply, Matrix.one_apply]
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte, Finset.prod_const_one]
  · simp only [hkl, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ((binaryEquiv n).injective.ne hkl)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h => (hj h).elim)

theorem qubitTensorMat_mul {n : ℕ} (M N : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    qubitTensorMat (fun j => M j * N j) = qubitTensorMat M * qubitTensorMat N := by
  ext k l; simp only [qubitTensorMat_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum fun j b => M j (binaryEquiv n k j) b * N j b (binaryEquiv n l j),
    ← Equiv.sum_comp (binaryEquiv n).symm]
  exact Finset.sum_congr rfl fun z _ => by
    simp only [Equiv.apply_symm_apply, Finset.prod_mul_distrib]

@[simp] theorem qubitTensorMat_conjTranspose {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitTensorMat M)ᴴ = qubitTensorMat (fun j => (M j)ᴴ) := by
  ext k l; simp only [Matrix.conjTranspose_apply, qubitTensorMat_apply, star_prod]

@[simp] theorem qubitTensorMat_trace {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitTensorMat M).trace = ∏ j : Fin n, (M j).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, qubitTensorMat_apply]
  rw [← Equiv.sum_comp (binaryEquiv n).symm]; simp only [Equiv.apply_symm_apply]
  exact (Fintype.prod_sum fun j b => M j b b).symm

theorem qubitTensorMat_ketBra {n : ℕ} (ψ φ : Fin n → Fin 2 → ℂ) :
    qubitTensorMat (fun j => ketBra (ψ j) (φ j)) =
      ketBra (qubitTensorVec ψ) (qubitTensorVec φ) := by
  ext k l; simp only [qubitTensorMat_apply, ketBra_apply, qubitTensorVec_apply, star_prod,
    Finset.prod_mul_distrib]

theorem qubitTensorMat_mulVec_qubitTensorVec {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : Fin n → Fin 2 → ℂ) :
    qubitTensorMat M *ᵥ qubitTensorVec ψ = qubitTensorVec (fun j => M j *ᵥ ψ j) := by
  ext k; simp only [Matrix.mulVec, dotProduct, qubitTensorMat_apply, qubitTensorVec_apply]
  rw [← Equiv.sum_comp (binaryEquiv n).symm]
  simp only [Equiv.apply_symm_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun j b => M j (binaryEquiv n k j) b * ψ j b).symm

theorem qubitTensorMat_mulVec_ketBits {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (z : Fin n → Fin 2) :
    qubitTensorMat M *ᵥ ketBits z = qubitTensorVec (fun j => M j *ᵥ ketBit (z j)) := by
  rw [← qubitTensorVec_ketBit, qubitTensorMat_mulVec_qubitTensorVec]

theorem qubitTensorMat_diagonal {n : ℕ} (d : Fin n → Fin 2 → ℂ) :
    qubitTensorMat (fun j => Matrix.diagonal (d j)) =
      Matrix.diagonal (fun k => ∏ j : Fin n, d j (binaryEquiv n k j)) := by
  ext k l; simp only [qubitTensorMat_apply, Matrix.diagonal_apply]
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]
  · simp only [hkl, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ((binaryEquiv n).injective.ne hkl)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h => (hj h).elim)

theorem qubitTensorMat_isHermitian {n : ℕ} {M : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ j, (M j).IsHermitian) : (qubitTensorMat M).IsHermitian := by
  rw [Matrix.IsHermitian, qubitTensorMat_conjTranspose]; congr 1; ext j : 1; exact (hM j).eq

theorem qubitTensorMat_mem_unitaryGroup {n : ℕ} {M : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ j, M j ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    qubitTensorMat M ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, qubitTensorMat_conjTranspose,
    ← qubitTensorMat_mul]
  have hmul : (fun j => (M j)ᴴ * M j) = fun _ => 1 := by
    ext j : 1; rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem (hM j)
  rw [hmul, qubitTensorMat_one]

/-- `n`-fold Kronecker product `U_0 ⊗ ⋯ ⊗ U_{n-1} ∈ U(2^n)` of single-qubit unitaries. -/
def qubitTensorUnitary {n : ℕ} (U : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
  ⟨qubitTensorMat (fun j => (U j).1), qubitTensorMat_mem_unitaryGroup fun j => (U j).2⟩
@[simp] theorem coe_qubitTensorUnitary {n : ℕ} (U : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) :
    (qubitTensorUnitary U).1 = qubitTensorMat (fun j => (U j).1) := by rfl
@[simp] theorem qubitTensorUnitary_one (n : ℕ) :
    qubitTensorUnitary (1 : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) = 1 :=
  Subtype.ext (qubitTensorMat_one n)
theorem qubitTensorUnitary_mul {n : ℕ} (U V : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) :
    qubitTensorUnitary (U * V) = qubitTensorUnitary U * qubitTensorUnitary V :=
  Subtype.ext (qubitTensorMat_mul _ _)
@[simp] theorem qubitTensorUnitary_star {n : ℕ} (U : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) :
    star (qubitTensorUnitary U) = qubitTensorUnitary (star U) :=
  Subtype.ext (qubitTensorMat_conjTranspose _)

/-! ### 3. Single-qubit and $n$-qubit Quantum Processor Units -/

/-- A single-qubit QPU `(A, ρ)` consists of a Hermitian observable `A ∈ 𝕄_2(ℂ)` and a pure state
`ρ ∈ 𝒮_1(𝕄_2(ℂ))`. -/
def IsSingleQubitQPU (A ρ : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  A.IsHermitian ∧ ρ ∈ densityMatrixOfRank 2 1
@[simp] theorem isSingleQubitQPU_iff (A ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    IsSingleQubitQPU A ρ ↔ A.IsHermitian ∧ ρ ∈ densityMatrixOfRank 2 1 := by exact Iff.rfl

/-- Every single-qubit QPU state is a unit-vector outer product `|ψ⟩⟨ψ|`. -/
theorem IsSingleQubitQPU.exists_unit_ketBra {A ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsSingleQubitQPU A ρ) :
    ∃ ψ : EuclideanSpace ℂ (Fin 2), ‖ψ‖ = 1 ∧ ρ = ketBra ψ.ofLp ψ.ofLp :=
  (pure_state_iff ρ).mp h.2

/-- Linear combination `c₀ |0⟩⟨0| + c₁ |1⟩⟨1|` equals `diagonal ![c₀, c₁]`. -/
theorem ketBit_spectral_sum (c₀ c₁ : ℂ) :
    c₀ • ketBra (ketBit 0) (ketBit 0) + c₁ • ketBra (ketBit 1) (ketBit 1) =
      Matrix.diagonal ![c₀, c₁] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma pauliX_conj_diagonal (c₀ c₁ : ℂ) :
    pauliXUnitary.1 * Matrix.diagonal ![c₀, c₁] * pauliXUnitary.1ᴴ =
      Matrix.diagonal ![c₁, c₀] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma unitary_diag_ordered_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
      A = U.1 * Matrix.diagonal ![((min (hA.eigenvalues 0) (hA.eigenvalues 1) : ℝ) : ℂ),
        ((max (hA.eigenvalues 0) (hA.eigenvalues 1) : ℝ) : ℂ)] * U.1ᴴ := by
  let V := hA.eigenvectorUnitary
  have hspec : A = V.1 * Matrix.diagonal ![((hA.eigenvalues 0 : ℝ) : ℂ),
      ((hA.eigenvalues 1 : ℝ) : ℂ)] * V.1ᴴ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp
  by_cases hle : hA.eigenvalues 0 ≤ hA.eigenvalues 1
  · exact ⟨V, by simpa [min_eq_left hle, max_eq_right hle] using hspec⟩
  · have hle' : hA.eigenvalues 1 ≤ hA.eigenvalues 0 := le_of_not_ge hle
    refine ⟨V * pauliXUnitary, ?_⟩
    rw [min_eq_right hle', max_eq_left hle', Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc A = V.1 * (pauliXUnitary.1 * Matrix.diagonal ![((hA.eigenvalues 1 : ℝ) : ℂ),
            ((hA.eigenvalues 0 : ℝ) : ℂ)] * pauliXUnitary.1ᴴ) * V.1ᴴ := by
          rw [pauliX_conj_diagonal, ← hspec]
      _ = V.1 * pauliXUnitary.1 * Matrix.diagonal ![((hA.eigenvalues 1 : ℝ) : ℂ),
            ((hA.eigenvalues 0 : ℝ) : ℂ)] * (pauliXUnitary.1ᴴ * V.1ᴴ) := by
          simp only [Matrix.mul_assoc]

/-- Ordered spectral decomposition `A = U (lam₀ |0⟩⟨0| + lam₁ |1⟩⟨1|) Uᴴ` with `lam₀ ≤ lam₁`. -/
theorem exists_singleQubit_spectral_decomp {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    ∃ (U : Matrix.unitaryGroup (Fin 2) ℂ) (lam₀ lam₁ : ℝ),
      lam₀ ≤ lam₁ ∧ A = U.1 * ((lam₀ : ℂ) • ketBra (ketBit 0) (ketBit 0) +
        (lam₁ : ℂ) • ketBra (ketBit 1) (ketBit 1)) * U.1ᴴ := by
  obtain ⟨U, hU⟩ := unitary_diag_ordered_fin_two hA
  exact ⟨U, _, _, min_le_max, by rwa [ketBit_spectral_sum]⟩

private lemma injective_fin_two_of_lt {lam₀ lam₁ : ℝ} (hlam : lam₀ < lam₁) :
    Function.Injective ![lam₀, lam₁] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [hlam.ne, hlam.ne'] at hij ⊢

/-- Spectral events of `A = U diag(lam₀, lam₁) Uᴴ` (`lam₀ < lam₁`): `P_{A=lam_z} = U |z⟩⟨z| Uᴴ`. -/
theorem singleQubit_spectralEvent_conj (U : Matrix.unitaryGroup (Fin 2) ℂ) {lam₀ lam₁ : ℝ}
    (hlam : lam₀ < lam₁) :
    let A := U.1 * Matrix.diagonal ![(lam₀ : ℂ), (lam₁ : ℂ)] * U.1ᴴ
    spectralEvent A lam₀ = U.1 * ketBra (ketBit 0) (ketBit 0) * U.1ᴴ ∧
      spectralEvent A lam₁ = U.1 * ketBra (ketBit 1) (ketBit 1) * U.1ᴴ := by
  have hd_eq : Matrix.diagonal ![(lam₀ : ℂ), (lam₁ : ℂ)] =
      Matrix.diagonal (fun i => (![lam₀, lam₁] i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨_, _, hev, _⟩ :=
    unitary_invariance_quantumLaw (isHermitian_diagonal_ofReal ![lam₀, lam₁]) 0 U
  have h0 := spectralEvent_diagonal_of_injective (injective_fin_two_of_lt hlam) 0
  have h1 := spectralEvent_diagonal_of_injective (injective_fin_two_of_lt hlam) 1
  change spectralEvent (Matrix.diagonal fun i => (![lam₀, lam₁] i : ℂ)) lam₀ = _ at h0
  change spectralEvent (Matrix.diagonal fun i => (![lam₀, lam₁] i : ℂ)) lam₁ = _ at h1
  dsimp only; rw [hd_eq, ← hev lam₀, ← hev lam₁, h0, h1, ketBit_def, ketBit_def]
  exact ⟨rfl, rfl⟩

/-- Computational-basis single-qubit QPU witness, spectral events, and Born law for
`A = diag(lam₀, lam₁)` (`lam₀ < lam₁`) and `ρ = |ψ⟩⟨ψ|` (`‖ψ‖ = 1`). -/
theorem singleQubit_computational_law {lam₀ lam₁ : ℝ} (hlam : lam₀ < lam₁)
    {ψ : EuclideanSpace ℂ (Fin 2)} (hψ : ‖ψ‖ = 1) (z : Fin 2) :
    let A := Matrix.diagonal ![(lam₀ : ℂ), (lam₁ : ℂ)]
    IsSingleQubitQPU A (ketBra ψ.ofLp ψ.ofLp) ∧
      spectralEvent A (if z = 0 then lam₀ else lam₁) = ketBra (ketBit z) (ketBit z) ∧
      quantumLaw (ketBra ψ.ofLp ψ.ofLp) A (if z = 0 then lam₀ else lam₁) = ‖ψ z‖ ^ 2 := by
  dsimp only
  let d : Fin 2 → ℝ := ![lam₀, lam₁]
  have hd_eq : Matrix.diagonal ![(lam₀ : ℂ), (lam₁ : ℂ)] =
      Matrix.diagonal (fun i => (d i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hz : (if z = 0 then lam₀ else lam₁) = d z := by fin_cases z <;> rfl
  rw [hd_eq, hz]
  exact ⟨⟨isHermitian_diagonal_ofReal d, (pure_state_iff _).mpr ⟨ψ, hψ, rfl⟩⟩,
    by simpa [ketBit_def] using
      spectralEvent_diagonal_of_injective (injective_fin_two_of_lt hlam) z,
    quantumLaw_ketBra_diagonal_of_injective ψ (injective_fin_two_of_lt hlam) z⟩

private lemma ketBit_zero_mem_densityMatrixOfRank :
    ketBra (ketBit 0) (ketBit 0) ∈ densityMatrixOfRank 2 1 :=
  (pure_state_iff _).mpr ⟨WithLp.toLp 2 (ketBit 0), by simp [ketBit_def], rfl⟩

private lemma min_max_eigenvalues_diagonal_two (a b : ℝ)
    (hH : (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).IsHermitian) :
    min (hH.eigenvalues 0) (hH.eigenvalues 1) = min a b ∧
      max (hH.eigenvalues 0) (hH.eigenvalues 1) = max a b := by
  have hmem : ∀ i : Fin 2, hH.eigenvalues i = a ∨ hH.eigenvalues i = b := fun i => by
    by_contra hne; push Not at hne
    have hspec : (hH.eigenvalues i : ℝ) ∈ spectrum ℝ (Matrix.diagonal ![(a : ℂ), (b : ℂ)]) := by
      rw [hH.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
    have hspecC := (spectrum.algebraMap_mem_iff ℂ).mpr hspec
    rw [spectrum.mem_iff] at hspecC; apply hspecC
    have hxa : ((hH.eigenvalues i : ℂ) - a) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne hne.1)
    have hxb : ((hH.eigenvalues i : ℂ) - b) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne hne.2)
    refine isUnit_iff_exists_inv.mpr ⟨Matrix.diagonal
      ![((hH.eigenvalues i : ℂ) - a)⁻¹, ((hH.eigenvalues i : ℂ) - b)⁻¹], ?_⟩
    ext r s; fin_cases r <;> fin_cases s
    · simpa [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Fin.sum_univ_two] using
        mul_inv_cancel₀ hxa
    · simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Fin.sum_univ_two] using
        mul_inv_cancel₀ hxb
  have htr := hH.trace_eq_sum_eigenvalues
  rw [Fin.sum_univ_two, Matrix.trace, Fin.sum_univ_two] at htr
  simp only [Matrix.diag_apply, Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one] at htr
  have hsum : hH.eigenvalues 0 + hH.eigenvalues 1 = a + b :=
    Complex.ofReal_injective (by push_cast; exact htr.symm)
  rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1
  · have hab : a = b := by linarith
    rw [h0, h1, hab]; simp
  · simp [h0, h1]
  · simp [h0, h1, min_comm, max_comm]
  · have hab : a = b := by linarith
    rw [h0, h1, hab]; simp

/-- Counterexample showing `lam₀ < lam₁` is required in the single-qubit spectral event formula:
for `A = I_2` (`lam₀ = lam₁ = 1`) and `ρ = |0⟩⟨0|`, `spectralEvent A 1 = I_2 ≠ |0⟩⟨0|`. -/
theorem singleQubit_degenerate_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1]
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := ketBra (ketBit 0) (ketBit 0)
    IsSingleQubitQPU A ρ ∧ spectralEvent A 1 ≠ ketBra (ketBit 0) (ketBit 0) := by
  dsimp only
  have hA1 : Matrix.diagonal ![((1 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hA1' : Matrix.diagonal ![(1 : ℂ), 1] = 1 := by simpa using hA1
  let hH1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := Matrix.isHermitian_one
  refine ⟨⟨by rw [hA1']; exact hH1, ketBit_zero_mem_densityMatrixOfRank⟩, ?_⟩
  rw [hA1']
  have hmin_max : min (hH1.eigenvalues 0) (hH1.eigenvalues 1) = 1 ∧
      max (hH1.eigenvalues 0) (hH1.eigenvalues 1) = 1 := by
    have hgen : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian),
        M = Matrix.diagonal ![((1 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] →
        min (hM.eigenvalues 0) (hM.eigenvalues 1) = 1 ∧
          max (hM.eigenvalues 0) (hM.eigenvalues 1) = 1 := by
      rintro _ hM rfl; simpa using min_max_eigenvalues_diagonal_two 1 1 hM
    exact hgen 1 hH1 hA1.symm
  have heig0 : hH1.eigenvalues 0 = 1 := le_antisymm
    (hmin_max.2 ▸ le_max_left _ _) (hmin_max.1 ▸ min_le_left _ _)
  have heig1' : hH1.eigenvalues 1 = 1 := le_antisymm
    (hmin_max.2 ▸ le_max_right _ _) (hmin_max.1 ▸ min_le_right _ _)
  have heig1 : ∀ i : Fin 2, hH1.eigenvalues i = 1 := fun i => by
    fin_cases i <;> [exact heig0; exact heig1']
  have himg : Finset.univ.image hH1.eigenvalues = {1} := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, heig1]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
  have hev1 : spectralEvent (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
    have hsum := sum_spectralEvent_eq_one hH1
    rwa [himg, Finset.sum_singleton] at hsum
  rw [hev1]; intro h; have h11 := congrFun (congrFun h 1) 1; simp at h11

/-- Counterexample showing computational-basis alignment is required in the single-qubit spectral
event formula: for `U = pauliXUnitary`, `lam₀ = 0 < 1 = lam₁`, and `A = U diag(0, 1) Uᴴ`,
`spectralEvent A 0 = |1⟩⟨1| ≠ |0⟩⟨0|`. -/
theorem singleQubit_pauliX_counterexample :
    let A := pauliXUnitary.1 * Matrix.diagonal ![(0 : ℂ), 1] * pauliXUnitary.1ᴴ
    let ρ := ketBra (ketBit 0) (ketBit 0)
    IsSingleQubitQPU A ρ ∧ spectralEvent A 0 = ketBra (ketBit 1) (ketBit 1) ∧
      spectralEvent A 0 ≠ ketBra (ketBit 0) (ketBit 0) ∧ quantumLaw ρ A 0 = 0 := by
  dsimp only
  have hA_eq : pauliXUnitary.1 * Matrix.diagonal ![(0 : ℂ), 1] * pauliXUnitary.1ᴴ =
      Matrix.diagonal (fun i : Fin 2 => (![(1 : ℝ), 0] i : ℂ)) := by
    rw [pauliX_conj_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hev0 : spectralEvent (pauliXUnitary.1 * Matrix.diagonal ![(0 : ℂ), 1] * pauliXUnitary.1ᴴ)
      0 = ketBra (ketBit 1) (ketBit 1) := by
    have h01 := (singleQubit_spectralEvent_conj pauliXUnitary zero_lt_one).1
    norm_num at h01; rw [h01]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨by rw [hA_eq]; exact isHermitian_diagonal_ofReal ![1, 0],
      ketBit_zero_mem_densityMatrixOfRank⟩, hev0, ?_, ?_⟩
  · rw [hev0]; intro h; have h00 := congrFun (congrFun h 0) 0; simp at h00
  · rw [quantumLaw_def, hev0, hsInner_def, ketBra_conjTranspose, ketBra_mul_ketBra,
      star_ketBit_dotProduct_ketBit]; simp

/-- An `n`-qubit QPU consists of `n` Hermitian single-qubit observables on a common pure state
`ρ ∈ 𝒮_1(𝕄_2(ℂ))`. -/
def IsNQubitQPU {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ j : Fin n, (A j).IsHermitian) ∧ ρ ∈ densityMatrixOfRank 2 1
@[simp] theorem isNQubitQPU_iff {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    IsNQubitQPU A ρ ↔ (∀ j : Fin n, (A j).IsHermitian) ∧ ρ ∈ densityMatrixOfRank 2 1 := by
  exact Iff.rfl

theorem IsNQubitQPU.isHermitian_qubitTensorMat {n : ℕ} {A : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (h : IsNQubitQPU A ρ) : (qubitTensorMat A).IsHermitian :=
  qubitTensorMat_isHermitian h.1

/-- The `n`-fold Kronecker power `ρ^{⊗ n}` of a single-qubit pure state is pure in `𝕄_{2^n}(ℂ)`. -/
theorem qubitTensorMat_mem_densityMatrixOfRank_one (n : ℕ) {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ ∈ densityMatrixOfRank 2 1) :
    qubitTensorMat (fun _ : Fin n => ρ) ∈ densityMatrixOfRank (2 ^ n) 1 := by
  obtain ⟨ψ, hψ, rfl⟩ := (pure_state_iff ρ).mp hρ
  rw [qubitTensorMat_ketBra, pure_state_iff]
  exact ⟨WithLp.toLp 2 (qubitTensorVec fun _ => ψ.ofLp),
    by rw [norm_toLp_qubitTensorVec]; simp [hψ], rfl⟩

/-- Diagonal expansion `∑_k d_k |b_n(k)⟩⟨b_n(k)| = diagonal d`. -/
theorem sum_ketBasis_ketBra_eq_diagonal {n : ℕ} (d : Fin (2 ^ n) → ℂ) :
    (∑ k : Fin (2 ^ n), d k • ketBra (ketBasis n k) (ketBasis n k)) = Matrix.diagonal d := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, ketBra_apply, ketBasis_apply, smul_eq_mul,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i (fun k _ hki => by simp [hki.symm]) (by simp)]; simp
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ => by
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]

/-- Spectral conjugation representation of an `n`-qubit QPU `A_0 ⊗ ⋯ ⊗ A_{n-1}`. -/
theorem nQubitQPU_spectral_decomp {n : ℕ} (U : Fin n → Matrix.unitaryGroup (Fin 2) ℂ)
    (lam₀ lam₁ : Fin n → ℝ) :
    qubitTensorMat (fun j => (U j).1 * Matrix.diagonal ![(lam₀ j : ℂ), (lam₁ j : ℂ)] * (U j).1ᴴ) =
      (qubitTensorUnitary U).1 *
        (∑ k : Fin (2 ^ n),
          ((∏ j : Fin n, if binaryEquiv n k j = 0 then lam₀ j else lam₁ j : ℝ) : ℂ) •
            ketBra (ketBasis n k) (ketBasis n k)) *
        (qubitTensorUnitary U).1ᴴ := by
  have hdiag : Matrix.diagonal (fun k : Fin (2 ^ n) =>
      ((∏ j : Fin n, if binaryEquiv n k j = 0 then lam₀ j else lam₁ j : ℝ) : ℂ)) =
      qubitTensorMat (fun j => Matrix.diagonal ![(lam₀ j : ℂ), (lam₁ j : ℂ)]) := by
    rw [qubitTensorMat_diagonal]; congr 1; ext k; rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    generalize binaryEquiv n k j = z; fin_cases z <;> simp
  rw [sum_ketBasis_ketBra_eq_diagonal, coe_qubitTensorUnitary, qubitTensorMat_conjTranspose,
    hdiag, ← qubitTensorMat_mul, ← qubitTensorMat_mul]

/-- Factorized product law of an `n`-qubit QPU in the computational basis when the product
eigenvalue profile `k ↦ ∏_j lam_{b_n(k)_j}^{(j)}` is injective. -/
theorem nQubitQPU_product_law {n : ℕ} (ψ : EuclideanSpace ℂ (Fin 2)) {lam₀ lam₁ : Fin n → ℝ}
    (hinj : Function.Injective (fun k : Fin (2 ^ n) =>
      ∏ j : Fin n, if binaryEquiv n k j = 0 then lam₀ j else lam₁ j))
    (k : Fin (2 ^ n)) :
    let A := qubitTensorMat (fun j => Matrix.diagonal ![(lam₀ j : ℂ), (lam₁ j : ℂ)])
    let lam := ∏ j : Fin n, if binaryEquiv n k j = 0 then lam₀ j else lam₁ j
    spectralEvent A lam = ketBra (ketBasis n k) (ketBasis n k) ∧
      quantumLaw (qubitTensorMat (fun _ : Fin n => ketBra ψ.ofLp ψ.ofLp)) A lam =
        ∏ j : Fin n, ‖ψ (binaryEquiv n k j)‖ ^ 2 := by
  dsimp only
  let d : Fin (2 ^ n) → ℝ := fun m => ∏ j : Fin n, if binaryEquiv n m j = 0 then lam₀ j else lam₁ j
  have hA_eq : qubitTensorMat (fun j => Matrix.diagonal ![(lam₀ j : ℂ), (lam₁ j : ℂ)]) =
      Matrix.diagonal (fun m => (d m : ℂ)) := by
    rw [qubitTensorMat_diagonal]; congr 1; ext m; rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    generalize binaryEquiv n m j = z; fin_cases z <;> simp
  rw [hA_eq, qubitTensorMat_ketBra]
  refine ⟨?_, ?_⟩
  · rw [ketBasis_def]; exact spectralEvent_diagonal_of_injective hinj k
  · let Φ : EuclideanSpace ℂ (Fin (2 ^ n)) := WithLp.toLp 2 (qubitTensorVec fun _ => ψ.ofLp)
    have hlaw := quantumLaw_ketBra_diagonal_of_injective Φ hinj k
    change quantumLaw _ _ _ = ‖qubitTensorVec (fun _ => ψ.ofLp) k‖ ^ 2 at hlaw
    rw [hlaw, qubitTensorVec_apply, norm_prod, ← Finset.prod_pow]

/-! ### 4. State evolution, Universal Digital Quantum Computer, and Examples 1 & 2 -/

/-- Discrete unitary state-evolution map `𝒩(U, ρ) = U ρ Uᴴ` on `𝕄_N(ℂ)`. -/
def stateEvolution {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := U.1 * ρ * U.1ᴴ
theorem stateEvolution_def {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) : stateEvolution U ρ = U.1 * ρ * U.1ᴴ := by rfl
@[simp] theorem stateEvolution_one {N : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ) :
    stateEvolution 1 ρ = ρ := by simp [stateEvolution_def]
theorem stateEvolution_mul {N : ℕ} (U V : Matrix.unitaryGroup (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) :
    stateEvolution (U * V) ρ = stateEvolution U (stateEvolution V ρ) := by
  simp [stateEvolution_def, Matrix.mul_assoc]

theorem stateEvolution_ketBra {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (ψ φ : Fin N → ℂ) :
    stateEvolution U (ketBra ψ φ) = ketBra (U.1 *ᵥ ψ) (U.1 *ᵥ φ) := by
  ext i j; simp only [stateEvolution_def, Matrix.mul_apply, ketBra_apply,
    Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- `stateEvolution U` preserves density matrices. -/
theorem stateEvolution_isDensityMatrix {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) :
    (stateEvolution U ρ).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨by rw [stateEvolution_def]; simpa using
    hρ.posSemidef.conjTranspose_mul_mul_same U.1ᴴ, ?_⟩
  rw [stateEvolution_def, Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem U.2, Matrix.one_mul, hρ.trace]

/-- `stateEvolution U` preserves matrix rank. -/
@[simp] theorem stateEvolution_rank {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) : (stateEvolution U ρ).rank = ρ.rank := by
  have hle : ∀ (V : Matrix.unitaryGroup (Fin N) ℂ) (σ : Matrix (Fin N) (Fin N) ℂ),
      (stateEvolution V σ).rank ≤ σ.rank := fun V σ =>
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right V.1 σ)
  refine le_antisymm (hle U ρ) ?_
  have hinv : stateEvolution (star U) (stateEvolution U ρ) = ρ := by
    rw [← stateEvolution_mul, Unitary.star_mul_self, stateEvolution_one]
  simpa [hinv] using hle (star U) (stateEvolution U ρ)

/-- `stateEvolution U` leaves each fixed-rank state stratum `𝒮_r(𝕄_N(ℂ))` invariant. -/
theorem stateEvolution_mem_densityMatrixOfRank {N r : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ ∈ densityMatrixOfRank N r) :
    stateEvolution U ρ ∈ densityMatrixOfRank N r := by
  obtain ⟨hdm, hrk⟩ := mem_densityMatrixOfRank_iff.mp hρ
  exact mem_densityMatrixOfRank_iff.mpr ⟨stateEvolution_isDensityMatrix U hdm,
    (stateEvolution_rank U ρ).trans hrk⟩

/-- Fixed initial pure state `ρ₀ = |b_n(0)⟩⟨b_n(0)|` of an `n`-qubit UDQC. -/
def udqcInitialState (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ketBra (ketBasis n 0) (ketBasis n 0)
theorem udqcInitialState_def (n : ℕ) :
    udqcInitialState n = ketBra (ketBasis n 0) (ketBasis n 0) := by rfl

/-- Tensor-power decomposition `udqcInitialState n = (|0⟩⟨0|)^{⊗ n}`. -/
theorem udqcInitialState_eq_qubitTensorMat (n : ℕ) :
    udqcInitialState n = qubitTensorMat (fun _ : Fin n => ketBra (ketBit 0) (ketBit 0)) := by
  rw [qubitTensorMat_ketBra,
    show (fun _ : Fin n => ketBit 0) = fun j : Fin n => ketBit ((0 : Fin n → Fin 2) j) from rfl,
    qubitTensorVec_ketBit, ketBits_zero, udqcInitialState_def]

/-- `udqcInitialState n` is a pure state in `𝒮_1(𝕄_{2^n}(ℂ))`. -/
theorem udqcInitialState_mem_densityMatrixOfRank_one (n : ℕ) :
    udqcInitialState n ∈ densityMatrixOfRank (2 ^ n) 1 :=
  (pure_state_iff _).mpr ⟨WithLp.toLp 2 (ketBasis n 0), norm_toLp_ketBasis n 0, rfl⟩

theorem stateEvolution_udqcInitialState {n : ℕ} (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    stateEvolution U (udqcInitialState n) = ketBra (U.1 *ᵥ ketBasis n 0) (U.1 *ᵥ ketBasis n 0) :=
  stateEvolution_ketBra U _ _

/-- A Universal Digital Quantum Computer `(A, ρ₀, 𝒩)` on `n` qubits in `𝕄_{2^n}(ℂ)`, specified by
its `n` Hermitian single-qubit observables `A_0, …, A_{n-1}`. -/
structure UniversalDigitalQuantumComputer (n : ℕ) where
  /-- The `n` single-qubit observables `A_0, …, A_{n-1} ∈ 𝕄_2(ℂ)`. -/
  singleQubitObs : Fin n → Matrix (Fin 2) (Fin 2) ℂ
  /-- Each single-qubit observable is Hermitian. -/
  isHermitian_singleQubitObs : ∀ j : Fin n, (singleQubitObs j).IsHermitian

/-- Combined `n`-qubit observable `A = A_0 ⊗ ⋯ ⊗ A_{n-1}` of a UDQC. -/
def UniversalDigitalQuantumComputer.obs {n : ℕ} (Q : UniversalDigitalQuantumComputer n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := qubitTensorMat Q.singleQubitObs
theorem UniversalDigitalQuantumComputer.obs_def {n : ℕ} (Q : UniversalDigitalQuantumComputer n) :
    Q.obs = qubitTensorMat Q.singleQubitObs := by rfl
theorem UniversalDigitalQuantumComputer.isHermitian_obs {n : ℕ}
    (Q : UniversalDigitalQuantumComputer n) : Q.obs.IsHermitian :=
  qubitTensorMat_isHermitian Q.isHermitian_singleQubitObs

/-- Initial pure state `|b_n(0)⟩⟨b_n(0)|` of a UDQC. -/
def UniversalDigitalQuantumComputer.initState {n : ℕ} :
    UniversalDigitalQuantumComputer n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun _ => udqcInitialState n
theorem UniversalDigitalQuantumComputer.initState_def {n : ℕ}
    (Q : UniversalDigitalQuantumComputer n) : Q.initState = udqcInitialState n := by rfl

/-- Evolved output pure state `𝒩_{ρ₀}(U) = U ρ₀ Uᴴ` of a UDQC under `U ∈ U(2^n)`. -/
def UniversalDigitalQuantumComputer.evolve {n : ℕ} (Q : UniversalDigitalQuantumComputer n)
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  stateEvolution U Q.initState
@[simp] theorem UniversalDigitalQuantumComputer.evolve_eq {n : ℕ}
    (Q : UniversalDigitalQuantumComputer n) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    Q.evolve U = stateEvolution U (udqcInitialState n) := by rfl

/-- Ordered single-qubit eigenvalue `lam_z^{(j)}` (`lam_0^{(j)} ≤ lam_1^{(j)}`) of qubit `j`. -/
noncomputable def UniversalDigitalQuantumComputer.singleQubitEigenvalue {n : ℕ}
    (Q : UniversalDigitalQuantumComputer n) (j : Fin n) (z : Fin 2) : ℝ :=
  let h := Q.isHermitian_singleQubitObs j
  if z = 0 then min (h.eigenvalues 0) (h.eigenvalues 1)
  else max (h.eigenvalues 0) (h.eigenvalues 1)

/-- Product eigenvalue `lam_{b_n(k)} = ∏_{j=0}^{n-1} lam_{b_n(k)_j}^{(j)}` for `k ∈ Fin (2 ^ n)`. -/
noncomputable def UniversalDigitalQuantumComputer.eigenvalue {n : ℕ}
    (Q : UniversalDigitalQuantumComputer n) (k : Fin (2 ^ n)) : ℝ :=
  ∏ j : Fin n, Q.singleQubitEigenvalue j (binaryEquiv n k j)
theorem UniversalDigitalQuantumComputer.eigenvalue_def {n : ℕ}
    (Q : UniversalDigitalQuantumComputer n) (k : Fin (2 ^ n)) :
    Q.eigenvalue k = ∏ j : Fin n, Q.singleQubitEigenvalue j (binaryEquiv n k j) := by rfl

/-- Every UDQC observable `Q.obs` admits a unitary diagonalization
`U (∑_k lam_{b_n(k)} |b_n(k)⟩⟨b_n(k)|) Uᴴ` with `U ∈ U(2^n)`. -/
theorem UniversalDigitalQuantumComputer.exists_unitary_spectral_decomp {n : ℕ}
    (Q : UniversalDigitalQuantumComputer n) :
    ∃ U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ,
      Q.obs = U.1 * (∑ k : Fin (2 ^ n),
        (Q.eigenvalue k : ℂ) • ketBra (ketBasis n k) (ketBasis n k)) * U.1ᴴ := by
  choose U hU using fun j => unitary_diag_ordered_fin_two (Q.isHermitian_singleQubitObs j)
  refine ⟨qubitTensorUnitary U, ?_⟩
  rw [Q.obs_def, show Q.singleQubitObs = fun j => (U j).1 *
      Matrix.diagonal ![((Q.singleQubitEigenvalue j 0 : ℝ) : ℂ),
        ((Q.singleQubitEigenvalue j 1 : ℝ) : ℂ)] * (U j).1ᴴ from funext hU]
  simpa [UniversalDigitalQuantumComputer.eigenvalue_def,
    UniversalDigitalQuantumComputer.singleQubitEigenvalue] using
    nQubitQPU_spectral_decomp U (fun j => Q.singleQubitEigenvalue j 0)
      (fun j => Q.singleQubitEigenvalue j 1)

/-- A UDQC is computational-basis non-degenerate if each single-qubit observable is diagonal in
the computational basis (`lam₀ j ≤ lam₁ j`) and the `2^n` product eigenvalues are injective. -/
def UniversalDigitalQuantumComputer.IsComputationalNonDegenerate {n : ℕ}
    (Q : UniversalDigitalQuantumComputer n) : Prop :=
  ∃ lam₀ lam₁ : Fin n → ℝ,
    (∀ j : Fin n, lam₀ j ≤ lam₁ j) ∧
    (∀ j : Fin n, Q.singleQubitObs j = Matrix.diagonal ![(lam₀ j : ℂ), (lam₁ j : ℂ)]) ∧
    Function.Injective (fun k : Fin (2 ^ n) =>
      ∏ j : Fin n, if binaryEquiv n k j = 0 then lam₀ j else lam₁ j)

private lemma UniversalDigitalQuantumComputer.IsComputationalNonDegenerate.eq_diag_and_inj {n : ℕ}
    {Q : UniversalDigitalQuantumComputer n} (hQ : Q.IsComputationalNonDegenerate) :
    Q.obs = Matrix.diagonal (fun k => (Q.eigenvalue k : ℂ)) ∧ Function.Injective Q.eigenvalue := by
  obtain ⟨lam₀, lam₁, hle, hobs, hinj⟩ := hQ
  have hsingle : ∀ (j : Fin n) (z : Fin 2),
      Q.singleQubitEigenvalue j z = if z = 0 then lam₀ j else lam₁ j := fun j z => by
    have hgen : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian),
        M = Matrix.diagonal ![(lam₀ j : ℂ), (lam₁ j : ℂ)] →
        min (hM.eigenvalues 0) (hM.eigenvalues 1) = lam₀ j ∧
          max (hM.eigenvalues 0) (hM.eigenvalues 1) = lam₁ j := by
      rintro _ hM rfl
      simpa [min_eq_left (hle j), max_eq_right (hle j)] using
        min_max_eigenvalues_diagonal_two (lam₀ j) (lam₁ j) hM
    obtain ⟨hmin, hmax⟩ := hgen _ (Q.isHermitian_singleQubitObs j) (hobs j)
    dsimp only [UniversalDigitalQuantumComputer.singleQubitEigenvalue]; rw [hmin, hmax]
  have heig : Q.eigenvalue = fun k : Fin (2 ^ n) =>
      ∏ j : Fin n, if binaryEquiv n k j = 0 then lam₀ j else lam₁ j := by
    ext k; simp [UniversalDigitalQuantumComputer.eigenvalue_def, hsingle]
  refine ⟨?_, heig ▸ hinj⟩
  rw [Q.obs_def, show Q.singleQubitObs = fun j => Matrix.diagonal ![(lam₀ j : ℂ), (lam₁ j : ℂ)]
    from funext hobs, qubitTensorMat_diagonal, heig]
  congr 1; ext k; rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  generalize binaryEquiv n k j = z; fin_cases z <;> simp

theorem UniversalDigitalQuantumComputer.IsComputationalNonDegenerate.obs_eq_diagonal {n : ℕ}
    {Q : UniversalDigitalQuantumComputer n} (hQ : Q.IsComputationalNonDegenerate) :
    Q.obs = Matrix.diagonal (fun k => (Q.eigenvalue k : ℂ)) := hQ.eq_diag_and_inj.1
theorem UniversalDigitalQuantumComputer.IsComputationalNonDegenerate.injective_eigenvalue {n : ℕ}
    {Q : UniversalDigitalQuantumComputer n} (hQ : Q.IsComputationalNonDegenerate) :
    Function.Injective Q.eigenvalue := hQ.eq_diag_and_inj.2

theorem UniversalDigitalQuantumComputer.IsComputationalNonDegenerate.spectralEvent_eq {n : ℕ}
    {Q : UniversalDigitalQuantumComputer n} (hQ : Q.IsComputationalNonDegenerate)
    (k : Fin (2 ^ n)) :
    spectralEvent Q.obs (Q.eigenvalue k) = ketBra (ketBasis n k) (ketBasis n k) := by
  rw [hQ.obs_eq_diagonal, ketBasis_def]
  exact spectralEvent_diagonal_of_injective hQ.injective_eigenvalue k

theorem UniversalDigitalQuantumComputer.IsComputationalNonDegenerate.quantumLaw_ketBra {n : ℕ}
    {Q : UniversalDigitalQuantumComputer n} (hQ : Q.IsComputationalNonDegenerate)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ n))) (k : Fin (2 ^ n)) :
    quantumLaw (ketBra ψ.ofLp ψ.ofLp) Q.obs (Q.eigenvalue k) = ‖ψ k‖ ^ 2 := by
  rw [hQ.obs_eq_diagonal]; exact quantumLaw_ketBra_diagonal_of_injective ψ hQ.injective_eigenvalue k

theorem UniversalDigitalQuantumComputer.IsComputationalNonDegenerate.quantumLaw_evolve {n : ℕ}
    {Q : UniversalDigitalQuantumComputer n} (hQ : Q.IsComputationalNonDegenerate)
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (k : Fin (2 ^ n)) :
    quantumLaw (Q.evolve U) Q.obs (Q.eigenvalue k) = ‖(U.1 *ᵥ ketBasis n 0) k‖ ^ 2 := by
  rw [Q.evolve_eq, stateEvolution_udqcInitialState]
  exact hQ.quantumLaw_ketBra (WithLp.toLp 2 (U.1 *ᵥ ketBasis n 0)) k

/-- Canonical computational-basis non-degenerate UDQC on `n` qubits with single-qubit observables
`diag(1, 2^{2^j})`, whose `k`-th product eigenvalue is `2^k`. -/
def canonicalUDQC (n : ℕ) : UniversalDigitalQuantumComputer n where
  singleQubitObs j := Matrix.diagonal ![1, ((2 ^ (2 ^ j.val) : ℕ) : ℂ)]
  isHermitian_singleQubitObs j := by
    convert isHermitian_diagonal_ofReal ![1, (2 ^ (2 ^ j.val) : ℝ)] using 2
    ext i; fin_cases i <;> simp

private lemma canonicalUDQC_prod_eq (n : ℕ) (k : Fin (2 ^ n)) :
    (∏ j : Fin n, if binaryEquiv n k j = 0 then (1 : ℝ) else ((2 ^ (2 ^ j.val) : ℕ) : ℝ)) =
      (2 : ℝ) ^ k.val := by
  have hterm : ∀ j : Fin n,
      (if binaryEquiv n k j = 0 then (1 : ℝ) else ((2 ^ (2 ^ j.val) : ℕ) : ℝ)) =
        (2 : ℝ) ^ ((binaryEquiv n k j).val * 2 ^ j.val) := fun j => by
    generalize binaryEquiv n k j = z; fin_cases z <;> simp
  simp_rw [hterm]; rw [Finset.prod_pow_eq_pow_sum]; congr 1
  have hsymm := congrArg Fin.val (Equiv.symm_apply_apply (binaryEquiv n) k)
  rwa [binaryEquiv_symm_apply] at hsymm

/-- `canonicalUDQC n` is computational-basis non-degenerate for every `n : ℕ`. -/
theorem isComputationalNonDegenerate_canonicalUDQC (n : ℕ) :
    (canonicalUDQC n).IsComputationalNonDegenerate := by
  refine ⟨fun _ => 1, fun j => ((2 ^ (2 ^ j.val) : ℕ) : ℝ),
    fun _ => by dsimp only; exact_mod_cast Nat.one_le_two_pow,
    fun _ => by simp [canonicalUDQC], ?_⟩
  intro k₁ k₂ hk; dsimp only at hk; rw [canonicalUDQC_prod_eq, canonicalUDQC_prod_eq] at hk
  exact Fin.ext ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hk)

@[simp] theorem canonicalUDQC_eigenvalue (n : ℕ) (k : Fin (2 ^ n)) :
    (canonicalUDQC n).eigenvalue k = (2 : ℝ) ^ k.val := by
  have hsingle : ∀ (j : Fin n) (z : Fin 2),
      (canonicalUDQC n).singleQubitEigenvalue j z =
        if z = 0 then (1 : ℝ) else ((2 ^ (2 ^ j.val) : ℕ) : ℝ) := fun j z => by
    have hle : (1 : ℝ) ≤ ((2 ^ (2 ^ j.val) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hmm := min_max_eigenvalues_diagonal_two 1 ((2 ^ (2 ^ j.val) : ℕ) : ℝ)
      (by simpa [canonicalUDQC] using (canonicalUDQC n).isHermitian_singleQubitObs j)
    dsimp only [UniversalDigitalQuantumComputer.singleQubitEigenvalue, canonicalUDQC] at hmm ⊢
    rw [hmm.1, hmm.2, min_eq_left hle, max_eq_right hle]
  simp_rw [UniversalDigitalQuantumComputer.eigenvalue_def, hsingle]
  exact canonicalUDQC_prod_eq n k

theorem canonicalUDQC_spectralEvent (n : ℕ) (k : Fin (2 ^ n)) :
    spectralEvent (canonicalUDQC n).obs ((2 : ℝ) ^ k.val) =
      ketBra (ketBasis n k) (ketBasis n k) := by
  rw [← canonicalUDQC_eigenvalue n k]
  exact (isComputationalNonDegenerate_canonicalUDQC n).spectralEvent_eq k

theorem canonicalUDQC_quantumLaw_evolve (n : ℕ) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (k : Fin (2 ^ n)) :
    quantumLaw ((canonicalUDQC n).evolve U) (canonicalUDQC n).obs ((2 : ℝ) ^ k.val) =
      ‖(U.1 *ᵥ ketBasis n 0) k‖ ^ 2 := by
  rw [← canonicalUDQC_eigenvalue n k]
  exact (isComputationalNonDegenerate_canonicalUDQC n).quantumLaw_evolve U k

/-- Under `U = 1`, `Q.evolve 1 = udqcInitialState n` and for any computational-basis
non-degenerate UDQC, `ℙ_{ρ₀}(A = lam_{b_n(k)}) = δ_{0, k}`. -/
theorem example1_udqc_identity_law {n : ℕ} {Q : UniversalDigitalQuantumComputer n}
    (hQ : Q.IsComputationalNonDegenerate) (k : Fin (2 ^ n)) :
    Q.evolve 1 = udqcInitialState n ∧
      quantumLaw (Q.evolve 1) Q.obs (Q.eigenvalue k) = if k = 0 then 1 else 0 := by
  refine ⟨by simp, ?_⟩
  rw [hQ.quantumLaw_evolve, Submonoid.coe_one, Matrix.one_mulVec, ketBasis_apply]
  by_cases hk : k = 0 <;> simp [hk]

/-- Counterexample on `n = 1` when `singleQubitObs 0 = X diag(1, 2) Xᴴ = diag(2, 1)`:
`quantumLaw (Q.evolve 1) Q.obs (Q.eigenvalue 0) = 0 ≠ 1`. -/
theorem example1_rotated_obs_counterexample :
    ∃ Q : UniversalDigitalQuantumComputer 1,
      Q.singleQubitObs 0 = pauliXUnitary.1 * Matrix.diagonal ![(1 : ℂ), 2] * pauliXUnitary.1ᴴ ∧
        quantumLaw (Q.evolve 1) Q.obs (Q.eigenvalue 0) = 0 ∧
        quantumLaw (Q.evolve 1) Q.obs (Q.eigenvalue 0) ≠ 1 := by
  have hH21 : (Matrix.diagonal ![(2 : ℂ), 1]).IsHermitian := by
    convert isHermitian_diagonal_ofReal ![2, 1] using 2; ext i; fin_cases i <;> simp
  let Q : UniversalDigitalQuantumComputer 1 :=
    ⟨fun _ => Matrix.diagonal ![(2 : ℂ), 1], fun _ => hH21⟩
  have heig0 : Q.eigenvalue 0 = 1 := by
    have hmm := (min_max_eigenvalues_diagonal_two 2 1 (by simpa using hH21)).1
    rw [UniversalDigitalQuantumComputer.eigenvalue_def, Fin.prod_univ_one, binaryEquiv_zero,
      Pi.zero_apply, UniversalDigitalQuantumComputer.singleQubitEigenvalue]
    simpa [Q] using hmm
  have hb1 : ∀ k : Fin (2 ^ 1), binaryEquiv 1 k 0 = k := fun k =>
    Fin.ext (by rw [binaryEquiv_apply]; simp; omega)
  have hQobs : Q.obs = Matrix.diagonal (fun i : Fin 2 => (![(2 : ℝ), 1] i : ℂ)) := by
    rw [UniversalDigitalQuantumComputer.obs_def]
    ext i j; simp only [qubitTensorMat_apply, Fin.prod_univ_one, hb1, Q, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hinj21 : Function.Injective ![(2 : ℝ), 1] := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hlaw0 : quantumLaw (Q.evolve 1) Q.obs (Q.eigenvalue 0) = 0 := by
    rw [Q.evolve_eq, stateEvolution_one, udqcInitialState_def, heig0, hQobs,
      show (1 : ℝ) = ![(2 : ℝ), 1] 1 from rfl]
    simpa using quantumLaw_ketBra_diagonal_of_injective (WithLp.toLp 2 (ketBasis 1 0)) hinj21 1
  exact ⟨Q, (pauliX_conj_diagonal 1 2).symm, hlaw0, by rw [hlaw0]; exact zero_ne_one⟩

/-- Uniform superposition `(1 / √3) (|b_3(1)⟩ + |b_3(2)⟩ + |b_3(4)⟩) ∈ ℍ_8` over powers of two. -/
noncomputable def powersOfTwoStateVec : EuclideanSpace ℂ (Fin 8) :=
  WithLp.toLp 2 (((Real.sqrt 3 : ℂ)⁻¹) • (ketBasis 3 1 + ketBasis 3 2 + ketBasis 3 4))
theorem powersOfTwoStateVec_ofLp :
    powersOfTwoStateVec.ofLp =
      ((Real.sqrt 3 : ℂ)⁻¹) • (ketBasis 3 1 + ketBasis 3 2 + ketBasis 3 4) := by rfl
@[simp] theorem powersOfTwoStateVec_apply (k : Fin 8) :
    powersOfTwoStateVec k =
      if k ∈ ({1, 2, 4} : Finset (Fin 8)) then (Real.sqrt 3 : ℂ)⁻¹ else 0 := by
  rw [powersOfTwoStateVec_ofLp]; fin_cases k <;> simp

/-- Bit-string representation `|b_3(1)⟩ = |100⟩`, `|b_3(2)⟩ = |010⟩`, `|b_3(4)⟩ = |001⟩`. -/
theorem powersOfTwo_ketBasis_eq_ketBits :
    ketBasis 3 1 = ketBits ![1, 0, 0] ∧ ketBasis 3 2 = ketBits ![0, 1, 0] ∧
      ketBasis 3 4 = ketBits ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [ketBits_def]; congr 1; apply Fin.ext
     rw [eq_comm, binaryEquiv_symm_apply]; simp [Fin.sum_univ_three])

@[simp] theorem norm_powersOfTwoStateVec : ‖powersOfTwoStateVec‖ = 1 := by
  have hsq : ‖powersOfTwoStateVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hval : ∀ k : Fin 8, ‖powersOfTwoStateVec k‖ ^ 2 =
        if k ∈ ({1, 2, 4} : Finset (Fin 8)) then (1 / 3 : ℝ) else 0 := fun k => by
      rw [powersOfTwoStateVec_apply]; split_ifs
      · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3), inv_pow,
          Real.sq_sqrt (by norm_num), one_div]
      · simp
    simp_rw [hval, Fin.sum_univ_eight]; norm_num
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg powersOfTwoStateVec])

/-- Measurement law of `powersOfTwoStateVec` on any computational-basis non-degenerate 3-qubit
UDQC: `ℙ_ρ(A = lam_{b_3(k)}) = 1 / 3` for `k ∈ {1, 2, 4}` and `0` otherwise. -/
theorem example2_powersOfTwo_quantumLaw {Q : UniversalDigitalQuantumComputer 3}
    (hQ : Q.IsComputationalNonDegenerate) (k : Fin 8) :
    ketBra powersOfTwoStateVec.ofLp powersOfTwoStateVec.ofLp ∈ densityMatrixOfRank 8 1 ∧
      quantumLaw (ketBra powersOfTwoStateVec.ofLp powersOfTwoStateVec.ofLp)
          Q.obs (Q.eigenvalue k) =
        if k ∈ ({1, 2, 4} : Finset (Fin 8)) then (1 / 3 : ℝ) else 0 := by
  refine ⟨(pure_state_iff _).mpr ⟨powersOfTwoStateVec, norm_powersOfTwoStateVec, rfl⟩, ?_⟩
  rw [hQ.quantumLaw_ketBra, powersOfTwoStateVec_apply]; split_ifs
  · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3), inv_pow,
      Real.sq_sqrt (by norm_num), one_div]
  · simp

/-! ### 5. Wire embeddings $w_j^{(n)}$ and the wire dictionary $\mathcal{W}_{2^n}$ -/

/-- Wire unitary embedding `w_j^{(n)} : U(2) → U(2^n)` acting as `U` on qubit `j` and `I_2`
elsewhere. -/
def wireEmbedding (n : ℕ) (j : Fin n) : UnitaryEmbedding 2 (2 ^ n) where
  toMonoidHom :=
    { toFun := fun U => qubitTensorUnitary (Function.update 1 j U)
      map_one' := by
        rw [show Function.update (1 : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) j 1 = 1 by
          ext i; by_cases h : i = j <;> simp [h], qubitTensorUnitary_one]
      map_mul' := fun U V => by
        rw [← qubitTensorUnitary_mul]; congr 1; ext i; by_cases h : i = j <;> simp [h] }
  injective' U V h := by
    apply Subtype.ext; ext a b
    let k_of (x : Fin 2) : Fin (2 ^ n) := (binaryEquiv n).symm (Function.update 0 j x)
    have hentry : ∀ (W : Matrix.unitaryGroup (Fin 2) ℂ),
        (qubitTensorUnitary (Function.update 1 j W)).1 (k_of a) (k_of b) = W.1 a b := fun W => by
      simp only [coe_qubitTensorUnitary, qubitTensorMat_apply, k_of, Equiv.apply_symm_apply]
      rw [Finset.prod_eq_single j (fun i _ hij => by simp [hij]) (by simp)]; simp
    simpa [hentry] using congrFun (congrFun (congrArg Subtype.val h) (k_of a)) (k_of b)
@[simp] theorem wireEmbedding_apply {n : ℕ} (j : Fin n) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    wireEmbedding n j U = qubitTensorUnitary (Function.update 1 j U) := by rfl

/-- Action of a single-wire gate `w_j^{(n)}(U)` on `udqcInitialState n`. -/
theorem stateEvolution_wireEmbedding_udqcInitialState {n : ℕ} (j : Fin n)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    stateEvolution (wireEmbedding n j U) (udqcInitialState n) =
      qubitTensorMat (Function.update (fun _ : Fin n => ketBra (ketBit 0) (ketBit 0)) j
        (stateEvolution U (ketBra (ketBit 0) (ketBit 0)))) := by
  rw [stateEvolution_def, udqcInitialState_eq_qubitTensorMat, wireEmbedding_apply,
    coe_qubitTensorUnitary, qubitTensorMat_conjTranspose, ← qubitTensorMat_mul,
    ← qubitTensorMat_mul]
  congr 1; ext i; by_cases hij : i = j <;> simp [hij, stateEvolution_def]

/-- The wire dictionary `𝒲_{2^n} = {w_j^{(n)}(V) : V ∈ U(2), j ∈ Fin n} ⊆ U(2^n)`. -/
def wireDictionary (n : ℕ) : Set (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :=
  {W | ∃ (j : Fin n) (V : Matrix.unitaryGroup (Fin 2) ℂ), wireEmbedding n j V = W}
theorem wireDictionary_def (n : ℕ) : wireDictionary n =
    {W | ∃ (j : Fin n) (V : Matrix.unitaryGroup (Fin 2) ℂ), wireEmbedding n j V = W} := by rfl
@[simp] theorem mem_wireDictionary_iff {n : ℕ} {W : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ} :
    W ∈ wireDictionary n ↔
      ∃ (j : Fin n) (V : Matrix.unitaryGroup (Fin 2) ℂ), wireEmbedding n j V = W := by
  exact Iff.rfl

/-- Every wire gate is an elementary quantum gate: `𝒲_{2^n} ⊆ QG(2^n)`. -/
theorem wireDictionary_subset_elementaryQuantumGates (n : ℕ) :
    wireDictionary n ⊆ elementaryQuantumGates (2 ^ n) := by
  rintro W ⟨j, V, rfl⟩; exact mem_elementaryQuantumGates_iff.2 ⟨V, wireEmbedding n j, rfl⟩

/-- For `1 ≤ n`, `wireDictionary n` forms a quantum dictionary in `U(2^n)`. -/
theorem isQuantumDictionary_wireDictionary {n : ℕ} (hn : 1 ≤ n) :
    IsQuantumDictionary (wireDictionary n) := by
  rw [isQuantumDictionary_iff]
  refine ⟨⟨wireEmbedding n ⟨0, hn⟩ 1, ⟨0, hn⟩, 1, rfl⟩, ?_⟩
  ext W; simp only [Set.mem_image, mem_wireDictionary_iff]
  exact ⟨fun ⟨_, ⟨j, V, rfl⟩, h⟩ => ⟨j, star V, h ▸ (wireEmbedding n j).map_star V⟩,
    fun ⟨j, V, h⟩ => ⟨wireEmbedding n j (star V), ⟨j, star V, rfl⟩,
      by rw [(wireEmbedding n j).map_star, star_star, h]⟩⟩

private lemma pi_list_prod_apply {α M : Type*} [Monoid M] (L : List (α → M)) (a : α) :
    L.prod a = (L.map fun f => f a).prod := by
  induction L with | nil => rfl | cons _ _ ih => simp [List.prod_cons, ih]

private lemma list_prod_single_one {m : ℕ} (i : Fin m) (f : Fin m → Matrix.unitaryGroup (Fin 2) ℂ)
    (hf : ∀ j, j ≠ i → f j = 1) (ks : List (Fin m)) (hmem : i ∈ ks) (hnodup : ks.Nodup) :
    (ks.map f).prod = f i := by
  induction ks with
  | nil => simp at hmem
  | cons k ks ih =>
    rw [List.nodup_cons] at hnodup; rw [List.mem_cons] at hmem; rw [List.map_cons, List.prod_cons]
    rcases hmem with rfl | hmem'
    · rw [List.prod_eq_one (by simpa using fun x hx => hf x (fun h => hnodup.1 (h ▸ hx))), mul_one]
    · rw [hf k (fun h => hnodup.1 (h ▸ hmem')), one_mul, ih hmem' hnodup.2]

/-- The subgroup generated by `wireDictionary n` equals `U(2)^{⊗ n} = range qubitTensorUnitary`. -/
theorem closure_wireDictionary_eq_range_qubitTensorUnitary (n : ℕ) :
    (Subgroup.closure (wireDictionary n) : Set (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)) =
      Set.range (qubitTensorUnitary (n := n)) := by
  ext W; simp only [SetLike.mem_coe, Set.mem_range]
  refine ⟨fun hW => ?_, ?_⟩
  · induction hW using Subgroup.closure_induction with
    | mem x hx => rcases mem_wireDictionary_iff.1 hx with ⟨j, V, rfl⟩; exact ⟨_, rfl⟩
    | one => exact ⟨1, qubitTensorUnitary_one n⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨U₁, rfl⟩; rcases ih₂ with ⟨U₂, rfl⟩
      exact ⟨U₁ * U₂, qubitTensorUnitary_mul U₁ U₂⟩
    | inv _ _ ih => rcases ih with ⟨U, rfl⟩; exact ⟨star U, (qubitTensorUnitary_star U).symm⟩
  · rintro ⟨U, rfl⟩
    have hprod_U : ((List.finRange n).map fun j =>
        Function.update (1 : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) j (U j)).prod = U := by
      ext i : 1; rw [pi_list_prod_apply, List.map_map]
      simpa [Function.comp_def] using list_prod_single_one i
        (fun j => Function.update (1 : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) j (U j) i)
        (fun j hji => by simp [hji.symm]) (List.finRange n)
        (List.mem_finRange i) (List.nodup_finRange n)
    have hmap : ∀ L : List (Fin n → Matrix.unitaryGroup (Fin 2) ℂ),
        qubitTensorUnitary L.prod = (L.map qubitTensorUnitary).prod := fun L => by
      induction L with
      | nil => exact qubitTensorUnitary_one n
      | cons _ _ ih => rw [List.prod_cons, qubitTensorUnitary_mul, ih, List.map_cons,
          List.prod_cons]
    rw [← hprod_U, hmap, List.map_map]
    refine Subgroup.list_prod_mem _ fun g hg => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hg
    exact Subgroup.subset_closure (mem_wireDictionary_iff.2 ⟨j, U j, rfl⟩)

/-- `U(2)^{⊗ n}` is contained in the subgroup generated by `elementaryQuantumGates (2 ^ n)`. -/
theorem range_qubitTensorUnitary_le_closure_elementaryQuantumGates (n : ℕ) :
    Set.range (qubitTensorUnitary (n := n)) ⊆
      (Subgroup.closure (elementaryQuantumGates (2 ^ n)) :
        Set (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)) := by
  rw [← closure_wireDictionary_eq_range_qubitTensorUnitary]
  exact Subgroup.closure_mono (wireDictionary_subset_elementaryQuantumGates n)

/-- For `2 ≤ n`, `wireDictionary n` is not a universal dictionary in `U(2^n)`. -/
theorem not_isUniversalDictionary_wireDictionary {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsUniversalDictionary (wireDictionary n) := by
  rw [isUniversalDictionary_iff]; rintro ⟨_, htop⟩
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  let z₀ : Fin n → Fin 2 := 0; let z₁ : Fin n → Fin 2 := Function.update 0 i₀ 1
  let z₂ : Fin n → Fin 2 := Function.update 0 i₁ 1
  let z₃ : Fin n → Fin 2 := Function.update (Function.update 0 i₀ 1) i₁ 1
  let k₀ := (binaryEquiv n).symm z₀; let k₁ := (binaryEquiv n).symm z₁
  let k₂ := (binaryEquiv n).symm z₂; let k₃ := (binaryEquiv n).symm z₃
  have hne_of : ∀ {u w : Fin n → Fin 2} (p : Fin n), u p ≠ w p →
      (binaryEquiv n).symm u ≠ (binaryEquiv n).symm w := fun p h eq =>
    h (congrFun ((binaryEquiv n).symm.injective eq) p)
  have hk₁₃ : k₁ ≠ k₃ := hne_of i₁ (by simp [z₁, z₃, hi₀₁.symm])
  have hk₀₁ : k₀ ≠ k₁ := hne_of i₀ (by simp [z₀, z₁])
  have hk₀₃ : k₀ ≠ k₃ := hne_of i₁ (by simp [z₀, z₃])
  have hk₂₁ : k₂ ≠ k₁ := hne_of i₀ (by simp [z₂, z₁, hi₀₁])
  have hk₂₃ : k₂ ≠ k₃ := hne_of i₀ (by simp [z₂, z₃, hi₀₁])
  let ψ : Fin n → Fin 2 → ℂ := Function.update (fun _ => ketBit 0) i₀ (fun _ => 1)
  let v : Fin (2 ^ n) → ℂ := qubitTensorVec ψ
  have hv₀ : v k₀ = 1 := by
    simp only [v, qubitTensorVec_apply, k₀, Equiv.apply_symm_apply]
    exact Finset.prod_eq_one fun j _ => by by_cases hj : j = i₀ <;> simp [ψ, z₀, hj]
  have hv₁ : v k₁ = 1 := by
    simp only [v, qubitTensorVec_apply, k₁, Equiv.apply_symm_apply]
    exact Finset.prod_eq_one fun j _ => by by_cases hj : j = i₀ <;> simp [ψ, z₁, hj]
  have hv₂ : v k₂ = 0 := by
    simp only [v, qubitTensorVec_apply, k₂, Equiv.apply_symm_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i₁) (by simp [ψ, z₂, hi₀₁.symm])
  have hsep : ∀ U : Fin n → Matrix.unitaryGroup (Fin 2) ℂ,
      ((qubitTensorUnitary U).1 *ᵥ v) k₀ * ((qubitTensorUnitary U).1 *ᵥ v) k₃ =
        ((qubitTensorUnitary U).1 *ᵥ v) k₁ * ((qubitTensorUnitary U).1 *ᵥ v) k₂ := fun U => by
    simp only [coe_qubitTensorUnitary, v, qubitTensorMat_mulVec_qubitTensorVec,
      qubitTensorVec_apply, k₀, k₁, k₂, k₃, Equiv.apply_symm_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj0 : j = i₀
    · subst hj0; simp [z₀, z₁, z₂, z₃, hi₀₁, mul_comm]
    · by_cases hj1 : j = i₁
      · subst hj1; simp [z₀, z₁, z₂, z₃, hi₀₁.symm]
      · simp [z₀, z₁, z₂, z₃, hj0, hj1]
  let G : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
    if hlt : k₁ < k₃ then twoLevelEmbedding (2 ^ n) k₁ k₃ hlt pauliXUnitary
    else twoLevelEmbedding (2 ^ n) k₃ k₁ (lt_of_le_of_ne (le_of_not_gt hlt) hk₁₃.symm)
      pauliXUnitary
  obtain ⟨U, hU⟩ : G ∈ Set.range (qubitTensorUnitary (n := n)) := by
    rw [← closure_wireDictionary_eq_range_qubitTensorUnitary, htop]; trivial
  have hw := hsep U; rw [hU] at hw
  have hGw₀ : (G.1 *ᵥ v) k₀ = 1 := by
    dsimp only [G]; split_ifs with hlt
    exacts [(twoLevelEmbedding_mulVec_of_ne hlt _ _ hk₀₁ hk₀₃).trans hv₀,
      (twoLevelEmbedding_mulVec_of_ne _ _ _ hk₀₃ hk₀₁).trans hv₀]
  have hGw₂ : (G.1 *ᵥ v) k₂ = 0 := by
    dsimp only [G]; split_ifs with hlt
    exacts [(twoLevelEmbedding_mulVec_of_ne hlt _ _ hk₂₁ hk₂₃).trans hv₂,
      (twoLevelEmbedding_mulVec_of_ne _ _ _ hk₂₃ hk₂₁).trans hv₂]
  have hGw₃ : (G.1 *ᵥ v) k₃ = 1 := by
    dsimp only [G]; split_ifs with hlt
    · rw [twoLevelEmbedding_mulVec_snd hlt]; simp [hv₁]
    · rw [twoLevelEmbedding_mulVec_fst]; simp [hv₁]
  rw [hGw₀, hGw₂, hGw₃, mul_one, mul_zero] at hw
  exact one_ne_zero hw

end Papers.arxiv_2503_13388
