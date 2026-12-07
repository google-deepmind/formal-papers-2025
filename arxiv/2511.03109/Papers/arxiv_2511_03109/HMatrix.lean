module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Khan, Chao Chen, Vishwas Rao,
   Arvind K. Saibaba, "Parametric Hierarchical Matrix Approximations to Kernel Matrices",
   arXiv:2511.03109v2, https://arxiv.org/abs/2511.03109. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03109.ClusterBasis
public import Papers.arxiv_2511_03109.BlockClusterTree
public import PaperLib.NumericalAnalysis.LinearAlgebra.HierarchicalMatrix

/-!
# Standard $\mathcal{H}$-Matrices, $\mathcal{H}^2$-Matrices, Coupling Matrices, and Fast MVM

Formalization of Sections 3.5–3.6 and Algorithms `alg:matrix_vector_mult_H`,
`alg:matrix_vector_mult_H2`, `alg:forward`, and `alg:backward` of `arXiv:2511.03109v2`
(*Parametric Hierarchical Matrix Approximations to Kernel Matrices*) under standard Lean axioms:

1. **$\mathcal{H}$-matrix rank condition and block assembly**: `IsHMatrixOfRank`, `prolongMat`,
   `scatterBlockVec`, and `blockAssemble` with `submatrixBlock_blockAssemble`,
   `blockAssemble_mulVec`, and `blockAssemble_submatrixBlock_eq`.
2. **Standard $\mathcal{H}$-matrices (`alg:matrix_vector_mult_H`)**: `HMatrixFactors`,
   `hMatrixMVM`, `hMatrixMVM_eq_mulVec`, and `blockAssemble_hMatrix_isHMatrixOfRank`.
3. **Standard $\mathcal{H}^2$ coupling matrices**: `couplingTensor`, `couplingMat`, and
   `varphiInterp_eq_clusterBasis_mul_couplingMat`.
4. **$\mathcal{H}^2$-matrix MVM (`alg:forward`, `alg:backward`, `alg:matrix_vector_mult_H2`)**:
   `fastForward`, `fastBackward`, `fastForward_eq_clusterBasis_transpose_mulVec`,
   `fastBackward_eq_sum`, `h2MatrixMVMWith`, `h2MatrixMVM`, and `h2MatrixMVM_eq_mulVec`.
5. **Bridge to `Matrix.h2OneLevelMatrix` and `Matrix.H2Mat`**: `h2OneLevelMatrix_eq_blockAssemble`,
   `h2MatTree`, `h2MatTree_toMatrix_eq_blockAssemble`, and
   `h2MatTree_downwardSweep_eq_h2MatrixMVMWith`.

## Main declarations

* `Papers.arxiv_2511_03109.IsHMatrixOfRank`, `Papers.arxiv_2511_03109.prolongMat`,
  `Papers.arxiv_2511_03109.scatterBlockVec`, `Papers.arxiv_2511_03109.blockAssemble`,
  `Papers.arxiv_2511_03109.submatrixBlock_blockAssemble`,
  `Papers.arxiv_2511_03109.blockAssemble_mulVec`,
  `Papers.arxiv_2511_03109.blockAssemble_submatrixBlock_eq`.
* `Papers.arxiv_2511_03109.HMatrixFactors`, `Papers.arxiv_2511_03109.hMatrixMVM`,
  `Papers.arxiv_2511_03109.hMatrixMVM_eq_mulVec`,
  `Papers.arxiv_2511_03109.blockAssemble_hMatrix_isHMatrixOfRank`.
* `Papers.arxiv_2511_03109.couplingTensor`, `Papers.arxiv_2511_03109.couplingMat`,
  `Papers.arxiv_2511_03109.varphiInterp_eq_clusterBasis_mul_couplingMat`.
* `Papers.arxiv_2511_03109.fastForward`, `Papers.arxiv_2511_03109.fastBackward`,
  `Papers.arxiv_2511_03109.fastForward_eq_clusterBasis_transpose_mulVec`,
  `Papers.arxiv_2511_03109.fastBackward_eq_sum`,
  `Papers.arxiv_2511_03109.h2MatrixMVMWith`, `Papers.arxiv_2511_03109.h2MatrixMVM`,
  `Papers.arxiv_2511_03109.h2MatrixMVM_eq_mulVec`,
  `Papers.arxiv_2511_03109.blockAssemble_h2_isHMatrixOfRank`.
* `Papers.arxiv_2511_03109.h2OneLevelMatrix_eq_blockAssemble`,
  `Papers.arxiv_2511_03109.h2MatTree`,
  `Papers.arxiv_2511_03109.h2MatTree_toMatrix_eq_blockAssemble`,
  `Papers.arxiv_2511_03109.h2MatTree_downwardSweep_eq_h2MatrixMVMWith`.

## Source correspondence

Corresponds to `main_draft.tex` (`arXiv:2511.03109v2`):
* Section 3.5 and Appendix:
  `IsHMatrixOfRank`, `HMatrixFactors`, `hMatrixMVM`, `hMatrixMVM_eq_mulVec`,
  `blockAssemble_hMatrix_isHMatrixOfRank`.
* Section 3.6.2: `couplingTensor`, `couplingMat`,
  `varphiInterp_eq_clusterBasis_mul_couplingMat`.
* Section 3.6.3 and Appendix: `fastForward`, `fastBackward`,
  `fastForward_eq_clusterBasis_transpose_mulVec`, `fastBackward_eq_sum`, `h2MatrixMVMWith`
  (accepting arbitrary near-field blocks $(\mathbf{A}(\bar{\boldsymbol{\theta}}))_{\sigma \times
  \tau}$ as in line 1602), `h2MatrixMVM` (instantiated on
  $\mathbf{K}(X_\sigma, X_\tau; \bar{\boldsymbol{\theta}})$ as in Section 3.6.3),
  `h2MatrixMVM_eq_mulVec`, `blockAssemble_h2_isHMatrixOfRank`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03109

open scoped Matrix

/-! ### 1. $\mathcal{H}$-Matrix Rank Definition and Block Scatter / Assembly Algebra -/

section BlockAssembly

/-- A matrix `K ∈ ℝ^{n × n}` is an $\mathcal{H}$-matrix of rank `r0` if every far-field block
`(K)_b` (`b ∈ farFieldBlocks B η`) has matrix rank at most `r0`. -/
def IsHMatrixOfRank {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : ClusterTree.Box d) (η : ℝ) (r0 : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  let T := ClusterTree.bisectClusterTree lmax X B
  ∀ b ∈ farFieldBlocks (lmax := lmax) B η,
    (submatrixBlock K (clusterIndexEmb T b.1) (clusterIndexEmb T b.2)).rank ≤ r0

/-- Definitional expansion of `IsHMatrixOfRank`. -/
theorem isHMatrixOfRank_def {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : ClusterTree.Box d) (η : ℝ) (r0 : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) :
    IsHMatrixOfRank lmax X B η r0 K =
      (∀ b ∈ farFieldBlocks (lmax := lmax) B η,
        (submatrixBlock K
          (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.1)
          (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.2)).rank ≤ r0) := by
  rfl

/-- Iff characterization of `IsHMatrixOfRank`. -/
theorem isHMatrixOfRank_iff {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : ClusterTree.Box d) (η : ℝ) (r0 : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) :
    IsHMatrixOfRank lmax X B η r0 K ↔
      ∀ b ∈ farFieldBlocks (lmax := lmax) B η,
        (submatrixBlock K
          (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.1)
          (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.2)).rank ≤ r0 := by
  exact Iff.rfl

/-- Prolongation / scatter matrix `prolongMat T σ ∈ ℝ^{n × n_σ}` embedding cluster indices
`T.indexSet σ` into `Fin n` (transpose of global-to-cluster restriction). -/
def prolongMat {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node) :
    Matrix (Fin n) (Fin (T.indexSet σ).card) ℝ :=
  Matrix.of fun i a ↦ if clusterIndexEmb T σ a = i then 1 else 0

/-- Definitional expansion of `prolongMat`. -/
theorem prolongMat_def {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node) :
    prolongMat T σ = Matrix.of fun i a ↦ if clusterIndexEmb T σ a = i then 1 else 0 := by rfl

/-- Entrywise evaluation of `prolongMat`. -/
@[simp, grind =]
theorem prolongMat_apply {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node) (i : Fin n) (a : Fin (T.indexSet σ).card) :
    prolongMat T σ i a = if clusterIndexEmb T σ a = i then 1 else 0 := by rfl

/-- Applying `(prolongMat T σ)ᵀ` to a global vector `v` recovers `vecRestrict T σ v`. -/
@[simp, grind =]
theorem prolongMat_transpose_mulVec {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node) (v : Fin n → ℝ) :
    (prolongMat T σ)ᵀ *ᵥ v = vecRestrict T σ v := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, prolongMat_apply,
    vecRestrict_apply]
  refine (Finset.sum_eq_single (clusterIndexEmb T σ a) ?_
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  · intro i _ hi
    simp [hi.symm]
  · simp

/-- `prolongMat T σ` has orthonormal columns: `(prolongMat T σ)ᵀ * prolongMat T σ = 1`. -/
@[simp, grind =]
theorem prolongMat_transpose_mul_self {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node) :
    (prolongMat T σ)ᵀ * prolongMat T σ = 1 := by
  ext a b
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single (clusterIndexEmb T σ a) ?_
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  · intro i _ hi
    simp [Matrix.transpose_apply, prolongMat_apply, hi.symm]
  · by_cases hab : a = b
    · subst hab
      simp [Matrix.transpose_apply, prolongMat_apply]
    · have hne : clusterIndexEmb T σ b ≠ clusterIndexEmb T σ a :=
        fun h ↦ hab ((clusterIndexEmb T σ).injective h).symm
      simp [Matrix.transpose_apply, prolongMat_apply, hab, hne]

/-- Child-to-parent prolongation factorization:
`prolongMat T σ * (rowSelectMat T σ σ')ᵀ = prolongMat T σ'` when `T.indexSet σ' ⊆ T.indexSet σ`.
-/
theorem prolongMat_mul_rowSelectMat_transpose {n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (T : ClusterTree.Tree (Fin n) Node) {σ σ' : Node}
    (hsub : T.indexSet σ' ⊆ T.indexSet σ) :
    prolongMat T σ * (rowSelectMat T σ σ')ᵀ = prolongMat T σ' := by
  ext i a
  rw [Matrix.mul_apply]
  obtain ⟨j₀, hj₀⟩ := exists_clusterIndexEmb_rowSelectMat_mul hsub a
  refine (Finset.sum_eq_single j₀ ?_ (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  · intro j _ hne
    have hne' : clusterIndexEmb T σ' a ≠ clusterIndexEmb T σ j := by
      rw [← hj₀]
      exact fun heq ↦ hne ((clusterIndexEmb T σ).injective heq).symm
    simp [Matrix.transpose_apply, rowSelectMat_apply, hne']
  · simp [Matrix.transpose_apply, rowSelectMat_apply, prolongMat_apply, hj₀]

/-- Summing child prolongations composed with row selection recovers the parent prolongation:
`∑ σ' ∈ T.children σ, prolongMat T σ' * rowSelectMat T σ σ' = prolongMat T σ`. -/
theorem sum_prolongMat_mul_rowSelectMat {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) {σ : Node} (hne : (T.children σ).Nonempty) :
    ∑ σ' ∈ T.children σ, prolongMat T σ' * rowSelectMat T σ σ' = prolongMat T σ := by
  have hterm : ∀ σ' ∈ T.children σ,
      prolongMat T σ' * rowSelectMat T σ σ' =
        prolongMat T σ * ((rowSelectMat T σ σ')ᵀ * rowSelectMat T σ σ') := by
    intro σ' hσ'
    rw [← prolongMat_mul_rowSelectMat_transpose T (T.indexSet_subset_of_mem_children hσ'),
      Matrix.mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Matrix.mul_sum, sum_rowSelectMat_transpose_mul_eq T hne,
    Matrix.mul_one]

/-- Scatter a cluster-local vector `w : Fin (T.indexSet σ).card → ℝ` into `Fin n → ℝ` via
`prolongMat T σ *ᵥ w`. -/
def scatterBlockVec {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node)
    (w : Fin (T.indexSet σ).card → ℝ) : Fin n → ℝ :=
  prolongMat T σ *ᵥ w

/-- Definitional expansion of `scatterBlockVec`. -/
theorem scatterBlockVec_def {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node)
    (w : Fin (T.indexSet σ).card → ℝ) :
    scatterBlockVec T σ w = prolongMat T σ *ᵥ w := by rfl

/-- Evaluating `scatterBlockVec T σ w` at `clusterIndexEmb T σ a` recovers `w a`. -/
@[simp, grind =]
theorem scatterBlockVec_clusterIndexEmb {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node)
    (w : Fin (T.indexSet σ).card → ℝ) (a : Fin (T.indexSet σ).card) :
    scatterBlockVec T σ w (clusterIndexEmb T σ a) = w a := by
  rw [scatterBlockVec_def, Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single a ?_ (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  · intro b _ hb
    have hne : clusterIndexEmb T σ b ≠ clusterIndexEmb T σ a :=
      fun heq ↦ hb ((clusterIndexEmb T σ).injective heq)
    simp [prolongMat_apply, hne]
  · simp [prolongMat_apply]

/-- Evaluating `scatterBlockVec T σ w` outside `T.indexSet σ` yields `0`. -/
theorem scatterBlockVec_of_notMem {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node) (w : Fin (T.indexSet σ).card → ℝ)
    {i : Fin n} (hi : i ∉ T.indexSet σ) :
    scatterBlockVec T σ w i = 0 := by
  rw [scatterBlockVec_def, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hne : clusterIndexEmb T σ a ≠ i := fun heq ↦ hi (heq ▸ clusterIndexEmb_mem T σ a)
  simp [prolongMat_apply, hne]

/-- Entrywise evaluation of `prolongMat T σ * M * (prolongMat T τ)ᵀ` at cluster indices
`(clusterIndexEmb T σ a, clusterIndexEmb T τ b)`. -/
@[simp, grind =]
theorem prolongMat_mul_mul_transpose_clusterIndexEmb {n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (T : ClusterTree.Tree (Fin n) Node) (σ τ : Node)
    (M : Matrix (Fin (T.indexSet σ).card) (Fin (T.indexSet τ).card) ℝ)
    (a : Fin (T.indexSet σ).card) (b : Fin (T.indexSet τ).card) :
    (prolongMat T σ * M * (prolongMat T τ)ᵀ)
      (clusterIndexEmb T σ a) (clusterIndexEmb T τ b) = M a b := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single b ?_ (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  · intro c _ hc
    have hne : clusterIndexEmb T τ c ≠ clusterIndexEmb T τ b :=
      fun heq ↦ hc ((clusterIndexEmb T τ).injective heq)
    simp [Matrix.transpose_apply, prolongMat_apply, hne]
  · simp only [Matrix.transpose_apply, prolongMat_apply, ↓reduceIte, mul_one, Matrix.mul_apply]
    refine (Finset.sum_eq_single a ?_ (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    · intro r _ hr
      have hne : clusterIndexEmb T σ r ≠ clusterIndexEmb T σ a :=
        fun heq ↦ hr ((clusterIndexEmb T σ).injective heq)
      simp [hne]
    · simp

/-- Entries of `prolongMat T σ * M * (prolongMat T τ)ᵀ` outside `T.indexSet σ ×ˢ T.indexSet τ`
vanish. -/
theorem prolongMat_mul_mul_transpose_of_notMem {n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (T : ClusterTree.Tree (Fin n) Node) (σ τ : Node)
    (M : Matrix (Fin (T.indexSet σ).card) (Fin (T.indexSet τ).card) ℝ)
    {i j : Fin n} (hij : (i, j) ∉ T.indexSet σ ×ˢ T.indexSet τ) :
    (prolongMat T σ * M * (prolongMat T τ)ᵀ) i j = 0 := by
  rw [Finset.mem_product, not_and_or] at hij
  rw [Matrix.mul_apply]
  rcases hij with hi | hj
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hzero : (prolongMat T σ * M) i b = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : clusterIndexEmb T σ a ≠ i := fun heq ↦ hi (heq ▸ clusterIndexEmb_mem T σ a)
      simp [prolongMat_apply, hne]
    simp [hzero]
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : clusterIndexEmb T τ b ≠ j := fun heq ↦ hj (heq ▸ clusterIndexEmb_mem T τ b)
    simp [Matrix.transpose_apply, prolongMat_apply, hne]

/-- Global `n × n` matrix assembled from block contributions `M b` over all leaves
`b ∈ blockLeaves (lmax := lmax) B η`. -/
noncomputable def blockAssemble {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : ClusterTree.Box d) (η : ℝ)
    (M : ∀ b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax,
      Matrix
        (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
        (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let T := ClusterTree.bisectClusterTree lmax X B
  ∑ b ∈ blockLeaves (lmax := lmax) B η,
    prolongMat T b.1 * M b * (prolongMat T b.2)ᵀ

/-- Definitional expansion of `blockAssemble`. -/
theorem blockAssemble_def {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : ClusterTree.Box d) (η : ℝ)
    (M : ∀ b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax,
      Matrix
        (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
        (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) ℝ) :
    blockAssemble lmax X B η M =
      ∑ b ∈ blockLeaves (lmax := lmax) B η,
        prolongMat (ClusterTree.bisectClusterTree lmax X B) b.1 * M b *
          (prolongMat (ClusterTree.bisectClusterTree lmax X B) b.2)ᵀ := by rfl

/-- Extracting the submatrix of `blockAssemble lmax X B η M` at any leaf block
`b ∈ blockLeaves (lmax := lmax) B η` recovers `M b` exactly. -/
theorem submatrixBlock_blockAssemble {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (M : ∀ b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax,
      Matrix
        (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
        (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) ℝ)
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb : b ∈ blockLeaves (lmax := lmax) B η) :
    submatrixBlock (blockAssemble lmax X B η M)
      (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.1)
      (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.2) = M b := by
  let T := ClusterTree.bisectClusterTree lmax X B
  ext r c
  rw [submatrixBlock_apply, blockAssemble_def, Matrix.sum_apply]
  refine (Finset.sum_eq_single b ?_ (fun h ↦ absurd hb h)).trans ?_
  · intro b' hb' hne
    have hdisj := disjoint_blockLeaves_indexSet X B η hb hb' hne.symm
    have hmem : (clusterIndexEmb T b.1 r, clusterIndexEmb T b.2 c) ∈
        T.indexSet b.1 ×ˢ T.indexSet b.2 :=
      Finset.mem_product.mpr ⟨clusterIndexEmb_mem T b.1 r, clusterIndexEmb_mem T b.2 c⟩
    exact prolongMat_mul_mul_transpose_of_notMem T b'.1 b'.2 (M b')
      (Finset.disjoint_left.mp hdisj hmem)
  · exact prolongMat_mul_mul_transpose_clusterIndexEmb T b.1 b.2 (M b) r c

/-- Matrix-vector action of `blockAssemble lmax X B η M` equals the sum of scattered local
block-vector products over all leaf blocks. -/
theorem blockAssemble_mulVec {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : ClusterTree.Box d) (η : ℝ)
    (M : ∀ b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax,
      Matrix
        (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
        (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) ℝ)
    (x : Fin n → ℝ) :
    blockAssemble lmax X B η M *ᵥ x =
      ∑ b ∈ blockLeaves (lmax := lmax) B η,
        scatterBlockVec (ClusterTree.bisectClusterTree lmax X B) b.1
          (M b *ᵥ vecRestrict (ClusterTree.bisectClusterTree lmax X B) b.2 x) := by
  rw [blockAssemble_def, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, prolongMat_transpose_mulVec,
    scatterBlockVec_def]

/-- Decomposition of `blockAssemble` into far-field and near-field leaf contributions. -/
theorem blockAssemble_eq_far_add_near {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (M : ∀ b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax,
      Matrix
        (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
        (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) ℝ) :
    blockAssemble lmax X B η M =
      (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
        prolongMat (ClusterTree.bisectClusterTree lmax X B) b.1 * M b *
          (prolongMat (ClusterTree.bisectClusterTree lmax X B) b.2)ᵀ) +
      (∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
        prolongMat (ClusterTree.bisectClusterTree lmax X B) b.1 * M b *
          (prolongMat (ClusterTree.bisectClusterTree lmax X B) b.2)ᵀ) := by
  rw [blockAssemble_def, blockLeaves_eq_union,
    Finset.sum_union (disjoint_farField_nearField B η)]

/-- Completeness of `blockAssemble`: when all points lie in `B.toSet`, assembling the
submatrix blocks of any matrix `K` recovers `K` itself. -/
theorem blockAssemble_submatrixBlock_eq {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (hX : ∀ i : Fin n, X i ∈ B.toSet) (K : Matrix (Fin n) (Fin n) ℝ) :
    blockAssemble lmax X B η (fun b ↦
      submatrixBlock K
        (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.1)
        (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.2)) = K := by
  let T := ClusterTree.bisectClusterTree lmax X B
  ext i j
  rw [blockAssemble_def, Matrix.sum_apply]
  obtain ⟨b₀, ⟨hb₀, hi₀, hj₀⟩, hb₀_uniq⟩ :=
    existsUnique_blockLeaf_mem_indexSet (lmax := lmax) X B η (hX i) (hX j)
  obtain ⟨r, hr⟩ := (mem_indexSet_iff_exists_clusterIndexEmb T b₀.1).mp hi₀
  obtain ⟨c, hc⟩ := (mem_indexSet_iff_exists_clusterIndexEmb T b₀.2).mp hj₀
  refine (Finset.sum_eq_single b₀ ?_ (fun h ↦ absurd hb₀ h)).trans ?_
  · intro b' hb' hne
    have hnot : (i, j) ∉ T.indexSet b'.1 ×ˢ T.indexSet b'.2 := by
      intro hmem
      rw [Finset.mem_product] at hmem
      exact hne (hb₀_uniq b' ⟨hb', hmem.1, hmem.2⟩)
    exact prolongMat_mul_mul_transpose_of_notMem T b'.1 b'.2 _ hnot
  · rw [← hr, ← hc, prolongMat_mul_mul_transpose_clusterIndexEmb, submatrixBlock_apply, hr, hc]

/-- Entrywise evaluation of a cluster submatrix of `kernelMatrix X κ θ`. -/
@[grind =]
theorem submatrixBlock_kernelMatrix_apply {d dθ n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (T : ClusterTree.Tree (Fin n) Node) (σ τ : Node)
    (i : Fin (T.indexSet σ).card) (j : Fin (T.indexSet τ).card) :
    submatrixBlock (kernelMatrix X κ θ) (clusterIndexEmb T σ) (clusterIndexEmb T τ) i j =
      κ (clusterPoints X T σ i) (clusterPoints X T τ j) θ := by
  rw [submatrixBlock_apply, kernelMatrix_apply, clusterPoints_apply, clusterPoints_apply]

end BlockAssembly

/-! ### 2. Standard $\mathcal{H}$-Matrices and `alg:matrix_vector_mult_H` -/

section HMatrix

/-- Factor storage for a standard $\mathcal{H}$-matrix (`main_draft.tex`, Section 3.5):
far-field blocks `b = (σ, τ)` are represented as `V_b * Y_bᵀ` with inner rank `farRank b`,
and near-field blocks are stored as dense matrices `D_b`. -/
structure HMatrixFactors {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : ClusterTree.Box d) where
  /-- Inner rank `r_b` for each far-field block `b = (σ, τ)`. -/
  farRank : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax → ℕ
  /-- Left low-rank factor `V_b ∈ ℝ^{n_σ × r_b}`. -/
  V : (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) →
    Matrix (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
      (Fin (farRank b)) ℝ
  /-- Right low-rank factor `Y_b ∈ ℝ^{n_τ × r_b}` (applied via transpose `Y_bᵀ`). -/
  Y : (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) →
    Matrix (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card)
      (Fin (farRank b)) ℝ
  /-- Near-field block matrix `D_b ∈ ℝ^{n_σ × n_τ}`. -/
  D : (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) →
    Matrix (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
      (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) ℝ

/-- Leaf block matrix determined by `H : HMatrixFactors lmax X B`: `H.V b * (H.Y b)ᵀ` on
`farFieldBlocks B η` and `H.D b` otherwise. -/
noncomputable def HMatrixFactors.block {d lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d}
    (H : HMatrixFactors lmax X B) (η : ℝ)
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    Matrix
      (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
      (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) ℝ :=
  if b ∈ farFieldBlocks (lmax := lmax) B η then H.V b * (H.Y b)ᵀ else H.D b

/-- Definitional expansion of `HMatrixFactors.block`. -/
theorem HMatrixFactors.block_def {d lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d}
    (H : HMatrixFactors lmax X B) (η : ℝ)
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    H.block η b =
      if b ∈ farFieldBlocks (lmax := lmax) B η then H.V b * (H.Y b)ᵀ else H.D b := by rfl

/-- Evaluation of `HMatrixFactors.block` on a far-field block. -/
theorem HMatrixFactors.block_of_mem_farFieldBlocks {d lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d}
    (H : HMatrixFactors lmax X B) {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb : b ∈ farFieldBlocks (lmax := lmax) B η) :
    H.block η b = H.V b * (H.Y b)ᵀ := by
  rw [HMatrixFactors.block_def, ite_eq_left_iff]
  exact fun h ↦ absurd hb h

/-- Evaluation of `HMatrixFactors.block` on a near-field block. -/
theorem HMatrixFactors.block_of_mem_nearFieldBlocks {d lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d}
    (H : HMatrixFactors lmax X B) {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb : b ∈ nearFieldBlocks (lmax := lmax) B η) :
    H.block η b = H.D b := by
  have hnot : b ∉ farFieldBlocks (lmax := lmax) B η :=
    Finset.disjoint_right.mp (disjoint_farField_nearField B η) hb
  rw [HMatrixFactors.block_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hnot

/-- Standard $\mathcal{H}$-matrix–vector multiplication (`alg:matrix_vector_mult_H`,
Section 3.5): accumulates `V_b (Y_bᵀ x|_{I_τ})` over far-field blocks `A_{T_{I × I}}` and
`D_b x|_{I_τ}` over near-field blocks `D_{T_{I × I}}`. -/
noncomputable def hMatrixMVM {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (H : HMatrixFactors lmax X B) (x : Fin n → ℝ) : Fin n → ℝ :=
  let T := ClusterTree.bisectClusterTree lmax X B
  (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
    scatterBlockVec T b.1 (H.V b *ᵥ ((H.Y b)ᵀ *ᵥ vecRestrict T b.2 x))) +
  (∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
    scatterBlockVec T b.1 (H.D b *ᵥ vecRestrict T b.2 x))

/-- Definitional expansion of `hMatrixMVM`. -/
theorem hMatrixMVM_def {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : ClusterTree.Box d) (η : ℝ) (H : HMatrixFactors lmax X B) (x : Fin n → ℝ) :
    hMatrixMVM lmax X B η H x =
      (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
        scatterBlockVec (ClusterTree.bisectClusterTree lmax X B) b.1
          (H.V b *ᵥ ((H.Y b)ᵀ *ᵥ
            vecRestrict (ClusterTree.bisectClusterTree lmax X B) b.2 x))) +
      (∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
        scatterBlockVec (ClusterTree.bisectClusterTree lmax X B) b.1
          (H.D b *ᵥ vecRestrict (ClusterTree.bisectClusterTree lmax X B) b.2 x)) := by rfl

/-- **Correctness of $\mathcal{H}$-matrix MVM (`alg:matrix_vector_mult_H`)**: `hMatrixMVM` equals
matrix-vector multiplication by `blockAssemble lmax X B η (H.block η)`. -/
theorem hMatrixMVM_eq_mulVec {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : ClusterTree.Box d) (η : ℝ) (H : HMatrixFactors lmax X B) (x : Fin n → ℝ) :
    hMatrixMVM lmax X B η H x = blockAssemble lmax X B η (H.block η) *ᵥ x := by
  rw [hMatrixMVM_def, blockAssemble_mulVec, blockLeaves_eq_union,
    Finset.sum_union (disjoint_farField_nearField B η)]
  congr 1
  · refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [H.block_of_mem_farFieldBlocks hb, Matrix.mulVec_mulVec]
  · refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [H.block_of_mem_nearFieldBlocks hb]

/-- Every assembled $\mathcal{H}$-matrix whose far-field inner ranks satisfy `H.farRank b ≤ r0`
is an $\mathcal{H}$-matrix of rank `r0`. -/
theorem blockAssemble_hMatrix_isHMatrixOfRank {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (r0 : ℕ)
    (H : HMatrixFactors lmax X B)
    (hr : ∀ b ∈ farFieldBlocks (lmax := lmax) B η, H.farRank b ≤ r0) :
    IsHMatrixOfRank lmax X B η r0 (blockAssemble lmax X B η (H.block η)) := by
  rw [isHMatrixOfRank_def]
  intro b hb
  rw [submatrixBlock_blockAssemble X B η (H.block η) (farFieldBlocks_subset_blockLeaves B η hb),
    H.block_of_mem_farFieldBlocks hb]
  exact ((Matrix.rank_mul_le_left (H.V b) (H.Y b)ᵀ).trans
    (Matrix.rank_le_width (H.V b))).trans (hr b hb)

end HMatrix

/-! ### 3. Standard $\mathcal{H}^2$ Coupling Tensor and Coupling Matrix -/

section CouplingMatrices

/-- Standard $\mathcal{H}^2$ $2d$-dimensional coupling tensor $\mathcal{W}_b$ (Section 3.6.2) with
entries $\kappa(\vec{\eta}_{\vec{\imath}}^{(B_\sigma)}, \vec{\eta}_{\vec{\jmath}}^{(B_\tau)};
\boldsymbol{\theta})$. -/
noncomputable def couplingTensor {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bσ Bτ : ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (idx₁ idx₂ : Fin d → Fin pₛ) : ℝ :=
  κ (boxChebNode Bσ pₛ hpₛ idx₁) (boxChebNode Bτ pₛ hpₛ idx₂) θ

/-- Definitional expansion of `couplingTensor`. -/
theorem couplingTensor_def {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bσ Bτ : ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (idx₁ idx₂ : Fin d → Fin pₛ) :
    couplingTensor κ Bσ Bτ pₛ hpₛ θ idx₁ idx₂ =
      κ (boxChebNode Bσ pₛ hpₛ idx₁) (boxChebNode Bτ pₛ hpₛ idx₂) θ := by rfl

/-- Entrywise evaluation of `couplingTensor`. -/
@[simp, grind =]
theorem couplingTensor_apply {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bσ Bτ : ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (idx₁ idx₂ : Fin d → Fin pₛ) :
    couplingTensor κ Bσ Bτ pₛ hpₛ θ idx₁ idx₂ =
      κ (boxChebNode Bσ pₛ hpₛ idx₁) (boxChebNode Bτ pₛ hpₛ idx₂) θ := by rfl

/-- Standard $\mathcal{H}^2$ coupling matrix
$\mathbf{W}_b = \mathrm{reshape}(\mathcal{W}_b, [p_s^d, p_s^d]) \in \mathbb{R}^{p_s^d \times
p_s^d}$ (Section 3.6.2), flattened via `colMajorEquivConst d pₛ`. -/
noncomputable def couplingMat {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bσ Bτ : ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    Matrix (Fin (pₛ ^ d)) (Fin (pₛ ^ d)) ℝ :=
  Matrix.of fun c₁ c₂ ↦
    couplingTensor κ Bσ Bτ pₛ hpₛ θ
      ((colMajorEquivConst d pₛ).symm c₁) ((colMajorEquivConst d pₛ).symm c₂)

/-- Definitional expansion of `couplingMat`. -/
theorem couplingMat_def {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bσ Bτ : ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    couplingMat κ Bσ Bτ pₛ hpₛ θ =
      Matrix.of fun c₁ c₂ ↦
        couplingTensor κ Bσ Bτ pₛ hpₛ θ
          ((colMajorEquivConst d pₛ).symm c₁) ((colMajorEquivConst d pₛ).symm c₂) := by rfl

/-- Entrywise evaluation of `couplingMat` at flattened `colMajorEquivConst` multi-indices. -/
@[grind =]
theorem couplingMat_apply_colMajor {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bσ Bτ : ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (idx₁ idx₂ : Fin d → Fin pₛ) :
    couplingMat κ Bσ Bτ pₛ hpₛ θ
        (colMajorEquivConst d pₛ idx₁) (colMajorEquivConst d pₛ idx₂) =
      couplingTensor κ Bσ Bτ pₛ hpₛ θ idx₁ idx₂ := by
  rw [couplingMat_def, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- General cluster-tree factorization identity: the $(i, j)$ entry of
$\mathbf{U}_\sigma \mathbf{W}_b \mathbf{U}_\tau^\top$ equals `varphiInterp`. -/
theorem clusterBasis_mul_couplingMat_mul_transpose_apply {d dθ n : ℕ} {Node : Type*}
    [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (θ : EuclideanSpace ℝ (Fin dθ)) (σ τ : Node)
    (i : Fin (T.indexSet σ).card) (j : Fin (T.indexSet τ).card) :
    (clusterBasis X T boxOf pₛ hpₛ σ *
        couplingMat κ (boxOf σ) (boxOf τ) pₛ hpₛ θ *
        (clusterBasis X T boxOf pₛ hpₛ τ)ᵀ) i j =
      varphiInterp κ (boxOf σ) (boxOf τ) pₛ hpₛ
        (clusterPoints X T σ i) (clusterPoints X T τ j) θ := by
  rw [Matrix.mul_apply, ← (colMajorEquivConst d pₛ).sum_comp]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, clusterBasis_apply_colMajor]
  have hinner : ∀ idx₂ : Fin d → Fin pₛ,
      (∑ c₁ : Fin (pₛ ^ d), clusterBasis X T boxOf pₛ hpₛ σ i c₁ *
        couplingMat κ (boxOf σ) (boxOf τ) pₛ hpₛ θ c₁ (colMajorEquivConst d pₛ idx₂)) =
      ∑ idx₁ : Fin d → Fin pₛ,
        boxLagrangePoly (boxOf σ) pₛ hpₛ idx₁ (clusterPoints X T σ i) *
          κ (boxChebNode (boxOf σ) pₛ hpₛ idx₁) (boxChebNode (boxOf τ) pₛ hpₛ idx₂) θ := by
    intro idx₂
    rw [← (colMajorEquivConst d pₛ).sum_comp]
    refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
    rw [clusterBasis_apply_colMajor, couplingMat_apply_colMajor, couplingTensor_apply]
  simp_rw [hinner, Finset.sum_mul]
  rw [Finset.sum_comm, varphiInterp_def]
  refine Finset.sum_congr rfl fun idx₁ _ ↦ Finset.sum_congr rfl fun idx₂ _ ↦ ?_
  ring

/-- Spatial Chebyshev-Lagrange interpolant factorization on `ClusterTree.bisectClusterTree`
(Section 3.6.2): `(U_σ * W_b * U_τᵀ) i j = varphiInterp κ (σ.boxOf B) (τ.boxOf B) pₛ hpₛ
(clusterPoints X T σ i) (clusterPoints X T τ j) θ`. -/
theorem varphiInterp_eq_clusterBasis_mul_couplingMat {d dθ lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (θ : EuclideanSpace ℝ (Fin dθ))
    (σ τ : ClusterTree.DyadicNode d lmax)
    (i : Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card)
    (j : Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet τ).card) :
    (clusterBasis X (ClusterTree.bisectClusterTree lmax X B) (fun ν ↦ ν.boxOf B) pₛ hpₛ σ *
        couplingMat κ (σ.boxOf B) (τ.boxOf B) pₛ hpₛ θ *
        (clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
          (fun ν ↦ ν.boxOf B) pₛ hpₛ τ)ᵀ) i j =
      varphiInterp κ (σ.boxOf B) (τ.boxOf B) pₛ hpₛ
        (clusterPoints X (ClusterTree.bisectClusterTree lmax X B) σ i)
        (clusterPoints X (ClusterTree.bisectClusterTree lmax X B) τ j) θ :=
  clusterBasis_mul_couplingMat_mul_transpose_apply X
    (ClusterTree.bisectClusterTree lmax X B) (fun ν ↦ ν.boxOf B) κ pₛ hpₛ θ σ τ i j

end CouplingMatrices

/-! ### 4. FastForward, FastBackward, and $\mathcal{H}^2$-Matrix MVM -/

section H2MatrixMVM

/-- Kronecker-product form of `(transferMat boxOf pₛ hpₛ σ σ')ᵀ *ᵥ v` in `FastForward`
(`alg:forward`). -/
theorem transferMat_transpose_mulVec_eq_kroneckerFin {d : ℕ} {Node : Type*}
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) (σ σ' : Node)
    (v : Fin (pₛ ^ d) → ℝ) :
    (transferMat boxOf pₛ hpₛ σ σ')ᵀ *ᵥ v =
      ((Matrix.kroneckerFin fun k ↦ (transferFactor boxOf pₛ hpₛ σ σ' k)ᵀ).submatrix
        (finCongr (by simp)) (finCongr (by simp))) *ᵥ v := by
  rw [transferMat_def, Matrix.transpose_submatrix, Matrix.transpose_kroneckerFin]

/-- Auxiliary depth-indexed recursion for `FastForward` (`alg:forward`) by
structural recursion on `k = lmax - σ.level`. -/
noncomputable def fastForwardAux {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (x : Fin n → ℝ) :
    ℕ → ClusterTree.DyadicNode d lmax → Fin (pₛ ^ d) → ℝ
  | 0, σ =>
    let T := ClusterTree.bisectClusterTree lmax X B
    (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ σ)ᵀ *ᵥ vecRestrict T σ x
  | k + 1, σ =>
    let T := ClusterTree.bisectClusterTree lmax X B
    if T.children σ = ∅ then
      (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ σ)ᵀ *ᵥ vecRestrict T σ x
    else
      ∑ σ' ∈ T.children σ,
        (transferMat (fun ν ↦ ν.boxOf B) pₛ hpₛ σ σ')ᵀ *ᵥ
          fastForwardAux X B pₛ hpₛ x k σ'

/-- Upward pass `FastForward` (`alg:forward`) computing
$\hat{\mathbf{x}}_\sigma = \mathbf{U}_\sigma^\top \mathbf{x}|_{I_\sigma}$ by structural
recursion on `lmax - σ.level`, using `(transferMat ... σ σ')ᵀ *ᵥ` for `FastKron`. -/
noncomputable def fastForward {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (x : Fin n → ℝ)
    (σ : ClusterTree.DyadicNode d lmax) : Fin (pₛ ^ d) → ℝ :=
  fastForwardAux X B pₛ hpₛ x (lmax - σ.level) σ

/-- Definitional expansion of `fastForward`. -/
theorem fastForward_def {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (x : Fin n → ℝ)
    (σ : ClusterTree.DyadicNode d lmax) :
    fastForward X B pₛ hpₛ x σ =
      fastForwardAux X B pₛ hpₛ x (lmax - σ.level) σ := by rfl

private lemma bisectClusterTree_children_eq_empty_iff {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    (σ : ClusterTree.DyadicNode d lmax) :
    (ClusterTree.bisectClusterTree lmax X B).children σ = ∅ ↔ σ.level = lmax := by
  rw [← ClusterTree.Tree.mem_leaves_iff, ClusterTree.leaves_bisectClusterTree,
    Finset.mem_filter, and_iff_right (Finset.mem_univ σ)]

private lemma fastForwardAux_eq_clusterBasis_transpose_mulVec {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {B : ClusterTree.Box d}
    (hB : ∀ k : Fin d, B.lo k < B.hi k) (pₛ : ℕ) (hpₛ : 0 < pₛ) (x : Fin n → ℝ) :
    ∀ (k : ℕ) (σ : ClusterTree.DyadicNode d lmax), lmax - σ.level = k →
      fastForwardAux X B pₛ hpₛ x k σ =
        (clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
            (fun ν ↦ ν.boxOf B) pₛ hpₛ σ)ᵀ *ᵥ
          vecRestrict (ClusterTree.bisectClusterTree lmax X B) σ x
  | 0, _, _ => rfl
  | k + 1, σ, hk => by
    let T := ClusterTree.bisectClusterTree lmax X B
    have hlt : σ.level < lmax := by omega
    have hne_empty : T.children σ ≠ ∅ := by
      intro h
      change (ClusterTree.bisectClusterTree lmax X B).children σ = ∅ at h
      rw [bisectClusterTree_children_eq_empty_iff] at h
      exact hlt.ne h
    have hne : (T.children σ).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_empty
    dsimp only [fastForwardAux]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_empty]
    have hterm : ∀ σ' ∈ T.children σ,
        (transferMat (fun ν ↦ ν.boxOf B) pₛ hpₛ σ σ')ᵀ *ᵥ
            fastForwardAux X B pₛ hpₛ x k σ' =
          (transferMat (fun ν ↦ ν.boxOf B) pₛ hpₛ σ σ')ᵀ *ᵥ
            ((clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ σ')ᵀ *ᵥ
              vecRestrict T σ' x) := by
      intro σ' hσ'
      have hlev : σ'.level = σ.level + 1 := T.level_child hσ'
      rw [fastForwardAux_eq_clusterBasis_transpose_mulVec X hB pₛ hpₛ x k σ' (by omega)]
    rw [Finset.sum_congr rfl hterm]
    exact (clusterBasis_transpose_mulVec_bisectClusterTree X hB pₛ hpₛ hne x).symm

/-- **Correctness of `FastForward` (`alg:forward`)**: for every node `σ : DyadicNode d lmax`,
`fastForward X B pₛ hpₛ x σ = (U_σ)ᵀ *ᵥ vecRestrict T σ x`. -/
theorem fastForward_eq_clusterBasis_transpose_mulVec {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {B : ClusterTree.Box d}
    (hB : ∀ k : Fin d, B.lo k < B.hi k) (pₛ : ℕ) (hpₛ : 0 < pₛ) (x : Fin n → ℝ)
    (σ : ClusterTree.DyadicNode d lmax) :
    fastForward X B pₛ hpₛ x σ =
      (clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
          (fun ν ↦ ν.boxOf B) pₛ hpₛ σ)ᵀ *ᵥ
        vecRestrict (ClusterTree.bisectClusterTree lmax X B) σ x :=
  fastForwardAux_eq_clusterBasis_transpose_mulVec X hB pₛ hpₛ x (lmax - σ.level) σ rfl

private noncomputable def dyadicDescendants {d lmax : ℕ}
    (σ : ClusterTree.DyadicNode d lmax) : Finset (ClusterTree.DyadicNode d lmax) :=
  @Finset.filter _ (fun τ ↦ ∃ h : σ.level ≤ τ.level, τ.ancestor σ.level h = σ)
    (Classical.decPred _) Finset.univ

private noncomputable def dyadicStrictDescendants {d lmax : ℕ}
    (σ : ClusterTree.DyadicNode d lmax) : Finset (ClusterTree.DyadicNode d lmax) :=
  (dyadicDescendants σ).erase σ

private lemma mem_dyadicDescendants_iff {d lmax : ℕ}
    {σ τ : ClusterTree.DyadicNode d lmax} :
    τ ∈ dyadicDescendants σ ↔ ∃ h : σ.level ≤ τ.level, τ.ancestor σ.level h = σ := by
  classical
  simp [dyadicDescendants]

private lemma mem_dyadicDescendants_self {d lmax : ℕ}
    (σ : ClusterTree.DyadicNode d lmax) : σ ∈ dyadicDescendants σ :=
  mem_dyadicDescendants_iff.mpr ⟨le_rfl, ClusterTree.DyadicNode.ancestor_self σ⟩

private lemma dyadicDescendants_root {d lmax : ℕ} :
    dyadicDescendants (ClusterTree.DyadicNode.root d lmax) = Finset.univ := by
  ext τ
  simp only [mem_dyadicDescendants_iff, ClusterTree.DyadicNode.root_level,
    Finset.mem_univ, iff_true]
  exact ⟨Nat.zero_le _, ClusterTree.DyadicNode.ancestor_zero τ⟩

private lemma mem_dyadicStrictDescendants_iff {d lmax : ℕ}
    {σ τ : ClusterTree.DyadicNode d lmax} :
    τ ∈ dyadicStrictDescendants σ ↔
      ∃ h : σ.level < τ.level, τ.ancestor σ.level h.le = σ := by
  rw [dyadicStrictDescendants, Finset.mem_erase, mem_dyadicDescendants_iff]
  constructor
  · rintro ⟨hne, hle, hanc⟩
    rcases eq_or_lt_of_le hle with h | hlt
    · exfalso
      have heq : τ.ancestor σ.level hle = τ := by
        have : τ.ancestor σ.level hle = τ.ancestor τ.level le_rfl :=
          ClusterTree.DyadicNode.ext h fun _ ↦ rfl
        rw [this, ClusterTree.DyadicNode.ancestor_self]
      exact hne (heq.symm.trans hanc)
    · exact ⟨hlt, hanc⟩
  · rintro ⟨hlt, hanc⟩
    exact ⟨fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt, hlt.le, hanc⟩

private lemma dyadicStrictDescendants_of_level_eq {d lmax : ℕ}
    {σ : ClusterTree.DyadicNode d lmax} (hlev : σ.level = lmax) :
    dyadicStrictDescendants σ = ∅ := by
  ext τ
  simp only [mem_dyadicStrictDescendants_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hlt, _⟩
  have := τ.le_lmax
  omega

private lemma ancestor_eq_of_eq_level {d lmax : ℕ} (τ : ClusterTree.DyadicNode d lmax)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ τ.level) (hk₂ : k₂ ≤ τ.level) (h : k₁ = k₂) :
    τ.ancestor k₁ hk₁ = τ.ancestor k₂ hk₂ := by
  subst h
  rfl

private lemma dyadicStrictDescendants_eq_biUnion {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    {σ : ClusterTree.DyadicNode d lmax} :
    dyadicStrictDescendants σ =
      ((ClusterTree.bisectClusterTree lmax X B).children σ).biUnion dyadicDescendants := by
  let T := ClusterTree.bisectClusterTree lmax X B
  ext τ
  rw [mem_dyadicStrictDescendants_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hlt, hanc⟩
    let σ' := τ.ancestor (σ.level + 1) hlt
    have hmem : σ' ∈ T.children σ := by
      rw [ClusterTree.bisectClusterTree_children, ← ClusterTree.bisectParent_some_iff,
        ClusterTree.bisectParent_ancestor_succ]
      exact congrArg some hanc
    exact ⟨σ', hmem, mem_dyadicDescendants_iff.mpr
      ⟨hlt, ClusterTree.DyadicNode.ext rfl fun _ ↦ rfl⟩⟩
  · rintro ⟨σ', hmem, hτ⟩
    rw [mem_dyadicDescendants_iff] at hτ
    obtain ⟨hle, hanc⟩ := hτ
    have hlev : σ'.level = σ.level + 1 := T.level_child hmem
    have hlt : σ.level < τ.level := by omega
    have hle' : σ.level + 1 ≤ τ.level := hlev ▸ hle
    have hanc' : τ.ancestor (σ.level + 1) hle' = σ' :=
      (ancestor_eq_of_eq_level τ hle' hle hlev.symm).trans hanc
    have hbp : ClusterTree.bisectParent σ' = some σ := by
      rw [ClusterTree.bisectClusterTree_children, ← ClusterTree.bisectParent_some_iff] at hmem
      exact hmem
    rw [← hanc', ClusterTree.bisectParent_ancestor_succ] at hbp
    exact ⟨hlt, Option.some.inj hbp⟩

private lemma disjoint_dyadicDescendants_of_mem_children {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    {σ σ₁ σ₂ : ClusterTree.DyadicNode d lmax}
    (h₁ : σ₁ ∈ (ClusterTree.bisectClusterTree lmax X B).children σ)
    (h₂ : σ₂ ∈ (ClusterTree.bisectClusterTree lmax X B).children σ)
    (hne : σ₁ ≠ σ₂) :
    Disjoint (dyadicDescendants σ₁) (dyadicDescendants σ₂) := by
  let T := ClusterTree.bisectClusterTree lmax X B
  rw [Finset.disjoint_left]
  intro τ hτ₁ hτ₂
  rw [mem_dyadicDescendants_iff] at hτ₁ hτ₂
  obtain ⟨hle₁, hanc₁⟩ := hτ₁
  obtain ⟨hle₂, hanc₂⟩ := hτ₂
  have hl : σ₁.level = σ₂.level := (T.level_child h₁).trans (T.level_child h₂).symm
  exact hne (hanc₁.symm.trans ((ancestor_eq_of_eq_level τ hle₁ hle₂ hl).trans hanc₂))

/-- Auxiliary depth-indexed recursion for `FastBackward` (`alg:backward`) by
structural recursion on `k = lmax - σ.level`. -/
noncomputable def fastBackwardAux {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (yhat : ClusterTree.DyadicNode d lmax → (Fin (pₛ ^ d) → ℝ)) :
    ℕ → ClusterTree.DyadicNode d lmax → (Fin (pₛ ^ d) → ℝ) → Fin n → ℝ
  | 0, σ, acc =>
    let T := ClusterTree.bisectClusterTree lmax X B
    scatterBlockVec T σ (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ σ *ᵥ acc)
  | k + 1, σ, acc =>
    let T := ClusterTree.bisectClusterTree lmax X B
    if T.children σ = ∅ then
      scatterBlockVec T σ (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ σ *ᵥ acc)
    else
      ∑ σ' ∈ T.children σ,
        fastBackwardAux X B pₛ hpₛ yhat k σ'
          (yhat σ' + transferMat (fun ν ↦ ν.boxOf B) pₛ hpₛ σ σ' *ᵥ acc)

/-- Downward pass `FastBackward` (`alg:backward`) starting at node `σ` with
vector `yhat σ`. -/
noncomputable def fastBackward {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (yhat : ClusterTree.DyadicNode d lmax → (Fin (pₛ ^ d) → ℝ))
    (σ : ClusterTree.DyadicNode d lmax) : Fin n → ℝ :=
  fastBackwardAux X B pₛ hpₛ yhat (lmax - σ.level) σ (yhat σ)

/-- Definitional expansion of `fastBackward`. -/
theorem fastBackward_def {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (yhat : ClusterTree.DyadicNode d lmax → (Fin (pₛ ^ d) → ℝ))
    (σ : ClusterTree.DyadicNode d lmax) :
    fastBackward X B pₛ hpₛ yhat σ =
      fastBackwardAux X B pₛ hpₛ yhat (lmax - σ.level) σ (yhat σ) := by rfl

private lemma fastBackwardAux_eq {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {B : ClusterTree.Box d}
    (hB : ∀ k : Fin d, B.lo k < B.hi k) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (yhat : ClusterTree.DyadicNode d lmax → (Fin (pₛ ^ d) → ℝ)) :
    ∀ (k : ℕ) (σ : ClusterTree.DyadicNode d lmax) (acc : Fin (pₛ ^ d) → ℝ),
      lmax - σ.level = k →
      fastBackwardAux X B pₛ hpₛ yhat k σ acc =
        prolongMat (ClusterTree.bisectClusterTree lmax X B) σ *ᵥ
            (clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
              (fun ν ↦ ν.boxOf B) pₛ hpₛ σ *ᵥ acc) +
          ∑ τ ∈ dyadicStrictDescendants σ,
            prolongMat (ClusterTree.bisectClusterTree lmax X B) τ *ᵥ
              (clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
                (fun ν ↦ ν.boxOf B) pₛ hpₛ τ *ᵥ yhat τ)
  | 0, σ, acc, hk => by
    have hlev : σ.level = lmax := by have := σ.le_lmax; omega
    rw [dyadicStrictDescendants_of_level_eq hlev, Finset.sum_empty, add_zero]
    rfl
  | k + 1, σ, acc, hk => by
    let T := ClusterTree.bisectClusterTree lmax X B
    have hlt : σ.level < lmax := by omega
    have hne_empty : T.children σ ≠ ∅ := by
      intro h
      change (ClusterTree.bisectClusterTree lmax X B).children σ = ∅ at h
      rw [bisectClusterTree_children_eq_empty_iff] at h
      exact hlt.ne h
    have hne : (T.children σ).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_empty
    dsimp only [fastBackwardAux]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_empty]
    have hterm : ∀ σ' ∈ T.children σ,
        fastBackwardAux X B pₛ hpₛ yhat k σ'
            (yhat σ' + transferMat (fun ν ↦ ν.boxOf B) pₛ hpₛ σ σ' *ᵥ acc) =
          prolongMat T σ' *ᵥ
              (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ σ' *ᵥ
                (transferMat (fun ν ↦ ν.boxOf B) pₛ hpₛ σ σ' *ᵥ acc)) +
            ∑ τ ∈ dyadicDescendants σ',
              prolongMat T τ *ᵥ
                (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ τ *ᵥ yhat τ) := by
      intro σ' hσ'
      have hlev : σ'.level = σ.level + 1 := T.level_child hσ'
      rw [fastBackwardAux_eq X hB pₛ hpₛ yhat k σ' _ (by omega), Matrix.mulVec_add,
        Matrix.mulVec_add]
      have hdesc := (Finset.add_sum_erase (dyadicDescendants σ')
        (fun τ ↦ prolongMat T τ *ᵥ
          (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ τ *ᵥ yhat τ))
        (mem_dyadicDescendants_self σ')).symm
      change _ = _ + ∑ τ ∈ dyadicDescendants σ',
        prolongMat T τ *ᵥ (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ τ *ᵥ yhat τ)
      rw [hdesc]
      abel
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hfirst : (∑ σ' ∈ T.children σ,
        prolongMat T σ' *ᵥ
          (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ σ' *ᵥ
            (transferMat (fun ν ↦ ν.boxOf B) pₛ hpₛ σ σ' *ᵥ acc))) =
        prolongMat T σ *ᵥ
          (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ σ *ᵥ acc) := by
      have hch : ∀ σ' ∈ T.children σ,
          prolongMat T σ' *ᵥ
              (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ σ' *ᵥ
                (transferMat (fun ν ↦ ν.boxOf B) pₛ hpₛ σ σ' *ᵥ acc)) =
            (prolongMat T σ' * rowSelectMat T σ σ') *ᵥ
              (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ σ *ᵥ acc) := by
        intro σ' hσ'
        have htr : clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ σ' *ᵥ
              (transferMat (fun ν ↦ ν.boxOf B) pₛ hpₛ σ σ' *ᵥ acc) =
            (rowSelectMat T σ σ' *
              clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ σ) *ᵥ acc := by
          rw [Matrix.mulVec_mulVec, ← lem_transfer_bisectClusterTree X hB pₛ hpₛ hσ']
        rw [htr, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [Finset.sum_congr rfl hch, ← Matrix.sum_mulVec, sum_prolongMat_mul_rowSelectMat T hne]
    have hsecond : (∑ σ' ∈ T.children σ, ∑ τ ∈ dyadicDescendants σ',
          prolongMat T τ *ᵥ
            (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ τ *ᵥ yhat τ)) =
        ∑ τ ∈ dyadicStrictDescendants σ,
          prolongMat T τ *ᵥ
            (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ τ *ᵥ yhat τ) := by
      rw [dyadicStrictDescendants_eq_biUnion X B]
      exact (Finset.sum_biUnion fun σ₁ h₁ σ₂ h₂ hne' ↦
        disjoint_dyadicDescendants_of_mem_children X B h₁ h₂ hne').symm
    rw [hfirst, hsecond]

/-- **Correctness of `FastBackward` (`alg:backward`)**: evaluating `fastBackward` at the root
produces the exact sum over all cluster nodes `σ` of `prolongMat T σ *ᵥ (U_σ *ᵥ yhat σ)`. -/
theorem fastBackward_eq_sum {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {B : ClusterTree.Box d}
    (hB : ∀ k : Fin d, B.lo k < B.hi k) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (yhat : ClusterTree.DyadicNode d lmax → (Fin (pₛ ^ d) → ℝ)) :
    fastBackward X B pₛ hpₛ yhat (ClusterTree.DyadicNode.root d lmax) =
      ∑ σ : ClusterTree.DyadicNode d lmax,
        prolongMat (ClusterTree.bisectClusterTree lmax X B) σ *ᵥ
          (clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
            (fun ν ↦ ν.boxOf B) pₛ hpₛ σ *ᵥ yhat σ) := by
  rw [fastBackward_def, fastBackwardAux_eq X hB pₛ hpₛ yhat _ _ _ rfl]
  have hsplit := Finset.add_sum_erase (dyadicDescendants (ClusterTree.DyadicNode.root d lmax))
    (fun σ ↦ prolongMat (ClusterTree.bisectClusterTree lmax X B) σ *ᵥ
      (clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
        (fun ν ↦ ν.boxOf B) pₛ hpₛ σ *ᵥ yhat σ))
    (mem_dyadicDescendants_self (ClusterTree.DyadicNode.root d lmax))
  rw [dyadicDescendants_root] at hsplit
  change _ + ∑ τ ∈ (dyadicDescendants (ClusterTree.DyadicNode.root d lmax)).erase _, _ = _
  rw [dyadicDescendants_root]
  exact hsplit

section H2With

variable {d lmax n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
  (η : ℝ) (pₛ : ℕ) (hpₛ : 0 < pₛ)
  (W : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax →
    Matrix (Fin (pₛ ^ d)) (Fin (pₛ ^ d)) ℝ)
  (D : ∀ b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax,
    Matrix
      (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
      (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) ℝ)

/-- Leaf block matrix of an $\mathcal{H}^2$-matrix with far-field coupling matrices `W` and
near-field blocks `D`: equals `U_{b.1} * W b * U_{b.2}ᵀ` on `farFieldBlocks B η` and `D b`
elsewhere. -/
noncomputable def h2Block
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    Matrix
      (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
      (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) ℝ :=
  let T := ClusterTree.bisectClusterTree lmax X B
  if b ∈ farFieldBlocks (lmax := lmax) B η then
    clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ b.1 * W b *
      (clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ b.2)ᵀ
  else D b

/-- Definitional expansion of `h2Block`. -/
theorem h2Block_def
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    h2Block X B η pₛ hpₛ W D b =
      if b ∈ farFieldBlocks (lmax := lmax) B η then
        clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
            (fun ν ↦ ν.boxOf B) pₛ hpₛ b.1 * W b *
          (clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
            (fun ν ↦ ν.boxOf B) pₛ hpₛ b.2)ᵀ
      else D b := by rfl

/-- Evaluation of `h2Block` on a far-field block. -/
theorem h2Block_of_mem_farFieldBlocks
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb : b ∈ farFieldBlocks (lmax := lmax) B η) :
    h2Block X B η pₛ hpₛ W D b =
      clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
          (fun ν ↦ ν.boxOf B) pₛ hpₛ b.1 * W b *
        (clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
          (fun ν ↦ ν.boxOf B) pₛ hpₛ b.2)ᵀ := by
  rw [h2Block_def, ite_eq_left_iff]
  exact fun h ↦ absurd hb h

/-- Evaluation of `h2Block` on a near-field block. -/
theorem h2Block_of_mem_nearFieldBlocks
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb : b ∈ nearFieldBlocks (lmax := lmax) B η) :
    h2Block X B η pₛ hpₛ W D b = D b := by
  have hnot : b ∉ farFieldBlocks (lmax := lmax) B η :=
    Finset.disjoint_right.mp (disjoint_farField_nearField B η) hb
  rw [h2Block_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hnot

/-- Three-stage $\mathcal{H}^2$-matrix–vector multiplication (`alg:matrix_vector_mult_H2`)
with arbitrary far-field coupling matrices `W` and near-field blocks `D`. -/
noncomputable def h2MatrixMVMWith (x : Fin n → ℝ) : Fin n → ℝ :=
  let T := ClusterTree.bisectClusterTree lmax X B
  let xhat := fastForward X B pₛ hpₛ x
  let yhat : ClusterTree.DyadicNode d lmax → (Fin (pₛ ^ d) → ℝ) := fun σ ↦
    ∑ τ : ClusterTree.DyadicNode d lmax,
      if (σ, τ) ∈ farFieldBlocks (lmax := lmax) B η then W (σ, τ) *ᵥ xhat τ else 0
  let yNear := ∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
    scatterBlockVec T b.1 (D b *ᵥ vecRestrict T b.2 x)
  yNear + fastBackward X B pₛ hpₛ yhat (ClusterTree.DyadicNode.root d lmax)

/-- Definitional expansion of `h2MatrixMVMWith`. -/
theorem h2MatrixMVMWith_def (x : Fin n → ℝ) :
    h2MatrixMVMWith X B η pₛ hpₛ W D x =
      (∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
        scatterBlockVec (ClusterTree.bisectClusterTree lmax X B) b.1
          (D b *ᵥ vecRestrict (ClusterTree.bisectClusterTree lmax X B) b.2 x)) +
      fastBackward X B pₛ hpₛ
        (fun σ ↦ ∑ τ : ClusterTree.DyadicNode d lmax,
          if (σ, τ) ∈ farFieldBlocks (lmax := lmax) B η then
            W (σ, τ) *ᵥ fastForward X B pₛ hpₛ x τ
          else 0)
        (ClusterTree.DyadicNode.root d lmax) := by rfl

/-- **Correctness of general $\mathcal{H}^2$-matrix MVM (`alg:matrix_vector_mult_H2`)**:
`h2MatrixMVMWith` equals `blockAssemble lmax X B η (h2Block X B η pₛ hpₛ W D) *ᵥ x`. -/
theorem h2MatrixMVMWith_eq_mulVec (hB : ∀ k : Fin d, B.lo k < B.hi k) (x : Fin n → ℝ) :
    h2MatrixMVMWith X B η pₛ hpₛ W D x =
      blockAssemble lmax X B η (h2Block X B η pₛ hpₛ W D) *ᵥ x := by
  rw [h2MatrixMVMWith_def, fastBackward_eq_sum X hB pₛ hpₛ]
  have hfwd : ∀ σ : ClusterTree.DyadicNode d lmax,
      (∑ τ : ClusterTree.DyadicNode d lmax,
        if (σ, τ) ∈ farFieldBlocks (lmax := lmax) B η then
          W (σ, τ) *ᵥ fastForward X B pₛ hpₛ x τ
        else 0) =
      ∑ τ : ClusterTree.DyadicNode d lmax,
        if (σ, τ) ∈ farFieldBlocks (lmax := lmax) B η then
          W (σ, τ) *ᵥ
            ((clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
                (fun ν ↦ ν.boxOf B) pₛ hpₛ τ)ᵀ *ᵥ
              vecRestrict (ClusterTree.bisectClusterTree lmax X B) τ x)
        else 0 := by
    intro σ
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    split_ifs
    · rw [fastForward_eq_clusterBasis_transpose_mulVec X hB pₛ hpₛ x τ]
    · rfl
  simp_rw [hfwd]
  have hstep : ∀ σ : ClusterTree.DyadicNode d lmax,
      prolongMat (ClusterTree.bisectClusterTree lmax X B) σ *ᵥ
          (clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
              (fun ν ↦ ν.boxOf B) pₛ hpₛ σ *ᵥ
            ∑ τ : ClusterTree.DyadicNode d lmax,
              if (σ, τ) ∈ farFieldBlocks (lmax := lmax) B η then
                W (σ, τ) *ᵥ
                  ((clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
                      (fun ν ↦ ν.boxOf B) pₛ hpₛ τ)ᵀ *ᵥ
                    vecRestrict (ClusterTree.bisectClusterTree lmax X B) τ x)
              else 0) =
        ∑ τ : ClusterTree.DyadicNode d lmax,
          if (σ, τ) ∈ farFieldBlocks (lmax := lmax) B η then
            scatterBlockVec (ClusterTree.bisectClusterTree lmax X B) σ
              ((clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
                    (fun ν ↦ ν.boxOf B) pₛ hpₛ σ * W (σ, τ) *
                  (clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
                    (fun ν ↦ ν.boxOf B) pₛ hpₛ τ)ᵀ) *ᵥ
                vecRestrict (ClusterTree.bisectClusterTree lmax X B) τ x)
          else 0 := by
    intro σ
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    split_ifs
    · rw [scatterBlockVec_def, Matrix.mul_assoc]
      congr 1
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    · rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hfar : (∑ σ : ClusterTree.DyadicNode d lmax,
        prolongMat (ClusterTree.bisectClusterTree lmax X B) σ *ᵥ
          (clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
              (fun ν ↦ ν.boxOf B) pₛ hpₛ σ *ᵥ
            ∑ τ : ClusterTree.DyadicNode d lmax,
              if (σ, τ) ∈ farFieldBlocks (lmax := lmax) B η then
                W (σ, τ) *ᵥ
                  ((clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
                      (fun ν ↦ ν.boxOf B) pₛ hpₛ τ)ᵀ *ᵥ
                    vecRestrict (ClusterTree.bisectClusterTree lmax X B) τ x)
              else 0)) =
      ∑ b ∈ farFieldBlocks (lmax := lmax) B η,
        scatterBlockVec (ClusterTree.bisectClusterTree lmax X B) b.1
          ((clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
                (fun ν ↦ ν.boxOf B) pₛ hpₛ b.1 * W b *
              (clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
                (fun ν ↦ ν.boxOf B) pₛ hpₛ b.2)ᵀ) *ᵥ
            vecRestrict (ClusterTree.bisectClusterTree lmax X B) b.2 x) := by
    simp_rw [hstep, ← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter]
  rw [hfar, add_comm, blockAssemble_mulVec, blockLeaves_eq_union,
    Finset.sum_union (disjoint_farField_nearField B η)]
  congr 1
  · refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [h2Block_of_mem_farFieldBlocks X B η pₛ hpₛ W D hb]
  · refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [h2Block_of_mem_nearFieldBlocks X B η pₛ hpₛ W D hb]

/-- Every assembled $\mathcal{H}^2$-matrix is an $\mathcal{H}$-matrix of rank `pₛ ^ d`. -/
theorem blockAssemble_h2_isHMatrixOfRank :
    IsHMatrixOfRank lmax X B η (pₛ ^ d)
      (blockAssemble lmax X B η (h2Block X B η pₛ hpₛ W D)) := by
  rw [isHMatrixOfRank_def]
  intro b hb
  rw [submatrixBlock_blockAssemble X B η _ (farFieldBlocks_subset_blockLeaves B η hb),
    h2Block_of_mem_farFieldBlocks X B η pₛ hpₛ W D hb]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_width (W b)))

end H2With

/-- Standard kernel $\mathcal{H}^2$-matrix–vector multiplication (Section 3.6.2–3.6.3,
`alg:matrix_vector_mult_H2`), instantiating far-field coupling matrices with `couplingMat` and
near-field blocks with `submatrixBlock (kernelMatrix X κ θ)`. -/
noncomputable def h2MatrixMVM {d dθ n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (θ : EuclideanSpace ℝ (Fin dθ))
    (x : Fin n → ℝ) : Fin n → ℝ :=
  let T := ClusterTree.bisectClusterTree lmax X B
  h2MatrixMVMWith X B η pₛ hpₛ
    (fun b ↦ couplingMat κ (b.1.boxOf B) (b.2.boxOf B) pₛ hpₛ θ)
    (fun b ↦ submatrixBlock (kernelMatrix X κ θ)
      (clusterIndexEmb T b.1) (clusterIndexEmb T b.2))
    x

/-- Definitional expansion of `h2MatrixMVM`. -/
theorem h2MatrixMVM_def {d dθ lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (θ : EuclideanSpace ℝ (Fin dθ))
    (x : Fin n → ℝ) :
    h2MatrixMVM lmax X B η κ pₛ hpₛ θ x =
      h2MatrixMVMWith X B η pₛ hpₛ
        (fun b ↦ couplingMat κ (b.1.boxOf B) (b.2.boxOf B) pₛ hpₛ θ)
        (fun b ↦ submatrixBlock (kernelMatrix X κ θ)
          (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.1)
          (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.2))
        x := by rfl

/-- **Correctness of standard kernel $\mathcal{H}^2$-matrix MVM (`alg:matrix_vector_mult_H2`)**:
`h2MatrixMVM` equals multiplication by the assembled $\mathcal{H}^2$-matrix whose far-field
blocks are `U_σ * W_b * U_τᵀ` and near-field blocks are `K(X_σ, X_τ; θ)`. -/
theorem h2MatrixMVM_eq_mulVec {d dθ lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {B : ClusterTree.Box d}
    (hB : ∀ k : Fin d, B.lo k < B.hi k) (η : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (θ : EuclideanSpace ℝ (Fin dθ))
    (x : Fin n → ℝ) :
    h2MatrixMVM lmax X B η κ pₛ hpₛ θ x =
      blockAssemble lmax X B η
        (h2Block X B η pₛ hpₛ
          (fun b ↦ couplingMat κ (b.1.boxOf B) (b.2.boxOf B) pₛ hpₛ θ)
          (fun b ↦ submatrixBlock (kernelMatrix X κ θ)
            (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.1)
            (clusterIndexEmb (ClusterTree.bisectClusterTree lmax X B) b.2))) *ᵥ x := by
  rw [h2MatrixMVM_def, h2MatrixMVMWith_eq_mulVec X B η pₛ hpₛ _ _ hB]

end H2MatrixMVM

/-! ### 5. Bridge to `Matrix.h2OneLevelMatrix` and `Matrix.H2Mat` -/

section HierarchicalMatrixBridge

variable {d lmax n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
  (η : ℝ) (pₛ : ℕ) (hpₛ : 0 < pₛ)
  (W : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax →
    Matrix (Fin (pₛ ^ d)) (Fin (pₛ ^ d)) ℝ)
  (D : ∀ b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax,
    Matrix
      (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card)
      (Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card) ℝ)

/-- Near-field global matrix assembled over `nearFieldBlocks B η`. -/
noncomputable def h2NearMatrix : Matrix (Fin n) (Fin n) ℝ :=
  let T := ClusterTree.bisectClusterTree lmax X B
  ∑ b ∈ nearFieldBlocks (lmax := lmax) B η, prolongMat T b.1 * D b * (prolongMat T b.2)ᵀ

/-- Definitional expansion of `h2NearMatrix`. -/
theorem h2NearMatrix_def :
    h2NearMatrix X B η D =
      ∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
        prolongMat (ClusterTree.bisectClusterTree lmax X B) b.1 * D b *
          (prolongMat (ClusterTree.bisectClusterTree lmax X B) b.2)ᵀ := by rfl

/-- Global prolonged cluster basis matrix `U ∈ ℝ^{n × (DyadicNode d lmax × Fin (pₛ ^ d))}`
stacking `prolongMat T σ * clusterBasis ... σ` across all cluster tree nodes `σ`. -/
noncomputable def h2GlobalBasis :
    Matrix (Fin n) (ClusterTree.DyadicNode d lmax × Fin (pₛ ^ d)) ℝ :=
  let T := ClusterTree.bisectClusterTree lmax X B
  Matrix.of fun i p ↦
    (prolongMat T p.1 * clusterBasis X T (fun ν ↦ ν.boxOf B) pₛ hpₛ p.1) i p.2

/-- Definitional expansion of `h2GlobalBasis`. -/
theorem h2GlobalBasis_def :
    h2GlobalBasis X B pₛ hpₛ =
      Matrix.of fun i p ↦
        (prolongMat (ClusterTree.bisectClusterTree lmax X B) p.1 *
          clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
            (fun ν ↦ ν.boxOf B) pₛ hpₛ p.1) i p.2 := by rfl

/-- Entrywise evaluation of `h2GlobalBasis`. -/
@[simp, grind =]
theorem h2GlobalBasis_apply (i : Fin n)
    (p : ClusterTree.DyadicNode d lmax × Fin (pₛ ^ d)) :
    h2GlobalBasis X B pₛ hpₛ i p =
      (prolongMat (ClusterTree.bisectClusterTree lmax X B) p.1 *
        clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
          (fun ν ↦ ν.boxOf B) pₛ hpₛ p.1) i p.2 := by rfl

/-- Global block-sparse coupling matrix placing `W (σ, τ)` on far-field pairs
`(σ, τ) ∈ farFieldBlocks B η` and `0` elsewhere. -/
noncomputable def h2GlobalCoupling :
    Matrix (ClusterTree.DyadicNode d lmax × Fin (pₛ ^ d))
      (ClusterTree.DyadicNode d lmax × Fin (pₛ ^ d)) ℝ :=
  Matrix.of fun p q ↦
    if (p.1, q.1) ∈ farFieldBlocks (lmax := lmax) B η then W (p.1, q.1) p.2 q.2 else 0

/-- Definitional expansion of `h2GlobalCoupling`. -/
theorem h2GlobalCoupling_def :
    h2GlobalCoupling B η pₛ W =
      Matrix.of fun p q ↦
        if (p.1, q.1) ∈ farFieldBlocks (lmax := lmax) B η then W (p.1, q.1) p.2 q.2 else 0 := by
  rfl

/-- Entrywise evaluation of `h2GlobalCoupling`. -/
@[simp, grind =]
theorem h2GlobalCoupling_apply (p q : ClusterTree.DyadicNode d lmax × Fin (pₛ ^ d)) :
    h2GlobalCoupling B η pₛ W p q =
      if (p.1, q.1) ∈ farFieldBlocks (lmax := lmax) B η then W (p.1, q.1) p.2 q.2 else 0 := by
  rfl

private lemma prod_basis_coupling_mul_transpose_eq {Node : Type*} [Fintype Node] [DecidableEq Node]
    {n r : ℕ} (S : Finset (Node × Node)) (P : Node → Matrix (Fin n) (Fin r) ℝ)
    (W : Node × Node → Matrix (Fin r) (Fin r) ℝ) :
    (Matrix.of fun i (p : Node × Fin r) ↦ P p.1 i p.2) *
        (Matrix.of fun (p q : Node × Fin r) ↦
          if (p.1, q.1) ∈ S then W (p.1, q.1) p.2 q.2 else 0) *
        (Matrix.of fun i (p : Node × Fin r) ↦ P p.1 i p.2)ᵀ =
      ∑ b ∈ S, P b.1 * W b * (P b.2)ᵀ := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply, Matrix.of_apply]
  have hinner : ∀ (τ : Node) (c₂ : Fin r),
      (∑ σ : Node, ∑ c₁ : Fin r, P σ i c₁ *
        (if (σ, τ) ∈ S then W (σ, τ) c₁ c₂ else 0)) =
      ∑ σ : Node, if (σ, τ) ∈ S then (P σ * W (σ, τ)) i c₂ else 0 := by
    intro τ c₂
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hmem : (σ, τ) ∈ S
    · simp [hmem, Matrix.mul_apply]
    · simp [hmem]
  simp_rw [hinner, Finset.sum_mul]
  calc
    ∑ τ : Node, ∑ c₂ : Fin r, ∑ σ : Node,
        (if (σ, τ) ∈ S then (P σ * W (σ, τ)) i c₂ else 0) * P τ j c₂
      = ∑ τ : Node, ∑ σ : Node, ∑ c₂ : Fin r,
          (if (σ, τ) ∈ S then (P σ * W (σ, τ)) i c₂ else 0) * P τ j c₂ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ σ : Node, ∑ τ : Node, ∑ c₂ : Fin r,
          (if (σ, τ) ∈ S then (P σ * W (σ, τ)) i c₂ else 0) * P τ j c₂ :=
          Finset.sum_comm
    _ = ∑ σ : Node, ∑ τ : Node,
          if (σ, τ) ∈ S then (P σ * W (σ, τ) * (P τ)ᵀ) i j else 0 := by
          refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
          by_cases hmem : (σ, τ) ∈ S
          · simp [hmem, Matrix.mul_apply, Matrix.transpose_apply]
          · simp [hmem]
    _ = (∑ b ∈ S, P b.1 * W b * (P b.2)ᵀ) i j := by
          rw [← Fintype.sum_prod_type (fun b : Node × Node ↦
              if b ∈ S then (P b.1 * W b * (P b.2)ᵀ) i j else 0),
            Finset.sum_ite_mem, Finset.univ_inter, Matrix.sum_apply]

/-- **One-level $\mathcal{H}^2$ bridge**: `Matrix.h2OneLevelMatrix` instantiated with
`h2NearMatrix`, `h2GlobalBasis`, `h2GlobalCoupling`, and `(h2GlobalBasis)ᵀ` equals
`blockAssemble lmax X B η (h2Block X B η pₛ hpₛ W D)`. -/
theorem h2OneLevelMatrix_eq_blockAssemble :
    Matrix.h2OneLevelMatrix
        (h2NearMatrix X B η D)
        (h2GlobalBasis X B pₛ hpₛ)
        (h2GlobalCoupling B η pₛ W)
        (h2GlobalBasis X B pₛ hpₛ)ᵀ =
      blockAssemble lmax X B η (h2Block X B η pₛ hpₛ W D) := by
  rw [Matrix.h2OneLevelMatrix_def, blockAssemble_eq_far_add_near, add_comm]
  congr 1
  · rw [h2GlobalBasis_def, h2GlobalCoupling_def]
    refine (prod_basis_coupling_mul_transpose_eq (farFieldBlocks (lmax := lmax) B η)
      (fun σ ↦ prolongMat (ClusterTree.bisectClusterTree lmax X B) σ *
        clusterBasis X (ClusterTree.bisectClusterTree lmax X B) (fun ν ↦ ν.boxOf B) pₛ hpₛ σ)
      W).trans ?_
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [h2Block_of_mem_farFieldBlocks X B η pₛ hpₛ W D hb, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  · rw [h2NearMatrix_def]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [h2Block_of_mem_nearFieldBlocks X B η pₛ hpₛ W D hb]

/-- Realization of the block $\mathcal{H}^2$-matrix as a `Matrix.H2Mat.split` node wrapping a
`Matrix.H2Mat.leaf` coupling operator. -/
noncomputable def h2MatTree : Matrix.H2Mat ℝ (Fin n) :=
  Matrix.H2Mat.split
    (h2NearMatrix X B η D)
    (h2GlobalBasis X B pₛ hpₛ)
    (h2GlobalBasis X B pₛ hpₛ)ᵀ
    (Matrix.H2Mat.leaf (h2GlobalCoupling B η pₛ W))

/-- Definitional expansion of `h2MatTree`. -/
theorem h2MatTree_def :
    h2MatTree X B η pₛ hpₛ W D =
      Matrix.H2Mat.split
        (h2NearMatrix X B η D)
        (h2GlobalBasis X B pₛ hpₛ)
        (h2GlobalBasis X B pₛ hpₛ)ᵀ
        (Matrix.H2Mat.leaf (h2GlobalCoupling B η pₛ W)) := by rfl

/-- `h2MatTree.toMatrix` equals `blockAssemble lmax X B η (h2Block X B η pₛ hpₛ W D)`. -/
theorem h2MatTree_toMatrix_eq_blockAssemble :
    (h2MatTree X B η pₛ hpₛ W D).toMatrix =
      blockAssemble lmax X B η (h2Block X B η pₛ hpₛ W D) := by
  rw [h2MatTree_def, Matrix.H2Mat.toMatrix_split_eq_h2OneLevelMatrix, Matrix.H2Mat.toMatrix_leaf,
    h2OneLevelMatrix_eq_blockAssemble]

/-- `Matrix.H2Mat.downwardSweep` on `h2MatTree` matches `h2MatrixMVMWith`
(`alg:matrix_vector_mult_H2`). -/
theorem h2MatTree_downwardSweep_eq_h2MatrixMVMWith
    (hB : ∀ k : Fin d, B.lo k < B.hi k) (x : Fin n → ℝ) :
    (h2MatTree X B η pₛ hpₛ W D).downwardSweep x =
      h2MatrixMVMWith X B η pₛ hpₛ W D x := by
  rw [Matrix.H2Mat.downwardSweep_eq_toMatrix_mulVec, h2MatTree_toMatrix_eq_blockAssemble,
    h2MatrixMVMWith_eq_mulVec X B η pₛ hpₛ W D hB]

end HierarchicalMatrixBridge

end Papers.arxiv_2511_03109
