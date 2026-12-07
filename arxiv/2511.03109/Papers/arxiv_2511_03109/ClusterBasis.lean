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

public import Papers.arxiv_2511_03109.Defs

/-!
# Cluster Bases, Row Selection Matrices, and Nested Transfer Matrices

Formalization of Sections 3.1, 3.3, 3.5.1, and 8.3 of `arXiv:2511.03109v2`
(*Parametric Hierarchical Matrix Approximations to Kernel Matrices*) under standard Lean axioms:

1. **Index-set embeddings, restrictions, and row selection matrices**:
   `clusterSize`, order-preserving cluster index embedding `clusterIndexEmb`, restricted cluster
   point clouds `clusterPoints`, vector restrictions `vecRestrict`, and child-to-parent row
   selection matrices `rowSelectMat` ($\mathbf{\Gamma}_{\sigma'}$) together with matrix/vector
   selection laws, `rowSelectMat_mul_faceSplitFin`, partition completeness
   `sum_rowSelectMat_transpose_mul_eq`, and `rowSelectMat_transpose_mulVec_sum`.
2. **Column-major indexing and cluster bases**:
   constant-dimension multi-index flattening `colMajorEquivConst`, mode-$k$ Chebyshev-Lagrange
   factor matrices `clusterBasisFactor` ($\mathbf{U}_{\sigma, k}$), and full cluster basis
   matrices `clusterBasis` ($\mathbf{U}_\sigma$) via `Matrix.faceSplitFin`, together with
   `clusterBasis_apply_colMajor` bridging `clusterBasis` to `boxLagrangePoly`.
3. **Transfer matrices and nestedness (`lem_transfer`)**:
   modewise transfer factors `transferFactor` ($\mathbf{E}_{\sigma', k}$), full transfer matrices
   `transferMat` ($\mathbf{E}_{\sigma'}$) via `Matrix.kroneckerFin`, modewise transfer
   `rowSelectMat_mul_clusterBasisFactor`, full nestedness `lem_transfer`
   ($\mathbf{\Gamma}_{\sigma'} \mathbf{U}_\sigma = \mathbf{U}_{\sigma'} \mathbf{E}_{\sigma'}$),
   the upward fast-forward summation identity `clusterBasis_transpose_mulVec_eq_sum_children`,
   and specializations to `ClusterTree.bisectClusterTree`.

## Main declarations

* `Papers.arxiv_2511_03109.clusterSize`, `Papers.arxiv_2511_03109.clusterIndexEmb`,
  `Papers.arxiv_2511_03109.clusterPoints`, `Papers.arxiv_2511_03109.vecRestrict`,
  `Papers.arxiv_2511_03109.rowSelectMat`, `Papers.arxiv_2511_03109.rowSelectMat_mul`,
  `Papers.arxiv_2511_03109.rowSelectMat_mul_faceSplitFin`,
  `Papers.arxiv_2511_03109.sum_rowSelectMat_transpose_mul_eq`,
  `Papers.arxiv_2511_03109.rowSelectMat_transpose_mulVec_sum`.
* `Papers.arxiv_2511_03109.colMajorEquivConst`, `Papers.arxiv_2511_03109.clusterBasisFactor`,
  `Papers.arxiv_2511_03109.clusterBasis`,
  `Papers.arxiv_2511_03109.clusterBasis_apply_colMajor`,
  `Papers.arxiv_2511_03109.rowSelectMat_mul_clusterBasis_eq`.
* `Papers.arxiv_2511_03109.transferFactor`, `Papers.arxiv_2511_03109.transferMat`,
  `Papers.arxiv_2511_03109.rowSelectMat_mul_clusterBasisFactor`,
  `Papers.arxiv_2511_03109.lem_transfer`,
  `Papers.arxiv_2511_03109.clusterBasis_transpose_mulVec_eq_sum_children`,
  `Papers.arxiv_2511_03109.lem_transfer_bisectClusterTree`.

## Source correspondence

Corresponds to `main_draft.tex` (`arXiv:2511.03109v2`):
* Section 3: `vecRestrict`.
* Section 3.1:
  `clusterSize`, `clusterIndexEmb`, `clusterPoints`.
* Section 3.3:
  `clusterBasisFactor`, `clusterBasis`.
* Section 3.5.1 and Section 8.3:
  `rowSelectMat`, `transferFactor`, `transferMat`, `rowSelectMat_mul_clusterBasisFactor`,
  `lem_transfer`, `clusterBasis_transpose_mulVec_eq_sum_children`.

## Formalization Notes

In `main_draft.tex` Section 3.5.1, the entry display for $\mathbf{E}_{\sigma', k}$ writes
$[\mathbf{E}_{\sigma', k}]_{i, j} = \ell_i^{(B_{\sigma, k})}(\eta_j^{(B_{\sigma', k})})$
(the transpose of the matrix required for $\mathbf{\Gamma}_{\sigma'} \mathbf{U}_{\sigma, k} =
\mathbf{U}_{\sigma', k} \mathbf{E}_{\sigma', k}$), whereas the proof of Lemma `lem:transfer` and
the `FastForward`/`FastBackward` algorithms use the indexing
$[\mathbf{E}_{\sigma', k}]_{j, i} = \ell_i^{(B_{\sigma, k})}(\eta_j^{(B_{\sigma', k})})$, which
is adopted in `transferFactor` below.
-/

public section

namespace Papers.arxiv_2511_03109

open scoped Matrix

/-! ### 1. Cluster Index Sets, Point Restrictions, and Row Selection Matrices -/

section ClusterIndexSets

/-- Cardinality $n_\sigma = |I_\sigma|$ of the index cluster associated with node $\sigma$. -/
def clusterSize {ι Node : Type*} [Fintype ι] [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree ι Node) (σ : Node) : ℕ :=
  (T.indexSet σ).card

/-- Definitional expansion of `clusterSize`. -/
theorem clusterSize_def {ι Node : Type*} [Fintype ι] [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree ι Node) (σ : Node) :
    clusterSize T σ = (T.indexSet σ).card := by rfl

/-- Order-preserving embedding of `Fin (T.indexSet σ).card` onto `T.indexSet σ ⊆ Fin n`,
realizing the inherited ordering of $I_\sigma \subseteq I = \{0, \dots, n - 1\}$. -/
def clusterIndexEmb {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node) : Fin (T.indexSet σ).card ↪ Fin n :=
  ((T.indexSet σ).orderEmbOfFin rfl).toEmbedding

/-- Definitional expansion of `clusterIndexEmb`. -/
theorem clusterIndexEmb_def {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node) :
    clusterIndexEmb T σ = ((T.indexSet σ).orderEmbOfFin rfl).toEmbedding := by rfl

/-- `clusterIndexEmb T σ` is strictly monotone on `Fin (T.indexSet σ).card`. -/
theorem strictMono_clusterIndexEmb {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node) :
    StrictMono (clusterIndexEmb T σ) := by
  rw [clusterIndexEmb_def]
  exact ((T.indexSet σ).orderEmbOfFin rfl).strictMono

/-- Every value of `clusterIndexEmb T σ` lies in `T.indexSet σ`. -/
theorem clusterIndexEmb_mem {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node) (i : Fin (T.indexSet σ).card) :
    clusterIndexEmb T σ i ∈ T.indexSet σ := by
  rw [clusterIndexEmb_def]
  exact Finset.orderEmbOfFin_mem (T.indexSet σ) rfl i

/-- Characterization of membership in `T.indexSet σ` via `clusterIndexEmb T σ`. -/
theorem mem_indexSet_iff_exists_clusterIndexEmb {n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (T : ClusterTree.Tree (Fin n) Node) (σ : Node) {j : Fin n} :
    j ∈ T.indexSet σ ↔ ∃ i : Fin (T.indexSet σ).card, clusterIndexEmb T σ i = j := by
  constructor
  · intro hj
    have hrange : (j : Fin n) ∈ Set.range ((T.indexSet σ).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hj
    obtain ⟨i, hi⟩ := hrange
    exact ⟨i, by rw [clusterIndexEmb_def]; exact hi⟩
  · rintro ⟨i, rfl⟩
    exact clusterIndexEmb_mem T σ i

/-- Unique local index in `σ` mapping to a given global index `j ∈ T.indexSet σ`. -/
theorem existsUnique_clusterIndexEmb_of_mem {n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (T : ClusterTree.Tree (Fin n) Node) (σ : Node) {j : Fin n}
    (hj : j ∈ T.indexSet σ) :
    ∃! i : Fin (T.indexSet σ).card, clusterIndexEmb T σ i = j := by
  obtain ⟨i, hi⟩ := (mem_indexSet_iff_exists_clusterIndexEmb T σ).mp hj
  exact ⟨i, hi, fun i' hi' ↦ (clusterIndexEmb T σ).injective (hi'.trans hi.symm)⟩

/-- Restricted point cloud $X_\sigma = (\mathbf{x}_{\sigma, i})_{i=1}^{n_\sigma}$ associated with
node $\sigma$ in `T`, ordered compatibly with `Fin n`. -/
def clusterPoints {d n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node) (σ : Node) :
    Fin (T.indexSet σ).card → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ X (clusterIndexEmb T σ i)

/-- Definitional expansion of `clusterPoints`. -/
theorem clusterPoints_def {d n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node) (σ : Node) :
    clusterPoints X T σ = fun i ↦ X (clusterIndexEmb T σ i) := by rfl

/-- Point evaluation of `clusterPoints`. -/
@[simp, grind =]
theorem clusterPoints_apply {d n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node) (σ : Node)
    (i : Fin (T.indexSet σ).card) :
    clusterPoints X T σ i = X (clusterIndexEmb T σ i) := by rfl

/-- Vector restriction $\mathbf{v}|_{I_\sigma}$ to the ordered cluster index set `T.indexSet σ`.
-/
def vecRestrict {n : ℕ} {Node R : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node) (v : Fin n → R) :
    Fin (T.indexSet σ).card → R :=
  fun i ↦ v (clusterIndexEmb T σ i)

/-- Definitional expansion of `vecRestrict`. -/
theorem vecRestrict_def {n : ℕ} {Node R : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node) (v : Fin n → R) :
    vecRestrict T σ v = fun i ↦ v (clusterIndexEmb T σ i) := by rfl

/-- Entrywise evaluation of `vecRestrict`. -/
@[simp, grind =]
theorem vecRestrict_apply {n : ℕ} {Node R : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ : Node) (v : Fin n → R)
    (i : Fin (T.indexSet σ).card) :
    vecRestrict T σ v i = v (clusterIndexEmb T σ i) := by rfl

/-- Child-to-parent row selection matrix $\mathbf{\Gamma}_{\sigma'} \in
\mathbb{R}^{n_{\sigma'} \times n_\sigma}$ whose $(i, j)$ entry is `1` when
`clusterIndexEmb T σ' i = clusterIndexEmb T σ j` and `0` otherwise. -/
def rowSelectMat {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ σ' : Node) :
    Matrix (Fin (T.indexSet σ').card) (Fin (T.indexSet σ).card) ℝ :=
  Matrix.of fun i j ↦ if clusterIndexEmb T σ' i = clusterIndexEmb T σ j then 1 else 0

/-- Definitional expansion of `rowSelectMat`. -/
theorem rowSelectMat_def {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ σ' : Node) :
    rowSelectMat T σ σ' =
      Matrix.of fun i j ↦ if clusterIndexEmb T σ' i = clusterIndexEmb T σ j then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `rowSelectMat`. -/
@[simp, grind =]
theorem rowSelectMat_apply {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ σ' : Node)
    (i : Fin (T.indexSet σ').card) (j : Fin (T.indexSet σ).card) :
    rowSelectMat T σ σ' i j =
      if clusterIndexEmb T σ' i = clusterIndexEmb T σ j then 1 else 0 := by rfl

/-- Selecting a row from `A` via `rowSelectMat T σ σ'` picks row `j` whenever
`clusterIndexEmb T σ j = clusterIndexEmb T σ' i`. -/
theorem rowSelectMat_mul {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    {T : ClusterTree.Tree (Fin n) Node} {σ σ' : Node} {α : Type*}
    (A : Matrix (Fin (T.indexSet σ).card) α ℝ)
    {i : Fin (T.indexSet σ').card} {j : Fin (T.indexSet σ).card}
    (hij : clusterIndexEmb T σ j = clusterIndexEmb T σ' i) (c : α) :
    (rowSelectMat T σ σ' * A) i c = A j c := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single j ?_ (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
  · intro k _ hkj
    have hne : clusterIndexEmb T σ' i ≠ clusterIndexEmb T σ k := by
      rw [← hij]
      exact fun heq ↦ hkj ((clusterIndexEmb T σ).injective heq).symm
    simp [rowSelectMat_apply, hne]
  · simp [rowSelectMat_apply, hij]

/-- Subset form of `rowSelectMat_mul`: whenever `T.indexSet σ' ⊆ T.indexSet σ`, row `i` of
`rowSelectMat T σ σ' * A` equals row `j` of `A` for the unique `j` matching `i`. -/
theorem exists_clusterIndexEmb_rowSelectMat_mul {n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] {T : ClusterTree.Tree (Fin n) Node} {σ σ' : Node}
    (hsub : T.indexSet σ' ⊆ T.indexSet σ) (i : Fin (T.indexSet σ').card) :
    ∃ j : Fin (T.indexSet σ).card, clusterIndexEmb T σ j = clusterIndexEmb T σ' i :=
  (mem_indexSet_iff_exists_clusterIndexEmb T σ).mp (hsub (clusterIndexEmb_mem T σ' i))

/-- Applying `rowSelectMat T σ σ'` to a vector `w` selects `w j` when
`clusterIndexEmb T σ j = clusterIndexEmb T σ' i`. -/
theorem rowSelectMat_mulVec_apply {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    {T : ClusterTree.Tree (Fin n) Node} {σ σ' : Node}
    (w : Fin (T.indexSet σ).card → ℝ)
    {i : Fin (T.indexSet σ').card} {j : Fin (T.indexSet σ).card}
    (hij : clusterIndexEmb T σ j = clusterIndexEmb T σ' i) :
    (rowSelectMat T σ σ' *ᵥ w) i = w j := by
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single j ?_ (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
  · intro k _ hkj
    have hne : clusterIndexEmb T σ' i ≠ clusterIndexEmb T σ k := by
      rw [← hij]
      exact fun heq ↦ hkj ((clusterIndexEmb T σ).injective heq).symm
    simp [rowSelectMat_apply, hne]
  · simp [rowSelectMat_apply, hij]

/-- Whenever `T.indexSet σ' ⊆ T.indexSet σ`, `rowSelectMat T σ σ'` maps `vecRestrict T σ v` to
`vecRestrict T σ' v`. -/
theorem rowSelectMat_mulVec_vecRestrict {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) {σ σ' : Node} (hsub : T.indexSet σ' ⊆ T.indexSet σ)
    (v : Fin n → ℝ) :
    rowSelectMat T σ σ' *ᵥ vecRestrict T σ v = vecRestrict T σ' v := by
  ext i
  obtain ⟨j, hj⟩ := exists_clusterIndexEmb_rowSelectMat_mul hsub i
  rw [rowSelectMat_mulVec_apply (vecRestrict T σ v) hj, vecRestrict_apply, vecRestrict_apply, hj]

/-- `rowSelectMat T σ σ'` distributes into each factor of `Matrix.faceSplitFin` whenever
`T.indexSet σ' ⊆ T.indexSet σ`. -/
theorem rowSelectMat_mul_faceSplitFin {n d : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) {σ σ' : Node} (hsub : T.indexSet σ' ⊆ T.indexSet σ)
    {m : Fin d → ℕ} (F : (k : Fin d) → Matrix (Fin (T.indexSet σ).card) (Fin (m k)) ℝ) :
    rowSelectMat T σ σ' * Matrix.faceSplitFin F =
      Matrix.faceSplitFin fun k ↦ rowSelectMat T σ σ' * F k := by
  ext i p
  obtain ⟨idx, rfl⟩ := (Matrix.colMajorEquiv m).surjective p
  obtain ⟨j, hj⟩ := exists_clusterIndexEmb_rowSelectMat_mul hsub i
  rw [rowSelectMat_mul (Matrix.faceSplitFin F) hj, Matrix.faceSplitFin_apply_colMajorEquiv,
    Matrix.faceSplitFin_apply_colMajorEquiv, Matrix.piFaceSplit_apply, Matrix.piFaceSplit_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact (rowSelectMat_mul (F k) hj (idx k)).symm

/-- Entrywise evaluation of `(rowSelectMat T σ σ')ᵀ * rowSelectMat T σ σ'`. -/
theorem rowSelectMat_transpose_mul_apply {n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : ClusterTree.Tree (Fin n) Node) (σ σ' : Node) (j₁ j₂ : Fin (T.indexSet σ).card) :
    ((rowSelectMat T σ σ')ᵀ * rowSelectMat T σ σ') j₁ j₂ =
      if j₁ = j₂ ∧ clusterIndexEmb T σ j₁ ∈ T.indexSet σ' then 1 else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    by_cases hmem : clusterIndexEmb T σ j₁ ∈ T.indexSet σ'
    · simp only [true_and, hmem, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ := (mem_indexSet_iff_exists_clusterIndexEmb T σ').mp hmem
      refine (Finset.sum_eq_single i₀ ?_ (fun hi ↦ absurd (Finset.mem_univ i₀) hi)).trans ?_
      · intro i _ hii₀
        have hne : clusterIndexEmb T σ' i ≠ clusterIndexEmb T σ j₁ := by
          rw [← hi₀]
          exact fun heq ↦ hii₀ ((clusterIndexEmb T σ').injective heq)
        simp [Matrix.transpose_apply, rowSelectMat_apply, hne]
      · simp [Matrix.transpose_apply, rowSelectMat_apply, hi₀]
    · simp only [true_and, hmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : clusterIndexEmb T σ' i ≠ clusterIndexEmb T σ j₁ := by
        intro heq
        exact hmem (heq ▸ clusterIndexEmb_mem T σ' i)
      simp [Matrix.transpose_apply, rowSelectMat_apply, hne]
  · simp only [hj, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : clusterIndexEmb T σ' i = clusterIndexEmb T σ j₁
    · simp [Matrix.transpose_apply, rowSelectMat_apply, h1, hj]
    · simp [Matrix.transpose_apply, rowSelectMat_apply, h1]

/-- For every non-leaf node `σ`, the matrices `(rowSelectMat T σ σ')ᵀ * rowSelectMat T σ σ'` over
children `σ' ∈ T.children σ` form a partition of the identity matrix on `Fin (T.indexSet σ).card`.
-/
theorem sum_rowSelectMat_transpose_mul_eq {n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (T : ClusterTree.Tree (Fin n) Node) {σ : Node}
    (hne : (T.children σ).Nonempty) :
    ∑ σ' ∈ T.children σ, (rowSelectMat T σ σ')ᵀ * rowSelectMat T σ σ' = 1 := by
  classical
  ext j₁ j₂
  rw [Matrix.sum_apply]
  simp_rw [rowSelectMat_transpose_mul_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    have hmem : clusterIndexEmb T σ j₁ ∈ (T.children σ).biUnion T.indexSet := by
      rw [← T.indexSet_eq_biUnion_children hne]
      exact clusterIndexEmb_mem T σ j₁
    obtain ⟨σ'₀, hσ'₀, hjmem⟩ := Finset.mem_biUnion.mp hmem
    rw [Matrix.one_apply_eq]
    refine (Finset.sum_eq_single σ'₀ ?_ (fun h ↦ absurd hσ'₀ h)).trans ?_
    · intro σ' hσ' hne'
      have hnot : clusterIndexEmb T σ j₁ ∉ T.indexSet σ' := by
        intro hmem'
        exact (Finset.disjoint_left.mp (T.children_disjoint hσ'₀ hσ' hne'.symm)) hjmem hmem'
      simp [hnot]
    · simp [hjmem]
  · rw [Matrix.one_apply_ne hj]
    exact Finset.sum_eq_zero fun σ' _ ↦ by simp [hj]

/-- Reassembling child restrictions via transposed row selection matrices recovers the parent
restriction `vecRestrict T σ v`. -/
theorem rowSelectMat_transpose_mulVec_sum {n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (T : ClusterTree.Tree (Fin n) Node) {σ : Node}
    (hne : (T.children σ).Nonempty) (v : Fin n → ℝ) :
    ∑ σ' ∈ T.children σ, (rowSelectMat T σ σ')ᵀ *ᵥ vecRestrict T σ' v = vecRestrict T σ v := by
  have hterm : ∀ σ' ∈ T.children σ,
      (rowSelectMat T σ σ')ᵀ *ᵥ vecRestrict T σ' v =
        ((rowSelectMat T σ σ')ᵀ * rowSelectMat T σ σ') *ᵥ vecRestrict T σ v := by
    intro σ' hσ'
    rw [← rowSelectMat_mulVec_vecRestrict T (T.indexSet_subset_of_mem_children hσ') v,
      Matrix.mulVec_mulVec]
  rw [Finset.sum_congr rfl hterm]
  have hsum : ∀ (s : Finset Node) (M : Node → Matrix (Fin (T.indexSet σ).card)
      (Fin (T.indexSet σ).card) ℝ) (w : Fin (T.indexSet σ).card → ℝ),
      ∑ x ∈ s, M x *ᵥ w = (∑ x ∈ s, M x) *ᵥ w := by
    intro s M w
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, Matrix.add_mulVec, ih]
  rw [hsum, sum_rowSelectMat_transpose_mul_eq T hne, Matrix.one_mulVec]

end ClusterIndexSets

/-! ### 2. Constant-Dimension Column-Major Indexing -/

section ColMajorIndexing

/-- Column-major equivalence `(Fin d → Fin p) ≃ Fin (p ^ d)` specializing
`Matrix.colMajorEquiv` to uniform mode dimension `fun _ : Fin d ↦ p`. -/
def colMajorEquivConst (d p : ℕ) : (Fin d → Fin p) ≃ Fin (p ^ d) :=
  (Matrix.colMajorEquiv (fun _ : Fin d ↦ p)).trans (finCongr (by simp))

/-- Definitional expansion of `colMajorEquivConst`. -/
theorem colMajorEquivConst_def (d p : ℕ) :
    colMajorEquivConst d p =
      (Matrix.colMajorEquiv (fun _ : Fin d ↦ p)).trans (finCongr (by simp)) := by rfl

/-- Pointwise evaluation of `colMajorEquivConst`. -/
@[simp, grind =]
theorem colMajorEquivConst_apply (d p : ℕ) (idx : Fin d → Fin p) :
    colMajorEquivConst d p idx =
      Fin.cast (by simp) (Matrix.colMajorEquiv (fun _ : Fin d ↦ p) idx) := by rfl

/-- Pointwise evaluation of `(colMajorEquivConst d p).symm`. -/
@[simp, grind =]
theorem colMajorEquivConst_symm_apply (d p : ℕ) (c : Fin (p ^ d)) :
    (colMajorEquivConst d p).symm c =
      (Matrix.colMajorEquiv (fun _ : Fin d ↦ p)).symm (Fin.cast (by simp) c) := by rfl

/-- Numerical value identity linking `colMajorEquivConst` and `Matrix.colMajorEquiv`. -/
theorem val_colMajorEquivConst (d p : ℕ) (idx : Fin d → Fin p) :
    (colMajorEquivConst d p idx : ℕ) = (Matrix.colMajorEquiv (fun _ : Fin d ↦ p) idx : ℕ) := by
  simp

end ColMajorIndexing

/-! ### 3. Cluster Basis Factor Matrices and Cluster Basis Matrices -/

section ClusterBases

/-- Mode-$k$ Chebyshev-Lagrange factor matrix $\mathbf{U}_{\sigma, k} \in
\mathbb{R}^{n_\sigma \times p_s}$ for node $\sigma$ and coordinate $k$, with entries
$\ell_j^{(B_{\sigma, k})}([\mathbf{x}_{\sigma, i}]_k)$. -/
noncomputable def clusterBasisFactor {d n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (σ : Node) (k : Fin d) :
    Matrix (Fin (T.indexSet σ).card) (Fin pₛ) ℝ :=
  Matrix.of fun i j ↦
    (lagrangePoly1D ((boxOf σ).lo k) ((boxOf σ).hi k) pₛ hpₛ j).eval
      (clusterPoints X T σ i k)

/-- Definitional expansion of `clusterBasisFactor`. -/
theorem clusterBasisFactor_def {d n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (σ : Node) (k : Fin d) :
    clusterBasisFactor X T boxOf pₛ hpₛ σ k =
      Matrix.of fun i j ↦
        (lagrangePoly1D ((boxOf σ).lo k) ((boxOf σ).hi k) pₛ hpₛ j).eval
          (clusterPoints X T σ i k) := by rfl

/-- Entrywise evaluation of `clusterBasisFactor`. -/
@[simp, grind =]
theorem clusterBasisFactor_apply {d n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (σ : Node) (k : Fin d) (i : Fin (T.indexSet σ).card) (j : Fin pₛ) :
    clusterBasisFactor X T boxOf pₛ hpₛ σ k i j =
      (lagrangePoly1D ((boxOf σ).lo k) ((boxOf σ).hi k) pₛ hpₛ j).eval
        (clusterPoints X T σ i k) := by rfl

/-- Cluster basis matrix $\mathbf{U}_\sigma = \mathbf{U}_{\sigma, d} \ltimes \cdots \ltimes
\mathbf{U}_{\sigma, 1} \in \mathbb{R}^{n_\sigma \times p_s^d}$ formed by little-endian
face-splitting `Matrix.faceSplitFin` and reindexing columns to `Fin (pₛ ^ d)`. -/
noncomputable def clusterBasis {d n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) (σ : Node) :
    Matrix (Fin (T.indexSet σ).card) (Fin (pₛ ^ d)) ℝ :=
  (Matrix.faceSplitFin (clusterBasisFactor X T boxOf pₛ hpₛ σ)).submatrix id
    (finCongr (by simp))

/-- Definitional expansion of `clusterBasis`. -/
theorem clusterBasis_def {d n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) (σ : Node) :
    clusterBasis X T boxOf pₛ hpₛ σ =
      (Matrix.faceSplitFin (clusterBasisFactor X T boxOf pₛ hpₛ σ)).submatrix id
        (finCongr (by simp)) := by rfl

/-- Evaluating `clusterBasis` at flattened column index `colMajorEquivConst d pₛ idx` yields the
multidimensional Lagrange basis polynomial `boxLagrangePoly (boxOf σ) pₛ hpₛ idx` at
`clusterPoints X T σ i`. -/
@[grind =]
theorem clusterBasis_apply_colMajor {d n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) (σ : Node)
    (i : Fin (T.indexSet σ).card) (idx : Fin d → Fin pₛ) :
    clusterBasis X T boxOf pₛ hpₛ σ i (colMajorEquivConst d pₛ idx) =
      boxLagrangePoly (boxOf σ) pₛ hpₛ idx (clusterPoints X T σ i) := by
  rw [clusterBasis_def, Matrix.submatrix_apply, id_eq, colMajorEquivConst_apply]
  change Matrix.faceSplitFin (clusterBasisFactor X T boxOf pₛ hpₛ σ) i
      (Fin.cast (by simp) (Fin.cast (by simp)
        (Matrix.colMajorEquiv (fun _ : Fin d ↦ pₛ) idx))) = _
  rw [Fin.cast_cast, Fin.cast_refl, id_eq, Matrix.faceSplitFin_apply_colMajorEquiv,
    Matrix.piFaceSplit_apply, boxLagrangePoly_def]
  exact Finset.prod_congr rfl fun k _ ↦ rfl

/-- Entrywise evaluation of `clusterBasis` at a flattened column index `c : Fin (pₛ ^ d)`
in terms of `boxLagrangePoly`. -/
theorem clusterBasis_apply {d n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) (σ : Node)
    (i : Fin (T.indexSet σ).card) (c : Fin (pₛ ^ d)) :
    clusterBasis X T boxOf pₛ hpₛ σ i c =
      boxLagrangePoly (boxOf σ) pₛ hpₛ ((colMajorEquivConst d pₛ).symm c)
        (clusterPoints X T σ i) := by
  have hc : colMajorEquivConst d pₛ ((colMajorEquivConst d pₛ).symm c) = c :=
    (colMajorEquivConst d pₛ).apply_symm_apply c
  conv_lhs => rw [← hc]
  exact clusterBasis_apply_colMajor X T boxOf pₛ hpₛ σ i ((colMajorEquivConst d pₛ).symm c)

/-- Left multiplication of `clusterBasis` by `rowSelectMat T σ σ'` distributes into each mode
factor whenever `T.indexSet σ' ⊆ T.indexSet σ`. -/
theorem rowSelectMat_mul_clusterBasis_eq {d n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) {σ σ' : Node}
    (hsub : T.indexSet σ' ⊆ T.indexSet σ) :
    rowSelectMat T σ σ' * clusterBasis X T boxOf pₛ hpₛ σ =
      (Matrix.faceSplitFin fun k ↦
        rowSelectMat T σ σ' * clusterBasisFactor X T boxOf pₛ hpₛ σ k).submatrix id
        (finCongr (by simp)) := by
  rw [clusterBasis_def, ← rowSelectMat_mul_faceSplitFin T hsub]
  ext i c
  simp [Matrix.mul_apply]

end ClusterBases

/-! ### 4. Transfer Matrices and the Nestedness Lemma (`lem:transfer`) -/

section TransferMatrices

/-- Mode-$k$ transfer factor matrix $\mathbf{E}_{\sigma', k} \in \mathbb{R}^{p_s \times p_s}$
from parent $\sigma$ to child $\sigma'$, with $(j, i)$ entry
$\ell_i^{(B_{\sigma, k})}(\eta_j^{(B_{\sigma', k})})$ so that
$\mathbf{\Gamma}_{\sigma'} \mathbf{U}_{\sigma, k} =
\mathbf{U}_{\sigma', k} \mathbf{E}_{\sigma', k}$. -/
noncomputable def transferFactor {d : ℕ} {Node : Type*} (boxOf : Node → ClusterTree.Box d)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (σ σ' : Node) (k : Fin d) :
    Matrix (Fin pₛ) (Fin pₛ) ℝ :=
  Matrix.of fun j i ↦
    (lagrangePoly1D ((boxOf σ).lo k) ((boxOf σ).hi k) pₛ hpₛ i).eval
      (chebNode1D ((boxOf σ').lo k) ((boxOf σ').hi k) pₛ hpₛ j)

/-- Definitional expansion of `transferFactor`. -/
theorem transferFactor_def {d : ℕ} {Node : Type*} (boxOf : Node → ClusterTree.Box d)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (σ σ' : Node) (k : Fin d) :
    transferFactor boxOf pₛ hpₛ σ σ' k =
      Matrix.of fun j i ↦
        (lagrangePoly1D ((boxOf σ).lo k) ((boxOf σ).hi k) pₛ hpₛ i).eval
          (chebNode1D ((boxOf σ').lo k) ((boxOf σ').hi k) pₛ hpₛ j) := by rfl

/-- Entrywise evaluation of `transferFactor`. -/
@[simp, grind =]
theorem transferFactor_apply {d : ℕ} {Node : Type*} (boxOf : Node → ClusterTree.Box d)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (σ σ' : Node) (k : Fin d) (j i : Fin pₛ) :
    transferFactor boxOf pₛ hpₛ σ σ' k j i =
      (lagrangePoly1D ((boxOf σ).lo k) ((boxOf σ).hi k) pₛ hpₛ i).eval
        (chebNode1D ((boxOf σ').lo k) ((boxOf σ').hi k) pₛ hpₛ j) := by rfl

/-- Transfer matrix $\mathbf{E}_{\sigma'} = \mathbf{E}_{\sigma', d} \otimes \cdots \otimes
\mathbf{E}_{\sigma', 1} \in \mathbb{R}^{p_s^d \times p_s^d}$ from parent $\sigma$ to child
$\sigma'$, formed via `Matrix.kroneckerFin`. -/
noncomputable def transferMat {d : ℕ} {Node : Type*} (boxOf : Node → ClusterTree.Box d)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (σ σ' : Node) :
    Matrix (Fin (pₛ ^ d)) (Fin (pₛ ^ d)) ℝ :=
  (Matrix.kroneckerFin (transferFactor boxOf pₛ hpₛ σ σ')).submatrix
    (finCongr (by simp)) (finCongr (by simp))

/-- Definitional expansion of `transferMat`. -/
theorem transferMat_def {d : ℕ} {Node : Type*} (boxOf : Node → ClusterTree.Box d)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (σ σ' : Node) :
    transferMat boxOf pₛ hpₛ σ σ' =
      (Matrix.kroneckerFin (transferFactor boxOf pₛ hpₛ σ σ')).submatrix
        (finCongr (by simp)) (finCongr (by simp)) := by rfl

/-- Entrywise evaluation of `transferMat` at column-major flattened multi-indices. -/
@[grind =]
theorem transferMat_apply_colMajor {d : ℕ} {Node : Type*} (boxOf : Node → ClusterTree.Box d)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (σ σ' : Node) (idx₁ idx₂ : Fin d → Fin pₛ) :
    transferMat boxOf pₛ hpₛ σ σ' (colMajorEquivConst d pₛ idx₁)
        (colMajorEquivConst d pₛ idx₂) =
      ∏ k : Fin d, transferFactor boxOf pₛ hpₛ σ σ' k (idx₁ k) (idx₂ k) := by
  rw [transferMat_def, Matrix.submatrix_apply, colMajorEquivConst_apply, colMajorEquivConst_apply]
  change Matrix.kroneckerFin (transferFactor boxOf pₛ hpₛ σ σ')
      (Fin.cast (by simp) (Fin.cast (by simp) (Matrix.colMajorEquiv (fun _ : Fin d ↦ pₛ) idx₁)))
      (Fin.cast (by simp) (Fin.cast (by simp) (Matrix.colMajorEquiv (fun _ : Fin d ↦ pₛ) idx₂))) =
    _
  simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Matrix.kroneckerFin_apply_colMajorEquiv,
    Matrix.modeKronOp_apply]

/-- Modewise nestedness identity $\mathbf{\Gamma}_{\sigma'} \mathbf{U}_{\sigma, k} =
\mathbf{U}_{\sigma', k} \mathbf{E}_{\sigma', k}$ whenever $I_{\sigma'} \subseteq I_\sigma$ and
$B_{\sigma', k}$ has strictly positive length. -/
theorem rowSelectMat_mul_clusterBasisFactor {d n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) {σ σ' : Node} (k : Fin d)
    (hsub : T.indexSet σ' ⊆ T.indexSet σ) (hk : (boxOf σ').lo k < (boxOf σ').hi k) :
    rowSelectMat T σ σ' * clusterBasisFactor X T boxOf pₛ hpₛ σ k =
      clusterBasisFactor X T boxOf pₛ hpₛ σ' k * transferFactor boxOf pₛ hpₛ σ σ' k := by
  ext r i
  obtain ⟨r₀, hr₀⟩ := exists_clusterIndexEmb_rowSelectMat_mul hsub r
  rw [rowSelectMat_mul (clusterBasisFactor X T boxOf pₛ hpₛ σ k) hr₀ i,
    clusterBasisFactor_apply, clusterPoints_apply, hr₀, Matrix.mul_apply]
  simp only [clusterBasisFactor_apply, clusterPoints_apply, transferFactor_apply]
  simp_rw [mul_comm ((lagrangePoly1D ((boxOf σ').lo k) ((boxOf σ').hi k) pₛ hpₛ _).eval _)]
  exact lagrangePoly1D_reproduce hk pₛ hpₛ
    (natDegree_lagrangePoly1D_lt ((boxOf σ).lo k) ((boxOf σ).hi k) pₛ hpₛ i)
    (X (clusterIndexEmb T σ' r) k)

/-- **Nestedness of the cluster basis**:
$\mathbf{\Gamma}_{\sigma'} \mathbf{U}_\sigma = \mathbf{U}_{\sigma'} \mathbf{E}_{\sigma'}$
whenever $I_{\sigma'} \subseteq I_\sigma$ and child box `boxOf σ'` has strictly positive edge
lengths in every coordinate. -/
theorem lem_transfer {d n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) {σ σ' : Node}
    (hsub : T.indexSet σ' ⊆ T.indexSet σ)
    (hbox' : ∀ k : Fin d, (boxOf σ').lo k < (boxOf σ').hi k) :
    rowSelectMat T σ σ' * clusterBasis X T boxOf pₛ hpₛ σ =
      clusterBasis X T boxOf pₛ hpₛ σ' * transferMat boxOf pₛ hpₛ σ σ' := by
  rw [rowSelectMat_mul_clusterBasis_eq X T boxOf pₛ hpₛ hsub]
  have hfac : (fun k : Fin d ↦ rowSelectMat T σ σ' * clusterBasisFactor X T boxOf pₛ hpₛ σ k) =
      fun k : Fin d ↦
        clusterBasisFactor X T boxOf pₛ hpₛ σ' k * transferFactor boxOf pₛ hpₛ σ σ' k :=
    funext fun k ↦ rowSelectMat_mul_clusterBasisFactor X T boxOf pₛ hpₛ k hsub (hbox' k)
  rw [hfac, ← Matrix.faceSplitFin_mul_kroneckerFin, clusterBasis_def, transferMat_def]
  exact (Matrix.submatrix_mul_equiv
    (Matrix.faceSplitFin (clusterBasisFactor X T boxOf pₛ hpₛ σ'))
    (Matrix.kroneckerFin (transferFactor boxOf pₛ hpₛ σ σ'))
    id (finCongr (by simp)) (finCongr (by simp))).symm

/-- Child-membership form of `lem_transfer`. -/
theorem lem_transfer_of_mem_children {d n : ℕ} {Node : Type*} [Fintype Node] [DecidableEq Node]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) {σ σ' : Node}
    (hmem : σ' ∈ T.children σ) (hbox' : ∀ k : Fin d, (boxOf σ').lo k < (boxOf σ').hi k) :
    rowSelectMat T σ σ' * clusterBasis X T boxOf pₛ hpₛ σ =
      clusterBasis X T boxOf pₛ hpₛ σ' * transferMat boxOf pₛ hpₛ σ σ' :=
  lem_transfer X T boxOf pₛ hpₛ (T.indexSet_subset_of_mem_children hmem) hbox'

/-- Upward fast-forward nested vector identity for any non-leaf node `σ`:
$\mathbf{U}_\sigma^\top \mathbf{v}|_{I_\sigma} =
\sum_{\sigma' \in \mathrm{children}(\sigma)}
\mathbf{E}_{\sigma'}^\top (\mathbf{U}_{\sigma'}^\top \mathbf{v}|_{I_{\sigma'}})$. -/
theorem clusterBasis_transpose_mulVec_eq_sum_children {d n : ℕ} {Node : Type*} [Fintype Node]
    [DecidableEq Node] (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : ClusterTree.Tree (Fin n) Node)
    (boxOf : Node → ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ) {σ : Node}
    (hne : (T.children σ).Nonempty)
    (hboxes : ∀ σ' ∈ T.children σ, ∀ k : Fin d, (boxOf σ').lo k < (boxOf σ').hi k)
    (v : Fin n → ℝ) :
    (clusterBasis X T boxOf pₛ hpₛ σ)ᵀ *ᵥ vecRestrict T σ v =
      ∑ σ' ∈ T.children σ,
        (transferMat boxOf pₛ hpₛ σ σ')ᵀ *ᵥ
          ((clusterBasis X T boxOf pₛ hpₛ σ')ᵀ *ᵥ vecRestrict T σ' v) := by
  have hterm : ∀ σ' ∈ T.children σ,
      (transferMat boxOf pₛ hpₛ σ σ')ᵀ *ᵥ
          ((clusterBasis X T boxOf pₛ hpₛ σ')ᵀ *ᵥ vecRestrict T σ' v) =
        (clusterBasis X T boxOf pₛ hpₛ σ)ᵀ *ᵥ
          ((rowSelectMat T σ σ')ᵀ *ᵥ vecRestrict T σ' v) := by
    intro σ' hσ'
    have htr := congrArg Matrix.transpose
      (lem_transfer_of_mem_children X T boxOf pₛ hpₛ hσ' (hboxes σ' hσ'))
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at htr
    rw [Matrix.mulVec_mulVec, ← htr, ← Matrix.mulVec_mulVec]
  rw [Finset.sum_congr rfl hterm]
  have hsum : ∀ (s : Finset Node)
      (A : Matrix (Fin (pₛ ^ d)) (Fin (T.indexSet σ).card) ℝ)
      (w : Node → Fin (T.indexSet σ).card → ℝ),
      ∑ x ∈ s, A *ᵥ w x = A *ᵥ ∑ x ∈ s, w x := by
    intro s A w
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, Matrix.mulVec_add, ih]
  rw [hsum, rowSelectMat_transpose_mulVec_sum T hne v]

/-- Any `DyadicNode d lmax` sub-box of a non-degenerate root box `B` retains strictly positive
edge lengths in every coordinate. -/
theorem dyadicNode_boxOf_lo_lt_hi {d lmax : ℕ} {B : ClusterTree.Box d}
    (hB : ∀ k : Fin d, B.lo k < B.hi k) (σ : ClusterTree.DyadicNode d lmax) (k : Fin d) :
    (σ.boxOf B).lo k < (σ.boxOf B).hi k := by
  rw [ClusterTree.DyadicNode.boxOf_def, ClusterTree.Box.iterBisect_lo,
    ClusterTree.Box.iterBisect_hi]
  have hdiff : 0 < (B.hi k - B.lo k) / 2 ^ σ.level := by
    have hpos : 0 < B.hi k - B.lo k := sub_pos.mpr (hB k)
    positivity
  linarith

/-- Every restricted point of `ClusterTree.bisectClusterTree lmax X B` at node `σ` lies inside
the geometric sub-box `(σ.boxOf B).toSet`. -/
theorem clusterPoints_mem_boxOf_bisectClusterTree {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    (σ : ClusterTree.DyadicNode d lmax)
    (i : Fin ((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card) :
    clusterPoints X (ClusterTree.bisectClusterTree lmax X B) σ i ∈ (σ.boxOf B).toSet := by
  rw [clusterPoints_apply]
  exact ClusterTree.mem_boxOf_of_mem_indexSet
    (clusterIndexEmb_mem (ClusterTree.bisectClusterTree lmax X B) σ i)

/-- Specialization of `lem_transfer` to `ClusterTree.bisectClusterTree` with
`boxOf := fun σ ↦ σ.boxOf B`. -/
theorem lem_transfer_bisectClusterTree {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {B : ClusterTree.Box d}
    (hB : ∀ k : Fin d, B.lo k < B.hi k) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    {σ σ' : ClusterTree.DyadicNode d lmax}
    (hmem : σ' ∈ (ClusterTree.bisectClusterTree lmax X B).children σ) :
    rowSelectMat (ClusterTree.bisectClusterTree lmax X B) σ σ' *
        clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
          (fun τ ↦ τ.boxOf B) pₛ hpₛ σ =
      clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
          (fun τ ↦ τ.boxOf B) pₛ hpₛ σ' *
        transferMat (fun τ ↦ τ.boxOf B) pₛ hpₛ σ σ' :=
  lem_transfer_of_mem_children X (ClusterTree.bisectClusterTree lmax X B)
    (fun τ ↦ τ.boxOf B) pₛ hpₛ hmem (dyadicNode_boxOf_lo_lt_hi hB σ')

/-- Specialization of `clusterBasis_transpose_mulVec_eq_sum_children` to
`ClusterTree.bisectClusterTree`. -/
theorem clusterBasis_transpose_mulVec_bisectClusterTree {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {B : ClusterTree.Box d}
    (hB : ∀ k : Fin d, B.lo k < B.hi k) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    {σ : ClusterTree.DyadicNode d lmax}
    (hne : ((ClusterTree.bisectClusterTree lmax X B).children σ).Nonempty) (v : Fin n → ℝ) :
    (clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
        (fun τ ↦ τ.boxOf B) pₛ hpₛ σ)ᵀ *ᵥ
        vecRestrict (ClusterTree.bisectClusterTree lmax X B) σ v =
      ∑ σ' ∈ (ClusterTree.bisectClusterTree lmax X B).children σ,
        (transferMat (fun τ ↦ τ.boxOf B) pₛ hpₛ σ σ')ᵀ *ᵥ
          ((clusterBasis X (ClusterTree.bisectClusterTree lmax X B)
              (fun τ ↦ τ.boxOf B) pₛ hpₛ σ')ᵀ *ᵥ
            vecRestrict (ClusterTree.bisectClusterTree lmax X B) σ' v) :=
  clusterBasis_transpose_mulVec_eq_sum_children X (ClusterTree.bisectClusterTree lmax X B)
    (fun τ ↦ τ.boxOf B) pₛ hpₛ hne (fun σ' _ ↦ dyadicNode_boxOf_lo_lt_hi hB σ') v

end TransferMatrices

end Papers.arxiv_2511_03109
