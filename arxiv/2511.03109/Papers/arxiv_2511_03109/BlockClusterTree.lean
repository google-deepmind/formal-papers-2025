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
# Spatial Cluster Tree Construction and Block Cluster Tree Structure

Formalization of the spatial bisection cluster tree construction specification
(`alg:construct_cluster_tree`) and the block cluster tree $\mathcal{T}_{I \times I}$
(`ssec:block_cluster_tree`, `alg:construct_block_cluster_tree`) from `arXiv:2511.03109v2`
(*Parametric Hierarchical Matrix Approximations to Kernel Matrices*) under standard Lean axioms:

1. **Spatial cluster tree construction (`alg:construct_cluster_tree`)**:
   - Strict coordinate non-degeneracy preservation `boxOf_lo_lt_hi` across all dyadic levels.
   - Structural specification `bisectClusterTree_construct_spec` matching
     Algorithm `alg:construct_cluster_tree`: $2^d$ bisection children for `level < lmax`, empty
     children at `level = lmax`, index sets partitioned via `Box.bisectMem`, and point-in-box
     containment `X i ∈ (σ.boxOf B).toSet`.
2. **Block cluster tree nodes, children, and reachability (`alg:construct_block_cluster_tree`)**:
   - Default strong admissibility parameter `defaultEta d = Real.sqrt d` (`L430`).
   - Admissibility-ancestor characterization `isBlockTreeNode` and finset `blockTreeNodes`.
   - Recursive expansion `blockChildren` and inductive reachability `BlockReachable` from
     `(root, root)`, proved equivalent to `blockTreeNodes` (`mem_blockTreeNodes_iff_reachable`).
3. **Leaves, far-field/near-field partition, symmetry, and index partition**:
   - `blockLeaves`, far-field blocks `farFieldBlocks` ($A_{\mathcal{T}_{I \times I}}$), and
     near-field blocks `nearFieldBlocks` ($D_{\mathcal{T}_{I \times I}}$).
   - Disjoint union `blockLeaves_eq_union` and `disjoint_farField_nearField`.
   - Level invariants `nearFieldBlocks_subset_leaves` and `level_eq_of_mem_farFieldBlocks`.
   - Symmetry under `Prod.swap` (`mem_blockTreeNodes_swap`, `mem_farFieldBlocks_swap`,
     `mem_nearFieldBlocks_swap`).
   - Disjoint partition `existsUnique_blockLeaf_mem_indexSet` of $I_{\text{root}} \times
     I_{\text{root}}$ by `blockLeaves`.
4. **Sparsity constant and Grasedyck–Hackbusch bound (`eqn:csp`)**:
   - Partner finset `blockPartners` and sparsity constant `sparsityConstant`.
   - Proof of `sparsityConstant_le_cube`: for any uniform hypercube `Box.cube α β hle d` with
     `1 ≤ d` and `η = Real.sqrt d`, `sparsityConstant B (Real.sqrt d) ≤ 3 ^ d * 2 ^ d`.

## Main declarations

* `Papers.arxiv_2511_03109.boxOf_lo_lt_hi`,
  `Papers.arxiv_2511_03109.bisectClusterTree_construct_spec`.
* `Papers.arxiv_2511_03109.defaultEta`, `Papers.arxiv_2511_03109.isBlockTreeNode`,
  `Papers.arxiv_2511_03109.blockTreeNodes`, `Papers.arxiv_2511_03109.blockChildren`,
  `Papers.arxiv_2511_03109.BlockReachable`,
  `Papers.arxiv_2511_03109.mem_blockTreeNodes_iff_reachable`.
* `Papers.arxiv_2511_03109.blockLeaves`, `Papers.arxiv_2511_03109.farFieldBlocks`,
  `Papers.arxiv_2511_03109.nearFieldBlocks`,
  `Papers.arxiv_2511_03109.blockLeaves_eq_union`,
  `Papers.arxiv_2511_03109.disjoint_farField_nearField`,
  `Papers.arxiv_2511_03109.nearFieldBlocks_subset_leaves`,
  `Papers.arxiv_2511_03109.level_eq_of_mem_farFieldBlocks`,
  `Papers.arxiv_2511_03109.existsUnique_blockLeaf_mem_indexSet`.
* `Papers.arxiv_2511_03109.blockPartners`, `Papers.arxiv_2511_03109.sparsityConstant`,
  `Papers.arxiv_2511_03109.sparsityConstant_le_cube`.

## Source correspondence

Corresponds to `main_draft.tex` (`arXiv:2511.03109v2`):
* Section 3.3 and Appendix:
  `boxOf_lo_lt_hi`, `bisectClusterTree_construct_spec`.
* Section 3.4: `defaultEta`,
  `isBlockTreeNode`, `blockTreeNodes`, `blockChildren`, `blockLeaves`, `farFieldBlocks`,
  `nearFieldBlocks`, `nearFieldBlocks_subset_leaves`, `level_eq_of_mem_farFieldBlocks`,
  `existsUnique_blockLeaf_mem_indexSet`, `sparsityConstant`, `sparsityConstant_le_cube`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03109

/-! ### 1. Spatial Cluster Tree Non-Degeneracy and Construction Specification -/

section ClusterTreeSpec

/-- Strict coordinate ordering `(σ.boxOf B).lo k < (σ.boxOf B).hi k` is preserved for every
dyadic node `σ : ClusterTree.DyadicNode d lmax` whenever `B` has strictly positive edge lengths
in all coordinates. -/
theorem boxOf_lo_lt_hi {d lmax : ℕ} {B : ClusterTree.Box d}
    (hB : ∀ k : Fin d, B.lo k < B.hi k) (σ : ClusterTree.DyadicNode d lmax) (k : Fin d) :
    (σ.boxOf B).lo k < (σ.boxOf B).hi k := by
  rw [ClusterTree.DyadicNode.boxOf_def, ClusterTree.Box.iterBisect_lo,
    ClusterTree.Box.iterBisect_hi]
  have hsub : 0 < (B.hi k - B.lo k) / 2 ^ σ.level :=
    div_pos (sub_pos.mpr (hB k)) (by positivity)
  linarith

/-- Lower endpoint containment `B.lo k ≤ (σ.boxOf B).lo k` via `gridCoord`. -/
theorem boxOf_lo_ge {d lmax : ℕ} (B : ClusterTree.Box d) (σ : ClusterTree.DyadicNode d lmax)
    (k : Fin d) : B.lo k ≤ (σ.boxOf B).lo k := by
  rw [ClusterTree.DyadicNode.boxOf_def, ClusterTree.Box.iterBisect_lo]
  have hnn : 0 ≤ (ClusterTree.gridCoord σ.path k : ℝ) * ((B.hi k - B.lo k) / 2 ^ σ.level) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr (B.le k)) (by positivity))
  linarith

/-- Upper endpoint containment `(σ.boxOf B).hi k ≤ B.hi k` via `gridCoord_lt`. -/
theorem boxOf_hi_le {d lmax : ℕ} (B : ClusterTree.Box d) (σ : ClusterTree.DyadicNode d lmax)
    (k : Fin d) : (σ.boxOf B).hi k ≤ B.hi k := by
  rw [ClusterTree.DyadicNode.boxOf_def, ClusterTree.Box.iterBisect_hi]
  have hlt : ClusterTree.gridCoord σ.path k + 1 ≤ 2 ^ σ.level :=
    ClusterTree.gridCoord_lt σ.path k
  have hle_real : ((ClusterTree.gridCoord σ.path k : ℝ) + 1) ≤ (2 : ℝ) ^ σ.level := by
    exact_mod_cast hlt
  have hdiff : 0 ≤ (B.hi k - B.lo k) / 2 ^ σ.level :=
    div_nonneg (sub_nonneg.mpr (B.le k)) (by positivity)
  calc
    B.lo k + ((ClusterTree.gridCoord σ.path k : ℝ) + 1) * ((B.hi k - B.lo k) / 2 ^ σ.level)
      ≤ B.lo k + (2 : ℝ) ^ σ.level * ((B.hi k - B.lo k) / 2 ^ σ.level) := by
          gcongr
    _ = B.hi k := by
          have hpow : (2 : ℝ) ^ σ.level ≠ 0 := by positivity
          field_simp
          ring

/-- The sub-box associated with a dyadic bisection child `⟨σ.level + 1, hlt, Fin.snoc σ.path c⟩`
equals `(σ.boxOf B).bisectChild c`. -/
theorem boxOf_bisectChild {d lmax : ℕ} (B : ClusterTree.Box d)
    {σ : ClusterTree.DyadicNode d lmax} (hlt : σ.level < lmax) (c : Fin d → Fin 2) :
    (⟨σ.level + 1, hlt, Fin.snoc σ.path c⟩ : ClusterTree.DyadicNode d lmax).boxOf B =
      (σ.boxOf B).bisectChild c := by
  rw [ClusterTree.DyadicNode.boxOf_def, ClusterTree.DyadicNode.boxOf_def,
    ClusterTree.Box.iterBisect_snoc]

/-- Structural specification of Algorithm `alg:construct_cluster_tree` for
`ClusterTree.bisectClusterTree lmax X B`: the root box is `B`, every non-leaf (`level < lmax`)
has `2 ^ d` bisection children whose boxes equal `(σ.boxOf B).bisectChild c` and whose index
sets partition `T.indexSet σ` via `Box.bisectMem`, every node at `level = lmax` has empty
children, and every point indexed in `σ` lies in `(σ.boxOf B).toSet`. -/
theorem bisectClusterTree_construct_spec {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) :
    let T := ClusterTree.bisectClusterTree lmax X B
    T.root.boxOf B = B ∧
    (∀ σ : ClusterTree.DyadicNode d lmax, σ.level < lmax →
      (T.children σ).card = 2 ^ d ∧
      (∀ c : Fin d → Fin 2, ∃ h : σ.level < lmax,
        let σ' : ClusterTree.DyadicNode d lmax := ⟨σ.level + 1, h, Fin.snoc σ.path c⟩
        σ' ∈ T.children σ ∧
        σ'.boxOf B = (σ.boxOf B).bisectChild c ∧
        (∀ i : Fin n, i ∈ T.indexSet σ' ↔
          i ∈ T.indexSet σ ∧ (σ.boxOf B).bisectMem c (X i))) ∧
      (∀ τ₁ ∈ T.children σ, ∀ τ₂ ∈ T.children σ, τ₁ ≠ τ₂ →
        Disjoint (T.indexSet τ₁) (T.indexSet τ₂)) ∧
      T.indexSet σ = (T.children σ).biUnion T.indexSet) ∧
    (∀ σ : ClusterTree.DyadicNode d lmax, σ.level = lmax → T.children σ = ∅) ∧
    (∀ σ : ClusterTree.DyadicNode d lmax, ∀ i ∈ T.indexSet σ, X i ∈ (σ.boxOf B).toSet) := by
  intro T
  refine ⟨rfl, fun σ hlt ↦ ?_, fun σ hlev ↦ ?_, fun σ i hi ↦ ?_⟩
  · have hne : (T.children σ).Nonempty := by
      refine ⟨⟨σ.level + 1, hlt, Fin.snoc σ.path (fun _ ↦ 0)⟩, ?_⟩
      rw [ClusterTree.bisectClusterTree_children, ClusterTree.mem_bisectChildren_iff]
      exact ⟨hlt, fun _ ↦ 0, rfl⟩
    refine ⟨?_, fun c ↦ ⟨hlt, ?_, ?_, fun i ↦ ?_⟩,
      fun τ₁ h₁ τ₂ h₂ hne' ↦ T.children_disjoint h₁ h₂ hne',
      T.indexSet_eq_biUnion_children hne⟩
    · rw [ClusterTree.bisectClusterTree_children]
      exact ClusterTree.card_bisectChildren hlt
    · rw [ClusterTree.bisectClusterTree_children, ClusterTree.mem_bisectChildren_iff]
      exact ⟨hlt, c, rfl⟩
    · exact boxOf_bisectChild B hlt c
    · simp only [T, ClusterTree.bisectClusterTree_indexSet, ClusterTree.mem_bisectIndexSet,
        ClusterTree.DyadicNode.boxOf_def]
      exact ClusterTree.Box.iterBisectMem_snoc B σ.path c (X i)
  · rw [← ClusterTree.Tree.mem_leaves_iff, ClusterTree.leaves_bisectClusterTree]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hlev⟩
  · exact ClusterTree.mem_boxOf_of_mem_indexSet hi

end ClusterTreeSpec

/-! ### 2. Block Cluster Tree Nodes, Children, and Recursive Reachability -/

section BlockTreeStructure

/-- Default strong admissibility parameter $\eta = \sqrt{d}$ used in Section 3.4. -/
noncomputable def defaultEta (d : ℕ) : ℝ := Real.sqrt d

/-- Definitional expansion of `defaultEta`. -/
theorem defaultEta_def (d : ℕ) : defaultEta d = Real.sqrt d := by rfl

/-- Ancestor-inadmissibility characterization of belonging to the block cluster tree
$\mathcal{T}_{I \times I}$ constructed by Algorithm `alg:construct_block_cluster_tree`:
`σ` and `τ` lie at the same level, and every strictly shallower ancestor pair is NOT
`η`-admissible. -/
def isBlockTreeNode {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ)
    (σ τ : ClusterTree.DyadicNode d lmax) : Prop :=
  σ.level = τ.level ∧
    ∀ (k : ℕ) (hk₁ : k < σ.level) (hk₂ : k < τ.level),
      ¬ ClusterTree.Box.IsAdmissible η
        ((σ.ancestor k hk₁.le).boxOf B) ((τ.ancestor k hk₂.le).boxOf B)

/-- Definitional expansion of `isBlockTreeNode`. -/
theorem isBlockTreeNode_def {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ)
    (σ τ : ClusterTree.DyadicNode d lmax) :
    isBlockTreeNode B η σ τ =
      (σ.level = τ.level ∧
        ∀ (k : ℕ) (hk₁ : k < σ.level) (hk₂ : k < τ.level),
          ¬ ClusterTree.Box.IsAdmissible η
            ((σ.ancestor k hk₁.le).boxOf B) ((τ.ancestor k hk₂.le).boxOf B)) := by rfl

/-- Iff expansion of `isBlockTreeNode`. -/
theorem isBlockTreeNode_iff {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ)
    (σ τ : ClusterTree.DyadicNode d lmax) :
    isBlockTreeNode B η σ τ ↔
      σ.level = τ.level ∧
        ∀ (k : ℕ) (hk₁ : k < σ.level) (hk₂ : k < τ.level),
          ¬ ClusterTree.Box.IsAdmissible η
            ((σ.ancestor k hk₁.le).boxOf B) ((τ.ancestor k hk₂.le).boxOf B) := by
  exact Iff.rfl

/-- The root pair `(DyadicNode.root d lmax, DyadicNode.root d lmax)` satisfies
`isBlockTreeNode`. -/
theorem isBlockTreeNode_root {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    isBlockTreeNode B η (ClusterTree.DyadicNode.root d lmax)
      (ClusterTree.DyadicNode.root d lmax) := by
  rw [isBlockTreeNode_def]
  exact ⟨rfl, fun k hk₁ _ ↦ by simp at hk₁⟩

/-- Equality of levels for any block tree node pair. -/
theorem isBlockTreeNode.level_eq {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {σ τ : ClusterTree.DyadicNode d lmax} (h : isBlockTreeNode B η σ τ) :
    σ.level = τ.level := by
  rw [isBlockTreeNode_def] at h
  exact h.1

/-- Non-admissibility of every strictly shallower ancestor pair of a block tree node. -/
theorem isBlockTreeNode.not_admissible_ancestor {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {σ τ : ClusterTree.DyadicNode d lmax} (h : isBlockTreeNode B η σ τ)
    {k : ℕ} (hk₁ : k < σ.level) (hk₂ : k < τ.level) :
    ¬ ClusterTree.Box.IsAdmissible η
      ((σ.ancestor k hk₁.le).boxOf B) ((τ.ancestor k hk₂.le).boxOf B) := by
  rw [isBlockTreeNode_def] at h
  exact h.2 k hk₁ hk₂

/-- Symmetry of `isBlockTreeNode` in its two cluster arguments. -/
theorem isBlockTreeNode_swap {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ)
    (σ τ : ClusterTree.DyadicNode d lmax) :
    isBlockTreeNode B η σ τ ↔ isBlockTreeNode B η τ σ := by
  rw [isBlockTreeNode_def, isBlockTreeNode_def]
  constructor
  · rintro ⟨hl, hanc⟩
    refine ⟨hl.symm, fun k hk₂ hk₁ hadm ↦ hanc k hk₁ hk₂ ?_⟩
    rwa [ClusterTree.Box.isAdmissible_comm]
  · rintro ⟨hl, hanc⟩
    refine ⟨hl.symm, fun k hk₁ hk₂ hadm ↦ hanc k hk₂ hk₁ ?_⟩
    rwa [ClusterTree.Box.isAdmissible_comm]

/-- Any equal-level ancestor pair of a block tree node also satisfies `isBlockTreeNode`. -/
theorem isBlockTreeNode.ancestor {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {σ τ : ClusterTree.DyadicNode d lmax} (h : isBlockTreeNode B η σ τ)
    {k : ℕ} (hk₁ : k ≤ σ.level) (hk₂ : k ≤ τ.level) :
    isBlockTreeNode B η (σ.ancestor k hk₁) (τ.ancestor k hk₂) := by
  rw [isBlockTreeNode_def]
  refine ⟨rfl, fun j hj₁ hj₂ ↦ ?_⟩
  simp only [ClusterTree.DyadicNode.ancestor_level] at hj₁ hj₂
  rw [ClusterTree.DyadicNode.ancestor_ancestor σ hj₁.le hk₁,
    ClusterTree.DyadicNode.ancestor_ancestor τ hj₂.le hk₂]
  exact h.not_admissible_ancestor (lt_of_lt_of_le hj₁ hk₁) (lt_of_lt_of_le hj₂ hk₂)

/-- Finite set of all nodes in the block cluster tree $\mathcal{T}_{I \times I}$. -/
noncomputable def blockTreeNodes {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    Finset (ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :=
  @Finset.filter _ (fun b ↦ isBlockTreeNode B η b.1 b.2) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `blockTreeNodes`. -/
theorem blockTreeNodes_def {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    blockTreeNodes B η =
      @Finset.filter (ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax)
        (fun b ↦ isBlockTreeNode B η b.1 b.2) (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `blockTreeNodes`. -/
@[simp, grind =]
theorem mem_blockTreeNodes_iff {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax} :
    b ∈ blockTreeNodes B η ↔ isBlockTreeNode B η b.1 b.2 := by
  rw [blockTreeNodes_def]
  simp

/-- The root pair `(DyadicNode.root d lmax, DyadicNode.root d lmax)` belongs to
`blockTreeNodes B η`. -/
theorem root_mem_blockTreeNodes {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    (ClusterTree.DyadicNode.root d lmax, ClusterTree.DyadicNode.root d lmax) ∈
      blockTreeNodes B η := by
  rw [mem_blockTreeNodes_iff]
  exact isBlockTreeNode_root B η

/-- Every block cluster tree node has equal component levels. -/
theorem level_eq_of_mem_blockTreeNodes {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb : b ∈ blockTreeNodes B η) : b.1.level = b.2.level :=
  ((mem_blockTreeNodes_iff).mp hb).level_eq

/-- Symmetry of `blockTreeNodes` under `Prod.swap`. -/
theorem mem_blockTreeNodes_swap {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax} :
    b.swap ∈ blockTreeNodes B η ↔ b ∈ blockTreeNodes B η := by
  simp only [mem_blockTreeNodes_iff, Prod.fst_swap, Prod.snd_swap]
  exact isBlockTreeNode_swap B η b.2 b.1

/-- Children finset of `b = (σ, τ)` in Algorithm `alg:construct_block_cluster_tree`:
returns `bisectChildren b.1 ×ˢ bisectChildren b.2` when `b.1` and `b.2` are not `η`-admissible
and both have nonempty children (`level < lmax`), and `∅` otherwise. -/
noncomputable def blockChildren {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ)
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    Finset (ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :=
  @ite _ (¬ ClusterTree.Box.IsAdmissible η (b.1.boxOf B) (b.2.boxOf B) ∧
      b.1.level < lmax ∧ b.2.level < lmax)
    (Classical.propDecidable _)
    (ClusterTree.bisectChildren b.1 ×ˢ ClusterTree.bisectChildren b.2)
    ∅

/-- Definitional expansion of `blockChildren`. -/
theorem blockChildren_def {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ)
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    blockChildren B η b =
      @ite _ (¬ ClusterTree.Box.IsAdmissible η (b.1.boxOf B) (b.2.boxOf B) ∧
          b.1.level < lmax ∧ b.2.level < lmax)
        (Classical.propDecidable _)
        (ClusterTree.bisectChildren b.1 ×ˢ ClusterTree.bisectChildren b.2)
        ∅ := by rfl

/-- A dyadic node has nonempty `bisectChildren` iff `σ.level < lmax`. -/
theorem bisectChildren_ne_empty_iff {d lmax : ℕ} (σ : ClusterTree.DyadicNode d lmax) :
    ClusterTree.bisectChildren σ ≠ ∅ ↔ σ.level < lmax := by
  constructor
  · intro hne
    by_contra hnot
    have hge : lmax ≤ σ.level := not_lt.mp hnot
    apply hne
    ext τ
    simp only [ClusterTree.mem_bisectChildren_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hlt, _⟩
    omega
  · intro hlt heq
    have hmem : (⟨σ.level + 1, hlt, Fin.snoc σ.path (fun _ ↦ 0)⟩ :
        ClusterTree.DyadicNode d lmax) ∈ ClusterTree.bisectChildren σ :=
      ClusterTree.mem_bisectChildren_iff.mpr ⟨hlt, fun _ ↦ 0, rfl⟩
    rw [heq] at hmem
    exact Finset.notMem_empty _ hmem

/-- Exact equivalence between `blockChildren B η b` and the nonempty-children branching condition
of Algorithm `alg:construct_block_cluster_tree`. -/
theorem blockChildren_eq_ite_ne_empty {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ)
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    blockChildren B η b =
      @ite _ (¬ ClusterTree.Box.IsAdmissible η (b.1.boxOf B) (b.2.boxOf B) ∧
          ClusterTree.bisectChildren b.1 ≠ ∅ ∧ ClusterTree.bisectChildren b.2 ≠ ∅)
        (Classical.propDecidable _)
        (ClusterTree.bisectChildren b.1 ×ˢ ClusterTree.bisectChildren b.2)
        ∅ := by
  rw [blockChildren_def]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exfalso
    exact h₂ ⟨h₁.1, (bisectChildren_ne_empty_iff b.1).mpr h₁.2.1,
      (bisectChildren_ne_empty_iff b.2).mpr h₁.2.2⟩
  · exfalso
    exact h₁ ⟨h₂.1, (bisectChildren_ne_empty_iff b.1).mp h₂.2.1,
      (bisectChildren_ne_empty_iff b.2).mp h₂.2.2⟩
  · rfl

/-- Membership characterization for `blockChildren`. -/
theorem mem_blockChildren_iff {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b c : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax} :
    c ∈ blockChildren B η b ↔
      ¬ ClusterTree.Box.IsAdmissible η (b.1.boxOf B) (b.2.boxOf B) ∧
      b.1.level < lmax ∧ b.2.level < lmax ∧
      c.1 ∈ ClusterTree.bisectChildren b.1 ∧ c.2 ∈ ClusterTree.bisectChildren b.2 := by
  rw [blockChildren_def]
  split_ifs with h
  · simp only [Finset.mem_product]
    exact ⟨fun hc ↦ ⟨h.1, h.2.1, h.2.2, hc⟩, fun hc ↦ hc.2.2.2⟩
  · simp only [Finset.notMem_empty, false_iff, not_and]
    intro hna h1 h2 _ _
    exact h ⟨hna, h1, h2⟩

/-- Characterization of when `blockChildren B η b` is empty: either `b` is `η`-admissible, or
at least one component is at depth `lmax` (no spatial bisection children). -/
theorem blockChildren_eq_empty_iff {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax} :
    blockChildren B η b = ∅ ↔
      ClusterTree.Box.IsAdmissible η (b.1.boxOf B) (b.2.boxOf B) ∨
        lmax ≤ b.1.level ∨ lmax ≤ b.2.level := by
  rw [blockChildren_def]
  split_ifs with h
  · have h1 : (ClusterTree.bisectChildren b.1).Nonempty := by
      refine ⟨⟨b.1.level + 1, h.2.1, Fin.snoc b.1.path (fun _ ↦ 0)⟩, ?_⟩
      rw [ClusterTree.mem_bisectChildren_iff]
      exact ⟨h.2.1, fun _ ↦ 0, rfl⟩
    have h2 : (ClusterTree.bisectChildren b.2).Nonempty := by
      refine ⟨⟨b.2.level + 1, h.2.2, Fin.snoc b.2.path (fun _ ↦ 0)⟩, ?_⟩
      rw [ClusterTree.mem_bisectChildren_iff]
      exact ⟨h.2.2, fun _ ↦ 0, rfl⟩
    have hne : (ClusterTree.bisectChildren b.1 ×ˢ ClusterTree.bisectChildren b.2).Nonempty :=
      h1.product h2
    refine ⟨fun heq ↦ absurd heq hne.ne_empty, fun hor ↦ ?_⟩
    rcases hor with hadm | hle1 | hle2
    · exact absurd hadm h.1
    · omega
    · omega
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    by_contra hnot
    push Not at hnot
    exact h ⟨hnot.1, hnot.2.1, hnot.2.2⟩

/-- Symmetry of `blockChildren` under `Prod.swap`. -/
theorem mem_blockChildren_swap {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b c : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax} :
    c.swap ∈ blockChildren B η b.swap ↔ c ∈ blockChildren B η b := by
  simp only [mem_blockChildren_iff, Prod.fst_swap, Prod.snd_swap,
    ClusterTree.Box.isAdmissible_comm]
  tauto

private lemma ancestor_of_mem_bisectChildren {d lmax : ℕ}
    {p τ : ClusterTree.DyadicNode d lmax} (hmem : τ ∈ ClusterTree.bisectChildren p)
    {k : ℕ} (hk : k ≤ p.level) (hk' : k ≤ τ.level) :
    τ.ancestor k hk' = p.ancestor k hk := by
  rw [ClusterTree.mem_bisectChildren_iff] at hmem
  obtain ⟨_, c, rfl⟩ := hmem
  refine ClusterTree.DyadicNode.ext rfl fun j ↦ ?_
  have hcast : Fin.castLE hk' j = (Fin.castLE hk (Fin.cast rfl j)).castSucc := Fin.ext rfl
  change (Fin.snoc (α := fun _ ↦ Fin d → Fin 2) p.path c) (Fin.castLE hk' j) =
    p.path (Fin.castLE hk (Fin.cast rfl j))
  rw [hcast, Fin.snoc_castSucc]

/-- Parent-to-child closure of `blockTreeNodes` under `blockChildren`. -/
theorem blockTreeNodes_child_mem {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b c : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb : b ∈ blockTreeNodes B η) (hc : c ∈ blockChildren B η b) :
    c ∈ blockTreeNodes B η := by
  rw [mem_blockChildren_iff] at hc
  obtain ⟨hna, _, _, hc1, hc2⟩ := hc
  rw [mem_blockTreeNodes_iff] at hb ⊢
  have hlev1 : c.1.level = b.1.level + 1 := by
    obtain ⟨_, _, hc1_eq⟩ := ClusterTree.mem_bisectChildren_iff.mp hc1
    rw [hc1_eq]
  have hlev2 : c.2.level = b.2.level + 1 := by
    obtain ⟨_, _, hc2_eq⟩ := ClusterTree.mem_bisectChildren_iff.mp hc2
    rw [hc2_eq]
  rw [isBlockTreeNode_def]
  refine ⟨by rw [hlev1, hlev2, hb.level_eq], fun k hk₁ hk₂ ↦ ?_⟩
  have hle1 : k ≤ b.1.level := by rw [hlev1] at hk₁; omega
  have hle2 : k ≤ b.2.level := by rw [hlev2] at hk₂; omega
  rw [ancestor_of_mem_bisectChildren hc1 hle1 hk₁.le,
    ancestor_of_mem_bisectChildren hc2 hle2 hk₂.le]
  rcases eq_or_lt_of_le hle1 with rfl | hlt1
  · have heq2 : b.1.level = b.2.level := hb.level_eq
    have hanc1 : b.1.ancestor b.1.level hle1 = b.1 := ClusterTree.DyadicNode.ancestor_self b.1
    have hanc2 : b.2.ancestor b.1.level hle2 = b.2 := by
      have : b.2.ancestor b.1.level hle2 = b.2.ancestor b.2.level le_rfl :=
        ClusterTree.DyadicNode.ext heq2 fun j ↦ rfl
      rw [this, ClusterTree.DyadicNode.ancestor_self]
    rw [hanc1, hanc2]
    exact hna
  · have hlt2 : k < b.2.level := hb.level_eq ▸ hlt1
    exact hb.not_admissible_ancestor hlt1 hlt2

/-- Every non-root block cluster tree node has its parent pair in `blockTreeNodes B η` and
belongs to `blockChildren` of that parent pair. -/
theorem mem_blockChildren_parent_of_mem_blockTreeNodes {d lmax : ℕ} {B : ClusterTree.Box d}
    {η : ℝ} {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb : b ∈ blockTreeNodes B η) (hpos : 0 < b.1.level) :
    let p1 := b.1.ancestor (b.1.level - 1) (Nat.sub_le _ 1)
    let p2 := b.2.ancestor (b.2.level - 1) (Nat.sub_le _ 1)
    (p1, p2) ∈ blockTreeNodes B η ∧ b ∈ blockChildren B η (p1, p2) := by
  intro p1 p2
  rw [mem_blockTreeNodes_iff] at hb
  have hlev : b.1.level = b.2.level := hb.level_eq
  have hpos2 : 0 < b.2.level := hlev ▸ hpos
  have hp2_eq : p2 = b.2.ancestor (b.1.level - 1) (by omega) :=
    ClusterTree.DyadicNode.ext (by simp [p2, hlev]) fun j ↦ rfl
  have hp : isBlockTreeNode B η p1 p2 := by
    rw [hp2_eq]
    exact hb.ancestor (Nat.sub_le _ 1) (by omega)
  refine ⟨mem_blockTreeNodes_iff.mpr hp, ?_⟩
  rw [mem_blockChildren_iff]
  have hna : ¬ ClusterTree.Box.IsAdmissible η (p1.boxOf B) (p2.boxOf B) := by
    have hlt1 : b.1.level - 1 < b.1.level := Nat.sub_lt hpos one_pos
    have h1 := hb.not_admissible_ancestor hlt1 (hlev ▸ hlt1)
    rwa [hp2_eq]
  have hlt1 : p1.level < lmax := by
    simp only [p1, ClusterTree.DyadicNode.ancestor_level]
    have := b.1.le_lmax
    omega
  have hlt2 : p2.level < lmax := by
    simp only [p2, ClusterTree.DyadicNode.ancestor_level]
    have := b.2.le_lmax
    omega
  have hc1 : b.1 ∈ ClusterTree.bisectChildren p1 :=
    ClusterTree.bisectParent_some_iff.mp (ClusterTree.bisectParent_of_pos hpos)
  have hc2 : b.2 ∈ ClusterTree.bisectChildren p2 :=
    ClusterTree.bisectParent_some_iff.mp (ClusterTree.bisectParent_of_pos hpos2)
  exact ⟨hna, hlt1, hlt2, hc1, hc2⟩

/-- Inductive reachability from `(DyadicNode.root d lmax, DyadicNode.root d lmax)` under
recursive expansion by `blockChildren`. -/
inductive BlockReachable {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax → Prop
  | root : BlockReachable B η
      (ClusterTree.DyadicNode.root d lmax, ClusterTree.DyadicNode.root d lmax)
  | child {p c : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax} :
      BlockReachable B η p → c ∈ blockChildren B η p → BlockReachable B η c

/-- Exact equivalence between membership in `blockTreeNodes B η` and recursive reachability from
`(DyadicNode.root d lmax, DyadicNode.root d lmax)` under `blockChildren`. -/
theorem mem_blockTreeNodes_iff_reachable {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ)
    (b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :
    b ∈ blockTreeNodes B η ↔ BlockReachable B η b := by
  constructor
  · suffices h : ∀ l : ℕ, ∀ σ τ : ClusterTree.DyadicNode d lmax,
        σ.level = l → (σ, τ) ∈ blockTreeNodes B η → BlockReachable B η (σ, τ) from
      fun hb ↦ h b.1.level b.1 b.2 rfl hb
    intro l
    induction l with
    | zero =>
      intro σ τ hσ hb
      have hτ : τ.level = 0 := (level_eq_of_mem_blockTreeNodes hb).symm.trans hσ
      rw [ClusterTree.DyadicNode.eq_root_of_level_zero hσ,
        ClusterTree.DyadicNode.eq_root_of_level_zero hτ]
      exact BlockReachable.root
    | succ l ih =>
      intro σ τ hσ hb
      have hpos : 0 < σ.level := by omega
      obtain ⟨hp_mem, hc_mem⟩ := mem_blockChildren_parent_of_mem_blockTreeNodes hb hpos
      have hlev_p : (σ.ancestor (σ.level - 1) (Nat.sub_le _ 1)).level = l := by
        simp [hσ]
      exact BlockReachable.child (ih _ _ hlev_p hp_mem) hc_mem
  · intro hreach
    induction hreach with
    | root => exact root_mem_blockTreeNodes B η
    | child _ hc ih => exact blockTreeNodes_child_mem ih hc

end BlockTreeStructure

/-! ### 3. Leaves, Far-Field/Near-Field Decomposition, Symmetry, and Index Partition -/

section BlockLeavesAndPartition

/-- Finite set of leaf block clusters $L(\mathcal{T}_{I \times I})$ (nodes of `blockTreeNodes`
with empty `blockChildren`). -/
noncomputable def blockLeaves {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    Finset (ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :=
  @Finset.filter _ (fun b ↦ blockChildren B η b = ∅) (Classical.decPred _) (blockTreeNodes B η)

/-- Definitional expansion of `blockLeaves`. -/
theorem blockLeaves_def {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    blockLeaves B η =
      @Finset.filter (ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax)
        (fun b ↦ blockChildren B η b = ∅) (Classical.decPred _) (blockTreeNodes B η) := by rfl

/-- Membership characterization for `blockLeaves`. -/
@[simp, grind =]
theorem mem_blockLeaves_iff {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax} :
    b ∈ blockLeaves B η ↔ b ∈ blockTreeNodes B η ∧ blockChildren B η b = ∅ := by
  rw [blockLeaves_def]
  simp

/-- Level/admissibility characterization of `blockLeaves`. -/
theorem mem_blockLeaves_iff_admissible_or_level {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax} :
    b ∈ blockLeaves B η ↔
      b ∈ blockTreeNodes B η ∧
        (ClusterTree.Box.IsAdmissible η (b.1.boxOf B) (b.2.boxOf B) ∨
          (b.1.level = lmax ∧ b.2.level = lmax)) := by
  rw [mem_blockLeaves_iff, blockChildren_eq_empty_iff]
  constructor
  · rintro ⟨hb, hadm | h1 | h2⟩
    · exact ⟨hb, Or.inl hadm⟩
    · have hlev := level_eq_of_mem_blockTreeNodes hb
      have hle1 := b.1.le_lmax
      have hle2 := b.2.le_lmax
      exact ⟨hb, Or.inr ⟨by omega, by omega⟩⟩
    · have hlev := level_eq_of_mem_blockTreeNodes hb
      have hle1 := b.1.le_lmax
      have hle2 := b.2.le_lmax
      exact ⟨hb, Or.inr ⟨by omega, by omega⟩⟩
  · rintro ⟨hb, hadm | ⟨h1, h2⟩⟩
    · exact ⟨hb, Or.inl hadm⟩
    · exact ⟨hb, Or.inr (Or.inl h1.ge)⟩

/-- Every leaf block belongs to `blockTreeNodes`. -/
theorem blockLeaves_subset_blockTreeNodes {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    blockLeaves (lmax := lmax) B η ⊆ blockTreeNodes B η := by
  intro b hb
  exact (mem_blockLeaves_iff.mp hb).1

/-- Symmetry of `blockLeaves` under `Prod.swap`. -/
theorem mem_blockLeaves_swap {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax} :
    b.swap ∈ blockLeaves B η ↔ b ∈ blockLeaves B η := by
  simp only [mem_blockLeaves_iff, mem_blockTreeNodes_swap, blockChildren_eq_empty_iff,
    Prod.fst_swap, Prod.snd_swap, ClusterTree.Box.isAdmissible_comm]
  tauto

/-- Far-field block clusters $A_{\mathcal{T}_{I \times I}} =
\{\sigma \times \tau \in L(\mathcal{T}_{I \times I}) : \sigma, \tau \text{ admissible}\}$. -/
noncomputable def farFieldBlocks {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    Finset (ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :=
  @Finset.filter _ (fun b ↦ ClusterTree.Box.IsAdmissible η (b.1.boxOf B) (b.2.boxOf B))
    (Classical.decPred _) (blockLeaves B η)

/-- Definitional expansion of `farFieldBlocks`. -/
theorem farFieldBlocks_def {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    farFieldBlocks B η =
      @Finset.filter (ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax)
        (fun b ↦ ClusterTree.Box.IsAdmissible η (b.1.boxOf B) (b.2.boxOf B))
        (Classical.decPred _) (blockLeaves B η) := by rfl

/-- Any admissible block tree node has empty `blockChildren` and lies in `farFieldBlocks`. -/
@[simp, grind =]
theorem mem_farFieldBlocks_iff {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax} :
    b ∈ farFieldBlocks B η ↔
      b ∈ blockTreeNodes B η ∧ ClusterTree.Box.IsAdmissible η (b.1.boxOf B) (b.2.boxOf B) := by
  rw [farFieldBlocks_def]
  simp only [Finset.mem_filter, mem_blockLeaves_iff, blockChildren_eq_empty_iff]
  exact ⟨fun ⟨⟨hb, _⟩, hadm⟩ ↦ ⟨hb, hadm⟩, fun ⟨hb, hadm⟩ ↦ ⟨⟨hb, Or.inl hadm⟩, hadm⟩⟩

/-- Every far-field block is a leaf of the block cluster tree. -/
theorem farFieldBlocks_subset_blockLeaves {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    farFieldBlocks (lmax := lmax) B η ⊆ blockLeaves B η := by
  intro b hb
  rw [mem_farFieldBlocks_iff] at hb
  rw [mem_blockLeaves_iff, blockChildren_eq_empty_iff]
  exact ⟨hb.1, Or.inl hb.2⟩

/-- Every far-field block belongs to `blockTreeNodes`. -/
theorem farFieldBlocks_subset_blockTreeNodes {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    farFieldBlocks (lmax := lmax) B η ⊆ blockTreeNodes B η :=
  (farFieldBlocks_subset_blockLeaves B η).trans (blockLeaves_subset_blockTreeNodes B η)

/-- Symmetry of `farFieldBlocks` under `Prod.swap`. -/
theorem mem_farFieldBlocks_swap {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax} :
    b.swap ∈ farFieldBlocks B η ↔ b ∈ farFieldBlocks B η := by
  simp only [mem_farFieldBlocks_iff, mem_blockTreeNodes_swap, Prod.fst_swap, Prod.snd_swap,
    ClusterTree.Box.isAdmissible_comm]

/-- Every far-field block cluster $\sigma \times \tau \in A_{\mathcal{T}_{I \times I}}$ satisfies
$\mathrm{level}(\sigma) = \mathrm{level}(\tau)$ (`main_draft.tex`, line 455). -/
theorem level_eq_of_mem_farFieldBlocks {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb : b ∈ farFieldBlocks B η) : b.1.level = b.2.level :=
  level_eq_of_mem_blockTreeNodes ((mem_farFieldBlocks_iff.mp hb).1)

/-- Near-field block clusters $D_{\mathcal{T}_{I \times I}} =
\{\sigma \times \tau \in L(\mathcal{T}_{I \times I}) : \sigma, \tau \text{ not admissible}\}$. -/
noncomputable def nearFieldBlocks {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    Finset (ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax) :=
  @Finset.filter _ (fun b ↦ ¬ ClusterTree.Box.IsAdmissible η (b.1.boxOf B) (b.2.boxOf B))
    (Classical.decPred _) (blockLeaves B η)

/-- Definitional expansion of `nearFieldBlocks`. -/
theorem nearFieldBlocks_def {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    nearFieldBlocks B η =
      @Finset.filter (ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax)
        (fun b ↦ ¬ ClusterTree.Box.IsAdmissible η (b.1.boxOf B) (b.2.boxOf B))
        (Classical.decPred _) (blockLeaves B η) := by rfl

/-- Membership characterization for `nearFieldBlocks`: inadmissible block tree nodes at leaf
depth `lmax`. -/
@[simp, grind =]
theorem mem_nearFieldBlocks_iff {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax} :
    b ∈ nearFieldBlocks B η ↔
      b ∈ blockTreeNodes B η ∧
        ¬ ClusterTree.Box.IsAdmissible η (b.1.boxOf B) (b.2.boxOf B) ∧
        b.1.level = lmax ∧ b.2.level = lmax := by
  rw [nearFieldBlocks_def]
  simp only [Finset.mem_filter, mem_blockLeaves_iff_admissible_or_level]
  constructor
  · rintro ⟨⟨hb, hadm | ⟨h1, h2⟩⟩, hna⟩
    · exact absurd hadm hna
    · exact ⟨hb, hna, h1, h2⟩
  · rintro ⟨hb, hna, h1, h2⟩
    exact ⟨⟨hb, Or.inr ⟨h1, h2⟩⟩, hna⟩

/-- Every near-field block is a leaf of the block cluster tree. -/
theorem nearFieldBlocks_subset_blockLeaves {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    nearFieldBlocks (lmax := lmax) B η ⊆ blockLeaves B η := by
  intro b hb
  rw [mem_nearFieldBlocks_iff] at hb
  rw [mem_blockLeaves_iff_admissible_or_level]
  exact ⟨hb.1, Or.inr ⟨hb.2.2.1, hb.2.2.2⟩⟩

/-- Every near-field block belongs to `blockTreeNodes`. -/
theorem nearFieldBlocks_subset_blockTreeNodes {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    nearFieldBlocks (lmax := lmax) B η ⊆ blockTreeNodes B η :=
  (nearFieldBlocks_subset_blockLeaves B η).trans (blockLeaves_subset_blockTreeNodes B η)

/-- Symmetry of `nearFieldBlocks` under `Prod.swap`. -/
theorem mem_nearFieldBlocks_swap {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax} :
    b.swap ∈ nearFieldBlocks B η ↔ b ∈ nearFieldBlocks B η := by
  simp only [mem_nearFieldBlocks_iff, mem_blockTreeNodes_swap, Prod.fst_swap, Prod.snd_swap,
    ClusterTree.Box.isAdmissible_comm]
  tauto

/-- Every near-field block cluster satisfies $D_{\mathcal{T}_{I \times I}} \subseteq
L(\mathcal{T}_I) \times L(\mathcal{T}_I)$ (`main_draft.tex`, line 454). -/
theorem nearFieldBlocks_subset_leaves {d lmax n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : ClusterTree.Box d} {η : ℝ}
    {b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb : b ∈ nearFieldBlocks B η) :
    b.1 ∈ (ClusterTree.bisectClusterTree lmax X B).leaves ∧
      b.2 ∈ (ClusterTree.bisectClusterTree lmax X B).leaves := by
  obtain ⟨_, _, h1, h2⟩ := mem_nearFieldBlocks_iff.mp hb
  rw [ClusterTree.leaves_bisectClusterTree]
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩

/-- The leaves of the block cluster tree partition into far-field and near-field blocks:
$L(\mathcal{T}_{I \times I}) = A_{\mathcal{T}_{I \times I}} \cup D_{\mathcal{T}_{I \times I}}$. -/
theorem blockLeaves_eq_union {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    blockLeaves (lmax := lmax) B η = farFieldBlocks B η ∪ nearFieldBlocks B η := by
  ext b
  simp only [Finset.mem_union, mem_farFieldBlocks_iff, mem_nearFieldBlocks_iff,
    mem_blockLeaves_iff_admissible_or_level]
  tauto

/-- Far-field and near-field block sets are disjoint:
$A_{\mathcal{T}_{I \times I}} \cap D_{\mathcal{T}_{I \times I}} = \emptyset$. -/
theorem disjoint_farField_nearField {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    Disjoint (farFieldBlocks (lmax := lmax) B η) (nearFieldBlocks B η) := by
  rw [Finset.disjoint_left]
  intro b hf hn
  rw [mem_farFieldBlocks_iff] at hf
  rw [mem_nearFieldBlocks_iff] at hn
  exact hn.2.1 hf.2

/-- Every pair of indices `(i, j)` whose points lie in `B.toSet` belongs to the index-set
rectangle $I_\sigma \times I_\tau$ of a unique block cluster leaf $\sigma \times \tau \in
L(\mathcal{T}_{I \times I})$. -/
theorem existsUnique_blockLeaf_mem_indexSet {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    {i j : Fin n} (hi : X i ∈ B.toSet) (hj : X j ∈ B.toSet) :
    ∃! b : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax,
      b ∈ blockLeaves B η ∧
        i ∈ (ClusterTree.bisectClusterTree lmax X B).indexSet b.1 ∧
        j ∈ (ClusterTree.bisectClusterTree lmax X B).indexSet b.2 := by
  classical
  let T := ClusterTree.bisectClusterTree lmax X B
  obtain ⟨pi, hpi, _⟩ := ClusterTree.Box.existsUnique_iterBisectMem lmax hi
  obtain ⟨pj, hpj, _⟩ := ClusterTree.Box.existsUnique_iterBisectMem lmax hj
  let σ₀ : ClusterTree.DyadicNode d lmax := ⟨lmax, le_rfl, pi⟩
  let τ₀ : ClusterTree.DyadicNode d lmax := ⟨lmax, le_rfl, pj⟩
  have hi₀ : i ∈ T.indexSet σ₀ := by
    rw [ClusterTree.bisectClusterTree_indexSet, ClusterTree.mem_bisectIndexSet]
    exact hpi
  have hj₀ : j ∈ T.indexSet τ₀ := by
    rw [ClusterTree.bisectClusterTree_indexSet, ClusterTree.mem_bisectIndexSet]
    exact hpj
  let S : Finset ℕ := (Finset.range (lmax + 1)).filter fun k ↦
    ∃ hk : k ≤ lmax, (σ₀.ancestor k hk, τ₀.ancestor k hk) ∈ blockTreeNodes B η
  have hS0 : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ lmax),
      Nat.zero_le lmax, ?_⟩
    simpa [ClusterTree.DyadicNode.ancestor_zero] using root_mem_blockTreeNodes B η
  let kstar : ℕ := S.max' ⟨0, hS0⟩
  have hkstar_mem : kstar ∈ S := Finset.max'_mem S ⟨0, hS0⟩
  obtain ⟨hkstar_le, hanc_mem⟩ := (Finset.mem_filter.mp hkstar_mem).2
  let bstar : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax :=
    (σ₀.ancestor kstar hkstar_le, τ₀.ancestor kstar hkstar_le)
  have hbstar_leaf : bstar ∈ blockLeaves B η := by
    by_contra hnot
    have hchildren_ne : blockChildren B η bstar ≠ ∅ := by
      intro hempty
      exact hnot (mem_blockLeaves_iff.mpr ⟨hanc_mem, hempty⟩)
    have hcond : ¬ ClusterTree.Box.IsAdmissible η (bstar.1.boxOf B) (bstar.2.boxOf B) ∧
        bstar.1.level < lmax ∧ bstar.2.level < lmax := by
      by_contra hneg
      apply hchildren_ne
      rw [blockChildren_eq_empty_iff]
      by_cases hadm : ClusterTree.Box.IsAdmissible η (bstar.1.boxOf B) (bstar.2.boxOf B)
      · exact Or.inl hadm
      · by_cases hl1 : bstar.1.level < lmax
        · by_cases hl2 : bstar.2.level < lmax
          · exact absurd ⟨hadm, hl1, hl2⟩ hneg
          · exact Or.inr (Or.inr (not_lt.mp hl2))
        · exact Or.inr (Or.inl (not_lt.mp hl1))
    have hkstar_lt : kstar < lmax := by simpa [bstar] using hcond.2.1
    have hsucc_le : kstar + 1 ≤ lmax := hkstar_lt
    let bnext : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax :=
      (σ₀.ancestor (kstar + 1) hsucc_le, τ₀.ancestor (kstar + 1) hsucc_le)
    have hbnext_child : bnext ∈ blockChildren B η bstar := by
      rw [mem_blockChildren_iff]
      refine ⟨hcond.1, hcond.2.1, hcond.2.2, ?_, ?_⟩
      · rw [← ClusterTree.bisectParent_some_iff]
        exact ClusterTree.bisectParent_ancestor_succ σ₀ hsucc_le
      · rw [← ClusterTree.bisectParent_some_iff]
        exact ClusterTree.bisectParent_ancestor_succ τ₀ hsucc_le
    have hbnext_mem : bnext ∈ blockTreeNodes B η :=
      blockTreeNodes_child_mem hanc_mem hbnext_child
    have hsucc_in_S : kstar + 1 ∈ S :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hsucc_le), hsucc_le, hbnext_mem⟩
    have hle_max : kstar + 1 ≤ kstar := Finset.le_max' S (kstar + 1) hsucc_in_S
    omega
  have hi_star : i ∈ T.indexSet bstar.1 :=
    ClusterTree.indexSet_subset_ancestor X B σ₀ kstar hkstar_le hi₀
  have hj_star : j ∈ T.indexSet bstar.2 :=
    ClusterTree.indexSet_subset_ancestor X B τ₀ kstar hkstar_le hj₀
  refine ⟨bstar, ⟨hbstar_leaf, hi_star, hj_star⟩, ?_⟩
  rintro b ⟨hb_leaf, hi_b, hj_b⟩
  have hb_node : b ∈ blockTreeNodes B η := (mem_blockLeaves_iff.mp hb_leaf).1
  have hlev_eq : b.1.level = b.2.level := level_eq_of_mem_blockTreeNodes hb_node
  let k := b.1.level
  have hk_le : k ≤ lmax := b.1.le_lmax
  have hi_anc : i ∈ T.indexSet (σ₀.ancestor k hk_le) :=
    ClusterTree.indexSet_subset_ancestor X B σ₀ k hk_le hi₀
  have hj_anc : j ∈ T.indexSet (τ₀.ancestor k hk_le) :=
    ClusterTree.indexSet_subset_ancestor X B τ₀ k hk_le hj₀
  have hb1 : b.1 = σ₀.ancestor k hk_le := by
    by_contra hne
    have hdisj := T.disjoint_indexSet_of_same_level
      (by simp [T, k] : T.level b.1 = T.level (σ₀.ancestor k hk_le)) hne
    exact Finset.disjoint_left.mp hdisj hi_b hi_anc
  have hb2 : b.2 = τ₀.ancestor k hk_le := by
    by_contra hne
    have hdisj := T.disjoint_indexSet_of_same_level
      (by simp [T, k, hlev_eq] : T.level b.2 = T.level (τ₀.ancestor k hk_le)) hne
    exact Finset.disjoint_left.mp hdisj hj_b hj_anc
  have hk_in_S : k ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), hk_le, ?_⟩
    have : (σ₀.ancestor k hk_le, τ₀.ancestor k hk_le) = b := Prod.ext hb1.symm hb2.symm
    rwa [this]
  have hk_le_kstar : k ≤ kstar := Finset.le_max' S k hk_in_S
  have hk_eq_kstar : k = kstar := by
    rcases eq_or_lt_of_le hk_le_kstar with h | hlt
    · exact h
    · exfalso
      have hna : ¬ ClusterTree.Box.IsAdmissible η (b.1.boxOf B) (b.2.boxOf B) := by
        have hlt1 : k < bstar.1.level := by simpa [bstar] using hlt
        have hlt2 : k < bstar.2.level := by simpa [bstar] using hlt
        have hanc_na := ((mem_blockTreeNodes_iff).mp hanc_mem).not_admissible_ancestor hlt1 hlt2
        have heq1 : bstar.1.ancestor k hlt1.le = b.1 := by
          rw [hb1]
          exact ClusterTree.DyadicNode.ancestor_ancestor σ₀ hlt.le hkstar_le
        have heq2 : bstar.2.ancestor k hlt2.le = b.2 := by
          rw [hb2]
          exact ClusterTree.DyadicNode.ancestor_ancestor τ₀ hlt.le hkstar_le
        rwa [heq1, heq2] at hanc_na
      have hlt_lmax1 : b.1.level < lmax := lt_of_lt_of_le hlt hkstar_le
      have hlt_lmax2 : b.2.level < lmax := hlev_eq ▸ hlt_lmax1
      have hne_empty : blockChildren B η b ≠ ∅ := by
        intro heq
        rw [blockChildren_eq_empty_iff] at heq
        rcases heq with hadm | hle1 | hle2
        · exact hna hadm
        · omega
        · omega
      exact hne_empty (mem_blockLeaves_iff.mp hb_leaf).2
  apply Prod.ext
  · rw [hb1]
    exact ClusterTree.DyadicNode.ext (by simp [bstar, hk_eq_kstar]) fun j ↦ rfl
  · rw [hb2]
    exact ClusterTree.DyadicNode.ext (by simp [bstar, hk_eq_kstar]) fun j ↦ rfl

/-- Distinct leaves of the block cluster tree carry disjoint index-set rectangles
$I_{\sigma_1} \times I_{\tau_1}$ and $I_{\sigma_2} \times I_{\tau_2}$. -/
theorem disjoint_blockLeaves_indexSet {d lmax n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    {b₁ b₂ : ClusterTree.DyadicNode d lmax × ClusterTree.DyadicNode d lmax}
    (hb₁ : b₁ ∈ blockLeaves B η) (hb₂ : b₂ ∈ blockLeaves B η) (hne : b₁ ≠ b₂) :
    Disjoint
      ((ClusterTree.bisectClusterTree lmax X B).indexSet b₁.1 ×ˢ
        (ClusterTree.bisectClusterTree lmax X B).indexSet b₁.2)
      ((ClusterTree.bisectClusterTree lmax X B).indexSet b₂.1 ×ˢ
        (ClusterTree.bisectClusterTree lmax X B).indexSet b₂.2) := by
  rw [Finset.disjoint_left]
  rintro ⟨i, j⟩ hp₁ hp₂
  simp only [Finset.mem_product] at hp₁ hp₂
  have hiB : X i ∈ B.toSet :=
    (b₁.1.boxOf_toSet_subset B) (ClusterTree.mem_boxOf_of_mem_indexSet hp₁.1)
  have hjB : X j ∈ B.toSet :=
    (b₁.2.boxOf_toSet_subset B) (ClusterTree.mem_boxOf_of_mem_indexSet hp₁.2)
  obtain ⟨b, _, hb_uniq⟩ := existsUnique_blockLeaf_mem_indexSet X B η hiB hjB
  have h1 : b₁ = b := hb_uniq b₁ ⟨hb₁, hp₁.1, hp₁.2⟩
  have h2 : b₂ = b := hb_uniq b₂ ⟨hb₂, hp₂.1, hp₂.2⟩
  exact hne (h1.trans h2.symm)

end BlockLeavesAndPartition

/-! ### 4. Sparsity Constant and Grasedyck–Hackbusch Upper Bound -/

section SparsityConstant

/-- Partner clusters `τ ∈ 𝒯_I` paired with `σ` inside the block cluster tree `𝒯_{I × I}`. -/
noncomputable def blockPartners {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ)
    (σ : ClusterTree.DyadicNode d lmax) : Finset (ClusterTree.DyadicNode d lmax) :=
  @Finset.filter _ (fun τ ↦ (σ, τ) ∈ blockTreeNodes B η) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `blockPartners`. -/
theorem blockPartners_def {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ)
    (σ : ClusterTree.DyadicNode d lmax) :
    blockPartners B η σ =
      @Finset.filter (ClusterTree.DyadicNode d lmax)
        (fun τ ↦ (σ, τ) ∈ blockTreeNodes B η) (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `blockPartners`. -/
@[simp, grind =]
theorem mem_blockPartners_iff {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ}
    {σ τ : ClusterTree.DyadicNode d lmax} :
    τ ∈ blockPartners B η σ ↔ (σ, τ) ∈ blockTreeNodes B η := by
  rw [blockPartners_def]
  simp

/-- Sparsity constant $C_{\mathrm{sp}} = \max_{\sigma \in \mathcal{T}_I}
|\{\tau \in \mathcal{T}_I : \sigma \times \tau \in \mathcal{T}_{I \times I}\}|$
(`eqn:csp`). -/
noncomputable def sparsityConstant {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) : ℕ :=
  (Finset.univ : Finset (ClusterTree.DyadicNode d lmax)).sup fun σ ↦
    (blockPartners B η σ).card

/-- Definitional expansion of `sparsityConstant`. -/
theorem sparsityConstant_def {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ) :
    sparsityConstant (lmax := lmax) B η =
      (Finset.univ : Finset (ClusterTree.DyadicNode d lmax)).sup fun σ ↦
        (blockPartners B η σ).card := by rfl

/-- The number of block-tree partners of any cluster `σ` is at most `sparsityConstant B η`. -/
theorem card_blockPartners_le_sparsityConstant {d lmax : ℕ} (B : ClusterTree.Box d) (η : ℝ)
    (σ : ClusterTree.DyadicNode d lmax) :
    (blockPartners B η σ).card ≤ sparsityConstant (lmax := lmax) B η := by
  rw [sparsityConstant_def]
  exact Finset.le_sup (f := fun s ↦ (blockPartners B η s).card) (Finset.mem_univ σ)

/-- Upper bound characterization for `sparsityConstant`. -/
theorem sparsityConstant_le_iff {d lmax : ℕ} {B : ClusterTree.Box d} {η : ℝ} {C : ℕ} :
    sparsityConstant (lmax := lmax) B η ≤ C ↔
      ∀ σ : ClusterTree.DyadicNode d lmax, (blockPartners B η σ).card ≤ C := by
  rw [sparsityConstant_def, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

private lemma gridCoord_cast_eq {d lmax l : ℕ} {p : ClusterTree.DyadicNode d lmax}
    (hp : p.level = l) (k : Fin d) :
    ClusterTree.gridCoord (fun j : Fin l ↦ p.path (Fin.cast hp.symm j)) k =
      ClusterTree.gridCoord p.path k := by
  cases p with | mk lev hle path =>
  dsimp at hp
  subst hp
  rfl

private lemma eq_of_level_eq_of_gridCoord_eq {d lmax l : ℕ}
    {p₁ p₂ : ClusterTree.DyadicNode d lmax} (h₁ : p₁.level = l) (h₂ : p₂.level = l)
    (hcoord : ∀ k : Fin d,
      (ClusterTree.gridCoord p₁.path k : ℤ) = (ClusterTree.gridCoord p₂.path k : ℤ)) :
    p₁ = p₂ := by
  have hpath : (fun j : Fin l ↦ p₁.path (Fin.cast h₁.symm j)) =
      (fun j : Fin l ↦ p₂.path (Fin.cast h₂.symm j)) := by
    refine ClusterTree.gridCoord_injective d l (funext fun k ↦ ?_)
    dsimp only
    rw [gridCoord_cast_eq h₁ k, gridCoord_cast_eq h₂ k]
    exact Int.ofNat.inj (hcoord k)
  apply ClusterTree.DyadicNode.ext (h₁.trans h₂.symm)
  intro j
  have := congrFun hpath (Fin.cast h₁ j)
  simpa using this

private lemma int_sub_le_one_of_not_isAdmissible_cube {d lmax l : ℕ} (hd : 1 ≤ d)
    {α β : ℝ} (hle : α ≤ β) {pσ pτ : ClusterTree.DyadicNode d lmax}
    (hpσ : pσ.level = l) (hpτ : pτ.level = l)
    (hna : ¬ ClusterTree.Box.IsAdmissible (Real.sqrt d)
      (pσ.boxOf (ClusterTree.Box.cube α β hle d))
      (pτ.boxOf (ClusterTree.Box.cube α β hle d)))
    (k : Fin d) :
    (ClusterTree.gridCoord pτ.path k : ℤ) ∈
      Finset.Icc
        ((ClusterTree.gridCoord pσ.path k : ℤ) - 1)
        ((ClusterTree.gridCoord pσ.path k : ℤ) + 1) := by
  let B := ClusterTree.Box.cube α β hle d
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [ClusterTree.Box.isAdmissible_iff, not_le] at hna
  have hdiamσ : (pσ.boxOf B).diam = Real.sqrt d * ((β - α) / 2 ^ l) := by
    rw [ClusterTree.DyadicNode.diam_boxOf, ClusterTree.Box.diam_cube, hpσ]
    ring
  have hdiamτ : (pτ.boxOf B).diam = Real.sqrt d * ((β - α) / 2 ^ l) := by
    rw [ClusterTree.DyadicNode.diam_boxOf, ClusterTree.Box.diam_cube, hpτ]
    ring
  rw [hdiamσ, hdiamτ, max_self] at hna
  have hdist_lt : (pσ.boxOf B).dist (pτ.boxOf B) < (β - α) / 2 ^ l :=
    lt_of_mul_lt_mul_left hna hsqrt_pos.le
  set hl : ℝ := (β - α) / 2 ^ l
  have hl_pos : 0 < hl := (ClusterTree.Box.dist_nonneg _ _).trans_lt hdist_lt
  have hdist_sq : ∑ i : Fin d,
      ((max 0 ((pσ.boxOf B).lo i - (pτ.boxOf B).hi i)) ^ 2 +
        (max 0 ((pτ.boxOf B).lo i - (pσ.boxOf B).hi i)) ^ 2) < hl ^ 2 := by
    rw [ClusterTree.Box.dist_def] at hdist_lt
    exact (Real.sqrt_lt' hl_pos).mp hdist_lt
  have hterm_lt :
      (max 0 ((pσ.boxOf B).lo k - (pτ.boxOf B).hi k)) ^ 2 +
        (max 0 ((pτ.boxOf B).lo k - (pσ.boxOf B).hi k)) ^ 2 < hl ^ 2 := by
    have hsingle : (max 0 ((pσ.boxOf B).lo k - (pτ.boxOf B).hi k)) ^ 2 +
        (max 0 ((pτ.boxOf B).lo k - (pσ.boxOf B).hi k)) ^ 2 ≤
        ∑ i : Fin d, ((max 0 ((pσ.boxOf B).lo i - (pτ.boxOf B).hi i)) ^ 2 +
          (max 0 ((pτ.boxOf B).lo i - (pσ.boxOf B).hi i)) ^ 2) :=
      Finset.single_le_sum
        (f := fun i ↦ (max 0 ((pσ.boxOf B).lo i - (pτ.boxOf B).hi i)) ^ 2 +
          (max 0 ((pτ.boxOf B).lo i - (pσ.boxOf B).hi i)) ^ 2)
        (fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ k)
    exact lt_of_le_of_lt hsingle hdist_sq
  have hmax1 : max 0 ((pσ.boxOf B).lo k - (pτ.boxOf B).hi k) < hl := by
    have hsq1 : (max 0 ((pσ.boxOf B).lo k - (pτ.boxOf B).hi k)) ^ 2 < hl ^ 2 := by
      linarith [sq_nonneg (max 0 ((pτ.boxOf B).lo k - (pσ.boxOf B).hi k))]
    nlinarith [le_max_left (0 : ℝ) ((pσ.boxOf B).lo k - (pτ.boxOf B).hi k)]
  have hmax2 : max 0 ((pτ.boxOf B).lo k - (pσ.boxOf B).hi k) < hl := by
    have hsq2 : (max 0 ((pτ.boxOf B).lo k - (pσ.boxOf B).hi k)) ^ 2 < hl ^ 2 := by
      linarith [sq_nonneg (max 0 ((pσ.boxOf B).lo k - (pτ.boxOf B).hi k))]
    nlinarith [le_max_left (0 : ℝ) ((pτ.boxOf B).lo k - (pσ.boxOf B).hi k)]
  have hdiff1 : (pσ.boxOf B).lo k - (pτ.boxOf B).hi k < hl :=
    lt_of_le_of_lt (le_max_right _ _) hmax1
  have hdiff2 : (pτ.boxOf B).lo k - (pσ.boxOf B).hi k < hl :=
    lt_of_le_of_lt (le_max_right _ _) hmax2
  have h2σ : (2 : ℝ) ^ pσ.level = (2 : ℝ) ^ l := by rw [hpσ]
  have h2τ : (2 : ℝ) ^ pτ.level = (2 : ℝ) ^ l := by rw [hpτ]
  have hσ_lo : (pσ.boxOf B).lo k = α + (ClusterTree.gridCoord pσ.path k : ℝ) * hl := by
    rw [ClusterTree.DyadicNode.boxOf_def, ClusterTree.Box.iterBisect_cube_lo, h2σ]
  have hσ_hi : (pσ.boxOf B).hi k = α + ((ClusterTree.gridCoord pσ.path k : ℝ) + 1) * hl := by
    rw [ClusterTree.DyadicNode.boxOf_def, ClusterTree.Box.iterBisect_cube_hi, h2σ]
  have hτ_lo : (pτ.boxOf B).lo k = α + (ClusterTree.gridCoord pτ.path k : ℝ) * hl := by
    rw [ClusterTree.DyadicNode.boxOf_def, ClusterTree.Box.iterBisect_cube_lo, h2τ]
  have hτ_hi : (pτ.boxOf B).hi k = α + ((ClusterTree.gridCoord pτ.path k : ℝ) + 1) * hl := by
    rw [ClusterTree.DyadicNode.boxOf_def, ClusterTree.Box.iterBisect_cube_hi, h2τ]
  rw [hσ_lo, hτ_hi] at hdiff1
  rw [hτ_lo, hσ_hi] at hdiff2
  have hmul1 : ((ClusterTree.gridCoord pσ.path k : ℝ) -
      ((ClusterTree.gridCoord pτ.path k : ℝ) + 1)) * hl < 1 * hl := by linarith
  have hmul2 : ((ClusterTree.gridCoord pτ.path k : ℝ) -
      ((ClusterTree.gridCoord pσ.path k : ℝ) + 1)) * hl < 1 * hl := by linarith
  have hreal1 : (ClusterTree.gridCoord pσ.path k : ℝ) -
      (ClusterTree.gridCoord pτ.path k : ℝ) < 2 := by
    linarith [lt_of_mul_lt_mul_right hmul1 hl_pos.le]
  have hreal2 : (ClusterTree.gridCoord pτ.path k : ℝ) -
      (ClusterTree.gridCoord pσ.path k : ℝ) < 2 := by
    linarith [lt_of_mul_lt_mul_right hmul2 hl_pos.le]
  have hint1 : (ClusterTree.gridCoord pσ.path k : ℤ) <
      (ClusterTree.gridCoord pτ.path k : ℤ) + 2 := by
    have hr : ((ClusterTree.gridCoord pσ.path k : ℤ) : ℝ) <
        (((ClusterTree.gridCoord pτ.path k : ℤ) + 2 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_lt.mp hr
  have hint2 : (ClusterTree.gridCoord pτ.path k : ℤ) <
      (ClusterTree.gridCoord pσ.path k : ℤ) + 2 := by
    have hr : ((ClusterTree.gridCoord pτ.path k : ℤ) : ℝ) <
        (((ClusterTree.gridCoord pσ.path k : ℤ) + 2 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_lt.mp hr
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma card_inadmissible_cube_at_level_le {d lmax l : ℕ} (hd : 1 ≤ d)
    {α β : ℝ} (hle : α ≤ β) (pσ : ClusterTree.DyadicNode d lmax) (hpσ : pσ.level = l) :
    (@Finset.filter (ClusterTree.DyadicNode d lmax)
      (fun p ↦ p.level = l ∧ ¬ ClusterTree.Box.IsAdmissible (Real.sqrt d)
        (pσ.boxOf (ClusterTree.Box.cube α β hle d))
        (p.boxOf (ClusterTree.Box.cube α β hle d)))
      (Classical.decPred _) Finset.univ).card ≤ 3 ^ d := by
  classical
  let P := @Finset.filter (ClusterTree.DyadicNode d lmax)
    (fun p ↦ p.level = l ∧ ¬ ClusterTree.Box.IsAdmissible (Real.sqrt d)
      (pσ.boxOf (ClusterTree.Box.cube α β hle d))
      (p.boxOf (ClusterTree.Box.cube α β hle d)))
    (Classical.decPred _) Finset.univ
  let S : Finset (Fin d → ℤ) := Fintype.piFinset fun k : Fin d ↦
    Finset.Icc
      ((ClusterTree.gridCoord pσ.path k : ℤ) - 1)
      ((ClusterTree.gridCoord pσ.path k : ℤ) + 1)
  have hle_card : P.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn
      (fun p k ↦ (ClusterTree.gridCoord p.path k : ℤ)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      have hp' : p.level = l ∧ ¬ ClusterTree.Box.IsAdmissible (Real.sqrt d)
          (pσ.boxOf (ClusterTree.Box.cube α β hle d))
          (p.boxOf (ClusterTree.Box.cube α β hle d)) := by
        simpa [P] using hp
      rw [Fintype.mem_piFinset]
      intro k
      exact int_sub_le_one_of_not_isAdmissible_cube hd hle hpσ hp'.1 hp'.2 k
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe] at hp₁ hp₂
      have h1 : p₁.level = l := (by simpa [P] using hp₁ : p₁.level = l ∧ _).1
      have h2 : p₂.level = l := (by simpa [P] using hp₂ : p₂.level = l ∧ _).1
      exact eq_of_level_eq_of_gridCoord_eq h1 h2 (fun k ↦ congrFun heq k)
  have hScard : S.card = 3 ^ d := by
    simp only [S, Fintype.card_piFinset, Int.card_Icc]
    have hconst : ∀ k : Fin d,
        (((ClusterTree.gridCoord pσ.path k : ℤ) + 1 + 1 -
          ((ClusterTree.gridCoord pσ.path k : ℤ) - 1))).toNat = 3 := by
      intro k
      ring_nf
      decide
    simp [hconst]
  exact hScard ▸ hle_card

/-- Grasedyck–Hackbusch sparsity bound (`main_draft.tex`, line 478): for any uniform
$d$-dimensional hypercube `B = ClusterTree.Box.cube α β hle d` with `1 ≤ d` and admissibility
parameter `η = Real.sqrt d`, the sparsity constant satisfies $C_{\mathrm{sp}} \le 3^d \cdot 2^d$.
-/
theorem sparsityConstant_le_cube {d lmax : ℕ} (hd : 1 ≤ d) (α β : ℝ) (hle : α ≤ β) :
    sparsityConstant (lmax := lmax) (ClusterTree.Box.cube α β hle d) (Real.sqrt d) ≤
      3 ^ d * 2 ^ d := by
  let B := ClusterTree.Box.cube α β hle d
  rw [sparsityConstant_le_iff]
  intro σ
  cases hlev : σ.level with
  | zero =>
    have hsub : blockPartners B (Real.sqrt d) σ ⊆ {ClusterTree.DyadicNode.root d lmax} := by
      intro τ hτ
      rw [mem_blockPartners_iff] at hτ
      have hτ_lev : τ.level = 0 := (level_eq_of_mem_blockTreeNodes hτ).symm.trans hlev
      rw [Finset.mem_singleton]
      exact ClusterTree.DyadicNode.eq_root_of_level_zero hτ_lev
    have hcard1 : (blockPartners B (Real.sqrt d) σ).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    have hpow : 1 ≤ 3 ^ d * 2 ^ d := Nat.succ_le_of_lt (by positivity)
    exact hcard1.trans hpow
  | succ l =>
    have hl_lt : l < lmax := by
      have := σ.le_lmax
      omega
    let pσ := σ.ancestor l (by omega)
    let P := @Finset.filter (ClusterTree.DyadicNode d lmax)
      (fun p ↦ p.level = l ∧ ¬ ClusterTree.Box.IsAdmissible (Real.sqrt d)
        (pσ.boxOf B) (p.boxOf B))
      (Classical.decPred _) Finset.univ
    have hsub : blockPartners B (Real.sqrt d) σ ⊆ P.biUnion ClusterTree.bisectChildren := by
      intro τ hτ
      rw [mem_blockPartners_iff] at hτ
      have hτ_lev : τ.level = l + 1 := (level_eq_of_mem_blockTreeNodes hτ).symm.trans hlev
      have hposτ : 0 < τ.level := by omega
      let pτ := τ.ancestor l (by omega)
      have hpτ_anc : pτ = τ.ancestor (τ.level - 1) (Nat.sub_le _ 1) :=
        ClusterTree.DyadicNode.ext (by simp [pτ, hτ_lev]) fun j ↦ rfl
      have hmem_child : τ ∈ ClusterTree.bisectChildren pτ := by
        rw [hpτ_anc, ← ClusterTree.bisectParent_some_iff]
        exact ClusterTree.bisectParent_of_pos hposτ
      have hna : ¬ ClusterTree.Box.IsAdmissible (Real.sqrt d) (pσ.boxOf B) (pτ.boxOf B) :=
        (mem_blockTreeNodes_iff.mp hτ).not_admissible_ancestor
          (by dsimp only; omega) (by dsimp only; omega)
      have hpτ_mem : pτ ∈ P := by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨rfl, hna⟩
      exact Finset.mem_biUnion.mpr ⟨pτ, hpτ_mem, hmem_child⟩
    have hcard_le : (blockPartners B (Real.sqrt d) σ).card ≤
        (P.biUnion ClusterTree.bisectChildren).card := Finset.card_le_card hsub
    have hbi_le : (P.biUnion ClusterTree.bisectChildren).card ≤
        ∑ p ∈ P, (ClusterTree.bisectChildren p).card := Finset.card_biUnion_le
    have hsum_eq : ∑ p ∈ P, (ClusterTree.bisectChildren p).card = P.card * 2 ^ d := by
      calc
        ∑ p ∈ P, (ClusterTree.bisectChildren p).card
          = ∑ _ ∈ P, 2 ^ d := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ClusterTree.card_bisectChildren (hp.1 ▸ hl_lt)
        _ = P.card * 2 ^ d := by simp [smul_eq_mul]
    have hP_le : P.card ≤ 3 ^ d := card_inadmissible_cube_at_level_le hd hle pσ rfl
    calc
      (blockPartners B (Real.sqrt d) σ).card
        ≤ P.card * 2 ^ d := (hcard_le.trans hbi_le).trans_eq hsum_eq
      _ ≤ 3 ^ d * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) hP_le

/-- Convenience specialization of `sparsityConstant_le_cube` stated in terms of `defaultEta d`. -/
theorem sparsityConstant_le_cube_defaultEta {d lmax : ℕ} (hd : 1 ≤ d) (α β : ℝ) (hle : α ≤ β) :
    sparsityConstant (lmax := lmax) (ClusterTree.Box.cube α β hle d) (defaultEta d) ≤
      3 ^ d * 2 ^ d := by
  rw [defaultEta_def]
  exact sparsityConstant_le_cube hd α β hle

end SparsityConstant

end Papers.arxiv_2511_03109
