module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Aaron Sandel, David Wipf, Mihai
   Cucuringu, John Mitani, Gesine Reinert, "Learning to Fuse Temporal Proximity Networks: A Case
   Study in Chimpanzee Social Interactions", arXiv:2502.00302 (v3),
   https://arxiv.org/abs/2502.00302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Parametric Temporal Proximity Network Fusion (ProxFuse)

Formalization of the parametric multiplex proximity network fusion model, synthetic hierarchical
network decomposition, ProxFuse structural consistency objective, and smooth parameter
reparametrizations from Yixuan He, Aaron Sandel, David Wipf, Mihai Cucuringu, John Mitani, and
Gesine Reinert, *Learning to Fuse Temporal Proximity Networks: A Case Study in Chimpanzee Social
Interactions* (`arXiv:2502.00302v3`), under standard Lean axioms.

## Main declarations

- `cumWeight`, `cumWeight_zero`, `cumWeight_pos`, `cumWeight_mono`, `cumWeight_succ`: cumulative
  hierarchy combination weights and their monotonicity and recurrence properties.
- `layerAdj`, `fusedAdj`, `fusedAdj_nonneg`, `fusedAdj_isSymm`: single-layer and multiplex fused
  adjacency matrices, entrywise nonnegativity, and symmetry preservation.
- `synthLayerAdj`, `synthRawAdj`, `synthRawAdj_nonneg`, `fusedAdj_synth_eq`: synthetic
  hierarchical network decomposition and exact ground-truth adjacency recovery.
- `activeNodes`, `coexistingNodes`, `subAdj`, `rowVec`, `rowCosineSim`, `normWeightedDeg`:
  co-existing subnetworks, row cosine similarity, and normalized weighted node degrees.
- `stepSimilarityLoss`, `stepDegreeLoss`, `similarityLoss`, `degreeLoss`, `regLoss`,
  `proxFuseLoss`, `proxFuseLoss_nonneg`, `similarityLoss_eq_zero_of_smul`,
  `degreeLoss_eq_zero_of_smul`: ProxFuse objective components, nonnegativity, and invariance under
  positive scalar evolution of co-existing subnetworks.
- `softplus`, `invSoftplus`, `logistic`, `invLogistic`: smooth domain reparametrizations and
  mutual inverse identities on `(0, ∞)` and `(0, 1)`.

## Source correspondence

All references are to `main_arxiv.tex` (`arXiv:2502.00302v3`):

- Section 3 & Section 4 (`\label{eq:adj_t}`, lines 135–176): `cumWeight`, `layerAdj`, `fusedAdj`,
  `fusedAdj_nonneg`, `fusedAdj_isSymm`.
- Section 5 (`\label{sec:proposed_method}`, `\label{eq:loss_similarity}`, `\label{eq:loss_deg}`,
  `\label{eq:loss_reg}`, `\label{eq:total_loss}`, lines 179–211): `activeNodes`,
  `coexistingNodes`, `subAdj`, `rowCosineSim`, `normWeightedDeg`, `similarityLoss`, `degreeLoss`,
  `regLoss`, `proxFuseLoss`, `proxFuseLoss_nonneg`, `similarityLoss_eq_zero_of_smul`,
  `degreeLoss_eq_zero_of_smul`, `softplus`, `invSoftplus`, `logistic`, `invLogistic`.
- Appendix C.2 (`\label{app_sec:synthetic_generation}`, lines 551–581): `synthLayerAdj`,
  `synthRawAdj`, `synthRawAdj_nonneg`, `fusedAdj_synth_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2502_00302

open scoped BigOperators RealInnerProductSpace

/-! ### Parametric Multiplex Network Fusion -/

/-- Cumulative hierarchy weight `W_h = ∑_{j ≤ h} w_j` formed from nonnegative increment
parameters `w : Fin H → ℝ`. -/
def cumWeight {H : ℕ} (w : Fin H → ℝ) (h : Fin H) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ h), w j

/-- At the base hierarchy `0`, the cumulative weight equals the initial increment `w 0`. -/
@[simp]
theorem cumWeight_zero {H : ℕ} [NeZero H] (w : Fin H → ℝ) :
    cumWeight w 0 = w 0 := by
  simp [cumWeight, Finset.filter_eq']

/-- When `w 0 = 1` and all increments `w j` are nonnegative, every cumulative hierarchy weight
`cumWeight w h` is strictly positive. -/
theorem cumWeight_pos {H : ℕ} [NeZero H] (w : Fin H → ℝ) (hw0 : w 0 = 1) (hw : ∀ j, 0 ≤ w j)
    (h : Fin H) : 0 < cumWeight w h := by
  have hle : w 0 ≤ cumWeight w h := by
    unfold cumWeight
    exact Finset.single_le_sum (fun j _ ↦ hw j) (by simp)
  linarith

/-- Cumulative hierarchy weights are monotone nondecreasing when all increments are nonnegative. -/
theorem cumWeight_mono {H : ℕ} (w : Fin H → ℝ) (hw : ∀ j, 0 ≤ w j) {h₁ h₂ : Fin H}
    (hh : h₁ ≤ h₂) : cumWeight w h₁ ≤ cumWeight w h₂ := by
  unfold cumWeight
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ hw j)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.trans hh

/-- Advancing from hierarchy `h` to its successor inside `Fin H` adds the increment at `h + 1`. -/
theorem cumWeight_succ {H : ℕ} (w : Fin H → ℝ) (h : Fin H) (hh : h.1 + 1 < H) :
    cumWeight w ⟨h.1 + 1, hh⟩ = cumWeight w h + w ⟨h.1 + 1, hh⟩ := by
  let h' : Fin H := ⟨h.1 + 1, hh⟩
  have hnot : h' ∉ Finset.univ.filter (· ≤ h) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Fin.lt_def, h']
    omega
  have hsub : Finset.univ.filter (· ≤ h') = insert h' (Finset.univ.filter (· ≤ h)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_iff_val_le_val, Fin.ext_iff, h']
    omega
  rw [cumWeight, hsub, Finset.sum_insert hnot, add_comm]
  rfl

/-- Combined single-hierarchy adjacency matrix `A_raw + w_add • A_add` incorporating raw
interactions and weighted consecutive-occurrence increments. -/
def layerAdj {V : Type*} (A_raw A_add : Matrix V V ℝ) (w_add : ℝ) : Matrix V V ℝ :=
  A_raw + w_add • A_add

@[simp, grind =]
theorem layerAdj_apply {V : Type*} (A_raw A_add : Matrix V V ℝ) (w_add : ℝ) (i j : V) :
    layerAdj A_raw A_add w_add i j = A_raw i j + w_add * A_add i j := by
  simp [layerAdj]

/-- Fused multiplex network adjacency matrix `∑ h, cumWeight w h • layerAdj (A_raw h) (A_add h)
w_add` combining `H` proximity hierarchies. -/
def fusedAdj {V : Type*} {H : ℕ} (w : Fin H → ℝ) (w_add : ℝ)
    (A_raw A_add : Fin H → Matrix V V ℝ) : Matrix V V ℝ :=
  ∑ h : Fin H, cumWeight w h • layerAdj (A_raw h) (A_add h) w_add

@[simp, grind =]
theorem fusedAdj_apply {V : Type*} {H : ℕ} (w : Fin H → ℝ) (w_add : ℝ)
    (A_raw A_add : Fin H → Matrix V V ℝ) (i j : V) :
    fusedAdj w w_add A_raw A_add i j =
      ∑ h : Fin H, cumWeight w h * (A_raw h i j + w_add * A_add h i j) := by
  simp [fusedAdj, Matrix.sum_apply]

/-- Every entry of the fused network adjacency matrix is nonnegative whenever `w 0 = 1`, all
increments `w j` and `w_add` are nonnegative, and all raw and ancillary matrices are entrywise
nonnegative. -/
theorem fusedAdj_nonneg {V : Type*} {H : ℕ} [NeZero H] (w : Fin H → ℝ) (w_add : ℝ)
    (A_raw A_add : Fin H → Matrix V V ℝ) (hw0 : w 0 = 1) (hw : ∀ j, 0 ≤ w j)
    (hw_add : 0 ≤ w_add) (hraw : ∀ h i j, 0 ≤ A_raw h i j) (hadd : ∀ h i j, 0 ≤ A_add h i j)
    (i j : V) : 0 ≤ fusedAdj w w_add A_raw A_add i j := by
  rw [fusedAdj_apply]
  refine Finset.sum_nonneg fun h _ ↦ ?_
  have hcw : 0 ≤ cumWeight w h := le_of_lt (cumWeight_pos w hw0 hw h)
  have hlayer : 0 ≤ A_raw h i j + w_add * A_add h i j :=
    add_nonneg (hraw h i j) (mul_nonneg hw_add (hadd h i j))
  exact mul_nonneg hcw hlayer

/-- The fused network adjacency matrix is symmetric whenever every raw and ancillary layer
adjacency matrix is symmetric. -/
theorem fusedAdj_isSymm {V : Type*} {H : ℕ} (w : Fin H → ℝ) (w_add : ℝ)
    (A_raw A_add : Fin H → Matrix V V ℝ) (hraw : ∀ h, (A_raw h).IsSymm)
    (hadd : ∀ h, (A_add h).IsSymm) : (fusedAdj w w_add A_raw A_add).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fusedAdj_apply]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [(hraw h).apply j i, (hadd h).apply j i]

/-! ### Synthetic Hierarchical Network Decomposition -/

/-- Hierarchy-level combined adjacency matrix `synthLayerAdj A w layerIdx h` assigning each edge
`(i, j)` in bucket `h` the normalized weight `A i j / cumWeight w h`. -/
noncomputable def synthLayerAdj {V : Type*} {H : ℕ} (A : Matrix V V ℝ) (w : Fin H → ℝ)
    (layerIdx : V × V → Fin H) (h : Fin H) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if layerIdx (i, j) = h then A i j / cumWeight w h else 0

@[simp, grind =]
theorem synthLayerAdj_apply {V : Type*} {H : ℕ} (A : Matrix V V ℝ) (w : Fin H → ℝ)
    (layerIdx : V × V → Fin H) (h : Fin H) (i j : V) :
    synthLayerAdj A w layerIdx h i j =
      if layerIdx (i, j) = h then A i j / cumWeight w h else 0 :=
  rfl

/-- Synthetic raw adjacency matrix `synthLayerAdj A w layerIdx h - w_add • A_add h` obtained by
subtracting the scaled ancillary matrix from the normalized hierarchy adjacency matrix. -/
noncomputable def synthRawAdj {V : Type*} {H : ℕ} (A : Matrix V V ℝ) (w : Fin H → ℝ) (w_add : ℝ)
    (layerIdx : V × V → Fin H) (A_add : Fin H → Matrix V V ℝ) (h : Fin H) : Matrix V V ℝ :=
  synthLayerAdj A w layerIdx h - w_add • A_add h

@[simp, grind =]
theorem synthRawAdj_apply {V : Type*} {H : ℕ} (A : Matrix V V ℝ) (w : Fin H → ℝ) (w_add : ℝ)
    (layerIdx : V × V → Fin H) (A_add : Fin H → Matrix V V ℝ) (h : Fin H) (i j : V) :
    synthRawAdj A w w_add layerIdx A_add h i j =
      (if layerIdx (i, j) = h then A i j / cumWeight w h else 0) - w_add * A_add h i j := by
  simp [synthRawAdj]

/-- Every entry of the synthetic raw adjacency matrix is nonnegative when `w_add * A_add h i j`
does not exceed the normalized hierarchy entry. -/
theorem synthRawAdj_nonneg {V : Type*} {H : ℕ} (A : Matrix V V ℝ) (w : Fin H → ℝ) (w_add : ℝ)
    (layerIdx : V × V → Fin H) (A_add : Fin H → Matrix V V ℝ)
    (hA_add_le : ∀ h i j,
      w_add * A_add h i j ≤ if layerIdx (i, j) = h then A i j / cumWeight w h else 0)
    (h : Fin H) (i j : V) :
    0 ≤ synthRawAdj A w w_add layerIdx A_add h i j := by
  rw [synthRawAdj_apply]
  exact sub_nonneg.mpr (hA_add_le h i j)

/-- Fusing the synthetic raw and ancillary layers with weights `(w, w_add)` recovers the exact
ground-truth target adjacency matrix `A`. -/
theorem fusedAdj_synth_eq {V : Type*} {H : ℕ} [NeZero H] (A : Matrix V V ℝ) (w : Fin H → ℝ)
    (w_add : ℝ) (layerIdx : V × V → Fin H) (A_add : Fin H → Matrix V V ℝ) (hw0 : w 0 = 1)
    (hw : ∀ j, 0 ≤ w j) :
    fusedAdj w w_add (synthRawAdj A w w_add layerIdx A_add) A_add = A := by
  ext i j
  rw [fusedAdj_apply]
  have hterm : ∀ h : Fin H,
      cumWeight w h * (synthRawAdj A w w_add layerIdx A_add h i j + w_add * A_add h i j) =
        if layerIdx (i, j) = h then A i j else 0 := by
    intro h
    rw [synthRawAdj_apply, sub_add_cancel]
    split_ifs with hidx
    · exact mul_div_cancel₀ _ (ne_of_gt (cumWeight_pos w hw0 hw h))
    · ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single (layerIdx (i, j))]
  · simp
  · intro h _ hne
    exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hne heq.symm)
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-! ### ProxFuse Loss Function and Scale Invariance -/

/-- Set of active (non-isolated) nodes having at least one nonzero outgoing edge weight in `A`. -/
noncomputable def activeNodes {V : Type*} [Fintype V] (A : Matrix V V ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ j, A i j ≠ 0

/-- Set of nodes that are simultaneously active in both adjacency matrices `A₁` and `A₂`. -/
noncomputable def coexistingNodes {V : Type*} [Fintype V]
    (A₁ A₂ : Matrix V V ℝ) : Finset V := by
  classical
  exact activeNodes A₁ ∩ activeNodes A₂

/-- Principal submatrix of `A` induced by the finite node subset `N`. -/
def subAdj {V : Type*} (A : Matrix V V ℝ) (N : Finset V) : Matrix N N ℝ :=
  fun i j ↦ A i.1 j.1

@[simp, grind =]
theorem subAdj_apply {V : Type*} (A : Matrix V V ℝ) (N : Finset V) (i j : N) :
    subAdj A N i j = A i.1 j.1 :=
  rfl

/-- Row `i` of `M` viewed as a feature vector in `EuclideanSpace ℝ N`. -/
def rowVec {N : Type*} (M : Matrix N N ℝ) (i : N) : EuclideanSpace ℝ N :=
  (WithLp.equiv 2 (N → ℝ)).symm (M i)

private lemma rowVec_smul {N : Type*} (c : ℝ) (M : Matrix N N ℝ) (i : N) :
    rowVec (c • M) i = c • rowVec M i := by
  ext j
  rfl

/-- Cosine similarity `⟪rowVec M i, rowVec M j⟫ / (‖rowVec M i‖ * ‖rowVec M j‖)` between rows `i`
and `j` of `M`. -/
noncomputable def rowCosineSim {N : Type*} [Fintype N] (M : Matrix N N ℝ) (i j : N) : ℝ :=
  ⟪rowVec M i, rowVec M j⟫ / (‖rowVec M i‖ * ‖rowVec M j‖)

/-- Row cosine similarity is invariant under strictly positive scalar rescaling of the
adjacency matrix. -/
theorem rowCosineSim_smul {N : Type*} [Fintype N] {c : ℝ} (hc : 0 < c)
    (M : Matrix N N ℝ) (i j : N) :
    rowCosineSim (c • M) i j = rowCosineSim M i j := by
  simp only [rowCosineSim, rowVec_smul, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg (le_of_lt hc)]
  have hnum : c * (c * ⟪rowVec M i, rowVec M j⟫) = (c * c) * ⟪rowVec M i, rowVec M j⟫ := by
    ring
  have hden : c * ‖rowVec M i‖ * (c * ‖rowVec M j‖) =
      (c * c) * (‖rowVec M i‖ * ‖rowVec M j‖) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hc.ne' hc.ne')]

/-- Normalized weighted out-degree `(∑_j M i j) / (∑_{j, k} M j k)` of node `i` in `M`. -/
noncomputable def normWeightedDeg {N : Type*} [Fintype N] (M : Matrix N N ℝ) (i : N) : ℝ :=
  (∑ j : N, M i j) / (∑ j : N, ∑ k : N, M j k)

/-- Normalized weighted node degrees are invariant under any nonzero scalar rescaling of `M`. -/
theorem normWeightedDeg_smul {N : Type*} [Fintype N] {c : ℝ} (hc : c ≠ 0)
    (M : Matrix N N ℝ) (i : N) :
    normWeightedDeg (c • M) i = normWeightedDeg M i := by
  simp only [normWeightedDeg, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hc]

/-- Single-step pairwise cosine similarity discrepancy between `A₁` and `A₂` restricted to their
co-existing node set. -/
noncomputable def stepSimilarityLoss {V : Type*} [Fintype V]
    (A₁ A₂ : Matrix V V ℝ) : ℝ :=
  let N := coexistingNodes A₁ A₂
  ∑ i : N, ∑ j : N, (rowCosineSim (subAdj A₁ N) i j - rowCosineSim (subAdj A₂ N) i j) ^ 2

/-- Single-step normalized weighted degree discrepancy between `A₁` and `A₂` restricted to their
co-existing node set. -/
noncomputable def stepDegreeLoss {V : Type*} [Fintype V]
    (A₁ A₂ : Matrix V V ℝ) : ℝ :=
  let N := coexistingNodes A₁ A₂
  ∑ i : N, (normWeightedDeg (subAdj A₁ N) i - normWeightedDeg (subAdj A₂ N) i) ^ 2

/-- Time-averaged pairwise cosine similarity consistency loss across `T` consecutive time-step
transitions `t.castSucc ↦ t.succ`. -/
noncomputable def similarityLoss {V : Type*} [Fintype V] {T : ℕ}
    (A : Fin (T + 1) → Matrix V V ℝ) : ℝ :=
  (∑ t : Fin T, stepSimilarityLoss (A t.castSucc) (A t.succ)) / (T : ℝ)

/-- Time-averaged normalized weighted degree consistency loss across `T` consecutive time-step
transitions `t.castSucc ↦ t.succ`. -/
noncomputable def degreeLoss {V : Type*} [Fintype V] {T : ℕ}
    (A : Fin (T + 1) → Matrix V V ℝ) : ℝ :=
  (∑ t : Fin T, stepDegreeLoss (A t.castSucc) (A t.succ)) / (T : ℝ)

/-- Squared `ℓ₂` regularization penalty `(w_add^2 + ∑_{h > 0} (w h)^2) / H` on the learnable
hierarchy increments and consecutive-occurrence weight. -/
noncomputable def regLoss {H : ℕ} (w : Fin H → ℝ) (w_add : ℝ) : ℝ :=
  (w_add ^ 2 + ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ 0 < (h : ℕ)), (w h) ^ 2) / (H : ℝ)

/-- Total weighted ProxFuse objective `α₁ * similarityLoss A + α₂ * degreeLoss A +
α₃ * regLoss w w_add`. -/
noncomputable def proxFuseLoss {V : Type*} [Fintype V] {T H : ℕ}
    (α₁ α₂ α₃ : ℝ) (A : Fin (T + 1) → Matrix V V ℝ) (w : Fin H → ℝ) (w_add : ℝ) : ℝ :=
  α₁ * similarityLoss A + α₂ * degreeLoss A + α₃ * regLoss w w_add

/-- Single-step similarity loss is always nonnegative. -/
theorem stepSimilarityLoss_nonneg {V : Type*} [Fintype V] (A₁ A₂ : Matrix V V ℝ) :
    0 ≤ stepSimilarityLoss A₁ A₂ := by
  unfold stepSimilarityLoss
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- Single-step degree loss is always nonnegative. -/
theorem stepDegreeLoss_nonneg {V : Type*} [Fintype V] (A₁ A₂ : Matrix V V ℝ) :
    0 ≤ stepDegreeLoss A₁ A₂ := by
  unfold stepDegreeLoss
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Time-averaged similarity loss is always nonnegative. -/
theorem similarityLoss_nonneg {V : Type*} [Fintype V] {T : ℕ}
    (A : Fin (T + 1) → Matrix V V ℝ) : 0 ≤ similarityLoss A := by
  unfold similarityLoss
  exact div_nonneg (Finset.sum_nonneg fun t _ ↦ stepSimilarityLoss_nonneg _ _) (Nat.cast_nonneg T)

/-- Time-averaged degree loss is always nonnegative. -/
theorem degreeLoss_nonneg {V : Type*} [Fintype V] {T : ℕ}
    (A : Fin (T + 1) → Matrix V V ℝ) : 0 ≤ degreeLoss A := by
  unfold degreeLoss
  exact div_nonneg (Finset.sum_nonneg fun t _ ↦ stepDegreeLoss_nonneg _ _) (Nat.cast_nonneg T)

/-- Parameter regularization loss is always nonnegative. -/
theorem regLoss_nonneg {H : ℕ} (w : Fin H → ℝ) (w_add : ℝ) :
    0 ≤ regLoss w w_add := by
  unfold regLoss
  refine div_nonneg (add_nonneg (sq_nonneg w_add) ?_) (Nat.cast_nonneg H)
  exact Finset.sum_nonneg fun h _ ↦ sq_nonneg (w h)

/-- Total ProxFuse loss is nonnegative whenever the hyperparameters `α₁, α₂, α₃` are
nonnegative. -/
theorem proxFuseLoss_nonneg {V : Type*} [Fintype V] {T H : ℕ}
    {α₁ α₂ α₃ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃)
    (A : Fin (T + 1) → Matrix V V ℝ) (w : Fin H → ℝ) (w_add : ℝ) :
    0 ≤ proxFuseLoss α₁ α₂ α₃ A w w_add := by
  unfold proxFuseLoss
  exact add_nonneg
    (add_nonneg (mul_nonneg hα₁ (similarityLoss_nonneg A)) (mul_nonneg hα₂ (degreeLoss_nonneg A)))
    (mul_nonneg hα₃ (regLoss_nonneg w w_add))

/-- If the co-existing subnetwork at `A₂` is a strictly positive scalar multiple of that at `A₁`,
the single-step similarity loss vanishes identically. -/
theorem stepSimilarityLoss_eq_zero_of_smul {V : Type*} [Fintype V]
    (A₁ A₂ : Matrix V V ℝ) {c : ℝ} (hc : 0 < c)
    (hsmul : subAdj A₂ (coexistingNodes A₁ A₂) = c • subAdj A₁ (coexistingNodes A₁ A₂)) :
    stepSimilarityLoss A₁ A₂ = 0 := by
  unfold stepSimilarityLoss
  dsimp only
  rw [hsmul]
  simp [rowCosineSim_smul hc]

/-- If the co-existing subnetwork at `A₂` is a strictly positive scalar multiple of that at `A₁`,
the single-step degree loss vanishes identically. -/
theorem stepDegreeLoss_eq_zero_of_smul {V : Type*} [Fintype V]
    (A₁ A₂ : Matrix V V ℝ) {c : ℝ} (hc : 0 < c)
    (hsmul : subAdj A₂ (coexistingNodes A₁ A₂) = c • subAdj A₁ (coexistingNodes A₁ A₂)) :
    stepDegreeLoss A₁ A₂ = 0 := by
  unfold stepDegreeLoss
  dsimp only
  rw [hsmul]
  simp [normWeightedDeg_smul hc.ne']

/-- Under strictly positive scalar evolution on every consecutive co-existing subnetwork, the
time-averaged similarity loss vanishes. -/
theorem similarityLoss_eq_zero_of_smul {V : Type*} [Fintype V] {T : ℕ}
    (A : Fin (T + 1) → Matrix V V ℝ) (c : Fin T → ℝ) (hc : ∀ t, 0 < c t)
    (hsmul : ∀ t : Fin T,
      subAdj (A t.succ) (coexistingNodes (A t.castSucc) (A t.succ)) =
        c t • subAdj (A t.castSucc) (coexistingNodes (A t.castSucc) (A t.succ))) :
    similarityLoss A = 0 := by
  unfold similarityLoss
  have hsum : ∑ t : Fin T, stepSimilarityLoss (A t.castSucc) (A t.succ) = 0 :=
    Finset.sum_eq_zero fun t _ ↦
      stepSimilarityLoss_eq_zero_of_smul (A t.castSucc) (A t.succ) (hc t) (hsmul t)
  rw [hsum, zero_div]

/-- Under strictly positive scalar evolution on every consecutive co-existing subnetwork, the
time-averaged degree loss vanishes. -/
theorem degreeLoss_eq_zero_of_smul {V : Type*} [Fintype V] {T : ℕ}
    (A : Fin (T + 1) → Matrix V V ℝ) (c : Fin T → ℝ) (hc : ∀ t, 0 < c t)
    (hsmul : ∀ t : Fin T,
      subAdj (A t.succ) (coexistingNodes (A t.castSucc) (A t.succ)) =
        c t • subAdj (A t.castSucc) (coexistingNodes (A t.castSucc) (A t.succ))) :
    degreeLoss A = 0 := by
  unfold degreeLoss
  have hsum : ∑ t : Fin T, stepDegreeLoss (A t.castSucc) (A t.succ) = 0 :=
    Finset.sum_eq_zero fun t _ ↦
      stepDegreeLoss_eq_zero_of_smul (A t.castSucc) (A t.succ) (hc t) (hsmul t)
  rw [hsum, zero_div]

/-! ### Smooth Parameter Reparametrizations -/

/-- Softplus map `x ↦ log (1 + exp x)` mapping `ℝ` onto `(0, ∞)` for unconstrained optimization of
positive hierarchy increments. -/
noncomputable def softplus (x : ℝ) : ℝ :=
  Real.log (1 + Real.exp x)

/-- Inverse softplus map `y ↦ log (exp y - 1)` defined on `(0, ∞)`. -/
noncomputable def invSoftplus (y : ℝ) : ℝ :=
  Real.log (Real.exp y - 1)

/-- Logistic sigmoid map `x ↦ 1 / (1 + exp (-x))` mapping `ℝ` onto `(0, 1)` for unconstrained
optimization of `w_add`. -/
noncomputable def logistic (x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-x))

/-- Logit (inverse logistic) map `y ↦ log (y / (1 - y))` defined on `(0, 1)`. -/
noncomputable def invLogistic (y : ℝ) : ℝ :=
  Real.log (y / (1 - y))

/-- Softplus takes strictly positive values on all of `ℝ`. -/
theorem softplus_pos (x : ℝ) : 0 < softplus x := by
  unfold softplus
  exact Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos x))

/-- `invSoftplus` is a left inverse to `softplus` on `ℝ`. -/
@[simp]
theorem invSoftplus_softplus (x : ℝ) : invSoftplus (softplus x) = x := by
  unfold invSoftplus softplus
  rw [Real.exp_log (add_pos zero_lt_one (Real.exp_pos x)), add_sub_cancel_left, Real.log_exp]

/-- `softplus` is a left inverse to `invSoftplus` on `(0, ∞)`. -/
theorem softplus_invSoftplus {y : ℝ} (hy : 0 < y) : softplus (invSoftplus y) = y := by
  unfold softplus invSoftplus
  have hexp : 0 < Real.exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
  rw [Real.exp_log hexp, add_sub_cancel, Real.log_exp]

/-- The logistic sigmoid takes values strictly in the open unit interval `(0, 1)`. -/
theorem logistic_mem_Ioo (x : ℝ) : logistic x ∈ Set.Ioo 0 1 := by
  unfold logistic
  have hden : 0 < 1 + Real.exp (-x) := add_pos zero_lt_one (Real.exp_pos (-x))
  refine ⟨div_pos zero_lt_one hden, ?_⟩
  rw [div_lt_one hden]
  exact lt_add_of_pos_right 1 (Real.exp_pos (-x))

/-- `invLogistic` is a left inverse to `logistic` on `ℝ`. -/
@[simp]
theorem invLogistic_logistic (x : ℝ) : invLogistic (logistic x) = x := by
  unfold invLogistic logistic
  have hden : 1 + Real.exp (-x) ≠ 0 := ne_of_gt (add_pos zero_lt_one (Real.exp_pos (-x)))
  have hexp : Real.exp (-x) ≠ 0 := Real.exp_ne_zero (-x)
  have hratio : (1 / (1 + Real.exp (-x))) / (1 - 1 / (1 + Real.exp (-x))) = Real.exp x := by
    rw [Real.exp_neg]
    field_simp [hden, hexp]
    ring
  rw [hratio, Real.log_exp]

/-- `logistic` is a left inverse to `invLogistic` on `(0, 1)`. -/
theorem logistic_invLogistic {y : ℝ} (hy : y ∈ Set.Ioo 0 1) : logistic (invLogistic y) = y := by
  unfold logistic invLogistic
  have hy0 : y ≠ 0 := ne_of_gt hy.1
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have hratio : 0 < y / (1 - y) := div_pos hy.1 hy1
  rw [Real.exp_neg, Real.exp_log hratio, inv_div]
  field_simp [hy0]
  ring

/-! ### Concrete Non-Vacuity Witness (`H = 2`, `V = Fin 3`, `T = 2`) -/

/-- Sample two-level hierarchy increment vector `[1, 2]` with base weight `1`. -/
def sampleWeights : Fin 2 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

/-- Sample symmetric `3 × 3` base raw adjacency matrices across two proximity hierarchies. -/
def sampleRawBase : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ
  | ⟨0, _⟩ => Matrix.of fun i j ↦ if i = j then 0 else 2
  | ⟨1, _⟩ => Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Sample symmetric `3 × 3` base ancillary adjacency matrices across two proximity hierarchies. -/
def sampleAddBase : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ
  | ⟨0, _⟩ => Matrix.of fun i j ↦ if i = j then 0 else 2
  | ⟨1, _⟩ => Matrix.of fun i j ↦ if i = j then 0 else 0

/-- Sample positive scale factors `[1, 2, 6]` across three time steps. -/
def sampleScale : Fin 3 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 6

/-- Evolving raw adjacency time series obtained by scaling `sampleRawBase` by `sampleScale t`. -/
def sampleRawSeries (t : Fin 3) (h : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  sampleScale t • sampleRawBase h

/-- Evolving ancillary adjacency time series obtained by scaling `sampleAddBase` by
`sampleScale t`. -/
def sampleAddSeries (t : Fin 3) (h : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  sampleScale t • sampleAddBase h

private lemma fusedAdj_smul {V : Type*} {H : ℕ} (w : Fin H → ℝ) (w_add c : ℝ)
    (A_raw A_add : Fin H → Matrix V V ℝ) :
    fusedAdj w w_add (fun h ↦ c • A_raw h) (fun h ↦ c • A_add h) =
      c • fusedAdj w w_add A_raw A_add := by
  ext i j
  simp only [fusedAdj_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  ring

/-- Concrete non-vacuity check on `H = 2` hierarchies, `V = Fin 3` nodes, and `T = 2`
transitions (`3` time steps) with positive scalar network growth (`1, 2, 6`): the fused
adjacency matrices are symmetric with strictly positive off-diagonal entries, and the total
ProxFuse objective with `(α₁, α₂, α₃) = (1, 1, 1/1000)` evaluates exactly to `17 / 8000`. -/
theorem concrete_nonvacuity_witness :
    let wAdd : ℝ := 1 / 2
    let A : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun t ↦ fusedAdj sampleWeights wAdd (sampleRawSeries t) (sampleAddSeries t)
    (∀ t, (A t).IsSymm) ∧
      A 0 0 1 = 6 ∧
      proxFuseLoss 1 1 (1 / 1000) A sampleWeights wAdd = 17 / 8000 := by
  intro wAdd A
  have hw0 : sampleWeights 0 = 1 := rfl
  have hsymm : ∀ t : Fin 3, (A t).IsSymm := by
    intro t
    refine fusedAdj_isSymm sampleWeights wAdd (sampleRawSeries t) (sampleAddSeries t) ?_ ?_
    · intro h
      ext i j
      fin_cases h <;> simp [sampleRawSeries, sampleRawBase, eq_comm]
    · intro h
      ext i j
      fin_cases h <;> simp [sampleAddSeries, sampleAddBase, eq_comm]
  have h01 : A 0 0 1 = 6 := by
    have hsucc : cumWeight sampleWeights 1 = cumWeight sampleWeights 0 + sampleWeights 1 :=
      cumWeight_succ sampleWeights 0 (by decide : (0 : Fin 2).1 + 1 < 2)
    have hcw1 : cumWeight sampleWeights 1 = 3 := by
      rw [hsucc, cumWeight_zero]
      norm_num [sampleWeights]
    dsimp only [A]
    rw [fusedAdj_apply, Fin.sum_univ_two, cumWeight_zero, hw0, hcw1]
    norm_num [sampleRawSeries, sampleAddSeries, sampleScale, sampleRawBase, sampleAddBase, wAdd]
  have hscaleNe : ∀ t : Fin 2, sampleScale t.castSucc ≠ 0 := by
    intro t
    fin_cases t <;> norm_num [sampleScale]
  have hstepScale : ∀ t : Fin 2,
      A t.succ = (sampleScale t.succ / sampleScale t.castSucc) • A t.castSucc := by
    intro t
    have hratio : sampleScale t.succ =
        (sampleScale t.succ / sampleScale t.castSucc) * sampleScale t.castSucc :=
      (div_mul_cancel₀ _ (hscaleNe t)).symm
    have hrawEq : sampleRawSeries t.succ =
        fun h ↦ (sampleScale t.succ / sampleScale t.castSucc) • sampleRawSeries t.castSucc h := by
      ext h : 1
      rw [sampleRawSeries, sampleRawSeries, ← mul_smul, ← hratio]
    have haddEq : sampleAddSeries t.succ =
        fun h ↦ (sampleScale t.succ / sampleScale t.castSucc) • sampleAddSeries t.castSucc h := by
      ext h : 1
      rw [sampleAddSeries, sampleAddSeries, ← mul_smul, ← hratio]
    dsimp only [A]
    rw [hrawEq, haddEq, fusedAdj_smul]
  have hscalePos : ∀ t : Fin 2, 0 < sampleScale t.succ / sampleScale t.castSucc := by
    intro t
    fin_cases t <;> norm_num [sampleScale]
  have hsubSmul : ∀ t : Fin 2,
      subAdj (A t.succ) (coexistingNodes (A t.castSucc) (A t.succ)) =
        (sampleScale t.succ / sampleScale t.castSucc) •
          subAdj (A t.castSucc) (coexistingNodes (A t.castSucc) (A t.succ)) := by
    intro t
    ext i j
    simp [hstepScale t]
  have hsim : similarityLoss A = 0 :=
    similarityLoss_eq_zero_of_smul A (fun t ↦ sampleScale t.succ / sampleScale t.castSucc)
      hscalePos hsubSmul
  have hdeg : degreeLoss A = 0 :=
    degreeLoss_eq_zero_of_smul A (fun t ↦ sampleScale t.succ / sampleScale t.castSucc)
      hscalePos hsubSmul
  have hreg : regLoss sampleWeights wAdd = 17 / 8 := by
    have hfilt : Finset.univ.filter (fun h : Fin 2 ↦ 0 < (h : ℕ)) = {1} := by
      ext h
      fin_cases h <;> simp
    simp only [regLoss, hfilt, Finset.sum_singleton]
    norm_num [sampleWeights, wAdd]
  refine ⟨hsymm, h01, ?_⟩
  rw [proxFuseLoss, hsim, hdeg, hreg]
  norm_num

end Papers.arxiv_2502_00302
