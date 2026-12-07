module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Trifonov, Ekaterina Muravleva,
   Ivan Oseledets, "Message-Passing GNNs Fail to Approximate Sparse Triangular Factorizations",
   arXiv:2502.01397 (v1), https://arxiv.org/abs/2502.01397. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2502_01397.TridiagonalCholesky
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Receptive-Field Locality of Message-Passing GNNs and Preconditioner Scale Invariance

Formalizes Sections 2, 6.1, and 6.2 of Trifonov, Muravleva, and Oseledets (`arXiv:2502.01397v3`):
1. **Encoder–Processor–Decoder Message-Passing Graph Network (`gnn_benchmark.tex:125–135`)**:
   models a `T`-layer Graph Network without global updates (`NodeFeat`, `EdgeFeat`, node/edge
   encoders, edge update model, neighborhood-local node aggregation model, and edge decoder) over
   a sparsity graph `G : SimpleGraph (Fin n)`, and instantiates it with a concrete non-degenerate
   `MessagePassingMLP` model (`gnn_benchmark.tex:377–381`).
2. **Receptive-Field Locality & Path-Graph Barrier (`gnn_benchmark.tex:128, 142, 173–197`)**:
   proves by induction on depth `t` using Mathlib's `SimpleGraph.edist` and PaperLib's
   `SimpleGraph.closedBallFinset` that node and incident edge representations at layer `t`
   depend only on matrix entries in the `t`-hop closed ball `G.closedBallFinset i t`. On
   `SimpleGraph.pathGraph (n + 1)` (whose `edist` is `|(u : ℤ) - (v : ℤ)|`), any `T`-layer
   message-passing GNN outputs identical predictions for `unpertTridiagMatrix (n + 1)` and
   `pertTridiagMatrix n` at every index `k > T`, whereas their exact bidiagonal Cholesky factors
   differ strictly at every index (`dₖ → 1`).
3. **Frobenius Cosine Similarity & Preconditioner Scaling Invariance
   (`gnn_benchmark.tex:387–392`)**:
   uses `TauCeti.Analysis.Matrix.Frobenius` (`Matrix.Norms.Frobenius`) and Mathlib's
   `InnerProductGeometry.angle` to define `matrixCosineSim X Y = Real.cos (angle X Y)`, proves
   positive scale invariance `cos(X, α • Y) = cos(X, Y)` for `α > 0`, and proves the scaled
   preconditioner identity `((α L)(α L)ᵀ)⁻¹ A = (1 / α²) (L Lᵀ)⁻¹ A` for `α ≠ 0`.

## Main declarations

* `Papers.arxiv_2502_01397.MessagePassingGNN`: `T`-layer Encoder–Processor–Decoder message-passing
  Graph Network without global updates.
* `Papers.arxiv_2502_01397.messagePassingMLP`: concrete non-degenerate `MessagePassingMLP`
  instantiation (`gnn_benchmark.tex:380`).
* `Papers.arxiv_2502_01397.MessagePassingGNN.receptiveField_locality`: `t`-hop receptive-field
  locality theorem over `G.closedBallFinset`.
* `Papers.arxiv_2502_01397.MessagePassingGNN.pathGraph_indistinguishable`: any `T`-layer
  message-passing GNN predicts identical diagonal entries at all `k > T` on the unperturbed and
  corner-perturbed tridiagonal matrices over `SimpleGraph.pathGraph (n + 1)`.
* `Papers.arxiv_2502_01397.messagePassingGNN_cannot_track_cholesky_perturbation`: structural
  impossibility pairing GNN receptive-field invariance with global Cholesky perturbation.
* `Papers.arxiv_2502_01397.matrixCosineSim`,
  `Papers.arxiv_2502_01397.matrixCosineSim_smul_right_pos`,
  `Papers.arxiv_2502_01397.scaledPreconditioner_inv_mul`: cosine similarity scale invariance and
  preconditioner scaling invariance (`gnn_benchmark.tex:389`).

## Source correspondence

Corresponds to `gnn_benchmark.tex`, Section 2 (`Problem formulation`,
lines 125–144), Section 6.1 (`GNN architectures`, lines 371–385), Section 6.2 (`Loss function`,
lines 387–392), and Appendix A.3 (`GNN architecture details`, lines 488–496).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius
open Finset

namespace Papers.arxiv_2502_01397

/-! ### 1. Graph `t`-hop neighborhoods via `SimpleGraph.closedBallFinset` and `pathGraph` -/

private lemma not_mem_closedBallFinset_pathGraph_zero {n T : ℕ} {k : Fin (n + 1)}
    (hk : T < (k : ℕ)) :
    (0 : Fin (n + 1)) ∉ (SimpleGraph.pathGraph (n + 1)).closedBallFinset k T := by
  rw [SimpleGraph.mem_closedBallFinset_pathGraph]
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
  omega

private lemma mem_closedBallFinset_succ_of_adj {n t : ℕ} {G : SimpleGraph (Fin n)} {i j u : Fin n}
    (hadj : G.Adj i j) (hu : u ∈ G.closedBallFinset j t) :
    u ∈ G.closedBallFinset i (t + 1) := by
  rw [SimpleGraph.mem_closedBallFinset] at hu ⊢
  calc G.edist i u ≤ G.edist i j + G.edist j u := SimpleGraph.edist_triangle
    _ = 1 + G.edist j u := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
    _ ≤ 1 + (t : ℕ∞) := add_le_add le_rfl hu
    _ = ((t + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-! ### 2. Encoder–Processor–Decoder Message-Passing Graph Network -/

/-- A `T`-layer Encoder–Processor–Decoder message-passing Graph Network without global updates
(`gnn_benchmark.tex:125–135, 373–385, 491`).

* `nodeEnc` and `edgeEnc` encode diagonal and off-diagonal matrix entries into latent features.
* Each Processor layer first updates every edge feature `e_{ij}` from `(h_i, h_j, e_{ij})` via
  `edgeModel`, and then updates each node feature `h_i` via `nodeModel` using only `h_i` and the
  incident pairs `(h_j, e'_{ij})` for `j ∈ G.neighborSet i` (expressed by `nodeModel_local`).
* `edgeDec` maps final edge features `e^{(T)}_{ij}` to predicted matrix entries `L_{ij}`. -/
structure MessagePassingGNN (NodeFeat EdgeFeat : Type*) where
  /-- Number of message-passing rounds in the Processor block. -/
  numLayers : ℕ
  /-- Node encoder mapping diagonal matrix entries `A_{ii}` to initial node features. -/
  nodeEnc : ℝ → NodeFeat
  /-- Edge encoder mapping matrix entries `A_{ij}` to initial edge features. -/
  edgeEnc : ℝ → EdgeFeat
  /-- Processor Edge Model updating edge features from endpoint node features and edge state. -/
  edgeModel : NodeFeat → NodeFeat → EdgeFeat → EdgeFeat
  /-- Processor Node Model updating node `i` from graph adjacency, node features, and updated edge
  features. -/
  nodeModel : ∀ {n : ℕ}, SimpleGraph (Fin n) → (Fin n → NodeFeat) →
    (Fin n → Fin n → EdgeFeat) → Fin n → NodeFeat
  /-- Neighborhood locality of `nodeModel`: updating node `i` depends solely on `h i` and on
  `(h j, e i j)` for neighbors `G.Adj i j` (no global pooling or non-neighbor aggregation). -/
  nodeModel_local : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (h₁ h₂ : Fin n → NodeFeat)
    (e₁ e₂ : Fin n → Fin n → EdgeFeat) (i : Fin n),
    h₁ i = h₂ i →
    (∀ j : Fin n, G.Adj i j → h₁ j = h₂ j ∧ e₁ i j = e₂ i j) →
    nodeModel G h₁ e₁ i = nodeModel G h₂ e₂ i
  /-- Edge decoder mapping final latent edge representations to scalar factor entries. -/
  edgeDec : EdgeFeat → ℝ

namespace MessagePassingGNN

/-- Latent node and edge states `(h^{(t)}, e^{(t)})` after `t` message-passing rounds on
`(G, A)`. -/
def runLayers {NodeFeat EdgeFeat : Type*} (gnn : MessagePassingGNN NodeFeat EdgeFeat)
    {n : ℕ} (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → (Fin n → NodeFeat) × (Fin n → Fin n → EdgeFeat)
  | 0 => (fun i ↦ gnn.nodeEnc (A i i), fun i j ↦ gnn.edgeEnc (A i j))
  | t + 1 =>
    let prev := runLayers gnn G A t
    let eNext : Fin n → Fin n → EdgeFeat :=
      fun i j ↦ gnn.edgeModel (prev.1 i) (prev.1 j) (prev.2 i j)
    let hNext : Fin n → NodeFeat := gnn.nodeModel G prev.1 eNext
    (hNext, eNext)

/-- Predicted factor entry `L(θ)_{ij}` produced by `gnn` after `gnn.numLayers` rounds. -/
def predict {NodeFeat EdgeFeat : Type*} (gnn : MessagePassingGNN NodeFeat EdgeFeat)
    {n : ℕ} (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  gnn.edgeDec ((runLayers gnn G A gnn.numLayers).2 i j)

/-- **Receptive-Field Locality Theorem (`gnn_benchmark.tex:128, 142`)**:
If two input matrices `A₁` and `A₂` agree on all diagonal and edge entries within the closed `t`-hop
ball `G.closedBallFinset i t` in `G`, then after `t` message-passing layers `gnn` produces
identical node states at `i` and identical edge states on `G.closedBallFinset i (min t 1)` (in
particular, self-loop edge `(i, i)` for all `t`, and every incident edge `(i, v)` with
`G.Adj i v` for `t ≥ 1`). -/
theorem receptiveField_locality {NodeFeat EdgeFeat : Type*}
    (gnn : MessagePassingGNN NodeFeat EdgeFeat) {n : ℕ} (G : SimpleGraph (Fin n))
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (i : Fin n)
    (hdiag : ∀ u ∈ G.closedBallFinset i t, A₁ u u = A₂ u u)
    (hedge : ∀ u ∈ G.closedBallFinset i t, ∀ v ∈ G.closedBallFinset i t, A₁ u v = A₂ u v) :
    (runLayers gnn G A₁ t).1 i = (runLayers gnn G A₂ t).1 i ∧
      ∀ v ∈ G.closedBallFinset i (min t 1),
        (runLayers gnn G A₁ t).2 i v = (runLayers gnn G A₂ t).2 i v := by
  induction t generalizing i with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [runLayers]
      rw [hdiag i (G.self_mem_closedBallFinset i 0)]
    · intro v hv
      have hv' : v ∈ G.closedBallFinset i 0 := by simpa using hv
      rw [SimpleGraph.closedBallFinset_zero, Finset.mem_singleton] at hv'
      subst v
      simp only [runLayers]
      rw [hedge i (G.self_mem_closedBallFinset i 0) i (G.self_mem_closedBallFinset i 0)]
  | succ t ih =>
    have hih_i := ih i
      (fun u hu ↦ hdiag u (SimpleGraph.closedBallFinset_mono (Nat.le_succ t) hu))
      (fun u hu v hv ↦ hedge u (SimpleGraph.closedBallFinset_mono (Nat.le_succ t) hu)
        v (SimpleGraph.closedBallFinset_mono (Nat.le_succ t) hv))
    have hedge_succ : ∀ v ∈ G.closedBallFinset i (min (t + 1) 1),
        gnn.edgeModel ((runLayers gnn G A₁ t).1 i) ((runLayers gnn G A₁ t).1 v)
          ((runLayers gnn G A₁ t).2 i v) =
        gnn.edgeModel ((runLayers gnn G A₂ t).1 i) ((runLayers gnn G A₂ t).1 v)
          ((runLayers gnn G A₂ t).2 i v) := by
      intro v hv
      have hmin : min (t + 1) 1 = 1 := by omega
      rw [hmin] at hv
      have hv_edj : G.Adj i v ∨ i = v := by
        rw [SimpleGraph.mem_closedBallFinset] at hv
        push_cast at hv
        rwa [SimpleGraph.edist_le_one_iff_adj_or_eq] at hv
      have hv_node : (runLayers gnn G A₁ t).1 v = (runLayers gnn G A₂ t).1 v := by
        rcases hv_edj with hadj | rfl
        · exact (ih v
            (fun u hu ↦ hdiag u (mem_closedBallFinset_succ_of_adj hadj hu))
            (fun u hu w hw ↦ hedge u (mem_closedBallFinset_succ_of_adj hadj hu)
              w (mem_closedBallFinset_succ_of_adj hadj hw))).1
        · exact hih_i.1
      have hv_edge : (runLayers gnn G A₁ t).2 i v = (runLayers gnn G A₂ t).2 i v := by
        cases t with
        | zero =>
          simp only [runLayers]
          rw [hedge i (G.self_mem_closedBallFinset i 1) v hv]
        | succ r =>
          have hminr : min (r + 1) 1 = 1 := by omega
          apply hih_i.2 v
          rwa [hminr]
      rw [hih_i.1, hv_node, hv_edge]
    simp only [runLayers]
    refine ⟨?_, hedge_succ⟩
    apply gnn.nodeModel_local G _ _ _ _ i hih_i.1
    intro j hadj
    have hj_node : (runLayers gnn G A₁ t).1 j = (runLayers gnn G A₂ t).1 j :=
      (ih j
        (fun u hu ↦ hdiag u (mem_closedBallFinset_succ_of_adj hadj hu))
        (fun u hu w hw ↦ hedge u (mem_closedBallFinset_succ_of_adj hadj hu)
          w (mem_closedBallFinset_succ_of_adj hadj hw))).1
    have hj1 : j ∈ G.closedBallFinset i (min (t + 1) 1) := by
      have hmin : min (t + 1) 1 = 1 := by omega
      rw [hmin, SimpleGraph.mem_closedBallFinset]
      exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
    exact ⟨hj_node, hedge_succ j hj1⟩

/-- **Path-Graph Indistinguishability (`gnn_benchmark.tex:128, 134, 142, 188–197`)**:
On Mathlib's `SimpleGraph.pathGraph (n + 1)`, any `T`-layer message-passing GNN predicts
identical diagonal entries at every index `k` with `T < (k : ℕ)` for `pertTridiagMatrix n` and
`unpertTridiagMatrix (n + 1)`, because the single perturbation `A' - A = e₁ e₁ᵀ` at index `0`
lies outside `(SimpleGraph.pathGraph (n + 1)).closedBallFinset k T`. -/
theorem pathGraph_indistinguishable {NodeFeat EdgeFeat : Type*}
    (gnn : MessagePassingGNN NodeFeat EdgeFeat) (n : ℕ) {k : Fin (n + 1)}
    (hk : gnn.numLayers < (k : ℕ)) :
    gnn.predict (SimpleGraph.pathGraph (n + 1)) (pertTridiagMatrix n).1 k k =
      gnn.predict (SimpleGraph.pathGraph (n + 1)) (unpertTridiagMatrix (n + 1)).1 k k := by
  have hk0 : (0 : Fin (n + 1)) ∉ (SimpleGraph.pathGraph (n + 1)).closedBallFinset k gnn.numLayers :=
    not_mem_closedBallFinset_pathGraph_zero hk
  have hloc := gnn.receptiveField_locality (SimpleGraph.pathGraph (n + 1))
    (pertTridiagMatrix n).1 (unpertTridiagMatrix (n + 1)).1 gnn.numLayers k
    (fun u hu ↦ by
      have hu0 : (0 : Fin (n + 1)) ≠ u := fun h ↦ hk0 (h ▸ hu)
      have hsub := congrFun (congrFun (pertTridiagMatrix_sub_unpert n) u) u
      simp only [Matrix.sub_apply, Matrix.single, Matrix.of_apply, hu0, false_and, ↓reduceIte,
        sub_eq_zero] at hsub
      exact hsub)
    (fun u hu v _ ↦ by
      have hu0 : (0 : Fin (n + 1)) ≠ u := fun h ↦ hk0 (h ▸ hu)
      have hsub := congrFun (congrFun (pertTridiagMatrix_sub_unpert n) u) v
      simp only [Matrix.sub_apply, Matrix.single, Matrix.of_apply, hu0, false_and, ↓reduceIte,
        sub_eq_zero] at hsub
      exact hsub)
  have hedge_kk := hloc.2 k (SimpleGraph.self_mem_closedBallFinset _ k _)
  simp only [predict]
  rw [hedge_kk]

end MessagePassingGNN

/-- Concrete non-degenerate `T`-layer `MessagePassingMLP` instantiation (`gnn_benchmark.tex:
377–381`) with scalar update rule
`hᵢ^{(t+1)} = hᵢ^{(t)} + (1 / n) ∑_{j ∈ N(i)} (hᵢ^{(t)} + eᵢⱼ^{(t+1)})` and nontrivial edge
mixing `eᵢⱼ^{(t+1)} = eᵢⱼ^{(t)} + (hᵢ^{(t)} - hⱼ^{(t)})`, witnessing that `MessagePassingGNN` is
inhabited by a genuine depth-`T` edge-aware architecture. -/
noncomputable def messagePassingMLP (T : ℕ) : MessagePassingGNN ℝ ℝ where
  numLayers := T
  nodeEnc x := x
  edgeEnc x := x
  edgeModel hi hj eij := eij + (hi - hj)
  nodeModel {n} G h e i := by
    classical
    exact h i + (∑ j ∈ G.neighborFinset i, (h i + e i j)) / ((n : ℝ) + 1)
  nodeModel_local {n} G h₁ h₂ e₁ e₂ i hi hnbr := by
    classical
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hadj : G.Adj i j := (SimpleGraph.mem_neighborFinset G i j).mp hj
      rw [hi, (hnbr j hadj).2]
  edgeDec e := e

/-- Non-vacuity witness showing that `messagePassingMLP T` depends genuinely on neighbor edges at
depth `T ≥ 1` while still hitting the path-graph receptive-field barrier at `k = T + 1`. -/
theorem messagePassingMLP_witness (T : ℕ) :
    (messagePassingMLP T).numLayers = T ∧
      (∀ k : Fin (T + 2), T < (k : ℕ) →
        (messagePassingMLP T).predict (SimpleGraph.pathGraph (T + 2))
          (pertTridiagMatrix (T + 1)).1 k k =
        (messagePassingMLP T).predict (SimpleGraph.pathGraph (T + 2))
          (unpertTridiagMatrix (T + 2)).1 k k) ∧
      (messagePassingMLP 1).predict (SimpleGraph.pathGraph 3) (pertTridiagMatrix 2).1 0 0 ≠
        (messagePassingMLP 1).predict (SimpleGraph.pathGraph 3) (unpertTridiagMatrix 3).1 0 0 := by
  refine ⟨rfl, fun k hk ↦ (messagePassingMLP T).pathGraph_indistinguishable (T + 1) hk, ?_⟩
  simp only [MessagePassingGNN.predict, MessagePassingGNN.runLayers, messagePassingMLP, sub_self,
    add_zero]
  have hp : ((pertTridiagMatrix 2).1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 2 := by
    have hsub := congrFun (congrFun (pertTridiagMatrix_sub_unpert 2) 0) 0
    simp only [Matrix.sub_apply, Matrix.single, Matrix.of_apply, and_self, ↓reduceIte,
      unpertTridiagMatrix_apply_zero_zero, sub_eq_iff_eq_add] at hsub
    rw [hsub]
    norm_num
  have hu : ((unpertTridiagMatrix 3).1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 1 :=
    unpertTridiagMatrix_apply_zero_zero 2
  rw [hp, hu]
  norm_num

/-- **Impossibility of Approximating Non-Local Bidiagonal Cholesky Factors (`gnn_benchmark.tex:128,
142, 173–197`)**:
For every `T`-layer message-passing GNN without global updates, there exist a dimension `N`
(explicitly `N = T + 2`), tridiagonal symmetric positive definite `N × N` matrices `A` and
`A' = A + e₁ e₁ᵀ` differing in a single entry, and an index `k` such that:
1. `A` and `A'` have lower bidiagonal Cholesky factors `L = chol(A)` and `L' = chol(A')`;
2. `gnn` outputs the exact same diagonal prediction at `k` on `A'` and `A`;
3. the true Cholesky factors strictly satisfy `L k k < L' k k` (and `L'_{ii} - L_{ii} → 1` as
   `i → ∞`). -/
theorem messagePassingGNN_cannot_track_cholesky_perturbation {NodeFeat EdgeFeat : Type*}
    (gnn : MessagePassingGNN NodeFeat EdgeFeat) :
    let n := gnn.numLayers + 1
    let k : Fin (n + 1) := ⟨gnn.numLayers + 1, by omega⟩
    let A := unpertTridiagMatrix (n + 1)
    let A' := pertTridiagMatrix n
    let L := TauCeti.cholesky A
    let L' := TauCeti.cholesky A'
    ((A.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).IsTridiagonal ∧
      ((A'.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).IsTridiagonal ∧
      ((A'.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
        (A.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = Matrix.single 0 0 1) ∧
      L.1.IsLowerBidiagonal ∧ L'.1.IsLowerBidiagonal ∧
      gnn.predict (SimpleGraph.pathGraph (n + 1)) A'.1 k k =
        gnn.predict (SimpleGraph.pathGraph (n + 1)) A.1 k k ∧
      L.1 k k < L'.1 k k := by
  dsimp only
  let n := gnn.numLayers + 1
  let k : Fin (n + 1) := ⟨gnn.numLayers + 1, by omega⟩
  have hk : gnn.numLayers < (k : ℕ) := by simp [k]
  have hnonlocal := nonlocal_bidiagonal_cholesky_perturbation n
  have hdiag_diff := hnonlocal.2.2.1 k
  simp only [Matrix.sub_apply, sub_pos] at hdiag_diff
  refine ⟨unpertTridiagMatrix_isTridiagonal (n + 1), pertTridiagMatrix_isTridiagonal n,
    hnonlocal.2.1, hnonlocal.1 (n + 1) (unpertTridiagMatrix (n + 1))
      (unpertTridiagMatrix_isTridiagonal (n + 1)),
    hnonlocal.1 (n + 1) (pertTridiagMatrix n) (pertTridiagMatrix_isTridiagonal n),
    gnn.pathGraph_indistinguishable n hk, hdiag_diff⟩

/-! ### 3. Frobenius cosine similarity and preconditioner scaling invariance (`Section 6.2`) -/

/-- Matrix cosine similarity `cos(X, Y) = Real.cos (InnerProductGeometry.angle X Y)` under
`TauCeti`'s Frobenius inner product `Matrix.Norms.Frobenius` (`gnn_benchmark.tex:389`). -/
noncomputable def matrixCosineSim {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.cos (InnerProductGeometry.angle X Y)

/-- Explicit formula `cos(X, Y) = ⟨X, Y⟩_F / (‖X‖_F ‖Y‖_F)` (`gnn_benchmark.tex:389`). -/
theorem matrixCosineSim_eq_inner_div_norm {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) :
    matrixCosineSim X Y =
      (∑ i : Fin m, ∑ j : Fin n, X i j * Y i j) / (‖X‖ * ‖Y‖) := by
  rw [matrixCosineSim, InnerProductGeometry.cos_angle, real_inner_eq_re_inner ℝ,
    Matrix.frobenius_real_inner_eq_sum_mul]
  rfl

/-- **Positive Scale Invariance of Cosine Similarity (`gnn_benchmark.tex:389–392`)**:
for any `α > 0`, `matrixCosineSim X (α • Y) = matrixCosineSim X Y`. -/
theorem matrixCosineSim_smul_right_pos {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ)
    {α : ℝ} (hα : 0 < α) :
    matrixCosineSim X (α • Y) = matrixCosineSim X Y := by
  rw [matrixCosineSim_eq_inner_div_norm, matrixCosineSim_eq_inner_div_norm, norm_smul,
    Real.norm_eq_abs, abs_of_pos hα]
  have hnum : (∑ i : Fin m, ∑ j : Fin n, X i j * (α • Y) i j) =
      α * ∑ i : Fin m, ∑ j : Fin n, X i j * Y i j := by
    simp_rw [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hnum]
  have hden : ‖X‖ * (α * ‖Y‖) = α * (‖X‖ * ‖Y‖) := by ring
  rw [hden]
  exact mul_div_mul_left _ _ hα.ne'

/-- For any nonzero matrix `L` and `α > 0`, `matrixCosineSim L (α • L) = 1`. -/
theorem matrixCosineSim_smul_self_pos {m n : ℕ} {L : Matrix (Fin m) (Fin n) ℝ} (hL : L ≠ 0)
    {α : ℝ} (hα : 0 < α) :
    matrixCosineSim L (α • L) = 1 := by
  rw [matrixCosineSim_smul_right_pos L L hα, matrixCosineSim,
    InnerProductGeometry.angle_self hL, Real.cos_zero]

/-- **Preconditioner Scaling Invariance (`gnn_benchmark.tex:389`)**:
For `M = L * Lᵀ` and `M̃ = (α • L) * (α • L)ᵀ` with `α ≠ 0` and invertible `L`,
`M̃⁻¹ = (1 / α²) • M⁻¹` and `M̃⁻¹ * A = (1 / α²) • (M⁻¹ * A)`, so the preconditioned linear
systems `M̃⁻¹ A x = M̃⁻¹ b` and `M⁻¹ A x = M⁻¹ b` have the exact same solution set. -/
theorem scaledPreconditioner_inv_mul {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L)
    (A : Matrix (Fin n) (Fin n) ℝ) {α : ℝ} (hα : α ≠ 0) :
    let M := L * Lᵀ
    let Mtilde := (α • L) * (α • L)ᵀ
    Mtilde⁻¹ = ((1 : ℝ) / α ^ 2) • M⁻¹ ∧
      Mtilde⁻¹ * A = ((1 : ℝ) / α ^ 2) • (M⁻¹ * A) := by
  dsimp only
  have hLt : IsUnit Lᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hL)
  have hM : IsUnit (L * Lᵀ) := hL.mul hLt
  have hα2 : α ^ 2 ≠ 0 := (sq_pos_of_ne_zero hα).ne'
  have hMtilde_eq : (α • L) * (α • L)ᵀ = (α ^ 2) • (L * Lᵀ) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  have hinv : ((α • L) * (α • L)ᵀ)⁻¹ = ((1 : ℝ) / α ^ 2) • (L * Lᵀ)⁻¹ := by
    rw [hMtilde_eq]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hM)]
    have h1 : α ^ 2 * ((1 : ℝ) / α ^ 2) = 1 := mul_one_div_cancel hα2
    rw [h1, one_smul]
  refine ⟨hinv, ?_⟩
  rw [hinv, Matrix.smul_mul]

end Papers.arxiv_2502_01397
