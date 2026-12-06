module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Tulchinskii, Daria Voronkova, Ilya
   Trofimov, Evgeny Burnaev, Serguei Barannikov, "RTD-Lite: Scalable Topological Analysis for
   Comparing Weighted Graphs in Learning Tasks", arXiv:2503.11910 (v1),
   https://arxiv.org/abs/2503.11910v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
public import Mathlib.Basic.Real.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Weighted Graph Auxiliary Constructions, Sublevel Filtrations, and Quantile Normalization

Foundational definitions and API for comparing two weighted undirected graphs $A$ and $B$ on a
common vertex set $V$ via their auxiliary minimum-weight graph $C$, sublevel threshold subgraphs
$G^{\le \alpha}$, point-cloud metric graphs, and empirical $0.9$-quantile edge-weight scaling.

## Main declarations

- `Papers.arxiv_2503_11910.edgeWeight`: symmetric edge weight `Sym2 V → ℝ` of a weighted graph.
- `Papers.arxiv_2503_11910.extWeight`: extended weight in `WithTop ℝ` assigning `⊤` to non-edges.
- `Papers.arxiv_2503_11910.auxGraph`: the auxiliary weighted graph $C$ with edge weights
  $c_e = \min(a_e, b_e)$.
- `Papers.arxiv_2503_11910.sublevelGraph`: the threshold subgraph $G^{\le \alpha}$ keeping edges
  of weight $\le \alpha$.
- `Papers.arxiv_2503_11910.comapEquiv`: transport of a weighted graph along a vertex bijection.
- `Papers.arxiv_2503_11910.ofPointCloud`: complete weighted graph of pairwise distances in a
  metric space.
- `Papers.arxiv_2503_11910.scaleGraph`, `Papers.arxiv_2503_11910.edgeWeightMeasure`,
  `Papers.arxiv_2503_11910.edgeQuantile`, `Papers.arxiv_2503_11910.normalizeByQuantile`:
  positive scaling and empirical edge-weight $0.9$-quantile normalization.

## Source correspondence

- `main.tex` (arXiv:2503.11910v1):
  - Section 3: `edgeWeight`, `auxGraph`, `extWeight`, `comapEquiv`,
    `normalizeByQuantile`.
  - Section 3.3: `ofPointCloud`.
  - Section 4: `sublevelGraph`, `sublevelGraph_auxGraph`,
    `sublevelGraph_left_le_auxGraph`.
  - Appendix H: `sublevelGraph_eq_bot_of_nonpos`.

## Formalization Notes

- `ofPointCloud` carries an explicit `Function.Injective` hypothesis on the point cloud so that
  off-diagonal pairwise distances are strictly positive (`PaperLib.SimpleGraph.WeightedGraph`),
  matching `main.tex:951` (Appendix H), which assumes $A^{\le 0}$ and $C^{\le 0}$ are edgeless.
- Endpoint conventions for barcodes are handled in downstream modules and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2503_11910

open SimpleGraph PaperLib.SimpleGraph MeasureTheory

/-! ### Extended Edge Weights and Auxiliary Minimum Graph -/

section AuxGraph

variable {V : Type*}

/-- Symmetric edge weight on `Sym2 V` induced by `G : SimpleGraph.WeightedGraph V`. -/
@[expose] def edgeWeight (G : WeightedGraph V) : Sym2 V → ℝ :=
  Sym2.lift ⟨G.weight, G.weight_symm⟩

/-- Definitional formula for `edgeWeight`. -/
theorem edgeWeight_def (G : WeightedGraph V) :
    edgeWeight G = Sym2.lift ⟨G.weight, G.weight_symm⟩ := rfl

/-- Evaluation of `edgeWeight` on an unordered pair `s(u, v)`. -/
@[simp]
theorem edgeWeight_mk (G : WeightedGraph V) (u v : V) :
    edgeWeight G s(u, v) = G.weight u v := rfl

/-- Strict positivity of `edgeWeight` on edges of `G`. -/
theorem edgeWeight_pos_of_mem_edgeSet {G : WeightedGraph V} {e : Sym2 V}
    (he : e ∈ G.graph.edgeSet) : 0 < edgeWeight G e := by
  induction e using Sym2.inductionOn with
  | _ u v => exact G.weight_pos_of_adj (G.graph.mem_edgeSet.mp he)

/-- Extended edge weight of `G : SimpleGraph.WeightedGraph V` in `WithTop ℝ`, assigning the edge
weight `edgeWeight G e` on `G.graph.edgeSet` and `⊤` (`+∞`) to absent edges. -/
noncomputable def extWeight (G : WeightedGraph V) (e : Sym2 V) : WithTop ℝ := by
  classical exact if e ∈ G.graph.edgeSet then (edgeWeight G e : WithTop ℝ) else ⊤

/-- Definitional formula for `extWeight` when edge membership is decidable. -/
theorem extWeight_def (G : WeightedGraph V) [DecidablePred (· ∈ G.graph.edgeSet)] (e : Sym2 V) :
    extWeight G e = if e ∈ G.graph.edgeSet then (edgeWeight G e : WithTop ℝ) else ⊤ := by
  unfold extWeight; congr!

/-- Evaluation of `extWeight` on an edge of `G`. -/
@[simp]
theorem extWeight_of_mem_edgeSet {G : WeightedGraph V} {e : Sym2 V} (he : e ∈ G.graph.edgeSet) :
    extWeight G e = (edgeWeight G e : WithTop ℝ) := by
  classical simp [extWeight, he]

/-- Evaluation of `extWeight` on a non-edge of `G`. -/
@[simp]
theorem extWeight_of_notMem_edgeSet {G : WeightedGraph V} {e : Sym2 V}
    (he : e ∉ G.graph.edgeSet) : extWeight G e = ⊤ := by
  classical simp [extWeight, he]

/-- Evaluation of `extWeight` on an adjacent pair `s(u, v)`. -/
theorem extWeight_mk {G : WeightedGraph V} {u v : V} (huv : G.graph.Adj u v) :
    extWeight G s(u, v) = (G.weight u v : WithTop ℝ) := by
  rw [extWeight_of_mem_edgeSet (G.graph.mem_edgeSet.mpr huv), edgeWeight_mk]

/-- Every extended edge weight of a `WeightedGraph` is strictly positive in `WithTop ℝ`. -/
theorem extWeight_pos (G : WeightedGraph V) (e : Sym2 V) : (0 : WithTop ℝ) < extWeight G e := by
  by_cases he : e ∈ G.graph.edgeSet
  · rw [extWeight_of_mem_edgeSet he]
    exact WithTop.coe_lt_coe.mpr (edgeWeight_pos_of_mem_edgeSet he)
  · rw [extWeight_of_notMem_edgeSet he]; exact WithTop.coe_lt_top 0

/-- The auxiliary weighted graph $C$ associated to two weighted graphs $A$ and $B$ on the same
vertex set $V$: its edge set is `A.graph ⊔ B.graph` (the union of edge sets of $A$ and $B$), and
each edge receives weight $\min(a_e, b_e)$ where absent edges have extended weight $+\infty$. -/
@[expose] noncomputable def auxGraph (A B : WeightedGraph V) : WeightedGraph V where
  graph := A.graph ⊔ B.graph
  weight u v := by
    classical
    exact if A.graph.Adj u v ∧ B.graph.Adj u v then min (A.weight u v) (B.weight u v)
      else if A.graph.Adj u v then A.weight u v
      else if B.graph.Adj u v then B.weight u v
      else 0
  weight_symm u v := by
    classical
    simp only [A.graph.adj_comm, B.graph.adj_comm, A.weight_symm, B.weight_symm]
  weight_pos_of_adj {u v} huv := by
    classical
    rcases huv with hA | hB
    · by_cases hB : B.graph.Adj u v
      · simp [hA, hB, lt_min (A.weight_pos_of_adj hA) (B.weight_pos_of_adj hB)]
      · simp [hA, hB, A.weight_pos_of_adj hA]
    · by_cases hA : A.graph.Adj u v
      · simp [hA, hB, lt_min (A.weight_pos_of_adj hA) (B.weight_pos_of_adj hB)]
      · simp [hA, hB, B.weight_pos_of_adj hB]
  weight_eq_zero_of_not_adj {u v} huv := by
    classical
    simp only [sup_adj, not_or] at huv
    simp [huv.1, huv.2]

/-- The underlying graph of `auxGraph A B` is `A.graph ⊔ B.graph`. -/
@[simp]
theorem auxGraph_graph (A B : WeightedGraph V) : (auxGraph A B).graph = A.graph ⊔ B.graph := rfl

/-- Weight of an edge present in both `A` and `B`. -/
theorem auxGraph_weight_of_both {A B : WeightedGraph V} {u v : V}
    (hA : A.graph.Adj u v) (hB : B.graph.Adj u v) :
    (auxGraph A B).weight u v = min (A.weight u v) (B.weight u v) := by
  classical simp [auxGraph, hA, hB]

/-- Weight of an edge present in `A` and absent in `B`. -/
theorem auxGraph_weight_of_left {A B : WeightedGraph V} {u v : V}
    (hA : A.graph.Adj u v) (hB : ¬ B.graph.Adj u v) :
    (auxGraph A B).weight u v = A.weight u v := by
  classical simp [auxGraph, hA, hB]

/-- Weight of an edge absent in `A` and present in `B`. -/
theorem auxGraph_weight_of_right {A B : WeightedGraph V} {u v : V}
    (hA : ¬ A.graph.Adj u v) (hB : B.graph.Adj u v) :
    (auxGraph A B).weight u v = B.weight u v := by
  classical simp [auxGraph, hA, hB]

/-- On every edge of `auxGraph A B`, its weight is at most `A`'s weight when `A.graph.Adj u v`. -/
theorem auxGraph_weight_le_left {A B : WeightedGraph V} {u v : V} (hA : A.graph.Adj u v) :
    (auxGraph A B).weight u v ≤ A.weight u v := by
  by_cases hB : B.graph.Adj u v
  · rw [auxGraph_weight_of_both hA hB]; exact min_le_left _ _
  · rw [auxGraph_weight_of_left hA hB]

/-- On every edge of `auxGraph A B`, its weight is at most `B`'s weight when `B.graph.Adj u v`. -/
theorem auxGraph_weight_le_right {A B : WeightedGraph V} {u v : V} (hB : B.graph.Adj u v) :
    (auxGraph A B).weight u v ≤ B.weight u v := by
  by_cases hA : A.graph.Adj u v
  · rw [auxGraph_weight_of_both hA hB]; exact min_le_right _ _
  · rw [auxGraph_weight_of_right hA hB]

/-- Extended edge weights of `auxGraph A B` equal `min (extWeight A e) (extWeight B e)`. -/
theorem extWeight_auxGraph (A B : WeightedGraph V) (e : Sym2 V) :
    extWeight (auxGraph A B) e = min (extWeight A e) (extWeight B e) := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    by_cases hA : A.graph.Adj u v <;> by_cases hB : B.graph.Adj u v
    · have hC : (auxGraph A B).graph.Adj u v := Or.inl hA
      rw [extWeight_mk hC, extWeight_mk hA, extWeight_mk hB, auxGraph_weight_of_both hA hB]
      rfl
    · have hC : (auxGraph A B).graph.Adj u v := Or.inl hA
      have hnB : s(u, v) ∉ B.graph.edgeSet := by simpa using hB
      rw [extWeight_mk hC, extWeight_mk hA, extWeight_of_notMem_edgeSet hnB,
        auxGraph_weight_of_left hA hB, min_top_right]
    · have hC : (auxGraph A B).graph.Adj u v := Or.inr hB
      have hnA : s(u, v) ∉ A.graph.edgeSet := by simpa using hA
      rw [extWeight_mk hC, extWeight_of_notMem_edgeSet hnA, extWeight_mk hB,
        auxGraph_weight_of_right hA hB, min_top_left]
    · have hnC : s(u, v) ∉ (auxGraph A B).graph.edgeSet := by simp [hA, hB]
      have hnA : s(u, v) ∉ A.graph.edgeSet := by simpa using hA
      have hnB : s(u, v) ∉ B.graph.edgeSet := by simpa using hB
      rw [extWeight_of_notMem_edgeSet hnC, extWeight_of_notMem_edgeSet hnA,
        extWeight_of_notMem_edgeSet hnB, min_self]

/-- `auxGraph` is commutative: `auxGraph A B = auxGraph B A`. -/
theorem auxGraph_comm (A B : WeightedGraph V) : auxGraph A B = auxGraph B A := by
  ext u v
  · simp [Or.comm]
  · by_cases hA : A.graph.Adj u v <;> by_cases hB : B.graph.Adj u v
    · rw [auxGraph_weight_of_both hA hB, auxGraph_weight_of_both hB hA, min_comm]
    · rw [auxGraph_weight_of_left hA hB, auxGraph_weight_of_right hB hA]
    · rw [auxGraph_weight_of_right hA hB, auxGraph_weight_of_left hB hA]
    · have hn1 : ¬ (auxGraph A B).graph.Adj u v := by simp [hA, hB]
      have hn2 : ¬ (auxGraph B A).graph.Adj u v := by simp [hA, hB]
      rw [(auxGraph A B).weight_eq_zero_of_not_adj hn1,
        (auxGraph B A).weight_eq_zero_of_not_adj hn2]

/-- If `A.graph` is connected, then `(auxGraph A B).graph` is connected. -/
theorem auxGraph_connected_left {A B : WeightedGraph V} (hA : A.graph.Connected) :
    (auxGraph A B).graph.Connected :=
  hA.mono le_sup_left

/-- If `B.graph` is connected, then `(auxGraph A B).graph` is connected. -/
theorem auxGraph_connected_right {A B : WeightedGraph V} (hB : B.graph.Connected) :
    (auxGraph A B).graph.Connected :=
  hB.mono le_sup_right

/-! ### Sublevel Threshold Subgraphs -/

/-- The threshold subgraph $G^{\le \alpha}$ on vertex set $V$, containing all edges of $G$ whose
weight is at most $\alpha$. -/
@[expose] def sublevelGraph (G : WeightedGraph V) (α : ℝ) : SimpleGraph V where
  Adj u v := G.graph.Adj u v ∧ G.weight u v ≤ α
  symm := ⟨fun _ _ ⟨hadj, hw⟩ ↦ ⟨hadj.symm, G.weight_symm _ _ ▸ hw⟩⟩
  loopless := ⟨fun _ h ↦ G.graph.loopless.irrefl _ h.1⟩

/-- Definitional formula for `sublevelGraph`. -/
theorem sublevelGraph_def (G : WeightedGraph V) (α : ℝ) :
    sublevelGraph G α =
      { Adj := fun u v ↦ G.graph.Adj u v ∧ G.weight u v ≤ α
        symm := (sublevelGraph G α).symm
        loopless := (sublevelGraph G α).loopless } := rfl

/-- Adjacency characterization for `sublevelGraph`. -/
@[simp]
theorem sublevelGraph_adj (G : WeightedGraph V) (α : ℝ) (u v : V) :
    (sublevelGraph G α).Adj u v ↔ G.graph.Adj u v ∧ G.weight u v ≤ α := Iff.rfl

/-- Edge-set membership characterization for `sublevelGraph`. -/
@[simp]
theorem mem_sublevelGraph_edgeSet (G : WeightedGraph V) (α : ℝ) (e : Sym2 V) :
    e ∈ (sublevelGraph G α).edgeSet ↔ e ∈ G.graph.edgeSet ∧ edgeWeight G e ≤ α := by
  induction e using Sym2.inductionOn with
  | _ u v => simp

/-- Every sublevel graph `sublevelGraph G α` is a subgraph of `G.graph`. -/
theorem sublevelGraph_le (G : WeightedGraph V) (α : ℝ) : sublevelGraph G α ≤ G.graph :=
  fun _ _ h ↦ h.1

/-- Monotonicity of `sublevelGraph G α` in the threshold `α`. -/
theorem sublevelGraph_mono (G : WeightedGraph V) {α β : ℝ} (h : α ≤ β) :
    sublevelGraph G α ≤ sublevelGraph G β :=
  fun _ _ ⟨hadj, hw⟩ ↦ ⟨hadj, hw.trans h⟩

/-- For any nonpositive threshold `α ≤ 0`, `sublevelGraph G α` has no edges (`⊥`), because every
edge of `G : SimpleGraph.WeightedGraph V` carries strictly positive weight. -/
theorem sublevelGraph_eq_bot_of_nonpos (G : WeightedGraph V) {α : ℝ} (hα : α ≤ 0) :
    sublevelGraph G α = ⊥ := by
  ext u v
  simp only [sublevelGraph_adj, bot_adj, iff_false, not_and, not_le]
  exact fun hadj ↦ lt_of_le_of_lt hα (G.weight_pos_of_adj hadj)

/-- The sublevel graph of the auxiliary graph $C = \mathrm{auxGraph}(A, B)$ at threshold $\alpha$
equals the union $A^{\le \alpha} \sqcup B^{\le \alpha}$ of the sublevel graphs of $A$ and $B$. -/
theorem sublevelGraph_auxGraph (A B : WeightedGraph V) (α : ℝ) :
    sublevelGraph (auxGraph A B) α = sublevelGraph A α ⊔ sublevelGraph B α := by
  ext u v
  simp only [sublevelGraph_adj, auxGraph_graph, sup_adj]
  constructor
  · rintro ⟨hA | hB, hw⟩
    · by_cases hB : B.graph.Adj u v
      · rw [auxGraph_weight_of_both hA hB, min_le_iff] at hw
        exact hw.imp (fun h ↦ ⟨hA, h⟩) (fun h ↦ ⟨hB, h⟩)
      · rw [auxGraph_weight_of_left hA hB] at hw
        exact Or.inl ⟨hA, hw⟩
    · by_cases hA : A.graph.Adj u v
      · rw [auxGraph_weight_of_both hA hB, min_le_iff] at hw
        exact hw.imp (fun h ↦ ⟨hA, h⟩) (fun h ↦ ⟨hB, h⟩)
      · rw [auxGraph_weight_of_right hA hB] at hw
        exact Or.inr ⟨hB, hw⟩
  · rintro (⟨hA, hwA⟩ | ⟨hB, hwB⟩)
    · exact ⟨Or.inl hA, (auxGraph_weight_le_left hA).trans hwA⟩
    · exact ⟨Or.inr hB, (auxGraph_weight_le_right hB).trans hwB⟩

/-- For every threshold $\alpha$, $A^{\le \alpha} \le C^{\le \alpha}$ where
$C = \mathrm{auxGraph}(A, B)$. -/
theorem sublevelGraph_left_le_auxGraph (A B : WeightedGraph V) (α : ℝ) :
    sublevelGraph A α ≤ sublevelGraph (auxGraph A B) α := by
  rw [sublevelGraph_auxGraph]; exact le_sup_left

/-- For every threshold $\alpha$, $B^{\le \alpha} \le C^{\le \alpha}$ where
$C = \mathrm{auxGraph}(A, B)$. -/
theorem sublevelGraph_right_le_auxGraph (A B : WeightedGraph V) (α : ℝ) :
    sublevelGraph B α ≤ sublevelGraph (auxGraph A B) α := by
  rw [sublevelGraph_auxGraph]; exact le_sup_right

/-! ### Vertex Correspondence, Metric Point Clouds, and Quantile Normalization -/

/-- Transport a weighted graph along a vertex bijection `e : V ≃ W` so two graphs on distinct
vertex sets with a bijection can be compared on a common vertex type. -/
@[expose] def comapEquiv {W : Type*} (e : V ≃ W) (G : WeightedGraph W) : WeightedGraph V where
  graph := G.graph.comap e
  weight u v := G.weight (e u) (e v)
  weight_symm u v := G.weight_symm (e u) (e v)
  weight_pos_of_adj h := G.weight_pos_of_adj h
  weight_eq_zero_of_not_adj h := G.weight_eq_zero_of_not_adj h

/-- Adjacency in `comapEquiv e G`. -/
@[simp]
theorem comapEquiv_adj {W : Type*} (e : V ≃ W) (G : WeightedGraph W) (u v : V) :
    (comapEquiv e G).graph.Adj u v ↔ G.graph.Adj (e u) (e v) := Iff.rfl

/-- Edge weight in `comapEquiv e G`. -/
@[simp]
theorem comapEquiv_weight {W : Type*} (e : V ≃ W) (G : WeightedGraph W) (u v : V) :
    (comapEquiv e G).weight u v = G.weight (e u) (e v) := rfl

/-- Complete weighted graph induced by pairwise distances of an injective indexed point cloud
`x : V → E` in a metric space `E`. -/
@[expose] def ofPointCloud {E : Type*} [MetricSpace E] (x : V → E)
    (hx : Function.Injective x) : WeightedGraph V where
  graph := ⊤
  weight u v := dist (x u) (x v)
  weight_symm u v := dist_comm (x u) (x v)
  weight_pos_of_adj h := dist_pos.mpr (hx.ne h)
  weight_eq_zero_of_not_adj h := by
    rw [top_adj, not_not] at h; subst h; exact dist_self _

/-- Underlying graph of `ofPointCloud x hx` is `⊤`. -/
@[simp]
theorem ofPointCloud_graph {E : Type*} [MetricSpace E] (x : V → E)
    (hx : Function.Injective x) :
    (ofPointCloud x hx).graph = ⊤ := rfl

/-- Edge weight in `ofPointCloud x hx`. -/
@[simp]
theorem ofPointCloud_weight {E : Type*} [MetricSpace E] (x : V → E)
    (hx : Function.Injective x) (u v : V) :
    (ofPointCloud x hx).weight u v = dist (x u) (x v) := rfl

/-- Scale all edge weights of `G` by a strictly positive constant `c > 0`. -/
@[expose] def scaleGraph {c : ℝ} (hc : 0 < c) (G : WeightedGraph V) : WeightedGraph V where
  graph := G.graph
  weight u v := c * G.weight u v
  weight_symm u v := by rw [G.weight_symm]
  weight_pos_of_adj h := mul_pos hc (G.weight_pos_of_adj h)
  weight_eq_zero_of_not_adj h := by rw [G.weight_eq_zero_of_not_adj h, mul_zero]

/-- Underlying graph of `scaleGraph hc G` equals `G.graph`. -/
@[simp]
theorem scaleGraph_graph {c : ℝ} (hc : 0 < c) (G : WeightedGraph V) :
    (scaleGraph hc G).graph = G.graph := rfl

/-- Scaled graph edge weight evaluation. -/
@[simp]
theorem scaleGraph_weight {c : ℝ} (hc : 0 < c) (G : WeightedGraph V) (u v : V) :
    (scaleGraph hc G).weight u v = c * G.weight u v := rfl

/-- `edgeWeight` on `scaleGraph hc G` scales multiplicatively by `c`. -/
@[simp]
theorem edgeWeight_scaleGraph {c : ℝ} (hc : 0 < c) (G : WeightedGraph V) (e : Sym2 V) :
    edgeWeight (scaleGraph hc G) e = c * edgeWeight G e := by
  induction e using Sym2.inductionOn with
  | _ u v => rfl

/-- Scaling by `1` is the identity on `WeightedGraph V`. -/
@[simp]
theorem scaleGraph_one (G : WeightedGraph V) : scaleGraph one_pos G = G := by
  ext u v
  · rfl
  · simp

/-- Composing two positive scalings multiplies the scale factors. -/
theorem scaleGraph_scaleGraph {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (G : WeightedGraph V) :
    scaleGraph hc₁ (scaleGraph hc₂ G) = scaleGraph (mul_pos hc₁ hc₂) G := by
  ext u v
  · rfl
  · simp [mul_assoc]

/-- Scaling edge weights by `c > 0` rescales sublevel thresholds multiplicatively. -/
theorem sublevelGraph_scaleGraph {c : ℝ} (hc : 0 < c) (G : WeightedGraph V) (α : ℝ) :
    sublevelGraph (scaleGraph hc G) (c * α) = sublevelGraph G α := by
  ext u v
  simp only [sublevelGraph_adj, scaleGraph_graph, scaleGraph_weight]
  exact and_congr_right fun _ ↦ mul_le_mul_iff_of_pos_left hc

/-- Helper: finite sums of Dirac measures evaluate pointwise. -/
private theorem sum_dirac_edgeWeight_apply (G : WeightedGraph V) (s : Finset (Sym2 V))
    (A : Set ℝ) :
    (∑ e ∈ s, Measure.dirac (edgeWeight G e)) A =
      ∑ e ∈ s, Measure.dirac (edgeWeight G e) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Empirical probability measure of edge weights on `G.graph.edgeFinset`, formed as the uniform
average of Dirac masses at `edgeWeight G e`. -/
noncomputable def edgeWeightMeasure [Fintype V] (G : WeightedGraph V) : Measure ℝ :=
  let _ : Fintype G.graph.edgeSet := Fintype.ofFinite _
  ((G.graph.edgeFinset.card : ENNReal)⁻¹) •
    ∑ e ∈ G.graph.edgeFinset, Measure.dirac (edgeWeight G e)

/-- Definitional formula for `edgeWeightMeasure` under any `Fintype G.graph.edgeSet` instance. -/
theorem edgeWeightMeasure_def [Fintype V] (G : WeightedGraph V) [Fintype G.graph.edgeSet] :
    edgeWeightMeasure G =
      ((G.graph.edgeFinset.card : ENNReal)⁻¹) •
        ∑ e ∈ G.graph.edgeFinset, Measure.dirac (edgeWeight G e) := by
  unfold edgeWeightMeasure
  have : Fintype.ofFinite G.graph.edgeSet = ‹Fintype G.graph.edgeSet› := Subsingleton.elim _ _
  rw [this]

/-- When `G` has at least one edge (`G.graph ≠ ⊥`), `edgeWeightMeasure G` is a probability
measure. -/
theorem isProbabilityMeasure_edgeWeightMeasure [Fintype V] (G : WeightedGraph V)
    (hne : G.graph ≠ ⊥) : IsProbabilityMeasure (edgeWeightMeasure G) := by
  let _ : Fintype G.graph.edgeSet := Fintype.ofFinite _
  have hcard : G.graph.edgeFinset.Nonempty := SimpleGraph.edgeFinset_nonempty.mpr hne
  refine ⟨?_⟩
  rw [edgeWeightMeasure_def, smul_apply, sum_dirac_edgeWeight_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard.card_pos.ne')
    (ENNReal.natCast_ne_top _)

/-- Empirical `0.9`-quantile of the edge weights of `G`. -/
noncomputable def edgeQuantile [Fintype V] (G : WeightedGraph V) : ℝ :=
  (edgeWeightMeasure G).quantile (9 / 10)

/-- Definitional formula for `edgeQuantile`. -/
theorem edgeQuantile_def [Fintype V] (G : WeightedGraph V) :
    edgeQuantile G = (edgeWeightMeasure G).quantile (9 / 10) := by
  unfold edgeQuantile; rfl

/-- Positive homogeneity of `edgeQuantile`: scaling all edge weights of a nonempty-edge finite
weighted graph `G` by `c > 0` multiplies its empirical `0.9`-quantile by `c`. -/
theorem edgeQuantile_scaleGraph [Fintype V] {c : ℝ} (hc : 0 < c) (G : WeightedGraph V)
    (hne : G.graph ≠ ⊥) :
    edgeQuantile (scaleGraph hc G) = c * edgeQuantile G := by
  let _ : Fintype G.graph.edgeSet := Fintype.ofFinite _
  let _ : Fintype (scaleGraph hc G).graph.edgeSet := Fintype.ofFinite _
  have _ : IsProbabilityMeasure (edgeWeightMeasure G) :=
    isProbabilityMeasure_edgeWeightMeasure G hne
  have _ : IsProbabilityMeasure (edgeWeightMeasure (scaleGraph hc G)) :=
    isProbabilityMeasure_edgeWeightMeasure (scaleGraph hc G) hne
  have hef : (scaleGraph hc G).graph.edgeFinset = G.graph.edgeFinset := by
    ext e; rw [mem_edgeFinset, mem_edgeFinset, scaleGraph_graph]
  have hcdf : ∀ y : ℝ,
      ProbabilityTheory.cdf (edgeWeightMeasure (scaleGraph hc G)) (c * y) =
        ProbabilityTheory.cdf (edgeWeightMeasure G) y := by
    intro y
    rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
      measureReal_def, measureReal_def, edgeWeightMeasure_def, edgeWeightMeasure_def,
      smul_apply, smul_apply, sum_dirac_edgeWeight_apply, sum_dirac_edgeWeight_apply, hef]
    congr 2
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic,
      edgeWeight_scaleGraph]
    by_cases hle : edgeWeight G e ≤ y
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr ((mul_le_mul_iff_of_pos_left hc).mpr hle)),
        Set.indicator_of_mem (Set.mem_Iic.mpr hle)]
      rfl
    · have hn1 : c * edgeWeight G e ∉ Set.Iic (c * y) := by
        rw [Set.mem_Iic, mul_le_mul_iff_of_pos_left hc]; exact hle
      have hn2 : edgeWeight G e ∉ Set.Iic y := by rw [Set.mem_Iic]; exact hle
      rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
  apply le_antisymm
  · rw [edgeQuantile_def, Measure.quantile_le_iff _ (by norm_num) (by norm_num), hcdf,
      ← Measure.quantile_le_iff _ (by norm_num) (by norm_num), ← edgeQuantile_def]
  · refine le_of_forall_lt fun x hx ↦ ?_
    have hdiv : x / c < edgeQuantile G := (div_lt_iff₀ hc).mpr (by linarith)
    rw [edgeQuantile_def, Measure.lt_quantile_iff _ (by norm_num) (by norm_num)] at hdiv ⊢
    have hcx : c * (x / c) = x := mul_div_cancel₀ x hc.ne'
    rwa [← hcx, hcdf]

/-- When `G` has at least one edge (`G.graph ≠ ⊥`), its empirical `0.9`-quantile is strictly
positive. -/
theorem edgeQuantile_pos [Fintype V] (G : WeightedGraph V) (hne : G.graph ≠ ⊥) :
    0 < edgeQuantile G := by
  let _ : Fintype G.graph.edgeSet := Fintype.ofFinite _
  have _ : IsProbabilityMeasure (edgeWeightMeasure G) :=
    isProbabilityMeasure_edgeWeightMeasure G hne
  have hae : ∀ᵐ x ∂(edgeWeightMeasure G), x ∈ Set.Ioi (0 : ℝ) := by
    rw [ae_iff, edgeWeightMeasure_def, smul_apply]
    have hmeas : MeasurableSet {a : ℝ | ¬ a ∈ Set.Ioi (0 : ℝ)} := measurableSet_Ioi.compl
    rw [sum_dirac_edgeWeight_apply]
    simp only [smul_eq_mul, mul_eq_zero]
    refine Or.inr (Finset.sum_eq_zero fun e he ↦ ?_)
    rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem]
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, not_not]
    exact edgeWeight_pos_of_mem_edgeSet (mem_edgeFinset.mp he)
  exact Set.OrdConnected.quantile_mem Set.ordConnected_Ioi hae (by norm_num) (by norm_num)

/-- Normalize the edge weights of a nonempty-edge finite weighted graph `G` by dividing by its
empirical `0.9`-quantile `edgeQuantile G`. -/
noncomputable def normalizeByQuantile [Fintype V] (G : WeightedGraph V) (hne : G.graph ≠ ⊥) :
    WeightedGraph V :=
  scaleGraph (inv_pos.mpr (edgeQuantile_pos G hne)) G

/-- Definitional formula for `normalizeByQuantile`. -/
theorem normalizeByQuantile_def [Fintype V] (G : WeightedGraph V) (hne : G.graph ≠ ⊥) :
    normalizeByQuantile G hne = scaleGraph (inv_pos.mpr (edgeQuantile_pos G hne)) G := by
  unfold normalizeByQuantile; rfl

/-- Underlying graph of `normalizeByQuantile G hne` equals `G.graph`. -/
@[simp]
theorem normalizeByQuantile_graph [Fintype V] (G : WeightedGraph V) (hne : G.graph ≠ ⊥) :
    (normalizeByQuantile G hne).graph = G.graph := by
  unfold normalizeByQuantile; rfl

/-- Edge weight evaluation for `normalizeByQuantile G hne`. -/
@[simp]
theorem normalizeByQuantile_weight [Fintype V] (G : WeightedGraph V) (hne : G.graph ≠ ⊥)
    (u v : V) :
    (normalizeByQuantile G hne).weight u v = (edgeQuantile G)⁻¹ * G.weight u v := by
  unfold normalizeByQuantile; rfl

/-- Symmetric `edgeWeight` evaluation for `normalizeByQuantile G hne`. -/
@[simp]
theorem edgeWeight_normalizeByQuantile [Fintype V] (G : WeightedGraph V) (hne : G.graph ≠ ⊥)
    (e : Sym2 V) :
    edgeWeight (normalizeByQuantile G hne) e = (edgeQuantile G)⁻¹ * edgeWeight G e := by
  induction e using Sym2.inductionOn with
  | _ u v => simp [normalizeByQuantile]

/-- Normalizing by `edgeQuantile` sets the empirical `0.9`-quantile of edge weights equal to `1`. -/
@[simp]
theorem edgeQuantile_normalizeByQuantile [Fintype V] (G : WeightedGraph V) (hne : G.graph ≠ ⊥) :
    edgeQuantile (normalizeByQuantile G hne) = 1 := by
  rw [normalizeByQuantile_def, edgeQuantile_scaleGraph _ G hne]
  exact inv_mul_cancel₀ (edgeQuantile_pos G hne).ne'

/-- Scale invariance of `normalizeByQuantile`: multiplying all edge weights of `G` by any positive
constant `c > 0` leaves `normalizeByQuantile` unchanged. -/
theorem normalizeByQuantile_scaleGraph [Fintype V] {c : ℝ} (hc : 0 < c) (G : WeightedGraph V)
    (hne : G.graph ≠ ⊥) :
    normalizeByQuantile (scaleGraph hc G) hne = normalizeByQuantile G hne := by
  ext u v
  · rfl
  · change (edgeQuantile (scaleGraph hc G))⁻¹ * (scaleGraph hc G).weight u v =
      (edgeQuantile G)⁻¹ * G.weight u v
    rw [edgeQuantile_scaleGraph hc G hne, scaleGraph_weight, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left₀ hc.ne']

end AuxGraph

end Papers.arxiv_2503_11910
