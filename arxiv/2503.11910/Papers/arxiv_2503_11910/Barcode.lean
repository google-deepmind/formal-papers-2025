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

public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceBarcode
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Papers.arxiv_2503_11910.Defs

import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# RTD-Lite Barcode, Direct and Simplified Algorithms, and Propositions 1 and 2

Formalizes Section 3 of Tulchinskii et al. (arXiv:2503.11910v1):

- Sorted minimum spanning trees (`IsSortedMST`) on finite connected weighted graphs, with
  existence proved via Kruskal's greedy algorithm
  (`PaperLib.Optimization.Combinatorial.SpanningTree`).
- **Algorithm 1**: the RTD-Lite closing-edge assignment
  `closingIdx`/`closingEdge`, the pair-list barcode `rtdLiteBarcode`, the half-open persistence
  barcode multiset `rtdLiteIntervals`, and the total bar length `rtdLiteSum`.
- **Proposition 1**: validity of every RTD-Lite interval, $c_e \le a_{t(e)}$, proved by the
  MST cycle/cut property on the auxiliary graph $C$.
- **Algorithm 2**: simplified sum-only computation
  `rtdLiteSumOnly` equal to $\sum_{e \in T_A} a_e - \sum_{e \in T_C} c_e$.
- **Proposition 2**: correctness of Algorithm 2, proved by showing that the closing-edge map
  $k \mapsto \mathrm{closingIdx}(k)$ is a bijection between the sorted MSTs $T_C$ and $T_A$, so
  $\sum_{e \in T_C} (a_{t(e)} - c_e) = s_A - s_C$, together with MST-choice invariance of
  `rtdLiteSumOnly` and `rtdLiteSum`.

## Main declarations

- `Papers.arxiv_2503_11910.IsMinSpanningTree`, `Papers.arxiv_2503_11910.IsSortedMST`,
  `Papers.arxiv_2503_11910.exists_isSortedMST`.
- `Papers.arxiv_2503_11910.subForestGraph`, `Papers.arxiv_2503_11910.tempGraph`,
  `Papers.arxiv_2503_11910.closingIdx`, `Papers.arxiv_2503_11910.closingEdge`,
  `Papers.arxiv_2503_11910.rtdLiteBarcode`, `Papers.arxiv_2503_11910.rtdLiteSum`.
- `Papers.arxiv_2503_11910.rtdLite_interval_valid` (Proposition 1).
- `Papers.arxiv_2503_11910.mstWeightSum`, `Papers.arxiv_2503_11910.rtdLiteSumOnly`
  (Algorithm 2).
- `Papers.arxiv_2503_11910.closingIdx_injective`,
  `Papers.arxiv_2503_11910.closingIdx_bijective`,
  `Papers.arxiv_2503_11910.rtdLiteSum_eq_rtdLiteSumOnly` (Proposition 2).
- `Papers.arxiv_2503_11910.rtdLiteIntervals`.

## Source correspondence

- `main.tex` (arXiv:2503.11910v1):
  - Algorithm 1: `subForestGraph`, `tempGraph`, `closingIdx`,
    `closingEdge`, `rtdLiteBarcode`, `rtdLiteSum`.
  - Proposition 1 (Section 3.1): `rtdLite_interval_valid`.
  - Algorithm 2: `mstWeightSum`, `rtdLiteSumOnly`.
  - Proposition 2 (Section 3.2): `closingIdx_injective`, `closingIdx_bijective`,
    `rtdLiteSum_eq_rtdLiteSumOnly`.

## Formalization Notes

Proposition 1 and Proposition 2 hold verbatim as stated in `arXiv:2503.11910v1`. Half-open
intervals `[c_e, a_{t(e)})` are additionally provided in `rtdLiteIntervals` for the exact
dimension count of Appendix H, Lemma H.1 (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2503_11910

open SimpleGraph PaperLib.SimpleGraph Finset

/-! ### Minimum Spanning Trees and Sorted Enumerations -/

section MinSpanningTree

variable {V : Type*}

/-- A finite edge set `T : Finset (Sym2 V)` is a minimum spanning tree (MST) of a weighted graph
`G` if `T` is a spanning tree of `G.graph` minimizing `∑ e ∈ T, edgeWeight G e` over all spanning
trees of `G.graph`. -/
@[expose] def IsMinSpanningTree (G : WeightedGraph V) (T : Finset (Sym2 V)) : Prop :=
  G.graph.IsSpanningTree (T : Set (Sym2 V)) ∧
    ∀ T' : Finset (Sym2 V), G.graph.IsSpanningTree (T' : Set (Sym2 V)) →
      ∑ e ∈ T, edgeWeight G e ≤ ∑ e ∈ T', edgeWeight G e

/-- Definitional unfolding of `IsMinSpanningTree`. -/
theorem isMinSpanningTree_iff {G : WeightedGraph V} {T : Finset (Sym2 V)} :
    IsMinSpanningTree G T ↔
      G.graph.IsSpanningTree (T : Set (Sym2 V)) ∧
        ∀ T' : Finset (Sym2 V), G.graph.IsSpanningTree (T' : Set (Sym2 V)) →
          ∑ e ∈ T, edgeWeight G e ≤ ∑ e ∈ T', edgeWeight G e := Iff.rfl

/-- Any two minimum spanning trees of `G` have the same total edge weight. -/
theorem IsMinSpanningTree.sum_eq {G : WeightedGraph V} {T₁ T₂ : Finset (Sym2 V)}
    (h₁ : IsMinSpanningTree G T₁) (h₂ : IsMinSpanningTree G T₂) :
    ∑ e ∈ T₁, edgeWeight G e = ∑ e ∈ T₂, edgeWeight G e :=
  le_antisymm (h₁.2 T₂ h₂.1) (h₂.2 T₁ h₁.1)

/-- MST Cycle Property: for any minimum spanning tree `T` of a finite weighted graph `G`, every
edge `s(u, v)` of `G` and every edge `f` on the unique `T`-path between `u` and `v` satisfies
`edgeWeight G f ≤ edgeWeight G s(u, v)`. -/
theorem IsMinSpanningTree.cycle_property [Finite V] {G : WeightedGraph V} {T : Finset (Sym2 V)}
    (hT : IsMinSpanningTree G T) {u v : V} (huv : G.graph.Adj u v)
    (p : (fromEdgeSet (T : Set (Sym2 V))).Walk u v) (hp : p.IsPath)
    {f : Sym2 V} (hf : f ∈ p.edges) :
    edgeWeight G f ≤ edgeWeight G s(u, v) := by
  have hcyc :=
    (spanning_tree_min_cost_iff_cycle_optimality (G := G.graph) (edgeWeight G) hT.1.1 hT.1.2).mp
      hT.2
  exact (hT.1.forall_sdiff_mem_edges_le_iff (edgeWeight G)).mp hcyc huv p hp f hf

/-- Every walk in `G` between the endpoints of an edge `f ∈ T` of a minimum spanning tree `T`
contains an edge of weight at least `edgeWeight G f`. -/
theorem IsMinSpanningTree.exists_edge_weight_ge_of_walk [Finite V] {G : WeightedGraph V}
    {T : Finset (Sym2 V)} (hT : IsMinSpanningTree G T) {u v : V}
    (hf : s(u, v) ∈ T) (q : G.graph.Walk u v) :
    ∃ e ∈ q.edges, edgeWeight G s(u, v) ≤ edgeWeight G e := by
  have _ : Fintype V := Fintype.ofFinite V
  have hcut :=
    (spanning_tree_min_cost_iff_cut_optimality (G := G.graph) (edgeWeight G) hT.1.1 hT.1.2).mp
      hT.2
  have hadjT : (fromEdgeSet (T : Set (Sym2 V))).Adj u v := by
    rw [← mem_edgeSet, edgeSet_fromEdgeSet_of_subset hT.1.1]; exact hf
  have hbr : (fromEdgeSet (T : Set (Sym2 V))).IsBridge s(u, v) :=
    isAcyclic_iff_forall_adj_isBridge.mp hT.1.2.isAcyclic hadjT
  obtain ⟨d, hdq, hd1, hd2⟩ := q.exists_boundary_dart
    ((fromEdgeSet (T : Set (Sym2 V))).edgeSide u v)
    (Finset.mem_coe.mpr (self_mem_edgeSide _ u v))
    (fun hv ↦ hbr.notMem_edgeSide (Finset.mem_coe.mp hv))
  refine ⟨d.edge, List.mem_map_of_mem hdq, ?_⟩
  have hcr : d.edge.Crosses ((fromEdgeSet (T : Set (Sym2 V))).edgeSide u v) :=
    Sym2.crosses_mk_iff.mpr (Or.inl ⟨hd1, hd2⟩)
  exact hcut hf d.edge (q.edges_subset_edgeSet (List.mem_map_of_mem hdq)) hcr

/-- Endpoint-reachability predicate for an unordered pair `e : Sym2 V` in a graph `H`: true iff the
two endpoints of `e` lie in the same connected component of `H`. -/
def EndsReachable (H : SimpleGraph V) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨H.Reachable, fun _ _ ↦ propext reachable_comm⟩ e

/-- Evaluation of `EndsReachable` on `s(u, v)`. -/
@[simp]
theorem endsReachable_mk (H : SimpleGraph V) (u v : V) :
    EndsReachable H s(u, v) ↔ H.Reachable u v := Iff.rfl

/-- `EndsReachable` is monotone under subgraph inclusion. -/
theorem EndsReachable.mono {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) {e : Sym2 V}
    (he : EndsReachable H₁ e) : EndsReachable H₂ e := by
  induction e using Sym2.inductionOn with
  | _ u v => exact Reachable.mono h he

/-- Total edge weight `s_G = ∑ e ∈ T, w_e` of a finite edge set `T` in `G`. -/
def mstWeightSum (G : WeightedGraph V) (T : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ T, edgeWeight G e

/-- Simplified sum-only RTD-Lite discrepancy `s_A - s_C` computed directly as the difference
between the total edge weight of `T_A` in `A` and the total edge weight of `T_C` in
`auxGraph A B`. -/
noncomputable def rtdLiteSumOnly (A B : WeightedGraph V) (T_A T_C : Finset (Sym2 V)) : ℝ :=
  mstWeightSum A T_A - mstWeightSum (auxGraph A B) T_C

/-- Definitional formula for `rtdLiteSumOnly`. -/
theorem rtdLiteSumOnly_def (A B : WeightedGraph V) (T_A T_C : Finset (Sym2 V)) :
    rtdLiteSumOnly A B T_A T_C =
      ∑ e ∈ T_A, edgeWeight A e - ∑ e ∈ T_C, edgeWeight (auxGraph A B) e := by
  unfold rtdLiteSumOnly mstWeightSum; rfl

/-- `rtdLiteSumOnly` is invariant under the choice of minimum spanning trees `T_A` and `T_C`. -/
theorem rtdLiteSumOnly_eq_of_isMinSpanningTree {A B : WeightedGraph V}
    {T_A T_A' T_C T_C' : Finset (Sym2 V)}
    (hA : IsMinSpanningTree A T_A) (hA' : IsMinSpanningTree A T_A')
    (hC : IsMinSpanningTree (auxGraph A B) T_C) (hC' : IsMinSpanningTree (auxGraph A B) T_C') :
    rtdLiteSumOnly A B T_A T_C = rtdLiteSumOnly A B T_A' T_C' := by
  rw [rtdLiteSumOnly_def, rtdLiteSumOnly_def, hA.sum_eq hA', hC.sum_eq hC']

/-- Helper: adding one edge `s(x, y)` to a graph `H` connects two vertices `u` and `v` only if
either `H.Reachable u v`, or (`H.Reachable u x ∧ H.Reachable v y`), or
(`H.Reachable u y ∧ H.Reachable v x`). -/
private theorem reachable_sup_edge_iff {H : SimpleGraph V} {x y u v : V} :
    (H ⊔ fromEdgeSet {s(x, y)}).Reachable u v ↔
      H.Reachable u v ∨
        (H.Reachable u x ∧ H.Reachable v y) ∨
        (H.Reachable u y ∧ H.Reachable v x) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl .rfl
    | @cons a b c hab _ ih =>
      have hab' : H.Reachable a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
        rcases hab with hH | hE
        · exact Or.inl hH.reachable
        · rw [fromEdgeSet_adj] at hE
          rcases Sym2.eq_iff.mp hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      rcases hab' with hH | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hbc | ⟨hbx, hcy⟩ | ⟨hby, hcx⟩
        · exact Or.inl (hH.trans hbc)
        · exact Or.inr (Or.inl ⟨hH.trans hbx, hcy⟩)
        · exact Or.inr (Or.inr ⟨hH.trans hby, hcx⟩)
      · rcases ih with hyc | ⟨hyx, hcy⟩ | ⟨hyy, hcx⟩
        · exact Or.inr (Or.inl ⟨.rfl, hyc.symm⟩)
        · exact Or.inr (Or.inl ⟨.rfl, hcy⟩)
        · exact Or.inl hcx.symm
      · rcases ih with hxc | ⟨hxx, hcy⟩ | ⟨hxy, hcx⟩
        · exact Or.inr (Or.inr ⟨.rfl, hxc.symm⟩)
        · exact Or.inl hcy.symm
        · exact Or.inr (Or.inr ⟨.rfl, hcx⟩)
  · rintro (h | ⟨hux, hvy⟩ | ⟨huy, hvx⟩)
    · exact h.mono le_sup_left
    · by_cases hxy : x = y
      · subst hxy; exact (hux.trans hvy.symm).mono le_sup_left
      · have hadj : (H ⊔ fromEdgeSet {s(x, y)}).Adj x y :=
          Or.inr (by simp [fromEdgeSet_adj, hxy])
        exact (hux.mono le_sup_left).trans (hadj.reachable.trans (hvy.symm.mono le_sup_left))
    · by_cases hxy : x = y
      · subst hxy; exact (huy.trans hvx.symm).mono le_sup_left
      · have hadj : (H ⊔ fromEdgeSet {s(x, y)}).Adj y x :=
          Or.inr (by simp [fromEdgeSet_adj, Ne.symm hxy])
        exact (huy.mono le_sup_left).trans (hadj.reachable.trans (hvx.symm.mono le_sup_left))

end MinSpanningTree

/-! ### Sorted MSTs, Algorithm 1, Proposition 1, and Proposition 2 -/

section SortedMST

variable {V : Type*} [Fintype V]

/-- Helper: any finite set `S` equipped with a real valuation `w : α → ℝ` admits a bijection
`σ : Fin S.card ≃ S` along which `w ∘ Subtype.val ∘ σ` is nondecreasing. -/
private theorem exists_sorted_equiv {α : Type*} (S : Finset α) (w : α → ℝ) :
    ∃ σ : Fin S.card ≃ ↥S, Monotone (fun i ↦ w (σ i).1) := by
  classical
  let e0 : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let r : ↥S → ↥S → Prop := fun x y ↦
    w x.1 < w y.1 ∨ (w x.1 = w y.1 ∧ e0.symm x ≤ e0.symm y)
  have htrans : IsTrans ↥S r := ⟨fun a b c h₁ h₂ ↦ by
    rcases h₁ with h₁ | ⟨hw₁, hi₁⟩
    · rcases h₂ with h₂ | ⟨hw₂, _⟩
      · exact Or.inl (lt_trans h₁ h₂)
      · exact Or.inl (hw₂ ▸ h₁)
    · rcases h₂ with h₂ | ⟨hw₂, hi₂⟩
      · exact Or.inl (hw₁.symm ▸ h₂)
      · exact Or.inr ⟨hw₁.trans hw₂, le_trans hi₁ hi₂⟩⟩
  have hantisymm : Std.Antisymm r := ⟨fun a b h₁ h₂ ↦ by
    rcases h₁ with h₁ | ⟨hw₁, hi₁⟩
    · rcases h₂ with h₂ | ⟨hw₂, _⟩
      · exact (lt_asymm h₁ h₂).elim
      · exact (ne_of_lt h₁ hw₂.symm).elim
    · rcases h₂ with h₂ | ⟨_, hi₂⟩
      · exact (ne_of_lt h₂ hw₁.symm).elim
      · exact e0.symm.injective (le_antisymm hi₁ hi₂)⟩
  have htotal : Std.Total r := ⟨fun a b ↦ by
    rcases lt_trichotomy (w a.1) (w b.1) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (e0.symm a) (e0.symm b) with hi | hi
      · exact Or.inl (Or.inr ⟨h, hi⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hi⟩)
    · exact Or.inr (Or.inl h)⟩
  let l : List ↥S := (Finset.univ : Finset ↥S).sort r
  have hnodup : l.Nodup := Finset.sort_nodup (s := (Finset.univ : Finset ↥S)) (r := r)
  have hlen : l.length = S.card := by
    rw [Finset.length_sort, Finset.card_univ, Fintype.card_coe]
  let σ : Fin S.card ≃ ↥S :=
    (Fin.castOrderIso hlen.symm).toEquiv.trans
      (Equiv.ofBijective (fun i : Fin l.length ↦ l[i])
        ⟨fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij),
         fun x ↦ by
           have hx : x ∈ l := (Finset.mem_sort r).mpr (Finset.mem_univ x)
           obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
           exact ⟨⟨i, hi⟩, rfl⟩⟩)
  refine ⟨σ, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hsorted := Finset.pairwise_sort (Finset.univ : Finset ↥S) r
    have hi_lt : i.1 < l.length := by rw [hlen]; exact i.2
    have hj_lt : j.1 < l.length := by rw [hlen]; exact j.2
    have hr : r l[i.1] l[j.1] :=
      List.pairwise_iff_getElem.mp hsorted i.1 j.1 hi_lt hj_lt hlt
    rcases hr with hltw | ⟨heqw, _⟩
    · exact le_of_lt hltw
    · exact le_of_eq heqw

/-- The finite image finset of an edge enumeration `T : Fin (Fintype.card V - 1) → Sym2 V`. -/
noncomputable def mstEdgeFinset (T : Fin (Fintype.card V - 1) → Sym2 V) : Finset (Sym2 V) := by
  classical exact Finset.univ.image T

/-- Membership characterization for `mstEdgeFinset`. -/
@[simp]
theorem mem_mstEdgeFinset {T : Fin (Fintype.card V - 1) → Sym2 V} {e : Sym2 V} :
    e ∈ mstEdgeFinset T ↔ ∃ i, T i = e := by
  classical simp [mstEdgeFinset]

/-- Coercion of `mstEdgeFinset T` to `Set (Sym2 V)` equals `Set.range T`. -/
@[simp]
theorem coe_mstEdgeFinset (T : Fin (Fintype.card V - 1) → Sym2 V) :
    (mstEdgeFinset T : Set (Sym2 V)) = Set.range T := by
  ext e; simp

/-- A sorted enumeration `T : Fin (Fintype.card V - 1) → Sym2 V` of a minimum spanning tree of `G`,
ordered nondecreasingly by edge weight. -/
structure IsSortedMST (G : WeightedGraph V) (T : Fin (Fintype.card V - 1) → Sym2 V) : Prop where
  /-- Distinct indices enumerate distinct edges. -/
  injective : Function.Injective T
  /-- Edge weights are nondecreasing along the enumeration. -/
  monotone : Monotone (fun i ↦ edgeWeight G (T i))
  /-- The image finset is a minimum spanning tree of `G`. -/
  isMST : IsMinSpanningTree G (mstEdgeFinset T)

/-- Every edge of a sorted MST `T` belongs to `G.graph.edgeSet`. -/
theorem IsSortedMST.mem_edgeSet {G : WeightedGraph V}
    {T : Fin (Fintype.card V - 1) → Sym2 V} (hT : IsSortedMST G T)
    (i : Fin (Fintype.card V - 1)) : T i ∈ G.graph.edgeSet :=
  hT.isMST.1.1 (Finset.mem_coe.mpr (mem_mstEdgeFinset.mpr ⟨i, rfl⟩))

/-- Every edge of a sorted MST `T` is non-diagonal (`¬ (T i).IsDiag`). -/
theorem IsSortedMST.not_isDiag {G : WeightedGraph V}
    {T : Fin (Fintype.card V - 1) → Sym2 V} (hT : IsSortedMST G T)
    (i : Fin (Fintype.card V - 1)) : ¬ (T i).IsDiag :=
  G.graph.not_isDiag_of_mem_edgeSet (hT.mem_edgeSet i)

/-- The image finset of a sorted MST `T` has edge sum equal to `∑ i, edgeWeight G (T i)`. -/
theorem IsSortedMST.sum_image_eq {G : WeightedGraph V}
    {T : Fin (Fintype.card V - 1) → Sym2 V} (hT : IsSortedMST G T) :
    ∑ e ∈ mstEdgeFinset T, edgeWeight G e = ∑ i, edgeWeight G (T i) := by
  classical
  unfold mstEdgeFinset
  exact Finset.sum_image fun _ _ _ _ h ↦ hT.injective h

/-- The underlying graph `fromEdgeSet (Set.range T)` of a sorted MST is a tree. -/
theorem IsSortedMST.isTree_range {G : WeightedGraph V}
    {T : Fin (Fintype.card V - 1) → Sym2 V} (hT : IsSortedMST G T) :
    (fromEdgeSet (Set.range T)).IsTree := by
  simpa only [coe_mstEdgeFinset] using hT.isMST.1.2

/-- Every finite connected weighted graph admits a sorted minimum spanning tree `T`, constructed
via Kruskal's greedy algorithm (`SimpleGraph.Connected.kruskal_minimum_spanning_tree`) and weight
sorting. -/
theorem exists_isSortedMST (G : WeightedGraph V) (hG : G.graph.Connected) :
    ∃ T : Fin (Fintype.card V - 1) → Sym2 V, IsSortedMST G T := by
  classical
  let _ : Fintype G.graph.edgeSet := Fintype.ofFinite _
  obtain ⟨τ, hτ_mono⟩ := exists_sorted_equiv G.graph.edgeFinset (edgeWeight G)
  have hkr := hG.kruskal_minimum_spanning_tree hτ_mono
  set F := G.graph.kruskalFinset τ
  have hF_mst : IsMinSpanningTree G F := ⟨hkr.1, hkr.2.2.2⟩
  have hF_card : F.card = Fintype.card V - 1 := hkr.2.2.1
  obtain ⟨σ, hσ_mono⟩ := exists_sorted_equiv F (edgeWeight G)
  let T : Fin (Fintype.card V - 1) → Sym2 V :=
    fun i ↦ (σ (Fin.cast hF_card.symm i)).1
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i j hij
    have hsub : σ (Fin.cast hF_card.symm i) = σ (Fin.cast hF_card.symm j) := Subtype.ext hij
    have hcast : Fin.cast hF_card.symm i = Fin.cast hF_card.symm j := σ.injective hsub
    exact Fin.ext (by simpa using congrArg Fin.val hcast)
  · intro i j hij
    exact hσ_mono (Fin.mk_le_mk.mpr hij)
  · have himg : mstEdgeFinset T = F := by
      ext e
      simp only [mem_mstEdgeFinset, T]
      constructor
      · rintro ⟨i, rfl⟩; exact (σ (Fin.cast hF_card.symm i)).2
      · intro he
        refine ⟨Fin.cast hF_card (σ.symm ⟨e, he⟩), ?_⟩
        simp
    rwa [himg]

/-! ### RTD-Lite Closing-Edge Barcode and Interval Validity -/

/-- Edge set of the prefix sub-forest containing all edges of `T_C` strictly before index `k`. -/
def subForestEdges (T_C : Fin (Fintype.card V - 1) → Sym2 V)
    (k : Fin (Fintype.card V - 1)) : Set (Sym2 V) :=
  {e | ∃ j : Fin (Fintype.card V - 1), j < k ∧ T_C j = e}

/-- Prefix sub-forest at index `k`, containing all edges `T_C j` with `j < k`. -/
def subForestGraph (T_C : Fin (Fintype.card V - 1) → Sym2 V)
    (k : Fin (Fintype.card V - 1)) : SimpleGraph V :=
  fromEdgeSet (subForestEdges T_C k)

/-- Edge set obtained by adding the first `m` edges `T_A 0, ..., T_A (m - 1)` to
`subForestEdges T_C k`. -/
def tempEdges (T_C T_A : Fin (Fintype.card V - 1) → Sym2 V)
    (k : Fin (Fintype.card V - 1)) (m : ℕ) : Set (Sym2 V) :=
  subForestEdges T_C k ∪ {e | ∃ i : Fin (Fintype.card V - 1), i.1 < m ∧ T_A i = e}

/-- Temporary graph obtained at index `k` after adding the first `m` edges of `T_A` to
`subForestGraph T_C k`. -/
def tempGraph (T_C T_A : Fin (Fintype.card V - 1) → Sym2 V)
    (k : Fin (Fintype.card V - 1)) (m : ℕ) : SimpleGraph V :=
  fromEdgeSet (tempEdges T_C T_A k m)

/-- Adjacency characterization for `tempGraph`. -/
theorem tempGraph_adj (T_C T_A : Fin (Fintype.card V - 1) → Sym2 V)
    (k : Fin (Fintype.card V - 1)) (m : ℕ) (u v : V) :
    (tempGraph T_C T_A k m).Adj u v ↔
      ((∃ j < k, T_C j = s(u, v)) ∨ (∃ i : Fin (Fintype.card V - 1), i.1 < m ∧ T_A i = s(u, v))) ∧
        u ≠ v := by
  simp only [tempGraph, tempEdges, subForestEdges, fromEdgeSet_adj, Set.mem_union,
    Set.mem_ofPred_eq]

/-- `tempEdges` is monotone in `m`. -/
theorem tempEdges_mono (T_C T_A : Fin (Fintype.card V - 1) → Sym2 V)
    (k : Fin (Fintype.card V - 1)) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    tempEdges T_C T_A k m₁ ⊆ tempEdges T_C T_A k m₂ := by
  rintro e (he | ⟨i, hi, rfl⟩)
  · exact Or.inl he
  · exact Or.inr ⟨i, lt_of_lt_of_le hi h, rfl⟩

/-- `tempGraph` is monotone in `m`. -/
theorem tempGraph_mono (T_C T_A : Fin (Fintype.card V - 1) → Sym2 V)
    (k : Fin (Fintype.card V - 1)) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    tempGraph T_C T_A k m₁ ≤ tempGraph T_C T_A k m₂ :=
  fromEdgeSet_mono (tempEdges_mono T_C T_A k h)

/-- At `m = 0`, `tempGraph T_C T_A k 0` coincides with `subForestGraph T_C k`. -/
@[simp]
theorem tempGraph_zero (T_C T_A : Fin (Fintype.card V - 1) → Sym2 V)
    (k : Fin (Fintype.card V - 1)) :
    tempGraph T_C T_A k 0 = subForestGraph T_C k := by
  unfold tempGraph tempEdges subForestGraph
  congr 1; ext e; simp

/-- At `m = Fintype.card V - 1`, `tempGraph` contains the entire tree `fromEdgeSet (Set.range T_A)`,
so if `T_A` is a spanning tree then all vertices are reachable in `tempGraph`. -/
theorem endsReachable_tempGraph_last {A : WeightedGraph V}
    (T_C : Fin (Fintype.card V - 1) → Sym2 V)
    {T_A : Fin (Fintype.card V - 1) → Sym2 V} (hT_A : IsSortedMST A T_A)
    (k : Fin (Fintype.card V - 1)) (e : Sym2 V) :
    EndsReachable (tempGraph T_C T_A k (Fintype.card V - 1)) e := by
  have hle : fromEdgeSet (Set.range T_A) ≤ tempGraph T_C T_A k (Fintype.card V - 1) := by
    apply fromEdgeSet_mono
    rintro _ ⟨i, rfl⟩
    exact Or.inr ⟨i, i.2, rfl⟩
  induction e using Sym2.inductionOn with
  | _ u v => exact (hT_A.isTree_range.connected.preconnected u v).mono hle

/-- In the prefix sub-forest `subForestGraph T_C k` of an acyclic tree enumeration `T_C`, the
endpoints of `T_C k` are not yet connected. -/
theorem not_endsReachable_subForestGraph {G : WeightedGraph V}
    {T_C : Fin (Fintype.card V - 1) → Sym2 V} (hT_C : IsSortedMST G T_C)
    (k : Fin (Fintype.card V - 1)) :
    ¬ EndsReachable (subForestGraph T_C k) (T_C k) := by
  have hsub : subForestEdges T_C k ⊆ Set.range T_C \ {T_C k} := by
    rintro _ ⟨j, hjk, rfl⟩
    refine ⟨⟨j, rfl⟩, ?_⟩
    simp only [Set.mem_singleton_iff]
    exact fun h ↦ ne_of_lt hjk (hT_C.injective h)
  have hle : subForestGraph T_C k ≤ (fromEdgeSet (Set.range T_C)).deleteEdges {T_C k} := by
    rw [deleteEdges_fromEdgeSet]
    exact fromEdgeSet_mono hsub
  have hmem : T_C k ∈ (fromEdgeSet (Set.range T_C)).edgeSet := by
    rw [edgeSet_fromEdgeSet]
    exact ⟨⟨k, rfl⟩, by simpa using hT_C.not_isDiag k⟩
  generalize he : T_C k = e at hle hmem ⊢
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro hreach
    have hadj : (fromEdgeSet (Set.range T_C)).Adj u v :=
      (fromEdgeSet (Set.range T_C)).mem_edgeSet.mp hmem
    have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT_C.isTree_range.isAcyclic hadj
    exact (isBridge_iff.mp hbr) (hreach.mono hle)

/-- For any sorted minimum spanning trees `T_C` of `C` and `T_A` of `A`, there exists a step `m`
such that adding the first `m + 1` edges of `T_A` to `subForestGraph T_C k` connects the endpoints
of `T_C k`. -/
theorem exists_closing_step {A C : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST C T_C) (hT_A : IsSortedMST A T_A)
    (k : Fin (Fintype.card V - 1)) :
    ∃ m : ℕ, EndsReachable (tempGraph T_C T_A k (m + 1)) (T_C k) := by
  have hlast := endsReachable_tempGraph_last T_C hT_A k (T_C k)
  have h0 : ¬ EndsReachable (tempGraph T_C T_A k 0) (T_C k) := by
    rw [tempGraph_zero]; exact not_endsReachable_subForestGraph hT_C k
  have hpos : 0 < Fintype.card V - 1 := Nat.pos_of_ne_zero fun h0' ↦ by
    rw [h0'] at hlast; exact h0 hlast
  refine ⟨Fintype.card V - 1 - 1, ?_⟩
  rwa [Nat.sub_add_cancel hpos]

/-- Existence of a closing index `i : Fin (Fintype.card V - 1)` for `T_C k`: the endpoints of
`T_C k` are disconnected in `tempGraph T_C T_A k i.1` and connected in
`tempGraph T_C T_A k (i.1 + 1)`. -/
theorem exists_closingIdx_spec {A C : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST C T_C) (hT_A : IsSortedMST A T_A)
    (k : Fin (Fintype.card V - 1)) :
    ∃ i : Fin (Fintype.card V - 1),
      ¬ EndsReachable (tempGraph T_C T_A k i.1) (T_C k) ∧
        EndsReachable (tempGraph T_C T_A k (i.1 + 1)) (T_C k) := by
  classical
  let m := Nat.find (exists_closing_step hT_C hT_A k)
  have hlast := endsReachable_tempGraph_last T_C hT_A k (T_C k)
  have h0 : ¬ EndsReachable (tempGraph T_C T_A k 0) (T_C k) := by
    rw [tempGraph_zero]; exact not_endsReachable_subForestGraph hT_C k
  have hpos : 0 < Fintype.card V - 1 := Nat.pos_of_ne_zero fun h0' ↦ by
    rw [h0'] at hlast; exact h0 hlast
  have hm_le : m ≤ Fintype.card V - 1 - 1 :=
    Nat.find_min' (exists_closing_step hT_C hT_A k) (by rwa [Nat.sub_add_cancel hpos])
  refine ⟨⟨m, by omega⟩, ?_, Nat.find_spec (exists_closing_step hT_C hT_A k)⟩
  dsimp only
  cases hm : m with
  | zero => exact h0
  | succ m' =>
    have hlt : m' < Nat.find (exists_closing_step hT_C hT_A k) := by omega
    exact Nat.find_min (exists_closing_step hT_C hT_A k) hlt

/-- Index `i = closingIdx hT_C hT_A k` of the closing edge `t(e) = T_A i` for `e = T_C k`: the
unique index `i` such that adding `T_A 0, ..., T_A (i - 1)` to `subForestGraph T_C k` does not
connect the endpoints of `T_C k`, while adding `T_A i` does. -/
noncomputable def closingIdx {A C : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST C T_C) (hT_A : IsSortedMST A T_A)
    (k : Fin (Fintype.card V - 1)) : Fin (Fintype.card V - 1) :=
  (exists_closingIdx_spec hT_C hT_A k).choose

/-- Closing edge `t(e) = T_A (closingIdx hT_C hT_A k)` assigned to `e = T_C k`. -/
@[expose] noncomputable def closingEdge {A C : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST C T_C) (hT_A : IsSortedMST A T_A)
    (k : Fin (Fintype.card V - 1)) : Sym2 V :=
  T_A (closingIdx hT_C hT_A k)

/-- Strictly before adding `closingEdge hT_C hT_A k` (after adding only the first
`closingIdx hT_C hT_A k` edges of `T_A` to `subForestGraph T_C k`), the endpoints of `T_C k` are
not yet connected. -/
theorem not_endsReachable_tempGraph_closingIdx {A C : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST C T_C) (hT_A : IsSortedMST A T_A)
    (k : Fin (Fintype.card V - 1)) :
    ¬ EndsReachable (tempGraph T_C T_A k (closingIdx hT_C hT_A k).1) (T_C k) :=
  (exists_closingIdx_spec hT_C hT_A k).choose_spec.1

/-- After adding edges `T_A 0, ..., T_A (closingIdx hT_C hT_A k)` to `subForestGraph T_C k`, the
endpoints of `T_C k` become connected. -/
theorem endsReachable_tempGraph_closingIdx_succ {A C : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST C T_C) (hT_A : IsSortedMST A T_A)
    (k : Fin (Fintype.card V - 1)) :
    EndsReachable (tempGraph T_C T_A k ((closingIdx hT_C hT_A k).1 + 1)) (T_C k) :=
  (exists_closingIdx_spec hT_C hT_A k).choose_spec.2

/-- Characterization of `closingIdx`: `i = closingIdx hT_C hT_A k` iff the endpoints of `T_C k` are
disconnected in `tempGraph T_C T_A k i.1` and connected in `tempGraph T_C T_A k (i.1 + 1)`. -/
theorem closingIdx_eq_iff {A C : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST C T_C) (hT_A : IsSortedMST A T_A)
    (k i : Fin (Fintype.card V - 1)) :
    closingIdx hT_C hT_A k = i ↔
      ¬ EndsReachable (tempGraph T_C T_A k i.1) (T_C k) ∧
        EndsReachable (tempGraph T_C T_A k (i.1 + 1)) (T_C k) := by
  constructor
  · rintro rfl
    exact ⟨not_endsReachable_tempGraph_closingIdx hT_C hT_A k,
      endsReachable_tempGraph_closingIdx_succ hT_C hT_A k⟩
  · rintro ⟨hnot, hreach⟩
    apply Fin.ext
    have hle : (closingIdx hT_C hT_A k).1 ≤ i.1 := by
      by_contra hlt
      have hsucc : i.1 + 1 ≤ (closingIdx hT_C hT_A k).1 := by omega
      exact not_endsReachable_tempGraph_closingIdx hT_C hT_A k
        (hreach.mono (tempGraph_mono T_C T_A k hsucc))
    have hge : i.1 ≤ (closingIdx hT_C hT_A k).1 := by
      by_contra hlt
      have hsucc : (closingIdx hT_C hT_A k).1 + 1 ≤ i.1 := by omega
      exact hnot ((endsReachable_tempGraph_closingIdx_succ hT_C hT_A k).mono
        (tempGraph_mono T_C T_A k hsucc))
    exact le_antisymm hle hge

/-- The RTD-Lite barcode as the indexed family of `Fintype.card V - 1` birth–death pairs
`(c_e, a_{t(e)})`, one for each edge `e = T_C k` of the sorted MST of `auxGraph A B`. -/
@[expose] noncomputable def rtdLiteBarcode {A B : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A) :
    Fin (Fintype.card V - 1) → ℝ × ℝ :=
  fun k ↦ (edgeWeight (auxGraph A B) (T_C k), edgeWeight A (closingEdge hT_C hT_A k))

/-- Pointwise evaluation of `rtdLiteBarcode`. -/
@[simp]
theorem rtdLiteBarcode_apply {A B : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A)
    (k : Fin (Fintype.card V - 1)) :
    rtdLiteBarcode hT_C hT_A k =
      (edgeWeight (auxGraph A B) (T_C k), edgeWeight A (closingEdge hT_C hT_A k)) := rfl

/-- Total bar length `RTDL(A, B)` summed over all pairs in `rtdLiteBarcode hT_C hT_A`. -/
@[expose] noncomputable def rtdLiteSum {A B : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A) : ℝ :=
  ∑ k, ((rtdLiteBarcode hT_C hT_A k).2 - (rtdLiteBarcode hT_C hT_A k).1)

/-- Definitional formula for `rtdLiteSum`. -/
theorem rtdLiteSum_def {A B : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A) :
    rtdLiteSum hT_C hT_A =
      ∑ k, (edgeWeight A (closingEdge hT_C hT_A k) - edgeWeight (auxGraph A B) (T_C k)) := rfl

/-- Validity of every RTD-Lite barcode pair: for sorted minimum spanning trees `T_C` of
`auxGraph A B` and `T_A` of `A` and every index `k`, the left endpoint `c_{T_C k}` is at most the
right endpoint `a_{closingEdge k}`.

In `tempGraph T_C T_A k (closingIdx k + 1)`, there is a walk between the endpoints of `T_C k`
using only edges of `T_C` with index `< k` and edges of `T_A` with index `≤ closingIdx k`. Any
edge of this walk crossing the fundamental cut of `T_C k` in `T_C` cannot be another edge of `T_C`,
so it is an edge `T_A j` (`j ≤ closingIdx k`), giving
`c_{T_C k} ≤ c_{T_A j} ≤ a_{T_A j} ≤ a_{closingEdge k}` by cut–cycle MST optimality on
`auxGraph A B`. -/
theorem rtdLite_interval_valid {A B : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A)
    (k : Fin (Fintype.card V - 1)) :
    (rtdLiteBarcode hT_C hT_A k).1 ≤ (rtdLiteBarcode hT_C hT_A k).2 := by
  simp only [rtdLiteBarcode_apply]
  set C := auxGraph A B
  set i := closingIdx hT_C hT_A k
  have hreach := endsReachable_tempGraph_closingIdx_succ hT_C hT_A k
  have hsub_C : tempGraph T_C T_A k (i.1 + 1) ≤ C.graph := by
    refine C.graph.fromEdgeSet_le.mpr ?_
    rintro e ⟨he_mem, _⟩
    rcases he_mem with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact hT_C.mem_edgeSet j
    · exact edgeSet_mono (le_sup_left : A.graph ≤ C.graph) (hT_A.mem_edgeSet j)
  have hT_C_img : T_C k ∈ mstEdgeFinset T_C := mem_mstEdgeFinset.mpr ⟨k, rfl⟩
  have hcut :=
    (spanning_tree_min_cost_iff_cut_optimality (G := C.graph) (edgeWeight C)
      hT_C.isMST.1.1 hT_C.isMST.1.2).mp hT_C.isMST.2
  generalize he : T_C k = e at hreach hT_C_img ⊢
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [endsReachable_mk] at hreach
    obtain ⟨w⟩ := hreach
    have hadjT : (fromEdgeSet (mstEdgeFinset T_C : Set (Sym2 V))).Adj u v := by
      rw [← mem_edgeSet, edgeSet_fromEdgeSet_of_subset hT_C.isMST.1.1]
      exact Finset.mem_coe.mpr hT_C_img
    have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT_C.isMST.1.2.isAcyclic hadjT
    obtain ⟨d, hdw, hd1, hd2⟩ := w.exists_boundary_dart
      ((fromEdgeSet (mstEdgeFinset T_C : Set (Sym2 V))).edgeSide u v)
      (Finset.mem_coe.mpr (self_mem_edgeSide _ u v))
      (fun hv ↦ hbr.notMem_edgeSide (Finset.mem_coe.mp hv))
    have hd_edge : d.edge ∈ (fromEdgeSet (tempEdges T_C T_A k (i.1 + 1))).edgeSet :=
      w.edges_subset_edgeSet (List.mem_map_of_mem hdw)
    rw [edgeSet_fromEdgeSet] at hd_edge
    have hcr : d.edge.Crosses
        ((fromEdgeSet (mstEdgeFinset T_C : Set (Sym2 V))).edgeSide u v) :=
      Sym2.crosses_mk_iff.mpr (Or.inl ⟨hd1, hd2⟩)
    rcases hd_edge.1 with ⟨j, hjk, hje⟩ | ⟨j, hji, hje⟩
    · exfalso
      have hmemT : d.edge ∈ (fromEdgeSet (mstEdgeFinset T_C : Set (Sym2 V))).edgeSet := by
        rw [edgeSet_fromEdgeSet_of_subset hT_C.isMST.1.1]
        exact Finset.mem_coe.mpr (hje ▸ mem_mstEdgeFinset.mpr ⟨j, rfl⟩)
      have heq := (hT_C.isMST.1.2.mem_and_crosses_edgeSide_iff_eq hadjT hmemT).mp hcr
      rw [← hje, ← he] at heq
      exact ne_of_lt hjk (hT_C.injective heq)
    · have hd_C : d.edge ∈ C.graph.edgeSet :=
        edgeSet_mono hsub_C (w.edges_subset_edgeSet (List.mem_map_of_mem hdw))
      have h1 : edgeWeight C s(u, v) ≤ edgeWeight C d.edge := hcut hT_C_img d.edge hd_C hcr
      have h2 : edgeWeight C d.edge ≤ edgeWeight A d.edge := by
        have hd_A : d.edge ∈ A.graph.edgeSet := hje ▸ hT_A.mem_edgeSet j
        generalize hd' : d.edge = f at hd_A ⊢
        induction f using Sym2.inductionOn with
        | _ x y => exact auxGraph_weight_le_left (A.graph.mem_edgeSet.mp hd_A)
      have h3 : edgeWeight A d.edge ≤ edgeWeight A (closingEdge hT_C hT_A k) := by
        rw [← hje, closingEdge]
        exact hT_A.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hji))
      exact (h1.trans h2).trans h3

/-- Nonnegativity of every bar length `a_{t(e)} - c_e` in the RTD-Lite barcode. -/
theorem rtdLite_bar_length_nonneg {A B : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A)
    (k : Fin (Fintype.card V - 1)) :
    0 ≤ (rtdLiteBarcode hT_C hT_A k).2 - (rtdLiteBarcode hT_C hT_A k).1 :=
  sub_nonneg.mpr (rtdLite_interval_valid hT_C hT_A k)

/-- Nonnegativity of `rtdLiteSum`. -/
theorem rtdLiteSum_nonneg {A B : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A) :
    0 ≤ rtdLiteSum hT_C hT_A :=
  Finset.sum_nonneg fun k _ ↦ rtdLite_bar_length_nonneg hT_C hT_A k

/-- The canonical half-open persistence intervals `[c_e, a_{t(e)})` of positive length in
`AlgebraicTopology.PersistenceInterval` extracted from the RTD-Lite barcode. -/
noncomputable def rtdLiteIntervals {A B : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A) :
    Multiset AlgebraicTopology.PersistenceInterval := by
  classical
  exact ((Finset.univ.filter fun k ↦ (rtdLiteBarcode hT_C hT_A k).1 <
      (rtdLiteBarcode hT_C hT_A k).2).attach.val).map fun ⟨k, hk⟩ ↦
    AlgebraicTopology.PersistenceInterval.ico
      (rtdLiteBarcode hT_C hT_A k).1
      (rtdLiteBarcode hT_C hT_A k).2
      (Finset.mem_filter.mp hk).2

/-- The number of intervals in `rtdLiteIntervals hT_C hT_A` containing `α` equals the number of
indices `idx : Fin (Fintype.card V - 1)` satisfying
`(rtdLiteBarcode hT_C hT_A idx).1 ≤ α ∧ α < (rtdLiteBarcode hT_C hT_A idx).2`. -/
theorem card_filter_toSet_rtdLiteIntervals {A B : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A) (α : ℝ)
    [DecidablePred fun I : AlgebraicTopology.PersistenceInterval ↦ α ∈ I.toSet] :
    ((rtdLiteIntervals hT_C hT_A).filter fun I ↦ α ∈ I.toSet).card =
      (Finset.univ.filter fun idx ↦
        (rtdLiteBarcode hT_C hT_A idx).1 ≤ α ∧ α < (rtdLiteBarcode hT_C hT_A idx).2).card := by
  classical
  let d1 : DecidablePred (fun k : Fin (Fintype.card V - 1) ↦
    (rtdLiteBarcode hT_C hT_A k).1 < (rtdLiteBarcode hT_C hT_A k).2) := Classical.decPred _
  let posSet : Finset (Fin (Fintype.card V - 1)) :=
    @Finset.filter _ _ d1 Finset.univ
  have hrtd : rtdLiteIntervals hT_C hT_A =
      posSet.attach.val.map fun ⟨k, hk⟩ ↦
        AlgebraicTopology.PersistenceInterval.ico
          (rtdLiteBarcode hT_C hT_A k).1
          (rtdLiteBarcode hT_C hT_A k).2
          (Finset.mem_filter.mp hk).2 := rfl
  let f : {idx // idx ∈ posSet} → AlgebraicTopology.PersistenceInterval :=
    fun ⟨k, hk⟩ ↦ AlgebraicTopology.PersistenceInterval.ico
      (rtdLiteBarcode hT_C hT_A k).1
      (rtdLiteBarcode hT_C hT_A k).2
      (Finset.mem_filter.mp hk).2
  have hmap : rtdLiteIntervals hT_C hT_A = posSet.attach.val.map f := hrtd
  have hcongr : Multiset.filter (fun I ↦ α ∈ I.toSet) (rtdLiteIntervals hT_C hT_A) =
      Multiset.map f (posSet.attach.filter fun x ↦
        (rtdLiteBarcode hT_C hT_A x.1).1 ≤ α ∧ α < (rtdLiteBarcode hT_C hT_A x.1).2).val := by
    rw [hmap, Multiset.filter_map]
    congr 1
    rw [Finset.filter_val]
    refine Multiset.filter_congr fun ⟨k, hk⟩ _ ↦ ?_
    simp [f, AlgebraicTopology.RightBound.toPred_lt]
  rw [hcongr, Multiset.card_map, ← Finset.card_def]
  refine Finset.card_nbij Subtype.val ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hmem⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
  · exact fun a _ b _ h ↦ Subtype.ext h
  · intro idx hidx
    obtain ⟨_, hle, hlt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hidx)
    have hpos : idx ∈ posSet :=
      @Finset.mem_filter _ _ d1 Finset.univ idx |>.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hle hlt⟩
    refine ⟨⟨idx, hpos⟩, ?_, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hle, hlt⟩)

/-- Definitional formula for `closingEdge`. -/
@[simp]
theorem closingEdge_apply {A C : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST C T_C) (hT_A : IsSortedMST A T_A)
    (k : Fin (Fintype.card V - 1)) :
    closingEdge hT_C hT_A k = T_A (closingIdx hT_C hT_A k) := rfl

/-! ### Bijectivity of `closingIdx` and Sum-Only Equality -/

/-- Helper: `tempGraph T_C T_A k (i.1 + 1)` equals
`tempGraph T_C T_A k i.1 ⊔ fromEdgeSet {T_A i}`. -/
private theorem tempGraph_succ_eq_sup (T_C T_A : Fin (Fintype.card V - 1) → Sym2 V)
    (k i : Fin (Fintype.card V - 1)) :
    tempGraph T_C T_A k (i.1 + 1) =
      tempGraph T_C T_A k i.1 ⊔ fromEdgeSet {T_A i} := by
  unfold tempGraph
  rw [← fromEdgeSet_union]
  congr 1
  ext e
  simp only [tempEdges, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact Or.inl (Or.inr ⟨j, hlt, rfl⟩)
      · exact Or.inr (by congr 1; exact Fin.ext heq)
  · rintro ((h | ⟨j, hj, rfl⟩) | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · exact Or.inr ⟨i, Nat.lt_succ_self i.1, rfl⟩

/-- Helper: `tempGraph T_C T_A k₁ m ≤ tempGraph T_C T_A k₂ m` whenever `k₁ ≤ k₂`. -/
private theorem tempGraph_mono_left (T_C T_A : Fin (Fintype.card V - 1) → Sym2 V)
    {k₁ k₂ : Fin (Fintype.card V - 1)} (hk : k₁ ≤ k₂) (m : ℕ) :
    tempGraph T_C T_A k₁ m ≤ tempGraph T_C T_A k₂ m := by
  apply fromEdgeSet_mono
  rintro e (⟨j, hj, rfl⟩ | hA)
  · exact Or.inl ⟨j, lt_of_lt_of_le hj hk, rfl⟩
  · exact Or.inr hA

/-- Injectivity of the closing-edge index map `k ↦ closingIdx hT_C hT_A k` for any sorted minimum
spanning trees `T_C` of `C` and `T_A` of `A`: each edge of `T_A` is the closing edge for at most
one edge of `T_C`.

If `k₁ < k₂` shared the same closing index `i = closingIdx k₁ = closingIdx k₂` with
`T_A i = s(u⁰, v⁰)`, then in `H₂ := tempGraph T_C T_A k₂ i` (which contains
`tempGraph T_C T_A k₁ i` together with `T_C k₁`), the endpoints of `T_C k₁` connect to `u⁰` and
`v⁰`, so `u⁰` and `v⁰` are already connected in `H₂`; splicing with the paths from the endpoints of
`T_C k₂` to `u⁰` and `v⁰` connects `T_C k₂` inside `H₂`, contradicting `i = closingIdx k₂`. -/
theorem closingIdx_injective {A C : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST C T_C) (hT_A : IsSortedMST A T_A) :
    Function.Injective (closingIdx hT_C hT_A) := by
  intro k₁ k₂ hEq
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this hEq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  set i := closingIdx hT_C hT_A k₂
  have hi₁ : closingIdx hT_C hT_A k₁ = i := hEq
  set H₁ := tempGraph T_C T_A k₁ i.1
  set H₂ := tempGraph T_C T_A k₂ i.1
  have hH₁₂ : H₁ ≤ H₂ := tempGraph_mono_left T_C T_A hlt.le i.1
  have h_not₁ : ¬ EndsReachable H₁ (T_C k₁) := by
    simpa only [H₁, hi₁] using not_endsReachable_tempGraph_closingIdx hT_C hT_A k₁
  have h_yes₁ : EndsReachable (H₁ ⊔ fromEdgeSet {T_A i}) (T_C k₁) := by
    rw [← tempGraph_succ_eq_sup]
    simpa only [hi₁] using endsReachable_tempGraph_closingIdx_succ hT_C hT_A k₁
  have h_not₂ : ¬ EndsReachable H₂ (T_C k₂) :=
    not_endsReachable_tempGraph_closingIdx hT_C hT_A k₂
  have h_yes₂ : EndsReachable (H₂ ⊔ fromEdgeSet {T_A i}) (T_C k₂) := by
    rw [← tempGraph_succ_eq_sup]
    exact endsReachable_tempGraph_closingIdx_succ hT_C hT_A k₂
  have hk₁_in_H₂ : T_C k₁ ∈ H₂.edgeSet := by
    change T_C k₁ ∈ (fromEdgeSet (tempEdges T_C T_A k₂ i.1)).edgeSet
    rw [edgeSet_fromEdgeSet]
    exact ⟨Or.inl ⟨k₁, hlt, rfl⟩, by simpa using hT_C.not_isDiag k₁⟩
  generalize he₀ : T_A i = e₀ at h_yes₁ h_yes₂
  generalize he₁ : T_C k₁ = e₁ at h_not₁ h_yes₁ hk₁_in_H₂
  generalize he₂ : T_C k₂ = e₂ at h_not₂ h_yes₂
  induction e₀ using Sym2.inductionOn with
  | _ u0 v0 =>
    induction e₁ using Sym2.inductionOn with
    | _ u1 v1 =>
      induction e₂ using Sym2.inductionOn with
      | _ u2 v2 =>
        rw [endsReachable_mk] at h_not₁ h_yes₁ h_not₂ h_yes₂
        rw [reachable_sup_edge_iff] at h_yes₁ h_yes₂
        have hu1v1_H₂ : H₂.Reachable u1 v1 := (H₂.mem_edgeSet.mp hk₁_in_H₂).reachable
        have h1 : (H₂.Reachable u1 u0 ∧ H₂.Reachable v1 v0) ∨
            (H₂.Reachable u1 v0 ∧ H₂.Reachable v1 u0) := by
          rcases h_yes₁ with h | h | h
          · exact absurd h h_not₁
          · exact Or.inl ⟨h.1.mono hH₁₂, h.2.mono hH₁₂⟩
          · exact Or.inr ⟨h.1.mono hH₁₂, h.2.mono hH₁₂⟩
        have hu0v0 : H₂.Reachable u0 v0 := by
          rcases h1 with ⟨hu1u0, hv1v0⟩ | ⟨hu1v0, hv1u0⟩
          · exact hu1u0.symm.trans (hu1v1_H₂.trans hv1v0)
          · exact hv1u0.symm.trans (hu1v1_H₂.symm.trans hu1v0)
        rcases h_yes₂ with h | ⟨hu2u0, hv2v0⟩ | ⟨hu2v0, hv2u0⟩
        · exact h_not₂ h
        · exact h_not₂ (hu2u0.trans (hu0v0.trans hv2v0.symm))
        · exact h_not₂ (hu2v0.trans (hu0v0.symm.trans hv2u0.symm))

/-- Since `T_C` and `T_A` both have `Fintype.card V - 1` edges, `closingIdx` is a bijection. -/
theorem closingIdx_bijective {A C : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST C T_C) (hT_A : IsSortedMST A T_A) :
    Function.Bijective (closingIdx hT_C hT_A) :=
  Finite.injective_iff_bijective.mp (closingIdx_injective hT_C hT_A)

/-- The closing-edge assignment preserves total MST weight:
`∑ k, edgeWeight A (closingEdge hT_C hT_A k) = ∑ i, edgeWeight A (T_A i)`. -/
theorem sum_closingEdge_eq_sum_mst {A C : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST C T_C) (hT_A : IsSortedMST A T_A) :
    ∑ k, edgeWeight A (closingEdge hT_C hT_A k) = ∑ i, edgeWeight A (T_A i) :=
  Fintype.sum_bijective (closingIdx hT_C hT_A) (closingIdx_bijective hT_C hT_A) _ _
    fun _ ↦ rfl

/-- The sum of all bar lengths `rtdLiteSum hT_C hT_A` in the RTD-Lite barcode equals the difference
`rtdLiteSumOnly A B (mstEdgeFinset T_A) (mstEdgeFinset T_C)` between the total MST weights of `A`
and `auxGraph A B`. -/
theorem rtdLiteSum_eq_rtdLiteSumOnly {A B : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A) :
    rtdLiteSum hT_C hT_A = rtdLiteSumOnly A B (mstEdgeFinset T_A) (mstEdgeFinset T_C) := by
  rw [rtdLiteSum_def, Finset.sum_sub_distrib, sum_closingEdge_eq_sum_mst hT_C hT_A,
    rtdLiteSumOnly_def, hT_A.sum_image_eq, hT_C.sum_image_eq]

/-- `rtdLiteSum hT_C hT_A` agrees with `rtdLiteSumOnly A B T_A' T_C'` for *any* minimum spanning
trees `T_A'` of `A` and `T_C'` of `auxGraph A B` (hence is independent of the choice of MSTs and
tie-breaking orders). -/
theorem rtdLiteSum_eq_rtdLiteSumOnly_of_isMinSpanningTree {A B : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A)
    {T_A' T_C' : Finset (Sym2 V)}
    (hA' : IsMinSpanningTree A T_A') (hC' : IsMinSpanningTree (auxGraph A B) T_C') :
    rtdLiteSum hT_C hT_A = rtdLiteSumOnly A B T_A' T_C' :=
  (rtdLiteSum_eq_rtdLiteSumOnly hT_C hT_A).trans
    (rtdLiteSumOnly_eq_of_isMinSpanningTree hT_A.isMST hA' hT_C.isMST hC')

end SortedMST

end Papers.arxiv_2503_11910
