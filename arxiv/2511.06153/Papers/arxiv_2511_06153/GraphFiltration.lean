module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixtus Dakurah, "Topologically Invariant
   Permutation Test", arXiv:2511.06153 (v2), https://arxiv.org/abs/2511.06153v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06153.Defs
public import Papers.arxiv_2511_06153.SimplicialGraphHomology
public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceBarcode
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Finset.Sort

/-!
# Graph Filtrations, Birth–Death Decomposition, and Persistence Barcodes (`arXiv:2511.06153v2`)

Formalization of Sections 2.1.4–2.1.5 ("Graph Filtration" and "Persistent Homology of Graphs",
`draft.article.tex:156-172`) of Sixtus Dakurah, *Topologically Invariant Permutation Test*
(`arXiv:2511.06153v2`), built on `Papers.arxiv_2511_06153.Defs` and
`Papers.arxiv_2511_06153.SimplicialGraphHomology`. All results are proved under standard Lean
axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_06153

open AbstractSimplicialComplex SimpleGraph

/-! ### 1. Threshold graph filtration and Betti monotonicity -/

section FiltrationMonotonicity

/-- Threshold graphs are antitone in the threshold parameter: `ε₁ ≤ ε₂ → X_{ε₂} ≤ X_{ε₁}`. -/
theorem thresholdGraph_anti {V : Type*} (w : V → V → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    thresholdGraph w ε₂ ≤ thresholdGraph w ε₁ := fun _ _ ⟨hne, h1, h2⟩ ↦
  ⟨hne, le_trans hε h1, le_trans hε h2⟩

/-- For strictly increasing thresholds `ε_0 < ... < ε_k`, `X_{ε_i}` is antitone. -/
theorem thresholdGraph_antitone_seq {V : Type*} (w : V → V → ℝ) {k : ℕ} {ε : Fin (k + 1) → ℝ}
    (hε : StrictMono ε) : Antitone (fun i ↦ thresholdGraph w (ε i)) :=
  fun _ _ hij ↦ thresholdGraph_anti w (hε.monotone hij)

/-- `β_0` is antitone with respect to subgraph inclusion: `H ≤ G → β_0(G) ≤ β_0(H)`. -/
theorem betti0_anti_of_le {V : Type*} [Finite V] [LinearOrder V] {H G : SimpleGraph V}
    (hHG : H ≤ G) : betti0 G ≤ betti0 H := by
  have := Fintype.ofFinite V
  rw [betti0_eq_card_connectedComponent, betti0_eq_card_connectedComponent]
  exact Fintype.card_le_of_surjective
    (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hHG))
    fun c ↦ ⟨H.connectedComponentMk c.out, Quot.out_eq c⟩

private def mapRealizationCellOne {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G)
    (c : (graphComplex H).RealizationCell 1) : (graphComplex G).RealizationCell 1 :=
  ⟨⟨c.1.1, graphComplex_mono hHG c.1.2⟩, c.2⟩

private theorem mapRealizationCellOne_injective {V : Type*} {H G : SimpleGraph V}
    (hHG : H ≤ G) : Function.Injective (mapRealizationCellOne hHG) :=
  fun _ _ h ↦ RealizationCell.ext (congrArg (fun d ↦ d.1.1) h)

private theorem boundary_mapRealizationCellOne {V : Type*} [LinearOrder V]
    {H G : SimpleGraph V} (hHG : H ≤ G) (c : (graphComplex H).RealizationCell 1) :
    TauCeti.OrderedSimplicialChain.boundary (K := graphComplex G) ℝ 0
        (Finsupp.single (mapRealizationCellOne hHG c) 1) =
      Finsupp.mapDomain
        (fun d : (graphComplex H).RealizationCell 0 ↦
          (⟨⟨d.1.1, graphComplex_mono hHG d.1.2⟩, d.2⟩ : (graphComplex G).RealizationCell 0))
        (TauCeti.OrderedSimplicialChain.boundary (K := graphComplex H) ℝ 0
          (Finsupp.single c 1)) := by
  let g0 : (graphComplex H).RealizationCell 0 → (graphComplex G).RealizationCell 0 :=
    fun d ↦ ⟨⟨d.1.1, graphComplex_mono hHG d.1.2⟩, d.2⟩
  have hv : (mapRealizationCellOne hHG c).vertexEmbedding = c.vertexEmbedding := by
    refine DFunLike.ext' ((StrictMono.range_inj_of_wellFoundedLT
      (mapRealizationCellOne hHG c).strictMono_vertexEmbedding
      c.strictMono_vertexEmbedding).mp ?_)
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
      (mapRealizationCellOne hHG c).image_vertexEmbedding,
      ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, c.image_vertexEmbedding]; rfl
  rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
    TauCeti.OrderedSimplicialChain.boundary_single_one,
    TauCeti.OrderedSimplicialChain.boundaryCell_def,
    TauCeti.OrderedSimplicialChain.boundaryCell_def]
  change ∑ j : Fin 2, (-1 : ℝ) ^ (j : ℕ) • Finsupp.single ((mapRealizationCellOne hHG c).face j) 1 =
    Finsupp.lmapDomain ℝ ℝ g0 (∑ j : Fin 2, (-1 : ℝ) ^ (j : ℕ) • Finsupp.single (c.face j) 1)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  congr 2; apply RealizationCell.ext
  have hvj := congrArg (fun f ↦ f j) hv
  rw [RealizationCell.face_val, RealizationCell.face_val]
  change (mapRealizationCellOne hHG c).1.1.erase ((mapRealizationCellOne hHG c).vertexEmbedding j) =
    c.1.1.erase (c.vertexEmbedding j)
  rw [hvj]; rfl

/-- `β_1` is monotone with respect to subgraph inclusion: `H ≤ G → β_1(H) ≤ β_1(G)`. -/
theorem betti1_mono_of_le {V : Type*} [Finite V] [LinearOrder V] {H G : SimpleGraph V}
    (hHG : H ≤ G) : betti1 H ≤ betti1 G := by
  have := Fintype.ofFinite V
  rw [betti1_eq_finrank_ker_boundary, betti1_eq_finrank_ker_boundary]
  let f1 : TauCeti.OrderedSimplicialChain (graphComplex H) ℝ 1 →ₗ[ℝ]
      TauCeti.OrderedSimplicialChain (graphComplex G) ℝ 1 :=
    Finsupp.lmapDomain ℝ ℝ (mapRealizationCellOne hHG)
  let f0 : TauCeti.OrderedSimplicialChain (graphComplex H) ℝ 0 →ₗ[ℝ]
      TauCeti.OrderedSimplicialChain (graphComplex G) ℝ 0 :=
    Finsupp.lmapDomain ℝ ℝ
      (fun d : (graphComplex H).RealizationCell 0 ↦
        (⟨⟨d.1.1, graphComplex_mono hHG d.1.2⟩, d.2⟩ : (graphComplex G).RealizationCell 0))
  have hcomm :
      (TauCeti.OrderedSimplicialChain.boundary (K := graphComplex G) ℝ 0).comp f1 =
      f0.comp (TauCeti.OrderedSimplicialChain.boundary (K := graphComplex H) ℝ 0) := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    dsimp only [f1, f0, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      Finsupp.lmapDomain_apply]
    rw [Finsupp.mapDomain_single]; exact boundary_mapRealizationCellOne hHG c
  let fKer :
      LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := graphComplex H) ℝ 0) →ₗ[ℝ]
      LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := graphComplex G) ℝ 0) :=
    { toFun := fun x ↦ ⟨f1 x.1, by
        rw [LinearMap.mem_ker]
        have hx := LinearMap.mem_ker.mp x.2
        have hc := congrArg (fun g ↦ g x.1) hcomm
        change TauCeti.OrderedSimplicialChain.boundary (K := graphComplex G) ℝ 0 (f1 x.1) =
          f0 (TauCeti.OrderedSimplicialChain.boundary (K := graphComplex H) ℝ 0 x.1) at hc
        rw [hc, hx, map_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add f1 x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul f1 r x.1) }
  have hinj : Function.Injective fKer := fun x y hxy ↦
    Subtype.ext (Finsupp.mapDomain_injective (mapRealizationCellOne_injective hHG)
      (congrArg Subtype.val hxy))
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- `β_0` is monotonically non-decreasing along a threshold graph filtration (`ε₁ ≤ ε₂`). -/
theorem betti0_thresholdGraph_mono {V : Type*} [Finite V] [LinearOrder V]
    (w : V → V → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    betti0 (thresholdGraph w ε₁) ≤ betti0 (thresholdGraph w ε₂) :=
  betti0_anti_of_le (thresholdGraph_anti w hε)

/-- `β_1` is monotonically non-increasing along a threshold graph filtration (`ε₁ ≤ ε₂`). -/
theorem betti1_thresholdGraph_anti {V : Type*} [Finite V] [LinearOrder V]
    (w : V → V → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    betti1 (thresholdGraph w ε₂) ≤ betti1 (thresholdGraph w ε₁) :=
  betti1_mono_of_le (thresholdGraph_anti w hε)

/-- Along strictly increasing thresholds `ε_0 < ... < ε_k`, `β_0(X_{ε_i})` is monotone. -/
theorem betti0_thresholdGraph_monotone_seq {V : Type*} [Finite V] [LinearOrder V]
    (w : V → V → ℝ) {k : ℕ} {ε : Fin (k + 1) → ℝ} (hε : StrictMono ε) :
    Monotone (fun i ↦ betti0 (thresholdGraph w (ε i))) :=
  fun _ _ hij ↦ betti0_thresholdGraph_mono w (hε.monotone hij)

/-- Along strictly increasing thresholds `ε_0 < ... < ε_k`, `β_1(X_{ε_i})` is antitone. -/
theorem betti1_thresholdGraph_antitone_seq {V : Type*} [Finite V] [LinearOrder V]
    (w : V → V → ℝ) {k : ℕ} {ε : Fin (k + 1) → ℝ} (hε : StrictMono ε) :
    Antitone (fun i ↦ betti1 (thresholdGraph w (ε i))) :=
  fun _ _ hij ↦ betti1_thresholdGraph_anti w (hε.monotone hij)

end FiltrationMonotonicity

/-! ### 2. Single-edge deletion dichotomy and birth–death decomposition -/

section BirthDeath

/-- Single-edge deletion dichotomy: deleting one edge from `G` to form `G' ≤ G` either creates
one 0-cycle (`Δβ_0 = 1, Δβ_1 = 0`) or kills one 1-cycle (`Δβ_0 = 0, Δβ_1 = -1`). -/
theorem single_edge_deletion_dichotomy {V : Type*} [Fintype V] [LinearOrder V]
    {G' G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hG'G : G' ≤ G) (hcard : G.edgeFinset.card = G'.edgeFinset.card + 1) :
    ((betti0 G' : ℤ) - (betti0 G : ℤ) = 1 ∧ (betti1 G' : ℤ) - (betti1 G : ℤ) = 0) ∨
      ((betti0 G' : ℤ) - (betti0 G : ℤ) = 0 ∧ (betti1 G' : ℤ) - (betti1 G : ℤ) = -1) := by
  have hepG := eulerChar_graphComplex_eq_betti_diff G
  have hepG' := eulerChar_graphComplex_eq_betti_diff G'
  have hb0 : betti0 G ≤ betti0 G' := betti0_anti_of_le hG'G
  have hb1 : betti1 G' ≤ betti1 G := betti1_mono_of_le hG'G
  omega

/-- For `p ≥ 1`, the birth and death counts sum to `p * (p - 1) / 2`. -/
theorem birthCount_add_deathCount {p : ℕ} (hp : 1 ≤ p) :
    birthCount p + deathCount p = p * (p - 1) / 2 := by
  rw [birthCount_def, deathCount_def]
  have he1 : 2 ∣ (p - 1) * (p - 2) := by
    simpa [Nat.sub_sub] using (Nat.even_mul_pred_self (p - 1)).two_dvd
  have he2 : 2 ∣ p * (p - 1) := (Nat.even_mul_pred_self p).two_dvd
  have hlin : 2 * (p - 1) + (p - 1) * (p - 2) = p * (p - 1) := by
    rcases p with _ | _ | k
    · omega
    · simp
    · have h1 : k + 1 + 1 - 1 = k + 1 := by omega
      have h2 : k + 1 + 1 - 2 = k := by omega
      rw [h1, h2]; ring
  omega

/-- Edge list of `(⊤ : SimpleGraph V).edgeFinset` sorted in non-decreasing order of `w`. -/
def sortedEdgeList {V : Type*} [Fintype V] [DecidableEq V] (w : Sym2 V → ℝ) : List (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset.toList.mergeSort (fun e₁ e₂ ↦ decide (w e₁ ≤ w e₂))

private theorem sortedEdgeList_perm {V : Type*} [Fintype V] [DecidableEq V] (w : Sym2 V → ℝ) :
    (sortedEdgeList w).Perm (⊤ : SimpleGraph V).edgeFinset.toList := List.mergeSort_perm _ _

private theorem sortedEdgeList_length {V : Type*} [Fintype V] [DecidableEq V] (w : Sym2 V → ℝ) :
    (sortedEdgeList w).length = (⊤ : SimpleGraph V).edgeFinset.card := by
  rw [(sortedEdgeList_perm w).length_eq, Finset.length_toList]

private theorem sortedEdgeList_nodup {V : Type*} [Fintype V] [DecidableEq V] (w : Sym2 V → ℝ) :
    (sortedEdgeList w).Nodup := (sortedEdgeList_perm w).nodup_iff.mpr (Finset.nodup_toList _)

private theorem sortedEdgeList_pairwise {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) : (sortedEdgeList w).Pairwise (fun e₁ e₂ ↦ w e₁ ≤ w e₂) :=
  (List.pairwise_mergeSort (le := fun e₁ e₂ : Sym2 V ↦ decide (w e₁ ≤ w e₂))
    (fun _ _ _ hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b ↦ (le_total (w a) (w b)).elim
      (fun h ↦ Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h)))
      (fun h ↦ Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h))))
    (⊤ : SimpleGraph V).edgeFinset.toList).imp fun h ↦ of_decide_eq_true h

/-- The `i`-th edge of the complete graph ordered by non-decreasing edge weight `w`. -/
def sortedEdge {V : Type*} [Fintype V] [DecidableEq V] (w : Sym2 V → ℝ)
    (i : Fin (⊤ : SimpleGraph V).edgeFinset.card) : Sym2 V :=
  (sortedEdgeList w)[i.1]'(by rw [sortedEdgeList_length]; exact i.2)

private theorem sortedEdge_mem {V : Type*} [Fintype V] [DecidableEq V] (w : Sym2 V → ℝ)
    (i : Fin (⊤ : SimpleGraph V).edgeFinset.card) :
    sortedEdge w i ∈ (⊤ : SimpleGraph V).edgeFinset := by
  have hmem : sortedEdge w i ∈ sortedEdgeList w := List.getElem_mem _
  rwa [(sortedEdgeList_perm w).mem_iff, Finset.mem_toList] at hmem

private theorem sortedEdge_injective {V : Type*} [Fintype V] [DecidableEq V] (w : Sym2 V → ℝ) :
    Function.Injective (sortedEdge w) := fun _ _ hij ↦
  Fin.ext ((sortedEdgeList_nodup w).getElem_inj_iff.mp hij)

private theorem sortedEdge_surjective {V : Type*} [Fintype V] [DecidableEq V] (w : Sym2 V → ℝ)
    {e : Sym2 V} (he : e ∈ (⊤ : SimpleGraph V).edgeFinset) :
    ∃ i : Fin (⊤ : SimpleGraph V).edgeFinset.card, sortedEdge w i = e := by
  have hmem : e ∈ sortedEdgeList w := by
    rw [(sortedEdgeList_perm w).mem_iff, Finset.mem_toList]; exact he
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
  exact ⟨⟨k, by rwa [sortedEdgeList_length] at hk⟩, rfl⟩

private theorem monotone_weight_sortedEdge {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) :
    Monotone (fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ w (sortedEdge w i)) :=
  fun _ _ hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl)
    fun hlt ↦ (sortedEdgeList_pairwise w).rel_get_of_lt hlt

private theorem strictMono_weight_sortedEdge {V : Type*} [Fintype V] [DecidableEq V]
    {w : Sym2 V → ℝ} (hinj : Set.InjOn w ((⊤ : SimpleGraph V).edgeFinset : Set (Sym2 V))) :
    StrictMono (fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ w (sortedEdge w i)) :=
  fun i j hij ↦ lt_of_le_of_ne (monotone_weight_sortedEdge w hij.le) fun heq ↦
    hij.ne (sortedEdge_injective w (hinj (sortedEdge_mem w i) (sortedEdge_mem w j) heq))

/-- Complete edge-deletion filtration sequence `G_0 = ⊤ ≥ G_1 ≥ ... ≥ G_m = ⊥`. -/
@[expose] def edgeDeletionFiltration {V : Type*} [Fintype V] [DecidableEq V] (w : Sym2 V → ℝ) :
    ℕ → SimpleGraph V
  | 0 => ⊤
  | k + 1 => if hk : k < (⊤ : SimpleGraph V).edgeFinset.card then
        (edgeDeletionFiltration w k).deleteEdges {sortedEdge w ⟨k, hk⟩} else ⊥

@[simp, grind =]
theorem edgeDeletionFiltration_zero {V : Type*} [Fintype V] [DecidableEq V] (w : Sym2 V → ℝ) :
    edgeDeletionFiltration w 0 = ⊤ := rfl

private theorem edgeDeletionFiltration_edgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) {k : ℕ} (hk : k ≤ (⊤ : SimpleGraph V).edgeFinset.card) :
    (edgeDeletionFiltration w k).edgeSet =
      ((⊤ : SimpleGraph V).edgeFinset : Set (Sym2 V)) \
        (((Finset.univ.filter (fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ i.1 < k)).image
          (sortedEdge w) : Finset (Sym2 V)) : Set (Sym2 V)) := by
  induction k with
  | zero => ext e; simp
  | succ m ih =>
    have hm : m < (⊤ : SimpleGraph V).edgeFinset.card := Nat.lt_of_succ_le hk
    have hstep : edgeDeletionFiltration w (m + 1) =
        (edgeDeletionFiltration w m).deleteEdges {sortedEdge w ⟨m, hm⟩} := by
      simp only [edgeDeletionFiltration, hm, ↓reduceDIte]
    ext e
    simp only [hstep, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
      ih hm.le, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨he0, hnot⟩, hne⟩; refine ⟨he0, ?_⟩; rintro ⟨i, hi, rfl⟩
      exact (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun h ↦ hnot ⟨i, h, rfl⟩) (fun h ↦ hne (h ▸ rfl))
    · rintro ⟨he0, hnot⟩
      refine ⟨⟨he0, fun ⟨i, hi, h⟩ ↦ hnot ⟨i, Nat.lt_succ_of_lt hi, h⟩⟩, ?_⟩
      rintro rfl; exact hnot ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩

/-- `edgeDeletionFiltration w` is antitone: `k₁ ≤ k₂ → G_{k₂} ≤ G_{k₁}`. -/
theorem edgeDeletionFiltration_anti {V : Type*} [Fintype V] [DecidableEq V] (w : Sym2 V → ℝ) :
    Antitone (edgeDeletionFiltration w) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step c hle ih =>
    refine le_trans ?_ ih; simp only [edgeDeletionFiltration]; split_ifs
    · exact SimpleGraph.deleteEdges_le _
    · exact bot_le

/-- After deleting all `m = p*(p-1)/2` edges, `edgeDeletionFiltration w m = ⊥`. -/
@[grind =]
theorem edgeDeletionFiltration_last_eq_bot {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) : edgeDeletionFiltration w (⊤ : SimpleGraph V).edgeFinset.card = ⊥ := by
  rw [← SimpleGraph.edgeSet_eq_empty, edgeDeletionFiltration_edgeSet w le_rfl, Set.sdiff_eq_empty]
  intro e he; obtain ⟨i, rfl⟩ := sortedEdge_surjective w (Finset.mem_coe.mp he)
  exact Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)

private theorem card_filter_lt_fin {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  refine (Finset.card_bij (t := Finset.range k) (fun (i : Fin n) _ ↦ i.1)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun a ha ↦ ?_)).trans (Finset.card_range k)
  have hak : a < k := Finset.mem_range.mp ha
  exact ⟨⟨a, lt_of_lt_of_le hak hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hak⟩, rfl⟩

private theorem ncard_edgeSet_edgeDeletionFiltration {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) {k : ℕ} (hk : k ≤ (⊤ : SimpleGraph V).edgeFinset.card) :
    Set.ncard (edgeDeletionFiltration w k).edgeSet + k = (⊤ : SimpleGraph V).edgeFinset.card := by
  rw [edgeDeletionFiltration_edgeSet w hk]
  let S := (Finset.univ.filter (fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ i.1 < k)).image
    (sortedEdge w)
  have hsub : S ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact sortedEdge_mem w i
  have hcardS : S.card = k :=
    (Finset.card_image_of_injective _ (sortedEdge_injective w)).trans (card_filter_lt_fin hk)
  rw [Set.ncard_sdiff (Finset.coe_subset.mpr hsub) (Finset.finite_toSet _),
    Set.ncard_coe_finset, Set.ncard_coe_finset, hcardS]; omega

/-- Each step `k < m` in `edgeDeletionFiltration w` is either a 0-cycle birth or 1-cycle death. -/
theorem edgeDeletionFiltration_step_dichotomy {V : Type*} [Fintype V] [LinearOrder V]
    (w : Sym2 V → ℝ) (i : Fin (⊤ : SimpleGraph V).edgeFinset.card) :
    (betti0 (edgeDeletionFiltration w (i.1 + 1)) = betti0 (edgeDeletionFiltration w i.1) + 1 ∧
      betti1 (edgeDeletionFiltration w (i.1 + 1)) = betti1 (edgeDeletionFiltration w i.1)) ∨
    (betti0 (edgeDeletionFiltration w (i.1 + 1)) = betti0 (edgeDeletionFiltration w i.1) ∧
      betti1 (edgeDeletionFiltration w i.1) = betti1 (edgeDeletionFiltration w (i.1 + 1)) + 1) := by
  classical
  have hle := edgeDeletionFiltration_anti w (Nat.le_add_right i.1 1)
  have hc0 := ncard_edgeSet_edgeDeletionFiltration w i.2.le
  have hc1 := ncard_edgeSet_edgeDeletionFiltration w (Nat.succ_le_of_lt i.2)
  rw [← SimpleGraph.coe_edgeFinset (edgeDeletionFiltration w i.1), Set.ncard_coe_finset] at hc0
  rw [← SimpleGraph.coe_edgeFinset (edgeDeletionFiltration w (i.1 + 1)),
    Set.ncard_coe_finset] at hc1
  have hdich := single_edge_deletion_dichotomy hle (by omega)
  omega

/-- Filtration step indices at which a 0-cycle is born (`Δβ_0 = 1`). -/
def birthSteps {V : Type*} [Fintype V] [LinearOrder V] (w : Sym2 V → ℝ) :
    Finset (Fin (⊤ : SimpleGraph V).edgeFinset.card) :=
  Finset.univ.filter fun i ↦
    betti0 (edgeDeletionFiltration w (i.1 + 1)) = betti0 (edgeDeletionFiltration w i.1) + 1

/-- Filtration step indices at which a 1-cycle dies (`Δβ_1 = -1`). -/
def deathSteps {V : Type*} [Fintype V] [LinearOrder V] (w : Sym2 V → ℝ) :
    Finset (Fin (⊤ : SimpleGraph V).edgeFinset.card) :=
  Finset.univ.filter fun i ↦
    betti1 (edgeDeletionFiltration w i.1) = betti1 (edgeDeletionFiltration w (i.1 + 1)) + 1

/-- Birth steps and death steps are disjoint. -/
theorem disjoint_birthSteps_deathSteps {V : Type*} [Fintype V] [LinearOrder V]
    (w : Sym2 V → ℝ) : Disjoint (birthSteps w) (deathSteps w) := by
  rw [Finset.disjoint_left]; intro i hbi hdi
  rw [birthSteps, Finset.mem_filter] at hbi; rw [deathSteps, Finset.mem_filter] at hdi
  rcases edgeDeletionFiltration_step_dichotomy w i with ⟨_, hb1⟩ | ⟨hb0, _⟩ <;> omega

/-- Birth steps and death steps cover all `m` edge-deletion steps. -/
theorem birthSteps_union_deathSteps {V : Type*} [Fintype V] [LinearOrder V]
    (w : Sym2 V → ℝ) : birthSteps w ∪ deathSteps w = Finset.univ := by
  ext i; simp only [Finset.mem_union, birthSteps, deathSteps, Finset.mem_filter, Finset.mem_univ,
    true_and, iff_true]
  rcases edgeDeletionFiltration_step_dichotomy w i with ⟨hb0, _⟩ | ⟨_, hb1⟩
  · exact Or.inl hb0
  · exact Or.inr hb1

private theorem betti0_edgeDeletionFiltration_eq {V : Type*} [Fintype V] [Nonempty V]
    [LinearOrder V] (w : Sym2 V → ℝ) {k : ℕ} (hk : k ≤ (⊤ : SimpleGraph V).edgeFinset.card) :
    betti0 (edgeDeletionFiltration w k) =
      1 + (Finset.univ.filter
        (fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ i.1 < k ∧ i ∈ birthSteps w)).card := by
  induction k with
  | zero =>
    have hconn : (⊤ : SimpleGraph V).Connected := SimpleGraph.Connected.mk fun u v ↦
      (eq_or_ne u v).elim (fun h ↦ h ▸ SimpleGraph.Reachable.refl u)
        fun h ↦ SimpleGraph.Adj.reachable (show (⊤ : SimpleGraph V).Adj u v from h)
    rw [edgeDeletionFiltration_zero, betti0_eq_one_of_connected hconn]; simp
  | succ m ih =>
    have hm : m < (⊤ : SimpleGraph V).edgeFinset.card := Nat.lt_of_succ_le hk
    let im : Fin (⊤ : SimpleGraph V).edgeFinset.card := ⟨m, hm⟩
    have hsplit :
        Finset.univ.filter
          (fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ i.1 < m + 1 ∧ i ∈ birthSteps w) =
        (Finset.univ.filter
          (fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ i.1 < m ∧ i ∈ birthSteps w)) ∪
          (if im ∈ birthSteps w then {im} else ∅) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with him
      · simp only [Finset.mem_singleton]
        refine ⟨fun ⟨hi, hbi⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
          (fun h ↦ Or.inl ⟨h, hbi⟩) (fun h ↦ Or.inr (Fin.ext h)), ?_⟩
        rintro (⟨hilt, hbi⟩ | rfl)
        · exact ⟨Nat.lt_succ_of_lt hilt, hbi⟩
        · exact ⟨Nat.lt_succ_self m, him⟩
      · simp only [Finset.notMem_empty, or_false]
        refine ⟨fun ⟨hi, hbi⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.mp hi).elim id
          (fun h ↦ (him ((Fin.ext h : i = im) ▸ hbi)).elim), hbi⟩,
          fun ⟨hi, hbi⟩ ↦ ⟨Nat.lt_succ_of_lt hi, hbi⟩⟩
    rw [hsplit]; split_ifs with him
    · have hnotmem : im ∉ Finset.univ.filter
          (fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ i.1 < m ∧ i ∈ birthSteps w) := by
        simp [im]
      rw [Finset.union_singleton, Finset.card_insert_of_notMem hnotmem,
        (Finset.mem_filter.mp him).2, ih hm.le]; omega
    · rw [Finset.union_empty]
      rcases edgeDeletionFiltration_step_dichotomy w im with ⟨hb0, _⟩ | ⟨hb0, _⟩
      · exact (him (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0⟩)).elim
      · rw [hb0, ih hm.le]

/-- For a complete network on `p ≥ 1` vertices, there are `p - 1` 0D birth steps. -/
theorem card_birthSteps {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (w : Sym2 V → ℝ) : (birthSteps w).card = birthCount (Fintype.card V) := by
  have hlast := betti0_edgeDeletionFiltration_eq w le_rfl
  rw [edgeDeletionFiltration_last_eq_bot, betti0_bot] at hlast
  have hfilt : Finset.univ.filter (fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦
      i.1 < (⊤ : SimpleGraph V).edgeFinset.card ∧ i ∈ birthSteps w) = birthSteps w := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun _ ↦ i.2
  rw [hfilt] at hlast; rw [birthCount_def]; omega

/-- For a complete network on `p ≥ 1` vertices, there are `(p - 1)(p - 2) / 2` 1D death steps. -/
theorem card_deathSteps {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (w : Sym2 V → ℝ) : (deathSteps w).card = deathCount (Fintype.card V) := by
  have hunion := congrArg Finset.card (birthSteps_union_deathSteps w)
  rw [Finset.card_union_of_disjoint (disjoint_birthSteps_deathSteps w), Finset.card_univ,
    Fintype.card_fin, card_birthSteps] at hunion
  have htop : (⊤ : SimpleGraph V).edgeFinset.card = Fintype.card V * (Fintype.card V - 1) / 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right]
  have hsum := birthCount_add_deathCount (Fintype.card_pos (α := V))
  omega

/-- Sorted 0D birth barcode `B(X) = (b_1 ≤ b_2 ≤ ... ≤ b_{p-1})` of a weighted complete network. -/
@[expose] def birthValues {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V] (w : Sym2 V → ℝ) :
    Fin (birthCount (Fintype.card V)) → ℝ :=
  fun j ↦ w (sortedEdge w ((birthSteps w).orderEmbOfFin (card_birthSteps w) j))

theorem birthValues_def {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V] (w : Sym2 V → ℝ) :
    birthValues w =
      fun j ↦ w (sortedEdge w ((birthSteps w).orderEmbOfFin (card_birthSteps w) j)) := rfl

@[simp, grind =]
theorem birthValues_apply {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (w : Sym2 V → ℝ) (j : Fin (birthCount (Fintype.card V))) :
    birthValues w j = w (sortedEdge w ((birthSteps w).orderEmbOfFin (card_birthSteps w) j)) := rfl

/-- Sorted 1D death barcode `D(X) = (d_1 ≤ d_2 ≤ ... ≤ d_{(p-1)(p-2)/2})` of a complete network. -/
@[expose] def deathValues {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V] (w : Sym2 V → ℝ) :
    Fin (deathCount (Fintype.card V)) → ℝ :=
  fun j ↦ w (sortedEdge w ((deathSteps w).orderEmbOfFin (card_deathSteps w) j))

theorem deathValues_def {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V] (w : Sym2 V → ℝ) :
    deathValues w =
      fun j ↦ w (sortedEdge w ((deathSteps w).orderEmbOfFin (card_deathSteps w) j)) := rfl

@[simp, grind =]
theorem deathValues_apply {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (w : Sym2 V → ℝ) (j : Fin (deathCount (Fintype.card V))) :
    deathValues w j = w (sortedEdge w ((deathSteps w).orderEmbOfFin (card_deathSteps w) j)) := rfl

/-- The 0D birth tuple `birthValues w` is monotonically non-decreasing. -/
theorem monotone_birthValues {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (w : Sym2 V → ℝ) : Monotone (birthValues w) :=
  (monotone_weight_sortedEdge w).comp ((birthSteps w).orderEmbOfFin (card_birthSteps w)).monotone

/-- The 1D death tuple `deathValues w` is monotonically non-decreasing. -/
theorem monotone_deathValues {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (w : Sym2 V → ℝ) : Monotone (deathValues w) :=
  (monotone_weight_sortedEdge w).comp ((deathSteps w).orderEmbOfFin (card_deathSteps w)).monotone

/-- When edge weights are distinct on unordered pairs, `birthValues w` is strictly increasing. -/
theorem strictMono_birthValues {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    {w : Sym2 V → ℝ} (hinj : Set.InjOn w ((⊤ : SimpleGraph V).edgeFinset : Set (Sym2 V))) :
    StrictMono (birthValues w) :=
  (strictMono_weight_sortedEdge hinj).comp
    ((birthSteps w).orderEmbOfFin (card_birthSteps w)).strictMono

/-- When edge weights are distinct on unordered pairs, `deathValues w` is strictly increasing. -/
theorem strictMono_deathValues {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    {w : Sym2 V → ℝ} (hinj : Set.InjOn w ((⊤ : SimpleGraph V).edgeFinset : Set (Sym2 V))) :
    StrictMono (deathValues w) :=
  (strictMono_weight_sortedEdge hinj).comp
    ((deathSteps w).orderEmbOfFin (card_deathSteps w)).strictMono

/-- The ranges of `birthValues w` and `deathValues w` cover all edge weights (`B(X) ∪ D(X) = W`). -/
theorem birthValues_union_deathValues_range {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (w : Sym2 V → ℝ) :
    Set.range (birthValues w) ∪ Set.range (deathValues w) =
      w '' ((⊤ : SimpleGraph V).edgeFinset : Set (Sym2 V)) := by
  ext x; simp only [Set.mem_union, Set.mem_range, birthValues_apply, deathValues_apply,
    Set.mem_image, Finset.mem_coe]
  refine ⟨?_, ?_⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, sortedEdge_mem w _, rfl⟩
    · exact ⟨_, sortedEdge_mem w _, rfl⟩
  · rintro ⟨e, he, rfl⟩; obtain ⟨i, rfl⟩ := sortedEdge_surjective w he
    have hi : i ∈ birthSteps w ∪ deathSteps w := by
      rw [birthSteps_union_deathSteps]; exact Finset.mem_univ i
    rcases Finset.mem_union.mp hi with hbi | hdi
    · have hmem : i ∈ Set.range ((birthSteps w).orderEmbOfFin (card_birthSteps w)) := by
        rw [Finset.range_orderEmbOfFin]; exact hbi
      obtain ⟨j, rfl⟩ := hmem; exact Or.inl ⟨j, rfl⟩
    · have hmem : i ∈ Set.range ((deathSteps w).orderEmbOfFin (card_deathSteps w)) := by
        rw [Finset.range_orderEmbOfFin]; exact hdi
      obtain ⟨j, rfl⟩ := hmem; exact Or.inr ⟨j, rfl⟩

/-- When edge weights are distinct on unordered pairs, `B(X) ∩ D(X) = ∅`. -/
theorem disjoint_birthValues_deathValues_range {V : Type*} [Fintype V] [Nonempty V]
    [LinearOrder V] {w : Sym2 V → ℝ}
    (hinj : Set.InjOn w ((⊤ : SimpleGraph V).edgeFinset : Set (Sym2 V))) :
    Disjoint (Set.range (birthValues w)) (Set.range (deathValues w)) := by
  rw [Set.disjoint_left]; rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj₂⟩
  have heq_idx := sortedEdge_injective w (hinj (sortedEdge_mem w _) (sortedEdge_mem w _) hj₂.symm)
  have hmem1 := Finset.orderEmbOfFin_mem (birthSteps w) (card_birthSteps w) j₁
  rw [heq_idx] at hmem1
  exact Finset.disjoint_left.mp (disjoint_birthSteps_deathSteps w) hmem1
    (Finset.orderEmbOfFin_mem (deathSteps w) (card_deathSteps w) j₂)

private theorem list_ofFn_sortedEdge_eq {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (S : Finset (Fin (⊤ : SimpleGraph V).edgeFinset.card))
    {m : ℕ} (hm : S.card = m) :
    List.ofFn (fun j : Fin m ↦ w (sortedEdge w (S.orderEmbOfFin hm j))) =
      (S.sort (· ≤ ·)).map (fun i ↦ w (sortedEdge w i)) := by
  rw [List.ofFn_eq_map]
  change List.map ((fun i ↦ w (sortedEdge w i)) ∘ (S.orderEmbOfFin hm)) (List.finRange m) = _
  exact List.map_map.symm.trans (congrArg (List.map (fun i ↦ w (sortedEdge w i)))
    (S.listMap_orderEmbOfFin_finRange hm))

/-- Multiset partition of edge weights (valid even with ties): `B(X) + D(X) = W`. -/
theorem birthValues_add_deathValues_multiset {V : Type*} [Fintype V] [Nonempty V]
    [LinearOrder V] (w : Sym2 V → ℝ) :
    Multiset.ofList (List.ofFn (birthValues w)) + Multiset.ofList (List.ofFn (deathValues w)) =
      (⊤ : SimpleGraph V).edgeFinset.val.map w := by
  have hval_union : (birthSteps w).val + (deathSteps w).val =
      (Finset.univ : Finset (Fin (⊤ : SimpleGraph V).edgeFinset.card)).val := by
    have hnodup : ((birthSteps w).val + (deathSteps w).val).Nodup :=
      Multiset.nodup_add.mpr ⟨(birthSteps w).nodup, (deathSteps w).nodup,
        Finset.disjoint_val.mpr (disjoint_birthSteps_deathSteps w)⟩
    refine (Multiset.Nodup.ext hnodup Finset.univ.nodup).mpr fun i ↦ ?_
    simp only [Multiset.mem_add, Finset.mem_val, Finset.mem_univ, iff_true]
    have hi : i ∈ birthSteps w ∪ deathSteps w := by
      rw [birthSteps_union_deathSteps]; exact Finset.mem_univ i
    exact Finset.mem_union.mp hi
  rw [birthValues_def, deathValues_def,
    list_ofFn_sortedEdge_eq w (birthSteps w) (card_birthSteps w),
    list_ofFn_sortedEdge_eq w (deathSteps w) (card_deathSteps w),
    ← Multiset.map_coe, ← Multiset.map_coe, Finset.sort_eq, Finset.sort_eq,
    ← Multiset.map_add, hval_union]
  have huniv :
      (Finset.univ : Finset (Fin (⊤ : SimpleGraph V).edgeFinset.card)).image (sortedEdge w) =
      (⊤ : SimpleGraph V).edgeFinset := by
    ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ sortedEdge_mem w i, sortedEdge_surjective w⟩
  have hval := congrArg Finset.val huniv
  rw [Finset.image_val_of_injOn (sortedEdge_injective w).injOn] at hval
  rw [← hval, Multiset.map_map]; rfl

end BirthDeath

/-! ### 3. Canonical persistence barcodes and exact threshold-filtration bridge -/

section BarcodeBridge

/-- Canonical sorted 0D birth barcode `B(X) : SortedBarcode (p - 1)`. -/
@[expose] def birthBarcode {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V] (w : Sym2 V → ℝ) :
    SortedBarcode (birthCount (Fintype.card V)) := ⟨birthValues w, monotone_birthValues w⟩

@[simp, grind =]
theorem birthBarcode_apply {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (w : Sym2 V → ℝ) (j : Fin (birthCount (Fintype.card V))) :
    birthBarcode w j = birthValues w j := rfl

/-- Canonical sorted 1D death barcode `D(X) : SortedBarcode ((p - 1)(p - 2) / 2)`. -/
@[expose] def deathBarcode {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V] (w : Sym2 V → ℝ) :
    SortedBarcode (deathCount (Fintype.card V)) := ⟨deathValues w, monotone_deathValues w⟩

@[simp, grind =]
theorem deathBarcode_apply {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (w : Sym2 V → ℝ) (j : Fin (deathCount (Fintype.card V))) :
    deathBarcode w j = deathValues w j := rfl

/-- Canonical network persistence barcode `(B(X), D(X))` of a weighted complete network. -/
@[expose] def graphNetworkBarcode {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (w : Sym2 V → ℝ) :
    NetworkBarcode (birthCount (Fintype.card V)) (deathCount (Fintype.card V)) :=
  (birthBarcode w, deathBarcode w)

/-- Half-infinite 0D persistence intervals `[b_j, ∞)` associated to `birthValues w j`. -/
def graphBirthIntervals {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V] (w : Sym2 V → ℝ) :
    Fin (birthCount (Fintype.card V)) → AlgebraicTopology.PersistenceInterval :=
  fun j ↦ AlgebraicTopology.PersistenceInterval.ici (birthValues w j)

theorem graphBirthIntervals_def {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (w : Sym2 V → ℝ) :
    graphBirthIntervals w =
      fun j ↦ AlgebraicTopology.PersistenceInterval.ici (birthValues w j) := by
  delta graphBirthIntervals; rfl

@[simp, grind =]
theorem graphBirthIntervals_apply {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V]
    (w : Sym2 V → ℝ) (j : Fin (birthCount (Fintype.card V))) :
    graphBirthIntervals w j = AlgebraicTopology.PersistenceInterval.ici (birthValues w j) := by
  delta graphBirthIntervals; rfl

/-- Number of sorted edges in the complete graph on `V` whose weight is strictly less than `ε`. -/
def deletionCountBefore {V : Type*} [Fintype V] [DecidableEq V] (w : Sym2 V → ℝ) (ε : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦
    w (sortedEdge w i) < ε).card

theorem deletionCountBefore_def {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (ε : ℝ) :
    deletionCountBefore w ε = (Finset.univ.filter
      fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ w (sortedEdge w i) < ε).card := by
  delta deletionCountBefore; rfl

private theorem deletionCountBefore_le {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (ε : ℝ) : deletionCountBefore w ε ≤ (⊤ : SimpleGraph V).edgeFinset.card := by
  rw [deletionCountBefore_def]; exact (Finset.card_filter_le _ _).trans (by simp)

private theorem filter_lt_weight_eq_filter_lt_count {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (ε : ℝ) :
    (Finset.univ.filter fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦
      w (sortedEdge w i) < ε) =
    (Finset.univ.filter fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦
      i.1 < deletionCountBefore w ε) := by
  let k := deletionCountBefore w ε
  have hcard_lt :
      (Finset.univ.filter fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ i.1 < k).card = k :=
    card_filter_lt_fin (deletionCountBefore_le w ε)
  refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) (by rw [hcard_lt]; exact le_rfl)
  rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩
  by_contra hnot
  have hsub :
      insert i (Finset.univ.filter fun j : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ j.1 < k) ⊆
      Finset.univ.filter fun j : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦
        w (sortedEdge w j) < ε := by
    intro j hj; rw [Finset.mem_insert] at hj
    rcases hj with rfl | hj
    · exact Finset.mem_filter.mpr hi
    · rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, lt_of_le_of_lt
        (monotone_weight_sortedEdge w (Fin.le_def.mpr (le_trans hj.2.le (Nat.not_lt.mp hnot))))
        hi.2⟩
  have hnotmem :
      i ∉ Finset.univ.filter fun j : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ j.1 < k := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hnot
  have hle_card := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotmem, hcard_lt] at hle_card
  change k + 1 ≤ k at hle_card; omega

/-- Exact threshold-filtration bridge (valid for arbitrary edge weights `w`, including ties). -/
theorem thresholdGraph_eq_edgeDeletionFiltration {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (ε : ℝ) :
    thresholdGraph (fun u v ↦ w s(u, v)) ε =
      edgeDeletionFiltration w (deletionCountBefore w ε) := by
  rw [← SimpleGraph.edgeSet_inj, edgeDeletionFiltration_edgeSet w (deletionCountBefore_le w ε)]
  ext e; induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, thresholdGraph_adj_iff, Sym2.eq_swap, and_self,
      Set.mem_sdiff, Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.top_adj,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hne, hle⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, hnot⟩ ↦ ⟨hne, ?_⟩⟩
    · rintro ⟨i, hilt, hi_eq⟩
      have hmem : i ∈ Finset.univ.filter
          fun j : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ j.1 < deletionCountBefore w ε :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩
      rw [← filter_lt_weight_eq_filter_lt_count w ε, Finset.mem_filter] at hmem
      have hw := hmem.2; rw [hi_eq] at hw; exact not_lt.mpr hle hw
    · by_contra hlt
      obtain ⟨i, hi_eq⟩ := sortedEdge_surjective w
        (SimpleGraph.mem_edgeFinset.mpr (show s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet from hne))
      have hi_mem : i ∈ Finset.univ.filter
          fun j : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ w (sortedEdge w j) < ε :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq ▸ lt_of_not_ge hlt⟩
      rw [filter_lt_weight_eq_filter_lt_count w ε, Finset.mem_filter] at hi_mem
      exact hnot ⟨i, hi_mem.2, hi_eq⟩

private theorem card_steps_lt_eq_card_values {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (ε : ℝ) (S : Finset (Fin (⊤ : SimpleGraph V).edgeFinset.card))
    {m : ℕ} (hm : S.card = m) :
    (Finset.univ.filter fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦
      i.1 < deletionCountBefore w ε ∧ i ∈ S).card =
    (Finset.univ.filter fun j : Fin m ↦
      w (sortedEdge w (S.orderEmbOfFin hm j)) < ε).card := by
  let emb := S.orderEmbOfFin hm
  refine (Finset.card_bij (fun j _ ↦ emb j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ emb.injective h)
    (fun i hi ↦ ?_)).symm
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_, Finset.orderEmbOfFin_mem S hm j⟩
    have hmem : emb j ∈ Finset.univ.filter
        fun r : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ w (sortedEdge w r) < ε :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩
    rw [filter_lt_weight_eq_filter_lt_count w ε, Finset.mem_filter] at hmem; exact hmem.2
  · rw [Finset.mem_filter] at hi
    have hrange : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi.2.2
    obtain ⟨j, rfl⟩ := hrange
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have hmem : emb j ∈ Finset.univ.filter
        fun r : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ r.1 < deletionCountBefore w ε :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2.1⟩
    rw [← filter_lt_weight_eq_filter_lt_count w ε, Finset.mem_filter] at hmem; exact hmem.2

/-- Exact threshold-barcode correspondence for `β_0`:
`β_0(X_ε) = 1 + #{j | birthValues w j < ε}`. -/
theorem betti0_thresholdGraph_eq_card_birthValues {V : Type*} [Fintype V] [Nonempty V]
    [LinearOrder V] (w : Sym2 V → ℝ) (ε : ℝ) :
    betti0 (thresholdGraph (fun u v ↦ w s(u, v)) ε) =
      1 + (Finset.univ.filter fun j : Fin (birthCount (Fintype.card V)) ↦
        birthValues w j < ε).card := by
  rw [thresholdGraph_eq_edgeDeletionFiltration w ε,
    betti0_edgeDeletionFiltration_eq w (deletionCountBefore_le w ε),
    card_steps_lt_eq_card_values w ε (birthSteps w) (card_birthSteps w)]; rfl

/-- Exact threshold-barcode correspondence for `β_1`: `β_1(X_ε) = #{j | ε ≤ deathValues w j}`. -/
theorem betti1_thresholdGraph_eq_card_deathValues {V : Type*} [Fintype V] [Nonempty V]
    [LinearOrder V] (w : Sym2 V → ℝ) (ε : ℝ) :
    betti1 (thresholdGraph (fun u v ↦ w s(u, v)) ε) =
      (Finset.univ.filter fun j : Fin (deathCount (Fintype.card V)) ↦
        ε ≤ deathValues w j).card := by
  classical
  set G := thresholdGraph (fun u v ↦ w s(u, v)) ε
  set k := deletionCountBefore w ε
  have hk : k ≤ (⊤ : SimpleGraph V).edgeFinset.card := deletionCountBefore_le w ε
  have hG_eq : G = edgeDeletionFiltration w k := thresholdGraph_eq_edgeDeletionFiltration w ε
  have hep := eulerChar_graphComplex_eq_betti_diff G
  have hncard := ncard_edgeSet_edgeDeletionFiltration w hk
  rw [← hG_eq, ← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset] at hncard
  have htop : (⊤ : SimpleGraph V).edgeFinset.card = Fintype.card V * (Fintype.card V - 1) / 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right]
  have hsum := birthCount_add_deathCount (Fintype.card_pos (α := V))
  have hb0 := betti0_thresholdGraph_eq_card_birthValues w ε
  change betti0 G = 1 + (Finset.univ.filter fun j : Fin (birthCount (Fintype.card V)) ↦
    birthValues w j < ε).card at hb0
  have hk_split : k =
      (Finset.univ.filter fun j : Fin (birthCount (Fintype.card V)) ↦
        birthValues w j < ε).card +
      (Finset.univ.filter fun j : Fin (deathCount (Fintype.card V)) ↦
        deathValues w j < ε).card := by
    have hpart :
        (Finset.univ.filter fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦ i.1 < k) =
        (Finset.univ.filter fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦
          i.1 < k ∧ i ∈ birthSteps w) ∪
        (Finset.univ.filter fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦
          i.1 < k ∧ i ∈ deathSteps w) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      refine ⟨fun hik ↦ ?_, fun h ↦ h.elim (fun x ↦ x.1) (fun x ↦ x.1)⟩
      have hi : i ∈ birthSteps w ∪ deathSteps w := by
        rw [birthSteps_union_deathSteps]; exact Finset.mem_univ i
      exact (Finset.mem_union.mp hi).elim (fun hbi ↦ Or.inl ⟨hik, hbi⟩)
        (fun hdi ↦ Or.inr ⟨hik, hdi⟩)
    have hdisj :
        Disjoint
          (Finset.univ.filter fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦
            i.1 < k ∧ i ∈ birthSteps w)
          (Finset.univ.filter fun i : Fin (⊤ : SimpleGraph V).edgeFinset.card ↦
            i.1 < k ∧ i ∈ deathSteps w) := by
      rw [Finset.disjoint_left]; intro i hbi hdi
      exact Finset.disjoint_left.mp (disjoint_birthSteps_deathSteps w)
        (Finset.mem_filter.mp hbi).2.2 (Finset.mem_filter.mp hdi).2.2
    have hcard_part := congrArg Finset.card hpart
    rw [card_filter_lt_fin hk, Finset.card_union_of_disjoint hdisj,
      card_steps_lt_eq_card_values w ε (birthSteps w) (card_birthSteps w),
      card_steps_lt_eq_card_values w ε (deathSteps w) (card_deathSteps w)] at hcard_part
    exact hcard_part
  have hd_part :
      (Finset.univ.filter fun j : Fin (deathCount (Fintype.card V)) ↦
        deathValues w j < ε).card +
      (Finset.univ.filter fun j : Fin (deathCount (Fintype.card V)) ↦
        ε ≤ deathValues w j).card = deathCount (Fintype.card V) := by
    have h := Finset.card_filter_add_card_filter_not (fun j ↦ deathValues w j < ε)
      (s := (Finset.univ : Finset (Fin (deathCount (Fintype.card V)))))
    simpa only [Finset.card_univ, Fintype.card_fin, not_lt] using h
  have hp : 1 ≤ Fintype.card V := Fintype.card_pos
  have hbc : birthCount (Fintype.card V) = Fintype.card V - 1 := birthCount_def _
  omega

end BarcodeBridge

end Papers.arxiv_2511_06153
