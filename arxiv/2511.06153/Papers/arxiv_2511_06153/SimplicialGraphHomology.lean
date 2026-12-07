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
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

/-!
# Simplicial Graph Homology and Euler–Poincaré Formula (`arXiv:2511.06153v2`)

Formalization of Section 2.1 ("Simplical Complex and Simplicial k-chains", "Homology of a
Simplicial Complex", and "Homology of Graphs") and the boundary matrix representation in Section 2.2
of Sixtus Dakurah, *Topologically Invariant Permutation Test* (`arXiv:2511.06153v2`), built on
`Papers.arxiv_2511_06153.Defs`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_06153.boundaryMatrix_apply_face`,
  `Papers.arxiv_2511_06153.exists_face_eq_of_subset`,
  `Papers.arxiv_2511_06153.boundaryMatrix_eq_one_or_neg_one_of_subset`,
  `Papers.arxiv_2511_06153.boundaryMatrix_ne_zero_iff`,
  `Papers.arxiv_2511_06153.boundaryMatrix_mul_boundaryMatrix`: 3-case entry characterization of
  the simplicial boundary matrix `B_k` and verification that `B_k * B_{k+1} = 0`.
- `Papers.arxiv_2511_06153.mem_graphComplex_iff`,
  `Papers.arxiv_2511_06153.boundary_le_ker_graphComplex`,
  `Papers.arxiv_2511_06153.betti1_eq_finrank_ker_boundary`,
  `Papers.arxiv_2511_06153.eulerChar_graphComplex`,
  `Papers.arxiv_2511_06153.eulerChar_graphComplex_eq_betti_diff`,
  `Papers.arxiv_2511_06153.betti0_eq_card_connectedComponent`,
  `Papers.arxiv_2511_06153.betti0_eq_one_of_connected`: 1-dimensional simplicial complex of a
  simple graph, chain-complex exactness `B_k ⊆ Z_k`, `β_1(G) = dim ker(∂_1)`, Euler–Poincaré
  identity `|V| - |E| = β_0 - β_1`, and `β_0` as connected-component count.
- `Papers.arxiv_2511_06153.betti1_completeGraph_nat`,
  `Papers.arxiv_2511_06153.betti1_completeGraph`,
  `Papers.arxiv_2511_06153.betti1_completeGraph_real`,
  `Papers.arxiv_2511_06153.betti1_completeGraph_of_isEmpty`: Proposition 1, showing
  `β_1(K_p) = (1/2) p^2 - (3/2) p + 1` for a complete graph on `p ≥ 1` vertices (and `β_1(K_0) = 0`
  for empty `V`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_06153

open AbstractSimplicialComplex SimpleGraph

/-! ### 1. Simplicial boundary matrix and `B_k * B_{k+1} = 0` -/

section BoundaryMatrix

variable {V : Type*} [LinearOrder V]

/-- For the `j`-th face `c.face j` of a `(k + 1)`-cell `c`, `(B_k)_{c.face j, c} = (-1)^j`. -/
@[grind =]
theorem boundaryMatrix_apply_face (K : AbstractSimplicialComplex V) (k : ℕ)
    (c : K.RealizationCell (k + 1)) (j : Fin (k + 2)) :
    boundaryMatrix K k (c.face j) c = (-1 : ℝ) ^ (j : ℕ) := by
  rw [boundaryMatrix_apply]
  exact TauCeti.OrderedSimplicialChain.boundaryCell_apply_face ℝ c j

/-- If `d` is the `j`-th face of `c` with even `j` (positive induced orientation), the boundary
matrix entry is `1`. -/
theorem boundaryMatrix_apply_face_even (K : AbstractSimplicialComplex V) (k : ℕ)
    (c : K.RealizationCell (k + 1)) {j : Fin (k + 2)} (hj : Even (j : ℕ)) :
    boundaryMatrix K k (c.face j) c = 1 := by
  rw [boundaryMatrix_apply_face, hj.neg_one_pow]

/-- If `d` is the `j`-th face of `c` with odd `j` (negative induced orientation), the boundary
matrix entry is `-1`. -/
theorem boundaryMatrix_apply_face_odd (K : AbstractSimplicialComplex V) (k : ℕ)
    (c : K.RealizationCell (k + 1)) {j : Fin (k + 2)} (hj : Odd (j : ℕ)) :
    boundaryMatrix K k (c.face j) c = -1 := by
  rw [boundaryMatrix_apply_face, hj.neg_one_pow]

/-- If `d` is not a face of `c`, the boundary matrix entry `(B_k)_{d, c}` vanishes. -/
theorem boundaryMatrix_apply_of_not_subset (K : AbstractSimplicialComplex V) (k : ℕ)
    (d : K.RealizationCell k) (c : K.RealizationCell (k + 1)) (h : ¬ d.1.1 ⊆ c.1.1) :
    boundaryMatrix K k d c = 0 := by
  rw [boundaryMatrix_apply]
  exact TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ c d h

/-- Conversely, every `k`-cell `d` contained in a `(k + 1)`-cell `c` is `c.face j` for some
index `j : Fin (k + 2)`. -/
theorem exists_face_eq_of_subset (K : AbstractSimplicialComplex V) (k : ℕ)
    (d : K.RealizationCell k) (c : K.RealizationCell (k + 1)) (hsub : d.1.1 ⊆ c.1.1) :
    ∃ j : Fin (k + 2), c.face j = d := by
  classical
  have hle1 : (c.1.1 \ d.1.1).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hsub, c.2, d.2]
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hsub, c.2, d.2]
    omega)
  have hv_mem := hv
  rw [Finset.mem_sdiff, ← c.image_vertexEmbedding, Finset.mem_image] at hv
  obtain ⟨⟨j, _, rfl⟩, _⟩ := hv
  refine ⟨j, RealizationCell.ext ?_⟩
  rw [RealizationCell.face_val]
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · rw [Finset.mem_erase] at hx
    by_contra hxd
    exact hx.1 (Finset.card_le_one.mp hle1 x (Finset.mem_sdiff.mpr ⟨hx.2, hxd⟩)
      (c.vertexEmbedding j) hv_mem)
  · rw [d.2, Finset.card_erase_of_mem (c.vertexEmbedding_mem j), c.2]
    omega

/-- When `d` is a `k`-face of a `(k + 1)`-cell `c`, `(B_k)_{d, c}` is either `1` or `-1`. -/
theorem boundaryMatrix_eq_one_or_neg_one_of_subset (K : AbstractSimplicialComplex V) (k : ℕ)
    (d : K.RealizationCell k) (c : K.RealizationCell (k + 1)) (hsub : d.1.1 ⊆ c.1.1) :
    boundaryMatrix K k d c = 1 ∨ boundaryMatrix K k d c = -1 := by
  obtain ⟨j, rfl⟩ := exists_face_eq_of_subset K k d c hsub
  rcases Nat.even_or_odd (j : ℕ) with hj | hj
  · exact Or.inl (boundaryMatrix_apply_face_even K k c hj)
  · exact Or.inr (boundaryMatrix_apply_face_odd K k c hj)

/-- An entry `(B_k)_{d, c}` of the simplicial boundary matrix is nonzero if and only if `d` is a
face of `c`. -/
theorem boundaryMatrix_ne_zero_iff (K : AbstractSimplicialComplex V) (k : ℕ)
    (d : K.RealizationCell k) (c : K.RealizationCell (k + 1)) :
    boundaryMatrix K k d c ≠ 0 ↔ d.1.1 ⊆ c.1.1 := by
  refine ⟨fun hne ↦ ?_, fun hsub ↦ ?_⟩
  · by_contra hnot
    exact hne (boundaryMatrix_apply_of_not_subset K k d c hnot)
  · rcases boundaryMatrix_eq_one_or_neg_one_of_subset K k d c hsub with h | h <;>
      rw [h] <;> norm_num

/-- The product of consecutive boundary matrices vanishes: `B_k * B_{k+1} = 0`. -/
theorem boundaryMatrix_mul_boundaryMatrix (K : AbstractSimplicialComplex V) (k : ℕ)
    [Fintype (K.RealizationCell (k + 1))] :
    boundaryMatrix K k * boundaryMatrix K (k + 1) = 0 := by
  ext d e
  simp only [Matrix.mul_apply, Matrix.zero_apply, boundaryMatrix_apply]
  have hdd :
      TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ k
        (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ (k + 1)
          (Finsupp.single e 1)) d = 0 := by
    have hcomp := congrArg (fun f ↦ f (Finsupp.single e 1) d)
      (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) ℝ k)
    simpa using hcomp
  rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
    TauCeti.OrderedSimplicialChain.boundaryCell_def, map_sum,
    Finsupp.finsetSum_apply] at hdd
  have hsum_supp :
      ∑ c : K.RealizationCell (k + 1),
        TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d *
          TauCeti.OrderedSimplicialChain.boundaryCell ℝ e c =
      ∑ c ∈ (TauCeti.OrderedSimplicialChain.boundaryCell (K := K) ℝ e).support,
        TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d *
          TauCeti.OrderedSimplicialChain.boundaryCell ℝ e c := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro c _ hc
    rw [Finsupp.notMem_support_iff.mp hc, mul_zero]
  rw [hsum_supp, TauCeti.OrderedSimplicialChain.support_boundaryCell,
    Finset.sum_image (fun i _ j _ hij ↦ e.face_injective hij), ← hdd]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, map_smul,
    TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply, smul_eq_mul,
    mul_comm]

end BoundaryMatrix

/-! ### 2. Graph simplicial complex, Betti numbers, and Euler–Poincaré formula -/

section GraphComplex

/-- Characterization of simplices of `graphComplex G`: singletons `{v}` and adjacent pairs
`{u, v}` with `u ≠ v` and `G.Adj u v`. -/
@[simp, grind =]
theorem mem_graphComplex_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (σ : Finset V) :
    σ ∈ graphComplex G ↔ (∃ v, σ = {v}) ∨ (∃ u v, u ≠ v ∧ G.Adj u v ∧ σ = {u, v}) := by
  rw [graphComplex_def, AbstractSimplicialComplex.mem_skeleton,
    SimpleGraph.mem_cliqueComplex_iff]
  constructor
  · rintro ⟨⟨hne, hcl⟩, hcard⟩
    rcases Nat.le_succ_iff.mp hcard with hle1 | hcard2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hle1 (Finset.card_pos.mpr hne))
      exact Or.inl ⟨v, rfl⟩
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard2
      exact Or.inr ⟨u, v, huv, hcl (by simp) (by simp) huv, rfl⟩
  · rintro (⟨v, rfl⟩ | ⟨u, v, huv, hadj, rfl⟩)
    · exact ⟨⟨Finset.singleton_nonempty v, by simp⟩, by simp⟩
    · refine ⟨⟨⟨u, by simp⟩, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hxy rfl).elim
      · simp [Finset.card_pair huv]

/-- `graphComplex` is monotone with respect to the subgraph order. -/
theorem graphComplex_mono {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G) :
    graphComplex H ≤ graphComplex G :=
  AbstractSimplicialComplex.skeleton_mono (SimpleGraph.cliqueComplex_mono hHG) le_rfl

private theorem singleton_mem_graphComplex {V : Type*} (G : SimpleGraph V) (v : V) :
    ({v} : Finset V) ∈ graphComplex G := by
  classical
  exact (mem_graphComplex_iff G {v}).mpr (Or.inl ⟨v, rfl⟩)

private theorem pair_mem_graphComplex {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) : ({u, v} : Finset V) ∈ graphComplex G :=
  (mem_graphComplex_iff G {u, v}).mpr (Or.inr ⟨u, v, hadj.ne, hadj, rfl⟩)

/-- Canonical bijection between 0-cells of `graphComplex G` and vertices `V`. -/
def realizationCellZeroEquiv {V : Type*} [LinearOrder V] (G : SimpleGraph V) :
    (graphComplex G).RealizationCell 0 ≃ V where
  toFun c := c.vertexEmbedding 0
  invFun v := RealizationCell.vertex (graphComplex G) v
  left_inv c := c.eq_vertex.symm
  right_inv v := RealizationCell.vertexEmbedding_vertex v (0 : Fin 1)

/-- The number of 0-cells in `graphComplex G` equals `Fintype.card V`. -/
@[simp, grind =]
theorem card_realizationCell_zero {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [Fintype ((graphComplex G).RealizationCell 0)] :
    Fintype.card ((graphComplex G).RealizationCell 0) = Fintype.card V :=
  Fintype.card_congr (realizationCellZeroEquiv G)

private theorem toFinset_mem_graphComplex {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Sym2 V} (hs : s ∈ G.edgeSet) :
    s.toFinset ∈ graphComplex G ∧ s.toFinset.card = 2 := by
  induction s using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := hs
    have hset : s(u, v).toFinset = {u, v} := by
      ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
    rw [hset]
    exact ⟨pair_mem_graphComplex hadj, Finset.card_pair hadj.ne⟩

private def edgeToRealizationCellOne {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeFinset → (graphComplex G).RealizationCell 1 :=
  fun e ↦
    ⟨⟨e.1.toFinset, (toFinset_mem_graphComplex (SimpleGraph.mem_edgeFinset.mp e.2)).1⟩,
      (toFinset_mem_graphComplex (SimpleGraph.mem_edgeFinset.mp e.2)).2⟩

/-- Canonical bijection between 1-cells of `graphComplex G` and edges `G.edgeFinset`. -/
def realizationCellOneEquiv {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (graphComplex G).RealizationCell 1 ≃ G.edgeFinset where
  toFun c :=
    ⟨s(c.vertexEmbedding 0, c.vertexEmbedding 1), by
      rw [SimpleGraph.mem_edgeFinset]
      have hne : c.vertexEmbedding 0 ≠ c.vertexEmbedding 1 :=
        c.vertexEmbedding.injective.ne (by decide)
      rcases (mem_graphComplex_iff G c.1.1).mp c.1.2 with ⟨v, hv⟩ | ⟨u, w, _, hadj, huw⟩
      · have hc := c.2; rw [hv, Finset.card_singleton] at hc; omega
      · have h0 : c.vertexEmbedding 0 ∈ ({u, w} : Finset V) := huw ▸ c.vertexEmbedding_mem 0
        have h1 : c.vertexEmbedding 1 ∈ ({u, w} : Finset V) := huw ▸ c.vertexEmbedding_mem 1
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · exact (hne (h0.trans h1.symm)).elim
        · rw [h0, h1]; exact hadj
        · rw [h0, h1]; exact hadj.symm
        · exact (hne (h0.trans h1.symm)).elim⟩
  invFun := edgeToRealizationCellOne G
  left_inv c := by
    apply RealizationCell.ext
    change s(c.vertexEmbedding 0, c.vertexEmbedding 1).toFinset = c.1.1
    rw [← c.image_vertexEmbedding]
    ext x
    simp only [Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩), ?_⟩
    rintro ⟨⟨_ | _ | k, hk⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  right_inv e := by
    apply Subtype.ext
    change s((edgeToRealizationCellOne G e).vertexEmbedding 0,
      (edgeToRealizationCellOne G e).vertexEmbedding 1) = e.1
    have hmem0 : (edgeToRealizationCellOne G e).vertexEmbedding 0 ∈ e.1 := by
      rw [← Sym2.mem_toFinset]; exact (edgeToRealizationCellOne G e).vertexEmbedding_mem 0
    have hmem1 : (edgeToRealizationCellOne G e).vertexEmbedding 1 ∈ e.1 := by
      rw [← Sym2.mem_toFinset]; exact (edgeToRealizationCellOne G e).vertexEmbedding_mem 1
    have hne : (edgeToRealizationCellOne G e).vertexEmbedding 0 ≠
        (edgeToRealizationCellOne G e).vertexEmbedding 1 :=
      (edgeToRealizationCellOne G e).vertexEmbedding.injective.ne (by decide)
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Sym2.mem_iff] at hmem0 hmem1
      rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
      · exact (hne (h0.trans h1.symm)).elim
      · rw [h0, h1]
      · rw [h0, h1, Sym2.eq_swap]
      · exact (hne (h0.trans h1.symm)).elim

/-- The number of 1-cells in `graphComplex G` equals `G.edgeFinset.card`. -/
@[simp, grind =]
theorem card_realizationCell_one {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype ((graphComplex G).RealizationCell 1)] :
    Fintype.card ((graphComplex G).RealizationCell 1) = G.edgeFinset.card :=
  (Fintype.card_congr (realizationCellOneEquiv G)).trans (Fintype.card_coe G.edgeFinset)

/-- `graphComplex G` has no `k`-simplices for `k ≥ 2`. -/
theorem isEmpty_realizationCell_of_two_le {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    IsEmpty ((graphComplex G).RealizationCell k) :=
  ⟨fun c ↦ by
    have hle : c.1.1.card ≤ 2 := (AbstractSimplicialComplex.mem_skeleton.mp c.1.2).2
    have hcard := c.2
    omega⟩

/-- All higher Betti numbers `β_k(G)` vanish for `k ≥ 2`. -/
@[simp, grind =]
theorem bettiNumber_graphComplex_eq_zero_of_two_le {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    (graphComplex G).bettiNumber ℝ k = 0 :=
  (graphComplex G).bettiNumber_eq_zero_of_bound ℝ (d := 2)
    (fun _ hσ ↦ (AbstractSimplicialComplex.mem_skeleton.mp hσ).2) hk

/-- Boundary chains of `graphComplex G` are cycles: `B_k ⊆ Z_k` (`draft.article.tex:126`). -/
theorem boundary_le_ker_graphComplex {V : Type*} [LinearOrder V] (G : SimpleGraph V) (k : ℕ) :
    LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := graphComplex G) ℝ k) ≤
      LinearMap.ker ((graphComplex G).orderedOutBoundary ℝ k) :=
  (graphComplex G).boundary_le_ker_orderedOutBoundary ℝ k

/-- Since `graphComplex G` has no 2-simplices (`img(∂_2) = 0`), `β_1(G) = dim ker(∂_1)`
(`draft.article.tex:142`). -/
theorem betti1_eq_finrank_ker_boundary {V : Type*} [LinearOrder V] (G : SimpleGraph V) :
    betti1 G =
      Module.finrank ℝ
        (LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := graphComplex G) ℝ 0)) := by
  have hempty : IsEmpty ((graphComplex G).RealizationCell 2) :=
    isEmpty_realizationCell_of_two_le G le_rfl
  have hsub : Subsingleton (TauCeti.OrderedSimplicialChain (graphComplex G) ℝ 2) := inferInstance
  have hbot :
      (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := graphComplex G) ℝ 1)).comap
        (LinearMap.ker ((graphComplex G).orderedOutBoundary ℝ 1)).subtype = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_range] at hx
    obtain ⟨w, hw⟩ := hx
    rw [Subsingleton.elim w 0, map_zero] at hw
    exact Subtype.ext hw.symm
  rw [betti1_def, bettiNumber_def, (Submodule.quotEquivOfEqBot _ hbot).finrank_eq,
    orderedOutBoundary_succ]
  rfl

private theorem finite_faces_graphComplex {V : Type*} [Finite V] (G : SimpleGraph V) :
    (graphComplex G).faces.Finite :=
  (Set.toFinite _).subset fun _ _ ↦ Set.mem_univ _

private theorem finite_face_graphComplex {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (TauCeti.SetLike.Face (graphComplex G)) :=
  (finite_faces_graphComplex G).to_subtype

/-- The Euler characteristic of `graphComplex G` is `|V| - |E|`. -/
theorem eulerChar_graphComplex {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (graphComplex G).eulerChar = (Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ) := by
  have hfin := finite_faces_graphComplex G
  rw [(graphComplex G).eulerChar_eq_sum_faceCount hfin (d := 2)
      (fun _ hσ ↦ (AbstractSimplicialComplex.mem_skeleton.mp hσ).2),
    Finset.sum_range_succ, Finset.sum_range_one]
  have hf0 : (graphComplex G).faceCount 0 = Fintype.card V := by
    rw [← (graphComplex G).natCard_realizationCell_eq_faceCount 0]
    exact (Nat.card_congr (realizationCellZeroEquiv G)).trans Nat.card_eq_fintype_card
  have hf1 : (graphComplex G).faceCount 1 = G.edgeFinset.card := by
    rw [← (graphComplex G).natCard_realizationCell_eq_faceCount 1]
    exact (Nat.card_congr (realizationCellOneEquiv G)).trans
      (Nat.card_eq_fintype_card.trans (Fintype.card_coe G.edgeFinset))
  rw [hf0, hf1]
  norm_num
  ring

/-- Euler–Poincaré identity for graphs: `|V| - |E| = β_0(G) - β_1(G)`. -/
theorem eulerChar_graphComplex_eq_betti_diff {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ) = (betti0 G : ℤ) - (betti1 G : ℤ) := by
  have : Finite (TauCeti.SetLike.Face (graphComplex G)) := finite_face_graphComplex G
  have hep := (graphComplex G).eulerChar_eq_sum_bettiNumber ℝ (d := 2)
    (fun _ hσ ↦ (AbstractSimplicialComplex.mem_skeleton.mp hσ).2)
  rw [eulerChar_graphComplex, Finset.sum_range_succ, Finset.sum_range_one] at hep
  rw [betti0_def, betti1_def]
  omega

private theorem vertex_sub_vertex_mem_range_of_adj {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    Finsupp.single (RealizationCell.vertex (graphComplex G) v) (1 : ℝ) -
      Finsupp.single (RealizationCell.vertex (graphComplex G) u) 1 ∈
    LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := graphComplex G) ℝ 0) := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hmem : insert v (RealizationCell.vertex (graphComplex G) u).1.1 ∈ graphComplex G := by
      simpa [Finset.pair_comm] using pair_mem_graphComplex hadj
    have hlt : ∀ w ∈ (RealizationCell.vertex (graphComplex G) u).1.1, w < v := by
      intro w hw; rw [RealizationCell.vertex_val, Finset.mem_singleton] at hw; exact hw ▸ huv
    let e := (RealizationCell.vertex (graphComplex G) u).cone v hlt hmem
    refine ⟨Finsupp.single e 1, ?_⟩
    have hf1 : e.face 1 = RealizationCell.vertex (graphComplex G) u :=
      RealizationCell.face_cone_last _ v hlt hmem
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two,
      RealizationCell.face_cone_zero, hf1]
    simp [sub_eq_add_neg]
  · simp
  · have hmem : insert u (RealizationCell.vertex (graphComplex G) v).1.1 ∈ graphComplex G := by
      simpa [Finset.pair_comm] using pair_mem_graphComplex hadj.symm
    have hlt : ∀ w ∈ (RealizationCell.vertex (graphComplex G) v).1.1, w < u := by
      intro w hw; rw [RealizationCell.vertex_val, Finset.mem_singleton] at hw; exact hw ▸ hvu
    let e := (RealizationCell.vertex (graphComplex G) v).cone u hlt hmem
    refine ⟨-Finsupp.single e 1, ?_⟩
    have hf1 : e.face 1 = RealizationCell.vertex (graphComplex G) v :=
      RealizationCell.face_cone_last _ u hlt hmem
    rw [map_neg, TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two,
      RealizationCell.face_cone_zero, hf1]
    simp [sub_eq_add_neg]

private theorem vertex_sub_vertex_mem_range_of_reachable {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {u v : V} (hr : G.Reachable u v) :
    Finsupp.single (RealizationCell.vertex (graphComplex G) v) (1 : ℝ) -
      Finsupp.single (RealizationCell.vertex (graphComplex G) u) 1 ∈
    LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := graphComplex G) ℝ 0) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => simp
  | @cons a b c hadj _ ih =>
    have hsum := Submodule.add_mem _ ih (vertex_sub_vertex_mem_range_of_adj hadj)
    convert hsum using 1
    abel

/-- The 0-th Betti number `β_0(G)` equals the number of connected components of `G`. -/
theorem betti0_eq_card_connectedComponent {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) :
    betti0 G = Fintype.card G.ConnectedComponent := by
  classical
  let φ : TauCeti.OrderedSimplicialChain (graphComplex G) ℝ 0 →ₗ[ℝ]
      (G.ConnectedComponent → ℝ) :=
    Finsupp.linearCombination ℝ fun c ↦
      Pi.single (G.connectedComponentMk (c.vertexEmbedding 0)) (1 : ℝ)
  let ψ : (G.ConnectedComponent → ℝ) →ₗ[ℝ]
      TauCeti.OrderedSimplicialChain (graphComplex G) ℝ 0 :=
    { toFun := fun f ↦ ∑ comp : G.ConnectedComponent,
        f comp • Finsupp.single (RealizationCell.vertex (graphComplex G) comp.out) (1 : ℝ)
      map_add' := fun f g ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hψ_single : ∀ comp : G.ConnectedComponent,
      ψ (Pi.single comp 1) =
        Finsupp.single (RealizationCell.vertex (graphComplex G) comp.out) (1 : ℝ) := by
    intro comp
    dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single comp]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hmem; exact (hmem (Finset.mem_univ comp)).elim
  have hker_out : LinearMap.ker ((graphComplex G).orderedOutBoundary ℝ 0) = ⊤ := by
    ext x; simp
  have hrange :
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := graphComplex G) ℝ 0) =
      LinearMap.ker φ := by
    apply le_antisymm
    · rw [LinearMap.range_le_ker_iff]
      ext e
      simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
        TauCeti.OrderedSimplicialChain.boundary_single_one,
        TauCeti.OrderedSimplicialChain.boundaryCell_def, LinearMap.zero_apply, φ]
      rw [Fin.sum_univ_two, map_add, map_smul, Finsupp.linearCombination_single]
      have hadj : G.Adj ((e.face 0).vertexEmbedding 0) ((e.face 1).vertexEmbedding 0) := by
        have hne : (e.face 0).vertexEmbedding 0 ≠ (e.face 1).vertexEmbedding 0 := by
          intro h
          have hf : e.face 0 = e.face 1 := by
            rw [(e.face 0).eq_vertex, (e.face 1).eq_vertex, h]
          exact absurd (e.face_injective hf) (by decide)
        rcases (mem_graphComplex_iff G e.1.1).mp e.1.2 with ⟨v, hv⟩ | ⟨u, w, _, hadj, huw⟩
        · have hc := e.2; rw [hv, Finset.card_singleton] at hc; omega
        · have hm0 : (e.face 0).vertexEmbedding 0 ∈ ({u, w} : Finset V) :=
            huw ▸ e.face_val_subset 0 ((e.face 0).vertexEmbedding_mem 0)
          have hm1 : (e.face 1).vertexEmbedding 0 ∈ ({u, w} : Finset V) :=
            huw ▸ e.face_val_subset 1 ((e.face 1).vertexEmbedding_mem 0)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
          rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
          · exact (hne (h0.trans h1.symm)).elim
          · rw [h0, h1]; exact hadj
          · rw [h0, h1]; exact hadj.symm
          · exact (hne (h0.trans h1.symm)).elim
      rw [SimpleGraph.ConnectedComponent.sound hadj.reachable]
      simp
    · intro z hz
      rw [LinearMap.mem_ker] at hz
      have hψφ : ψ (φ z) =
          ∑ c ∈ z.support, z c • Finsupp.single
            (RealizationCell.vertex (graphComplex G)
              (G.connectedComponentMk (c.vertexEmbedding 0)).out) (1 : ℝ) := by
        simp only [φ, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hψ_single]
      have hsub_eq : z - ψ (φ z) =
          ∑ c ∈ z.support, z c •
            (Finsupp.single c (1 : ℝ) -
              Finsupp.single
                (RealizationCell.vertex (graphComplex G)
                  (G.connectedComponentMk (c.vertexEmbedding 0)).out) (1 : ℝ)) := by
        rw [hψφ]
        conv_lhs => lhs; rw [← z.sum_single]
        rw [Finsupp.sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hz, map_zero, sub_zero] at hsub_eq
      rw [hsub_eq]
      refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
      rw [c.eq_vertex]
      refine vertex_sub_vertex_mem_range_of_reachable ?_
      rw [RealizationCell.vertexEmbedding_vertex]
      exact SimpleGraph.ConnectedComponent.exact
        (Quot.out_eq (G.connectedComponentMk (c.vertexEmbedding 0)))
  have hsurj : Function.Surjective φ := by
    intro f
    refine ⟨ψ f, ?_⟩
    ext comp
    simp only [φ, ψ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      Finsupp.linearCombination_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single comp]
    · have hout : G.connectedComponentMk comp.out = comp := Quot.out_eq comp
      simp [RealizationCell.vertexEmbedding_vertex, hout]
    · intro b _ hb
      have hout : G.connectedComponentMk b.out = b := Quot.out_eq b
      simp [RealizationCell.vertexEmbedding_vertex, hout, Ne.symm hb]
    · intro hmem; exact (hmem (Finset.mem_univ comp)).elim
  let eTop : (LinearMap.ker ((graphComplex G).orderedOutBoundary ℝ 0) : Type _) ≃ₗ[ℝ]
      TauCeti.OrderedSimplicialChain (graphComplex G) ℝ 0 :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, hker_out ▸ Submodule.mem_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eHom : (graphComplex G).SimplicialHomology ℝ 0 ≃ₗ[ℝ] (G.ConnectedComponent → ℝ) :=
    (Submodule.Quotient.equiv _ (LinearMap.ker φ) eTop (by
      ext x
      rw [Submodule.mem_map, LinearMap.mem_ker]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker] at hy
        exact hy
      · intro hx
        refine ⟨⟨x, hker_out ▸ Submodule.mem_top⟩, ?_, rfl⟩
        rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker]
        exact hx)).trans
      (φ.quotKerEquivOfSurjective hsurj)
  rw [betti0_def, bettiNumber_def, eHom.finrank_eq, Module.finrank_pi]

/-- For a nonempty connected finite graph `G`, `β_0(G) = 1`. -/
@[simp, grind =]
theorem betti0_eq_one_of_connected {V : Type*} [Finite V] [Nonempty V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) :
    betti0 G = 1 := by
  cases nonempty_fintype V
  rw [betti0_eq_card_connectedComponent, Fintype.card_eq_one_iff]
  exact ⟨G.connectedComponentMk (Classical.arbitrary V), fun c ↦
    Quot.inductionOn c fun u ↦ Quot.sound (hG.preconnected u _)⟩

/-- For the empty graph `⊥` on `V`, `β_0(⊥) = |V|`. -/
@[simp, grind =]
theorem betti0_bot {V : Type*} [Fintype V] [LinearOrder V] :
    betti0 (⊥ : SimpleGraph V) = Fintype.card V := by
  rw [betti0_eq_card_connectedComponent]
  refine Fintype.card_congr
    { toFun := fun c ↦ c.out
      invFun := fun v ↦ (⊥ : SimpleGraph V).connectedComponentMk v
      left_inv := fun c ↦ Quot.out_eq c
      right_inv := fun v ↦ by
        have h : (⊥ : SimpleGraph V).Reachable
            ((⊥ : SimpleGraph V).connectedComponentMk v).out v :=
          SimpleGraph.ConnectedComponent.exact
            (Quot.out_eq ((⊥ : SimpleGraph V).connectedComponentMk v))
        generalize hx : ((⊥ : SimpleGraph V).connectedComponentMk v).out = x at h
        obtain ⟨p⟩ := h
        dsimp only
        rw [hx]
        exact @SimpleGraph.Walk.rec _ (⊥ : SimpleGraph V) (fun {u w} _ ↦ u = w)
          (fun {_} ↦ rfl) (fun hadj _ _ ↦ False.elim hadj) _ _ p }

/-- For the empty graph `⊥` on `V`, `β_1(⊥) = 0`. -/
@[simp, grind =]
theorem betti1_bot {V : Type*} [Finite V] [LinearOrder V] :
    betti1 (⊥ : SimpleGraph V) = 0 := by
  cases nonempty_fintype V
  have hep := eulerChar_graphComplex_eq_betti_diff (⊥ : SimpleGraph V)
  rw [betti0_bot, Finset.card_eq_zero.mpr (by ext e; simp)] at hep
  omega

end GraphComplex

/-! ### 3. Proposition 1: First Betti number of a complete graph -/

section CompleteGraph

/-- Rational identity for Proposition 1 (`draft.article.tex:143-154`): for a complete graph on
`p ≥ 1` vertices, `β_1(K_p) = (1 / 2) * p^2 - (3 / 2) * p + 1`. -/
theorem betti1_completeGraph {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V] :
    (betti1 (⊤ : SimpleGraph V) : ℚ) =
      (1 / 2 : ℚ) * (Fintype.card V : ℚ) ^ 2 - (3 / 2 : ℚ) * (Fintype.card V : ℚ) + 1 := by
  have hconn : (⊤ : SimpleGraph V).Connected := SimpleGraph.Connected.mk fun u v ↦ by
    rcases eq_or_ne u v with rfl | huv
    · exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable huv
  have hep := eulerChar_graphComplex_eq_betti_diff (⊤ : SimpleGraph V)
  rw [betti0_eq_one_of_connected hconn, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Nat.choose_two_right] at hep
  have hepQ : (Fintype.card V : ℚ) -
      ((Fintype.card V * (Fintype.card V - 1) / 2 : ℕ) : ℚ) =
      1 - (betti1 (⊤ : SimpleGraph V) : ℚ) := by
    exact_mod_cast hep
  have heven : 2 ∣ Fintype.card V * (Fintype.card V - 1) := (Nat.even_mul_pred_self _).two_dvd
  have hdiv : ((Fintype.card V * (Fintype.card V - 1) / 2 : ℕ) : ℚ) =
      (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) / 2 := by
    rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub Fintype.card_pos]
    push_cast
    ring
  rw [hdiv] at hepQ
  linarith

/-- Natural-number identity for Proposition 1 (`draft.article.tex:143-154`): for a complete
graph on `p ≥ 1` vertices, `2 * β_1(K_p) = p^2 + 2 - 3 * p`. -/
theorem betti1_completeGraph_nat {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V] :
    2 * betti1 (⊤ : SimpleGraph V) = Fintype.card V ^ 2 + 2 - 3 * Fintype.card V := by
  have hq := betti1_completeGraph (V := V)
  set p := Fintype.card V
  have hp : 1 ≤ p := Fintype.card_pos
  rcases Nat.lt_trichotomy p 2 with hp1 | hp2 | hp3
  · have hp_eq : p = 1 := by omega
    rw [hp_eq] at hq ⊢; norm_num at hq ⊢; exact Int.ofNat_eq_zero.mp (by linarith)
  · rw [hp2] at hq ⊢; norm_num at hq ⊢; exact Int.ofNat_eq_zero.mp (by linarith)
  · have h3p : 3 * p ≤ p ^ 2 + 2 := by nlinarith
    have hcast : ((2 * betti1 (⊤ : SimpleGraph V) : ℕ) : ℚ) =
        ((p ^ 2 + 2 - 3 * p : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub h3p]
      linarith
    exact Nat.cast_injective (R := ℚ) hcast

/-- Real-valued Proposition 1 (`draft.article.tex:143-154`): for a complete graph on `p ≥ 1`
vertices, `β_1(K_p) = (1 / 2) * p^2 - (3 / 2) * p + 1`. -/
theorem betti1_completeGraph_real {V : Type*} [Fintype V] [Nonempty V] [LinearOrder V] :
    (betti1 (⊤ : SimpleGraph V) : ℝ) =
      (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ 2 - (3 / 2 : ℝ) * (Fintype.card V : ℝ) + 1 := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (betti1_completeGraph (V := V))
  push_cast at hq
  exact hq

/-- Boundary case `p = 0` for Proposition 1: on an empty vertex type `V`, `β_1(K_0) = 0`
(explaining why `p ≥ 1` / `[Nonempty V]` is required for `(1/2) p^2 - (3/2) p + 1 = 1`). -/
theorem betti1_completeGraph_of_isEmpty {V : Type*} [IsEmpty V] [LinearOrder V] :
    betti1 (⊤ : SimpleGraph V) = 0 := by
  rw [Subsingleton.elim (⊤ : SimpleGraph V) ⊥, betti1_bot]

end CompleteGraph

end Papers.arxiv_2511_06153
