module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jozsef Solymosi, "On the Turán number of the $G_{3\times 3}$ in linear hypergraphs",
arXiv:2504.16973v3, https://arxiv.org/abs/2504.16973. Original paper copyright (c) 2025 Jozsef
Solymosi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Design.SteinerTripleGrid
public import PaperLib.Combinatorics.BlockDesign.TwoCoreConjecture
public import PaperLib.Combinatorics.ExtremalGraphTheory.SixThreeDensity
public import PaperLib.Combinatorics.Hypergraph.Grid

/-!
# Further Problems: Nine-Vertex `2`-Cores, Grids, and the Triangular Prism

Formalization of Section 1 and Section 3 (*Further problems*,
`main.tex`) of József Solymosi, *On the Turán number of the
$G_{3\times 3}$ in linear hypergraphs* (`arXiv:2504.16973v3`), bridging Solymosi's nine-vertex
`2`-core conjecture (`SteinerTriple.NineVertexTwoCoreConjecture`), the Füredi–Ruszinkó grid-free
Steiner triple system conjecture (`SteinerTriple.FurediRuszinkoGridFreeSTSConjectureAt`,
`SteinerTriple.FurediRuszinkoGridFreeSTSConjecture`), the Solymosi–Solymosi dense linear small-core
conjectures (`SteinerTriple.DenseLinearAtMostNineVertexTwoCoreConjecture`,
`SteinerTriple.DenseLinearNineVertexTwoCoreConjecture`), the `(6, 3)` Brown–Erdős–Sós conjecture
(`TauCeti.UniformHypergraph.BrownErdosSosConjectureAt 6`), the `3 × 3` grid
(`TauCeti.UniformHypergraph.gridHypergraph 3`), the triangular prism
(`TauCeti.UniformHypergraph.prismHypergraph`), and the `7`-edge linear `2`-core witness
(`TauCeti.UniformHypergraph.sevenEdgeLinearTwoCore`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2504_16973`:

- **Nine-vertex linear `2`-core structural classification & sharpness**:
  - `gridHypergraph_three_or_prism_embeds_of_card_edges_eq_six`:
    any `6`-edge linear `3`-uniform `2`-core on `9` vertices embeds `gridHypergraph 3` or
    `prismHypergraph`.
  - `gridHypergraph_three_or_prism_embeds_or_seven_le_card_edges`:
    trichotomy for any linear `3`-uniform `2`-core on `9` vertices: it embeds `gridHypergraph 3`,
    embeds `prismHypergraph`, or has at least `7` hyperedges.
  - `exists_nine_vertex_linear_two_core_not_embeds_grid_or_prism`:
    `sevenEdgeLinearTwoCore` is a `7`-edge linear `3`-uniform `2`-core on `Fin 9` into which
    neither `gridHypergraph 3` nor `prismHypergraph` embeds, showing that the `6`-edge hypothesis
    above is sharp.
- **Steiner triple systems and Solymosi's nine-vertex `2`-core conjecture**:
  - `hasNineVertexTwoCore_iff_exists_embeds_six_edges`: equivalence between
    `SteinerTriple.HasNineVertexTwoCore blocks` and embedding a linear `3`-uniform hypergraph on
    `Fin 9` of minimum degree `≥ 2` and at least `6` hyperedges.
  - `hasNineVertexTwoCore_of_gridHypergraph_three_embeds`,
    `hasNineVertexTwoCore_of_prismHypergraph_embeds`,
    `nineVertexTwoCoreConjecture_of_forall_large_embeds_grid`: embedding either the `3 × 3` grid
    or the triangular prism yields a nine-vertex `2`-core, so universal grid containment in large
    Steiner triple systems implies `SteinerTriple.NineVertexTwoCoreConjecture`.
  - `not_furediRuszinko_at_three_implies_nineVertexTwoCoreConjecture`: failure of
    `SteinerTriple.FurediRuszinkoGridFreeSTSConjectureAt 3` implies
    `SteinerTriple.NineVertexTwoCoreConjecture`.
  - `denseLinearNineVertexTwoCoreConjecture_implies_nineVertexTwoCoreConjecture`,
    `denseLinearNineVertexTwoCoreConjecture_implies_linearBrownErdosSos_at_six`,
    `denseLinearNineVertexTwoCoreConjecture_implies_brownErdosSos_at_six`,
    `denseLinearAtMostNineVertexTwoCoreConjecture_implies_small_core_dichotomy`: consequences of
    the Solymosi–Solymosi dense linear small-core conjectures for
    `SteinerTriple.NineVertexTwoCoreConjecture`, the `k = 6` Brown–Erdős–Sós conjecture, and
    small-core edge counts on `m ∈ {6, 7, 8, 9}` vertices.
  - `gridcore_conjecture_implies_six_edges_on_nine_vertices`: under
    `SteinerTriple.NineVertexTwoCoreConjecture`, every sufficiently large Steiner triple system
    embeds a linear `3`-uniform hypergraph on `Fin 9` with `2 ≤ minDegree` and `6 ≤ #edges`.
  - `grid_or_prism_embeds_of_embeds_six_edge_two_core`,
    `gridcore_conjecture_implies_grid_or_prism_or_seven_edges`,
    `gridcore_conjecture_implies_grid_or_prism_of_minimal_two_core`: conditional trichotomy under
    `SteinerTriple.NineVertexTwoCoreConjecture` and specialization to minimal (`6`-edge)
    nine-vertex `2`-cores.
- **Finite-order witnesses (`boseBlocks 1` and `fanoBlocks`)**:
  - `gridHypergraph_three_embeds_boseBlocks_one`: `gridHypergraph 3` embeds into the `9`-point
    Bose Steiner triple system `boseBlocks 1`.
  - `not_prismHypergraph_embeds_of_card_eq_nine`,
    `not_prismHypergraph_embeds_boseBlocks_one`: no order-`9` Steiner triple system (in particular
    `boseBlocks 1`) embeds `prismHypergraph`.
  - `not_gridHypergraph_three_embeds_fanoBlocks`,
    `not_prismHypergraph_embeds_fanoBlocks`: the `7`-point Fano plane `fanoBlocks` embeds neither
    `gridHypergraph 3` nor `prismHypergraph`.

## Source correspondence

- `main.tex` (Section 1, lines 97--99, and Section 3,
  *Further problems*, lines 197--247):
  - Lines 97--99 & 199--200 (Füredi--Ruszinkó conjecture vs. `G_{3×3}` in large STSs):
    `SteinerTriple.FurediRuszinkoGridFreeSTSConjectureAt`,
    `SteinerTriple.FurediRuszinkoGridFreeSTSConjecture`,
    `not_furediRuszinko_at_three_implies_nineVertexTwoCoreConjecture`.
  - `\label{gridcore}`: `SteinerTriple.NineVertexTwoCoreConjecture` (imported from
    `PaperLib.Combinatorics.BlockDesign.TwoCoreConjecture`),
    `hasNineVertexTwoCore_iff_exists_embeds_six_edges`,
    `gridcore_conjecture_implies_six_edges_on_nine_vertices`,
    `nineVertexTwoCoreConjecture_of_forall_large_embeds_grid`.
  - Line 208 & Brown--Erdős--Sós footnote (Solymosi--Solymosi 2017 dense linear conjecture and
    `k = 6` Brown--Erdős--Sós):
    `SteinerTriple.DenseLinearAtMostNineVertexTwoCoreConjecture`,
    `SteinerTriple.DenseLinearNineVertexTwoCoreConjecture`,
    `denseLinearNineVertexTwoCoreConjecture_implies_nineVertexTwoCoreConjecture`,
    `denseLinearNineVertexTwoCoreConjecture_implies_linearBrownErdosSos_at_six`,
    `denseLinearNineVertexTwoCoreConjecture_implies_brownErdosSos_at_six`,
    `denseLinearAtMostNineVertexTwoCoreConjecture_implies_small_core_dichotomy`,
    `hasNineVertexTwoCore_iff_exists_embeds_six_edges`,
    `gridcore_conjecture_implies_six_edges_on_nine_vertices`.
  - Line 210 & `\label{fig:prism}` (grid vs. prism/double triangle on `9` vertices):
    `gridHypergraph_three_or_prism_embeds_of_card_edges_eq_six`,
    `gridHypergraph_three_or_prism_embeds_or_seven_le_card_edges`,
    `exists_nine_vertex_linear_two_core_not_embeds_grid_or_prism`,
    `grid_or_prism_embeds_of_embeds_six_edge_two_core`,
    `gridcore_conjecture_implies_grid_or_prism_or_seven_edges`,
    `gridcore_conjecture_implies_grid_or_prism_of_minimal_two_core`.

## Formalization Notes

- In Section 3 (line 210 of `main.tex`), the text states that the
  `3 × 3` grid and the triangular prism are subgraphs of any other `2`-core on nine vertices.
  This holds for every `6`-edge linear `3`-uniform `2`-core on nine vertices
  (`gridHypergraph_three_or_prism_embeds_of_card_edges_eq_six`), but fails at `7` edges, as
  witnessed by `TauCeti.UniformHypergraph.sevenEdgeLinearTwoCore`
  (`exists_nine_vertex_linear_two_core_not_embeds_grid_or_prism`).
-/

public section

namespace Papers.arxiv_2504_16973

open Finset TauCeti SteinerTriple PaperLib.SteinerTriple

section NineVertexTwoCoreEmbeddings

private lemma isIso_embeds {r : ℕ} {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (hiso : F.IsIso H) :
    F.Embeds H := by
  rcases UniformHypergraph.isIso_iff.mp hiso with ⟨φ⟩
  exact φ.isInducedEmbed.isEmbed.embeds

private lemma embeds_trans {r : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} {H : UniformHypergraph r W}
    (h₁ : F.Embeds G) (h₂ : G.Embeds H) : F.Embeds H := by
  rcases UniformHypergraph.embeds_iff.mp h₁ with ⟨f, hf⟩
  rcases UniformHypergraph.embeds_iff.mp h₂ with ⟨g, hg⟩
  exact (hg.comp hf).embeds

private lemma isLinear_of_embeds {r : ℕ} {U W : Type*} [DecidableEq W]
    {F : UniformHypergraph r U} {H : UniformHypergraph r W}
    (hH : H.IsLinear) (hemb : F.Embeds H) : F.IsLinear := by
  rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
  rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hf_inj, hf_hom⟩
  rw [UniformHypergraph.isLinear_iff_forall_ne_not_mem_both]
  intro e₁ he₁ e₂ he₂ hne u v huv ⟨hu₁, hv₁, hu₂, hv₂⟩
  have hne' : e₁.image f ≠ e₂.image f := fun hEq ↦ hne (Finset.ext fun x ↦ by
    simpa [hf_inj.eq_iff] using Finset.ext_iff.mp hEq (f x))
  exact UniformHypergraph.isLinear_iff_forall_ne_not_mem_both.mp hH
    (hf_hom.image_mem he₁) (hf_hom.image_mem he₂) hne' (hf_inj.ne huv)
    ⟨mem_image_of_mem f hu₁, mem_image_of_mem f hv₁,
     mem_image_of_mem f hu₂, mem_image_of_mem f hv₂⟩

/-- Any `6`-edge linear `3`-uniform hypergraph `F` on `9` vertices with `2 ≤ F.minDegree` embeds
either `gridHypergraph 3` or `prismHypergraph`. -/
theorem gridHypergraph_three_or_prism_embeds_of_card_edges_eq_six
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {F : UniformHypergraph 3 V} (hV : Fintype.card V = 9) (hlin : F.IsLinear)
    (hmin : 2 ≤ F.minDegree) (hcard : #F.edges = 6) :
    (UniformHypergraph.gridHypergraph 3).Embeds F ∨
      UniformHypergraph.prismHypergraph.Embeds F := by
  rcases UniformHypergraph.exists_iso_gridHypergraph_three_or_prismHypergraph_of_minDegree
      hV hlin hmin hcard with h | h
  · exact Or.inl (isIso_embeds h)
  · exact Or.inr (isIso_embeds h)

/-- Trichotomy for any linear `3`-uniform `2`-core `F` on `9` vertices: `F` embeds
`gridHypergraph 3`, embeds `prismHypergraph`, or has at least `7` hyperedges. -/
theorem gridHypergraph_three_or_prism_embeds_or_seven_le_card_edges
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {F : UniformHypergraph 3 V} (hV : Fintype.card V = 9) (hlin : F.IsLinear)
    (hmin : 2 ≤ F.minDegree) :
    (UniformHypergraph.gridHypergraph 3).Embeds F ∨
      UniformHypergraph.prismHypergraph.Embeds F ∨ 7 ≤ #F.edges := by
  have h6 : 6 ≤ #F.edges :=
    UniformHypergraph.six_le_card_edges_of_two_le_minDegree hV.ge hmin
  rcases Nat.eq_or_lt_of_le h6 with heq | hlt
  · rcases gridHypergraph_three_or_prism_embeds_of_card_edges_eq_six
      hV hlin hmin heq.symm with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr hlt)

/-- Sharpness of the `6`-edge hypothesis: `sevenEdgeLinearTwoCore` is a `7`-edge linear
`3`-uniform hypergraph on `Fin 9` with `2 ≤ minDegree` into which neither `gridHypergraph 3` nor
`prismHypergraph` embeds. -/
theorem exists_nine_vertex_linear_two_core_not_embeds_grid_or_prism :
    ∃ F : UniformHypergraph 3 (Fin 9),
      F.IsLinear ∧ 2 ≤ F.minDegree ∧ #F.edges = 7 ∧
        ¬ (UniformHypergraph.gridHypergraph 3).Embeds F ∧
        ¬ UniformHypergraph.prismHypergraph.Embeds F :=
  ⟨UniformHypergraph.sevenEdgeLinearTwoCore,
    UniformHypergraph.isLinear_sevenEdgeLinearTwoCore,
    UniformHypergraph.two_le_minDegree_sevenEdgeLinearTwoCore,
    UniformHypergraph.card_edges_sevenEdgeLinearTwoCore,
    UniformHypergraph.not_embeds_gridHypergraph_three_sevenEdgeLinearTwoCore,
    UniformHypergraph.not_embeds_prismHypergraph_sevenEdgeLinearTwoCore⟩

end NineVertexTwoCoreEmbeddings

section NineVertexTwoCoreBridges

/-- A Steiner triple design `blocks` contains a nine-vertex `2`-core iff some linear `3`-uniform
hypergraph `F` on `Fin 9` with `2 ≤ F.minDegree` and `6 ≤ #F.edges` embeds into
`toUniformHypergraph blocks`. -/
theorem hasNineVertexTwoCore_iff_exists_embeds_six_edges {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) [IsSteinerTriple blocks] :
    HasNineVertexTwoCore blocks ↔
      ∃ F : UniformHypergraph 3 (Fin 9),
        F.IsLinear ∧ 2 ≤ F.minDegree ∧ 6 ≤ #F.edges ∧
          F.Embeds (toUniformHypergraph blocks) := by
  rw [hasNineVertexTwoCore_iff_exists_embeds]
  constructor
  · rintro ⟨F, hmin, hemb⟩
    refine ⟨F, isLinear_of_embeds (isLinear_toUniformHypergraph blocks) hemb, hmin, ?_, hemb⟩
    exact UniformHypergraph.six_le_card_edges_of_two_le_minDegree (by simp) hmin
  · rintro ⟨F, _, hmin, _, hemb⟩
    exact ⟨F, hmin, hemb⟩

/-- Any Steiner triple design embedding `gridHypergraph 3` contains a nine-vertex `2`-core. -/
theorem hasNineVertexTwoCore_of_gridHypergraph_three_embeds {V : Type*} [DecidableEq V]
    {blocks : Finset (Finset V)} [IsSteinerTriple blocks]
    (hemb : (UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph blocks)) :
    HasNineVertexTwoCore blocks := by
  let e : Fin 3 × Fin 3 ≃ Fin 9 :=
    Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin 3 × Fin 3) = 9)
  let F := (UniformHypergraph.gridHypergraph 3).mapEquiv e
  let φ := UniformHypergraph.isoMapEquiv e (UniformHypergraph.gridHypergraph 3)
  have hmin : 2 ≤ F.minDegree := by
    rw [φ.symm.minDegree_eq, UniformHypergraph.minDegree_gridHypergraph (by decide)]
  have hemb' : F.Embeds (toUniformHypergraph blocks) := φ.symm.embeds_iff.mpr hemb
  exact (hasNineVertexTwoCore_iff_exists_embeds blocks).mpr ⟨F, hmin, hemb'⟩

/-- Any Steiner triple design embedding `prismHypergraph` contains a nine-vertex `2`-core. -/
theorem hasNineVertexTwoCore_of_prismHypergraph_embeds {V : Type*} [DecidableEq V]
    {blocks : Finset (Finset V)} [IsSteinerTriple blocks]
    (hemb : UniformHypergraph.prismHypergraph.Embeds (toUniformHypergraph blocks)) :
    HasNineVertexTwoCore blocks :=
  (hasNineVertexTwoCore_iff_exists_embeds blocks).mpr
    ⟨UniformHypergraph.prismHypergraph, UniformHypergraph.minDegree_prismHypergraph.ge, hemb⟩

/-- If every sufficiently large Steiner triple design embeds `gridHypergraph 3`, then
`NineVertexTwoCoreConjecture` holds. -/
theorem nineVertexTwoCoreConjecture_of_forall_large_embeds_grid.{u}
    (hgrid : ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (blocks : Finset (Finset V)) [IsSteinerTriple blocks],
        n₀ ≤ Fintype.card V →
          (UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph blocks)) :
    NineVertexTwoCoreConjecture := by
  rcases hgrid with ⟨n₀, hgrid⟩
  refine nineVertexTwoCoreConjecture_iff_forall_fintype.{u}.mpr ⟨n₀, ?_⟩
  intro V _ blocks _ hn₀
  classical
  exact hasNineVertexTwoCore_of_gridHypergraph_three_embeds (hgrid V blocks hn₀)

/-- Assuming `NineVertexTwoCoreConjecture`, every sufficiently large Steiner triple design
embeds a linear `3`-uniform hypergraph `F` on `Fin 9` with `2 ≤ F.minDegree` and
`6 ≤ #F.edges`. -/
theorem gridcore_conjecture_implies_six_edges_on_nine_vertices.{u}
    (hconj : NineVertexTwoCoreConjecture) :
    ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (blocks : Finset (Finset V))
      [IsSteinerTriple blocks], n₀ ≤ Fintype.card V →
        ∃ F : UniformHypergraph 3 (Fin 9),
          F.IsLinear ∧ 2 ≤ F.minDegree ∧ 6 ≤ #F.edges ∧
            F.Embeds (toUniformHypergraph blocks) := by
  obtain ⟨n₀, h⟩ := hconj.exists_embeds_of_large.{u}
  refine ⟨n₀, fun V _ _ blocks _ hn₀ ↦ ?_⟩
  exact (hasNineVertexTwoCore_iff_exists_embeds_six_edges blocks).mp
    ((hasNineVertexTwoCore_iff_exists_embeds blocks).mpr (h V blocks hn₀))

/-- Any Steiner triple design embedding a `6`-edge `3`-uniform `2`-core on `Fin 9` embeds either
`gridHypergraph 3` or `prismHypergraph`. -/
theorem grid_or_prism_embeds_of_embeds_six_edge_two_core {V : Type*} [DecidableEq V]
    {blocks : Finset (Finset V)} [IsSteinerTriple blocks]
    {F : UniformHypergraph 3 (Fin 9)}
    (hmin : 2 ≤ F.minDegree) (hcard : #F.edges = 6)
    (hemb : F.Embeds (toUniformHypergraph blocks)) :
    (UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph blocks) ∨
      UniformHypergraph.prismHypergraph.Embeds (toUniformHypergraph blocks) := by
  have hlin : F.IsLinear := isLinear_of_embeds (isLinear_toUniformHypergraph blocks) hemb
  rcases gridHypergraph_three_or_prism_embeds_of_card_edges_eq_six
      (by simp : Fintype.card (Fin 9) = 9) hlin hmin hcard with h | h
  · exact Or.inl (embeds_trans h hemb)
  · exact Or.inr (embeds_trans h hemb)

/-- Conditional trichotomy under `NineVertexTwoCoreConjecture`: every sufficiently large Steiner
triple design either embeds `gridHypergraph 3`, embeds `prismHypergraph`, or embeds a linear
`3`-uniform `2`-core on `Fin 9` with at least `7` hyperedges. -/
theorem gridcore_conjecture_implies_grid_or_prism_or_seven_edges.{u}
    (hconj : NineVertexTwoCoreConjecture) :
    ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (blocks : Finset (Finset V))
      [IsSteinerTriple blocks], n₀ ≤ Fintype.card V →
        (UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph blocks) ∨
        UniformHypergraph.prismHypergraph.Embeds (toUniformHypergraph blocks) ∨
        ∃ F : UniformHypergraph 3 (Fin 9),
          F.IsLinear ∧ 2 ≤ F.minDegree ∧ 7 ≤ #F.edges ∧
            F.Embeds (toUniformHypergraph blocks) := by
  obtain ⟨n₀, h⟩ := gridcore_conjecture_implies_six_edges_on_nine_vertices.{u} hconj
  refine ⟨n₀, fun V _ _ blocks _ hn₀ ↦ ?_⟩
  rcases h V blocks hn₀ with ⟨F, hlin, hmin, _, hemb⟩
  rcases gridHypergraph_three_or_prism_embeds_or_seven_le_card_edges
      (by simp : Fintype.card (Fin 9) = 9) hlin hmin with hgrid | hprism | h7
  · exact Or.inl (embeds_trans hgrid hemb)
  · exact Or.inr (Or.inl (embeds_trans hprism hemb))
  · exact Or.inr (Or.inr ⟨F, hlin, hmin, h7, hemb⟩)

/-- Assuming `NineVertexTwoCoreConjecture`, every sufficiently large Steiner triple design whose
nine-vertex `2`-cores have at most `6` edges embeds either `gridHypergraph 3` or
`prismHypergraph`. -/
theorem gridcore_conjecture_implies_grid_or_prism_of_minimal_two_core.{u}
    (hconj : NineVertexTwoCoreConjecture) :
    ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (blocks : Finset (Finset V))
      [IsSteinerTriple blocks], n₀ ≤ Fintype.card V →
        (∀ F : UniformHypergraph 3 (Fin 9),
          2 ≤ F.minDegree → F.Embeds (toUniformHypergraph blocks) → #F.edges ≤ 6) →
        (UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph blocks) ∨
          UniformHypergraph.prismHypergraph.Embeds (toUniformHypergraph blocks) := by
  obtain ⟨n₀, h⟩ := gridcore_conjecture_implies_six_edges_on_nine_vertices.{u} hconj
  refine ⟨n₀, fun V _ _ blocks _ hn₀ hle6 ↦ ?_⟩
  rcases h V blocks hn₀ with ⟨F, _, hmin, h6, hemb⟩
  exact grid_or_prism_embeds_of_embeds_six_edge_two_core hmin
    (le_antisymm (hle6 F hmin hemb) h6) hemb

/-- Compatibility alias for `FurediRuszinkoGridFreeSteinerSystemConjectureAt`. -/
abbrev FurediRuszinkoGridFreeSTSConjectureAt := FurediRuszinkoGridFreeSteinerSystemConjectureAt

/-- If the `r = 3` case of the Füredi–Ruszinkó conjecture fails, then every sufficiently large
Steiner triple system embeds `gridHypergraph 3`, hence `NineVertexTwoCoreConjecture` holds. -/
theorem not_furediRuszinko_at_three_implies_nineVertexTwoCoreConjecture
    (hnot : ¬ FurediRuszinkoGridFreeSTSConjectureAt 3) : NineVertexTwoCoreConjecture :=
  not_furediRuszinkoGridFreeSTS_implies_nineVertexTwoCore
    (mt furediRuszinkoGridFreeSteinerSystemConjectureAt_three_iff.mpr hnot)

/-- The Solymosi–Solymosi dense linear nine-vertex `2`-core conjecture implies Solymosi's
nine-vertex `2`-core conjecture for Steiner triple systems. -/
theorem denseLinearNineVertexTwoCoreConjecture_implies_nineVertexTwoCoreConjecture
    (hconj : DenseLinearNineVertexTwoCoreConjecture) : NineVertexTwoCoreConjecture := by
  obtain ⟨n₀, hn₀⟩ := denseLinearNineVertexTwoCoreConjecture_iff.mp hconj
    (show (0 : ℝ) < 1 / 7 by norm_num)
  refine nineVertexTwoCoreConjecture_iff.mpr ⟨max n₀ 7 + 1, ?_⟩
  intro V _ blocks hS hnV
  set n : ℕ := Fintype.card V
  have hn_gt : n₀ < n := by omega
  have hn7 : 7 ≤ n := by omega
  let e : V ≃ Fin n := Fintype.equivFin V
  let blocks' : Finset (Finset (Fin n)) := SteinerTriple.map e blocks
  let H : UniformHypergraph 3 (Fin n) := toUniformHypergraph blocks'
  have hblocks_eq : 3 * #H.edges = n * (n - 1) / 2 := by
    have h3 := three_mul_card_blocks blocks'
    rw [Fintype.card_fin, Nat.choose_two_right] at h3
    simpa [H] using h3
  have h6_eq : 6 * #H.edges = n * (n - 1) := by
    have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
    have hmul := Nat.two_mul_div_two_of_even heven
    omega
  have hnat_bound : n ^ 2 ≤ 7 * #H.edges := by
    have h7_le : 6 * n ^ 2 ≤ 7 * (n * (n - 1)) := by
      calc
        6 * n ^ 2 = n * (6 * n) := by ring
        _ ≤ n * (7 * (n - 1)) := Nat.mul_le_mul_left n (by omega)
        _ = 7 * (n * (n - 1)) := by ring
    omega
  have hdens : (1 / 7 : ℝ) * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) := by
    have hreal : (n : ℝ) ^ 2 ≤ 7 * (#H.edges : ℝ) := by exact_mod_cast hnat_bound
    nlinarith
  obtain ⟨F, hmin, hemb⟩ := hn₀ hn_gt H (isLinear_toUniformHypergraph blocks') hdens
  have hcore' : HasNineVertexTwoCore blocks' :=
    (hasNineVertexTwoCore_iff_exists_embeds blocks').mpr ⟨F, hmin, hemb⟩
  exact (Iso.ofMap e blocks).hasNineVertexTwoCore_iff.mpr hcore'

/-- The Solymosi–Solymosi dense linear nine-vertex `2`-core conjecture implies the linear
`(6, 3)` Brown–Erdős–Sós conjecture. -/
theorem denseLinearNineVertexTwoCoreConjecture_implies_linearBrownErdosSos_at_six
    (hconj : DenseLinearNineVertexTwoCoreConjecture) :
    UniformHypergraph.LinearBrownErdosSosConjectureAt 6 := by
  rw [UniformHypergraph.linearBrownErdosSosConjectureAt_def]
  intro c hc
  obtain ⟨n₀, hn₀⟩ := denseLinearNineVertexTwoCoreConjecture_iff.mp hconj hc
  refine ⟨n₀, fun {n} hn H hlin hdens ↦ ?_⟩
  obtain ⟨F, hmin, hemb⟩ := hn₀ hn H hlin hdens
  rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
  rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let S : Finset (Fin n) := univ.image f
  have hScard : #S = 6 + 3 := by
    rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
  have himg_inj : Function.Injective (Finset.image f) := fun e₁ e₂ hEq ↦
    Finset.ext fun x ↦ by simpa [hfinj.eq_iff] using Finset.ext_iff.mp hEq (f x)
  have himg_sub : F.edges.image (Finset.image f) ⊆ (H.induce S).edges := by
    intro B hB
    rcases mem_image.mp hB with ⟨e, he, rfl⟩
    rw [UniformHypergraph.mem_induce_edges_iff]
    refine ⟨hfhom.image_mem he, ?_⟩
    intro v hv
    rcases mem_image.mp hv with ⟨x, _, rfl⟩
    exact mem_image_of_mem f (mem_univ x)
  have h6F : 6 ≤ #F.edges :=
    UniformHypergraph.six_le_card_edges_of_two_le_minDegree (by simp) hmin
  have hcard_le : #F.edges ≤ #(H.induce S).edges := by
    rw [← card_image_of_injective F.edges himg_inj]
    exact card_le_card himg_sub
  exact ⟨S, hScard, h6F.trans hcard_le⟩

/-- The Solymosi–Solymosi dense linear nine-vertex `2`-core conjecture implies the full
`(6, 3)` Brown–Erdős–Sós conjecture. -/
theorem denseLinearNineVertexTwoCoreConjecture_implies_brownErdosSos_at_six
    (hconj : DenseLinearNineVertexTwoCoreConjecture) :
    UniformHypergraph.BrownErdosSosConjectureAt 6 :=
  UniformHypergraph.brownErdosSosConjectureAt_iff_linear.mpr
    (denseLinearNineVertexTwoCoreConjecture_implies_linearBrownErdosSos_at_six hconj)

private lemma six_le_card_of_isLinear_two_le_minDegree
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {F : UniformHypergraph 3 V} (hlin : F.IsLinear) (hmin : 2 ≤ F.minDegree) :
    6 ≤ Fintype.card V := by
  let v₀ : V := Classical.arbitrary V
  have hv₀ : 1 < #(F.incEdges v₀) := by
    have hle := F.minDegree_le_degree v₀
    rw [UniformHypergraph.degree_def] at hle
    omega
  rcases one_lt_card_iff.mp hv₀ with ⟨e₁, e₂, he₁, he₂, hne₁₂⟩
  rcases UniformHypergraph.mem_incEdges_iff.mp he₁ with ⟨he₁F, hv₀₁⟩
  rcases UniformHypergraph.mem_incEdges_iff.mp he₂ with ⟨he₂F, hv₀₂⟩
  have he₁_card : #e₁ = 3 := F.edge_card e₁ he₁F
  have he₂_card : #e₂ = 3 := F.edge_card e₂ he₂F
  have hinter₁₂ : #(e₁ ∩ e₂) ≤ 1 :=
    UniformHypergraph.isLinear_iff_card_inter_le_one.mp hlin he₁F he₂F hne₁₂
  have hv₀_inter : v₀ ∈ e₁ ∩ e₂ := mem_inter.mpr ⟨hv₀₁, hv₀₂⟩
  have hinter₁₂_eq : e₁ ∩ e₂ = {v₀} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hv₀_inter, fun x hx ↦ ?_⟩
    by_contra hne
    have h2 : 1 < #(e₁ ∩ e₂) :=
      one_lt_card_iff.mpr ⟨x, v₀, hx, hv₀_inter, hne⟩
    omega
  have hunion_card : #(e₁ ∪ e₂) = 5 := by
    have h := card_union_add_card_inter e₁ e₂
    rw [he₁_card, he₂_card, hinter₁₂_eq, card_singleton] at h
    omega
  have hfive : 5 ≤ Fintype.card V := by
    calc 5 = #(e₁ ∪ e₂) := hunion_card.symm
      _ ≤ Fintype.card V := card_le_univ (e₁ ∪ e₂)
  by_contra hlt
  have hfive_eq : Fintype.card V = 5 := by omega
  have huniv : e₁ ∪ e₂ = univ :=
    eq_univ_of_card (e₁ ∪ e₂) (by rw [hunion_card, hfive_eq])
  have hv₁_ex : ∃ v₁ ∈ e₁, v₁ ≠ v₀ := by
    have hpos : 0 < #(e₁.erase v₀) := by
      rw [card_erase_of_mem hv₀₁, he₁_card]
      decide
    rcases card_pos.mp hpos with ⟨v₁, hv₁⟩
    rw [mem_erase] at hv₁
    exact ⟨v₁, hv₁.2, hv₁.1⟩
  rcases hv₁_ex with ⟨v₁, hv₁₁, hv₁₀⟩
  have hv₁_not_e₂ : v₁ ∉ e₂ := by
    intro hv₁₂
    have hmem : v₁ ∈ e₁ ∩ e₂ := mem_inter.mpr ⟨hv₁₁, hv₁₂⟩
    rw [hinter₁₂_eq, mem_singleton] at hmem
    exact hv₁₀ hmem
  have hv₁_deg : 1 < #(F.incEdges v₁) := by
    have hle := F.minDegree_le_degree v₁
    rw [UniformHypergraph.degree_def] at hle
    omega
  rcases one_lt_card_iff.mp hv₁_deg with ⟨e₃, e₄, he₃, he₄, hne₃₄⟩
  have he₃_ne_e₁_or : ∃ e ∈ F.incEdges v₁, e ≠ e₁ := by
    by_cases h : e₃ = e₁
    · exact ⟨e₄, he₄, fun hEq ↦ hne₃₄ (h.trans hEq.symm)⟩
    · exact ⟨e₃, he₃, h⟩
  rcases he₃_ne_e₁_or with ⟨e, heF_inc, hne₁⟩
  rcases UniformHypergraph.mem_incEdges_iff.mp heF_inc with ⟨heF, hv₁e⟩
  have hne₂ : e ≠ e₂ := fun hEq ↦ hv₁_not_e₂ (hEq ▸ hv₁e)
  have he_sub : e ⊆ (e ∩ e₁) ∪ (e ∩ e₂) := by
    intro x hx
    have hx_univ : x ∈ e₁ ∪ e₂ := huniv ▸ mem_univ x
    rcases mem_union.mp hx_univ with hx₁ | hx₂
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, hx₁⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, hx₂⟩)
  have hcard_e : #e = 3 := F.edge_card e heF
  have hinter₁ : #(e ∩ e₁) ≤ 1 :=
    UniformHypergraph.isLinear_iff_card_inter_le_one.mp hlin heF he₁F hne₁
  have hinter₂ : #(e ∩ e₂) ≤ 1 :=
    UniformHypergraph.isLinear_iff_card_inter_le_one.mp hlin heF he₂F hne₂
  have hle2 : #e ≤ #(e ∩ e₁) + #(e ∩ e₂) :=
    (card_le_card he_sub).trans (card_union_le _ _)
  omega

/-- The Solymosi–Solymosi dense linear small-core conjecture on at most `9` vertices implies that
every sufficiently dense linear `3`-uniform hypergraph embeds a linear `3`-uniform `2`-core on
`6 ≤ m ≤ 9` vertices satisfying the edge-count and `9`-vertex structural dichotomy. -/
theorem denseLinearAtMostNineVertexTwoCoreConjecture_implies_small_core_dichotomy
    (hconj : DenseLinearAtMostNineVertexTwoCoreConjecture) :
    ∀ {c : ℝ}, 0 < c → ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ < n →
      ∀ H : UniformHypergraph 3 (Fin n), H.IsLinear →
        c * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
        ∃ m : ℕ, ∃ _ : NeZero m, 6 ≤ m ∧ m ≤ 9 ∧
          ∃ F : UniformHypergraph 3 (Fin m),
            F.IsLinear ∧ 2 ≤ F.minDegree ∧ 4 ≤ #F.edges ∧
              (m = 7 → 5 ≤ #F.edges) ∧
              (8 ≤ m → 6 ≤ #F.edges) ∧
              (m = 9 → (UniformHypergraph.gridHypergraph 3).Embeds F ∨
                UniformHypergraph.prismHypergraph.Embeds F ∨ 7 ≤ #F.edges) ∧
              F.Embeds H := by
  intro c hc
  obtain ⟨n₀, hn₀⟩ := denseLinearAtMostNineVertexTwoCoreConjecture_iff.mp hconj hc
  refine ⟨n₀, fun {n} hn H hlinH hdens ↦ ?_⟩
  obtain ⟨m, hm_nz, hm9, F, hmin, hemb⟩ := hn₀ hn H hlinH hdens
  have hlinF : F.IsLinear := isLinear_of_embeds hlinH hemb
  have hm6 : 6 ≤ m := by
    simpa using six_le_card_of_isLinear_two_le_minDegree hlinF hmin
  have h4 : 4 ≤ #F.edges := by
    have hmul : 6 * 2 ≤ 3 * #F.edges :=
      (Nat.mul_le_mul hm6 hmin).trans <| by
        simpa [Fintype.card_fin] using F.card_mul_minDegree_le
    omega
  have hceil := ceil_div_le_card_edges_of_le_minDegree (by decide : 1 ≤ 3) hmin
  rw [Fintype.card_fin] at hceil
  have h7 : m = 7 → 5 ≤ #F.edges := fun hm7 ↦ by subst hm7; omega
  have h8 : 8 ≤ m → 6 ≤ #F.edges := fun hm8 ↦ by omega
  have h9 : m = 9 → (UniformHypergraph.gridHypergraph 3).Embeds F ∨
      UniformHypergraph.prismHypergraph.Embeds F ∨ 7 ≤ #F.edges := fun hm9' ↦
    gridHypergraph_three_or_prism_embeds_or_seven_le_card_edges
      (by simp [hm9']) hlinF hmin
  exact ⟨m, hm_nz, hm6, hm9, F, hlinF, hmin, h4, h7, h8, h9, hemb⟩

end NineVertexTwoCoreBridges

section Witnesses

/-- Unconditional positive witness at order `9`: `gridHypergraph 3` embeds into the Bose Steiner
triple design `boseBlocks 1`. -/
theorem gridHypergraph_three_embeds_boseBlocks_one :
    (UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph (boseBlocks 1)) := by
  let f : Fin 3 × Fin 3 → ZMod (2 * 1 + 1) × Fin 3 := fun p ↦
    ((p.1.val : ZMod (2 * 1 + 1)), if p.1 = 2 then p.2 + 1 else p.2)
  have hf_inj : Function.Injective f := by
    intro p q hpq
    rcases p with ⟨i₁, j₁⟩
    rcases q with ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      first | rfl | exact absurd hpq (by decide)
  refine UniformHypergraph.embeds_iff.mpr
    ⟨f, UniformHypergraph.isEmbed_iff.mpr ⟨hf_inj, ?_⟩⟩
  rw [UniformHypergraph.isHom_iff]
  intro e he
  rw [edges_toUniformHypergraph, mem_boseBlocks_iff]
  rcases UniformHypergraph.mem_edges_gridHypergraph_iff.mp he with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · left
    refine ⟨(i.val : ZMod (2 * 1 + 1)), ?_⟩
    ext ⟨x, y⟩
    simp only [mem_image, UniformHypergraph.mem_rowEdge_iff, mem_boseVerticalBlock_iff,
      Prod.exists]
    constructor
    · rintro ⟨a, b, rfl, hfp⟩
      simp only [f, Prod.mk.injEq] at hfp
      exact hfp.1.symm
    · intro hxy
      rcases hxy with rfl
      refine ⟨i, if i = 2 then y - 1 else y, rfl, ?_⟩
      by_cases hi : i = 2
      · simp [f, hi]
      · simp [f, hi]
  · right
    refine ⟨0, 1, j, by decide, ?_⟩
    have hmid : boseMidpoint 1 0 1 = 2 := by
      rw [boseMidpoint_def]
      decide
    ext p
    simp only [mem_image, UniformHypergraph.mem_colEdge_iff, mem_boseSlantBlock_iff,
      hmid, Prod.exists]
    constructor
    · rintro ⟨a, b, rfl, rfl⟩
      fin_cases a <;> simp [f]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, j, rfl, by simp [f]⟩
      · exact ⟨1, j, rfl, by simp [f]⟩
      · exact ⟨2, j, rfl, by simp [f]⟩

/-- No Steiner triple design on `9` vertices embeds `prismHypergraph`: Playfair-style counting at
order `9` forbids a block disjoint from two intersecting blocks. -/
theorem not_prismHypergraph_embeds_of_card_eq_nine {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Finset (Finset V)) [hS : IsSteinerTriple blocks] (hcard : Fintype.card V = 9) :
    ¬ UniformHypergraph.prismHypergraph.Embeds (toUniformHypergraph blocks) := by
  intro hemb
  rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
  rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have he0_mem : ({0, 1, 2} : Finset (Fin 9)) ∈ UniformHypergraph.prismHypergraph.edges := by
    rw [UniformHypergraph.edges_prismHypergraph]; decide
  have he1_mem : ({6, 7, 8} : Finset (Fin 9)) ∈ UniformHypergraph.prismHypergraph.edges := by
    rw [UniformHypergraph.edges_prismHypergraph]; decide
  have he2_mem : ({3, 4, 7} : Finset (Fin 9)) ∈ UniformHypergraph.prismHypergraph.edges := by
    rw [UniformHypergraph.edges_prismHypergraph]; decide
  have hB0 : ({0, 1, 2} : Finset (Fin 9)).image f ∈ blocks := by
    simpa [edges_toUniformHypergraph] using hfhom.image_mem he0_mem
  have hB1 : ({6, 7, 8} : Finset (Fin 9)).image f ∈ blocks := by
    simpa [edges_toUniformHypergraph] using hfhom.image_mem he1_mem
  have hB2 : ({3, 4, 7} : Finset (Fin 9)).image f ∈ blocks := by
    simpa [edges_toUniformHypergraph] using hfhom.image_mem he2_mem
  let B0 := ({0, 1, 2} : Finset (Fin 9)).image f
  let B1 := ({6, 7, 8} : Finset (Fin 9)).image f
  let B2 := ({3, 4, 7} : Finset (Fin 9)).image f
  have hx_B1 : f 7 ∈ B1 := mem_image_of_mem f (by decide)
  have hx_B2 : f 7 ∈ B2 := mem_image_of_mem f (by decide)
  have hx_not_B0 : f 7 ∉ B0 := by
    intro hmem
    rcases mem_image.mp hmem with ⟨i, hi, hi7⟩
    have : i = 7 := hfinj hi7
    subst this
    exact (by decide : (7 : Fin 9) ∉ ({0, 1, 2} : Finset (Fin 9))) hi
  have hB1_disj : Disjoint B0 B1 := by
    refine disjoint_left.mpr fun v hv0 hv1 ↦ ?_
    rcases mem_image.mp hv0 with ⟨a, ha, rfl⟩
    rcases mem_image.mp hv1 with ⟨b, hb, hba⟩
    have hab : a = b := hfinj hba.symm
    subst hab
    have hdisj : ∀ x : Fin 9, ¬ (x ∈ ({0, 1, 2} : Finset (Fin 9)) ∧
        x ∈ ({6, 7, 8} : Finset (Fin 9))) := by decide
    exact hdisj a ⟨ha, hb⟩
  have hB2_disj : Disjoint B0 B2 := by
    refine disjoint_left.mpr fun v hv0 hv2 ↦ ?_
    rcases mem_image.mp hv0 with ⟨a, ha, rfl⟩
    rcases mem_image.mp hv2 with ⟨b, hb, hba⟩
    have hab : a = b := hfinj hba.symm
    subst hab
    have hdisj : ∀ x : Fin 9, ¬ (x ∈ ({0, 1, 2} : Finset (Fin 9)) ∧
        x ∈ ({3, 4, 7} : Finset (Fin 9))) := by decide
    exact hdisj a ⟨ha, hb⟩
  have hB1_ne_B2 : B1 ≠ B2 := by
    intro hEq
    have h6 : f 6 ∈ B2 := hEq ▸ mem_image_of_mem f (by decide)
    rcases mem_image.mp h6 with ⟨b, hb, hfb⟩
    have h6b : 6 = b := hfinj hfb.symm
    subst h6b
    exact (by decide : (6 : Fin 9) ∉ ({3, 4, 7} : Finset (Fin 9))) hb
  have hdeg4 : #(blocksContaining blocks (f 7)) = 4 := by
    have hmul := two_mul_card_blocksContaining blocks (f 7)
    rw [hcard] at hmul
    omega
  have hex_meet : ∀ v ∈ B0, ∃ B ∈ blocksContaining blocks (f 7), v ∈ B := by
    intro v hv
    have hvne : f 7 ≠ v := fun hEq ↦ hx_not_B0 (hEq ▸ hv)
    refine ⟨blockOfPair blocks hvne, mem_blocksContaining.mpr
      ⟨blockOfPair_mem blocks hvne, fst_mem_blockOfPair blocks hvne⟩,
      snd_mem_blockOfPair blocks hvne⟩
  choose g hg_inc hg_mem using fun v (hv : v ∈ B0) ↦ hex_meet v hv
  let S : Finset (Finset V) := B0.attach.image fun v ↦ g v.1 v.2
  have hS_sub : S ⊆ blocksContaining blocks (f 7) := by
    intro B hB
    rcases mem_image.mp hB with ⟨⟨v, hv⟩, _, rfl⟩
    exact hg_inc v hv
  have hg_inj : Function.Injective fun v : {v : V // v ∈ B0} ↦ g v.1 v.2 := by
    intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hEq
    by_contra hne
    have hvne : v₁ ≠ v₂ := fun h ↦ hne (Subtype.ext h)
    have hBg1 : g v₁ hv₁ ∈ blocks := (mem_blocksContaining.mp (hg_inc v₁ hv₁)).1
    have hg_eq : g v₁ hv₁ = g v₂ hv₂ := hEq
    have hB_eq : g v₁ hv₁ = B0 := eq_of_mem_of_mem hBg1 hB0 hvne (hg_mem v₁ hv₁)
      (hg_eq ▸ hg_mem v₂ hv₂) hv₁ hv₂
    exact hx_not_B0 (hB_eq ▸ (mem_blocksContaining.mp (hg_inc v₁ hv₁)).2)
  have hS_card : #S = 3 := by
    rw [card_image_of_injective _ hg_inj, card_attach]
    exact hS.card_eq_three B0 hB0
  have hB1_not_S : B1 ∉ S := by
    intro hmem
    rcases mem_image.mp hmem with ⟨⟨v, hv⟩, _, hEq⟩
    exact disjoint_left.mp hB1_disj hv (hEq ▸ hg_mem v hv)
  have hB2_not_S : B2 ∉ S := by
    intro hmem
    rcases mem_image.mp hmem with ⟨⟨v, hv⟩, _, hEq⟩
    exact disjoint_left.mp hB2_disj hv (hEq ▸ hg_mem v hv)
  have hsub5 : insert B1 (insert B2 S) ⊆ blocksContaining blocks (f 7) :=
    insert_subset_iff.mpr ⟨mem_blocksContaining.mpr ⟨hB1, hx_B1⟩,
      insert_subset_iff.mpr ⟨mem_blocksContaining.mpr ⟨hB2, hx_B2⟩, hS_sub⟩⟩
  have hcard5 : #(insert B1 (insert B2 S)) = 5 := by
    rw [card_insert_of_notMem (by simp [hB1_ne_B2, hB1_not_S]),
      card_insert_of_notMem hB2_not_S, hS_card]
  have hle := (card_le_card hsub5).trans_eq hdeg4
  omega

/-- Negative order-`9` witness: `prismHypergraph` does not embed into `boseBlocks 1`. -/
theorem not_prismHypergraph_embeds_boseBlocks_one :
    ¬ UniformHypergraph.prismHypergraph.Embeds (toUniformHypergraph (boseBlocks 1)) :=
  not_prismHypergraph_embeds_of_card_eq_nine (boseBlocks 1)
    (by rw [Fintype.card_prod, ZMod.card, Fintype.card_fin])

/-- Negative witness on the `7`-point Fano plane: `gridHypergraph 3` does not embed into
`fanoBlocks`. -/
theorem not_gridHypergraph_three_embeds_fanoBlocks :
    ¬ (UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph fanoBlocks) := by
  intro hemb
  have hle := hemb.card_le
  simp at hle

/-- Negative witness on the `7`-point Fano plane: `prismHypergraph` does not embed into
`fanoBlocks`. -/
theorem not_prismHypergraph_embeds_fanoBlocks :
    ¬ UniformHypergraph.prismHypergraph.Embeds (toUniformHypergraph fanoBlocks) := by
  intro hemb
  have hle := hemb.card_le
  simp at hle

end Witnesses

end Papers.arxiv_2504_16973
