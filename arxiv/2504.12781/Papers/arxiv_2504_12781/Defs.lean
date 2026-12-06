module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Li, Xinyi Chen, Hao Liu, "Hexagonal and
   k-hexagonal graph's normalized Laplacian spectrum and applications", arXiv:2504.12781,
   https://arxiv.org/abs/2504.12781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hexagonal and $k$-Hexagonal Graph Constructions

Foundational definitions and structural properties (under standard Lean axioms) for the
one-step $k$-hexagonal graph $H^k(G)$, the hexagonal graph $H(G) = H^1(G)$, and the $n$-th
iterated $k$-hexagonal graph $H^k_n(G)$ of a simple graph $G$:

1. **Canonical edge orientation**: `edgeEndpoints`, `edgeSrc`, `edgeTgt`, and `edgeOfAdj`
   canonically orient each undirected edge `e : G.edgeSet` via `Quot.out` without requiring an
   order on the vertex type, together with the incident-edge bijection `srcOrTgtEdgeEquivNeighbor`.
2. **One-step $k$-hexagonal graph $H^k(G)$**: `HexVert G k`, `hexGraph G k`, and
   `hexagonalGraph G := hexGraph G 1`, obtained by replacing each edge of `G` with one path of
   length `1` (preserving the old edge) and `k` parallel paths of length `5`, together with
   decidability, neighbor-set equivalences, vertex-degree formulas (`(k + 1) * G.degree u` on
   inherited vertices and `2` on subdivision vertices), and the exact edge bijection
   `hexEdgeEquiv`.
3. **Connectivity and bipartiteness**: preservation equivalences
   `(hexGraph G k).Preconnected ↔ G.Preconnected`, `(hexGraph G k).Connected ↔ G.Connected`,
   `(hexGraph G k).IsBipartite ↔ G.IsBipartite`, nonemptiness, and nontriviality.
4. **Iterated $k$-hexagonal graphs $H^k_n(G)$**: universe-preserving iteration `iterHexStep`,
   `HexVertIter G k n`, `iterHexGraph G k n`, and `iterHexagonalGraph G n`, together with
   `Finite`, `Fintype`, `DecidableEq`, and `DecidableRel` instances, zero/successor graph
   isomorphisms, connectivity, bipartiteness, and positive-degree preservation.

## Main declarations

- `Papers.«arxiv-2504.12781».edgeEndpoints`, `edgeSrc`, `edgeTgt`, `edgeOfAdj`,
  `srcOrTgtEdgeEquivNeighbor`.
- `Papers.«arxiv-2504.12781».HexVert`, `hexGraph`, `hexagonalGraph`, `hexInlEmbedding`,
  `hexInlHom`, `hexNeighborInlEquiv`, `hexNeighborInrEquiv`, `degree_hexGraph_inl`,
  `degree_hexGraph_inr`, `hexEdgeEquiv`, `card_hexVert`, `card_edgeSet_hexGraph`,
  `card_edgeFinset_hexGraph`.
- `Papers.«arxiv-2504.12781».nonempty_hexVert_iff`, `nontrivial_hexVert_iff`,
  `hexGraph_reachable_inl_iff`, `hexGraph_preconnected_iff`, `hexGraph_connected_iff`,
  `hexGraph_isBipartite_iff`.
- `Papers.«arxiv-2504.12781».iterHexStep`, `HexVertIter`, `iterHexGraph`, `iterHexagonalGraph`,
  `iterHexGraphZeroIso`, `iterHexGraphSuccIso`, `iterHexGraph_connected_iff`,
  `iterHexGraph_isBipartite_iff`, `degree_pos_iterHexGraph_of_connected`.

## Source correspondence

Corresponds to the graph definitions and basic structural remarks in Section 2 of Hao Li,
Xinyi Chen, and Hao Liu, *"Hexagonal and $k$-hexagonal graph's normalized Laplacian spectrum
and applications"* (`arXiv:2504.12781`).
-/

@[expose] public section

namespace Papers.arxiv_2504_12781

universe u

/-! ### 1. Canonical Edge Orientation -/

section EdgeOrientation

variable {V : Type*} (G : SimpleGraph V)

/-- Chosen ordered endpoint pair `(u, v)` for an edge `e : G.edgeSet`, extracted canonically via
`Quot.out`. -/
noncomputable def edgeEndpoints (e : G.edgeSet) : V × V :=
  Quot.out e.1

/-- Definitional unfolding of `edgeEndpoints`. -/
theorem edgeEndpoints_def (e : G.edgeSet) : edgeEndpoints G e = Quot.out e.1 := rfl

/-- Canonical source vertex of an edge `e : G.edgeSet`. -/
noncomputable def edgeSrc (e : G.edgeSet) : V :=
  (edgeEndpoints G e).1

/-- Definitional unfolding of `edgeSrc`. -/
theorem edgeSrc_def (e : G.edgeSet) : edgeSrc G e = (edgeEndpoints G e).1 := rfl

/-- Canonical target vertex of an edge `e : G.edgeSet`. -/
noncomputable def edgeTgt (e : G.edgeSet) : V :=
  (edgeEndpoints G e).2

/-- Definitional unfolding of `edgeTgt`. -/
theorem edgeTgt_def (e : G.edgeSet) : edgeTgt G e = (edgeEndpoints G e).2 := rfl

/-- The unordered pair `s(edgeSrc G e, edgeTgt G e)` recovers the underlying edge `e.1`. -/
@[simp, grind =]
theorem mk_edgeSrc_edgeTgt (e : G.edgeSet) : s(edgeSrc G e, edgeTgt G e) = e.1 :=
  Quot.out_eq e.1

/-- The canonical endpoints of any edge `e : G.edgeSet` are adjacent in `G`. -/
theorem adj_edgeSrc_edgeTgt (e : G.edgeSet) : G.Adj (edgeSrc G e) (edgeTgt G e) := by
  have hmem : s(edgeSrc G e, edgeTgt G e) ∈ G.edgeSet := by
    rw [mk_edgeSrc_edgeTgt]
    exact e.2
  exact G.mem_edgeSet.mp hmem

/-- The canonical source and target of any edge `e : G.edgeSet` are distinct. -/
theorem edgeSrc_ne_edgeTgt (e : G.edgeSet) : edgeSrc G e ≠ edgeTgt G e :=
  (adj_edgeSrc_edgeTgt G e).ne

/-- `edgeSrc G e` belongs to the underlying unordered edge `e.1`. -/
theorem edgeSrc_mem (e : G.edgeSet) : edgeSrc G e ∈ e.1 := by
  rw [← mk_edgeSrc_edgeTgt G e]
  exact Sym2.mem_mk_left _ _

/-- `edgeTgt G e` belongs to the underlying unordered edge `e.1`. -/
theorem edgeTgt_mem (e : G.edgeSet) : edgeTgt G e ∈ e.1 := by
  rw [← mk_edgeSrc_edgeTgt G e]
  exact Sym2.mem_mk_right _ _

/-- Membership of a vertex `v` in an edge `e : G.edgeSet` is equivalent to `v = edgeSrc G e` or
`v = edgeTgt G e`. -/
theorem mem_edge_iff_eq_src_or_tgt (e : G.edgeSet) (v : V) :
    v ∈ e.1 ↔ v = edgeSrc G e ∨ v = edgeTgt G e := by
  rw [← mk_edgeSrc_edgeTgt G e, Sym2.mem_iff]

/-- Equality of `e.1` with `s(u, v)` in terms of `edgeSrc` and `edgeTgt`. -/
theorem edge_eq_mk_iff (e : G.edgeSet) (u v : V) :
    e.1 = s(u, v) ↔
      (edgeSrc G e = u ∧ edgeTgt G e = v) ∨ (edgeSrc G e = v ∧ edgeTgt G e = u) := by
  rw [← mk_edgeSrc_edgeTgt G e, Sym2.eq_iff]

/-- Package an adjacency proof `G.Adj u v` as an element of `G.edgeSet`. -/
def edgeOfAdj {u v : V} (h : G.Adj u v) : G.edgeSet :=
  ⟨s(u, v), G.mem_edgeSet.mpr h⟩

/-- Definitional unfolding of `edgeOfAdj`. -/
theorem edgeOfAdj_def {u v : V} (h : G.Adj u v) :
    edgeOfAdj G h = ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := rfl

/-- Underlying `Sym2 V` value of `edgeOfAdj`. -/
@[simp, grind =]
theorem val_edgeOfAdj {u v : V} (h : G.Adj u v) : (edgeOfAdj G h).1 = s(u, v) := rfl

/-- Symmetry of `edgeOfAdj`. -/
theorem edgeOfAdj_symm {u v : V} (h : G.Adj u v) : edgeOfAdj G h = edgeOfAdj G h.symm :=
  Subtype.ext Sym2.eq_swap

/-- Endpoint orientation dichotomy for `edgeOfAdj G h`. -/
theorem edgeSrc_tgt_of_adj {u v : V} (h : G.Adj u v) :
    (edgeSrc G (edgeOfAdj G h) = u ∧ edgeTgt G (edgeOfAdj G h) = v) ∨
      (edgeSrc G (edgeOfAdj G h) = v ∧ edgeTgt G (edgeOfAdj G h) = u) :=
  (edge_eq_mk_iff G (edgeOfAdj G h) u v).mp rfl

/-- Recovering an edge `e : G.edgeSet` via `edgeOfAdj` on its canonical endpoints. -/
@[simp]
theorem edgeOfAdj_mk_edgeSrc_edgeTgt (e : G.edgeSet) :
    edgeOfAdj G (adj_edgeSrc_edgeTgt G e) = e :=
  Subtype.ext (mk_edgeSrc_edgeTgt G e)

/-- Bijection between edges of `G` incident to `u` (partitioned by whether `u` is `edgeSrc` or
`edgeTgt`) and the neighbor set `G.neighborSet u`. -/
noncomputable def srcOrTgtEdgeEquivNeighbor (u : V) :
    {e : G.edgeSet // edgeSrc G e = u} ⊕ {e : G.edgeSet // edgeTgt G e = u} ≃
      G.neighborSet u where
  toFun p := match p with
    | .inl ⟨e, he⟩ => ⟨edgeTgt G e, he ▸ adj_edgeSrc_edgeTgt G e⟩
    | .inr ⟨e, he⟩ => ⟨edgeSrc G e, he ▸ (adj_edgeSrc_edgeTgt G e).symm⟩
  invFun v := by
    classical
    exact if h : edgeSrc G (edgeOfAdj G v.2) = u then
      .inl ⟨edgeOfAdj G v.2, h⟩
    else
      .inr ⟨edgeOfAdj G v.2, by
        rcases edgeSrc_tgt_of_adj G v.2 with ⟨hs, _⟩ | ⟨_, ht⟩
        · exact absurd hs h
        · exact ht⟩
  left_inv p := by
    classical
    rcases p with ⟨e, he⟩ | ⟨e, he⟩
    · have hadj : edgeOfAdj G (he ▸ adj_edgeSrc_edgeTgt G e) = e := by
        subst he
        exact edgeOfAdj_mk_edgeSrc_edgeTgt G e
      have hsrc : edgeSrc G (edgeOfAdj G (he ▸ adj_edgeSrc_edgeTgt G e)) = u := by
        rw [hadj]
        exact he
      dsimp
      split_ifs with h
      · simp [hadj]
      · exact absurd hsrc h
    · have hadj : edgeOfAdj G (he ▸ (adj_edgeSrc_edgeTgt G e).symm) = e := by
        subst he
        exact Subtype.ext (by simp [Sym2.eq_swap])
      have hsrc : edgeSrc G (edgeOfAdj G (he ▸ (adj_edgeSrc_edgeTgt G e).symm)) ≠ u := by
        rw [hadj, ← he]
        exact edgeSrc_ne_edgeTgt G e
      dsimp
      split_ifs with h
      · exact absurd h hsrc
      · simp [hadj]
  right_inv v := by
    classical
    rcases v with ⟨w, hw⟩
    by_cases h : edgeSrc G (edgeOfAdj G hw) = u
    · simp only [h, ↓reduceDIte]
      ext
      rcases edgeSrc_tgt_of_adj G hw with ⟨_, ht⟩ | ⟨_, ht⟩
      · exact ht
      · exact absurd (h.trans ht.symm) (edgeSrc_ne_edgeTgt G _)
    · simp only [h, ↓reduceDIte]
      ext
      rcases edgeSrc_tgt_of_adj G hw with ⟨hs, _⟩ | ⟨hs, _⟩
      · exact absurd hs h
      · exact hs

@[simp]
theorem srcOrTgtEdgeEquivNeighbor_inl (u : V) (e : {e : G.edgeSet // edgeSrc G e = u}) :
    (srcOrTgtEdgeEquivNeighbor G u (.inl e)).1 = edgeTgt G e.1 := rfl

@[simp]
theorem srcOrTgtEdgeEquivNeighbor_inr (u : V) (e : {e : G.edgeSet // edgeTgt G e = u}) :
    (srcOrTgtEdgeEquivNeighbor G u (.inr e)).1 = edgeSrc G e.1 := rfl

end EdgeOrientation

/-! ### 2. One-Step $k$-Hexagonal Graph $H^k(G)$ -/

section OneStep

variable {V : Type*} (G : SimpleGraph V) (k : ℕ)

/-- Vertex type of the one-step `k`-hexagonal graph `H^k(G)`: either an old vertex `Sum.inl v`
from `G` or an internal vertex `Sum.inr (e, l, t)` (`t : Fin 4`) along the `l`-th added path of
length `5` parallel to edge `e : G.edgeSet`. -/
abbrev HexVert := V ⊕ (G.edgeSet × Fin k × Fin 4)

/-- The one-step `k`-hexagonal graph `H^k(G)` obtained by substituting each edge `e` of `G` with
one path of length `1` (the original edge) and `k` parallel paths of length `5`:
`edgeSrc G e — (e, l, 0) — (e, l, 1) — (e, l, 2) — (e, l, 3) — edgeTgt G e`. -/
noncomputable def hexGraph : SimpleGraph (HexVert G k) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (e, _, t) => (t = 0 ∧ u = edgeSrc G e) ∨ (t = 3 ∧ u = edgeTgt G e)
    | .inr (e, _, t), .inl v => (t = 0 ∧ v = edgeSrc G e) ∨ (t = 3 ∧ v = edgeTgt G e)
    | .inr (e₁, l₁, t₁), .inr (e₂, l₂, t₂) =>
        e₁ = e₂ ∧ l₁ = l₂ ∧ (t₁.1 + 1 = t₂.1 ∨ t₂.1 + 1 = t₁.1)
  symm := ⟨fun x y h ↦ by
    cases x with
    | inl u =>
      cases y with
      | inl v => exact h.symm
      | inr p => exact h
    | inr p =>
      cases y with
      | inl v => exact h
      | inr q =>
        rcases p with ⟨e₁, l₁, t₁⟩
        rcases q with ⟨e₂, l₂, t₂⟩
        exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl u => exact G.loopless.irrefl u h
    | inr p =>
      rcases p with ⟨e, l, t⟩
      rcases h.2.2 with ht | ht <;> omega⟩

/-- The one-step hexagonal graph `H(G) = H^1(G)`. -/
noncomputable abbrev hexagonalGraph : SimpleGraph (HexVert G 1) :=
  hexGraph G 1

/-- Definitional unfolding of `hexagonalGraph`. -/
theorem hexagonalGraph_def : hexagonalGraph G = hexGraph G 1 := rfl

/-- Definitional unfolding of `(hexGraph G k).Adj` between old vertices. -/
@[simp, grind =]
theorem hexGraph_adj_inl_inl (u v : V) :
    (hexGraph G k).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

/-- Definitional unfolding of `(hexGraph G k).Adj` between an old vertex and a new vertex. -/
@[simp, grind =]
theorem hexGraph_adj_inl_inr (u : V) (e : G.edgeSet) (l : Fin k) (t : Fin 4) :
    (hexGraph G k).Adj (.inl u) (.inr (e, l, t)) ↔
      (t = 0 ∧ u = edgeSrc G e) ∨ (t = 3 ∧ u = edgeTgt G e) := Iff.rfl

/-- Definitional unfolding of `(hexGraph G k).Adj` between a new vertex and an old vertex. -/
@[simp, grind =]
theorem hexGraph_adj_inr_inl (e : G.edgeSet) (l : Fin k) (t : Fin 4) (v : V) :
    (hexGraph G k).Adj (.inr (e, l, t)) (.inl v) ↔
      (t = 0 ∧ v = edgeSrc G e) ∨ (t = 3 ∧ v = edgeTgt G e) := Iff.rfl

/-- Definitional unfolding of `(hexGraph G k).Adj` between two new vertices. -/
@[simp, grind =]
theorem hexGraph_adj_inr_inr (e₁ e₂ : G.edgeSet) (l₁ l₂ : Fin k) (t₁ t₂ : Fin 4) :
    (hexGraph G k).Adj (.inr (e₁, l₁, t₁)) (.inr (e₂, l₂, t₂)) ↔
      e₁ = e₂ ∧ l₁ = l₂ ∧ (t₁.1 + 1 = t₂.1 ∨ t₂.1 + 1 = t₁.1) := Iff.rfl

/-- Adjacency of `hexGraph G k` is decidable whenever `V` has decidable equality and `G.Adj` is
decidable. -/
noncomputable instance instDecidableRelHexGraphAdj {V : Type*} {G : SimpleGraph V} {k : ℕ}
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (hexGraph G k).Adj :=
  fun x y ↦ match x, y with
    | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
    | .inl u, .inr (e, _, t) =>
        inferInstanceAs (Decidable ((t = 0 ∧ u = edgeSrc G e) ∨ (t = 3 ∧ u = edgeTgt G e)))
    | .inr (e, _, t), .inl v =>
        inferInstanceAs (Decidable ((t = 0 ∧ v = edgeSrc G e) ∨ (t = 3 ∧ v = edgeTgt G e)))
    | .inr (e₁, l₁, t₁), .inr (e₂, l₂, t₂) =>
        inferInstanceAs (Decidable (e₁ = e₂ ∧ l₁ = l₂ ∧ (t₁.1 + 1 = t₂.1 ∨ t₂.1 + 1 = t₁.1)))

/-- Canonical induced embedding of `G` into `hexGraph G k` on the inherited vertices `Sum.inl`. -/
noncomputable def hexInlEmbedding : G ↪g hexGraph G k where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- Canonical graph homomorphism from `G` into `hexGraph G k` on the inherited vertices. -/
noncomputable def hexInlHom : G →g hexGraph G k :=
  (hexInlEmbedding G k).toHom

@[simp]
theorem coe_hexInlEmbedding : ⇑(hexInlEmbedding G k) = Sum.inl := rfl

@[simp]
theorem coe_hexInlHom : ⇑(hexInlHom G k) = Sum.inl := rfl

/-- Raw neighbor decomposition of an inherited vertex `.inl u` in `hexGraph G k` into old
neighbors `G.neighborSet u` and `k` copies of incident edges (`edgeSrc = u` or `edgeTgt = u`). -/
noncomputable def hexNeighborInlEquivRaw (u : V) :
    (hexGraph G k).neighborSet (.inl u) ≃
      G.neighborSet u ⊕
        (({e : G.edgeSet // edgeSrc G e = u} ⊕ {e : G.edgeSet // edgeTgt G e = u}) × Fin k) where
  toFun x := by
    classical
    rcases x with ⟨v | ⟨e, l, t⟩, hx⟩
    · exact .inl ⟨v, (hexGraph_adj_inl_inl G k u v).mp hx⟩
    · simp only [SimpleGraph.mem_neighborSet, hexGraph_adj_inl_inr] at hx
      exact if h0 : t = 0 then
        .inr (.inl ⟨e, by
          rcases hx with ⟨_, hs⟩ | ⟨ht3, _⟩
          · exact hs.symm
          · exact absurd (h0.symm.trans ht3) (by decide)⟩, l)
      else
        .inr (.inr ⟨e, by
          rcases hx with ⟨ht0, _⟩ | ⟨_, ht⟩
          · exact absurd ht0 h0
          · exact ht.symm⟩, l)
  invFun x := match x with
    | .inl ⟨v, hv⟩ => ⟨.inl v, hv⟩
    | .inr (.inl ⟨e, he⟩, l) => ⟨.inr (e, l, 0), Or.inl ⟨rfl, he.symm⟩⟩
    | .inr (.inr ⟨e, he⟩, l) => ⟨.inr (e, l, 3), Or.inr ⟨rfl, he.symm⟩⟩
  left_inv x := by
    classical
    rcases x with ⟨v | ⟨e, l, t⟩, hx⟩
    · rfl
    · simp only [SimpleGraph.mem_neighborSet, hexGraph_adj_inl_inr] at hx
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp [show (3 : Fin 4) ≠ 0 by decide]
  right_inv x := by
    classical
    rcases x with ⟨v, hv⟩ | ⟨⟨e, he⟩ | ⟨e, he⟩, l⟩
    · rfl
    · simp
    · simp [show (3 : Fin 4) ≠ 0 by decide]

/-- Partition of the neighbors of an inherited vertex `.inl u` in `hexGraph G k` into its old
neighbors in `G` and `k` subdivision neighbors per old neighbor. -/
noncomputable def hexNeighborInlEquiv (u : V) :
    (hexGraph G k).neighborSet (.inl u) ≃ G.neighborSet u ⊕ (G.neighborSet u × Fin k) :=
  (hexNeighborInlEquivRaw G k u).trans
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.prodCongr (srcOrTgtEdgeEquivNeighbor G u) (Equiv.refl _)))

/-- Exact two-element neighbor characterization for each subdivision vertex `.inr (e, l, t)` in
`hexGraph G k`. -/
noncomputable def hexNeighborInrEquiv (e : G.edgeSet) (l : Fin k) (t : Fin 4) :
    Bool ≃ (hexGraph G k).neighborSet (.inr (e, l, t)) where
  toFun b := match t with
    | 0 => if b then ⟨.inr (e, l, 1), by simp⟩ else ⟨.inl (edgeSrc G e), by simp⟩
    | 1 => if b then ⟨.inr (e, l, 2), by simp⟩ else ⟨.inr (e, l, 0), by simp⟩
    | 2 => if b then ⟨.inr (e, l, 3), by simp⟩ else ⟨.inr (e, l, 1), by simp⟩
    | 3 => if b then ⟨.inl (edgeTgt G e), by simp⟩ else ⟨.inr (e, l, 2), by simp⟩
  invFun x := by
    classical
    rcases x with ⟨_ | ⟨_, _, s⟩, _⟩
    · exact match t with
        | 0 => false
        | 1 => false
        | 2 => false
        | 3 => true
    · exact if t.1 < s.1 then true else false
  left_inv b := by
    classical
    fin_cases t <;> cases b <;> rfl
  right_inv x := by
    classical
    rcases x with ⟨v | ⟨e', l', s⟩, hx⟩
    · simp only [SimpleGraph.mem_neighborSet, hexGraph_adj_inr_inl] at hx
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · simp only [SimpleGraph.mem_neighborSet, hexGraph_adj_inr_inr] at hx
      rcases hx with ⟨rfl, rfl, hst⟩
      fin_cases t <;> fin_cases s <;> simp at hst ⊢

@[simp]
theorem hexNeighborInlEquivRaw_symm_inl (u : V) (v : G.neighborSet u) :
    ((hexNeighborInlEquivRaw G k u).symm (.inl v)).1 = .inl v.1 := rfl

@[simp]
theorem hexNeighborInlEquivRaw_symm_inr_inl (u : V)
    (e : {e : G.edgeSet // edgeSrc G e = u}) (l : Fin k) :
    ((hexNeighborInlEquivRaw G k u).symm (.inr (.inl e, l))).1 = .inr (e.1, l, 0) := rfl

@[simp]
theorem hexNeighborInlEquivRaw_symm_inr_inr (u : V)
    (e : {e : G.edgeSet // edgeTgt G e = u}) (l : Fin k) :
    ((hexNeighborInlEquivRaw G k u).symm (.inr (.inr e, l))).1 = .inr (e.1, l, 3) := rfl

@[simp]
theorem hexNeighborInrEquiv_zero_false (e : G.edgeSet) (l : Fin k) :
    (hexNeighborInrEquiv G k e l 0 false).1 = .inl (edgeSrc G e) := rfl

@[simp]
theorem hexNeighborInrEquiv_zero_true (e : G.edgeSet) (l : Fin k) :
    (hexNeighborInrEquiv G k e l 0 true).1 = .inr (e, l, 1) := rfl

@[simp]
theorem hexNeighborInrEquiv_one_false (e : G.edgeSet) (l : Fin k) :
    (hexNeighborInrEquiv G k e l 1 false).1 = .inr (e, l, 0) := rfl

@[simp]
theorem hexNeighborInrEquiv_one_true (e : G.edgeSet) (l : Fin k) :
    (hexNeighborInrEquiv G k e l 1 true).1 = .inr (e, l, 2) := rfl

@[simp]
theorem hexNeighborInrEquiv_two_false (e : G.edgeSet) (l : Fin k) :
    (hexNeighborInrEquiv G k e l 2 false).1 = .inr (e, l, 1) := rfl

@[simp]
theorem hexNeighborInrEquiv_two_true (e : G.edgeSet) (l : Fin k) :
    (hexNeighborInrEquiv G k e l 2 true).1 = .inr (e, l, 3) := rfl

@[simp]
theorem hexNeighborInrEquiv_three_false (e : G.edgeSet) (l : Fin k) :
    (hexNeighborInrEquiv G k e l 3 false).1 = .inr (e, l, 2) := rfl

@[simp]
theorem hexNeighborInrEquiv_three_true (e : G.edgeSet) (l : Fin k) :
    (hexNeighborInrEquiv G k e l 3 true).1 = .inl (edgeTgt G e) := rfl

/-- Degree of an inherited vertex `.inl u` in `hexGraph G k`: `(k + 1) * G.degree u`. -/
theorem degree_hexGraph_inl (u : V) [Fintype (G.neighborSet u)]
    [Fintype ((hexGraph G k).neighborSet (.inl u))] :
    (hexGraph G k).degree (.inl u) = (k + 1) * G.degree u := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr (hexNeighborInlEquiv G k u), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  ring

/-- Degree of every subdivision vertex `.inr p` in `hexGraph G k`: always `2`. -/
theorem degree_hexGraph_inr (p : G.edgeSet × Fin k × Fin 4)
    [Fintype ((hexGraph G k).neighborSet (.inr p))] :
    (hexGraph G k).degree (.inr p) = 2 := by
  rcases p with ⟨e, l, t⟩
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    ← Fintype.card_congr (hexNeighborInrEquiv G k e l t), Fintype.card_bool]

/-- Neighbor-set characterization of `(hexGraph G k).neighborSet (.inr (e, l, 0))`. -/
theorem neighborSet_hexGraph_inr_zero (e : G.edgeSet) (l : Fin k) :
    (hexGraph G k).neighborSet (.inr (e, l, 0)) = {.inl (edgeSrc G e), .inr (e, l, 1)} := by
  ext x
  rcases x with v | ⟨e', l', s⟩
  · simp [SimpleGraph.mem_neighborSet]
  · simp only [SimpleGraph.mem_neighborSet, hexGraph_adj_inr_inr, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sum.inr.injEq, Prod.mk.injEq, Fin.val_zero, zero_add, reduceCtorEq,
      or_false]
    fin_cases s <;> simp [eq_comm]

/-- Neighbor-set characterization of `(hexGraph G k).neighborSet (.inr (e, l, 1))`. -/
theorem neighborSet_hexGraph_inr_one (e : G.edgeSet) (l : Fin k) :
    (hexGraph G k).neighborSet (.inr (e, l, 1)) = {.inr (e, l, 0), .inr (e, l, 2)} := by
  ext x
  rcases x with v | ⟨e', l', s⟩
  · simp [SimpleGraph.mem_neighborSet]
  · simp only [SimpleGraph.mem_neighborSet, hexGraph_adj_inr_inr, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sum.inr.injEq, Prod.mk.injEq, Fin.val_one]
    fin_cases s <;> simp [eq_comm]

/-- Neighbor-set characterization of `(hexGraph G k).neighborSet (.inr (e, l, 2))`. -/
theorem neighborSet_hexGraph_inr_two (e : G.edgeSet) (l : Fin k) :
    (hexGraph G k).neighborSet (.inr (e, l, 2)) = {.inr (e, l, 1), .inr (e, l, 3)} := by
  ext x
  rcases x with v | ⟨e', l', s⟩
  · simp [SimpleGraph.mem_neighborSet]
  · simp only [SimpleGraph.mem_neighborSet, hexGraph_adj_inr_inr, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sum.inr.injEq, Prod.mk.injEq, Fin.val_two]
    fin_cases s <;> simp [eq_comm]

/-- Neighbor-set characterization of `(hexGraph G k).neighborSet (.inr (e, l, 3))`. -/
theorem neighborSet_hexGraph_inr_three (e : G.edgeSet) (l : Fin k) :
    (hexGraph G k).neighborSet (.inr (e, l, 3)) = {.inr (e, l, 2), .inl (edgeTgt G e)} := by
  ext x
  rcases x with v | ⟨e', l', s⟩
  · simp [SimpleGraph.mem_neighborSet]
  · simp only [SimpleGraph.mem_neighborSet, hexGraph_adj_inr_inr, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sum.inr.injEq, Prod.mk.injEq, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      reduceCtorEq]
    fin_cases s <;> simp [eq_comm]

/-- If every vertex of `G` has positive degree, then every vertex of `hexGraph G k` has positive
degree. -/
theorem degree_pos_hexGraph_of_forall_pos [∀ v : V, Fintype (G.neighborSet v)]
    [∀ x : HexVert G k, Fintype ((hexGraph G k).neighborSet x)]
    (hdeg : ∀ v : V, 0 < G.degree v) (x : HexVert G k) :
    0 < (hexGraph G k).degree x := by
  rcases x with u | p
  · rw [degree_hexGraph_inl G k u]
    exact Nat.mul_pos (Nat.succ_pos k) (hdeg u)
  · rw [degree_hexGraph_inr G k p]
    decide

/-- Exact bijection between `(hexGraph G k).edgeSet` and `G.edgeSet × (Unit ⊕ (Fin k × Fin 5))`:
each old edge `e` yields one original edge plus `k` parallel paths of `5` edges. -/
noncomputable def hexEdgeEquiv :
    (hexGraph G k).edgeSet ≃ G.edgeSet × (Unit ⊕ (Fin k × Fin 5)) :=
  let f : G.edgeSet × (Unit ⊕ (Fin k × Fin 5)) → (hexGraph G k).edgeSet :=
    fun p ↦ match p with
      | (e, .inl ()) =>
          ⟨s(.inl (edgeSrc G e), .inl (edgeTgt G e)),
            (hexGraph G k).mem_edgeSet.mpr
              ((hexGraph_adj_inl_inl G k (edgeSrc G e) (edgeTgt G e)).mpr
                (adj_edgeSrc_edgeTgt G e))⟩
      | (e, .inr (l, 0)) =>
          ⟨s(.inl (edgeSrc G e), .inr (e, l, 0)),
            (hexGraph G k).mem_edgeSet.mpr
              ((hexGraph_adj_inl_inr G k (edgeSrc G e) e l 0).mpr (Or.inl ⟨rfl, rfl⟩))⟩
      | (e, .inr (l, 1)) =>
          ⟨s(.inr (e, l, 0), .inr (e, l, 1)),
            (hexGraph G k).mem_edgeSet.mpr
              ((hexGraph_adj_inr_inr G k e e l l 0 1).mpr ⟨rfl, rfl, Or.inl rfl⟩)⟩
      | (e, .inr (l, 2)) =>
          ⟨s(.inr (e, l, 1), .inr (e, l, 2)),
            (hexGraph G k).mem_edgeSet.mpr
              ((hexGraph_adj_inr_inr G k e e l l 1 2).mpr ⟨rfl, rfl, Or.inl rfl⟩)⟩
      | (e, .inr (l, 3)) =>
          ⟨s(.inr (e, l, 2), .inr (e, l, 3)),
            (hexGraph G k).mem_edgeSet.mpr
              ((hexGraph_adj_inr_inr G k e e l l 2 3).mpr ⟨rfl, rfl, Or.inl rfl⟩)⟩
      | (e, .inr (l, 4)) =>
          ⟨s(.inr (e, l, 3), .inl (edgeTgt G e)),
            (hexGraph G k).mem_edgeSet.mpr
              ((hexGraph_adj_inr_inl G k e l 3 (edgeTgt G e)).mpr (Or.inr ⟨rfl, rfl⟩))⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨e₁, s₁⟩ ⟨e₂, s₂⟩ h
      have hv := congrArg Subtype.val h
      rcases s₁ with ⟨⟩ | ⟨l₁, i₁⟩ <;> rcases s₂ with ⟨⟩ | ⟨l₂, i₂⟩
      · simp only [f, Sym2.eq_iff, Sum.inl.injEq] at hv
        have he : e₁ = e₂ := Subtype.ext <| by
          rw [← mk_edgeSrc_edgeTgt G e₁, ← mk_edgeSrc_edgeTgt G e₂, Sym2.eq_iff]
          exact hv
        subst he
        rfl
      · fin_cases i₂ <;> simp [f] at hv
      · fin_cases i₁ <;> simp [f] at hv
      · fin_cases i₁ <;> fin_cases i₂ <;> simp only [f, Sym2.eq_iff] at hv
        all_goals
          rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    · rintro ⟨e', he'⟩
      induction e' using Sym2.ind with | _ x y =>
      have hadj : (hexGraph G k).Adj x y := (hexGraph G k).mem_edgeSet.mp he'
      rcases x with u | ⟨e₁, l₁, t₁⟩ <;> rcases y with v | ⟨e₂, l₂, t₂⟩
      · have huv : G.Adj u v := (hexGraph_adj_inl_inl G k u v).mp hadj
        refine ⟨(edgeOfAdj G huv, .inl ()), Subtype.ext ?_⟩
        change s(Sum.inl (edgeSrc G (edgeOfAdj G huv)),
          Sum.inl (edgeTgt G (edgeOfAdj G huv))) = s(Sum.inl u, Sum.inl v)
        rw [← Sym2.map_mk Sum.inl, mk_edgeSrc_edgeTgt G (edgeOfAdj G huv)]
        rfl
      · simp only [hexGraph_adj_inl_inr] at hadj
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(e₂, .inr (l₂, 0)), rfl⟩
        · exact ⟨(e₂, .inr (l₂, 4)), Subtype.ext Sym2.eq_swap⟩
      · simp only [hexGraph_adj_inr_inl] at hadj
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(e₁, .inr (l₁, 0)), Subtype.ext Sym2.eq_swap⟩
        · exact ⟨(e₁, .inr (l₁, 4)), rfl⟩
      · simp only [hexGraph_adj_inr_inr] at hadj
        rcases hadj with ⟨rfl, rfl, hst⟩
        fin_cases t₁ <;> fin_cases t₂ <;> simp at hst
        · exact ⟨(e₁, .inr (l₁, 1)), rfl⟩
        · exact ⟨(e₁, .inr (l₁, 1)), Subtype.ext Sym2.eq_swap⟩
        · exact ⟨(e₁, .inr (l₁, 2)), rfl⟩
        · exact ⟨(e₁, .inr (l₁, 2)), Subtype.ext Sym2.eq_swap⟩
        · exact ⟨(e₁, .inr (l₁, 3)), rfl⟩
        · exact ⟨(e₁, .inr (l₁, 3)), Subtype.ext Sym2.eq_swap⟩
  (Equiv.ofBijective f hbij).symm

/-- Number of vertices of `H^k(G)` in terms of `Fintype.card V` and `Fintype.card G.edgeSet`. -/
theorem card_hexVert [Fintype V] [Fintype G.edgeSet] [Fintype (HexVert G k)] :
    Fintype.card (HexVert G k) = Fintype.card V + 4 * k * Fintype.card G.edgeSet := by
  have hcongr :
      Fintype.card (HexVert G k) =
        @Fintype.card (V ⊕ (G.edgeSet × Fin k × Fin 4)) (instFintypeSum _ _) :=
    @Fintype.card_congr (HexVert G k) (V ⊕ (G.edgeSet × Fin k × Fin 4)) _
      (instFintypeSum _ _) (Equiv.refl _)
  rw [hcongr, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Number of vertices of `H^k(G)` in terms of `Fintype.card V` and `G.edgeFinset.card`. -/
theorem card_hexVert_eq_add_edgeFinset [Fintype V] [Fintype G.edgeSet] [Fintype (HexVert G k)] :
    Fintype.card (HexVert G k) = Fintype.card V + 4 * k * G.edgeFinset.card := by
  rw [card_hexVert, G.card_edgeSet]

/-- Number of edges of `H^k(G)` in terms of `Fintype.card G.edgeSet`. -/
theorem card_edgeSet_hexGraph [Fintype G.edgeSet] [Fintype (hexGraph G k).edgeSet] :
    Fintype.card (hexGraph G k).edgeSet = (5 * k + 1) * Fintype.card G.edgeSet := by
  rw [Fintype.card_congr (hexEdgeEquiv G k), Fintype.card_prod, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Number of edges of `H^k(G)` in terms of `G.edgeFinset.card`. -/
theorem card_edgeFinset_hexGraph [Fintype G.edgeSet] [Fintype (hexGraph G k).edgeSet] :
    (hexGraph G k).edgeFinset.card = (5 * k + 1) * G.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card, card_edgeSet_hexGraph]

end OneStep

/-! ### 3. Connectivity and Bipartiteness of $H^k(G)$ -/

section ConnectivityAndBipartiteness

variable {V : Type*} (G : SimpleGraph V) (k : ℕ)

/-- `HexVert G k` is nonempty if and only if `V` is nonempty. -/
theorem nonempty_hexVert_iff : Nonempty (HexVert G k) ↔ Nonempty V := by
  refine ⟨fun ⟨x⟩ ↦ ?_, fun ⟨v⟩ ↦ ⟨.inl v⟩⟩
  rcases x with v | ⟨e, _, _⟩
  · exact ⟨v⟩
  · exact ⟨edgeSrc G e⟩

/-- `HexVert G k` is nontrivial if and only if `V` is nontrivial. -/
theorem nontrivial_hexVert_iff : Nontrivial (HexVert G k) ↔ Nontrivial V := by
  refine ⟨fun h ↦ ?_, fun h ↦ Function.Injective.nontrivial Sum.inl_injective⟩
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hempty : IsEmpty G.edgeSet := ⟨fun e ↦ edgeSrc_ne_edgeTgt G e (Subsingleton.elim _ _)⟩
  have hsub : Subsingleton (HexVert G k) := ⟨fun x y ↦ by
    rcases x with u | ⟨e, _⟩
    · rcases y with v | ⟨e', _⟩
      · exact congrArg Sum.inl (Subsingleton.elim u v)
      · exact IsEmpty.elim hempty e'
    · exact IsEmpty.elim hempty e⟩
  exact false_of_nontrivial_of_subsingleton (HexVert G k)

private noncomputable def hexProj {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    HexVert G k → V
  | .inl v => v
  | .inr (e, _, t) => if t.1 < 2 then edgeSrc G e else edgeTgt G e

private lemma hexProj_reachable_of_adj {V : Type*} (G : SimpleGraph V) (k : ℕ)
    {x y : HexVert G k} (h : (hexGraph G k).Adj x y) :
    G.Reachable (hexProj G k x) (hexProj G k y) := by
  rcases x with u | ⟨e₁, l₁, t₁⟩ <;> rcases y with v | ⟨e₂, l₂, t₂⟩
  · exact ((hexGraph_adj_inl_inl G k u v).mp h).reachable
  · simp only [hexGraph_adj_inl_inr] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hexProj]
    · simp [hexProj]
  · simp only [hexGraph_adj_inr_inl] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hexProj]
    · simp [hexProj]
  · simp only [hexGraph_adj_inr_inr] at h
    rcases h with ⟨rfl, rfl, hst⟩
    fin_cases t₁ <;> fin_cases t₂ <;> simp at hst
    · simp [hexProj]
    · simp [hexProj]
    · simpa [hexProj] using (adj_edgeSrc_edgeTgt G e₁).reachable
    · simpa [hexProj] using (adj_edgeSrc_edgeTgt G e₁).symm.reachable
    · simp [hexProj]
    · simp [hexProj]

private lemma hexProj_reachable_of_reachable {V : Type*} (G : SimpleGraph V) (k : ℕ)
    {x y : HexVert G k} (h : (hexGraph G k).Reachable x y) :
    G.Reachable (hexProj G k x) (hexProj G k y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons hadj _ ih => exact (hexProj_reachable_of_adj G k hadj).trans ih

/-- Reachability between inherited vertices `.inl u` and `.inl v` in `hexGraph G k` is equivalent
to reachability between `u` and `v` in `G`. -/
theorem hexGraph_reachable_inl_iff (u v : V) :
    (hexGraph G k).Reachable (.inl u) (.inl v) ↔ G.Reachable u v :=
  ⟨fun h ↦ hexProj_reachable_of_reachable G k h,
    fun h ↦ h.map (hexInlHom G k)⟩

/-- Every subdivision vertex `.inr (e, l, t)` in `hexGraph G k` is reachable from
`.inl (edgeSrc G e)`. -/
theorem hexGraph_reachable_inr_src (e : G.edgeSet) (l : Fin k) (t : Fin 4) :
    (hexGraph G k).Reachable (.inl (edgeSrc G e)) (.inr (e, l, t)) := by
  have h0 : (hexGraph G k).Reachable (.inl (edgeSrc G e)) (.inr (e, l, 0)) :=
    ((hexGraph_adj_inl_inr G k (edgeSrc G e) e l 0).mpr (Or.inl ⟨rfl, rfl⟩)).reachable
  have h1 : (hexGraph G k).Reachable (.inr (e, l, 0)) (.inr (e, l, 1)) :=
    ((hexGraph_adj_inr_inr G k e e l l 0 1).mpr ⟨rfl, rfl, Or.inl rfl⟩).reachable
  have h2 : (hexGraph G k).Reachable (.inr (e, l, 1)) (.inr (e, l, 2)) :=
    ((hexGraph_adj_inr_inr G k e e l l 1 2).mpr ⟨rfl, rfl, Or.inl rfl⟩).reachable
  have h3 : (hexGraph G k).Reachable (.inr (e, l, 2)) (.inr (e, l, 3)) :=
    ((hexGraph_adj_inr_inr G k e e l l 2 3).mpr ⟨rfl, rfl, Or.inl rfl⟩).reachable
  fin_cases t
  · exact h0
  · exact h0.trans h1
  · exact (h0.trans h1).trans h2
  · exact ((h0.trans h1).trans h2).trans h3

/-- `hexGraph G k` is preconnected if and only if `G` is preconnected. -/
theorem hexGraph_preconnected_iff : (hexGraph G k).Preconnected ↔ G.Preconnected := by
  refine ⟨fun h u v ↦ (hexGraph_reachable_inl_iff G k u v).mp (h (.inl u) (.inl v)), ?_⟩
  intro h x y
  have htoInl : ∀ z : HexVert G k, ∃ v : V, (hexGraph G k).Reachable (.inl v) z := fun z ↦ by
    rcases z with v | ⟨e, l, t⟩
    · exact ⟨v, SimpleGraph.Reachable.rfl⟩
    · exact ⟨edgeSrc G e, hexGraph_reachable_inr_src G k e l t⟩
  obtain ⟨u, hu⟩ := htoInl x
  obtain ⟨v, hv⟩ := htoInl y
  exact hu.symm.trans (((hexGraph_reachable_inl_iff G k u v).mpr (h u v)).trans hv)

/-- `hexGraph G k` is connected if and only if `G` is connected. -/
theorem hexGraph_connected_iff : (hexGraph G k).Connected ↔ G.Connected := by
  rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff,
    hexGraph_preconnected_iff, nonempty_hexVert_iff]

/-- `hexGraph G k` is bipartite if and only if `G` is bipartite. -/
theorem hexGraph_isBipartite_iff : (hexGraph G k).IsBipartite ↔ G.IsBipartite := by
  refine ⟨fun ⟨c⟩ ↦ ⟨c.comp (hexInlHom G k)⟩, fun ⟨c⟩ ↦ ?_⟩
  refine ⟨SimpleGraph.Coloring.mk
    (fun x ↦ match x with
      | .inl v => c v
      | .inr (e, _, t) => if t.1 % 2 = 0 then c (edgeTgt G e) else c (edgeSrc G e)) ?_⟩
  intro x y hadj
  have hne : ∀ e : G.edgeSet, c (edgeSrc G e) ≠ c (edgeTgt G e) :=
    fun e ↦ c.valid (adj_edgeSrc_edgeTgt G e)
  rcases x with u | ⟨e₁, l₁, t₁⟩ <;> rcases y with v | ⟨e₂, l₂, t₂⟩
  · exact c.valid ((hexGraph_adj_inl_inl G k u v).mp hadj)
  · simp only [hexGraph_adj_inl_inr] at hadj
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne e₂
    · exact (hne e₂).symm
  · simp only [hexGraph_adj_inr_inl] at hadj
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hne e₁).symm
    · exact hne e₁
  · simp only [hexGraph_adj_inr_inr] at hadj
    rcases hadj with ⟨rfl, rfl, hst⟩
    fin_cases t₁ <;> fin_cases t₂ <;> simp at hst
    · exact (hne e₁).symm
    · exact hne e₁
    · exact hne e₁
    · exact (hne e₁).symm
    · exact (hne e₁).symm
    · exact hne e₁

end ConnectivityAndBipartiteness

/-! ### 4. Iterated $k$-Hexagonal Graphs $H^k_n(G)$ -/

section Iterated

variable {V : Type u} (G : SimpleGraph V) (k : ℕ)

/-- Universe-preserving recursive step producing `(V_n, H^k_n(G))`. -/
noncomputable def iterHexStep : ℕ → Σ W : Type u, SimpleGraph W
  | 0 => ⟨V, G⟩
  | n + 1 =>
      let prev := iterHexStep n
      ⟨HexVert prev.2 k, hexGraph prev.2 k⟩

/-- Vertex type of the `n`-th iterated `k`-hexagonal graph `H^k_n(G)`. -/
def HexVertIter (n : ℕ) : Type u :=
  (iterHexStep G k n).1

/-- The `n`-th iterated `k`-hexagonal graph `H^k_n(G)`, with `H^k_0(G) = G` and
`H^k_{n+1}(G) = H^k(H^k_n(G))`. -/
noncomputable def iterHexGraph (n : ℕ) : SimpleGraph (HexVertIter G k n) :=
  (iterHexStep G k n).2

/-- The `n`-th iterated hexagonal graph `H_n(G) = H^1_n(G)`. -/
noncomputable abbrev iterHexagonalGraph (n : ℕ) : SimpleGraph (HexVertIter G 1 n) :=
  iterHexGraph G 1 n

/-- Definitional equality `iterHexGraph G k 0 = G`. -/
theorem iterHexGraph_zero_eq : iterHexGraph G k 0 = G := rfl

/-- Definitional equality `iterHexGraph G k (n + 1) = hexGraph (iterHexGraph G k n) k`. -/
theorem iterHexGraph_succ_eq (n : ℕ) :
    iterHexGraph G k (n + 1) = hexGraph (iterHexGraph G k n) k := rfl

/-- `HexVertIter G k n` is finite whenever `V` is finite. -/
instance instFiniteHexVertIter {V : Type u} {G : SimpleGraph V} {k n : ℕ} [Finite V] :
    Finite (HexVertIter G k n) :=
  match n with
  | 0 => inferInstanceAs (Finite V)
  | n + 1 =>
      let _ : Finite (iterHexStep G k n).1 :=
        instFiniteHexVertIter (G := G) (k := k) (n := n)
      inferInstanceAs (Finite (HexVert (iterHexStep G k n).2 k))

/-- `DecidableEq` instance on `HexVertIter G k n`, matching `[DecidableEq V]` at `n = 0`. -/
instance instDecidableEqHexVertIter {V : Type u} {G : SimpleGraph V} {k n : ℕ} [DecidableEq V] :
    DecidableEq (HexVertIter G k n) :=
  match n with
  | 0 => inferInstanceAs (DecidableEq V)
  | n + 1 =>
      let h : DecidableEq (HexVertIter G k n) :=
        instDecidableEqHexVertIter (G := G) (k := k) (n := n)
      let _ : DecidableEq (iterHexStep G k n).1 := h
      inferInstanceAs (DecidableEq (HexVert (iterHexStep G k n).2 k))

/-- `DecidableRel` instance on `(iterHexGraph G k n).Adj`, matching `[DecidableRel G.Adj]` at
`n = 0`. -/
noncomputable instance instDecidableRelIterHexGraphAdj {V : Type u} {G : SimpleGraph V} {k n : ℕ}
    [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (iterHexGraph G k n).Adj :=
  match n with
  | 0 => inferInstanceAs (DecidableRel G.Adj)
  | n + 1 =>
      let _ : DecidableEq (iterHexStep G k n).1 :=
        instDecidableEqHexVertIter (G := G) (k := k) (n := n)
      let _ : DecidableRel (iterHexStep G k n).2.Adj :=
        instDecidableRelIterHexGraphAdj (G := G) (k := k) (n := n)
      instDecidableRelHexGraphAdj (G := (iterHexStep G k n).2)

/-- `Fintype` instance on `HexVertIter G k n`, definitionally matching `[Fintype V]` at `n = 0`
and the product/sum `Fintype` on `HexVert (iterHexGraph G k n) k` at `n + 1`. -/
noncomputable instance instFintypeHexVertIter {V : Type u} {G : SimpleGraph V} {k n : ℕ}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Fintype (HexVertIter G k n) :=
  match n with
  | 0 => inferInstanceAs (Fintype V)
  | n + 1 =>
      let _ : Fintype (iterHexStep G k n).1 :=
        instFintypeHexVertIter (G := G) (k := k) (n := n)
      let _ : DecidableEq (iterHexStep G k n).1 :=
        instDecidableEqHexVertIter (G := G) (k := k) (n := n)
      let _ : DecidableRel (iterHexStep G k n).2.Adj :=
        instDecidableRelIterHexGraphAdj (G := G) (k := k) (n := n)
      inferInstanceAs (Fintype (HexVert (iterHexStep G k n).2 k))

/-- Canonical vertex equivalence `HexVertIter G k 0 ≃ V`. -/
def hexVertIterZeroEquiv : HexVertIter G k 0 ≃ V :=
  Equiv.refl V

/-- Canonical graph isomorphism `iterHexGraph G k 0 ≃g G`. -/
noncomputable def iterHexGraphZeroIso : iterHexGraph G k 0 ≃g G :=
  SimpleGraph.Iso.refl

/-- Canonical vertex equivalence `HexVertIter G k (n + 1) ≃ HexVert (iterHexGraph G k n) k`. -/
def hexVertIterSuccEquiv (n : ℕ) :
    HexVertIter G k (n + 1) ≃ HexVert (iterHexGraph G k n) k :=
  Equiv.refl _

/-- Canonical graph isomorphism `iterHexGraph G k (n + 1) ≃g hexGraph (iterHexGraph G k n) k`. -/
noncomputable def iterHexGraphSuccIso (n : ℕ) :
    iterHexGraph G k (n + 1) ≃g hexGraph (iterHexGraph G k n) k :=
  SimpleGraph.Iso.refl

/-- `HexVertIter G k n` is nonempty if and only if `V` is nonempty. -/
theorem nonempty_hexVertIter_iff (n : ℕ) : Nonempty (HexVertIter G k n) ↔ Nonempty V := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    change Nonempty (HexVert (iterHexGraph G k n) k) ↔ Nonempty V
    exact (nonempty_hexVert_iff (iterHexGraph G k n) k).trans ih

/-- `HexVertIter G k n` is nontrivial if and only if `V` is nontrivial. -/
theorem nontrivial_hexVertIter_iff (n : ℕ) : Nontrivial (HexVertIter G k n) ↔ Nontrivial V := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    change Nontrivial (HexVert (iterHexGraph G k n) k) ↔ Nontrivial V
    exact (nontrivial_hexVert_iff (iterHexGraph G k n) k).trans ih

/-- `iterHexGraph G k n` is preconnected if and only if `G` is preconnected. -/
theorem iterHexGraph_preconnected_iff (n : ℕ) :
    (iterHexGraph G k n).Preconnected ↔ G.Preconnected := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    change (hexGraph (iterHexGraph G k n) k).Preconnected ↔ G.Preconnected
    exact (hexGraph_preconnected_iff (iterHexGraph G k n) k).trans ih

/-- `iterHexGraph G k n` is connected if and only if `G` is connected. -/
theorem iterHexGraph_connected_iff (n : ℕ) :
    (iterHexGraph G k n).Connected ↔ G.Connected := by
  rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff,
    iterHexGraph_preconnected_iff, nonempty_hexVertIter_iff]

/-- `iterHexGraph G k n` is bipartite if and only if `G` is bipartite. -/
theorem iterHexGraph_isBipartite_iff (n : ℕ) :
    (iterHexGraph G k n).IsBipartite ↔ G.IsBipartite := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    change (hexGraph (iterHexGraph G k n) k).IsBipartite ↔ G.IsBipartite
    exact (hexGraph_isBipartite_iff (iterHexGraph G k n) k).trans ih

/-- Positive vertex degrees are preserved at every iteration `n` of `iterHexGraph G k n`. -/
theorem degree_pos_iterHexGraph [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (n : ℕ) (x : HexVertIter G k n) :
    0 < (iterHexGraph G k n).degree x := by
  induction n with
  | zero => exact hdeg x
  | succ n ih =>
    exact degree_pos_hexGraph_of_forall_pos (iterHexGraph G k n) k ih x

/-- On any connected graph `G` with at least two vertices, every vertex of `iterHexGraph G k n`
has positive degree. -/
theorem degree_pos_iterHexGraph_of_connected [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) [Nontrivial V] (n : ℕ) (x : HexVertIter G k n) :
    0 < (iterHexGraph G k n).degree x :=
  degree_pos_iterHexGraph G k (fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v) n x

/-- Base vertex count `Fintype.card (HexVertIter G k 0) = Fintype.card V`. -/
theorem card_hexVertIter_zero [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Fintype.card (HexVertIter G k 0) = Fintype.card V := rfl

/-- One-step vertex count recurrence for `HexVertIter G k (n + 1)`. -/
theorem card_hexVertIter_succ [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (n : ℕ) :
    Fintype.card (HexVertIter G k (n + 1)) =
      Fintype.card (HexVertIter G k n) + 4 * k * (iterHexGraph G k n).edgeFinset.card :=
  card_hexVert_eq_add_edgeFinset (iterHexGraph G k n) k

/-- Base edge count `(iterHexGraph G k 0).edgeFinset.card = G.edgeFinset.card`. -/
theorem card_edgeFinset_iterHexGraph_zero [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (iterHexGraph G k 0).edgeFinset.card = G.edgeFinset.card := rfl

/-- One-step edge count recurrence for `(iterHexGraph G k (n + 1)).edgeFinset.card`. -/
theorem card_edgeFinset_iterHexGraph_succ [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (n : ℕ) :
    (iterHexGraph G k (n + 1)).edgeFinset.card =
      (5 * k + 1) * (iterHexGraph G k n).edgeFinset.card :=
  card_edgeFinset_hexGraph (iterHexGraph G k n) k

end Iterated

end Papers.arxiv_2504_12781
