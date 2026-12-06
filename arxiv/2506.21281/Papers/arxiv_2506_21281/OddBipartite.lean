module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denise Graafsma, Bodo Manthey, Alexander
   Skopalik, "Playing Snake on a Graph", arXiv:2506.21281, https://arxiv.org/abs/2506.21281.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21281.Game
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith

/-!
# Odd-sized bipartite graphs, grid graphs, and theta subgraphs (Section 3)

This module formalizes the structural definitions and theorems of Section 3 (and Appendix B) of
Graafsma, Manthey, and Skopalik, *Playing Snake on a Graph* (`arXiv:2506.21281`):

- Rectangular grid graphs (`rectGridGraph`, `IsRectangularGridGraph`) and grid graphs
  (`intGridGraph`, `IsGridGraph`, `IsGridGraph.isBipartite`)
- Theta graphs and spanning theta subgraphs (`IsThetaBranch`, `HasSpanningTheta`)
- Lemma 3.4 (`lemma: theta win`): `snakeWinnable_of_hasSpanningTheta`
- Theorem 3.5 (`thm: odd bipartite`): `snakeWinnable_iff_hasSpanningTheta_of_bipartite_odd`
- Corollary 3.6 (`cor: odd grid graph`): `snakeWinnable_iff_hasSpanningTheta_of_grid_odd`
-/

public section

namespace Papers.arxiv_2506_21281

open SimpleGraph

/-! ### Rectangular grid graphs and grid graphs (Definitions 3.1–3.2) -/

/-- The `m × n` rectangular grid graph on `Fin m × Fin n`, where two grid points are adjacent
if and only if their Manhattan (equivalently Euclidean) distance equals `1`. -/
@[expose] def rectGridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj p q := ((p.1.val : ℤ) - q.1.val).natAbs + ((p.2.val : ℤ) - q.2.val).natAbs = 1
  symm := ⟨fun p q h ↦ by
    have h1 : ((q.1.val : ℤ) - p.1.val).natAbs = ((p.1.val : ℤ) - q.1.val).natAbs := by
      rw [← Int.natAbs_neg, neg_sub]
    have h2 : ((q.2.val : ℤ) - p.2.val).natAbs = ((p.2.val : ℤ) - q.2.val).natAbs := by
      rw [← Int.natAbs_neg, neg_sub]
    rw [h1, h2]
    exact h⟩
  loopless := ⟨fun p h ↦ by simp at h⟩

instance instDecidableRelRectGridGraphAdj (m n : ℕ) :
    DecidableRel (rectGridGraph m n).Adj :=
  fun p q ↦ inferInstanceAs
    (Decidable (((p.1.val : ℤ) - q.1.val).natAbs + ((p.2.val : ℤ) - q.2.val).natAbs = 1))

/-- The infinite integer grid graph on `ℤ × ℤ`, where `p` and `q` are adjacent if and only if
`|p.1 - q.1| + |p.2 - q.2| = 1`. -/
@[expose] def intGridGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1
  symm := ⟨fun p q h ↦ by
    have h1 : (q.1 - p.1).natAbs = (p.1 - q.1).natAbs := by rw [← Int.natAbs_neg, neg_sub]
    have h2 : (q.2 - p.2).natAbs = (p.2 - q.2).natAbs := by rw [← Int.natAbs_neg, neg_sub]
    rw [h1, h2]
    exact h⟩
  loopless := ⟨fun p h ↦ by simp at h⟩

instance instDecidableRelIntGridGraphAdj : DecidableRel intGridGraph.Adj :=
  fun p q ↦ inferInstanceAs (Decidable ((p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1))

/-- Characterization of adjacency in `intGridGraph`. -/
theorem intGridGraph_adj_iff (p q : ℤ × ℤ) :
    intGridGraph.Adj p q ↔ (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 :=
  Iff.rfl

/-- **Definition 3.1**: a graph is a rectangular grid graph if it is isomorphic to
`rectGridGraph m n` for some `m, n : ℕ`. -/
def IsRectangularGridGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m n : ℕ, Nonempty (G ≃g rectGridGraph m n)

/-- **Definition 3.2**: a graph is a grid graph if it is isomorphic to a vertex-induced subgraph
of some rectangular grid graph. -/
def IsGridGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (m n : ℕ) (S : Set (Fin m × Fin n)), Nonempty (G ≃g (rectGridGraph m n).induce S)

theorem IsRectangularGridGraph.isGridGraph {V : Type*} {G : SimpleGraph V}
    (h : IsRectangularGridGraph G) : IsGridGraph G := by
  rcases h with ⟨m, n, ⟨e⟩⟩
  refine ⟨m, n, Set.univ, ⟨e.trans ?_⟩⟩
  exact
    { toFun := fun p ↦ ⟨p, Set.mem_univ p⟩
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

theorem Iso.isGridGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsGridGraph G ↔ IsGridGraph H := by
  constructor
  · rintro ⟨m, n, S, ⟨f⟩⟩
    exact ⟨m, n, S, ⟨e.symm.trans f⟩⟩
  · rintro ⟨m, n, S, ⟨f⟩⟩
    exact ⟨m, n, S, ⟨e.trans f⟩⟩

/-- Every finite induced subgraph of `intGridGraph` is a grid graph, and conversely every
grid graph embeds as an induced subgraph of `intGridGraph`. -/
theorem isGridGraph_iff_exists_intEmbedding {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsGridGraph G ↔
      ∃ f : V ↪ ℤ × ℤ, ∀ u v : V, G.Adj u v ↔ intGridGraph.Adj (f u) (f v) := by
  constructor
  · rintro ⟨m, n, S, ⟨e⟩⟩
    refine ⟨⟨fun v ↦ ((e v).1.1.val, (e v).1.2.val), ?_⟩, ?_⟩
    · intro u v h
      have h1 : (e u).1.1.val = (e v).1.1.val := Int.ofNat.inj (congrArg Prod.fst h)
      have h2 : (e u).1.2.val = (e v).1.2.val := Int.ofNat.inj (congrArg Prod.snd h)
      apply e.injective
      apply Subtype.ext
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro u v
      simpa [rectGridGraph, intGridGraph] using (e.map_rel_iff (a := u) (b := v)).symm
  · rintro ⟨f, hf⟩
    classical
    let _ : Fintype V := Fintype.ofFinite V
    by_cases hne : Nonempty V
    · let xs : Finset ℤ := Finset.univ.image (fun v ↦ (f v).1)
      let ys : Finset ℤ := Finset.univ.image (fun v ↦ (f v).2)
      have hxs : xs.Nonempty := (Finset.univ_nonempty_iff.mpr hne).image _
      have hys : ys.Nonempty := (Finset.univ_nonempty_iff.mpr hne).image _
      let minX : ℤ := xs.min' hxs
      let maxX : ℤ := xs.max' hxs
      let minY : ℤ := ys.min' hys
      let maxY : ℤ := ys.max' hys
      let m : ℕ := (maxX - minX).toNat + 1
      let n : ℕ := (maxY - minY).toNat + 1
      have hxmin : ∀ v : V, minX ≤ (f v).1 := fun v ↦
        Finset.min'_le xs _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
      have hxmax : ∀ v : V, (f v).1 ≤ maxX := fun v ↦
        Finset.le_max' xs _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
      have hymin : ∀ v : V, minY ≤ (f v).2 := fun v ↦
        Finset.min'_le ys _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
      have hymax : ∀ v : V, (f v).2 ≤ maxY := fun v ↦
        Finset.le_max' ys _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
      let g : V → Fin m × Fin n := fun v ↦
        (⟨((f v).1 - minX).toNat, by have := hxmin v; have := hxmax v; omega⟩,
         ⟨((f v).2 - minY).toNat, by have := hymin v; have := hymax v; omega⟩)
      have hginj : Function.Injective g := by
        intro u v huv
        have h1 := congrArg (fun p : Fin m × Fin n ↦ p.1.val) huv
        have h2 := congrArg (fun p : Fin m × Fin n ↦ p.2.val) huv
        have hx : (f u).1 = (f v).1 := by
          have := hxmin u; have := hxmin v; dsimp [g] at h1; omega
        have hy : (f u).2 = (f v).2 := by
          have := hymin u; have := hymin v; dsimp [g] at h2; omega
        exact f.injective (Prod.ext hx hy)
      refine ⟨m, n, Set.range g, ⟨?_⟩⟩
      let eqv : V ≃ Set.range g := Equiv.ofInjective g hginj
      refine ⟨eqv, ?_⟩
      intro u v
      rw [hf u v]
      have hx1 : ((g u).1.val : ℤ) - ((g v).1.val : ℤ) = (f u).1 - (f v).1 := by
        have := hxmin u; have := hxmin v; dsimp [g]; omega
      have hy1 : ((g u).2.val : ℤ) - ((g v).2.val : ℤ) = (f u).2 - (f v).2 := by
        have := hymin u; have := hymin v; dsimp [g]; omega
      have hgu : (eqv u).1 = g u := rfl
      have hgv : (eqv v).1 = g v := rfl
      simp only [SimpleGraph.induce_adj, hgu, hgv, rectGridGraph, intGridGraph, hx1, hy1]
    · have : IsEmpty V := not_nonempty_iff.mp hne
      refine ⟨0, 0, ∅, ⟨?_⟩⟩
      exact
        { toFun := fun v ↦ isEmptyElim v
          invFun := fun p ↦ absurd p.2 (Set.notMem_empty _)
          left_inv := fun v ↦ isEmptyElim v
          right_inv := fun p ↦ absurd p.2 (Set.notMem_empty _)
          map_rel_iff' := fun {a _} ↦ isEmptyElim a }

/-- `intGridGraph` is bipartite via coordinate parity `(x + y) % 2`. -/
theorem intGridGraph_isBipartite : intGridGraph.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun p ↦ ⟨((p.1 + p.2) % 2).toNat, by omega⟩) ?_⟩
  intro p q hadj hEq
  have hval := congrArg Fin.val hEq
  dsimp [intGridGraph] at hadj hval
  omega

/-- Every rectangular grid graph is bipartite. -/
theorem rectGridGraph_isBipartite (m n : ℕ) : (rectGridGraph m n).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun p ↦ ⟨(p.1.val + p.2.val) % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
  intro p q hadj hEq
  have hval := congrArg Fin.val hEq
  dsimp [rectGridGraph] at hadj hval
  omega

/-- Every grid graph is bipartite. -/
theorem IsGridGraph.isBipartite {V : Type*} {G : SimpleGraph V} (h : IsGridGraph G) :
    G.IsBipartite := by
  rcases h with ⟨m, n, S, ⟨e⟩⟩
  obtain ⟨c⟩ := rectGridGraph_isBipartite m n
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ c (e v).1) ?_⟩
  intro u v hadj
  exact c.valid ((e.map_rel_iff (a := u) (b := v)).mpr hadj)

/-! ### Theta graphs and spanning theta subgraphs (Definition 3.3) -/

/-- A single branch of a theta graph between `u` and `v`: a simple path (including the length-`0`
walk when `u = v`), or a simple cycle when `u = v`. -/
@[expose] def IsThetaBranch {V : Type*} {G : SimpleGraph V} {u v : V} (P : G.Walk u v) : Prop :=
  P.IsPath ∨ ∃ h : u = v, (h ▸ P).IsCycle

/-- **Definition 3.3**: `G` contains the theta graph `Θ(p, q, r)` as a spanning subgraph:
two vertices `u, v` connected by three pairwise internally vertex-disjoint and pairwise
edge-disjoint branches of lengths `p`, `q`, `r` covering all vertices of `G`, with `u = v`
whenever one of `p, q, r` is `0`. -/
def HasSpanningTheta {V : Type*} (G : SimpleGraph V) (p q r : ℕ) : Prop :=
  ∃ (u v : V) (P₁ P₂ P₃ : G.Walk u v),
    IsThetaBranch P₁ ∧ IsThetaBranch P₂ ∧ IsThetaBranch P₃ ∧
    P₁.length = p ∧ P₂.length = q ∧ P₃.length = r ∧
    (∀ w, w ∈ P₁.support → w ∈ P₂.support → w = u ∨ w = v) ∧
    (∀ w, w ∈ P₁.support → w ∈ P₃.support → w = u ∨ w = v) ∧
    (∀ w, w ∈ P₂.support → w ∈ P₃.support → w = u ∨ w = v) ∧
    (∀ e, e ∈ P₁.edges → e ∉ P₂.edges) ∧
    (∀ e, e ∈ P₁.edges → e ∉ P₃.edges) ∧
    (∀ e, e ∈ P₂.edges → e ∉ P₃.edges) ∧
    (∀ w : V, w ∈ P₁.support ∨ w ∈ P₂.support ∨ w ∈ P₃.support)

/-- Auxiliary lemma: a simple walk of length `2` between `u` and `v` has support `[u, x, v]`
with `u ≠ v`, `x ≠ u`, `x ≠ v`, `G.Adj u x`, and `G.Adj x v`. -/
private theorem isPath_length_two_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) (hp : P.IsPath) (hlen : P.length = 2) :
    ∃ x : V, u ≠ v ∧ x ≠ u ∧ x ≠ v ∧ G.Adj u x ∧ G.Adj x v ∧ P.support = [u, x, v] := by
  cases P with
  | nil => simp at hlen
  | @cons _ x _ hux P' =>
    cases P' with
    | nil => simp at hlen
    | @cons _ w _ hxw P'' =>
      cases P'' with
      | nil =>
        have hnd : [u, x, v].Nodup := by simpa using hp.support_nodup
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        exact ⟨x, hnd.1.2, Ne.symm hnd.1.1, hnd.2.1, hux, hxw, rfl⟩
      | cons _ _ => simp at hlen

/-- Characterization of `HasSpanningTheta G (|V| - 3) 2 2`: two distinct endpoints `u ≠ v`,
two distinct common neighbors `x₁ ≠ x₂` of `u` and `v`, and a simple `u`–`v` path of length
`|V| - 3` avoiding `x₁, x₂` that spans the remaining vertices of `G`. -/
theorem hasSpanningTheta_two_two_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    HasSpanningTheta G (Fintype.card V - 3) 2 2 ↔
      ∃ (u v x₁ x₂ : V) (P : G.Walk u v),
        u ≠ v ∧ x₁ ≠ x₂ ∧ x₁ ∉ P.support ∧ x₂ ∉ P.support ∧
        P.IsPath ∧ P.length = Fintype.card V - 3 ∧
        G.Adj u x₁ ∧ G.Adj x₁ v ∧ G.Adj u x₂ ∧ G.Adj x₂ v ∧
        ∀ w : V, w ∈ P.support ∨ w = x₁ ∨ w = x₂ := by
  constructor
  · rintro ⟨u, v, P₁, P₂, P₃, hb₁, hb₂, hb₃, hl₁, hl₂, hl₃, hd12, hd13, hd23, _, _, _, hcov⟩
    have huv : u ≠ v := by
      intro hEq
      subst hEq
      rcases hb₂ with hp | ⟨hEq', hcyc⟩
      · have h0 : P₂.length = 0 := by
          cases P₂ with
          | nil => rfl
          | cons _ p' =>
            have hnd := hp.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact absurd p'.end_mem_support hnd.1
        omega
      · have h3 : 3 ≤ P₂.length := by simpa using hcyc.three_le_length
        omega
    have hP₁ : P₁.IsPath := hb₁.resolve_right (fun ⟨h, _⟩ ↦ huv h)
    have hP₂ : P₂.IsPath := hb₂.resolve_right (fun ⟨h, _⟩ ↦ huv h)
    have hP₃ : P₃.IsPath := hb₃.resolve_right (fun ⟨h, _⟩ ↦ huv h)
    obtain ⟨x₁, _, hx₁u, hx₁v, hux₁, hx₁v_adj, hsup₂⟩ := isPath_length_two_iff P₂ hP₂ hl₂
    obtain ⟨x₂, _, hx₂u, hx₂v, hux₂, hx₂v_adj, hsup₃⟩ := isPath_length_two_iff P₃ hP₃ hl₃
    have hx₁₂ : x₁ ≠ x₂ := by
      intro hEq
      have hm2 : x₁ ∈ P₂.support := by rw [hsup₂]; simp
      have hm3 : x₁ ∈ P₃.support := by rw [hsup₃, hEq]; simp
      rcases hd23 x₁ hm2 hm3 with rfl | rfl
      · exact hx₁u rfl
      · exact hx₁v rfl
    have hx₁P : x₁ ∉ P₁.support := by
      intro hm
      have hm2 : x₁ ∈ P₂.support := by rw [hsup₂]; simp
      rcases hd12 x₁ hm hm2 with rfl | rfl
      · exact hx₁u rfl
      · exact hx₁v rfl
    have hx₂P : x₂ ∉ P₁.support := by
      intro hm
      have hm3 : x₂ ∈ P₃.support := by rw [hsup₃]; simp
      rcases hd13 x₂ hm hm3 with rfl | rfl
      · exact hx₂u rfl
      · exact hx₂v rfl
    refine ⟨u, v, x₁, x₂, P₁, huv, hx₁₂, hx₁P, hx₂P, hP₁, hl₁, hux₁, hx₁v_adj, hux₂, hx₂v_adj, ?_⟩
    intro w
    rcases hcov w with h1 | h2 | h3
    · exact Or.inl h1
    · rw [hsup₂] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl
      · exact Or.inl P₁.start_mem_support
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl P₁.end_mem_support
    · rw [hsup₃] at h3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl
      · exact Or.inl P₁.start_mem_support
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl P₁.end_mem_support
  · rintro ⟨u, v, x₁, x₂, P, huv, hx₁₂, hx₁P, hx₂P, hP, hPlen, hux₁, hx₁v, hux₂, hx₂v, hcov⟩
    have hx₁u : x₁ ≠ u := fun h ↦ hx₁P (h ▸ P.start_mem_support)
    have hx₁v' : x₁ ≠ v := fun h ↦ hx₁P (h ▸ P.end_mem_support)
    have hx₂u : x₂ ≠ u := fun h ↦ hx₂P (h ▸ P.start_mem_support)
    have hx₂v' : x₂ ≠ v := fun h ↦ hx₂P (h ▸ P.end_mem_support)
    let P₂ : G.Walk u v := Walk.cons hux₁ (Walk.cons hx₁v Walk.nil)
    let P₃ : G.Walk u v := Walk.cons hux₂ (Walk.cons hx₂v Walk.nil)
    have hP₂ : P₂.IsPath := Walk.IsPath.mk' (by simp [P₂, huv, Ne.symm hx₁u, hx₁v'])
    have hP₃ : P₃.IsPath := Walk.IsPath.mk' (by simp [P₃, huv, Ne.symm hx₂u, hx₂v'])
    refine ⟨u, v, P, P₂, P₃, Or.inl hP, Or.inl hP₂, Or.inl hP₃, hPlen, rfl, rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w h1 h2
      simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at h2
      rcases h2 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd h1 hx₁P
      · exact Or.inr rfl
    · intro w h1 h3
      simp only [P₃, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at h3
      rcases h3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd h1 hx₂P
      · exact Or.inr rfl
    · intro w h2 h3
      simp only [P₂, P₃, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at h2 h3
      rcases h2 with rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases h3 with h | h | h
        · exact Or.inl h
        · exact absurd h hx₁₂
        · exact Or.inr h
      · exact Or.inr rfl
    · intro e he1 he2
      simp only [P₂, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false] at he2
      rcases he2 with rfl | rfl
      · exact hx₁P (Walk.snd_mem_support_of_mem_edges P he1)
      · exact hx₁P (Walk.fst_mem_support_of_mem_edges P he1)
    · intro e he1 he3
      simp only [P₃, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false] at he3
      rcases he3 with rfl | rfl
      · exact hx₂P (Walk.snd_mem_support_of_mem_edges P he1)
      · exact hx₂P (Walk.fst_mem_support_of_mem_edges P he1)
    · intro e he2 he3
      simp only [P₂, P₃, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false] at he2 he3
      rcases he2 with rfl | rfl <;> rcases he3 with h | h <;> simp only [Sym2.eq_iff] at h
      · rcases h with ⟨_, h12⟩ | ⟨_, hxu⟩
        · exact hx₁₂ h12
        · exact hx₁u hxu
      · rcases h with ⟨hux, _⟩ | ⟨_, h12⟩
        · exact hx₂u hux.symm
        · exact hx₁₂ h12
      · rcases h with ⟨hxu, _⟩ | ⟨h12, _⟩
        · exact hx₁u hxu
        · exact hx₁₂ h12
      · rcases h with ⟨h12, _⟩ | ⟨hxv, _⟩
        · exact hx₁₂ h12
        · exact hx₁v' hxv
    · intro w
      rcases hcov w with h | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simp [P₂]))
      · exact Or.inr (Or.inr (by simp [P₃]))

/-- Spanning `Θ(|V|-3, 2, 2)` is invariant under graph isomorphisms. -/
theorem Iso.hasSpanningTheta_two_two_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasSpanningTheta G (Fintype.card V - 3) 2 2 ↔ HasSpanningTheta H (Fintype.card W - 3) 2 2 := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [Papers.arxiv_2506_21281.hasSpanningTheta_two_two_iff,
    Papers.arxiv_2506_21281.hasSpanningTheta_two_two_iff, ← hcard]
  constructor
  · rintro ⟨u, v, x₁, x₂, P, huv, hx₁₂, hx₁P, hx₂P, hP, hPlen, hux₁, hx₁v, hux₂, hx₂v, hcov⟩
    refine ⟨e u, e v, e x₁, e x₂, P.map e.toHom, e.injective.ne huv, e.injective.ne hx₁₂, ?_, ?_,
      hP.map e.injective, by simpa using hPlen, e.map_rel_iff.mpr hux₁, e.map_rel_iff.mpr hx₁v,
      e.map_rel_iff.mpr hux₂, e.map_rel_iff.mpr hx₂v, ?_⟩
    · simp [Walk.support_map, e.injective.eq_iff, hx₁P]
    · simp [Walk.support_map, e.injective.eq_iff, hx₂P]
    · intro w
      rcases hcov (e.symm w) with h | h | h
      · left
        rw [Walk.support_map, List.mem_map]
        exact ⟨e.symm w, h, e.apply_symm_apply w⟩
      · exact Or.inr (Or.inl (by rw [← e.apply_symm_apply w, h]))
      · exact Or.inr (Or.inr (by rw [← e.apply_symm_apply w, h]))
  · rintro ⟨u, v, x₁, x₂, P, huv, hx₁₂, hx₁P, hx₂P, hP, hPlen, hux₁, hx₁v, hux₂, hx₂v, hcov⟩
    refine ⟨e.symm u, e.symm v, e.symm x₁, e.symm x₂, P.map e.symm.toHom,
      e.symm.injective.ne huv, e.symm.injective.ne hx₁₂, ?_, ?_,
      hP.map e.symm.injective, by simpa using hPlen, e.symm.map_rel_iff.mpr hux₁,
      e.symm.map_rel_iff.mpr hx₁v, e.symm.map_rel_iff.mpr hux₂, e.symm.map_rel_iff.mpr hx₂v, ?_⟩
    · simp [Walk.support_map, e.symm.injective.eq_iff, hx₁P]
    · simp [Walk.support_map, e.symm.injective.eq_iff, hx₂P]
    · intro w
      rcases hcov (e w) with h | h | h
      · left
        rw [Walk.support_map, List.mem_map]
        exact ⟨e w, h, e.symm_apply_apply w⟩
      · exact Or.inr (Or.inl (by rw [← e.symm_apply_apply w, h]))
      · exact Or.inr (Or.inr (by rw [← e.symm_apply_apply w, h]))

/-! ### Lemma 3.4: Winning on a spanning `Θ(|V|-3, 2, 2)` -/

/-- Auxiliary modular arithmetic identity for shifting along a cycle of length `m`. -/
private theorem mod_shift_step {m : ℕ} (hm : 0 < m) {a b : ℕ} (ha : a < m) (hb : b < m)
    (hne : a ≠ b) :
    (b + m - (a + 1) % m) % m + 1 = (b + m - a) % m := by
  by_cases ha1 : a + 1 < m
  · rw [Nat.mod_eq_of_lt ha1]
    by_cases hba : a < b
    · have h1 : (b + m - (a + 1)) % m = b - (a + 1) := by
        have : b + m - (a + 1) = (b - (a + 1)) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (b + m - a) % m = b - a := by
        have : b + m - a = (b - a) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (b + m - (a + 1)) % m = b + m - (a + 1) := Nat.mod_eq_of_lt (by omega)
      have h2 : (b + m - a) % m = b + m - a := Nat.mod_eq_of_lt (by omega)
      omega
  · have ham : a + 1 = m := by omega
    rw [ham, Nat.mod_self]
    have h1 : (b + m - 0) % m = b := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    have h2 : (b + m - a) % m = b + 1 := by
      have : b + m - a = b + 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Auxiliary lemma: `nextIdx = (headIdx + 1) % m` is not occupied by a `cycleSnakePos` of
strictly smaller length `ℓ < m`. -/
private theorem cycleSnakePos_next_notMem {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, G.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (headIdx : Fin m) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ < m) :
    f ⟨(headIdx.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∉
      (cycleSnakePos hm f hinj hadj headIdx ℓ hℓ1 (le_of_lt hℓm)).verts := by
  simp only [cycleSnakePos_verts, List.mem_map, List.mem_range]
  rintro ⟨j, hj, hEq⟩
  have hfin := congrArg Fin.val (hinj hEq)
  dsimp at hfin
  rw [Nat.mod_eq_of_lt (by omega : j < m)] at hfin
  by_cases hlt : headIdx.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hfin
    by_cases hsub : j ≤ headIdx.val
    · have h1 : (headIdx.val + m - j) % m = headIdx.val - j := by
        have : headIdx.val + m - j = (headIdx.val - j) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (headIdx.val + m - j) % m = headIdx.val + m - j := Nat.mod_eq_of_lt (by omega)
      omega
  · have heq : headIdx.val + 1 = m := by omega
    rw [heq, Nat.mod_self] at hfin
    have h1 : (headIdx.val + m - j) % m = headIdx.val - j := by
      have : headIdx.val + m - j = (headIdx.val - j) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Auxiliary lemma: stepping a `cycleSnakePos` of length `ℓ < m` to `nextIdx` yields
`cycleSnakePos` shifted forward by `1`. -/
private theorem cycleSnakePos_moveStep_next {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, G.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (headIdx : Fin m) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ < m)
    (hleg : (cycleSnakePos hm f hinj hadj headIdx ℓ hℓ1 (le_of_lt hℓm)).LegalMove
      (f ⟨(headIdx.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    (cycleSnakePos hm f hinj hadj headIdx ℓ hℓ1 (le_of_lt hℓm)).moveStep
      (f ⟨(headIdx.val + 1) % m, Nat.mod_lt _ (by omega)⟩) hleg =
      cycleSnakePos hm f hinj hadj
        ⟨(headIdx.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ℓ hℓ1 (le_of_lt hℓm) := by
  apply SnakePos.ext
  simp only [SnakePos.moveStep_verts, cycleSnakePos_verts]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0) with ⟨k, hk⟩
  have hdl : (List.range ℓ).dropLast = List.range k := by
    rw [hk, List.range_succ, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
      List.dropLast_singleton, List.append_nil]
  have hr : List.range ℓ = 0 :: (List.range k).map Nat.succ := by
    rw [hk, List.range_succ_eq_map]
  rw [← List.map_dropLast, hdl]
  conv_rhs => rw [hr, List.map_cons, List.map_map]
  congr 1
  · congr 1
    ext
    simp
  · apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    congr 1
    ext
    dsimp
    rw [Nat.mod_eq_of_lt (by omega : j < m), Nat.mod_eq_of_lt (by omega : j + 1 < m)]
    have hstep : ((headIdx.val + 1) % m + m - (j + 1)) % m = (headIdx.val + m - j) % m := by
      by_cases h1 : headIdx.val + 1 < m
      · rw [Nat.mod_eq_of_lt h1]
        congr 1
        omega
      · have heq : headIdx.val + 1 = m := by omega
        rw [heq, Nat.mod_self, Nat.zero_add]
        have : headIdx.val + m - j = (m - (j + 1)) + m := by omega
        rw [this, Nat.add_mod_right]
    exact hstep.symm

/-- Auxiliary lemma: eating at `nextIdx` from a `cycleSnakePos` of length `ℓ < m` yields
`cycleSnakePos` shifted forward by `1` with length `ℓ + 1`. -/
private theorem cycleSnakePos_eatStep_next {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, G.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (headIdx : Fin m) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ < m)
    (hadj' : G.Adj (cycleSnakePos hm f hinj hadj headIdx ℓ hℓ1 (le_of_lt hℓm)).head
      (f ⟨(headIdx.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hnot : f ⟨(headIdx.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∉
      (cycleSnakePos hm f hinj hadj headIdx ℓ hℓ1 (le_of_lt hℓm)).verts) :
    (cycleSnakePos hm f hinj hadj headIdx ℓ hℓ1 (le_of_lt hℓm)).eatStep
      (f ⟨(headIdx.val + 1) % m, Nat.mod_lt _ (by omega)⟩) hadj' hnot =
      cycleSnakePos hm f hinj hadj
        ⟨(headIdx.val + 1) % m, Nat.mod_lt _ (by omega)⟩ (ℓ + 1) (by omega) (by omega) := by
  apply SnakePos.ext
  simp only [SnakePos.eatStep_verts, cycleSnakePos_verts]
  have hr : List.range (ℓ + 1) = 0 :: (List.range ℓ).map Nat.succ :=
    List.range_succ_eq_map (n := ℓ)
  conv_rhs => rw [hr, List.map_cons, List.map_map]
  congr 1
  · congr 1
    ext
    simp
  · apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    congr 1
    ext
    dsimp
    rw [Nat.mod_eq_of_lt (by omega : j < m), Nat.mod_eq_of_lt (by omega : j + 1 < m)]
    have hstep : ((headIdx.val + 1) % m + m - (j + 1)) % m = (headIdx.val + m - j) % m := by
      by_cases h1 : headIdx.val + 1 < m
      · rw [Nat.mod_eq_of_lt h1]
        congr 1
        omega
      · have heq : headIdx.val + 1 = m := by omega
        rw [heq, Nat.mod_self, Nat.zero_add]
        have : headIdx.val + m - j = (m - (j + 1)) + m := by omega
        rw [this, Nat.add_mod_right]
    exact hstep.symm

/-- **Lemma 3.4 (`lemma: theta win`)**: if `G` contains `Θ(|V| - 3, 2, 2)` as a spanning
subgraph, then `G` is snake-winnable. -/
theorem snakeWinnable_of_hasSpanningTheta {V : Type*} [Fintype V] {G : SimpleGraph V}
    (htheta : HasSpanningTheta G (Fintype.card V - 3) 2 2) : SnakeWinnable G := by
  classical
  obtain ⟨u, v, x₁, x₂, P, huv, hx₁₂, hx₁P, hx₂P, hP, hPlen, hux₁, hx₁v, hux₂, hx₂v, hcov⟩ :=
    hasSpanningTheta_two_two_iff.mp htheta
  have hPcard : P.support.length = P.length + 1 := P.length_support
  have hV4 : 4 ≤ Fintype.card V := by
    have h4 : ({u, v, x₁, x₂} : Finset V).card = 4 := by
      have hx₁u : x₁ ≠ u := fun h ↦ hx₁P (h ▸ P.start_mem_support)
      have hx₁v' : x₁ ≠ v := fun h ↦ hx₁P (h ▸ P.end_mem_support)
      have hx₂u : x₂ ≠ u := fun h ↦ hx₂P (h ▸ P.start_mem_support)
      have hx₂v' : x₂ ≠ v := fun h ↦ hx₂P (h ▸ P.end_mem_support)
      simp [huv, hx₁₂, Ne.symm hx₁u, Ne.symm hx₁v', Ne.symm hx₂u, Ne.symm hx₂v']
    have hle := Finset.card_le_univ ({u, v, x₁, x₂} : Finset V)
    omega
  let m : ℕ := Fintype.card V - 1
  have hm : 3 ≤ m := by omega
  have hPsuplen : P.support.length = m - 1 := by omega
  let f : Bool → Fin m → V := fun b i ↦
    if h0 : i.val = 0 then (if b then x₂ else x₁)
    else P.support[i.val - 1]'(by omega)
  let other : Bool → V := fun b ↦ if b then x₁ else x₂
  have hf_agree : ∀ (b : Bool) (i : Fin m), i.val ≠ 0 → f b i = f (!b) i := by
    intro b i hi
    simp [f, hi]
  have hf_inj : ∀ b : Bool, Function.Injective (f b) := by
    intro b i j hEq
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [f, hi, ↓reduceDIte, hj] at hEq
      have hmem : (if b then x₂ else x₁) ∈ P.support := hEq ▸ List.getElem_mem (by omega)
      cases b
      · exact absurd hmem hx₁P
      · exact absurd hmem hx₂P
    · simp only [f, hi, ↓reduceDIte, hj] at hEq
      have hmem : (if b then x₂ else x₁) ∈ P.support := hEq.symm ▸ List.getElem_mem (by omega)
      cases b
      · exact absurd hmem hx₁P
      · exact absurd hmem hx₂P
    · simp only [f, hi, ↓reduceDIte, hj] at hEq
      have hidx := (List.Nodup.getElem_inj_iff hP.support_nodup).mp hEq
      exact Fin.ext (by omega)
  have hP0 : P.support[0]'(by omega) = u := by
    have := Walk.getVert_eq_support_getElem P (Nat.zero_le P.length)
    rw [← this]
    simp
  have hPlast : P.support[m - 2]'(by omega) = v := by
    have hEq : m - 2 = P.length := by omega
    have := Walk.getVert_eq_support_getElem P (le_of_eq hEq)
    rw [← this]
    simp [hEq]
  have hf_adj : ∀ (b : Bool) (i : Fin m),
      G.Adj (f b i) (f b ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro b i
    by_cases hi0 : i.val = 0
    · have h1 : (i.val + 1) % m = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
      have hf1 : f b ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = u := by
        have hne : (i.val + 1) % m ≠ 0 := by omega
        simp only [f, hne, ↓reduceDIte]
        have hsub : (i.val + 1) % m - 1 = 0 := by omega
        simp only [hsub, hP0]
      have hf0 : f b i = if b then x₂ else x₁ := by simp [f, hi0]
      rw [hf0, hf1]
      cases b
      · exact hux₁.symm
      · exact hux₂.symm
    · by_cases hilast : i.val + 1 = m
      · have hmod : (i.val + 1) % m = 0 := by rw [hilast, Nat.mod_self]
        have hi_eq : i.val - 1 = m - 2 := by omega
        simp only [f, hi0, ↓reduceDIte, hmod, hi_eq, hPlast]
        cases b
        · exact hx₁v.symm
        · exact hx₂v.symm
      · have hlt : i.val + 1 < m := by omega
        have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt hlt
        simp only [f, hi0, ↓reduceDIte, hmod, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have hch := List.isChain_iff_getElem.mp P.isChain_adj_support
        have hstep := hch (i.val - 1) (by omega)
        have hsub : i.val - 1 + 1 = i.val := by omega
        simpa [hsub] using hstep
  have hother_notMem : ∀ (b : Bool) (i : Fin m), f b i ≠ other b := by
    intro b i hEq
    by_cases hi : i.val = 0
    · simp only [f, hi, ↓reduceDIte, other] at hEq
      cases b
      · exact hx₁₂ hEq
      · exact hx₁₂ hEq.symm
    · simp only [f, hi, ↓reduceDIte, other] at hEq
      have hmem : (if b then x₁ else x₂) ∈ P.support := hEq ▸ List.getElem_mem (by omega)
      cases b
      · exact hx₂P hmem
      · exact hx₁P hmem
  have hmem_range_of_ne_other : ∀ (b : Bool) (w : V), w ≠ other b → ∃ i : Fin m, f b i = w := by
    intro b w hne
    rcases hcov w with hPmem | rfl | rfl
    · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hPmem
      refine ⟨⟨idx + 1, by omega⟩, ?_⟩
      simp [f, hget]
    · cases b
      · exact ⟨⟨0, by omega⟩, by simp [f]⟩
      · exact absurd rfl hne
    · cases b
      · exact absurd rfl hne
      · exact ⟨⟨0, by omega⟩, by simp [f]⟩
  have hmain : ∀ (rem : ℕ) (b : Bool) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m),
      m - ℓ = rem →
      ∀ (headIdx : Fin m) (a : V),
        a ∉ (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) headIdx ℓ hℓ1 hℓm).verts →
        SnakeWinsFrom G (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) headIdx ℓ hℓ1 hℓm) a := by
    intro rem
    induction rem with
    | zero =>
      intro b ℓ hℓ1 hℓm hrem headIdx a ha
      have hℓeq : ℓ = m := by omega
      subst hℓeq
      have ha_other : a = other b := by
        by_contra hne
        obtain ⟨i, rfl⟩ := hmem_range_of_ne_other b a hne
        apply ha
        simp only [cycleSnakePos_verts, List.mem_map, List.mem_range]
        refine ⟨(headIdx.val + m - i.val) % m, Nat.mod_lt _ (by omega), ?_⟩
        congr 1
        ext
        dsimp
        rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
        by_cases hle : i.val ≤ headIdx.val
        · have h1 : (headIdx.val + m - i.val) % m = headIdx.val - i.val := by
            have : headIdx.val + m - i.val = (headIdx.val - i.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : headIdx.val + m - (headIdx.val - i.val) = i.val + m := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have h1 : (headIdx.val + m - i.val) % m = headIdx.val + m - i.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : headIdx.val + m - (headIdx.val + m - i.val) = i.val := by omega
          rw [h2, Nat.mod_eq_of_lt i.isLt]
      subst ha_other
      let target : Fin m := ⟨m - 1, by omega⟩
      have hrot : ∀ (d : ℕ) (hIdx : Fin m),
          (target.val + m - hIdx.val) % m = d →
          SnakeWinsFrom G (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) hIdx m hℓ1 (le_refl m))
            (other b) := by
        intro d
        induction d with
        | zero =>
          intro hIdx hd
          have hIdx_eq : hIdx = target := by
            ext
            by_cases hle : hIdx.val ≤ target.val
            · have h1 : (target.val + m - hIdx.val) % m = target.val - hIdx.val := by
                have : target.val + m - hIdx.val = (target.val - hIdx.val) + m := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
            · have h1 : (target.val + m - hIdx.val) % m = target.val + m - hIdx.val :=
                Nat.mod_eq_of_lt (by omega)
              omega
          subst hIdx_eq
          have ha' : other b ∉
              (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) target m hℓ1 (le_refl m)).verts := by
            simp only [cycleSnakePos_verts, List.mem_map, List.mem_range]
            rintro ⟨j, _, hEq⟩
            exact hother_notMem b _ hEq
          have hadj_eat : G.Adj
              (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) target m hℓ1 (le_refl m)).head
              (other b) := by
            rw [cycleSnakePos_head]
            have h1 : f b target = v := by
              have hne0 : target.val ≠ 0 := by dsimp [target]; omega
              simp only [f, hne0, ↓reduceDIte]
              have hsub : target.val - 1 = m - 2 := by dsimp [target]; omega
              simp only [hsub, hPlast]
            rw [h1]
            cases b
            · exact hx₂v.symm
            · exact hx₁v.symm
          refine SnakeWinsFrom.eat ha' hadj_eat fun a' ha'' ↦ ?_
          exact SnakeWinsFrom.win (by simp [cycleSnakePos_length]; omega)
        | succ d' ihd =>
          intro hIdx hd
          have hne_t : hIdx.val ≠ target.val := by
            intro hEq
            have : (target.val + m - hIdx.val) % m = 0 := by
              rw [hEq, Nat.add_sub_cancel_left, Nat.mod_self]
            omega
          let nextIdx : Fin m := ⟨(hIdx.val + 1) % m, Nat.mod_lt _ (by omega)⟩
          have ⟨_, hleg, hmove⟩ := cycleSnakePos_gamma hm (f b) (hf_inj b) (hf_adj b) hIdx
          refine SnakeWinsFrom.move (hother_notMem b nextIdx) hleg ?_
          rw [hmove hleg]
          refine ihd nextIdx ?_
          have hstep := mod_shift_step (by omega : 0 < m) hIdx.isLt target.isLt hne_t
          dsimp [nextIdx]
          omega
      exact hrot _ headIdx rfl
    | succ r ih =>
      intro b ℓ hℓ1 hℓm hrem headIdx a ha
      have hℓlt : ℓ < m := by omega
      by_cases ha_other : a = other b
      · subst ha_other
        let target : Fin m := ⟨m - 1, by omega⟩
        have hrot : ∀ (d : ℕ) (hIdx : Fin m),
            (target.val + m - hIdx.val) % m = d →
            SnakeWinsFrom G (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1 hℓm)
              (other b) := by
          intro d
          induction d with
          | zero =>
            intro hIdx hd
            have hIdx_eq : hIdx = target := by
              ext
              by_cases hle : hIdx.val ≤ target.val
              · have h1 : (target.val + m - hIdx.val) % m = target.val - hIdx.val := by
                  have : target.val + m - hIdx.val = (target.val - hIdx.val) + m := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
              · have h1 : (target.val + m - hIdx.val) % m = target.val + m - hIdx.val :=
                  Nat.mod_eq_of_lt (by omega)
                omega
            subst hIdx_eq
            have hswitch : cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) target ℓ hℓ1 hℓm =
                cycleSnakePos hm (f (!b)) (hf_inj (!b)) (hf_adj (!b)) target ℓ hℓ1 hℓm := by
              apply SnakePos.ext
              simp only [cycleSnakePos_verts]
              apply List.map_congr_left
              intro j hj
              rw [List.mem_range] at hj
              refine hf_agree b _ ?_
              dsimp
              rw [Nat.mod_eq_of_lt (by omega : j < m)]
              have hval : (target.val + m - j) % m = m - 1 - j := by
                have : target.val + m - j = (m - 1 - j) + m := by dsimp [target]; omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
            rw [hswitch]
            have hnext0 : (⟨(target.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                ⟨0, by omega⟩ := by
              ext
              dsimp [target]
              have : m - 1 + 1 = m := by omega
              rw [this, Nat.mod_self]
            have hf0 : f (!b) ⟨(target.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = other b := by
              rw [hnext0]
              cases b <;> simp [f, other]
            have hnot : other b ∉
                (cycleSnakePos hm (f (!b)) (hf_inj (!b)) (hf_adj (!b)) target ℓ hℓ1 hℓm).verts := by
              rw [← hf0]
              exact cycleSnakePos_next_notMem hm (f (!b)) (hf_inj (!b)) (hf_adj (!b))
                target ℓ hℓ1 hℓlt
            have hadj_eat : G.Adj
                (cycleSnakePos hm (f (!b)) (hf_inj (!b)) (hf_adj (!b)) target ℓ hℓ1 hℓm).head
                (other b) := by
              rw [cycleSnakePos_head, ← hf0]
              exact hf_adj (!b) target
            refine SnakeWinsFrom.eat hnot hadj_eat fun a' ha' ↦ ?_
            have heat := cycleSnakePos_eatStep_next hm (f (!b)) (hf_inj (!b)) (hf_adj (!b))
              target ℓ hℓ1 hℓlt (by simpa [hf0] using hadj_eat) (by simpa [hf0] using hnot)
            have hEq :
                (cycleSnakePos hm (f (!b)) (hf_inj (!b)) (hf_adj (!b)) target ℓ hℓ1 hℓm).eatStep
                  (other b) hadj_eat hnot =
                cycleSnakePos hm (f (!b)) (hf_inj (!b)) (hf_adj (!b))
                  ⟨(target.val + 1) % m, Nat.mod_lt _ (by omega)⟩ (ℓ + 1)
                  (by omega) (by omega) := by
              apply SnakePos.ext
              have := congrArg SnakePos.verts heat
              simpa [SnakePos.eatStep_verts, hf0] using this
            rw [hEq] at ha' ⊢
            exact ih (!b) (ℓ + 1) (by omega) (by omega) (by omega) _ a' ha'
          | succ d' ihd =>
            intro hIdx hd
            have hne_t : hIdx.val ≠ target.val := by
              intro hEq
              have : (target.val + m - hIdx.val) % m = 0 := by
                rw [hEq, Nat.add_sub_cancel_left, Nat.mod_self]
              omega
            let nextIdx : Fin m := ⟨(hIdx.val + 1) % m, Nat.mod_lt _ (by omega)⟩
            have hnot_next := cycleSnakePos_next_notMem hm (f b) (hf_inj b) (hf_adj b)
              hIdx ℓ hℓ1 hℓlt
            have hleg : (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1 hℓm).LegalMove
                (f b nextIdx) :=
              ⟨by rw [cycleSnakePos_head]; exact hf_adj b hIdx, Or.inl hnot_next⟩
            refine SnakeWinsFrom.move (hother_notMem b nextIdx) hleg ?_
            rw [cycleSnakePos_moveStep_next hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1 hℓlt hleg]
            refine ihd nextIdx ?_
            have hstep := mod_shift_step (by omega : 0 < m) hIdx.isLt target.isLt hne_t
            dsimp [nextIdx]
            omega
        exact hrot _ headIdx rfl
      · obtain ⟨target, rfl⟩ := hmem_range_of_ne_other b a ha_other
        have hwalk : ∀ (d : ℕ) (hIdx : Fin m),
            (target.val + m - hIdx.val) % m = d →
            f b target ∉
              (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1 hℓm).verts →
            SnakeWinsFrom G (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1 hℓm)
              (f b target) := by
          intro d
          induction d with
          | zero =>
            intro hIdx hd ha'
            have hIdx_eq : hIdx = target := by
              ext
              by_cases hle : hIdx.val ≤ target.val
              · have h1 : (target.val + m - hIdx.val) % m = target.val - hIdx.val := by
                  have : target.val + m - hIdx.val = (target.val - hIdx.val) + m := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
              · have h1 : (target.val + m - hIdx.val) % m = target.val + m - hIdx.val :=
                  Nat.mod_eq_of_lt (by omega)
                omega
            subst hIdx_eq
            exfalso
            apply ha'
            have hmem := (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1 hℓm).head_mem
            rwa [cycleSnakePos_head] at hmem
          | succ d' ihd =>
            intro hIdx hd ha'
            have hne_t : hIdx.val ≠ target.val := by
              intro hEq
              have : (target.val + m - hIdx.val) % m = 0 := by
                rw [hEq, Nat.add_sub_cancel_left, Nat.mod_self]
              omega
            let nextIdx : Fin m := ⟨(hIdx.val + 1) % m, Nat.mod_lt _ (by omega)⟩
            have hstep := mod_shift_step (by omega : 0 < m) hIdx.isLt target.isLt hne_t
            by_cases hd0 : d' = 0
            · have hnext_eq : nextIdx = target := by
                ext
                have hzero : (target.val + m - nextIdx.val) % m = 0 := by
                  dsimp [nextIdx]; omega
                by_cases hle : nextIdx.val ≤ target.val
                · have h1 : (target.val + m - nextIdx.val) % m = target.val - nextIdx.val := by
                    have : target.val + m - nextIdx.val = (target.val - nextIdx.val) + m := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  omega
                · have h1 : (target.val + m - nextIdx.val) % m = target.val + m - nextIdx.val :=
                    Nat.mod_eq_of_lt (by omega)
                  omega
              have hadj_eat : G.Adj
                  (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1 hℓm).head
                  (f b target) := by
                rw [cycleSnakePos_head, ← hnext_eq]
                exact hf_adj b hIdx
              refine SnakeWinsFrom.eat ha' hadj_eat fun a' ha'' ↦ ?_
              have hEq : (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1 hℓm).eatStep
                  (f b target) hadj_eat ha' =
                  cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) nextIdx (ℓ + 1) (by omega)
                    (by omega) := by
                have hadj_n : G.Adj
                    (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1 (le_of_lt hℓlt)).head
                    (f b nextIdx) := by
                  rw [cycleSnakePos_head]; exact hf_adj b hIdx
                have hnot_n : f b nextIdx ∉
                    (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1
                      (le_of_lt hℓlt)).verts :=
                  cycleSnakePos_next_notMem hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1 hℓlt
                have heat := cycleSnakePos_eatStep_next hm (f b) (hf_inj b) (hf_adj b)
                  hIdx ℓ hℓ1 hℓlt hadj_n hnot_n
                apply SnakePos.ext
                have hv : f b nextIdx ::
                    (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1 hℓm).verts =
                    (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) nextIdx (ℓ + 1)
                      (by omega) (by omega)).verts := congrArg SnakePos.verts heat
                simpa [SnakePos.eatStep_verts, hnext_eq] using hv
              rw [hEq] at ha'' ⊢
              exact ih b (ℓ + 1) (by omega) (by omega) (by omega) nextIdx a' ha''
            · have hne_next : nextIdx ≠ target := by
                intro hEq
                have : (target.val + m - nextIdx.val) % m = 0 := by
                  rw [hEq, Nat.add_sub_cancel_left, Nat.mod_self]
                dsimp [nextIdx] at this
                omega
              have hnot_next := cycleSnakePos_next_notMem hm (f b) (hf_inj b) (hf_adj b)
                hIdx ℓ hℓ1 hℓlt
              have hleg : (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1 hℓm).LegalMove
                  (f b nextIdx) :=
                ⟨by rw [cycleSnakePos_head]; exact hf_adj b hIdx, Or.inl hnot_next⟩
              refine SnakeWinsFrom.move (fun h ↦ hne_next (hf_inj b h)) hleg ?_
              rw [cycleSnakePos_moveStep_next hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1 hℓlt hleg]
              refine ihd nextIdx (by dsimp [nextIdx]; omega) ?_
              intro hmem
              have hsub : (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b) nextIdx ℓ hℓ1 hℓm).verts =
                  f b nextIdx :: (cycleSnakePos hm (f b) (hf_inj b) (hf_adj b)
                    hIdx ℓ hℓ1 hℓm).verts.dropLast := by
                rw [← cycleSnakePos_moveStep_next hm (f b) (hf_inj b) (hf_adj b) hIdx ℓ hℓ1 hℓlt
                  hleg]
                rfl
              rw [hsub, List.mem_cons] at hmem
              rcases hmem with hEq | hmem
              · exact hne_next (hf_inj b hEq.symm)
              · exact ha' (List.dropLast_sublist _ |>.subset hmem)
        exact hwalk _ headIdx rfl ha
  rw [snakeWinnable_iff_snakeWinsFrom]
  intro a₀ a₁ hne
  by_cases ha₀ : a₀ = x₂
  · subst ha₀
    have hsingle : SnakePos.singleton G a₀ =
        cycleSnakePos hm (f true) (hf_inj true) (hf_adj true) ⟨0, by omega⟩ 1
          (le_refl 1) (by omega) := by
      rw [cycleSnakePos_one]; simp [f]
    rw [hsingle]
    refine hmain (m - 1) true 1 (le_refl 1) (by omega) rfl ⟨0, by omega⟩ a₁ ?_
    rw [← hsingle, SnakePos.singleton_verts, List.mem_singleton]
    exact hne
  · obtain ⟨i₀, hi₀⟩ := hmem_range_of_ne_other false a₀ ha₀
    have hsingle : SnakePos.singleton G a₀ =
        cycleSnakePos hm (f false) (hf_inj false) (hf_adj false) i₀ 1
          (le_refl 1) (by omega) := by
      rw [cycleSnakePos_one, hi₀]
    rw [hsingle]
    refine hmain (m - 1) false 1 (le_refl 1) (by omega) rfl i₀ a₁ ?_
    rw [← hsingle, SnakePos.singleton_verts, List.mem_singleton]
    exact hne

/-! ### Theorem 3.5 & Corollary 3.6: Odd-sized bipartite and grid graphs -/

/-- Auxiliary lemma: in a bipartite graph with partition `X ∪ Y`, a path of odd length starting
in `Y` has its last vertex in `Y` and `|l ∩ Y| = |l ∩ X| + 1`, and symmetrically for `X`. -/
private theorem bipartite_chain_counts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (hbip : ∀ u v : V, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) :
    ∀ (l : List V) (hne : l ≠ []), l.IsChain G.Adj →
      (l.head hne ∈ X →
        (Odd l.length → l.getLast hne ∈ X ∧
          (l.filter (· ∈ X)).length = (l.filter (· ∈ Y)).length + 1) ∧
        (Even l.length → l.getLast hne ∈ Y ∧
          (l.filter (· ∈ X)).length = (l.filter (· ∈ Y)).length)) ∧
      (l.head hne ∈ Y →
        (Odd l.length → l.getLast hne ∈ Y ∧
          (l.filter (· ∈ Y)).length = (l.filter (· ∈ X)).length + 1) ∧
        (Even l.length → l.getLast hne ∈ X ∧
          (l.filter (· ∈ X)).length = (l.filter (· ∈ Y)).length)) := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons a t ih =>
    intro hne hch
    cases t with
    | nil =>
      refine ⟨fun haX ↦ ?_, fun haY ↦ ?_⟩
      · simp only [List.head_cons] at haX
        have haY : a ∉ Y := fun h ↦ Finset.disjoint_left.mp hdisj haX h
        refine ⟨fun _ ↦ ⟨haX, by simp [haX, haY]⟩, fun hev ↦ by simp at hev⟩
      · simp only [List.head_cons] at haY
        have haX : a ∉ X := fun h ↦ Finset.disjoint_right.mp hdisj haY h
        refine ⟨fun _ ↦ ⟨haY, by simp [haX, haY]⟩, fun hev ↦ by simp at hev⟩
    | cons b r =>
      have ⟨hab, hcht⟩ := List.isChain_cons_cons.mp hch
      obtain ⟨ihX, ihY⟩ := ih (List.cons_ne_nil b r) hcht
      refine ⟨fun haX ↦ ?_, fun haY ↦ ?_⟩
      · simp only [List.head_cons] at haX
        have haY : a ∉ Y := fun h ↦ Finset.disjoint_left.mp hdisj haX h
        have hbY : b ∈ Y := by
          rcases hbip a b hab with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h haY
        obtain ⟨hodd_b, hev_b⟩ := ihY hbY
        have hfx : ((a :: b :: r).filter (· ∈ X)).length =
            ((b :: r).filter (· ∈ X)).length + 1 := by
          rw [List.filter_cons, decide_eq_true haX]; rfl
        have hfy : ((a :: b :: r).filter (· ∈ Y)).length = ((b :: r).filter (· ∈ Y)).length := by
          rw [List.filter_cons, decide_eq_false haY]; rfl
        refine ⟨fun hodd ↦ ?_, fun hev ↦ ?_⟩
        · have hev' : Even (b :: r).length := by
            rcases hodd with ⟨k, hk⟩
            rw [List.length_cons] at hk
            exact ⟨k, by omega⟩
          obtain ⟨hlast, hcnt⟩ := hev_b hev'
          refine ⟨by simpa using hlast, by omega⟩
        · have hodd' : Odd (b :: r).length := by
            rcases hev with ⟨k, hk⟩
            rw [List.length_cons] at hk
            exact ⟨k - 1, by omega⟩
          obtain ⟨hlast, hcnt⟩ := hodd_b hodd'
          refine ⟨by simpa using hlast, by omega⟩
      · simp only [List.head_cons] at haY
        have haX : a ∉ X := fun h ↦ Finset.disjoint_right.mp hdisj haY h
        have hbX : b ∈ X := by
          rcases hbip a b hab with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h haX
          · exact h
        obtain ⟨hodd_b, hev_b⟩ := ihX hbX
        have hfx : ((a :: b :: r).filter (· ∈ X)).length = ((b :: r).filter (· ∈ X)).length := by
          rw [List.filter_cons, decide_eq_false haX]; rfl
        have hfy : ((a :: b :: r).filter (· ∈ Y)).length =
            ((b :: r).filter (· ∈ Y)).length + 1 := by
          rw [List.filter_cons, decide_eq_true haY]; rfl
        refine ⟨fun hodd ↦ ?_, fun hev ↦ ?_⟩
        · have hev' : Even (b :: r).length := by
            rcases hodd with ⟨k, hk⟩
            rw [List.length_cons] at hk
            exact ⟨k, by omega⟩
          obtain ⟨hlast, hcnt⟩ := hev_b hev'
          refine ⟨by simpa using hlast, by omega⟩
        · have hodd' : Odd (b :: r).length := by
            rcases hev with ⟨k, hk⟩
            rw [List.length_cons] at hk
            exact ⟨k - 1, by omega⟩
          obtain ⟨hlast, hcnt⟩ := hodd_b hodd'
          refine ⟨by simpa using hlast, by omega⟩

/-- Auxiliary lemma: when `2 ≤ S.length`, the new tail of `S.moveStep v hleg` is adjacent to
the old tail `S.tail`. -/
theorem SnakePos.moveStep_tail_adj_tail {V : Type*} {G : SimpleGraph V} {S : SnakePos G}
    (h2 : 2 ≤ S.length) {v : V} (hleg : S.LegalMove v) :
    G.Adj (S.moveStep v hleg).tail S.tail := by
  have hSlen : S.verts.length = S.length := rfl
  have hdl_len : S.verts.dropLast.length = S.length - 1 := by
    rw [List.length_dropLast, hSlen]
  have hdl_ne : S.verts.dropLast ≠ [] := by
    intro h
    rw [h, List.length_nil] at hdl_len
    omega
  have htail_eq : (S.moveStep v hleg).tail = S.verts.dropLast.getLast hdl_ne := by
    rw [SnakePos.tail_eq_getLast]
    simp [SnakePos.moveStep_verts, List.getLast_cons hdl_ne]
  rw [htail_eq]
  have hsplit : S.verts.dropLast ++ [S.tail] = S.verts := List.dropLast_append_getLast S.nonempty
  have hch : (S.verts.dropLast ++ [S.tail]).IsChain G.Adj := hsplit.symm ▸ S.isChain
  have hch_idx := List.isChain_iff_getElem.mp hch
  have hstep := hch_idx (S.verts.dropLast.length - 1) (by simp; omega)
  have hleft : (S.verts.dropLast ++ [S.tail])[S.verts.dropLast.length - 1]'(by simp) =
      S.verts.dropLast.getLast hdl_ne := by
    rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
  have hright : (S.verts.dropLast ++ [S.tail])[S.verts.dropLast.length - 1 + 1]'(by simp; omega) =
      S.tail := by
    have hidx : S.verts.dropLast.length - 1 + 1 = S.verts.dropLast.length := by omega
    simp only [hidx]
    rw [List.getElem_append_right (le_refl _)]
    simp
  rwa [hleft, hright] at hstep

/-- Auxiliary lemma: `S.tail` is unoccupied after `S.moveStep v hleg` whenever `v ≠ S.tail`. -/
theorem SnakePos.tail_notMem_moveStep {V : Type*} {G : SimpleGraph V} {S : SnakePos G}
    {v : V} (hleg : S.LegalMove v) (hne : v ≠ S.tail) :
    S.tail ∉ (S.moveStep v hleg).verts := by
  simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
  refine ⟨Ne.symm hne, ?_⟩
  have hsplit : S.verts.dropLast ++ [S.tail] = S.verts := List.dropLast_append_getLast S.nonempty
  have hnd : (S.verts.dropLast ++ [S.tail]).Nodup := hsplit.symm ▸ S.nodup
  rw [List.nodup_append] at hnd
  intro hmem
  exact hnd.2.2 S.tail hmem S.tail (List.mem_singleton_self _) rfl

/-- Auxiliary lemma: if `S` has length `|V| - 2` and two distinct unoccupied vertices `x₁, x₂`
are both adjacent to `S.head` and `S.tail`, then `G` has a spanning `Θ(|V| - 3, 2, 2)`. -/
private theorem hasSpanningTheta_of_snakePos_two_left {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : SnakePos G} (hcard : 5 ≤ Fintype.card V)
    (hlen : S.length = Fintype.card V - 2)
    {x₁ x₂ : V} (hx₁₂ : x₁ ≠ x₂) (hx₁ : x₁ ∉ S.verts) (hx₂ : x₂ ∉ S.verts)
    (h1h : G.Adj S.head x₁) (h1t : G.Adj S.tail x₁)
    (h2h : G.Adj S.head x₂) (h2t : G.Adj S.tail x₂) :
    HasSpanningTheta G (Fintype.card V - 3) 2 2 := by
  classical
  rw [hasSpanningTheta_two_two_iff]
  have hht : S.head ≠ S.tail := by
    intro hEq
    have := S.head_eq_tail_iff.mp hEq
    omega
  refine ⟨S.head, S.tail, x₁, x₂, S.toWalk, hht, hx₁₂,
    by rwa [S.toWalk_support], by rwa [S.toWalk_support], S.toWalk_isPath,
    by have := S.toWalk_length; omega, h1h, h1t.symm, h2h, h2t.symm, ?_⟩
  intro w
  rw [S.toWalk_support]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hwS, hwx₁, hwx₂⟩
  have hsub : insert x₁ (insert x₂ (insert w S.verts.toFinset)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hcard_le := Finset.card_le_card hsub
  have hw_notMem : w ∉ S.verts.toFinset := by simpa using hwS
  have hx₂_notMem : x₂ ∉ insert w S.verts.toFinset := by simp [Ne.symm hwx₂, hx₂]
  have hx₁_notMem : x₁ ∉ insert x₂ (insert w S.verts.toFinset) := by
    simp [hx₁₂, Ne.symm hwx₁, hx₁]
  rw [Finset.card_insert_of_notMem hx₁_notMem, Finset.card_insert_of_notMem hx₂_notMem,
    Finset.card_insert_of_notMem hw_notMem, List.toFinset_card_of_nodup S.nodup,
    Finset.card_univ] at hcard_le
  change S.length + 1 + 1 + 1 ≤ Fintype.card V at hcard_le
  omega

/-- Auxiliary lemma: if `S.length = |V| - 2`, `a ∉ S.verts`, `u ∉ S.verts`, `u ≠ a`, then
every unoccupied vertex `z ∉ S.verts` equals `a` or `u`. -/
private theorem eq_or_eq_of_length_sub_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : SnakePos G} (hlen : S.length = Fintype.card V - 2)
    {a u z : V} (ha : a ∉ S.verts) (hu : u ∉ S.verts) (hua : u ≠ a) (hz : z ∉ S.verts) :
    z = a ∨ z = u := by
  classical
  by_contra hnot
  push Not at hnot
  have hsub : insert z (insert u (insert a S.verts.toFinset)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2, hz]),
    Finset.card_insert_of_notMem (by simp [hua, hu]),
    Finset.card_insert_of_notMem (by simp [ha]),
    List.toFinset_card_of_nodup S.nodup, Finset.card_univ] at hle
  change S.length + 1 + 1 + 1 ≤ Fintype.card V at hle
  omega

/-- Auxiliary lemma: if `S.length = |V| - 1` and `u ∉ S.verts`, then every unoccupied vertex
equals `u`. -/
private theorem eq_of_length_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : SnakePos G} (hlen : S.length = Fintype.card V - 1)
    {u z : V} (hu : u ∉ S.verts) (hz : z ∉ S.verts) : z = u := by
  classical
  by_contra hne
  have hsub : insert z (insert u S.verts.toFinset) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hne, hz]),
    Finset.card_insert_of_notMem (by simp [hu]),
    List.toFinset_card_of_nodup S.nodup, Finset.card_univ] at hle
  change S.length + 1 + 1 ≤ Fintype.card V at hle
  omega

/-- **Theorem 3.5 (`thm: odd bipartite`)**: an odd-sized bipartite graph `G` with `|V| ≥ 3`
is snake-winnable if and only if `Θ(|V| - 3, 2, 2)` is a spanning subgraph of `G`. -/
theorem snakeWinnable_iff_hasSpanningTheta_of_bipartite_odd {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) (hodd : Odd (Fintype.card V))
    (hcard : 3 ≤ Fintype.card V) :
    SnakeWinnable G ↔ HasSpanningTheta G (Fintype.card V - 3) 2 2 := by
  classical
  refine ⟨fun hwin ↦ ?_, snakeWinnable_of_hasSpanningTheta⟩
  by_contra hnotTheta
  obtain ⟨c⟩ := hbip
  let A : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let B : Finset V := Finset.univ.filter fun v ↦ c v = 1
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
    have hlt := x.isLt
    have h2 : x.val = 0 ∨ x.val = 1 := by omega
    rcases h2 with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hA hB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    rw [hA] at hB
    exact absurd hB (by decide)
  have hAB_cov : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hfin2 (c v)
  have hAB_adj : ∀ u v : V, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
    intro u v hadj
    have hne := c.valid hadj
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hfin2 (c u) with hu | hu <;> rcases hfin2 (c v) with hv | hv
    · exact absurd (hu.trans hv.symm) hne
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact absurd (hu.trans hv.symm) hne
  have hex_XY : ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ Y.card ≤ X.card ∧
      ∀ u v : V, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X) := by
    by_cases hle : B.card ≤ A.card
    · exact ⟨A, B, hAB_disj, hAB_cov, hle, hAB_adj⟩
    · refine ⟨B, A, hAB_disj.symm, by rw [Finset.union_comm]; exact hAB_cov, by omega, ?_⟩
      intro u v hadj
      exact (hAB_adj u v hadj).symm
  obtain ⟨X, Y, hdisj, hcov, hYX, hadjXY⟩ := hex_XY
  have hsum : X.card + Y.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
  have hcov_pt : ∀ v : V, v ∈ X ∨ v ∈ Y := fun v ↦
    Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ v)
  have hno_adj_X : ∀ u v : V, u ∈ X → v ∈ X → ¬ G.Adj u v := by
    intro u v hu hv hadj
    rcases hadjXY u v hadj with ⟨_, h⟩ | ⟨h, _⟩
    · exact Finset.disjoint_left.mp hdisj hv h
    · exact Finset.disjoint_left.mp hdisj hu h
  have hno_adj_Y : ∀ u v : V, u ∈ Y → v ∈ Y → ¬ G.Adj u v := by
    intro u v hu hv hadj
    rcases hadjXY u v hadj with ⟨h, _⟩ | ⟨_, h⟩
    · exact Finset.disjoint_left.mp hdisj h hu
    · exact Finset.disjoint_left.mp hdisj h hv
  by_cases himb : 1 < (X.card : ℤ) - (Y.card : ℤ)
  · exact not_snakeWinnable_of_bipartite_imbalance hdisj hcov hadjXY
      (lt_of_lt_of_le himb (le_abs_self _)) hwin
  have hXY_eq : X.card = Y.card + 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  by_cases hV3 : Fintype.card V = 3
  · have hX2 : X.card = 2 := by omega
    have hY1 : Y.card = 1 := by omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hY1
    obtain ⟨x₁, x₂, _, hX_eq⟩ := Finset.card_eq_two.mp hX2
    have hx₁X : x₁ ∈ X := by rw [hX_eq]; simp
    have hyY : y ∈ Y := by rw [hy_eq]; simp
    by_cases hadj1 : G.Adj x₁ y
    · have hdeg1 : G.degree x₁ = 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnb : G.neighborFinset x₁ = {y} := by
          ext z
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hz
            rcases hadjXY x₁ z hz with ⟨_, hzY⟩ | ⟨hx₁Y, _⟩
            · rw [hy_eq, Finset.mem_singleton] at hzY; exact hzY
            · exact absurd hx₁Y (Finset.disjoint_left.mp hdisj hx₁X)
          · rintro rfl; exact hadj1
        rw [hnb, Finset.card_singleton]
      exact not_snakeWinnable_of_degree_one hcard hdeg1 hwin
    · refine not_snakeWinnable_of_no_hamPath (by omega) ?_ hwin
      intro u v p hp
      have hlen : p.length = 2 := by
        have := hp.length_eq
        omega
      have hx₁_mem : x₁ ∈ p.support := hp.mem_support x₁
      have hex_adj : ∃ w : V, G.Adj x₁ w := by
        cases p with
        | nil => simp at hlen
        | @cons _ v₁ _ huv₁ p' =>
          cases p' with
          | nil => simp at hlen
          | @cons _ v₂ _ hv₁₂ p'' =>
            cases p'' with
            | nil =>
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hx₁_mem
              rcases hx₁_mem with rfl | rfl | rfl
              · exact ⟨v₁, huv₁⟩
              · exact ⟨u, huv₁.symm⟩
              · exact ⟨v₁, hv₁₂.symm⟩
            | cons _ _ => simp at hlen
      obtain ⟨w, hw⟩ := hex_adj
      rcases hadjXY x₁ w hw with ⟨_, hwY⟩ | ⟨hx₁Y, _⟩
      · rw [hy_eq, Finset.mem_singleton] at hwY
        exact hadj1 (hwY ▸ hw)
      · exact absurd hx₁Y (Finset.disjoint_left.mp hdisj hx₁X)
  have hV5 : 5 ≤ Fintype.card V := by
    rcases hodd with ⟨k, hk⟩
    omega
  refine not_snakeWinnable_of_barrier (L := Fintype.card V - 3) (by omega) (by omega) ?_ hwin
  intro S₀ hS₀len
  have hS₀_even : Even S₀.length := by
    rcases hodd with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have hS₀_Y_count : (S₀.verts.filter (· ∈ Y)).length = Y.card - 1 := by
    have htot :
        (S₀.verts.filter (· ∈ X)).length + (S₀.verts.filter (· ∈ Y)).length = S₀.length := by
      have hpart :=
        List.length_eq_length_filter_add (l := S₀.verts) (f := fun v ↦ decide (v ∈ X))
      have hfilt : S₀.verts.filter (fun v ↦ !decide (v ∈ X)) = S₀.verts.filter (· ∈ Y) := by
        apply List.filter_congr
        intro v _
        rcases hcov_pt v with hvX | hvY
        · have hvY : v ∉ Y := fun h ↦ Finset.disjoint_left.mp hdisj hvX h
          simp [hvX, hvY]
        · have hvX : v ∉ X := fun h ↦ Finset.disjoint_right.mp hdisj hvY h
          simp [hvX, hvY]
      rw [← hfilt]
      exact hpart.symm
    obtain ⟨hX, hY⟩ := bipartite_chain_counts hdisj hadjXY S₀.verts S₀.nonempty S₀.isChain
    rcases hcov_pt S₀.head with hhX | hhY
    · have heq := (hX hhX).2 hS₀_even |>.2
      omega
    · have heq := (hY hhY).2 hS₀_even |>.2
      omega
  have hex_y : ∃ y ∈ Y, y ∉ S₀.verts := by
    have hsub : (S₀.verts.filter (· ∈ Y)).toFinset ⊆ Y := by
      intro v hv
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hv
      exact hv.2
    have hlt : (S₀.verts.filter (· ∈ Y)).toFinset.card < Y.card := by
      rw [List.toFinset_card_of_nodup (S₀.nodup.filter _), hS₀_Y_count]
      omega
    obtain ⟨y, hyY, hyNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨y, hyY, fun hmem ↦ hyNot ?_⟩
    simp [hmem, hyY]
  obtain ⟨y₀, hy₀Y, hy₀Not⟩ := hex_y
  refine ⟨y₀, hy₀Not, ?_⟩
  refine not_snakeWinsFrom_of_invariant
    (P := fun T a ↦ T.length = Fintype.card V - 3 ∧ a ∈ Y ∧ a ∉ T.verts)
    (fun T _ hP ↦ by omega)
    (fun T a ha hadj hP ↦ ?_)
    (fun T a v hva hleg hP ↦ ⟨by simpa using hP.1, hP.2.1, by
      simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
      exact ⟨Ne.symm hva, fun h ↦ hP.2.2 (List.dropLast_sublist _ |>.subset h)⟩⟩)
    ⟨hS₀len, hy₀Y, hy₀Not⟩
  let T₁ := T.eatStep a hadj ha
  have hT₁len : T₁.length = Fintype.card V - 2 := by simp [T₁, hP.1]; omega
  have hT₁odd : Odd T₁.length := by
    rcases hodd with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have hT₁head : T₁.head ∈ Y := by simpa [T₁] using hP.2.1
  obtain ⟨hT₁tail, hT₁cnt⟩ :=
    ((bipartite_chain_counts hdisj hadjXY T₁.verts T₁.nonempty T₁.isChain).2 hT₁head).1 hT₁odd
  have hT₁tot :
      (T₁.verts.filter (· ∈ X)).length + (T₁.verts.filter (· ∈ Y)).length = T₁.length := by
    have hpart :=
      List.length_eq_length_filter_add (l := T₁.verts) (f := fun v ↦ decide (v ∈ X))
    have hfilt : T₁.verts.filter (fun v ↦ !decide (v ∈ X)) = T₁.verts.filter (· ∈ Y) := by
      apply List.filter_congr
      intro v _
      rcases hcov_pt v with hvX | hvY
      · have hvY : v ∉ Y := fun h ↦ Finset.disjoint_left.mp hdisj hvX h
        simp [hvX, hvY]
      · have hvX : v ∉ X := fun h ↦ Finset.disjoint_right.mp hdisj hvY h
        simp [hvX, hvY]
    rw [← hfilt]
    exact hpart.symm
  have hdiff_card : (X \ T₁.verts.toFinset).card = 2 := by
    have hsub : (T₁.verts.filter (· ∈ X)).toFinset = X ∩ T₁.verts.toFinset := by
      ext v; simp [and_comm]
    have hinter : (X ∩ T₁.verts.toFinset).card = X.card - 2 := by
      rw [← hsub, List.toFinset_card_of_nodup (T₁.nodup.filter _)]
      omega
    have := Finset.card_sdiff_add_card_inter X T₁.verts.toFinset
    omega
  obtain ⟨x₁, x₂, hx₁₂, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff_card
  have hx₁_mem : x₁ ∈ X \ T₁.verts.toFinset := by rw [hdiff_eq]; simp
  have hx₂_mem : x₂ ∈ X \ T₁.verts.toFinset := by rw [hdiff_eq]; simp
  have hx₁X : x₁ ∈ X := (Finset.mem_sdiff.mp hx₁_mem).1
  have hx₁Not : x₁ ∉ T₁.verts := by simpa using (Finset.mem_sdiff.mp hx₁_mem).2
  have hx₂X : x₂ ∈ X := (Finset.mem_sdiff.mp hx₂_mem).1
  have hx₂Not : x₂ ∉ T₁.verts := by simpa using (Finset.mem_sdiff.mp hx₂_mem).2
  have hchoose : ∃ a₁ u₁ : V, a₁ ∈ X ∧ u₁ ∈ X ∧ a₁ ∉ T₁.verts ∧ u₁ ∉ T₁.verts ∧ u₁ ≠ a₁ ∧
      ¬ (G.Adj T₁.head a₁ ∧ G.Adj T₁.tail a₁) := by
    by_cases h1 : G.Adj T₁.head x₁ ∧ G.Adj T₁.tail x₁
    · by_cases h2 : G.Adj T₁.head x₂ ∧ G.Adj T₁.tail x₂
      · exfalso
        exact hnotTheta (hasSpanningTheta_of_snakePos_two_left hV5 hT₁len hx₁₂ hx₁Not hx₂Not
          h1.1 h1.2 h2.1 h2.2)
      · exact ⟨x₂, x₁, hx₂X, hx₁X, hx₂Not, hx₁Not, hx₁₂, h2⟩
    · exact ⟨x₁, x₂, hx₁X, hx₂X, hx₁Not, hx₂Not, hx₁₂.symm, h1⟩
  obtain ⟨a₁, u₁, ha₁X, hu₁X, ha₁Not, hu₁Not, hu₁a₁, hnotBoth⟩ := hchoose
  refine ⟨a₁, ha₁Not, ?_⟩
  let Q : SnakePos G → V → Prop := fun U a' ↦
    U.length = Fintype.card V - 2 ∧ a' ∈ X ∧ a' ∉ U.verts ∧
      ((U.head ∈ Y ∧ U.tail ∈ Y ∧ (∃ u, u ∉ U.verts ∧ u ≠ a' ∧ u ∈ X) ∧
          ¬ (G.Adj U.head a' ∧ G.Adj U.tail a')) ∨
       (U.head ∈ X ∧ U.tail ∈ X ∧ (∃ u, u ∉ U.verts ∧ u ≠ a' ∧ u ∈ Y ∧ G.Adj u U.tail)))
  refine not_snakeWinsFrom_of_invariant Q (fun U _ hQ ↦ by omega) ?_ ?_
    ⟨hT₁len, ha₁X, ha₁Not, Or.inl ⟨hT₁head, hT₁tail, ⟨u₁, hu₁Not, hu₁a₁, hu₁X⟩, hnotBoth⟩⟩
  · intro U a' ha' hadj hQ
    rcases hQ with ⟨hUlen, ha'X, _, hbranch⟩
    rcases hbranch with ⟨_, _, ⟨u, huNot, hua', huX⟩, hnotB⟩ | ⟨hheadX, _, _⟩
    · have hnotTail : ¬ G.Adj U.tail a' := fun ht ↦ hnotB ⟨hadj, ht⟩
      let U' := U.eatStep a' hadj ha'
      have huNot' : u ∉ U'.verts := by
        simp only [U', SnakePos.eatStep_verts, List.mem_cons, not_or]
        exact ⟨hua', huNot⟩
      refine ⟨u, huNot', not_snakeWinsFrom_of_stuck (by simp [hUlen]; omega) fun z hz ↦ ?_⟩
      rcases hz.2 with hzNot | ⟨_, hztail⟩
      · have hzu : z = u := eq_of_length_sub_one (by simp [U', hUlen]; omega) huNot' hzNot
        subst hzu
        exact hno_adj_X a' z ha'X huX (by simpa [U'] using hz.1)
      · have hzt : z = U.tail := by simpa [U'] using hztail
        subst hzt
        have h1 : G.Adj a' U.tail := by simpa [U'] using hz.1
        exact hnotTail h1.symm
    · exact absurd hadj (hno_adj_X U.head a' hheadX ha'X)
  · intro U a' z hza' hleg hQ
    rcases hQ with ⟨hUlen, ha'X, ha'Not, hbranch⟩
    have h2 : 2 ≤ U.length := by omega
    have htail_adj := U.moveStep_tail_adj_tail h2 hleg
    rcases hbranch with ⟨hhY, htY, ⟨u, huNot, hua', huX⟩, _⟩ |
        ⟨hhX, htX, ⟨u, huNot, hua', huY, huTail⟩⟩
    · have hzNot : z ∉ U.verts := by
        rcases hleg.2 with h | ⟨_, rfl⟩
        · exact h
        · exact absurd hleg.1 (hno_adj_Y U.head U.tail hhY htY)
      have hzu : z = u := by
        rcases eq_or_eq_of_length_sub_two hUlen ha'Not huNot hua' hzNot with rfl | rfl
        · exact absurd rfl hza'
        · rfl
      subst hzu
      have htail_not : U.tail ∉ (U.moveStep z hleg).verts :=
        U.tail_notMem_moveStep hleg (fun h ↦ huNot (h ▸ U.tail_mem))
      have htail_ne_a' : U.tail ≠ a' := fun h ↦ ha'Not (h ▸ U.tail_mem)
      have ha'Not' : a' ∉ (U.moveStep z hleg).verts := by
        simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
        exact ⟨Ne.symm hza', fun h ↦ ha'Not (List.dropLast_sublist _ |>.subset h)⟩
      have hnewTailX : (U.moveStep z hleg).tail ∈ X := by
        rcases hadjXY _ _ htail_adj with ⟨h, _⟩ | ⟨hY, _⟩
        · exact h
        · exact absurd htail_adj (hno_adj_Y _ _ hY htY)
      refine ⟨by simpa using hUlen, ha'X, ha'Not', Or.inr ?_⟩
      exact ⟨by simpa using huX, hnewTailX, ⟨U.tail, htail_not, htail_ne_a', htY, htail_adj.symm⟩⟩
    · have hzNot : z ∉ U.verts := by
        rcases hleg.2 with h | ⟨_, rfl⟩
        · exact h
        · exact absurd hleg.1 (hno_adj_X U.head U.tail hhX htX)
      have hzu : z = u := by
        rcases eq_or_eq_of_length_sub_two hUlen ha'Not huNot hua' hzNot with rfl | rfl
        · exact absurd rfl hza'
        · rfl
      subst hzu
      have htail_not : U.tail ∉ (U.moveStep z hleg).verts :=
        U.tail_notMem_moveStep hleg (fun h ↦ huNot (h ▸ U.tail_mem))
      have htail_ne_a' : U.tail ≠ a' := fun h ↦ ha'Not (h ▸ U.tail_mem)
      have ha'Not' : a' ∉ (U.moveStep z hleg).verts := by
        simp only [SnakePos.moveStep_verts, List.mem_cons, not_or]
        exact ⟨Ne.symm hza', fun h ↦ ha'Not (List.dropLast_sublist _ |>.subset h)⟩
      have hnewTailY : (U.moveStep z hleg).tail ∈ Y := by
        rcases hadjXY _ _ htail_adj with ⟨hX, _⟩ | ⟨h, _⟩
        · exact absurd htail_adj (hno_adj_X _ _ hX htX)
        · exact h
      refine ⟨by simpa using hUlen, ha'X, ha'Not', Or.inl ?_⟩
      refine ⟨by simpa using huY, hnewTailY, ⟨U.tail, htail_not, htail_ne_a', htX⟩, ?_⟩
      rintro ⟨hha', hta'⟩
      exact hnotTheta (hasSpanningTheta_of_snakePos_two_left hV5 (by simpa using hUlen)
        htail_ne_a'.symm ha'Not' htail_not hha' hta'
        (by simpa using huTail) htail_adj)

/-- **Corollary 3.6 (`cor: odd grid graph`)**: an odd-sized grid graph `G` with `|V| ≥ 3` is
snake-winnable if and only if `Θ(|V| - 3, 2, 2)` is a spanning subgraph of `G`. -/
theorem snakeWinnable_iff_hasSpanningTheta_of_grid_odd {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hgrid : IsGridGraph G) (hodd : Odd (Fintype.card V))
    (hcard : 3 ≤ Fintype.card V) :
    SnakeWinnable G ↔ HasSpanningTheta G (Fintype.card V - 3) 2 2 :=
  snakeWinnable_iff_hasSpanningTheta_of_bipartite_odd hgrid.isBipartite hodd hcard

/-! ### Non-vacuity witnesses -/

/-- The `3 × 3` rectangular grid graph has `Θ(6, 2, 2)` as a spanning subgraph (joint non-vacuity
witness for `IsRectangularGridGraph`, `IsGridGraph`, `HasSpanningTheta`, Lemma 3.4, Theorem 3.5,
and Corollary 3.6). -/
theorem hasSpanningTheta_rectGridGraph_3_3 :
    HasSpanningTheta (rectGridGraph 3 3) (Fintype.card (Fin 3 × Fin 3) - 3) 2 2 := by
  rw [hasSpanningTheta_two_two_iff]
  let p0 : Fin 3 × Fin 3 := (1, 0)
  let p1 : Fin 3 × Fin 3 := (0, 0)
  let p2 : Fin 3 × Fin 3 := (0, 1)
  let p3 : Fin 3 × Fin 3 := (0, 2)
  let p4 : Fin 3 × Fin 3 := (1, 2)
  let p5 : Fin 3 × Fin 3 := (2, 2)
  let p6 : Fin 3 × Fin 3 := (2, 1)
  let x₁ : Fin 3 × Fin 3 := (2, 0)
  let x₂ : Fin 3 × Fin 3 := (1, 1)
  let P : (rectGridGraph 3 3).Walk p0 p6 :=
    Walk.cons (v := p1) (by decide)
      (Walk.cons (v := p2) (by decide)
        (Walk.cons (v := p3) (by decide)
          (Walk.cons (v := p4) (by decide)
            (Walk.cons (v := p5) (by decide)
              (Walk.cons (v := p6) (by decide) Walk.nil)))))
  refine ⟨p0, p6, x₁, x₂, P, by decide, by decide, by decide, by decide,
    Walk.IsPath.mk' (by decide), rfl, by decide, by decide, by decide, by decide, ?_⟩
  intro ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

/-- The `3 × 3` rectangular grid graph is snake-winnable. -/
theorem snakeWinnable_rectGridGraph_3_3 : SnakeWinnable (rectGridGraph 3 3) :=
  snakeWinnable_of_hasSpanningTheta hasSpanningTheta_rectGridGraph_3_3

end Papers.arxiv_2506_21281
