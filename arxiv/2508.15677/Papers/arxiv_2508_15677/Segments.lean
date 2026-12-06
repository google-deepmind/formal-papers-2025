module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjana Kundu, Katharina Mueller,
   "Understanding ramification of branched {$\mathbb{Z}_p$}-covers", arXiv:2508.15677,
   https://arxiv.org/abs/2508.15677. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Combinatorics.Graph.Serre.Multigraph
public import TauCeti.Combinatorics.Graph.Serre.Path.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Serre.SpanningTree
import TauCeti.Combinatorics.Graph.Serre.Tree

/-!
# Admissible Paths, Pair Subgraphs, and Overlap Graphs

This module develops the foundational graph-theoretic machinery for segment decompositions of Serre
multigraphs equipped with a subset `R` of ramified vertices:

1. **Tail vertices and path operations**: degree-one unramified vertices (`IsTailVertex`,
   `IsTailFree`), ordered vertex and internal-vertex lists (`Path.vertices`,
   `Path.internalVertices`), undirected edge sets (`Path.edgeSet`), prefix/suffix decomposition at
   first hits (`Path.exists_first_mem_vertices`, `Path.exists_first_mem_internalVertices`), and
   simple subpath extraction (`Path.exists_simple_subpath`).
2. **Admissible paths**: open admissible paths (`IsOpenAdmissiblePath`) between distinct ramified
   vertices, closed admissible paths (`IsClosedAdmissiblePath`) at a ramified vertex, adjacency
   (`AreAdjacentRamified`, `IsSelfAdjacentRamified`), and admissible edge coverage
   (`HasAdmissibleEdgeCoverage`).
3. **Pair subgraphs and overlap graphs**: the pair subgraph `pairAdmissibleSubgraph`, the pair
   overlap graph `pairOverlapGraph`, the closed overlap graph `closedOverlapGraph`, the total
   overlap graph `totalOverlapGraph`, weak segment decompositions (`HasWeakSegmentDecomposition`),
   and internal-vertex and edge disjointness across distinct overlap components and endpoint pairs.
-/

public section

namespace Papers.arxiv_2508_15677

open TauCeti

section TailsAndPaths

/-- An unramified vertex `u ∉ R` is a tail vertex if it has a unique neighbour `v ≠ u`, no loop,
and a unique undirected edge between `u` and `v`. -/
@[expose] def IsTailVertex (Γ : SerreGraph) (R : Set Γ.V) (u : Γ.V) : Prop :=
  u ∉ R ∧ ∃ v : Γ.V, v ≠ u ∧ (∀ d : Γ.E, Γ.src d = u → Γ.tgt d = v) ∧
    ∃! q : Γ.Edge, Γ.edgeEnds q = s(u, v)

/-- A graph `(Γ, R)` is tail-free if it has no tail vertices. -/
@[expose] def IsTailFree (Γ : SerreGraph) (R : Set Γ.V) : Prop :=
  ∀ u, ¬ IsTailVertex Γ R u

theorem isTailVertex_iff (Γ : SerreGraph) (R : Set Γ.V) (u : Γ.V) :
    IsTailVertex Γ R u ↔
      u ∉ R ∧ ∃ v : Γ.V, v ≠ u ∧ (∀ d : Γ.E, Γ.src d = u → Γ.tgt d = v) ∧
        ∃! q : Γ.Edge, Γ.edgeEnds q = s(u, v) := Iff.rfl

theorem isTailFree_iff (Γ : SerreGraph) (R : Set Γ.V) :
    IsTailFree Γ R ↔ ∀ u, ¬ IsTailVertex Γ R u := Iff.rfl

/-- A vertex is a tail vertex if and only if it is unramified and has out-degree one. -/
theorem isTailVertex_iff_card_filter_eq_one (Γ : SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] (R : Set Γ.V) (u : Γ.V) :
    IsTailVertex Γ R u ↔
      u ∉ R ∧ (Finset.univ.filter fun e : Γ.E ↦ Γ.src e = u).card = 1 := by
  classical
  refine ⟨fun ⟨huR, v, hvu, htgt, q, hq, huniq⟩ ↦ ⟨huR, ?_⟩, fun ⟨huR, hcard⟩ ↦ ⟨huR, ?_⟩⟩
  · obtain ⟨d, hqd⟩ := Γ.edge_surjective q
    have hd_ends : s(Γ.src d, Γ.tgt d) = s(u, v) := by
      rw [← hqd, Γ.edgeEnds_edge] at hq
      exact hq
    have hex : ∃ e : Γ.E, Γ.src e = u ∧ Γ.tgt e = v := by
      rcases Sym2.eq_iff.mp hd_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨d, h1, h2⟩
      · exact ⟨Γ.rev d, by simp [h2], by simp [h1]⟩
    obtain ⟨e, he_src, he_tgt⟩ := hex
    rw [Finset.card_eq_one]
    refine ⟨e, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [he_src], fun d' hd' ↦ ?_⟩⟩
    have hd'_src : Γ.src d' = u := (Finset.mem_filter.mp hd').2
    have hd'_tgt : Γ.tgt d' = v := htgt d' hd'_src
    have hedge : Γ.edge d' = Γ.edge e := by
      have h1 : Γ.edge d' = q := huniq (Γ.edge d') (by simp [hd'_src, hd'_tgt])
      have h2 : Γ.edge e = q := huniq (Γ.edge e) (by simp [he_src, he_tgt])
      exact h1.trans h2.symm
    rcases (Γ.edge_eq_iff d' e).mp hedge with rfl | hrev
    · rfl
    · exfalso
      have huv : u = v := by
        calc u = Γ.src d' := hd'_src.symm
          _ = Γ.src (Γ.rev e) := by rw [hrev]
          _ = Γ.tgt e := Γ.src_rev e
          _ = v := he_tgt
      exact hvu huv.symm
  · obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard
    have he_mem : e ∈ Finset.univ.filter fun d : Γ.E ↦ Γ.src d = u := by
      rw [he_eq]; exact Finset.mem_singleton_self e
    have he_src : Γ.src e = u := (Finset.mem_filter.mp he_mem).2
    have huniq_dart : ∀ d : Γ.E, Γ.src d = u → d = e := by
      intro d hd
      have : d ∈ Finset.univ.filter fun d' : Γ.E ↦ Γ.src d' = u := by simp [hd]
      rw [he_eq, Finset.mem_singleton] at this
      exact this
    refine ⟨Γ.tgt e, ?_, fun d hd ↦ by rw [huniq_dart d hd], Γ.edge e,
      by simp [he_src], fun q hq ↦ ?_⟩
    · intro hloop
      have hrev_src : Γ.src (Γ.rev e) = u := by simp [hloop]
      exact Γ.rev_ne e (huniq_dart (Γ.rev e) hrev_src)
    · obtain ⟨d, rfl⟩ := Γ.edge_surjective q
      have hds : s(Γ.src d, Γ.tgt d) = s(u, Γ.tgt e) := by simpa [Γ.edgeEnds_edge] using hq
      rcases Sym2.eq_iff.mp hds with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [huniq_dart d h1]
      · have hrev : Γ.rev d = e := huniq_dart (Γ.rev d) (by simp [h2])
        rw [← Γ.edge_rev d, hrev]

/-- The ordered list of vertices visited by a Serre path, starting at `a` and ending at `b`. -/
@[expose] def Path.vertices (Γ : SerreGraph) {a : Γ.V} : ∀ {b : Γ.V}, Γ.Path a b → List Γ.V
  | _, .nil => [a]
  | c, .cons p _ => Path.vertices Γ p ++ [c]

@[simp] theorem Path.vertices_nil (Γ : SerreGraph) (a : Γ.V) :
    Path.vertices Γ (Quiver.Path.nil : Γ.Path a a) = [a] := rfl

@[simp] theorem Path.vertices_cons (Γ : SerreGraph) {a b c : Γ.V} (p : Γ.Path a b)
    (e : Quiver.Hom b c) :
    Path.vertices Γ (p.cons e) = Path.vertices Γ p ++ [c] := rfl

@[simp] theorem Path.length_vertices (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) :
    (Path.vertices Γ p).length = p.length + 1 := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

theorem Path.vertices_ne_nil (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) :
    Path.vertices Γ p ≠ [] := by
  intro h
  have := congrArg List.length h
  simp at this

@[simp] theorem Path.head?_vertices (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) :
    (Path.vertices Γ p).head? = some a := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Path.vertices_cons, List.head?_append_of_ne_nil _ (Path.vertices_ne_nil Γ p), ih]

theorem Path.start_mem_vertices (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) :
    a ∈ Path.vertices Γ p := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

theorem Path.end_mem_vertices (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) :
    b ∈ Path.vertices Γ p := by
  cases p <;> simp

theorem Path.vertices_comp (Γ : SerreGraph) {a b c : Γ.V}
    (p : Γ.Path a b) (q : Γ.Path b c) :
    Path.vertices Γ (p.comp q) = Path.vertices Γ p ++ (Path.vertices Γ q).tail := by
  induction q with
  | nil => simp
  | @cons d c q e ih =>
    rw [Quiver.Path.comp_cons, Path.vertices_cons, ih, Path.vertices_cons]
    cases hq : Path.vertices Γ q with
    | nil => exact absurd hq (Path.vertices_ne_nil Γ q)
    | cons x xs => simp

theorem Path.vertices_toPath_comp (Γ : SerreGraph) {a b c : Γ.V}
    (e : Quiver.Hom a b) (p : Γ.Path b c) :
    Path.vertices Γ (e.toPath.comp p) = a :: Path.vertices Γ p := by
  induction p with
  | nil => simp [Quiver.Hom.toPath]
  | cons p f ih => rw [Quiver.Path.comp_cons, Path.vertices_cons, ih, Path.vertices_cons]; rfl

/-- The list of strictly internal vertices of a Serre path (excluding both endpoints). -/
@[expose] def Path.internalVertices (Γ : SerreGraph) {a : Γ.V} : ∀ {b : Γ.V}, Γ.Path a b → List Γ.V
  | _, .nil => []
  | _, .cons p _ => (Path.vertices Γ p).tail

@[simp] theorem Path.internalVertices_nil (Γ : SerreGraph) (a : Γ.V) :
    Path.internalVertices Γ (Quiver.Path.nil : Γ.Path a a) = [] := rfl

@[simp] theorem Path.internalVertices_cons (Γ : SerreGraph) {a b c : Γ.V} (p : Γ.Path a b)
    (e : Quiver.Hom b c) :
    Path.internalVertices Γ (p.cons e) = (Path.vertices Γ p).tail := rfl

theorem Path.vertices_eq_cons_internalVertices_append (Γ : SerreGraph) {a b : Γ.V}
    (p : Γ.Path a b) (hp : 0 < p.length) :
    Path.vertices Γ p = a :: (Path.internalVertices Γ p ++ [b]) := by
  cases p with
  | nil => simp at hp
  | @cons d b p e =>
    simp only [Path.vertices_cons, Path.internalVertices_cons]
    clear hp e
    induction p with
    | nil => simp
    | @cons x y p f ih =>
      simp only [Path.vertices_cons] at ih ⊢
      have hne : Path.vertices Γ p ≠ [] := Path.vertices_ne_nil Γ p
      cases h : Path.vertices Γ p with
      | nil => exact absurd h hne
      | cons z zs =>
        rw [h] at ih
        simp only [List.cons_append, List.tail_cons, List.cons.injEq] at ih ⊢
        exact ⟨ih.1, ih.2⟩

theorem Path.mem_vertices_iff (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) (w : Γ.V) :
    w ∈ Path.vertices Γ p ↔ w = a ∨ w ∈ Path.internalVertices Γ p ∨ w = b := by
  cases p with
  | nil => simp [eq_comm]
  | @cons d b p e =>
    rw [Path.vertices_eq_cons_internalVertices_append Γ (p.cons e) (by simp)]
    simp

theorem Path.mem_internalVertices_of_mem_vertices (Γ : SerreGraph) {a b : Γ.V}
    (p : Γ.Path a b) {w : Γ.V} (hw : w ∈ Path.vertices Γ p) (ha : w ≠ a) (hb : w ≠ b) :
    w ∈ Path.internalVertices Γ p := by
  rcases (Path.mem_vertices_iff Γ p w).mp hw with rfl | h | rfl
  · exact absurd rfl ha
  · exact h
  · exact absurd rfl hb

theorem Path.internalVertices_subset_vertices (Γ : SerreGraph) {a b : Γ.V}
    (p : Γ.Path a b) : Path.internalVertices Γ p ⊆ Path.vertices Γ p := by
  intro w hw
  exact (Path.mem_vertices_iff Γ p w).mpr (Or.inr (Or.inl hw))

/-- The set of undirected edges traversed by a Serre path. -/
@[expose] def Path.edgeSet (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) : Set Γ.Edge :=
  {q | ∃ e ∈ SerreGraph.Path.darts Γ p, Γ.edge e = q}

@[simp] theorem Path.edgeSet_nil (Γ : SerreGraph) (a : Γ.V) :
    Path.edgeSet Γ (Quiver.Path.nil : Γ.Path a a) = ∅ := by
  ext q
  simp [Path.edgeSet]

@[simp] theorem Path.edgeSet_cons (Γ : SerreGraph) {a b c : Γ.V} (p : Γ.Path a b)
    (e : Quiver.Hom b c) :
    Path.edgeSet Γ (p.cons e) = insert (Γ.edge e.1) (Path.edgeSet Γ p) := by
  ext q
  simp [Path.edgeSet, or_comm, eq_comm]

@[simp] theorem Path.edgeSet_comp (Γ : SerreGraph) {a b c : Γ.V}
    (p : Γ.Path a b) (q : Γ.Path b c) :
    Path.edgeSet Γ (p.comp q) = Path.edgeSet Γ p ∪ Path.edgeSet Γ q := by
  ext x
  simp only [Path.edgeSet, SerreGraph.Path.darts_comp, List.mem_append, Set.mem_union,
    Set.mem_ofPred_eq]
  aesop

@[simp] theorem Path.edgeSet_reverse (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) :
    Path.edgeSet Γ p.reverse = Path.edgeSet Γ p := by
  ext q
  simp only [Path.edgeSet, SerreGraph.Path.darts_reverse, List.mem_map, List.mem_reverse,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, (Γ.edge_rev e).symm⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨Γ.rev e, ⟨e, he, rfl⟩, Γ.edge_rev e⟩

theorem Path.vertices_reverse (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) :
    Path.vertices Γ p.reverse = (Path.vertices Γ p).reverse := by
  induction p with
  | nil => simp
  | @cons d b p e ih =>
    rw [Quiver.Path.reverse, Path.vertices_toPath_comp, ih, Path.vertices_cons,
      List.reverse_append]
    rfl

theorem Path.internalVertices_reverse (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) :
    Path.internalVertices Γ p.reverse = (Path.internalVertices Γ p).reverse := by
  cases p with
  | nil => simp
  | @cons d b p e =>
    have h1 := Path.vertices_reverse Γ (p.cons e)
    rw [Path.vertices_eq_cons_internalVertices_append Γ (p.cons e) (by simp),
      Path.vertices_eq_cons_internalVertices_append Γ (p.cons e).reverse (by simp)] at h1
    simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
      List.singleton_append] at h1
    rw [List.cons_append, List.cons.injEq] at h1
    exact List.append_cancel_right h1.2

theorem Path.endpoints_mem_of_mem_edgeSet (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b)
    {e : Γ.E} (he : Γ.edge e ∈ Path.edgeSet Γ p) :
    Γ.src e ∈ Path.vertices Γ p ∧ Γ.tgt e ∈ Path.vertices Γ p := by
  obtain ⟨d, hd, hde⟩ := he
  obtain ⟨q, r, rfl⟩ := SerreGraph.Path.exists_eq_cons_comp_of_mem_darts Γ p hd
  have hsrc : Γ.src d ∈ Path.vertices Γ ((q.cons (Γ.dart d)).comp r) := by
    rw [Path.vertices_comp, Path.vertices_cons]
    exact List.mem_append_left _ (List.mem_append_left _ (Path.end_mem_vertices Γ q))
  have htgt : Γ.tgt d ∈ Path.vertices Γ ((q.cons (Γ.dart d)).comp r) := by
    rw [Path.vertices_comp, Path.vertices_cons]
    exact List.mem_append_left _ (List.mem_append_right _ (by simp))
  rcases (Γ.edge_eq_iff d e).mp hde with rfl | rfl
  · exact ⟨hsrc, htgt⟩
  · exact ⟨by simpa using htgt, by simpa using hsrc⟩

theorem Path.vertices_comp_eq_dropLast (Γ : SerreGraph) {a b c : Γ.V}
    (p : Γ.Path a b) (q : Γ.Path b c) :
    Path.vertices Γ (p.comp q) = (Path.vertices Γ p).dropLast ++ Path.vertices Γ q := by
  cases p with
  | nil => simp
  | @cons d b p e =>
    rw [Path.vertices_comp, Path.vertices_cons, List.dropLast_concat]
    cases hq : Path.vertices Γ q with
    | nil => exact absurd hq (Path.vertices_ne_nil Γ q)
    | cons x xs =>
      have hhead := Path.head?_vertices Γ q
      rw [hq, List.head?_cons, Option.some.injEq] at hhead
      subst x
      simp

theorem Path.dropLast_vertices_sublist (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) :
    (Path.vertices Γ p).dropLast.Sublist (Path.vertices Γ p) :=
  List.dropLast_sublist _

theorem Path.exists_comp_of_mem_vertices (Γ : SerreGraph) {a b : Γ.V}
    (p : Γ.Path a b) {w : Γ.V} (hw : w ∈ Path.vertices Γ p) :
    ∃ (p₁ : Γ.Path a w) (p₂ : Γ.Path w b), p = p₁.comp p₂ := by
  induction p with
  | nil =>
    simp only [Path.vertices_nil, List.mem_singleton] at hw
    subst w
    exact ⟨.nil, .nil, rfl⟩
  | @cons d b p e ih =>
    simp only [Path.vertices_cons, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | hwb
    · obtain ⟨p₁, p₂, rfl⟩ := ih hw
      exact ⟨p₁, p₂.cons e, rfl⟩
    · subst hwb
      exact ⟨p.cons e, .nil, rfl⟩

theorem Path.exists_first_mem_vertices (Γ : SerreGraph) {a b : Γ.V}
    (p : Γ.Path a b) (S : Set Γ.V) (hex : ∃ w ∈ Path.vertices Γ p, w ∈ S) :
    ∃ (w : Γ.V) (p₁ : Γ.Path a w) (p₂ : Γ.Path w b),
      w ∈ S ∧ p = p₁.comp p₂ ∧ ∀ u ∈ (Path.vertices Γ p₁).dropLast, u ∉ S := by
  induction p with
  | nil =>
    obtain ⟨w, hw, hwS⟩ := hex
    simp only [Path.vertices_nil, List.mem_singleton] at hw
    subst w
    exact ⟨a, .nil, .nil, hwS, rfl, by simp⟩
  | @cons d b p e ih =>
    by_cases hp : ∃ u ∈ Path.vertices Γ p, u ∈ S
    · obtain ⟨w, p₁, p₂, hwS, rfl, hmin⟩ := ih hp
      exact ⟨w, p₁, p₂.cons e, hwS, rfl, hmin⟩
    · obtain ⟨w, hw, hwS⟩ := hex
      simp only [Path.vertices_cons, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | hwb
      · exact absurd ⟨w, hw, hwS⟩ hp
      · subst hwb
        exact ⟨w, p.cons e, .nil, hwS, rfl, fun u hu ↦ by
          rw [Path.vertices_cons, List.dropLast_concat] at hu
          exact fun huS ↦ hp ⟨u, hu, huS⟩⟩

theorem Path.exists_first_mem_internalVertices (Γ : SerreGraph) {a b : Γ.V}
    (p : Γ.Path a b) (S : Set Γ.V) (hex : ∃ u ∈ Path.internalVertices Γ p, u ∈ S) :
    ∃ (w : Γ.V) (p₁ : Γ.Path a w) (p₂ : Γ.Path w b),
      0 < p₂.length ∧ w ∈ S ∧ p = p₁.comp p₂ ∧ ∀ u ∈ (Path.vertices Γ p₁).dropLast, u ∉ S := by
  cases p with
  | nil =>
    obtain ⟨u, hu, _⟩ := hex
    simp at hu
  | @cons d b p' e =>
    obtain ⟨u, hu, huS⟩ := hex
    rw [Path.internalVertices_cons] at hu
    obtain ⟨w, p₁, r', hwS, rfl, hmin⟩ := Path.exists_first_mem_vertices Γ p' S
      ⟨u, List.mem_of_mem_tail hu, huS⟩
    exact ⟨w, p₁, r'.cons e, by simp, hwS, rfl, hmin⟩

theorem Path.exists_toPath_comp_of_pos (Γ : SerreGraph) {a b : Γ.V}
    (p : Γ.Path a b) (hp : 0 < p.length) :
    ∃ (x : Γ.V) (e : Quiver.Hom a x) (p' : Γ.Path x b), p = e.toPath.comp p' := by
  induction p with
  | nil => simp at hp
  | @cons d b p e ih =>
    cases p with
    | nil => exact ⟨b, e, .nil, rfl⟩
    | @cons x d p' f =>
      obtain ⟨y, g, q, hq⟩ := ih (by simp)
      refine ⟨y, g, q.cons e, ?_⟩
      rw [hq]
      rfl

theorem Path.exists_simple_subpath (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) :
    ∃ q : Γ.Path a b, (Path.vertices Γ q).Nodup ∧
      Path.vertices Γ q ⊆ Path.vertices Γ p ∧
      Path.edgeSet Γ q ⊆ Path.edgeSet Γ p := by
  induction p with
  | nil => exact ⟨.nil, by simp, List.Subset.refl _, Set.Subset.rfl⟩
  | @cons d b p e ih =>
    obtain ⟨q, hq_nodup, hq_verts, hq_edges⟩ := ih
    by_cases hb : b ∈ Path.vertices Γ q
    · obtain ⟨q₁, q₂, rfl⟩ := Path.exists_comp_of_mem_vertices Γ q hb
      refine ⟨q₁, ?_, ?_, ?_⟩
      · have hsub : (Path.vertices Γ q₁).Sublist (Path.vertices Γ (q₁.comp q₂)) := by
          rw [Path.vertices_comp_eq_dropLast]
          cases q₁ with
          | nil =>
            simp only [Path.vertices_nil, List.dropLast_singleton, List.nil_append]
            cases q₂ with
            | nil => simp
            | cons q₂' f =>
              rw [Path.vertices_eq_cons_internalVertices_append Γ (q₂'.cons f) (by simp)]
              simp
          | @cons x b q₁' f =>
            rw [Path.vertices_cons, List.dropLast_concat]
            cases q₂ with
            | nil => simp
            | cons q₂' g =>
              rw [Path.vertices_eq_cons_internalVertices_append Γ (q₂'.cons g) (by simp)]
              exact (List.Sublist.refl _).append
                (List.singleton_sublist.mpr (by simp))
        exact hq_nodup.sublist hsub
      · intro u hu
        rw [Path.vertices_cons]
        exact List.mem_append_left _ (hq_verts (by rw [Path.vertices_comp]; simp [hu]))
      · intro x hx
        rw [Path.edgeSet_cons]
        exact Set.mem_insert_of_mem _ (hq_edges (by rw [Path.edgeSet_comp]; exact Or.inl hx))
    · refine ⟨q.cons e, ?_, ?_, ?_⟩
      · rw [Path.vertices_cons]
        refine List.nodup_append.mpr ⟨hq_nodup, List.nodup_singleton b, fun x hx y hy hxy ↦ ?_⟩
        rw [List.mem_singleton] at hy
        rw [hy] at hxy
        exact hb (hxy ▸ hx)
      · intro u hu
        rw [Path.vertices_cons, List.mem_append] at hu ⊢
        exact hu.imp_left (fun h ↦ hq_verts h)
      · intro x hx
        rw [Path.edgeSet_cons, Set.mem_insert_iff] at hx ⊢
        exact hx.imp_right (fun h ↦ hq_edges h)

theorem Path.internalVertices_comp (Γ : SerreGraph) {a b c : Γ.V}
    (p : Γ.Path a b) (q : Γ.Path b c) (hp : 0 < p.length) (hq : 0 < q.length) :
    Path.internalVertices Γ (p.comp q) =
      Path.internalVertices Γ p ++ [b] ++ Path.internalVertices Γ q := by
  have hpq : 0 < (p.comp q).length := by simp [hp]
  have h1 := Path.vertices_comp Γ p q
  rw [Path.vertices_eq_cons_internalVertices_append Γ (p.comp q) hpq,
    Path.vertices_eq_cons_internalVertices_append Γ p hp,
    Path.vertices_eq_cons_internalVertices_append Γ q hq, List.tail_cons] at h1
  simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h1
  have h2 : Path.internalVertices Γ (p.comp q) ++ [c] =
      (Path.internalVertices Γ p ++ [b] ++ Path.internalVertices Γ q) ++ [c] := by
    simpa [List.append_assoc] using h1.2
  exact List.append_cancel_right h2

theorem Path.internalVertices_comp_subset (Γ : SerreGraph) {a b c : Γ.V}
    (p : Γ.Path a b) (q : Γ.Path b c) :
    Path.internalVertices Γ (p.comp q) ⊆
      Path.internalVertices Γ p ++ [b] ++ Path.internalVertices Γ q := by
  cases p with
  | nil => simp
  | @cons d b p e =>
    cases q with
    | nil => simp
    | @cons f c q g =>
      rw [Path.internalVertices_comp Γ (p.cons e) (q.cons g) (by simp) (by simp)]

theorem Path.vertices_sublist_comp_left (Γ : SerreGraph) {a b c : Γ.V}
    (p : Γ.Path a b) (q : Γ.Path b c) :
    (Path.vertices Γ p).Sublist (Path.vertices Γ (p.comp q)) := by
  induction q with
  | nil => exact List.Sublist.refl _
  | cons q e ih =>
    rw [Quiver.Path.comp_cons, Path.vertices_cons]
    exact ih.trans (List.sublist_append_left _ _)

theorem Path.vertices_sublist_comp_right (Γ : SerreGraph) {a b c : Γ.V}
    (p : Γ.Path a b) (q : Γ.Path b c) :
    (Path.vertices Γ q).Sublist (Path.vertices Γ (p.comp q)) := by
  rw [Path.vertices_comp_eq_dropLast]
  exact List.sublist_append_right _ _

end TailsAndPaths

section AdmissiblePaths

/-- An open admissible path between distinct ramified vertices `v` and `v'` is a simple path
whose endpoints lie in `R` and whose internal vertices are all unramified. -/
@[expose] def IsOpenAdmissiblePath (Γ : SerreGraph) (R : Set Γ.V) (v v' : Γ.V)
    (p : Γ.Path v v') : Prop :=
  v ∈ R ∧ v' ∈ R ∧ v ≠ v' ∧ (Path.vertices Γ p).Nodup ∧
    ∀ u ∈ Path.internalVertices Γ p, u ∉ R

/-- Two ramified vertices are adjacent if there exists an open admissible path between them. -/
@[expose] def AreAdjacentRamified (Γ : SerreGraph) (R : Set Γ.V) (v v' : Γ.V) : Prop :=
  ∃ p : Γ.Path v v', IsOpenAdmissiblePath Γ R v v' p

/-- A simple closed path at `v ∈ R` is a nonempty reduced closed path at `v` whose vertex list
after dropping the initial `v` has no duplicates and whose internal vertices are unramified. -/
@[expose] def IsSimpleClosedPathAt (Γ : SerreGraph) (R : Set Γ.V) (v : Γ.V)
    (p : Γ.Path v v) : Prop :=
  v ∈ R ∧ 0 < p.length ∧ SerreGraph.Path.IsReduced Γ p ∧
    (Path.vertices Γ p).tail.Nodup ∧ ∀ u ∈ Path.internalVertices Γ p, u ∉ R

/-- A closed admissible path at `v ∈ R` is a simple closed path at `v` none of whose internal
vertices appears as an internal vertex of an open admissible path from `v` to any other
ramified vertex `v' ≠ v`. -/
@[expose] def IsClosedAdmissiblePath (Γ : SerreGraph) (R : Set Γ.V) (v : Γ.V)
    (p : Γ.Path v v) : Prop :=
  IsSimpleClosedPathAt Γ R v p ∧
    ∀ u ∈ Path.internalVertices Γ p, ∀ v' ∈ R, v' ≠ v →
      ∀ q : Γ.Path v v', IsOpenAdmissiblePath Γ R v v' q → u ∉ Path.internalVertices Γ q

/-- A ramified vertex `v` is self-adjacent if there exists a closed admissible path at `v`. -/
@[expose] def IsSelfAdjacentRamified (Γ : SerreGraph) (R : Set Γ.V) (v : Γ.V) : Prop :=
  ∃ p : Γ.Path v v, IsClosedAdmissiblePath Γ R v p

/-- Every undirected edge of `Γ` lies on at least one open or closed admissible path. -/
@[expose] def HasAdmissibleEdgeCoverage (Γ : SerreGraph) (R : Set Γ.V) : Prop :=
  ∀ q : Γ.Edge,
    (∃ (v v' : Γ.V) (p : Γ.Path v v'), IsOpenAdmissiblePath Γ R v v' p ∧ q ∈ Path.edgeSet Γ p) ∨
    (∃ (v : Γ.V) (p : Γ.Path v v), IsClosedAdmissiblePath Γ R v p ∧ q ∈ Path.edgeSet Γ p)

theorem isOpenAdmissiblePath_iff (Γ : SerreGraph) (R : Set Γ.V) (v v' : Γ.V)
    (p : Γ.Path v v') :
    IsOpenAdmissiblePath Γ R v v' p ↔
      v ∈ R ∧ v' ∈ R ∧ v ≠ v' ∧ (Path.vertices Γ p).Nodup ∧
        ∀ u ∈ Path.internalVertices Γ p, u ∉ R := Iff.rfl

theorem areAdjacentRamified_iff (Γ : SerreGraph) (R : Set Γ.V) (v v' : Γ.V) :
    AreAdjacentRamified Γ R v v' ↔ ∃ p : Γ.Path v v', IsOpenAdmissiblePath Γ R v v' p := Iff.rfl

theorem isSimpleClosedPathAt_iff (Γ : SerreGraph) (R : Set Γ.V) (v : Γ.V) (p : Γ.Path v v) :
    IsSimpleClosedPathAt Γ R v p ↔
      v ∈ R ∧ 0 < p.length ∧ SerreGraph.Path.IsReduced Γ p ∧
        (Path.vertices Γ p).tail.Nodup ∧ ∀ u ∈ Path.internalVertices Γ p, u ∉ R := Iff.rfl

theorem isClosedAdmissiblePath_iff (Γ : SerreGraph) (R : Set Γ.V) (v : Γ.V) (p : Γ.Path v v) :
    IsClosedAdmissiblePath Γ R v p ↔
      IsSimpleClosedPathAt Γ R v p ∧
        ∀ u ∈ Path.internalVertices Γ p, ∀ v' ∈ R, v' ≠ v →
          ∀ q : Γ.Path v v', IsOpenAdmissiblePath Γ R v v' q → u ∉ Path.internalVertices Γ q :=
  Iff.rfl

theorem isSelfAdjacentRamified_iff (Γ : SerreGraph) (R : Set Γ.V) (v : Γ.V) :
    IsSelfAdjacentRamified Γ R v ↔ ∃ p : Γ.Path v v, IsClosedAdmissiblePath Γ R v p := Iff.rfl

theorem hasAdmissibleEdgeCoverage_iff (Γ : SerreGraph) (R : Set Γ.V) :
    HasAdmissibleEdgeCoverage Γ R ↔
      ∀ q : Γ.Edge,
        (∃ (v v' : Γ.V) (p : Γ.Path v v'),
          IsOpenAdmissiblePath Γ R v v' p ∧ q ∈ Path.edgeSet Γ p) ∨
        (∃ (v : Γ.V) (p : Γ.Path v v),
          IsClosedAdmissiblePath Γ R v p ∧ q ∈ Path.edgeSet Γ p) := Iff.rfl

theorem IsOpenAdmissiblePath.reverse {Γ : SerreGraph} {R : Set Γ.V} {v v' : Γ.V}
    {p : Γ.Path v v'} (hp : IsOpenAdmissiblePath Γ R v v' p) :
    IsOpenAdmissiblePath Γ R v' v p.reverse := by
  rcases hp with ⟨hv, hv', hne, hnodup, hint⟩
  refine ⟨hv', hv, hne.symm, ?_, fun u hu ↦ ?_⟩
  · rw [Path.vertices_reverse]
    exact List.nodup_reverse.mpr hnodup
  · rw [Path.internalVertices_reverse, List.mem_reverse] at hu
    exact hint u hu

theorem areAdjacentRamified_symm {Γ : SerreGraph} {R : Set Γ.V} {v v' : Γ.V}
    (h : AreAdjacentRamified Γ R v v') : AreAdjacentRamified Γ R v' v :=
  let ⟨p, hp⟩ := h; ⟨p.reverse, hp.reverse⟩

theorem IsOpenAdmissiblePath.length_pos {Γ : SerreGraph} {R : Set Γ.V} {v v' : Γ.V}
    {p : Γ.Path v v'} (hp : IsOpenAdmissiblePath Γ R v v' p) : 0 < p.length := by
  by_contra h
  have h0 : p.length = 0 := Nat.eq_zero_of_not_pos h
  exact hp.2.2.1 (p.eq_of_length_zero h0)

theorem IsOpenAdmissiblePath.edgeSet_nonempty {Γ : SerreGraph} {R : Set Γ.V} {v v' : Γ.V}
    {p : Γ.Path v v'} (hp : IsOpenAdmissiblePath Γ R v v' p) :
    (Path.edgeSet Γ p).Nonempty := by
  cases p with
  | nil => exact absurd hp.length_pos (by simp)
  | cons p e => exact ⟨Γ.edge e.1, by simp⟩

theorem IsSimpleClosedPathAt.edgeSet_nonempty {Γ : SerreGraph} {R : Set Γ.V} {v : Γ.V}
    {p : Γ.Path v v} (hp : IsSimpleClosedPathAt Γ R v p) :
    (Path.edgeSet Γ p).Nonempty := by
  cases p with
  | nil => exact absurd hp.2.1 (by simp)
  | cons p e => exact ⟨Γ.edge e.1, by simp⟩

private theorem path_length_reverse {Γ : SerreGraph} {a b : Γ.V} (p : Γ.Path a b) :
    p.reverse.length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [Quiver.Path.reverse, ih, Nat.add_comm]

theorem IsSimpleClosedPathAt.reverse {Γ : SerreGraph} {R : Set Γ.V} {v : Γ.V}
    {p : Γ.Path v v} (hp : IsSimpleClosedPathAt Γ R v p) :
    IsSimpleClosedPathAt Γ R v p.reverse := by
  rcases hp with ⟨hv, hlen, hred, hnodup, hint⟩
  have hlen_rev : 0 < p.reverse.length := by rw [path_length_reverse]; exact hlen
  refine ⟨hv, hlen_rev, (SerreGraph.Path.isReduced_reverse Γ p).mpr hred, ?_,
    fun u hu ↦ ?_⟩
  · rw [Path.vertices_eq_cons_internalVertices_append Γ p hlen, List.tail_cons] at hnodup
    rw [Path.vertices_eq_cons_internalVertices_append Γ p.reverse hlen_rev,
      List.tail_cons, Path.internalVertices_reverse]
    have hdisj : v ∉ Path.internalVertices Γ p := by
      intro hv_mem
      have hdup := (List.nodup_append.mp hnodup).2.2
      exact hdup v hv_mem v (List.mem_singleton_self v) rfl
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnodup.of_append_left,
      List.nodup_singleton v, fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_singleton] at hb
    subst hab hb
    exact hdisj (List.mem_reverse.mp ha)
  · rw [Path.internalVertices_reverse, List.mem_reverse] at hu
    exact hint u hu

theorem IsClosedAdmissiblePath.reverse {Γ : SerreGraph} {R : Set Γ.V} {v : Γ.V}
    {p : Γ.Path v v} (hp : IsClosedAdmissiblePath Γ R v p) :
    IsClosedAdmissiblePath Γ R v p.reverse := by
  refine ⟨hp.1.reverse, fun u hu v' hv' hne q hq ↦ ?_⟩
  rw [Path.internalVertices_reverse, List.mem_reverse] at hu
  exact hp.2 u hu v' hv' hne q hq

theorem IsOpenAdmissiblePath.not_mem_internalVertices_endpoints {Γ : SerreGraph}
    {R : Set Γ.V} {v v' : Γ.V} {p : Γ.Path v v'} (hp : IsOpenAdmissiblePath Γ R v v' p) :
    v ∉ Path.internalVertices Γ p ∧ v' ∉ Path.internalVertices Γ p :=
  ⟨fun h ↦ hp.2.2.2.2 v h hp.1, fun h ↦ hp.2.2.2.2 v' h hp.2.1⟩

theorem IsOpenAdmissiblePath.isReduced {Γ : SerreGraph} {R : Set Γ.V} {v v' : Γ.V}
    {p : Γ.Path v v'} (hp : IsOpenAdmissiblePath Γ R v v' p) :
    SerreGraph.Path.IsReduced Γ p := by
  have hnodup := hp.2.2.2.1
  clear hp
  induction p with
  | nil => simp
  | @cons b c p e ih =>
    cases p with
    | nil => exact SerreGraph.Path.isReduced_toPath Γ e
    | @cons a b p f =>
      simp only [SerreGraph.Path.isReduced_cons_cons]
      refine ⟨ih (hnodup.sublist (by simp)), ?_⟩
      intro hrev
      have hac : a = c := by
        calc a = Γ.src f.1 := f.2.1.symm
          _ = Γ.tgt (Γ.rev f.1) := (Γ.tgt_rev f.1).symm
          _ = Γ.tgt e.1 := by rw [hrev]
          _ = c := e.2.2
      subst c
      rw [Path.vertices_cons, Path.vertices_cons] at hnodup
      have ha_mem : a ∈ Path.vertices Γ p ++ [b] :=
        List.mem_append_left _ (Path.end_mem_vertices Γ p)
      have hdisj := (List.nodup_append.mp hnodup).2.2
      exact hdisj a ha_mem a (List.mem_singleton_self a) rfl

theorem IsOpenAdmissiblePath.of_subpath {Γ : SerreGraph} {R : Set Γ.V} {v v' a b : Γ.V}
    {p : Γ.Path v v'} (hp : IsOpenAdmissiblePath Γ R v v' p)
    {p₁ : Γ.Path v a} {p₂ : Γ.Path a b} {p₃ : Γ.Path b v'}
    (heq : p = (p₁.comp p₂).comp p₃) (haR : a ∈ R) (hbR : b ∈ R) (hab : a ≠ b) :
    IsOpenAdmissiblePath Γ R a b p₂ := by
  subst heq
  have hsub : (Path.vertices Γ p₂).Sublist (Path.vertices Γ ((p₁.comp p₂).comp p₃)) :=
    (Path.vertices_sublist_comp_right Γ p₁ p₂).trans
      (Path.vertices_sublist_comp_left Γ (p₁.comp p₂) p₃)
  refine ⟨haR, hbR, hab, hp.2.2.2.1.sublist hsub, fun u hu ↦ ?_⟩
  cases p₂ with
  | nil => simp at hu
  | @cons x b p₂' e =>
    have hp₂_pos : 0 < (p₂'.cons e).length := by simp
    have hu_in_comp : u ∈ Path.internalVertices Γ ((p₁.comp (p₂'.cons e)).comp p₃) := by
      cases p₁ with
      | nil =>
        cases p₃ with
        | nil => simpa using hu
        | cons p₃' f =>
          rw [Quiver.Path.nil_comp,
            Path.internalVertices_comp Γ (p₂'.cons e) (p₃'.cons f) hp₂_pos (by simp)]
          exact List.mem_append_left _ (List.mem_append_left _ hu)
      | cons p₁' g =>
        cases p₃ with
        | nil =>
          rw [Quiver.Path.comp_nil,
            Path.internalVertices_comp Γ (p₁'.cons g) (p₂'.cons e) (by simp) hp₂_pos]
          exact List.mem_append_right _ hu
        | cons p₃' f =>
          have hpos12 : 0 < ((p₁'.cons g).comp (p₂'.cons e)).length := by simp
          rw [Path.internalVertices_comp Γ ((p₁'.cons g).comp (p₂'.cons e)) (p₃'.cons f)
              hpos12 (by simp),
            Path.internalVertices_comp Γ (p₁'.cons g) (p₂'.cons e) (by simp) hp₂_pos]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hu))
    exact hp.2.2.2.2 u hu_in_comp

end AdmissiblePaths

section OverlapGraphs

/-- The vertex set of the pair subgraph `Γ(X, v, v')`: all vertices lying on at least one open
admissible path between `v` and `v'`. -/
def pairAdmissibleVerts (Γ : SerreGraph) (R : Set Γ.V) (v v' : Γ.V) : Set Γ.V :=
  {w | ∃ p : Γ.Path v v', IsOpenAdmissiblePath Γ R v v' p ∧ w ∈ Path.vertices Γ p}

/-- The undirected edge set of `Γ(X, v, v')`: all undirected edges of `Γ` whose endpoints both
lie in `pairAdmissibleVerts Γ R v v'`. -/
def pairAdmissibleEdges (Γ : SerreGraph) (R : Set Γ.V) (v v' : Γ.V) : Set Γ.Edge :=
  {q | ∀ w ∈ Γ.edgeEnds q, w ∈ pairAdmissibleVerts Γ R v v'}

theorem mem_pairAdmissibleEdges_edge_iff (Γ : SerreGraph) (R : Set Γ.V) (v v' : Γ.V)
    (e : Γ.E) :
    Γ.edge e ∈ pairAdmissibleEdges Γ R v v' ↔
      Γ.src e ∈ pairAdmissibleVerts Γ R v v' ∧ Γ.tgt e ∈ pairAdmissibleVerts Γ R v v' := by
  simp [pairAdmissibleEdges]

/-- The subgraph `Γ(X, v, v')` induced on vertices lying on open admissible paths between `v`
and `v'`. -/
def pairAdmissibleSubgraph (Γ : SerreGraph) (R : Set Γ.V) (v v' : Γ.V) : SerreGraph where
  V := pairAdmissibleVerts Γ R v v'
  E := {e : Γ.E // Γ.edge e ∈ pairAdmissibleEdges Γ R v v'}
  src e := ⟨Γ.src e.1, ((mem_pairAdmissibleEdges_edge_iff Γ R v v' e.1).mp e.2).1⟩
  rev e := ⟨Γ.rev e.1, by simpa using e.2⟩
  rev_rev e := Subtype.ext (Γ.rev_rev e.1)
  rev_ne e he := Γ.rev_ne e.1 (congrArg Subtype.val he)

theorem pairAdmissibleVerts_symm (Γ : SerreGraph) (R : Set Γ.V) (v v' : Γ.V) :
    pairAdmissibleVerts Γ R v v' = pairAdmissibleVerts Γ R v' v := by
  ext w
  simp only [pairAdmissibleVerts, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hw⟩
    exact ⟨p.reverse, hp.reverse, by rw [Path.vertices_reverse, List.mem_reverse]; exact hw⟩
  · rintro ⟨p, hp, hw⟩
    exact ⟨p.reverse, hp.reverse, by rw [Path.vertices_reverse, List.mem_reverse]; exact hw⟩

theorem pairAdmissibleVerts_inter_ramified (Γ : SerreGraph) (R : Set Γ.V) {v v' : Γ.V}
    (h : AreAdjacentRamified Γ R v v') :
    pairAdmissibleVerts Γ R v v' ∩ R = {v, v'} := by
  obtain ⟨p₀, hp₀⟩ := h
  ext w
  simp only [Set.mem_inter_iff, pairAdmissibleVerts, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨p, hp, hw⟩, hwR⟩
    rcases (Path.mem_vertices_iff Γ p w).mp hw with rfl | hw_int | rfl
    · exact Or.inl rfl
    · exact absurd hwR (hp.2.2.2.2 w hw_int)
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨p₀, hp₀, Path.start_mem_vertices Γ p₀⟩, hp₀.1⟩
    · exact ⟨⟨p₀, hp₀, Path.end_mem_vertices Γ p₀⟩, hp₀.2.1⟩

/-- Open admissible paths between `v` and `v'`. -/
abbrev OpenAdmissiblePath (Γ : SerreGraph) (R : Set Γ.V) (v v' : Γ.V) : Type _ :=
  {p : Γ.Path v v' // IsOpenAdmissiblePath Γ R v v' p}

/-- Closed admissible paths based at `v`. -/
abbrev ClosedAdmissiblePath (Γ : SerreGraph) (R : Set Γ.V) (v : Γ.V) : Type _ :=
  {p : Γ.Path v v // IsClosedAdmissiblePath Γ R v p}

/-- All open admissible paths across all ordered pairs of ramified vertices. -/
abbrev TotalOpenAdmissiblePath (Γ : SerreGraph) (R : Set Γ.V) : Type _ :=
  Σ (v v' : Γ.V), OpenAdmissiblePath Γ R v v'

/-- The overlap graph `X̃(v, v')` on open admissible paths between `v` and `v'`, where two
distinct paths are adjacent if they share at least one undirected edge. -/
@[expose] def pairOverlapGraph (Γ : SerreGraph) (R : Set Γ.V) (v v' : Γ.V) :
    SimpleGraph (OpenAdmissiblePath Γ R v v') where
  Adj p q := p ≠ q ∧ ¬ Disjoint (Path.edgeSet Γ p.1) (Path.edgeSet Γ q.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The overlap graph on closed admissible paths based at `v`. -/
@[expose] def closedOverlapGraph (Γ : SerreGraph) (R : Set Γ.V) (v : Γ.V) :
    SimpleGraph (ClosedAdmissiblePath Γ R v) where
  Adj p q := p ≠ q ∧ ¬ Disjoint (Path.edgeSet Γ p.1) (Path.edgeSet Γ q.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The total overlap graph `X̃` on all open admissible paths in `Γ`. -/
@[expose] def totalOverlapGraph (Γ : SerreGraph) (R : Set Γ.V) :
    SimpleGraph (TotalOpenAdmissiblePath Γ R) where
  Adj x y := x ≠ y ∧ ¬ Disjoint (Path.edgeSet Γ x.2.2.1) (Path.edgeSet Γ y.2.2.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem pairOverlapGraph_adj (Γ : SerreGraph) (R : Set Γ.V) (v v' : Γ.V)
    (p q : OpenAdmissiblePath Γ R v v') :
    (pairOverlapGraph Γ R v v').Adj p q ↔
      p ≠ q ∧ ¬ Disjoint (Path.edgeSet Γ p.1) (Path.edgeSet Γ q.1) := Iff.rfl

@[simp] theorem closedOverlapGraph_adj (Γ : SerreGraph) (R : Set Γ.V) (v : Γ.V)
    (p q : ClosedAdmissiblePath Γ R v) :
    (closedOverlapGraph Γ R v).Adj p q ↔
      p ≠ q ∧ ¬ Disjoint (Path.edgeSet Γ p.1) (Path.edgeSet Γ q.1) := Iff.rfl

@[simp] theorem totalOverlapGraph_adj (Γ : SerreGraph) (R : Set Γ.V)
    (x y : TotalOpenAdmissiblePath Γ R) :
    (totalOverlapGraph Γ R).Adj x y ↔
      x ≠ y ∧ ¬ Disjoint (Path.edgeSet Γ x.2.2.1) (Path.edgeSet Γ y.2.2.1) := Iff.rfl

/-- Two open admissible paths with overlapping edge sets are reachable in `totalOverlapGraph`. -/
theorem totalOverlapGraph_reachable_of_non_disjoint {Γ : SerreGraph} {R : Set Γ.V}
    (x y : TotalOpenAdmissiblePath Γ R)
    (h : ¬ Disjoint (Path.edgeSet Γ x.2.2.1) (Path.edgeSet Γ y.2.2.1)) :
    (totalOverlapGraph Γ R).Reachable x y := by
  by_cases heq : x = y
  · rw [heq]
  · exact SimpleGraph.Adj.reachable ⟨heq, h⟩

/-- A graph `(Γ, R)` has a weak segment decomposition if no edge in `X̃` joins paths with
different unordered pairs of ramified endpoints. -/
@[expose] def HasWeakSegmentDecomposition (Γ : SerreGraph) (R : Set Γ.V) : Prop :=
  ∀ x y : TotalOpenAdmissiblePath Γ R,
    (totalOverlapGraph Γ R).Adj x y → s(x.1, x.2.1) = s(y.1, y.2.1)

theorem hasWeakSegmentDecomposition_iff (Γ : SerreGraph) (R : Set Γ.V) :
    HasWeakSegmentDecomposition Γ R ↔
      ∀ x y : TotalOpenAdmissiblePath Γ R,
        (totalOverlapGraph Γ R).Adj x y → s(x.1, x.2.1) = s(y.1, y.2.1) := Iff.rfl

/-- Open admissible paths with distinct unordered endpoint pairs share no undirected edges. -/
@[expose] def PairwiseEdgeDisjointOpenAdmissible (Γ : SerreGraph) (R : Set Γ.V) : Prop :=
  ∀ ⦃v₁ v₁' v₂ v₂' : Γ.V⦄ (p₁ : Γ.Path v₁ v₁') (p₂ : Γ.Path v₂ v₂'),
    IsOpenAdmissiblePath Γ R v₁ v₁' p₁ → IsOpenAdmissiblePath Γ R v₂ v₂' p₂ →
    s(v₁, v₁') ≠ s(v₂, v₂') → Disjoint (Path.edgeSet Γ p₁) (Path.edgeSet Γ p₂)

theorem hasWeakSegmentDecomposition_iff_pairwiseEdgeDisjoint (Γ : SerreGraph) (R : Set Γ.V) :
    HasWeakSegmentDecomposition Γ R ↔ PairwiseEdgeDisjointOpenAdmissible Γ R := by
  refine ⟨fun h v₁ v₁' v₂ v₂' p₁ p₂ hp₁ hp₂ hpair ↦ ?_, fun h x y hadj ↦ ?_⟩
  · by_contra hnd
    have hne : (⟨v₁, v₁', ⟨p₁, hp₁⟩⟩ : TotalOpenAdmissiblePath Γ R) ≠
        ⟨v₂, v₂', ⟨p₂, hp₂⟩⟩ := by
      intro heq
      have hpairs : s(v₁, v₁') = s(v₂, v₂') := by
        cases heq
        rfl
      exact hpair hpairs
    exact hpair (h _ _ ⟨hne, hnd⟩)
  · by_contra hpair
    exact hadj.2 (h x.2.2.1 y.2.2.1 x.2.2.2 y.2.2.2 hpair)

private theorem openAdmissible_splice {Γ : SerreGraph} {R : Set Γ.V} {a w b : Γ.V}
    (q : Γ.Path a w) (r : Γ.Path w b)
    (haR : a ∈ R) (hbR : b ∈ R) (hab : a ≠ b) (hwR : w ∉ R)
    (hq_nd : (Path.vertices Γ q).Nodup) (hr_nd : (Path.vertices Γ r).Nodup)
    (hq_int : ∀ x ∈ Path.internalVertices Γ q, x ∉ R)
    (hr_int : ∀ x ∈ Path.internalVertices Γ r, x ∉ R)
    (hdisj : ∀ x ∈ (Path.vertices Γ q).dropLast, x ∉ Path.vertices Γ r) :
    IsOpenAdmissiblePath Γ R a b (q.comp r) := by
  have hnd : (Path.vertices Γ (q.comp r)).Nodup := by
    rw [Path.vertices_comp_eq_dropLast]
    exact List.nodup_append.mpr ⟨hq_nd.sublist (Path.dropLast_vertices_sublist Γ q), hr_nd,
      fun x hx y hy hxy ↦ hdisj x hx (hxy ▸ hy)⟩
  refine ⟨haR, hbR, hab, hnd, fun x hx ↦ ?_⟩
  rcases List.mem_append.mp (Path.internalVertices_comp_subset Γ q r hx) with hx1 | hx_ri
  · rcases List.mem_append.mp hx1 with hx_qi | hxw
    · exact hq_int x hx_qi
    · rw [List.mem_singleton] at hxw
      exact hxw ▸ hwR
  · exact hr_int x hx_ri

private theorem IsSimpleClosedPathAt.split_nodup {Γ : SerreGraph} {R : Set Γ.V} {v w : Γ.V}
    {q : Γ.Path v w} {r : Γ.Path w v}
    (hp : IsSimpleClosedPathAt Γ R v (q.comp r)) (hq : 0 < q.length) (hw : w ≠ v) :
    (Path.vertices Γ q).Nodup ∧ (Path.vertices Γ r).Nodup ∧
      w ∈ Path.internalVertices Γ (q.comp r) ∧
      (∀ x ∈ Path.internalVertices Γ q, x ∉ R) ∧
      (∀ x ∈ Path.internalVertices Γ r, x ∉ R) := by
  have hr : 0 < r.length := by
    by_contra h0
    have hlen0 : r.length = 0 := Nat.eq_zero_of_not_pos h0
    exact hw (r.eq_of_length_zero hlen0)
  have hpq : 0 < (q.comp r).length := by simp [hq]
  have htail := hp.2.2.2.1
  rw [Path.vertices_eq_cons_internalVertices_append Γ (q.comp r) hpq, List.tail_cons,
    Path.internalVertices_comp Γ q r hq hr] at htail
  have htail' : ((Path.internalVertices Γ q ++ [w]) ++
      (Path.internalVertices Γ r ++ [v])).Nodup := by
    simpa only [List.append_assoc] using htail
  have hq_nd : (Path.vertices Γ q).Nodup := by
    rw [Path.vertices_eq_cons_internalVertices_append Γ q hq]
    have hsub1 : (Path.internalVertices Γ q ++ [w]).Sublist
        ((Path.internalVertices Γ q ++ [w]) ++ (Path.internalVertices Γ r ++ [v])) :=
      List.sublist_append_left _ _
    refine List.nodup_cons.mpr ⟨fun hv_in ↦ ?_, htail'.sublist hsub1⟩
    have hsub2 : ((Path.internalVertices Γ q ++ [w]) ++ [v]).Sublist
        ((Path.internalVertices Γ q ++ [w]) ++ (Path.internalVertices Γ r ++ [v])) :=
      (List.Sublist.refl _).append (List.sublist_append_right _ [v])
    have hnd2 := htail'.sublist hsub2
    exact (List.nodup_append.mp hnd2).2.2 v hv_in v (List.mem_singleton_self v) rfl
  have hr_nd : (Path.vertices Γ r).Nodup := by
    rw [Path.vertices_eq_cons_internalVertices_append Γ r hr]
    have hsub3 : ([w] ++ (Path.internalVertices Γ r ++ [v])).Sublist
        ((Path.internalVertices Γ q ++ [w]) ++ (Path.internalVertices Γ r ++ [v])) :=
      (List.sublist_append_right _ [w]).append (List.Sublist.refl _)
    exact htail'.sublist (by simpa only [List.singleton_append] using hsub3)
  have hw_int : w ∈ Path.internalVertices Γ (q.comp r) := by
    rw [Path.internalVertices_comp Γ q r hq hr]
    simp
  refine ⟨hq_nd, hr_nd, hw_int, fun x hx ↦ hp.2.2.2.2 x ?_, fun x hx ↦ hp.2.2.2.2 x ?_⟩
  · rw [Path.internalVertices_comp Γ q r hq hr]
    exact List.mem_append_left _ (List.mem_append_left _ hx)
  · rw [Path.internalVertices_comp Γ q r hq hr]
    exact List.mem_append_right _ hx

private theorem IsOpenAdmissiblePath.split_nodup {Γ : SerreGraph} {R : Set Γ.V} {v v' w : Γ.V}
    {q : Γ.Path v w} {r : Γ.Path w v'}
    (hp : IsOpenAdmissiblePath Γ R v v' (q.comp r)) :
    (Path.vertices Γ q).Nodup ∧ (Path.vertices Γ r).Nodup ∧
      (∀ x ∈ Path.internalVertices Γ q, x ∉ R) ∧
      (∀ x ∈ Path.internalVertices Γ r, x ∉ R) := by
  have hnd := hp.2.2.2.1
  refine ⟨hnd.sublist (Path.vertices_sublist_comp_left Γ q r),
    hnd.sublist (Path.vertices_sublist_comp_right Γ q r), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · cases q with
    | nil => simp at hx
    | cons q' e =>
      have hq_pos : 0 < (q'.cons e).length := by simp
      refine hp.2.2.2.2 x ?_
      cases r with
      | nil => simpa using hx
      | cons r' f =>
        rw [Path.internalVertices_comp Γ (q'.cons e) (r'.cons f) hq_pos (by simp)]
        exact List.mem_append_left _ (List.mem_append_left _ hx)
  · cases r with
    | nil => simp at hx
    | cons r' f =>
      have hr_pos : 0 < (r'.cons f).length := by simp
      refine hp.2.2.2.2 x ?_
      cases q with
      | nil => simpa using hx
      | cons q' e =>
        rw [Path.internalVertices_comp Γ (q'.cons e) (r'.cons f) (by simp) hr_pos]
        exact List.mem_append_right _ hx

/-- An open admissible path and a closed admissible path have disjoint internal vertices. -/
theorem internalVertices_open_closed_disjoint {Γ : SerreGraph} {R : Set Γ.V}
    {v₁ v₁' v₂ : Γ.V} {p₁ : Γ.Path v₁ v₁'} {p₂ : Γ.Path v₂ v₂}
    (hp₁ : IsOpenAdmissiblePath Γ R v₁ v₁' p₁)
    (hp₂ : IsClosedAdmissiblePath Γ R v₂ p₂) :
    ∀ u, u ∈ Path.internalVertices Γ p₁ → u ∉ Path.internalVertices Γ p₂ := by
  intro u hu₁ hu₂
  by_cases hv₂1 : v₂ = v₁
  · subst hv₂1
    exact hp₂.2 u hu₂ v₁' hp₁.2.1 hp₁.2.2.1.symm p₁ hp₁ hu₁
  · by_cases hv₂1' : v₂ = v₁'
    · subst hv₂1'
      exact hp₂.2 u hu₂ v₁ hp₁.1 hp₁.2.2.1 p₁.reverse hp₁.reverse
        (by rw [Path.internalVertices_reverse, List.mem_reverse]; exact hu₁)
    · have hv₂_not : v₂ ∉ Path.vertices Γ p₁ := by
        intro hmem
        rcases (Path.mem_vertices_iff Γ p₁ v₂).mp hmem with rfl | hint | rfl
        · exact hv₂1 rfl
        · exact hp₁.2.2.2.2 v₂ hint hp₂.1.1
        · exact hv₂1' rfl
      obtain ⟨w, q₂, r₂, _, hw₁, rfl, hmin⟩ := Path.exists_first_mem_internalVertices Γ p₂
        {x | x ∈ Path.vertices Γ p₁} ⟨u, hu₂, Path.internalVertices_subset_vertices Γ p₁ hu₁⟩
      have hw_ne_v₂ : w ≠ v₂ := fun h ↦ hv₂_not (h ▸ hw₁)
      have hq₂_pos : 0 < q₂.length :=
        Nat.pos_of_ne_zero fun h ↦ hw_ne_v₂ (q₂.eq_of_length_zero h).symm
      obtain ⟨hq₂_nd, _, hw_int₂, hq₂_int, _⟩ := hp₂.1.split_nodup hq₂_pos hw_ne_v₂
      have hwR : w ∉ R := hp₂.1.2.2.2.2 w hw_int₂
      obtain ⟨q₁, r₁, rfl⟩ := Path.exists_comp_of_mem_vertices Γ p₁ hw₁
      obtain ⟨_, hr₁_nd, _, hr₁_int⟩ := hp₁.split_nodup
      have hq_splice := openAdmissible_splice q₂ r₁ hp₂.1.1 hp₁.2.1 hv₂1' hwR hq₂_nd hr₁_nd
        hq₂_int hr₁_int (fun x hx hx_r₁ ↦ hmin x hx (by
          rw [Path.vertices_comp_eq_dropLast]
          exact List.mem_append_right _ hx_r₁))
      have hw_in_splice : w ∈ Path.internalVertices Γ (q₂.comp r₁) := by
        refine Path.mem_internalVertices_of_mem_vertices Γ (q₂.comp r₁) ?_ hw_ne_v₂
          (fun h ↦ hwR (h ▸ hp₁.2.1))
        rw [Path.vertices_comp_eq_dropLast]
        exact List.mem_append_right _ (Path.start_mem_vertices Γ r₁)
      exact hp₂.2 w hw_int₂ v₁' hp₁.2.1 (Ne.symm hv₂1') (q₂.comp r₁) hq_splice hw_in_splice

/-- Closed admissible paths at distinct ramified vertices have disjoint internal vertices. -/
theorem internalVertices_closed_closed_disjoint_of_ne {Γ : SerreGraph} {R : Set Γ.V}
    {v₁ v₂ : Γ.V} {p₁ : Γ.Path v₁ v₁} {p₂ : Γ.Path v₂ v₂}
    (hp₁ : IsClosedAdmissiblePath Γ R v₁ p₁)
    (hp₂ : IsClosedAdmissiblePath Γ R v₂ p₂) (hne : v₁ ≠ v₂) :
    ∀ u, u ∈ Path.internalVertices Γ p₁ → u ∉ Path.internalVertices Γ p₂ := by
  intro u hu₁ hu₂
  have hv₂_not : v₂ ∉ Path.vertices Γ p₁ := by
    intro hmem
    rcases (Path.mem_vertices_iff Γ p₁ v₂).mp hmem with rfl | hint | rfl
    · exact hne rfl
    · exact hp₁.1.2.2.2.2 v₂ hint hp₂.1.1
    · exact hne rfl
  obtain ⟨w, q₂, r₂, _, hw₁, rfl, hmin⟩ := Path.exists_first_mem_internalVertices Γ p₂
    {x | x ∈ Path.vertices Γ p₁} ⟨u, hu₂, Path.internalVertices_subset_vertices Γ p₁ hu₁⟩
  have hw_ne_v₂ : w ≠ v₂ := fun h ↦ hv₂_not (h ▸ hw₁)
  have hq₂_pos : 0 < q₂.length := Nat.pos_of_ne_zero fun h ↦ hw_ne_v₂ (q₂.eq_of_length_zero h).symm
  obtain ⟨hq₂_nd, _, hw_int₂, hq₂_int, _⟩ := hp₂.1.split_nodup hq₂_pos hw_ne_v₂
  have hwR : w ∉ R := hp₂.1.2.2.2.2 w hw_int₂
  have hw_ne_v₁ : w ≠ v₁ := fun h ↦ hwR (h ▸ hp₁.1.1)
  obtain ⟨q₁, r₁, rfl⟩ := Path.exists_comp_of_mem_vertices Γ p₁ hw₁
  have hq₁_pos : 0 < q₁.length := Nat.pos_of_ne_zero fun h ↦ hw_ne_v₁ (q₁.eq_of_length_zero h).symm
  obtain ⟨_, hr₁_nd, _, _, hr₁_int⟩ := hp₁.1.split_nodup hq₁_pos hw_ne_v₁
  have hq_splice := openAdmissible_splice q₂ r₁ hp₂.1.1 hp₁.1.1 hne.symm hwR hq₂_nd hr₁_nd
    hq₂_int hr₁_int (fun x hx hx_r₁ ↦ hmin x hx (by
      rw [Path.vertices_comp_eq_dropLast]
      exact List.mem_append_right _ hx_r₁))
  have hw_in_splice : w ∈ Path.internalVertices Γ (q₂.comp r₁) := by
    refine Path.mem_internalVertices_of_mem_vertices Γ (q₂.comp r₁) ?_ hw_ne_v₂ hw_ne_v₁
    rw [Path.vertices_comp_eq_dropLast]
    exact List.mem_append_right _ (Path.start_mem_vertices Γ r₁)
  exact hp₂.2 w hw_int₂ v₁ hp₁.1.1 hne (q₂.comp r₁) hq_splice hw_in_splice

/-- Under a weak segment decomposition, open admissible paths between distinct unordered pairs of
ramified vertices have disjoint internal vertices. -/
theorem internalVertices_open_open_disjoint_of_ne_pair {Γ : SerreGraph} {R : Set Γ.V}
    (hweak : HasWeakSegmentDecomposition Γ R)
    {v₁ v₁' v₂ v₂' : Γ.V} {p₁ : Γ.Path v₁ v₁'} {p₂ : Γ.Path v₂ v₂'}
    (hp₁ : IsOpenAdmissiblePath Γ R v₁ v₁' p₁)
    (hp₂ : IsOpenAdmissiblePath Γ R v₂ v₂' p₂)
    (hpair : s(v₁, v₁') ≠ s(v₂, v₂')) :
    ∀ u, u ∈ Path.internalVertices Γ p₁ → u ∉ Path.internalVertices Γ p₂ := by
  have aux : ∀ ⦃a b c d : Γ.V⦄ (qa : Γ.Path a b) (qc : Γ.Path c d),
      IsOpenAdmissiblePath Γ R a b qa → IsOpenAdmissiblePath Γ R c d qc →
      c ≠ a → c ≠ b →
      ∀ u, u ∈ Path.internalVertices Γ qa → u ∉ Path.internalVertices Γ qc := by
    intro a b c d qa qc hqa hqc hca hcb u hu₁ hu₂
    have hc_not : c ∉ Path.vertices Γ qa := by
      intro hmem
      rcases (Path.mem_vertices_iff Γ qa c).mp hmem with rfl | hint | rfl
      · exact hca rfl
      · exact hqa.2.2.2.2 c hint hqc.1
      · exact hcb rfl
    obtain ⟨w, q₂, r₂, hr₂_pos, hw₁, rfl, hmin⟩ := Path.exists_first_mem_internalVertices Γ qc
      {x | x ∈ Path.vertices Γ qa} ⟨u, hu₂, Path.internalVertices_subset_vertices Γ qa hu₁⟩
    have hw_ne_c : w ≠ c := fun h ↦ hc_not (h ▸ hw₁)
    have hq₂_pos : 0 < q₂.length :=
      Nat.pos_of_ne_zero fun h ↦ hw_ne_c (q₂.eq_of_length_zero h).symm
    have hw_int₂ : w ∈ Path.internalVertices Γ (q₂.comp r₂) := by
      rw [Path.internalVertices_comp Γ q₂ r₂ hq₂_pos hr₂_pos]; simp
    have hwR : w ∉ R := hqc.2.2.2.2 w hw_int₂
    obtain ⟨q₁, r₁, hqa_eq⟩ := Path.exists_comp_of_mem_vertices Γ qa hw₁
    have hqa' : IsOpenAdmissiblePath Γ R a b (q₁.comp r₁) := hqa_eq ▸ hqa
    obtain ⟨hq₂_nd, _, hq₂_int, _⟩ := hqc.split_nodup
    obtain ⟨_, hr₁_nd, _, hr₁_int⟩ := hqa'.split_nodup
    have hq_splice := openAdmissible_splice q₂ r₁ hqc.1 hqa.2.1 hcb hwR hq₂_nd hr₁_nd
      hq₂_int hr₁_int (fun x hx hx_r₁ ↦ hmin x hx (by
        rw [hqa_eq, Path.vertices_comp_eq_dropLast]
        exact List.mem_append_right _ hx_r₁))
    have hr₁_pos : 0 < r₁.length :=
      Nat.pos_of_ne_zero fun h ↦ hwR (r₁.eq_of_length_zero h ▸ hqa.2.1)
    have hdisj_edges := (hasWeakSegmentDecomposition_iff_pairwiseEdgeDisjoint Γ R).mp hweak
      (q₁.comp r₁) (q₂.comp r₁) hqa' hq_splice (fun hsym ↦ by
        rcases Sym2.eq_iff.mp hsym with ⟨hca', _⟩ | ⟨_, hbc'⟩
        · exact hca hca'.symm
        · exact hcb hbc'.symm)
    cases r₁ with
    | nil => simp at hr₁_pos
    | cons r₁' f =>
      have hf_mem : Γ.edge f.1 ∈ Path.edgeSet Γ (q₁.comp (r₁'.cons f)) ∩
          Path.edgeSet Γ (q₂.comp (r₁'.cons f)) := by simp
      exact Set.disjoint_left.mp hdisj_edges hf_mem.1 hf_mem.2
  by_cases hv₂1 : v₂ = v₁
  · have hv₂'1' : v₂' ≠ v₁' := fun h ↦ hpair (by rw [hv₂1, h])
    have hv₂'1 : v₂' ≠ v₁ := hv₂1 ▸ hp₂.2.2.1.symm
    intro u hu₁ hu₂
    exact aux p₁ p₂.reverse hp₁ hp₂.reverse hv₂'1 hv₂'1' u hu₁
      (by rw [Path.internalVertices_reverse, List.mem_reverse]; exact hu₂)
  · by_cases hv₂1' : v₂ = v₁'
    · have hv₂'1 : v₂' ≠ v₁ := fun h ↦ hpair (by rw [hv₂1', h, Sym2.eq_swap])
      have hv₂'1' : v₂' ≠ v₁' := hv₂1' ▸ hp₂.2.2.1.symm
      intro u hu₁ hu₂
      exact aux p₁ p₂.reverse hp₁ hp₂.reverse hv₂'1 hv₂'1' u hu₁
        (by rw [Path.internalVertices_reverse, List.mem_reverse]; exact hu₂)
    · exact aux p₁ p₂ hp₁ hp₂ hv₂1 hv₂1'

/-- Two open admissible paths between `v` and `v'` with overlapping edge sets are reachable
in the pair overlap graph. -/
theorem pairOverlapGraph_reachable_of_non_disjoint {Γ : SerreGraph} {R : Set Γ.V}
    {v v' : Γ.V} (p₁ p₂ : OpenAdmissiblePath Γ R v v')
    (h : ¬ Disjoint (Path.edgeSet Γ p₁.1) (Path.edgeSet Γ p₂.1)) :
    (pairOverlapGraph Γ R v v').Reachable p₁ p₂ := by
  by_cases heq : p₁ = p₂
  · rw [heq]
  · exact SimpleGraph.Adj.reachable ⟨heq, h⟩

/-- Two closed admissible paths at `v` with overlapping edge sets are reachable in the closed
overlap graph. -/
theorem closedOverlapGraph_reachable_of_non_disjoint {Γ : SerreGraph} {R : Set Γ.V}
    {v : Γ.V} (p₁ p₂ : ClosedAdmissiblePath Γ R v)
    (h : ¬ Disjoint (Path.edgeSet Γ p₁.1) (Path.edgeSet Γ p₂.1)) :
    (closedOverlapGraph Γ R v).Reachable p₁ p₂ := by
  by_cases heq : p₁ = p₂
  · rw [heq]
  · exact SimpleGraph.Adj.reachable ⟨heq, h⟩

private theorem path_start_mem_dropLast_vertices {Γ : SerreGraph} {a b : Γ.V}
    (p : Γ.Path a b) (hp : 0 < p.length) : a ∈ (Path.vertices Γ p).dropLast := by
  cases p with
  | nil => simp at hp
  | cons p' e =>
    rw [Path.vertices_cons, List.dropLast_concat]
    exact Path.start_mem_vertices Γ p'

/-- Open admissible paths between `v` and `v'` in distinct connected components of
`pairOverlapGraph Γ R v v'` have disjoint internal vertices. -/
theorem internalVertices_open_open_disjoint_of_not_reachable {Γ : SerreGraph}
    {R : Set Γ.V} {v v' : Γ.V} (p₁ p₂ : OpenAdmissiblePath Γ R v v')
    (hnot : ¬ (pairOverlapGraph Γ R v v').Reachable p₁ p₂) :
    ∀ u, u ∈ Path.internalVertices Γ p₁.1 → u ∉ Path.internalVertices Γ p₂.1 := by
  intro u hu₁ hu₂
  obtain ⟨x, e₂, p₂', hp₂_eq⟩ := Path.exists_toPath_comp_of_pos Γ p₂.1 p₂.2.length_pos
  have hp₂' : IsOpenAdmissiblePath Γ R v v' (e₂.toPath.comp p₂') := hp₂_eq ▸ p₂.2
  have hu₂' : u ∈ Path.internalVertices Γ (e₂.toPath.comp p₂') := hp₂_eq ▸ hu₂
  have hu_in_p₂' : u ∈ Path.vertices Γ p₂' := by
    have hsub := Path.internalVertices_subset_vertices Γ (e₂.toPath.comp p₂') hu₂'
    rw [Path.vertices_toPath_comp] at hsub
    rcases List.mem_cons.mp hsub with rfl | hmem
    · exact absurd hu₁ p₁.2.not_mem_internalVertices_endpoints.1
    · exact hmem
  have hu_ne_v' : u ≠ v' := fun h ↦ p₁.2.not_mem_internalVertices_endpoints.2 (h ▸ hu₁)
  obtain ⟨w, q₂', r₂', hw₁, hp₂'_eq, hmin⟩ := Path.exists_first_mem_vertices Γ p₂'
    {z | z ∈ Path.vertices Γ p₁.1} ⟨u, hu_in_p₂', Path.internalVertices_subset_vertices Γ p₁.1 hu₁⟩
  have hq₂'_eq : e₂.toPath.comp p₂' = (e₂.toPath.comp q₂').comp r₂' := by
    rw [hp₂'_eq, Quiver.Path.comp_assoc]
  have hp₂'' : IsOpenAdmissiblePath Γ R v v' ((e₂.toPath.comp q₂').comp r₂') := hq₂'_eq ▸ hp₂'
  obtain ⟨hq₂_nd, _, hq₂_int, _⟩ := hp₂''.split_nodup
  have hw_ne_v : w ≠ v := by
    intro hwv
    have hnd := hp₂'.2.2.2.1
    rw [Path.vertices_toPath_comp, hp₂'_eq] at hnd
    exact (List.nodup_cons.mp hnd).1 (by
      rw [Path.vertices_comp, ← hwv]
      exact List.mem_append_left _ (Path.end_mem_vertices Γ q₂'))
  have hw_ne_v' : w ≠ v' := by
    intro hwv'
    cases r₂' with
    | nil =>
      rw [Quiver.Path.comp_nil] at hp₂'_eq
      rw [hp₂'_eq] at hu_in_p₂'
      have hu_dl : u ∈ (Path.vertices Γ q₂').dropLast := by
        cases q₂' with
        | nil =>
          simp only [Path.vertices_nil, List.mem_singleton] at hu_in_p₂'
          exact absurd hu_in_p₂' hu_ne_v'
        | @cons y v' q₂'' f =>
          rw [Path.vertices_cons, List.dropLast_concat]
          rw [Path.vertices_cons, List.mem_append, List.mem_singleton] at hu_in_p₂'
          exact hu_in_p₂'.resolve_right hu_ne_v'
      exact hmin u hu_dl (Path.internalVertices_subset_vertices Γ p₁.1 hu₁)
    | @cons y v' r₂'' f =>
      have hnd := hp₂''.2.2.2.1
      rw [Path.vertices_comp,
        Path.vertices_eq_cons_internalVertices_append Γ (r₂''.cons f) (by simp),
        List.tail_cons] at hnd
      exact (List.nodup_append.mp hnd).2.2 w (Path.end_mem_vertices Γ (e₂.toPath.comp q₂'))
        v' (List.mem_append_right _ (List.mem_singleton_self v')) hwv'
  have hw_int₁ : w ∈ Path.internalVertices Γ p₁.1 :=
    Path.mem_internalVertices_of_mem_vertices Γ p₁.1 hw₁ hw_ne_v hw_ne_v'
  have hwR : w ∉ R := p₁.2.2.2.2.2 w hw_int₁
  obtain ⟨q₁, r₁, hp₁_eq⟩ := Path.exists_comp_of_mem_vertices Γ p₁.1 hw₁
  have hp₁' : IsOpenAdmissiblePath Γ R v v' (q₁.comp r₁) := hp₁_eq ▸ p₁.2
  obtain ⟨_, hr₁_nd, _, hr₁_int⟩ := hp₁'.split_nodup
  have hq₁_pos : 0 < q₁.length := Nat.pos_of_ne_zero fun h ↦ hw_ne_v (q₁.eq_of_length_zero h).symm
  have hr₁_pos : 0 < r₁.length := Nat.pos_of_ne_zero fun h ↦ hw_ne_v' (r₁.eq_of_length_zero h)
  have hq_splice := openAdmissible_splice (e₂.toPath.comp q₂') r₁ p₁.2.1 p₁.2.2.1 p₁.2.2.2.1
    hwR hq₂_nd hr₁_nd hq₂_int hr₁_int (fun z hz hz_r₁ ↦ by
      rw [Path.vertices_toPath_comp] at hz
      have hne_nil : Path.vertices Γ q₂' ≠ [] := Path.vertices_ne_nil Γ q₂'
      cases hq2v : Path.vertices Γ q₂' with
      | nil => exact absurd hq2v hne_nil
      | cons a as =>
        rw [hq2v, List.dropLast_cons_of_ne_nil (by simp), List.mem_cons] at hz
        rcases hz with rfl | hz'
        · have hnd := hp₁'.2.2.2.1
          rw [Path.vertices_comp_eq_dropLast] at hnd
          exact (List.nodup_append.mp hnd).2.2 z
            (path_start_mem_dropLast_vertices q₁ hq₁_pos) z hz_r₁ rfl
        · refine hmin z (by rw [hq2v]; exact hz') ?_
          rw [hp₁_eq, Path.vertices_comp_eq_dropLast]
          exact List.mem_append_right _ hz_r₁)
  let q_mid : OpenAdmissiblePath Γ R v v' := ⟨(e₂.toPath.comp q₂').comp r₁, hq_splice⟩
  have hreach1 : (pairOverlapGraph Γ R v v').Reachable p₁ q_mid := by
    refine pairOverlapGraph_reachable_of_non_disjoint p₁ q_mid ?_
    cases r₁ with
    | nil => simp at hr₁_pos
    | cons r₁' f =>
      rw [Set.not_disjoint_iff]
      exact ⟨Γ.edge f.1, by rw [hp₁_eq]; simp, by simp [q_mid]⟩
  have hreach2 : (pairOverlapGraph Γ R v v').Reachable q_mid p₂ := by
    refine pairOverlapGraph_reachable_of_non_disjoint q_mid p₂ ?_
    rw [Set.not_disjoint_iff]
    refine ⟨Γ.edge e₂.1, ?_, ?_⟩
    · simp [q_mid, Quiver.Hom.toPath]
    · rw [hp₂_eq]
      simp [Quiver.Hom.toPath]
  exact hnot (hreach1.trans hreach2)

/-- Closed admissible paths at `v` in distinct connected components of `closedOverlapGraph Γ R v`
have disjoint internal vertices. -/
theorem internalVertices_closed_closed_disjoint_of_not_reachable {Γ : SerreGraph}
    {R : Set Γ.V} {v : Γ.V} (p₁ p₂ : ClosedAdmissiblePath Γ R v)
    (hnot : ¬ (closedOverlapGraph Γ R v).Reachable p₁ p₂) :
    ∀ u, u ∈ Path.internalVertices Γ p₁.1 → u ∉ Path.internalVertices Γ p₂.1 := by
  intro u hu₁ hu₂
  obtain ⟨x, e₂, p₂', hp₂_eq⟩ := Path.exists_toPath_comp_of_pos Γ p₂.1 p₂.2.1.2.1
  have hp₂' : IsClosedAdmissiblePath Γ R v (e₂.toPath.comp p₂') := hp₂_eq ▸ p₂.2
  have hu₂' : u ∈ Path.internalVertices Γ (e₂.toPath.comp p₂') := hp₂_eq ▸ hu₂
  have hu_ne_v : u ≠ v := fun h ↦ p₁.2.1.2.2.2.2 u hu₁ (h ▸ p₁.2.1.1)
  have hu_in_p₂' : u ∈ Path.vertices Γ p₂' := by
    have hsub := Path.internalVertices_subset_vertices Γ (e₂.toPath.comp p₂') hu₂'
    rw [Path.vertices_toPath_comp] at hsub
    exact (List.mem_cons.mp hsub).resolve_left hu_ne_v
  obtain ⟨w, q₂', r₂', hw₁, hp₂'_eq, hmin⟩ := Path.exists_first_mem_vertices Γ p₂'
    {z | z ∈ Path.vertices Γ p₁.1} ⟨u, hu_in_p₂', Path.internalVertices_subset_vertices Γ p₁.1 hu₁⟩
  have hp₂'_nd : (Path.vertices Γ p₂').Nodup := by
    have htail := hp₂'.1.2.2.2.1
    rw [Path.vertices_toPath_comp, List.tail_cons] at htail
    exact htail
  have hw_ne_v : w ≠ v := by
    intro hwv
    cases r₂' with
    | nil =>
      rw [Quiver.Path.comp_nil] at hp₂'_eq
      rw [hp₂'_eq] at hu_in_p₂'
      have hu_dl : u ∈ (Path.vertices Γ q₂').dropLast := by
        cases q₂' with
        | nil =>
          simp only [Path.vertices_nil, List.mem_singleton] at hu_in_p₂'
          exact absurd hu_in_p₂' hu_ne_v
        | @cons y w q₂'' f =>
          rw [Path.vertices_cons, List.dropLast_concat]
          rw [Path.vertices_cons, List.mem_append, List.mem_singleton] at hu_in_p₂'
          exact hu_in_p₂'.resolve_right hu_ne_v
      exact hmin u hu_dl (Path.internalVertices_subset_vertices Γ p₁.1 hu₁)
    | @cons y v r₂'' f =>
      have hnd := hp₂'_nd
      rw [hp₂'_eq, Path.vertices_comp,
        Path.vertices_eq_cons_internalVertices_append Γ (r₂''.cons f) (by simp),
        List.tail_cons] at hnd
      exact (List.nodup_append.mp hnd).2.2 w (Path.end_mem_vertices Γ q₂')
        v (List.mem_append_right _ (List.mem_singleton_self v)) hwv
  have hq₂'_eq : e₂.toPath.comp p₂' = (e₂.toPath.comp q₂').comp r₂' := by
    rw [hp₂'_eq, Quiver.Path.comp_assoc]
  have hp₂'' : IsSimpleClosedPathAt Γ R v ((e₂.toPath.comp q₂').comp r₂') :=
    hq₂'_eq ▸ hp₂'.1
  obtain ⟨hq₂_nd, _, hw_int₂, hq₂_int, _⟩ := hp₂''.split_nodup (by simp) hw_ne_v
  have hwR : w ∉ R := hp₂''.2.2.2.2 w hw_int₂
  have hw_int₁ : w ∈ Path.internalVertices Γ p₁.1 :=
    Path.mem_internalVertices_of_mem_vertices Γ p₁.1 hw₁ hw_ne_v hw_ne_v
  obtain ⟨q₁, r₁, hp₁_eq⟩ := Path.exists_comp_of_mem_vertices Γ p₁.1 hw₁
  have hq₁_pos : 0 < q₁.length := Nat.pos_of_ne_zero fun h ↦ hw_ne_v (q₁.eq_of_length_zero h).symm
  have hr₁_pos : 0 < r₁.length := Nat.pos_of_ne_zero fun h ↦ hw_ne_v (r₁.eq_of_length_zero h)
  have hp₁' : IsSimpleClosedPathAt Γ R v (q₁.comp r₁) := hp₁_eq ▸ p₁.2.1
  obtain ⟨_, hr₁_nd, _, _, hr₁_int⟩ := hp₁'.split_nodup hq₁_pos hw_ne_v
  let q₂ := e₂.toPath.comp q₂'
  by_cases hred : SerreGraph.Path.IsReduced Γ (q₂.comp r₁)
  · have hq_tail : (Path.vertices Γ (q₂.comp r₁)).tail.Nodup := by
      have hq₂_pos : 0 < q₂.length := by simp [q₂]
      rw [Path.vertices_eq_cons_internalVertices_append Γ (q₂.comp r₁) (by simp [hq₂_pos]),
        List.tail_cons, Path.internalVertices_comp Γ q₂ r₁ hq₂_pos hr₁_pos]
      have hsub_l : Path.internalVertices Γ q₂ ++ [w] = Path.vertices Γ q₂' := by
        cases q₂' with
        | nil => simp [q₂, Quiver.Hom.toPath]
        | @cons y w q₂'' f =>
          have hq2v : Path.vertices Γ (e₂.toPath.comp (q₂''.cons f)) =
              v :: (Path.internalVertices Γ (e₂.toPath.comp (q₂''.cons f)) ++ [w]) :=
            Path.vertices_eq_cons_internalVertices_append Γ (e₂.toPath.comp (q₂''.cons f))
              (by simp)
          rw [Path.vertices_toPath_comp, List.cons.injEq] at hq2v
          exact hq2v.2.symm
      have h1 : (Path.internalVertices Γ q₂ ++ [w]).Sublist (Path.vertices Γ p₂') := by
        rw [hp₂'_eq, hsub_l]
        exact Path.vertices_sublist_comp_left Γ q₂' r₂'
      have h2 : (Path.internalVertices Γ r₁ ++ [v]).Sublist (Path.vertices Γ r₁) := by
        rw [Path.vertices_eq_cons_internalVertices_append Γ r₁ hr₁_pos]
        exact List.sublist_cons_self _ _
      have hnd1 : (Path.internalVertices Γ q₂ ++ [w]).Nodup := hp₂'_nd.sublist h1
      have hnd2 : (Path.internalVertices Γ r₁ ++ [v]).Nodup := hr₁_nd.sublist h2
      have hres : ((Path.internalVertices Γ q₂ ++ [w]) ++
          (Path.internalVertices Γ r₁ ++ [v])).Nodup := by
        refine List.nodup_append.mpr ⟨hnd1, hnd2, fun z hz1 y hy hzy ↦ ?_⟩
        rw [← hzy] at hy
        rw [hsub_l] at hz1
        have hw_not_r₁ : w ∉ Path.internalVertices Γ r₁ ++ [v] := by
          have hr₁_nd' := hr₁_nd
          rw [Path.vertices_eq_cons_internalVertices_append Γ r₁ hr₁_pos] at hr₁_nd'
          exact (List.nodup_cons.mp hr₁_nd').1
        have hz_dl : z ∈ (Path.vertices Γ q₂').dropLast := by
          cases q₂' with
          | nil =>
            simp only [Path.vertices_nil, List.mem_singleton] at hz1
            exact absurd (hz1 ▸ hy) hw_not_r₁
          | @cons a w q₂'' f =>
            rw [Path.vertices_cons, List.dropLast_concat]
            rw [Path.vertices_cons, List.mem_append, List.mem_singleton] at hz1
            exact hz1.resolve_right (fun h ↦ hw_not_r₁ (h ▸ hy))
        refine hmin z hz_dl ?_
        rw [hp₁_eq, Path.vertices_comp_eq_dropLast]
        exact List.mem_append_right _ (h2.mem hy)
      simpa only [List.append_assoc] using hres
    have hq_simple : IsSimpleClosedPathAt Γ R v (q₂.comp r₁) := by
      refine ⟨p₁.2.1.1, by simp [q₂], hred, hq_tail, fun z hz ↦ ?_⟩
      rcases List.mem_append.mp (Path.internalVertices_comp_subset Γ q₂ r₁ hz) with hz1 | hzr
      · rcases List.mem_append.mp hz1 with hzq | hzw
        · exact hq₂_int z hzq
        · rw [List.mem_singleton] at hzw
          exact hzw ▸ hwR
      · exact hr₁_int z hzr
    have hq_adm : IsClosedAdmissiblePath Γ R v (q₂.comp r₁) := by
      refine ⟨hq_simple, fun z hz v' hv' hne s hs hzs ↦ ?_⟩
      rcases List.mem_append.mp (Path.internalVertices_comp_subset Γ q₂ r₁ hz) with hz1 | hzr
      · rcases List.mem_append.mp hz1 with hzq | hzw
        · have hzq2 : z ∈ Path.internalVertices Γ p₂.1 := by
            rw [hp₂_eq, hq₂'_eq]
            have hq2_pos : 0 < q₂.length := by simp [q₂]
            cases r₂' with
            | nil => simpa [q₂] using hzq
            | cons r₂'' f =>
              rw [Path.internalVertices_comp Γ q₂ (r₂''.cons f) hq2_pos (by simp)]
              exact List.mem_append_left _ (List.mem_append_left _ hzq)
          exact p₂.2.2 z hzq2 v' hv' hne s hs hzs
        · rw [List.mem_singleton] at hzw
          rw [hzw] at hzs
          exact p₂.2.2 w (hp₂_eq ▸ hq₂'_eq ▸ hw_int₂) v' hv' hne s hs hzs
      · have hzr1 : z ∈ Path.internalVertices Γ p₁.1 := by
          rw [hp₁_eq, Path.internalVertices_comp Γ q₁ r₁ hq₁_pos hr₁_pos]
          exact List.mem_append_right _ hzr
        exact p₁.2.2 z hzr1 v' hv' hne s hs hzs
    let q_mid : ClosedAdmissiblePath Γ R v := ⟨q₂.comp r₁, hq_adm⟩
    have hreach1 : (closedOverlapGraph Γ R v).Reachable p₁ q_mid := by
      refine closedOverlapGraph_reachable_of_non_disjoint p₁ q_mid ?_
      cases r₁ with
      | nil => simp at hr₁_pos
      | cons r₁' f =>
        rw [Set.not_disjoint_iff]
        exact ⟨Γ.edge f.1, by rw [hp₁_eq]; simp, by simp [q_mid]⟩
    have hreach2 : (closedOverlapGraph Γ R v).Reachable q_mid p₂ := by
      refine closedOverlapGraph_reachable_of_non_disjoint q_mid p₂ ?_
      rw [Set.not_disjoint_iff]
      refine ⟨Γ.edge e₂.1, ?_, ?_⟩
      · simp [q_mid, q₂, Quiver.Hom.toPath]
      · rw [hp₂_eq]
        simp [Quiver.Hom.toPath]
    exact hnot (hreach1.trans hreach2)
  · have hq₂_red : SerreGraph.Path.IsReduced Γ q₂ := by
      have hp2_red : SerreGraph.Path.IsReduced Γ ((e₂.toPath.comp q₂').comp r₂') :=
        hq₂'_eq ▸ hp₂_eq ▸ p₂.2.1.2.2.1
      exact (SerreGraph.Path.isReduced_comp_iff Γ q₂ r₂').mp hp2_red |>.1
    have hr₁_red : SerreGraph.Path.IsReduced Γ r₁ := by
      have hp1_red : SerreGraph.Path.IsReduced Γ (q₁.comp r₁) := hp₁_eq ▸ p₁.2.1.2.2.1
      exact (SerreGraph.Path.isReduced_comp_iff Γ q₁ r₁).mp hp1_red |>.2.1
    have hjunc : ¬ (∀ e ∈ (SerreGraph.Path.darts Γ q₂).getLast?,
        ∀ f ∈ (SerreGraph.Path.darts Γ r₁).head?, f ≠ Γ.rev e) := by
      intro hok
      exact hred ((SerreGraph.Path.isReduced_comp_iff Γ q₂ r₁).mpr ⟨hq₂_red, hr₁_red, hok⟩)
    push Not at hjunc
    obtain ⟨e_j, he_j, f_j, hf_j, hrev_eq⟩ := hjunc
    have hshare : ¬ Disjoint (Path.edgeSet Γ p₁.1) (Path.edgeSet Γ p₂.1) := by
      rw [Set.not_disjoint_iff]
      refine ⟨Γ.edge e_j, ?_, ?_⟩
      · rw [hp₁_eq, Path.edgeSet_comp]
        refine Set.mem_union_right _ ⟨f_j, List.mem_of_mem_head? hf_j, ?_⟩
        rw [hrev_eq, Γ.edge_rev]
      · rw [hp₂_eq, hq₂'_eq, Path.edgeSet_comp]
        exact Set.mem_union_left _ ⟨e_j, List.mem_of_mem_getLast? he_j, rfl⟩
    exact hnot (closedOverlapGraph_reachable_of_non_disjoint p₁ p₂ hshare)

/-- No undirected edge of an open admissible path is a self-loop. -/
theorem IsOpenAdmissiblePath.no_loop {Γ : SerreGraph} {R : Set Γ.V} {v v' : Γ.V}
    {p : Γ.Path v v'} (hp : IsOpenAdmissiblePath Γ R v v' p) {e : Γ.E}
    (he : Γ.edge e ∈ Path.edgeSet Γ p) : Γ.src e ≠ Γ.tgt e := by
  intro hloop
  obtain ⟨d, hd, hde⟩ := he
  have hd_loop : Γ.src d = Γ.tgt d := by
    rcases (Γ.edge_eq_iff d e).mp hde with rfl | rfl
    · exact hloop
    · simpa using hloop.symm
  obtain ⟨q, r, rfl⟩ := SerreGraph.Path.exists_eq_cons_comp_of_mem_darts Γ p hd
  have hnd := hp.2.2.2.1.sublist (Path.vertices_sublist_comp_left Γ (q.cons (Γ.dart d)) r)
  rw [Path.vertices_cons] at hnd
  have hdisj := (List.nodup_append.mp hnd).2.2
  exact hdisj (Γ.src d) (Path.end_mem_vertices Γ q) (Γ.tgt d)
    (List.mem_singleton_self _) hd_loop

/-- An open admissible path and a closed admissible path have disjoint undirected edge sets. -/
theorem edgeSet_open_closed_disjoint {Γ : SerreGraph} {R : Set Γ.V}
    {v₁ v₁' v₂ : Γ.V} {p₁ : Γ.Path v₁ v₁'} {p₂ : Γ.Path v₂ v₂}
    (hp₁ : IsOpenAdmissiblePath Γ R v₁ v₁' p₁)
    (hp₂ : IsClosedAdmissiblePath Γ R v₂ p₂) :
    Disjoint (Path.edgeSet Γ p₁) (Path.edgeSet Γ p₂) := by
  rw [Set.disjoint_left]
  intro q hq₁ hq₂
  obtain ⟨e, rfl⟩ := Γ.edge_surjective q
  obtain ⟨hsrc₁, htgt₁⟩ := Path.endpoints_mem_of_mem_edgeSet Γ p₁ hq₁
  obtain ⟨hsrc₂, htgt₂⟩ := Path.endpoints_mem_of_mem_edgeSet Γ p₂ hq₂
  have check : ∀ u, u ∈ Path.vertices Γ p₁ → u ∈ Path.vertices Γ p₂ → u ≠ v₂ → False := by
    intro u hu_p₁ hu_p₂ hu_ne
    have hu₂ : u ∈ Path.internalVertices Γ p₂ :=
      Path.mem_internalVertices_of_mem_vertices Γ p₂ hu_p₂ hu_ne hu_ne
    have huR : u ∉ R := hp₂.1.2.2.2.2 u hu₂
    have hu₁ : u ∈ Path.internalVertices Γ p₁ :=
      Path.mem_internalVertices_of_mem_vertices Γ p₁ hu_p₁
        (fun h ↦ huR (h ▸ hp₁.1)) (fun h ↦ huR (h ▸ hp₁.2.1))
    exact internalVertices_open_closed_disjoint hp₁ hp₂ u hu₁ hu₂
  by_cases hs : Γ.src e = v₂
  · exact check (Γ.tgt e) htgt₁ htgt₂ (fun ht ↦ hp₁.no_loop hq₁ (hs.trans ht.symm))
  · exact check (Γ.src e) hsrc₁ hsrc₂ hs

/-- Closed admissible paths at distinct ramified vertices have disjoint undirected edge sets. -/
theorem edgeSet_closed_closed_disjoint_of_ne {Γ : SerreGraph} {R : Set Γ.V}
    {v₁ v₂ : Γ.V} {p₁ : Γ.Path v₁ v₁} {p₂ : Γ.Path v₂ v₂}
    (hp₁ : IsClosedAdmissiblePath Γ R v₁ p₁)
    (hp₂ : IsClosedAdmissiblePath Γ R v₂ p₂) (hne : v₁ ≠ v₂) :
    Disjoint (Path.edgeSet Γ p₁) (Path.edgeSet Γ p₂) := by
  rw [Set.disjoint_left]
  intro q hq₁ hq₂
  obtain ⟨e, rfl⟩ := Γ.edge_surjective q
  obtain ⟨hsrc₁, htgt₁⟩ := Path.endpoints_mem_of_mem_edgeSet Γ p₁ hq₁
  obtain ⟨hsrc₂, htgt₂⟩ := Path.endpoints_mem_of_mem_edgeSet Γ p₂ hq₂
  have hu_ne : Γ.src e ≠ v₁ := by
    intro hs
    rw [hs] at hsrc₂
    rcases (Path.mem_vertices_iff Γ p₂ v₁).mp hsrc₂ with rfl | hint | rfl
    · exact hne rfl
    · exact hp₂.1.2.2.2.2 v₁ hint hp₁.1.1
    · exact hne rfl
  have hu₁ : Γ.src e ∈ Path.internalVertices Γ p₁ :=
    Path.mem_internalVertices_of_mem_vertices Γ p₁ hsrc₁ hu_ne hu_ne
  have huR : Γ.src e ∉ R := hp₁.1.2.2.2.2 (Γ.src e) hu₁
  have hu₂ : Γ.src e ∈ Path.internalVertices Γ p₂ :=
    Path.mem_internalVertices_of_mem_vertices Γ p₂ hsrc₂
      (fun h ↦ huR (h ▸ hp₂.1.1)) (fun h ↦ huR (h ▸ hp₂.1.1))
  exact internalVertices_closed_closed_disjoint_of_ne hp₁ hp₂ hne (Γ.src e) hu₁ hu₂

/-- Open admissible paths between `v` and `v'` in distinct connected components of
`pairOverlapGraph Γ R v v'` have disjoint edge sets. -/
theorem edgeSet_open_open_disjoint_of_not_reachable {Γ : SerreGraph} {R : Set Γ.V}
    {v v' : Γ.V} (p₁ p₂ : OpenAdmissiblePath Γ R v v')
    (hnot : ¬ (pairOverlapGraph Γ R v v').Reachable p₁ p₂) :
    Disjoint (Path.edgeSet Γ p₁.1) (Path.edgeSet Γ p₂.1) := by
  by_contra h
  exact hnot (pairOverlapGraph_reachable_of_non_disjoint p₁ p₂ h)

/-- Closed admissible paths at `v` in distinct connected components of `closedOverlapGraph Γ R v`
have disjoint edge sets. -/
theorem edgeSet_closed_closed_disjoint_of_not_reachable {Γ : SerreGraph} {R : Set Γ.V}
    {v : Γ.V} (p₁ p₂ : ClosedAdmissiblePath Γ R v)
    (hnot : ¬ (closedOverlapGraph Γ R v).Reachable p₁ p₂) :
    Disjoint (Path.edgeSet Γ p₁.1) (Path.edgeSet Γ p₂.1) := by
  by_contra h
  exact hnot (closedOverlapGraph_reachable_of_non_disjoint p₁ p₂ h)

/-- Under a weak segment decomposition, open admissible paths between distinct unordered pairs of
ramified vertices have disjoint undirected edge sets. -/
theorem edgeSet_open_open_disjoint_of_ne_pair {Γ : SerreGraph} {R : Set Γ.V}
    (hweak : HasWeakSegmentDecomposition Γ R)
    {v₁ v₁' v₂ v₂' : Γ.V} {p₁ : Γ.Path v₁ v₁'} {p₂ : Γ.Path v₂ v₂'}
    (hp₁ : IsOpenAdmissiblePath Γ R v₁ v₁' p₁)
    (hp₂ : IsOpenAdmissiblePath Γ R v₂ v₂' p₂)
    (hpair : s(v₁, v₁') ≠ s(v₂, v₂')) :
    Disjoint (Path.edgeSet Γ p₁) (Path.edgeSet Γ p₂) :=
  (hasWeakSegmentDecomposition_iff_pairwiseEdgeDisjoint Γ R).mp hweak p₁ p₂ hp₁ hp₂ hpair

end OverlapGraphs

end Papers.arxiv_2508_15677
