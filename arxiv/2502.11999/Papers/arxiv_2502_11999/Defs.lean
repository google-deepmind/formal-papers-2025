module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cassis, Andreas Karrenbauer,
   André Nusser, Paolo Luigi Rinaldi, "Algorithm Engineering of SSSP With Negative Edge
   Weights", arXiv:2502.11999, https://arxiv.org/abs/2502.11999. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BellmanFord.Basic
public import CslibFrontier.Algorithms.Lean.DFS.SCC
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Negative-Weight SSSP on Restricted Graphs

Core definitions and API lemmas for *Algorithm Engineering of SSSP With Negative Edge Weights*
(`arXiv:2502.11999`, Sections 2.1, 2.2, 2.3.2, and 4).

Weighted directed graphs are represented directly on the upstream adjacency-list carrier
`adj : V → List (V × ℤ)` of `Cslib.Algorithms.Lean.BellmanFord` (reusing `Walk`, `walkWeight`,
`IsShortestDist`, `NegCycleReachable`, and `Cslib.Algorithms.Lean.DFS` for strong connectivity,
topological orderings, and Kosaraju SCC condensations).

## Main definitions

* `Papers.arxiv_2502_11999.unweightedAdj`, `inducedSubgraph`, `nonnegGraph`, `reverseGraph`,
  `Direction`, `directedGraph`: directed graph operations (`G[C]`, `G_{≥ 0}`, `G^in`, `G^out`).
* `Papers.arxiv_2502_11999.nonnegDist`, `nonnegBall`, `ballBoundary`, `nonnegDiam`:
  distances, balls `B^{dir}_{≥ 0}(v, r)`, boundaries `∂B`, and diameter `diam(G_{≥ 0})`.
* `Papers.arxiv_2502_11999.HasNegCycle`, `IsSSSPNegResult`, `IsValidPotential`, `reweight`:
  SSSP with Negative Weights (Definition, `main.tex:209-211`) and potential reweighting.
* `Papers.arxiv_2502_11999.cycleMean`, `IsSimpleCycle`, `HasMinCycleMeanGeOne`, `IsRestricted`:
  cycle mean and restricted graphs (Definition, `main.tex:227-229`).
* `Papers.arxiv_2502_11999.IsStronglyConnected`, `negEdgeCount`, `kappa`:
  strong connectivity and the negative-edge complexity parameter `κ(G)` (`main.tex:382`).
-/

public section

namespace Papers.arxiv_2502_11999

open Cslib.Algorithms.Lean.BellmanFord Cslib.Algorithms.Lean.DFS

variable {V : Type*}

/-! ### Unweighted projection and reachability -/

/-- The underlying unweighted adjacency list of an integer-weighted directed graph. -/
@[expose] def unweightedAdj (adj : V → List (V × ℤ)) : V → List V :=
  fun u => (adj u).map Prod.fst

/-- An edge exists in the unweighted projection iff some integer weight witnesses it. -/
theorem edge_unweightedAdj_iff {adj : V → List (V × ℤ)} {u v : V} :
    Edge (unweightedAdj adj) u v ↔ ∃ w : ℤ, (v, w) ∈ adj u := by
  simp [Edge, unweightedAdj]

/-- Length of a `Walk.snoc` increases by `1`. -/
@[simp] theorem length_snoc {adj : V → List (V × ℤ)} {u v x : V}
    (p : Walk adj u v) {w : ℤ} (h : (x, w) ∈ adj v) :
    (Walk.snoc p h).length = p.length + 1 :=
  rfl

/-- Length of a zero-edge walk is `0`. -/
@[simp] theorem length_nil_walk {adj : V → List (V × ℤ)} {u : V} :
    (Quiver.Path.nil : Walk adj u u).length = 0 :=
  rfl

/-- Length of a walk composition is the sum of the lengths. -/
@[simp] theorem length_comp_walk {adj : V → List (V × ℤ)} {u v x : V}
    (p : Walk adj u v) (q : Walk adj v x) :
    (p.comp q).length = p.length + q.length :=
  Quiver.Path.length_comp p q

/-- Every weighted walk induces reachability in the underlying unweighted digraph. -/
theorem walk_toReachable {adj : V → List (V × ℤ)} {u v : V} (p : Walk adj u v) :
    Relation.ReflTransGen (Edge (unweightedAdj adj)) u v := by
  induction p using Walk.induction with
  | nil => exact .refl
  | snoc _ h ih => exact ih.tail (edge_unweightedAdj_iff.2 ⟨_, h⟩)

/-- Reachability in the unweighted projection implies the existence of a weighted walk. -/
theorem exists_walk_of_reachable {adj : V → List (V × ℤ)} {u v : V}
    (h : Relation.ReflTransGen (Edge (unweightedAdj adj)) u v) :
    Nonempty (Walk adj u v) := by
  induction h with
  | refl => exact ⟨.nil⟩
  | tail _ hstep ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨w, hw⟩ := edge_unweightedAdj_iff.1 hstep
    exact ⟨Walk.snoc p hw⟩

/-- A directed graph consists of a single strongly connected component when every ordered pair of
vertices is mutually reachable (`main.tex:451`). -/
def IsStronglyConnected (adj : V → List (V × ℤ)) : Prop :=
  ∀ u v : V, StronglyConnected (unweightedAdj adj) u v

theorem isStronglyConnected_iff {adj : V → List (V × ℤ)} :
    IsStronglyConnected adj ↔ ∀ u v : V, StronglyConnected (unweightedAdj adj) u v :=
  Iff.rfl

/-- In a strongly connected graph, there is a weighted walk between any two vertices. -/
theorem IsStronglyConnected.exists_walk {adj : V → List (V × ℤ)}
    (hsc : IsStronglyConnected adj) (u v : V) : Nonempty (Walk adj u v) :=
  exists_walk_of_reachable (hsc u v).1

/-! ### Induced subgraph `G[C]` -/

/-- The induced subgraph `G[C]` on a vertex subset `C ⊆ V` (`main.tex:200`). -/
@[expose] def inducedSubgraph (adj : V → List (V × ℤ)) (C : Set V)
    [DecidablePred (· ∈ C)] : C → List (C × ℤ) :=
  fun u => (adj u.1).filterMap fun e => if h : e.1 ∈ C then some (⟨e.1, h⟩, e.2) else none

/-- Membership of edges in the induced subgraph `G[C]`. -/
theorem mem_inducedSubgraph_iff {adj : V → List (V × ℤ)} {C : Set V}
    [DecidablePred (· ∈ C)] {u v : C} {w : ℤ} :
    (v, w) ∈ inducedSubgraph adj C u ↔ (v.1, w) ∈ adj u.1 := by
  simp only [inducedSubgraph, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, wx⟩, hx, hsome⟩
    split_ifs at hsome with hxC
    · cases hsome
      exact hx
  · intro hv
    refine ⟨(v.1, w), hv, ?_⟩
    simp [v.2]

/-- Lift a walk in the induced subgraph `G[C]` to a walk in `G`. -/
def liftInducedWalk {adj : V → List (V × ℤ)} {C : Set V} [DecidablePred (· ∈ C)]
    {u : C} : {v : C} → Walk (inducedSubgraph adj C) u v → Walk adj u.1 v.1
  | _, .nil => .nil
  | _, .cons q e => Walk.snoc (liftInducedWalk q) (mem_inducedSubgraph_iff.1 e.2)

@[simp] theorem liftInducedWalk_nil {adj : V → List (V × ℤ)} {C : Set V}
    [DecidablePred (· ∈ C)] {u : C} :
    liftInducedWalk (Quiver.Path.nil : Walk (inducedSubgraph adj C) u u) = .nil := by
  rfl

@[simp] theorem liftInducedWalk_snoc {adj : V → List (V × ℤ)} {C : Set V}
    [DecidablePred (· ∈ C)] {u v x : C} (p : Walk (inducedSubgraph adj C) u v)
    {w : ℤ} (h : (x, w) ∈ inducedSubgraph adj C v) :
    liftInducedWalk (Walk.snoc p h) =
      Walk.snoc (liftInducedWalk p) (mem_inducedSubgraph_iff.1 h) := by
  rfl

@[simp] theorem walkWeight_liftInducedWalk {adj : V → List (V × ℤ)} {C : Set V}
    [DecidablePred (· ∈ C)] {u v : C} (p : Walk (inducedSubgraph adj C) u v) :
    walkWeight (liftInducedWalk p) = walkWeight p := by
  induction p using Walk.induction with
  | nil => simp
  | snoc q h ih =>
    rw [liftInducedWalk_snoc, walkWeight_snoc, walkWeight_snoc, ih]

@[simp] theorem length_liftInducedWalk {adj : V → List (V × ℤ)} {C : Set V}
    [DecidablePred (· ∈ C)] {u v : C} (p : Walk (inducedSubgraph adj C) u v) :
    (liftInducedWalk p).length = p.length := by
  induction p using Walk.induction with
  | nil => rw [liftInducedWalk_nil]; rfl
  | snoc q h ih =>
    rw [liftInducedWalk_snoc, length_snoc, length_snoc, ih]

/-! ### Non-negative clipped graph `G_{≥ 0}` -/

/-- The non-negative clipped graph `G_{≥ 0}` with modified edge weights `w_{≥ 0}(e) = max(w(e), 0)`
(`main.tex:201`). -/
@[expose] def nonnegGraph (adj : V → List (V × ℤ)) : V → List (V × ℤ) :=
  fun u => (adj u).map fun e => (e.1, max e.2 0)

/-- Characterization of edges in `G_{≥ 0}`. -/
theorem mem_nonnegGraph_iff {adj : V → List (V × ℤ)} {u v : V} {w' : ℤ} :
    (v, w') ∈ nonnegGraph adj u ↔ ∃ w : ℤ, (v, w) ∈ adj u ∧ w' = max w 0 := by
  simp only [nonnegGraph, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, wx⟩, hx, rfl, rfl⟩
    exact ⟨wx, hx, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(v, w), hw, rfl, rfl⟩

/-- Clipping negative edge weights to zero does not change the underlying unweighted digraph. -/
@[simp] theorem unweightedAdj_nonnegGraph (adj : V → List (V × ℤ)) :
    unweightedAdj (nonnegGraph adj) = unweightedAdj adj := by
  funext u
  simp [unweightedAdj, nonnegGraph, List.map_map, Function.comp_def]

/-- Every edge in `G_{≥ 0}` has non-negative weight. -/
theorem nonneg_of_mem_nonnegGraph {adj : V → List (V × ℤ)} {u v : V} {w : ℤ}
    (h : (v, w) ∈ nonnegGraph adj u) : 0 ≤ w := by
  obtain ⟨w₀, _, rfl⟩ := mem_nonnegGraph_iff.1 h
  exact le_max_right w₀ 0

/-- Every walk in `G_{≥ 0}` has non-negative weight. -/
theorem walkWeight_nonneg_of_nonnegGraph {adj : V → List (V × ℤ)} {u v : V}
    (p : Walk (nonnegGraph adj) u v) : 0 ≤ walkWeight p := by
  induction p using Walk.induction with
  | nil => simp
  | snoc _ h ih =>
    rw [walkWeight_snoc]
    exact add_nonneg ih (nonneg_of_mem_nonnegGraph h)

/-- Map a walk in `G` to the corresponding walk in `G_{≥ 0}` by clipping each edge weight. -/
def toNonnegWalk {adj : V → List (V × ℤ)} {u : V} :
    {v : V} → Walk adj u v → Walk (nonnegGraph adj) u v
  | _, .nil => .nil
  | _, .cons q e => Walk.snoc (toNonnegWalk q) (mem_nonnegGraph_iff.2 ⟨e.1, e.2, rfl⟩)

@[simp] theorem toNonnegWalk_nil {adj : V → List (V × ℤ)} {u : V} :
    toNonnegWalk (Quiver.Path.nil : Walk adj u u) = .nil := by
  rfl

@[simp] theorem toNonnegWalk_snoc {adj : V → List (V × ℤ)} {u v x : V}
    (p : Walk adj u v) {w : ℤ} (h : (x, w) ∈ adj v) :
    toNonnegWalk (Walk.snoc p h) =
      Walk.snoc (toNonnegWalk p) (mem_nonnegGraph_iff.2 ⟨w, h, rfl⟩) := by
  rfl

@[simp] theorem length_toNonnegWalk {adj : V → List (V × ℤ)} {u v : V}
    (p : Walk adj u v) : (toNonnegWalk p).length = p.length := by
  induction p using Walk.induction with
  | nil => rfl
  | snoc q h ih =>
    rw [toNonnegWalk_snoc, length_snoc, length_snoc, ih]

/-- Clipping negative edge weights to zero can only increase the weight of a walk. -/
theorem walkWeight_le_toNonnegWalk {adj : V → List (V × ℤ)} {u v : V}
    (p : Walk adj u v) : walkWeight p ≤ walkWeight (toNonnegWalk p) := by
  induction p using Walk.induction with
  | nil => simp
  | snoc q h ih =>
    rw [toNonnegWalk_snoc, walkWeight_snoc, walkWeight_snoc]
    exact add_le_add ih (le_max_left _ 0)

/-- Any walk `p` in `G_{≥ 0}` lifts back to a walk `q` in `G` with the same length, same vertex
support, and weight `w(q, G) ≤ w(p, G_{≥ 0})`. -/
theorem exists_walk_of_nonnegGraph {adj : V → List (V × ℤ)} {u v : V}
    (p : Walk (nonnegGraph adj) u v) :
    ∃ q : Walk adj u v, q.length = p.length ∧ q.support = p.support ∧
      walkWeight q ≤ walkWeight p := by
  induction p using Walk.induction with
  | nil => exact ⟨.nil, rfl, rfl, by simp⟩
  | @snoc b c w' p' h ih =>
    obtain ⟨q, hlen, hsup, hw⟩ := ih
    obtain ⟨w, hwg, rfl⟩ := mem_nonnegGraph_iff.1 h
    refine ⟨Walk.snoc q hwg, ?_, ?_, ?_⟩
    · rw [length_snoc, length_snoc, hlen]
    · rw [Walk.support_snoc, Walk.support_snoc, hsup]
    · rw [walkWeight_snoc, walkWeight_snoc]
      exact add_le_add hw (le_max_left w 0)

/-! ### Directions, reverse graph `G^in`, distances, balls, and diameter -/

/-- Edge traversal direction: `outDir` for `G^out = G` and `inDir` for the reversed graph `G^in`
(`main.tex:202-206`). -/
inductive Direction : Type
  | outDir
  | inDir
  deriving DecidableEq, Repr

/-- The opposite direction `\overline{\mathrm{dir}}` (`main.tex:206`). -/
@[expose] def Direction.flip : Direction → Direction
  | .outDir => .inDir
  | .inDir => .outDir

@[simp] theorem Direction.flip_flip (d : Direction) : d.flip.flip = d := by
  cases d <;> rfl

/-- Helper adding reversed edges from a single source vertex `u`. -/
private def reverseStep [DecidableEq V] (u : V) (rev : V → List (V × ℤ))
    (e : V × ℤ) : V → List (V × ℤ) :=
  Function.update rev e.1 ((u, e.2) :: rev e.1)

/-- The reverse weighted graph `G^in` obtained by flipping the orientation of every edge emanating
from vertices in `vs` (`main.tex:203`). -/
def reverseGraph [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) :
    V → List (V × ℤ) :=
  vs.foldl (fun rev u => (adj u).foldl (reverseStep u) rev) (fun _ => [])

private theorem foldl_reverse_mem [DecidableEq V] (u : V) :
    ∀ (l : List (V × ℤ)) (rev : V → List (V × ℤ)) (v x : V) (w : ℤ),
      (x, w) ∈ (l.foldl (reverseStep u) rev) v ↔
        (x, w) ∈ rev v ∨ (x = u ∧ (v, w) ∈ l)
  | [], rev, v, x, w => by simp
  | e :: l, rev, v, x, w => by
    rw [List.foldl_cons, foldl_reverse_mem]
    unfold reverseStep
    rcases e with ⟨e1, e2⟩
    by_cases hve : v = e1
    · subst hve
      simp only [Function.update_self, List.mem_cons, Prod.mk.injEq, true_and]
      tauto
    · simp only [Function.update_of_ne hve, List.mem_cons]
      constructor
      · rintro (h | ⟨rfl, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rfl, Or.inr h⟩
      · rintro (h | ⟨rfl, h | h⟩)
        · exact Or.inl h
        · exact absurd (Prod.mk.inj h).1 hve
        · exact Or.inr ⟨rfl, h⟩

private theorem foldl_vs_reverse_mem [DecidableEq V] (adj : V → List (V × ℤ)) :
    ∀ (vs : List V) (rev : V → List (V × ℤ)) (v x : V) (w : ℤ),
      (x, w) ∈ (vs.foldl (fun rev u => (adj u).foldl (reverseStep u) rev) rev) v ↔
        (x, w) ∈ rev v ∨ (x ∈ vs ∧ (v, w) ∈ adj x)
  | [], rev, v, x, w => by simp
  | u :: vs, rev, v, x, w => by
    rw [List.foldl_cons, foldl_vs_reverse_mem, foldl_reverse_mem]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | ⟨rfl, hw⟩) | ⟨hx, hw⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl rfl, hw⟩
      · exact Or.inr ⟨Or.inr hx, hw⟩
    · rintro (h | ⟨rfl | hx, hw⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨rfl, hw⟩)
      · exact Or.inr ⟨hx, hw⟩

/-- Characterization of edges in the reverse graph `G^in`. -/
theorem mem_reverseGraph_iff [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    {u v : V} {w : ℤ} :
    (u, w) ∈ reverseGraph adj vs v ↔ u ∈ vs ∧ (v, w) ∈ adj u := by
  simpa [reverseGraph] using foldl_vs_reverse_mem adj vs (fun _ => []) v u w

/-- The directed graph `G^{dir}`: `G` for `outDir`, and `G^in` for `inDir` (`main.tex:203`). -/
@[expose] def directedGraph [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) :
    Direction → V → List (V × ℤ)
  | .outDir => adj
  | .inDir => reverseGraph adj vs

/-- Shortest-path distance from `u` to `v` in the non-negative clipped graph `G_{≥ 0}`, taking
value `⊤` in `ℕ∞` when `v` is unreachable from `u` (`main.tex:204, 458`). -/
noncomputable def nonnegDist (adj : V → List (V × ℤ)) (u v : V) : ℕ∞ :=
  ⨅ p : Walk (nonnegGraph adj) u v, ((walkWeight p).toNat : ℕ∞)

/-- Every vertex has distance `0` to itself in `G_{≥ 0}`. -/
@[simp] theorem nonnegDist_self (adj : V → List (V × ℤ)) (u : V) :
    nonnegDist adj u u = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf_le_of_le .nil ?_
  simp

/-- The distance in `G_{≥ 0}` is bounded above by the weight of any walk in `G_{≥ 0}`. -/
theorem nonnegDist_le_walkWeight {adj : V → List (V × ℤ)} {u v : V}
    (p : Walk (nonnegGraph adj) u v) :
    nonnegDist adj u v ≤ ((walkWeight p).toNat : ℕ∞) :=
  iInf_le _ p

/-- Triangle inequality for shortest-path distances in `G_{≥ 0}`. -/
theorem nonnegDist_triangle (adj : V → List (V × ℤ)) (u v x : V) :
    nonnegDist adj u x ≤ nonnegDist adj u v + nonnegDist adj v x := by
  unfold nonnegDist
  rw [ENat.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENat.add_iInf]
  refine le_iInf fun q => ?_
  refine iInf_le_of_le (p.comp q) ?_
  have hp := walkWeight_nonneg_of_nonnegGraph p
  have hq := walkWeight_nonneg_of_nonnegGraph q
  rw [walkWeight_comp, Int.toNat_add hp hq, Nat.cast_add]

/-- Whenever a walk exists from `u` to `v` in `G`, the distance `nonnegDist adj u v` is finite
and attained by an actual shortest walk `p` in `G_{≥ 0}`. -/
theorem exists_walk_nonnegDist_eq {adj : V → List (V × ℤ)} {u v : V}
    (hreach : Nonempty (Walk adj u v)) :
    ∃ p : Walk (nonnegGraph adj) u v, ((walkWeight p).toNat : ℕ∞) = nonnegDist adj u v := by
  classical
  obtain ⟨p₀⟩ := hreach
  have hne : (Set.range fun p : Walk (nonnegGraph adj) u v => (walkWeight p).toNat).Nonempty :=
    ⟨(walkWeight (toNonnegWalk p₀)).toNat, toNonnegWalk p₀, rfl⟩
  let m : ℕ := Nat.find hne
  have hm_mem : m ∈ Set.range fun p : Walk (nonnegGraph adj) u v => (walkWeight p).toNat :=
    Nat.find_spec hne
  obtain ⟨p, hp⟩ := hm_mem
  refine ⟨p, le_antisymm ?_ (nonnegDist_le_walkWeight p)⟩
  unfold nonnegDist
  refine le_iInf fun q => ?_
  have hle : m ≤ (walkWeight q).toNat := Nat.find_min' hne ⟨q, rfl⟩
  dsimp only at hp
  rw [hp]
  exact Nat.cast_le.2 hle

/-- If `u` reaches `v` in `G`, then `nonnegDist adj u v ≠ ⊤`. -/
theorem nonnegDist_ne_top_of_walk {adj : V → List (V × ℤ)} {u v : V}
    (hreach : Nonempty (Walk adj u v)) : nonnegDist adj u v ≠ ⊤ := by
  obtain ⟨p, hp⟩ := exists_walk_nonnegDist_eq hreach
  rw [← hp]
  exact ENat.natCast_ne_top _

/-- Converse of `nonnegDist_ne_top_of_walk`: if `nonnegDist adj u v ≠ ⊤`, then `u` reaches `v`
in `G`. -/
theorem exists_walk_of_nonnegDist_ne_top {adj : V → List (V × ℤ)} {u v : V}
    (hne : nonnegDist adj u v ≠ ⊤) : Nonempty (Walk adj u v) := by
  by_contra h
  have he : IsEmpty (Walk (nonnegGraph adj) u v) := ⟨fun p =>
    h (exists_walk_of_reachable (unweightedAdj_nonnegGraph adj ▸ walk_toReachable p))⟩
  exact hne (by unfold nonnegDist; exact iInf_of_empty _)

/-- The radius-`r` ball `B^{dir}_{≥ 0}(v, r)` in `G^{dir}_{≥ 0}` (`main.tex:204`). -/
def nonnegBall [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V)
    (dir : Direction) (v : V) (r : ℕ∞) : Set V :=
  {u : V | nonnegDist (directedGraph adj vs dir) v u ≤ r}

theorem mem_nonnegBall_iff [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    {dir : Direction} {v u : V} {r : ℕ∞} :
    u ∈ nonnegBall adj vs dir v r ↔ nonnegDist (directedGraph adj vs dir) v u ≤ r :=
  Iff.rfl

/-- The boundary `∂B` of a vertex set `B`: edges leading from inside `B` to outside `B`
(`main.tex:205`). -/
def ballBoundary (adj : V → List (V × ℤ)) (B : Set V) : Set (V × V × ℤ) :=
  {e | e.1 ∈ B ∧ e.2.1 ∉ B ∧ (e.2.1, e.2.2) ∈ adj e.1}

theorem mem_ballBoundary_iff {adj : V → List (V × ℤ)} {B : Set V} {u v : V} {w : ℤ} :
    (u, v, w) ∈ ballBoundary adj B ↔ u ∈ B ∧ v ∉ B ∧ (v, w) ∈ adj u :=
  Iff.rfl

/-- The diameter `diam(G_{≥ 0})` of the non-negative clipped graph `G_{≥ 0}` in `ℕ∞`
(`main.tex:407, 451`). -/
noncomputable def nonnegDiam (adj : V → List (V × ℤ)) : ℕ∞ :=
  ⨆ u : V, ⨆ v : V, nonnegDist adj u v

/-- Every pairwise distance in `G_{≥ 0}` is bounded above by `nonnegDiam adj`. -/
theorem nonnegDist_le_nonnegDiam (adj : V → List (V × ℤ)) (u v : V) :
    nonnegDist adj u v ≤ nonnegDiam adj :=
  le_iSup_of_le u (le_iSup (fun v => nonnegDist adj u v) v)

/-- `nonnegDiam adj ≤ d` iff every ordered pair `(u, v)` has `nonnegDist adj u v ≤ d`. -/
theorem nonnegDiam_le_iff {adj : V → List (V × ℤ)} {d : ℕ∞} :
    nonnegDiam adj ≤ d ↔ ∀ u v : V, nonnegDist adj u v ≤ d := by
  simp [nonnegDiam]

/-! ### SSSP with negative weights and potential functions -/

/-- `G` contains a negative-weight directed cycle (`main.tex:210-211, 216`). -/
def HasNegCycle (adj : V → List (V × ℤ)) : Prop :=
  ∃ (v : V) (c : Walk adj v v), walkWeight c < 0

theorem hasNegCycle_iff {adj : V → List (V × ℤ)} :
    HasNegCycle adj ↔ ∃ (v : V) (c : Walk adj v v), walkWeight c < 0 :=
  Iff.rfl

/-- Specification of the *SSSP with Negative Weights* problem (Definition, `main.tex:209-211`):
return either `some d` with shortest path distances from `s` (when `G` has no negative cycle), or
`none` asserting that `G` contains a negative cycle. -/
def IsSSSPNegResult (adj : V → List (V × ℤ)) (s : V)
    (res : Option (V → WithTop ℤ)) : Prop :=
  match res with
  | none => HasNegCycle adj
  | some d => ¬ HasNegCycle adj ∧ ∀ v : V, IsShortestDist adj s v (d v)

theorem isSSSPNegResult_none_iff {adj : V → List (V × ℤ)} {s : V} :
    IsSSSPNegResult adj s none ↔ HasNegCycle adj :=
  Iff.rfl

theorem isSSSPNegResult_some_iff {adj : V → List (V × ℤ)} {s : V} {d : V → WithTop ℤ} :
    IsSSSPNegResult adj s (some d) ↔ ¬ HasNegCycle adj ∧ ∀ v : V, IsShortestDist adj s v (d v) :=
  Iff.rfl

/-- A potential function `φ : V → ℤ` is valid if all reweighted edges `w(u, v) + φ(u) - φ(v)`
are non-negative (`main.tex:212`). -/
def IsValidPotential (adj : V → List (V × ℤ)) (φ : V → ℤ) : Prop :=
  ∀ u v w, (v, w) ∈ adj u → 0 ≤ w + φ u - φ v

theorem isValidPotential_iff {adj : V → List (V × ℤ)} {φ : V → ℤ} :
    IsValidPotential adj φ ↔ ∀ u v w, (v, w) ∈ adj u → 0 ≤ w + φ u - φ v :=
  Iff.rfl

/-- The graph `G_φ` obtained by reweighting each edge `(u, v)` to `w(u, v) + φ(u) - φ(v)`
(`main.tex:212`). -/
@[expose] def reweight (adj : V → List (V × ℤ)) (φ : V → ℤ) : V → List (V × ℤ) :=
  fun u => (adj u).map fun e => (e.1, e.2 + φ u - φ e.1)

/-- Characterization of edges in the potential-reweighted graph `G_φ`. -/
theorem mem_reweight_iff {adj : V → List (V × ℤ)} {φ : V → ℤ} {u v : V} {w' : ℤ} :
    (v, w') ∈ reweight adj φ u ↔ ∃ w : ℤ, (v, w) ∈ adj u ∧ w' = w + φ u - φ v := by
  simp only [reweight, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, wx⟩, hx, rfl, rfl⟩
    exact ⟨wx, hx, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(v, w), hw, rfl, rfl⟩

/-- Reweighting by `φ` preserves the underlying unweighted digraph. -/
@[simp] theorem unweightedAdj_reweight (adj : V → List (V × ℤ)) (φ : V → ℤ) :
    unweightedAdj (reweight adj φ) = unweightedAdj adj := by
  funext u
  simp [unweightedAdj, reweight, List.map_map, Function.comp_def]

/-- Valid potentials are exactly those making all edges in `reweight adj φ` non-negative. -/
theorem isValidPotential_iff_nonneg_reweight {adj : V → List (V × ℤ)} {φ : V → ℤ} :
    IsValidPotential adj φ ↔ ∀ u v w', (v, w') ∈ reweight adj φ u → 0 ≤ w' := by
  constructor
  · intro hφ u v w' hw'
    obtain ⟨w, hw, rfl⟩ := mem_reweight_iff.1 hw'
    exact hφ u v w hw
  · intro h u v w hw
    exact h u v (w + φ u - φ v) (mem_reweight_iff.2 ⟨w, hw, rfl⟩)

/-- Transport a walk in `G` to the reweighted graph `G_φ`. -/
def reweightWalk {adj : V → List (V × ℤ)} {u : V} (φ : V → ℤ) :
    {v : V} → Walk adj u v → Walk (reweight adj φ) u v
  | _, .nil => .nil
  | _, .cons q e => Walk.snoc (reweightWalk φ q) (mem_reweight_iff.2 ⟨e.1, e.2, rfl⟩)

@[simp] theorem reweightWalk_nil {adj : V → List (V × ℤ)} {u : V} (φ : V → ℤ) :
    reweightWalk φ (Quiver.Path.nil : Walk adj u u) = .nil := by
  rfl

@[simp] theorem reweightWalk_snoc {adj : V → List (V × ℤ)} {u v x : V} (φ : V → ℤ)
    (p : Walk adj u v) {w : ℤ} (h : (x, w) ∈ adj v) :
    reweightWalk φ (Walk.snoc p h) =
      Walk.snoc (reweightWalk φ p) (mem_reweight_iff.2 ⟨w, h, rfl⟩) := by
  rfl

/-- Telescoping identity for walk weights under potential reweighting:
`w_φ(P) = w(P) + φ(u) - φ(v)`. -/
theorem walkWeight_reweightWalk {adj : V → List (V × ℤ)} {u v : V} (p : Walk adj u v)
    (φ : V → ℤ) : walkWeight (reweightWalk φ p) = walkWeight p + φ u - φ v := by
  induction p using Walk.induction with
  | nil => simp
  | @snoc b c w q h ih =>
    rw [reweightWalk_snoc, walkWeight_snoc, walkWeight_snoc, ih]
    linarith

@[simp] theorem length_reweightWalk {adj : V → List (V × ℤ)} {u v : V}
    (p : Walk adj u v) (φ : V → ℤ) : (reweightWalk φ p).length = p.length := by
  induction p using Walk.induction with
  | nil => rfl
  | snoc q h ih =>
    rw [reweightWalk_snoc, length_snoc, length_snoc, ih]

/-- Any walk in `G_φ` pulls back to a walk in `G` with the same endpoints, length, and
telescoping weight relation. -/
theorem exists_walk_of_reweight {adj : V → List (V × ℤ)} {φ : V → ℤ} {u v : V}
    (p : Walk (reweight adj φ) u v) :
    ∃ q : Walk adj u v, q.length = p.length ∧ walkWeight p = walkWeight q + φ u - φ v := by
  induction p using Walk.induction with
  | nil => exact ⟨.nil, rfl, by simp⟩
  | @snoc b c w' p' h ih =>
    obtain ⟨q, hlen, hw⟩ := ih
    obtain ⟨w, hwg, rfl⟩ := mem_reweight_iff.1 h
    refine ⟨Walk.snoc q hwg, ?_, ?_⟩
    · rw [length_snoc, length_snoc, hlen]
    · rw [walkWeight_snoc, walkWeight_snoc, hw]
      linarith

/-! ### Cycle mean, restricted graphs, and `κ(G)` -/

/-- The mean weight `(∑_{e ∈ C} w(e)) / |C|` of a closed walk `C` (`main.tex:224`). -/
def cycleMean {adj : V → List (V × ℤ)} {u : V} (c : Walk adj u u) : ℚ :=
  ((walkWeight (adj := adj) c : ℤ) : ℚ) / (c.length : ℚ)

theorem cycleMean_eq {adj : V → List (V × ℤ)} {u : V} (c : Walk adj u u) :
    cycleMean c = ((walkWeight (adj := adj) c : ℤ) : ℚ) / (c.length : ℚ) := by
  rfl

/-- A nonempty simple directed cycle: a closed walk of positive length whose vertices after the
starting vertex are pairwise distinct (so only the start/end vertex repeats). -/
def IsSimpleCycle {adj : V → List (V × ℤ)} {u : V} (c : Walk adj u u) : Prop :=
  0 < c.length ∧ c.support.tail.Nodup

theorem isSimpleCycle_iff {adj : V → List (V × ℤ)} {u : V} {c : Walk adj u u} :
    IsSimpleCycle c ↔ 0 < c.length ∧ c.support.tail.Nodup :=
  Iff.rfl

/-- Every simple directed cycle has mean weight at least `1` (`main.tex:225, 228`). -/
def HasMinCycleMeanGeOne (adj : V → List (V × ℤ)) : Prop :=
  ∀ (u : V) (c : Walk adj u u), IsSimpleCycle c → (1 : ℚ) ≤ cycleMean c

theorem hasMinCycleMeanGeOne_iff {adj : V → List (V × ℤ)} :
    HasMinCycleMeanGeOne adj ↔
      ∀ (u : V) (c : Walk adj u u), IsSimpleCycle c → (1 : ℚ) ≤ cycleMean c :=
  Iff.rfl

/-- A directed weighted graph `G = (V, E, w)` is *restricted* if every edge has weight `≥ -1`
and the minimum cycle mean of `G` is at least `1` (Definition, `main.tex:227-229`). -/
def IsRestricted (adj : V → List (V × ℤ)) : Prop :=
  (∀ u v w, (v, w) ∈ adj u → -1 ≤ w) ∧ HasMinCycleMeanGeOne adj

theorem isRestricted_iff {adj : V → List (V × ℤ)} :
    IsRestricted adj ↔ (∀ u v w, (v, w) ∈ adj u → -1 ≤ w) ∧ HasMinCycleMeanGeOne adj :=
  Iff.rfl

theorem IsRestricted.edge_weight_ge_neg_one {adj : V → List (V × ℤ)} (h : IsRestricted adj)
    {u v : V} {w : ℤ} (he : (v, w) ∈ adj u) : -1 ≤ w :=
  h.1 u v w he

theorem IsRestricted.hasMinCycleMeanGeOne {adj : V → List (V × ℤ)} (h : IsRestricted adj) :
    HasMinCycleMeanGeOne adj :=
  h.2

/-- Number of edges in a walk whose weight is strictly negative (`main.tex:382`). -/
@[expose] def negEdgeCount {adj : V → List (V × ℤ)} {u : V} : {v : V} → Walk adj u v → ℕ
  | _, .nil => 0
  | _, .cons q e => negEdgeCount q + if e.1 < 0 then 1 else 0

@[simp] theorem negEdgeCount_nil {adj : V → List (V × ℤ)} {u : V} :
    negEdgeCount (Quiver.Path.nil : Walk adj u u) = 0 :=
  rfl

@[simp] theorem negEdgeCount_snoc {adj : V → List (V × ℤ)} {u v x : V}
    (p : Walk adj u v) {w : ℤ} (h : (x, w) ∈ adj v) :
    negEdgeCount (Walk.snoc p h) = negEdgeCount p + if w < 0 then 1 else 0 :=
  rfl

@[simp] theorem negEdgeCount_comp {adj : V → List (V × ℤ)} {u v x : V}
    (p : Walk adj u v) (q : Walk adj v x) :
    negEdgeCount (p.comp q) = negEdgeCount p + negEdgeCount q := by
  induction q using Walk.induction with
  | nil => rfl
  | snoc r h ih =>
    change negEdgeCount (Walk.snoc (p.comp r) h) = negEdgeCount p + negEdgeCount (Walk.snoc r h)
    rw [negEdgeCount_snoc, negEdgeCount_snoc, ih, Nat.add_assoc]

/-- The number of negative edges in a walk is at most the walk's length. -/
theorem negEdgeCount_le_length {adj : V → List (V × ℤ)} {u v : V} (p : Walk adj u v) :
    negEdgeCount p ≤ p.length := by
  induction p using Walk.induction with
  | nil => simp
  | snoc q h ih =>
    rw [negEdgeCount_snoc, length_snoc]
    split_ifs <;> omega

/-- The parameter `κ(G)`: the largest number of negative edges in any simple path in `G` with
non-positive total weight (`main.tex:382`). -/
noncomputable def kappa (adj : V → List (V × ℤ)) : ℕ :=
  sSup {k : ℕ | ∃ (u v : V) (p : Walk adj u v),
    p.support.Nodup ∧ walkWeight p ≤ 0 ∧ negEdgeCount p = k}

/-- On a finite vertex type, the set of negative-edge counts of simple non-positive paths is
bounded above. -/
theorem kappaSet_bddAbove [Finite V] (adj : V → List (V × ℤ)) :
    BddAbove {k : ℕ | ∃ (u v : V) (p : Walk adj u v),
      p.support.Nodup ∧ walkWeight p ≤ 0 ∧ negEdgeCount p = k} := by
  have _ : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨u, v, p, hnd, _, rfl⟩
  have hlen : p.length < (Finset.univ : Finset V).toList.length :=
    Walk.length_lt_of_nodup (fun x => Finset.mem_toList.2 (Finset.mem_univ x)) p hnd
  rw [Finset.length_toList, Finset.card_univ] at hlen
  exact (negEdgeCount_le_length p).trans hlen.le

/-- Any simple path with non-positive weight has at most `κ(G)` negative edges. -/
theorem negEdgeCount_le_kappa [Finite V] {adj : V → List (V × ℤ)} {u v : V}
    (p : Walk adj u v) (hnd : p.support.Nodup) (hw : walkWeight p ≤ 0) :
    negEdgeCount p ≤ kappa adj :=
  le_csSup (kappaSet_bddAbove adj) ⟨u, v, p, hnd, hw, rfl⟩

/-- `κ(G) ≤ m` iff every simple path with non-positive weight has at most `m` negative edges. -/
theorem kappa_le_iff [Finite V] {adj : V → List (V × ℤ)} {m : ℕ} :
    kappa adj ≤ m ↔ ∀ (u v : V) (p : Walk adj u v),
      p.support.Nodup → walkWeight p ≤ 0 → negEdgeCount p ≤ m := by
  constructor
  · intro h u v p hnd hw
    exact (negEdgeCount_le_kappa p hnd hw).trans h
  · intro h
    exact csSup_le' fun k ⟨u, v, p, hnd, hw, hk⟩ => hk ▸ h u v p hnd hw

/-- On a finite nonempty graph, there exists a simple path with non-positive weight realizing
`κ(G)` negative edges (`main.tex:456-457`). -/
theorem exists_simplePath_negEdgeCount_eq_kappa [Finite V] [Nonempty V]
    (adj : V → List (V × ℤ)) :
    ∃ (u v : V) (p : Walk adj u v),
      p.support.Nodup ∧ walkWeight p ≤ 0 ∧ negEdgeCount p = kappa adj := by
  let S : Set ℕ := {k : ℕ | ∃ (u v : V) (p : Walk adj u v),
    p.support.Nodup ∧ walkWeight p ≤ 0 ∧ negEdgeCount p = k}
  have hne : S.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨0, v₀, v₀, .nil, by simp, by simp, rfl⟩
  exact Nat.sSup_mem hne (kappaSet_bddAbove adj)

end Papers.arxiv_2502_11999
