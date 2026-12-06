module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaron Kent-Dobias, "Structure of solutions
   to continuous constraint satisfaction problems through the statistics of wedged and inscribed
   spheres", arXiv:2510.12926 (v1), https://arxiv.org/abs/2510.12926. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2510_12926.Defs

/-!
# Solution-Space Skeleton Graphs, Leaf Counts, and Cyclomatic Bounds

This module formalizes the combinatorial graph theory connecting the counts of wedged points
and inscribed spheres to the topology of the solution space in Jaron Kent-Dobias,
*"Structure of solutions to continuous constraint satisfaction problems through the statistics
of wedged and inscribed spheres"* (`arXiv:2510.12926v1`, Section 3.3), under standard Lean axioms,
building on `SimpleGraph.cyclomaticNumber` from `PaperLib.Combinatorics.SimpleGraph.CycleSpace`.

## Main declarations

* `Papers.arxiv_2510_12926.IsLeaf` / `IsInternalVertex` / `IsSphereSkeleton`:
  degree predicates for skeleton graphs whose leaves correspond to wedged points (degree `1`)
  and whose internal vertices correspond to inscribed spheres (degree `D + 1`).
* `Papers.arxiv_2510_12926.leafCount` / `internalCount`:
  leaf count `#_0` and internal vertex count `#_insc`.
* `Papers.arxiv_2510_12926.tree_leafCount_eq` / `tree_leaf_to_internal_ratio` /
  `star_tree_leafCount`: connected tree leaf count `#_0 = #_insc * (D - 1) + 2`,
  leaf-to-internal ratio (Eq. 12), and the initial star graph `S_{D+1}` count.
* `Papers.arxiv_2510_12926.acyclic_leafCount_eq` / `forest_leaf_to_internal_ratio` /
  `forest_ratio_gt` / `forest_ratio_le`: forest leaf formula `#_0 = #_insc * (D - 1) + 2m`
  and ratio bounds `(D - 1, D + 1]` for `m ≥ 1` simply connected components (Eq. 13).
* `Papers.arxiv_2510_12926.connected_leafCount_add_two_mul_cyclomatic` /
  `not_isTree_of_leafCount_lt` / `not_isAcyclic_of_leafCount_lt`:
  loop-defect identity `#_0 + 2 * G.cyclomaticNumber = #_insc * (D - 1) + 2` and topological
  cycle obstructions when `#_0 < #_insc * (D - 1) + 2` or `#_0 < #_insc` (`D ≥ 2`).
* `Papers.arxiv_2510_12926.leaf_split_preserves_tree_relation` /
  `leaf_annihilation_preserves_loop_relation` / `void_cavitation_preserves_forest_relation`:
  conservation laws for the three topology-changing processes in Fig. 2.

## Source correspondence

* `inscribed_spheres.tex`, Section 3.3,
  Eqs. (12)–(13), and Figs. 2, 4, and 6.
-/

public section

namespace Papers.arxiv_2510_12926

/-! ### Skeleton graph predicates and vertex counts -/

section SkeletonGraph

variable {V : Type*} [Fintype V]

/-- A vertex `v` of a skeleton graph `G` is a leaf (corresponding to a wedged point of radius
zero) if it has degree `1` (Section 3.3, lines 421 and 431–432). -/
def IsLeaf (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  G.degree v = 1

@[simp]
theorem isLeaf_iff (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    IsLeaf G v ↔ G.degree v = 1 := by
  unfold IsLeaf; rfl

/-- A vertex `v` of a `D`-dimensional skeleton graph `G` is an internal vertex (corresponding
to an inscribed sphere touching `D + 1` constraints) if it has degree `D + 1`
(Section 3.3, lines 423–431). -/
def IsInternalVertex (D : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  G.degree v = D + 1

@[simp]
theorem isInternalVertex_iff (D : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    IsInternalVertex D G v ↔ G.degree v = D + 1 := by
  unfold IsInternalVertex; rfl

/-- A finite simple graph `G` is a `D`-dimensional sphere skeleton graph if every vertex is
either a leaf of degree `1` (wedged point) or an internal vertex of degree `D + 1`
(inscribed sphere) (Section 3.3, lines 430–432). -/
def IsSphereSkeleton (D : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v = 1 ∨ G.degree v = D + 1

@[simp]
theorem isSphereSkeleton_iff (D : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSphereSkeleton D G ↔ ∀ v : V, G.degree v = 1 ∨ G.degree v = D + 1 := by
  unfold IsSphereSkeleton; rfl

theorem IsSphereSkeleton.leaf_or_internal {D : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSphereSkeleton D G) (v : V) :
    IsLeaf G v ∨ IsInternalVertex D G v := by
  rw [isLeaf_iff, isInternalVertex_iff]
  exact hG v

/-- The finite set of leaf vertices (wedged points) of `G`. -/
def leafVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ G.degree v = 1

theorem leafVertices_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    leafVertices G = Finset.univ.filter fun v ↦ G.degree v = 1 := by
  unfold leafVertices; rfl

@[simp]
theorem mem_leafVertices_iff (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ leafVertices G ↔ G.degree v = 1 := by
  unfold leafVertices; simp

/-- The number `#_0` of leaves (wedged points) in the skeleton graph `G`. -/
def leafCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (leafVertices G).card

theorem leafCount_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    leafCount G = (leafVertices G).card := by
  unfold leafCount; rfl

/-- The finite set of internal vertices (inscribed spheres of degree `D + 1`) of `G`. -/
def internalVertices (D : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ G.degree v = D + 1

theorem internalVertices_def (D : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    internalVertices D G = Finset.univ.filter fun v ↦ G.degree v = D + 1 := by
  unfold internalVertices; rfl

@[simp]
theorem mem_internalVertices_iff (D : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ internalVertices D G ↔ G.degree v = D + 1 := by
  unfold internalVertices; simp

/-- The number `#_insc` of internal vertices (inscribed spheres) in the skeleton graph `G`. -/
def internalCount (D : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (internalVertices D G).card

theorem internalCount_def (D : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    internalCount D G = (internalVertices D G).card := by
  unfold internalCount; rfl

/-- When `1 ≤ D`, leaves (degree `1`) and internal vertices (degree `D + 1`) are disjoint. -/
theorem disjoint_leafVertices_internalVertices {D : ℕ} (hD : 1 ≤ D)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Disjoint (leafVertices G) (internalVertices D G) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_leafVertices_iff] at hv1
  rw [mem_internalVertices_iff] at hv2
  omega

/-- In a `D`-dimensional sphere skeleton graph, every vertex is either a leaf or an internal
vertex, so their union is `Finset.univ`. -/
theorem leafVertices_union_internalVertices [DecidableEq V] {D : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSphereSkeleton D G) :
    leafVertices G ∪ internalVertices D G = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_leafVertices_iff, mem_internalVertices_iff, Finset.mem_univ,
    iff_true]
  exact hG v

/-- For `1 ≤ D`, the total vertex count of a `D`-dimensional sphere skeleton graph splits as
`|V(G)| = leafCount G + internalCount D G`. -/
theorem card_eq_leafCount_add_internalCount {D : ℕ} (hD : 1 ≤ D)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSphereSkeleton D G) :
    Fintype.card V = leafCount G + internalCount D G := by
  classical
  rw [leafCount_def, internalCount_def,
    ← Finset.card_union_of_disjoint (disjoint_leafVertices_internalVertices hD G),
    leafVertices_union_internalVertices hG, Finset.card_univ]

/-- For `1 ≤ D`, the degree sum of a `D`-dimensional sphere skeleton graph equals
`leafCount G + (D + 1) * internalCount D G`. -/
theorem sum_degrees_eq_leafCount_add_mul_internalCount {D : ℕ} (hD : 1 ≤ D)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSphereSkeleton D G) :
    ∑ v : V, G.degree v = leafCount G + (D + 1) * internalCount D G := by
  classical
  have huniv : (Finset.univ : Finset V) = leafVertices G ∪ internalVertices D G :=
    (leafVertices_union_internalVertices hG).symm
  rw [huniv, Finset.sum_union (disjoint_leafVertices_internalVertices hD G)]
  have hleaf : ∑ v ∈ leafVertices G, G.degree v = leafCount G := by
    rw [leafCount_def, Finset.sum_congr rfl fun v hv ↦ (mem_leafVertices_iff G v).mp hv]
    simp
  have hint : ∑ v ∈ internalVertices D G, G.degree v = (D + 1) * internalCount D G := by
    rw [internalCount_def, Finset.sum_congr rfl fun v hv ↦ (mem_internalVertices_iff D G v).mp hv]
    simp [mul_comm]
  rw [hleaf, hint]

/-- Handshaking identity for a `D`-dimensional sphere skeleton graph (`1 ≤ D`):
`2 * |E(G)| = leafCount G + (D + 1) * internalCount D G`. -/
theorem twice_card_edges_eq_leafCount_add_mul_internalCount {D : ℕ} (hD : 1 ≤ D)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSphereSkeleton D G) :
    2 * G.edgeFinset.card = leafCount G + (D + 1) * internalCount D G := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact sum_degrees_eq_leafCount_add_mul_internalCount hD hG

/-! ### Connected tree leaf formula (Section 3.3, Eq. 12) -/

/-- **Connected tree leaf count formula** (Section 3.3, lines 482–484):
a connected tree skeleton graph with `n` internal vertices of degree `D + 1` (`1 ≤ D`) has
`#_0 = n * (D - 1) + 2` leaves. -/
theorem tree_leafCount_eq {D : ℕ} (hD : 1 ≤ D) {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : G.IsTree) (hG : IsSphereSkeleton D G) :
    leafCount G = internalCount D G * (D - 1) + 2 := by
  have hdeg := twice_card_edges_eq_leafCount_add_mul_internalCount hD hG
  have hcard := card_eq_leafCount_add_internalCount hD hG
  have hedge := htree.card_edgeFinset
  have hD1 : (D + 1) * internalCount D G = internalCount D G * (D - 1) + 2 * internalCount D G := by
    have : D + 1 = (D - 1) + 2 := by omega
    calc
      (D + 1) * internalCount D G = ((D - 1) + 2) * internalCount D G := by rw [this]
      _ = internalCount D G * (D - 1) + 2 * internalCount D G := by ring
  omega

/-- **Connected tree leaf-to-internal ratio** (Section 3.3, Eq. 12):
for a connected tree skeleton graph with `n > 0` internal vertices (`1 ≤ D`),
`#_0 / #_insc = D - 1 + 2 / #_insc`. -/
theorem tree_leaf_to_internal_ratio {D : ℕ} (hD : 1 ≤ D) {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : G.IsTree) (hG : IsSphereSkeleton D G) (hn : 0 < internalCount D G) :
    (leafCount G : ℝ) / (internalCount D G : ℝ) =
      (D : ℝ) - 1 + 2 / (internalCount D G : ℝ) := by
  have hleaf := tree_leafCount_eq hD htree hG
  have hnR : (internalCount D G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hnat : leafCount G + internalCount D G = internalCount D G * D + 2 := by
    have : internalCount D G * (D - 1) + internalCount D G = internalCount D G * D := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : internalCount D G ≤ internalCount D G * D := Nat.le_mul_of_pos_right _ hD
      omega
    omega
  have hnatR : (leafCount G : ℝ) + (internalCount D G : ℝ) =
      (internalCount D G : ℝ) * (D : ℝ) + 2 := by
    exact_mod_cast hnat
  have hcast : (leafCount G : ℝ) = (internalCount D G : ℝ) * ((D : ℝ) - 1) + 2 := by
    linarith
  rw [hcast]
  field_simp [hnR]

/-- **Initial isostatic star graph `S_{D+1}`** (Section 3.3, lines 440–443):
a connected tree skeleton graph with a single inscribed sphere (`internalCount D G = 1`, `1 ≤ D`)
has `D + 1` wedged points (leaves), `D + 2` vertices, and `D + 1` edges. -/
theorem star_tree_leafCount {D : ℕ} (hD : 1 ≤ D) {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : G.IsTree) (hG : IsSphereSkeleton D G) (hn : internalCount D G = 1) :
    leafCount G = D + 1 := by
  have hleaf := tree_leafCount_eq hD htree hG
  rw [hn, one_mul] at hleaf
  omega

theorem star_tree_card_vertices {D : ℕ} (hD : 1 ≤ D) {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : G.IsTree) (hG : IsSphereSkeleton D G) (hn : internalCount D G = 1) :
    Fintype.card V = D + 2 := by
  rw [card_eq_leafCount_add_internalCount hD hG, star_tree_leafCount hD htree hG hn, hn]

theorem star_tree_card_edges {D : ℕ} (hD : 1 ≤ D) {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : G.IsTree) (hG : IsSphereSkeleton D G) (hn : internalCount D G = 1) :
    G.edgeFinset.card = D + 1 := by
  have hcard := star_tree_card_vertices hD htree hG hn
  have hedge := htree.card_edgeFinset
  omega

/-! ### Forest of `m` trees leaf formula and bounds (Section 3.3, Eq. 13) -/

/-- **Acyclic forest leaf count formula** (Section 3.3, lines 488–495):
for an acyclic skeleton graph `G` (`1 ≤ D`) with `m = Nat.card G.ConnectedComponent` connected
components, `#_0 = #_insc * (D - 1) + 2 * m`. -/
theorem acyclic_leafCount_eq {D : ℕ} (hD : 1 ≤ D) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) (hG : IsSphereSkeleton D G) :
    leafCount G = internalCount D G * (D - 1) + 2 * Nat.card G.ConnectedComponent := by
  have hdeg := twice_card_edges_eq_leafCount_add_mul_internalCount hD hG
  have hcard := card_eq_leafCount_add_internalCount hD hG
  have hcomp := hacyc.ncard_edgeSet_add_card_connectedComponent
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card (α := V)] at hcomp
  have hD1 : (D + 1) * internalCount D G = internalCount D G * (D - 1) + 2 * internalCount D G := by
    have : D + 1 = (D - 1) + 2 := by omega
    calc
      (D + 1) * internalCount D G = ((D - 1) + 2) * internalCount D G := by rw [this]
      _ = internalCount D G * (D - 1) + 2 * internalCount D G := by ring
  omega

/-- **Acyclic forest leaf-to-internal ratio** (Section 3.3, Eq. 13):
for an acyclic skeleton graph (`1 ≤ D`) with `0 < #_insc`,
`#_0 / #_insc = D - 1 + 2 * m / #_insc` where `m = Nat.card G.ConnectedComponent`. -/
theorem acyclic_leaf_to_internal_ratio {D : ℕ} (hD : 1 ≤ D) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) (hG : IsSphereSkeleton D G) (hn : 0 < internalCount D G) :
    (leafCount G : ℝ) / (internalCount D G : ℝ) =
      (D : ℝ) - 1 + 2 * (Nat.card G.ConnectedComponent : ℝ) / (internalCount D G : ℝ) := by
  have hleaf := acyclic_leafCount_eq hD hacyc hG
  have hnR : (internalCount D G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hnat : leafCount G + internalCount D G =
      internalCount D G * D + 2 * Nat.card G.ConnectedComponent := by
    have : internalCount D G * (D - 1) + internalCount D G = internalCount D G * D := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : internalCount D G ≤ internalCount D G * D := Nat.le_mul_of_pos_right _ hD
      omega
    omega
  have hnatR : (leafCount G : ℝ) + (internalCount D G : ℝ) =
      (internalCount D G : ℝ) * (D : ℝ) + 2 * (Nat.card G.ConnectedComponent : ℝ) := by
    exact_mod_cast hnat
  have hcast : (leafCount G : ℝ) =
      (internalCount D G : ℝ) * ((D : ℝ) - 1) + 2 * (Nat.card G.ConnectedComponent : ℝ) := by
    linarith
  rw [hcast]
  field_simp [hnR]

/-- Total number of leaves `∑_{i=1}^m (n_i (D - 1) + 2)` in a forest of `m` trees whose
`i`-th component contains `n_i` internal vertices (Section 3.3, Eq. 13). -/
def forestLeafSum (D : ℕ) {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, (n i * (D - 1) + 2)

theorem forestLeafSum_def (D : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    forestLeafSum D n = ∑ i : Fin m, (n i * (D - 1) + 2) := by
  unfold forestLeafSum; rfl

/-- Total number of internal vertices `∑_{i=1}^m n_i` across `m` components. -/
def forestInternalSum {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, n i

theorem forestInternalSum_def {m : ℕ} (n : Fin m → ℕ) :
    forestInternalSum n = ∑ i : Fin m, n i := by
  unfold forestInternalSum; rfl

theorem forestLeafSum_eq {m : ℕ} (D : ℕ) (n : Fin m → ℕ) :
    forestLeafSum D n = forestInternalSum n * (D - 1) + 2 * m := by
  rw [forestLeafSum_def, forestInternalSum_def, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm m 2]

theorem le_forestInternalSum {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) :
    m ≤ forestInternalSum n := by
  rw [forestInternalSum_def]
  calc
    m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, n i := Finset.sum_le_sum fun i _ ↦ hn i

/-- **Component-wise forest ratio identity** (Section 3.3, Eq. 13):
for `m ≥ 1` trees with positive internal vertex counts `n_i ≥ 1`,
`(∑_i (n_i (D - 1) + 2)) / (∑_i n_i) = D - 1 + 2m / (∑_i n_i)`. -/
theorem forest_leaf_to_internal_ratio {D m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m)
    {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (forestLeafSum D n : ℝ) / (forestInternalSum n : ℝ) =
      (D : ℝ) - 1 + 2 * (m : ℝ) / (forestInternalSum n : ℝ) := by
  have hsum := forestLeafSum_eq D n
  have hpos : 0 < forestInternalSum n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega))
    (le_forestInternalSum hn)
  have hne : (forestInternalSum n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hnat : forestLeafSum D n + forestInternalSum n = forestInternalSum n * D + 2 * m := by
    have : forestInternalSum n * (D - 1) + forestInternalSum n = forestInternalSum n * D := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : forestInternalSum n ≤ forestInternalSum n * D := Nat.le_mul_of_pos_right _ hD
      omega
    omega
  have hcast : (forestLeafSum D n : ℝ) + (forestInternalSum n : ℝ) =
      (forestInternalSum n : ℝ) * (D : ℝ) + 2 * (m : ℝ) := by
    exact_mod_cast hnat
  have hleafR : (forestLeafSum D n : ℝ) =
      (forestInternalSum n : ℝ) * ((D : ℝ) - 1) + 2 * (m : ℝ) := by
    linarith
  rw [hleafR]
  field_simp [hne]

/-- **Lower bound for forest leaf-to-internal ratio** (Section 3.3, Eq. 13):
for `m ≥ 1` simply connected components with `n_i ≥ 1`, `#_0 / #_insc > D - 1`. -/
theorem forest_ratio_gt {D m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m)
    {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (D : ℝ) - 1 < (forestLeafSum D n : ℝ) / (forestInternalSum n : ℝ) := by
  rw [forest_leaf_to_internal_ratio hD hm hn]
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hpos : (0 : ℝ) < (forestInternalSum n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_forestInternalSum hn))
  have hquot : 0 < 2 * (m : ℝ) / (forestInternalSum n : ℝ) := div_pos (by positivity) hpos
  linarith

/-- **Upper bound for forest leaf-to-internal ratio** (Section 3.3, Eq. 13):
since `∑_{i=1}^m n_i ≥ m` for `n_i ≥ 1`, `#_0 / #_insc ≤ D + 1`, with equality iff every
component is an isolated star graph `S_{D+1}` (`n_i = 1` for all `i`). -/
theorem forest_ratio_le {D m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m)
    {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (forestLeafSum D n : ℝ) / (forestInternalSum n : ℝ) ≤ (D : ℝ) + 1 := by
  rw [forest_leaf_to_internal_ratio hD hm hn]
  have hmle : (m : ℝ) ≤ (forestInternalSum n : ℝ) := Nat.cast_le.mpr (le_forestInternalSum hn)
  have hpos : (0 : ℝ) < (forestInternalSum n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_forestInternalSum hn))
  have hquot : 2 * (m : ℝ) / (forestInternalSum n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

/-! ### Connected graphs with cycles and topological obstructions (Section 3.3, lines 500–541) -/

/-- **Loop-defect conservation identity** (Section 3.3, lines 504–522):
for any connected `D`-dimensional sphere skeleton graph (`1 ≤ D`), adding `c = G.cyclomaticNumber`
independent loops reduces the leaf count by `2c` relative to a tree:
`#_0 + 2 * G.cyclomaticNumber = #_insc * (D - 1) + 2`. -/
theorem connected_leafCount_add_two_mul_cyclomatic {D : ℕ} (hD : 1 ≤ D)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : IsSphereSkeleton D G) :
    leafCount G + 2 * G.cyclomaticNumber = internalCount D G * (D - 1) + 2 := by
  have hcyc := hconn.cyclomaticNumber_add_card_verts
  have hdeg := twice_card_edges_eq_leafCount_add_mul_internalCount hD hG
  have hcard := card_eq_leafCount_add_internalCount hD hG
  have hD1 : (D + 1) * internalCount D G = internalCount D G * (D - 1) + 2 * internalCount D G := by
    have : D + 1 = (D - 1) + 2 := by omega
    calc
      (D + 1) * internalCount D G = ((D - 1) + 2) * internalCount D G := by rw [this]
      _ = internalCount D G * (D - 1) + 2 * internalCount D G := by ring
  omega

/-- In a connected `D`-dimensional sphere skeleton graph (`1 ≤ D`), the leaf count is bounded
above by the tree value `#_insc * (D - 1) + 2`. -/
theorem connected_leafCount_le_tree_bound {D : ℕ} (hD : 1 ≤ D)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : IsSphereSkeleton D G) :
    leafCount G ≤ internalCount D G * (D - 1) + 2 := by
  have hid := connected_leafCount_add_two_mul_cyclomatic hD hconn hG
  omega

/-- **Topological obstruction from leaf deficit** (Section 3.3, lines 504–522):
if a connected `D`-dimensional sphere skeleton graph (`1 ≤ D`) has strictly fewer leaves than
`#_insc * (D - 1) + 2`, then its cyclomatic number satisfies `1 ≤ G.cyclomaticNumber` and `G` is
not a tree (`¬G.IsTree`). -/
theorem not_isTree_of_leafCount_lt {D : ℕ} (hD : 1 ≤ D)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : IsSphereSkeleton D G)
    (hlt : leafCount G < internalCount D G * (D - 1) + 2) :
    1 ≤ G.cyclomaticNumber ∧ ¬G.IsTree := by
  have hid := connected_leafCount_add_two_mul_cyclomatic hD hconn hG
  have hc : 1 ≤ G.cyclomaticNumber := by omega
  refine ⟨hc, fun htree ↦ ?_⟩
  have h0 := htree.cyclomaticNumber_eq_zero
  omega

/-- **Cycle obstruction when `#_0 < #_insc` in dimension `D ≥ 2`** (Section 3.3, lines 537–538):
even without assuming connectedness, any `D`-dimensional sphere skeleton graph (`2 ≤ D`) with
`#_0 < #_insc` cannot be acyclic (`¬G.IsAcyclic`), because every acyclic skeleton graph
satisfies `#_0 = #_insc * (D - 1) + 2m ≥ #_insc`. -/
theorem not_isAcyclic_of_leafCount_lt_general {D : ℕ} (hD : 2 ≤ D)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSphereSkeleton D G) (hlt : leafCount G < internalCount D G) :
    ¬G.IsAcyclic := by
  intro hacyc
  have hleaf := acyclic_leafCount_eq (by omega) hacyc hG
  have hmul : internalCount D G ≤ internalCount D G * (D - 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- **Connected cycle obstruction when `#_0 < #_insc` in dimension `D ≥ 2`**
(Section 3.3, lines 537–538):
if `2 ≤ D`, `G.Connected`, `IsSphereSkeleton D G`, `0 < internalCount D G`, and
`leafCount G < internalCount D G` (corresponding to `log #_0 < log #_insc`), then `¬G.IsAcyclic`
and `1 ≤ G.cyclomaticNumber`. -/
theorem not_isAcyclic_of_leafCount_lt {D : ℕ} (hD : 2 ≤ D)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : IsSphereSkeleton D G)
    (hn : 0 < internalCount D G) (hlt : leafCount G < internalCount D G) :
    ¬G.IsAcyclic ∧ 1 ≤ G.cyclomaticNumber := by
  have _ := hn
  have hnotacyc := not_isAcyclic_of_leafCount_lt_general hD hG hlt
  have hmul : internalCount D G ≤ internalCount D G * (D - 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have htree := not_isTree_of_leafCount_lt (by omega) hconn hG (by omega)
  exact ⟨hnotacyc, htree.1⟩

/-! ### Graph topology transitions and planar `D = 2` void arithmetic benchmarks -/

/-- **Process 1 — Leaf splitting conservation** (Section 3.3, Fig. 2 left, lines 446–448, 469–471):
splitting an existing leaf into `D` new leaves at a new internal vertex of degree `D + 1`
changes `(n, L) ↦ (n + 1, L - 1 + D)`, preserving the connected tree leaf relation
`L = n * (D - 1) + 2` for `1 ≤ D`. -/
theorem leaf_split_preserves_tree_relation {D n L : ℕ} (hD : 1 ≤ D)
    (htree : L = n * (D - 1) + 2) :
    L - 1 + D = (n + 1) * (D - 1) + 2 := by
  have hprod : (n + 1) * (D - 1) = n * (D - 1) + (D - 1) := by ring
  omega

/-- **Process 2 — Leaf annihilation conservation** (Section 3.3, Fig. 2 center, lines 448–449,
471–473):
when two leaves meet and annihilate to form an edge between internal vertices, `(n, L, c)`
updates to `(n, L - 2, c + 1)`, preserving the loop-defect identity
`L + 2 * c = n * (D - 1) + 2` for `2 ≤ L`. -/
theorem leaf_annihilation_preserves_loop_relation {D n L c : ℕ} (hL : 2 ≤ L)
    (hrel : L + 2 * c = n * (D - 1) + 2) :
    L - 2 + 2 * (c + 1) = n * (D - 1) + 2 := by
  omega

/-- **Process 3 — Void cavitation conservation** (Section 3.3, Fig. 2 right, lines 444–445,
473–474):
the cavitation of a new isostatic star void `S_{D+1}` updates `(n, L, m)` to
`(n + 1, L + (D + 1), m + 1)`, preserving the forest leaf relation `L = n * (D - 1) + 2 * m`
for `1 ≤ D`. -/
theorem void_cavitation_preserves_forest_relation {D n L m : ℕ} (hD : 1 ≤ D)
    (hforest : L = n * (D - 1) + 2 * m) :
    L + (D + 1) = (n + 1) * (D - 1) + 2 * (m + 1) := by
  have hD1 : D + 1 = (D - 1) + 2 := by omega
  calc
    L + (D + 1) = n * (D - 1) + 2 * m + ((D - 1) + 2) := by rw [hforest, hD1]
    _ = (n + 1) * (D - 1) + 2 * (m + 1) := by ring

/-- Planar `D = 2` four-sphere void benchmark (Section 3.3, Fig. 4):
a connected tree skeleton graph in `D = 2` with `n = 4` inscribed spheres has `L = 6` wedged
points. -/
theorem planar_four_inscribed_leafCount {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : G.IsTree) (hG : IsSphereSkeleton 2 G) (hn : internalCount 2 G = 4) :
    leafCount G = 6 := by
  have hleaf := tree_leafCount_eq (by decide : 1 ≤ 2) htree hG
  omega

/-- Planar `D = 2` simply connected void benchmark (Section 3.3, Fig. 6 left):
a connected tree skeleton graph in `D = 2` with `#_insc = 13` inscribed spheres has `#_0 = 15`
wedged points. -/
theorem planar_simply_connected_void_benchmark {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : G.IsTree) (hG : IsSphereSkeleton 2 G) (hn : internalCount 2 G = 13) :
    leafCount G = 15 := by
  have hleaf := tree_leafCount_eq (by decide : 1 ≤ 2) htree hG
  omega

/-- Planar `D = 2` single-loop void benchmark (Section 3.3, Fig. 6 right):
in a connected `D = 2` sphere skeleton graph with `#_insc = 13` inscribed spheres and `#_0 = 13`
wedged points, the cyclomatic number is `G.cyclomaticNumber = 1`, `G` is unicyclic, and
`¬G.IsTree`. -/
theorem planar_loop_void_benchmark {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : IsSphereSkeleton 2 G)
    (hn : internalCount 2 G = 13) (hl : leafCount G = 13) :
    G.cyclomaticNumber = 1 ∧ G.IsUnicyclic ∧ ¬G.IsTree := by
  have hid := connected_leafCount_add_two_mul_cyclomatic (by decide : 1 ≤ 2) hconn hG
  rw [hn, hl] at hid
  have hc : G.cyclomaticNumber = 1 := by omega
  have huni : G.IsUnicyclic :=
    SimpleGraph.isUnicyclic_iff_connected_and_cyclomaticNumber_eq_one.mpr ⟨hconn, hc⟩
  exact ⟨hc, huni, fun htree ↦ by have := htree.cyclomaticNumber_eq_zero; omega⟩

end SkeletonGraph

attribute [nolint defsWithUnderscore]
  IsLeaf IsInternalVertex IsSphereSkeleton leafVertices leafCount
  internalVertices internalCount forestLeafSum forestInternalSum

end Papers.arxiv_2510_12926
