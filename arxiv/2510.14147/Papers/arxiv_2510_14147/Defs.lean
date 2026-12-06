module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Raulet, Dmitriy Morozov, Aydin
   Buluc, Katherine Yelick, "Distributed-Memory Parallel Algorithms for Fixed-Radius Near
   Neighbor Graph Construction", arXiv:2510.14147, https://arxiv.org/abs/2510.14147. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Positivity

/-!
# Metric Space, Near-Neighbor Graph, Voronoi Diagram, and Expansion Constant Definitions

Formalization of Section 3 (`main.tex:158-202`) of
G. Raulet, D. Morozov, A. Buluc, and K. Yelick, *Distributed-Memory Parallel Algorithms for
Fixed-Radius Near Neighbor Graph Construction* (`arXiv:2510.14147`), under standard Lean axioms.

## Main definitions

- `epsilonEdgeSet`, `epsilonGraph`: fixed-radius `ε`-near neighbor pair set and loopless
  `SimpleGraph` on a finite metric point cloud `P`.
- `pointSetDist`, `ballIn`, `ballUnion`, `coverageRadius`, `IsRNet`: point-to-set distance (via
  Mathlib's `Metric.infDist`), finite-cloud closed balls, ball unions, coverage radius, and
  `r`-nets.
- `minPairwiseDist`, `spread`: minimum distinct pairwise distance and spread (aspect ratio)
  `Δ(P) = diam(P) / minPairwiseDist(P)`.
- `IsVoronoiPartition`, `voronoiCell`, `voronoiCellRadius`: general Voronoi partitions with
  tie-breaking, canonical lexicographic Voronoi cells, and cell radii.
- `HasExpansionBound`, `expansionConstant`, `HasLiteralExpansionBound`: the Karger–Ruhl
  expansion constant (`|B(p, 2r)| ≤ c · |B(p, r)|`) together with a disproof of the reversed
  inequality printed at `main.tex:184`.

## Main results

- `pointSetDist_eq_inf'`, `exists_mem_dist_eq_pointSetDist`: exact finite-minimum characterization
  of `pointSetDist`.
- `subset_ballUnion_iff_coverageRadius_le`: exact minimality characterization of `coverageRadius`.
- `one_le_spread`: `1 ≤ Δ(P)` whenever `2 ≤ P.card`.
- `isVoronoiPartition_voronoiCell`: canonical lexicographic Voronoi cells partition `P`.
- `not_hasLiteralExpansionBound`: no nonempty finite metric space satisfies the literal reversed
  inequality of `main.tex:184`.
- `hasExpansionBound_expansionConstant`: every finite metric space attains a unique smallest
  expansion constant `c ≥ 2` under the standard Karger–Ruhl bound.
-/

public section

namespace Papers.arxiv_2510_14147

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The set of ordered pairs `(p, q) ∈ P × P` within distance `ε`, matching `E = {(p, q) :
d(p, q) ≤ ε}` (`main.tex:169`) and the per-processor edge sets of Algorithms 4–6. -/
def epsilonEdgeSet (P : Finset X) (ε : ℝ) : Set (X × X) :=
  {pq | pq.1 ∈ P ∧ pq.2 ∈ P ∧ dist pq.1 pq.2 ≤ ε}

/-- Membership characterization for `epsilonEdgeSet`. -/
lemma mem_epsilonEdgeSet_iff {P : Finset X} {ε : ℝ} {p q : X} :
    (p, q) ∈ epsilonEdgeSet P ε ↔ p ∈ P ∧ q ∈ P ∧ dist p q ≤ ε :=
  Iff.rfl

/-- Symmetry of `epsilonEdgeSet`. -/
theorem epsilonEdgeSet_symm {P : Finset X} {ε : ℝ} {p q : X}
    (h : (p, q) ∈ epsilonEdgeSet P ε) : (q, p) ∈ epsilonEdgeSet P ε :=
  ⟨h.2.1, h.1, by simpa [dist_comm] using h.2.2⟩

/-- The loopless undirected `ε`-near neighbor graph on a finite point set `P` (`main.tex:169`),
represented as a canonical Mathlib `SimpleGraph` on the subtype `P`. -/
def epsilonGraph (P : Finset X) (ε : ℝ) : SimpleGraph P where
  Adj p q := p ≠ q ∧ dist p.1 q.1 ≤ ε
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [dist_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `epsilonGraph`. -/
lemma epsilonGraph_adj_iff {P : Finset X} {ε : ℝ} {p q : P} :
    (epsilonGraph P ε).Adj p q ↔ p ≠ q ∧ dist p.1 q.1 ≤ ε :=
  Iff.rfl

/-- Bridge between `epsilonGraph` adjacency and `epsilonEdgeSet`. -/
theorem epsilonGraph_adj_iff_mem_epsilonEdgeSet {P : Finset X} {ε : ℝ} {p q : P} :
    (epsilonGraph P ε).Adj p q ↔ p ≠ q ∧ (p.1, q.1) ∈ epsilonEdgeSet P ε := by
  simp only [epsilonGraph_adj_iff, mem_epsilonEdgeSet_iff, p.2, q.2, true_and]

/-- Distance from a point `p` to a finite subset `S`, defined via Mathlib's `Metric.infDist`
(`main.tex:170`). -/
noncomputable def pointSetDist (p : X) (S : Finset X) : ℝ :=
  Metric.infDist p (S : Set X)

/-- `pointSetDist` is always nonnegative. -/
theorem pointSetDist_nonneg (p : X) (S : Finset X) : 0 ≤ pointSetDist p S :=
  Metric.infDist_nonneg

/-- `pointSetDist p S ≤ dist p x` for every `x ∈ S`. -/
theorem pointSetDist_le_dist {p x : X} {S : Finset X} (hx : x ∈ S) :
    pointSetDist p S ≤ dist p x :=
  Metric.infDist_le_dist_of_mem hx

/-- For a nonempty finite set `S`, `pointSetDist p S` equals the finite minimum
`min_{x ∈ S} d(p, x)` (`main.tex:170`). -/
theorem pointSetDist_eq_inf' (p : X) {S : Finset X} (hS : S.Nonempty) :
    pointSetDist p S = S.inf' hS (fun x ↦ dist p x) := by
  apply le_antisymm
  · exact Finset.le_inf' hS _ fun x hx ↦ pointSetDist_le_dist hx
  · exact (Metric.le_infDist hS.to_set).2 fun x hx ↦ Finset.inf'_le (fun y ↦ dist p y) hx

/-- Lower bound characterization for `pointSetDist` on a nonempty finite set. -/
theorem le_pointSetDist_iff {p : X} {S : Finset X} (hS : S.Nonempty) {r : ℝ} :
    r ≤ pointSetDist p S ↔ ∀ x ∈ S, r ≤ dist p x :=
  Metric.le_infDist hS.to_set

/-- Every nonempty finite set `S` attains `pointSetDist p S` at a nearest neighbor `x ∈ S`. -/
theorem exists_mem_dist_eq_pointSetDist (p : X) {S : Finset X} (hS : S.Nonempty) :
    ∃ x ∈ S, dist p x = pointSetDist p S := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hS (fun y ↦ dist p y)
  exact ⟨x, hx, by rw [pointSetDist_eq_inf' p hS, hmin]⟩

/-- If `p ∈ S`, then `pointSetDist p S = 0`. -/
theorem pointSetDist_eq_zero_of_mem {p : X} {S : Finset X} (hp : p ∈ S) :
    pointSetDist p S = 0 :=
  Metric.infDist_zero_of_mem hp

/-- The closed ball `B(p, r) = {x ∈ P : d(p, x) ≤ r}` restricted to `P` (`main.tex:172`). -/
noncomputable def ballIn (P : Finset X) (p : X) (r : ℝ) : Finset X := by
  classical exact P.filter (fun x ↦ dist p x ≤ r)

/-- Membership characterization for `ballIn`. -/
lemma mem_ballIn_iff {P : Finset X} {p x : X} {r : ℝ} :
    x ∈ ballIn P p r ↔ x ∈ P ∧ dist p x ≤ r := by
  classical
  simp [ballIn]

/-- Set coercion bridge identifying `ballIn P p r` with `P ∩ Metric.closedBall p r`. -/
theorem coe_ballIn_eq_inter_closedBall (P : Finset X) (p : X) (r : ℝ) :
    (ballIn P p r : Set X) = (P : Set X) ∩ Metric.closedBall p r := by
  ext x
  simp only [Finset.mem_coe, mem_ballIn_iff, Set.mem_inter_iff, Metric.mem_closedBall, dist_comm]

/-- `ballIn P p r` is a subset of `P`. -/
theorem ballIn_subset (P : Finset X) (p : X) (r : ℝ) : ballIn P p r ⊆ P := by
  intro x hx
  exact (mem_ballIn_iff.mp hx).1

/-- Monotonicity of `ballIn` in the radius. -/
@[gcongr]
theorem ballIn_mono {P : Finset X} {p : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ballIn P p r₁ ⊆ ballIn P p r₂ := by
  intro x hx
  obtain ⟨hxP, hdx⟩ := mem_ballIn_iff.mp hx
  exact mem_ballIn_iff.mpr ⟨hxP, hdx.trans hr⟩

/-- If `p ∈ P` and `0 ≤ r`, then `p ∈ ballIn P p r`. -/
theorem self_mem_ballIn {P : Finset X} {p : X} {r : ℝ} (hp : p ∈ P) (hr : 0 ≤ r) :
    p ∈ ballIn P p r :=
  mem_ballIn_iff.mpr ⟨hp, by simpa [dist_self] using hr⟩

/-- The union of balls `S_r = ⋃_{p ∈ S} B(p, r)` in `P` (`main.tex:173`). -/
noncomputable def ballUnion (P S : Finset X) (r : ℝ) : Finset X := by
  classical exact S.biUnion (fun p ↦ ballIn P p r)

/-- Membership characterization for `ballUnion`. -/
lemma mem_ballUnion_iff {P S : Finset X} {r : ℝ} {x : X} :
    x ∈ ballUnion P S r ↔ x ∈ P ∧ ∃ p ∈ S, dist p x ≤ r := by
  classical
  simp only [ballUnion, Finset.mem_biUnion, mem_ballIn_iff]
  constructor
  · rintro ⟨p, hp, hxP, hdx⟩
    exact ⟨hxP, p, hp, hdx⟩
  · rintro ⟨hxP, p, hp, hdx⟩
    exact ⟨p, hp, hxP, hdx⟩

/-- `ballUnion P S r` is a subset of `P`. -/
theorem ballUnion_subset (P S : Finset X) (r : ℝ) : ballUnion P S r ⊆ P := by
  intro x hx
  exact (mem_ballUnion_iff.mp hx).1

/-- The coverage radius of `S` with respect to `P`: the maximum over `p ∈ P` of `d(p, S)` (and
`0` if `P` is empty) (`main.tex:174`). -/
noncomputable def coverageRadius (P S : Finset X) : ℝ :=
  if hP : P.Nonempty then P.sup' hP (fun p ↦ pointSetDist p S) else 0

/-- For nonempty `P`, `coverageRadius P S` equals `max_{p ∈ P} d(p, S)`. -/
theorem coverageRadius_eq_sup' {P : Finset X} (hP : P.Nonempty) (S : Finset X) :
    coverageRadius P S = P.sup' hP (fun p ↦ pointSetDist p S) := by
  simp only [coverageRadius, hP, ↓reduceDIte]

/-- `coverageRadius` is nonnegative. -/
theorem coverageRadius_nonneg (P S : Finset X) : 0 ≤ coverageRadius P S := by
  by_cases hP : P.Nonempty
  · simp only [coverageRadius, hP, ↓reduceDIte]
    obtain ⟨p, hp⟩ := hP
    exact (pointSetDist_nonneg p S).trans (Finset.le_sup' (fun q ↦ pointSetDist q S) hp)
  · simp only [coverageRadius, hP, ↓reduceDIte, le_rfl]

/-- Exact characterization of `coverageRadius`: for nonempty `S` and `0 ≤ r`, `P ⊆ S_r` iff
`coverageRadius P S ≤ r` (`main.tex:174`). -/
theorem subset_ballUnion_iff_coverageRadius_le {P S : Finset X} (hS : S.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) :
    P ⊆ ballUnion P S r ↔ coverageRadius P S ≤ r := by
  by_cases hP : P.Nonempty
  · simp only [coverageRadius, hP, ↓reduceDIte, Finset.sup'_le_iff]
    constructor
    · intro hsub p hp
      obtain ⟨_, s, hs, hds⟩ := mem_ballUnion_iff.mp (hsub hp)
      exact (pointSetDist_le_dist hs).trans (by simpa [dist_comm] using hds)
    · intro hle p hp
      obtain ⟨s, hs, hmin⟩ := exists_mem_dist_eq_pointSetDist p hS
      refine mem_ballUnion_iff.mpr ⟨hp, s, hs, ?_⟩
      rw [dist_comm, hmin]
      exact hle p hp
  · have hPe : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
    subst hPe
    simp [coverageRadius, hr]

/-- `S` is an `r`-net for `P` (`main.tex:175`): `S ⊆ P`, coverage radius at most `r` (i.e.,
`P ⊆ S_r`), and minimum separation at least `r` among distinct points of `S`. -/
def IsRNet (P S : Finset X) (r : ℝ) : Prop :=
  S ⊆ P ∧ P ⊆ ballUnion P S r ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → r ≤ dist p q

/-- Characterization of `IsRNet` via subset, ball-union covering, and pairwise separation. -/
lemma isRNet_iff {P S : Finset X} {r : ℝ} :
    IsRNet P S r ↔ S ⊆ P ∧ P ⊆ ballUnion P S r ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → r ≤ dist p q :=
  Iff.rfl

/-- Characterization of `IsRNet` in terms of `coverageRadius` for nonempty `S` and `0 ≤ r`. -/
theorem isRNet_iff_coverageRadius {P S : Finset X} (hS : S.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    IsRNet P S r ↔
      S ⊆ P ∧ coverageRadius P S ≤ r ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → r ≤ dist p q := by
  simp only [IsRNet, subset_ballUnion_iff_coverageRadius_le hS hr]

/-- Abstract Voronoi partition of a finite point set `P` induced by sites `c : Fin m → X`
(`main.tex:178-179`): pairwise disjoint cells covering `P` such that every `p ∈ V i` minimizes
distance to `c i` among all sites `c j`. -/
structure IsVoronoiPartition (P : Finset X) {m : ℕ} (c : Fin m → X)
    (V : Fin m → Finset X) : Prop where
  /-- Every Voronoi cell is a subset of `P`. -/
  subset : ∀ i, V i ⊆ P
  /-- Distinct Voronoi cells are pairwise disjoint (tie-breaking prevents double counting). -/
  disjoint : Pairwise fun i j ↦ Disjoint (V i) (V j)
  /-- Every point of `P` belongs to at least one Voronoi cell. -/
  cover : ∀ p ∈ P, ∃ i : Fin m, p ∈ V i
  /-- Every point in cell `V i` is as close to `c i` as to any other site `c j`. -/
  nearest : ∀ i, ∀ p ∈ V i, ∀ j, dist p (c i) ≤ dist p (c j)

/-- The union of all cells in a Voronoi partition equals `P`. -/
theorem IsVoronoiPartition.biUnion_eq [DecidableEq X] {P : Finset X} {m : ℕ} {c : Fin m → X}
    {V : Fin m → Finset X} (hV : IsVoronoiPartition P c V) :
    Finset.univ.biUnion V = P := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hV.subset i hi, fun hp ↦ hV.cover p hp⟩

/-- For any Voronoi partition, every `p ∈ V i` satisfies `d(p, c_i) = d(p, C)` (`main.tex:178`). -/
theorem IsVoronoiPartition.dist_eq_infDist {P : Finset X} {m : ℕ} {c : Fin m → X}
    {V : Fin m → Finset X} (hV : IsVoronoiPartition P c V) {i : Fin m} {p : X}
    (hp : p ∈ V i) :
    dist p (c i) = Metric.infDist p (Set.range c) := by
  have hne : (Set.range c).Nonempty := ⟨c i, Set.mem_range_self i⟩
  apply le_antisymm
  · exact (Metric.le_infDist hne).2 fun x hx ↦ by
      obtain ⟨j, rfl⟩ := hx
      exact hV.nearest i p hp j
  · exact Metric.infDist_le_dist_of_mem (Set.mem_range_self i)

/-- Every point `p ∈ P` belongs to a unique cell of a Voronoi partition. -/
theorem IsVoronoiPartition.existsUnique_cell {P : Finset X} {m : ℕ} {c : Fin m → X}
    {V : Fin m → Finset X} (hV : IsVoronoiPartition P c V) {p : X} (hp : p ∈ P) :
    ∃! i : Fin m, p ∈ V i := by
  obtain ⟨i, hi⟩ := hV.cover p hp
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact Finset.disjoint_left.mp (hV.disjoint hji) hj hi

/-- Canonical lexicographic tie-breaking Voronoi cell `V_i` of `P` for sites `c : Fin m → X`
(`main.tex:178-179`): `p ∈ P` is assigned to the smallest index `i` minimizing `dist p (c i)`. -/
noncomputable def voronoiCell (P : Finset X) {m : ℕ} (c : Fin m → X) (i : Fin m) : Finset X := by
  classical
  exact P.filter fun p ↦
    (∀ j : Fin m, dist p (c i) ≤ dist p (c j)) ∧
    (∀ j : Fin m, j < i → dist p (c i) < dist p (c j))

/-- Membership characterization for `voronoiCell`. -/
lemma mem_voronoiCell_iff {P : Finset X} {m : ℕ} {c : Fin m → X} {i : Fin m} {p : X} :
    p ∈ voronoiCell P c i ↔
      p ∈ P ∧ (∀ j : Fin m, dist p (c i) ≤ dist p (c j)) ∧
        (∀ j : Fin m, j < i → dist p (c i) < dist p (c j)) := by
  classical
  simp [voronoiCell]

/-- For `m > 0`, the canonical lexicographic Voronoi cells form a valid `IsVoronoiPartition`. -/
theorem isVoronoiPartition_voronoiCell (P : Finset X) {m : ℕ} (hm : 0 < m) (c : Fin m → X) :
    IsVoronoiPartition P c (voronoiCell P c) where
  subset i p hp := (mem_voronoiCell_iff.mp hp).1
  disjoint i j hij := Finset.disjoint_left.mpr fun p hi hj ↦ by
    obtain ⟨_, hle_i, hlt_i⟩ := mem_voronoiCell_iff.mp hi
    obtain ⟨_, hle_j, hlt_j⟩ := mem_voronoiCell_iff.mp hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact not_lt_of_ge (hle_i j) (hlt_j i hlt)
    · exact not_lt_of_ge (hle_j i) (hlt_i j hgt)
  cover p hp := by
    classical
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let S : Finset (Fin m) :=
      Finset.univ.filter fun i ↦ ∀ j : Fin m, dist p (c i) ≤ dist p (c j)
    have hSne : S.Nonempty := by
      obtain ⟨i₀, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j : Fin m ↦ dist p (c j))
      refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩⟩
      rw [← hmin]
      exact Finset.inf'_le (fun k : Fin m ↦ dist p (c k)) (Finset.mem_univ j)
    let i := S.min' hSne
    have hiS : i ∈ S := Finset.min'_mem S hSne
    refine ⟨i, mem_voronoiCell_iff.mpr ⟨hp, (Finset.mem_filter.mp hiS).2, fun j hji ↦ ?_⟩⟩
    have hjnot : j ∉ S := fun hjS ↦ not_lt_of_ge (Finset.min'_le S j hjS) hji
    have hle : dist p (c i) ≤ dist p (c j) := (Finset.mem_filter.mp hiS).2 j
    refine lt_of_le_of_ne hle fun heq ↦ hjnot ?_
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ ?_⟩
    rw [← heq]
    exact (Finset.mem_filter.mp hiS).2 k
  nearest i p hp j := (mem_voronoiCell_iff.mp hp).2.1 j

/-- The radius `r_i = max_{p ∈ V_i} d(p, c_i)` of a Voronoi cell `V_i` (`main.tex:180`), defaulting
to `0` when `V_i` is empty. -/
noncomputable def voronoiCellRadius (V : Finset X) (c : X) : ℝ :=
  if hV : V.Nonempty then V.sup' hV (fun p ↦ dist p c) else 0

/-- `voronoiCellRadius` is always nonnegative. -/
theorem voronoiCellRadius_nonneg (V : Finset X) (c : X) : 0 ≤ voronoiCellRadius V c := by
  by_cases hV : V.Nonempty
  · simp only [voronoiCellRadius, hV, ↓reduceDIte]
    obtain ⟨p, hp⟩ := hV
    exact dist_nonneg.trans (Finset.le_sup' (fun q ↦ dist q c) hp)
  · simp only [voronoiCellRadius, hV, ↓reduceDIte, le_rfl]

/-- Every point `p ∈ V` has distance at most `voronoiCellRadius V c` from `c`. -/
theorem dist_le_voronoiCellRadius {V : Finset X} {c p : X} (hp : p ∈ V) :
    dist p c ≤ voronoiCellRadius V c := by
  have hV : V.Nonempty := ⟨p, hp⟩
  simp only [voronoiCellRadius, hV, ↓reduceDIte]
  exact Finset.le_sup' (fun q ↦ dist q c) hp

/-- Upper bound characterization of `voronoiCellRadius` for nonempty `V`. -/
theorem voronoiCellRadius_le_iff {V : Finset X} (hV : V.Nonempty) {c : X} {r : ℝ} :
    voronoiCellRadius V c ≤ r ↔ ∀ p ∈ V, dist p c ≤ r := by
  simp only [voronoiCellRadius, hV, ↓reduceDIte, Finset.sup'_le_iff]

/-- Every nonempty cell `V` attains `voronoiCellRadius V c` at some point `p ∈ V`. -/
theorem exists_mem_dist_eq_voronoiCellRadius {V : Finset X} (hV : V.Nonempty) (c : X) :
    ∃ p ∈ V, dist p c = voronoiCellRadius V c := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup' hV (fun q ↦ dist q c)
  exact ⟨p, hp, by simp only [voronoiCellRadius, hV, ↓reduceDIte, hmax]⟩

/-- The literal reversed expansion-constant inequality printed at `main.tex:183-184`:
`c ≥ 2` and `|B(p, 2r)| ≥ c · |B(p, r)|` for all `p ∈ P` and `r > 0`. -/
def HasLiteralExpansionBound (P : Finset X) (c : ℝ) : Prop :=
  2 ≤ c ∧ ∀ p ∈ P, ∀ r : ℝ, 0 < r → c * (ballIn P p r).card ≤ (ballIn P p (2 * r)).card

/-- Disproof of the literal expansion-constant inequality at `main.tex:183-184`: no nonempty
finite pseudometric space satisfies `|B(p, 2r)| ≥ c · |B(p, r)|` for any `c ≥ 2`, because
taking `r = diam(P) + 1` makes `B(p, r) = B(p, 2r) = P`. -/
theorem not_hasLiteralExpansionBound {P : Finset X} (hP : P.Nonempty) (c : ℝ) :
    ¬ HasLiteralExpansionBound P c := by
  rintro ⟨hc, hbound⟩
  obtain ⟨p, hp⟩ := hP
  let r : ℝ := Metric.diam (P : Set X) + 1
  have hr : 0 < r := by
    have hd : 0 ≤ Metric.diam (P : Set X) := Metric.diam_nonneg
    linarith
  have hBallR : ballIn P p r = P := by
    ext x
    simp only [mem_ballIn_iff, and_iff_left_iff_imp]
    intro hx
    have hd : dist p x ≤ Metric.diam (P : Set X) :=
      Metric.dist_le_diam_of_mem P.finite_toSet.isBounded hp hx
    linarith
  have hBall2R : ballIn P p (2 * r) = P := by
    ext x
    simp only [mem_ballIn_iff, and_iff_left_iff_imp]
    intro hx
    have hd : dist p x ≤ Metric.diam (P : Set X) :=
      Metric.dist_le_diam_of_mem P.finite_toSet.isBounded hp hx
    linarith
  have hineq := hbound p hp r hr
  rw [hBallR, hBall2R] at hineq
  have hcardPos : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos ⟨p, hp⟩
  nlinarith

/-- The standard Karger–Ruhl (2002) expansion bound for a finite point set `P` (repairing the
reversed inequality sign at `main.tex:184`): `2 ≤ c` and `|B(p, 2r)| ≤ c · |B(p, r)|` for all
`p ∈ P` and `r > 0`. -/
def HasExpansionBound (P : Finset X) (c : ℝ) : Prop :=
  2 ≤ c ∧ ∀ p ∈ P, ∀ r : ℝ, 0 < r → ((ballIn P p (2 * r)).card : ℝ) ≤ c * (ballIn P p r).card

/-- Every finite point set satisfies `HasExpansionBound P (max 2 P.card)`. -/
theorem hasExpansionBound_max_two_card (P : Finset X) :
    HasExpansionBound P (max 2 (P.card : ℝ)) := by
  refine ⟨le_max_left _ _, fun p hp r hr ↦ ?_⟩
  have hpMem : p ∈ ballIn P p r := self_mem_ballIn hp hr.le
  have hcard1 : (1 : ℝ) ≤ (ballIn P p r).card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨p, hpMem⟩
  have hcard2 : ((ballIn P p (2 * r)).card : ℝ) ≤ P.card := by
    exact_mod_cast Finset.card_le_card (ballIn_subset P p (2 * r))
  have hmax : (P.card : ℝ) ≤ max 2 (P.card : ℝ) := le_max_right _ _
  have hmax0 : (0 : ℝ) ≤ max 2 (P.card : ℝ) := by positivity
  calc
    ((ballIn P p (2 * r)).card : ℝ) ≤ P.card := hcard2
    _ ≤ max 2 (P.card : ℝ) := hmax
    _ = max 2 (P.card : ℝ) * 1 := (mul_one _).symm
    _ ≤ max 2 (P.card : ℝ) * (ballIn P p r).card :=
      mul_le_mul_of_nonneg_left hcard1 hmax0

/-- The expansion constant of a finite point set `P`: the smallest `c ≥ 2` satisfying the
Karger–Ruhl doubling bound `|B(p, 2r)| ≤ c · |B(p, r)|` (`main.tex:183-185`, repaired). -/
noncomputable def expansionConstant (P : Finset X) : ℝ :=
  sInf {c : ℝ | HasExpansionBound P c}

/-- `expansionConstant P` itself satisfies `HasExpansionBound`. -/
theorem hasExpansionBound_expansionConstant (P : Finset X) :
    HasExpansionBound P (expansionConstant P) := by
  have hne : {c : ℝ | HasExpansionBound P c}.Nonempty :=
    ⟨max 2 (P.card : ℝ), hasExpansionBound_max_two_card P⟩
  refine ⟨le_csInf hne fun c hc ↦ hc.1, fun p hp r hr ↦ ?_⟩
  have hcardPos : (0 : ℝ) < (ballIn P p r).card := by
    exact_mod_cast Finset.Nonempty.card_pos ⟨p, self_mem_ballIn hp hr.le⟩
  have hdiv : ((ballIn P p (2 * r)).card : ℝ) / (ballIn P p r).card ≤ expansionConstant P :=
    le_csInf hne fun c hc ↦ (div_le_iff₀ hcardPos).2 (hc.2 p hp r hr)
  exact (div_le_iff₀ hcardPos).1 hdiv

/-- `expansionConstant P` is the smallest valid expansion bound `c ≥ 2`. -/
theorem expansionConstant_le {P : Finset X} {c : ℝ} (hc : HasExpansionBound P c) :
    expansionConstant P ≤ c :=
  csInf_le ⟨2, fun _ hx ↦ hx.1⟩ hc

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- Minimum pairwise distance between distinct points of `P` (defaulting to `0` if `P.card < 2`),
used in the denominator of the spread `Δ(P)` (`main.tex:176`). -/
noncomputable def minPairwiseDist (P : Finset X) : ℝ :=
  if h : P.offDiag.Nonempty then P.offDiag.inf' h (fun pq ↦ dist pq.1 pq.2) else 0

omit [MetricSpace X] in
private lemma offDiag_nonempty_of_two_le_card {P : Finset X} (hP : 2 ≤ P.card) :
    P.offDiag.Nonempty := by
  have h1 : 1 < P.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩

/-- For `2 ≤ P.card`, `minPairwiseDist P` is strictly positive. -/
theorem minPairwiseDist_pos {P : Finset X} (hP : 2 ≤ P.card) :
    0 < minPairwiseDist P := by
  have hne := offDiag_nonempty_of_two_le_card hP
  simp only [minPairwiseDist, hne, ↓reduceDIte, Finset.lt_inf'_iff]
  intro pq hpq
  exact dist_pos.mpr (Finset.mem_offDiag.mp hpq).2.2

/-- Every distinct pair `(p, q)` in `P` satisfies `minPairwiseDist P ≤ dist p q`. -/
theorem minPairwiseDist_le_dist {P : Finset X} {p q : X} (hp : p ∈ P) (hq : q ∈ P)
    (hpq : p ≠ q) : minPairwiseDist P ≤ dist p q := by
  have hmem : (p, q) ∈ P.offDiag := Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩
  have hne : P.offDiag.Nonempty := ⟨(p, q), hmem⟩
  simp only [minPairwiseDist, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun uv : X × X ↦ dist uv.1 uv.2) hmem

/-- `minPairwiseDist P ≤ Metric.diam (P : Set X)` whenever `2 ≤ P.card`. -/
theorem minPairwiseDist_le_diam {P : Finset X} (hP : 2 ≤ P.card) :
    minPairwiseDist P ≤ Metric.diam (P : Set X) := by
  have h1 : 1 < P.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  exact (minPairwiseDist_le_dist ha hb hab).trans
    (Metric.dist_le_diam_of_mem P.finite_toSet.isBounded ha hb)

/-- Minimum pairwise distance defaults to `0` when `P` has at most one point. -/
theorem minPairwiseDist_eq_zero_of_card_le_one {P : Finset X} (hP : P.card ≤ 1) :
    minPairwiseDist P = 0 := by
  have hempty : ¬ P.offDiag.Nonempty := by
    rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
    have h1 : 1 < P.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hne⟩
    omega
  simp only [minPairwiseDist, hempty, ↓reduceDIte]

/-- The spread (aspect ratio) `Δ(P)` of a finite metric space `P`: the ratio of the largest to the
smallest pairwise distance in `P` (`main.tex:176`). -/
noncomputable def spread (P : Finset X) : ℝ :=
  Metric.diam (P : Set X) / minPairwiseDist P

/-- The spread defaults to `0` when `P` has at most one point (no distinct pairs exist). -/
theorem spread_eq_zero_of_card_le_one {P : Finset X} (hP : P.card ≤ 1) :
    spread P = 0 := by
  simp [spread, minPairwiseDist_eq_zero_of_card_le_one hP]

/-- The spread of any finite metric space with at least two points satisfies `1 ≤ Δ(P)`. -/
theorem one_le_spread {P : Finset X} (hP : 2 ≤ P.card) : 1 ≤ spread P := by
  unfold spread
  rw [one_le_div (minPairwiseDist_pos hP)]
  exact minPairwiseDist_le_diam hP

/-- If all sites `c : Fin m → X` lie in `P` and are distinct, then every site belongs to its own
canonical lexicographic Voronoi cell. -/
theorem center_mem_voronoiCell {P : Finset X} {m : ℕ} {c : Fin m → X}
    (hcP : ∀ i, c i ∈ P) (hcInj : Function.Injective c) (i : Fin m) :
    c i ∈ voronoiCell P c i := by
  refine mem_voronoiCell_iff.mpr ⟨hcP i, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · simp [dist_self, dist_nonneg]
  · rw [dist_self]
    exact dist_pos.mpr fun h ↦ (ne_of_lt hj).symm (hcInj h)

end Metric

attribute [nolint defsWithUnderscore]
  epsilonEdgeSet epsilonGraph pointSetDist ballIn ballUnion coverageRadius IsRNet
  minPairwiseDist spread voronoiCell voronoiCellRadius HasExpansionBound
  expansionConstant HasLiteralExpansionBound

end Papers.arxiv_2510_14147
