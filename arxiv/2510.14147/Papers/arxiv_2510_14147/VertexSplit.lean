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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2510_14147.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum

/-!
# Vertex Splitting (Alg. 1), Batch Tree Construction (Alg. 2), and Stack Query (Alg. 3)

Formalization of vertex triples (`main.tex:210-217`), greedy farthest-first vertex splitting
(Algorithm 1, `alg:vertex_split`, `main.tex:219-288`), recursive batch cover-tree construction
(Algorithm 2, `alg:tree_construct`, `main.tex:290-321`), and stack-based radius-pruned fixed-radius
range queries (Algorithm 3, `alg:query`, `main.tex:323-345`) from `arXiv:2510.14147`, under
standard Lean axioms.

## Main definitions

- `VertexTriple`, `VertexTriple.ball`: vertex triple `(H, root, radius)` and associated ball.
- `splitVertexCenters`, `splitVertexChildCell`, `splitVertexChildTriple`: Algorithm 1
  (`alg:vertex_split`) parameterized by a positive stopping threshold `τ > 0`.
- `RadiusTree`, `RadiusTree.IsValid`, `buildRadiusTree`: radius-annotated cover trees constructed
  recursively via Algorithm 2 (`alg:tree_construct`) with leaf-size parameter `ζ ≥ 1`.
- `stackQueryLoop`, `stackQuery`: explicit stack-based DFS range query (Algorithm 3, `alg:query`).

## Main results

- `splitVertexCenters_covering`, `splitVertexCenters_separating`, `splitVertex_voronoiPartition`,
  `splitVertex_child_radius_le`, `splitVertex_child_card_lt`: core invariants of Algorithm 1.
- `splitVertex_halfRadius_spec`, `splitVertex_level_spec`,
  `counterexample_splitVertex_level_vs_halfRadius`,
  `counterexample_splitVertex_farthestChild_ne_root`: exact postconditions at `τ = r / 2` and
  `τ = 2^(l - 1)` together with concrete witnesses for the threshold and child-center notation
  discrepancies in Algorithms 1 and 2.
- `buildRadiusTree_isValid`: unconditional validity of Algorithm 2 on any nonempty finite set.
- `stackQuery_eq_ballIn`, `stackQuery_buildRadiusTree_eq_ballIn`: exact soundness and completeness
  of Algorithm 3 and the combined construction-plus-query pipeline.
-/

public section

namespace Papers.arxiv_2510_14147

/-! ### Vertex Triples and Algorithm 1 (`alg:vertex_split`, `main.tex:210-288`) -/

section VertexSplitting

/-- A vertex triple `(H, root, radius)` (`main.tex:210-217`) associating a nonempty descendant set
`H`, its root `root ∈ H`, and its radius `r = max_{q ∈ H} d(root, q)`. -/
@[ext]
structure VertexTriple (X : Type*) [MetricSpace X] where
  /-- Subset of points `H` associated with the vertex. -/
  points : Finset X
  /-- Root point `p ∈ H`. -/
  root : X
  /-- Radius `r = max_{q ∈ H} d(p, q)`. -/
  radius : ℝ
  /-- Membership of the root in `H`. -/
  root_mem : root ∈ points
  /-- Radius equals the maximum distance from `root` to `points`. -/
  radius_eq : radius = voronoiCellRadius points root

variable {X : Type*} [MetricSpace X]

/-- The ball `B(H) = B(p, r)` in `P` associated with a vertex triple `(H, p, r)`
(`main.tex:216`). -/
noncomputable def VertexTriple.ball (P : Finset X) (vt : VertexTriple X) : Finset X :=
  ballIn P vt.root vt.radius

/-- Every point `q ∈ vt.points` satisfies `d(vt.root, q) ≤ vt.radius`. -/
theorem VertexTriple.dist_le_radius (vt : VertexTriple X) {q : X} (hq : q ∈ vt.points) :
    dist vt.root q ≤ vt.radius := by
  rw [vt.radius_eq, dist_comm]
  exact dist_le_voronoiCellRadius hq

/-- If `vt.points ⊆ P`, then `vt.points ⊆ vt.ball P`. -/
theorem VertexTriple.points_subset_ball {P : Finset X} (vt : VertexTriple X)
    (hsub : vt.points ⊆ P) : vt.points ⊆ vt.ball P := fun _ hq ↦
  mem_ballIn_iff.mpr ⟨hsub hq, vt.dist_le_radius hq⟩

private noncomputable def farthestPoint (H : Finset X) (hH : H.Nonempty) (cs : Finset X) : X :=
  (Finset.exists_mem_eq_sup' hH (fun p ↦ pointSetDist p cs)).choose

private lemma farthestPoint_mem (H : Finset X) (hH : H.Nonempty) (cs : Finset X) :
    farthestPoint H hH cs ∈ H :=
  (Finset.exists_mem_eq_sup' hH (fun p ↦ pointSetDist p cs)).choose_spec.1

private lemma pointSetDist_farthestPoint (H : Finset X) (hH : H.Nonempty) (cs : Finset X) :
    pointSetDist (farthestPoint H hH cs) cs = coverageRadius H cs := by
  have hspec := (Finset.exists_mem_eq_sup' hH (fun p ↦ pointSetDist p cs)).choose_spec.2
  rw [coverageRadius_eq_sup' hH cs]
  exact hspec.symm

/-- Inner loop of Algorithm 1 (`alg:vertex_split`, `main.tex:260-275`): given `H`, current centers
`cs`, and stopping threshold `τ > 0`, repeatedly appends the farthest point `π_{m+1} ∈ H` from
`cs` until `max_{p ∈ H} d(p, cs) ≤ τ`. -/
private noncomputable def splitVertexLoop [DecidableEq X] (H : Finset X) (hH : H.Nonempty)
    (τ : ℝ) (hτ : 0 < τ) (cs : List X) : List X :=
  if _hgt : τ < coverageRadius H cs.toFinset then
    splitVertexLoop H hH τ hτ (cs ++ [farthestPoint H hH cs.toFinset])
  else
    cs
termination_by (H \ cs.toFinset).card
decreasing_by
  have hpH : farthestPoint H hH cs.toFinset ∈ H := farthestPoint_mem H hH cs.toFinset
  have hpDist : τ < pointSetDist (farthestPoint H hH cs.toFinset) cs.toFinset := by
    rwa [pointSetDist_farthestPoint]
  have hpNotMem : farthestPoint H hH cs.toFinset ∉ cs.toFinset := fun hmem ↦ by
    have hz := pointSetDist_eq_zero_of_mem hmem
    linarith
  have hsub : H \ (cs ++ [farthestPoint H hH cs.toFinset]).toFinset ⊂ H \ cs.toFinset := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨farthestPoint H hH cs.toFinset, Finset.mem_sdiff.mpr ⟨hpH, hpNotMem⟩, ?_⟩
      simp
    · intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨hx.1, fun hxc ↦ hx.2 ?_⟩
      simp only [List.toFinset_append, Finset.mem_union]
      exact Or.inl hxc
  exact Finset.card_lt_card hsub

private lemma splitVertexLoop_eq_of_le [DecidableEq X] (H : Finset X) (hH : H.Nonempty)
    (τ : ℝ) (hτ : 0 < τ) (cs : List X) (hle : coverageRadius H cs.toFinset ≤ τ) :
    splitVertexLoop H hH τ hτ cs = cs := by
  rw [splitVertexLoop]
  simp [not_lt_of_ge hle]

private lemma splitVertexLoop_eq_step [DecidableEq X] (H : Finset X) (hH : H.Nonempty)
    (τ : ℝ) (hτ : 0 < τ) (cs : List X) (hgt : τ < coverageRadius H cs.toFinset) :
    splitVertexLoop H hH τ hτ cs =
      splitVertexLoop H hH τ hτ (cs ++ [farthestPoint H hH cs.toFinset]) := by
  rw [splitVertexLoop]
  simp [hgt]

/-- The child centers `π_1, …, π_m` produced by Algorithm 1 (`alg:vertex_split`,
`main.tex:256-276`) starting from root `π_1 ∈ H` with stopping threshold `τ > 0`. -/
noncomputable def splitVertexCenters (H : Finset X) (π₁ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) : List X := by
  classical exact splitVertexLoop H ⟨π₁, hπ₁⟩ τ hτ [π₁]

private theorem splitVertexLoop_spec [DecidableEq X] (H : Finset X) (hH : H.Nonempty)
    (τ : ℝ) (hτ : 0 < τ) :
    ∀ cs : List X,
      (∀ x ∈ cs, x ∈ H) →
      (∀ (i j : ℕ) (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
        τ < dist (cs[i]'hi) (cs[j]'hj)) →
      (∃ tail : List X, splitVertexLoop H hH τ hτ cs = cs ++ tail) ∧
      (∀ x ∈ splitVertexLoop H hH τ hτ cs, x ∈ H) ∧
      (∀ (i j : ℕ) (hi : i < (splitVertexLoop H hH τ hτ cs).length)
          (hj : j < (splitVertexLoop H hH τ hτ cs).length), i ≠ j →
        τ < dist ((splitVertexLoop H hH τ hτ cs)[i]'hi)
          ((splitVertexLoop H hH τ hτ cs)[j]'hj)) ∧
      coverageRadius H (splitVertexLoop H hH τ hτ cs).toFinset ≤ τ := by
  intro cs hcsH hcsSep
  rw [splitVertexLoop]
  split_ifs with hgt
  · let pNext := farthestPoint H hH cs.toFinset
    have hpH : pNext ∈ H := farthestPoint_mem H hH cs.toFinset
    have hpDist : τ < pointSetDist pNext cs.toFinset := by
      rwa [pointSetDist_farthestPoint]
    have hcsH' : ∀ x ∈ cs ++ [pNext], x ∈ H := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hcsH x h1
      · simp only [List.mem_singleton] at h2; rwa [h2]
    have hcsSep' : ∀ (i j : ℕ) (hi : i < (cs ++ [pNext]).length)
        (hj : j < (cs ++ [pNext]).length), i ≠ j →
        τ < dist ((cs ++ [pNext])[i]'hi) ((cs ++ [pNext])[j]'hj) := by
      intro i j hi hj hij
      have hlen : (cs ++ [pNext]).length = cs.length + 1 := by simp
      by_cases hi' : i < cs.length
      · by_cases hj' : j < cs.length
        · rw [List.getElem_append_left hi', List.getElem_append_left hj']
          exact hcsSep i j hi' hj' hij
        · have hjEq : j = cs.length := by omega
          subst hjEq
          rw [List.getElem_append_left hi', List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          rw [dist_comm]
          exact lt_of_lt_of_le hpDist
            (pointSetDist_le_dist (List.mem_toFinset.mpr (List.getElem_mem hi')))
      · have hiEq : i = cs.length := by omega
        subst hiEq
        have hj' : j < cs.length := by omega
        rw [List.getElem_append_right (le_refl _), List.getElem_append_left hj']
        simp only [Nat.sub_self, List.getElem_cons_zero]
        exact lt_of_lt_of_le hpDist
          (pointSetDist_le_dist (List.mem_toFinset.mpr (List.getElem_mem hj')))
    have hpNotMem : pNext ∉ cs.toFinset := fun hmem ↦ by
      have hz := pointSetDist_eq_zero_of_mem hmem
      linarith
    have hcardDec : (H \ (cs ++ [pNext]).toFinset).card < (H \ cs.toFinset).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨pNext, Finset.mem_sdiff.mpr ⟨hpH, hpNotMem⟩, ?_⟩
        simp
      · intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hx.1, fun hxc ↦ hx.2 ?_⟩
        simp only [List.toFinset_append, Finset.mem_union]
        exact Or.inl hxc
    obtain ⟨⟨tail, htail⟩, hmem', hsep', hcov'⟩ :=
      splitVertexLoop_spec H hH τ hτ (cs ++ [pNext]) hcsH' hcsSep'
    refine ⟨⟨pNext :: tail, ?_⟩, hmem', hsep', hcov'⟩
    rw [htail]
    simp [List.append_assoc]
  · refine ⟨⟨[], by simp⟩, hcsH, hcsSep, le_of_not_gt hgt⟩
termination_by cs => (H \ cs.toFinset).card
decreasing_by
  simpa [pNext, List.toFinset_append] using hcardDec

private lemma singleton_sep_vacuous (π₁ : X) (τ : ℝ) :
    ∀ (i j : ℕ) (hi : i < ([π₁] : List X).length) (hj : j < ([π₁] : List X).length),
      i ≠ j → τ < dist (([π₁] : List X)[i]'hi) (([π₁] : List X)[j]'hj) := by
  intro i j hi hj hij
  simp only [List.length_singleton] at hi hj
  omega

/-- `splitVertexCenters` is always nonempty (`m ≥ 1`). -/
theorem splitVertexCenters_nonempty (H : Finset X) (π₁ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) :
    0 < (splitVertexCenters H π₁ hπ₁ τ hτ).length := by
  classical
  unfold splitVertexCenters
  obtain ⟨⟨tail, htail⟩, _, _, _⟩ := splitVertexLoop_spec H ⟨π₁, hπ₁⟩ τ hτ [π₁]
    (by simp [hπ₁]) (singleton_sep_vacuous π₁ τ)
  simp [htail]

/-- Nesting property of `splitVertexCenters`: the first child center is always `π₁`
(`main.tex:228`). -/
theorem splitVertexCenters_head (H : Finset X) (π₁ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) :
    (splitVertexCenters H π₁ hπ₁ τ hτ)[0]'(splitVertexCenters_nonempty H π₁ hπ₁ τ hτ) = π₁ := by
  classical
  unfold splitVertexCenters
  obtain ⟨⟨tail, htail⟩, _, _, _⟩ := splitVertexLoop_spec H ⟨π₁, hπ₁⟩ τ hτ [π₁]
    (by simp [hπ₁]) (singleton_sep_vacuous π₁ τ)
  simp [htail]

/-- If `coverageRadius H {π₁} ≤ τ`, then `splitVertexCenters` terminates immediately with `[π₁]`. -/
theorem splitVertexCenters_eq_singleton_of_le (H : Finset X) (π₁ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) (hle : coverageRadius H {π₁} ≤ τ) :
    splitVertexCenters H π₁ hπ₁ τ hτ = [π₁] := by
  classical
  unfold splitVertexCenters
  apply splitVertexLoop_eq_of_le
  have hset : ([π₁] : List X).toFinset = {π₁} := by ext x; simp
  rwa [hset]

private lemma splitVertexCenters_eq_pair_of_le (H : Finset X) (π₁ π₂ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) (hgt : τ < coverageRadius H {π₁})
    (hfar : ∀ p ∈ H, pointSetDist p ({π₁} : Finset X) = coverageRadius H {π₁} → p = π₂)
    (hle : coverageRadius H (by classical exact ({π₁, π₂} : Finset X)) ≤ τ) :
    splitVertexCenters H π₁ hπ₁ τ hτ = [π₁, π₂] := by
  classical
  unfold splitVertexCenters
  have hset1 : ([π₁] : List X).toFinset = {π₁} := by ext x; simp
  have hfp : farthestPoint H ⟨π₁, hπ₁⟩ ({π₁} : Finset X) = π₂ :=
    hfar _ (farthestPoint_mem H ⟨π₁, hπ₁⟩ _) (pointSetDist_farthestPoint H ⟨π₁, hπ₁⟩ _)
  refine (splitVertexLoop_eq_step H ⟨π₁, hπ₁⟩ τ hτ [π₁] (by rwa [hset1])).trans ?_
  rw [hset1, hfp]
  apply splitVertexLoop_eq_of_le
  have hset2 : ([π₁] ++ [π₂] : List X).toFinset = ({π₁, π₂} : Finset X) := by ext x; simp
  rw [hset2]
  exact hle

/-- Every child center chosen by `splitVertexCenters` belongs to `H`. -/
theorem splitVertexCenters_mem (H : Finset X) (π₁ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) (i : Fin (splitVertexCenters H π₁ hπ₁ τ hτ).length) :
    (splitVertexCenters H π₁ hπ₁ τ hτ)[i] ∈ H := by
  classical
  have hmem := (splitVertexLoop_spec H ⟨π₁, hπ₁⟩ τ hτ [π₁]
    (by simp [hπ₁]) (singleton_sep_vacuous π₁ τ)).2.1
  exact hmem _ (List.getElem_mem i.isLt)

/-- Separating invariant of Algorithm 1: distinct child centers satisfy `d(π_i, π_j) > τ`. -/
theorem splitVertexCenters_separating (H : Finset X) (π₁ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) {i j : Fin (splitVertexCenters H π₁ hπ₁ τ hτ).length} (hij : i ≠ j) :
    τ < dist (splitVertexCenters H π₁ hπ₁ τ hτ)[i] (splitVertexCenters H π₁ hπ₁ τ hτ)[j] := by
  classical
  have hsep := (splitVertexLoop_spec H ⟨π₁, hπ₁⟩ τ hτ [π₁]
    (by simp [hπ₁]) (singleton_sep_vacuous π₁ τ)).2.2.1
  exact hsep i.val j.val i.isLt j.isLt (fun h ↦ hij (Fin.ext h))

/-- Distinct indices in `splitVertexCenters` map to distinct points. -/
theorem splitVertexCenters_injective (H : Finset X) (π₁ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) :
    Function.Injective (fun i : Fin (splitVertexCenters H π₁ hπ₁ τ hτ).length ↦
      (splitVertexCenters H π₁ hπ₁ τ hτ)[i]) := by
  intro i j heq
  dsimp only at heq
  by_contra hij
  have hsep := splitVertexCenters_separating H π₁ hπ₁ τ hτ hij
  rw [heq, dist_self] at hsep
  linarith

/-- Covering invariant of Algorithm 1: `H ⊆ ⋃_{i=1}^m B(π_i, τ)`. -/
theorem splitVertexCenters_covering (H : Finset X) (π₁ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) :
    H ⊆ ballUnion H (by classical exact (splitVertexCenters H π₁ hπ₁ τ hτ).toFinset) τ := by
  classical
  obtain ⟨⟨tail, htail⟩, _, _, hcov⟩ := splitVertexLoop_spec H ⟨π₁, hπ₁⟩ τ hτ [π₁]
    (by simp [hπ₁]) (singleton_sep_vacuous π₁ τ)
  have hne : (splitVertexCenters H π₁ hπ₁ τ hτ).toFinset.Nonempty := by
    refine ⟨π₁, List.mem_toFinset.mpr ?_⟩
    unfold splitVertexCenters
    simp [htail]
  exact (subset_ballUnion_iff_coverageRadius_le hne hτ.le).2 hcov

/-- Child Voronoi cells `H_1, …, H_m` induced by Algorithm 1 (`main.tex:222, 279`). -/
noncomputable def splitVertexChildCell (H : Finset X) (π₁ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) (i : Fin (splitVertexCenters H π₁ hπ₁ τ hτ).length) : Finset X :=
  voronoiCell H (fun j ↦ (splitVertexCenters H π₁ hπ₁ τ hτ)[j]) i

/-- The child cells produced by Algorithm 1 form a valid Voronoi partition of `H`. -/
theorem splitVertex_voronoiPartition (H : Finset X) (π₁ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) :
    IsVoronoiPartition H (fun j ↦ (splitVertexCenters H π₁ hπ₁ τ hτ)[j])
      (splitVertexChildCell H π₁ hπ₁ τ hτ) :=
  isVoronoiPartition_voronoiCell H (splitVertexCenters_nonempty H π₁ hπ₁ τ hτ) _

/-- Every child center `π_i` belongs to its own child cell `H_i`. -/
theorem splitVertex_center_mem_childCell (H : Finset X) (π₁ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) (i : Fin (splitVertexCenters H π₁ hπ₁ τ hτ).length) :
    (splitVertexCenters H π₁ hπ₁ τ hτ)[i] ∈ splitVertexChildCell H π₁ hπ₁ τ hτ i :=
  center_mem_voronoiCell (splitVertexCenters_mem H π₁ hπ₁ τ hτ)
    (splitVertexCenters_injective H π₁ hπ₁ τ hτ) i

/-- Every child vertex triple `(H_i, π_i, r_i)` produced by Algorithm 1 has radius `r_i ≤ τ`. -/
theorem splitVertex_child_radius_le (H : Finset X) (π₁ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) (i : Fin (splitVertexCenters H π₁ hπ₁ τ hτ).length) :
    voronoiCellRadius (splitVertexChildCell H π₁ hπ₁ τ hτ i)
      (splitVertexCenters H π₁ hπ₁ τ hτ)[i] ≤ τ := by
  classical
  have hne : (splitVertexChildCell H π₁ hπ₁ τ hτ i).Nonempty :=
    ⟨_, splitVertex_center_mem_childCell H π₁ hπ₁ τ hτ i⟩
  rw [voronoiCellRadius_le_iff hne]
  intro p hp
  have hpH : p ∈ H := (mem_voronoiCell_iff.mp hp).1
  obtain ⟨_, c, hcMem, hdc⟩ := mem_ballUnion_iff.mp
    (splitVertexCenters_covering H π₁ hπ₁ τ hτ hpH)
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hcMem)
  have hle := (mem_voronoiCell_iff.mp hp).2.1 ⟨idx, hidx⟩
  exact hle.trans (by simpa [dist_comm] using hdc)

/-- Child vertex triple `(H_i, π_i, r_i)` output by Algorithm 1 (`main.tex:228, 247-248`), centered
at the Voronoi center `π_i = cs[i]` rather than the farthest-point variable `π_1(H_i)` written at
`main.tex:281-283, 307`. -/
noncomputable def splitVertexChildTriple (H : Finset X) (π₁ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) (i : Fin (splitVertexCenters H π₁ hπ₁ τ hτ).length) :
    VertexTriple X where
  points := splitVertexChildCell H π₁ hπ₁ τ hτ i
  root := (splitVertexCenters H π₁ hπ₁ τ hτ)[i]
  radius := voronoiCellRadius (splitVertexChildCell H π₁ hπ₁ τ hτ i)
    (splitVertexCenters H π₁ hπ₁ τ hτ)[i]
  root_mem := splitVertex_center_mem_childCell H π₁ hπ₁ τ hτ i
  radius_eq := rfl

/-- If `τ < voronoiCellRadius H π₁`, then Algorithm 1 selects at least 2 child centers, and
every child cell has strictly smaller cardinality than `H`. -/
theorem splitVertex_child_card_lt (H : Finset X) (π₁ : X) (hπ₁ : π₁ ∈ H)
    (τ : ℝ) (hτ : 0 < τ) (hlt : τ < voronoiCellRadius H π₁)
    (i : Fin (splitVertexCenters H π₁ hπ₁ τ hτ).length) :
    (splitVertexChildCell H π₁ hπ₁ τ hτ i).card < H.card := by
  classical
  have h2 : 2 ≤ (splitVertexCenters H π₁ hπ₁ τ hτ).length := by
    by_contra hlt2
    have hlen1 : (splitVertexCenters H π₁ hπ₁ τ hτ).length = 1 := by
      have hpos := splitVertexCenters_nonempty H π₁ hπ₁ τ hτ
      omega
    have hlistEq : splitVertexCenters H π₁ hπ₁ τ hτ = [π₁] := by
      have hhd := splitVertexCenters_head H π₁ hπ₁ τ hτ
      cases hcs : splitVertexCenters H π₁ hπ₁ τ hτ with
      | nil => simp [hcs] at hlen1
      | cons a t =>
        have htlen : t.length = 0 := by
          simp only [hcs, List.length_cons] at hlen1
          omega
        have ht : t = [] := List.eq_nil_of_length_eq_zero htlen
        subst ht
        simp only [hcs, List.getElem_cons_zero] at hhd
        rw [hhd]
    obtain ⟨p, hpH, hpDist⟩ := exists_mem_dist_eq_voronoiCellRadius ⟨π₁, hπ₁⟩ π₁
    obtain ⟨_, c, hcMem, hdc⟩ := mem_ballUnion_iff.mp
      (splitVertexCenters_covering H π₁ hπ₁ τ hτ hpH)
    rw [hlistEq] at hcMem
    have hceq : c = π₁ := by simpa using hcMem
    subst hceq
    rw [dist_comm] at hdc
    linarith
  let j : Fin (splitVertexCenters H π₁ hπ₁ τ hτ).length :=
    if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    intro heq
    by_cases h0 : i.val = 0
    · simp only [j, h0, ↓reduceIte] at heq
      have : i.val = 1 := congrArg Fin.val heq
      omega
    · simp only [j, h0, ↓reduceIte] at heq
      exact h0 (congrArg Fin.val heq)
  have hPart := splitVertex_voronoiPartition H π₁ hπ₁ τ hτ
  have hjMem : (splitVertexCenters H π₁ hπ₁ τ hτ)[j] ∈ splitVertexChildCell H π₁ hπ₁ τ hτ j :=
    splitVertex_center_mem_childCell H π₁ hπ₁ τ hτ j
  have hjNotI : (splitVertexCenters H π₁ hπ₁ τ hτ)[j] ∉ splitVertexChildCell H π₁ hπ₁ τ hτ i :=
    Finset.disjoint_right.mp (hPart.disjoint hij) hjMem
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (hPart.subset i)]
  exact ⟨(splitVertexCenters H π₁ hπ₁ τ hτ)[j], splitVertexCenters_mem H π₁ hπ₁ τ hτ j, hjNotI⟩

/-- Exact `Ensure` postconditions of Algorithm 1 (`main.tex:225-226, 253-254`) when invoked with
threshold `τ = r / 2` on a non-degenerate vertex triple (`r > 0`). -/
theorem splitVertex_halfRadius_spec (vt : VertexTriple X) (hr : 0 < vt.radius) :
    let hτ : 0 < vt.radius / 2 := half_pos hr
    let cs := splitVertexCenters vt.points vt.root vt.root_mem (vt.radius / 2) hτ
    (vt.points ⊆ ballUnion vt.points (by classical exact cs.toFinset) (vt.radius / 2)) ∧
    (∀ i j : Fin cs.length, i ≠ j → vt.radius / 2 < dist cs[i] cs[j]) ∧
    IsVoronoiPartition vt.points (fun j ↦ cs[j])
      (splitVertexChildCell vt.points vt.root vt.root_mem (vt.radius / 2) hτ) ∧
    (∀ i : Fin cs.length,
      (splitVertexChildTriple vt.points vt.root vt.root_mem (vt.radius / 2) hτ i).radius ≤
        vt.radius / 2) :=
  ⟨splitVertexCenters_covering _ _ _ _ _,
    fun _ _ hij ↦ splitVertexCenters_separating _ _ _ _ _ hij,
    splitVertex_voronoiPartition _ _ _ _ _,
    fun i ↦ splitVertex_child_radius_le _ _ _ _ _ i⟩

/-- Cover-tree level invariants of Algorithm 1 when invoked with stopping threshold
`τ = 2^(l - 1)` (`main.tex:275`) on a vertex triple satisfying `vt.radius ≤ 2^l`. -/
theorem splitVertex_level_spec (vt : VertexTriple X) (l : ℤ) (hrl : vt.radius ≤ (2 : ℝ) ^ l) :
    let τ : ℝ := (2 : ℝ) ^ (l - 1)
    let hτ : 0 < τ := zpow_pos (by norm_num) _
    let cs := splitVertexCenters vt.points vt.root vt.root_mem τ hτ
    (cs[0]'(splitVertexCenters_nonempty _ _ _ _ _) = vt.root) ∧
    (∀ i : Fin cs.length, dist vt.root cs[i] ≤ (2 : ℝ) ^ l) ∧
    (∀ i j : Fin cs.length, i ≠ j → (2 : ℝ) ^ (l - 1) < dist cs[i] cs[j]) ∧
    (∀ i : Fin cs.length,
      (splitVertexChildTriple vt.points vt.root vt.root_mem τ hτ i).radius ≤
        (2 : ℝ) ^ (l - 1)) :=
  ⟨splitVertexCenters_head _ _ _ _ _,
    fun i ↦ (vt.dist_le_radius (splitVertexCenters_mem _ _ _ _ _ i)).trans hrl,
    fun _ _ hij ↦ splitVertexCenters_separating _ _ _ _ _ hij,
    fun i ↦ splitVertex_child_radius_le _ _ _ _ _ i⟩

/-- Concrete witness of the threshold discrepancy between Algorithm 1's `Ensure` block
(`main.tex:253`, covering at `r / 2`) and its loop termination condition (`main.tex:275`,
`D[π_{m+1}] ≤ 2^(l - 1)`): on `H = {0, 3/2} ⊂ ℝ` at level `l = 2` (`r = 3/2 ≤ 2^2`,
`2^(l-1) = 2`), stopping at `2^(l-1)` returns `[0]`, which fails to cover `H` at radius
`r / 2 = 3/4`. -/
theorem counterexample_splitVertex_level_vs_halfRadius :
    ∃ (vt : VertexTriple ℝ) (l : ℤ),
      vt.radius ≤ (2 : ℝ) ^ l ∧
      ¬ (vt.points ⊆ ballUnion vt.points
        (by
          classical
          exact (splitVertexCenters vt.points vt.root vt.root_mem ((2 : ℝ) ^ (l - 1))
            (zpow_pos (by norm_num) _)).toFinset)
        (vt.radius / 2)) := by
  classical
  let H : Finset ℝ := {0, (3 / 2 : ℝ)}
  have h0H : (0 : ℝ) ∈ H := by simp [H]
  have hrad : voronoiCellRadius H 0 = (3 / 2 : ℝ) := by
    have hne : H.Nonempty := ⟨0, h0H⟩
    apply le_antisymm
    · rw [voronoiCellRadius_le_iff hne]
      intro p hp
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> norm_num [Real.dist_eq]
    · have h32 : (3 / 2 : ℝ) ∈ H := by simp [H]
      have hle : dist (3 / 2 : ℝ) 0 ≤ voronoiCellRadius H 0 := dist_le_voronoiCellRadius h32
      have hd : dist (3 / 2 : ℝ) 0 = 3 / 2 := by norm_num [Real.dist_eq]
      linarith
  let vt : VertexTriple ℝ := {
    points := H
    root := 0
    radius := 3 / 2
    root_mem := h0H
    radius_eq := hrad.symm
  }
  refine ⟨vt, 2, by norm_num [vt], ?_⟩
  have hcov : coverageRadius H ({0} : Finset ℝ) ≤ (2 : ℝ) ^ ((2 : ℤ) - 1) := by
    rw [← subset_ballUnion_iff_coverageRadius_le (Finset.singleton_nonempty 0) (by norm_num)]
    intro p hp
    refine mem_ballUnion_iff.mpr ⟨hp, 0, Finset.mem_singleton_self 0, ?_⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num [Real.dist_eq]
  have hcs : splitVertexCenters vt.points vt.root vt.root_mem ((2 : ℝ) ^ ((2 : ℤ) - 1))
      (zpow_pos (by norm_num) _) = [0] :=
    splitVertexCenters_eq_singleton_of_le vt.points vt.root vt.root_mem _ _ hcov
  rw [hcs]
  intro hsub
  have h32 : (3 / 2 : ℝ) ∈ vt.points := by simp [vt, H]
  obtain ⟨_, c, hcMem, hdc⟩ := mem_ballUnion_iff.mp (hsub h32)
  have hceq : c = 0 := by simpa using hcMem
  subst hceq
  norm_num [vt, Real.dist_eq] at hdc

/-- Concrete witness of the child-center notation discrepancy at `main.tex:281-283` and
`main.tex:307`: on `H = {0, 1, 2} ⊂ ℝ` with root `π₁ = 0` and threshold `τ = 1`, Algorithm 1
selects child centers `[0, 2]`, producing first child cell `H₀ = {0, 1}` with radius `r₀ = 1`
around `π₀ = 0`, whose farthest point `π₁(H₀) = argmax_{p ∈ H₀} d(p, 0) = 1` differs from
`π₁ = 0` (breaking cover-tree nesting `main.tex:194, 228` if used as the child vertex). -/
theorem counterexample_splitVertex_farthestChild_ne_root :
    let H : Finset ℝ := {0, 1, 2}
    have h0 : (0 : ℝ) ∈ H := by simp [H]
    let cs := splitVertexCenters H 0 h0 1 (by norm_num)
    let H₀ := splitVertexChildCell H 0 h0 1 (by norm_num)
      ⟨0, splitVertexCenters_nonempty H 0 h0 1 (by norm_num)⟩
    cs = [0, 2] ∧
    H₀ = {0, 1} ∧
    ∀ p ∈ H₀, dist p 0 = voronoiCellRadius H₀ 0 → p ≠ 0 := by
  classical
  intro H h0 cs H₀
  have hcov0 : ¬ coverageRadius H ({0} : Finset ℝ) ≤ 1 := by
    intro hle
    have hsub := (subset_ballUnion_iff_coverageRadius_le
      (Finset.singleton_nonempty 0) (by norm_num)).2 hle
    have h2 : (2 : ℝ) ∈ H := by simp [H]
    obtain ⟨_, c, hcMem, hdc⟩ := mem_ballUnion_iff.mp (hsub h2)
    have hceq : c = 0 := by simpa using hcMem
    subst hceq
    norm_num [Real.dist_eq] at hdc
  have hfar : ∀ p ∈ H, pointSetDist p ({0} : Finset ℝ) = coverageRadius H {0} → p = 2 := by
    intro p hp hdist
    have h2le : (2 : ℝ) ≤ pointSetDist p ({0} : Finset ℝ) := by
      rw [hdist, coverageRadius_eq_sup' ⟨0, h0⟩]
      have h2dist : (2 : ℝ) ≤ pointSetDist (2 : ℝ) ({0} : Finset ℝ) := by
        rw [le_pointSetDist_iff (Finset.singleton_nonempty 0)]
        intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        norm_num [Real.dist_eq]
      exact h2dist.trans (Finset.le_sup' (fun q ↦ pointSetDist q ({0} : Finset ℝ)) (by simp [H]))
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [pointSetDist_eq_zero_of_mem (Finset.mem_singleton_self 0)] at h2le
      norm_num at h2le
    · have hp1 : pointSetDist (1 : ℝ) ({0} : Finset ℝ) ≤ 1 :=
        (pointSetDist_le_dist (Finset.mem_singleton_self 0)).trans (by norm_num [Real.dist_eq])
      linarith
    · rfl
  have hcov02 : coverageRadius H ({0, 2} : Finset ℝ) ≤ 1 := by
    rw [← subset_ballUnion_iff_coverageRadius_le ⟨0, by simp⟩ (by norm_num)]
    intro p hp
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact mem_ballUnion_iff.mpr ⟨by simp [H], 0, by simp, by norm_num [Real.dist_eq]⟩
    · exact mem_ballUnion_iff.mpr ⟨by simp [H], 0, by simp, by norm_num [Real.dist_eq]⟩
    · exact mem_ballUnion_iff.mpr ⟨by simp [H], 2, by simp, by norm_num [Real.dist_eq]⟩
  have hcsEq : cs = [0, 2] :=
    splitVertexCenters_eq_pair_of_le H 0 2 h0 1 (by norm_num) (lt_of_not_ge hcov0) hfar hcov02
  have hcs0 : (splitVertexCenters H 0 h0 1 (by norm_num))[0]'(splitVertexCenters_nonempty H 0 h0 1
      (by norm_num)) = 0 :=
    splitVertexCenters_head H 0 h0 1 (by norm_num)
  have hcsLen : (splitVertexCenters H 0 h0 1 (by norm_num)).length = 2 := by
    change cs.length = 2
    rw [hcsEq]
    rfl
  have hcs1 : (splitVertexCenters H 0 h0 1 (by norm_num))[1]'(by omega) = 2 := by
    have hget : cs[1]'(by rw [hcsEq]; decide) = 2 := by simp [hcsEq]
    exact hget
  have hcs_elem : ∀ j : Fin (splitVertexCenters H 0 h0 1 (by norm_num)).length,
      (splitVertexCenters H 0 h0 1 (by norm_num))[j] = 0 ∨
        (splitVertexCenters H 0 h0 1 (by norm_num))[j] = 2 := by
    intro j
    have hjLt : j.val < 2 := by omega
    rcases (by omega : j.val = 0 ∨ j.val = 1) with hj0 | hj1
    · left
      have hjEq : j = ⟨0, splitVertexCenters_nonempty H 0 h0 1 (by norm_num)⟩ := Fin.ext hj0
      rw [hjEq]
      exact hcs0
    · right
      have hjEq : j = ⟨1, by omega⟩ := Fin.ext hj1
      rw [hjEq]
      exact hcs1
  have hH0Eq : H₀ = {0, 1} := by
    ext p
    dsimp only [H₀, splitVertexChildCell]
    rw [mem_voronoiCell_iff]
    simp only [H, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpH, hle, _⟩
      rcases hpH with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have hle1 := hle ⟨1, by rw [hcsLen]; decide⟩
        have hc0 : (splitVertexCenters H 0 h0 1 (by norm_num))[
            (⟨0, splitVertexCenters_nonempty H 0 h0 1 (by norm_num)⟩ :
              Fin (splitVertexCenters H 0 h0 1 (by norm_num)).length)] = 0 := hcs0
        have hc1 : (splitVertexCenters H 0 h0 1 (by norm_num))[
            (⟨1, by rw [hcsLen]; decide⟩ :
              Fin (splitVertexCenters H 0 h0 1 (by norm_num)).length)] = 2 := hcs1
        rw [hc0, hc1] at hle1
        norm_num [Real.dist_eq] at hle1
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, fun j ↦ ?_, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim⟩
        have hc0 : (splitVertexCenters H 0 h0 1 (by norm_num))[
            (⟨0, splitVertexCenters_nonempty H 0 h0 1 (by norm_num)⟩ :
              Fin (splitVertexCenters H 0 h0 1 (by norm_num)).length)] = 0 := hcs0
        rw [hc0]
        rcases hcs_elem j with hj0 | hj2
        · rw [hj0]
        · rw [hj2]; norm_num [Real.dist_eq]
      · refine ⟨Or.inr (Or.inl rfl), fun j ↦ ?_, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim⟩
        have hc0 : (splitVertexCenters H 0 h0 1 (by norm_num))[
            (⟨0, splitVertexCenters_nonempty H 0 h0 1 (by norm_num)⟩ :
              Fin (splitVertexCenters H 0 h0 1 (by norm_num)).length)] = 0 := hcs0
        rw [hc0]
        rcases hcs_elem j with hj0 | hj2
        · rw [hj0]
        · rw [hj2]; norm_num [Real.dist_eq]
  refine ⟨hcsEq, hH0Eq, fun p hpH0 hrad hp0 ↦ ?_⟩
  subst hp0
  have h1H0 : (1 : ℝ) ∈ H₀ := by simp [hH0Eq]
  have h1le : dist (1 : ℝ) 0 ≤ voronoiCellRadius H₀ 0 := dist_le_voronoiCellRadius h1H0
  rw [← hrad] at h1le
  norm_num [Real.dist_eq] at h1le

end VertexSplitting

/-! ### Batch Radius-Tree Construction (Algorithm 2) & Stack Query (Algorithm 3) -/

section RadiusTreeBasic

variable {X : Type*}

/-- A finite radius-annotated cover tree (`main.tex:290-345`), whose leaves store points
`B(p, 0)` and whose internal nodes store a center `c`, covering radius `r`, and child subtrees. -/
inductive RadiusTree (X : Type*) where
  | leaf (pt : X) : RadiusTree X
  | node (center : X) (radius : ℝ) (children : List (RadiusTree X)) : RadiusTree X

/-- Center point associated with the root of a `RadiusTree`. -/
def RadiusTree.center : RadiusTree X → X
  | .leaf pt => pt
  | .node c _ _ => c

/-- Equation lemma for `RadiusTree.center` on a leaf. -/
@[simp]
lemma RadiusTree.center_leaf (pt : X) : (RadiusTree.leaf pt).center = pt := by
  unfold RadiusTree.center; rfl

/-- Equation lemma for `RadiusTree.center` on an internal node. -/
@[simp]
lemma RadiusTree.center_node (c : X) (r : ℝ) (cs : List (RadiusTree X)) :
    (RadiusTree.node c r cs).center = c := by
  unfold RadiusTree.center; rfl

/-- Covering radius associated with the root of a `RadiusTree` (`0` for leaves `B(p, 0)`). -/
def RadiusTree.radius : RadiusTree X → ℝ
  | .leaf _ => 0
  | .node _ r _ => r

/-- Equation lemma for `RadiusTree.radius` on a leaf. -/
@[simp]
lemma RadiusTree.radius_leaf (pt : X) : (RadiusTree.leaf pt).radius = 0 := by
  unfold RadiusTree.radius; rfl

/-- Equation lemma for `RadiusTree.radius` on an internal node. -/
@[simp]
lemma RadiusTree.radius_node (c : X) (r : ℝ) (cs : List (RadiusTree X)) :
    (RadiusTree.node c r cs).radius = r := by
  unfold RadiusTree.radius; rfl

/-- Direct children of the root of a `RadiusTree`. -/
def RadiusTree.children : RadiusTree X → List (RadiusTree X)
  | .leaf _ => []
  | .node _ _ cs => cs

/-- Equation lemma for `RadiusTree.children` on a leaf. -/
@[simp]
lemma RadiusTree.children_leaf (pt : X) : (RadiusTree.leaf pt).children = [] := by
  unfold RadiusTree.children; rfl

/-- Equation lemma for `RadiusTree.children` on an internal node. -/
@[simp]
lemma RadiusTree.children_node (c : X) (r : ℝ) (cs : List (RadiusTree X)) :
    (RadiusTree.node c r cs).children = cs := by
  unfold RadiusTree.children; rfl

/-- Number of nodes in a `RadiusTree` (used as a termination measure for Algorithm 3). -/
def RadiusTree.size : RadiusTree X → ℕ
  | .leaf _ => 1
  | .node _ _ cs => 1 + (cs.map RadiusTree.size).sum

/-- Equation lemma for `RadiusTree.size` on a leaf. -/
@[simp]
lemma RadiusTree.size_leaf (pt : X) : (RadiusTree.leaf pt).size = 1 := by
  rw [RadiusTree.size]

/-- Equation lemma for `RadiusTree.size` on an internal node. -/
@[simp]
lemma RadiusTree.size_node (c : X) (r : ℝ) (cs : List (RadiusTree X)) :
    (RadiusTree.node c r cs).size = 1 + (cs.map RadiusTree.size).sum := by
  rw [RadiusTree.size]

/-- `RadiusTree.size` is always at least `1`. -/
theorem RadiusTree.size_pos : ∀ t : RadiusTree X, 0 < t.size
  | .leaf pt => by rw [size_leaf]; exact Nat.zero_lt_one
  | .node c r cs => by rw [size_node]; omega

/-- Finite set of points stored at the leaves of a `RadiusTree`. -/
noncomputable def RadiusTree.leaves : RadiusTree X → Finset X
  | .leaf pt => {pt}
  | .node _ _ cs => by
    classical exact cs.foldr (fun t acc ↦ t.leaves ∪ acc) ∅

/-- Equation lemma for `RadiusTree.leaves` on a leaf. -/
@[simp]
lemma RadiusTree.leaves_leaf (pt : X) : (RadiusTree.leaf pt).leaves = {pt} := by
  rw [RadiusTree.leaves]

/-- Membership in `RadiusTree.leaves` of an internal node reduces to membership in a child's
leaves. -/
theorem RadiusTree.mem_leaves_node_iff {c : X} {r : ℝ} {cs : List (RadiusTree X)} {x : X} :
    x ∈ (RadiusTree.node c r cs).leaves ↔ ∃ u ∈ cs, x ∈ u.leaves := by
  classical
  rw [RadiusTree.leaves]
  induction cs with
  | nil => simp
  | cons u rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

end RadiusTreeBasic

section RadiusTreeAlgorithms

variable {X : Type*} [MetricSpace X]

/-- Radius-bounding invariant on a `RadiusTree`: every internal node's radius upper-bounds the
distance from its center to all its descendant leaves (`main.tex:233`). -/
def RadiusTree.IsRadiusBounded : RadiusTree X → Prop
  | .leaf _ => True
  | .node c r cs => (∀ x ∈ (RadiusTree.node c r cs).leaves, dist c x ≤ r) ∧
      ∀ u ∈ cs, u.IsRadiusBounded

/-- A leaf is always radius-bounded. -/
lemma RadiusTree.isRadiusBounded_leaf (pt : X) : (RadiusTree.leaf pt).IsRadiusBounded := by
  rw [RadiusTree.IsRadiusBounded]
  trivial

/-- Characterization of `IsRadiusBounded` on an internal node. -/
lemma RadiusTree.isRadiusBounded_node_iff {c : X} {r : ℝ} {cs : List (RadiusTree X)} :
    (RadiusTree.node c r cs).IsRadiusBounded ↔
      (∀ x ∈ (RadiusTree.node c r cs).leaves, dist c x ≤ r) ∧
        ∀ u ∈ cs, u.IsRadiusBounded := by
  rw [RadiusTree.IsRadiusBounded]

/-- Full validity predicate for a `RadiusTree` indexing a finite point set `P`: its leaf set is
`P` and every subtree satisfies `IsRadiusBounded`. -/
def RadiusTree.IsValid (t : RadiusTree X) (P : Finset X) : Prop :=
  t.leaves = P ∧ t.IsRadiusBounded

/-- Every leaf `x ∈ t.leaves` of a radius-bounded tree satisfies `d(t.center, x) ≤ t.radius`. -/
theorem RadiusTree.dist_center_le_radius_of_mem_leaves {t : RadiusTree X}
    (ht : t.IsRadiusBounded) {x : X} (hx : x ∈ t.leaves) :
    dist t.center x ≤ t.radius := by
  cases t with
  | leaf pt =>
    rw [leaves_leaf, Finset.mem_singleton] at hx
    subst hx
    simp [dist_self]
  | node c r cs =>
    exact (isRadiusBounded_node_iff.mp ht).1 x hx

/-- Batch cover-tree construction (Algorithm 2, `alg:tree_construct`, `main.tex:290-321`):
recursively splits vertex triples with `|H| > ζ` using `splitVertex` at threshold `r / 2`, and
terminates with leaves `B(p, 0)` once `|H| ≤ ζ`. -/
noncomputable def buildRadiusTree (H : Finset X) (root : X) (hroot : root ∈ H)
    (ζ : ℕ) (hζ : 1 ≤ ζ) : RadiusTree X :=
  if _hle : H.card ≤ ζ then
    if H.card ≤ 1 then
      .leaf root
    else
      .node root (voronoiCellRadius H root) (H.toList.map RadiusTree.leaf)
  else
    if hr : 0 < voronoiCellRadius H root then
      let r := voronoiCellRadius H root
      let hτ : 0 < r / 2 := half_pos hr
      let cs := splitVertexCenters H root hroot (r / 2) hτ
      let childTrees : List (RadiusTree X) :=
        (List.finRange cs.length).map fun i ↦
          let Hi := splitVertexChildCell H root hroot (r / 2) hτ i
          have _hcard : Hi.card < H.card :=
            splitVertex_child_card_lt H root hroot (r / 2) hτ (half_lt_self hr) i
          buildRadiusTree Hi cs[i] (splitVertex_center_mem_childCell H root hroot (r / 2) hτ i)
            ζ hζ
      .node root r childTrees
    else
      .leaf root
termination_by H.card

private lemma eq_singleton_of_voronoiCellRadius_le_zero {H : Finset X} {root : X}
    (hroot : root ∈ H) (hr : ¬ 0 < voronoiCellRadius H root) : H = {root} := by
  have hr0 : voronoiCellRadius H root ≤ 0 := le_of_not_gt hr
  ext x
  simp only [Finset.mem_singleton]
  constructor
  · intro hx
    exact dist_le_zero.mp ((dist_le_voronoiCellRadius hx).trans hr0)
  · rintro rfl
    exact hroot

/-- Soundness and completeness of Algorithm 2 (`buildRadiusTree`): for every nonempty finite
metric point set `H`, root `root ∈ H`, and leaf-size parameter `ζ ≥ 1`, `buildRadiusTree`
produces a valid `RadiusTree` whose leaves are exactly `H` and whose node radii upper-bound all
descendant leaf distances. -/
theorem buildRadiusTree_isValid (H : Finset X) (root : X) (hroot : root ∈ H)
    (ζ : ℕ) (hζ : 1 ≤ ζ) :
    (buildRadiusTree H root hroot ζ hζ).IsValid H := by
  rw [buildRadiusTree]
  split_ifs with hle hle1 hr
  · have hH : H = {root} := by
      have hcard1 : H.card = 1 := le_antisymm hle1 (Finset.one_le_card.mpr ⟨root, hroot⟩)
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
      simp only [Finset.mem_singleton] at hroot
      rw [hroot]
    refine ⟨?_, RadiusTree.isRadiusBounded_leaf root⟩
    rw [RadiusTree.leaves_leaf, hH]
  · have hleaves : (RadiusTree.node root (voronoiCellRadius H root)
        (H.toList.map RadiusTree.leaf)).leaves = H := by
      ext x
      rw [RadiusTree.mem_leaves_node_iff]
      simp only [List.mem_map, exists_exists_and_eq_and, RadiusTree.leaves_leaf,
        Finset.mem_singleton, Finset.mem_toList]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    refine ⟨hleaves, RadiusTree.isRadiusBounded_node_iff.mpr ⟨?_, ?_⟩⟩
    · intro x hx
      rw [hleaves] at hx
      rw [dist_comm]
      exact dist_le_voronoiCellRadius hx
    · intro u hu
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hu
      exact RadiusTree.isRadiusBounded_leaf p
  · dsimp only
    let r := voronoiCellRadius H root
    let hτ : 0 < r / 2 := half_pos hr
    let cs := splitVertexCenters H root hroot (r / 2) hτ
    have hPart := splitVertex_voronoiPartition H root hroot (r / 2) hτ
    have hChildValid : ∀ i : Fin cs.length,
        (buildRadiusTree (splitVertexChildCell H root hroot (r / 2) hτ i) cs[i]
          (splitVertex_center_mem_childCell H root hroot (r / 2) hτ i) ζ hζ).IsValid
          (splitVertexChildCell H root hroot (r / 2) hτ i) := fun i ↦ by
      have _hcard : (splitVertexChildCell H root hroot (r / 2) hτ i).card < H.card :=
        splitVertex_child_card_lt H root hroot (r / 2) hτ (half_lt_self hr) i
      exact buildRadiusTree_isValid _ _ _ ζ hζ
    have hleaves : (RadiusTree.node root r ((List.finRange cs.length).map fun i ↦
        buildRadiusTree (splitVertexChildCell H root hroot (r / 2) hτ i) cs[i]
          (splitVertex_center_mem_childCell H root hroot (r / 2) hτ i) ζ hζ)).leaves = H := by
      ext x
      rw [RadiusTree.mem_leaves_node_iff]
      simp only [List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and]
      constructor
      · rintro ⟨i, hi⟩
        rw [(hChildValid i).1] at hi
        exact hPart.subset i hi
      · intro hx
        obtain ⟨i, hi⟩ := hPart.cover x hx
        exact ⟨i, by rwa [(hChildValid i).1]⟩
    refine ⟨hleaves, RadiusTree.isRadiusBounded_node_iff.mpr ⟨?_, ?_⟩⟩
    · intro x hx
      rw [hleaves] at hx
      rw [dist_comm]
      exact dist_le_voronoiCellRadius hx
    · intro u hu
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      exact (hChildValid i).2
  · have hH : H = {root} := eq_singleton_of_voronoiCellRadius_le_zero hroot hr
    refine ⟨?_, RadiusTree.isRadiusBounded_leaf root⟩
    rw [RadiusTree.leaves_leaf, hH]
termination_by H.card

/-- Child pruning filter used in Algorithm 3 (`main.tex:336`): keeps children `v` with
`d(q, v.center) ≤ v.radius + ε`. -/
private noncomputable def pruneChildren (q : X) (ε : ℝ) (cs : List (RadiusTree X)) :
    List (RadiusTree X) := by
  classical exact cs.filter fun v ↦ decide (dist q v.center ≤ v.radius + ε)

private lemma mem_pruneChildren_iff {q : X} {ε : ℝ} {cs : List (RadiusTree X)} {v : RadiusTree X} :
    v ∈ pruneChildren q ε cs ↔ v ∈ cs ∧ dist q v.center ≤ v.radius + ε := by
  classical
  simp [pruneChildren]

omit [MetricSpace X] in
private lemma list_sum_size_filter_le (p : RadiusTree X → Bool) :
    ∀ l : List (RadiusTree X), ((l.filter p).map RadiusTree.size).sum ≤ (l.map RadiusTree.size).sum
  | [] => le_rfl
  | u :: rest => by
    have ih := list_sum_size_filter_le p rest
    cases hpu : p u
    · simp only [List.filter_cons, hpu, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      omega
    · simp only [List.filter_cons, hpu, ↓reduceIte, List.map_cons, List.sum_cons]
      omega

private lemma pruneChildren_sum_size_le (q : X) (ε : ℝ) (cs : List (RadiusTree X)) :
    ((pruneChildren q ε cs).map RadiusTree.size).sum ≤ (cs.map RadiusTree.size).sum := by
  classical
  exact list_sum_size_filter_le _ cs

/-- Stack-based DFS loop of Algorithm 3 (`alg:query`, `main.tex:330-342`): pops the top tree
`u`, reports leaf `u` when `d(q, u) ≤ ε`, and otherwise pushes all children `v ∈ children(u)`
with `d(q, v) ≤ radius(v) + ε`. -/
noncomputable def stackQueryLoop (q : X) (ε : ℝ) : List (RadiusTree X) → Finset X → Finset X
  | [], acc => acc
  | .leaf pt :: rest, acc => by
    classical
    exact if dist q pt ≤ ε then
      stackQueryLoop q ε rest (insert pt acc)
    else
      stackQueryLoop q ε rest acc
  | .node _ _ cs :: rest, acc =>
    stackQueryLoop q ε (pruneChildren q ε cs ++ rest) acc
termination_by stack _ => (stack.map RadiusTree.size).sum
decreasing_by
  all_goals simp only [List.map_cons, List.sum_cons, RadiusTree.size_leaf, RadiusTree.size_node,
    List.map_append, List.sum_append]
  · omega
  · omega
  · have hle := pruneChildren_sum_size_le q ε cs
    omega

/-- Cover-tree fixed-radius range query (Algorithm 3, `alg:query`, `main.tex:323-345`): starts
with `Stack = [root]` and returns all `ε`-neighbors of `q` in the tree. -/
noncomputable def stackQuery (t : RadiusTree X) (q : X) (ε : ℝ) : Finset X :=
  stackQueryLoop q ε [t] ∅

/-- If every child `v ∈ cs` violates the pruning test `d(q, v.center) ≤ v.radius + ε`, then
`stackQuery` prunes all children and returns `∅`. -/
theorem stackQuery_node_eq_empty_of_forall_gt (c : X) (r : ℝ) (cs : List (RadiusTree X))
    (q : X) (ε : ℝ) (hprune : ∀ v ∈ cs, v.radius + ε < dist q v.center) :
    stackQuery (.node c r cs) q ε = ∅ := by
  have hnil : pruneChildren q ε cs = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro v hv
    obtain ⟨hvcs, hle⟩ := mem_pruneChildren_iff.mp hv
    exact not_lt_of_ge hle (hprune v hvcs)
  unfold stackQuery
  rw [stackQueryLoop, hnil, List.nil_append, stackQueryLoop]

private theorem mem_stackQueryLoop_iff (q : X) (ε : ℝ) :
    ∀ (stack : List (RadiusTree X)) (acc : Finset X),
      (∀ u ∈ stack, u.IsRadiusBounded) →
      ∀ x : X, x ∈ stackQueryLoop q ε stack acc ↔
        x ∈ acc ∨ ∃ u ∈ stack, x ∈ ballIn u.leaves q ε
  | [], acc, _, x => by
    rw [stackQueryLoop]
    simp
  | .leaf pt :: rest, acc, hvalid, x => by
    classical
    have hrest : ∀ u ∈ rest, u.IsRadiusBounded := fun u hu ↦ hvalid u (List.mem_cons_of_mem _ hu)
    rw [stackQueryLoop]
    split_ifs with hd
    · rw [mem_stackQueryLoop_iff q ε rest (insert pt acc) hrest x]
      simp only [Finset.mem_insert, List.mem_cons, exists_eq_or_imp, mem_ballIn_iff,
        RadiusTree.leaves_leaf, Finset.mem_singleton]
      constructor
      · rintro ((rfl | hacc) | hex)
        · exact Or.inr (Or.inl ⟨rfl, hd⟩)
        · exact Or.inl hacc
        · exact Or.inr (Or.inr hex)
      · rintro (hacc | ⟨rfl, _⟩ | hex)
        · exact Or.inl (Or.inr hacc)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hex
    · rw [mem_stackQueryLoop_iff q ε rest acc hrest x]
      simp only [List.mem_cons, exists_eq_or_imp, mem_ballIn_iff, RadiusTree.leaves_leaf,
        Finset.mem_singleton]
      constructor
      · rintro (hacc | hex)
        · exact Or.inl hacc
        · exact Or.inr (Or.inr hex)
      · rintro (hacc | ⟨rfl, hdx⟩ | hex)
        · exact Or.inl hacc
        · exact (hd hdx).elim
        · exact Or.inr hex
  | .node c r cs :: rest, acc, hvalid, x => by
    have hnode : (RadiusTree.node c r cs).IsRadiusBounded := hvalid _ (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, u.IsRadiusBounded := fun u hu ↦ hvalid u (List.mem_cons_of_mem _ hu)
    have hpushedValid : ∀ u ∈ pruneChildren q ε cs ++ rest, u.IsRadiusBounded := by
      intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact (RadiusTree.isRadiusBounded_node_iff.mp hnode).2 u (mem_pruneChildren_iff.mp h1).1
      · exact hrest u h2
    have _hdec : ((pruneChildren q ε cs ++ rest).map RadiusTree.size).sum <
        ((RadiusTree.node c r cs :: rest).map RadiusTree.size).sum := by
      simp only [List.map_cons, List.sum_cons, RadiusTree.size_node, List.map_append,
        List.sum_append]
      have hle := pruneChildren_sum_size_le q ε cs
      omega
    rw [stackQueryLoop, mem_stackQueryLoop_iff q ε (pruneChildren q ε cs ++ rest) acc
      hpushedValid x]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨u, hu, hxu⟩
      rcases List.mem_append.mp hu with h1 | h2
      · refine ⟨.node c r cs, List.mem_cons_self .., ?_⟩
        obtain ⟨hxLeaf, hdx⟩ := mem_ballIn_iff.mp hxu
        exact mem_ballIn_iff.mpr ⟨RadiusTree.mem_leaves_node_iff.mpr
          ⟨u, (mem_pruneChildren_iff.mp h1).1, hxLeaf⟩, hdx⟩
      · exact ⟨u, List.mem_cons_of_mem _ h2, hxu⟩
    · rintro ⟨u, hu, hxu⟩
      rcases List.mem_cons.mp hu with rfl | h2
      · obtain ⟨hxNode, hdx⟩ := mem_ballIn_iff.mp hxu
        obtain ⟨v, hvcs, hxv⟩ := RadiusTree.mem_leaves_node_iff.mp hxNode
        have hvDist : dist v.center x ≤ v.radius :=
          RadiusTree.dist_center_le_radius_of_mem_leaves
            ((RadiusTree.isRadiusBounded_node_iff.mp hnode).2 v hvcs) hxv
        have hqv : dist q v.center ≤ v.radius + ε := by
          calc
            dist q v.center ≤ dist q x + dist x v.center := dist_triangle q x v.center
            _ = dist q x + dist v.center x := by rw [dist_comm x v.center]
            _ ≤ ε + v.radius := add_le_add hdx hvDist
            _ = v.radius + ε := add_comm _ _
        exact ⟨v, List.mem_append_left _ (mem_pruneChildren_iff.mpr ⟨hvcs, hqv⟩),
          mem_ballIn_iff.mpr ⟨hxv, hdx⟩⟩
      · exact ⟨u, List.mem_append_right _ h2, hxu⟩
termination_by stack _ _ _ => (stack.map RadiusTree.size).sum
decreasing_by
  all_goals simp only [List.map_cons, List.sum_cons, RadiusTree.size_leaf, RadiusTree.size_node,
    List.map_append, List.sum_append]
  · omega
  · omega
  · have hle := pruneChildren_sum_size_le q ε cs
    omega

/-- Exactness of Algorithm 3 (`alg:query`, `main.tex:323-345`): on any valid `RadiusTree` for `P`,
`stackQuery t q ε` returns the exact set of `ε`-neighbors `B(q, ε) ∩ P`. -/
theorem stackQuery_eq_ballIn {t : RadiusTree X} {P : Finset X} (ht : t.IsValid P)
    (q : X) (ε : ℝ) :
    stackQuery t q ε = ballIn P q ε := by
  ext x
  unfold stackQuery
  rw [mem_stackQueryLoop_iff q ε [t] ∅ (fun u hu ↦ by
    simp only [List.mem_singleton] at hu
    exact hu ▸ ht.2)]
  simp [ht.1]

/-- End-to-end exactness of Algorithms 1, 2, and 3 combined: building a cover tree on `P` via
`buildRadiusTree` and querying `q` via `stackQuery` returns `B(q, ε) ∩ P`. -/
theorem stackQuery_buildRadiusTree_eq_ballIn (P : Finset X) (root : X) (hroot : root ∈ P)
    (ζ : ℕ) (hζ : 1 ≤ ζ) (q : X) (ε : ℝ) :
    stackQuery (buildRadiusTree P root hroot ζ hζ) q ε = ballIn P q ε :=
  stackQuery_eq_ballIn (buildRadiusTree_isValid P root hroot ζ hζ) q ε

end RadiusTreeAlgorithms

attribute [nolint defsWithUnderscore]
  VertexTriple.points VertexTriple.root VertexTriple.radius VertexTriple.ball
  splitVertexCenters splitVertexChildCell splitVertexChildTriple
  RadiusTree.center RadiusTree.radius RadiusTree.children RadiusTree.size RadiusTree.leaves
  RadiusTree.IsRadiusBounded RadiusTree.IsValid buildRadiusTree stackQueryLoop stackQuery

end Papers.arxiv_2510_14147
