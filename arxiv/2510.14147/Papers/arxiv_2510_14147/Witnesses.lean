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

public import CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2510_14147.CoverTree
public import Papers.arxiv_2510_14147.Landmarking
public import Papers.arxiv_2510_14147.Systolic
public import Papers.arxiv_2510_14147.VertexSplit

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Papers.arxiv_2510_14147.Defs

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

Constructs a concrete 6-point, 3-processor, 3-center instance in `ℝ` with non-spatially-sorted
initial processor chunks, non-trivial intra-cell edges, and non-trivial inter-cell ghost edges,
jointly inhabiting every predicate, structure, and headline theorem of the formalization of
`arXiv:2510.14147` under standard Lean axioms.

## Main results

- `nonvacuity_distributed_nearNeighbor_pipeline`: unconditional witness simultaneously
  satisfying `IsProcessorPartition`, `IsVoronoiPartition`, `IsRNet`, `CoverTree` existence,
  `HasExpansionBound` (and `¬ HasLiteralExpansionBound`), `1 ≤ spread`, Graham LPT load-balancing,
  `systolicFullRing_global_exact`, `systolicHalfRing_global_exact`, `landmarkColl_exact`,
  `landmarkColl_disjoint`, and `landmarkRing_exact` on a non-degenerate 6-point instance.
-/

public section

namespace Papers.arxiv_2510_14147

/-- Unconditional non-degenerate joint-hypothesis witness on `P = {0, 1, 3, 4, 7, 8} ⊂ ℝ` with
`N = 3` processors (non-spatially-sorted chunks `{0, 7}`, `{1, 8}`, `{3, 4}`), `m = 3` Voronoi
centers `0, 4, 8`, and radius `ε = 2`: simultaneously witnesses `IsProcessorPartition`,
`IsVoronoiPartition`, `IsRNet`, `CoverTree` existence, nontrivial inter-cell ghost membership
(`3 ∈ G^2_0` via the cross-cell neighbor `1 ∈ V_0`), `1 ≤ spread P`, `HasExpansionBound`,
`¬ HasLiteralExpansionBound`, LPT load balancing, and exact global graph recovery for
`systolic-ring`, `landmark-coll`, and `landmark-ring`. -/
theorem nonvacuity_distributed_nearNeighbor_pipeline :
    let P : Finset ℝ := {0, 1, 3, 4, 7, 8}
    let chunks : Fin 3 → Finset ℝ := ![{0, 7}, {1, 8}, {3, 4}]
    let c : Fin 3 → ℝ := ![0, 4, 8]
    let V : Fin 3 → Finset ℝ := voronoiCell P c
    let f : Fin 3 → Fin 3 := voronoiLptAssignment 3 V
    let procTrees : Fin 3 → Option (RadiusTree ℝ) := fun j ↦ buildLocalTree (chunks j) 1 le_rfl
    let repTree : Option (RadiusTree ℝ) := buildLocalTree (Finset.univ.image c) 1 le_rfl
    let centerTrees : Fin 3 → Option (RadiusTree ℝ) := fun j ↦
      buildLocalTree (assignedCenterPoints c f j) 1 le_rfl
    let cellTrees : Fin 3 → Option (RadiusTree ℝ) := fun i ↦
      buildLocalTree (coalescedVoronoiCell chunks V i) 1 le_rfl
    IsProcessorPartition P chunks ∧
    IsVoronoiPartition P c V ∧
    IsRNet P (Finset.univ.image c) 4 ∧
    (∃ T : CoverTree ℝ, T.points = P) ∧
    (1 : ℝ) ∈ V 0 ∧
    (3 : ℝ) ∈ V 1 ∧
    ((1 : ℝ), (3 : ℝ)) ∈ epsilonEdgeSet P 2 ∧
    (3 : ℝ) ∈ ghostPoints P c V 2 0 ∧
    1 ≤ spread P ∧
    HasExpansionBound P (expansionConstant P) ∧
    (∀ k : ℝ, ¬ HasLiteralExpansionBound P k) ∧
    Cslib.Algorithms.Lean.Scheduling.makespan (voronoiCellWeights V) f ≤
      (4 / 3 : ℚ) * Cslib.Algorithms.Lean.Scheduling.optMakespan 3 (voronoiCellWeights V) ∧
    symClosure (⋃ j : Fin 3, systolicLocalEdges (by decide : 0 < 3) chunks procTrees 2
      (3 / 2 + 1) j) = epsilonEdgeSet P 2 ∧
    ((⋃ j : Fin 3, intraCellProcEdges chunks V f cellTrees 2 j) ∪
      (⋃ j : Fin 3, collectiveGhostProcEdges chunks c V f repTree cellTrees 2 j) =
      epsilonEdgeSet P 2) ∧
    ((⋃ j : Fin 3, intraCellProcEdges chunks V f cellTrees 2 j) ∪
      (⋃ j : Fin 3, ringGhostProcEdges (by decide : 0 < 3) chunks c V f centerTrees
        cellTrees 2 j) =
      epsilonEdgeSet P 2) := by
  intro P chunks c V f procTrees repTree centerTrees cellTrees
  have hPart : IsProcessorPartition P chunks := {
    subset := by
      intro j
      fin_cases j <;> simp [P, chunks, Finset.subset_iff]
    disjoint := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [chunks] at hij ⊢
    cover := by
      intro p hp
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by simp [chunks]⟩
      · exact ⟨1, by simp [chunks]⟩
      · exact ⟨2, by simp [chunks]⟩
      · exact ⟨2, by simp [chunks]⟩
      · exact ⟨0, by simp [chunks]⟩
      · exact ⟨1, by simp [chunks]⟩
  }
  have hV : IsVoronoiPartition P c V := isVoronoiPartition_voronoiCell P (by decide) c
  have hCImg : Finset.univ.image c = ({0, 4, 8} : Finset ℝ) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [c]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [c]⟩
      · exact ⟨1, by simp [c]⟩
      · exact ⟨2, by simp [c]⟩
  have hRNet : IsRNet P (Finset.univ.image c) 4 := by
    rw [hCImg, isRNet_iff_coverageRadius (by simp) (by norm_num)]
    refine ⟨?_, (subset_ballUnion_iff_coverageRadius_le (by simp) (by norm_num)).mp ?_, ?_⟩
    · simp [P, Finset.subset_iff]
    · intro p hp
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_ballUnion_iff.mpr ⟨by simp [P], 0, by simp, by norm_num [Real.dist_eq]⟩
      · exact mem_ballUnion_iff.mpr ⟨by simp [P], 0, by simp, by norm_num [Real.dist_eq]⟩
      · exact mem_ballUnion_iff.mpr ⟨by simp [P], 4, by simp, by norm_num [Real.dist_eq]⟩
      · exact mem_ballUnion_iff.mpr ⟨by simp [P], 4, by simp, by norm_num [Real.dist_eq]⟩
      · exact mem_ballUnion_iff.mpr ⟨by simp [P], 8, by simp, by norm_num [Real.dist_eq]⟩
      · exact mem_ballUnion_iff.mpr ⟨by simp [P], 8, by simp, by norm_num [Real.dist_eq]⟩
    · intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact (hpq rfl).elim
      · norm_num [Real.dist_eq]
      · norm_num [Real.dist_eq]
      · norm_num [Real.dist_eq]
      · exact (hpq rfl).elim
      · norm_num [Real.dist_eq]
      · norm_num [Real.dist_eq]
      · norm_num [Real.dist_eq]
      · exact (hpq rfl).elim
  have h1V0 : (1 : ℝ) ∈ V 0 := by
    refine mem_voronoiCell_iff.mpr ⟨by simp [P], fun j ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases j <;> norm_num [c, Real.dist_eq]
    · exact (Nat.not_lt_zero j.val hj).elim
  have h3V1 : (3 : ℝ) ∈ V 1 := by
    refine mem_voronoiCell_iff.mpr ⟨by simp [P], fun j ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases j <;> norm_num [c, Real.dist_eq]
    · have hj0 : j = 0 := by ext; omega
      subst hj0
      norm_num [c, Real.dist_eq]
  have h3NotV0 : (3 : ℝ) ∉ V 0 := Finset.disjoint_right.mp (hV.disjoint (by decide)) h3V1
  have hEdge13 : ((1 : ℝ), (3 : ℝ)) ∈ epsilonEdgeSet P 2 :=
    mem_epsilonEdgeSet_iff.mpr ⟨by simp [P], by simp [P], by norm_num [Real.dist_eq]⟩
  have hGhost3 : (3 : ℝ) ∈ ghostPoints P c V 2 0 :=
    mem_ghostPoints_of_interCell_neighbor hV (by simp [P]) h3NotV0 h1V0
      (by norm_num [Real.dist_eq])
  have hPne : P.Nonempty := ⟨0, by simp [P]⟩
  have hP2 : 2 ≤ P.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ P := by simp [P, Finset.subset_iff]
    have h2 : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    exact h2 ▸ Finset.card_le_card hsub
  have hProcTrees : ∀ j, IsValidLocalTree (procTrees j) (chunks j) :=
    fun j ↦ buildLocalTree_isValid (chunks j) 1 le_rfl
  have hRepTree : IsValidLocalTree repTree (Finset.univ.image c) :=
    buildLocalTree_isValid _ 1 le_rfl
  have hCenterTrees : ∀ j, IsValidLocalTree (centerTrees j) (assignedCenterPoints c f j) :=
    fun j ↦ buildLocalTree_isValid _ 1 le_rfl
  have hCellTrees : ∀ i, IsValidLocalTree (cellTrees i) (coalescedVoronoiCell chunks V i) :=
    fun i ↦ buildLocalTree_isValid _ 1 le_rfl
  exact ⟨hPart, hV, hRNet, exists_coverTree P hPne, h1V0, h3V1, hEdge13, hGhost3,
    one_le_spread hP2, hasExpansionBound_expansionConstant P,
    fun k ↦ not_hasLiteralExpansionBound hPne k,
    voronoiLptAssignment_four_thirds 3 V,
    systolicHalfRing_global_exact (by decide : 0 < 3) hPart hProcTrees 2,
    landmarkColl_exact hPart hV f hRepTree hCellTrees 2,
    landmarkRing_exact (by decide : 0 < 3) hPart hV f hCenterTrees hCellTrees 2⟩

end Papers.arxiv_2510_14147
